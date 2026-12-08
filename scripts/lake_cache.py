#!/usr/bin/env python3
# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Unified Formal Papers Lake cache fetcher (`lake exe cache get`).

Fetches prebuilt artifacts for Mathlib, TauCeti (R2), and PaperLib (GCS).
Supports two mutually exclusive modes:
  - ``--lazy`` (default): download and register artifacts into ``LAKE_CACHE_DIR``
    without bulk unpacking; Lake unpacks only required ``.olean`` files at build time.
  - ``--strict``: eagerly bulk-unpack all layers upfront via a single ``leantar``
    process per layer (using ``modules/<rev>.jsonl.gz`` when present, or ``.ilean``
    discovery for archive-only caches such as TauCeti).
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import gzip
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Sequence
import urllib.error
import urllib.request

from lake_cache_common import (
    ARTIFACT_REF_RE,
    HASH_RE,
    LTAR_NAME_RE,
    MAX_JSON_BYTES,
    REV_RE,
    SHA256_RE,
    SUPPORTED_MODULE_MANIFEST_SCHEMAS,
    CacheError,
    RepoScopeMeta,
    build_artifacts_prefix,
    build_module_manifest_object_path,
    build_revision_object_path,
    discover_lake_cache_dir,
    normalize_bucket_name,
    raise_open_file_limit,
    raise_stack_limit,
    read_package_name,
    read_toolchain,
    resolve_scope_metadata,
    sha256_file,
    validate_mod_rel,
    validate_repo_slug,
)

USER_AGENT = "formal-papers-lake-cache/2.0"
CACHE_SERVICE_NAME = "formal-papers-cache"
TAUCETI_REPO = "TauCetiProject/TauCeti"
TAUCETI_BASE = "https://cache.taucetiproject.org"
DEFAULT_BUCKET = "formal-papers-cache"
DEFAULT_REPO = "google-deepmind/formal-papers"
DEFAULT_MAX_REVS = 50
DEFAULT_PARALLEL_DOWNLOADS = 500
DEFAULT_ADD_SHARDS = 16
MIN_ADD_SHARD_SIZE = 100
CURL_ATTEMPTS = 3
HTTP_RETRIES = 3
LIB_HASH_SUFFIXES = ("olean", "olean.server", "olean.private", "ilean", "ir.sig", "ir")
IR_HASH_SUFFIXES = ("c", "bc", "ltar")


def _preexec_fd():
    return None if os.name == "nt" else raise_open_file_limit


def _preexec_both():
    return None if os.name == "nt" else (lambda: (raise_stack_limit(), raise_open_file_limit()))


@dataclass(frozen=True)
class ModuleRecord:
    mod_rel: str
    input_hash: str
    art_name: str
    sha256: str


@dataclass(frozen=True)
class UnpackItem:
    mod_rel: str
    input_hash: str
    art_name: str
    lib_parent: Path
    ir_parent: Path
    mod_leaf: str


@dataclass(frozen=True)
class LayerSpec:
    target_dir: Path
    repo: str
    base_url: str
    rev: str | None = None


def _http_get(url: str, *, accept_missing: bool = False) -> bytes | None:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    last_err: Exception | None = None
    for attempt in range(1, HTTP_RETRIES + 1):
        try:
            with urllib.request.urlopen(req, timeout=60) as resp:
                body = resp.read(MAX_JSON_BYTES + 1)
                if len(body) > MAX_JSON_BYTES:
                    raise CacheError(f"Response from {url} exceeds {MAX_JSON_BYTES} bytes")
                return body
        except urllib.error.HTTPError as exc:
            if accept_missing and exc.code in (403, 404):
                return None
            last_err = exc
            if exc.code < 500 and exc.code != 429:
                break
        except (urllib.error.URLError, TimeoutError, OSError) as exc:
            last_err = exc
        if attempt < HTTP_RETRIES:
            time.sleep(attempt)
    raise CacheError(f"GET {url} failed: {last_err}")


def _candidate_revs(target_dir: Path, explicit_rev: str | None, max_revs: int) -> list[str]:
    if explicit_rev:
        rev = explicit_rev.strip().lower()
        if not REV_RE.fullmatch(rev):
            raise CacheError(f"Invalid revision SHA: {explicit_rev!r}")
        return [rev]
    proc = subprocess.run(
        ["git", "-C", str(target_dir), "rev-list", "--first-parent", f"--max-count={max_revs}", "HEAD"],
        text=True,
        capture_output=True,
        check=False,
    )
    revs = [ln.strip().lower() for ln in proc.stdout.splitlines() if REV_RE.fullmatch(ln.strip().lower())]
    if proc.returncode != 0 or not revs:
        raise CacheError(f"Could not resolve git history in {target_dir}: {proc.stderr.strip()}")
    return revs


def _probe_revision(
    *, revs: Sequence[str], repo: str, scope: RepoScopeMeta, base_url: str
) -> tuple[str, bytes, bytes | None]:
    base = base_url.rstrip("/")

    def get_rev(rev: str) -> bytes | None:
        return _http_get(f"{base}/{build_revision_object_path(repo=repo, rev=rev, scope=scope)}", accept_missing=True)

    matched_rev, matched_bytes = revs[0], get_rev(revs[0])
    if matched_bytes is None:
        matched_rev = ""
        for i in range(1, len(revs), 8):
            chunk = revs[i : i + 8]
            with ThreadPoolExecutor(max_workers=len(chunk)) as pool:
                bodies = list(pool.map(get_rev, chunk))
            for rev, body in zip(chunk, bodies):
                if body is not None:
                    matched_rev, matched_bytes = rev, body
                    break
            if matched_bytes is not None:
                break
    if not matched_rev or matched_bytes is None:
        raise CacheError(f"No cached revision found for {repo} across {len(revs)} commit(s) at {base}")

    mod_path = build_module_manifest_object_path(repo=repo, rev=matched_rev, scope=scope)
    mod_bytes = _http_get(f"{base}/{mod_path}", accept_missing=True)
    return matched_rev, matched_bytes, mod_bytes


def _collect_refs(obj: object, out: set[str]) -> None:
    if isinstance(obj, str):
        m = ARTIFACT_REF_RE.fullmatch(obj)
        if not m:
            raise CacheError(f"Invalid artifact ref {obj!r}")
        out.add(f"{m.group(1)}.{m.group(2)}" if m.group(2) else m.group(1))
    elif isinstance(obj, list):
        for item in obj:
            _collect_refs(item, out)
    elif isinstance(obj, dict):
        for val in obj.values():
            if val is not None and not isinstance(val, bool):
                _collect_refs(val, out)


def parse_revision_manifest(raw: bytes, rev: str) -> tuple[str, list[tuple[str, str]], dict[str, set[str]]]:
    try:
        lines = [ln for ln in raw.decode("utf-8").splitlines() if ln.strip()]
    except UnicodeDecodeError as exc:
        raise CacheError(f"Invalid UTF-8 in revision manifest for {rev}: {exc}") from exc
    if not lines:
        raise CacheError(f"Empty revision manifest for {rev}")
    try:
        version = json.loads(lines[0])
    except json.JSONDecodeError as exc:
        raise CacheError(f"Invalid header JSON in {rev}.jsonl: {exc}") from exc
    if not isinstance(version, str) or not version:
        raise CacheError(f"Invalid schema header in {rev}.jsonl")
    mappings: list[tuple[str, str]] = []
    local_rels: dict[str, set[str]] = {}
    for idx, line in enumerate(lines[1:], start=2):
        try:
            entry = json.loads(line)
        except json.JSONDecodeError as exc:
            raise CacheError(f"{rev}.jsonl:{idx}: invalid JSON: {exc}") from exc
        if not isinstance(entry, list) or len(entry) != 2 or not isinstance(entry[0], str):
            raise CacheError(f"{rev}.jsonl:{idx}: expected [inputHash, out]")
        input_hash = entry[0]
        if not HASH_RE.fullmatch(input_hash):
            raise CacheError(f"{rev}.jsonl:{idx}: invalid inputHash {input_hash!r}")
        refs: set[str] = set()
        _collect_refs(entry[1], refs)
        for rel in refs:
            local_rels.setdefault(rel.split(".", 1)[0], set()).add(rel)
        mappings.append((input_hash, line))
    return version, mappings, local_rels


def parse_module_manifest(
    raw_gz: bytes, rev: str, expected_version: str, rev_raw_lines: Sequence[tuple[str, str]]
) -> tuple[list[ModuleRecord], dict[str, str]]:
    try:
        lines = [ln for ln in gzip.decompress(raw_gz).decode("utf-8").splitlines() if ln.strip()]
    except (OSError, EOFError, UnicodeDecodeError) as exc:
        raise CacheError(f"Corrupt gzip/UTF-8 module manifest for {rev}: {exc}") from exc
    if not lines:
        raise CacheError(f"Empty module manifest for {rev}")
    try:
        header = json.loads(lines[0])
    except json.JSONDecodeError as exc:
        raise CacheError(f"Invalid header JSON in {rev}.jsonl.gz: {exc}") from exc
    if (
        not isinstance(header, dict)
        or header.get("schema") not in SUPPORTED_MODULE_MANIFEST_SCHEMAS
        or header.get("outputsVersion") != expected_version
    ):
        raise CacheError(f"Incompatible module manifest header for {rev}")
    rev_map = {h: json.loads(ln)[1] for h, ln in rev_raw_lines}
    records: list[ModuleRecord] = []
    sha_by_art: dict[str, str] = {}
    seen_mods: set[str] = set()
    for idx, line in enumerate(lines[1:], start=2):
        try:
            row = json.loads(line)
        except json.JSONDecodeError as exc:
            raise CacheError(f"{rev}.jsonl.gz:{idx}: invalid JSON: {exc}") from exc
        if not isinstance(row, list) or len(row) != 4:
            raise CacheError(f"{rev}.jsonl.gz:{idx}: expected [module, inputHash, artifact, sha256]")
        mod_rel = validate_mod_rel(row[0])
        input_hash, art_name, digest = row[1], row[2], row[3]
        if (
            not isinstance(input_hash, str) or not HASH_RE.fullmatch(input_hash)
            or not isinstance(art_name, str) or not LTAR_NAME_RE.fullmatch(art_name)
            or not isinstance(digest, str) or not SHA256_RE.fullmatch(digest)
            or rev_map.get(input_hash) != art_name
            or mod_rel in seen_mods
        ):
            raise CacheError(f"{rev}.jsonl.gz:{idx}: invalid or mismatched module record")
        prev_sha = sha_by_art.get(art_name)
        if prev_sha is not None and prev_sha != digest:
            raise CacheError(f"{rev}.jsonl.gz:{idx}: conflicting sha256 for {art_name}")
        seen_mods.add(mod_rel)
        sha_by_art[art_name] = digest
        records.append(ModuleRecord(mod_rel=mod_rel, input_hash=input_hash, art_name=art_name, sha256=digest))
    return records, sha_by_art


def _curl_quote(val: str) -> str:
    return '"' + val.replace("\\", "\\\\").replace('"', '\\"') + '"'


def download_artifacts(
    *,
    base_url: str,
    repo: str,
    artifacts_dir: Path,
    local_rels_by_hash: dict[str, set[str]],
    expected_sha256: dict[str, str],
    parallel: int,
    force: bool,
) -> tuple[int, int]:
    artifacts_dir.mkdir(parents=True, exist_ok=True)
    missing: list[tuple[str, str]] = []
    extra_copies: list[tuple[str, str]] = []
    cached = 0
    sha_by_hash = {art.split(".", 1)[0]: digest for art, digest in expected_sha256.items()}
    for content_hash, rels in sorted(local_rels_by_hash.items()):
        ordered = sorted(rels)
        primary = ordered[0]
        dst = artifacts_dir / primary
        want_sha = sha_by_hash.get(content_hash)
        ok = dst.is_file() and dst.stat().st_size > 0 and (
            not force or (want_sha is not None and sha256_file(dst) == want_sha)
        )
        if ok:
            cached += 1
        else:
            missing.append((content_hash, primary))
        for ext_rel in ordered[1:]:
            extra_copies.append((primary, ext_rel))

    downloaded = 0
    art_base = f"{base_url.rstrip('/')}/{build_artifacts_prefix(repo=repo)}"
    if missing:
        print(f"[{repo}] Downloading {len(missing)} artifact(s) ({cached} cached)...", file=sys.stderr)
        remaining = list(missing)
        last_err = ""
        with tempfile.TemporaryDirectory(prefix="lake-dl-", dir=str(artifacts_dir)) as tmp_str:
            tmp_dir = Path(tmp_str)
            for attempt in range(1, CURL_ATTEMPTS + 1):
                cfg = tmp_dir / f"curl-{attempt}.cfg"
                with cfg.open("w", encoding="utf-8", newline="\n") as f:
                    for content_hash, primary in remaining:
                        f.write(f"url = {_curl_quote(f'{art_base}/{content_hash}.art')}\n")
                        f.write(f"output = {_curl_quote((tmp_dir / primary).as_posix())}\n")
                proc = subprocess.run(
                    [
                        "curl", "--disable", "--silent", "--show-error", "--fail", "--location",
                        "--remove-on-error", "--retry", "2",
                        "--user-agent", USER_AGENT, "--connect-timeout", "20", "--max-time", "600",
                        "--parallel", "--parallel-max", str(max(1, parallel)), "--config", str(cfg),
                    ],
                    text=True, capture_output=True, preexec_fn=_preexec_fd(), check=False,
                )
                if proc.returncode != 0:
                    last_err = proc.stderr.strip() or f"curl exited {proc.returncode}"
                still_missing: list[tuple[str, str]] = []
                for content_hash, primary in remaining:
                    src = tmp_dir / primary
                    want_sha = sha_by_hash.get(content_hash)
                    if not src.is_file() or src.stat().st_size <= 0 or (want_sha and sha256_file(src) != want_sha):
                        src.unlink(missing_ok=True)
                        still_missing.append((content_hash, primary))
                    else:
                        if os.name != "nt":
                            os.chmod(src, 0o444)
                        os.replace(src, artifacts_dir / primary)
                        downloaded += 1
                remaining = still_missing
                if not remaining:
                    break
                if attempt < CURL_ATTEMPTS:
                    time.sleep(attempt)
            if remaining:
                sample = ", ".join(r for _, r in remaining[:5])
                raise CacheError(f"Failed to download {len(remaining)} artifact(s) (e.g. {sample}): {last_err}")

    for primary, ext_rel in extra_copies:
        dst = artifacts_dir / ext_rel
        if force or not dst.is_file() or dst.stat().st_size <= 0:
            tmp_dst = artifacts_dir / f".tmp-{os.getpid()}-{ext_rel}"
            shutil.copyfile(artifacts_dir / primary, tmp_dst)
            if os.name != "nt":
                os.chmod(tmp_dst, 0o444)
            os.replace(tmp_dst, dst)
    return cached, downloaded


def _resolve_manifest_dep_name(root_dir: Path, target_dir: Path) -> str | None:
    """Resolve the consuming workspace's dependency name for ``target_dir`` from ``lake-manifest.json``."""
    resolved_root = root_dir.resolve()
    resolved_target = target_dir.resolve()
    if resolved_target == resolved_root:
        return None
    manifest_path = resolved_root / "lake-manifest.json"
    if not manifest_path.is_file():
        return None
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return None
    if not isinstance(manifest, dict):
        return None
    pkgs_dir = resolved_root / str(manifest.get("packagesDir") or ".lake/packages")
    for pkg in manifest.get("packages") or []:
        if not isinstance(pkg, dict) or not isinstance(pkg.get("name"), str):
            continue
        raw_name = pkg["name"]
        dep_name = raw_name[1:-1] if len(raw_name) >= 2 and raw_name.startswith("«") and raw_name.endswith("»") else raw_name
        pkg_dir = (resolved_root / pkg["dir"]) if (isinstance(pkg.get("dir"), str) and pkg["dir"]) else (pkgs_dir / dep_name)
        if isinstance(pkg.get("subDir"), str) and pkg["subDir"]:
            pkg_dir = pkg_dir / pkg["subDir"]
        if pkg_dir.resolve() == resolved_target:
            return dep_name
    return None


def register_outputs(
    *,
    target_dir: Path,
    root_dir: Path | None = None,
    cache_dir: Path,
    repo: str,
    base_url: str,
    outputs_version: str,
    rev_raw_lines: Sequence[tuple[str, str]],
    shards: int,
    lake_bin: str,
    force: bool,
) -> tuple[int, int]:
    dep_name = _resolve_manifest_dep_name(root_dir, target_dir) if root_dir is not None else None
    pkg_name = dep_name or read_package_name(target_dir)
    run_cwd = root_dir.resolve() if (dep_name is not None and root_dir is not None) else target_dir
    pkg_flags = ["--package", dep_name] if dep_name is not None else []

    existing: set[str] = set()
    if pkg_name and not force and (out_dir := cache_dir / "outputs" / pkg_name).is_dir():
        with os.scandir(out_dir) as it:
            existing = {e.name for e in it if e.is_file()}
    missing = [ln for h, ln in rev_raw_lines if f"{h}.json" not in existing]
    already = len(rev_raw_lines) - len(missing)
    if not missing:
        return already, 0

    (cache_dir / "outputs" / (pkg_name or "")).mkdir(parents=True, exist_ok=True)
    header = json.dumps(outputs_version)
    base = base_url.rstrip("/")
    with tempfile.TemporaryDirectory(prefix="lake-add-") as tmp_str:
        tmp_dir = Path(tmp_str)
        cfg = tmp_dir / "lake-config.toml"
        cfg.write_text(
            f"cache.defaultService = {json.dumps(CACHE_SERVICE_NAME)}\n\n"
            f"[[cache.service]]\nname = {json.dumps(CACHE_SERVICE_NAME)}\nkind = \"s3\"\n"
            f"artifactEndpoint = {json.dumps(f'{base}/artifacts')}\n"
            f"revisionEndpoint = {json.dumps(f'{base}/revisions')}\n",
            encoding="utf-8",
        )
        env = os.environ.copy()
        env["LAKE_CONFIG"] = str(cfg)
        env["LAKE_CACHE_DIR"] = str(cache_dir)
        env.pop("LAKE_ARTIFACT_CACHE", None)
        env.pop("LAKE_RESTORE_ARTIFACTS", None)
        env.setdefault("RUST_MIN_STACK", str(8 * 1024 * 1024))

        def run_shard(idx: int, chunk: Sequence[str]) -> None:
            p = tmp_dir / f"shard-{idx}.jsonl"
            p.write_text(header + "\n" + "\n".join(chunk) + "\n", encoding="utf-8")
            proc = subprocess.run(
                [lake_bin, "-q", "cache", "add", *pkg_flags, "--repo", repo, "--service", CACHE_SERVICE_NAME, str(p)],
                cwd=str(run_cwd), env=env, text=True, capture_output=True,
                preexec_fn=_preexec_both(), check=False,
            )
            if proc.returncode != 0:
                raise CacheError(f"lake cache add shard {idx} failed: {(proc.stderr or proc.stdout).strip()}")

        seed = min(MIN_ADD_SHARD_SIZE, len(missing))
        run_shard(0, missing[:seed])
        rest = missing[seed:]
        if rest:
            n = max(1, min(shards, (len(rest) + MIN_ADD_SHARD_SIZE - 1) // MIN_ADD_SHARD_SIZE))
            size = (len(rest) + n - 1) // n
            chunks = [rest[i * size : (i + 1) * size] for i in range(n) if rest[i * size : (i + 1) * size]]
            with ThreadPoolExecutor(max_workers=len(chunks)) as pool:
                for fut in [pool.submit(run_shard, idx + 1, ch) for idx, ch in enumerate(chunks)]:
                    fut.result()
    return already, len(missing)


def _find_leantar(target_dir: Path, explicit: str | None = None) -> str:
    if explicit:
        if os.path.isfile(explicit) and os.access(explicit, os.X_OK):
            return explicit
        raise CacheError(f"leantar not found at {explicit}")
    proc = subprocess.run(["lean", "--print-prefix"], cwd=str(target_dir), text=True, capture_output=True, check=False)
    if proc.returncode == 0 and proc.stdout.strip():
        for name in ("leantar", "leantar.exe"):
            cand = Path(proc.stdout.strip()) / "bin" / name
            if cand.is_file() and os.access(cand, os.X_OK):
                return str(cand)
    if on_path := shutil.which("leantar"):
        return on_path
    raise CacheError("Could not locate `leantar` executable.")


def _ensure_safe_dir(base: Path, parts: Sequence[str]) -> Path:
    cur = base
    if cur.is_symlink():
        raise CacheError(f"Refusing to unpack into symlinked directory: {cur}")
    cur.mkdir(parents=True, exist_ok=True)
    for part in parts:
        cur = cur / part
        if cur.is_symlink():
            raise CacheError(f"Refusing to unpack through symlinked path: {cur}")
        cur.mkdir(exist_ok=True)
    return cur


def _run_leantar(leantar_bin: str, target_dir: Path, payload: Sequence[dict], jobs: int, label: str) -> None:
    worker_count = max(1, jobs)
    print(f"[leantar] {label} ({len(payload)} archive(s), {worker_count} workers)...", file=sys.stderr)
    env = os.environ.copy()
    min_stack = 256 * 1024 * 1024
    try:
        cur_stack = int(env.get("RUST_MIN_STACK", "0") or 0)
    except ValueError:
        cur_stack = 0
    if cur_stack < min_stack:
        env["RUST_MIN_STACK"] = str(min_stack)
    proc = subprocess.run(
        [leantar_bin, "--jobs", str(worker_count), "-f", "-x", "-j", "-"],
        cwd=str(target_dir),
        input=json.dumps(payload, separators=(",", ":")),
        text=True, capture_output=True, env=env,
        preexec_fn=_preexec_both(), check=False,
    )
    if proc.returncode != 0:
        raise CacheError(f"leantar failed (exit {proc.returncode}): {(proc.stderr or proc.stdout).strip()}")


def _trace_matches(trace_path: Path, lib_parent: Path, ir_parent: Path, mod_leaf: str, want_hash: str) -> bool:
    if trace_path.is_symlink() or not trace_path.is_file():
        return False
    if not (lib_parent / f"{mod_leaf}.olean").is_file() or not (lib_parent / f"{mod_leaf}.ilean").is_file():
        return False
    try:
        data = json.loads(trace_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return False
    if not isinstance(data, dict) or data.get("depHash") != want_hash:
        return False
    outputs = data.get("outputs")
    return not (isinstance(outputs, dict) and outputs.get("c") and not (ir_parent / f"{mod_leaf}.c").is_file())


def _clear_hashes(item: UnpackItem) -> None:
    for suffix in LIB_HASH_SUFFIXES:
        (item.lib_parent / f"{item.mod_leaf}.{suffix}.hash").unlink(missing_ok=True)
    for suffix in IR_HASH_SUFFIXES:
        (item.ir_parent / f"{item.mod_leaf}.{suffix}.hash").unlink(missing_ok=True)


def bulk_unpack_modules(
    *,
    target_dir: Path,
    cache_dir: Path,
    records: Sequence[ModuleRecord],
    jobs: int,
    leantar_bin: str,
    force: bool,
) -> tuple[int, int]:
    if not records:
        return 0, 0
    lib_lean = _ensure_safe_dir(target_dir / ".lake", ("build", "lib", "lean"))
    ir_dir = _ensure_safe_dir(target_dir / ".lake", ("build", "ir"))

    dir_cache: dict[tuple[str, ...], tuple[Path, Path]] = {(): (lib_lean, ir_dir)}
    items: list[UnpackItem] = []
    for rec in records:
        parts = rec.mod_rel.split("/")
        parent = tuple(parts[:-1])
        if parent not in dir_cache:
            dir_cache[parent] = (_ensure_safe_dir(lib_lean, parent), _ensure_safe_dir(ir_dir, parent))
        lp, ip = dir_cache[parent]
        items.append(UnpackItem(rec.mod_rel, rec.input_hash, rec.art_name, lp, ip, parts[-1]))

    if force:
        to_unpack = items
    else:
        with ThreadPoolExecutor(max_workers=min(32, max(1, os.cpu_count() or 8), len(items))) as pool:
            ok = list(pool.map(lambda it: _trace_matches(it.lib_parent / f"{it.mod_leaf}.trace", it.lib_parent, it.ir_parent, it.mod_leaf, it.input_hash), items))
        to_unpack = [it for it, good in zip(items, ok) if not good]

    skipped = len(items) - len(to_unpack)
    if not to_unpack:
        return skipped, 0

    artifacts_dir = cache_dir / "artifacts"
    payload = [
        {"file": str(artifacts_dir / it.art_name), "hash": it.input_hash, "base": [str(it.lib_parent), str(it.ir_parent)]}
        for it in to_unpack
    ]
    _run_leantar(leantar_bin, target_dir, payload, jobs, f"Bulk unpacking {len(to_unpack)} module(s) ({skipped} up to date)")
    with ThreadPoolExecutor(max_workers=min(32, max(1, os.cpu_count() or 8), len(to_unpack))) as pool:
        list(pool.map(_clear_hashes, to_unpack))
    return skipped, len(to_unpack)


def _module_parts(module: object) -> list[str] | None:
    if not isinstance(module, str) or not module:
        return None
    parts: list[str] = []
    for raw in module.split("."):
        seg = raw[1:-1] if len(raw) >= 2 and raw.startswith("«") and raw.endswith("»") else raw
        if not seg or seg in {".", ".."} or "/" in seg or "\\" in seg or "\x00" in seg:
            return None
        parts.append(seg)
    return parts


def _existing_unpacked_hashes(lib_lean: Path, ir_dir: Path) -> set[str]:
    hashes: set[str] = set()
    if not lib_lean.is_dir():
        return hashes
    for trace in lib_lean.rglob("*.trace"):
        if trace.is_symlink() or not trace.is_file():
            continue
        rel = trace.relative_to(lib_lean)
        mod_leaf = trace.stem
        try:
            data = json.loads(trace.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            continue
        dep_hash = data.get("depHash") if isinstance(data, dict) else None
        if isinstance(dep_hash, str) and _trace_matches(trace, trace.parent, ir_dir / rel.parent, mod_leaf, dep_hash):
            hashes.add(dep_hash)
    return hashes


def bulk_unpack_archive_only(
    *,
    target_dir: Path,
    cache_dir: Path,
    rev_raw_lines: Sequence[tuple[str, str]],
    jobs: int,
    leantar_bin: str,
    force: bool = False,
) -> tuple[int, int]:
    """Bulk-unpack archive-only caches (e.g. TauCeti R2) via ``.ilean`` module discovery."""
    artifacts_dir = cache_dir / "artifacts"
    seen_arts: set[str] = set()
    all_selected: list[tuple[str, str]] = []
    for input_hash, raw_line in rev_raw_lines:
        try:
            entry = json.loads(raw_line)
        except json.JSONDecodeError:
            continue
        if isinstance(entry, list) and len(entry) == 2 and isinstance(entry[1], str) and LTAR_NAME_RE.fullmatch(entry[1]):
            art = entry[1]
            if art not in seen_arts and (artifacts_dir / art).is_file():
                seen_arts.add(art)
                all_selected.append((input_hash, art))
    if not all_selected:
        return 0, 0

    lib_lean = _ensure_safe_dir(target_dir / ".lake", ("build", "lib", "lean"))
    ir_dir = _ensure_safe_dir(target_dir / ".lake", ("build", "ir"))

    existing_hashes = set() if force else _existing_unpacked_hashes(lib_lean, ir_dir)
    selected = [(h, a) for h, a in all_selected if h not in existing_hashes]
    skipped = len(all_selected) - len(selected)
    if not selected:
        return skipped, 0

    with tempfile.TemporaryDirectory(prefix="bulk-unpack-", dir=str(target_dir / ".lake")) as tmp:
        staging = Path(tmp)
        payload = [
            {"file": str(artifacts_dir / art), "hash": h, "base": [str(staging / str(i) / "lib"), str(staging / str(i) / "ir")]}
            for i, (h, art) in enumerate(selected)
        ]
        _run_leantar(leantar_bin, target_dir, payload, jobs, f"Bulk unpacking {len(selected)} archive(s) ({skipped} up to date)")

        dir_cache: dict[tuple[str, ...], tuple[Path, Path]] = {(): (lib_lean, ir_dir)}
        seen_mods: set[str] = set()
        tasks: list[tuple[Path, UnpackItem]] = []
        dropped = 0
        for idx, (input_hash, art_name) in enumerate(selected):
            stage = staging / str(idx)
            lib_stage = stage / "lib"
            ileans = [p for p in lib_stage.glob("*.ilean") if p.is_file() and not p.is_symlink()] if lib_stage.is_dir() else []
            if len(ileans) != 1:
                dropped += 1
                continue
            try:
                info = json.loads(ileans[0].read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError):
                dropped += 1
                continue
            parts = _module_parts(info.get("module") if isinstance(info, dict) else None)
            mod_rel = "/".join(parts) if parts else ""
            if not parts or mod_rel in seen_mods:
                dropped += 1
                continue
            seen_mods.add(mod_rel)
            parent = tuple(parts[:-1])
            if parent not in dir_cache:
                dir_cache[parent] = (_ensure_safe_dir(lib_lean, parent), _ensure_safe_dir(ir_dir, parent))
            lp, ip = dir_cache[parent]
            tasks.append((stage, UnpackItem(mod_rel, input_hash, art_name, lp, ip, parts[-1])))

        if dropped:
            print(f"warning: skipped {dropped} archive(s) without unique valid .ilean module metadata", file=sys.stderr)

        def install_one(pair: tuple[Path, UnpackItem]) -> None:
            stage, item = pair
            for sub, dst_dir in (("lib", item.lib_parent), ("ir", item.ir_parent)):
                src_dir = stage / sub
                if src_dir.is_dir():
                    for src in src_dir.iterdir():
                        if src.is_file() and not src.is_symlink():
                            os.replace(src, dst_dir / src.name)
            _clear_hashes(item)

        if tasks:
            with ThreadPoolExecutor(max_workers=min(32, max(1, os.cpu_count() or 8), len(tasks))) as pool:
                list(pool.map(install_one, tasks))
    return skipped, len(tasks)


def fetch_layer(
    *,
    layer: LayerSpec,
    root_dir: Path,
    packages_dir: Path,
    cache_dir: Path,
    unpack: bool,
    force: bool,
    parallel_downloads: int,
    add_shards: int,
    unpack_jobs: int,
    lake_bin: str = "lake",
    leantar_bin: str | None = None,
) -> dict[str, object]:
    target_dir = layer.target_dir.resolve()
    scope = resolve_scope_metadata(work_dir=target_dir, root=root_dir)
    temp_pkg_link: Path | None = None
    created_lake_dir = False
    dep_name = _resolve_manifest_dep_name(root_dir, target_dir)
    if dep_name is None and packages_dir.is_dir() and target_dir != root_dir.resolve():
        link = target_dir / ".lake" / "packages"
        if not link.exists() and not link.is_symlink():
            try:
                created_lake_dir = not (target_dir / ".lake").exists()
                (target_dir / ".lake").mkdir(parents=True, exist_ok=True)
                link.symlink_to(packages_dir.resolve(), target_is_directory=True)
                temp_pkg_link = link
            except OSError:
                pass

    try:
        revs = _candidate_revs(target_dir, layer.rev, DEFAULT_MAX_REVS)
        matched_rev, rev_bytes, mod_bytes = _probe_revision(revs=revs, repo=layer.repo, scope=scope, base_url=layer.base_url)
        version, rev_raw_lines, local_rels = parse_revision_manifest(rev_bytes, matched_rev)
        mod_records, expected_sha = (
            parse_module_manifest(mod_bytes, matched_rev, version, rev_raw_lines) if mod_bytes is not None else ([], {})
        )
        cached_arts, dl_arts = download_artifacts(
            base_url=layer.base_url, repo=layer.repo, artifacts_dir=cache_dir / "artifacts",
            local_rels_by_hash=local_rels, expected_sha256=expected_sha, parallel=parallel_downloads, force=force,
        )
        reg_cached, reg_added = register_outputs(
            target_dir=target_dir, root_dir=root_dir, cache_dir=cache_dir, repo=layer.repo, base_url=layer.base_url,
            outputs_version=version, rev_raw_lines=rev_raw_lines, shards=add_shards, lake_bin=lake_bin, force=force,
        )
        skipped, unpacked, used_bulk = 0, 0, False
        if unpack:
            lt = _find_leantar(target_dir, leantar_bin)
            if mod_records:
                skipped, unpacked = bulk_unpack_modules(
                    target_dir=target_dir, cache_dir=cache_dir, records=mod_records, jobs=unpack_jobs, leantar_bin=lt, force=force
                )
                used_bulk = True
            elif rev_raw_lines:
                skipped, unpacked = bulk_unpack_archive_only(
                    target_dir=target_dir, cache_dir=cache_dir, rev_raw_lines=rev_raw_lines, jobs=unpack_jobs, leantar_bin=lt, force=force
                )
                used_bulk = (skipped + unpacked) > 0
    finally:
        if temp_pkg_link is not None and temp_pkg_link.is_symlink():
            temp_pkg_link.unlink(missing_ok=True)
            if created_lake_dir:
                try:
                    (target_dir / ".lake").rmdir()
                except OSError:
                    pass

    note = f", unpacked {unpacked} ({skipped} up to date)" if used_bulk else " (lazy)"
    print(
        f"[{layer.repo} @ {matched_rev[:12]}] artifacts: {dl_arts} downloaded / {cached_arts} cached; "
        f"outputs: {reg_added} added / {reg_cached} cached{note}",
        file=sys.stderr,
    )
    return {
        "repo": layer.repo, "rev": matched_rev, "bulk_unpack_used": used_bulk,
        "modules_total": len(mod_records) if mod_records else (skipped + unpacked),
        "modules_skipped": skipped, "modules_unpacked": unpacked,
    }


def _git_head(path: Path) -> str | None:
    proc = subprocess.run(["git", "-C", str(path), "rev-parse", "HEAD"], text=True, capture_output=True, check=False)
    rev = proc.stdout.strip().lower()
    return rev if proc.returncode == 0 and REV_RE.fullmatch(rev) else None


def _fetch_mathlib(root_dir: Path, *, force: bool) -> None:
    manifest = root_dir / "lake-manifest.json"
    if manifest.is_file() and '"mathlib"' not in manifest.read_text(encoding="utf-8", errors="ignore"):
        return
    print(f"Fetching Mathlib cache in {root_dir}...", file=sys.stderr)
    env = os.environ.copy()
    env.setdefault("MATHLIB_CACHE_GET_URL", "https://cache.mathlib.org/mathlib4")
    cmd = ["lake", "exe", "mathlib/cache", "get!" if force else "get"]
    rc = subprocess.run(cmd, cwd=str(root_dir), env=env, check=False).returncode
    if rc != 0 and not force:
        rc = subprocess.run(["lake", "exe", "mathlib/cache", "get!"], cwd=str(root_dir), env=env, check=False).returncode
    if rc != 0:
        print(f"warning: Mathlib cache fetch failed in {root_dir}", file=sys.stderr)


def discover_layers(root_dir: Path, *, gcs_base: str, root_repo: str, explicit_repo: bool, skip_tauceti: bool, skip_formal_papers: bool) -> list[LayerSpec]:
    packages_dir = root_dir / ".lake" / "packages"
    layers: list[LayerSpec] = []
    if not skip_tauceti and (tc := packages_dir / "TauCeti").is_dir():
        layers.append(LayerSpec(target_dir=tc, repo=TAUCETI_REPO, base_url=TAUCETI_BASE, rev=_git_head(tc)))
    if not skip_formal_papers:
        dep_found = False
        for name in ("PaperLib", "FormalPapers", "formal-papers"):
            cand = packages_dir / name
            if cand.is_dir() and cand.resolve() != root_dir.resolve():
                dep_found = True
                layers.append(LayerSpec(target_dir=cand, repo=DEFAULT_REPO, base_url=gcs_base, rev=_git_head(cand)))
                break
        if not dep_found or explicit_repo or read_package_name(root_dir) == "FormalPapers":
            layers.append(LayerSpec(target_dir=root_dir, repo=root_repo, base_url=gcs_base, rev=None))
    return layers


def _write_env(*, env_file: Path | None, cache_dir: Path | None, lazy_any: bool) -> None:
    pairs: list[tuple[str, str]] = []
    if cache_dir is not None:
        pairs.append(("LAKE_CACHE_DIR", str(cache_dir)))
    if lazy_any:
        pairs.append(("LAKE_ARTIFACT_CACHE", "true"))
    pairs.append(("LAKE_RESTORE_ARTIFACTS", "true"))
    if env_file is not None:
        env_file.write_text("".join(f"export {k}={shlex.quote(v)}\n" for k, v in pairs), encoding="utf-8")
    if gh_env := os.environ.get("GITHUB_ENV"):
        with open(gh_env, "a", encoding="utf-8") as f:
            for k, v in pairs:
                f.write(f"{k}={v}\n")
    elif env_file is None and lazy_any and os.environ.get("LAKE_ARTIFACT_CACHE") != "true":
        prefix = f"LAKE_CACHE_DIR={shlex.quote(str(cache_dir))} " if cache_dir else ""
        print(
            f"Note: lazy cache populated; build with `{prefix}LAKE_ARTIFACT_CACHE=true "
            "LAKE_RESTORE_ARTIFACTS=true lake build` (or re-run with `--strict` to bulk-unpack upfront).",
            file=sys.stderr,
        )


def parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--lazy", "--no-unpack", dest="mode", action="store_const", const="lazy", help="Skip bulk unpack; Lake unpacks required .oleans at build time (default).")
    mode.add_argument("--strict", dest="mode", action="store_const", const="strict", help="Eagerly bulk-unpack all cache layers upfront via leantar.")
    p.set_defaults(mode="lazy")
    p.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent, help="Workspace root directory.")
    p.add_argument("--cache-dir", type=Path, default=None, help="Override LAKE_CACHE_DIR.")
    p.add_argument("--env-file", type=Path, default=None, help="Write `export LAKE_*=...` lines.")
    p.add_argument("--bucket", default=os.environ.get("FORMAL_PAPERS_CACHE_BUCKET", DEFAULT_BUCKET))
    p.add_argument("--repo", default=None, help=f"Cache repo slug (default: {DEFAULT_REPO}).")
    p.add_argument("--force", action="store_true", help="Re-verify/re-download and force re-unpack.")
    p.add_argument("--skip-mathlib", action="store_true")
    p.add_argument("--skip-tauceti", action="store_true")
    p.add_argument("--skip-formal-papers", action="store_true")
    p.add_argument("--parallel-downloads", type=int, default=int(os.environ.get("FORMAL_PAPERS_CACHE_PARALLEL_DOWNLOADS") or DEFAULT_PARALLEL_DOWNLOADS))
    p.add_argument("--add-shards", type=int, default=int(os.environ.get("FORMAL_PAPERS_CACHE_ADD_SHARDS") or DEFAULT_ADD_SHARDS))
    p.add_argument("--unpack-jobs", type=int, default=min(64, max(4, os.cpu_count() or 8)))
    return p.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    raise_open_file_limit()
    args = parse_args(argv)
    root_dir = args.root.resolve()
    if not (root_dir / "lakefile.toml").is_file() and not (root_dir / "lakefile.lean").is_file():
        raise CacheError(f"No lakefile.toml or lakefile.lean found in {root_dir}")

    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        os.environ["PATH"] = f"{elan_bin}{os.pathsep}{os.environ.get('PATH', '')}"

    if not args.skip_mathlib:
        _fetch_mathlib(root_dir, force=args.force)

    packages_dir = root_dir / ".lake" / "packages"
    if not (packages_dir / "TauCeti").is_dir() and shutil.which("lake"):
        subprocess.run(["lake", "resolve-deps"], cwd=str(root_dir), check=False)

    explicit_repo = args.repo is not None or bool(os.environ.get("FORMAL_PAPERS_CACHE_REPOSITORY"))
    root_repo = validate_repo_slug(args.repo or os.environ.get("FORMAL_PAPERS_CACHE_REPOSITORY") or DEFAULT_REPO)
    gcs_base = f"https://storage.googleapis.com/{normalize_bucket_name(args.bucket)}"

    layers = discover_layers(
        root_dir, gcs_base=gcs_base, root_repo=root_repo, explicit_repo=explicit_repo,
        skip_tauceti=args.skip_tauceti, skip_formal_papers=args.skip_formal_papers,
    )
    if not layers:
        return 0

    custom_cache = args.cache_dir.resolve() if args.cache_dir else (Path(os.environ["LAKE_CACHE_DIR"]).resolve() if os.environ.get("LAKE_CACHE_DIR") else None)
    if custom_cache is not None:
        custom_cache.mkdir(parents=True, exist_ok=True)
    toolchain = None
    try:
        toolchain = read_toolchain(root_dir, root_dir)
    except (CacheError, OSError):
        pass
    cache_dir = discover_lake_cache_dir(explicit=str(custom_cache) if custom_cache else None, toolchain=toolchain, work_dir=root_dir)
    unpack = args.mode == "strict"
    hit_any = False
    lazy_any = False
    for layer in layers:
        try:
            res = fetch_layer(
                layer=layer, root_dir=root_dir, packages_dir=packages_dir, cache_dir=cache_dir,
                unpack=unpack, force=args.force, parallel_downloads=args.parallel_downloads,
                add_shards=args.add_shards, unpack_jobs=args.unpack_jobs,
            )
            hit_any = True
            if not res["bulk_unpack_used"]:
                lazy_any = True
        except CacheError as exc:
            print(f"warning: {layer.repo} cache miss ({exc}); falling back to source build.", file=sys.stderr)

    if hit_any:
        _write_env(env_file=args.env_file, cache_dir=custom_cache, lazy_any=lazy_any)
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except CacheError as exc:
        print(f"error: {exc}", file=sys.stderr)
        raise SystemExit(1)
