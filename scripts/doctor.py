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

"""Preflight doctor, period-repo router, scaffolder, and PR hygiene checker for Formal Papers.

Designed to work both from a local checkout and standalone (piped directly from
GitHub raw before cloning):

    curl -fsSL https://raw.githubusercontent.com/google-deepmind/formal-papers/main/scripts/doctor.py \
      | python3 - check --arxiv 2407.14091

Subcommands:
  route     Compute deterministic `formal-papers-<period>` repo, subpath, mod_id, and branch.
  check     Verify host tools, GitHub auth, duplicate work, and arXiv license eligibility.
  scaffold  Initialize a standalone work package inside `formal-papers-<period>/<subdir>/`
            with `.gitignore` excluding local `.source/` and `source/` files.
  check-pr  Audit git changes before opening a PR (blocks committed `.source/` / `source/`
            files, `.lake/`, `PROGRESS.md`, `ERRATA*.md`, legacy sidecars, umbrella files,
            and out-of-scope edits).
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

DEFAULT_ORG = "google-deepmind"
DEFAULT_HUB_REPO = "google-deepmind/formal-papers"
DEFAULT_PINNED_REV = "v4.36.0"
DEFAULT_TOOLCHAIN = "leanprover/lean4:v4.36.0"
DEFAULT_UPSTREAM_PKG_NAME = "PaperLib"

MIN_GIT_VERSION = (2, 25)
MIN_PYTHON_VERSION = (3, 10)
RECOMMENDED_MAX_MAP_COUNT = 1_048_576
RECOMMENDED_FREE_GB = 15.0

USER_AGENT = "FormalPapersDoctor/1.0 (+https://github.com/google-deepmind/formal-papers)"

_MODERN_ARXIV_RE = re.compile(r"^(\d{2})(\d{2})\.(\d{4,5})$")
_LEGACY_ARXIV_RE = re.compile(r"^([a-zA-Z-]+)[/_](\d{2})(\d{2})(\d{3})$")
_VERSION_SUFFIX_RE = re.compile(r"(v\d+)$", re.IGNORECASE)
_GIT_VERSION_RE = re.compile(r"(\d+)\.(\d+)(?:\.(\d+))?")

_FORBIDDEN_PR_PATTERNS: tuple[tuple[re.Pattern[str], str], ...] = (
    (
        re.compile(r"(^|/)\.source(/|$)"),
        "PRs must NOT commit raw manuscript source files (`.source/**`). Keep sources local/gitignored.",
    ),
    (
        re.compile(r"(^|/)source/Papers(/|$)"),
        "PRs must NOT commit paper source files (`source/Papers/**`). Keep sources local/gitignored.",
    ),
    (
        re.compile(r"(^|/)\.lake(/|$)"),
        "Do not commit `.lake/` build or package artifacts.",
    ),
    (
        re.compile(r"(^|/)PROGRESS\.md$"),
        "Delete temporary `PROGRESS.md` scratch files before opening a PR.",
    ),
    (
        re.compile(r"(^|/)ERRATA[^/]*\.md$", re.IGNORECASE),
        "Never commit standalone `ERRATA*.md` files; document repairable notes under `## Formalization Notes` in `README.md`.",
    ),
    (
        re.compile(r"(^|/)(SOURCE_LICENSE\.txt|arxiv_metadata\.json|SOURCE_METADATA\.json)$"),
        "Legacy source sidecars are forbidden; metadata belongs in `formalization.yaml`.",
    ),
    (
        re.compile(r"\.(olean|olean\.server|olean\.private|ilean|trace|hash)$"),
        "Do not commit compiled Lean/Lake build artifacts.",
    ),
)

_PERMISSIVE_LICENSE_SUBSTRINGS = (
    "creativecommons.org/licenses/by/4.0",
    "creativecommons.org/licenses/by/3.0",
    "creativecommons.org/licenses/by/2.0",
    "creativecommons.org/publicdomain/zero/1.0",
    "spdx.org/licenses/apache-2.0",
    "spdx.org/licenses/mit",
    "spdx.org/licenses/bsd",
)

_EXCLUDED_LICENSE_SUBSTRINGS = (
    "by-nc",
    "by-nd",
    "by-sa",
)


@dataclass(frozen=True)
class PaperRoute:
    """Deterministic period-repository and directory routing for a standalone work package."""

    arxiv_id: str
    requested_version: str
    category: str
    slug: str
    mod_id: str
    pkg_name: str
    lib_name: str
    lean_module: str
    year: int
    target_repo: str
    target_repo_name: str
    target_repo_url: str
    subdir: str
    branch: str


@dataclass(frozen=True)
class CheckResult:
    """Single preflight check outcome."""

    name: str
    status: str  # "PASS", "WARN", "FAIL", "INFO"
    detail: str
    remediation: str = ""


def period_repo_for_year(year: int) -> str:
    """Maps a publication year to its canonical `formal-papers-<period>` repository name.

    - `year >= 2000`: annual (`formal-papers-2000`, ..., `formal-papers-2026`, ...)
    - `1900 <= year <= 1999`: decade (`formal-papers-1900s`, ..., `formal-papers-1990s`)
    - `1500 <= year <= 1899`: century (`formal-papers-1500s`, ..., `formal-papers-1800s`)
    - `year < 1500`: `formal-papers-pre1500`
    """
    if year >= 2000:
        return f"formal-papers-{year}"
    if year >= 1900:
        return f"formal-papers-{(year // 10) * 10}s"
    if year >= 1500:
        return f"formal-papers-{(year // 100) * 100}s"
    return "formal-papers-pre1500"


def _repo_root_if_local() -> Path | None:
    """Returns repo root when doctor.py is executed from inside a checkout."""
    try:
        script_path = Path(__file__).resolve()
    except OSError:
        return None
    if not script_path.is_file():
        return None
    root = script_path.parent.parent
    if (root / "lakefile.toml").is_file() and (root / "lean-toolchain").is_file():
        return root
    return None


def detect_upstream_defaults(formal_papers_dir: Path | None = None) -> tuple[str, str]:
    """Detects `(lean_toolchain, paperlib_require_name)` from a formal-papers checkout if available."""
    root = formal_papers_dir or _repo_root_if_local()
    toolchain = DEFAULT_TOOLCHAIN
    if root is not None:
        tc_file = root / "lean-toolchain"
        if tc_file.is_file():
            raw_tc = tc_file.read_text(encoding="utf-8").strip()
            if raw_tc:
                toolchain = raw_tc
    return toolchain, DEFAULT_UPSTREAM_PKG_NAME


def normalize_arxiv_input(raw: str) -> tuple[str, str]:
    """Extracts `(canonical_arxiv_id, requested_version)` from an arXiv ID, URL, or slug."""
    s = raw.strip()
    s = re.sub(r"^https?://(?:www\.)?arxiv\.org/(?:abs|pdf|src|e-print)/", "", s, flags=re.IGNORECASE)
    s = re.sub(r"\.pdf$", "", s, flags=re.IGNORECASE)
    s = re.sub(r"^arXiv:", "", s, flags=re.IGNORECASE)
    if s.startswith("arxiv-"):
        s = s[len("arxiv-") :]
    requested_version = ""
    vm = _VERSION_SUFFIX_RE.search(s)
    if vm:
        requested_version = vm.group(1).lower()
        if not re.fullmatch(r"v[1-9]\d*", requested_version):
            raise ValueError(
                f"Unrecognized arXiv version in {raw!r}. Expected `v<N>` with N >= 1 (e.g. 'v1')."
            )
        s = s[: vm.start()]
    s = s.strip("/")
    m_mod = _MODERN_ARXIV_RE.match(s)
    if m_mod:
        return f"{m_mod.group(1)}{m_mod.group(2)}.{m_mod.group(3)}", requested_version
    m_leg = _LEGACY_ARXIV_RE.match(s)
    if m_leg:
        return f"{m_leg.group(1)}/{m_leg.group(2)}{m_leg.group(3)}{m_leg.group(4)}", requested_version
    raise ValueError(
        f"Unrecognized arXiv identifier {raw!r}. Expected e.g. '2407.14091', "
        "'https://arxiv.org/abs/2407.14091', or 'math/0405341'."
    )


def compute_paper_route(
    *,
    arxiv: str = "",
    slug: str = "",
    year: int | None = None,
    category: str = "journals",
    org: str = DEFAULT_ORG,
) -> PaperRoute:
    """Computes deterministic `formal-papers-<period>` repo, subpath, and Lean identifiers.

    Matches `scripts/new_work.py::scaffold_work` and `README.md` 1-to-1.
    """
    if arxiv:
        clean_aid, req_ver = normalize_arxiv_input(arxiv)
        m_mod = _MODERN_ARXIV_RE.match(clean_aid)
        if m_mod:
            resolved_year = 2000 + int(m_mod.group(1))
        else:
            m_leg = _LEGACY_ARXIV_RE.match(clean_aid)
            assert m_leg is not None
            yy_int = int(m_leg.group(2))
            resolved_year = 1900 + yy_int if yy_int >= 91 else 2000 + yy_int
        dir_id = clean_aid.replace("/", "-")
        eff_cat = "arxiv"
        resolved_slug = slug.strip() or f"arxiv-{dir_id}"
        mod_id = "arxiv_" + re.sub(r"[^a-zA-Z0-9]+", "_", clean_aid)
        year_prefix = f"{resolved_year}/" if resolved_year < 2000 else ""
        subdir = f"{year_prefix}{eff_cat}/{dir_id}"
    else:
        clean_aid = ""
        req_ver = ""
        raw_slug = slug.strip()
        if not raw_slug:
            raise ValueError("Provide --arxiv <id> or --slug <slug> --year <YYYY>.")
        work_id = re.sub(r"[^a-zA-Z0-9_-]+", "-", raw_slug).strip("-")
        if not work_id or not re.search(r"[a-zA-Z0-9]", work_id):
            raise ValueError(f"Slug must contain at least one alphanumeric character: {slug!r}")
        if year is None:
            raise ValueError("--year <YYYY> is required when routing a non-arXiv work by --slug.")
        allowed_cats = (
            "journals",
            "books",
            "other",
        )
        if category not in allowed_cats:
            raise ValueError(
                f"Invalid --category {category!r}; expected one of {', '.join(allowed_cats)}."
            )
        resolved_year = year
        eff_cat = category
        dir_id = ""
        if not dir_id:
            dir_id = work_id
            resolved_slug = work_id
            mod_id = re.sub(r"[^a-zA-Z0-9]+", "_", work_id)
        year_label = f"bce{abs(resolved_year)}" if resolved_year < 0 else str(resolved_year)
        year_prefix = f"{year_label}/" if resolved_year < 2000 else ""
        subdir = f"{year_prefix}{eff_cat}/{dir_id}"

    repo_name = period_repo_for_year(resolved_year)
    pkg_name = re.sub(r"[^a-zA-Z0-9_-]+", "-", resolved_slug).strip("-")
    lib_name = f"Papers_{mod_id}"
    lean_module = f"Papers.{mod_id}"
    target_repo = f"{org}/{repo_name}"
    target_repo_url = f"https://github.com/{target_repo}"
    branch = f"formalize/{resolved_slug}"

    return PaperRoute(
        arxiv_id=clean_aid,
        requested_version=req_ver,
        category=eff_cat,
        slug=resolved_slug,
        mod_id=mod_id,
        pkg_name=pkg_name,
        lib_name=lib_name,
        lean_module=lean_module,
        year=resolved_year,
        target_repo=target_repo,
        target_repo_name=repo_name,
        target_repo_url=target_repo_url,
        subdir=subdir,
        branch=branch,
    )


def _run_cmd(cmd: list[str], *, cwd: Path | None = None, timeout: int = 20) -> tuple[int, str, str]:
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd) if cwd else None,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        return proc.returncode, proc.stdout.strip(), proc.stderr.strip()
    except FileNotFoundError:
        return 127, "", f"command not found: {cmd[0]}"
    except subprocess.TimeoutExpired:
        return 124, "", f"timed out after {timeout}s"


def _http_get_text(url: str, *, timeout: int = 15) -> tuple[int, str]:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return int(resp.status), resp.read().decode("utf-8", errors="replace")
    except urllib.error.HTTPError as exc:
        body = ""
        try:
            body = exc.read().decode("utf-8", errors="replace")
        except Exception:
            pass
        return int(exc.code), body
    except Exception as exc:
        return 0, str(exc)


def parse_arxiv_oai_xml(xml_text: str) -> dict[str, object]:
    """Parses arXiv OAI-PMH `arXivRaw` XML into `{title, license, latest_version, categories}`."""
    root = ET.fromstring(xml_text)
    ns = {
        "oai": "http://www.openarchives.org/OAI/2.0/",
        "raw": "http://arxiv.org/OAI/arXivRaw/",
    }
    err_el = root.find("oai:error", ns)
    if err_el is not None:
        return {"error": err_el.attrib.get("code", "unknown"), "detail": (err_el.text or "").strip()}

    rec = root.find(".//raw:arXivRaw", ns)
    if rec is None:
        return {"error": "missing_record", "detail": "No arXivRaw element in OAI-PMH response."}

    title = re.sub(r"\s+", " ", (rec.findtext("raw:title", "", ns) or "")).strip()
    lic = (rec.findtext("raw:license", "", ns) or "").strip()
    categories = (rec.findtext("raw:categories", "", ns) or "").strip()
    versions = [v.attrib.get("version", "") for v in rec.findall("raw:version", ns) if v.attrib.get("version")]
    latest_version = versions[-1] if versions else ""
    return {
        "title": title,
        "license": lic,
        "categories": categories,
        "versions": versions,
        "latest_version": latest_version,
    }


def classify_arxiv_license(license_url: str) -> CheckResult:
    """Classifies an arXiv OAI-PMH license URL for external Formal Papers eligibility."""
    low = (license_url or "").strip().lower()
    if not low:
        return CheckResult(
            "arxiv_license",
            "WARN",
            "arXiv OAI-PMH returned no license URI (typically legacy non-exclusive arXiv-1.0).",
            "Confirm with your human whether they are an author/copyright holder (required for arXiv-1.0).",
        )
    if any(bad in low for bad in _EXCLUDED_LICENSE_SUBSTRINGS):
        return CheckResult(
            "arxiv_license",
            "FAIL",
            f"Excluded license for external third-party PRs: {license_url}",
            "Choose a CC BY / CC0 / Apache-2.0 / MIT / BSD paper, or confirm author-owned licensing.",
        )
    if any(ok in low for ok in _PERMISSIVE_LICENSE_SUBSTRINGS):
        return CheckResult(
            "arxiv_license",
            "PASS",
            f"Permissive license eligible for external contribution: {license_url}",
        )
    if "nonexclusive-distrib" in low:
        return CheckResult(
            "arxiv_license",
            "WARN",
            f"arXiv non-exclusive distribution license (`arXiv-1.0`): {license_url}",
            "Allowed only if your human is an author/copyright holder (under Google CLA). Ask before proceeding.",
        )
    return CheckResult(
        "arxiv_license",
        "WARN",
        f"Unrecognized license URI: {license_url}",
        "Verify permissive derivative rights before formalizing.",
    )


def check_host_environment(workspace: Path | None = None) -> tuple[list[CheckResult], bool]:
    """Checks local toolchain, git, curl, gh auth, Linux mmap limit, and free disk space."""
    results: list[CheckResult] = []
    has_gh = False

    py_ver = sys.version_info[:2]
    if py_ver >= MIN_PYTHON_VERSION:
        results.append(CheckResult("python3", "PASS", f"Python {py_ver[0]}.{py_ver[1]}"))
    else:
        results.append(
            CheckResult(
                "python3",
                "FAIL",
                f"Python {py_ver[0]}.{py_ver[1]} is older than required {MIN_PYTHON_VERSION[0]}.{MIN_PYTHON_VERSION[1]}+.",
                "Install Python 3.10 or newer.",
            )
        )

    rc, out, err = _run_cmd(["git", "--version"])
    if rc == 0:
        m = _GIT_VERSION_RE.search(out)
        if m:
            gv = (int(m.group(1)), int(m.group(2)))
            if gv >= MIN_GIT_VERSION:
                results.append(CheckResult("git", "PASS", out))
            else:
                results.append(
                    CheckResult(
                        "git",
                        "WARN",
                        f"{out} (sparse cone checkout recommends git >= {MIN_GIT_VERSION[0]}.{MIN_GIT_VERSION[1]}).",
                        "Upgrade git if sparse-checkout cone commands fail.",
                    )
                )
        else:
            results.append(CheckResult("git", "PASS", out))
    else:
        results.append(CheckResult("git", "FAIL", err or "git not found.", "Install git >= 2.25."))

    curl_path = shutil.which("curl")
    if curl_path:
        results.append(CheckResult("curl", "PASS", curl_path))
    else:
        results.append(CheckResult("curl", "FAIL", "curl not found on PATH.", "Install curl."))

    gh_path = shutil.which("gh")
    if not gh_path:
        results.append(
            CheckResult(
                "gh",
                "FAIL",
                "GitHub CLI (`gh`) not found on PATH.",
                "Install gh (https://cli.github.com/) and ask your human to run `gh auth login`.",
            )
        )
    else:
        rc, out, err = _run_cmd(["gh", "auth", "status", "--hostname", "github.com"])
        if rc == 0:
            has_gh = True
            summary = next(
                (ln.strip() for ln in (out + "\n" + err).splitlines() if "Logged in" in ln or "account" in ln),
                "Authenticated to github.com",
            )
            results.append(CheckResult("gh", "PASS", summary))
        else:
            results.append(
                CheckResult(
                    "gh",
                    "FAIL",
                    "GitHub CLI is installed but not authenticated to github.com.",
                    "Ask your human to run `gh auth login` (do not try to log in without them).",
                )
            )

    elan_path = shutil.which("elan") or (
        str(Path.home() / ".elan/bin/elan") if (Path.home() / ".elan/bin/elan").is_file() else ""
    )
    lake_path = shutil.which("lake") or (
        str(Path.home() / ".elan/bin/lake") if (Path.home() / ".elan/bin/lake").is_file() else ""
    )
    if elan_path and lake_path:
        results.append(CheckResult("elan/lake", "PASS", f"elan={elan_path}, lake={lake_path}"))
    else:
        results.append(
            CheckResult(
                "elan/lake",
                "FAIL",
                f"Missing Lean toolchain manager (elan={elan_path or 'missing'}, lake={lake_path or 'missing'}).",
                "Install elan: curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y",
            )
        )

    probe_path = shutil.which("lean-probe")
    if probe_path:
        results.append(CheckResult("lean-probe", "PASS", f"Optional fast Lean server found: {probe_path}"))
    else:
        results.append(
            CheckResult(
                "lean-probe",
                "INFO",
                "Optional `lean-probe` (lean-beam) not installed; fall back to scoped `lake build --no-ansi -q <Target>`.",
            )
        )

    mmap_file = Path("/proc/sys/vm/max_map_count")
    if mmap_file.is_file():
        try:
            val = int(mmap_file.read_text(encoding="utf-8").strip())
            if val >= RECOMMENDED_MAX_MAP_COUNT:
                results.append(CheckResult("vm.max_map_count", "PASS", str(val)))
            else:
                results.append(
                    CheckResult(
                        "vm.max_map_count",
                        "WARN",
                        f"{val} (< {RECOMMENDED_MAX_MAP_COUNT}; large Mathlib+TauCeti+PaperLib .olean maps can OOM).",
                        f"Raise with: sudo sysctl -w vm.max_map_count={RECOMMENDED_MAX_MAP_COUNT}",
                    )
                )
        except ValueError:
            pass

    ws = (workspace or Path.cwd()).resolve()
    while not ws.exists() and ws.parent != ws:
        ws = ws.parent
    usage = shutil.disk_usage(ws)
    free_gb = usage.free / (1024**3)
    if free_gb >= RECOMMENDED_FREE_GB:
        results.append(CheckResult("disk_space", "PASS", f"{free_gb:.1f} GB free at {ws}"))
    else:
        results.append(
            CheckResult(
                "disk_space",
                "WARN",
                f"Only {free_gb:.1f} GB free at {ws} (recommend >= {RECOMMENDED_FREE_GB:.0f} GB for Lean caches).",
                "Free disk space or clone into a larger volume before fetching caches.",
            )
        )

    return results, has_gh


def check_remote_paper_status(
    route: PaperRoute,
    *,
    has_gh: bool,
    skip_license: bool = False,
    allow_existing: bool = False,
) -> list[CheckResult]:
    """Checks GitHub for target period repo, duplicate path, open PRs, and arXiv OAI-PMH license."""
    results: list[CheckResult] = []

    repo_exists: bool | None = None
    if has_gh:
        rc, _, err_txt = _run_cmd(["gh", "api", f"repos/{route.target_repo}"])
        if rc == 0:
            repo_exists = True
        elif "404" in err_txt:
            repo_exists = False
    else:
        code, _ = _http_get_text(f"https://api.github.com/repos/{route.target_repo}")
        if code == 200:
            repo_exists = True
        elif code == 404:
            repo_exists = False

    if repo_exists is True:
        results.append(CheckResult("target_repo", "PASS", f"Found `{route.target_repo}` on GitHub."))
        path_exists: bool | None = None
        if has_gh:
            rc_p, _, err_p = _run_cmd(["gh", "api", f"repos/{route.target_repo}/contents/{route.subdir}"])
            if rc_p == 0:
                path_exists = True
            elif "404" in err_p:
                path_exists = False
        else:
            code_p, _ = _http_get_text(f"https://api.github.com/repos/{route.target_repo}/contents/{route.subdir}")
            if code_p == 200:
                path_exists = True
            elif code_p == 404:
                path_exists = False

        if path_exists is True:
            results.append(
                CheckResult(
                    "existing_paper",
                    "INFO" if allow_existing else "FAIL",
                    f"`{route.target_repo}/{route.subdir}` already exists.",
                    ""
                    if allow_existing
                    else "Pass --allow-existing if you intend to improve/revisit an existing formalization.",
                )
            )
        elif path_exists is False:
            results.append(
                CheckResult(
                    "existing_paper",
                    "PASS",
                    f"`{route.target_repo}/{route.subdir}` is unclaimed.",
                )
            )
        else:
            results.append(
                CheckResult(
                    "existing_paper",
                    "WARN",
                    f"Could not verify whether `{route.target_repo}/{route.subdir}` exists (API error/rate limit).",
                )
            )
    elif repo_exists is False:
        results.append(
            CheckResult(
                "target_repo",
                "WARN",
                f"Repository `{route.target_repo}` is not yet live on GitHub (HTTP 404).",
                "Verify the target period repository name or check whether it has been published yet.",
            )
        )
    else:
        results.append(
            CheckResult(
                "target_repo",
                "WARN",
                f"Could not query GitHub API for `{route.target_repo}` (network/rate-limit).",
            )
        )

    if repo_exists is True and has_gh:
        query = route.arxiv_id or route.slug
        rc_pr, out_pr, _ = _run_cmd(
            [
                "gh",
                "pr",
                "list",
                "--repo",
                route.target_repo,
                "--state",
                "open",
                "--search",
                query,
                "--json",
                "number,title,url",
                "--limit",
                "10",
            ]
        )
        if rc_pr == 0 and out_pr:
            try:
                prs = json.loads(out_pr)
            except json.JSONDecodeError:
                prs = []
            if prs:
                summary = "; ".join(f"#{p['number']} ({p['url']})" for p in prs[:5])
                results.append(
                    CheckResult(
                        "open_prs",
                        "WARN" if allow_existing else "FAIL",
                        f"Open PR(s) already mention `{query}` on `{route.target_repo}`: {summary}",
                        "Inspect those PR(s) before starting to avoid duplicating in-flight work.",
                    )
                )
            else:
                results.append(
                    CheckResult(
                        "open_prs",
                        "PASS",
                        f"No open PRs mentioning `{query}` on `{route.target_repo}`.",
                    )
                )

    if route.arxiv_id and not skip_license:
        oai_url = (
            "https://export.arxiv.org/oai2?verb=GetRecord&metadataPrefix=arXivRaw&identifier="
            + urllib.parse.quote(f"oai:arXiv.org:{route.arxiv_id}", safe=":/")
        )
        code, body = _http_get_text(oai_url)
        if code == 200 and body:
            try:
                meta = parse_arxiv_oai_xml(body)
            except ET.ParseError as exc:
                results.append(
                    CheckResult("arxiv_license", "WARN", f"Failed to parse arXiv OAI-PMH XML: {exc}")
                )
            else:
                if "error" in meta:
                    results.append(
                        CheckResult(
                            "arxiv_license",
                            "FAIL",
                            f"arXiv OAI-PMH error `{meta['error']}`: {meta.get('detail', '')}",
                            "Verify the arXiv ID is valid and non-withdrawn.",
                        )
                    )
                else:
                    ver_note = f" (latest {meta['latest_version']})" if meta.get("latest_version") else ""
                    title = str(meta.get("title", ""))
                    if title:
                        results.append(
                            CheckResult("arxiv_metadata", "INFO", f"arXiv:{route.arxiv_id}{ver_note}: {title}")
                        )
                    results.append(classify_arxiv_license(str(meta.get("license", ""))))
        else:
            results.append(
                CheckResult(
                    "arxiv_license",
                    "WARN",
                    f"Could not fetch arXiv OAI-PMH metadata (HTTP {code}).",
                    "Re-run when online or let `prepare_source.py --arxiv` verify the license.",
                )
            )

    return results


def render_paper_lakefile(
    route: PaperRoute,
    *,
    formal_papers_repo: str = DEFAULT_HUB_REPO,
    formal_papers_rev: str = DEFAULT_PINNED_REV,
    upstream_pkg_name: str = DEFAULT_UPSTREAM_PKG_NAME,
    paperlib_url: str = "",
) -> str:
    """Renders the canonical standalone `lakefile.toml` matching `scripts/new_work.py`."""
    git_url = paperlib_url.strip() or f"https://github.com/{formal_papers_repo}"
    return (
        f'name = "{route.pkg_name}"\n'
        f'defaultTargets = ["{route.lib_name}"]\n'
        "platformIndependent = true\n"
        "enableArtifactCache = true\n"
        "restoreAllArtifacts = true\n"
        "\n"
        "[leanOptions]\n"
        "pp.unicode.fun = true\n"
        "autoImplicit = false\n"
        "relaxedAutoImplicit = false\n"
        "maxSynthPendingDepth = 3\n"
        "warn.sorry = true\n"
        "warningAsError = true\n"
        "weak.linter.flexible = true\n"
        "weak.linter.mathlibStandardSet = true\n"
        "weak.linter.sorryStatement = true\n"
        "weak.linter.structurePropField = true\n"
        "weak.linter.style.header = false\n"
        "weak.linter.style.longFile = 1500\n"
        "weak.linter.style.longFileDefValue = 1500\n"
        "\n"
        "[[require]]\n"
        f'name = "{upstream_pkg_name}"\n'
        f'git = "{git_url}"\n'
        f'rev = "{formal_papers_rev}"\n'
        "\n"
        "[[lean_lib]]\n"
        f'name = "{route.lib_name}"\n'
        "roots = []\n"
        f'globs = ["Papers.{route.mod_id}.+"]\n'
    )


def render_paper_gitignore() -> str:
    """Renders `.gitignore` for a standalone work package, excluding local manuscript sources."""
    return (
        "# Lake build artifacts and dependency checkouts\n"
        "/.lake/\n"
        "*.olean\n"
        "*.olean.server\n"
        "*.olean.private\n"
        "*.ilean\n"
        "*.trace\n"
        "*.hash\n"
        "*.tmp\n"
        "\n"
        "# PRs must NEVER commit raw manuscript source files (staged locally only)\n"
        "/.source/\n"
        "/source/\n"
        "\n"
        "# Scratch / disallowed files\n"
        "PROGRESS.md\n"
        "Papers/*/PROGRESS.md\n"
        "ERRATA*.md\n"
        "Papers/*/ERRATA*.md\n"
        "__pycache__/\n"
        "*.pyc\n"
    )


def _render_starter_formalization_yaml(route: PaperRoute, *, source_url: str = "") -> str:
    """Renders a schema-valid v0.4 `formalization.yaml` starter (standalone mode)."""
    src_id = f"arxiv:{route.arxiv_id}" if route.arxiv_id else route.slug
    url = source_url or (
        f"https://arxiv.org/abs/{route.arxiv_id}{route.requested_version}"
        if route.arxiv_id
        else "https://example.org/source"
    )
    lines = [
        "# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json",
        "",
        'version: "v0.4"',
        "",
        "project:",
        f'  name: "{route.slug}"',
        f'  description: "Lean 4 formalization of {src_id}."',
        "  authors:",
        '    - "Formal Papers Contributor"',
        '  license: "Apache-2.0"',
        "",
        "sources:",
        f'  - title: "{src_id}"',
        "    authors:",
        '      - "Source Author"',
        f'    id: "{src_id}"',
        '    type: "article"',
        '    relationship: "formalizes"',
        '    license: "CC-BY-4.0"',
        '    license_url: "https://creativecommons.org/licenses/by/4.0/"',
        '    author_endorsement: "not-contacted"',
        f"    year: {route.year}",
        f'    url: "{url}"',
        f'    source_category: "{route.category}"',
    ]
    if route.arxiv_id:
        if not route.requested_version or not re.fullmatch(r"v[1-9]\d*", route.requested_version):
            raise ValueError(
                f"arXiv paper {route.arxiv_id!r} requires a verified version (e.g. '{route.arxiv_id}v1')."
            )
        lines.append(f'    arxiv: "{route.arxiv_id}"')
        lines.append(f'    arxiv_version: "{route.requested_version}"')
    lines.extend(
        [
            "",
            "related_formalizations:",
            f'  - id: "https://github.com/{DEFAULT_HUB_REPO}"',
            '    relationship: "builds-on"',
            '  - id: "https://github.com/leanprover-community/mathlib4"',
            '    relationship: "builds-on"',
            "",
            "automation:",
            "  methods:",
            '    - method: "autonomous"',
            "",
            "status:",
            "  sorry_count: 0",
            "  sorry_in_definitions: 0",
            "",
            "review:",
            '  status: "agent-reviewed"',
        ]
    )
    return "\n".join(lines) + "\n"


def _render_starter_version_notice(route: PaperRoute) -> str:
    """Renders the canonical source-version notice matching `formalization_yaml` (stdlib-only)."""
    link = "[`formalization.yaml`](formalization.yaml)"
    tail = "Any remarks here refer only to our attempt to formalize this specific version."
    if route.arxiv_id or route.category == "arxiv":
        lead = (
            f"This formalization is of {route.requested_version} of the paper on arXiv — see {link} for details."
            if route.requested_version
            else f"This formalization is of a specific arXiv version of the paper — see {link} for details."
        )
        return (
            f"> {lead} The author(s) may have revised or updated the work since then on arXiv "
            f"or elsewhere, e.g. a journal publication. {tail}"
        )
    if route.category == "books":
        return (
            f"> This formalization is of the specific edition of the work recorded in {link}. "
            f"Other editions, translations, or subsequent revisions may differ. {tail}"
        )
    if route.category == "journals":
        return (
            f"> This formalization is of the published version of the paper — see {link} for details. "
            "The author(s) may have revised or updated the work since then, e.g. in a "
            f"subsequent revision or extended publication. {tail}"
        )
    return (
        f"> This formalization is of the specific version of the work recorded in {link}. "
        "The author(s) may have revised or updated the work since then or published a "
        f"newer version elsewhere. {tail}"
    )


def _render_starter_readme(route: PaperRoute, *, source_url: str = "") -> str:
    src_id = f"arxiv:{route.arxiv_id}" if route.arxiv_id else route.slug
    url = source_url or (
        f"https://arxiv.org/abs/{route.arxiv_id}{route.requested_version}"
        if route.arxiv_id
        else "https://example.org/source"
    )
    version_notice = _render_starter_version_notice(route)
    return (
        f"# Formalization of `{src_id}`\n\n"
        f"{version_notice}\n\n"
        "## Source & Attribution\n\n"
        f"- **Source:** <{url}>\n"
        "- **License:** `CC-BY-4.0` (Lean 4 formalization licensed under Apache-2.0)\n\n"
        "## Main Results\n\n"
        "| Source Result | Lean Declaration |\n"
        "| :--- | :--- |\n"
        f"| Theorem 1 | `Papers.{route.mod_id}.main_theorem` |\n"
    )


def _render_starter_main_lean(route: PaperRoute) -> str:
    return (
        "module\n\n"
        f"namespace Papers.{route.mod_id}\n\n"
        "-- Replace with formalized definitions and theorems.\n\n"
        f"end Papers.{route.mod_id}\n"
    )


def scaffold_paper_package(
    route: PaperRoute,
    repo_dir: Path,
    *,
    toolchain: str = "",
    formal_papers_repo: str = DEFAULT_HUB_REPO,
    formal_papers_rev: str = DEFAULT_PINNED_REV,
    upstream_pkg_name: str = "",
    paperlib_url: str = "",
    formal_papers_dir: Path | None = None,
    source_url: str = "",
    force: bool = False,
) -> dict[str, object]:
    """Scaffolds `<repo_dir>/<route.subdir>/` matching `scripts/new_work.py` + `.gitignore`."""
    detected_tc, detected_pkg = detect_upstream_defaults(formal_papers_dir)
    final_tc = toolchain.strip() or detected_tc
    final_pkg = upstream_pkg_name.strip() or detected_pkg

    pkg_dir = (repo_dir / route.subdir).resolve()
    if route.arxiv_id and not route.requested_version:
        inferred_ver = ""
        if source_url:
            m_url = re.fullmatch(
                rf"https?://(?:www\.|export\.)?arxiv\.org/(?:abs|pdf|html|e-print|src)/"
                rf"{re.escape(route.arxiv_id)}(v[1-9]\d*)(?:\.pdf)?/?",
                source_url.strip(),
                flags=re.IGNORECASE,
            )
            if m_url:
                inferred_ver = m_url.group(1).lower()
        if not inferred_ver and (marker := pkg_dir / ".source" / ".arxiv_version").is_file():
            cand = marker.read_text(encoding="utf-8", errors="replace").strip().lower()
            if re.fullmatch(r"v[1-9]\d*", cand):
                inferred_ver = cand
        if not inferred_ver:
            raise ValueError(
                f"Refusing to scaffold unversioned arXiv paper {route.arxiv_id!r}: pass an explicit "
                f"version (e.g. `--arxiv {route.arxiv_id}v1`) or stage `.source/.arxiv_version` first."
            )
        route = dataclasses.replace(route, requested_version=inferred_ver)
    papers_dir = pkg_dir / "Papers" / route.mod_id
    if not force and papers_dir.is_dir() and any(papers_dir.rglob("*.lean")):
        raise FileExistsError(
            f"Refusing to overwrite existing Lean files under {papers_dir}. Pass --force to override."
        )

    pkg_dir.mkdir(parents=True, exist_ok=True)
    papers_dir.mkdir(parents=True, exist_ok=True)

    files_to_write: dict[Path, str] = {
        pkg_dir / "lean-toolchain": final_tc + "\n",
        pkg_dir / "lakefile.toml": render_paper_lakefile(
            route,
            formal_papers_repo=formal_papers_repo,
            formal_papers_rev=formal_papers_rev,
            upstream_pkg_name=final_pkg,
            paperlib_url=paperlib_url,
        ),
        pkg_dir / ".gitignore": render_paper_gitignore(),
        pkg_dir / "formalization.yaml": _render_starter_formalization_yaml(route, source_url=source_url),
        pkg_dir / "README.md": _render_starter_readme(route, source_url=source_url),
        papers_dir / "Main.lean": _render_starter_main_lean(route),
    }

    written: list[str] = []
    for path, content in files_to_write.items():
        if path.exists() and not force:
            continue
        path.write_text(content, encoding="utf-8")
        written.append(str(path.relative_to(repo_dir.resolve())))

    local_root = formal_papers_dir or _repo_root_if_local()
    lic_candidates = [p / "LICENSE" for p in (local_root, repo_dir.resolve()) if p is not None]
    lic_dst = pkg_dir / "LICENSE"
    if force or not lic_dst.exists():
        for lic_src in lic_candidates:
            if lic_src.is_file():
                shutil.copy2(lic_src, lic_dst)
                written.append(str(lic_dst.relative_to(repo_dir.resolve())))
                break

    return {
        "package_dir": str(pkg_dir),
        "subdir": route.subdir,
        "slug": route.slug,
        "mod_id": route.mod_id,
        "toolchain": final_tc,
        "upstream_pkg_name": final_pkg,
        "formal_papers_repo": formal_papers_repo,
        "formal_papers_rev": formal_papers_rev,
        "written": written,
    }


def _collect_git_changed_paths(repo_dir: Path, base_ref: str) -> list[str]:
    """Collects all tracked/staged/untracked-non-ignored paths modified relative to `base_ref`."""
    paths: set[str] = set()

    if base_ref:
        rc, out, _ = _run_cmd(["git", "diff", "--name-only", f"{base_ref}...HEAD"], cwd=repo_dir)
        if rc == 0 and out:
            paths.update(ln.strip() for ln in out.splitlines() if ln.strip())

    for cmd in (
        ["git", "diff", "--name-only", "--cached"],
        ["git", "diff", "--name-only"],
        ["git", "ls-files", "--others", "--exclude-standard"],
    ):
        rc, out, _ = _run_cmd(cmd, cwd=repo_dir)
        if rc == 0 and out:
            paths.update(ln.strip() for ln in out.splitlines() if ln.strip())

    return sorted(paths)


def check_pr_hygiene(
    repo_dir: Path,
    *,
    base_ref: str = "",
    expected_subdir: str = "",
    mod_id: str = "",
    allow_paper_lib: bool = False,
) -> list[CheckResult]:
    """Audits git changes before pushing/opening a PR."""
    results: list[CheckResult] = []
    repo_dir = repo_dir.resolve()

    resolved_base = base_ref
    if not resolved_base:
        for cand in ("upstream/main", "origin/main", "main"):
            rc, _, _ = _run_cmd(["git", "rev-parse", "--verify", cand], cwd=repo_dir)
            if rc == 0:
                resolved_base = cand
                break

    changed = _collect_git_changed_paths(repo_dir, resolved_base)
    if not changed:
        results.append(
            CheckResult(
                "pr_diff",
                "FAIL",
                f"No changed files detected relative to `{resolved_base or 'HEAD'}`.",
                "Commit or stage your formalization files before opening a PR.",
            )
        )
        return results

    results.append(
        CheckResult(
            "pr_diff",
            "INFO",
            f"Auditing {len(changed)} changed file(s) relative to `{resolved_base or 'HEAD'}`.",
        )
    )

    norm_sub = expected_subdir.strip("/")
    violations: list[str] = []
    out_of_scope: list[str] = []

    for rel in changed:
        rel_posix = rel.replace("\\", "/").lstrip("./")
        matched_pattern = False
        for pat, reason in _FORBIDDEN_PR_PATTERNS:
            if pat.search(rel_posix):
                violations.append(f"{rel_posix}: {reason}")
                matched_pattern = True
        if not matched_pattern and norm_sub and rel_posix.startswith((f"{norm_sub}/.source/", f"{norm_sub}/source/")):
            violations.append(
                f"{rel_posix}: PRs must NOT commit paper source files under `{norm_sub}/(.source|source)/`."
            )
        if norm_sub and mod_id and rel_posix == f"{norm_sub}/Papers/{mod_id}.lean":
            violations.append(
                f"{rel_posix}: Never create a `Papers/{mod_id}.lean` umbrella file; place concrete leaves under `Papers/{mod_id}/*.lean`."
            )
        if norm_sub:
            if not (rel_posix == norm_sub or rel_posix.startswith(norm_sub + "/")):
                if not (
                    allow_paper_lib
                    and rel_posix.startswith(("PaperLib/", "source/PaperLib/", "annotations/PaperLib/"))
                ):
                    out_of_scope.append(rel_posix)

    if violations:
        for v in sorted(set(violations)):
            results.append(CheckResult("forbidden_files", "FAIL", v))
    else:
        results.append(
            CheckResult(
                "forbidden_files",
                "PASS",
                "Zero manuscript source files (`.source/` / `source/`), `.lake/`, `PROGRESS.md`, `ERRATA*.md`, umbrella files, or build artifacts in diff.",
            )
        )

    if out_of_scope:
        results.append(
            CheckResult(
                "scope",
                "FAIL",
                f"Changed files outside expected subdir `{norm_sub}/`: {', '.join(out_of_scope[:10])}",
                f"Revert unrelated changes so the PR only touches `{norm_sub}/`.",
            )
        )
    elif norm_sub:
        results.append(CheckResult("scope", "PASS", f"All changes stay inside `{norm_sub}/`."))

    if norm_sub and mod_id:
        pkg_root = repo_dir / norm_sub
        required = (
            pkg_root / "lean-toolchain",
            pkg_root / "lakefile.toml",
            pkg_root / "README.md",
            pkg_root / "formalization.yaml",
        )
        missing = [str(p.relative_to(repo_dir)) for p in required if not p.is_file()]
        leaves_dir = pkg_root / "Papers" / mod_id
        if not leaves_dir.is_dir() or not any(leaves_dir.rglob("*.lean")):
            missing.append(f"{norm_sub}/Papers/{mod_id}/*.lean")
        if missing:
            results.append(
                CheckResult(
                    "required_deliverables",
                    "FAIL",
                    f"Missing required work package file(s): {', '.join(missing)}",
                )
            )
        else:
            results.append(
                CheckResult(
                    "required_deliverables",
                    "PASS",
                    f"All required deliverables present under `{norm_sub}/`.",
                )
            )

    return results


def _print_results(results: list[CheckResult], route: PaperRoute | None = None, *, as_json: bool = False) -> int:
    has_fail = any(r.status == "FAIL" for r in results)
    if as_json:
        payload: dict[str, object] = {
            "ok": not has_fail,
            "checks": [asdict(r) for r in results],
        }
        if route is not None:
            payload["route"] = asdict(route)
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        return 1 if has_fail else 0

    if route is not None:
        print(f"Paper route: {route.slug}")
        print(f"  target_repo : {route.target_repo} ({route.target_repo_url})")
        print(f"  subdir      : {route.subdir}/")
        print(f"  mod_id      : {route.mod_id}")
        print(f"  lean_module : {route.lean_module}")
        print(f"  branch      : {route.branch}")
        print()

    for r in results:
        print(f"[{r.status:4s}] {r.name}: {r.detail}")
        if r.remediation:
            print(f"       -> {r.remediation}")

    return 1 if has_fail else 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)

    def _add_paper_args(p: argparse.ArgumentParser) -> None:
        p.add_argument("--arxiv", default="", help="arXiv ID, URL, or slug (e.g. 2407.14091, math/0405341).")
        p.add_argument("--slug", default="", help="Explicit work slug (for non-arXiv works).")
        p.add_argument("--year", type=int, default=None, help="Publication year (required for non-arXiv works; negative for BCE).")
        p.add_argument(
            "--category",
            default="journals",
            choices=[
                "journals",
                "books",
                "other",
            ],
            help="Category for non-arXiv works (default: journals).",
        )
        p.add_argument("--org", default=DEFAULT_ORG, help=f"GitHub org (default: {DEFAULT_ORG}).")

    p_route = sub.add_parser("route", help="Compute deterministic formal-papers-<period> repo and subpath.")
    _add_paper_args(p_route)
    p_route.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_check = sub.add_parser("check", help="Check host tools, GitHub auth, duplicates, and arXiv license.")
    _add_paper_args(p_check)
    p_check.add_argument("--workspace", type=Path, default=None, help="Directory to check free disk space on.")
    p_check.add_argument("--offline", action="store_true", help="Skip GitHub and arXiv network checks.")
    p_check.add_argument("--skip-license", action="store_true", help="Skip arXiv OAI-PMH license check.")
    p_check.add_argument(
        "--allow-existing",
        action="store_true",
        help="Do not fail when the paper already exists (for improving/revisiting an existing formalization).",
    )
    p_check.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_scaf = sub.add_parser("scaffold", help="Scaffold standalone Lean 4 work package in formal-papers-<period>/<subdir>.")
    _add_paper_args(p_scaf)
    p_scaf.add_argument("--repo-dir", type=Path, required=True, help="Local checkout of formal-papers-<period>.")
    p_scaf.add_argument("--url", default="", help="Canonical public source URL (optional for non-arXiv works).")
    p_scaf.add_argument("--formal-papers-dir", type=Path, default=None, help="Optional local formal-papers checkout to read toolchain/LICENSE.")
    p_scaf.add_argument("--formal-papers-repo", default=DEFAULT_HUB_REPO, help=f"Upstream hub repo (default: {DEFAULT_HUB_REPO}).")
    p_scaf.add_argument("--paperlib-url", default="", help="Override git URL for PaperLib in lakefile.toml (defaults to https://github.com/<formal-papers-repo>).")
    p_scaf.add_argument("--formal-papers-rev", default=DEFAULT_PINNED_REV, help=f"Pinned formal-papers rev/tag (default: {DEFAULT_PINNED_REV}).")
    p_scaf.add_argument("--upstream-pkg-name", default="", help="Override Lake package name in [[require]].")
    p_scaf.add_argument("--toolchain", default="", help="Override lean-toolchain contents.")
    p_scaf.add_argument("--force", action="store_true", help="Overwrite existing scaffold files.")
    p_scaf.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_pr = sub.add_parser("check-pr", help="Verify PR diff hygiene (blocks committed manuscript source & scratch files).")
    _add_paper_args(p_pr)
    p_pr.add_argument("--repo-dir", type=Path, default=Path("."), help="Local git repo checkout (default: cwd).")
    p_pr.add_argument("--base", default="", help="Base git ref to diff against (default: auto-detect upstream/main or origin/main).")
    p_pr.add_argument("--expected-subdir", default="", help="Expected subdir path (auto-computed if --arxiv/--slug given).")
    p_pr.add_argument("--allow-paper-lib", action="store_true", help="Permit PaperLib/ edits outside --expected-subdir.")
    p_pr.add_argument("--json", action="store_true", help="Emit JSON output.")

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.command == "route":
        route = compute_paper_route(
            arxiv=args.arxiv, slug=args.slug, year=args.year, category=args.category, org=args.org
        )
        if args.json:
            print(json.dumps(asdict(route), indent=2, ensure_ascii=False))
        else:
            _print_results([], route, as_json=False)
        return 0

    if args.command == "check":
        route = None
        if args.arxiv or args.slug:
            route = compute_paper_route(
                arxiv=args.arxiv, slug=args.slug, year=args.year, category=args.category, org=args.org
            )
        results, has_gh = check_host_environment(args.workspace)
        if route is not None and not args.offline:
            results.extend(
                check_remote_paper_status(
                    route,
                    has_gh=has_gh,
                    skip_license=args.skip_license,
                    allow_existing=args.allow_existing,
                )
            )
        return _print_results(results, route, as_json=args.json)

    if args.command == "scaffold":
        route = compute_paper_route(
            arxiv=args.arxiv, slug=args.slug, year=args.year, category=args.category, org=args.org
        )
        info = scaffold_paper_package(
            route,
            args.repo_dir,
            toolchain=args.toolchain,
            formal_papers_repo=args.formal_papers_repo,
            formal_papers_rev=args.formal_papers_rev,
            upstream_pkg_name=args.upstream_pkg_name,
            paperlib_url=args.paperlib_url,
            formal_papers_dir=args.formal_papers_dir,
            source_url=args.url,
            force=args.force,
        )
        if args.json:
            print(json.dumps({"route": asdict(route), **info}, indent=2, ensure_ascii=False))
        else:
            print(f"Scaffolded standalone work package at {info['package_dir']}")
            for rel in info["written"]:
                print(f"  + {rel}")
            print()
            print("Next steps:")
            print(f"  cd {info['package_dir']}")
            print("  lake exe cache get && lake build")
        return 0

    if args.command == "check-pr":
        route = None
        if args.arxiv or args.slug:
            route = compute_paper_route(
                arxiv=args.arxiv, slug=args.slug, year=args.year, category=args.category, org=args.org
            )
        expected_subdir = args.expected_subdir or (route.subdir if route is not None else "")
        mod_id = route.mod_id if route is not None else ""
        results = check_pr_hygiene(
            args.repo_dir,
            base_ref=args.base,
            expected_subdir=expected_subdir,
            mod_id=mod_id,
            allow_paper_lib=args.allow_paper_lib,
        )
        return _print_results(results, route, as_json=args.json)

    parser.error(f"Unknown command: {args.command}")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
