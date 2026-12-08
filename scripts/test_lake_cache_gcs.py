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

"""Unit tests for unified Lake cache fetcher (`scripts/lake_cache.py`)."""

from __future__ import annotations

import gzip
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import lake_cache as lc  # noqa: E402
import lake_cache_common as common  # noqa: E402


def _make_executable(path: Path, body: str) -> None:
    path.write_text(body, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


class LakeCacheUnitTests(unittest.TestCase):
    def test_parse_module_manifest_validation(self) -> None:
        rev = "a" * 40
        in_hash = "0123456789abcdef"
        art = "fedcba9876543210.ltar"
        digest = hashlib.sha256(b"payload").hexdigest()
        rev_lines = [(in_hash, json.dumps([in_hash, art]))]

        good = gzip.compress((
            json.dumps({"schema": common.MODULE_MANIFEST_SCHEMA, "outputsVersion": "2026-03-17", "count": 1}) + "\n"
            + json.dumps(["PaperLib/Foo", in_hash, art, digest]) + "\n"
        ).encode("utf-8"))
        records, shas = lc.parse_module_manifest(good, rev, "2026-03-17", rev_lines)
        self.assertEqual(len(records), 1)
        self.assertEqual(records[0].mod_rel, "PaperLib/Foo")
        self.assertEqual(shas[art], digest)

        bad_mod = gzip.compress((
            json.dumps({"schema": common.MODULE_MANIFEST_SCHEMA, "outputsVersion": "2026-03-17", "count": 1}) + "\n"
            + json.dumps(["../escape", in_hash, art, digest]) + "\n"
        ).encode("utf-8"))
        with self.assertRaises(common.CacheError):
            lc.parse_module_manifest(bad_mod, rev, "2026-03-17", rev_lines)

    def test_bulk_unpack_rejects_symlinked_build_dir(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "pkg"
            outside = Path(tmp) / "outside"
            outside.mkdir()
            (root / ".lake").mkdir(parents=True)
            (root / ".lake" / "build").symlink_to(outside)
            rec = lc.ModuleRecord("PaperLib/Foo", "0123456789abcdef", "fedcba9876543210.ltar", "0" * 64)
            with self.assertRaises(common.CacheError):
                lc.bulk_unpack_modules(
                    target_dir=root, cache_dir=Path(tmp) / "cache",
                    records=[rec], jobs=1, leantar_bin="/bin/true", force=False,
                )

    def test_bulk_unpack_archive_only_discovery_skip_and_dedup(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "TauCeti"
            cache_dir = Path(tmp) / "cache"
            (target / ".lake").mkdir(parents=True)
            (cache_dir / "artifacts").mkdir(parents=True)
            art1, art2, art3 = "0123456789abcdef.ltar", "1111111111111111.ltar", "2222222222222222.ltar"
            for a in (art1, art2, art3):
                (cache_dir / "artifacts" / a).write_bytes(b"fake")

            fake_leantar = Path(tmp) / "fake_leantar.py"
            _make_executable(
                fake_leantar,
                f"#!{sys.executable}\n"
                "import json, pathlib, sys\n"
                "for item in json.loads(sys.stdin.read()):\n"
                "    lib = pathlib.Path(item['base'][0])\n"
                "    ir = pathlib.Path(item['base'][1])\n"
                "    lib.mkdir(parents=True, exist_ok=True)\n"
                "    ir.mkdir(parents=True, exist_ok=True)\n"
                "    mod = '../bad' if item['file'].endswith('2222222222222222.ltar') else 'TauCeti.Algebra.«Foo»'\n"
                "    (lib / 'Foo.ilean').write_text(json.dumps({'version': 5, 'module': mod}))\n"
                "    (lib / 'Foo.olean').write_bytes(b'olean')\n"
                "    (lib / 'Foo.trace').write_text(json.dumps({'depHash': item['hash']}))\n"
                "    (ir / 'Foo.c').write_text('/* c */')\n",
            )
            h1, h2, h3 = "aaaaaaaaaaaaaaaa", "bbbbbbbbbbbbbbbb", "cccccccccccccccc"
            lines = [
                (h1, json.dumps([h1, art1])),
                (h2, json.dumps([h2, art2])),  # duplicate module -> deduplicated
                (h3, json.dumps([h3, art3])),  # path traversal -> skipped
            ]
            skipped, unpacked = lc.bulk_unpack_archive_only(
                target_dir=target, cache_dir=cache_dir, rev_raw_lines=lines, jobs=2, leantar_bin=str(fake_leantar)
            )
            self.assertEqual((skipped, unpacked), (0, 1))
            self.assertTrue((target / ".lake/build/lib/lean/TauCeti/Algebra/Foo.olean").is_file())
            self.assertTrue((target / ".lake/build/ir/TauCeti/Algebra/Foo.c").is_file())

            # Re-run without --force skips the already-unpacked hash h1.
            skipped2, unpacked2 = lc.bulk_unpack_archive_only(
                target_dir=target, cache_dir=cache_dir, rev_raw_lines=[(h1, json.dumps([h1, art1]))],
                jobs=2, leantar_bin="/bin/false", force=False,
            )
            self.assertEqual((skipped2, unpacked2), (1, 0))

    def test_cli_modes_and_env_export(self) -> None:
        # --lazy and --strict are mutually exclusive.
        with self.assertRaises(SystemExit) as cm:
            lc.parse_args(["--lazy", "--strict"])
        self.assertEqual(cm.exception.code, 2)
        self.assertEqual(lc.parse_args([]).mode, "lazy")
        self.assertEqual(lc.parse_args(["--strict"]).mode, "strict")

        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp) / "workspace"
            (work / ".lake" / "packages" / "TauCeti").mkdir(parents=True)
            (work / ".lake" / "packages" / "PaperLib").mkdir(parents=True)
            (work / "lakefile.toml").write_text('name = "FormalPapers"\n', encoding="utf-8")
            env_file = Path(tmp) / "env.sh"
            gh_env = Path(tmp) / "gh_env"

            seen: list[tuple[str, bool]] = []

            def fake_fetch_layer(*, layer: lc.LayerSpec, unpack: bool, **_: object) -> dict[str, object]:
                seen.append((layer.repo, unpack))
                return {"repo": layer.repo, "rev": "a" * 40, "bulk_unpack_used": unpack}

            with mock.patch.object(lc, "fetch_layer", side_effect=fake_fetch_layer), \
                 mock.patch.dict(os.environ, {"GITHUB_ENV": str(gh_env)}):
                # Default (--lazy): unpack=False, emits LAKE_ARTIFACT_CACHE=true.
                gh_env.write_text("", encoding="utf-8")
                rc = lc.main(["--root", str(work), "--skip-mathlib", "--env-file", str(env_file)])
                self.assertEqual(rc, 0)
                self.assertEqual(len(seen), 3)
                self.assertTrue(all(not u for _, u in seen))
                self.assertIn("LAKE_ARTIFACT_CACHE=true", gh_env.read_text(encoding="utf-8"))
                self.assertIn("LAKE_ARTIFACT_CACHE=true", env_file.read_text(encoding="utf-8"))

                # --strict: unpack=True for all layers, omits LAKE_ARTIFACT_CACHE=true.
                seen.clear()
                gh_env.write_text("", encoding="utf-8")
                rc = lc.main(["--root", str(work), "--skip-mathlib", "--strict", "--env-file", str(env_file)])
                self.assertEqual(rc, 0)
                self.assertEqual(len(seen), 3)
                self.assertTrue(all(u for _, u in seen))
                self.assertNotIn("LAKE_ARTIFACT_CACHE=true", gh_env.read_text(encoding="utf-8"))

    def test_mixed_lazy_layer_still_enables_artifact_cache(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp) / "workspace"
            (work / ".lake" / "packages" / "TauCeti").mkdir(parents=True)
            (work / "lakefile.toml").write_text('name = "FormalPapers"\n', encoding="utf-8")
            gh_env = Path(tmp) / "gh_env"
            results = iter([
                {"repo": lc.TAUCETI_REPO, "rev": "a" * 40, "bulk_unpack_used": True},
                {"repo": lc.DEFAULT_REPO, "rev": "b" * 40, "bulk_unpack_used": False},
            ])
            with mock.patch.object(lc, "fetch_layer", side_effect=lambda **_: next(results)), \
                 mock.patch.dict(os.environ, {"GITHUB_ENV": str(gh_env)}):
                rc = lc.main(["--root", str(work), "--skip-mathlib", "--strict"])
                self.assertEqual(rc, 0)
                self.assertIn("LAKE_ARTIFACT_CACHE=true", gh_env.read_text(encoding="utf-8"))

    def test_fetch_shim_and_mathlib_force_flag(self) -> None:
        fetch_sh = REPO_ROOT / "scripts" / "fetch_lake_cache.sh"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "workspace"
            (root / ".lake" / "packages" / "TauCeti").mkdir(parents=True)
            (root / "lakefile.toml").write_text('name = "FormalPapers"\n', encoding="utf-8")
            bin_dir = Path(tmp) / "bin"
            bin_dir.mkdir()
            lake_log = Path(tmp) / "lake.log"
            _make_executable(bin_dir / "lake", f'#!/usr/bin/env bash\nprintf \'%s\\n\' "$*" >> {str(lake_log)!r}\nexit 0\n')
            env = {"PATH": f"{bin_dir}:/usr/bin:/bin", "HOME": str(tmp)}
            for extra in ([], ["--force"]):
                proc = subprocess.run(
                    ["bash", str(fetch_sh), "--root", str(root), "--skip-tauceti", "--skip-formal-papers", *extra],
                    env=env, text=True, capture_output=True, check=False,
                )
                self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            self.assertEqual(lake_log.read_text(encoding="utf-8").splitlines(), ["exe mathlib/cache get", "exe mathlib/cache get!"])

    def test_download_artifacts_url_sha256_and_force(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            arts = Path(tmp) / "artifacts"
            bin_dir = Path(tmp) / "bin"
            bin_dir.mkdir()
            urls_log = Path(tmp) / "urls.log"
            payload = b"artifact-bytes"
            digest = hashlib.sha256(payload).hexdigest()
            _make_executable(
                bin_dir / "curl",
                f"#!{sys.executable}\n"
                "import pathlib, shlex, sys\n"
                "args = sys.argv[1:]\n"
                "assert '--disable' in args and '--remove-on-error' in args\n"
                "cfg = pathlib.Path(args[args.index('--config') + 1]).read_text().splitlines()\n"
                "for i in range(0, len(cfg), 2):\n"
                "    url = shlex.split(cfg[i].split('=', 1)[1])[0]\n"
                "    out = pathlib.Path(shlex.split(cfg[i + 1].split('=', 1)[1])[0])\n"
                f"    with open({str(urls_log)!r}, 'a') as f: f.write(url + '\\n')\n"
                f"    out.write_bytes({payload!r})\n",
            )
            h = "0123456789abcdef"
            with mock.patch.dict(os.environ, {"PATH": f"{bin_dir}:{os.environ.get('PATH', '')}"}):
                cached, dl = lc.download_artifacts(
                    base_url="https://example.test", repo="TauCetiProject/TauCeti",
                    artifacts_dir=arts, local_rels_by_hash={h: {f"{h}.ltar", h}},
                    expected_sha256={f"{h}.ltar": digest}, parallel=4, force=False,
                )
                self.assertEqual((cached, dl), (0, 1))
                self.assertEqual(
                    urls_log.read_text().splitlines(),
                    [f"https://example.test/artifacts/TauCetiProject/TauCeti/{h}.art"],
                )
                self.assertTrue((arts / h).is_file())
                self.assertTrue((arts / f"{h}.ltar").is_file())

                # --force with no expected_sha256 (archive-only) must re-download.
                urls_log.unlink()
                cached2, dl2 = lc.download_artifacts(
                    base_url="https://example.test", repo="TauCetiProject/TauCeti",
                    artifacts_dir=arts, local_rels_by_hash={h: {f"{h}.ltar"}},
                    expected_sha256={}, parallel=4, force=True,
                )
                self.assertEqual((cached2, dl2), (0, 1))

    def test_discover_layers_downstream_uses_default_repo_for_paperlib_dep(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp) / "paper"
            (work / ".lake" / "packages" / "PaperLib").mkdir(parents=True)
            (work / "lakefile.toml").write_text('name = "MyPaper"\n', encoding="utf-8")
            layers = lc.discover_layers(
                work, gcs_base="https://storage.googleapis.com/formal-papers-cache",
                root_repo="someone/my-paper", explicit_repo=True, skip_tauceti=True, skip_formal_papers=False,
            )
            self.assertEqual([(l.target_dir.name, l.repo) for l in layers], [("PaperLib", lc.DEFAULT_REPO), ("paper", "someone/my-paper")])

    def test_corrupt_manifests_raise_cache_error(self) -> None:
        with self.assertRaises(common.CacheError):
            lc.parse_revision_manifest(b"{bad json", "a" * 40)
        with self.assertRaises(common.CacheError):
            lc.parse_module_manifest(b"not-gzip", "a" * 40, "2026-03-17", [])

    def test_register_outputs_uses_manifest_dep_name_and_root_cwd(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "paper"
            paperlib = root / ".lake" / "packages" / "PaperLib"
            cslib_f = root / ".lake" / "packages" / "cslib-frontier"
            paperlib.mkdir(parents=True)
            cslib_f.mkdir(parents=True)
            (paperlib / "lakefile.toml").write_text('name = "FormalPapers"\n', encoding="utf-8")
            (root / "lake-manifest.json").write_text(json.dumps({
                "version": "1.3.0",
                "packagesDir": ".lake/packages",
                "packages": [
                    {"name": "PaperLib", "type": "git"},
                    {"name": "«cslib-frontier»", "type": "git"},
                ],
            }), encoding="utf-8")
            self.assertEqual(lc._resolve_manifest_dep_name(root, paperlib), "PaperLib")
            self.assertEqual(lc._resolve_manifest_dep_name(root, cslib_f), "cslib-frontier")
            self.assertIsNone(lc._resolve_manifest_dep_name(root, root))

            cache_dir = Path(tmp) / "cache"
            calls_log = Path(tmp) / "lake_calls.jsonl"
            fake_lake = Path(tmp) / "fake_lake.py"
            _make_executable(
                fake_lake,
                f"#!{sys.executable}\n"
                "import json, os, sys\n"
                f"with open({str(calls_log)!r}, 'a') as f:\n"
                "    f.write(json.dumps({'cwd': os.getcwd(), 'argv': sys.argv[1:]}) + '\\n')\n",
            )
            h = "0123456789abcdef"
            lines = [(h, json.dumps([h, "fedcba9876543210.ltar"]))]
            already, added = lc.register_outputs(
                target_dir=paperlib, root_dir=root, cache_dir=cache_dir,
                repo=lc.DEFAULT_REPO, base_url="https://example.test",
                outputs_version="2026-03-17", rev_raw_lines=lines,
                shards=2, lake_bin=str(fake_lake), force=False,
            )
            self.assertEqual((already, added), (0, 1))
            call = json.loads(calls_log.read_text(encoding="utf-8").splitlines()[0])
            self.assertEqual(Path(call["cwd"]).resolve(), root.resolve())
            self.assertIn("--package", call["argv"])
            self.assertEqual(call["argv"][call["argv"].index("--package") + 1], "PaperLib")
            self.assertTrue((cache_dir / "outputs" / "PaperLib").is_dir())
            self.assertFalse((cache_dir / "outputs" / "FormalPapers").exists())

    def test_windows_preexec_helpers_return_none_on_nt(self) -> None:
        with mock.patch.object(lc.os, "name", "nt"):
            self.assertIsNone(lc._preexec_fd())
            self.assertIsNone(lc._preexec_both())




if __name__ == "__main__":
    unittest.main()
