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

"""Offline unit tests for `scripts/doctor.py`."""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import doctor  # noqa: E402
import formalization_yaml  # noqa: E402


class TestPaperRouting(unittest.TestCase):
    def test_modern_arxiv_annual_variants(self) -> None:
        for raw in (
            "2501.00102",
            "arXiv:2501.00102v2",
            "https://arxiv.org/abs/2501.00102v2",
            "https://arxiv.org/pdf/2501.00102.pdf",
            "arxiv-2501.00102",
        ):
            r = doctor.compute_paper_route(arxiv=raw)
            self.assertEqual(r.arxiv_id, "2501.00102")
            self.assertEqual(r.slug, "arxiv-2501.00102")
            self.assertEqual(r.mod_id, "arxiv_2501_00102")
            self.assertEqual(r.lib_name, "Papers_arxiv_2501_00102")
            self.assertEqual(r.lean_module, "Papers.arxiv_2501_00102")
            self.assertEqual(r.target_repo, "google-deepmind/formal-papers-2025")
            self.assertEqual(r.subdir, "arxiv/2501.00102")
            self.assertEqual(r.branch, "formalize/arxiv-2501.00102")

    def test_legacy_arxiv_annual_and_decade_routing(self) -> None:
        r2004 = doctor.compute_paper_route(arxiv="math/0405341")
        self.assertEqual(r2004.year, 2004)
        self.assertEqual(r2004.target_repo, "google-deepmind/formal-papers-2004")
        self.assertEqual(r2004.subdir, "arxiv/math-0405341")
        self.assertEqual(r2004.mod_id, "arxiv_math_0405341")
        self.assertEqual(r2004.lean_module, "Papers.arxiv_math_0405341")

        r1997 = doctor.compute_paper_route(arxiv="alg-geom/9712012")
        self.assertEqual(r1997.year, 1997)
        self.assertEqual(r1997.target_repo, "google-deepmind/formal-papers-1990s")
        self.assertEqual(r1997.subdir, "1997/arxiv/alg-geom-9712012")
        self.assertEqual(r1997.mod_id, "arxiv_alg_geom_9712012")

    def test_historical_non_arxiv_routing(self) -> None:
        r1962 = doctor.compute_paper_route(slug="gale-shapley-1962", year=1962, category="journals")
        self.assertEqual(r1962.target_repo, "google-deepmind/formal-papers-1960s")
        self.assertEqual(r1962.subdir, "1962/journals/gale-shapley-1962")
        self.assertEqual(r1962.mod_id, "gale_shapley_1962")
        self.assertEqual(r1962.lean_module, "Papers.gale_shapley_1962")

        r1736 = doctor.compute_paper_route(slug="euler-konigsberg", year=1736, category="journals")
        self.assertEqual(r1736.target_repo, "google-deepmind/formal-papers-1700s")
        self.assertEqual(r1736.subdir, "1736/journals/euler-konigsberg")

        rbce = doctor.compute_paper_route(slug="euclid-elements", year=-300, category="books")
        self.assertEqual(rbce.target_repo, "google-deepmind/formal-papers-pre1500")
        self.assertEqual(rbce.subdir, "bce300/books/euclid-elements")

        r2024 = doctor.compute_paper_route(slug="my-paper", year=2024, category="other")
        self.assertEqual(r2024.target_repo, "google-deepmind/formal-papers-2024")
        self.assertEqual(r2024.subdir, "other/my-paper")

    def test_invalid_inputs_raise(self) -> None:
        with self.assertRaises(ValueError):
            doctor.compute_paper_route(arxiv="not-an-arxiv-id")
        with self.assertRaises(ValueError):
            doctor.compute_paper_route(slug="no-year")


class TestLicenseClassification(unittest.TestCase):
    def test_license_categories(self) -> None:
        self.assertEqual(
            doctor.classify_arxiv_license("http://creativecommons.org/licenses/by/4.0/").status,
            "PASS",
        )
        self.assertEqual(
            doctor.classify_arxiv_license("http://creativecommons.org/publicdomain/zero/1.0/").status,
            "PASS",
        )
        self.assertEqual(
            doctor.classify_arxiv_license("http://arxiv.org/licenses/nonexclusive-distrib/1.0/").status,
            "WARN",
        )
        self.assertEqual(
            doctor.classify_arxiv_license("http://creativecommons.org/licenses/by-nc-sa/4.0/").status,
            "FAIL",
        )
        self.assertEqual(
            doctor.classify_arxiv_license("http://creativecommons.org/licenses/by-nd/4.0/").status,
            "FAIL",
        )

    def test_parse_oai_xml_and_classify(self) -> None:
        sample_xml = """<?xml version="1.0" encoding="UTF-8"?>
<OAI-PMH xmlns="http://www.openarchives.org/OAI/2.0/">
  <GetRecord>
    <record>
      <metadata>
        <arXivRaw xmlns="http://arxiv.org/OAI/arXivRaw/">
          <id>2501.00102</id>
          <title>Sample
            Theorem Title</title>
          <categories>math.NT</categories>
          <license>http://creativecommons.org/licenses/by/4.0/</license>
          <version version="v1"></version>
          <version version="v2"></version>
        </arXivRaw>
      </metadata>
    </record>
  </GetRecord>
</OAI-PMH>"""
        meta = doctor.parse_arxiv_oai_xml(sample_xml)
        self.assertEqual(meta["title"], "Sample Theorem Title")
        self.assertEqual(meta["latest_version"], "v2")
        self.assertEqual(doctor.classify_arxiv_license(str(meta["license"])).status, "PASS")


class TestScaffoldAndPrHygiene(unittest.TestCase):
    def test_scaffold_valid_yaml_and_protects_existing(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            repo = root / "formal-papers-2025"
            repo.mkdir()
            (repo / "LICENSE").write_text("Apache License 2.0\n", encoding="utf-8")
            unver_route = doctor.compute_paper_route(arxiv="2501.00102")
            with self.assertRaisesRegex(ValueError, "Refusing to scaffold unversioned arXiv paper"):
                doctor.scaffold_paper_package(unver_route, repo)
            with self.assertRaisesRegex(ValueError, "Unrecognized arXiv version"):
                doctor.compute_paper_route(arxiv="2501.00102v0")
            route = doctor.compute_paper_route(arxiv="2501.00102v1")
            with mock.patch.object(doctor, "_repo_root_if_local", return_value=None):
                info = doctor.scaffold_paper_package(
                    route,
                    repo,
                    paperlib_url="https://example.com/formal-papers.git",
                    formal_papers_rev="main",
                )
            pkg_dir = repo / route.subdir
            self.assertTrue((pkg_dir / "lakefile.toml").is_file())
            self.assertTrue((pkg_dir / "LICENSE").is_file())
            self.assertTrue((pkg_dir / ".gitignore").is_file())
            self.assertTrue((pkg_dir / "Papers" / "arxiv_2501_00102" / "Main.lean").is_file())
            lf = (pkg_dir / "lakefile.toml").read_text(encoding="utf-8")
            self.assertIn("enableArtifactCache = true", lf)
            self.assertIn("restoreAllArtifacts = true", lf)
            self.assertIn('name = "PaperLib"', lf)
            self.assertIn('git = "https://example.com/formal-papers.git"', lf)
            self.assertIn('rev = "main"', lf)
            self.assertIn('name = "Papers_arxiv_2501_00102"', lf)
            self.assertIn('globs = ["Papers.arxiv_2501_00102.+"]', lf)
            gi = (pkg_dir / ".gitignore").read_text(encoding="utf-8")
            self.assertIn("/.source/", gi)
            self.assertIn("/source/", gi)

            doc, errs = formalization_yaml.validate_formalization_yaml_file(
                pkg_dir / "formalization.yaml", require_intake_license=True
            )
            self.assertEqual(errs, [])
            self.assertIsNotNone(doc)
            assert doc is not None
            self.assertNotIn("axioms", doc["status"])

            # Existing Lean file prevents accidental overwrite unless --force
            with self.assertRaises(FileExistsError):
                doctor.scaffold_paper_package(route, repo)
            self.assertEqual(info["mod_id"], "arxiv_2501_00102")

    def test_check_pr_rejects_committed_source_and_umbrella_and_accepts_clean(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "formal-papers-2025"
            repo.mkdir()
            subprocess.run(["git", "init", "-b", "main"], cwd=repo, check=True, capture_output=True)
            subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=repo, check=True)
            subprocess.run(["git", "config", "user.name", "Test"], cwd=repo, check=True)
            (repo / "README.md").write_text("# test\n", encoding="utf-8")
            subprocess.run(["git", "add", "README.md"], cwd=repo, check=True)
            subprocess.run(["git", "commit", "-m", "init"], cwd=repo, check=True, capture_output=True)

            unver_route = doctor.compute_paper_route(arxiv="2501.00102")
            with self.assertRaisesRegex(ValueError, "Refusing to scaffold unversioned arXiv paper"):
                doctor.scaffold_paper_package(unver_route, repo)
            with self.assertRaisesRegex(ValueError, "Unrecognized arXiv version"):
                doctor.compute_paper_route(arxiv="2501.00102v0")
            route = doctor.compute_paper_route(arxiv="2501.00102v1")
            doctor.scaffold_paper_package(route, repo)
            pkg = repo / route.subdir

            # Local gitignored .source/ must NOT break check-pr
            (pkg / ".source").mkdir(parents=True)
            (pkg / ".source" / "main.tex").write_text("\\documentclass{article}\n", encoding="utf-8")

            clean_res = doctor.check_pr_hygiene(
                repo, base_ref="main", expected_subdir=route.subdir, mod_id=route.mod_id
            )
            self.assertFalse(any(r.status == "FAIL" for r in clean_res), clean_res)

            # Force-staging .source/main.tex must FAIL (with a single deduplicated violation)
            subprocess.run(["git", "add", "-f", f"{route.subdir}/.source/main.tex"], cwd=repo, check=True)
            bad_src = doctor.check_pr_hygiene(
                repo, base_ref="main", expected_subdir=route.subdir, mod_id=route.mod_id
            )
            src_fails = [r for r in bad_src if r.name == "forbidden_files" and r.status == "FAIL"]
            self.assertEqual(len(src_fails), 1, bad_src)
            subprocess.run(["git", "rm", "--cached", "-q", f"{route.subdir}/.source/main.tex"], cwd=repo, check=True)

            # Creating a forbidden Papers/<mod_id>.lean umbrella file must FAIL
            umbrella = pkg / "Papers" / f"{route.mod_id}.lean"
            umbrella.write_text("module\n", encoding="utf-8")
            bad_umb = doctor.check_pr_hygiene(
                repo, base_ref="main", expected_subdir=route.subdir, mod_id=route.mod_id
            )
            self.assertTrue(
                any(r.name == "forbidden_files" and r.status == "FAIL" and "umbrella" in r.detail for r in bad_umb),
                bad_umb,
            )

    def test_remote_status_mocked_duplicate_and_open_pr(self) -> None:
        route = doctor.compute_paper_route(arxiv="2501.00102")

        def fake_run(cmd: list[str], **_kwargs: object) -> tuple[int, str, str]:
            if cmd[:3] == ["gh", "api", "repos/google-deepmind/formal-papers-2025"]:
                return 0, "{}", ""
            if cmd[:3] == ["gh", "api", "repos/google-deepmind/formal-papers-2025/contents/arxiv/2501.00102"]:
                return 0, "[]", ""
            if cmd[:3] == ["gh", "pr", "list"]:
                return 0, '[{"number": 7, "title": "Formalize 2501.00102", "url": "https://example/7"}]', ""
            return 1, "", "unexpected"

        with mock.patch.object(doctor, "_run_cmd", side_effect=fake_run):
            res = doctor.check_remote_paper_status(route, has_gh=True, skip_license=True)
        statuses = {r.name: r.status for r in res}
        self.assertEqual(statuses["target_repo"], "PASS")
        self.assertEqual(statuses["existing_paper"], "FAIL")
        self.assertEqual(statuses["open_prs"], "FAIL")


if __name__ == "__main__":
    unittest.main()
