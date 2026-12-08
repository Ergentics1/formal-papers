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

"""Unit tests for `scripts/new_work.py`."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPT_DIR))

import formalization_yaml  # noqa: E402
import new_work  # noqa: E402


class NewWorkTest(unittest.TestCase):

  def test_parse_arxiv_id(self) -> None:
    for raw, expected in (
        ("https://arxiv.org/abs/2501.00102v2", ("2501.00102", "v2", "2025")),
        ("math/0008020", ("math/0008020", "", "2000")),
        ("alg-geom/9712012", ("alg-geom/9712012", "", "1997")),
    ):
      self.assertEqual(new_work._parse_arxiv_id(raw), expected)

  def test_scaffold_arxiv_work(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      out = Path(tmp) / "formal-papers-2025"
      work_dir = new_work.scaffold_work(
          out_repo=out, arxiv="2501.00102v1", paperlib_rev="a" * 40, fetch_source=False
      )
      self.assertEqual(work_dir, out / "arxiv" / "2501.00102")
      for rel in ("lakefile.toml", ".gitignore", "formalization.yaml", "README.md", "Papers/arxiv_2501_00102/Main.lean"):
        self.assertTrue((work_dir / rel).is_file(), rel)
      lf = (work_dir / "lakefile.toml").read_text(encoding="utf-8")
      self.assertIn("enableArtifactCache = true", lf)
      self.assertIn("restoreAllArtifacts = true", lf)
      self.assertIn("/.source/", (work_dir / ".gitignore").read_text(encoding="utf-8"))
      pkg0 = json.loads((work_dir / "lake-manifest.json").read_text())["packages"][0]
      self.assertEqual((pkg0["name"], pkg0["rev"]), ("PaperLib", "a" * 40))

      doc, errs = formalization_yaml.validate_formalization_yaml_file(
          work_dir / "formalization.yaml", require_intake_license=True
      )
      self.assertEqual(errs, [])
      assert doc is not None
      self.assertEqual(doc["version"], "v0.4")
      self.assertEqual((doc["sources"][0]["arxiv"], doc["sources"][0]["arxiv_version"]), ("2501.00102", "v1"))
      self.assertNotIn("axioms", doc["status"])
      readme = (work_dir / "README.md").read_text(encoding="utf-8")
      self.assertIn(
          "> This formalization is of v1 of the paper on arXiv — see "
          "[`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised "
          "or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any "
          "remarks here refer only to our attempt to formalize this specific version.",
          readme,
      )

  def test_scaffold_historical_non_arxiv_work(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      out = Path(tmp) / "formal-papers-1960s"
      work_dir = new_work.scaffold_work(
          out_repo=out,
          slug="gale-shapley-1962",
          year=1962,
          category="journals",
          title="College Admissions and the Stability of Marriage",
          authors=["D. Gale", "L. S. Shapley"],
          source_url="https://doi.org/10.2307/2312726",
          paperlib_rev="b" * 40,
          fetch_source=False,
      )
      self.assertEqual(work_dir, out / "1962" / "journals" / "gale-shapley-1962")
      self.assertIn(
          "namespace Papers.gale_shapley_1962",
          (work_dir / "Papers/gale_shapley_1962/Main.lean").read_text(),
      )
      doc, errs = formalization_yaml.validate_formalization_yaml_file(
          work_dir / "formalization.yaml", require_intake_license=True
      )
      self.assertEqual(errs, [])
      assert doc is not None
      self.assertEqual((doc["sources"][0]["year"], doc["sources"][0]["source_category"]), (1962, "journals"))
      self.assertNotIn("axioms", doc["status"])
      readme = (work_dir / "README.md").read_text(encoding="utf-8")
      self.assertIn(
          "> This formalization is of the published version of the paper — see "
          "[`formalization.yaml`](formalization.yaml) for details.",
          readme,
      )
      self.assertNotIn("arXiv", readme)

  def test_cli_offline_license_and_paperlib_rev(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      out = Path(tmp) / "formal-papers-2026"
      rev = "c" * 40
      rc = new_work.main([
          "--arxiv", "2601.00042v2",
          "--license", "CC-BY-SA-4.0",
          "--paperlib-rev", rev,
          "--no-fetch",
          "--out", str(out),
      ])
      self.assertEqual(rc, 0)
      work_dir = out / "arxiv" / "2601.00042"
      self.assertFalse((work_dir / ".source").exists())
      pkg0 = json.loads((work_dir / "lake-manifest.json").read_text())["packages"][0]
      self.assertEqual(pkg0["rev"], rev)
      doc, errs = formalization_yaml.validate_formalization_yaml_file(
          work_dir / "formalization.yaml", require_intake_license=True
      )
      self.assertEqual(errs, [])
      assert doc is not None
      self.assertEqual(doc["sources"][0]["license"], "CC-BY-SA-4.0")

  def test_cli_in_place_scope_preserves_existing_files(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      rev = "d" * 40
      legacy = Path(tmp) / "legacy"
      (legacy / ".source").mkdir(parents=True)
      (legacy / ".source" / "main.tex").write_text("hi\n", encoding="utf-8")
      (legacy / "README.md").write_text("keep\n", encoding="utf-8")
      rc = new_work.main([
          "--in-place", "--no-fetch",
          "--scope", "1997/arxiv/alg-geom-9712012",
          "--arxiv-version", "2",
          "--paperlib-rev", rev,
          "--out", str(legacy),
      ])
      self.assertEqual(rc, 0)
      self.assertEqual((legacy / "README.md").read_text(encoding="utf-8"), "keep\n")
      self.assertTrue((legacy / "Papers/arxiv_alg_geom_9712012/Main.lean").is_file())
      doc, errs = formalization_yaml.validate_formalization_yaml_file(
          legacy / "formalization.yaml", require_intake_license=True
      )
      self.assertEqual(errs, [])
      assert doc is not None
      self.assertEqual(
          (doc["sources"][0]["arxiv"], doc["sources"][0]["arxiv_version"], doc["sources"][0]["year"]),
          ("alg-geom/9712012", "v2", 1997),
      )

      journal = Path(tmp) / "journal"
      rc = new_work.main([
          "--in-place", "--no-fetch",
          "--scope", "journals/demo-thm",
          "--year", "2025",
          "--url", "https://doi.org/10.1000/demo",
          "--paperlib-rev", rev,
          "--out", str(journal),
      ])
      self.assertEqual(rc, 0)
      self.assertTrue((journal / "Papers/demo_thm/Main.lean").is_file())
      # Second --in-place call is a no-op once formalization.yaml exists.
      self.assertEqual(
          new_work.main(["--in-place", "--no-fetch", "--scope", "journals/demo-thm", "--year", "2025", "--out", str(journal)]),
          0,
      )

  def test_version_notice_variants_backfill_and_doctor_parity(self) -> None:
    import doctor  # noqa: PLC0415
    from unittest import mock  # noqa: PLC0415

    with tempfile.TemporaryDirectory() as tmp:
      root = Path(tmp)
      # 1. Online download resolving v3 backfills both formalization.yaml and README.md notice.
      with mock.patch.object(new_work, "_download_arxiv_source", return_value="v3"):
        wd = new_work.scaffold_work(
            out_repo=root / "fp-2026", arxiv="2601.00099", paperlib_rev="e" * 40, fetch_source=True
        )
      doc, errs = formalization_yaml.validate_formalization_yaml_file(
          wd / "formalization.yaml", require_intake_license=True
      )
      self.assertEqual(errs, [])
      assert doc is not None
      self.assertEqual(doc["sources"][0]["arxiv_version"], "v3")
      rm = (wd / "README.md").read_text(encoding="utf-8")
      self.assertIn("This formalization is of v3 of the paper on arXiv", rm)
      self.assertIn("<https://arxiv.org/abs/2601.00099v3>", rm)

      # 2. Pre-staged `.source/.arxiv_version` is picked up by `--in-place --no-fetch`.
      staged = root / "staged"
      (staged / ".source").mkdir(parents=True)
      (staged / ".source" / ".arxiv_version").write_text("v4\n", encoding="utf-8")
      new_work.scaffold_work(
          out_repo=staged, scope="arxiv/2602.12345", paperlib_rev="e" * 40,
          fetch_source=False, in_place=True,
      )
      self.assertIn(
          "This formalization is of v4 of the paper on arXiv",
          (staged / "README.md").read_text(encoding="utf-8"),
      )

      # 3. Non-arXiv categories (`books`, `other`, DOI, ISBN, multi-source) + idempotent upsert.
      for cat, expected in (
          ("books", "specific edition of the work recorded in [`formalization.yaml`](formalization.yaml)"),
          ("other", "specific version of the work recorded in [`formalization.yaml`](formalization.yaml)"),
          ("journals", "published version of the paper — see [`formalization.yaml`](formalization.yaml)"),
      ):
        cw = new_work.scaffold_work(
            out_repo=root / f"fp-{cat}", slug=f"demo-{cat}", year=2025, category=cat,
            paperlib_rev="e" * 40, fetch_source=False,
        )
        crm = (cw / "README.md").read_text(encoding="utf-8")
        self.assertIn(expected, crm)
        self.assertNotIn("arXiv", crm)
        # Doctor starter README matches 1-to-1.
        route = doctor.compute_paper_route(slug=f"demo-{cat}", year=2025, category=cat)
        self.assertEqual(
            doctor._render_starter_readme(route),
            crm,
        )

      # Unversioned arXiv scaffolding with --no-fetch (or invalid/conflicting vN) is rejected,
      # while versioned arXiv scaffolding succeeds and matches doctor's starter README 1-to-1.
      with self.assertRaisesRegex(ValueError, "requires a verified version"):
        new_work.scaffold_work(
            out_repo=root / "ax-unver", arxiv="2501.00102", paperlib_rev="e" * 40, fetch_source=False
        )
      self.assertFalse((root / "ax-unver" / "arxiv" / "2501.00102").exists())
      with self.assertRaisesRegex(ValueError, "Unrecognized arXiv version"):
        new_work.scaffold_work(
            out_repo=root / "ax-v0", arxiv="2501.00102v0", paperlib_rev="e" * 40, fetch_source=False
        )
      with self.assertRaisesRegex(ValueError, "Conflicting arXiv versions"):
        new_work.scaffold_work(
            out_repo=root / "ax-conflict",
            arxiv="2501.00102v1",
            arxiv_version="v2",
            paperlib_rev="e" * 40,
            fetch_source=False,
        )
      aw = new_work.scaffold_work(
          out_repo=root / "ax-2501.00102v2", arxiv="2501.00102v2", paperlib_rev="e" * 40, fetch_source=False
      )
      route = doctor.compute_paper_route(arxiv="2501.00102v2")
      self.assertEqual(doctor._render_starter_readme(route), (aw / "README.md").read_text(encoding="utf-8"))

      # Explicit versioned --url also supplies `arxiv_version` cleanly under --no-fetch.
      aw_url = new_work.scaffold_work(
          out_repo=root / "ax-url",
          scope="arxiv/2501.00102",
          source_url="https://arxiv.org/abs/2501.00102v3",
          paperlib_rev="e" * 40,
          fetch_source=False,
      )
      url_doc, url_errs = formalization_yaml.validate_formalization_yaml_file(aw_url / "formalization.yaml")
      self.assertEqual(url_errs, [])
      assert url_doc is not None
      self.assertEqual(url_doc["sources"][0]["arxiv_version"], "v3")

      # DOI, ISBN, unversioned arXiv, multi-source, and in-place version upgrade idempotency.
      doi_n = formalization_yaml.format_readme_version_notice([{"doi": "10.4230/LIPIcs.CCC.2026.13", "type": "article", "source_category": "other"}])
      self.assertIn("published version of the paper (DOI `10.4230/LIPIcs.CCC.2026.13`)", doi_n)
      isbn_n = formalization_yaml.format_readme_version_notice([{"isbn": "978-0-7458-0715-7", "type": "book"}])
      self.assertIn("specific edition of the work (ISBN `978-0-7458-0715-7`)", isbn_n)
      multi_n = formalization_yaml.format_readme_version_notice([
          {"arxiv": "2401.00001", "arxiv_version": "v1"},
          {"arxiv": "2401.00002", "arxiv_version": "v2"},
      ])
      self.assertIn("`arXiv:2401.00001v1` and `arXiv:2401.00002v2` on arXiv", multi_n)
      base_rm = "# Title\n\nIntro paragraph.\n"
      u1 = formalization_yaml.upsert_readme_version_notice(base_rm, [{"arxiv": "2501.00001"}])
      self.assertIn("a specific arXiv version of the paper", u1)
      self.assertEqual(formalization_yaml.upsert_readme_version_notice(u1, [{"arxiv": "2501.00001"}]), u1)
      u2 = formalization_yaml.upsert_readme_version_notice(u1, [{"arxiv": "2501.00001", "arxiv_version": "v2"}])
      self.assertIn("of v2 of the paper on arXiv", u2)
      self.assertNotIn("a specific arXiv version", u2)
      self.assertEqual(u2.count("Any remarks here refer only"), 1)
      self.assertEqual(formalization_yaml.upsert_readme_version_notice(u2, [{"arxiv": "2501.00001", "arxiv_version": "v2"}]), u2)



if __name__ == "__main__":
  unittest.main()
