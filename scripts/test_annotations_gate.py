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

"""Unit tests for `scripts/check_annotations.py`."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPT_DIR))

import check_annotations as ca  # noqa: E402

SAMPLE_MOD = "PaperLib.Combinatorics.CliqueSpectrum.CliquePolynomial"


def _make_sample_repo(tmp: Path) -> Path:
  """Creates a minimal repo fixture containing `SAMPLE_MOD` for hermetic checks."""
  repo = tmp / "sample_repo"
  lean_path = repo.joinpath(*SAMPLE_MOD.split(".")).with_suffix(".lean")
  lean_path.parent.mkdir(parents=True, exist_ok=True)
  lean_path.write_text(
      "namespace SimpleGraph\n"
      "theorem adjSpectralRadius_pow_succ_le_clique_sum : True := trivial\n"
      "end SimpleGraph\n",
      encoding="utf-8",
  )
  return repo


def _classic_subject(**overrides) -> dict:
  subj = {
      "type": "generic",
      "uri": "urn:isbn:3540642439",
      "role": "exposition",
      "citation": {
          "id": "bourbaki_1998_algebra_i",
          "type": "book",
          "title": "Algebra I. Chapters 1-3",
          "author": [{"family": "Bourbaki", "given": "Nicolas"}],
          "issued": {"date-parts": [[1998]]},
          "ISBN": "3-540-64243-9",
      },
      "identifiers": {"zbmath": "0904.00001"},
  }
  for k, v in overrides.items():
    if k == "citation":
      subj["citation"].update(v)
    else:
      subj[k] = v
  return subj


def _make_tree(
    tmp: Path,
    subject: dict,
    *,
    mod: str = SAMPLE_MOD,
    decl: str | None = None,
    lines: list[int] | None = None,
) -> Path:
  ann_dir = tmp / "annotations"
  mod_dir = ann_dir.joinpath(*mod.split(".")[:-1])
  mod_dir.mkdir(parents=True, exist_ok=True)
  (ann_dir / "_defaults.json").write_text(
      json.dumps({"object": {"type": "lean", "uri": ".."}}) + "\n", encoding="utf-8"
  )
  loc = {
      "module": mod,
      **({"declaration": decl} if decl else {}),
      **({"lines": lines} if lines is not None else {}),
  }
  (mod_dir / f"{mod.split('.')[-1]}.jsonl").write_text(
      json.dumps({"subject": [subject], "object": [{"location": loc}], "relation": "relatedMatch"}) + "\n",
      encoding="utf-8",
  )
  return ann_dir


class CheckAnnotationsGateTest(unittest.TestCase):

  def test_openalex_declaration_and_line_bounds(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      tmp = Path(td)
      repo = _make_sample_repo(tmp)
      errs, stats = ca.check_annotations(
          repo,
          _make_tree(
              tmp / "ok",
              {
                  "type": "generic",
                  "uri": "https://doi.org/10.1016/j.jctb.2006.12.002",
                  "title": "Theorem 1",
                  "role": "states",
                  "citation": {
                      "id": "BollobasNikiforov2007",
                      "type": "article-journal",
                      "title": "Cliques and the spectral radius",
                      "issued": {"date-parts": [[2018]]},
                      "original-date": {"date-parts": [[2007]]},
                      "DOI": "10.1016/j.jctb.2006.12.002",
                  },
                  "identifiers": {"openalex": "W2070821446"},
              },
              decl="SimpleGraph.adjSpectralRadius_pow_succ_le_clique_sum",
          ),
      )
      self.assertEqual(errs, [])
      self.assertEqual((stats["annotations"], stats["decl_links"], stats["openalex_checked"]), (1, 1, 1))

      for bad_id in ("OA-123", "W0", "W1", "W123", "W01234567", "W" + "9" * 16):
        bad_oa, _ = ca.check_annotations(
            repo, _make_tree(tmp / f"oa_{bad_id}", _classic_subject(identifiers={"openalex": bad_id}))
        )
        self.assertTrue(
            any(e.gate == "AUTHORITY" and "invalid OpenAlex ID" in e.message for e in bad_oa),
            (bad_id, bad_oa),
        )
      for ok_id in ("W12345", "W123456", "W598749360", "W2070821446"):
        ok_oa, _ = ca.check_annotations(
            repo, _make_tree(tmp / f"oa_ok_{ok_id}", _classic_subject(identifiers={"openalex": ok_id}))
        )
        self.assertEqual(ok_oa, [], (ok_id, ok_oa))

      bad_decl, _ = ca.check_annotations(
          repo,
          _make_tree(tmp / "decl", _classic_subject(), decl="SimpleGraph.nonexistent_hallucinated_theorem"),
      )
      self.assertTrue(any(e.gate == "LEAN_DECL" for e in bad_decl))

      bad_lines, _ = ca.check_annotations(
          repo, _make_tree(tmp / "lines", _classic_subject(), lines=[1, 999999])
      )
      self.assertTrue(any("exceeds" in e.message for e in bad_lines))

  def test_isbn_monograph_and_registry_rules(self) -> None:
    for v in ("3-540-64243-9", "0-387-94657-8", "978-0-387-95385-4", "3-88538-006-4", "0-8044-2957-X"):
      self.assertTrue(ca.isbn_valid(v), v)
    for inv in ("0-8044-2957-9", "3-540-64243-8", "978-0-387-95385-5", "12345", "977-0-387-95385-4"):
      self.assertFalse(ca.isbn_valid(inv), inv)

    with tempfile.TemporaryDirectory() as td:
      tmp = Path(td)
      repo = _make_sample_repo(tmp)
      errs, stats = ca.check_annotations(repo, _make_tree(tmp / "ok", _classic_subject()))
      self.assertEqual((errs, stats["registry_verified"]), ([], 1))

      errs_isbn, _ = ca.check_annotations(
          repo,
          _make_tree(
              tmp / "isbn",
              _classic_subject(uri="urn:isbn:3540642438", citation={"ISBN": "3-540-64243-8"}),
          ),
      )
      self.assertTrue(any(e.gate == "AUTHORITY" and "checksum" in e.message for e in errs_isbn))

      no_isbn = _classic_subject(uri="https://zbmath.org/?q=an%3A0904.00001")
      del no_isbn["citation"]["ISBN"]
      errs_one, _ = ca.check_annotations(repo, _make_tree(tmp / "one", no_isbn))
      self.assertTrue(any("checksum-valid ISBN" in e.message for e in errs_one))

      no_isbn["identifiers"]["mr"] = "MR1727844"
      self.assertEqual(ca.check_annotations(repo, _make_tree(tmp / "two", no_isbn))[0], [])

      bad_reg, _ = ca.check_annotations(
          repo,
          _make_tree(
              tmp / "reg",
              _classic_subject(identifiers={"openalex": "W2070821446", "zbmath": "bogus", "mr": "MR-12"}),
          ),
      )
      self.assertTrue(any("invalid zbMATH" in e.message for e in bad_reg))
      self.assertTrue(any("invalid MR" in e.message for e in bad_reg))

      no_auth, _ = ca.check_annotations(
          repo, _make_tree(tmp / "none", _classic_subject(identifiers={}))
      )
      self.assertTrue(any("must carry verified identifiers.openalex" in e.message for e in no_auth))

  def test_mathlib_bib_parser_and_authority_checks(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      tmp = Path(td)
      repo = _make_sample_repo(tmp)
      bib = tmp / "references.bib"
      bib.write_text(
          "@Book{bourbaki1998,\n  author = {Bourbaki, Nicolas},\n  title = {Algebra I},\n  year = {1998}\n}\n"
          "@Book{walker1974,\n  title = {The {Stone}-{\\v{C}}ech compactification},\n  year = {1974}\n}\n",
          encoding="utf-8",
      )
      ents = ca.parse_mathlib_bib(bib)
      self.assertTrue(ca._titles_compatible("The Stone-Čech compactification", ents["walker1974"]["title"]))
      self.assertEqual(ents["walker1974"]["year"], 1974)

      good = _classic_subject(
          citation={"issued": {"date-parts": [[2008]]}, "original-date": {"date-parts": [[1998]]}},
          identifiers={"openalex": "W2070821446", "mathlib_bib": "bourbaki1998"},
      )
      errs, stats = ca.check_annotations(repo, _make_tree(tmp / "ok", good), mathlib_bib_path=bib)
      self.assertEqual((errs, stats["mathlib_bib_verified"]), ([], 1))

      for label, subj, needle in (
          ("key", _classic_subject(identifiers={"mathlib_bib": "no_such_key"}), "not found in Mathlib"),
          (
              "title",
              _classic_subject(
                  citation={"title": "Completely unrelated topology treatise"},
                  identifiers={"mathlib_bib": "bourbaki1998"},
              ),
              "title mismatch",
          ),
          (
              "year",
              _classic_subject(
                  citation={"issued": {"date-parts": [[1950]]}},
                  identifiers={"mathlib_bib": "bourbaki1998"},
              ),
              "year mismatch",
          ),
      ):
        case_errs, _ = ca.check_annotations(repo, _make_tree(tmp / label, subj), mathlib_bib_path=bib)
        self.assertTrue(any(needle in e.message for e in case_errs), (label, case_errs))

      missing = tmp / "absent.bib"
      errs_skip, stats_skip = ca.check_annotations(
          repo, _make_tree(tmp / "skip", good), mathlib_bib_path=missing
      )
      self.assertEqual((errs_skip, stats_skip["skipped_authority_checks"]), ([], 1))
      errs_req, _ = ca.check_annotations(
          repo, _make_tree(tmp / "req", good), mathlib_bib_path=missing, require_authorities=True
      )
      self.assertTrue(any("Mathlib references.bib missing" in e.message for e in errs_req))

  def test_on_disk_and_git_blob_fallback_modules(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      tmp = Path(td)
      repo = tmp / "repo"
      lean_path = repo / "PaperLib" / "Fake" / "GitOnly.lean"
      lean_path.parent.mkdir(parents=True)
      lean_path.write_text("namespace PaperLib\ndef gitOnlyDef : Nat := 0\nend PaperLib\n", encoding="utf-8")
      # Keep a second tracked directory so cone sparse-checkout can exclude `PaperLib/`.
      (repo / "scripts").mkdir(parents=True)
      (repo / "scripts" / "keep.txt").write_text("ok\n", encoding="utf-8")
      git_env = {
          **os.environ,
          "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@x",
          "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@x",
      }
      for cmd in (("init", "-q"), ("add", "-A"), ("commit", "-q", "-m", "init")):
        subprocess.run(["git", *cmd], cwd=repo, check=True, capture_output=True, env=git_env)

      ann_dir = _make_tree(
          tmp / "ann", _classic_subject(), mod="PaperLib.Fake.GitOnly", decl="PaperLib.gitOnlyDef"
      )
      self.assertEqual(ca.check_annotations(repo, ann_dir)[0], [])

      # Unstaged deletion must NOT silently fall back to the stale `HEAD` blob.
      lean_path.unlink()
      blobs = ca.git_read_blobs(repo, ["PaperLib/Fake/GitOnly.lean", "PaperLib/Nope.lean"])
      self.assertIn("gitOnlyDef", blobs["PaperLib/Fake/GitOnly.lean"])
      self.assertNotIn("PaperLib/Nope.lean", blobs)
      self.assertEqual(ca.git_sparse_skipped_paths(repo, ["PaperLib/Fake/GitOnly.lean"]), [])
      del_errs, _ = ca.check_annotations(repo, ann_dir)
      self.assertTrue(
          any(e.gate == "LEAN_DECL" and "not found on disk or in git" in e.message for e in del_errs),
          del_errs,
      )

      # Staged deletion (`git rm`) must also fail `LEAN_DECL`.
      subprocess.run(["git", "rm", "-q", "PaperLib/Fake/GitOnly.lean"], cwd=repo, check=True, env=git_env)
      staged_del_errs, _ = ca.check_annotations(repo, ann_dir)
      self.assertTrue(
          any(e.gate == "LEAN_DECL" and "not found on disk or in git" in e.message for e in staged_del_errs),
          staged_del_errs,
      )

      # Restore and enable a genuine sparse checkout excluding `PaperLib/`; `HEAD` fallback passes.
      subprocess.run(["git", "reset", "-q", "--hard", "HEAD"], cwd=repo, check=True, env=git_env)
      for cmd in (("sparse-checkout", "init", "--cone"), ("sparse-checkout", "set", "scripts")):
        subprocess.run(["git", *cmd], cwd=repo, check=True, capture_output=True, env=git_env)
      self.assertFalse(lean_path.exists())
      self.assertEqual(
          ca.git_sparse_skipped_paths(repo, ["PaperLib/Fake/GitOnly.lean", "scripts/keep.txt"]),
          ["PaperLib/Fake/GitOnly.lean"],
      )
      # Exercise the `> 400` single-invocation full-index branch and verify parity with `<= 400`.
      bulk_paths = [
          "PaperLib/Fake/GitOnly.lean",
          "scripts/keep.txt",
          *(f"PaperLib/Missing/Mod{i}.lean" for i in range(420)),
      ]
      self.assertEqual(ca.git_sparse_skipped_paths(repo, bulk_paths), ["PaperLib/Fake/GitOnly.lean"])
      self.assertEqual(ca.check_annotations(repo, ann_dir)[0], [])

      proc = subprocess.run(
          [
              sys.executable, str(SCRIPT_DIR / "check_annotations.py"),
              "--repo-root", str(repo), "--annotations-dir", str(ann_dir),
          ],
          check=True, capture_output=True, text=True,
      )
      self.assertIn("decl=1", proc.stdout)
      self.assertIn("0 error(s)", proc.stdout)

  def test_doi_validation_and_megatheorem_proves_role_rejection(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      tmp = Path(td)
      repo = tmp / "repo"
      lean_path = repo / "PaperLib" / "Fake" / "MegaMod.lean"
      lean_path.parent.mkdir(parents=True)
      lean_path.write_text(
          "module\npublic section\nnamespace PaperLib\n"
          "megatheorem deep_pillar : True\n"
          "theorem proved_cor : True := trivial\n"
          "end PaperLib\n",
          encoding="utf-8",
      )

      # Unproved megatheorem tagged with role="proves" is rejected; role="states" passes.
      subj_proves = _classic_subject(
          uri="https://doi.org/10.1016/j.aim.2021.108028",
          role="proves",
          citation={"DOI": "10.1016/j.aim.2021.108028"},
          identifiers={"openalex": "W2914007692"},
      )
      errs_mega, _ = ca.check_annotations(
          repo,
          _make_tree(tmp / "mega_bad", subj_proves, mod="PaperLib.Fake.MegaMod", decl="PaperLib.deep_pillar"),
      )
      self.assertTrue(any("role 'proves'" in e.message for e in errs_mega), errs_mega)

      subj_states = _classic_subject(
          uri="https://doi.org/10.1016/j.aim.2021.108028",
          role="states",
          citation={"DOI": "10.1016/j.aim.2021.108028"},
          identifiers={"openalex": "W2914007692"},
      )
      self.assertEqual(
          ca.check_annotations(
              repo,
              _make_tree(tmp / "mega_ok", subj_states, mod="PaperLib.Fake.MegaMod", decl="PaperLib.deep_pillar"),
          )[0],
          [],
      )

      # Invalid DOI syntax and mismatched URI/citation DOIs are rejected.
      for label, subj, needle in (
          (
              "bad_cit_doi",
              _classic_subject(
                  citation={"DOI": "https://doi.org/10.1000/xyz"},
                  identifiers={"openalex": "W2914007692"},
              ),
              "invalid citation.DOI",
          ),
          (
              "bad_uri_doi",
              _classic_subject(
                  uri="https://doi.org/not-a-doi",
                  identifiers={"openalex": "W2914007692"},
              ),
              "invalid DOI URI",
          ),
          (
              "mismatch_doi",
              _classic_subject(
                  uri="https://doi.org/10.1016/j.aim.2021.108028",
                  citation={"DOI": "10.1000/other"},
                  identifiers={"openalex": "W2914007692"},
              ),
              "inconsistent DOI",
          ),
      ):
        case_errs, _ = ca.check_annotations(
            repo,
            _make_tree(tmp / label, subj, mod="PaperLib.Fake.MegaMod", decl="PaperLib.proved_cor"),
        )
        self.assertTrue(any(needle in e.message for e in case_errs), (label, case_errs))

      sici_doi = "10.1002/1097-0312(200102)54:2<229::aid-cpa4>3.0.co;2-i"
      sici_errs, _ = ca.check_annotations(
          repo,
          _make_tree(
              tmp / "ok_sici_doi",
              _classic_subject(
                  uri=f"https://doi.org/{sici_doi}",
                  citation={"DOI": sici_doi},
                  identifiers={"doi": sici_doi, "openalex": "W2914007692"},
              ),
              mod="PaperLib.Fake.MegaMod",
              decl="PaperLib.proved_cor",
          ),
      )
      self.assertEqual(sici_errs, [])

  def test_empty_object_provenance_traversal_and_object_uri_validation(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      tmp = Path(td)
      repo = _make_sample_repo(tmp)
      outside_tex = tmp / "outside_secret.tex"
      outside_tex.write_text("\\section{Outside}\n", encoding="utf-8")
      in_repo_tex = repo / "source" / "PaperLib" / "Combinatorics" / "CliqueSpectrum" / "CliquePolynomial.tex"
      in_repo_tex.parent.mkdir(parents=True, exist_ok=True)
      in_repo_tex.write_text("\\section{Inside}\n", encoding="utf-8")

      ann_dir = repo / "annotations"
      mod_dir = ann_dir.joinpath(*SAMPLE_MOD.split(".")[:-1])
      mod_dir.mkdir(parents=True, exist_ok=True)
      jsonl = mod_dir / f"{SAMPLE_MOD.split('.')[-1]}.jsonl"
      http_default = "https://github.com/google-deepmind/formal-papers"
      (ann_dir / "_defaults.json").write_text(
          json.dumps({"object": {"type": "lean", "uri": http_default}}) + "\n",
          encoding="utf-8",
      )

      # Empty `"object": []` is rejected.
      jsonl.write_text(
          json.dumps({"subject": [_classic_subject()], "object": [], "relation": "relatedMatch"}) + "\n",
          encoding="utf-8",
      )
      empty_errs, _ = ca.check_annotations(repo, ann_dir)
      self.assertTrue(
          any(e.gate == "LEAN_DECL" and "at least one lean object end" in e.message for e in empty_errs),
          empty_errs,
      )

      # Valid in-repo provenance `.tex` passes; escaping relative and absolute paths fail.
      ok_prov = {
          "subject": [{
              "type": "latex",
              "uri": "../../../../source/PaperLib/Combinatorics/CliqueSpectrum/CliquePolynomial.tex",
              "role": "used_to_build",
          }],
          "object": [{"location": {"module": SAMPLE_MOD}}],
      }
      jsonl.write_text(json.dumps(ok_prov) + "\n", encoding="utf-8")
      self.assertEqual(ca.check_annotations(repo, ann_dir)[0], [])

      for bad_tex_uri in ("../../../../../outside_secret.tex", str(outside_tex)):
        bad_prov = {
            "subject": [{"type": "latex", "uri": bad_tex_uri, "role": "used_to_build"}],
            "object": [{"location": {"module": SAMPLE_MOD}}],
        }
        jsonl.write_text(json.dumps(bad_prov) + "\n", encoding="utf-8")
        trav_errs, _ = ca.check_annotations(repo, ann_dir)
        self.assertTrue(
            any(e.gate == "AUTHORITY" and "escapes repo root" in e.message for e in trav_errs),
            (bad_tex_uri, trav_errs),
        )

      # Under HTTP(S) `_defaults.json`, canonical HTTPS passes while non-HTTP(S), `..`, and bare paths fail.
      for bad_obj_uri in (
          "urn:lean:PaperLib.Combinatorics.CliqueSpectrum.CliquePolynomial",
          "file:///etc/passwd",
          "PaperLib/Combinatorics/CliqueSpectrum/CliquePolynomial.lean",
          "/etc/passwd",
          "..",
          "../../../..",
          f"{http_default}/../../evil",
          f"{http_default}/%2e%2e/evil",
      ):
        rec = {
            "subject": [_classic_subject()],
            "object": [{"type": "lean", "uri": bad_obj_uri, "location": {"module": SAMPLE_MOD}}],
            "relation": "relatedMatch",
        }
        jsonl.write_text(json.dumps(rec) + "\n", encoding="utf-8")
        uri_errs, _ = ca.check_annotations(repo, ann_dir)
        self.assertTrue(
            any(e.gate == "LEAN_DECL" and "object[0].uri" in e.message for e in uri_errs),
            (bad_obj_uri, uri_errs),
        )

      # Under local `..` `_defaults.json`, inherited `..` passes while escaping `..` and non-HTTP schemes fail.
      (ann_dir / "_defaults.json").write_text(
          json.dumps({"object": {"type": "lean", "uri": ".."}}) + "\n",
          encoding="utf-8",
      )
      jsonl.write_text(
          json.dumps({
              "subject": [_classic_subject()],
              "object": [{"location": {"module": SAMPLE_MOD}}],
              "relation": "relatedMatch",
          }) + "\n",
          encoding="utf-8",
      )
      self.assertEqual(ca.check_annotations(repo, ann_dir)[0], [])

      for bad_local_uri in (
          "../../../../../../../..",
          "../../outside_secret.tex",
          "urn:lean:PaperLib.Foo",
          "file:///etc/passwd",
          "PaperLib/Foo.lean",
          f"{http_default}/../evil",
      ):
        jsonl.write_text(
            json.dumps({
                "subject": [_classic_subject()],
                "object": [{"type": "lean", "uri": bad_local_uri, "location": {"module": SAMPLE_MOD}}],
                "relation": "relatedMatch",
            }) + "\n",
            encoding="utf-8",
        )
        local_errs, _ = ca.check_annotations(repo, ann_dir)
        self.assertTrue(
            any(e.gate == "LEAN_DECL" and "object[0].uri" in e.message for e in local_errs),
            (bad_local_uri, local_errs),
        )


if __name__ == "__main__":
  unittest.main()
