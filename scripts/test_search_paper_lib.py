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

"""Unit tests for `scripts/search_paper_lib.py` (stratified index, `--sig`, L2, `--doi`/`--bib`)."""

from __future__ import annotations

import contextlib
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import time
import unittest
from unittest import mock

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
  sys.path.insert(0, str(_HERE))

import search_paper_lib as sh  # noqa: E402


def _write_lean(path: Path, body: str, *, imports: tuple[str, ...] = ()) -> Path:
  path.parent.mkdir(parents=True, exist_ok=True)
  imp = "".join(f"public import {m}\n" for m in imports)
  path.write_text(f"module\n\n{imp + chr(10) if imp else ''}public section\n\n{body}\n\nend\n", encoding="utf-8")
  return path


def _run_cli(args: list[str]) -> tuple[int, str, str]:
  out, err = io.StringIO(), io.StringIO()
  with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
    rc = sh.main(args)
  return rc, out.getvalue(), err.getvalue()


def _run_cli_json(args: list[str], *, index: Path | None = None) -> tuple[int, dict[str, object]]:
  env_ctx = mock.patch.dict(os.environ, {"FORMAL_PAPERS_DECL_INDEX": str(index)}) if index else contextlib.nullcontext()
  with env_ctx:
    rc, out, _ = _run_cli([*args, "--json"])
  return rc, (json.loads(out.strip()) if out.strip() else {})


def _csl(cid: str, title: str, authors: list[tuple[str, str]], year: int, **extra: object) -> dict[str, object]:
  return {
      "id": cid, "type": "article-journal", "title": title,
      "author": [{"family": fam, "given": giv} for fam, giv in authors],
      "issued": {"date-parts": [[year]]}, **extra,
  }


def _annotation(
    role: str, citation: dict[str, object], identifiers: dict[str, str],
    objects: list[tuple[str, str | None]] | None, *, locator: str = "", relation: str = "exactMatch",
) -> dict[str, object]:
  subject: dict[str, object] = {"type": "generic", "role": role, "citation": citation}
  if citation.get("DOI"):
    subject["uri"] = f"https://doi.org/{citation['DOI']}"
  if identifiers:
    subject["identifiers"] = identifiers
  if locator:
    subject["title"] = locator
  ann: dict[str, object] = {"subject": [subject], "relation": relation}
  if objects is not None:
    ann["object"] = [
        {"location": {"module": mod, **({"declaration": decl} if decl else {})}}
        for mod, decl in objects
    ]
  return ann


def _write_jsonl(path: Path, rows: list[dict[str, object] | str]) -> Path:
  path.parent.mkdir(parents=True, exist_ok=True)
  payload = "".join((r if isinstance(r, str) else json.dumps(r, ensure_ascii=False)) + "\n" for r in rows)
  path.write_text(payload, encoding="utf-8")
  return path


def _seed_annotations_root(repo: Path) -> Path:
  ann = repo / "annotations"
  ann.mkdir(parents=True, exist_ok=True)
  (ann / "_defaults.json").write_text(json.dumps({"object": {"type": "lean", "uri": ".."}}), encoding="utf-8")
  (ann / "README.md").write_text("# Literature References\n", encoding="utf-8")
  return ann


_DUALITY = "PaperLib.Algebra.ClusterAlgebra.Duality"
_FZ4 = _csl(
    "FominZelevinsky2007", "Cluster algebras IV: Coefficients",
    [("Fomin", "Sergey"), ("Zelevinsky", "Andrei")], 2007,
    **{"container-title": "Compositio Mathematica", "DOI": "10.1112/S0010437X06002521"},
)
_FZ4_IDS = {"openalex": "W2076583843", "arxiv": "math/0602259"}
_HARTSHORNE = _csl(
    "Hartshorne1977", "Algebraic Geometry", [("Hartshorne", "Robin")], 1977,
    type="book", publisher="Springer", ISBN="0-387-90244-9",
)
_HARTSHORNE_IDS = {"mathlib_bib": "har77", "zbmath": "0367.14001", "mr": "MR0463157"}


class SearchHorizonV3Test(unittest.TestCase):
  """Tests stratified `#TOK`, Loogle `#TYPE_TOK`, L2 suggestions, and `--doi`/`--bib`."""

  def setUp(self) -> None:
    sh._INMEM_DELTA_CACHE.clear()
    sh._LAST_DELTA_MOD_STATE.clear()

  def test_stratified_postings_never_crowd_out_paperlib_and_fallback(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      ml_decls = "\n".join(f"def graphMlCarrier{i} : Nat := {i}" for i in range(650))
      tc_decls = "\n".join(f"def graphTcCarrier{i} : Nat := {i}" for i in range(650))
      _write_lean(
          repo / ".lake/packages/mathlib/Mathlib/Combinatorics/SimpleGraph/Bulk.lean",
          f"namespace SimpleGraph\n{ml_decls}\nend SimpleGraph",
      )
      _write_lean(
          repo / ".lake/packages/TauCeti/TauCeti/Combinatorics/SimpleGraph/Bulk.lean",
          f"namespace TauCeti.SimpleGraph\n{tc_decls}\nend TauCeti.SimpleGraph",
      )
      _write_lean(
          repo / "PaperLib/Combinatorics/SimpleGraph/Spectrum.lean",
          "namespace PaperLib.SimpleGraph\n"
          "/-- Spectral radius of a finite graph. -/\n"
          "def graphSpectralHub (n : Nat) : Nat := n\n"
          "/-- Positivity of the graph spectral hub. -/\n"
          "theorem graph_spectral_pos (n : Nat) : graphSpectralHub n = n := rfl\n"
          "end PaperLib.SimpleGraph",
      )
      idx = repo / ".lake/horizon_decl_index.tsv"
      stats = sh.build_index(repo, idx, workers=1)
      self.assertGreaterEqual(stats["carriers"], 1301)
      self.assertGreater(stats["type_tokens"], 0)

      mh_hits, _, _, _ = sh._search_index_mmap(
          idx, ["graph"], repo_root=repo, layers={"PaperLib"},
          kinds=sh.ALL_KINDS, carriers_mode=False, conjectures_mode=False, limit=30,
      )
      self.assertGreaterEqual(
          {r["name"] for r in mh_hits},
          {"PaperLib.SimpleGraph.graphSpectralHub", "PaperLib.SimpleGraph.graph_spectral_pos"},
      )

      mh_bulk = "\n".join(f"def overloadTokItem{i:04d} : Nat := {i}" for i in range(2120))
      _write_lean(
          repo / "PaperLib/Combinatorics/SimpleGraph/Overload.lean",
          f"namespace PaperLib.SimpleGraph\n{mh_bulk}\ndef overloadTokItem9999TailNeedle : Nat := 42\nend PaperLib.SimpleGraph",
      )
      sh.build_index(repo, idx, workers=1)
      rc, tail_res = _run_cli_json(["--repo-root", str(repo), "overload tailneedle"], index=idx)
      self.assertEqual(rc, 0)
      self.assertIn("PaperLib.SimpleGraph.overloadTokItem9999TailNeedle", [r["name"] for r in tail_res["results"]])  # type: ignore[index]

  def test_rarest_first_intersection_and_transparent_root_namespace(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      common = "\n".join(f"theorem continuousdifferentiable_bulk_{i:04d} : True := trivial" for i in range(2100))
      _write_lean(
          repo / "PaperLib/Analysis/Calculus/Bulk.lean",
          f"namespace PaperLib.Analysis\n{common}\ntheorem continuousdifferentiable_zqx_zzztail : True := trivial\nend PaperLib.Analysis",
      )
      for rel, ns in (
          (".lake/packages/mathlib/Mathlib/Combinatorics/SimpleGraph/Chromatic.lean", "SimpleGraph"),
          (".lake/packages/TauCeti/TauCeti/Combinatorics/SimpleGraph/Chromatic.lean", "TauCeti.SimpleGraph"),
          ("PaperLib/Combinatorics/SimpleGraph/ChromaticPolynomial.lean", "PaperLib.SimpleGraph"),
      ):
        _write_lean(repo / rel, f"namespace {ns}\ndef chromaticPolynomial (n : Nat) : Nat := n\nend {ns}")
      idx = repo / ".lake/horizon_decl_index.tsv"
      sh.build_index(repo, idx, workers=1)

      rc, rare_res = _run_cli_json(["--repo-root", str(repo), "continuousdifferentiable zqx"], index=idx)
      self.assertEqual(rc, 0)
      self.assertEqual(rare_res["results"][0]["name"], "PaperLib.Analysis.continuousdifferentiable_zqx_zzztail")  # type: ignore[index]

      for q in (
          "chromaticPolynomial", "SimpleGraph.chromaticPolynomial",
          "PaperLib.SimpleGraph.chromaticPolynomial", "TauCeti.SimpleGraph.chromaticPolynomial",
      ):
        rc_q, q_res = _run_cli_json(["--repo-root", str(repo), "--carriers", q], index=idx)
        self.assertEqual(rc_q, 0, q)
        self.assertEqual({r["layer"] for r in q_res["results"][:5]}, {"Mathlib", "TauCeti", "PaperLib"}, q)  # type: ignore[index]

  def test_512_char_signatures_docstrings_aliases_and_loogle_sig(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      _write_lean(
          repo / "PaperLib/Analysis/OperatorIdeal/Compact.lean",
          "namespace PaperLib.Analysis\n\n"
          "/-- Fredholm alternative for compact continuous linear operators on Banach spaces. -/\n"
          "theorem isCompactOperator_comp_clm\n"
          "    {𝕜 : Type*} [NontriviallyNormedField 𝕜]\n"
          "    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]\n"
          "    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]\n"
          "    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]\n"
          "    (T : E →L[𝕜] F) (S : F →L[𝕜] G)\n"
          "    (hT : IsCompactOperator T) : IsCompactOperator (S.comp T) := by\n  trivial\n\n"
          "def composeCLM {𝕜 E F G : Type*} (f : E →L[𝕜] F) (g : F →L[𝕜] G) : E →L[𝕜] G := sorry\n"
          "def unrelatedCLM {𝕜 E F G H : Type*} (f : E →L[𝕜] F) (g : G →L[𝕜] H) : E →L[𝕜] F := f\n"
          "theorem linearMap_nnreal_to_ennreal (f : E →ₗ[ℝ] F) (c : ℝ≥0) : (c : ℝ≥0∞) ≤ ⊤ := trivial\n"
          "theorem norm_integral_le_tsum (f : ℝ → ℝ) (a : ℕ → ℝ) : ‖∫ x, f x‖ ≤ ∑' n, ‖a n‖ := trivial\n"
          "theorem continuousOn_of_isCompact_hyp {s : Set ℝ} (hs : IsCompact s) : ContinuousOn id s := trivial\n"
          "theorem isCompact_image_of_continuous {s : Set ℝ} {f : ℝ → ℝ}\n"
          "    (hs : IsCompact s) (hf : Continuous f) : IsCompact (f '' s) := trivial\n\n"
          "/-- The Gagliardo–Slobodeckij fractional seminorm on measurable functions. -/\n"
          "def gagliardoSeminorm (s : ℝ) (u : ℝ → ℝ) : ℝ≥0∞ := 0\n\n"
          "/-- The Kantorovich–Rubinstein optimal transport distance between probability measures. -/\n"
          "def optTransportMetric (μ ν : Nat) : ℝ≥0∞ := 0\n"
          "end PaperLib.Analysis",
      )
      idx = repo / ".lake/horizon_decl_index.tsv"
      sh.build_index(repo, idx, layers=("PaperLib",), workers=1)

      rc, s_res = _run_cli_json(["--repo-root", str(repo), "isCompactOperator_comp_clm"], index=idx)
      self.assertEqual(rc, 0)
      full_sig = str(s_res["results"][0]["signature"])  # type: ignore[index]
      self.assertTrue(250 < len(full_sig) <= 512 and "…" not in full_sig)
      self.assertIn("IsCompactOperator (S.comp T)", full_sig)

      t0 = time.perf_counter()
      rc_lg, lg_res = _run_cli_json(["--repo-root", str(repo), "--sig", "?a →L[?k] ?b, IsCompactOperator _ |- _",], index=idx)
      self.assertEqual(rc_lg, 0)
      self.assertLess((time.perf_counter() - t0) * 1000.0, 2000.0)
      self.assertEqual([r["name"] for r in lg_res["results"]], ["PaperLib.Analysis.isCompactOperator_comp_clm"])  # type: ignore[index]

      def _sig_names(pat: str) -> list[str]:
        _, res = _run_cli_json(["--repo-root", str(repo), "--sig", pat], index=idx)
        return [r["name"] for r in res["results"]]  # type: ignore[index]

      comp_names = _sig_names("?a →L[?k] ?b, ?b →L[?k] ?c |- ?a →L[?k] ?c")
      self.assertIn("PaperLib.Analysis.composeCLM", comp_names)
      self.assertNotIn("PaperLib.Analysis.unrelatedCLM", comp_names)
      self.assertEqual(_sig_names("ContinuousLinearMap, IsCompactOperator |- IsCompactOperator _"), ["PaperLib.Analysis.isCompactOperator_comp_clm"])
      self.assertEqual(_sig_names("LinearMap, NNReal |- ENNReal"), ["PaperLib.Analysis.linearMap_nnreal_to_ennreal"])
      self.assertIn("PaperLib.Analysis.norm_integral_le_tsum", _sig_names("integral, tsum, norm"))
      self.assertEqual(_sig_names("Continuous _ |- IsCompact _"), ["PaperLib.Analysis.isCompact_image_of_continuous"])

      for q, want in (("Slobodeckij", "PaperLib.Analysis.gagliardoSeminorm"), ("Wasserstein", "PaperLib.Analysis.optTransportMetric")):
        _, res = _run_cli_json(["--repo-root", str(repo), q], index=idx)
        self.assertIn(want, [r["name"] for r in res["results"]])  # type: ignore[index]

  def test_suggest_module_never_leaks_noncanonical_l2(self) -> None:
    hub_sets: dict[str, set[str]] = sh.load_canonical_taxonomy(_HERE.parent)["hub_sets"]  # type: ignore[assignment]
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      for i in range(14):
        _write_lean(
            repo / f"PaperLib/Probability/GaussianComparison/Slepian{i}.lean",
            f"namespace PaperLib.Probability\ndef slepianBound{i} : Nat := {i}\nend PaperLib.Probability",
        )
      for i in range(12):
        _write_lean(
            repo / f"PaperLib/Topology/SurfaceMappingClass/DehnTwist{i}.lean",
            f"namespace PaperLib.Topology\ndef dehnTwist{i} : Nat := {i}\nend PaperLib.Topology",
        )
      idx = repo / ".lake/horizon_decl_index.tsv"
      sh.build_index(repo, idx, layers=("PaperLib",), workers=1)

      for sp in (
          "Gaussian comparison Slepian",
          "PaperLib/Probability/GaussianComparison/SudakovFernique.lean",
          "SurfaceMappingClass Dehn twist",
          "PaperLib/Topology/SurfaceMappingClass/TwistGen.lean",
          "RandomMatrixUniversality edge",
          "PaperLib/Analysis/BanachSpaceCustomSilo/Basic.lean",
          "PaperLib/NumericalAnalysis/GaussianProcess/Matern.lean",
      ):
        homes = sh.suggest_module(repo, sp, index_path=idx)["recommended_homes"]  # type: ignore[index]
        self.assertTrue(homes, sp)
        for h in homes:
          self.assertTrue(h["canonical_hub"] and h["subarea"] in hub_sets[h["area"]], (sp, h))

      self.assertEqual(
          sh.suggest_module(repo, "PaperLib/Topology/SurfaceMappingClass/TwistGen.lean", index_path=idx)["recommended_homes"][0]["path"],  # type: ignore[index]
          "PaperLib/LowDimTopology/MappingClassGroup/",
      )
      self.assertEqual(
          sh.suggest_module(repo, "RandomMatrixUniversality", index_path=idx)["recommended_homes"][0]["path"],  # type: ignore[index]
          "PaperLib/Probability/RandomMatrix/",
      )
      strict_rep = sh.check_l2_paths(
          repo, ["PaperLib/Probability/GaussianComparison/NewLeaf.lean"], index_path=idx, grandfather_existing=False,
      )
      self.assertFalse(strict_rep["ok"])
      self.assertEqual(strict_rep["results"][0]["target_l2"], "Probability/Gaussian")  # type: ignore[index]

  def test_double_truncated_fallback_check_names_and_corrupt_index(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      decls_a = "\n".join(f"def alphaOnly{i:04d} : Nat := {i}" for i in range(2060))
      decls_b = "\n".join(f"def betaOnly{i:04d} : Nat := {i}" for i in range(2060))
      _write_lean(
          repo / "PaperLib/Algebra/Group/Bulk.lean",
          f"namespace PaperLib.Algebra\n{decls_a}\n{decls_b}\ndef zzzAlphaBetaJoint : Nat := 99\nend PaperLib.Algebra",
      )
      idx = repo / ".lake/horizon_decl_index.tsv"
      sh.build_index(repo, idx, layers=("PaperLib",), workers=1)

      rc, jt_res = _run_cli_json(["--repo-root", str(repo), "alpha beta"], index=idx)
      self.assertEqual(rc, 0)
      self.assertEqual([r["name"] for r in jt_res["results"]], ["PaperLib.Algebra.zzzAlphaBetaJoint"])  # type: ignore[index]

      found = sh.check_names(
          repo, ["PaperLib.Algebra.zzzAlphaBetaJoint", "PaperLib.Algebra.doesNotExist"],
          index_path=idx, layers={"PaperLib"},
      )
      self.assertEqual(len(found["PaperLib.Algebra.zzzAlphaBetaJoint"]), 1)
      self.assertEqual(found["PaperLib.Algebra.doesNotExist"], [])

      # Corrupt/stale-header index degrades gracefully without crashing; removed flags exit 2.
      bad_idx = repo / ".lake/corrupt.tsv"
      bad_idx.write_bytes(b"corrupt\n")
      rc_bad, bad_res = _run_cli_json(["--repo-root", str(repo), "zzzAlphaBetaJoint"], index=bad_idx)
      self.assertEqual((rc_bad, bad_res["results"]), (0, []))
      for dropped in ("--area", "--substring"):
        with self.assertRaises(SystemExit) as ctx, contextlib.redirect_stderr(io.StringIO()):
          sh.parse_args([dropped, "foo"])
        self.assertEqual(ctx.exception.code, 2)

  def test_doi_and_bib_lookup_across_annotations_and_live_megatheorems(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      ann = _seed_annotations_root(repo)
      clique = "PaperLib.Combinatorics.SimpleGraph.CliquePolynomial"
      _write_jsonl(
          ann / "PaperLib/Combinatorics/SimpleGraph/CliquePolynomial.jsonl",
          [
              _annotation(
                  "proves",
                  _csl("BN07", "Cliques and the spectral radius", [("Bollobás", "Béla"), ("Nikiforov", "Vladimir")], 2007, DOI="10.1016/j.jctb.2007.02.001"),
                  {"openalex": "W2038912345", "mr": "MR2344144", "zbmath": "1122.05056"},
                  [(clique, "PaperLib.SimpleGraph.cliquePolynomial")],
              ),
              _annotation(
                  "states", _csl("Ex25", "Sharp clique bounds", [("Example", "Alice")], 2025),
                  {"arxiv": "2501.12345", "openalex": "W9999000011"},
                  [(clique, "PaperLib.SimpleGraph.sharpCliqueBound")],
              ),
          ],
      )
      _write_jsonl(
          ann / "PaperLib/AlgebraicGeometry/Scheme/Basic.jsonl",
          [_annotation(
              "exposition",
              _csl("Har77", "Algebraic Geometry", [("Hartshorne", "Robin")], 1977, type="book", ISBN="978-0-387-90244-9"),
              {"mr": "MR0463157"}, [("PaperLib.AlgebraicGeometry.Scheme.Basic", None)],
          )],
      )
      mega_p = repo / "PaperLib/Algebra/ClusterAlgebra/FiniteTypeClassification.lean"
      mega_p.parent.mkdir(parents=True, exist_ok=True)
      mega_p.write_text(
          "module\nnamespace PaperLib.ClusterAlgebra\n"
          "/-- S. Fomin and A. Zelevinsky, Cluster algebras. II. Finite type classification, "
          "Invent. Math. 154 (2003), 63-121, doi:10.1007/s00222-003-0302-y. -/\n"
          "megatheorem fominZelevinsky_finiteType_iff : True\n"
          "end PaperLib.ClusterAlgebra\n",
          encoding="utf-8",
      )

      rc, rep = _run_cli_json([
          "--repo-root", str(repo), "--doi",
          "https://doi.org/10.1016/J.JCTB.2007.02.001", "W2038912345",
          "0-387-90244-9", "arXiv:2501.12345v3", "Fomin Zelevinsky 2003",
      ])
      self.assertEqual((rc, rep["matched_queries"]), (0, 5))

      rc_txt, text, _ = _run_cli(["--repo-root", str(repo), "--doi", "10.1016/j.jctb.2007.02.001"])
      self.assertEqual(rc_txt, 0)
      self.assertIn("`annotations/PaperLib/**/*.jsonl` refs in 2 files", text)
      self.assertIn(f"[primary: proves] {clique} -> PaperLib.SimpleGraph.cliquePolynomial", text)

      bib_p, bbl_p = repo / "paper.bib", repo / "paper.bbl"
      bib_p.write_text(
          "@article{BN07, author={Bollob{\\'a}s, B{\\'e}la and Nikiforov, Vladimir}, title={Cliques and the spectral radius}, year={2007}, doi={10.1016/j.jctb.2007.02.001}}\n"
          "@book{Har77, author={Hartshorne, Robin}, title={Algebraic Geometry}, year={1977}, isbn={9780387902449}}\n"
          "@article{Unrelated99, author={Nobody, Z.}, title={Completely Unrelated}, year={1999}}\n",
          encoding="utf-8",
      )
      bbl_p.write_text(
          "\\begin{thebibliography}{9}\n"
          "\\bibitem{FZ03} S.~Fomin and A.~Zelevinsky, \\emph{Cluster algebras. II. Finite type classification}, Invent. Math. 154 (2003), 63--121.\n"
          "\\end{thebibliography}\n",
          encoding="utf-8",
      )
      rc_b, bib_rep = _run_cli_json(["--repo-root", str(repo), "--bib", str(bib_p), str(bbl_p)])
      self.assertEqual(rc_b, 0)
      self.assertEqual({r["query"] for r in bib_rep["results"]}, {"BN07", "Har77", "FZ03"})  # type: ignore[index]
      self.assertEqual(bib_rep["unmatched"], ["Unrelated99"])


class LiteratureLinksAnnotationsTest(unittest.TestCase):
  """`--doi` / `--bib` over `annotations/PaperLib/**/*.jsonl` (`literature-links`)."""

  def _seed(self, repo: Path) -> None:
    ann = _seed_annotations_root(repo)
    _write_jsonl(
        ann / "PaperLib/Algebra/ClusterAlgebra/Duality.jsonl",
        [
            _annotation(
                "defines", _FZ4, _FZ4_IDS,
                [(_DUALITY, "PaperLib.ClusterAlgebra.gMatrix"), (_DUALITY, "PaperLib.ClusterAlgebra.gVector")],
                locator="Section 6, Proposition 6.6", relation="closeMatch",
            ),
            "{this line is not JSON",
            "",
            _annotation(
                "proves", _FZ4, _FZ4_IDS, [(_DUALITY, "PaperLib.ClusterAlgebra.gMatrix_mul_matrixAtWord")],
                locator="Section 6, eq. (6.14)",
            ),
            {
                "subject": [{
                    "type": "latex", "uri": "../../../../source/Papers/arxiv-2401.00001/main.tex",
                    "role": "used_to_build", "identifiers": {"arxiv": "2401.00001"},
                }],
                "object": [{"location": {"module": _DUALITY}}],
                "relation": "relatedMatch",
            },
            _annotation(
                "conjectures",
                _csl(
                    "Grothendieck1971", "Éléments de géométrie algébrique I",
                    [("Grothendieck", "Alexander"), ("Dieudonné", "Jean")], 1971,
                    **{"original-date": {"date-parts": [[1960]]}, "publisher": "Springer"},
                ),
                {"openalex": "W1500000001"},
                [(_DUALITY, "PaperLib.ClusterAlgebra.SignCoherenceConjecture")],
            ),
        ],
    )
    _write_jsonl(
        ann / "PaperLib/AlgebraicGeometry/Scheme/Basic.jsonl",
        [_annotation(
            "exposition", _HARTSHORNE, _HARTSHORNE_IDS, [("PaperLib.AlgebraicGeometry.Scheme.Basic", "")],
            locator="Chapter II", relation="relatedMatch",
        )],
    )
    _write_jsonl(
        ann / "PaperLib/AlgebraicGeometry/Scheme/Proj.jsonl",
        [_annotation(
            "defines", _HARTSHORNE, _HARTSHORNE_IDS,
            [("PaperLib.AlgebraicGeometry.Scheme.Proj", "PaperLib.Scheme.proj")],
            locator="Chapter II, Section 2, p. 76",
        )],
    )

  def test_doi_lookup_attributes_declaration_fqns_per_module(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      self._seed(repo)
      expected = {
          "https://doi.org/10.1112/S0010437X06002521": "doi:10.1112/s0010437x06002521",
          "W2076583843": "openalex:W2076583843",
          "arXiv:math/0602259v2": "arxiv:math/0602259",
          "Fomin Zelevinsky 2007": "author_year:fomin+zelevinsky:2007",
      }
      rc, rep = _run_cli_json(["--repo-root", str(repo), "--doi", *expected, "arXiv:2401.00001"])
      self.assertEqual((rc, rep["corpus_annotation_entries"], rep["corpus_annotation_files"]), (0, 4, 3))
      self.assertEqual(rep["unmatched"], ["arXiv:2401.00001"])
      by_query = {r["query"]: r["matches"] for r in rep["results"]}  # type: ignore[index]
      want_decls = [
          "PaperLib.ClusterAlgebra.gMatrix", "PaperLib.ClusterAlgebra.gVector",
          "PaperLib.ClusterAlgebra.gMatrix_mul_matrixAtWord",
      ]
      for q, mby in expected.items():
        (hit,) = by_query[q]
        self.assertEqual((hit["matched_by"], hit["source"], hit["module"]), (mby, "annotations_jsonl", _DUALITY))
        self.assertEqual(hit["path"], "annotations/PaperLib/Algebra/ClusterAlgebra/Duality.jsonl")
        self.assertEqual((hit["declarations"], hit["role"], hit["roles"], hit["annotation_count"]), (want_decls, "primary", ["defines", "proves"], 2))
      hit = by_query["W2076583843"][0]
      self.assertEqual((hit["ref_id"], hit["year"], hit["venue"]), ("FominZelevinsky2007", 2007, "Compositio Mathematica"))
      self.assertEqual(hit["authors"], ["Sergey Fomin", "Andrei Zelevinsky"])
      self.assertEqual(hit["links"], [
          {"role": "defines", "locator": "Section 6, Proposition 6.6", "declarations": want_decls[:2], "relation": "closeMatch", "line": 1},
          {"role": "proves", "locator": "Section 6, eq. (6.14)", "declarations": want_decls[2:], "relation": "exactMatch", "line": 4},
      ])

  def test_mathlib_bib_isbn_mr_zbl_role_rank_and_reprint_year(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      self._seed(repo)
      queries = {
          "mathlib_bib:har77": "mathlib_bib:har77", "HAR77": "mathlib_bib:har77",
          "978-0-387-90244-9": "isbn:9780387902449", "MR0463157": "mr:MR463157",
          "Zbl 0367.14001": "zbl:0367.14001", "Hartshorne 1977": "author_year:hartshorne:1977",
      }
      rc, rep = _run_cli_json(["--repo-root", str(repo), "--doi", *queries])
      self.assertEqual((rc, rep["unmatched"]), (0, []))
      by_query = {r["query"]: r["matches"] for r in rep["results"]}  # type: ignore[index]
      for q, mby in queries.items():
        ms = by_query[q]
        self.assertEqual([m["matched_by"] for m in ms], [mby, mby])
        self.assertEqual(
            [(m["module"], m["role"]) for m in ms],
            [("PaperLib.AlgebraicGeometry.Scheme.Proj", "primary"), ("PaperLib.AlgebraicGeometry.Scheme.Basic", "exposition")],
        )
        self.assertEqual((ms[0]["declarations"], ms[0]["mathlib_bib"], ms[1]["locator"]), (["PaperLib.Scheme.proj"], "har77", "Chapter II"))
        self.assertNotIn("declarations", ms[1])

      for q in ("Grothendieck 1971", "Grothendieck Dieudonne 1960", "W1500000001"):
        _, y_rep = _run_cli_json(["--repo-root", str(repo), "--doi", q])
        (hit,) = y_rep["results"][0]["matches"]  # type: ignore[index]
        self.assertEqual((hit["role"], hit["roles"], hit["year"], hit["original_year"]), ("primary", ["conjectures"], 1971, 1960))
        self.assertEqual(hit["declarations"], ["PaperLib.ClusterAlgebra.SignCoherenceConjecture"])

  def test_bib_file_cross_reference_and_citekey_collision_guard(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      self._seed(repo)
      bib_p = repo / "paper.bib"
      bib_p.write_text(
          "@article{FZ4, author={Fomin, Sergey and Zelevinsky, Andrei}, title={Cluster algebras {IV}: Coefficients}, year={2007}, doi={10.1112/S0010437X06002521}}\n"
          "@misc{FZ4arxiv, title={Cluster algebras IV}, eprint={math/0602259}, archivePrefix={arXiv}}\n"
          "@misc{EGAoa, title={EGA I}, note={https://openalex.org/W1500000001}}\n"
          "@book{har77, author={Hartshorne, Robin}, title={Algebraic Geometry}, year={1977}}\n"
          "@article{Unrelated99, author={Nobody, Z.}, title={Completely Unrelated}, year={1999}}\n",
          encoding="utf-8",
      )
      clash_au = repo / "clash_author.bib"
      clash_au.write_text("@book{har77, author={Harris, Joe}, title={A First Course}, year={1977}}\n", encoding="utf-8")
      clash_yr = repo / "clash_year.bib"
      clash_yr.write_text("@book{har77, author={Hartshorne, Robin}, title={Deformation Theory}, year={2010}}\n", encoding="utf-8")

      rc, rep = _run_cli_json(["--repo-root", str(repo), "--bib", str(bib_p), str(clash_au), str(clash_yr)])
      self.assertEqual((rc, rep["unmatched"]), (0, ["Unrelated99", "har77", "har77"]))
      got = {(Path(str(r["bib_file"])).name, r["query"]): r["matches"] for r in rep["results"]}  # type: ignore[union-attr]
      self.assertEqual(
          {k[1]: ms[0]["matched_by"] for k, ms in got.items() if k[0] == "paper.bib"},
          {"FZ4": "doi:10.1112/s0010437x06002521", "FZ4arxiv": "arxiv:math/0602259", "EGAoa": "openalex:W1500000001", "har77": "mathlib_bib:har77"},
      )
      self.assertIn("PaperLib.ClusterAlgebra.gVector", got[("paper.bib", "FZ4")][0]["declarations"])

  def test_title_words_and_free_text_bib_argument(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      self._seed(repo)
      _, rep = _run_cli_json([
          "--repo-root", str(repo), "--doi",
          "Cluster algebras IV: Coefficients", "Algebraic Geometry 1977",
          "Algebraic Geometry 1978", "Coefficients", "Cluster algebras IV: Cohomology",
      ])
      self.assertEqual(rep["unmatched"], ["Algebraic Geometry 1978", "Coefficients", "Cluster algebras IV: Cohomology"])
      by_q = {r["query"]: [(m["module"], m["matched_by"]) for m in r["matches"]] for r in rep["results"]}  # type: ignore[index]
      self.assertEqual(by_q["Cluster algebras IV: Coefficients"], [(_DUALITY, "title:cluster+algebras+coefficients")])
      self.assertEqual(by_q["Algebraic Geometry 1977"], [
          ("PaperLib.AlgebraicGeometry.Scheme.Proj", "title:algebraic+geometry:1977"),
          ("PaperLib.AlgebraicGeometry.Scheme.Basic", "title:algebraic+geometry:1977"),
      ])

      _write_jsonl(
          repo / "annotations/PaperLib/AlgebraicGeometry/Scheme/Remarks.jsonl",
          [_annotation(
              "exposition",
              _csl("Reader2001", "Remarks on Algebraic Geometry after Hartshorne", [("Reader", "Ann")], 2001, DOI="10.5555/remarks.2001"),
              {}, [("PaperLib.AlgebraicGeometry.Scheme.Remarks", "")],
          )],
      )
      _, au_rep = _run_cli_json(["--repo-root", str(repo), "--doi", "Hartshorne Algebraic Geometry"])
      self.assertEqual({m["matched_by"] for m in au_rep["results"][0]["matches"]}, {"author_year:hartshorne"})  # type: ignore[index]
      _, ti_rep = _run_cli_json(["--repo-root", str(repo), "--doi", "Remarks Algebraic Geometry"])
      self.assertEqual(
          [(m["module"], m["matched_by"]) for m in ti_rep["results"][0]["matches"]],  # type: ignore[index]
          [("PaperLib.AlgebraicGeometry.Scheme.Remarks", "title:remarks+algebraic+geometry")],
      )

      rc, out, err = _run_cli([
          "--repo-root", str(repo), "--json",
          "--bib", "S. Fomin and A. Zelevinsky, Cluster algebras IV: Coefficients (2007)",
      ])
      self.assertEqual(rc, 0)
      self.assertIn("is not a file; looking it up as a free-text reference", err)
      (hit,) = json.loads(out)["results"][0]["matches"]
      self.assertEqual((hit["module"], hit["matched_by"]), (_DUALITY, "author_year:fomin+zelevinsky:2007"))

      rc_miss, miss_rep = _run_cli_json(["--repo-root", str(repo), "--bib", str(repo / "gone.bib")])
      self.assertEqual((rc_miss, len(miss_rep["errors"]), miss_rep["queries_checked"]), (1, 1, 0))  # type: ignore[arg-type]

  def test_urn_uris_multiple_isbns_balanced_paren_dois_and_defaults(self) -> None:
    for raw, want in (
        ("10.1016/0095-8956(86)90069-9", "10.1016/0095-8956(86)90069-9"),
        ("https://doi.org/10.1016/S0079-8169(08)X6037-4.", "10.1016/s0079-8169(08)x6037-4"),
        ("(doi:10.1016/0095-8956(86)90070-5).", "10.1016/0095-8956(86)90070-5"),
        ("(doi:10.1016/j.jctb.2007.02.001)", "10.1016/j.jctb.2007.02.001"),
        ("see doi:10.1000/foo(bar), and", "10.1000/foo(bar)"),
    ):
      self.assertEqual(sh.normalize_doi_id(raw), want, raw)

    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      ann = _seed_annotations_root(repo)
      mod = "PaperLib.RingTheory.Morita.Basic"
      lam = _annotation("exposition", _csl("Lam1999", "Lectures on Modules and Rings", [("Lam", "T. Y.")], 1999, type="book"), {}, [(mod, "")])
      lam["subject"][0]["uri"] = "urn:isbn:0-387-98428-3"  # type: ignore[index]
      jacobson = _annotation(
          "states",
          _csl("Jacobson1985", "Basic Algebra I", [("Jacobson", "Nathan")], 1985, type="book", ISBN="978-0-7167-1480-4; 978-0-486-47189-1"),
          {}, [(mod, "PaperLib.Morita.density")],
      )
      serre = _annotation("exposition", _csl("serre1968", "Corps locaux", [("Serre", "Jean-Pierre")], 1968, type="book"), {}, [(mod, "")])
      serre["subject"][0]["uri"] = "urn:mathlib-bib:serre1968"  # type: ignore[index]
      _write_jsonl(ann / "PaperLib/RingTheory/Morita/Basic.jsonl", [lam, jacobson, serre])

      queries = {
          "978-0-387-98428-5": ("isbn:9780387984285", "Lectures on Modules and Rings"),
          "0387984283": ("isbn:9780387984285", "Lectures on Modules and Rings"),
          "978-0-7167-1480-4": ("isbn:9780716714804", "Basic Algebra I"),
          "9780486471891": ("isbn:9780486471891", "Basic Algebra I"),
          "mathlib_bib:serre1968": ("mathlib_bib:serre1968", "Corps locaux"),
          "serre1968": ("mathlib_bib:serre1968", "Corps locaux"),
      }
      _, rep = _run_cli_json(["--repo-root", str(repo), "--doi", *queries])
      self.assertEqual(rep["unmatched"], [])
      self.assertEqual(
          {r["query"]: (r["matches"][0]["matched_by"], r["matches"][0]["title"]) for r in rep["results"]},  # type: ignore[union-attr]
          queries,
      )

      # Folder `_defaults.json` inheritance: module template, SKOS `relation`, non-Lean `type`, and `.json` single file.
      folder = ann / "PaperLib/Topology/Homotopy"
      folder.mkdir(parents=True)
      shared = "PaperLib.Topology.Homotopy.Shared"
      (folder / "_defaults.json").write_text(json.dumps({"object": {"location": {"module": shared}}}), encoding="utf-8")
      cite = lambda n: _csl(f"H{n}", f"Topology {n}", [("Hatcher", "Allen")], 2000 + n, DOI=f"10.1234/hatcher.{n}")
      no_obj = _annotation("exposition", cite(1), {}, None)
      empty_end = {**_annotation("states", cite(2), {}, None), "object": [{}]}
      decl_only = {**_annotation("proves", cite(3), {}, None), "object": [{"location": {"declaration": "PaperLib.Homotopy.pi1"}}]}
      _write_jsonl(folder / "Group.jsonl", [no_obj, empty_end, decl_only])
      (folder / "Single.json").write_text(
          json.dumps(_annotation("defines", cite(4), {}, [("PaperLib.Topology.Homotopy.Single", "PaperLib.Homotopy.loop")])),
          encoding="utf-8",
      )
      survey = ann / "PaperLib/Topology/Survey"
      survey.mkdir(parents=True)
      (survey / "_defaults.json").write_text(json.dumps({"relation": "relatedMatch"}), encoding="utf-8")
      inh_rel = _annotation("states", cite(5), {}, [("PaperLib.Topology.Survey.Notes", "PaperLib.Survey.thm")])
      del inh_rel["relation"]
      _write_jsonl(survey / "Notes.jsonl", [inh_rel])
      bp = ann / "PaperLib/Topology/Blueprint"
      bp.mkdir(parents=True)
      (bp / "_defaults.json").write_text(json.dumps({"object": {"type": "latex"}}), encoding="utf-8")
      _write_jsonl(bp / "Notes.jsonl", [_annotation("states", cite(6), {}, [("PaperLib.Topology.Blueprint.Notes", "PaperLib.Blueprint.tex")])])

      _, d_rep = _run_cli_json(["--repo-root", str(repo), "--doi", *(f"10.1234/hatcher.{n}" for n in range(1, 7))])
      self.assertEqual(d_rep["unmatched"], ["10.1234/hatcher.6"])
      self.assertEqual(d_rep["results"][4]["matches"][0]["links"][0]["relation"], "relatedMatch")  # type: ignore[index]
      self.assertEqual(
          {r["query"]: (r["matches"][0]["module"], r["matches"][0].get("declarations")) for r in d_rep["results"]},  # type: ignore[union-attr]
          {
              "10.1234/hatcher.1": (shared, None),
              "10.1234/hatcher.2": (shared, None),
              "10.1234/hatcher.3": ("PaperLib.Topology.Homotopy.Group", ["PaperLib.Homotopy.pi1"]),
              "10.1234/hatcher.4": ("PaperLib.Topology.Homotopy.Single", ["PaperLib.Homotopy.loop"]),
              "10.1234/hatcher.5": ("PaperLib.Topology.Survey.Notes", ["PaperLib.Survey.thm"]),
          },
      )


if __name__ == "__main__":
  unittest.main()
