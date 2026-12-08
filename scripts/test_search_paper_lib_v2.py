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

"""Unit tests for `scripts/search_paper_lib.py` taxonomy, delta overlay, L2 & revdeps."""

from __future__ import annotations

import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
  sys.path.insert(0, str(_HERE))

import search_paper_lib as sh  # noqa: E402


def _git(cwd: Path, *args: str) -> str:
  return subprocess.run(
      [
          "git", "-C", str(cwd), "-c", "user.name=Test",
          "-c", "user.email=test@example.com", "-c", "commit.gpgsign=false", *args,
      ],
      capture_output=True, text=True, check=True,
  ).stdout.strip()


def _write_lean(path: Path, body: str) -> Path:
  path.parent.mkdir(parents=True, exist_ok=True)
  path.write_text(f"module\n\npublic section\n\n{body}\nend\n", encoding="utf-8")
  return path


def _write_paired_horizon(repo: Path, sub_no_ext: str, lean_body: str, ns: str = "TestNs") -> Path:
  lp = repo / "PaperLib" / f"{sub_no_ext}.lean"
  tp = repo / "source/PaperLib" / f"{sub_no_ext}.tex"
  lp.parent.mkdir(parents=True, exist_ok=True)
  tp.parent.mkdir(parents=True, exist_ok=True)
  lp.write_text(
      f"module\n\n/-!\n# {lp.stem}\n\nStandalone textbook formulation.\n-/\n"
      f"public section\n\nnamespace {ns}\n{lean_body}\nend {ns}\n\nend\n",
      encoding="utf-8",
  )
  lbl = sub_no_ext.lower().replace("/", "_")
  tp.write_text(
      f"\\section{{{lp.stem}}}\\label{{sec:{lbl}}}\n"
      f"\\begin{{theorem}}\\label{{thm:{lbl}}}\nStatement.\n\\end{{theorem}}\n"
      f"\\begin{{proof}}\nDirect.\n\\end{{proof}}\n",
      encoding="utf-8",
  )
  return lp


def _run_cli(args: list[str], *, index: Path | None = None) -> tuple[int, str, str]:
  out, err = io.StringIO(), io.StringIO()
  env_ctx = mock.patch.dict(os.environ, {"FORMAL_PAPERS_DECL_INDEX": str(index)}) if index else contextlib.nullcontext()
  with env_ctx, contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
    rc = sh.main(args)
  return rc, out.getvalue(), err.getvalue()


class SearchHorizonV2Test(unittest.TestCase):
  """Verifies taxonomy JSON, incremental git delta overlay, `--suggest-module`, `--check-l2`, and `--revdeps`."""

  def setUp(self) -> None:
    sh._INMEM_DELTA_CACHE.clear()
    sh._LAST_DELTA_MOD_STATE.clear()

  def test_canonical_taxonomy_schema_and_30_areas(self) -> None:
    raw = json.loads((Path(sh.__file__).resolve().parent / "canonical_l2_taxonomy.json").read_text(encoding="utf-8"))
    self.assertEqual(raw["schema_version"], 1)
    self.assertEqual(set(raw["areas"]), sh.CANONICAL_AREAS)
    for area, cfg in raw["areas"].items():
      hubs = cfg["canonical_hubs"]
      self.assertTrue(len(hubs) >= 10 and len(hubs) == len(set(hubs)), area)
      for hk in cfg.get("hub_keywords", {}):
        self.assertIn(hk, hubs, (area, hk))
    self.assertIn("Solid", raw["areas"]["Condensed"]["canonical_hubs"])

    redirs = raw["legacy_l2_redirects"]
    self.assertGreaterEqual(len(redirs), 150)
    for src, info in redirs.items():
      sa, ss = src.split("/", 1)
      ta, ts = info["target"].split("/", 1)
      self.assertIn(sa, sh.CANONICAL_AREAS)
      self.assertIn(ts, raw["areas"][ta]["canonical_hubs"])
      self.assertNotIn(ss, raw["areas"][sa]["canonical_hubs"])
      self.assertNotIn(info["target"], redirs)

    self.assertGreaterEqual(len(raw["cross_l1_routing"]), 20)
    for rule in raw["cross_l1_routing"]:
      for p in (rule["default_target"], *(ct["path"] for ct in rule["canonical_targets"])):
        ca, cs = p.split("/", 1)
        self.assertIn(cs.split("/")[0], raw["areas"][ca]["canonical_hubs"])

  def test_meta_base_sha_freshest_ref_deletions_and_readonly_lake(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      ws, donor = Path(td) / "ws", Path(td) / "donor"
      ws.mkdir()
      donor.mkdir()
      _git(ws, "init", "-q")
      (ws / ".gitignore").write_text(".lake/\n", encoding="utf-8")
      _write_lean(ws / "PaperLib/Analysis/Sobolev/Trace.lean", "namespace Sobolev\ndef traceBase : Nat := 1\nend Sobolev")
      _write_lean(ws / "PaperLib/Analysis/Sobolev/Obsolete.lean", "namespace Sobolev\ndef deletedCarrier : Nat := 2\nend Sobolev")
      _write_lean(ws / "PaperLib/LinearAlgebra/Matrix/Rank.lean", "namespace Matrix\ndef untouchedRank : Nat := 3\nend Matrix")
      _git(ws, "add", ".")
      _git(ws, "commit", "-q", "-m", "base C1")
      c1 = _git(ws, "rev-parse", "HEAD")

      donor_tsv = donor / "horizon_decl_index.tsv"
      stats = sh.build_index(ws, donor_tsv, layers=("PaperLib",), workers=1)
      self.assertEqual(stats["base_sha"], c1)
      (donor / "horizon_decl_index.commit").unlink()
      self.assertEqual(sh._read_index_meta_header(donor_tsv)["base_sha"], c1)
      self.assertTrue(any(ln.startswith(f"# meta\tbase_sha={c1}\t".encode()) for ln in donor_tsv.read_bytes().splitlines()[:3]))

      (ws / "PaperLib/Analysis/Sobolev/Obsolete.lean").unlink()
      _write_lean(ws / "PaperLib/Analysis/Sobolev/Trace.lean", "namespace Sobolev\ndef traceUpgraded : Nat := 10\nend Sobolev")
      _write_lean(
          ws / "PaperLib/Analysis/FractionalSobolev/Embedding.lean",
          "namespace FractionalSobolev\nstructure FracEmbed where\n  s : Nat\n"
          "def FractionalTraceConjecture : Prop := True\nend FractionalSobolev",
      )
      _git(ws, "add", "-A")
      _git(ws, "commit", "-q", "-m", "mainline C2")
      c2 = _git(ws, "rev-parse", "HEAD")
      _git(ws, "update-ref", "refs/remotes/origin/main", c2)

      _git(ws, "checkout", "-q", "-B", "worker", c1)
      _write_lean(ws / "PaperLib/Optimization/Fractional/Dinkelbach.lean", "namespace Optimization\ndef localDinkelbachStep : Nat := 7\nend Optimization")
      _git(ws, "add", ".")
      _git(ws, "commit", "-q", "-m", "worker local")

      lake = ws / ".lake"
      lake.mkdir()
      ws_tsv = lake / "horizon_decl_index.tsv"
      ws_tsv.symlink_to(donor_tsv)

      chk = sh.check_names(
          ws,
          [
              "FractionalSobolev.FracEmbed", "Sobolev.traceUpgraded", "Sobolev.traceBase",
              "Sobolev.deletedCarrier", "Matrix.untouchedRank", "Optimization.localDinkelbachStep",
          ],
          index_path=ws_tsv, layers={"PaperLib"},
      )
      self.assertEqual({k: len(v) for k, v in chk.items()}, {
          "FractionalSobolev.FracEmbed": 1, "Sobolev.traceUpgraded": 1, "Sobolev.traceBase": 0,
          "Sobolev.deletedCarrier": 0, "Matrix.untouchedRank": 1, "Optimization.localDinkelbachStep": 1,
      })
      short_delta = lake / f"horizon_decl_delta.{c2[:12]}.tsv"
      self.assertTrue(short_delta.is_file())

      c_hits, _, _, _ = sh._search_index_mmap(
          ws_tsv, ["FracEmbed"], repo_root=ws, layers={"PaperLib"},
          kinds=sh.CARRIER_KINDS, carriers_mode=True, conjectures_mode=False, limit=10,
      )
      self.assertEqual([h["name"] for h in c_hits], ["FractionalSobolev.FracEmbed"])
      conj_hits, _, _, _ = sh._search_index_mmap(
          ws_tsv, ["FractionalTraceConjecture"], repo_root=ws, layers={"PaperLib"},
          kinds=sh.CARRIER_KINDS, carriers_mode=False, conjectures_mode=True, limit=10,
      )
      self.assertEqual([h["name"] for h in conj_hits], ["FractionalSobolev.FractionalTraceConjecture"])
      t_map = {(t["area"], t["subarea"]): t["files"] for t in sh.load_topics(ws, index_path=ws_tsv)}
      self.assertEqual((t_map[("Analysis", "FractionalSobolev")], t_map[("Analysis", "Sobolev")], t_map[("Optimization", "Fractional")]), (1, 1, 1))

      # Read-only `.lake` (`0o555`) degrades cleanly and hits `_INMEM_DELTA_CACHE` on repeat lookup.
      for p in list(lake.iterdir()):
        if p.name != "horizon_decl_index.tsv":
          p.unlink()
      sh._INMEM_DELTA_CACHE.clear()
      _git(ws, "checkout", "-q", c1)
      lake.chmod(0o555)
      try:
        chk_ro1 = sh.check_names(ws, ["FractionalSobolev.FracEmbed", "Sobolev.deletedCarrier"], index_path=ws_tsv, layers={"PaperLib"})
        self.assertEqual((len(chk_ro1["FractionalSobolev.FracEmbed"]), chk_ro1["Sobolev.deletedCarrier"], short_delta.exists()), (1, [], False))
        parsed_ro: list[str] = []
        orig_parse = sh.parse_lean_file_text
        with mock.patch.object(sh, "parse_lean_file_text", side_effect=lambda s, ly, m: (parsed_ro.append(m), orig_parse(s, ly, m))[1]):
          chk_ro2 = sh.check_names(ws, ["FractionalSobolev.FracEmbed", "Sobolev.deletedCarrier"], index_path=ws_tsv, layers={"PaperLib"})
        self.assertEqual((parsed_ro, len(chk_ro2["FractionalSobolev.FracEmbed"]), chk_ro2["Sobolev.deletedCarrier"]), ([], 1, []))
      finally:
        lake.chmod(0o755)

  def test_check_l2_all_five_categories_and_zero_canonical_fps(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      for sub, ns, n in (
          ("Analysis/FractionalSobolev", "FS", 6),
          ("NumberTheory/Pseudoprime", "NT", 5),
          ("Statistics/GaussianProcess", "GP", 5),
      ):
        for i in range(n):
          _write_lean(repo / f"PaperLib/{sub}/Mod{i}.lean", f"namespace {ns}\ndef d{i} : Nat := {i}\nend {ns}")
      _write_lean(repo / "PaperLib/RingTheory/Idempotents/UniquelyClean.lean", "namespace RT\ndef IsUniquelyClean : Prop := True\nend RT")
      idx = repo / ".lake/horizon_decl_index.tsv"
      sh.build_index(repo, idx, layers=("PaperLib",), workers=1)

      canon_ok = [
          "PaperLib/Analysis/FractionalSobolev/NewEmbedding.lean",
          "PaperLib/NumberTheory/Pseudoprime/FrobeniusTest.lean",
          "PaperLib/LinearAlgebra/Matrix/BlockSchur.lean",
          "PaperLib/Analysis/Matrix/OperatorMonotone.lean",
          "PaperLib/Optimization/Fractional/NewtonDinkelbach.lean",
          "PaperLib/Optimization/PrimalDual/ChambollePock.lean",
          "PaperLib/InformationTheory/KullbackLeibler/Pinsker.lean",
          "PaperLib/Combinatorics/Additive/Plunnecke.lean",
          "PaperLib/Statistics/GaussianProcess/MaternKernel.lean",
          "PaperLib/Condensed/Solid/TensorProduct.lean",
      ]
      self.assertEqual(sh.check_l2_paths(repo, canon_ok, index_path=idx)["issue_count"], 0)

      bad_cases = {
          "PaperLib/NumberTheory/Pseudoprimes/Euler.lean": "PaperLib/NumberTheory/Pseudoprime/Euler.lean",
          "PaperLib/Analysis/FractionalSobolevLp/Embedding.lean": "PaperLib/Analysis/FractionalSobolev/Lp/Embedding.lean",
          "PaperLib/NumericalAnalysis/HermiteInterpolation/Basic.lean": "PaperLib/NumericalAnalysis/Interpolation/Hermite.lean",
          "PaperLib/NumericalAnalysis/GaussianProcess/Kriging.lean": "PaperLib/Statistics/GaussianProcess/Kriging.lean",
          "PaperLib/Combinatorics/Additive/PMFKLDiv.lean": "PaperLib/InformationTheory/KullbackLeibler/PMFKLDiv.lean",
          "PaperLib/CategoryTheory/Coalgebra/Limits.lean": "PaperLib/CategoryTheory/Monad/Coalgebra/Limits.lean",
          "PaperLib/Probability/FractionalCalculus/Caputo.lean": "PaperLib/Analysis/FractionalCalculus/Caputo.lean",
          "PaperLib/GroupTheory/MonoidSemidirect/Basic.lean": "PaperLib/GroupTheory/SemidirectProduct/MonoidSemidirect.lean",
          "PaperLib/Optimization/NewtonDinkelbach/Foo.lean": "PaperLib/Optimization/Fractional/NewtonDinkelbach/Foo.lean",
          "PaperLib/Optimization/NewtonDinkelbach/Basic.lean": "PaperLib/Optimization/Fractional/NewtonDinkelbach.lean",
          "PaperLib/Optimization/ChambollePock/Basic.lean": "PaperLib/Optimization/PrimalDual/ChambollePock.lean",
          "PaperLib/Analysis/ConicalNonlocal/Barrier.lean": "PaperLib/Analysis/PDE/ConicalNonlocal/Barrier.lean",
          "PaperLib/RingTheory/UniquelyClean/Basic.lean": "PaperLib/RingTheory/Idempotents/UniquelyClean/Basic.lean",
      }
      post_ign = {
          "NumberTheory/Pseudoprimes", "Analysis/FractionalSobolevLp", "NumericalAnalysis/HermiteInterpolation",
          "NumericalAnalysis/GaussianProcess", "CategoryTheory/Coalgebra", "Probability/FractionalCalculus",
          "GroupTheory/MonoidSemidirect", "Optimization/NewtonDinkelbach", "Analysis/ConicalNonlocal", "RingTheory/UniquelyClean",
      }
      for mode_ign in (None, post_ign):
        bad_rep = sh.check_l2_paths(repo, list(bad_cases), index_path=idx, ignore_post_redirects=mode_ign)
        self.assertEqual(bad_rep["issue_count"], len(bad_cases))
        for r in bad_rep["results"]:  # type: ignore[union-attr]
          self.assertEqual(r["suggested_path"], bad_cases[r["input"]], (mode_ign, r))

      target = "PaperLib/Optimization/NewtonDinkelbach/Foo.lean"
      want = "PaperLib/Optimization/Fractional/NewtonDinkelbach/Foo.lean"
      rc, _, err = _run_cli(["--repo-root", str(repo), "--check-l2", target])
      self.assertTrue(rc == 0 and "ADVISORY:" in err and want in err)
      rc_j, j_out, _ = _run_cli(["--repo-root", str(repo), "--check-l2", "--json", target])
      self.assertTrue(rc_j == 0 and json.loads(j_out)["advisory"])
      rc_s, s_out, _ = _run_cli(["--repo-root", str(repo), "--check-l2", "--strict-l2", target])
      self.assertTrue(rc_s == 1 and want in s_out)

  def test_suggest_module_concepts_paths_siblings_and_layer_ranking(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      _write_lean(
          repo / ".lake/packages/mathlib/Mathlib/InformationTheory/KullbackLeibler/Basic.lean",
          "namespace InformationTheory\ndef klDiv : Nat := 0\nend InformationTheory",
      )
      _write_lean(
          repo / ".lake/packages/TauCeti/TauCeti/Analysis/Sobolev/Fractional.lean",
          "namespace TauCeti\nstructure FractionalSobolevSpace where\n  s : Nat\nend TauCeti",
      )
      _write_lean(
          repo / "PaperLib/Analysis/FractionalSobolev/Embedding.lean",
          "namespace FractionalSobolev\ndef fracLpEmbed : Nat := 1\nend FractionalSobolev",
      )
      _write_lean(
          repo / "PaperLib/InformationTheory/KullbackLeibler/Pinsker.lean",
          "namespace InformationTheory\ndef pmfKlBound : Nat := 2\nend InformationTheory",
      )
      _write_lean(
          repo / "PaperLib/Optimization/Fractional/Dinkelbach.lean",
          "namespace Optimization\nstructure DinkelbachParam where\n  lam : Nat\nend Optimization",
      )
      idx = repo / ".lake/horizon_decl_index.tsv"
      sh.build_index(repo, idx, workers=1)

      r1 = sh.suggest_module(repo, "PaperLib/Analysis/FractionalSobolevLp/Embedding.lean", index_path=idx)
      self.assertTrue(r1["is_proposed_path"])
      self.assertEqual(r1["recommended_homes"][0]["path"], "PaperLib/Analysis/FractionalSobolev/")  # type: ignore[index]
      self.assertIn("PaperLib.Analysis.FractionalSobolev.Embedding", r1["recommended_homes"][0]["sibling_modules"])  # type: ignore[index]
      self.assertEqual(r1["canonical_carriers"][0]["layer"], "TauCeti")  # type: ignore[index]

      r2 = sh.suggest_module(repo, "Newton Dinkelbach", index_path=idx)
      self.assertEqual(r2["recommended_homes"][0]["path"], "PaperLib/Optimization/Fractional/")  # type: ignore[index]
      self.assertIn("PaperLib.Optimization.Fractional.Dinkelbach", r2["recommended_homes"][0]["sibling_modules"])  # type: ignore[index]

      t0 = time.perf_counter()
      r3 = sh.suggest_module(repo, "PMF KL divergence", index_path=idx)
      self.assertTrue(idx.is_file())
      self.assertLess((time.perf_counter() - t0) * 1000.0, 2000.0)
      areas = [h["area"] for h in r3["recommended_homes"]]  # type: ignore[index]
      self.assertTrue(areas[0] == "InformationTheory" and "Combinatorics" not in areas)
      self.assertEqual((r3["canonical_carriers"][0]["name"], r3["canonical_carriers"][0]["layer"]), ("InformationTheory.klDiv", "Mathlib"))  # type: ignore[index]

  def test_check_file_named_instances_and_lqi_diff_base_integration(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td)
      _git(repo, "init", "-q")
      (repo / ".gitignore").write_text(".lake/\n", encoding="utf-8")
      _write_paired_horizon(
          repo, "Analysis/FractionalSobolev/Base",
          "@[simp] theorem base_eq (n : Nat) : n = n := rfl\n"
          "def existingSobolevOp (n : Nat) : Nat := n\n"
          "instance instSobolevBase : Inhabited Nat := ⟨0⟩",
          ns="PaperLib.FractionalSobolev",
      )
      _git(repo, "add", ".")
      _git(repo, "commit", "-q", "-m", "base")
      base_sha = _git(repo, "rev-parse", "HEAD")

      idx = repo / ".lake/horizon_decl_index.tsv"
      sh.build_index(repo, idx, layers=("PaperLib",), workers=1)

      _write_paired_horizon(
          repo, "Optimization/NewtonDinkelbach/Step",
          "def dinkelbachStep (n : Nat) : Nat := n + 1\n@[simp] theorem dinkelbachStep_zero : dinkelbachStep 0 = 1 := rfl",
          ns="PaperLib.Optimization",
      )
      _write_paired_horizon(
          repo, "Analysis/FractionalSobolev/DupLeaf",
          "def existingSobolevOp (n : Nat) : Nat := n + 2\n"
          "instance instSobolevBase : Inhabited Nat := ⟨1⟩\n"
          "@[simp] theorem dup_zero : existingSobolevOp 0 = 2 := rfl",
          ns="PaperLib.FractionalSobolev",
      )
      _write_paired_horizon(
          repo, "Analysis/FractionalSobolev/CleanLeaf",
          "def freshSobolevCarrier (n : Nat) : Nat := n + 3\n@[simp] theorem freshSobolevCarrier_zero : freshSobolevCarrier 0 = 3 := rfl",
          ns="PaperLib.FractionalSobolev",
      )
      _git(repo, "add", ".")
      _git(repo, "commit", "-q", "-m", "candidate")

      rep_bespoke = sh.check_files_collisions(repo, ["PaperLib/Optimization/NewtonDinkelbach/Step.lean"], index_path=idx, layers={"PaperLib"})
      self.assertEqual((rep_bespoke["collisions"], rep_bespoke["l2_issues"]), (False, True))
      rep_clean = sh.check_files_collisions(repo, ["PaperLib/Analysis/FractionalSobolev/CleanLeaf.lean"], index_path=idx, layers={"PaperLib"})
      self.assertEqual((rep_clean["collisions"], rep_clean["l2_issues"]), (False, False))
      for idx_opt in (idx, None):
        rep_dup = sh.check_files_collisions(repo, ["PaperLib/Analysis/FractionalSobolev/DupLeaf.lean"], index_path=idx_opt, layers={"PaperLib"})
        self.assertEqual(rep_dup["collision_count"], 2, idx_opt)

      rc_cf, _, cf_err = _run_cli(["--repo-root", str(repo), "--check-file", "PaperLib/Optimization/NewtonDinkelbach/Step.lean"])
      self.assertTrue(rc_cf == 0 and "ADVISORY" in cf_err)
      rc_strict, _, _ = _run_cli(["--repo-root", str(repo), "--check-file", "--strict-l2", "PaperLib/Optimization/NewtonDinkelbach/Step.lean"])
      self.assertEqual(rc_strict, 1)


  def test_expose_imp_revdeps_fuzzy_sig_pipe_camel_and_module_cap(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      repo = Path(td) / "repo"
      repo.mkdir()
      _git(repo, "init", "-q")
      (repo / ".gitignore").write_text(".lake/\n", encoding="utf-8")

      exp_p = repo / "PaperLib/Algebra/Ring/StableRank.lean"
      exp_p.parent.mkdir(parents=True, exist_ok=True)
      exp_p.write_text(
          "module\n\npublic section\nnamespace Ring\n"
          "@[expose] def exposedRank : Nat := 1\n"
          "def opaqueRank : Nat := 2\n"
          "def postExposedRank : Nat := 3\n"
          "attribute [expose]\n  postExposedRank\n"
          "def has_stable_rank_one (n : Nat) : Prop := n = 1\n"
          "theorem midwordSobolevLemma (s : Finset Nat) : s.card >= 0 := Nat.zero_le _\n"
          "end Ring\nend\n\n"
          "@[expose] public section\nnamespace Ring\n"
          "def sectionExposedRank : Nat := 4\n"
          "end Ring\nend\n",
          encoding="utf-8",
      )
      (repo / "PaperLib/Algebra/Ring/Consumer.lean").write_text(
          "module\n\npublic import PaperLib.Algebra.Ring.StableRank\n\n"
          "public section\nnamespace Ring\ndef second_fundamental_form : Nat := exposedRank\nend Ring\nend\n",
          encoding="utf-8",
      )
      six_mods = [f"PaperLib.Algebra.Batch.M{mi}" for mi in range(6)]
      for mi in range(6):
        body = "\n".join(f"def item{mi}_{di} : Nat := {di}" for di in range(75))
        _write_lean(repo / f"PaperLib/Algebra/Batch/M{mi}.lean", f"namespace Batch\n{body}\nend Batch")
      _git(repo, "add", ".")
      _git(repo, "commit", "-q", "-m", "seed")

      tsv = repo / ".lake/horizon_decl_index.tsv"
      sh.build_index(repo, tsv, layers=("PaperLib",), workers=1)

      msum = sh.summarize_module_api(repo, "PaperLib.Algebra.Ring.StableRank", index_path=tsv)
      by_nm = {d["name"]: d.get("exposed") for d in msum["declarations"]}  # type: ignore[index]
      self.assertEqual(
          (by_nm["Ring.exposedRank"], by_nm["Ring.opaqueRank"], by_nm["Ring.postExposedRank"], by_nm["Ring.sectionExposedRank"]),
          (True, False, True, True),
      )

      saved = exp_p.read_text(encoding="utf-8")
      exp_p.unlink()
      sparse_sum = sh.summarize_module_api(repo, "PaperLib.Algebra.Ring.StableRank", index_path=tsv)
      self.assertTrue(any(d["name"] == "Ring.exposedRank" for d in sparse_sum["declarations"]))  # type: ignore[index]
      exp_p.write_text(saved, encoding="utf-8")

      # `#IMP` revdeps + dirty untracked importer overlay + declaration revdeps.
      (repo / "PaperLib/Algebra/Ring/DirtyCaller.lean").write_text(
          "module\n\nimport PaperLib.Algebra.Ring.StableRank\n\npublic section\ndef useIt : Nat := Ring.exposedRank\nend\n",
          encoding="utf-8",
      )
      rdeps = sh.find_revdeps(repo, ["PaperLib.Algebra.Ring.StableRank", "Ring.exposedRank"], layers={"PaperLib"}, index_path=tsv)
      self.assertEqual(
          {r["module"] for r in rdeps[0]["horizon"]},  # type: ignore[index]
          {"PaperLib.Algebra.Ring.Consumer", "PaperLib.Algebra.Ring.DirtyCaller"},
      )
      self.assertEqual(
          {r["module"] for r in rdeps[1]["horizon"]},  # type: ignore[index]
          {"PaperLib.Algebra.Ring.Consumer", "PaperLib.Algebra.Ring.DirtyCaller"},
      )

      pipe_hits, _, zero_h, _ = sh._search_index_mmap(
          tsv, ["exposedRank|SecondFundamentalForm|TotallyNonexistentIdentifierXyz"],
          repo_root=repo, layers={"PaperLib"}, kinds=sh.ALL_KINDS,
          carriers_mode=False, conjectures_mode=False, limit=20,
      )
      self.assertGreaterEqual({h["name"] for h in pipe_hits}, {"Ring.exposedRank", "Ring.second_fundamental_form"})
      self.assertIn("TotallyNonexistentIdentifierXyz", zero_h)

      camel_hits, _, _, _ = sh._search_index_mmap(
          tsv, ["HasStableRankOne"], repo_root=repo, layers={"PaperLib"},
          kinds=sh.ALL_KINDS, carriers_mode=False, conjectures_mode=False, limit=10,
      )
      self.assertIn("Ring.has_stable_rank_one", {h["name"] for h in camel_hits})
      no_sub, _, _, _ = sh._search_index_mmap(
          tsv, ["obolev"], repo_root=repo, layers={"PaperLib"},
          kinds=sh.ALL_KINDS, carriers_mode=False, conjectures_mode=False, limit=10,
      )
      self.assertEqual(no_sub, [])

      rc_fz, fz_out, _ = _run_cli(["--repo-root", str(repo), "--fuzzy", "Ring.exposedRnk", "--json"], index=tsv)
      self.assertEqual((rc_fz, json.loads(fz_out)["fuzzy"]["Ring.exposedRnk"][0]["name"]), (0, "Ring.exposedRank"))
      rc_sig, sig_out, _ = _run_cli(["--repo-root", str(repo), "midword", "--sig", "Finset Nat", "--json"], index=tsv)
      self.assertEqual((rc_sig, json.loads(sig_out)["results"][0]["name"]), (0, "Ring.midwordSobolevLemma"))

      rc_b6, b6_out, _ = _run_cli(["--repo-root", str(repo), "--json", "--module", *six_mods], index=tsv)
      self.assertTrue(rc_b6 == 0 and all(len(m["declarations"]) == 60 for m in json.loads(b6_out)["modules"]))
      rc_b1, b1_out, _ = _run_cli(["--repo-root", str(repo), "--json", "--module", six_mods[0]], index=tsv)
      self.assertEqual((rc_b1, len(json.loads(b1_out)["modules"][0]["declarations"])), (0, 75))


if __name__ == "__main__":
  unittest.main()
