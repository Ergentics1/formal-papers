/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Normed.Lp.LpEquiv
import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.QuasiLpLower
import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.QuasiLpUpper
import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.SequenceLowerBounds
import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.SequenceUpperBounds

/-!
# Gelfand Numbers Between Finite-Dimensional Sequence Spaces

This module introduces the extended-valued operator norm `PaperLib.NormedSpace.quasiOpENorm` and
Gelfand numbers `PaperLib.NormedSpace.quasiGelfandNumber` for linear maps between quasi-normed
spaces over any nontrivially normed field (covering $\ell_p^N$ for the full quasi-Banach range
$0 < p \le \infty$), establishes exact bridges to `ContinuousLinearMap.gelfandNumber` in the Banach
range $1 \le p$, proves both the Foucart–Pajor–Rauhut–Ullrich (2010, quasi-Banach/$\ell_1$ range
$0 < p \le 1$) and the Vybíral (2008) / Gluskin (1983) / Kashin (1977) (Banach range
$1 \le p \le 2$) finite-dimensional Gelfand-number theorems under standard Lean axioms, and proves
unmarked base-case and sharpness theorems under standard Lean axioms.

## Main definitions

* `PaperLib.NormedSpace.quasiOpENorm`, `PaperLib.NormedSpace.quasiSubmoduleENorm`,
  `PaperLib.NormedSpace.quasiGelfandNumber`: extended-valued unit-ball operator supremum and
  Gelfand numbers for linear maps between quasi-normed spaces.
* `PaperLib.NormedSpace.lpFiniteId`: canonical `𝕜`-linear identity map between finite-dimensional
  sequence spaces `lp (fun _ : Fin N ↦ 𝕜) p` and `lp (fun _ : Fin N ↦ 𝕜) q`.
* `PaperLib.NormedSpace.invExponent`: extended reciprocal exponent `1 / q` with `1 / ∞ = 0`.

## Main results

* `PaperLib.NormedSpace.quasiOpENorm_clm_eq`, `PaperLib.NormedSpace.quasiGelfandNumber_clm_eq`:
  exact agreement with `ContinuousLinearMap.opNorm` and `ContinuousLinearMap.gelfandNumber` over
  `RCLike 𝕜`.
* `PaperLib.NormedSpace.fpru_quasiGelfandNumber_id_lpFin`: Foucart–Pajor–Rauhut–Ullrich (2010,
  Thm. 1.1) two-sided Gelfand-number bounds for $\ell_p^N \hookrightarrow \ell_q^N$
  ($0 < p \le 1$, $p < q \le 2$), proved under standard Lean axioms.
* `PaperLib.NormedSpace.vybiral_quasiGelfandNumber_id_lpFin`: Vybíral (2008, Lem. 4.7) / Gluskin
  (1983, Thm. 1) / Kashin (1977) Gelfand-number bounds for $\ell_p^N \hookrightarrow \ell_q^N$ in
  the Banach regimes ($1 < p < q \le 2$, $1 < p \le 2 \le q \le \infty$, and $p = 1$,
  $2 \le q \le \infty$), proved under standard Lean axioms.
* `PaperLib.NormedSpace.fpru_gelfandNumber_id_lpFin_real`: real-valued corollary of
  `fpru_quasiGelfandNumber_id_lpFin` proved under standard Lean axioms.
* `PaperLib.NormedSpace.vybiral_gelfandNumber_id_lpFin_lt_two_real`: real-valued corollary of
  `vybiral_quasiGelfandNumber_id_lpFin` proved under standard Lean axioms.
* `PaperLib.NormedSpace.quasiGelfandNumber_id_lpFin_eq_zero_of_le`,
  `PaperLib.NormedSpace.quasiGelfandNumber_id_lpFin_two_two`,
  `PaperLib.NormedSpace.not_fpru_lowerBound_at_eq`: unmarked base-case and sharpness theorems under
  standard Lean axioms.

## References

* B. S. Kashin, *Diameters of some finite-dimensional sets and classes of smooth functions*
  (1977), Izv. Akad. Nauk SSSR Ser. Mat. 41, 334–351 / Math. USSR-Izv. 11 (1977), 317–333.
* E. D. Gluskin, *Norms of random matrices and widths of finite-dimensional sets* (1983),
  Mat. Sb. (N.S.) 120(162), no. 2, 180–189 / Math. USSR-Sb. 48 (1984), no. 1, 173–182,
  Theorem 1, doi:10.1070/SM1984v048n01ABEH002667.
* J. Vybíral, *Widths of embeddings in function spaces* (2008), J. Complexity 24(4), 545–570,
  Lemma 4.7, doi:10.1016/j.jco.2008.01.002.
* S. Foucart, A. Pajor, H. Rauhut, and T. Ullrich, *The Gelfand widths of $\ell_p$-balls for
  $0 < p \le 1$* (2010), J. Complexity 26(6), 629–640, Theorem 1.1,
  doi:10.1016/j.jco.2010.04.004.
-/

public section

noncomputable section

open scoped ENNReal NNReal

universe u

namespace PaperLib.NormedSpace

section QuasiGelfand

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Norm E]
  [AddCommGroup F] [Module 𝕜 F] [Norm F]

/-- Extended-valued unit-ball supremum `⨆ x : {x : E // ‖x‖ ≤ 1}, ENNReal.ofReal ‖T x‖` of a
`𝕜`-linear map `T : E →ₗ[𝕜] F` between quasi-normed spaces. -/
def quasiOpENorm (T : E →ₗ[𝕜] F) : ℝ≥0∞ :=
  ⨆ x : {x : E // ‖x‖ ≤ 1}, ENNReal.ofReal ‖T x‖

/-- Definitional unfolding of `PaperLib.NormedSpace.quasiOpENorm`. -/
theorem quasiOpENorm_def (T : E →ₗ[𝕜] F) :
    quasiOpENorm T = ⨆ x : {x : E // ‖x‖ ≤ 1}, ENNReal.ofReal ‖T x‖ := (rfl)

/-- Extended-valued unit-ball supremum of `T : E →ₗ[𝕜] F` restricted to a submodule `M ≤ E`,
avoiding any `Norm ↥M` instance requirement on quasi-normed spaces. -/
def quasiSubmoduleENorm (T : E →ₗ[𝕜] F) (M : Submodule 𝕜 E) : ℝ≥0∞ :=
  ⨆ x : {x : E // x ∈ M ∧ ‖x‖ ≤ 1}, ENNReal.ofReal ‖T x‖

/-- Definitional unfolding of `PaperLib.NormedSpace.quasiSubmoduleENorm`. -/
theorem quasiSubmoduleENorm_def (T : E →ₗ[𝕜] F) (M : Submodule 𝕜 E) :
    quasiSubmoduleENorm T M = ⨆ x : {x : E // x ∈ M ∧ ‖x‖ ≤ 1}, ENNReal.ofReal ‖T x‖ := (rfl)

/-- Extended-valued `m`-th Gelfand number of a `𝕜`-linear map `T : E →ₗ[𝕜] F` between
quasi-normed spaces: `⨅ (M : Submodule 𝕜 E) (codim ≤ m), quasiSubmoduleENorm T M`. -/
def quasiGelfandNumber (T : E →ₗ[𝕜] F) (m : ℕ) : ℝ≥0∞ :=
  ⨅ M : {M : Submodule 𝕜 E // Module.rank 𝕜 (E ⧸ M) ≤ m}, quasiSubmoduleENorm T M.1

/-- Definitional unfolding of `PaperLib.NormedSpace.quasiGelfandNumber`. -/
theorem quasiGelfandNumber_def (T : E →ₗ[𝕜] F) (m : ℕ) :
    quasiGelfandNumber T m =
      ⨅ M : {M : Submodule 𝕜 E // Module.rank 𝕜 (E ⧸ M) ≤ m},
        quasiSubmoduleENorm T M.1 := (rfl)

/-- Every submodule `M` of codimension at most `m` bounds `quasiGelfandNumber T m` from above. -/
theorem quasiGelfandNumber_le (T : E →ₗ[𝕜] F) {m : ℕ} {M : Submodule 𝕜 E}
    (hM : Module.rank 𝕜 (E ⧸ M) ≤ m) :
    quasiGelfandNumber T m ≤ quasiSubmoduleENorm T M :=
  iInf_le (fun M : {M : Submodule 𝕜 E // Module.rank 𝕜 (E ⧸ M) ≤ m} ↦
    quasiSubmoduleENorm T M.1) ⟨M, hM⟩

/-- Lower-bound characterization of `quasiGelfandNumber T m`. -/
theorem le_quasiGelfandNumber_iff {T : E →ₗ[𝕜] F} {m : ℕ} {c : ℝ≥0∞} :
    c ≤ quasiGelfandNumber T m ↔
      ∀ M : Submodule 𝕜 E, Module.rank 𝕜 (E ⧸ M) ≤ m → c ≤ quasiSubmoduleENorm T M :=
  le_iInf_iff.trans Subtype.forall

/-- Antitonicity of `quasiGelfandNumber T` in the index `m`. -/
theorem antitone_quasiGelfandNumber (T : E →ₗ[𝕜] F) : Antitone (quasiGelfandNumber T) :=
  fun _ _ hmn ↦ le_quasiGelfandNumber_iff.mpr fun _ hM ↦
    quasiGelfandNumber_le T (hM.trans (by exact_mod_cast hmn))

/-- If every `x` with `‖x‖ ≤ 1` has `‖T x‖ ≤ r`, then `quasiOpENorm T ≤ ENNReal.ofReal r`. -/
theorem quasiOpENorm_le_of_forall {T : E →ₗ[𝕜] F} {r : ℝ}
    (h : ∀ x : E, ‖x‖ ≤ 1 → ‖T x‖ ≤ r) :
    quasiOpENorm T ≤ ENNReal.ofReal r :=
  iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (h x.1 x.2)

/-- If every `x ∈ M` with `‖x‖ ≤ 1` has `‖T x‖ ≤ r`, then
`quasiSubmoduleENorm T M ≤ ENNReal.ofReal r`. -/
theorem quasiSubmoduleENorm_le_of_forall {T : E →ₗ[𝕜] F} {M : Submodule 𝕜 E} {r : ℝ}
    (h : ∀ x : E, x ∈ M → ‖x‖ ≤ 1 → ‖T x‖ ≤ r) :
    quasiSubmoduleENorm T M ≤ ENNReal.ofReal r :=
  iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (h x.1 x.2.1 x.2.2)

/-- Zero operator norm for `0 : E →ₗ[𝕜] F` whenever `‖(0 : F)‖ = 0`. -/
theorem quasiOpENorm_zero (h0 : ‖(0 : F)‖ = 0) : quasiOpENorm (0 : E →ₗ[𝕜] F) = 0 :=
  le_antisymm ((quasiOpENorm_le_of_forall (r := 0) fun _ _ ↦ by simp [h0]).trans_eq
    ENNReal.ofReal_zero) bot_le

/-- Zero Gelfand numbers for `0 : E →ₗ[𝕜] F` whenever `‖(0 : F)‖ = 0`. -/
theorem quasiGelfandNumber_zero_map (h0 : ‖(0 : F)‖ = 0) (m : ℕ) :
    quasiGelfandNumber (0 : E →ₗ[𝕜] F) m = 0 :=
  le_antisymm ((quasiGelfandNumber_le (0 : E →ₗ[𝕜] F) (M := ⊤) (by simp)).trans
    ((quasiSubmoduleENorm_le_of_forall (r := 0) fun _ _ _ ↦ by simp [h0]).trans_eq
      ENNReal.ofReal_zero)) bot_le

/-- If `Module.rank 𝕜 E ≤ m`, then `quasiGelfandNumber T m = 0` whenever `‖(0 : F)‖ = 0`. -/
theorem quasiGelfandNumber_eq_zero_of_rank_le (T : E →ₗ[𝕜] F) (h0 : ‖(0 : F)‖ = 0) {m : ℕ}
    (hE : Module.rank 𝕜 E ≤ m) : quasiGelfandNumber T m = 0 := by
  have hbot : Module.rank 𝕜 (E ⧸ (⊥ : Submodule 𝕜 E)) ≤ m := by
    simpa [(Submodule.quotEquivOfEqBot ⊥ rfl).rank_eq] using hE
  refine le_antisymm ((quasiGelfandNumber_le T hbot).trans ?_) bot_le
  refine (quasiSubmoduleENorm_le_of_forall (r := 0) fun x hx _ ↦ ?_).trans_eq ENNReal.ofReal_zero
  have hx0 : x = 0 := hx
  simp [hx0, h0]

end QuasiGelfand

section RCLikeBridge

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Over `RCLike 𝕜`, `quasiOpENorm` of a continuous linear map coincides with
`ENNReal.ofReal ‖T‖`. -/
theorem quasiOpENorm_clm_eq (T : E →L[𝕜] F) :
    quasiOpENorm (T : E →ₗ[𝕜] F) = ENNReal.ofReal ‖T‖ := by
  refine le_antisymm (quasiOpENorm_le_of_forall fun x hx ↦
    (T.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg T) hx)) ?_
  rw [quasiOpENorm_def, ← ENNReal.ofNNReal_toNNReal]
  have hle : (‖T‖₊ : ℝ≥0∞) ≤ ⨆ x : {x : E // ‖x‖ ≤ 1}, ENNReal.ofReal ‖T x‖ := by
    refine le_of_forall_lt fun c hc ↦ ?_
    have hc_fin : c < ⊤ := hc.trans_le le_top
    obtain ⟨cR, hcR⟩ : ∃ cR : ℝ, c = ENNReal.ofReal cR ∧ 0 ≤ cR :=
      ⟨c.toReal, (ENNReal.ofReal_toReal hc_fin.ne).symm, ENNReal.toReal_nonneg⟩
    rcases hcR with ⟨rfl, hr0⟩
    have hrlt : cR < ‖T‖ := by
      by_contra hge
      have hle_e : (‖T‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal cR := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (not_lt.mp hge)
      exact hc.not_ge hle_e
    obtain ⟨x, hxlt⟩ : ∃ x : E, cR * ‖x‖ < ‖T x‖ := by
      by_contra hall
      push Not at hall
      exact hrlt.not_ge (T.opNorm_le_bound hr0 fun x ↦ by simpa [mul_comm] using hall x)
    have hx_ne : ‖x‖ ≠ 0 := by
      intro hx0
      have hTx : ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      rw [hx0, mul_zero] at hxlt hTx
      linarith [norm_nonneg (T x)]
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx_ne)
    let u : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
    have hlt_u : ENNReal.ofReal cR < ENNReal.ofReal ‖T u‖ := by
      have hTu : cR < ‖T u‖ := by
        simp only [u, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hx_pos),
          inv_mul_eq_div]
        exact (lt_div_iff₀ hx_pos).mpr hxlt
      exact (ENNReal.ofReal_lt_ofReal_iff (hr0.trans_lt hTu)).mpr hTu
    exact hlt_u.trans_le (le_iSup (fun y : {y : E // ‖y‖ ≤ 1} ↦ ENNReal.ofReal ‖T y‖)
      ⟨u, hu_norm.le⟩)
  simpa [ENNReal.ofReal_coe_nnreal] using hle

/-- Over `RCLike 𝕜`, `quasiSubmoduleENorm` coincides with `ENNReal.ofReal ‖T ∘L M.subtypeL‖`. -/
theorem quasiSubmoduleENorm_clm_eq (T : E →L[𝕜] F) (M : Submodule 𝕜 E) :
    quasiSubmoduleENorm (T : E →ₗ[𝕜] F) M = ENNReal.ofReal ‖T ∘L M.subtypeL‖ := by
  have heq : quasiSubmoduleENorm (T : E →ₗ[𝕜] F) M =
      quasiOpENorm ((T ∘L M.subtypeL : M →L[𝕜] F) : M →ₗ[𝕜] F) := by
    rw [quasiSubmoduleENorm_def, quasiOpENorm_def]
    refine le_antisymm ?_ ?_
    · exact iSup_le fun x ↦
        le_iSup (fun y : {y : M // ‖y‖ ≤ 1} ↦ ENNReal.ofReal ‖(T ∘L M.subtypeL) y‖)
          ⟨⟨x.1, x.2.1⟩, x.2.2⟩
    · exact iSup_le fun y ↦
        le_iSup (fun x : {x : E // x ∈ M ∧ ‖x‖ ≤ 1} ↦ ENNReal.ofReal ‖T x.1‖)
          ⟨y.1.1, y.1.2, y.2⟩
  rw [heq, quasiOpENorm_clm_eq]

/-- Over `RCLike 𝕜`, `quasiGelfandNumber` of a continuous linear map coincides with
`ENNReal.ofReal (T.gelfandNumber m)`. -/
theorem quasiGelfandNumber_clm_eq (T : E →L[𝕜] F) (m : ℕ) :
    quasiGelfandNumber (T : E →ₗ[𝕜] F) m = ENNReal.ofReal (T.gelfandNumber m) := by
  have hterm (M : Submodule 𝕜 E) :
      quasiSubmoduleENorm (T : E →ₗ[𝕜] F) M = (‖T ∘L M.subtypeL‖₊ : ℝ≥0∞) := by
    rw [quasiSubmoduleENorm_clm_eq, ← coe_nnNorm]
    exact ENNReal.ofReal_coe_nnreal
  rw [ENNReal.ofReal_coe_nnreal]
  refine le_antisymm ?_ ?_
  · rw [quasiGelfandNumber_def, ContinuousLinearMap.gelfandNumber_def]
    have : Nonempty {M : Submodule 𝕜 E // IsClosed (M : Set E) ∧ Module.rank 𝕜 (E ⧸ M) ≤ m} :=
      ⟨⟨⊤, Submodule.top_coe (R := 𝕜) (M := E) ▸ isClosed_univ, by simp⟩⟩
    rw [ENNReal.coe_iInf]
    refine le_iInf fun M ↦ iInf_le_of_le ⟨M.1, M.2.2⟩ ?_
    exact (hterm M.1).le
  · rw [quasiGelfandNumber_def]
    refine le_iInf fun M ↦ ?_
    rw [hterm M.1]
    exact ENNReal.coe_le_coe.mpr (T.gelfandNumber_le M.2)

end RCLikeBridge

section FiniteLp

/-- Canonical `𝕜`-linear identity map between finite-dimensional sequence spaces
`lp (fun _ : Fin N ↦ 𝕜) p` and `lp (fun _ : Fin N ↦ 𝕜) q`. -/
def lpFiniteId (𝕜 : Type*) [NontriviallyNormedField 𝕜] (N : ℕ) (p q : ℝ≥0∞) :
    lp (fun _ : Fin N ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : Fin N ↦ 𝕜) q where
  toFun x := ⟨x.1, Memℓp.all x.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem lpFiniteId_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] (N : ℕ)
    (p q : ℝ≥0∞) (x : lp (fun _ : Fin N ↦ 𝕜) p) (i : Fin N) :
    lpFiniteId 𝕜 N p q x i = x i := (rfl)

/-- Helper converting an extended exponent `q : ℝ≥0∞` to `1 / q` with `1 / ∞ = 0`. -/
def invExponent (q : ℝ≥0∞) : ℝ :=
  if q = ⊤ then 0 else 1 / q.toReal

theorem invExponent_def (q : ℝ≥0∞) :
    invExponent q = if q = ⊤ then 0 else 1 / q.toReal := (rfl)

@[simp] theorem invExponent_top : invExponent ⊤ = 0 := by
  simp [invExponent_def]

theorem invExponent_of_ne_top {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    invExponent q = 1 / q.toReal := by
  simp [invExponent_def, hq]

/-! ### 1. Foucart–Pajor–Rauhut–Ullrich (2010) and Vybíral (2008) Theorems -/

/-- Upper bound on `quasiGelfandNumber (lpFiniteId 𝕜 N p q) m` from a submodule norm bound. -/
private lemma quasiGelfandNumber_lpFiniteId_le {𝕜 : Type u} [RCLike 𝕜] {N m : ℕ} {p q : ℝ≥0∞}
    {R : ℝ} (hR : 0 ≤ R)
    (M : Submodule 𝕜 (lp (fun _ : Fin N ↦ 𝕜) p))
    (hM : Module.rank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) p ⧸ M) ≤ m)
    (hbound : ∀ x ∈ M, ‖(⟨x.1, Memℓp.all x.1⟩ : lp (fun _ : Fin N ↦ 𝕜) q)‖ ≤ R * ‖x‖) :
    quasiGelfandNumber (lpFiniteId 𝕜 N p q) m ≤ ENNReal.ofReal R := by
  refine (quasiGelfandNumber_le (lpFiniteId 𝕜 N p q) hM).trans ?_
  refine quasiSubmoduleENorm_le_of_forall fun x hx hx1 ↦ ?_
  exact (hbound x hx).trans (mul_le_of_le_one_right hR hx1)

/-- Positive real scaling of the finite `ℓ_r` quasi-norm for any `0 < r`. -/
private lemma lpFin_norm_smul_real_pos {𝕜 : Type u} [RCLike 𝕜] {N : ℕ} {r : ℝ} (hr0 : 0 < r)
    {a : ℝ} (ha : 0 ≤ a) (x : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal r)) :
    ‖((a : ℝ) : 𝕜) • x‖ = a * ‖x‖ := by
  have hr_toReal : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr0.le
  rw [lp.norm_eq_tsum_rpow (by rw [hr_toReal]; exact hr0),
    lp.norm_eq_tsum_rpow (by rw [hr_toReal]; exact hr0), tsum_fintype, tsum_fintype, hr_toReal]
  have hsum : ∑ i : Fin N, ‖(((a : ℝ) : 𝕜) • x) i‖ ^ r = a ^ r * ∑ i : Fin N, ‖x i‖ ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg ha]
    exact Real.mul_rpow ha (norm_nonneg _)
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg ha _)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul ha, mul_one_div_cancel hr0.ne', Real.rpow_one]

/-- Lower bound on `quasiGelfandNumber (lpFiniteId 𝕜 N (ofReal p) (ofReal q)) m` for arbitrary
positive exponents `0 < p`, `0 < q` (including the quasi-Banach range `0 < p < 1`). -/
private lemma le_quasiGelfandNumber_lpFiniteId_pos {𝕜 : Type u} [RCLike 𝕜] {N m : ℕ}
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) {B : ℝ}
    (hlow : ∀ M : Submodule 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)),
      Module.rank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ⧸ M) ≤ m →
      ∀ (ε : ℝ), 0 ≤ ε →
        (∀ x ∈ M, ‖(⟨x.1, Memℓp.all x.1⟩ : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal q))‖ ≤
          ε * ‖x‖) → B ≤ ε) :
    ENNReal.ofReal B ≤
      quasiGelfandNumber (lpFiniteId 𝕜 N (ENNReal.ofReal p) (ENNReal.ofReal q)) m := by
  rw [le_quasiGelfandNumber_iff]
  intro M hM
  by_cases htop : quasiSubmoduleENorm (lpFiniteId 𝕜 N (ENNReal.ofReal p) (ENNReal.ofReal q)) M = ⊤
  · rw [htop]; exact le_top
  · set ε : ℝ :=
      (quasiSubmoduleENorm (lpFiniteId 𝕜 N (ENNReal.ofReal p) (ENNReal.ofReal q)) M).toReal
    have hε0 : 0 ≤ ε := ENNReal.toReal_nonneg
    have hε_eq : ENNReal.ofReal ε =
        quasiSubmoduleENorm (lpFiniteId 𝕜 N (ENNReal.ofReal p) (ENNReal.ofReal q)) M :=
      ENNReal.ofReal_toReal htop
    have hbound : ∀ x ∈ M,
        ‖(⟨x.1, Memℓp.all x.1⟩ : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal q))‖ ≤ ε * ‖x‖ := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        change ‖(0 : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal q))‖ ≤
          ε * ‖(0 : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p))‖
        simp [lp.norm_zero]
      · have hxn_pos : 0 < ‖x‖ := by
          have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
          rw [lp.norm_eq_tsum_rpow (by rw [hp_toReal]; exact hp0), tsum_fintype, hp_toReal]
          obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, x i₀ ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hx0 (lp.ext (funext hall))
          have hsum_pos : 0 < ∑ i : Fin N, ‖x i‖ ^ p :=
            lt_of_lt_of_le (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi₀) p)
              (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                (Finset.mem_univ i₀))
          exact Real.rpow_pos_of_pos hsum_pos _
        let u : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
        have huM : u ∈ M := M.smul_mem _ hx
        have hu1 : ‖u‖ ≤ 1 := by
          rw [lpFin_norm_smul_real_pos hp0 (inv_nonneg.mpr hxn_pos.le),
            inv_mul_cancel₀ hxn_pos.ne']
        have hle_e : ENNReal.ofReal
            ‖lpFiniteId 𝕜 N (ENNReal.ofReal p) (ENNReal.ofReal q) u‖ ≤ ENNReal.ofReal ε := by
          rw [hε_eq]
          exact le_iSup
            (fun y : {y : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) // y ∈ M ∧ ‖y‖ ≤ 1} ↦
              ENNReal.ofReal ‖lpFiniteId 𝕜 N (ENNReal.ofReal p) (ENNReal.ofReal q) y.1‖)
            ⟨u, huM, hu1⟩
        have hTu_le : ‖lpFiniteId 𝕜 N (ENNReal.ofReal p) (ENNReal.ofReal q) u‖ ≤ ε :=
          (ENNReal.ofReal_le_ofReal_iff hε0).mp hle_e
        have hTu_eq : ‖lpFiniteId 𝕜 N (ENNReal.ofReal p) (ENNReal.ofReal q) u‖ =
            ‖x‖⁻¹ * ‖lpFiniteId 𝕜 N (ENNReal.ofReal p) (ENNReal.ofReal q) x‖ := by
          rw [map_smul, lpFin_norm_smul_real_pos hq0 (inv_nonneg.mpr hxn_pos.le)]
        rw [hTu_eq, inv_mul_le_iff₀ hxn_pos, mul_comm] at hTu_le
        exact hTu_le
    rw [← hε_eq]
    exact ENNReal.ofReal_le_ofReal (hlow M hM ε hε0 hbound)

/-- **Foucart–Pajor–Rauhut–Ullrich finite-dimensional Gelfand-width theorem** (S. Foucart, A. Pajor,
H. Rauhut, and T. Ullrich, *The Gelfand widths of $\ell_p$-balls for $0 < p \le 1$*,
*J. Complexity* **26** (2010), no. 6, 629–640, Theorem 1.1, doi:10.1016/j.jco.2010.04.004):
for every `0 < p ≤ 1` and `p < q ≤ 2`, there exist constants `c₁, c₂ > 0` depending only on `p`
and `q` such that for every `𝕜` (`ℝ` or `ℂ`, `[RCLike 𝕜]`) and all `1 ≤ m < N`,
`c_m(id : ℓ_p^N(𝕜) → ℓ_q^N(𝕜)) ≍ (min 1 (log(e N / m) / m)) ^ (1 / p - 1 / q)`. -/
theorem fpru_quasiGelfandNumber_id_lpFin {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hpq : p < q) (hq2 : q ≤ 2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (𝕜 : Type u) [RCLike 𝕜] (N m : ℕ), 1 ≤ m → m < N →
        let c := quasiGelfandNumber (lpFiniteId 𝕜 N (ENNReal.ofReal p) (ENNReal.ofReal q)) m
        let rhs := (min 1 (Real.log (Real.exp 1 * N / m) / m)) ^ (1 / p - 1 / q)
        ENNReal.ofReal (c₁ * rhs) ≤ c ∧ c ≤ ENNReal.ofReal (c₂ * rhs) := by
  have hq0 : 0 < q := hp0.trans hpq
  obtain ⟨c₁, hc₁, hlow⟩ := lpFin_fpru_lower_bound hp0 hp1 hpq hq2
  obtain ⟨c₂, hc₂, hup⟩ := lpFin_fpru_upper_bound hp0 hp1 hpq hq2
  refine ⟨c₁, c₂, hc₁, hc₂, fun 𝕜 _ N m hm hmn ↦ ⟨?_, ?_⟩⟩
  · exact le_quasiGelfandNumber_lpFiniteId_pos hp0 hq0 fun M hM _ hε0 hε ↦
      hlow 𝕜 N m hm hmn M hM hε0 hε
  · obtain ⟨M, hM, hbound⟩ := hup 𝕜 N m hm hmn
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hN_gt : (m : ℝ) < N := by exact_mod_cast hmn
    have hratio : 1 < (N : ℝ) / m := (one_lt_div hm_pos).mpr hN_gt
    have hexp : Real.exp 1 < Real.exp 1 * N / m := by
      rw [mul_div_assoc]; exact lt_mul_of_one_lt_right (Real.exp_pos 1) hratio
    have hlog : 1 < Real.log (Real.exp 1 * N / m) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp
    have hrhs_nn : 0 ≤ (min 1 (Real.log (Real.exp 1 * N / m) / m)) ^ (1 / p - 1 / q) :=
      Real.rpow_nonneg (le_min zero_le_one (div_nonneg (zero_le_one.trans hlog.le) hm_pos.le)) _
    exact quasiGelfandNumber_lpFiniteId_le (mul_nonneg hc₂.le hrhs_nn) M hM hbound

/-- Lower bound on `quasiGelfandNumber (lpFiniteId 𝕜 N p q) m` from a submodule lower bound
in the Banach range `1 ≤ p`, `1 ≤ q`. -/
private lemma le_quasiGelfandNumber_lpFiniteId {𝕜 : Type u} [RCLike 𝕜] {N m : ℕ} {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) {B : ℝ}
    (hlow : ∀ M : Submodule 𝕜 (lp (fun _ : Fin N ↦ 𝕜) p),
      Module.rank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) p ⧸ M) ≤ m →
      ∀ (ε : ℝ), 0 ≤ ε →
        (∀ x ∈ M, ‖(⟨x.1, Memℓp.all x.1⟩ : lp (fun _ : Fin N ↦ 𝕜) q)‖ ≤ ε * ‖x‖) → B ≤ ε) :
    ENNReal.ofReal B ≤ quasiGelfandNumber (lpFiniteId 𝕜 N p q) m := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have : Fact (1 ≤ q) := ⟨hq1⟩
  rw [le_quasiGelfandNumber_iff]
  intro M hM
  by_cases htop : quasiSubmoduleENorm (lpFiniteId 𝕜 N p q) M = ⊤
  · rw [htop]; exact le_top
  · set ε : ℝ := (quasiSubmoduleENorm (lpFiniteId 𝕜 N p q) M).toReal
    have hε0 : 0 ≤ ε := ENNReal.toReal_nonneg
    have hε_eq : ENNReal.ofReal ε = quasiSubmoduleENorm (lpFiniteId 𝕜 N p q) M :=
      ENNReal.ofReal_toReal htop
    have hbound : ∀ x ∈ M,
        ‖(⟨x.1, Memℓp.all x.1⟩ : lp (fun _ : Fin N ↦ 𝕜) q)‖ ≤ ε * ‖x‖ := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        change ‖(0 : lp (fun _ : Fin N ↦ 𝕜) q)‖ ≤ ε * ‖(0 : lp (fun _ : Fin N ↦ 𝕜) p)‖
        simp
      · have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let u : lp (fun _ : Fin N ↦ 𝕜) p := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
        have huM : u ∈ M := M.smul_mem _ hx
        have hu1 : ‖u‖ ≤ 1 := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hxn_pos),
            inv_mul_cancel₀ hxn_pos.ne']
        have hle_e : ENNReal.ofReal ‖lpFiniteId 𝕜 N p q u‖ ≤ ENNReal.ofReal ε := by
          rw [hε_eq]
          exact le_iSup
            (fun y : {y : lp (fun _ : Fin N ↦ 𝕜) p // y ∈ M ∧ ‖y‖ ≤ 1} ↦
              ENNReal.ofReal ‖lpFiniteId 𝕜 N p q y.1‖) ⟨u, huM, hu1⟩
        have hTu_le : ‖lpFiniteId 𝕜 N p q u‖ ≤ ε :=
          (ENNReal.ofReal_le_ofReal_iff hε0).mp hle_e
        have hTu_eq : ‖lpFiniteId 𝕜 N p q u‖ = ‖x‖⁻¹ * ‖lpFiniteId 𝕜 N p q x‖ := by
          rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hxn_pos)]
        rw [hTu_eq, inv_mul_le_iff₀ hxn_pos, mul_comm] at hTu_le
        exact hTu_le
    rw [← hε_eq]
    exact ENNReal.ofReal_le_ofReal (hlow M hM ε hε0 hbound)

/-- **Vybíral–Gluskin–Kashin finite-dimensional Gelfand-width theorem** in the Banach range
`1 ≤ p ≤ 2` (J. Vybíral, *Widths of embeddings in function spaces*, *J. Complexity* **24** (2008),
no. 4, 545–570, Lemma 4.7, doi:10.1016/j.jco.2008.01.002; E. D. Gluskin, *Norms of random matrices
and widths of finite-dimensional sets*, *Mat. Sb.* **120(162)** (1983), no. 2, 180–189 /
*Math. USSR-Sb.* **48** (1984), no. 1, 173–182, Theorem 1, doi:10.1070/SM1984v048n01ABEH002667;
B. S. Kashin, *Izv. Akad. Nauk SSSR Ser. Mat.* **41** (1977), 334–351 / *Math. USSR-Izv.* **11**
(1977), 317–333):
1. For `1 < p < q ≤ 2` and `1 ≤ m < N`,
   `c_m(id : ℓ_p^N → ℓ_q^N) ≍ min 1 (N^(1 - 1/p) m^(-1/2)) ^ ((1/p - 1/q) / (1/p - 1/2))`.
2. For `1 < p ≤ 2 ≤ q ≤ ∞` and `1 ≤ m < N`,
   `c_m(id : ℓ_p^N → ℓ_q^N) ≍ max (N^(1/q - 1/p)) (min 1 (N^(1 - 1/p) m^(-1/2)) * √(1 - m/N))`.
3. For `p = 1`, `2 ≤ q ≤ ∞`, and `1 ≤ m < N`,
   `c_m(id : ℓ_1^N → ℓ_q^N) ≳ max (N^(1/q - 1)) (m^(-1/2) * √(1 - m/N))`. -/
theorem vybiral_quasiGelfandNumber_id_lpFin :
    (∀ {p q : ℝ}, 1 < p → p < q → q ≤ 2 →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ (𝕜 : Type u) [RCLike 𝕜] (N m : ℕ), 1 ≤ m → m < N →
          let c := quasiGelfandNumber (lpFiniteId 𝕜 N (ENNReal.ofReal p) (ENNReal.ofReal q)) m
          let rhs := (min 1 ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ)))) ^
            ((1 / p - 1 / q) / (1 / p - 1 / 2))
          ENNReal.ofReal (c₁ * rhs) ≤ c ∧ c ≤ ENNReal.ofReal (c₂ * rhs)) ∧
    (∀ {p : ℝ} {q : ℝ≥0∞}, 1 < p → p ≤ 2 → 2 ≤ q →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ (𝕜 : Type u) [RCLike 𝕜] (N m : ℕ), 1 ≤ m → m < N →
          let c := quasiGelfandNumber (lpFiniteId 𝕜 N (ENNReal.ofReal p) q) m
          let rhs := max ((N : ℝ) ^ (invExponent q - 1 / p))
            (min 1 ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
              Real.sqrt (1 - (m : ℝ) / N))
          ENNReal.ofReal (c₁ * rhs) ≤ c ∧ c ≤ ENNReal.ofReal (c₂ * rhs)) ∧
    (∀ {q : ℝ≥0∞}, 2 ≤ q →
      ∃ c₁ : ℝ, 0 < c₁ ∧
        ∀ (𝕜 : Type u) [RCLike 𝕜] (N m : ℕ), 1 ≤ m → m < N →
          let c := quasiGelfandNumber (lpFiniteId 𝕜 N 1 q) m
          let rhs := max ((N : ℝ) ^ (invExponent q - 1))
            ((m : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - (m : ℝ) / N))
          ENNReal.ofReal (c₁ * rhs) ≤ c) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Regime 1: `1 < p < q ≤ 2`
    intro p q hp1 hpq hq2
    have hpenn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
    have hqenn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hp1.trans hpq).le
    obtain ⟨c₁, hc₁, hlow⟩ := lpFin_sparse_sign_lower_bound hp1 hpq hq2
    obtain ⟨c₂, hc₂, hup⟩ := lpFin_upper_lt_two hp1 hpq hq2
    refine ⟨c₁, c₂, hc₁, hc₂, fun 𝕜 _ N m hm hmn ↦ ⟨?_, ?_⟩⟩
    · exact le_quasiGelfandNumber_lpFiniteId hpenn hqenn fun M hM _ hε0 hε ↦
        hlow 𝕜 N m hm hmn M hM hε0 hε
    · obtain ⟨M, hM, hbound⟩ := hup 𝕜 N m hm hmn
      have hrhs_nn : 0 ≤ (min (1 : ℝ) ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ)))) ^
          ((1 / p - 1 / q) / (1 / p - 1 / 2)) :=
        Real.rpow_nonneg (le_min zero_le_one (by positivity)) _
      exact quasiGelfandNumber_lpFiniteId_le (mul_nonneg hc₂.le hrhs_nn) M hM hbound
  · -- Regime 2: `1 < p ≤ 2 ≤ q ≤ ∞`
    intro p q hp1 hp2 hq2
    have hp0 : 0 < p := zero_lt_one.trans hp1
    have hpenn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
    have hqenn : (1 : ℝ≥0∞) ≤ q := le_trans (by norm_num) hq2
    have hpq_enn : ENNReal.ofReal p ≤ q :=
      (ENNReal.ofReal_le_ofReal hp2).trans (by simpa using hq2)
    obtain ⟨c₂, hc₂, hup⟩ := lpFin_upper_ge_two hp1 hp2 hq2
    refine ⟨1 / 2, c₂, by norm_num, hc₂, fun 𝕜 _ N m hm hmn ↦ ⟨?_, ?_⟩⟩
    · refine le_quasiGelfandNumber_lpFiniteId hpenn hqenn fun M hM ε hε0 hε ↦ ?_
      have h1 := lpFin_holder_lower_bound hmn hpenn ENNReal.ofReal_ne_top hpq_enn M hM hε
      rw [ENNReal.toReal_ofReal hp0.le] at h1
      have h2 := lpFin_trace_frobenius_lower_bound hm hmn hp1.le hp2 hq2 M hM hε0 hε
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine max_le ?_ ?_
      · change (1 / 2 : ℝ) * (N : ℝ) ^ ((if q = ⊤ then 0 else 1 / q.toReal) - 1 / p) ≤ _
        linarith
      · linarith
    · obtain ⟨M, hM, hbound⟩ := hup 𝕜 N m hm hmn
      have hrhs_nn : 0 ≤ max ((N : ℝ) ^ (invExponent q - 1 / p))
          (min 1 ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
            Real.sqrt (1 - (m : ℝ) / N)) :=
        le_trans (Real.rpow_nonneg (Nat.cast_nonneg N) _) (le_max_left _ _)
      exact quasiGelfandNumber_lpFiniteId_le (mul_nonneg hc₂.le hrhs_nn) M hM hbound
  · -- Regime 3: `p = 1`, `2 ≤ q ≤ ∞`
    intro q hq2
    have hqenn : (1 : ℝ≥0∞) ≤ q := le_trans (by norm_num) hq2
    refine ⟨1 / 2, by norm_num, fun 𝕜 _ N m hm hmn ↦ ?_⟩
    refine le_quasiGelfandNumber_lpFiniteId le_rfl hqenn fun M hM ε hε0 hε ↦ ?_
    have h1 := lpFin_holder_lower_bound hmn le_rfl ENNReal.one_ne_top hqenn M hM hε
    simp only [ENNReal.toReal_one, div_one] at h1
    have h2 : (1 / 2 : ℝ) * min 1 ((N : ℝ) ^ (1 - 1 / (1 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
        Real.sqrt (1 - (m : ℝ) / N) ≤ ε := by
      have h := @lpFin_trace_frobenius_lower_bound 𝕜 _ N m hm hmn 1 q le_rfl (by norm_num) hq2
      rw [ENNReal.ofReal_one] at h
      exact h M hM hε0 hε
    have hmin_eq : min (1 : ℝ) ((N : ℝ) ^ (1 - 1 / (1 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) =
        (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hmpow : (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hm1 (by norm_num)
      simp only [div_one, sub_self, Real.rpow_zero, one_mul]
      exact min_eq_right hmpow
    rw [hmin_eq] at h2
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine max_le ?_ ?_
    · change (1 / 2 : ℝ) * (N : ℝ) ^ ((if q = ⊤ then 0 else 1 / q.toReal) - 1) ≤ _
      linarith
    · linarith

/-- Real-valued corollary of `fpru_quasiGelfandNumber_id_lpFin`. -/
theorem fpru_gelfandNumber_id_lpFin_real {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hpq : p < q) (hq2 : q ≤ 2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (𝕜 : Type u) [RCLike 𝕜] (N m : ℕ), 1 ≤ m → m < N →
        let c :=
          (quasiGelfandNumber (lpFiniteId 𝕜 N (ENNReal.ofReal p) (ENNReal.ofReal q)) m).toReal
        let rhs := (min 1 (Real.log (Real.exp 1 * N / m) / m)) ^ (1 / p - 1 / q)
        c₁ * rhs ≤ c ∧ c ≤ c₂ * rhs := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := fpru_quasiGelfandNumber_id_lpFin hp0 hp1 hpq hq2
  refine ⟨c₁, c₂, hc₁, hc₂, fun 𝕜 _ N m hm hmn ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h 𝕜 N m hm hmn
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hN_gt : (m : ℝ) < N := by exact_mod_cast hmn
  have hratio : 1 < (N : ℝ) / m := (one_lt_div hm_pos).mpr hN_gt
  have hexp : Real.exp 1 < Real.exp 1 * N / m := by
    rw [mul_div_assoc]; exact lt_mul_of_one_lt_right (Real.exp_pos 1) hratio
  have hlog : 1 < Real.log (Real.exp 1 * N / m) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp
  have hrhs_nn : 0 ≤ (min 1 (Real.log (Real.exp 1 * N / m) / m)) ^ (1 / p - 1 / q) :=
    Real.rpow_nonneg (le_min zero_le_one (div_nonneg (zero_le_one.trans hlog.le) hm_pos.le)) _
  have hc_ne_top :
      quasiGelfandNumber (lpFiniteId 𝕜 N (ENNReal.ofReal p) (ENNReal.ofReal q)) m ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal hc_ne_top).mp hlo,
    (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc₂.le hrhs_nn) hhi)⟩

/-- Real-valued corollary of `vybiral_quasiGelfandNumber_id_lpFin` for `1 < p < q ≤ 2`. -/
theorem vybiral_gelfandNumber_id_lpFin_lt_two_real {p q : ℝ} (hp1 : 1 < p) (hpq : p < q)
    (hq2 : q ≤ 2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (𝕜 : Type u) [RCLike 𝕜] (N m : ℕ), 1 ≤ m → m < N →
        let c :=
          (quasiGelfandNumber (lpFiniteId 𝕜 N (ENNReal.ofReal p) (ENNReal.ofReal q)) m).toReal
        let rhs := (min 1 ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ)))) ^
          ((1 / p - 1 / q) / (1 / p - 1 / 2))
        c₁ * rhs ≤ c ∧ c ≤ c₂ * rhs := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := vybiral_quasiGelfandNumber_id_lpFin.1 hp1 hpq hq2
  refine ⟨c₁, c₂, hc₁, hc₂, fun 𝕜 _ N m hm hmn ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h 𝕜 N m hm hmn
  have hmin_nn : 0 ≤ min (1 : ℝ) ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) :=
    le_min zero_le_one (by positivity)
  have hrhs_nn : 0 ≤ (min (1 : ℝ) ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ)))) ^
      ((1 / p - 1 / q) / (1 / p - 1 / 2)) := Real.rpow_nonneg hmin_nn _
  have hc_ne_top :
      quasiGelfandNumber (lpFiniteId 𝕜 N (ENNReal.ofReal p) (ENNReal.ofReal q)) m ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal hc_ne_top).mp hlo,
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc₂.le hrhs_nn) hhi⟩

/-! ### 2. Unmarked Base Cases and Sharpness Witnesses Under Standard Lean Axioms -/

/-- **Unmarked base case (`N ≤ m`)**: whenever `N ≤ m`, the `m`-th Gelfand number of
`lpFiniteId 𝕜 N p q` vanishes for all `p, q : ℝ≥0∞`. -/
theorem quasiGelfandNumber_id_lpFin_eq_zero_of_le (𝕜 : Type u) [NontriviallyNormedField 𝕜]
    (N m : ℕ) (p q : ℝ≥0∞) (hNm : N ≤ m) :
    quasiGelfandNumber (lpFiniteId 𝕜 N p q) m = 0 := by
  have hrank : Module.rank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) p) ≤ m := by
    let e : lp (fun _ : Fin N ↦ 𝕜) p ≃ₗ[𝕜] (Fin N → 𝕜) :=
      { toFun := fun x i ↦ x i
        invFun := fun x ↦ ⟨x, Memℓp.all x⟩
        left_inv := fun _ ↦ lp.ext rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.rank_eq, rank_fun']
    simpa using (Nat.cast_le (α := Cardinal.{u})).mpr hNm
  exact quasiGelfandNumber_eq_zero_of_rank_le (lpFiniteId 𝕜 N p q) lp.norm_zero hrank

/-- **Unmarked base case (`p = q = 2`, `m < N`)**: the Gelfand number of the identity on
`lp (Fin N) 2` equals `1`. -/
theorem quasiGelfandNumber_id_lpFin_two_two (𝕜 : Type u) [RCLike 𝕜] {N m : ℕ} (hm : m < N) :
    quasiGelfandNumber (lpFiniteId 𝕜 N 2 2) m = 1 := by
  have hEq : (lpFiniteId 𝕜 N 2 2) = (ContinuousLinearMap.id 𝕜 (lp (fun _ : Fin N ↦ 𝕜) 2) :
      lp (fun _ : Fin N ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : Fin N ↦ 𝕜) 2) := by
    ext x i; rfl
  have hrank : (m : Cardinal.{u}) < Module.rank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) 2) := by
    let e : lp (fun _ : Fin N ↦ 𝕜) 2 ≃ₗ[𝕜] (Fin N → 𝕜) :=
      { toFun := fun x i ↦ x i
        invFun := fun x ↦ ⟨x, Memℓp.all x⟩
        left_inv := fun _ ↦ lp.ext rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.rank_eq, rank_fun']
    simpa using (Nat.cast_lt (α := Cardinal.{u})).mpr hm
  rw [hEq, quasiGelfandNumber_clm_eq, ContinuousLinearMap.gelfandNumber_id hrank]
  simp

/-- **Unmarked sharpness witness (`m < N` necessity)**: at `N = m = 2`, `p = 1`, `q = 2`,
`quasiGelfandNumber = 0` whereas the Foucart–Pajor–Rauhut–Ullrich right-hand side is strictly
positive, showing `m < N` cannot be weakened to `m ≤ N`. -/
theorem not_fpru_lowerBound_at_eq (𝕜 : Type u) [RCLike 𝕜] (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ¬ ENNReal.ofReal
        (c₁ * (min 1 (Real.log (Real.exp 1 * 2 / 2) / 2)) ^ (1 / (1 : ℝ) - 1 / 2)) ≤
        quasiGelfandNumber (lpFiniteId 𝕜 2 (ENNReal.ofReal 1) (ENNReal.ofReal 2)) 2 := by
  rw [quasiGelfandNumber_id_lpFin_eq_zero_of_le 𝕜 2 2 _ _ le_rfl, le_zero_iff]
  have hval : c₁ * (min 1 (Real.log (Real.exp 1 * 2 / 2) / 2)) ^ (1 / (1 : ℝ) - 1 / 2) > 0 := by
    have hlog : Real.log (Real.exp 1 * 2 / 2) = 1 := by simp [Real.log_exp]
    rw [hlog]
    exact mul_pos hc₁ (Real.rpow_pos_of_pos (lt_min zero_lt_one (by norm_num)) _)
  exact (ENNReal.ofReal_pos.mpr hval).ne'

/-- Non-degenerate instantiation witness (standard Lean axioms) showing all three Banach-range
regimes of `vybiral_quasiGelfandNumber_id_lpFin` admit concrete parameters (`N = 4`, `m = 2`) with
strictly positive right-hand sides. -/
example :
    (1 < (3 / 2 : ℝ) ∧ (3 / 2 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 ∧
      0 < (min (1 : ℝ) ((4 : ℝ) ^ (1 - 1 / (3 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)))) ^
        ((1 / (3 / 2 : ℝ) - 1 / 2) / (1 / (3 / 2 : ℝ) - 1 / 2))) ∧
    (1 < (3 / 2 : ℝ) ∧ (3 / 2 : ℝ) ≤ 2 ∧ (2 : ℝ≥0∞) ≤ ⊤ ∧
      0 < max ((4 : ℝ) ^ (invExponent ⊤ - 1 / (3 / 2 : ℝ)))
        (min (1 : ℝ) ((4 : ℝ) ^ (1 - 1 / (3 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
          Real.sqrt (1 - (2 : ℝ) / 4))) ∧
    ((2 : ℝ≥0∞) ≤ ⊤ ∧
      0 < max ((4 : ℝ) ^ (invExponent ⊤ - 1))
        ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - (2 : ℝ) / 4))) := by
  refine ⟨⟨by norm_num, by norm_num, le_rfl, ?_⟩, ⟨by norm_num, by norm_num, le_top, ?_⟩,
    ⟨le_top, ?_⟩⟩
  · have hmin : (0 : ℝ) < min 1 ((4 : ℝ) ^ (1 - 1 / (3 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) :=
      lt_min zero_lt_one (by positivity)
    exact Real.rpow_pos_of_pos hmin _
  · exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  · exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Sharpness witness (standard Lean axioms) for `vybiral_quasiGelfandNumber_id_lpFin`: at
`N = m = 2`, `p = 3 / 2`, `q = 2`, `quasiGelfandNumber = 0` whereas the Vybíral lower bound is
strictly positive for every `c₁ > 0`, confirming `m < N` cannot be weakened to `m ≤ N`. -/
example (𝕜 : Type u) [RCLike 𝕜] (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ¬ ENNReal.ofReal
        (c₁ * (min (1 : ℝ) ((2 : ℝ) ^ (1 - 1 / (3 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)))) ^
          ((1 / (3 / 2 : ℝ) - 1 / 2) / (1 / (3 / 2 : ℝ) - 1 / 2))) ≤
        quasiGelfandNumber (lpFiniteId 𝕜 2 (ENNReal.ofReal (3 / 2)) (ENNReal.ofReal 2)) 2 := by
  rw [quasiGelfandNumber_id_lpFin_eq_zero_of_le 𝕜 2 2 _ _ le_rfl, le_zero_iff]
  have hmin : (0 : ℝ) < min 1 ((2 : ℝ) ^ (1 - 1 / (3 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) :=
    lt_min zero_lt_one (by positivity)
  have hval :
      0 < c₁ * (min (1 : ℝ) ((2 : ℝ) ^ (1 - 1 / (3 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)))) ^
        ((1 / (3 / 2 : ℝ) - 1 / 2) / (1 / (3 / 2 : ℝ) - 1 / 2)) :=
    mul_pos hc₁ (Real.rpow_pos_of_pos hmin _)
  exact (ENNReal.ofReal_pos.mpr hval).ne'

end FiniteLp

end PaperLib.NormedSpace
