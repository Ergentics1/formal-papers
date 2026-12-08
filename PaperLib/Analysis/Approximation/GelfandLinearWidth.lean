module

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual

import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Duality
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Gelfand $n$-Widths, Linear $n$-Widths, and Linear $n$-Cowidths

This module develops the Gelfand $n$-width `Metric.setGelfandWidth` ($d^n(S)$), the linear $n$-width
`Metric.linearWidth` ($\lambda_n(S)$) via `Metric.linearOperatorError`, and the linear
$n$-cowidth `Metric.linearCowidth` ($\lambda^n(S)$) of subsets of normed spaces, together with
the dual-functional kernel characterization over $\mathbb{R}$ and $\mathbb{C}$, comparison
inequalities $d_n(S) \le \lambda_n(S)$ and $d^n(S) \le \lambda_n(S)$, the symmetry duality
$\lambda^n(S) = 2\,d^n(S)$, bridges to operator $s$-numbers (`gelfandNumber`, `kolmogorovNumber`,
`singularValue`), unit-ball widths, and witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Metric.setGelfandWidth`, `Metric.setGelfandWidth_def`–`Metric.setGelfandWidth_smul`: Gelfand
  $n$-width and its calculus (note `E ⧸ M` requires `[Ring 𝕜]`).
* `Metric.exists_strongDual_fin_iInf_ker_eq`, `Metric.isClosed_iInf_ker`,
  `Metric.rank_quotient_iInf_ker_le`, `Metric.setGelfandWidth_eq_sInf_strongDual`: dual-functional
  kernel representation over $\mathbb{R}$ and $\mathbb{C}$.
* `Metric.linearOperatorError`, `Metric.linearWidth`, and their calculus through
  `Metric.rank_range_sum_smulRight_le`, `Metric.kolmogorovWidth_le_linearWidth`, and
  `Metric.setGelfandWidth_le_linearWidth`.
* `Metric.linearCowidth`,
  `Metric.linearCowidth_def`–`Metric.linearCowidth_eq_two_mul_setGelfandWidth`:
  linear $n$-cowidth calculus and $\lambda^n(S) = 2\,d^n(S)$.
* `Metric.gelfandNumber_le_setGelfandWidth_image_closedBall`–
  `Metric.linearCowidth_closedBall_zero_one`: operator-number bridges and closed unit-ball
  widths.
* `Metric.setGelfandWidth_euclideanTwo_closedBall_zero`–
  `Metric.linearCowidth_euclideanTwo_symmSegment_one`: witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open scoped NNReal Pointwise

namespace Metric

private lemma isBounded_smul_set_of_normed {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) {S : Set E}
    (hS : Bornology.IsBounded S) : Bornology.IsBounded (c • S) := by
  obtain ⟨C, hC⟩ := hS.subset_closedBall (0 : E)
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := ‖c‖ * max C 0)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxC : ‖x‖ ≤ max C 0 :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hC hx : ‖x‖ ≤ C).trans
      (le_max_left _ _)
  simpa [Metric.mem_closedBall, dist_zero_right, norm_smul] using
    mul_le_mul_of_nonneg_left hxC (norm_nonneg c)

private lemma rank_quotient_top_zero (𝕜 : Type*) {E : Type*} [Ring 𝕜] [Nontrivial 𝕜]
    [AddCommGroup E] [Module 𝕜 E] :
    Module.rank 𝕜 (E ⧸ (⊤ : Submodule 𝕜 E)) = 0 := by
  have : Subsingleton (E ⧸ (⊤ : Submodule 𝕜 E)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  exact rank_subsingleton' 𝕜 (E ⧸ (⊤ : Submodule 𝕜 E))

/-! ### Gelfand $n$-Width of a Subset -/

section SetGelfandWidth

/-- The Gelfand $n$-width of `S : Set E`: the infimum of `sSup ((norm : E → ℝ) '' (S ∩ M))`
over closed submodules `M ≤ E` of codimension `Module.rank 𝕜 (E ⧸ M) ≤ n` with bounded section
norms. -/
noncomputable def setGelfandWidth (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧
    Module.rank 𝕜 (E ⧸ M) ≤ n ∧ BddAbove ((norm : E → ℝ) '' (S ∩ (M : Set E))) ∧
    sSup ((norm : E → ℝ) '' (S ∩ (M : Set E))) = r }

/-- Definitional formula for `Metric.setGelfandWidth`. -/
theorem setGelfandWidth_def (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    setGelfandWidth 𝕜 S n =
      sInf { r : ℝ | ∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧
        Module.rank 𝕜 (E ⧸ M) ≤ n ∧ BddAbove ((norm : E → ℝ) '' (S ∩ (M : Set E))) ∧
        sSup ((norm : E → ℝ) '' (S ∩ (M : Set E))) = r } :=
  (rfl)

private lemma bddBelow_setGelfandWidthSet (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    BddBelow { r : ℝ | ∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧
      Module.rank 𝕜 (E ⧸ M) ≤ n ∧ BddAbove ((norm : E → ℝ) '' (S ∩ (M : Set E))) ∧
      sSup ((norm : E → ℝ) '' (S ∩ (M : Set E))) = r } :=
  ⟨0, by rintro _ ⟨M, -, -, -, rfl⟩
         exact Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg x)⟩

/-- On a bounded set `S`, `(norm : E → ℝ) '' (S ∩ M)` is bounded above for every submodule `M`. -/
theorem bddAbove_image_norm_inter_of_isBounded {𝕜 E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S)
    (M : Submodule 𝕜 E) : BddAbove ((norm : E → ℝ) '' (S ∩ (M : Set E))) := by
  obtain ⟨C, hC⟩ := hS.subset_closedBall (0 : E)
  exact ⟨C, by rintro _ ⟨x, hx, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using hC hx.1⟩

/-- The Gelfand $n$-width is always nonnegative. -/
theorem setGelfandWidth_nonneg (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    0 ≤ setGelfandWidth 𝕜 S n :=
  Real.sInf_nonneg <| by
    rintro _ ⟨M, -, -, -, rfl⟩
    exact Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg x)

/-- Every closed submodule `M` of codimension at most `n` with bounded section norms bounds
`Metric.setGelfandWidth 𝕜 S n` from above. -/
theorem setGelfandWidth_le {𝕜 E : Type*} [Ring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
    {S : Set E} {n : ℕ} {M : Submodule 𝕜 E} (hMc : IsClosed (M : Set E))
    (hM : Module.rank 𝕜 (E ⧸ M) ≤ n) (hbdd : BddAbove ((norm : E → ℝ) '' (S ∩ (M : Set E)))) :
    setGelfandWidth 𝕜 S n ≤ sSup ((norm : E → ℝ) '' (S ∩ (M : Set E))) :=
  csInf_le (bddBelow_setGelfandWidthSet 𝕜 S n) ⟨M, hMc, hM, hbdd, rfl⟩

/-- If `M` is closed of codimension at most `n` and `‖x‖ ≤ r` on `S ∩ M` (`0 ≤ r`), then
`Metric.setGelfandWidth 𝕜 S n ≤ r`. -/
theorem setGelfandWidth_le_of_forall_norm_le {𝕜 E : Type*} [Ring 𝕜] [SeminormedAddCommGroup E]
    [Module 𝕜 E] {S : Set E} {n : ℕ} {M : Submodule 𝕜 E} (hMc : IsClosed (M : Set E))
    (hM : Module.rank 𝕜 (E ⧸ M) ≤ n) {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈ S, x ∈ M → ‖x‖ ≤ r) :
    setGelfandWidth 𝕜 S n ≤ r :=
  (setGelfandWidth_le hMc hM ⟨r, by rintro _ ⟨x, hx, rfl⟩; exact h x hx.1 hx.2⟩).trans
    (Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx.1 hx.2) hr)

/-- Lower-bound characterization of `Metric.setGelfandWidth 𝕜 S n` on a bounded subset `S`. -/
theorem le_setGelfandWidth_iff {𝕜 E : Type*} [Ring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S)
    {n : ℕ} {r : ℝ} :
    r ≤ setGelfandWidth 𝕜 S n ↔
      ∀ M : Submodule 𝕜 E, IsClosed (M : Set E) → Module.rank 𝕜 (E ⧸ M) ≤ n →
        r ≤ sSup ((norm : E → ℝ) '' (S ∩ (M : Set E))) := by
  have hne : { r : ℝ | ∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧
      Module.rank 𝕜 (E ⧸ M) ≤ n ∧ BddAbove ((norm : E → ℝ) '' (S ∩ (M : Set E))) ∧
      sSup ((norm : E → ℝ) '' (S ∩ (M : Set E))) = r }.Nonempty :=
    ⟨_, ⊤, by simp, by rw [rank_quotient_top_zero]; simp,
      bddAbove_image_norm_inter_of_isBounded hS ⊤, rfl⟩
  rw [setGelfandWidth_def, le_csInf_iff (bddBelow_setGelfandWidthSet 𝕜 S n) hne]
  exact ⟨fun h M hMc hM ↦ h _ ⟨M, hMc, hM, bddAbove_image_norm_inter_of_isBounded hS M, rfl⟩,
    by rintro h _ ⟨M, hMc, hM, -, rfl⟩; exact h M hMc hM⟩

@[simp]
theorem setGelfandWidth_empty (𝕜 : Type*) {E : Type*} [Ring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (n : ℕ) :
    setGelfandWidth 𝕜 (∅ : Set E) n = 0 :=
  le_antisymm (setGelfandWidth_le_of_forall_norm_le (M := (⊤ : Submodule 𝕜 E))
    (by simp) (by rw [rank_quotient_top_zero]; simp) le_rfl (by simp))
    (setGelfandWidth_nonneg 𝕜 ∅ n)

/-- On a bounded subset `S`, `Metric.setGelfandWidth 𝕜 S` is antitone in `n`. -/
theorem setGelfandWidth_antitone (𝕜 : Type*) {E : Type*} [Ring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) :
    Antitone (setGelfandWidth 𝕜 S) := fun _ _ hmn ↦
  (le_setGelfandWidth_iff hS).mpr fun M hMc hM ↦
    setGelfandWidth_le hMc (hM.trans (by exact_mod_cast hmn))
      (bddAbove_image_norm_inter_of_isBounded hS M)

/-- Gelfand $n$-width is monotone under subset inclusion when the larger set is bounded. -/
theorem setGelfandWidth_mono_set (𝕜 : Type*) {E : Type*} [Ring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S₁ S₂ : Set E} (hsub : S₁ ⊆ S₂)
    (hS₂ : Bornology.IsBounded S₂) (n : ℕ) :
    setGelfandWidth 𝕜 S₁ n ≤ setGelfandWidth 𝕜 S₂ n := by
  refine (le_setGelfandWidth_iff hS₂).mpr fun M hMc hM ↦ ?_
  refine (setGelfandWidth_le hMc hM
    (bddAbove_image_norm_inter_of_isBounded (hS₂.subset hsub) M)).trans ?_
  refine Real.sSup_le ?_ (Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg x))
  rintro _ ⟨x, hx, rfl⟩
  exact le_csSup (bddAbove_image_norm_inter_of_isBounded hS₂ M) ⟨x, ⟨hsub hx.1, hx.2⟩, rfl⟩

/-- In a normed space of rank at most `n`, every subset has vanishing Gelfand $n$-width. -/
theorem setGelfandWidth_eq_zero_of_rank_le (𝕜 : Type*) {E : Type*} [Ring 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] (S : Set E) {n : ℕ} (hE : Module.rank 𝕜 E ≤ n) :
    setGelfandWidth 𝕜 S n = 0 := by
  have hbot : Module.rank 𝕜 (E ⧸ (⊥ : Submodule 𝕜 E)) ≤ n := by
    rw [(Submodule.quotEquivOfEqBot ⊥ rfl).rank_eq]; exact hE
  exact le_antisymm (setGelfandWidth_le_of_forall_norm_le (M := (⊥ : Submodule 𝕜 E))
    isClosed_singleton hbot le_rfl fun x _ hx ↦ by simp [(Submodule.mem_bot 𝕜).mp hx])
    (setGelfandWidth_nonneg 𝕜 S n)

/-- On a bounded set `S`, the $0$-th Gelfand width equals `sSup ((norm : E → ℝ) '' S)`. -/
theorem setGelfandWidth_zero (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) :
    setGelfandWidth 𝕜 S 0 = sSup ((norm : E → ℝ) '' S) := by
  refine le_antisymm ?_ ((le_setGelfandWidth_iff hS).mpr fun M _ hM ↦ ?_)
  · simpa using setGelfandWidth_le (M := (⊤ : Submodule 𝕜 E)) (by simp)
      (by rw [rank_quotient_top_zero]; simp) (bddAbove_image_norm_inter_of_isBounded hS ⊤)
  · have hnot : ¬ Nontrivial (E ⧸ M) := by
      rw [← rank_pos_iff_nontrivial (R := 𝕜)]; exact not_lt.mpr (by simpa using hM)
    have : Subsingleton (E ⧸ M) := not_nontrivial_iff_subsingleton.mp hnot
    have htop : M = ⊤ := Submodule.eq_top_iff'.mpr fun x ↦
      (Submodule.Quotient.mk_eq_zero M).mp (Subsingleton.elim _ _)
    subst htop; simp

/-- Scaling a bounded set `S` by `c : 𝕜` scales its Gelfand $n$-width by `‖c‖`. -/
theorem setGelfandWidth_smul {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (c : 𝕜) {S : Set E} (hS : Bornology.IsBounded S) (n : ℕ) :
    setGelfandWidth 𝕜 (c • S) n = ‖c‖ * setGelfandWidth 𝕜 S n := by
  have hle (a : 𝕜) {T : Set E} (hT : Bornology.IsBounded T) :
      setGelfandWidth 𝕜 (a • T) n ≤ ‖a‖ * setGelfandWidth 𝕜 T n := by
    by_cases ha : a = 0
    · subst ha; simp only [norm_zero, zero_mul]
      exact setGelfandWidth_le_of_forall_norm_le (M := (⊤ : Submodule 𝕜 E))
        (by simp) (by rw [rank_quotient_top_zero]; simp) le_rfl (by rintro _ ⟨x, -, rfl⟩ _; simp)
    · have hanorm : 0 < ‖a‖ := norm_pos_iff.mpr ha
      rw [← div_le_iff₀' hanorm]
      refine (le_setGelfandWidth_iff hT).mpr fun M hMc hM ↦ ?_
      rw [div_le_iff₀' hanorm]
      have hs : sSup ((norm : E → ℝ) '' ((a • T) ∩ (M : Set E))) =
          ‖a‖ * sSup ((norm : E → ℝ) '' (T ∩ (M : Set E))) := by
        rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (norm_nonneg a)]
        congr 1; ext r
        simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_smul_set, SetLike.mem_coe,
          smul_eq_mul]
        exact ⟨by rintro ⟨_, ⟨⟨x, hx, rfl⟩, hxM⟩, rfl⟩
                  exact ⟨‖x‖, ⟨x, ⟨hx, by simpa [inv_smul_smul₀ ha] using M.smul_mem a⁻¹ hxM⟩,
                    rfl⟩, (norm_smul a x).symm⟩,
               by rintro ⟨_, ⟨x, ⟨hx, hxM⟩, rfl⟩, rfl⟩
                  exact ⟨a • x, ⟨⟨x, hx, rfl⟩, M.smul_mem a hxM⟩, norm_smul a x⟩⟩
      rw [← hs]
      exact setGelfandWidth_le hMc hM
        (bddAbove_image_norm_inter_of_isBounded (isBounded_smul_set_of_normed a hT) M)
  refine (hle c hS).antisymm ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [setGelfandWidth_nonneg]
  have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  calc ‖c‖ * setGelfandWidth 𝕜 S n
      = ‖c‖ * setGelfandWidth 𝕜 (c⁻¹ • c • S) n := by rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖ * (‖c⁻¹‖ * setGelfandWidth 𝕜 (c • S) n) :=
        mul_le_mul_of_nonneg_left (hle c⁻¹ (isBounded_smul_set_of_normed c hS)) hcnorm.le
    _ = setGelfandWidth 𝕜 (c • S) n := by
        rw [norm_inv, ← mul_assoc, mul_inv_cancel₀ hcnorm.ne', one_mul]

end SetGelfandWidth

/-! ### Finite Dual-Functional Kernel Characterization -/

section StrongDualCharacterization

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every closed submodule `M ≤ E` of codimension at most `n` over `ℝ` or `ℂ` is the joint kernel
of `n` continuous linear functionals. -/
theorem exists_strongDual_fin_iInf_ker_eq {M : Submodule 𝕜 E} (hMc : IsClosed (M : Set E))
    {n : ℕ} (hM : Module.rank 𝕜 (E ⧸ M) ≤ n) :
    ∃ φ : Fin n → StrongDual 𝕜 E, M = ⨅ i : Fin n, LinearMap.ker (φ i : E →ₗ[𝕜] 𝕜) := by
  have : IsClosed (M : Set E) := hMc
  have : NormedAddCommGroup (E ⧸ M) := Submodule.Quotient.normedAddCommGroup M
  have : Module.Finite 𝕜 (E ⧸ M) :=
    Module.rank_lt_aleph0_iff.mp (hM.trans_lt Cardinal.natCast_lt_aleph0)
  let k : ℕ := Module.finrank 𝕜 (E ⧸ M)
  have hk : k ≤ n := by rw [← Module.finrank_eq_rank] at hM; exact_mod_cast hM
  let b := Module.finBasis 𝕜 (E ⧸ M)
  let coordL (j : Fin k) : StrongDual 𝕜 (E ⧸ M) :=
    ⟨b.coord j, (b.coord j).continuous_of_finiteDimensional⟩
  let φ : Fin n → StrongDual 𝕜 E := fun i ↦
    if hi : (i : ℕ) < k then (coordL ⟨i, hi⟩).comp M.mkQL else 0
  refine ⟨φ, ?_⟩
  ext x
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hx i; by_cases hi : (i : ℕ) < k
    · simp [φ, hi, coordL, (Submodule.Quotient.mk_eq_zero M).mpr hx]
    · simp [φ, hi]
  · intro hx; rw [← Submodule.Quotient.mk_eq_zero M]; apply b.ext_elem; intro j
    have hxj := hx ⟨j.1, j.2.trans_le hk⟩
    have hjlt : ((⟨j.1, j.2.trans_le hk⟩ : Fin n) : ℕ) < k := j.2
    simpa [φ, hjlt, coordL] using hxj

/-- The joint kernel of any family of continuous linear functionals is closed. -/
theorem isClosed_iInf_ker {ι : Type*} (φ : ι → StrongDual 𝕜 E) :
    IsClosed ((⨅ i : ι, LinearMap.ker (φ i : E →ₗ[𝕜] 𝕜) : Submodule 𝕜 E) : Set E) := by
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun i ↦ isClosed_singleton.preimage (φ i).continuous

/-- The joint kernel of `n` continuous linear functionals has codimension at most `n`. -/
theorem rank_quotient_iInf_ker_le {n : ℕ} (φ : Fin n → StrongDual 𝕜 E) :
    Module.rank 𝕜 (E ⧸ ⨅ i : Fin n, LinearMap.ker (φ i : E →ₗ[𝕜] 𝕜)) ≤ n := by
  let Ψ : E →ₗ[𝕜] (Fin n → 𝕜) :=
    { toFun := fun x i ↦ φ i x
      map_add' := fun x y ↦ by ext i; exact map_add (φ i) x y
      map_smul' := fun c x ↦ by ext i; exact map_smul (φ i) c x }
  have hker : LinearMap.ker Ψ = ⨅ i : Fin n, LinearMap.ker (φ i : E →ₗ[𝕜] 𝕜) := by
    ext x; simp [Ψ, funext_iff]
  rw [← hker]
  have hle := Ψ.quotKerEquivRange.lift_rank_eq.le.trans
    (Cardinal.lift_le.mpr ((Submodule.rank_le _).trans (rank_fun' (R := 𝕜)).le))
  simpa only [Fintype.card_fin, Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] using hle

/-- Over `ℝ` or `ℂ`, `Metric.setGelfandWidth 𝕜 S n` equals the infimum over
`φ : Fin n → StrongDual 𝕜 E` of `sSup ((norm : E → ℝ) '' (S ∩ {x | ∀ i, φ i x = 0}))`. -/
theorem setGelfandWidth_eq_sInf_strongDual (S : Set E) (n : ℕ) :
    setGelfandWidth 𝕜 S n =
      sInf { r : ℝ | ∃ φ : Fin n → StrongDual 𝕜 E,
        BddAbove ((norm : E → ℝ) '' (S ∩ {x : E | ∀ i : Fin n, φ i x = 0})) ∧
        sSup ((norm : E → ℝ) '' (S ∩ {x : E | ∀ i : Fin n, φ i x = 0})) = r } := by
  rw [setGelfandWidth_def]; congr 1; ext r; constructor
  · rintro ⟨M, hMc, hM, hbdd, rfl⟩
    obtain ⟨φ, hMeq⟩ := exists_strongDual_fin_iInf_ker_eq hMc hM
    have hset : (M : Set E) = {x : E | ∀ i : Fin n, φ i x = 0} := by rw [hMeq]; ext x; simp
    rw [hset] at hbdd ⊢; exact ⟨φ, hbdd, rfl⟩
  · rintro ⟨φ, hbdd, rfl⟩
    let M : Submodule 𝕜 E := ⨅ i : Fin n, LinearMap.ker (φ i : E →ₗ[𝕜] 𝕜)
    have hset : (M : Set E) = {x : E | ∀ i : Fin n, φ i x = 0} := by ext x; simp [M]
    refine ⟨M, isClosed_iInf_ker φ, rank_quotient_iInf_ker_le φ, ?_⟩
    rw [hset]; exact ⟨hbdd, rfl⟩

end StrongDualCharacterization

/-! ### Linear Operator Error and Linear $n$-Width -/

section LinearWidth

/-- Worst-case approximation error of `S : Set E` by `P : E →L[𝕜] E`:
`sSup ((fun x ↦ ‖x - P x‖) '' S)`. -/
noncomputable def linearOperatorError {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (P : E →L[𝕜] E) (S : Set E) : ℝ :=
  sSup ((fun x ↦ ‖x - P x‖) '' S)

/-- Definitional formula for `Metric.linearOperatorError`. -/
theorem linearOperatorError_def {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (P : E →L[𝕜] E) (S : Set E) :
    linearOperatorError P S = sSup ((fun x ↦ ‖x - P x‖) '' S) :=
  (rfl)

/-- On any bounded subset `S : Set E`, the residual norms `‖x - P x‖` are bounded above. -/
theorem bddAbove_image_norm_sub_of_isBounded {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (P : E →L[𝕜] E) {S : Set E}
    (hS : Bornology.IsBounded S) : BddAbove ((fun x ↦ ‖x - P x‖) '' S) := by
  obtain ⟨C, hC⟩ := hS.subset_closedBall (0 : E)
  refine ⟨‖ContinuousLinearMap.id 𝕜 E - P‖ * max C 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxC : ‖x‖ ≤ max C 0 :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hC hx : ‖x‖ ≤ C).trans
      (le_max_left _ _)
  exact ((ContinuousLinearMap.id 𝕜 E - P).le_opNorm x).trans
    (mul_le_mul_of_nonneg_left hxC (norm_nonneg _))

/-- The linear operator approximation error is always nonnegative. -/
theorem linearOperatorError_nonneg {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (P : E →L[𝕜] E) (S : Set E) :
    0 ≤ linearOperatorError P S :=
  Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _)

/-- A nonnegative uniform bound on `‖x - P x‖` over `S` bounds `Metric.linearOperatorError P S`. -/
theorem linearOperatorError_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {P : E →L[𝕜] E} {S : Set E} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ x ∈ S, ‖x - P x‖ ≤ r) : linearOperatorError P S ≤ r :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hr

/-- Every `x ∈ S` satisfies `‖x - P x‖ ≤ Metric.linearOperatorError P S` when bounded above. -/
theorem norm_sub_le_linearOperatorError {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {P : E →L[𝕜] E} {S : Set E}
    (hbdd : BddAbove ((fun x ↦ ‖x - P x‖) '' S)) {x : E} (hx : x ∈ S) :
    ‖x - P x‖ ≤ linearOperatorError P S :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Characterization of upper bounds on `Metric.linearOperatorError P S` for nonempty subsets. -/
theorem linearOperatorError_le_iff {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {P : E →L[𝕜] E} {S : Set E} (hS : S.Nonempty)
    (hbdd : BddAbove ((fun x ↦ ‖x - P x‖) '' S)) {r : ℝ} :
    linearOperatorError P S ≤ r ↔ ∀ x ∈ S, ‖x - P x‖ ≤ r := by
  rw [linearOperatorError_def, csSup_le_iff hbdd (hS.image _), Set.forall_mem_image]

@[simp]
theorem linearOperatorError_empty {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (P : E →L[𝕜] E) :
    linearOperatorError P (∅ : Set E) = 0 := by
  simp [linearOperatorError_def]

@[simp]
theorem linearOperatorError_zero {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) :
    linearOperatorError (0 : E →L[𝕜] E) S = sSup ((norm : E → ℝ) '' S) := by
  simp [linearOperatorError_def]

@[simp]
theorem linearOperatorError_id {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) :
    linearOperatorError (ContinuousLinearMap.id 𝕜 E) S = 0 :=
  le_antisymm (linearOperatorError_le le_rfl fun _ _ ↦ by simp) (linearOperatorError_nonneg _ _)

/-- Linear operator error is monotone under subset inclusion when the larger set is bounded. -/
theorem linearOperatorError_mono_set {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (P : E →L[𝕜] E) {S₁ S₂ : Set E}
    (hsub : S₁ ⊆ S₂) (hbdd : BddAbove ((fun x ↦ ‖x - P x‖) '' S₂)) :
    linearOperatorError P S₁ ≤ linearOperatorError P S₂ :=
  linearOperatorError_le (linearOperatorError_nonneg P S₂) fun _ hx ↦
    norm_sub_le_linearOperatorError hbdd (hsub hx)

/-- Scaling a set by `c : 𝕜` scales its linear operator error by `‖c‖`. -/
theorem linearOperatorError_smul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (P : E →L[𝕜] E) (c : 𝕜) (S : Set E) :
    linearOperatorError P (c • S) = ‖c‖ * linearOperatorError P S := by
  by_cases hc : c = 0
  · subst hc; simp only [norm_zero, zero_mul]
    exact le_antisymm (linearOperatorError_le le_rfl (by rintro _ ⟨x, -, rfl⟩; simp))
      (linearOperatorError_nonneg P _)
  · rw [linearOperatorError_def, linearOperatorError_def, ← smul_eq_mul,
      ← Real.sSup_smul_of_nonneg (norm_nonneg c)]
    congr 1; ext r; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
              exact ⟨‖x - P x‖, ⟨x, hx, rfl⟩, by rw [map_smul, ← smul_sub, norm_smul]⟩,
           by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
              exact ⟨c • x, ⟨x, hx, rfl⟩, by rw [map_smul, ← smul_sub, norm_smul]⟩⟩

/-- The linear $n$-width of `S : Set E`: the infimum of `Metric.linearOperatorError P S` over
operators `P : E →L[𝕜] E` of rank at most `n` with bounded residual image. -/
noncomputable def linearWidth (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ P : E →L[𝕜] E,
    Module.rank 𝕜 (LinearMap.range (P : E →ₗ[𝕜] E)) ≤ n ∧
    BddAbove ((fun x ↦ ‖x - P x‖) '' S) ∧ linearOperatorError P S = r }

/-- Definitional formula for `Metric.linearWidth`. -/
theorem linearWidth_def (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) (n : ℕ) :
    linearWidth 𝕜 S n =
      sInf { r : ℝ | ∃ P : E →L[𝕜] E,
        Module.rank 𝕜 (LinearMap.range (P : E →ₗ[𝕜] E)) ≤ n ∧
        BddAbove ((fun x ↦ ‖x - P x‖) '' S) ∧ linearOperatorError P S = r } :=
  (rfl)

private lemma bddBelow_linearWidthSet (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) (n : ℕ) :
    BddBelow { r : ℝ | ∃ P : E →L[𝕜] E,
      Module.rank 𝕜 (LinearMap.range (P : E →ₗ[𝕜] E)) ≤ n ∧
      BddAbove ((fun x ↦ ‖x - P x‖) '' S) ∧ linearOperatorError P S = r } :=
  ⟨0, by rintro _ ⟨P, -, -, rfl⟩; exact linearOperatorError_nonneg P S⟩

/-- The linear $n$-width is always nonnegative. -/
theorem linearWidth_nonneg (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) (n : ℕ) :
    0 ≤ linearWidth 𝕜 S n :=
  Real.sInf_nonneg <| by rintro _ ⟨P, -, -, rfl⟩; exact linearOperatorError_nonneg P S

/-- Every admissible operator `P` of rank at most `n` bounds `Metric.linearWidth 𝕜 S n`. -/
theorem linearWidth_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {S : Set E} {n : ℕ} {P : E →L[𝕜] E}
    (hP : Module.rank 𝕜 (LinearMap.range (P : E →ₗ[𝕜] E)) ≤ n)
    (hbdd : BddAbove ((fun x ↦ ‖x - P x‖) '' S)) :
    linearWidth 𝕜 S n ≤ linearOperatorError P S :=
  csInf_le (bddBelow_linearWidthSet 𝕜 S n) ⟨P, hP, hbdd, rfl⟩

/-- If `P : E →L[𝕜] E` has rank at most `n` and `‖x - P x‖ ≤ r` on `S` (`0 ≤ r`), then
`Metric.linearWidth 𝕜 S n ≤ r`. -/
theorem linearWidth_le_of_forall_norm_sub_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set E} {n : ℕ} {P : E →L[𝕜] E}
    (hP : Module.rank 𝕜 (LinearMap.range (P : E →ₗ[𝕜] E)) ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ S, ‖x - P x‖ ≤ r) : linearWidth 𝕜 S n ≤ r :=
  (linearWidth_le hP ⟨r, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩).trans
    (linearOperatorError_le hr h)

/-- Lower-bound characterization of `Metric.linearWidth 𝕜 S n` on any bounded subset `S`. -/
theorem le_linearWidth_iff {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) {n : ℕ} {r : ℝ} :
    r ≤ linearWidth 𝕜 S n ↔
      ∀ P : E →L[𝕜] E, Module.rank 𝕜 (LinearMap.range (P : E →ₗ[𝕜] E)) ≤ n →
        r ≤ linearOperatorError P S := by
  have hne : { r : ℝ | ∃ P : E →L[𝕜] E,
      Module.rank 𝕜 (LinearMap.range (P : E →ₗ[𝕜] E)) ≤ n ∧
      BddAbove ((fun x ↦ ‖x - P x‖) '' S) ∧ linearOperatorError P S = r }.Nonempty :=
    ⟨_, (0 : E →L[𝕜] E), by simp, bddAbove_image_norm_sub_of_isBounded 0 hS, rfl⟩
  rw [linearWidth_def, le_csInf_iff (bddBelow_linearWidthSet 𝕜 S n) hne]
  exact ⟨fun h P hP ↦ h _ ⟨P, hP, bddAbove_image_norm_sub_of_isBounded P hS, rfl⟩,
    by rintro h _ ⟨P, hP, -, rfl⟩; exact h P hP⟩

@[simp]
theorem linearWidth_empty (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (n : ℕ) :
    linearWidth 𝕜 (∅ : Set E) n = 0 :=
  le_antisymm
    (linearWidth_le_of_forall_norm_sub_le (P := (0 : E →L[𝕜] E)) (by simp) le_rfl (by simp))
    (linearWidth_nonneg 𝕜 ∅ n)

/-- On a bounded subset `S`, `Metric.linearWidth 𝕜 S` is antitone in `n`. -/
theorem linearWidth_antitone (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) :
    Antitone (linearWidth 𝕜 S) := fun _ _ hmn ↦
  (le_linearWidth_iff hS).mpr fun P hP ↦
    linearWidth_le (hP.trans (by exact_mod_cast hmn))
      (bddAbove_image_norm_sub_of_isBounded P hS)

/-- Linear $n$-width is monotone under subset inclusion when the larger set is bounded. -/
theorem linearWidth_mono_set {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {S₁ S₂ : Set E} (hsub : S₁ ⊆ S₂) (hS₂ : Bornology.IsBounded S₂) (n : ℕ) :
    linearWidth 𝕜 S₁ n ≤ linearWidth 𝕜 S₂ n :=
  (le_linearWidth_iff hS₂).mpr fun P hP ↦
    (linearWidth_le hP (bddAbove_image_norm_sub_of_isBounded P (hS₂.subset hsub))).trans
      (linearOperatorError_mono_set P hsub (bddAbove_image_norm_sub_of_isBounded P hS₂))

/-- On a bounded subset `S`, the $0$-th linear width equals `sSup ((norm : E → ℝ) '' S)`. -/
theorem linearWidth_zero (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) :
    linearWidth 𝕜 S 0 = sSup ((norm : E → ℝ) '' S) := by
  refine le_antisymm ?_ ((le_linearWidth_iff hS).mpr fun P hP ↦ ?_)
  · simpa using linearWidth_le (P := (0 : E →L[𝕜] E)) (by simp)
      (bddAbove_image_norm_sub_of_isBounded 0 hS)
  · have hbot : LinearMap.range (P : E →ₗ[𝕜] E) = ⊥ :=
      Submodule.rank_eq_zero.mp (le_antisymm (by simpa using hP) bot_le)
    have hP0 : P = 0 := ContinuousLinearMap.ext fun x ↦ by
      have hx : P x ∈ LinearMap.range (P : E →ₗ[𝕜] E) := LinearMap.mem_range_self _ x
      rwa [hbot, Submodule.mem_bot] at hx
    subst hP0; simp

/-- If `Module.rank 𝕜 E ≤ n`, every subset `S` has vanishing linear $n$-width. -/
theorem linearWidth_eq_zero_of_rank_le (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) {n : ℕ}
    (hE : Module.rank 𝕜 E ≤ n) : linearWidth 𝕜 S n = 0 := by
  have hid : Module.rank 𝕜 (LinearMap.range ((ContinuousLinearMap.id 𝕜 E : E →L[𝕜] E) :
      E →ₗ[𝕜] E)) ≤ n := by
    rw [ContinuousLinearMap.coe_id, LinearMap.range_id, rank_top]; exact hE
  exact le_antisymm (linearWidth_le_of_forall_norm_sub_le hid le_rfl fun _ _ ↦ by simp)
    (linearWidth_nonneg 𝕜 S n)

/-- Scaling a bounded set `S` by `c : 𝕜` scales its linear $n$-width by `‖c‖`. -/
theorem linearWidth_smul {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (c : 𝕜) {S : Set E} (hS : Bornology.IsBounded S) (n : ℕ) :
    linearWidth 𝕜 (c • S) n = ‖c‖ * linearWidth 𝕜 S n := by
  have hle (a : 𝕜) {T : Set E} (hT : Bornology.IsBounded T) :
      linearWidth 𝕜 (a • T) n ≤ ‖a‖ * linearWidth 𝕜 T n := by
    by_cases ha : a = 0
    · subst ha; simp only [norm_zero, zero_mul]
      exact linearWidth_le_of_forall_norm_sub_le (P := (0 : E →L[𝕜] E)) (by simp) le_rfl
        (by rintro _ ⟨x, -, rfl⟩; simp)
    · have hanorm : 0 < ‖a‖ := norm_pos_iff.mpr ha
      rw [← div_le_iff₀' hanorm]
      refine (le_linearWidth_iff hT).mpr fun P hP ↦ ?_
      rw [div_le_iff₀' hanorm, ← linearOperatorError_smul P a T]
      exact linearWidth_le hP
        (bddAbove_image_norm_sub_of_isBounded P (isBounded_smul_set_of_normed a hT))
  refine (hle c hS).antisymm ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [linearWidth_nonneg]
  have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  calc ‖c‖ * linearWidth 𝕜 S n
      = ‖c‖ * linearWidth 𝕜 (c⁻¹ • c • S) n := by rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖ * (‖c⁻¹‖ * linearWidth 𝕜 (c • S) n) :=
        mul_le_mul_of_nonneg_left (hle c⁻¹ (isBounded_smul_set_of_normed c hS)) hcnorm.le
    _ = linearWidth 𝕜 (c • S) n := by
        rw [norm_inv, ← mul_assoc, mul_inv_cancel₀ hcnorm.ne', one_mul]

/-- Universal comparison `d_n(S) ≤ λ_n(S)` on any bounded subset `S`. -/
theorem kolmogorovWidth_le_linearWidth {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S)
    (n : ℕ) : kolmogorovWidth 𝕜 S n ≤ linearWidth 𝕜 S n := by
  refine (le_linearWidth_iff hS).mpr fun P hP ↦ ?_
  let V : Submodule 𝕜 E := LinearMap.range (P : E →ₗ[𝕜] E)
  refine (kolmogorovWidth_le_worstApproxError hP
    (bddAbove_image_infDist_of_isBounded hS V)).trans ?_
  refine worstApproxError_le (linearOperatorError_nonneg P S) fun x hx ↦ ?_
  calc Metric.infDist x (V : Set E) ≤ dist x (P x) :=
        Metric.infDist_le_dist_of_mem (LinearMap.mem_range_self _ x)
    _ = ‖x - P x‖ := dist_eq_norm x (P x)
    _ ≤ linearOperatorError P S :=
        norm_sub_le_linearOperatorError (bddAbove_image_norm_sub_of_isBounded P hS) hx

/-- A finite outer-product sum `∑ k : Fin n, (φ k).smulRight (v k)` has rank at most `n`. -/
theorem rank_range_sum_smulRight_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {n : ℕ} (φ : Fin n → StrongDual 𝕜 E)
    (v : Fin n → E) :
    Module.rank 𝕜 (LinearMap.range ((∑ k : Fin n, (φ k).smulRight (v k) : E →L[𝕜] E) :
      E →ₗ[𝕜] E)) ≤ n := by
  have hsub : LinearMap.range ((∑ k : Fin n, (φ k).smulRight (v k) : E →L[𝕜] E) :
      E →ₗ[𝕜] E) ≤ Submodule.span 𝕜 (Set.range v) := by
    rintro _ ⟨x, rfl⟩
    simp only [ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine (Submodule.rank_mono hsub).trans ((rank_span_le (Set.range v)).trans ?_)
  simpa using (Cardinal.mk_range_le_lift (f := v))

end LinearWidth

section GelfandLeLinear

/-- Universal comparison `d^n(S) ≤ λ_n(S)` on any bounded subset `S` of a normed space. -/
theorem setGelfandWidth_le_linearWidth {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S)
    (n : ℕ) : setGelfandWidth 𝕜 S n ≤ linearWidth 𝕜 S n := by
  refine (le_linearWidth_iff hS).mpr fun P hP ↦ ?_
  let M : Submodule 𝕜 E := LinearMap.ker (P : E →ₗ[𝕜] E)
  have hMc : IsClosed (M : Set E) := isClosed_singleton.preimage P.continuous
  have hMrank : Module.rank 𝕜 (E ⧸ M) ≤ n := by
    simpa [M, (P : E →ₗ[𝕜] E).quotKerEquivRange.rank_eq] using hP
  refine setGelfandWidth_le_of_forall_norm_le hMc hMrank (linearOperatorError_nonneg P S) ?_
  intro x hx hxM
  have hPx : P x = 0 := hxM
  calc ‖x‖ = ‖x - P x‖ := by simp [hPx]
    _ ≤ linearOperatorError P S :=
        norm_sub_le_linearOperatorError (bddAbove_image_norm_sub_of_isBounded P hS) hx

end GelfandLeLinear

/-! ### Linear $n$-Cowidth and Duality $\lambda^n(S) = 2\,d^n(S)$ -/

section LinearCowidth

/-- The linear $n$-cowidth $\lambda^n(S)$: the infimum over `φ : E →L[𝕜] (Fin n → 𝕜)` of
`sSup ((fun x ↦ Metric.diam (S ∩ φ ⁻¹' {φ x})) '' S)`. -/
noncomputable def linearCowidth (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ φ : E →L[𝕜] (Fin n → 𝕜),
    BddAbove ((fun x ↦ Metric.diam (S ∩ φ ⁻¹' {φ x})) '' S) ∧
    sSup ((fun x ↦ Metric.diam (S ∩ φ ⁻¹' {φ x})) '' S) = r }

/-- Definitional formula for `Metric.linearCowidth`. -/
theorem linearCowidth_def (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) (n : ℕ) :
    linearCowidth 𝕜 S n =
      sInf { r : ℝ | ∃ φ : E →L[𝕜] (Fin n → 𝕜),
        BddAbove ((fun x ↦ Metric.diam (S ∩ φ ⁻¹' {φ x})) '' S) ∧
        sSup ((fun x ↦ Metric.diam (S ∩ φ ⁻¹' {φ x})) '' S) = r } :=
  (rfl)

private lemma bddBelow_linearCowidthSet (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) (n : ℕ) :
    BddBelow { r : ℝ | ∃ φ : E →L[𝕜] (Fin n → 𝕜),
      BddAbove ((fun x ↦ Metric.diam (S ∩ φ ⁻¹' {φ x})) '' S) ∧
      sSup ((fun x ↦ Metric.diam (S ∩ φ ⁻¹' {φ x})) '' S) = r } :=
  ⟨0, by rintro _ ⟨φ, -, rfl⟩
         exact Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact Metric.diam_nonneg)⟩

/-- On any bounded subset `S : Set E`, fiber diameters are bounded above by `Metric.diam S`. -/
theorem bddAbove_image_diam_fiber_of_isBounded {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S)
    {n : ℕ} (φ : E →L[𝕜] (Fin n → 𝕜)) :
    BddAbove ((fun x ↦ Metric.diam (S ∩ φ ⁻¹' {φ x})) '' S) :=
  ⟨Metric.diam S, by rintro _ ⟨x, -, rfl⟩; exact Metric.diam_mono Set.inter_subset_left hS⟩

/-- The linear $n$-cowidth is always nonnegative. -/
theorem linearCowidth_nonneg (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) (n : ℕ) :
    0 ≤ linearCowidth 𝕜 S n :=
  Real.sInf_nonneg <| by
    rintro _ ⟨φ, -, rfl⟩; exact Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact Metric.diam_nonneg)

/-- Every measurement `φ : E →L[𝕜] (Fin n → 𝕜)` with bounded fiber diameters bounds
`Metric.linearCowidth 𝕜 S n`. -/
theorem linearCowidth_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {S : Set E} {n : ℕ} {φ : E →L[𝕜] (Fin n → 𝕜)}
    (hbdd : BddAbove ((fun x ↦ Metric.diam (S ∩ φ ⁻¹' {φ x})) '' S)) :
    linearCowidth 𝕜 S n ≤ sSup ((fun x ↦ Metric.diam (S ∩ φ ⁻¹' {φ x})) '' S) :=
  csInf_le (bddBelow_linearCowidthSet 𝕜 S n) ⟨φ, hbdd, rfl⟩

/-- Lower-bound characterization of `Metric.linearCowidth 𝕜 S n` on any bounded subset `S`. -/
theorem le_linearCowidth_iff {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) {n : ℕ} {r : ℝ} :
    r ≤ linearCowidth 𝕜 S n ↔
      ∀ φ : E →L[𝕜] (Fin n → 𝕜),
        r ≤ sSup ((fun x ↦ Metric.diam (S ∩ φ ⁻¹' {φ x})) '' S) := by
  have hne : { r : ℝ | ∃ φ : E →L[𝕜] (Fin n → 𝕜),
      BddAbove ((fun x ↦ Metric.diam (S ∩ φ ⁻¹' {φ x})) '' S) ∧
      sSup ((fun x ↦ Metric.diam (S ∩ φ ⁻¹' {φ x})) '' S) = r }.Nonempty :=
    ⟨_, (0 : E →L[𝕜] (Fin n → 𝕜)), bddAbove_image_diam_fiber_of_isBounded hS 0, rfl⟩
  rw [linearCowidth_def, le_csInf_iff (bddBelow_linearCowidthSet 𝕜 S n) hne]
  exact ⟨fun h φ ↦ h _ ⟨φ, bddAbove_image_diam_fiber_of_isBounded hS φ, rfl⟩,
    by rintro h _ ⟨φ, -, rfl⟩; exact h φ⟩

@[simp]
theorem linearCowidth_empty (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (n : ℕ) :
    linearCowidth 𝕜 (∅ : Set E) n = 0 :=
  le_antisymm ((linearCowidth_le (φ := (0 : E →L[𝕜] (Fin n → 𝕜)))
    (bddAbove_image_diam_fiber_of_isBounded Bornology.isBounded_empty 0)).trans_eq (by simp))
    (linearCowidth_nonneg 𝕜 ∅ n)

/-- On any bounded subset `S`, `Metric.linearCowidth 𝕜 S` is antitone in `n`. -/
theorem linearCowidth_antitone (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) :
    Antitone (linearCowidth 𝕜 S) := by
  intro m n hmn
  refine (le_linearCowidth_iff hS).mpr fun φ ↦ ?_
  let padLM : (Fin m → 𝕜) →ₗ[𝕜] (Fin n → 𝕜) :=
    { toFun := fun y j ↦ if hj : j.1 < m then y ⟨j.1, hj⟩ else 0
      map_add' := fun y₁ y₂ ↦ by ext j; by_cases hj : j.1 < m <;> simp [hj]
      map_smul' := fun c y ↦ by ext j; by_cases hj : j.1 < m <;> simp [hj] }
  let pad : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
    padLM.mkContinuous 1 fun y ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg y)]
      intro j; by_cases hj : j.1 < m
      · simpa [padLM, hj] using norm_le_pi_norm y ⟨j.1, hj⟩
      · simp [padLM, hj]
  have hpad_inj : Function.Injective pad := fun y₁ y₂ h ↦ funext fun i ↦ by
    simpa [pad, padLM, i.2] using congrFun h ⟨i.1, i.2.trans_le hmn⟩
  have hpre (x : E) : (pad.comp φ) ⁻¹' {(pad.comp φ) x} = φ ⁻¹' {φ x} := by
    ext y; simp [hpad_inj.eq_iff]
  refine (linearCowidth_le (bddAbove_image_diam_fiber_of_isBounded hS (pad.comp φ))).trans_eq ?_
  simp_rw [hpre]

/-- Linear $n$-cowidth is monotone under subset inclusion when the larger set is bounded. -/
theorem linearCowidth_mono_set {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {S₁ S₂ : Set E} (hsub : S₁ ⊆ S₂) (hS₂ : Bornology.IsBounded S₂) (n : ℕ) :
    linearCowidth 𝕜 S₁ n ≤ linearCowidth 𝕜 S₂ n := by
  refine (le_linearCowidth_iff hS₂).mpr fun φ ↦ ?_
  refine (linearCowidth_le (bddAbove_image_diam_fiber_of_isBounded (hS₂.subset hsub) φ)).trans ?_
  refine Real.sSup_le ?_ (Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact Metric.diam_nonneg))
  rintro _ ⟨x, hx, rfl⟩
  exact (Metric.diam_mono (Set.inter_subset_inter_left _ hsub)
    (hS₂.subset Set.inter_subset_left)).trans
    (le_csSup (bddAbove_image_diam_fiber_of_isBounded hS₂ φ) ⟨x, hsub hx, rfl⟩)

/-- On any bounded subset `S`, the $0$-th linear cowidth equals `Metric.diam S`. -/
theorem linearCowidth_zero (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) :
    linearCowidth 𝕜 S 0 = Metric.diam S := by
  have hfiber (φ : E →L[𝕜] (Fin 0 → 𝕜)) :
      sSup ((fun x ↦ Metric.diam (S ∩ φ ⁻¹' {φ x})) '' S) = Metric.diam S := by
    have hconst (x : E) : S ∩ φ ⁻¹' {φ x} = S := by
      ext y; simp [Subsingleton.elim (φ y) (φ x)]
    simp_rw [hconst]
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · rw [Set.Nonempty.image_const hSne, csSup_singleton]
  refine le_antisymm ?_ ((le_linearCowidth_iff hS).mpr fun φ ↦ (hfiber φ).ge)
  exact (linearCowidth_le (bddAbove_image_diam_fiber_of_isBounded hS (0 : E →L[𝕜] (Fin 0 → 𝕜))))
    |>.trans_eq (hfiber 0)

/-- Scaling a bounded set `S` by `c : 𝕜` scales its linear $n$-cowidth by `‖c‖`. -/
theorem linearCowidth_smul {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (c : 𝕜) {S : Set E} (hS : Bornology.IsBounded S) (n : ℕ) :
    linearCowidth 𝕜 (c • S) n = ‖c‖ * linearCowidth 𝕜 S n := by
  have hle (a : 𝕜) {T : Set E} (hT : Bornology.IsBounded T) :
      linearCowidth 𝕜 (a • T) n ≤ ‖a‖ * linearCowidth 𝕜 T n := by
    by_cases ha : a = 0
    · subst ha; simp only [norm_zero, zero_mul]
      have hbdd := bddAbove_image_diam_fiber_of_isBounded
        (isBounded_smul_set_of_normed (0 : 𝕜) hT) (0 : E →L[𝕜] (Fin n → 𝕜))
      refine (linearCowidth_le hbdd).trans (Real.sSup_le ?_ le_rfl)
      rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
      have hsub :
          (((0 : 𝕜) • T) ∩ (0 : E →L[𝕜] (Fin n → 𝕜)) ⁻¹' {(0 : E →L[𝕜] (Fin n → 𝕜)) (0 : E)}) ⊆
            ({0} : Set E) := by
        rintro y ⟨⟨z, -, rfl⟩, -⟩; simp
      simpa using Metric.diam_mono hsub Bornology.isBounded_singleton
    · have hanorm : 0 < ‖a‖ := norm_pos_iff.mpr ha
      rw [← div_le_iff₀' hanorm]
      refine (le_linearCowidth_iff hT).mpr fun φ ↦ ?_
      rw [div_le_iff₀' hanorm]
      have hfiber (x : E) :
          Metric.diam ((a • T) ∩ φ ⁻¹' {φ (a • x)}) = ‖a‖ * Metric.diam (T ∩ φ ⁻¹' {φ x}) := by
        have hset : (a • T) ∩ φ ⁻¹' {φ (a • x)} = a • (T ∩ φ ⁻¹' {φ x}) := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_smul_set, Set.mem_preimage,
            Set.mem_singleton_iff]
          exact ⟨by rintro ⟨⟨z, hz, rfl⟩, hφ⟩; rw [map_smul, map_smul] at hφ
                    exact ⟨z, ⟨hz, (smul_right_inj ha).mp hφ⟩, rfl⟩,
                 by rintro ⟨z, ⟨hz, hφ⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, by rw [map_smul, map_smul, hφ]⟩⟩
        rw [hset, diam_smul₀]
      have hs : sSup ((fun x ↦ Metric.diam ((a • T) ∩ φ ⁻¹' {φ x})) '' (a • T)) =
          ‖a‖ * sSup ((fun x ↦ Metric.diam (T ∩ φ ⁻¹' {φ x})) '' T) := by
        rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (norm_nonneg a)]
        congr 1; ext r; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
        exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, (hfiber x).symm⟩,
               by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨a • x, ⟨x, hx, rfl⟩, hfiber x⟩⟩
      rw [← hs]
      exact linearCowidth_le
        (bddAbove_image_diam_fiber_of_isBounded (isBounded_smul_set_of_normed a hT) φ)
  refine (hle c hS).antisymm ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [linearCowidth_nonneg]
  have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  calc ‖c‖ * linearCowidth 𝕜 S n
      = ‖c‖ * linearCowidth 𝕜 (c⁻¹ • c • S) n := by rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖ * (‖c⁻¹‖ * linearCowidth 𝕜 (c • S) n) :=
        mul_le_mul_of_nonneg_left (hle c⁻¹ (isBounded_smul_set_of_normed c hS)) hcnorm.le
    _ = linearCowidth 𝕜 (c • S) n := by
        rw [norm_inv, ← mul_assoc, mul_inv_cancel₀ hcnorm.ne', one_mul]

end LinearCowidth

section LinearCowidthDuality

/-- For any bounded, `ℝ`-convex, origin-symmetric subset `S` of a normed space over `ℝ` or `ℂ`,
`Metric.linearCowidth 𝕜 S n = 2 * Metric.setGelfandWidth 𝕜 S n`. -/
theorem linearCowidth_eq_two_mul_setGelfandWidth {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {S : Set E} (hS_bdd : Bornology.IsBounded S) (hS_conv : Convex ℝ S)
    (hS_symm : ∀ x ∈ S, -x ∈ S) (n : ℕ) :
    linearCowidth 𝕜 S n = 2 * setGelfandWidth 𝕜 S n := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp [linearCowidth_empty, setGelfandWidth_empty]
  have hzero_mem : (0 : E) ∈ S := by
    obtain ⟨x₀, hx₀⟩ := hSne
    have hmid := hS_conv (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      hx₀ (hS_symm x₀ hx₀) (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_neg] using hmid
  have hfiber_eq (φ : E →L[𝕜] (Fin n → 𝕜)) :
      sSup ((fun x ↦ Metric.diam (S ∩ φ ⁻¹' {φ x})) '' S) =
        2 * sSup ((norm : E → ℝ) '' (S ∩ {x : E | ∀ i : Fin n, φ x i = 0})) := by
    let K : Set E := {x : E | ∀ i : Fin n, φ x i = 0}
    have hK_eq : φ ⁻¹' {(0 : Fin n → 𝕜)} = K := by ext x; simp [K, funext_iff]
    have hK_bdd : BddAbove ((norm : E → ℝ) '' (S ∩ K)) := by
      obtain ⟨C, hC⟩ := hS_bdd.subset_closedBall (0 : E)
      exact ⟨C, by rintro _ ⟨x, hx, rfl⟩
                   simpa [Metric.mem_closedBall, dist_zero_right] using hC hx.1⟩
    have hK_ne : ((norm : E → ℝ) '' (S ∩ K)).Nonempty :=
      ⟨0, 0, ⟨hzero_mem, fun _ ↦ by simp⟩, norm_zero⟩
    have hsup_nonneg : 0 ≤ sSup ((norm : E → ℝ) '' (S ∩ K)) :=
      Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg x)
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ (mul_nonneg zero_le_two hsup_nonneg)
      rintro _ ⟨x, _, rfl⟩
      refine Metric.diam_le_of_forall_dist_le (mul_nonneg zero_le_two hsup_nonneg)
        fun y₁ hy₁ y₂ hy₂ ↦ ?_
      let z : E := (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • (-y₂)
      have hzS : z ∈ S := hS_conv (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        hy₁.1 (hS_symm y₂ hy₂.1) (by norm_num) (by norm_num) (by norm_num)
      have hz_alg : z = ((1 / 2 : ℝ) : 𝕜) • (y₁ - y₂) := by
        dsimp [z]; rw [smul_neg, ← sub_eq_add_neg, ← smul_sub,
          ← algebraMap_smul 𝕜 (1 / 2 : ℝ) (y₁ - y₂)]
      have hzK : z ∈ K := fun i ↦ by
        have hy12 : φ y₁ = φ y₂ := hy₁.2.trans hy₂.2.symm
        rw [hz_alg, map_smul, map_sub, hy12, sub_self, smul_zero]; rfl
      have hdist : dist y₁ y₂ = 2 * ‖z‖ := by
        rw [dist_eq_norm, hz_alg, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by norm_num)]
        ring
      rw [hdist]
      exact mul_le_mul_of_nonneg_left (le_csSup hK_bdd ⟨z, ⟨hzS, hzK⟩, rfl⟩) zero_le_two
    · have hdiam_le : Metric.diam (S ∩ K) ≤
          sSup ((fun x ↦ Metric.diam (S ∩ φ ⁻¹' {φ x})) '' S) := by
        rw [← hK_eq, ← φ.map_zero]
        exact le_csSup (bddAbove_image_diam_fiber_of_isBounded hS_bdd φ) ⟨0, hzero_mem, rfl⟩
      refine le_trans ?_ hdiam_le
      rw [← le_div_iff₀' (two_pos : (0 : ℝ) < 2)]
      refine csSup_le hK_ne ?_
      rintro _ ⟨y, ⟨hyS, hyK⟩, rfl⟩
      have hnegy : -y ∈ S ∩ K := ⟨hS_symm y hyS, fun i ↦ by simp [hyK i]⟩
      have hdist_le : dist y (-y) ≤ Metric.diam (S ∩ K) :=
        Metric.dist_le_diam_of_mem (hS_bdd.subset Set.inter_subset_left) ⟨hyS, hyK⟩ hnegy
      have htwo : dist y (-y) = 2 * ‖y‖ := by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_smul 𝕜 y, norm_smul, RCLike.norm_ofNat]
      rw [le_div_iff₀' (two_pos : (0 : ℝ) < 2), ← htwo]; exact hdist_le
  have hnonempty_dual :
      { r : ℝ | ∃ ψ : Fin n → StrongDual 𝕜 E,
        BddAbove ((norm : E → ℝ) '' (S ∩ {x : E | ∀ i : Fin n, ψ i x = 0})) ∧
        sSup ((norm : E → ℝ) '' (S ∩ {x : E | ∀ i : Fin n, ψ i x = 0})) = r }.Nonempty := by
    refine ⟨_, fun _ ↦ (0 : StrongDual 𝕜 E), ?_, rfl⟩
    obtain ⟨C, hC⟩ := hS_bdd.subset_closedBall (0 : E)
    exact ⟨C, by rintro _ ⟨x, hx, rfl⟩
                 simpa [Metric.mem_closedBall, dist_zero_right] using hC hx.1⟩
  have hbddBelow_dual :
      BddBelow { r : ℝ | ∃ ψ : Fin n → StrongDual 𝕜 E,
        BddAbove ((norm : E → ℝ) '' (S ∩ {x : E | ∀ i : Fin n, ψ i x = 0})) ∧
        sSup ((norm : E → ℝ) '' (S ∩ {x : E | ∀ i : Fin n, ψ i x = 0})) = r } :=
    ⟨0, by rintro _ ⟨ψ, -, rfl⟩
           exact Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg x)⟩
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' (two_pos : (0 : ℝ) < 2), setGelfandWidth_eq_sInf_strongDual,
      le_csInf_iff hbddBelow_dual hnonempty_dual]
    rintro _ ⟨ψ, -, rfl⟩
    rw [div_le_iff₀' (two_pos : (0 : ℝ) < 2)]
    let φ : E →L[𝕜] (Fin n → 𝕜) := ContinuousLinearMap.pi ψ
    have hker : {x : E | ∀ i : Fin n, φ x i = 0} = {x : E | ∀ i : Fin n, ψ i x = 0} := by
      ext x; simp [φ]
    rw [← hker, ← hfiber_eq φ]
    exact linearCowidth_le (bddAbove_image_diam_fiber_of_isBounded hS_bdd φ)
  · refine (le_linearCowidth_iff hS_bdd).mpr fun φ ↦ ?_
    rw [hfiber_eq φ, setGelfandWidth_eq_sInf_strongDual]
    let ψ : Fin n → StrongDual 𝕜 E := fun i ↦ (ContinuousLinearMap.proj i).comp φ
    obtain ⟨C, hC⟩ := hS_bdd.subset_closedBall (0 : E)
    have hbdd_ψ : BddAbove ((norm : E → ℝ) '' (S ∩ {x : E | ∀ i : Fin n, ψ i x = 0})) :=
      ⟨C, by rintro _ ⟨x, hx, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using hC hx.1⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hbddBelow_dual ⟨ψ, hbdd_ψ, rfl⟩) zero_le_two

end LinearCowidthDuality

/-! ### Operator-Number Bridges and Unit-Ball Widths -/

section OperatorNumberBridges

section DenselyNormed

variable {𝕜 E F : Type*} [DenselyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma sSup_image_norm_closedBall_eq_norm (A : E →L[𝕜] F) :
    sSup ((norm : F → ℝ) '' (A '' Metric.closedBall 0 1)) = ‖A‖ := by
  have hbdd : BddAbove ((norm : F → ℝ) '' (A '' Metric.closedBall 0 1)) := by
    obtain ⟨C, hC⟩ :=
      (A.lipschitzWith.isBounded_image Metric.isBounded_closedBall).subset_closedBall 0
    exact ⟨C, by rintro _ ⟨y, hy, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using hC hy⟩
  refine le_antisymm ?_ (le_of_forall_lt fun r hr ↦ ?_)
  · refine Real.sSup_le ?_ (norm_nonneg _)
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    exact (A.le_opNorm x).trans
      ((mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)).trans_eq (mul_one _))
  · by_cases hr0 : r < 0
    · exact hr0.trans_le (Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact norm_nonneg y))
    · push Not at hr0
      have hnot : ¬ ∀ y : E, ‖A y‖ ≤ r * ‖y‖ := fun h ↦
        hr.not_ge (ContinuousLinearMap.opNorm_le_bound _ hr0 h)
      push Not at hnot; obtain ⟨y, hy⟩ := hnot
      have hAy_pos : 0 < ‖A y‖ := lt_of_le_of_lt (mul_nonneg hr0 (norm_nonneg y)) hy
      have hy_pos : 0 < ‖y‖ := by
        by_contra hy0
        have hy_eq : ‖y‖ = 0 := le_antisymm (not_lt.mp hy0) (norm_nonneg y)
        exact hAy_pos.not_ge (by simpa [hy_eq] using A.le_opNorm y)
      have hdiv : r / ‖A y‖ < 1 / ‖y‖ := by rw [div_lt_div_iff₀ hAy_pos hy_pos, one_mul]; exact hy
      obtain ⟨k, hk1, hk2⟩ := NormedField.exists_lt_norm_lt 𝕜 (div_nonneg hr0 hAy_pos.le) hdiv
      have hky_mem : k • y ∈ Metric.closedBall (0 : E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
        exact ((lt_div_iff₀ hy_pos).mp (by simpa [one_div] using hk2)).le
      have hr_lt : r < ‖A (k • y)‖ := by
        rw [map_smul, norm_smul]; exact (div_lt_iff₀ hAy_pos).mp hk1
      exact hr_lt.trans_le (le_csSup hbdd ⟨A (k • y), ⟨k • y, hky_mem, rfl⟩, rfl⟩)

private lemma sSup_image_norm_closedBall_inter_eq (T : E →L[𝕜] F) (M : Submodule 𝕜 F) :
    sSup ((norm : F → ℝ) '' ((T '' Metric.closedBall 0 1) ∩ (M : Set F))) =
      ‖T ∘L (M.comap (T : E →ₗ[𝕜] F)).subtypeL‖ := by
  let N : Submodule 𝕜 E := M.comap (T : E →ₗ[𝕜] F)
  have himg : (T '' Metric.closedBall 0 1) ∩ (M : Set F) =
      (T ∘L N.subtypeL) '' Metric.closedBall (0 : N) 1 := by
    ext y; constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxM⟩; exact ⟨⟨x, hxM⟩, hx, rfl⟩
    · rintro ⟨⟨x, hxN⟩, hx, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hxN⟩
  rw [himg, sSup_image_norm_closedBall_eq_norm]

/-- Unconditional lower bound `(T.gelfandNumber n : ℝ) ≤ setGelfandWidth 𝕜 (T '' closedBall 0 1) n`
over any densely normed field `𝕜`. -/
theorem gelfandNumber_le_setGelfandWidth_image_closedBall (T : E →L[𝕜] F) (n : ℕ) :
    (T.gelfandNumber n : ℝ) ≤ setGelfandWidth 𝕜 (T '' Metric.closedBall 0 1) n := by
  have hTS : Bornology.IsBounded (T '' Metric.closedBall 0 1) :=
    T.lipschitzWith.isBounded_image Metric.isBounded_closedBall
  refine (le_setGelfandWidth_iff hTS).mpr fun M _ hM ↦ ?_
  rw [sSup_image_norm_closedBall_inter_eq]
  let N : Submodule 𝕜 E := M.comap (T : E →ₗ[𝕜] F)
  let φ : E →ₗ[𝕜] F ⧸ M := M.mkQ.comp (T : E →ₗ[𝕜] F)
  have hker : LinearMap.ker φ = N := by ext x; simp [φ, N]
  have hN_rank : Module.rank 𝕜 (E ⧸ N) ≤ n := by
    rw [← hker]
    have hle := φ.quotKerEquivRange.lift_rank_eq.le.trans
      (Cardinal.lift_le.mpr ((Submodule.rank_le _).trans hM))
    simpa only [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] using hle
  exact_mod_cast T.gelfandNumber_le hN_rank

/-- Over `[DenselyNormedField 𝕜]`, `linearOperatorError P (Metric.closedBall 0 1)` equals
`‖ContinuousLinearMap.id 𝕜 E - P‖`. -/
theorem linearOperatorError_closedBall_zero_one (P : E →L[𝕜] E) :
    linearOperatorError P (Metric.closedBall (0 : E) 1) = ‖ContinuousLinearMap.id 𝕜 E - P‖ := by
  rw [linearOperatorError_def,
    ← sSup_image_norm_closedBall_eq_norm (ContinuousLinearMap.id 𝕜 E - P), Set.image_image]
  rfl

/-- Over `[DenselyNormedField 𝕜]`, `linearWidth 𝕜 (closedBall 0 1) n = (id.singularValue n : ℝ)`. -/
theorem linearWidth_closedBall_zero_one_eq_singularValue (n : ℕ) :
    linearWidth 𝕜 (Metric.closedBall (0 : E) 1) n =
      ((ContinuousLinearMap.id 𝕜 E).singularValue n : ℝ) := by
  have hB : Bornology.IsBounded (Metric.closedBall (0 : E) 1) := Metric.isBounded_closedBall
  refine le_antisymm ?_ ?_
  · let c : ℝ≥0 := ⟨linearWidth 𝕜 (Metric.closedBall (0 : E) 1) n, linearWidth_nonneg 𝕜 _ n⟩
    change (c : ℝ) ≤ ((ContinuousLinearMap.id 𝕜 E).singularValue n : ℝ)
    rw [NNReal.coe_le_coe, ContinuousLinearMap.le_singularValue_iff]
    intro P hP
    rw [← NNReal.coe_le_coe]
    change linearWidth 𝕜 (Metric.closedBall (0 : E) 1) n ≤ ‖ContinuousLinearMap.id 𝕜 E - P‖
    rw [← linearOperatorError_closedBall_zero_one P]
    exact linearWidth_le hP (bddAbove_image_norm_sub_of_isBounded P hB)
  · refine (le_linearWidth_iff hB).mpr fun P hP ↦ ?_
    rw [linearOperatorError_closedBall_zero_one P]
    exact_mod_cast (ContinuousLinearMap.id 𝕜 E).singularValue_le_nnnorm_sub hP

end DenselyNormed

section RCLikeBridges

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Unconditional lower bound `((precomp 𝕜 T).kolmogorovNumber n : ℝ) ≤ setGelfandWidth 𝕜 (T ''
closedBall 0 1) n` over `ℝ` or `ℂ`. -/
theorem kolmogorovNumber_precomp_le_setGelfandWidth_image_closedBall (T : E →L[𝕜] F) (n : ℕ) :
    ((ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).kolmogorovNumber n :
      ℝ) ≤ setGelfandWidth 𝕜 (T '' Metric.closedBall 0 1) n := by
  rw [ContinuousLinearMap.kolmogorovNumber_precomp]
  exact gelfandNumber_le_setGelfandWidth_image_closedBall T n

/-- If `ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E` has dense range,
then `Metric.setGelfandWidth 𝕜 (T '' closedBall 0 1) n = (T.gelfandNumber n : ℝ)`. -/
theorem setGelfandWidth_image_closedBall_eq_gelfandNumber {T : E →L[𝕜] F}
    (hT : DenseRange (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E))
    (n : ℕ) :
    setGelfandWidth 𝕜 (T '' Metric.closedBall 0 1) n = (T.gelfandNumber n : ℝ) := by
  refine le_antisymm ?_ (gelfandNumber_le_setGelfandWidth_image_closedBall T n)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let c : ℝ≥0 := ⟨(T.gelfandNumber n : ℝ) + ε / 2, add_nonneg (T.gelfandNumber n).2 (by positivity)⟩
  have hlt : T.gelfandNumber n < c := by
    change (T.gelfandNumber n : ℝ) < (T.gelfandNumber n : ℝ) + ε / 2; linarith
  obtain ⟨N, hN_rank, hN_norm⟩ := T.exists_nnnorm_comp_subtypeL_lt_of_gelfandNumber_lt hlt
  let Nbar : Submodule 𝕜 E := N.topologicalClosure
  have hNbar_closed : IsClosed (Nbar : Set E) := N.isClosed_topologicalClosure
  have hNbar_rank : Module.rank 𝕜 (E ⧸ Nbar) ≤ n :=
    (LinearMap.rank_le_of_surjective _ (Submodule.factor_surjective N.le_topologicalClosure)).trans
      hN_rank
  have hNbar_norm : ‖T ∘L Nbar.subtypeL‖ ≤ (c : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg c) fun x ↦ ?_
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (x.2 : (x : E) ∈ closure (N : Set E))
    have hle : ‖T x‖ ≤ ‖T ∘L N.subtypeL‖ * ‖x‖ :=
      (isClosed_le (continuous_norm.comp T.continuous)
        (continuous_const.mul continuous_norm)).mem_of_tendsto hu_lim
        (Filter.Eventually.of_forall fun k ↦ (T ∘L N.subtypeL).le_opNorm ⟨u k, hu_mem k⟩)
    exact hle.trans
      (mul_le_mul_of_nonneg_right (le_of_lt (by exact_mod_cast hN_norm)) (norm_nonneg _))
  obtain ⟨φ, hNbar_eq⟩ := exists_strongDual_fin_iInf_ker_eq hNbar_closed hNbar_rank
  let Φ₀ : E →ₗ[𝕜] (Fin n → 𝕜) :=
    { toFun := fun x i ↦ φ i x
      map_add' := fun x y ↦ by ext i; exact map_add (φ i) x y
      map_smul' := fun a x ↦ by ext i; exact map_smul (φ i) a x }
  have hkerΦ₀ : Nbar ≤ LinearMap.ker Φ₀ := fun x hx ↦ by
    rw [hNbar_eq] at hx
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx
    ext i; exact hx i
  let Φ : (E ⧸ Nbar) →ₗ[𝕜] (Fin n → 𝕜) := Nbar.liftQ Φ₀ hkerΦ₀
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot]
    refine Submodule.ker_liftQ_eq_bot Nbar Φ₀ hkerΦ₀ fun x hx ↦ ?_
    rw [hNbar_eq, Submodule.mem_iInf]
    intro i; exact congrFun hx i
  have : IsClosed (Nbar : Set E) := hNbar_closed
  let _ : NormedAddCommGroup (E ⧸ Nbar) := Submodule.Quotient.normedAddCommGroup Nbar
  have : Module.Finite 𝕜 (E ⧸ Nbar) :=
    Module.rank_lt_aleph0_iff.mp (hNbar_rank.trans_lt Cardinal.natCast_lt_aleph0)
  let eΦ : (E ⧸ Nbar) ≃ₗ[𝕜] LinearMap.range Φ := LinearEquiv.ofInjective Φ hinj
  have : Module.Finite 𝕜 (LinearMap.range Φ) := LinearEquiv.finiteDimensional eΦ
  let ΨL : LinearMap.range Φ →L[𝕜] (E ⧸ Nbar) :=
    ⟨eΦ.symm, eΦ.symm.toLinearMap.continuous_of_finiteDimensional⟩
  let C : ℝ := ‖ΨL‖ + 1
  have hC_pos : 0 < C := by positivity
  have hΦ_bound (x : E) : ‖Nbar.mkQ x‖ ≤ C * ‖Φ₀ x‖ := by
    have hq : Nbar.mkQ x = ΨL ⟨Φ (Nbar.mkQ x), LinearMap.mem_range_self Φ _⟩ :=
      (eΦ.symm_apply_apply (Nbar.mkQ x)).symm
    have hnorm := ΨL.le_opNorm ⟨Φ (Nbar.mkQ x), LinearMap.mem_range_self Φ _⟩
    rw [← hq] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _))
  let δ : ℝ := ε / (2 * ((c : ℝ) + ‖T‖ + 1) * C)
  have hδ : 0 < δ := by positivity
  choose ψ hψ using fun i : Fin n ↦ hT.exists_dist_lt (φ i) hδ
  refine setGelfandWidth_le_of_forall_norm_le (isClosed_iInf_ker ψ) (rank_quotient_iInf_ker_le ψ)
    (add_nonneg (T.gelfandNumber n).2 hε.le) ?_
  rintro _ ⟨x, hx, rfl⟩ hxM
  have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hΦ₀_le : ‖Φ₀ x‖ ≤ δ := by
    rw [pi_norm_le_iff_of_nonneg hδ.le]; intro i
    have hψi : ψ i (T x) = 0 := by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hxM
      exact hxM i
    have hdiff : φ i x = (φ i - ContinuousLinearMap.precomp 𝕜 T (ψ i)) x := by
      simp [ContinuousLinearMap.precomp_apply, hψi]
    calc ‖φ i x‖ = ‖(φ i - ContinuousLinearMap.precomp 𝕜 T (ψ i)) x‖ := by rw [hdiff]
      _ ≤ ‖φ i - ContinuousLinearMap.precomp 𝕜 T (ψ i)‖ * ‖x‖ :=
          (φ i - ContinuousLinearMap.precomp 𝕜 T (ψ i)).le_opNorm x
      _ ≤ δ * 1 := mul_le_mul (by rw [← dist_eq_norm]; exact (hψ i).le) hx1 (norm_nonneg _) hδ.le
      _ = δ := mul_one δ
  have hmkQ_le : ‖Nbar.mkQ x‖ ≤ C * δ :=
    (hΦ_bound x).trans (mul_le_mul_of_nonneg_left hΦ₀_le hC_pos.le)
  have hTx_bound : ‖T x‖ ≤ (c : ℝ) + ((c : ℝ) + ‖T‖) * (C * δ) := by
    refine le_of_forall_pos_le_add fun θ hθ ↦ ?_
    let η : ℝ := θ / ((c : ℝ) + ‖T‖ + 1)
    have hη : 0 < η := by positivity
    obtain ⟨q', hq'eq, hq'norm⟩ := Submodule.Quotient.norm_mk_lt (Nbar.mkQ x) hη
    let z : E := x - q'
    have hz_mem : z ∈ Nbar := (Submodule.Quotient.mk_eq_zero Nbar).mp (by
      have hq'mk : Nbar.mkQ q' = Nbar.mkQ x := hq'eq
      change Nbar.mkQ (x - q') = 0
      rw [map_sub, hq'mk, sub_self])
    have hq'_lt : ‖q'‖ ≤ C * δ + η := by
      have h1 : ‖q'‖ ≤ ‖Nbar.mkQ x‖ + η := hq'norm.le
      linarith
    have hz_norm : ‖z‖ ≤ 1 + (C * δ + η) :=
      (norm_sub_le x q').trans (add_le_add hx1 hq'_lt)
    have hstep : ‖T x‖ ≤ (c : ℝ) + ((c : ℝ) + ‖T‖) * (C * δ + η) := by
      calc ‖T x‖ = ‖T z + T q'‖ := by rw [← map_add]; simp [z]
        _ ≤ ‖T z‖ + ‖T q'‖ := norm_add_le _ _
        _ ≤ ‖T ∘L Nbar.subtypeL‖ * ‖z‖ + ‖T‖ * ‖q'‖ :=
            add_le_add ((T ∘L Nbar.subtypeL).le_opNorm ⟨z, hz_mem⟩) (T.le_opNorm q')
        _ ≤ (c : ℝ) * (1 + (C * δ + η)) + ‖T‖ * (C * δ + η) :=
            add_le_add (mul_le_mul hNbar_norm hz_norm (norm_nonneg _) (NNReal.coe_nonneg c))
              (mul_le_mul_of_nonneg_left hq'_lt (norm_nonneg T))
        _ = (c : ℝ) + ((c : ℝ) + ‖T‖) * (C * δ + η) := by ring
    have hη_le : ((c : ℝ) + ‖T‖) * η ≤ θ := by
      have hle : ((c : ℝ) + ‖T‖) * η ≤ ((c : ℝ) + ‖T‖ + 1) * η :=
        mul_le_mul_of_nonneg_right (by linarith) hη.le
      refine hle.trans_eq ?_
      dsimp [η]; field_simp [show (c : ℝ) + ‖T‖ + 1 ≠ 0 by positivity]
    linarith
  have hCδ : ((c : ℝ) + ‖T‖) * (C * δ) ≤ ε / 2 := by
    have hle : ((c : ℝ) + ‖T‖) * (C * δ) ≤ ((c : ℝ) + ‖T‖ + 1) * (C * δ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine hle.trans_eq ?_
    dsimp [δ]; field_simp [show (c : ℝ) + ‖T‖ + 1 ≠ 0 by positivity, hC_pos.ne']
  have hc_val : (c : ℝ) = (T.gelfandNumber n : ℝ) + ε / 2 := rfl
  linarith

end RCLikeBridges

section LinearComparisons

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On `T '' closedBall 0 1`, `setGelfandWidth 𝕜 (T '' closedBall 0 1) n ≤ linearWidth 𝕜 (T ''
closedBall 0 1) n`. -/
theorem setGelfandWidth_image_closedBall_le_linearWidth [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (n : ℕ) :
    setGelfandWidth 𝕜 (T '' Metric.closedBall 0 1) n ≤
      linearWidth 𝕜 (T '' Metric.closedBall 0 1) n :=
  setGelfandWidth_le_linearWidth (T.lipschitzWith.isBounded_image Metric.isBounded_closedBall) n

/-- On `T '' closedBall 0 1`, `kolmogorovWidth 𝕜 (T '' closedBall 0 1) n ≤ linearWidth 𝕜 (T ''
closedBall 0 1) n`. -/
theorem kolmogorovWidth_image_closedBall_le_linearWidth [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] (T : E →L[𝕜] F) (n : ℕ) :
    kolmogorovWidth 𝕜 (T '' Metric.closedBall 0 1) n ≤
      linearWidth 𝕜 (T '' Metric.closedBall 0 1) n :=
  kolmogorovWidth_le_linearWidth (T.lipschitzWith.isBounded_image Metric.isBounded_closedBall) n

end LinearComparisons

section ClosedBallWidths

/-- Over `ℝ` or `ℂ`, `Metric.setGelfandWidth 𝕜 (Metric.closedBall (0 : E) 1) n` equals `1` below
`Module.rank 𝕜 E` and `0` onwards. -/
theorem setGelfandWidth_closedBall_zero_one (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (n : ℕ) :
    setGelfandWidth 𝕜 (Metric.closedBall (0 : E) 1) n =
      if (n : Cardinal) < Module.rank 𝕜 E then 1 else 0 := by
  have himg : (ContinuousLinearMap.id 𝕜 E) '' Metric.closedBall (0 : E) 1 =
      Metric.closedBall (0 : E) 1 := Set.image_id _
  have hdense : DenseRange (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.id 𝕜 E) :
      StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) :=
    fun f ↦ subset_closure ⟨f, by ext x; rfl⟩
  rw [← himg, setGelfandWidth_image_closedBall_eq_gelfandNumber hdense n]
  split_ifs with hn
  · rw [ContinuousLinearMap.gelfandNumber_id hn]; simp
  · rw [ContinuousLinearMap.gelfandNumber_eq_zero_of_rank_le
      ((LinearMap.rank_le_domain _).trans (le_of_not_gt hn))]
    simp

/-- Over a densely normed field, `Metric.linearWidth 𝕜 (Metric.closedBall (0 : E) 1) n` equals `1`
below `Module.rank 𝕜 E` and `0` onwards. -/
theorem linearWidth_closedBall_zero_one (𝕜 : Type*) {E : Type*} [DenselyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (n : ℕ) :
    linearWidth 𝕜 (Metric.closedBall (0 : E) 1) n =
      if (n : Cardinal) < Module.rank 𝕜 E then 1 else 0 := by
  rw [linearWidth_closedBall_zero_one_eq_singularValue, ContinuousLinearMap.singularValue_id]
  split_ifs <;> simp

/-- Over `ℝ` or `ℂ`, `Metric.linearCowidth 𝕜 (Metric.closedBall (0 : E) 1) n` equals `2` below
`Module.rank 𝕜 E` and `0` onwards. -/
theorem linearCowidth_closedBall_zero_one (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] (n : ℕ) :
    linearCowidth 𝕜 (Metric.closedBall (0 : E) 1) n =
      if (n : Cardinal) < Module.rank 𝕜 E then 2 else 0 := by
  have hconv : Convex ℝ (Metric.closedBall (0 : E) 1) := by
    intro x hx y hy a b ha hb hab
    simp only [Metric.mem_closedBall, dist_zero_right] at hx hy ⊢
    rw [← algebraMap_smul 𝕜 a x, ← algebraMap_smul 𝕜 b y]
    calc ‖(algebraMap ℝ 𝕜 a) • x + (algebraMap ℝ 𝕜 b) • y‖
        ≤ ‖(algebraMap ℝ 𝕜 a) • x‖ + ‖(algebraMap ℝ 𝕜 b) • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
            abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  rw [linearCowidth_eq_two_mul_setGelfandWidth Metric.isBounded_closedBall hconv
    (fun _ hx ↦ by simpa using hx) n, setGelfandWidth_closedBall_zero_one]
  split_ifs <;> norm_num

end ClosedBallWidths

end OperatorNumberBridges

/-! ### Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanTwoWitnesses

private lemma rank_euclideanSpace_fin_two :
    Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num

/-- Closed unit ball Gelfand $0$-width in `EuclideanSpace ℝ (Fin 2)` equals `1`. -/
theorem setGelfandWidth_euclideanTwo_closedBall_zero :
    setGelfandWidth ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 = 1 := by
  rw [setGelfandWidth_closedBall_zero_one, rank_euclideanSpace_fin_two]; norm_num

/-- Closed unit ball Gelfand $1$-width in `EuclideanSpace ℝ (Fin 2)` equals `1`. -/
theorem setGelfandWidth_euclideanTwo_closedBall_one :
    setGelfandWidth ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 = 1 := by
  rw [setGelfandWidth_closedBall_zero_one, rank_euclideanSpace_fin_two]; norm_num

/-- Closed unit ball Gelfand $2$-width in `EuclideanSpace ℝ (Fin 2)` equals `0`. -/
theorem setGelfandWidth_euclideanTwo_closedBall_two :
    setGelfandWidth ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 2 = 0 := by
  rw [setGelfandWidth_closedBall_zero_one, rank_euclideanSpace_fin_two]; norm_num

/-- Closed unit ball linear $0$-width in `EuclideanSpace ℝ (Fin 2)` equals `1`. -/
theorem linearWidth_euclideanTwo_closedBall_zero :
    linearWidth ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 = 1 := by
  rw [linearWidth_closedBall_zero_one, rank_euclideanSpace_fin_two]; norm_num

/-- Closed unit ball linear $1$-width in `EuclideanSpace ℝ (Fin 2)` equals `1`. -/
theorem linearWidth_euclideanTwo_closedBall_one :
    linearWidth ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 = 1 := by
  rw [linearWidth_closedBall_zero_one, rank_euclideanSpace_fin_two]; norm_num

/-- Closed unit ball linear $2$-width in `EuclideanSpace ℝ (Fin 2)` equals `0`. -/
theorem linearWidth_euclideanTwo_closedBall_two :
    linearWidth ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 2 = 0 := by
  rw [linearWidth_closedBall_zero_one, rank_euclideanSpace_fin_two]; norm_num

/-- Closed unit ball linear $0$-cowidth in `EuclideanSpace ℝ (Fin 2)` equals `2`. -/
theorem linearCowidth_euclideanTwo_closedBall_zero :
    linearCowidth ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 = 2 := by
  rw [linearCowidth_closedBall_zero_one, rank_euclideanSpace_fin_two]; norm_num

/-- Closed unit ball linear $1$-cowidth in `EuclideanSpace ℝ (Fin 2)` equals `2`. -/
theorem linearCowidth_euclideanTwo_closedBall_one :
    linearCowidth ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 = 2 := by
  rw [linearCowidth_closedBall_zero_one, rank_euclideanSpace_fin_two]; norm_num

/-- Closed unit ball linear $2$-cowidth in `EuclideanSpace ℝ (Fin 2)` equals `0`. -/
theorem linearCowidth_euclideanTwo_closedBall_two :
    linearCowidth ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 2 = 0 := by
  rw [linearCowidth_closedBall_zero_one, rank_euclideanSpace_fin_two]; norm_num

private lemma symmSegment_norm_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ segment ℝ (-EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 0 (1 : ℝ))) :
    ‖x‖ ≤ 1 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  rw [segment_eq_image'] at hx
  rcases hx with ⟨t, ht, rfl⟩
  dsimp only
  have he : ‖e₀‖ = 1 := by simp [e₀]
  have hsm : (-e₀) + t • (e₀ - (-e₀)) = (2 * t - 1) • e₀ := by module
  rw [hsm, norm_smul, he, mul_one, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [ht.1, ht.2]

private lemma symmSegment_isBounded :
    Bornology.IsBounded
      (segment ℝ (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 (1 : ℝ))) :=
  (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1)).subset fun x hx ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using symmSegment_norm_le hx

private lemma symmSegment_sSup_norm :
    sSup ((norm : EuclideanSpace ℝ (Fin 2) → ℝ) ''
      segment ℝ (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 (1 : ℝ))) = 1 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine le_antisymm
    (Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact symmSegment_norm_le hx) zero_le_one) ?_
  have hbdd : BddAbove ((norm : EuclideanSpace ℝ (Fin 2) → ℝ) '' segment ℝ (-e₀) e₀) :=
    ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact symmSegment_norm_le hx⟩
  exact (by simp [e₀] : (1 : ℝ) ≤ ‖e₀‖).trans
    (le_csSup hbdd ⟨e₀, right_mem_segment ℝ (-e₀) e₀, rfl⟩)

private lemma symmSegment_symm :
    ∀ x ∈ segment ℝ (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 0 (1 : ℝ)),
    -x ∈ segment ℝ (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 0 (1 : ℝ)) := by
  intro x hx
  rw [segment_eq_image'] at hx ⊢
  rcases hx with ⟨t, ht, rfl⟩
  exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by dsimp only; module⟩

/-- Symmetric unit segment `[-e₀, e₀]` in `EuclideanSpace ℝ (Fin 2)` has Gelfand $0$-width `1`. -/
theorem setGelfandWidth_euclideanTwo_symmSegment_zero :
    setGelfandWidth ℝ
      (segment ℝ (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 (1 : ℝ))) 0 = 1 := by
  rw [setGelfandWidth_zero ℝ symmSegment_isBounded, symmSegment_sSup_norm]

/-- Symmetric unit segment `[-e₀, e₀]` in `EuclideanSpace ℝ (Fin 2)` has linear $0$-width `1`. -/
theorem linearWidth_euclideanTwo_symmSegment_zero :
    linearWidth ℝ
      (segment ℝ (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 (1 : ℝ))) 0 = 1 := by
  rw [linearWidth_zero ℝ symmSegment_isBounded, symmSegment_sSup_norm]

/-- Symmetric unit segment `[-e₀, e₀]` in `EuclideanSpace ℝ (Fin 2)` has linear $0$-cowidth `2`. -/
theorem linearCowidth_euclideanTwo_symmSegment_zero :
    linearCowidth ℝ
      (segment ℝ (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 (1 : ℝ))) 0 = 2 := by
  rw [linearCowidth_eq_two_mul_setGelfandWidth symmSegment_isBounded (convex_segment _ _)
    symmSegment_symm 0, setGelfandWidth_euclideanTwo_symmSegment_zero]
  norm_num

/-- Symmetric unit segment `[-e₀, e₀]` in `EuclideanSpace ℝ (Fin 2)` has linear $1$-width `0`. -/
theorem linearWidth_euclideanTwo_symmSegment_one :
    linearWidth ℝ
      (segment ℝ (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 (1 : ℝ))) 1 = 0 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let coord0L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun x ↦ x.ofLp 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous }
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ∑ k : Fin 1, ((fun _ : Fin 1 ↦ coord0L) k).smulRight ((fun _ : Fin 1 ↦ e₀) k)
  refine le_antisymm ?_ (linearWidth_nonneg ℝ _ 1)
  refine linearWidth_le_of_forall_norm_sub_le (P := P) (rank_range_sum_smulRight_le _ _) le_rfl ?_
  intro x hx
  rw [segment_eq_image'] at hx
  rcases hx with ⟨t, -, rfl⟩
  dsimp only
  have hsm : (-e₀) + t • (e₀ - (-e₀)) = (2 * t - 1) • e₀ := by module
  have hP : P ((2 * t - 1) • e₀) = (2 * t - 1) • e₀ := by
    have hcoord : coord0L e₀ = 1 := by
      change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = 1
      simp
    simp [P, hcoord]
  rw [hsm, hP, sub_self, norm_zero]

/-- Symmetric unit segment `[-e₀, e₀]` in `EuclideanSpace ℝ (Fin 2)` has Gelfand $1$-width `0`. -/
theorem setGelfandWidth_euclideanTwo_symmSegment_one :
    setGelfandWidth ℝ
      (segment ℝ (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 (1 : ℝ))) 1 = 0 :=
  le_antisymm
    ((setGelfandWidth_le_linearWidth symmSegment_isBounded 1).trans_eq
      linearWidth_euclideanTwo_symmSegment_one)
    (setGelfandWidth_nonneg ℝ _ 1)

/-- Symmetric unit segment `[-e₀, e₀]` in `EuclideanSpace ℝ (Fin 2)` has linear $1$-cowidth `0`. -/
theorem linearCowidth_euclideanTwo_symmSegment_one :
    linearCowidth ℝ
      (segment ℝ (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 (1 : ℝ))) 1 = 0 := by
  rw [linearCowidth_eq_two_mul_setGelfandWidth symmSegment_isBounded (convex_segment _ _)
    symmSegment_symm 1, setGelfandWidth_euclideanTwo_symmSegment_one, mul_zero]

end EuclideanTwoWitnesses

end Metric
