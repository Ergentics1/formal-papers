module

public import PaperLib.Analysis.Normed.InjectiveBanach.Basic
public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Lp.Dual
public import TauCeti.Analysis.Normed.Operator.SNumbers.Basic
public import TauCeti.Analysis.Normed.Operator.SNumbers.Kolmogorov
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Duality
import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.KolmogorovCalculus
import PaperLib.Analysis.OperatorIdeal.LiftingExtension
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# Symmetrized Approximation Numbers and Refined Schauder Duality

Symmetrized approximation numbers $\tau_n(T) = \delta_n(J_F \circ T)$ via the canonical isometric
embedding $J_F \colon F \hookrightarrow \ell_\infty(B_{F^*})$, the canonical metric surjection
$Q_E \colon \ell_1(B_E) \twoheadrightarrow E$, the Carl--Stephani identities
$\tau_n(T) = a_n(J_F \circ T \circ Q_E) = c_n(T \circ Q_E)$, strict Pietsch $s$-number sequence
axioms, canonical dual factorizations for $Q_{Y^*}$ and $Q_X^*$, unconditional Banach-adjoint
symmetry $\tau_n(T^*) = \tau_n(T)$, and the refined Schauder characterization
$T \in \mathcal{K}(E, F) \iff \lim_{n \to \infty} \tau_n(T) = 0$.

## Main declarations

* `NormedSpace.fromLpOneUnitBall`, `NormedSpace.fromLpOneUnitBall_apply`,
  `NormedSpace.fromLpOneUnitBall_single`, `NormedSpace.norm_fromLpOneUnitBall_le`,
  `NormedSpace.closedBall_subset_image_fromLpOneUnitBall`: canonical metric quotient map
  $Q_X \colon \ell_1(B_X, \mathbb{K}) \twoheadrightarrow X$.
* `ContinuousLinearMap.symmApproxNumber`, `ContinuousLinearMap.symmApproxNumber_def`,
  `ContinuousLinearMap.symmApproxNumber_le_nnnorm`,
  `ContinuousLinearMap.antitone_symmApproxNumber`,
  `ContinuousLinearMap.symmApproxNumber_zero`, `ContinuousLinearMap.zero_symmApproxNumber`,
  `ContinuousLinearMap.symmApproxNumber_add_index_le`,
  `ContinuousLinearMap.symmApproxNumber_comp_comp_le`,
  `ContinuousLinearMap.symmApproxNumber_eq_zero_of_rank_le`,
  `ContinuousLinearMap.symmApproxNumber_id`,
  `ContinuousLinearMap.symmApproxSNumberFamily`,
  `ContinuousLinearMap.isStrictSNumberSequence_symmApprox`: definition, algebraic calculus,
  identity normalization, and strict Pietsch $s$-number sequence structure for $\tau_n(T)$.
* `ContinuousLinearMap.lpOneUnitBallToDualLpInfty`,
  `ContinuousLinearMap.lpOneUnitBallToDualLpInfty_apply`,
  `ContinuousLinearMap.nnnorm_lpOneUnitBallToDualLpInfty_le`,
  `ContinuousLinearMap.restrictLpInftyDoubleDual`,
  `ContinuousLinearMap.restrictLpInftyDoubleDual_apply`,
  `ContinuousLinearMap.nnnorm_restrictLpInftyDoubleDual_le`,
  `ContinuousLinearMap.fromLpOneUnitBall_strongDual_eq`,
  `ContinuousLinearMap.precomp_fromLpOneUnitBall_eq`: canonical contractive dual maps
  $K \colon \ell_1(B_{Y^*}) \to \ell_\infty(B_{Y^*})^*$ and
  $P_0 \colon \ell_\infty(B_{X^{**}}) \to \ell_\infty(B_X)$, and the dual factorizations
  $Q_{Y^*} = J_Y^* \circ K$ and $Q_X^* = e \circ P_0 \circ J_{X^*}$.
* `ContinuousLinearMap.symmApproxNumber_eq_singularValue_comp`,
  `ContinuousLinearMap.symmApproxNumber_eq_gelfandNumber_comp`: the Carl--Stephani identities
  $\tau_n(T) = a_n(J_F \circ T \circ Q_E) = c_n(T \circ Q_E)$.
* `ContinuousLinearMap.symmApproxNumber_precomp`: unconditional Banach-adjoint symmetry
  $\tau_n(T^*) = \tau_n(T)$.
* `ContinuousLinearMap.isCompactOperator_iff_tendsto_symmApproxNumber`: refined Schauder
  compactness criterion $T \in \mathcal{K}(E, F) \iff \lim_{n \to \infty} \tau_n(T) = 0$.
-/

public section

universe u v w

open scoped NNReal

namespace NormedSpace

section MetricSurjection

variable (𝕜 : Type u) [NontriviallyNormedField 𝕜]
  (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

omit [NormedSpace 𝕜 X] [CompleteSpace X] in
private lemma summable_lpOneUnitBall_norm (ξ : lp (fun _ : Metric.closedBall (0 : X) 1 ↦ 𝕜) 1) :
    Summable fun u : Metric.closedBall (0 : X) 1 ↦ ‖ξ u‖ := by
  have hp1 : (0 : ℝ) < ENNReal.toReal 1 := by norm_num
  simpa [ENNReal.toReal_one, Real.rpow_one] using (lp.hasSum_norm hp1 ξ).summable

private lemma summable_lpOneUnitBall_smul (ξ : lp (fun _ : Metric.closedBall (0 : X) 1 ↦ 𝕜) 1) :
    Summable fun u : Metric.closedBall (0 : X) 1 ↦ ξ u • (u : X) := by
  refine Summable.of_norm_bounded (g := fun u : Metric.closedBall (0 : X) 1 ↦ ‖ξ u‖)
    (summable_lpOneUnitBall_norm 𝕜 X ξ) fun u ↦ ?_
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp u.2)

/-- Canonical metric surjection `Q_X : ℓ₁(B_X, 𝕜) →L[𝕜] X` sending `(ξ_u)_{u ∈ B_X}` to
`∑' u : B_X, ξ_u • u`. -/
noncomputable def fromLpOneUnitBall :
    lp (fun _ : Metric.closedBall (0 : X) 1 ↦ 𝕜) 1 →L[𝕜] X :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ∑' u : Metric.closedBall (0 : X) 1, ξ u • (u : X)
      map_add' := fun ξ η ↦ by
        have heq : (fun u : Metric.closedBall (0 : X) 1 ↦ (ξ + η) u • (u : X)) =
            fun u ↦ ξ u • (u : X) + η u • (u : X) := by ext u; simp [add_smul]
        rw [heq, (summable_lpOneUnitBall_smul 𝕜 X ξ).tsum_add (summable_lpOneUnitBall_smul 𝕜 X η)]
      map_smul' := fun c ξ ↦ by
        have heq : (fun u : Metric.closedBall (0 : X) 1 ↦ (c • ξ) u • (u : X)) =
            fun u ↦ c • (ξ u • (u : X)) := by ext u; simp [mul_smul]
        rw [heq, RingHom.id_apply, (summable_lpOneUnitBall_smul 𝕜 X ξ).tsum_const_smul c] }
    1 fun ξ ↦ by
      have hp1 : (0 : ℝ) < ENNReal.toReal 1 := by norm_num
      have hnorm_sum : (∑' u : Metric.closedBall (0 : X) 1, ‖ξ u‖) = ‖ξ‖ := by
        rw [lp.norm_eq_tsum_rpow hp1]
        simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
      rw [one_mul]
      refine le_of_tendsto' (summable_lpOneUnitBall_smul 𝕜 X ξ).hasSum.norm fun s ↦ ?_
      calc ‖∑ u ∈ s, ξ u • (u : X)‖ ≤ ∑ u ∈ s, ‖ξ u • (u : X)‖ := norm_sum_le s _
        _ ≤ ∑ u ∈ s, ‖ξ u‖ := Finset.sum_le_sum fun u _ ↦ by
            rw [norm_smul]
            exact mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp u.2)
        _ ≤ ∑' u : Metric.closedBall (0 : X) 1, ‖ξ u‖ :=
            (summable_lpOneUnitBall_norm 𝕜 X ξ).sum_le_tsum s fun _ _ ↦ norm_nonneg _
        _ = ‖ξ‖ := hnorm_sum

/-- Evaluation formula for `NormedSpace.fromLpOneUnitBall`. -/
theorem fromLpOneUnitBall_apply (ξ : lp (fun _ : Metric.closedBall (0 : X) 1 ↦ 𝕜) 1) :
    fromLpOneUnitBall 𝕜 X ξ = ∑' u : Metric.closedBall (0 : X) 1, ξ u • (u : X) :=
  (rfl)

/-- `NormedSpace.fromLpOneUnitBall` maps the basis vector at `u ∈ B_X` to `c • u`. -/
@[simp]
theorem fromLpOneUnitBall_single [DecidableEq (Metric.closedBall (0 : X) 1)]
    (u : Metric.closedBall (0 : X) 1) (c : 𝕜) :
    fromLpOneUnitBall 𝕜 X
      (lp.single (E := fun _ : Metric.closedBall (0 : X) 1 ↦ 𝕜) 1 u c) = c • (u : X) := by
  rw [fromLpOneUnitBall_apply, tsum_eq_single u]
  · simp [lp.single_apply]
  · intro v hvu
    simp [lp.single_apply, hvu]

/-- Operator norm bound `‖Q_X‖ ≤ 1` for `NormedSpace.fromLpOneUnitBall`. -/
theorem norm_fromLpOneUnitBall_le : ‖fromLpOneUnitBall 𝕜 X‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Surjectivity onto the closed unit ball: `B_X ⊆ Q_X(B_{ℓ₁(B_X)})`. -/
theorem closedBall_subset_image_fromLpOneUnitBall :
    Metric.closedBall (0 : X) 1 ⊆ fromLpOneUnitBall 𝕜 X '' Metric.closedBall 0 1 := by
  classical
  intro x hx
  refine ⟨lp.single (E := fun _ : Metric.closedBall (0 : X) 1 ↦ 𝕜) 1 ⟨x, hx⟩ 1, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    simp [lp.norm_single]
  · rw [fromLpOneUnitBall_single, one_smul]

end MetricSurjection

end NormedSpace

namespace ContinuousLinearMap

section SymmApprox

variable {𝕜 : Type u} [RCLike 𝕜]
  {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- The `n`-th symmetrized approximation number `τₙ(T) = δₙ(J_F ∘ T)` of a bounded linear
operator `T : E →L[𝕜] F`, defined via the canonical isometric embedding
`J_F : F →ₗᵢ[𝕜] ℓ_∞(B_{F^*}, 𝕜)`. -/
noncomputable def symmApproxNumber (T : E →L[𝕜] F) (n : ℕ) : ℝ≥0 :=
  ((PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 F).toContinuousLinearMap ∘L T).kolmogorovNumber n

/-- Definitional formula for `ContinuousLinearMap.symmApproxNumber`. -/
theorem symmApproxNumber_def (T : E →L[𝕜] F) (n : ℕ) :
    T.symmApproxNumber n =
      ((PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 F).toContinuousLinearMap ∘L
        T).kolmogorovNumber n :=
  (rfl)

/-- Every symmetrized approximation number satisfies `τₙ(T) ≤ ‖T‖₊`. -/
theorem symmApproxNumber_le_nnnorm (T : E →L[𝕜] F) (n : ℕ) :
    T.symmApproxNumber n ≤ ‖T‖₊ := by
  have hJF : ‖(PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 F).toContinuousLinearMap‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    exact (PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 F).norm_toContinuousLinearMap_le
  exact (kolmogorovNumber_le_nnnorm _ n).trans
    ((opNNNorm_comp_le _ _).trans (mul_le_of_le_one_left (bot_le : 0 ≤ ‖T‖₊) hJF))

/-- Symmetrized approximation numbers are antitone in the index `n`. -/
theorem antitone_symmApproxNumber (T : E →L[𝕜] F) : Antitone T.symmApproxNumber :=
  fun _ _ hmn ↦ antitone_kolmogorovNumber _ hmn

/-- The zeroth symmetrized approximation number is the operator norm `‖T‖₊`. -/
@[simp, grind =]
theorem symmApproxNumber_zero (T : E →L[𝕜] F) : T.symmApproxNumber 0 = ‖T‖₊ := by
  rw [symmApproxNumber_def, kolmogorovNumber_zero]
  ext
  exact (PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 F).norm_toContinuousLinearMap_comp

/-- Symmetrized approximation numbers of the zero operator vanish. -/
@[simp, grind =]
theorem zero_symmApproxNumber (n : ℕ) : (0 : E →L[𝕜] F).symmApproxNumber n = 0 := by
  simp [symmApproxNumber_def]

/-- Subadditivity `τ_{m + n}(S + T) ≤ τ_m(S) + τ_n(T)` for symmetrized approximation numbers. -/
theorem symmApproxNumber_add_index_le (S T : E →L[𝕜] F) (m n : ℕ) :
    (S + T).symmApproxNumber (m + n) ≤ S.symmApproxNumber m + T.symmApproxNumber n := by
  rw [symmApproxNumber_def, comp_add]
  exact kolmogorovNumber_add_index_le _ _ m n

/-- Two-sided ideal inequality `τₙ(B ∘ T ∘ A) ≤ ‖B‖₊ * τₙ(T) * ‖A‖₊`. -/
theorem symmApproxNumber_comp_comp_le (B : F →L[𝕜] G) (T : E →L[𝕜] F) (A : H →L[𝕜] E) (n : ℕ) :
    (B ∘L T ∘L A).symmApproxNumber n ≤ ‖B‖₊ * T.symmApproxNumber n * ‖A‖₊ := by
  let JF := PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 F
  let JG := PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 G
  obtain ⟨Btilde, hBext, hBnorm⟩ :=
    (PaperLib.NormedSpace.isLambdaInjective_lp_infty 𝕜
      (Metric.closedBall (0 : StrongDual 𝕜 G) 1)).exists_extension_of_linearIsometry
      JF (JG.toContinuousLinearMap.comp B)
  have hcomp : JG.toContinuousLinearMap ∘L (B ∘L T ∘L A) =
      Btilde ∘L (JF.toContinuousLinearMap ∘L T) ∘L A := by
    ext x i
    change (JG (B (T (A x)))) i = (Btilde (JF (T (A x)))) i
    rw [hBext (T (A x))]
    rfl
  rw [symmApproxNumber_def, hcomp]
  have hBtilde : ‖Btilde‖₊ ≤ ‖B‖₊ := by
    have h1 : ‖JG.toContinuousLinearMap.comp B‖ ≤ ‖B‖ := by
      refine opNorm_le_bound _ (norm_nonneg B) fun y ↦ ?_
      simpa [JG] using B.le_opNorm y
    have h2 : ‖Btilde‖ ≤ 1 * ‖B‖ := hBnorm.trans (mul_le_mul_of_nonneg_left h1 zero_le_one)
    rw [one_mul] at h2
    exact_mod_cast h2
  calc (Btilde ∘L (JF.toContinuousLinearMap ∘L T) ∘L A).kolmogorovNumber n
      ≤ ‖Btilde‖₊ * (JF.toContinuousLinearMap ∘L T).kolmogorovNumber n * ‖A‖₊ :=
        kolmogorovNumber_comp_comp_le Btilde (JF.toContinuousLinearMap ∘L T) A n
    _ ≤ ‖B‖₊ * (JF.toContinuousLinearMap ∘L T).kolmogorovNumber n * ‖A‖₊ := by
        gcongr

/-- Rank at most `n` forces `τₙ(T) = 0`. -/
theorem symmApproxNumber_eq_zero_of_rank_le {T : E →L[𝕜] F} {n : ℕ} (hT : T.rank ≤ n) :
    T.symmApproxNumber n = 0 := by
  rw [symmApproxNumber_def]
  have hfin : FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) :=
    Module.rank_lt_aleph0_iff.mp (hT.trans_lt Cardinal.natCast_lt_aleph0)
  let JF := PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 F
  have hcomp_range : LinearMap.range (JF.toContinuousLinearMap ∘L T).toLinearMap =
      Submodule.map JF.toLinearMap (LinearMap.range T.toLinearMap) :=
    LinearMap.range_comp _ _
  have hrank_le : (JF.toContinuousLinearMap ∘L T).rank ≤ n := by
    rw [LinearMap.rank, hcomp_range]
    have h1 := Submodule.finrank_map_le JF.toLinearMap (LinearMap.range T.toLinearMap)
    have h2 : Module.finrank 𝕜 (LinearMap.range T.toLinearMap) ≤ n := by
      exact_mod_cast (Module.finrank_eq_rank 𝕜 _).trans_le hT
    rw [← Module.finrank_eq_rank]
    exact_mod_cast h1.trans h2
  exact kolmogorovNumber_eq_zero_of_rank_le hrank_le

/-- Identity normalization for `ContinuousLinearMap.symmApproxNumber`. -/
theorem symmApproxNumber_id (n : ℕ) :
    (ContinuousLinearMap.id 𝕜 E).symmApproxNumber n =
      if (n : Cardinal) < Module.rank 𝕜 E then 1 else 0 := by
  let JE := PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 E
  have hcomp : JE.toContinuousLinearMap ∘L ContinuousLinearMap.id 𝕜 E =
      JE.toContinuousLinearMap := by ext x; rfl
  rw [symmApproxNumber_def, hcomp]
  have hbern : JE.toContinuousLinearMap.bernsteinNumber n =
      if (n : Cardinal) < Module.rank 𝕜 E then 1 else 0 := by
    have heq : JE.toContinuousLinearMap.bernsteinNumber n =
        (ContinuousLinearMap.id 𝕜 E).bernsteinNumber n := by
      refine le_antisymm ?_ ?_
      · rw [bernsteinNumber_le_iff]
        intro V hV r hr
        exact le_bernsteinNumber_of_rank_eq _ hV fun x hx ↦ by simpa [JE] using hr x hx
      · rw [bernsteinNumber_le_iff]
        intro V hV r hr
        exact le_bernsteinNumber_of_rank_eq _ hV fun x hx ↦ by simpa [JE] using hr x hx
    rw [heq]
    split_ifs with hn
    · exact ContinuousLinearMap.bernsteinNumber_id hn
    · exact bernsteinNumber_eq_zero_of_rank_domain_le _ (le_of_not_gt hn)
  have hgelf : JE.toContinuousLinearMap.singularValue n =
      if (n : Cardinal) < Module.rank 𝕜 E then 1 else 0 := by
    rw [singularValue_eq_gelfandNumber_lp_infty JE.toContinuousLinearMap n, ← hcomp,
      gelfandNumber_linearIsometry_comp JE (ContinuousLinearMap.id 𝕜 E) n]
    split_ifs with hn
    · exact gelfandNumber_id hn
    · exact gelfandNumber_eq_zero_of_rank_le ((LinearMap.rank_le_domain _).trans (le_of_not_gt hn))
  have hle1 := JE.toContinuousLinearMap.bernsteinNumber_le_kolmogorovNumber n
  have hle2 := JE.toContinuousLinearMap.kolmogorovNumber_le_singularValue n
  rw [hbern] at hle1
  rw [hgelf] at hle2
  exact le_antisymm hle2 hle1

/-- The Pietsch `s`-number family of symmetrized approximation numbers. -/
noncomputable def symmApproxSNumberFamily : TauCeti.SNumbers.SNumberFamily 𝕜 :=
  fun T n ↦ T.symmApproxNumber n

/-- Symmetrized approximation numbers form a strict Pietsch `s`-number sequence. -/
theorem isStrictSNumberSequence_symmApprox :
    TauCeti.SNumbers.IsStrictSNumberSequence (symmApproxSNumberFamily (𝕜 := 𝕜)) :=
  TauCeti.SNumbers.IsStrictSNumberSequence.of_normalize_of_lt_rank
    (fun T ↦ T.symmApproxNumber_zero)
    (fun T ↦ T.antitone_symmApproxNumber)
    (fun S T n ↦ by
      simpa [symmApproxSNumberFamily, symmApproxNumber_zero] using
        S.symmApproxNumber_add_index_le T n 0)
    (fun B T A n ↦ symmApproxNumber_comp_comp_le B T A n)
    (fun hT ↦ symmApproxNumber_eq_zero_of_rank_le hT)
    (fun n hX ↦ by
      change (ContinuousLinearMap.id 𝕜 _).symmApproxNumber n = 1
      rw [symmApproxNumber_id, ite_eq_left_iff]
      intro hnot
      exact False.elim (hnot hX))

end SymmApprox

section DualHelpers

variable {𝕜 : Type u} [RCLike 𝕜]

private lemma lpOne_summable_norm {I : Type*} (η : lp (fun _ : I ↦ 𝕜) 1) :
    Summable fun i : I ↦ ‖η i‖ := by
  have hp1 : (0 : ℝ) < ENNReal.toReal 1 := by norm_num
  simpa [ENNReal.toReal_one, Real.rpow_one] using (lp.hasSum_norm hp1 η).summable

private lemma lpOne_tsum_norm {I : Type*} (η : lp (fun _ : I ↦ 𝕜) 1) :
    (∑' i : I, ‖η i‖) = ‖η‖ := by
  have hp1 : (0 : ℝ) < ENNReal.toReal 1 := by norm_num
  rw [lp.norm_eq_tsum_rpow hp1]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]

private lemma lpOne_mul_lpInfty_summable {I : Type*} (η : lp (fun _ : I ↦ 𝕜) 1)
    (φ : lp (fun _ : I ↦ 𝕜) ⊤) : Summable fun f : I ↦ η f * φ f :=
  Summable.of_norm_bounded ((lpOne_summable_norm η).mul_right ‖φ‖) fun f ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm ENNReal.top_ne_zero φ f) (norm_nonneg _)

private lemma lpOneEvalAt_bound {I : Type*} (η : lp (fun _ : I ↦ 𝕜) 1)
    (φ : lp (fun _ : I ↦ 𝕜) ⊤) :
    ‖∑' f : I, η f * φ f‖ ≤ ‖η‖ * ‖φ‖ := by
  refine le_of_tendsto' (lpOne_mul_lpInfty_summable η φ).hasSum.norm fun s ↦ ?_
  calc ‖∑ f ∈ s, η f * φ f‖ ≤ ∑ f ∈ s, ‖η f * φ f‖ := norm_sum_le s _
    _ ≤ ∑ f ∈ s, ‖η f‖ * ‖φ‖ := Finset.sum_le_sum fun f _ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (lp.norm_apply_le_norm ENNReal.top_ne_zero φ f) (norm_nonneg _)
    _ = (∑ f ∈ s, ‖η f‖) * ‖φ‖ := (Finset.sum_mul s _ ‖φ‖).symm
    _ ≤ (∑' f, ‖η f‖) * ‖φ‖ :=
        mul_le_mul_of_nonneg_right
          ((lpOne_summable_norm η).sum_le_tsum s fun _ _ ↦ norm_nonneg _)
          (norm_nonneg φ)
    _ = ‖η‖ * ‖φ‖ := by rw [lpOne_tsum_norm η]

private noncomputable def lpOneEvalAt {I : Type*} (η : lp (fun _ : I ↦ 𝕜) 1) :
    StrongDual 𝕜 (lp (fun _ : I ↦ 𝕜) ⊤) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ∑' f : I, η f * φ f
      map_add' := fun φ ψ ↦ by
        have heq : (fun f : I ↦ η f * (φ + ψ) f) = fun f ↦ η f * φ f + η f * ψ f := by
          ext f; simp [mul_add]
        rw [heq, (lpOne_mul_lpInfty_summable η φ).tsum_add (lpOne_mul_lpInfty_summable η ψ)]
      map_smul' := fun c φ ↦ by
        have heq : (fun f : I ↦ η f * (c • φ) f) = fun f ↦ c * (η f * φ f) := by
          ext f; simp [smul_eq_mul]; ring
        change ∑' f, η f * (c • φ) f = c * ∑' f, η f * φ f
        rw [heq, (lpOne_mul_lpInfty_summable η φ).tsum_mul_left c] }
    ‖η‖ (lpOneEvalAt_bound η)

/-- Canonical contractive evaluation map
`K : ℓ₁(B_{X*}, 𝕜) →L[𝕜] StrongDual 𝕜 (ℓ_∞(B_{X*}, 𝕜))`. -/
noncomputable def lpOneUnitBallToDualLpInfty (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 X) 1 ↦ 𝕜) 1 →L[𝕜]
      StrongDual 𝕜 (lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 X) 1 ↦ 𝕜) ⊤) :=
  LinearMap.mkContinuous
    { toFun := lpOneEvalAt
      map_add' := fun η₁ η₂ ↦ by
        ext φ
        have heq : (fun f ↦ (η₁ + η₂) f * φ f) = fun f ↦ η₁ f * φ f + η₂ f * φ f := by
          ext f; simp [add_mul]
        change ∑' f, (η₁ + η₂) f * φ f = (∑' f, η₁ f * φ f) + (∑' f, η₂ f * φ f)
        rw [heq, (lpOne_mul_lpInfty_summable η₁ φ).tsum_add (lpOne_mul_lpInfty_summable η₂ φ)]
      map_smul' := fun c η ↦ by
        ext φ
        have heq : (fun f ↦ (c • η) f * φ f) = fun f ↦ c * (η f * φ f) := by
          ext f; simp [smul_eq_mul, mul_assoc]
        change ∑' f, (c • η) f * φ f = c * ∑' f, η f * φ f
        rw [heq, (lpOne_mul_lpInfty_summable η φ).tsum_mul_left c] }
    1 fun η ↦ by
      rw [one_mul]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg η) (lpOneEvalAt_bound η)

/-- Coordinate evaluation formula for `ContinuousLinearMap.lpOneUnitBallToDualLpInfty`. -/
@[simp]
theorem lpOneUnitBallToDualLpInfty_apply {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (η : lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 X) 1 ↦ 𝕜) 1)
    (φ : lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 X) 1 ↦ 𝕜) ⊤) :
    lpOneUnitBallToDualLpInfty (𝕜 := 𝕜) X η φ = ∑' f, η f * φ f :=
  (rfl)

/-- The canonical map `ContinuousLinearMap.lpOneUnitBallToDualLpInfty` is contractive
(`‖K‖₊ ≤ 1`). -/
theorem nnnorm_lpOneUnitBallToDualLpInfty_le (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : ‖lpOneUnitBallToDualLpInfty (𝕜 := 𝕜) X‖₊ ≤ 1 := by
  exact_mod_cast LinearMap.mkContinuous_norm_le _ zero_le_one fun η ↦ by
    rw [one_mul]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg η) (lpOneEvalAt_bound η)

private lemma mem_closedBall_doubleDual {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : Metric.closedBall (0 : X) 1) :
    NormedSpace.inclusionInDoubleDual 𝕜 X x.1 ∈
      Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖NormedSpace.inclusionInDoubleDual 𝕜 X x.1‖ = ‖x.1‖ :=
    (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)).norm_map x.1
  rw [hnorm]
  exact mem_closedBall_zero_iff.mp x.2

private lemma restrictLpInftyDoubleDual_memℓp {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X]
    (ψ : lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 ↦ 𝕜) ⊤) :
    Memℓp (fun x : Metric.closedBall (0 : X) 1 ↦
      ψ ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x.1, mem_closedBall_doubleDual x⟩) ⊤ :=
  memℓp_infty ⟨‖ψ‖, by
    rintro _ ⟨x, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero ψ _⟩

private noncomputable def restrictLpInftyDoubleDualFun {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X]
    (ψ : lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 ↦ 𝕜) ⊤) :
    lp (fun _ : Metric.closedBall (0 : X) 1 ↦ 𝕜) ⊤ :=
  ⟨fun x : Metric.closedBall (0 : X) 1 ↦
    ψ ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x.1, mem_closedBall_doubleDual x⟩,
    restrictLpInftyDoubleDual_memℓp ψ⟩

private lemma restrictLpInftyDoubleDual_bound {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X]
    (ψ : lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 ↦ 𝕜) ⊤) :
    ‖restrictLpInftyDoubleDualFun (𝕜 := 𝕜) ψ‖ ≤ 1 * ‖ψ‖ := by
  rw [one_mul]
  refine lp.norm_le_of_forall_le (norm_nonneg ψ) fun x ↦ ?_
  change ‖ψ ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x.1, mem_closedBall_doubleDual x⟩‖ ≤ ‖ψ‖
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero ψ _

/-- Canonical restriction contraction `P₀ : ℓ_∞(B_{X**}, 𝕜) →L[𝕜] ℓ_∞(B_X, 𝕜)` pulling back
along `NormedSpace.inclusionInDoubleDual`. -/
noncomputable def restrictLpInftyDoubleDual (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 ↦ 𝕜) ⊤ →L[𝕜]
      lp (fun _ : Metric.closedBall (0 : X) 1 ↦ 𝕜) ⊤ :=
  LinearMap.mkContinuous
    { toFun := restrictLpInftyDoubleDualFun
      map_add' := fun ψ₁ ψ₂ ↦ lp.ext (funext fun x ↦ by
        change (ψ₁ + ψ₂) _ = ψ₁ _ + ψ₂ _
        simp)
      map_smul' := fun c ψ ↦ lp.ext (funext fun x ↦ by
        change (c • ψ) _ = c • ψ _
        simp) }
    1 (restrictLpInftyDoubleDual_bound (𝕜 := 𝕜))

/-- Coordinate evaluation formula for `ContinuousLinearMap.restrictLpInftyDoubleDual`. -/
@[simp]
theorem restrictLpInftyDoubleDual_apply {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (ψ : lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 ↦ 𝕜) ⊤)
    (x : Metric.closedBall (0 : X) 1) :
    restrictLpInftyDoubleDual (𝕜 := 𝕜) X ψ x =
      ψ ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x.1, mem_closedBall_zero_iff.mpr <|
        ((NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)).norm_map x.1).le.trans
          (mem_closedBall_zero_iff.mp x.2)⟩ :=
  (rfl)

/-- The canonical restriction map `ContinuousLinearMap.restrictLpInftyDoubleDual` is contractive
(`‖P₀‖₊ ≤ 1`). -/
theorem nnnorm_restrictLpInftyDoubleDual_le (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : ‖restrictLpInftyDoubleDual (𝕜 := 𝕜) X‖₊ ≤ 1 := by
  exact_mod_cast LinearMap.mkContinuous_norm_le _ zero_le_one
    (restrictLpInftyDoubleDual_bound (𝕜 := 𝕜))

/-- Canonical dual factorization `Q_{Y*} = J_Y^* ∘ K` for the canonical `ℓ₁` metric surjection
onto `StrongDual 𝕜 Y`. -/
theorem fromLpOneUnitBall_strongDual_eq (Y : Type v) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    NormedSpace.fromLpOneUnitBall 𝕜 (StrongDual 𝕜 Y) =
      (precomp 𝕜 (PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 Y).toContinuousLinearMap).comp
        (lpOneUnitBallToDualLpInfty (𝕜 := 𝕜) Y) := by
  ext η y
  have hsum := (NormedSpace.summable_lpOneUnitBall_smul 𝕜 (StrongDual 𝕜 Y) η).hasSum
  have hL := (hsum.map (ContinuousLinearMap.apply 𝕜 𝕜 y)
    (ContinuousLinearMap.apply 𝕜 𝕜 y).continuous).tsum_eq
  change (NormedSpace.fromLpOneUnitBall 𝕜 (StrongDual 𝕜 Y) η) y =
    ∑' f : Metric.closedBall (0 : StrongDual 𝕜 Y) 1,
      η f * PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 Y y f
  rw [NormedSpace.fromLpOneUnitBall_apply]
  change (ContinuousLinearMap.apply 𝕜 𝕜 y)
      (∑' u : Metric.closedBall (0 : StrongDual 𝕜 Y) 1, η u • (u : StrongDual 𝕜 Y)) =
    ∑' f : Metric.closedBall (0 : StrongDual 𝕜 Y) 1,
      η f * PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 Y y f
  rw [← hL]
  congr 1 with f
  simp [PaperLib.NormedSpace.toLpInftyUnitBall_apply, smul_eq_mul]

/-- Canonical dual factorization `Q_X^* = e ∘ P₀ ∘ J_{X*}` identifying the Banach adjoint of
`NormedSpace.fromLpOneUnitBall 𝕜 X` via `lp.dualEquiv`, `restrictLpInftyDoubleDual`, and
`toLpInftyUnitBall`. -/
theorem precomp_fromLpOneUnitBall_eq (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] :
    (precomp 𝕜 (NormedSpace.fromLpOneUnitBall 𝕜 X) :
        StrongDual 𝕜 X →L[𝕜]
          StrongDual 𝕜 (lp (fun _ : Metric.closedBall (0 : X) 1 ↦ 𝕜) 1)) =
      ((lp.dualEquiv 𝕜 (Metric.closedBall (0 : X) 1) ⊤ 1
          ENNReal.one_ne_top).toLinearIsometry.toContinuousLinearMap.comp
        (restrictLpInftyDoubleDual (𝕜 := 𝕜) X)).comp
        (PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 (StrongDual 𝕜 X)).toContinuousLinearMap := by
  ext f ξ
  change f (NormedSpace.fromLpOneUnitBall 𝕜 X ξ) =
    lp.dualEquiv 𝕜 (Metric.closedBall (0 : X) 1) ⊤ 1 ENNReal.one_ne_top
      (restrictLpInftyDoubleDual (𝕜 := 𝕜) X
        (PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 (StrongDual 𝕜 X) f)) ξ
  rw [lp.dualEquiv_apply, NormedSpace.fromLpOneUnitBall_apply]
  have hsum := (NormedSpace.summable_lpOneUnitBall_smul 𝕜 X ξ).hasSum
  have hL := (hsum.map f f.continuous).tsum_eq
  rw [← hL]
  congr 1 with u
  change f (ξ u • (u : X)) =
    PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 (StrongDual 𝕜 X) f
      ⟨NormedSpace.inclusionInDoubleDual 𝕜 X u.1, mem_closedBall_doubleDual u⟩ * ξ u
  simp [PaperLib.NormedSpace.toLpInftyUnitBall_apply, smul_eq_mul, mul_comm]

end DualHelpers

section CarlStephaniIdentities

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- **Carl--Stephani §2.5.** For a Banach space `E` and a normed space `F`,
`τₙ(T) = aₙ(J_F ∘ T ∘ Q_E)`. -/
theorem symmApproxNumber_eq_singularValue_comp (T : E →L[𝕜] F) (n : ℕ) :
    T.symmApproxNumber n =
      ((PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 F).toContinuousLinearMap ∘L T ∘L
        NormedSpace.fromLpOneUnitBall 𝕜 E).singularValue n := by
  rw [singularValue_eq_kolmogorovNumber_lp_one]
  have hQnorm : ‖NormedSpace.fromLpOneUnitBall 𝕜 E‖₊ ≤ 1 := by
    exact_mod_cast NormedSpace.norm_fromLpOneUnitBall_le 𝕜 E
  rw [← comp_assoc]
  exact (kolmogorovNumber_comp_of_closedBall_subset_image hQnorm
    (NormedSpace.closedBall_subset_image_fromLpOneUnitBall 𝕜 E)
    ((PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 F).toContinuousLinearMap ∘L T) n).symm

omit [CompleteSpace F] in
/-- **Carl--Stephani §2.5.** For a Banach space `E` and a normed space `F`,
`τₙ(T) = cₙ(T ∘ Q_E)`. -/
theorem symmApproxNumber_eq_gelfandNumber_comp (T : E →L[𝕜] F) (n : ℕ) :
    T.symmApproxNumber n = (T ∘L NormedSpace.fromLpOneUnitBall 𝕜 E).gelfandNumber n := by
  rw [symmApproxNumber_eq_singularValue_comp, singularValue_eq_gelfandNumber_lp_infty]
  rw [← comp_assoc]
  exact gelfandNumber_linearIsometry_comp (PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 F)
    (T ∘L NormedSpace.fromLpOneUnitBall 𝕜 E) n

omit [CompleteSpace F] in
/-- **Carl--Stephani p. 84.** Symmetrized approximation numbers are invariant under Banach
adjoint: `τₙ(T^*) = τₙ(T)` for every bounded linear operator `T : E →L[𝕜] F`. -/
theorem symmApproxNumber_precomp (T : E →L[𝕜] F) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).symmApproxNumber n =
      T.symmApproxNumber n := by
  let JF := PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 F
  let JEstar := PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 (StrongDual 𝕜 E)
  let QE := NormedSpace.fromLpOneUnitBall 𝕜 E
  let K := lpOneUnitBallToDualLpInfty (𝕜 := 𝕜) F
  let eE := (lp.dualEquiv 𝕜 (Metric.closedBall (0 : E) 1) ⊤ 1
    ENNReal.one_ne_top).toLinearIsometry.toContinuousLinearMap
  let P0 := eE.comp (restrictLpInftyDoubleDual (𝕜 := 𝕜) E)
  let Tstar : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E := precomp 𝕜 T
  let JFT : E →L[𝕜] lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 F) 1 ↦ 𝕜) ⊤ :=
    JF.toContinuousLinearMap ∘L T
  let JFTstar :
      StrongDual 𝕜 (lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 F) 1 ↦ 𝕜) ⊤) →L[𝕜]
        StrongDual 𝕜 E :=
    precomp 𝕜 JFT
  have hKnorm : ‖K‖₊ ≤ 1 := nnnorm_lpOneUnitBallToDualLpInfty_le (𝕜 := 𝕜) F
  have heEnorm : ‖eE‖₊ ≤ 1 := by
    exact_mod_cast (lp.dualEquiv 𝕜 (Metric.closedBall (0 : E) 1) ⊤ 1
      ENNReal.one_ne_top).toLinearIsometry.norm_toContinuousLinearMap_le
  have hP0norm : ‖P0‖₊ ≤ 1 := by
    refine (opNNNorm_comp_le _ _).trans ?_
    simpa only [mul_one] using
      mul_le_mul' heEnorm (nnnorm_restrictLpInftyDoubleDual_le (𝕜 := 𝕜) E)
  refine le_antisymm ?_ ?_
  · have h1 : (JFTstar ∘L K).gelfandNumber n ≤ JFTstar.gelfandNumber n * ‖K‖₊ :=
      gelfandNumber_comp_le_right JFTstar K n
    have h2 : JFTstar.gelfandNumber n ≤ JFT.kolmogorovNumber n :=
      JFT.gelfandNumber_precomp_le_kolmogorovNumber n
    have h3 : (JFTstar ∘L K).gelfandNumber n ≤ T.symmApproxNumber n :=
      h1.trans ((mul_le_mul' h2 hKnorm).trans_eq (by rw [mul_one, T.symmApproxNumber_def]))
    have hfac : Tstar ∘L NormedSpace.fromLpOneUnitBall 𝕜 (StrongDual 𝕜 F) = JFTstar ∘L K := by
      rw [fromLpOneUnitBall_strongDual_eq F]
      ext η x
      rfl
    rw [Tstar.symmApproxNumber_eq_gelfandNumber_comp n, hfac]
    exact h3
  · let JTstar :
        StrongDual 𝕜 F →L[𝕜]
          lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 E)) 1 ↦ 𝕜) ⊤ :=
      JEstar.toContinuousLinearMap ∘L Tstar
    have h1 : (P0 ∘L JTstar).kolmogorovNumber n ≤ ‖P0‖₊ * JTstar.kolmogorovNumber n :=
      kolmogorovNumber_comp_le_left P0 JTstar n
    have h2 : (P0 ∘L JTstar).kolmogorovNumber n ≤ Tstar.symmApproxNumber n :=
      h1.trans ((mul_le_mul' hP0norm (le_rfl : JTstar.kolmogorovNumber n ≤ _)).trans_eq
        (one_mul _))
    rw [T.symmApproxNumber_eq_gelfandNumber_comp n, ← (T ∘L QE).kolmogorovNumber_precomp n]
    have hpre : (precomp 𝕜 (T ∘L QE) :
        StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 (lp (fun _ : Metric.closedBall (0 : E) 1 ↦ 𝕜) 1)) =
        P0 ∘L JTstar := by
      rw [show (precomp 𝕜 (T ∘L QE) :
          StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 (lp (fun _ : Metric.closedBall (0 : E) 1 ↦ 𝕜) 1)) =
          (precomp 𝕜 QE) ∘L Tstar from by ext f ξ; rfl,
        precomp_fromLpOneUnitBall_eq E]
      rfl
    rw [hpre]
    exact h2

omit [CompleteSpace E] in
/-- **Refined version of Schauder's theorem (Carl--Stephani p. 84).** A bounded linear operator
`T : E →L[𝕜] F` from a normed space `E` to a Banach space `F` (`[RCLike 𝕜]`) is compact if and
only if `lim_{n → ∞} τₙ(T) = 0`. -/
theorem isCompactOperator_iff_tendsto_symmApproxNumber (T : E →L[𝕜] F) :
    IsCompactOperator T ↔
      Filter.Tendsto (fun n ↦ (T.symmApproxNumber n : ℝ)) Filter.atTop (nhds 0) := by
  let JF := PaperLib.NormedSpace.toLpInftyUnitBall 𝕜 F
  have hcomp_iff : IsCompactOperator T ↔ IsCompactOperator (JF.toContinuousLinearMap ∘L T) := by
    change IsCompactOperator T.toLinearMap ↔
      IsCompactOperator (JF.toContinuousLinearMap ∘L T).toLinearMap
    have hsub : (JF.toContinuousLinearMap ∘L T).toLinearMap '' Metric.ball 0 1 =
        JF '' (T.toLinearMap '' Metric.ball 0 1) := by
      ext z; simp [JF]
    rw [isCompactOperator_iff_isCompact_closure_image_ball T.toLinearMap zero_lt_one,
      isCompactOperator_iff_isCompact_closure_image_ball
        (JF.toContinuousLinearMap ∘L T).toLinearMap zero_lt_one,
      hsub, JF.isometry.isClosedEmbedding.closure_image_eq,
      ← JF.isometry.isClosedEmbedding.isCompact_iff]
  rw [hcomp_iff]
  rw [isCompactOperator_iff_forall_exists_finiteDimensional_quotient
    (JF.toContinuousLinearMap ∘L T)]
  constructor
  · intro hJT
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨G, hGfd, hGnorm⟩ := hJT ε hε
    refine ⟨Module.finrank 𝕜 G, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
    have hGrank : Module.rank 𝕜 G ≤ n := by
      rw [← Module.finrank_eq_rank]
      exact_mod_cast hn
    have hle : ((JF.toContinuousLinearMap ∘L T).kolmogorovNumber n : ℝ) ≤ ‖G.mkQL ∘L
        (JF.toContinuousLinearMap ∘L T)‖ := by
      exact_mod_cast (JF.toContinuousLinearMap ∘L T).kolmogorovNumber_le hGrank
    exact hle.trans_lt hGnorm
  · intro ht ε hε
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht (ε / 2) (half_pos hε)
    have hN' : ((JF.toContinuousLinearMap ∘L T).kolmogorovNumber N : ℝ) < ε / 2 := by
      have h1 := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at h1
    have hN'' : (JF.toContinuousLinearMap ∘L T).kolmogorovNumber N < ⟨ε / 2, (half_pos hε).le⟩ := by
      exact_mod_cast hN'
    obtain ⟨G, hGrank, hGnorm⟩ :=
      (JF.toContinuousLinearMap ∘L T).exists_nnnorm_mkQL_comp_lt_of_kolmogorovNumber_lt hN''
    have hGfd : FiniteDimensional 𝕜 G :=
      Module.rank_lt_aleph0_iff.mp (hGrank.trans_lt Cardinal.natCast_lt_aleph0)
    have hGnorm' : ‖G.mkQL ∘L (JF.toContinuousLinearMap ∘L T)‖ < ε / 2 := by exact_mod_cast hGnorm
    exact ⟨G, hGfd, hGnorm'.trans (half_lt_self hε)⟩

end CarlStephaniIdentities

end ContinuousLinearMap
