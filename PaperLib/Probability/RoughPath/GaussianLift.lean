module

public import PaperLib.Probability.RoughPath.GaussianAreaMoments
public import PaperLib.Probability.RoughPath.GaussianModification

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import TauCeti.Topology.MetricSpace.Holder

/-!
# Gaussian Geometric Rough Path Lifts: Uniqueness, Orthogonal Equivariance, and fBM Realization

Establishes uniform almost-sure $p$-rough path membership, pathwise almost-sure uniqueness on
$[0, \infty)^2$, orthogonal invariance and matrix-conjugation equivariance for isotropic Gaussian
rough processes, and the realization of $d$-dimensional fractional Brownian motion with its
canonical Coutin–Qian / Friz–Victoir geometric rough path lift under standard Lean axioms.

## Main declarations

* `RoughPath.IsGaussianRoughPathLift.ae_forall_isPRoughPathOn`,
  `RoughPath.IsGaussianRoughPathLift.ae_eq_on_nonneg`.
* `RoughPath.IsGaussianRoughProcess.mulVec_orthogonal`,
  `RoughPath.IsGaussianRoughPathLift.mulVec_orthogonal`.
* `RoughPath.isGaussianRoughProcess_fbm`, `RoughPath.exists_fbmGeometricRoughPathLift`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

namespace RoughPath

/-! ### Pathwise uniqueness and uniform regularity of Gaussian rough path lifts -/

section LiftUniqueness

/-- Uniform almost-sure `IsPRoughPathOn` membership simultaneously across all horizons $T \ge 0$
and all exponents $p \in (1 / H, 3)$ ($1 / 3 < H$). -/
public theorem IsGaussianRoughPathLift.ae_forall_isPRoughPathOn {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} {X : ℝ → Ω → Fin d → ℝ} {𝕏 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hL : IsGaussianRoughPathLift d H X 𝕏 P) (hH : 1 / 3 < H) :
    ∀ᵐ ω ∂P, ∀ (T p : ℝ), 0 ≤ T → 1 / H < p → p < 3 →
      IsPRoughPathOn (matrixOuterProdCLM d) p (X · ω) (𝕏 · ω) 0 T := by
  have h1H_lt3 : 1 / H < 3 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  let pSeq : ℕ → ℝ := fun m ↦ min ((1 / H + 3) / 2) (1 / H + 1 / ((m : ℝ) + 1))
  have hpSeq_gt : ∀ m : ℕ, 1 / H < pSeq m := fun m ↦
    lt_min (by linarith) (lt_add_of_pos_right _ (by positivity))
  have hae : ∀ᵐ ω ∂P, ∀ (k m : ℕ),
      IsPRoughPathOn (matrixOuterProdCLM d) (pSeq m) (X · ω) (𝕏 · ω) 0 (k : ℝ) :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ hL.isPRoughPathOn (k : ℝ) (pSeq m)
      (Nat.cast_nonneg k) (hpSeq_gt m) ((min_le_left _ _).trans_lt (by linarith))
  filter_upwards [hae] with ω hω T p _hT hp1 hp3
  obtain ⟨k, hk⟩ := exists_nat_ge T; obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hp1)
  have hpm_le : pSeq m ≤ p := (min_le_right _ _).trans (by linarith)
  have hkm := hω k m; have hp0 : 0 < pSeq m := (by positivity : (0 : ℝ) < 1 / H).trans (hpSeq_gt m)
  exact ⟨hkm.1.trans hpm_le, hp3, (hL.isChen ω).mono (subset_univ _),
    hkm.2.2.2.1.mono (Icc_subset_Icc le_rfl hk),
    hkm.2.2.2.2.1.mono (Set.prod_mono (Icc_subset_Icc le_rfl hk) (Icc_subset_Icc le_rfl hk)),
    (hkm.2.2.2.2.2.1.mono (Icc_subset_Icc le_rfl hk)).of_le hp0 hpm_le,
    (hkm.2.2.2.2.2.2.mono_Icc le_rfl hk).of_le (half_pos hp0) (by linarith)⟩

/-- Pathwise almost-sure uniqueness on $[0, \infty)^2$ of any two `IsGaussianRoughPathLift`s of
the same process $X$. -/
public theorem IsGaussianRoughPathLift.ae_eq_on_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} {X : ℝ → Ω → Fin d → ℝ}
    {𝕏₁ 𝕏₂ : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (h₁ : IsGaussianRoughPathLift d H X 𝕏₁ P) (h₂ : IsGaussianRoughPathLift d H X 𝕏₂ P) :
    ∀ᵐ ω ∂P, ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → 𝕏₁ (s, t) ω = 𝕏₂ (s, t) ω := by
  have hpt_le : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ᵐ ω ∂P, 𝕏₁ (s, t) ω = 𝕏₂ (s, t) ω :=
    fun {s t} hs hst ↦ by
      have hij : ∀ i j : Fin d, ∀ᵐ ω ∂P, 𝕏₁ (s, t) ω i j = 𝕏₂ (s, t) ω i j := fun i j ↦ by
        let f₁ : Ω → ℝ := fun ω ↦ 𝕏₁ (s, t) ω i j; let f₂ : Ω → ℝ := fun ω ↦ 𝕏₂ (s, t) ω i j
        let g : ℕ → Ω → ℝ := fun N ω ↦ dyadicAnchoredStratMatrix d (X · ω) s t N i j
        have hdiff_zero : eLpNorm (f₁ - f₂) 2 P = 0 := by
          have htend : Tendsto (fun N ↦ eLpNorm (g N - f₁) 2 P + eLpNorm (g N - f₂) 2 P)
              atTop (𝓝 0) := by
            simpa only [Pi.sub_def, f₁, f₂, g, zero_add] using
              (h₁.tendsto_dyadic_L2 hs hst i j).add (h₂.tendsto_dyadic_L2 hs hst i j)
          refine le_antisymm (ge_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)) zero_le
          rw [show f₁ - f₂ = (f₁ - g N) + (g N - f₂) by ext ω; simp]
          exact (eLpNorm_add_le (μ := P) (p := 2) one_le_two).trans_eq
            (by rw [eLpNorm_sub_comm f₁ (g N)])
        filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp hdiff_zero] with ω hω
        exact sub_eq_zero.mp hω
      filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hij i j] with ω hω
      exact Matrix.ext fun i j ↦ hω i j
  have hpt : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ᵐ ω ∂P, 𝕏₁ (s, t) ω = 𝕏₂ (s, t) ω := fun {s t} hs ht ↦
    by
      rcases le_total s t with hst | hts
      · exact hpt_le hs hst
      · filter_upwards [hpt_le ht hts] with ω hω
        have hc₁ := (h₁.isChen ω).snd_eq (mem_univ s) (mem_univ t) (mem_univ s)
        have hc₂ := (h₂.isChen ω).snd_eq (mem_univ s) (mem_univ t) (mem_univ s)
        rw [congrArg Prod.snd ((h₁.isChen ω).diag_eq_zero (mem_univ s)), hω] at hc₁
        rw [congrArg Prod.snd ((h₂.isChen ω).diag_eq_zero (mem_univ s))] at hc₂
        exact add_right_cancel (add_right_cancel (hc₁.symm.trans hc₂))
  have hdyad : ∀ᵐ ω ∂P, ∀ n₁ k₁ n₂ k₂ : ℕ,
      𝕏₁ ((k₁ : ℝ) / (2 : ℝ) ^ n₁, (k₂ : ℝ) / (2 : ℝ) ^ n₂) ω =
        𝕏₂ ((k₁ : ℝ) / (2 : ℝ) ^ n₁, (k₂ : ℝ) / (2 : ℝ) ^ n₂) ω :=
    ae_all_iff.mpr fun n₁ ↦ ae_all_iff.mpr fun k₁ ↦ ae_all_iff.mpr fun n₂ ↦
      ae_all_iff.mpr fun k₂ ↦ hpt (by positivity) (by positivity)
  filter_upwards [hdyad] with ω hω s t hs ht
  have hp := (tendsto_floor_div_two_pow hs).prodMk_nhds (tendsto_floor_div_two_pow ht)
  exact tendsto_nhds_unique (((h₁.continuous_eval ω).tendsto (s, t)).comp hp)
    ((((h₂.continuous_eval ω).tendsto (s, t)).comp hp).congr fun n ↦ (hω n _ n _).symm)

end LiftUniqueness

/-! ### Orthogonal equivariance and fractional Brownian motion realization -/

section OrthogonalAndFBM

/-- Orthogonal invariance of `RoughPath.IsGaussianRoughProcess`: if $X$ is an isotropic
`IsGaussianRoughProcess` with common coordinate covariance kernel $R$ and $U \in O(d)$, then
$t \mapsto U X_t$ is also an `IsGaussianRoughProcess`. -/
public theorem IsGaussianRoughProcess.mulVec_orthogonal {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω}
    (hX : IsGaussianRoughProcess d H X P) {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U * Uᵀ = 1) {R : ℝ × ℝ → ℝ}
    (hiso : ∀ (s t : ℝ) (i j : Fin d),
      ∫ ω, X s ω i * X t ω j ∂P = if i = j then R (s, t) else 0) :
    IsGaussianRoughProcess d H (fun t ω ↦ U.mulVec (X t ω)) P := by
  have := hX.isProbabilityMeasure
  have hW := isGaussianProcess_coord hX.isGaussianProcess
  have hcov_U : ∀ (s t : ℝ) (i j : Fin d),
      ∫ ω, U.mulVec (X s ω) i * U.mulVec (X t ω) j ∂P = if i = j then R (s, t) else 0 :=
    fun s t i j ↦ by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      have hint : ∀ (p q : Fin d), Integrable (fun ω ↦ U i p * X s ω p * (U j q * X t ω q)) P :=
        fun p q ↦ (((hW.hasGaussianLaw_eval (s, p)).memLp_two.const_mul _).integrable_mul
          ((hW.hasGaussianLaw_eval (t, q)).memLp_two.const_mul _))
      rw [integral_finsetSum Finset.univ fun q _ ↦
        integrable_finsetSum Finset.univ fun p _ ↦ hint p q]
      simp_rw [integral_finsetSum Finset.univ fun p _ ↦ hint p _]
      have hterm : ∀ q p : Fin d, (∫ ω, U i p * X s ω p * (U j q * X t ω q) ∂P) =
          if p = q then (U i p * U j q) * R (s, t) else 0 := fun q p ↦ by
        rw [show (fun ω ↦ U i p * X s ω p * (U j q * X t ω q)) =
          fun ω ↦ (U i p * U j q) * (X s ω p * X t ω q) by ext ω; ring,
          integral_const_mul, hiso s t p q, mul_ite, mul_zero]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
      have hUU : ∑ q : Fin d, U i q * U j q = if i = j then 1 else 0 := by
        have h := congrFun (congrFun hU i) j
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
      rw [hUU]; split_ifs <;> ring
  have hGP_U : IsGaussianProcess (fun t ω ↦ U.mulVec (X t ω)) P :=
    hX.isGaussianProcess.of_isGaussianProcess fun t ↦ by
      refine ⟨{t}, ContinuousLinearMap.pi fun i ↦ ∑ j : Fin d, U i j •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({t} : Finset ℝ) ↦ Fin d → ℝ)
            ⟨t, Finset.mem_singleton_self t⟩)),
        fun ω ↦ ?_⟩
      ext i; simp [Matrix.mulVec, dotProduct]
  refine ⟨hX.one_third_lt, hX.le_one_half, hGP_U, fun t ↦ ?_, fun ω ↦ ?_, fun t i ↦ ?_,
    fun s t {i j} hij ↦ by rw [hcov_U s t i j, ite_eq_right_iff]; exact fun h ↦ absurd h hij,
    fun T hT ↦ ?_⟩
  · refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp (hX.measurable_eval t)).const_mul _
  · refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp (hX.continuous_paths ω)).const_mul _
  · simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum _ fun j _ ↦ ((hW.hasGaussianLaw_eval (t, j)).integrable).const_mul _]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hX.integral_eval, mul_zero]
  · obtain ⟨C, hC0, hinc, hvar⟩ := hX.local_var_bound T hT
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨0, le_rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · let i₀ : Fin d := ⟨0, hd⟩
      have hcov_eq : ∀ (k : Fin d) (uv : ℝ × ℝ),
          (∫ ω, U.mulVec (X uv.1 ω) k * U.mulVec (X uv.2 ω) k ∂P) =
            ∫ ω, X uv.1 ω i₀ * X uv.2 ω i₀ ∂P := fun k uv ↦ by
        rw [hcov_U uv.1 uv.2 k k, hiso uv.1 uv.2 i₀ i₀]; simp
      refine ⟨C, hC0, fun k u hu v hv huv ↦ ?_, fun k ↦ ?_⟩
      · have hsq_eq : ∫ ω, (U.mulVec (X v ω) k - U.mulVec (X u ω) k) ^ 2 ∂P =
            ∫ ω, (X v ω i₀ - X u ω i₀) ^ 2 ∂P := by
          have hexp : ∀ (Y : ℝ → Ω → ℝ) (hY : ∀ t, MemLp (Y t) 2 P),
              ∫ ω, (Y v ω - Y u ω) ^ 2 ∂P =
                (∫ ω, Y v ω * Y v ω ∂P) - 2 * (∫ ω, Y v ω * Y u ω ∂P) +
                  ∫ ω, Y u ω * Y u ω ∂P := fun Y hY ↦ by
            have h1 : Integrable (fun ω ↦ Y v ω * Y v ω) P := (hY v).integrable_mul (hY v)
            have h2 : Integrable (fun ω ↦ 2 * (Y v ω * Y u ω)) P :=
              ((hY v).integrable_mul (hY u)).const_mul 2
            have h3 : Integrable (fun ω ↦ Y u ω * Y u ω) P := (hY u).integrable_mul (hY u)
            rw [show (fun ω ↦ (Y v ω - Y u ω) ^ 2) =
              ((fun ω ↦ Y v ω * Y v ω) - fun ω ↦ 2 * (Y v ω * Y u ω)) +
                fun ω ↦ Y u ω * Y u ω by
              ext ω; simp only [Pi.add_apply, Pi.sub_apply]; ring]
            have had := integral_add (h1.sub h2) h3
            have hsb := integral_sub h1 h2
            dsimp only [Pi.sub_apply, Pi.add_apply] at had hsb
            exact had.trans (by rw [hsb, integral_const_mul])
          have hWU := isGaussianProcess_coord hGP_U
          rw [hexp (fun t ω ↦ U.mulVec (X t ω) k)
              fun t ↦ (hWU.hasGaussianLaw_eval (t, k)).memLp_two,
            hexp (fun t ω ↦ X t ω i₀) fun t ↦ (hW.hasGaussianLaw_eval (t, i₀)).memLp_two,
            hcov_eq k (v, v), hcov_eq k (v, u), hcov_eq k (u, u)]
        rw [hsq_eq]; exact hinc i₀ u hu v hv huv
      · have hfn : (fun uv : ℝ × ℝ ↦ ∫ ω, U.mulVec (X uv.1 ω) k * U.mulVec (X uv.2 ω) k ∂P) =
            fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω i₀ * X uv.2 ω i₀ ∂P := funext (hcov_eq k)
        rw [hfn]; exact hvar i₀

private lemma mul_matrixOuterProd_transpose {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (u v : Fin d → ℝ) :
    U * matrixOuterProd (Fin d) u v * Uᵀ =
      matrixOuterProd (Fin d) (U.mulVec u) (U.mulVec v) := by
  ext i j
  calc (U * matrixOuterProd (Fin d) u v * Uᵀ) i j
      = ∑ q : Fin d, (∑ p : Fin d, U i p * (u p * v q)) * U j q := by
        simp [Matrix.mul_apply, Matrix.transpose_apply, matrixOuterProd_apply]
    _ = ∑ p : Fin d, ∑ q : Fin d, (U i p * u p) * (U j q * v q) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (U.mulVec u) i * (U.mulVec v) j := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

private lemma mulVec_orthogonal_holder_on_Icc {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {X : ℝ → Ω → Fin d → ℝ} {𝕏 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hL : IsGaussianRoughPathLift d H X 𝕏 P) (U : Matrix (Fin d) (Fin d) ℝ)
    (T : ℝ) (hT : 0 ≤ T) (α : ℝ≥0) (hα0 : 0 < (α : ℝ)) (hαH : (α : ℝ) < H) :
    ∀ᵐ ω ∂P, (∃ C₁ : ℝ≥0, HolderOnWith C₁ α (fun t ↦ U.mulVec (X t ω)) (Icc 0 T)) ∧
      (∃ C₂ : ℝ≥0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
        ‖U * 𝕏 (s, t) ω * Uᵀ‖ ≤ (C₂ : ℝ) * (t - s) ^ (2 * (α : ℝ))) := by
  let C_U : ℝ := ∑ p : Fin d, ∑ q : Fin d, |U p q|
  have hC_U0 : 0 ≤ C_U := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  filter_upwards [hL.holder_on_Icc T hT α hα0 hαH] with ω ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩
  refine ⟨⟨Real.toNNReal (C_U * (C₁ : ℝ)), HolderOnWith.of_dist_le fun s hs t ht ↦ ?_⟩,
    ⟨Real.toNNReal ((d : ℝ) * C_U ^ 2 * (C₂ : ℝ)), fun s hs t ht hst ↦ ?_⟩⟩
  · rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
    calc ‖∑ j : Fin d, U i j * (X s ω j - X t ω j)‖
        ≤ ∑ j : Fin d, |U i j| * ‖X s ω j - X t ω j‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs, abs_mul]; rfl)
      _ ≤ ∑ j : Fin d, |U i j| * ((C₁ : ℝ) * dist s t ^ (α : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            ((norm_le_pi_norm (X s ω - X t ω) j).trans (hC₁.dist_le hs ht)) (abs_nonneg _)
      _ ≤ C_U * ((C₁ : ℝ) * dist s t ^ (α : ℝ)) := by
          rw [← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Finset.single_le_sum (f := fun p : Fin d ↦ ∑ q : Fin d, |U p q|)
            (fun p _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      _ = C_U * (C₁ : ℝ) * dist s t ^ (α : ℝ) := by ring
  · rw [Real.coe_toNNReal _ (by positivity)]
    have hent : ∀ i j : Fin d, |(U * 𝕏 (s, t) ω * Uᵀ) i j| ≤
        C_U ^ 2 * ((C₂ : ℝ) * (t - s) ^ (2 * (α : ℝ))) := fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      calc |∑ p : Fin d, (∑ q : Fin d, U i q * 𝕏 (s, t) ω q p) * U j p|
          ≤ ∑ p : Fin d, |∑ q : Fin d, U i q * 𝕏 (s, t) ω q p| * |U j p| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ (abs_mul _ _).le)
        _ ≤ ∑ p : Fin d, ∑ q : Fin d, |U i q| * |U j p| * |𝕏 (s, t) ω q p| :=
            Finset.sum_le_sum fun p _ ↦
              ((mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans_eq
                (Finset.sum_mul _ _ _)).trans (Finset.sum_le_sum fun q _ ↦ by
                  rw [abs_mul]; ring_nf; rfl)
        _ ≤ ∑ p : Fin d, ∑ q : Fin d,
              |U i q| * |U j p| * ((C₂ : ℝ) * (t - s) ^ (2 * (α : ℝ))) :=
            Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ by
              have hq := (Matrix.norm_apply_le_frobenius_norm (𝕏 (s, t) ω) q p).trans
                (hC₂ s hs t ht hst)
              rw [Real.norm_eq_abs] at hq
              exact mul_le_mul_of_nonneg_left hq (by positivity)
        _ ≤ C_U ^ 2 * ((C₂ : ℝ) * (t - s) ^ (2 * (α : ℝ))) := by
            simp_rw [← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hi_le : ∑ q : Fin d, |U i q| ≤ C_U := Finset.single_le_sum
              (f := fun a : Fin d ↦ ∑ b : Fin d, |U a b|)
              (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
            have hj_le : ∑ p : Fin d, |U j p| ≤ C_U := Finset.single_le_sum
              (f := fun a : Fin d ↦ ∑ b : Fin d, |U a b|)
              (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
            calc ∑ p : Fin d, (∑ q : Fin d, |U i q|) * |U j p|
                = (∑ q : Fin d, |U i q|) * (∑ p : Fin d, |U j p|) :=
                  (Finset.mul_sum _ _ _).symm
              _ = (∑ p : Fin d, |U j p|) * (∑ q : Fin d, |U i q|) := mul_comm _ _
              _ ≤ C_U * C_U := mul_le_mul hj_le hi_le
                  (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hC_U0
              _ = C_U ^ 2 := (sq C_U).symm
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hsum0 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖(U * 𝕏 (s, t) ω * Uᵀ) i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum0,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    calc ∑ i : Fin d, ∑ j : Fin d, ‖(U * 𝕏 (s, t) ω * Uᵀ) i j‖ ^ (2 : ℝ)
        ≤ ∑ _i : Fin d, ∑ _j : Fin d, (C_U ^ 2 * ((C₂ : ℝ) * (t - s) ^ (2 * (α : ℝ)))) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [Real.rpow_two, Real.norm_eq_abs]
            exact sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr (hent i j)
      _ = ((d : ℝ) * C_U ^ 2 * (C₂ : ℝ) * (t - s) ^ (2 * (α : ℝ))) ^ 2 := by
          simp [Finset.sum_const]; ring

private lemma mulVec_orthogonal_tendsto_dyadic_L2 {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {X : ℝ → Ω → Fin d → ℝ} {𝕏 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hL : IsGaussianRoughPathLift d H X 𝕏 P)
    (U : Matrix (Fin d) (Fin d) ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i j : Fin d) :
    Tendsto (fun N ↦ eLpNorm (fun ω ↦
      dyadicAnchoredStratMatrix d (fun u ↦ U.mulVec (X u ω)) s t N i j -
        (U * 𝕏 (s, t) ω * Uᵀ) i j) 2 P) atTop (𝓝 0) := by
  have hrew : ∀ (N : ℕ) (ω : Ω),
      dyadicAnchoredStratMatrix d (fun u ↦ U.mulVec (X u ω)) s t N i j -
        (U * 𝕏 (s, t) ω * Uᵀ) i j =
      ∑ p : Fin d, ∑ q : Fin d, (U i q * U j p) *
        (dyadicAnchoredStratMatrix d (X · ω) s t N q p - 𝕏 (s, t) ω q p) := fun N ω ↦ by
    rw [dyadicAnchoredStratMatrix_mulVec]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hrew]
  have hzero : Tendsto (fun N : ℕ ↦ ∑ p : Fin d, ∑ q : Fin d,
      ENNReal.ofReal |U i q * U j p| *
        eLpNorm (fun ω ↦ dyadicAnchoredStratMatrix d (X · ω) s t N q p - 𝕏 (s, t) ω q p) 2 P)
      atTop (𝓝 0) := by
    have hs' := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun p _ ↦
      tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun q _ ↦
        (show Tendsto (fun N ↦ ENNReal.ofReal |U i q * U j p| *
            eLpNorm (fun ω ↦ dyadicAnchoredStratMatrix d (X · ω) s t N q p -
              𝕏 (s, t) ω q p) 2 P) atTop (𝓝 0) from by
          simpa only [mul_zero] using ENNReal.Tendsto.const_mul
            (hL.tendsto_dyadic_L2 hs hst q p) (Or.inr ENNReal.ofReal_ne_top))
    simpa only [Finset.sum_const_zero] using hs'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ ↦ by positivity) (fun N ↦ ?_)
  rw [show (fun ω ↦ ∑ p : Fin d, ∑ q : Fin d, (U i q * U j p) *
        (dyadicAnchoredStratMatrix d (X · ω) s t N q p - 𝕏 (s, t) ω q p)) =
      ∑ p : Fin d, ∑ q : Fin d, fun ω ↦ (U i q * U j p) *
        (dyadicAnchoredStratMatrix d (X · ω) s t N q p - 𝕏 (s, t) ω q p) by
    ext ω; simp only [Finset.sum_apply]]
  refine (eLpNorm_sum_le one_le_two).trans
    (Finset.sum_le_sum fun p _ ↦ (eLpNorm_sum_le one_le_two).trans
      (Finset.sum_le_sum fun q _ ↦ ?_))
  rw [show (fun ω ↦ (U i q * U j p) *
        (dyadicAnchoredStratMatrix d (X · ω) s t N q p - 𝕏 (s, t) ω q p)) =
      (U i q * U j p) • fun ω ↦ dyadicAnchoredStratMatrix d (X · ω) s t N q p - 𝕏 (s, t) ω q p
      by ext; simp, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]

private lemma mulVec_orthogonal_chen {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {X : ℝ → Ω → Fin d → ℝ} {𝕏 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hL : IsGaussianRoughPathLift d H X 𝕏 P) (U : Matrix (Fin d) (Fin d) ℝ) (ω : Ω) :
    IsChenMultiplicativeOn (matrixOuterProd (Fin d))
      (fun st ↦ (chordalIncrement (fun t ↦ U.mulVec (X t ω)) st, U * 𝕏 st ω * Uᵀ)) univ := by
  refine isChenMultiplicativeOn_iff.mpr fun s u t _ _ _ ↦ ?_
  refine Prod.ext (by simp only [fst_chenMul, chordalIncrement_apply]; abel) ?_
  have hc := (hL.isChen ω).snd_eq (mem_univ s) (mem_univ u) (mem_univ t)
  dsimp only at hc
  simp only [snd_chenMul, chordalIncrement_apply] at hc ⊢
  rw [hc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
    mul_matrixOuterProd_transpose, Matrix.mulVec_sub, Matrix.mulVec_sub]

private lemma mulVec_orthogonal_isPRoughPathOn {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {X : ℝ → Ω → Fin d → ℝ} {𝕏 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hX : IsGaussianRoughProcess d H X P) (hL : IsGaussianRoughPathLift d H X 𝕏 P)
    (U : Matrix (Fin d) (Fin d) ℝ)
    (hcont_X : ∀ ω : Ω, Continuous fun t ↦ U.mulVec (X t ω))
    (hcont_𝕏 : ∀ ω : Ω, Continuous fun st : ℝ × ℝ ↦ U * 𝕏 st ω * Uᵀ)
    (hhold : ∀ T : ℝ, 0 ≤ T → ∀ α : ℝ≥0, 0 < (α : ℝ) → (α : ℝ) < H →
      ∀ᵐ ω ∂P, (∃ C₁ : ℝ≥0, HolderOnWith C₁ α (fun t ↦ U.mulVec (X t ω)) (Icc 0 T)) ∧
        (∃ C₂ : ℝ≥0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
          ‖U * 𝕏 (s, t) ω * Uᵀ‖ ≤ (C₂ : ℝ) * (t - s) ^ (2 * (α : ℝ))))
    {T p : ℝ} (hT : 0 ≤ T) (hp1 : 1 / H < p) (hp3 : p < 3) :
    ∀ᵐ ω ∂P, IsPRoughPathOn (matrixOuterProdCLM d) p
      (fun t ↦ U.mulVec (X t ω)) (fun st ↦ U * 𝕏 st ω * Uᵀ) 0 T := by
  have hH3 := hX.one_third_lt; have hH1 := hX.le_one_half; have hH0 : 0 < H := by linarith
  have hp0 : 0 < p := lt_trans (one_div_pos.mpr hH0) hp1
  have h1H : 1 < H * p := by simpa [mul_comm] using (div_lt_iff₀ hH0).mp hp1
  have hα_lt : 1 / p < H := (div_lt_iff₀ hp0).mpr h1H
  let γ : ℝ≥0 := ⟨(1 / p + H) / 2, by positivity⟩
  have hγ0 : 0 < (γ : ℝ) := by change 0 < (1 / p + H) / 2; positivity
  have hγH : (γ : ℝ) < H := by change (1 / p + H) / 2 < H; linarith
  have hγp : 1 / p ≤ (γ : ℝ) := by change 1 / p ≤ (1 / p + H) / 2; linarith
  filter_upwards [hhold T hT γ hγ0 hγH] with ω ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩
  exact isPRoughPathOn_of_holder hH3 hH1 hT hp1 hp3 (mulVec_orthogonal_chen hL U ω)
    (hcont_X ω) (hcont_𝕏 ω) hγp hC₁ hC₂

/-- Orthogonal equivariance of `RoughPath.IsGaussianRoughPathLift`: if $(X, \mathbb{X})$ is a
Gaussian geometric rough path lift of an isotropic `IsGaussianRoughProcess` $X$ and $U \in O(d)$,
then $(U X, U \mathbb{X} U^{\mathsf{T}})$ is a Gaussian geometric rough path lift of $U X$. -/
public theorem IsGaussianRoughPathLift.mulVec_orthogonal {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} {X : ℝ → Ω → Fin d → ℝ}
    {𝕏 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hX : IsGaussianRoughProcess d H X P) (hL : IsGaussianRoughPathLift d H X 𝕏 P)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U * Uᵀ = 1) {R : ℝ × ℝ → ℝ}
    (hiso : ∀ (s t : ℝ) (i j : Fin d),
      ∫ ω, X s ω i * X t ω j ∂P = if i = j then R (s, t) else 0) :
    IsGaussianRoughPathLift d H (fun t ω ↦ U.mulVec (X t ω))
      (fun st ω ↦ U * 𝕏 st ω * Uᵀ) P := by
  have hXU := hX.mulVec_orthogonal hU hiso
  have := hX.isProbabilityMeasure
  have hmeas : ∀ st : ℝ × ℝ, Measurable (fun ω ↦ U * 𝕏 st ω * Uᵀ) := fun st ↦
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.measurable_sum _ fun p _ ↦
        (Finset.measurable_sum _ fun q _ ↦ ?_).mul measurable_const
      exact ((measurable_pi_apply p).comp ((measurable_pi_apply q).comp
        (hL.measurable_eval st))).const_mul _
  have hchen : ∀ ω : Ω, IsChenMultiplicativeOn (matrixOuterProd (Fin d))
      (fun st ↦ (chordalIncrement (fun t ↦ U.mulVec (X t ω)) st, U * 𝕏 st ω * Uᵀ)) univ :=
    fun ω ↦ mulVec_orthogonal_chen hL U ω
  have hgeom : ∀ (ω : Ω) (s t : ℝ),
      (U * 𝕏 (s, t) ω * Uᵀ) + (U * 𝕏 (s, t) ω * Uᵀ)ᵀ =
        matrixOuterProd (Fin d) (U.mulVec (X t ω) - U.mulVec (X s ω))
          (U.mulVec (X t ω) - U.mulVec (X s ω)) := fun ω s t ↦ by
    have hg := hL.isGeometric ω s t
    calc (U * 𝕏 (s, t) ω * Uᵀ) + (U * 𝕏 (s, t) ω * Uᵀ)ᵀ
        = U * (𝕏 (s, t) ω + (𝕏 (s, t) ω)ᵀ) * Uᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add,
            Matrix.add_mul, Matrix.mul_assoc]
      _ = U * matrixOuterProd (Fin d) (X t ω - X s ω) (X t ω - X s ω) * Uᵀ := by rw [hg]
      _ = matrixOuterProd (Fin d) (U.mulVec (X t ω) - U.mulVec (X s ω))
            (U.mulVec (X t ω) - U.mulVec (X s ω)) := by
          rw [mul_matrixOuterProd_transpose, Matrix.mulVec_sub]
  have hdiag : ∀ (ω : Ω) (s t : ℝ) (i : Fin d),
      (U * 𝕏 (s, t) ω * Uᵀ) i i = (1 / 2 : ℝ) * (U.mulVec (X t ω) i - U.mulVec (X s ω) i) ^ 2 :=
    fun ω s t i ↦ by
      have h := congrFun (congrFun (hgeom ω s t) i) i
      simp only [Matrix.add_apply, Matrix.transpose_apply, matrixOuterProd_apply, Pi.sub_apply] at h
      linarith [sq (U.mulVec (X t ω) i - U.mulVec (X s ω) i)]
  have hcont : ∀ ω : Ω, Continuous fun st : ℝ × ℝ ↦ U * 𝕏 st ω * Uᵀ := fun ω ↦
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact continuous_finsetSum _ fun p _ ↦
        (continuous_finsetSum _ fun q _ ↦
          ((continuous_apply p).comp ((continuous_apply q).comp
            (hL.continuous_eval ω))).const_mul _).mul continuous_const
  have hhold : ∀ T : ℝ, 0 ≤ T → ∀ α : ℝ≥0, 0 < (α : ℝ) → (α : ℝ) < H →
      ∀ᵐ ω ∂P, (∃ C₁ : ℝ≥0, HolderOnWith C₁ α (fun t ↦ U.mulVec (X t ω)) (Icc 0 T)) ∧
        (∃ C₂ : ℝ≥0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
          ‖U * 𝕏 (s, t) ω * Uᵀ‖ ≤ (C₂ : ℝ) * (t - s) ^ (2 * (α : ℝ))) :=
    fun T hT α hα0 hαH ↦ mulVec_orthogonal_holder_on_Icc hL U T hT α hα0 hαH
  have hL2 : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ i j : Fin d,
      Tendsto (fun N ↦ eLpNorm (fun ω ↦
        dyadicAnchoredStratMatrix d (fun u ↦ U.mulVec (X u ω)) s t N i j -
          (U * 𝕏 (s, t) ω * Uᵀ) i j) 2 P) atTop (𝓝 0) :=
    fun {s t} hs hst i j ↦ mulVec_orthogonal_tendsto_dyadic_L2 hL U hs hst i j
  have hrp : ∀ (T p : ℝ), 0 ≤ T → 1 / H < p → p < 3 →
      ∀ᵐ ω ∂P, IsPRoughPathOn (matrixOuterProdCLM d) p
        (fun t ↦ U.mulVec (X t ω)) (fun st ↦ U * 𝕏 st ω * Uᵀ) 0 T :=
    fun T p hT hp1 hp3 ↦
      mulVec_orthogonal_isPRoughPathOn hX hL U hXU.continuous_paths hcont hhold hT hp1 hp3
  obtain ⟨hchaos, hint, hunanch⟩ :=
    chaos_and_moments_of_tendsto_dyadic_L2 (𝕏 := fun st ω ↦ U * 𝕏 st ω * Uᵀ) hXU hdiag hL2
  exact ⟨hmeas, hchen, hgeom, hdiag, hcont, hhold, hrp, hL2, hchaos, hint, hunanch⟩

/-- Any centered $d$-dimensional continuous-path Gaussian process on $\mathbb{R}$ with
independent coordinates whose covariance on $[0, \infty)^2$ matches `fbmCov H` in the rough
regime $1 / 3 < H \le 1 / 2$ satisfies `RoughPath.IsGaussianRoughProcess`. -/
public theorem isGaussianRoughProcess_fbm {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    (hGP : IsGaussianProcess B P) (hmeas : ∀ t : ℝ, Measurable (B t))
    (hcont : ∀ ω : Ω, Continuous (B · ω))
    (hmean : ∀ (t : ℝ) (i : Fin d), ∫ ω, B t ω i ∂P = 0)
    (hoff : ∀ (s t : ℝ) {i j : Fin d}, i ≠ j → ∫ ω, B s ω i * B t ω j ∂P = 0)
    (hcov : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ i : Fin d,
      ∫ ω, B s ω i * B t ω i ∂P = fbmCov H s.toNNReal t.toNNReal) :
    IsGaussianRoughProcess d H B P := by
  have := hGP.isProbabilityMeasure
  have hW := isGaussianProcess_coord hGP
  have hH0 : 0 < H := by linarith
  refine ⟨hH3, hH1, hGP, hmeas, hcont, hmean, hoff, fun T hT ↦ ⟨6, by norm_num,
    fun i u hu v hv huv ↦ ?_, fun i ↦ ?_⟩⟩
  · have h1 : Integrable (fun ω ↦ B v ω i * B v ω i) P :=
      (hW.hasGaussianLaw_eval (v, i)).memLp_two.integrable_mul
        (hW.hasGaussianLaw_eval (v, i)).memLp_two
    have h2 : Integrable (fun ω ↦ 2 * (B v ω i * B u ω i)) P :=
      ((hW.hasGaussianLaw_eval (v, i)).memLp_two.integrable_mul
        (hW.hasGaussianLaw_eval (u, i)).memLp_two).const_mul 2
    have h3 : Integrable (fun ω ↦ B u ω i * B u ω i) P :=
      (hW.hasGaussianLaw_eval (u, i)).memLp_two.integrable_mul
        (hW.hasGaussianLaw_eval (u, i)).memLp_two
    have hexp : ∫ ω, (B v ω i - B u ω i) ^ 2 ∂P =
        (∫ ω, B v ω i * B v ω i ∂P) - 2 * (∫ ω, B v ω i * B u ω i ∂P) +
          ∫ ω, B u ω i * B u ω i ∂P := by
      rw [show (fun ω ↦ (B v ω i - B u ω i) ^ 2) =
        ((fun ω ↦ B v ω i * B v ω i) - fun ω ↦ 2 * (B v ω i * B u ω i)) +
          fun ω ↦ B u ω i * B u ω i by
        ext ω; simp only [Pi.add_apply, Pi.sub_apply]; ring]
      have had := integral_add (h1.sub h2) h3
      have hsb := integral_sub h1 h2
      dsimp only [Pi.sub_apply, Pi.add_apply] at had hsb
      exact had.trans (by rw [hsb, integral_const_mul])
    rw [hexp, hcov hv.1 hv.1 i, hcov hv.1 hu.1 i, hcov hu.1 hu.1 i,
      fbmCov_self hH0.ne', fbmCov_self hH0.ne', fbmCov_apply,
      Real.coe_toNNReal v hv.1, Real.coe_toNNReal u hu.1, abs_sub_comm u v,
      abs_of_nonneg (sub_nonneg.mpr huv)]
    have hrew : v ^ (2 * H) - 2 * ((1 / 2 : ℝ) *
        (v ^ (2 * H) + u ^ (2 * H) - (v - u) ^ (2 * H))) + u ^ (2 * H) =
        (v - u) ^ (2 * H) := by ring
    linarith [Real.rpow_nonneg (sub_nonneg.mpr huv) (2 * H)]
  · have hrect_eq : ∀ u₁ ∈ Icc 0 T, ∀ u₂ ∈ Icc 0 T, ∀ v₁ ∈ Icc 0 T, ∀ v₂ ∈ Icc 0 T,
        rectIncrement (fun uv : ℝ × ℝ ↦ ∫ ω, B uv.1 ω i * B uv.2 ω i ∂P) (u₁, u₂) (v₁, v₂) =
          rectIncrement (fun uv : ℝ × ℝ ↦ fbmCov H uv.1.toNNReal uv.2.toNNReal)
            (u₁, u₂) (v₁, v₂) :=
      fun u₁ hu1 u₂ hu2 v₁ hv1 v₂ hv2 ↦ by
        dsimp only [rectIncrement_apply]
        rw [hcov hu2.1 hv2.1 i, hcov hu1.1 hv2.1 i, hcov hu2.1 hv1.1 i, hcov hu1.1 hv1.1 i]
    have hvar_eq : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T →
        twoDimEPVar (1 / (2 * H)) (fun uv : ℝ × ℝ ↦ ∫ ω, B uv.1 ω i * B uv.2 ω i ∂P) a b a b =
          twoDimEPVar (1 / (2 * H))
            (fun uv : ℝ × ℝ ↦ fbmCov H uv.1.toNNReal uv.2.toNNReal) a b a b :=
      fun {a b} ha hb ↦ le_antisymm
        (twoDimEPVar_le_iff.mpr fun m n u v hu hus hv hvs ↦ by
          have hsub := Icc_subset_Icc ha.1 hb.2
          have heq : ∑ r ∈ Finset.range m, ∑ q ∈ Finset.range n,
              ‖rectIncrement (fun uv : ℝ × ℝ ↦ ∫ ω, B uv.1 ω i * B uv.2 ω i ∂P)
                (u r, u (r + 1)) (v q, v (q + 1))‖ₑ ^ (1 / (2 * H)) =
              ∑ r ∈ Finset.range m, ∑ q ∈ Finset.range n,
                ‖rectIncrement (fun uv : ℝ × ℝ ↦ fbmCov H uv.1.toNNReal uv.2.toNNReal)
                  (u r, u (r + 1)) (v q, v (q + 1))‖ₑ ^ (1 / (2 * H)) :=
            Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun q hq ↦ by
              have hr' := Finset.mem_range.mp hr; have hq' := Finset.mem_range.mp hq
              rw [hrect_eq _ (hsub (hus r hr'.le)) _ (hsub (hus (r + 1) hr'))
                _ (hsub (hvs q hq'.le)) _ (hsub (hvs (q + 1) hq'))]
          rw [heq]; exact sum_enorm_rectIncrement_rpow_le_twoDimEPVar hu hus hv hvs)
        (twoDimEPVar_le_iff.mpr fun m n u v hu hus hv hvs ↦ by
          have hsub := Icc_subset_Icc ha.1 hb.2
          have heq : ∑ r ∈ Finset.range m, ∑ q ∈ Finset.range n,
              ‖rectIncrement (fun uv : ℝ × ℝ ↦ fbmCov H uv.1.toNNReal uv.2.toNNReal)
                (u r, u (r + 1)) (v q, v (q + 1))‖ₑ ^ (1 / (2 * H)) =
              ∑ r ∈ Finset.range m, ∑ q ∈ Finset.range n,
                ‖rectIncrement (fun uv : ℝ × ℝ ↦ ∫ ω, B uv.1 ω i * B uv.2 ω i ∂P)
                  (u r, u (r + 1)) (v q, v (q + 1))‖ₑ ^ (1 / (2 * H)) :=
            Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun q hq ↦ by
              have hr' := Finset.mem_range.mp hr; have hq' := Finset.mem_range.mp hq
              rw [← hrect_eq _ (hsub (hus r hr'.le)) _ (hsub (hus (r + 1) hr'))
                _ (hsub (hvs q hq'.le)) _ (hsub (hvs (q + 1) hq'))]
          rw [heq]; exact sum_enorm_rectIncrement_rpow_le_twoDimEPVar hu hus hv hvs)
    refine ⟨?_, fun s hs t ht hst ↦ ?_⟩
    · rw [hasFiniteTwoDimPVar_def, hvar_eq ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩,
        ← hasFiniteTwoDimPVar_def]
      exact hasFiniteTwoDimPVar_fbmCov (H := H) (s := 0) (t := T) hH0 hH1 le_rfl
    · rw [twoDimPVar_def, hvar_eq hs ht, ← twoDimPVar_def]
      exact twoDimPVar_fbmCov_rpow_le hH0 hH1 hs.1 hst

/-- **Existence of $d$-dimensional fractional Brownian geometric rough path lift**: for every
dimension $d : \mathbb{N}$ and Hurst exponent $1 / 3 < H \le 1 / 2$, there exist a probability
space $(\Omega, P)$, a $d$-dimensional fractional Brownian motion $B$ on $\mathbb{R}$ (whose
coordinates on $\mathbb{R}_{\ge 0}$ satisfy `IsFractionalBrownianMotion H` and whose covariance
satisfies $\mathbb{E}[B_s^i B_t^j] = \delta_{ij} \mathrm{fbmCov}\ H\ s_+\ t_+$) with
`IsGaussianRoughProcess d H B P`, and a canonical geometric rough path lift $\mathbb{B}$
satisfying `IsGaussianRoughPathLift d H B 𝔹 P`. -/
public theorem exists_fbmGeometricRoughPathLift (d : ℕ) {H : ℝ}
    (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : ℝ → Ω → Fin d → ℝ) (𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ),
      IsGaussianRoughProcess d H B P ∧ IsGaussianRoughPathLift d H B 𝔹 P ∧
        (∀ i : Fin d, IsFractionalBrownianMotion H (fun (t : ℝ≥0) ω ↦ B t ω i) P) ∧
        (∀ (s t : ℝ) (i j : Fin d),
          ∫ ω, B s ω i * B t ω j ∂P = if i = j then fbmCov H s.toNNReal t.toNNReal else 0) := by
  have hH0 : 0 < H := by linarith
  obtain ⟨P₀, hP₀, X₀, hX₀_fbm, hX₀_cont, hX₀_hold, _⟩ :=
    exists_continuous_isFractionalBrownianMotion hH0 (by linarith : H ≤ 1)
  let γ₀ : ℝ≥0 := ⟨H / 2, by positivity⟩
  have hγ₀ : 0 < (γ₀ : ℝ) := half_pos hH0
  obtain ⟨X₁, hX₁_meas, hX₁_mod, hX₁_cont⟩ := exists_measurable_continuous_modification_nnreal
    hγ₀ (fun t ↦ (hX₀_fbm.aemeasurable t).measurable_mk)
    (isModification_iff.mpr fun t ↦ (hX₀_fbm.aemeasurable t).ae_eq_mk.symm)
    hX₀_cont fun ω T ↦ hX₀_hold ω γ₀ hγ₀ (half_lt_self hH0) T
  have hX₁_fbm : IsFractionalBrownianMotion H X₁ P₀ :=
    hX₀_fbm.congr
      ((isModification_iff.mpr fun t ↦ (hX₀_fbm.aemeasurable t).ae_eq_mk).trans hX₁_mod)
      (.of_forall hX₁_cont)
  let Ω := Fin d → (ℝ≥0 → ℝ)
  let P : Measure Ω := Measure.pi fun _ : Fin d ↦ P₀
  have := Measure.pi.instIsProbabilityMeasure (fun _ : Fin d ↦ P₀)
  let B : ℝ → Ω → Fin d → ℝ := fun t ω i ↦ X₁ t.toNNReal (ω i)
  have hB_meas : ∀ t : ℝ, Measurable (B t) := fun t ↦
    measurable_pi_iff.mpr fun i ↦ (hX₁_meas t.toNNReal).comp (measurable_pi_apply i)
  have hB_cont : ∀ ω : Ω, Continuous (B · ω) := fun ω ↦
    continuous_pi fun i ↦ (hX₁_cont (ω i)).comp continuous_real_toNNReal
  have hind : iIndepFun (fun (i : Fin d) (ω : Ω) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmp : ∀ i : Fin d, MeasurePreserving (fun ω : Ω ↦ ω i) P P₀ := fun i ↦
    measurePreserving_eval (fun _ : Fin d ↦ P₀) i
  have hGP_B : IsGaussianProcess B P := ⟨fun I ↦ by
    let e : (I → Fin d → ℝ) ≃L[ℝ] (Fin d → I → ℝ) :=
      { toFun := fun f i t ↦ f t i, invFun := fun g t i ↦ g i t
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        continuous_toFun := continuous_pi fun i ↦ continuous_pi fun t ↦
          (continuous_apply i).comp (continuous_apply t)
        continuous_invFun := continuous_pi fun t ↦ continuous_pi fun i ↦
          (continuous_apply t).comp (continuous_apply i) }
    have hgauss_pi : HasGaussianLaw (fun ω : Ω ↦ fun (i : Fin d) (t : I) ↦ B t.1 ω i) P :=
      iIndepFun.hasGaussianLaw
        (fun i ↦
          { aemeasurable := (measurable_pi_iff.mpr fun (t : I) ↦
              (hX₁_meas t.1.toNNReal).comp (measurable_pi_apply i)).aemeasurable
            isGaussian_map := by
              let J : Finset ℝ≥0 := I.image Real.toNNReal
              let projJ : (J → ℝ) →L[ℝ] (I → ℝ) :=
                ContinuousLinearMap.pi fun (t : I) ↦ ContinuousLinearMap.proj (R := ℝ)
                  (φ := fun _ : J ↦ ℝ) ⟨t.1.toNNReal, Finset.mem_image_of_mem _ t.2⟩
              have hg := ((hX₁_fbm.isGaussianProcess.hasGaussianLaw J).map projJ).isGaussian_map
              have hmap : P.map (fun ω : Ω ↦ fun (t : I) ↦ X₁ t.1.toNNReal (ω i)) =
                  P₀.map (fun x : ℝ≥0 → ℝ ↦ fun (t : I) ↦ X₁ t.1.toNNReal x) := by
                rw [show (fun ω : Ω ↦ fun (t : I) ↦ X₁ t.1.toNNReal (ω i)) =
                    (fun x : ℝ≥0 → ℝ ↦ fun (t : I) ↦ X₁ t.1.toNNReal x) ∘ (fun ω : Ω ↦ ω i) from
                      rfl,
                  ← Measure.map_map (measurable_pi_iff.mpr fun (t : I) ↦ hX₁_meas t.1.toNNReal)
                    (hmp i).measurable, (hmp i).map_eq]
              rwa [hmap] })
        (hind.comp (fun i x (t : I) ↦ X₁ t.1.toNNReal x) fun i ↦
          measurable_pi_iff.mpr fun (t : I) ↦ hX₁_meas t.1.toNNReal)
    have hrew : (fun ω : Ω ↦ I.restrict (B · ω)) =
        e.symm.toContinuousLinearMap ∘ (fun ω : Ω ↦ fun (i : Fin d) (t : I) ↦ B t.1 ω i) := rfl
    rw [hrew]; exact hgauss_pi.map _⟩
  have hB_mean : ∀ (t : ℝ) (i : Fin d), ∫ ω : Ω, B t ω i ∂P = 0 := fun t i ↦ by
    rw [show (fun ω : Ω ↦ B t ω i) = fun ω ↦ X₁ t.toNNReal (ω i) from rfl,
      ← integral_map (hmp i).measurable.aemeasurable
        (hX₁_meas t.toNNReal).aestronglyMeasurable,
      (hmp i).map_eq, hX₁_fbm.integral_eval]
  have hB_off : ∀ (s t : ℝ) {i j : Fin d}, i ≠ j → ∫ ω : Ω, B s ω i * B t ω j ∂P = 0 :=
    fun s t {i j} hij ↦ by
      have hind_ij := (hind.indepFun hij).comp (hX₁_meas s.toNNReal) (hX₁_meas t.toNNReal)
      have hmul := hind_ij.integral_fun_mul_eq_mul_integral
        ((hX₁_meas s.toNNReal).comp (measurable_pi_apply i)).aestronglyMeasurable
        ((hX₁_meas t.toNNReal).comp (measurable_pi_apply j)).aestronglyMeasurable
      have hmul' : ∫ ω : Ω, B s ω i * B t ω j ∂P =
          (∫ ω : Ω, X₁ s.toNNReal (ω i) ∂P) * ∫ ω : Ω, X₁ t.toNNReal (ω j) ∂P := by
        simpa only [Function.comp_apply, B] using hmul
      rw [hmul', show (∫ ω : Ω, X₁ s.toNNReal (ω i) ∂P) = 0 from hB_mean s i, zero_mul]
  have hB_diag : ∀ (s t : ℝ) (i : Fin d),
      ∫ ω : Ω, B s ω i * B t ω i ∂P = fbmCov H s.toNNReal t.toNNReal := fun s t i ↦ by
    have hcov0 : ∫ x : ℝ≥0 → ℝ, (X₁ s.toNNReal * X₁ t.toNNReal) x ∂P₀ =
        cov[X₁ s.toNNReal, X₁ t.toNNReal; P₀] := by
      rw [covariance_eq_sub
          (hX₁_fbm.isGaussianProcess.hasGaussianLaw_eval s.toNNReal).memLp_two
          (hX₁_fbm.isGaussianProcess.hasGaussianLaw_eval t.toNNReal).memLp_two,
        hX₁_fbm.integral_eval, hX₁_fbm.integral_eval]
      simp [Pi.mul_apply]
    rw [show (fun ω : Ω ↦ B s ω i * B t ω i) =
        fun ω ↦ (X₁ s.toNNReal * X₁ t.toNNReal) (ω i) from rfl,
      ← integral_map (hmp i).measurable.aemeasurable
        ((hX₁_meas s.toNNReal).mul (hX₁_meas t.toNNReal)).aestronglyMeasurable,
      (hmp i).map_eq, hcov0, hX₁_fbm.covariance_eval]
  have hB_cov : ∀ (s t : ℝ) (i j : Fin d),
      ∫ ω : Ω, B s ω i * B t ω j ∂P = if i = j then fbmCov H s.toNNReal t.toNNReal else 0 :=
    fun s t i j ↦ by
      split_ifs with hij
      · subst hij; exact hB_diag s t i
      · exact hB_off s t hij
  have hB_fbm : ∀ i : Fin d,
      IsFractionalBrownianMotion H (fun (t : ℝ≥0) ω ↦ B t ω i) P := fun i ↦ by
    have hGP_i : IsGaussianProcess (fun (t : ℝ≥0) ω ↦ B t ω i) P := ⟨fun I ↦
      { aemeasurable := (measurable_pi_iff.mpr fun (t : I) ↦
          (hX₁_meas (t.1 : ℝ).toNNReal).comp (measurable_pi_apply i)).aemeasurable
        isGaussian_map := by
          have hrew : (fun ω : Ω ↦ I.restrict (fun (t : ℝ≥0) ↦ B t ω i)) =
              (fun x : ℝ≥0 → ℝ ↦ I.restrict (X₁ · x)) ∘ (fun ω : Ω ↦ ω i) := by
            ext ω t
            change X₁ (t.1 : ℝ).toNNReal (ω i) = X₁ t.1 (ω i)
            rw [Real.toNNReal_coe]
          have hI_meas : Measurable (fun x : ℝ≥0 → ℝ ↦ I.restrict (X₁ · x)) :=
            measurable_pi_iff.mpr fun (t : I) ↦ hX₁_meas t.1
          rw [hrew, ← Measure.map_map hI_meas (hmp i).measurable, (hmp i).map_eq]
          exact (hX₁_fbm.isGaussianProcess.hasGaussianLaw I).isGaussian_map }⟩
    refine ⟨hGP_i, fun t ↦ hB_mean (t : ℝ) i, fun s t ↦ ?_,
      .of_forall fun ω ↦ ((continuous_apply i).comp (hB_cont ω)).comp continuous_subtype_val⟩
    rw [covariance_eq_sub (hGP_i.hasGaussianLaw_eval s).memLp_two
        (hGP_i.hasGaussianLaw_eval t).memLp_two,
      hB_mean (s : ℝ) i, hB_mean (t : ℝ) i, mul_zero, sub_zero]
    simpa only [Pi.mul_apply, Real.toNNReal_coe] using hB_diag (s : ℝ) (t : ℝ) i
  have hB_proc : IsGaussianRoughProcess d H B P :=
    isGaussianRoughProcess_fbm hH3 hH1 hGP_B hB_meas hB_cont hB_mean hB_off
      fun {s t} _ _ i ↦ hB_diag s t i
  obtain ⟨𝔹, h𝔹⟩ := exists_isGaussianRoughPathLift hB_proc
  exact ⟨Ω, inferInstance, P, inferInstance, B, 𝔹, hB_proc, h𝔹, hB_fbm, hB_cov⟩

end OrthogonalAndFBM

end RoughPath
