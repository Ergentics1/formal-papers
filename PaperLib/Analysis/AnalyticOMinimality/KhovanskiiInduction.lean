/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.KhovanskiiBound
public import PaperLib.Analysis.AnalyticOMinimality.KhovanskiiCurves

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# Khovanskii's Inductive Nonsingular Fewnomial Bound

Establishes the inductive step of Khovanskii's fewnomial theorem for nonsingular exponential
polynomial systems via Morse–Sard normal-distance critical points and global arc decomposition.

## Main declarations

* `Real.exists_morse_sard_normal_zeros`: Morse–Sard normal-distance critical point construction on
  regular 1-manifolds.
* `Real.exists_unit_curve_fundDomain`: injective convex fundamental domain for any global
  unit-speed integral curve on a regular 1-manifold.
* `Real.exists_khovanskii_nonsingular_bound`: uniform finiteness and cardinality bound on
  nonsingular zeros of `n × n` exponential-polynomial systems of Pfaffian length `r ≤ n` and
  degree `≤ d`.
* `Real.exists_khovanskii_component_bound`: uniform finiteness and cardinality bound on connected
  components of regular level sets `g⁻¹({ε})` of `n` exponential polynomials in `n + 1` variables.
-/

@[expose] public section

namespace Real

open Set Filter Topology Matrix MeasureTheory
open scoped ContDiff

/-! ### Section 1: Morse–Sard Normal Zeros and Fundamental Domains -/

private lemma isClosed_connectedComponentIn_of_isClosed {X : Type*} [TopologicalSpace X]
    {M : Set X} (hM : IsClosed M) (z : X) (hz : z ∈ M) :
    IsClosed (connectedComponentIn M z) := by
  have heq : connectedComponentIn M z =
      Subtype.val '' connectedComponent (⟨z, hz⟩ : M) := by
    rw [connectedComponentIn_eq_image hz]
  rw [heq]
  exact hM.isClosedMap_subtype_val _ isClosed_connectedComponent

/-- Given `L` points in pairwise distinct connected components of a closed regular 1-manifold
`M = {z | g z = ε}`, there exists a basepoint `z₀ ∈ ℝ^{n+1}` and `L` pairwise distinct points
`p l ∈ M` at which `F(w) = (g w - ε, ⟨w - z₀, cofactorVec (J w)⟩)` vanishes with bijective
Fréchet derivative. -/
theorem exists_morse_sard_normal_zeros {n L : ℕ}
    {g : (Fin (n + 1) → ℝ) → (Fin n → ℝ)}
    {J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hJ : ∀ z, HasFDerivAt g ((J z).mulVecLin.toContinuousLinearMap) z)
    (hJ_smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun z ↦ J z i j)
    {ε : Fin n → ℝ}
    (hreg : ∀ z, g z = ε → cofactorVec (J z) ≠ 0)
    {z : Fin L → Fin (n + 1) → ℝ}
    (hz : ∀ l, g (z l) = ε)
    (hdist : ∀ l₁ l₂, l₁ ≠ l₂ →
      connectedComponentIn {w | g w = ε} (z l₁) ≠
      connectedComponentIn {w | g w = ε} (z l₂)) :
    ∃ z₀ : Fin (n + 1) → ℝ, ∃ p : Fin L → Fin (n + 1) → ℝ,
      Function.Injective p ∧
      ∀ l, g (p l) = ε ∧
        dotProduct (p l - z₀) (cofactorVec (J (p l))) = 0 ∧
        Function.Bijective
          (fderiv ℝ (fun w : Fin (n + 1) → ℝ ↦
            Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ g w i - ε i)
              (dotProduct (w - z₀) (cofactorVec (J w)))) (p l)) := by
  let M : Set (Fin (n + 1) → ℝ) := {w | g w = ε}
  have hM_closed : IsClosed M := isClosed_eq hg.continuous continuous_const
  choose γ hγ0 hγM hγd hγC1 hγrange using fun l ↦
    exists_global_unit_curve hg hJ hJ_smooth hreg (hz l)
  -- Define the normal endpoint map `E l (t, μ) = γ l t + (J (γ l t))ᵀ *ᵥ μ`.
  let E : Fin L → ℝ × (Fin n → ℝ) → (Fin (n + 1) → ℝ) :=
    fun l q ↦ γ l q.1 + (J (γ l q.1))ᵀ *ᵥ q.2
  have hE_C1 : ∀ l, ContDiff ℝ 1 (E l) := by
    intro l
    have hγ1 : ContDiff ℝ 1 (fun q : ℝ × (Fin n → ℝ) ↦ γ l q.1) :=
      (hγC1 l).comp contDiff_fst
    have hJ1 : ∀ i j, ContDiff ℝ 1 (fun q : ℝ × (Fin n → ℝ) ↦ J (γ l q.1) i j) := by
      intro i j
      exact ((hJ_smooth i j).of_le (by simp)).comp hγ1
    refine hγ1.add (contDiff_pi.2 fun j ↦ ?_)
    have hrow : (fun q : ℝ × (Fin n → ℝ) ↦ ((J (γ l q.1))ᵀ *ᵥ q.2) j) =
        fun q ↦ ∑ i : Fin n, J (γ l q.1) i j * q.2 i := by
      ext q
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hrow]
    exact ContDiff.sum fun i _ ↦
      (hJ1 i j).mul ((contDiff_apply ℝ (fun _ ↦ ℝ) i).comp contDiff_snd)
  -- Apply Morse–Sard to each `E l` and pick `z₀` outside the finite union of critical values.
  let critSet : Fin L → Set (Fin (n + 1) → ℝ) :=
    fun l ↦ E l '' {q | ¬ Function.Surjective (fderiv ℝ (E l) q)}
  have hnull : ∀ l, volume (critSet l) = 0 := by
    intro l
    refine (hE_C1 l).addHaar_image_criticalPoints_eq_zero volume ?_
    have hdimE : Module.finrank ℝ (ℝ × (Fin n → ℝ)) = n + 1 := by
      simp [Module.finrank_prod, add_comm]
    have hdimF : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := by
      simp
    simp [hdimE, hdimF]
  have hunion_null : volume (⋃ l : Fin L, critSet l) = 0 :=
    measure_iUnion_null hnull
  have hex_z₀ : (⋃ l : Fin L, critSet l)ᶜ.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
    have h0 : (volume (Set.univ : Set (Fin (n + 1) → ℝ))) = 0 := by
      rw [← hne]
      exact hunion_null
    exact (Measure.measure_univ_ne_zero.2 (NeZero.ne _)) h0
  obtain ⟨z₀, hz₀_reg⟩ := hex_z₀
  -- Define `F(w) = Fin.snoc (g w - ε) (dotProduct (w - z₀) (cofactorVec (J w)))`.
  let φ : (Fin (n + 1) → ℝ) → ℝ := fun w ↦ dotProduct (w - z₀) (cofactorVec (J w))
  let F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun w ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ g w i - ε i) (φ w)
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ := by
    have hcof : ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ cofactorVec (J w)) :=
      contDiff_cofactorVec hJ_smooth
    have heq : φ = fun w ↦ ∑ j : Fin (n + 1), (w j - z₀ j) * cofactorVec (J w) j := by
      ext w
      simp [φ, dotProduct]
    rw [heq]
    exact ContDiff.sum fun j _ ↦
      ((contDiff_apply ℝ (fun _ ↦ ℝ) j).sub contDiff_const).mul
        ((contDiff_apply ℝ (fun _ ↦ ℝ) j).comp hcof)
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F := by
    refine contDiff_pi.2 fun i ↦ ?_
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · have heq : (fun w ↦ F w (Fin.last n)) = φ := by
        ext w; simp [F]
      rw [heq]; exact hφ_smooth
    · have heq : (fun w ↦ F w k.castSucc) = fun w ↦ g w k - ε k := by
        ext w; simp [F]
      rw [heq]; exact ((contDiff_apply ℝ (fun _ ↦ ℝ) k).comp hg).sub contDiff_const
  -- For each `l`, minimize `euclidNormSq (w - z₀)` on `C l = Set.range (γ l)`.
  have hmin : ∀ l : Fin L, ∃ t : ℝ,
      g (γ l t) = ε ∧
      dotProduct (γ l t - z₀) (cofactorVec (J (γ l t))) = 0 ∧
      Function.Bijective (fderiv ℝ F (γ l t)) := by
    intro l
    let C : Set (Fin (n + 1) → ℝ) := connectedComponentIn M (z l)
    have hC_closed : IsClosed C := isClosed_connectedComponentIn_of_isClosed hM_closed (z l) (hz l)
    let R : ℝ := euclidNorm (z l - z₀) + 1
    let K : Set (Fin (n + 1) → ℝ) := C ∩ Metric.closedBall z₀ R
    have hK_compact : IsCompact K := (isCompact_closedBall z₀ R).inter_left hC_closed
    have hzlK : z l ∈ K := by
      refine ⟨mem_connectedComponentIn (hz l), ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hle := norm_le_euclidNorm (z l - z₀)
      linarith
    have hcont : Continuous (fun w : Fin (n + 1) → ℝ ↦ euclidNormSq (w - z₀)) :=
      contDiff_euclidNormSq.continuous.comp (continuous_id.sub continuous_const)
    obtain ⟨w₀, hw₀K, hw₀min⟩ :=
      hK_compact.exists_isMinOn ⟨z l, hzlK⟩ hcont.continuousOn
    have hw₀_global : ∀ w ∈ C, euclidNormSq (w₀ - z₀) ≤ euclidNormSq (w - z₀) := by
      intro w hwC
      by_cases hwB : w ∈ Metric.closedBall z₀ R
      · exact hw₀min ⟨hwC, hwB⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hwB
        have h1 : euclidNormSq (w₀ - z₀) ≤ euclidNormSq (z l - z₀) := hw₀min hzlK
        have h2 : euclidNorm (z l - z₀) ≤ euclidNorm (w - z₀) := by
          have hle := norm_le_euclidNorm (w - z₀)
          have hR_def : R = euclidNorm (z l - z₀) + 1 := rfl
          linarith
        have h3 : euclidNormSq (z l - z₀) ≤ euclidNormSq (w - z₀) := by
          rw [← euclidNorm_sq (z l - z₀), ← euclidNorm_sq (w - z₀)]
          exact sq_le_sq'
            (by linarith [euclidNorm_nonneg (z l - z₀), euclidNorm_nonneg (w - z₀)]) h2
        exact h1.trans h3
    have hw₀_range : w₀ ∈ Set.range (γ l) := by
      rw [hγrange l]
      exact hw₀K.1
    obtain ⟨t₀, ht₀⟩ := hw₀_range
    have hcof_ne : cofactorVec (J (γ l t₀)) ≠ 0 := hreg (γ l t₀) (hγM l t₀)
    have hdot0 : dotProduct (γ l t₀ - z₀) (cofactorVec (J (γ l t₀))) = 0 := by
      have hmin_t : IsLocalMin (fun t ↦ euclidNormSq (γ l t - z₀)) t₀ := by
        refine Filter.Eventually.of_forall fun t ↦ ?_
        have hmemC : γ l t ∈ C := by
          change γ l t ∈ connectedComponentIn {w | g w = ε} (z l)
          rw [← hγrange l]
          exact ⟨t, rfl⟩
        simpa [ht₀] using hw₀_global (γ l t) hmemC
      have hderiv := hasDerivAt_euclidNormSq_sub (z₀ := z₀) (hγd l t₀)
      have hzero : 2 * dotProduct (γ l t₀ - z₀) (unitCofactorField J (γ l t₀)) = 0 :=
        IsLocalMin.hasDerivAt_eq_zero hmin_t hderiv
      have hnorm_pos : 0 < euclidNorm (cofactorVec (J (γ l t₀))) := euclidNorm_pos hcof_ne
      have hdot_unit : dotProduct (γ l t₀ - z₀) (unitCofactorField J (γ l t₀)) = 0 := by
        linarith
      have hscale : dotProduct (γ l t₀ - z₀) (unitCofactorField J (γ l t₀)) =
          (euclidNorm (cofactorVec (J (γ l t₀))))⁻¹ *
            dotProduct (γ l t₀ - z₀) (cofactorVec (J (γ l t₀))) := by
        simp [unitCofactorField_def, hcof_ne, dotProduct_smul, smul_eq_mul]
      rw [hscale] at hdot_unit
      exact (mul_eq_zero.1 hdot_unit).resolve_left (inv_ne_zero hnorm_pos.ne')
    refine ⟨t₀, hγM l t₀, hdot0, ?_⟩
    · -- Show `fderiv ℝ F (γ l t₀)` is bijective using regularity of `z₀` for `E l`.
      have hdot_neg : dotProduct (z₀ - γ l t₀) (cofactorVec (J (γ l t₀))) = 0 := by
        have heq : z₀ - γ l t₀ = -(γ l t₀ - z₀) := by abel
        rw [heq, neg_dotProduct, hdot0, neg_zero]
      obtain ⟨μ₀, hμ₀⟩ :=
        exists_transpose_mulVec_of_dotProduct_cofactorVec_eq_zero hcof_ne hdot_neg
      have hE_eq : E l (t₀, μ₀) = z₀ := by
        change γ l t₀ + (J (γ l t₀))ᵀ *ᵥ μ₀ = z₀
        rw [hμ₀]
        abel
      have hE_surj : Function.Surjective (fderiv ℝ (E l) (t₀, μ₀)) := by
        by_contra hns
        have hmem : z₀ ∈ ⋃ l' : Fin L, critSet l' :=
          Set.mem_iUnion.2 ⟨l, ⟨(t₀, μ₀), hns, hE_eq⟩⟩
        exact hz₀_reg hmem
      -- Show `fderiv ℝ F (γ l t₀)` is injective (hence bijective on finite-dimensional space).
      have hF_inj : Function.Injective (fderiv ℝ F (γ l t₀)) := by
        change Function.Injective (fderiv ℝ F (γ l t₀)).toLinearMap
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv
        rw [LinearMap.mem_ker] at hv
        change fderiv ℝ F (γ l t₀) v = 0 at hv
        have hF_diff : DifferentiableAt ℝ F (γ l t₀) :=
          hF_smooth.contDiffAt.differentiableAt (by simp)
        -- First `n` coordinates give `J (γ l t₀) *ᵥ v = 0`.
        have hJv : J (γ l t₀) *ᵥ v = 0 := by
          ext i
          let pi1 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i.castSucc
          let pi2 : (Fin n → ℝ) →L[ℝ] ℝ :=
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
          have hcomp : HasFDerivAt (fun w ↦ F w i.castSucc)
              (pi1.comp (fderiv ℝ F (γ l t₀))) (γ l t₀) :=
            pi1.hasFDerivAt.comp (γ l t₀) hF_diff.hasFDerivAt
          have hcomp' : HasFDerivAt (fun w ↦ F w i.castSucc)
              (pi2.comp ((J (γ l t₀)).mulVecLin.toContinuousLinearMap)) (γ l t₀) := by
            have heq : (fun w ↦ F w i.castSucc) = fun w ↦ g w i - ε i := by
              ext w; simp [F]
            rw [heq]
            exact (pi2.hasFDerivAt.comp (γ l t₀) (hJ (γ l t₀))).sub_const (ε i)
          have huniq := hcomp.unique hcomp'
          have heval := congrArg (fun L ↦ L v) huniq
          simp only [ContinuousLinearMap.comp_apply, pi1, pi2, ContinuousLinearMap.proj_apply,
            LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at heval
          change (J (γ l t₀) *ᵥ v) i = 0
          rw [← heval, hv]
          rfl
        obtain ⟨a, ha⟩ := (ker_eq_span_cofactorVec hcof_ne v).1 hJv
        -- Write `v = c • unitCofactorField J (γ l t₀)`.
        let c : ℝ := a * euclidNorm (cofactorVec (J (γ l t₀)))
        have hv_unit : v = c • unitCofactorField J (γ l t₀) := by
          have hnorm_ne : euclidNorm (cofactorVec (J (γ l t₀))) ≠ 0 :=
            (euclidNorm_pos hcof_ne).ne'
          simp only [unitCofactorField_def, hcof_ne, ↓reduceIte, smul_smul, c]
          rw [mul_assoc, mul_inv_cancel₀ hnorm_ne, mul_one, ha]
        -- Last coordinate gives `fderiv ℝ φ (γ l t₀) v = 0`.
        have hφv : fderiv ℝ φ (γ l t₀) v = 0 := by
          have hcomp : HasFDerivAt (fun w ↦ F w (Fin.last n))
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
                (Fin.last n)).comp (fderiv ℝ F (γ l t₀))) (γ l t₀) :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
              (Fin.last n)).hasFDerivAt.comp (γ l t₀) hF_diff.hasFDerivAt
          have hcomp' : HasFDerivAt (fun w ↦ F w (Fin.last n))
              (fderiv ℝ φ (γ l t₀)) (γ l t₀) := by
            have heq : (fun w ↦ F w (Fin.last n)) = φ := by ext w; simp [F]
            rw [heq]
            exact (hφ_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt
          have huniq := hcomp.unique hcomp'
          have heval := congrArg (fun L ↦ L v) huniq
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at heval
          rw [← heval, hv]
          rfl
        by_contra hv0
        have hc0 : c ≠ 0 := by
          intro hc
          apply hv0
          simp [hv_unit, hc]
        -- Compute `d/dt|_{t₀} φ (γ l t)` in two ways!
        have hφ_deriv1 : HasDerivAt (fun t ↦ φ (γ l t))
            (fderiv ℝ φ (γ l t₀) (unitCofactorField J (γ l t₀))) t₀ := by
          have hφd := (hφ_smooth.contDiffAt (x := γ l t₀)).differentiableAt (by simp)
          exact hφd.hasFDerivAt.comp_hasDerivAt t₀ (hγd l t₀)
        have hφ_deriv1_zero : fderiv ℝ φ (γ l t₀) (unitCofactorField J (γ l t₀)) = 0 := by
          rw [hv_unit, map_smul, smul_eq_mul] at hφv
          exact (mul_eq_zero.1 hφv).resolve_left hc0
        -- Identity: `φ (γ l t) = ⟨E l (t, μ₀) - z₀, cofactorVec (J (γ l t))⟩`.
        have hφ_eq : ∀ t : ℝ,
            φ (γ l t) = dotProduct (E l (t, μ₀) - z₀) (cofactorVec (J (γ l t))) := by
          intro t
          have hsub : E l (t, μ₀) - z₀ = (γ l t - z₀) + (J (γ l t))ᵀ *ᵥ μ₀ := by
            change (γ l t + (J (γ l t))ᵀ *ᵥ μ₀) - z₀ = _
            abel
          rw [hsub, add_dotProduct]
          have horth : dotProduct ((J (γ l t))ᵀ *ᵥ μ₀) (cofactorVec (J (γ l t))) = 0 := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
              mulVec_cofactorVec, zero_dotProduct]
          simp [φ, horth]
        have hE_diff : DifferentiableAt ℝ (E l) (t₀, μ₀) :=
          (hE_C1 l).contDiffAt.differentiableAt (by simp)
        let u' : Fin (n + 1) → ℝ := fderiv ℝ (E l) (t₀, μ₀) (1, 0)
        have hEt_deriv : HasDerivAt (fun t ↦ E l (t, μ₀) - z₀) u' t₀ := by
          have hpair : HasDerivAt (fun t : ℝ ↦ (t, μ₀)) (1, (0 : Fin n → ℝ)) t₀ :=
            (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ μ₀)
          exact (hE_diff.hasFDerivAt.comp_hasDerivAt t₀ hpair).sub_const z₀
        have hcof_diff : DifferentiableAt ℝ (fun t ↦ cofactorVec (J (γ l t))) t₀ := by
          have h1 : DifferentiableAt ℝ (fun w ↦ cofactorVec (J w)) (γ l t₀) :=
            (contDiff_cofactorVec hJ_smooth).contDiffAt.differentiableAt (by simp)
          exact h1.comp t₀ (hγd l t₀).differentiableAt
        have hv' := hcof_diff.hasDerivAt
        have hφ_deriv2 : HasDerivAt (fun t ↦ φ (γ l t))
            (dotProduct u' (cofactorVec (J (γ l t₀)))) t₀ := by
          have heq : (fun t ↦ φ (γ l t)) =
              fun t ↦ dotProduct (E l (t, μ₀) - z₀) (cofactorVec (J (γ l t))) :=
            funext hφ_eq
          rw [heq]
          have hd := hasDerivAt_dotProduct hEt_deriv hv'
          simpa [hE_eq, sub_self, zero_dotProduct, add_zero] using hd
        have hu'_orth : dotProduct u' (cofactorVec (J (γ l t₀))) = 0 :=
          (hφ_deriv2.unique hφ_deriv1).trans hφ_deriv1_zero
        obtain ⟨ν, hν⟩ :=
          exists_transpose_mulVec_of_dotProduct_cofactorVec_eq_zero hcof_ne hu'_orth
        -- Compute `fderiv ℝ (E l) (t₀, μ₀) (0, ν) = (J (γ l t₀))ᵀ *ᵥ ν`.
        have hEμ : fderiv ℝ (E l) (t₀, μ₀) (0, ν) = (J (γ l t₀))ᵀ *ᵥ ν := by
          have hlin : HasFDerivAt (fun μ : Fin n → ℝ ↦ E l (t₀, μ))
              ((J (γ l t₀))ᵀ.mulVecLin.toContinuousLinearMap) μ₀ := by
            have heq : (fun μ : Fin n → ℝ ↦ E l (t₀, μ)) =
                fun μ ↦ γ l t₀ + ((J (γ l t₀))ᵀ.mulVecLin.toContinuousLinearMap) μ := by
              ext μ; rfl
            rw [heq]
            exact ((J (γ l t₀))ᵀ.mulVecLin.toContinuousLinearMap).hasFDerivAt.const_add
              (γ l t₀)
          have hcomp : HasFDerivAt (fun μ : Fin n → ℝ ↦ E l (t₀, μ))
              ((fderiv ℝ (E l) (t₀, μ₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) μ₀ := by
            have hpair : HasFDerivAt (fun μ : Fin n → ℝ ↦ (t₀, μ))
                (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) μ₀ := by
              have h1 : HasFDerivAt (fun _ : Fin n → ℝ ↦ t₀)
                  (0 : (Fin n → ℝ) →L[ℝ] ℝ) μ₀ := hasFDerivAt_const t₀ μ₀
              have h2 : HasFDerivAt (fun μ : Fin n → ℝ ↦ μ)
                  (ContinuousLinearMap.id ℝ (Fin n → ℝ)) μ₀ := hasFDerivAt_id μ₀
              simpa [ContinuousLinearMap.inr] using h1.prodMk h2
            exact hE_diff.hasFDerivAt.comp μ₀ hpair
          have huniq := hcomp.unique hlin
          have heval := congrArg (fun L ↦ L ν) huniq
          have h1 : fderiv ℝ (E l) (t₀, μ₀) (0, ν) = ν ᵥ* J (γ l t₀) := by
            simpa [ContinuousLinearMap.inr_apply] using heval
          exact h1.trans (Matrix.mulVec_transpose (J (γ l t₀)) ν).symm
        -- Hence `(1, -ν) ∈ ker (fderiv ℝ (E l) (t₀, μ₀))`, contradicting injectivity!
        have hker : fderiv ℝ (E l) (t₀, μ₀) (1, -ν) = 0 := by
          have hsplit : ((1 : ℝ), -ν) = (1, (0 : Fin n → ℝ)) - (0, ν) := by
            ext <;> simp
          rw [hsplit, map_sub, hEμ]
          change u' - (J (γ l t₀))ᵀ *ᵥ ν = 0
          rw [hν, sub_self]
        have hE_inj : Function.Injective (fderiv ℝ (E l) (t₀, μ₀)) := by
          have hdim : Module.finrank ℝ (ℝ × (Fin n → ℝ)) =
              Module.finrank ℝ (Fin (n + 1) → ℝ) := by
            simp [Module.finrank_prod, add_comm]
          exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hE_surj
        have hzero_pair : ((1 : ℝ), -ν) = 0 :=
          hE_inj (hker.trans (map_zero _).symm)
        have : (1 : ℝ) = 0 := congrArg Prod.fst hzero_pair
        norm_num at this
      exact ⟨hF_inj, LinearMap.injective_iff_surjective.1 hF_inj⟩
  choose t htM htdot htBij using hmin
  refine ⟨z₀, fun l ↦ γ l (t l), ?_, fun l ↦ ⟨htM l, htdot l, htBij l⟩⟩
  intro l₁ l₂ heq
  dsimp only at heq
  by_contra hne
  have h1 : γ l₁ (t l₁) ∈ connectedComponentIn M (z l₁) := by
    change γ l₁ (t l₁) ∈ connectedComponentIn {w | g w = ε} (z l₁)
    rw [← hγrange l₁]; exact ⟨t l₁, rfl⟩
  have h2 : γ l₁ (t l₁) ∈ connectedComponentIn M (z l₂) := by
    change γ l₁ (t l₁) ∈ connectedComponentIn {w | g w = ε} (z l₂)
    rw [heq, ← hγrange l₂]; exact ⟨t l₂, rfl⟩
  have hcc : connectedComponentIn M (z l₁) = connectedComponentIn M (z l₂) :=
    (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
  exact hdist l₁ l₂ hne hcc

/-- Global ODE uniqueness for integral curves of `unitCofactorField J` on `M = {w | g w = ε}`. -/
private lemma eq_of_integral_curves_eq_at {n : ℕ}
    {g : (Fin (n + 1) → ℝ) → (Fin n → ℝ)}
    {J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ}
    (hJ_smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun z ↦ J z i j)
    {ε : Fin n → ℝ}
    (hreg : ∀ z, g z = ε → cofactorVec (J z) ≠ 0)
    {α β : ℝ → Fin (n + 1) → ℝ}
    (hαM : ∀ t, g (α t) = ε)
    (hαd : ∀ t, HasDerivAt α (unitCofactorField J (α t)) t)
    (hβd : ∀ t, HasDerivAt β (unitCofactorField J (β t)) t)
    {t₀ : ℝ} (h0 : α t₀ = β t₀) :
    ∀ t, α t = β t := by
  let S : Set ℝ := {t | α t = β t}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_iff_continuousAt.2 fun t ↦ (hαd t).continuousAt)
      (continuous_iff_continuousAt.2 fun t ↦ (hβd t).continuousAt)
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro a ha
    have ha_eq : α a = β a := ha
    have hV_smooth : ContDiffAt ℝ 1 (unitCofactorField J) (α a) :=
      (contDiffAt_unitCofactorField hJ_smooth (hreg (α a) (hαM a))).of_le (by simp)
    obtain ⟨K, U, hU_nhds, hLipU⟩ := hV_smooth.exists_lipschitzOnWith
    have hα_ev :
        ∀ᶠ t in 𝓝 a, HasDerivAt α (unitCofactorField J (α t)) t ∧ α t ∈ U := by
      filter_upwards [(hαd a).continuousAt.eventually hU_nhds] with t ht using ⟨hαd t, ht⟩
    have hβ_ev :
        ∀ᶠ t in 𝓝 a, HasDerivAt β (unitCofactorField J (β t)) t ∧ β t ∈ U := by
      have hUβ : U ∈ 𝓝 (β a) := ha_eq ▸ hU_nhds
      filter_upwards [(hβd a).continuousAt.eventually hUβ] with t ht using ⟨hβd t, ht⟩
    exact ODE_solution_unique_of_eventually (v := fun _ ↦ unitCofactorField J)
      (s := fun _ ↦ U) (K := K) (Eventually.of_forall fun _ ↦ hLipU) hα_ev hβ_ev ha_eq
  have huniv : S = Set.univ :=
    (isClopen_iff.1 ⟨hS_closed, hS_open⟩).resolve_left
      (Set.nonempty_iff_ne_empty.1 ⟨t₀, h0⟩)
  intro t
  have : t ∈ S := by rw [huniv]; trivial
  exact this

/-- Every global unit-speed integral curve `γ : ℝ → M` on a regular 1-manifold admits a convex
fundamental domain `D ⊆ ℝ` on which `γ` is injective and `γ '' D = Set.range γ`. -/
theorem exists_unit_curve_fundDomain {n : ℕ}
    {g : (Fin (n + 1) → ℝ) → (Fin n → ℝ)}
    {J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ}
    (hJ_smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun z ↦ J z i j)
    {ε : Fin n → ℝ}
    (hreg : ∀ z, g z = ε → cofactorVec (J z) ≠ 0)
    {γ : ℝ → Fin (n + 1) → ℝ}
    (hγM : ∀ t, g (γ t) = ε)
    (hγd : ∀ t, HasDerivAt γ (unitCofactorField J (γ t)) t) :
    ∃ D : Set ℝ, Convex ℝ D ∧ Set.InjOn γ D ∧ γ '' D = Set.range γ := by
  by_cases hinj : Function.Injective γ
  · exact ⟨Set.univ, convex_univ, hinj.injOn, Set.image_univ⟩
  · -- Non-injective curve is periodic: find its minimal positive period `T > 0`.
    have hper_of_eq : ∀ {a b : ℝ}, γ a = γ b → ∀ t, γ (t + (b - a)) = γ t := by
      intro a b hab
      let β : ℝ → Fin (n + 1) → ℝ := fun t ↦ γ (t + (b - a))
      have hβd : ∀ t, HasDerivAt β (unitCofactorField J (β t)) t := by
        intro t
        have hlin : HasDerivAt (fun u : ℝ ↦ u + (b - a)) 1 t :=
          (hasDerivAt_id t).add_const (b - a)
        simpa [β, Function.comp_def] using (hγd (t + (b - a))).scomp t hlin
      have hβa : β a = γ a := by
        simp [β, hab]
      exact eq_of_integral_curves_eq_at hJ_smooth hreg (fun t ↦ hγM (t + (b - a)))
        hβd hγd hβa
    let S : Set ℝ := {p : ℝ | 0 < p ∧ γ p = γ 0}
    have hS_ne : S.Nonempty := by
      unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨a, b, hab, hne⟩ := hinj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨b - a, sub_pos.2 hlt, ?_⟩
        simpa using hper_of_eq hab 0
      · refine ⟨a - b, sub_pos.2 hgt, ?_⟩
        simpa using hper_of_eq hab.symm 0
    -- Local injectivity at `0` (since `γ'(0) ≠ 0`) bounds `S` away from `0`.
    have hγ'0_ne : unitCofactorField J (γ 0) ≠ 0 := by
      intro h0
      have hsq := euclidNormSq_unitCofactorField (hreg (γ 0) (hγM 0))
      rw [h0] at hsq
      simp [euclidNormSq_def] at hsq
    have hnorm0 : 0 < ‖unitCofactorField J (γ 0)‖ := norm_pos_iff.2 hγ'0_ne
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - γ 0)) (𝓝[≠] 0)
        (𝓝 (unitCofactorField J (γ 0))) := by
      simpa [slope_def_module, sub_zero] using (hγd 0).tendsto_slope_zero
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • (γ t - γ 0) ≠ 0 :=
      hslope.eventually (isOpen_ne.mem_nhds hγ'0_ne)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδpos, hδ⟩ := hev
    have hS_lb : ∀ p ∈ S, δ ≤ p := by
      intro p ⟨hp_pos, hp_eq⟩
      by_contra hlt
      push Not at hlt
      have hdist : dist p 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hp_pos]
        exact hlt
      have hne0 := hδ hdist hp_pos.ne'
      simp [hp_eq] at hne0
    let T : ℝ := sInf S
    have hT_pos : 0 < T := lt_of_lt_of_le hδpos (le_csInf hS_ne hS_lb)
    have hγ_cont : Continuous γ :=
      continuous_iff_continuousAt.2 fun t ↦ (hγd t).continuousAt
    have hγT : γ T = γ 0 := by
      have hclosed : IsClosed {p : ℝ | δ ≤ p ∧ γ p = γ 0} :=
        isClosed_Ici.inter (isClosed_eq hγ_cont continuous_const)
      have hsub : S ⊆ {p : ℝ | δ ≤ p ∧ γ p = γ 0} :=
        fun p hp ↦ ⟨hS_lb p hp, hp.2⟩
      have hmem : T ∈ closure S := csInf_mem_closure hS_ne ⟨0, fun p hp ↦ hp.1.le⟩
      exact (closure_minimal hsub hclosed hmem).2
    have hT_per : ∀ t, γ (t + T) = γ t := by
      simpa [sub_zero] using hper_of_eq hγT.symm
    have hT_zmul : ∀ (k : ℤ) (t : ℝ), γ (t + k * T) = γ t := by
      intro k
      induction k using Int.induction_on with
      | zero => intro t; simp
      | succ n ih =>
        intro t
        push_cast
        have heq : t + ((n : ℝ) + 1) * T = (t + (n : ℝ) * T) + T := by ring
        rw [heq, hT_per]
        simpa using ih t
      | pred n ih =>
        intro t
        push_cast
        have heq : t + (-(n : ℝ) - 1) * T + T = t + (-(n : ℝ)) * T := by ring
        rw [← hT_per (t + (-(n : ℝ) - 1) * T), heq]
        simpa using ih t
    refine ⟨Ico 0 T, convex_Ico 0 T, ?_, ?_⟩
    · intro a ha b hb hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmemS : b - a ∈ S := ⟨sub_pos.2 hlt, by simpa using hper_of_eq hab 0⟩
        have hle : T ≤ b - a := csInf_le ⟨0, fun p hp ↦ hp.1.le⟩ hmemS
        linarith [ha.1, hb.2]
      · have hmemS : a - b ∈ S := ⟨sub_pos.2 hgt, by simpa using hper_of_eq hab.symm 0⟩
        have hle : T ≤ a - b := csInf_le ⟨0, fun p hp ↦ hp.1.le⟩ hmemS
        linarith [hb.1, ha.2]
    · apply Set.Subset.antisymm (Set.image_subset_range γ (Ico 0 T))
      rintro y ⟨t, rfl⟩
      let k : ℤ := ⌊t / T⌋
      let s : ℝ := t - k * T
      have hk_le : (k : ℝ) ≤ t / T := Int.floor_le (t / T)
      have hk_lt : t / T < (k : ℝ) + 1 := Int.lt_floor_add_one (t / T)
      have hs0 : 0 ≤ s := by
        have hmul : (k : ℝ) * T ≤ t := (le_div_iff₀ hT_pos).1 hk_le
        dsimp only [s]; linarith
      have hsT : s < T := by
        have hmul : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT_pos).1 hk_lt
        dsimp only [s]; linarith
      refine ⟨s, ⟨hs0, hsT⟩, ?_⟩
      have heq : t = s + k * T := by dsimp only [s]; ring
      rw [heq, hT_zmul]

/-! ### Section 2: Inductive Khovanskii Bound for Nonsingular Exponential Systems -/

private lemma totalDegree_finset_sum_le {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) (d : ℕ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg, neg_eq_neg_one_mul,
    show (-1 : MvPolynomial σ ℝ) = MvPolynomial.C (-1) by simp]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (le_max_left _ _)
    (((MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])).trans
      (le_max_right _ _)))

private lemma totalDegree_det_le {σ : Type*} {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (MvPolynomial σ ℝ)) (d : Fin m → ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d i) :
    M.det.totalDegree ≤ ∑ i, d i := by
  rw [Matrix.det_apply']
  refine totalDegree_finset_sum_le _ _ _ fun τ _ ↦ ?_
  have h1 : (((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ ℝ) * ∏ i, M (τ i) i).totalDegree ≤
      (∏ i, M (τ i) i).totalDegree := by
    rw [show ((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ ℝ) =
      MvPolynomial.C ((Equiv.Perm.sign τ : ℤ) : ℝ) by rw [map_intCast]]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])
  have hprod : ∀ (s : Finset (Fin m)), (∏ i ∈ s, M (τ i) i).totalDegree ≤ ∑ i ∈ s, d (τ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hM (τ a) a) ih)
  exact h1.trans ((hprod Finset.univ).trans (Equiv.sum_comp τ d).le)

private lemma card_le_of_inj_bound {α : Type*} {Z : Set α} {K : ℕ}
    (h : ∀ (m : ℕ) (a : Fin m → α), Function.Injective a → (∀ k, a k ∈ Z) → m ≤ K) :
    Z.Finite ∧ Z.ncard ≤ K := by
  have hfin : Z.Finite := by
    by_contra hinf
    obtain ⟨s, hsZ, hscard⟩ := Set.Infinite.exists_subset_card_eq hinf (K + 1)
    let e : Fin (K + 1) ≃ s := (s.equivFinOfCardEq hscard).symm
    have hle := h (K + 1) (fun k ↦ (e k).1) (fun _ _ heq ↦ e.injective (Subtype.ext heq))
      (fun k ↦ hsZ (e k).2)
    omega
  refine ⟨hfin, ?_⟩
  let e : Fin hfin.toFinset.card ≃ hfin.toFinset := hfin.toFinset.equivFin.symm
  rw [Set.ncard_eq_toFinset_card Z hfin]
  exact h hfin.toFinset.card (fun k ↦ (e k).1) (fun _ _ heq ↦ e.injective (Subtype.ext heq))
    (fun k ↦ (hfin.mem_toFinset).1 (e k).2)

private lemma exists_pos_neg_between_zeros {φ h c : ℝ → ℝ} {u v : ℝ}
    (huv : u < v) (hφu : φ u = 0) (hφv : φ v = 0)
    (hφ_deriv : ∀ t, HasDerivAt φ (c t * h t) t)
    (hc_pos : ∀ t, 0 < c t) (hhu : h u ≠ 0) :
    (∃ s₁ ∈ Ioo u v, 0 < h s₁) ∧ (∃ s₂ ∈ Ioo u v, h s₂ < 0) := by
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.2 fun t ↦ (hφ_deriv t).continuousAt
  have hmvt : ∀ {a b : ℝ}, a < b →
      ∃ ξ ∈ Ioo a b, c ξ * h ξ = (φ b - φ a) / (b - a) := fun hab ↦
    exists_hasDerivAt_eq_slope φ (fun t ↦ c t * h t) hab
      hφ_cont.continuousOn (fun t _ ↦ hφ_deriv t)
  have hslope : Tendsto (fun t : ℝ ↦ (t - u)⁻¹ * (φ t - φ u))
      (𝓝[>] u) (𝓝 (c u * h u)) := by
    have h1 := (hφ_deriv u).tendsto_slope_zero_right
    have h2 : Tendsto (fun t : ℝ ↦ t - u) (𝓝[>] u) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [sub_self] using
          ((tendsto_id (x := 𝓝 u)).sub_const u).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun _ ht ↦ sub_pos.2 ht
    exact (h1.comp h2).congr fun t ↦ by simp [smul_eq_mul, add_sub_cancel]
  rcases lt_or_gt_of_ne hhu with hneg | hpos
  · have hcu_neg : c u * h u < 0 := mul_neg_of_pos_of_neg (hc_pos u) hneg
    have hev1 : ∀ᶠ t in 𝓝[>] u, (t - u)⁻¹ * (φ t - φ u) < 0 :=
      hslope.eventually (Iio_mem_nhds hcu_neg)
    have hev2 : ∀ᶠ t in 𝓝[>] u, t ∈ Ioo u v := Ioo_mem_nhdsGT huv
    obtain ⟨s, hs_neg, hs_mem⟩ := (hev1.and hev2).exists
    have hφs_neg : φ s < 0 := by
      have hpos_inv : 0 < (s - u)⁻¹ := inv_pos.2 (sub_pos.2 hs_mem.1)
      rw [hφu, sub_zero] at hs_neg
      exact neg_of_mul_neg_right hs_neg hpos_inv.le
    obtain ⟨a₁, ha₁, ha₁eq⟩ := hmvt hs_mem.1
    obtain ⟨a₂, ha₂, ha₂eq⟩ := hmvt hs_mem.2
    have hha₁ : h a₁ < 0 := by
      have hrhs : (φ s - φ u) / (s - u) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (sub_pos.2 hs_mem.1)
      rw [← ha₁eq] at hrhs
      exact neg_of_mul_neg_right hrhs (hc_pos a₁).le
    have hha₂ : 0 < h a₂ := by
      have hrhs : 0 < (φ v - φ s) / (v - s) :=
        div_pos (by linarith) (sub_pos.2 hs_mem.2)
      rw [← ha₂eq] at hrhs
      exact pos_of_mul_pos_right hrhs (hc_pos a₂).le
    exact ⟨⟨a₂, ⟨hs_mem.1.trans ha₂.1, ha₂.2⟩, hha₂⟩,
      ⟨a₁, ⟨ha₁.1, ha₁.2.trans hs_mem.2⟩, hha₁⟩⟩
  · have hcu_pos : 0 < c u * h u := mul_pos (hc_pos u) hpos
    have hev1 : ∀ᶠ t in 𝓝[>] u, 0 < (t - u)⁻¹ * (φ t - φ u) :=
      hslope.eventually (Ioi_mem_nhds hcu_pos)
    have hev2 : ∀ᶠ t in 𝓝[>] u, t ∈ Ioo u v := Ioo_mem_nhdsGT huv
    obtain ⟨s, hs_pos, hs_mem⟩ := (hev1.and hev2).exists
    have hφs_pos : 0 < φ s := by
      have hpos_inv : 0 < (s - u)⁻¹ := inv_pos.2 (sub_pos.2 hs_mem.1)
      rw [hφu, sub_zero] at hs_pos
      exact pos_of_mul_pos_right hs_pos hpos_inv.le
    obtain ⟨a₁, ha₁, ha₁eq⟩ := hmvt hs_mem.1
    obtain ⟨a₂, ha₂, ha₂eq⟩ := hmvt hs_mem.2
    have hha₁ : 0 < h a₁ := by
      have hrhs : 0 < (φ s - φ u) / (s - u) :=
        div_pos (by linarith) (sub_pos.2 hs_mem.1)
      rw [← ha₁eq] at hrhs
      exact pos_of_mul_pos_right hrhs (hc_pos a₁).le
    have hha₂ : h a₂ < 0 := by
      have hrhs : (φ v - φ s) / (v - s) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (sub_pos.2 hs_mem.2)
      rw [← ha₂eq] at hrhs
      exact neg_of_mul_neg_right hrhs (hc_pos a₂).le
    exact ⟨⟨a₁, ⟨ha₁.1, ha₁.2.trans hs_mem.2⟩, hha₁⟩,
      ⟨a₂, ⟨hs_mem.1.trans ha₂.1, ha₂.2⟩, hha₂⟩⟩

/-- Continuous linear functional `v ↦ dotProduct u v`. -/
private noncomputable def dotCLM {m : ℕ} (u : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ dotProduct u v
      map_add' := fun v w ↦ dotProduct_add u v w
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }

@[simp]
private lemma dotCLM_apply {m : ℕ} (u v : Fin m → ℝ) : dotCLM u v = dotProduct u v := rfl

/-- Perturbs `K` pairwise distinct nonsingular zeros of `(g, φ) = 0` to a regular value `ε` of
`g`, preserving distinctness and nonsingularity. -/
private lemma exists_regular_perturb_zeros {n K : ℕ}
    {g : (Fin (n + 1) → ℝ) → (Fin n → ℝ)}
    {J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ}
    {φ : (Fin (n + 1) → ℝ) → ℝ}
    {gradPhi : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hJ : ∀ z, HasFDerivAt g ((J z).mulVecLin.toContinuousLinearMap) z)
    (hJ_smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun z ↦ J z i j)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hgradPhi : ∀ z, HasFDerivAt φ (dotCLM (gradPhi z)) z)
    (hgradPhi_cont : Continuous gradPhi)
    {a : Fin K → Fin (n + 1) → ℝ}
    (ha_inj : Function.Injective a)
    (ha_g : ∀ k, g (a k) = 0)
    (ha_φ : ∀ k, φ (a k) = 0)
    (ha_det : ∀ k, (snocRow (J (a k)) (gradPhi (a k))).det ≠ 0) :
    ∃ ε : Fin n → ℝ,
      (∀ z, g z = ε → cofactorVec (J z) ≠ 0) ∧
      ∃ b : Fin K → Fin (n + 1) → ℝ,
        Function.Injective b ∧
        ∀ k, g (b k) = ε ∧ φ (b k) = 0 ∧ (snocRow (J (b k)) (gradPhi (b k))).det ≠ 0 := by
  let Φ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun z ↦ Fin.snoc (α := fun _ ↦ ℝ) (g z) (φ z)
  have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    refine contDiff_pi.2 fun i ↦ ?_
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · have heq : (fun z ↦ Φ z (Fin.last n)) = φ := by ext z; simp [Φ]
      rw [heq]; exact hφ
    · have heq : (fun z ↦ Φ z k.castSucc) = fun z ↦ g z k := by ext z; simp [Φ]
      rw [heq]; exact (contDiff_apply ℝ (fun _ ↦ ℝ) k).comp hg
  have hΦ_fderiv : ∀ z, HasFDerivAt Φ
      ((snocRow (J z) (gradPhi z)).mulVecLin.toContinuousLinearMap) z := by
    intro z
    have hpi : (snocRow (J z) (gradPhi z)).mulVecLin.toContinuousLinearMap =
        ContinuousLinearMap.pi (fun i : Fin (n + 1) ↦
          Fin.lastCases (dotCLM (gradPhi z))
            (fun k : Fin n ↦
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
                ((J z).mulVecLin.toContinuousLinearMap)) i) := by
      ext v i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp [Matrix.mulVec, snocRow_last]
      · simp [Matrix.mulVec, snocRow_castSucc]
    rw [hpi]
    refine hasFDerivAt_pi.2 fun i ↦ ?_
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · have heq : (fun w ↦ Φ w (Fin.last n)) = φ := by ext w; simp [Φ]
      rw [heq]; simp only [Fin.lastCases_last]; exact hgradPhi z
    · have heq : (fun w ↦ Φ w k.castSucc) = fun w ↦ g w k := by ext w; simp [Φ]
      rw [heq]; simp only [Fin.lastCases_castSucc]
      let pk : (Fin n → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
      exact pk.hasFDerivAt.comp z (hJ z)
  have hdet_cont : Continuous (fun z ↦ (snocRow (J z) (gradPhi z)).det) := by
    have hentry : ∀ i j, Continuous (fun z ↦ snocRow (J z) (gradPhi z) i j) := fun i j ↦ by
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp only [snocRow_last]; exact (continuous_apply j).comp hgradPhi_cont
      · simp only [snocRow_castSucc]; exact (hJ_smooth k j).continuous
    exact (continuous_pi fun i ↦ continuous_pi fun j ↦ hentry i j).matrix_det
  -- Build local inverses on pairwise disjoint open neighborhoods of `a k`.
  have hloc : ∀ k : Fin K, ∃ r > 0, ∃ ψ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ),
      ∀ y ∈ Metric.ball (0 : Fin (n + 1) → ℝ) r,
        Φ (ψ y) = y ∧
        (snocRow (J (ψ y)) (gradPhi (ψ y))).det ≠ 0 ∧
        ∀ k', k' ≠ k → ψ y ≠ a k' ∧ dist (ψ y) (a k) < dist (a k) (a k') / 2 := by
    intro k
    let A := snocRow (J (a k)) (gradPhi (a k))
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.2 (ha_det k)
    let linEquiv : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
      LinearEquiv.ofLinearMap A.mulVecLin A⁻¹.mulVecLin
        (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit])
        (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit])
    let cle : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      linEquiv.toContinuousLinearEquiv
    have hcle_coe : (cle : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) =
        A.mulVecLin.toContinuousLinearMap := by ext v i; rfl
    have hΦa : Φ (a k) = 0 := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Φ, ha_φ k, ha_g k]
    have hΦ_at : ContDiffAt ℝ (⊤ : ℕ∞) Φ (a k) := hΦ_smooth.contDiffAt
    have hΦ_fd : HasFDerivAt Φ
        (cle : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) (a k) :=
      hcle_coe ▸ hΦ_fderiv (a k)
    let e := hΦ_at.toOpenPartialHomeomorph Φ hΦ_fd (by simp)
    have hsrc : a k ∈ e.source := hΦ_at.mem_toOpenPartialHomeomorph_source hΦ_fd (by simp)
    have h0_mem : (0 : Fin (n + 1) → ℝ) ∈ e.target := hΦa ▸ e.map_source hsrc
    have he_inv0 : e.symm 0 = a k := hΦa ▸ e.left_inv hsrc
    have hcont_symm : ContinuousAt e.symm 0 :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds h0_mem)
    have hdet_open : {z | (snocRow (J z) (gradPhi z)).det ≠ 0} ∈ 𝓝 (a k) :=
      (isOpen_ne.preimage hdet_cont).mem_nhds (ha_det k)
    have hsep_mem : ∀ k' : Fin K, k' ≠ k →
        {z | z ≠ a k' ∧ dist z (a k) < dist (a k) (a k') / 2} ∈ 𝓝 (a k) := by
      intro k' hne
      have hdpos : 0 < dist (a k) (a k') := dist_pos.2 fun h ↦ hne (ha_inj h).symm
      filter_upwards [Metric.ball_mem_nhds (a k) (half_pos hdpos)] with z hz
      rw [Metric.mem_ball] at hz
      exact ⟨fun h ↦ by rw [h, dist_comm] at hz; linarith, hz⟩
    let goodSet : Set (Fin (n + 1) → ℝ) :=
      {z | (snocRow (J z) (gradPhi z)).det ≠ 0} ∩
        ⋂ k' ∈ (Finset.univ.filter (· ≠ k)),
          {z | z ≠ a k' ∧ dist z (a k) < dist (a k) (a k') / 2}
    have hnhds_a : goodSet ∈ 𝓝 (a k) := Filter.inter_mem hdet_open <|
      (Filter.biInter_finset_mem _).2 fun k' hk' ↦ hsep_mem k' (Finset.mem_filter.1 hk').2
    have hnhds_0 : e.target ∩ e.symm ⁻¹' goodSet ∈ 𝓝 (0 : Fin (n + 1) → ℝ) :=
      Filter.inter_mem (e.open_target.mem_nhds h0_mem)
        (hcont_symm.preimage_mem_nhds (by simpa [he_inv0] using hnhds_a))
    obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.1 hnhds_0
    refine ⟨r, hrpos, e.symm, fun y hy ↦ ?_⟩
    obtain ⟨hy_tgt, hy_det, hy_sep⟩ := hrsub hy
    refine ⟨e.right_inv hy_tgt, hy_det, fun k' hne ↦ ?_⟩
    exact Set.mem_iInter₂.1 hy_sep k' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
  choose r hrpos ψ hψ using hloc
  have hR : ∃ R > 0, ∀ k : Fin K, R ≤ r k := by
    by_cases hK : K = 0
    · subst hK; exact ⟨1, one_pos, fun k ↦ Fin.elim0 k⟩
    · have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
        Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hK⟩⟩
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ r hne
      exact ⟨r k₀, hrpos k₀, fun k ↦ hk₀ k (Finset.mem_univ k)⟩
  obtain ⟨R, hRpos, hRle⟩ := hR
  have hdense : Dense (g '' {z | ¬ Function.Surjective (fderiv ℝ g z)})ᶜ :=
    hg.dense_compl_image_criticalPoints (by simp)
  obtain ⟨ε, hε_ball, hε_reg⟩ :=
    hdense.inter_open_nonempty (Metric.ball (0 : Fin n → ℝ) R) Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self hRpos⟩
  have hreg_ε : ∀ z, g z = ε → cofactorVec (J z) ≠ 0 := by
    intro z hgz
    have hsurj : Function.Surjective (fderiv ℝ g z) := by
      by_contra hns; exact hε_reg ⟨z, hns, hgz⟩
    rw [(hJ z).fderiv] at hsurj
    exact (cofactorVec_ne_zero_iff_surjective (J z)).2 hsurj
  let yε : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) ε 0
  have hyε_ball : ∀ k, yε ∈ Metric.ball (0 : Fin (n + 1) → ℝ) (r k) := by
    intro k
    rw [Metric.mem_ball, dist_zero_right] at hε_ball ⊢
    refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hε_ball (hRle k))
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg ε)]
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [yε]
    · simpa [yε] using norm_le_pi_norm ε j
  refine ⟨ε, hreg_ε, fun k ↦ ψ k yε, ?_, fun k ↦ ?_⟩
  · intro k₁ k₂ heq
    dsimp only at heq
    by_contra hne
    have h1 := ((hψ k₁ yε (hyε_ball k₁)).2.2 k₂ (Ne.symm hne)).2
    have h2 := ((hψ k₂ yε (hyε_ball k₂)).2.2 k₁ hne).2
    have htri : dist (a k₁) (a k₂) ≤
        dist (a k₁) (ψ k₁ yε) + dist (ψ k₁ yε) (a k₂) := dist_triangle _ _ _
    rw [dist_comm (a k₁) (ψ k₁ yε), heq] at htri
    rw [heq] at h1
    rw [dist_comm (a k₂) (a k₁)] at h2
    linarith
  · obtain ⟨hΦeq, hdet_ne, _⟩ := hψ k yε (hyε_ball k)
    refine ⟨?_, ?_, hdet_ne⟩
    · ext i; simpa [Φ, yε] using congrFun hΦeq i.castSucc
    · simpa [Φ, yε] using congrFun hΦeq (Fin.last n)

/-- Bounds the number of pairwise distinct connected components of a regular level set
`{w | ∀ i, evalExpPoly hr (Q i) w = ε i}` by the nonsingular zero bound for degree
`n * (d + 1) + 1`. -/
private lemma card_le_of_distinct_components {n r d L K_aux : ℕ} (hr : r ≤ n + 1)
    {Q : Fin n → MvPolynomial (Fin (n + 1) ⊕ Fin r) ℝ} (hQdeg : ∀ i, (Q i).totalDegree ≤ d)
    (hK_aux : ∀ (P : Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Fin r) ℝ),
      (∀ i, (P i).totalDegree ≤ n * (d + 1) + 1) →
      ({x | (∀ i, evalExpPoly hr (P i) x = 0) ∧ (expJacobian hr P x).det ≠ 0}).Finite ∧
      ({x | (∀ i, evalExpPoly hr (P i) x = 0) ∧ (expJacobian hr P x).det ≠ 0}).ncard ≤ K_aux)
    {ε : Fin n → ℝ}
    (hreg : ∀ z, (fun i ↦ evalExpPoly hr (Q i) z) = ε → cofactorVec (expJacobian hr Q z) ≠ 0)
    {z : Fin L → Fin (n + 1) → ℝ}
    (hzM : ∀ l, (fun i ↦ evalExpPoly hr (Q i) (z l)) = ε)
    (hdist : ∀ l₁ l₂, l₁ ≠ l₂ →
      connectedComponentIn {w | (fun i ↦ evalExpPoly hr (Q i) w) = ε} (z l₁) ≠
      connectedComponentIn {w | (fun i ↦ evalExpPoly hr (Q i) w) = ε} (z l₂)) :
    L ≤ K_aux := by
  obtain ⟨z₀, p, hp_inj, hp_prop⟩ := exists_morse_sard_normal_zeros
    (contDiff_pi.2 fun i ↦ contDiff_evalExpPoly hr (Q i)) (hasFDerivAt_evalExpPoly_pi hr Q)
    (fun i j ↦ contDiff_evalExpPoly hr (partialExpPoly j (Q i))) hreg hzM hdist
  let Nmat : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1) ⊕ Fin r) ℝ) :=
    Matrix.of fun a b ↦ Fin.lastCases (MvPolynomial.X (Sum.inl b) - MvPolynomial.C (z₀ b))
      (fun k ↦ partialExpPoly b (Q k)) a
  let Nsys : Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Fin r) ℝ :=
    Fin.snoc (fun i ↦ Q i - MvPolynomial.C (ε i)) Nmat.det
  have hNdeg : ∀ i, (Nsys i).totalDegree ≤ n * (d + 1) + 1 := fun i ↦ by
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · let degRow : Fin (n + 1) → ℕ := Fin.snoc (fun _ : Fin n ↦ d + 1) 1
      have hMdeg : ∀ a b, (Nmat a b).totalDegree ≤ degRow a := fun a b ↦ by
        refine Fin.lastCases ?_ (fun k ↦ ?_) a
        · simp only [Nmat, Matrix.of_apply, Fin.lastCases_last, degRow, Fin.snoc_last]
          exact (totalDegree_sub_le _ _).trans (max_le (MvPolynomial.totalDegree_X _).le (by simp))
        · simp only [Nmat, Matrix.of_apply, Fin.lastCases_castSucc, degRow, Fin.snoc_castSucc]
          exact (totalDegree_partialExpPoly_le b (Q k)).trans (Nat.add_le_add_right (hQdeg k) 1)
      have hsum : ∑ a : Fin (n + 1), degRow a = n * (d + 1) + 1 := by
        rw [Fin.sum_univ_castSucc]; simp [degRow]
      simpa only [Nsys, Fin.snoc_last] using (totalDegree_det_le Nmat degRow hMdeg).trans hsum.le
    · simp only [Nsys, Fin.snoc_castSucc]
      have h1 : (Q k - MvPolynomial.C (ε k)).totalDegree ≤ d :=
        (totalDegree_sub_le _ _).trans (max_le (hQdeg k) (by simp))
      have hn1 : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) k.isLt
      exact h1.trans (by nlinarith)
  have hNeval_last : ∀ w, evalExpPoly hr Nmat.det w =
      dotProduct (w - z₀) (cofactorVec (expJacobian hr Q w)) := fun w ↦ by
    rw [dotProduct_cofactorVec, evalExpPoly_def, Matrix.det_apply', Matrix.det_apply', map_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_mul, map_intCast, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    refine Fin.lastCases ?_ (fun k ↦ ?_) (τ i) <;>
      simp [Nmat, snocRow_last, snocRow_castSucc, expJacobian_def, evalExpPoly_def]
  have hNsys_eq : (fun w i ↦ evalExpPoly hr (Nsys i) w) =
      fun w ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ evalExpPoly hr (Q i) w - ε i)
        (dotProduct (w - z₀) (cofactorVec (expJacobian hr Q w))) := by
    ext w i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp only [Nsys, Fin.snoc_last, hNeval_last]
    · simp [Nsys, Fin.snoc_castSucc, evalExpPoly_sub, evalExpPoly_C]
  have hZ_bound := hK_aux Nsys hNdeg
  have hp_mem : ∀ l : Fin L,
      (∀ i, evalExpPoly hr (Nsys i) (p l) = 0) ∧ (expJacobian hr Nsys (p l)).det ≠ 0 := by
    intro l
    obtain ⟨hpM, hpdot, hpBij⟩ := hp_prop l
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [congrFun (congrFun hNsys_eq (p l)) i]
      refine Fin.lastCases (by simpa using hpdot) (fun k ↦ ?_) i
      simp [congrFun hpM k]
    · have hf1 := hasFDerivAt_evalExpPoly_pi hr Nsys (p l)
      rw [hNsys_eq] at hf1
      rw [hf1.fderiv] at hpBij
      intro hdet0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
      exact hv_ne (hpBij.1 (by simpa [Matrix.mulVecLin_apply] using hv0))
  have hsub : Set.range p ⊆ {w | (∀ i, evalExpPoly hr (Nsys i) w = 0) ∧
      (expJacobian hr Nsys w).det ≠ 0} := by rintro _ ⟨l, rfl⟩; exact hp_mem l
  have h1 := Set.ncard_le_ncard hsub hZ_bound.1
  have h2 : (Set.range p).ncard = L := by
    rw [Set.ncard_range_of_injective hp_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- **Khovanskii's Uniform Nonsingular Fewnomial Bound**: for all `r ≤ n` and `d`, there exists
`K : ℕ` bounding the cardinality of `{x ∈ ℝ^n | P x = 0 ∧ det J_P(x) ≠ 0}` uniformly over
`n × n` exponential-polynomial systems of Pfaffian length `r` and total degree `≤ d`. -/
theorem exists_khovanskii_nonsingular_bound (n r d : ℕ) (hr : r ≤ n) :
    ∃ K : ℕ, ∀ (P : Fin n → MvPolynomial (Fin n ⊕ Fin r) ℝ),
      (∀ i, (P i).totalDegree ≤ d) →
      let Z : Set (Fin n → ℝ) :=
        {x | (∀ i, evalExpPoly hr (P i) x = 0) ∧ (expJacobian hr P x).det ≠ 0}
      Z.Finite ∧ Z.ncard ≤ K := by
  induction r generalizing n d with
  | zero =>
    obtain ⟨K, hK⟩ := exists_khovanskii_bound_zero n d
    refine ⟨K, fun P hdeg ↦ ?_⟩
    let e : Fin n ⊕ Fin 0 ≃ Fin n := Equiv.sumEmpty (Fin n) (Fin 0)
    let Q : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦ MvPolynomial.rename e (P i)
    have hQdeg : ∀ i, (Q i).totalDegree ≤ d :=
      fun i ↦ (MvPolynomial.totalDegree_rename_le e (P i)).trans (hdeg i)
    have heval : ∀ (R : MvPolynomial (Fin n ⊕ Fin 0) ℝ) (x : Fin n → ℝ),
        MvPolynomial.eval x (MvPolynomial.rename e R) = evalExpPoly hr R x := by
      intro R x
      rw [evalExpPoly_def, MvPolynomial.eval_rename]
      refine congrArg (fun f ↦ MvPolynomial.eval f R) (funext fun s ↦ ?_)
      rcases s with j | j
      · rfl
      · exact Fin.elim0 j
    have hjac : ∀ x,
        Matrix.of (fun i j : Fin n ↦ MvPolynomial.eval x (MvPolynomial.pderiv j (Q i))) =
        expJacobian hr P x := by
      intro x
      ext i j
      simp only [Matrix.of_apply, expJacobian_def, partialExpPoly_def, Nat.not_lt_zero, ↓reduceDIte,
        add_zero, Q]
      have hj : j = e (Sum.inl j) := rfl
      rw [hj, MvPolynomial.pderiv_rename e.injective (Sum.inl j) (P i)]
      exact heval _ x
    have hset : {x : Fin n → ℝ | (∀ i, evalExpPoly hr (P i) x = 0) ∧
          (expJacobian hr P x).det ≠ 0} =
        {x : Fin n → ℝ | (∀ i, MvPolynomial.eval x (Q i) = 0) ∧
          (Matrix.of fun i j ↦
            MvPolynomial.eval x (MvPolynomial.pderiv j (Q i))).det ≠ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, hjac x]
      exact and_congr (forall_congr' fun i ↦ by rw [heval (P i) x]) Iff.rfl
    dsimp only; rw [hset]; exact hK Q hQdeg
  | succ r ih =>
    have hr' : r ≤ n + 1 := by omega
    have hr_lt_n : r < n := by omega
    have hr_lt_n1 : r < n + 1 := by omega
    obtain ⟨K_aux, hK_aux⟩ := ih (n + 1) (n * (d + 1) + 1) hr'
    refine ⟨2 * K_aux, fun P hdeg ↦ ?_⟩
    dsimp only
    refine card_le_of_inj_bound fun K a ha_inj ha_mem ↦ ?_
    -- Lift `Fin n ⊕ Fin (r + 1) → Fin (n + 1) ⊕ Fin r`, sending `inr last ↦ inl last`.
    let liftVar : Fin n ⊕ Fin (r + 1) → Fin (n + 1) ⊕ Fin r :=
      Sum.elim (fun i ↦ Sum.inl i.castSucc)
        (Fin.lastCases (Sum.inl (Fin.last n)) Sum.inr)
    let Q : Fin n → MvPolynomial (Fin (n + 1) ⊕ Fin r) ℝ :=
      fun i ↦ MvPolynomial.rename liftVar (P i)
    have hQdeg : ∀ i, (Q i).totalDegree ≤ d :=
      fun i ↦ (MvPolynomial.totalDegree_rename_le liftVar (P i)).trans (hdeg i)
    let g : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun z i ↦ evalExpPoly hr' (Q i) z
    let J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ := expJacobian hr' Q
    let idxR : Fin (n + 1) := ⟨r, hr_lt_n1⟩
    let idxRn : Fin n := ⟨r, hr_lt_n⟩
    have hidxR_ne_last : idxR ≠ Fin.last n := by
      intro h
      have hval := congrArg Fin.val h
      simp [idxR] at hval
      omega
    let φ : (Fin (n + 1) → ℝ) → ℝ := fun z ↦ z (Fin.last n) * Real.exp (-z idxR) - 1
    let rowPhi : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
      fun z ↦ Pi.single (Fin.last n) (1 : ℝ) - z (Fin.last n) • Pi.single idxR (1 : ℝ)
    let gradPhi : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
      fun z ↦ Real.exp (-z idxR) • rowPhi z
    have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
      contDiff_pi.2 fun i ↦ contDiff_evalExpPoly hr' (Q i)
    have hJ_fderiv : ∀ z, HasFDerivAt g ((J z).mulVecLin.toContinuousLinearMap) z :=
      fun z ↦ hasFDerivAt_evalExpPoly_pi hr' Q z
    have hJ_smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun z ↦ J z i j :=
      fun i j ↦ contDiff_evalExpPoly hr' (partialExpPoly j (Q i))
    have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin (n + 1) → ℝ ↦ z (Fin.last n)) :=
        contDiff_apply ℝ (fun _ ↦ ℝ) (Fin.last n)
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin (n + 1) → ℝ ↦ Real.exp (-z idxR)) :=
        Real.contDiff_exp.comp ((contDiff_apply ℝ (fun _ ↦ ℝ) idxR).neg)
      exact (h1.mul h2).sub contDiff_const
    have hgradPhi_fderiv : ∀ z, HasFDerivAt φ (dotCLM (gradPhi z)) z := by
      intro z
      let pLast : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      let pR : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) idxR
      have h1 : HasFDerivAt (fun w : Fin (n + 1) → ℝ ↦ w (Fin.last n)) pLast z :=
        pLast.hasFDerivAt
      have h2 : HasFDerivAt (fun w : Fin (n + 1) → ℝ ↦ Real.exp (-w idxR))
          ((-Real.exp (-z idxR)) • pR) z := by
        have hneg : HasFDerivAt (fun w : Fin (n + 1) → ℝ ↦ -w idxR) (-pR) z :=
          pR.hasFDerivAt.neg
        have hexp := (Real.hasDerivAt_exp (-z idxR)).comp_hasFDerivAt z hneg
        rw [smul_neg, ← neg_smul] at hexp
        exact hexp
      have hprod := (h1.mul h2).sub_const 1
      convert hprod using 1
      ext v
      simp only [dotCLM_apply, gradPhi, rowPhi, smul_dotProduct, sub_dotProduct,
        single_dotProduct, one_mul, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        pLast, pR, smul_eq_mul]
      ring
    have hgradPhi_cont : Continuous gradPhi := by
      have h1 : Continuous (fun z : Fin (n + 1) → ℝ ↦ Real.exp (-z idxR)) :=
        Real.continuous_exp.comp ((continuous_apply idxR).neg)
      have h2 : Continuous rowPhi :=
        continuous_const.sub ((continuous_apply (Fin.last n)).smul continuous_const)
      exact h1.smul h2
    -- Lift the `K` zeros `a k` to `aL k = Fin.snoc (a k) (exp (a k r))`.
    let liftPt : (Fin n → ℝ) → (Fin (n + 1) → ℝ) :=
      fun x ↦ Fin.snoc (α := fun _ ↦ ℝ) x (Real.exp (x idxRn))
    have hlift_eval : ∀ i x, g (liftPt x) i = evalExpPoly hr (P i) x := by
      intro i x
      simp only [g, Q, evalExpPoly_def, MvPolynomial.eval_rename]
      refine congrArg (fun f ↦ MvPolynomial.eval f (P i)) (funext fun s ↦ ?_)
      rcases s with j | j
      · simp [liftVar, liftPt]
      · refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp [liftVar, liftPt, idxRn]
        · simp only [liftVar, Fin.lastCases_castSucc, Sum.elim_inr, Function.comp_apply, liftPt]
          congr 1
          exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) (Real.exp (x idxRn)) x
            ⟨k.1, k.2.trans hr_lt_n⟩
    have hlift_fderiv : ∀ x, HasFDerivAt liftPt
        (ContinuousLinearMap.pi fun j : Fin (n + 1) ↦
          Fin.lastCases
            (Real.exp (x idxRn) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) idxRn)
            (fun i : Fin n ↦
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) j) x := by
      intro x
      refine hasFDerivAt_pi.2 fun j ↦ ?_
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · have heq : (fun y ↦ liftPt y (Fin.last n)) = fun y ↦ Real.exp (y idxRn) := by
          ext y; simp [liftPt]
        rw [heq]; simp only [Fin.lastCases_last]
        let pRn : (Fin n → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) idxRn
        exact (Real.hasDerivAt_exp (x idxRn)).comp_hasFDerivAt x pRn.hasFDerivAt
      · have heq : (fun y ↦ liftPt y i.castSucc) = fun y ↦ y i := by
          ext y; simp [liftPt]
        rw [heq]; simp only [Fin.lastCases_castSucc]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
    let aL : Fin K → Fin (n + 1) → ℝ := fun k ↦ liftPt (a k)
    have haL_inj : Function.Injective aL := by
      intro k₁ k₂ heq
      apply ha_inj
      ext i
      simpa [aL, liftPt] using congrFun heq i.castSucc
    have haL_g : ∀ k, g (aL k) = 0 := by
      intro k; ext i
      rw [hlift_eval i (a k)]
      exact (ha_mem k).1 i
    have haL_φ : ∀ k, φ (aL k) = 0 := by
      intro k
      have hRval : aL k idxR = a k idxRn := by
        have hcast : idxR = idxRn.castSucc := rfl
        simp [aL, liftPt, hcast]
      have hLval : aL k (Fin.last n) = Real.exp (a k idxRn) := by simp [aL, liftPt]
      simp only [φ, hRval, hLval, ← Real.exp_add, add_neg_cancel, Real.exp_zero, sub_self]
    have haL_det : ∀ k, (snocRow (J (aL k)) (gradPhi (aL k))).det ≠ 0 := by
      intro k
      have hinj : Function.Injective (snocRow (J (aL k)) (gradPhi (aL k))).mulVecLin := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro w hw
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
        have hlast : dotProduct (gradPhi (aL k)) w = 0 := by
          simpa [Matrix.mulVec, snocRow_last] using congrFun hw (Fin.last n)
        have hLval : aL k (Fin.last n) = Real.exp (a k idxRn) := by simp [aL, liftPt]
        have hw_last : w (Fin.last n) = Real.exp (a k idxRn) * w idxR := by
          simp only [gradPhi, rowPhi, smul_dotProduct, sub_dotProduct, single_dotProduct,
            one_mul, smul_eq_mul, hLval] at hlast
          have h1 := (mul_eq_zero.1 hlast).resolve_left (Real.exp_pos _).ne'
          linarith
        let v : Fin n → ℝ := Fin.init w
        have hv_eq : w = Fin.snoc (α := fun _ ↦ ℝ) v (Real.exp (a k idxRn) * v idxRn) := by
          ext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp only [Fin.snoc_last, hw_last]; congr 1
          · simp [v, Fin.init]
        -- Chain rule on `g ∘ liftPt = fun x i ↦ evalExpPoly hr (P i) x`.
        have hchain1 := (hJ_fderiv (aL k)).comp (a k) (hlift_fderiv (a k))
        have hchain2 : HasFDerivAt (g ∘ liftPt)
            ((expJacobian hr P (a k)).mulVecLin.toContinuousLinearMap) (a k) := by
          have heq : g ∘ liftPt = fun x i ↦ evalExpPoly hr (P i) x := by
            ext x i; exact hlift_eval i x
          rw [heq]; exact hasFDerivAt_evalExpPoly_pi hr P (a k)
        have huniq := congrArg (fun L ↦ L v) (hchain1.unique hchain2)
        have hJw : J (aL k) *ᵥ w = 0 := by
          ext i; simpa [Matrix.mulVec, snocRow_castSucc] using congrFun hw i.castSucc
        have hPv : expJacobian hr P (a k) *ᵥ v = 0 := by
          have harg : (ContinuousLinearMap.pi fun j : Fin (n + 1) ↦
              Fin.lastCases
                (Real.exp (a k idxRn) •
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) idxRn)
                (fun i : Fin n ↦
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) j)
              v = w := by
            rw [hv_eq]; ext j
            refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [smul_eq_mul]
          simp only [ContinuousLinearMap.comp_apply, harg,
            LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at huniq
          rw [← huniq, hJw]
        have hPdet : (expJacobian hr P (a k)).det ≠ 0 := (ha_mem k).2
        have hv0 : v = 0 := by
          have hunit : IsUnit (expJacobian hr P (a k)).det := isUnit_iff_ne_zero.2 hPdet
          have hmul := congrArg ((expJacobian hr P (a k))⁻¹ *ᵥ ·) hPv
          simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using hmul
        rw [hv_eq, hv0]; ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
      intro hdet0
      obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
      exact hw_ne (hinj (by simpa [Matrix.mulVecLin_apply] using hw0))
    -- Perturb to a regular value `ε` of `g`.
    obtain ⟨ε, hreg_ε, b, hb_inj, hb_prop⟩ := exists_regular_perturb_zeros
      hg_smooth hJ_fderiv hJ_smooth hφ_smooth hgradPhi_fderiv hgradPhi_cont
      haL_inj haL_g haL_φ haL_det
    -- Group `b k` by connected components of `M = {w | g w = ε}`.
    let M : Set (Fin (n + 1) → ℝ) := {w | g w = ε}
    let S_cc : Finset (Set (Fin (n + 1) → ℝ)) :=
      Finset.univ.image (fun k : Fin K ↦ connectedComponentIn M (b k))
    let L : ℕ := S_cc.card
    let eCC : Fin L ≃ S_cc := S_cc.equivFin.symm
    have hrep : ∀ l : Fin L, ∃ k : Fin K, connectedComponentIn M (b k) = (eCC l).1 := by
      intro l
      obtain ⟨k, _, hk⟩ := Finset.mem_image.1 (eCC l).2
      exact ⟨k, hk⟩
    choose kRep hkRep using hrep
    let z : Fin L → Fin (n + 1) → ℝ := fun l ↦ b (kRep l)
    have hzM : ∀ l, g (z l) = ε := fun l ↦ (hb_prop (kRep l)).1
    have hdist : ∀ l₁ l₂, l₁ ≠ l₂ →
        connectedComponentIn M (z l₁) ≠ connectedComponentIn M (z l₂) := by
      intro l₁ l₂ hne heq
      apply hne; apply eCC.injective; apply Subtype.ext
      rw [← hkRep l₁, ← hkRep l₂]; exact heq
    -- Step A: Bound `L ≤ K_aux` using `exists_morse_sard_normal_zeros`.
    have hL_le : L ≤ K_aux :=
      card_le_of_distinct_components hr' hQdeg hK_aux hreg_ε hzM hdist
    -- Step B: Bound `K - L ≤ K_aux` using arc decomposition and 1D Morse–Sard on `Hpoly`.
    have hKL_le : K - L ≤ K_aux := by
      classical
      choose γ hγ0 hγM hγd hγC1 hγrange using fun l : Fin L ↦
        exists_global_unit_curve hg_smooth hJ_fderiv hJ_smooth hreg_ε (hzM l)
      choose D hDconv hDinj hDimg using fun l : Fin L ↦
        exists_unit_curve_fundDomain hJ_smooth hreg_ε (hγM l) (hγd l)
      -- Partition `Fin K` across the `L` components.
      let I : Fin L → Finset (Fin K) :=
        fun l ↦ Finset.univ.filter fun k ↦ b k ∈ Set.range (γ l)
      have hI_nonempty : ∀ l : Fin L, 1 ≤ (I l).card := fun l ↦
        Finset.one_le_card.2 ⟨kRep l, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [hγrange l]; exact mem_connectedComponentIn (hzM l)⟩⟩
      have hI_disj : Pairwise fun l₁ l₂ ↦ Disjoint (I l₁) (I l₂) := by
        intro l₁ l₂ hne
        rw [Finset.disjoint_left]
        intro k hk₁ hk₂
        have h1 : b k ∈ connectedComponentIn M (z l₁) := by
          rw [← hγrange l₁]; exact (Finset.mem_filter.1 hk₁).2
        have h2 : b k ∈ connectedComponentIn M (z l₂) := by
          rw [← hγrange l₂]; exact (Finset.mem_filter.1 hk₂).2
        exact hdist l₁ l₂ hne
          ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm)
      have hI_cover : Finset.univ.biUnion I = (Finset.univ : Finset (Fin K)) := by
        ext k
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        have hmemS : connectedComponentIn M (b k) ∈ S_cc :=
          Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩
        let l : Fin L := eCC.symm ⟨connectedComponentIn M (b k), hmemS⟩
        refine ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ k, ?_⟩⟩
        rw [hγrange l]
        change b k ∈ connectedComponentIn M (z l)
        have hcc_eq : connectedComponentIn M (z l) = connectedComponentIn M (b k) := by
          change connectedComponentIn M (b (kRep l)) = _; rw [hkRep l]; simp [l]
        rw [hcc_eq]; exact mem_connectedComponentIn (hb_prop k).1
      have hsum_I : ∑ l : Fin L, (I l).card = K := by
        have hcard := Finset.card_biUnion (s := (Finset.univ : Finset (Fin L)))
          (t := I) (fun _ _ _ _ hne ↦ hI_disj hne)
        rw [hI_cover, Finset.card_univ, Fintype.card_fin] at hcard; exact hcard.symm
      have hsum_sub : ∑ l : Fin L, ((I l).card - 1) = K - L := by
        have h1 : ∑ l : Fin L, ((I l).card - 1) + ∑ _l : Fin L, 1 =
            ∑ l : Fin L, (I l).card := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ ↦ Nat.sub_add_cancel (hI_nonempty l)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one] at h1
        omega
      -- Define `Hpoly` (degree `≤ n*(d + 1) + 1`) and `h w = evalExpPoly hr' Hpoly w`.
      let Jpoly : Matrix (Fin n) (Fin (n + 1)) (MvPolynomial (Fin (n + 1) ⊕ Fin r) ℝ) :=
        Matrix.of fun i j ↦ partialExpPoly j (Q i)
      let rowH : Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Fin r) ℝ :=
        fun j ↦ (if j = Fin.last n then 1 else 0) -
          if j = idxR then MvPolynomial.X (Sum.inl (Fin.last n)) else 0
      let Hmat : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1) ⊕ Fin r) ℝ) :=
        Matrix.of fun a b ↦ Fin.lastCases (rowH b) (fun k ↦ Jpoly k b) a
      let Hpoly : MvPolynomial (Fin (n + 1) ⊕ Fin r) ℝ := Hmat.det
      let h : (Fin (n + 1) → ℝ) → ℝ := fun w ↦ evalExpPoly hr' Hpoly w
      have hHdeg : Hpoly.totalDegree ≤ n * (d + 1) + 1 := by
        let degRow : Fin (n + 1) → ℕ := Fin.snoc (fun _ : Fin n ↦ d + 1) 1
        have hMdeg : ∀ a b, (Hmat a b).totalDegree ≤ degRow a := fun a b ↦ by
          refine Fin.lastCases ?_ (fun k ↦ ?_) a
          · simp only [Hmat, Matrix.of_apply, Fin.lastCases_last, degRow, Fin.snoc_last, rowH]
            refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
            · split_ifs <;> simp
            · split_ifs <;> simp [MvPolynomial.totalDegree_X]
          · simp only [Hmat, Matrix.of_apply, Fin.lastCases_castSucc, degRow, Fin.snoc_castSucc,
              Jpoly]
            exact (totalDegree_partialExpPoly_le b (Q k)).trans (Nat.add_le_add_right (hQdeg k) 1)
        have hsum : ∑ a : Fin (n + 1), degRow a = n * (d + 1) + 1 := by
          rw [Fin.sum_univ_castSucc]; simp [degRow]
        exact (totalDegree_det_le Hmat degRow hMdeg).trans hsum.le
      have hh_eq : ∀ w, h w = dotProduct (rowPhi w) (cofactorVec (J w)) := by
        intro w
        rw [dotProduct_cofactorVec]
        dsimp only [h, Hpoly]
        rw [evalExpPoly_def, Matrix.det_apply', Matrix.det_apply', map_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [map_mul, map_intCast, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        refine Fin.lastCases ?_ (fun k ↦ ?_) (τ i)
        · simp only [Hmat, Matrix.of_apply, Fin.lastCases_last, snocRow_last, rowH, rowPhi,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub]
          by_cases hb1 : i = Fin.last n <;> by_cases hb2 : i = idxR
          · exact absurd (hb1.symm.trans hb2) hidxR_ne_last.symm
          · simp [hb1, hidxR_ne_last.symm]
          · simp [hb2, hidxR_ne_last]
          · simp [hb1, hb2]
        · simp [Hmat, snocRow_castSucc, Jpoly, J, expJacobian_def, evalExpPoly_def]
      -- Derivative of `φ ∘ γ l` equals positive factor times `h ∘ γ l`.
      have hφ_γ_deriv : ∀ l t, HasDerivAt (fun s ↦ φ (γ l s))
          (((euclidNorm (cofactorVec (J (γ l t))))⁻¹ * Real.exp (-γ l t idxR)) *
            h (γ l t)) t := by
        intro l t
        have hd := (hgradPhi_fderiv (γ l t)).comp_hasDerivAt t (hγd l t)
        have hcof_ne : cofactorVec (J (γ l t)) ≠ 0 := hreg_ε (γ l t) (hγM l t)
        have heq_val : dotCLM (gradPhi (γ l t)) (unitCofactorField J (γ l t)) =
            ((euclidNorm (cofactorVec (J (γ l t))))⁻¹ * Real.exp (-γ l t idxR)) *
              h (γ l t) := by
          rw [hh_eq (γ l t)]
          simp only [dotCLM_apply, gradPhi, unitCofactorField_def, hcof_ne, ↓reduceIte,
            smul_dotProduct, dotProduct_smul, smul_eq_mul]
          ring
        rw [heq_val] at hd; exact hd
      -- Extract sorted preimages in `D l` for each `l`.
      let τFun : ∀ l : Fin L, Fin K → ℝ := fun l k ↦
        if hk : b k ∈ Set.range (γ l) then
          Classical.choose (show b k ∈ γ l '' D l by rwa [hDimg l])
        else 0
      have hτ_mem : ∀ l k, k ∈ I l → τFun l k ∈ D l ∧ γ l (τFun l k) = b k := by
        intro l k hk
        have hmem : b k ∈ Set.range (γ l) := (Finset.mem_filter.1 hk).2
        simp only [τFun, hmem, ↓reduceDIte]
        exact Classical.choose_spec (show b k ∈ γ l '' D l by rwa [hDimg l])
      have hτ_inj : ∀ l, Set.InjOn (τFun l) (I l : Set (Fin K)) :=
        fun l k₁ hk₁ k₂ hk₂ heq ↦
          hb_inj (by rw [← (hτ_mem l k₁ hk₁).2, heq, (hτ_mem l k₂ hk₂).2])
      let Tset : Fin L → Finset ℝ := fun l ↦ (I l).image (τFun l)
      have hTcard : ∀ l, (Tset l).card = (I l).card :=
        fun l ↦ Finset.card_image_of_injOn (hτ_inj l)
      let ordT : ∀ l : Fin L, Fin (I l).card ≃o (Tset l) :=
        fun l ↦ (Tset l).orderIsoOfFin (hTcard l)
      let Idx := Σ l : Fin L, Fin ((I l).card - 1)
      have hIdx_card : Fintype.card Idx = K - L := by
        simp [Idx, Fintype.card_sigma, hsum_sub]
      by_cases hEmpty : IsEmpty Idx
      · have h0 : K - L = 0 := by rw [← hIdx_card]; exact Fintype.card_eq_zero
        omega
      · have hIdx_ne : (Finset.univ : Finset Idx).Nonempty :=
          Finset.univ_nonempty_iff.2 (not_isEmpty_iff.1 hEmpty)
        let uPt : Idx → ℝ := fun p ↦ (ordT p.1 ⟨p.2.1, by omega⟩).1
        let vPt : Idx → ℝ := fun p ↦ (ordT p.1 ⟨p.2.1 + 1, by omega⟩).1
        have huv : ∀ p : Idx, uPt p < vPt p := fun p ↦
          (ordT p.1).strictMono (show (⟨p.2.1, by omega⟩ : Fin (I p.1).card) <
            ⟨p.2.1 + 1, by omega⟩ from Nat.lt_succ_self _)
        have hIoo_sub : ∀ p : Idx, Ioo (uPt p) (vPt p) ⊆ D p.1 := by
          intro p
          have huD : uPt p ∈ D p.1 := by
            obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.1 (ordT p.1 ⟨p.2.1, by omega⟩).2
            change (ordT p.1 ⟨p.2.1, by omega⟩).1 ∈ D p.1
            rw [← hkeq]; exact (hτ_mem p.1 k hk).1
          have hvD : vPt p ∈ D p.1 := by
            obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.1 (ordT p.1 ⟨p.2.1 + 1, by omega⟩).2
            change (ordT p.1 ⟨p.2.1 + 1, by omega⟩).1 ∈ D p.1
            rw [← hkeq]; exact (hτ_mem p.1 k hk).1
          exact Ioo_subset_Icc_self.trans ((hDconv p.1).ordConnected.out huD hvD)
        have hEndZero : ∀ p : Idx,
            φ (γ p.1 (uPt p)) = 0 ∧ φ (γ p.1 (vPt p)) = 0 ∧ h (γ p.1 (uPt p)) ≠ 0 := by
          intro p
          obtain ⟨ku, hku, hkequ⟩ := Finset.mem_image.1 (ordT p.1 ⟨p.2.1, by omega⟩).2
          obtain ⟨kv, hkv, hkeqv⟩ := Finset.mem_image.1 (ordT p.1 ⟨p.2.1 + 1, by omega⟩).2
          have hγu : γ p.1 (uPt p) = b ku := by
            change γ p.1 (ordT p.1 ⟨p.2.1, by omega⟩).1 = b ku
            rw [← hkequ]; exact (hτ_mem p.1 ku hku).2
          have hγv : γ p.1 (vPt p) = b kv := by
            change γ p.1 (ordT p.1 ⟨p.2.1 + 1, by omega⟩).1 = b kv
            rw [← hkeqv]; exact (hτ_mem p.1 kv hkv).2
          refine ⟨by rw [hγu]; exact (hb_prop ku).2.1,
            by rw [hγv]; exact (hb_prop kv).2.1, ?_⟩
          rw [hγu, hh_eq]
          intro h0
          have hdet0 : (snocRow (J (b ku)) (gradPhi (b ku))).det = 0 := by
            rw [← dotProduct_cofactorVec]
            simp only [gradPhi, smul_dotProduct, smul_eq_mul, h0, mul_zero]
          exact (hb_prop ku).2.2 hdet0
        have hpos_neg : ∀ p : Idx,
            (∃ s₁ ∈ Ioo (uPt p) (vPt p), 0 < h (γ p.1 s₁)) ∧
            (∃ s₂ ∈ Ioo (uPt p) (vPt p), h (γ p.1 s₂) < 0) := fun p ↦
          exists_pos_neg_between_zeros (huv p) (hEndZero p).1 (hEndZero p).2.1
            (hφ_γ_deriv p.1)
            (fun t ↦ mul_pos (inv_pos.2 (euclidNorm_pos (hreg_ε (γ p.1 t) (hγM p.1 t))))
              (Real.exp_pos _))
            (hEndZero p).2.2
        choose sPos hsPos_mem hsPos_val using fun p ↦ (hpos_neg p).1
        choose sNeg hsNeg_mem hsNeg_val using fun p ↦ (hpos_neg p).2
        obtain ⟨p₀, _, hp₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset Idx)
          (fun p ↦ h (γ p.1 (sPos p))) hIdx_ne
        let δ_max : ℝ := h (γ p₀.1 (sPos p₀))
        have hδ_max_pos : 0 < δ_max := hsPos_val p₀
        -- 1D Morse–Sard on `h ∘ γ l` to pick regular value `δ ∈ Ioo 0 δ_max`.
        have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h := contDiff_evalExpPoly hr' Hpoly
        have hcrit_null : ∀ l : Fin L,
            volume ((fun t ↦ h (γ l t)) ''
              {t | ¬ Function.Surjective (fderiv ℝ (fun s ↦ h (γ l s)) t)}) = 0 := fun l ↦
          ((hh_smooth.of_le (by simp)).comp (hγC1 l)).addHaar_image_criticalPoints_eq_zero
            volume (by simp)
        let badVals : Set ℝ := ⋃ l : Fin L, (fun t ↦ h (γ l t)) ''
          {t | ¬ Function.Surjective (fderiv ℝ (fun s ↦ h (γ l s)) t)}
        have hbad_null : volume badVals = 0 := measure_iUnion_null hcrit_null
        have hIoo_pos : volume (Ioo (0 : ℝ) δ_max) ≠ 0 := by
          rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
        have hex_δ : (Ioo (0 : ℝ) δ_max \ badVals).Nonempty := by
          by_contra hne
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
          exact hIoo_pos (measure_mono_null hne hbad_null)
        obtain ⟨δ, hδ_mem, hδ_reg⟩ := hex_δ
        -- Apply IVT on `[sPos p, sNeg p]` for each `p : Idx`.
        have hivt : ∀ p : Idx, ∃ w ∈ Ioo (uPt p) (vPt p),
            h (γ p.1 w) = δ ∧ deriv (fun s ↦ h (γ p.1 s)) w ≠ 0 := by
          intro p
          have hcont : Continuous (fun s ↦ h (γ p.1 s)) :=
            hh_smooth.continuous.comp (hγC1 p.1).continuous
          have hmem_uIcc : δ ∈ uIcc (h (γ p.1 (sPos p))) (h (γ p.1 (sNeg p))) := by
            rw [uIcc_of_ge (le_of_lt ((hsNeg_val p).trans (hsPos_val p)))]
            exact ⟨(hsNeg_val p).le.trans hδ_mem.1.le,
              hδ_mem.2.le.trans (hp₀_min p (Finset.mem_univ p))⟩
          obtain ⟨w, hw_uIcc, hweq⟩ :=
            intermediate_value_uIcc hcont.continuousOn hmem_uIcc
          have hw_Ioo : w ∈ Ioo (uPt p) (vPt p) :=
            (convex_Ioo (uPt p) (vPt p)).ordConnected.uIcc_subset
              (hsPos_mem p) (hsNeg_mem p) hw_uIcc
          have hderiv_ne : deriv (fun s ↦ h (γ p.1 s)) w ≠ 0 := by
            intro hd0
            apply hδ_reg
            refine Set.mem_iUnion.2 ⟨p.1, w, ?_, hweq⟩
            intro hsurj
            obtain ⟨x, hx⟩ := hsurj 1
            have hc1 : ContDiff ℝ 1 (fun s ↦ h (γ p.1 s)) :=
              (hh_smooth.of_le (by simp)).comp (hγC1 p.1)
            have hhd : HasDerivAt (fun s ↦ h (γ p.1 s)) (deriv (fun s ↦ h (γ p.1 s)) w) w :=
              (hc1.differentiable (by simp) w).hasDerivAt
            rw [hhd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
              hd0, smul_zero] at hx
            exact zero_ne_one hx
          exact ⟨w, hw_Ioo, hweq, hderiv_ne⟩
        choose wPt hwPt_Ioo hwPt_eq hwPt_deriv using hivt
        -- Build `(n + 1) × (n + 1)` system `Hsys = (Q - ε, Hpoly - δ)` (deg `≤ n*(d+1)+1`).
        let Hsys : Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Fin r) ℝ :=
          Fin.snoc (fun i ↦ Q i - MvPolynomial.C (ε i)) (Hpoly - MvPolynomial.C δ)
        have hHsys_deg : ∀ i, (Hsys i).totalDegree ≤ n * (d + 1) + 1 := fun i ↦ by
          refine Fin.lastCases ?_ (fun k ↦ ?_) i
          · simp only [Hsys, Fin.snoc_last]
            exact (totalDegree_sub_le _ _).trans (max_le hHdeg (by simp))
          · simp only [Hsys, Fin.snoc_castSucc]
            have h1 : (Q k - MvPolynomial.C (ε k)).totalDegree ≤ d :=
              (totalDegree_sub_le _ _).trans (max_le (hQdeg k) (by simp))
            have hn1 : 1 ≤ n := by omega
            exact h1.trans (by nlinarith)
        let pts : Idx → Fin (n + 1) → ℝ := fun p ↦ γ p.1 (wPt p)
        have hpts_inj : Function.Injective pts := by
          intro p₁ p₂ heq
          have hl : p₁.1 = p₂.1 := by
            by_contra hne
            have h1 : pts p₁ ∈ connectedComponentIn M (z p₁.1) := by
              rw [← hγrange p₁.1]; exact ⟨wPt p₁, rfl⟩
            have h2 : pts p₁ ∈ connectedComponentIn M (z p₂.1) := by
              rw [heq, ← hγrange p₂.1]; exact ⟨wPt p₂, rfl⟩
            exact hdist p₁.1 p₂.1 hne
              ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm)
          cases p₁ with
          | mk l₁ j₁ =>
            cases p₂ with
            | mk l₂ j₂ =>
              dsimp only at hl; subst hl
              have hw_eq : wPt ⟨l₁, j₁⟩ = wPt ⟨l₁, j₂⟩ :=
                hDinj l₁ (hIoo_sub ⟨l₁, j₁⟩ (hwPt_Ioo ⟨l₁, j₁⟩))
                  (hIoo_sub ⟨l₁, j₂⟩ (hwPt_Ioo ⟨l₁, j₂⟩)) heq
              congr 1
              by_contra hjne
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hgt
              · have hle : vPt ⟨l₁, j₁⟩ ≤ uPt ⟨l₁, j₂⟩ :=
                  (ordT l₁).monotone (show (⟨j₁.1 + 1, by omega⟩ : Fin (I l₁).card) ≤
                    ⟨j₂.1, by omega⟩ from Nat.succ_le_of_lt hlt)
                linarith [(hwPt_Ioo ⟨l₁, j₁⟩).2, (hwPt_Ioo ⟨l₁, j₂⟩).1, hw_eq]
              · have hle : vPt ⟨l₁, j₂⟩ ≤ uPt ⟨l₁, j₁⟩ :=
                  (ordT l₁).monotone (show (⟨j₂.1 + 1, by omega⟩ : Fin (I l₁).card) ≤
                    ⟨j₁.1, by omega⟩ from Nat.succ_le_of_lt hgt)
                linarith [(hwPt_Ioo ⟨l₁, j₂⟩).2, (hwPt_Ioo ⟨l₁, j₁⟩).1, hw_eq]
        have hpts_mem : ∀ p : Idx,
            (∀ i, evalExpPoly hr' (Hsys i) (pts p) = 0) ∧
            (expJacobian hr' Hsys (pts p)).det ≠ 0 := by
          intro p
          refine ⟨fun i ↦ ?_, ?_⟩
          · refine Fin.lastCases ?_ (fun k ↦ ?_) i
            · simp only [Hsys, Fin.snoc_last, evalExpPoly_sub, evalExpPoly_C]
              exact sub_eq_zero.2 (hwPt_eq p)
            · simp only [Hsys, Fin.snoc_castSucc, evalExpPoly_sub, evalExpPoly_C]
              exact sub_eq_zero.2 (congrFun (hγM p.1 (wPt p)) k)
          · let gradH : Fin (n + 1) → ℝ :=
              fun j ↦ evalExpPoly hr' (partialExpPoly j Hpoly) (pts p)
            have hJac_eq : expJacobian hr' Hsys (pts p) = snocRow (J (pts p)) gradH := by
              ext i j
              refine Fin.lastCases ?_ (fun k ↦ ?_) i
              · simp [Hsys, expJacobian_def, snocRow_last, gradH, partialExpPoly_def]
              · simp [Hsys, expJacobian_def, snocRow_castSucc, J, partialExpPoly_def]
            rw [hJac_eq, ← dotProduct_cofactorVec]
            have hh_fd := hasFDerivAt_evalExpPoly hr' Hpoly (pts p)
            have hcomp := hh_fd.comp_hasDerivAt (wPt p) (hγd p.1 (wPt p))
            have hderiv_val : deriv (fun s ↦ h (γ p.1 s)) (wPt p) =
                (euclidNorm (cofactorVec (J (pts p))))⁻¹ *
                  dotProduct gradH (cofactorVec (J (pts p))) := by
              change deriv (evalExpPoly hr' Hpoly ∘ γ p.1) (wPt p) = _
              rw [hcomp.deriv]
              have hcof_ne : cofactorVec (J (γ p.1 (wPt p))) ≠ 0 :=
                hreg_ε (pts p) (hγM p.1 (wPt p))
              simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
                unitCofactorField_def, hcof_ne, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
                dotProduct, gradH]
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [pts]; ring
            intro hdot0
            apply hwPt_deriv p
            rw [hderiv_val, hdot0, mul_zero]
        have hZ_bound := hK_aux Hsys hHsys_deg
        have hsub : Set.range pts ⊆ {w | (∀ i, evalExpPoly hr' (Hsys i) w = 0) ∧
            (expJacobian hr' Hsys w).det ≠ 0} := by rintro _ ⟨p, rfl⟩; exact hpts_mem p
        have h1 := Set.ncard_le_ncard hsub hZ_bound.1
        have h2 : (Set.range pts).ncard = K - L := by
          rw [Set.ncard_range_of_injective hpts_inj, Nat.card_eq_fintype_card, hIdx_card]
        omega
    omega

/-- **Khovanskii's Uniform Connected-Component Bound**: for all `n, r, d` with `r ≤ n + 1`,
there exists `K : ℕ` uniformly bounding the number of connected components of every regular
level set `{z ∈ ℝ^(n+1) | ∀ i, evalExpPoly hr (Q i) z = ε i}` of `n` exponential polynomials
of Pfaffian length `r` and total degree `≤ d`. -/
theorem exists_khovanskii_component_bound (n r d : ℕ) (hr : r ≤ n + 1) :
    ∃ K : ℕ, ∀ (Q : Fin n → MvPolynomial (Fin (n + 1) ⊕ Fin r) ℝ) (ε : Fin n → ℝ),
      (∀ i, (Q i).totalDegree ≤ d) →
      (∀ z, (fun i ↦ evalExpPoly hr (Q i) z) = ε →
        Function.Surjective (expJacobian hr Q z).mulVecLin) →
      let M : Set (Fin (n + 1) → ℝ) := {z | (fun i ↦ evalExpPoly hr (Q i) z) = ε}
      let C : Set (Set (Fin (n + 1) → ℝ)) := connectedComponentIn M '' M
      C.Finite ∧ C.ncard ≤ K := by
  obtain ⟨K, hK⟩ := exists_khovanskii_nonsingular_bound (n + 1) r (n * (d + 1) + 1) hr
  refine ⟨K, fun Q ε hQdeg hsurj ↦ ?_⟩
  dsimp only
  refine card_le_of_inj_bound fun L A hA_inj hA_mem ↦ ?_
  choose z hzM hzA using hA_mem
  exact card_le_of_distinct_components hr hQdeg hK
    (fun w hw ↦ (cofactorVec_ne_zero_iff_surjective _).2 (hsurj w hw)) hzM
    fun l₁ l₂ hne heq ↦ hne (hA_inj (by rw [← hzA l₁, ← hzA l₂, heq]))

end Real
