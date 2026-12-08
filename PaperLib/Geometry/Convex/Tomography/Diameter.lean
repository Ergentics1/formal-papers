module

public import PaperLib.Geometry.Convex.ConvexJoin
public import PaperLib.Geometry.Convex.Tomography.Basic

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Directional Width, Diameters, Constant-Width Rigidity, and Great-Circle Alignment

Reusable Layer 3 foundations for directional widths, diameters, constant-width projection rigidity,
great circles in $\mathbb{R}^3$, and side-projection diameter alignment on `ConvexBody` and
`EuclideanSpace ℝ (Fin 3)`:
- **Translation (`VAdd`) & `innerWidth` bridges**: `ConvexBody.instVAddTranslate`,
  `ConvexBody.instAddActionTranslate`, `ConvexBody.innerWidth_vadd`,
  `ConvexBody.innerWidth_hyperplaneProj`, `ConvexBody.hasConstantWidth_iff_forall_innerWidth`,
  `ConvexBody.continuous_innerWidth`.
- **Maximum width & diameters**: `ConvexBody.maxWidth`, `ConvexBody.maxWidth_eq_diam`,
  `ConvexBody.IsDiameterDir`, `ConvexBody.IsDiameterInDir`, `ConvexBody.eq_of_isDiameterInDir`,
  `ConvexBody.isDiameterInDir_translate_midpoint`, `ConvexBody.HasCountablyManyDiameters`,
  positive witness `ConvexBody.unitSegment` (`[NeZero n]`), and negative witness
  `ConvexBody.not_hasCountablyManyDiameters_closedBall` (`2 ≤ Module.finrank ℝ E`).
- **Constant-width rigidity**: `ConvexBody.innerWidth_eq_mul_norm_of_hasConstantWidth`,
  `ConvexBody.eq_of_le_of_hasConstantWidth`,
  `ConvexBody.image_hyperplaneProj_eq_of_subset_of_hasConstantWidth`.
- **Great circles & alignment**: `Convex.greatCircle3D`,
  `Convex.exists_mem_greatCircle3D_mem_orthogonal`, `Convex.isConnected_greatCircle3D`,
  `Convex.dense_greatCircle3D_avoiding_countable`, closedness of projection loci, 2D subspace
  rotation rigidity, `ConvexBody.side_projection_diameter_alignment` (`_vadd`, `_centered`), and
  `ConvexBody.isDiameterDir_of_forall_greatCircle3D_subset`.
-/

public section

open Filter Metric Module Set
open scoped Pointwise RealInnerProductSpace Topology

/-! ### Private analytic and geometric helpers -/

private lemma norm_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']

private lemma starProjection_orthogonal_eq_sub_inner_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : E} (hw : ‖w‖ = 1) (u : E) :
    (ℝ ∙ w)ᗮ.starProjection u = u - inner ℝ u w • w := by
  have h := Submodule.starProjection_eq_self_iff.mpr (show u - inner ℝ u w • w ∈ (ℝ ∙ w)ᗮ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hw, one_pow, mul_one, sub_self])
  rw [map_sub, map_smul, Submodule.starProjection_orthogonalComplement_singleton_eq_zero,
    smul_zero, sub_zero] at h; exact h

private lemma not_countable_Ioo {a b : ℝ} (hab : a < b) : ¬ (Set.Ioo a b).Countable := fun hc ↦ by
  have h0 : MeasureTheory.volume (Set.Ioo a b) = 0 := hc.measure_zero _
  rw [Real.volume_Ioo] at h0; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h0

private lemma norm_cos_smul_add_sin_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₁ e₂ : E} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (horth : inner ℝ e₁ e₂ = 0) (θ : ℝ) :
    ‖Real.cos θ • e₁ + Real.sin θ • e₂‖ = 1 := by
  have hsq : ‖Real.cos θ • e₁ + Real.sin θ • e₂‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, h1, h2, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, horth]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  nlinarith [norm_nonneg (Real.cos θ • e₁ + Real.sin θ • e₂)]

private lemma exists_angle_of_sq_add_sq {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  by_cases hy : 0 ≤ y
  · exact ⟨Real.arccos x, Real.cos_arccos hx1 hx2,
      by rw [Real.sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq hy]⟩
  · push Not at hy
    exact ⟨-Real.arccos x, by rw [Real.cos_neg, Real.cos_arccos hx1 hx2], by
      rw [Real.sin_neg, Real.sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs,
        abs_of_neg hy, neg_neg]⟩

private lemma exists_unit_orthogonal_pair_finThree (a b : EuclideanSpace ℝ (Fin 3)) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧ inner ℝ a v = 0 ∧ inner ℝ b v = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (ℝ ∙ a) ⊔ (ℝ ∙ b)
  have hle1 (u : EuclideanSpace ℝ (Fin 3)) : Module.finrank ℝ (ℝ ∙ u) ≤ 1 := by
    by_cases hu : u = 0
    · rw [show (ℝ ∙ u) = ⊥ by ext x; simp [hu], finrank_bot]; exact zero_le_one
    · rw [finrank_span_singleton hu]
  have hS : Module.finrank ℝ S ≤ 2 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ a) (ℝ ∙ b)
    have := hle1 a; have := hle1 b; dsimp only [S]; omega
  have hdim : 1 ≤ Module.finrank ℝ Sᗮ := by
    have := Submodule.finrank_add_finrank_orthogonal S
    have : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
    omega
  obtain ⟨v₀, hv₀, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show Sᗮ ≠ ⊥ from fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega)
  exact ⟨‖v₀‖⁻¹ • v₀, norm_inv_norm_smul hv₀_ne,
    by rw [real_inner_smul_right, (Submodule.mem_orthogonal S v₀).mp hv₀ a
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self a)), mul_zero],
    by rw [real_inner_smul_right, (Submodule.mem_orthogonal S v₀).mp hv₀ b
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)), mul_zero]⟩

private lemma exists_orthonormalBasis_finThree {v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 3)}
    (h0 : ‖v₀‖ = 1) (h1 : ‖v₁‖ = 1) (h2 : ‖v₂‖ = 1)
    (h01 : inner ℝ v₀ v₁ = 0) (h02 : inner ℝ v₀ v₂ = 0) (h12 : inner ℝ v₁ v₂ = 0) :
    ∃ ob : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      ∀ i : Fin 3, ob i = (![v₀, v₁, v₂] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i := by
  have h10 : inner ℝ v₁ v₀ = 0 := by rwa [real_inner_comm]
  have h20 : inner ℝ v₂ v₀ = 0 := by rwa [real_inner_comm]
  have h21 : inner ℝ v₂ v₁ = 0 := by rwa [real_inner_comm]
  have hon : Orthonormal ℝ ![v₀, v₁, v₂] := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h01, h10, h02, h20, h12, h21]
  have hsp : (Submodule.span ℝ (Set.range ![v₀, v₁, v₂]))ᗮ = ⊥ := by
    have := finrank_span_eq_card hon.linearIndependent
    have := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range ![v₀, v₁, v₂]))
    have : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
    exact Submodule.finrank_eq_zero.mp (by rw [Fintype.card_fin] at *; omega)
  exact ⟨OrthonormalBasis.mkOfOrthogonalEqBot hon hsp, fun i ↦ by simp⟩

private lemma countable_of_injOn {α β : Type*} {f : α → β} {s : Set α} {t : Set β}
    (ht : t.Countable) (hsub : ∀ x ∈ s, f x ∈ t) (hinj : Set.InjOn f s) : s.Countable := by
  have : Countable t := ht.to_subtype
  exact Set.countable_coe_iff.mp (show Function.Injective (fun x : s ↦ (⟨f x.1, hsub x.1 x.2⟩ : t))
    from fun x y hxy ↦ Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy))).countable

/-! ### Translation (`VAdd`), support, and `innerWidth` bridge lemmas -/

namespace ConvexBody
section VAddAction
variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] [ContinuousConstVAdd V V]
/-- Translation action `a +ᵥ K` of a vector `a : V` on a convex body `K : ConvexBody V`. -/
instance instVAddTranslate : VAdd V (ConvexBody V) where
  vadd a K := ⟨a +ᵥ (K : Set V), K.convex.vadd a,
    K.isCompact.image (continuous_const_vadd a), K.nonempty.vadd_set⟩

theorem vadd_def (a : V) (K : ConvexBody V) :
    a +ᵥ K = ⟨a +ᵥ (K : Set V), K.convex.vadd a, K.isCompact.image (continuous_const_vadd a),
      K.nonempty.vadd_set⟩ := (rfl)

@[simp, grind =] theorem coe_vadd_eq (a : V) (K : ConvexBody V) :
    ((a +ᵥ K : ConvexBody V) : Set V) = a +ᵥ (K : Set V) := (rfl)

@[simp, grind =] theorem mem_vadd_iff {a : V} {K : ConvexBody V} {x : V} : x ∈ a +ᵥ K ↔ x - a ∈ K :=
  by change x ∈ a +ᵥ (K : Set V) ↔ x - a ∈ (K : Set V)
     rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]

/-- Additive group action of `V` on `ConvexBody V` by translation. -/
instance instAddActionTranslate : AddAction V (ConvexBody V) where
  zero_vadd K := ConvexBody.ext (zero_vadd V (K : Set V))
  add_vadd a b K := ConvexBody.ext (add_vadd a b (K : Set V))

/-- Translation `a +ᵥ K` agrees with Minkowski addition `singleton a + K`. -/
theorem vadd_eq_singleton_add [ContinuousAdd V] (a : V) (K : ConvexBody V) :
    a +ᵥ K = singleton a + K :=
  ConvexBody.ext (by rw [coe_vadd_eq, coe_add, coe_singleton, Set.singleton_add]; rfl)

@[simp, grind =] theorem map_vadd {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    [ContinuousConstVAdd W W] (T : V →L[ℝ] W) (a : V) (K : ConvexBody V) :
    (a +ᵥ K).map T = T a +ᵥ K.map T := ConvexBody.ext <| by
  rw [coe_map, coe_vadd_eq, coe_vadd_eq, coe_map]; ext y
  simp only [mem_image, mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨T x, ⟨x, hx, rfl⟩, by rw [← hy, map_add]⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨a + x, ⟨x, hx, rfl⟩, by rw [← hy, map_add]⟩⟩
end VAddAction

section InnerWidthBridges
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
@[simp, grind =] theorem hyperplaneProj_vadd (ξ a : E) (K : ConvexBody E) :
    PaperLib.ConvexBody.hyperplaneProj ξ (a +ᵥ K) =
      (ℝ ∙ ξ)ᗮ.starProjection a +ᵥ PaperLib.ConvexBody.hyperplaneProj ξ K := by
  rw [PaperLib.ConvexBody.hyperplaneProj_def, PaperLib.ConvexBody.hyperplaneProj_def, map_vadd]

@[simp, grind =] theorem hyperplaneProj_smul (ξ : E) (c : ℝ) (K : ConvexBody E) :
    PaperLib.ConvexBody.hyperplaneProj ξ (c • K) =
      c • PaperLib.ConvexBody.hyperplaneProj ξ K := ConvexBody.ext <| by
  rw [PaperLib.ConvexBody.coe_hyperplaneProj, coe_smul, coe_smul,
    PaperLib.ConvexBody.coe_hyperplaneProj, PaperLib.Convex.hyperplaneProj_def,
    PaperLib.Convex.hyperplaneProj_def]; ext y; simp only [mem_image, mem_smul_set]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, by rw [← hy, map_smul]⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨c • x, ⟨x, hx, rfl⟩, by rw [← hy, map_smul]⟩⟩

@[simp, grind =] theorem innerSupportFun_singleton (a u : E) :
    (singleton a).innerSupportFun u = inner ℝ a u := by
  rw [innerSupportFun_def, coe_singleton, image_singleton, csSup_singleton]

@[simp, grind =] theorem innerWidth_singleton (a u : E) : (singleton a).innerWidth u = 0 := by
  rw [innerWidth_def, innerSupportFun_singleton, innerSupportFun_singleton, inner_neg_right,
    add_neg_cancel]

@[grind =] theorem innerSupportFun_vadd_eq (a : E) (K : ConvexBody E) (u : E) :
    (a +ᵥ K).innerSupportFun u = inner ℝ a u + K.innerSupportFun u := by
  rw [vadd_eq_singleton_add, innerSupportFun_add, innerSupportFun_singleton]

@[simp, grind =] theorem innerWidth_vadd (a : E) (K : ConvexBody E) (u : E) :
    (a +ᵥ K).innerWidth u = K.innerWidth u := by
  rw [vadd_eq_singleton_add, innerWidth_add, innerWidth_singleton, zero_add]

@[simp, grind =] theorem innerWidth_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (U : E ≃ₗᵢ[ℝ] F) (K : ConvexBody E) (u : F) :
    (K.map U.toContinuousLinearEquiv.toContinuousLinearMap).innerWidth u =
      K.innerWidth (U.symm u) := by
  rw [innerWidth_def, innerWidth_def,
    PaperLib.ConvexBody.innerSupportFun_map_linearIsometryEquiv,
    PaperLib.ConvexBody.innerSupportFun_map_linearIsometryEquiv, map_neg]

/-- The directional width of $K \mid \xi^\perp$ agrees with that of $K$ on $\xi^\perp$. -/
theorem innerWidth_hyperplaneProj (ξ : E) (K : ConvexBody E) {u : E} (hu : u ∈ (ℝ ∙ ξ)ᗮ) :
    (PaperLib.ConvexBody.hyperplaneProj ξ K).innerWidth u = K.innerWidth u := by
  rw [innerWidth_def, innerWidth_def, PaperLib.ConvexBody.innerSupportFun_hyperplaneProj ξ K hu,
    PaperLib.ConvexBody.innerSupportFun_hyperplaneProj ξ K (Submodule.neg_mem _ hu)]

@[simp, grind =] theorem innerWidth_closedBall [FiniteDimensional ℝ E] (x₀ : E) {r : ℝ}
    (hr : 0 ≤ r) (u : E) : (closedBall x₀ _ hr).innerWidth u = 2 * r * ‖u‖ := by
  rw [innerWidth_eq_width_toDual, width_closedBall, LinearIsometryEquiv.norm_map]

/-- `K.HasConstantWidth w` holds iff `K.innerWidth u = w` for every unit vector `u : E`. -/
theorem hasConstantWidth_iff_forall_innerWidth [CompleteSpace E] {K : ConvexBody E} {w : ℝ} :
    K.HasConstantWidth w ↔ ∀ u : E, ‖u‖ = 1 → K.innerWidth u = w := by
  rw [hasConstantWidth_iff]
  refine ⟨fun h u hu ↦ by rw [innerWidth_eq_width_toDual]; exact h _ (by simp [hu]),
    fun h f hf ↦ ?_⟩
  let u : E := (InnerProductSpace.toDual ℝ E).symm f
  rw [← (InnerProductSpace.toDual ℝ E).apply_symm_apply f, ← innerWidth_eq_width_toDual]
  exact h u (by simp [u, hf])

/-- Lipschitz bound $|H_K(u) - H_K(v)| \le (\sup_{x \in K} \|x\|) \, \|u - v\|$. -/
private theorem abs_innerSupportFun_sub_le (K : ConvexBody E) (u v : E) :
    |K.innerSupportFun u - K.innerSupportFun v| ≤ sSup ((‖·‖) '' (K : Set E)) * ‖u - v‖ := by
  have hbdd := (K.isCompact.image continuous_norm).bddAbove
  have hstep (a b : E) : K.innerSupportFun a - K.innerSupportFun b ≤
      sSup ((‖·‖) '' (K : Set E)) * ‖a - b‖ := sub_le_iff_le_add'.mpr <|
    K.innerSupportFun_le_iff.mpr fun x hx ↦ by
      rw [show inner ℝ x a = inner ℝ x b + inner ℝ x (a - b) by rw [inner_sub_right]; ring]
      exact add_le_add (K.inner_le_innerSupportFun b hx) ((le_abs_self _).trans
        ((abs_real_inner_le_norm x (a - b)).trans
          (mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨x, hx, rfl⟩) (norm_nonneg _))))
  rw [abs_sub_le_iff]; exact ⟨hstep u v, by simpa [norm_sub_rev] using hstep v u⟩

/-- Continuity of the inner support function `K.innerSupportFun : E → ℝ`. -/
theorem innerSupportFun_continuous (K : ConvexBody E) : Continuous K.innerSupportFun :=
  (LipschitzWith.of_dist_le_mul (K := ⟨sSup ((‖·‖) '' (K : Set E)), K.sSup_norm_image_nonneg⟩)
    fun u v ↦ by rw [Real.dist_eq, dist_eq_norm]; exact K.abs_innerSupportFun_sub_le u v).continuous

/-- Continuity of the inner-product directional width `K.innerWidth : E → ℝ`. -/
theorem continuous_innerWidth (K : ConvexBody E) : Continuous K.innerWidth := by
  rw [show K.innerWidth = fun u ↦ K.innerSupportFun u + K.innerSupportFun (-u) from
    funext fun u ↦ K.innerWidth_def u]
  exact K.innerSupportFun_continuous.add (K.innerSupportFun_continuous.comp continuous_neg)
end InnerWidthBridges

/-! ### Maximum width (`maxWidth`), diameter directions, and parallel diameters -/

section MaxWidthAndDiameters
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma le_innerWidth_of_sub_eq_smul {K : ConvexBody E} {a b ξ : E} {t : ℝ}
    (hξ : ‖ξ‖ = 1) (ha : a ∈ K) (hb : b ∈ K) (hab : a - b = t • ξ) : t ≤ K.innerWidth ξ :=
  calc t = inner ℝ (t • ξ) ξ := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hξ, one_pow, mul_one]
    _ = inner ℝ (a - b) ξ := by rw [← hab]
    _ = inner ℝ a ξ + inner ℝ b (-ξ) := by rw [inner_sub_left, inner_neg_right]; ring
    _ ≤ K.innerSupportFun ξ + K.innerSupportFun (-ξ) :=
        add_le_add (K.inner_le_innerSupportFun ξ ha) (K.inner_le_innerSupportFun (-ξ) hb)
    _ = K.innerWidth ξ := (K.innerWidth_def ξ).symm

/-- Maximum directional width $\sup_{\|\xi\| = 1} W_K(\xi)$ of a convex body $K$. -/
noncomputable def maxWidth (K : ConvexBody E) : ℝ :=
  sSup (K.innerWidth '' Metric.sphere (0 : E) 1)

theorem maxWidth_def (K : ConvexBody E) :
    K.maxWidth = sSup (K.innerWidth '' Metric.sphere (0 : E) 1) := (rfl)

private lemma innerWidth_le_diam_of_mem_sphere (K : ConvexBody E) {u : E}
    (hu : u ∈ Metric.sphere (0 : E) 1) : K.innerWidth u ≤ Metric.diam (K : Set E) := by
  obtain ⟨x, hx, hxu⟩ := K.exists_mem_inner_eq_innerSupportFun u
  obtain ⟨y, hy, hyu⟩ := K.exists_mem_inner_eq_innerSupportFun (-u)
  rw [innerWidth_def, ← hxu, ← hyu, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm (x - y) u).trans
    (by rw [mem_sphere_zero_iff_norm.mp hu, mul_one, ← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem K.isBounded hx hy))

theorem innerWidth_le_maxWidth {K : ConvexBody E} {u : E} (hu : u ∈ Metric.sphere (0 : E) 1) :
    K.innerWidth u ≤ K.maxWidth := le_csSup ⟨Metric.diam (K : Set E), fun _ ⟨_, hv, h⟩ ↦
  h ▸ innerWidth_le_diam_of_mem_sphere K hv⟩ ⟨u, hu, rfl⟩

/-- The maximum width of a convex body is nonnegative. -/
theorem maxWidth_nonneg (K : ConvexBody E) : 0 ≤ K.maxWidth := by
  by_cases hne : (Metric.sphere (0 : E) 1).Nonempty
  · obtain ⟨u, hu⟩ := hne; exact (K.innerWidth_nonneg u).trans (innerWidth_le_maxWidth hu)
  · rw [maxWidth_def, not_nonempty_iff_eq_empty.mp hne, image_empty, Real.sSup_empty]

/-- The maximum directional width of a convex body equals its metric diameter. -/
theorem maxWidth_eq_diam (K : ConvexBody E) : K.maxWidth = Metric.diam (K : Set E) := by
  refine le_antisymm ?_ (Metric.diam_le_of_forall_dist_le K.maxWidth_nonneg fun x hx y hy ↦ ?_)
  · by_cases hne : (Metric.sphere (0 : E) 1).Nonempty
    · exact csSup_le (hne.image K.innerWidth) fun _ ⟨_, hu, h⟩ ↦
        h ▸ innerWidth_le_diam_of_mem_sphere K hu
    · rw [maxWidth_def, not_nonempty_iff_eq_empty.mp hne, image_empty, Real.sSup_empty]
      exact Metric.diam_nonneg
  · by_cases hxy : x = y
    · simp [hxy, K.maxWidth_nonneg]
    · have hne := sub_ne_zero.mpr hxy; rw [dist_eq_norm]
      refine (le_innerWidth_of_sub_eq_smul (norm_inv_norm_smul hne) hx hy ?_).trans
        (innerWidth_le_maxWidth (mem_sphere_zero_iff_norm.mpr (norm_inv_norm_smul hne)))
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]

/-- Connection to `ConvexBody.diam_coe_eq_sSup_closedBall_width`. -/
theorem maxWidth_eq_sSup_closedBall_width (K : ConvexBody E) :
    K.maxWidth = sSup (K.width '' Metric.closedBall (0 : StrongDual ℝ E) 1) := by
  rw [maxWidth_eq_diam, diam_coe_eq_sSup_closedBall_width]

@[simp, grind =] theorem maxWidth_vadd (a : E) (K : ConvexBody E) :
    (a +ᵥ K).maxWidth = K.maxWidth := by
  simp only [maxWidth_def]; congr 1; ext r; simp only [mem_image, innerWidth_vadd]

@[simp, grind =] theorem maxWidth_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (U : E ≃ₗᵢ[ℝ] F) (K : ConvexBody E) :
    (K.map U.toContinuousLinearEquiv.toContinuousLinearMap).maxWidth = K.maxWidth := by
  rw [maxWidth_eq_diam, maxWidth_eq_diam, coe_map]; exact U.isometry.diam_image (K : Set E)

@[simp, grind =] theorem maxWidth_smul (c : ℝ) (K : ConvexBody E) :
    (c • K).maxWidth = |c| * K.maxWidth := by
  rw [maxWidth_eq_diam, maxWidth_eq_diam, coe_smul, diam_smul₀, Real.norm_eq_abs]

theorem maxWidth_mono {K L : ConvexBody E} (hKL : K ≤ L) : K.maxWidth ≤ L.maxWidth := by
  rw [maxWidth_eq_diam, maxWidth_eq_diam]; exact Metric.diam_mono hKL L.isBounded

/-- Orthogonal projection onto a hyperplane does not increase the maximum width. -/
theorem maxWidth_hyperplaneProj_le (ξ : E) (K : ConvexBody E) :
    (PaperLib.ConvexBody.hyperplaneProj ξ K).maxWidth ≤ K.maxWidth := by
  rw [maxWidth_eq_diam, maxWidth_eq_diam, PaperLib.ConvexBody.coe_hyperplaneProj,
    PaperLib.Convex.hyperplaneProj_def]
  refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; rw [dist_eq_norm, ← map_sub]
  exact (Submodule.norm_starProjection_apply_le (ℝ ∙ ξ)ᗮ (x - y)).trans
    (by rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem K.isBounded hx hy)

@[simp, grind =] theorem maxWidth_closedBall [FiniteDimensional ℝ E] [Nontrivial E] (x₀ : E)
    {r : ℝ} (hr : 0 ≤ r) : (closedBall x₀ _ hr).maxWidth = 2 * r := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_inv_norm_smul hv)
  refine le_antisymm (csSup_le ((Set.nonempty_of_mem hu).image _) fun _ ⟨u, hu', h⟩ ↦ by
    rw [← h, innerWidth_closedBall, mem_sphere_zero_iff_norm.mp hu', mul_one])
    ((by rw [innerWidth_closedBall, mem_sphere_zero_iff_norm.mp hu, mul_one] :
      2 * r = (closedBall x₀ _ hr).innerWidth (‖v‖⁻¹ • v)).le.trans (innerWidth_le_maxWidth hu))

/-- A unit vector $\xi \in S(E)$ is a *diameter direction* of $K$ if
$W_K(\xi) = \mathrm{maxWidth}(K)$. -/
def IsDiameterDir (K : ConvexBody E) (ξ : E) : Prop :=
  ξ ∈ Metric.sphere (0 : E) 1 ∧ K.innerWidth ξ = K.maxWidth

theorem isDiameterDir_def (K : ConvexBody E) (ξ : E) :
    K.IsDiameterDir ξ ↔ ξ ∈ Metric.sphere (0 : E) 1 ∧ K.innerWidth ξ = K.maxWidth := Iff.rfl

@[simp, grind =] theorem isDiameterDir_iff {K : ConvexBody E} {ξ : E} :
    K.IsDiameterDir ξ ↔ ‖ξ‖ = 1 ∧ K.innerWidth ξ = K.maxWidth := by
  rw [isDiameterDir_def, mem_sphere_zero_iff_norm]

theorem isDiameterDir_iff_diam {K : ConvexBody E} {ξ : E} :
    K.IsDiameterDir ξ ↔ ξ ∈ Metric.sphere (0 : E) 1 ∧ K.innerWidth ξ = Metric.diam (K : Set E) := by
  rw [isDiameterDir_def, maxWidth_eq_diam]

theorem isDiameterDir_neg_iff {K : ConvexBody E} {ξ : E} :
    K.IsDiameterDir (-ξ) ↔ K.IsDiameterDir ξ := by simp [isDiameterDir_iff]

theorem IsDiameterDir.neg {K : ConvexBody E} {ξ : E} (h : K.IsDiameterDir ξ) :
    K.IsDiameterDir (-ξ) := isDiameterDir_neg_iff.mpr h

theorem isDiameterDir_vadd_iff (a : E) (K : ConvexBody E) (ξ : E) :
    (a +ᵥ K).IsDiameterDir ξ ↔ K.IsDiameterDir ξ := by simp [isDiameterDir_iff]

theorem isDiameterDir_map_linearIsometryEquiv_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (U : E ≃ₗᵢ[ℝ] F) (K : ConvexBody E) (u : F) :
    (K.map U.toContinuousLinearEquiv.toContinuousLinearMap).IsDiameterDir u ↔
      K.IsDiameterDir (U.symm u) := by simp [isDiameterDir_iff]

/-- Every unit vector is a diameter direction of any closed ball. -/
theorem isDiameterDir_closedBall [FiniteDimensional ℝ E] [Nontrivial E] (x₀ : E) {r : ℝ}
    (hr : 0 ≤ r) {ξ : E} (hξ : ξ ∈ Metric.sphere (0 : E) 1) :
    (closedBall x₀ _ hr).IsDiameterDir ξ := by
  rw [isDiameterDir_iff, innerWidth_closedBall, maxWidth_closedBall,
    mem_sphere_zero_iff_norm.mp hξ, mul_one]; exact ⟨rfl, rfl⟩

/-- A chord `[b, a]` of `K` realizing the diameter parallel to unit vector `ξ`:
`‖ξ‖ = 1`, `a ∈ K`, `b ∈ K`, and `a - b = K.maxWidth • ξ`. -/
def IsDiameterInDir (K : ConvexBody E) (ξ a b : E) : Prop :=
  ξ ∈ Metric.sphere (0 : E) 1 ∧ a ∈ K ∧ b ∈ K ∧ a - b = K.maxWidth • ξ

theorem isDiameterInDir_def (K : ConvexBody E) (ξ a b : E) : K.IsDiameterInDir ξ a b ↔
    ξ ∈ Metric.sphere (0 : E) 1 ∧ a ∈ K ∧ b ∈ K ∧ a - b = K.maxWidth • ξ := Iff.rfl

@[simp, grind =] theorem isDiameterInDir_iff {K : ConvexBody E} {ξ a b : E} :
    K.IsDiameterInDir ξ a b ↔ ‖ξ‖ = 1 ∧ a ∈ K ∧ b ∈ K ∧ a - b = K.maxWidth • ξ := by
  rw [isDiameterInDir_def, mem_sphere_zero_iff_norm]

/-- Equivalence with `‖a - b‖ = Metric.diam K` and `∃ t ≥ 0, a - b = t • ξ`. -/
theorem isDiameterInDir_iff_norm_eq_diam {K : ConvexBody E} {ξ a b : E} : K.IsDiameterInDir ξ a b ↔
    ξ ∈ Metric.sphere (0 : E) 1 ∧ a ∈ K ∧ b ∈ K ∧
      ‖a - b‖ = Metric.diam (K : Set E) ∧ ∃ t : ℝ, 0 ≤ t ∧ a - b = t • ξ := by
  refine ⟨fun ⟨hξ, ha, hb, hab⟩ ↦ ⟨hξ, ha, hb, ?_, K.maxWidth, K.maxWidth_nonneg, hab⟩,
    fun ⟨hξ, ha, hb, hnorm, t, ht, hab⟩ ↦ ?_⟩
  · rw [hab, norm_smul, Real.norm_of_nonneg K.maxWidth_nonneg, mem_sphere_zero_iff_norm.mp hξ,
      mul_one, maxWidth_eq_diam]
  · rw [hab, norm_smul, Real.norm_of_nonneg ht, mem_sphere_zero_iff_norm.mp hξ, mul_one] at hnorm
    exact ⟨hξ, ha, hb, by rw [maxWidth_eq_diam, ← hnorm, hab]⟩

theorem IsDiameterInDir.isDiameterDir {K : ConvexBody E} {ξ a b : E}
    (h : K.IsDiameterInDir ξ a b) : K.IsDiameterDir ξ :=
  ⟨h.1, le_antisymm (innerWidth_le_maxWidth h.1)
    (le_innerWidth_of_sub_eq_smul (mem_sphere_zero_iff_norm.mp h.1) h.2.1 h.2.2.1 h.2.2.2)⟩

theorem IsDiameterInDir.swap {K : ConvexBody E} {ξ a b : E}
    (h : K.IsDiameterInDir ξ a b) : K.IsDiameterInDir (-ξ) b a := by
  rcases isDiameterInDir_iff.mp h with ⟨hξ, ha, hb, hab⟩
  exact isDiameterInDir_iff.mpr ⟨by simpa using hξ, hb, ha, by rw [smul_neg, ← hab, neg_sub]⟩

/-- Every convex body in a nontrivial real inner product space admits a diameter direction. -/
theorem exists_isDiameterDir [Nontrivial E] (K : ConvexBody E) : ∃ ξ : E, K.IsDiameterDir ξ := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmax⟩ := (K.isCompact.prod K.isCompact).exists_isMaxOn
    (K.nonempty.prod K.nonempty) (continuous_fst.dist continuous_snd).continuousOn
  have hdist : ‖x - y‖ = K.maxWidth := by
    rw [maxWidth_eq_diam, ← dist_eq_norm]
    exact le_antisymm (Metric.dist_le_diam_of_mem K.isBounded hx hy)
      (Metric.diam_le_of_forall_dist_le dist_nonneg fun a ha b hb ↦ isMaxOn_iff.mp hmax (a, b)
        ⟨ha, hb⟩)
  by_cases hxy : x = y
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have h0 : K.maxWidth = 0 := by rw [← hdist, hxy, sub_self, norm_zero]
    exact ⟨‖v‖⁻¹ • v, (isDiameterInDir_iff.mpr ⟨norm_inv_norm_smul hv, hx, hy,
      by simp [hxy, h0]⟩).isDiameterDir⟩
  · have hne := sub_ne_zero.mpr hxy
    exact ⟨‖x - y‖⁻¹ • (x - y), (isDiameterInDir_iff.mpr ⟨norm_inv_norm_smul hne, hx, hy,
      by rw [← hdist, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]⟩)
      |>.isDiameterDir⟩

/-- Every diameter direction of a convex body `K` is attained by a diameter chord `a, b ∈ K`. -/
theorem exists_isDiameterInDir_of_isDiameterDir {K : ConvexBody E} {ξ : E}
    (h : K.IsDiameterDir ξ) : ∃ a b : E, K.IsDiameterInDir ξ a b := by
  rcases isDiameterDir_iff.mp h with ⟨hξ, hw⟩
  obtain ⟨a, ha, ha_eq⟩ := K.exists_mem_inner_eq_innerSupportFun ξ
  obtain ⟨b, hb, hb_eq⟩ := K.exists_mem_inner_eq_innerSupportFun (-ξ)
  have hinner : inner ℝ (a - b) ξ = K.maxWidth := by
    rw [inner_sub_left, sub_eq_add_neg, ← inner_neg_right, ha_eq, hb_eq, ← K.innerWidth_def ξ, hw]
  have hle : ‖a - b‖ ≤ K.maxWidth := by
    rw [maxWidth_eq_diam, ← dist_eq_norm]; exact Metric.dist_le_diam_of_mem K.isBounded ha hb
  have hsq : ‖(a - b) - K.maxWidth • ξ‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hinner, norm_smul,
      Real.norm_of_nonneg K.maxWidth_nonneg, hξ, mul_one]; nlinarith [norm_nonneg (a - b)]
  refine ⟨a, b, isDiameterInDir_iff.mpr ⟨hξ, ha, hb, sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩⟩
  nlinarith [sq_nonneg ‖(a - b) - K.maxWidth • ξ‖, norm_nonneg ((a - b) - K.maxWidth • ξ)]

/-- A direction `ξ` is a diameter direction of `K` iff there is a diameter chord parallel to `ξ`. -/
theorem isDiameterDir_iff_exists_isDiameterInDir {K : ConvexBody E} {ξ : E} :
    K.IsDiameterDir ξ ↔ ∃ a b : E, K.IsDiameterInDir ξ a b :=
  ⟨exists_isDiameterInDir_of_isDiameterDir, fun ⟨_, _, h⟩ ↦ h.isDiameterDir⟩

/-- **Uniqueness of parallel diameters**: in a real inner product space, a convex body has at most
one diameter chord parallel to a given unit direction `ξ` (via the parallelogram law). -/
theorem eq_of_isDiameterInDir {K : ConvexBody E} {ξ a b a' b' : E}
    (h1 : K.IsDiameterInDir ξ a b) (h2 : K.IsDiameterInDir ξ a' b') : a = a' ∧ b = b' := by
  rcases isDiameterInDir_iff.mp h1 with ⟨hξ, ha, hb, hab⟩
  rcases isDiameterInDir_iff.mp h2 with ⟨_, ha', hb', hab'⟩
  let u : E := a - b; let v : E := a' - a
  have h1' : ‖u + v‖ ≤ K.maxWidth := by
    rw [show u + v = a' - b by dsimp [u, v]; abel, maxWidth_eq_diam, ← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem K.isBounded ha' hb
  have h2' : ‖u - v‖ ≤ K.maxWidth := by
    rw [show u - v = a - b' by
      calc u - v = (a' - b') - (a' - a) := by dsimp [u, v]; rw [hab, hab']
        _ = a - b' := by abel, maxWidth_eq_diam, ← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem K.isBounded ha hb'
  have hu : ‖u‖ = K.maxWidth := by
    rw [show u = K.maxWidth • ξ from hab, norm_smul, Real.norm_of_nonneg K.maxWidth_nonneg,
      hξ, mul_one]
  have ha_eq : a = a' := (sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith [norm_add_sq_real u v, norm_sub_sq_real u v, hu, h1', h2', sq_nonneg ‖v‖,
      norm_nonneg (u + v), norm_nonneg (u - v), norm_nonneg v]))).symm
  exact ⟨ha_eq, neg_inj.mp (add_left_cancel (a := a)
    (by simpa [sub_eq_add_neg] using (by rw [hab, ← hab', ha_eq] : a - b = a - b')))⟩

theorem isDiameterInDir_vadd_iff (v : E) {K : ConvexBody E} {ξ a b : E} :
    (v +ᵥ K).IsDiameterInDir ξ (v + a) (v + b) ↔ K.IsDiameterInDir ξ a b := by
  simp only [isDiameterInDir_iff, mem_vadd_iff, maxWidth_vadd, add_sub_cancel_left,
    add_sub_add_left_eq_sub]

/-- Translating `K` by minus the midpoint of a diameter chord centers it at `0` with endpoints
`±(K.maxWidth / 2) • ξ`. -/
theorem isDiameterInDir_translate_midpoint {K : ConvexBody E} {ξ a b : E}
    (h : K.IsDiameterInDir ξ a b) :
    let c : E := (1 / 2 : ℝ) • (a + b)
    ((-c) +ᵥ K).IsDiameterInDir ξ ((K.maxWidth / 2) • ξ) (-(K.maxWidth / 2) • ξ) := by
  intro c; rcases isDiameterInDir_iff.mp h with ⟨_, _, _, hab⟩
  have h1 : (K.maxWidth / 2) • ξ = -c + a := by
    rw [show -c + a = (1 / 2 : ℝ) • (a - b) by simp only [c, smul_add, smul_sub]; module,
      hab, smul_smul]; ring_nf
  have h2 : -(K.maxWidth / 2) • ξ = -c + b := by
    rw [show -c + b = -(1 / 2 : ℝ) • (a - b) by
        simp only [c, smul_add, smul_sub, neg_smul]; module,
      hab, neg_smul, neg_smul, smul_smul]; ring_nf
  rw [h1, h2]; exact (isDiameterInDir_vadd_iff (-c)).mpr h

/-- If `ξ` is a diameter direction of `K` in `wᗮ`, then `K.hyperplaneProj w` has the same
maximum width as `K`. -/
theorem maxWidth_hyperplaneProj_eq_of_isDiameterDir {K : ConvexBody E} {ξ w : E}
    (hξ : K.IsDiameterDir ξ) (horth : ξ ∈ (ℝ ∙ w)ᗮ) :
    (PaperLib.ConvexBody.hyperplaneProj w K).maxWidth = K.maxWidth :=
  le_antisymm (maxWidth_hyperplaneProj_le w K) <|
  calc K.maxWidth = K.innerWidth ξ := hξ.2.symm
    _ = (PaperLib.ConvexBody.hyperplaneProj w K).innerWidth ξ :=
        (innerWidth_hyperplaneProj w K horth).symm
    _ ≤ (PaperLib.ConvexBody.hyperplaneProj w K).maxWidth := innerWidth_le_maxWidth hξ.1

/-- Orthogonal projection along `w` preserves any diameter direction `ξ ∈ wᗮ`. -/
theorem isDiameterDir_hyperplaneProj_of_mem_orthogonal {K : ConvexBody E} {ξ w : E}
    (hξ : K.IsDiameterDir ξ) (horth : ξ ∈ (ℝ ∙ w)ᗮ) :
    (PaperLib.ConvexBody.hyperplaneProj w K).IsDiameterDir ξ :=
  ⟨hξ.1, by rw [innerWidth_hyperplaneProj w K horth,
    maxWidth_hyperplaneProj_eq_of_isDiameterDir hξ horth, hξ.2]⟩

/-- Orthogonal projection along `w` preserves any diameter chord parallel to `ξ ∈ wᗮ`. -/
theorem isDiameterInDir_hyperplaneProj {K : ConvexBody E} {ξ w a b : E}
    (h : K.IsDiameterInDir ξ a b) (horth : ξ ∈ (ℝ ∙ w)ᗮ) :
    (PaperLib.ConvexBody.hyperplaneProj w K).IsDiameterInDir ξ ((ℝ ∙ w)ᗮ.starProjection a)
      ((ℝ ∙ w)ᗮ.starProjection b) := by
  have hmax := maxWidth_hyperplaneProj_eq_of_isDiameterDir h.isDiameterDir horth
  rcases h with ⟨hξ, ha, hb, hab⟩
  exact ⟨hξ, PaperLib.ConvexBody.mem_hyperplaneProj_iff.mpr ⟨a, ha, rfl⟩,
    PaperLib.ConvexBody.mem_hyperplaneProj_iff.mpr ⟨b, hb, rfl⟩,
    by rw [← map_sub, hab, map_smul, Submodule.starProjection_eq_self_iff.mpr horth, hmax]⟩

/-- When `(K.hyperplaneProj w).maxWidth = K.maxWidth`, `u ∈ wᗮ` is a diameter direction of
`K.hyperplaneProj w` iff it is a diameter direction of `K`. -/
theorem isDiameterDir_hyperplaneProj_iff_of_maxWidth_eq {K : ConvexBody E} {w u : E}
    (hmax : (PaperLib.ConvexBody.hyperplaneProj w K).maxWidth = K.maxWidth)
    (hu : u ∈ (ℝ ∙ w)ᗮ) :
    (PaperLib.ConvexBody.hyperplaneProj w K).IsDiameterDir u ↔ K.IsDiameterDir u := by
  rw [isDiameterDir_iff, isDiameterDir_iff, innerWidth_hyperplaneProj w K hu, hmax]

/-! ### Countably many diameters (`HasCountablyManyDiameters`) and witnesses -/

/-- A convex body `K` has *countably many diameters* if its set of diameter directions is
countable. -/
def HasCountablyManyDiameters (K : ConvexBody E) : Prop := {ξ : E | K.IsDiameterDir ξ}.Countable

theorem hasCountablyManyDiameters_def (K : ConvexBody E) :
    K.HasCountablyManyDiameters ↔ {ξ : E | K.IsDiameterDir ξ}.Countable := Iff.rfl

@[simp, grind =] theorem hasCountablyManyDiameters_iff {K : ConvexBody E} :
    K.HasCountablyManyDiameters ↔ {ξ : E | K.IsDiameterDir ξ}.Countable := Iff.rfl

theorem hasCountablyManyDiameters_vadd_iff (a : E) (K : ConvexBody E) :
    (a +ᵥ K).HasCountablyManyDiameters ↔ K.HasCountablyManyDiameters := by
  simp only [hasCountablyManyDiameters_iff, isDiameterDir_vadd_iff]

/-- In a finite-dimensional real inner product space of dimension `≥ 2`, the unit sphere is
uncountable. -/
theorem uncountable_sphere_of_two_le_finrank [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) : ¬ (Metric.sphere (0 : E) 1).Countable := by
  let b := stdOrthonormalBasis ℝ E
  let e₁ := b ⟨0, by omega⟩; let e₂ := b ⟨1, by omega⟩
  have he₁ : ‖e₁‖ = 1 := b.orthonormal.1 _; have he₂ : ‖e₂‖ = 1 := b.orthonormal.1 _
  have horth : inner ℝ e₁ e₂ = 0 := b.orthonormal.2 fun h ↦ by
    have := congrArg Fin.val h; simp at this
  exact fun hc ↦ not_countable_Ioo Real.pi_pos <| countable_of_injOn hc
    (fun θ _ ↦ mem_sphere_zero_iff_norm.mpr (norm_cos_smul_add_sin_smul he₁ he₂ horth θ))
    (fun α hα β hβ heq ↦ by
      have h1 := congrArg (fun x ↦ inner ℝ x e₁) heq
      have horth' : inner ℝ e₂ e₁ = 0 := by rwa [real_inner_comm]
      simp only [inner_add_left, real_inner_smul_left, he₁, real_inner_self_eq_norm_sq, one_pow,
        mul_one, horth', mul_zero, add_zero] at h1
      exact Real.injOn_cos ⟨hα.1.le, hα.2.le⟩ ⟨hβ.1.le, hβ.2.le⟩ h1)

/-- Negative witness: for `2 ≤ finrank ℝ E`, no closed ball has countably many diameters. -/
theorem not_hasCountablyManyDiameters_closedBall [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) (x₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    ¬ (closedBall x₀ _ hr).HasCountablyManyDiameters := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact fun hc ↦ uncountable_sphere_of_two_le_finrank hdim
    (hc.mono fun _ hξ ↦ isDiameterDir_closedBall x₀ hr hξ)
end MaxWidthAndDiameters

section UnitSegmentWitness
/-- The symmetric unit segment $[-e_0, e_0] \subset \mathbb{R}^n$ (`[NeZero n]`). -/
noncomputable def unitSegment (n : ℕ) [NeZero n] : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  (singleton (-EuclideanSpace.single (0 : Fin n) (1 : ℝ))).convexJoin
    (singleton (EuclideanSpace.single (0 : Fin n) (1 : ℝ)))

theorem unitSegment_def (n : ℕ) [NeZero n] :
    unitSegment n = (singleton (-EuclideanSpace.single (0 : Fin n) (1 : ℝ))).convexJoin
      (singleton (EuclideanSpace.single (0 : Fin n) (1 : ℝ))) := (rfl)

@[simp, grind =] theorem innerSupportFun_unitSegment (n : ℕ) [NeZero n]
    (u : EuclideanSpace ℝ (Fin n)) : (unitSegment n).innerSupportFun u = |u 0| := by
  rw [unitSegment_def, innerSupportFun_convexJoin, innerSupportFun_singleton,
    innerSupportFun_singleton, inner_neg_left, EuclideanSpace.inner_single_left, map_one, one_mul,
    max_comm, abs_eq_max_neg]

@[simp, grind =] theorem innerWidth_unitSegment (n : ℕ) [NeZero n]
    (u : EuclideanSpace ℝ (Fin n)) : (unitSegment n).innerWidth u = 2 * |u 0| := by
  rw [innerWidth_def, innerSupportFun_unitSegment, innerSupportFun_unitSegment]; simp [two_mul]

@[simp, grind =] theorem maxWidth_unitSegment (n : ℕ) [NeZero n] :
    (unitSegment n).maxWidth = 2 := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm]; simp [e₀, PiLp.norm_single]
  refine le_antisymm (csSup_le ((Set.nonempty_of_mem he₀).image _) ?_)
    ((by simp [e₀] : (2 : ℝ) = (unitSegment n).innerWidth e₀).le.trans (innerWidth_le_maxWidth he₀))
  rintro _ ⟨u, hu, rfl⟩; rw [innerWidth_unitSegment]
  have hle : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin n)
  linarith [mem_sphere_zero_iff_norm.mp hu]

/-- The diameter directions of `unitSegment n` are precisely `±e₀`. -/
theorem isDiameterDir_unitSegment_iff (n : ℕ) [NeZero n] {ξ : EuclideanSpace ℝ (Fin n)} :
    (unitSegment n).IsDiameterDir ξ ↔ ξ = EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∨
      ξ = -EuclideanSpace.single (0 : Fin n) (1 : ℝ) := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp [isDiameterDir_iff, PiLp.norm_single]⟩
  rcases isDiameterDir_iff.mp h with ⟨hnorm, hw⟩
  rw [innerWidth_unitSegment, maxWidth_unitSegment] at hw
  have habs : |ξ 0| = 1 := by linarith
  have hsq_sum : ∑ i : Fin n, (ξ i) ^ 2 = 1 := by
    have hsq : ‖ξ‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq; simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hrest : ∀ i : Fin n, i ≠ 0 → ξ i = 0 := fun i hi ↦ by
    have h0 : (ξ 0) ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := {0, i}) (Finset.subset_univ _)
      fun j _ _ ↦ sq_nonneg (ξ j)
    rw [Finset.sum_pair hi.symm] at hle; exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (ξ i)])
  have hcoord (s : ℝ) (hs : ξ 0 = s) : ξ = s • EuclideanSpace.single (0 : Fin n) (1 : ℝ) := by
    ext i; by_cases hi : i = 0
    · subst hi; simp [hs]
    · simp [hi, hrest i hi]
  rcases (abs_eq zero_le_one).mp habs with h0 | h0
  · left; simpa using hcoord 1 h0
  · right; simpa using hcoord (-1) h0

/-- Positive witness: `unitSegment n` (`[NeZero n]`) has countably many diameters (only `±e₀`). -/
theorem hasCountablyManyDiameters_unitSegment (n : ℕ) [NeZero n] :
    (unitSegment n).HasCountablyManyDiameters := by
  rw [hasCountablyManyDiameters_iff, show {ξ : EuclideanSpace ℝ (Fin n) |
      (unitSegment n).IsDiameterDir ξ} = {EuclideanSpace.single (0 : Fin n) (1 : ℝ),
        -EuclideanSpace.single (0 : Fin n) (1 : ℝ)} from
    Set.ext fun _ ↦ isDiameterDir_unitSegment_iff n]
  exact Set.to_countable _
end UnitSegmentWitness

/-! ### Constant-width projection congruence rigidity -/

section ConstantWidthRigidity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- For a body of constant width `w`, `K.innerWidth u = w * ‖u‖` for every `u : E`. -/
theorem innerWidth_eq_mul_norm_of_hasConstantWidth {K : ConvexBody E} {w : ℝ}
    (hK : K.HasConstantWidth w) (u : E) : K.innerWidth u = w * ‖u‖ := by
  by_cases hu : u = 0; · simp [hu]
  calc K.innerWidth u = K.innerWidth (‖u‖ • (‖u‖⁻¹ • u)) := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
    _ = |‖u‖| * K.innerWidth (‖u‖⁻¹ • u) := K.innerWidth_smul ‖u‖ _
    _ = w * ‖u‖ := by
        rw [abs_of_nonneg (norm_nonneg u),
          hasConstantWidth_iff_forall_innerWidth.mp hK _ (norm_inv_norm_smul hu), mul_comm]

/-- **Constant-width inclusion rigidity**: same constant width and $K \le L$ implies $K = L$. -/
theorem eq_of_le_of_hasConstantWidth {K L : ConvexBody E} {w : ℝ}
    (hK : K.HasConstantWidth w) (hL : L.HasConstantWidth w) (hle : K ≤ L) : K = L := by
  refine le_antisymm hle (PaperLib.ConvexBody.le_iff_forall_innerSupportFun_le.mpr fun u ↦ ?_)
  have hw : K.innerWidth u = L.innerWidth u := by
    rw [innerWidth_eq_mul_norm_of_hasConstantWidth hK,
      innerWidth_eq_mul_norm_of_hasConstantWidth hL]
  rw [innerWidth_def, innerWidth_def] at hw
  linarith [PaperLib.ConvexBody.le_iff_forall_innerSupportFun_le.mp hle (-u)]

/-- **Constant-width projection congruence rigidity**: if `K` and `L` have the same constant width
`w` and a linear isometry `φ` fixing `ξ` maps `K | ξᗮ` into `L | ξᗮ`, then
`φ(K | ξᗮ) = L | ξᗮ`. -/
theorem image_hyperplaneProj_eq_of_subset_of_hasConstantWidth (ξ : E) {K L : ConvexBody E} {w : ℝ}
    (hK : K.HasConstantWidth w) (hL : L.HasConstantWidth w) {φ : E ≃ₗᵢ[ℝ] E} (hξ : φ ξ = ξ)
    (hsub : φ '' (PaperLib.ConvexBody.hyperplaneProj ξ K : Set E) ⊆
      (PaperLib.ConvexBody.hyperplaneProj ξ L : Set E)) :
    φ '' (PaperLib.ConvexBody.hyperplaneProj ξ K : Set E) =
      (PaperLib.ConvexBody.hyperplaneProj ξ L : Set E) := by
  rw [PaperLib.ConvexBody.coe_hyperplaneProj, PaperLib.ConvexBody.coe_hyperplaneProj] at hsub ⊢
  have hle :=
    (PaperLib.ConvexBody.image_hyperplaneProj_subset_iff_innerSupportFun_le ξ K L hξ).mp hsub
  rw [PaperLib.ConvexBody.image_hyperplaneProj_eq_iff_innerSupportFun_eq ξ K L hξ]; intro u hu
  have hw : K.innerWidth (φ.symm u) = L.innerWidth u := by
    rw [innerWidth_eq_mul_norm_of_hasConstantWidth hK,
      innerWidth_eq_mul_norm_of_hasConstantWidth hL, φ.symm.norm_map]
  rw [innerWidth_def, innerWidth_def, ← map_neg] at hw
  linarith [hle u hu, hle (-u) (Submodule.neg_mem _ hu)]
end ConstantWidthRigidity
end ConvexBody

/-! ### Great circles in $\mathbb{R}^3$ (`Convex.greatCircle3D`) -/

namespace Convex
section GreatCircle3D
variable {ξ₀ w d : EuclideanSpace ℝ (Fin 3)}
/-- The great circle $S^1(\xi_0) = \{w \in S^2 \mid \langle w, \xi_0 \rangle = 0\}$ in
$\mathbb{R}^3$. -/
def greatCircle3D (ξ₀ : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | inner ℝ w ξ₀ = 0}

theorem greatCircle3D_def (ξ₀ : EuclideanSpace ℝ (Fin 3)) : greatCircle3D ξ₀ =
    {w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | inner ℝ w ξ₀ = 0} := (rfl)

@[simp, grind =] theorem mem_greatCircle3D_iff :
    w ∈ greatCircle3D ξ₀ ↔ ‖w‖ = 1 ∧ inner ℝ w ξ₀ = 0 := by
  rw [greatCircle3D_def, mem_sep_iff, mem_sphere_zero_iff_norm]

theorem mem_greatCircle3D_iff_orthogonal : w ∈ greatCircle3D ξ₀ ↔
    w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ w ∈ (ℝ ∙ ξ₀)ᗮ := by
  rw [greatCircle3D_def, mem_sep_iff, Submodule.mem_orthogonal_singleton_iff_inner_left]

@[simp, grind =] theorem greatCircle3D_neg (ξ₀ : EuclideanSpace ℝ (Fin 3)) :
    greatCircle3D (-ξ₀) = greatCircle3D ξ₀ := by ext u; simp [inner_neg_right]

theorem neg_mem_greatCircle3D (hw : w ∈ greatCircle3D ξ₀) : -w ∈ greatCircle3D ξ₀ := by
  rw [mem_greatCircle3D_iff] at hw ⊢
  exact ⟨by simpa using hw.1, by rw [inner_neg_left, hw.2, neg_zero]⟩

theorem isClosed_greatCircle3D (ξ₀ : EuclideanSpace ℝ (Fin 3)) : IsClosed (greatCircle3D ξ₀) :=
  isClosed_sphere.inter (isClosed_eq (continuous_id.inner continuous_const) continuous_const)

theorem isCompact_greatCircle3D (ξ₀ : EuclideanSpace ℝ (Fin 3)) : IsCompact (greatCircle3D ξ₀) :=
  (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset
    (isClosed_greatCircle3D ξ₀) (fun _ h ↦ h.1)

/-- Every vector `u ∈ ℝ³` is orthogonal to some `w ∈ greatCircle3D ξ₀`. -/
theorem exists_mem_greatCircle3D_mem_orthogonal (ξ₀ u : EuclideanSpace ℝ (Fin 3)) :
    ∃ w ∈ greatCircle3D ξ₀, u ∈ (ℝ ∙ w)ᗮ := by
  obtain ⟨w, hw_norm, hξw, huw⟩ := exists_unit_orthogonal_pair_finThree ξ₀ u
  exact ⟨w, mem_greatCircle3D_iff.mpr ⟨hw_norm, by rwa [real_inner_comm]⟩,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr huw⟩

/-- For every nonzero `ξ₀ ∈ ℝ³`, the great circle `greatCircle3D ξ₀` is connected. -/
theorem isConnected_greatCircle3D (hξ₀ : ξ₀ ≠ 0) : IsConnected (greatCircle3D ξ₀) := by
  let v₀ : EuclideanSpace ℝ (Fin 3) := ‖ξ₀‖⁻¹ • ξ₀
  have hv₀ : ‖v₀‖ = 1 := norm_inv_norm_smul hξ₀
  obtain ⟨e₁, he₁, h01, _⟩ := exists_unit_orthogonal_pair_finThree v₀ 0
  obtain ⟨e₂, he₂, h02, h12⟩ := exists_unit_orthogonal_pair_finThree v₀ e₁
  obtain ⟨ob, hob⟩ := exists_orthonormalBasis_finThree hv₀ he₁ he₂ h01 h02 h12
  have h1ξ : inner ℝ e₁ ξ₀ = 0 := by
    have := mul_eq_zero.mp (by rwa [real_inner_smul_left] at h01 : ‖ξ₀‖⁻¹ * inner ℝ ξ₀ e₁ = 0)
    rw [real_inner_comm]; exact this.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hξ₀))
  have h2ξ : inner ℝ e₂ ξ₀ = 0 := by
    have := mul_eq_zero.mp (by rwa [real_inner_smul_left] at h02 : ‖ξ₀‖⁻¹ * inner ℝ ξ₀ e₂ = 0)
    rw [real_inner_comm]; exact this.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hξ₀))
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ ↦ Real.cos θ • e₁ + Real.sin θ • e₂
  have hrange : γ '' Set.univ = greatCircle3D ξ₀ := by
    ext u; simp only [mem_image, mem_univ, true_and, mem_greatCircle3D_iff]
    refine ⟨fun ⟨θ, hθ⟩ ↦ hθ ▸ ⟨norm_cos_smul_add_sin_smul he₁ he₂ h12 θ,
      by simp [γ, inner_add_left, real_inner_smul_left, h1ξ, h2ξ]⟩, fun ⟨hu_norm, hu_orth⟩ ↦ ?_⟩
    have hsum := ob.sum_repr' u; rw [Fin.sum_univ_three] at hsum
    have hv₀u : inner ℝ v₀ u = 0 := by rw [real_inner_smul_left, real_inner_comm, hu_orth, mul_zero]
    simp only [hob, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hv₀u, zero_smul,
      zero_add] at hsum
    have hsq : inner ℝ e₁ u ^ 2 + inner ℝ e₂ u ^ 2 = 1 := by
      have hn : ‖inner ℝ e₁ u • e₁ + inner ℝ e₂ u • e₂‖ ^ 2 = 1 := by rw [hsum, hu_norm, one_pow]
      rwa [norm_add_sq_real, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, h12,
        mul_zero, mul_zero, mul_zero, add_zero] at hn
    obtain ⟨θ, hc, hs⟩ := exists_angle_of_sq_add_sq hsq
    exact ⟨θ, by simp only [γ, hc, hs]; exact hsum⟩
  rw [← hrange]; exact isConnected_univ.image γ ((Real.continuous_cos.smul continuous_const).add
    (Real.continuous_sin.smul continuous_const)).continuousOn

private lemma finite_greatCircle3D_orthogonal_vector
    (hξ₀ : ‖ξ₀‖ = 1) (hd : ‖d‖ = 1) (hd_ne : d ≠ ξ₀) (hd_neg : d ≠ -ξ₀) :
    {u ∈ greatCircle3D ξ₀ | inner ℝ d u = 0}.Finite := by
  let d₀ := (ℝ ∙ ξ₀)ᗮ.starProjection d
  have hd₀_ne : d₀ ≠ 0 := fun h0 ↦ by
    have hdeq : d = inner ℝ d ξ₀ • ξ₀ :=
      sub_eq_zero.mp ((starProjection_orthogonal_eq_sub_inner_smul hξ₀ d).symm.trans h0)
    have hnorm : |inner ℝ d ξ₀| = 1 := by
      have := congrArg norm hdeq; rw [hd, norm_smul, Real.norm_eq_abs, hξ₀, mul_one] at this
      exact this.symm
    rcases (abs_eq zero_le_one).mp hnorm with h1 | h1
    · exact hd_ne (by rw [hdeq, h1, one_smul])
    · exact hd_neg (by rw [hdeq, h1, neg_one_smul])
  let d₁ := ‖d₀‖⁻¹ • d₀
  have hξd₁ : inner ℝ ξ₀ d₁ = 0 := by
    rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (Submodule.starProjection_apply_mem _ d), mul_zero]
  obtain ⟨u₀, hu₀, hξu₀, hd₁u₀⟩ := exists_unit_orthogonal_pair_finThree ξ₀ d₁
  obtain ⟨ob, hob⟩ := exists_orthonormalBasis_finThree hξ₀ (norm_inv_norm_smul hd₀_ne) hu₀
    hξd₁ hξu₀ hd₁u₀
  refine (Set.toFinite ({u₀, -u₀} : Set _)).subset fun u ⟨hu_gc, hdu⟩ ↦ ?_
  rcases mem_greatCircle3D_iff.mp hu_gc with ⟨hu_norm, hu_ξ⟩
  have hξu : inner ℝ ξ₀ u = 0 := by rwa [real_inner_comm]
  have hd₁u : inner ℝ d₁ u = 0 := by
    change inner ℝ (‖d₀‖⁻¹ • (ℝ ∙ ξ₀)ᗮ.starProjection d) u = 0
    rw [real_inner_smul_left, starProjection_orthogonal_eq_sub_inner_smul hξ₀ d, inner_sub_left,
      real_inner_smul_left, hξu, mul_zero, sub_zero, hdu, mul_zero]
  have hsum := ob.sum_repr' u; rw [Fin.sum_univ_three] at hsum
  simp only [hob, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hξu, zero_smul,
    zero_add] at hsum
  change inner ℝ d₁ u • d₁ + inner ℝ u₀ u • u₀ = u at hsum
  rw [hd₁u, zero_smul, zero_add] at hsum
  have ht : |inner ℝ u₀ u| = 1 := by
    have := congrArg norm hsum; rwa [norm_smul, Real.norm_eq_abs, hu₀, mul_one, hu_norm] at this
  rcases (abs_eq zero_le_one).mp ht with ht1 | ht1 <;> [left; right] <;>
    simpa [ht1] using hsum.symm

/-- For countable $D \subseteq S^2 \setminus \{\xi_0, -\xi_0\}$ ($\|\xi_0\| = 1$), the points of
$S^1(\xi_0)$ avoiding all $d^\perp$ ($d \in D$) are dense in $S^1(\xi_0)$. -/
theorem dense_greatCircle3D_avoiding_countable
    (hξ₀ : ξ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_sub : D ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {ξ₀, -ξ₀})
    (hD_count : D.Countable) :
    greatCircle3D ξ₀ ⊆ closure {u ∈ greatCircle3D ξ₀ | ∀ x ∈ D, inner ℝ x u ≠ 0} := by
  have hB : (⋃ x ∈ D, {u ∈ greatCircle3D ξ₀ | inner ℝ x u = 0}).Countable := hD_count.biUnion
    fun x hx ↦ (finite_greatCircle3D_orthogonal_vector (mem_sphere_zero_iff_norm.mp hξ₀)
      (mem_sphere_zero_iff_norm.mp (hD_sub hx).1)
      (fun h ↦ (hD_sub hx).2 (Or.inl h)) (fun h ↦ (hD_sub hx).2 (Or.inr h))).countable
  intro w₀ hw₀; rw [Metric.mem_closure_iff]; intro ε hε
  rcases mem_greatCircle3D_iff.mp hw₀ with ⟨hw₀_norm, hw₀_ξ⟩
  obtain ⟨w₁, hw₁_norm, hξw₁, hw₀w₁⟩ := exists_unit_orthogonal_pair_finThree ξ₀ w₀
  have hw₁_ξ : inner ℝ w₁ ξ₀ = 0 := by rwa [real_inner_comm]
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ Real.cos t • w₀ + Real.sin t • w₁
  have hγ_gc (t : ℝ) : γ t ∈ greatCircle3D ξ₀ := mem_greatCircle3D_iff.mpr
    ⟨norm_cos_smul_add_sin_smul hw₀_norm hw₁_norm hw₀w₁ t,
      by simp [γ, inner_add_left, real_inner_smul_left, hw₀_ξ, hw₁_ξ]⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuous_iff.mp
    ((Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const) : Continuous γ) 0 ε hε
  let δ : ℝ := min δ₁ (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos Real.pi_pos)
  have hex : ∃ t ∈ Set.Ioo (-δ) δ, γ t ∉ ⋃ x ∈ D, {u ∈ greatCircle3D ξ₀ | inner ℝ x u = 0} :=
    by by_contra h; push Not at h
       exact not_countable_Ioo (by linarith : -δ < δ) <| countable_of_injOn hB h fun α hα β hβ heq ↦
         by have h1 := congrArg (fun x ↦ inner ℝ x w₁) heq
            simp only [γ, inner_add_left, real_inner_smul_left, hw₁_norm,
              real_inner_self_eq_norm_sq, one_pow, mul_one, hw₀w₁, mul_zero, zero_add] at h1
            have := min_le_right δ₁ (Real.pi / 2)
            exact Real.injOn_sin ⟨by linarith [hα.1], by linarith [hα.2]⟩
              ⟨by linarith [hβ.1], by linarith [hβ.2]⟩ h1
  obtain ⟨t, ht, hnotB⟩ := hex
  refine ⟨γ t, ⟨hγ_gc t, fun x hx h0 ↦ hnotB (mem_biUnion hx ⟨hγ_gc t, h0⟩)⟩, ?_⟩
  rw [dist_comm, show w₀ = γ 0 by simp [γ]]; apply hδ₁; rw [Real.dist_eq, sub_zero, abs_lt]
  have := min_le_left δ₁ (Real.pi / 2); exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
end GreatCircle3D
end Convex

/-! ### 2D subspace-rotation rigidity and closedness of projection loci -/

namespace LinearIsometryEquiv
section RotationRigidity
variable {w ξ₀ : EuclideanSpace ℝ (Fin 3)}
  {φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}

private lemma eq_smul_on_orthogonal_of_isSubspaceRotation_finThree
    (hw : ‖w‖ = 1) (hξ₀ : ‖ξ₀‖ = 1) (horth : inner ℝ w ξ₀ = 0)
    (hφ : PaperLib.LinearIsometryEquiv.IsSubspaceRotation w φ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hmap : φ ξ₀ = σ • ξ₀) :
    ∀ x ∈ (ℝ ∙ w)ᗮ, φ x = σ • x := by
  obtain ⟨v, hv_norm, hwv, hξv⟩ := exists_unit_orthogonal_pair_finThree w ξ₀
  obtain ⟨ob, hob⟩ := exists_orthonormalBasis_finThree hw hξ₀ hv_norm horth hwv hξv
  have hvw : inner ℝ v w = 0 := by rwa [real_inner_comm]
  have hvξ : inner ℝ v ξ₀ = 0 := by rwa [real_inner_comm]
  have hξw : inner ℝ ξ₀ w = 0 := by rwa [real_inner_comm]
  have hφw := hφ.map_axis
  have hφv_w : inner ℝ (φ v) w = 0 := by conv_lhs => rw [← hφw]; rw [φ.inner_map_map, hvw]
  have hφv_ξ : inner ℝ (φ v) ξ₀ = 0 :=
    (mul_eq_zero.mp (show σ * inner ℝ (φ v) ξ₀ = 0 by
      rw [← real_inner_smul_right, ← hmap, φ.inner_map_map, hvξ])).resolve_left
      (by rcases hσ with rfl | rfl <;> norm_num)
  let c : ℝ := inner ℝ (φ v) v
  have hφv_eq : φ v = c • v := by
    have hsum := ob.sum_repr' (φ v); rw [Fin.sum_univ_three] at hsum
    simp only [hob, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsum
    rw [real_inner_comm (φ v) w, hφv_w, real_inner_comm (φ v) ξ₀, hφv_ξ,
      real_inner_comm (φ v) v] at hsum; simpa [c] using hsum.symm
  have hmat : LinearMap.toMatrix ob.toBasis ob.toBasis φ.toLinearMap =
      Matrix.diagonal ![1, σ, c] := by
    ext i j; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hob j,
      OrthonormalBasis.coe_toBasis_repr_apply, ob.repr_apply_apply, hob i]
    fin_cases j
    · change inner ℝ ((![w, ξ₀, v] : Fin 3 → _) i) (φ w) = _
      rw [hφw]; fin_cases i <;> simp [hw, hξw, hvw]
    · change inner ℝ ((![w, ξ₀, v] : Fin 3 → _) i) (φ ξ₀) = _
      rw [hmap, real_inner_smul_right]; fin_cases i <;> simp [hξ₀, horth, hvξ]
    · change inner ℝ ((![w, ξ₀, v] : Fin 3 → _) i) (φ v) = _
      rw [hφv_eq, real_inner_smul_right]; fin_cases i <;> simp [hv_norm, hwv, hξv]
  have hc : c = σ := by
    have h1 : LinearMap.det φ.toLinearMap = 1 :=
      PaperLib.LinearIsometryEquiv.isRotation_iff.mp hφ.isRotation
    rw [← LinearMap.det_toMatrix ob.toBasis, hmat, Matrix.det_diagonal, Fin.prod_univ_three] at h1
    have hprod : σ * c = 1 := by simpa using h1
    rcases hσ with rfl | rfl <;> linarith
  intro x hx; have hsum := ob.sum_repr' x; rw [Fin.sum_univ_three] at hsum
  simp only [hob, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsum
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx, zero_smul, zero_add] at hsum
  rw [← hsum, map_add, map_smul, map_smul, hmap, hφv_eq, hc]; simp only [smul_add, smul_smul,
    mul_comm]

/-- A subspace rotation in $\mathbb{R}^3$ around a unit vector $w$ fixing a unit vector
$\xi_0 \in w^\perp$ is the identity on all of $\mathbb{R}^3$. -/
theorem eq_refl_of_isSubspaceRotation_map_eq (hw : ‖w‖ = 1) (hξ₀ : ‖ξ₀‖ = 1)
    (horth : inner ℝ w ξ₀ = 0) (hφ : PaperLib.LinearIsometryEquiv.IsSubspaceRotation w φ)
    (hmap : φ ξ₀ = ξ₀) :
    φ = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  have horth_id := eq_smul_on_orthogonal_of_isSubspaceRotation_finThree hw hξ₀ horth hφ
    (Or.inl rfl) (by simpa using hmap)
  ext x; have hdecomp : x = (ℝ ∙ w)ᗮ.starProjection x + inner ℝ x w • w := by
    rw [starProjection_orthogonal_eq_sub_inner_smul hw x]; abel
  conv_lhs => rw [hdecomp]
  rw [map_add, map_smul, horth_id _ (Submodule.starProjection_apply_mem _ x), one_smul,
    hφ.map_axis, ← hdecomp]; rfl

/-- A subspace rotation in $\mathbb{R}^3$ around a unit vector $w$ sending a unit vector
$\xi_0 \in w^\perp$ to $-\xi_0$ acts as negation (`x ↦ -x`) on all of $w^\perp$. -/
theorem map_eq_neg_on_orthogonal_of_isSubspaceRotation_map_neg (hw : ‖w‖ = 1) (hξ₀ : ‖ξ₀‖ = 1)
    (horth : inner ℝ w ξ₀ = 0) (hφ : PaperLib.LinearIsometryEquiv.IsSubspaceRotation w φ)
    (hmap : φ ξ₀ = -ξ₀) :
    ∀ x ∈ (ℝ ∙ w)ᗮ, φ x = -x := fun x hx ↦ by
  simpa using eq_smul_on_orthogonal_of_isSubspaceRotation_finThree hw hξ₀ horth hφ
    (Or.inr rfl) (by simpa using hmap) x hx
end RotationRigidity
end LinearIsometryEquiv

namespace ConvexBody

section ClosednessOfProjectionLoci
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- In any complete real inner product space, the set of unit directions `w` where
`K.hyperplaneProj w ≤ L.hyperplaneProj w` is closed. -/
theorem isClosed_sphere_hyperplaneProj_le (K L : ConvexBody E) :
    IsClosed {w ∈ Metric.sphere (0 : E) 1 |
      PaperLib.ConvexBody.hyperplaneProj w K ≤ PaperLib.ConvexBody.hyperplaneProj w L} := by
  have heq : {w ∈ Metric.sphere (0 : E) 1 |
        PaperLib.ConvexBody.hyperplaneProj w K ≤ PaperLib.ConvexBody.hyperplaneProj w L} =
      Metric.sphere (0 : E) 1 ∩ ⋂ u : E, {w : E | K.innerSupportFun (u - inner ℝ u w • w) ≤
        L.innerSupportFun (u - inner ℝ u w • w)} := by
    ext w; simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]; refine and_congr_right fun hw ↦ ?_
    have h := PaperLib.ConvexBody.image_hyperplaneProj_subset_iff_innerSupportFun_le w K L
      (φ := LinearIsometryEquiv.refl ℝ E) rfl
    have hsymm : ∀ u : E, (LinearIsometryEquiv.refl ℝ E).symm u = u := fun _ ↦ rfl
    simp_rw [hsymm] at h
    rw [← PaperLib.ConvexBody.coe_hyperplaneProj, ← PaperLib.ConvexBody.coe_hyperplaneProj,
      show (LinearIsometryEquiv.refl ℝ E) '' (PaperLib.ConvexBody.hyperplaneProj w K : Set E) =
        (PaperLib.ConvexBody.hyperplaneProj w K : Set E) by ext; simp,
      SetLike.coe_subset_coe] at h
    rw [h]
    exact ⟨fun hm u ↦ hm _ (by
        rw [← starProjection_orthogonal_eq_sub_inner_smul (mem_sphere_zero_iff_norm.mp hw) u]
        exact Submodule.starProjection_apply_mem _ u),
      fun hm u hu ↦ by simpa [Submodule.mem_orthogonal_singleton_iff_inner_left.mp hu] using hm u⟩
  rw [heq]; refine isClosed_sphere.inter (isClosed_iInter fun u ↦ ?_)
  have hc : Continuous (fun w : E ↦ u - inner ℝ u w • w) :=
    continuous_const.sub ((continuous_const.inner continuous_id).smul continuous_id)
  exact isClosed_le (K.innerSupportFun_continuous.comp hc) (L.innerSupportFun_continuous.comp hc)

/-- The set of unit directions `w` where `K.hyperplaneProj w = L.hyperplaneProj w` is closed. -/
theorem isClosed_sphere_hyperplaneProj_eq (K L : ConvexBody E) :
    IsClosed {w ∈ Metric.sphere (0 : E) 1 |
      PaperLib.ConvexBody.hyperplaneProj w K = PaperLib.ConvexBody.hyperplaneProj w L} := by
  rw [show {w ∈ Metric.sphere (0 : E) 1 |
        PaperLib.ConvexBody.hyperplaneProj w K = PaperLib.ConvexBody.hyperplaneProj w L} =
      {w ∈ Metric.sphere (0 : E) 1 |
        PaperLib.ConvexBody.hyperplaneProj w K ≤ PaperLib.ConvexBody.hyperplaneProj w L} ∩
      {w ∈ Metric.sphere (0 : E) 1 |
        PaperLib.ConvexBody.hyperplaneProj w L ≤ PaperLib.ConvexBody.hyperplaneProj w K} by
    ext w; simp only [mem_inter_iff, mem_sep_iff, le_antisymm_iff]; tauto]
  exact (isClosed_sphere_hyperplaneProj_le K L).inter (isClosed_sphere_hyperplaneProj_le L K)
end ClosednessOfProjectionLoci

section GreatCircle3DProjectionAndAlignment
variable {K L : ConvexBody (EuclideanSpace ℝ (Fin 3))} {ξ₀ w b : EuclideanSpace ℝ (Fin 3)}
  {φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
/-- Closedness of `{w ∈ greatCircle3D ξ₀ | K.hyperplaneProj w ≤ L.hyperplaneProj w}`. -/
theorem isClosed_greatCircle3D_hyperplaneProj_subset (ξ₀ : EuclideanSpace ℝ (Fin 3))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) : IsClosed {w ∈ Convex.greatCircle3D ξ₀ |
      PaperLib.ConvexBody.hyperplaneProj w K ≤ PaperLib.ConvexBody.hyperplaneProj w L} := by
  rw [show {w ∈ Convex.greatCircle3D ξ₀ |
        PaperLib.ConvexBody.hyperplaneProj w K ≤ PaperLib.ConvexBody.hyperplaneProj w L} =
      Convex.greatCircle3D ξ₀ ∩ {w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        PaperLib.ConvexBody.hyperplaneProj w K ≤ PaperLib.ConvexBody.hyperplaneProj w L} from
    Set.ext fun _ ↦ ⟨fun ⟨h, hle⟩ ↦ ⟨h, h.1, hle⟩, fun ⟨h, _, hle⟩ ↦ ⟨h, hle⟩⟩]
  exact (Convex.isClosed_greatCircle3D ξ₀).inter (isClosed_sphere_hyperplaneProj_le K L)

/-- Closedness of `{w ∈ greatCircle3D ξ₀ | K.hyperplaneProj w = L.hyperplaneProj w}`. -/
theorem isClosed_greatCircle3D_hyperplaneProj_eq (ξ₀ : EuclideanSpace ℝ (Fin 3))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) : IsClosed {w ∈ Convex.greatCircle3D ξ₀ |
      PaperLib.ConvexBody.hyperplaneProj w K = PaperLib.ConvexBody.hyperplaneProj w L} := by
  rw [show {w ∈ Convex.greatCircle3D ξ₀ |
        PaperLib.ConvexBody.hyperplaneProj w K = PaperLib.ConvexBody.hyperplaneProj w L} =
      Convex.greatCircle3D ξ₀ ∩ {w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        PaperLib.ConvexBody.hyperplaneProj w K = PaperLib.ConvexBody.hyperplaneProj w L} from
    Set.ext fun _ ↦ ⟨fun ⟨h, hEq⟩ ↦ ⟨h, h.1, hEq⟩, fun ⟨h, _, hEq⟩ ↦ ⟨h, hEq⟩⟩]
  exact (Convex.isClosed_greatCircle3D ξ₀).inter (isClosed_sphere_hyperplaneProj_eq K L)

/-- Closedness of `{w ∈ greatCircle3D ξ₀ | K.hyperplaneProj w = (-1 : ℝ) • L.hyperplaneProj w}`. -/
theorem isClosed_greatCircle3D_hyperplaneProj_eq_neg (ξ₀ : EuclideanSpace ℝ (Fin 3))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) : IsClosed {w ∈ Convex.greatCircle3D ξ₀ |
      PaperLib.ConvexBody.hyperplaneProj w K =
        (-1 : ℝ) • PaperLib.ConvexBody.hyperplaneProj w L} := by
  simpa only [← hyperplaneProj_smul] using
    isClosed_greatCircle3D_hyperplaneProj_eq ξ₀ K ((-1 : ℝ) • L)

/-- If `ξ₀` is a diameter direction of `K` and `w ∈ greatCircle3D ξ₀`, then `ξ₀` is a diameter
direction of `K.hyperplaneProj w` with the same maximum width `K.maxWidth`. -/
theorem isDiameterDir_hyperplaneProj_of_mem_greatCircle3D
    (hξ₀ : K.IsDiameterDir ξ₀) (hw : w ∈ Convex.greatCircle3D ξ₀) :
    (PaperLib.ConvexBody.hyperplaneProj w K).IsDiameterDir ξ₀ ∧
      (PaperLib.ConvexBody.hyperplaneProj w K).maxWidth = K.maxWidth := by
  have horth : ξ₀ ∈ (ℝ ∙ w)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (Convex.mem_greatCircle3D_iff.mp hw).2
  exact ⟨isDiameterDir_hyperplaneProj_of_mem_orthogonal hξ₀ horth,
    maxWidth_hyperplaneProj_eq_of_isDiameterDir hξ₀ horth⟩

private lemma isDiameterDir_map_of_vadd_hyperplaneProj_subset (hmax : K.maxWidth = L.maxWidth)
    (hξ₀ : K.IsDiameterDir ξ₀) (hw : w ∈ Convex.greatCircle3D ξ₀)
    (hφ : PaperLib.LinearIsometryEquiv.IsSubspaceRotation w φ)
    (hsub : b +ᵥ (φ '' (PaperLib.ConvexBody.hyperplaneProj w K : Set (EuclideanSpace ℝ (Fin 3)))) ⊆
      (PaperLib.ConvexBody.hyperplaneProj w L : Set (EuclideanSpace ℝ (Fin 3)))) :
    L.IsDiameterDir (φ ξ₀) ∧ φ ξ₀ ∈ (ℝ ∙ w)ᗮ := by
  have hξ_orth : ξ₀ ∈ (ℝ ∙ w)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (Convex.mem_greatCircle3D_iff.mp hw).2
  obtain ⟨aK, bK, hdiamK⟩ := exists_isDiameterInDir_of_isDiameterDir hξ₀
  have hdiamPK := isDiameterInDir_hyperplaneProj hdiamK hξ_orth
  have hφξ_orth : φ ξ₀ ∈ (ℝ ∙ w)ᗮ :=
    (PaperLib.LinearIsometryEquiv.mem_orthogonal_iff_of_map_eq hφ.map_axis ξ₀).mpr hξ_orth
  have hφξ_sph : φ ξ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, φ.norm_map, mem_sphere_zero_iff_norm.mp hξ₀.1]
  refine ⟨⟨hφξ_sph, le_antisymm (innerWidth_le_maxWidth hφξ_sph) ?_⟩, hφξ_orth⟩
  rw [← innerWidth_hyperplaneProj w L hφξ_orth]
  exact le_innerWidth_of_sub_eq_smul (mem_sphere_zero_iff_norm.mp hφξ_sph)
    (hsub ⟨_, ⟨_, hdiamPK.2.1, rfl⟩, rfl⟩) (hsub ⟨_, ⟨_, hdiamPK.2.2.1, rfl⟩, rfl⟩)
    (by simp only [vadd_eq_add]; rw [add_sub_add_left_eq_sub, ← map_sub, hdiamPK.2.2.2,
      maxWidth_hyperplaneProj_eq_of_isDiameterDir hξ₀ hξ_orth, hmax, map_smul])

/-- **Side-projection diameter alignment (with translation)**: if `w ∈ greatCircle3D ξ₀`, `φ` is a
subspace rotation around `w`, `b +ᵥ φ(K | wᗮ) ⊆ L | wᗮ`, `K.maxWidth = L.maxWidth` with diameter
direction `ξ₀`, and `±ξ₀` are the only diameter directions of `L` in `wᗮ`, then `φ = refl` or
`φ = -id` on `wᗮ`. -/
theorem side_projection_diameter_alignment_vadd (hmax : K.maxWidth = L.maxWidth)
    (hξ₀ : K.IsDiameterDir ξ₀) (hw : w ∈ Convex.greatCircle3D ξ₀)
    (hL_uniq : ∀ η, L.IsDiameterDir η → η ∈ (ℝ ∙ w)ᗮ → η = ξ₀ ∨ η = -ξ₀)
    (hφ : PaperLib.LinearIsometryEquiv.IsSubspaceRotation w φ)
    (hsub : b +ᵥ (φ '' (PaperLib.ConvexBody.hyperplaneProj w K : Set (EuclideanSpace ℝ (Fin 3)))) ⊆
      (PaperLib.ConvexBody.hyperplaneProj w L : Set (EuclideanSpace ℝ (Fin 3)))) :
    (φ ξ₀ = ξ₀ ∧ φ = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) ∨
      (φ ξ₀ = -ξ₀ ∧ ∀ x ∈ (ℝ ∙ w)ᗮ, φ x = -x) := by
  have ⟨hw_norm, hw_ξ⟩ := Convex.mem_greatCircle3D_iff.mp hw
  obtain ⟨hdir, horth⟩ := isDiameterDir_map_of_vadd_hyperplaneProj_subset hmax hξ₀ hw hφ hsub
  rcases hL_uniq (φ ξ₀) hdir horth with hpos | hneg
  · exact Or.inl ⟨hpos, LinearIsometryEquiv.eq_refl_of_isSubspaceRotation_map_eq
      hw_norm (mem_sphere_zero_iff_norm.mp hξ₀.1) hw_ξ hφ hpos⟩
  · exact Or.inr ⟨hneg, LinearIsometryEquiv.map_eq_neg_on_orthogonal_of_isSubspaceRotation_map_neg
      hw_norm (mem_sphere_zero_iff_norm.mp hξ₀.1) hw_ξ hφ hneg⟩

/-- **Side-projection diameter alignment** (pure subspace rotation, no translation):
if `φ(K | wᗮ) ⊆ L | wᗮ`, `K` has diameter `L.maxWidth` along `ξ₀`, `w ∈ greatCircle3D ξ₀`, and
`±ξ₀` are the only diameter directions of `L.hyperplaneProj w` in `wᗮ`, then `φ = id` or
`φ = -id` on `wᗮ`. -/
theorem side_projection_diameter_alignment (hmax : K.maxWidth = L.maxWidth)
    (hξ₀ : K.IsDiameterDir ξ₀) (hw : w ∈ Convex.greatCircle3D ξ₀)
    (hL_uniq : ∀ η, (PaperLib.ConvexBody.hyperplaneProj w L).IsDiameterDir η →
      η ∈ (ℝ ∙ w)ᗮ → η = ξ₀ ∨ η = -ξ₀)
    (hφ : PaperLib.LinearIsometryEquiv.IsSubspaceRotation w φ)
    (hsub : φ '' (PaperLib.ConvexBody.hyperplaneProj w K : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      (PaperLib.ConvexBody.hyperplaneProj w L : Set (EuclideanSpace ℝ (Fin 3)))) :
    (φ ξ₀ = ξ₀ ∧ φ = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) ∨
      (φ ξ₀ = -ξ₀ ∧ ∀ x ∈ (ℝ ∙ w)ᗮ, φ x = -x) := by
  have hξ_orth : ξ₀ ∈ (ℝ ∙ w)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (Convex.mem_greatCircle3D_iff.mp hw).2
  have hmaxPL : (PaperLib.ConvexBody.hyperplaneProj w L).maxWidth = L.maxWidth := le_antisymm
    (maxWidth_hyperplaneProj_le w L) <| by
    rw [← hmax, ← maxWidth_hyperplaneProj_eq_of_isDiameterDir hξ₀ hξ_orth,
      ← maxWidth_map_linearIsometryEquiv φ (PaperLib.ConvexBody.hyperplaneProj w K)]
    exact maxWidth_mono (by rw [← SetLike.coe_subset_coe, coe_map]; exact hsub)
  exact side_projection_diameter_alignment_vadd hmax hξ₀ hw
    (fun η hη horth ↦ hL_uniq η ((isDiameterDir_hyperplaneProj_iff_of_maxWidth_eq hmaxPL
      horth).mpr hη) horth) hφ (by rwa [zero_vadd])

/-- **Centered side-projection alignment**: if `K` and `L` share centered diameter endpoints
`±(L.maxWidth / 2) • ξ₀`, `b +ᵥ φ(K | wᗮ) ⊆ L | wᗮ`, and `±ξ₀` are the only diameter directions of
`L` in `wᗮ`, then `b = 0` and either `φ = refl` or `φ = -id` on `wᗮ`. -/
theorem side_projection_diameter_alignment_centered (hmax : K.maxWidth = L.maxWidth)
    (hξ₀ : ξ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hK_pos : (L.maxWidth / 2) • ξ₀ ∈ K) (hK_neg : -(L.maxWidth / 2) • ξ₀ ∈ K)
    (hL_pos : (L.maxWidth / 2) • ξ₀ ∈ L) (hL_neg : -(L.maxWidth / 2) • ξ₀ ∈ L)
    (hw : w ∈ Convex.greatCircle3D ξ₀)
    (hL_uniq : ∀ η, L.IsDiameterDir η → η ∈ (ℝ ∙ w)ᗮ → η = ξ₀ ∨ η = -ξ₀)
    (hφ : PaperLib.LinearIsometryEquiv.IsSubspaceRotation w φ)
    (hsub : b +ᵥ (φ '' (PaperLib.ConvexBody.hyperplaneProj w K : Set (EuclideanSpace ℝ (Fin 3)))) ⊆
      (PaperLib.ConvexBody.hyperplaneProj w L : Set (EuclideanSpace ℝ (Fin 3)))) :
    b = 0 ∧ ((φ ξ₀ = ξ₀ ∧ φ = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) ∨
      (φ ξ₀ = -ξ₀ ∧ ∀ x ∈ (ℝ ∙ w)ᗮ, φ x = -x)) := by
  let p : EuclideanSpace ℝ (Fin 3) := (L.maxWidth / 2) • ξ₀
  have hneg : -(L.maxWidth / 2) • ξ₀ = -p := neg_smul _ _
  have hdiff : p - (-p) = L.maxWidth • ξ₀ := by
    dsimp [p]; rw [sub_neg_eq_add, ← add_smul]; ring_nf
  have hdiamK : K.IsDiameterInDir ξ₀ p (-p) := ⟨hξ₀, hK_pos, hneg ▸ hK_neg, by rw [hdiff, hmax]⟩
  have hdiamL : L.IsDiameterInDir ξ₀ p (-p) := ⟨hξ₀, hL_pos, hneg ▸ hL_neg, hdiff⟩
  have hξ_orth : ξ₀ ∈ (ℝ ∙ w)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (Convex.mem_greatCircle3D_iff.mp hw).2
  have hp_fix : (ℝ ∙ w)ᗮ.starProjection p = p :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.smul_mem _ _ hξ_orth)
  have hdiamPL : (PaperLib.ConvexBody.hyperplaneProj w L).IsDiameterInDir ξ₀ p (-p) := by
    have h := isDiameterInDir_hyperplaneProj hdiamL hξ_orth; rwa [map_neg, hp_fix] at h
  have halign := side_projection_diameter_alignment_vadd hmax hdiamK.isDiameterDir hw hL_uniq hφ
    hsub
  have hp_PK : p ∈ PaperLib.ConvexBody.hyperplaneProj w K :=
    PaperLib.ConvexBody.mem_hyperplaneProj_iff.mpr ⟨_, hK_pos, hp_fix⟩
  have hn_PK : -p ∈ PaperLib.ConvexBody.hyperplaneProj w K :=
    PaperLib.ConvexBody.mem_hyperplaneProj_iff.mpr ⟨_, hneg ▸ hK_neg, by rw [map_neg, hp_fix]⟩
  have hb_of (hz : b + p ∈ PaperLib.ConvexBody.hyperplaneProj w L)
      (hy : b + (-p) ∈ PaperLib.ConvexBody.hyperplaneProj w L) : b = 0 :=
    add_eq_right.mp (eq_of_isDiameterInDir ⟨hξ₀, hz, hy, by
      rw [add_sub_add_left_eq_sub, hdiff,
        maxWidth_hyperplaneProj_eq_of_isDiameterDir hdiamL.isDiameterDir hξ_orth]⟩ hdiamPL).1
  refine ⟨?_, halign⟩
  rcases halign with ⟨hφξ, _⟩ | ⟨hφξ, _⟩
  · have hφp : φ p = p := by rw [show φ p = (L.maxWidth / 2) • φ ξ₀ from map_smul _ _ _, hφξ]
    exact hb_of (hφp ▸ hsub ⟨_, ⟨_, hp_PK, rfl⟩, rfl⟩)
      (by have hm := hsub ⟨φ (-p), ⟨_, hn_PK, rfl⟩, rfl⟩; rwa [map_neg, hφp] at hm)
  · have hφp : φ p = -p := by
      rw [show φ p = (L.maxWidth / 2) • φ ξ₀ from map_smul _ _ _, hφξ, smul_neg]
    exact hb_of
      (by have hm := hsub ⟨φ (-p), ⟨_, hn_PK, rfl⟩, rfl⟩; rwa [map_neg, hφp, neg_neg] at hm)
      (hφp ▸ hsub ⟨_, ⟨_, hp_PK, rfl⟩, rfl⟩)

/-- **Parallel diameter direction transfer**: if `K, L` in $\mathbb{R}^3$ have equal maximum width,
`L` has countably many diameters (`K` need NOT have countably many diameters), `ξ₀` is a diameter
direction of `K`, and for every `w ∈ greatCircle3D ξ₀` some subspace rotation and translation maps
`K | wᗮ` into `L | wᗮ`, then `ξ₀` is also a diameter direction of `L`. -/
theorem isDiameterDir_of_forall_greatCircle3D_subset (hmax : K.maxWidth = L.maxWidth)
    (hL_count : L.HasCountablyManyDiameters) (hξ₀K : K.IsDiameterDir ξ₀)
    (hproj : ∀ u ∈ Convex.greatCircle3D ξ₀, ∃ (ψ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3)),
        PaperLib.LinearIsometryEquiv.IsSubspaceRotation u ψ ∧
          c +ᵥ (ψ '' (PaperLib.ConvexBody.hyperplaneProj u K : Set (EuclideanSpace ℝ (Fin 3)))) ⊆
            (PaperLib.ConvexBody.hyperplaneProj u L : Set (EuclideanSpace ℝ (Fin 3)))) :
    L.IsDiameterDir ξ₀ := by
  let D : Set (EuclideanSpace ℝ (Fin 3)) := {η | L.IsDiameterDir η ∧ η ≠ ξ₀ ∧ η ≠ -ξ₀}
  have hD_sub : D ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {ξ₀, -ξ₀} := fun η hη ↦
    ⟨hη.1.1, by rintro (rfl | rfl) <;> [exact hη.2.1 rfl; exact hη.2.2 rfl]⟩
  have hξ₀_ne : ξ₀ ≠ 0 := fun h ↦ by
    have := mem_sphere_zero_iff_norm.mp hξ₀K.1; rw [h, norm_zero] at this; norm_num at this
  obtain ⟨w₀, hw₀⟩ := (Convex.isConnected_greatCircle3D hξ₀_ne).nonempty
  obtain ⟨u, ⟨hu_gc, hu_avoid⟩, _⟩ := Metric.mem_closure_iff.mp
    (Convex.dense_greatCircle3D_avoiding_countable hξ₀K.1 hD_sub
      (hL_count.mono fun _ h ↦ h.1) hw₀) 1 zero_lt_one
  obtain ⟨ψ, c, hψ, hsub⟩ := hproj u hu_gc
  obtain ⟨hdir, horth⟩ := isDiameterDir_map_of_vadd_hyperplaneProj_subset hmax hξ₀K hu_gc hψ hsub
  by_cases hpos : ψ ξ₀ = ξ₀
  · exact hpos ▸ hdir
  · by_cases hneg : ψ ξ₀ = -ξ₀
    · exact isDiameterDir_neg_iff.mp (hneg ▸ hdir)
    · exfalso; exact hu_avoid (ψ ξ₀) ⟨hdir, hpos, hneg⟩
        (Submodule.mem_orthogonal_singleton_iff_inner_left.mp horth)
end GreatCircle3DProjectionAndAlignment
end ConvexBody
