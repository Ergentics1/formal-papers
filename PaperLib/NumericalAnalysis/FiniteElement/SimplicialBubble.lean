module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
public import PaperLib.NumericalAnalysis.FiniteElement.BrokenPolynomial
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.BoundaryTrace
public import PaperLib.NumericalAnalysis.FiniteElement.CrouzeixRaviart
public import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexQuadrature

import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Simplicial Element Bubbles and Polynomial Algebra Helpers

This module develops reusable polynomial algebra helpers, Sobolev zero-trace criteria, and
conforming simplicial element bubble functions on conforming simplices in
`EuclideanSpace ℝ (Fin d)` (`[NeZero d]`):

1. **Polynomial algebra and Sobolev zero-trace helpers**: closure of `Module.polyFunSubmodule`
   under multiplication, finite products, and arbitrary affine precomposition, affine pullback of
   barycentric coordinates along `simplexChart T`, compact weighted Rayleigh coercivity, and
   `TauCeti.w1p0Submodule` membership on a simplex via vanishing facet traces.
2. **Simplicial element bubble (`simplexElementBubble`)**: the degree-`(d + 1)` interior bubble
   $b_T = \prod_{i=0}^d \lambda_i$, its nonnegativity, interior positivity, boundary vanishing,
   $W^{1,p}_0(T)$ multiplier property, uniform affine-invariant $L^2(T)$ coercivity
   $c \|q\|_{L^2(T)}^2 \le \int_T b_T q^2$, and shape-regular $L^2(T)$ / $H^1(T)$ stability bounds,
   together with concrete witnesses on `refTriangle2D`, under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Polynomial Product Closure, Affine Pullback, and Zero-Trace Helpers -/

section PolyAndTraceHelpers

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Any real affine functional `f : E →ᵃ[ℝ] ℝ` belongs to `Module.polyFunSubmodule E 1`. -/
theorem affineMap_mem_polyFunSubmodule (f : E →ᵃ[ℝ] ℝ) :
    (f : E → ℝ) ∈ Module.polyFunSubmodule E 1 := by
  let b := Module.finBasis ℝ E
  let e : E ≃ᵃ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := b.equivFun.toAffineEquiv
  let p : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ :=
    MvPolynomial.C (f 0) + ∑ i, MvPolynomial.C (f.linear (b i)) * MvPolynomial.X i
  refine (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mpr ⟨p, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans <| by
      rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X i).le
  · have hx : x = ∑ i, e x i • b i := by simp [e]
    have hfx : f x = f 0 + f.linear x := by
      simpa [vadd_eq_add, add_comm] using f.map_vadd (0 : E) x
    rw [hfx]
    conv_lhs => rhs; rw [hx, map_sum]
    simp only [p, map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X,
      map_smul, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Pointwise products of polynomial functions add degree bounds. -/
theorem mul_mem_polyFunSubmodule {k₁ k₂ : ℕ} {p q : E → ℝ}
    (hp : p ∈ Module.polyFunSubmodule E k₁) (hq : q ∈ Module.polyFunSubmodule E k₂) :
    (fun x ↦ p x * q x) ∈ Module.polyFunSubmodule E (k₁ + k₂) := by
  let e := (Module.finBasis ℝ E).equivFun.toAffineEquiv
  obtain ⟨rp, hrp, hpe⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hp
  obtain ⟨rq, hrq, hqe⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hq
  rw [MvPolynomial.mem_restrictTotalDegree] at hrp hrq
  refine (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mpr ⟨rp * rq, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.totalDegree_mul rp rq).trans (add_le_add hrp hrq)
  · simp [hpe x, hqe x]

/-- Finite pointwise products of polynomial functions sum their degree bounds. -/
theorem finsetProd_mem_polyFunSubmodule {ι : Type*} (s : Finset ι) {k : ι → ℕ}
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, f i ∈ Module.polyFunSubmodule E (k i)) :
    (fun x ↦ ∏ i ∈ s, f i x) ∈ Module.polyFunSubmodule E (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const_mem_polyFunSubmodule (E := E) 0 1)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_polyFunSubmodule (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Precomposition with any affine map `A : F →ᵃ[ℝ] E` (not necessarily invertible) preserves
`Module.polyFunSubmodule` degree bounds. -/
theorem comp_affineMap_mem_polyFunSubmodule {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] {k : ℕ} (A : F →ᵃ[ℝ] E) {p : E → ℝ}
    (hp : p ∈ Module.polyFunSubmodule E k) :
    (p ∘ A) ∈ Module.polyFunSubmodule F k := by
  let eE := (Module.finBasis ℝ E).equivFun.toAffineEquiv
  let bF := Module.finBasis ℝ F
  let eF := bF.equivFun.toAffineEquiv
  obtain ⟨rp, hrp, hpe⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv eE).mp hp
  let coordPoly : Fin (Module.finrank ℝ E) → MvPolynomial (Fin (Module.finrank ℝ F)) ℝ :=
    fun j ↦ MvPolynomial.C (eE (A 0) j) +
      ∑ i, MvPolynomial.C (eE.linear (A.linear (bF i)) j) * MvPolynomial.X i
  have hdeg : ∀ j, (coordPoly j).totalDegree ≤ 1 := fun j ↦ by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans <| by
      rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X i).le
  refine (Module.mem_polyFunSubmodule_iff_of_affineEquiv eF).mpr
    ⟨MvPolynomial.aeval coordPoly rp, MvPolynomial.aeval_mem_restrictTotalDegree hdeg hrp,
      fun y ↦ ?_⟩
  have hcoord : (fun j ↦ MvPolynomial.eval (eF y) (coordPoly j)) = eE (A y) := by
    ext j
    have hy : y = ∑ i, eF y i • bF i := by simp [eF]
    have hAy : A y = A 0 + A.linear y := by
      simpa [vadd_eq_add, add_comm] using A.map_vadd (0 : F) y
    have heA : eE (A y) = eE (A 0) + eE.linear (A.linear y) := by
      rw [hAy]; simpa [vadd_eq_add, add_comm] using eE.map_vadd (A 0) (A.linear y)
    rw [heA, Pi.add_apply]
    conv_rhs => rhs; rw [hy, map_sum, map_sum]
    simp only [coordPoly, map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X,
      map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [comp_apply, hpe (A y), ← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval,
    MvPolynomial.comp_aeval_apply]
  simp_rw [MvPolynomial.aeval_eq_eval]; rw [hcoord]

end PolyAndTraceHelpers

section CompactRayleighHelper

private lemma setIntegral_finset_sum_compact {E α : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (g : α → E → ℝ) (s : Finset α)
    (hg : ∀ a ∈ s, IntegrableOn (g a) K volume) :
    ∫ x in K, (∑ a ∈ s, g a x) = ∑ a ∈ s, ∫ x in K, g a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs_int : IntegrableOn (fun x ↦ ∑ b ∈ s, g b x) K volume := by
      have : ∀ t : Finset α, (∀ b ∈ t, IntegrableOn (g b) K volume) →
          IntegrableOn (fun x ↦ ∑ b ∈ t, g b x) K volume := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | insert c t' hc iht =>
          intro ht
          simp only [Finset.sum_insert hc]
          exact (ht c (Finset.mem_insert_self c t')).add
            (iht fun b hb ↦ ht b (Finset.mem_insert_of_mem hb))
      exact this s fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    rw [integral_add (hg a (Finset.mem_insert_self a s)) hs_int,
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]

/-- Weighted quadratic Rayleigh coercivity on a compact set `K` for
`Module.polyFunSubmodule E k`. -/
theorem exists_weighted_sq_coercive_compact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_comp : IsCompact K) {w : E → ℝ} (hw_cont : ContinuousOn w K) (k : ℕ)
    (hpos : ∀ p ∈ Module.polyFunSubmodule E k, p ≠ 0 → 0 < ∫ x in K, w x * (p x) ^ 2) :
    ∃ c > 0, ∀ p ∈ Module.polyFunSubmodule E k,
      c * ∫ x in K, (p x) ^ 2 ≤ ∫ x in K, w x * (p x) ^ 2 := by
  classical
  let P := Module.polyFunSubmodule E k
  let b := Module.finBasis ℝ P
  let n := Module.finrank ℝ P
  let e : (Fin n → ℝ) ≃ₗ[ℝ] P := b.equivFun.symm
  have hn_pos : 0 < n := by
    rw [show n = Module.finrank ℝ (Module.polyFunSubmodule E k) from rfl,
      Module.finrank_polyFunSubmodule]
    exact Nat.choose_pos (Nat.le_add_left k (Module.finrank ℝ E))
  let Φw : (Fin n → ℝ) → ℝ := fun v ↦ ∫ x in K, w x * ((e v).1 x) ^ 2
  let Φ1 : (Fin n → ℝ) → ℝ := fun v ↦ ∫ x in K, ((e v).1 x) ^ 2
  let ιVal : (Fin n → ℝ) →ₗ[ℝ] C(K, ℝ) := (polyFunRestrictLM k K).comp e.toLinearMap
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  obtain ⟨M, _, hM_bound⟩ := ιVal.toContinuousLinearMap.bound
  have hΦw_eq_sum : ∀ v : Fin n → ℝ, Φw v = ∑ i : Fin n, ∑ j : Fin n,
      (v i * v j) * ∫ x in K, w x * (b i).1 x * (b j).1 x := fun v ↦ by
    have hv_sum : (e v).1 = fun x ↦ ∑ i : Fin n, v i * (b i).1 x := by
      ext x; rw [Module.Basis.equivFun_symm_apply b v, Submodule.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]
    have hint_ij : ∀ i j : Fin n,
        IntegrableOn (fun x ↦ (v i * v j) * (w x * (b i).1 x * (b j).1 x)) K volume := fun i j ↦
      ((hw_cont.mul ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (b i).2).1.continuous.continuousOn)).mul
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (b j).2).1.continuous.continuousOn).const_mul (v i * v j) |>.integrableOn_compact
        hK_comp
    have hfun : (fun x ↦ w x * ((e v).1 x) ^ 2) =
        fun x ↦ ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (w x * (b i).1 x * (b j).1 x) := by
      ext x; rw [hv_sum, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [Φw]; rw [hfun]
    have hint_outer : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        IntegrableOn (fun x ↦ ∑ j : Fin n, (v i * v j) * (w x * (b i).1 x * (b j).1 x))
          K volume := fun i _ ↦ by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert c s' hc ih' => simp only [Finset.sum_insert hc]; exact (hint_ij i c).add ih'
    rw [setIntegral_finset_sum_compact _ Finset.univ hint_outer]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [setIntegral_finset_sum_compact _ Finset.univ fun j _ ↦ hint_ij i j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]
  have hΦw_cont : Continuous Φw := by
    rw [show Φw = fun v ↦ ∑ i : Fin n, ∑ j : Fin n,
        (v i * v j) * ∫ x in K, w x * (b i).1 x * (b j).1 x from funext hΦw_eq_sum]
    fun_prop
  let v₀ : Fin n → ℝ := Pi.single ⟨0, hn_pos⟩ 1
  obtain ⟨v_min, hv_sphere, hv_min⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn
    ⟨v₀, by simp [v₀, Pi.norm_single]⟩ hΦw_cont.continuousOn
  have hv_norm : ‖v_min‖ = 1 := by simpa [Metric.mem_sphere] using hv_sphere
  have hp_ne : (e v_min).1 ≠ 0 := fun h0 ↦ by
    have : v_min = 0 := e.injective (Subtype.ext (by simpa using h0))
    simp [this] at hv_norm
  have hm_pos : 0 < Φw v_min := hpos (e v_min).1 (e v_min).2 hp_ne
  let M1 : ℝ := M ^ 2 * volume.real K + 1
  have hM1_pos : 0 < M1 := by positivity
  have hΦ1_le : ∀ v : Fin n → ℝ, Φ1 v ≤ M1 * ‖v‖ ^ 2 := fun v ↦ by
    have hpt : ∀ x ∈ K, ((e v).1 x) ^ 2 ≤ M ^ 2 * ‖v‖ ^ 2 := fun x hx ↦ by
      have h1 : |(e v).1 x| ≤ M * ‖v‖ :=
        (by simp [ιVal, Real.norm_eq_abs] : |(e v).1 x| = ‖ιVal v ⟨x, hx⟩‖) ▸
          (ContinuousMap.norm_coe_le_norm _ _).trans (hM_bound v)
      calc ((e v).1 x) ^ 2 = |(e v).1 x| ^ 2 := (sq_abs _).symm
        _ ≤ (M * ‖v‖) ^ 2 := sq_le_sq' (by linarith [abs_nonneg ((e v).1 x)]) h1
        _ = M ^ 2 * ‖v‖ ^ 2 := by ring
    have hint_sq : IntegrableOn (fun x ↦ ((e v).1 x) ^ 2) K volume :=
      ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (e v).2).1.continuous.pow 2).continuousOn.integrableOn_compact hK_comp
    calc Φ1 v ≤ ∫ _ in K, M ^ 2 * ‖v‖ ^ 2 :=
          setIntegral_mono_on hint_sq (integrableOn_const hK_comp.measure_lt_top.ne)
            hK_comp.measurableSet hpt
      _ = M ^ 2 * volume.real K * ‖v‖ ^ 2 := by rw [setIntegral_const, smul_eq_mul]; ring
      _ ≤ M1 * ‖v‖ ^ 2 := by dsimp only [M1]; nlinarith [sq_nonneg ‖v‖]
  let c : ℝ := Φw v_min / M1
  refine ⟨c, div_pos hm_pos hM1_pos, fun p hp ↦ ?_⟩
  let v := e.symm ⟨p, hp⟩
  have hev : (e v).1 = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)
  by_cases hv0 : v = 0
  · have hp0 : p = 0 := by rw [← hev, hv0, map_zero]; rfl
    subst hp0; simp
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let wv : Fin n → ℝ := ‖v‖⁻¹ • v
    have hwv_ge : Φw v_min ≤ Φw wv :=
      hv_min (by simp [wv, norm_smul, inv_mul_cancel₀ hvn.ne'])
    have hscale : Φw wv = (‖v‖ ^ 2)⁻¹ * Φw v := by
      have hlin : (e wv).1 = ‖v‖⁻¹ • p := by rw [← hev, map_smul]; rfl
      dsimp only [Φw]; rw [hlin, hev]
      have hfun : (fun x ↦ w x * ((‖v‖⁻¹ • p) x) ^ 2) =
          fun x ↦ (‖v‖ ^ 2)⁻¹ * (w x * (p x) ^ 2) := by
        ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hfun, integral_const_mul]
    have hΦ1_eq : Φ1 v = ∫ x in K, (p x) ^ 2 := by dsimp only [Φ1]; rw [hev]
    have hΦw_eq : Φw v = ∫ x in K, w x * (p x) ^ 2 := by dsimp only [Φw]; rw [hev]
    rw [← hΦ1_eq, ← hΦw_eq]
    have hw_mul : Φw v_min * ‖v‖ ^ 2 ≤ Φw v := by
      rw [hscale] at hwv_ge
      calc Φw v_min * ‖v‖ ^ 2 ≤ ((‖v‖ ^ 2)⁻¹ * Φw v) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hwv_ge (sq_nonneg _)
        _ = Φw v := by field_simp [hvn.ne']
    calc c * Φ1 v = (Φw v_min / M1) * Φ1 v := rfl
      _ ≤ (Φw v_min / M1) * (M1 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hΦ1_le v) (div_pos hm_pos hM1_pos).le
      _ = Φw v_min * ‖v‖ ^ 2 := by field_simp [hM1_pos.ne']
      _ ≤ Φw v := hw_mul

end CompactRayleighHelper

section SimplicialW1pHelpers

variable {d : ℕ}

/-- Every barycentric coordinate `barycentricCoord T i` belongs to
`Module.polyFunSubmodule Euc[d] 1`. -/
theorem barycentricCoord_mem_polyFunSubmodule (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    (barycentricCoord T i : Euc[d] → ℝ) ∈ Module.polyFunSubmodule Euc[d] 1 :=
  affineMap_mem_polyFunSubmodule (barycentricCoord T i)

/-- Pulling `barycentricCoord T i` back along `simplexChart T` yields
`barycentricCoord (refSimplex d) i`. -/
@[simp, grind =]
theorem barycentricCoord_simplexChart (T : MeshSimplex[d]) (i : Fin (d + 1)) (u : Euc[d]) :
    barycentricCoord T i (simplexChart T u) = barycentricCoord (refSimplex d) i u := by
  have hu := (simplexAffineBasis (refSimplex d)).affineCombination_coord_eq_self u
  have hw := (simplexAffineBasis (refSimplex d)).sum_coord_apply_eq_one u
  have hf := Finset.univ.map_affineCombination (simplexAffineBasis (refSimplex d))
    (fun j ↦ (simplexAffineBasis (refSimplex d)).coord j u) hw
    ((barycentricCoord T i).comp (simplexChart T).toAffineMap)
  have hg := Finset.univ.map_affineCombination (simplexAffineBasis (refSimplex d))
    (fun j ↦ (simplexAffineBasis (refSimplex d)).coord j u) hw
    (barycentricCoord (refSimplex d) i)
  rw [hu] at hf hg
  change ((barycentricCoord T i).comp (simplexChart T).toAffineMap) u =
    barycentricCoord (refSimplex d) i u
  rw [hf, hg, Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hv : ((barycentricCoord T i).comp (simplexChart T).toAffineMap) ((refSimplex d).points j) =
      barycentricCoord (refSimplex d) i ((refSimplex d).points j) := by
    change barycentricCoord T i (simplexChart T ((refSimplex d).points j)) =
      barycentricCoord (refSimplex d) i ((refSimplex d).points j)
    rw [simplexChart_apply_vertex, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex]
  simp only [comp_apply, simplexAffineBasis_apply, hv]

/-- Every `x : Euc[d]` equals the barycentric combination
`∑ i, barycentricCoord T i x • T.points i`. -/
theorem barycentricCoord_repr (T : MeshSimplex[d]) (x : Euc[d]) :
    ∑ i : Fin (d + 1), barycentricCoord T i x • T.points i = x :=
  (Finset.univ.affineCombination_eq_linear_combination _ _ (sum_barycentricCoord T x)).symm.trans
    (by simpa [barycentricCoord_def, simplexAffineBasis_def] using
      (simplexAffineBasis T).affineCombination_coord_eq_self x)

/-- Every vertex `T.points j` with `j ≠ i` lies on the opposite facet `simplexFace T i`. -/
theorem mem_simplexFace_vertex_of_ne (T : MeshSimplex[d]) {i j : Fin (d + 1)} (h : j ≠ i) :
    T.points j ∈ simplexFace T i := ⟨T.point_mem_closedInterior j, by
  change barycentricCoord T i (T.points j) = 0
  rw [barycentricCoord_apply_vertex, ite_eq_right_iff.mpr fun heq ↦ (h heq.symm).elim]⟩

/-- Vanishing of `barycentricCoord T i x` characterizes the facet hyperplane
`⟪x, simplexOutwardNormal T i⟫ = simplexFacetThreshold T i`. -/
theorem barycentricCoord_eq_zero_iff_inner_eq [NeZero d] (T : MeshSimplex[d])
    (i : Fin (d + 1)) (x : Euc[d]) :
    barycentricCoord T i x = 0 ↔
      ⟪x, simplexOutwardNormal T i⟫ = simplexFacetThreshold T i := by
  rw [barycentricCoord_apply_eq_norm_mul_sub, mul_eq_zero,
    or_iff_right (norm_ne_zero_iff.mpr (affineGrad_barycentricCoord_ne_zero T i)),
    sub_eq_zero, eq_comm]

/-- A finite product of barycentric coordinates on `T.closedInterior` lies in `[0, 1]`. -/
theorem prod_barycentricCoord_le_one {T : MeshSimplex[d]} {x : Euc[d]}
    (hx : x ∈ T.closedInterior) (s : Finset (Fin (d + 1))) :
    0 ≤ (∏ i ∈ s, barycentricCoord T i x) ∧ (∏ i ∈ s, barycentricCoord T i x) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx a
    have ha1 := barycentricCoord_le_one_of_mem_closedInterior hx a
    exact ⟨mul_nonneg ha0 ih.1, by nlinarith [ih.1, ih.2]⟩

private lemma refSimplex_ofLp_eq (x : Euc[d]) (j : Fin d) :
    x.ofLp j = barycentricCoord (refSimplex d) j.succ x := by
  have hx_pt : x = ∑ i : Fin (d + 1), barycentricCoord (refSimplex d) i x •
      (refSimplex d).points i := by
    simpa [barycentricCoord_def, simplexAffineBasis_def] using
      ((simplexAffineBasis (refSimplex d)).affineCombination_coord_eq_self x).symm.trans
        (Finset.univ.affineCombination_eq_linear_combination _ _
          (sum_barycentricCoord (refSimplex d) x))
  conv_lhs => rw [hx_pt]
  rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_succ]
  simp only [refSimplex_points_zero, smul_zero, WithLp.ofLp_zero, Pi.zero_apply, zero_add,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, refSimplex_points_succ]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hlj; simp [hlj]
  · intro h; exact (h (Finset.mem_univ j)).elim

/-- Every point of the closed reference simplex `(refSimplex d).closedInterior` has norm `≤ 1`. -/
theorem refSimplex_norm_le_one {u : Euc[d]} (hu : u ∈ (refSimplex d).closedInterior) :
    ‖u‖ ≤ 1 := by
  have hbu := (mem_closedInterior_iff_barycentricCoord_nonneg (refSimplex d) u).mp hu
  have hu_coord : ∀ j : Fin d, 0 ≤ u.ofLp j := fun j ↦ by
    rw [refSimplex_ofLp_eq]; exact hbu j.succ
  have hsum_u : ∑ j : Fin d, u.ofLp j ≤ 1 := by
    have hsum_b := sum_barycentricCoord (refSimplex d) u
    rw [Fin.sum_univ_succ] at hsum_b
    simp_rw [refSimplex_ofLp_eq]; linarith [hbu 0]
  have hsum_nn : 0 ≤ ∑ j : Fin d, u.ofLp j := Finset.sum_nonneg fun j _ ↦ hu_coord j
  have hsq : ∑ j : Fin d, (u.ofLp j) ^ 2 ≤ 1 := by
    calc ∑ j : Fin d, (u.ofLp j) ^ 2
        = ∑ j : Fin d, u.ofLp j * u.ofLp j := Finset.sum_congr rfl fun _ _ ↦ sq _
      _ ≤ ∑ j : Fin d, u.ofLp j * ∑ m : Fin d, u.ofLp m :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun m _ ↦ hu_coord m) (Finset.mem_univ j)) (hu_coord j)
      _ = (∑ j : Fin d, u.ofLp j) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ 1 ^ 2 := sq_le_sq' (by linarith) hsum_u
      _ = 1 := one_pow 2
  rw [EuclideanSpace.norm_eq]
  exact Real.sqrt_le_one.mpr (by simpa [Real.norm_eq_abs, sq_abs] using hsq)

/-- On any compact set `K` with nonempty interior, the squared sup-norm of a degree-`k` polynomial
is bounded by a constant multiple of its `L^2(K)` squared norm. -/
theorem polyFun_supNormOn_sq_le_l2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_meas : MeasurableSet K) (hK_comp : IsCompact K)
    (hK_int : (interior K).Nonempty) (k : ℕ) :
    ∃ C_L1 ≥ (0 : ℝ), ∀ p ∈ Module.polyFunSubmodule E k,
      supNormOn K p ^ 2 ≤ C_L1 * ∫ x in K, (p x) ^ 2 := by
  obtain ⟨C_L1, hCL1_nn, hCL1⟩ := exists_supNormOn_le_integral_abs_polyFunSubmodule
    (E := E) volume (2 * k) hK_meas hK_comp hK_int
  refine ⟨C_L1, hCL1_nn, fun p hp ↦ ?_⟩
  have hp2 : (fun x ↦ (p x) ^ 2) ∈ Module.polyFunSubmodule E (2 * k) := by
    simpa [two_mul, sq] using mul_mem_polyFunSubmodule hp hp
  have hL1 := hCL1 (fun x ↦ (p x) ^ 2) hp2
  have heq_abs : (fun x ↦ |(p x) ^ 2|) = fun x ↦ (p x) ^ 2 :=
    funext fun _ ↦ abs_of_nonneg (sq_nonneg _)
  rw [heq_abs] at hL1
  have hp_cont : Continuous p :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous
  have hbdd : BddAbove ((fun x ↦ |(p x) ^ 2|) '' K) :=
    (hK_comp.image (continuous_abs.comp (hp_cont.pow 2))).bddAbove
  have hsup_le : supNormOn K p ≤ Real.sqrt (C_L1 * ∫ x in K, (p x) ^ 2) :=
    supNormOn_le_of_forall (hK_int.mono interior_subset) fun x hx ↦ by
      have hpt : |p x| ^ 2 ≤ C_L1 * ∫ x in K, (p x) ^ 2 := by
        simpa [sq_abs] using (abs_apply_le_supNormOn hbdd hx).trans hL1
      exact Real.le_sqrt_of_sq_le hpt
  exact (sq_le_sq' (by linarith [supNormOn_nonneg (K := K) p]) hsup_le).trans_eq
    (Real.sq_sqrt (mul_nonneg hCL1_nn (integral_nonneg fun _ ↦ sq_nonneg _)))

/-- Every `f ∈ Module.polyFunSubmodule Euc[d] m` induces an element of `TauCeti.W1p` on the
open simplex `interior T.closedInterior`, lying in `TauCeti.w1p0Submodule` when it vanishes on all
facets. -/
theorem mem_w1p0Submodule_simplex_of_eq_zero_on_faces [NeZero d] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ (∞ : ℝ≥0∞)) (T : MeshSimplex[d]) {m : ℕ} {f : Euc[d] → ℝ}
    (hf : f ∈ Module.polyFunSubmodule Euc[d] m)
    (hf0 : ∀ i : Fin (d + 1), ∀ x ∈ simplexFace T i, f x = 0) :
    let Ω : Opens Euc[d] :=
      TauCeti.openPolyhedronOpens (simplexOutwardNormal T) (simplexFacetThreshold T)
    have hΩ : (Ω : Set Euc[d]) = interior T.closedInterior :=
      (interior_closedInterior_eq_openPolyhedron T).symm
    have hbdd : IsBounded (Ω : Set Euc[d]) := hΩ ▸ isBounded_interior_closedInterior T
    have _ : IsFiniteMeasure (volume.restrict (Ω : Set Euc[d])) :=
      ⟨by simp [hbdd.measure_lt_top]⟩
    have hf_diff := differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hf
    have hf_memLp : MemLp f p (volume.restrict (Ω : Set Euc[d])) :=
      (TauCeti.memLp_top_of_continuousOn_closure (Ω := Ω) volume hbdd
        hf_diff.1.continuous.continuousOn).mono_exponent le_top
    have hgrad_cont : Continuous (gradient f) :=
      (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp hf_diff.2
    have hdf_memLp : MemLp (gradient f) p (volume.restrict (Ω : Set Euc[d])) := by
      obtain ⟨C, hC⟩ := (isCompact_closedInterior T).exists_bound_of_continuousOn
        hgrad_cont.continuousOn
      refine (memLp_top_of_bound hgrad_cont.aestronglyMeasurable (max C 0) ?_).mono_exponent le_top
      rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      exact .of_forall fun x hx ↦ (hC x (interior_subset (hΩ ▸ hx))).trans (le_max_left C 0)
    have hweak : TauCeti.HasWeakFDerivOn volume Ω f (fun x ↦ innerSL ℝ (gradient f x)) := by
      have hfd_eq : (fun x ↦ innerSL ℝ (gradient f x)) = fderiv ℝ f := by
        ext x v; rw [innerSL_apply_apply, inner_gradient_left]
      rw [hfd_eq]
      exact TauCeti.hasWeakFDerivOn_of_differentiableOn
        (hf_diff.2.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet) fun x _ ↦ hf_diff.1 x
    TauCeti.W1p.mk (hf_memLp.toLp f) (hdf_memLp.toLp (gradient f))
        ((hweak.congr_ae hf_memLp.coeFn_toLp.symm).congr_ae_deriv
          (by filter_upwards [hdf_memLp.coeFn_toLp] with x hx; rw [hx])) ∈
      TauCeti.w1p0Submodule volume Ω p := by
  intro Ω hΩ hbdd _ hf_diff hf_memLp hgrad_cont hdf_memLp hweak
  set u := TauCeti.W1p.mk (hf_memLp.toLp f) (hdf_memLp.toLp (gradient f))
    ((hweak.congr_ae hf_memLp.coeFn_toLp.symm).congr_ae_deriv
      (by filter_upwards [hdf_memLp.coeFn_toLp] with x hx; rw [hx]))
  have hbdd' : IsBounded (TauCeti.openPolyhedron (simplexOutwardNormal T)
      (simplexFacetThreshold T)) := hbdd
  rw [TauCeti.W1p.mem_w1p0Submodule_openPolyhedron_iff_forall_polyhedronFacetTrace_eq_zero
    hp hbdd' u]
  intro i
  have hae_val : (TauCeti.W1p.value u : Euc[d] → ℝ) =ᵐ[volume.restrict (Ω : Set Euc[d])] f := by
    rw [TauCeti.W1p.value_mk]; exact hf_memLp.coeFn_toLp
  have htr := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn hp hbdd' i
    hf_diff.1.continuous.continuousOn hae_val
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine htr.trans ?_
  rw [EventuallyEq, ae_restrict_iff'
    (TauCeti.measurableSet_polyhedronFacet (simplexOutwardNormal T) (simplexFacetThreshold T) i)]
  refine .of_forall fun x hx ↦ ?_
  rw [← simplexFace_eq_polyhedronFacet] at hx
  exact hf0 i x hx

end SimplicialW1pHelpers

/-! ### 2. Simplicial Element Bubble `simplexElementBubble` -/

section ElementBubble

variable {d : ℕ}

/-- Simplicial element interior bubble `b_T(x) = ∏ i, λ_i(x)` of degree `d + 1`. -/
def simplexElementBubble (T : MeshSimplex[d]) (x : Euc[d]) : ℝ :=
  ∏ i : Fin (d + 1), barycentricCoord T i x

theorem simplexElementBubble_def (T : MeshSimplex[d]) :
    simplexElementBubble T = fun x ↦ ∏ i : Fin (d + 1), barycentricCoord T i x := rfl

@[simp, grind =]
theorem simplexElementBubble_apply (T : MeshSimplex[d]) (x : Euc[d]) :
    simplexElementBubble T x = ∏ i : Fin (d + 1), barycentricCoord T i x := rfl

/-- `simplexElementBubble T` belongs to `Module.polyFunSubmodule Euc[d] (d + 1)`. -/
theorem simplexElementBubble_mem_polyFunSubmodule (T : MeshSimplex[d]) :
    simplexElementBubble T ∈ Module.polyFunSubmodule Euc[d] (d + 1) := by
  have h := finsetProd_mem_polyFunSubmodule (E := Euc[d]) (Finset.univ : Finset (Fin (d + 1)))
    (k := fun _ ↦ 1) (f := fun i x ↦ barycentricCoord T i x)
    fun i _ ↦ barycentricCoord_mem_polyFunSubmodule T i
  simpa [simplexElementBubble_def] using h

/-- `simplexElementBubble T` is nonnegative on `T.closedInterior`. -/
theorem simplexElementBubble_nonneg_of_mem_closedInterior {T : MeshSimplex[d]} {x : Euc[d]}
    (hx : x ∈ T.closedInterior) : 0 ≤ simplexElementBubble T x :=
  Finset.prod_nonneg fun i _ ↦ (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx i

/-- `simplexElementBubble T` is bounded above by `1` on `T.closedInterior`. -/
theorem simplexElementBubble_le_one_of_mem_closedInterior {T : MeshSimplex[d]} {x : Euc[d]}
    (hx : x ∈ T.closedInterior) : simplexElementBubble T x ≤ 1 :=
  (prod_barycentricCoord_le_one hx Finset.univ).2

/-- `simplexElementBubble T` is strictly positive on `interior T.closedInterior`. -/
theorem simplexElementBubble_pos_of_mem_interior [NeZero d] {T : MeshSimplex[d]} {x : Euc[d]}
    (hx : x ∈ interior T.closedInterior) : 0 < simplexElementBubble T x := by
  rw [interior_closedInterior_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff] at hx
  refine Finset.prod_pos fun i _ ↦ ?_
  have hpos : 0 < ‖affineGrad (barycentricCoord T i)‖ :=
    norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T i)
  rw [barycentricCoord_apply_eq_norm_mul_sub]
  exact mul_pos hpos (sub_pos.mpr (hx i))

/-- `simplexElementBubble T` vanishes on every closed facet `simplexFace T i`. -/
theorem simplexElementBubble_eq_zero_of_mem_simplexFace {T : MeshSimplex[d]} {i : Fin (d + 1)}
    {x : Euc[d]} (hx : x ∈ simplexFace T i) : simplexElementBubble T x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) hx.2

/-- `simplexElementBubble T` vanishes on `frontier T.closedInterior`. -/
theorem simplexElementBubble_eq_zero_of_mem_frontier [NeZero d] {T : MeshSimplex[d]} {x : Euc[d]}
    (hx : x ∈ frontier T.closedInterior) : simplexElementBubble T x = 0 := by
  rw [frontier_closedInterior_eq_iUnion_simplexFace] at hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  exact simplexElementBubble_eq_zero_of_mem_simplexFace hxi

/-- Pulling `simplexElementBubble T` back along `simplexChart T` yields
`simplexElementBubble (refSimplex d)`. -/
@[grind =]
theorem simplexElementBubble_simplexChart (T : MeshSimplex[d]) (u : Euc[d]) :
    simplexElementBubble T (simplexChart T u) = simplexElementBubble (refSimplex d) u := by
  simp [simplexElementBubble_apply]

/-- For every `q ∈ Module.polyFunSubmodule Euc[d] k`, the product `b_T * q` vanishes on
`frontier T.closedInterior` and defines an element of `TauCeti.w1p0Submodule volume Ω p` for any
`1 ≤ p < ∞`. -/
theorem simplexElementBubble_mul_mem_w1p0Submodule [NeZero d] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ (∞ : ℝ≥0∞)) (T : MeshSimplex[d]) {k : ℕ} {q : Euc[d] → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Euc[d] k) :
    let Ω : Opens Euc[d] :=
      TauCeti.openPolyhedronOpens (simplexOutwardNormal T) (simplexFacetThreshold T)
    have hΩ : (Ω : Set Euc[d]) = interior T.closedInterior :=
      (interior_closedInterior_eq_openPolyhedron T).symm
    have hbdd : IsBounded (Ω : Set Euc[d]) := hΩ ▸ isBounded_interior_closedInterior T
    have _ : IsFiniteMeasure (volume.restrict (Ω : Set Euc[d])) :=
      ⟨by simp [hbdd.measure_lt_top]⟩
    let f : Euc[d] → ℝ := fun x ↦ simplexElementBubble T x * q x
    have hf : f ∈ Module.polyFunSubmodule Euc[d] (d + 1 + k) :=
      mul_mem_polyFunSubmodule (simplexElementBubble_mem_polyFunSubmodule T) hq
    have hf_diff := differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hf
    have hf_memLp : MemLp f p (volume.restrict (Ω : Set Euc[d])) :=
      (TauCeti.memLp_top_of_continuousOn_closure (Ω := Ω) volume hbdd
        hf_diff.1.continuous.continuousOn).mono_exponent le_top
    have hgrad_cont : Continuous (gradient f) :=
      (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp hf_diff.2
    have hdf_memLp : MemLp (gradient f) p (volume.restrict (Ω : Set Euc[d])) := by
      obtain ⟨C, hC⟩ := (isCompact_closedInterior T).exists_bound_of_continuousOn
        hgrad_cont.continuousOn
      refine (memLp_top_of_bound hgrad_cont.aestronglyMeasurable (max C 0) ?_).mono_exponent le_top
      rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      exact .of_forall fun x hx ↦ (hC x (interior_subset (hΩ ▸ hx))).trans (le_max_left C 0)
    have hweak : TauCeti.HasWeakFDerivOn volume Ω f (fun x ↦ innerSL ℝ (gradient f x)) := by
      have hfd_eq : (fun x ↦ innerSL ℝ (gradient f x)) = fderiv ℝ f := by
        ext x v; rw [innerSL_apply_apply, inner_gradient_left]
      rw [hfd_eq]
      exact TauCeti.hasWeakFDerivOn_of_differentiableOn
        (hf_diff.2.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet) fun x _ ↦ hf_diff.1 x
    TauCeti.W1p.mk (hf_memLp.toLp f) (hdf_memLp.toLp (gradient f))
        ((hweak.congr_ae hf_memLp.coeFn_toLp.symm).congr_ae_deriv
          (by filter_upwards [hdf_memLp.coeFn_toLp] with x hx; rw [hx])) ∈
      TauCeti.w1p0Submodule volume Ω p :=
  mem_w1p0Submodule_simplex_of_eq_zero_on_faces hp T
    (mul_mem_polyFunSubmodule (simplexElementBubble_mem_polyFunSubmodule T) hq)
    fun _ _ hx ↦ by rw [simplexElementBubble_eq_zero_of_mem_simplexFace hx, zero_mul]

/-- On any `d`-simplex (`d ≥ 1`), `∫ x in T.closedInterior, b_T(x) * q(x)^2 > 0` for every
nonzero polynomial `q ∈ Module.polyFunSubmodule Euc[d] k`. -/
theorem setIntegral_simplexElementBubble_mul_sq_pos [NeZero d] (T : MeshSimplex[d]) {k : ℕ}
    {q : Euc[d] → ℝ} (hq : q ∈ Module.polyFunSubmodule Euc[d] k) (hq_ne : q ≠ 0) :
    0 < ∫ x in T.closedInterior, simplexElementBubble T x * (q x) ^ 2 := by
  have hK_comp : IsCompact T.closedInterior := isCompact_closedInterior T
  have hq_cont : Continuous q :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq).1.continuous
  have hb_cont : Continuous (simplexElementBubble T) :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (simplexElementBubble_mem_polyFunSubmodule T)).1.continuous
  have hprod_cont : Continuous (fun x ↦ simplexElementBubble T x * (q x) ^ 2) :=
    hb_cont.mul (hq_cont.pow 2)
  have hex : ∃ x₀ ∈ interior T.closedInterior, q x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hInt : (interior (interior T.closedInterior)).Nonempty := by
      rw [interior_interior]; exact nonempty_interior_closedInterior T
    exact hq_ne (polyFunSubmodule_eq_zero_of_eqOn_zero hInt hq hall)
  obtain ⟨x₀, hx₀_int, hx₀_nz⟩ := hex
  have hb_pos : 0 < simplexElementBubble T x₀ := simplexElementBubble_pos_of_mem_interior hx₀_int
  let c₀ : ℝ := (simplexElementBubble T x₀ * (q x₀) ^ 2) / 2
  let U : Set Euc[d] := interior T.closedInterior ∩ {x | c₀ < simplexElementBubble T x * (q x) ^ 2}
  have hU_open : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const hprod_cont)
  have hU_sub : U ⊆ T.closedInterior := Set.inter_subset_left.trans interior_subset
  have hU_fin : volume U ≠ ⊤ := ne_top_of_le_ne_top hK_comp.measure_lt_top.ne (measure_mono hU_sub)
  have hU_pos : 0 < volume.real U := ENNReal.toReal_pos
    (hU_open.measure_pos volume ⟨x₀, hx₀_int,
      half_lt_self (mul_pos hb_pos (sq_pos_of_ne_zero hx₀_nz))⟩).ne' hU_fin
  have hint_K : IntegrableOn (fun x ↦ simplexElementBubble T x * (q x) ^ 2)
      T.closedInterior volume := hprod_cont.continuousOn.integrableOn_compact hK_comp
  have hnonneg : ∀ᵐ x ∂volume.restrict T.closedInterior,
      0 ≤ simplexElementBubble T x * (q x) ^ 2 :=
    (ae_restrict_iff' (isClosed_closedInterior T).measurableSet).mpr (.of_forall fun x hx ↦
      mul_nonneg (simplexElementBubble_nonneg_of_mem_closedInterior hx) (sq_nonneg _))
  calc 0 < c₀ * volume.real U :=
        mul_pos (half_pos (mul_pos hb_pos (sq_pos_of_ne_zero hx₀_nz))) hU_pos
    _ = ∫ _ in U, c₀ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in U, simplexElementBubble T x * (q x) ^ 2 :=
        setIntegral_mono_on (integrableOn_const hU_fin) (hint_K.mono_set hU_sub)
          hU_open.measurableSet fun x hx ↦ hx.2.le
    _ ≤ ∫ x in T.closedInterior, simplexElementBubble T x * (q x) ^ 2 :=
        setIntegral_mono_set hint_K hnonneg hU_sub.eventuallySubset

/-- **Uniform affine-invariant element-bubble $L^2$-coercivity**: there exists `c > 0` depending
only on `(d, k)` such that `c * ∫_T q^2 ≤ ∫_T b_T q^2` for every simplex `T` and every
`q ∈ Module.polyFunSubmodule Euc[d] k`. -/
theorem exists_elementBubble_l2_coercive (d k : ℕ) [NeZero d] :
    ∃ c > 0, ∀ (T : MeshSimplex[d]) (q : Euc[d] → ℝ),
      q ∈ Module.polyFunSubmodule Euc[d] k →
      c * ∫ x in T.closedInterior, (q x) ^ 2 ≤
        ∫ x in T.closedInterior, simplexElementBubble T x * (q x) ^ 2 := by
  have hb_cont : Continuous (simplexElementBubble (refSimplex d)) :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (simplexElementBubble_mem_polyFunSubmodule (refSimplex d))).1.continuous
  obtain ⟨c, hc_pos, href⟩ := exists_weighted_sq_coercive_compact
    (isCompact_closedInterior (refSimplex d)) hb_cont.continuousOn k fun p hp hp_ne ↦
      setIntegral_simplexElementBubble_mul_sq_pos (refSimplex d) hp hp_ne
  refine ⟨c, hc_pos, fun T q hq ↦ ?_⟩
  rw [setIntegral_closedInterior_eq_det_simplexChart_mul T,
    setIntegral_closedInterior_eq_det_simplexChart_mul T]
  have heq : (fun u ↦ simplexElementBubble T (simplexChart T u) * (q (simplexChart T u)) ^ 2) =
      fun u ↦ simplexElementBubble (refSimplex d) u * ((q ∘ simplexChart T) u) ^ 2 := by
    ext u; rw [simplexElementBubble_simplexChart]; rfl
  rw [heq, ← mul_assoc, mul_comm c, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (href (q ∘ simplexChart T) ((comp_simplexChart_mem_polyFunSubmodule T).mpr hq))
    (abs_nonneg _)

/-- Upper bound `‖(simplexChart T).linear.symm‖ ≤ √2 * σ * diam(T)⁻¹` under
`IsShapeRegularSimplex T σ`. -/
theorem norm_simplexChart_linear_symm_le [NeZero d] {T : MeshSimplex[d]} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) :
    ‖(simplexChart T).toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear‖ ≤
      Real.sqrt 2 * σ * (Metric.diam T.closedInterior)⁻¹ := by
  have hdiam_ref : Metric.diam (refSimplex d).closedInterior ≤ Real.sqrt 2 := by
    refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun x hx y hy ↦ ?_
    have hnx := refSimplex_norm_le_one hx
    have hny := refSimplex_norm_le_one hy
    have hinner : 0 ≤ ⟪x, y⟫ := by
      have hbx := (mem_closedInterior_iff_barycentricCoord_nonneg (refSimplex d) x).mp hx
      have hby := (mem_closedInterior_iff_barycentricCoord_nonneg (refSimplex d) y).mp hy
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (by rw [refSimplex_ofLp_eq]; exact hby j.succ)
        (by rw [refSimplex_ofLp_eq]; exact hbx j.succ)
    have hsq : dist x y ^ 2 ≤ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real]
      have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
      linarith
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (by simp)
  let L := (simplexChart T).toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear
  have hrho : 0 < simplexInradius T := simplexInradius_pos T
  have hdiam : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
  have hsig_pos : 0 < σ := by have hsr := isShapeRegularSimplex_iff.mp hσ; nlinarith
  refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let z : Euc[d] := simplexIncenter T + (simplexInradius T / ‖v‖) • v
    have hz_mem : z ∈ T.closedInterior := closedBall_simplexIncenter_subset_closedInterior T <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hrho.le hvn.le), div_mul_cancel₀ _ hvn.ne']
    have hdist_ref : ‖(simplexChart T).symm z - (simplexChart T).symm (simplexIncenter T)‖ ≤
        Real.sqrt 2 := by
      rw [← dist_eq_norm]
      refine (Metric.dist_le_diam_of_mem (isBounded_closedInterior (refSimplex d)) ?_ ?_).trans
        hdiam_ref
      · rw [← image_closedInterior_simplexChart T] at hz_mem
        obtain ⟨u, hu, hzu⟩ := hz_mem; rw [← hzu, AffineEquiv.symm_apply_apply]; exact hu
      · have hc := simplexIncenter_mem_closedInterior T
        rw [← image_closedInterior_simplexChart T] at hc
        obtain ⟨u, hu, hcu⟩ := hc; rw [← hcu, AffineEquiv.symm_apply_apply]; exact hu
    have hLv : (simplexChart T).symm z - (simplexChart T).symm (simplexIncenter T) =
        (simplexInradius T / ‖v‖) • L v := by
      have hdiff := (simplexChart T).symm.map_vadd (simplexIncenter T)
        ((simplexInradius T / ‖v‖) • v)
      simp only [vadd_eq_add, add_comm] at hdiff
      change (simplexChart T).symm (simplexIncenter T + (simplexInradius T / ‖v‖) • v) -
          (simplexChart T).symm (simplexIncenter T) = _
      rw [hdiff, add_sub_cancel_left, map_smul]; rfl
    rw [hLv, norm_smul, Real.norm_of_nonneg (div_nonneg hrho.le hvn.le),
      div_mul_eq_mul_div, div_le_iff₀ hvn] at hdist_ref
    have hL_bound := mul_le_mul_of_nonneg_left hdist_ref (inv_nonneg.mpr hrho.le)
    rw [← mul_assoc, inv_mul_cancel₀ hrho.ne', one_mul] at hL_bound
    have hsig : (simplexInradius T)⁻¹ ≤ σ * (Metric.diam T.closedInterior)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hrho]
      have hsr := isShapeRegularSimplex_iff.mp hσ
      calc 1 = (Metric.diam T.closedInterior)⁻¹ * Metric.diam T.closedInterior :=
            (inv_mul_cancel₀ hdiam.ne').symm
        _ ≤ (Metric.diam T.closedInterior)⁻¹ * (σ * simplexInradius T) :=
            mul_le_mul_of_nonneg_left hsr (inv_nonneg.mpr hdiam.le)
        _ = (σ * (Metric.diam T.closedInterior)⁻¹) * simplexInradius T := by ring
    calc ‖L v‖ ≤ Real.sqrt 2 * (simplexInradius T)⁻¹ * ‖v‖ := by linarith
      _ ≤ Real.sqrt 2 * (σ * (Metric.diam T.closedInterior)⁻¹) * ‖v‖ := by gcongr
      _ = Real.sqrt 2 * σ * (Metric.diam T.closedInterior)⁻¹ * ‖v‖ := by ring

/-- Shape-regular `L^2(T)` gradient-to-sup-norm inverse bound on `Module.polyFunSubmodule Euc[d] m`.
-/
theorem exists_closedInterior_gradient_sq_le_supNormOn {d : ℕ} [NeZero d]
    (m : ℕ) (σ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ →
      ∀ q ∈ Module.polyFunSubmodule Euc[d] m,
        ∫ x in T.closedInterior, ‖gradient q x‖ ^ 2 ≤
          (C * (Metric.diam T.closedInterior)⁻¹) ^ 2 *
            (volume.real T.closedInterior * supNormOn T.closedInterior q ^ 2) := by
  obtain ⟨C_ref, hCref_nn, hCref⟩ := exists_fderiv_norm_le_supNormOn_polyFunSubmodule_affine
    (E := Euc[d]) m (isCompact_closedInterior (refSimplex d))
    (nonempty_interior_closedInterior (refSimplex d))
  refine ⟨C_ref * Real.sqrt 2 * max σ 1, by positivity, fun {T} hσ q hq ↦ ?_⟩
  have hq_diff := differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq
  have hgrad_pt : ∀ x ∈ T.closedInterior, ‖gradient q x‖ ^ 2 ≤
      (C_ref * Real.sqrt 2 * max σ 1 * (Metric.diam T.closedInterior)⁻¹ *
        supNormOn T.closedInterior q) ^ 2 := fun x hx ↦ by
    have hfd := hCref (simplexChart T) q hq x (by rwa [image_closedInterior_simplexChart])
    rw [image_closedInterior_simplexChart T] at hfd
    have hL : ‖(simplexChart T).toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear‖ ≤
        Real.sqrt 2 * max σ 1 * (Metric.diam T.closedInterior)⁻¹ :=
      (norm_simplexChart_linear_symm_le hσ).trans (by gcongr; exact le_max_left σ 1)
    have hle : ‖gradient q x‖ ≤ C_ref * Real.sqrt 2 * max σ 1 *
        (Metric.diam T.closedInterior)⁻¹ * supNormOn T.closedInterior q := by
      rw [gradient, LinearIsometryEquiv.norm_map]
      calc ‖fderiv ℝ q x‖ ≤ C_ref *
            ‖(simplexChart T).toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear‖ *
            supNormOn T.closedInterior q := hfd
        _ ≤ C_ref * (Real.sqrt 2 * max σ 1 * (Metric.diam T.closedInterior)⁻¹) *
            supNormOn T.closedInterior q := by gcongr; exact supNormOn_nonneg _
        _ = _ := by ring
    exact sq_le_sq' (by linarith [norm_nonneg (gradient q x)]) hle
  have hint_grad : IntegrableOn (fun x ↦ ‖gradient q x‖ ^ 2) T.closedInterior volume :=
    ((((InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp hq_diff.2).norm.pow 2
      ).continuousOn).integrableOn_compact (isCompact_closedInterior T)
  calc ∫ x in T.closedInterior, ‖gradient q x‖ ^ 2
      ≤ ∫ _ in T.closedInterior, (C_ref * Real.sqrt 2 * max σ 1 *
          (Metric.diam T.closedInterior)⁻¹ * supNormOn T.closedInterior q) ^ 2 :=
        setIntegral_mono_on hint_grad
          (integrableOn_const (isCompact_closedInterior T).measure_lt_top.ne)
          (isClosed_closedInterior T).measurableSet hgrad_pt
    _ = (C_ref * Real.sqrt 2 * max σ 1 * (Metric.diam T.closedInterior)⁻¹) ^ 2 *
          (volume.real T.closedInterior * supNormOn T.closedInterior q ^ 2) := by
        rw [setIntegral_const, smul_eq_mul]; ring

/-- **Shape-regular element-bubble stability and gradient inverse bound**: under
`IsShapeRegularSimplex T σ`, both `‖b_T q‖_{L^2(T)}` and `diam(T) * ‖∇(b_T q)‖_{L^2(T)}` are
bounded by `C(d, k, σ) * ‖q‖_{L^2(T)}` for all `q ∈ Module.polyFunSubmodule Euc[d] k`. -/
theorem exists_elementBubble_grad_bound (d k : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C > 0, ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ →
      ∀ q ∈ Module.polyFunSubmodule Euc[d] k,
        Real.sqrt (∫ x in T.closedInterior, (simplexElementBubble T x * q x) ^ 2) ≤
          C * Real.sqrt (∫ x in T.closedInterior, (q x) ^ 2) ∧
        Real.sqrt (∫ x in T.closedInterior,
            ‖gradient (fun y ↦ simplexElementBubble T y * q y) x‖ ^ 2) ≤
          C * (Metric.diam T.closedInterior)⁻¹ *
            Real.sqrt (∫ x in T.closedInterior, (q x) ^ 2) := by
  let KHat := (refSimplex d).closedInterior
  have hK_comp : IsCompact KHat := isCompact_closedInterior (refSimplex d)
  have hK_int : (interior KHat).Nonempty := nonempty_interior_closedInterior (refSimplex d)
  obtain ⟨C_g, hCg_nn, hCg⟩ := exists_closedInterior_gradient_sq_le_supNormOn (d := d) (d + 1 + k) σ
  obtain ⟨C_L1, hCL1_nn, hCL1⟩ := polyFun_supNormOn_sq_le_l2
    (isClosed_closedInterior (refSimplex d)).measurableSet hK_comp hK_int k
  let C_sup : ℝ := Real.sqrt (C_L1 * volume.real KHat)
  let C : ℝ := max 1 (C_g * C_sup)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {T} hσ q hq ↦ ?_⟩
  have hq_cont : Continuous q :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq).1.continuous
  have hbq_mem : (fun x ↦ simplexElementBubble T x * q x) ∈
      Module.polyFunSubmodule Euc[d] (d + 1 + k) :=
    mul_mem_polyFunSubmodule (simplexElementBubble_mem_polyFunSubmodule T) hq
  have hbq_cont : Continuous (fun x ↦ simplexElementBubble T x * q x) :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hbq_mem).1.continuous
  have hl2_le : ∫ x in T.closedInterior, (simplexElementBubble T x * q x) ^ 2 ≤
      ∫ x in T.closedInterior, (q x) ^ 2 := by
    refine setIntegral_mono_on
      ((hbq_cont.pow 2).continuousOn.integrableOn_compact (isCompact_closedInterior T))
      ((hq_cont.pow 2).continuousOn.integrableOn_compact (isCompact_closedInterior T))
      (isClosed_closedInterior T).measurableSet fun x hx ↦ ?_
    have hb0 := simplexElementBubble_nonneg_of_mem_closedInterior hx
    have hb1 := simplexElementBubble_le_one_of_mem_closedInterior hx
    calc (simplexElementBubble T x * q x) ^ 2 = simplexElementBubble T x ^ 2 * (q x) ^ 2 := by ring
      _ ≤ 1 * (q x) ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = (q x) ^ 2 := one_mul _
  refine ⟨(Real.sqrt_le_sqrt hl2_le).trans
    (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 _) (Real.sqrt_nonneg _)), ?_⟩
  let qHat : Euc[d] → ℝ := q ∘ simplexChart T
  have hqHat : qHat ∈ Module.polyFunSubmodule Euc[d] k :=
    (comp_simplexChart_mem_polyFunSubmodule T).mpr hq
  have hqHat_cont : Continuous qHat :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hqHat).1.continuous
  have hsup_bq_le : supNormOn T.closedInterior (fun y ↦ simplexElementBubble T y * q y) ≤
      supNormOn KHat qHat := by
    rw [← image_closedInterior_simplexChart T, supNormOn_image_comp]
    refine supNormOn_le_of_forall (hK_int.mono interior_subset) fun u hu ↦ ?_
    have hbdd_qHat : BddAbove ((fun w ↦ |qHat w|) '' KHat) :=
      (hK_comp.image (continuous_abs.comp hqHat_cont)).bddAbove
    have hxT : simplexChart T u ∈ T.closedInterior :=
      image_closedInterior_simplexChart T ▸ mem_image_of_mem _ hu
    calc |simplexElementBubble T (simplexChart T u) * qHat u|
        = simplexElementBubble T (simplexChart T u) * |qHat u| := by
          rw [abs_mul, abs_of_nonneg (simplexElementBubble_nonneg_of_mem_closedInterior hxT)]
      _ ≤ 1 * |qHat u| := mul_le_mul_of_nonneg_right
          (simplexElementBubble_le_one_of_mem_closedInterior hxT) (abs_nonneg _)
      _ ≤ supNormOn KHat qHat := by rw [one_mul]; exact abs_apply_le_supNormOn hbdd_qHat hu
  have hvol_eq : volume.real T.closedInterior =
      |LinearMap.det (simplexChart T).linear.toLinearMap| * volume.real KHat := by
    simpa [setIntegral_const, smul_eq_mul] using
      setIntegral_closedInterior_eq_det_simplexChart_mul T (fun _ ↦ (1 : ℝ))
  have hq_eq : ∫ x in T.closedInterior, (q x) ^ 2 =
      |LinearMap.det (simplexChart T).linear.toLinearMap| * ∫ u in KHat, (qHat u) ^ 2 :=
    setIntegral_closedInterior_eq_det_simplexChart_mul T (fun x ↦ (q x) ^ 2)
  have hc_sq : C_g ^ 2 * (C_L1 * volume.real KHat) ≤ C ^ 2 := by
    have hcsup_sq : C_sup ^ 2 = C_L1 * volume.real KHat :=
      Real.sq_sqrt (mul_nonneg hCL1_nn measureReal_nonneg)
    have hC_nn : 0 ≤ C := by positivity
    have hprod_nn : 0 ≤ C_g * C_sup := by positivity
    rw [← hcsup_sq, ← mul_pow]
    exact sq_le_sq' (by linarith) (le_max_right _ _)
  have hsup_sq : supNormOn T.closedInterior (fun y ↦ simplexElementBubble T y * q y) ^ 2 ≤
      supNormOn KHat qHat ^ 2 := by
    have h1 : 0 ≤ supNormOn T.closedInterior (fun y ↦ simplexElementBubble T y * q y) :=
      supNormOn_nonneg _
    have h2 : 0 ≤ supNormOn KHat qHat := supNormOn_nonneg _
    exact sq_le_sq' (by linarith) hsup_bq_le
  have hsq_bound : ∫ x in T.closedInterior,
        ‖gradient (fun y ↦ simplexElementBubble T y * q y) x‖ ^ 2 ≤
      (C * (Metric.diam T.closedInterior)⁻¹) ^ 2 * ∫ x in T.closedInterior, (q x) ^ 2 := calc
    ∫ x in T.closedInterior, ‖gradient (fun y ↦ simplexElementBubble T y * q y) x‖ ^ 2
        ≤ (C_g * (Metric.diam T.closedInterior)⁻¹) ^ 2 *
            (volume.real T.closedInterior *
              supNormOn T.closedInterior (fun y ↦ simplexElementBubble T y * q y) ^ 2) :=
          hCg hσ _ hbq_mem
    _ ≤ (C_g * (Metric.diam T.closedInterior)⁻¹) ^ 2 *
          (|LinearMap.det (simplexChart T).linear.toLinearMap| *
            (volume.real KHat * (C_L1 * ∫ u in KHat, (qHat u) ^ 2))) := by
          rw [hvol_eq, mul_assoc]; gcongr; exact hsup_sq.trans (hCL1 qHat hqHat)
    _ = (C_g ^ 2 * (C_L1 * volume.real KHat)) * (Metric.diam T.closedInterior)⁻¹ ^ 2 *
          ∫ x in T.closedInterior, (q x) ^ 2 := by rw [hq_eq]; ring
    _ ≤ (C * (Metric.diam T.closedInterior)⁻¹) ^ 2 * ∫ x in T.closedInterior, (q x) ^ 2 := by
          have : (C_g ^ 2 * (C_L1 * volume.real KHat)) * (Metric.diam T.closedInterior)⁻¹ ^ 2 ≤
              C ^ 2 * (Metric.diam T.closedInterior)⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_right hc_sq (sq_nonneg _)
          calc _ ≤ C ^ 2 * (Metric.diam T.closedInterior)⁻¹ ^ 2 *
                  ∫ x in T.closedInterior, (q x) ^ 2 :=
                mul_le_mul_of_nonneg_right this (integral_nonneg fun _ ↦ sq_nonneg _)
            _ = _ := by ring
  calc Real.sqrt (∫ x in T.closedInterior,
          ‖gradient (fun y ↦ simplexElementBubble T y * q y) x‖ ^ 2)
      ≤ Real.sqrt ((C * (Metric.diam T.closedInterior)⁻¹) ^ 2 *
          ∫ x in T.closedInterior, (q x) ^ 2) := Real.sqrt_le_sqrt hsq_bound
    _ = C * (Metric.diam T.closedInterior)⁻¹ * Real.sqrt (∫ x in T.closedInterior, (q x) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end ElementBubble

/-! ### 3. Concrete Element-Bubble Witnesses on `refTriangle2D` -/

section RefTriangleWitness

/-- Exact explicit formula for `simplexElementBubble refTriangle2D`. -/
theorem simplexElementBubble_refTriangle2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    simplexElementBubble refTriangle2D x = (1 - x.ofLp 0 - x.ofLp 1) * x.ofLp 0 * x.ofLp 1 := by
  have hb := barycentricCoord_refTriangle2D x
  rw [simplexElementBubble_apply, Fin.prod_univ_three, hb.1, hb.2.1, hb.2.2]

/-- At the barycenter `(1/3, 1/3)` of `refTriangle2D`, the cubic element bubble takes the strictly
positive value `1 / 27`. -/
theorem simplexElementBubble_refTriangle2D_barycenter :
    simplexElementBubble refTriangle2D (simplexBarycenter refTriangle2D) = 1 / 27 ∧
      0 < simplexElementBubble refTriangle2D (simplexBarycenter refTriangle2D) := by
  rw [simplexBarycenter_refTriangle2D, simplexElementBubble_refTriangle2D_apply]
  norm_num

end RefTriangleWitness

end FiniteElement

end
