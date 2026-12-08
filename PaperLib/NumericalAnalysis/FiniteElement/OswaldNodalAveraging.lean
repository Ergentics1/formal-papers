module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialFaceBubble
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.ContinuousOn

/-!
# Oswald Nodal Averaging and Conforming Finite Element Assembly

This module develops the conforming Oswald nodal averaging (quasi-interpolation) operator on
shape-regular conforming simplicial meshes in `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`):

1. **Global Lagrange nodes and shape-regular patch valence**: `meshLagrangeNodes mesh k`,
   `nodePatch mesh s`, and the uniform `Q`-independent valence bound
   `(nodePatch mesh s).card ≤ Nat.floor ((2 * σ) ^ d)` via ray-cone volume packing
   (`card_nodePatch_le`).
2. **Face-to-face conformity and `ConformingScalarFE` assembly**: `IsFaceToFaceMesh mesh`,
   `assembleConformingLagrangeFE` (with boundary-facet vanishing in
   `assembleConformingLagrangeFE_mem_zeroOnFacets`), pure `oswaldNodalAvg` (with exact
   reproduction of conforming elements in `oswaldNodalAvg_eq_self`), and Dirichlet-clamped
   `oswaldDirichletAvg`.
3. **Concrete witness on `refTriangle2D`**: singleton face-to-face conformity
   (`isFaceToFaceMesh_singleton`) and exact `P₁` Oswald reproduction
   (`oswaldNodalAvg_singleton_refTriangle2D_repro`).
-/

@[expose] public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Global Lagrange Nodes, Node Patches, and Uniform Valence Bound -/

section PatchesAndValence

variable {d : ℕ}

/-- Global set of degree-`k` principal lattice nodes across all cells of `mesh`. -/
def meshLagrangeNodes (mesh : Finset MeshSimplex[d]) (k : ℕ) : Finset Euc[d] :=
  @Finset.biUnion _ _ (Classical.decEq Euc[d]) mesh fun T ↦
    @Finset.image _ _ (Classical.decEq Euc[d]) (T.principalNode (k := k)) Finset.univ

@[simp, grind =]
theorem mem_meshLagrangeNodes_iff {mesh : Finset MeshSimplex[d]} {k : ℕ} {s : Euc[d]} :
    s ∈ meshLagrangeNodes mesh k ↔
      ∃ T ∈ mesh, ∃ α : MvPolynomial.PrincipalLattice d k, T.principalNode α = s := by
  classical
  simp [meshLagrangeNodes]

/-- Element patch `𝒯_s = {T ∈ mesh | s ∈ T.closedInterior}` around a point `s : Euc[d]`. -/
def nodePatch (mesh : Finset MeshSimplex[d]) (s : Euc[d]) : Finset MeshSimplex[d] :=
  @Finset.filter _ (fun T ↦ s ∈ T.closedInterior) (Classical.decPred _) mesh

@[simp, grind =]
theorem mem_nodePatch_iff {mesh : Finset MeshSimplex[d]} {s : Euc[d]} {T : MeshSimplex[d]} :
    T ∈ nodePatch mesh s ↔ T ∈ mesh ∧ s ∈ T.closedInterior := by
  classical
  simp [nodePatch]

private lemma mem_interior_convex_combo [NeZero d] {T : MeshSimplex[d]} {s y : Euc[d]}
    (hs : s ∈ T.closedInterior) (hy : y ∈ interior T.closedInterior)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (1 - θ) • s + θ • y ∈ interior T.closedInterior := by
  rw [interior_closedInterior_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff] at hy ⊢
  have hs' := TauCeti.mem_closedPolyhedron_iff.mp (closedInterior_eq_closedPolyhedron T ▸ hs)
  intro i
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 : (1 - θ) * ⟪s, simplexOutwardNormal T i⟫ ≤ (1 - θ) * simplexFacetThreshold T i :=
    mul_le_mul_of_nonneg_left (hs' i) (sub_nonneg.mpr hθ1)
  have h2 : θ * ⟪y, simplexOutwardNormal T i⟫ < θ * simplexFacetThreshold T i :=
    mul_lt_mul_of_pos_left (hy i) hθ0
  linarith

private lemma two_mul_inradius_le_diam [NeZero d] (T : MeshSimplex[d]) :
    2 * simplexInradius T ≤ Metric.diam T.closedInterior := by
  have hsub := closedBall_simplexIncenter_subset_closedInterior T
  have hdiam_ball : 2 * simplexInradius T ≤
      Metric.diam (Metric.closedBall (simplexIncenter T) (simplexInradius T)) := by
    let e0 : Euc[d] := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    let p₁ := simplexIncenter T + simplexInradius T • e0
    let p₂ := simplexIncenter T - simplexInradius T • e0
    have hp₁ : p₁ ∈ Metric.closedBall (simplexIncenter T) (simplexInradius T) := by
      simp [p₁, Metric.mem_closedBall, norm_smul, he0,
        Real.norm_of_nonneg (simplexInradius_pos T).le]
    have hp₂ : p₂ ∈ Metric.closedBall (simplexIncenter T) (simplexInradius T) := by
      simp [p₂, Metric.mem_closedBall, norm_smul, he0,
        Real.norm_of_nonneg (simplexInradius_pos T).le]
    have hdist : dist p₁ p₂ = 2 * simplexInradius T := by
      rw [dist_eq_norm, show p₁ - p₂ = (2 * simplexInradius T) • e0 by dsimp [p₁, p₂]; module,
        norm_smul, he0, mul_one, Real.norm_of_nonneg (by linarith [simplexInradius_pos T])]
    exact hdist ▸ Metric.dist_le_diam_of_mem Metric.isBounded_closedBall hp₁ hp₂
  exact hdiam_ball.trans (Metric.diam_mono hsub (isBounded_closedInterior T))

/-- **Uniform shape-regular patch valence bound**: around any point `s : Euc[d]`, the number of
mesh cells containing `s` is bounded by `Nat.floor ((2 * σ) ^ d)`, completely independent of
mesh size and quasi-uniformity `Q`. -/
theorem card_nodePatch_le [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (s : Euc[d]) :
    (nodePatch mesh s).card ≤ Nat.floor ((2 * σ) ^ d) := by
  classical
  by_cases hne : (nodePatch mesh s).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hσ_pos : 0 < σ := by linarith [hmesh.two_le_σ]
  let A : MeshSimplex[d] → Set Euc[d] := fun T ↦
    {v ∈ Metric.ball (0 : Euc[d]) 2 | ∃ t > (0 : ℝ), s + t • v ∈ interior T.closedInterior}
  have hA_open : ∀ T, IsOpen (A T) := fun T ↦ by
    have hset : A T = Metric.ball (0 : Euc[d]) 2 ∩
        ⋃ t : {t : ℝ // 0 < t}, (fun w : Euc[d] ↦ s + t.1 • w) ⁻¹' interior T.closedInterior := by
      ext v; simp [A]
    rw [hset]
    exact Metric.isOpen_ball.inter (isOpen_iUnion fun t ↦
      isOpen_interior.preimage
        ((continuous_const : Continuous fun _ : Euc[d] ↦ s).add
          ((continuous_const : Continuous fun _ : Euc[d] ↦ t.1).smul
            (continuous_id : Continuous (id : Euc[d] → Euc[d])))))
  have hA_meas : ∀ T, MeasurableSet (A T) := fun T ↦ (hA_open T).measurableSet
  have hA_sub : ∀ T, A T ⊆ Metric.ball (0 : Euc[d]) 2 := fun T _ h ↦ h.1
  have hA_disj :
      Pairwise (Function.onFun Disjoint fun T : {T // T ∈ nodePatch mesh s} ↦ A T.1) := by
    intro ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ hne12
    rw [Function.onFun, Set.disjoint_left]
    rintro v ⟨_, t₁, ht₁, hm₁⟩ ⟨_, t₂, ht₂, hm₂⟩
    have h1 := mem_nodePatch_iff.mp hT₁
    have h2 := mem_nodePatch_iff.mp hT₂
    let t := min t₁ t₂
    have ht_pos : 0 < t := lt_min ht₁ ht₂
    have hz₁ : s + t • v ∈ interior T₁.closedInterior := by
      have heq : s + t • v = (1 - t / t₁) • s + (t / t₁) • (s + t₁ • v) := by
        rw [smul_add, smul_smul, div_mul_cancel₀ _ ht₁.ne']; module
      rw [heq]
      exact mem_interior_convex_combo h1.2 hm₁ (div_pos ht_pos ht₁)
        ((div_le_one ht₁).mpr (min_le_left _ _))
    have hz₂ : s + t • v ∈ interior T₂.closedInterior := by
      have heq : s + t • v = (1 - t / t₂) • s + (t / t₂) • (s + t₂ • v) := by
        rw [smul_add, smul_smul, div_mul_cancel₀ _ ht₂.ne']; module
      rw [heq]
      exact mem_interior_convex_combo h2.2 hm₂ (div_pos ht_pos ht₂)
        ((div_le_one ht₂).mpr (min_le_right _ _))
    have hT_ne : T₁ ≠ T₂ := fun heq ↦ hne12 (Subtype.ext heq)
    exact Set.disjoint_left.mp (hmesh.disjoint_interior h1.1 h2.1 hT_ne) hz₁ hz₂
  have hvol_low : ∀ T ∈ nodePatch mesh s,
      volume.real (Metric.ball (0 : Euc[d]) σ⁻¹) ≤ volume.real (A T) := by
    intro T hT
    have hTm := mem_nodePatch_iff.mp hT
    have hsr := isShapeRegularSimplex_iff.mp (hmesh.isShapeRegularSimplex hTm.1)
    let r := Metric.diam T.closedInterior
    let ρ := simplexInradius T
    let c := simplexIncenter T
    have hr_pos : 0 < r := diam_closedInterior_pos T
    have hρ_pos : 0 < ρ := simplexInradius_pos T
    let v₀ : Euc[d] := r⁻¹ • (c - s)
    have hv₀_norm : ‖v₀‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), ← dist_eq_norm]
      have hd : dist c s ≤ r := Metric.dist_le_diam_of_mem (isBounded_closedInterior T)
        (simplexIncenter_mem_closedInterior T) hTm.2
      calc r⁻¹ * dist c s ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hr_pos.le)
        _ = 1 := inv_mul_cancel₀ hr_pos.ne'
    have hρ_le_half : ρ / r ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [two_mul_inradius_le_diam T]
    have hball_sub : Metric.ball v₀ (ρ / r) ⊆ A T := by
      intro v hv
      rw [Metric.mem_ball, dist_eq_norm] at hv
      have hv_norm : ‖v‖ < 2 := by
        calc ‖v‖ = ‖v₀ + (v - v₀)‖ := by abel_nf
          _ ≤ ‖v₀‖ + ‖v - v₀‖ := norm_add_le _ _
          _ < 1 + ρ / r := by linarith
          _ ≤ 1 + 1 / 2 := by linarith
          _ < 2 := by norm_num
      refine ⟨by simpa [Metric.mem_ball, dist_zero_right] using hv_norm, r, hr_pos, ?_⟩
      have hdist_c : dist (s + r • v) c < ρ := by
        have heq : s + r • v - c = r • (v - v₀) := by
          simp only [v₀, smul_sub, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
          abel
        rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg hr_pos.le]
        calc r * ‖v - v₀‖ < r * (ρ / r) := mul_lt_mul_of_pos_left hv hr_pos
          _ = ρ := mul_div_cancel₀ _ hr_pos.ne'
      exact interior_maximal (Metric.ball_subset_closedBall.trans
        (closedBall_simplexIncenter_subset_closedInterior T)) Metric.isOpen_ball hdist_c
    have hinv_le : σ⁻¹ ≤ ρ / r := by
      calc σ⁻¹ = r⁻¹ * (r * σ⁻¹) := by field_simp [hr_pos.ne', hσ_pos.ne']
        _ ≤ r⁻¹ * ρ := mul_le_mul_of_nonneg_left
            (by rw [mul_inv_le_iff₀ hσ_pos]; linarith) (inv_nonneg.mpr hr_pos.le)
        _ = ρ / r := by ring
    have hvol_trans : volume.real (Metric.ball (0 : Euc[d]) σ⁻¹) =
        volume.real (Metric.ball v₀ σ⁻¹) := by
      simp [Measure.real, Measure.addHaar_ball_center]
    rw [hvol_trans]
    exact measureReal_mono ((Metric.ball_subset_ball hinv_le).trans hball_sub)
      ((measure_mono (hA_sub T)).trans_lt Metric.isBounded_ball.measure_lt_top).ne
  have hsum_vol : (nodePatch mesh s).card • volume (Metric.ball (0 : Euc[d]) σ⁻¹) ≤
      volume (Metric.ball (0 : Euc[d]) 2) := by
    have hle_each : ∀ T ∈ nodePatch mesh s,
        volume (Metric.ball (0 : Euc[d]) σ⁻¹) ≤ volume (A T) := fun T hT ↦ by
      have h1 := hvol_low T hT
      have hfin1 : volume (Metric.ball (0 : Euc[d]) σ⁻¹) ≠ ⊤ :=
        Metric.isBounded_ball.measure_lt_top.ne
      have hfin2 : volume (A T) ≠ ⊤ :=
        ((measure_mono (hA_sub T)).trans_lt Metric.isBounded_ball.measure_lt_top).ne
      exact (ENNReal.toReal_le_toReal hfin1 hfin2).mp h1
    calc (nodePatch mesh s).card • volume (Metric.ball (0 : Euc[d]) σ⁻¹)
        = ∑ _ ∈ (nodePatch mesh s).attach, volume (Metric.ball (0 : Euc[d]) σ⁻¹) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ (nodePatch mesh s).attach, volume (A T.1) :=
            Finset.sum_le_sum fun T _ ↦ hle_each T.1 T.2
      _ = volume (⋃ T ∈ (nodePatch mesh s).attach, A T.1) := by
            rw [measure_biUnion_finset]
            · intro T₁ _ T₂ _ hne12; exact hA_disj hne12
            · intro T _; exact hA_meas T.1
      _ ≤ volume (Metric.ball (0 : Euc[d]) 2) :=
            measure_mono (iUnion₂_subset fun T _ ↦ hA_sub T.1)
  have hvol_unit : 0 < volume.real (Metric.ball (0 : Euc[d]) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hreal_sum : ((nodePatch mesh s).card : ℝ) *
      ((σ⁻¹) ^ d * volume.real (Metric.ball (0 : Euc[d]) 1)) ≤
      2 ^ d * volume.real (Metric.ball (0 : Euc[d]) 1) := by
    have htoReal := ENNReal.toReal_mono Metric.isBounded_ball.measure_lt_top.ne hsum_vol
    have hball1 : volume.real (Metric.ball (0 : Euc[d]) σ⁻¹) =
        (σ⁻¹) ^ d * volume.real (Metric.ball (0 : Euc[d]) 1) := by
      rw [Measure.real, Measure.addHaar_ball volume (0 : Euc[d]) (inv_nonneg.mpr hσ_pos.le),
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hσ_pos.le) _)]
      rfl
    have hball2 : volume.real (Metric.ball (0 : Euc[d]) 2) =
        2 ^ d * volume.real (Metric.ball (0 : Euc[d]) 1) := by
      rw [Measure.real, Measure.addHaar_ball volume (0 : Euc[d]) (by norm_num : (0 : ℝ) ≤ 2),
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
      rfl
    have htoReal' : ((nodePatch mesh s).card : ℝ) * volume.real (Metric.ball (0 : Euc[d]) σ⁻¹) ≤
        volume.real (Metric.ball (0 : Euc[d]) 2) := by
      simpa [Measure.real, nsmul_eq_mul] using htoReal
    rw [hball1, hball2] at htoReal'
    exact htoReal'
  have hpow_le : ((nodePatch mesh s).card : ℝ) * (σ⁻¹) ^ d ≤ 2 ^ d := by
    have h1 : (((nodePatch mesh s).card : ℝ) * (σ⁻¹) ^ d) *
        volume.real (Metric.ball (0 : Euc[d]) 1) ≤
        2 ^ d * volume.real (Metric.ball (0 : Euc[d]) 1) := by
      simpa [mul_assoc] using hreal_sum
    exact le_of_mul_le_mul_right h1 hvol_unit
  have hreal_le : ((nodePatch mesh s).card : ℝ) ≤ (2 * σ) ^ d := by
    calc ((nodePatch mesh s).card : ℝ)
        = ((nodePatch mesh s).card : ℝ) * (σ⁻¹) ^ d * σ ^ d := by
            rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hσ_pos.ne', one_pow, mul_one]
      _ ≤ 2 ^ d * σ ^ d := mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hσ_pos.le _)
      _ = (2 * σ) ^ d := by rw [mul_pow]
  exact Nat.le_floor hreal_le

end PatchesAndValence

/-! ### 2. Face-to-Face Conformity and `ConformingScalarFE` Assembly -/

section Assembly

variable {d : ℕ}

/-- Ciarlet face-to-face simplicial complex condition: the intersection of any two closed cells in
`mesh` equals the convex hull of their common vertices (hence a shared subsimplex or empty). -/
def IsFaceToFaceMesh (mesh : Finset MeshSimplex[d]) : Prop :=
  ∀ {T₁ T₂}, T₁ ∈ mesh → T₂ ∈ mesh →
    T₁.closedInterior ∩ T₂.closedInterior =
      convexHull ℝ (Set.range T₁.points ∩ Set.range T₂.points)

/-- Any singleton mesh `{T}` satisfies `IsFaceToFaceMesh`. -/
theorem isFaceToFaceMesh_singleton (T : MeshSimplex[d]) :
    IsFaceToFaceMesh ({T} : Finset MeshSimplex[d]) := by
  intro T₁ T₂ h₁ h₂
  rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂, Set.inter_self, Set.inter_self]
  exact T.convexHull_eq_closedInterior.symm

/-- Subsimplex unisolvency: if `p₁, p₂ ∈ Module.polyFunSubmodule Euc[d] k` (`1 ≤ k`) agree at all
`T.principalNode α` lying in the subsimplex `K = convexHull ℝ (Set.range (T.points ∘ ι))`, then
`p₁` and `p₂` agree identically on `K`. -/
private lemma eqOn_subsimplex_of_eq_on_principalNodes {T : MeshSimplex[d]}
    {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (ι : Fin (m + 1) ↪ Fin (d + 1)) {p₁ p₂ : Euc[d] → ℝ}
    (hp₁ : p₁ ∈ Module.polyFunSubmodule Euc[d] k)
    (hp₂ : p₂ ∈ Module.polyFunSubmodule Euc[d] k)
    (heq : ∀ α : MvPolynomial.PrincipalLattice d k,
      T.principalNode α ∈ convexHull ℝ (Set.range (T.points ∘ ι)) →
        p₁ (T.principalNode α) = p₂ (T.principalNode α)) :
    EqOn p₁ p₂ (convexHull ℝ (Set.range (T.points ∘ ι))) := by
  classical
  have hS_node : ∀ γ : MvPolynomial.PrincipalLattice m k,
      ∃ α : MvPolynomial.PrincipalLattice d k,
        T.principalNode α =
          ∑ r : Fin (m + 1), Affine.Simplex.principalWeights m k γ r • T.points (ι r) := by
    intro γ
    let g : Fin (m + 1) → ℕ :=
      Fin.lastCases (MvPolynomial.barycentricSlack γ) (fun j : Fin m ↦ γ.1 j)
    have hg_sum : ∑ r : Fin (m + 1), g r = k := by
      rw [Fin.sum_univ_castSucc]
      simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc]
      exact MvPolynomial.sum_add_barycentricSlack γ
    let w : Fin (d + 1) → ℕ := fun i ↦
      if h : ∃ r : Fin (m + 1), ι r = i then g h.choose else 0
    have hw_ι : ∀ r : Fin (m + 1), w (ι r) = g r := fun r ↦ by
      have hex : ∃ r' : Fin (m + 1), ι r' = ι r := ⟨r, rfl⟩
      dsimp only [w]
      rw [dite_eq_left hex]
      exact congrArg g (ι.injective hex.choose_spec)
    have hw_not : ∀ i : Fin (d + 1), i ∉ Set.range ι → w i = 0 := fun i hi ↦ by
      dsimp only [w]
      exact dite_eq_right_iff.mpr fun h ↦ absurd h (by simpa using hi)
    have hw_sum : ∑ i : Fin (d + 1), w i = k := by
      calc ∑ i : Fin (d + 1), w i
          = ∑ i ∈ Finset.univ.image ι, w i := by
              rw [← Finset.sum_subset (Finset.subset_univ _)]
              intro i _ hi; exact hw_not i (by simpa using hi)
        _ = ∑ r : Fin (m + 1), w (ι r) :=
              Finset.sum_image (fun a _ b _ h ↦ ι.injective h)
        _ = ∑ r : Fin (m + 1), g r := Finset.sum_congr rfl fun r _ ↦ hw_ι r
        _ = k := hg_sum
    have hα_sum : ∑ j : Fin d, w (Fin.castSucc j) ≤ k := by
      have hs := hw_sum; rw [Fin.sum_univ_castSucc] at hs; omega
    let α : MvPolynomial.PrincipalLattice d k := ⟨fun j ↦ w (Fin.castSucc j), hα_sum⟩
    have hslack : MvPolynomial.barycentricSlack α = w (Fin.last d) := by
      rw [MvPolynomial.barycentricSlack_def]
      have hs := hw_sum; rw [Fin.sum_univ_castSucc] at hs
      change k - ∑ j : Fin d, w (Fin.castSucc j) = w (Fin.last d)
      omega
    have hw_eq : ∀ i : Fin (d + 1),
        Affine.Simplex.principalWeights d k α i = (w i : ℝ) / (k : ℝ) := fun i ↦ by
      cases i using Fin.lastCases with
      | last => rw [Affine.Simplex.principalWeights_last_of_pos hk, hslack]
      | cast j => rw [Affine.Simplex.principalWeights_castSucc_of_pos hk]
    refine ⟨α, ?_⟩
    rw [Affine.Simplex.principalNode_eq_sum_smul]
    simp_rw [hw_eq]
    calc ∑ i : Fin (d + 1), ((w i : ℝ) / (k : ℝ)) • T.points i
        = ∑ i ∈ Finset.univ.image ι, ((w i : ℝ) / (k : ℝ)) • T.points i := by
            rw [← Finset.sum_subset (Finset.subset_univ _)]
            intro i _ hi; simp [hw_not i (by simpa using hi)]
      _ = ∑ r : Fin (m + 1), ((w (ι r) : ℝ) / (k : ℝ)) • T.points (ι r) :=
            Finset.sum_image (fun a _ b _ h ↦ ι.injective h)
      _ = ∑ r : Fin (m + 1), Affine.Simplex.principalWeights m k γ r • T.points (ι r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hw_ι r]
            cases r using Fin.lastCases with
            | last => rw [Affine.Simplex.principalWeights_last_of_pos hk]; simp [g]
            | cast j => rw [Affine.Simplex.principalWeights_castSucc_of_pos hk]; simp [g]
  by_cases hm : m = 0
  · subst hm
    have hrange : Set.range (T.points ∘ ι) = {T.points (ι 0)} := by
      ext y; simp [Unique.exists_iff, eq_comm]
    intro x hx
    rw [hrange, convexHull_singleton, Set.mem_singleton_iff] at hx
    subst hx
    let γ₀ : MvPolynomial.PrincipalLattice 0 k := default
    obtain ⟨α, hα⟩ := hS_node γ₀
    have hpt : T.principalNode α = T.points (ι 0) := by
      rw [hα, Fin.sum_univ_one]
      have hw1 := Affine.Simplex.sum_principalWeights (d := 0) (k := k) γ₀
      rw [Fin.sum_univ_one] at hw1
      rw [hw1, one_smul]
    have hmem : T.principalNode α ∈ convexHull ℝ (Set.range (T.points ∘ ι)) := by
      rw [hrange, convexHull_singleton, hpt]; exact Set.mem_singleton _
    simpa [hpt] using heq α hmem
  · let S : Affine.Simplex ℝ Euc[d] m :=
      { points := T.points ∘ ι
        independent := T.independent.comp_embedding ι }
    let p₀ := S.points 0
    let V : Submodule ℝ Euc[d] := vectorSpan ℝ (Set.range S.points)
    let eV : V →ᵃ[ℝ] Euc[d] :=
      { toFun := fun v ↦ p₀ + v.1
        linear := V.subtype
        map_vadd' := fun _ _ ↦ by simp [vadd_eq_add, add_comm, add_left_comm] }
    have hS_in_V : ∀ r : Fin (m + 1), S.points r - p₀ ∈ V := fun r ↦
      vsub_mem_vectorSpan ℝ (mem_range_self r) (mem_range_self 0)
    let ptsV : Fin (m + 1) → V := fun r ↦ ⟨S.points r - p₀, hS_in_V r⟩
    let SV : Affine.Simplex ℝ V m :=
      { points := ptsV
        independent := by
          rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
          have hind := (affineIndependent_iff_linearIndependent_vsub ℝ S.points 0).mp S.independent
          rw [Fintype.linearIndependent_iff] at hind ⊢
          intro g hg i
          apply hind g
          have hv := congrArg Subtype.val hg
          simp only [Submodule.coe_sum, Submodule.coe_smul, vsub_eq_sub, Submodule.coe_sub,
            ptsV, sub_sub_sub_cancel_right] at hv
          exact hv }
    have hdimV : Module.finrank ℝ V = m := by
      have hind := (affineIndependent_iff_linearIndependent_vsub ℝ SV.points 0).mp SV.independent
      have hspan : Submodule.span ℝ (Set.range fun r : {x : Fin (m + 1) // x ≠ 0} ↦
          SV.points r -ᵥ SV.points 0) = ⊤ := by
        rw [eq_top_iff]; rintro ⟨u, hu⟩ _
        have huV : u ∈ V := hu
        change u ∈ vectorSpan ℝ (Set.range S.points) at hu
        rw [vectorSpan_range_eq_span_range_vsub_right ℝ S.points 0] at hu
        have hlift : ∀ z ∈ Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
            S.points r -ᵥ S.points 0), ∀ (hz : z ∈ V),
            (⟨z, hz⟩ : V) ∈ Submodule.span ℝ (Set.range fun r : {x : Fin (m + 1) // x ≠ 0} ↦
              SV.points r -ᵥ SV.points 0) := by
          intro z hz
          have hz_in_V : ∀ {w : Euc[d]},
              w ∈ Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦ S.points r -ᵥ S.points 0) →
              w ∈ V := fun {w} hw ↦ by
            simpa [V, vectorSpan_range_eq_span_range_vsub_right ℝ S.points 0] using hw
          induction hz using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨r, rfl⟩ := hx
            intro _
            by_cases hr : r = 0
            · subst hr; simp only [vsub_self]; exact Submodule.zero_mem _
            · refine Submodule.subset_span ⟨⟨r, hr⟩, ?_⟩
              ext; simp [SV, ptsV, p₀, vsub_eq_sub]
          | zero => intro _; exact Submodule.zero_mem _
          | @add a b ha_s hb_s ha hb =>
            intro _
            exact Submodule.add_mem _ (ha (hz_in_V ha_s)) (hb (hz_in_V hb_s))
          | @smul c a ha_s ha =>
            intro _
            exact Submodule.smul_mem _ c (ha (hz_in_V ha_s))
        exact hlift u hu huV
      have hcard : Fintype.card {x : Fin (m + 1) // x ≠ 0} = m := by simp
      rw [← finrank_top ℝ V, ← hspan, finrank_span_eq_card hind, hcard]
    let q : V → ℝ := (p₁ - p₂) ∘ eV
    have hq_mem : q ∈ Module.polyFunSubmodule V k :=
      comp_affineMap_mem_polyFunSubmodule eV (Submodule.sub_mem _ hp₁ hp₂)
    have hq_zero : ∀ γ : MvPolynomial.PrincipalLattice m k, q (SV.principalNode γ) = 0 := by
      intro γ
      have heV_node : eV (SV.principalNode γ) = S.principalNode γ := by
        rw [Affine.Simplex.principalNode_eq_sum_smul, Affine.Simplex.principalNode_eq_sum_smul]
        have hw := Affine.Simplex.sum_principalWeights (d := m) (k := k) γ
        simp only [eV, AffineMap.coe_mk, Submodule.coe_sum, Submodule.coe_smul, SV,
          ptsV, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
        abel
      obtain ⟨α, hα⟩ := hS_node γ
      have hnode_eq : S.principalNode γ = T.principalNode α := by
        rw [Affine.Simplex.principalNode_eq_sum_smul]; exact hα.symm
      have hmem_S : T.principalNode α ∈ convexHull ℝ (Set.range (T.points ∘ ι)) := by
        rw [← hnode_eq]; exact S.principalNode_mem_convexHull γ
      dsimp only [q]; rw [comp_apply, heV_node, hnode_eq]
      exact sub_eq_zero.mpr (heq α hmem_S)
    have hq_eq0 : q = 0 := SV.eq_zero_of_forall_apply_principalNode_eq_zero hdimV hq_mem hq_zero
    intro x hx
    have hx_span : x ∈ affineSpan ℝ (Set.range S.points) := convexHull_subset_affineSpan _ hx
    have hp₀_span : p₀ ∈ affineSpan ℝ (Set.range S.points) :=
      subset_affineSpan ℝ _ (mem_range_self 0)
    have hx_v : x - p₀ ∈ V := by
      dsimp only [V]
      rw [← vsub_eq_sub, ← direction_affineSpan ℝ (Set.range S.points)]
      exact AffineSubspace.vsub_mem_direction hx_span hp₀_span
    have hval := congrFun hq_eq0 ⟨x - p₀, hx_v⟩
    have heVx : eV ⟨x - p₀, hx_v⟩ = x := by simp [eV]
    dsimp only [q] at hval; rw [comp_apply, heVx, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hval
    exact hval

/-- Two polynomials in `Module.polyFunSubmodule Euc[d] k` (`1 ≤ k`) that agree at all
`T₁.principalNode α` lying in `T₁.closedInterior ∩ T₂.closedInterior` agree on the whole
intersection under `IsFaceToFaceMesh`. -/
theorem eqOn_inter_of_eq_on_principalNodes {mesh : Finset MeshSimplex[d]}
    (hface : IsFaceToFaceMesh mesh) {k : ℕ} (hk : 1 ≤ k) {T₁ T₂ : MeshSimplex[d]}
    (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh) {p₁ p₂ : Euc[d] → ℝ}
    (hp₁ : p₁ ∈ Module.polyFunSubmodule Euc[d] k)
    (hp₂ : p₂ ∈ Module.polyFunSubmodule Euc[d] k)
    (heq : ∀ α : MvPolynomial.PrincipalLattice d k,
      T₁.principalNode α ∈ T₁.closedInterior ∩ T₂.closedInterior →
        p₁ (T₁.principalNode α) = p₂ (T₁.principalNode α)) :
    EqOn p₁ p₂ (T₁.closedInterior ∩ T₂.closedInterior) := by
  classical
  have hinter := hface hT₁ hT₂
  let J : Finset (Fin (d + 1)) := Finset.univ.filter fun j ↦ T₁.points j ∈ Set.range T₂.points
  by_cases hJ : J = ∅
  · intro x hx
    have hV : Set.range T₁.points ∩ Set.range T₂.points = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨j, rfl⟩, hy⟩
      have : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hy⟩
      rw [hJ] at this; exact Finset.notMem_empty j this
    rw [hinter, hV, convexHull_empty] at hx; exact hx.elim
  · have hJ_pos : 0 < J.card := (Finset.nonempty_iff_ne_empty.mpr hJ).card_pos
    let m := J.card - 1
    have hJcard : J.card = m + 1 := by omega
    let e : Fin (m + 1) ≃ J := (J.orderIsoOfFin hJcard).toEquiv
    let ι : Fin (m + 1) ↪ Fin (d + 1) :=
      ⟨fun r ↦ (e r).1, fun r₁ r₂ h ↦ e.injective (Subtype.ext h)⟩
    have hrange_eq :
        Set.range (T₁.points ∘ ι) = Set.range T₁.points ∩ Set.range T₂.points := by
      ext y; simp only [Set.mem_range, comp_apply, Set.mem_inter_iff]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨⟨ι r, rfl⟩, (Finset.mem_filter.mp (e r).2).2⟩
      · rintro ⟨⟨j, rfl⟩, hy⟩
        have hj : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hy⟩
        refine ⟨e.symm ⟨j, hj⟩, ?_⟩
        change T₁.points (e (e.symm ⟨j, hj⟩)).1 = T₁.points j
        rw [Equiv.apply_symm_apply]
    rw [hinter, ← hrange_eq] at heq ⊢
    exact eqOn_subsimplex_of_eq_on_principalNodes hk ι hp₁ hp₂ heq

/-- If `p ∈ Module.polyFunSubmodule Euc[d] k` (`1 ≤ k`) vanishes at all `T.principalNode α` lying
on `simplexFace T i`, then `p` vanishes identically on `simplexFace T i`. -/
theorem eqOn_simplexFace_zero_of_eq_on_principalNodes [NeZero d] (T : MeshSimplex[d])
    {k : ℕ} (hk : 1 ≤ k) (i : Fin (d + 1)) {p : Euc[d] → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Euc[d] k)
    (hzero : ∀ α : MvPolynomial.PrincipalLattice d k,
      T.principalNode α ∈ simplexFace T i → p (T.principalNode α) = 0) :
    EqOn p 0 (simplexFace T i) := by
  let ι : Fin d ↪ Fin (d + 1) := ⟨i.succAbove, i.succAbove_right_injective⟩
  have hface_eq : simplexFace T i = convexHull ℝ (Set.range (T.points ∘ ι)) := by
    ext x; constructor
    · intro hx
      have hsum : ∑ r : Fin d, barycentricCoord T (i.succAbove r) x = 1 := by
        have hs := sum_barycentricCoord T x
        rw [Fin.sum_univ_succAbove (fun j ↦ barycentricCoord T j x) i, hx.2, zero_add] at hs
        exact hs
      have hrepr : ∑ r : Fin d, barycentricCoord T (i.succAbove r) x • T.points (ι r) = x := by
        have hr := barycentricCoord_repr T x
        rw [Fin.sum_univ_succAbove (fun j ↦ barycentricCoord T j x • T.points j) i,
          hx.2, zero_smul, zero_add] at hr
        exact hr
      have hnn := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx.1
      rw [← hrepr, ← Finset.centerMass_eq_of_sum_1 Finset.univ (fun r ↦ T.points (ι r)) hsum]
      exact Finset.centerMass_mem_convexHull Finset.univ (fun r _ ↦ hnn (i.succAbove r))
        (by simp [hsum]) fun r _ ↦ mem_range_self r
    · intro hx
      have hsub : convexHull ℝ (Set.range (T.points ∘ ι)) ⊆ simplexFace T i :=
        convexHull_min (fun _ ⟨r, hr⟩ ↦ hr ▸ mem_simplexFace_vertex_of_ne T (i.succAbove_ne r))
          ((T.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _).inter (by
            intro a ha b hb u v hu hv huv
            change barycentricCoord T i (u • a + v • b) = 0
            have ha0 : barycentricCoord T i a = 0 := ha
            have hb0 : barycentricCoord T i b = 0 := hb
            rw [barycentricCoord_eq_zero_iff_inner_eq] at ha0 hb0 ⊢
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ha0, hb0]
            calc u * simplexFacetThreshold T i + v * simplexFacetThreshold T i
                = (u + v) * simplexFacetThreshold T i := by ring
              _ = simplexFacetThreshold T i := by rw [huv, one_mul]))
      exact hsub hx
  rw [hface_eq] at hzero ⊢
  rcases Nat.eq_zero_or_pos d with h0 | hd
  · exact absurd h0 (NeZero.ne d)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
    subst hm
    exact eqOn_subsimplex_of_eq_on_principalNodes hk ι hp (Submodule.zero_mem _) fun α hα ↦
      hzero α hα

/-- Under `IsFaceToFaceMesh`, any node `T₁.principalNode α ∈ T₁.closedInterior ∩ T₂.closedInterior`
is also a principal lattice node `T₂.principalNode β` of `T₂`. -/
theorem exists_principalNode_eq_of_mem_inter {mesh : Finset MeshSimplex[d]}
    (hface : IsFaceToFaceMesh mesh) {k : ℕ} (hk : 1 ≤ k) {T₁ T₂ : MeshSimplex[d]}
    (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh) {α : MvPolynomial.PrincipalLattice d k}
    (hmem : T₁.principalNode α ∈ T₁.closedInterior ∩ T₂.closedInterior) :
    ∃ β : MvPolynomial.PrincipalLattice d k, T₂.principalNode β = T₁.principalNode α := by
  classical
  have hinter := hface hT₁ hT₂
  have hconv_zero : ∀ {j : Fin (d + 1)}, T₁.points j ∉ Set.range T₂.points →
      barycentricCoord T₁ j (T₁.principalNode α) = 0 := by
    intro j hj
    rw [hinter] at hmem
    let J := Finset.univ.filter fun i : Fin (d + 1) ↦ T₁.points i ∈ Set.range T₂.points
    have himg : Set.range T₁.points ∩ Set.range T₂.points =
        ((J.image T₁.points : Finset Euc[d]) : Set Euc[d]) := by
      ext y; constructor
      · rintro ⟨⟨i, rfl⟩, hy⟩; exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hy⟩, rfl⟩)
      · intro hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact ⟨⟨i, rfl⟩, (Finset.mem_filter.mp hi).2⟩
    rw [himg, Finset.convexHull_eq] at hmem
    obtain ⟨w, hw0, hw1, hwy⟩ := hmem
    let w' : Fin (d + 1) → ℝ := fun i ↦ if i ∈ J then w (T₁.points i) else 0
    have hw'_sum : ∑ i : Fin (d + 1), w' i = 1 := by
      calc ∑ i : Fin (d + 1), w' i
          = ∑ i ∈ J, w (T₁.points i) := by
              rw [← Finset.sum_subset (Finset.subset_univ J)]
              · exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ (h hi).elim
              · intro i _ hi; exact ite_eq_right_iff.mpr fun h ↦ (hi h).elim
        _ = ∑ y ∈ J.image T₁.points, w y :=
              (Finset.sum_image fun a _ b _ h ↦ T₁.independent.injective h).symm
        _ = 1 := hw1
    have hpt : Finset.univ.affineCombination ℝ T₁.points w' = T₁.principalNode α := by
      rw [← hwy, Finset.affineCombination_eq_linear_combination _ _ _ hw'_sum,
        Finset.centerMass_eq_of_sum_1 _ id hw1]
      calc ∑ i : Fin (d + 1), w' i • T₁.points i
          = ∑ i ∈ J, w (T₁.points i) • T₁.points i := by
              rw [← Finset.sum_subset (Finset.subset_univ J)]
              · exact Finset.sum_congr rfl fun i hi ↦ by
                  simp [w', ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
              · intro i _ hi
                simp only [w']
                rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim, zero_smul]
        _ = ∑ y ∈ J.image T₁.points, w y • y :=
              (Finset.sum_image (f := fun y ↦ w y • y)
                fun a _ b _ h ↦ T₁.independent.injective h).symm
    have hcoord : barycentricCoord T₁ j (T₁.principalNode α) = w' j := by
      rw [← hpt]
      exact (simplexAffineBasis T₁).coord_apply_combination_of_mem (Finset.mem_univ j) hw'_sum
    rw [hcoord]
    exact ite_eq_right_iff.mpr fun hjJ ↦ (hj (Finset.mem_filter.mp hjJ).2).elim
  let w₁ : Fin (d + 1) → ℕ := Fin.lastCases (MvPolynomial.barycentricSlack α) (fun j ↦ α.1 j)
  have hw₁_real : ∀ j : Fin (d + 1),
      barycentricCoord T₁ j (T₁.principalNode α) = (w₁ j : ℝ) / (k : ℝ) := fun j ↦ by
    rw [Affine.Simplex.principalNode_def]
    have hc := (simplexAffineBasis T₁).coord_apply_combination_of_mem (Finset.mem_univ j)
      (Affine.Simplex.sum_principalWeights (d := d) (k := k) α)
    change barycentricCoord T₁ j (Finset.univ.affineCombination ℝ T₁.points _) = _ at hc
    rw [hc]
    cases j using Fin.lastCases with
    | last => rw [Affine.Simplex.principalWeights_last_of_pos hk]; simp [w₁]
    | cast l => rw [Affine.Simplex.principalWeights_castSucc_of_pos hk]; simp [w₁]
  have hw₁_sum : ∑ j : Fin (d + 1), w₁ j = k := by
    rw [Fin.sum_univ_castSucc]
    simp only [w₁, Fin.lastCases_last, Fin.lastCases_castSucc]
    exact MvPolynomial.sum_add_barycentricSlack α
  have hw₁_zero : ∀ j : Fin (d + 1), T₁.points j ∉ Set.range T₂.points → w₁ j = 0 := fun j hj ↦ by
    have h0 := hconv_zero hj
    rw [hw₁_real, div_eq_zero_iff] at h0
    rcases h0 with hnat | hk0
    · exact Nat.cast_eq_zero.mp hnat
    · exact absurd hk0 (Nat.cast_ne_zero.mpr (by omega))
  let w₂ : Fin (d + 1) → ℕ := fun r ↦
    if h : ∃ j : Fin (d + 1), T₁.points j = T₂.points r then w₁ h.choose else 0
  have hw₂_eq : ∀ {j r : Fin (d + 1)}, T₁.points j = T₂.points r → w₂ r = w₁ j := fun {j r} hjr ↦ by
    have hex : ∃ j' : Fin (d + 1), T₁.points j' = T₂.points r := ⟨j, hjr⟩
    dsimp only [w₂]
    rw [dite_eq_left hex]
    exact congrArg w₁ (T₁.independent.injective (hex.choose_spec.trans hjr.symm))
  let J := Finset.univ.filter fun j : Fin (d + 1) ↦ T₁.points j ∈ Set.range T₂.points
  let f : J → Fin (d + 1) := fun j ↦ Classical.choose (Finset.mem_filter.mp j.2).2
  have hf_pt : ∀ j : J, T₂.points (f j) = T₁.points j.1 :=
    fun j ↦ Classical.choose_spec (Finset.mem_filter.mp j.2).2
  have hf_inj : Function.Injective f := fun a b hab ↦
    Subtype.ext (T₁.independent.injective ((hf_pt a).symm.trans (by rw [hab, hf_pt b])))
  have hw₂_not : ∀ r : Fin (d + 1), T₂.points r ∉ Set.range T₁.points → w₂ r = 0 := fun r hr ↦ by
    dsimp only [w₂]
    exact dite_eq_right_iff.mpr fun h ↦ absurd h (by simpa [eq_comm] using hr)
  have hw₂_sum : ∑ r : Fin (d + 1), w₂ r = k := by
    calc ∑ r : Fin (d + 1), w₂ r
        = ∑ r ∈ Finset.univ.image f, w₂ r := by
            rw [← Finset.sum_subset (Finset.subset_univ _)]
            intro r _ hr
            apply hw₂_not; rintro ⟨j, hj⟩
            have hj_mem : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨r, hj.symm⟩⟩
            apply hr; rw [Finset.mem_image]
            refine ⟨⟨j, hj_mem⟩, Finset.mem_univ _, T₂.independent.injective ?_⟩
            rw [hf_pt, hj]
      _ = ∑ j : J, w₂ (f j) := Finset.sum_image (fun a _ b _ h ↦ hf_inj h)
      _ = ∑ j : J, w₁ j.1 := Finset.sum_congr rfl fun j _ ↦ hw₂_eq (hf_pt j).symm
      _ = ∑ j ∈ J, w₁ j := Finset.sum_coe_sort J w₁
      _ = ∑ j : Fin (d + 1), w₁ j := by
            rw [← Finset.sum_subset (Finset.subset_univ J)]
            intro j _ hj; exact hw₁_zero j (by simpa [J] using hj)
      _ = k := hw₁_sum
  have hβ_sum : ∑ l : Fin d, w₂ (Fin.castSucc l) ≤ k := by
    have hs := hw₂_sum; rw [Fin.sum_univ_castSucc] at hs; omega
  let β : MvPolynomial.PrincipalLattice d k := ⟨fun l ↦ w₂ (Fin.castSucc l), hβ_sum⟩
  have hslack : MvPolynomial.barycentricSlack β = w₂ (Fin.last d) := by
    rw [MvPolynomial.barycentricSlack_def]
    have hs := hw₂_sum; rw [Fin.sum_univ_castSucc] at hs
    change k - ∑ l : Fin d, w₂ (Fin.castSucc l) = w₂ (Fin.last d)
    omega
  have hw₂_real : ∀ r : Fin (d + 1),
      Affine.Simplex.principalWeights d k β r = (w₂ r : ℝ) / (k : ℝ) := fun r ↦ by
    cases r using Fin.lastCases with
    | last => rw [Affine.Simplex.principalWeights_last_of_pos hk, hslack]
    | cast l => rw [Affine.Simplex.principalWeights_castSucc_of_pos hk]
  refine ⟨β, ?_⟩
  rw [Affine.Simplex.principalNode_eq_sum_smul, Affine.Simplex.principalNode_eq_sum_smul]
  simp_rw [hw₂_real]
  calc ∑ r : Fin (d + 1), ((w₂ r : ℝ) / (k : ℝ)) • T₂.points r
      = ∑ r ∈ Finset.univ.image f, ((w₂ r : ℝ) / (k : ℝ)) • T₂.points r := by
          rw [← Finset.sum_subset (Finset.subset_univ _)]
          intro r _ hr
          have : T₂.points r ∉ Set.range T₁.points := by
            rintro ⟨j, hj⟩
            have hj_mem : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨r, hj.symm⟩⟩
            apply hr; rw [Finset.mem_image]
            refine ⟨⟨j, hj_mem⟩, Finset.mem_univ _, T₂.independent.injective ?_⟩
            rw [hf_pt, hj]
          simp [hw₂_not r this]
    _ = ∑ j : J, ((w₂ (f j) : ℝ) / (k : ℝ)) • T₂.points (f j) :=
          Finset.sum_image (fun a _ b _ h ↦ hf_inj h)
    _ = ∑ j : J, ((w₁ j.1 : ℝ) / (k : ℝ)) • T₁.points j.1 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hw₂_eq (hf_pt j).symm, hf_pt j]
    _ = ∑ j ∈ J, ((w₁ j : ℝ) / (k : ℝ)) • T₁.points j :=
          Finset.sum_coe_sort J fun j ↦ ((w₁ j : ℝ) / (k : ℝ)) • T₁.points j
    _ = ∑ j : Fin (d + 1), ((w₁ j : ℝ) / (k : ℝ)) • T₁.points j := by
          rw [← Finset.sum_subset (Finset.subset_univ J)]
          intro j _ hj; simp [hw₁_zero j (by simpa [J] using hj)]
    _ = ∑ j : Fin (d + 1), Affine.Simplex.principalWeights d k α j • T₁.points j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          cases j using Fin.lastCases with
          | last => rw [Affine.Simplex.principalWeights_last_of_pos hk]; simp [w₁]
          | cast l => rw [Affine.Simplex.principalWeights_castSucc_of_pos hk]; simp [w₁]

/-- Local degree-`k` Lagrange polynomial interpolant on `T` of a nodal value function `val`. -/
def localLagrangeInterp (T : MeshSimplex[d]) (k : ℕ) (val : Euc[d] → ℝ) : Euc[d] → ℝ :=
  (T.isUnisolvent_polyFunSubmodule_euclidean_principalNode k).nodalInterpolant val

theorem localLagrangeInterp_mem (T : MeshSimplex[d]) (k : ℕ) (val : Euc[d] → ℝ) :
    localLagrangeInterp T k val ∈ Module.polyFunSubmodule Euc[d] k :=
  Submodule.IsUnisolvent.nodalInterpolant_mem _ _

@[simp]
theorem localLagrangeInterp_apply_principalNode (T : MeshSimplex[d]) (k : ℕ) (val : Euc[d] → ℝ)
    (α : MvPolynomial.PrincipalLattice d k) :
    localLagrangeInterp T k val (T.principalNode α) = val (T.principalNode α) :=
  (T.isUnisolvent_polyFunSubmodule_euclidean_principalNode k).apply_nodalInterpolant val α

@[simp]
theorem localLagrangeInterp_of_mem (T : MeshSimplex[d]) {k : ℕ} {p : Euc[d] → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Euc[d] k) :
    localLagrangeInterp T k p = p :=
  (T.isUnisolvent_polyFunSubmodule_euclidean_principalNode k).nodalInterpolant_of_mem hp

/-- Assemble a conforming degree-`k` finite element function in `ConformingScalarFE hmesh k`
from arbitrary nodal values `val : Euc[d] → ℝ` under `IsFaceToFaceMesh mesh` (`1 ≤ k`). -/
def assembleConformingLagrangeFE {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    {k : ℕ} (hk : 1 ≤ k) (val : Euc[d] → ℝ) : ConformingScalarFE hmesh k :=
  @toConformingScalarFE d Ω mesh σ Q hmesh k
    ⟨fun x ↦ @dite _ (∃ T ∈ mesh, x ∈ T.closedInterior) (Classical.dec _)
        (fun h ↦ localLagrangeInterp h.choose k val x) (fun _ ↦ 0), by
      classical
      have hcell_eq : ∀ {T₁ T₂ : MeshSimplex[d]}, T₁ ∈ mesh → T₂ ∈ mesh →
          EqOn (localLagrangeInterp T₁ k val) (localLagrangeInterp T₂ k val)
            (T₁.closedInterior ∩ T₂.closedInterior) := fun {T₁ T₂} hT₁ hT₂ ↦ by
        refine eqOn_inter_of_eq_on_principalNodes hface hk hT₁ hT₂
          (localLagrangeInterp_mem T₁ k val) (localLagrangeInterp_mem T₂ k val) fun α hα ↦ ?_
        obtain ⟨β, hβ⟩ := exists_principalNode_eq_of_mem_inter hface hk hT₁ hT₂ hα
        rw [localLagrangeInterp_apply_principalNode, ← hβ, localLagrangeInterp_apply_principalNode]
      have hfun_eq : ∀ {T : MeshSimplex[d]}, T ∈ mesh →
          EqOn (fun x ↦ @dite _ (∃ T' ∈ mesh, x ∈ T'.closedInterior) (Classical.dec _)
              (fun h ↦ localLagrangeInterp h.choose k val x) (fun _ ↦ 0))
            (localLagrangeInterp T k val) T.closedInterior := fun {T} hT x hx ↦ by
        have hex : ∃ T' ∈ mesh, x ∈ T'.closedInterior := ⟨T, hT, hx⟩
        dsimp only
        rw [dite_eq_left hex]
        exact hcell_eq hex.choose_spec.1 hT ⟨hex.choose_spec.2, hx⟩
      refine ⟨?_, fun T hT ↦ ⟨localLagrangeInterp T k val, localLagrangeInterp_mem T k val,
        hfun_eq hT⟩⟩
      let f : Euc[d] → ℝ := fun x ↦
        @dite _ (∃ T ∈ mesh, x ∈ T.closedInterior) (Classical.dec _)
          (fun h ↦ localLagrangeInterp h.choose k val x) (fun _ ↦ 0)
      have hcont_union : ∀ s : Finset MeshSimplex[d], (∀ T ∈ s, T ∈ mesh) →
          ContinuousOn f (⋃ T ∈ s, T.closedInterior) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => intro _; simp [continuousOn_empty]
        | insert T s hTs ih =>
          intro hs
          have hT : T ∈ mesh := hs T (Finset.mem_insert_self T s)
          have hT_closed : IsClosed T.closedInterior := isClosed_closedInterior T
          have hs_closed : IsClosed (⋃ T' ∈ s, T'.closedInterior) :=
            isClosed_biUnion_finset fun T' _ ↦ isClosed_closedInterior T'
          have hT_cont : ContinuousOn f T.closedInterior :=
            ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
              (localLagrangeInterp_mem T k val)).1.continuous.continuousOn).congr (hfun_eq hT)
          have hs_cont : ContinuousOn f (⋃ T' ∈ s, T'.closedInterior) :=
            ih fun T' hT' ↦ hs T' (Finset.mem_insert_of_mem hT')
          have hunion : (⋃ T' ∈ insert T s, T'.closedInterior) =
              T.closedInterior ∪ ⋃ T' ∈ s, T'.closedInterior := by
            ext x; simp
          rw [hunion, continuousOn_union_iff_of_isClosed hT_closed hs_closed]
          exact ⟨hT_cont, hs_cont⟩
      rw [← hmesh.iUnion_closedInterior]
      exact hcont_union mesh fun _ h ↦ h⟩

theorem assembleConformingLagrangeFE_eqOn_cell {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (hface : IsFaceToFaceMesh mesh) {k : ℕ} (hk : 1 ≤ k) (val : Euc[d] → ℝ)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    EqOn (assembleConformingLagrangeFE hmesh hface hk val : Euc[d] → ℝ)
      (localLagrangeInterp T k val) T.closedInterior := fun x hx ↦ by
  classical
  have hxΩ : x ∈ closure Ω := hmesh.closedInterior_subset_closure hT hx
  dsimp only [assembleConformingLagrangeFE]
  rw [toConformingScalarFE_apply_of_mem_closure hmesh _ hxΩ]
  dsimp only
  have hex : ∃ T' ∈ mesh, x ∈ T'.closedInterior := ⟨T, hT, hx⟩
  rw [dite_eq_left hex]
  refine eqOn_inter_of_eq_on_principalNodes hface hk hex.choose_spec.1 hT
    (localLagrangeInterp_mem _ k val) (localLagrangeInterp_mem _ k val) (fun α hα ↦ ?_)
    ⟨hex.choose_spec.2, hx⟩
  obtain ⟨β, hβ⟩ := exists_principalNode_eq_of_mem_inter hface hk hex.choose_spec.1 hT hα
  rw [localLagrangeInterp_apply_principalNode, ← hβ, localLagrangeInterp_apply_principalNode]

@[simp]
theorem assembleConformingLagrangeFE_apply_principalNode {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (hface : IsFaceToFaceMesh mesh) {k : ℕ} (hk : 1 ≤ k) (val : Euc[d] → ℝ)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) (α : MvPolynomial.PrincipalLattice d k) :
    assembleConformingLagrangeFE hmesh hface hk val (T.principalNode α) =
      val (T.principalNode α) := by
  rw [assembleConformingLagrangeFE_eqOn_cell hmesh hface hk val hT
    (T.principalNode_mem_closedInterior α), localLagrangeInterp_apply_principalNode]

theorem assembleConformingLagrangeFE_mem_zeroOnFacets [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (hface : IsFaceToFaceMesh mesh) {k : ℕ} (hk : 1 ≤ k)
    {Γ : Finset (MeshSimplex[d] × Fin (d + 1))} (hΓ : Γ ⊆ boundaryMeshFacets Ω mesh)
    (val : Euc[d] → ℝ)
    (hzero : ∀ p ∈ Γ, ∀ x ∈ simplexFace p.1 p.2, val x = 0) :
    assembleConformingLagrangeFE hmesh hface hk val ∈ zeroOnFacetsScalarSubmodule hmesh k Γ := by
  rw [mem_zeroOnFacetsScalarSubmodule_iff]
  intro p hp x hx
  have hp_mesh : p.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hΓ hp)).1
  have hcell := assembleConformingLagrangeFE_eqOn_cell hmesh hface hk val hp_mesh hx.1
  have hvanish := eqOn_simplexFace_zero_of_eq_on_principalNodes p.1 hk p.2
    (localLagrangeInterp_mem p.1 k val) fun α hα ↦ by
      rw [localLagrangeInterp_apply_principalNode]
      exact hzero p hp _ hα
  exact hcell.trans (hvanish hx)

/-- Pure Oswald nodal averaging operator `ℐ_{Os} : (MeshSimplex[d] → P_k) → ConformingScalarFE`
averaging local polynomial values over each node patch `nodePatch mesh s` without Dirichlet
boundary clamping. -/
def oswaldNodalAvg {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    {k : ℕ} (hk : 1 ≤ k) (P : MeshSimplex[d] → Module.polyFunSubmodule Euc[d] k) :
    ConformingScalarFE hmesh k :=
  assembleConformingLagrangeFE hmesh hface hk fun s ↦
    ((nodePatch mesh s).card : ℝ)⁻¹ * ∑ T ∈ nodePatch mesh s, (P T).1 s

/-- Dirichlet-clamped Oswald nodal averaging operator `ℐ_{Os}^{D}` replacing nodal averages on
`⋃ p ∈ Γ_D, simplexFace p.1 p.2` by the prescribed Dirichlet value `gD s`. -/
def oswaldDirichletAvg {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    {k : ℕ} (hk : 1 ≤ k) (Γ_D : Finset (MeshSimplex[d] × Fin (d + 1)))
    (P : MeshSimplex[d] → Module.polyFunSubmodule Euc[d] k) (gD : Euc[d] → ℝ) :
    ConformingScalarFE hmesh k :=
  @assembleConformingLagrangeFE d Ω mesh σ Q hmesh hface k hk fun s ↦
    @ite _ (∃ p ∈ Γ_D, s ∈ simplexFace p.1 p.2) (Classical.dec _) (gD s)
      (((nodePatch mesh s).card : ℝ)⁻¹ * ∑ T ∈ nodePatch mesh s, (P T).1 s)

/-- Exact reproduction of conforming finite elements under `oswaldNodalAvg`. -/
theorem oswaldNodalAvg_eq_self [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    {k : ℕ} (hk : 1 ≤ k) (q : ConformingScalarFE hmesh k)
    {P : MeshSimplex[d] → Module.polyFunSubmodule Euc[d] k}
    (hP : ∀ {T : MeshSimplex[d]}, T ∈ mesh → EqOn (P T).1 q T.closedInterior) :
    oswaldNodalAvg hmesh hface hk P = q := by
  ext x
  by_cases hxΩ : x ∈ closure Ω
  · rw [← hmesh.iUnion_closedInterior] at hxΩ
    obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp hxΩ
    have hq_rep : EqOn (q : Euc[d] → ℝ) (localPolyRep hT q.toSubmoduleLM : Euc[d] → ℝ)
        T.closedInterior := eqOn_localPolyRep hT q.toSubmoduleLM
    have hval : ∀ α : MvPolynomial.PrincipalLattice d k,
        oswaldNodalAvg hmesh hface hk P (T.principalNode α) = q (T.principalNode α) := fun α ↦ by
      dsimp only [oswaldNodalAvg]
      rw [assembleConformingLagrangeFE_apply_principalNode hmesh hface hk _ hT α]
      have hne : (nodePatch mesh (T.principalNode α)).Nonempty :=
        ⟨T, mem_nodePatch_iff.mpr ⟨hT, T.principalNode_mem_closedInterior α⟩⟩
      have hsum : ∑ T' ∈ nodePatch mesh (T.principalNode α), (P T').1 (T.principalNode α) =
          ∑ _ ∈ nodePatch mesh (T.principalNode α), q (T.principalNode α) := by
        refine Finset.sum_congr rfl fun T' hT' ↦ ?_
        obtain ⟨hT'm, hxT'⟩ := mem_nodePatch_iff.mp hT'
        exact hP hT'm hxT'
      rw [hsum, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hne.card_pos.ne'), one_mul]
    have hdiff : EqOn (oswaldNodalAvg hmesh hface hk P : Euc[d] → ℝ)
        (localPolyRep hT q.toSubmoduleLM : Euc[d] → ℝ) T.closedInterior := by
      intro y hy
      dsimp only [oswaldNodalAvg]
      rw [assembleConformingLagrangeFE_eqOn_cell hmesh hface hk _ hT hy]
      refine congrFun ?_ y
      refine (T.isUnisolvent_polyFunSubmodule_euclidean_principalNode k).eq_of_forall_apply_eq
        (localLagrangeInterp_mem T k _) (localPolyRep hT q.toSubmoduleLM).2 fun α ↦ ?_
      dsimp only [LinearMap.proj_apply]
      rw [localLagrangeInterp_apply_principalNode]
      have hval' := hval α
      dsimp only [oswaldNodalAvg] at hval'
      rw [assembleConformingLagrangeFE_apply_principalNode hmesh hface hk _ hT α] at hval'
      rw [hval', hq_rep (T.principalNode_mem_closedInterior α)]
    exact (hdiff hxT).trans (hq_rep hxT).symm
  · change (oswaldNodalAvg hmesh hface hk P) x = q x
    rw [(oswaldNodalAvg hmesh hface hk P).apply_eq_zero_of_notMem_closure hxΩ,
      q.apply_eq_zero_of_notMem_closure hxΩ]

end Assembly

/-! ### 3. Concrete Oswald Witness on `refTriangle2D` -/

section RefTriangleWitness

/-- On the singleton mesh `{refTriangle2D}`, `oswaldNodalAvg` reproduces every `P₁` conforming
element `q` when supplied with its cellwise polynomial representation. -/
theorem oswaldNodalAvg_singleton_refTriangle2D_repro
    (q : ConformingScalarFE (isConformingMesh_singleton refTriangle2D) 1)
    {P : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 →
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 1}
    (hP : EqOn (P refTriangle2D).1 q refTriangle2D.closedInterior) :
    oswaldNodalAvg (isConformingMesh_singleton refTriangle2D)
      (isFaceToFaceMesh_singleton refTriangle2D) le_rfl P = q :=
  oswaldNodalAvg_eq_self (isConformingMesh_singleton refTriangle2D)
    (isFaceToFaceMesh_singleton refTriangle2D) le_rfl q fun {T} hT ↦ by
      rw [Finset.mem_singleton.mp hT]; exact hP

end RefTriangleWitness

end FiniteElement

end
