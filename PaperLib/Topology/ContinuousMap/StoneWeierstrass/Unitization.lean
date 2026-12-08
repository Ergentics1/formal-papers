module

public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.OnePoint

import PaperLib.Topology.ContinuousMap.Cocompact.Density

/-!
# Point Separation, Separated Products, and Isometric One-Point Unitization on $C_0$

This module develops point separation, nowhere vanishing, common zero loci, separated products,
and the isometric one-point unitization dictionary for continuous maps vanishing at infinity
$C_0(X, E)$:

1. **Point separation, nowhere vanishing, common zero locus, and separated products**:
   Defines `SeparatesPoints`, `VanishesNowhere`, and `zeroLocus` for subsets of $C_0(X, E)$, and
   constructs the separated product $f \boxtimes g \in C_0(X \times Y, R)$ (`prodMul`) for
   arbitrary topological spaces $X, Y$ and any non-unital seminormed ring $R$.
2. **Isometric one-point embedding and $\mathrm{C}^*$-unitization isomorphism**:
   On an $R_1$ topological space $X$, extending $f \in C_0(X, E)$ by $0$ at $\infty \in X^+$ gives
   a linear isometry $C_0(X, E) \hookrightarrow C(X^+, E)$ onto the closed hyperplane
   $\{g \in C(X^+, E) : g(\infty) = 0\}$, with continuous linear retraction
   $g \mapsto (x \mapsto g(x) - g(\infty))$ of operator norm at most $2$. When $X$ is locally
   compact Hausdorff and $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the canonical unital
   $\star$-algebra equivalence
   $\widetilde{C_0}(X, \mathbb{K}) \simeq_{\star\text{-alg}} C(X^+, \mathbb{K})$ is isometric with
   respect to the canonical $\mathrm{C}^*$-unitization norm.

## Main declarations

- `ZeroAtInftyContinuousMap.SeparatesPoints`, `ZeroAtInftyContinuousMap.VanishesNowhere`,
  `ZeroAtInftyContinuousMap.zeroLocus`, `ZeroAtInftyContinuousMap.prodMul`
- `ZeroAtInftyContinuousMap.isClosed_range_toOnePoint`,
  `ZeroAtInftyContinuousMap.toOnePointLinearIsometry`
- `ContinuousMap.toZeroAtInfty_toOnePoint`, `ContinuousMap.norm_toZeroAtInfty_le`,
  `ContinuousMap.toZeroAtInftyCLM`, `ContinuousMap.opNorm_toZeroAtInftyCLM_le`
- `ZeroAtInftyContinuousMap.norm_unitizationEquiv`,
  `ZeroAtInftyContinuousMap.norm_unitizationStarAlgEquiv`,
  `ZeroAtInftyContinuousMap.unitizationLinearIsometryEquiv`
-/

@[expose] public section

open Filter OnePoint Set
open scoped Topology ZeroAtInfty

/-! ### Point separation, nowhere vanishing, common zero locus, and separated products -/

namespace ZeroAtInftyContinuousMap

section SeparationAndZeroLocus

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [Zero E]

/-- A subset `S` of `C₀(X, E)` separates points of `X` if for every pair of distinct points
`x ≠ y` in `X`, there exists `f ∈ S` such that `f x ≠ f y`. -/
def SeparatesPoints (S : Set C₀(X, E)) : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → ∃ f ∈ S, f x ≠ f y

/-- Unfolding characterization of `SeparatesPoints S`. -/
@[grind =]
theorem separatesPoints_iff {S : Set C₀(X, E)} :
    SeparatesPoints S ↔ ∀ ⦃x y : X⦄, x ≠ y → ∃ f ∈ S, f x ≠ f y :=
  Iff.rfl

/-- `SeparatesPoints S` is equivalent to `Set.SeparatesPoints` for the image of `S` in `X → E`. -/
theorem separatesPoints_iff_image {S : Set C₀(X, E)} :
    SeparatesPoints S ↔ Set.SeparatesPoints ((⇑) '' S) := by
  simp [Set.SeparatesPoints, separatesPoints_iff]

/-- Point separation is monotone with respect to subset inclusion in `C₀(X, E)`. -/
theorem SeparatesPoints.mono {S T : Set C₀(X, E)} (hST : S ⊆ T) (hS : SeparatesPoints S) :
    SeparatesPoints T :=
  fun _ _ hxy ↦ let ⟨f, hf, hne⟩ := hS hxy; ⟨f, hST hf, hne⟩

/-- A subset `S` of `C₀(X, E)` vanishes nowhere on `X` if for every point `x : X`, there exists
`f ∈ S` such that `f x ≠ 0`. -/
def VanishesNowhere (S : Set C₀(X, E)) : Prop :=
  ∀ x : X, ∃ f ∈ S, f x ≠ 0

/-- Unfolding characterization of `VanishesNowhere S`. -/
@[grind =]
theorem vanishesNowhere_iff {S : Set C₀(X, E)} :
    VanishesNowhere S ↔ ∀ x : X, ∃ f ∈ S, f x ≠ 0 :=
  Iff.rfl

/-- Nowhere vanishing is monotone with respect to subset inclusion in `C₀(X, E)`. -/
theorem VanishesNowhere.mono {S T : Set C₀(X, E)} (hST : S ⊆ T) (hS : VanishesNowhere S) :
    VanishesNowhere T :=
  fun x ↦ let ⟨f, hf, hfx⟩ := hS x; ⟨f, hST hf, hfx⟩

/-- The common zero locus `{x : X | ∀ f ∈ S, f x = 0}` of a family `S ⊆ C₀(X, E)`. -/
def zeroLocus (S : Set C₀(X, E)) : Set X :=
  {x : X | ∀ f ∈ S, f x = 0}

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.zeroLocus`. -/
lemma zeroLocus_def (S : Set C₀(X, E)) :
    zeroLocus S = {x : X | ∀ f ∈ S, f x = 0} :=
  rfl

/-- Membership characterization for the common zero locus `zeroLocus S`. -/
@[simp, grind =]
theorem mem_zeroLocus {S : Set C₀(X, E)} {x : X} :
    x ∈ zeroLocus S ↔ ∀ f ∈ S, f x = 0 :=
  Iff.rfl

/-- When the target space `E` is `T₁`, the common zero locus `zeroLocus S` is closed in `X`. -/
theorem isClosed_zeroLocus [T1Space E] (S : Set C₀(X, E)) :
    IsClosed (zeroLocus S) := by
  have h_eq : zeroLocus S = ⋂ f ∈ S, (f : X → E) ⁻¹' {0} := by
    ext x
    simp
  rw [h_eq]
  exact isClosed_biInter fun f _ ↦ isClosed_singleton.preimage (map_continuous f)

/-- The common zero locus `zeroLocus S` is empty if and only if `S` vanishes nowhere on `X`. -/
theorem zeroLocus_eq_empty_iff {S : Set C₀(X, E)} :
    zeroLocus S = ∅ ↔ VanishesNowhere S := by
  simp [Set.eq_empty_iff_forall_notMem, vanishesNowhere_iff]

/-- Taking the common zero locus reverses inclusions (`Antitone zeroLocus`). -/
theorem zeroLocus_antitone : Antitone (zeroLocus (X := X) (E := E)) :=
  fun _ _ hST _ hx f hf ↦ hx f (hST hf)

end SeparationAndZeroLocus

section ProdMul

section NonUnitalSeminormedRing

variable {X Y R : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NonUnitalSeminormedRing R]

private lemma tendsto_prodMul_cocompact (f : C₀(X, R)) (g : C₀(Y, R)) :
    Tendsto (fun p : X × Y ↦ f p.1 * g p.2) (cocompact (X × Y)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := max ‖f‖ ‖g‖ + 1
  have hM_pos : 0 < M := lt_of_le_of_lt (le_max_of_le_left (norm_nonneg f)) (lt_add_one _)
  have hεM : 0 < ε / M := div_pos hε hM_pos
  obtain ⟨K, hK, hKf⟩ := mem_cocompact.mp (zero_at_infty f (Metric.ball_mem_nhds 0 hεM))
  obtain ⟨L, hL, hLg⟩ := mem_cocompact.mp (zero_at_infty g (Metric.ball_mem_nhds 0 hεM))
  refine mem_cocompact.mpr ⟨K ×ˢ L, hK.prod hL, fun p hp ↦ ?_⟩
  change dist (f p.1 * g p.2) 0 < ε
  rw [dist_zero_right]
  have hmax_lt : max ‖f‖ ‖g‖ < M := lt_add_one (max ‖f‖ ‖g‖)
  by_cases hx : p.1 ∈ K
  · have hy : p.2 ∉ L := fun hyL ↦ hp ⟨hx, hyL⟩
    have hgy : ‖g p.2‖ < ε / M := by
      simpa only [mem_preimage, Metric.mem_ball, dist_zero_right] using hLg hy
    have hfx : ‖f p.1‖ ≤ max ‖f‖ ‖g‖ := (norm_coe_le_norm f p.1).trans (le_max_left ‖f‖ ‖g‖)
    calc
      ‖f p.1 * g p.2‖ ≤ ‖f p.1‖ * ‖g p.2‖ := norm_mul_le (f p.1) (g p.2)
      _ ≤ max ‖f‖ ‖g‖ * (ε / M) :=
        mul_le_mul hfx hgy.le (norm_nonneg _) (le_max_of_le_left (norm_nonneg f))
      _ < M * (ε / M) := mul_lt_mul_of_pos_right hmax_lt hεM
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  · have hfx : ‖f p.1‖ < ε / M := by
      simpa only [mem_preimage, Metric.mem_ball, dist_zero_right] using hKf hx
    have hgy : ‖g p.2‖ ≤ max ‖f‖ ‖g‖ := (norm_coe_le_norm g p.2).trans (le_max_right ‖f‖ ‖g‖)
    calc
      ‖f p.1 * g p.2‖ ≤ ‖f p.1‖ * ‖g p.2‖ := norm_mul_le (f p.1) (g p.2)
      _ ≤ (ε / M) * max ‖f‖ ‖g‖ :=
        mul_le_mul hfx.le hgy (norm_nonneg _) hεM.le
      _ < (ε / M) * M := mul_lt_mul_of_pos_left hmax_lt hεM
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- The separated product `f boxtimes g : C₀(X × Y, R)` sending `(x, y)` to `f x * g y`. -/
def prodMul (f : C₀(X, R)) (g : C₀(Y, R)) : C₀(X × Y, R) where
  toFun p := f p.1 * g p.2
  continuous_toFun :=
    ((map_continuous f).comp continuous_fst).mul ((map_continuous g).comp continuous_snd)
  zero_at_infty' := by exact tendsto_prodMul_cocompact f g

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.prodMul`. -/
lemma prodMul_def (f : C₀(X, R)) (g : C₀(Y, R)) :
    (prodMul f g : X × Y → R) = fun p ↦ f p.1 * g p.2 :=
  rfl

/-- Pointwise evaluation of the separated product `prodMul f g`. -/
@[simp, grind =]
theorem prodMul_apply (f : C₀(X, R)) (g : C₀(Y, R)) (p : X × Y) :
    prodMul f g p = f p.1 * g p.2 :=
  rfl

/-- The supremum norm of `prodMul f g` is at most `‖f‖ * ‖g‖`. -/
theorem norm_prodMul_le (f : C₀(X, R)) (g : C₀(Y, R)) :
    ‖prodMul f g‖ ≤ ‖f‖ * ‖g‖ :=
  (norm_le (mul_nonneg (norm_nonneg f) (norm_nonneg g))).mpr fun p ↦
    (norm_mul_le (f p.1) (g p.2)).trans
      (mul_le_mul (norm_coe_le_norm f p.1) (norm_coe_le_norm g p.2) (norm_nonneg _) (norm_nonneg f))

/-- Separated product with `0` on the left vanishes. -/
@[simp]
theorem prodMul_zero_left (g : C₀(Y, R)) : prodMul (0 : C₀(X, R)) g = 0 := by
  ext p
  simp

/-- Separated product with `0` on the right vanishes. -/
@[simp]
theorem prodMul_zero_right (f : C₀(X, R)) : prodMul f (0 : C₀(Y, R)) = 0 := by
  ext p
  simp

/-- Left additivity of `prodMul`. -/
theorem prodMul_add_left (f₁ f₂ : C₀(X, R)) (g : C₀(Y, R)) :
    prodMul (f₁ + f₂) g = prodMul f₁ g + prodMul f₂ g := by
  ext p
  exact add_mul (f₁ p.1) (f₂ p.1) (g p.2)

/-- Right additivity of `prodMul`. -/
theorem prodMul_add_right (f : C₀(X, R)) (g₁ g₂ : C₀(Y, R)) :
    prodMul f (g₁ + g₂) = prodMul f g₁ + prodMul f g₂ := by
  ext p
  exact mul_add (f p.1) (g₁ p.2) (g₂ p.2)

/-- Compatibility of `prodMul` with scalar multiplication in the left factor. -/
theorem prodMul_smul_left {S : Type*} [SMulZeroClass S R] [ContinuousConstSMul S R]
    [IsScalarTower S R R] (c : S) (f : C₀(X, R)) (g : C₀(Y, R)) :
    prodMul (c • f) g = c • prodMul f g := by
  ext p
  exact smul_mul_assoc c (f p.1) (g p.2)

/-- Compatibility of `prodMul` with scalar multiplication in the right factor. -/
theorem prodMul_smul_right {S : Type*} [SMulZeroClass S R] [ContinuousConstSMul S R]
    [SMulCommClass S R R] (c : S) (f : C₀(X, R)) (g : C₀(Y, R)) :
    prodMul f (c • g) = c • prodMul f g := by
  ext p
  exact mul_smul_comm c (f p.1) (g p.2)

end NonUnitalSeminormedRing

section NonUnitalSeminormedCommRing

variable {X Y R : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NonUnitalSeminormedCommRing R]

/-- Multiplicativity of `prodMul` with respect to pointwise multiplication over a commutative
non-unital seminormed ring. -/
theorem prodMul_mul (f₁ f₂ : C₀(X, R)) (g₁ g₂ : C₀(Y, R)) :
    prodMul f₁ g₁ * prodMul f₂ g₂ = prodMul (f₁ * f₂) (g₁ * g₂) := by
  ext p
  exact mul_mul_mul_comm (f₁ p.1) (g₁ p.2) (f₂ p.1) (g₂ p.2)

/-- Compatibility of `prodMul` with pointwise involution over a commutative star ring. -/
theorem star_prodMul [StarRing R] [ContinuousStar R] (f : C₀(X, R)) (g : C₀(Y, R)) :
    star (prodMul f g) = prodMul (star f) (star g) := by
  ext p
  change star (f p.1 * g p.2) = star (f p.1) * star (g p.2)
  rw [star_mul, mul_comm]

end NonUnitalSeminormedCommRing

end ProdMul

end ZeroAtInftyContinuousMap

/-! ### Isometric one-point embedding and `C*`-unitization isomorphism -/

namespace ZeroAtInftyContinuousMap

section OnePointEmbedding

variable {X : Type*} [TopologicalSpace X] [R1Space X]

section Topological

variable {E : Type*} [TopologicalSpace E] [Zero E]

/-- When `E` is `T₁`, the range of `toOnePoint : C₀(X, E) → C(OnePoint X, E)` is closed. -/
theorem isClosed_range_toOnePoint [T1Space E] :
    IsClosed (Set.range (toOnePoint : C₀(X, E) → C(OnePoint X, E))) := by
  rw [range_toOnePoint]
  exact isClosed_singleton.preimage (continuous_eval_const ∞)

end Topological

variable (X) in
/-- One-point extension by zero `C₀(X, E) →ₗᵢ[𝕜] C(OnePoint X, E)` bundled as a `𝕜`-linear
isometry. -/
noncomputable def toOnePointLinearIsometry (𝕜 E : Type*)
    [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    C₀(X, E) →ₗᵢ[𝕜] C(OnePoint X, E) where
  toLinearMap := toOnePointLinearMap X E 𝕜
  norm_map' := norm_toOnePoint

variable (X) in
/-- Definitional unfolding of `ZeroAtInftyContinuousMap.toOnePointLinearIsometry`. -/
lemma toOnePointLinearIsometry_def (𝕜 E : Type*)
    [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    toOnePointLinearIsometry X 𝕜 E = ⟨toOnePointLinearMap X E 𝕜, norm_toOnePoint⟩ :=
  rfl

variable (X) in
/-- Pointwise application of `toOnePointLinearIsometry X 𝕜 E` equals `f.toOnePoint`. -/
@[simp, grind =]
theorem toOnePointLinearIsometry_apply (𝕜 E : Type*)
    [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (f : C₀(X, E)) :
    toOnePointLinearIsometry X 𝕜 E f = f.toOnePoint :=
  rfl

end OnePointEmbedding

end ZeroAtInftyContinuousMap

namespace ContinuousMap

section OnePointRetraction

variable {X : Type*} [TopologicalSpace X] [R1Space X]

/-- Restricting `f.toOnePoint` back to `X` and subtracting its value at `∞` recovers `f`. -/
@[simp, grind =]
theorem toZeroAtInfty_toOnePoint {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] (f : C₀(X, E)) :
    f.toOnePoint.toZeroAtInfty = f := by
  ext x
  simp

/-- Subtracting the value at `∞` maps `C(OnePoint X, E)` into `C₀(X, E)` with norm bound `2`. -/
theorem norm_toZeroAtInfty_le {E : Type*} [SeminormedAddCommGroup E] (g : C(OnePoint X, E)) :
    ‖g.toZeroAtInfty‖ ≤ 2 * ‖g‖ := by
  refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun x ↦ ?_
  calc
    ‖g.toZeroAtInfty x‖ = ‖g x - g ∞‖ := rfl
    _ ≤ ‖g x‖ + ‖g ∞‖ := norm_sub_le (g x) (g ∞)
    _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm x) (g.norm_coe_le_norm ∞)
    _ = 2 * ‖g‖ := (two_mul ‖g‖).symm

variable (X) in
/-- Continuous `𝕜`-linear retraction `C(OnePoint X, E) →L[𝕜] C₀(X, E)` given by
`g ↦ (x ↦ g x - g ∞)`. -/
noncomputable def toZeroAtInftyCLM (𝕜 E : Type*)
    [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    C(OnePoint X, E) →L[𝕜] C₀(X, E) :=
  (toZeroAtInftyLinearMap X E 𝕜).mkContinuous 2 norm_toZeroAtInfty_le

variable (X) in
/-- Definitional unfolding of `ContinuousMap.toZeroAtInftyCLM`. -/
lemma toZeroAtInftyCLM_def (𝕜 E : Type*)
    [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    toZeroAtInftyCLM X 𝕜 E =
      (toZeroAtInftyLinearMap X E 𝕜).mkContinuous 2 norm_toZeroAtInfty_le :=
  rfl

variable (X) in
/-- Application of `toZeroAtInftyCLM X 𝕜 E` equals `g.toZeroAtInfty`. -/
@[simp, grind =]
theorem toZeroAtInftyCLM_apply (𝕜 E : Type*)
    [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (g : C(OnePoint X, E)) :
    toZeroAtInftyCLM X 𝕜 E g = g.toZeroAtInfty :=
  rfl

variable (X) in
/-- The operator norm of `toZeroAtInftyCLM X 𝕜 E` is at most `2`. -/
theorem opNorm_toZeroAtInftyCLM_le (𝕜 E : Type*)
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    ‖toZeroAtInftyCLM X 𝕜 E‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two norm_toZeroAtInfty_le

end OnePointRetraction

end ContinuousMap

namespace ZeroAtInftyContinuousMap

section UnitizationIsometry

variable {X 𝕜 : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [RCLike 𝕜]

/-- On a locally compact Hausdorff space `X` over `RCLike 𝕜`, the canonical unitization equivalence
`Unitization 𝕜 C₀(X, 𝕜) ≃ C(OnePoint X, 𝕜)` preserves the canonical `C*`-unitization norm. -/
@[simp, grind =]
theorem norm_unitizationEquiv (z : Unitization 𝕜 C₀(X, 𝕜)) :
    ‖unitizationEquiv X 𝕜 z‖ = ‖z‖ := by
  let L : C₀(X, 𝕜) →L[𝕜] C₀(X, 𝕜) :=
    z.fst • (1 : C₀(X, 𝕜) →L[𝕜] C₀(X, 𝕜)) + ContinuousLinearMap.mul 𝕜 C₀(X, 𝕜) z.snd
  have hnorm_z : ‖z‖ = ‖z.fst‖ ⊔ ‖L‖ := by
    rw [Unitization.norm_eq_sup, Algebra.algebraMap_eq_smul_one]
  have hL_apply : ∀ (h : C₀(X, 𝕜)) (x : X), L h x = unitizationEquiv X 𝕜 z x * h x := by
    intro h x
    simp only [L, _root_.add_apply, _root_.smul_apply,
      one_apply_eq_self, ContinuousLinearMap.mul_apply',
      unitizationEquiv_apply_coe]
    change z.fst • h x + z.snd x * h x = (z.fst + z.snd x) * h x
    rw [smul_eq_mul, add_mul]
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (norm_nonneg z)).mpr fun p ↦ ?_
    induction p using OnePoint.rec with
    | infty =>
      rw [unitizationEquiv_apply_infty, hnorm_z]
      exact le_sup_left
    | coe x =>
      obtain ⟨u, hux, hu_norm⟩ := exists_apply_eq_one (𝕜 := 𝕜) x
      have hLu : L u x = unitizationEquiv X 𝕜 z x := by
        rw [hL_apply u x, hux, mul_one]
      calc
        ‖unitizationEquiv X 𝕜 z x‖ = ‖L u x‖ := by rw [hLu]
        _ ≤ ‖L u‖ := norm_coe_le_norm (L u) x
        _ ≤ ‖L‖ * ‖u‖ := L.le_opNorm u
        _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg L)
        _ = ‖L‖ := mul_one ‖L‖
        _ ≤ ‖z‖ := by
          rw [hnorm_z]
          exact le_sup_right
  · rw [hnorm_z]
    refine sup_le ?_ ?_
    · rw [← unitizationEquiv_apply_infty (X := X) (R := 𝕜) z]
      exact (unitizationEquiv X 𝕜 z).norm_coe_le_norm ∞
    · refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg (unitizationEquiv X 𝕜 z)) fun h ↦ ?_
      refine (norm_le (by positivity)).mpr fun x ↦ ?_
      rw [hL_apply h x, norm_mul]
      exact mul_le_mul ((unitizationEquiv X 𝕜 z).norm_coe_le_norm x) (norm_coe_le_norm h x)
        (norm_nonneg (h x)) (norm_nonneg (unitizationEquiv X 𝕜 z))

/-- The canonical unital `⋆`-algebra equivalence `Unitization 𝕜 C₀(X, 𝕜) ≃⋆ₐ[𝕜] C(OnePoint X, 𝕜)`
is isometric with respect to the canonical `C*`-unitization norm. -/
@[grind =]
theorem norm_unitizationStarAlgEquiv (z : Unitization 𝕜 C₀(X, 𝕜)) :
    ‖unitizationStarAlgEquiv X 𝕜 𝕜 z‖ = ‖z‖ :=
  norm_unitizationEquiv z

variable (X 𝕜) in
/-- Canonical `𝕜`-linear isometric equivalence `Unitization 𝕜 C₀(X, 𝕜) ≃ₗᵢ[𝕜] C(OnePoint X, 𝕜)`
on a locally compact Hausdorff space `X` over `RCLike 𝕜`. -/
noncomputable def unitizationLinearIsometryEquiv :
    Unitization 𝕜 C₀(X, 𝕜) ≃ₗᵢ[𝕜] C(OnePoint X, 𝕜) where
  toLinearEquiv := unitizationLinearEquiv X 𝕜 𝕜
  norm_map' := norm_unitizationEquiv

variable (X 𝕜) in
/-- Definitional unfolding of `ZeroAtInftyContinuousMap.unitizationLinearIsometryEquiv`. -/
lemma unitizationLinearIsometryEquiv_def :
    unitizationLinearIsometryEquiv X 𝕜 =
      ⟨unitizationLinearEquiv X 𝕜 𝕜, norm_unitizationEquiv⟩ :=
  rfl

variable (X 𝕜) in
/-- Forward evaluation of `ZeroAtInftyContinuousMap.unitizationLinearIsometryEquiv`. -/
@[simp, grind =]
theorem unitizationLinearIsometryEquiv_apply (z : Unitization 𝕜 C₀(X, 𝕜)) :
    unitizationLinearIsometryEquiv X 𝕜 z = unitizationEquiv X 𝕜 z :=
  rfl

variable (X 𝕜) in
/-- Inverse evaluation of `ZeroAtInftyContinuousMap.unitizationLinearIsometryEquiv`. -/
@[simp, grind =]
theorem unitizationLinearIsometryEquiv_symm_apply (g : C(OnePoint X, 𝕜)) :
    (unitizationLinearIsometryEquiv X 𝕜).symm g = (unitizationEquiv X 𝕜).symm g :=
  rfl

end UnitizationIsometry

end ZeroAtInftyContinuousMap
