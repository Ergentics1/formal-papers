module

public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.Combinatorics.AssociationScheme.ThetaHierarchy
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.SemidefiniteCone
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Vector Chromatic Numbers and Conic Duality with Lovász $\vartheta$ and Schrijver $\vartheta'$

This module develops Karger, Motwani, and Sudan's vector chromatic number $\chi_{\mathrm{vec}}(G)$
and strict vector chromatic number $\chi_{\mathrm{svec}}(G)$ for simple graphs under standard Lean
axioms, together with Gram-matrix dimension reduction, compactness attainment, and exact
semidefinite conic duality with the Lovász $\vartheta$-function and Schrijver's $\vartheta'$-number:

1. **Vector colorings and dimension reduction**: Unit-vector colorings and strict unit-vector
   colorings in `EuclideanSpace ℝ (Fin d)` and in arbitrary real inner product spaces `E`, with
   Gram-matrix positive-semidefinite factorization reducing arbitrary real Hilbert-space colorings
   of a finite graph `G` to dimension `Fintype.card V`.
2. **Vector chromatic numbers and compactness attainment**: Feasibility of
   `max 2 (Fintype.card V : ℝ)` via centered regular-simplex Gram matrices, lower bound `2`,
   subgraph monotonicity, and attainment of both `G.vectorChromaticNumber` and
   `G.strictVectorChromaticNumber` on the compact product of unit spheres in
   `EuclideanSpace ℝ (Fin (Fintype.card V))`.
3. **Karger–Motwani–Sudan conic duality**: Weak and strong semidefinite duality via Slater's
   condition on `ProperCone.psdCone`, proving
   `G.strictVectorChromaticNumber = max 2 (lovaszTheta Gᶜ)` and
   `G.vectorChromaticNumber = max 2 Gᶜ.schrijverTheta` on nonempty finite graphs, hence
   `G.strictVectorChromaticNumber = lovaszTheta Gᶜ` and
   `G.vectorChromaticNumber = Gᶜ.schrijverTheta` whenever `G ≠ ⊥`.
4. **Concrete finite witnesses**: Exact evaluations on `⊥` and `⊤` over `Fin 2` and `Fin 3`.

## Main declarations

* `SimpleGraph.IsVectorColoring`, `SimpleGraph.IsStrictVectorColoring`,
  `SimpleGraph.IsInnerVectorColoring`, `SimpleGraph.IsStrictInnerVectorColoring`: unit-vector and
  strict unit-vector colorings in `EuclideanSpace ℝ (Fin d)` and general real inner product spaces.
* `SimpleGraph.exists_euclidean_fin_card_inner_eq`,
  `SimpleGraph.exists_isVectorColoring_iff_fin_card`,
  `SimpleGraph.exists_isStrictVectorColoring_iff_fin_card`,
  `SimpleGraph.exists_isInnerVectorColoring_iff_fin_card`,
  `SimpleGraph.exists_isStrictInnerVectorColoring_iff_fin_card`: isometric Gram reduction to
  `EuclideanSpace ℝ (Fin (Fintype.card V))`.
* `SimpleGraph.vectorChromaticNumber`, `SimpleGraph.strictVectorChromaticNumber`,
  `SimpleGraph.two_le_vectorChromaticNumber`, `SimpleGraph.two_le_strictVectorChromaticNumber`,
  `SimpleGraph.vectorChromaticNumber_le_strictVectorChromaticNumber`,
  `SimpleGraph.exists_isVectorColoring_vectorChromaticNumber`,
  `SimpleGraph.exists_isStrictVectorColoring_strictVectorChromaticNumber`: definitions, bounds, and
  compactness attainment.
* `SimpleGraph.strictVectorChromaticNumber_eq_max_lovaszTheta_compl`,
  `SimpleGraph.strictVectorChromaticNumber_compl_eq_max_lovaszTheta`,
  `SimpleGraph.strictVectorChromaticNumber_eq_lovaszTheta_compl`,
  `SimpleGraph.strictVectorChromaticNumber_compl_eq_lovaszTheta`,
  `SimpleGraph.exists_isStrictVectorColoring_lovaszTheta_compl`,
  `SimpleGraph.vectorChromaticNumber_le_lovaszTheta_compl`,
  `SimpleGraph.vectorChromaticNumber_eq_max_schrijverTheta_compl`,
  `SimpleGraph.vectorChromaticNumber_eq_schrijverTheta_compl`: Karger–Motwani–Sudan conic duality.
-/

public section

open scoped Finset InnerProductSpace Matrix

namespace SimpleGraph

open PaperLib.SimpleGraph (lovaszTheta)

private lemma norm_eq_of_inner_self_eq {E F : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] {a : E} {b : F}
    (h : ⟪a, a⟫_ℝ = ⟪b, b⟫_ℝ) : ‖a‖ = ‖b‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h]

/-! ### Vector colorings and strict vector colorings -/

section VectorColoringDefs

variable {V : Type*}

/-- A *vector `κ`-coloring* of a simple graph `G` in `EuclideanSpace ℝ (Fin d)` assigns a unit
vector `x v` to every vertex `v` so that `⟪x u, x v⟫_ℝ ≤ -1 / (κ - 1)` whenever `G.Adj u v`. -/
def IsVectorColoring (G : SimpleGraph V) (κ : ℝ) {d : ℕ}
    (x : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ v, ‖x v‖ = 1) ∧ ∀ u v, G.Adj u v → ⟪x u, x v⟫_ℝ ≤ -1 / (κ - 1)

theorem isVectorColoring_def (G : SimpleGraph V) (κ : ℝ) {d : ℕ}
    (x : V → EuclideanSpace ℝ (Fin d)) :
    G.IsVectorColoring κ x =
      ((∀ v, ‖x v‖ = 1) ∧ ∀ u v, G.Adj u v → ⟪x u, x v⟫_ℝ ≤ -1 / (κ - 1)) := by rfl

@[simp, grind =]
theorem isVectorColoring_iff {G : SimpleGraph V} {κ : ℝ} {d : ℕ}
    {x : V → EuclideanSpace ℝ (Fin d)} :
    G.IsVectorColoring κ x ↔
      (∀ v, ‖x v‖ = 1) ∧ ∀ u v, G.Adj u v → ⟪x u, x v⟫_ℝ ≤ -1 / (κ - 1) := by rfl

/-- A *strict vector `κ`-coloring* of a simple graph `G` in `EuclideanSpace ℝ (Fin d)` assigns a
unit vector `x v` to every vertex `v` so that `⟪x u, x v⟫_ℝ = -1 / (κ - 1)` whenever
`G.Adj u v`. -/
def IsStrictVectorColoring (G : SimpleGraph V) (κ : ℝ) {d : ℕ}
    (x : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ v, ‖x v‖ = 1) ∧ ∀ u v, G.Adj u v → ⟪x u, x v⟫_ℝ = -1 / (κ - 1)

theorem isStrictVectorColoring_def (G : SimpleGraph V) (κ : ℝ) {d : ℕ}
    (x : V → EuclideanSpace ℝ (Fin d)) :
    G.IsStrictVectorColoring κ x =
      ((∀ v, ‖x v‖ = 1) ∧ ∀ u v, G.Adj u v → ⟪x u, x v⟫_ℝ = -1 / (κ - 1)) := by rfl

@[simp, grind =]
theorem isStrictVectorColoring_iff {G : SimpleGraph V} {κ : ℝ} {d : ℕ}
    {x : V → EuclideanSpace ℝ (Fin d)} :
    G.IsStrictVectorColoring κ x ↔
      (∀ v, ‖x v‖ = 1) ∧ ∀ u v, G.Adj u v → ⟪x u, x v⟫_ℝ = -1 / (κ - 1) := by rfl

/-- A *vector `κ`-coloring* of `G` in an arbitrary real inner product space `E` assigns unit
vectors `x : V → E` satisfying `⟪x u, x v⟫_ℝ ≤ -1 / (κ - 1)` on edges of `G`. -/
def IsInnerVectorColoring (G : SimpleGraph V) (κ : ℝ) {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (x : V → E) : Prop :=
  (∀ v, ‖x v‖ = 1) ∧ ∀ u v, G.Adj u v → ⟪x u, x v⟫_ℝ ≤ -1 / (κ - 1)

theorem isInnerVectorColoring_def (G : SimpleGraph V) (κ : ℝ) {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (x : V → E) :
    G.IsInnerVectorColoring κ x =
      ((∀ v, ‖x v‖ = 1) ∧ ∀ u v, G.Adj u v → ⟪x u, x v⟫_ℝ ≤ -1 / (κ - 1)) := by rfl

@[simp, grind =]
theorem isInnerVectorColoring_iff {G : SimpleGraph V} {κ : ℝ} {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : V → E} :
    G.IsInnerVectorColoring κ x ↔
      (∀ v, ‖x v‖ = 1) ∧ ∀ u v, G.Adj u v → ⟪x u, x v⟫_ℝ ≤ -1 / (κ - 1) := by rfl

/-- A *strict vector `κ`-coloring* of `G` in an arbitrary real inner product space `E` assigns unit
vectors `x : V → E` satisfying `⟪x u, x v⟫_ℝ = -1 / (κ - 1)` on edges of `G`. -/
def IsStrictInnerVectorColoring (G : SimpleGraph V) (κ : ℝ) {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (x : V → E) : Prop :=
  (∀ v, ‖x v‖ = 1) ∧ ∀ u v, G.Adj u v → ⟪x u, x v⟫_ℝ = -1 / (κ - 1)

theorem isStrictInnerVectorColoring_def (G : SimpleGraph V) (κ : ℝ) {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (x : V → E) :
    G.IsStrictInnerVectorColoring κ x =
      ((∀ v, ‖x v‖ = 1) ∧ ∀ u v, G.Adj u v → ⟪x u, x v⟫_ℝ = -1 / (κ - 1)) := by rfl

@[simp, grind =]
theorem isStrictInnerVectorColoring_iff {G : SimpleGraph V} {κ : ℝ} {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : V → E} :
    G.IsStrictInnerVectorColoring κ x ↔
      (∀ v, ‖x v‖ = 1) ∧ ∀ u v, G.Adj u v → ⟪x u, x v⟫_ℝ = -1 / (κ - 1) := by rfl

/-- Every strict vector `κ`-coloring in `EuclideanSpace ℝ (Fin d)` is a vector `κ`-coloring. -/
theorem IsStrictVectorColoring.isVectorColoring {G : SimpleGraph V} {κ : ℝ} {d : ℕ}
    {x : V → EuclideanSpace ℝ (Fin d)} (h : G.IsStrictVectorColoring κ x) :
    G.IsVectorColoring κ x := by
  rw [isStrictVectorColoring_iff] at h
  exact isVectorColoring_iff.mpr ⟨h.1, fun u v huv ↦ (h.2 u v huv).le⟩

/-- Every strict vector `κ`-coloring in a real inner product space is a vector `κ`-coloring. -/
theorem IsStrictInnerVectorColoring.isInnerVectorColoring {G : SimpleGraph V} {κ : ℝ}
    {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : V → E}
    (h : G.IsStrictInnerVectorColoring κ x) : G.IsInnerVectorColoring κ x := by
  rw [isStrictInnerVectorColoring_iff] at h
  exact isInnerVectorColoring_iff.mpr ⟨h.1, fun u v huv ↦ (h.2 u v huv).le⟩

/-- Viewing a `EuclideanSpace ℝ (Fin d)` vector coloring as a Hilbert-space vector coloring. -/
theorem IsVectorColoring.isInnerVectorColoring {G : SimpleGraph V} {κ : ℝ} {d : ℕ}
    {x : V → EuclideanSpace ℝ (Fin d)} (h : G.IsVectorColoring κ x) :
    G.IsInnerVectorColoring κ x := by simpa using h

/-- Viewing a `EuclideanSpace ℝ (Fin d)` strict vector coloring as a Hilbert-space strict vector
coloring. -/
theorem IsStrictVectorColoring.isStrictInnerVectorColoring {G : SimpleGraph V} {κ : ℝ} {d : ℕ}
    {x : V → EuclideanSpace ℝ (Fin d)} (h : G.IsStrictVectorColoring κ x) :
    G.IsStrictInnerVectorColoring κ x := by simpa using h

private lemma neg_one_div_sub_one_mono {κ₁ κ₂ : ℝ} (h₁ : 1 < κ₁) (hle : κ₁ ≤ κ₂) :
    -1 / (κ₁ - 1) ≤ -1 / (κ₂ - 1) := by
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact one_div_le_one_div_of_le (sub_pos.mpr h₁) (sub_le_sub_right hle 1)

/-- Monotonicity of `IsInnerVectorColoring` in the parameter `κ > 1`. -/
theorem IsInnerVectorColoring.mono {G : SimpleGraph V} {κ₁ κ₂ : ℝ} {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : V → E}
    (h₁ : 1 < κ₁) (hle : κ₁ ≤ κ₂) (hx : G.IsInnerVectorColoring κ₁ x) :
    G.IsInnerVectorColoring κ₂ x := by
  rw [isInnerVectorColoring_iff] at hx ⊢
  exact ⟨hx.1, fun u v huv ↦ (hx.2 u v huv).trans (neg_one_div_sub_one_mono h₁ hle)⟩

/-- Monotonicity of `IsVectorColoring` in the parameter `κ > 1`. -/
theorem IsVectorColoring.mono {G : SimpleGraph V} {κ₁ κ₂ : ℝ} {d : ℕ}
    {x : V → EuclideanSpace ℝ (Fin d)} (h₁ : 1 < κ₁) (hle : κ₁ ≤ κ₂)
    (hx : G.IsVectorColoring κ₁ x) : G.IsVectorColoring κ₂ x := by
  rw [isVectorColoring_iff] at hx ⊢
  exact ⟨hx.1, fun u v huv ↦ (hx.2 u v huv).trans (neg_one_div_sub_one_mono h₁ hle)⟩

/-- Any vector `κ`-coloring of `H` restricts to a vector `κ`-coloring of any subgraph `G ≤ H`. -/
theorem IsVectorColoring.anti {G H : SimpleGraph V} {κ : ℝ} {d : ℕ}
    {x : V → EuclideanSpace ℝ (Fin d)} (hGH : G ≤ H) (hx : H.IsVectorColoring κ x) :
    G.IsVectorColoring κ x := by
  rw [isVectorColoring_iff] at hx ⊢
  exact ⟨hx.1, fun u v huv ↦ hx.2 u v (hGH huv)⟩

/-- Any strict vector `κ`-coloring of `H` restricts to a strict vector `κ`-coloring of `G ≤ H`. -/
theorem IsStrictVectorColoring.anti {G H : SimpleGraph V} {κ : ℝ} {d : ℕ}
    {x : V → EuclideanSpace ℝ (Fin d)} (hGH : G ≤ H) (hx : H.IsStrictVectorColoring κ x) :
    G.IsStrictVectorColoring κ x := by
  rw [isStrictVectorColoring_iff] at hx ⊢
  exact ⟨hx.1, fun u v huv ↦ hx.2 u v (hGH huv)⟩

end VectorColoringDefs

/-! ### Gram factorization and Hilbert-to-Euclidean dimension reduction -/

private lemma posSemidef_gram {V : Type*} [Finite V] {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : V → E) : (Matrix.of fun u v : V ↦ ⟪x u, x v⟫_ℝ).PosSemidef := by
  classical
  let _ := Fintype.ofFinite V
  have hsymm : (Matrix.of fun u v : V ↦ ⟪x u, x v⟫_ℝ).IsSymm :=
    Matrix.IsSymm.ext fun u v ↦ by simp [real_inner_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsymm.isHermitian, fun c ↦ ?_⟩
  have hquad : star c ⬝ᵥ ((Matrix.of fun u v : V ↦ ⟪x u, x v⟫_ℝ) *ᵥ c) =
      ⟪∑ u : V, c u • x u, ∑ v : V, c v • x v⟫_ℝ := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [real_inner_comm (x v) (x u)]; ring
  rw [hquad]; exact real_inner_self_nonneg

section DimensionReduction

universe w
variable {V : Type*} [Fintype V]

private lemma exists_euclidean_fin_card_of_posSemidef {M : Matrix V V ℝ} (hM : M.PosSemidef) :
    ∃ y : V → EuclideanSpace ℝ (Fin (Fintype.card V)), ∀ u v, ⟪y u, y v⟫_ℝ = M u v := by
  classical
  obtain ⟨A, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hM
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨fun u ↦ WithLp.toLp 2 (fun i ↦ A (e.symm i) u), fun u v ↦ ?_⟩
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct]
  simp only [Pi.star_apply, star_trivial, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [e.symm.sum_comp fun z ↦ A z v * A z u]
  exact Finset.sum_congr rfl fun z _ ↦ mul_comm (A z v) (A z u)

/-- **Gram dimension reduction**: for any finite index set `V` and family `x : V → E` in an
arbitrary real inner product space `E`, there exists
`y : V → EuclideanSpace ℝ (Fin (Fintype.card V))` with the exact same pairwise inner products
`⟪y u, y v⟫_ℝ = ⟪x u, x v⟫_ℝ`. -/
theorem exists_euclidean_fin_card_inner_eq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : V → E) :
    ∃ y : V → EuclideanSpace ℝ (Fin (Fintype.card V)), ∀ u v, ⟪y u, y v⟫_ℝ = ⟪x u, x v⟫_ℝ :=
  exists_euclidean_fin_card_of_posSemidef (posSemidef_gram x)

/-- Any real Hilbert-space vector `κ`-coloring of a finite graph `G` reduces to a vector
`κ`-coloring in `EuclideanSpace ℝ (Fin (Fintype.card V))`. -/
theorem IsInnerVectorColoring.exists_isVectorColoring_fin_card {G : SimpleGraph V} {κ : ℝ}
    {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : V → E}
    (hx : G.IsInnerVectorColoring κ x) :
    ∃ y : V → EuclideanSpace ℝ (Fin (Fintype.card V)), G.IsVectorColoring κ y := by
  rw [isInnerVectorColoring_iff] at hx
  obtain ⟨y, hy⟩ := exists_euclidean_fin_card_inner_eq x
  exact ⟨y, isVectorColoring_iff.mpr ⟨fun v ↦ (norm_eq_of_inner_self_eq (hy v v)).trans (hx.1 v),
    fun u v huv ↦ (hy u v).symm ▸ hx.2 u v huv⟩⟩

/-- Any real Hilbert-space strict vector `κ`-coloring of a finite graph `G` reduces to a strict
vector `κ`-coloring in `EuclideanSpace ℝ (Fin (Fintype.card V))`. -/
theorem IsStrictInnerVectorColoring.exists_isStrictVectorColoring_fin_card {G : SimpleGraph V}
    {κ : ℝ} {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : V → E}
    (hx : G.IsStrictInnerVectorColoring κ x) :
    ∃ y : V → EuclideanSpace ℝ (Fin (Fintype.card V)), G.IsStrictVectorColoring κ y := by
  rw [isStrictInnerVectorColoring_iff] at hx
  obtain ⟨y, hy⟩ := exists_euclidean_fin_card_inner_eq x
  exact ⟨y, isStrictVectorColoring_iff.mpr
    ⟨fun v ↦ (norm_eq_of_inner_self_eq (hy v v)).trans (hx.1 v),
      fun u v huv ↦ (hy u v).trans (hx.2 u v huv)⟩⟩

/-- On a finite graph `G`, existence of a vector `κ`-coloring in some finite dimension `d` is
equivalent to existence of a vector `κ`-coloring in dimension `Fintype.card V`. -/
theorem exists_isVectorColoring_iff_fin_card {G : SimpleGraph V} {κ : ℝ} :
    (∃ (d : ℕ) (x : V → EuclideanSpace ℝ (Fin d)), G.IsVectorColoring κ x) ↔
      ∃ x : V → EuclideanSpace ℝ (Fin (Fintype.card V)), G.IsVectorColoring κ x :=
  ⟨fun ⟨_, _, hx⟩ ↦ hx.isInnerVectorColoring.exists_isVectorColoring_fin_card,
    fun ⟨x, hx⟩ ↦ ⟨Fintype.card V, x, hx⟩⟩

/-- On a finite graph `G`, existence of a strict vector `κ`-coloring in some finite dimension `d`
is equivalent to existence of a strict vector `κ`-coloring in dimension `Fintype.card V`. -/
theorem exists_isStrictVectorColoring_iff_fin_card {G : SimpleGraph V} {κ : ℝ} :
    (∃ (d : ℕ) (x : V → EuclideanSpace ℝ (Fin d)), G.IsStrictVectorColoring κ x) ↔
      ∃ x : V → EuclideanSpace ℝ (Fin (Fintype.card V)), G.IsStrictVectorColoring κ x :=
  ⟨fun ⟨_, _, hx⟩ ↦ hx.isStrictInnerVectorColoring.exists_isStrictVectorColoring_fin_card,
    fun ⟨x, hx⟩ ↦ ⟨Fintype.card V, x, hx⟩⟩

private lemma ulift_euclidean_inner_eq {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    ⟪(WithLp.toLp 2 fun i : ULift.{w} (Fin d) ↦ a.ofLp i.down :
        EuclideanSpace ℝ (ULift.{w} (Fin d))),
      WithLp.toLp 2 fun i : ULift.{w} (Fin d) ↦ b.ofLp i.down⟫_ℝ = ⟪a, b⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Equiv.ulift.sum_comp fun j ↦ ⟪a.ofLp j, b.ofLp j⟫_ℝ

/-- Equivalence between vector `κ`-colorings in an arbitrary real inner product space of universe
`w` and vector `κ`-colorings in `EuclideanSpace ℝ (Fin (Fintype.card V))`. -/
theorem exists_isInnerVectorColoring_iff_fin_card {G : SimpleGraph V} {κ : ℝ} :
    (∃ (E : Type w) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (x : V → E),
        @IsInnerVectorColoring V G κ E _ _ x) ↔
      ∃ x : V → EuclideanSpace ℝ (Fin (Fintype.card V)), G.IsVectorColoring κ x := by
  refine ⟨fun ⟨_, _, _, _, hx⟩ ↦ hx.exists_isVectorColoring_fin_card, fun ⟨x, hx⟩ ↦ ?_⟩
  rw [isVectorColoring_iff] at hx
  let y : V → EuclideanSpace ℝ (ULift.{w} (Fin (Fintype.card V))) :=
    fun v ↦ WithLp.toLp 2 fun i ↦ (x v).ofLp i.down
  refine ⟨EuclideanSpace ℝ (ULift.{w} (Fin (Fintype.card V))), inferInstance, inferInstance, y,
    isInnerVectorColoring_iff.mpr ⟨fun v ↦
      (norm_eq_of_inner_self_eq (ulift_euclidean_inner_eq (x v) (x v))).trans (hx.1 v),
      fun u v huv ↦ by rw [ulift_euclidean_inner_eq]; exact hx.2 u v huv⟩⟩

/-- Equivalence between strict vector `κ`-colorings in an arbitrary real inner product space of
universe `w` and strict vector `κ`-colorings in `EuclideanSpace ℝ (Fin (Fintype.card V))`. -/
theorem exists_isStrictInnerVectorColoring_iff_fin_card {G : SimpleGraph V} {κ : ℝ} :
    (∃ (E : Type w) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (x : V → E),
        @IsStrictInnerVectorColoring V G κ E _ _ x) ↔
      ∃ x : V → EuclideanSpace ℝ (Fin (Fintype.card V)), G.IsStrictVectorColoring κ x := by
  refine ⟨fun ⟨_, _, _, _, hx⟩ ↦ hx.exists_isStrictVectorColoring_fin_card, fun ⟨x, hx⟩ ↦ ?_⟩
  rw [isStrictVectorColoring_iff] at hx
  let y : V → EuclideanSpace ℝ (ULift.{w} (Fin (Fintype.card V))) :=
    fun v ↦ WithLp.toLp 2 fun i ↦ (x v).ofLp i.down
  refine ⟨EuclideanSpace ℝ (ULift.{w} (Fin (Fintype.card V))), inferInstance, inferInstance, y,
    isStrictInnerVectorColoring_iff.mpr ⟨fun v ↦
      (norm_eq_of_inner_self_eq (ulift_euclidean_inner_eq (x v) (x v))).trans (hx.1 v),
      fun u v huv ↦ by rw [ulift_euclidean_inner_eq]; exact hx.2 u v huv⟩⟩

end DimensionReduction

/-! ### Vector chromatic numbers, feasibility, and compactness attainment -/

section VectorChromaticNumber

variable {V : Type*}

/-- The *vector chromatic number* `G.vectorChromaticNumber` ($\chi_{\mathrm{vec}}(G)$) of a simple
graph `G` is the infimum of `κ ≥ 2` admitting a unit-vector `κ`-coloring of `G`. -/
noncomputable def vectorChromaticNumber (G : SimpleGraph V) : ℝ :=
  sInf {κ : ℝ | 2 ≤ κ ∧ ∃ (d : ℕ) (x : V → EuclideanSpace ℝ (Fin d)), G.IsVectorColoring κ x}

theorem vectorChromaticNumber_def (G : SimpleGraph V) :
    G.vectorChromaticNumber =
      sInf {κ : ℝ | 2 ≤ κ ∧ ∃ (d : ℕ) (x : V → EuclideanSpace ℝ (Fin d)),
        G.IsVectorColoring κ x} := by rfl

/-- The *strict vector chromatic number* `G.strictVectorChromaticNumber`
($\chi_{\mathrm{svec}}(G)$) of a simple graph `G` is the infimum of `κ ≥ 2` admitting a strict
unit-vector `κ`-coloring of `G`. -/
noncomputable def strictVectorChromaticNumber (G : SimpleGraph V) : ℝ :=
  sInf {κ : ℝ | 2 ≤ κ ∧ ∃ (d : ℕ) (x : V → EuclideanSpace ℝ (Fin d)), G.IsStrictVectorColoring κ x}

theorem strictVectorChromaticNumber_def (G : SimpleGraph V) :
    G.strictVectorChromaticNumber =
      sInf {κ : ℝ | 2 ≤ κ ∧ ∃ (d : ℕ) (x : V → EuclideanSpace ℝ (Fin d)),
        G.IsStrictVectorColoring κ x} := by rfl

private lemma bddBelow_vectorColoringSet (G : SimpleGraph V) :
    BddBelow {κ : ℝ | 2 ≤ κ ∧ ∃ (d : ℕ) (x : V → EuclideanSpace ℝ (Fin d)),
      G.IsVectorColoring κ x} := ⟨2, fun _ h ↦ h.1⟩

private lemma bddBelow_strictVectorColoringSet (G : SimpleGraph V) :
    BddBelow {κ : ℝ | 2 ≤ κ ∧ ∃ (d : ℕ) (x : V → EuclideanSpace ℝ (Fin d)),
      G.IsStrictVectorColoring κ x} := ⟨2, fun _ h ↦ h.1⟩

/-- Any strict vector `κ`-coloring with `2 ≤ κ` bounds `G.strictVectorChromaticNumber` above. -/
theorem strictVectorChromaticNumber_le_of_isStrictVectorColoring {G : SimpleGraph V} {κ : ℝ}
    {d : ℕ} {x : V → EuclideanSpace ℝ (Fin d)} (hκ : 2 ≤ κ) (hx : G.IsStrictVectorColoring κ x) :
    G.strictVectorChromaticNumber ≤ κ := by
  rw [strictVectorChromaticNumber_def]
  exact csInf_le G.bddBelow_strictVectorColoringSet ⟨hκ, d, x, hx⟩

/-- Any vector `κ`-coloring with `2 ≤ κ` bounds `G.vectorChromaticNumber` above. -/
theorem vectorChromaticNumber_le_of_isVectorColoring {G : SimpleGraph V} {κ : ℝ} {d : ℕ}
    {x : V → EuclideanSpace ℝ (Fin d)} (hκ : 2 ≤ κ) (hx : G.IsVectorColoring κ x) :
    G.vectorChromaticNumber ≤ κ := by
  rw [vectorChromaticNumber_def]
  exact csInf_le G.bddBelow_vectorColoringSet ⟨hκ, d, x, hx⟩

private lemma unit_vec_fin_one_norm :
    ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, EuclideanSpace.inner_toLp_toLp]; simp [dotProduct]

/-- The vector chromatic number of the edgeless graph `⊥` is `2`. -/
@[simp]
theorem vectorChromaticNumber_bot (V : Type*) : (⊥ : SimpleGraph V).vectorChromaticNumber = 2 := by
  have hfeas : (⊥ : SimpleGraph V).IsVectorColoring 2
      (fun _ ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))) :=
    isVectorColoring_iff.mpr ⟨fun _ ↦ unit_vec_fin_one_norm, fun _ _ h ↦ False.elim h⟩
  refine le_antisymm (vectorChromaticNumber_le_of_isVectorColoring le_rfl hfeas) ?_
  rw [vectorChromaticNumber_def]; exact le_csInf ⟨2, le_rfl, 1, _, hfeas⟩ fun _ h ↦ h.1

/-- The strict vector chromatic number of the edgeless graph `⊥` is `2`. -/
@[simp]
theorem strictVectorChromaticNumber_bot (V : Type*) :
    (⊥ : SimpleGraph V).strictVectorChromaticNumber = 2 := by
  have hfeas : (⊥ : SimpleGraph V).IsStrictVectorColoring 2
      (fun _ ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))) :=
    isStrictVectorColoring_iff.mpr ⟨fun _ ↦ unit_vec_fin_one_norm, fun _ _ h ↦ False.elim h⟩
  refine le_antisymm (strictVectorChromaticNumber_le_of_isStrictVectorColoring le_rfl hfeas) ?_
  rw [strictVectorChromaticNumber_def]; exact le_csInf ⟨2, le_rfl, 1, _, hfeas⟩ fun _ h ↦ h.1

private lemma isSymm_allOnes (V : Type*) : (Matrix.of fun _ _ : V ↦ (1 : ℝ)).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ rfl

private lemma posSemidef_card_smul_one_sub_allOnes [Fintype V] [DecidableEq V] :
    ((Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - Matrix.of fun _ _ : V ↦ (1 : ℝ)).PosSemidef := by
  let M : Matrix V V ℝ :=
    (Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - Matrix.of fun _ _ : V ↦ (1 : ℝ)
  have hsymm : M.IsSymm := (Matrix.isSymm_one.smul _).sub (isSymm_allOnes V)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsymm.isHermitian, fun w ↦ ?_⟩
  have hmulVec : ∀ u : V, (M *ᵥ w) u = (Fintype.card V : ℝ) * w u - ∑ v : V, w v := fun u ↦ by
    simp [M, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply]
  have hlhs : star w ⬝ᵥ (M *ᵥ w) =
      (Fintype.card V : ℝ) * (∑ u : V, w u ^ 2) - (∑ u : V, w u) * (∑ v : V, w v) := by
    simp only [dotProduct, Pi.star_apply, star_trivial, hmulVec, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.mul_sum]
    exact congrArg₂ Sub.sub (Finset.sum_congr rfl fun u _ ↦ by ring)
      (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  have hrhs : (∑ u : V, ∑ v : V, (w u - w v) ^ 2) =
      2 * ((Fintype.card V : ℝ) * (∑ u : V, w u ^ 2) - (∑ u : V, w u) * (∑ v : V, w v)) := by
    have hexp : ∀ u v : V, (w u - w v) ^ 2 = w u ^ 2 - 2 * (w u * w v) + w v ^ 2 :=
      fun u v ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hnonneg : 0 ≤ ∑ u : V, ∑ v : V, (w u - w v) ^ 2 :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ sq_nonneg _
  linarith

private lemma exists_strict_of_psd_slack [Fintype V] {G : SimpleGraph V} {θ κ : ℝ}
    {S : Matrix V V ℝ} (hκ2 : 2 ≤ κ) (hθκ : θ ≤ κ) (hS_psd : S.PosSemidef)
    (hdiag : ∀ v, S v v = θ - 1) (hedge : ∀ u v, G.Adj u v → S u v = -1) :
    ∃ x : V → EuclideanSpace ℝ (Fin (Fintype.card V)), G.IsStrictVectorColoring κ x := by
  classical
  have hsub : 0 < κ - 1 := by linarith
  let M : Matrix V V ℝ := (κ - 1)⁻¹ • ((κ - θ) • (1 : Matrix V V ℝ) + S)
  have hM : M.PosSemidef :=
    ((Matrix.PosSemidef.one.smul (sub_nonneg.mpr hθκ)).add hS_psd).smul (inv_nonneg.mpr hsub.le)
  obtain ⟨x, hx⟩ := exists_euclidean_fin_card_of_posSemidef hM
  refine ⟨x, isStrictVectorColoring_iff.mpr ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩⟩
  · have hvv : ⟪x v, x v⟫_ℝ = 1 := by
      rw [hx v v]
      simp only [M, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, ↓reduceIte, hdiag v,
        smul_eq_mul]
      field_simp [hsub.ne']; ring
    rw [norm_eq_sqrt_real_inner, hvv, Real.sqrt_one]
  · rw [hx u v]
    simp only [M, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne (G.ne_of_adj huv),
      hedge u v huv, smul_eq_mul, mul_zero, zero_add]
    ring

private lemma exists_vec_of_psd_slack [Fintype V] {G : SimpleGraph V} {θ κ : ℝ}
    {S : Matrix V V ℝ} (hκ2 : 2 ≤ κ) (hθκ : θ ≤ κ) (hS_psd : S.PosSemidef)
    (hdiag : ∀ v, S v v = θ - 1) (hedge : ∀ u v, G.Adj u v → S u v ≤ -1) :
    ∃ x : V → EuclideanSpace ℝ (Fin (Fintype.card V)), G.IsVectorColoring κ x := by
  classical
  have hsub : 0 < κ - 1 := by linarith
  let M : Matrix V V ℝ := (κ - 1)⁻¹ • ((κ - θ) • (1 : Matrix V V ℝ) + S)
  have hM : M.PosSemidef :=
    ((Matrix.PosSemidef.one.smul (sub_nonneg.mpr hθκ)).add hS_psd).smul (inv_nonneg.mpr hsub.le)
  obtain ⟨x, hx⟩ := exists_euclidean_fin_card_of_posSemidef hM
  refine ⟨x, isVectorColoring_iff.mpr ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩⟩
  · have hvv : ⟪x v, x v⟫_ℝ = 1 := by
      rw [hx v v]
      simp only [M, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, ↓reduceIte, hdiag v,
        smul_eq_mul]
      field_simp [hsub.ne']; ring
    rw [norm_eq_sqrt_real_inner, hvv, Real.sqrt_one]
  · rw [hx u v]
    simp only [M, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne (G.ne_of_adj huv),
      smul_eq_mul, mul_zero, zero_add]
    calc (κ - 1)⁻¹ * S u v ≤ (κ - 1)⁻¹ * (-1) :=
          mul_le_mul_of_nonneg_left (hedge u v huv) (inv_nonneg.mpr hsub.le)
      _ = -1 / (κ - 1) := by ring

/-- Every finite simple graph `G` admits a strict vector coloring with parameter
`max 2 (Fintype.card V : ℝ)` in `EuclideanSpace ℝ (Fin (Fintype.card V))`. -/
theorem exists_isStrictVectorColoring_max_two_card [Fintype V] (G : SimpleGraph V) :
    ∃ x : V → EuclideanSpace ℝ (Fin (Fintype.card V)),
      G.IsStrictVectorColoring (max 2 (Fintype.card V : ℝ)) x := by
  classical
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hlt | hge
  · interval_cases hcard : Fintype.card V
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
      exact ⟨isEmptyElim, isStrictVectorColoring_iff.mpr
        ⟨fun v ↦ isEmptyElim v, fun u ↦ isEmptyElim u⟩⟩
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      exact ⟨fun _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ), isStrictVectorColoring_iff.mpr
        ⟨fun _ ↦ unit_vec_fin_one_norm,
          fun u v huv ↦ False.elim (G.ne_of_adj huv (hsub.elim u v))⟩⟩
  · exact exists_strict_of_psd_slack (θ := (Fintype.card V : ℝ)) (le_max_left _ _)
      (le_max_right _ _) posSemidef_card_smul_one_sub_allOnes (fun v ↦ by simp)
      (fun u v huv ↦ by simp [Matrix.one_apply_ne (G.ne_of_adj huv)])

section FiniteBounds

variable [Finite V]

private lemma strictVectorColoringSet_nonempty (G : SimpleGraph V) :
    {κ : ℝ | 2 ≤ κ ∧ ∃ (d : ℕ) (x : V → EuclideanSpace ℝ (Fin d)),
      G.IsStrictVectorColoring κ x}.Nonempty := by
  let _ := Fintype.ofFinite V
  obtain ⟨x, hx⟩ := G.exists_isStrictVectorColoring_max_two_card
  exact ⟨max 2 (Fintype.card V : ℝ), le_max_left _ _, Fintype.card V, x, hx⟩

private lemma vectorColoringSet_nonempty (G : SimpleGraph V) :
    {κ : ℝ | 2 ≤ κ ∧ ∃ (d : ℕ) (x : V → EuclideanSpace ℝ (Fin d)),
      G.IsVectorColoring κ x}.Nonempty := by
  obtain ⟨κ, hκ, d, x, hx⟩ := G.strictVectorColoringSet_nonempty
  exact ⟨κ, hκ, d, x, hx.isVectorColoring⟩

/-- For any finite simple graph `G`, `2 ≤ G.vectorChromaticNumber`. -/
theorem two_le_vectorChromaticNumber (G : SimpleGraph V) : 2 ≤ G.vectorChromaticNumber := by
  rw [vectorChromaticNumber_def]; exact le_csInf G.vectorColoringSet_nonempty fun _ h ↦ h.1

/-- For any finite simple graph `G`, `2 ≤ G.strictVectorChromaticNumber`. -/
theorem two_le_strictVectorChromaticNumber (G : SimpleGraph V) :
    2 ≤ G.strictVectorChromaticNumber := by
  rw [strictVectorChromaticNumber_def]
  exact le_csInf G.strictVectorColoringSet_nonempty fun _ h ↦ h.1

/-- For any finite simple graph `G`, `1 < G.vectorChromaticNumber`. -/
theorem one_lt_vectorChromaticNumber (G : SimpleGraph V) : 1 < G.vectorChromaticNumber :=
  lt_of_lt_of_le one_lt_two G.two_le_vectorChromaticNumber

/-- For any finite simple graph `G`, `1 < G.strictVectorChromaticNumber`. -/
theorem one_lt_strictVectorChromaticNumber (G : SimpleGraph V) :
    1 < G.strictVectorChromaticNumber :=
  lt_of_lt_of_le one_lt_two G.two_le_strictVectorChromaticNumber

/-- Every strict vector coloring is a vector coloring, so
`G.vectorChromaticNumber ≤ G.strictVectorChromaticNumber`. -/
theorem vectorChromaticNumber_le_strictVectorChromaticNumber (G : SimpleGraph V) :
    G.vectorChromaticNumber ≤ G.strictVectorChromaticNumber := by
  rw [vectorChromaticNumber_def, strictVectorChromaticNumber_def]
  exact csInf_le_csInf G.bddBelow_vectorColoringSet G.strictVectorColoringSet_nonempty
    fun _ ⟨hκ, d, x, hx⟩ ↦ ⟨hκ, d, x, hx.isVectorColoring⟩

/-- Subgraph monotonicity of `vectorChromaticNumber`. -/
@[gcongr]
theorem vectorChromaticNumber_mono {G H : SimpleGraph V} (h : G ≤ H) :
    G.vectorChromaticNumber ≤ H.vectorChromaticNumber := by
  rw [vectorChromaticNumber_def, vectorChromaticNumber_def]
  exact csInf_le_csInf G.bddBelow_vectorColoringSet H.vectorColoringSet_nonempty
    fun _ ⟨hκ, d, x, hx⟩ ↦ ⟨hκ, d, x, hx.anti h⟩

/-- Subgraph monotonicity of `strictVectorChromaticNumber`. -/
@[gcongr]
theorem strictVectorChromaticNumber_mono {G H : SimpleGraph V} (h : G ≤ H) :
    G.strictVectorChromaticNumber ≤ H.strictVectorChromaticNumber := by
  rw [strictVectorChromaticNumber_def, strictVectorChromaticNumber_def]
  exact csInf_le_csInf G.bddBelow_strictVectorColoringSet H.strictVectorColoringSet_nonempty
    fun _ ⟨hκ, d, x, hx⟩ ↦ ⟨hκ, d, x, hx.anti h⟩

end FiniteBounds

section FintypeAttainment

variable [Fintype V]

/-- For any finite simple graph `G`,
`G.strictVectorChromaticNumber ≤ max 2 (Fintype.card V : ℝ)`. -/
theorem strictVectorChromaticNumber_le_max_two_card (G : SimpleGraph V) :
    G.strictVectorChromaticNumber ≤ max 2 (Fintype.card V : ℝ) := by
  obtain ⟨x, hx⟩ := G.exists_isStrictVectorColoring_max_two_card
  exact strictVectorChromaticNumber_le_of_isStrictVectorColoring (le_max_left _ _) hx

private lemma exists_unit_subseq_limit {κ_star : ℝ} (h1 : 1 < κ_star)
    {κ : ℕ → ℝ} (hlo : ∀ n, κ_star ≤ κ n) (hhi : ∀ n, κ n < κ_star + 1 / ((n : ℝ) + 1))
    {x : ℕ → V → EuclideanSpace ℝ (Fin (Fintype.card V))} (hunit : ∀ n v, ‖x n v‖ = 1) :
    ∃ (x_lim : V → EuclideanSpace ℝ (Fin (Fintype.card V))) (φ : ℕ → ℕ),
      (∀ v, ‖x_lim v‖ = 1) ∧
      (∀ u v, Filter.Tendsto (fun n ↦ ⟪x (φ n) u, x (φ n) v⟫_ℝ) Filter.atTop
        (nhds ⟪x_lim u, x_lim v⟫_ℝ)) ∧
      Filter.Tendsto (fun n ↦ -1 / (κ (φ n) - 1)) Filter.atTop (nhds (-1 / (κ_star - 1))) := by
  let E := EuclideanSpace ℝ (Fin (Fintype.card V))
  let S : Set (V → E) := Set.univ.pi fun _ : V ↦ Metric.sphere (0 : E) 1
  have hS : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : E) 1
  have hxS : ∀ n, x n ∈ S := fun n v _ ↦ by
    simp only [Metric.mem_sphere, dist_zero_right, hunit n v]
  obtain ⟨x_lim, hx_limS, φ, hφ_mono, hφ_tendsto⟩ := hS.tendsto_subseq hxS
  have hκ_tendsto : Filter.Tendsto (fun n ↦ κ (φ n)) Filter.atTop (nhds κ_star) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hup : Filter.Tendsto (fun n : ℕ ↦ κ_star + 1 / ((φ n : ℝ) + 1))
        Filter.atTop (nhds κ_star) := by simpa only [add_zero] using tendsto_const_nhds.add h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n ↦ hlo (φ n)) (fun n ↦ (hhi (φ n)).le)
  have hnorm : ∀ v, ‖x_lim v‖ = 1 := fun v ↦ by
    simpa only [Metric.mem_sphere, dist_zero_right] using hx_limS v (Set.mem_univ v)
  exact ⟨x_lim, φ, hnorm,
    fun u v ↦ (tendsto_pi_nhds.mp hφ_tendsto u).inner (tendsto_pi_nhds.mp hφ_tendsto v),
    tendsto_const_nhds.div (hκ_tendsto.sub tendsto_const_nhds) (sub_pos.mpr h1).ne'⟩

/-- **Compactness attainment of `vectorChromaticNumber`**: on any finite simple graph `G`, there
exists an optimal unit-vector coloring in `EuclideanSpace ℝ (Fin (Fintype.card V))` attaining
`G.vectorChromaticNumber`. -/
theorem exists_isVectorColoring_vectorChromaticNumber (G : SimpleGraph V) :
    ∃ x : V → EuclideanSpace ℝ (Fin (Fintype.card V)),
      G.IsVectorColoring G.vectorChromaticNumber x := by
  have hex : ∀ n : ℕ, ∃ κ : ℝ, (G.vectorChromaticNumber ≤ κ ∧
      κ < G.vectorChromaticNumber + 1 / ((n : ℝ) + 1)) ∧
      ∃ x : V → EuclideanSpace ℝ (Fin (Fintype.card V)), G.IsVectorColoring κ x := by
    intro n
    have hlt : G.vectorChromaticNumber < G.vectorChromaticNumber + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    rw [vectorChromaticNumber_def] at hlt
    obtain ⟨κ, ⟨hκ2, d, x₀, hx₀⟩, hκlt⟩ :=
      (csInf_lt_iff G.bddBelow_vectorColoringSet G.vectorColoringSet_nonempty).mp hlt
    obtain ⟨x, hx⟩ := exists_isVectorColoring_iff_fin_card.mp ⟨d, x₀, hx₀⟩
    exact ⟨κ, ⟨vectorChromaticNumber_le_of_isVectorColoring hκ2 hx₀, hκlt⟩, x, hx⟩
  choose κ hκ x hx using hex
  obtain ⟨x_lim, φ, hnorm, hinner, hrhs⟩ := exists_unit_subseq_limit G.one_lt_vectorChromaticNumber
    (fun n ↦ (hκ n).1) (fun n ↦ (hκ n).2) (fun n v ↦ (isVectorColoring_iff.mp (hx n)).1 v)
  exact ⟨x_lim, isVectorColoring_iff.mpr ⟨hnorm, fun u v huv ↦
    le_of_tendsto_of_tendsto (hinner u v) hrhs
      (Filter.Eventually.of_forall fun n ↦ (isVectorColoring_iff.mp (hx (φ n))).2 u v huv)⟩⟩

/-- **Compactness attainment of `strictVectorChromaticNumber`**: on any finite simple graph `G`,
there exists an optimal strict unit-vector coloring in `EuclideanSpace ℝ (Fin (Fintype.card V))`
attaining `G.strictVectorChromaticNumber`. -/
theorem exists_isStrictVectorColoring_strictVectorChromaticNumber (G : SimpleGraph V) :
    ∃ x : V → EuclideanSpace ℝ (Fin (Fintype.card V)),
      G.IsStrictVectorColoring G.strictVectorChromaticNumber x := by
  have hex : ∀ n : ℕ, ∃ κ : ℝ, (G.strictVectorChromaticNumber ≤ κ ∧
      κ < G.strictVectorChromaticNumber + 1 / ((n : ℝ) + 1)) ∧
      ∃ x : V → EuclideanSpace ℝ (Fin (Fintype.card V)), G.IsStrictVectorColoring κ x := by
    intro n
    have hlt : G.strictVectorChromaticNumber <
        G.strictVectorChromaticNumber + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    rw [strictVectorChromaticNumber_def] at hlt
    obtain ⟨κ, ⟨hκ2, d, x₀, hx₀⟩, hκlt⟩ :=
      (csInf_lt_iff G.bddBelow_strictVectorColoringSet G.strictVectorColoringSet_nonempty).mp hlt
    obtain ⟨x, hx⟩ := exists_isStrictVectorColoring_iff_fin_card.mp ⟨d, x₀, hx₀⟩
    exact ⟨κ, ⟨strictVectorChromaticNumber_le_of_isStrictVectorColoring hκ2 hx₀, hκlt⟩, x, hx⟩
  choose κ hκ x hx using hex
  obtain ⟨x_lim, φ, hnorm, hinner, hrhs⟩ :=
    exists_unit_subseq_limit G.one_lt_strictVectorChromaticNumber (fun n ↦ (hκ n).1)
      (fun n ↦ (hκ n).2) (fun n v ↦ (isStrictVectorColoring_iff.mp (hx n)).1 v)
  refine ⟨x_lim, isStrictVectorColoring_iff.mpr ⟨hnorm, fun u v huv ↦ ?_⟩⟩
  have heq : (fun n ↦ ⟪x (φ n) u, x (φ n) v⟫_ℝ) = fun n ↦ -1 / (κ (φ n) - 1) :=
    funext fun n ↦ (isStrictVectorColoring_iff.mp (hx (φ n))).2 u v huv
  exact tendsto_nhds_unique (hinner u v) (heq ▸ hrhs)

private lemma exists_isStrictVectorColoring_mono {G : SimpleGraph V} {κ₁ κ₂ : ℝ} {d : ℕ}
    {x : V → EuclideanSpace ℝ (Fin d)} (h₁ : 1 < κ₁) (hle : κ₁ ≤ κ₂)
    (hx : G.IsStrictVectorColoring κ₁ x) :
    ∃ y : V → EuclideanSpace ℝ (Fin (Fintype.card V)), G.IsStrictVectorColoring κ₂ y := by
  classical
  rw [isStrictVectorColoring_iff] at hx
  have hsub₁ : 0 < κ₁ - 1 := sub_pos.mpr h₁
  have hsub₂ : 0 < κ₂ - 1 := sub_pos.mpr (h₁.trans_le hle)
  let t : ℝ := (κ₁ - 1) / (κ₂ - 1)
  have ht0 : 0 ≤ t := div_nonneg hsub₁.le hsub₂.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hsub₂).mpr (sub_le_sub_right hle 1))
  obtain ⟨y, hy⟩ := exists_euclidean_fin_card_of_posSemidef
    ((Matrix.PosSemidef.one.smul ht1).add ((posSemidef_gram x).smul ht0))
  refine ⟨y, isStrictVectorColoring_iff.mpr ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩⟩
  · have hvv : ⟪y v, y v⟫_ℝ = 1 := by rw [hy v v]; simp [hx.1 v]
    rw [norm_eq_sqrt_real_inner, hvv, Real.sqrt_one]
  · rw [hy u v]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (G.ne_of_adj huv),
      Matrix.of_apply, hx.2 u v huv, smul_eq_mul, mul_zero, zero_add, t]
    field_simp [hsub₁.ne', hsub₂.ne']

/-- Threshold characterization of `G.vectorChromaticNumber` for `2 ≤ κ`. -/
theorem vectorChromaticNumber_le_iff {G : SimpleGraph V} {κ : ℝ} (hκ : 2 ≤ κ) :
    G.vectorChromaticNumber ≤ κ ↔
      ∃ x : V → EuclideanSpace ℝ (Fin (Fintype.card V)), G.IsVectorColoring κ x := by
  refine ⟨fun hle ↦ ?_, fun ⟨x, hx⟩ ↦ vectorChromaticNumber_le_of_isVectorColoring hκ hx⟩
  obtain ⟨x, hx⟩ := G.exists_isVectorColoring_vectorChromaticNumber
  exact ⟨x, hx.mono G.one_lt_vectorChromaticNumber hle⟩

/-- Threshold characterization of `G.strictVectorChromaticNumber` for `2 ≤ κ`. -/
theorem strictVectorChromaticNumber_le_iff {G : SimpleGraph V} {κ : ℝ} (hκ : 2 ≤ κ) :
    G.strictVectorChromaticNumber ≤ κ ↔
      ∃ x : V → EuclideanSpace ℝ (Fin (Fintype.card V)), G.IsStrictVectorColoring κ x := by
  refine ⟨fun hle ↦ ?_,
    fun ⟨x, hx⟩ ↦ strictVectorChromaticNumber_le_of_isStrictVectorColoring hκ hx⟩
  obtain ⟨x, hx⟩ := G.exists_isStrictVectorColoring_strictVectorChromaticNumber
  exact exists_isStrictVectorColoring_mono G.one_lt_strictVectorChromaticNumber hle hx

end FintypeAttainment

end VectorChromaticNumber

/-! ### Karger–Motwani–Sudan conic duality with Lovász $\vartheta$ and Schrijver $\vartheta'$ -/

private lemma sum_le_of_gram_edge_mul_le {V : Type*} [Fintype V] {G : SimpleGraph V} {κ : ℝ}
    {B : Matrix V V ℝ} {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : V → E}
    (hκ : 1 < κ) (hB_psd : B.PosSemidef) (hB_tr : B.trace = 1)
    (hB_zero : ∀ u v, Gᶜ.Adj u v → B u v = 0) (hx_norm : ∀ v, ‖x v‖ = 1)
    (hedge : ∀ u v, G.Adj u v → B u v * ⟪x u, x v⟫_ℝ ≤ B u v * (-1 / (κ - 1))) :
    (∑ u : V, ∑ v : V, B u v) ≤ κ := by
  classical
  let M : Matrix V V ℝ := Matrix.of fun u v ↦ ⟪x u, x v⟫_ℝ
  have hM_psd : M.PosSemidef := posSemidef_gram x
  have hM_symm : M.IsSymm := Matrix.IsSymm.ext fun u v ↦ by simp [M, real_inner_comm]
  have htr_nonneg : 0 ≤ ∑ u : V, ∑ v : V, B u v * M u v := by
    have h0 := hB_psd.trace_mul_nonneg hM_psd
    simpa [Matrix.trace, Matrix.mul_apply, hM_symm.apply] using h0
  let α : ℝ := -1 / (κ - 1)
  have hterm : ∀ u v : V,
      B u v * M u v ≤ (if u = v then (1 - α) * B u v else 0) + α * B u v := by
    intro u v
    split_ifs with huv
    · subst huv
      have h1 : M u u = 1 := by simp [M, hx_norm u]
      rw [h1]; linarith
    · rw [zero_add]
      by_cases hadj : G.Adj u v
      · simpa [M, α, mul_comm] using hedge u v hadj
      · simp [hB_zero u v ((G.compl_adj u v).mpr ⟨huv, hadj⟩)]
  have hsum_le : (∑ u : V, ∑ v : V, B u v * M u v) ≤
      (1 - α) + α * ∑ u : V, ∑ v : V, B u v := by
    calc (∑ u : V, ∑ v : V, B u v * M u v)
        ≤ ∑ u : V, ∑ v : V, ((if u = v then (1 - α) * B u v else 0) + α * B u v) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hterm u v
      _ = (1 - α) + α * ∑ u : V, ∑ v : V, B u v := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          have hdiag : (∑ u : V, ∑ v : V, if u = v then (1 - α) * B u v else 0) =
              (1 - α) * B.trace := by simp [Matrix.trace, Finset.mul_sum]
          rw [hdiag, hB_tr, mul_one]
  have hsub : 0 < κ - 1 := sub_pos.mpr hκ
  have hmul : 0 ≤ (κ - 1) * ((1 - α) + α * ∑ u : V, ∑ v : V, B u v) :=
    mul_nonneg hsub.le (htr_nonneg.trans hsum_le)
  have hsimp : (κ - 1) * ((1 - α) + α * ∑ u : V, ∑ v : V, B u v) =
      κ - ∑ u : V, ∑ v : V, B u v := by dsimp only [α]; field_simp [hsub.ne']; ring
  linarith

private def graphMaskSymm {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Matrix.SymmFrobenius V) : Matrix.SymmFrobenius V :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun u v ↦ if H.Adj u v then X.toMatrix u v else 0)
    (Matrix.IsSymm.ext fun u v ↦ by
      simp only [Matrix.of_apply]
      by_cases h : H.Adj v u
      · simp [h, H.adj_symm h, X.toMatrix_apply_comm]
      · have h' : ¬ H.Adj u v := fun huv ↦ h (H.adj_symm huv)
        simp [h, h'])

private lemma toMatrix_graphMaskSymm_apply {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Matrix.SymmFrobenius V) (u v : V) :
    (graphMaskSymm H X).toMatrix u v = if H.Adj u v then X.toMatrix u v else 0 := by
  unfold graphMaskSymm
  rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply]

private noncomputable def graphMaskCLM {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : Matrix.SymmFrobenius V →L[ℝ] Matrix.SymmFrobenius V :=
  LinearMap.toContinuousLinearMap
    { toFun := graphMaskSymm H
      map_add' := fun X Y ↦ Matrix.SymmFrobenius.ext fun u v ↦ by
        simp only [map_add, Matrix.add_apply, toMatrix_graphMaskSymm_apply]; split_ifs <;> ring
      map_smul' := fun r X ↦ Matrix.SymmFrobenius.ext fun u v ↦ by
        simp only [map_smul, Matrix.smul_apply, toMatrix_graphMaskSymm_apply, smul_eq_mul,
          RingHom.id_apply]
        split_ifs <;> ring }

private lemma toMatrix_graphMaskCLM_apply {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (X : Matrix.SymmFrobenius V) (u v : V) :
    (graphMaskCLM H X).toMatrix u v = if H.Adj u v then X.toMatrix u v else 0 :=
  toMatrix_graphMaskSymm_apply H X u v

private lemma inner_graphMaskCLM_selfAdjoint {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (X Y : Matrix.SymmFrobenius V) :
    inner ℝ Y (graphMaskCLM H X) = inner ℝ (graphMaskCLM H Y) X := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, Matrix.SymmFrobenius.inner_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [toMatrix_graphMaskCLM_apply, toMatrix_graphMaskCLM_apply]; split_ifs <;> ring

section LovaszThetaDuality

variable {V : Type*} [Fintype V] [Nonempty V]

/-- **Weak semidefinite duality (strict vector colorings)**: any strict vector `κ`-coloring
(`1 < κ`) of a nonempty finite graph `G` in a real inner product space satisfies
`lovaszTheta Gᶜ ≤ κ`. -/
theorem lovaszTheta_compl_le_of_isStrictInnerVectorColoring {G : SimpleGraph V} {κ : ℝ}
    {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : V → E}
    (hκ : 1 < κ) (hx : G.IsStrictInnerVectorColoring κ x) :
    lovaszTheta Gᶜ ≤ κ := by
  rw [isStrictInnerVectorColoring_iff] at hx
  rw [SimpleGraph.lovaszTheta_le_iff]
  intro B hB
  obtain ⟨hB_psd, hB_tr, hB_zero⟩ := SimpleGraph.mem_lovaszThetaSet_iff.mp hB
  exact sum_le_of_gram_edge_mul_le hκ hB_psd hB_tr hB_zero hx.1 fun u v huv ↦ by rw [hx.2 u v huv]

/-- **Weak semidefinite duality**: any strict vector `κ`-coloring (`1 < κ`) of a nonempty finite
graph `G` satisfies `lovaszTheta Gᶜ ≤ κ`. -/
theorem lovaszTheta_compl_le_of_isStrictVectorColoring {G : SimpleGraph V} {κ : ℝ} {d : ℕ}
    {x : V → EuclideanSpace ℝ (Fin d)} (hκ : 1 < κ) (hx : G.IsStrictVectorColoring κ x) :
    lovaszTheta Gᶜ ≤ κ :=
  lovaszTheta_compl_le_of_isStrictInnerVectorColoring hκ hx.isStrictInnerVectorColoring

/-- **Weak semidefinite duality (vector colorings vs. Schrijver $\vartheta'$)**: any vector
`κ`-coloring (`1 < κ`) of a nonempty finite graph `G` in a real inner product space satisfies
`Gᶜ.schrijverTheta ≤ κ`. -/
theorem schrijverTheta_compl_le_of_isInnerVectorColoring {G : SimpleGraph V} {κ : ℝ}
    {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : V → E}
    (hκ : 1 < κ) (hx : G.IsInnerVectorColoring κ x) :
    Gᶜ.schrijverTheta ≤ κ := by
  rw [isInnerVectorColoring_iff] at hx
  rw [SimpleGraph.schrijverTheta_le_iff]
  intro B hB
  obtain ⟨hB_psd, hB_tr, hB_zero, hB_nonneg⟩ := SimpleGraph.mem_schrijverThetaSet_iff.mp hB
  exact sum_le_of_gram_edge_mul_le hκ hB_psd hB_tr hB_zero hx.1
    fun u v huv ↦ mul_le_mul_of_nonneg_left (hx.2 u v huv) (hB_nonneg u v)

/-- **Weak semidefinite duality (Schrijver $\vartheta'$)**: any vector `κ`-coloring (`1 < κ`) of a
nonempty finite graph `G` satisfies `Gᶜ.schrijverTheta ≤ κ`. -/
theorem schrijverTheta_compl_le_of_isVectorColoring {G : SimpleGraph V} {κ : ℝ} {d : ℕ}
    {x : V → EuclideanSpace ℝ (Fin d)} (hκ : 1 < κ) (hx : G.IsVectorColoring κ x) :
    Gᶜ.schrijverTheta ≤ κ :=
  schrijverTheta_compl_le_of_isInnerVectorColoring hκ hx.isInnerVectorColoring

/-- On any nonempty finite graph `G`, `lovaszTheta Gᶜ ≤ G.strictVectorChromaticNumber`. -/
theorem lovaszTheta_compl_le_strictVectorChromaticNumber (G : SimpleGraph V) :
    lovaszTheta Gᶜ ≤ G.strictVectorChromaticNumber := by
  obtain ⟨x, hx⟩ := G.exists_isStrictVectorColoring_strictVectorChromaticNumber
  exact lovaszTheta_compl_le_of_isStrictVectorColoring G.one_lt_strictVectorChromaticNumber hx

/-- On any nonempty finite graph `G`, `Gᶜ.schrijverTheta ≤ G.vectorChromaticNumber`. -/
theorem schrijverTheta_compl_le_vectorChromaticNumber (G : SimpleGraph V) :
    Gᶜ.schrijverTheta ≤ G.vectorChromaticNumber := by
  obtain ⟨x, hx⟩ := G.exists_isVectorColoring_vectorChromaticNumber
  exact schrijverTheta_compl_le_of_isVectorColoring G.one_lt_vectorChromaticNumber hx

/-- Strong conic duality existence of a strict vector coloring with parameter
`max 2 (lovaszTheta Gᶜ)`. -/
theorem exists_isStrictVectorColoring_max_lovaszTheta_compl (G : SimpleGraph V) :
    ∃ x : V → EuclideanSpace ℝ (Fin (Fintype.card V)),
      G.IsStrictVectorColoring (max 2 (lovaszTheta Gᶜ)) x := by
  classical
  let oneSymm : Matrix.SymmFrobenius V :=
    Matrix.SymmFrobenius.ofIsSymm (1 : Matrix V V ℝ) Matrix.isSymm_one
  let allOnesMat : Matrix V V ℝ := Matrix.of fun _ _ : V ↦ (1 : ℝ)
  let allOnesSymm : Matrix.SymmFrobenius V :=
    Matrix.SymmFrobenius.ofIsSymm allOnesMat (isSymm_allOnes V)
  let Alin : Matrix.SymmFrobenius V →ₗ[ℝ] WithLp 2 (ℝ × Matrix.SymmFrobenius V) :=
    { toFun := fun X ↦ WithLp.toLp 2 (inner ℝ oneSymm X, graphMaskCLM Gᶜ X)
      map_add' := fun X Y ↦ (WithLp.equiv 2 _).injective (Prod.ext (inner_add_right _ _ _)
        (map_add _ _ _))
      map_smul' := fun r X ↦ (WithLp.equiv 2 _).injective (Prod.ext (real_inner_smul_right _ _ _)
        (map_smul _ _ _)) }
  let A := Alin.toContinuousLinearMap
  let b : WithLp 2 (ℝ × Matrix.SymmFrobenius V) := WithLp.toLp 2 (1, 0)
  let c : Matrix.SymmFrobenius V := -allOnesSymm
  have hadj : ∀ y : WithLp 2 (ℝ × Matrix.SymmFrobenius V),
      A.adjoint y = y.ofLp.1 • oneSymm + graphMaskCLM Gᶜ y.ofLp.2 := fun y ↦
    ext_inner_right ℝ fun X ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left]
      change inner ℝ y (WithLp.toLp 2 (inner ℝ oneSymm X, graphMaskCLM Gᶜ X)) =
        inner ℝ (y.ofLp.1 • oneSymm + graphMaskCLM Gᶜ y.ofLp.2) X
      rw [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial, inner_add_left,
        real_inner_smul_left, inner_graphMaskCLM_selfAdjoint]; ring
  have hprimal_iff : ∀ X : Matrix.SymmFrobenius V,
      X ∈ (ProperCone.psdCone V).primalFeasible A b ↔ X.toMatrix ∈ Gᶜ.lovaszThetaSet := by
    intro X
    rw [ProperCone.mem_primalFeasible_iff, ProperCone.mem_psdCone_iff,
      SimpleGraph.mem_lovaszThetaSet_iff]
    refine ⟨fun ⟨hpsd, hAX⟩ ↦ ⟨hpsd, ?_, ?_⟩, fun ⟨hpsd, htr, hzero⟩ ↦ ⟨hpsd, ?_⟩⟩
    · have h1 : inner ℝ oneSymm X = 1 := congrArg (fun z ↦ z.ofLp.1) hAX
      rwa [Matrix.SymmFrobenius.inner_eq_trace_mul,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.one_mul] at h1
    · intro u v huv
      have h2 : (graphMaskCLM Gᶜ X).toMatrix u v = 0 :=
        congrArg (fun z : WithLp 2 (ℝ × Matrix.SymmFrobenius V) ↦ z.ofLp.2.toMatrix u v) hAX
      rw [toMatrix_graphMaskCLM_apply] at h2; simpa [huv] using h2
    · refine (WithLp.equiv 2 _).injective (Prod.ext ?_ (Matrix.SymmFrobenius.ext fun u v ↦ ?_))
      · change inner ℝ oneSymm X = 1
        rwa [Matrix.SymmFrobenius.inner_eq_trace_mul,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.one_mul]
      · change (graphMaskCLM Gᶜ X).toMatrix u v = 0
        rw [toMatrix_graphMaskCLM_apply]
        split_ifs with huv
        · exact hzero u v huv
        · rfl
  have hc_inner : ∀ X : Matrix.SymmFrobenius V,
      inner ℝ c X = -∑ u : V, ∑ v : V, X.toMatrix u v := fun X ↦ by
    simp [c, allOnesSymm, allOnesMat, inner_neg_left, Matrix.SymmFrobenius.inner_eq_sum,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  have hopt : (ProperCone.psdCone V).primalOptVal A b c = ((-lovaszTheta Gᶜ : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨B, hB_mem, hB_sum⟩ := Gᶜ.exists_mem_lovaszThetaSet_eq_lovaszTheta
      have hB_symm : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB_mem.1.isHermitian
      let X : Matrix.SymmFrobenius V := Matrix.SymmFrobenius.ofIsSymm B hB_symm
      have hX_mem : X ∈ (ProperCone.psdCone V).primalFeasible A b := by
        rw [hprimal_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact hB_mem
      calc (ProperCone.psdCone V).primalOptVal A b c ≤ (inner ℝ c X : EReal) :=
            (ProperCone.psdCone V).primalOptVal_le_of_mem hX_mem
        _ = ((-lovaszTheta Gᶜ : ℝ) : EReal) := by
            rw [hc_inner, Matrix.SymmFrobenius.toMatrix_ofIsSymm, hB_sum]
    · rw [ProperCone.le_primalOptVal_iff]
      intro X hX
      rw [hc_inner, EReal.coe_le_coe_iff, neg_le_neg_iff]
      exact SimpleGraph.sum_le_lovaszTheta ((hprimal_iff X).mp hX)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hSlater : (ProperCone.psdCone V).HasPrimalSlater A b := by
    let X₀ : Matrix.SymmFrobenius V := (Fintype.card V : ℝ)⁻¹ • oneSymm
    have hX₀_mat : X₀.toMatrix = (Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ) := by
      simp [X₀, oneSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    exact ⟨X₀, ProperCone.mem_interior_psdCone_iff.mpr
      (hX₀_mat ▸ Matrix.PosDef.one.smul (inv_pos.mpr hn_pos)),
      ((hprimal_iff X₀).mpr (hX₀_mat ▸ Gᶜ.card_inv_smul_one_mem_lovaszThetaSet)).2⟩
  have hDual_ne : ((ProperCone.psdCone V).dualFeasible A c).Nonempty := by
    let y₀ : WithLp 2 (ℝ × Matrix.SymmFrobenius V) := WithLp.toLp 2 (-(Fintype.card V : ℝ), 0)
    refine ⟨y₀, ?_⟩
    rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone, ProperCone.mem_psdCone_iff,
      hadj]
    have hmat : (c - (y₀.ofLp.1 • oneSymm + graphMaskCLM Gᶜ y₀.ofLp.2)).toMatrix =
        (Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - allOnesMat := by
      ext u v
      simp only [c, y₀, oneSymm, allOnesSymm, map_sub, map_neg, map_add, map_smul, map_zero,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
    rw [hmat]; exact posSemidef_card_smul_one_sub_allOnes
  obtain ⟨y, hy_opt, hy_val⟩ := hSlater.exists_isDualOptimal_of_dualFeasible_nonempty hDual_ne
  have hy_feas : y ∈ (ProperCone.psdCone V).dualFeasible A c :=
    (ProperCone.isDualOptimal_iff.mp hy_opt).1
  rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone, ProperCone.mem_psdCone_iff,
    hadj] at hy_feas
  have hy1 : y.ofLp.1 = -lovaszTheta Gᶜ := by
    have hby : inner ℝ b y = y.ofLp.1 := by simp [b, WithLp.prod_inner_apply]
    rw [hby, hopt, EReal.coe_eq_coe_iff] at hy_val; exact hy_val
  refine exists_strict_of_psd_slack (le_max_left _ _) (le_max_right _ _) hy_feas
    (fun v ↦ ?_) (fun u v huv ↦ ?_)
  · have hPvv : (graphMaskCLM Gᶜ y.ofLp.2).toMatrix v v = 0 := by
      simp [toMatrix_graphMaskCLM_apply]
    simp only [c, hy1, oneSymm, allOnesSymm, allOnesMat, map_sub, map_neg, map_add, map_smul,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, Matrix.of_apply, hPvv,
      smul_eq_mul]; ring
  · have hnot_compl : ¬ Gᶜ.Adj u v := fun hc ↦ ((G.compl_adj u v).mp hc).2 huv
    have hPuv : (graphMaskCLM Gᶜ y.ofLp.2).toMatrix u v = 0 := by
      simp [toMatrix_graphMaskCLM_apply, hnot_compl]
    simp only [c, hy1, oneSymm, allOnesSymm, allOnesMat, map_sub, map_neg, map_add, map_smul,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (G.ne_of_adj huv), Matrix.of_apply,
      hPuv, smul_eq_mul]; ring

/-- **Karger–Motwani–Sudan Duality Theorem**: for any nonempty finite simple graph `G`,
`G.strictVectorChromaticNumber = max 2 (lovaszTheta Gᶜ)`. -/
theorem strictVectorChromaticNumber_eq_max_lovaszTheta_compl (G : SimpleGraph V) :
    G.strictVectorChromaticNumber = max 2 (lovaszTheta Gᶜ) := by
  refine le_antisymm ?_ (max_le G.two_le_strictVectorChromaticNumber
    G.lovaszTheta_compl_le_strictVectorChromaticNumber)
  obtain ⟨x, hx⟩ := G.exists_isStrictVectorColoring_max_lovaszTheta_compl
  exact strictVectorChromaticNumber_le_of_isStrictVectorColoring (le_max_left _ _) hx

/-- Dual form of Karger–Motwani–Sudan duality on the complement graph:
`Gᶜ.strictVectorChromaticNumber = max 2 (lovaszTheta G)`. -/
theorem strictVectorChromaticNumber_compl_eq_max_lovaszTheta (G : SimpleGraph V) :
    Gᶜ.strictVectorChromaticNumber = max 2 (lovaszTheta G) := by
  simpa using Gᶜ.strictVectorChromaticNumber_eq_max_lovaszTheta_compl

omit [Nonempty V] in
/-- Whenever `G ≠ ⊥` on a finite vertex set, `2 ≤ Gᶜ.schrijverTheta`. -/
theorem two_le_schrijverTheta_compl_of_ne_bot {G : SimpleGraph V} (hG : G ≠ ⊥) :
    2 ≤ Gᶜ.schrijverTheta := by
  classical
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra! h
    exact hG (SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext ⟨h u v, False.elim⟩))
  obtain ⟨u₀, v₀, huv₀⟩ := hex
  let s : Finset V := {u₀, v₀}
  have hs_card : (s.card : ℝ) = 2 := by exact_mod_cast Finset.card_pair (G.ne_of_adj huv₀)
  let f : V → ℝ := fun w ↦ if w ∈ s then 1 else 0
  let B : Matrix V V ℝ := (2 : ℝ)⁻¹ • Matrix.of fun a b ↦ ⟪f a, f b⟫_ℝ
  have hB_mem : B ∈ Gᶜ.schrijverThetaSet := by
    rw [SimpleGraph.mem_schrijverThetaSet_iff]
    refine ⟨(posSemidef_gram f).smul (by norm_num), ?_, ?_, ?_⟩
    · simp only [B, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.of_apply,
        RCLike.inner_apply, conj_trivial, smul_eq_mul, ← Finset.mul_sum]
      have hsum : (∑ w : V, f w * f w) = (s.card : ℝ) := by simp [f]
      rw [hsum, hs_card]; norm_num
    · intro a b hab
      simp only [B, Matrix.smul_apply, Matrix.of_apply, RCLike.inner_apply, conj_trivial,
        smul_eq_mul, f]
      by_cases ha : a ∈ s
      · have hb : b ∉ s := by
          intro hb
          have hnot_adj : ¬ G.Adj a b := ((G.compl_adj a b).mp hab).2
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact hab.ne rfl
          · rw [Finset.mem_singleton] at hb'; exact hnot_adj (hb' ▸ huv₀)
          · rw [Finset.mem_singleton] at ha'; exact hnot_adj (ha' ▸ G.adj_symm huv₀)
          · rw [Finset.mem_singleton] at ha' hb'; exact hab.ne (ha'.trans hb'.symm)
        simp [ha, hb]
      · simp [ha]
    · intro a b
      have hfa : 0 ≤ f a := by dsimp [f]; split_ifs <;> norm_num
      have hfb : 0 ≤ f b := by dsimp [f]; split_ifs <;> norm_num
      simp only [B, Matrix.smul_apply, Matrix.of_apply, RCLike.inner_apply, conj_trivial,
        smul_eq_mul]; positivity
  have hB_sum : (∑ a : V, ∑ b : V, B a b) = 2 := by
    simp only [B, Matrix.smul_apply, Matrix.of_apply, RCLike.inner_apply, conj_trivial,
      smul_eq_mul, ← Finset.mul_sum]
    have hsum2 : (∑ a : V, ∑ b : V, f b * f a) = (s.card : ℝ) * (s.card : ℝ) := by
      have h1 : (∑ a : V, ∑ b : V, f b * f a) = (∑ a : V, f a) * (∑ b : V, f b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
      rw [h1]; simp [f]
    rw [hsum2, hs_card]; norm_num
  exact hB_sum ▸ SimpleGraph.sum_le_schrijverTheta hB_mem

/-- Whenever `G ≠ ⊥` on a nonempty finite vertex set, `2 ≤ lovaszTheta Gᶜ`. -/
theorem two_le_lovaszTheta_compl_of_ne_bot {G : SimpleGraph V} (hG : G ≠ ⊥) :
    2 ≤ lovaszTheta Gᶜ :=
  (two_le_schrijverTheta_compl_of_ne_bot hG).trans Gᶜ.schrijverTheta_le_lovaszTheta

/-- Whenever `G ≠ ⊤` on a nonempty finite vertex set, `2 ≤ lovaszTheta G`. -/
theorem two_le_lovaszTheta_of_ne_top {G : SimpleGraph V} (hG : G ≠ ⊤) :
    2 ≤ lovaszTheta G := by
  have hc : Gᶜ ≠ ⊥ := fun h ↦ hG (by simpa using congrArg Compl.compl h)
  simpa using two_le_lovaszTheta_compl_of_ne_bot hc

/-- **Karger–Motwani–Sudan Duality (non-edgeless graphs)**: whenever `G ≠ ⊥`,
`G.strictVectorChromaticNumber = lovaszTheta Gᶜ`. -/
theorem strictVectorChromaticNumber_eq_lovaszTheta_compl {G : SimpleGraph V} (hG : G ≠ ⊥) :
    G.strictVectorChromaticNumber = lovaszTheta Gᶜ := by
  rw [G.strictVectorChromaticNumber_eq_max_lovaszTheta_compl,
    max_eq_right (two_le_lovaszTheta_compl_of_ne_bot hG)]

/-- **Karger–Motwani–Sudan Duality (non-complete graphs)**: whenever `G ≠ ⊤`,
`Gᶜ.strictVectorChromaticNumber = lovaszTheta G`. -/
theorem strictVectorChromaticNumber_compl_eq_lovaszTheta {G : SimpleGraph V} (hG : G ≠ ⊤) :
    Gᶜ.strictVectorChromaticNumber = lovaszTheta G := by
  rw [G.strictVectorChromaticNumber_compl_eq_max_lovaszTheta,
    max_eq_right (two_le_lovaszTheta_of_ne_top hG)]

/-- Attainment of a strict vector coloring of `G` (`G ≠ ⊥`) with parameter `lovaszTheta Gᶜ` in
`EuclideanSpace ℝ (Fin (Fintype.card V))`. -/
theorem exists_isStrictVectorColoring_lovaszTheta_compl {G : SimpleGraph V} (hG : G ≠ ⊥) :
    ∃ x : V → EuclideanSpace ℝ (Fin (Fintype.card V)),
      G.IsStrictVectorColoring (lovaszTheta Gᶜ) x := by
  rw [← strictVectorChromaticNumber_eq_lovaszTheta_compl hG]
  exact G.exists_isStrictVectorColoring_strictVectorChromaticNumber

/-- Attainment of a strict vector coloring of `Gᶜ` (`G ≠ ⊤`) with parameter `lovaszTheta G` in
`EuclideanSpace ℝ (Fin (Fintype.card V))`. -/
theorem exists_compl_isStrictVectorColoring_lovaszTheta {G : SimpleGraph V} (hG : G ≠ ⊤) :
    ∃ x : V → EuclideanSpace ℝ (Fin (Fintype.card V)),
      Gᶜ.IsStrictVectorColoring (lovaszTheta G) x := by
  rw [← strictVectorChromaticNumber_compl_eq_lovaszTheta hG]
  exact Gᶜ.exists_isStrictVectorColoring_strictVectorChromaticNumber

/-- For any nonempty finite graph `G` with at least one edge (`G ≠ ⊥`),
`G.vectorChromaticNumber ≤ lovaszTheta Gᶜ`. -/
theorem vectorChromaticNumber_le_lovaszTheta_compl {G : SimpleGraph V} (hG : G ≠ ⊥) :
    G.vectorChromaticNumber ≤ lovaszTheta Gᶜ :=
  G.vectorChromaticNumber_le_strictVectorChromaticNumber.trans
    (strictVectorChromaticNumber_eq_lovaszTheta_compl hG).le

private lemma posDef_one_add_inv_two_card_smul_adjMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ((1 : Matrix V V ℝ) + (2 * (Fintype.card V : ℝ))⁻¹ • G.adjMatrix ℝ).PosDef := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let δ : ℝ := (2 * n)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by positivity)
  let M₀ : Matrix V V ℝ := (1 : Matrix V V ℝ) + δ • G.adjMatrix ℝ
  have hsymm : M₀.IsSymm := Matrix.isSymm_one.add ((G.isSymm_adjMatrix (α := ℝ)).smul δ)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm.isHermitian, fun w hw ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hw
  have hw_sq_pos : 0 < ∑ u : V, w u ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hu₀)
      (Finset.single_le_sum (fun u _ ↦ sq_nonneg (w u)) (Finset.mem_univ u₀))
  have hpair : ∀ u v : V, -(w u ^ 2 + w v ^ 2) / 2 ≤ G.adjMatrix ℝ u v * (w u * w v) := by
    intro u v
    rw [SimpleGraph.adjMatrix_apply]; split_ifs
    · linarith [sq_nonneg (w u + w v)]
    · linarith [sq_nonneg (w u), sq_nonneg (w v)]
  have hadj_sum : -(n * ∑ u : V, w u ^ 2) ≤
      ∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * (w u * w v) := by
    have hsum_eq : (∑ u : V, ∑ v : V, -(w u ^ 2 + w v ^ 2) / 2) = -(n * ∑ u : V, w u ^ 2) := by
      have hexp : ∀ u v : V, -(w u ^ 2 + w v ^ 2) / 2 = -(1 / 2 : ℝ) * w u ^ 2 +
          -(1 / 2 : ℝ) * w v ^ 2 := fun u v ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
      dsimp only [n]; ring
    exact hsum_eq ▸ Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpair u v
  have hmulVec : ∀ u : V, (M₀ *ᵥ w) u = w u + δ * ∑ v : V, G.adjMatrix ℝ u v * w v := fun u ↦ by
    simp [M₀, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      Matrix.one_apply]
  have hquad : star w ⬝ᵥ (M₀ *ᵥ w) =
      (∑ u : V, w u ^ 2) + δ * ∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * (w u * w v) := by
    simp only [dotProduct, Pi.star_apply, star_trivial, hmulVec, mul_add, Finset.sum_add_distrib]
    refine congrArg₂ Add.add (Finset.sum_congr rfl fun u _ ↦ by ring) ?_
    simp_rw [← mul_assoc, mul_comm (w _) δ, mul_assoc, ← Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hquad]
  have h1 := mul_le_mul_of_nonneg_left hadj_sum hδ.le
  have h2 : δ * -(n * ∑ u : V, w u ^ 2) = -(1 / 2 : ℝ) * ∑ u : V, w u ^ 2 := by
    dsimp only [δ]; field_simp [hn.ne']
  linarith

/-- Strong conic duality existence of a vector coloring with parameter
`max 2 Gᶜ.schrijverTheta`. -/
theorem exists_isVectorColoring_max_schrijverTheta_compl (G : SimpleGraph V) :
    ∃ x : V → EuclideanSpace ℝ (Fin (Fintype.card V)),
      G.IsVectorColoring (max 2 Gᶜ.schrijverTheta) x := by
  classical
  let EdgeIdx := {p : V × V // G.Adj p.1 p.2}
  let K := (ProperCone.psdCone V).prodLp (ProperCone.nonnegOrthant EdgeIdx)
  let oneSymm : Matrix.SymmFrobenius V :=
    Matrix.SymmFrobenius.ofIsSymm (1 : Matrix V V ℝ) Matrix.isSymm_one
  let allOnesMat : Matrix V V ℝ := Matrix.of fun _ _ : V ↦ (1 : ℝ)
  let allOnesSymm : Matrix.SymmFrobenius V :=
    Matrix.SymmFrobenius.ofIsSymm allOnesMat (isSymm_allOnes V)
  let Qlin : Matrix.SymmFrobenius V →ₗ[ℝ] EuclideanSpace ℝ EdgeIdx :=
    { toFun := fun X ↦ WithLp.toLp 2 fun p : EdgeIdx ↦ X.toMatrix p.1.1 p.1.2
      map_add' := fun X Y ↦ PiLp.ext fun p ↦ by simp
      map_smul' := fun r X ↦ PiLp.ext fun p ↦ by simp }
  let Q : Matrix.SymmFrobenius V →L[ℝ] EuclideanSpace ℝ EdgeIdx := Qlin.toContinuousLinearMap
  let Alin : WithLp 2 (Matrix.SymmFrobenius V × EuclideanSpace ℝ EdgeIdx) →ₗ[ℝ]
      WithLp 2 (ℝ × WithLp 2 (Matrix.SymmFrobenius V × EuclideanSpace ℝ EdgeIdx)) :=
    { toFun := fun X ↦ WithLp.toLp 2
        (inner ℝ oneSymm X.ofLp.1, WithLp.toLp 2 (graphMaskCLM Gᶜ X.ofLp.1, Q X.ofLp.1 - X.ofLp.2))
      map_add' := fun X Y ↦ (WithLp.equiv 2 _).injective (Prod.ext (inner_add_right _ _ _)
        ((WithLp.equiv 2 _).injective (Prod.ext (map_add _ _ _) (by
          change Q (X.ofLp.1 + Y.ofLp.1) - (X.ofLp.2 + Y.ofLp.2) =
            (Q X.ofLp.1 - X.ofLp.2) + (Q Y.ofLp.1 - Y.ofLp.2)
          rw [map_add, sub_add_sub_comm]))))
      map_smul' := fun r X ↦ (WithLp.equiv 2 _).injective (Prod.ext (real_inner_smul_right _ _ _)
        ((WithLp.equiv 2 _).injective (Prod.ext (map_smul _ _ _) (by
          change Q (r • X.ofLp.1) - r • X.ofLp.2 = r • (Q X.ofLp.1 - X.ofLp.2)
          rw [map_smul, smul_sub])))) }
  let A := Alin.toContinuousLinearMap
  let b : WithLp 2 (ℝ × WithLp 2 (Matrix.SymmFrobenius V × EuclideanSpace ℝ EdgeIdx)) :=
    WithLp.toLp 2 (1, 0)
  let c : WithLp 2 (Matrix.SymmFrobenius V × EuclideanSpace ℝ EdgeIdx) :=
    WithLp.toLp 2 (-allOnesSymm, 0)
  let liftEdge : EuclideanSpace ℝ EdgeIdx → Matrix.SymmFrobenius V := fun z ↦
    ∑ p : EdgeIdx, (z.ofLp p / 2) • Matrix.SymmFrobenius.symmSingle p.1.1 p.1.2
  have hinner_Q : ∀ (z : EuclideanSpace ℝ EdgeIdx) (X : Matrix.SymmFrobenius V),
      inner ℝ z (Q X) = inner ℝ (liftEdge z) X := fun z X ↦ by
    rw [PiLp.inner_apply, sum_inner]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, real_inner_smul_left,
      Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (G.ne_of_adj p.2)]
    change X.toMatrix p.1.1 p.1.2 * z.ofLp p = z.ofLp p / 2 * (2 * X.toMatrix p.1.1 p.1.2)
    ring
  have hadj : ∀ y : WithLp 2 (ℝ × WithLp 2 (Matrix.SymmFrobenius V × EuclideanSpace ℝ EdgeIdx)),
      A.adjoint y = WithLp.toLp 2
        (y.ofLp.1 • oneSymm + graphMaskCLM Gᶜ y.ofLp.2.ofLp.1 + liftEdge y.ofLp.2.ofLp.2,
          -y.ofLp.2.ofLp.2) := fun y ↦
    ext_inner_right ℝ fun X ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left]
      change inner ℝ y (WithLp.toLp 2
        (inner ℝ oneSymm X.ofLp.1,
          WithLp.toLp 2 (graphMaskCLM Gᶜ X.ofLp.1, Q X.ofLp.1 - X.ofLp.2))) = _
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
        RCLike.inner_apply, conj_trivial, inner_sub_right, inner_graphMaskCLM_selfAdjoint,
        hinner_Q, inner_add_left, inner_add_left, real_inner_smul_left, inner_neg_left]; ring
  have hprimal_to_schrijver : ∀ X,
      X ∈ K.primalFeasible A b → X.ofLp.1.toMatrix ∈ Gᶜ.schrijverThetaSet := by
    intro X ⟨⟨hpsd, hnonneg⟩, hAX⟩
    rw [ProperCone.mem_psdCone_iff] at hpsd
    rw [ProperCone.mem_nonnegOrthant_iff] at hnonneg
    have h1 : inner ℝ oneSymm X.ofLp.1 = 1 := congrArg (fun z ↦ z.ofLp.1) hAX
    have h2 : ∀ u v, (graphMaskCLM Gᶜ X.ofLp.1).toMatrix u v = 0 := fun u v ↦
      congrArg (fun z : WithLp 2 (ℝ × WithLp 2 (Matrix.SymmFrobenius V × EuclideanSpace ℝ EdgeIdx))
        ↦ z.ofLp.2.ofLp.1.toMatrix u v) hAX
    have hQeq : Q X.ofLp.1 = X.ofLp.2 := sub_eq_zero.mp
      (congrArg (fun z : WithLp 2 (ℝ × WithLp 2 (Matrix.SymmFrobenius V × EuclideanSpace ℝ EdgeIdx))
        ↦ z.ofLp.2.ofLp.2) hAX)
    have hzero_compl : ∀ u v, Gᶜ.Adj u v → X.ofLp.1.toMatrix u v = 0 := by
      intro u v huv
      have h2' := h2 u v; rw [toMatrix_graphMaskCLM_apply] at h2'; simpa [huv] using h2'
    rw [SimpleGraph.mem_schrijverThetaSet_iff]
    refine ⟨hpsd, ?_, hzero_compl, fun u v ↦ ?_⟩
    · rwa [Matrix.SymmFrobenius.inner_eq_trace_mul,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.one_mul] at h1
    · by_cases huv : u = v
      · subst huv; exact hpsd.diag_nonneg
      · by_cases hadj_uv : G.Adj u v
        · have hqp : X.ofLp.1.toMatrix u v = X.ofLp.2.ofLp ⟨(u, v), hadj_uv⟩ :=
            congrArg (fun z : EuclideanSpace ℝ EdgeIdx ↦ z.ofLp ⟨(u, v), hadj_uv⟩) hQeq
          rw [hqp]; exact hnonneg ⟨(u, v), hadj_uv⟩
        · exact (hzero_compl u v ((G.compl_adj u v).mpr ⟨huv, hadj_uv⟩)).ge
  have hc_inner : ∀ X : WithLp 2 (Matrix.SymmFrobenius V × EuclideanSpace ℝ EdgeIdx),
      inner ℝ c X = -∑ u : V, ∑ v : V, X.ofLp.1.toMatrix u v := fun X ↦ by
    rw [WithLp.prod_inner_apply]
    simp [c, allOnesSymm, allOnesMat, inner_neg_left, Matrix.SymmFrobenius.inner_eq_sum,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  have hopt : K.primalOptVal A b c = ((-Gᶜ.schrijverTheta : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨B, hB_mem, hB_sum⟩ := Gᶜ.exists_mem_schrijverThetaSet_eq_schrijverTheta
      obtain ⟨hB_psd, _, hB_zero, hB_nonneg⟩ := SimpleGraph.mem_schrijverThetaSet_iff.mp hB_mem
      have hB_symm : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB_psd.isHermitian
      let X₁ : Matrix.SymmFrobenius V := Matrix.SymmFrobenius.ofIsSymm B hB_symm
      let X : WithLp 2 (Matrix.SymmFrobenius V × EuclideanSpace ℝ EdgeIdx) :=
        WithLp.toLp 2 (X₁, Q X₁)
      have hX₁_mat : X₁.toMatrix = B := Matrix.SymmFrobenius.toMatrix_ofIsSymm B hB_symm
      have hX_mem : X ∈ K.primalFeasible A b := by
        refine ⟨⟨ProperCone.mem_psdCone_iff.mpr (hX₁_mat ▸ hB_psd),
          ProperCone.mem_nonnegOrthant_iff.mpr fun p ↦ ?_⟩, ?_⟩
        · change 0 ≤ X₁.toMatrix p.1.1 p.1.2; rw [hX₁_mat]; exact hB_nonneg p.1.1 p.1.2
        · refine (WithLp.equiv 2 _).injective (Prod.ext ?_
            ((WithLp.equiv 2 _).injective (Prod.ext (Matrix.SymmFrobenius.ext fun u v ↦ ?_)
              (sub_self (Q X₁)))))
          · change inner ℝ oneSymm X₁ = 1
            rwa [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
              hX₁_mat, Matrix.one_mul]
          · change (graphMaskCLM Gᶜ X₁).toMatrix u v = 0
            rw [toMatrix_graphMaskCLM_apply, hX₁_mat]
            split_ifs with huv
            · exact hB_zero u v huv
            · rfl
      calc K.primalOptVal A b c ≤ (inner ℝ c X : EReal) := K.primalOptVal_le_of_mem hX_mem
        _ = ((-Gᶜ.schrijverTheta : ℝ) : EReal) := by
            rw [hc_inner]; change ((-∑ u : V, ∑ v : V, X₁.toMatrix u v : ℝ) : EReal) = _
            rw [hX₁_mat, hB_sum]
    · rw [ProperCone.le_primalOptVal_iff]
      intro X hX; rw [hc_inner, EReal.coe_le_coe_iff, neg_le_neg_iff]
      exact SimpleGraph.sum_le_schrijverTheta (hprimal_to_schrijver X hX)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hSlater : K.HasPrimalSlater A b := by
    let n : ℝ := (Fintype.card V : ℝ)
    let B₀ : Matrix V V ℝ := n⁻¹ • ((1 : Matrix V V ℝ) + (2 * n)⁻¹ • G.adjMatrix ℝ)
    have hB₀_symm : B₀.IsSymm :=
      (Matrix.isSymm_one.add ((G.isSymm_adjMatrix (α := ℝ)).smul _)).smul _
    let X₁ : Matrix.SymmFrobenius V := Matrix.SymmFrobenius.ofIsSymm B₀ hB₀_symm
    have hX₁_mat : X₁.toMatrix = B₀ := Matrix.SymmFrobenius.toMatrix_ofIsSymm B₀ hB₀_symm
    refine ⟨WithLp.toLp 2 (X₁, Q X₁), ?_, ?_⟩
    · rw [ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_psdCone_iff,
        ProperCone.mem_interior_nonnegOrthant_iff]
      refine ⟨?_, fun p ↦ ?_⟩
      · change X₁.toMatrix.PosDef; rw [hX₁_mat]
        exact (posDef_one_add_inv_two_card_smul_adjMatrix G).smul (inv_pos.mpr hn_pos)
      · change 0 < X₁.toMatrix p.1.1 p.1.2; rw [hX₁_mat]
        have hadj_one : G.adjMatrix ℝ p.1.1 p.1.2 = 1 := by
          simp [SimpleGraph.adjMatrix_apply, p.2]
        simp only [B₀, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne (G.ne_of_adj p.2),
          hadj_one, smul_eq_mul, mul_one, zero_add]
        exact mul_pos (inv_pos.mpr hn_pos) (inv_pos.mpr (by positivity))
    · refine (WithLp.equiv 2 _).injective (Prod.ext ?_
        ((WithLp.equiv 2 _).injective (Prod.ext (Matrix.SymmFrobenius.ext fun u v ↦ ?_)
          (sub_self (Q X₁)))))
      · change inner ℝ oneSymm X₁ = 1
        rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
          hX₁_mat, Matrix.one_mul]
        simp [B₀, Matrix.trace, n, hn_pos.ne']
      · change (graphMaskCLM Gᶜ X₁).toMatrix u v = 0
        rw [toMatrix_graphMaskCLM_apply, hX₁_mat]
        split_ifs with huv
        · simp [B₀, Matrix.one_apply_ne (Gᶜ.ne_of_adj huv), ((G.compl_adj u v).mp huv).2]
        · rfl
  have hK_selfDual : ProperCone.innerDual (K : Set _) = K :=
    ((ProperCone.isSelfDual_prodLp_iff).mpr
      ⟨ProperCone.isSelfDual_psdCone (n := V),
        ProperCone.isSelfDual_nonnegOrthant EdgeIdx⟩).innerDual_eq
  have hDual_ne : (K.dualFeasible A c).Nonempty := by
    let y₀ : WithLp 2 (ℝ × WithLp 2 (Matrix.SymmFrobenius V × EuclideanSpace ℝ EdgeIdx)) :=
      WithLp.toLp 2 (-(Fintype.card V : ℝ), 0)
    refine ⟨y₀, ?_⟩
    rw [ProperCone.mem_dualFeasible_iff, hK_selfDual, ProperCone.mem_prodLp_iff,
      ProperCone.mem_psdCone_iff, ProperCone.mem_nonnegOrthant_iff, hadj]
    have hlift0 : liftEdge y₀.ofLp.2.ofLp.2 = 0 := by
      change (∑ p : EdgeIdx, ((0 : EuclideanSpace ℝ EdgeIdx).ofLp p / 2) • _) = 0; simp
    refine ⟨?_, fun p ↦ by simp [c, y₀]⟩
    change (-allOnesSymm -
      (y₀.ofLp.1 • oneSymm + graphMaskCLM Gᶜ y₀.ofLp.2.ofLp.1 +
        liftEdge y₀.ofLp.2.ofLp.2)).toMatrix.PosSemidef
    have hmask0 : graphMaskCLM Gᶜ y₀.ofLp.2.ofLp.1 = 0 := map_zero _
    have hy₀1 : y₀.ofLp.1 = -(Fintype.card V : ℝ) := rfl
    have hmat : (-allOnesSymm -
        (y₀.ofLp.1 • oneSymm + graphMaskCLM Gᶜ y₀.ofLp.2.ofLp.1 +
          liftEdge y₀.ofLp.2.ofLp.2)).toMatrix =
        (Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - allOnesMat := by
      rw [hlift0, hmask0, hy₀1, add_zero, add_zero]; ext u v
      simp only [oneSymm, allOnesSymm, map_sub, map_neg, map_smul,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul]; ring
    rw [hmat]; exact posSemidef_card_smul_one_sub_allOnes
  obtain ⟨y, hy_opt, hy_val⟩ := hSlater.exists_isDualOptimal_of_dualFeasible_nonempty hDual_ne
  have hy_feas : y ∈ K.dualFeasible A c := (ProperCone.isDualOptimal_iff.mp hy_opt).1
  rw [ProperCone.mem_dualFeasible_iff, hK_selfDual, ProperCone.mem_prodLp_iff,
    ProperCone.mem_psdCone_iff, ProperCone.mem_nonnegOrthant_iff, hadj] at hy_feas
  obtain ⟨hy_psd, hy_z⟩ := hy_feas
  have hz_nonneg : ∀ p : EdgeIdx, 0 ≤ y.ofLp.2.ofLp.2.ofLp p := fun p ↦ by simpa [c] using hy_z p
  have hy1 : y.ofLp.1 = -Gᶜ.schrijverTheta := by
    have hby : inner ℝ b y = y.ofLp.1 := by simp [b, WithLp.prod_inner_apply]
    rw [hby, hopt, EReal.coe_eq_coe_iff] at hy_val; exact hy_val
  refine exists_vec_of_psd_slack (le_max_left _ _) (le_max_right _ _) hy_psd
    (fun v ↦ ?_) (fun u v huv ↦ ?_)
  · have hPvv : (graphMaskCLM Gᶜ y.ofLp.2.ofLp.1).toMatrix v v = 0 := by
      simp [toMatrix_graphMaskCLM_apply]
    have hZvv : (liftEdge y.ofLp.2.ofLp.2).toMatrix v v = 0 := by
      simp only [liftEdge, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hne_p : p.1.1 ≠ p.1.2 := G.ne_of_adj p.2
      have h0 : (Matrix.SymmFrobenius.symmSingle p.1.1 p.1.2).toMatrix v v = 0 := by
        rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
        split_ifs with h
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact False.elim (hne_p (h1.symm.trans h2))
          · exact False.elim (hne_p (h2.symm.trans h1))
        · rfl
      rw [h0, mul_zero]
    change (-allOnesSymm -
      (y.ofLp.1 • oneSymm + graphMaskCLM Gᶜ y.ofLp.2.ofLp.1 +
        liftEdge y.ofLp.2.ofLp.2)).toMatrix v v = Gᶜ.schrijverTheta - 1
    simp only [hy1, oneSymm, allOnesSymm, allOnesMat, map_sub, map_neg, map_add, map_smul,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, Matrix.of_apply, hPvv,
      hZvv, smul_eq_mul]; ring
  · have hnot_compl : ¬ Gᶜ.Adj u v := fun hc ↦ ((G.compl_adj u v).mp hc).2 huv
    have hPuv : (graphMaskCLM Gᶜ y.ofLp.2.ofLp.1).toMatrix u v = 0 := by
      simp [toMatrix_graphMaskCLM_apply, hnot_compl]
    have hZuv : 0 ≤ (liftEdge y.ofLp.2.ofLp.2).toMatrix u v := by
      simp only [liftEdge, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_nonneg fun p _ ↦ mul_nonneg (div_nonneg (hz_nonneg p) (by norm_num)) ?_
      rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]; split_ifs <;> norm_num
    change (-allOnesSymm -
      (y.ofLp.1 • oneSymm + graphMaskCLM Gᶜ y.ofLp.2.ofLp.1 +
        liftEdge y.ofLp.2.ofLp.2)).toMatrix u v ≤ -1
    simp only [hy1, oneSymm, allOnesSymm, allOnesMat, map_sub, map_neg, map_add, map_smul,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (G.ne_of_adj huv), Matrix.of_apply,
      hPuv, smul_eq_mul]; linarith

/-- **Karger–Motwani–Sudan / Schrijver Duality**: for any nonempty finite simple graph `G`,
`G.vectorChromaticNumber = max 2 Gᶜ.schrijverTheta`. -/
theorem vectorChromaticNumber_eq_max_schrijverTheta_compl (G : SimpleGraph V) :
    G.vectorChromaticNumber = max 2 Gᶜ.schrijverTheta := by
  refine le_antisymm ?_ (max_le G.two_le_vectorChromaticNumber
    G.schrijverTheta_compl_le_vectorChromaticNumber)
  obtain ⟨x, hx⟩ := G.exists_isVectorColoring_max_schrijverTheta_compl
  exact vectorChromaticNumber_le_of_isVectorColoring (le_max_left _ _) hx

/-- Dual form of vector chromatic duality on the complement graph:
`Gᶜ.vectorChromaticNumber = max 2 G.schrijverTheta`. -/
theorem vectorChromaticNumber_compl_eq_max_schrijverTheta (G : SimpleGraph V) :
    Gᶜ.vectorChromaticNumber = max 2 G.schrijverTheta := by
  simpa using Gᶜ.vectorChromaticNumber_eq_max_schrijverTheta_compl

/-- Whenever `G ≠ ⊥` on a nonempty finite vertex set,
`G.vectorChromaticNumber = Gᶜ.schrijverTheta`. -/
theorem vectorChromaticNumber_eq_schrijverTheta_compl {G : SimpleGraph V} (hG : G ≠ ⊥) :
    G.vectorChromaticNumber = Gᶜ.schrijverTheta := by
  rw [G.vectorChromaticNumber_eq_max_schrijverTheta_compl,
    max_eq_right (two_le_schrijverTheta_compl_of_ne_bot hG)]

end LovaszThetaDuality

section CompleteAndWitnesses

/-- For any finite type `V`, `(⊤ : SimpleGraph V).strictVectorChromaticNumber` equals
`max 2 (Fintype.card V : ℝ)`. -/
@[simp]
theorem strictVectorChromaticNumber_top (V : Type*) [Fintype V] :
    (⊤ : SimpleGraph V).strictVectorChromaticNumber = max 2 (Fintype.card V : ℝ) := by
  by_cases hne : Nonempty V
  · rw [strictVectorChromaticNumber_eq_max_lovaszTheta_compl, compl_top,
      SimpleGraph.lovaszTheta_bot]
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
    have hmax : max 2 (Fintype.card V : ℝ) = 2 := by rw [hcard]; norm_num
    rw [hmax]
    exact le_antisymm (hmax ▸ (⊤ : SimpleGraph V).strictVectorChromaticNumber_le_max_two_card)
      (⊤ : SimpleGraph V).two_le_strictVectorChromaticNumber

/-- For any finite type `V`, `(⊤ : SimpleGraph V).vectorChromaticNumber` equals
`max 2 (Fintype.card V : ℝ)`. -/
@[simp]
theorem vectorChromaticNumber_top (V : Type*) [Fintype V] :
    (⊤ : SimpleGraph V).vectorChromaticNumber = max 2 (Fintype.card V : ℝ) := by
  by_cases hne : Nonempty V
  · rw [vectorChromaticNumber_eq_max_schrijverTheta_compl, compl_top,
      SimpleGraph.schrijverTheta_bot]
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
    have hmax : max 2 (Fintype.card V : ℝ) = 2 := by rw [hcard]; norm_num
    rw [hmax]
    exact le_antisymm
      ((⊤ : SimpleGraph V).vectorChromaticNumber_le_strictVectorChromaticNumber.trans
        (hmax ▸ (⊤ : SimpleGraph V).strictVectorChromaticNumber_le_max_two_card))
      (⊤ : SimpleGraph V).two_le_vectorChromaticNumber

/-! ### Concrete finite graph witnesses (`Fin 2` and `Fin 3`) -/

/-- On `Fin 2` ($K_2$), the strict vector chromatic number equals `2`. -/
theorem strictVectorChromaticNumber_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).strictVectorChromaticNumber = 2 := by simp

/-- On `Fin 2` ($\overline{K_2}$), the strict vector chromatic number equals `2`. -/
theorem strictVectorChromaticNumber_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).strictVectorChromaticNumber = 2 :=
  strictVectorChromaticNumber_bot (Fin 2)

/-- On `Fin 3` ($K_3$), the strict vector chromatic number equals `3`. -/
theorem strictVectorChromaticNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).strictVectorChromaticNumber = 3 := by
  rw [strictVectorChromaticNumber_top]; norm_num

/-- On `Fin 3` ($K_3$), the vector chromatic number equals `3`. -/
theorem vectorChromaticNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).vectorChromaticNumber = 3 := by
  rw [vectorChromaticNumber_top]; norm_num

end CompleteAndWitnesses

end SimpleGraph
