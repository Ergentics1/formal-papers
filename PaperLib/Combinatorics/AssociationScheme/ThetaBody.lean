module

public import PaperLib.Combinatorics.AssociationScheme.ThetaHierarchy

import PaperLib.Optimization.Convex.FenchelRockafellar
import PaperLib.Analysis.Variational.InfimalConvolution
import PaperLib.Optimization.Conic.SemidefiniteCone
import Mathlib.Analysis.Matrix.Order

/-!
# The Lovász, Schrijver, and Szegedy $\vartheta$-Bodies and Antiblocking Duality

This module develops graph semidefinite cones, the three $\vartheta$-bodies $\mathrm{TH}(G)$,
$\mathrm{TH}'(G)$, and $\mathrm{TH}^+(G)$, weighted $\vartheta$-functions, and their exact
antiblocking dualities on finite simple graphs:

1. **Graph PSD cones**: `SimpleGraph.lovaszCone`, `SimpleGraph.schrijverCone`, and
   `SimpleGraph.szegedyCone`, with closedness, convexity, cone closure, inclusion of nonnegative
   diagonal matrices, and invariance under nonnegative diagonal congruence.
2. **Graph $\vartheta$-bodies**: `SimpleGraph.thetaBody`, `SimpleGraph.schrijverThetaBody`, and
   `SimpleGraph.szegedyThetaBody`, with `G.schrijverThetaBody ⊆ G.thetaBody ⊆ G.szegedyThetaBody`.
3. **Weighted $\vartheta$-functions & support-function representation**:
   `SimpleGraph.weightedLovaszTheta`, `SimpleGraph.weightedSchrijverTheta`, and
   `SimpleGraph.weightedSzegedyTheta`, agreeing with `lovaszTheta`, `schrijverTheta`, and
   `szegedyTheta` at the all-ones weight, attaining their suprema on compact spectraplices, and
   coinciding with the support functions of the corresponding $\vartheta$-bodies on `ℝ₊^V`,
   yielding monotonicity, positive homogeneity, and subadditivity.
4. **Fenchel–PSD strong duality & antiblocking identities**: exact antiblocking dualities
   `SimpleGraph.mem_thetaBody_compl_iff`, `SimpleGraph.mem_szegedyThetaBody_compl_iff`, and
   `SimpleGraph.mem_schrijverThetaBody_compl_iff` via Fenchel–Rockafellar strong duality on
   `Matrix.SymmFrobenius V`.
5. **Non-vacuity witnesses on `Fin 2`**: explicit separation of `⊤` and `⊥` in `thetaBody` and
   exact formulas for `weightedLovaszTheta` on `⊤` and `⊥`.

## Main declarations

* `SimpleGraph.lovaszCone`, `SimpleGraph.schrijverCone`, `SimpleGraph.szegedyCone`,
  `SimpleGraph.thetaBody`, `SimpleGraph.schrijverThetaBody`, `SimpleGraph.szegedyThetaBody`.
* `SimpleGraph.weightedLovaszTheta`, `SimpleGraph.weightedSchrijverTheta`,
  `SimpleGraph.weightedSzegedyTheta`, `SimpleGraph.weightedLovaszTheta_eq_sSup_thetaBody`,
  `SimpleGraph.weightedSchrijverTheta_eq_sSup_schrijverThetaBody`,
  `SimpleGraph.weightedSzegedyTheta_eq_sSup_szegedyThetaBody`.
* `SimpleGraph.mem_thetaBody_compl_iff`, `SimpleGraph.mem_szegedyThetaBody_compl_iff`,
  `SimpleGraph.mem_schrijverThetaBody_compl_iff`.
-/

@[expose] public section

open scoped Finset Matrix

namespace SimpleGraph

open PaperLib.SimpleGraph (lovaszTheta)

/-! ### Graph positive-semidefinite cones -/

section GraphConesBasic
variable {V : Type*}

/-- The Lovász PSD cone of `G`: real PSD matrices vanishing on all edges of `G`. -/
def lovaszCone (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {X | X.PosSemidef ∧ ∀ u v, G.Adj u v → X u v = 0}

/-- Definitional unfolding of `SimpleGraph.lovaszCone`. -/
theorem lovaszCone_def (G : SimpleGraph V) :
    G.lovaszCone = {X | X.PosSemidef ∧ ∀ u v, G.Adj u v → X u v = 0} := rfl

@[simp, grind =] theorem mem_lovaszCone_iff {G : SimpleGraph V} {X : Matrix V V ℝ} :
    X ∈ G.lovaszCone ↔ X.PosSemidef ∧ ∀ u v, G.Adj u v → X u v = 0 := Iff.rfl

/-- The Schrijver PSD cone of `G`: entrywise-nonnegative real PSD matrices vanishing on edges. -/
def schrijverCone (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {X | X.PosSemidef ∧ (∀ u v, 0 ≤ X u v) ∧ ∀ u v, G.Adj u v → X u v = 0}

/-- Definitional unfolding of `SimpleGraph.schrijverCone`. -/
theorem schrijverCone_def (G : SimpleGraph V) :
    G.schrijverCone = {X | X.PosSemidef ∧ (∀ u v, 0 ≤ X u v) ∧ ∀ u v, G.Adj u v → X u v = 0} := rfl

@[simp, grind =] theorem mem_schrijverCone_iff {G : SimpleGraph V} {X : Matrix V V ℝ} :
    X ∈ G.schrijverCone ↔
      X.PosSemidef ∧ (∀ u v, 0 ≤ X u v) ∧ ∀ u v, G.Adj u v → X u v = 0 := Iff.rfl

/-- The Szegedy PSD cone of `G`: real PSD matrices that are nonpositive on all edges of `G`. -/
def szegedyCone (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {X | X.PosSemidef ∧ ∀ u v, G.Adj u v → X u v ≤ 0}

/-- Definitional unfolding of `SimpleGraph.szegedyCone`. -/
theorem szegedyCone_def (G : SimpleGraph V) :
    G.szegedyCone = {X | X.PosSemidef ∧ ∀ u v, G.Adj u v → X u v ≤ 0} := rfl

@[simp, grind =] theorem mem_szegedyCone_iff {G : SimpleGraph V} {X : Matrix V V ℝ} :
    X ∈ G.szegedyCone ↔ X.PosSemidef ∧ ∀ u v, G.Adj u v → X u v ≤ 0 := Iff.rfl

/-- Schrijver's PSD cone is contained in Lovász's PSD cone. -/
theorem schrijverCone_subset_lovaszCone (G : SimpleGraph V) : G.schrijverCone ⊆ G.lovaszCone :=
  fun _ ⟨hpsd, _, hadj⟩ ↦ ⟨hpsd, hadj⟩

/-- Lovász's PSD cone is contained in Szegedy's PSD cone. -/
theorem lovaszCone_subset_szegedyCone (G : SimpleGraph V) : G.lovaszCone ⊆ G.szegedyCone :=
  fun _ ⟨hpsd, hadj⟩ ↦ ⟨hpsd, fun u v huv ↦ (hadj u v huv).le⟩

/-- `G.lovaszCone` is closed in `Matrix V V ℝ`. -/
theorem isClosed_lovaszCone (G : SimpleGraph V) : IsClosed G.lovaszCone := by
  have hadj : IsClosed {X : Matrix V V ℝ | ∀ u v, G.Adj u v → X u v = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_id.matrix_elem u v) continuous_const
  exact isClosed_setOfPred_posSemidef.inter hadj

/-- `G.schrijverCone` is closed in `Matrix V V ℝ`. -/
theorem isClosed_schrijverCone (G : SimpleGraph V) : IsClosed G.schrijverCone := by
  have hnn : IsClosed {X : Matrix V V ℝ | ∀ u v, 0 ≤ X u v} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
      isClosed_le continuous_const (continuous_id.matrix_elem u v)
  have heq : G.schrijverCone = G.lovaszCone ∩ {X : Matrix V V ℝ | ∀ u v, 0 ≤ X u v} := by
    ext X; simp [mem_schrijverCone_iff, mem_lovaszCone_iff]; tauto
  exact heq ▸ G.isClosed_lovaszCone.inter hnn

/-- `G.szegedyCone` is closed in `Matrix V V ℝ`. -/
theorem isClosed_szegedyCone (G : SimpleGraph V) : IsClosed G.szegedyCone := by
  have hadj : IsClosed {X : Matrix V V ℝ | ∀ u v, G.Adj u v → X u v ≤ 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_id.matrix_elem u v) continuous_const
  exact isClosed_setOfPred_posSemidef.inter hadj

/-- Zero belongs to `G.lovaszCone`. -/
theorem zero_mem_lovaszCone (G : SimpleGraph V) : (0 : Matrix V V ℝ) ∈ G.lovaszCone :=
  ⟨Matrix.PosSemidef.zero, fun _ _ _ ↦ rfl⟩

/-- `G.lovaszCone` is closed under addition. -/
theorem add_mem_lovaszCone {G : SimpleGraph V} {X Y : Matrix V V ℝ}
    (hX : X ∈ G.lovaszCone) (hY : Y ∈ G.lovaszCone) : X + Y ∈ G.lovaszCone :=
  ⟨hX.1.add hY.1, fun u v huv ↦ by simp [hX.2 u v huv, hY.2 u v huv]⟩

/-- `G.lovaszCone` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_lovaszCone {G : SimpleGraph V} {c : ℝ} {X : Matrix V V ℝ}
    (hc : 0 ≤ c) (hX : X ∈ G.lovaszCone) : c • X ∈ G.lovaszCone :=
  ⟨hX.1.smul hc, fun u v huv ↦ by simp [hX.2 u v huv]⟩

/-- `G.lovaszCone` is convex. -/
theorem convex_lovaszCone (G : SimpleGraph V) : Convex ℝ G.lovaszCone :=
  fun _ hX _ hY _ _ ha hb _ ↦ add_mem_lovaszCone (smul_mem_lovaszCone ha hX)
    (smul_mem_lovaszCone hb hY)

/-- Zero belongs to `G.schrijverCone`. -/
theorem zero_mem_schrijverCone (G : SimpleGraph V) : (0 : Matrix V V ℝ) ∈ G.schrijverCone :=
  ⟨Matrix.PosSemidef.zero, fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩

/-- `G.schrijverCone` is closed under addition. -/
theorem add_mem_schrijverCone {G : SimpleGraph V} {X Y : Matrix V V ℝ}
    (hX : X ∈ G.schrijverCone) (hY : Y ∈ G.schrijverCone) : X + Y ∈ G.schrijverCone :=
  ⟨hX.1.add hY.1, fun u v ↦ add_nonneg (hX.2.1 u v) (hY.2.1 u v),
    fun u v huv ↦ by simp [hX.2.2 u v huv, hY.2.2 u v huv]⟩

/-- `G.schrijverCone` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_schrijverCone {G : SimpleGraph V} {c : ℝ} {X : Matrix V V ℝ}
    (hc : 0 ≤ c) (hX : X ∈ G.schrijverCone) : c • X ∈ G.schrijverCone :=
  ⟨hX.1.smul hc, fun u v ↦ mul_nonneg hc (hX.2.1 u v),
    fun u v huv ↦ by simp [hX.2.2 u v huv]⟩

/-- `G.schrijverCone` is convex. -/
theorem convex_schrijverCone (G : SimpleGraph V) : Convex ℝ G.schrijverCone :=
  fun _ hX _ hY _ _ ha hb _ ↦ add_mem_schrijverCone (smul_mem_schrijverCone ha hX)
    (smul_mem_schrijverCone hb hY)

/-- Zero belongs to `G.szegedyCone`. -/
theorem zero_mem_szegedyCone (G : SimpleGraph V) : (0 : Matrix V V ℝ) ∈ G.szegedyCone :=
  ⟨Matrix.PosSemidef.zero, fun _ _ _ ↦ le_rfl⟩

/-- `G.szegedyCone` is closed under addition. -/
theorem add_mem_szegedyCone {G : SimpleGraph V} {X Y : Matrix V V ℝ}
    (hX : X ∈ G.szegedyCone) (hY : Y ∈ G.szegedyCone) : X + Y ∈ G.szegedyCone :=
  ⟨hX.1.add hY.1, fun u v huv ↦ add_nonpos (hX.2 u v huv) (hY.2 u v huv)⟩

/-- `G.szegedyCone` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_szegedyCone {G : SimpleGraph V} {c : ℝ} {X : Matrix V V ℝ}
    (hc : 0 ≤ c) (hX : X ∈ G.szegedyCone) : c • X ∈ G.szegedyCone :=
  ⟨hX.1.smul hc, fun u v huv ↦ mul_nonpos_of_nonneg_of_nonpos hc (hX.2 u v huv)⟩

/-- `G.szegedyCone` is convex. -/
theorem convex_szegedyCone (G : SimpleGraph V) : Convex ℝ G.szegedyCone :=
  fun _ hX _ hY _ _ ha hb _ ↦ add_mem_szegedyCone (smul_mem_szegedyCone ha hX)
    (smul_mem_szegedyCone hb hY)

/-- Every nonnegative diagonal matrix belongs to `G.schrijverCone`. -/
theorem diagonal_mem_schrijverCone [DecidableEq V] (G : SimpleGraph V) {d : V → ℝ}
    (hd : ∀ i, 0 ≤ d i) : Matrix.diagonal d ∈ G.schrijverCone :=
  ⟨Matrix.posSemidef_diagonal_iff.mpr hd,
    fun u v ↦ by by_cases huv : u = v <;> simp [huv, hd],
    fun u v huv ↦ by simp [G.ne_of_adj huv]⟩

/-- Every nonnegative diagonal matrix belongs to `G.lovaszCone`. -/
theorem diagonal_mem_lovaszCone [DecidableEq V] (G : SimpleGraph V) {d : V → ℝ}
    (hd : ∀ i, 0 ≤ d i) : Matrix.diagonal d ∈ G.lovaszCone :=
  G.schrijverCone_subset_lovaszCone (G.diagonal_mem_schrijverCone hd)

/-- Every nonnegative diagonal matrix belongs to `G.szegedyCone`. -/
theorem diagonal_mem_szegedyCone [DecidableEq V] (G : SimpleGraph V) {d : V → ℝ}
    (hd : ∀ i, 0 ≤ d i) : Matrix.diagonal d ∈ G.szegedyCone :=
  G.lovaszCone_subset_szegedyCone (G.diagonal_mem_lovaszCone hd)

end GraphConesBasic

section GraphConesCongruence
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma posSemidef_diagonal_mul_mul_diagonal {X : Matrix V V ℝ} (hX : X.PosSemidef)
    (d : V → ℝ) : (Matrix.diagonal d * X * Matrix.diagonal d).PosSemidef := by
  have hd : (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by
    ext i j; by_cases h : i = j <;> simp [h, eq_comm]
  simpa only [hd] using hX.conjTranspose_mul_mul_same (Matrix.diagonal d)

/-- `G.lovaszCone` is invariant under diagonal congruence `D * X * D`. -/
theorem diagonal_mul_mul_diagonal_mem_lovaszCone {G : SimpleGraph V} {X : Matrix V V ℝ}
    (hX : X ∈ G.lovaszCone) (d : V → ℝ) :
    Matrix.diagonal d * X * Matrix.diagonal d ∈ G.lovaszCone :=
  ⟨posSemidef_diagonal_mul_mul_diagonal hX.1 d, fun u v huv ↦ by
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hX.2 u v huv]⟩

/-- `G.schrijverCone` is invariant under nonnegative diagonal congruence `D * X * D`. -/
theorem diagonal_mul_mul_diagonal_mem_schrijverCone {G : SimpleGraph V} {X : Matrix V V ℝ}
    (hX : X ∈ G.schrijverCone) {d : V → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Matrix.diagonal d * X * Matrix.diagonal d ∈ G.schrijverCone :=
  ⟨posSemidef_diagonal_mul_mul_diagonal hX.1 d,
    fun u v ↦ by
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
      exact mul_nonneg (mul_nonneg (hd u) (hX.2.1 u v)) (hd v),
    fun u v huv ↦ by simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hX.2.2 u v huv]⟩

/-- `G.szegedyCone` is invariant under nonnegative diagonal congruence `D * X * D`. -/
theorem diagonal_mul_mul_diagonal_mem_szegedyCone {G : SimpleGraph V} {X : Matrix V V ℝ}
    (hX : X ∈ G.szegedyCone) {d : V → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Matrix.diagonal d * X * Matrix.diagonal d ∈ G.szegedyCone :=
  ⟨posSemidef_diagonal_mul_mul_diagonal hX.1 d, fun u v huv ↦ by
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hd u) (hX.2 u v huv))
      (hd v)⟩

end GraphConesCongruence

/-! ### The Lovász, Schrijver, and Szegedy $\vartheta$-bodies -/

section ThetaBodies
variable {V : Type*}

/-- The **Lovász $\vartheta$-body** $\mathrm{TH}(G)$: nonnegative vectors `x : V → ℝ` admitting
`X ∈ G.lovaszCone` with `X.diag = x` and `X - x xᵀ ⪰ 0`. -/
def thetaBody (G : SimpleGraph V) : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∃ X ∈ G.lovaszCone, X.diag = x ∧ (X - Matrix.vecMulVec x x).PosSemidef}

/-- Definitional unfolding of `SimpleGraph.thetaBody`. -/
theorem thetaBody_def (G : SimpleGraph V) :
    G.thetaBody =
      {x | (∀ i, 0 ≤ x i) ∧
        ∃ X ∈ G.lovaszCone, X.diag = x ∧ (X - Matrix.vecMulVec x x).PosSemidef} := rfl

@[simp, grind =] theorem mem_thetaBody_iff {G : SimpleGraph V} {x : V → ℝ} :
    x ∈ G.thetaBody ↔
      (∀ i, 0 ≤ x i) ∧
        ∃ X ∈ G.lovaszCone, X.diag = x ∧ (X - Matrix.vecMulVec x x).PosSemidef := Iff.rfl

/-- The **Schrijver $\vartheta'$-body** $\mathrm{TH}'(G)$. -/
def schrijverThetaBody (G : SimpleGraph V) : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∃ X ∈ G.schrijverCone, X.diag = x ∧ (X - Matrix.vecMulVec x x).PosSemidef}

/-- Definitional unfolding of `SimpleGraph.schrijverThetaBody`. -/
theorem schrijverThetaBody_def (G : SimpleGraph V) :
    G.schrijverThetaBody =
      {x | (∀ i, 0 ≤ x i) ∧
        ∃ X ∈ G.schrijverCone, X.diag = x ∧ (X - Matrix.vecMulVec x x).PosSemidef} := rfl

@[simp, grind =] theorem mem_schrijverThetaBody_iff {G : SimpleGraph V} {x : V → ℝ} :
    x ∈ G.schrijverThetaBody ↔
      (∀ i, 0 ≤ x i) ∧
        ∃ X ∈ G.schrijverCone, X.diag = x ∧ (X - Matrix.vecMulVec x x).PosSemidef := Iff.rfl

/-- The **Szegedy $\vartheta^+$-body** $\mathrm{TH}^+(G)$. -/
def szegedyThetaBody (G : SimpleGraph V) : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∃ X ∈ G.szegedyCone, X.diag = x ∧ (X - Matrix.vecMulVec x x).PosSemidef}

/-- Definitional unfolding of `SimpleGraph.szegedyThetaBody`. -/
theorem szegedyThetaBody_def (G : SimpleGraph V) :
    G.szegedyThetaBody =
      {x | (∀ i, 0 ≤ x i) ∧
        ∃ X ∈ G.szegedyCone, X.diag = x ∧ (X - Matrix.vecMulVec x x).PosSemidef} := rfl

@[simp, grind =] theorem mem_szegedyThetaBody_iff {G : SimpleGraph V} {x : V → ℝ} :
    x ∈ G.szegedyThetaBody ↔
      (∀ i, 0 ≤ x i) ∧
        ∃ X ∈ G.szegedyCone, X.diag = x ∧ (X - Matrix.vecMulVec x x).PosSemidef := Iff.rfl

/-- Hierarchy inclusion `G.schrijverThetaBody ⊆ G.thetaBody`. -/
theorem schrijverThetaBody_subset_thetaBody (G : SimpleGraph V) :
    G.schrijverThetaBody ⊆ G.thetaBody :=
  fun _ ⟨hnn, X, hX, hdiag, hpsd⟩ ↦ ⟨hnn, X, G.schrijverCone_subset_lovaszCone hX, hdiag, hpsd⟩

/-- Hierarchy inclusion `G.thetaBody ⊆ G.szegedyThetaBody`. -/
theorem thetaBody_subset_szegedyThetaBody (G : SimpleGraph V) :
    G.thetaBody ⊆ G.szegedyThetaBody :=
  fun _ ⟨hnn, X, hX, hdiag, hpsd⟩ ↦ ⟨hnn, X, G.lovaszCone_subset_szegedyCone hX, hdiag, hpsd⟩

/-- Zero belongs to `G.schrijverThetaBody`. -/
theorem zero_mem_schrijverThetaBody (G : SimpleGraph V) : (0 : V → ℝ) ∈ G.schrijverThetaBody :=
  ⟨fun _ ↦ le_rfl, 0, G.zero_mem_schrijverCone, rfl, by
    simpa [Matrix.vecMulVec_zero] using Matrix.PosSemidef.zero⟩

/-- Zero belongs to `G.thetaBody`. -/
theorem zero_mem_thetaBody (G : SimpleGraph V) : (0 : V → ℝ) ∈ G.thetaBody :=
  G.schrijverThetaBody_subset_thetaBody G.zero_mem_schrijverThetaBody

/-- Zero belongs to `G.szegedyThetaBody`. -/
theorem zero_mem_szegedyThetaBody (G : SimpleGraph V) : (0 : V → ℝ) ∈ G.szegedyThetaBody :=
  G.thetaBody_subset_szegedyThetaBody G.zero_mem_thetaBody

private lemma coord_le_one_of_diag_sub_vecMulVec_psd {x : V → ℝ} {X : Matrix V V ℝ}
    (hdiag : X.diag = x) (hsub : (X - Matrix.vecMulVec x x).PosSemidef) (i : V) : x i ≤ 1 := by
  have hq : 0 ≤ (X - Matrix.vecMulVec x x) i i := hsub.diag_nonneg
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply,
    show X i i = x i from congr_fun hdiag i] at hq
  nlinarith

end ThetaBodies

/-! ### Weighted $\vartheta$-functions and support-function representation -/

section WeightedThetaHelpers
variable {V : Type*} [Fintype V]

private lemma continuous_weightedObj (w : V → ℝ) :
    Continuous (fun X : Matrix V V ℝ ↦
      ∑ u : V, ∑ v : V, Real.sqrt (w u) * X u v * Real.sqrt (w v)) :=
  continuous_finsetSum _ fun u _ ↦ continuous_finsetSum _ fun v _ ↦
    (continuous_const.mul (continuous_id.matrix_elem u v)).mul continuous_const

private lemma weightedObj_eq_dotProduct_mulVec (w : V → ℝ) (X : Matrix V V ℝ) :
    (∑ u : V, ∑ v : V, Real.sqrt (w u) * X u v * Real.sqrt (w v)) =
      (fun u ↦ Real.sqrt (w u)) ⬝ᵥ (X *ᵥ fun v ↦ Real.sqrt (w v)) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

private lemma exists_mem_eq_sSup_weightedObj {S : Set (Matrix V V ℝ)}
    (hK : IsCompact S) (hne : S.Nonempty) (w : V → ℝ) :
    ∃ B ∈ S, (∑ u : V, ∑ v : V, Real.sqrt (w u) * B u v * Real.sqrt (w v)) =
      sSup ((fun X : Matrix V V ℝ ↦ ∑ u, ∑ v, Real.sqrt (w u) * X u v * Real.sqrt (w v)) '' S) := by
  obtain ⟨B, hB, hmax⟩ := hK.exists_isMaxOn hne (continuous_weightedObj w).continuousOn
  exact ⟨B, hB, le_antisymm
    (le_csSup (hK.bddAbove_image (continuous_weightedObj w).continuousOn) ⟨B, hB, rfl⟩)
    (csSup_le (hne.image _) (by rintro _ ⟨B', hB', rfl⟩; exact hmax hB'))⟩

private lemma sSup_weightedObj_nonneg {S : Set (Matrix V V ℝ)}
    (hK : IsCompact S) (hpsd : ∀ B ∈ S, B.PosSemidef) (w : V → ℝ) :
    0 ≤ sSup ((fun X : Matrix V V ℝ ↦
      ∑ u, ∑ v, Real.sqrt (w u) * X u v * Real.sqrt (w v)) '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨B, hB⟩
  · simp
  · have hnn : 0 ≤ ∑ u : V, ∑ v : V, Real.sqrt (w u) * B u v * Real.sqrt (w v) := by
      rw [weightedObj_eq_dotProduct_mulVec]
      simpa only [star_trivial] using (hpsd B hB).dotProduct_mulVec_nonneg (fun u ↦ Real.sqrt (w u))
    exact hnn.trans (le_csSup (hK.bddAbove_image (continuous_weightedObj w).continuousOn)
      ⟨B, hB, rfl⟩)

private lemma sSup_weightedObj_eq_zero_of_isEmpty [IsEmpty V] {S : Set (Matrix V V ℝ)}
    (htr : ∀ B ∈ S, B.trace = 1) (w : V → ℝ) :
    sSup ((fun X : Matrix V V ℝ ↦
      ∑ u, ∑ v, Real.sqrt (w u) * X u v * Real.sqrt (w v)) '' S) = 0 := by
  have hS : S = ∅ := Set.eq_empty_of_forall_notMem fun B hB ↦ by
    have := htr B hB; simp [Matrix.trace] at this
  simp [hS]

private lemma sSup_weightedObj_smul {S : Set (Matrix V V ℝ)} (w : V → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    sSup ((fun X : Matrix V V ℝ ↦
        ∑ u, ∑ v, Real.sqrt ((c • w) u) * X u v * Real.sqrt ((c • w) v)) '' S) =
      c * sSup ((fun X : Matrix V V ℝ ↦
        ∑ u, ∑ v, Real.sqrt (w u) * X u v * Real.sqrt (w v)) '' S) := by
  open scoped Pointwise in
  have himg : ((fun X : Matrix V V ℝ ↦
        ∑ u, ∑ v, Real.sqrt ((c • w) u) * X u v * Real.sqrt ((c • w) v)) '' S) =
      c • ((fun X : Matrix V V ℝ ↦
        ∑ u, ∑ v, Real.sqrt (w u) * X u v * Real.sqrt (w v)) '' S) := by
    rw [← Set.image_smul, Set.image_image]
    refine Set.image_congr fun X _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Real.sqrt_mul hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    calc Real.sqrt c * Real.sqrt (w u) * X u v * (Real.sqrt c * Real.sqrt (w v))
      _ = (Real.sqrt c * Real.sqrt c) * (Real.sqrt (w u) * X u v * Real.sqrt (w v)) := by ring
      _ = c * (Real.sqrt (w u) * X u v * Real.sqrt (w v)) := by rw [Real.mul_self_sqrt hc]
  rw [himg, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

private lemma dotProduct_vecMulVec_mulVec (u y : V → ℝ) :
    u ⬝ᵥ (Matrix.vecMulVec y y *ᵥ u) = (u ⬝ᵥ y) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
  calc ∑ i, u i * ∑ j, y i * y j * u j
    _ = ∑ i, (u i * y i) * ∑ j, u j * y j := Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i, u i * y i) * ∑ j, u j * y j := (Finset.sum_mul _ _ _).symm

/-- Cauchy–Schwarz rank-one bound for real PSD `Y`: `t = v ⬝ᵥ (Y *ᵥ v) > 0 → Y - t⁻¹ y yᵀ ⪰ 0`. -/
private lemma posSemidef_sub_inv_smul_vecMulVec_mulVec {Y : Matrix V V ℝ} (hY : Y.PosSemidef)
    (v : V → ℝ) {t : ℝ} (ht_eq : t = v ⬝ᵥ (Y *ᵥ v)) (ht : 0 < t) :
    (Y - t⁻¹ • Matrix.vecMulVec (Y *ᵥ v) (Y *ᵥ v)).PosSemidef := by
  set y : V → ℝ := Y *ᵥ v
  have h_herm : (Y - t⁻¹ • Matrix.vecMulVec y y).IsHermitian :=
    hY.isHermitian.sub ((Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.IsSymm.ext fun _ _ ↦ by simp [Matrix.vecMulVec_apply, mul_comm])).smul
        (IsSelfAdjoint.all _))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h_herm fun u ↦ ?_
  have hcomm : v ⬝ᵥ (Y *ᵥ u) = u ⬝ᵥ y := by
    simpa [star_trivial, dotProduct_comm, y] using hY.isHermitian.star_dotProduct_mulVec_comm v u
  let s : ℝ := -(u ⬝ᵥ y) / t
  have hquad : 0 ≤ (u + s • v) ⬝ᵥ (Y *ᵥ (u + s • v)) := by
    simpa only [star_trivial] using hY.dotProduct_mulVec_nonneg (u + s • v)
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hcomm] at hquad
  have hquad' : 0 ≤ u ⬝ᵥ (Y *ᵥ u) + s * (u ⬝ᵥ y) + s * (u ⬝ᵥ y + s * t) := by
    simpa only [← ht_eq, y] using hquad
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec]
  have hid : u ⬝ᵥ (Y *ᵥ u) + s * (u ⬝ᵥ y) + s * (u ⬝ᵥ y + s * t) =
      u ⬝ᵥ (Y *ᵥ u) - t⁻¹ * (u ⬝ᵥ y) ^ 2 := by dsimp only [s]; field_simp [ht.ne']; ring
  linarith

/-- Unified support-function representation for any diagonally scaling-invariant PSD cone `K`. -/
private lemma sSup_weightedObj_eq_sSup_coneBody {K : Set (Matrix V V ℝ)}
    (hK_psd : ∀ X ∈ K, X.PosSemidef) (hK_zero : (0 : Matrix V V ℝ) ∈ K)
    (hK_smul : ∀ {c : ℝ} {X : Matrix V V ℝ}, 0 ≤ c → X ∈ K → c • X ∈ K)
    (hK_diag : ∀ [DecidableEq V] {d : V → ℝ} {X : Matrix V V ℝ},
      (∀ i, 0 ≤ d i) → X ∈ K → Matrix.diagonal d * X * Matrix.diagonal d ∈ K)
    {S : Set (Matrix V V ℝ)} (hS_eq : S = {B ∈ K | B.trace = 1})
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) :
    sSup ((fun X : Matrix V V ℝ ↦
        ∑ u, ∑ v, Real.sqrt (w u) * X u v * Real.sqrt (w v)) '' S) =
      sSup ((fun x : V → ℝ ↦ ∑ i, w i * x i) ''
        {x | (∀ i, 0 ≤ x i) ∧ ∃ X ∈ K, X.diag = x ∧ (X - Matrix.vecMulVec x x).PosSemidef}) := by
  classical
  set B_K : Set (V → ℝ) :=
    {x | (∀ i, 0 ≤ x i) ∧ ∃ X ∈ K, X.diag = x ∧ (X - Matrix.vecMulVec x x).PosSemidef}
  set v : V → ℝ := fun i ↦ Real.sqrt (w i)
  set Φ : Matrix V V ℝ → ℝ := fun X ↦ ∑ i, ∑ j, v i * X i j * v j
  have hΦ_bdd : BddAbove (Φ '' S) := hS_comp.bddAbove_image (continuous_weightedObj w).continuousOn
  have hΦ_nn : 0 ≤ sSup (Φ '' S) :=
    sSup_weightedObj_nonneg hS_comp (fun B hB ↦ hK_psd B (hS_eq ▸ hB).1) w
  have h0_mem : (0 : V → ℝ) ∈ B_K := ⟨fun _ ↦ le_rfl, 0, hK_zero, rfl, by
    simpa [Matrix.vecMulVec_zero] using Matrix.PosSemidef.zero⟩
  have hge_pt : ∀ x ∈ B_K, (∑ i, w i * x i) ≤ sSup (Φ '' S) := by
    rintro x ⟨_, X, hXK, hdiag, hXsub⟩
    set s : ℝ := ∑ i, w i * x i
    rcases le_or_gt s 0 with hs0 | hs
    · exact hs0.trans hΦ_nn
    · let B : Matrix V V ℝ := s⁻¹ • (Matrix.diagonal v * X * Matrix.diagonal v)
      have hB_K : B ∈ K := hK_smul (inv_nonneg.mpr hs.le)
        (hK_diag (fun i ↦ Real.sqrt_nonneg (w i)) hXK)
      have hB_tr : B.trace = 1 := by
        simp only [B, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.mul_diagonal,
          Matrix.diagonal_mul, smul_eq_mul, ← Finset.mul_sum]
        have hsum : (∑ i : V, v i * X i i * v i) = s := Finset.sum_congr rfl fun i _ ↦ by
          rw [show X i i = x i from congr_fun hdiag i,
            show v i * x i * v i = (v i * v i) * x i by ring, Real.mul_self_sqrt (hw i)]
        rw [hsum, inv_mul_cancel₀ hs.ne']
      have hquad_nn : 0 ≤ w ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ w) := by
        simpa only [star_trivial] using hXsub.dotProduct_mulVec_nonneg w
      rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_vecMulVec_mulVec] at hquad_nn
      have hΦB : Φ B = s⁻¹ * (w ⬝ᵥ (X *ᵥ w)) := by
        simp only [Φ, B, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul,
          dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        calc v i * (s⁻¹ * (v i * X i j * v j)) * v j
          _ = s⁻¹ * ((v i * v i) * (X i j * (v j * v j))) := by ring
          _ = s⁻¹ * (w i * (X i j * w j)) := by
              rw [Real.mul_self_sqrt (hw i), Real.mul_self_sqrt (hw j)]
      have hs_le : s ≤ Φ B := by
        have hsq : s * s ≤ w ⬝ᵥ (X *ᵥ w) := by change (w ⬝ᵥ x) * (w ⬝ᵥ x) ≤ _; nlinarith
        calc s = s⁻¹ * (s * s) := by field_simp [hs.ne']
          _ ≤ s⁻¹ * (w ⬝ᵥ (X *ᵥ w)) := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hs.le)
          _ = Φ B := hΦB.symm
      exact hs_le.trans (le_csSup hΦ_bdd ⟨B, hS_eq.symm ▸ ⟨hB_K, hB_tr⟩, rfl⟩)
  have hB_bdd : BddAbove ((fun x : V → ℝ ↦ ∑ i, w i * x i) '' B_K) :=
    ⟨sSup (Φ '' S), by rintro _ ⟨x, hx, rfl⟩; exact hge_pt x hx⟩
  refine le_antisymm ?_ (csSup_le (Set.Nonempty.image _ ⟨0, h0_mem⟩)
    (by rintro _ ⟨x, hx, rfl⟩; exact hge_pt x hx))
  refine csSup_le (hS_ne.image Φ) ?_
  rintro _ ⟨Y, hYS, rfl⟩
  rw [hS_eq] at hYS; obtain ⟨hYK, hYtr⟩ := hYS
  have hYpsd : Y.PosSemidef := hK_psd Y hYK
  set y : V → ℝ := Y *ᵥ v
  set t : ℝ := v ⬝ᵥ y
  change ∑ i, ∑ j, Real.sqrt (w i) * Y i j * Real.sqrt (w j) ≤ _
  rw [weightedObj_eq_dotProduct_mulVec]; change t ≤ _
  rcases le_or_gt t 0 with ht0 | ht
  · exact ht0.trans (le_csSup hB_bdd ⟨0, h0_mem, by simp⟩)
  · have hcs_mat : (Y - t⁻¹ • Matrix.vecMulVec y y).PosSemidef :=
      posSemidef_sub_inv_smul_vecMulVec_mulVec hYpsd v rfl ht
    have hYii_pos : ∀ i, 0 < y i → 0 < Y i i := fun i hyi ↦ by
      have hq : 0 ≤ (Y - t⁻¹ • Matrix.vecMulVec y y) i i := hcs_mat.diag_nonneg
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] at hq
      linarith [mul_pos (inv_pos.mpr ht) (mul_pos hyi hyi)]
    let d : V → ℝ := fun i ↦ if 0 < y i then y i / (Real.sqrt t * Y i i) else 0
    have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ by
      dsimp only [d]; split_ifs with hyi
      · exact div_nonneg hyi.le (mul_nonneg (Real.sqrt_nonneg t) (hYii_pos i hyi).le)
      · exact le_rfl
    let D : Matrix V V ℝ := Matrix.diagonal d
    let X : Matrix V V ℝ := D * Y * D
    let x : V → ℝ := X.diag
    have hXK : X ∈ K := hK_diag hd_nn hYK
    have hx_eq : ∀ i, x i = (Real.sqrt t)⁻¹ * (D *ᵥ y) i := fun i ↦ by
      simp only [x, X, D, Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.mulVec_diagonal, d]
      split_ifs with hyi
      · field_simp [(Real.sqrt_pos.mpr ht).ne', (hYii_pos i hyi).ne']
      · simp
    have hXsub_eq : X - Matrix.vecMulVec x x = D * (Y - t⁻¹ • Matrix.vecMulVec y y) * D := by
      ext i j
      simp only [X, D, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, hx_eq, Matrix.mulVec_diagonal]
      calc d i * Y i j * d j - ((Real.sqrt t)⁻¹ * (d i * y i)) * ((Real.sqrt t)⁻¹ * (d j * y j))
        _ = d i * Y i j * d j - ((Real.sqrt t * Real.sqrt t)⁻¹ * (y i * y j)) * (d i * d j) := by
            rw [mul_inv]; ring
        _ = d i * (Y i j - t⁻¹ * (y i * y j)) * d j := by rw [Real.mul_self_sqrt ht.le]; ring
    have hx_mem : x ∈ B_K :=
      ⟨fun i ↦ (hK_psd X hXK).diag_nonneg, X, hXK, rfl,
        hXsub_eq ▸ posSemidef_diagonal_mul_mul_diagonal hcs_mat d⟩
    let Spos : Finset V := Finset.univ.filter fun i ↦ 0 < y i
    have ht_le_Spos : t ≤ ∑ i ∈ Spos, v i * y i := by
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < y i)
        (fun i ↦ v i * y i)
      have hnonpos : (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < y i), v i * y i) ≤ 0 :=
        Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (w i))
          (not_lt.mp (Finset.mem_filter.mp hi).2)
      change ∑ i : V, v i * y i ≤ ∑ i ∈ Spos, v i * y i; linarith
    have hwx_eq : ∀ i ∈ Spos, w i * x i = (v i * y i) ^ 2 / (t * Y i i) := fun i hi ↦ by
      have hyi : 0 < y i := (Finset.mem_filter.mp hi).2
      have hxi : x i = y i ^ 2 / (t * Y i i) := by
        simp only [x, X, D, Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, d, hyi,
          ↓reduceIte]
        field_simp [(Real.sqrt_pos.mpr ht).ne', (hYii_pos i hyi).ne']
        rw [Real.sq_sqrt ht.le]
      rw [hxi, ← Real.sq_sqrt (hw i)]; ring
    have hwx_sum_ge : (∑ i ∈ Spos, w i * x i) ≤ ∑ i : V, w i * x i :=
      Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hw i) (hK_psd X hXK).diag_nonneg
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Spos
      (fun i ↦ Real.sqrt (t * Y i i)) (fun i ↦ v i * y i / Real.sqrt (t * Y i i))
    have hlhs : (∑ i ∈ Spos, Real.sqrt (t * Y i i) * (v i * y i / Real.sqrt (t * Y i i))) =
        ∑ i ∈ Spos, v i * y i := Finset.sum_congr rfl fun i hi ↦
      mul_div_cancel₀ _
        (Real.sqrt_pos.mpr (mul_pos ht (hYii_pos i (Finset.mem_filter.mp hi).2))).ne'
    have hrhs₁ : (∑ i ∈ Spos, Real.sqrt (t * Y i i) ^ 2) ≤ t := by
      have h1 : (∑ i ∈ Spos, Real.sqrt (t * Y i i) ^ 2) = t * ∑ i ∈ Spos, Y i i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦
          Real.sq_sqrt (mul_pos ht (hYii_pos i (Finset.mem_filter.mp hi).2)).le
      have h2 : (∑ i ∈ Spos, Y i i) ≤ 1 :=
        (Finset.sum_le_univ_sum_of_nonneg fun i ↦ hYpsd.diag_nonneg).trans_eq hYtr
      rw [h1]; nlinarith
    have hrhs₂ : (∑ i ∈ Spos, (v i * y i / Real.sqrt (t * Y i i)) ^ 2) = ∑ i ∈ Spos, w i * x i :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [div_pow, Real.sq_sqrt (mul_pos ht (hYii_pos i (Finset.mem_filter.mp hi).2)).le,
          hwx_eq i hi]
    rw [hlhs, hrhs₂] at hCS
    have hsum_nn : 0 ≤ ∑ i ∈ Spos, w i * x i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hK_psd X hXK).diag_nonneg
    have ht_le_wx : t ≤ ∑ i : V, w i * x i := by
      have h1 : t ^ 2 ≤ (∑ i ∈ Spos, v i * y i) ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right hrhs₁ hsum_nn
      nlinarith
    exact ht_le_wx.trans (le_csSup hB_bdd ⟨x, hx_mem, rfl⟩)

private lemma bddAbove_support_of_body {B : Set (V → ℝ)}
    (hB : ∀ x ∈ B, (∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 1) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) :
    BddAbove ((fun x : V → ℝ ↦ ∑ i, w i * x i) '' B) :=
  ⟨∑ i, w i, by
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa using mul_le_mul_of_nonneg_left ((hB x hx).2 i) (hw i)⟩

private lemma weighted_mono_of_support {S : Set (Matrix V V ℝ)} {B : Set (V → ℝ)}
    (htr : ∀ M ∈ S, M.trace = 1) (h0 : (0 : V → ℝ) ∈ B)
    (hB : ∀ x ∈ B, (∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 1)
    (hsupp : ∀ [Nonempty V] {w : V → ℝ}, (∀ i, 0 ≤ w i) →
      sSup ((fun X : Matrix V V ℝ ↦ ∑ u, ∑ v, Real.sqrt (w u) * X u v * Real.sqrt (w v)) '' S) =
        sSup ((fun x : V → ℝ ↦ ∑ i, w i * x i) '' B))
    {w₁ w₂ : V → ℝ} (hw₁ : ∀ i, 0 ≤ w₁ i) (hle : ∀ i, w₁ i ≤ w₂ i) :
    sSup ((fun X : Matrix V V ℝ ↦
        ∑ u, ∑ v, Real.sqrt (w₁ u) * X u v * Real.sqrt (w₁ v)) '' S) ≤
      sSup ((fun X : Matrix V V ℝ ↦
        ∑ u, ∑ v, Real.sqrt (w₂ u) * X u v * Real.sqrt (w₂ v)) '' S) := by
  by_cases hV : Nonempty V
  · rw [hsupp hw₁, hsupp fun i ↦ (hw₁ i).trans (hle i)]
    refine csSup_le (Set.Nonempty.image _ ⟨0, h0⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hle i) ((hB x hx).1 i)).trans
      (le_csSup (bddAbove_support_of_body hB fun i ↦ (hw₁ i).trans (hle i)) ⟨x, hx, rfl⟩)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [sSup_weightedObj_eq_zero_of_isEmpty htr, sSup_weightedObj_eq_zero_of_isEmpty htr]

private lemma weighted_add_le_of_support {S : Set (Matrix V V ℝ)} {B : Set (V → ℝ)}
    (htr : ∀ M ∈ S, M.trace = 1) (h0 : (0 : V → ℝ) ∈ B)
    (hB : ∀ x ∈ B, (∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 1)
    (hsupp : ∀ [Nonempty V] {w : V → ℝ}, (∀ i, 0 ≤ w i) →
      sSup ((fun X : Matrix V V ℝ ↦ ∑ u, ∑ v, Real.sqrt (w u) * X u v * Real.sqrt (w v)) '' S) =
        sSup ((fun x : V → ℝ ↦ ∑ i, w i * x i) '' B))
    {w₁ w₂ : V → ℝ} (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ i, 0 ≤ w₂ i) :
    sSup ((fun X : Matrix V V ℝ ↦
        ∑ u, ∑ v, Real.sqrt ((w₁ + w₂) u) * X u v * Real.sqrt ((w₁ + w₂) v)) '' S) ≤
      sSup ((fun X : Matrix V V ℝ ↦ ∑ u, ∑ v, Real.sqrt (w₁ u) * X u v * Real.sqrt (w₁ v)) '' S) +
        sSup ((fun X : Matrix V V ℝ ↦
          ∑ u, ∑ v, Real.sqrt (w₂ u) * X u v * Real.sqrt (w₂ v)) '' S) := by
  by_cases hV : Nonempty V
  · have hw12 : ∀ i, 0 ≤ (w₁ + w₂) i := fun i ↦ add_nonneg (hw₁ i) (hw₂ i)
    rw [hsupp hw12, hsupp hw₁, hsupp hw₂]
    refine csSup_le (Set.Nonempty.image _ ⟨0, h0⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [show (∑ i, (w₁ + w₂) i * x i) = (∑ i, w₁ i * x i) + ∑ i, w₂ i * x i by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]]
    exact add_le_add (le_csSup (bddAbove_support_of_body hB hw₁) ⟨x, hx, rfl⟩)
      (le_csSup (bddAbove_support_of_body hB hw₂) ⟨x, hx, rfl⟩)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [sSup_weightedObj_eq_zero_of_isEmpty htr, sSup_weightedObj_eq_zero_of_isEmpty htr,
      sSup_weightedObj_eq_zero_of_isEmpty htr, add_zero]

end WeightedThetaHelpers

section WeightedTheta
variable {V : Type*} [Fintype V]

/-- The **weighted Lovász $\vartheta$-number** of `G` with vertex weights `w : V → ℝ`. -/
noncomputable def weightedLovaszTheta (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  sSup ((fun X : Matrix V V ℝ ↦ ∑ u, ∑ v, Real.sqrt (w u) * X u v * Real.sqrt (w v)) ''
    G.lovaszThetaSet)

/-- Definitional unfolding of `SimpleGraph.weightedLovaszTheta`. -/
theorem weightedLovaszTheta_def (G : SimpleGraph V) (w : V → ℝ) :
    G.weightedLovaszTheta w =
      sSup ((fun X : Matrix V V ℝ ↦ ∑ u, ∑ v, Real.sqrt (w u) * X u v * Real.sqrt (w v)) ''
        G.lovaszThetaSet) := rfl

/-- The **weighted Schrijver $\vartheta'$-number** of `G` with vertex weights `w : V → ℝ`. -/
noncomputable def weightedSchrijverTheta (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  sSup ((fun X : Matrix V V ℝ ↦ ∑ u, ∑ v, Real.sqrt (w u) * X u v * Real.sqrt (w v)) ''
    G.schrijverThetaSet)

/-- Definitional unfolding of `SimpleGraph.weightedSchrijverTheta`. -/
theorem weightedSchrijverTheta_def (G : SimpleGraph V) (w : V → ℝ) :
    G.weightedSchrijverTheta w =
      sSup ((fun X : Matrix V V ℝ ↦ ∑ u, ∑ v, Real.sqrt (w u) * X u v * Real.sqrt (w v)) ''
        G.schrijverThetaSet) := rfl

/-- The **weighted Szegedy $\vartheta^+$-number** of `G` with vertex weights `w : V → ℝ`. -/
noncomputable def weightedSzegedyTheta (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  sSup ((fun X : Matrix V V ℝ ↦ ∑ u, ∑ v, Real.sqrt (w u) * X u v * Real.sqrt (w v)) ''
    G.szegedyThetaSet)

/-- Definitional unfolding of `SimpleGraph.weightedSzegedyTheta`. -/
theorem weightedSzegedyTheta_def (G : SimpleGraph V) (w : V → ℝ) :
    G.weightedSzegedyTheta w =
      sSup ((fun X : Matrix V V ℝ ↦ ∑ u, ∑ v, Real.sqrt (w u) * X u v * Real.sqrt (w v)) ''
        G.szegedyThetaSet) := rfl

/-- At the all-ones weight, `G.weightedLovaszTheta` coincides with `lovaszTheta G`. -/
@[simp] theorem weightedLovaszTheta_ones (G : SimpleGraph V) :
    G.weightedLovaszTheta (fun _ ↦ 1) = lovaszTheta G := by
  simp [weightedLovaszTheta_def, lovaszTheta_def]

/-- At the all-ones weight, `G.weightedSchrijverTheta` coincides with `G.schrijverTheta`. -/
@[simp] theorem weightedSchrijverTheta_ones (G : SimpleGraph V) :
    G.weightedSchrijverTheta (fun _ ↦ 1) = G.schrijverTheta := by
  simp [weightedSchrijverTheta_def, schrijverTheta_def]

/-- At the all-ones weight, `G.weightedSzegedyTheta` coincides with `G.szegedyTheta`. -/
@[simp] theorem weightedSzegedyTheta_ones (G : SimpleGraph V) :
    G.weightedSzegedyTheta (fun _ ↦ 1) = G.szegedyTheta := by
  simp [weightedSzegedyTheta_def, szegedyTheta_def]

/-- Attainment of `G.weightedLovaszTheta w` on a nonempty finite graph. -/
theorem exists_mem_lovaszThetaSet_eq_weightedLovaszTheta [Nonempty V] (G : SimpleGraph V)
    (w : V → ℝ) :
    ∃ B ∈ G.lovaszThetaSet,
      (∑ u, ∑ v, Real.sqrt (w u) * B u v * Real.sqrt (w v)) = G.weightedLovaszTheta w :=
  exists_mem_eq_sSup_weightedObj G.isCompact_lovaszThetaSet G.lovaszThetaSet_nonempty w

/-- Attainment of `G.weightedSchrijverTheta w` on a nonempty finite graph. -/
theorem exists_mem_schrijverThetaSet_eq_weightedSchrijverTheta [Nonempty V] (G : SimpleGraph V)
    (w : V → ℝ) :
    ∃ B ∈ G.schrijverThetaSet,
      (∑ u, ∑ v, Real.sqrt (w u) * B u v * Real.sqrt (w v)) = G.weightedSchrijverTheta w :=
  exists_mem_eq_sSup_weightedObj G.isCompact_schrijverThetaSet G.schrijverThetaSet_nonempty w

/-- Attainment of `G.weightedSzegedyTheta w` on a nonempty finite graph. -/
theorem exists_mem_szegedyThetaSet_eq_weightedSzegedyTheta [Nonempty V] (G : SimpleGraph V)
    (w : V → ℝ) :
    ∃ B ∈ G.szegedyThetaSet,
      (∑ u, ∑ v, Real.sqrt (w u) * B u v * Real.sqrt (w v)) = G.weightedSzegedyTheta w :=
  exists_mem_eq_sSup_weightedObj G.isCompact_szegedyThetaSet G.szegedyThetaSet_nonempty w

/-- `G.weightedLovaszTheta w` is always nonnegative. -/
theorem weightedLovaszTheta_nonneg (G : SimpleGraph V) (w : V → ℝ) : 0 ≤ G.weightedLovaszTheta w :=
  sSup_weightedObj_nonneg G.isCompact_lovaszThetaSet (fun _ hB ↦ hB.1) w

/-- `G.weightedSchrijverTheta w` is always nonnegative. -/
theorem weightedSchrijverTheta_nonneg (G : SimpleGraph V) (w : V → ℝ) :
    0 ≤ G.weightedSchrijverTheta w :=
  sSup_weightedObj_nonneg G.isCompact_schrijverThetaSet (fun _ hB ↦ hB.1.1) w

/-- `G.weightedSzegedyTheta w` is always nonnegative. -/
theorem weightedSzegedyTheta_nonneg (G : SimpleGraph V) (w : V → ℝ) :
    0 ≤ G.weightedSzegedyTheta w :=
  sSup_weightedObj_nonneg G.isCompact_szegedyThetaSet (fun _ hB ↦ hB.1) w

/-- **Support-function representation of weighted Lovász $\vartheta$** on the nonnegative
orthant. -/
theorem weightedLovaszTheta_eq_sSup_thetaBody [Nonempty V] (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    G.weightedLovaszTheta w = sSup ((fun x : V → ℝ ↦ ∑ i, w i * x i) '' G.thetaBody) :=
  sSup_weightedObj_eq_sSup_coneBody (K := G.lovaszCone)
    (fun _ hX ↦ hX.1) G.zero_mem_lovaszCone (fun hc hX ↦ smul_mem_lovaszCone hc hX)
    (fun _ hX ↦ diagonal_mul_mul_diagonal_mem_lovaszCone hX _)
    (by ext B; simp [mem_lovaszThetaSet_iff, mem_lovaszCone_iff]; tauto)
    G.isCompact_lovaszThetaSet G.lovaszThetaSet_nonempty hw

/-- **Support-function representation of weighted Schrijver $\vartheta'$** on the nonnegative
orthant. -/
theorem weightedSchrijverTheta_eq_sSup_schrijverThetaBody [Nonempty V] (G : SimpleGraph V)
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) :
    G.weightedSchrijverTheta w =
      sSup ((fun x : V → ℝ ↦ ∑ i, w i * x i) '' G.schrijverThetaBody) :=
  sSup_weightedObj_eq_sSup_coneBody (K := G.schrijverCone)
    (fun _ hX ↦ hX.1) G.zero_mem_schrijverCone (fun hc hX ↦ smul_mem_schrijverCone hc hX)
    (fun hd hX ↦ diagonal_mul_mul_diagonal_mem_schrijverCone hX hd)
    (by ext B; simp [mem_schrijverThetaSet_iff, mem_schrijverCone_iff]; tauto)
    G.isCompact_schrijverThetaSet G.schrijverThetaSet_nonempty hw

/-- **Support-function representation of weighted Szegedy $\vartheta^+$** on the nonnegative
orthant. -/
theorem weightedSzegedyTheta_eq_sSup_szegedyThetaBody [Nonempty V] (G : SimpleGraph V)
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) :
    G.weightedSzegedyTheta w =
      sSup ((fun x : V → ℝ ↦ ∑ i, w i * x i) '' G.szegedyThetaBody) :=
  sSup_weightedObj_eq_sSup_coneBody (K := G.szegedyCone)
    (fun _ hX ↦ hX.1) G.zero_mem_szegedyCone (fun hc hX ↦ smul_mem_szegedyCone hc hX)
    (fun hd hX ↦ diagonal_mul_mul_diagonal_mem_szegedyCone hX hd)
    (by ext B; simp [mem_szegedyThetaSet_iff, mem_szegedyCone_iff]; tauto)
    G.isCompact_szegedyThetaSet G.szegedyThetaSet_nonempty hw

/-- **Monotonicity** of `G.weightedLovaszTheta` on the nonnegative orthant. -/
theorem weightedLovaszTheta_mono (G : SimpleGraph V) {w₁ w₂ : V → ℝ}
    (hw₁ : ∀ i, 0 ≤ w₁ i) (hle : ∀ i, w₁ i ≤ w₂ i) :
    G.weightedLovaszTheta w₁ ≤ G.weightedLovaszTheta w₂ :=
  weighted_mono_of_support (S := G.lovaszThetaSet) (fun _ hB ↦ hB.2.1) G.zero_mem_thetaBody
    (fun _ ⟨hnn, _, _, hdiag, hsub⟩ ↦ ⟨hnn, coord_le_one_of_diag_sub_vecMulVec_psd hdiag hsub⟩)
    (fun hw ↦ G.weightedLovaszTheta_eq_sSup_thetaBody hw) hw₁ hle

/-- **Monotonicity** of `G.weightedSchrijverTheta` on the nonnegative orthant. -/
theorem weightedSchrijverTheta_mono (G : SimpleGraph V) {w₁ w₂ : V → ℝ}
    (hw₁ : ∀ i, 0 ≤ w₁ i) (hle : ∀ i, w₁ i ≤ w₂ i) :
    G.weightedSchrijverTheta w₁ ≤ G.weightedSchrijverTheta w₂ :=
  weighted_mono_of_support (S := G.schrijverThetaSet) (fun _ hB ↦ hB.1.2.1)
    G.zero_mem_schrijverThetaBody
    (fun _ ⟨hnn, _, _, hdiag, hsub⟩ ↦ ⟨hnn, coord_le_one_of_diag_sub_vecMulVec_psd hdiag hsub⟩)
    (fun hw ↦ G.weightedSchrijverTheta_eq_sSup_schrijverThetaBody hw) hw₁ hle

/-- **Monotonicity** of `G.weightedSzegedyTheta` on the nonnegative orthant. -/
theorem weightedSzegedyTheta_mono (G : SimpleGraph V) {w₁ w₂ : V → ℝ}
    (hw₁ : ∀ i, 0 ≤ w₁ i) (hle : ∀ i, w₁ i ≤ w₂ i) :
    G.weightedSzegedyTheta w₁ ≤ G.weightedSzegedyTheta w₂ :=
  weighted_mono_of_support (S := G.szegedyThetaSet) (fun _ hB ↦ hB.2.1) G.zero_mem_szegedyThetaBody
    (fun _ ⟨hnn, _, _, hdiag, hsub⟩ ↦ ⟨hnn, coord_le_one_of_diag_sub_vecMulVec_psd hdiag hsub⟩)
    (fun hw ↦ G.weightedSzegedyTheta_eq_sSup_szegedyThetaBody hw) hw₁ hle

/-- **Positive homogeneity** of `G.weightedLovaszTheta`. -/
theorem weightedLovaszTheta_smul (G : SimpleGraph V) (w : V → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    G.weightedLovaszTheta (c • w) = c * G.weightedLovaszTheta w := sSup_weightedObj_smul w hc

/-- **Positive homogeneity** of `G.weightedSchrijverTheta`. -/
theorem weightedSchrijverTheta_smul (G : SimpleGraph V) (w : V → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    G.weightedSchrijverTheta (c • w) = c * G.weightedSchrijverTheta w := sSup_weightedObj_smul w hc

/-- **Positive homogeneity** of `G.weightedSzegedyTheta`. -/
theorem weightedSzegedyTheta_smul (G : SimpleGraph V) (w : V → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    G.weightedSzegedyTheta (c • w) = c * G.weightedSzegedyTheta w := sSup_weightedObj_smul w hc

/-- **Subadditivity** of `G.weightedLovaszTheta` on the nonnegative orthant. -/
theorem weightedLovaszTheta_add_le (G : SimpleGraph V) {w₁ w₂ : V → ℝ}
    (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ i, 0 ≤ w₂ i) :
    G.weightedLovaszTheta (w₁ + w₂) ≤ G.weightedLovaszTheta w₁ + G.weightedLovaszTheta w₂ :=
  weighted_add_le_of_support (S := G.lovaszThetaSet) (fun _ hB ↦ hB.2.1) G.zero_mem_thetaBody
    (fun _ ⟨hnn, _, _, hdiag, hsub⟩ ↦ ⟨hnn, coord_le_one_of_diag_sub_vecMulVec_psd hdiag hsub⟩)
    (fun hw ↦ G.weightedLovaszTheta_eq_sSup_thetaBody hw) hw₁ hw₂

/-- **Subadditivity** of `G.weightedSchrijverTheta` on the nonnegative orthant. -/
theorem weightedSchrijverTheta_add_le (G : SimpleGraph V) {w₁ w₂ : V → ℝ}
    (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ i, 0 ≤ w₂ i) :
    G.weightedSchrijverTheta (w₁ + w₂) ≤
      G.weightedSchrijverTheta w₁ + G.weightedSchrijverTheta w₂ :=
  weighted_add_le_of_support (S := G.schrijverThetaSet) (fun _ hB ↦ hB.1.2.1)
    G.zero_mem_schrijverThetaBody
    (fun _ ⟨hnn, _, _, hdiag, hsub⟩ ↦ ⟨hnn, coord_le_one_of_diag_sub_vecMulVec_psd hdiag hsub⟩)
    (fun hw ↦ G.weightedSchrijverTheta_eq_sSup_schrijverThetaBody hw) hw₁ hw₂

/-- **Subadditivity** of `G.weightedSzegedyTheta` on the nonnegative orthant. -/
theorem weightedSzegedyTheta_add_le (G : SimpleGraph V) {w₁ w₂ : V → ℝ}
    (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ i, 0 ≤ w₂ i) :
    G.weightedSzegedyTheta (w₁ + w₂) ≤
      G.weightedSzegedyTheta w₁ + G.weightedSzegedyTheta w₂ :=
  weighted_add_le_of_support (S := G.szegedyThetaSet) (fun _ hB ↦ hB.2.1)
    G.zero_mem_szegedyThetaBody
    (fun _ ⟨hnn, _, _, hdiag, hsub⟩ ↦ ⟨hnn, coord_le_one_of_diag_sub_vecMulVec_psd hdiag hsub⟩)
    (fun hw ↦ G.weightedSzegedyTheta_eq_sSup_szegedyThetaBody hw) hw₁ hw₂

end WeightedTheta

/-! ### Unified Fenchel–PSD strong duality and antiblocking identities -/

section AntiblockingHelpers

private lemma toMatrix_symmSingle_self_of_ne {V : Type*} {u a b : V} (hab : a ≠ b) :
    (Matrix.SymmFrobenius.symmSingle u u).toMatrix a b = 0 := by
  classical
  simp [Matrix.SymmFrobenius.toMatrix_symmSingle_self,
    show ¬ (u = a ∧ u = b) from fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)]

private lemma toMatrix_symmSingle_of_not_adj {V : Type*} {G : SimpleGraph V} {u w a b : V}
    (hnG : ¬ G.Adj u w) (hab : G.Adj a b) :
    (Matrix.SymmFrobenius.symmSingle u w).toMatrix a b = 0 := by
  classical
  exact Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne
    (if ha : a = u then .inr fun hb ↦ hnG (ha ▸ hb ▸ hab) else .inl ha)
    (if ha : a = w then .inr fun hb ↦ hnG (ha ▸ hb ▸ hab).symm else .inl ha)

private lemma eq_zero_of_forall_add_mul_le {a b c : ℝ} (h : ∀ t : ℝ, a + t * b ≤ c) : b = 0 := by
  by_contra hb; have h1 := h ((c - a + 1) / b); rw [div_mul_cancel₀ _ hb] at h1; linarith

private lemma nonpos_of_forall_nonneg_add_mul_le {a b c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → a + t * b ≤ c) : b ≤ 0 := by
  by_contra! hb
  have h1 := h (max 0 ((c - a + 1) / b)) (le_max_left _ _)
  have h2 := mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) ((c - a + 1) / b)) hb.le
  rw [div_mul_cancel₀ _ hb.ne'] at h2; linarith

private lemma toMatrix_symmSingle_add_smul_of_adj_compl {V : Type*} {G : SimpleGraph V}
    {u w a b : V} (huw : Gᶜ.Adj u w) (hab : G.Adj a b) (t : ℝ) :
    (Matrix.SymmFrobenius.symmSingle u u + t • Matrix.SymmFrobenius.symmSingle u w).toMatrix a b =
      0 := by
  simp [map_add, map_smul, toMatrix_symmSingle_self_of_ne (G.ne_of_adj hab),
    toMatrix_symmSingle_of_not_adj huw.2 hab]

end AntiblockingHelpers

section Antiblocking
variable {V : Type*} [Fintype V]

/-- Forward antiblocking inequality via Schur's Hadamard product theorem. -/
private lemma sum_mul_le_one_of_hadamard_offdiag_nonpos {x y : V → ℝ} {X Y : Matrix V V ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hy_nn : ∀ i, 0 ≤ y i) (hX_diag : X.diag = x) (hY_diag : Y.diag = y)
    (hY_psd : Y.PosSemidef) (hX_sub : (X - Matrix.vecMulVec x x).PosSemidef)
    (hY_sub : (Y - Matrix.vecMulVec y y).PosSemidef) (hoff : ∀ i j, i ≠ j → X i j * Y i j ≤ 0) :
    (∑ i : V, x i * y i) ≤ 1 := by
  classical
  have hxx : (Matrix.vecMulVec x x).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x
  have hM : (X ⊙ Y - Matrix.vecMulVec (fun i ↦ x i * y i) (fun i ↦ x i * y i)).PosSemidef := by
    have heq : X ⊙ Y - Matrix.vecMulVec (fun i ↦ x i * y i) (fun i ↦ x i * y i) =
        (X - Matrix.vecMulVec x x) ⊙ Y + Matrix.vecMulVec x x ⊙ (Y - Matrix.vecMulVec y y) := by
      ext i j; simp [Matrix.hadamard_apply, Matrix.vecMulVec_apply]; ring
    exact heq ▸ (hX_sub.hadamard hY_psd).add (hxx.hadamard hY_sub)
  have hquad : 0 ≤ (1 : V → ℝ) ⬝ᵥ
      ((X ⊙ Y - Matrix.vecMulVec (fun i ↦ x i * y i) (fun i ↦ x i * y i)) *ᵥ 1) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg 1
  have hXY_sum : (1 : V → ℝ) ⬝ᵥ ((X ⊙ Y) *ᵥ 1) ≤ ∑ i : V, x i * y i := by
    simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Pi.one_apply, one_mul, mul_one]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc ∑ j : V, X i j * Y i j
      _ ≤ ∑ j : V, if j = i then X i i * Y i i else 0 := Finset.sum_le_sum fun j _ ↦ by
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, hoff i j (Ne.symm hji)]
      _ = x i * y i := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            show X i i = x i from congr_fun hX_diag i, show Y i i = y i from congr_fun hY_diag i]
  rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_vecMulVec_mulVec] at hquad
  have h1 : (1 : V → ℝ) ⬝ᵥ (fun i ↦ x i * y i) = ∑ i : V, x i * y i := by simp [dotProduct]
  rw [h1] at hquad
  have hs_nn : 0 ≤ ∑ i : V, x i * y i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx_nn i) (hy_nn i)
  nlinarith

/-- Unified Fenchel–Rockafellar SDP strong duality on `Matrix.SymmFrobenius V`. -/
private lemma exists_psd_forall_inner_add_le_one [DecidableEq V] [Nonempty V]
    {C : Set (Matrix.SymmFrobenius V)} (hC_conv : Convex ℝ C)
    (hC_slater : Matrix.SymmFrobenius.ofIsSymm ((Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ))
      (Matrix.isSymm_one.smul (Fintype.card V : ℝ)⁻¹) ∈ C)
    (W : Matrix.SymmFrobenius V)
    (hW_le : ∀ X ∈ C, X.toMatrix.PosSemidef → inner ℝ W X ≤ 1) :
    ∃ Z : Matrix.SymmFrobenius V, Z.toMatrix.PosSemidef ∧ ∀ X ∈ C, inner ℝ (W + Z) X ≤ 1 := by
  let E := Matrix.SymmFrobenius V
  let f : E → EReal := fun X ↦ ((-inner ℝ W X : ℝ) : EReal) + TauCeti.erealIndicator C X
  let g : E → EReal := TauCeti.erealIndicator (ProperCone.psdCone V : Set E)
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  have hf_bot : ∀ X, f X ≠ ⊥ := fun X ↦
    EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, TauCeti.erealIndicator_ne_bot C X⟩
  have hg_bot : ∀ X, g X ≠ ⊥ := fun X ↦ TauCeti.erealIndicator_ne_bot _ X
  have hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := by
    rintro ⟨X₁, r₁⟩ hp₁ ⟨X₂, r₂⟩ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, f, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp₁ hp₂ ⊢
    have hX₁ : X₁ ∈ C := by
      by_contra h; rw [TauCeti.erealIndicator_of_notMem h, EReal.coe_add_top] at hp₁
      exact (EReal.coe_ne_top r₁) (top_unique hp₁)
    have hX₂ : X₂ ∈ C := by
      by_contra h; rw [TauCeti.erealIndicator_of_notMem h, EReal.coe_add_top] at hp₂
      exact (EReal.coe_ne_top r₂) (top_unique hp₂)
    rw [TauCeti.erealIndicator_of_mem hX₁, add_zero, EReal.coe_le_coe_iff] at hp₁
    rw [TauCeti.erealIndicator_of_mem hX₂, add_zero, EReal.coe_le_coe_iff] at hp₂
    rw [TauCeti.erealIndicator_of_mem (hC_conv hX₁ hX₂ ha hb hab), add_zero, EReal.coe_le_coe_iff,
      inner_add_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith
  have hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.2 (ProperCone.psdCone V).convex
  let X₀ : E := Matrix.SymmFrobenius.ofIsSymm ((Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ))
    (Matrix.isSymm_one.smul (Fintype.card V : ℝ)⁻¹)
  have hX₀_int : X₀ ∈ interior (ProperCone.psdCone V : Set E) := by
    rw [ProperCone.mem_interior_psdCone_iff]
    have hdiag : X₀.toMatrix = Matrix.diagonal (fun _ : V ↦ (Fintype.card V : ℝ)⁻¹) := by
      ext i j; by_cases hij : i = j <;> simp [X₀, hij]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    exact fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hX₀C : X₀ ∈ C := hC_slater
  have hf_X₀ : f X₀ ≠ ⊤ := by simp [f, hX₀C]
  have hq : TauCeti.HasFenchelQualification f g A := by
    rw [TauCeti.hasFenchelQualification_iff]
    exact ⟨hf_bot, hg_bot, X₀, interior (ProperCone.psdCone V : Set E), 0,
      isOpen_interior.mem_nhds hX₀_int, hf_X₀,
      fun Y hY ↦ by simp [g, TauCeti.erealIndicator_of_mem (interior_subset hY)]⟩
  have hprimal_ge : ((-1 : ℝ) : EReal) ≤ TauCeti.fenchelPrimalVal f g A := by
    rw [TauCeti.le_fenchelPrimalVal_iff]
    intro X
    by_cases hXC : X ∈ C
    · by_cases hXpsd : X ∈ ProperCone.psdCone V
      · simp only [f, g, A, ContinuousLinearMap.id_apply, TauCeti.erealIndicator_of_mem hXC,
          TauCeti.erealIndicator_of_mem hXpsd, add_zero, EReal.coe_le_coe_iff]
        linarith [hW_le X hXC (ProperCone.mem_psdCone_iff.1 hXpsd)]
      · simp [g, A, TauCeti.erealIndicator_of_notMem hXpsd, EReal.add_top_of_ne_bot (hf_bot X)]
    · simp [f, TauCeti.erealIndicator_of_notMem hXC, EReal.top_add_of_ne_bot (hg_bot (A X))]
  have hprimal_ne_bot : TauCeti.fenchelPrimalVal f g A ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe (-1)).trans_le hprimal_ge)
  obtain ⟨yStar, _, hdual_eq⟩ :=
    TauCeti.exists_fenchelDual_attainment hf_conv hg_conv hq hprimal_ne_bot
  have hsum_le : TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar) +
      TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar ≤ ((1 : ℝ) : EReal) := by
    have h1 : ((-1 : ℝ) : EReal) ≤ -(TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar) +
        TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar) := by
      simpa [A, ContinuousLinearMap.comp_id] using hprimal_ge.trans_eq hdual_eq
    simpa only [neg_neg, ← EReal.coe_neg] using EReal.neg_le_neg_iff.2 h1
  have hf_conj_ne_bot : TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing (x := X₀) hf_X₀ (-yStar)
  have hg_conj_ge : (0 : EReal) ≤ TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar := by
    simpa [g, TauCeti.erealIndicator_of_mem (ProperCone.psdCone V).zero_mem] using
      TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing g 0 yStar
  have hg_conj_ne_top :
      TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.add_top_of_ne_bot hf_conj_ne_bot] at hsum_le
    exact (EReal.coe_ne_top (1 : ℝ)) (top_unique hsum_le)
  have hg_conj_ne_bot : TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe 0).trans_le hg_conj_ge)
  let Z : E := -(InnerProductSpace.toDual ℝ E).symm yStar
  have hyStar_eq : ∀ X : E, yStar X = -inner ℝ Z X := fun X ↦ by
    simp only [Z, inner_neg_left, neg_neg, InnerProductSpace.toDual_symm_apply]
  have hZ_psd : Z ∈ ProperCone.psdCone V := by
    rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
    intro X hX; by_contra! hneg
    set M : ℝ := (TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar).toReal
    have hM_eq : TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar = (M : EReal) :=
      (EReal.coe_toReal hg_conj_ne_top hg_conj_ne_bot).symm
    set t : ℝ := max 0 ((M + 1) / (-inner ℝ Z X))
    have htX : t • X ∈ ProperCone.psdCone V := by
      rw [ProperCone.mem_psdCone_iff, map_smul]; exact hX.smul (le_max_left _ _)
    have hle := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing g (t • X) yStar
    dsimp only [g] at hle
    rw [hM_eq, TauCeti.strongDualPairing_apply, hyStar_eq, TauCeti.erealIndicator_of_mem htX,
      sub_zero, EReal.coe_le_coe_iff, real_inner_smul_right] at hle
    have hpos : 0 < -inner ℝ Z X := neg_pos.mpr hneg
    have hmul : M + 1 ≤ t * (-inner ℝ Z X) := by
      have h1 := mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) ((M + 1) / (-inner ℝ Z X)))
        hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at h1
    linarith
  have hf_conj_le : TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar) ≤
      ((1 : ℝ) : EReal) := by
    calc TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar)
      _ = TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar) + 0 := (add_zero _).symm
      _ ≤ _ := add_le_add le_rfl hg_conj_ge
      _ ≤ ((1 : ℝ) : EReal) := hsum_le
  refine ⟨Z, ProperCone.mem_psdCone_iff.1 hZ_psd, fun X hXC ↦ ?_⟩
  have hle := (TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f X (-yStar)).trans
    hf_conj_le
  simp only [f, TauCeti.strongDualPairing_apply, neg_apply, hyStar_eq, neg_neg,
    TauCeti.erealIndicator_of_mem hXC, add_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
  rw [inner_add_left]; linarith

private lemma trace_symmSingle_add_smul {u w : V} (hne : u ≠ w) (t : ℝ) :
    (Matrix.SymmFrobenius.symmSingle u u + t • Matrix.SymmFrobenius.symmSingle u w).toMatrix.trace =
      1 := by
  classical
  rw [map_add, map_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.SymmFrobenius.toMatrix_symmSingle_self,
    Matrix.SymmFrobenius.toMatrix_symmSingle_of_ne hne, Matrix.trace_add]
  simp [Matrix.trace, hne, hne.symm]

/-- Unified dual extraction: from `∀ x ∈ B, ∑ x i * y i ≤ 1`, produces `Z ⪰ 0` and lifted witness
`Y = D * A' * D` with `Y.diag = y`, `Y - y yᵀ ⪰ 0`, and `∀ X ∈ C, inner ℝ (W + Z) X ≤ 1`. -/
private lemma exists_lifted_dual_of_support [DecidableEq V] [Nonempty V]
    {C : Set (Matrix.SymmFrobenius V)} {S : Set (Matrix V V ℝ)} {B : Set (V → ℝ)}
    {y : V → ℝ} (hy : ∀ i, 0 ≤ y i) (hC_conv : Convex ℝ C)
    (hC_slater : Matrix.SymmFrobenius.ofIsSymm ((Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ))
      (Matrix.isSymm_one.smul (Fintype.card V : ℝ)⁻¹) ∈ C)
    (hC_diag : ∀ i, Matrix.SymmFrobenius.symmSingle i i ∈ C)
    (hCS : ∀ X ∈ C, X.toMatrix.PosSemidef → X.toMatrix ∈ S)
    (hS_comp : IsCompact S) (h0 : (0 : V → ℝ) ∈ B)
    (hsupp : sSup ((fun X : Matrix V V ℝ ↦
        ∑ u, ∑ v, Real.sqrt (y u) * X u v * Real.sqrt (y v)) '' S) =
      sSup ((fun x : V → ℝ ↦ ∑ i, y i * x i) '' B))
    (hbound : ∀ x ∈ B, (∑ i, x i * y i) ≤ 1) :
    let v : EuclideanSpace ℝ V := WithLp.toLp 2 fun i ↦ Real.sqrt (y i)
    let W : Matrix.SymmFrobenius V := Matrix.SymmFrobenius.outerSelf v
    ∃ (Z : Matrix.SymmFrobenius V) (Y : Matrix V V ℝ),
      (∀ X ∈ C, inner ℝ (W + Z) X ≤ 1) ∧ Y.PosSemidef ∧ Y.diag = y ∧
      (Y - Matrix.vecMulVec y y).PosSemidef ∧
      ∀ i j, i ≠ j → Y i j = Real.sqrt (y i) * (W + Z).toMatrix i j * Real.sqrt (y j) := by
  intro v W
  have hW_le : ∀ X ∈ C, X.toMatrix.PosSemidef → inner ℝ W X ≤ 1 := fun X hXC hXpsd ↦ by
    have hinner : inner ℝ W X = ∑ i, ∑ j, Real.sqrt (y i) * X.toMatrix i j * Real.sqrt (y j) := by
      rw [Matrix.SymmFrobenius.inner_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [W, v, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]; ring
    rw [hinner]
    have hle : (∑ i, ∑ j, Real.sqrt (y i) * X.toMatrix i j * Real.sqrt (y j)) ≤
        sSup ((fun x : V → ℝ ↦ ∑ i, y i * x i) '' B) :=
      (le_csSup (hS_comp.bddAbove_image (continuous_weightedObj y).continuousOn)
        ⟨X.toMatrix, hCS X hXC hXpsd, rfl⟩).trans_eq hsupp
    exact hle.trans (csSup_le (Set.Nonempty.image _ ⟨0, h0⟩)
      (by rintro _ ⟨x, hx, rfl⟩; simpa [mul_comm] using hbound x hx))
  obtain ⟨Z, hZ_psd, hAZ⟩ := exists_psd_forall_inner_add_le_one hC_conv hC_slater W hW_le
  have hrem_nn : ∀ i, 0 ≤ 1 - (W + Z).toMatrix i i := fun i ↦ by
    have h := hAZ _ (hC_diag i)
    rw [Matrix.SymmFrobenius.inner_symmSingle_self_right] at h; linarith
  let A' : Matrix V V ℝ := (W + Z).toMatrix + Matrix.diagonal (fun i ↦ 1 - (W + Z).toMatrix i i)
  let D : Matrix V V ℝ := Matrix.diagonal fun i ↦ Real.sqrt (y i)
  have hA'_sub_W : (A' - W.toMatrix).PosSemidef := by
    have heq : A' - W.toMatrix =
        Z.toMatrix + Matrix.diagonal (fun i ↦ 1 - (W + Z).toMatrix i i) := by
      simp [A', map_add]; abel
    exact heq ▸ hZ_psd.add (Matrix.posSemidef_diagonal_iff.mpr hrem_nn)
  have hA'_psd : A'.PosSemidef := by
    have heq : A' = (A' - W.toMatrix) + W.toMatrix := by abel
    exact heq ▸ hA'_sub_W.add (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf v)
  have hDWD : D * W.toMatrix * D = Matrix.vecMulVec y y := by
    ext i j
    simp only [D, W, v, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Matrix.vecMulVec_apply]
    calc Real.sqrt (y i) * (Real.sqrt (y i) * Real.sqrt (y j)) * Real.sqrt (y j)
      _ = (Real.sqrt (y i) * Real.sqrt (y i)) * (Real.sqrt (y j) * Real.sqrt (y j)) := by ring
      _ = y i * y j := by rw [Real.mul_self_sqrt (hy i), Real.mul_self_sqrt (hy j)]
  refine ⟨Z, D * A' * D, hAZ, posSemidef_diagonal_mul_mul_diagonal hA'_psd _, ?_, ?_, ?_⟩
  · ext i
    simp [D, A', Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Real.mul_self_sqrt (hy i)]
  · have heq : D * A' * D - Matrix.vecMulVec y y = D * (A' - W.toMatrix) * D := by
      rw [← hDWD, Matrix.mul_sub, Matrix.sub_mul]
    exact heq ▸ posSemidef_diagonal_mul_mul_diagonal hA'_sub_W _
  · intro i j hij; simp [D, A', Matrix.mul_diagonal, Matrix.diagonal_mul, hij]

private lemma inner_symmSingle_add_smul_right (A : Matrix.SymmFrobenius V) {u w : V}
    (hne : u ≠ w) (t : ℝ) :
    inner ℝ A (Matrix.SymmFrobenius.symmSingle u u + t • Matrix.SymmFrobenius.symmSingle u w) =
      A.toMatrix u u + t * (2 * A.toMatrix u w) := by
  rw [inner_add_right, real_inner_smul_right, Matrix.SymmFrobenius.inner_symmSingle_self_right,
    Matrix.SymmFrobenius.inner_symmSingle_right_of_ne hne]

/-- **Antiblocking duality for the Lovász $\vartheta$-body**: on a nonempty finite simple graph `G`,
`y ∈ Gᶜ.thetaBody` if and only if `0 ≤ y` and `∑ i, x i * y i ≤ 1` for all `x ∈ G.thetaBody`. -/
theorem mem_thetaBody_compl_iff [Nonempty V] {G : SimpleGraph V} {y : V → ℝ} :
    y ∈ Gᶜ.thetaBody ↔ (∀ i, 0 ≤ y i) ∧ ∀ x ∈ G.thetaBody, (∑ i, x i * y i) ≤ 1 := by
  classical
  constructor
  · rintro ⟨hy_nn, Y, ⟨hY_psd, hY_adj⟩, hY_diag, hY_sub⟩
    refine ⟨hy_nn, fun x ⟨hx_nn, X, ⟨_, hX_adj⟩, hX_diag, hX_sub⟩ ↦
      sum_mul_le_one_of_hadamard_offdiag_nonpos hx_nn hy_nn hX_diag hY_diag hY_psd
        hX_sub hY_sub fun i j hij ↦ ?_⟩
    by_cases hadj : G.Adj i j
    · rw [hX_adj i j hadj, zero_mul]
    · rw [hY_adj i j ⟨hij, hadj⟩, mul_zero]
  · rintro ⟨hy_nn, hbound⟩
    let C : Set (Matrix.SymmFrobenius V) :=
      {X | X.toMatrix.trace = 1 ∧ ∀ u w, G.Adj u w → X.toMatrix u w = 0}
    obtain ⟨Z, Y, hAZ, hY_psd, hY_diag, hY_sub, hY_off⟩ := exists_lifted_dual_of_support (C := C)
      (S := G.lovaszThetaSet) (B := G.thetaBody) hy_nn
      (fun _ hX₁ _ hX₂ _ _ _ _ hab ↦ ⟨by simp [map_add, map_smul, hX₁.1, hX₂.1, hab],
        fun u w huw ↦ by simp [map_add, map_smul, hX₁.2 u w huw, hX₂.2 u w huw]⟩)
      ⟨by simp [Matrix.trace, Nat.cast_ne_zero.mpr Fintype.card_ne_zero],
        fun u w huw ↦ by simp [G.ne_of_adj huw]⟩
      (fun i ↦ ⟨by simp [Matrix.SymmFrobenius.toMatrix_symmSingle_self, Matrix.trace],
        fun _ _ huw ↦ toMatrix_symmSingle_self_of_ne (G.ne_of_adj huw)⟩)
      (fun _ hXC hpsd ↦ ⟨hpsd, hXC.1, hXC.2⟩) G.isCompact_lovaszThetaSet G.zero_mem_thetaBody
      (G.weightedLovaszTheta_eq_sSup_thetaBody hy_nn) hbound
    refine ⟨hy_nn, Y, ⟨hY_psd, fun u w huw ↦ ?_⟩, hY_diag, hY_sub⟩
    have h0 := eq_zero_of_forall_add_mul_le fun t ↦ by
      rw [← inner_symmSingle_add_smul_right _ huw.1 t]
      exact hAZ _ ⟨trace_symmSingle_add_smul huw.1 t,
        fun _ _ hab ↦ toMatrix_symmSingle_add_smul_of_adj_compl huw hab t⟩
    have h0' : (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 fun i ↦ Real.sqrt (y i)) +
        Z).toMatrix u w = 0 := by linarith
    rw [hY_off u w huw.1, h0']; ring

/-- **Antiblocking duality between Schrijver's $\vartheta'$-body and Szegedy's $\vartheta^+$-body**:
on a nonempty finite simple graph `G`, `y ∈ Gᶜ.szegedyThetaBody` if and only if `0 ≤ y` and
`∑ i, x i * y i ≤ 1` for all `x ∈ G.schrijverThetaBody`. -/
theorem mem_szegedyThetaBody_compl_iff [Nonempty V] {G : SimpleGraph V} {y : V → ℝ} :
    y ∈ Gᶜ.szegedyThetaBody ↔
      (∀ i, 0 ≤ y i) ∧ ∀ x ∈ G.schrijverThetaBody, (∑ i, x i * y i) ≤ 1 := by
  classical
  constructor
  · rintro ⟨hy_nn, Y, ⟨hY_psd, hY_adj⟩, hY_diag, hY_sub⟩
    refine ⟨hy_nn, fun x ⟨hx_nn, X, ⟨_, hX_nn, hX_adj⟩, hX_diag, hX_sub⟩ ↦
      sum_mul_le_one_of_hadamard_offdiag_nonpos hx_nn hy_nn hX_diag hY_diag hY_psd
        hX_sub hY_sub fun i j hij ↦ ?_⟩
    by_cases hadj : G.Adj i j
    · rw [hX_adj i j hadj, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (hX_nn i j) (hY_adj i j ⟨hij, hadj⟩)
  · rintro ⟨hy_nn, hbound⟩
    let C : Set (Matrix.SymmFrobenius V) :=
      {X | X.toMatrix.trace = 1 ∧ (∀ a b, 0 ≤ X.toMatrix a b) ∧
        ∀ u w, G.Adj u w → X.toMatrix u w = 0}
    obtain ⟨Z, Y, hAZ, hY_psd, hY_diag, hY_sub, hY_off⟩ := exists_lifted_dual_of_support (C := C)
      (S := G.schrijverThetaSet) (B := G.schrijverThetaBody) hy_nn
      (fun _ hX₁ _ hX₂ _ _ ha hb hab ↦ ⟨by simp [map_add, map_smul, hX₁.1, hX₂.1, hab],
        fun i j ↦ add_nonneg (mul_nonneg ha (hX₁.2.1 i j)) (mul_nonneg hb (hX₂.2.1 i j)),
        fun u w huw ↦ by simp [map_add, map_smul, hX₁.2.2 u w huw, hX₂.2.2 u w huw]⟩)
      ⟨by simp [Matrix.trace, Nat.cast_ne_zero.mpr Fintype.card_ne_zero],
        fun i j ↦ by by_cases hij : i = j <;> simp [hij], fun u w huw ↦ by simp [G.ne_of_adj huw]⟩
      (fun i ↦ ⟨by simp [Matrix.SymmFrobenius.toMatrix_symmSingle_self, Matrix.trace],
        fun a b ↦ by
          simp only [Matrix.SymmFrobenius.toMatrix_symmSingle_self, Matrix.single_apply]
          split_ifs <;> norm_num,
        fun _ _ huw ↦ toMatrix_symmSingle_self_of_ne (G.ne_of_adj huw)⟩)
      (fun _ hXC hpsd ↦ mem_schrijverThetaSet_iff.mpr ⟨hpsd, hXC.1, hXC.2.2, hXC.2.1⟩)
      G.isCompact_schrijverThetaSet G.zero_mem_schrijverThetaBody
      (G.weightedSchrijverTheta_eq_sSup_schrijverThetaBody hy_nn) hbound
    refine ⟨hy_nn, Y, ⟨hY_psd, fun u w huw ↦ ?_⟩, hY_diag, hY_sub⟩
    have hnp := nonpos_of_forall_nonneg_add_mul_le fun t ht ↦ by
      rw [← inner_symmSingle_add_smul_right _ huw.1 t]
      refine hAZ _ ⟨trace_symmSingle_add_smul huw.1 t, fun a b ↦ ?_,
        fun _ _ hab ↦ toMatrix_symmSingle_add_smul_of_adj_compl huw hab t⟩
      simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.SymmFrobenius.toMatrix_symmSingle_self,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply, Matrix.single_apply]
      exact add_nonneg (by split_ifs <;> norm_num) (mul_nonneg ht (by split_ifs <;> norm_num))
    rw [hY_off u w huw.1]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by linarith)) (Real.sqrt_nonneg _)

/-- **Antiblocking duality between Szegedy's $\vartheta^+$-body and Schrijver's $\vartheta'$-body**:
on a nonempty finite simple graph `G`, `y ∈ Gᶜ.schrijverThetaBody` if and only if `0 ≤ y` and
`∑ i, x i * y i ≤ 1` for all `x ∈ G.szegedyThetaBody`. -/
theorem mem_schrijverThetaBody_compl_iff [Nonempty V] {G : SimpleGraph V} {y : V → ℝ} :
    y ∈ Gᶜ.schrijverThetaBody ↔
      (∀ i, 0 ≤ y i) ∧ ∀ x ∈ G.szegedyThetaBody, (∑ i, x i * y i) ≤ 1 := by
  classical
  constructor
  · rintro ⟨hy_nn, Y, ⟨hY_psd, hY_nn, hY_adj⟩, hY_diag, hY_sub⟩
    refine ⟨hy_nn, fun x ⟨hx_nn, X, ⟨_, hX_adj⟩, hX_diag, hX_sub⟩ ↦
      sum_mul_le_one_of_hadamard_offdiag_nonpos hx_nn hy_nn hX_diag hY_diag hY_psd
        hX_sub hY_sub fun i j hij ↦ ?_⟩
    by_cases hadj : G.Adj i j
    · exact mul_nonpos_of_nonpos_of_nonneg (hX_adj i j hadj) (hY_nn i j)
    · rw [hY_adj i j ⟨hij, hadj⟩, mul_zero]
  · rintro ⟨hy_nn, hbound⟩
    let C : Set (Matrix.SymmFrobenius V) :=
      {X | X.toMatrix.trace = 1 ∧ ∀ u w, G.Adj u w → X.toMatrix u w ≤ 0}
    obtain ⟨Z, Y, hAZ, hY_psd, hY_diag, hY_sub, hY_off⟩ := exists_lifted_dual_of_support (C := C)
      (S := G.szegedyThetaSet) (B := G.szegedyThetaBody) hy_nn
      (fun _ hX₁ _ hX₂ _ _ ha hb hab ↦ ⟨by simp [map_add, map_smul, hX₁.1, hX₂.1, hab],
        fun u w huw ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hX₁.2 u w huw))
          (mul_nonpos_of_nonneg_of_nonpos hb (hX₂.2 u w huw))⟩)
      ⟨by simp [Matrix.trace, Nat.cast_ne_zero.mpr Fintype.card_ne_zero],
        fun u w huw ↦ by simp [G.ne_of_adj huw]⟩
      (fun i ↦ ⟨by simp [Matrix.SymmFrobenius.toMatrix_symmSingle_self, Matrix.trace],
        fun _ _ huw ↦ (toMatrix_symmSingle_self_of_ne (G.ne_of_adj huw)).le⟩)
      (fun _ hXC hpsd ↦ ⟨hpsd, hXC.1, hXC.2⟩) G.isCompact_szegedyThetaSet
      G.zero_mem_szegedyThetaBody (G.weightedSzegedyTheta_eq_sSup_szegedyThetaBody hy_nn) hbound
    set A : Matrix.SymmFrobenius V :=
      Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 fun i ↦ Real.sqrt (y i)) + Z
    have hoff_zero : ∀ u w, Gᶜ.Adj u w → Y u w = 0 := fun u w huw ↦ by
      have h0 := eq_zero_of_forall_add_mul_le fun t ↦ by
        rw [← inner_symmSingle_add_smul_right _ huw.1 t]
        exact hAZ _ ⟨trace_symmSingle_add_smul huw.1 t,
          fun _ _ hab ↦ (toMatrix_symmSingle_add_smul_of_adj_compl huw hab t).le⟩
      have h0' : A.toMatrix u w = 0 := by linarith
      rw [hY_off u w huw.1, h0']; ring
    refine ⟨hy_nn, Y, ⟨hY_psd, fun u w ↦ ?_, hoff_zero⟩, hY_diag, hY_sub⟩
    by_cases huw : u = w
    · subst huw; rw [show Y u u = y u from congr_fun hY_diag u]; exact hy_nn u
    · by_cases hadj : G.Adj u w
      · have hnp : -(2 * A.toMatrix u w) ≤ 0 := nonpos_of_forall_nonneg_add_mul_le
          (a := A.toMatrix u u) (c := 1) fun s hs ↦ by
          have h := hAZ (Matrix.SymmFrobenius.symmSingle u u +
              (-s) • Matrix.SymmFrobenius.symmSingle u w)
            ⟨trace_symmSingle_add_smul huw (-s), fun a b hab ↦ by
              simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
                toMatrix_symmSingle_self_of_ne (G.ne_of_adj hab), zero_add,
                Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
              split_ifs <;> linarith⟩
          rw [inner_symmSingle_add_smul_right A huw (-s)] at h
          linarith
        rw [hY_off u w huw]
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) (Real.sqrt_nonneg _)
      · exact (hoff_zero u w ⟨huw, hadj⟩).ge

end Antiblocking

/-! ### Non-vacuity and concrete evaluations on `Fin 2` -/

section FinTwoWitnesses

/-- Positive and negative witness on `Fin 2`: the all-ones vector belongs to
`(⊥ : SimpleGraph (Fin 2)).thetaBody` and does not belong to
`(⊤ : SimpleGraph (Fin 2)).thetaBody`. -/
theorem ones_mem_thetaBody_bot_and_not_mem_top_fin_two :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ (⊥ : SimpleGraph (Fin 2)).thetaBody ∧
      (fun _ : Fin 2 ↦ (1 : ℝ)) ∉ (⊤ : SimpleGraph (Fin 2)).thetaBody := by
  have hbot : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ (⊥ : SimpleGraph (Fin 2)).thetaBody :=
    ⟨fun _ ↦ zero_le_one, Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)),
      ⟨by simpa only [star_trivial] using
          Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin 2 ↦ (1 : ℝ)),
        fun _ _ h ↦ False.elim h⟩,
      by ext i; simp [Matrix.vecMulVec_apply], by simpa using Matrix.PosSemidef.zero⟩
  refine ⟨hbot, fun htop ↦ ?_⟩
  have hcompl : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ (⊤ : SimpleGraph (Fin 2))ᶜ.thetaBody := by
    simpa [compl_top] using hbot
  have hle := (mem_thetaBody_compl_iff.mp hcompl).2 _ htop
  simp at hle

/-- Positive witness on `⊤ : SimpleGraph (Fin 2)`: `(fun _ ↦ 2⁻¹) ∈ (⊤).thetaBody`. -/
theorem half_mem_thetaBody_top_fin_two :
    (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) ∈ (⊤ : SimpleGraph (Fin 2)).thetaBody := by
  refine ⟨fun _ ↦ by norm_num, Matrix.diagonal (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)),
    (⊤ : SimpleGraph (Fin 2)).diagonal_mem_lovaszCone (fun _ ↦ by norm_num),
    by ext i; simp, ?_⟩
  have heq : Matrix.diagonal (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) -
      Matrix.vecMulVec (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) =
      (4⁻¹ : ℝ) • Matrix.vecMulVec (![1, -1] : Fin 2 → ℝ) (![1, -1] : Fin 2 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply] <;> norm_num
  have hpsd : (Matrix.vecMulVec (![1, -1] : Fin 2 → ℝ) (![1, -1] : Fin 2 → ℝ)).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (![1, -1] : Fin 2 → ℝ)
  exact heq ▸ hpsd.smul (by norm_num)

/-- Exact evaluation on `⊤ : SimpleGraph (Fin 2)`: for nonnegative weights `w : Fin 2 → ℝ`,
`(⊤ : SimpleGraph (Fin 2)).weightedLovaszTheta w = max (w 0) (w 1)`. -/
theorem weightedLovaszTheta_top_fin_two {w : Fin 2 → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (⊤ : SimpleGraph (Fin 2)).weightedLovaszTheta w = max (w 0) (w 1) := by
  have hbdd : BddAbove ((fun X : Matrix (Fin 2) (Fin 2) ℝ ↦
      ∑ u, ∑ v, Real.sqrt (w u) * X u v * Real.sqrt (w v)) ''
        (⊤ : SimpleGraph (Fin 2)).lovaszThetaSet) :=
    (⊤ : SimpleGraph (Fin 2)).isCompact_lovaszThetaSet.bddAbove_image
      (continuous_weightedObj w).continuousOn
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine csSup_le ((⊤ : SimpleGraph (Fin 2)).lovaszThetaSet_nonempty.image _) ?_
    rintro _ ⟨X, ⟨hpsd, htr, hadj⟩, rfl⟩
    have hsum : X 0 0 + X 1 1 = 1 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
    simp only [Fin.sum_univ_two, hadj 0 1 (by decide), hadj 1 0 (by decide), mul_zero, zero_mul,
      add_zero, zero_add]
    have hsq : ∀ i : Fin 2, Real.sqrt (w i) * X i i * Real.sqrt (w i) = w i * X i i := fun i ↦ by
      rw [show Real.sqrt (w i) * X i i * Real.sqrt (w i) =
        (Real.sqrt (w i) * Real.sqrt (w i)) * X i i by ring, Real.mul_self_sqrt (hw i)]
    rw [hsq 0, hsq 1]
    have hle0 := mul_le_mul_of_nonneg_right (le_max_left (w 0) (w 1)) (hpsd.diag_nonneg (i := 0))
    have hle1 := mul_le_mul_of_nonneg_right (le_max_right (w 0) (w 1)) (hpsd.diag_nonneg (i := 1))
    have hm : max (w 0) (w 1) * X 0 0 + max (w 0) (w 1) * X 1 1 = max (w 0) (w 1) := by
      rw [← mul_add, hsum, mul_one]
    linarith
  · have hE0 : Matrix.diagonal (![1, 0] : Fin 2 → ℝ) ∈ (⊤ : SimpleGraph (Fin 2)).lovaszThetaSet :=
      ⟨Matrix.posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num),
        by simp [Matrix.trace, Fin.sum_univ_two],
        fun u v huv ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
    exact (show (∑ u : Fin 2, ∑ v : Fin 2, Real.sqrt (w u) *
        Matrix.diagonal (![1, 0] : Fin 2 → ℝ) u v * Real.sqrt (w v)) = w 0 by
      simp [Fin.sum_univ_two, Real.mul_self_sqrt (hw 0)]) ▸ le_csSup hbdd ⟨_, hE0, rfl⟩
  · have hE1 : Matrix.diagonal (![0, 1] : Fin 2 → ℝ) ∈ (⊤ : SimpleGraph (Fin 2)).lovaszThetaSet :=
      ⟨Matrix.posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num),
        by simp [Matrix.trace, Fin.sum_univ_two],
        fun u v huv ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
    exact (show (∑ u : Fin 2, ∑ v : Fin 2, Real.sqrt (w u) *
        Matrix.diagonal (![0, 1] : Fin 2 → ℝ) u v * Real.sqrt (w v)) = w 1 by
      simp [Fin.sum_univ_two, Real.mul_self_sqrt (hw 1)]) ▸ le_csSup hbdd ⟨_, hE1, rfl⟩

/-- Exact evaluation on `⊥ : SimpleGraph (Fin 2)`: for nonnegative weights `w : Fin 2 → ℝ`,
`(⊥ : SimpleGraph (Fin 2)).weightedLovaszTheta w = w 0 + w 1`. -/
theorem weightedLovaszTheta_bot_fin_two {w : Fin 2 → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (⊥ : SimpleGraph (Fin 2)).weightedLovaszTheta w = w 0 + w 1 := by
  rw [(⊥ : SimpleGraph (Fin 2)).weightedLovaszTheta_eq_sSup_thetaBody hw]
  have hB : ∀ x ∈ (⊥ : SimpleGraph (Fin 2)).thetaBody, (∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 1 :=
    fun _ ⟨hnn, _, _, hdiag, hsub⟩ ↦ ⟨hnn, coord_le_one_of_diag_sub_vecMulVec_psd hdiag hsub⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.Nonempty.image _ ⟨0, (⊥ : SimpleGraph (Fin 2)).zero_mem_thetaBody⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    simp only [Fin.sum_univ_two]
    have h0 := (hB x hx).2 0; have h1 := (hB x hx).2 1
    nlinarith [hw 0, hw 1]
  · exact (show (∑ i : Fin 2, w i * (fun _ : Fin 2 ↦ (1 : ℝ)) i) = w 0 + w 1 by
        simp [Fin.sum_univ_two]) ▸
      le_csSup (bddAbove_support_of_body hB hw)
        ⟨_, ones_mem_thetaBody_bot_and_not_mem_top_fin_two.1, rfl⟩

end FinTwoWitnesses

end SimpleGraph
