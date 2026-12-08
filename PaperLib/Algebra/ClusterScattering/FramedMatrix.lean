module

public import PaperLib.Algebra.ClusterScattering.TropicalSeed
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Compatibility

/-!
# Principal Framed Matrices, Green Sequences, and Tropical Alignment

This module formalizes principal framed extended exchange matrices, green and red mutation
directions, sign-coherent and green step sequences, Fomin–Zelevinsky alignment with tropical
$Y$-seeds, and sharpness counterexamples on top of
`PaperLib.Algebra.ClusterScattering.TropicalSeed`.

1. **Extended matrices, principal extensions, and framed $c$-matrices**: `TauCeti.framedCMatrix`
   extracts the transposed bottom block of `M : Matrix (I ⊕ I) I ℤ`; `TauCeti.extendedMatrixAtWord`
   evaluates arbitrary extended matrices left-to-right along `w`; `TauCeti.principalExtendedMatrix`
   (matching `TauCeti.ExchangeMatrix.principalExtension`) and `TauCeti.principalExtendedAtWord`
   specialize to principal-coefficients matrix mutation along
   `Function.Embedding.inl : I ↪ I ⊕ I`.
2. **Green/red directions, step sequences, and Fomin–Zelevinsky alignment**:
   `TauCeti.IsGreenDirection`, `TauCeti.IsRedDirection`, `TauCeti.IsSignCoherentExtended`,
   `TauCeti.IsSignCoherentExtendedStepSeq`, `TauCeti.IsGreenExtendedStepSeq`,
   `TauCeti.IsSignCoherentStepSeq`, and `TauCeti.IsGreenStepSeq` yield transvection factorization,
   determinant scaling (`det = (-1) ^ w.length * (framedCMatrix M₀).det`), `ℤ`-basis properties, and
   exact agreement `framedCMatrix (principalExtendedAtWord B₀ w) = (ySeedAtWord B₀ w).cMatrix`.
3. **Sharpness counterexamples**:
   `TauCeti.exists_det_framedCMatrix_matrixMutation_eq_neg_two_fin_two` exhibits a skew-symmetric
   top block on `Fin 2` where mutating a mixed-sign direction produces `det = -2`, and
   `TauCeti.framedCMatrix_principalExtendedAtWord_nonSkewSymmetrizablePairMatrix`,
   `TauCeti.not_isSignCoherentExtended_nonSkewSymmetrizablePairMatrix`, and
   `TauCeti.exists_not_isSignCoherentExtended_principalExtendedAtWord` realize explicit
   non-skew-symmetrizable sign-coherence failure at `[u, v]` for every distinct pair `u ≠ v`.

## Main declarations

- `TauCeti.framedCMatrix`, `TauCeti.framedCMatrix_matrixMutation_apply_same`,
  `TauCeti.framedCMatrix_matrixMutation_apply_of_ne`
- `TauCeti.IsGreenDirection`, `TauCeti.IsRedDirection`, `TauCeti.IsSignCoherentExtended`
- `TauCeti.extendedMatrixAtWord`, `TauCeti.submatrix_inl_extendedMatrixAtWord`,
  `TauCeti.principalExtendedMatrix`, `TauCeti.principalExtendedAtWord`,
  `TauCeti.principalExtendedAtWord_eq_extendedMatrixAtWord`,
  `TauCeti.submatrix_inl_principalExtendedAtWord`
- `TauCeti.IsSignCoherentExtendedStepSeq`, `TauCeti.IsGreenExtendedStepSeq`,
  `TauCeti.IsSignCoherentStepSeq`, `TauCeti.IsGreenStepSeq`,
  `TauCeti.isSignCoherentStepSeq_iff_extended`, `TauCeti.isGreenStepSeq_iff_extended`,
  `TauCeti.isSignCoherentStepSeq_of_forall_isSignCoherentExtended`,
  `TauCeti.det_framedCMatrix_matrixMutation_of_green_or_red`,
  `TauCeti.det_framedCMatrix_of_isSignCoherentExtendedStepSeq`,
  `TauCeti.det_framedCMatrix_of_isGreenExtendedStepSeq`,
  `TauCeti.det_framedCMatrix_of_isSignCoherentStepSeq`,
  `TauCeti.det_framedCMatrix_eq_one_or_neg_one_of_isSignCoherentStepSeq`,
  `TauCeti.det_framedCMatrix_of_isGreenStepSeq`,
  `TauCeti.det_framedCMatrix_eq_one_or_neg_one_of_isGreenStepSeq`,
  `TauCeti.signCoherentFramedCMatrixLinearEquiv`, `TauCeti.greenFramedCMatrixLinearEquiv`,
  `TauCeti.framedCMatrix_principalExtendedAtWord_eq_cMatrix`,
  `TauCeti.hasSignCoherentYSeedPattern_iff_forall_isSignCoherentExtended`,
  `TauCeti.framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_forall_isSignCoherentExtended`,
  `TauCeti.det_framedCMatrix_of_forall_isSignCoherentExtended`,
  `TauCeti.det_framedCMatrix_eq_one_or_neg_one_of_forall_isSignCoherentExtended`,
  `TauCeti.isUnit_det_framedCMatrix_of_forall_isSignCoherentExtended`,
  `TauCeti.framedCMatrix_ne_zero_of_isSignCoherentStepSeq`,
  `TauCeti.framedCMatrix_ne_zero_of_isGreenStepSeq`,
  `TauCeti.linearIndependent_framedCMatrix_of_forall_isSignCoherentExtended`,
  `TauCeti.span_framedCMatrix_eq_top_of_forall_isSignCoherentExtended`,
  `TauCeti.framedCMatrix_ne_zero_of_forall_isSignCoherentExtended`
- `TauCeti.exists_nontrivial_skewSymmetric_isGreenStepSeq_fin_two`,
  `TauCeti.exists_det_framedCMatrix_matrixMutation_eq_neg_two_fin_two`,
  `TauCeti.isSignCoherentStepSeq_nonSkewSymmetrizablePairMatrix`,
  `TauCeti.framedCMatrix_principalExtendedAtWord_nonSkewSymmetrizablePairMatrix`,
  `TauCeti.not_isSignCoherentExtended_nonSkewSymmetrizablePairMatrix`,
  `TauCeti.exists_not_isSignCoherentExtended_principalExtendedAtWord`

## Source correspondence

- `def:cs-principal-framed-matrix`: `TauCeti.extendedMatrixAtWord`,
  `TauCeti.submatrix_inl_extendedMatrixAtWord`, `TauCeti.principalExtendedMatrix`,
  `TauCeti.principalExtendedAtWord`, `TauCeti.principalExtendedAtWord_eq_extendedMatrixAtWord`,
  `TauCeti.submatrix_inl_principalExtendedAtWord`, `TauCeti.framedCMatrix`,
  `TauCeti.IsGreenDirection`, `TauCeti.IsRedDirection`, `TauCeti.IsSignCoherentExtended`,
  `TauCeti.IsSignCoherentExtendedStepSeq`, `TauCeti.IsGreenExtendedStepSeq`,
  `TauCeti.IsSignCoherentStepSeq`, `TauCeti.IsGreenStepSeq`,
  `TauCeti.isSignCoherentStepSeq_iff_extended`, `TauCeti.isGreenStepSeq_iff_extended`.
- `thm:cs-framed-tropical-alignment`: `TauCeti.framedCMatrix_matrixMutation_apply_same`,
  `TauCeti.isSignCoherentStepSeq_of_forall_isSignCoherentExtended`,
  `TauCeti.framedCMatrix_matrixMutation_apply_of_ne`,
  `TauCeti.framedCMatrix_matrixMutation_of_isGreenDirection`,
  `TauCeti.framedCMatrix_matrixMutation_of_isRedDirection`,
  `TauCeti.det_framedCMatrix_matrixMutation_of_green_or_red`,
  `TauCeti.framedCMatrix_matrixMutation_of_isSignCoherentVec`,
  `TauCeti.det_framedCMatrix_of_isSignCoherentExtendedStepSeq`,
  `TauCeti.det_framedCMatrix_of_isGreenExtendedStepSeq`,
  `TauCeti.det_framedCMatrix_of_isSignCoherentStepSeq`,
  `TauCeti.det_framedCMatrix_eq_one_or_neg_one_of_isSignCoherentStepSeq`,
  `TauCeti.det_framedCMatrix_of_isGreenStepSeq`,
  `TauCeti.det_framedCMatrix_eq_one_or_neg_one_of_isGreenStepSeq`,
  `TauCeti.signCoherentFramedCMatrixLinearEquiv`, `TauCeti.greenFramedCMatrixLinearEquiv`,
  `TauCeti.framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_isSignCoherentStepSeq`,
  `TauCeti.framedCMatrix_principalExtendedAtWord_eq_cMatrix`,
  `TauCeti.hasSignCoherentYSeedPattern_iff_forall_isSignCoherentExtended`,
  `TauCeti.framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_forall_isSignCoherentExtended`,
  `TauCeti.det_framedCMatrix_of_forall_isSignCoherentExtended`,
  `TauCeti.det_framedCMatrix_eq_one_or_neg_one_of_forall_isSignCoherentExtended`,
  `TauCeti.isUnit_det_framedCMatrix_of_forall_isSignCoherentExtended`,
  `TauCeti.framedCMatrix_ne_zero_of_isSignCoherentStepSeq`,
  `TauCeti.framedCMatrix_ne_zero_of_isGreenStepSeq`,
  `TauCeti.linearIndependent_framedCMatrix_of_forall_isSignCoherentExtended`,
  `TauCeti.span_framedCMatrix_eq_top_of_forall_isSignCoherentExtended`,
  `TauCeti.framedCMatrix_ne_zero_of_forall_isSignCoherentExtended`,
  `TauCeti.exists_nontrivial_skewSymmetric_isGreenStepSeq_fin_two`,
  `TauCeti.exists_det_framedCMatrix_matrixMutation_eq_neg_two_fin_two`,
  `TauCeti.isSignCoherentStepSeq_nonSkewSymmetrizablePairMatrix`,
  `TauCeti.framedCMatrix_principalExtendedAtWord_nonSkewSymmetrizablePairMatrix`,
  `TauCeti.not_isSignCoherentExtended_nonSkewSymmetrizablePairMatrix`,
  `TauCeti.exists_not_isSignCoherentExtended_principalExtendedAtWord`.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace TauCeti

/-! ### 1. Framed `c`-Matrices, Green/Red Directions, and Principal Extended Matrices -/


section FramedDefs

variable {I : Type*}

/-- The framed `c`-matrix extracted from `M : Matrix (I ⊕ I) I ℤ`, with `(i, j)`-entry
`M (Sum.inr j) i`. -/
def framedCMatrix (M : Matrix (I ⊕ I) I ℤ) : Matrix I I ℤ := Matrix.of fun i j ↦ M (Sum.inr j) i

theorem framedCMatrix_def (M : Matrix (I ⊕ I) I ℤ) :
    framedCMatrix M = Matrix.of fun i j ↦ M (Sum.inr j) i := rfl

@[simp, grind =] theorem framedCMatrix_apply (M : Matrix (I ⊕ I) I ℤ) (i j : I) :
    framedCMatrix M i j = M (Sum.inr j) i := rfl

/-- Direction `k` of `M : Matrix (I ⊕ I) I ℤ` is *green* if `∀ j, 0 ≤ M (Sum.inr j) k`. -/
def IsGreenDirection (M : Matrix (I ⊕ I) I ℤ) (k : I) : Prop := ∀ j : I, 0 ≤ M (Sum.inr j) k

theorem isGreenDirection_def (M : Matrix (I ⊕ I) I ℤ) (k : I) :
    IsGreenDirection M k = ∀ j : I, 0 ≤ M (Sum.inr j) k := rfl

/-- Equivalence unfolding `IsGreenDirection M k` into nonnegativity of column `k` in the
bottom block of `M`. -/
@[grind =] theorem isGreenDirection_iff {M : Matrix (I ⊕ I) I ℤ} {k : I} :
    IsGreenDirection M k ↔ ∀ j : I, 0 ≤ M (Sum.inr j) k := Iff.rfl

/-- Direction `k` of `M : Matrix (I ⊕ I) I ℤ` is *red* if `∀ j, M (Sum.inr j) k ≤ 0`. -/
def IsRedDirection (M : Matrix (I ⊕ I) I ℤ) (k : I) : Prop := ∀ j : I, M (Sum.inr j) k ≤ 0

theorem isRedDirection_def (M : Matrix (I ⊕ I) I ℤ) (k : I) :
    IsRedDirection M k = ∀ j : I, M (Sum.inr j) k ≤ 0 := rfl

/-- Equivalence unfolding `IsRedDirection M k` into nonpositivity of column `k` in the bottom
block of `M`. -/
@[grind =] theorem isRedDirection_iff {M : Matrix (I ⊕ I) I ℤ} {k : I} :
    IsRedDirection M k ↔ ∀ j : I, M (Sum.inr j) k ≤ 0 := Iff.rfl

/-- Direction `k` of `M` is green or red iff row `k` of `framedCMatrix M` is sign-coherent. -/
theorem isGreenDirection_or_isRedDirection_iff {M : Matrix (I ⊕ I) I ℤ} {k : I} :
    IsGreenDirection M k ∨ IsRedDirection M k ↔ IsSignCoherentVec (framedCMatrix M k) := Iff.rfl

/-- An extended matrix `M : Matrix (I ⊕ I) I ℤ` is *sign-coherent* if every row of `framedCMatrix M`
is sign-coherent. -/
def IsSignCoherentExtended (M : Matrix (I ⊕ I) I ℤ) : Prop :=
  ∀ k : I, IsSignCoherentVec (framedCMatrix M k)

theorem isSignCoherentExtended_def (M : Matrix (I ⊕ I) I ℤ) :
    IsSignCoherentExtended M = ∀ k : I, IsSignCoherentVec (framedCMatrix M k) := rfl

/-- Equivalence characterizing `IsSignCoherentExtended M` as rowwise sign coherence of
`framedCMatrix M`. -/
@[grind =] theorem isSignCoherentExtended_iff {M : Matrix (I ⊕ I) I ℤ} :
    IsSignCoherentExtended M ↔ ∀ k : I, IsSignCoherentVec (framedCMatrix M k) := Iff.rfl

private theorem forall_split_append_singleton_iff {P : List I → I → Prop} (w : List I) (k : I) :
    (∀ (u : List I) (m : I) (v : List I), w ++ [k] = u ++ m :: v → P u m) ↔
      (∀ (u : List I) (m : I) (v : List I), w = u ++ m :: v → P u m) ∧ P w k := by
  refine ⟨fun h ↦ ⟨fun u m v hw ↦ h u m (v ++ [k]) (by simp [hw]), h w k [] (by simp)⟩, ?_⟩
  rintro ⟨hw, hk⟩ u m v hsplit
  rcases v.eq_nil_or_concat with rfl | ⟨v', last, rfl⟩
  · obtain ⟨rfl, hmk⟩ := List.append_inj' hsplit.symm rfl
    cases List.singleton_inj.mp hmk; exact hk
  · have heq : w ++ [k] = (u ++ m :: v') ++ [last] := by simpa [List.append_assoc] using hsplit
    obtain ⟨hw', _⟩ := List.append_inj' heq rfl
    exact hw u m v' hw'

end FramedDefs

section PrincipalExtendedDecidable

variable {I : Type*} [DecidableEq I]

/-- The `(I ⊕ I) × I` principal extended matrix stacking `B₀` above `1`. -/
def principalExtendedMatrix (B₀ : Matrix I I ℤ) : Matrix (I ⊕ I) I ℤ :=
  Matrix.fromRows B₀ 1

theorem principalExtendedMatrix_def (B₀ : Matrix I I ℤ) :
    principalExtendedMatrix B₀ = Matrix.of fun r j ↦
      match r with | Sum.inl i => B₀ i j | Sum.inr i => (1 : Matrix I I ℤ) i j := by
  ext (i | i) j <;> rfl

@[simp, grind =] theorem principalExtendedMatrix_inl (B₀ : Matrix I I ℤ) (i j : I) :
    principalExtendedMatrix B₀ (Sum.inl i) j = B₀ i j := rfl

@[simp, grind =] theorem principalExtendedMatrix_inr (B₀ : Matrix I I ℤ) (i j : I) :
    principalExtendedMatrix B₀ (Sum.inr i) j = (1 : Matrix I I ℤ) i j := rfl

@[simp, grind =] theorem submatrix_inl_principalExtendedMatrix (B₀ : Matrix I I ℤ) :
    (principalExtendedMatrix B₀).submatrix Function.Embedding.inl id = B₀ := by ext; rfl

@[simp, grind =] theorem framedCMatrix_principalExtendedMatrix (B₀ : Matrix I I ℤ) :
    framedCMatrix (principalExtendedMatrix B₀) = 1 := by ext i j; simp [Matrix.one_apply, eq_comm]

@[simp] theorem isGreenDirection_principalExtendedMatrix (B₀ : Matrix I I ℤ) (k : I) :
    IsGreenDirection (principalExtendedMatrix B₀) k := by
  intro j; by_cases hjk : j = k <;> simp [hjk]

@[simp] theorem isSignCoherentExtended_principalExtendedMatrix (B₀ : Matrix I I ℤ) :
    IsSignCoherentExtended (principalExtendedMatrix B₀) :=
  fun k ↦ Or.inl (isGreenDirection_principalExtendedMatrix B₀ k)

theorem ExchangeMatrix.principalExtension_def (B : ExchangeMatrix (Function.Embedding.refl I)) :
    B.principalExtension =
      ⟨principalExtendedMatrix B.matrix, B.symmetrizer, B.isSkewSymmetrizer⟩ := by
  ext : 1 <;> simp [principalExtendedMatrix]

/-- Left-to-right word evaluation of an initial extended matrix `M₀ : Matrix (I ⊕ I) I ℤ` along `w`
via `TauCeti.matrixMutation` on `Function.Embedding.inl : I ↪ I ⊕ I`. -/
def extendedMatrixAtWord (M₀ : Matrix (I ⊕ I) I ℤ) (w : List I) : Matrix (I ⊕ I) I ℤ :=
  w.foldl (matrixMutation (Function.Embedding.inl : I ↪ I ⊕ I)) M₀

theorem extendedMatrixAtWord_def (M₀ : Matrix (I ⊕ I) I ℤ) (w : List I) :
    extendedMatrixAtWord M₀ w =
      w.foldl (matrixMutation (Function.Embedding.inl : I ↪ I ⊕ I)) M₀ := rfl

@[simp, grind =] theorem extendedMatrixAtWord_nil (M₀ : Matrix (I ⊕ I) I ℤ) :
    extendedMatrixAtWord M₀ [] = M₀ := rfl

/-- Appending `w₂` evaluates `extendedMatrixAtWord` along `w₂` starting from
`extendedMatrixAtWord M₀ w₁`. -/
theorem extendedMatrixAtWord_append (M₀ : Matrix (I ⊕ I) I ℤ) (w₁ w₂ : List I) :
    extendedMatrixAtWord M₀ (w₁ ++ w₂) = extendedMatrixAtWord (extendedMatrixAtWord M₀ w₁) w₂ :=
  List.foldl_append

@[simp, grind =]
theorem extendedMatrixAtWord_append_singleton (M₀ : Matrix (I ⊕ I) I ℤ) (w : List I) (k : I) :
    extendedMatrixAtWord M₀ (w ++ [k]) =
      matrixMutation (Function.Embedding.inl : I ↪ I ⊕ I) (extendedMatrixAtWord M₀ w) k := by
  rw [extendedMatrixAtWord_append, extendedMatrixAtWord_def, List.foldl_cons, List.foldl_nil]

/-- Restricting `extendedMatrixAtWord M₀ w` to its mutable rows `Sum.inl` equals
`matrixAtWord (M₀.submatrix Function.Embedding.inl id) w`. -/
@[simp, grind =]
theorem submatrix_inl_extendedMatrixAtWord (M₀ : Matrix (I ⊕ I) I ℤ) (w : List I) :
    (extendedMatrixAtWord M₀ w).submatrix Function.Embedding.inl id =
      matrixAtWord (M₀.submatrix Function.Embedding.inl id) w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u k ih =>
    rw [extendedMatrixAtWord_append_singleton,
      ← matrixMutation_refl_submatrix_row Function.Embedding.inl, ih, matrixAtWord_append,
      matrixAtWord_singleton, squareMatrixMutation_def]

/-- The principal extended matrix obtained by mutating `principalExtendedMatrix B₀` left-to-right
along `w` via `TauCeti.matrixMutation` on `Function.Embedding.inl : I ↪ I ⊕ I`. -/
def principalExtendedAtWord (B₀ : Matrix I I ℤ) (w : List I) : Matrix (I ⊕ I) I ℤ :=
  extendedMatrixAtWord (principalExtendedMatrix B₀) w

theorem principalExtendedAtWord_def (B₀ : Matrix I I ℤ) (w : List I) :
    principalExtendedAtWord B₀ w =
      w.foldl (matrixMutation (Function.Embedding.inl : I ↪ I ⊕ I))
        (principalExtendedMatrix B₀) := rfl

/-- `principalExtendedAtWord B₀ w` agrees definitionally with `extendedMatrixAtWord` evaluated on
`principalExtendedMatrix B₀`. -/
@[grind =] theorem principalExtendedAtWord_eq_extendedMatrixAtWord (B₀ : Matrix I I ℤ)
    (w : List I) :
    principalExtendedAtWord B₀ w = extendedMatrixAtWord (principalExtendedMatrix B₀) w := rfl

@[simp] theorem extendedMatrixAtWord_principalExtendedMatrix (B₀ : Matrix I I ℤ) (w : List I) :
    extendedMatrixAtWord (principalExtendedMatrix B₀) w = principalExtendedAtWord B₀ w := rfl

@[simp, grind =] theorem principalExtendedAtWord_nil (B₀ : Matrix I I ℤ) :
    principalExtendedAtWord B₀ [] = principalExtendedMatrix B₀ := rfl

/-- Appending `w₂` folds extended matrix mutation over `w₂` from `principalExtendedAtWord B₀ w₁`. -/
theorem principalExtendedAtWord_append (B₀ : Matrix I I ℤ) (w₁ w₂ : List I) :
    principalExtendedAtWord B₀ (w₁ ++ w₂) =
      w₂.foldl (matrixMutation (Function.Embedding.inl : I ↪ I ⊕ I))
        (principalExtendedAtWord B₀ w₁) := List.foldl_append

@[simp, grind =]
theorem principalExtendedAtWord_append_singleton (B₀ : Matrix I I ℤ) (w : List I) (k : I) :
    principalExtendedAtWord B₀ (w ++ [k]) =
      matrixMutation (Function.Embedding.inl : I ↪ I ⊕ I) (principalExtendedAtWord B₀ w) k := by
  rw [principalExtendedAtWord_append, List.foldl_cons, List.foldl_nil]

/-- Restricting `principalExtendedAtWord B₀ w` to its mutable rows `Sum.inl` equals
`matrixAtWord B₀ w`. -/
@[simp, grind =] theorem submatrix_inl_principalExtendedAtWord (B₀ : Matrix I I ℤ) (w : List I) :
    (principalExtendedAtWord B₀ w).submatrix Function.Embedding.inl id = matrixAtWord B₀ w := by
  rw [principalExtendedAtWord_eq_extendedMatrixAtWord, submatrix_inl_extendedMatrixAtWord,
    submatrix_inl_principalExtendedMatrix]

/-- A word `w` is a *sign-coherent step sequence* relative to an initial extended matrix `M₀` if
at every split `w = u ++ k :: v`, direction `k` is green or red in `extendedMatrixAtWord M₀ u`. -/
def IsSignCoherentExtendedStepSeq (M₀ : Matrix (I ⊕ I) I ℤ) (w : List I) : Prop :=
  ∀ (u : List I) (k : I) (v : List I), w = u ++ k :: v →
    IsGreenDirection (extendedMatrixAtWord M₀ u) k ∨
      IsRedDirection (extendedMatrixAtWord M₀ u) k

theorem isSignCoherentExtendedStepSeq_def (M₀ : Matrix (I ⊕ I) I ℤ) (w : List I) :
    IsSignCoherentExtendedStepSeq M₀ w =
      ∀ (u : List I) (k : I) (v : List I), w = u ++ k :: v →
        IsGreenDirection (extendedMatrixAtWord M₀ u) k ∨
          IsRedDirection (extendedMatrixAtWord M₀ u) k := rfl

/-- Equivalence unfolding `IsSignCoherentExtendedStepSeq M₀ w` into green-or-red directionality
at every split of `w`. -/
@[grind =] theorem isSignCoherentExtendedStepSeq_iff {M₀ : Matrix (I ⊕ I) I ℤ} {w : List I} :
    IsSignCoherentExtendedStepSeq M₀ w ↔
      ∀ (u : List I) (k : I) (v : List I), w = u ++ k :: v →
        IsGreenDirection (extendedMatrixAtWord M₀ u) k ∨
          IsRedDirection (extendedMatrixAtWord M₀ u) k := Iff.rfl

@[simp] theorem isSignCoherentExtendedStepSeq_nil (M₀ : Matrix (I ⊕ I) I ℤ) :
    IsSignCoherentExtendedStepSeq M₀ [] := by
  intro u k v h; cases u <;> simp at h

@[simp, grind =] theorem isSignCoherentExtendedStepSeq_append_singleton
    (M₀ : Matrix (I ⊕ I) I ℤ) (w : List I) (k : I) :
    IsSignCoherentExtendedStepSeq M₀ (w ++ [k]) ↔
      IsSignCoherentExtendedStepSeq M₀ w ∧
        (IsGreenDirection (extendedMatrixAtWord M₀ w) k ∨
          IsRedDirection (extendedMatrixAtWord M₀ w) k) := forall_split_append_singleton_iff w k

/-- A word `w` is a *green sequence* relative to an initial extended matrix `M₀` if at every split
`w = u ++ k :: v`, direction `k` is green in `extendedMatrixAtWord M₀ u`. -/
def IsGreenExtendedStepSeq (M₀ : Matrix (I ⊕ I) I ℤ) (w : List I) : Prop :=
  ∀ (u : List I) (k : I) (v : List I), w = u ++ k :: v →
    IsGreenDirection (extendedMatrixAtWord M₀ u) k

theorem isGreenExtendedStepSeq_def (M₀ : Matrix (I ⊕ I) I ℤ) (w : List I) :
    IsGreenExtendedStepSeq M₀ w =
      ∀ (u : List I) (k : I) (v : List I), w = u ++ k :: v →
        IsGreenDirection (extendedMatrixAtWord M₀ u) k := rfl

/-- Equivalence unfolding `IsGreenExtendedStepSeq M₀ w` into green directionality at every
split of `w`. -/
@[grind =] theorem isGreenExtendedStepSeq_iff {M₀ : Matrix (I ⊕ I) I ℤ} {w : List I} :
    IsGreenExtendedStepSeq M₀ w ↔
      ∀ (u : List I) (k : I) (v : List I), w = u ++ k :: v →
        IsGreenDirection (extendedMatrixAtWord M₀ u) k := Iff.rfl

@[simp] theorem isGreenExtendedStepSeq_nil (M₀ : Matrix (I ⊕ I) I ℤ) :
    IsGreenExtendedStepSeq M₀ [] := by
  intro u k v h; cases u <;> simp at h

@[simp, grind =] theorem isGreenExtendedStepSeq_append_singleton
    (M₀ : Matrix (I ⊕ I) I ℤ) (w : List I) (k : I) :
    IsGreenExtendedStepSeq M₀ (w ++ [k]) ↔
      IsGreenExtendedStepSeq M₀ w ∧ IsGreenDirection (extendedMatrixAtWord M₀ w) k :=
  forall_split_append_singleton_iff w k

/-- Every green sequence for `M₀` is a sign-coherent step sequence for `M₀`. -/
theorem IsGreenExtendedStepSeq.isSignCoherentExtendedStepSeq {M₀ : Matrix (I ⊕ I) I ℤ}
    {w : List I} (hg : IsGreenExtendedStepSeq M₀ w) : IsSignCoherentExtendedStepSeq M₀ w :=
  fun u k v hw ↦ Or.inl (hg u k v hw)

/-- A word `w` is a *sign-coherent step sequence* from `B₀` if at every split `w = u ++ k :: v`,
direction `k` is green or red in `principalExtendedAtWord B₀ u`. -/
def IsSignCoherentStepSeq (B₀ : Matrix I I ℤ) (w : List I) : Prop :=
  ∀ (u : List I) (k : I) (v : List I), w = u ++ k :: v →
    IsGreenDirection (principalExtendedAtWord B₀ u) k ∨
      IsRedDirection (principalExtendedAtWord B₀ u) k

theorem isSignCoherentStepSeq_def (B₀ : Matrix I I ℤ) (w : List I) :
    IsSignCoherentStepSeq B₀ w =
      ∀ (u : List I) (k : I) (v : List I), w = u ++ k :: v →
        IsGreenDirection (principalExtendedAtWord B₀ u) k ∨
          IsRedDirection (principalExtendedAtWord B₀ u) k := rfl

/-- Equivalence unfolding `IsSignCoherentStepSeq B₀ w` into green-or-red directionality along
`principalExtendedAtWord B₀` at every split of `w`. -/
@[grind =] theorem isSignCoherentStepSeq_iff {B₀ : Matrix I I ℤ} {w : List I} :
    IsSignCoherentStepSeq B₀ w ↔
      ∀ (u : List I) (k : I) (v : List I), w = u ++ k :: v →
        IsGreenDirection (principalExtendedAtWord B₀ u) k ∨
          IsRedDirection (principalExtendedAtWord B₀ u) k := Iff.rfl

/-- Sign-coherent step sequences from `B₀` coincide with sign-coherent extended step sequences from
`principalExtendedMatrix B₀`. -/
@[grind =] theorem isSignCoherentStepSeq_iff_extended {B₀ : Matrix I I ℤ} {w : List I} :
    IsSignCoherentStepSeq B₀ w ↔ IsSignCoherentExtendedStepSeq (principalExtendedMatrix B₀) w :=
  Iff.rfl

@[simp] theorem isSignCoherentExtendedStepSeq_principalExtendedMatrix {B₀ : Matrix I I ℤ}
    {w : List I} :
    IsSignCoherentExtendedStepSeq (principalExtendedMatrix B₀) w ↔ IsSignCoherentStepSeq B₀ w :=
  Iff.rfl

@[simp] theorem isSignCoherentStepSeq_nil (B₀ : Matrix I I ℤ) : IsSignCoherentStepSeq B₀ [] := by
  intro u k v h; cases u <;> simp at h

@[simp, grind =]
theorem isSignCoherentStepSeq_append_singleton (B₀ : Matrix I I ℤ) (w : List I) (k : I) :
    IsSignCoherentStepSeq B₀ (w ++ [k]) ↔
      IsSignCoherentStepSeq B₀ w ∧
        (IsGreenDirection (principalExtendedAtWord B₀ w) k ∨
          IsRedDirection (principalExtendedAtWord B₀ w) k) := forall_split_append_singleton_iff w k

/-- A word `w` is a *green step sequence* from `B₀` if at every split `w = u ++ k :: v`,
direction `k` is green in `principalExtendedAtWord B₀ u`. -/
def IsGreenStepSeq (B₀ : Matrix I I ℤ) (w : List I) : Prop :=
  ∀ (u : List I) (k : I) (v : List I), w = u ++ k :: v →
    IsGreenDirection (principalExtendedAtWord B₀ u) k

theorem isGreenStepSeq_def (B₀ : Matrix I I ℤ) (w : List I) :
    IsGreenStepSeq B₀ w =
      ∀ (u : List I) (k : I) (v : List I), w = u ++ k :: v →
        IsGreenDirection (principalExtendedAtWord B₀ u) k := rfl

/-- Equivalence unfolding `IsGreenStepSeq B₀ w` into green directionality along
`principalExtendedAtWord B₀` at every split of `w`. -/
@[grind =] theorem isGreenStepSeq_iff {B₀ : Matrix I I ℤ} {w : List I} :
    IsGreenStepSeq B₀ w ↔
      ∀ (u : List I) (k : I) (v : List I), w = u ++ k :: v →
        IsGreenDirection (principalExtendedAtWord B₀ u) k := Iff.rfl

/-- Green step sequences from `B₀` coincide with green extended step sequences from
`principalExtendedMatrix B₀`. -/
@[grind =] theorem isGreenStepSeq_iff_extended {B₀ : Matrix I I ℤ} {w : List I} :
    IsGreenStepSeq B₀ w ↔ IsGreenExtendedStepSeq (principalExtendedMatrix B₀) w := Iff.rfl

@[simp] theorem isGreenExtendedStepSeq_principalExtendedMatrix {B₀ : Matrix I I ℤ} {w : List I} :
    IsGreenExtendedStepSeq (principalExtendedMatrix B₀) w ↔ IsGreenStepSeq B₀ w := Iff.rfl

@[simp] theorem isGreenStepSeq_nil (B₀ : Matrix I I ℤ) : IsGreenStepSeq B₀ [] := by
  intro u k v h; cases u <;> simp at h

@[simp, grind =] theorem isGreenStepSeq_append_singleton (B₀ : Matrix I I ℤ) (w : List I) (k : I) :
    IsGreenStepSeq B₀ (w ++ [k]) ↔
      IsGreenStepSeq B₀ w ∧ IsGreenDirection (principalExtendedAtWord B₀ w) k :=
  forall_split_append_singleton_iff w k

/-- Every green step sequence is a sign-coherent step sequence. -/
theorem IsGreenStepSeq.isSignCoherentStepSeq {B₀ : Matrix I I ℤ} {w : List I}
    (hg : IsGreenStepSeq B₀ w) : IsSignCoherentStepSeq B₀ w := fun u k v hw ↦ Or.inl (hg u k v hw)

/-- If every principal extended matrix `principalExtendedAtWord B₀ u` is sign-coherent, then every
word `w` is a sign-coherent step sequence from `B₀`. -/
theorem isSignCoherentStepSeq_of_forall_isSignCoherentExtended {B₀ : Matrix I I ℤ}
    (h : ∀ u : List I, IsSignCoherentExtended (principalExtendedAtWord B₀ u)) (w : List I) :
    IsSignCoherentStepSeq B₀ w :=
  fun u k _ _ ↦ isGreenDirection_or_isRedDirection_iff.mpr (h u k)

/-- Mutating an extended matrix `M` in direction `k` negates row `k` of `framedCMatrix M`. -/
@[simp, grind =] theorem framedCMatrix_matrixMutation_apply_same (M : Matrix (I ⊕ I) I ℤ) (k : I) :
    framedCMatrix (matrixMutation (Function.Embedding.inl : I ↪ I ⊕ I) M k) k =
      -framedCMatrix M k := by ext j; simp

/-- Entrywise formula for `framedCMatrix` under extended matrix mutation away from row `k`. -/
theorem framedCMatrix_matrixMutation_apply_of_ne {M : Matrix (I ⊕ I) I ℤ} {k i : I} (hi : i ≠ k)
    (j : I) :
    framedCMatrix (matrixMutation (Function.Embedding.inl : I ↪ I ⊕ I) M k) i j =
      framedCMatrix M i j + (framedCMatrix M k j)⁺ * (M (Sum.inl k) i)⁺ -
        (framedCMatrix M k j)⁻ * (M (Sum.inl k) i)⁻ := by
  rw [framedCMatrix_apply, matrixMutation_apply_of_ne (by simp) hi]; rfl

end PrincipalExtendedDecidable

section PrincipalExtendedFintype

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- At a green direction `k`, extended mutation acts on `framedCMatrix M` by left multiplication
with `rowTransvectionNegMatrix k (fun i ↦ (M (Sum.inl k) i)⁺)`. -/
theorem framedCMatrix_matrixMutation_of_isGreenDirection {M : Matrix (I ⊕ I) I ℤ} {k : I}
    (hg : IsGreenDirection M k) :
    framedCMatrix (matrixMutation (Function.Embedding.inl : I ↪ I ⊕ I) M k) =
      rowTransvectionNegMatrix k (fun i ↦ (M (Sum.inl k) i)⁺) * framedCMatrix M := by
  ext i j; rw [framedCMatrix_apply, rowTransvectionNegMatrix_mul_apply]
  by_cases hi : i = k
  · subst hi; simp
  · rw [matrixMutation_apply_of_ne (by simp) hi]
    simp only [hi, ↓reduceIte, Function.Embedding.inl_apply, framedCMatrix_apply,
      posPart_eq_self.mpr (hg j), negPart_eq_zero.mpr (hg j)]; ring

/-- At a red direction `k`, extended mutation acts on `framedCMatrix M` by left multiplication with
`rowTransvectionNegMatrix k (fun i ↦ (M (Sum.inl k) i)⁻)`. -/
theorem framedCMatrix_matrixMutation_of_isRedDirection {M : Matrix (I ⊕ I) I ℤ} {k : I}
    (hr : IsRedDirection M k) :
    framedCMatrix (matrixMutation (Function.Embedding.inl : I ↪ I ⊕ I) M k) =
      rowTransvectionNegMatrix k (fun i ↦ (M (Sum.inl k) i)⁻) * framedCMatrix M := by
  ext i j; rw [framedCMatrix_apply, rowTransvectionNegMatrix_mul_apply]
  by_cases hi : i = k
  · subst hi; simp
  · rw [matrixMutation_apply_of_ne (by simp) hi]
    simp only [hi, ↓reduceIte, Function.Embedding.inl_apply, framedCMatrix_apply,
      posPart_eq_zero.mpr (hr j), negPart_eq_neg.mpr (hr j)]; ring

/-- Mutating `M` in any green or red direction negates `(framedCMatrix M).det`. -/
theorem det_framedCMatrix_matrixMutation_of_green_or_red {M : Matrix (I ⊕ I) I ℤ} {k : I}
    (h : IsGreenDirection M k ∨ IsRedDirection M k) :
    (framedCMatrix (matrixMutation (Function.Embedding.inl : I ↪ I ⊕ I) M k)).det =
      -(framedCMatrix M).det := by
  rcases h with hg | hr
  · rw [framedCMatrix_matrixMutation_of_isGreenDirection hg, det_mul, det_rowTransvectionNegMatrix,
      neg_one_mul]
  · rw [framedCMatrix_matrixMutation_of_isRedDirection hr, det_mul, det_rowTransvectionNegMatrix,
      neg_one_mul]

/-- One-step Fomin–Zelevinsky alignment between `framedCMatrix` and `cMatrixMutation`. -/
theorem framedCMatrix_matrixMutation_of_isSignCoherentVec {M : Matrix (I ⊕ I) I ℤ} {k : I}
    (hk : IsSignCoherentVec (framedCMatrix M k)) :
    framedCMatrix (matrixMutation (Function.Embedding.inl : I ↪ I ⊕ I) M k) =
      cMatrixMutation (framedCMatrix M) (M.submatrix Function.Embedding.inl id) k := by
  rcases hk with hpos | hneg
  · rw [framedCMatrix_matrixMutation_of_isGreenDirection hpos,
      cMatrixMutation_eq_rowTransvectionNegMatrix_mul]
    by_cases hex : ∃ j : I, 0 < framedCMatrix M k j
    · rw [cVectorSign_eq_one_iff.mpr hex]; simp
    · ext i j
      rw [rowTransvectionNegMatrix_mul_apply, rowTransvectionNegMatrix_mul_apply]
      have hzero : M (Sum.inr j) k = 0 := le_antisymm (not_lt.mp fun hj ↦ hex ⟨j, hj⟩) (hpos j)
      simp [hzero]
  · rw [framedCMatrix_matrixMutation_of_isRedDirection hneg,
      cMatrixMutation_eq_rowTransvectionNegMatrix_mul, cVectorSign_eq_neg_one_iff.mpr hneg]
    simp

/-- Along any sign-coherent step sequence `w` from an initial extended matrix `M₀`,
`framedCMatrix (extendedMatrixAtWord M₀ w)` has determinant
`(-1) ^ w.length * (framedCMatrix M₀).det`. -/
theorem det_framedCMatrix_of_isSignCoherentExtendedStepSeq {M₀ : Matrix (I ⊕ I) I ℤ} {w : List I}
    (hw : IsSignCoherentExtendedStepSeq M₀ w) :
    (framedCMatrix (extendedMatrixAtWord M₀ w)).det =
      (-1 : ℤ) ^ w.length * (framedCMatrix M₀).det := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u k ih =>
    obtain ⟨hu, hk⟩ := (isSignCoherentExtendedStepSeq_append_singleton M₀ u k).mp hw
    rw [extendedMatrixAtWord_append_singleton,
      det_framedCMatrix_matrixMutation_of_green_or_red hk, ih hu, List.length_append,
      List.length_singleton, pow_add, pow_one]
    ring

/-- Along any green sequence `w` from an initial extended matrix `M₀`,
`framedCMatrix (extendedMatrixAtWord M₀ w)` has determinant
`(-1) ^ w.length * (framedCMatrix M₀).det`. -/
theorem det_framedCMatrix_of_isGreenExtendedStepSeq {M₀ : Matrix (I ⊕ I) I ℤ} {w : List I}
    (hw : IsGreenExtendedStepSeq M₀ w) :
    (framedCMatrix (extendedMatrixAtWord M₀ w)).det =
      (-1 : ℤ) ^ w.length * (framedCMatrix M₀).det :=
  det_framedCMatrix_of_isSignCoherentExtendedStepSeq hw.isSignCoherentExtendedStepSeq

/-- Along any sign-coherent step sequence `w`, `framedCMatrix (principalExtendedAtWord B₀ w)` has
determinant `(-1) ^ w.length`. -/
theorem det_framedCMatrix_of_isSignCoherentStepSeq {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsSignCoherentStepSeq B₀ w) :
    (framedCMatrix (principalExtendedAtWord B₀ w)).det = (-1 : ℤ) ^ w.length := by
  rw [principalExtendedAtWord_eq_extendedMatrixAtWord,
    det_framedCMatrix_of_isSignCoherentExtendedStepSeq (isSignCoherentStepSeq_iff_extended.mp hw),
    framedCMatrix_principalExtendedMatrix, det_one, mul_one]

/-- Along any sign-coherent step sequence `w`, `(framedCMatrix (principalExtendedAtWord B₀ w)).det`
is `1` or `-1`. -/
theorem det_framedCMatrix_eq_one_or_neg_one_of_isSignCoherentStepSeq {B₀ : Matrix I I ℤ}
    {w : List I} (hw : IsSignCoherentStepSeq B₀ w) :
    (framedCMatrix (principalExtendedAtWord B₀ w)).det = 1 ∨
      (framedCMatrix (principalExtendedAtWord B₀ w)).det = -1 := by
  rw [det_framedCMatrix_of_isSignCoherentStepSeq hw]; exact neg_one_pow_eq_or ℤ w.length

/-- Along any sign-coherent step sequence `w`, `framedCMatrix (principalExtendedAtWord B₀ w)` is
unimodular over `ℤ`. -/
theorem isUnit_det_framedCMatrix_of_isSignCoherentStepSeq {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsSignCoherentStepSeq B₀ w) :
    IsUnit (framedCMatrix (principalExtendedAtWord B₀ w)).det := by
  rw [det_framedCMatrix_of_isSignCoherentStepSeq hw]; exact IsUnit.pow w.length isUnit_neg_one

/-- Along any green step sequence `w`, `framedCMatrix (principalExtendedAtWord B₀ w)` has
determinant `(-1) ^ w.length`. -/
theorem det_framedCMatrix_of_isGreenStepSeq {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsGreenStepSeq B₀ w) :
    (framedCMatrix (principalExtendedAtWord B₀ w)).det = (-1 : ℤ) ^ w.length :=
  det_framedCMatrix_of_isSignCoherentStepSeq hw.isSignCoherentStepSeq

/-- Along any green step sequence `w`, `(framedCMatrix (principalExtendedAtWord B₀ w)).det` is `1`
or `-1`. -/
theorem det_framedCMatrix_eq_one_or_neg_one_of_isGreenStepSeq {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsGreenStepSeq B₀ w) :
    (framedCMatrix (principalExtendedAtWord B₀ w)).det = 1 ∨
      (framedCMatrix (principalExtendedAtWord B₀ w)).det = -1 :=
  det_framedCMatrix_eq_one_or_neg_one_of_isSignCoherentStepSeq hw.isSignCoherentStepSeq

/-- Along any green step sequence `w`, `framedCMatrix (principalExtendedAtWord B₀ w)` is unimodular
over `ℤ`. -/
theorem isUnit_det_framedCMatrix_of_isGreenStepSeq {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsGreenStepSeq B₀ w) : IsUnit (framedCMatrix (principalExtendedAtWord B₀ w)).det :=
  isUnit_det_framedCMatrix_of_isSignCoherentStepSeq hw.isSignCoherentStepSeq

/-- Canonical `ℤ`-linear automorphism `(I → ℤ) ≃ₗ[ℤ] (I → ℤ)` induced by the rows of
`framedCMatrix (principalExtendedAtWord B₀ w)` along a sign-coherent step sequence `w`. -/
noncomputable def signCoherentFramedCMatrixLinearEquiv {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsSignCoherentStepSeq B₀ w) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ) :=
  unimodularRowLinearEquiv (framedCMatrix (principalExtendedAtWord B₀ w))
    (isUnit_det_framedCMatrix_of_isSignCoherentStepSeq hw)

theorem signCoherentFramedCMatrixLinearEquiv_def {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsSignCoherentStepSeq B₀ w) :
    signCoherentFramedCMatrixLinearEquiv hw =
      unimodularRowLinearEquiv (framedCMatrix (principalExtendedAtWord B₀ w))
        (isUnit_det_framedCMatrix_of_isSignCoherentStepSeq hw) := rfl

@[simp, grind =]
theorem signCoherentFramedCMatrixLinearEquiv_apply {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsSignCoherentStepSeq B₀ w) (x : I → ℤ) :
    signCoherentFramedCMatrixLinearEquiv hw x =
      x ᵥ* framedCMatrix (principalExtendedAtWord B₀ w) := rfl

@[simp, grind =]
theorem signCoherentFramedCMatrixLinearEquiv_symm_apply {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsSignCoherentStepSeq B₀ w) (x : I → ℤ) :
    (signCoherentFramedCMatrixLinearEquiv hw).symm x =
      x ᵥ* (framedCMatrix (principalExtendedAtWord B₀ w))⁻¹ := rfl

/-- `signCoherentFramedCMatrixLinearEquiv hw` sends `Pi.single i 1` to the `i`-th row of
`framedCMatrix (principalExtendedAtWord B₀ w)`. -/
@[grind =] theorem signCoherentFramedCMatrixLinearEquiv_single_one {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsSignCoherentStepSeq B₀ w) (i : I) :
    signCoherentFramedCMatrixLinearEquiv hw (Pi.single i 1) =
      framedCMatrix (principalExtendedAtWord B₀ w) i :=
  unimodularRowLinearEquiv_single_one _ _ i

/-- Canonical `ℤ`-linear automorphism `(I → ℤ) ≃ₗ[ℤ] (I → ℤ)` induced by the rows of
`framedCMatrix (principalExtendedAtWord B₀ w)` along a green step sequence `w`. -/
noncomputable def greenFramedCMatrixLinearEquiv {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsGreenStepSeq B₀ w) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ) :=
  signCoherentFramedCMatrixLinearEquiv hw.isSignCoherentStepSeq

theorem greenFramedCMatrixLinearEquiv_def {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsGreenStepSeq B₀ w) :
    greenFramedCMatrixLinearEquiv hw =
      signCoherentFramedCMatrixLinearEquiv hw.isSignCoherentStepSeq := rfl

@[simp, grind =]
theorem greenFramedCMatrixLinearEquiv_apply {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsGreenStepSeq B₀ w) (x : I → ℤ) :
    greenFramedCMatrixLinearEquiv hw x =
      x ᵥ* framedCMatrix (principalExtendedAtWord B₀ w) := rfl

@[simp, grind =]
theorem greenFramedCMatrixLinearEquiv_symm_apply {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsGreenStepSeq B₀ w) (x : I → ℤ) :
    (greenFramedCMatrixLinearEquiv hw).symm x =
      x ᵥ* (framedCMatrix (principalExtendedAtWord B₀ w))⁻¹ := rfl

/-- `greenFramedCMatrixLinearEquiv hw` sends `Pi.single i 1` to the `i`-th row of
`framedCMatrix (principalExtendedAtWord B₀ w)`. -/
@[grind =] theorem greenFramedCMatrixLinearEquiv_single_one {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsGreenStepSeq B₀ w) (i : I) :
    greenFramedCMatrixLinearEquiv hw (Pi.single i 1) =
      framedCMatrix (principalExtendedAtWord B₀ w) i :=
  signCoherentFramedCMatrixLinearEquiv_single_one hw.isSignCoherentStepSeq i

/-- Along any sign-coherent step sequence `w`, `framedCMatrix (principalExtendedAtWord B₀ w)`
equals `(ySeedAtWord B₀ w).cMatrix`. -/
theorem framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_isSignCoherentStepSeq
    {B₀ : Matrix I I ℤ} {w : List I} (hw : IsSignCoherentStepSeq B₀ w) :
    framedCMatrix (principalExtendedAtWord B₀ w) = (ySeedAtWord B₀ w).cMatrix := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u k ih =>
    obtain ⟨hu, hk⟩ := (isSignCoherentStepSeq_append_singleton B₀ u k).mp hw
    rw [principalExtendedAtWord_append_singleton,
      framedCMatrix_matrixMutation_of_isSignCoherentVec
        (isGreenDirection_or_isRedDirection_iff.mp hk),
      ih hu, submatrix_inl_principalExtendedAtWord, ySeedAtWord_append_singleton,
      TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange]

/-- Fomin–Zelevinsky tropical alignment: when `B₀` has a sign-coherent tropical `Y`-seed pattern,
`framedCMatrix (principalExtendedAtWord B₀ w)` equals `(ySeedAtWord B₀ w).cMatrix` for all `w`. -/
theorem framedCMatrix_principalExtendedAtWord_eq_cMatrix {B₀ : Matrix I I ℤ}
    (hB₀ : HasSignCoherentYSeedPattern B₀) (w : List I) :
    framedCMatrix (principalExtendedAtWord B₀ w) = (ySeedAtWord B₀ w).cMatrix := by
  have hAll := (hasSignCoherentYSeedPattern_iff_forall_word B₀).mp hB₀
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u k ih =>
    have hk : IsSignCoherentVec (framedCMatrix (principalExtendedAtWord B₀ u) k) := by
      rw [ih]; exact hAll u k
    rw [principalExtendedAtWord_append_singleton,
      framedCMatrix_matrixMutation_of_isSignCoherentVec hk, ih,
      submatrix_inl_principalExtendedAtWord, ySeedAtWord_append_singleton,
      TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange]

/-- Exact equivalence between sign coherence of the tropical `Y`-seed pattern of `B₀` and sign
coherence of all principal extended matrices `principalExtendedAtWord B₀ w`. -/
theorem hasSignCoherentYSeedPattern_iff_forall_isSignCoherentExtended (B₀ : Matrix I I ℤ) :
    HasSignCoherentYSeedPattern B₀ ↔
      ∀ w : List I, IsSignCoherentExtended (principalExtendedAtWord B₀ w) := by
  refine ⟨fun hB₀ w k ↦ ?_, fun hExt ↦ ?_⟩
  · rw [framedCMatrix_principalExtendedAtWord_eq_cMatrix hB₀ w]
    exact (hasSignCoherentYSeedPattern_iff_forall_word B₀).mp hB₀ w k
  · rw [hasSignCoherentYSeedPattern_iff_forall_word]; intro w i
    rw [← framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_isSignCoherentStepSeq
      fun u k _ _ ↦ hExt u k]
    exact hExt w i

/-- When every principal extended matrix `principalExtendedAtWord B₀ u` is sign-coherent,
`framedCMatrix (principalExtendedAtWord B₀ w)` equals `(ySeedAtWord B₀ w).cMatrix` for all `w`. -/
theorem framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_forall_isSignCoherentExtended
    {B₀ : Matrix I I ℤ}
    (h : ∀ u : List I, IsSignCoherentExtended (principalExtendedAtWord B₀ u)) (w : List I) :
    framedCMatrix (principalExtendedAtWord B₀ w) = (ySeedAtWord B₀ w).cMatrix :=
  framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_isSignCoherentStepSeq
    (isSignCoherentStepSeq_of_forall_isSignCoherentExtended h w)

/-- When every principal extended matrix `principalExtendedAtWord B₀ u` is sign-coherent,
`framedCMatrix (principalExtendedAtWord B₀ w)` has determinant `(-1) ^ w.length` for all `w`. -/
theorem det_framedCMatrix_of_forall_isSignCoherentExtended {B₀ : Matrix I I ℤ}
    (h : ∀ u : List I, IsSignCoherentExtended (principalExtendedAtWord B₀ u)) (w : List I) :
    (framedCMatrix (principalExtendedAtWord B₀ w)).det = (-1 : ℤ) ^ w.length :=
  det_framedCMatrix_of_isSignCoherentStepSeq
    (isSignCoherentStepSeq_of_forall_isSignCoherentExtended h w)

/-- When every principal extended matrix `principalExtendedAtWord B₀ u` is sign-coherent,
`(framedCMatrix (principalExtendedAtWord B₀ w)).det` is `1` or `-1` for all `w`. -/
theorem det_framedCMatrix_eq_one_or_neg_one_of_forall_isSignCoherentExtended {B₀ : Matrix I I ℤ}
    (h : ∀ u : List I, IsSignCoherentExtended (principalExtendedAtWord B₀ u)) (w : List I) :
    (framedCMatrix (principalExtendedAtWord B₀ w)).det = 1 ∨
      (framedCMatrix (principalExtendedAtWord B₀ w)).det = -1 :=
  det_framedCMatrix_eq_one_or_neg_one_of_isSignCoherentStepSeq
    (isSignCoherentStepSeq_of_forall_isSignCoherentExtended h w)

/-- When every principal extended matrix `principalExtendedAtWord B₀ u` is sign-coherent,
`framedCMatrix (principalExtendedAtWord B₀ w)` is unimodular over `ℤ` for all `w`. -/
theorem isUnit_det_framedCMatrix_of_forall_isSignCoherentExtended {B₀ : Matrix I I ℤ}
    (h : ∀ u : List I, IsSignCoherentExtended (principalExtendedAtWord B₀ u)) (w : List I) :
    IsUnit (framedCMatrix (principalExtendedAtWord B₀ w)).det :=
  isUnit_det_framedCMatrix_of_isSignCoherentStepSeq
    (isSignCoherentStepSeq_of_forall_isSignCoherentExtended h w)

end PrincipalExtendedFintype

section PrincipalExtendedFinite

variable {I : Type*} [Finite I] [DecidableEq I]

/-- Along any sign-coherent step sequence `w`, the rows of
`framedCMatrix (principalExtendedAtWord B₀ w)` are `ℤ`-linearly independent. -/
theorem linearIndependent_framedCMatrix_of_isSignCoherentStepSeq {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsSignCoherentStepSeq B₀ w) :
    LinearIndependent ℤ (fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) := by
  let _ : Fintype I := Fintype.ofFinite I
  exact linearIndependent_rows_of_isUnit_det (isUnit_det_framedCMatrix_of_isSignCoherentStepSeq hw)

/-- Along any sign-coherent step sequence `w`, the rows of
`framedCMatrix (principalExtendedAtWord B₀ w)` span `I → ℤ` over `ℤ`. -/
theorem span_framedCMatrix_eq_top_of_isSignCoherentStepSeq {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsSignCoherentStepSeq B₀ w) :
    Submodule.span ℤ (Set.range fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) =
      ⊤ := by
  let _ : Fintype I := Fintype.ofFinite I
  exact span_rows_eq_top_of_isUnit_det (isUnit_det_framedCMatrix_of_isSignCoherentStepSeq hw)

/-- Along any sign-coherent step sequence `w`, no row of
`framedCMatrix (principalExtendedAtWord B₀ w)` vanishes. -/
theorem framedCMatrix_ne_zero_of_isSignCoherentStepSeq {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsSignCoherentStepSeq B₀ w) (i : I) :
    framedCMatrix (principalExtendedAtWord B₀ w) i ≠ 0 :=
  (linearIndependent_framedCMatrix_of_isSignCoherentStepSeq hw).ne_zero i

/-- Along any green step sequence `w`, the rows of `framedCMatrix (principalExtendedAtWord B₀ w)`
are `ℤ`-linearly independent. -/
theorem linearIndependent_framedCMatrix_of_isGreenStepSeq {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsGreenStepSeq B₀ w) :
    LinearIndependent ℤ (fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) :=
  linearIndependent_framedCMatrix_of_isSignCoherentStepSeq hw.isSignCoherentStepSeq

/-- Along any green step sequence `w`, the rows of `framedCMatrix (principalExtendedAtWord B₀ w)`
span `I → ℤ` over `ℤ`. -/
theorem span_framedCMatrix_eq_top_of_isGreenStepSeq {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsGreenStepSeq B₀ w) :
    Submodule.span ℤ (Set.range fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) = ⊤ :=
  span_framedCMatrix_eq_top_of_isSignCoherentStepSeq hw.isSignCoherentStepSeq

/-- Along any green step sequence `w`, no row of `framedCMatrix (principalExtendedAtWord B₀ w)`
vanishes. -/
theorem framedCMatrix_ne_zero_of_isGreenStepSeq {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsGreenStepSeq B₀ w) (i : I) :
    framedCMatrix (principalExtendedAtWord B₀ w) i ≠ 0 :=
  framedCMatrix_ne_zero_of_isSignCoherentStepSeq hw.isSignCoherentStepSeq i

/-- When every principal extended matrix `principalExtendedAtWord B₀ u` is sign-coherent, the rows
of `framedCMatrix (principalExtendedAtWord B₀ w)` are `ℤ`-linearly independent for all `w`. -/
theorem linearIndependent_framedCMatrix_of_forall_isSignCoherentExtended {B₀ : Matrix I I ℤ}
    (h : ∀ u : List I, IsSignCoherentExtended (principalExtendedAtWord B₀ u)) (w : List I) :
    LinearIndependent ℤ (fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) :=
  linearIndependent_framedCMatrix_of_isSignCoherentStepSeq
    (isSignCoherentStepSeq_of_forall_isSignCoherentExtended h w)

/-- When every principal extended matrix `principalExtendedAtWord B₀ u` is sign-coherent, the rows
of `framedCMatrix (principalExtendedAtWord B₀ w)` span `I → ℤ` over `ℤ` for all `w`. -/
theorem span_framedCMatrix_eq_top_of_forall_isSignCoherentExtended {B₀ : Matrix I I ℤ}
    (h : ∀ u : List I, IsSignCoherentExtended (principalExtendedAtWord B₀ u)) (w : List I) :
    Submodule.span ℤ (Set.range fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) = ⊤ :=
  span_framedCMatrix_eq_top_of_isSignCoherentStepSeq
    (isSignCoherentStepSeq_of_forall_isSignCoherentExtended h w)

/-- When every principal extended matrix `principalExtendedAtWord B₀ u` is sign-coherent, no row
of `framedCMatrix (principalExtendedAtWord B₀ w)` vanishes for any `w`. -/
theorem framedCMatrix_ne_zero_of_forall_isSignCoherentExtended {B₀ : Matrix I I ℤ}
    (h : ∀ u : List I, IsSignCoherentExtended (principalExtendedAtWord B₀ u)) (w : List I)
    (i : I) :
    framedCMatrix (principalExtendedAtWord B₀ w) i ≠ 0 :=
  framedCMatrix_ne_zero_of_isSignCoherentStepSeq
    (isSignCoherentStepSeq_of_forall_isSignCoherentExtended h w) i

end PrincipalExtendedFinite

/-! ### 2. Witnesses and Sharpness Counterexamples -/

/-- Positive nontrivial witness on `Fin 2`: the type-$A_2$ skew-symmetric exchange matrix `B₀` with
`B₀ 0 1 = 1` and `B₀ 1 0 = -1` admits the green and sign-coherent step sequence `[0, 1]` with
`(framedCMatrix (principalExtendedAtWord B₀ [0, 1])).det = 1`. -/
theorem exists_nontrivial_skewSymmetric_isGreenStepSeq_fin_two :
    ∃ B₀ : Matrix (Fin 2) (Fin 2) ℤ,
      B₀ ≠ 0 ∧
      B₀.IsSkewSymmetrizer (fun _ ↦ 1) ∧
      IsGreenStepSeq B₀ [0, 1] ∧
      IsSignCoherentStepSeq B₀ [0, 1] ∧
      (framedCMatrix (principalExtendedAtWord B₀ [0, 1])).det = 1 := by
  let B₀ : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  have hne : B₀ ≠ 0 := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [B₀] at h01
  have hskew : B₀.IsSkewSymmetrizer (fun _ ↦ 1) :=
    ⟨fun _ ↦ by norm_num, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B₀]⟩
  have hg : IsGreenStepSeq B₀ [0, 1] := by
    have hsplit : ([0, 1] : List (Fin 2)) = ([] ++ [0]) ++ [1] := rfl
    rw [hsplit, isGreenStepSeq_append_singleton, isGreenStepSeq_append_singleton]
    refine ⟨⟨isGreenStepSeq_nil B₀, isGreenDirection_principalExtendedMatrix B₀ 0⟩, fun j ↦ ?_⟩
    change 0 ≤ framedCMatrix
      (matrixMutation (Function.Embedding.inl : Fin 2 ↪ Fin 2 ⊕ Fin 2)
        (principalExtendedMatrix B₀) 0) 1 j
    rw [framedCMatrix_matrixMutation_apply_of_ne (by decide)]
    fin_cases j <;> simp [B₀]
  refine ⟨B₀, hne, hskew, hg, hg.isSignCoherentStepSeq, ?_⟩
  rw [det_framedCMatrix_of_isGreenStepSeq hg]
  norm_num

/-- Sharpness of the green/red hypothesis in `det_framedCMatrix_matrixMutation_of_green_or_red`:
an extended matrix `M` on `Fin 2` with skew-symmetric principal block and
`(framedCMatrix M).det = 1` whose mutation at direction `0` has framed determinant `-2`. -/
theorem exists_det_framedCMatrix_matrixMutation_eq_neg_two_fin_two :
    ∃ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℤ,
      (M.submatrix Function.Embedding.inl id).IsSkewSymmetrizer (fun _ ↦ 1) ∧
      (framedCMatrix M).det = 1 ∧
      ¬ (IsGreenDirection M 0 ∨ IsRedDirection M 0) ∧
      (framedCMatrix (matrixMutation (Function.Embedding.inl : Fin 2 ↪ Fin 2 ⊕ Fin 2) M 0)).det =
        -2 := by
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℤ :=
    Matrix.of fun r j ↦
      match r with
      | Sum.inl i => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
      | Sum.inr p =>
        if p = 0 ∧ j = 0 then 1 else if p = 1 ∧ j = 0 then -1 else if p = 1 ∧ j = 1 then 1 else 0
  refine ⟨M, ⟨fun _ ↦ by norm_num, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [M]⟩, ?_, ?_,
    ?_⟩
  · rw [det_fin_two]; simp [M]
  · rintro (hg | hr)
    · exact absurd (hg 1) (by simp [M])
    · exact absurd (hr 0) (by simp [M])
  · rw [det_fin_two]
    let M' := matrixMutation (Function.Embedding.inl : Fin 2 ↪ Fin 2 ⊕ Fin 2) M 0
    have h00 : framedCMatrix M' 0 0 = -1 := by simp [M', M]
    have h01 : framedCMatrix M' 0 1 = 1 := by simp [M', M]
    have h10 : framedCMatrix M' 1 0 = 1 := by
      rw [framedCMatrix_matrixMutation_apply_of_ne (by decide)]; simp [M]
    have h11 : framedCMatrix M' 1 1 = 1 := by
      rw [framedCMatrix_matrixMutation_apply_of_ne (by decide)]; simp [M]
    rw [h00, h01, h10, h11]; norm_num

/-- Negative witness on `Fin 2` showing neither `IsSignCoherentExtendedStepSeq` nor
`IsGreenExtendedStepSeq` holds universally over all extended matrices and words. -/
theorem exists_not_isSignCoherentExtendedStepSeq_fin_two :
    ∃ (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℤ) (w : List (Fin 2)),
      ¬ IsSignCoherentExtendedStepSeq M w ∧ ¬ IsGreenExtendedStepSeq M w := by
  obtain ⟨M, _, _, hnot, _⟩ := exists_det_framedCMatrix_matrixMutation_eq_neg_two_fin_two
  have hnot_sc : ¬ IsSignCoherentExtendedStepSeq M [0] := fun hw ↦ hnot (hw [] 0 [] rfl)
  exact ⟨M, [0], hnot_sc, fun hg ↦ hnot_sc hg.isSignCoherentExtendedStepSeq⟩

/-- For distinct indices `u ≠ v`, the two-letter word `[u, v]` is a green step sequence from
`nonSkewSymmetrizablePairMatrix u v`. -/
theorem isGreenStepSeq_nonSkewSymmetrizablePairMatrix {I : Type*} [DecidableEq I]
    {u v : I} (huv : u ≠ v) :
    IsGreenStepSeq (nonSkewSymmetrizablePairMatrix u v) [u, v] := by
  set B₀ := nonSkewSymmetrizablePairMatrix u v
  have hsplit : ([u, v] : List I) = ([] ++ [u]) ++ [v] := rfl
  rw [hsplit, isGreenStepSeq_append_singleton, isGreenStepSeq_append_singleton]
  refine ⟨⟨isGreenStepSeq_nil B₀, isGreenDirection_principalExtendedMatrix B₀ u⟩, fun j ↦ ?_⟩
  change 0 ≤ framedCMatrix
    (matrixMutation (Function.Embedding.inl : I ↪ I ⊕ I) (principalExtendedMatrix B₀) u) v j
  rw [framedCMatrix_matrixMutation_apply_of_ne huv.symm]
  have hpos : (principalExtendedMatrix B₀ (Sum.inl u) v)⁺ = 0 := by simp [B₀]
  have hneg : (framedCMatrix (principalExtendedMatrix B₀) u j)⁻ = 0 :=
    negPart_eq_zero.mpr (isGreenDirection_principalExtendedMatrix B₀ u j)
  rw [hpos, hneg, mul_zero, zero_mul, add_zero, sub_zero]
  exact isGreenDirection_principalExtendedMatrix B₀ v j

/-- For distinct indices `u ≠ v`, the two-letter word `[u, v]` is a sign-coherent step sequence
from `nonSkewSymmetrizablePairMatrix u v`. -/
theorem isSignCoherentStepSeq_nonSkewSymmetrizablePairMatrix {I : Type*} [DecidableEq I]
    {u v : I} (huv : u ≠ v) :
    IsSignCoherentStepSeq (nonSkewSymmetrizablePairMatrix u v) [u, v] :=
  (isGreenStepSeq_nonSkewSymmetrizablePairMatrix huv).isSignCoherentStepSeq

/-- Mutating `principalExtendedMatrix (nonSkewSymmetrizablePairMatrix u v)` along `[u, v]` for
`u ≠ v` yields `-Pi.single u 1 + Pi.single v 1` as the `u`-th row of `framedCMatrix`. -/
theorem framedCMatrix_principalExtendedAtWord_nonSkewSymmetrizablePairMatrix {I : Type*}
    [Finite I] [DecidableEq I] {u v : I} (huv : u ≠ v) :
    framedCMatrix (principalExtendedAtWord (nonSkewSymmetrizablePairMatrix u v) [u, v]) u =
      -Pi.single u 1 + Pi.single v 1 := by
  let _ : Fintype I := Fintype.ofFinite I
  rw [framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_isSignCoherentStepSeq
    (isSignCoherentStepSeq_nonSkewSymmetrizablePairMatrix huv),
    cMatrix_ySeedAtWord_nonSkewSymmetrizablePairMatrix huv]

/-- For distinct indices `u ≠ v`, `principalExtendedAtWord (nonSkewSymmetrizablePairMatrix u v)
[u, v]` is not sign-coherent. -/
theorem not_isSignCoherentExtended_nonSkewSymmetrizablePairMatrix {I : Type*} [Finite I]
    [DecidableEq I] {u v : I} (huv : u ≠ v) :
    ¬ IsSignCoherentExtended
      (principalExtendedAtWord (nonSkewSymmetrizablePairMatrix u v) [u, v]) := by
  let _ : Fintype I := Fintype.ofFinite I
  intro hcoh
  have hu := hcoh u
  rw [framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_isSignCoherentStepSeq
    (isSignCoherentStepSeq_nonSkewSymmetrizablePairMatrix huv)] at hu
  exact not_isSignCoherentVec_cMatrix_nonSkewSymmetrizablePairMatrix huv hu

/-- On every nontrivial finite index type `I`, there exists a zero-diagonal non-skew-symmetrizable
square integer matrix `B₀` and a mutation word `w` such that `principalExtendedAtWord B₀ w` is not
sign-coherent. -/
theorem exists_not_isSignCoherentExtended_principalExtendedAtWord {I : Type*} [Finite I]
    [DecidableEq I] [Nontrivial I] :
    ∃ (B₀ : Matrix I I ℤ) (w : List I),
      (∀ i : I, B₀ i i = 0) ∧
      (∀ d : I → ℤ, ¬ B₀.IsSkewSymmetrizer d) ∧
      ¬ IsSignCoherentExtended (principalExtendedAtWord B₀ w) := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne I
  exact ⟨nonSkewSymmetrizablePairMatrix u v, [u, v],
    nonSkewSymmetrizablePairMatrix_apply_self huv,
    not_isSkewSymmetrizer_nonSkewSymmetrizablePairMatrix huv,
    not_isSignCoherentExtended_nonSkewSymmetrizablePairMatrix huv⟩

end TauCeti
