module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Weighted Projective Threefolds and Canonical Volume Bounds

Scheme-theoretic weighted projective spaces $\mathbb{P}_K(w)$, weighted monomial combinatorics with
dynamic-programming enumeration, weighted hypersurface threefolds
$X_d \subset \mathbb{P}_K(w_0, \dots, w_4)$, and codimension-$2$ weighted complete intersection
threefolds $X_{d_1, d_2} \subset \mathbb{P}_K(w_0, \dots, w_5)$, with closed subscheme immersions,
the Chen--Iano-Fletcher canonical volume bound, and extremal general-type and Fano models.

## Main declarations

- `AlgebraicGeometry.weightedProjScheme`, `AlgebraicGeometry.weightedProjQuotientι`,
  `AlgebraicGeometry.weightedDegree`, `AlgebraicGeometry.weightedMonomialFinsetOfWeights`,
  `AlgebraicGeometry.weightedMonomialCount`,
  `AlgebraicGeometry.card_weightedMonomialFinsetOfWeights_eq_weightedMonomialCount`
- `AlgebraicGeometry.WeightedHypersurfaceThreefold`,
  `AlgebraicGeometry.WeightedHypersurfaceThreefold.IsWellFormed`,
  `AlgebraicGeometry.WeightedHypersurfaceThreefold.IsQuasiSmoothAtVertices`,
  `AlgebraicGeometry.WeightedHypersurfaceThreefold.two_mul_pg_sub_three_le_canonicalVolume`,
  `AlgebraicGeometry.WeightedHypersurfaceThreefold.two_le_canonicalVolume`,
  `AlgebraicGeometry.WeightedHypersurfaceThreefold.canonicalVolume_eq_two_iff`
- `AlgebraicGeometry.weightedHypersurfaceX10`, `AlgebraicGeometry.weightedHypersurfaceX6`,
  `AlgebraicGeometry.weightedHypersurfaceX12`, `AlgebraicGeometry.weightedFanoHypersurfaceX6`,
  `AlgebraicGeometry.weightedFanoHypersurfaceX10`, `AlgebraicGeometry.weightedFanoHypersurfaceX14`
- `AlgebraicGeometry.WeightedCompleteIntersectionThreefold`,
  `AlgebraicGeometry.weightedCompleteIntersectionX68`,
  `AlgebraicGeometry.weightedCompleteIntersectionX46`
-/

@[expose] public section

namespace AlgebraicGeometry

section WeightedProjectiveSpaceSchemes
open CategoryTheory MvPolynomial
universe u
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Weighted homogeneous submodule grading on $K[X_0, \dots, X_{n-1}]$ with weights $w$. -/
noncomputable abbrev weightedGradingSubmodule (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ) :
    ℕ → Submodule K (MvPolynomial (ULift.{u} (Fin n)) K) :=
  weightedHomogeneousSubmodule K (fun i : ULift.{u} (Fin n) ↦ w i.down)

/-- Scheme-theoretic weighted projective space $\mathbb{P}_K(w)$ over a field $K$. -/
noncomputable def weightedProjScheme (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ) : Scheme.{u} :=
  Proj (⊥ : HomogeneousIdeal (weightedGradingSubmodule K w)).quotientGrading

/-- Definitional unfolding of `weightedProjScheme K w`. -/
lemma weightedProjScheme_def (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ) :
    weightedProjScheme K w =
      Proj (⊥ : HomogeneousIdeal (weightedGradingSubmodule K w)).quotientGrading := rfl

/-- `Scheme.Over` structure on `weightedProjScheme K w` over `Spec K` via `Proj.toSpecCoeff`. -/
noncomputable instance instOverWeightedProjScheme (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ) :
    Scheme.Over (weightedProjScheme K w) (Spec (.of K)) where hom := Proj.toSpecCoeff _

/-- Canonical structure morphism $\mathbb{P}_K(w) \to \mathrm{Spec}(K)$. -/
noncomputable def weightedProjSchemeHom (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ) :
    weightedProjScheme K w ⟶ Spec (.of K) := weightedProjScheme K w ↘ Spec (.of K)

/-- Definitional unfolding of `weightedProjSchemeHom K w`. -/
lemma weightedProjSchemeHom_def (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ) :
    weightedProjSchemeHom K w = (weightedProjScheme K w ↘ Spec (.of K)) := rfl

/-- Canonical closed immersion $\mathrm{Proj}(K[X_0, \dots, X_{n-1}] / I) \to \mathbb{P}_K(w)$. -/
@[no_expose]
noncomputable def weightedProjQuotientι (K : Type u) [Field K] {n : ℕ} {w : Fin n → ℕ}
    (I : HomogeneousIdeal (weightedGradingSubmodule K w)) :
    Proj I.quotientGrading ⟶ weightedProjScheme K w :=
  Proj.map
    ({ toRingHom := Ideal.quotientMap I.toIdeal (RingHom.id _) bot_le
       map_mem := fun hx ↦ by
         obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
         simpa only [Ideal.quotientMap_mk, RingHom.id_apply] using
           TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I.toIdeal hp } :
      (⊥ : HomogeneousIdeal (weightedGradingSubmodule K w)).quotientGrading →+*ᵍ I.quotientGrading)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (Ideal.quotientMap_surjective (H := bot_le) Function.surjective_id))

/-- For every weighted homogeneous ideal $I$, `weightedProjQuotientι K I` is a closed immersion. -/
instance instIsClosedImmersionWeightedProjQuotientι (K : Type u) [Field K] {n : ℕ} {w : Fin n → ℕ}
    (I : HomogeneousIdeal (weightedGradingSubmodule K w)) :
    IsClosedImmersion (weightedProjQuotientι K I) :=
  Proj.isClosedImmersion_map
    ({ toRingHom := Ideal.quotientMap I.toIdeal (RingHom.id _) bot_le
       map_mem := fun hx ↦ by
         obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
         simpa only [Ideal.quotientMap_mk, RingHom.id_apply] using
           TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I.toIdeal hp } :
      (⊥ : HomogeneousIdeal (weightedGradingSubmodule K w)).quotientGrading →+*ᵍ I.quotientGrading)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (Ideal.quotientMap_surjective (H := bot_le) Function.surjective_id))
    (Ideal.quotientMap_surjective (H := bot_le) Function.surjective_id)
end WeightedProjectiveSpaceSchemes

section WeightedMonomials
/-- Weighted degree $\sum_{i=0}^{n-1} a_i w_i$ of an exponent tuple $a$ for weights $w$. -/
def weightedDegree {n : ℕ} (w a : Fin n → ℕ) : ℕ := ∑ i : Fin n, a i * w i

/-- Evaluation formula for `weightedDegree`. -/
@[simp, grind =] lemma weightedDegree_apply {n : ℕ} (w a : Fin n → ℕ) :
    weightedDegree w a = ∑ i : Fin n, a i * w i := rfl

/-- Finite set $\mathcal{M}(w, D)$ of exponent tuples $a$ bounded by $a_i \le D / w_i$ of weighted
degree $D$. -/
def weightedMonomialFinsetOfWeights {n : ℕ} (w : Fin n → ℕ) (D : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n ↦ Finset.Iic (D / w i)).filter fun a ↦ weightedDegree w a = D

/-- Definitional unfolding of `weightedMonomialFinsetOfWeights`. -/
lemma weightedMonomialFinsetOfWeights_def {n : ℕ} (w : Fin n → ℕ) (D : ℕ) :
    weightedMonomialFinsetOfWeights w D =
      (Fintype.piFinset fun i : Fin n ↦ Finset.Iic (D / w i)).filter fun a ↦
        weightedDegree w a = D := rfl

/-- For positive weights $w_i \ge 1$, $a \in \mathcal{M}(w, D)$ iff $\deg_w(a) = D$. -/
@[simp, grind =] lemma mem_weightedMonomialFinsetOfWeights_iff {n : ℕ} {w : Fin n → ℕ}
    (hw : ∀ i : Fin n, 1 ≤ w i) {D : ℕ} {a : Fin n → ℕ} :
    a ∈ weightedMonomialFinsetOfWeights w D ↔ weightedDegree w a = D := by
  simp only [weightedMonomialFinsetOfWeights, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_Iic, and_iff_right_iff_imp]
  intro hD i; rw [Nat.le_div_iff_mul_le (hw i), ← hD, weightedDegree_apply]
  exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j * w j)) (Finset.mem_univ i)

/-- For positive weights $w_i \ge 1$, the degree-$0$ weighted monomial finset is $\{0\}$. -/
lemma weightedMonomialFinsetOfWeights_zero {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i : Fin n, 1 ≤ w i) :
    weightedMonomialFinsetOfWeights w 0 = {0} := by
  ext a; rw [mem_weightedMonomialFinsetOfWeights_iff hw, Finset.mem_singleton, weightedDegree_apply,
    Finset.sum_eq_zero_iff]
  exact ⟨fun h ↦ funext fun i ↦ (Nat.mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_right
    (Nat.pos_iff_ne_zero.mp (hw i)), by rintro rfl i _; simp⟩

/-- For positive weights $w_i \ge 1$, there is $1$ weighted monomial of degree $0$. -/
lemma card_weightedMonomialFinsetOfWeights_zero {n : ℕ} {w : Fin n → ℕ}
    (hw : ∀ i : Fin n, 1 ≤ w i) : (weightedMonomialFinsetOfWeights w 0).card = 1 := by
  rw [weightedMonomialFinsetOfWeights_zero hw, Finset.card_singleton]

private lemma weightedDegree_eq_one_iff {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i : Fin n, 1 ≤ w i)
    {a : Fin n → ℕ} :
    weightedDegree w a = 1 ↔ ∃ j : Fin n, w j = 1 ∧ a = Function.update (0 : Fin n → ℕ) j 1 := by
  refine ⟨fun hsum ↦ ?_, ?_⟩
  · have hex : ∃ j : Fin n, a j * w j ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : weightedDegree w a = 0 := by
        rw [weightedDegree_apply]; exact Finset.sum_eq_zero fun i _ ↦ hall i
      omega
    obtain ⟨j, hj⟩ := hex
    have hle : a j * w j ≤ 1 := by
      rw [← hsum, weightedDegree_apply]
      exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le (a i * w i)) (Finset.mem_univ j)
    have hajw : a j * w j = 1 := by omega
    refine ⟨j, (mul_eq_one.mp hajw).2, funext fun i ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; simp [(mul_eq_one.mp hajw).1]
    · simp only [Function.update_of_ne hij]
      have hsub := Finset.add_sum_erase Finset.univ (fun k ↦ a k * w k) (Finset.mem_univ j)
      have her0 : ∑ k ∈ Finset.univ.erase j, a k * w k = 0 := by
        rw [weightedDegree_apply] at hsum; omega
      have hik := Finset.sum_eq_zero_iff.mp her0 i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      exact (Nat.mul_eq_zero.mp hik).resolve_right (Nat.pos_iff_ne_zero.mp (hw i))
  · rintro ⟨j, hwj, rfl⟩; rw [weightedDegree_apply]
    have hsub := Finset.add_sum_erase Finset.univ
      (fun k ↦ Function.update (0 : Fin n → ℕ) j 1 k * w k) (Finset.mem_univ j)
    have her0 := Finset.sum_eq_zero (s := Finset.univ.erase j)
      (f := fun k ↦ Function.update (0 : Fin n → ℕ) j 1 k * w k) fun k hk ↦ by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [← hsub, her0, Function.update_self, one_mul, hwj, add_zero]

/-- For positive weights $w_i \ge 1$, $|\mathcal{M}(w, 1)| = |\{i \in \mathrm{Fin}\,n \mid w_i =
1\}|$. -/
lemma card_weightedMonomialFinsetOfWeights_one {n : ℕ} {w : Fin n → ℕ}
    (hw : ∀ i : Fin n, 1 ≤ w i) : (weightedMonomialFinsetOfWeights w 1).card =
      (Finset.univ.filter fun i : Fin n ↦ w i = 1).card := by
  symm; refine Finset.card_bij (fun i _ ↦ Function.update (0 : Fin n → ℕ) i 1) ?_ ?_ ?_
  · intro i hi; rw [mem_weightedMonomialFinsetOfWeights_iff hw, weightedDegree_eq_one_iff hw]
    exact ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
  · intro i₁ _ i₂ _ heq; by_contra hne
    have h1 : (1 : ℕ) = 0 := by simpa [Function.update_of_ne hne] using congr_fun heq i₁
    omega
  · intro a ha; rw [mem_weightedMonomialFinsetOfWeights_iff hw, weightedDegree_eq_one_iff hw] at ha
    obtain ⟨j, hwj, rfl⟩ := ha; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hwj⟩, rfl⟩

/-- Dynamic-programming counter for weighted homogeneous monomials of target degree $D$. -/
def weightedMonomialCount : List ℕ → ℕ → ℕ
  | [], 0 => 1
  | [], _ + 1 => 0
  | w :: ws, D => ((List.range (D / w + 1)).map fun k ↦ weightedMonomialCount ws (D - k * w)).sum

/-- Base case: the empty weight list has `1` monomial of degree `0`. -/
@[simp, grind =] lemma weightedMonomialCount_nil_zero : weightedMonomialCount [] 0 = 1 := rfl

/-- Base case: the empty weight list has `0` monomials of any positive degree. -/
@[simp, grind =] lemma weightedMonomialCount_nil_succ (D : ℕ) :
    weightedMonomialCount [] (D + 1) = 0 := rfl

/-- Dynamic-programming recurrence for `weightedMonomialCount` on a cons weight list. -/
@[simp, grind =] lemma weightedMonomialCount_cons (w : ℕ) (ws : List ℕ) (D : ℕ) :
    weightedMonomialCount (w :: ws) D =
      ((List.range (D / w + 1)).map fun k ↦ weightedMonomialCount ws (D - k * w)).sum := rfl

/-- Whenever every coordinate weight satisfies $w_i \ge 1$, the cardinality of
`weightedMonomialFinsetOfWeights w D` agrees with `weightedMonomialCount (List.ofFn w) D`. -/
theorem card_weightedMonomialFinsetOfWeights_eq_weightedMonomialCount :
    ∀ {n : ℕ} (w : Fin n → ℕ), (∀ i, 1 ≤ w i) → ∀ D : ℕ,
      (weightedMonomialFinsetOfWeights w D).card = weightedMonomialCount (List.ofFn w) D
  | 0, _, hw, 0 => by rw [card_weightedMonomialFinsetOfWeights_zero hw]; rfl
  | 0, _, hw, _ + 1 => Finset.card_eq_zero.mpr (by
      ext a; simp [mem_weightedMonomialFinsetOfWeights_iff hw, weightedDegree_apply])
  | m + 1, w, hw, D => by
      rw [List.ofFn_succ, weightedMonomialCount_cons]; have hw0 : 1 ≤ w 0 := hw 0
      have hbij : (weightedMonomialFinsetOfWeights w D).card =
          ((Finset.range (D / w 0 + 1)).sigma fun k ↦
            weightedMonomialFinsetOfWeights (fun i : Fin m ↦ w i.succ) (D - k * w 0)).card := by
        refine Finset.card_bij (fun a _ ↦ ⟨a 0, fun i ↦ a i.succ⟩) (fun a ha ↦ ?_)
          (fun a₁ _ a₂ _ heq ↦ ?_) (fun ⟨k, b⟩ hkb ↦ ?_)
        · rw [mem_weightedMonomialFinsetOfWeights_iff hw, weightedDegree_apply,
            Fin.sum_univ_succ] at ha
          rw [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hw0,
            mem_weightedMonomialFinsetOfWeights_iff (fun i ↦ hw i.succ), weightedDegree_apply]
          dsimp only; omega
        · simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq; ext i
          cases i using Fin.cases with
          | zero => exact heq.1
          | succ j => exact congr_fun heq.2 j
        · rw [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hw0,
            mem_weightedMonomialFinsetOfWeights_iff (fun i ↦ hw i.succ),
            weightedDegree_apply] at hkb
          dsimp only at hkb; refine ⟨Fin.cons k b, ?_, by simp⟩
          rw [mem_weightedMonomialFinsetOfWeights_iff hw, weightedDegree_apply, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]; omega
      have hsum_rng : ∀ (M : ℕ) (f : ℕ → ℕ),
          ∑ k ∈ Finset.range M, f k = ((List.range M).map f).sum := fun M f ↦ by
        induction M <;> simp [Finset.sum_range_succ, List.range_succ, *]
      rw [hbij, Finset.card_sigma, hsum_rng]; congr 1; refine List.map_congr_left fun k _ ↦ ?_
      exact card_weightedMonomialFinsetOfWeights_eq_weightedMonomialCount
        (fun i ↦ w i.succ) (fun i ↦ hw i.succ) _
end WeightedMonomials

section WeightedHypersurfaceThreefolds
open CategoryTheory MvPolynomial
universe u
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- A weighted projective hypersurface threefold $X_d \subset \mathbb{P}(w_0, \dots, w_4)$. -/
@[ext] structure WeightedHypersurfaceThreefold where
  /-- Ambient coordinate weights $w = (w_0, w_1, w_2, w_3, w_4)$. -/
  w : Fin 5 → ℕ
  /-- Defining weighted degree $d$ of the hypersurface $X_d$. -/
  d : ℕ
  deriving DecidableEq, Repr

/-- `WeightedHypersurfaceThreefold` is nontrivial. -/
instance instNontrivialWeightedHypersurfaceThreefold : Nontrivial WeightedHypersurfaceThreefold :=
  ⟨⟨![1, 1, 1, 1, 1], 5⟩, ⟨![1, 1, 1, 1, 1], 6⟩, by decide⟩

namespace WeightedHypersurfaceThreefold
/-- Iano-Fletcher well-formedness on $X_d \subset \mathbb{P}(w_0, \dots, w_4)$. -/
def IsWellFormed (X : WeightedHypersurfaceThreefold) : Prop :=
  (∀ i : Fin 5, 1 ≤ X.w i) ∧ 1 ≤ X.d ∧ (∀ S : Finset (Fin 5), S.card = 4 → S.gcd X.w = 1) ∧
    ∀ S : Finset (Fin 5), S.card = 3 → S.gcd X.w ∣ X.d

/-- Characterization of `WeightedHypersurfaceThreefold.IsWellFormed`. -/
@[grind =] lemma isWellFormed_iff (X : WeightedHypersurfaceThreefold) :
    X.IsWellFormed ↔ (∀ i : Fin 5, 1 ≤ X.w i) ∧ 1 ≤ X.d ∧
      (∀ S : Finset (Fin 5), S.card = 4 → S.gcd X.w = 1) ∧
      ∀ S : Finset (Fin 5), S.card = 3 → S.gcd X.w ∣ X.d := Iff.rfl

/-- Every coordinate weight of a well-formed hypersurface threefold is at least `1`. -/
lemma IsWellFormed.w_pos {X : WeightedHypersurfaceThreefold} (hX : X.IsWellFormed) (i : Fin 5) :
    1 ≤ X.w i := hX.1 i

/-- The defining degree of a well-formed hypersurface threefold is at least `1`. -/
lemma IsWellFormed.d_pos {X : WeightedHypersurfaceThreefold} (hX : X.IsWellFormed) : 1 ≤ X.d :=
  hX.2.1

/-- Any four ambient weights of a well-formed hypersurface threefold have gcd `1`. -/
lemma IsWellFormed.gcd_card_four {X : WeightedHypersurfaceThreefold} (hX : X.IsWellFormed)
    {S : Finset (Fin 5)} (hS : S.card = 4) : S.gcd X.w = 1 := hX.2.2.1 S hS

/-- The gcd of any three ambient weights of a well-formed hypersurface divides its degree $d$. -/
lemma IsWellFormed.gcd_dvd_d {X : WeightedHypersurfaceThreefold} (hX : X.IsWellFormed)
    {S : Finset (Fin 5)} (hS : S.card = 3) : S.gcd X.w ∣ X.d := hX.2.2.2 S hS

/-- Delsarte--Iano-Fletcher vertex quasi-smoothness at every coordinate vertex $P_i$. -/
def IsQuasiSmoothAtVertices (X : WeightedHypersurfaceThreefold) : Prop :=
  ∀ i : Fin 5, X.w i ∣ X.d ∨ ∃ j : Fin 5, j ≠ i ∧ X.w j ≤ X.d ∧ X.w i ∣ (X.d - X.w j)

/-- Characterization of `WeightedHypersurfaceThreefold.IsQuasiSmoothAtVertices`. -/
@[grind =] lemma isQuasiSmoothAtVertices_iff (X : WeightedHypersurfaceThreefold) :
    X.IsQuasiSmoothAtVertices ↔
      ∀ i : Fin 5, X.w i ∣ X.d ∨ ∃ j : Fin 5, j ≠ i ∧ X.w j ≤ X.d ∧ X.w i ∣ (X.d - X.w j) :=
  Iff.rfl

/-- Sum of the five ambient weights $\Sigma(w) = \sum_{i=0}^4 w_i$. -/
def weightSum (X : WeightedHypersurfaceThreefold) : ℕ := ∑ i : Fin 5, X.w i

/-- Product of the five ambient weights $\Pi(w) = \prod_{i=0}^4 w_i$. -/
def weightProd (X : WeightedHypersurfaceThreefold) : ℕ := ∏ i : Fin 5, X.w i

/-- Canonical amplitude $k_X = d - \sum_{i=0}^4 w_i \in \mathbb{Z}$. -/
def canonicalAmplitude (X : WeightedHypersurfaceThreefold) : ℤ :=
  (X.d : ℤ) - ∑ i : Fin 5, (X.w i : ℤ)

/-- Expression for `canonicalAmplitude` in terms of `weightSum`. -/
lemma canonicalAmplitude_eq (X : WeightedHypersurfaceThreefold) :
    X.canonicalAmplitude = (X.d : ℤ) - (X.weightSum : ℤ) := by simp [canonicalAmplitude, weightSum]

/-- Orbifold canonical volume $K_{X_d}^3 = \frac{k_X^3 d}{\prod_{i=0}^4 w_i} \in \mathbb{Q}$. -/
def canonicalVolume (X : WeightedHypersurfaceThreefold) : ℚ :=
  (X.canonicalAmplitude : ℚ) ^ 3 * (X.d : ℚ) / (X.weightProd : ℚ)

/-- Definitional unfolding of `WeightedHypersurfaceThreefold.canonicalVolume`. -/
lemma canonicalVolume_def (X : WeightedHypersurfaceThreefold) :
    X.canonicalVolume = (X.canonicalAmplitude : ℚ) ^ 3 * (X.d : ℚ) / (X.weightProd : ℚ) := rfl

/-- Orbifold anticanonical volume $(-K_{X_d})^3 = \frac{(-k_X)^3 d}{\prod_{i=0}^4 w_i}$. -/
def anticanonicalVolume (X : WeightedHypersurfaceThreefold) : ℚ :=
  (-X.canonicalAmplitude : ℚ) ^ 3 * (X.d : ℚ) / (X.weightProd : ℚ)

/-- Definitional unfolding of `WeightedHypersurfaceThreefold.anticanonicalVolume`. -/
lemma anticanonicalVolume_def (X : WeightedHypersurfaceThreefold) :
    X.anticanonicalVolume = (-X.canonicalAmplitude : ℚ) ^ 3 * (X.d : ℚ) / (X.weightProd : ℚ) := rfl

/-- The anticanonical volume $(-K_X)^3$ is the negation of the canonical volume $K_X^3$. -/
@[simp, grind =]
lemma anticanonicalVolume_eq_neg_canonicalVolume (X : WeightedHypersurfaceThreefold) :
    X.anticanonicalVolume = -X.canonicalVolume := by
  rw [anticanonicalVolume_def, canonicalVolume_def]; ring

/-- Finite set $\mathcal{M}_X(D)$ of weighted degree-$D$ exponent $5$-tuples. -/
def weightedMonomialFinset (X : WeightedHypersurfaceThreefold) (D : ℕ) : Finset (Fin 5 → ℕ) :=
  weightedMonomialFinsetOfWeights X.w D

/-- Hilbert twist section count $h^0(X_d, \mathcal{O}_{X_d}(D)) \in \mathbb{Z}$. -/
def h0Twist (X : WeightedHypersurfaceThreefold) (D : ℕ) : ℤ :=
  ((X.weightedMonomialFinset D).card : ℤ) -
    if X.d ≤ D then ((X.weightedMonomialFinset (D - X.d)).card : ℤ) else 0

/-- Definitional unfolding of `WeightedHypersurfaceThreefold.h0Twist`. -/
lemma h0Twist_def (X : WeightedHypersurfaceThreefold) (D : ℕ) :
    X.h0Twist D = ((X.weightedMonomialFinset D).card : ℤ) -
      if X.d ≤ D then ((X.weightedMonomialFinset (D - X.d)).card : ℤ) else 0 := rfl

/-- Pluricanonical section count $h^0(X_d, m K_{X_d}) \in \mathbb{N}$ (and $0$ for $k_X < 0$). -/
def h0Pluricanonical (X : WeightedHypersurfaceThreefold) (m : ℕ) : ℕ :=
  if X.canonicalAmplitude < 0 then 0 else (X.h0Twist (m * X.canonicalAmplitude.toNat)).toNat

/-- Definitional unfolding of `WeightedHypersurfaceThreefold.h0Pluricanonical`. -/
lemma h0Pluricanonical_def (X : WeightedHypersurfaceThreefold) (m : ℕ) :
    X.h0Pluricanonical m =
      if X.canonicalAmplitude < 0 then 0 else (X.h0Twist (m * X.canonicalAmplitude.toNat)).toNat :=
  rfl

/-- Geometric genus $p_g(X_d) = h^0(X_d, K_{X_d})$. -/
def pg (X : WeightedHypersurfaceThreefold) : ℕ := X.h0Pluricanonical 1

/-- Definitional unfolding of `WeightedHypersurfaceThreefold.pg`. -/
lemma pg_def (X : WeightedHypersurfaceThreefold) : X.pg = X.h0Pluricanonical 1 := rfl

/-- A weighted hypersurface threefold $X_d$ is of *general type* if $\sum_{i=0}^4 w_i < d$. -/
def IsGeneralType (X : WeightedHypersurfaceThreefold) : Prop := X.weightSum < X.d

/-- Characterization of `WeightedHypersurfaceThreefold.IsGeneralType` as `X.weightSum < X.d`. -/
@[simp, grind =] lemma isGeneralType_iff (X : WeightedHypersurfaceThreefold) :
    X.IsGeneralType ↔ X.weightSum < X.d := Iff.rfl

/-- A weighted hypersurface threefold $X_d$ is *Fano* if $d < \sum_{i=0}^4 w_i$. -/
def IsFano (X : WeightedHypersurfaceThreefold) : Prop := X.d < X.weightSum

/-- Characterization of `WeightedHypersurfaceThreefold.IsFano` as `X.d < X.weightSum`. -/
@[simp, grind =] lemma isFano_iff (X : WeightedHypersurfaceThreefold) :
    X.IsFano ↔ X.d < X.weightSum := Iff.rfl

/-- On any well-formed weighted hypersurface threefold, the sum of the weights is positive. -/
lemma IsWellFormed.weightSum_pos {X : WeightedHypersurfaceThreefold} (hX : X.IsWellFormed) :
    0 < X.weightSum :=
  Nat.lt_of_lt_of_le (by decide : 0 < ∑ _i : Fin 5, 1) (Finset.sum_le_sum fun i _ ↦ hX.w_pos i)

/-- On any well-formed weighted hypersurface threefold, the product of the weights is positive. -/
lemma IsWellFormed.weightProd_pos {X : WeightedHypersurfaceThreefold} (hX : X.IsWellFormed) :
    0 < X.weightProd :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.one_le_prod fun i _ ↦ hX.w_pos i)

/-- A weighted hypersurface threefold $X_d$ is of general type iff $k_X > 0$. -/
lemma canonicalAmplitude_pos_iff (X : WeightedHypersurfaceThreefold) :
    0 < X.canonicalAmplitude ↔ X.IsGeneralType := by
  rw [isGeneralType_iff, canonicalAmplitude_eq, sub_pos, Nat.cast_lt]

/-- A weighted hypersurface threefold $X_d$ is Fano iff $k_X < 0$. -/
lemma canonicalAmplitude_neg_iff (X : WeightedHypersurfaceThreefold) :
    X.canonicalAmplitude < 0 ↔ X.IsFano := by
  rw [isFano_iff, canonicalAmplitude_eq, sub_neg, Nat.cast_lt]

/-- If a well-formed weighted hypersurface threefold $X_d$ is of general type, $K_{X_d}^3 > 0$. -/
lemma IsWellFormed.canonicalVolume_pos {X : WeightedHypersurfaceThreefold}
    (hX : X.IsWellFormed) (hgen : X.IsGeneralType) : 0 < X.canonicalVolume := by
  rw [canonicalVolume_def]
  have hk : 0 < (X.canonicalAmplitude : ℚ) := by
    exact_mod_cast X.canonicalAmplitude_pos_iff.mpr hgen
  exact div_pos (mul_pos (pow_pos hk 3) (by exact_mod_cast hX.d_pos))
    (by exact_mod_cast hX.weightProd_pos)

/-- If $\sum_{i=0}^4 w_i \le d$ on a well-formed weighted hypersurface, $K_{X_d}^3 \ge 0$. -/
lemma canonicalVolume_nonneg {X : WeightedHypersurfaceThreefold} (hX : X.IsWellFormed)
    (hle : X.weightSum ≤ X.d) : 0 ≤ X.canonicalVolume := by
  rw [canonicalVolume_def, le_div_iff₀ (Nat.cast_pos.mpr hX.weightProd_pos), zero_mul]
  have hk : 0 ≤ (X.canonicalAmplitude : ℚ) := by
    rw [canonicalAmplitude_eq]
    exact_mod_cast sub_nonneg.mpr (Nat.cast_le.mpr hle : (X.weightSum : ℤ) ≤ (X.d : ℤ))
  exact mul_nonneg (pow_nonneg hk 3) (Nat.cast_nonneg _)

/-- Membership in `X.weightedMonomialFinset D` for a well-formed hypersurface $X$. -/
lemma mem_weightedMonomialFinset_iff {X : WeightedHypersurfaceThreefold}
    (hX : X.IsWellFormed) {D : ℕ} {a : Fin 5 → ℕ} :
    a ∈ X.weightedMonomialFinset D ↔ weightedDegree X.w a = D :=
  mem_weightedMonomialFinsetOfWeights_iff hX.w_pos

/-- Cardinality of `X.weightedMonomialFinset D` via dynamic programming on `List.ofFn X.w`. -/
lemma card_weightedMonomialFinset_eq_weightedMonomialCount {X : WeightedHypersurfaceThreefold}
    (hX : X.IsWellFormed) (D : ℕ) :
    (X.weightedMonomialFinset D).card = weightedMonomialCount (List.ofFn X.w) D :=
  card_weightedMonomialFinsetOfWeights_eq_weightedMonomialCount X.w hX.w_pos D

/-- Computation of `X.h0Twist D` via `weightedMonomialCount`. -/
lemma h0Twist_eq_weightedMonomialCount {X : WeightedHypersurfaceThreefold}
    (hX : X.IsWellFormed) (D : ℕ) :
    X.h0Twist D = (weightedMonomialCount (List.ofFn X.w) D : ℤ) -
      if X.d ≤ D then (weightedMonomialCount (List.ofFn X.w) (D - X.d) : ℤ) else 0 := by
  rw [h0Twist_def, card_weightedMonomialFinset_eq_weightedMonomialCount hX D]
  split_ifs with hle <;> simp only [card_weightedMonomialFinset_eq_weightedMonomialCount hX]

/-- Computation of `X.h0Pluricanonical m` via `weightedMonomialCount`. -/
lemma h0Pluricanonical_eq_weightedMonomialCount {X : WeightedHypersurfaceThreefold}
    (hX : X.IsWellFormed) (m : ℕ) :
    X.h0Pluricanonical m = if X.canonicalAmplitude < 0 then 0
      else ((weightedMonomialCount (List.ofFn X.w) (m * X.canonicalAmplitude.toNat) : ℤ) -
        if X.d ≤ m * X.canonicalAmplitude.toNat then
          (weightedMonomialCount (List.ofFn X.w) (m * X.canonicalAmplitude.toNat - X.d) : ℤ)
        else 0).toNat := by rw [h0Pluricanonical_def, h0Twist_eq_weightedMonomialCount hX]

/-- For $D < d$, $h^0(X_d, \mathcal{O}_{X_d}(D))$ equals $|\mathcal{M}_X(D)|$. -/
lemma h0Twist_eq_card_of_lt (X : WeightedHypersurfaceThreefold) {D : ℕ} (hD : D < X.d) :
    X.h0Twist D = ((X.weightedMonomialFinset D).card : ℤ) := by
  rw [h0Twist, ite_eq_right_iff.mpr fun hle ↦ absurd hD (not_lt_of_ge hle), sub_zero]

/-- For $D \ge d$, $h^0(X_d, \mathcal{O}(D)) = |\mathcal{M}_X(D)| - |\mathcal{M}_X(D - d)|$. -/
lemma h0Twist_eq_sub_of_le (X : WeightedHypersurfaceThreefold) {D : ℕ} (hD : X.d ≤ D) :
    X.h0Twist D = ((X.weightedMonomialFinset D).card : ℤ) -
      ((X.weightedMonomialFinset (D - X.d)).card : ℤ) := by
  rw [h0Twist, ite_eq_left_iff.mpr fun hnot ↦ absurd hD hnot]

/-- When a weighted degree-$d$ monomial exists, $|\mathcal{M}_X(D - d)| \le |\mathcal{M}_X(D)|$
for every $D \ge d$. -/
lemma card_weightedMonomialFinset_sub_le {X : WeightedHypersurfaceThreefold}
    (hX : X.IsWellFormed) (hd : (X.weightedMonomialFinset X.d).Nonempty) {D : ℕ} (hD : X.d ≤ D) :
    (X.weightedMonomialFinset (D - X.d)).card ≤ (X.weightedMonomialFinset D).card := by
  obtain ⟨b, hb⟩ := hd; have hb_deg := (mem_weightedMonomialFinset_iff hX).mp hb
  refine Finset.card_le_card_of_injOn (fun a ↦ a + b) (fun a ha ↦ ?_)
    (fun _ _ _ _ h ↦ add_right_cancel h)
  rw [Finset.mem_coe, mem_weightedMonomialFinset_iff hX] at ha ⊢
  have hadd : weightedDegree X.w (a + b) = weightedDegree X.w a + weightedDegree X.w b := by
    simp only [weightedDegree_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hadd, ha, hb_deg, Nat.sub_add_cancel hD]

/-- When $\mathcal{M}_X(d) \neq \emptyset$ on a well-formed hypersurface, $h^0(X_d, \mathcal{O}(D))$
is non-negative in every degree $D \in \mathbb{N}$. -/
lemma h0Twist_nonneg_of_nonempty {X : WeightedHypersurfaceThreefold} (hX : X.IsWellFormed)
    (hd : (X.weightedMonomialFinset X.d).Nonempty) (D : ℕ) : 0 ≤ X.h0Twist D := by
  by_cases hlt : D < X.d
  · rw [X.h0Twist_eq_card_of_lt hlt]; exact Nat.cast_nonneg _
  · rw [X.h0Twist_eq_sub_of_le (le_of_not_gt hlt), sub_nonneg]
    exact Nat.cast_le.mpr (card_weightedMonomialFinset_sub_le hX hd (le_of_not_gt hlt))

/-- When $k_X \ge 0$ on a well-formed weighted hypersurface, $p_g(X_d) = |\mathcal{M}_X(k_X)|$. -/
lemma pg_eq_card_weightedMonomialFinset {X : WeightedHypersurfaceThreefold}
    (hX : X.IsWellFormed) (hk : 0 ≤ X.canonicalAmplitude) :
    X.pg = (X.weightedMonomialFinset X.canonicalAmplitude.toNat).card := by
  have hlt_d : X.canonicalAmplitude.toNat < X.d := by
    have hsum : 0 < (X.weightSum : ℤ) := by exact_mod_cast hX.weightSum_pos
    have hd : 0 < X.d := hX.d_pos; have hamp := X.canonicalAmplitude_eq; omega
  rw [pg, h0Pluricanonical, ite_eq_right_iff.mpr fun hlt ↦ absurd hk (not_le_of_gt hlt),
    Nat.one_mul, X.h0Twist_eq_card_of_lt hlt_d, Int.toNat_natCast]

/-- Multiplying by $X_i^k$ embeds $\mathcal{M}_X(D)$ into $\mathcal{M}_X(D + k w_i)$. -/
lemma card_monomialFinset_le_add_mul_w {X : WeightedHypersurfaceThreefold}
    (hX : X.IsWellFormed) (D k : ℕ) (i : Fin 5) :
    (X.weightedMonomialFinset D).card ≤ (X.weightedMonomialFinset (D + k * X.w i)).card := by
  refine Finset.card_le_card_of_injOn (fun a ↦ Function.update a i (a i + k)) ?_ ?_
  · intro a ha; rw [Finset.mem_coe, mem_weightedMonomialFinset_iff hX] at ha ⊢
    simp only [weightedDegree_apply] at ha ⊢
    have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ Function.update a i (a i + k) j * X.w j)
      (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ a j * X.w j) (Finset.mem_univ i)
    have herase : ∑ j ∈ Finset.univ.erase i, Function.update a i (a i + k) j * X.w j =
        ∑ j ∈ Finset.univ.erase i, a j * X.w j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [← h1, Function.update_self, herase, ← ha, ← h2]; ring
  · intro a₁ _ a₂ _ heq; ext j; by_cases hj : j = i
    · subst hj; simpa [Function.update_self] using congr_fun heq j
    · simpa only [Function.update_of_ne hj] using congr_fun heq j

/-- When $w_0 = 1$ on a well-formed hypersurface, $D \mapsto |\mathcal{M}_X(D)|$ is monotone. -/
lemma card_weightedMonomialFinset_mono {X : WeightedHypersurfaceThreefold}
    (hX : X.IsWellFormed) (hw0 : X.w 0 = 1) :
    Monotone fun D ↦ (X.weightedMonomialFinset D).card := fun D₁ D₂ hle ↦ by
  have h := card_monomialFinset_le_add_mul_w hX D₁ (D₂ - D₁) 0
  rwa [hw0, Nat.mul_one, Nat.add_sub_of_le hle] at h

/-- When $w_0 = 1$ and $k_X \ge 0$, $h^0(X_d, m K_{X_d})$ is monotone in the range $m_2 k_X < d$. -/
lemma h0Pluricanonical_mono_of_w_zero {X : WeightedHypersurfaceThreefold}
    (hX : X.IsWellFormed) (hw0 : X.w 0 = 1) (hk : 0 ≤ X.canonicalAmplitude) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (hd : m₂ * X.canonicalAmplitude.toNat < X.d) :
    X.h0Pluricanonical m₁ ≤ X.h0Pluricanonical m₂ := by
  have hm_le := Nat.mul_le_mul_right X.canonicalAmplitude.toNat hm
  rw [h0Pluricanonical, ite_eq_right_iff.mpr fun hlt ↦ absurd hk (not_le_of_gt hlt),
    X.h0Twist_eq_card_of_lt (Nat.lt_of_le_of_lt hm_le hd), Int.toNat_natCast, h0Pluricanonical,
    ite_eq_right_iff.mpr fun hlt ↦ absurd hk (not_le_of_gt hlt), X.h0Twist_eq_card_of_lt hd,
    Int.toNat_natCast]
  exact card_weightedMonomialFinset_mono hX hw0 hm_le

/-- On a well-formed canonical weighted hypersurface ($k_X = 1$), $p_g(X_d)$ equals the number of
unit-weight ambient coordinates $\{i \in \mathrm{Fin}\,5 \mid w_i = 1\}$. -/
lemma pg_eq_card_unit_weights {X : WeightedHypersurfaceThreefold}
    (hX : X.IsWellFormed) (hk : X.canonicalAmplitude = 1) :
    X.pg = (Finset.univ.filter fun i : Fin 5 ↦ X.w i = 1).card := by
  rw [pg_eq_card_weightedMonomialFinset hX (by omega), hk]
  exact card_weightedMonomialFinsetOfWeights_one hX.w_pos

/-- On a well-formed canonical weighted hypersurface ($k_X = 1$), $p_g(X_d) \le 5$. -/
lemma pg_le_five_of_amp_eq_one {X : WeightedHypersurfaceThreefold}
    (hX : X.IsWellFormed) (hk : X.canonicalAmplitude = 1) : X.pg ≤ 5 := by
  rw [pg_eq_card_unit_weights hX hk]; exact (Finset.card_le_univ _).trans (by simp)

private lemma weight_profile_of_pg_eq_four {X : WeightedHypersurfaceThreefold}
    (hX : X.IsWellFormed) (hqs : X.IsQuasiSmoothAtVertices) (hk : X.canonicalAmplitude = 1)
    (hpg : X.pg = 4) : ∃ a : ℕ, 2 ≤ a ∧ a ≤ 5 ∧ X.d = a + 5 ∧ X.weightProd = a := by
  have hcard : (Finset.univ.filter fun i : Fin 5 ↦ X.w i = 1).card = 4 := by
    rw [← pg_eq_card_unit_weights hX hk, hpg]
  have hc : (Finset.univ.filter fun i : Fin 5 ↦ ¬ X.w i = 1).card = 1 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin 5 ↦ X.w i = 1)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc
  have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin 5 ↦ ¬ X.w i = 1) :=
    hi₀ ▸ Finset.mem_singleton_self i₀
  have hw_other : ∀ j : Fin 5, j ≠ i₀ → X.w j = 1 := fun j hj ↦ by
    by_contra hjne
    have hjmem : j ∈ Finset.univ.filter (fun i : Fin 5 ↦ ¬ X.w i = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
    rw [hi₀, Finset.mem_singleton] at hjmem; exact hj hjmem
  have ha2 : 2 ≤ X.w i₀ := by have := hX.w_pos i₀; have := (Finset.mem_filter.mp hmem).2; omega
  have hsum : X.weightSum = X.w i₀ + 4 := by
    rw [weightSum, ← Finset.add_sum_erase Finset.univ X.w (Finset.mem_univ i₀)]
    have her : ∑ j ∈ Finset.univ.erase i₀, X.w j = ∑ _j ∈ Finset.univ.erase i₀, 1 :=
      Finset.sum_congr rfl fun j hj ↦ hw_other j (Finset.ne_of_mem_erase hj)
    rw [her, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have hd : X.d = X.w i₀ + 5 := by
    have hamp := X.canonicalAmplitude_eq; rw [hk, hsum] at hamp; omega
  have hprod : X.weightProd = X.w i₀ := by
    rw [weightProd, ← Finset.mul_prod_erase Finset.univ X.w (Finset.mem_univ i₀)]
    have her := Finset.prod_eq_one (s := Finset.univ.erase i₀) fun j hj ↦
      hw_other j (Finset.ne_of_mem_erase hj)
    rw [her, mul_one]
  have ha5 : X.w i₀ ≤ 5 := by
    rcases hqs i₀ with hdvd | ⟨j, hjne, _, hdvd⟩
    · rw [hd] at hdvd; exact Nat.le_of_dvd (by decide) ((Nat.dvd_add_right (dvd_refl _)).mp hdvd)
    · rw [hd, hw_other j hjne] at hdvd; have hsub : X.w i₀ + 5 - 1 = X.w i₀ + 4 := by omega
      rw [hsub] at hdvd
      exact (Nat.le_of_dvd (by decide) ((Nat.dvd_add_right (dvd_refl _)).mp hdvd)).trans (by decide)
  exact ⟨X.w i₀, ha2, ha5, hd, hprod⟩

/-- **Chen--Iano-Fletcher Canonical Weighted Hypersurface Noether--Volume Inequality**: every
well-formed, vertex-quasi-smooth canonical weighted hypersurface threefold ($k_X = 1$) with
$p_g(X_d) \ge 4$ satisfies $K_{X_d}^3 \ge 2(p_g(X_d) - 3)$. -/
theorem two_mul_pg_sub_three_le_canonicalVolume {X : WeightedHypersurfaceThreefold}
    (hX : X.IsWellFormed) (hqs : X.IsQuasiSmoothAtVertices) (hk : X.canonicalAmplitude = 1)
    (hpg : 4 ≤ X.pg) : 2 * ((X.pg : ℚ) - 3) ≤ X.canonicalVolume := by
  have hle5 := pg_le_five_of_amp_eq_one hX hk
  rcases (by omega : X.pg = 4 ∨ X.pg = 5) with hpg4 | hpg5
  · obtain ⟨a, ha2, ha5, hd, hprod⟩ := weight_profile_of_pg_eq_four hX hqs hk hpg4
    rw [canonicalVolume_def, hk, hpg4, hd, hprod]
    have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
    have ha_le : (a : ℚ) ≤ 5 := by exact_mod_cast ha5
    rw [le_div_iff₀ ha_pos]; push_cast; linarith
  · have hcard : (Finset.univ.filter fun i : Fin 5 ↦ X.w i = 1).card = 5 := by
      rw [← pg_eq_card_unit_weights hX hk, hpg5]
    have huniv := Finset.eq_univ_of_card _ hcard
    have hw1 : ∀ i : Fin 5, X.w i = 1 := fun i ↦ by
      have hi : i ∈ Finset.univ.filter (fun j : Fin 5 ↦ X.w j = 1) := by
        rw [huniv]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    have hsum : X.weightSum = 5 := by simp [weightSum, hw1]
    have hprod : X.weightProd = 1 := by simp [weightProd, hw1]
    have hd : X.d = 6 := by have hamp := X.canonicalAmplitude_eq; rw [hk, hsum] at hamp; omega
    rw [canonicalVolume_def, hk, hpg5, hd, hprod]; norm_num

/-- **Chen--Iano-Fletcher Canonical Weighted Hypersurface Volume Lower Bound**: every well-formed,
vertex-quasi-smooth canonical weighted hypersurface threefold ($k_X = 1$) with $p_g(X_d) \ge 4$
satisfies $K_{X_d}^3 \ge 2$. -/
theorem two_le_canonicalVolume {X : WeightedHypersurfaceThreefold}
    (hX : X.IsWellFormed) (hqs : X.IsQuasiSmoothAtVertices) (hk : X.canonicalAmplitude = 1)
    (hpg : 4 ≤ X.pg) : 2 ≤ X.canonicalVolume := by
  have hbound := two_mul_pg_sub_three_le_canonicalVolume hX hqs hk hpg
  have hpg_q : (4 : ℚ) ≤ (X.pg : ℚ) := by exact_mod_cast hpg
  linarith

/-- Sharpness characterization of $K_{X_d}^3 = 2$ among well-formed, vertex-quasi-smooth canonical
weighted hypersurfaces ($k_X = 1$) with $p_g(X_d) \ge 4$. -/
theorem canonicalVolume_eq_two_iff {X : WeightedHypersurfaceThreefold}
    (hX : X.IsWellFormed) (hqs : X.IsQuasiSmoothAtVertices) (hk : X.canonicalAmplitude = 1)
    (hpg : 4 ≤ X.pg) :
    X.canonicalVolume = 2 ↔ X.pg = 4 ∧ X.d = 10 ∧ X.weightProd = 5 := by
  refine ⟨fun hvol ↦ ?_, ?_⟩
  · have hbound := two_mul_pg_sub_three_le_canonicalVolume hX hqs hk hpg
    have hpg4 : X.pg = 4 := le_antisymm (by exact_mod_cast (by linarith : (X.pg : ℚ) ≤ 4)) hpg
    obtain ⟨a, ha2, _, hd, hprod⟩ := weight_profile_of_pg_eq_four hX hqs hk hpg4
    rw [canonicalVolume_def, hk, hd, hprod] at hvol
    have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have hmul := (div_eq_iff ha_ne).mp hvol; push_cast at hmul
    have ha5_eq : a = 5 := by exact_mod_cast (by linarith : (a : ℚ) = 5)
    exact ⟨hpg4, by omega, by omega⟩
  · rintro ⟨_, hd, hprod⟩; rw [canonicalVolume_def, hk, hd, hprod]; norm_num

/-- Principal weighted homogeneous ideal $\langle F \rangle \subseteq K[X_0, \dots, X_4]$. -/
noncomputable def homogIdeal (K : Type u) [Field K] (X : WeightedHypersurfaceThreefold)
    (F : MvPolynomial (ULift.{u} (Fin 5)) K)
    (hF : F.IsWeightedHomogeneous (fun i : ULift.{u} (Fin 5) ↦ X.w i.down) X.d) :
    HomogeneousIdeal (weightedGradingSubmodule K X.w) where
  toSubmodule := Ideal.span {F}
  is_homogeneous' := Ideal.homogeneous_span _ _ fun y hy ↦ by
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact ⟨X.d, (mem_weightedHomogeneousSubmodule K _ X.d y).mpr hF⟩

/-- Closed subscheme $X_F = \mathrm{Proj}(K[X_0, \dots, X_4] / \langle F \rangle) \subseteq
\mathbb{P}_K(w)$. -/
noncomputable def subscheme (K : Type u) [Field K] (X : WeightedHypersurfaceThreefold)
    (F : MvPolynomial (ULift.{u} (Fin 5)) K)
    (hF : F.IsWeightedHomogeneous (fun i : ULift.{u} (Fin 5) ↦ X.w i.down) X.d) : Scheme.{u} :=
  Proj (X.homogIdeal K F hF).quotientGrading

/-- Canonical closed immersion $X_F \to \mathbb{P}_K(w_0, \dots, w_4)$. -/
noncomputable def subschemeι (K : Type u) [Field K] (X : WeightedHypersurfaceThreefold)
    (F : MvPolynomial (ULift.{u} (Fin 5)) K)
    (hF : F.IsWeightedHomogeneous (fun i : ULift.{u} (Fin 5) ↦ X.w i.down) X.d) :
    X.subscheme K F hF ⟶ weightedProjScheme K X.w :=
  weightedProjQuotientι K (X.homogIdeal K F hF)

/-- `X.subschemeι K F hF` is a closed immersion of schemes. -/
instance instIsClosedImmersionSubschemeι (K : Type u) [Field K] (X : WeightedHypersurfaceThreefold)
    (F : MvPolynomial (ULift.{u} (Fin 5)) K)
    (hF : F.IsWeightedHomogeneous (fun i : ULift.{u} (Fin 5) ↦ X.w i.down) X.d) :
    IsClosedImmersion (X.subschemeι K F hF) :=
  instIsClosedImmersionWeightedProjQuotientι K (X.homogIdeal K F hF)

/-- Canonical structure morphism $X_F \to \mathrm{Spec}(K)$. -/
noncomputable def structureHom (K : Type u) [Field K] (X : WeightedHypersurfaceThreefold)
    (F : MvPolynomial (ULift.{u} (Fin 5)) K)
    (hF : F.IsWeightedHomogeneous (fun i : ULift.{u} (Fin 5) ↦ X.w i.down) X.d) :
    X.subscheme K F hF ⟶ Spec (.of K) := X.subschemeι K F hF ≫ weightedProjSchemeHom K X.w
end WeightedHypersurfaceThreefold

private lemma eval_canonicalVolume {X : WeightedHypersurfaceThreefold} {k : ℤ} {p : ℕ} {v : ℚ}
    (hk : X.canonicalAmplitude = k) (hp : X.weightProd = p)
    (hv : (k : ℚ) ^ 3 * (X.d : ℚ) / (p : ℚ) = v) : X.canonicalVolume = v := by
  rw [WeightedHypersurfaceThreefold.canonicalVolume_def, hk, hp, hv]

private lemma eval_h0Pluricanonical_amp_one {X : WeightedHypersurfaceThreefold}
    (hX : X.IsWellFormed) (hk : X.canonicalAmplitude = 1) {m n : ℕ} (hm : m < X.d)
    (hcnt : weightedMonomialCount (List.ofFn X.w) m = n) : X.h0Pluricanonical m = n := by
  rw [X.h0Pluricanonical_eq_weightedMonomialCount hX, hk]
  simp only [show ¬ ((1 : ℤ) < 0) by decide, ↓reduceIte, Int.toNat_one, mul_one,
    not_le.mpr hm, sub_zero, hcnt, Int.toNat_natCast]

/-- Extremal canonical weighted hypersurface $X_{10} \subset \mathbb{P}(1, 1, 1, 1, 5)$. -/
def weightedHypersurfaceX10 : WeightedHypersurfaceThreefold := ⟨![1, 1, 1, 1, 5], 10⟩

/-- Coordinate weights of `weightedHypersurfaceX10`. -/
@[simp, grind =] lemma weightedHypersurfaceX10_w :
    weightedHypersurfaceX10.w = ![1, 1, 1, 1, 5] := rfl

/-- Defining degree of `weightedHypersurfaceX10`. -/
@[simp, grind =] lemma weightedHypersurfaceX10_d : weightedHypersurfaceX10.d = 10 := rfl

/-- $X_{10} \subset \mathbb{P}(1, 1, 1, 1, 5)$ is well-formed. -/
theorem isWellFormed_weightedHypersurfaceX10 : weightedHypersurfaceX10.IsWellFormed := by
  rw [WeightedHypersurfaceThreefold.isWellFormed_iff]; decide

/-- $X_{10} \subset \mathbb{P}(1, 1, 1, 1, 5)$ is quasi-smooth at all coordinate vertices. -/
theorem isQuasiSmoothAtVertices_weightedHypersurfaceX10 :
    weightedHypersurfaceX10.IsQuasiSmoothAtVertices := fun i ↦ Or.inl (by fin_cases i <;> decide)

/-- The canonical amplitude of $X_{10} \subset \mathbb{P}(1, 1, 1, 1, 5)$ is $1$. -/
@[simp, grind =] lemma weightedHypersurfaceX10_canonicalAmplitude :
    weightedHypersurfaceX10.canonicalAmplitude = 1 := by decide

/-- $X_{10} \subset \mathbb{P}(1, 1, 1, 1, 5)$ is of general type. -/
lemma weightedHypersurfaceX10_isGeneralType : weightedHypersurfaceX10.IsGeneralType := by
  rw [WeightedHypersurfaceThreefold.isGeneralType_iff]; decide

/-- The canonical volume of $X_{10} \subset \mathbb{P}(1, 1, 1, 1, 5)$ is $2$. -/
@[simp, grind =] lemma weightedHypersurfaceX10_canonicalVolume :
    weightedHypersurfaceX10.canonicalVolume = 2 :=
  eval_canonicalVolume (p := 5) weightedHypersurfaceX10_canonicalAmplitude (by decide)
    (by rw [weightedHypersurfaceX10_d]; norm_num)

/-- The geometric genus of $X_{10} \subset \mathbb{P}(1, 1, 1, 1, 5)$ is $4$. -/
@[simp, grind =] lemma weightedHypersurfaceX10_pg : weightedHypersurfaceX10.pg = 4 :=
  eval_h0Pluricanonical_amp_one isWellFormed_weightedHypersurfaceX10
    weightedHypersurfaceX10_canonicalAmplitude (by decide) rfl

/-- The bigenus of $X_{10} \subset \mathbb{P}(1, 1, 1, 1, 5)$ is $10$. -/
@[simp, grind =] lemma weightedHypersurfaceX10_h0Pluricanonical_two :
    weightedHypersurfaceX10.h0Pluricanonical 2 = 10 :=
  eval_h0Pluricanonical_amp_one isWellFormed_weightedHypersurfaceX10
    weightedHypersurfaceX10_canonicalAmplitude (by decide) rfl

/-- The third plurigenus of $X_{10} \subset \mathbb{P}(1, 1, 1, 1, 5)$ is $20$. -/
@[simp, grind =] lemma weightedHypersurfaceX10_h0Pluricanonical_three :
    weightedHypersurfaceX10.h0Pluricanonical 3 = 20 :=
  eval_h0Pluricanonical_amp_one isWellFormed_weightedHypersurfaceX10
    weightedHypersurfaceX10_canonicalAmplitude (by decide) rfl

/-- The fourth plurigenus of $X_{10} \subset \mathbb{P}(1, 1, 1, 1, 5)$ is $35$. -/
@[simp, grind =] lemma weightedHypersurfaceX10_h0Pluricanonical_four :
    weightedHypersurfaceX10.h0Pluricanonical 4 = 35 :=
  eval_h0Pluricanonical_amp_one isWellFormed_weightedHypersurfaceX10
    weightedHypersurfaceX10_canonicalAmplitude (by decide) rfl

/-- Smooth sextic hypersurface threefold $X_6 \subset \mathbb{P}^4$. -/
def weightedHypersurfaceX6 : WeightedHypersurfaceThreefold := ⟨![1, 1, 1, 1, 1], 6⟩

/-- $X_6 \subset \mathbb{P}^4$ is well-formed. -/
theorem isWellFormed_weightedHypersurfaceX6 : weightedHypersurfaceX6.IsWellFormed := by
  rw [WeightedHypersurfaceThreefold.isWellFormed_iff]; decide

/-- $X_6 \subset \mathbb{P}^4$ is quasi-smooth at all coordinate vertices. -/
theorem isQuasiSmoothAtVertices_weightedHypersurfaceX6 :
    weightedHypersurfaceX6.IsQuasiSmoothAtVertices := fun i ↦ Or.inl (by fin_cases i <;> decide)

/-- The canonical amplitude of the smooth sextic $X_6 \subset \mathbb{P}^4$ is $1$. -/
@[simp, grind =] lemma weightedHypersurfaceX6_canonicalAmplitude :
    weightedHypersurfaceX6.canonicalAmplitude = 1 := by decide

/-- The geometric genus of the smooth sextic $X_6 \subset \mathbb{P}^4$ is $5$. -/
@[simp, grind =] lemma weightedHypersurfaceX6_pg : weightedHypersurfaceX6.pg = 5 :=
  eval_h0Pluricanonical_amp_one isWellFormed_weightedHypersurfaceX6
    weightedHypersurfaceX6_canonicalAmplitude (by decide) rfl

/-- The canonical volume of the smooth sextic $X_6 \subset \mathbb{P}^4$ is $6$. -/
@[simp, grind =] lemma weightedHypersurfaceX6_canonicalVolume :
    weightedHypersurfaceX6.canonicalVolume = 6 :=
  eval_canonicalVolume (p := 1) weightedHypersurfaceX6_canonicalAmplitude (by decide)
    (by change (1 : ℚ) ^ 3 * 6 / 1 = 6; norm_num)

/-- Well-formed canonical weighted hypersurface $X_{12} \subset \mathbb{P}(1, 1, 1, 1, 7)$ failing
vertex quasi-smoothness at $P_4$, with $K_X^3 = 12 / 7 < 2$. -/
def weightedHypersurfaceX12 : WeightedHypersurfaceThreefold := ⟨![1, 1, 1, 1, 7], 12⟩

/-- $X_{12} \subset \mathbb{P}(1, 1, 1, 1, 7)$ is well-formed. -/
theorem isWellFormed_weightedHypersurfaceX12 : weightedHypersurfaceX12.IsWellFormed := by
  rw [WeightedHypersurfaceThreefold.isWellFormed_iff]; decide

/-- The canonical amplitude of $X_{12} \subset \mathbb{P}(1, 1, 1, 1, 7)$ is $1$. -/
@[simp, grind =] lemma weightedHypersurfaceX12_canonicalAmplitude :
    weightedHypersurfaceX12.canonicalAmplitude = 1 := by decide

/-- The geometric genus of $X_{12} \subset \mathbb{P}(1, 1, 1, 1, 7)$ is $4$. -/
@[simp, grind =] lemma weightedHypersurfaceX12_pg : weightedHypersurfaceX12.pg = 4 :=
  eval_h0Pluricanonical_amp_one isWellFormed_weightedHypersurfaceX12
    weightedHypersurfaceX12_canonicalAmplitude (by decide) rfl

/-- $X_{12} \subset \mathbb{P}(1, 1, 1, 1, 7)$ fails vertex quasi-smoothness at $P_4$. -/
theorem not_isQuasiSmoothAtVertices_weightedHypersurfaceX12 :
    ¬ weightedHypersurfaceX12.IsQuasiSmoothAtVertices := by
  rw [WeightedHypersurfaceThreefold.isQuasiSmoothAtVertices_iff]; decide

/-- The canonical volume of $X_{12} \subset \mathbb{P}(1, 1, 1, 1, 7)$ is $12 / 7$. -/
@[simp, grind =] lemma weightedHypersurfaceX12_canonicalVolume :
    weightedHypersurfaceX12.canonicalVolume = 12 / 7 :=
  eval_canonicalVolume (p := 7) weightedHypersurfaceX12_canonicalAmplitude (by decide)
    (by change (1 : ℚ) ^ 3 * 12 / 7 = 12 / 7; norm_num)

/-- The canonical volume $12 / 7$ of $X_{12} \subset \mathbb{P}(1, 1, 1, 1, 7)$ is strictly less
than $2$. -/
lemma weightedHypersurfaceX12_canonicalVolume_lt_two :
    weightedHypersurfaceX12.canonicalVolume < 2 := by
  rw [weightedHypersurfaceX12_canonicalVolume]; norm_num

private lemma eval_h0Twist_map {X : WeightedHypersurfaceThreefold} (hX : X.IsWellFormed)
    {ds : List ℕ} {vals : List ℤ}
    (h : (ds.map fun D ↦ (weightedMonomialCount (List.ofFn X.w) D : ℤ) -
      if X.d ≤ D then (weightedMonomialCount (List.ofFn X.w) (D - X.d) : ℤ) else 0) = vals) :
    ds.map X.h0Twist = vals := by
  have heq : ds.map X.h0Twist = ds.map fun D ↦ (weightedMonomialCount (List.ofFn X.w) D : ℤ) -
      if X.d ≤ D then (weightedMonomialCount (List.ofFn X.w) (D - X.d) : ℤ) else 0 :=
    List.map_congr_left fun D _ ↦ X.h0Twist_eq_weightedMonomialCount hX D
  exact heq.trans h

/-- Index-$3$ sextic Fano weighted hypersurface $X_6 \subset \mathbb{P}(1, 1, 2, 2, 3)$. -/
def weightedFanoHypersurfaceX6 : WeightedHypersurfaceThreefold := ⟨![1, 1, 2, 2, 3], 6⟩

/-- Coordinate weights of `weightedFanoHypersurfaceX6`. -/
@[simp, grind =] lemma weightedFanoHypersurfaceX6_w :
    weightedFanoHypersurfaceX6.w = ![1, 1, 2, 2, 3] := rfl

/-- Defining degree of `weightedFanoHypersurfaceX6`. -/
@[simp, grind =] lemma weightedFanoHypersurfaceX6_d : weightedFanoHypersurfaceX6.d = 6 := rfl

/-- $X_6 \subset \mathbb{P}(1, 1, 2, 2, 3)$ is well-formed. -/
theorem isWellFormed_weightedFanoHypersurfaceX6 : weightedFanoHypersurfaceX6.IsWellFormed := by
  rw [WeightedHypersurfaceThreefold.isWellFormed_iff]; decide

/-- $X_6 \subset \mathbb{P}(1, 1, 2, 2, 3)$ is quasi-smooth at all coordinate vertices. -/
theorem isQuasiSmoothAtVertices_weightedFanoHypersurfaceX6 :
    weightedFanoHypersurfaceX6.IsQuasiSmoothAtVertices :=
  fun i ↦ Or.inl (by fin_cases i <;> decide)

/-- $X_6 \subset \mathbb{P}(1, 1, 2, 2, 3)$ is Fano. -/
lemma weightedFanoHypersurfaceX6_isFano : weightedFanoHypersurfaceX6.IsFano := by
  rw [WeightedHypersurfaceThreefold.isFano_iff]; decide

/-- The canonical amplitude of $X_6 \subset \mathbb{P}(1, 1, 2, 2, 3)$ is $-3$. -/
@[simp, grind =] lemma weightedFanoHypersurfaceX6_canonicalAmplitude :
    weightedFanoHypersurfaceX6.canonicalAmplitude = -3 := by decide

/-- The canonical volume of $X_6 \subset \mathbb{P}(1, 1, 2, 2, 3)$ is $-27 / 2$. -/
@[simp, grind =] lemma weightedFanoHypersurfaceX6_canonicalVolume :
    weightedFanoHypersurfaceX6.canonicalVolume = -27 / 2 :=
  eval_canonicalVolume (p := 12) weightedFanoHypersurfaceX6_canonicalAmplitude (by decide)
    (by rw [weightedFanoHypersurfaceX6_d]; norm_num)

/-- The geometric genus of $X_6 \subset \mathbb{P}(1, 1, 2, 2, 3)$ is $0$. -/
@[simp, grind =] lemma weightedFanoHypersurfaceX6_pg :
    weightedFanoHypersurfaceX6.pg = 0 := by
  rw [WeightedHypersurfaceThreefold.pg_def, WeightedHypersurfaceThreefold.h0Pluricanonical_def,
    weightedFanoHypersurfaceX6_canonicalAmplitude]; rfl

/-- Hilbert twist evaluations $h^0(X_6, \mathcal{O}(D))$ for $0 \le D \le 7$. -/
theorem weightedFanoHypersurfaceX6_h0Twist_map :
    [0, 1, 2, 3, 4, 5, 6, 7].map weightedFanoHypersurfaceX6.h0Twist =
      [1, 2, 5, 9, 16, 25, 38, 54] :=
  eval_h0Twist_map isWellFormed_weightedFanoHypersurfaceX6 rfl

/-- Index-$5$ degree-$10$ Fano weighted hypersurface $X_{10} \subset \mathbb{P}(1, 2, 3, 4, 5)$. -/
def weightedFanoHypersurfaceX10 : WeightedHypersurfaceThreefold := ⟨![1, 2, 3, 4, 5], 10⟩

/-- Coordinate weights of `weightedFanoHypersurfaceX10`. -/
@[simp, grind =] lemma weightedFanoHypersurfaceX10_w :
    weightedFanoHypersurfaceX10.w = ![1, 2, 3, 4, 5] := rfl

/-- Defining degree of `weightedFanoHypersurfaceX10`. -/
@[simp, grind =] lemma weightedFanoHypersurfaceX10_d : weightedFanoHypersurfaceX10.d = 10 := rfl

/-- $X_{10} \subset \mathbb{P}(1, 2, 3, 4, 5)$ is well-formed. -/
theorem isWellFormed_weightedFanoHypersurfaceX10 : weightedFanoHypersurfaceX10.IsWellFormed := by
  rw [WeightedHypersurfaceThreefold.isWellFormed_iff]; decide

/-- $X_{10} \subset \mathbb{P}(1, 2, 3, 4, 5)$ is quasi-smooth at all coordinate vertices. -/
theorem isQuasiSmoothAtVertices_weightedFanoHypersurfaceX10 :
    weightedFanoHypersurfaceX10.IsQuasiSmoothAtVertices := fun i ↦ by fin_cases i <;> decide

/-- $X_{10} \subset \mathbb{P}(1, 2, 3, 4, 5)$ is Fano. -/
lemma weightedFanoHypersurfaceX10_isFano : weightedFanoHypersurfaceX10.IsFano := by
  rw [WeightedHypersurfaceThreefold.isFano_iff]; decide

/-- The canonical amplitude of $X_{10} \subset \mathbb{P}(1, 2, 3, 4, 5)$ is $-5$. -/
@[simp, grind =] lemma weightedFanoHypersurfaceX10_canonicalAmplitude :
    weightedFanoHypersurfaceX10.canonicalAmplitude = -5 := by decide

/-- The canonical volume of $X_{10} \subset \mathbb{P}(1, 2, 3, 4, 5)$ is $-125 / 12$. -/
@[simp, grind =] lemma weightedFanoHypersurfaceX10_canonicalVolume :
    weightedFanoHypersurfaceX10.canonicalVolume = -125 / 12 :=
  eval_canonicalVolume (p := 120) weightedFanoHypersurfaceX10_canonicalAmplitude (by decide)
    (by rw [weightedFanoHypersurfaceX10_d]; norm_num)

/-- The geometric genus of $X_{10} \subset \mathbb{P}(1, 2, 3, 4, 5)$ is $0$. -/
@[simp, grind =] lemma weightedFanoHypersurfaceX10_pg :
    weightedFanoHypersurfaceX10.pg = 0 := by
  rw [WeightedHypersurfaceThreefold.pg_def, WeightedHypersurfaceThreefold.h0Pluricanonical_def,
    weightedFanoHypersurfaceX10_canonicalAmplitude]; rfl

/-- Hilbert twist evaluations $h^0(X_{10}, \mathcal{O}(D))$ for $0 \le D \le 7$. -/
theorem weightedFanoHypersurfaceX10_h0Twist_map :
    [0, 1, 2, 3, 4, 5, 6, 7].map weightedFanoHypersurfaceX10.h0Twist =
      [1, 1, 2, 3, 5, 7, 10, 13] :=
  eval_h0Twist_map isWellFormed_weightedFanoHypersurfaceX10 rfl

/-- Index-$7$ degree-$14$ Fano weighted hypersurface $X_{14} \subset \mathbb{P}(2, 3, 4, 5, 7)$. -/
def weightedFanoHypersurfaceX14 : WeightedHypersurfaceThreefold := ⟨![2, 3, 4, 5, 7], 14⟩

/-- Coordinate weights of `weightedFanoHypersurfaceX14`. -/
@[simp, grind =] lemma weightedFanoHypersurfaceX14_w :
    weightedFanoHypersurfaceX14.w = ![2, 3, 4, 5, 7] := rfl

/-- Defining degree of `weightedFanoHypersurfaceX14`. -/
@[simp, grind =] lemma weightedFanoHypersurfaceX14_d : weightedFanoHypersurfaceX14.d = 14 := rfl

/-- $X_{14} \subset \mathbb{P}(2, 3, 4, 5, 7)$ is well-formed. -/
theorem isWellFormed_weightedFanoHypersurfaceX14 : weightedFanoHypersurfaceX14.IsWellFormed := by
  rw [WeightedHypersurfaceThreefold.isWellFormed_iff]; decide

/-- $X_{14} \subset \mathbb{P}(2, 3, 4, 5, 7)$ is quasi-smooth at all coordinate vertices. -/
theorem isQuasiSmoothAtVertices_weightedFanoHypersurfaceX14 :
    weightedFanoHypersurfaceX14.IsQuasiSmoothAtVertices := fun i ↦ by fin_cases i <;> decide

/-- $X_{14} \subset \mathbb{P}(2, 3, 4, 5, 7)$ is Fano. -/
lemma weightedFanoHypersurfaceX14_isFano : weightedFanoHypersurfaceX14.IsFano := by
  rw [WeightedHypersurfaceThreefold.isFano_iff]; decide

/-- The canonical amplitude of $X_{14} \subset \mathbb{P}(2, 3, 4, 5, 7)$ is $-7$. -/
@[simp, grind =] lemma weightedFanoHypersurfaceX14_canonicalAmplitude :
    weightedFanoHypersurfaceX14.canonicalAmplitude = -7 := by decide

/-- The canonical volume of $X_{14} \subset \mathbb{P}(2, 3, 4, 5, 7)$ is $-343 / 60$. -/
@[simp, grind =] lemma weightedFanoHypersurfaceX14_canonicalVolume :
    weightedFanoHypersurfaceX14.canonicalVolume = -343 / 60 :=
  eval_canonicalVolume (p := 840) weightedFanoHypersurfaceX14_canonicalAmplitude (by decide)
    (by rw [weightedFanoHypersurfaceX14_d]; norm_num)

/-- The geometric genus of $X_{14} \subset \mathbb{P}(2, 3, 4, 5, 7)$ is $0$. -/
@[simp, grind =] lemma weightedFanoHypersurfaceX14_pg :
    weightedFanoHypersurfaceX14.pg = 0 := by
  rw [WeightedHypersurfaceThreefold.pg_def, WeightedHypersurfaceThreefold.h0Pluricanonical_def,
    weightedFanoHypersurfaceX14_canonicalAmplitude]; rfl

/-- Hilbert twist evaluations $h^0(X_{14}, \mathcal{O}(D))$ for $0 \le D \le 7$. -/
theorem weightedFanoHypersurfaceX14_h0Twist_map :
    [0, 1, 2, 3, 4, 5, 6, 7].map weightedFanoHypersurfaceX14.h0Twist =
      [1, 0, 1, 1, 2, 2, 3, 4] :=
  eval_h0Twist_map isWellFormed_weightedFanoHypersurfaceX14 rfl
end WeightedHypersurfaceThreefolds

section WeightedCompleteIntersections
open CategoryTheory MvPolynomial
universe u
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- A codimension-$2$ weighted complete intersection threefold
$X_{d_1, d_2} \subset \mathbb{P}(w_0, \dots, w_5)$. -/
@[ext] structure WeightedCompleteIntersectionThreefold where
  /-- Ambient coordinate weights $(w_0, \dots, w_5) \in \mathbb{N}^6$. -/
  w : Fin 6 → ℕ
  /-- Weighted degree $d_1 \in \mathbb{N}$ of the first defining polynomial. -/
  d1 : ℕ
  /-- Weighted degree $d_2 \in \mathbb{N}$ of the second defining polynomial. -/
  d2 : ℕ
  deriving DecidableEq, Repr

/-- `WeightedCompleteIntersectionThreefold` is nontrivial. -/
instance instNontrivialWeightedCompleteIntersectionThreefold :
    Nontrivial WeightedCompleteIntersectionThreefold :=
  ⟨⟨![1, 1, 2, 2, 3, 4], 6, 8⟩, ⟨![1, 1, 2, 2, 3, 3], 4, 6⟩, by decide⟩

namespace WeightedCompleteIntersectionThreefold
/-- Iano-Fletcher well-formedness on $X_{d_1, d_2} \subset \mathbb{P}(w_0, \dots, w_5)$. -/
def IsWellFormed (Y : WeightedCompleteIntersectionThreefold) : Prop :=
  (∀ i : Fin 6, 1 ≤ Y.w i) ∧ 1 ≤ Y.d1 ∧ 1 ≤ Y.d2 ∧
    (∀ S : Finset (Fin 6), S.card = 5 → S.gcd Y.w = 1) ∧
    (∀ S : Finset (Fin 6), S.card = 4 → S.gcd Y.w ∣ Y.d1 ∧ S.gcd Y.w ∣ Y.d2) ∧
    ∀ S : Finset (Fin 6), S.card = 3 → S.gcd Y.w ∣ Y.d1 ∨ S.gcd Y.w ∣ Y.d2

/-- Characterization of `WeightedCompleteIntersectionThreefold.IsWellFormed`. -/
@[grind =] lemma isWellFormed_iff (Y : WeightedCompleteIntersectionThreefold) :
    Y.IsWellFormed ↔ (∀ i : Fin 6, 1 ≤ Y.w i) ∧ 1 ≤ Y.d1 ∧ 1 ≤ Y.d2 ∧
      (∀ S : Finset (Fin 6), S.card = 5 → S.gcd Y.w = 1) ∧
      (∀ S : Finset (Fin 6), S.card = 4 → S.gcd Y.w ∣ Y.d1 ∧ S.gcd Y.w ∣ Y.d2) ∧
      ∀ S : Finset (Fin 6), S.card = 3 → S.gcd Y.w ∣ Y.d1 ∨ S.gcd Y.w ∣ Y.d2 := Iff.rfl

/-- Every coordinate weight of a well-formed complete intersection threefold is at least `1`. -/
lemma IsWellFormed.w_pos {Y : WeightedCompleteIntersectionThreefold} (hY : Y.IsWellFormed)
    (i : Fin 6) : 1 ≤ Y.w i := hY.1 i

/-- Any five ambient weights of a well-formed complete intersection threefold have gcd `1`. -/
lemma IsWellFormed.gcd_five {Y : WeightedCompleteIntersectionThreefold} (hY : Y.IsWellFormed)
    {S : Finset (Fin 6)} (hS : S.card = 5) : S.gcd Y.w = 1 := hY.2.2.2.1 S hS

/-- The gcd of any four ambient weights of a well-formed complete intersection divides both `d1`
and `d2`. -/
lemma IsWellFormed.gcd_four_dvd {Y : WeightedCompleteIntersectionThreefold} (hY : Y.IsWellFormed)
    {S : Finset (Fin 6)} (hS : S.card = 4) :
    S.gcd Y.w ∣ Y.d1 ∧ S.gcd Y.w ∣ Y.d2 := hY.2.2.2.2.1 S hS

/-- The gcd of any four ambient weights of a well-formed complete intersection divides `d1`. -/
lemma IsWellFormed.gcd_dvd_d1 {Y : WeightedCompleteIntersectionThreefold} (hY : Y.IsWellFormed)
    {S : Finset (Fin 6)} (hS : S.card = 4) : S.gcd Y.w ∣ Y.d1 := (hY.gcd_four_dvd hS).1

/-- The gcd of any four ambient weights of a well-formed complete intersection divides `d2`. -/
lemma IsWellFormed.gcd_dvd_d2 {Y : WeightedCompleteIntersectionThreefold} (hY : Y.IsWellFormed)
    {S : Finset (Fin 6)} (hS : S.card = 4) : S.gcd Y.w ∣ Y.d2 := (hY.gcd_four_dvd hS).2

/-- The gcd of any three ambient weights of a well-formed complete intersection divides `d1` or
`d2`. -/
lemma IsWellFormed.gcd_three_dvd {Y : WeightedCompleteIntersectionThreefold} (hY : Y.IsWellFormed)
    {S : Finset (Fin 6)} (hS : S.card = 3) :
    S.gcd Y.w ∣ Y.d1 ∨ S.gcd Y.w ∣ Y.d2 := hY.2.2.2.2.2 S hS

/-- Sum of the six ambient weights $\sum_{i=0}^5 w_i$. -/
def weightSum (Y : WeightedCompleteIntersectionThreefold) : ℕ := ∑ i : Fin 6, Y.w i

/-- Product of the six ambient weights $\prod_{i=0}^5 w_i$. -/
def weightProd (Y : WeightedCompleteIntersectionThreefold) : ℕ := ∏ i : Fin 6, Y.w i

/-- Canonical amplitude $k_Y = d_1 + d_2 - \sum_{i=0}^5 w_i \in \mathbb{Z}$. -/
def canonicalAmplitude (Y : WeightedCompleteIntersectionThreefold) : ℤ :=
  (Y.d1 : ℤ) + (Y.d2 : ℤ) - ∑ i : Fin 6, (Y.w i : ℤ)

/-- Orbifold ambient degree $\frac{d_1 d_2}{\prod_{i=0}^5 w_i} \in \mathbb{Q}$. -/
def ambientDegree (Y : WeightedCompleteIntersectionThreefold) : ℚ :=
  (Y.d1 : ℚ) * (Y.d2 : ℚ) / (Y.weightProd : ℚ)

/-- Definitional unfolding of `WeightedCompleteIntersectionThreefold.ambientDegree`. -/
lemma ambientDegree_def (Y : WeightedCompleteIntersectionThreefold) :
    Y.ambientDegree = (Y.d1 : ℚ) * (Y.d2 : ℚ) / (Y.weightProd : ℚ) := rfl

/-- Orbifold canonical volume $K_Y^3 = k_Y^3 \cdot \deg_{\mathrm{amb}}(Y) \in \mathbb{Q}$. -/
def canonicalVolume (Y : WeightedCompleteIntersectionThreefold) : ℚ :=
  (Y.canonicalAmplitude : ℚ) ^ 3 * Y.ambientDegree

/-- Definitional unfolding of `WeightedCompleteIntersectionThreefold.canonicalVolume`. -/
lemma canonicalVolume_def (Y : WeightedCompleteIntersectionThreefold) :
    Y.canonicalVolume = (Y.canonicalAmplitude : ℚ) ^ 3 * Y.ambientDegree := rfl

/-- Orbifold anticanonical volume $(-K_Y)^3 = (-k_Y)^3 \cdot \deg_{\mathrm{amb}}(Y)$. -/
def anticanonicalVolume (Y : WeightedCompleteIntersectionThreefold) : ℚ :=
  (-Y.canonicalAmplitude : ℚ) ^ 3 * Y.ambientDegree

/-- Definitional unfolding of `WeightedCompleteIntersectionThreefold.anticanonicalVolume`. -/
lemma anticanonicalVolume_def (Y : WeightedCompleteIntersectionThreefold) :
    Y.anticanonicalVolume = (-Y.canonicalAmplitude : ℚ) ^ 3 * Y.ambientDegree := rfl

/-- The anticanonical volume $(-K_Y)^3$ is the negation of the canonical volume $K_Y^3$. -/
@[simp, grind =]
lemma anticanonicalVolume_eq_neg_canonicalVolume (Y : WeightedCompleteIntersectionThreefold) :
    Y.anticanonicalVolume = -Y.canonicalVolume := by
  rw [anticanonicalVolume_def, canonicalVolume_def]; ring

/-- $X_{d_1, d_2}$ is of *general type* when $k_Y > 0$. -/
def IsGeneralType (Y : WeightedCompleteIntersectionThreefold) : Prop := 0 < Y.canonicalAmplitude

/-- Characterization of `WeightedCompleteIntersectionThreefold.IsGeneralType`. -/
@[simp, grind =] lemma isGeneralType_iff (Y : WeightedCompleteIntersectionThreefold) :
    Y.IsGeneralType ↔ 0 < Y.canonicalAmplitude := Iff.rfl

/-- $X_{d_1, d_2}$ is *Fano* when $k_Y < 0$. -/
def IsFano (Y : WeightedCompleteIntersectionThreefold) : Prop := Y.canonicalAmplitude < 0

/-- Characterization of `WeightedCompleteIntersectionThreefold.IsFano`. -/
@[simp, grind =] lemma isFano_iff (Y : WeightedCompleteIntersectionThreefold) :
    Y.IsFano ↔ Y.canonicalAmplitude < 0 := Iff.rfl

/-- Finite set $\mathcal{M}_Y(D)$ of weighted degree-$D$ exponent $6$-tuples. -/
def weightedMonomialFinset (Y : WeightedCompleteIntersectionThreefold) (D : ℕ) :
    Finset (Fin 6 → ℕ) := weightedMonomialFinsetOfWeights Y.w D

/-- Koszul Hilbert section count $h^0_{\mathrm{Koszul}}(Y, D) \in \mathbb{Z}$. -/
def koszulHilbertTwist (Y : WeightedCompleteIntersectionThreefold) (D : ℕ) : ℤ :=
  ((Y.weightedMonomialFinset D).card : ℤ) -
    (if Y.d1 ≤ D then ((Y.weightedMonomialFinset (D - Y.d1)).card : ℤ) else 0) -
    (if Y.d2 ≤ D then ((Y.weightedMonomialFinset (D - Y.d2)).card : ℤ) else 0) +
    if Y.d1 + Y.d2 ≤ D then ((Y.weightedMonomialFinset (D - Y.d1 - Y.d2)).card : ℤ) else 0

/-- Definitional unfolding of `WeightedCompleteIntersectionThreefold.koszulHilbertTwist`. -/
lemma koszulHilbertTwist_def (Y : WeightedCompleteIntersectionThreefold) (D : ℕ) :
    Y.koszulHilbertTwist D = ((Y.weightedMonomialFinset D).card : ℤ) -
      (if Y.d1 ≤ D then ((Y.weightedMonomialFinset (D - Y.d1)).card : ℤ) else 0) -
      (if Y.d2 ≤ D then ((Y.weightedMonomialFinset (D - Y.d2)).card : ℤ) else 0) +
      if Y.d1 + Y.d2 ≤ D then ((Y.weightedMonomialFinset (D - Y.d1 - Y.d2)).card : ℤ) else 0 := rfl

/-- On any well-formed weighted complete intersection threefold, $K_Y^3 > 0$ whenever $k_Y > 0$. -/
lemma IsWellFormed.canonicalVolume_pos {Y : WeightedCompleteIntersectionThreefold}
    (hY : Y.IsWellFormed) (hgen : Y.IsGeneralType) : 0 < Y.canonicalVolume := by
  rw [canonicalVolume_def, ambientDegree_def]
  have hk : 0 < (Y.canonicalAmplitude : ℚ) := by exact_mod_cast hgen
  have hd1 : 0 < (Y.d1 : ℚ) := by exact_mod_cast hY.2.1
  have hd2 : 0 < (Y.d2 : ℚ) := by exact_mod_cast hY.2.2.1
  have hp : 0 < Y.weightProd :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.one_le_prod fun i _ ↦ hY.w_pos i)
  exact mul_pos (pow_pos hk 3) (div_pos (mul_pos hd1 hd2) (by exact_mod_cast hp))

/-- Geometric genus $p_g(Y) = \max(0, h^0_{\mathrm{Koszul}}(Y, k_Y))$ (and $0$ when $k_Y < 0$). -/
def pg (Y : WeightedCompleteIntersectionThreefold) : ℕ :=
  if Y.canonicalAmplitude < 0 then 0 else (Y.koszulHilbertTwist Y.canonicalAmplitude.toNat).toNat

/-- Definitional unfolding of `WeightedCompleteIntersectionThreefold.pg`. -/
lemma pg_def (Y : WeightedCompleteIntersectionThreefold) :
    Y.pg = if Y.canonicalAmplitude < 0 then 0
      else (Y.koszulHilbertTwist Y.canonicalAmplitude.toNat).toNat := rfl

/-- Cardinality of `Y.weightedMonomialFinset D` via dynamic programming on `List.ofFn Y.w`. -/
lemma card_weightedMonomialFinset_eq_weightedMonomialCount
    {Y : WeightedCompleteIntersectionThreefold} (hY : Y.IsWellFormed) (D : ℕ) :
    (Y.weightedMonomialFinset D).card = weightedMonomialCount (List.ofFn Y.w) D :=
  card_weightedMonomialFinsetOfWeights_eq_weightedMonomialCount Y.w hY.w_pos D

/-- Computation of `Y.koszulHilbertTwist D` via `weightedMonomialCount`. -/
lemma koszulHilbertTwist_eq_weightedMonomialCount {Y : WeightedCompleteIntersectionThreefold}
    (hY : Y.IsWellFormed) (D : ℕ) :
    Y.koszulHilbertTwist D =
      (weightedMonomialCount (List.ofFn Y.w) D : ℤ) -
        (if Y.d1 ≤ D then (weightedMonomialCount (List.ofFn Y.w) (D - Y.d1) : ℤ) else 0) -
        (if Y.d2 ≤ D then (weightedMonomialCount (List.ofFn Y.w) (D - Y.d2) : ℤ) else 0) +
        if Y.d1 + Y.d2 ≤ D then (weightedMonomialCount (List.ofFn Y.w) (D - Y.d1 - Y.d2) : ℤ)
        else 0 := by
  rw [koszulHilbertTwist_def, card_weightedMonomialFinset_eq_weightedMonomialCount hY D]
  have hc := card_weightedMonomialFinset_eq_weightedMonomialCount hY
  congr 1; · congr 1 <;> split_ifs <;> simp only [hc]
  split_ifs <;> simp only [hc]

/-- Codimension-$2$ weighted homogeneous ideal $\langle F_1, F_2 \rangle \subseteq
K[X_0, \dots, X_5]$. -/
noncomputable def homogIdeal (K : Type u) [Field K] (Y : WeightedCompleteIntersectionThreefold)
    (F₁ F₂ : MvPolynomial (ULift.{u} (Fin 6)) K)
    (hF₁ : F₁.IsWeightedHomogeneous (fun i : ULift.{u} (Fin 6) ↦ Y.w i.down) Y.d1)
    (hF₂ : F₂.IsWeightedHomogeneous (fun i : ULift.{u} (Fin 6) ↦ Y.w i.down) Y.d2) :
    HomogeneousIdeal (weightedGradingSubmodule K Y.w) where
  toSubmodule := Ideal.span {F₁, F₂}
  is_homogeneous' := Ideal.homogeneous_span _ _ fun y hy ↦ by
    rcases Set.mem_insert_iff.mp hy with rfl | hy₂
    · exact ⟨Y.d1, (mem_weightedHomogeneousSubmodule K _ Y.d1 y).mpr hF₁⟩
    · rcases Set.mem_singleton_iff.mp hy₂ with rfl
      exact ⟨Y.d2, (mem_weightedHomogeneousSubmodule K _ Y.d2 y).mpr hF₂⟩

/-- `Scheme`-theoretic weighted complete intersection threefold closed subscheme $Y_{F_1, F_2}$. -/
noncomputable def subscheme (K : Type u) [Field K] (Y : WeightedCompleteIntersectionThreefold)
    (F₁ F₂ : MvPolynomial (ULift.{u} (Fin 6)) K)
    (hF₁ : F₁.IsWeightedHomogeneous (fun i : ULift.{u} (Fin 6) ↦ Y.w i.down) Y.d1)
    (hF₂ : F₂.IsWeightedHomogeneous (fun i : ULift.{u} (Fin 6) ↦ Y.w i.down) Y.d2) : Scheme.{u} :=
  Proj (Y.homogIdeal K F₁ F₂ hF₁ hF₂).quotientGrading

/-- Canonical closed immersion $Y_{F_1, F_2} \to \mathbb{P}_K(w_0, \dots, w_5)$. -/
noncomputable def subschemeι (K : Type u) [Field K] (Y : WeightedCompleteIntersectionThreefold)
    (F₁ F₂ : MvPolynomial (ULift.{u} (Fin 6)) K)
    (hF₁ : F₁.IsWeightedHomogeneous (fun i : ULift.{u} (Fin 6) ↦ Y.w i.down) Y.d1)
    (hF₂ : F₂.IsWeightedHomogeneous (fun i : ULift.{u} (Fin 6) ↦ Y.w i.down) Y.d2) :
    Y.subscheme K F₁ F₂ hF₁ hF₂ ⟶ weightedProjScheme K Y.w :=
  weightedProjQuotientι K (Y.homogIdeal K F₁ F₂ hF₁ hF₂)

/-- `Y.subschemeι K F₁ F₂ hF₁ hF₂` is a closed immersion of schemes. -/
instance instIsClosedImmersionSubschemeι (K : Type u) [Field K]
    (Y : WeightedCompleteIntersectionThreefold) (F₁ F₂ : MvPolynomial (ULift.{u} (Fin 6)) K)
    (hF₁ : F₁.IsWeightedHomogeneous (fun i : ULift.{u} (Fin 6) ↦ Y.w i.down) Y.d1)
    (hF₂ : F₂.IsWeightedHomogeneous (fun i : ULift.{u} (Fin 6) ↦ Y.w i.down) Y.d2) :
    IsClosedImmersion (Y.subschemeι K F₁ F₂ hF₁ hF₂) :=
  instIsClosedImmersionWeightedProjQuotientι K (Y.homogIdeal K F₁ F₂ hF₁ hF₂)

/-- Canonical structure morphism $Y_{F_1, F_2} \to \mathrm{Spec}(K)$. -/
noncomputable def structureHom (K : Type u) [Field K]
    (Y : WeightedCompleteIntersectionThreefold) (F₁ F₂ : MvPolynomial (ULift.{u} (Fin 6)) K)
    (hF₁ : F₁.IsWeightedHomogeneous (fun i : ULift.{u} (Fin 6) ↦ Y.w i.down) Y.d1)
    (hF₂ : F₂.IsWeightedHomogeneous (fun i : ULift.{u} (Fin 6) ↦ Y.w i.down) Y.d2) :
    Y.subscheme K F₁ F₂ hF₁ hF₂ ⟶ Spec (.of K) :=
  Y.subschemeι K F₁ F₂ hF₁ hF₂ ≫ weightedProjSchemeHom K Y.w
end WeightedCompleteIntersectionThreefold

private lemma eval_wci_canonicalVolume {Y : WeightedCompleteIntersectionThreefold} {k : ℤ} {p : ℕ}
    {v : ℚ} (hk : Y.canonicalAmplitude = k) (hp : Y.weightProd = p)
    (hv : (k : ℚ) ^ 3 * ((Y.d1 : ℚ) * (Y.d2 : ℚ) / (p : ℚ)) = v) : Y.canonicalVolume = v := by
  rw [WeightedCompleteIntersectionThreefold.canonicalVolume_def, hk,
    WeightedCompleteIntersectionThreefold.ambientDegree_def, hp, hv]

private lemma eval_wci_koszul {Y : WeightedCompleteIntersectionThreefold} (hY : Y.IsWellFormed)
    {D : ℕ} {v : ℤ} (hD1 : D < Y.d1) (hD2 : D < Y.d2)
    (hcnt : (weightedMonomialCount (List.ofFn Y.w) D : ℤ) = v) : Y.koszulHilbertTwist D = v := by
  rw [Y.koszulHilbertTwist_eq_weightedMonomialCount hY]
  have h12 : ¬ Y.d1 + Y.d2 ≤ D := by omega
  simp only [not_le.mpr hD1, not_le.mpr hD2, h12, ↓reduceIte, sub_zero, add_zero, hcnt]

/-- Iano-Fletcher's general-type weighted complete intersection
$X_{6, 8} \subset \mathbb{P}(1, 1, 2, 2, 3, 4)$ ($k_X = 1$, $p_g = 2$, $K_X^3 = 1$). -/
def weightedCompleteIntersectionX68 : WeightedCompleteIntersectionThreefold :=
  ⟨![1, 1, 2, 2, 3, 4], 6, 8⟩

/-- $X_{6, 8} \subset \mathbb{P}(1, 1, 2, 2, 3, 4)$ is well-formed. -/
theorem isWellFormed_weightedCompleteIntersectionX68 :
    weightedCompleteIntersectionX68.IsWellFormed := by
  rw [WeightedCompleteIntersectionThreefold.isWellFormed_iff]; decide

/-- The canonical amplitude of $X_{6, 8} \subset \mathbb{P}(1, 1, 2, 2, 3, 4)$ is $1$. -/
@[simp, grind =] lemma weightedCompleteIntersectionX68_canonicalAmplitude :
    weightedCompleteIntersectionX68.canonicalAmplitude = 1 := by decide

/-- $X_{6, 8} \subset \mathbb{P}(1, 1, 2, 2, 3, 4)$ is of general type. -/
lemma weightedCompleteIntersectionX68_isGeneralType :
    weightedCompleteIntersectionX68.IsGeneralType := by
  rw [WeightedCompleteIntersectionThreefold.isGeneralType_iff]; decide

/-- The canonical volume of $X_{6, 8} \subset \mathbb{P}(1, 1, 2, 2, 3, 4)$ is $1$. -/
@[simp, grind =] lemma weightedCompleteIntersectionX68_canonicalVolume :
    weightedCompleteIntersectionX68.canonicalVolume = 1 :=
  eval_wci_canonicalVolume (p := 48) weightedCompleteIntersectionX68_canonicalAmplitude (by decide)
    (by change (1 : ℚ) ^ 3 * (6 * 8 / 48) = 1; norm_num)

/-- The geometric genus of $X_{6, 8} \subset \mathbb{P}(1, 1, 2, 2, 3, 4)$ is $2$. -/
@[simp, grind =] lemma weightedCompleteIntersectionX68_pg :
    weightedCompleteIntersectionX68.pg = 2 := by
  rw [WeightedCompleteIntersectionThreefold.pg_def,
    weightedCompleteIntersectionX68_canonicalAmplitude, Int.toNat_one,
    eval_wci_koszul isWellFormed_weightedCompleteIntersectionX68 (by decide) (by decide) rfl]
  rfl

/-- The degree-$2$ Koszul Hilbert count of $X_{6, 8} \subset \mathbb{P}(1, 1, 2, 2, 3, 4)$ is
$5$. -/
@[simp, grind =] lemma weightedCompleteIntersectionX68_koszulHilbertTwist_two :
    weightedCompleteIntersectionX68.koszulHilbertTwist 2 = 5 :=
  eval_wci_koszul isWellFormed_weightedCompleteIntersectionX68 (by decide) (by decide) rfl

/-- The degree-$3$ Koszul Hilbert count of $X_{6, 8} \subset \mathbb{P}(1, 1, 2, 2, 3, 4)$ is
$9$. -/
@[simp, grind =] lemma weightedCompleteIntersectionX68_koszulHilbertTwist_three :
    weightedCompleteIntersectionX68.koszulHilbertTwist 3 = 9 :=
  eval_wci_koszul isWellFormed_weightedCompleteIntersectionX68 (by decide) (by decide) rfl

/-- Fano weighted complete intersection $X_{4, 6} \subset \mathbb{P}(1, 1, 2, 2, 3, 3)$, with
$k_X = -2 < 0$ and $(-K_X)^3 = 16 / 3$. -/
def weightedCompleteIntersectionX46 : WeightedCompleteIntersectionThreefold :=
  ⟨![1, 1, 2, 2, 3, 3], 4, 6⟩

/-- $X_{4, 6} \subset \mathbb{P}(1, 1, 2, 2, 3, 3)$ is well-formed. -/
theorem isWellFormed_weightedCompleteIntersectionX46 :
    weightedCompleteIntersectionX46.IsWellFormed := by
  rw [WeightedCompleteIntersectionThreefold.isWellFormed_iff]; decide

/-- The canonical amplitude of $X_{4, 6} \subset \mathbb{P}(1, 1, 2, 2, 3, 3)$ is $-2$. -/
@[simp, grind =] lemma weightedCompleteIntersectionX46_canonicalAmplitude :
    weightedCompleteIntersectionX46.canonicalAmplitude = -2 := by decide

/-- $X_{4, 6} \subset \mathbb{P}(1, 1, 2, 2, 3, 3)$ is Fano. -/
lemma weightedCompleteIntersectionX46_isFano : weightedCompleteIntersectionX46.IsFano := by
  rw [WeightedCompleteIntersectionThreefold.isFano_iff]; decide

/-- $X_{4, 6} \subset \mathbb{P}(1, 1, 2, 2, 3, 3)$ is not of general type. -/
lemma not_isGeneralType_weightedCompleteIntersectionX46 :
    ¬ weightedCompleteIntersectionX46.IsGeneralType := by
  rw [WeightedCompleteIntersectionThreefold.isGeneralType_iff]; decide

/-- The canonical volume of $X_{4, 6} \subset \mathbb{P}(1, 1, 2, 2, 3, 3)$ is $-16 / 3$. -/
@[simp, grind =] lemma weightedCompleteIntersectionX46_canonicalVolume :
    weightedCompleteIntersectionX46.canonicalVolume = -16 / 3 :=
  eval_wci_canonicalVolume (p := 36) weightedCompleteIntersectionX46_canonicalAmplitude (by decide)
    (by change ((-2 : ℤ) : ℚ) ^ 3 * (4 * 6 / 36) = -16 / 3; norm_num)

/-- The anticanonical volume of $X_{4, 6} \subset \mathbb{P}(1, 1, 2, 2, 3, 3)$ is $16 / 3$. -/
@[grind =] lemma weightedCompleteIntersectionX46_anticanonicalVolume :
    weightedCompleteIntersectionX46.anticanonicalVolume = 16 / 3 := by
  rw [WeightedCompleteIntersectionThreefold.anticanonicalVolume_eq_neg_canonicalVolume,
    weightedCompleteIntersectionX46_canonicalVolume]; norm_num

/-- The geometric genus of $X_{4, 6} \subset \mathbb{P}(1, 1, 2, 2, 3, 3)$ is $0$. -/
@[simp, grind =] lemma weightedCompleteIntersectionX46_pg :
    weightedCompleteIntersectionX46.pg = 0 := by
  rw [WeightedCompleteIntersectionThreefold.pg_def,
    weightedCompleteIntersectionX46_canonicalAmplitude]; rfl

/-- Non-vacuity and non-tautology witnesses for weighted hypersurface predicates. -/
lemma exists_weightedHypersurface_witnesses :
    (∃ X : WeightedHypersurfaceThreefold, X.IsWellFormed) ∧
    (∃ X : WeightedHypersurfaceThreefold, ¬ X.IsWellFormed) ∧
    (∃ X : WeightedHypersurfaceThreefold, X.IsQuasiSmoothAtVertices) ∧
    (∃ X : WeightedHypersurfaceThreefold, ¬ X.IsQuasiSmoothAtVertices) ∧
    (∃ X : WeightedHypersurfaceThreefold, X.IsGeneralType) ∧
    (∃ X : WeightedHypersurfaceThreefold, ¬ X.IsGeneralType) ∧
    (∃ X : WeightedHypersurfaceThreefold, X.IsFano) ∧
    (∃ X : WeightedHypersurfaceThreefold, ¬ X.IsFano) :=
  ⟨⟨weightedHypersurfaceX10, isWellFormed_weightedHypersurfaceX10⟩,
   ⟨⟨![1, 2, 2, 2, 2], 10⟩, by rw [WeightedHypersurfaceThreefold.isWellFormed_iff]; decide⟩,
   ⟨weightedHypersurfaceX10, isQuasiSmoothAtVertices_weightedHypersurfaceX10⟩,
   ⟨weightedHypersurfaceX12, not_isQuasiSmoothAtVertices_weightedHypersurfaceX12⟩,
   ⟨weightedHypersurfaceX10, weightedHypersurfaceX10_isGeneralType⟩,
   ⟨weightedFanoHypersurfaceX6, by rw [WeightedHypersurfaceThreefold.isGeneralType_iff]; decide⟩,
   ⟨weightedFanoHypersurfaceX6, weightedFanoHypersurfaceX6_isFano⟩,
   ⟨weightedHypersurfaceX10, by rw [WeightedHypersurfaceThreefold.isFano_iff]; decide⟩⟩

/-- Non-vacuity and non-tautology witnesses for weighted complete intersection predicates. -/
lemma exists_weightedCompleteIntersection_witnesses :
    (∃ Y : WeightedCompleteIntersectionThreefold, Y.IsWellFormed) ∧
    (∃ Y : WeightedCompleteIntersectionThreefold, ¬ Y.IsWellFormed) ∧
    (∃ Y : WeightedCompleteIntersectionThreefold, Y.IsGeneralType) ∧
    (∃ Y : WeightedCompleteIntersectionThreefold, ¬ Y.IsGeneralType) ∧
    (∃ Y : WeightedCompleteIntersectionThreefold, Y.IsFano) ∧
    (∃ Y : WeightedCompleteIntersectionThreefold, ¬ Y.IsFano) :=
  ⟨⟨weightedCompleteIntersectionX68, isWellFormed_weightedCompleteIntersectionX68⟩,
   ⟨⟨![1, 2, 2, 2, 2, 2], 6, 8⟩, by
     rw [WeightedCompleteIntersectionThreefold.isWellFormed_iff]; decide⟩,
   ⟨weightedCompleteIntersectionX68, weightedCompleteIntersectionX68_isGeneralType⟩,
   ⟨weightedCompleteIntersectionX46, not_isGeneralType_weightedCompleteIntersectionX46⟩,
   ⟨weightedCompleteIntersectionX46, weightedCompleteIntersectionX46_isFano⟩,
   ⟨weightedCompleteIntersectionX68, by
     rw [WeightedCompleteIntersectionThreefold.isFano_iff]; decide⟩⟩

/-- Distinguishing well-formedness witnesses for codimension-$2$ complete intersections:
$X_{4, 5} \subset \mathbb{P}(1, 1, 1, 2, 2, 2)$ is well-formed (its $3$-subset $\{2, 2, 2\}$ has
$\gcd = 2 \mid 4$), whereas $X_{4, 5} \subset \mathbb{P}(1, 1, 2, 2, 2, 2)$ fails the $4$-subset
condition ($\gcd(2, 2, 2, 2) = 2 \nmid 5$) and $X_{5, 7} \subset \mathbb{P}(1, 1, 1, 2, 2, 2)$
fails the $3$-subset condition ($2 \nmid 5$ and $2 \nmid 7$). -/
theorem weightedCompleteIntersection_isWellFormed_examples :
    WeightedCompleteIntersectionThreefold.IsWellFormed ⟨![1, 1, 1, 2, 2, 2], 4, 5⟩ ∧
    ¬ WeightedCompleteIntersectionThreefold.IsWellFormed ⟨![1, 1, 2, 2, 2, 2], 4, 5⟩ ∧
    ¬ WeightedCompleteIntersectionThreefold.IsWellFormed ⟨![1, 1, 1, 2, 2, 2], 5, 7⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [WeightedCompleteIntersectionThreefold.isWellFormed_iff] <;> decide
end WeightedCompleteIntersections

end AlgebraicGeometry

end
