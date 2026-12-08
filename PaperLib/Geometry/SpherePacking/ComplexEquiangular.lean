module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import PaperLib.LinearAlgebra.Projectivization.ChordalMetric

import Mathlib.Algebra.Order.Chebyshev

/-!
# Complex Equiangular Lines, Welch–Gerzon Bounds, Projective `2`-Designs, and Zauner's Conjecture

Scale-invariant Fubini–Study cosine, chordal distance, and geodesic distance on complex projective
spaces `ℙ ℂ E`; complex equiangular line families (`Projectivization.IsEquiangularWith`,
`Projectivization.IsEquiangular`) and unit-vector configurations
(`Projectivization.IsComplexEquiangularConfiguration`); the first and second Welch bounds;
Gerzon's `N ≤ n^2` bound, the forced overlap `α = 1 / √(n + 1)` at `N = n^2`, and `N = n^2 + 1`
nonexistence; complex projective `1`- and `2`-designs and the characterization of `n^2`-element
equiangular families as equidistant projective `2`-designs; and Zauner's conjecture
(`Projectivization.ZaunerConjectureFor`, `Projectivization.ZaunerConjecture`) with unconditional
realizations in dimensions `n = 1, 2, 3` (including the `9`-line Hesse SIC in `ℙ ℂ (ℂ^3)`).

## Main declarations

- **Fubini–Study geometry (`Projectivization`)**:
  - `Projectivization.fubiniStudyCos`, `Projectivization.fubiniStudyChordalDist`,
    `Projectivization.fubiniStudyDist`: scale-invariant overlap cosine, chordal distance, and
    geodesic distance on `ℙ ℂ E`.
- **Equiangular complex line families & Welch–Gerzon bounds (`Projectivization`)**:
  - `Projectivization.IsEquiangularWith`, `Projectivization.IsEquiangular`,
    `Projectivization.isEquiangular_iff_exists_fubiniStudyChordalDist_eq`,
    `Projectivization.isEquiangular_iff_exists_fubiniStudyDist_eq`,
    `Projectivization.IsComplexEquiangularConfiguration`.
  - `Projectivization.welch_first_bound`, `Projectivization.welch_second_bound`,
    `Projectivization.welch_first_bound_finset`, `Projectivization.welch_second_bound_finset`:
    first and second Welch bounds for unit-vector tuples and finite projective subsets.
  - `Projectivization.IsComplexEquiangularConfiguration.card_le_sq_of_lt_one`,
    `Projectivization.IsComplexEquiangularConfiguration.eq_one_div_add_one_of_lt_one`,
    `Projectivization.IsEquiangular.card_le_sq`,
    `Projectivization.IsEquiangularWith.eq_one_div_sqrt_add_one`,
    `Projectivization.not_exists_isEquiangular_of_sq_lt`,
    `Projectivization.not_exists_isEquiangular_card_sq_add_one`: Gerzon's `N ≤ n^2` upper bound,
    forced common cosine `1 / √(n + 1)` at `N = n^2`, and `n^2 + 1` sharpness counterexample.
- **Complex projective `1`- and `2`-designs (`Projectivization`)**:
  - `Projectivization.IsProjectiveOneDesign`, `Projectivization.IsProjectiveTwoDesign`,
    `Projectivization.IsComplexProjectiveOneDesign`,
    `Projectivization.IsComplexProjectiveTwoDesign`,
    `Projectivization.isEquiangular_and_isProjectiveTwoDesign_iff_card_eq_sq`,
    `Projectivization.IsComplexEquiangularConfiguration.isComplexProjectiveTwoDesign_iff`.
- **Zauner's conjecture & low-dimensional SIC realizations (`Projectivization`)**:
  - `Projectivization.ZaunerConjectureFor`, `Projectivization.zaunerConjectureFor_def`,
    `Projectivization.zaunerConjectureFor_iff`, `Projectivization.ZaunerConjecture`,
    `Projectivization.zaunerConjecture_def`, `Projectivization.zaunerConjecture_iff`,
    `Projectivization.zaunerConjectureFor_iff_exists_unitVectors`,
    `Projectivization.zaunerConjectureFor_iff_exists_isProjectiveTwoDesign`,
    `Projectivization.zaunerConjecture_iff_forall_exists_isProjectiveTwoDesign`.
  - `Projectivization.zaunerConfigOne`, `Projectivization.zaunerConfigTwo`,
    `Projectivization.hesseSicVec`, `Projectivization.zaunerConfigThree`,
    `Projectivization.hesseSicSet`, `Projectivization.zaunerConjectureFor_zero`,
    `Projectivization.zaunerConjectureFor_one`, `Projectivization.zaunerConjectureFor_two`,
    `Projectivization.zaunerConjectureFor_three`,
    `Projectivization.not_isProjectiveTwoDesign_singleton_of_two_le`.
-/

@[expose] public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

/-! ### 1. Fubini–Study Cosine, Chordal Distance, Geodesic Distance, and Unit Lifts -/

section FubiniStudyMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (p q : ℙ ℂ E)

/-- Scale-invariant Fubini–Study cosine `‖⟪x, y⟫_ℂ‖ / (‖x‖ * ‖y‖)` on `ℙ ℂ E`. -/
noncomputable def fubiniStudyCos : ℝ :=
  Projectivization.lift
    (fun x ↦ Projectivization.lift (fun y ↦ ‖inner ℂ x.1 y.1‖ / (‖x.1‖ * ‖y.1‖))
      (fun a b t ht ↦ by
        have ht0 : t ≠ 0 := by rintro rfl; exact a.2 (by simpa using ht)
        change ‖inner ℂ x.1 a.1‖ / (‖x.1‖ * ‖a.1‖) = _
        rw [ht, inner_smul_right, norm_mul, norm_smul, ← mul_assoc, mul_comm ‖x.1‖ ‖t‖,
          mul_assoc, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ht0)]) q)
    (fun a b t ht ↦ by
      have ht0 : t ≠ 0 := by rintro rfl; exact a.2 (by simpa using ht)
      induction q using Projectivization.ind with | h y hy =>
      simp only [Projectivization.lift_mk]; change ‖inner ℂ a.1 y‖ / (‖a.1‖ * ‖y‖) = _
      rw [ht, inner_smul_left, norm_mul, RCLike.norm_conj, norm_smul, mul_assoc,
        mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ht0)]) p

/-- Definitional unfolding of `Projectivization.fubiniStudyCos` on `Projectivization.mk`. -/
@[simp, grind =]
theorem fubiniStudyCos_mk (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    fubiniStudyCos (Projectivization.mk ℂ x hx) (Projectivization.mk ℂ y hy) =
      ‖inner ℂ x y‖ / (‖x‖ * ‖y‖) := rfl

/-- On unit vectors `‖x‖ = ‖y‖ = 1`, `fubiniStudyCos` equals `‖⟪x, y⟫_ℂ‖`. -/
theorem fubiniStudyCos_mk_of_norm_eq_one {x y : E} {hx₀ : x ≠ 0} {hy₀ : y ≠ 0}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    fubiniStudyCos (Projectivization.mk ℂ x hx₀) (Projectivization.mk ℂ y hy₀) =
      ‖inner ℂ x y‖ := by simp [hx, hy]

/-- `fubiniStudyCos p q` is nonnegative. -/
theorem fubiniStudyCos_nonneg : 0 ≤ fubiniStudyCos p q := by
  induction p using Projectivization.ind with | h x hx =>
  induction q using Projectivization.ind with | h y hy => rw [fubiniStudyCos_mk]; positivity

/-- `fubiniStudyCos p q ≤ 1` by Cauchy–Schwarz. -/
theorem fubiniStudyCos_le_one : fubiniStudyCos p q ≤ 1 := by
  induction p using Projectivization.ind with | h x hx =>
  induction q using Projectivization.ind with | h y hy =>
  exact (div_le_one (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))).mpr
    (norm_inner_le_norm x y)

/-- Symmetry of `Projectivization.fubiniStudyCos`. -/
theorem fubiniStudyCos_comm : fubiniStudyCos p q = fubiniStudyCos q p := by
  induction p using Projectivization.ind with | h x hx =>
  induction q using Projectivization.ind with | h y hy =>
  rw [fubiniStudyCos_mk, fubiniStudyCos_mk, ← inner_conj_symm x y, RCLike.norm_conj, mul_comm ‖x‖]

/-- Diagonal value `fubiniStudyCos p p = 1`. -/
@[simp, grind =]
theorem fubiniStudyCos_self : fubiniStudyCos p p = 1 := by
  induction p using Projectivization.ind with | h x hx =>
  rw [fubiniStudyCos_mk, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg x), sq,
    div_self (mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hx))]

/-- Two complex projective lines have `fubiniStudyCos p q = 1` iff `p = q`. -/
theorem fubiniStudyCos_eq_one_iff : fubiniStudyCos p q = 1 ↔ p = q := by
  induction p using Projectivization.ind with | h x hx =>
  induction q using Projectivization.ind with | h y hy =>
  rw [fubiniStudyCos_mk, Projectivization.mk_eq_mk_iff' ℂ x y hx hy,
    div_eq_one_iff_eq (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)).ne',
    norm_inner_eq_norm_iff hx hy]
  refine ⟨fun ⟨r, hr, h⟩ ↦ ⟨r⁻¹, by rw [h, smul_smul, inv_mul_cancel₀ hr, one_smul]⟩,
    fun ⟨a, h⟩ ↦ ?_⟩
  have ha : a ≠ 0 := by rintro rfl; exact hx (by simpa using h.symm)
  exact ⟨a⁻¹, inv_ne_zero ha, by rw [← h, smul_smul, inv_mul_cancel₀ ha, one_smul]⟩

/-- Strict upper bound `fubiniStudyCos p q < 1` iff `p ≠ q`. -/
theorem fubiniStudyCos_lt_one_iff : fubiniStudyCos p q < 1 ↔ p ≠ q :=
  ⟨fun h heq ↦ h.ne (heq ▸ fubiniStudyCos_self p), fun hne ↦
    lt_of_le_of_ne (fubiniStudyCos_le_one p q) (mt (fubiniStudyCos_eq_one_iff p q).mp hne)⟩

/-- Chordal Fubini–Study distance `√(1 - fubiniStudyCos p q ^ 2)` on `ℙ ℂ E`. -/
noncomputable def fubiniStudyChordalDist : ℝ := Real.sqrt (1 - fubiniStudyCos p q ^ 2)

/-- Geodesic Fubini–Study distance `arccos (fubiniStudyCos p q)` on `ℙ ℂ E`. -/
noncomputable def fubiniStudyDist : ℝ := Real.arccos (fubiniStudyCos p q)

/-- Definitional unfolding of `Projectivization.fubiniStudyChordalDist`. -/
theorem fubiniStudyChordalDist_def :
    fubiniStudyChordalDist p q = Real.sqrt (1 - fubiniStudyCos p q ^ 2) := rfl

/-- Definitional unfolding of `Projectivization.fubiniStudyDist`. -/
theorem fubiniStudyDist_def : fubiniStudyDist p q = Real.arccos (fubiniStudyCos p q) := rfl

/-- `fubiniStudyChordalDist p q` is nonnegative. -/
theorem fubiniStudyChordalDist_nonneg : 0 ≤ fubiniStudyChordalDist p q := Real.sqrt_nonneg _

/-- `fubiniStudyChordalDist p q ≤ 1`. -/
theorem fubiniStudyChordalDist_le_one : fubiniStudyChordalDist p q ≤ 1 :=
  Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (fubiniStudyCos p q)])

/-- `fubiniStudyDist p q` is nonnegative. -/
theorem fubiniStudyDist_nonneg : 0 ≤ fubiniStudyDist p q := Real.arccos_nonneg _

/-- `fubiniStudyDist p q ≤ π / 2`. -/
theorem fubiniStudyDist_le_pi_div_two : fubiniStudyDist p q ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (fubiniStudyCos_nonneg p q)

/-- Symmetry of `Projectivization.fubiniStudyChordalDist`. -/
theorem fubiniStudyChordalDist_comm : fubiniStudyChordalDist p q = fubiniStudyChordalDist q p := by
  simp only [fubiniStudyChordalDist_def, fubiniStudyCos_comm p q]

/-- Symmetry of `Projectivization.fubiniStudyDist`. -/
theorem fubiniStudyDist_comm : fubiniStudyDist p q = fubiniStudyDist q p := by
  simp only [fubiniStudyDist_def, fubiniStudyCos_comm p q]

/-- Diagonal value `fubiniStudyChordalDist p p = 0`. -/
@[simp, grind =]
theorem fubiniStudyChordalDist_self : fubiniStudyChordalDist p p = 0 := by
  simp [fubiniStudyChordalDist_def]

/-- Diagonal value `fubiniStudyDist p p = 0`. -/
@[simp, grind =]
theorem fubiniStudyDist_self : fubiniStudyDist p p = 0 := by simp [fubiniStudyDist_def]

/-- Squared chordal Fubini–Study distance identity `d_ch(p, q)^2 = 1 - cos_FS(p, q)^2`. -/
theorem fubiniStudyChordalDist_sq : fubiniStudyChordalDist p q ^ 2 = 1 - fubiniStudyCos p q ^ 2 :=
  Real.sq_sqrt (by nlinarith [fubiniStudyCos_nonneg p q, fubiniStudyCos_le_one p q])

/-- `fubiniStudyChordalDist p q = 0` iff `p = q`. -/
theorem fubiniStudyChordalDist_eq_zero_iff : fubiniStudyChordalDist p q = 0 ↔ p = q := by
  rw [← fubiniStudyCos_eq_one_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [fubiniStudyChordalDist_def, h]⟩
  have hsq := fubiniStudyChordalDist_sq p q; rw [h, zero_pow two_ne_zero] at hsq
  nlinarith [fubiniStudyCos_nonneg p q, fubiniStudyCos_le_one p q]

/-- For distinct lines `p ≠ q`, `fubiniStudyChordalDist p q ^ 2 ∈ Set.Ioc 0 1`. -/
theorem fubiniStudyChordalDist_sq_mem_Ioc_of_ne {p q : ℙ ℂ E} (hne : p ≠ q) :
    fubiniStudyChordalDist p q ^ 2 ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [fubiniStudyChordalDist_sq]
  have hlt := (fubiniStudyCos_lt_one_iff p q).mpr hne
  exact ⟨by nlinarith [fubiniStudyCos_nonneg p q], by nlinarith [sq_nonneg (fubiniStudyCos p q)]⟩

/-- `fubiniStudyDist p q = 0` iff `p = q`. -/
theorem fubiniStudyDist_eq_zero_iff : fubiniStudyDist p q = 0 ↔ p = q := by
  rw [← fubiniStudyCos_eq_one_iff, fubiniStudyDist_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.arccos_one]⟩
  have hcos := congrArg Real.cos h
  rwa [Real.cos_arccos (by linarith [fubiniStudyCos_nonneg p q]) (fubiniStudyCos_le_one p q),
    Real.cos_zero] at hcos

/-- `fubiniStudyChordalDist p q = sin (fubiniStudyDist p q)`. -/
theorem fubiniStudyChordalDist_eq_sin_fubiniStudyDist :
    fubiniStudyChordalDist p q = Real.sin (fubiniStudyDist p q) := by
  rw [fubiniStudyChordalDist_def, fubiniStudyDist_def, Real.sin_arccos]

/-- Unit-representative formula for `fubiniStudyChordalDist`. -/
theorem fubiniStudyChordalDist_mk_of_norm_eq_one {x y : E} {hx₀ : x ≠ 0} {hy₀ : y ≠ 0}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    fubiniStudyChordalDist (Projectivization.mk ℂ x hx₀) (Projectivization.mk ℂ y hy₀) =
      Real.sqrt (1 - ‖inner ℂ x y‖ ^ 2) := by
  rw [fubiniStudyChordalDist_def, fubiniStudyCos_mk_of_norm_eq_one hx hy]

/-- Unit-representative formula for `fubiniStudyDist`. -/
theorem fubiniStudyDist_mk_of_norm_eq_one {x y : E} {hx₀ : x ≠ 0} {hy₀ : y ≠ 0}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    fubiniStudyDist (Projectivization.mk ℂ x hx₀) (Projectivization.mk ℂ y hy₀) =
      Real.arccos ‖inner ℂ x y‖ := by
  rw [fubiniStudyDist_def, fubiniStudyCos_mk_of_norm_eq_one hx hy]

/-- Characterization of `fubiniStudyChordalDist p q = √(1 - c)` for `c ≤ 1`. -/
theorem fubiniStudyChordalDist_eq_sqrt_sub_iff {c : ℝ} (hc1 : c ≤ 1) :
    fubiniStudyChordalDist p q = Real.sqrt (1 - c) ↔ fubiniStudyCos p q ^ 2 = c := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [fubiniStudyChordalDist_def, h]⟩
  have hsq : fubiniStudyChordalDist p q ^ 2 = Real.sqrt (1 - c) ^ 2 := by rw [h]
  rw [fubiniStudyChordalDist_sq, Real.sq_sqrt (by linarith)] at hsq; linarith

/-- Characterization of `fubiniStudyDist p q = arccos √c` for `0 ≤ c ≤ 1`. -/
theorem fubiniStudyDist_eq_arccos_sqrt_iff {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    fubiniStudyDist p q = Real.arccos (Real.sqrt c) ↔ fubiniStudyCos p q ^ 2 = c := by
  have h0 := fubiniStudyCos_nonneg p q; have h1 := fubiniStudyCos_le_one p q
  have hs0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [fubiniStudyDist_def, show fubiniStudyCos p q = Real.sqrt c by
      nlinarith [Real.sq_sqrt hc0]]⟩
  have hcos := congrArg Real.cos h
  rw [fubiniStudyDist_def, Real.cos_arccos (by linarith) h1,
    Real.cos_arccos (by linarith) (Real.sqrt_le_one.mpr hc1)] at hcos; rw [hcos, Real.sq_sqrt hc0]

/-- `fubiniStudyCos p q` equals `‖⟪p.unitRep, q.unitRep⟫_ℂ‖`. -/
theorem fubiniStudyCos_eq_norm_inner_unitRep (p q : ℙ ℂ E) :
    fubiniStudyCos p q = ‖inner ℂ p.unitRep q.unitRep‖ := by
  conv_lhs => rw [← p.mk_unitRep, ← q.mk_unitRep]
  exact fubiniStudyCos_mk_of_norm_eq_one p.norm_unitRep q.norm_unitRep

end FubiniStudyMetric

/-! ### 2. Equiangular Line Families and Unit-Vector Configurations -/

section EquiangularConfigurations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A finite set of complex projective lines `S : Finset (ℙ ℂ E)` is *equiangular with cosine `α`*
if `fubiniStudyCos p q = α` for all distinct `p, q ∈ S`. -/
def IsEquiangularWith (α : ℝ) (S : Finset (ℙ ℂ E)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → fubiniStudyCos p q = α

/-- Definitional equality for `Projectivization.IsEquiangularWith`. -/
theorem isEquiangularWith_def (α : ℝ) (S : Finset (ℙ ℂ E)) :
    IsEquiangularWith α S = ∀ p ∈ S, ∀ q ∈ S, p ≠ q → fubiniStudyCos p q = α := rfl

/-- Equivalence characterization of `Projectivization.IsEquiangularWith`. -/
@[simp, grind =]
theorem isEquiangularWith_iff {α : ℝ} {S : Finset (ℙ ℂ E)} :
    IsEquiangularWith α S ↔ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → fubiniStudyCos p q = α := Iff.rfl

/-- A finite set of complex projective lines `S : Finset (ℙ ℂ E)` is *equiangular* if all distinct
pairs in `S` have a common Fubini–Study cosine. -/
def IsEquiangular (S : Finset (ℙ ℂ E)) : Prop :=
  ∃ α : ℝ, IsEquiangularWith α S

/-- Definitional equality for `Projectivization.IsEquiangular`. -/
theorem isEquiangular_def (S : Finset (ℙ ℂ E)) :
    IsEquiangular S = ∃ α : ℝ, IsEquiangularWith α S := rfl

/-- Equivalence characterization of `Projectivization.IsEquiangular`. -/
@[simp, grind =]
theorem isEquiangular_iff {S : Finset (ℙ ℂ E)} :
    IsEquiangular S ↔ ∃ α : ℝ, IsEquiangularWith α S := Iff.rfl

/-- The empty family of projective lines is equiangular. -/
theorem isEquiangular_empty : IsEquiangular (∅ : Finset (ℙ ℂ E)) := ⟨0, by simp⟩

/-- Every singleton in `ℙ ℂ E` is equiangular. -/
theorem isEquiangular_singleton (p : ℙ ℂ E) : IsEquiangular ({p} : Finset (ℙ ℂ E)) :=
  ⟨0, fun x hx y hy hne ↦ False.elim (hne (by simp_all))⟩

/-- Every pair `{p, q}` in `ℙ ℂ E` is equiangular with cosine `fubiniStudyCos p q`. -/
theorem isEquiangular_pair [DecidableEq (ℙ ℂ E)] (p q : ℙ ℂ E) :
    IsEquiangular ({p, q} : Finset (ℙ ℂ E)) := by
  refine ⟨fubiniStudyCos p q, fun x hx y hy hxy ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact False.elim (hxy rfl)
  · rfl
  · exact fubiniStudyCos_comm x y
  · exact False.elim (hxy rfl)

/-- Subsets of an `α`-equiangular family remain `α`-equiangular. -/
theorem IsEquiangularWith.subset {α : ℝ} {S T : Finset (ℙ ℂ E)} (hS : IsEquiangularWith α S)
    (hTS : T ⊆ S) : IsEquiangularWith α T :=
  fun p hp q hq hne ↦ hS p (hTS hp) q (hTS hq) hne

/-- Subsets of an equiangular family remain equiangular. -/
theorem IsEquiangular.subset {S T : Finset (ℙ ℂ E)} (hS : IsEquiangular S) (hTS : T ⊆ S) :
    IsEquiangular T :=
  let ⟨α, hα⟩ := hS; ⟨α, hα.subset hTS⟩

/-- When `1 < S.card`, the common cosine `α` of `IsEquiangularWith α S` satisfies `0 ≤ α < 1`. -/
theorem IsEquiangularWith.mem_Ico_of_one_lt_card {α : ℝ} {S : Finset (ℙ ℂ E)}
    (hS : IsEquiangularWith α S) (hcard : 1 < S.card) : α ∈ Set.Ico (0 : ℝ) 1 := by
  obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp hcard
  rw [← hS p hp q hq hne]
  exact ⟨fubiniStudyCos_nonneg p q, (fubiniStudyCos_lt_one_iff p q).mpr hne⟩

/-- A finite subset `S : Finset (ℙ ℂ E)` is equiangular iff all distinct pairs lie at a common
chordal Fubini–Study distance (i.e., `S` is a chordal metric simplex). -/
theorem isEquiangular_iff_exists_fubiniStudyChordalDist_eq {S : Finset (ℙ ℂ E)} :
    IsEquiangular S ↔
      ∃ d : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → fubiniStudyChordalDist p q = d := by
  refine ⟨fun ⟨α, hα⟩ ↦ ⟨Real.sqrt (1 - α ^ 2), fun p hp q hq hne ↦ by
      rw [fubiniStudyChordalDist_def, hα p hp q hq hne]⟩, fun ⟨d, hd⟩ ↦ ?_⟩
  by_cases hcard : 1 < S.card
  · obtain ⟨p₀, hp₀, q₀, hq₀, hne₀⟩ := Finset.one_lt_card.mp hcard
    refine ⟨fubiniStudyCos p₀ q₀, fun p hp q hq hne ↦ ?_⟩
    have hsq1 : fubiniStudyChordalDist p q ^ 2 = fubiniStudyChordalDist p₀ q₀ ^ 2 := by
      rw [hd p hp q hq hne, hd p₀ hp₀ q₀ hq₀ hne₀]
    rw [fubiniStudyChordalDist_sq, fubiniStudyChordalDist_sq] at hsq1
    nlinarith [fubiniStudyCos_nonneg p q, fubiniStudyCos_nonneg p₀ q₀]
  · refine ⟨0, fun p hp q hq hne ↦ False.elim (hcard (Finset.one_lt_card.mpr ⟨p, hp, q, hq, hne⟩))⟩

/-- A finite subset `S : Finset (ℙ ℂ E)` is equiangular iff all distinct pairs lie at a common
geodesic Fubini–Study distance (i.e., `S` is a geodesic Fubini–Study simplex). -/
theorem isEquiangular_iff_exists_fubiniStudyDist_eq {S : Finset (ℙ ℂ E)} :
    IsEquiangular S ↔
      ∃ θ : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → fubiniStudyDist p q = θ := by
  refine ⟨fun ⟨α, hα⟩ ↦ ⟨Real.arccos α, fun p hp q hq hne ↦ by
      rw [fubiniStudyDist_def, hα p hp q hq hne]⟩, fun ⟨θ, hθ⟩ ↦ ?_⟩
  by_cases hcard : 1 < S.card
  · obtain ⟨p₀, hp₀, q₀, hq₀, hne₀⟩ := Finset.one_lt_card.mp hcard
    refine ⟨fubiniStudyCos p₀ q₀, fun p hp q hq hne ↦ ?_⟩
    have hcos := congrArg Real.cos ((hθ p hp q hq hne).trans (hθ p₀ hp₀ q₀ hq₀ hne₀).symm)
    rwa [fubiniStudyDist_def, fubiniStudyDist_def,
      Real.cos_arccos (by linarith [fubiniStudyCos_nonneg p q]) (fubiniStudyCos_le_one p q),
      Real.cos_arccos (by linarith [fubiniStudyCos_nonneg p₀ q₀]) (fubiniStudyCos_le_one p₀ q₀)]
      at hcos
  · refine ⟨0, fun p hp q hq hne ↦ False.elim (hcard (Finset.one_lt_card.mpr ⟨p, hp, q, hq, hne⟩))⟩

/-- A configuration of `m` unit vectors `x₁, …, xₘ ∈ ℂⁿ` with constant off-diagonal squared inner
product `‖⟪xᵢ, xⱼ⟫_ℂ‖^2 = c` for all `i ≠ j`. -/
def IsComplexEquiangularConfiguration (n m : ℕ) (c : ℝ)
    (x : Fin m → EuclideanSpace ℂ (Fin n)) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → ‖inner ℂ (x i) (x j)‖ ^ 2 = c

/-- Definitional equality for `Projectivization.IsComplexEquiangularConfiguration`. -/
theorem isComplexEquiangularConfiguration_def (n m : ℕ) (c : ℝ)
    (x : Fin m → EuclideanSpace ℂ (Fin n)) :
    IsComplexEquiangularConfiguration n m c x =
      ((∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → ‖inner ℂ (x i) (x j)‖ ^ 2 = c) := rfl

/-- Equivalence characterization of `Projectivization.IsComplexEquiangularConfiguration`. -/
@[simp, grind =]
theorem isComplexEquiangularConfiguration_iff (n m : ℕ) (c : ℝ)
    (x : Fin m → EuclideanSpace ℂ (Fin n)) :
    IsComplexEquiangularConfiguration n m c x ↔
      (∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → ‖inner ℂ (x i) (x j)‖ ^ 2 = c := Iff.rfl

private lemma sum_const_diag_offDiag {m : ℕ} (a b : ℝ) {f : Fin m → Fin m → ℝ}
    (hdiag : ∀ i, f i i = a) (hoff : ∀ i j, i ≠ j → f i j = b) :
    (∑ i : Fin m, ∑ j : Fin m, f i j) = (m : ℝ) * a + (m : ℝ) * ((m : ℝ) - 1) * b := by
  have hrow : ∀ i : Fin m, (∑ j : Fin m, f i j) = a + ((m : ℝ) - 1) * b := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i,
      Finset.sum_congr rfl fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rcases m with _ | m; · exact Fin.elim0 i
    push_cast; ring
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

namespace IsComplexEquiangularConfiguration

variable {n m : ℕ} {c : ℝ} {x : Fin m → EuclideanSpace ℂ (Fin n)}

/-- Every vector in `IsComplexEquiangularConfiguration` has unit norm. -/
theorem norm_eq_one (hx : IsComplexEquiangularConfiguration n m c x) (i : Fin m) :
    ‖x i‖ = 1 := hx.1 i

/-- Distinct vectors in `IsComplexEquiangularConfiguration` have squared inner product `c`. -/
theorem norm_inner_sq_eq_of_ne (hx : IsComplexEquiangularConfiguration n m c x) {i j : Fin m}
    (hij : i ≠ j) : ‖inner ℂ (x i) (x j)‖ ^ 2 = c := hx.2 i j hij

/-- When `1 < m`, the parameter `c` is nonnegative. -/
theorem c_nonneg_of_one_lt (hx : IsComplexEquiangularConfiguration n m c x) (hm : 1 < m) :
    0 ≤ c := by
  rw [← hx.norm_inner_sq_eq_of_ne (show (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ by
    simp [Fin.ext_iff])]; positivity

/-- When `c < 1`, `IsComplexEquiangularConfiguration` spans pairwise distinct lines in
`ℙ ℂ (EuclideanSpace ℂ (Fin n))`. -/
theorem projective_injective_of_lt_one (hx : IsComplexEquiangularConfiguration n m c x)
    (hc : c < 1) : Function.Injective (fun i ↦
      Projectivization.mk ℂ (x i) (norm_ne_zero_iff.mp (hx.norm_eq_one i ▸ one_ne_zero))) := by
  intro i j hij; by_contra hne
  have hcos := (fubiniStudyCos_eq_one_iff _ _).mpr hij
  rw [fubiniStudyCos_mk_of_norm_eq_one (hx.norm_eq_one i) (hx.norm_eq_one j)] at hcos
  have : ‖inner ℂ (x i) (x j)‖ ^ 2 = 1 := by rw [hcos, one_pow]
  linarith [hx.norm_inner_sq_eq_of_ne hne]

/-- For unit vectors and `c ≤ 1`, equiangularity is equivalent to constant chordal Fubini–Study
distance `√(1 - c)` on `ℙ ℂ (EuclideanSpace ℂ (Fin n))`. -/
theorem iff_fubiniStudyChordalDist_eq (hnorm : ∀ i, ‖x i‖ = 1) (hc1 : c ≤ 1) :
    IsComplexEquiangularConfiguration n m c x ↔
      ∀ i j, i ≠ j →
        fubiniStudyChordalDist
          (Projectivization.mk ℂ (x i) (norm_ne_zero_iff.mp (hnorm i ▸ one_ne_zero)))
          (Projectivization.mk ℂ (x j) (norm_ne_zero_iff.mp (hnorm j ▸ one_ne_zero))) =
          Real.sqrt (1 - c) := by
  rw [isComplexEquiangularConfiguration_iff, and_iff_right hnorm]
  exact forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ by
    rw [fubiniStudyChordalDist_eq_sqrt_sub_iff _ _ hc1,
      fubiniStudyCos_mk_of_norm_eq_one (hnorm i) (hnorm j)]

/-- For unit vectors and `0 ≤ c ≤ 1`, equiangularity is equivalent to constant geodesic
Fubini–Study distance `arccos √c` on `ℙ ℂ (EuclideanSpace ℂ (Fin n))`. -/
theorem iff_fubiniStudyDist_eq (hnorm : ∀ i, ‖x i‖ = 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsComplexEquiangularConfiguration n m c x ↔
      ∀ i j, i ≠ j →
        fubiniStudyDist
          (Projectivization.mk ℂ (x i) (norm_ne_zero_iff.mp (hnorm i ▸ one_ne_zero)))
          (Projectivization.mk ℂ (x j) (norm_ne_zero_iff.mp (hnorm j ▸ one_ne_zero))) =
          Real.arccos (Real.sqrt c) := by
  rw [isComplexEquiangularConfiguration_iff, and_iff_right hnorm]
  exact forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ by
    rw [fubiniStudyDist_eq_arccos_sqrt_iff _ _ hc0 hc1,
      fubiniStudyCos_mk_of_norm_eq_one (hnorm i) (hnorm j)]

/-- Sum of `‖⟪xᵢ, xⱼ⟫_ℂ‖^2` over `Fin m × Fin m` for an equiangular configuration. -/
theorem sum_norm_inner_sq (hx : IsComplexEquiangularConfiguration n m c x) :
    (∑ i : Fin m, ∑ j : Fin m, ‖inner ℂ (x i) (x j)‖ ^ 2) =
      (m : ℝ) + (m : ℝ) * ((m : ℝ) - 1) * c := by
  simpa using sum_const_diag_offDiag 1 c (f := fun i j ↦ ‖inner ℂ (x i) (x j)‖ ^ 2)
    (fun i ↦ by simp [hx.norm_eq_one i]) (fun _ _ hij ↦ hx.norm_inner_sq_eq_of_ne hij)

/-- Sum of `‖⟪xᵢ, xⱼ⟫_ℂ‖^4` over `Fin m × Fin m` for an equiangular configuration. -/
theorem sum_norm_inner_pow_four (hx : IsComplexEquiangularConfiguration n m c x) :
    (∑ i : Fin m, ∑ j : Fin m, ‖inner ℂ (x i) (x j)‖ ^ 4) =
      (m : ℝ) + (m : ℝ) * ((m : ℝ) - 1) * c ^ 2 := by
  simpa using sum_const_diag_offDiag 1 (c ^ 2) (f := fun i j ↦ ‖inner ℂ (x i) (x j)‖ ^ 4)
    (fun i ↦ by simp [hx.norm_eq_one i])
    (fun _ _ hij ↦ by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hx.norm_inner_sq_eq_of_ne hij])

/-- The finite set of projective lines spanned by a unit-vector equiangular configuration. -/
noncomputable def lineFinset (hx : IsComplexEquiangularConfiguration n m c x) :
    Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n))) :=
  by classical exact Finset.univ.image fun i ↦
    Projectivization.mk ℂ (x i) (norm_ne_zero_iff.mp (hx.norm_eq_one i ▸ one_ne_zero))

/-- When `c < 1`, `hx.lineFinset` has cardinality `m`. -/
theorem card_lineFinset_of_lt_one (hx : IsComplexEquiangularConfiguration n m c x) (hc : c < 1) :
    hx.lineFinset.card = m := by
  classical
  rw [lineFinset, Finset.card_image_of_injective _ (hx.projective_injective_of_lt_one hc),
    Finset.card_univ, Fintype.card_fin]

/-- When `0 ≤ c < 1`, `hx.lineFinset` is `√c`-equiangular in `ℙ ℂ (EuclideanSpace ℂ (Fin n))`. -/
theorem isEquiangularWith_lineFinset (hx : IsComplexEquiangularConfiguration n m c x)
    (hc0 : 0 ≤ c) : IsEquiangularWith (Real.sqrt c) hx.lineFinset := by
  classical
  intro p hp q hq hne
  rcases Finset.mem_image.mp hp with ⟨i, -, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨j, -, rfl⟩
  have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
  rw [fubiniStudyCos_mk_of_norm_eq_one (hx.norm_eq_one i) (hx.norm_eq_one j)]
  have hsq := hx.norm_inner_sq_eq_of_ne hij
  nlinarith [Real.sq_sqrt hc0, Real.sqrt_nonneg c, norm_nonneg (inner ℂ (x i) (x j))]

/-- When `c < 1`, `hx.lineFinset` is equiangular in `ℙ ℂ (EuclideanSpace ℂ (Fin n))`. -/
theorem isEquiangular_lineFinset_of_lt_one (hx : IsComplexEquiangularConfiguration n m c x)
    (hc : c < 1) : IsEquiangular hx.lineFinset := by
  rcases le_or_gt m 1 with hm1 | hm1
  · refine ⟨0, fun p hp q hq hne ↦ ?_⟩
    have hgt : 1 < hx.lineFinset.card := Finset.one_lt_card.mpr ⟨p, hp, q, hq, hne⟩
    rw [hx.card_lineFinset_of_lt_one hc] at hgt; omega
  · exact ⟨Real.sqrt c, hx.isEquiangularWith_lineFinset (hx.c_nonneg_of_one_lt hm1)⟩

end IsComplexEquiangularConfiguration

end EquiangularConfigurations

/-! ### 3. Welch Bounds, Gerzon's `N ≤ n^2` Bound, Forced Angle, and `n^2 + 1` Sharpness -/

section WelchAndGerzonBounds

variable {n m : ℕ} {c : ℝ}

private lemma complex_star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]

private lemma norm_sum_sq_eq_re {κ : Type*} [Fintype κ] (f : κ → ℂ) :
    ‖∑ a : κ, f a‖ ^ 2 = (∑ a : κ, ∑ b : κ, star (f a) * f b).re := by
  rw [← Complex.ofReal_re (‖∑ a : κ, f a‖ ^ 2), ← complex_star_mul_self, star_sum, Finset.sum_mul]
  exact congrArg Complex.re (Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _)

private lemma euclideanSpace_inner_eq_sum (x y : EuclideanSpace ℂ (Fin n)) :
    inner ℂ x y = ∑ a : Fin n, star (x a) * y a := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.inner_apply, ← Complex.star_def, mul_comm]

private lemma sum_norm_inner_sq_eq_sum_coord_corr {ι : Type*} [Fintype ι] (v : Fin m → ι → ℂ) :
    (∑ i : Fin m, ∑ j : Fin m, ‖∑ a : ι, star (v i a) * v j a‖ ^ 2) =
      ∑ a : ι, ∑ b : ι, ‖∑ i : Fin m, star (v i a) * v i b‖ ^ 2 := by
  simp only [norm_sum_sq_eq_re, ← Complex.re_sum, star_mul', star_star]
  refine congrArg Complex.re ?_
  have s1 : ∀ i : Fin m, (∑ j : Fin m, ∑ a : ι, ∑ b : ι,
      v i a * star (v j a) * (star (v i b) * v j b)) =
        ∑ a : ι, ∑ j : Fin m, ∑ b : ι, v i a * star (v j a) * (star (v i b) * v j b) :=
    fun _ ↦ Finset.sum_comm
  simp only [s1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [show ∀ i : Fin m, (∑ j : Fin m, ∑ b : ι,
      v i a * star (v j a) * (star (v i b) * v j b)) =
        ∑ b : ι, ∑ j : Fin m, v i a * star (v j a) * (star (v i b) * v j b)
    from fun _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **First Welch bound**: for any `m` unit vectors in `ℂⁿ` (`0 < n`),
`m^2 / n ≤ ∑ᵢ ∑ⱼ ‖⟪xᵢ, xⱼ⟫_ℂ‖^2`. -/
theorem welch_first_bound (hn : 0 < n) {x : Fin m → EuclideanSpace ℂ (Fin n)}
    (hx : ∀ i, ‖x i‖ = 1) :
    (m : ℝ) ^ 2 / (n : ℝ) ≤ ∑ i : Fin m, ∑ j : Fin m, ‖inner ℂ (x i) (x j)‖ ^ 2 := by
  simp only [euclideanSpace_inner_eq_sum]
  rw [sum_norm_inner_sq_eq_sum_coord_corr (fun i a ↦ x i a)]
  have hdiag : ∀ a : Fin n, (∑ i : Fin m, ‖x i a‖ ^ 2) ^ 2 ≤
      ∑ b : Fin n, ‖∑ i : Fin m, star (x i a) * x i b‖ ^ 2 := fun a ↦ by
    have hre := Complex.abs_re_le_norm (∑ i : Fin m, star (x i a) * x i a)
    have hnn : 0 ≤ ∑ i : Fin m, ‖x i a‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Complex.re_sum, Finset.sum_congr rfl fun _ _ ↦ by
      rw [complex_star_mul_self, Complex.ofReal_re], abs_of_nonneg hnn] at hre
    exact (by nlinarith : (∑ i : Fin m, ‖x i a‖ ^ 2) ^ 2 ≤
        ‖∑ i : Fin m, star (x i a) * x i a‖ ^ 2).trans
      (Finset.single_le_sum (f := fun b : Fin n ↦ ‖∑ i : Fin m, star (x i a) * x i b‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a))
  have hcs : (m : ℝ) ^ 2 ≤ (n : ℝ) * ∑ a : Fin n, (∑ i : Fin m, ‖x i a‖ ^ 2) ^ 2 := by
    have hsum : (∑ a : Fin n, ∑ i : Fin m, ‖x i a‖ ^ 2) = m := by
      rw [Finset.sum_comm]; simp only [← EuclideanSpace.norm_sq_eq, hx, one_pow, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← hsum]; simpa [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a : Fin n ↦ ∑ i : Fin m, ‖x i a‖ ^ 2)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn_pos, mul_comm]
  exact hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hdiag a) hn_pos.le)

private lemma two_mul_sq_sum_le_weighted_sum_sq (w : Fin n → Fin n → ℝ) :
    2 * (∑ a : Fin n, ∑ b : Fin n, w a b) ^ 2 ≤
      (n : ℝ) * ((n : ℝ) + 1) *
        ∑ a : Fin n, ∑ b : Fin n, (if a = b then (1 : ℝ) else 2) * w a b ^ 2 := by
  let S : ℝ := ∑ a : Fin n, ∑ b : Fin n, w a b; let N : ℝ := (n : ℝ) * ((n : ℝ) + 1)
  let α : Fin n → Fin n → ℝ := fun a b ↦ if a = b then 1 else 2
  let β : Fin n → Fin n → ℝ := fun a b ↦ if a = b then 2 else 1
  have hnn : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, α a b * (N * w a b - β a b * S) ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (by by_cases h : a = b <;> simp [α, h]) (sq_nonneg _)
  simp only [show ∀ a b : Fin n, α a b * (N * w a b - β a b * S) ^ 2 =
      N ^ 2 * (α a b * w a b ^ 2) - 4 * N * S * w a b + 2 * S ^ 2 * β a b from fun a b ↦ by
        by_cases h : a = b <;> simp only [α, β, h, ↓reduceIte] <;> ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hnn
  have hsumβ : (∑ a : Fin n, ∑ b : Fin n, β a b) = N := by
    rw [sum_const_diag_offDiag 2 1 (f := β) (fun _ ↦ by simp [β]) (fun _ _ h ↦ by simp [β, h])]
    dsimp [N]; ring
  change 0 ≤ N ^ 2 * (∑ a : Fin n, ∑ b : Fin n, α a b * w a b ^ 2) - 4 * N * S * S +
      2 * S ^ 2 * (∑ a : Fin n, ∑ b : Fin n, β a b) at hnn
  rw [hsumβ] at hnn; rcases eq_or_ne n 0 with rfl | hn0; · simp
  have : 0 < N := by dsimp [N]; positivity
  nlinarith

private lemma pair_corr_row_bound (x : Fin m → EuclideanSpace ℂ (Fin n)) (p : Fin n × Fin n) :
    (if p.1 = p.2 then (1 : ℝ) else 2) * (∑ i : Fin m, ‖x i p.1‖ ^ 2 * ‖x i p.2‖ ^ 2) ^ 2 ≤
      ∑ q : Fin n × Fin n,
        ‖∑ i : Fin m, star (x i p.1 * x i p.2) * (x i q.1 * x i q.2)‖ ^ 2 := by
  have hcorr : ∀ q : Fin n × Fin n, (q = p ∨ q = p.swap) →
      (∑ i : Fin m, ‖x i p.1‖ ^ 2 * ‖x i p.2‖ ^ 2) ^ 2 ≤
        ‖∑ i : Fin m, star (x i p.1 * x i p.2) * (x i q.1 * x i q.2)‖ ^ 2 := fun q hq ↦ by
    have hre := Complex.abs_re_le_norm
      (∑ i : Fin m, star (x i p.1 * x i p.2) * (x i q.1 * x i q.2))
    have hnn : 0 ≤ ∑ i : Fin m, ‖x i p.1‖ ^ 2 * ‖x i p.2‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [Complex.re_sum, Finset.sum_congr rfl fun i _ ↦ by
        rw [show star (x i p.1 * x i p.2) * (x i q.1 * x i q.2) =
              (star (x i p.1) * x i p.1) * (star (x i p.2) * x i p.2) by
            rcases hq with rfl | rfl <;>
              simp only [Prod.fst_swap, Prod.snd_swap, star_mul'] <;> ring,
          complex_star_mul_self, complex_star_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re],
      abs_of_nonneg hnn] at hre; nlinarith
  by_cases hp : p.1 = p.2
  · simp only [hp, ↓reduceIte, one_mul]
    have hle := Finset.single_le_sum (f := fun q : Fin n × Fin n ↦
        ‖∑ i : Fin m, star (x i p.1 * x i p.2) * (x i q.1 * x i q.2)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
    have h1 := hcorr p (Or.inl rfl); simp only [hp] at h1 hle; exact h1.trans hle
  · simp only [hp, ↓reduceIte]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({p, p.swap}))
      (f := fun q : Fin n × Fin n ↦
        ‖∑ i : Fin m, star (x i p.1 * x i p.2) * (x i q.1 * x i q.2)‖ ^ 2) (fun _ _ _ ↦ sq_nonneg _)
    rw [Finset.sum_pair (fun h ↦ hp (congrArg Prod.fst h))] at hle
    linarith [hcorr p (Or.inl rfl), hcorr p.swap (Or.inr rfl)]

/-- **Second Welch bound**: for any `m` unit vectors in `ℂⁿ` (`0 < n`),
`2 * m^2 / (n * (n + 1)) ≤ ∑ᵢ ∑ⱼ ‖⟪xᵢ, xⱼ⟫_ℂ‖^4`. -/
theorem welch_second_bound (hn : 0 < n) {x : Fin m → EuclideanSpace ℂ (Fin n)}
    (hx : ∀ i, ‖x i‖ = 1) :
    2 * (m : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) + 1)) ≤
      ∑ i : Fin m, ∑ j : Fin m, ‖inner ℂ (x i) (x j)‖ ^ 4 := by
  let v : Fin m → Fin n × Fin n → ℂ := fun i p ↦ x i p.1 * x i p.2
  simp only [show ∀ i j : Fin m, ‖inner ℂ (x i) (x j)‖ ^ 4 =
      ‖∑ p : Fin n × Fin n, star (v i p) * v j p‖ ^ 2 from fun i j ↦ by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← norm_pow]; congr 2
    rw [euclideanSpace_inner_eq_sum, sq, Finset.sum_mul]
    simp only [Finset.mul_sum, Fintype.sum_prod_type, v, star_mul']
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [sum_norm_inner_sq_eq_sum_coord_corr v]
  let w : Fin n → Fin n → ℝ := fun a b ↦ ∑ i : Fin m, ‖x i a‖ ^ 2 * ‖x i b‖ ^ 2
  have hsum_w : (∑ a : Fin n, ∑ b : Fin n, w a b) = m := by
    dsimp [w]; rw [Finset.sum_comm]
    simp only [show ∀ b : Fin n, (∑ a : Fin n, ∑ i : Fin m, ‖x i a‖ ^ 2 * ‖x i b‖ ^ 2) =
        ∑ i : Fin m, ∑ a : Fin n, ‖x i a‖ ^ 2 * ‖x i b‖ ^ 2 from fun _ ↦ Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [show ∀ i : Fin m, (∑ b : Fin n, ∑ a : Fin n, ‖x i a‖ ^ 2 * ‖x i b‖ ^ 2) = 1 from
        fun i ↦ by
          rw [Finset.sum_comm, ← Finset.sum_mul_sum, ← EuclideanSpace.norm_sq_eq, hx i]; ring,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hweighted := two_mul_sq_sum_le_weighted_sum_sq w; rw [hsum_w] at hweighted
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hN_pos : 0 < (n : ℝ) * ((n : ℝ) + 1) := by positivity
  rw [div_le_iff₀ hN_pos, mul_comm _ ((n : ℝ) * ((n : ℝ) + 1))]
  exact hweighted.trans (mul_le_mul_of_nonneg_left (by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ pair_corr_row_bound x (a, b))
    hN_pos.le)

private lemma sum_finset_fubiniStudyCos_pow (S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n))))
    (k : ℕ) (e : Fin S.card ≃ S) :
    (∑ p ∈ S, ∑ q ∈ S, fubiniStudyCos p q ^ k) =
      ∑ i : Fin S.card, ∑ j : Fin S.card, ‖inner ℂ (e i).1.unitRep (e j).1.unitRep‖ ^ k := by
  rw [← Finset.sum_attach S]
  refine (e.sum_comp (fun p : S ↦ ∑ q ∈ S, fubiniStudyCos p.1 q ^ k)).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_attach S]
  refine (e.sum_comp (fun q : S ↦ fubiniStudyCos (e i).1 q.1 ^ k)).symm.trans ?_
  exact Finset.sum_congr rfl fun j _ ↦ by rw [fubiniStudyCos_eq_norm_inner_unitRep]

/-- **First Welch bound on `ℙ ℂ (EuclideanSpace ℂ (Fin n))`**: for `0 < n` and any finite set `S`
of projective lines, `S.card^2 / n ≤ ∑_{p ∈ S} ∑_{q ∈ S} fubiniStudyCos p q ^ 2`. -/
theorem welch_first_bound_finset (hn : 0 < n) (S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n)))) :
    (S.card : ℝ) ^ 2 / (n : ℝ) ≤ ∑ p ∈ S, ∑ q ∈ S, fubiniStudyCos p q ^ 2 := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  rw [sum_finset_fubiniStudyCos_pow S 2 e]
  exact welch_first_bound hn (fun i ↦ (e i).1.norm_unitRep)

/-- **Second Welch bound on `ℙ ℂ (EuclideanSpace ℂ (Fin n))`**: for `0 < n` and any finite set `S`
of projective lines, `2 * S.card^2 / (n * (n + 1)) ≤ ∑_{p ∈ S} ∑_{q ∈ S} fubiniStudyCos p q ^ 4`. -/
theorem welch_second_bound_finset (hn : 0 < n) (S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n)))) :
    2 * (S.card : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) + 1)) ≤
      ∑ p ∈ S, ∑ q ∈ S, fubiniStudyCos p q ^ 4 := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  rw [sum_finset_fubiniStudyCos_pow S 4 e]
  exact welch_second_bound hn (fun i ↦ (e i).1.norm_unitRep)

namespace IsComplexEquiangularConfiguration

private lemma frob_sum_rankOne {x : Fin m → EuclideanSpace ℂ (Fin n)}
    (hx : IsComplexEquiangularConfiguration n m c x) (w : Fin m → ℂ) (j : Fin m) :
    ∑ a : Fin n, ∑ b : Fin n, (star (x j a) * x j b) *
        (∑ i : Fin m, w i • Matrix.of fun r s : Fin n ↦ x i r * star (x i s)) a b =
      (1 - (c : ℂ)) * w j + (c : ℂ) * ∑ i : Fin m, w i := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Matrix.of_apply]
  simp only [show ∀ a : Fin n, (∑ b : Fin n, ∑ i : Fin m,
      star (x j a) * x j b * (w i * (x i a * star (x i b)))) =
        ∑ i : Fin m, ∑ b : Fin n, star (x j a) * x j b * (w i * (x i a * star (x i b)))
    from fun _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [show ∀ i : Fin m,
      (∑ a : Fin n, ∑ b : Fin n, star (x j a) * x j b * (w i * (x i a * star (x i b)))) =
        w i * ((‖inner ℂ (x j) (x i)‖ ^ 2 : ℝ) : ℂ) from fun i ↦ by
    rw [← complex_star_mul_self, mul_comm (star _), euclideanSpace_inner_eq_sum, star_sum,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [star_mul', star_star]; ring]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    show ((‖inner ℂ (x j) (x j)‖ ^ 2 : ℝ) : ℂ) = 1 by simp [hx.norm_eq_one j], mul_one,
    Finset.sum_congr rfl fun i hi ↦ by
      rw [hx.norm_inner_sq_eq_of_ne (Finset.ne_of_mem_erase hi).symm],
    ← Finset.sum_mul, ← Finset.mul_sum,
    show ∑ i ∈ Finset.univ.erase j, w i = (∑ i : Fin m, w i) - w j by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; ring]; ring

private lemma linearIndependent_rankOneProjectors {x : Fin m → EuclideanSpace ℂ (Fin n)}
    (hc : c < 1) (hx : IsComplexEquiangularConfiguration n m c x) :
    LinearIndependent ℂ (fun i : Fin m ↦ Matrix.of fun a b : Fin n ↦ x i a * star (x i b)) := by
  rw [Fintype.linearIndependent_iff]; intro w hw
  rcases eq_or_ne m 0 with rfl | hm0; · exact fun i ↦ Fin.elim0 i
  have hpair : ∀ j : Fin m, (1 - (c : ℂ)) * w j + (c : ℂ) * ∑ i : Fin m, w i = 0 := fun j ↦ by
    rw [← hx.frob_sum_rankOne w j, hw]; simp
  have hsum : (1 + ((m : ℂ) - 1) * (c : ℂ)) * ∑ i : Fin m, w i = 0 := by
    have h := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ hpair j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h; linear_combination h
  have hpos : 0 < 1 + ((m : ℝ) - 1) * c := by
    rcases eq_or_ne m 1 with rfl | hm1; · norm_num
    have := hx.c_nonneg_of_one_lt (by omega)
    have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith
  have hsw : ∑ i : Fin m, w i = 0 :=
    (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast hpos.ne')
  intro j; have hj := hpair j; rw [hsw, mul_zero, add_zero] at hj
  exact (mul_eq_zero.mp hj).resolve_left (by exact_mod_cast (by linarith : (1 : ℝ) - c ≠ 0))

/-- **Gerzon's bound**: any complex equiangular configuration of `m` unit vectors in `ℂⁿ` with
parameter `c < 1` satisfies `m ≤ n ^ 2`. -/
theorem card_le_sq_of_lt_one {x : Fin m → EuclideanSpace ℂ (Fin n)} (hc : c < 1)
    (hx : IsComplexEquiangularConfiguration n m c x) : m ≤ n ^ 2 := by
  have hle := (hx.linearIndependent_rankOneProjectors hc).fintype_card_le_finrank
  rwa [Fintype.card_fin, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one,
    ← sq] at hle

/-- Any complex equiangular configuration of `n ^ 2` distinct lines (`c < 1`) in `ℂⁿ` (`2 ≤ n`) has
common off-diagonal squared inner product `c = 1 / (n + 1)`. -/
theorem eq_one_div_add_one_of_lt_one {x : Fin (n ^ 2) → EuclideanSpace ℂ (Fin n)}
    (hn : 2 ≤ n) (hc : c < 1) (hx : IsComplexEquiangularConfiguration n (n ^ 2) c x) :
    c = 1 / ((n : ℝ) + 1) := by
  let P : Fin (n ^ 2) → Matrix (Fin n) (Fin n) ℂ := fun i ↦ Matrix.of fun a b ↦ x i a * star (x i b)
  let B := basisOfLinearIndependentOfCardEqFinrank' P (hx.linearIndependent_rankOneProjectors hc)
    (by rw [Fintype.card_fin, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
      mul_one, sq])
  let w : Fin (n ^ 2) → ℂ := fun i ↦ B.repr (1 : Matrix (Fin n) (Fin n) ℂ) i
  have h1 : ∑ i : Fin (n ^ 2), w i • P i = 1 := by simpa [w, B] using B.sum_repr 1
  have hunit : ∀ i : Fin (n ^ 2), ∑ a : Fin n, ((‖x i a‖ ^ 2 : ℝ) : ℂ) = 1 := fun i ↦ by
    norm_cast; rw [← EuclideanSpace.norm_sq_eq, hx.norm_eq_one i, one_pow]
  have htr : ∑ i : Fin (n ^ 2), w i = (n : ℂ) := by
    have ht := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ ∑ a : Fin n, M a a) h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at ht
    rw [Finset.sum_comm] at ht
    simpa only [← Finset.mul_sum, show ∀ i, ∑ a : Fin n, P i a a = 1 from fun i ↦ by
      simpa only [P, Matrix.of_apply, mul_comm (x i _), complex_star_mul_self] using hunit i,
      mul_one] using ht
  have hfrob : ∀ j : Fin (n ^ 2), (1 - (c : ℂ)) * w j + (c : ℂ) * (n : ℂ) = 1 := fun j ↦ by
    have hlhs : ∑ a : Fin n, ∑ b : Fin n,
        (star (x j a) * x j b) * (1 : Matrix (Fin n) (Fin n) ℂ) a b = 1 := by
      simpa only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, complex_star_mul_self] using hunit j
    have h := hx.frob_sum_rankOne w j; rw [htr] at h; rw [← h, h1, hlhs]
  have htot := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hfrob j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, htr, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at htot
  have hreal : (1 - c) * (n : ℝ) + c * (((n ^ 2 : ℕ) : ℝ) * (n : ℝ)) = ((n ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast htot
  push_cast at hreal
  have hn_gt_one : (1 : ℝ) < n := by exact_mod_cast hn
  have : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have : (n : ℝ) * ((n : ℝ) - 1) * (c * ((n : ℝ) + 1) - 1) =
      ((1 - c) * (n : ℝ) + c * ((n : ℝ) ^ 2 * (n : ℝ))) - (n : ℝ) ^ 2 := by ring
  rw [eq_div_iff (by positivity : (n : ℝ) + 1 ≠ 0)]; nlinarith

end IsComplexEquiangularConfiguration

private lemma isComplexEquiangularConfiguration_unitRep_of_isEquiangularWith {α : ℝ}
    {S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n)))} (hS : IsEquiangularWith α S)
    (e : Fin m ≃ S) :
    IsComplexEquiangularConfiguration n m (α ^ 2) (fun i ↦ (e i).1.unitRep) := by
  refine ⟨fun i ↦ (e i).1.norm_unitRep, fun i j hij ↦ ?_⟩
  rw [← fubiniStudyCos_eq_norm_inner_unitRep,
    hS (e i).1 (e i).2 (e j).1 (e j).2 (Subtype.coe_ne_coe.mpr (e.injective.ne hij))]

private lemma subsingleton_projectivization_fin_one :
    Subsingleton (ℙ ℂ (EuclideanSpace ℂ (Fin 1))) := by
  refine ⟨fun p q ↦ ?_⟩
  induction p using Projectivization.ind with | h x hx =>
  induction q using Projectivization.ind with | h y hy =>
  have hy0 : y 0 ≠ 0 := fun h0 ↦ hy (by ext i; fin_cases i; exact h0)
  rw [Projectivization.mk_eq_mk_iff' ℂ x y hx hy]
  refine ⟨x 0 / y 0, ?_⟩
  ext i; fin_cases i
  simpa [smul_eq_mul] using div_mul_cancel₀ (x 0) hy0

/-- **Gerzon's bound on `ℙ ℂ (EuclideanSpace ℂ (Fin n))`**: every equiangular finite family `S` of
complex projective lines in `ℙ ℂ (EuclideanSpace ℂ (Fin n))` satisfies `S.card ≤ n ^ 2`. -/
theorem IsEquiangular.card_le_sq {S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n)))}
    (hS : IsEquiangular S) : S.card ≤ n ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hempty : S = ∅ := Finset.eq_empty_of_forall_notMem fun p _ ↦
      p.rep_ne_zero (Subsingleton.elim _ _)
    simp [hempty]
  · rcases le_or_gt S.card 1 with hcard1 | hcard1
    · exact hcard1.trans (Nat.one_le_pow 2 n (Nat.pos_of_ne_zero hn0))
    · obtain ⟨α, hα⟩ := hS
      obtain ⟨hα0, hα1⟩ := hα.mem_Ico_of_one_lt_card hcard1
      have hc : α ^ 2 < 1 := by nlinarith
      exact (isComplexEquiangularConfiguration_unitRep_of_isEquiangularWith hα
        S.equivFin.symm).card_le_sq_of_lt_one hc

/-- **Forced common angle at `N = n ^ 2`**: for `2 ≤ n`, any `α`-equiangular family `S` of `n ^ 2`
lines in `ℙ ℂ (EuclideanSpace ℂ (Fin n))` satisfies `α = 1 / √(n + 1)`. -/
theorem IsEquiangularWith.eq_one_div_sqrt_add_one {α : ℝ}
    {S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n)))} (hn : 2 ≤ n) (hcard : S.card = n ^ 2)
    (hS : IsEquiangularWith α S) : α = 1 / Real.sqrt ((n : ℝ) + 1) := by
  have hcard1 : 1 < S.card := by rw [hcard]; nlinarith
  obtain ⟨hα0, hα1⟩ := hS.mem_Ico_of_one_lt_card hcard1
  let e : Fin (n ^ 2) ≃ S := (S.equivFinOfCardEq hcard).symm
  have hx := isComplexEquiangularConfiguration_unitRep_of_isEquiangularWith hS e
  have hsq := hx.eq_one_div_add_one_of_lt_one hn (by nlinarith : α ^ 2 < 1)
  have hrhs_sq : (1 / Real.sqrt ((n : ℝ) + 1)) ^ 2 = 1 / ((n : ℝ) + 1) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hrhs_nn : 0 ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by positivity
  nlinarith

/-- No equiangular subset of `ℙ ℂ (EuclideanSpace ℂ (Fin n))` can have cardinality `m > n ^ 2`. -/
theorem not_exists_isEquiangular_of_sq_lt (hm : n ^ 2 < m) :
    ¬ ∃ S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n))), S.card = m ∧ IsEquiangular S := by
  rintro ⟨S, rfl, hS⟩
  exact Nat.not_le_of_gt hm hS.card_le_sq

/-- **Gerzon sharpness counterexample**: for every ambient dimension `n`, no equiangular family of
`n ^ 2 + 1` complex lines exists in `ℙ ℂ (EuclideanSpace ℂ (Fin n))`. -/
theorem not_exists_isEquiangular_card_sq_add_one (n : ℕ) :
    ¬ ∃ S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n))), S.card = n ^ 2 + 1 ∧ IsEquiangular S :=
  not_exists_isEquiangular_of_sq_lt (Nat.lt_succ_self (n ^ 2))

end WelchAndGerzonBounds

/-! ### 4. Complex Projective `1`- and `2`-Designs -/

section ComplexProjectiveDesigns

/-- A finite subset `S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n)))` is a *complex projective
`1`-design* if `S` is nonempty, `0 < n`, and
`(1 / S.card^2) * ∑_{p ∈ S} ∑_{q ∈ S} fubiniStudyCos p q ^ 2 = 1 / n`. -/
def IsProjectiveOneDesign {n : ℕ} (S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n)))) : Prop :=
  S.Nonempty ∧ 0 < n ∧
    (1 / (S.card : ℝ) ^ 2) * (∑ p ∈ S, ∑ q ∈ S, fubiniStudyCos p q ^ 2) = 1 / (n : ℝ)

/-- Definitional equality for `Projectivization.IsProjectiveOneDesign`. -/
theorem isProjectiveOneDesign_def {n : ℕ} (S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n)))) :
    IsProjectiveOneDesign S =
      (S.Nonempty ∧ 0 < n ∧
        (1 / (S.card : ℝ) ^ 2) * (∑ p ∈ S, ∑ q ∈ S, fubiniStudyCos p q ^ 2) = 1 / (n : ℝ)) := rfl

/-- Equivalence characterization of `Projectivization.IsProjectiveOneDesign`. -/
@[simp, grind =]
theorem isProjectiveOneDesign_iff {n : ℕ} {S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n)))} :
    IsProjectiveOneDesign S ↔
      S.Nonempty ∧ 0 < n ∧
        (1 / (S.card : ℝ) ^ 2) * (∑ p ∈ S, ∑ q ∈ S, fubiniStudyCos p q ^ 2) = 1 / (n : ℝ) :=
  Iff.rfl

/-- A finite subset `S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n)))` is a *complex projective
`2`-design* if `S` is nonempty, `0 < n`, and
`(1 / S.card^2) * ∑_{p ∈ S} ∑_{q ∈ S} fubiniStudyCos p q ^ 4 = 2 / (n * (n + 1))`. -/
def IsProjectiveTwoDesign {n : ℕ} (S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n)))) : Prop :=
  S.Nonempty ∧ 0 < n ∧
    (1 / (S.card : ℝ) ^ 2) * (∑ p ∈ S, ∑ q ∈ S, fubiniStudyCos p q ^ 4) =
      2 / ((n : ℝ) * ((n : ℝ) + 1))

/-- Definitional equality for `Projectivization.IsProjectiveTwoDesign`. -/
theorem isProjectiveTwoDesign_def {n : ℕ} (S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n)))) :
    IsProjectiveTwoDesign S =
      (S.Nonempty ∧ 0 < n ∧
        (1 / (S.card : ℝ) ^ 2) * (∑ p ∈ S, ∑ q ∈ S, fubiniStudyCos p q ^ 4) =
          2 / ((n : ℝ) * ((n : ℝ) + 1))) := rfl

/-- Equivalence characterization of `Projectivization.IsProjectiveTwoDesign`. -/
@[simp, grind =]
theorem isProjectiveTwoDesign_iff {n : ℕ} {S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n)))} :
    IsProjectiveTwoDesign S ↔
      S.Nonempty ∧ 0 < n ∧
        (1 / (S.card : ℝ) ^ 2) * (∑ p ∈ S, ∑ q ∈ S, fubiniStudyCos p q ^ 4) =
          2 / ((n : ℝ) * ((n : ℝ) + 1)) := Iff.rfl

/-- Unit-vector formulation of a complex projective `1`-design (`0 < m`, `0 < n`). -/
def IsComplexProjectiveOneDesign (n m : ℕ) (x : Fin m → EuclideanSpace ℂ (Fin n)) : Prop :=
  0 < m ∧ 0 < n ∧ (∀ i, ‖x i‖ = 1) ∧
    (1 / (m : ℝ) ^ 2) * (∑ i : Fin m, ∑ j : Fin m, ‖inner ℂ (x i) (x j)‖ ^ 2) = 1 / (n : ℝ)

/-- Definitional equality for `Projectivization.IsComplexProjectiveOneDesign`. -/
theorem isComplexProjectiveOneDesign_def (n m : ℕ) (x : Fin m → EuclideanSpace ℂ (Fin n)) :
    IsComplexProjectiveOneDesign n m x =
      (0 < m ∧ 0 < n ∧ (∀ i, ‖x i‖ = 1) ∧
        (1 / (m : ℝ) ^ 2) * (∑ i : Fin m, ∑ j : Fin m, ‖inner ℂ (x i) (x j)‖ ^ 2) =
          1 / (n : ℝ)) := rfl

/-- Equivalence characterization of `Projectivization.IsComplexProjectiveOneDesign`. -/
@[simp, grind =]
theorem isComplexProjectiveOneDesign_iff (n m : ℕ) (x : Fin m → EuclideanSpace ℂ (Fin n)) :
    IsComplexProjectiveOneDesign n m x ↔
      0 < m ∧ 0 < n ∧ (∀ i, ‖x i‖ = 1) ∧
        (1 / (m : ℝ) ^ 2) * (∑ i : Fin m, ∑ j : Fin m, ‖inner ℂ (x i) (x j)‖ ^ 2) =
          1 / (n : ℝ) := Iff.rfl

/-- Unit-vector formulation of a complex projective `2`-design (`0 < m`, `0 < n`). -/
def IsComplexProjectiveTwoDesign (n m : ℕ) (x : Fin m → EuclideanSpace ℂ (Fin n)) : Prop :=
  0 < m ∧ 0 < n ∧ (∀ i, ‖x i‖ = 1) ∧
    (1 / (m : ℝ) ^ 2) * (∑ i : Fin m, ∑ j : Fin m, ‖inner ℂ (x i) (x j)‖ ^ 4) =
      2 / ((n : ℝ) * ((n : ℝ) + 1))

/-- Definitional equality for `Projectivization.IsComplexProjectiveTwoDesign`. -/
theorem isComplexProjectiveTwoDesign_def (n m : ℕ) (x : Fin m → EuclideanSpace ℂ (Fin n)) :
    IsComplexProjectiveTwoDesign n m x =
      (0 < m ∧ 0 < n ∧ (∀ i, ‖x i‖ = 1) ∧
        (1 / (m : ℝ) ^ 2) * (∑ i : Fin m, ∑ j : Fin m, ‖inner ℂ (x i) (x j)‖ ^ 4) =
          2 / ((n : ℝ) * ((n : ℝ) + 1))) := rfl

/-- Equivalence characterization of `Projectivization.IsComplexProjectiveTwoDesign`. -/
@[simp, grind =]
theorem isComplexProjectiveTwoDesign_iff (n m : ℕ) (x : Fin m → EuclideanSpace ℂ (Fin n)) :
    IsComplexProjectiveTwoDesign n m x ↔
      0 < m ∧ 0 < n ∧ (∀ i, ‖x i‖ = 1) ∧
        (1 / (m : ℝ) ^ 2) * (∑ i : Fin m, ∑ j : Fin m, ‖inner ℂ (x i) (x j)‖ ^ 4) =
          2 / ((n : ℝ) * ((n : ℝ) + 1)) := Iff.rfl

variable {n m : ℕ} {c : ℝ}

namespace IsComplexEquiangularConfiguration

/-- For `2 ≤ n`, an `n^2`-vector equiangular configuration in `ℂⁿ` with parameter `c` is a complex
projective `1`-design iff `c = 1 / (n + 1)`. -/
theorem isComplexProjectiveOneDesign_iff {x : Fin (n ^ 2) → EuclideanSpace ℂ (Fin n)}
    (hn : 2 ≤ n) (hx : IsComplexEquiangularConfiguration n (n ^ 2) c x) :
    IsComplexProjectiveOneDesign n (n ^ 2) x ↔ c = 1 / ((n : ℝ) + 1) := by
  rw [Projectivization.isComplexProjectiveOneDesign_iff, and_iff_right (by positivity : 0 < n ^ 2),
    and_iff_right (by omega : 0 < n), and_iff_right hx.norm_eq_one, hx.sum_norm_inner_sq]
  push_cast; have hn_gt_one : (1 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun h ↦ ?_, fun hc ↦ by rw [hc]; field_simp; ring⟩
  field_simp at h; rw [eq_div_iff (by positivity : (n : ℝ) + 1 ≠ 0)]
  have : ((n : ℝ) - 1) * (c * ((n : ℝ) + 1) - 1) = (1 + ((n : ℝ) ^ 2 - 1) * c) - (n : ℝ) := by ring
  nlinarith

/-- For `0 < n`, any `n^2`-vector equiangular configuration in `ℂⁿ` with `c = 1 / (n + 1)` is a
complex projective `1`-design. -/
theorem isComplexProjectiveOneDesign_of_eq_one_div_add_one
    {x : Fin (n ^ 2) → EuclideanSpace ℂ (Fin n)} (hn : 0 < n)
    (hx : IsComplexEquiangularConfiguration n (n ^ 2) c x) (hc : c = 1 / ((n : ℝ) + 1)) :
    IsComplexProjectiveOneDesign n (n ^ 2) x := by
  refine ⟨by positivity, hn, hx.norm_eq_one, ?_⟩
  rw [hx.sum_norm_inner_sq, hc]; push_cast
  have : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp; ring

/-- For `0 < n`, any `n^2`-vector equiangular configuration in `ℂⁿ` with `c = 1 / (n + 1)` is a
complex projective `2`-design. -/
theorem isComplexProjectiveTwoDesign_of_eq_one_div_add_one
    {x : Fin (n ^ 2) → EuclideanSpace ℂ (Fin n)} (hn : 0 < n)
    (hx : IsComplexEquiangularConfiguration n (n ^ 2) c x) (hc : c = 1 / ((n : ℝ) + 1)) :
    IsComplexProjectiveTwoDesign n (n ^ 2) x := by
  refine ⟨by positivity, hn, hx.norm_eq_one, ?_⟩
  rw [hx.sum_norm_inner_pow_four, hc]; push_cast
  have : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp; ring

/-- For `2 ≤ n`, an `n^2`-vector equiangular configuration in `ℂⁿ` with parameter `c` is a complex
projective `2`-design iff `c = 1 / (n + 1)`. -/
theorem isComplexProjectiveTwoDesign_iff {x : Fin (n ^ 2) → EuclideanSpace ℂ (Fin n)}
    (hn : 2 ≤ n) (hx : IsComplexEquiangularConfiguration n (n ^ 2) c x) :
    IsComplexProjectiveTwoDesign n (n ^ 2) x ↔ c = 1 / ((n : ℝ) + 1) := by
  refine ⟨fun hdes ↦ ?_, hx.isComplexProjectiveTwoDesign_of_eq_one_div_add_one (by omega)⟩
  have hsum := hdes.2.2.2; rw [hx.sum_norm_inner_pow_four] at hsum; push_cast at hsum
  have hn_gt_one : (1 : ℝ) < n := by exact_mod_cast hn
  have hc_nn : 0 ≤ c := hx.c_nonneg_of_one_lt (by nlinarith)
  field_simp at hsum; rw [eq_div_iff (by positivity : (n : ℝ) + 1 ≠ 0)]
  have : (((n : ℝ) - 1) * (((n : ℝ) + 1) * c + 1)) * (c * ((n : ℝ) + 1) - 1) =
      (1 + ((n : ℝ) ^ 2 - 1) * c ^ 2) * ((n : ℝ) + 1) - (n : ℝ) * 2 := by ring
  have : 0 < ((n : ℝ) - 1) * (((n : ℝ) + 1) * c + 1) := mul_pos (by linarith) (by positivity)
  nlinarith

/-- Any equiangular configuration of `m` unit vectors in `ℂⁿ` (`2 ≤ n`) that forms a complex
projective `2`-design satisfies `n ^ 2 ≤ m`. -/
theorem sq_le_card_of_isComplexProjectiveTwoDesign {x : Fin m → EuclideanSpace ℂ (Fin n)}
    (hn : 2 ≤ n) (hx : IsComplexEquiangularConfiguration n m c x)
    (hdes : IsComplexProjectiveTwoDesign n m x) : n ^ 2 ≤ m := by
  have hm_ge_one : (1 : ℝ) ≤ m := by exact_mod_cast hdes.1
  have hn_gt_one : (1 : ℝ) < n := by exact_mod_cast hn
  have h2 := hdes.2.2.2; rw [hx.sum_norm_inner_pow_four] at h2; field_simp at h2
  have hw := welch_first_bound (by omega : 0 < n) hx.norm_eq_one
  rw [hx.sum_norm_inner_sq, div_le_iff₀ (by linarith : (0 : ℝ) < n)] at hw
  have h1 : (m : ℝ) - (n : ℝ) ≤ (n : ℝ) * ((m : ℝ) - 1) * c := by nlinarith
  have hmn : 0 ≤ (m : ℝ) - (n : ℝ) := by
    have : 0 ≤ ((m : ℝ) - 1) * c ^ 2 * ((n : ℝ) * ((n : ℝ) + 1)) := by positivity
    nlinarith
  have hsq : ((m : ℝ) - (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 * c ^ 2 := by nlinarith
  have : (n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) * ((m : ℝ) - (n : ℝ) ^ 2) =
      (n : ℝ) ^ 2 * ((m : ℝ) - 1) *
        ((m : ℝ) * 2 - (1 + ((m : ℝ) - 1) * c ^ 2) * ((n : ℝ) * ((n : ℝ) + 1))) +
      (n : ℝ) * ((n : ℝ) + 1) *
        ((n : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 * c ^ 2 - ((m : ℝ) - (n : ℝ)) ^ 2) := by ring
  have : 0 < (n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) := by positivity
  exact_mod_cast (by nlinarith : (n : ℝ) ^ 2 ≤ (m : ℝ))

/-- Characterization of `n^2` complex equiangular lines as projective `2`-designs (unit vectors):
for `2 ≤ n` and `c < 1`, an `m`-vector equiangular configuration in `ℂⁿ` with parameter `c` is a
complex projective `2`-design iff `m = n ^ 2` and `c = 1 / (n + 1)`. -/
theorem isComplexProjectiveTwoDesign_iff_eq_sq_and_eq_one_div_add_one
    {x : Fin m → EuclideanSpace ℂ (Fin n)} (hn : 2 ≤ n) (hc : c < 1)
    (hx : IsComplexEquiangularConfiguration n m c x) :
    IsComplexProjectiveTwoDesign n m x ↔ m = n ^ 2 ∧ c = 1 / ((n : ℝ) + 1) := by
  refine ⟨fun hdes ↦ ?_, fun ⟨hm, hc'⟩ ↦ by
    subst hm; exact hx.isComplexProjectiveTwoDesign_of_eq_one_div_add_one (by omega) hc'⟩
  have hm_eq : m = n ^ 2 := le_antisymm (hx.card_le_sq_of_lt_one hc)
    (hx.sq_le_card_of_isComplexProjectiveTwoDesign hn hdes)
  subst hm_eq; exact ⟨rfl, (hx.isComplexProjectiveTwoDesign_iff hn).mp hdes⟩

end IsComplexEquiangularConfiguration

private lemma isComplexEquiangularConfiguration_unitRep_of_card_eq_sq {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n)))} (hS : IsEquiangular S) (hcard : S.card = n ^ 2) :
    IsComplexEquiangularConfiguration n (n ^ 2) (1 / ((n : ℝ) + 1))
      (fun i ↦ ((S.equivFinOfCardEq hcard).symm i).1.unitRep) := by
  let e : Fin (n ^ 2) ≃ S := (S.equivFinOfCardEq hcard).symm
  rcases eq_or_ne n 1 with rfl | hn1
  · exact ⟨fun i ↦ (e i).1.norm_unitRep,
      fun i j hij ↦ False.elim (hij (Fin.ext (by omega)))⟩
  · obtain ⟨α, hα⟩ := hS
    have hα_eq := hα.eq_one_div_sqrt_add_one (by omega) hcard
    have hx := isComplexEquiangularConfiguration_unitRep_of_isEquiangularWith hα e
    have hc : α ^ 2 = 1 / ((n : ℝ) + 1) := by
      rw [hα_eq, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    exact hc ▸ hx

private lemma sum_finset_fubiniStudyCos_pow_of_card_eq {n m : ℕ}
    {S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n)))} (hcard : S.card = m) (k : ℕ) :
    (∑ p ∈ S, ∑ q ∈ S, fubiniStudyCos p q ^ k) =
      ∑ i : Fin m, ∑ j : Fin m,
        ‖inner ℂ (((S.equivFinOfCardEq hcard).symm i).1.unitRep)
          (((S.equivFinOfCardEq hcard).symm j).1.unitRep)‖ ^ k := by
  let e : Fin m ≃ S := (S.equivFinOfCardEq hcard).symm
  let eqv : Fin S.card ≃ Fin m := (Fin.castOrderIso hcard).toEquiv
  rw [sum_finset_fubiniStudyCos_pow S k (eqv.trans e)]
  exact (Finset.sum_congr rfl fun i _ ↦ eqv.sum_comp
    (fun j ↦ ‖inner ℂ (e (eqv i)).1.unitRep (e j).1.unitRep‖ ^ k)).trans
    (eqv.sum_comp fun i ↦ ∑ j : Fin m, ‖inner ℂ (e i).1.unitRep (e j).1.unitRep‖ ^ k)

/-- Every equiangular family `S` of `n ^ 2` lines in `ℙ ℂ (EuclideanSpace ℂ (Fin n))` (`1 ≤ n`) is
a complex projective `1`-design. -/
theorem IsEquiangular.isProjectiveOneDesign_of_card_eq_sq {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n)))} (hS : IsEquiangular S) (hcard : S.card = n ^ 2) :
    IsProjectiveOneDesign S := by
  have hx := isComplexEquiangularConfiguration_unitRep_of_card_eq_sq hn hS hcard
  have h1 := hx.isComplexProjectiveOneDesign_of_eq_one_div_add_one hn rfl
  refine ⟨Finset.card_pos.mp (by rw [hcard]; positivity), hn, ?_⟩
  rw [sum_finset_fubiniStudyCos_pow_of_card_eq hcard 2, hcard]
  exact h1.2.2.2

/-- **Simplex–design characterization on `ℙ ℂ (EuclideanSpace ℂ (Fin n))`**: for `1 ≤ n`, a finite
subset `S` of `ℙ ℂ (EuclideanSpace ℂ (Fin n))` is both equiangular and a complex projective
`2`-design if and only if `S` is equiangular and `S.card = n ^ 2`. -/
theorem isEquiangular_and_isProjectiveTwoDesign_iff_card_eq_sq {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n)))) :
    IsEquiangular S ∧ IsProjectiveTwoDesign S ↔ IsEquiangular S ∧ S.card = n ^ 2 := by
  refine ⟨fun ⟨hS, hdes⟩ ↦ ⟨hS, ?_⟩, fun ⟨hS, hcard⟩ ↦ ⟨hS, ?_⟩⟩
  · rcases eq_or_ne n 1 with rfl | hn1
    · exact le_antisymm (IsEquiangular.card_le_sq hS) (Finset.card_pos.mpr hdes.1)
    · obtain ⟨α, hα⟩ := hS
      let e : Fin S.card ≃ S := S.equivFin.symm
      have hx := isComplexEquiangularConfiguration_unitRep_of_isEquiangularWith hα e
      have hdes_vec : IsComplexProjectiveTwoDesign n S.card (fun i ↦ (e i).1.unitRep) := by
        refine ⟨Finset.card_pos.mpr hdes.1, hdes.2.1, hx.norm_eq_one, ?_⟩
        rw [← sum_finset_fubiniStudyCos_pow S 4 e]; exact hdes.2.2
      exact le_antisymm (IsEquiangular.card_le_sq ⟨α, hα⟩)
        (hx.sq_le_card_of_isComplexProjectiveTwoDesign (by omega) hdes_vec)
  · have hx := isComplexEquiangularConfiguration_unitRep_of_card_eq_sq hn hS hcard
    have h2 := hx.isComplexProjectiveTwoDesign_of_eq_one_div_add_one hn rfl
    refine ⟨Finset.card_pos.mp (by rw [hcard]; positivity), hn, ?_⟩
    rw [sum_finset_fubiniStudyCos_pow_of_card_eq hcard 4, hcard]
    exact h2.2.2.2

end ComplexProjectiveDesigns

/-! ### 5. Zauner's Conjecture and Unconditional Low-Dimensional SIC Realizations -/

section ZaunerConjecture

/-- **Zauner's conjecture in dimension `n`**: there exists an equiangular family of `n ^ 2`
complex lines in `ℙ ℂ (EuclideanSpace ℂ (Fin n))` (a SIC-POVM in `ℂⁿ`). -/
def ZaunerConjectureFor (n : ℕ) : Prop :=
  ∃ S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n))), S.card = n ^ 2 ∧ IsEquiangular S

/-- Definitional equality for `Projectivization.ZaunerConjectureFor`. -/
theorem zaunerConjectureFor_def (n : ℕ) :
    ZaunerConjectureFor n =
      ∃ S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n))), S.card = n ^ 2 ∧ IsEquiangular S := rfl

/-- Equivalence characterization of `Projectivization.ZaunerConjectureFor`. -/
@[simp, grind =]
theorem zaunerConjectureFor_iff {n : ℕ} :
    ZaunerConjectureFor n ↔
      ∃ S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n))), S.card = n ^ 2 ∧ IsEquiangular S := Iff.rfl

/-- **Zauner's conjecture** (Zauner 1999): for every `n ≥ 1`, there exists an equiangular family of
`n ^ 2` complex lines in `ℙ ℂ (EuclideanSpace ℂ (Fin n))`. -/
def ZaunerConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ZaunerConjectureFor n

/-- Definitional equality for `Projectivization.ZaunerConjecture`. -/
theorem zaunerConjecture_def :
    ZaunerConjecture = ∀ n : ℕ, 1 ≤ n → ZaunerConjectureFor n := rfl

/-- Equivalence characterization of `Projectivization.ZaunerConjecture`. -/
@[simp, grind =]
theorem zaunerConjecture_iff :
    ZaunerConjecture ↔ ∀ n : ℕ, 1 ≤ n → ZaunerConjectureFor n := Iff.rfl

/-- `ZaunerConjectureFor n` is equivalent to the existence of `n ^ 2` unit vectors in `ℂⁿ` with
common off-diagonal squared inner product `1 / (n + 1)`. -/
theorem zaunerConjectureFor_iff_exists_unitVectors {n : ℕ} :
    ZaunerConjectureFor n ↔
      ∃ x : Fin (n ^ 2) → EuclideanSpace ℂ (Fin n),
        IsComplexEquiangularConfiguration n (n ^ 2) (1 / ((n : ℝ) + 1)) x := by
  rw [zaunerConjectureFor_iff]
  refine ⟨fun ⟨S, hcard, hS⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · exact ⟨_, isComplexEquiangularConfiguration_unitRep_of_card_eq_sq (by omega) hS hcard⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨∅, by simp, isEquiangular_empty⟩
    · have hc_lt : 1 / ((n : ℝ) + 1) < 1 := by
        have : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
        exact (div_lt_one (by positivity)).mpr (by linarith)
      exact ⟨hx.lineFinset, hx.card_lineFinset_of_lt_one hc_lt,
        hx.isEquiangular_lineFinset_of_lt_one hc_lt⟩

/-- For `1 ≤ n`, `ZaunerConjectureFor n` holds iff there exists an equiangular complex projective
`2`-design in `ℙ ℂ (EuclideanSpace ℂ (Fin n))`. -/
theorem zaunerConjectureFor_iff_exists_isProjectiveTwoDesign {n : ℕ} (hn : 1 ≤ n) :
    ZaunerConjectureFor n ↔
      ∃ S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n))),
        IsEquiangular S ∧ IsProjectiveTwoDesign S := by
  rw [zaunerConjectureFor_iff]
  refine exists_congr fun S ↦ ?_
  rw [and_comm, ← isEquiangular_and_isProjectiveTwoDesign_iff_card_eq_sq hn S]

/-- `ZaunerConjecture` holds iff an equiangular complex projective `2`-design exists in
`ℙ ℂ (EuclideanSpace ℂ (Fin n))` for every `1 ≤ n`. -/
theorem zaunerConjecture_iff_forall_exists_isProjectiveTwoDesign :
    ZaunerConjecture ↔
      ∀ n : ℕ, 1 ≤ n →
        ∃ S : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n))),
          IsEquiangular S ∧ IsProjectiveTwoDesign S :=
  forall₂_congr fun _ hn ↦ zaunerConjectureFor_iff_exists_isProjectiveTwoDesign hn

/-- Degenerate case `n = 0` of `Projectivization.ZaunerConjectureFor`. -/
theorem zaunerConjectureFor_zero : ZaunerConjectureFor 0 := ⟨∅, by simp, isEquiangular_empty⟩

/-- Explicit unit-vector witness for Zauner's conjecture in dimension `n = 1`. -/
noncomputable def zaunerConfigOne : Fin (1 ^ 2) → EuclideanSpace ℂ (Fin 1) :=
  fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)

/-- `zaunerConfigOne` is an equiangular unit-vector configuration in `ℂ¹`. -/
theorem isComplexEquiangularConfiguration_zaunerConfigOne :
    IsComplexEquiangularConfiguration 1 (1 ^ 2) (1 / (((1 : ℕ) : ℝ) + 1)) zaunerConfigOne := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ False.elim (hij (Fin.ext (by omega)))⟩
  have : ‖zaunerConfigOne i‖ ^ 2 = 1 := by simp [EuclideanSpace.norm_sq_eq, zaunerConfigOne]
  nlinarith [norm_nonneg (zaunerConfigOne i)]

/-- Zauner's conjecture holds unconditionally for `n = 1`. -/
theorem zaunerConjectureFor_one : ZaunerConjectureFor 1 :=
  zaunerConjectureFor_iff_exists_unitVectors.mpr
    ⟨zaunerConfigOne, isComplexEquiangularConfiguration_zaunerConfigOne⟩

/-- Explicit unit-vector witness for Zauner's conjecture in dimension `n = 2` (the regular
tetrahedron on the Bloch sphere `ℙ ℂ (ℂ²) ≅ S²`). -/
noncomputable def zaunerConfigTwo : Fin (2 ^ 2) → EuclideanSpace ℂ (Fin 2)
  | ⟨0, _⟩ => WithLp.toLp 2 ![⟨1, 0⟩, ⟨0, 0⟩]
  | ⟨1, _⟩ => WithLp.toLp 2 ![⟨Real.sqrt (1 / 3), 0⟩, ⟨2 * Real.sqrt (1 / 6), 0⟩]
  | ⟨2, _⟩ => WithLp.toLp 2 ![⟨Real.sqrt (1 / 3), 0⟩, ⟨-Real.sqrt (1 / 6), Real.sqrt (1 / 2)⟩]
  | ⟨3, _⟩ => WithLp.toLp 2 ![⟨Real.sqrt (1 / 3), 0⟩, ⟨-Real.sqrt (1 / 6), -Real.sqrt (1 / 2)⟩]

/-- `zaunerConfigTwo` is an equiangular `4`-vector configuration in `ℂ²` with parameter `1 / 3`. -/
theorem isComplexEquiangularConfiguration_zaunerConfigTwo :
    IsComplexEquiangularConfiguration 2 (2 ^ 2) (1 / (((2 : ℕ) : ℝ) + 1)) zaunerConfigTwo := by
  have ha : Real.sqrt (1 / 3) * Real.sqrt (1 / 3) = 1 / 3 := Real.mul_self_sqrt (by positivity)
  have hb : Real.sqrt (1 / 6) * Real.sqrt (1 / 6) = 1 / 6 := Real.mul_self_sqrt (by positivity)
  have hd : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by positivity)
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have : ‖zaunerConfigTwo i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Complex.sq_norm,
        Complex.normSq_apply]
      fin_cases i <;> simp only [zaunerConfigTwo, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> nlinarith
    nlinarith [norm_nonneg (zaunerConfigTwo i)]
  · rw [euclideanSpace_inner_eq_sum, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply,
      Nat.cast_ofNat]
    have : (Real.sqrt (1 / 6) * Real.sqrt (1 / 2)) ^ 2 = 1 / 12 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; norm_num
    fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) |
      (simp only [zaunerConfigTwo, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]; nlinarith)

/-- Zauner's conjecture holds unconditionally for `n = 2`. -/
theorem zaunerConjectureFor_two : ZaunerConjectureFor 2 :=
  zaunerConjectureFor_iff_exists_unitVectors.mpr
    ⟨zaunerConfigTwo, isComplexEquiangularConfiguration_zaunerConfigTwo⟩

/-- Unnormalized Hesse SIC vectors in `ℂ³`: cyclic shifts of `(0, 1, -ω^b)` where
`ω = exp (2πi / 3)`. -/
noncomputable def hesseSicVec (a b : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  match a with
  | ⟨0, _⟩ => WithLp.toLp 2 ![0, 1, -(ω ^ (b : ℕ))]
  | ⟨1, _⟩ => WithLp.toLp 2 ![-(ω ^ (b : ℕ)), 0, 1]
  | ⟨2, _⟩ => WithLp.toLp 2 ![1, -(ω ^ (b : ℕ)), 0]

/-- Explicit unit-vector witness for Zauner's conjecture in dimension `n = 3` (the `9`-vector
Hesse SIC). -/
noncomputable def zaunerConfigThree : Fin (3 ^ 2) → EuclideanSpace ℂ (Fin 3) := fun k ↦
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • hesseSicVec (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

private lemma norm_one_add_star_pow_mul_pow {b₁ b₂ : Fin 3} (hb : b₁ ≠ b₂) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    ‖1 + star (ω ^ (b₁ : ℕ)) * ω ^ (b₂ : ℕ)‖ = 1 := by
  intro ω; have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
  have hω : ω = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
    rw [show ω = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) by
        dsimp [ω]; congr 1; push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext <;> simp; ring
  have hsq : ‖1 + star (ω ^ (b₁ : ℕ)) * ω ^ (b₂ : ℕ)‖ ^ 2 = 1 := by
    rw [hω, Complex.sq_norm, Complex.normSq_apply]
    fin_cases b₁ <;> fin_cases b₂ <;> first | exact False.elim (hb rfl) |
      (simp only [pow_zero, pow_one, pow_two, Complex.star_def, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
        Complex.one_im]; nlinarith)
  nlinarith [norm_nonneg (1 + star (ω ^ (b₁ : ℕ)) * ω ^ (b₂ : ℕ))]

/-- The `9`-vector Hesse SIC `zaunerConfigThree` is an equiangular configuration in `ℂ³` with
parameter `1 / 4`. -/
theorem isComplexEquiangularConfiguration_zaunerConfigThree :
    IsComplexEquiangularConfiguration 3 (3 ^ 2) (1 / (((3 : ℕ) : ℝ) + 1)) zaunerConfigThree := by
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hω : ‖Complex.exp (2 * Real.pi * Complex.I / 3)‖ = 1 := by
    rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hs_norm : ‖s‖ = (Real.sqrt 2)⁻¹ := by
    dsimp [s]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
  refine ⟨fun k ↦ ?_, fun k l hkl ↦ ?_⟩
  · change ‖s • hesseSicVec _ _‖ = 1; rw [norm_smul, hs_norm]
    generalize (finProdFinEquiv.symm k).1 = a; generalize (finProdFinEquiv.symm k).2 = b
    have : ‖hesseSicVec a b‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      fin_cases a <;> simp [hesseSicVec, Matrix.cons_val_zero, Matrix.cons_val_one, hω] <;> norm_num
    rw [show ‖hesseSicVec a b‖ = Real.sqrt 2 by
        nlinarith [norm_nonneg (hesseSicVec a b), Real.sqrt_nonneg 2],
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  · change ‖inner ℂ (s • hesseSicVec _ _) (s • hesseSicVec _ _)‖ ^ 2 = _
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, hs_norm]
    have hpair_ne := finProdFinEquiv.symm.injective.ne hkl
    rcases hpk : finProdFinEquiv.symm k with ⟨a₁, b₁⟩
    rcases hpl : finProdFinEquiv.symm l with ⟨a₂, b₂⟩
    rw [hpk, hpl] at hpair_ne
    have hu_inner : ‖inner ℂ (hesseSicVec a₁ b₁) (hesseSicVec a₂ b₂)‖ = 1 := by
      rw [euclideanSpace_inner_eq_sum, Fin.sum_univ_three]
      by_cases ha : a₁ = a₂
      · subst ha; have hb : b₁ ≠ b₂ := fun h ↦ hpair_ne (by rw [h])
        fin_cases a₁ <;>
          simp only [hesseSicVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            star_zero, zero_mul, star_one, one_mul, star_neg, neg_mul, mul_neg, neg_neg,
            zero_add, add_zero] <;>
          first | exact norm_one_add_star_pow_mul_pow hb |
            (rw [add_comm]; exact norm_one_add_star_pow_mul_pow hb)
      · fin_cases a₁ <;> fin_cases a₂ <;> first | exact False.elim (ha rfl) |
          simp only [hesseSicVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            star_zero, zero_mul, mul_zero, star_one, one_mul, mul_one, star_neg, zero_add,
            add_zero, norm_neg, norm_star, norm_pow, hω, one_pow]
    rw [hu_inner, mul_one, ← mul_inv, hs2]; norm_num

/-- The `9`-line Hesse configuration in `ℙ ℂ (EuclideanSpace ℂ (Fin 3))`. -/
noncomputable def hesseSicSet : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin 3))) :=
  isComplexEquiangularConfiguration_zaunerConfigThree.lineFinset

/-- `hesseSicSet` consists of `9` distinct projective lines in `ℙ ℂ (ℂ³)`. -/
theorem card_hesseSicSet : hesseSicSet.card = 9 :=
  isComplexEquiangularConfiguration_zaunerConfigThree.card_lineFinset_of_lt_one (by norm_num)

/-- `hesseSicSet` is `(1 / 2)`-equiangular in `ℙ ℂ (ℂ³)`. -/
theorem isEquiangularWith_hesseSicSet : IsEquiangularWith (1 / 2) hesseSicSet := by
  have h := isComplexEquiangularConfiguration_zaunerConfigThree.isEquiangularWith_lineFinset
    (by norm_num)
  have hsqrt : Real.sqrt (1 / (((3 : ℕ) : ℝ) + 1)) = 1 / 2 := by
    rw [show (1 / (((3 : ℕ) : ℝ) + 1) : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rwa [hsqrt] at h

/-- `hesseSicSet` is a complex projective `2`-design in `ℙ ℂ (ℂ³)`. -/
theorem isProjectiveTwoDesign_hesseSicSet : IsProjectiveTwoDesign hesseSicSet :=
  ((isEquiangular_and_isProjectiveTwoDesign_iff_card_eq_sq (by decide) hesseSicSet).mpr
    ⟨⟨1 / 2, isEquiangularWith_hesseSicSet⟩, card_hesseSicSet⟩).2

/-- Zauner's conjecture holds unconditionally for `n = 3` (via the Hesse SIC). -/
theorem zaunerConjectureFor_three : ZaunerConjectureFor 3 :=
  ⟨hesseSicSet, card_hesseSicSet, 1 / 2, isEquiangularWith_hesseSicSet⟩

/-- Non-tautology witness: for `2 ≤ n`, no singleton `{p}` in `ℙ ℂ (EuclideanSpace ℂ (Fin n))` is
a complex projective `2`-design. -/
theorem not_isProjectiveTwoDesign_singleton_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (p : ℙ ℂ (EuclideanSpace ℂ (Fin n))) : ¬ IsProjectiveTwoDesign ({p} : Finset _) := by
  intro hdes
  have hcard := ((isEquiangular_and_isProjectiveTwoDesign_iff_card_eq_sq (by omega) {p}).mp
    ⟨isEquiangular_singleton p, hdes⟩).2
  rw [Finset.card_singleton] at hcard
  nlinarith

end ZaunerConjecture

end Projectivization
