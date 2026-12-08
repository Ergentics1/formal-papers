/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldFiltration
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Orbifold Submodule `H_n` and Cokernel Support

Defines the global orbifold submodule `orbifoldSubmodule A n = ⋂_i H_{n, i} ⊆ E0 n` for a
general-position arrangement `A : LineArrangementForms d`, proves the incidence identity
`∑_{p ∈ pts} r_p (r_p - 1) = d (d - 1)`, constructs the Čech short exact sequences for
`H_n ↪ E0 n ↠ Q_n` and `Q_n ↪ ∏_i Q_{n, i} ↠ K_n`, and establishes homogeneous annihilators
`exists_coker_annihilator_prod` showing via `orbifoldCoker_hinv` that the cokernel
`orbifoldCoker A n` is supported in `D(X₀ X₁ X₂)`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

open PaperLib.Geometry.ComplexGeometricAnalysis

/-! ### Part 1: General-position arrangements, incidence identity, and `H_n, Q_n, P_n, K_n` -/

/-- A general-position family of `d ≥ 3` linear forms in `ℂ³` whose pairwise intersection points
all lie in the torus `D(X₀ X₁ X₂)` and none of whose lines is `{X₂ = 0}`. -/
structure LineArrangementForms (d : ℕ) where
  /-- At least three lines. -/
  hd : 3 ≤ d
  /-- Dual linear forms defining the `d` lines. -/
  forms : Fin d → (Fin 3 → ℂ)
  /-- Every linear form is nonzero. -/
  ne_zero : ∀ i, forms i ≠ 0
  /-- No line is `{X₂ = 0}`. -/
  not_Z : ∀ i, forms i 0 ≠ 0 ∨ forms i 1 ≠ 0
  /-- Distinct forms are pairwise linearly independent. -/
  pairwise_indep : ∀ i j, i ≠ j → ∀ c : ℂ, c • forms i ≠ forms j
  /-- Finite set of singular (intersection) points of multiplicity `≥ 2`. -/
  pts : Finset (ℙ ℂ (Fin 3 → ℂ))
  /-- Characterization of `pts` as points lying on at least two lines. -/
  mem_pts_iff : ∀ p : ℙ ℂ (Fin 3 → ℂ),
    p ∈ pts ↔ 2 ≤ (Finset.univ.filter fun i ↦ p.rep ⬝ᵥ forms i = 0).card
  /-- Every singular point has all three projective coordinates nonzero. -/
  pts_nonzero : ∀ p ∈ pts, p.rep 0 ≠ 0 ∧ p.rep 1 ≠ 0 ∧ p.rep 2 ≠ 0

/-- Multiplicity of a projective point `p` in `A`. -/
noncomputable def LineArrangementForms.mult {d : ℕ} (A : LineArrangementForms d)
    (p : ℙ ℂ (Fin 3 → ℂ)) : ℕ :=
  (Finset.univ.filter fun i ↦ p.rep ⬝ᵥ A.forms i = 0).card

/-- The linear polynomial `L_i = ∑_k (A.forms i k) X_k`. -/
noncomputable def LineArrangementForms.linePoly {d : ℕ} (A : LineArrangementForms d)
    (i : Fin d) : Poly3 :=
  linearFormPoly (A.forms i)

@[simp] theorem LineArrangementForms.linePoly_eq {d : ℕ} (A : LineArrangementForms d)
    (i : Fin d) : A.linePoly i = linearFormPoly (A.forms i) := rfl

theorem LineArrangementForms.mult_def {d : ℕ} (A : LineArrangementForms d)
    (p : ℙ ℂ (Fin 3 → ℂ)) :
    A.mult p = (Finset.univ.filter fun i ↦ p.rep ⬝ᵥ A.forms i = 0).card := rfl

/-- Standard 3D cross product on `Fin 3 → ℂ`. -/
def cross3 (a b : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private lemma cross3_dot_left (a b : Fin 3 → ℂ) : cross3 a b ⬝ᵥ a = 0 := by
  simp only [cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma cross3_dot_right (a b : Fin 3 → ℂ) : cross3 a b ⬝ᵥ b = 0 := by
  simp only [cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma cross3_ne_zero {a b : Fin 3 → ℂ} (ha : a ≠ 0) (hind : ∀ c : ℂ, c • a ≠ b) :
    cross3 a b ≠ 0 := by
  intro h0
  have hc0 : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [cross3] using congr_fun h0 0
  have hc1 : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [cross3] using congr_fun h0 1
  have hc2 : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [cross3] using congr_fun h0 2
  by_cases ha0 : a 0 ≠ 0
  · apply hind (b 0 / a 0); ext j; fin_cases j
    · change (b 0 / a 0) * a 0 = b 0; rw [div_mul_cancel₀ _ ha0]
    · change (b 0 / a 0) * a 1 = b 1
      rw [div_mul_eq_mul_div, div_eq_iff ha0]; linear_combination -hc2
    · change (b 0 / a 0) * a 2 = b 2
      rw [div_mul_eq_mul_div, div_eq_iff ha0]; linear_combination hc1
  · by_cases ha1 : a 1 ≠ 0
    · apply hind (b 1 / a 1); ext j; fin_cases j
      · change (b 1 / a 1) * a 0 = b 0
        rw [div_mul_eq_mul_div, div_eq_iff ha1]; linear_combination hc2
      · change (b 1 / a 1) * a 1 = b 1; rw [div_mul_cancel₀ _ ha1]
      · change (b 1 / a 1) * a 2 = b 2
        rw [div_mul_eq_mul_div, div_eq_iff ha1]; linear_combination -hc0
    · have ha2 : a 2 ≠ 0 := fun h2 ↦ ha (by ext j; fin_cases j <;> simp_all)
      apply hind (b 2 / a 2); ext j; fin_cases j
      · change (b 2 / a 2) * a 0 = b 0
        rw [div_mul_eq_mul_div, div_eq_iff ha2]; linear_combination -hc1
      · change (b 2 / a 2) * a 1 = b 1
        rw [div_mul_eq_mul_div, div_eq_iff ha2]; linear_combination hc0
      · change (b 2 / a 2) * a 2 = b 2; rw [div_mul_cancel₀ _ ha2]

private lemma cross3_unique_null {a b v : Fin 3 → ℂ} (ha : a ≠ 0) (hind : ∀ c : ℂ, c • a ≠ b)
    (hva : v ⬝ᵥ a = 0) (hvb : v ⬝ᵥ b = 0) : ∃ c : ℂ, v = c • cross3 a b := by
  have hne := cross3_ne_zero ha hind
  have hdot : ∀ (u : Fin 3 → ℂ), u ⬝ᵥ a = 0 → u ⬝ᵥ b = 0 →
      u 0 * cross3 a b 1 = u 1 * cross3 a b 0 ∧
      u 0 * cross3 a b 2 = u 2 * cross3 a b 0 ∧
      u 1 * cross3 a b 2 = u 2 * cross3 a b 1 := by
    intro u hua hub
    simp only [dotProduct, Fin.sum_univ_three] at hua hub
    simp only [cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination -(b 2 * hua) + a 2 * hub
    · linear_combination b 1 * hua - a 1 * hub
    · linear_combination -(b 0 * hua) + a 0 * hub
  obtain ⟨h01, h02, h12⟩ := hdot v hva hvb
  by_cases h0 : cross3 a b 0 ≠ 0
  · refine ⟨v 0 / cross3 a b 0, ?_⟩; ext j; fin_cases j
    · change v 0 = (v 0 / cross3 a b 0) * cross3 a b 0
      rw [div_mul_cancel₀ _ h0]
    · change v 1 = (v 0 / cross3 a b 0) * cross3 a b 1
      rw [div_mul_eq_mul_div, eq_div_iff h0]; linear_combination -h01
    · change v 2 = (v 0 / cross3 a b 0) * cross3 a b 2
      rw [div_mul_eq_mul_div, eq_div_iff h0]; linear_combination -h02
  · by_cases h1 : cross3 a b 1 ≠ 0
    · refine ⟨v 1 / cross3 a b 1, ?_⟩; ext j; fin_cases j
      · change v 0 = (v 1 / cross3 a b 1) * cross3 a b 0
        rw [div_mul_eq_mul_div, eq_div_iff h1]; linear_combination h01
      · change v 1 = (v 1 / cross3 a b 1) * cross3 a b 1
        rw [div_mul_cancel₀ _ h1]
      · change v 2 = (v 1 / cross3 a b 1) * cross3 a b 2
        rw [div_mul_eq_mul_div, eq_div_iff h1]; linear_combination -h12
    · have h2 : cross3 a b 2 ≠ 0 := fun h2 ↦ hne (by ext j; fin_cases j <;> simp_all)
      refine ⟨v 2 / cross3 a b 2, ?_⟩; ext j; fin_cases j
      · change v 0 = (v 2 / cross3 a b 2) * cross3 a b 0
        rw [div_mul_eq_mul_div, eq_div_iff h2]; linear_combination h02
      · change v 1 = (v 2 / cross3 a b 2) * cross3 a b 1
        rw [div_mul_eq_mul_div, eq_div_iff h2]; linear_combination h12
      · change v 2 = (v 2 / cross3 a b 2) * cross3 a b 2
        rw [div_mul_cancel₀ _ h2]

private lemma cross3_coords_ne_zero {d : ℕ} (A : LineArrangementForms d)
    {r s : Fin d} (hrs : r ≠ s) :
    cross3 (A.forms r) (A.forms s) 0 ≠ 0 ∧
    cross3 (A.forms r) (A.forms s) 1 ≠ 0 ∧
    cross3 (A.forms r) (A.forms s) 2 ≠ 0 := by
  have hne := cross3_ne_zero (A.ne_zero r) (A.pairwise_indep r s hrs)
  let p : ℙ ℂ (Fin 3 → ℂ) := Projectivization.mk ℂ (cross3 (A.forms r) (A.forms s)) hne
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp (mk_rep p)
  have hc0 : c ≠ 0 := fun h ↦ by subst h; exact p.rep_ne_zero (by simpa using hc.symm)
  have hdot : ∀ i, p.rep ⬝ᵥ A.forms i = 0 ↔ cross3 (A.forms r) (A.forms s) ⬝ᵥ A.forms i = 0 := by
    intro i; rw [← hc, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hc0]
  have hp_mem : p ∈ A.pts := by
    rw [A.mem_pts_iff]
    have hsub : ({r, s} : Finset (Fin d)) ⊆
        Finset.univ.filter fun i ↦ p.rep ⬝ᵥ A.forms i = 0 := by
      intro i hi; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact (hdot i).mpr (cross3_dot_left _ _)
      · rw [Finset.mem_singleton.mp hi']; exact (hdot s).mpr (cross3_dot_right _ _)
    calc 2 = ({r, s} : Finset (Fin d)).card := (Finset.card_pair hrs).symm
      _ ≤ _ := Finset.card_le_card hsub
  obtain ⟨hp0, hp1, hp2⟩ := A.pts_nonzero p hp_mem
  rw [← hc] at hp0 hp1 hp2
  exact ⟨right_ne_zero_of_mul hp0, right_ne_zero_of_mul hp1, right_ne_zero_of_mul hp2⟩

/-- Combinatorial incidence identity `∑_{p ∈ pts} r_p (r_p - 1) = d (d - 1)`. -/
theorem LineArrangementForms.sum_mult_mul_sub_one {d : ℕ} (A : LineArrangementForms d) :
    ∑ p ∈ A.pts, A.mult p * (A.mult p - 1) = d * (d - 1) := by
  classical
  let pairs : Finset (Fin d × Fin d) := Finset.univ.filter fun ij ↦ ij.1 ≠ ij.2
  let fiber : ℙ ℂ (Fin 3 → ℂ) → Finset (Fin d × Fin d) := fun p ↦
    pairs.filter fun ij ↦ p.rep ⬝ᵥ A.forms ij.1 = 0 ∧ p.rep ⬝ᵥ A.forms ij.2 = 0
  have hfib_card : ∀ p, (fiber p).card = A.mult p * (A.mult p - 1) := by
    intro p
    let S := Finset.univ.filter fun i : Fin d ↦ p.rep ⬝ᵥ A.forms i = 0
    have heq : fiber p = S.offDiag := by
      ext ⟨i, j⟩
      simp only [fiber, pairs, S, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_offDiag]
      tauto
    rw [heq, Finset.offDiag_card, LineArrangementForms.mult_def]
    cases h : S.card with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
  have hpairs_card : pairs.card = d * (d - 1) := by
    have heq : pairs = (Finset.univ : Finset (Fin d)).offDiag := by
      ext ⟨i, j⟩; simp [pairs, Finset.mem_offDiag]
    rw [heq, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    cases d with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
  have hpart : A.pts.biUnion fiber = pairs := by
    ext ⟨i, j⟩; simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hij, _⟩; exact hij
    · intro hij
      have hne : i ≠ j := (Finset.mem_filter.mp hij).2
      have hcne := cross3_ne_zero (A.ne_zero i) (A.pairwise_indep i j hne)
      let p : ℙ ℂ (Fin 3 → ℂ) := Projectivization.mk ℂ (cross3 (A.forms i) (A.forms j)) hcne
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp (mk_rep p)
      have hc0 : c ≠ 0 := fun h ↦ by subst h; exact p.rep_ne_zero (by simpa using hc.symm)
      have hi0 : p.rep ⬝ᵥ A.forms i = 0 := by
        rw [← hc, smul_dotProduct, cross3_dot_left, smul_zero]
      have hj0 : p.rep ⬝ᵥ A.forms j = 0 := by
        rw [← hc, smul_dotProduct, cross3_dot_right, smul_zero]
      have hp : p ∈ A.pts := by
        rw [A.mem_pts_iff]
        have hsub : ({i, j} : Finset (Fin d)) ⊆
            Finset.univ.filter fun t ↦ p.rep ⬝ᵥ A.forms t = 0 := by
          intro t ht; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact hi0
          · rw [Finset.mem_singleton.mp ht']; exact hj0
        calc 2 = ({i, j} : Finset (Fin d)).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card hsub
      exact ⟨p, hp, hij, hi0, hj0⟩
  have hdisj : Set.PairwiseDisjoint (A.pts : Set (ℙ ℂ (Fin 3 → ℂ))) fiber := by
    intro p _ q _ hpq
    change Disjoint (fiber p) (fiber q)
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hp hq
    simp only [fiber, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    obtain ⟨cp, hcp⟩ := cross3_unique_null (A.ne_zero i) (A.pairwise_indep i j hp.1) hp.2.1 hp.2.2
    obtain ⟨cq, hcq⟩ := cross3_unique_null (A.ne_zero i) (A.pairwise_indep i j hp.1) hq.2.1 hq.2.2
    have hcp0 : cp ≠ 0 := fun h ↦ p.rep_ne_zero (by rw [hcp, h, zero_smul])
    have hcq0 : cq ≠ 0 := fun h ↦ q.rep_ne_zero (by rw [hcq, h, zero_smul])
    apply hpq
    rw [← mk_rep p, ← mk_rep q, mk_eq_mk_iff' ℂ]
    refine ⟨cp / cq, ?_⟩
    rw [hcp, hcq, smul_smul, div_mul_cancel₀ _ hcq0]
  rw [← hpairs_card, ← hpart, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun p _ ↦ (hfib_card p).symm

/-- The global orbifold submodule `H_n = ⋂_i H_{n, i} ⊆ E0 n`. -/
noncomputable def orbifoldSubmodule {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    GradedP2Submodule (E0 n) where
  sub k := ⨅ i : Fin d, (lineFiltrationSubmodule (A.ne_zero i) (2 * n) 3 d).sub k
  act_mem := fun j k _ hf ↦
    (Submodule.mem_iInf _).mpr fun i ↦
      (lineFiltrationSubmodule (A.ne_zero i) (2 * n) 3 d).act_mem j k
        ((Submodule.mem_iInf _).mp hf i)

theorem mem_orbifoldSubmodule_iff {d : ℕ} (A : LineArrangementForms d) (n : ℕ) (k : ℤ)
    (f : (E0 n).piece k) :
    f ∈ (orbifoldSubmodule A n).sub k ↔
      ∀ i : Fin d, f ∈ (lineFiltrationSubmodule (A.ne_zero i) (2 * n) 3 d).sub k := by
  dsimp only [orbifoldSubmodule]
  exact Submodule.mem_iInf _

/-- The global orbifold quotient `Q_n = E0(n) / H_n`. -/
noncomputable def orbifoldQuot {d : ℕ} (A : LineArrangementForms d) (n : ℕ) : GradedP2Module :=
  gradedQuot (orbifoldSubmodule A n)

/-- The product of single-line quotients `P_n = ∏_i Q_{n, i}`. -/
noncomputable def prodLineQuot {d : ℕ} (A : LineArrangementForms d) (n : ℕ) : GradedP2Module :=
  gradedPi fun i : Fin d ↦ lineFiltrationQuot (A.ne_zero i) (2 * n) 3 d

/-- The diagonal embedding `Q_n → P_n` sending `[f] ↦ (i ↦ [f])`. -/
noncomputable def diagQuotMap {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    GradedP2Hom (orbifoldQuot A n) (prodLineQuot A n) where
  map k :=
    { toFun := fun x i ↦
        Submodule.liftQ ((orbifoldSubmodule A n).sub k)
          ((gradedQuotMk (lineFiltrationSubmodule (A.ne_zero i) (2 * n) 3 d)).map k)
          (fun f hf ↦ LinearMap.mem_ker.mpr (by
            change Submodule.Quotient.mk f = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact (mem_orbifoldSubmodule_iff A n k f).mp hf i)) x,
      map_add' := fun x y ↦ funext fun i ↦ map_add _ x y,
      map_smul' := fun c x ↦ funext fun i ↦ map_smul _ c x }
  map_act j k x := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    funext i; rfl

/-- The image of `Q_n` inside `P_n` as a graded submodule. -/
noncomputable def diagImageSubmodule {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    GradedP2Submodule (prodLineQuot A n) where
  sub k := LinearMap.range ((diagQuotMap A n).map k)
  act_mem j k x hx := by
    rcases hx with ⟨y, rfl⟩
    exact ⟨(orbifoldQuot A n).act j k y, (diagQuotMap A n).map_act j k y⟩

/-- The cokernel module `K_n = P_n / im(Q_n)`. -/
noncomputable def orbifoldCoker {d : ℕ} (A : LineArrangementForms d) (n : ℕ) : GradedP2Module :=
  gradedQuot (diagImageSubmodule A n)

theorem orbifold_ses {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    ThreeTermComplex.IsShortExact
      (cechMap (orbifoldSubmodule A n).inclusion)
      (cechMap (gradedQuotMk (orbifoldSubmodule A n))) :=
  cechComplex_isShortExact
    (orbifoldSubmodule A n).inclusion
    (gradedQuotMk (orbifoldSubmodule A n))
    (fun _ _ _ h ↦ Subtype.ext h)
    (fun _ x ↦ by
      change Submodule.Quotient.mk x.1 = 0
      rw [Submodule.Quotient.mk_eq_zero]; exact x.2)
    (fun _ y hy ↦ by
      change Submodule.Quotient.mk y = 0 at hy
      rw [Submodule.Quotient.mk_eq_zero] at hy
      exact ⟨⟨y, hy⟩, rfl⟩)
    (fun i k c ↦ by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      refine ⟨0, (E0 n).castPiece (by omega) y, ?_⟩
      change (gradedQuotMk (orbifoldSubmodule A n)).map _ _ =
        (gradedQuot (orbifoldSubmodule A n)).actPow i 0 _
          ((gradedQuotMk (orbifoldSubmodule A n)).map _ y)
      rw [(gradedQuotMk (orbifoldSubmodule A n)).map_castPiece, GradedP2Module.actPow_zero])

theorem orbifold_coker_ses {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    ThreeTermComplex.IsShortExact
      (cechMap (diagQuotMap A n))
      (cechMap (gradedQuotMk (diagImageSubmodule A n))) :=
  cechComplex_isShortExact
    (diagQuotMap A n)
    (gradedQuotMk (diagImageSubmodule A n))
    (fun k x y hxy ↦ by
      dsimp only [orbifoldQuot] at x y
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change Submodule.Quotient.mk f = Submodule.Quotient.mk g
      rw [Submodule.Quotient.eq, mem_orbifoldSubmodule_iff]
      intro i
      have hi := congr_fun hxy i
      change Submodule.Quotient.mk f = Submodule.Quotient.mk g at hi
      rw [Submodule.Quotient.eq] at hi; exact hi)
    (fun k x ↦ by
      change Submodule.Quotient.mk ((diagQuotMap A n).map k x) = 0
      rw [Submodule.Quotient.mk_eq_zero]; exact ⟨x, rfl⟩)
    (fun k y hy ↦ by
      change Submodule.Quotient.mk y = 0 at hy
      rw [Submodule.Quotient.mk_eq_zero] at hy; exact hy)
    (fun i k c ↦ by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      refine ⟨0, (prodLineQuot A n).castPiece (by omega) y, ?_⟩
      change (gradedQuotMk (diagImageSubmodule A n)).map _ _ =
        (gradedQuot (diagImageSubmodule A n)).actPow i 0 _
          ((gradedQuotMk (diagImageSubmodule A n)).map _ y)
      rw [(gradedQuotMk (diagImageSubmodule A n)).map_castPiece, GradedP2Module.actPow_zero])

/-! ### Part 2: Functorial `actHomog` helpers and annihilators `P_{ij}` of `K_n` -/

private lemma actHomog_zero (M : GradedP2Module) (D : ℕ) (k : ℤ) (x : M.piece k) :
    M.actHomog D 0 k x = 0 := by
  have h := M.actHomog_smul D 0 0 k x
  simpa using h

private lemma actHomog_sub (M : GradedP2Module) (D : ℕ) (P Q : Poly3) (k : ℤ) (x : M.piece k) :
    M.actHomog D (P - Q) k x = M.actHomog D P k x - M.actHomog D Q k x := by
  rw [sub_eq_add_neg, show -Q = (-1 : ℂ) • Q by simp, M.actHomog_add, M.actHomog_smul,
    neg_one_smul, sub_eq_add_neg]

private lemma actHomog_sum (M : GradedP2Module) (D : ℕ) {α : Type*} (s : Finset α)
    (f : α → Poly3) (k : ℤ) (x : M.piece k) :
    M.actHomog D (∑ a ∈ s, f a) k x = ∑ a ∈ s, M.actHomog D (f a) k x := by
  classical
  induction s using Finset.induction with
  | empty => simp [actHomog_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, M.actHomog_add, ih]

private lemma actHomog_X_pow (M : GradedP2Module) (j : Fin 3) (D : ℕ) (k : ℤ) (x : M.piece k) :
    M.actHomog D (MvPolynomial.X j ^ D) k x = M.actPow j D k x := by
  induction D with
  | zero =>
    rw [pow_zero, show (1 : Poly3) = MvPolynomial.monomial 0 1 by simp,
      M.actHomog_monomial 0 0 1 (by simp), one_smul, GradedP2Module.actMonom_apply]
    simp only [Finsupp.coe_zero, Pi.zero_apply, GradedP2Module.actPow_zero,
      GradedP2Module.castPiece_trans]
  | succ D ih =>
    have hmul := M.actHomog_mul (MvPolynomial.isHomogeneous_X ℂ j)
      (by simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow D :
        (MvPolynomial.X j ^ D : Poly3).IsHomogeneous D) k x
    rw [M.actHomog_X, ih] at hmul
    have hcongr : ∀ {a b : ℕ} (hab : a = b) (R : Poly3),
        M.actHomog a R k x = M.castPiece (by subst hab; rfl) (M.actHomog b R k x) := by
      intro a b hab; subst hab; intro _; rfl
    rw [pow_succ', hcongr (show D + 1 = 1 + D by omega), hmul, GradedP2Module.actPow_succ,
      GradedP2Module.castPiece_trans]

theorem map_actHomog {M N : GradedP2Module} (f : GradedP2Hom M N) {D : ℕ}
    {P : Poly3} (hP : P.IsHomogeneous D) (k : ℤ) (x : M.piece k) :
    f.map (k + D) (M.actHomog D P k x) = N.actHomog D P k (f.map k x) := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [actHomog_sum, actHomog_sum, map_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg : e 0 + e 1 + e 2 = D := by
    have := hP (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  rw [M.actHomog_monomial D e _ hdeg, N.actHomog_monomial D e _ hdeg, map_smul, f.map_castPiece,
    GradedP2Module.actMonom_apply, GradedP2Module.actMonom_apply, f.map_castPiece,
    f.map_actPow, f.map_actPow, f.map_actPow]

theorem gradedPi_actHomog {ι : Type} (M : ι → GradedP2Module) {D : ℕ} {P : Poly3}
    (hP : P.IsHomogeneous D) (k : ℤ) (x : (gradedPi M).piece k) (i : ι) :
    ((gradedPi M).actHomog D P k x) i = (M i).actHomog D P k (x i) :=
  map_actHomog
    ⟨fun _ ↦ LinearMap.proj i, fun _ _ _ ↦ rfl⟩ hP k x

theorem frameCoeff_actHomog {a : Fin 3 → ℂ} (F : LinearFrame a) {n D : ℕ} {P : Poly3}
    (hP : P.IsHomogeneous D) (k : ℤ) (f : (E0 n).piece k) (idx : TriIndex (2 * n)) :
    frameCoeff F ((E0 n).actHomog D P k f) idx = P * frameCoeff F f idx := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum, Finset.sum_mul]
  rw [actHomog_sum]
  have hsum_fc : ∀ (s : Finset (Fin 3 →₀ ℕ)) (g : (Fin 3 →₀ ℕ) → (E0 n).piece (k + D)),
      frameCoeff F (∑ e ∈ s, g e) idx = ∑ e ∈ s, frameCoeff F (g e) idx := by
    intro s g
    induction s using Finset.induction with
    | empty => simp [frameCoeff_zero]
    | insert e s he ih => rw [Finset.sum_insert he, Finset.sum_insert he, frameCoeff_add, ih]
  rw [hsum_fc]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg : e 0 + e 1 + e 2 = D := by
    have := hP (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  have hmon_act : ∀ (j : Fin 3) (m : ℕ) (k' : ℤ) (g : (E0 n).piece k'),
      frameCoeff F ((E0 n).actPow j m k' g) idx = MvPolynomial.X j ^ m * frameCoeff F g idx := by
    intro j m
    induction m with
    | zero =>
      intro k' g; rw [GradedP2Module.actPow_zero, pow_zero, one_mul]
      have hcast : ∀ {u v : ℤ} (h : u = v) (y : (E0 n).piece u),
          frameCoeff F ((E0 n).castPiece h y) idx = frameCoeff F y idx := fun h _ ↦ by
        subst h; rfl
      exact hcast _ _
    | succ m ih =>
      intro k' g; rw [GradedP2Module.actPow_succ]
      have hcast : ∀ {u v : ℤ} (h : u = v) (y : (E0 n).piece u),
          frameCoeff F ((E0 n).castPiece h y) idx = frameCoeff F y idx := fun h _ ↦ by
        subst h; rfl
      rw [hcast, frameCoeff_act, ih, pow_succ']; ring
  have hcast : ∀ {u v : ℤ} (h : u = v) (y : (E0 n).piece u),
      frameCoeff F ((E0 n).castPiece h y) idx = frameCoeff F y idx := fun h _ ↦ by
    subst h; rfl
  rw [(E0 n).actHomog_monomial D e _ hdeg, frameCoeff_smul, hcast, GradedP2Module.actMonom_apply,
    hcast, hmon_act, hmon_act, hmon_act, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three, MvPolynomial.C_mul']
  rw [smul_mul_assoc]; congr 1; ring

private lemma actHomog_mem_lineFiltration_of_dvd {a : Fin 3 → ℂ} (ha : a ≠ 0) {n d D : ℕ}
    {P : Poly3} (hP : P.IsHomogeneous D)
    (hdvd : linearFormPoly a ^ orbifoldExp (2 * n) 3 d ⟨0, by omega⟩ ∣ P)
    (k : ℤ) (f : (E0 n).piece k) :
    (E0 n).actHomog D P k f ∈ (lineFiltrationSubmodule ha (2 * n) 3 d).sub (k + D) := by
  let F := linearFrameOfNeZero ha
  rw [mem_lineFiltrationSubmodule_iff_frame ha F (2 * n) 3 d]
  intro idx
  change F.form 0 ^ _ ∣ frameCoeff F ((E0 n).actHomog D P k f) idx
  rw [frameCoeff_actHomog F hP, F.form_zero]
  have hle := orbifoldExp_le_zero (2 * n) 3 d
    ⟨triA idx, by have := triA_add_triB_add_triC idx; omega⟩
  exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ hle) hdvd) _

private lemma exists_elim_combo {d : ℕ} (A : LineArrangementForms d) {i j : Fin 3} (hij : i ≠ j)
    {r s : Fin d} (hrs : r ≠ s) :
    ∃ α β γ : ℂ,
      MvPolynomial.X j - MvPolynomial.C γ * MvPolynomial.X i =
        MvPolynomial.C α * A.linePoly r + MvPolynomial.C β * A.linePoly s := by
  obtain ⟨hc0, hc1, hc2⟩ := cross3_coords_ne_zero A hrs
  simp only [cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc0 hc1 hc2
  have hL : ∀ t : Fin d, A.linePoly t =
      MvPolynomial.C (A.forms t 0) * MvPolynomial.X 0 +
      MvPolynomial.C (A.forms t 1) * MvPolynomial.X 1 +
      MvPolynomial.C (A.forms t 2) * MvPolynomial.X 2 := fun t ↦ by
    simp only [LineArrangementForms.linePoly_eq, linearFormPoly_def, MvPolynomial.C_mul']
  rw [hL r, hL s]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · change ∃ α β γ, MvPolynomial.X 1 - MvPolynomial.C γ * MvPolynomial.X 0 = _
    refine ⟨A.forms s 2 / (A.forms r 1 * A.forms s 2 - A.forms r 2 * A.forms s 1),
      -(A.forms r 2 / (A.forms r 1 * A.forms s 2 - A.forms r 2 * A.forms s 1)),
      -(A.forms r 0 * A.forms s 2 - A.forms r 2 * A.forms s 0) /
        (A.forms r 1 * A.forms s 2 - A.forms r 2 * A.forms s 1), ?_⟩
    have hne : A.forms r 1 * A.forms s 2 - A.forms r 2 * A.forms s 1 ≠ 0 := hc0
    have hmul : ∀ u : Poly3, MvPolynomial.C (A.forms r 1 * A.forms s 2 -
        A.forms r 2 * A.forms s 1) * u = 0 → u = 0 := fun u hu ↦
      (mul_eq_zero.mp hu).resolve_left (MvPolynomial.C_ne_zero.mpr hne)
    apply eq_of_sub_eq_zero; apply hmul; simp only [mul_sub, mul_add, ← mul_assoc, ← map_mul]
    rw [mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne, mul_neg, mul_div_cancel₀ _ hne]
    simp only [map_neg, map_sub, map_mul]; ring
  · change ∃ α β γ, MvPolynomial.X 2 - MvPolynomial.C γ * MvPolynomial.X 0 = _
    refine ⟨A.forms s 1 / (A.forms r 2 * A.forms s 1 - A.forms r 1 * A.forms s 2),
      -(A.forms r 1 / (A.forms r 2 * A.forms s 1 - A.forms r 1 * A.forms s 2)),
      -(A.forms r 0 * A.forms s 1 - A.forms r 1 * A.forms s 0) /
        (A.forms r 2 * A.forms s 1 - A.forms r 1 * A.forms s 2), ?_⟩
    have hne : A.forms r 2 * A.forms s 1 - A.forms r 1 * A.forms s 2 ≠ 0 := by
      intro h; exact hc0 (by linear_combination -h)
    have hmul : ∀ u : Poly3, MvPolynomial.C (A.forms r 2 * A.forms s 1 -
        A.forms r 1 * A.forms s 2) * u = 0 → u = 0 := fun u hu ↦
      (mul_eq_zero.mp hu).resolve_left (MvPolynomial.C_ne_zero.mpr hne)
    apply eq_of_sub_eq_zero; apply hmul; simp only [mul_sub, mul_add, ← mul_assoc, ← map_mul]
    rw [mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne, mul_neg, mul_div_cancel₀ _ hne]
    simp only [map_neg, map_sub, map_mul]; ring
  · change ∃ α β γ, MvPolynomial.X 0 - MvPolynomial.C γ * MvPolynomial.X 1 = _
    refine ⟨A.forms s 2 / (A.forms r 0 * A.forms s 2 - A.forms r 2 * A.forms s 0),
      -(A.forms r 2 / (A.forms r 0 * A.forms s 2 - A.forms r 2 * A.forms s 0)),
      -(A.forms r 1 * A.forms s 2 - A.forms r 2 * A.forms s 1) /
        (A.forms r 0 * A.forms s 2 - A.forms r 2 * A.forms s 0), ?_⟩
    have hne : A.forms r 0 * A.forms s 2 - A.forms r 2 * A.forms s 0 ≠ 0 := by
      intro h; exact hc1 (by linear_combination -h)
    have hmul : ∀ u : Poly3, MvPolynomial.C (A.forms r 0 * A.forms s 2 -
        A.forms r 2 * A.forms s 0) * u = 0 → u = 0 := fun u hu ↦
      (mul_eq_zero.mp hu).resolve_left (MvPolynomial.C_ne_zero.mpr hne)
    apply eq_of_sub_eq_zero; apply hmul; simp only [mul_sub, mul_add, ← mul_assoc, ← map_mul]
    rw [mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne, mul_neg, mul_div_cancel₀ _ hne]
    simp only [map_neg, map_sub, map_mul]; ring
  · exact (hij rfl).elim
  · change ∃ α β γ, MvPolynomial.X 2 - MvPolynomial.C γ * MvPolynomial.X 1 = _
    refine ⟨A.forms s 0 / (A.forms r 2 * A.forms s 0 - A.forms r 0 * A.forms s 2),
      -(A.forms r 0 / (A.forms r 2 * A.forms s 0 - A.forms r 0 * A.forms s 2)),
      -(A.forms r 1 * A.forms s 0 - A.forms r 0 * A.forms s 1) /
        (A.forms r 2 * A.forms s 0 - A.forms r 0 * A.forms s 2), ?_⟩
    have hne : A.forms r 2 * A.forms s 0 - A.forms r 0 * A.forms s 2 ≠ 0 := hc1
    have hmul : ∀ u : Poly3, MvPolynomial.C (A.forms r 2 * A.forms s 0 -
        A.forms r 0 * A.forms s 2) * u = 0 → u = 0 := fun u hu ↦
      (mul_eq_zero.mp hu).resolve_left (MvPolynomial.C_ne_zero.mpr hne)
    apply eq_of_sub_eq_zero; apply hmul; simp only [mul_sub, mul_add, ← mul_assoc, ← map_mul]
    rw [mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne, mul_neg, mul_div_cancel₀ _ hne]
    simp only [map_neg, map_sub, map_mul]; ring
  · change ∃ α β γ, MvPolynomial.X 0 - MvPolynomial.C γ * MvPolynomial.X 2 = _
    refine ⟨A.forms s 1 / (A.forms r 0 * A.forms s 1 - A.forms r 1 * A.forms s 0),
      -(A.forms r 1 / (A.forms r 0 * A.forms s 1 - A.forms r 1 * A.forms s 0)),
      -(A.forms r 2 * A.forms s 1 - A.forms r 1 * A.forms s 2) /
        (A.forms r 0 * A.forms s 1 - A.forms r 1 * A.forms s 0), ?_⟩
    have hne : A.forms r 0 * A.forms s 1 - A.forms r 1 * A.forms s 0 ≠ 0 := hc2
    have hmul : ∀ u : Poly3, MvPolynomial.C (A.forms r 0 * A.forms s 1 -
        A.forms r 1 * A.forms s 0) * u = 0 → u = 0 := fun u hu ↦
      (mul_eq_zero.mp hu).resolve_left (MvPolynomial.C_ne_zero.mpr hne)
    apply eq_of_sub_eq_zero; apply hmul; simp only [mul_sub, mul_add, ← mul_assoc, ← map_mul]
    rw [mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne, mul_neg, mul_div_cancel₀ _ hne]
    simp only [map_neg, map_sub, map_mul]; ring
  · change ∃ α β γ, MvPolynomial.X 1 - MvPolynomial.C γ * MvPolynomial.X 2 = _
    refine ⟨A.forms s 0 / (A.forms r 1 * A.forms s 0 - A.forms r 0 * A.forms s 1),
      -(A.forms r 0 / (A.forms r 1 * A.forms s 0 - A.forms r 0 * A.forms s 1)),
      -(A.forms r 2 * A.forms s 0 - A.forms r 0 * A.forms s 2) /
        (A.forms r 1 * A.forms s 0 - A.forms r 0 * A.forms s 1), ?_⟩
    have hne : A.forms r 1 * A.forms s 0 - A.forms r 0 * A.forms s 1 ≠ 0 := by
      intro h; exact hc2 (by linear_combination -h)
    have hmul : ∀ u : Poly3, MvPolynomial.C (A.forms r 1 * A.forms s 0 -
        A.forms r 0 * A.forms s 1) * u = 0 → u = 0 := fun u hu ↦
      (mul_eq_zero.mp hu).resolve_left (MvPolynomial.C_ne_zero.mpr hne)
    apply eq_of_sub_eq_zero; apply hmul; simp only [mul_sub, mul_add, ← mul_assoc, ← map_mul]
    rw [mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne, mul_neg, mul_div_cancel₀ _ hne]
    simp only [map_neg, map_sub, map_mul]; ring
  · exact (hij rfl).elim

private lemma add_pow_two_mul_split (c : ℕ) (x y : Poly3) (hx : x.IsHomogeneous 1)
    (hy : y.IsHomogeneous 1) :
    ∃ A B : Poly3, A.IsHomogeneous c ∧ B.IsHomogeneous c ∧
      (x + y) ^ (2 * c) = A * x ^ c + B * y ^ c := by
  classical
  let s1 : Finset ℕ := (Finset.range (2 * c + 1)).filter fun m ↦ c ≤ m
  let s2 : Finset ℕ := (Finset.range (2 * c + 1)).filter fun m ↦ ¬ (c ≤ m)
  refine ⟨∑ m ∈ s1, MvPolynomial.C ((2 * c).choose m : ℂ) * x ^ (m - c) * y ^ (2 * c - m),
    ∑ m ∈ s2, MvPolynomial.C ((2 * c).choose m : ℂ) * x ^ m * y ^ (2 * c - m - c), ?_, ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
    have hm1 := (Finset.mem_filter.mp hm).1
    have hm2 := (Finset.mem_filter.mp hm).2
    have hlt : m < 2 * c + 1 := Finset.mem_range.mp hm1
    have hC := MvPolynomial.isHomogeneous_C (Fin 3) (((2 * c).choose m : ℂ))
    have h1 := hC.mul (hx.pow (m - c))
    have h2 := h1.mul (hy.pow (2 * c - m))
    rwa [show 0 + 1 * (m - c) + 1 * (2 * c - m) = c by omega] at h2
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
    have hm1 := (Finset.mem_filter.mp hm).1
    have hm2 := (Finset.mem_filter.mp hm).2
    have hlt : m < 2 * c + 1 := Finset.mem_range.mp hm1
    have hC := MvPolynomial.isHomogeneous_C (Fin 3) (((2 * c).choose m : ℂ))
    have h1 := hC.mul (hx.pow m)
    have h2 := h1.mul (hy.pow (2 * c - m - c))
    rwa [show 0 + 1 * m + 1 * (2 * c - m - c) = c by omega] at h2
  · rw [add_pow, ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * c + 1)) (fun m ↦ c ≤ m),
      Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm2 := (Finset.mem_filter.mp hm).2
      have hxpow : x ^ m = x ^ (m - c) * x ^ c := by rw [← pow_add, Nat.sub_add_cancel hm2]
      rw [hxpow, show ((2 * c).choose m : Poly3) = MvPolynomial.C ((2 * c).choose m : ℂ) by simp]
      ring
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      have hm2 := (Finset.mem_filter.mp hm).2
      have hypow : y ^ (2 * c - m) = y ^ (2 * c - m - c) * y ^ c := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hypow, show ((2 * c).choose m : Poly3) = MvPolynomial.C ((2 * c).choose m : ℂ) by simp]
      ring

private lemma prod_sub_prod_dvd {α : Type*} (s : Finset α) (u : Poly3) (a b : α → Poly3)
    (ha : ∀ x ∈ s, u ∣ a x) :
    u ∣ (∏ x ∈ s, (a x + b x)) - ∏ x ∈ s, b x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have h1 : (a x + b x) * ∏ y ∈ s, (a y + b y) - b x * ∏ y ∈ s, b y =
        a x * ∏ y ∈ s, (a y + b y) + b x * ((∏ y ∈ s, (a y + b y)) - ∏ y ∈ s, b y) := by ring
    rw [h1]
    exact dvd_add (dvd_mul_of_dvd_left (ha x (Finset.mem_insert_self x s)) _)
      (dvd_mul_of_dvd_right (ih fun y hy ↦ ha y (Finset.mem_insert_of_mem hy)) _)

private lemma prod_isHomogeneous {α : Type*} (s : Finset α) (m : ℕ) (f : α → Poly3)
    (hf : ∀ x ∈ s, (f x).IsHomogeneous m) :
    (∏ x ∈ s, f x).IsHomogeneous (s.card * m) := by
  classical
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.isHomogeneous_one]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, Nat.succ_mul, add_comm]
    exact (hf x (Finset.mem_insert_self x s)).mul
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

theorem exists_coker_annihilator_prod {d : ℕ} (A : LineArrangementForms d) (n : ℕ)
    {i j : Fin 3} (hij : i ≠ j) :
    let c0 := orbifoldExp (2 * n) 3 d ⟨0, by omega⟩
    let D := d * (d - 1) * (2 * c0)
    ∃ γ : Fin d → Fin d → ℂ,
      let P : Poly3 := ∏ r : Fin d, ∏ s ∈ Finset.univ.erase r,
        (MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i) ^ (2 * c0)
      P.IsHomogeneous D ∧
      (∀ (k : ℤ) (z : (orbifoldCoker A n).piece k),
        (orbifoldCoker A n).actHomog D P k z = 0) := by
  classical
  intro c0 D
  have hchoose : ∀ (r s : Fin d), ∃ α β γ : ℂ,
      r ≠ s → MvPolynomial.X j - MvPolynomial.C γ * MvPolynomial.X i =
        MvPolynomial.C α * A.linePoly r + MvPolynomial.C β * A.linePoly s := fun r s ↦ by
    by_cases h : r = s
    · exact ⟨0, 0, 0, fun hne ↦ (hne h).elim⟩
    · obtain ⟨α, β, γ, hγ⟩ := exists_elim_combo A hij h
      exact ⟨α, β, γ, fun _ ↦ hγ⟩
  let α : Fin d → Fin d → ℂ := fun r s ↦ (hchoose r s).choose
  let β : Fin d → Fin d → ℂ := fun r s ↦ (hchoose r s).choose_spec.choose
  let γ : Fin d → Fin d → ℂ := fun r s ↦ (hchoose r s).choose_spec.choose_spec.choose
  have hcomb : ∀ r s, r ≠ s → MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i =
      MvPolynomial.C (α r s) * A.linePoly r + MvPolynomial.C (β r s) * A.linePoly s :=
    fun r s ↦ (hchoose r s).choose_spec.choose_spec.choose_spec
  have hsplit : ∀ r s, ∃ P1 P2 : Poly3, P1.IsHomogeneous c0 ∧ P2.IsHomogeneous c0 ∧
      (r ≠ s → (MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i) ^ (2 * c0) =
        P1 * A.linePoly r ^ c0 + P2 * A.linePoly s ^ c0) := fun r s ↦ by
    by_cases h : r = s
    · exact ⟨0, 0, MvPolynomial.isHomogeneous_zero _ _ _,
        MvPolynomial.isHomogeneous_zero _ _ _, fun hne ↦ (hne h).elim⟩
    · have h1 : (MvPolynomial.C (α r s) * A.linePoly r).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (α r s)).mul
          (linearFormPoly_isHomogeneous (A.forms r))
      have h2 : (MvPolynomial.C (β r s) * A.linePoly s).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (β r s)).mul
          (linearFormPoly_isHomogeneous (A.forms s))
      obtain ⟨A0, B0, hA0, hB0, heq⟩ := add_pow_two_mul_split c0 _ _ h1 h2
      refine ⟨A0 * MvPolynomial.C (α r s) ^ c0, B0 * MvPolynomial.C (β r s) ^ c0, ?_, ?_, ?_⟩
      · simpa using hA0.mul ((MvPolynomial.isHomogeneous_C (Fin 3) (α r s)).pow c0)
      · simpa using hB0.mul ((MvPolynomial.isHomogeneous_C (Fin 3) (β r s)).pow c0)
      · intro _; rw [hcomb r s h, heq, mul_pow, mul_pow]; ring
  let A_rs : Fin d → Fin d → Poly3 := fun r s ↦ (hsplit r s).choose
  let B_rs : Fin d → Fin d → Poly3 := fun r s ↦ (hsplit r s).choose_spec.choose
  have hA_hom : ∀ r s, (A_rs r s).IsHomogeneous c0 :=
    fun r s ↦ (hsplit r s).choose_spec.choose_spec.1
  have hB_hom : ∀ r s, (B_rs r s).IsHomogeneous c0 :=
    fun r s ↦ (hsplit r s).choose_spec.choose_spec.2.1
  have hAB_eq : ∀ r s, r ≠ s →
      (MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i) ^ (2 * c0) =
        A_rs r s * A.linePoly r ^ c0 + B_rs r s * A.linePoly s ^ c0 :=
    fun r s ↦ (hsplit r s).choose_spec.choose_spec.2.2
  refine ⟨γ, ?_, ?_⟩
  · let U : Fin d → Poly3 := fun r ↦ ∏ s ∈ Finset.univ.erase r,
      (MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i) ^ (2 * c0)
    have hU_hom : ∀ r, (U r).IsHomogeneous ((d - 1) * (2 * c0)) := fun r ↦ by
      have hcard : (Finset.univ.erase r : Finset (Fin d)).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
      rw [← hcard]
      refine prod_isHomogeneous _ (2 * c0) _ fun s _ ↦ ?_
      have hlin :
          (MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i).IsHomogeneous 1 := by
        have h1 : (MvPolynomial.X j : Poly3).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ j
        have h2 : (MvPolynomial.C (γ r s) * MvPolynomial.X i).IsHomogeneous 1 := by
          simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (γ r s)).mul
            (MvPolynomial.isHomogeneous_X ℂ i)
        simpa [sub_eq_add_neg] using h1.add h2.neg
      simpa using hlin.pow (2 * c0)
    have hP := prod_isHomogeneous (Finset.univ : Finset (Fin d)) ((d - 1) * (2 * c0)) U
      (fun r _ ↦ hU_hom r)
    rw [Finset.card_univ, Fintype.card_fin, ← mul_assoc] at hP
    exact hP
  · intro k z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    let U : Fin d → Poly3 := fun r ↦ ∏ s ∈ Finset.univ.erase r,
      (MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i) ^ (2 * c0)
    let T : Fin d → Poly3 := fun r ↦ ∏ s ∈ Finset.univ.erase r, (B_rs r s * A.linePoly s ^ c0)
    let V : Fin d → Poly3 := fun r ↦ ∏ u ∈ Finset.univ.erase r, U u
    let R : Fin d → Poly3 := fun r ↦ T r * V r
    let P : Poly3 := ∏ r : Fin d, U r
    have hU_hom : ∀ r, (U r).IsHomogeneous ((d - 1) * (2 * c0)) := fun r ↦ by
      have hcard : (Finset.univ.erase r : Finset (Fin d)).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
      rw [← hcard]
      refine prod_isHomogeneous _ (2 * c0) _ fun s _ ↦ ?_
      have hlin :
          (MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i).IsHomogeneous 1 := by
        have h1 : (MvPolynomial.X j : Poly3).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ j
        have h2 : (MvPolynomial.C (γ r s) * MvPolynomial.X i).IsHomogeneous 1 := by
          simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (γ r s)).mul
            (MvPolynomial.isHomogeneous_X ℂ i)
        simpa [sub_eq_add_neg] using h1.add h2.neg
      simpa using hlin.pow (2 * c0)
    have hT_hom : ∀ r, (T r).IsHomogeneous ((d - 1) * (2 * c0)) := fun r ↦ by
      have hcard : (Finset.univ.erase r : Finset (Fin d)).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
      rw [← hcard]
      refine prod_isHomogeneous _ (2 * c0) _ fun s _ ↦ ?_
      have h := (hB_hom r s).mul ((linearFormPoly_isHomogeneous (A.forms s)).pow c0)
      rwa [show c0 + 1 * c0 = 2 * c0 by omega] at h
    have hV_hom : ∀ r, (V r).IsHomogeneous ((d - 1) * ((d - 1) * (2 * c0))) := fun r ↦ by
      have hcard : (Finset.univ.erase r : Finset (Fin d)).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
      simpa only [hcard] using prod_isHomogeneous (Finset.univ.erase r) ((d - 1) * (2 * c0)) U
        (fun u _ ↦ hU_hom u)
    have hR_hom : ∀ r, (R r).IsHomogeneous D := fun r ↦ by
      have h := (hT_hom r).mul (hV_hom r)
      have hd1 : 1 ≤ d := by have := A.hd; omega
      have heq : (d - 1) * (2 * c0) + (d - 1) * ((d - 1) * (2 * c0)) = D := by
        dsimp only [D]; zify [hd1]; ring
      rwa [heq] at h
    have hP_hom : P.IsHomogeneous D := by
      have h := prod_isHomogeneous (Finset.univ : Finset (Fin d)) ((d - 1) * (2 * c0)) U
        (fun r _ ↦ hU_hom r)
      rw [Finset.card_univ, Fintype.card_fin, ← mul_assoc] at h
      exact h
    have hR_dvd_other : ∀ r r0, r ≠ r0 → A.linePoly r0 ^ c0 ∣ R r := fun r r0 hne ↦ by
      have hmem : r0 ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      have hd1 : A.linePoly r0 ^ c0 ∣ B_rs r r0 * A.linePoly r0 ^ c0 := dvd_mul_left _ _
      exact dvd_mul_of_dvd_left
        (dvd_trans hd1 (Finset.dvd_prod_of_mem (fun s ↦ B_rs r s * A.linePoly s ^ c0) hmem)) _
    have hP_sub_R_dvd : ∀ r0, A.linePoly r0 ^ c0 ∣ P - R r0 := fun r0 ↦ by
      have hPeq : P = U r0 * V r0 := (Finset.mul_prod_erase Finset.univ U (Finset.mem_univ r0)).symm
      rw [hPeq]; dsimp only [R]; rw [← sub_mul]
      refine dvd_mul_of_dvd_left ?_ _
      have hUeq : U r0 = ∏ s ∈ Finset.univ.erase r0,
          (A_rs r0 s * A.linePoly r0 ^ c0 + B_rs r0 s * A.linePoly s ^ c0) :=
        Finset.prod_congr rfl fun s hs ↦ hAB_eq r0 s (Finset.mem_erase.mp hs).1.symm
      rw [hUeq]
      exact prod_sub_prod_dvd _ _ _ _ fun s _ ↦ dvd_mul_left _ _
    have hlift : ∀ r : Fin d, ∃ f : (E0 n).piece k,
        (gradedQuotMk (lineFiltrationSubmodule (A.ne_zero r) (2 * n) 3 d)).map k f = y r :=
      fun r ↦ Submodule.Quotient.mk_surjective _ (y r)
    let f : Fin d → (E0 n).piece k := fun r ↦ (hlift r).choose
    have hf :
        ∀ r, (gradedQuotMk (lineFiltrationSubmodule (A.ne_zero r) (2 * n) 3 d)).map k (f r) =
          y r :=
      fun r ↦ (hlift r).choose_spec
    let g : (E0 n).piece (k + D) := ∑ r : Fin d, (E0 n).actHomog D (R r) k (f r)
    dsimp only [orbifoldCoker]
    change (gradedQuot (diagImageSubmodule A n)).actHomog D P k
      ((gradedQuotMk (diagImageSubmodule A n)).map k y) = 0
    rw [← map_actHomog (gradedQuotMk (diagImageSubmodule A n)) hP_hom]
    change Submodule.Quotient.mk ((prodLineQuot A n).actHomog D P k y) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨(gradedQuotMk (orbifoldSubmodule A n)).map (k + D) g, ?_⟩
    funext r0
    change (gradedQuotMk (lineFiltrationSubmodule (A.ne_zero r0) (2 * n) 3 d)).map (k + D) g =
      ((prodLineQuot A n).actHomog D P k y) r0
    have hpi : ((prodLineQuot A n).actHomog D P k y) r0 =
        (gradedQuot (lineFiltrationSubmodule (A.ne_zero r0) (2 * n) 3 d)).actHomog D P k (y r0) :=
      gradedPi_actHomog (fun i ↦ lineFiltrationQuot (A.ne_zero i) (2 * n) 3 d) hP_hom k y r0
    have hmq : ((gradedQuotMk (lineFiltrationSubmodule (A.ne_zero r0) (2 * n) 3 d)).map (k + D))
        ((E0 n).actHomog D P k (f r0)) =
        (gradedQuot (lineFiltrationSubmodule (A.ne_zero r0) (2 * n) 3 d)).actHomog D P k
          (y r0) := by
      have := map_actHomog (gradedQuotMk (lineFiltrationSubmodule (A.ne_zero r0) (2 * n) 3 d))
        hP_hom k (f r0)
      rwa [hf r0] at this
    rw [hpi, ← hmq]
    change Submodule.Quotient.mk g = Submodule.Quotient.mk ((E0 n).actHomog D P k (f r0))
    rw [Submodule.Quotient.eq]
    have hdiff : g - (E0 n).actHomog D P k (f r0) =
        (∑ r ∈ Finset.univ.erase r0, (E0 n).actHomog D (R r) k (f r)) -
          (E0 n).actHomog D (P - R r0) k (f r0) := by
      dsimp only [g]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0), actHomog_sub]
      abel
    rw [hdiff]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun r hr ↦ ?_) ?_
    · exact actHomog_mem_lineFiltration_of_dvd (A.ne_zero r0) (hR_hom r)
        (hR_dvd_other r r0 (Finset.mem_erase.mp hr).1) k (f r)
    · have hsub_hom : (P - R r0).IsHomogeneous D := by
        simpa [sub_eq_add_neg] using hP_hom.add (hR_hom r0).neg
      exact actHomog_mem_lineFiltration_of_dvd (A.ne_zero r0) hsub_hom
        (hP_sub_R_dvd r0) k (f r0)

theorem orbifoldCoker_hinv {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    ∀ i j : Fin 3, ∃ (N : ℕ) (Q : Poly3), Q.IsHomogeneous N ∧
      ∀ (k : ℤ) (x : (orbifoldCoker A n).piece k),
        (orbifoldCoker A n).castPiece (by push_cast; omega)
          ((orbifoldCoker A n).actPow j (N + 1) k x) =
          (orbifoldCoker A n).act i (k + N) ((orbifoldCoker A n).actHomog N Q k x) := by
  classical
  intro i j
  by_cases hij : i = j
  · subst hij
    refine ⟨0, 1, MvPolynomial.isHomogeneous_one (Fin 3) ℂ, fun k x ↦ ?_⟩
    rw [show (1 : Poly3) = MvPolynomial.monomial 0 1 by simp,
      (orbifoldCoker A n).actHomog_monomial 0 0 1 (by simp)]
    simp only [one_smul, GradedP2Module.actMonom_apply, Finsupp.coe_zero, Pi.zero_apply,
      GradedP2Module.actPow_zero, GradedP2Module.castPiece_trans, GradedP2Module.castPiece_refl,
      GradedP2Module.actPow_succ, GradedP2Module.castPiece_act]
  · let c0 := orbifoldExp (2 * n) 3 d ⟨0, by omega⟩
    by_cases hc0 : c0 = 0
    · have hzero : ∀ (k : ℤ) (x : (orbifoldCoker A n).piece k), x = 0 := fun k x ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk y = 0; rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨0, ?_⟩; funext r; rw [map_zero]
        obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (y r)
        rw [← hf]; symm; change Submodule.Quotient.mk f = 0; rw [Submodule.Quotient.mk_eq_zero]
        let F := linearFrameOfNeZero (A.ne_zero r)
        rw [mem_lineFiltrationSubmodule_iff_frame (A.ne_zero r) F (2 * n) 3 d]
        intro idx
        have hle := orbifoldExp_le_zero (2 * n) 3 d
          ⟨triA idx, by have := triA_add_triB_add_triC idx; omega⟩
        have h0 : orbifoldExp (2 * n) 3 d
            ⟨triA idx, by have := triA_add_triB_add_triC idx; omega⟩ = 0 := by
          change _ ≤ c0 at hle; omega
        rw [h0, pow_zero]; exact one_dvd _
      exact ⟨0, 1, MvPolynomial.isHomogeneous_one (Fin 3) ℂ, fun k x ↦
        (hzero _ _).trans (hzero _ _).symm⟩
    · obtain ⟨γ, hP_hom, hP_kill⟩ := exists_coker_annihilator_prod A n hij
      let D := d * (d - 1) * (2 * c0)
      have hD_pos : 1 ≤ D := by
        have hd3 := A.hd; dsimp only [D]
        have h1 : 1 ≤ d * (d - 1) := Nat.mul_pos (by omega) (by omega)
        have h2 : 1 ≤ 2 * c0 := by omega
        exact Nat.mul_pos h1 h2
      let P : Poly3 := ∏ r : Fin d, ∏ s ∈ Finset.univ.erase r,
        (MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i) ^ (2 * c0)
      have hdvd_Xi : MvPolynomial.X i ∣ MvPolynomial.X j ^ D - P := by
        have h1 : ∀ (r : Fin d) (s : Fin d), MvPolynomial.X i ∣
            MvPolynomial.X j ^ (2 * c0) -
              (MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i) ^ (2 * c0) := by
          intro r s
          have hsub : (MvPolynomial.X j : Poly3) =
              MvPolynomial.C (γ r s) * MvPolynomial.X i +
                (MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i) := by ring
          have hpow : (MvPolynomial.X j : Poly3) ^ (2 * c0) -
              (MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i) ^ (2 * c0) =
              ∑ m ∈ Finset.range (2 * c0),
                (MvPolynomial.C (γ r s) * MvPolynomial.X i) ^ (m + 1) *
                  (MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i) ^
                    (2 * c0 - (m + 1)) * ((2 * c0).choose (m + 1) : Poly3) := by
            have h1 := congr_arg (fun t : Poly3 ↦ t ^ (2 * c0)) hsub
            rw [add_pow, Finset.sum_range_succ'] at h1
            simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, one_mul,
              Nat.sub_zero] at h1
            linear_combination h1
          rw [hpow]
          refine Finset.dvd_sum fun m _ ↦ ?_
          rw [mul_pow, pow_succ]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (dvd_mul_left _ _) _) _) _
        have hinner : ∀ r : Fin d, MvPolynomial.X i ∣
            MvPolynomial.X j ^ ((d - 1) * (2 * c0)) -
              ∏ s ∈ Finset.univ.erase r,
                (MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i) ^ (2 * c0) := by
          intro r
          have hcard : (Finset.univ.erase r : Finset (Fin d)).card = d - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
          have hpow : (MvPolynomial.X j : Poly3) ^ ((d - 1) * (2 * c0)) =
              ∏ _s ∈ Finset.univ.erase r, (MvPolynomial.X j : Poly3) ^ (2 * c0) := by
            rw [Finset.prod_const, hcard, ← pow_mul, mul_comm]
          rw [hpow]
          have hrew : (∏ _s ∈ Finset.univ.erase r, (MvPolynomial.X j : Poly3) ^ (2 * c0)) =
              ∏ s ∈ Finset.univ.erase r,
                ((MvPolynomial.X j ^ (2 * c0) -
                  (MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i) ^ (2 * c0)) +
                  (MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i) ^ (2 * c0)) :=
            Finset.prod_congr rfl fun s _ ↦ by ring
          rw [hrew]
          exact prod_sub_prod_dvd _ _ _ _ fun s _ ↦ h1 r s
        have hpow_all : (MvPolynomial.X j : Poly3) ^ D =
            ∏ _r : Fin d, (MvPolynomial.X j : Poly3) ^ ((d - 1) * (2 * c0)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm,
            ← mul_assoc]
        rw [hpow_all]
        have hrew : (∏ _r : Fin d, (MvPolynomial.X j : Poly3) ^ ((d - 1) * (2 * c0))) =
            ∏ r : Fin d,
              ((MvPolynomial.X j ^ ((d - 1) * (2 * c0)) -
                ∏ s ∈ Finset.univ.erase r,
                  (MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i) ^ (2 * c0)) +
                ∏ s ∈ Finset.univ.erase r,
                  (MvPolynomial.X j - MvPolynomial.C (γ r s) * MvPolynomial.X i) ^ (2 * c0)) :=
          Finset.prod_congr rfl fun r _ ↦ by ring
        rw [hrew]
        exact prod_sub_prod_dvd _ _ _ _ fun r _ ↦ hinner r
      let Q : Poly3 := divXPow i 1 (MvPolynomial.X j ^ D - P)
      have hP_hom' : P.IsHomogeneous D := hP_hom
      have hDiff_hom : (MvPolynomial.X j ^ D - P).IsHomogeneous D := by
        have h1 : (MvPolynomial.X j ^ D : Poly3).IsHomogeneous D := by
          simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow D
        simpa [sub_eq_add_neg] using h1.add hP_hom'.neg
      have hQ_hom : Q.IsHomogeneous (D - 1) := divXPow_isHomogeneous (i := i) hDiff_hom hD_pos
      have hQ_eq : MvPolynomial.X i * Q = MvPolynomial.X j ^ D - P := by
        have := X_pow_mul_divXPow
          (by rwa [pow_one] : MvPolynomial.X i ^ 1 ∣ MvPolynomial.X j ^ D - P)
        simpa only [pow_one] using this
      refine ⟨D - 1, Q, hQ_hom, fun k x ↦ ?_⟩
      have hD_eq : D - 1 + 1 = D := Nat.sub_add_cancel hD_pos
      have hmul : (orbifoldCoker A n).actHomog (1 + (D - 1)) (MvPolynomial.X i * Q) k x =
          (orbifoldCoker A n).castPiece (by omega)
            ((orbifoldCoker A n).actHomog 1 (MvPolynomial.X i) (k + ((D - 1 : ℕ) : ℤ))
              ((orbifoldCoker A n).actHomog (D - 1) Q k x)) :=
        (orbifoldCoker A n).actHomog_mul (MvPolynomial.isHomogeneous_X ℂ i) hQ_hom k x
      have hcongr : ∀ {a b : ℕ} (hab : a = b) (R : Poly3),
          (orbifoldCoker A n).actHomog a R k x =
            (orbifoldCoker A n).castPiece (by subst hab; rfl)
              ((orbifoldCoker A n).actHomog b R k x) := by
        intro a b hab; subst hab; intro _; rfl
      have h1 : (orbifoldCoker A n).actHomog D (MvPolynomial.X i * Q) k x =
          (orbifoldCoker A n).actPow j D k x := by
        rw [hQ_eq, actHomog_sub, hP_kill k x, sub_zero, actHomog_X_pow]
      rw [hcongr (show 1 + (D - 1) = D by omega), h1, (orbifoldCoker A n).actHomog_X] at hmul
      have hfin := congrArg ((orbifoldCoker A n).castPiece
        (show k + ((1 + (D - 1) : ℕ) : ℤ) = (k + (D - 1 : ℕ)) + 1 by push_cast; omega)) hmul
      simp only [GradedP2Module.castPiece_trans, GradedP2Module.castPiece_refl] at hfin
      rw [← hfin]
      rw [(orbifoldCoker A n).actPow_congr j hD_eq, GradedP2Module.castPiece_trans]


theorem orbifoldQuot_def {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    orbifoldQuot A n = gradedQuot (orbifoldSubmodule A n) := rfl

theorem prodLineQuot_def {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    prodLineQuot A n =
      gradedPi (fun i : Fin d ↦ lineFiltrationQuot (A.ne_zero i) (2 * n) 3 d) := rfl

theorem orbifoldCoker_def {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    orbifoldCoker A n = gradedQuot (diagImageSubmodule A n) := rfl

end Projectivization

end
