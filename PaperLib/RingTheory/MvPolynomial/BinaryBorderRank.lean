module

public import PaperLib.RingTheory.MvPolynomial.BinaryApolarity
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Real-Rootedness, Real Waring Rank, and Real Border Rank of Binary Forms

Builds on `PaperLib.RingTheory.MvPolynomial.BinaryApolarity` to characterize real Waring rank
and real border rank of binary forms in `MvPolynomial (Fin 2) ℝ`:

- `MvPolynomial.IsRealRooted`, `MvPolynomial.IsSquarefreeRealRooted`: forms factoring over `ℝ` into
  nonzero (respectively, pairwise non-proportional) linear forms.
- `MvPolynomial.binaryEuclideanEquiv`: Euclidean identification of
  `homogeneousSubmodule (Fin 2) ℝ d` with `EuclideanSpace ℝ (Fin (d + 1))`, defining
  `MvPolynomial.HasBorderRankAtMost` and `MvPolynomial.borderRank`.
- `MvPolynomial.waringRank_le_deg_of_isHomogeneous`: Reznick's degree bound `waringRank f d ≤ d`
  (`1 ≤ d`) via equiangular rotating frames and the Intermediate Value Theorem.
- `MvPolynomial.waringRank_le_iff_exists_isSquarefreeRealRooted`,
  `MvPolynomial.borderRank_le_iff_exists_isRealRooted`: apolar characterizations of real Waring
  rank and real border rank (via compactness, Rouché's theorem, and Vandermonde approximation).
- Concrete cubic witnesses `X 0 ^ 2 * X 1` (`waringRank = 3`, `borderRank = 2`) and `X 0 ^ 3`
  (both `1`).

## Main declarations

- `MvPolynomial.IsRealRooted`, `MvPolynomial.IsSquarefreeRealRooted`.
- `MvPolynomial.binaryEuclideanEquiv`, `MvPolynomial.HasBorderRankAtMost`,
  `MvPolynomial.borderRank`, `MvPolynomial.borderRank_le_waringRank`.
- `MvPolynomial.waringRank_le_deg_of_isHomogeneous`,
  `MvPolynomial.borderRank_le_deg_of_isHomogeneous`.
- `MvPolynomial.waringRank_le_iff_exists_isSquarefreeRealRooted`,
  `MvPolynomial.borderRank_le_iff_exists_isRealRooted`.
- `MvPolynomial.waringRank_X_zero_sq_mul_X_one`, `MvPolynomial.borderRank_X_zero_sq_mul_X_one`,
  `MvPolynomial.waringRank_X_zero_cube`, `MvPolynomial.borderRank_X_zero_cube`.
-/

@[expose] public section

open scoped Function Matrix

namespace MvPolynomial

/-! ### 1. Real-Rootedness and Euclidean Border Rank -/

section RealRootedDefs

/-- A polynomial `φ : MvPolynomial (Fin 2) ℝ` is real-rooted of degree `s` if it is nonzero,
homogeneous of degree `s`, and a nonzero scalar multiple of a product of `s` nonzero linear
forms. -/
def IsRealRooted (φ : MvPolynomial (Fin 2) ℝ) (s : ℕ) : Prop :=
  φ ≠ 0 ∧ φ.IsHomogeneous s ∧
    ∃ (c : ℝ) (v : Fin s → (Fin 2 → ℝ)),
      c ≠ 0 ∧ (∀ i, v i ≠ 0) ∧ φ = C c * ∏ i : Fin s, linearForm (v i)

/-- A polynomial `φ : MvPolynomial (Fin 2) ℝ` is square-free real-rooted of degree `s` if it is
nonzero, homogeneous of degree `s`, and a nonzero scalar multiple of a product of `s` pairwise
non-proportional nonzero linear forms. -/
def IsSquarefreeRealRooted (φ : MvPolynomial (Fin 2) ℝ) (s : ℕ) : Prop :=
  φ ≠ 0 ∧ φ.IsHomogeneous s ∧
    ∃ (c : ℝ) (v : Fin s → (Fin 2 → ℝ)),
      c ≠ 0 ∧ (∀ i, v i ≠ 0) ∧ Pairwise (AreNonProportional on v) ∧
        φ = C c * ∏ i : Fin s, linearForm (v i)

theorem isRealRooted_def (φ : MvPolynomial (Fin 2) ℝ) (s : ℕ) :
    IsRealRooted φ s = (φ ≠ 0 ∧ φ.IsHomogeneous s ∧
      ∃ (c : ℝ) (v : Fin s → (Fin 2 → ℝ)),
        c ≠ 0 ∧ (∀ i, v i ≠ 0) ∧ φ = C c * ∏ i : Fin s, linearForm (v i)) := rfl

@[simp, grind =] theorem isRealRooted_iff {φ : MvPolynomial (Fin 2) ℝ} {s : ℕ} :
    IsRealRooted φ s ↔ φ ≠ 0 ∧ φ.IsHomogeneous s ∧
      ∃ (c : ℝ) (v : Fin s → (Fin 2 → ℝ)),
        c ≠ 0 ∧ (∀ i, v i ≠ 0) ∧ φ = C c * ∏ i : Fin s, linearForm (v i) := Iff.rfl

theorem isSquarefreeRealRooted_def (φ : MvPolynomial (Fin 2) ℝ) (s : ℕ) :
    IsSquarefreeRealRooted φ s = (φ ≠ 0 ∧ φ.IsHomogeneous s ∧
      ∃ (c : ℝ) (v : Fin s → (Fin 2 → ℝ)),
        c ≠ 0 ∧ (∀ i, v i ≠ 0) ∧ Pairwise (AreNonProportional on v) ∧
          φ = C c * ∏ i : Fin s, linearForm (v i)) := rfl

@[simp, grind =] theorem isSquarefreeRealRooted_iff {φ : MvPolynomial (Fin 2) ℝ} {s : ℕ} :
    IsSquarefreeRealRooted φ s ↔ φ ≠ 0 ∧ φ.IsHomogeneous s ∧
      ∃ (c : ℝ) (v : Fin s → (Fin 2 → ℝ)),
        c ≠ 0 ∧ (∀ i, v i ≠ 0) ∧ Pairwise (AreNonProportional on v) ∧
          φ = C c * ∏ i : Fin s, linearForm (v i) := Iff.rfl

theorem IsSquarefreeRealRooted.isRealRooted {φ : MvPolynomial (Fin 2) ℝ} {s : ℕ}
    (h : IsSquarefreeRealRooted φ s) : IsRealRooted φ s :=
  ⟨h.1, h.2.1, let ⟨c, v, hc, hv, _, hφ⟩ := h.2.2; ⟨c, v, hc, hv, hφ⟩⟩

theorem IsRealRooted.ne_zero {φ : MvPolynomial (Fin 2) ℝ} {s : ℕ} (h : IsRealRooted φ s) :
    φ ≠ 0 := h.1

theorem IsRealRooted.isHomogeneous {φ : MvPolynomial (Fin 2) ℝ} {s : ℕ} (h : IsRealRooted φ s) :
    φ.IsHomogeneous s := h.2.1

theorem IsSquarefreeRealRooted.ne_zero {φ : MvPolynomial (Fin 2) ℝ} {s : ℕ}
    (h : IsSquarefreeRealRooted φ s) : φ ≠ 0 := h.1

theorem IsSquarefreeRealRooted.isHomogeneous {φ : MvPolynomial (Fin 2) ℝ} {s : ℕ}
    (h : IsSquarefreeRealRooted φ s) : φ.IsHomogeneous s := h.2.1

theorem IsRealRooted.smul {φ : MvPolynomial (Fin 2) ℝ} {s : ℕ} {a : ℝ} (ha : a ≠ 0)
    (h : IsRealRooted φ s) : IsRealRooted (a • φ) s := by
  obtain ⟨h0, hhom, c, v, hc, hv, rfl⟩ := h
  refine ⟨smul_ne_zero ha h0, (homogeneousSubmodule (Fin 2) ℝ s).smul_mem a hhom,
    a * c, v, mul_ne_zero ha hc, hv, ?_⟩
  simp [smul_eq_C_mul, mul_assoc]

/-- Euclidean identification of `homogeneousSubmodule (Fin 2) ℝ d` with
`EuclideanSpace ℝ (Fin (d + 1))` in the standard monomial basis `X 0 ^ (d - j) * X 1 ^ j`. -/
noncomputable def binaryEuclideanEquiv (d : ℕ) :
    homogeneousSubmodule (Fin 2) ℝ d ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (binaryMonomialEquiv ℝ d).trans (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm

@[simp, grind =] theorem binaryEuclideanEquiv_apply (d : ℕ)
    (f : homogeneousSubmodule (Fin 2) ℝ d) (j : Fin (d + 1)) :
    binaryEuclideanEquiv d f j =
      f.1.coeff (Finsupp.single 0 (d - j.1) + Finsupp.single 1 j.1) := rfl

@[simp, grind =] theorem binaryEuclideanEquiv_symm_apply_coe (d : ℕ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ((binaryEuclideanEquiv d).symm x : MvPolynomial (Fin 2) ℝ) =
      ∑ j : Fin (d + 1), C (x j) * X 0 ^ (d - j.1) * X 1 ^ j.1 := rfl

/-- `f : MvPolynomial (Fin 2) ℝ` has real border rank at most `s` in degree `d` if `f` is
homogeneous of degree `d` and lies in the Euclidean closure of degree-`d` forms of Waring rank at
most `s`. -/
def HasBorderRankAtMost (f : MvPolynomial (Fin 2) ℝ) (d s : ℕ) : Prop :=
  ∃ hf : f.IsHomogeneous d,
    binaryEuclideanEquiv d ⟨f, hf⟩ ∈ closure (binaryEuclideanEquiv d ''
      { g : homogeneousSubmodule (Fin 2) ℝ d | waringRank g.1 d ≤ s })

theorem hasBorderRankAtMost_def (f : MvPolynomial (Fin 2) ℝ) (d s : ℕ) :
    HasBorderRankAtMost f d s = (∃ hf : f.IsHomogeneous d,
      binaryEuclideanEquiv d ⟨f, hf⟩ ∈ closure (binaryEuclideanEquiv d ''
        { g : homogeneousSubmodule (Fin 2) ℝ d | waringRank g.1 d ≤ s })) := rfl

theorem hasBorderRankAtMost_of_waringRank_le {f : MvPolynomial (Fin 2) ℝ} {d s : ℕ}
    (hf : f.IsHomogeneous d) (h : waringRank f d ≤ s) : HasBorderRankAtMost f d s :=
  ⟨hf, subset_closure ⟨⟨f, hf⟩, h, rfl⟩⟩

theorem HasBorderRankAtMost.mono {f : MvPolynomial (Fin 2) ℝ} {d s₁ s₂ : ℕ}
    (h : HasBorderRankAtMost f d s₁) (hle : s₁ ≤ s₂) : HasBorderRankAtMost f d s₂ := by
  obtain ⟨hf, hcl⟩ := h
  exact ⟨hf, closure_mono (Set.image_mono fun _ hg ↦ le_trans hg hle) hcl⟩

/-- The real border rank `borderRank f d` of `f : MvPolynomial (Fin 2) ℝ` in degree `d`. -/
noncomputable def borderRank (f : MvPolynomial (Fin 2) ℝ) (d : ℕ) : ℕ :=
  sInf { s : ℕ | HasBorderRankAtMost f d s }

theorem borderRank_def (f : MvPolynomial (Fin 2) ℝ) (d : ℕ) :
    borderRank f d = sInf { s : ℕ | HasBorderRankAtMost f d s } := rfl

@[simp, grind =] theorem borderRank_zero (d : ℕ) :
    borderRank (0 : MvPolynomial (Fin 2) ℝ) d = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (hasBorderRankAtMost_of_waringRank_le (isHomogeneous_zero _ _ _)
    (by simp)))

theorem borderRank_le_of_hasBorderRankAtMost {f : MvPolynomial (Fin 2) ℝ} {d s : ℕ}
    (h : HasBorderRankAtMost f d s) : borderRank f d ≤ s := Nat.sInf_le h

/-- Real border rank never exceeds real Waring rank. -/
theorem borderRank_le_waringRank {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hf : f.IsHomogeneous d) :
    borderRank f d ≤ waringRank f d :=
  borderRank_le_of_hasBorderRankAtMost (hasBorderRankAtMost_of_waringRank_le hf le_rfl)

end RealRootedDefs

/-! ### 2. Real Waring Rank Apolarity and Reznick's Degree Bound -/

section RealWaringRank

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma infinite_projectivization_fin_two :
    Infinite (Projectivization ℝ (Fin 2 → ℝ)) := by
  let f : ℝ → Projectivization ℝ (Fin 2 → ℝ) :=
    fun t ↦ Projectivization.mk ℝ ![1, t] (fun h ↦ one_ne_zero (congrFun h 0))
  refine Infinite.of_injective f fun t₁ t₂ h ↦ ?_
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
  have h0 : c * 1 = 1 := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc 0
  have h1 : c * t₂ = t₁ := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc 1
  rw [mul_one] at h0; simpa [h0] using h1.symm

private lemma linearForm_eq_dualBinaryForm_swap (v : Fin 2 → ℝ) :
    linearForm v = dualBinaryForm ![-v 1, v 0] := by
  rw [dualBinaryForm_def, linearForm_def, Fin.sum_univ_two]; simp

private lemma areNonProportional_swap_left_iff {u v : Fin 2 → ℝ} :
    AreNonProportional ![-u 1, u 0] ![-v 1, v 0] ↔ AreNonProportional u v := by
  simp only [areNonProportional_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor <;> intro h h0 <;> apply h <;> linear_combination h0

private lemma areNonProportional_swap_right_iff {u v : Fin 2 → ℝ} :
    AreNonProportional ![u 1, -u 0] ![v 1, -v 0] ↔ AreNonProportional u v := by
  simp only [areNonProportional_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor <;> intro h h0 <;> apply h <;> linear_combination h0

private lemma waringRank_le_iff_exists_isSquarefreeRealRooted_of_le
    {f : MvPolynomial (Fin 2) ℝ} {d s : ℕ} (hf : f.IsHomogeneous d) (hs1 : 1 ≤ s)
    (hsd : s ≤ d) :
    waringRank f d ≤ s ↔ ∃ φ ∈ apolarAnnihilator f, IsSquarefreeRealRooted φ s := by
  classical
  constructor
  · intro hle
    obtain ⟨r₀, α₀, v₀, hv₀, hFv₀⟩ := exists_hasWaringDecomp hf
    let X₀ : Finset (Projectivization ℝ (Fin 2 → ℝ)) :=
      Finset.univ.image fun i ↦ Projectivization.mk ℝ (v₀ i) (hv₀ i)
    have hne : { r : ℕ | ∃ X : Finset (Projectivization ℝ (Fin 2 → ℝ)), X.card = r ∧
        (projPointsIdeal (X : Set (Projectivization ℝ (Fin 2 → ℝ)))).toIdeal ≤
          apolarAnnihilator f }.Nonempty :=
      ⟨X₀.card, X₀, rfl, (apolarity_lemma_fin hf v₀ hv₀).mpr ⟨α₀, hFv₀⟩⟩
    obtain ⟨X, hXcard, hXle⟩ := Nat.sInf_mem hne
    rw [← waringRank_eq_sInf_apolar hf] at hXcard
    have : Infinite (Projectivization ℝ (Fin 2 → ℝ)) := infinite_projectivization_fin_two
    obtain ⟨Y, hXY, hYcard⟩ := Infinite.exists_superset_card_eq X s (hXcard ▸ hle)
    have hYle : (projPointsIdeal (Y : Set (Projectivization ℝ (Fin 2 → ℝ)))).toIdeal ≤
        apolarAnnihilator f := by
      refine le_trans (fun g hg ↦ ?_) hXle
      rw [HomogeneousIdeal.mem_iff, mem_projPointsIdeal_iff] at hg ⊢
      exact fun P hP ↦ hg P (hXY hP)
    let e : Fin s ≃ Y := (Fintype.equivFinOfCardEq (by simp [hYcard])).symm
    let u : Fin s → (Fin 2 → ℝ) := fun i ↦ (e i).1.rep
    let v : Fin s → (Fin 2 → ℝ) := fun i ↦ ![u i 1, -u i 0]
    have hv0 : ∀ i, v i ≠ 0 := fun i h ↦ (e i).1.rep_ne_zero (funext fun l ↦ by
      fin_cases l
      · exact neg_eq_zero.mp (congrFun h 1)
      · exact congrFun h 0)
    have hv_pair : Pairwise (AreNonProportional on v) := fun i j hij ↦ by
      change AreNonProportional ![u i 1, -u i 0] ![u j 1, -u j 0]
      rw [areNonProportional_swap_right_iff,
        ← projectivization_mk_ne_iff_areNonProportional (e i).1.rep_ne_zero (e j).1.rep_ne_zero,
        (e i).1.mk_rep, (e j).1.mk_rep]
      exact fun heq ↦ hij (e.injective (Subtype.ext heq))
    let φ : MvPolynomial (Fin 2) ℝ := ∏ i : Fin s, linearForm (v i)
    have hφ_hom : φ.IsHomogeneous s := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        using IsHomogeneous.prod Finset.univ (fun i ↦ linearForm (v i)) (fun _ ↦ 1)
          fun i _ ↦ isHomogeneous_linearForm (v i)
    have hφ_ne : φ ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      exact fun i _ ↦ mt linearForm_eq_zero_iff.mp (hv0 i)
    have hφ_mem : φ ∈ apolarAnnihilator f := by
      apply hYle; rw [HomogeneousIdeal.mem_iff, mem_projPointsIdeal_iff_of_isHomogeneous hφ_hom]
      intro P hP
      let i := e.symm ⟨P, hP⟩
      rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i)]
      have hli : linearForm (v i) = dualBinaryForm P.rep := by
        rw [← dualBinaryForm_eq_linearForm]; congr 1
        simp [u, i]
      rw [hli, eval_dualBinaryForm_self]
    exact ⟨φ, hφ_mem, hφ_ne, hφ_hom, 1, v, one_ne_zero, hv0, hv_pair, by simp [φ]⟩
  · rintro ⟨φ, hφ_mem, _, _, c, v, hc, hv0, hv_pair, hφ_eq⟩
    let w : Fin s → (Fin 2 → ℝ) := fun i ↦ ![-v i 1, v i 0]
    have hw0 : ∀ i, w i ≠ 0 := fun i h ↦ hv0 i (funext fun l ↦ by
      fin_cases l
      · exact congrFun h 1
      · exact neg_eq_zero.mp (congrFun h 0))
    have hw_pair : Pairwise (AreNonProportional on w) := fun i j hij ↦
      areNonProportional_swap_left_iff.mpr (hv_pair hij)
    have hprod_mem : (∏ i : Fin s, dualBinaryForm (w i) ^ 1) ∈ apolarAnnihilator f := by
      have hprod_eq : (∏ i : Fin s, dualBinaryForm (w i) ^ 1) = C c⁻¹ * φ := by
        simp only [pow_one, w, ← linearForm_eq_dualBinaryForm_swap, hφ_eq]
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      rw [hprod_eq]; exact Ideal.mul_mem_left _ _ hφ_mem
    obtain ⟨g, hg, hf_eq⟩ := (mem_apolarAnnihilator_prod_dualBinaryForm_pow_iff hf w hw0 hw_pair
      (fun _ ↦ 1) (fun _ ↦ le_rfl) (by simp [hsd])).mp hprod_mem
    refine waringRank_le_of_hasWaringDecomp ⟨fun k ↦ (g k).coeff 0, w, hw0, ?_⟩
    rw [hf_eq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hgC := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr (by simpa using hg k))
    rw [← hgC, show d - 1 + 1 = d by omega]

private lemma continuous_coeff_prod {ι : Type*} (S : Finset ι)
    (F : ι → ℝ → MvPolynomial (Fin 2) ℝ)
    (hF : ∀ k ∈ S, ∀ α : Fin 2 →₀ ℕ, Continuous fun t ↦ (F k t).coeff α) :
    ∀ α : Fin 2 →₀ ℕ, Continuous fun t ↦ (∏ k ∈ S, F k t).coeff α := by
  classical
  induction S using Finset.induction with
  | empty => intro α; simp only [Finset.prod_empty]; exact continuous_const
  | insert a T ha ih =>
    intro α; simp_rw [Finset.prod_insert ha, coeff_mul]
    exact continuous_finsetSum _ fun x _ ↦
      (hF a (Finset.mem_insert_self a T) x.1).mul
        (ih (fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)) x.2)

/-- **Reznick's degree bound for real binary forms**: every homogeneous binary form of degree
`d ≥ 1` over `ℝ` has real Waring rank at most `d`. -/
theorem waringRank_le_deg_of_isHomogeneous {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hf : f.IsHomogeneous d) : waringRank f d ≤ d := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let u : ℝ → Fin (d' + 1) → (Fin 2 → ℝ) := fun t k ↦
    ![Real.cos (k.1 * Real.pi / (d' + 1 : ℝ) + t),
      Real.sin (k.1 * Real.pi / (d' + 1 : ℝ) + t)]
  have hu0 : ∀ t k, u t k ≠ 0 := fun t k h ↦ by
    have h0 : Real.cos (k.1 * Real.pi / (d' + 1 : ℝ) + t) = 0 := congrFun h 0
    have h1 : Real.sin (k.1 * Real.pi / (d' + 1 : ℝ) + t) = 0 := congrFun h 1
    have hsq := Real.sin_sq_add_cos_sq (k.1 * Real.pi / (d' + 1 : ℝ) + t)
    rw [h0, h1] at hsq; norm_num at hsq
  have hu_pair : ∀ t, Pairwise (AreNonProportional on u t) := fun t ↦ by
    have hlt : ∀ i j : Fin (d' + 1), i.1 < j.1 → AreNonProportional (u t i) (u t j) := by
      intro i j hij; rw [areNonProportional_iff]
      have hsin : (u t i) 0 * (u t j) 1 - (u t i) 1 * (u t j) 0 =
          Real.sin (((j.1 : ℝ) - i.1) * Real.pi / (d' + 1 : ℝ)) := by
        simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [show ((j.1 : ℝ) - i.1) * Real.pi / (d' + 1 : ℝ) =
            (j.1 * Real.pi / (d' + 1 : ℝ) + t) - (i.1 * Real.pi / (d' + 1 : ℝ) + t) by ring,
          Real.sin_sub]
        ring
      rw [hsin]
      have hpos : 0 < ((j.1 : ℝ) - i.1) * Real.pi / (d' + 1 : ℝ) := by
        have hijR : (0 : ℝ) < j.1 - i.1 := sub_pos.mpr (Nat.cast_lt.mpr hij)
        positivity [Real.pi_pos]
      have hlt_pi : ((j.1 : ℝ) - i.1) * Real.pi / (d' + 1 : ℝ) < Real.pi := by
        have hij_lt : (j.1 : ℝ) - i.1 < d' + 1 := by
          have : (j.1 : ℝ) < d' + 1 := by exact_mod_cast j.isLt
          linarith [show (0 : ℝ) ≤ i.1 from Nat.cast_nonneg _]
        rw [div_lt_iff₀ (by positivity), mul_comm Real.pi]
        exact mul_lt_mul_of_pos_right hij_lt Real.pi_pos
      exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne'
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  let φ : ℝ → MvPolynomial (Fin 2) ℝ := fun t ↦ ∏ k : Fin (d' + 1), linearForm (u t k)
  have hφ_hom : ∀ t, (φ t).IsHomogeneous (d' + 1) := fun t ↦ by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      using IsHomogeneous.prod Finset.univ (fun k ↦ linearForm (u t k)) (fun _ ↦ 1)
        fun k _ ↦ isHomogeneous_linearForm (u t k)
  have hφ_shift : φ (Real.pi / (d' + 1 : ℝ)) = -φ 0 := by
    dsimp only [φ]; rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    have hprod_eq : (∏ k : Fin d', linearForm (u (Real.pi / (d' + 1 : ℝ)) k.castSucc)) =
        ∏ k : Fin d', linearForm (u 0 k.succ) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      congr 1; simp only [u, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_zero]
      rw [show (k.1 : ℝ) * Real.pi / (d' + 1 : ℝ) + Real.pi / (d' + 1 : ℝ) =
        (k.1 + 1 : ℝ) * Real.pi / (d' + 1 : ℝ) by ring]
    have hlast : linearForm (u (Real.pi / (d' + 1 : ℝ)) (Fin.last d')) = -linearForm (u 0 0) := by
      have hang : ((Fin.last d').1 : ℝ) * Real.pi / (d' + 1 : ℝ) + Real.pi / (d' + 1 : ℝ) =
          Real.pi := by
        simp only [Fin.val_last]; have hd0 : (d' : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      simp only [u, hang, Real.cos_pi, Real.sin_pi, Fin.val_zero, Nat.cast_zero, zero_mul,
        zero_div, add_zero, Real.cos_zero, Real.sin_zero, linearForm_def, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg, map_one,
        map_zero]
      ring
    rw [hprod_eq, hlast]; ring
  let g : ℝ → ℝ := fun t ↦ fischerBilin (Fin 2) ℝ (φ t) f
  have hg_cont : Continuous g := by
    have hcoeff_lin : ∀ k : Fin (d' + 1), ∀ α : Fin 2 →₀ ℕ,
        Continuous fun t ↦ (linearForm (u t k)).coeff α := fun k α ↦ by
      simp_rw [linearForm_def, Fin.sum_univ_two, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        coeff_C_mul, coeff_X]
      exact (Continuous.mul (Real.continuous_cos.comp (continuous_const.add continuous_id))
          continuous_const).add
        (Continuous.mul (Real.continuous_sin.comp (continuous_const.add continuous_id))
          continuous_const)
    have hcoeff_φ := continuous_coeff_prod Finset.univ (fun k t ↦ linearForm (u t k))
      fun k _ ↦ hcoeff_lin k
    have hg_fun : g = fun t ↦ ∑ α ∈ f.support,
        (multiFactorial α : ℝ) * (φ t).coeff α * f.coeff α := funext fun t ↦ by
      rw [show g t = fischerBilin (Fin 2) ℝ f (φ t) from by dsimp [g]; rw [fischerBilin_comm],
        fischerBilin_def]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hg_fun]
    exact continuous_finsetSum _ fun α _ ↦
      (continuous_const.mul (hcoeff_φ α)).mul continuous_const
  have hg_shift : g (Real.pi / (d' + 1 : ℝ)) = -g 0 := by
    dsimp only [g]; rw [hφ_shift, map_neg, LinearMap.neg_apply]
  have hpi_nonneg : 0 ≤ Real.pi / (d' + 1 : ℝ) := by positivity [Real.pi_pos]
  obtain ⟨t₀, _, ht₀⟩ : ∃ t₀ ∈ Set.Icc 0 (Real.pi / (d' + 1 : ℝ)), g t₀ = 0 := by
    rcases le_total (g 0) 0 with hle | hle
    · exact intermediate_value_Icc hpi_nonneg hg_cont.continuousOn ⟨hle, by linarith⟩
    · exact intermediate_value_Icc' hpi_nonneg hg_cont.continuousOn ⟨by linarith, hle⟩
  have hφ_mem : φ t₀ ∈ apolarAnnihilator f := by
    rw [mem_apolarAnnihilator_iff, diffOp_eq_C_fischerBilin (hφ_hom t₀) hf,
      show fischerBilin (Fin 2) ℝ (φ t₀) f = g t₀ from rfl, ht₀, map_zero]
  have hφ_ne : φ t₀ ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun k _ ↦ mt linearForm_eq_zero_iff.mp (hu0 t₀ k)
  exact (waringRank_le_iff_exists_isSquarefreeRealRooted_of_le hf hd le_rfl).mpr
    ⟨φ t₀, hφ_mem, hφ_ne, hφ_hom t₀, 1, u t₀, one_ne_zero, hu0 t₀, hu_pair t₀, by simp [φ]⟩

/-- Every homogeneous binary form of degree `d ≥ 1` over `ℝ` has real border rank at most `d`. -/
theorem borderRank_le_deg_of_isHomogeneous {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hf : f.IsHomogeneous d) : borderRank f d ≤ d :=
  (borderRank_le_waringRank hf).trans (waringRank_le_deg_of_isHomogeneous hd hf)

/-- Real apolarity characterization of real Waring rank: `waringRank f d ≤ s` iff
`apolarAnnihilator f` contains a square-free real-rooted form of degree `s`. -/
theorem waringRank_le_iff_exists_isSquarefreeRealRooted {f : MvPolynomial (Fin 2) ℝ} {d s : ℕ}
    (hf : f.IsHomogeneous d) :
    waringRank f d ≤ s ↔ ∃ φ ∈ apolarAnnihilator f, IsSquarefreeRealRooted φ s := by
  rcases eq_or_ne s 0 with rfl | hs0
  · constructor
    · intro hr0
      have hf0 : f = 0 := by
        obtain ⟨_, _, _, h0⟩ := hasWaringDecomp_waringRank hf
        simpa [Nat.le_zero.mp hr0] using h0
      subst hf0
      exact ⟨1, by rw [apolarAnnihilator_zero]; exact Submodule.mem_top, one_ne_zero,
        isHomogeneous_one _ _, 1, Fin.elim0, one_ne_zero, fun i ↦ i.elim0, fun i ↦ i.elim0,
        by simp⟩
    · rintro ⟨φ, hφ_mem, hφ_ne, hφ_hom, _⟩
      have hC := totalDegree_eq_zero_iff_eq_C.mp
        ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr hφ_hom)
      have hc0 : φ.coeff 0 ≠ 0 := fun hc ↦ hφ_ne (by rw [hC, hc, map_zero])
      rw [mem_apolarAnnihilator_iff, hC, diffOp_C, LinearMap.smul_apply, one_apply_eq_self,
        smul_eq_zero] at hφ_mem
      rw [hφ_mem.resolve_left hc0, waringRank_zero]
  · by_cases hsd : s ≤ d
    · exact waringRank_le_iff_exists_isSquarefreeRealRooted_of_le hf (Nat.pos_of_ne_zero hs0) hsd
    · constructor
      · intro _
        let v : Fin s → (Fin 2 → ℝ) := fun i ↦ ![1, (i.1 : ℝ)]
        have hv0 : ∀ i, v i ≠ 0 := fun i h ↦ one_ne_zero (congrFun h 0)
        have hv_pair : Pairwise (AreNonProportional on v) := fun i j hij ↦ by
          simp only [Function.onFun, areNonProportional_iff, v, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, mul_one]
          exact sub_ne_zero.mpr ((Nat.cast_injective (R := ℝ)).ne (Fin.val_ne_of_ne hij).symm)
        let φ : MvPolynomial (Fin 2) ℝ := ∏ i : Fin s, linearForm (v i)
        have hφ_hom : φ.IsHomogeneous s := by
          simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
            using IsHomogeneous.prod Finset.univ (fun i ↦ linearForm (v i)) (fun _ ↦ 1)
              fun i _ ↦ isHomogeneous_linearForm (v i)
        have hφ_ne : φ ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          exact fun i _ ↦ mt linearForm_eq_zero_iff.mp (hv0 i)
        exact ⟨φ, diffOp_eq_zero_of_lt hφ_hom hf (by omega), hφ_ne, hφ_hom, 1, v, one_ne_zero,
          hv0, hv_pair, by simp [φ]⟩
      · intro _
        rcases eq_or_ne d 0 with rfl | hd0
        · have hfC := totalDegree_eq_zero_iff_eq_C.mp
            ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr hf)
          have h1 : waringRank f 0 ≤ 1 := waringRank_le_of_hasWaringDecomp
            ⟨fun _ ↦ f.coeff 0, fun _ ↦ ![1, 0], fun _ h ↦ one_ne_zero (congrFun h 0), by
              simpa [Fin.sum_univ_one] using hfC⟩
          exact h1.trans (Nat.pos_of_ne_zero hs0)
        · exact (waringRank_le_deg_of_isHomogeneous (Nat.pos_of_ne_zero hd0) hf).trans (by omega)

end RealWaringRank

/-! ### 3. Real Border Rank Characterization via Rouché and Vandermonde Approximation -/

section RealBorderRank

private lemma hasBorderRankAtMost_iff_borderRank_le {f : MvPolynomial (Fin 2) ℝ} {d s : ℕ}
    (hf : f.IsHomogeneous d) : borderRank f d ≤ s ↔ HasBorderRankAtMost f d s := by
  constructor
  · intro hle
    have hne : { r : ℕ | HasBorderRankAtMost f d r }.Nonempty := by
      rcases eq_or_ne d 0 with rfl | hd0
      · have hfC := totalDegree_eq_zero_iff_eq_C.mp
          ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr hf)
        exact ⟨1, hasBorderRankAtMost_of_waringRank_le hf (waringRank_le_of_hasWaringDecomp
          ⟨fun _ ↦ f.coeff 0, fun _ ↦ ![1, 0], fun _ h ↦ one_ne_zero (congrFun h 0), by
            simpa [Fin.sum_univ_one] using hfC⟩)⟩
      · exact ⟨d, hasBorderRankAtMost_of_waringRank_le hf
          (waringRank_le_deg_of_isHomogeneous (Nat.pos_of_ne_zero hd0) hf)⟩
    exact (Nat.sInf_mem hne).mono hle
  · exact borderRank_le_of_hasBorderRankAtMost

private lemma aeval_complex_dehomog (z : ℂ) (φ : MvPolynomial (Fin 2) ℝ) :
    Polynomial.aeval z (aeval ![Polynomial.X, (1 : Polynomial ℝ)] φ) = aeval ![z, (1 : ℂ)] φ := by
  rw [← AlgHom.comp_apply]
  refine AlgHom.congr_fun (algHom_ext fun i ↦ ?_) φ
  fin_cases i <;> simp

private lemma im_eq_zero_of_isRealRooted_aeval_eq_zero {φ : MvPolynomial (Fin 2) ℝ} {s : ℕ}
    (hφ : IsRealRooted φ s) {z : ℂ} (hz : aeval ![z, (1 : ℂ)] φ = 0) : z.im = 0 := by
  obtain ⟨_, _, c, v, hc, hv0, rfl⟩ := hφ
  simp only [map_mul, map_prod, aeval_C, Complex.real_smul, Algebra.algebraMap_eq_smul_one,
    mul_one, mul_eq_zero, Complex.ofReal_eq_zero, hc, false_or, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and] at hz
  obtain ⟨i, hi⟩ := hz
  have hi' : (v i 0 : ℂ) * z + (v i 1 : ℂ) = 0 := by
    simpa [linearForm_def, Fin.sum_univ_two] using hi
  by_cases hv00 : v i 0 = 0
  · rw [hv00, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_eq_zero] at hi'
    exact absurd (funext fun l ↦ by fin_cases l <;> simp [hv00, hi']) (hv0 i)
  · have hz_eq : z = (-(v i 1 / v i 0) : ℝ) := by
      push_cast; apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hv00)
      rw [mul_neg, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hv00)]
      linear_combination hi'
    rw [hz_eq, Complex.ofReal_im]

private noncomputable def homogPoly (s : ℕ) (q : Polynomial ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ k ∈ Finset.range (s + 1), C (q.coeff k) * X 0 ^ k * X 1 ^ (s - k)

private lemma homogPoly_dehomog {φ : MvPolynomial (Fin 2) ℝ} {s : ℕ} (hφ : φ.IsHomogeneous s) :
    homogPoly s (aeval ![Polynomial.X, (1 : Polynomial ℝ)] φ) = φ := by
  let p := aeval ![Polynomial.X, (1 : Polynomial ℝ)] φ
  have hp_eq : p = ∑ j : Fin (s + 1),
      Polynomial.C (binaryMonomialEquiv ℝ s ⟨φ, hφ⟩ j) * Polynomial.X ^ (s - j.1) := by
    dsimp only [p]; conv_lhs => rw [eq_sum_binaryMonomialEquiv hφ]
    simp [map_sum, map_mul, map_pow]
  have hp_coeff : ∀ k ≤ s, p.coeff k =
      binaryMonomialEquiv ℝ s ⟨φ, hφ⟩ ⟨s - k, by omega⟩ := fun k hk ↦ by
    rw [hp_eq, Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ⟨s - k, by omega⟩]
    · simp [Nat.sub_sub_self hk]
    · intro j _ hj; rw [ite_eq_right]; intro heq; apply hj; ext; dsimp only
      have hj_le : j.1 ≤ s := Nat.le_of_lt_succ j.isLt; omega
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [homogPoly]
  conv_lhs =>
    rw [← Finset.sum_range_reflect (fun k ↦ C (p.coeff k) * X 0 ^ k * X 1 ^ (s - k)) (s + 1)]
  let b : ℕ → ℝ := fun k ↦
    if hk : k < s + 1 then binaryMonomialEquiv ℝ s ⟨φ, hφ⟩ ⟨k, hk⟩ else 0
  have hφ_sum : φ = ∑ j : Fin (s + 1), C (b j.1) * X 0 ^ (s - j.1) * X 1 ^ j.1 := by
    conv_lhs => rw [eq_sum_binaryMonomialEquiv hφ]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [b]; rw [dite_eq_left j.isLt]
  conv_rhs => rw [hφ_sum, Fin.sum_univ_eq_sum_range (fun j ↦ C (b j) * X 0 ^ (s - j) * X 1 ^ j)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  change C (p.coeff (s + 1 - 1 - j)) * X 0 ^ (s + 1 - 1 - j) * X 1 ^ (s - (s + 1 - 1 - j)) = _
  have hfin : (⟨s - (s - j), by omega⟩ : Fin (s + 1)) = ⟨j, Nat.lt_succ_of_le hj_le⟩ :=
    Fin.ext (Nat.sub_sub_self hj_le)
  rw [show s + 1 - 1 - j = s - j by omega, hp_coeff (s - j) (Nat.sub_le s j),
    hfin, Nat.sub_sub_self hj_le]
  dsimp only [b]; rw [dite_eq_left (Nat.lt_succ_of_le hj_le)]

private lemma homogPoly_succ {s : ℕ} {q : Polynomial ℝ} (hq : q.natDegree ≤ s) :
    homogPoly (s + 1) q = homogPoly s q * X 1 := by
  rw [homogPoly, Finset.sum_range_succ, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
    map_zero, zero_mul, zero_mul, add_zero, homogPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [show s + 1 - k = (s - k) + 1 by omega, pow_succ]; ring

private lemma homogPoly_mul_X_sub_C {s : ℕ} {q : Polynomial ℝ} (hq : q.natDegree ≤ s) (a : ℝ) :
    homogPoly (s + 1) (q * (Polynomial.X - Polynomial.C a)) =
      homogPoly s q * (X 0 - C a * X 1) := by
  have hadd : ∀ p₁ p₂ : Polynomial ℝ,
      homogPoly (s + 1) (p₁ - p₂) = homogPoly (s + 1) p₁ - homogPoly (s + 1) p₂ := fun p₁ p₂ ↦ by
    simp only [homogPoly, Polynomial.coeff_sub, map_sub, sub_mul, Finset.sum_sub_distrib]
  have hX : homogPoly (s + 1) (q * Polynomial.X) = homogPoly s q * X 0 := by
    rw [homogPoly, Finset.sum_range_succ', Polynomial.coeff_mul_X_zero, map_zero, zero_mul,
      zero_mul, add_zero, homogPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_mul_X, Nat.succ_sub_succ, pow_succ]; ring
  have hC : homogPoly (s + 1) (q * Polynomial.C a) = homogPoly s q * (C a * X 1) := by
    have hmul : homogPoly (s + 1) (q * Polynomial.C a) = C a * homogPoly (s + 1) q := by
      simp only [homogPoly, mul_comm q, Polynomial.coeff_C_mul, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, homogPoly_succ hq]; ring
  rw [mul_sub, hadd, hX, hC, mul_sub]

private lemma exists_linearForm_prod_of_multiset_prod (m : Multiset ℝ) (k s : ℕ)
    (hms : m.card + k = s) :
    ∃ v : Fin s → (Fin 2 → ℝ), (∀ i, v i ≠ 0) ∧
      (m.map (fun a ↦ X 0 - C a * X 1)).prod * X 1 ^ k = ∏ i : Fin s, linearForm (v i) := by
  induction m using Multiset.induction_on generalizing s with
  | empty =>
    simp only [Multiset.card_zero, zero_add] at hms
    subst hms
    simp only [Multiset.map_zero, Multiset.prod_zero, one_mul]
    refine ⟨fun _ ↦ ![0, 1], fun _ h ↦ one_ne_zero (congrFun h 1), ?_⟩
    simp [linearForm_def, Fin.sum_univ_two, Finset.prod_const]
  | @cons a m ih =>
    rw [Multiset.card_cons] at hms
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨m.card + k, by omega⟩
    obtain ⟨v, hv0, hv⟩ := ih s' (by omega)
    refine ⟨Fin.cons ![1, -a] v, Fin.cases (fun h ↦ one_ne_zero (congrFun h 0)) hv0, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, mul_assoc, hv, Fin.prod_univ_succ]
    congr 1; simp [linearForm_def, Fin.sum_univ_two, sub_eq_add_neg]

private lemma isRealRooted_of_splits_dehomog {φ : MvPolynomial (Fin 2) ℝ} {s : ℕ} (hφ0 : φ ≠ 0)
    (hφ : φ.IsHomogeneous s)
    (hspl : (aeval ![Polynomial.X, (1 : Polynomial ℝ)] φ).Splits) : IsRealRooted φ s := by
  let p := aeval ![Polynomial.X, (1 : Polynomial ℝ)] φ
  have hp0 : p ≠ 0 := fun hpz ↦ hφ0 (by
    have hpz' : aeval ![Polynomial.X, (1 : Polynomial ℝ)] φ = 0 := hpz
    rw [← homogPoly_dehomog hφ, hpz', homogPoly]; simp)
  have hprod : homogPoly p.roots.card (Polynomial.C p.leadingCoeff *
      (p.roots.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod) =
      C p.leadingCoeff * (p.roots.map (fun a ↦ X 0 - C a * X 1)).prod := by
    generalize p.roots = m
    induction m using Multiset.induction_on with
    | empty => simp [homogPoly]
    | @cons a m ih =>
      have hdeg : (Polynomial.C p.leadingCoeff *
          (m.map (fun b ↦ Polynomial.X - Polynomial.C b)).prod).natDegree ≤ m.card :=
        (Polynomial.natDegree_C_mul_le _ _).trans <|
          (Polynomial.natDegree_multiset_prod_le _).trans <| by simp
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
        Multiset.prod_cons, show Polynomial.C p.leadingCoeff * ((Polynomial.X - Polynomial.C a) *
          (m.map (fun b ↦ Polynomial.X - Polynomial.C b)).prod) =
          (Polynomial.C p.leadingCoeff * (m.map (fun b ↦ Polynomial.X - Polynomial.C b)).prod) *
          (Polynomial.X - Polynomial.C a) by ring, homogPoly_mul_X_sub_C hdeg a, ih]
      ring
  have hdeg_le : p.natDegree ≤ s := hφ.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp
  have hcard_eq : p.roots.card = p.natDegree := hspl.natDegree_eq_card_roots.symm
  have hφ_eq : φ = C p.leadingCoeff *
      (p.roots.map (fun a ↦ X 0 - C a * X 1)).prod * X 1 ^ (s - p.natDegree) := by
    have hiter : ∀ k (q : Polynomial ℝ), q.natDegree ≤ p.natDegree →
        homogPoly (p.natDegree + k) q = homogPoly p.natDegree q * X 1 ^ k := fun k q hq ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [← add_assoc, homogPoly_succ (hq.trans (Nat.le_add_right _ _)), ih]; ring
    have hp_le : p.natDegree ≤ p.natDegree := le_rfl
    conv_lhs => rw [← homogPoly_dehomog hφ, show s = p.natDegree + (s - p.natDegree) by omega,
      hiter _ _ hp_le]
    conv_lhs => arg 1; arg 2; dsimp only [p]; rw [hspl.eq_prod_roots]
    rw [← hcard_eq, hprod]
  obtain ⟨v, hv0, hv_prod⟩ := exists_linearForm_prod_of_multiset_prod p.roots (s - p.natDegree) s
    (by rw [hcard_eq]; omega)
  refine ⟨hφ0, hφ, p.leadingCoeff, v, Polynomial.leadingCoeff_ne_zero.mpr hp0, hv0, ?_⟩
  rw [hφ_eq, mul_assoc, hv_prod]

private lemma isRealRooted_of_tendsto {s : ℕ} (u : ℕ → homogeneousSubmodule (Fin 2) ℝ s)
    (hu : ∀ k, IsRealRooted (u k).1 s) (ψ : homogeneousSubmodule (Fin 2) ℝ s) (hψ0 : ψ.1 ≠ 0)
    (htend : Filter.Tendsto (fun k ↦ binaryEuclideanEquiv s (u k)) Filter.atTop
      (nhds (binaryEuclideanEquiv s ψ))) :
    IsRealRooted ψ.1 s := by
  by_contra hnot
  have hψ_hom : ψ.1.IsHomogeneous s := (mem_homogeneousSubmodule s ψ.1).mp ψ.2
  let p : Polynomial ℝ := aeval ![Polynomial.X, (1 : Polynomial ℝ)] ψ.1
  have hp_nspl : ¬ p.Splits := fun hspl ↦ hnot (isRealRooted_of_splits_dehomog hψ0 hψ_hom hspl)
  have hp0 : p ≠ 0 := fun hpz ↦ hψ0 (by
    have hpz' : aeval ![Polynomial.X, (1 : Polynomial ℝ)] ψ.1 = 0 := hpz
    rw [← homogPoly_dehomog hψ_hom, hpz', homogPoly]; simp)
  have hpc_spl : (p.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
  have hex_root : ∃ z₀ ∈ p.rootSet ℂ, z₀ ∉ (algebraMap ℝ ℂ).range := by
    by_contra! h
    exact hp_nspl (hpc_spl.of_splits_algebraMap h)
  obtain ⟨z₀, hz₀_mem, hz₀_nreal⟩ := hex_root
  have hpz₀ : Polynomial.aeval z₀ p = 0 := (Polynomial.mem_rootSet_of_ne hp0).mp hz₀_mem
  have hz₀_im : z₀.im ≠ 0 := fun him ↦ hz₀_nreal ⟨z₀.re, Complex.ext rfl (by simp [him])⟩
  let pc : Polynomial ℂ := p.map (algebraMap ℝ ℂ)
  have hpc0 : pc ≠ 0 := Polynomial.map_ne_zero hp0
  let S : Finset ℂ := pc.roots.toFinset.erase z₀
  let dmin : ℝ := if hS : S.Nonempty then S.inf' hS (fun w ↦ ‖w - z₀‖) else 1
  have hdmin_pos : 0 < dmin := by
    dsimp only [dmin]
    by_cases hS : S.Nonempty
    · rw [dite_eq_left hS, Finset.lt_inf'_iff]
      intro w hw; exact norm_sub_pos_iff.mpr (Finset.ne_of_mem_erase hw)
    · rw [dite_eq_right hS]; exact one_pos
  let R : ℝ := min (|z₀.im| / 2) (dmin / 2)
  have hR_pos : 0 < R := lt_min (by positivity) (by positivity)
  have hsphere_ne : ∀ z ∈ Metric.sphere z₀ R, Polynomial.aeval z p ≠ 0 := fun z hz h0 ↦ by
    have hz_rt : z ∈ pc.roots := (Polynomial.mem_roots hpc0).mpr (by
      rw [Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map]; exact h0)
    have hzd : z ≠ z₀ := fun heq ↦ by
      rw [Metric.mem_sphere, heq, dist_self] at hz; exact hR_pos.ne hz
    have hzS : z ∈ S := Finset.mem_erase.mpr ⟨hzd, Multiset.mem_toFinset.mpr hz_rt⟩
    have hS : S.Nonempty := ⟨z, hzS⟩
    have hle : dmin ≤ ‖z - z₀‖ := by
      dsimp only [dmin]; rw [dite_eq_left hS]
      exact Finset.inf'_le (fun w ↦ ‖w - z₀‖) hzS
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hlt : R < dmin := (min_le_right _ _).trans_lt (half_lt_self hdmin_pos)
    linarith
  have hball_im : ∀ z ∈ Metric.ball z₀ R, z.im ≠ 0 := fun z hz him ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 : |z₀.im| ≤ ‖z - z₀‖ := by
      simpa [him] using Complex.abs_im_le_norm (z - z₀)
    have h2 : ‖z - z₀‖ < |z₀.im| / 2 := hz.trans_le (min_le_left _ _)
    linarith [abs_pos.mpr hz₀_im]
  have hsphere_ne_emp : (Metric.sphere z₀ R).Nonempty :=
    ⟨z₀ + R, by simp [abs_of_pos hR_pos]⟩
  have hcont_norm : Continuous fun z : ℂ ↦ ‖Polynomial.aeval z p‖ :=
    (Polynomial.continuous_aeval p).norm
  obtain ⟨w₀, hw₀, hw₀_min⟩ :=
    (isCompact_sphere z₀ R).exists_isMinOn hsphere_ne_emp hcont_norm.continuousOn
  let δ : ℝ := ‖Polynomial.aeval w₀ p‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (hsphere_ne w₀ hw₀)
  let M : ℝ := (s + 1 : ℝ) * (‖z₀‖ + R + 1) ^ s
  have hM_pos : 0 < M := by positivity
  have hcoord : ∀ j : Fin (s + 1), ∃ N : ℕ, ∀ k ≥ N,
      |binaryEuclideanEquiv s (u k) j - binaryEuclideanEquiv s ψ j| < δ / M := fun j ↦ by
    have htj : Filter.Tendsto (fun k ↦ binaryEuclideanEquiv s (u k) j) Filter.atTop
        (nhds (binaryEuclideanEquiv s ψ j)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin (s + 1) ↦ ℝ) j).tendsto _).comp htend
    simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp htj) (δ / M) (div_pos hδ_pos hM_pos)
  choose N hN using hcoord
  let k₀ := Finset.univ.sup N
  let pk₀ : Polynomial ℝ := aeval ![Polynomial.X, (1 : Polynomial ℝ)] (u k₀).1
  have hpk₀_eval : ∀ z : ℂ, Polynomial.aeval z (pk₀ - p) =
      ∑ j : Fin (s + 1),
        ((binaryEuclideanEquiv s (u k₀) j - binaryEuclideanEquiv s ψ j : ℝ) : ℂ) *
          z ^ (s - j.1) := fun z ↦ by
    have hrep : ∀ q : homogeneousSubmodule (Fin 2) ℝ s,
        Polynomial.aeval z (aeval ![Polynomial.X, (1 : Polynomial ℝ)] q.1) =
          ∑ j : Fin (s + 1), (binaryEuclideanEquiv s q j : ℂ) * z ^ (s - j.1) := fun q ↦ by
      conv_lhs => rw [eq_sum_binaryMonomialEquiv ((mem_homogeneousSubmodule s q.1).mp q.2)]
      simp [map_sum, map_mul, map_pow, binaryEuclideanEquiv_apply]
    rw [map_sub, hrep (u k₀), hrep ψ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
  have hrouche_bd : ∀ z ∈ Metric.sphere z₀ R,
      ‖Polynomial.aeval z (pk₀ - p)‖ < ‖Polynomial.aeval z p‖ := fun z hz ↦ by
    have hnorm_z : ‖z‖ ≤ ‖z₀‖ + R + 1 := by
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + R + 1 := by linarith
    have hpow_le : ∀ j : Fin (s + 1), ‖z ^ (s - j.1)‖ ≤ (‖z₀‖ + R + 1) ^ s := fun j ↦ by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg z) hnorm_z _).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg z₀, hR_pos]) (Nat.sub_le s j.1))
    have hk₀_le : ∀ j : Fin (s + 1),
        |binaryEuclideanEquiv s (u k₀) j - binaryEuclideanEquiv s ψ j| < δ / M := fun j ↦
      hN j k₀ (Finset.le_sup (Finset.mem_univ j))
    have hsum_lt : ‖Polynomial.aeval z (pk₀ - p)‖ < δ := by
      rw [hpk₀_eval z]
      refine (norm_sum_le _ _).trans_lt ?_
      have hterm : ∀ j : Fin (s + 1),
          ‖((binaryEuclideanEquiv s (u k₀) j - binaryEuclideanEquiv s ψ j : ℝ) : ℂ) *
              z ^ (s - j.1)‖ < (δ / M) * (‖z₀‖ + R + 1) ^ s := fun j ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hp2 : ‖z ^ (s - j.1)‖ ≤ (‖z₀‖ + R + 1) ^ s := hpow_le j
        calc |binaryEuclideanEquiv s (u k₀) j - binaryEuclideanEquiv s ψ j| * ‖z ^ (s - j.1)‖
            ≤ |binaryEuclideanEquiv s (u k₀) j - binaryEuclideanEquiv s ψ j| *
                (‖z₀‖ + R + 1) ^ s := mul_le_mul_of_nonneg_left hp2 (abs_nonneg _)
          _ < (δ / M) * (‖z₀‖ + R + 1) ^ s :=
              mul_lt_mul_of_pos_right (hk₀_le j) (by positivity [norm_nonneg z₀, hR_pos])
      have hsum_lt' := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hterm j
      refine hsum_lt'.trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [M]; push_cast; field_simp
    exact hsum_lt.trans_le (hw₀_min hz)
  have hrouche := (TauCeti.rouche_add_exists_eq_zero_iff
    (analyticOnNhd_id.aeval_polynomial p |>.mono (Set.subset_univ _))
    (analyticOnNhd_id.aeval_polynomial (pk₀ - p) |>.mono (Set.subset_univ _)) hrouche_bd).mp
    ⟨z₀, Metric.mem_ball_self hR_pos, hpz₀⟩
  obtain ⟨z₁, hz₁_ball, hz₁_zero⟩ := hrouche
  have hpk₀_zero : aeval ![z₁, (1 : ℂ)] (u k₀).1 = 0 := by
    rw [← aeval_complex_dehomog]; simpa [pk₀, map_sub] using hz₁_zero
  exact hball_im z₁ hz₁_ball (im_eq_zero_of_isRealRooted_aeval_eq_zero (hu k₀) hpk₀_zero)

private lemma exists_coeff_linearForm_basis {a b : Fin 2 → ℝ} (hab : AreNonProportional a b)
    {e t : ℕ} (het : e + 1 = t) {g : MvPolynomial (Fin 2) ℝ} (hg : g.IsHomogeneous e) :
    ∃ c : Fin t → ℝ,
      g = ∑ j : Fin t, C (c j) * linearForm a ^ (e - j.1) * linearForm b ^ j.1 := by
  subst het
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![a, b]
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr (by rw [Matrix.det_fin_two]; exact hab)
  let eqv : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    AlgEquiv.ofAlgHom (linearSubst M) (linearSubst M⁻¹)
      (AlgHom.ext fun _ ↦ by
        rw [AlgHom.comp_apply, ← linearSubst_mul_apply, Matrix.nonsing_inv_mul _ hM,
          linearSubst_one, AlgHom.id_apply])
      (AlgHom.ext fun _ ↦ by
        rw [AlgHom.comp_apply, ← linearSubst_mul_apply, Matrix.mul_nonsing_inv _ hM,
          linearSubst_one, AlgHom.id_apply])
  have hX0 : eqv (X 0) = linearForm a := by
    change linearSubst M (X 0) = _; rw [linearSubst_X, linearForm_def, Fin.sum_univ_two]; simp [M]
  have hX1 : eqv (X 1) = linearForm b := by
    change linearSubst M (X 1) = _; rw [linearSubst_X, linearForm_def, Fin.sum_univ_two]; simp [M]
  have hsymm_hom : (eqv.symm g).IsHomogeneous e := by
    change (linearSubst M⁻¹ g).IsHomogeneous e; exact hg.linearSubst M⁻¹
  refine ⟨binaryMonomialEquiv ℝ e ⟨eqv.symm g, hsymm_hom⟩, ?_⟩
  conv_lhs => rw [← eqv.apply_symm_apply g, eq_sum_binaryMonomialEquiv hsymm_hom]
  have hC : ∀ r : ℝ, eqv (C r) = C r := fun r ↦ by rw [← algebraMap_eq, AlgEquiv.commutes]
  simp [map_sum, map_mul, map_pow, hC, hX0, hX1]

private lemma vandermonde_approx_identity {d q : ℕ} (hqd : q ≤ d)
    (a b : Fin 2 → ℝ) (c : Fin q → ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    let V : Matrix (Fin q) (Fin q) ℝ := (Matrix.vandermonde fun r : Fin q ↦ (r.1 : ℝ))ᵀ
    let A : Fin q → ℝ := fun r ↦ ∑ j : Fin q, (c j / (d.choose j.1 : ℝ)) * ε⁻¹ ^ j.1 * V⁻¹ r j
    ∑ r : Fin q, C (A r) * linearForm (a + ((r.1 : ℝ) * ε) • b) ^ d =
      (∑ j : Fin q, C (c j) * linearForm a ^ (d - j.1) * linearForm b ^ j.1) +
        ∑ l ∈ Finset.Ico q (d + 1), ∑ j : Fin q, (ε ^ (l - j.1)) •
          (C ((c j / (d.choose j.1 : ℝ)) * (d.choose l : ℝ) *
            ∑ r : Fin q, (r.1 : ℝ) ^ l * V⁻¹ r j) *
            linearForm a ^ (d - l) * linearForm b ^ l) := by
  intro V A
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact fun x y hxy ↦ Fin.ext (Nat.cast_injective hxy))
  have hVV : ∀ l j : Fin q, ∑ r : Fin q, (r.1 : ℝ) ^ l.1 * V⁻¹ r j = if l = j then 1 else 0 :=
    fun l j ↦ by
      have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv V hV) l) j
      simpa [V, Matrix.mul_apply, Matrix.one_apply] using hmul
  have hexp : ∀ r : Fin q, linearForm (a + ((r.1 : ℝ) * ε) • b) ^ d =
      ∑ l ∈ Finset.range (d + 1),
        C ((d.choose l : ℝ) * (r.1 : ℝ) ^ l * ε ^ l) *
          linearForm a ^ (d - l) * linearForm b ^ l := fun r ↦ by
    have hlin : linearForm (a + ((r.1 : ℝ) * ε) • b) =
        linearForm a + C ((r.1 : ℝ) * ε) * linearForm b := by
      simp only [linearForm_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
        add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin, add_comm, add_pow]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hch : ((d.choose l : ℕ) : MvPolynomial (Fin 2) ℝ) = C (d.choose l : ℝ) := by simp
    rw [mul_pow, ← map_pow, mul_pow, hch]; simp only [map_mul]; ring
  rw [Finset.sum_congr rfl fun r _ ↦ by rw [hexp r, Finset.mul_sum], Finset.sum_comm]
  have hsplit : Finset.range (d + 1) = Finset.range q ∪ Finset.Ico q (d + 1) := by
    ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range q) (Finset.Ico q (d + 1)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hinner : ∀ l ∈ Finset.range (d + 1),
      ∑ r : Fin q, C (A r) * (C ((d.choose l : ℝ) * (r.1 : ℝ) ^ l * ε ^ l) *
        linearForm a ^ (d - l) * linearForm b ^ l) =
      ∑ j : Fin q, C ((c j / (d.choose j.1 : ℝ)) * ε⁻¹ ^ j.1 * (d.choose l : ℝ) * ε ^ l *
        ∑ r : Fin q, (r.1 : ℝ) ^ l * V⁻¹ r j) * linearForm a ^ (d - l) * linearForm b ^ l :=
    fun l _ ↦ by
      simp only [A, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      trans ∑ r : Fin q, C ((c j / (d.choose j.1 : ℝ)) * ε⁻¹ ^ j.1 * (d.choose l : ℝ) * ε ^ l *
          ((r.1 : ℝ) ^ l * V⁻¹ r j)) * linearForm a ^ (d - l) * linearForm b ^ l
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← mul_assoc, ← mul_assoc, ← map_mul]
        congr 2; congr 1; ring
      · rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum]
        congr 2; congr 1; rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl hinner, hsplit, Finset.sum_union hdisj]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [hVV l]
    rw [Finset.sum_eq_single l]
    · simp only [↓reduceIte, mul_one]
      have hch : (d.choose l.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have heps : ε⁻¹ ^ l.1 * ε ^ l.1 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hε, one_pow]
      rw [show c l / (d.choose l.1 : ℝ) * ε⁻¹ ^ l.1 * (d.choose l.1 : ℝ) * ε ^ l.1 =
        c l * ((d.choose l.1 : ℝ) / (d.choose l.1 : ℝ)) * (ε⁻¹ ^ l.1 * ε ^ l.1) by ring,
        div_self hch, heps, mul_one, mul_one]
    · intro j _ hjl; simp [hjl.symm]
    · intro hmem; exact absurd (Finset.mem_univ l) hmem
  · refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hjl : j.1 ≤ l := by have := (Finset.mem_Ico.mp hl).1; omega
    have heps : ε⁻¹ ^ j.1 * ε ^ l = ε ^ (l - j.1) := by
      calc ε⁻¹ ^ j.1 * ε ^ l = ε⁻¹ ^ j.1 * ε ^ (l - j.1 + j.1) := by
            rw [Nat.sub_add_cancel hjl]
        _ = (ε⁻¹ * ε) ^ j.1 * ε ^ (l - j.1) := by rw [pow_add, mul_pow]; ring
        _ = ε ^ (l - j.1) := by rw [inv_mul_cancel₀ hε, one_pow, one_mul]
    have hcoeff_eq : ε ^ (l - j.1) * ((c j / (d.choose j.1 : ℝ)) * (d.choose l : ℝ) *
          ∑ r : Fin q, (r.1 : ℝ) ^ l * V⁻¹ r j) =
        (c j / (d.choose j.1 : ℝ)) * ε⁻¹ ^ j.1 * (d.choose l : ℝ) * ε ^ l *
          ∑ r : Fin q, (r.1 : ℝ) ^ l * V⁻¹ r j := by
      rw [← heps]; ring
    rw [smul_eq_C_mul, ← mul_assoc, ← mul_assoc, ← map_mul, hcoeff_eq]

private lemma isRealRooted_dual_grouping {f φ : MvPolynomial (Fin 2) ℝ} {s : ℕ}
    (hφ_mem : φ ∈ apolarAnnihilator f) (hφ_real : IsRealRooted φ s) :
    ∃ (m : ℕ) (w : Fin m → (Fin 2 → ℝ)) (t : Fin m → ℕ),
      (∀ k, w k ≠ 0) ∧ Pairwise (AreNonProportional on w) ∧
      (∀ k, 1 ≤ t k) ∧ ∑ k, t k = s ∧
      (∏ k : Fin m, dualBinaryForm (w k) ^ t k) ∈ apolarAnnihilator f := by
  classical
  obtain ⟨_, _, c₀, v, hc₀, hv0, hφ_eq⟩ := hφ_real
  let π : Fin s → Projectivization ℝ (Fin 2 → ℝ) := fun i ↦ Projectivization.mk ℝ (v i) (hv0 i)
  let Pset : Finset (Projectivization ℝ (Fin 2 → ℝ)) := Finset.univ.image π
  let m := Pset.card
  let e : Fin m ≃ Pset := (Fintype.equivFinOfCardEq (Fintype.card_coe Pset)).symm
  let u : Fin m → (Fin 2 → ℝ) := fun k ↦ (e k).1.rep
  let w : Fin m → (Fin 2 → ℝ) := fun k ↦ ![-(u k 1), u k 0]
  have hw0 : ∀ k, w k ≠ 0 := fun k h ↦ (e k).1.rep_ne_zero (funext fun l ↦ by
    fin_cases l
    · exact congrFun h 1
    · exact neg_eq_zero.mp (congrFun h 0))
  have hw_pair : Pairwise (AreNonProportional on w) := fun k₁ k₂ hk ↦ by
    change AreNonProportional ![-(u k₁ 1), u k₁ 0] ![-(u k₂ 1), u k₂ 0]
    rw [areNonProportional_swap_left_iff,
      ← projectivization_mk_ne_iff_areNonProportional (e k₁).1.rep_ne_zero (e k₂).1.rep_ne_zero,
      (e k₁).1.mk_rep, (e k₂).1.mk_rep]
    exact fun heq ↦ hk (e.injective (Subtype.ext heq))
  let idx : Fin s → Fin m := fun i ↦ e.symm ⟨π i, Finset.mem_image_of_mem π (Finset.mem_univ i)⟩
  let fib : Fin m → Finset (Fin s) := fun k ↦ Finset.univ.filter (fun i ↦ idx i = k)
  let t : Fin m → ℕ := fun k ↦ (fib k).card
  have ht_sum : ∑ k : Fin m, t k = s := by
    simpa [t, fib] using (Finset.card_eq_sum_card_fiberwise (f := idx) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  have ht1 : ∀ k, 1 ≤ t k := fun k ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e k).2
    refine Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    exact e.symm_apply_eq.mpr (Subtype.ext hi)
  have hprod_mem : (∏ k : Fin m, dualBinaryForm (w k) ^ t k) ∈ apolarAnnihilator f := by
    have hcoeff : ∀ i : Fin s, ∃ α : ℝ, α ≠ 0 ∧
        linearForm (v i) = C α * dualBinaryForm (w (idx i)) := fun i ↦ by
      have hmk : Projectivization.mk ℝ (u (idx i)) (e (idx i)).1.rep_ne_zero = π i := by
        dsimp only [u]; rw [(e (idx i)).1.mk_rep]; exact congrArg Subtype.val (e.apply_symm_apply _)
      obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mp hmk.symm
      refine ⟨α.1, α.ne_zero, ?_⟩
      dsimp only [w]
      rw [← hα, Units.smul_def, linearForm_smul, ← linearForm_eq_dualBinaryForm_swap]
    choose α hα0 hαeq using hcoeff
    let c' : ℝ := c₀ * ∏ i : Fin s, α i
    have hc' : c' ≠ 0 := mul_ne_zero hc₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hα0 i)
    have hφ_dual : φ = C c' * ∏ k : Fin m, dualBinaryForm (w k) ^ t k := by
      rw [hφ_eq, Finset.prod_congr rfl fun i _ ↦ hαeq i, Finset.prod_mul_distrib, ← map_prod]
      rw [show (∏ x : Fin s, dualBinaryForm (w (idx x))) =
          ∏ k : Fin m, ∏ _ ∈ fib k, dualBinaryForm (w k) from by
        rw [← Finset.prod_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2]]
      simp_rw [Finset.prod_const, t]; dsimp only [c']; rw [map_mul, mul_assoc]
    have hinv : (∏ k : Fin m, dualBinaryForm (w k) ^ t k) = C c'⁻¹ * φ := by
      rw [hφ_dual, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc', map_one, one_mul]
    rw [hinv]; exact Ideal.mul_mem_left _ _ hφ_mem
  exact ⟨m, w, t, hw0, hw_pair, ht1, ht_sum, hprod_mem⟩

private lemma hasBorderRankAtMost_of_exists_isRealRooted {f : MvPolynomial (Fin 2) ℝ} {d s : ℕ}
    (hf : f.IsHomogeneous d) (hsd : s ≤ d) {φ : MvPolynomial (Fin 2) ℝ}
    (hφ_mem : φ ∈ apolarAnnihilator f) (hφ_real : IsRealRooted φ s) :
    HasBorderRankAtMost f d s := by
  classical
  obtain ⟨m, w, t, hw0, hw_pair, ht1, ht_sum, hprod_mem⟩ :=
    isRealRooted_dual_grouping hφ_mem hφ_real
  obtain ⟨g, hg, hf_eq⟩ := (mem_apolarAnnihilator_prod_dualBinaryForm_pow_iff hf w hw0 hw_pair
    t ht1 (by omega)).mp hprod_mem
  choose z hwz using fun k ↦ exists_areNonProportional (hw0 k)
  choose ck hck using fun k ↦
    exists_coeff_linearForm_basis (hwz k) (Nat.sub_add_cancel (ht1 k)) (hg k)
  let V : ∀ k : Fin m, Matrix (Fin (t k)) (Fin (t k)) ℝ :=
    fun k ↦ (Matrix.vandermonde fun r : Fin (t k) ↦ (r.1 : ℝ))ᵀ
  let A : ∀ k : Fin m, Fin (t k) → ℝ → ℝ := fun k r ε ↦
    ∑ j : Fin (t k), (ck k j / (d.choose j.1 : ℝ)) * ε⁻¹ ^ j.1 * (V k)⁻¹ r j
  let F : ℕ → MvPolynomial (Fin 2) ℝ := fun n ↦
    ∑ k : Fin m, ∑ r : Fin (t k),
      C (A k r (n + 1 : ℝ)⁻¹) * linearForm (w k + ((r.1 : ℝ) * (n + 1 : ℝ)⁻¹) • z k) ^ d
  have hF_hom : ∀ n, (F n).IsHomogeneous d := fun n ↦
    IsHomogeneous.sum _ _ _ fun k _ ↦ IsHomogeneous.sum _ _ _ fun r _ ↦ by
      simpa only [zero_add, one_mul] using (isHomogeneous_C (Fin 2) _).mul
        ((isHomogeneous_linearForm _).pow d)
  have hF_rank : ∀ n, waringRank (F n) d ≤ s := fun n ↦ by
    let ι := Σ k : Fin m, Fin (t k)
    have hcard : Fintype.card ι = s := by simp [ι, Fintype.card_sigma, ht_sum]
    let eσ : Fin s ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
    refine waringRank_le_of_hasWaringDecomp
      ⟨fun i ↦ A (eσ i).1 (eσ i).2 (n + 1 : ℝ)⁻¹,
       fun i ↦ w (eσ i).1 + (((eσ i).2).1 * (n + 1 : ℝ)⁻¹) • z (eσ i).1, ?_, ?_⟩
    · intro i h0
      have hw_eq : w (eσ i).1 = (-(((eσ i).2).1 * (n + 1 : ℝ)⁻¹)) • z (eσ i).1 := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
      exact ((areNonProportional_iff_forall_ne_smul (hwz (eσ i).1).right_ne_zero).mp
        (hwz (eσ i).1).symm _) hw_eq
    · dsimp only [F]
      have hsig := Fintype.sum_sigma (fun p : ι ↦
        C (A p.1 p.2 (n + 1 : ℝ)⁻¹) * linearForm (w p.1 + ((p.2).1 * (n + 1 : ℝ)⁻¹) • z p.1) ^ d)
      rw [← hsig]
      exact (eσ.sum_comp _).symm
  let P : ∀ k : Fin m, ℕ → Fin (t k) → homogeneousSubmodule (Fin 2) ℝ d := fun k l j ↦
    ⟨C ((ck k j / (d.choose j.1 : ℝ)) * (d.choose l : ℝ) *
        ∑ r : Fin (t k), (r.1 : ℝ) ^ l * (V k)⁻¹ r j) *
        linearForm (w k) ^ (d - l) * linearForm (z k) ^ l, by
      rw [mem_homogeneousSubmodule]
      by_cases hld : l ≤ d
      · simpa only [zero_add, one_mul, Nat.sub_add_cancel hld] using
          ((isHomogeneous_C (Fin 2) _).mul ((isHomogeneous_linearForm _).pow (d - l))).mul
            ((isHomogeneous_linearForm _).pow l)
      · simp only [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hld), Nat.cast_zero, mul_zero,
          zero_mul, map_zero]
        exact isHomogeneous_zero _ _ _⟩
  have hF_diff : ∀ n : ℕ, (⟨F n, hF_hom n⟩ : homogeneousSubmodule (Fin 2) ℝ d) - ⟨f, hf⟩ =
      ∑ k : Fin m, ∑ l ∈ Finset.Ico (t k) (d + 1), ∑ j : Fin (t k),
        (((n + 1 : ℝ)⁻¹) ^ (l - j.1)) • P k l j := fun n ↦ by
    apply Subtype.ext
    rw [Submodule.coe_sub]
    simp only [F, Submodule.coe_sum, SetLike.val_smul, P]
    have hε : (n + 1 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have hterm : ∀ k : Fin m,
        (∑ r : Fin (t k), C (A k r (n + 1 : ℝ)⁻¹) *
            linearForm (w k + ((r.1 : ℝ) * (n + 1 : ℝ)⁻¹) • z k) ^ d) -
          g k * linearForm (w k) ^ (d - t k + 1) =
        ∑ l ∈ Finset.Ico (t k) (d + 1), ∑ j : Fin (t k), ((n + 1 : ℝ)⁻¹ ^ (l - j.1)) •
          (C ((ck k j / (d.choose j.1 : ℝ)) * (d.choose l : ℝ) *
              ∑ r : Fin (t k), (r.1 : ℝ) ^ l * (V k)⁻¹ r j) *
            linearForm (w k) ^ (d - l) * linearForm (z k) ^ l) := fun k ↦ by
      have htk_le : t k ≤ d := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ k)).trans (ht_sum.le.trans hsd)
      rw [vandermonde_approx_identity htk_le (w k) (z k) (ck k) hε]
      have hgk : g k * linearForm (w k) ^ (d - t k + 1) =
          ∑ j : Fin (t k), C (ck k j) * linearForm (w k) ^ (d - j.1) * linearForm (z k) ^ j.1 := by
        rw [hck k, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj_le : j.1 ≤ t k - 1 := Nat.le_pred_of_lt j.isLt
        calc C (ck k j) * linearForm (w k) ^ (t k - 1 - j.1) *
                linearForm (z k) ^ j.1 * linearForm (w k) ^ (d - t k + 1)
            = C (ck k j) * (linearForm (w k) ^ (t k - 1 - j.1) *
                linearForm (w k) ^ (d - t k + 1)) * linearForm (z k) ^ j.1 := by ring
          _ = C (ck k j) * linearForm (w k) ^ (d - j.1) * linearForm (z k) ^ j.1 := by
                rw [← pow_add, show t k - 1 - j.1 + (d - t k + 1) = d - j.1 by omega]
      rw [hgk, add_sub_cancel_left]
    rw [hf_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  have htend_F : Filter.Tendsto (fun n ↦ binaryEuclideanEquiv d ⟨F n, hF_hom n⟩) Filter.atTop
      (nhds (binaryEuclideanEquiv d ⟨f, hf⟩)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    have hzero : Filter.Tendsto (fun n : ℕ ↦
        ∑ k : Fin m, ∑ l ∈ Finset.Ico (t k) (d + 1), ∑ j : Fin (t k),
          (((n + 1 : ℝ)⁻¹) ^ (l - j.1)) • binaryEuclideanEquiv d (P k l j))
        Filter.atTop (nhds 0) := by
      rw [show (0 : EuclideanSpace ℝ (Fin (d + 1))) =
        ∑ k : Fin m, ∑ l ∈ Finset.Ico (t k) (d + 1), ∑ j : Fin (t k), 0 by simp]
      refine tendsto_finsetSum _ fun k _ ↦ tendsto_finsetSum _ fun l hl ↦
        tendsto_finsetSum _ fun j _ ↦ ?_
      have hpow_ne : l - j.1 ≠ 0 := by have := (Finset.mem_Ico.mp hl).1; omega
      have hinv_t : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) ^ (l - j.1)) Filter.atTop
          (nhds 0) := by
        have hnat : Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop
        have h1 := tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1 hnat)
        simpa [zero_pow hpow_ne] using h1.pow (l - j.1)
      simpa using hinv_t.smul (tendsto_const_nhds (x := binaryEuclideanEquiv d (P k l j)))
    refine hzero.congr fun n ↦ ?_
    rw [← map_sub, hF_diff n, map_sum]
    simp_rw [map_sum, map_smul]
  exact ⟨hf, mem_closure_of_tendsto htend_F (Filter.Eventually.of_forall fun n ↦
    ⟨⟨F n, hF_hom n⟩, hF_rank n, rfl⟩)⟩

private noncomputable def binaryEvalCat (d s : ℕ) (hsd : s ≤ d)
    (y : EuclideanSpace ℝ (Fin (s + 1))) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d - s + 1)) :=
  WithLp.toLp 2 fun i ↦
    ((d.factorial : ℝ) / ((d - s - i.1).factorial * i.1.factorial : ℝ)) *
      ∑ j : Fin (s + 1), (z ⟨i.1 + j.1, by omega⟩ / (d.choose (i.1 + j.1) : ℝ)) * y j

private lemma binaryEuclideanEquiv_catalecticant {d s : ℕ} (hsd : s ≤ d)
    (a : homogeneousSubmodule (Fin 2) ℝ s) (b : homogeneousSubmodule (Fin 2) ℝ d) :
    binaryEuclideanEquiv (d - s)
        (binaryCatalecticant ((mem_homogeneousSubmodule d b.1).mp b.2) s a) =
      binaryEvalCat d s hsd (binaryEuclideanEquiv s a) (binaryEuclideanEquiv d b) := by
  ext i
  rw [binaryEuclideanEquiv_apply, catalecticant_apply_coe, binaryEvalCat, PiLp.toLp_apply]
  have hcat := binaryMonomialEquiv_catalecticant ((mem_homogeneousSubmodule d b.1).mp b.2) hsd a i
  simpa [Matrix.mulVec, dotProduct, catalecticantMatrix_apply, binaryNormalizedCoeff_def,
    binaryEuclideanEquiv_apply, binaryMonomialEquiv_apply] using hcat

private lemma continuous_binaryEvalCat (d s : ℕ) (hsd : s ≤ d) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (s + 1)) × EuclideanSpace ℝ (Fin (d + 1)) ↦
      binaryEvalCat d s hsd p.1 p.2) := by
  refine (PiLp.continuous_toLp (p := 2) (fun _ : Fin (d - s + 1) ↦ ℝ)).comp
    (continuous_pi fun i ↦ ?_)
  exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    (((PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) ⟨i.1 + j.1, by omega⟩).comp
      continuous_snd).div_const _).mul ((PiLp.continuous_apply 2 _ j).comp continuous_fst))

/-- **Real apolarity characterization of real border rank**: `borderRank f d ≤ s` iff
`apolarAnnihilator f` contains a real-rooted form of degree `s`. -/
theorem borderRank_le_iff_exists_isRealRooted {f : MvPolynomial (Fin 2) ℝ} {d s : ℕ}
    (hf : f.IsHomogeneous d) :
    borderRank f d ≤ s ↔ ∃ φ ∈ apolarAnnihilator f, IsRealRooted φ s := by
  rw [hasBorderRankAtMost_iff_borderRank_le hf]
  rcases eq_or_ne s 0 with rfl | hs0
  · constructor
    · rintro ⟨_, hcl⟩
      have hset : { g : homogeneousSubmodule (Fin 2) ℝ d | waringRank g.1 d ≤ 0 } = {0} := by
        ext g; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.le_zero]
        refine ⟨fun hg0 ↦ Subtype.ext ?_,
          fun hg0 ↦ by rw [hg0, Submodule.coe_zero, waringRank_zero]⟩
        obtain ⟨_, _, _, h0⟩ := hasWaringDecomp_waringRank ((mem_homogeneousSubmodule d g.1).mp g.2)
        simpa [hg0] using h0
      rw [hset, Set.image_singleton, map_zero, isClosed_singleton.closure_eq,
        Set.mem_singleton_iff, (binaryEuclideanEquiv d).map_eq_zero_iff] at hcl
      have hf0 : f = 0 := congrArg Subtype.val hcl
      subst hf0
      exact ⟨1, by rw [apolarAnnihilator_zero]; exact Submodule.mem_top, one_ne_zero,
        isHomogeneous_one _ _, 1, Fin.elim0, one_ne_zero, fun i ↦ i.elim0, by simp⟩
    · rintro ⟨φ, hφ_mem, hφ_ne, hφ_hom, _⟩
      have hC := totalDegree_eq_zero_iff_eq_C.mp
        ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr hφ_hom)
      have hc0 : φ.coeff 0 ≠ 0 := fun hc ↦ hφ_ne (by rw [hC, hc, map_zero])
      rw [mem_apolarAnnihilator_iff, hC, diffOp_C, LinearMap.smul_apply, one_apply_eq_self,
        smul_eq_zero] at hφ_mem
      rw [hφ_mem.resolve_left hc0]
      exact hasBorderRankAtMost_of_waringRank_le (isHomogeneous_zero _ _ _) (by simp)
  · by_cases hsd : s ≤ d
    · constructor
      · rintro ⟨_, hcl⟩
        have hg_seq : ∃ g : ℕ → homogeneousSubmodule (Fin 2) ℝ d,
            (∀ n, waringRank (g n).1 d ≤ s) ∧
              Filter.Tendsto (fun n ↦ binaryEuclideanEquiv d (g n)) Filter.atTop
                (nhds (binaryEuclideanEquiv d ⟨f, hf⟩)) := by
          have hex : ∀ n : ℕ, ∃ y ∈ binaryEuclideanEquiv d ''
              { g : homogeneousSubmodule (Fin 2) ℝ d | waringRank g.1 d ≤ s },
              dist (binaryEuclideanEquiv d ⟨f, hf⟩) y < (n + 1 : ℝ)⁻¹ := fun n ↦
            Metric.mem_closure_iff.mp hcl _ (by positivity)
          choose y hy hdist using hex
          choose g hg hy_eq using hy
          refine ⟨g, hg, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          refine ⟨N, fun n hn ↦ ?_⟩
          rw [dist_comm, hy_eq n]
          have hinv_le : (n + 1 : ℝ)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
            simpa [one_div] using one_div_le_one_div_of_le (by positivity)
              (show (N : ℝ) + 1 ≤ n + 1 by exact_mod_cast Nat.succ_le_succ hn)
          exact (hdist n).trans (hinv_le.trans_lt hN)
        obtain ⟨g, hg_rk, hg_tend⟩ := hg_seq
        have hφ_seq : ∀ n, ∃ φ : homogeneousSubmodule (Fin 2) ℝ s,
            φ.1 ∈ apolarAnnihilator (g n).1 ∧ IsRealRooted φ.1 s := fun n ↦ by
          obtain ⟨φ, hmem, hsq⟩ := (waringRank_le_iff_exists_isSquarefreeRealRooted
            ((mem_homogeneousSubmodule d _).mp (g n).2)).mp (hg_rk n)
          exact ⟨⟨φ, (mem_homogeneousSubmodule s φ).mpr hsq.isHomogeneous⟩, hmem, hsq.isRealRooted⟩
        choose φ hφ_mem hφ_real using hφ_seq
        let x : ℕ → EuclideanSpace ℝ (Fin (s + 1)) := fun n ↦ binaryEuclideanEquiv s (φ n)
        have hx0 : ∀ n, x n ≠ 0 := fun n h0 ↦ (hφ_real n).ne_zero
          (congrArg Subtype.val ((binaryEuclideanEquiv s).map_eq_zero_iff.mp h0))
        let v : ℕ → EuclideanSpace ℝ (Fin (s + 1)) := fun n ↦ ‖x n‖⁻¹ • x n
        have hv_sph : ∀ n, v n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (s + 1))) 1 := fun n ↦ by
          simp [v, norm_smul, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hx0 n))]
        obtain ⟨v₀, hv₀_sph, sub, hsub_mono, hv_tend⟩ :=
          (isCompact_sphere 0 1).tendsto_subseq hv_sph
        let ψ : homogeneousSubmodule (Fin 2) ℝ s := (binaryEuclideanEquiv s).symm v₀
        have hv₀0 : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_sph
        have hψ0 : ψ.1 ≠ 0 := fun h0 ↦ hv₀0 ((binaryEuclideanEquiv s).symm.map_eq_zero_iff.mp
          (Subtype.ext h0))
        have hψ_real : IsRealRooted ψ.1 s := by
          refine isRealRooted_of_tendsto (fun k ↦ ‖x (sub k)‖⁻¹ • φ (sub k)) (fun k ↦ ?_) ψ hψ0 ?_
          · simpa using (hφ_real (sub k)).smul (inv_ne_zero (norm_ne_zero_iff.mpr (hx0 (sub k))))
          · have hfun : (fun k ↦ binaryEuclideanEquiv s (‖x (sub k)‖⁻¹ • φ (sub k))) =
                v ∘ sub := by
              ext1 k; simp [v, x]
            have hlim : binaryEuclideanEquiv s ψ = v₀ := by simp [ψ]
            rw [hfun, hlim]; exact hv_tend
        have hψ_mem : ψ.1 ∈ apolarAnnihilator f := by
          rw [mem_apolarAnnihilator_iff]
          change (binaryCatalecticant hf s ψ).1 = 0
          rw [← Submodule.coe_zero (R := ℝ), ← Subtype.ext_iff,
            ← (binaryEuclideanEquiv (d - s)).map_eq_zero_iff]
          have hsub_tend : Filter.Tendsto (fun k ↦ (v (sub k), binaryEuclideanEquiv d (g (sub k))))
              Filter.atTop (nhds (v₀, binaryEuclideanEquiv d ⟨f, hf⟩)) := by
            rw [nhds_prod_eq]
            exact hv_tend.prodMk (hg_tend.comp hsub_mono.tendsto_atTop)
          have hcat_tend := ((continuous_binaryEvalCat d s hsd).tendsto _).comp hsub_tend
          have hzero_seq : ∀ k,
              binaryEvalCat d s hsd (v (sub k)) (binaryEuclideanEquiv d (g (sub k))) = 0 :=
            fun k ↦ by
              have hmem_k : (‖x (sub k)‖⁻¹ • φ (sub k)).1 ∈ apolarAnnihilator (g (sub k)).1 := by
                change ‖x (sub k)‖⁻¹ • (φ (sub k)).1 ∈ _
                rw [smul_eq_C_mul]
                exact Ideal.mul_mem_left _ _ (hφ_mem (sub k))
              rw [← mem_ker_catalecticant_iff ((mem_homogeneousSubmodule d _).mp (g (sub k)).2) s,
                LinearMap.mem_ker] at hmem_k
              have heqk := binaryEuclideanEquiv_catalecticant hsd
                (‖x (sub k)‖⁻¹ • φ (sub k)) (g (sub k))
              have harg : binaryEuclideanEquiv s (‖x (sub k)‖⁻¹ • φ (sub k)) = v (sub k) := by
                simp [v, x]
              rw [← harg, ← heqk, hmem_k, map_zero]
          have hlim0 := tendsto_nhds_unique (hcat_tend.congr fun k ↦ hzero_seq k) tendsto_const_nhds
          have hψ_eq := binaryEuclideanEquiv_catalecticant hsd ψ ⟨f, hf⟩
          rw [show binaryEuclideanEquiv s ψ = v₀ from by simp [ψ], hlim0] at hψ_eq
          exact hψ_eq
        exact ⟨ψ.1, hψ_mem, hψ_real⟩
      · rintro ⟨φ, hφ_mem, hφ_real⟩
        exact hasBorderRankAtMost_of_exists_isRealRooted hf hsd hφ_mem hφ_real
    · have hrk : waringRank f d ≤ s := by
        rcases eq_or_ne d 0 with rfl | hd0
        · have hfC := totalDegree_eq_zero_iff_eq_C.mp
            ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr hf)
          exact (waringRank_le_of_hasWaringDecomp ⟨fun _ ↦ f.coeff 0, fun _ ↦ ![1, 0],
            fun _ h ↦ one_ne_zero (congrFun h 0), by
              simpa [Fin.sum_univ_one] using hfC⟩).trans (Nat.pos_of_ne_zero hs0)
        · exact (waringRank_le_deg_of_isHomogeneous (Nat.pos_of_ne_zero hd0) hf).trans (by omega)
      constructor
      · intro _
        obtain ⟨φ, hφ_mem, hsq⟩ := (waringRank_le_iff_exists_isSquarefreeRealRooted hf).mp hrk
        exact ⟨φ, hφ_mem, hsq.isRealRooted⟩
      · intro _; exact hasBorderRankAtMost_of_waringRank_le hf hrk

end RealBorderRank

/-! ### 4. Concrete Cubic Witnesses -/

section Witnesses

private lemma X_zero_sq_mul_X_one_isHomogeneous :
    ((X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℝ)).IsHomogeneous 3 := by
  simpa using (isHomogeneous_X_pow (0 : Fin 2) 2).mul (isHomogeneous_X ℝ 1)

private lemma deg_one_apolar_X_zero_sq_mul_X_one {φ : MvPolynomial (Fin 2) ℝ}
    (hφ : φ.IsHomogeneous 1)
    (hmem : φ ∈ apolarAnnihilator ((X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℝ))) : φ = 0 := by
  rw [eq_sum_binaryMonomialEquiv hφ, Fin.sum_univ_two] at hmem ⊢
  rw [mem_apolarAnnihilator_iff] at hmem
  have h0 : diffOp (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) (X 0 ^ 2 * X 1) = 2 * X 0 * X 1 := by
    rw [diffOp_X, Derivation.coeFn_coe, pderiv_mul, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp
  have h1 : diffOp (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) (X 0 ^ 2 * X 1) = X 0 ^ 2 := by
    rw [diffOp_X, Derivation.coeFn_coe, pderiv_mul, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp
  simp only [Fin.val_zero, Nat.sub_zero, pow_one, Fin.val_one, Nat.sub_self, pow_zero, mul_one,
    map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp, diffOp_C,
    LinearMap.smul_apply, one_apply_eq_self, smul_eq_C_mul, h0, h1] at hmem
  have hev10 := congrArg (eval ![1, 0]) hmem
  have hev11 := congrArg (eval ![1, 1]) hmem
  simp only [map_add, map_mul, map_pow, map_ofNat, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add, mul_one, one_pow,
    map_zero] at hev10 hev11
  have hb1 : binaryMonomialEquiv ℝ 1 ⟨φ, hφ⟩ 1 = 0 := hev10
  have hb0 : binaryMonomialEquiv ℝ 1 ⟨φ, hφ⟩ 0 = 0 := by linarith
  simp [hb0, hb1]

private lemma deg_two_apolar_X_zero_sq_mul_X_one {φ : MvPolynomial (Fin 2) ℝ}
    (hφ : φ.IsHomogeneous 2)
    (hmem : φ ∈ apolarAnnihilator ((X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℝ))) :
    ∃ b : ℝ, φ = C b * X 1 ^ 2 := by
  rw [eq_sum_binaryMonomialEquiv hφ, Fin.sum_univ_three] at hmem ⊢
  rw [mem_apolarAnnihilator_iff] at hmem
  have h00 : diffOp ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2) (X 0 ^ 2 * X 1) = 2 * X 1 := by
    conv_lhs => arg 1; arg 2; rw [sq]
    rw [diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe]
    have hC2 : (C 2 : MvPolynomial (Fin 2) ℝ) = 2 := map_ofNat C 2
    have h0' : (pderiv (0 : Fin 2)) (X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℝ) =
        C 2 * (X 0 * X 1) := by
      simp [pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), hC2]; ring
    rw [h0', pderiv_C_mul]
    simp [pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), hC2]
  have h01 : diffOp (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ)
      (diffOp (X 1) (X 0 ^ 2 * X 1)) = 2 * X 0 := by
    rw [diffOp_X, diffOp_X, Derivation.coeFn_coe, Derivation.coeFn_coe]
    simp only [pderiv_mul, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp
  have h11 : diffOp ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2) (X 0 ^ 2 * X 1) = 0 := by
    conv_lhs => arg 1; arg 2; rw [sq]
    rw [diffOp_mul, mul_apply_eq_comp, diffOp_X]
    simp only [Derivation.coeFn_coe, pderiv_mul, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp
  simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, Fin.val_one, Nat.reduceSub, pow_one,
    Fin.val_two, Nat.sub_self, map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp,
    diffOp_C, LinearMap.smul_apply, one_apply_eq_self, smul_eq_C_mul, h00, h01, h11, mul_zero,
    add_zero] at hmem
  have hev01 := congrArg (eval ![0, 1]) hmem
  have hev10 := congrArg (eval ![1, 0]) hmem
  simp only [map_add, map_mul, map_ofNat, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add, map_zero]
    at hev01 hev10
  have hb0 : binaryMonomialEquiv ℝ 2 ⟨φ, hφ⟩ 0 = 0 := by linarith
  have hb1 : binaryMonomialEquiv ℝ 2 ⟨φ, hφ⟩ 1 = 0 := by linarith
  refine ⟨binaryMonomialEquiv ℝ 2 ⟨φ, hφ⟩ 2, ?_⟩
  simp [hb0, hb1]

/-- Real Waring rank witness: `waringRank (X 0 ^ 2 * X 1) 3 = 3` over `ℝ`. -/
theorem waringRank_X_zero_sq_mul_X_one :
    waringRank ((X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℝ)) 3 = 3 := by
  refine le_antisymm
    (waringRank_le_deg_of_isHomogeneous (by omega) X_zero_sq_mul_X_one_isHomogeneous) ?_
  by_contra hlt
  obtain ⟨φ, hφ_mem, _, hφ_hom, c, v, hc, hv0, hv_pair, hφ_eq⟩ :=
    (waringRank_le_iff_exists_isSquarefreeRealRooted X_zero_sq_mul_X_one_isHomogeneous).mp
      (show waringRank ((X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℝ)) 3 ≤ 2 by omega)
  obtain ⟨b, hb⟩ := deg_two_apolar_X_zero_sq_mul_X_one hφ_hom hφ_mem
  have heq : C b * X 1 ^ 2 = C c * linearForm (v 0) * linearForm (v 1) := by
    simpa [hb, Fin.prod_univ_two, mul_assoc] using hφ_eq
  have hev := congrArg (eval ![1, 0]) heq
  simp only [map_mul, map_pow, eval_C, eval_X, eval_linearForm, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
    add_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hev
  have hnp := hv_pair (by decide : (0 : Fin 2) ≠ 1)
  dsimp only [Function.onFun] at hnp; rw [areNonProportional_iff] at hnp
  have hder0 : c * (v 0 1 * v 1 0 + v 0 0 * v 1 1) = 0 := by
    have h1 : eval ![1, 0] (pderiv 1 (C b * X 1 ^ 2)) = 0 := by simp
    have h2 : eval ![1, 0] (pderiv 1 (C c * linearForm (v 0) * linearForm (v 1))) =
        c * (v 0 1 * v 1 0 + v 0 0 * v 1 1) := by
      simp [pderiv_linearForm, Fin.sum_univ_two]; ring
    rw [← h1, ← h2, heq]
  rw [mul_assoc] at hev
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_left hc) with hv00 | hv10
  · have hv10 : v 1 0 ≠ 0 := fun h10 ↦ hnp (by simp [hv00, h10])
    have hv01 : v 0 1 = 0 := by
      have hd : c * (v 0 1 * v 1 0) = 0 := by simpa [hv00] using hder0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hc)).resolve_right hv10
    exact hv0 0 (funext fun i ↦ by fin_cases i <;> simp [hv00, hv01])
  · have hv00 : v 0 0 ≠ 0 := fun h00 ↦ hnp (by simp [h00, hv10])
    have hv11 : v 1 1 = 0 := by
      have hd : c * (v 0 0 * v 1 1) = 0 := by simpa [hv10] using hder0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hc)).resolve_left hv00
    exact hv0 1 (funext fun i ↦ by fin_cases i <;> simp [hv10, hv11])

/-- Real border rank witness: `borderRank (X 0 ^ 2 * X 1) 3 = 2` over `ℝ`. -/
theorem borderRank_X_zero_sq_mul_X_one :
    borderRank ((X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℝ)) 3 = 2 := by
  refine le_antisymm ?_ ?_
  · refine (borderRank_le_iff_exists_isRealRooted X_zero_sq_mul_X_one_isHomogeneous).mpr
      ⟨X 1 ^ 2, ?_, pow_ne_zero 2 (X_ne_zero 1), isHomogeneous_X_pow 1 2, 1, fun _ ↦ ![0, 1],
        one_ne_zero, fun _ h ↦ one_ne_zero (congrFun h 1), by
          simp [linearForm_def, Fin.sum_univ_two, sq]⟩
    rw [mem_apolarAnnihilator_iff]; conv_lhs => arg 1; arg 2; rw [sq]
    rw [diffOp_mul, mul_apply_eq_comp, diffOp_X]
    simp [Derivation.coeFn_coe, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  · by_contra hlt
    obtain ⟨φ, hφ_mem, hφ_real⟩ := (borderRank_le_iff_exists_isRealRooted
      X_zero_sq_mul_X_one_isHomogeneous).mp
      (show borderRank ((X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℝ)) 3 ≤ 1 by omega)
    exact hφ_real.ne_zero (deg_one_apolar_X_zero_sq_mul_X_one hφ_real.isHomogeneous hφ_mem)

/-- Real Waring rank witness: `waringRank (X 0 ^ 3) 3 = 1` over `ℝ`. -/
theorem waringRank_X_zero_cube :
    waringRank ((X 0 ^ 3 : MvPolynomial (Fin 2) ℝ)) 3 = 1 := by
  refine le_antisymm
    (waringRank_le_of_hasWaringDecomp ⟨fun _ ↦ 1, fun _ ↦ ![1, 0],
      fun _ h ↦ one_ne_zero (congrFun h 0), by simp [linearForm_def, Fin.sum_univ_two]⟩)
    ((le_waringRank_iff (isHomogeneous_X_pow 0 3)).mpr fun r ⟨_, _, _, heq⟩ ↦ ?_)
  by_contra hlt; obtain rfl : r = 0 := by omega
  have h0 := congrArg (eval ![1, 0]) heq; simp at h0

/-- Real border rank witness: `borderRank (X 0 ^ 3) 3 = 1` over `ℝ`. -/
theorem borderRank_X_zero_cube :
    borderRank ((X 0 ^ 3 : MvPolynomial (Fin 2) ℝ)) 3 = 1 := by
  refine le_antisymm ((borderRank_le_waringRank (isHomogeneous_X_pow 0 3)).trans_eq
    waringRank_X_zero_cube) ?_
  by_contra hlt
  obtain ⟨φ, hφ_mem, hφ_real⟩ := (borderRank_le_iff_exists_isRealRooted
    (isHomogeneous_X_pow 0 3)).mp (show borderRank ((X 0 ^ 3 : MvPolynomial (Fin 2) ℝ)) 3 ≤ 0 by
      omega)
  have hC := totalDegree_eq_zero_iff_eq_C.mp
    ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr hφ_real.isHomogeneous)
  have hc0 : φ.coeff 0 ≠ 0 := fun hc ↦ hφ_real.ne_zero (by rw [hC, hc, map_zero])
  rw [mem_apolarAnnihilator_iff, hC, diffOp_C, LinearMap.smul_apply, one_apply_eq_self,
    smul_eq_zero] at hφ_mem
  have h0 := congrArg (eval ![1, 0]) (hφ_mem.resolve_left hc0); simp at h0

end Witnesses

end MvPolynomial
