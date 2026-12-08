module

public import PaperLib.Analysis.MvPolynomial.HermitianPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Hermitian Sums of Squares and Ebenfelt's SOS Conjecture

The Hermitian sums-of-squares (SOS) cone `IsHermitianSOS`, exact Hermitian rank of SOS
polynomials without linear independence assumptions, vanishing of the negative inertia index for
SOS polynomials, the triangular threshold `ebenfeltSOSBound`, and the canonical statement of
Ebenfelt's SOS Conjecture (Ebenfelt 2017) with explicit witnesses.

## Main declarations

* `MvPolynomial.IsHermitianSOS`, `MvPolynomial.IsHermitianSOS.isHermitianPoly`,
  `MvPolynomial.IsHermitianSOS.evalConj_re_nonneg`, `MvPolynomial.isHermitianSOS_normSqPoly`,
  `MvPolynomial.hermitianSpan_eq_span_of_sos`, `MvPolynomial.hermitianRank_eq_finrank_span_of_sos`,
  `MvPolynomial.IsHermitianSOS.neg_index_eq_zero`,
  `MvPolynomial.IsHermitianSOS.exists_linearIndependent_sos`
* `MvPolynomial.ebenfeltSOSBound`, `MvPolynomial.ebenfeltSOSBound_spec`,
  `MvPolynomial.ebenfeltSOSBound_pos_of_two_le`, `MvPolynomial.ebenfeltSOSBound_two`,
  `MvPolynomial.ebenfeltSOSBound_three`, `MvPolynomial.ebenfeltSOSBound_four`
* `MvPolynomial.EbenfeltSOSConjecture`, `MvPolynomial.ebenfeltSOSConjecture_witness_one`,
  `MvPolynomial.ebenfeltSOSConjecture_witness_normSqPoly_two`,
  `MvPolynomial.exists_hermitianPoly_not_isHermitianSOS`
-/

@[expose] public section

namespace MvPolynomial

/-! ### Section 1: Hermitian sums of squares and rank without linear independence -/

section HermitianSOS

variable {n : ℕ}

/-- A polynomial `P ∈ MvPolynomial (Fin n ⊕ Fin n) ℂ` is a **Hermitian sum of squares (SOS)** if
it is a finite sum `∑ i : Fin p, hermitianSq (h i)` of Hermitian squares of holomorphic
polynomials. -/
def IsHermitianSOS (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) : Prop :=
  ∃ (p : ℕ) (h : Fin p → MvPolynomial (Fin n) ℂ), P = ∑ i, hermitianSq (h i)

/-- Unfolding lemma for `MvPolynomial.IsHermitianSOS`. -/
theorem isHermitianSOS_def (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    IsHermitianSOS P =
      ∃ (p : ℕ) (h : Fin p → MvPolynomial (Fin n) ℂ), P = ∑ i, hermitianSq (h i) := rfl

@[simp, grind =]
theorem isHermitianSOS_iff {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} :
    IsHermitianSOS P ↔
      ∃ (p : ℕ) (h : Fin p → MvPolynomial (Fin n) ℂ), P = ∑ i, hermitianSq (h i) := Iff.rfl

/-- Every Hermitian sum of squares is a Hermitian polynomial. -/
theorem IsHermitianSOS.isHermitianPoly {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsHermitianSOS P) : IsHermitianPoly P := by
  obtain ⟨_, _, rfl⟩ := hP; exact IsHermitianPoly.sum fun i _ ↦ isHermitianPoly_hermitianSq _

/-- Every Hermitian sum of squares has nonnegative real part on `(z, star z)`. -/
theorem IsHermitianSOS.evalConj_re_nonneg {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsHermitianSOS P) (z : Fin n → ℂ) : 0 ≤ (evalConj z P).re := by
  obtain ⟨_, _, rfl⟩ := hP; rw [map_sum, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [evalConj_hermitianSq, Complex.ofReal_re]; exact Complex.normSq_nonneg _

/-- The zero polynomial is a Hermitian sum of squares. -/
theorem isHermitianSOS_zero : IsHermitianSOS (0 : MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
  ⟨0, Fin.elim0, by simp⟩

/-- The constant polynomial `1` is a Hermitian sum of squares. -/
theorem isHermitianSOS_one : IsHermitianSOS (1 : MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
  ⟨1, fun _ ↦ 1, by simp [hermitianSq_def]⟩

/-- Every single Hermitian square is a Hermitian sum of squares. -/
theorem isHermitianSOS_hermitianSq (h : MvPolynomial (Fin n) ℂ) :
    IsHermitianSOS (hermitianSq h) := ⟨1, fun _ ↦ h, by simp⟩

/-- Sums of Hermitian SOS polynomials are Hermitian SOS. -/
theorem IsHermitianSOS.add {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsHermitianSOS P) (hQ : IsHermitianSOS Q) : IsHermitianSOS (P + Q) := by
  obtain ⟨p, f, rfl⟩ := hP; obtain ⟨q, g, rfl⟩ := hQ
  refine ⟨p + q, fun k ↦ Sum.elim f g (finSumFinEquiv.symm k), ?_⟩
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; simp

/-- Products of Hermitian SOS polynomials are Hermitian SOS. -/
theorem IsHermitianSOS.mul {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsHermitianSOS P) (hQ : IsHermitianSOS Q) : IsHermitianSOS (P * Q) := by
  obtain ⟨p, f, rfl⟩ := hP; obtain ⟨q, g, rfl⟩ := hQ
  refine ⟨p * q, fun k ↦ f (finProdFinEquiv.symm k).1 * g (finProdFinEquiv.symm k).2, ?_⟩
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [hermitianSq_mul]

/-- The Hermitian norm-squared polynomial `normSqPoly m` is a Hermitian sum of squares. -/
theorem isHermitianSOS_normSqPoly (m : ℕ) : IsHermitianSOS (normSqPoly m) :=
  ⟨m, X, by simp [normSqPoly_def]⟩

private lemma eval_map_star_sos (w : Fin n → ℂ) (h : MvPolynomial (Fin n) ℂ) :
    eval w (map (starRingEnd ℂ) h) = star (eval (star w) h) := by
  induction h using MvPolynomial.induction_on with
  | C c => simp | add p q hp hq => simp [hp, hq] | mul_X p i hp => simp [hp, star_mul']

/-- For any (not necessarily linearly independent) family `h : Fin p → MvPolynomial (Fin n) ℂ`,
the Hermitian span of `∑ i, hermitianSq (h i)` equals `Submodule.span ℂ (Set.range h)`. -/
theorem hermitianSpan_eq_span_of_sos {p : ℕ} (h : Fin p → MvPolynomial (Fin n) ℂ) :
    hermitianSpan (∑ i, hermitianSq (h i)) = Submodule.span ℂ (Set.range h) := by
  have hle : hermitianSpan (∑ i, hermitianSq (h i)) ≤ Submodule.span ℂ (Set.range h) := by
    rw [hermitianSpan_def, Submodule.span_le]; rintro _ ⟨w, rfl⟩; rw [holoSlice_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_; rw [holoSlice_hermitianSq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine le_antisymm hle ?_; rw [Submodule.span_le]; rintro _ ⟨i₀, rfl⟩; by_contra hi₀
  obtain ⟨φ, hφne, hker⟩ := Submodule.exists_le_ker_of_notMem hi₀
  have hcomb : ∑ i : Fin p, star (φ (h i)) • h i = 0 := by
    refine MvPolynomial.funext fun z ↦ ?_
    have hmem : holoSlice (∑ i, hermitianSq (h i)) (star z) ∈
        hermitianSpan (∑ i, hermitianSq (h i)) := Submodule.subset_span ⟨star z, rfl⟩
    have h0 := congrArg star (LinearMap.mem_ker.mp (hker hmem))
    rw [star_zero, holoSlice_sum, map_sum, star_sum] at h0; rw [map_sum, map_zero]
    convert h0 using 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [holoSlice_hermitianSq, LinearMap.map_smul, smul_eq_mul, star_mul', eval_map_star_sos,
      star_star, star_star, smul_eq_C_mul, map_mul, eval_C, mul_comm]
  have hnorm : ∑ i : Fin p, Complex.normSq (φ (h i)) = 0 := by
    have h1 := congrArg (fun q ↦ (φ q).re) hcomb
    rw [map_sum, map_zero, Complex.zero_re, Complex.re_sum] at h1
    convert h1 using 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact hφne (Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg _).mp hnorm i₀
      (Finset.mem_univ i₀)))

/-- For any SOS representation `P = ∑ i, hermitianSq (h i)` (without assuming linear independence
of `h`), `hermitianRank P = Module.finrank ℂ (Submodule.span ℂ (Set.range h))`. -/
theorem hermitianRank_eq_finrank_span_of_sos {p : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    {h : Fin p → MvPolynomial (Fin n) ℂ} (hP : P = ∑ i, hermitianSq (h i)) :
    hermitianRank P = Module.finrank ℂ (Submodule.span ℂ (Set.range h)) := by
  rw [hermitianRank_def, hP, hermitianSpan_eq_span_of_sos]

/-- In any minimal signed-SOS decomposition of a Hermitian SOS polynomial, the negative index
vanishes (`q = 0`). -/
theorem IsHermitianSOS.neg_index_eq_zero {p q : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hSOS : IsHermitianSOS P) {hPos : Fin p → MvPolynomial (Fin n) ℂ}
    {hNeg : Fin q → MvPolynomial (Fin n) ℂ}
    (hli : LinearIndependent ℂ (Sum.elim hPos hNeg))
    (hP : P = ∑ i, hermitianSq (hPos i) - ∑ j, hermitianSq (hNeg j)) : q = 0 := by
  obtain ⟨m, h, hP_sos⟩ := hSOS; by_contra hq
  let j₀ : Fin q := ⟨0, Nat.pos_of_ne_zero hq⟩
  have hnotmem : hNeg j₀ ∉ Submodule.span ℂ
      (Sum.elim hPos hNeg '' (Set.univ \ {Sum.inr j₀})) := by
    simpa using (linearIndependent_iff_notMem_span.mp hli) (Sum.inr j₀)
  obtain ⟨φ, hφne, hker⟩ := Submodule.exists_le_ker_of_notMem hnotmem
  have hφPos (i : Fin p) : φ (hPos i) = 0 :=
    LinearMap.mem_ker.mp (hker (Submodule.subset_span ⟨Sum.inl i, by simp, rfl⟩))
  have hφNeg {j : Fin q} (hj : j ≠ j₀) : φ (hNeg j) = 0 :=
    LinearMap.mem_ker.mp (hker (Submodule.subset_span ⟨Sum.inr j, by simp [hj], rfl⟩))
  have hpoly : -star (φ (hNeg j₀)) • hNeg j₀ = ∑ k : Fin m, star (φ (h k)) • h k := by
    refine MvPolynomial.funext fun z ↦ ?_
    have hL : φ (holoSlice P (star z)) =
        -(eval (star z) (map (starRingEnd ℂ) (hNeg j₀)) * φ (hNeg j₀)) := by
      rw [hP, holoSlice_sub, holoSlice_sum, holoSlice_sum, map_sub, map_sum, map_sum]
      have h1 : ∑ i : Fin p, φ (holoSlice (hermitianSq (hPos i)) (star z)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [holoSlice_hermitianSq, map_smul, hφPos i, smul_zero]
      have h2 : ∑ j : Fin q, φ (holoSlice (hermitianSq (hNeg j)) (star z)) =
          eval (star z) (map (starRingEnd ℂ) (hNeg j₀)) * φ (hNeg j₀) := by
        rw [Finset.sum_eq_single j₀]
        · rw [holoSlice_hermitianSq, map_smul, smul_eq_mul]
        · intro j _ hj; rw [holoSlice_hermitianSq, map_smul, hφNeg hj, smul_zero]
        · intro hj; exact (hj (Finset.mem_univ j₀)).elim
      rw [h1, h2, zero_sub]
    have hR : φ (holoSlice P (star z)) =
        ∑ k : Fin m, eval (star z) (map (starRingEnd ℂ) (h k)) * φ (h k) := by
      rw [hP_sos, holoSlice_sum, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [holoSlice_hermitianSq, map_smul, smul_eq_mul]
    have hstar := congrArg star (hL.symm.trans hR)
    simp only [star_neg, star_sum, star_mul', eval_map_star_sos, star_star] at hstar
    rw [neg_smul, map_neg, smul_eq_C_mul, map_mul, eval_C, map_sum]
    convert hstar using 1
    · ring
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_C_mul, map_mul, eval_C, mul_comm]
  have hre := congrArg (fun q ↦ (φ q).re) hpoly
  have hLre : (φ (-star (φ (hNeg j₀)) • hNeg j₀)).re = -Complex.normSq (φ (hNeg j₀)) := by
    rw [neg_smul, map_neg, map_smul, smul_eq_mul, Complex.neg_re, mul_comm (star (φ (hNeg j₀))),
      Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hRre : 0 ≤ (φ (∑ k : Fin m, star (φ (h k)) • h k)).re := by
    rw [map_sum, Complex.re_sum]
    exact Finset.sum_nonneg fun k _ ↦ by
      rw [map_smul, smul_eq_mul, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
  have hpos : 0 < Complex.normSq (φ (hNeg j₀)) := Complex.normSq_pos.mpr hφne
  linarith

/-- Every Hermitian SOS polynomial admits a linearly independent SOS representation of length
`hermitianRank P`. -/
theorem IsHermitianSOS.exists_linearIndependent_sos {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hSOS : IsHermitianSOS P) :
    ∃ h : Fin (hermitianRank P) → MvPolynomial (Fin n) ℂ,
      LinearIndependent ℂ h ∧ P = ∑ i, hermitianSq (h i) := by
  obtain ⟨p, q, hPos, hNeg, hli, hdecomp, hrank⟩ :=
    hSOS.isHermitianPoly.exists_signedSOS_decomposition
  have hq : q = 0 := hSOS.neg_index_eq_zero hli hdecomp
  subst hq; simp only [add_zero] at hrank; subst hrank
  exact ⟨hPos, hli.comp Sum.inl Sum.inl_injective, by simpa using hdecomp⟩

end HermitianSOS

/-! ### Section 2: Triangular threshold and Ebenfelt's SOS Conjecture -/

section EbenfeltConjecture

/-- The largest natural number `k ≤ n` satisfying `k * (k + 1) / 2 < n`, governing the rank-gap
intervals in Ebenfelt's SOS Conjecture. -/
def ebenfeltSOSBound (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k ↦ k * (k + 1) / 2 < n) n

/-- Unfolding lemma for `MvPolynomial.ebenfeltSOSBound`. -/
theorem ebenfeltSOSBound_def (n : ℕ) :
    ebenfeltSOSBound n = Nat.findGreatest (fun k ↦ k * (k + 1) / 2 < n) n := rfl

/-- Exact triangular characterization of `ebenfeltSOSBound n` for `1 ≤ n`:
`k₀ * (k₀ + 1) / 2 < n ≤ (k₀ + 1) * (k₀ + 2) / 2`. -/
theorem ebenfeltSOSBound_spec {n : ℕ} (hn : 1 ≤ n) :
    ebenfeltSOSBound n * (ebenfeltSOSBound n + 1) / 2 < n ∧
      n ≤ (ebenfeltSOSBound n + 1) * (ebenfeltSOSBound n + 2) / 2 := by
  refine ⟨Nat.findGreatest_spec (P := fun k ↦ k * (k + 1) / 2 < n) (m := 0) (Nat.zero_le n)
      (by omega), ?_⟩
  by_contra hlt; push Not at hlt
  have hle : ebenfeltSOSBound n + 1 ≤ n := by
    by_contra hgt; push Not at hgt
    have : 2 * n ≤ (ebenfeltSOSBound n + 1) * (ebenfeltSOSBound n + 2) := by nlinarith
    omega
  have hmax := Nat.le_findGreatest (P := fun k ↦ k * (k + 1) / 2 < n) hle hlt
  rw [← ebenfeltSOSBound_def] at hmax; omega

/-- For `n ≥ 2`, `1 ≤ ebenfeltSOSBound n`. -/
theorem ebenfeltSOSBound_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ ebenfeltSOSBound n :=
  Nat.le_findGreatest (P := fun k ↦ k * (k + 1) / 2 < n) (by omega) (by norm_num; omega)

@[simp] theorem ebenfeltSOSBound_two : ebenfeltSOSBound 2 = 1 := by decide

@[simp] theorem ebenfeltSOSBound_three : ebenfeltSOSBound 3 = 1 := by decide

@[simp] theorem ebenfeltSOSBound_four : ebenfeltSOSBound 4 = 2 := by decide

/-- **Ebenfelt's SOS Conjecture** (P. Ebenfelt, *On the HJY gap conjecture in CR geometry vs.
the SOS conjecture for polynomials*, Contemp. Math. 681, 125–135, 2017):
For every `n ≥ 2` and every nonzero Hermitian polynomial `A : MvPolynomial (Fin n ⊕ Fin n) ℂ` such
that `A * normSqPoly n` is a Hermitian sum of squares, letting `k₀ := ebenfeltSOSBound n` and
`R := hermitianRank (A * normSqPoly n)`, either `(k₀ + 1) * n - k₀ * (k₀ + 1) / 2 ≤ R`, or
there exists `k` with `1 ≤ k ≤ k₀` and `k * n - k * (k - 1) / 2 ≤ R ≤ k * n`. -/
def EbenfeltSOSConjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (A : MvPolynomial (Fin n ⊕ Fin n) ℂ),
      IsHermitianPoly A → A ≠ 0 → IsHermitianSOS (A * normSqPoly n) →
      let k₀ := ebenfeltSOSBound n
      let R := hermitianRank (A * normSqPoly n)
      (k₀ + 1) * n - k₀ * (k₀ + 1) / 2 ≤ R ∨
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ k₀ ∧ k * n - k * (k - 1) / 2 ≤ R ∧ R ≤ k * n

/-- Unfolding lemma for `MvPolynomial.EbenfeltSOSConjecture`. -/
theorem ebenfeltSOSConjecture_def :
    EbenfeltSOSConjecture =
      ∀ (n : ℕ), 2 ≤ n →
        ∀ (A : MvPolynomial (Fin n ⊕ Fin n) ℂ),
          IsHermitianPoly A → A ≠ 0 → IsHermitianSOS (A * normSqPoly n) →
          let k₀ := ebenfeltSOSBound n
          let R := hermitianRank (A * normSqPoly n)
          (k₀ + 1) * n - k₀ * (k₀ + 1) / 2 ≤ R ∨
            ∃ k : ℕ, 1 ≤ k ∧ k ≤ k₀ ∧ k * n - k * (k - 1) / 2 ≤ R ∧ R ≤ k * n := rfl

theorem ebenfeltSOSConjecture_iff :
    EbenfeltSOSConjecture ↔
      ∀ (n : ℕ), 2 ≤ n →
        ∀ (A : MvPolynomial (Fin n ⊕ Fin n) ℂ),
          IsHermitianPoly A → A ≠ 0 → IsHermitianSOS (A * normSqPoly n) →
          let k₀ := ebenfeltSOSBound n
          let R := hermitianRank (A * normSqPoly n)
          (k₀ + 1) * n - k₀ * (k₀ + 1) / 2 ≤ R ∨
            ∃ k : ℕ, 1 ≤ k ∧ k ≤ k₀ ∧ k * n - k * (k - 1) / 2 ≤ R ∧ R ≤ k * n := Iff.rfl

/-- Nontrivial witness for `EbenfeltSOSConjecture`: for every `n ≥ 2`, `A = 1` satisfies all
hypotheses and gives `hermitianRank (1 * normSqPoly n) = n`, landing in the `k = 1` interval. -/
theorem ebenfeltSOSConjecture_witness_one {n : ℕ} (hn : 2 ≤ n) :
    let A : MvPolynomial (Fin n ⊕ Fin n) ℂ := 1
    let k₀ := ebenfeltSOSBound n
    let R := hermitianRank (A * normSqPoly n)
    IsHermitianPoly A ∧ A ≠ 0 ∧ IsHermitianSOS (A * normSqPoly n) ∧ R = n ∧
      ((k₀ + 1) * n - k₀ * (k₀ + 1) / 2 ≤ R ∨
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ k₀ ∧ k * n - k * (k - 1) / 2 ≤ R ∧ R ≤ k * n) := by
  dsimp only; rw [one_mul]
  exact ⟨isHermitianPoly_one, one_ne_zero, isHermitianSOS_normSqPoly n,
    hermitianRank_normSqPoly n, Or.inr ⟨1, le_rfl, ebenfeltSOSBound_pos_of_two_le hn,
      by rw [hermitianRank_normSqPoly]; simp, by rw [hermitianRank_normSqPoly]; simp⟩⟩

/-- Higher-rank witness for `EbenfeltSOSConjecture` in dimension `n = 2`: `A = normSqPoly 2` is
nonzero Hermitian, `A * normSqPoly 2` is SOS of rank `3`, satisfying the upper threshold `3 ≤ 3`. -/
theorem ebenfeltSOSConjecture_witness_normSqPoly_two :
    let A : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ := normSqPoly 2
    let k₀ := ebenfeltSOSBound 2
    let R := hermitianRank (A * normSqPoly 2)
    IsHermitianPoly A ∧ A ≠ 0 ∧ IsHermitianSOS (A * normSqPoly 2) ∧ R = 3 ∧
      (k₀ + 1) * 2 - k₀ * (k₀ + 1) / 2 ≤ R := by
  dsimp only
  have hA_sos : IsHermitianSOS (normSqPoly 2) := isHermitianSOS_normSqPoly 2
  let h : Fin 3 → MvPolynomial (Fin 2) ℂ := fun i ↦
    match i with
    | ⟨0, _⟩ => X 0 ^ 2
    | ⟨1, _⟩ => C (Real.sqrt 2 : ℂ) * X 0 * X 1
    | ⟨2, _⟩ => X 1 ^ 2
  have hprod : normSqPoly 2 * normSqPoly 2 = ∑ i : Fin 3, hermitianSq (h i) := by
    refine eq_of_forall_evalConj_eq fun z ↦ ?_
    rw [map_mul, evalConj_normSqPoly, map_sum, Fin.sum_univ_two, Fin.sum_univ_three]
    change _ = evalConj z (hermitianSq (X 0 ^ 2)) +
      evalConj z (hermitianSq (C (Real.sqrt 2 : ℂ) * X 0 * X 1)) +
      evalConj z (hermitianSq (X 1 ^ 2))
    simp only [evalConj_hermitianSq, map_pow, map_mul, eval_C, eval_X,
      Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; ring
  have hli : LinearIndependent ℂ h := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hev (z : Fin 2 → ℂ) :
        c 0 * z 0 ^ 2 + c 1 * ((Real.sqrt 2 : ℂ) * z 0 * z 1) + c 2 * z 1 ^ 2 = 0 := by
      have h0 := congrArg (eval z) hc
      rw [Fin.sum_univ_three, map_add, map_add, map_zero] at h0
      simpa only [h, smul_eq_C_mul, map_mul, map_pow, eval_C, eval_X] using h0
    have h0 : c 0 = 0 := by simpa using hev ![1, 0]
    have h2 : c 2 = 0 := by simpa using hev ![0, 1]
    have h1 : c 1 * (Real.sqrt 2 : ℂ) = 0 := by simpa [h0, h2] using hev ![1, 1]
    have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    fin_cases i
    · exact h0
    · exact (mul_eq_zero.mp h1).resolve_right hsqrt_ne
    · exact h2
  have hrank : hermitianRank (normSqPoly 2 * normSqPoly 2) = 3 := by
    rw [hermitianRank_eq_finrank_span_of_sos hprod, finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨hA_sos.isHermitianPoly, normSqPoly_ne_zero, hA_sos.mul hA_sos, hrank,
    by rw [hrank, ebenfeltSOSBound_two]⟩

/-- Negative witness separating Hermitian polynomials from Hermitian SOS polynomials:
`P = |z₀|² - |z₁|²` is nonzero, Hermitian, and not a Hermitian sum of squares. -/
theorem exists_hermitianPoly_not_isHermitianSOS :
    ∃ P : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ,
      IsHermitianPoly P ∧ P ≠ 0 ∧ ¬ IsHermitianSOS P := by
  let P := hermitianFormPoly (LinearMap.indefiniteHermitianForm 1 1 0)
  refine ⟨P, isHermitianPoly_hermitianFormPoly (LinearMap.isSymm_indefiniteHermitianForm 1 1 0),
    hermitianFormPoly_indefiniteHermitianForm_ne_zero (by omega), fun hSOS ↦ ?_⟩
  have hnn := hSOS.evalConj_re_nonneg ![0, 1]
  rw [evalConj_hermitianFormPoly, LinearMap.indefiniteHermitianForm_apply, Fin.sum_univ_two] at hnn
  norm_num at hnn

end EbenfeltConjecture

end MvPolynomial
