/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.FactorDisintegration

/-!
# Fiber Hilbert Spaces via Gram-Schmidt Orthonormalization

This module constructs Gram-Schmidt embeddings of positive semidefinite kernels into `ℓ²(ℕ)`,
bundles a countable skeleton (`CountableSkeleton`) of central projections, a SOT-dense
`ℚ[i]`-*-subalgebra, and a dense vector sequence for a von Neumann algebra `N` on a separable
Hilbert space, proves that the fiber inner-product kernel `fiberKernel` satisfies pointwise
algebraic, positivity, and boundedness properties almost everywhere (`ae_goodFiber`), and defines
the closed fiber Hilbert subspaces `fiberSubspace` in `ℓ²(ℕ)` over `(CantorSpace, skMeasure sk)`.
-/

@[expose] public section

open scoped CompactlySupported ENNReal InnerProductSpace Topology
open Filter MeasureTheory TopologicalSpace

namespace VonNeumannAlgebra

section GramSchmidt

/-- Sesquilinear form on finitely supported `ℕ →₀ ℂ` induced by a
kernel `G : ℕ → ℕ → ℂ`. -/
noncomputable def gramForm (G : ℕ → ℕ → ℂ) (f g : ℕ →₀ ℂ) : ℂ :=
  ∑ i ∈ f.support, ∑ j ∈ g.support, star (f i) * g j * G i j
theorem gramForm_def (G : ℕ → ℕ → ℂ) (f g : ℕ →₀ ℂ) :
    gramForm G f g = ∑ i ∈ f.support, ∑ j ∈ g.support, star (f i) * g j * G i j := rfl

@[simp] lemma gramForm_single (G : ℕ → ℕ → ℂ) (m n : ℕ) :
    gramForm G (Finsupp.single m 1) (Finsupp.single n 1) = G m n := by
  classical
  simp [gramForm]

lemma gramForm_eq_sum_range (G : ℕ → ℕ → ℂ) (f g : ℕ →₀ ℂ) {N : ℕ}
    (hf : ∀ i ∈ f.support, i < N) (hg : ∀ j ∈ g.support, j < N) :
    gramForm G f g =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, star (f i) * g j * G i j := by
  dsimp only [gramForm]
  have hf_sub : f.support ⊆ Finset.range N := fun i hi ↦ Finset.mem_range.mpr (hf i hi)
  have hg_sub : g.support ⊆ Finset.range N := fun j hj ↦ Finset.mem_range.mpr (hg j hj)
  rw [← Finset.sum_subset hf_sub (fun i _ hi ↦ by
    have hfi : f i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [hfi])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_subset hg_sub (fun j _ hj ↦ by
    have hgj : g j = 0 := Finsupp.notMem_support_iff.mp hj
    simp [hgj])]

lemma gramForm_add_right (G : ℕ → ℕ → ℂ) (f g₁ g₂ : ℕ →₀ ℂ) :
    gramForm G f (g₁ + g₂) = gramForm G f g₁ + gramForm G f g₂ := by
  classical
  let N := max (f.support.sup (· + 1)) (max (g₁.support.sup (· + 1)) (g₂.support.sup (· + 1)))
  have hf : ∀ i ∈ f.support, i < N := fun i hi ↦ lt_of_lt_of_le (Nat.lt_succ_self i)
      ((Finset.le_sup (f := (· + 1)) hi).trans (le_max_left _ _))
  have hg1 : ∀ j ∈ g₁.support, j < N := fun j hj ↦ lt_of_lt_of_le (Nat.lt_succ_self j)
      ((Finset.le_sup (f := (· + 1)) hj).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hg2 : ∀ j ∈ g₂.support, j < N := fun j hj ↦ lt_of_lt_of_le (Nat.lt_succ_self j)
      ((Finset.le_sup (f := (· + 1)) hj).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hg12 : ∀ j ∈ (g₁ + g₂).support, j < N := fun j hj ↦ by
    rcases Finset.mem_union.mp (Finsupp.support_add hj) with h | h
    · exact hg1 j h
    · exact hg2 j h
  rw [gramForm_eq_sum_range G f (g₁ + g₂) hf hg12, gramForm_eq_sum_range G f g₁ hf hg1,
    gramForm_eq_sum_range G f g₂ hf hg2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finsupp.coe_add, Pi.add_apply]
  ring

lemma gramForm_smul_right (G : ℕ → ℕ → ℂ) (c : ℂ) (f g : ℕ →₀ ℂ) :
    gramForm G f (c • g) = c * gramForm G f g := by
  classical
  let N := max (f.support.sup (· + 1)) (g.support.sup (· + 1))
  have hf : ∀ i ∈ f.support, i < N := fun i hi ↦ lt_of_lt_of_le (Nat.lt_succ_self i)
      ((Finset.le_sup (f := (· + 1)) hi).trans (le_max_left _ _))
  have hg : ∀ j ∈ g.support, j < N := fun j hj ↦ lt_of_lt_of_le (Nat.lt_succ_self j)
      ((Finset.le_sup (f := (· + 1)) hj).trans (le_max_right _ _))
  have hcg : ∀ j ∈ (c • g).support, j < N := fun j hj ↦ hg j (Finsupp.support_smul hj)
  rw [gramForm_eq_sum_range G f (c • g) hf hcg, gramForm_eq_sum_range G f g hf hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma gramForm_conj (G : ℕ → ℕ → ℂ) (hconj : ∀ m n, G m n = star (G n m))
    (f g : ℕ →₀ ℂ) : gramForm G f g = star (gramForm G g f) := by
  dsimp only [gramForm]
  rw [star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_mul, star_mul, star_star, hconj i j, star_star]
  ring

lemma gramForm_add_left (G : ℕ → ℕ → ℂ) (hconj : ∀ m n, G m n = star (G n m))
    (f₁ f₂ g : ℕ →₀ ℂ) :
    gramForm G (f₁ + f₂) g = gramForm G f₁ g + gramForm G f₂ g := by
  rw [gramForm_conj G hconj, gramForm_add_right, star_add, ← gramForm_conj G hconj,
    ← gramForm_conj G hconj]

lemma gramForm_smul_left (G : ℕ → ℕ → ℂ) (hconj : ∀ m n, G m n = star (G n m))
    (c : ℂ) (f g : ℕ →₀ ℂ) : gramForm G (c • f) g = star c * gramForm G f g := by
  rw [gramForm_conj G hconj, gramForm_smul_right, star_mul', ← gramForm_conj G hconj]

lemma gramForm_sub_right (G : ℕ → ℕ → ℂ) (f g₁ g₂ : ℕ →₀ ℂ) :
    gramForm G f (g₁ - g₂) = gramForm G f g₁ - gramForm G f g₂ := by
  rw [sub_eq_add_neg, gramForm_add_right, ← neg_one_smul ℂ g₂, gramForm_smul_right]
  ring

lemma gramForm_sub_left (G : ℕ → ℕ → ℂ) (hconj : ∀ m n, G m n = star (G n m))
    (f₁ f₂ g : ℕ →₀ ℂ) :
    gramForm G (f₁ - f₂) g = gramForm G f₁ g - gramForm G f₂ g := by
  rw [sub_eq_add_neg, gramForm_add_left G hconj, ← neg_one_smul ℂ f₂, gramForm_smul_left G hconj]
  simp [sub_eq_add_neg]

lemma gramForm_sum_right {ι : Type*} (s : Finset ι) (G : ℕ → ℕ → ℂ)
    (f : ℕ →₀ ℂ) (g : ι → ℕ →₀ ℂ) :
    gramForm G f (∑ k ∈ s, g k) = ∑ k ∈ s, gramForm G f (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gramForm]
  | @insert a s has ih =>
      rw [Finset.sum_insert has, gramForm_add_right, ih, Finset.sum_insert has]

lemma gramForm_sum_left {ι : Type*} (s : Finset ι) (G : ℕ → ℕ → ℂ)
    (hconj : ∀ m n, G m n = star (G n m)) (f : ι → ℕ →₀ ℂ) (g : ℕ →₀ ℂ) :
    gramForm G (∑ k ∈ s, f k) g = ∑ k ∈ s, gramForm G (f k) g := by
  rw [gramForm_conj G hconj, gramForm_sum_right, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← gramForm_conj G hconj]

lemma gramForm_self_im_zero (G : ℕ → ℕ → ℂ) (hconj : ∀ m n, G m n = star (G n m))
    (f : ℕ →₀ ℂ) : (gramForm G f f).im = 0 := by
  have h := gramForm_conj G hconj f f
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma gramForm_cauchy_schwarz (G : ℕ → ℕ → ℂ) (hconj : ∀ m n, G m n = star (G n m))
    (hpsd : ∀ f : ℕ →₀ ℂ, 0 ≤ (gramForm G f f).re) (f g : ℕ →₀ ℂ) :
    ‖gramForm G f g‖ ^ 2 ≤ (gramForm G f f).re * (gramForm G g g).re := by
  let a := (gramForm G f f).re
  let b := (gramForm G g g).re
  have ha : 0 ≤ a := hpsd f
  have hb : 0 ≤ b := hpsd g
  have hquad : ∀ t : ℂ, 0 ≤ ‖t‖ ^ 2 * a + 2 * (star t * gramForm G f g).re + b := fun t ↦ by
    have hp := hpsd (t • f + g)
    rw [gramForm_add_right, gramForm_add_left G hconj, gramForm_add_left G hconj,
      gramForm_smul_left G hconj, gramForm_smul_right, gramForm_smul_left G hconj,
      gramForm_smul_right] at hp
    have hff : gramForm G f f = (a : ℂ) := Complex.ext rfl (gramForm_self_im_zero G hconj f)
    have hgg : gramForm G g g = (b : ℂ) := Complex.ext rfl (gramForm_self_im_zero G hconj g)
    have hgf : gramForm G g f = star (gramForm G f g) := gramForm_conj G hconj g f
    rw [hff, hgg, hgf] at hp
    have h1 : (star t * (t * (a : ℂ))).re = ‖t‖ ^ 2 * a := by
      have hcc : star t * t = ((‖t‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
        push_cast; rfl
      rw [← mul_assoc, hcc, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2 : (star t * gramForm G f g + t * star (gramForm G f g)).re =
        2 * (star t * gramForm G f g).re := by
      have hc : t * star (gramForm G f g) = star (star t * gramForm G f g) := by
        simp [mul_comm]
      rw [hc, Complex.add_re]
      simp only [Complex.star_def, Complex.conj_re]
      ring
    have hp' : (star t * (t * (a : ℂ))).re +
        (star t * gramForm G f g + t * star (gramForm G f g)).re + (b : ℂ).re =
        (star t * (t * (a : ℂ)) + t * star (gramForm G f g) +
          (star t * gramForm G f g + (b : ℂ))).re := by
      simp only [Complex.add_re]; ring
    rw [← hp', h1, h2, Complex.ofReal_re] at hp
    exact hp
  by_cases ha0 : a = 0
  · have hz0 : gramForm G f g = 0 := by
      by_contra hzne
      have hzn : 0 < ‖gramForm G f g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzne)
      obtain ⟨N, hN⟩ := exists_nat_gt (b / (2 * ‖gramForm G f g‖ ^ 2))
      have hq := hquad (-(N : ℂ) * gramForm G f g)
      rw [ha0, mul_zero, zero_add] at hq
      have hre : (star (-(N : ℂ) * gramForm G f g) * gramForm G f g).re =
          -(N : ℝ) * ‖gramForm G f g‖ ^ 2 := by
        have h1 : star (-(N : ℂ) * gramForm G f g) = -(N : ℂ) * star (gramForm G f g) := by
          simp
        rw [h1, mul_assoc]
        have hzz :
            star (gramForm G f g) * gramForm G f g = ((‖gramForm G f g‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul']
          push_cast; rfl
        rw [hzz, show (-(N : ℂ) * ((‖gramForm G f g‖ ^ 2 : ℝ) : ℂ)) =
            ((-(N : ℝ) * ‖gramForm G f g‖ ^ 2 : ℝ) : ℂ) by push_cast; ring]
        rw [Complex.ofReal_re]
      rw [hre] at hq
      have hlt : b < 2 * (N : ℝ) * ‖gramForm G f g‖ ^ 2 := by
        have := (div_lt_iff₀ (by positivity : 0 < 2 * ‖gramForm G f g‖ ^ 2)).mp hN
        linarith
      linarith
    change ‖gramForm G f g‖ ^ 2 ≤ a * b
    simp [hz0, ha0]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hq := hquad (-(1 / (a : ℂ)) * gramForm G f g)
    have hn1 : ‖-(1 / (a : ℂ)) * gramForm G f g‖ ^ 2 * a = ‖gramForm G f g‖ ^ 2 / a := by
      rw [norm_mul, norm_neg, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha]
      field_simp [ha_pos.ne']
    have hn2 : (star (-(1 / (a : ℂ)) * gramForm G f g) * gramForm G f g).re =
        -(‖gramForm G f g‖ ^ 2 / a) := by
      have hc : star (-(1 / (a : ℂ))) = -(1 / (a : ℂ)) := by simp
      have hzz :
          star (gramForm G f g) * gramForm G f g = ((‖gramForm G f g‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
        push_cast; rfl
      rw [star_mul, hc, mul_right_comm, hzz,
        show ((‖gramForm G f g‖ ^ 2 : ℝ) : ℂ) * -(1 / (a : ℂ)) =
          ((-(‖gramForm G f g‖ ^ 2 / a) : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.ofReal_re]
    rw [hn1, hn2] at hq
    have hle : ‖gramForm G f g‖ ^ 2 / a ≤ b := by linarith
    exact mul_comm b a ▸ (div_le_iff₀ ha_pos).mp hle

/-- Inductive Gram-Schmidt orthonormal basis vectors in `ℕ →₀ ℂ` relative to `gramForm G`.
-/
noncomputable def gramBasis (G : ℕ → ℕ → ℂ) (n : ℕ) : ℕ →₀ ℂ := let rem := Finsupp.single n 1 -
    ∑ k ∈ (Finset.range n).attach,
      (gramForm G (gramBasis G k.1) (Finsupp.single n 1)) • gramBasis G k.1
  let nrm := Real.sqrt (max 0 (gramForm G rem rem).re)
  if nrm = 0 then 0 else ((nrm⁻¹ : ℝ) : ℂ) • rem
decreasing_by exact Finset.mem_range.mp k.2

/-- Residual vector at step `n` before normalization in `gramBasis`. -/
noncomputable def gramRem (G : ℕ → ℕ → ℂ) (n : ℕ) : ℕ →₀ ℂ := Finsupp.single n 1 -
    ∑ k ∈ Finset.range n, (gramForm G (gramBasis G k) (Finsupp.single n 1)) • gramBasis G k
theorem gramRem_def (G : ℕ → ℕ → ℂ) (n : ℕ) : gramRem G n = Finsupp.single n 1 -
    ∑ k ∈ Finset.range n, (gramForm G (gramBasis G k) (Finsupp.single n 1)) • gramBasis G k := rfl

/-- Residual norm at step `n` in `gramBasis`. -/
noncomputable def gramNorm (G : ℕ → ℕ → ℂ) (n : ℕ) : ℝ :=
  Real.sqrt (max 0 (gramForm G (gramRem G n) (gramRem G n)).re)
theorem gramNorm_def (G : ℕ → ℕ → ℂ) (n : ℕ) :
    gramNorm G n = Real.sqrt (max 0 (gramForm G (gramRem G n) (gramRem G n)).re) := rfl

lemma gramBasis_eq (G : ℕ → ℕ → ℂ) (n : ℕ) :
    gramBasis G n =
      if gramNorm G n = 0 then 0 else (( (gramNorm G n)⁻¹ : ℝ) : ℂ) • gramRem G n := by
  conv_lhs => unfold gramBasis
  have hsum : (∑ k ∈ (Finset.range n).attach,
      (gramForm G (gramBasis G k.1) (Finsupp.single n 1)) • gramBasis G k.1) =
      ∑ k ∈ Finset.range n, (gramForm G (gramBasis G k) (Finsupp.single n 1)) • gramBasis G k :=
    Finset.sum_attach (Finset.range n)
      (fun k ↦ (gramForm G (gramBasis G k) (Finsupp.single n 1)) • gramBasis G k)
  dsimp only [gramNorm, gramRem]
  rw [hsum]
  split_ifs with h <;> simp [h]

lemma gramBasis_orth (G : ℕ → ℕ → ℂ) (hconj : ∀ m n, G m n = star (G n m)) :
    ∀ {m n : ℕ}, gramForm G (gramBasis G m) (gramBasis G n) =
        if m = n ∧ gramNorm G n ≠ 0 then 1 else 0 := by
  have hmain : ∀ N : ℕ, ∀ m ≤ N, ∀ n ≤ N, gramForm G (gramBasis G m) (gramBasis G n) =
        if m = n ∧ gramNorm G n ≠ 0 then 1 else 0 := by
    intro N
    induction N with
    | zero =>
        intro m hm n hn
        obtain rfl : m = 0 := Nat.le_zero.mp hm
        obtain rfl : n = 0 := Nat.le_zero.mp hn
        rw [gramBasis_eq G 0]
        by_cases h0 : gramNorm G 0 = 0
        · simp [h0, gramForm]
        · have hre_pos : 0 < (gramForm G (gramRem G 0) (gramRem G 0)).re := by
            by_contra hle
            push Not at hle
            have : gramNorm G 0 = 0 := by
              dsimp only [gramNorm]
              rw [max_eq_left hle, Real.sqrt_zero]
            exact h0 this
          have hnorm_sq : (gramNorm G 0) ^ 2 = (gramForm G (gramRem G 0) (gramRem G 0)).re := by
            dsimp only [gramNorm]
            rw [max_eq_right hre_pos.le, Real.sq_sqrt hre_pos.le]
          have hform : gramForm G (gramRem G 0) (gramRem G 0) =
              ((gramForm G (gramRem G 0) (gramRem G 0)).re : ℂ) :=
            Complex.ext rfl (gramForm_self_im_zero G hconj _)
          simp only [h0, ↓reduceIte, and_self, ne_eq, not_false_eq_true]
          rw [gramForm_smul_left G hconj, gramForm_smul_right, hform]
          simp only [Complex.star_def, Complex.conj_ofReal]
          norm_cast
          rw [← hnorm_sq]
          field_simp [h0]
    | succ N ih =>
        have hlt_orth : ∀ k < N + 1,
            gramForm G (gramBasis G k) (gramRem G (N + 1)) = 0 := fun k hk ↦ by
          dsimp only [gramRem]
          rw [gramForm_sub_right, gramForm_sum_right]
          have hsum : ∑ j ∈ Finset.range (N + 1), gramForm G (gramBasis G k)
                (gramForm G (gramBasis G j) (Finsupp.single (N + 1) 1) • gramBasis G j) =
              gramForm G (gramBasis G k) (Finsupp.single (N + 1) 1) := by
            have hterm : ∀ j ∈ Finset.range (N + 1), gramForm G (gramBasis G k)
                  (gramForm G (gramBasis G j) (Finsupp.single (N + 1) 1) • gramBasis G j) =
                if j = k then gramForm G (gramBasis G k) (Finsupp.single (N + 1) 1) else 0 := by
              intro j hj
              rw [gramForm_smul_right, ih k (Nat.lt_succ_iff.mp hk) j
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
              by_cases hjk : j = k
              · subst hjk
                by_cases hnj : gramNorm G j = 0
                · simp [hnj, gramBasis_eq, gramForm]
                · simp [hnj]
              · simp [hjk, Ne.symm hjk]
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
            simp [Finset.mem_range.mpr hk]
          rw [hsum, sub_self]
        intro m hm n hn
        rcases eq_or_lt_of_le hm with rfl | hm' <;> rcases eq_or_lt_of_le hn with rfl | hn'
        · rw [gramBasis_eq G (N + 1)]
          by_cases h0 : gramNorm G (N + 1) = 0
          · simp [h0, gramForm]
          · have hre_pos : 0 < (gramForm G (gramRem G (N + 1)) (gramRem G (N + 1))).re := by
              by_contra hle
              push Not at hle
              have : gramNorm G (N + 1) = 0 := by
                dsimp only [gramNorm]
                rw [max_eq_left hle, Real.sqrt_zero]
              exact h0 this
            have hnorm_sq : (gramNorm G (N + 1)) ^ 2 =
                (gramForm G (gramRem G (N + 1)) (gramRem G (N + 1))).re := by
              dsimp only [gramNorm]
              rw [max_eq_right hre_pos.le, Real.sq_sqrt hre_pos.le]
            have hform : gramForm G (gramRem G (N + 1)) (gramRem G (N + 1)) =
                ((gramForm G (gramRem G (N + 1)) (gramRem G (N + 1))).re : ℂ) :=
              Complex.ext rfl (gramForm_self_im_zero G hconj _)
            simp only [h0, ↓reduceIte, and_self, ne_eq, not_false_eq_true]
            rw [gramForm_smul_left G hconj, gramForm_smul_right, hform]
            simp only [Complex.star_def, Complex.conj_ofReal]
            norm_cast
            rw [← hnorm_sq]
            field_simp [h0]
        · have hne : N + 1 ≠ n := by omega
          have hfalse : ¬ (N + 1 = n ∧ gramNorm G n ≠ 0) := fun h ↦ hne h.1
          simp only [hfalse, ↓reduceIte]
          rw [gramBasis_eq G (N + 1)]
          by_cases h0 : gramNorm G (N + 1) = 0
          · simp [h0, gramForm]
          · simp only [h0, ↓reduceIte]
            rw [gramForm_smul_left G hconj, gramForm_conj G hconj (gramRem G (N + 1)),
              hlt_orth n (Nat.lt_succ_iff.mpr (Nat.lt_succ_iff.mp hn')), star_zero, mul_zero]
        · have hne : m ≠ N + 1 := by omega
          have hfalse : ¬ (m = N + 1 ∧ gramNorm G (N + 1) ≠ 0) := fun h ↦ hne h.1
          simp only [hfalse, ↓reduceIte]
          rw [gramBasis_eq G (N + 1)]
          by_cases h0 : gramNorm G (N + 1) = 0
          · simp [h0, gramForm]
          · simp only [h0, ↓reduceIte]
            rw [gramForm_smul_right, hlt_orth m (Nat.lt_succ_iff.mpr (Nat.lt_succ_iff.mp hm')),
              mul_zero]
        · exact ih m (Nat.lt_succ_iff.mp hm') n (Nat.lt_succ_iff.mp hn')
  exact fun {m n} ↦ hmain (max m n) m (le_max_left m n) n (le_max_right m n)

/-- Coordinate vector in `ℓ²(ℕ)` produced by Gram-Schmidt orthonormalization of `G`. -/
noncomputable def gramSchmidtSeq (G : ℕ → ℕ → ℂ) (n : ℕ) : ℕ → ℂ :=
  fun k ↦ if k < n then gramForm G (gramBasis G k) (Finsupp.single n 1)
    else if k = n then (gramNorm G n : ℂ) else 0
theorem gramSchmidtSeq_def (G : ℕ → ℕ → ℂ) (n : ℕ) : gramSchmidtSeq G n = fun k ↦
    if k < n then gramForm G (gramBasis G k) (Finsupp.single n 1)
    else if k = n then (gramNorm G n : ℂ) else 0 := rfl

lemma gramSchmidtSeq_mem_ell2 (G : ℕ → ℕ → ℂ) (n : ℕ) :
    Memℓp (gramSchmidtSeq G n) 2 := by
  refine (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr ?_
  refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have h1 : ¬ k < n := by omega
  have h2 : k ≠ n := by omega
  have hz : gramSchmidtSeq G n k = 0 := by simp [gramSchmidtSeq, h1, h2]
  simp [hz]

/-- Vector in `lp (fun _ : ℕ ↦ ℂ) 2` representing the `n`-th generator under `gramForm G`. -/
noncomputable def gramSchmidtVec (G : ℕ → ℕ → ℂ) (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨gramSchmidtSeq G n, gramSchmidtSeq_mem_ell2 G n⟩

lemma inner_gramSchmidtVec (G : ℕ → ℕ → ℂ) (hconj : ∀ m n, G m n = star (G n m))
    (hpsd : ∀ f : ℕ →₀ ℂ, 0 ≤ (gramForm G f f).re) (m n : ℕ) :
    ⟪gramSchmidtVec G m, gramSchmidtVec G n⟫_ℂ = G m n := by
  have hrem_zero : ∀ a b : ℕ, gramNorm G a = 0 →
      gramForm G (gramRem G a) (Finsupp.single b 1) = 0 := fun a b ha ↦ by
    have hre0 : (gramForm G (gramRem G a) (gramRem G a)).re = 0 := by
      have hp := hpsd (gramRem G a)
      by_contra hne
      have hpos : 0 < (gramForm G (gramRem G a) (gramRem G a)).re :=
        lt_of_le_of_ne hp (Ne.symm hne)
      have hn : 0 < gramNorm G a := by
        dsimp only [gramNorm]
        rw [max_eq_right hpos.le]
        exact Real.sqrt_pos.mpr hpos
      linarith
    have hcs := gramForm_cauchy_schwarz G hconj hpsd (gramRem G a) (Finsupp.single b 1)
    rw [hre0, zero_mul] at hcs
    have hsq0 : ‖gramForm G (gramRem G a) (Finsupp.single b 1)‖ = 0 := by
      nlinarith [sq_nonneg ‖gramForm G (gramRem G a) (Finsupp.single b 1)‖]
    exact norm_eq_zero.mp hsq0
  have hdecomp : ∀ (a b : ℕ), gramForm G (Finsupp.single a 1) (Finsupp.single b 1) =
        ∑ k ∈ Finset.range (a + 1), star (gramSchmidtSeq G a k) *
            gramForm G (gramBasis G k) (Finsupp.single b 1) := fun a b ↦ by
    have hsingle : Finsupp.single a (1 : ℂ) =
        gramRem G a +
          ∑ k ∈ Finset.range a,
            (gramForm G (gramBasis G k) (Finsupp.single a 1)) • gramBasis G k := by
      dsimp only [gramRem]; abel
    conv_lhs => rw [hsingle]
    rw [gramForm_add_left G hconj, gramForm_sum_left _ G hconj]
    have hhead : gramForm G (gramRem G a) (Finsupp.single b 1) =
        star (gramSchmidtSeq G a a) * gramForm G (gramBasis G a) (Finsupp.single b 1) := by
      dsimp only [gramSchmidtSeq]
      simp only [lt_self_iff_false, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      rw [gramBasis_eq G a]
      by_cases ha0 : gramNorm G a = 0
      · simp [ha0, hrem_zero a b ha0]
      · simp only [ha0, ↓reduceIte]
        rw [gramForm_smul_left G hconj]
        have hcr :
            star (((gramNorm G a)⁻¹ : ℝ) : ℂ) =
              (((gramNorm G a)⁻¹ : ℝ) : ℂ) := by simp
        rw [hcr, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha0, Complex.ofReal_one,
          one_mul]
    have htail : ∑ k ∈ Finset.range a,
        gramForm G (gramForm G (gramBasis G k) (Finsupp.single a 1) • gramBasis G k)
          (Finsupp.single b 1) =
        ∑ k ∈ Finset.range a,
          star (gramSchmidtSeq G a k) * gramForm G (gramBasis G k) (Finsupp.single b 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [gramForm_smul_left G hconj]
      simp [gramSchmidtSeq, Finset.mem_range.mp hk]
    rw [hhead, htail, Finset.sum_range_succ, add_comm]
  have hcoeff : ∀ k b : ℕ, k ≤ b →
      gramForm G (gramBasis G k) (Finsupp.single b 1) = gramSchmidtSeq G b k := fun k b hkb ↦ by
    dsimp only [gramSchmidtSeq]
    rcases lt_or_eq_of_le hkb with hk | rfl
    · simp [hk]
    · simp only [lt_self_iff_false, ↓reduceIte]
      rw [gramBasis_eq G k]
      by_cases hk0 : gramNorm G k = 0
      · simp [hk0, gramForm]
      · simp only [hk0, ↓reduceIte]
        have hsingle : Finsupp.single k (1 : ℂ) =
            gramRem G k +
              ∑ j ∈ Finset.range k,
                (gramForm G (gramBasis G j) (Finsupp.single k 1)) • gramBasis G j := by
          dsimp only [gramRem]; abel
        rw [gramForm_smul_left G hconj]
        have hcr :
            star (((gramNorm G k)⁻¹ : ℝ) : ℂ) =
              (((gramNorm G k)⁻¹ : ℝ) : ℂ) := by simp
        rw [hcr]
        have hsum_zero : gramForm G (gramRem G k) (Finsupp.single k 1) =
            gramForm G (gramRem G k) (gramRem G k) := by
          conv_rhs => rhs; rw [gramRem]
          rw [gramForm_sub_right, gramForm_sum_right]
          have hs0 : ∑ j ∈ Finset.range k, gramForm G (gramRem G k)
                (gramForm G (gramBasis G j) (Finsupp.single k 1) • gramBasis G j) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [gramForm_smul_right]
            have hrem_orth : gramForm G (gramRem G k) (gramBasis G j) = 0 := by
              rw [gramForm_conj G hconj, gramRem, gramForm_sub_right, gramForm_sum_right]
              have hs1 : ∑ l ∈ Finset.range k, gramForm G (gramBasis G j)
                    (gramForm G (gramBasis G l) (Finsupp.single k 1) • gramBasis G l) =
                  gramForm G (gramBasis G j) (Finsupp.single k 1) := by
                have hterm : ∀ l ∈ Finset.range k, gramForm G (gramBasis G j)
                      (gramForm G (gramBasis G l) (Finsupp.single k 1) • gramBasis G l) =
                    if l = j then gramForm G (gramBasis G j) (Finsupp.single k 1) else 0 := by
                  intro l _
                  rw [gramForm_smul_right, gramBasis_orth G hconj]
                  by_cases hlj : l = j
                  · subst hlj
                    by_cases hnl : gramNorm G l = 0
                    · simp [hnl, gramBasis_eq, gramForm]
                    · simp [hnl]
                  · simp [hlj, Ne.symm hlj]
                rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
                simp [hj]
              rw [hs1, sub_self, star_zero]
            rw [hrem_orth, mul_zero]
          rw [hs0, sub_zero]
        rw [hsum_zero]
        have hpos : 0 < (gramForm G (gramRem G k) (gramRem G k)).re := by
          by_contra hle
          push Not at hle
          have : gramNorm G k = 0 := by
            dsimp only [gramNorm]; rw [max_eq_left hle, Real.sqrt_zero]
          exact hk0 this
        have hform : gramForm G (gramRem G k) (gramRem G k) =
            ((gramForm G (gramRem G k) (gramRem G k)).re : ℂ) :=
          Complex.ext rfl (gramForm_self_im_zero G hconj _)
        have hnorm_sq : (gramNorm G k) ^ 2 = (gramForm G (gramRem G k) (gramRem G k)).re := by
          dsimp only [gramNorm]
          rw [max_eq_right hpos.le, Real.sq_sqrt hpos.le]
        rw [hform, ← hnorm_sq]
        norm_cast
        field_simp [hk0]
  have hinner_lp : ⟪gramSchmidtVec G m, gramSchmidtVec G n⟫_ℂ =
      ∑ k ∈ Finset.range (min m n + 1), star (gramSchmidtSeq G m k) * gramSchmidtSeq G n k := by
    have htsum : ⟪gramSchmidtVec G m, gramSchmidtVec G n⟫_ℂ =
        ∑' k : ℕ, star (gramSchmidtSeq G m k) * gramSchmidtSeq G n k := by
      rw [lp.inner_eq_tsum]
      refine tsum_congr fun k ↦ ?_
      change inner ℂ (gramSchmidtSeq G m k) (gramSchmidtSeq G n k) = _
      simp [RCLike.inner_apply, mul_comm]
    rw [htsum, tsum_eq_sum (s := Finset.range (min m n + 1))]
    intro k hk
    have hk_gt : min m n < k := by
      rw [Finset.mem_range] at hk; omega
    rcases min_lt_iff.mp hk_gt with hmk | hnk
    · have h1 : gramSchmidtSeq G m k = 0 := by
        dsimp only [gramSchmidtSeq]
        have : ¬ k < m := by omega
        have : k ≠ m := by omega
        simp [*]
      simp [h1]
    · have h2 : gramSchmidtSeq G n k = 0 := by
        dsimp only [gramSchmidtSeq]
        have : ¬ k < n := by omega
        have : k ≠ n := by omega
        simp [*]
      simp [h2]
  have hswap : ⟪gramSchmidtVec G m, gramSchmidtVec G n⟫_ℂ = G m n := by
    rcases le_total m n with hmn | hnm
    · rw [hinner_lp, min_eq_left hmn]
      rw [← gramForm_single G m n, hdecomp m n]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hmn
      rw [hcoeff k n hk_le]
    · have hsym := hinner_lp
      rw [min_eq_right hnm] at hsym
      have h2 : ⟪gramSchmidtVec G n, gramSchmidtVec G m⟫_ℂ = G n m := by
        have hin : ⟪gramSchmidtVec G n, gramSchmidtVec G m⟫_ℂ =
            ∑ k ∈ Finset.range (n + 1), star (gramSchmidtSeq G n k) * gramSchmidtSeq G m k := by
          rw [lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range (n + 1))]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            change inner ℂ (gramSchmidtSeq G n k) (gramSchmidtSeq G m k) = _
            simp [RCLike.inner_apply, mul_comm]
          · intro k hk
            rw [Finset.mem_range] at hk
            have h1 : gramSchmidtSeq G n k = 0 := by
              dsimp only [gramSchmidtSeq]
              have : ¬ k < n := by omega
              have : k ≠ n := by omega
              simp [*]
            simp [gramSchmidtVec, h1]
        rw [hin, ← gramForm_single G n m, hdecomp n m]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hnm
        rw [hcoeff k m hk_le]
      rw [← inner_conj_symm, h2, hconj m n]
      rfl
  exact hswap

end GramSchmidt

section CountableSkeleton

/-- Complex rational `q.1 + i * q.2`. -/
noncomputable def complexRat (q : ℚ × ℚ) : ℂ := (q.1 : ℂ) + Complex.I * (q.2 : ℂ)
theorem complexRat_def (q : ℚ × ℚ) : complexRat q = (q.1 : ℂ) + Complex.I * (q.2 : ℂ) := rfl

/-- Countable SOT-dense `ℚ[i]`-*-subalgebra `a₀ : ℕ → H →L[ℂ] H` of `N` and countable
dense vector sequence `v₀ : ℕ → H` closed under `+`, `ℚ[i]`-scaling, and `a₀`. -/
lemma countable_subalgebra_and_vectors {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] (N : VonNeumannAlgebra H) :
    ∃ (a₀ : ℕ → H →L[ℂ] H) (v₀ : ℕ → H), (∀ m, a₀ m ∈ N) ∧
      (∃ m₁, a₀ m₁ = 1) ∧
      (∀ m, ∃ m', a₀ m' = star (a₀ m)) ∧
      (∀ m₁ m₂, ∃ m', a₀ m' = a₀ m₁ + a₀ m₂) ∧
      (∀ m₁ m₂, ∃ m', a₀ m' = a₀ m₁ * a₀ m₂) ∧
      (∀ (q : ℚ × ℚ) m, ∃ m', a₀ m' = complexRat q • a₀ m) ∧
      (∀ T : H →L[ℂ] H, T ∈ N → ‖T‖ ≤ 1 →
        ∃ (idx : ℕ → ℕ), (∀ k, ‖a₀ (idx k)‖ ≤ 1) ∧
          ∀ w : H, Tendsto (fun k ↦ a₀ (idx k) w) atTop (𝓝 (T w))) ∧
      (∀ k, ∃ n, v₀ n = TopologicalSpace.denseSeq H k) ∧
      (∀ n₁ n₂, ∃ n', v₀ n' = v₀ n₁ + v₀ n₂) ∧
      (∀ (q : ℚ × ℚ) n, ∃ n', v₀ n' = complexRat q • v₀ n) ∧
      (∀ m n, ∃ n', v₀ n' = a₀ m (v₀ n)) := by
  classical
  let B₁ : Set (H →L[ℂ] H) := {T | T ∈ N ∧ ‖T‖ ≤ 1}
  have h1B : (1 : H →L[ℂ] H) ∈ B₁ := ⟨N.one_mem, ContinuousLinearMap.norm_id_le⟩
  let Φ : (H →L[ℂ] H) → (ℕ → H) := fun T k ↦ T (TopologicalSpace.denseSeq H k)
  let Y : Set (ℕ → H) := Φ '' B₁
  have : Nonempty Y := ⟨⟨Φ 1, 1, h1B, rfl⟩⟩
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have : SecondCountableTopology (ℕ → H) := inferInstance
  have : SecondCountableTopology Y := inferInstance
  have : SeparableSpace Y := inferInstance
  let dY : ℕ → Y := TopologicalSpace.denseSeq Y
  have hd_ex : ∀ n : ℕ, ∃ T ∈ B₁, Φ T = (dY n).1 := fun n ↦ (dY n).2
  choose d hdB hdΦ using hd_ex
  let Astep : ℕ → Set (H →L[ℂ] H) := Nat.rec (insert (1 : H →L[ℂ] H) (Set.range d)) fun _ s ↦
      s ∪ (star '' s) ∪
        ((fun p : (H →L[ℂ] H) × (H →L[ℂ] H) ↦ p.1 + p.2) '' (s ×ˢ s)) ∪
        ((fun p : (H →L[ℂ] H) × (H →L[ℂ] H) ↦ p.1 * p.2) '' (s ×ˢ s)) ∪
        ((fun p : (ℚ × ℚ) × (H →L[ℂ] H) ↦ complexRat p.1 • p.2) ''
          (Set.univ ×ˢ s))
  have hAstep_mem : ∀ k, Astep k ⊆ (N : Set (H →L[ℂ] H)) := fun k ↦ by
    induction k with
    | zero =>
        rintro T (rfl | ⟨n, rfl⟩)
        · exact N.one_mem
        · exact (hdB n).1
    | succ k ih =>
        rintro T ((((h | ⟨a, ha, rfl⟩) | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩) |
            ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩) | ⟨⟨q, a⟩, ⟨_, ha⟩, rfl⟩)
        · exact ih h
        · exact star_mem (ih ha)
        · exact N.add_mem (ih ha) (ih hb)
        · exact N.mul_mem (ih ha) (ih hb)
        · exact N.smul_mem (ih ha) (complexRat q)
  have hAstep_cnt : ∀ k, (Astep k).Countable := fun k ↦ by
    induction k with
    | zero => exact (Set.countable_range d).insert 1
    | succ k ih =>
        have h1 := ih.image star
        have h2 := (ih.prod ih).image (fun p : (H →L[ℂ] H) × (H →L[ℂ] H) ↦ p.1 + p.2)
        have h3 := (ih.prod ih).image (fun p : (H →L[ℂ] H) × (H →L[ℂ] H) ↦ p.1 * p.2)
        have h4 := ((Set.countable_univ : (Set.univ : Set (ℚ × ℚ)).Countable).prod ih).image
            (fun p : (ℚ × ℚ) × (H →L[ℂ] H) ↦ complexRat p.1 • p.2)
        exact (((ih.union h1).union h2).union h3).union h4
  let A₀ : Set (H →L[ℂ] H) := ⋃ k : ℕ, Astep k
  have hA₀_cnt : A₀.Countable := Set.countable_iUnion hAstep_cnt
  have hA₀_ne : A₀.Nonempty := ⟨1, Set.mem_iUnion.mpr ⟨0, Set.mem_insert 1 _⟩⟩
  have : Countable A₀ := hA₀_cnt.to_subtype
  have : Nonempty A₀ := hA₀_ne.to_subtype
  obtain ⟨a₀_sub, ha₀_surj⟩ := exists_surjective_nat A₀
  let a₀ : ℕ → H →L[ℂ] H := fun m ↦ (a₀_sub m).1
  have ha₀_mem_A₀ : ∀ m, a₀ m ∈ A₀ := fun m ↦ (a₀_sub m).2
  have hA₀_of_mem : ∀ T ∈ A₀, ∃ m, a₀ m = T := fun T hT ↦ by
    obtain ⟨m, hm⟩ := ha₀_surj ⟨T, hT⟩
    exact ⟨m, congrArg Subtype.val hm⟩
  let Vstep : ℕ → Set H := Nat.rec (Set.range (TopologicalSpace.denseSeq H)) fun _ s ↦
      s ∪
        ((fun p : H × H ↦ p.1 + p.2) '' (s ×ˢ s)) ∪
        ((fun p : (ℚ × ℚ) × H ↦ complexRat p.1 • p.2) '' (Set.univ ×ˢ s)) ∪
        ((fun p : ℕ × H ↦ a₀ p.1 p.2) '' (Set.univ ×ˢ s))
  have hVstep_cnt : ∀ k, (Vstep k).Countable := fun k ↦ by
    induction k with
    | zero => exact Set.countable_range _
    | succ k ih =>
        have h1 := (ih.prod ih).image (fun p : H × H ↦ p.1 + p.2)
        have h2 := ((Set.countable_univ : (Set.univ : Set (ℚ × ℚ)).Countable).prod ih).image
          (fun p : (ℚ × ℚ) × H ↦ complexRat p.1 • p.2)
        have h3 := ((Set.countable_univ : (Set.univ : Set ℕ).Countable).prod ih).image
          (fun p : ℕ × H ↦ a₀ p.1 p.2)
        exact ((ih.union h1).union h2).union h3
  let V₀ : Set H := ⋃ k : ℕ, Vstep k
  have hV₀_cnt : V₀.Countable := Set.countable_iUnion hVstep_cnt
  have hV₀_ne : V₀.Nonempty := ⟨TopologicalSpace.denseSeq H 0, Set.mem_iUnion.mpr ⟨0, ⟨0, rfl⟩⟩⟩
  have : Countable V₀ := hV₀_cnt.to_subtype
  have : Nonempty V₀ := hV₀_ne.to_subtype
  obtain ⟨v₀_sub, hv₀_surj⟩ := exists_surjective_nat V₀
  let v₀ : ℕ → H := fun n ↦ (v₀_sub n).1
  have hv₀_mem_V₀ : ∀ n, v₀ n ∈ V₀ := fun n ↦ (v₀_sub n).2
  have hV₀_of_mem : ∀ w ∈ V₀, ∃ n, v₀ n = w := fun w hw ↦ by
    obtain ⟨n, hn⟩ := hv₀_surj ⟨w, hw⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  refine ⟨a₀, v₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (ha₀_mem_A₀ m)
    exact hAstep_mem k hk
  · exact hA₀_of_mem 1 (Set.mem_iUnion.mpr ⟨0, Set.mem_insert 1 _⟩)
  · intro m
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (ha₀_mem_A₀ m)
    refine hA₀_of_mem (star (a₀ m)) (Set.mem_iUnion.mpr ⟨k + 1, ?_⟩)
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a₀ m, hk, rfl⟩)))
  · intro m₁ m₂
    obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp (ha₀_mem_A₀ m₁)
    obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp (ha₀_mem_A₀ m₂)
    have hmono : ∀ a b, a ≤ b → Astep a ⊆ Astep b := fun a b hab ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab
      induction d with
      | zero => exact Set.Subset.rfl
      | succ d ih =>
          intro x hx
          exact Or.inl (Or.inl (Or.inl (Or.inl (ih hx))))
    let k := max k₁ k₂
    refine hA₀_of_mem (a₀ m₁ + a₀ m₂) (Set.mem_iUnion.mpr ⟨k + 1, ?_⟩)
    exact Or.inl (Or.inl (Or.inr ⟨(a₀ m₁, a₀ m₂),
      ⟨hmono k₁ k (le_max_left _ _) hk₁, hmono k₂ k (le_max_right _ _) hk₂⟩, rfl⟩))
  · intro m₁ m₂
    obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp (ha₀_mem_A₀ m₁)
    obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp (ha₀_mem_A₀ m₂)
    have hmono : ∀ a b, a ≤ b → Astep a ⊆ Astep b := fun a b hab ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab
      induction d with
      | zero => exact Set.Subset.rfl
      | succ d ih =>
          intro x hx
          exact Or.inl (Or.inl (Or.inl (Or.inl (ih hx))))
    let k := max k₁ k₂
    refine hA₀_of_mem (a₀ m₁ * a₀ m₂) (Set.mem_iUnion.mpr ⟨k + 1, ?_⟩)
    exact Or.inl (Or.inr ⟨(a₀ m₁, a₀ m₂),
      ⟨hmono k₁ k (le_max_left _ _) hk₁, hmono k₂ k (le_max_right _ _) hk₂⟩, rfl⟩)
  · intro q m
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (ha₀_mem_A₀ m)
    refine hA₀_of_mem (complexRat q • a₀ m) (Set.mem_iUnion.mpr ⟨k + 1, ?_⟩)
    exact Or.inr ⟨(q, a₀ m), ⟨Set.mem_univ _, hk⟩, rfl⟩
  · intro T hTN hT1
    have hd_mem : ∀ n, ∃ m, a₀ m = d n := fun n ↦
      hA₀_of_mem (d n) (Set.mem_iUnion.mpr ⟨0, Or.inr ⟨n, rfl⟩⟩)
    choose idx_d hidx_d using hd_mem
    let yT : Y := ⟨Φ T, T, ⟨hTN, hT1⟩, rfl⟩
    have hyT_cl : yT ∈ closure (Set.range dY) := by
      rw [(TopologicalSpace.denseRange_denseSeq Y).closure_eq]
      exact Set.mem_univ yT
    obtain ⟨yk, hyk_mem, hyk_tend⟩ := mem_closure_iff_seq_limit.mp hyT_cl
    have hnk_ex : ∀ k, ∃ n, dY n = yk k := fun k ↦ hyk_mem k
    choose nk hnk_eq using hnk_ex
    have hnk_tend : Tendsto (fun k ↦ dY (nk k)) atTop (𝓝 yT) :=
      hyk_tend.congr' (Eventually.of_forall fun k ↦ (hnk_eq k).symm)
    have hnk_coord : ∀ m : ℕ, Tendsto (fun k ↦ d (nk k) (TopologicalSpace.denseSeq H m)) atTop
        (𝓝 (T (TopologicalSpace.denseSeq H m))) := fun m ↦ by
      have hcont : Continuous (fun y : Y ↦ y.1 m) :=
        (continuous_apply m).comp continuous_subtype_val
      have hcomp := (hcont.tendsto yT).comp hnk_tend
      refine hcomp.congr' (Eventually.of_forall fun k ↦ ?_)
      exact (congrFun (hdΦ (nk k)) m).symm
    refine ⟨fun k ↦ idx_d (nk k), fun k ↦ ?_, fun w ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    · rw [hidx_d (nk k)]
      exact (hdB (nk k)).2
    · obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq H) w
        (ε / 3) (by positivity)
      rw [dist_eq_norm] at hm
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hnk_coord m) (ε / 3) (by positivity)
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [hidx_d (nk k)]
      have h1 : ‖d (nk k) (w - TopologicalSpace.denseSeq H m)‖ < ε / 3 := by
        calc ‖d (nk k) (w - TopologicalSpace.denseSeq H m)‖
            ≤ ‖d (nk k)‖ * ‖w - TopologicalSpace.denseSeq H m‖ := (d (nk k)).le_opNorm _
          _ ≤ 1 * ‖w - TopologicalSpace.denseSeq H m‖ :=
              mul_le_mul_of_nonneg_right (hdB (nk k)).2 (norm_nonneg _)
          _ = ‖w - TopologicalSpace.denseSeq H m‖ := one_mul _
          _ < ε / 3 := hm
      have h2 : ‖d (nk k) (TopologicalSpace.denseSeq H m) -
          T (TopologicalSpace.denseSeq H m)‖ < ε / 3 := by
        simpa [dist_eq_norm] using hK k hk
      have h3 : ‖T (TopologicalSpace.denseSeq H m - w)‖ < ε / 3 := by
        have hnorm : ‖TopologicalSpace.denseSeq H m - w‖ =
            ‖w - TopologicalSpace.denseSeq H m‖ := by rw [norm_sub_rev]
        calc ‖T (TopologicalSpace.denseSeq H m - w)‖
            ≤ ‖T‖ * ‖TopologicalSpace.denseSeq H m - w‖ := T.le_opNorm _
          _ ≤ 1 * ‖TopologicalSpace.denseSeq H m - w‖ :=
              mul_le_mul_of_nonneg_right hT1 (norm_nonneg _)
          _ = ‖w - TopologicalSpace.denseSeq H m‖ := by rw [one_mul, hnorm]
          _ < ε / 3 := hm
      have hsplit : d (nk k) w - T w =
          d (nk k) (w - TopologicalSpace.denseSeq H m) +
            (d (nk k) (TopologicalSpace.denseSeq H m) -
              T (TopologicalSpace.denseSeq H m)) +
            T (TopologicalSpace.denseSeq H m - w) := by
        rw [map_sub, map_sub]; abel
      rw [dist_eq_norm, hsplit]
      calc ‖d (nk k) (w - TopologicalSpace.denseSeq H m) +
            (d (nk k) (TopologicalSpace.denseSeq H m) -
              T (TopologicalSpace.denseSeq H m)) +
            T (TopologicalSpace.denseSeq H m - w)‖
          ≤ ‖d (nk k) (w - TopologicalSpace.denseSeq H m) +
              (d (nk k) (TopologicalSpace.denseSeq H m) -
                T (TopologicalSpace.denseSeq H m))‖ +
              ‖T (TopologicalSpace.denseSeq H m - w)‖ := norm_add_le _ _
        _ ≤ ‖d (nk k) (w - TopologicalSpace.denseSeq H m)‖ +
              ‖d (nk k) (TopologicalSpace.denseSeq H m) -
                T (TopologicalSpace.denseSeq H m)‖ +
              ‖T (TopologicalSpace.denseSeq H m - w)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
        _ = ε := by ring
  · intro k
    exact hV₀_of_mem (TopologicalSpace.denseSeq H k) (Set.mem_iUnion.mpr ⟨0, ⟨k, rfl⟩⟩)
  · intro n₁ n₂
    obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp (hv₀_mem_V₀ n₁)
    obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp (hv₀_mem_V₀ n₂)
    have hmono : ∀ a b, a ≤ b → Vstep a ⊆ Vstep b := fun a b hab ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab
      induction d with
      | zero => exact Set.Subset.rfl
      | succ d ih =>
          intro x hx
          exact Or.inl (Or.inl (Or.inl (ih hx)))
    let k := max k₁ k₂
    refine hV₀_of_mem (v₀ n₁ + v₀ n₂) (Set.mem_iUnion.mpr ⟨k + 1, ?_⟩)
    exact Or.inl (Or.inl (Or.inr ⟨(v₀ n₁, v₀ n₂),
      ⟨hmono k₁ k (le_max_left _ _) hk₁, hmono k₂ k (le_max_right _ _) hk₂⟩, rfl⟩))
  · intro q n
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hv₀_mem_V₀ n)
    refine hV₀_of_mem (complexRat q • v₀ n) (Set.mem_iUnion.mpr ⟨k + 1, ?_⟩)
    exact Or.inl (Or.inr ⟨(q, v₀ n), ⟨Set.mem_univ _, hk⟩, rfl⟩)
  · intro m n
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hv₀_mem_V₀ n)
    refine hV₀_of_mem (a₀ m (v₀ n)) (Set.mem_iUnion.mpr ⟨k + 1, ?_⟩)
    exact Or.inr ⟨(m, v₀ n), ⟨Set.mem_univ _, hk⟩, rfl⟩

end CountableSkeleton

section FiberModel

/-- Bundled countable skeleton of central projections `z`, a SOT-dense `ℚ[i]`-*-subalgebra `a₀`
of `N`, and a dense vector sequence `v₀` closed under `+`, `ℚ[i]`-scaling, and `a₀`. -/
structure CountableSkeleton (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] (N : VonNeumannAlgebra H) where
  /-- Central projection sequence. -/ z : ℕ → H →L[ℂ] H
  hz_mem : ∀ n, z n ∈ N
  hz_proj : ∀ n, IsStarProjection (z n)
  hz_cent : ∀ n, ∀ a ∈ N, z n * a = a * z n
  hz_comm : ∀ i j, z i * z j = z j * z i
  hz_dense : ∀ p : H →L[ℂ] H, p ∈ N → IsStarProjection p →
    (∀ a ∈ N, p * a = a * p) →
    ∃ nk : ℕ → ℕ, ∀ w : H, Tendsto (fun k ↦ z (nk k) w) atTop (𝓝 (p w))
  /-- Countable dense `ℚ[i]`-*-subalgebra sequence. -/ a₀ : ℕ → H →L[ℂ] H
  /-- Countable dense vector sequence. -/ v₀ : ℕ → H
  ha₀_mem : ∀ m, a₀ m ∈ N
  /-- Index of `1` in `a₀`. -/ oneIdx : ℕ
  honeIdx : a₀ oneIdx = 1
  /-- Index map for adjoint in `a₀`. -/ starIdx : ℕ → ℕ
  hstarIdx : ∀ m, a₀ (starIdx m) = star (a₀ m)
  /-- Index map for addition in `a₀`. -/ addAIdx : ℕ → ℕ → ℕ
  haddAIdx : ∀ m₁ m₂, a₀ (addAIdx m₁ m₂) = a₀ m₁ + a₀ m₂
  /-- Index map for multiplication in `a₀`. -/ mulAIdx : ℕ → ℕ → ℕ
  hmulAIdx : ∀ m₁ m₂, a₀ (mulAIdx m₁ m₂) = a₀ m₁ * a₀ m₂
  /-- Index map for `ℚ[i]`-scaling in `a₀`. -/ smulAIdx : ℚ × ℚ → ℕ → ℕ
  hsmulAIdx : ∀ q m, a₀ (smulAIdx q m) = complexRat q • a₀ m
  ha₀_dense : ∀ T : H →L[ℂ] H, T ∈ N → ‖T‖ ≤ 1 →
    ∃ idx : ℕ → ℕ, (∀ k, ‖a₀ (idx k)‖ ≤ 1) ∧
      ∀ w : H, Tendsto (fun k ↦ a₀ (idx k) w) atTop (𝓝 (T w))
  /-- Index map embedding `denseSeq H` in `v₀`. -/ denseIdx : ℕ → ℕ
  hdenseIdx : ∀ k, v₀ (denseIdx k) = TopologicalSpace.denseSeq H k
  /-- Index map for vector addition in `v₀`. -/ addVIdx : ℕ → ℕ → ℕ
  haddVIdx : ∀ n₁ n₂, v₀ (addVIdx n₁ n₂) = v₀ n₁ + v₀ n₂
  /-- Index map for `ℚ[i]`-scaling in `v₀`. -/ smulVIdx : ℚ × ℚ → ℕ → ℕ
  hsmulVIdx : ∀ q n, v₀ (smulVIdx q n) = complexRat q • v₀ n
  /-- Index map for `a₀` action on `v₀`. -/ actIdx : ℕ → ℕ → ℕ
  hactIdx : ∀ m n, v₀ (actIdx m n) = a₀ m (v₀ n)

/-- Construct a `CountableSkeleton` for any von Neumann algebra `N` on a separable Hilbert space
`H`. -/
noncomputable def mkCountableSkeleton {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] (N : VonNeumannAlgebra H) :
    CountableSkeleton H N := by
  classical
  have hz := countable_centralProj_seq N
  have hav := countable_subalgebra_and_vectors N
  let z := Classical.choose hz
  have hz_sp := Classical.choose_spec hz
  let a₀ := Classical.choose hav
  let v₀ := Classical.choose (Classical.choose_spec hav)
  have hav_sp := Classical.choose_spec (Classical.choose_spec hav)
  exact
    { z := z
      hz_mem := hz_sp.1
      hz_proj := hz_sp.2.1
      hz_cent := hz_sp.2.2.1
      hz_comm := hz_sp.2.2.2.1
      hz_dense := hz_sp.2.2.2.2
      a₀ := a₀
      v₀ := v₀
      ha₀_mem := hav_sp.1
      oneIdx := Classical.choose hav_sp.2.1
      honeIdx := Classical.choose_spec hav_sp.2.1
      starIdx := fun m ↦ Classical.choose (hav_sp.2.2.1 m)
      hstarIdx := fun m ↦ Classical.choose_spec (hav_sp.2.2.1 m)
      addAIdx := fun m₁ m₂ ↦ Classical.choose (hav_sp.2.2.2.1 m₁ m₂)
      haddAIdx := fun m₁ m₂ ↦ Classical.choose_spec (hav_sp.2.2.2.1 m₁ m₂)
      mulAIdx := fun m₁ m₂ ↦ Classical.choose (hav_sp.2.2.2.2.1 m₁ m₂)
      hmulAIdx := fun m₁ m₂ ↦ Classical.choose_spec (hav_sp.2.2.2.2.1 m₁ m₂)
      smulAIdx := fun q m ↦ Classical.choose (hav_sp.2.2.2.2.2.1 q m)
      hsmulAIdx := fun q m ↦ Classical.choose_spec (hav_sp.2.2.2.2.2.1 q m)
      ha₀_dense := hav_sp.2.2.2.2.2.2.1
      denseIdx := fun k ↦ Classical.choose (hav_sp.2.2.2.2.2.2.2.1 k)
      hdenseIdx := fun k ↦ Classical.choose_spec (hav_sp.2.2.2.2.2.2.2.1 k)
      addVIdx := fun n₁ n₂ ↦ Classical.choose (hav_sp.2.2.2.2.2.2.2.2.1 n₁ n₂)
      haddVIdx := fun n₁ n₂ ↦ Classical.choose_spec (hav_sp.2.2.2.2.2.2.2.2.1 n₁ n₂)
      smulVIdx := fun q n ↦ Classical.choose (hav_sp.2.2.2.2.2.2.2.2.2.1 q n)
      hsmulVIdx := fun q n ↦ Classical.choose_spec (hav_sp.2.2.2.2.2.2.2.2.2.1 q n)
      actIdx := fun m n ↦ Classical.choose (hav_sp.2.2.2.2.2.2.2.2.2.2 m n)
      hactIdx := fun m n ↦ Classical.choose_spec (hav_sp.2.2.2.2.2.2.2.2.2.2 m n) }

/-- Dominating reference Borel measure associated with a `CountableSkeleton`. -/
noncomputable def skMeasure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    (sk : CountableSkeleton H N) : Measure CantorSpace :=
  domMeasure sk.z sk.hz_proj sk.hz_comm
theorem skMeasure_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H} (sk : CountableSkeleton H N) :
    skMeasure sk = domMeasure sk.z sk.hz_proj sk.hz_comm := rfl

lemma isFiniteMeasure_skMeasure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    (sk : CountableSkeleton H N) : IsFiniteMeasure (skMeasure sk) :=
  isFiniteMeasure_domMeasure sk.z sk.hz_proj sk.hz_comm

/-- Fiber inner product kernel `(m, n) ↦ ⟪v₀ m, v₀ n⟫_x` at `x : CantorSpace`. -/
noncomputable def fiberKernel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    (sk : CountableSkeleton H N) (x : CantorSpace) (m n : ℕ) : ℂ :=
  fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (sk.v₀ m) (sk.v₀ n) x
theorem fiberKernel_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H} (sk : CountableSkeleton H N)
    (x : CantorSpace) (m n : ℕ) :
    fiberKernel sk x m n =
      fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (sk.v₀ m) (sk.v₀ n) x := rfl

/-- Conversion of a `ℚ × ℚ`-valued `Finsupp` to a `ℂ`-valued `Finsupp`. -/
noncomputable def ratToComplexFinsupp (f : ℕ →₀ ℚ × ℚ) : ℕ →₀ ℂ :=
  f.mapRange complexRat (by simp [complexRat])
@[simp] theorem ratToComplexFinsupp_apply (f : ℕ →₀ ℚ × ℚ) (i : ℕ) :
    ratToComplexFinsupp f i = complexRat (f i) := rfl
@[simp] theorem ratToComplexFinsupp_single_one_zero (m : ℕ) :
    ratToComplexFinsupp (Finsupp.single m (1, 0)) = Finsupp.single m (1 : ℂ) := by
  ext i; by_cases hi : i = m <;> simp [hi, complexRat_def]

/-- Pointwise algebraic and positivity conditions on `fiberKernel sk x` holding
`skMeasure sk`-a.e. -/
structure GoodFiber {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    (sk : CountableSkeleton H N) (x : CantorSpace) : Prop where
  conj : ∀ m n, fiberKernel sk x m n = star (fiberKernel sk x n m)
  add_left : ∀ m₁ m₂ k,
    fiberKernel sk x (sk.addVIdx m₁ m₂) k = fiberKernel sk x m₁ k + fiberKernel sk x m₂ k
  smul_left : ∀ q m k,
    fiberKernel sk x (sk.smulVIdx q m) k = star (complexRat q) * fiberKernel sk x m k
  one_act : ∀ m k, fiberKernel sk x (sk.actIdx sk.oneIdx m) k = fiberKernel sk x m k
  zero_left : ∀ m k, sk.v₀ m = 0 → fiberKernel sk x m k = 0
  act_adj : ∀ a m n,
    fiberKernel sk x (sk.actIdx a m) n = fiberKernel sk x m (sk.actIdx (sk.starIdx a) n)
  act_add_op : ∀ a b m k,
    fiberKernel sk x (sk.actIdx (sk.addAIdx a b) m) k =
      fiberKernel sk x (sk.actIdx a m) k + fiberKernel sk x (sk.actIdx b m) k
  act_smul_op : ∀ q a m k,
    fiberKernel sk x (sk.actIdx (sk.smulAIdx q a) m) k =
      star (complexRat q) * fiberKernel sk x (sk.actIdx a m) k
  act_mul_op : ∀ a b m k,
    fiberKernel sk x (sk.actIdx (sk.mulAIdx a b) m) k =
      fiberKernel sk x (sk.actIdx a (sk.actIdx b m)) k
  psd_rat : ∀ f : ℕ →₀ ℚ × ℚ,
    0 ≤ (gramForm (fiberKernel sk x) (ratToComplexFinsupp f) (ratToComplexFinsupp f)).re
  act_bound_rat : ∀ (a : ℕ) (f : ℕ →₀ ℚ × ℚ),
    (gramForm (fiberKernel sk x)
      ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
      ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re ≤
      ‖sk.a₀ a‖ ^ 2 *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f) (ratToComplexFinsupp f)).re

private lemma complexRat_zero : complexRat (0, 0) = 0 := by simp [complexRat]

private lemma ratVec_exists_idx {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    (sk : CountableSkeleton H N) (s : Finset ℕ) (c : ℕ → ℚ × ℚ) :
    ∃ n : ℕ, sk.v₀ n = ∑ i ∈ s, complexRat (c i) • sk.v₀ i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨sk.smulVIdx (0, 0) 0, ?_⟩
      rw [sk.hsmulVIdx, complexRat_zero, zero_smul, Finset.sum_empty]
  | @insert a s has ih =>
      obtain ⟨n₀, hn₀⟩ := ih
      refine ⟨sk.addVIdx (sk.smulVIdx (c a) a) n₀, ?_⟩
      rw [sk.haddVIdx, sk.hsmulVIdx, hn₀, Finset.sum_insert has]

private lemma fiberDensity_ratSum_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    (sk : CountableSkeleton H N) (s : Finset ℕ) (c : ℕ → ℚ × ℚ) (v : H) :
    fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk)
      (∑ i ∈ s, complexRat (c i) • sk.v₀ i) v =ᵐ[skMeasure sk]
      fun x ↦ ∑ i ∈ s, star (complexRat (c i)) *
        fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (sk.v₀ i) v x := by
  classical
  let μ := skMeasure sk
  have : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  have hv : cantorMeasure sk.z sk.hz_proj sk.hz_comm v ≪ μ :=
    cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : cantorMeasure sk.z sk.hz_proj sk.hz_comm (0 : H) ≪ μ :=
        cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm 0
      refine ae_eq_of_forall_cantorCyl_setIntegral_eq
        (integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm h0 hv) (integrable_zero _ _ _)
        fun m b ↦ ?_
      rw [setIntegral_fiberDensity_cyl sk.z sk.hz_proj sk.hz_comm h0 hv m b]
      simp
  | @insert a s has ih =>
      rw [Finset.sum_insert has]
      have ha_ac : cantorMeasure sk.z sk.hz_proj sk.hz_comm
          (complexRat (c a) • sk.v₀ a) ≪ μ :=
        cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm _
      have hs_ac : cantorMeasure sk.z sk.hz_proj sk.hz_comm
          (∑ i ∈ s, complexRat (c i) • sk.v₀ i) ≪ μ :=
        cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm _
      have ha0 : cantorMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ a) ≪ μ :=
        cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm _
      filter_upwards [fiberDensity_add_left sk.z sk.hz_proj sk.hz_comm ha_ac hs_ac hv,
        fiberDensity_smul_left sk.z sk.hz_proj sk.hz_comm (complexRat (c a)) ha0 hv, ih]
        with x hadd hsmul hrest
      rw [hadd, hsmul, hrest, Finset.sum_insert has]

private lemma fiberDensity_ratSum_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    (sk : CountableSkeleton H N) (u : H) (s : Finset ℕ) (c : ℕ → ℚ × ℚ) :
    fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u
      (∑ j ∈ s, complexRat (c j) • sk.v₀ j) =ᵐ[skMeasure sk]
      fun x ↦ ∑ j ∈ s, complexRat (c j) *
        fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u (sk.v₀ j) x := by
  classical
  let μ := skMeasure sk
  have : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  have hu : cantorMeasure sk.z sk.hz_proj sk.hz_comm u ≪ μ :=
    cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
  have hv_ac : cantorMeasure sk.z sk.hz_proj sk.hz_comm
      (∑ j ∈ s, complexRat (c j) • sk.v₀ j) ≪ μ :=
    cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm _
  have hall : ∀ᵐ x ∂μ, ∀ j ∈ s,
      fiberDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ j) u x =
        star (fiberDensity sk.z sk.hz_proj sk.hz_comm μ u (sk.v₀ j) x) :=
    ae_all_iff.mpr fun j ↦ (ae_all_iff.mpr fun _ ↦
      fiberDensity_conj sk.z sk.hz_proj sk.hz_comm
        (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ j)) hu)
  filter_upwards [fiberDensity_conj sk.z sk.hz_proj sk.hz_comm hu hv_ac,
    fiberDensity_ratSum_left sk s c u, hall] with x h1 h2 h3
  rw [h1, h2, star_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [star_mul', star_star, h3 j hj, star_star]

lemma ae_goodFiber {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    (sk : CountableSkeleton H N) :
    ∀ᵐ x ∂skMeasure sk, GoodFiber sk x := by
  classical
  have hfin_sk : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
  have hfin : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := hfin_sk
  have hcnt_finsupp : Countable (ℕ →₀ ℚ × ℚ) := by
    let φ : (ℕ →₀ ℚ × ℚ) → List (ℕ × (ℚ × ℚ)) := fun f ↦
      (f.support.sort (· ≤ ·)).map fun i ↦ (i, f i)
    refine Function.Injective.countable (f := φ) fun f g h ↦ ?_
    have hmem : ∀ i p, (i, p) ∈ φ f ↔ (i, p) ∈ φ g := fun i p ↦ by rw [h]
    refine Finsupp.ext fun i ↦ ?_
    by_cases hi : i ∈ f.support
    · have hp : (i, f i) ∈ φ g := (hmem i (f i)).mp
        (List.mem_map.mpr ⟨i, (Finset.mem_sort (r := (· ≤ ·))).mpr hi, rfl⟩)
      obtain ⟨j, _, hj⟩ := List.mem_map.mp hp
      have hij : j = i := congrArg Prod.fst hj
      subst hij
      exact (congrArg Prod.snd hj).symm
    · have hgi : i ∉ g.support := fun hg ↦ by
        have hp : (i, g i) ∈ φ f := (hmem i (g i)).mpr
          (List.mem_map.mpr ⟨i, (Finset.mem_sort (r := (· ≤ ·))).mpr hg, rfl⟩)
        obtain ⟨j, hj_mem, hj⟩ := List.mem_map.mp hp
        have hij : j = i := congrArg Prod.fst hj
        subst hij
        exact hi ((Finset.mem_sort (r := (· ≤ ·))).mp hj_mem)
      rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hgi]
  have hconj : ∀ᵐ x ∂domMeasure sk.z sk.hz_proj sk.hz_comm,
      ∀ m n : ℕ, fiberKernel sk x m n = star (fiberKernel sk x n m) :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦
      fiberDensity_conj sk.z sk.hz_proj sk.hz_comm
        (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ m))
        (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ n))
  have hadd : ∀ᵐ x ∂domMeasure sk.z sk.hz_proj sk.hz_comm,
      ∀ m₁ m₂ k : ℕ, fiberKernel sk x (sk.addVIdx m₁ m₂) k =
        fiberKernel sk x m₁ k + fiberKernel sk x m₂ k :=
    ae_all_iff.mpr fun m₁ ↦ ae_all_iff.mpr fun m₂ ↦ ae_all_iff.mpr fun k ↦ by
      have h1 := fiberDensity_add_left sk.z sk.hz_proj sk.hz_comm
        (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ m₁))
        (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ m₂))
        (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ k))
      filter_upwards [h1] with x hx
      simpa [fiberKernel, skMeasure, sk.haddVIdx] using hx
  have hsmul : ∀ᵐ x ∂domMeasure sk.z sk.hz_proj sk.hz_comm,
      ∀ (q : ℚ × ℚ) (m k : ℕ),
        fiberKernel sk x (sk.smulVIdx q m) k = star (complexRat q) * fiberKernel sk x m k :=
    ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun k ↦ by
      have h1 := fiberDensity_smul_left sk.z sk.hz_proj sk.hz_comm (complexRat q)
        (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ m))
        (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ k))
      filter_upwards [h1] with x hx
      simpa [fiberKernel, skMeasure, sk.hsmulVIdx] using hx
  have hone : ∀ᵐ x ∂domMeasure sk.z sk.hz_proj sk.hz_comm,
      ∀ m k : ℕ, fiberKernel sk x (sk.actIdx sk.oneIdx m) k = fiberKernel sk x m k :=
    Eventually.of_forall fun x m k ↦ by
      dsimp only [fiberKernel]; rw [sk.hactIdx, sk.honeIdx]; rfl
  have hzero : ∀ᵐ x ∂domMeasure sk.z sk.hz_proj sk.hz_comm,
      ∀ m k : ℕ, sk.v₀ m = 0 → fiberKernel sk x m k = 0 :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun hm ↦ by
      have h0 : cantorMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ m) ≪
          domMeasure sk.z sk.hz_proj sk.hz_comm :=
        cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm _
      have hk : cantorMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ k) ≪
          domMeasure sk.z sk.hz_proj sk.hz_comm :=
        cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm _
      refine ae_eq_of_forall_cantorCyl_setIntegral_eq
        (integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm h0 hk) (integrable_zero _ _ _)
        fun n b ↦ ?_
      simp only [fiberKernel, skMeasure]
      rw [setIntegral_fiberDensity_cyl sk.z sk.hz_proj sk.hz_comm h0 hk n b, hm, map_zero,
        inner_zero_left]
      simp
  have hadj : ∀ᵐ x ∂domMeasure sk.z sk.hz_proj sk.hz_comm,
      ∀ a m n : ℕ,
        fiberKernel sk x (sk.actIdx a m) n = fiberKernel sk x m (sk.actIdx (sk.starIdx a) n) :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦ by
      have hcomm_a : ∀ j, sk.a₀ a * sk.z j = sk.z j * sk.a₀ a := fun j ↦
        (sk.hz_cent j (sk.a₀ a) (sk.ha₀_mem a)).symm
      have h1 := fiberDensity_comm_op sk.z sk.hz_proj sk.hz_comm
        (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ m))
        (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ n))
        (sk.a₀ a) hcomm_a
      have hadj_eq : ContinuousLinearMap.adjoint (sk.a₀ a) = sk.a₀ (sk.starIdx a) :=
        (sk.hstarIdx a).symm
      filter_upwards [h1] with x hx
      simpa [fiberKernel, skMeasure, sk.hactIdx, hadj_eq] using hx
  have hact_add : ∀ᵐ x ∂domMeasure sk.z sk.hz_proj sk.hz_comm,
      ∀ a b m k : ℕ, fiberKernel sk x (sk.actIdx (sk.addAIdx a b) m) k =
        fiberKernel sk x (sk.actIdx a m) k + fiberKernel sk x (sk.actIdx b m) k :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ ae_all_iff.mpr fun m ↦
      ae_all_iff.mpr fun k ↦ by
        have h1 := fiberDensity_add_left sk.z sk.hz_proj sk.hz_comm
          (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.a₀ a (sk.v₀ m)))
          (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.a₀ b (sk.v₀ m)))
          (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ k))
        filter_upwards [h1] with x hx
        simpa [fiberKernel, skMeasure, sk.hactIdx, sk.haddAIdx] using hx
  have hact_smul : ∀ᵐ x ∂domMeasure sk.z sk.hz_proj sk.hz_comm,
      ∀ (q : ℚ × ℚ) (a m k : ℕ),
        fiberKernel sk x (sk.actIdx (sk.smulAIdx q a) m) k =
          star (complexRat q) * fiberKernel sk x (sk.actIdx a m) k :=
    ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun m ↦
      ae_all_iff.mpr fun k ↦ by
        have h1 := fiberDensity_smul_left sk.z sk.hz_proj sk.hz_comm (complexRat q)
          (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.a₀ a (sk.v₀ m)))
          (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ k))
        filter_upwards [h1] with x hx
        simpa [fiberKernel, skMeasure, sk.hactIdx, sk.hsmulAIdx] using hx
  have hact_mul : ∀ᵐ x ∂domMeasure sk.z sk.hz_proj sk.hz_comm,
      ∀ a b m k : ℕ, fiberKernel sk x (sk.actIdx (sk.mulAIdx a b) m) k =
        fiberKernel sk x (sk.actIdx a (sk.actIdx b m)) k :=
    Eventually.of_forall fun x a b m k ↦ by
      dsimp only [fiberKernel]
      rw [sk.hactIdx, sk.hmulAIdx]
      change fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk)
        (sk.a₀ a (sk.a₀ b (sk.v₀ m))) (sk.v₀ k) x = _
      rw [← sk.hactIdx b m, ← sk.hactIdx a]
  have hrat_self : ∀ f : ℕ →₀ ℚ × ℚ, ∀ᵐ x ∂domMeasure sk.z sk.hz_proj sk.hz_comm,
      gramForm (fiberKernel sk x) (ratToComplexFinsupp f) (ratToComplexFinsupp f) =
        (cantorRealDensity sk.z sk.hz_proj sk.hz_comm
          (domMeasure sk.z sk.hz_proj sk.hz_comm)
          (∑ i ∈ f.support, complexRat (f i) • sk.v₀ i) x : ℂ) := fun f ↦ by
    let u : H := ∑ i ∈ f.support, complexRat (f i) • sk.v₀ i
    have hu_ac : cantorMeasure sk.z sk.hz_proj sk.hz_comm u ≪
        domMeasure sk.z sk.hz_proj sk.hz_comm :=
      cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
    have hL := fiberDensity_ratSum_left sk f.support f u
    have hself := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm hu_ac
    have hR : ∀ᵐ x ∂domMeasure sk.z sk.hz_proj sk.hz_comm, ∀ i ∈ f.support,
        fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (sk.v₀ i) u x =
          ∑ j ∈ f.support, complexRat (f j) * fiberKernel sk x i j :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun _ ↦
        fiberDensity_ratSum_right sk (sk.v₀ i) f.support f
    filter_upwards [hself, hL, hR] with x hs hl hr
    change fiberDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm) u u x =
      (cantorRealDensity sk.z sk.hz_proj sk.hz_comm
        (domMeasure sk.z sk.hz_proj sk.hz_comm) u x : ℂ) at hs
    rw [← hs]
    change _ = fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u u x
    rw [hl]
    have hsum : (∑ i ∈ f.support, star (complexRat (f i)) *
        fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (sk.v₀ i) u x) =
        ∑ i ∈ f.support, ∑ j ∈ f.support,
          star (complexRat (f i)) * complexRat (f j) * fiberKernel sk x i j := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hr i hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    dsimp only [gramForm, ratToComplexFinsupp]
    have hsupp : (f.mapRange complexRat (by simp [complexRat])).support ⊆ f.support :=
      Finsupp.support_mapRange
    rw [← Finset.sum_subset hsupp (fun i _ hi ↦ by
      have hfi : complexRat (f i) = 0 := by
        simpa [Finsupp.notMem_support_iff] using hi
      simp [hfi])]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_subset hsupp (fun j _ hj ↦ by
      have hfj : complexRat (f j) = 0 := by
        simpa [Finsupp.notMem_support_iff] using hj
      simp [hfj])]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Finsupp.mapRange_apply]
  have hpsd_rat : ∀ᵐ x ∂domMeasure sk.z sk.hz_proj sk.hz_comm, ∀ f : ℕ →₀ ℚ × ℚ,
      0 ≤ (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
        (ratToComplexFinsupp f)).re :=
    ae_all_iff.mpr fun f ↦ by
      filter_upwards [hrat_self f] with x hx
      rw [hx, Complex.ofReal_re]
      exact cantorRealDensity_nonneg sk.z sk.hz_proj sk.hz_comm _ _ x
  have hrat_act : ∀ (a : ℕ) (f : ℕ →₀ ℚ × ℚ),
      ∀ᵐ x ∂domMeasure sk.z sk.hz_proj sk.hz_comm,
        (gramForm (fiberKernel sk x)
          ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
          ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re ≤
          ‖sk.a₀ a‖ ^ 2 *
            (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
              (ratToComplexFinsupp f)).re := fun a f ↦ by
    let u : H := ∑ i ∈ f.support, complexRat (f i) • sk.v₀ i
    let f_act : ℕ →₀ ℚ × ℚ := f.mapDomain (sk.actIdx a)
    let cHom : (ℚ × ℚ) →+ ℂ :=
      { toFun := complexRat
        map_zero' := complexRat_zero
        map_add' := fun q₁ q₂ ↦ by
          simp only [complexRat, Prod.fst_add, Prod.snd_add, Rat.cast_add]
          ring }
    have htoC : (ratToComplexFinsupp f).mapDomain (sk.actIdx a) =
        ratToComplexFinsupp f_act := by
      rw [Finsupp.mapDomain, Finsupp.sum]
      have hlhs : (∑ i ∈ (ratToComplexFinsupp f).support,
          Finsupp.single (sk.actIdx a i) (ratToComplexFinsupp f i)) =
          ∑ i ∈ f.support, Finsupp.single (sk.actIdx a i) (complexRat (f i)) := by
        refine Finset.sum_subset Finsupp.support_mapRange fun i _ hi ↦ ?_
        simp [Finsupp.notMem_support_iff.mp hi]
      rw [hlhs, ratToComplexFinsupp]
      change _ = (Finsupp.mapRange.addMonoidHom cHom)
        (∑ i ∈ f.support, Finsupp.single (sk.actIdx a i) (f i))
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Finsupp.single (sk.actIdx a i) (complexRat (f i)) =
        (Finsupp.single (sk.actIdx a i) (f i)).mapRange complexRat (by simp [complexRat])
      rw [Finsupp.mapRange_single]
    have hvec_eq : ∑ j ∈ f_act.support, complexRat (f_act j) • sk.v₀ j = sk.a₀ a u := by
      change f_act.sum (fun j q ↦ complexRat q • sk.v₀ j) = sk.a₀ a u
      dsimp only [f_act, u]
      rw [Finsupp.sum_mapDomain_index (by simp [complexRat]) (fun k q₁ q₂ ↦ by
        change (cHom (q₁ + q₂)) • sk.v₀ k =
          complexRat q₁ • sk.v₀ k + complexRat q₂ • sk.v₀ k
        rw [cHom.map_add, add_smul]; rfl)]
      simp only [Finsupp.sum, map_sum, map_smul, sk.hactIdx]
    have hcomm_a : ∀ j, sk.a₀ a * sk.z j = sk.z j * sk.a₀ a := fun j ↦
      (sk.hz_cent j (sk.a₀ a) (sk.ha₀_mem a)).symm
    have hle_den := cantorRealDensity_le_of_comm sk.z sk.hz_proj sk.hz_comm u
      (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u) (sk.a₀ a) hcomm_a
    filter_upwards [hrat_self f, hrat_self f_act, hle_den] with x hf hf_act hden
    rw [htoC, hf_act, hf, Complex.ofReal_re, Complex.ofReal_re, hvec_eq]
    exact hden
  have hact_bd : ∀ᵐ x ∂domMeasure sk.z sk.hz_proj sk.hz_comm,
      ∀ (a : ℕ) (f : ℕ →₀ ℚ × ℚ),
        (gramForm (fiberKernel sk x) ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
          ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re ≤
          ‖sk.a₀ a‖ ^ 2 * (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
            (ratToComplexFinsupp f)).re :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun f ↦ hrat_act a f
  filter_upwards [hconj, hadd, hsmul, hone, hzero, hadj, hact_add, hact_smul, hact_mul,
    hpsd_rat, hact_bd] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

lemma complexRat_dense (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ × ℚ, ‖complexRat q - c‖ < ε := by
  obtain ⟨q1, hq1_l, hq1_r⟩ := exists_rat_btwn (show c.re - ε / 2 < c.re + ε / 2 by linarith)
  obtain ⟨q2, hq2_l, hq2_r⟩ := exists_rat_btwn (show c.im - ε / 2 < c.im + ε / 2 by linarith)
  refine ⟨(q1, q2), ?_⟩
  have h1 : |((q1 : ℝ) - c.re)| < ε / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h2 : |((q2 : ℝ) - c.im)| < ε / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hle := Complex.norm_le_abs_re_add_abs_im (complexRat (q1, q2) - c)
  have hre : (complexRat (q1, q2) - c).re = (q1 : ℝ) - c.re := by simp [complexRat]
  have him : (complexRat (q1, q2) - c).im = (q2 : ℝ) - c.im := by simp [complexRat]
  rw [hre, him] at hle; linarith

/-- Rational approx of `c`. -/ noncomputable def approxRatCoeff (c : ℂ) (k : ℕ) : ℚ × ℚ :=
  Classical.choose (complexRat_dense c (by positivity : (0 : ℝ) < (k + 1 : ℝ)⁻¹))

lemma approxRatCoeff_tendsto (c : ℂ) :
    Tendsto (fun k ↦ complexRat (approxRatCoeff c k)) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk ↦ ?_⟩
  have hspec := Classical.choose_spec
    (complexRat_dense c (by positivity : (0 : ℝ) < (k + 1 : ℝ)⁻¹))
  have hle : ((k + 1 : ℝ)⁻¹) ≤ (K + 1 : ℝ)⁻¹ := by gcongr
  rw [dist_eq_norm]; exact hspec.trans_le (hle.trans (by simpa [one_div] using hK.le))

/-- Rational finsupp approx. -/ noncomputable def approxRatFinsupp (f : ℕ →₀ ℂ) (k : ℕ) :
    ℕ →₀ ℚ × ℚ :=
  Finsupp.onFinset f.support (fun i ↦ if i ∈ f.support then approxRatCoeff (f i) k else (0, 0))
    fun i hi ↦ by by_contra hnot; exact hi (by simp [hnot])

lemma approxRatFinsupp_support_subset (f : ℕ →₀ ℂ) (k : ℕ) :
    (ratToComplexFinsupp (approxRatFinsupp f k)).support ⊆ f.support := by
  intro i hi
  have h1 := Finsupp.support_mapRange hi
  by_contra hnot
  have h0 : approxRatFinsupp f k i = (0, 0) := by
    rw [approxRatFinsupp, Finsupp.onFinset_apply, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
  exact Finsupp.mem_support_iff.mp h1 h0

lemma approxRatFinsupp_tendsto_apply (f : ℕ →₀ ℂ) (i : ℕ) :
    Tendsto (fun k ↦ ratToComplexFinsupp (approxRatFinsupp f k) i) atTop (𝓝 (f i)) := by
  by_cases hi : i ∈ f.support
  · have heq : (fun k ↦ ratToComplexFinsupp (approxRatFinsupp f k) i) =
        fun k ↦ complexRat (approxRatCoeff (f i) k) := by
      ext k
      simp only [ratToComplexFinsupp, Finsupp.mapRange_apply, approxRatFinsupp,
        Finsupp.onFinset_apply, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
    rw [heq]
    exact approxRatCoeff_tendsto (f i)
  · have hfi : f i = 0 := Finsupp.notMem_support_iff.mp hi
    have heq : (fun k ↦ ratToComplexFinsupp (approxRatFinsupp f k) i) = fun _ ↦ 0 := by
      ext k
      simp only [ratToComplexFinsupp, Finsupp.mapRange_apply, approxRatFinsupp,
        Finsupp.onFinset_apply, ite_eq_right_iff.mpr fun h ↦ (hi h).elim, complexRat_zero]
    rw [heq, hfi]
    exact tendsto_const_nhds

private lemma tendsto_finset_sum' {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma gramForm_approxRatFinsupp_tendsto (G : ℕ → ℕ → ℂ) (f g : ℕ →₀ ℂ) :
    Tendsto (fun k ↦ gramForm G (ratToComplexFinsupp (approxRatFinsupp f k))
      (ratToComplexFinsupp (approxRatFinsupp g k))) atTop (𝓝 (gramForm G f g)) := by
  classical
  let N := max (f.support.sup (· + 1)) (g.support.sup (· + 1))
  have hf : ∀ i ∈ f.support, i < N := fun i hi ↦
    lt_of_lt_of_le (Nat.lt_succ_self i) ((Finset.le_sup (f := (· + 1)) hi).trans (le_max_left _ _))
  have hg : ∀ j ∈ g.support, j < N := fun j hj ↦
    lt_of_lt_of_le (Nat.lt_succ_self j)
      ((Finset.le_sup (f := (· + 1)) hj).trans (le_max_right _ _))
  have hfk : ∀ k, ∀ i ∈ (ratToComplexFinsupp (approxRatFinsupp f k)).support, i < N :=
    fun k i hi ↦ hf i (approxRatFinsupp_support_subset f k hi)
  have hgk : ∀ k, ∀ j ∈ (ratToComplexFinsupp (approxRatFinsupp g k)).support, j < N :=
    fun k j hj ↦ hg j (approxRatFinsupp_support_subset g k hj)
  have heq : (fun k ↦ gramForm G (ratToComplexFinsupp (approxRatFinsupp f k))
      (ratToComplexFinsupp (approxRatFinsupp g k))) = fun k ↦
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        star (ratToComplexFinsupp (approxRatFinsupp f k) i) *
          ratToComplexFinsupp (approxRatFinsupp g k) j * G i j := by
    ext k
    exact gramForm_eq_sum_range G _ _ (hfk k) (hgk k)
  rw [heq, gramForm_eq_sum_range G f g hf hg]
  refine tendsto_finset_sum' _ fun i _ ↦ tendsto_finset_sum' _ fun j _ ↦ ?_
  have h1 := (continuous_star.continuousAt.tendsto.comp (approxRatFinsupp_tendsto_apply f i))
  have h2 := approxRatFinsupp_tendsto_apply g j
  exact ((h1.mul h2).mul tendsto_const_nhds)

lemma gramForm_mapDomain_approxRatFinsupp_tendsto (G : ℕ → ℕ → ℂ) (φ : ℕ → ℕ)
    (f : ℕ →₀ ℂ) :
    Tendsto (fun k ↦ gramForm G ((ratToComplexFinsupp (approxRatFinsupp f k)).mapDomain φ)
      ((ratToComplexFinsupp (approxRatFinsupp f k)).mapDomain φ)) atTop
      (𝓝 (gramForm G (f.mapDomain φ) (f.mapDomain φ))) := by
  classical
  let s := f.support.image φ
  have hsub : (f.mapDomain φ).support ⊆ s := Finsupp.mapDomain_support
  let N := s.sup (· + 1)
  have hf : ∀ i ∈ (f.mapDomain φ).support, i < N := fun i hi ↦
    lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup (f := (· + 1)) (hsub hi))
  have hfk : ∀ k, ∀ i ∈ ((ratToComplexFinsupp (approxRatFinsupp f k)).mapDomain φ).support,
      i < N := fun k i hi ↦ by
    have h1 := Finsupp.mapDomain_support hi
    have h2 : (ratToComplexFinsupp (approxRatFinsupp f k)).support.image φ ⊆ s :=
      Finset.image_subset_image (approxRatFinsupp_support_subset f k)
    exact lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup (f := (· + 1)) (h2 h1))
  have hcoeff : ∀ (g : ℕ →₀ ℂ), g.support ⊆ f.support → ∀ i : ℕ,
      (g.mapDomain φ) i = ∑ j ∈ f.support.filter (fun j ↦ φ j = i), g j := fun g hg i ↦ by
    rw [Finsupp.mapDomain_apply, Finsupp.sum]
    have hsum_eq : (∑ a ∈ g.support, Finsupp.single (φ a) (g a) i) =
        ∑ j ∈ g.support.filter (fun j ↦ φ j = i), g j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Finsupp.single_apply, eq_comm]
    rw [hsum_eq]
    have hsubf : g.support.filter (fun j ↦ φ j = i) ⊆ f.support.filter (fun j ↦ φ j = i) :=
      Finset.filter_subset_filter _ hg
    rw [← Finset.sum_subset hsubf]
    intro j hj hnot
    have hjg : j ∉ g.support :=
      fun h ↦ hnot (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hj).2⟩)
    exact Finsupp.notMem_support_iff.mp hjg
  have htend_pt : ∀ i : ℕ, Tendsto (fun k ↦
      ((ratToComplexFinsupp (approxRatFinsupp f k)).mapDomain φ) i) atTop
      (𝓝 ((f.mapDomain φ) i)) := fun i ↦ by
    have heq : (fun k ↦ ((ratToComplexFinsupp (approxRatFinsupp f k)).mapDomain φ) i) =
        fun k ↦ ∑ j ∈ f.support.filter (fun j ↦ φ j = i),
          ratToComplexFinsupp (approxRatFinsupp f k) j := by
      ext k
      exact hcoeff _ (approxRatFinsupp_support_subset f k) i
    rw [heq, hcoeff f Finset.Subset.rfl i]
    exact tendsto_finset_sum' _ fun j _ ↦ approxRatFinsupp_tendsto_apply f j
  have heq : (fun k ↦ gramForm G ((ratToComplexFinsupp (approxRatFinsupp f k)).mapDomain φ)
      ((ratToComplexFinsupp (approxRatFinsupp f k)).mapDomain φ)) = fun k ↦
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        star (((ratToComplexFinsupp (approxRatFinsupp f k)).mapDomain φ) i) *
          ((ratToComplexFinsupp (approxRatFinsupp f k)).mapDomain φ) j * G i j := by
    ext k
    exact gramForm_eq_sum_range G _ _ (hfk k) (hfk k)
  rw [heq, gramForm_eq_sum_range G _ _ hf hf]
  refine tendsto_finset_sum' _ fun i _ ↦ tendsto_finset_sum' _ fun j _ ↦ ?_
  exact (((continuous_star.continuousAt.tendsto.comp (htend_pt i)).mul
    (htend_pt j)).mul tendsto_const_nhds)

lemma GoodFiber.psd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    {sk : CountableSkeleton H N} {x : CantorSpace} (hgood : GoodFiber sk x)
    (f : ℕ →₀ ℂ) :
    0 ≤ (gramForm (fiberKernel sk x) f f).re := by
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    (gramForm_approxRatFinsupp_tendsto (fiberKernel sk x) f f)
  exact ge_of_tendsto ht (Eventually.of_forall fun k ↦ hgood.psd_rat _)

lemma GoodFiber.act_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    {sk : CountableSkeleton H N} {x : CantorSpace} (hgood : GoodFiber sk x)
    (a : ℕ) (f : ℕ →₀ ℂ) :
    (gramForm (fiberKernel sk x) (f.mapDomain (sk.actIdx a))
      (f.mapDomain (sk.actIdx a))).re ≤
      ‖sk.a₀ a‖ ^ 2 * (gramForm (fiberKernel sk x) f f).re := by
  have htL := Complex.continuous_re.continuousAt.tendsto.comp
    (gramForm_mapDomain_approxRatFinsupp_tendsto (fiberKernel sk x) (sk.actIdx a) f)
  have htR := ((continuous_const (y := ‖sk.a₀ a‖ ^ 2)).mul
    Complex.continuous_re).continuousAt.tendsto.comp
    (gramForm_approxRatFinsupp_tendsto (fiberKernel sk x) f f)
  exact le_of_tendsto_of_tendsto htL htR (Eventually.of_forall fun k ↦ hgood.act_bound_rat a _)

/-- Linear map sending `f : ℕ →₀ ℂ` to the finite linear combination of `gramSchmidtVec`
vectors in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def fiberSpanMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    (sk : CountableSkeleton H N) (x : CantorSpace) :
    (ℕ →₀ ℂ) →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  Finsupp.linearCombination ℂ (gramSchmidtVec (fiberKernel sk x))
theorem fiberSpanMap_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H} (sk : CountableSkeleton H N)
    (x : CantorSpace) :
    fiberSpanMap sk x = Finsupp.linearCombination ℂ (gramSchmidtVec (fiberKernel sk x)) := rfl

lemma inner_fiberSpanMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    {sk : CountableSkeleton H N} {x : CantorSpace} (hgood : GoodFiber sk x)
    (f g : ℕ →₀ ℂ) :
    ⟪fiberSpanMap sk x f, fiberSpanMap sk x g⟫_ℂ = gramForm (fiberKernel sk x) f g := by
  dsimp only [fiberSpanMap, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [sum_inner]
  have h1 : ∀ i ∈ f.support,
      ⟪f i • gramSchmidtVec (fiberKernel sk x) i,
        ∑ j ∈ g.support, g j • gramSchmidtVec (fiberKernel sk x) j⟫_ℂ =
      ∑ j ∈ g.support, star (f i) * g j * fiberKernel sk x i j := fun i _ ↦ by
    rw [inner_sum]
    simp_rw [inner_smul_left, inner_smul_right,
      inner_gramSchmidtVec (fiberKernel sk x) hgood.conj hgood.psd]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [starRingEnd_apply]; ring
  rw [Finset.sum_congr rfl h1]; rfl

lemma norm_sq_fiberSpanMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    {sk : CountableSkeleton H N} {x : CantorSpace} (hgood : GoodFiber sk x)
    (f : ℕ →₀ ℂ) :
    ‖fiberSpanMap sk x f‖ ^ 2 = (gramForm (fiberKernel sk x) f f).re := by
  have h : ‖fiberSpanMap sk x f‖ ^ 2 =
      RCLike.re ⟪fiberSpanMap sk x f, fiberSpanMap sk x f⟫_ℂ :=
    (inner_self_eq_norm_sq _).symm
  rw [inner_fiberSpanMap hgood] at h; exact h

/-- Closed fiber Hilbert subspace of `lp (fun _ : ℕ ↦ ℂ) 2` spanned by `gramSchmidtVec`
at `x`. -/
noncomputable def fiberSubspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    (sk : CountableSkeleton H N) (x : CantorSpace) :
    Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  (Submodule.span ℂ (Set.range (gramSchmidtVec (fiberKernel sk x)))).topologicalClosure

instance instCompleteSpace_fiberSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}
    (sk : CountableSkeleton H N) (x : CantorSpace) :
    CompleteSpace (fiberSubspace sk x) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

end FiberModel

end VonNeumannAlgebra
