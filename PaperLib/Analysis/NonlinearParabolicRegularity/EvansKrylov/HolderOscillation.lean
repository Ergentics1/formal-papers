module

public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.KrylovSafonov
public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicJet

import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.InitialGluing

/-!
# Evans–Krylov Local Parabolic Oscillation Contraction

This module proves the local Evans–Krylov oscillation contraction estimate
(`TauCeti.PDE.exists_evansKrylov_oscillation_contraction`) on backward parabolic cylinders for
smooth solutions of concave uniformly parabolic fully nonlinear equations
`∂_t u = F(x, t, u, ∇ u, D² u)`.

## Main declarations

* `TauCeti.PDE.evansKrylovFuncs`, `TauCeti.PDE.parabolicOscillation`,
  `TauCeti.PDE.parabolicOscillation_const`, `TauCeti.PDE.parabolicOscillation_fin2_witness`: the
  `N + 1` Evans–Krylov test functions `(-∂_t u, {D²_{γ_k γ_k} u})`, their oscillation on
  space-time cylinders, and a nontrivial `n = 2` witness.
* `TauCeti.PDE.exists_evansKrylov_oscillation_contraction`: local oscillation contraction combining
  the matrix cone lemma (`exists_rankOne_cone_decomposition`) with the parabolic Krylov–Safonov
  weak Harnack inequality (`parabolic_weak_harnack`).
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix MeasureTheory Metric Set Topology
open PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open scoped ContDiff Matrix.Norms.Elementwise RealInnerProductSpace

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev Jet5 (n : ℕ) := Euc n × ℝ × ℝ × Euc n × Mat n

variable {n : ℕ}

private lemma natCast_le_infty_ho (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by simp

private lemma continuous_finset_sum_ho {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : X ↦ (0 : ℝ)))
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Evans–Krylov test functions and parabolic oscillation -/

/-- The `N + 1` Evans–Krylov functions: index `0` is `-∂_t u`, and index `k.succ` is the
directional second derivative `quadForm (D² u) (γ k)`. -/
def evansKrylovFuncs {N : ℕ} (γ : Fin N → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    Fin (N + 1) → EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
  Fin.cons (fun z ↦ -deriv (u z.1) z.2)
    (fun k z ↦ quadForm (hessianMatrix (fun y ↦ u y z.2) z.1) (γ k))

/-- Index `0` of `evansKrylovFuncs` is `-∂_t u`. -/
@[simp] theorem evansKrylovFuncs_zero {N : ℕ} (γ : Fin N → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    evansKrylovFuncs γ u 0 z = -deriv (u z.1) z.2 := by
  rfl

/-- Successor indices of `evansKrylovFuncs` are the directional second derivatives
`quadForm (D² u) (γ k)`. -/
@[simp] theorem evansKrylovFuncs_succ {N : ℕ} (γ : Fin N → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : Fin N) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    evansKrylovFuncs γ u k.succ z = quadForm (hessianMatrix (fun y ↦ u y z.2) z.1) (γ k) := by
  rfl

/-- Oscillation `sup_S f - inf_S f` of a real-valued space-time function `f` on `S`. -/
def parabolicOscillation (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)) : ℝ :=
  sSup (f '' S) - sInf (f '' S)

/-- Defining formula for `parabolicOscillation`. -/
theorem parabolicOscillation_def (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)) :
    parabolicOscillation f S = sSup (f '' S) - sInf (f '' S) := by
  rfl

/-- `parabolicOscillation` is nonnegative for bounded functions on nonempty sets. -/
theorem parabolicOscillation_nonneg {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hS : S.Nonempty)
    (hbdd_hi : BddAbove (f '' S)) (hbdd_lo : BddBelow (f '' S)) :
    0 ≤ parabolicOscillation f S := by
  rw [parabolicOscillation_def, sub_nonneg]
  rcases hS with ⟨z, hz⟩
  exact (csInf_le hbdd_lo (mem_image_of_mem f hz)).trans
    (le_csSup hbdd_hi (mem_image_of_mem f hz))

/-- Two-point difference bound in terms of `parabolicOscillation`. -/
theorem abs_sub_le_parabolicOscillation {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hbdd_hi : BddAbove (f '' S))
    (hbdd_lo : BddBelow (f '' S)) {z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ}
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) :
    |f z₁ - f z₂| ≤ parabolicOscillation f S := by
  rw [parabolicOscillation_def, abs_le]
  have h1hi : f z₁ ≤ sSup (f '' S) := le_csSup hbdd_hi (mem_image_of_mem f hz₁)
  have h1lo : sInf (f '' S) ≤ f z₁ := csInf_le hbdd_lo (mem_image_of_mem f hz₁)
  have h2hi : f z₂ ≤ sSup (f '' S) := le_csSup hbdd_hi (mem_image_of_mem f hz₂)
  have h2lo : sInf (f '' S) ≤ f z₂ := csInf_le hbdd_lo (mem_image_of_mem f hz₂)
  constructor <;> linarith

/-- Upper bound on `parabolicOscillation` from a uniform pairwise difference bound. -/
theorem parabolicOscillation_le_of_forall_abs_sub_le {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hS : S.Nonempty) {C : ℝ}
    (hC : ∀ z₁ ∈ S, ∀ z₂ ∈ S, |f z₁ - f z₂| ≤ C) :
    parabolicOscillation f S ≤ C := by
  rw [parabolicOscillation_def, sub_le_iff_le_add]
  refine csSup_le (hS.image f) ?_
  rintro _ ⟨z₁, hz₁, rfl⟩
  have hinf : f z₁ - C ≤ sInf (f '' S) := by
    refine le_csInf (hS.image f) ?_
    rintro _ ⟨z₂, hz₂, rfl⟩
    linarith [(abs_le.mp (hC z₁ hz₁ z₂ hz₂)).2]
  linarith

/-- Monotonicity of `parabolicOscillation` under set inclusion. -/
theorem parabolicOscillation_mono {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hsub : S₁ ⊆ S₂) (hS₁ : S₁.Nonempty)
    (hbdd_hi : BddAbove (f '' S₂)) (hbdd_lo : BddBelow (f '' S₂)) :
    parabolicOscillation f S₁ ≤ parabolicOscillation f S₂ := by
  rw [parabolicOscillation_def, parabolicOscillation_def]
  have hsup : sSup (f '' S₁) ≤ sSup (f '' S₂) :=
    csSup_le_csSup hbdd_hi (hS₁.image f) (image_mono hsub)
  have hinf : sInf (f '' S₂) ≤ sInf (f '' S₁) :=
    csInf_le_csInf hbdd_lo (hS₁.image f) (image_mono hsub)
  linarith

/-- `parabolicOscillation` vanishes on constant functions over nonempty sets. -/
@[simp] theorem parabolicOscillation_const {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hS : S.Nonempty) (c : ℝ) :
    parabolicOscillation (fun _ ↦ c) S = 0 := by
  rw [parabolicOscillation_def, hS.image_const, csSup_singleton, csInf_singleton, sub_self]

/-- Concrete nontrivial (`n = 2`) witness for `parabolicOscillation`: on the two-point set
`{(0, 0), (0, 1)}`, a constant function has oscillation `0` while the time coordinate `fun z ↦ z.2`
has oscillation `1`. -/
theorem parabolicOscillation_fin2_witness :
    let S : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {(0, 0), (0, 1)}
    parabolicOscillation (fun _ ↦ (3 : ℝ)) S = 0 ∧
      parabolicOscillation (fun z ↦ z.2) S = 1 := by
  intro S
  refine ⟨parabolicOscillation_const ⟨(0, 0), by simp [S]⟩ 3, ?_⟩
  rw [parabolicOscillation_def]
  have himg : (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.2) '' S = {(0 : ℝ), 1} := by
    simp [S]
  rw [himg, csSup_pair, csInf_pair]
  norm_num

/-! ### Elementary `L^{p₀}` subadditivity and modular contraction steps -/

private lemma rpow_add_le_rpow_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  by_cases ha0 : a = 0
  · subst ha0; simp [Real.zero_rpow hp0.ne']
  by_cases hb0 : b = 0
  · subst hb0; simp [Real.zero_rpow hp0.ne']
  have hab : 0 < a + b :=
    add_pos (lt_of_le_of_ne ha (Ne.symm ha0)) (lt_of_le_of_ne hb (Ne.symm hb0))
  have h1 : a / (a + b) ≤ (a / (a + b)) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hab)
      ((div_le_one hab).mpr (by linarith)) hp1
  have h2 : b / (a + b) ≤ (b / (a + b)) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hab)
      ((div_le_one hab).mpr (by linarith)) hp1
  have hsum : 1 ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
    have h1eq : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab.ne']
    linarith
  rw [Real.div_rpow ha hab.le, Real.div_rpow hb hab.le, ← add_div,
    one_le_div (Real.rpow_pos_of_pos hab p)] at hsum
  exact hsum

private lemma rpow_finset_sum_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} {p : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (rpow_add_le_rpow_add_rpow hfa hfs hp0 hp1).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma sum_rpow_le_card_rpow_mul_sum {K : ℕ} (hK : 0 < K) {f : Fin K → ℝ} {q : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hq : 0 < q) :
    (∑ i : Fin K, f i) ^ q ≤ (K : ℝ) ^ q * ∑ i : Fin K, (f i) ^ q := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ f hne
  have hle : ∑ i : Fin K, f i ≤ (K : ℝ) * f i₀ := by
    calc ∑ i : Fin K, f i ≤ ∑ _i : Fin K, f i₀ := Finset.sum_le_sum fun i hi ↦ hi₀ i hi
      _ = (K : ℝ) * f i₀ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  calc (∑ i : Fin K, f i) ^ q
      ≤ ((K : ℝ) * f i₀) ^ q :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ hf i) hle hq.le
    _ = (K : ℝ) ^ q * (f i₀) ^ q := Real.mul_rpow hK_nn (hf i₀)
    _ ≤ (K : ℝ) ^ q * ∑ i : Fin K, (f i) ^ q :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (hf i) q) (Finset.mem_univ i₀))
          (Real.rpow_nonneg hK_nn q)

private lemma add_rpow_le_two_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  have hle : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hmax : (max a b) ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha q]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb q]
  calc (a + b) ^ q ≤ (2 * max a b) ^ q := Real.rpow_le_rpow (add_nonneg ha hb) hle hq.le
    _ = (2 : ℝ) ^ q * (max a b) ^ q := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
    _ ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := mul_le_mul_of_nonneg_left hmax (by positivity)

private lemma parabolicTimeScale_lt_two_mul_n (hn : 0 < n) {Lam₁ : ℝ} (hLam₁ : 0 < Lam₁) :
    parabolicTimeScale n Lam₁ < 2 * (n : ℝ) := by
  rw [parabolicTimeScale_eq, parabolicBarrierHeight_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : 4 < 8 * (n : ℝ) * Lam₁ + 4 := by nlinarith
  rw [mul_one_div, div_lt_iff₀ (by linarith)]
  nlinarith

private lemma frozen_jet_dist_le {Lam₁ M₂ r : ℝ} {u : Euc n → ℝ → ℝ} {x_c : Euc n} {t_c : ℝ}
    (hn : 0 < n) (hLam₁ : 0 < Lam₁) (hM₂ : 0 ≤ M₂) (hr : 0 < r) (hr1 : r ≤ 1)
    (hu_sm : ∀ z ∈ parabolicCylinder n Lam₁ x_c t_c (2 * r), ContDiffAt ℝ ∞ (uncurry u) z)
    (hcomp_bd : ∀ z ∈ parabolicCylinder n Lam₁ x_c t_c (2 * r),
      |u z.1 z.2| ≤ M₂ ∧ ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ M₂ ∧ |deriv (u z.1) z.2| ≤ M₂ ∧
        (∑ i : Fin n, ∑ j : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 i j|) ≤ M₂) :
    ∀ z ∈ parabolicCylinder n Lam₁ x_c t_c (2 * r),
      dist (x_c, t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c,
        hessianMatrix (fun y ↦ u y z.2) z.1)
        (z.1, z.2, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1,
          hessianMatrix (fun y ↦ u y z.2) z.1) ≤
      ((20 * √(n : ℝ) + 64 * (n : ℝ)) +
        M₂ * (20 * √(n : ℝ) + 64 * (n : ℝ)) + 52 * M₂ * √(n : ℝ)) * r := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hh₀_lt : parabolicTimeScale n Lam₁ < 2 * (n : ℝ) := parabolicTimeScale_lt_two_mul_n hn hLam₁
  rintro ⟨x, t⟩ hxt
  have hxt' : x ∈ closedBall x_c (10 * √(n : ℝ) * (2 * r)) ∧
      t ∈ Icc (t_c - 8 * parabolicTimeScale n Lam₁ * (2 * r) ^ 2) t_c := by
    rw [parabolicCylinder_eq] at hxt; exact hxt
  have hx_b : ‖x - x_c‖ ≤ 20 * √(n : ℝ) * r := by
    have hx := hxt'.1; rw [mem_closedBall, dist_eq_norm] at hx; linarith
  have ht_b : |t - t_c| ≤ 64 * (n : ℝ) * r ^ 2 := by
    have ht := hxt'.2
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
    have hmul : 8 * parabolicTimeScale n Lam₁ * (2 * r) ^ 2 ≤ 64 * (n : ℝ) * r ^ 2 := by
      have h1 : parabolicTimeScale n Lam₁ * (32 * r ^ 2) ≤ (2 * (n : ℝ)) * (32 * r ^ 2) :=
        mul_le_mul_of_nonneg_right hh₀_lt.le (by positivity)
      linarith
    linarith [ht.1]
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have ht_lin : |t - t_c| ≤ 64 * (n : ℝ) * r :=
    ht_b.trans (by
      calc 64 * (n : ℝ) * r ^ 2 = (64 * (n : ℝ)) * r ^ 2 := rfl
        _ ≤ (64 * (n : ℝ)) * r := mul_le_mul_of_nonneg_left hr2 (by positivity))
  have hsqrt_t : √|t - t_c| ≤ 8 * √(n : ℝ) * r := by
    have hsq_eq : (8 * √(n : ℝ) * r : ℝ) = √(64 * (n : ℝ) * r ^ 2) := by
      rw [show (64 * (n : ℝ) * r ^ 2 : ℝ) = (8 * √(n : ℝ) * r) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring, Real.sqrt_sq (by positivity)]
    rw [hsq_eq]
    exact Real.sqrt_le_sqrt ht_b
  have hseg_x : ∀ s ∈ Icc (0 : ℝ) 1,
      (x_c + s • (x - x_c), t) ∈ parabolicCylinder n Lam₁ x_c t_c (2 * r) := fun s hs ↦ by
    rw [parabolicCylinder_eq]
    refine ⟨?_, hxt'.2⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (by linarith)
  have hseg_t : ∀ τ ∈ uIcc t t_c,
      (x_c, τ) ∈ parabolicCylinder n Lam₁ x_c t_c (2 * r) := fun τ hτ ↦ by
    have hτ' : τ ∈ Icc t t_c := by rwa [uIcc_of_le hxt'.2.2] at hτ
    rw [parabolicCylinder_eq]
    exact ⟨mem_closedBall_self (by positivity), hxt'.2.1.trans hτ'.1, hτ'.2⟩
  have hbox_t : closedBall x_c (√|t - t_c|) ×ˢ uIcc t t_c ⊆
      parabolicCylinder n Lam₁ x_c t_c (2 * r) := by
    rintro ⟨y, τ⟩ ⟨hy, hτ⟩
    have hτ' : τ ∈ Icc t t_c := by rwa [uIcc_of_le hxt'.2.2] at hτ
    rw [parabolicCylinder_eq]
    refine ⟨?_, hxt'.2.1.trans hτ'.1, hτ'.2⟩
    rw [mem_closedBall] at hy ⊢; linarith [hsqrt_t, mul_nonneg hsqn_pos.le hr.le]
  have hu_diff : |u x t - u x_c t_c| ≤ M₂ * (20 * √(n : ℝ) + 64 * (n : ℝ)) * r := by
    have h1 : |u x t - u x_c t| ≤ M₂ * ‖x - x_c‖ :=
      abs_val_sub_space_le (f := fun y ↦ u y t)
        (fun s hs ↦ ((hu_sm (x_c + s • (x - x_c), t) (hseg_x s hs)).comp (x_c + s • (x - x_c))
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp))
        (fun s hs ↦ (hcomp_bd (x_c + s • (x - x_c), t) (hseg_x s hs)).2.1)
    have h2 : |u x_c t - u x_c t_c| ≤ M₂ * |t - t_c| :=
      abs_val_sub_time_le (f := u x_c)
        (fun τ hτ ↦ ((hu_sm (x_c, τ) (hseg_t τ hτ)).comp τ
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
        (fun τ hτ ↦ (hcomp_bd (x_c, τ) (hseg_t τ hτ)).2.2.1)
    have htri : |u x t - u x_c t_c| ≤ |u x t - u x_c t| + |u x_c t - u x_c t_c| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (u x t - u x_c t) (u x_c t - u x_c t_c)
    have h1' : M₂ * ‖x - x_c‖ ≤ M₂ * (20 * √(n : ℝ) * r) := mul_le_mul_of_nonneg_left hx_b hM₂
    have h2' : M₂ * |t - t_c| ≤ M₂ * (64 * (n : ℝ) * r) := mul_le_mul_of_nonneg_left ht_lin hM₂
    linarith
  have hg_diff : ‖gradient (fun y ↦ u y t) x - gradient (fun y ↦ u y t_c) x_c‖ ≤
      52 * M₂ * √(n : ℝ) * r := by
    have h1 : ‖gradient (fun y ↦ u y t) x - gradient (fun y ↦ u y t) x_c‖ ≤ M₂ * ‖x - x_c‖ :=
      norm_gradient_sub_space_le (f := fun y ↦ u y t) hM₂
        (fun s hs ↦ ((hu_sm (x_c + s • (x - x_c), t) (hseg_x s hs)).comp (x_c + s • (x - x_c))
          (contDiffAt_id.prodMk contDiffAt_const)).of_le (natCast_le_infty_ho 2))
        (fun s hs ↦ (hcomp_bd (x_c + s • (x - x_c), t) (hseg_x s hs)).2.2.2)
    have h2 : ‖gradient (fun y ↦ u y t) x_c - gradient (fun y ↦ u y t_c) x_c‖ ≤
        4 * M₂ * √|t - t_c| :=
      norm_gradient_sub_le_sqrt_time hM₂
        (fun w hw ↦ (hu_sm w (hbox_t hw)).of_le (natCast_le_infty_ho 2))
        (fun w hw ↦ ⟨(hcomp_bd w (hbox_t hw)).2.2.1, (hcomp_bd w (hbox_t hw)).2.2.2⟩)
    have htri : ‖gradient (fun y ↦ u y t) x - gradient (fun y ↦ u y t_c) x_c‖ ≤
        ‖gradient (fun y ↦ u y t) x - gradient (fun y ↦ u y t) x_c‖ +
        ‖gradient (fun y ↦ u y t) x_c - gradient (fun y ↦ u y t_c) x_c‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h1' : M₂ * ‖x - x_c‖ ≤ M₂ * (20 * √(n : ℝ) * r) := mul_le_mul_of_nonneg_left hx_b hM₂
    have h2' : 4 * M₂ * √|t - t_c| ≤ 4 * M₂ * (8 * √(n : ℝ) * r) :=
      mul_le_mul_of_nonneg_left hsqrt_t (by positivity)
    linarith
  have hnn1 : 0 ≤ (20 * √(n : ℝ) + 64 * (n : ℝ)) * r := by positivity
  have hnn2 : 0 ≤ M₂ * (20 * √(n : ℝ) + 64 * (n : ℝ)) * r := by positivity
  have hnn3 : 0 ≤ 52 * M₂ * √(n : ℝ) * r := by positivity
  have hnn_s : 0 ≤ 20 * √(n : ℝ) * r := by positivity
  have hnn_t : 0 ≤ 64 * (n : ℝ) * r := by positivity
  simp only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)]
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · rw [dist_comm, dist_eq_norm]; linarith
  · rw [dist_comm, Real.dist_eq]; linarith
  · rw [dist_comm, Real.dist_eq]; linarith
  · rw [dist_comm, dist_eq_norm]; linarith

private lemma osc_contraction_average_step {N : ℕ}
    {Lam₁ p₀ δ₁' δ₂' C_wh C_F L_F M₂ r h E : ℝ} {x_c : Euc n} {t_c : ℝ}
    {g : Fin (N + 1) → Euc n → ℝ → ℝ} {M M' : Fin (N + 1) → ℝ} {val : ℝ}
    (hn : 0 < n) (hLam₁ : 0 < Lam₁) (hp₀_pos : 0 < p₀) (hp₀_le1 : p₀ ≤ 1)
    (hδ₁'_pos : 0 < δ₁') (hδ₁'₂' : δ₁' ≤ δ₂') (hC_wh_pos : 0 < C_wh)
    (hC_F_nn : 0 ≤ C_F) (hLF_nn : 0 ≤ L_F) (hM₂ : 0 ≤ M₂)
    (hr : 0 < r) (hh : 0 < h) (hh_le : h ≤ r) (hE : 0 ≤ E) (hval_nn : 0 ≤ val)
    (hg_c2 : ∀ j, ∀ z ∈ parabolicCylinder n Lam₁ x_c t_c r, ContDiffAt ℝ 2 (uncurry (g j)) z)
    (hg_nn : ∀ j, ∀ z ∈ parabolicCylinder n Lam₁ x_c t_c r, 0 ≤ g j z.1 z.2)
    (hwh_all : ∀ j : Fin (N + 1),
      (⨍ z in parabolicBottomCylinder n Lam₁ x_c t_c r, (g j z.1 z.2) ^ p₀) ^ p₀⁻¹ ≤
        C_wh * ((M j - M' j) +
          if j = 0 then L_F * (1 + M₂) * r else E + 4 * C_F * (r ^ 3 / h ^ 2)))
    (hpt : ∀ z ∈ parabolicBottomCylinder n Lam₁ x_c t_c r,
      val ≤ (δ₂' / δ₁') * (∑ j : Fin (N + 1), g j z.1 z.2) +
        ((δ₂' / δ₁') * (N : ℝ) * E + (2 * C_F / δ₁') * r)) :
    val ≤ ((2 : ℝ) ^ p₀⁻¹ * (δ₂' / δ₁') * ((N + 1 : ℕ) : ℝ) ^ p₀⁻¹ * C_wh) *
        (∑ j : Fin (N + 1), (M j - M' j)) +
      ((2 : ℝ) ^ p₀⁻¹ * (δ₂' / δ₁' * (N : ℝ) + 2 * C_F / δ₁') +
        ((2 : ℝ) ^ p₀⁻¹ * (δ₂' / δ₁') * ((N + 1 : ℕ) : ℝ) ^ p₀⁻¹ * C_wh) *
          ((N : ℝ) + L_F * (1 + M₂) + (N : ℝ) * (4 * C_F))) * (E + r ^ 3 / h ^ 2) := by
  let Qbot := parabolicBottomCylinder n Lam₁ x_c t_c r
  let K_p0 : ℝ := (2 : ℝ) ^ p₀⁻¹ * (δ₂' / δ₁') * ((N + 1 : ℕ) : ℝ) ^ p₀⁻¹
  let C₃ : ℝ := K_p0 * C_wh
  let R_err : ℝ := (δ₂' / δ₁') * (N : ℝ) * E + (2 * C_F / δ₁') * r
  have hQbot_sub_Q1 : Qbot ⊆ parabolicCylinder n Lam₁ x_c t_c r :=
    parabolicBottomCylinder_subset hn hLam₁ x_c hr
  have hh₀_pos : 0 < parabolicTimeScale n Lam₁ := parabolicTimeScale_pos hn hLam₁
  have hQbot_meas_ne0 : volume Qbot ≠ 0 := by
    dsimp only [Qbot]
    rw [volume_parabolicBottomCylinder n Lam₁ x_c hr]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hr (n + 2)) hh₀_pos)).ne'
  have hQbot_meas_top : volume Qbot ≠ ⊤ := by
    dsimp only [Qbot]
    rw [volume_parabolicBottomCylinder n Lam₁ x_c hr]; exact ENNReal.ofReal_ne_top
  have hδ_ratio : 0 ≤ δ₂' / δ₁' := div_nonneg (hδ₁'_pos.le.trans hδ₁'₂') hδ₁'_pos.le
  have hRerr_nn : 0 ≤ R_err := by dsimp only [R_err]; positivity
  have hpt_rpow : ∀ z ∈ Qbot,
      val ^ p₀ ≤ (δ₂' / δ₁') ^ p₀ * (∑ j : Fin (N + 1), (g j z.1 z.2) ^ p₀) + R_err ^ p₀ := by
    intro z hz
    have hsum_nn : 0 ≤ ∑ j : Fin (N + 1), g j z.1 z.2 :=
      Finset.sum_nonneg fun j _ ↦ hg_nn j z (hQbot_sub_Q1 hz)
    calc val ^ p₀
        ≤ ((δ₂' / δ₁') * (∑ j, g j z.1 z.2) + R_err) ^ p₀ :=
          Real.rpow_le_rpow hval_nn (hpt z hz) hp₀_pos.le
      _ ≤ ((δ₂' / δ₁') * (∑ j, g j z.1 z.2)) ^ p₀ + R_err ^ p₀ :=
          rpow_add_le_rpow_add_rpow (mul_nonneg hδ_ratio hsum_nn) hRerr_nn hp₀_pos hp₀_le1
      _ = (δ₂' / δ₁') ^ p₀ * (∑ j, g j z.1 z.2) ^ p₀ + R_err ^ p₀ := by
          rw [Real.mul_rpow hδ_ratio hsum_nn]
      _ ≤ (δ₂' / δ₁') ^ p₀ * (∑ j, (g j z.1 z.2) ^ p₀) + R_err ^ p₀ := by
          gcongr
          exact rpow_finset_sum_le Finset.univ
            (fun j _ ↦ hg_nn j z (hQbot_sub_Q1 hz)) hp₀_pos hp₀_le1
  have hint_g : ∀ j : Fin (N + 1), IntegrableOn (fun z : Euc n × ℝ ↦ (g j z.1 z.2) ^ p₀) Qbot :=
    fun j ↦ integrableOn_rpow_parabolicBottomCylinder hn hLam₁ hr hp₀_pos (hg_c2 j)
  have hint_sum : IntegrableOn
      (fun z : Euc n × ℝ ↦ ∑ j : Fin (N + 1), (g j z.1 z.2) ^ p₀) Qbot := by
    have haux : ∀ s : Finset (Fin (N + 1)),
        IntegrableOn (fun z : Euc n × ℝ ↦ ∑ j ∈ s, (g j z.1 z.2) ^ p₀) Qbot := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hrew : (fun z : Euc n × ℝ ↦ ∑ j ∈ insert a s, (g j z.1 z.2) ^ p₀) =
            fun z ↦ (g a z.1 z.2) ^ p₀ + ∑ j ∈ s, (g j z.1 z.2) ^ p₀ := by
          funext z; exact Finset.sum_insert ha
        rw [hrew]; exact (hint_g a).add ih
    exact haux Finset.univ
  have hint_const : ∀ c : ℝ, IntegrableOn (fun _ : Euc n × ℝ ↦ c) Qbot := fun c ↦
    integrableOn_const (hs := hQbot_meas_top)
  have hQbot_meas : MeasurableSet Qbot := measurableSet_parabolicBottomCylinder n Lam₁ x_c hr
  have havg_ineq : val ^ p₀ ≤
      (δ₂' / δ₁') ^ p₀ * (∑ j : Fin (N + 1), ⨍ z in Qbot, (g j z.1 z.2) ^ p₀) + R_err ^ p₀ := by
    have h1 : ⨍ _z in Qbot, val ^ p₀ ≤
        ⨍ z in Qbot,
          ((δ₂' / δ₁') ^ p₀ * (∑ j : Fin (N + 1), (g j z.1 z.2) ^ p₀) + R_err ^ p₀) := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
      exact setIntegral_mono_on (hint_const _)
        ((hint_sum.const_mul _).add (hint_const _)) hQbot_meas hpt_rpow
    have h2 : ⨍ _z in Qbot, val ^ p₀ = val ^ p₀ :=
      setAverage_const hQbot_meas_ne0 hQbot_meas_top _
    have h3 : ⨍ z in Qbot,
          ((δ₂' / δ₁') ^ p₀ * (∑ j : Fin (N + 1), (g j z.1 z.2) ^ p₀) + R_err ^ p₀) =
        (δ₂' / δ₁') ^ p₀ * (∑ j : Fin (N + 1), ⨍ z in Qbot, (g j z.1 z.2) ^ p₀) + R_err ^ p₀ := by
      rw [setAverage_fun_add (hint_sum.const_mul _) (hint_const _),
        setAverage_const hQbot_meas_ne0 hQbot_meas_top]
      congr 1
      rw [average_const_mul]
      congr 1
      exact setAverage_fun_finsetSum fun j _ ↦ hint_g j
    linarith
  have havg_nn : ∀ j : Fin (N + 1), 0 ≤ ⨍ z in Qbot, (g j z.1 z.2) ^ p₀ := fun j ↦ by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (setIntegral_nonneg hQbot_meas fun z hz ↦ Real.rpow_nonneg (hg_nn j z (hQbot_sub_Q1 hz)) p₀)
  have hinv_pos : 0 < p₀⁻¹ := inv_pos.mpr hp₀_pos
  have hstep_inv : val ≤
      K_p0 * (∑ j : Fin (N + 1), (⨍ z in Qbot, (g j z.1 z.2) ^ p₀) ^ p₀⁻¹) +
      (2 : ℝ) ^ p₀⁻¹ * R_err := by
    have h1 : val = (val ^ p₀) ^ p₀⁻¹ := (Real.rpow_rpow_inv hval_nn hp₀_pos.ne').symm
    rw [h1]
    calc (val ^ p₀) ^ p₀⁻¹
        ≤ ((δ₂' / δ₁') ^ p₀ * (∑ j, ⨍ z in Qbot, (g j z.1 z.2) ^ p₀) + R_err ^ p₀) ^ p₀⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg hval_nn p₀) havg_ineq hinv_pos.le
      _ ≤ (2 : ℝ) ^ p₀⁻¹ *
            (((δ₂' / δ₁') ^ p₀ * (∑ j, ⨍ z in Qbot, (g j z.1 z.2) ^ p₀)) ^ p₀⁻¹ +
              (R_err ^ p₀) ^ p₀⁻¹) :=
          add_rpow_le_two_rpow
            (mul_nonneg (Real.rpow_nonneg hδ_ratio p₀) (Finset.sum_nonneg fun j _ ↦ havg_nn j))
            (Real.rpow_nonneg hRerr_nn p₀) hinv_pos
      _ = (2 : ℝ) ^ p₀⁻¹ *
            ((δ₂' / δ₁') * (∑ j, ⨍ z in Qbot, (g j z.1 z.2) ^ p₀) ^ p₀⁻¹ + R_err) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hδ_ratio p₀)
              (Finset.sum_nonneg fun j _ ↦ havg_nn j),
            Real.rpow_rpow_inv hδ_ratio hp₀_pos.ne', Real.rpow_rpow_inv hRerr_nn hp₀_pos.ne']
      _ ≤ (2 : ℝ) ^ p₀⁻¹ *
            ((δ₂' / δ₁') * (((N + 1 : ℕ) : ℝ) ^ p₀⁻¹ *
              ∑ j, (⨍ z in Qbot, (g j z.1 z.2) ^ p₀) ^ p₀⁻¹) + R_err) := by
          gcongr
          exact sum_rpow_le_card_rpow_mul_sum (Nat.succ_pos N) havg_nn hinv_pos
      _ = K_p0 * (∑ j, (⨍ z in Qbot, (g j z.1 z.2) ^ p₀) ^ p₀⁻¹) + (2 : ℝ) ^ p₀⁻¹ * R_err := by
          dsimp only [K_p0]; ring
  have hsum_wh : ∑ j : Fin (N + 1), (⨍ z in Qbot, (g j z.1 z.2) ^ p₀) ^ p₀⁻¹ ≤
      C_wh * ((∑ j : Fin (N + 1), (M j - M' j)) +
        L_F * (1 + M₂) * r + (N : ℝ) * (E + 4 * C_F * (r ^ 3 / h ^ 2))) := by
    calc ∑ j : Fin (N + 1), (⨍ z in Qbot, (g j z.1 z.2) ^ p₀) ^ p₀⁻¹
        ≤ ∑ j : Fin (N + 1), C_wh * ((M j - M' j) +
            if j = 0 then L_F * (1 + M₂) * r else E + 4 * C_F * (r ^ 3 / h ^ 2)) :=
          Finset.sum_le_sum fun j _ ↦ hwh_all j
      _ = C_wh * ((∑ j : Fin (N + 1), (M j - M' j)) +
            ∑ j : Fin (N + 1),
              if j = 0 then L_F * (1 + M₂) * r else E + 4 * C_F * (r ^ 3 / h ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = C_wh * ((∑ j : Fin (N + 1), (M j - M' j)) +
            L_F * (1 + M₂) * r + (N : ℝ) * (E + 4 * C_F * (r ^ 3 / h ^ 2))) := by
          congr 1
          have hsum_if : (∑ j : Fin (N + 1),
              if j = 0 then L_F * (1 + M₂) * r else E + 4 * C_F * (r ^ 3 / h ^ 2)) =
              L_F * (1 + M₂) * r + (N : ℝ) * (E + 4 * C_F * (r ^ 3 / h ^ 2)) := by
            rw [Fin.sum_univ_succ]
            simp only [↓reduceIte, Fin.succ_ne_zero, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
          rw [hsum_if]; ring
  have hr_le_r3h2 : r ≤ r ^ 3 / h ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hh)]
    have hh2 : h ^ 2 ≤ r ^ 2 := by nlinarith
    have hmul : r * h ^ 2 ≤ r * r ^ 2 := mul_le_mul_of_nonneg_left hh2 hr.le
    linarith [show r * r ^ 2 = r ^ 3 by ring]
  have hKp0_nn : 0 ≤ K_p0 := by dsimp only [K_p0]; positivity
  have hC₃_nn : 0 ≤ C₃ := mul_nonneg hKp0_nn hC_wh_pos.le
  have h2p_nn : 0 ≤ (2 : ℝ) ^ p₀⁻¹ := by positivity
  have hcoef_nn : 0 ≤ C₃ * (L_F * (1 + M₂)) + (2 : ℝ) ^ p₀⁻¹ * (2 * C_F / δ₁') := by positivity
  have hstep1 : val ≤ C₃ * (∑ j, (M j - M' j)) +
      (C₃ * (N : ℝ) + (2 : ℝ) ^ p₀⁻¹ * (δ₂' / δ₁' * (N : ℝ))) * E +
      (C₃ * (L_F * (1 + M₂)) + (2 : ℝ) ^ p₀⁻¹ * (2 * C_F / δ₁')) * r +
      C₃ * ((N : ℝ) * (4 * C_F)) * (r ^ 3 / h ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hsum_wh hKp0_nn
    have h1 := hstep_inv.trans (add_le_add hm le_rfl)
    refine h1.trans_eq ?_
    dsimp only [C₃, R_err]; ring
  have hstep2 : (C₃ * (L_F * (1 + M₂)) + (2 : ℝ) ^ p₀⁻¹ * (2 * C_F / δ₁')) * r ≤
      (C₃ * (L_F * (1 + M₂)) + (2 : ℝ) ^ p₀⁻¹ * (2 * C_F / δ₁')) * (r ^ 3 / h ^ 2) :=
    mul_le_mul_of_nonneg_left hr_le_r3h2 hcoef_nn
  let C₄ : ℝ := (2 : ℝ) ^ p₀⁻¹ * (δ₂' / δ₁' * (N : ℝ) + 2 * C_F / δ₁') +
    C₃ * ((N : ℝ) + L_F * (1 + M₂) + (N : ℝ) * (4 * C_F))
  have hE_coef : C₃ * (N : ℝ) + (2 : ℝ) ^ p₀⁻¹ * (δ₂' / δ₁' * (N : ℝ)) ≤ C₄ := by
    dsimp only [C₄]
    have hrem : 0 ≤ (2 : ℝ) ^ p₀⁻¹ * (2 * C_F / δ₁') +
        C₃ * (L_F * (1 + M₂) + (N : ℝ) * (4 * C_F)) := by positivity
    linarith
  have hr_coef : (C₃ * (L_F * (1 + M₂)) + (2 : ℝ) ^ p₀⁻¹ * (2 * C_F / δ₁')) +
      C₃ * ((N : ℝ) * (4 * C_F)) ≤ C₄ := by
    dsimp only [C₄]
    have hrem : 0 ≤ (2 : ℝ) ^ p₀⁻¹ * (δ₂' / δ₁' * (N : ℝ)) + C₃ * (N : ℝ) := by positivity
    linarith
  have hE_mul := mul_le_mul_of_nonneg_right hE_coef hE
  have hr_mul := mul_le_mul_of_nonneg_right hr_coef (by positivity : 0 ≤ r ^ 3 / h ^ 2)
  change val ≤ C₃ * (∑ j, (M j - M' j)) + C₄ * (E + r ^ 3 / h ^ 2)
  linarith

private lemma osc_contraction_algebra {N : ℕ} {C₃ C₄ K₁ err : ℝ}
    {M m M' m' : Fin (N + 1) → ℝ}
    (hK₁_ge2 : 2 ≤ K₁) (hK₁_c : ((N + 1 : ℕ) : ℝ) * C₃ ≤ K₁)
    (hM_ge_M' : ∀ j, 0 ≤ M j - M' j) (hm'_ge_m : ∀ j, 0 ≤ m' j - m j)
    (hMi_bound : ∀ i₀ : Fin (N + 1),
      M i₀ - m' i₀ ≤ C₃ * (∑ j : Fin (N + 1), (M j - M' j)) + C₄ * err) :
    ∑ j : Fin (N + 1), (M' j - m' j) ≤
      ((K₁ - 1) / K₁) * (∑ j : Fin (N + 1), (M j - m j)) +
        ((((N + 1 : ℕ) : ℝ) * C₄) / K₁) * err := by
  have hK₁_pos : 0 < K₁ := by linarith
  have h1 : ∑ i₀ : Fin (N + 1), (M i₀ - m i₀) =
      (∑ i₀ : Fin (N + 1), (M i₀ - m' i₀)) + (∑ i₀ : Fin (N + 1), (m' i₀ - m i₀)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i₀ : Fin (N + 1), (M i₀ - m' i₀) ≤
      (((N + 1 : ℕ) : ℝ) * C₃) * (∑ j : Fin (N + 1), (M j - M' j)) +
        ((N + 1 : ℕ) : ℝ) * C₄ * err := by
    calc ∑ i₀ : Fin (N + 1), (M i₀ - m' i₀)
        ≤ ∑ _i₀ : Fin (N + 1), (C₃ * (∑ j, (M j - M' j)) + C₄ * err) :=
          Finset.sum_le_sum fun i₀ _ ↦ hMi_bound i₀
      _ = ((N + 1 : ℕ) : ℝ) * (C₃ * (∑ j, (M j - M' j)) + C₄ * err) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = _ := by ring
  have h3 : (∑ j : Fin (N + 1), (M j - m j)) - (∑ j : Fin (N + 1), (M' j - m' j)) =
      (∑ j : Fin (N + 1), (M j - M' j)) + (∑ j : Fin (N + 1), (m' j - m j)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hM_sum_nn : 0 ≤ ∑ j : Fin (N + 1), (M j - M' j) := Finset.sum_nonneg fun j _ ↦ hM_ge_M' j
  have hm_sum_nn : 0 ≤ ∑ j : Fin (N + 1), (m' j - m j) := Finset.sum_nonneg fun j _ ↦ hm'_ge_m j
  have hM_mul := mul_le_mul_of_nonneg_right hK₁_c hM_sum_nn
  have hm_mul : ∑ j : Fin (N + 1), (m' j - m j) ≤ K₁ * (∑ j : Fin (N + 1), (m' j - m j)) := by
    nlinarith
  have hrearr : K₁ * (∑ j : Fin (N + 1), (M' j - m' j)) ≤
      (K₁ - 1) * (∑ j : Fin (N + 1), (M j - m j)) + ((N + 1 : ℕ) : ℝ) * C₄ * err := by
    nlinarith
  have hdiv : ∑ j : Fin (N + 1), (M' j - m' j) ≤
      ((K₁ - 1) * (∑ j : Fin (N + 1), (M j - m j)) + ((N + 1 : ℕ) : ℝ) * C₄ * err) / K₁ :=
    (le_div_iff₀ hK₁_pos).mpr (by linarith)
  refine hdiv.trans_eq ?_; ring

/-- **Local Evans–Krylov oscillation contraction** on backward parabolic cylinders: given
ellipticity `(lam₀, Lam₀)`, compact jet set `K_jet ⊆ Ω_jet`, and `C^{2;1}` bound `M₂`, there exist
universal unit directions `γ : Fin N → ℝ^n` with symmetric entry reconstruction weights `α`, a
small radius `r₀ ∈ (0, 1]`, a contraction factor `η ∈ (0, 1)`, and a constant `C_E ≥ 0` such that
the total oscillation of `evansKrylovFuncs γ u` contracts from `Q(2 r)` to `Q(θ_s r)` up to the
second-difference modulus `E` and `r³ / h²`. -/
theorem exists_evansKrylov_oscillation_contraction
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {lam₀ Lam₀ M₂ : ℝ}
    (hn : 0 < n) (hΩ : IsOpen Ω_jet)
    (hΩ_conv : ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x, t, z, p, R₁) ∈ Ω_jet → (x, t, z, p, R₂) ∈ Ω_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet)
    (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞
      (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hF_conc : ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet) →
      ∀ θ ∈ Icc (0 : ℝ) 1,
        (1 - θ) * F x t z p R₁ + θ * F x t z p R₂ ≤ F x t z p ((1 - θ) • R₁ + θ • R₂))
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) :
    ∃ (N : ℕ) (γ : Fin N → EuclideanSpace ℝ (Fin n)) (α : Fin n → Fin n → Fin N → ℝ)
      (r₀ η C_E : ℝ),
      0 < N ∧ (∀ k, ‖γ k‖ = 1) ∧
      (∀ i j (H : Matrix (Fin n) (Fin n) ℝ), H.IsSymm →
        H i j = ∑ k, α i j k * quadForm H (γ k)) ∧
      0 < r₀ ∧ r₀ ≤ 1 ∧ 0 < η ∧ η < 1 ∧ 0 ≤ C_E ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x_c : EuclideanSpace ℝ (Fin n)}
        {t_c r h E : ℝ},
        0 < r → r ≤ r₀ → 0 < h → h ≤ r → 0 ≤ E →
        (∀ z ∈ parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c (2 * r),
          ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ z ∈ parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c (2 * r),
          (z.1, z.2, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1,
            hessianMatrix (fun y ↦ u y z.2) z.1) ∈ K_jet) →
        (∀ z ∈ parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c (2 * r),
          deriv (u z.1) z.2 =
            F z.1 z.2 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1)
              (hessianMatrix (fun y ↦ u y z.2) z.1)) →
        (∀ z ∈ parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c (2 * r),
          IsUniformlyParabolicMatrix lam₀ Lam₀
            (matrixPartialDeriv (F z.1 z.2 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))
              (hessianMatrix (fun y ↦ u y z.2) z.1))) →
        (∀ z ∈ parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c (2 * r),
          |u z.1 z.2| + ‖gradient (fun y ↦ u y z.2) z.1‖ + |deriv (u z.1) z.2| +
            (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y z.2) z.1 i j|) ≤ M₂) →
        (∀ (k : Fin N) (z : EuclideanSpace ℝ (Fin n) × ℝ) (s : ℝ),
          z ∈ parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c r → |s| ≤ h →
          |evansKrylovFuncs γ u k.succ (z.1 + s • γ k, z.2) -
            evansKrylovFuncs γ u k.succ z| ≤ E) →
        (∑ j : Fin (N + 1),
          parabolicOscillation (evansKrylovFuncs γ u j)
            (parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c (parabolicShrinkFactor n * r))) ≤
          η * (∑ j : Fin (N + 1),
            parabolicOscillation (evansKrylovFuncs γ u j)
              (parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c (2 * r))) +
          C_E * (E + r ^ 3 / h ^ 2) := by
  let lam₁ : ℝ := lam₀ / 2
  let Lam₁ : ℝ := Lam₀ + lam₀ / 2
  have hlam₁ : 0 < lam₁ := half_pos hlam
  have hLam₁_le : lam₁ ≤ Lam₁ := by dsimp only [lam₁, Lam₁]; linarith
  have hLam₁ : 0 < Lam₁ := hlam₁.trans_le hLam₁_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn_ge1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
  have hsqn_pos : (0 : ℝ) < √(n : ℝ) := by linarith
  obtain ⟨N, γ, δ₁, δ₂, hN_pos, hδ₁_pos, hδ₁₂, hγ_norm, hdecomp, hrecon⟩ :=
    exists_rankOne_cone_decomposition (n := n) hn hlam₁ hLam₁_le
  choose α hα using hrecon
  obtain ⟨p₀, C_wh, hp₀_pos, hp₀_half, hC_wh_pos, hwh⟩ :=
    parabolic_weak_harnack (n := n) hn hlam₁ hLam₁_le
  have hp₀_le1 : p₀ ≤ 1 := hp₀_half.trans (by norm_num)
  let K_p : Set (Jet5 n) := parabolicJetSubset K_jet F lam₀ Lam₀
  have hKp_cpt : IsCompact K_p := isCompact_parabolicJetSubset hΩ hK_jet hK_sub hF_sm
  have hKp_sub : K_p ⊆ Ω_jet := (parabolicJetSubset_subset K_jet F lam₀ Lam₀).trans hK_sub
  obtain ⟨ρ_jet, L_F, L_DF, hρ_pos, hLF_nn, hLDF_nn, hthick⟩ :=
    exists_jet_thickening_constants hΩ hKp_cpt hKp_sub hF_sm
  let C_jet : ℝ := (20 * √(n : ℝ) + 64 * (n : ℝ)) +
    M₂ * (20 * √(n : ℝ) + 64 * (n : ℝ)) + 52 * M₂ * √(n : ℝ)
  have hC_jet_pos : 0 < C_jet := by dsimp only [C_jet]; positivity
  let C_F : ℝ := L_F * C_jet
  have hC_F_nn : 0 ≤ C_F := mul_nonneg hLF_nn hC_jet_pos.le
  let r₀ : ℝ := min 1 (min (ρ_jet / C_jet)
    (min (lam₀ / (2 * (n : ℝ) ^ 2 * (L_DF * C_jet + 1)))
      (parabolicMaxDrift lam₁ / (8 * √(n : ℝ) * (L_F + 1)))))
  have hr₀_pos : 0 < r₀ := by
    have hmd := parabolicMaxDrift_pos hlam₁
    dsimp only [r₀]
    exact lt_min zero_lt_one (lt_min (div_pos hρ_pos hC_jet_pos)
      (lt_min (div_pos hlam (by positivity)) (div_pos hmd (by positivity))))
  have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
  let δ₁' : ℝ := min 1 δ₁
  let δ₂' : ℝ := max 1 δ₂
  have hδ₁'_pos : 0 < δ₁' := lt_min zero_lt_one hδ₁_pos
  have hδ₁'₂' : δ₁' ≤ δ₂' := (min_le_left _ _).trans (le_max_left _ _)
  let C₃ : ℝ := (2 : ℝ) ^ p₀⁻¹ * (δ₂' / δ₁') * ((N + 1 : ℕ) : ℝ) ^ p₀⁻¹ * C_wh
  have hC₃_pos : 0 < C₃ := by dsimp only [C₃]; positivity
  let C₄ : ℝ := (2 : ℝ) ^ p₀⁻¹ * (δ₂' / δ₁' * (N : ℝ) + 2 * C_F / δ₁') +
    C₃ * ((N : ℝ) + L_F * (1 + M₂) + (N : ℝ) * (4 * C_F))
  have hC₄_nn : 0 ≤ C₄ := by dsimp only [C₄]; positivity
  let K₁ : ℝ := max 2 (((N + 1 : ℕ) : ℝ) * C₃)
  have hK₁_ge2 : 2 ≤ K₁ := le_max_left _ _
  have hK₁_pos : 0 < K₁ := by linarith
  let η : ℝ := (K₁ - 1) / K₁
  have hη_pos : 0 < η := div_pos (by linarith) hK₁_pos
  have hη_lt1 : η < 1 := (div_lt_one hK₁_pos).mpr (by linarith)
  let C_E : ℝ := (((N + 1 : ℕ) : ℝ) * C₄) / K₁
  have hC_E_nn : 0 ≤ C_E := by dsimp only [C_E]; positivity
  refine ⟨N, γ, α, r₀, η, C_E, hN_pos, hγ_norm, hα, hr₀_pos, hr₀_le1, hη_pos, hη_lt1, hC_E_nn, ?_⟩
  intro u x_c t_c r h E hr hr_le hh hh_le hE hu_sm hu_jet hu_pde hu_par hu_bd hE_mod
  have hr_le1 : r ≤ 1 := hr_le.trans hr₀_le1
  have hh₀_pos : 0 < parabolicTimeScale n Lam₁ := parabolicTimeScale_pos hn hLam₁
  let Q2 := parabolicCylinder n Lam₁ x_c t_c (2 * r)
  let Q1 := parabolicCylinder n Lam₁ x_c t_c r
  let Qbot := parabolicBottomCylinder n Lam₁ x_c t_c r
  let Qtop := parabolicTopCylinder n Lam₁ x_c t_c r
  let Qs := parabolicCylinder n Lam₁ x_c t_c (parabolicShrinkFactor n * r)
  have hQ1_sub_Q2 : Q1 ⊆ Q2 := by
    rintro ⟨x, t⟩ hxt
    dsimp only [Q1, Q2] at hxt ⊢; rw [parabolicCylinder_eq] at hxt ⊢
    rcases hxt with ⟨hx, ht⟩
    refine ⟨?_, ?_, ht.2⟩
    · rw [mem_closedBall] at hx ⊢
      have h1 : 10 * √(n : ℝ) * r ≤ 10 * √(n : ℝ) * (2 * r) := by
        have hpos : 0 ≤ 10 * √(n : ℝ) * r := by positivity
        linarith
      exact hx.trans h1
    · have h2 : 8 * parabolicTimeScale n Lam₁ * r ^ 2 ≤
          8 * parabolicTimeScale n Lam₁ * (2 * r) ^ 2 := by
        have hpos : 0 ≤ 8 * parabolicTimeScale n Lam₁ * r ^ 2 := by positivity
        linarith
      linarith [ht.1]
  have hQbot_sub_Q1 : Qbot ⊆ Q1 := parabolicBottomCylinder_subset hn hLam₁ x_c hr
  have hQtop_sub_Q1 : Qtop ⊆ Q1 := parabolicTopCylinder_subset hn hLam₁ x_c hr
  have hQs_sub_Qtop : Qs ⊆ Qtop := parabolicCylinder_shrink_subset_top hn hLam₁ x_c hr
  have hQs_sub_Q2 : Qs ⊆ Q2 := hQs_sub_Qtop.trans (hQtop_sub_Q1.trans hQ1_sub_Q2)
  have hxc_Qs : (x_c, t_c) ∈ Qs := by
    dsimp only [Qs]; rw [parabolicCylinder_eq]
    have hθ := parabolicShrinkFactor_pos hn
    have hnn : 0 ≤ 8 * parabolicTimeScale n Lam₁ * (parabolicShrinkFactor n * r) ^ 2 := by
      positivity
    exact ⟨mem_closedBall_self (by positivity), by linarith, le_rfl⟩
  have hcomp_bd : ∀ z ∈ Q2, |u z.1 z.2| ≤ M₂ ∧ ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ M₂ ∧
      |deriv (u z.1) z.2| ≤ M₂ ∧
      (∑ i : Fin n, ∑ j : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 i j|) ≤ M₂ := by
    intro z hz
    have hb := hu_bd z hz
    have h1 : 0 ≤ |u z.1 z.2| := abs_nonneg _
    have h2 : 0 ≤ ‖gradient (fun y ↦ u y z.2) z.1‖ := norm_nonneg _
    have h3 : 0 ≤ |deriv (u z.1) z.2| := abs_nonneg _
    have h4 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hjet_Kp : ∀ z ∈ Q2,
      (z.1, z.2, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1,
        hessianMatrix (fun y ↦ u y z.2) z.1) ∈ K_p := fun z hz ↦
    mem_parabolicJetSubset.mpr ⟨hu_jet z hz,
      hessianMatrix_isSymm (((hu_sm z hz).comp z.1 (contDiffAt_id.prodMk contDiffAt_const)).of_le
        (natCast_le_infty_ho 2)), hu_par z hz⟩
  have hdist_Q2 : ∀ z ∈ Q2,
      dist (x_c, t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c,
        hessianMatrix (fun y ↦ u y z.2) z.1)
        (z.1, z.2, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1,
          hessianMatrix (fun y ↦ u y z.2) z.1) ≤ C_jet * r :=
    frozen_jet_dist_le hn hLam₁ hM₂ hr hr_le1 hu_sm hcomp_bd
  let F₀ : Mat n → ℝ := F x_c t_c (u x_c t_c) (gradient (fun y ↦ u y t_c) x_c)
  let A₀ : Euc n → ℝ → Mat n := fun x t ↦
    symPart (matrixPartialDeriv F₀ (hessianMatrix (fun y ↦ u y t) x))
  have hCjet_r : C_jet * r ≤ ρ_jet := by
    have h1 := (le_div_iff₀ hC_jet_pos).mp
      (hr_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hF0_prop : ∀ z ∈ Q2,
      (x_c, t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c,
        hessianMatrix (fun y ↦ u y z.2) z.1) ∈ Ω_jet ∧
      |F₀ (hessianMatrix (fun y ↦ u y z.2) z.1) - deriv (u z.1) z.2| ≤ C_F * r ∧
      IsUniformlyParabolicMatrix lam₁ Lam₁ (A₀ z.1 z.2) := by
    intro z hz
    have hq_th := (hthick _ (hjet_Kp z hz)).1
      (x_c, t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c, hessianMatrix (fun y ↦ u y z.2) z.1)
      ((hdist_Q2 z hz).trans hCjet_r)
    refine ⟨hq_th.1, ?_, ?_⟩
    · rw [hu_pde z hz]
      exact hq_th.2.1.trans (by
        calc L_F * dist _ _ ≤ L_F * (C_jet * r) := mul_le_mul_of_nonneg_left (hdist_Q2 z hz) hLF_nn
          _ = C_F * r := by dsimp only [C_F]; ring)
    · refine isUniformlyParabolic_symPart_of_close hn (hu_par z hz) ?_
      have hr2 : r ≤ lam₀ / (2 * (n : ℝ) ^ 2 * (L_DF * C_jet + 1)) :=
        hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hden_pos : 0 < 2 * (n : ℝ) ^ 2 * (L_DF * C_jet + 1) := by positivity
      have hmul := (le_div_iff₀ hden_pos).mp hr2
      calc ‖matrixPartialDeriv F₀ (hessianMatrix (fun y ↦ u y z.2) z.1) -
              matrixPartialDeriv (F z.1 z.2 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))
                (hessianMatrix (fun y ↦ u y z.2) z.1)‖
          ≤ L_DF * dist _ _ := hq_th.2.2
        _ ≤ L_DF * (C_jet * r) := mul_le_mul_of_nonneg_left (hdist_Q2 z hz) hLDF_nn
        _ ≤ (L_DF * C_jet + 1) * r := by linarith
        _ ≤ lam₀ / (2 * (n : ℝ) ^ 2) := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ 2)]
            have heq : (L_DF * C_jet + 1) * r * (2 * (n : ℝ) ^ 2) =
                r * (2 * (n : ℝ) ^ 2 * (L_DF * C_jet + 1)) := by ring
            linarith
  let W := evansKrylovFuncs γ u
  have hW_cont : ∀ j : Fin (N + 1), ContinuousOn (W j) Q2 := by
    intro j; refine Fin.cases ?_ (fun k ↦ ?_) j
    · intro z hz
      exact (contDiffAt_deriv_slice (hu_sm z hz)).continuousAt.neg.continuousWithinAt
    · intro z hz
      have hjt := (contDiffAt_jetTuple (hu_sm z hz)).continuousAt
      have hH : ContinuousAt (fun w : Euc n × ℝ ↦ hessianMatrix (fun y ↦ u y w.2) w.1) z :=
        hjt.snd.snd.snd.snd
      have hqf : Continuous (fun M : Mat n ↦ quadForm M (γ k)) := by
        have hq_eq : (fun M : Mat n ↦ quadForm M (γ k)) =
            fun M ↦ ∑ a : Fin n, ∑ b : Fin n, M a b * γ k a * γ k b := by
          funext M; exact quadForm_eq M (γ k)
        rw [hq_eq]
        exact continuous_finset_sum_ho _ _ fun a _ ↦ continuous_finset_sum_ho _ _ fun b _ ↦
          ((((continuous_apply b).comp (continuous_apply a) : Continuous fun M : Mat n ↦ M a b).mul
            continuous_const).mul continuous_const)
      exact (hqf.continuousAt.comp hH).continuousWithinAt
  have hQ2_cpt : IsCompact Q2 := by
    dsimp only [Q2]; rw [parabolicCylinder_eq]; exact (isCompact_closedBall _ _).prod isCompact_Icc
  have hQs_cpt : IsCompact Qs := by
    dsimp only [Qs]; rw [parabolicCylinder_eq]; exact (isCompact_closedBall _ _).prod isCompact_Icc
  let M : Fin (N + 1) → ℝ := fun j ↦ sSup (W j '' Q2)
  let m : Fin (N + 1) → ℝ := fun j ↦ sInf (W j '' Q2)
  let M' : Fin (N + 1) → ℝ := fun j ↦ sSup (W j '' Qs)
  let m' : Fin (N + 1) → ℝ := fun j ↦ sInf (W j '' Qs)
  have hbdd_Q2 : ∀ j, BddAbove (W j '' Q2) ∧ BddBelow (W j '' Q2) := fun j ↦
    ⟨(hQ2_cpt.image_of_continuousOn (hW_cont j)).bddAbove,
      (hQ2_cpt.image_of_continuousOn (hW_cont j)).bddBelow⟩
  have hW_le_M : ∀ j, ∀ z ∈ Q2, W j z ≤ M j := fun j z hz ↦
    le_csSup (hbdd_Q2 j).1 (mem_image_of_mem (W j) hz)
  have hm_le_W : ∀ j, ∀ z ∈ Q2, m j ≤ W j z := fun j z hz ↦
    csInf_le (hbdd_Q2 j).2 (mem_image_of_mem (W j) hz)
  have hQs_ne : Qs.Nonempty := ⟨(x_c, t_c), hxc_Qs⟩
  have hex_max : ∀ j, ∃ z ∈ Qs, W j z = M' j := fun j ↦ by
    obtain ⟨z, hz, hmax⟩ := hQs_cpt.exists_isMaxOn hQs_ne ((hW_cont j).mono hQs_sub_Q2)
    have hbdd_Qs : BddAbove (W j '' Qs) :=
      (hQs_cpt.image_of_continuousOn ((hW_cont j).mono hQs_sub_Q2)).bddAbove
    refine ⟨z, hz, le_antisymm (le_csSup hbdd_Qs (mem_image_of_mem _ hz))
      (csSup_le (hQs_ne.image _) ?_)⟩
    rintro _ ⟨w, hw, rfl⟩; exact hmax hw
  have hex_min : ∀ j, ∃ z ∈ Qs, W j z = m' j := fun j ↦ by
    obtain ⟨z, hz, hmin⟩ := hQs_cpt.exists_isMinOn hQs_ne ((hW_cont j).mono hQs_sub_Q2)
    have hbdd_Qs : BddBelow (W j '' Qs) :=
      (hQs_cpt.image_of_continuousOn ((hW_cont j).mono hQs_sub_Q2)).bddBelow
    refine ⟨z, hz, le_antisymm (le_csInf (hQs_ne.image _) ?_)
      (csInf_le hbdd_Qs (mem_image_of_mem _ hz))⟩
    rintro _ ⟨w, hw, rfl⟩; exact hmin hw
  choose z_max hz_max_mem hz_max_eq using hex_max
  choose z_min hz_min_mem hz_min_eq using hex_min
  let v₀ : Euc n → ℝ → ℝ := fun y s ↦ M 0 + deriv (u y) s
  let w_diff : Fin N → Euc n → ℝ → ℝ := fun k y s ↦
    (u (y + h • γ k) s + u (y - h • γ k) s - 2 * u y s) / h ^ 2
  let v_k : Fin N → Euc n → ℝ → ℝ := fun k y s ↦ M k.succ - w_diff k y s
  let g : Fin (N + 1) → Euc n → ℝ → ℝ := Fin.cons v₀ v_k
  have hshift_Q2 : ∀ (k : Fin N) (z : Euc n × ℝ) (s : ℝ),
      z ∈ Q1 → |s| ≤ h → (z.1 + s • γ k, z.2) ∈ Q2 := by
    rintro k ⟨x, t⟩ s hxt hs
    dsimp only [Q1, Q2] at hxt ⊢; rw [parabolicCylinder_eq] at hxt ⊢
    rcases hxt with ⟨hx, ht⟩
    refine ⟨?_, ?_, ht.2⟩
    · rw [mem_closedBall, dist_eq_norm] at hx ⊢
      have hrew : (x + s • γ k) - x_c = (x - x_c) + s • γ k := by abel
      rw [hrew]
      have htri := norm_add_le (x - x_c) (s • γ k)
      rw [norm_smul, Real.norm_eq_abs, hγ_norm k, mul_one] at htri
      have h10 : 10 * √(n : ℝ) * r + h ≤ 10 * √(n : ℝ) * (2 * r) := by
        have h1r : r ≤ 10 * √(n : ℝ) * r := by
          have : (1 : ℝ) ≤ 10 * √(n : ℝ) := by linarith
          exact (one_mul r).symm.trans_le (mul_le_mul_of_nonneg_right this hr.le)
        linarith
      linarith
    · have h2 : 8 * parabolicTimeScale n Lam₁ * r ^ 2 ≤
          8 * parabolicTimeScale n Lam₁ * (2 * r) ^ 2 := by
        have hpos : 0 ≤ 8 * parabolicTimeScale n Lam₁ * r ^ 2 := by positivity
        linarith
      linarith [ht.1]
  have hw_mvt : ∀ (k : Fin N) (z : Euc n × ℝ), z ∈ Q1 →
      ∃ c ∈ Ioo (-h) h, w_diff k z.1 z.2 = W k.succ (z.1 + c • γ k, z.2) := by
    intro k z hz
    simp only [W, evansKrylovFuncs_succ]
    refine second_diff_eq_quadForm_hessian (f := fun y ↦ u y z.2) hh fun s hs ↦ ?_
    have hmem : (z.1 + s • γ k, z.2) ∈ Q2 := hshift_Q2 k z s hz (abs_le.mpr hs)
    exact ((hu_sm _ hmem).comp (z.1 + s • γ k)
      (contDiffAt_id.prodMk contDiffAt_const)).of_le (natCast_le_infty_ho 2)
  have hg_c2 : ∀ j, ∀ z ∈ Q1, ContDiffAt ℝ 2 (uncurry (g j)) z := by
    intro j; refine Fin.cases ?_ (fun k ↦ ?_) j
    · intro z hz
      exact (contDiffAt_const.add (contDiffAt_deriv_slice (hu_sm z (hQ1_sub_Q2 hz)))).of_le
        (natCast_le_infty_ho 2)
    · intro z hz
      have hcd0 : ContDiffAt ℝ ∞ (uncurry u) z := hu_sm z (hQ1_sub_Q2 hz)
      have hcdp : ContDiffAt ℝ ∞ (fun w : Euc n × ℝ ↦ u (w.1 + h • γ k) w.2) z :=
        (hu_sm _ (hshift_Q2 k z h hz (by rw [abs_of_pos hh]))).comp z
          ((contDiffAt_fst.add contDiffAt_const).prodMk contDiffAt_snd)
      have hcdm : ContDiffAt ℝ ∞ (fun w : Euc n × ℝ ↦ u (w.1 - h • γ k) w.2) z := by
        have hm := hshift_Q2 k z (-h) hz (by rw [abs_neg, abs_of_pos hh])
        rw [neg_smul, ← sub_eq_add_neg] at hm
        exact (hu_sm _ hm).comp z ((contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd)
      exact (contDiffAt_const.sub
        (((hcdp.add hcdm).sub (contDiffAt_const.mul hcd0)).div_const (h ^ 2))).of_le
        (natCast_le_infty_ho 2)
  have hg_nn : ∀ j, ∀ z ∈ Q1, 0 ≤ g j z.1 z.2 := by
    intro j; refine Fin.cases ?_ (fun k ↦ ?_) j
    · intro z hz
      have hle := hW_le_M 0 z (hQ1_sub_Q2 hz)
      simp only [W, evansKrylovFuncs_zero] at hle
      dsimp only [g, v₀]; rw [Fin.cons_zero]; linarith
    · intro z hz
      obtain ⟨c, hc, hce⟩ := hw_mvt k z hz
      have hmem : (z.1 + c • γ k, z.2) ∈ Q2 := hshift_Q2 k z c hz (abs_le.mpr ⟨hc.1.le, hc.2.le⟩)
      have hle := hW_le_M k.succ _ hmem
      dsimp only [g, v_k]; rw [Fin.cons_succ]; linarith
  have hwh_all : ∀ j : Fin (N + 1),
      (⨍ z in Qbot, (g j z.1 z.2) ^ p₀) ^ p₀⁻¹ ≤
        C_wh * ((M j - M' j) +
          if j = 0 then L_F * (1 + M₂) * r else E + 4 * C_F * (r ^ 3 / h ^ 2)) := by
    intro j; refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp only [↓reduceIte]
      let F_flat : Jet5 n → ℝ := fun q ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
      let a_t : Euc n → ℝ → Mat n := fun y s ↦
        matrixPartialDeriv (F y s (u y s) (gradient (fun w ↦ u w s) y))
          (hessianMatrix (fun w ↦ u w s) y)
      let b_t : Euc n → ℝ → Euc n := fun y s ↦
        ∑ i : Fin n,
          (fderiv ℝ F_flat (y, s, u y s, gradient (fun w ↦ u w s) y,
            hessianMatrix (fun w ↦ u w s) y)
            (0, 0, 0, EuclideanSpace.single i (1 : ℝ), 0)) •
            EuclideanSpace.single i (1 : ℝ)
      have htpde : ∀ z ∈ Q1, ‖b_t z.1 z.2‖ ≤ L_F ∧
          -(L_F * (1 + M₂)) ≤ deriv (v₀ z.1) z.2 -
            (∑ i, ∑ j, a_t z.1 z.2 i j * hessianMatrix (fun y ↦ v₀ y z.2) z.1 i j) -
            ⟪b_t z.1 z.2, gradient (fun y ↦ v₀ y z.2) z.1⟫ := fun z hz ↦ by
        have hz2 : z ∈ Q2 := hQ1_sub_Q2 hz
        have hz2' : z.1 ∈ closedBall x_c (10 * √(n : ℝ) * (2 * r)) ∧
            z.2 ∈ Icc (t_c - 8 * parabolicTimeScale n Lam₁ * (2 * r) ^ 2) t_c := by
          dsimp only [Q2] at hz2; rw [parabolicCylinder_eq] at hz2; exact hz2
        have hlt_ab : t_c - 8 * parabolicTimeScale n Lam₁ * (2 * r) ^ 2 < t_c := by
          have hpos : 0 < 8 * parabolicTimeScale n Lam₁ * (2 * r) ^ 2 := by positivity
          linarith
        have hth := hthick _ (hjet_Kp z hz2)
        refine ⟨hth.2.2.2, time_deriv_supersol_pde hlt_ab hz2'.2 hΩ hF_sm (hu_sm z hz2)
          (hK_sub (hu_jet z hz2))
          (fun s hs ↦ hu_pde (z.1, s) (by
            rw [parabolicCylinder_eq]; exact ⟨hz2'.1, hs⟩))
          hth.2.1 hth.2.2.1 (hcomp_bd z hz2).2.2.1⟩
      have hres := hwh (u := v₀) (a := a_t) (b := b_t) (x_c := x_c) (t_c := t_c) (r := r)
        (F₀ := L_F * (1 + M₂)) hr (by positivity)
        (fun z hz ↦ hg_c2 0 z hz) (fun z hz ↦ hg_nn 0 z hz)
        (fun z hz ↦ (isUniformlyParabolicMatrix_iff.mp (hu_par z (hQ1_sub_Q2 hz))).2.2.1)
        (fun z hz ξ ↦ by
          have hq := ((isUniformlyParabolicMatrix_iff.mp (hu_par z (hQ1_sub_Q2 hz))).2.2.2 ξ).1
          have hnn : 0 ≤ (lam₀ / 2) * ‖ξ‖ ^ 2 := by positivity
          dsimp only [lam₁]; linarith)
        (fun z hz ξ ↦ by
          have hq := ((isUniformlyParabolicMatrix_iff.mp (hu_par z (hQ1_sub_Q2 hz))).2.2.2 ξ).2
          have hnn : 0 ≤ (lam₀ / 2) * ‖ξ‖ ^ 2 := by positivity
          dsimp only [Lam₁]; linarith)
        (fun z hz ↦ by
          have hb := (htpde z hz).1
          have hr3 : r ≤ parabolicMaxDrift lam₁ / (8 * √(n : ℝ) * (L_F + 1)) :=
            hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * √(n : ℝ) * (L_F + 1))).mp hr3
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * √(n : ℝ))]
          have h1 : r * ‖b_t z.1 z.2‖ * (8 * √(n : ℝ)) ≤ r * (L_F + 1) * (8 * √(n : ℝ)) := by
            have hrb : r * ‖b_t z.1 z.2‖ ≤ r * (L_F + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hr.le
            exact mul_le_mul_of_nonneg_right hrb (by positivity)
          have h2 : r * (L_F + 1) * (8 * √(n : ℝ)) = r * (8 * √(n : ℝ) * (L_F + 1)) := by ring
          linarith)
        (fun z hz ↦ (htpde z hz).2)
        (x := (z_max 0).1) (t := (z_max 0).2) (hQs_sub_Qtop (hz_max_mem 0))
      have hv0_val : v₀ (z_max 0).1 (z_max 0).2 = M 0 - M' 0 := by
        have h0 := hz_max_eq 0
        simp only [W, evansKrylovFuncs_zero] at h0
        dsimp only [v₀]; linarith
      rw [hv0_val] at hres
      refine hres.trans (mul_le_mul_of_nonneg_left ?_ hC_wh_pos.le)
      have hr2 : r ^ 2 ≤ r := by nlinarith
      have hm := mul_le_mul_of_nonneg_right hr2 (by positivity : 0 ≤ L_F * (1 + M₂))
      linarith
    · simp only [Fin.succ_ne_zero, ↓reduceIte]
      have hres := hwh (u := v_k k) (a := A₀) (b := fun _ _ ↦ 0) (x_c := x_c) (t_c := t_c)
        (r := r) (F₀ := 4 * (C_F * r) / h ^ 2) hr (by positivity)
        (fun z hz ↦ hg_c2 k.succ z hz) (fun z hz ↦ hg_nn k.succ z hz)
        (fun z hz ↦ (isUniformlyParabolicMatrix_iff.mp (hF0_prop z (hQ1_sub_Q2 hz)).2.2).2.2.1)
        (fun z hz ξ ↦ ((isUniformlyParabolicMatrix_iff.mp
          (hF0_prop z (hQ1_sub_Q2 hz)).2.2).2.2.2 ξ).1)
        (fun z hz ξ ↦ ((isUniformlyParabolicMatrix_iff.mp
          (hF0_prop z (hQ1_sub_Q2 hz)).2.2).2.2.2 ξ).2)
        (fun _ _ ↦ by
          rw [norm_zero, mul_zero]
          exact div_nonneg (parabolicMaxDrift_pos hlam₁).le (by positivity))
        (fun z hz ↦ by
          have hz2 := hQ1_sub_Q2 hz
          have hzp := hshift_Q2 k z h hz (by rw [abs_of_pos hh])
          have hzm : (z.1 - h • γ k, z.2) ∈ Q2 := by
            have hm := hshift_Q2 k z (-h) hz (by rw [abs_neg, abs_of_pos hh])
            rwa [neg_smul, ← sub_eq_add_neg] at hm
          exact second_diff_supersol_pde hh hΩ hΩ_conv hF_sm hF_conc
            (hu_sm z hz2) (hu_sm _ hzp) (hu_sm _ hzm)
            (hF0_prop z hz2).1 (hF0_prop _ hzp).1 (hF0_prop _ hzm).1
            (hF0_prop z hz2).2.1 (hF0_prop _ hzp).2.1 (hF0_prop _ hzm).2.1)
        (x := (z_max k.succ).1) (t := (z_max k.succ).2) (hQs_sub_Qtop (hz_max_mem k.succ))
      have hvk_top : v_k k (z_max k.succ).1 (z_max k.succ).2 ≤ (M k.succ - M' k.succ) + E := by
        obtain ⟨c, hc, hce⟩ := hw_mvt k (z_max k.succ)
          (hQtop_sub_Q1 (hQs_sub_Qtop (hz_max_mem k.succ)))
        have hmod := hE_mod k (z_max k.succ) c (hQtop_sub_Q1 (hQs_sub_Qtop (hz_max_mem k.succ)))
          (abs_le.mpr ⟨hc.1.le, hc.2.le⟩)
        have hmax := hz_max_eq k.succ
        dsimp only [v_k]; rw [hce]
        linarith [(abs_le.mp hmod).1]
      refine hres.trans (mul_le_mul_of_nonneg_left ?_ hC_wh_pos.le)
      have halg : r ^ 2 * (4 * (C_F * r) / h ^ 2) = 4 * C_F * (r ^ 3 / h ^ 2) := by ring
      linarith
  have hMi_bound : ∀ i₀ : Fin (N + 1),
      M i₀ - m' i₀ ≤ C₃ * (∑ j : Fin (N + 1), (M j - M' j)) + C₄ * (E + r ^ 3 / h ^ 2) := by
    intro i₀
    let z' := z_min i₀
    have hz'_Q2 : z' ∈ Q2 := hQs_sub_Q2 (hz_min_mem i₀)
    have hL_nn : 0 ≤ M i₀ - m' i₀ := by
      rw [← hz_min_eq i₀]; linarith [hW_le_M i₀ z' hz'_Q2]
    refine osc_contraction_average_step hn hLam₁ hp₀_pos hp₀_le1 hδ₁'_pos hδ₁'₂' hC_wh_pos
      hC_F_nn hLF_nn hM₂ hr hh hh_le hE hL_nn hg_c2 hg_nn hwh_all fun z hz ↦ ?_
    have hz1 : z ∈ Q1 := hQbot_sub_Q1 hz
    have hz2 : z ∈ Q2 := hQ1_sub_Q2 hz1
    let R := hessianMatrix (fun y ↦ u y z.2) z.1
    let R' := hessianMatrix (fun y ↦ u y z'.2) z'.1
    have hR_s : R.IsSymm := (mem_parabolicJetSubset.mp (hjet_Kp z hz2)).2.1
    have hR'_s : R'.IsSymm := (mem_parabolicJetSubset.mp (hjet_Kp z' hz'_Q2)).2.1
    have hF0_diff : DifferentiableAt ℝ F₀ R := by
      have hΩR := (hF0_prop z hz2).1
      have hflat := ((hF_sm _ hΩR).contDiffAt (hΩ.mem_nhds hΩR)).differentiableAt (by simp)
      have hmap : DifferentiableAt ℝ
          (fun M : Mat n ↦ (x_c, t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c, M)) R :=
        (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
          ((differentiableAt_const _).prodMk
            ((differentiableAt_const _).prodMk differentiableAt_id)))
      change DifferentiableAt ℝ ((fun q : Jet5 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ∘
        fun M : Mat n ↦ (x_c, t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c, M)) R
      exact hflat.comp R hmap
    have hfo := concave_first_order_le hF0_diff hR_s hR'_s
      (hF_conc _ _ _ _ R R' hR_s hR'_s (hΩ_conv _ _ _ _ R R' hR_s hR'_s
        (hF0_prop z hz2).1 (hF0_prop z' hz'_Q2).1))
    have hA_par := isUniformlyParabolicMatrix_iff.mp (hF0_prop z hz2).2.2
    obtain ⟨c, hc_bd, hc_eq⟩ := hdecomp (A₀ z.1 z.2) hA_par.2.2.1 (fun ξ ↦ by
      simpa only [quadForm_eq] using hA_par.2.2.2 ξ)
    have htr_c : ∑ a : Fin n, ∑ b : Fin n, A₀ z.1 z.2 a b * (R' - R) a b =
        ∑ k : Fin N, c k * (W k.succ z' - W k.succ z) := by
      calc ∑ a : Fin n, ∑ b : Fin n, A₀ z.1 z.2 a b * (R' - R) a b
          = ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin N,
              c k * (γ k a * γ k b) * (R' a b - R a b) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
              rw [hc_eq a b, Finset.sum_mul, Matrix.sub_apply]
        _ = ∑ k : Fin N, ∑ a : Fin n, ∑ b : Fin n,
              c k * (γ k a * γ k b) * (R' a b - R a b) := by
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = ∑ k : Fin N, c k * (W k.succ z' - W k.succ z) :=
            Finset.sum_congr rfl fun k _ ↦ by
              simp only [W, evansKrylovFuncs_succ, quadForm_eq, ← Finset.sum_sub_distrib,
                Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
                dsimp only [R', R]; ring
    have hdt_diff : -(W 0 z' - W 0 z) - 2 * C_F * r ≤ F₀ R' - F₀ R := by
      rcases abs_le.mp (hF0_prop z hz2).2.1 with ⟨_, hzu⟩
      rcases abs_le.mp (hF0_prop z' hz'_Q2).2.1 with ⟨hz'l, _⟩
      simp only [W, evansKrylovFuncs_zero]; linarith
    let c_ext : Fin (N + 1) → ℝ := Fin.cons 1 c
    have hc_ext_bd : ∀ j : Fin (N + 1), δ₁' ≤ c_ext j ∧ c_ext j ≤ δ₂' := fun j ↦
      Fin.cases ⟨min_le_left _ _, le_max_left _ _⟩
        (fun k ↦ ⟨(min_le_right _ _).trans (hc_bd k).1, (hc_bd k).2.trans (le_max_right _ _)⟩) j
    have hsum_ineq : 0 ≤ (∑ j : Fin (N + 1), c_ext j * (W j z' - W j z)) + 2 * C_F * r := by
      rw [Fin.sum_univ_succ]
      simp only [c_ext, Fin.cons_zero, Fin.cons_succ, one_mul]
      linarith
    have hrearr : ∑ j : Fin (N + 1), c_ext j * (M j - W j z') ≤
        (∑ j : Fin (N + 1), c_ext j * (M j - W j z)) + 2 * C_F * r := by
      have hsub : (∑ j : Fin (N + 1), c_ext j * (M j - W j z)) -
          (∑ j : Fin (N + 1), c_ext j * (M j - W j z')) =
          ∑ j : Fin (N + 1), c_ext j * (W j z' - W j z) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hlhs : δ₁' * (M i₀ - m' i₀) ≤ ∑ j : Fin (N + 1), c_ext j * (M j - W j z') := by
      have hterm : δ₁' * (M i₀ - m' i₀) ≤ c_ext i₀ * (M i₀ - W i₀ z') := by
        rw [hz_min_eq i₀]
        exact mul_le_mul_of_nonneg_right (hc_ext_bd i₀).1 hL_nn
      exact hterm.trans (Finset.single_le_sum (fun j _ ↦
        mul_nonneg (hδ₁'_pos.le.trans (hc_ext_bd j).1) (sub_nonneg.mpr (hW_le_M j z' hz'_Q2)))
        (Finset.mem_univ i₀))
    have hrhs : ∑ j : Fin (N + 1), c_ext j * (M j - W j z) ≤
        δ₂' * (∑ j : Fin (N + 1), (M j - W j z)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hc_ext_bd j).2 (sub_nonneg.mpr (hW_le_M j z hz2))
    have hMW_le_g : ∑ j : Fin (N + 1), (M j - W j z) ≤
        (∑ j : Fin (N + 1), g j z.1 z.2) + (N : ℝ) * E := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0 : M 0 - W 0 z = g 0 z.1 z.2 := by
        simp only [W, evansKrylovFuncs_zero, g, Fin.cons_zero, v₀]; ring
      have hk : ∑ k : Fin N, (M k.succ - W k.succ z) ≤
          (∑ k : Fin N, g k.succ z.1 z.2) + (N : ℝ) * E := by
        calc ∑ k : Fin N, (M k.succ - W k.succ z)
            ≤ ∑ k : Fin N, (g k.succ z.1 z.2 + E) := Finset.sum_le_sum fun k _ ↦ by
              obtain ⟨c, hc, hce⟩ := hw_mvt k z hz1
              have hmod := hE_mod k z c hz1 (abs_le.mpr ⟨hc.1.le, hc.2.le⟩)
              dsimp only [g, v_k]; rw [Fin.cons_succ, hce]
              linarith [(abs_le.mp hmod).2]
          _ = (∑ k : Fin N, g k.succ z.1 z.2) + (N : ℝ) * E := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
      linarith
    have hdiv : M i₀ - m' i₀ ≤
        (δ₂' / δ₁') * (∑ j : Fin (N + 1), (M j - W j z)) + (2 * C_F / δ₁') * r := by
      rw [show (δ₂' / δ₁') * (∑ j, (M j - W j z)) + (2 * C_F / δ₁') * r =
        (δ₂' * (∑ j, (M j - W j z)) + 2 * C_F * r) / δ₁' by ring]
      exact (le_div_iff₀ hδ₁'_pos).mpr (by linarith)
    have hδ_ratio : 0 ≤ δ₂' / δ₁' := div_nonneg (hδ₁'_pos.le.trans hδ₁'₂') hδ₁'_pos.le
    have hmul_g := mul_le_mul_of_nonneg_left hMW_le_g hδ_ratio
    linarith
  have hM_ge_M' : ∀ j, 0 ≤ M j - M' j := fun j ↦ by
    rw [← hz_max_eq j]; linarith [hW_le_M j (z_max j) (hQs_sub_Q2 (hz_max_mem j))]
  have hm'_ge_m : ∀ j, 0 ≤ m' j - m j := fun j ↦ by
    rw [← hz_min_eq j]; linarith [hm_le_W j (z_min j) (hQs_sub_Q2 (hz_min_mem j))]
  have hgoal_eq1 : ∑ j : Fin (N + 1), parabolicOscillation (W j) Qs =
      ∑ j : Fin (N + 1), (M' j - m' j) :=
    Finset.sum_congr rfl fun j _ ↦ parabolicOscillation_def (W j) Qs
  have hgoal_eq2 : ∑ j : Fin (N + 1), parabolicOscillation (W j) Q2 =
      ∑ j : Fin (N + 1), (M j - m j) :=
    Finset.sum_congr rfl fun j _ ↦ parabolicOscillation_def (W j) Q2
  rw [hgoal_eq1, hgoal_eq2]
  exact osc_contraction_algebra hK₁_ge2 (le_max_right _ _) hM_ge_M' hm'_ge_m hMi_bound

end TauCeti.PDE
end
