module

public import PaperLib.Analysis.Fourier.RademacherExtension.InfiniteSignCube
public import PaperLib.Analysis.Fourier.SidonChaos.SidonSystem
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.WalshBasis
public import Mathlib.Data.Fin.Tuple.Sort

import PaperLib.Analysis.BanachLocalTheory.RademacherChaos

/-!
# Blei's $\ell_{2d/(d+1)}$-Sidon Inequality for Classical Rademacher Chaos

Establishes Blei's sharp $\ell_{2d/(d+1)}$-Sidon inequality for classical $d$-th order Rademacher
chaos (`d ≥ 1`) on `(ℕ → ℤˣ, ProbabilityTheory.rademacherCubeMeasure ℕ)` and `[0, 1)` via
`QMC.walsh 2 (2 ^ k)` via convex-corner extremality, symmetric polarization, Bonami's $L^4$--$L^2$
slice bound, `(d + 1)`-term AM--GM, complex splitting, and `IsQSidonSystemWith.of_sup_le`.

## Main declarations

* `MeasureTheory.bleiChaosConst`, `MeasureTheory.bleiChaosConst_def`,
  `MeasureTheory.bleiChaosConst_pos`
* `MeasureTheory.chaosPoly`, `MeasureTheory.chaosSymmTensor`, `MeasureTheory.symmForm`,
  `MeasureTheory.abs_chaosPoly_le`
* `MeasureTheory.blei_rademacherChaos_real_cube`, `MeasureTheory.blei_rademacherChaos_complex_cube`
* `MeasureTheory.rademacherChaos_isQSidonSystemWith_cube`,
  `MeasureTheory.rademacherChaos_isQSidonSystemWith_unitInterval`,
  `MeasureTheory.rademacherChaos_isQSidonSystem_cube`,
  `MeasureTheory.rademacherChaos_isQSidonSystem_unitInterval`,
  `MeasureTheory.rademacherChaos_d2_unitInterval_witness`
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace MeasureTheory

/-! ### 1. Blei's Constant and Multilinear Tensor Forms -/

section Definitions

/-- Blei's constant `2 (d!)^{(d-1)/(2d)} 3^{(d-1)/2} (d^d / d!)`. -/
@[expose] def bleiChaosConst (d : ℕ) : ℝ :=
  2 * ((d.factorial : ℝ) ^ (((d : ℝ) - 1) / (2 * (d : ℝ)))) *
    (3 : ℝ) ^ (((d : ℝ) - 1) / 2) * ((d : ℝ) ^ d / (d.factorial : ℝ))

/-- Definitional expansion of `MeasureTheory.bleiChaosConst`. -/
theorem bleiChaosConst_def (d : ℕ) : bleiChaosConst d =
    2 * ((d.factorial : ℝ) ^ (((d : ℝ) - 1) / (2 * (d : ℝ)))) *
      (3 : ℝ) ^ (((d : ℝ) - 1) / 2) * ((d : ℝ) ^ d / (d.factorial : ℝ)) := rfl

/-- `MeasureTheory.bleiChaosConst d` is strictly positive for every `d : ℕ`. -/
theorem bleiChaosConst_pos (d : ℕ) : 0 < bleiChaosConst d := by
  rw [bleiChaosConst_def]
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos d)
  have hpow : (0 : ℝ) < (d : ℝ) ^ d := by cases d with | zero => norm_num | succ _ => positivity
  exact mul_pos (mul_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos hfac _))
    (Real.rpow_pos_of_pos (by norm_num) _)) (div_pos hpow hfac)

/-- Homogeneous degree-`d` tetrahedral multilinear polynomial on `Fin (N + 1) → ℝ`. -/
@[expose] def chaosPoly {d N : ℕ} (c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℝ)
    (x : Fin (N + 1) → ℝ) : ℝ := ∑ k, c k * ∏ i : Fin d, x (k.1 i)

theorem chaosPoly_def {d N : ℕ} (c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℝ)
    (x : Fin (N + 1) → ℝ) : chaosPoly c x = ∑ k, c k * ∏ i : Fin d, x (k.1 i) := rfl

@[simp] theorem chaosPoly_zero {d N : ℕ} (x : Fin (N + 1) → ℝ) :
    chaosPoly (d := d) (N := N) 0 x = 0 := by simp [chaosPoly_def]

/-- Symmetric `d`-tensor taking `c (sorted α) / d!` on injective `α` and `0` otherwise. -/
@[expose] def chaosSymmTensor {d N : ℕ} (c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℝ)
    (α : Fin d → Fin (N + 1)) : ℝ :=
  if h : Function.Injective α then c ⟨α ∘ Tuple.sort α,
    (Tuple.monotone_sort α).strictMono_of_injective (h.comp (Tuple.sort α).injective)⟩ /
    (d.factorial : ℝ) else 0

theorem chaosSymmTensor_def {d N : ℕ} (c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℝ)
    (α : Fin d → Fin (N + 1)) : chaosSymmTensor c α = if h : Function.Injective α then
      c ⟨α ∘ Tuple.sort α, (Tuple.monotone_sort α).strictMono_of_injective
        (h.comp (Tuple.sort α).injective)⟩ / (d.factorial : ℝ) else 0 := rfl

@[simp] theorem chaosSymmTensor_zero {d N : ℕ} (α : Fin d → Fin (N + 1)) :
    chaosSymmTensor (d := d) (N := N) 0 α = 0 := by simp [chaosSymmTensor_def]

/-- Symmetric `d`-linear form `M(u) = ∑ α, chaosSymmTensor c α * ∏ m, u m (α m)`. -/
@[expose] def symmForm {d N : ℕ} (c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℝ)
    (u : Fin d → Fin (N + 1) → ℝ) : ℝ :=
  ∑ α : Fin d → Fin (N + 1), chaosSymmTensor c α * ∏ m : Fin d, u m (α m)

theorem symmForm_def {d N : ℕ} (c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℝ)
    (u : Fin d → Fin (N + 1) → ℝ) :
    symmForm c u =
      ∑ α : Fin d → Fin (N + 1), chaosSymmTensor c α * ∏ m : Fin d, u m (α m) := rfl

@[simp] theorem symmForm_zero {d N : ℕ} (u : Fin d → Fin (N + 1) → ℝ) :
    symmForm (d := d) (N := N) 0 u = 0 := by simp [symmForm_def]
end Definitions

/-! ### 2. Convex-Corner Extremality and Symmetric Polarization -/

section ConvexAndPolarization

private lemma chaosPoly_update_convex {d N : ℕ}
    (c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℝ)
    (x : Fin (N + 1) → ℝ) (j₀ : Fin (N + 1)) :
    chaosPoly c x = ((1 + x j₀) / 2) * chaosPoly c (Function.update x j₀ 1) +
        ((1 - x j₀) / 2) * chaosPoly c (Function.update x j₀ (-1)) := by
  classical
  set t : ℝ := x j₀
  have h12 : (1 + t) / 2 + (1 - t) / 2 = 1 := by ring
  have htc : ((1 + t) / 2) * 1 + ((1 - t) / 2) * (-1) = t := by ring
  simp_rw [chaosPoly_def, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  have hprod : ∏ i : Fin d, x (k.1 i) =
      ((1 + t) / 2) * (∏ i : Fin d, Function.update x j₀ 1 (k.1 i)) +
        ((1 - t) / 2) * (∏ i : Fin d, Function.update x j₀ (-1) (k.1 i)) := by
    by_cases hex : ∃ i₀ : Fin d, k.1 i₀ = j₀
    · obtain ⟨i₀, hi₀⟩ := hex
      have hne : ∀ i ∈ univ.erase i₀, k.1 i ≠ j₀ := fun i hi hEq ↦
        (mem_erase.1 hi).1 (k.2.injective (hEq.trans hi₀.symm))
      have hupd (v : ℝ) : ∏ i : Fin d, Function.update x j₀ v (k.1 i) =
          v * ∏ i ∈ univ.erase i₀, x (k.1 i) := by
        rw [← mul_prod_erase univ (fun i ↦ Function.update x j₀ v (k.1 i)) (mem_univ i₀)]
        exact congrArg₂ (· * ·) (by simp [hi₀])
          (prod_congr rfl fun i hi ↦ Function.update_of_ne (hne i hi) v x)
      rw [← mul_prod_erase univ (fun i ↦ x (k.1 i)) (mem_univ i₀), hi₀, hupd 1, hupd (-1)]
      linear_combination (∏ i ∈ univ.erase i₀, x (k.1 i)) * htc
    · push Not at hex
      have hupd (v : ℝ) : ∏ i : Fin d, Function.update x j₀ v (k.1 i) = ∏ i : Fin d, x (k.1 i) :=
        prod_congr rfl fun i _ ↦ Function.update_of_ne (hex i) v x
      rw [hupd 1, hupd (-1)]; linear_combination (∏ i : Fin d, x (k.1 i)) * h12
  rw [hprod]; ring

private lemma abs_chaosPoly_le_aux {d N : ℕ}
    (c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℝ) {M : ℝ}
    (hbound : ∀ ε : Fin (N + 1) → ℤˣ, |chaosPoly c (fun j ↦ ((ε j : ℤ) : ℝ))| ≤ M) :
    ∀ m : ℕ, m ≤ N + 1 → ∀ x : Fin (N + 1) → ℝ,
      (∀ j, |x j| ≤ 1) → (∀ j : Fin (N + 1), m ≤ j.1 → x j = 1 ∨ x j = -1) →
      |chaosPoly c x| ≤ M
  | 0, _, x, _, hsign => by
    classical
    let ε : Fin (N + 1) → ℤˣ := fun j ↦ if x j = 1 then 1 else -1
    have hx : x = fun j ↦ ((ε j : ℤ) : ℝ) := by
      ext j; rcases hsign j (Nat.zero_le _) with hj | hj <;> simp [ε, hj]; norm_num
    exact hx ▸ hbound ε
  | m + 1, hm, x, hx_le, hsign => by
    let j₀ : Fin (N + 1) := ⟨m, hm⟩
    have hc₁ : 0 ≤ (1 + x j₀) / 2 := by linarith [(abs_le.1 (hx_le j₀)).1]
    have hc₂ : 0 ≤ (1 - x j₀) / 2 := by linarith [(abs_le.1 (hx_le j₀)).2]
    have hle_upd (v : ℝ) (hv : |v| ≤ 1) (j : Fin (N + 1)) : |Function.update x j₀ v j| ≤ 1 := by
      by_cases hj : j = j₀ <;> simp [hj, Function.update_of_ne, hv, hx_le j]
    have hsign_upd (v : ℝ) (hv : v = 1 ∨ v = -1) (j : Fin (N + 1)) (hj : m ≤ j.1) :
        Function.update x j₀ v j = 1 ∨ Function.update x j₀ v j = -1 := by
      by_cases hjj₀ : j = j₀
      · subst hjj₀; simpa using hv
      · have hjgt : m + 1 ≤ j.1 := by have hv' : j.1 ≠ m := fun e ↦ hjj₀ (Fin.ext e); omega
        simpa [Function.update_of_ne hjj₀] using hsign j hjgt
    rw [chaosPoly_update_convex c x j₀]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
    linarith [mul_le_mul_of_nonneg_left (abs_chaosPoly_le_aux c hbound m (Nat.le_of_succ_le hm)
        (Function.update x j₀ 1) (hle_upd 1 (by norm_num)) (hsign_upd 1 (Or.inl rfl))) hc₁,
      mul_le_mul_of_nonneg_left (abs_chaosPoly_le_aux c hbound m (Nat.le_of_succ_le hm)
        (Function.update x j₀ (-1)) (hle_upd (-1) (by norm_num))
        (hsign_upd (-1) (Or.inr rfl))) hc₂]

/-- **Convex-corner extremality** for `MeasureTheory.chaosPoly`: if `|chaosPoly c ε| ≤ M` on all
sign corners `ε : Fin (N + 1) → ℤˣ`, then `|chaosPoly c x| ≤ M` for all `x ∈ [-1, 1]^{N + 1}`. -/
theorem abs_chaosPoly_le {d N : ℕ}
    (c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℝ) {M : ℝ}
    (hbound : ∀ ε : Fin (N + 1) → ℤˣ, |chaosPoly c (fun j ↦ ((ε j : ℤ) : ℝ))| ≤ M)
    {x : Fin (N + 1) → ℝ} (hx : ∀ j, |x j| ≤ 1) : |chaosPoly c x| ≤ M :=
  abs_chaosPoly_le_aux c hbound (N + 1) le_rfl x hx fun j hj ↦ absurd j.2 (not_lt.2 hj)

private lemma chaosPoly_smul_arg {d N : ℕ}
    (c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℝ) (r : ℝ) (x : Fin (N + 1) → ℝ) :
    chaosPoly c (fun j ↦ r * x j) = r ^ d * chaosPoly c x := by
  simp_rw [chaosPoly_def, prod_mul_distrib, prod_const, card_fin, mul_sum]
  exact sum_congr rfl fun k _ ↦ by ring

private lemma sum_injective_eq_sum_strictMono_perm {d N : ℕ}
    (f : (Fin d → Fin (N + 1)) → ℝ) (hf : ∀ α, ¬ Function.Injective α → f α = 0) :
    ∑ α : Fin d → Fin (N + 1), f α =
      ∑ k : {k : Fin d → Fin (N + 1) // StrictMono k},
        ∑ σ : Equiv.Perm (Fin d), f (k.1 ∘ σ) := by
  classical
  rw [← sum_filter_add_sum_filter_not (univ : Finset (Fin d → Fin (N + 1))) Function.Injective,
    sum_eq_zero (fun α hα ↦ hf α (mem_filter.1 hα).2), add_zero, ← sum_product']
  refine (sum_bij (fun (p : {k : Fin d → Fin (N + 1) // StrictMono k} × Equiv.Perm (Fin d)) _ ↦
      p.1.1 ∘ ⇑p.2)
    (fun p _ ↦ mem_filter.2 ⟨mem_univ _, p.1.2.injective.comp p.2.injective⟩) ?_ ?_
    (fun _ _ ↦ rfl)).symm
  · rintro ⟨k₁, σ₁⟩ _ ⟨k₂, σ₂⟩ _ hEq
    have hEq' : k₁.1 ∘ ⇑σ₁ = k₂.1 ∘ ⇑σ₂ := hEq
    have hk : k₁.1 = k₂.1 := calc
      k₁.1 = (k₁.1 ∘ ⇑σ₁) ∘ ⇑σ₁⁻¹ := by ext i; simp
      _ = (k₁.1 ∘ ⇑σ₁) ∘ ⇑σ₂⁻¹ := Tuple.unique_monotone
          (by simpa [Function.comp_assoc] using k₁.2.monotone)
          (by rw [hEq']; simpa [Function.comp_assoc] using k₂.2.monotone)
      _ = (k₂.1 ∘ ⇑σ₂) ∘ ⇑σ₂⁻¹ := by rw [hEq']
      _ = k₂.1 := by ext i; simp
    have hk' : k₁ = k₂ := Subtype.ext hk; subst hk'
    exact Prod.ext rfl (Equiv.Perm.ext fun i ↦ k₁.2.injective (congr_fun hEq' i))
  · intro α hα
    have hinj : Function.Injective α := (mem_filter.1 hα).2
    let k : {k : Fin d → Fin (N + 1) // StrictMono k} := ⟨α ∘ ⇑(Tuple.sort α),
      (Tuple.monotone_sort α).strictMono_of_injective (hinj.comp (Tuple.sort α).injective)⟩
    refine ⟨(k, (Tuple.sort α)⁻¹), mem_univ _, ?_⟩; ext i; simp [k]

private lemma chaosSymmTensor_perm {d N : ℕ}
    (c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℝ)
    (α : Fin d → Fin (N + 1)) (σ : Equiv.Perm (Fin d)) :
    chaosSymmTensor c (α ∘ σ) = chaosSymmTensor c α := by
  rw [chaosSymmTensor_def, chaosSymmTensor_def]
  by_cases hα : Function.Injective α
  · have hασ : Function.Injective (α ∘ ⇑σ) := hα.comp σ.injective
    simp only [hασ, hα, ↓reduceDIte]
    have hm1 : Monotone (α ∘ ⇑(σ * Tuple.sort (α ∘ ⇑σ))) := by
      simpa [Equiv.Perm.coe_mul, Function.comp_assoc] using Tuple.monotone_sort (α ∘ ⇑σ)
    have hsort : (α ∘ ⇑σ) ∘ ⇑(Tuple.sort (α ∘ ⇑σ)) = α ∘ ⇑(Tuple.sort α) := by
      simpa [Equiv.Perm.coe_mul, Function.comp_assoc] using
        Tuple.unique_monotone hm1 (Tuple.monotone_sort α)
    congr 2; exact Subtype.ext hsort
  · have hασ : ¬ Function.Injective (α ∘ ⇑σ) := fun h ↦
      hα (by simpa [Function.comp_assoc] using h.comp σ.symm.injective)
    simp only [hασ, hα, ↓reduceDIte]

private lemma chaosSymmTensor_strictMono_comp {d N : ℕ}
    (c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℝ)
    (k : {k : Fin d → Fin (N + 1) // StrictMono k}) (σ : Equiv.Perm (Fin d)) :
    chaosSymmTensor c (k.1 ∘ σ) = c k / (d.factorial : ℝ) := by
  rw [chaosSymmTensor_perm, chaosSymmTensor_def]; simp only [k.2.injective, ↓reduceDIte]
  have hm2 : Monotone (k.1 ∘ ⇑(Equiv.refl (Fin d))) := k.2.monotone
  have hsort : k.1 ∘ ⇑(Tuple.sort k.1) = k.1 := by
    simpa using Tuple.unique_monotone (Tuple.monotone_sort k.1) hm2
  congr 2; exact Subtype.ext hsort

@[simp]
theorem symmForm_diag {d N : ℕ}
    (c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℝ) (x : Fin (N + 1) → ℝ) :
    symmForm c (fun _ ↦ x) = chaosPoly c x := by
  rw [symmForm_def, chaosPoly_def, sum_injective_eq_sum_strictMono_perm _ fun α hα ↦ by
    simp [chaosSymmTensor_def, hα]]
  refine sum_congr rfl fun k _ ↦ ?_
  have hterm (σ : Equiv.Perm (Fin d)) :
      chaosSymmTensor c (k.1 ∘ ⇑σ) * ∏ m : Fin d, x ((k.1 ∘ ⇑σ) m) =
      (c k / (d.factorial : ℝ)) * ∏ i : Fin d, x (k.1 i) := by
    rw [chaosSymmTensor_strictMono_comp, Function.comp_def,
      Equiv.prod_comp σ (fun i ↦ x (k.1 i))]
  simp_rw [hterm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)
  field_simp

private lemma expect_prod_mul_prod_comp {d : ℕ} (φ : Fin d → Fin d) :
    (𝔼 ε : Fin d → ℤˣ,
      (∏ m : Fin d, ((ε m : ℤ) : ℝ)) * (∏ i : Fin d, ((ε (φ i) : ℤ) : ℝ))) =
      if Function.Bijective φ then 1 else 0 := by
  classical
  by_cases hφ : Function.Bijective φ
  · simp only [hφ, ↓reduceIte]
    have hconst (ε : Fin d → ℤˣ) :
        (∏ m : Fin d, ((ε m : ℤ) : ℝ)) * (∏ i : Fin d, ((ε (φ i) : ℤ) : ℝ)) = 1 := by
      rw [show ∏ i : Fin d, ((ε (φ i) : ℤ) : ℝ) = ∏ m : Fin d, ((ε m : ℤ) : ℝ) from
        Equiv.prod_comp (Equiv.ofBijective φ hφ) (fun m ↦ ((ε m : ℤ) : ℝ)), ← prod_mul_distrib]
      exact prod_eq_one fun m _ ↦ by rcases Int.units_eq_one_or (ε m) with h | h <;> simp [h]
    simp_rw [hconst, expect_const univ_nonempty]
  · simp only [hφ, ↓reduceIte]
    obtain ⟨m₀, hm₀⟩ := not_forall.1 fun hs ↦ hφ ⟨(Finite.injective_iff_surjective).2 hs, hs⟩
    push Not at hm₀
    let flip : (Fin d → ℤˣ) ≃ (Fin d → ℤˣ) :=
      { toFun := fun ε ↦ Function.update ε m₀ (-ε m₀)
        invFun := fun ε ↦ Function.update ε m₀ (-ε m₀)
        left_inv := fun ε ↦ by ext m; by_cases hm : m = m₀ <;> simp [hm]
        right_inv := fun ε ↦ by ext m; by_cases hm : m = m₀ <;> simp [hm] }
    let f : (Fin d → ℤˣ) → ℝ := fun ε ↦
      (∏ m : Fin d, ((ε m : ℤ) : ℝ)) * (∏ i : Fin d, ((ε (φ i) : ℤ) : ℝ))
    have hneg (ε : Fin d → ℤˣ) : f (flip ε) = -f ε := by
      have hp1 : ∏ m : Fin d, ((flip ε m : ℤ) : ℝ) = -∏ m : Fin d, ((ε m : ℤ) : ℝ) := by
        rw [← mul_prod_erase univ (fun m ↦ ((flip ε m : ℤ) : ℝ)) (mem_univ m₀),
          ← mul_prod_erase univ (fun m ↦ ((ε m : ℤ) : ℝ)) (mem_univ m₀)]
        have htail : ∏ m ∈ univ.erase m₀, ((flip ε m : ℤ) : ℝ) =
            ∏ m ∈ univ.erase m₀, ((ε m : ℤ) : ℝ) :=
          prod_congr rfl fun m hm ↦ by simp [flip, Function.update_of_ne (mem_erase.1 hm).1]
        rw [show ((flip ε m₀ : ℤ) : ℝ) = -((ε m₀ : ℤ) : ℝ) by
            change ((Function.update ε m₀ (-ε m₀) m₀ : ℤ) : ℝ) = _; simp, htail]
        ring
      have hp2 : ∏ i : Fin d, ((flip ε (φ i) : ℤ) : ℝ) = ∏ i : Fin d, ((ε (φ i) : ℤ) : ℝ) :=
        prod_congr rfl fun i _ ↦ by simp [flip, Function.update_of_ne (hm₀ i)]
      dsimp only [f]; rw [hp1, hp2]; ring
    have heq := (Fintype.expect_equiv flip (fun ε ↦ f (flip ε)) f fun _ ↦ rfl).symm
    have heq2 : (𝔼 ε : Fin d → ℤˣ, f (flip ε)) = -𝔼 ε : Fin d → ℤˣ, f ε := by
      simp_rw [hneg, Fintype.expect_eq_sum_div_card, sum_neg_distrib, neg_div]
    linarith

private lemma polarization_identity {d N : ℕ}
    (c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℝ) (u : Fin d → Fin (N + 1) → ℝ) :
    (𝔼 ε : Fin d → ℤˣ, (∏ m : Fin d, ((ε m : ℤ) : ℝ)) *
        chaosPoly c (fun j ↦ ∑ m : Fin d, ((ε m : ℤ) : ℝ) * u m j)) =
      (d.factorial : ℝ) * symmForm c u := by
  classical
  have hexp (ε : Fin d → ℤˣ) : (∏ m : Fin d, ((ε m : ℤ) : ℝ)) *
        chaosPoly c (fun j ↦ ∑ m : Fin d, ((ε m : ℤ) : ℝ) * u m j) =
      ∑ α : Fin d → Fin (N + 1), ∑ φ : Fin d → Fin d,
        (chaosSymmTensor c α * ∏ i : Fin d, u (φ i) (α i)) *
          ((∏ m : Fin d, ((ε m : ℤ) : ℝ)) * (∏ i : Fin d, ((ε (φ i) : ℤ) : ℝ))) := by
    rw [← symmForm_diag, symmForm_def, mul_sum]; refine sum_congr rfl fun α _ ↦ ?_
    rw [show ∏ i : Fin d, ∑ m : Fin d, ((ε m : ℤ) : ℝ) * u m (α i) =
        ∑ φ : Fin d → Fin d, (∏ i : Fin d, u (φ i) (α i)) * ∏ i : Fin d, ((ε (φ i) : ℤ) : ℝ) by
      rw [Fintype.prod_sum]; exact sum_congr rfl fun φ _ ↦ by rw [prod_mul_distrib, mul_comm],
      mul_sum, mul_sum]
    exact sum_congr rfl fun φ _ ↦ by ring
  simp_rw [hexp, expect_sum_comm, ← mul_expect, expect_prod_mul_prod_comp]
  have hperm_sum (α : Fin d → Fin (N + 1)) :
      ∑ φ : Fin d → Fin d, (chaosSymmTensor c α * ∏ i : Fin d, u (φ i) (α i)) *
            (if Function.Bijective φ then (1 : ℝ) else 0) =
        ∑ σ : Equiv.Perm (Fin d), chaosSymmTensor c α * ∏ m : Fin d, u m (α (σ⁻¹ m)) := by
    have hzero : ∑ φ ∈ univ.filter (fun φ : Fin d → Fin d ↦ ¬ Function.Bijective φ),
        (chaosSymmTensor c α * ∏ i : Fin d, u (φ i) (α i)) *
          (if Function.Bijective φ then (1 : ℝ) else 0) = 0 := sum_eq_zero fun φ hφ ↦ by
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h (mem_filter.1 hφ).2), mul_zero]
    rw [← sum_filter_add_sum_filter_not (univ : Finset (Fin d → Fin d)) Function.Bijective,
      hzero, add_zero]
    refine (sum_bij (fun (σ : Equiv.Perm (Fin d)) _ ↦ (σ : Fin d → Fin d))
      (fun σ _ ↦ mem_filter.2 ⟨mem_univ _, σ.bijective⟩) (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
      (fun φ hφ ↦ ⟨Equiv.ofBijective φ (mem_filter.1 hφ).2, mem_univ _, rfl⟩) fun σ _ ↦ ?_).symm
    rw [ite_eq_left_iff.2 (fun h ↦ absurd σ.bijective h), mul_one]
    symm; congr 1; rw [← Equiv.prod_comp σ (fun m ↦ u m (α (σ⁻¹ m)))]; simp
  simp_rw [hperm_sum]; rw [sum_comm]
  have hσ_eq (σ : Equiv.Perm (Fin d)) :
      (∑ α : Fin d → Fin (N + 1), chaosSymmTensor c α * ∏ m : Fin d, u m (α (σ⁻¹ m))) =
        symmForm c u := by
    let eα : (Fin d → Fin (N + 1)) ≃ (Fin d → Fin (N + 1)) :=
      { toFun := fun α ↦ α ∘ ⇑σ⁻¹, invFun := fun α ↦ α ∘ ⇑σ
        left_inv := fun α ↦ by ext i; simp, right_inv := fun α ↦ by ext i; simp }
    rw [show (∑ α : Fin d → Fin (N + 1), chaosSymmTensor c α * ∏ m : Fin d, u m (α (σ⁻¹ m))) =
        ∑ α : Fin d → Fin (N + 1), chaosSymmTensor c (eα α) * ∏ m : Fin d, u m (eα α m) from
        sum_congr rfl fun α _ ↦ by congr 1; exact (chaosSymmTensor_perm c α σ⁻¹).symm,
      eα.sum_comp (fun α ↦ chaosSymmTensor c α * ∏ m : Fin d, u m (α m)), symmForm_def]
  simp_rw [hσ_eq, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma abs_symmForm_le {d N : ℕ} (hd : 1 ≤ d)
    (c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℝ) {M : ℝ}
    (hbound : ∀ ε : Fin (N + 1) → ℤˣ, |chaosPoly c (fun j ↦ ((ε j : ℤ) : ℝ))| ≤ M)
    {u : Fin d → Fin (N + 1) → ℝ} (hu : ∀ m j, |u m j| ≤ 1) :
    |symmForm c u| ≤ ((d : ℝ) ^ d / (d.factorial : ℝ)) * M := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.2 (Nat.factorial_pos d)
  have hε_bound (ε : Fin d → ℤˣ) : |(∏ m : Fin d, ((ε m : ℤ) : ℝ)) *
        chaosPoly c (fun j ↦ ∑ m : Fin d, ((ε m : ℤ) : ℝ) * u m j)| ≤ (d : ℝ) ^ d * M := by
    have hprod_abs : |∏ m : Fin d, ((ε m : ℤ) : ℝ)| = 1 := by
      rw [Finset.abs_prod]; exact prod_eq_one fun m _ ↦ by
        rcases Int.units_eq_one_or (ε m) with h | h <;> simp [h]
    let x : Fin (N + 1) → ℝ := fun j ↦ (d : ℝ)⁻¹ * ∑ m : Fin d, ((ε m : ℤ) : ℝ) * u m j
    have hx_le (j : Fin (N + 1)) : |x j| ≤ 1 := by
      have habs : |∑ m : Fin d, ((ε m : ℤ) : ℝ) * u m j| ≤ (d : ℝ) := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun m _ ↦ ?_).trans_eq
          (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]))
        have hεm : |((ε m : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (ε m) with h | h <;> simp [h]
        rw [abs_mul, hεm, one_mul]; exact hu m j
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hd_pos.le)]
      exact (mul_le_mul_of_nonneg_left habs (inv_nonneg.2 hd_pos.le)).trans_eq
        (inv_mul_cancel₀ hd_pos.ne')
    rw [abs_mul, hprod_abs, one_mul]
    calc |chaosPoly c (fun j ↦ ∑ m : Fin d, ((ε m : ℤ) : ℝ) * u m j)|
        = (d : ℝ) ^ d * ((d : ℝ)⁻¹ ^ d *
            |chaosPoly c (fun j ↦ ∑ m : Fin d, ((ε m : ℤ) : ℝ) * u m j)|) := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd_pos.ne', one_pow, one_mul]
      _ = (d : ℝ) ^ d * |chaosPoly c x| := by
            rw [chaosPoly_smul_arg c (d : ℝ)⁻¹ _, abs_mul,
              abs_of_nonneg (pow_nonneg (inv_nonneg.2 hd_pos.le) d)]
      _ ≤ (d : ℝ) ^ d * M := by gcongr; exact abs_chaosPoly_le c hbound hx_le
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin d → ℤˣ) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hexp_le : |(d.factorial : ℝ) * symmForm c u| ≤ (d : ℝ) ^ d * M := by
    rw [← polarization_identity c u, Fintype.expect_eq_sum_div_card, abs_div,
      abs_of_nonneg hcard_pos.le, div_le_iff₀ hcard_pos]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun ε _ ↦ hε_bound ε).trans_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  rw [abs_mul, abs_of_nonneg hfac_pos.le] at hexp_le
  rw [div_mul_eq_mul_div, le_div_iff₀ hfac_pos]; linarith

end ConvexAndPolarization

/-! ### 3. Bonami Slice Bound, $(d + 1)$-Term Interpolation, and Cube Bounds -/

section CubeBounds

private lemma holder_l2_le_l1_l4 {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Y : Ω → ℝ) {C R2 : ℝ} (hC : 0 ≤ C) (hL2 : (𝔼 ω, Y ω ^ 2) = R2)
    (hL4 : (𝔼 ω, Y ω ^ 4) ≤ C * R2 ^ 2) : Real.sqrt R2 ≤ Real.sqrt C * 𝔼 ω, |Y ω| := by
  by_cases hR2 : R2 = 0
  · subst hR2; rw [Real.sqrt_zero]; positivity
  · have hR2_pos : 0 < R2 :=
      lt_of_le_of_ne (hL2 ▸ expect_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hR2)
    have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 := by rw [Real.holderConjugate_iff]; norm_num
    have hinner := Real.inner_le_Lp_mul_Lq (univ : Finset Ω)
      (fun ω ↦ |Y ω| ^ (2 / 3 : ℝ)) (fun ω ↦ |Y ω| ^ (4 / 3 : ℝ)) hpq
    simp_rw [show ∑ ω : Ω, |Y ω| ^ (2 / 3 : ℝ) * |Y ω| ^ (4 / 3 : ℝ) = ∑ ω : Ω, Y ω ^ 2 from
        sum_congr rfl fun ω _ ↦ by
          by_cases hω : Y ω = 0
          · simp [hω]
          · rw [← Real.rpow_add (abs_pos.2 hω), show (2 / 3 : ℝ) + 4 / 3 = (2 : ℕ) by norm_num,
              Real.rpow_natCast, sq_abs],
      show ∀ ω : Ω, |(|Y ω| ^ (2 / 3 : ℝ))| ^ (3 / 2 : ℝ) = |Y ω| from fun ω ↦ by
        rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (abs_nonneg _),
          show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one],
      show ∀ ω : Ω, |(|Y ω| ^ (4 / 3 : ℝ))| ^ (3 : ℝ) = Y ω ^ 4 from fun ω ↦ by
        rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (abs_nonneg _),
          show (4 / 3 : ℝ) * 3 = (4 : ℕ) by norm_num, Real.rpow_natCast,
          show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul],
      one_div] at hinner
    have hpow3 : (∑ ω : Ω, Y ω ^ 2) ^ 3 ≤ (∑ ω : Ω, |Y ω|) ^ 2 * (∑ ω : Ω, Y ω ^ 4) := by
      have hpow := pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ sq_nonneg _) hinner 3
      rw [mul_pow, ← Real.rpow_natCast ((∑ ω, |Y ω|) ^ (3 / 2 : ℝ)⁻¹),
        ← Real.rpow_mul (sum_nonneg fun _ _ ↦ abs_nonneg _),
        ← Real.rpow_natCast ((∑ ω, Y ω ^ 4) ^ (3 : ℝ)⁻¹),
        ← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity)] at hpow
      norm_num at hpow; exact hpow
    have hR2_le : R2 ≤ C * (𝔼 ω, |Y ω|) ^ 2 := by
      have hK_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.2 Fintype.card_pos
      have hexp3 : (𝔼 ω, Y ω ^ 2) ^ 3 ≤ (𝔼 ω, |Y ω|) ^ 2 * (𝔼 ω, Y ω ^ 4) := by
        simp_rw [Fintype.expect_eq_sum_div_card]; rw [div_pow, div_pow, div_mul_div_comm,
          show (Fintype.card Ω : ℝ) ^ 2 * Fintype.card Ω = (Fintype.card Ω : ℝ) ^ 3 by ring]
        exact div_le_div_of_nonneg_right hpow3 (by positivity)
      rw [hL2] at hexp3; refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hR2_pos)
      calc R2 * R2 ^ 2 = R2 ^ 3 := by ring
        _ ≤ (𝔼 ω, |Y ω|) ^ 2 * (𝔼 ω, Y ω ^ 4) := hexp3
        _ ≤ C * (𝔼 ω, |Y ω|) ^ 2 * R2 ^ 2 := by nlinarith [sq_nonneg (𝔼 ω, |Y ω|), hL4]
    calc Real.sqrt R2 ≤ Real.sqrt (C * (𝔼 ω, |Y ω|) ^ 2) := Real.sqrt_le_sqrt hR2_le
      _ = Real.sqrt C * 𝔼 ω, |Y ω| := by
          rw [Real.sqrt_mul hC, Real.sqrt_sq (expect_nonneg fun _ _ ↦ abs_nonneg _)]

private abbrev insertAt {n : ℕ} {α : Type*} (k : Fin (n + 1)) (a : α) (β : Fin n → α) :
    Fin (n + 1) → α := k.insertNth (α := fun _ ↦ α) a β

private lemma insertAt_same {n : ℕ} {α : Type*} (k : Fin (n + 1)) (a : α) (β : Fin n → α) :
    insertAt k a β k = a := Fin.insertNth_apply_same (α := fun _ ↦ α) k a β

private lemma insertAt_succAbove {n : ℕ} {α : Type*} (k : Fin (n + 1)) (a : α) (β : Fin n → α)
    (m : Fin n) : insertAt k a β (k.succAbove m) = β m :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ α) k a β m

private lemma blei_slice_sum_le {n N : ℕ}
    (c : {k : Fin (n + 1) → Fin (N + 1) // StrictMono k} → ℝ) {M : ℝ}
    (hbound : ∀ ε : Fin (N + 1) → ℤˣ, |chaosPoly c (fun j ↦ ((ε j : ℤ) : ℝ))| ≤ M)
    (k : Fin (n + 1)) :
    ∑ i₀ : Fin (N + 1),
        Real.sqrt (∑ β : Fin n → Fin (N + 1), chaosSymmTensor c (insertAt k i₀ β) ^ 2) ≤
      (3 : ℝ) ^ ((n : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) * M := by
  classical
  let Y : Fin (N + 1) → (Fin n → Fin (N + 1) → ℤˣ) → ℝ := fun i₀ v ↦
    TauCeti.rademacherChaos (ι := fun _ : Fin n ↦ Fin (N + 1))
      (fun β ↦ chaosSymmTensor c (insertAt k i₀ β)) v
  have hslice_le (i₀ : Fin (N + 1)) :
      Real.sqrt (∑ β : Fin n → Fin (N + 1), chaosSymmTensor c (insertAt k i₀ β) ^ 2) ≤
        (3 : ℝ) ^ ((n : ℝ) / 2) * 𝔼 v : Fin n → Fin (N + 1) → ℤˣ, |Y i₀ v| := by
    rw [show (3 : ℝ) ^ ((n : ℝ) / 2) = Real.sqrt ((3 : ℝ) ^ n) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (3 : ℝ) n,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_one_div]]
    exact holder_l2_le_l1_l4 (Y i₀) (by positivity)
      (TauCeti.expect_rademacherChaos_sq _) (TauCeti.expect_rademacherChaos_pow_four_le _)
  have hv_le (v : Fin n → Fin (N + 1) → ℤˣ) : ∑ i₀ : Fin (N + 1), |Y i₀ v| ≤
      (((n + 1 : ℕ) : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) * M := by
    let uk : Fin (N + 1) → ℝ := fun i₀ ↦ if 0 ≤ Y i₀ v then 1 else -1
    let u : Fin (n + 1) → Fin (N + 1) → ℝ := insertAt k uk (fun m j ↦ ((v m j : ℤ) : ℝ))
    have hu_le (m : Fin (n + 1)) (j : Fin (N + 1)) : |u m j| ≤ 1 := by
      by_cases hm : m = k
      · subst hm; simp only [u, insertAt_same, uk]; split_ifs <;> norm_num
      · obtain ⟨m', rfl⟩ := Fin.exists_succAbove_eq hm; simp only [u, insertAt_succAbove]
        rcases Int.units_eq_one_or (v m' j) with h | h <;> simp [h]
    have hform : symmForm c u = ∑ i₀ : Fin (N + 1), |Y i₀ v| := by
      rw [symmForm_def, ← (Fin.insertNthEquiv (fun _ ↦ Fin (N + 1)) k).sum_comp,
        Fintype.sum_prod_type]
      refine sum_congr rfl fun i₀ _ ↦ ?_
      have hprod_eq (β : Fin n → Fin (N + 1)) : chaosSymmTensor c (insertAt k i₀ β) *
            ∏ m' : Fin (n + 1), u m' (insertAt k i₀ β m') =
          uk i₀ *
            (chaosSymmTensor c (insertAt k i₀ β) * ∏ m : Fin n, ((v m (β m) : ℤ) : ℝ)) := by
        rw [Fin.prod_univ_succAbove (fun m' ↦ u m' (insertAt k i₀ β m')) k, insertAt_same,
          show u k i₀ = uk i₀ by dsimp only [u]; rw [insertAt_same],
          show ∏ m : Fin n, u (k.succAbove m) (insertAt k i₀ β (k.succAbove m)) =
            ∏ m : Fin n, ((v m (β m) : ℤ) : ℝ) from prod_congr rfl fun m _ ↦ by
              dsimp only [u]; rw [insertAt_succAbove, insertAt_succAbove]]
        ring
      change (∑ β : Fin n → Fin (N + 1), chaosSymmTensor c (insertAt k i₀ β) *
        ∏ m' : Fin (n + 1), u m' (insertAt k i₀ β m')) = |Y i₀ v|
      simp_rw [hprod_eq, ← mul_sum, ← TauCeti.rademacherChaos_def]
      dsimp only [Y, uk]; split_ifs with h0 <;>
        [rw [one_mul, abs_of_nonneg h0]; rw [neg_one_mul, abs_of_neg (not_le.1 h0)]]
    have hsymm := abs_symmForm_le (Nat.succ_pos n) c hbound hu_le
    rwa [hform, abs_of_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)] at hsymm
  have hexp_le : (𝔼 v : Fin n → Fin (N + 1) → ℤˣ, ∑ i₀ : Fin (N + 1), |Y i₀ v|) ≤
      (((n + 1 : ℕ) : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) * M :=
    (expect_le_expect fun v _ ↦ hv_le v).trans_eq (expect_const univ_nonempty _)
  calc ∑ i₀ : Fin (N + 1),
        Real.sqrt (∑ β : Fin n → Fin (N + 1), chaosSymmTensor c (insertAt k i₀ β) ^ 2)
      ≤ ∑ i₀ : Fin (N + 1), (3 : ℝ) ^ ((n : ℝ) / 2) * 𝔼 v, |Y i₀ v| :=
        sum_le_sum fun i₀ _ ↦ hslice_le i₀
    _ ≤ (3 : ℝ) ^ ((n : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) * M :=
        by rw [← mul_sum, ← expect_sum_comm, mul_assoc]
           exact mul_le_mul_of_nonneg_left hexp_le (by positivity)

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, Real.mul_rpow (hf a (mem_insert_self a s))
      (prod_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (mem_insert_of_mem hi))]

private lemma sum_rpow_chaosSymmTensor_le {n N : ℕ}
    (c : {k : Fin (n + 1) → Fin (N + 1) // StrictMono k} → ℝ)
    (r : Fin (n + 1) → Fin (N + 1) → ℝ)
    (hr_def : ∀ k i₀, r k i₀ =
      Real.sqrt (∑ β : Fin n → Fin (N + 1), chaosSymmTensor c (insertAt k i₀ β) ^ 2))
    (S : Fin (n + 1) → ℝ) (hS_def : ∀ k, S k = ∑ i₀ : Fin (N + 1), r k i₀)
    (hS_pos : ∀ k, 0 < S k) :
    ∑ α : Fin (n + 1) → Fin (N + 1),
        |chaosSymmTensor c α| ^ (2 * ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) ≤
      (∏ k : Fin (n + 1), S k) ^ ((2 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) := by
  have hr_nn (k : Fin (n + 1)) (i₀ : Fin (N + 1)) : 0 ≤ r k i₀ := by rw [hr_def]; positivity
  have hprodS_pos : 0 < ∏ k : Fin (n + 1), S k := prod_pos fun k _ ↦ hS_pos k
  have hpt (α : Fin (n + 1) → Fin (N + 1)) :
      |chaosSymmTensor c α| ^ (2 * ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) /
          (∏ k : Fin (n + 1), S k) ^ ((2 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) ≤
        (1 / (((n + 1 : ℕ) : ℝ) + 1)) *
          ((∑ k : Fin (n + 1), chaosSymmTensor c α ^ 2 / (r k (α k) * S k)) +
            (∏ k : Fin (n + 1), r k (α k)) / (∏ k : Fin (n + 1), S k)) := by
    by_cases hα : chaosSymmTensor c α = 0
    · rw [hα, abs_zero, Real.zero_rpow (by positivity), zero_div]
      exact mul_nonneg (by positivity) (add_nonneg
        (sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (mul_nonneg (hr_nn k (α k)) (hS_pos k).le))
        (div_nonneg (prod_nonneg fun k _ ↦ hr_nn k (α k)) hprodS_pos.le))
    · have hr_pos (k : Fin (n + 1)) : 0 < r k (α k) := lt_of_le_of_ne (hr_nn k (α k)) fun h ↦ by
        have hsq : chaosSymmTensor c α ^ 2 ≤ r k (α k) ^ 2 := by
          rw [hr_def, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
          simpa [insertAt, Fin.insertNth_removeNth, Function.update_eq_self] using
            single_le_sum (f := fun β ↦ chaosSymmTensor c (insertAt k (α k) β) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (mem_univ (k.removeNth α))
        have := lt_of_lt_of_le (sq_pos_of_ne_zero hα) hsq; rw [← h] at this; norm_num at this
      let z : Fin (n + 2) → ℝ :=
        Fin.snoc (fun k ↦ chaosSymmTensor c α ^ 2 / (r k (α k) * S k))
          ((∏ k : Fin (n + 1), r k (α k)) / (∏ k : Fin (n + 1), S k))
      let w : Fin (n + 2) → ℝ := fun _ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ)
      have hw1 : ∑ i ∈ (univ : Finset (Fin (n + 2))), w i = 1 := by
        simp only [w, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
          mul_inv_cancel₀ (by positivity : ((n + 2 : ℕ) : ℝ) ≠ 0)]
      have hz0 : ∀ i ∈ (univ : Finset (Fin (n + 2))), 0 ≤ z i := fun i _ ↦ by
        refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · simp only [z, Fin.snoc_last]
          exact div_nonneg (prod_nonneg fun k _ ↦ hr_nn k _) hprodS_pos.le
        · simp only [z, Fin.snoc_castSucc]
          exact div_nonneg (sq_nonneg _) (mul_pos (hr_pos k) (hS_pos k)).le
      have ham := Real.geom_mean_le_arith_mean_weighted univ w z (fun _ _ ↦ by positivity) hw1 hz0
      have hprod_z : ∏ i : Fin (n + 2), z i =
          |chaosSymmTensor c α| ^ (2 * (n + 1)) / (∏ k : Fin (n + 1), S k) ^ 2 := by
        rw [Fin.prod_univ_castSucc]
        simp only [z, Fin.snoc_last, Fin.snoc_castSucc, prod_div_distrib, prod_const, card_fin]
        rw [← sq_abs, ← pow_mul, mul_comm 2 (n + 1), prod_mul_distrib]
        have hr_ne : ∏ k : Fin (n + 1), r k (α k) ≠ 0 := (prod_pos fun k _ ↦ hr_pos k).ne'
        have hS_ne : ∏ k : Fin (n + 1), S k ≠ 0 := hprodS_pos.ne'; field_simp
      rw [show ∏ i : Fin (n + 2), z i ^ w i =
          |chaosSymmTensor c α| ^ (2 * ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) /
            (∏ k : Fin (n + 1), S k) ^ ((2 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) by
          dsimp only [w]; rw [← finset_prod_rpow univ z (fun i _ ↦ hz0 i (mem_univ i)), hprod_z,
            Real.div_rpow (pow_nonneg (abs_nonneg _) _) (sq_nonneg _),
            ← Real.rpow_natCast |chaosSymmTensor c α| (2 * (n + 1)),
            ← Real.rpow_mul (abs_nonneg _),
            ← Real.rpow_natCast (∏ k : Fin (n + 1), S k) 2, ← Real.rpow_mul hprodS_pos.le]
          congr 2 <;> push_cast <;> ring,
        show ∑ i : Fin (n + 2), w i * z i = (1 / (((n + 1 : ℕ) : ℝ) + 1)) *
            ((∑ k : Fin (n + 1), chaosSymmTensor c α ^ 2 / (r k (α k) * S k)) +
              (∏ k : Fin (n + 1), r k (α k)) / (∏ k : Fin (n + 1), S k)) by
          dsimp only [w]; rw [← mul_sum, Fin.sum_univ_castSucc]
          simp only [z, Fin.snoc_last, Fin.snoc_castSucc]; congr 2; push_cast; ring] at ham
      exact ham
  have hsum_le := sum_le_sum fun α (_ : α ∈ (univ : Finset (Fin (n + 1) → Fin (N + 1)))) ↦ hpt α
  rw [← sum_div, ← mul_sum, sum_add_distrib, sum_comm] at hsum_le
  have hk_sum (k : Fin (n + 1)) :
      (∑ α : Fin (n + 1) → Fin (N + 1), chaosSymmTensor c α ^ 2 / (r k (α k) * S k)) = 1 := by
    rw [← (Fin.insertNthEquiv (fun _ ↦ Fin (N + 1)) k).sum_comp, Fintype.sum_prod_type]
    have hinner (i₀ : Fin (N + 1)) : (∑ β : Fin n → Fin (N + 1),
        chaosSymmTensor c (insertAt k i₀ β) ^ 2 /
          (r k (insertAt k i₀ β k) * S k)) = r k i₀ / S k := by
      simp_rw [insertAt_same, ← sum_div, show ∑ β : Fin n → Fin (N + 1),
        chaosSymmTensor c (insertAt k i₀ β) ^ 2 = r k i₀ ^ 2 by
        rw [hr_def, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]]
      by_cases hr0 : r k i₀ = 0
      · simp [hr0]
      · have hS_ne : S k ≠ 0 := (hS_pos k).ne'; field_simp
    change (∑ i₀ : Fin (N + 1), ∑ β : Fin n → Fin (N + 1),
      chaosSymmTensor c (insertAt k i₀ β) ^ 2 / (r k (insertAt k i₀ β k) * S k)) = 1
    simp_rw [hinner, ← sum_div, ← hS_def, div_self (hS_pos k).ne']
  rw [show (∑ α : Fin (n + 1) → Fin (N + 1),
      (∏ k : Fin (n + 1), r k (α k)) / (∏ k : Fin (n + 1), S k)) = 1 by
    rw [← sum_div, ← Fintype.prod_sum (fun k i₀ ↦ r k i₀)]; simp_rw [← hS_def]
    exact div_self hprodS_pos.ne'] at hsum_le
  simp_rw [hk_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_le
  rwa [one_div_mul_cancel (by positivity), div_le_one (Real.rpow_pos_of_pos hprodS_pos _)]
    at hsum_le

private lemma blei_rademacherChaos_real_cube_succ {n N : ℕ}
    (c : {k : Fin (n + 1) → Fin (N + 1) // StrictMono k} → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ ε : Fin (N + 1) → ℤˣ, |chaosPoly c (fun j ↦ ((ε j : ℤ) : ℝ))| ≤ M) :
    (∑ k, |c k| ^ (2 * ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1))) ^
        ((((n + 1 : ℕ) : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ≤
      (bleiChaosConst (n + 1) / 2) * M := by
  classical
  let d : ℕ := n + 1
  let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
  have hq_pos : 0 < q := by dsimp [q, d]; positivity
  have hq_inv : q⁻¹ = ((d : ℝ) + 1) / (2 * (d : ℝ)) := by dsimp [q]; rw [inv_div]
  let r : Fin d → Fin (N + 1) → ℝ := fun k i₀ ↦
    Real.sqrt (∑ β : Fin n → Fin (N + 1), chaosSymmTensor c (insertAt k i₀ β) ^ 2)
  let S : Fin d → ℝ := fun k ↦ ∑ i₀ : Fin (N + 1), r k i₀
  have hS_nn (k : Fin d) : 0 ≤ S k := sum_nonneg fun i₀ _ ↦ Real.sqrt_nonneg _
  by_cases hzero : ∃ k : Fin d, S k = 0
  · obtain ⟨k₀, hk₀⟩ := hzero
    have hsymm0 (α : Fin d → Fin (N + 1)) : chaosSymmTensor c α = 0 := by
      have hsq := congrArg (· ^ 2)
        ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _).1 hk₀ (α k₀) (mem_univ _))
      rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), zero_pow (by norm_num)] at hsq
      have ht := (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 hsq
        (k₀.removeNth α) (mem_univ _)
      simp only [insertAt, Fin.insertNth_removeNth, Function.update_eq_self] at ht
      exact sq_eq_zero_iff.1 ht
    have hc0 (k : {k : Fin d → Fin (N + 1) // StrictMono k}) : c k = 0 := by
      have h := chaosSymmTensor_strictMono_comp c k (Equiv.refl (Fin d))
      rw [Equiv.coe_refl, Function.comp_id, hsymm0] at h
      exact (div_eq_zero_iff.1 h.symm).resolve_right (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))
    rw [show (2 * ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) = q from rfl,
      show (((n + 1 : ℕ) : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ)) = q⁻¹ from hq_inv.symm,
      show (∑ k, |c k| ^ q) ^ q⁻¹ = 0 by simp [hc0, hq_pos.ne', (inv_pos.2 hq_pos).ne']]
    exact mul_nonneg (div_nonneg (bleiChaosConst_pos d).le zero_le_two) hM
  · push Not at hzero
    have hS_pos (k : Fin d) : 0 < S k := lt_of_le_of_ne (hS_nn k) (Ne.symm (hzero k))
    have hsum_α := sum_rpow_chaosSymmTensor_le c r (fun _ _ ↦ rfl) S (fun _ ↦ rfl) hS_pos
    let B : ℝ := (3 : ℝ) ^ ((n : ℝ) / 2) * ((d : ℝ) ^ d / (d.factorial : ℝ)) * M
    have hprod_S : ∏ k : Fin d, S k ≤ B ^ d := by
      have hle (s : Finset (Fin d)) : ∏ k ∈ s, S k ≤ B ^ s.card := by
        induction s using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [prod_insert ha, card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (blei_slice_sum_le c hbound a) ih (prod_nonneg fun _ _ ↦ hS_nn _)
            (by positivity)
      simpa using hle univ
    have hnorm_symm : (∑ α : Fin d → Fin (N + 1), |chaosSymmTensor c α| ^ q) ^ q⁻¹ ≤ B := by
      have hprod_le : (∏ k : Fin d, S k) ^ ((2 : ℝ) / ((d : ℝ) + 1)) ≤ B ^ q :=
        (Real.rpow_le_rpow (prod_nonneg fun k _ ↦ hS_nn k) hprod_S (by positivity)).trans_eq (by
          rw [← Real.rpow_natCast B d, ← Real.rpow_mul (by positivity)]; congr 1; dsimp [q]; ring)
      exact (Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity) (hsum_α.trans hprod_le)
        (inv_nonneg.2 hq_pos.le)).trans_eq
        (by rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one])
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos d)
    have hsum_rel : ∑ α : Fin d → Fin (N + 1), |chaosSymmTensor c α| ^ q =
        (d.factorial : ℝ) ^ (1 - q) * ∑ k, |c k| ^ q := by
      rw [sum_injective_eq_sum_strictMono_perm _ fun α hα ↦ by
        simp [chaosSymmTensor_def, hα, Real.zero_rpow hq_pos.ne']]
      simp_rw [show ∀ k : {k : Fin d → Fin (N + 1) // StrictMono k},
          ∑ σ : Equiv.Perm (Fin d), |chaosSymmTensor c (k.1 ∘ ⇑σ)| ^ q =
            (d.factorial : ℝ) ^ (1 - q) * |c k| ^ q from fun k ↦ by
        simp_rw [show ∀ σ : Equiv.Perm (Fin d), |chaosSymmTensor c (k.1 ∘ ⇑σ)| ^ q =
            (d.factorial : ℝ) ^ (-q) * |c k| ^ q from fun σ ↦ by
          rw [chaosSymmTensor_strictMono_comp, abs_div, abs_of_nonneg hfac_pos.le,
            Real.div_rpow (abs_nonneg _) hfac_pos.le, div_eq_mul_inv,
            ← Real.rpow_neg hfac_pos.le, mul_comm],
          sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        congr 1; rw [Real.rpow_sub hfac_pos, Real.rpow_one, Real.rpow_neg hfac_pos.le,
          div_eq_mul_inv], ← mul_sum]
      convert rfl
    have hnorm_c : (∑ k, |c k| ^ q) ^ q⁻¹ = (d.factorial : ℝ) ^ (((d : ℝ) - 1) / (2 * (d : ℝ))) *
          (∑ α : Fin d → Fin (N + 1), |chaosSymmTensor c α| ^ q) ^ q⁻¹ := by
      rw [show ∑ k, |c k| ^ q = (d.factorial : ℝ) ^ (q - 1) *
          ∑ α : Fin d → Fin (N + 1), |chaosSymmTensor c α| ^ q by
        rw [hsum_rel, ← mul_assoc, ← Real.rpow_add hfac_pos,
          show (q - 1) + (1 - q) = 0 by ring, Real.rpow_zero, one_mul],
        Real.mul_rpow (Real.rpow_nonneg hfac_pos.le _) (sum_nonneg fun _ _ ↦ by positivity),
        ← Real.rpow_mul hfac_pos.le]
      congr 2; rw [hq_inv]; dsimp [q]; field_simp; ring
    have hconst_eq : (d.factorial : ℝ) ^ (((d : ℝ) - 1) / (2 * (d : ℝ))) * B =
        (bleiChaosConst d / 2) * M := by
      rw [bleiChaosConst_def, show ((d : ℝ) - 1) / 2 = (n : ℝ) / 2 by dsimp [d]; push_cast; ring]
      dsimp [B]; ring
    rw [show (2 * ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) = q from rfl,
      show (((n + 1 : ℕ) : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ)) = q⁻¹ from hq_inv.symm,
      hnorm_c, ← hconst_eq]
    exact mul_le_mul_of_nonneg_left hnorm_symm (Real.rpow_nonneg hfac_pos.le _)

/-- **Blei's real-coefficient $\ell_{2d/(d+1)}$-Sidon inequality on finite sign cubes.** For
`d ≥ 1`, `N : ℕ`, real coefficients `c` on strictly increasing `d`-tuples in `Fin (N + 1)`, and
`M ≥ 0` bounding the tetrahedral Rademacher chaos on `Fin (N + 1) → ℤˣ`,
`(∑ k, |c k| ^ (2d / (d + 1))) ^ ((d + 1) / (2d)) ≤ (bleiChaosConst d / 2) * M`. -/
theorem blei_rademacherChaos_real_cube {d N : ℕ} (hd : 1 ≤ d)
    (c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ ε : Fin (N + 1) → ℤˣ, |∑ k, c k * ∏ i : Fin d, ((ε (k.1 i) : ℤ) : ℝ)| ≤ M) :
    (∑ k, |c k| ^ (2 * (d : ℝ) / ((d : ℝ) + 1))) ^ (((d : ℝ) + 1) / (2 * (d : ℝ))) ≤
      (bleiChaosConst d / 2) * M := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact blei_rademacherChaos_real_cube_succ c hM hbound

/-- **Blei's complex-coefficient $\ell_{2d/(d+1)}$-Sidon inequality on finite sign cubes.** For
`d ≥ 1`, `N : ℕ`, complex coefficients `c` on strictly increasing `d`-tuples in `Fin (N + 1)`, and
`M ≥ 0` bounding the tetrahedral Rademacher chaos on `Fin (N + 1) → ℤˣ`,
`(∑ k, ‖c k‖ ^ (2d / (d + 1))) ^ ((d + 1) / (2d)) ≤ bleiChaosConst d * M`. -/
theorem blei_rademacherChaos_complex_cube {d N : ℕ} (hd : 1 ≤ d)
    (c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ ε : Fin (N + 1) → ℤˣ, ‖∑ k, c k * ∏ i : Fin d, ((ε (k.1 i) : ℤ) : ℂ)‖ ≤ M) :
    (∑ k, ‖c k‖ ^ (2 * (d : ℝ) / ((d : ℝ) + 1))) ^ (((d : ℝ) + 1) / (2 * (d : ℝ))) ≤
      bleiChaosConst d * M := by
  let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
  have hq_ge : 1 ≤ q := by
    have : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
    dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge
  have hprod_re (ε : Fin (N + 1) → ℤˣ) (k : {k : Fin d → Fin (N + 1) // StrictMono k}) :
      (∏ i : Fin d, ((ε (k.1 i) : ℤ) : ℂ)) = ((∏ i : Fin d, ((ε (k.1 i) : ℤ) : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  have hre_bd (ε : Fin (N + 1) → ℤˣ) :
      |∑ k, (c k).re * ∏ i : Fin d, ((ε (k.1 i) : ℤ) : ℝ)| ≤ M :=
    (show ∑ k, (c k).re * ∏ i : Fin d, ((ε (k.1 i) : ℤ) : ℝ) =
        (∑ k, c k * ∏ i : Fin d, ((ε (k.1 i) : ℤ) : ℂ)).re by
      rw [Complex.re_sum]; exact sum_congr rfl fun k _ ↦ by
        rw [hprod_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]) ▸ (Complex.abs_re_le_norm _).trans (hbound ε)
  have him_bd (ε : Fin (N + 1) → ℤˣ) :
      |∑ k, (c k).im * ∏ i : Fin d, ((ε (k.1 i) : ℤ) : ℝ)| ≤ M :=
    (show ∑ k, (c k).im * ∏ i : Fin d, ((ε (k.1 i) : ℤ) : ℝ) =
        (∑ k, c k * ∏ i : Fin d, ((ε (k.1 i) : ℤ) : ℂ)).im by
      rw [Complex.im_sum]; exact sum_congr rfl fun k _ ↦ by
        rw [hprod_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          zero_add]) ▸ (Complex.abs_im_le_norm _).trans (hbound ε)
  have hnorm_le : ∑ k, ‖c k‖ ^ q ≤ ∑ k, |(|(c k).re| + |(c k).im|)| ^ q := sum_le_sum fun k _ ↦
    Real.rpow_le_rpow (norm_nonneg _)
      ((Complex.norm_le_abs_re_add_abs_im (c k)).trans_eq (abs_of_nonneg (by positivity)).symm)
      hq_pos.le
  rw [← show 1 / q = ((d : ℝ) + 1) / (2 * (d : ℝ)) by dsimp [q]; rw [one_div_div]]
  calc (∑ k, ‖c k‖ ^ q) ^ (1 / q)
      ≤ (∑ k, |(|(c k).re| + |(c k).im|)| ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity) hnorm_le (by positivity)
    _ ≤ (∑ k, |(c k).re| ^ q) ^ (1 / q) + (∑ k, |(c k).im| ^ q) ^ (1 / q) := by
        simpa [abs_abs] using Real.Lp_add_le univ (fun k ↦ |(c k).re|) (fun k ↦ |(c k).im|) hq_ge
    _ ≤ (bleiChaosConst d / 2) * M + (bleiChaosConst d / 2) * M := by
        have hinv : 1 / q = ((d : ℝ) + 1) / (2 * (d : ℝ)) := by dsimp [q]; rw [one_div_div]
        exact add_le_add (hinv ▸ blei_rademacherChaos_real_cube hd (fun k ↦ (c k).re) hM hre_bd)
          (hinv ▸ blei_rademacherChaos_real_cube hd (fun k ↦ (c k).im) hM him_bd)
    _ = bleiChaosConst d * M := by ring

end CubeBounds

/-! ### 4. Global $\ell_{2d/(d+1)}$-Sidon Theorems and Non-Vacuity Witness -/

section GlobalSidon

private lemma exists_mem_of_measure_pos_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set Ω} {P : Ω → Prop} (hS : 0 < μ S) (hP : ∀ᵐ ω ∂μ, P ω) : ∃ ω ∈ S, P ω := by
  by_contra hnone; push Not at hnone
  exact hS.not_ge ((measure_mono (show S ⊆ {ω : Ω | ¬ P ω} from
    fun ω hω hp ↦ hnone ω hω hp)).trans (ae_iff.1 hP).le)

private lemma sum_lift_strictMono {d N : ℕ} {M : Type*} [AddCommMonoid M]
    (s : Finset {k : Fin d → ℕ // StrictMono k}) (hs : ∀ k ∈ s, ∀ i : Fin d, k.1 i ≤ N)
    (g : {k : Fin d → ℕ // StrictMono k} → M) :
    let lift : {k : Fin d → Fin (N + 1) // StrictMono k} → {k : Fin d → ℕ // StrictMono k} :=
      fun k ↦ ⟨fun i ↦ (k.1 i).1, fun _ _ h ↦ k.2 h⟩
    (∑ k, if lift k ∈ s then g (lift k) else 0) = ∑ k ∈ s, g k := by
  classical
  intro lift
  have hinj : Function.Injective lift := fun _ _ h ↦ by
    ext i; exact congr_fun (congr_arg Subtype.val h) i
  have hzero : ∑ k ∈ univ.filter (fun k ↦ ¬ lift k ∈ s), (if lift k ∈ s then g (lift k) else 0) =
      0 := sum_eq_zero fun k hk ↦ by simp [(mem_filter.1 hk).2]
  rw [← sum_filter_add_sum_filter_not univ (fun k ↦ lift k ∈ s), hzero, add_zero]
  exact sum_bij (fun k _ ↦ lift k) (fun _ hk ↦ (mem_filter.1 hk).2) (fun _ _ _ _ h ↦ hinj h)
    (fun k hk ↦ ⟨⟨fun i ↦ ⟨k.1 i, Nat.lt_succ_of_le (hs k hk i)⟩, fun _ _ h ↦ k.2 h⟩,
      by simp [lift, hk], by ext i; rfl⟩) (fun k hk ↦ by simp [(mem_filter.1 hk).2])

private lemma rademacherChaos_isQSidonSystemWith_of_realize {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : ℕ → Ω → ℂ)
    (hrealize : ∀ (N : ℕ) (s : Finset {k : Fin d → ℕ // StrictMono k})
      (a : {k : Fin d → ℕ // StrictMono k} → ℂ) (M : ℝ),
      (∀ᵐ ω ∂μ, ‖∑ k ∈ s, a k * ∏ i : Fin d, f (k.1 i) ω‖ ≤ M) →
      ∀ ε : Fin (N + 1) → ℤˣ, ∃ ω : Ω, (∀ j : Fin (N + 1), f j.1 ω = ((ε j : ℤ) : ℂ)) ∧
        ‖∑ k ∈ s, a k * ∏ i : Fin d, f (k.1 i) ω‖ ≤ M) :
    IsQSidonSystemWith (2 * (d : ℝ) / ((d : ℝ) + 1)) (bleiChaosConst d)
      (fun (k : {k : Fin d → ℕ // StrictMono k}) (ω : Ω) ↦ ∏ i : Fin d, f (k.1 i) ω) μ := by
  classical
  refine IsQSidonSystemWith.of_sup_le (bleiChaosConst_pos d) fun s a M hM hae ↦ ?_
  let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  let N : ℕ := s.sup fun k ↦ univ.sup k.1
  have hs : ∀ k ∈ s, ∀ i : Fin d, k.1 i ≤ N := fun k hk i ↦
    le_trans (le_sup (f := k.1) (mem_univ i)) (le_sup (f := fun k ↦ univ.sup k.1) hk)
  let lift : {k : Fin d → Fin (N + 1) // StrictMono k} → {k : Fin d → ℕ // StrictMono k} :=
    fun k ↦ ⟨fun i ↦ (k.1 i).1, fun _ _ h ↦ k.2 h⟩
  let c : {k : Fin d → Fin (N + 1) // StrictMono k} → ℂ :=
    fun k ↦ if lift k ∈ s then a (lift k) else 0
  have hc_bound (ε : Fin (N + 1) → ℤˣ) : ‖∑ k, c k * ∏ i : Fin d, ((ε (k.1 i) : ℤ) : ℂ)‖ ≤ M := by
    obtain ⟨ω, hω_eq, hω_bd⟩ := hrealize N s a M hae ε
    rw [show (∑ k, c k * ∏ i : Fin d, ((ε (k.1 i) : ℤ) : ℂ)) =
        ∑ k, if lift k ∈ s then a (lift k) * ∏ i : Fin d, f ((lift k).1 i) ω else 0 from
      sum_congr rfl fun k _ ↦ by
        dsimp only [c]
        split_ifs with hk <;>
          [exact congrArg (a (lift k) * ·) (prod_congr rfl fun i _ ↦ (hω_eq (k.1 i)).symm); simp],
      sum_lift_strictMono s hs fun k ↦ a k * ∏ i : Fin d, f (k.1 i) ω]
    exact hω_bd
  have hsum_c : (∑ k, ‖c k‖ ^ q) = ∑ k ∈ s, ‖a k‖ ^ q := by
    rw [show (∑ k, ‖c k‖ ^ q) = ∑ k, if lift k ∈ s then ‖a (lift k)‖ ^ q else 0 from
      sum_congr rfl fun k _ ↦ by dsimp only [c]; split_ifs <;> simp [Real.zero_rpow hq_pos.ne']]
    exact sum_lift_strictMono s hs fun k ↦ ‖a k‖ ^ q
  have hreal := blei_rademacherChaos_complex_cube hd c hM hc_bound
  rw [hsum_c] at hreal; simpa [one_div_div] using hreal

/-- **Blei's $\ell_{2d/(d+1)}$-Sidon inequality on the infinite sign cube.** For `d ≥ 1`, the
classical $d$-th order Rademacher chaos `k ↦ (ω ↦ ∏ i, (ω (k i) : ℂ))` is a
`(2d / (d + 1), bleiChaosConst d)`-Sidon system on `(ℕ → ℤˣ, rademacherCubeMeasure ℕ)`. -/
theorem rademacherChaos_isQSidonSystemWith_cube {d : ℕ} (hd : 1 ≤ d) :
    IsQSidonSystemWith (2 * (d : ℝ) / ((d : ℝ) + 1)) (bleiChaosConst d)
      (fun (k : {k : Fin d → ℕ // StrictMono k}) (ω : ℕ → ℤˣ) ↦
        ∏ i : Fin d, ((ω (k.1 i) : ℤ) : ℂ)) (ProbabilityTheory.rademacherCubeMeasure ℕ) := by
  refine rademacherChaos_isQSidonSystemWith_of_realize hd
    (ProbabilityTheory.rademacherCubeMeasure ℕ) (fun j ω ↦ ((ω j : ℤ) : ℂ))
    fun N s a M hae ε ↦ ?_
  let cyl : Set (ℕ → ℤˣ) :=
    (range (N + 1) : Set ℕ).pi fun j ↦ if hj : j < N + 1 then {ε ⟨j, hj⟩} else Set.univ
  have hcyl_pos : 0 < ProbabilityTheory.rademacherCubeMeasure ℕ cyl := by
    rw [ProbabilityTheory.rademacherCubeMeasure_def, Measure.infinitePi_pi]
    · rw [prod_congr rfl fun j hj ↦ by
          simp only [mem_range.1 hj, ↓reduceDIte]
          exact ProbabilityTheory.rademacherUnitMeasure_singleton _, prod_const, card_range]
      exact ENNReal.pow_pos (by norm_num) _
    · intro j hj; simp only [mem_range.1 hj, ↓reduceDIte]
      exact ProbabilityTheory.measurableSet_unitsInt _
  obtain ⟨ω, hω_mem, hω_bd⟩ := exists_mem_of_measure_pos_of_ae hcyl_pos hae
  refine ⟨ω, fun j ↦ ?_, hω_bd⟩
  rw [show ω j.1 = ε j by simpa [j.2] using hω_mem j.1 (mem_range.2 j.2)]

private lemma walshRoot_two : QMC.walshRoot 2 = -1 := by
  rw [QMC.walshRoot_def, show 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) =
    Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

/-- **Blei's $\ell_{2d/(d+1)}$-Sidon inequality on `[0, 1)`.** For `d ≥ 1`, the classical $d$-th
order Walsh--Rademacher chaos `k ↦ (x ↦ ∏ i, QMC.walsh 2 (2 ^ k i) x)` is a
`(2d / (d + 1), bleiChaosConst d)`-Sidon system on `([0, 1), volume.restrict (Set.Ico 0 1))`. -/
theorem rademacherChaos_isQSidonSystemWith_unitInterval {d : ℕ} (hd : 1 ≤ d) :
    IsQSidonSystemWith (2 * (d : ℝ) / ((d : ℝ) + 1)) (bleiChaosConst d)
      (fun (k : {k : Fin d → ℕ // StrictMono k}) (x : ℝ) ↦
        ∏ i : Fin d, QMC.walsh 2 (2 ^ (k.1 i)) x) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  refine rademacherChaos_isQSidonSystemWith_of_realize hd
    (volume.restrict (Set.Ico (0 : ℝ) 1)) (fun j x ↦ QMC.walsh 2 (2 ^ j) x)
    fun N s a M hae ε ↦ ?_
  let ξ : ℕ → ℕ := fun j ↦
    if hj : j < N + 1 then (if ε ⟨N - j, by omega⟩ = 1 then 0 else 1) else 0
  have hξ_lt : ∀ j < N + 1, ξ j < 2 := fun j hj ↦ by
    dsimp only [ξ]; simp only [hj, ↓reduceDIte]; split_ifs <;> norm_num
  let cNat : ℕ := ∑ j ∈ range (N + 1), ξ j * 2 ^ j
  have hcNat_lt : cNat < 2 ^ (N + 1) := QMC.sum_lt_pow_of_digits_lt two_pos hξ_lt
  let cell : Set ℝ :=
    Set.Ico ((cNat : ℝ) / (2 : ℝ) ^ (N + 1)) (((cNat + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1))
  have hcell_pos : 0 < (volume.restrict (Set.Ico (0 : ℝ) 1)) cell := by
    have hcell_sub : cell ⊆ Set.Ico (0 : ℝ) 1 := fun x hx ↦ ⟨le_trans (by positivity) hx.1,
      lt_of_lt_of_le hx.2 ((div_le_one (by positivity)).2 (by
        exact_mod_cast (by omega : cNat + 1 ≤ 2 ^ (N + 1))))⟩
    rw [Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.2 hcell_sub, Real.volume_Ico]
    exact ENNReal.ofReal_pos.2 (sub_pos.2 (div_lt_div_of_pos_right (by norm_cast; omega)
      (by positivity)))
  obtain ⟨x, hx_mem, hx_bd⟩ := exists_mem_of_measure_pos_of_ae hcell_pos hae
  refine ⟨x, fun j ↦ ?_, hx_bd⟩
  have hfin : (⟨N - (N - j.1), by omega⟩ : Fin (N + 1)) = j := by ext; dsimp; have := j.2; omega
  rw [show QMC.walsh 2 (2 ^ j.1) x = QMC.walshRoot 2 ^ QMC.realDigit 2 x j.1 by
      simpa using QMC.walsh_single_digit (b := 2) (κ := 1) (d := j.1) one_lt_two one_lt_two x,
    walshRoot_two, show QMC.realDigit 2 x j.1 = QMC.digit 2 cNat (N - j.1) by
      simpa [Nat.add_sub_cancel] using QMC.realDigit_of_mem_cell (b := 2) (M := N + 1)
        (c := cNat) (a := j.1) one_lt_two j.2 (by simpa using hx_mem.1) (by simpa using hx_mem.2),
    QMC.digit_sum_mul_pow two_pos hξ_lt (by omega)]
  dsimp only [ξ]; simp only [show N - j.1 < N + 1 by omega, ↓reduceDIte, hfin]
  rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]

/-- **Global $\ell_{2d/(d+1)}$-Sidon property on the infinite sign cube.** For `d ≥ 1`, the
classical $d$-th order Rademacher chaos is an $\ell_{2d/(d+1)}$-Sidon system on
`(ℕ → ℤˣ, ProbabilityTheory.rademacherCubeMeasure ℕ)`. -/
theorem rademacherChaos_isQSidonSystem_cube {d : ℕ} (hd : 1 ≤ d) :
    IsQSidonSystem (2 * (d : ℝ) / ((d : ℝ) + 1))
      (fun (k : {k : Fin d → ℕ // StrictMono k}) (ω : ℕ → ℤˣ) ↦
        ∏ i : Fin d, ((ω (k.1 i) : ℤ) : ℂ)) (ProbabilityTheory.rademacherCubeMeasure ℕ) :=
  (rademacherChaos_isQSidonSystemWith_cube hd).isQSidonSystem (bleiChaosConst_pos d)

/-- **Global $\ell_{2d/(d+1)}$-Sidon property on `[0, 1)`.** For `d ≥ 1`, the classical $d$-th
order Walsh--Rademacher chaos is an $\ell_{2d/(d+1)}$-Sidon system on
`([0, 1), volume.restrict (Set.Ico 0 1))`. -/
theorem rademacherChaos_isQSidonSystem_unitInterval {d : ℕ} (hd : 1 ≤ d) :
    IsQSidonSystem (2 * (d : ℝ) / ((d : ℝ) + 1))
      (fun (k : {k : Fin d → ℕ // StrictMono k}) (x : ℝ) ↦
        ∏ i : Fin d, QMC.walsh 2 (2 ^ (k.1 i)) x) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  (rademacherChaos_isQSidonSystemWith_unitInterval hd).isQSidonSystem (bleiChaosConst_pos d)

/-- **Non-vacuity witness at `d = 2` on `[0, 1)`.** For `d = 2` (`q = 4/3`), the bilinear
Walsh--Rademacher chaos system satisfies `(4/3, bleiChaosConst 2)`-Sidonicity, attains norm `2` at
`x = 1/16` on `(0, 1) + (0, 2)`, and satisfies `(2 : ℝ) ^ (3 / 4) ≤ bleiChaosConst 2 * 2`. -/
theorem rademacherChaos_d2_unitInterval_witness :
    let γ : {k : Fin 2 → ℕ // StrictMono k} → ℝ → ℂ :=
      fun k x ↦ ∏ i : Fin 2, QMC.walsh 2 (2 ^ (k.1 i)) x
    let k₀ : {k : Fin 2 → ℕ // StrictMono k} := ⟨![0, 1], by decide⟩
    let k₁ : {k : Fin 2 → ℕ // StrictMono k} := ⟨![0, 2], by decide⟩
    IsQSidonSystemWith (4 / 3 : ℝ) (bleiChaosConst 2) γ (volume.restrict (Set.Ico (0 : ℝ) 1)) ∧
      k₀ ≠ k₁ ∧ ‖γ k₀ (1 / 16 : ℝ) + γ k₁ (1 / 16 : ℝ)‖ = 2 ∧
      (2 : ℝ) ^ (3 / 4 : ℝ) ≤ bleiChaosConst 2 * 2 := by
  have hsidon : IsQSidonSystemWith (4 / 3 : ℝ) (bleiChaosConst 2)
      (fun (k : {k : Fin 2 → ℕ // StrictMono k}) (x : ℝ) ↦
        ∏ i : Fin 2, QMC.walsh 2 (2 ^ (k.1 i)) x) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    (show (2 * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1)) = (4 / 3 : ℝ) by norm_num) ▸
      rademacherChaos_isQSidonSystemWith_unitInterval (d := 2) (by decide)
  let k₀ : {k : Fin 2 → ℕ // StrictMono k} := ⟨![0, 1], by decide⟩
  let k₁ : {k : Fin 2 → ℕ // StrictMono k} := ⟨![0, 2], by decide⟩
  have hne : k₀ ≠ k₁ := fun h ↦ by have := congr_arg (fun k ↦ k.1 1) h; simp [k₀, k₁] at this
  have hwalsh_zero (j : ℕ) (hj : j ≤ 2) : QMC.walsh 2 (2 ^ j) (1 / 16 : ℝ) = 1 := by
    have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show QMC.walsh 2 (2 ^ j) (1 / 16 : ℝ) = QMC.walshRoot 2 ^ QMC.realDigit 2 (1 / 16 : ℝ) j
        by simpa using QMC.walsh_single_digit (b := 2) (κ := 1) (d := j) one_lt_two one_lt_two _,
      QMC.realDigit_def, Nat.floor_eq_zero.2 (by norm_num at hpow ⊢; linarith), Nat.zero_mod,
      pow_zero]
  refine ⟨hsidon, hne, ?_, ?_⟩
  · dsimp only; rw [Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hwalsh_zero 0 (by omega),
      hwalsh_zero 1 (by omega), hwalsh_zero 2 (by omega), mul_one, one_add_one_eq_two]; norm_num
  · let a : {k : Fin 2 → ℕ // StrictMono k} → ℂ := fun k ↦ if k = k₀ ∨ k = k₁ then 1 else 0
    have hle_ess : eLpNormEssSup (fun x ↦ ∑ k ∈ ({k₀, k₁} : Finset _),
        a k * ∏ i : Fin 2, QMC.walsh 2 (2 ^ (k.1 i)) x)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) ≤ 2 :=
      eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ by
        rw [Finset.sum_pair hne, ← ofReal_norm, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        exact ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans_eq (by
          simp only [a, true_or, or_true, ↓reduceIte, one_mul, norm_prod, QMC.norm_walsh,
            prod_const_one]; norm_num)))
    have hess := (hsidon {k₀, k₁} a).trans (mul_le_mul_of_nonneg_left hle_ess bot_le)
    rw [Finset.sum_pair hne] at hess
    simpa only [a, true_or, or_true, ↓reduceIte, norm_one, Real.one_rpow, one_add_one_eq_two,
      show (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 by norm_num, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (bleiChaosConst_pos 2).le,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (bleiChaosConst_pos 2).le zero_le_two)] using hess
end GlobalSidon
end MeasureTheory
