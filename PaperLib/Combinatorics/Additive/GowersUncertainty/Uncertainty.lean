module

public import PaperLib.Combinatorics.Additive.GowersUncertainty.CubeCount
public import PaperLib.Combinatorics.Additive.GowersUncertainty.SelfDuality

/-!
# Additive Energy Uncertainty, Admissible Gowers Exponents, and Combinatorial Equivalences

Additive energy uncertainty and equality rigidity on `Fin d → ZMod N`, admissible Gowers $U^k$
exponents, the higher-order Gowers uncertainty conjecture, and cube-count / minimum Fourier weight
equivalences.

## Main declarations

* `Finset.eq_of_subset_of_cubeCount_eq`, `Finset.IsAddCoset.gowersNorm_indicator_rpow`,
  `Finset.gowersNorm_two_indicator_rpow_eq_div_card_iff`,
  `Finset.IsAddCoset.minFourierWeight_pow_eq_cubeCount`.
* `ZMod.mul_gowersNorm_indicator_prodDFT_rpow_of_isModulatedCosetIndicator`,
  `ZMod.mul_gowersNorm_indicator_prodDFT_rpow_cosetIndicator`,
  `ZMod.card_mul_gowersNorm_indicator_dotOrtho_rpow`.
* `ZMod.pow_three_le_pow_three_mul_addEnergy`, `ZMod.additive_energy_uncertainty`,
  `ZMod.gowers_u2_uncertainty`, `ZMod.gowersNorm_two_indicator_rpow_le_div_card`,
  `ZMod.gowersNorm_two_indicator_rpow_eq_div_card_iff`, `ZMod.gowers_u2_uncertainty_eq_iff`.
* `ZMod.HasGowersUncertaintyExponent`, `ZMod.GowersUncertaintyConjectureAt`,
  `ZMod.GowersUncertaintyConjecture`, `ZMod.hasGowersUncertaintyExponent_iff_forall_neZero`,
  `ZMod.gowersUncertaintyConjectureAt_two`, `ZMod.hasGowersUncertaintyExponent_zero`,
  `ZMod.HasGowersUncertaintyExponent.anti`,
  `ZMod.le_two_pow_div_succ_of_hasGowersUncertaintyExponent`.
* `ZMod.one_le_mul_gowersNorm_indicator_rpow_iff_cubeCount`,
  `ZMod.gowersUncertaintyConjectureAt_iff_cubeCount`, `ZMod.minFourierWeight`,
  `ZMod.exists_eq_minFourierWeight`, `ZMod.card_le_minFourierWeight_mul_card`,
  `ZMod.minFourierWeight_mul_card_of_isAddCoset`,
  `ZMod.gowersUncertaintyConjectureAt_iff_minFourierWeight`,
  `ZMod.minFourierWeight_pow_le_cubeCount_of_le_maxCosetCard`,
  `ZMod.div_minFourierWeight_pow_three_eq_cubeCount_two_iff`,
  `ZMod.gowersUncertaintyConjectureAt_iff_prodDFT`.
-/

public section

open Finset
open scoped BigOperators Pointwise

private lemma cube_root_le_mul_of_pow_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 3 ≤ b ^ 3 * c) : a ≤ b * c ^ ((1 : ℝ) / 3) := by
  have hrt := Real.rpow_le_rpow (pow_nonneg ha 3) h (by positivity : (0 : ℝ) ≤ 1 / 3)
  rwa [← Real.rpow_natCast a 3, ← Real.rpow_mul ha, Real.mul_rpow (pow_nonneg hb 3) hc,
    ← Real.rpow_natCast b 3, ← Real.rpow_mul hb,
    show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hrt

private lemma cube_root_mul_of_pow_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 3 = b ^ 3 * c) : a = b * c ^ ((1 : ℝ) / 3) := by
  have hrt := congr_arg (fun r : ℝ ↦ r ^ ((1 : ℝ) / 3)) h
  rwa [← Real.rpow_natCast a 3, ← Real.rpow_mul ha, Real.mul_rpow (pow_nonneg hb 3) hc,
    ← Real.rpow_natCast b 3, ← Real.rpow_mul hb,
    show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hrt

private lemma rpow_one_third_le_of_le_pow_three {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (h : c ≤ b ^ 3) : c ^ ((1 : ℝ) / 3) ≤ b := by
  have hrt := Real.rpow_le_rpow hc h (by positivity : (0 : ℝ) ≤ 1 / 3)
  rwa [← Real.rpow_natCast b 3, ← Real.rpow_mul hb,
    show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at hrt

/-! ### General Finite-Group Cube-Count Uniqueness and Coset Indicator Norms -/

namespace Finset
section CubeCountGeneral
variable {G : Type*} [AddCommMonoid G] [Fintype G]
/-- If $A \subseteq B$ are finsets with equal $k$-cube counts $T_k(A) = T_k(B)$, then $A = B$. -/
theorem eq_of_subset_of_cubeCount_eq {k : ℕ} {A B : Finset G} (hAB : A ⊆ B)
    (hEq : A.cubeCount k = B.cubeCount k) : A = B := by
  classical
  let P (C : Finset G) := Finset.univ.filter fun p : G × (Fin k → G) ↦
    ∀ ω : Fin k → Bool, p.1 + AddCommGroup.cubeShift ω p.2 ∈ C
  have hPeq : P A = P B := Finset.eq_of_subset_of_card_le (fun p hp ↦ by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact fun ω ↦ hAB (hp ω))
    (by rw [← Finset.cubeCount_def k A, ← Finset.cubeCount_def k B, hEq])
  refine Finset.Subset.antisymm hAB fun b hb ↦ ?_
  have hbA : (b, (0 : Fin k → G)) ∈ P A := hPeq ▸ by
    simp [P, AddCommGroup.cubeShift_zero_right, hb]
  simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hbA
  simpa [AddCommGroup.cubeShift_const_false] using hbA (fun _ ↦ false)
end CubeCountGeneral

section GowersCosetIndicator
variable {G : Type*} [AddCommGroup G] [Fintype G]
/-- Normalized Gowers $U^k$ norm of any additive coset indicator:
$\|1_A\|_{U^k(G)}^{2^k / (k + 1)} = |A| / |G|$. -/
theorem IsAddCoset.gowersNorm_indicator_rpow {A : Finset G} (hA : A.IsAddCoset) (k : ℕ) :
    AddCommGroup.gowersNorm k ((A : Set G).indicator (1 : G → ℂ)) ^
      ((2 : ℝ) ^ k / ((k : ℝ) + 1)) = (#A : ℝ) / (Fintype.card G : ℝ) := by
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [Finset.gowersNorm_indicator_one_rpow_div, hA.cubeCount_eq k, Nat.cast_pow,
    ← Real.rpow_natCast (#A : ℝ) (k + 1), ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_add,
    Nat.cast_one, mul_one_div_cancel hk1_ne, Real.rpow_one]

/-- For nonempty $A \subseteq G$, $\|1_A\|_{U^2(G)}^{4/3} = |A| / |G|$ iff $A$ is an additive
coset. -/
theorem gowersNorm_two_indicator_rpow_eq_div_card_iff {A : Finset G} (hA : A.Nonempty) :
    AddCommGroup.gowersNorm 2 ((A : Set G).indicator (1 : G → ℂ)) ^ ((4 : ℝ) / 3) =
      (#A : ℝ) / (Fintype.card G : ℝ) ↔ A.IsAddCoset := by
  classical
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := Finset.gowersNorm_indicator_one_rpow_div 2 A
  rw [show (2 : ℝ) ^ 2 / (((2 : ℕ) : ℝ) + 1) = (4 : ℝ) / 3 by norm_num,
    show (1 : ℝ) / (((2 : ℕ) : ℝ) + 1) = (1 : ℝ) / 3 by norm_num,
    Finset.cubeCount_two_eq_addEnergy] at h
  rw [h, div_eq_div_iff hG_pos.ne' hG_pos.ne', mul_right_cancel_iff_of_pos hG_pos,
    ← Finset.addEnergy_eq_card_pow_three_iff hA]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hpow := congr_arg (· ^ 3) heq
    rw [← Real.rpow_natCast ((Finset.addEnergy A A : ℝ) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul (Nat.cast_nonneg _), show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num,
      Real.rpow_one] at hpow
    exact_mod_cast hpow
  · have hR : (Finset.addEnergy A A : ℝ) = (#A : ℝ) ^ 3 := by exact_mod_cast heq
    rw [hR, ← Real.rpow_natCast (#A : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one]
end GowersCosetIndicator
end Finset

namespace ZMod

/-! ### Modulated Coset Indicator Evaluation at Arbitrary Order $k$ -/

section ModulatedCosetEvaluation
/-- The physical support finset of any nonzero modulated coset indicator is an additive coset. -/
theorem isAddCoset_supportFinset_of_isModulatedCosetIndicator {N d : ℕ} [NeZero N]
    {f : (Fin d → ZMod N) → ℂ} (hf : IsModulatedCosetIndicator f) :
    (Function.supportFinset f).IsAddCoset := by
  classical
  rw [isModulatedCosetIndicator_def] at hf; obtain ⟨c, hc, ξ, y, H, hfx⟩ := hf
  rw [Finset.isAddCoset_def]; exact ⟨y, H, coe_supportFinset_of_modulatedCoset hc hfx⟩

/-- The Fourier support finset of any nonzero modulated coset indicator is an additive coset. -/
theorem isAddCoset_supportFinset_prodDFT_of_isModulatedCosetIndicator {N d : ℕ} [NeZero N]
    {f : (Fin d → ZMod N) → ℂ} (hf : IsModulatedCosetIndicator f) :
    (Function.supportFinset (prodDFT f)).IsAddCoset := by
  classical
  rw [isModulatedCosetIndicator_def] at hf; obtain ⟨c, hc, ξ, y, H, hfx⟩ := hf
  rw [Finset.isAddCoset_def]
  exact ⟨ξ, dotOrtho H, coe_supportFinset_prodDFT_of_modulatedCoset hc hfx⟩

/-- Every nonzero modulated coset indicator attains
$|\mathrm{supp}(f)| \cdot \|1_{\mathrm{supp}(\widehat{f})}\|_{U^k}^{2^k / (k + 1)} = 1$. -/
theorem mul_gowersNorm_indicator_prodDFT_rpow_of_isModulatedCosetIndicator {N d : ℕ} [NeZero N]
    {f : (Fin d → ZMod N) → ℂ} (hf : IsModulatedCosetIndicator f) (k : ℕ) :
    (#(Function.supportFinset f) : ℝ) * AddCommGroup.gowersNorm k
        ((Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
          (1 : (Fin d → ZMod N) → ℂ)) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1)) = 1 := by
  have hS := isAddCoset_supportFinset_prodDFT_of_isModulatedCosetIndicator hf
  have hN_ne : ((N ^ d : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pow_pos (NeZero.pos N) d)).ne'
  rw [hS.gowersNorm_indicator_rpow k, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    mul_div_assoc', ← Nat.cast_mul, card_supportFinset_mul_prodDFT_of_isModulatedCosetIndicator hf,
    div_self hN_ne]

/-- Specialization of modulated coset equality to pure coset indicators $\mathbf{1}_{y + H}$. -/
theorem mul_gowersNorm_indicator_prodDFT_rpow_cosetIndicator {N d : ℕ} [NeZero N]
    (y : Fin d → ZMod N) (H : AddSubgroup (Fin d → ZMod N)) (k : ℕ) :
    (#(Function.supportFinset
        ((y +ᵥ (H : Set (Fin d → ZMod N))).indicator (1 : (Fin d → ZMod N) → ℂ))) : ℝ) *
      AddCommGroup.gowersNorm k ((Function.supportFinset (prodDFT
        ((y +ᵥ (H : Set (Fin d → ZMod N))).indicator (1 : (Fin d → ZMod N) → ℂ))) :
          Set (Fin d → ZMod N)).indicator (1 : (Fin d → ZMod N) → ℂ)) ^
        ((2 : ℝ) ^ k / ((k : ℝ) + 1)) = 1 :=
  mul_gowersNorm_indicator_prodDFT_rpow_of_isModulatedCosetIndicator
    (isModulatedCosetIndicator_cosetIndicator y H) k

/-- Subgroup-annihilator identity $|H| \cdot \|\mathbf{1}_{H^\perp}\|_{U^k}^{2^k / (k + 1)} = 1$. -/
theorem card_mul_gowersNorm_indicator_dotOrtho_rpow {N d : ℕ} [NeZero N]
    (H : AddSubgroup (Fin d → ZMod N)) (k : ℕ) :
    (Nat.card H : ℝ) * AddCommGroup.gowersNorm k
        ((dotOrtho H : Set (Fin d → ZMod N)).indicator (1 : (Fin d → ZMod N) → ℂ)) ^
        ((2 : ℝ) ^ k / ((k : ℝ) + 1)) = 1 := by
  have h := mul_gowersNorm_indicator_prodDFT_rpow_cosetIndicator (0 : Fin d → ZMod N) H k
  rwa [card_supportFinset_cosetIndicator, coe_supportFinset_prodDFT_cosetIndicator] at h
end ModulatedCosetEvaluation

/-! ### Additive Energy Uncertainty Principle ($k = 2$) and Equality Rigidity -/

section AdditiveEnergyUncertainty
private lemma prodDFT_indicator_neg_eq {N d : ℕ} [NeZero N] (S : Finset (Fin d → ZMod N))
    (z : Fin d → ZMod N) :
    prodDFT ((S : Set (Fin d → ZMod N)).indicator (1 : (Fin d → ZMod N) → ℂ)) (-z) =
      (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * ∑ m ∈ S, ZMod.stdAddChar (dotProduct m z) := by
  rw [prodDFT_apply]; congr 1
  have hsub := Finset.sum_subset (Finset.subset_univ S)
    (f := fun m : Fin d → ZMod N ↦ ((S : Set (Fin d → ZMod N)).indicator
      (1 : (Fin d → ZMod N) → ℂ) m) * ZMod.stdAddChar (-dotProduct (-z) m))
    fun m _ hm ↦ by rw [Set.indicator_of_notMem (by simpa using hm), zero_mul]
  rw [← hsub]; exact Finset.sum_congr rfl fun m hm ↦ by
    rw [Set.indicator_of_mem (Finset.mem_coe.mpr hm), Pi.one_apply, one_mul,
      neg_dotProduct, neg_neg, dotProduct_comm]

private lemma sum_norm_kernel_pow_four {N d : ℕ} [NeZero N] (S : Finset (Fin d → ZMod N)) :
    (∑ z : Fin d → ZMod N, ‖∑ m ∈ S, ZMod.stdAddChar (dotProduct m z)‖ ^ 4) =
      ((N ^ d : ℕ) : ℝ) * (Finset.addEnergy S S : ℝ) := by
  let g : (Fin d → ZMod N) → ℂ := (S : Set (Fin d → ZMod N)).indicator (1 : (Fin d → ZMod N) → ℂ)
  let h : (Fin d → ZMod N) → ℂ := prodDFT g
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hscale_pow : ((N : ℝ) ^ (-(d : ℝ) / 2)) ^ 4 = ((N : ℝ) ^ (2 * d))⁻¹ := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-(d : ℝ) / 2)) 4, ← Real.rpow_mul hN_pos.le,
      show -(d : ℝ) / 2 * ((4 : ℕ) : ℝ) = -((2 * d : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hN_pos.le, Real.rpow_natCast]
  have h_sum_four : (∑ z : Fin d → ZMod N, ‖h z‖ ^ 4) = ((N : ℝ) ^ (2 * d))⁻¹ *
      ∑ z : Fin d → ZMod N, ‖∑ m ∈ S, ZMod.stdAddChar (dotProduct m z)‖ ^ 4 := by
    rw [← Fintype.sum_equiv (Equiv.neg (Fin d → ZMod N)) (fun z ↦ ‖h (-z)‖ ^ 4)
      (fun z ↦ ‖h z‖ ^ 4) (fun _ ↦ rfl), Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [show h (-z) = _ from prodDFT_indicator_neg_eq S z, norm_mul,
        Complex.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _), mul_pow, hscale_pow]
  have hgn : AddCommGroup.gowersNorm 2 (prodDFT h) = AddCommGroup.gowersNorm 2 g :=
    (congrArg (AddCommGroup.gowersNorm 2) (funext (prodDFT_prodDFT g))).trans
      (AddCommGroup.gowersNorm_comp_addEquiv 2 g (AddEquiv.neg (Fin d → ZMod N)))
  have henergy : (Finset.addEnergy S S : ℝ) =
      ((N ^ d : ℕ) : ℝ) ^ 3 * (AddCommGroup.gowersNorm 2 g) ^ 4 := by
    simpa [Fintype.card_fun, ZMod.card, Fintype.card_fin] using
      Finset.addEnergy_eq_card_pow_three_mul_gowersNorm_two_pow_four S
  rw [henergy, ← hgn, gowersNorm_two_prodDFT_pow_four h, h_sum_four,
    show ((N ^ d : ℕ) : ℝ) = (N : ℝ) ^ d by push_cast; rfl]
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'; field_simp [hN_ne]; ring

private lemma card_le_sum_norm_kernel_of_max {N d : ℕ} [NeZero N]
    {f : (Fin d → ZMod N) → ℂ} {x₀ : Fin d → ZMod N} (hx₀ : x₀ ∈ Function.supportFinset f)
    (hmax : ∀ y ∈ Function.supportFinset f, ‖f y‖ ≤ ‖f x₀‖) :
    ((N ^ d : ℕ) : ℝ) ≤ ∑ y ∈ Function.supportFinset f,
      ‖∑ m ∈ Function.supportFinset (prodDFT f), ZMod.stdAddChar (dotProduct m (x₀ - y))‖ := by
  let E := Function.supportFinset f; let S := Function.supportFinset (prodDFT f)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNd_pos : (0 : ℝ) < ((N ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos N) d)
  have hscale_sq : (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) = (((((N ^ d : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hN_pos,
      show -(d : ℝ) / 2 + -(d : ℝ) / 2 = -((d : ℝ)) by ring,
      Real.rpow_neg hN_pos.le, Real.rpow_natCast, ← Nat.cast_pow]
  have hexpand : f x₀ = (((((N ^ d : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
      ∑ y ∈ E, f y * ∑ m ∈ S, ZMod.stdAddChar (dotProduct m (x₀ - y)) := by
    have hinv_S : f x₀ = (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        ∑ m ∈ S, prodDFT f m * ZMod.stdAddChar (dotProduct m x₀) :=
      (sum_prodDFT_mul_stdAddChar f x₀).symm.trans (congr_arg _ (Finset.sum_subset
        (Finset.subset_univ S) fun m _ hm ↦ by
          rw [not_not.mp (mt Function.mem_supportFinset_iff.mpr hm), zero_mul]).symm)
    have hdft_E (m : Fin d → ZMod N) : prodDFT f m = (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        ∑ y ∈ E, f y * ZMod.stdAddChar (-dotProduct m y) :=
      (prodDFT_apply f m).trans (congr_arg _ (Finset.sum_subset (Finset.subset_univ E) fun y _ hy ↦
        by rw [not_not.mp (mt Function.mem_supportFinset_iff.mpr hy), zero_mul]).symm)
    rw [hinv_S, show (∑ m ∈ S, prodDFT f m * ZMod.stdAddChar (dotProduct m x₀)) =
        (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          ∑ m ∈ S, ∑ y ∈ E, f y * ZMod.stdAddChar (dotProduct m (x₀ - y)) from by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hdft_E m, mul_assoc, Finset.sum_mul]
      refine congr_arg _ (Finset.sum_congr rfl fun y _ ↦ ?_)
      rw [mul_assoc, ← AddChar.map_add_eq_mul, dotProduct_sub, sub_eq_add_neg, add_comm]]
    rw [← mul_assoc, hscale_sq]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
  have hbound : ‖f x₀‖ ≤ (((N ^ d : ℕ) : ℝ))⁻¹ *
      (‖f x₀‖ * ∑ y ∈ E, ‖∑ m ∈ S, ZMod.stdAddChar (dotProduct m (x₀ - y))‖) := by
    conv_lhs => rw [hexpand, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hNd_pos.le)]
    rw [Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le E _).trans (Finset.sum_le_sum fun y hy ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hmax y hy) (norm_nonneg _)))
      (inv_nonneg.mpr hNd_pos.le)
  have hmul := mul_le_mul_of_nonneg_left hbound hNd_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hNd_pos.ne', one_mul, mul_comm ((N ^ d : ℕ) : ℝ)] at hmul
  exact le_of_mul_le_mul_left hmul (norm_pos_iff.mpr (Function.mem_supportFinset_iff.mp hx₀))

private lemma energy_chain_of_max {N d : ℕ} [NeZero N] {f : (Fin d → ZMod N) → ℂ}
    {x₀ : Fin d → ZMod N} (hx₀ : x₀ ∈ Function.supportFinset f)
    (hmax : ∀ y ∈ Function.supportFinset f, ‖f y‖ ≤ ‖f x₀‖) :
    let E := Function.supportFinset f; let S := Function.supportFinset (prodDFT f)
    let a : (Fin d → ZMod N) → ℝ := fun y ↦ ‖∑ m ∈ S, ZMod.stdAddChar (dotProduct m (x₀ - y))‖
    ((N ^ d : ℕ) : ℝ) ^ 4 ≤ (∑ y ∈ E, a y) ^ 4 ∧
    (∑ y ∈ E, a y) ^ 4 ≤ (#E : ℝ) ^ 2 * (∑ y ∈ E, a y ^ 2) ^ 2 ∧
    (#E : ℝ) ^ 2 * (∑ y ∈ E, a y ^ 2) ^ 2 ≤ (#E : ℝ) ^ 3 * ∑ y ∈ E, a y ^ 4 ∧
    (#E : ℝ) ^ 3 * ∑ y ∈ E, a y ^ 4 ≤
      (#E : ℝ) ^ 3 * (((N ^ d : ℕ) : ℝ) * (Finset.addEnergy S S : ℝ)) := by
  let E := Function.supportFinset f; let S := Function.supportFinset (prodDFT f)
  let a : (Fin d → ZMod N) → ℝ := fun y ↦ ‖∑ m ∈ S, ZMod.stdAddChar (dotProduct m (x₀ - y))‖
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) (card_le_sum_norm_kernel_of_max hx₀ hmax) 4
  have hcs1 : (∑ y ∈ E, a y) ^ 2 ≤ (#E : ℝ) * ∑ y ∈ E, a y ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq E (fun _ ↦ (1 : ℝ)) a
  have h2 : (∑ y ∈ E, a y) ^ 4 ≤ (#E : ℝ) ^ 2 * (∑ y ∈ E, a y ^ 2) ^ 2 :=
    (by ring : (∑ y ∈ E, a y) ^ 4 = ((∑ y ∈ E, a y) ^ 2) ^ 2) ▸
      (pow_le_pow_left₀ (sq_nonneg _) hcs1 2).trans_eq (by ring)
  have hcs2 : (∑ y ∈ E, a y ^ 2) ^ 2 ≤ (#E : ℝ) * ∑ y ∈ E, a y ^ 4 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ ↦ (1 : ℝ)) (fun y ↦ a y ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    exact hcs.trans_eq (congr_arg ((#E : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring))
  have h3 := (mul_le_mul_of_nonneg_left hcs2 (sq_nonneg (#E : ℝ))).trans_eq
    (by ring : (#E : ℝ) ^ 2 * ((#E : ℝ) * ∑ y ∈ E, a y ^ 4) = (#E : ℝ) ^ 3 * ∑ y ∈ E, a y ^ 4)
  have h4 : (#E : ℝ) ^ 3 * ∑ y ∈ E, a y ^ 4 ≤
      (#E : ℝ) ^ 3 * (((N ^ d : ℕ) : ℝ) * (Finset.addEnergy S S : ℝ)) :=
    mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
      fun _ _ _ ↦ by positivity).trans_eq ((Fintype.sum_equiv (Equiv.subLeft x₀) _ _
        fun _ ↦ rfl).trans (sum_norm_kernel_pow_four S))) (pow_nonneg (Nat.cast_nonneg _) 3)
  exact ⟨h1, h2, h3, h4⟩

private lemma eq_of_sum_sq_eq_card_mul_sum_sq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℝ} (heq : (∑ i ∈ s, a i) ^ 2 = (#s : ℝ) * ∑ i ∈ s, a i ^ 2) :
    ∀ i ∈ s, ∀ j ∈ s, a i = a j := by
  let S : ℝ := ∑ i ∈ s, a i
  have hzero : ∑ i ∈ s, ((#s : ℝ) * a i - S) ^ 2 = 0 := by
    have hexp : ∀ i ∈ s, ((#s : ℝ) * a i - S) ^ 2 =
        (#s : ℝ) ^ 2 * a i ^ 2 - 2 * (#s : ℝ) * S * a i + S ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    change (#s : ℝ) ^ 2 * ∑ i ∈ s, a i ^ 2 - 2 * (#s : ℝ) * S * S + (#s : ℝ) * S ^ 2 = 0
    rw [sq (#s : ℝ), mul_assoc, ← heq]; ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero
  have hcard_ne : (#s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne'
  exact fun i hi j hj ↦ mul_left_cancel₀ hcard_ne
    ((sub_eq_zero.mp (sq_eq_zero_iff.mp (hall i hi))).trans
      (sub_eq_zero.mp (sq_eq_zero_iff.mp (hall j hj))).symm)

/-- **Aldahleh–Iosevich–Iosevich–Jaimangal–Mayeli–Pack additive energy uncertainty**:
$(N^d)^3 \le |\mathrm{supp}(f)|^3 \cdot E(\mathrm{supp}(\widehat{f}))$. -/
theorem pow_three_le_pow_three_mul_addEnergy {N d : ℕ} [NeZero N] {f : (Fin d → ZMod N) → ℂ}
    (hf : f ≠ 0) :
    (N ^ d) ^ 3 ≤ #(Function.supportFinset f) ^ 3 *
      Finset.addEnergy (Function.supportFinset (prodDFT f))
        (Function.supportFinset (prodDFT f)) := by
  obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image (Function.supportFinset f) (fun x ↦ ‖f x‖)
    (Function.supportFinset_nonempty_iff.mpr hf)
  obtain ⟨h1, h2, h3, h4⟩ := energy_chain_of_max hx₀ hmax
  have hNd_pos : (0 : ℝ) < ((N ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos N) d)
  have h3R : ((N ^ d : ℕ) : ℝ) ^ 3 * ((N ^ d : ℕ) : ℝ) ≤
      (#(Function.supportFinset f) : ℝ) ^ 3 * (Finset.addEnergy (Function.supportFinset (prodDFT f))
        (Function.supportFinset (prodDFT f)) : ℝ) * ((N ^ d : ℕ) : ℝ) := by
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h1.trans (h2.trans (h3.trans h4))
  exact_mod_cast le_of_mul_le_mul_right h3R hNd_pos

/-- **Additive energy uncertainty principle**:
$N^d \le |\mathrm{supp}(f)| \cdot E(\mathrm{supp}(\widehat{f}))^{1/3}$. -/
theorem additive_energy_uncertainty {N d : ℕ} [NeZero N] {f : (Fin d → ZMod N) → ℂ}
    (hf : f ≠ 0) :
    ((N ^ d : ℕ) : ℝ) ≤ (#(Function.supportFinset f) : ℝ) *
      (Finset.addEnergy (Function.supportFinset (prodDFT f))
        (Function.supportFinset (prodDFT f)) : ℝ) ^ ((1 : ℝ) / 3) :=
  cube_root_le_mul_of_pow_three (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast pow_three_le_pow_three_mul_addEnergy hf)

private lemma gowersNorm_two_supportFinset_prodDFT_rpow {N d : ℕ} [NeZero N]
    (f : (Fin d → ZMod N) → ℂ) :
    AddCommGroup.gowersNorm 2
      ((Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
        (1 : (Fin d → ZMod N) → ℂ)) ^ ((4 : ℝ) / 3) =
      (Finset.addEnergy (Function.supportFinset (prodDFT f))
        (Function.supportFinset (prodDFT f)) : ℝ) ^ ((1 : ℝ) / 3) / ((N ^ d : ℕ) : ℝ) := by
  have h := Finset.gowersNorm_indicator_one_rpow_div 2 (Function.supportFinset (prodDFT f))
  rw [show (2 : ℝ) ^ 2 / (((2 : ℕ) : ℝ) + 1) = (4 : ℝ) / 3 by norm_num,
    show (1 : ℝ) / (((2 : ℕ) : ℝ) + 1) = (1 : ℝ) / 3 by norm_num,
    Finset.cubeCount_two_eq_addEnergy, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  exact h

/-- **Gowers $U^2$ uncertainty principle**:
$1 \le |\mathrm{supp}(f)| \cdot \|1_{\mathrm{supp}(\widehat{f})}\|_{U^2}^{4/3}$. -/
theorem gowers_u2_uncertainty {N d : ℕ} [NeZero N] {f : (Fin d → ZMod N) → ℂ} (hf : f ≠ 0) :
    1 ≤ (#(Function.supportFinset f) : ℝ) * AddCommGroup.gowersNorm 2
        ((Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
          (1 : (Fin d → ZMod N) → ℂ)) ^ ((4 : ℝ) / 3) := by
  have hNd_pos : (0 : ℝ) < ((N ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos N) d)
  rw [gowersNorm_two_supportFinset_prodDFT_rpow f, mul_div_assoc', one_le_div hNd_pos]
  exact additive_energy_uncertainty hf

/-- Upper bound $\|1_A\|_{U^2}^{4/3} \le |A| / N^d$ for $A \subseteq (\mathbb{Z}/N\mathbb{Z})^d$. -/
theorem gowersNorm_two_indicator_rpow_le_div_card {N d : ℕ} [NeZero N]
    (A : Finset (Fin d → ZMod N)) :
    AddCommGroup.gowersNorm 2 ((A : Set (Fin d → ZMod N)).indicator
        (1 : (Fin d → ZMod N) → ℂ)) ^ ((4 : ℝ) / 3) ≤ (#A : ℝ) / ((N ^ d : ℕ) : ℝ) := by
  have h := Finset.gowersNorm_indicator_rpow_le_div_card A 2
  simpa [show (2 : ℝ) ^ 2 / ((2 : ℝ) + 1) = (4 : ℝ) / 3 by norm_num,
    Fintype.card_fun, ZMod.card, Fintype.card_fin] using h

/-- For nonempty $A \subseteq (\mathbb{Z}/N\mathbb{Z})^d$, $\|1_A\|_{U^2}^{4/3} = |A| / N^d$
holds if and only if $A$ is an additive coset. -/
theorem gowersNorm_two_indicator_rpow_eq_div_card_iff {N d : ℕ} [NeZero N]
    {A : Finset (Fin d → ZMod N)} (hA : A.Nonempty) :
    AddCommGroup.gowersNorm 2 ((A : Set (Fin d → ZMod N)).indicator
        (1 : (Fin d → ZMod N) → ℂ)) ^ ((4 : ℝ) / 3) =
      (#A : ℝ) / ((N ^ d : ℕ) : ℝ) ↔ A.IsAddCoset := by
  simpa [Fintype.card_fun, ZMod.card, Fintype.card_fin] using
    Finset.gowersNorm_two_indicator_rpow_eq_div_card_iff hA

/-- Strict improvement over Donoho–Stark on non-coset $A$: $\|1_A\|_{U^2}^{4/3} < |A| / N^d$. -/
theorem gowersNorm_two_indicator_rpow_lt_div_card_of_not_isAddCoset {N d : ℕ} [NeZero N]
    {A : Finset (Fin d → ZMod N)} (hA : A.Nonempty) (hnc : ¬ A.IsAddCoset) :
    AddCommGroup.gowersNorm 2 ((A : Set (Fin d → ZMod N)).indicator
        (1 : (Fin d → ZMod N) → ℂ)) ^ ((4 : ℝ) / 3) < (#A : ℝ) / ((N ^ d : ℕ) : ℝ) :=
  lt_of_le_of_ne (gowersNorm_two_indicator_rpow_le_div_card A)
    (mt (gowersNorm_two_indicator_rpow_eq_div_card_iff hA).mp hnc)

/-- Additive energy sandwich between $N^d$, $|\mathrm{supp}(f)|\,E(S)^{1/3}$, and
$|\mathrm{supp}(f)|\,|S|$ for $S = \mathrm{supp}(\widehat{f})$. -/
theorem additive_energy_uncertainty_le_donoho_stark {N d : ℕ} [NeZero N]
    {f : (Fin d → ZMod N) → ℂ} (hf : f ≠ 0) :
    ((N ^ d : ℕ) : ℝ) ≤ (#(Function.supportFinset f) : ℝ) *
      (Finset.addEnergy (Function.supportFinset (prodDFT f))
        (Function.supportFinset (prodDFT f)) : ℝ) ^ ((1 : ℝ) / 3) ∧
    (#(Function.supportFinset f) : ℝ) * (Finset.addEnergy (Function.supportFinset (prodDFT f))
        (Function.supportFinset (prodDFT f)) : ℝ) ^ ((1 : ℝ) / 3) ≤
      (#(Function.supportFinset f) : ℝ) * (#(Function.supportFinset (prodDFT f)) : ℝ) :=
  ⟨additive_energy_uncertainty hf, mul_le_mul_of_nonneg_left
    (rpow_one_third_le_of_le_pow_three (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast Finset.addEnergy_le_card_pow_three (Function.supportFinset (prodDFT f))))
    (Nat.cast_nonneg _)⟩

/-- Normalized Gowers $U^2$ sandwich
$1 \le |\mathrm{supp}(f)|\,\|1_{\mathrm{supp}(\widehat{f})}\|_{U^2}^{4/3} \le
|\mathrm{supp}(f)|\,|\mathrm{supp}(\widehat{f})|/N^d$. -/
theorem gowers_u2_uncertainty_le_donoho_stark {N d : ℕ} [NeZero N]
    {f : (Fin d → ZMod N) → ℂ} (hf : f ≠ 0) :
    1 ≤ (#(Function.supportFinset f) : ℝ) * AddCommGroup.gowersNorm 2
        ((Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
          (1 : (Fin d → ZMod N) → ℂ)) ^ ((4 : ℝ) / 3) ∧
    (#(Function.supportFinset f) : ℝ) * AddCommGroup.gowersNorm 2
        ((Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
          (1 : (Fin d → ZMod N) → ℂ)) ^ ((4 : ℝ) / 3) ≤
      (#(Function.supportFinset f) : ℝ) * (#(Function.supportFinset (prodDFT f)) : ℝ) /
        ((N ^ d : ℕ) : ℝ) :=
  ⟨gowers_u2_uncertainty hf, by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left
      (gowersNorm_two_indicator_rpow_le_div_card (Function.supportFinset (prodDFT f)))
      (Nat.cast_nonneg _)⟩

/-- **Equality rigidity for additive energy uncertainty**:
$N^d = |\mathrm{supp}(f)| \cdot E(\mathrm{supp}(\widehat{f}))^{1/3}$ iff $f$ is a modulated coset
indicator. -/
theorem additive_energy_uncertainty_eq_iff {N d : ℕ} [NeZero N] {f : (Fin d → ZMod N) → ℂ}
    (hf : f ≠ 0) :
    ((N ^ d : ℕ) : ℝ) = (#(Function.supportFinset f) : ℝ) *
      (Finset.addEnergy (Function.supportFinset (prodDFT f))
        (Function.supportFinset (prodDFT f)) : ℝ) ^ ((1 : ℝ) / 3) ↔
      IsModulatedCosetIndicator f := by
  constructor
  · intro heq
    let E := Function.supportFinset f; let S := Function.supportFinset (prodDFT f)
    have hE := Function.supportFinset_nonempty_iff.mpr hf
    obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image E (fun x ↦ ‖f x‖) hE
    obtain ⟨h1, h2, h3, h4⟩ := energy_chain_of_max hx₀ hmax
    have hpow4 : ((N ^ d : ℕ) : ℝ) ^ 4 =
        (#E : ℝ) ^ 3 * (((N ^ d : ℕ) : ℝ) * (Finset.addEnergy S S : ℝ)) := by
      have h3c := congr_arg (· ^ 3) heq
      rw [mul_pow, ← Real.rpow_natCast ((Finset.addEnergy S S : ℝ) ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul (Nat.cast_nonneg _), show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num,
        Real.rpow_one] at h3c
      rw [show ((N ^ d : ℕ) : ℝ) ^ 4 = ((N ^ d : ℕ) : ℝ) ^ 3 * ((N ^ d : ℕ) : ℝ) by ring, h3c]
      ring
    let a : (Fin d → ZMod N) → ℝ := fun y ↦ ‖∑ m ∈ S, ZMod.stdAddChar (dotProduct m (x₀ - y))‖
    have heq_sum_pow4 := le_antisymm h1 ((h2.trans (h3.trans h4)).trans_eq hpow4.symm)
    have heq_sum : ((N ^ d : ℕ) : ℝ) = ∑ y ∈ E, a y :=
      (pow_left_inj₀ (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (by decide : 4 ≠ 0)).mp heq_sum_pow4
    have heq_cs1 : (∑ y ∈ E, a y) ^ 2 = (#E : ℝ) * ∑ y ∈ E, a y ^ 2 :=
      (pow_left_inj₀ (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by decide : 2 ≠ 0)).mp (by
          rw [show ((∑ y ∈ E, a y) ^ 2) ^ 2 = (∑ y ∈ E, a y) ^ 4 by ring,
            show ((#E : ℝ) * ∑ y ∈ E, a y ^ 2) ^ 2 =
              (#E : ℝ) ^ 2 * (∑ y ∈ E, a y ^ 2) ^ 2 by ring]
          exact le_antisymm h2 ((h3.trans h4).trans_eq (hpow4.symm.trans heq_sum_pow4)))
    have hconst := eq_of_sum_sq_eq_card_mul_sum_sq hE heq_cs1
    have ha_x₀ : a x₀ = (#S : ℝ) := by simp [a, sub_self, AddChar.map_zero_eq_one]
    have hNd_eq : ((N ^ d : ℕ) : ℝ) = (#E : ℝ) * (#S : ℝ) :=
      heq_sum.trans ((Finset.sum_congr rfl fun y hy ↦ (hconst y hy x₀ hx₀).trans ha_x₀).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]))
    exact (donoho_stark_eq_iff hf).mp (by exact_mod_cast hNd_eq)
  · intro hmod
    have hNd_pos : (0 : ℝ) < ((N ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos N) d)
    have h1 := mul_gowersNorm_indicator_prodDFT_rpow_of_isModulatedCosetIndicator hmod 2
    rw [show (2 : ℝ) ^ 2 / (((2 : ℕ) : ℝ) + 1) = (4 : ℝ) / 3 by norm_num,
      gowersNorm_two_supportFinset_prodDFT_rpow f, mul_div_assoc'] at h1
    exact ((div_eq_one_iff_eq hNd_pos.ne').mp h1).symm

/-- **Equality rigidity for Gowers $U^2$ uncertainty**:
$1 = |\mathrm{supp}(f)| \cdot \|1_{\mathrm{supp}(\widehat{f})}\|_{U^2}^{4/3}$ iff $f$ is a
modulated coset indicator. -/
theorem gowers_u2_uncertainty_eq_iff {N d : ℕ} [NeZero N] {f : (Fin d → ZMod N) → ℂ}
    (hf : f ≠ 0) :
    1 = (#(Function.supportFinset f) : ℝ) * AddCommGroup.gowersNorm 2
        ((Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
          (1 : (Fin d → ZMod N) → ℂ)) ^ ((4 : ℝ) / 3) ↔
      IsModulatedCosetIndicator f := by
  have hNd_pos : (0 : ℝ) < ((N ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos N) d)
  rw [gowersNorm_two_supportFinset_prodDFT_rpow f, mul_div_assoc', eq_comm,
    div_eq_one_iff_eq hNd_pos.ne', eq_comm]
  exact additive_energy_uncertainty_eq_iff hf
end AdditiveEnergyUncertainty

/-! ### Canonical Admissible Exponents and Higher-Order Gowers $U^k$ Uncertainty Conjecture -/

section GowersConjectureDefs
/-- Admissible Gowers $U^k$ uncertainty exponent predicate at order $k$. -/
@[expose] def HasGowersUncertaintyExponent (k : ℕ) (e : ℝ) : Prop :=
  ∀ ⦃N : ℕ⦄ [NeZero N], 2 ≤ N → ∀ ⦃d : ℕ⦄, 1 ≤ d →
    ∀ f : (Fin d → ZMod N) → ℂ, f ≠ 0 →
      1 ≤ (#(Function.supportFinset f) : ℝ) * AddCommGroup.gowersNorm k
          ((Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
            (1 : (Fin d → ZMod N) → ℂ)) ^ e

/-- Definitional unfolding of `ZMod.HasGowersUncertaintyExponent`. -/
lemma hasGowersUncertaintyExponent_def (k : ℕ) (e : ℝ) :
    HasGowersUncertaintyExponent k e ↔
      ∀ ⦃N : ℕ⦄ [NeZero N], 2 ≤ N → ∀ ⦃d : ℕ⦄, 1 ≤ d →
        ∀ f : (Fin d → ZMod N) → ℂ, f ≠ 0 →
          1 ≤ (#(Function.supportFinset f) : ℝ) * AddCommGroup.gowersNorm k
              ((Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
                (1 : (Fin d → ZMod N) → ℂ)) ^ e := Iff.rfl

/-- Higher-order Gowers $U^k$ uncertainty conjecture at fixed order $k$ ($e_k = 2^k / (k + 1)$). -/
@[expose] def GowersUncertaintyConjectureAt (k : ℕ) : Prop :=
  HasGowersUncertaintyExponent k ((2 : ℝ) ^ k / ((k : ℝ) + 1))

/-- Definitional unfolding of `ZMod.GowersUncertaintyConjectureAt`. -/
lemma gowersUncertaintyConjectureAt_def (k : ℕ) :
    GowersUncertaintyConjectureAt k ↔
      HasGowersUncertaintyExponent k ((2 : ℝ) ^ k / ((k : ℝ) + 1)) := Iff.rfl

/-- Global higher-order Gowers $U^k$ uncertainty conjecture across all orders $k \ge 2$. -/
@[expose] def GowersUncertaintyConjecture : Prop :=
  ∀ ⦃k : ℕ⦄, 2 ≤ k → GowersUncertaintyConjectureAt k

/-- Definitional unfolding of `ZMod.GowersUncertaintyConjecture`. -/
lemma gowersUncertaintyConjecture_def :
    GowersUncertaintyConjecture ↔ ∀ ⦃k : ℕ⦄, 2 ≤ k → GowersUncertaintyConjectureAt k := Iff.rfl

/-- Quantifying over $N \ge 2, d \ge 1$ in `ZMod.HasGowersUncertaintyExponent` is equivalent to
quantifying over all $N \ge 1$ (`[NeZero N]`) and $d \ge 0$. -/
theorem hasGowersUncertaintyExponent_iff_forall_neZero (k : ℕ) (e : ℝ) :
    HasGowersUncertaintyExponent k e ↔
      ∀ (N : ℕ) [NeZero N] (d : ℕ) (f : (Fin d → ZMod N) → ℂ), f ≠ 0 →
        1 ≤ (#(Function.supportFinset f) : ℝ) * AddCommGroup.gowersNorm k
            ((Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
              (1 : (Fin d → ZMod N) → ℂ)) ^ e := by
  rw [hasGowersUncertaintyExponent_def]
  refine ⟨fun h N _ d f hf ↦ ?_, fun h N _ _ d _ f hf ↦ h N d f hf⟩
  by_cases hNd : 2 ≤ N ∧ 1 ≤ d
  · exact h hNd.1 hNd.2 f hf
  · have hNd1 : N ^ d = 1 := by
      have hN1 := NeZero.pos N
      rcases not_and_or.mp hNd with hN | hd
      · rw [show N = 1 by omega, one_pow]
      · rw [show d = 0 by omega, pow_zero]
    have hsub : Subsingleton (Fin d → ZMod N) := Fintype.card_le_one_iff_subsingleton.mp
      (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, hNd1])
    obtain ⟨x₀, hx₀⟩ := Function.supportFinset_nonempty_iff.mpr hf
    obtain ⟨m₀, hm₀⟩ := Function.supportFinset_nonempty_iff.mpr (prodDFT_ne_zero_iff.mpr hf)
    have hE_univ : Function.supportFinset f = Finset.univ := by
      ext x; simp [Subsingleton.elim x x₀, hx₀]
    have hind : (Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
        (1 : (Fin d → ZMod N) → ℂ) = 1 := by
      ext m; rw [Subsingleton.elim m m₀, Set.indicator_of_mem (Finset.mem_coe.mpr hm₀)]
    rw [hE_univ, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, hNd1,
      Nat.cast_one, one_mul, hind, AddCommGroup.gowersNorm_one_const, Real.one_rpow]

/-- All-$N \ge 1$, all-$d \ge 0$ reformulation of `ZMod.GowersUncertaintyConjectureAt`. -/
theorem gowersUncertaintyConjectureAt_iff_forall_neZero (k : ℕ) :
    GowersUncertaintyConjectureAt k ↔
      ∀ (N : ℕ) [NeZero N] (d : ℕ) (f : (Fin d → ZMod N) → ℂ), f ≠ 0 →
        1 ≤ (#(Function.supportFinset f) : ℝ) * AddCommGroup.gowersNorm k
            ((Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
              (1 : (Fin d → ZMod N) → ℂ)) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1)) :=
  hasGowersUncertaintyExponent_iff_forall_neZero k ((2 : ℝ) ^ k / ((k : ℝ) + 1))

/-- The $k = 2$ Gowers uncertainty conjecture holds unconditionally. -/
theorem gowersUncertaintyConjectureAt_two : GowersUncertaintyConjectureAt 2 := by
  rw [gowersUncertaintyConjectureAt_def, hasGowersUncertaintyExponent_def]
  intro N _ _ d _ f hf
  simpa [show (2 : ℝ) ^ 2 / ((2 : ℝ) + 1) = (4 : ℝ) / 3 by norm_num] using gowers_u2_uncertainty hf

/-- Exponent $e = 0$ is trivially an admissible Gowers $U^k$ uncertainty exponent. -/
theorem hasGowersUncertaintyExponent_zero (k : ℕ) : HasGowersUncertaintyExponent k 0 := by
  rw [hasGowersUncertaintyExponent_def]; intro N _ _ d _ f hf; rw [Real.rpow_zero, mul_one]
  exact_mod_cast Finset.one_le_card.mpr (Function.supportFinset_nonempty_iff.mpr hf)

/-- Admissibility of Gowers uncertainty exponents is antitone in $e$ for every $k \ge 1$. -/
theorem HasGowersUncertaintyExponent.anti {k : ℕ} (hk : 1 ≤ k) {e₁ e₂ : ℝ} (hle : e₁ ≤ e₂)
    (he₂ : HasGowersUncertaintyExponent k e₂) : HasGowersUncertaintyExponent k e₁ := by
  rw [hasGowersUncertaintyExponent_def] at he₂ ⊢
  intro N _ hN d hd f hf
  let S := Function.supportFinset (prodDFT f)
  let g : (Fin d → ZMod N) → ℂ := (S : Set (Fin d → ZMod N)).indicator (1 : (Fin d → ZMod N) → ℂ)
  have hg_pos : 0 < AddCommGroup.gowersNorm k g := by
    have hpow : 0 < (AddCommGroup.gowersNorm k g) ^ (2 ^ k) := by
      rw [Finset.gowersNorm_indicator_one_pow_two_pow hk S]
      exact div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity)
        ((pow_pos (Finset.one_le_maxCosetCard_iff.mpr
          (Function.supportFinset_nonempty_iff.mpr (prodDFT_ne_zero_iff.mpr hf))) (k + 1)).trans_le
          (Finset.maxCosetCard_pow_le_cubeCount S k))))
        (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) (k + 1))
    exact lt_of_le_of_ne (AddCommGroup.gowersNorm_nonneg hk g) fun h0 ↦ by
      rw [← h0, zero_pow (pow_ne_zero k two_ne_zero)] at hpow; exact lt_irrefl 0 hpow
  exact (he₂ hN hd f hf).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hg_pos (AddCommGroup.gowersNorm_le_one_of_norm_le_one hk
      fun x ↦ by
        change ‖(S : Set (Fin d → ZMod N)).indicator (1 : (Fin d → ZMod N) → ℂ) x‖ ≤ 1
        rw [Set.indicator_apply]; split_ifs <;> norm_num) hle) (Nat.cast_nonneg _))

/-- Every $e \le 0$ is an admissible Gowers $U^k$ uncertainty exponent for $k \ge 1$. -/
theorem hasGowersUncertaintyExponent_of_nonpos {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : e ≤ 0) :
    HasGowersUncertaintyExponent k e :=
  (hasGowersUncertaintyExponent_zero k).anti hk he

/-- **Coset upper bound on admissible exponents**: admissibility at $k \ge 1$ forces
$e \le 2^k / (k + 1)$. -/
theorem le_two_pow_div_succ_of_hasGowersUncertaintyExponent {k : ℕ} (hk : 1 ≤ k) {e : ℝ}
    (he : HasGowersUncertaintyExponent k e) : e ≤ (2 : ℝ) ^ k / ((k : ℝ) + 1) := by
  let f : (Fin 1 → ZMod 2) → ℂ := 1
  have hf : f ≠ 0 := fun h ↦ by simpa [f] using congr_fun h 0
  have hE : #(Function.supportFinset f) = 2 := by
    rw [show Function.supportFinset f = Finset.univ from by ext x; simp [f],
      Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_one]
  have hS : Function.supportFinset (prodDFT f) = {0} := by
    ext m; rw [Function.mem_supportFinset_iff, Finset.mem_singleton, prodDFT_apply]
    have hsum : (∑ x : Fin 1 → ZMod 2, f x * ZMod.stdAddChar (-dotProduct m x)) =
        if -m = 0 then ((2 ^ 1 : ℕ) : ℂ) else 0 := by
      simp_rw [f, Pi.one_apply, one_mul, ← neg_dotProduct]
      simpa using sum_stdAddChar_dotProduct (-m)
    rw [hsum]
    have hscale_ne : ((((2 : ℕ) : ℝ) ^ (-((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne'
    split_ifs with hm
    · rw [neg_eq_zero] at hm; exact iff_of_true (mul_ne_zero hscale_ne (by norm_num)) hm
    · rw [neg_eq_zero] at hm; rw [mul_zero]; exact iff_of_false (by simp) hm
  let u : ℝ := AddCommGroup.gowersNorm k
    ((({0} : Finset (Fin 1 → ZMod 2)) : Set (Fin 1 → ZMod 2)).indicator
      (1 : (Fin 1 → ZMod 2) → ℂ))
  have hu_pow : u ^ (2 ^ k) = ((2 : ℝ) ^ (k + 1))⁻¹ := by
    dsimp only [u]; rw [Finset.gowersNorm_indicator_one_pow_two_pow hk {0},
      Finset.cubeCount_singleton, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_one,
      Nat.cast_one, Nat.cast_ofNat, one_div]
  have hu_pos : 0 < u := lt_of_le_of_ne (AddCommGroup.gowersNorm_nonneg hk _) fun h0 ↦ by
    rw [← h0, zero_pow (pow_ne_zero k two_ne_zero)] at hu_pow
    exact (by positivity : (0 : ℝ) < ((2 : ℝ) ^ (k + 1))⁻¹).ne hu_pow
  have hlog : 0 ≤ Real.log 2 + e * Real.log u := by
    have h := he (by decide : 2 ≤ 2) (by decide : 1 ≤ 1) f hf
    rw [hE, hS, Nat.cast_ofNat] at h
    have hl := Real.log_le_log zero_lt_one h
    rwa [Real.log_one, Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hu_pos e).ne',
      Real.log_rpow hu_pos] at hl
  have hlog_u : Real.log u = -(((k : ℝ) + 1) / (2 : ℝ) ^ k) * Real.log 2 := by
    have h1 := congr_arg Real.log hu_pow
    rw [Real.log_pow, Real.log_inv, Real.log_pow, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
      Nat.cast_ofNat] at h1
    calc Real.log u = ((2 : ℝ) ^ k)⁻¹ * (((2 : ℝ) ^ k) * Real.log u) := by
          rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      _ = -(((k : ℝ) + 1) / (2 : ℝ) ^ k) * Real.log 2 := by rw [h1]; ring
  rw [hlog_u] at hlog
  have hmul : e * (((k : ℝ) + 1) / (2 : ℝ) ^ k) ≤ 1 := by
    linarith [nonneg_of_mul_nonneg_left (show 0 ≤ (1 - e * (((k : ℝ) + 1) / (2 : ℝ) ^ k)) *
      Real.log 2 by simpa [sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm, add_mul] using hlog)
      (Real.log_pos one_lt_two)]
  have hdiv := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ (2 : ℝ) ^ k / ((k : ℝ) + 1))
  exact hdiv.trans_eq' (by field_simp) |>.trans_eq (one_mul _)
end GowersConjectureDefs

/-! ### Combinatorial Cube-Count and Minimum Fourier Weight Reformulations -/

section CombinatorialReformulations
/-- Pointwise equivalence between the normalized Gowers $U^k$ uncertainty inequality and
$T_k(\mathrm{supp}(\widehat{f})) \ge (N^d / |\mathrm{supp}(f)|)^{k+1}$. -/
theorem one_le_mul_gowersNorm_indicator_rpow_iff_cubeCount {N d : ℕ} [NeZero N]
    {f : (Fin d → ZMod N) → ℂ} (hf : f ≠ 0) (k : ℕ) :
    1 ≤ (#(Function.supportFinset f) : ℝ) * AddCommGroup.gowersNorm k
        ((Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
          (1 : (Fin d → ZMod N) → ℂ)) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1)) ↔
      (((N ^ d : ℕ) : ℝ) / (#(Function.supportFinset f) : ℝ)) ^ (k + 1) ≤
        ((Function.supportFinset (prodDFT f)).cubeCount k : ℝ) := by
  have hE_pos : (0 : ℝ) < (#(Function.supportFinset f) : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Function.supportFinset_nonempty_iff.mpr hf))
  have hNd_pos : (0 : ℝ) < ((N ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos N) d)
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [Finset.gowersNorm_indicator_one_rpow_div k (Function.supportFinset (prodDFT f)),
    Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_div_assoc', one_le_div hNd_pos,
    mul_comm (#(Function.supportFinset f) : ℝ), ← div_le_iff₀ hE_pos]
  let a : ℝ := ((N ^ d : ℕ) : ℝ) / (#(Function.supportFinset f) : ℝ)
  let b : ℝ := ((Function.supportFinset (prodDFT f)).cubeCount k : ℝ)
  refine ⟨fun h ↦ (pow_le_pow_left₀ (by positivity : 0 ≤ a) h (k + 1)).trans_eq ?_, fun h ↦ ?_⟩
  · rw [← Real.rpow_natCast (b ^ ((1 : ℝ) / ((k : ℝ) + 1))) (k + 1),
      ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one,
      one_div_mul_cancel hk1_ne, Real.rpow_one]
  · have hrt := Real.rpow_le_rpow (pow_nonneg (by positivity : 0 ≤ a) (k + 1)) h
      (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))
    rwa [← Real.rpow_natCast a (k + 1), ← Real.rpow_mul (by positivity : 0 ≤ a),
      Nat.cast_add, Nat.cast_one, mul_one_div_cancel hk1_ne, Real.rpow_one] at hrt

/-- Combinatorial cube-count reformulation of `ZMod.GowersUncertaintyConjectureAt k`. -/
theorem gowersUncertaintyConjectureAt_iff_cubeCount (k : ℕ) :
    GowersUncertaintyConjectureAt k ↔
      ∀ ⦃N : ℕ⦄ [NeZero N], 2 ≤ N → ∀ ⦃d : ℕ⦄, 1 ≤ d →
        ∀ f : (Fin d → ZMod N) → ℂ, f ≠ 0 →
          (((N ^ d : ℕ) : ℝ) / (#(Function.supportFinset f) : ℝ)) ^ (k + 1) ≤
            ((Function.supportFinset (prodDFT f)).cubeCount k : ℝ) := by
  rw [gowersUncertaintyConjectureAt_def, hasGowersUncertaintyExponent_def]
  exact forall₅_congr fun N _ _ d _ ↦
    forall₂_congr fun f hf ↦ one_le_mul_gowersNorm_indicator_rpow_iff_cubeCount hf k

/-- Minimum Fourier support weight $m(S)$: smallest $|\mathrm{supp}(g)|$ among nonzero $g$ with
$\mathrm{supp}(\widehat{g}) \subseteq S$, returning $0$ for $S = \emptyset$. -/
@[expose]
noncomputable def minFourierWeight {N d : ℕ} [NeZero N] (S : Finset (Fin d → ZMod N)) : ℕ :=
  sInf {n : ℕ | ∃ g : (Fin d → ZMod N) → ℂ,
    g ≠ 0 ∧ Function.supportFinset (prodDFT g) ⊆ S ∧ #(Function.supportFinset g) = n}

/-- Definitional unfolding of `ZMod.minFourierWeight`. -/
lemma minFourierWeight_def {N d : ℕ} [NeZero N] (S : Finset (Fin d → ZMod N)) :
    minFourierWeight S = sInf {n : ℕ | ∃ g : (Fin d → ZMod N) → ℂ,
      g ≠ 0 ∧ Function.supportFinset (prodDFT g) ⊆ S ∧ #(Function.supportFinset g) = n} := rfl

/-- The empty frequency subset has `minFourierWeight` equal to $0$. -/
@[simp, grind =] theorem minFourierWeight_empty {N d : ℕ} [NeZero N] :
    minFourierWeight (∅ : Finset (Fin d → ZMod N)) = 0 := by
  have hempty : {n : ℕ | ∃ g : (Fin d → ZMod N) → ℂ, g ≠ 0 ∧
      Function.supportFinset (prodDFT g) ⊆ (∅ : Finset (Fin d → ZMod N)) ∧
      #(Function.supportFinset g) = n} = ∅ := by
    ext n; simp only [Set.mem_ofPred_eq, Finset.subset_empty, Function.supportFinset_eq_empty_iff,
      prodDFT_eq_zero_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun g hg hg0 _ ↦ hg hg0
  rw [minFourierWeight_def, hempty, Nat.sInf_empty]

private lemma prodDFT_stdAddChar_dotProduct {N d : ℕ} [NeZero N] (ξ₀ m : Fin d → ZMod N) :
    prodDFT (fun x : Fin d → ZMod N ↦ (ZMod.stdAddChar (dotProduct ξ₀ x) : ℂ)) m =
      (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * if m = ξ₀ then ((N ^ d : ℕ) : ℂ) else 0 := by
  rw [prodDFT_apply]; congr 1
  have hsum : (∑ x : Fin d → ZMod N,
      (ZMod.stdAddChar (dotProduct ξ₀ x) : ℂ) * ZMod.stdAddChar (-dotProduct m x)) =
      ∑ x : Fin d → ZMod N, ZMod.stdAddChar (dotProduct (ξ₀ - m) x) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [← AddChar.map_add_eq_mul, sub_dotProduct, sub_eq_add_neg]
  simp_rw [hsum, sum_stdAddChar_dotProduct, sub_eq_zero, eq_comm, Nat.cast_pow]

/-- Every nonempty $S \subseteq (\mathbb{Z}/N\mathbb{Z})^d$ admits a minimizer $g \ne 0$ with
$\mathrm{supp}(\widehat{g}) \subseteq S$ and $|\mathrm{supp}(g)| = m(S)$. -/
theorem exists_eq_minFourierWeight {N d : ℕ} [NeZero N] {S : Finset (Fin d → ZMod N)}
    (hS : S.Nonempty) :
    ∃ g : (Fin d → ZMod N) → ℂ, g ≠ 0 ∧ Function.supportFinset (prodDFT g) ⊆ S ∧
      #(Function.supportFinset g) = minFourierWeight S := by
  obtain ⟨ξ₀, hξ₀⟩ := hS
  let g : (Fin d → ZMod N) → ℂ := fun x ↦ ZMod.stdAddChar (dotProduct ξ₀ x)
  have hg : g ≠ 0 := fun h ↦ by simpa [g, dotProduct_zero] using congr_fun h 0
  have hsupp : Function.supportFinset (prodDFT g) ⊆ S := fun m hm ↦ by
    rw [Function.mem_supportFinset_iff, prodDFT_stdAddChar_dotProduct] at hm
    split_ifs at hm with heq
    · exact heq ▸ hξ₀
    · simp at hm
  exact Nat.sInf_mem (s := {n : ℕ | ∃ g : (Fin d → ZMod N) → ℂ,
    g ≠ 0 ∧ Function.supportFinset (prodDFT g) ⊆ S ∧ #(Function.supportFinset g) = n})
    ⟨#(Function.supportFinset g), g, hg, hsupp, rfl⟩

/-- Positivity of minimum Fourier support weight: $1 \le m(S)$ for nonempty $S$. -/
theorem one_le_minFourierWeight {N d : ℕ} [NeZero N] {S : Finset (Fin d → ZMod N)}
    (hS : S.Nonempty) : 1 ≤ minFourierWeight S := by
  obtain ⟨g, hg, _, hcard⟩ := exists_eq_minFourierWeight hS
  rw [← hcard]; exact Finset.one_le_card.mpr (Function.supportFinset_nonempty_iff.mpr hg)

/-- Minimum Fourier support weight is at least $1$ if and only if $S$ is nonempty. -/
@[simp, grind =] theorem one_le_minFourierWeight_iff {N d : ℕ} [NeZero N]
    {S : Finset (Fin d → ZMod N)} : 1 ≤ minFourierWeight S ↔ S.Nonempty :=
  ⟨fun h ↦ by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty.mp hempty, minFourierWeight_empty] at h
    omega, one_le_minFourierWeight⟩

/-- Minimum Fourier support weight vanishes if and only if $S$ is empty. -/
@[simp, grind =] theorem minFourierWeight_eq_zero_iff {N d : ℕ} [NeZero N]
    {S : Finset (Fin d → ZMod N)} : minFourierWeight S = 0 ↔ S = ∅ := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, ← Nat.one_le_iff_ne_zero, one_le_minFourierWeight_iff,
    Finset.nonempty_iff_ne_empty]

/-- Minimality property $m(S) \le |\mathrm{supp}(g)|$ for any nonzero competitor $g$ with
$\mathrm{supp}(\widehat{g}) \subseteq S$. -/
theorem minFourierWeight_le_card_supportFinset {N d : ℕ} [NeZero N]
    {S : Finset (Fin d → ZMod N)} {g : (Fin d → ZMod N) → ℂ} (hg : g ≠ 0)
    (hsub : Function.supportFinset (prodDFT g) ⊆ S) :
    minFourierWeight S ≤ #(Function.supportFinset g) :=
  Nat.sInf_le ⟨g, hg, hsub, rfl⟩

/-- Antitonicity: $S_1 \subseteq S_2 \implies m(S_2) \le m(S_1)$ for nonempty $S_1$. -/
theorem minFourierWeight_anti {N d : ℕ} [NeZero N] {S₁ S₂ : Finset (Fin d → ZMod N)}
    (hS₁ : S₁.Nonempty) (hsub : S₁ ⊆ S₂) : minFourierWeight S₂ ≤ minFourierWeight S₁ := by
  obtain ⟨g, hg, hsupp, hcard⟩ := exists_eq_minFourierWeight hS₁
  exact hcard ▸ minFourierWeight_le_card_supportFinset hg (hsupp.trans hsub)

/-- Donoho–Stark lower bound $N^d \le m(S) \cdot |S|$ for nonempty $S$. -/
theorem card_le_minFourierWeight_mul_card {N d : ℕ} [NeZero N] {S : Finset (Fin d → ZMod N)}
    (hS : S.Nonempty) : N ^ d ≤ minFourierWeight S * #S := by
  obtain ⟨g, hg, hsub, hcard⟩ := exists_eq_minFourierWeight hS
  have hds := prodDFT_donoho_stark_uncertainty hg; rw [hcard] at hds
  exact hds.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

/-- Real division bound $N^d / m(S) \le |S|$ for nonempty $S$. -/
theorem div_minFourierWeight_le_card {N d : ℕ} [NeZero N] {S : Finset (Fin d → ZMod N)}
    (hS : S.Nonempty) : ((N ^ d : ℕ) : ℝ) / (minFourierWeight S : ℝ) ≤ (#S : ℝ) := by
  have hm_pos : (0 : ℝ) < (minFourierWeight S : ℝ) := Nat.cast_pos.mpr (one_le_minFourierWeight hS)
  rw [div_le_iff₀ hm_pos, mul_comm]; exact_mod_cast card_le_minFourierWeight_mul_card hS

/-- Exact product formula $m(S) \cdot |S| = N^d$ for every additive coset finset $S$. -/
theorem minFourierWeight_mul_card_of_isAddCoset {N d : ℕ} [NeZero N]
    {S : Finset (Fin d → ZMod N)} (hS : S.IsAddCoset) : minFourierWeight S * #S = N ^ d := by
  classical
  have hlower := card_le_minFourierWeight_mul_card hS.nonempty
  rw [Finset.isAddCoset_def] at hS; obtain ⟨ξ, K, hEq⟩ := hS
  let g : (Fin d → ZMod N) → ℂ := fun x ↦
    if x ∈ (0 : Fin d → ZMod N) +ᵥ (dotOrtho K : Set (Fin d → ZMod N)) then
      (1 : ℂ) * ZMod.stdAddChar (dotProduct ξ x) else 0
  have hg : g ≠ 0 := fun h0 ↦ by
    have hmem : (0 : Fin d → ZMod N) ∈
        (0 : Fin d → ZMod N) +ᵥ (dotOrtho K : Set (Fin d → ZMod N)) := by
      rw [zero_vadd]; exact (dotOrtho K).zero_mem
    simpa [g, hmem] using congr_fun h0 0
  have hg_mod : IsModulatedCosetIndicator g := by
    rw [isModulatedCosetIndicator_def]; exact ⟨1, one_ne_zero, ξ, 0, dotOrtho K, fun _ ↦ rfl⟩
  have hg_supp_dft : Function.supportFinset (prodDFT g) = S := by
    rw [← Finset.coe_inj, coe_supportFinset_prodDFT_of_modulatedCoset one_ne_zero (fun _ ↦ rfl),
      dotOrtho_dotOrtho, hEq]
  exact le_antisymm ((Nat.mul_le_mul_right #S
    (minFourierWeight_le_card_supportFinset hg (by rw [hg_supp_dft]))).trans_eq (by
      rw [← hg_supp_dft]; exact card_supportFinset_mul_prodDFT_of_isModulatedCosetIndicator hg_mod))
    hlower

/-- Exact real division formula $N^d / m(S) = |S|$ for every additive coset finset $S$. -/
theorem div_minFourierWeight_eq_card_of_isAddCoset {N d : ℕ} [NeZero N]
    {S : Finset (Fin d → ZMod N)} (hS : S.IsAddCoset) :
    ((N ^ d : ℕ) : ℝ) / (minFourierWeight S : ℝ) = (#S : ℝ) := by
  have hm_pos : (0 : ℝ) < (minFourierWeight S : ℝ) :=
    Nat.cast_pos.mpr (one_le_minFourierWeight hS.nonempty)
  rw [div_eq_iff hm_pos.ne', mul_comm]
  exact_mod_cast (minFourierWeight_mul_card_of_isAddCoset hS).symm

/-- Signal-free minimum Fourier weight reformulation of `ZMod.GowersUncertaintyConjectureAt k`. -/
theorem gowersUncertaintyConjectureAt_iff_minFourierWeight (k : ℕ) :
    GowersUncertaintyConjectureAt k ↔
      ∀ ⦃N : ℕ⦄ [NeZero N], 2 ≤ N → ∀ ⦃d : ℕ⦄, 1 ≤ d →
        ∀ S : Finset (Fin d → ZMod N), S.Nonempty →
          (((N ^ d : ℕ) : ℝ) / (minFourierWeight S : ℝ)) ^ (k + 1) ≤ (S.cubeCount k : ℝ) := by
  rw [gowersUncertaintyConjectureAt_iff_cubeCount k]
  refine ⟨fun h N _ hN d hd S hS ↦ ?_, fun h N _ hN d hd f hf ↦ ?_⟩
  · obtain ⟨g, hg, hsub, hcard⟩ := exists_eq_minFourierWeight hS
    exact (hcard ▸ h hN hd g hg).trans (by exact_mod_cast Finset.cubeCount_mono hsub)
  · let S := Function.supportFinset (prodDFT f)
    have hS : S.Nonempty := Function.supportFinset_nonempty_iff.mpr (prodDFT_ne_zero_iff.mpr hf)
    have hm_pos : (0 : ℝ) < (minFourierWeight S : ℝ) :=
      Nat.cast_pos.mpr (one_le_minFourierWeight hS)
    have hm_le : (minFourierWeight S : ℝ) ≤ (#(Function.supportFinset f) : ℝ) := by
      exact_mod_cast minFourierWeight_le_card_supportFinset hf Finset.Subset.rfl
    exact (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left
      (Nat.cast_nonneg ((N ^ d : ℕ))) hm_pos hm_le) (k + 1)).trans (h hN hd S hS)

/-- Coset-size sufficiency: $N^d / m(S) \le c(S)$ implies $(N^d / m(S))^{k+1} \le T_k(S)$. -/
theorem minFourierWeight_pow_le_cubeCount_of_le_maxCosetCard {N d k : ℕ} [NeZero N]
    {S : Finset (Fin d → ZMod N)} (hS : S.Nonempty)
    (hle : ((N ^ d : ℕ) : ℝ) / (minFourierWeight S : ℝ) ≤ (S.maxCosetCard : ℝ)) :
    (((N ^ d : ℕ) : ℝ) / (minFourierWeight S : ℝ)) ^ (k + 1) ≤ (S.cubeCount k : ℝ) := by
  have hm_pos : (0 : ℝ) < (minFourierWeight S : ℝ) := Nat.cast_pos.mpr (one_le_minFourierWeight hS)
  exact (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hm_pos.le) hle (k + 1)).trans
    (by exact_mod_cast Finset.maxCosetCard_pow_le_cubeCount S k)

/-- Set-level $k = 2$ equality characterization: for nonempty $S$,
$(N^d / m(S))^3 = T_2(S) \iff S$ is an additive coset. -/
theorem div_minFourierWeight_pow_three_eq_cubeCount_two_iff {N d : ℕ} [NeZero N]
    {S : Finset (Fin d → ZMod N)} (hS : S.Nonempty) :
    (((N ^ d : ℕ) : ℝ) / (minFourierWeight S : ℝ)) ^ 3 = (S.cubeCount 2 : ℝ) ↔ S.IsAddCoset := by
  refine ⟨fun heq ↦ ?_, fun hcos ↦ ?_⟩
  · obtain ⟨g, hg, hsub, hcard⟩ := exists_eq_minFourierWeight hS
    let Sg := Function.supportFinset (prodDFT g)
    have hm_pos : 0 < minFourierWeight S := one_le_minFourierWeight hS
    have hm_Rpos : (0 : ℝ) < (minFourierWeight S : ℝ) := Nat.cast_pos.mpr hm_pos
    have hmulN : (N ^ d) ^ 3 = minFourierWeight S ^ 3 * S.cubeCount 2 := by
      have hdiv := congr_arg (· * (minFourierWeight S : ℝ) ^ 3) heq
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hm_Rpos.ne'), mul_comm] at hdiv
      exact_mod_cast hdiv
    have hineqN : (N ^ d) ^ 3 ≤ minFourierWeight S ^ 3 * Sg.cubeCount 2 := by
      have h := pow_three_le_pow_three_mul_addEnergy hg
      rwa [hcard, ← Finset.cubeCount_two_eq_addEnergy Sg] at h
    have hcube_eq : Sg.cubeCount 2 = S.cubeCount 2 := le_antisymm (Finset.cubeCount_mono hsub)
      (Nat.le_of_mul_le_mul_left (hmulN ▸ hineqN) (pow_pos hm_pos 3))
    have hprod_eq : ((N ^ d : ℕ) : ℝ) ^ 3 =
        (#(Function.supportFinset g) : ℝ) ^ 3 * (Finset.addEnergy Sg Sg : ℝ) := by
      exact_mod_cast (by rw [hcard, ← Finset.cubeCount_two_eq_addEnergy Sg, hcube_eq, ← hmulN] :
        (N ^ d) ^ 3 = #(Function.supportFinset g) ^ 3 * Finset.addEnergy Sg Sg)
    exact (Finset.eq_of_subset_of_cubeCount_eq hsub hcube_eq) ▸
      isAddCoset_supportFinset_prodDFT_of_isModulatedCosetIndicator
        ((additive_energy_uncertainty_eq_iff hg).mp (cube_root_mul_of_pow_three
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hprod_eq))
  · rw [div_minFourierWeight_eq_card_of_isAddCoset hcos, ← Nat.cast_pow, ← hcos.cubeCount_eq 2]

private lemma gowersNorm_indicator_supportFinset_comp_neg {N d : ℕ} [NeZero N] (k : ℕ)
    (h : (Fin d → ZMod N) → ℂ) :
    AddCommGroup.gowersNorm k
      ((Function.supportFinset (fun x ↦ h (-x)) : Set (Fin d → ZMod N)).indicator
        (1 : (Fin d → ZMod N) → ℂ)) =
    AddCommGroup.gowersNorm k ((Function.supportFinset h : Set (Fin d → ZMod N)).indicator
        (1 : (Fin d → ZMod N) → ℂ)) := by
  have hind : (Function.supportFinset (fun x ↦ h (-x)) : Set (Fin d → ZMod N)).indicator
      (1 : (Fin d → ZMod N) → ℂ) = ((Function.supportFinset h : Set (Fin d → ZMod N)).indicator
        (1 : (Fin d → ZMod N) → ℂ)) ∘ (AddEquiv.neg (Fin d → ZMod N)) := by
    ext x; simp only [Set.indicator_apply, Finset.mem_coe, Function.mem_supportFinset_iff,
      Function.comp_apply, Pi.one_apply]; rfl
  rw [hind]; exact AddCommGroup.gowersNorm_comp_addEquiv k _ (AddEquiv.neg (Fin d → ZMod N))

/-- Fourier-bijection symmetry of admissible Gowers exponents under $f \mapsto \widehat{f}$. -/
theorem hasGowersUncertaintyExponent_iff_prodDFT (k : ℕ) (e : ℝ) :
    HasGowersUncertaintyExponent k e ↔
      ∀ ⦃N : ℕ⦄ [NeZero N], 2 ≤ N → ∀ ⦃d : ℕ⦄, 1 ≤ d →
        ∀ f : (Fin d → ZMod N) → ℂ, f ≠ 0 →
          1 ≤ (#(Function.supportFinset (prodDFT f)) : ℝ) * AddCommGroup.gowersNorm k
              ((Function.supportFinset f : Set (Fin d → ZMod N)).indicator
                (1 : (Fin d → ZMod N) → ℂ)) ^ e := by
  rw [hasGowersUncertaintyExponent_def]; constructor
  · intro h N _ hN d hd f hf
    have h1 := h hN hd (prodDFT f) (prodDFT_ne_zero_iff.mpr hf)
    rwa [show prodDFT (prodDFT f) = fun x ↦ f (-x) from funext (prodDFT_prodDFT f),
      gowersNorm_indicator_supportFinset_comp_neg k f] at h1
  · intro hdual N _ hN d hd f hf
    let g : (Fin d → ZMod N) → ℂ := fun x ↦ prodDFT f (-x)
    have hg : g ≠ 0 := fun h0 ↦ prodDFT_ne_zero_iff.mpr hf
      (funext fun x ↦ by simpa [g] using congr_fun h0 (-x))
    have hdft_g : prodDFT g = f := by
      ext ξ; simp only [g]; rw [prodDFT_comp_neg, prodDFT_prodDFT, neg_neg]
    have h2 := hdual hN hd g hg
    rwa [hdft_g, gowersNorm_indicator_supportFinset_comp_neg k (prodDFT f)] at h2

/-- Fourier-bijection reformulation of `ZMod.GowersUncertaintyConjectureAt k`. -/
theorem gowersUncertaintyConjectureAt_iff_prodDFT (k : ℕ) :
    GowersUncertaintyConjectureAt k ↔
      ∀ ⦃N : ℕ⦄ [NeZero N], 2 ≤ N → ∀ ⦃d : ℕ⦄, 1 ≤ d →
        ∀ f : (Fin d → ZMod N) → ℂ, f ≠ 0 →
          1 ≤ (#(Function.supportFinset (prodDFT f)) : ℝ) * AddCommGroup.gowersNorm k
              ((Function.supportFinset f : Set (Fin d → ZMod N)).indicator
                (1 : (Fin d → ZMod N) → ℂ)) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1)) :=
  hasGowersUncertaintyExponent_iff_prodDFT k ((2 : ℝ) ^ k / ((k : ℝ) + 1))

/-- At order $k = 3$, the uncertainty product is invariant under replacing
$1_{\mathrm{supp}(\widehat{f})}$ by $\widehat{1_{\mathrm{supp}(\widehat{f})}}$. -/
theorem mul_gowersNorm_three_indicator_prodDFT_sq {N d : ℕ} [NeZero N]
    (f : (Fin d → ZMod N) → ℂ) :
    (#(Function.supportFinset f) : ℝ) * AddCommGroup.gowersNorm 3
        ((Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
          (1 : (Fin d → ZMod N) → ℂ)) ^ 2 =
    (#(Function.supportFinset f) : ℝ) * AddCommGroup.gowersNorm 3
        (prodDFT ((Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
          (1 : (Fin d → ZMod N) → ℂ))) ^ 2 := by
  rw [gowersNorm_three_prodDFT]
end CombinatorialReformulations
end ZMod
namespace Finset
section CosetMinFourierWeight
/-- For every additive coset finset $S$ and $k \in \mathbb{N}$, $(N^d / m(S))^{k+1} = T_k(S)$. -/
theorem IsAddCoset.minFourierWeight_pow_eq_cubeCount {N d : ℕ} [NeZero N]
    {S : Finset (Fin d → ZMod N)} (hS : S.IsAddCoset) (k : ℕ) :
    (((N ^ d : ℕ) : ℝ) / (ZMod.minFourierWeight S : ℝ)) ^ (k + 1) = (S.cubeCount k : ℝ) := by
  rw [ZMod.div_minFourierWeight_eq_card_of_isAddCoset hS, ← Nat.cast_pow, ← hS.cubeCount_eq k]
end CosetMinFourierWeight
end Finset
/-! ### Non-Vacuity Benchmarks on $\mathbb{Z}/3\mathbb{Z}$ -/
namespace ZMod
section ZModThreeUncertaintyBenchmark
/-- Separation benchmark on $\mathrm{Fin}\, 1 \to \mathbb{Z}/3\mathbb{Z}$ via $\delta_0 - \delta_1$:
$|\mathrm{supp}(f)| = 2$, $S = \{1, 2\}$, $m(S) = 2$, $c(S) = 1$, $T_2(S) = 6$,
$2 \cdot \|1_S\|_{U^2}^{4/3} > 1$, and $2 \cdot c(S) / 3 < 1$. -/
theorem exists_twoPointDiff_zmod_three_uncertainty_witness :
    ∃ (f : (Fin 1 → ZMod 3) → ℂ) (S : Finset (Fin 1 → ZMod 3)),
      f ≠ 0 ∧ S = Function.supportFinset (prodDFT f) ∧
      #(Function.supportFinset f) = 2 ∧ #S = 2 ∧
      minFourierWeight S = 2 ∧ S.maxCosetCard = 1 ∧ S.cubeCount 2 = 6 ∧
      1 < (#(Function.supportFinset f) : ℝ) * AddCommGroup.gowersNorm 2
          ((S : Set (Fin 1 → ZMod 3)).indicator (1 : (Fin 1 → ZMod 3) → ℂ)) ^ ((4 : ℝ) / 3) ∧
      (#(Function.supportFinset f) : ℝ) * (S.maxCosetCard : ℝ) / ((3 ^ 1 : ℕ) : ℝ) < 1 := by
  let f : (Fin 1 → ZMod 3) → ℂ := fun x ↦ if x 0 = 0 then 1 else if x 0 = 1 then -1 else 0
  let e : ZMod 3 ≃+ (Fin 1 → ZMod 3) := (finOneAddEquiv 3).symm
  let S : Finset (Fin 1 → ZMod 3) := ({1, 2} : Finset (ZMod 3)).map e.toEmbedding
  have hf : f ≠ 0 := fun h0 ↦ by simpa [f] using congr_fun h0 0
  have hmem (A : Finset (ZMod 3)) (x : Fin 1 → ZMod 3) :
      x ∈ A.map e.toEmbedding ↔ x 0 ∈ A := by rw [Finset.mem_map_equiv]; rfl
  have hcases : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have hne01 : (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 := by decide
  have hsupp_f : Function.supportFinset f = ({0, 1} : Finset (ZMod 3)).map e.toEmbedding := by
    ext x; rw [Function.mem_supportFinset_iff, hmem, Finset.mem_insert, Finset.mem_singleton]
    rcases hcases (x 0) with hx | hx | hx <;> simp [f, hx, hne01.1, hne01.2.1, hne01.2.2]
  have hdft_eval (m : Fin 1 → ZMod 3) : prodDFT f m =
      ((((3 : ℕ) : ℝ) ^ (-((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * (1 - ZMod.stdAddChar (-m 0)) := by
    rw [prodDFT_apply]; congr 1
    rw [Fintype.sum_equiv (finOneAddEquiv 3).toEquiv
      (fun x ↦ f x * ZMod.stdAddChar (-dotProduct m x)) (fun a ↦
        (if a = 0 then (1 : ℂ) else if a = 1 then -1 else 0) * ZMod.stdAddChar (-(m 0 * a)))
      (fun x ↦ by
        rw [show dotProduct m x = m 0 * x 0 from (Fin.sum_univ_one _)]; rfl),
      show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [hne01.1, hne01.2.1, hne01.2.2, sub_eq_add_neg]
  have hsupp_dft : Function.supportFinset (prodDFT f) = S := by
    ext m; rw [Function.mem_supportFinset_iff, hdft_eval m]
    change _ ↔ m ∈ ({1, 2} : Finset (ZMod 3)).map e.toEmbedding
    rw [hmem, Finset.mem_insert, Finset.mem_singleton]
    have hsc : ((((3 : ℕ) : ℝ) ^ (-((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne'
    rw [mul_ne_zero_iff, and_iff_right hsc, sub_ne_zero, ne_comm,
      ← (ZMod.stdAddChar (N := 3)).map_zero_eq_one,
      (ZMod.injective_stdAddChar (N := 3)).ne_iff, neg_ne_zero]
    rcases hcases (m 0) with hm | hm | hm <;>
      simp [hm, hne01.1, hne01.2.1, hne01.1.symm, hne01.2.1.symm]
  have hcard_f : #(Function.supportFinset f) = 2 := by rw [hsupp_f, Finset.card_map]; decide
  have hcard_S : #S = 2 := by rw [Finset.card_map]; decide
  have hm_S : minFourierWeight S = 2 := by
    have hupper := (minFourierWeight_le_card_supportFinset hf (by rw [hsupp_dft])).trans_eq hcard_f
    have hlower : 3 ≤ minFourierWeight S * 2 := by
      have h := card_le_minFourierWeight_mul_card (Finset.card_pos.mp (by rw [hcard_S]; decide))
      rwa [hcard_S, pow_one] at h
    omega
  have hc_S : S.maxCosetCard = 1 :=
    (Finset.maxCosetCard_map_addEquiv e {1, 2}).trans Finset.maxCosetCard_one_two_zmod_three
  have hT2_S : S.cubeCount 2 = 6 :=
    (Finset.cubeCount_map_addEquiv e 2 {1, 2}).trans Finset.cubeCount_two_one_two_zmod_three
  have hstrict : 1 < (#(Function.supportFinset f) : ℝ) * AddCommGroup.gowersNorm 2
      ((S : Set (Fin 1 → ZMod 3)).indicator (1 : (Fin 1 → ZMod 3) → ℂ)) ^ ((4 : ℝ) / 3) := by
    have hdiv := Finset.gowersNorm_indicator_one_rpow_div 2 S
    rw [show (2 : ℝ) ^ 2 / (((2 : ℕ) : ℝ) + 1) = (4 : ℝ) / 3 by norm_num,
      show (1 : ℝ) / (((2 : ℕ) : ℝ) + 1) = (1 : ℝ) / 3 by norm_num] at hdiv
    rw [hcard_f, hdiv, hT2_S, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_one,
      mul_div_assoc', one_lt_div (by norm_num : (0 : ℝ) < ((3 : ℕ) : ℝ))]
    by_contra! hle
    have hp := pow_le_pow_left₀ (by positivity) hle 3
    rw [mul_pow, ← Real.rpow_natCast (((6 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by norm_num), show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one] at hp
    norm_num at hp
  exact ⟨f, S, hf, hsupp_dft.symm, hcard_f, hcard_S, hm_S, hc_S, hT2_S, hstrict,
    by rw [hcard_f, hc_S]; norm_num⟩
end ZModThreeUncertaintyBenchmark
end ZMod
