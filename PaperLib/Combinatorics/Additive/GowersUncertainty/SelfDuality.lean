module

public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm
public import Mathlib.Analysis.Fourier.ZMod

/-!
# Unitary Product DFT, Donoho–Stark Uncertainty, and $U^3$ Fourier Self-Duality

Higher-dimensional discrete Fourier analysis and Gowers uniformity self-duality on
`Fin d → ZMod N` (`[NeZero N]`): decidability-free finite supports (`Function.supportFinset`),
unitary product DFT (`ZMod.prodDFT`), dot-product annihilator subgroups (`ZMod.dotOrtho`), the
Donoho–Stark uncertainty inequality and Matolcsi–Szűcs equality characterization, primal/dual
hypercube subgroups ($H_k$ and $L_k$), the Fourier expansion of $\|g\|_{U^k}^{2^k}$, and exact
$U^3$ Fourier self-duality $\|\widehat{f}\|_{U^3} = \|f\|_{U^3}$ with sharpness for $k \ne 3$.

## Main declarations

* `Function.supportFinset`: decidability-free finite support of $f : \alpha \to \beta$.
* `AddCommGroup.gowersNorm_comp_addEquiv`: invariance of `AddCommGroup.gowersNorm` under `≃+`.
* `ZMod.prodDFT`, `ZMod.prodDFTLinearEquiv`, `ZMod.finOneAddEquiv`: unitary DFT on
  `Fin d → ZMod N`, bundled `ℂ`-linear equivalence, and 1D additive equivalence.
* `ZMod.prodDFT_prodDFT`, `ZMod.sum_prodDFT_mul_stdAddChar`,
  `ZMod.parityConj_apply_eq_sum_prodDFT`, `ZMod.sum_prodDFT_mul_conj_prodDFT`,
  `ZMod.sum_norm_prodDFT_sq`, `ZMod.prodDFT_finOne_eq_dft`: double-DFT reflection, Fourier
  inversion, parity-conjugated inversion, Parseval's and Plancherel's identities, and 1D
  compatibility with `ZMod.dft`.
* `ZMod.dotOrtho`, `ZMod.prodDFT_modulatedCoset_apply`, `ZMod.card_mul_card_dotOrtho`,
  `ZMod.dotOrtho_dotOrtho`, `ZMod.IsModulatedCosetIndicator`,
  `ZMod.prodDFT_donoho_stark_uncertainty`, `ZMod.donoho_stark_eq_iff`: annihilator duality,
  modulated coset DFT and indicators, Donoho–Stark, and Matolcsi–Szűcs rigidity.
* `ZMod.cubeParamHom`, `ZMod.cubeSubgroup`, `ZMod.dualCubeSubgroup`,
  `ZMod.gowersNorm_pow_two_pow_eq_sum_dualCubeSubgroup`, `ZMod.gowersNorm_two_prodDFT_pow_four`,
  `ZMod.cubeSubgroup_eq_dualCubeSubgroup_three`, `ZMod.cubeSubgroup_eq_dualCubeSubgroup_iff`,
  `ZMod.gowersNorm_three_prodDFT_pow_eight`, `ZMod.gowersNorm_three_prodDFT`,
  `ZMod.exists_gowersNorm_prodDFT_ne`: Fourier $U^k$ expansion and exact $k = 3$ self-duality.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Function
/-! ### Decidability-Free Finite Support -/
section SupportFinset
variable {α β : Type*} [Fintype α] [Zero β]
/-- Decidability-free finite support $\{x \in \alpha \mid f(x) \ne 0\}$ on a `Fintype`. -/
noncomputable def supportFinset (f : α → β) : Finset α :=
  (Set.toFinite (Function.support f)).toFinset

/-- Definitional unfolding of `Function.supportFinset`. -/
lemma supportFinset_def (f : α → β) :
    supportFinset f = (Set.toFinite (Function.support f)).toFinset := rfl

@[simp, grind =] lemma mem_supportFinset_iff {f : α → β} {x : α} :
    x ∈ supportFinset f ↔ f x ≠ 0 := by simp [supportFinset]

@[simp, grind =] lemma coe_supportFinset (f : α → β) :
    (supportFinset f : Set α) = Function.support f := by simp [supportFinset]

@[simp, grind =] lemma supportFinset_eq_empty_iff {f : α → β} :
    supportFinset f = ∅ ↔ f = 0 := by simp [Finset.ext_iff, funext_iff]

@[simp, grind =] lemma supportFinset_nonempty_iff {f : α → β} :
    (supportFinset f).Nonempty ↔ f ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, not_iff_not, supportFinset_eq_empty_iff]

@[simp] lemma supportFinset_zero : supportFinset (0 : α → β) = ∅ :=
  supportFinset_eq_empty_iff.mpr rfl
end SupportFinset

section SupportFinsetOps
/-- Scaling a function by a nonzero scalar preserves `Function.supportFinset`. -/
theorem supportFinset_smul_of_ne_zero {α R M : Type*} [Fintype α] [Semiring R] [IsDomain R]
    [AddCommMonoid M] [Module R M] [Module.IsTorsionFree R M] {c : R} (hc : c ≠ 0) (f : α → M) :
    supportFinset (c • f) = supportFinset f := by
  rw [← Finset.coe_inj, coe_supportFinset, coe_supportFinset,
    Function.support_const_smul_of_ne_zero c f hc]

/-- Precomposing with an equivalence preserves the cardinality of `Function.supportFinset`. -/
theorem card_supportFinset_comp_equiv {α α' β : Type*} [Fintype α] [Fintype α'] [Zero β]
    (f : α' → β) (e : α ≃ α') : #(supportFinset (f ∘ e)) = #(supportFinset f) := by
  have hmap : (supportFinset (f ∘ e)).map e.toEmbedding = supportFinset f := by
    ext y; simp only [mem_map_equiv, mem_supportFinset_iff, Function.comp_apply,
      Equiv.apply_symm_apply]
  rw [← hmap, card_map]
end SupportFinsetOps
end Function

namespace AddCommGroup
/-! ### Transport of Gowers Uniformity Norms Across Additive Equivalences -/
section GowersEquiv
private lemma cubeShift_comp_addEquiv {k : ℕ} {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    (ω : Fin k → Bool) (h : Fin k → G) (e : G ≃+ G') :
    e (cubeShift ω h) = cubeShift ω (e ∘ h) := by
  rw [cubeShift_def, cubeShift_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Transport of `AddCommGroup.gowersNorm` across any additive equivalence $e : G \simeq_+ G'$. -/
theorem gowersNorm_comp_addEquiv {G G' : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup G'] [Fintype G'] (k : ℕ) (f : G' → ℂ) (e : G ≃+ G') :
    gowersNorm k (f ∘ e) = gowersNorm k f := by
  have hdiag : gowersBoxDiag k (f ∘ e) = gowersBoxDiag k f := by
    rw [gowersBoxDiag_def, gowersBoxDiag_def, gowersBoxInner_def, gowersBoxInner_def]
    refine Fintype.expect_equiv e.toEquiv _ _ fun x ↦
      Fintype.expect_equiv (Equiv.arrowCongr (Equiv.refl (Fin k)) e.toEquiv) _ _ fun h ↦
        Finset.prod_congr rfl fun ω _ ↦ ?_
    simp only [Function.comp_apply, map_add, cubeShift_comp_addEquiv]; rfl
  rw [gowersNorm_def, gowersNorm_def, hdiag]
end GowersEquiv
end AddCommGroup

namespace ZMod
/-! ### Unitary Discrete Fourier Transform on `Fin d → ZMod N` -/
section ProdDFT
private lemma prodDFTScale_pos (N d : ℕ) [NeZero N] : 0 < (N : ℝ) ^ (-(d : ℝ) / 2) :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))) _

private lemma prodDFTScale_sq (N d : ℕ) [NeZero N] :
    ((N : ℝ) ^ (-(d : ℝ) / 2)) * ((N : ℝ) ^ (-(d : ℝ) / 2)) = (((N : ℝ) ^ d))⁻¹ := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [← Real.rpow_add hN, show -(d : ℝ) / 2 + -(d : ℝ) / 2 = -(d : ℝ) by ring,
    Real.rpow_neg hN.le, Real.rpow_natCast]

private lemma prodDFTScale_mul_self_complex (N d : ℕ) [NeZero N] :
    ((((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) *
      (N ^ d : ℂ) = 1 := by
  have hN : (N : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [← Complex.ofReal_mul, prodDFTScale_sq, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, inv_mul_cancel₀ hN]

private lemma stdAddChar_eq_one_iff {N : ℕ} [NeZero N] {t : ZMod N} :
    ZMod.stdAddChar t = 1 ↔ t = 0 := by
  rw [← (ZMod.stdAddChar (N := N)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff]

private lemma stdAddChar_ne_zero {N : ℕ} [NeZero N] (t : ZMod N) :
    (ZMod.stdAddChar t : ℂ) ≠ 0 := by
  rw [← norm_ne_zero_iff, AddChar.norm_apply]; exact one_ne_zero

private noncomputable def dotAddChar {N d : ℕ} [NeZero N] (a : Fin d → ZMod N) :
    AddChar (Fin d → ZMod N) ℂ where
  toFun x := ZMod.stdAddChar (dotProduct a x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [dotProduct_add, AddChar.map_add_eq_mul]

@[simp] private lemma dotAddChar_apply {N d : ℕ} [NeZero N] (a x : Fin d → ZMod N) :
    dotAddChar a x = ZMod.stdAddChar (dotProduct a x) := rfl

private lemma dotAddChar_eq_zero_iff {N d : ℕ} [NeZero N] {a : Fin d → ZMod N} :
    dotAddChar a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun ha ↦ by ext x; simp [ha]⟩
  have hi : ZMod.stdAddChar (dotProduct a (Pi.single i 1)) = 1 :=
    DFunLike.congr_fun h (Pi.single i 1)
  simpa [dotProduct_single] using stdAddChar_eq_one_iff.mp hi

/-- Unitary discrete Fourier transform $\widehat{f}(m) = N^{-d/2} \sum_x f(x)\,\chi(-m \cdot x)$. -/
noncomputable def prodDFT {N d : ℕ} [NeZero N] (f : (Fin d → ZMod N) → ℂ)
    (m : Fin d → ZMod N) : ℂ :=
  (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
    ∑ x : Fin d → ZMod N, f x * ZMod.stdAddChar (-dotProduct m x)

/-- Definitional unfolding of `ZMod.prodDFT`. -/
lemma prodDFT_def {N d : ℕ} [NeZero N] (f : (Fin d → ZMod N) → ℂ) :
    prodDFT f = fun m ↦ (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      ∑ x : Fin d → ZMod N, f x * ZMod.stdAddChar (-dotProduct m x) := rfl

@[simp, grind =] lemma prodDFT_apply {N d : ℕ} [NeZero N] (f : (Fin d → ZMod N) → ℂ)
    (m : Fin d → ZMod N) : prodDFT f m = (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      ∑ x : Fin d → ZMod N, f x * ZMod.stdAddChar (-dotProduct m x) := rfl

@[simp] lemma prodDFT_zero {N d : ℕ} [NeZero N] : prodDFT (0 : (Fin d → ZMod N) → ℂ) = 0 := by
  ext m; simp

/-- Linearity of `ZMod.prodDFT` under pointwise addition. -/
theorem prodDFT_add {N d : ℕ} [NeZero N] (f g : (Fin d → ZMod N) → ℂ) :
    prodDFT (f + g) = prodDFT f + prodDFT g := by
  ext m; simp only [prodDFT_apply, Pi.add_apply, add_mul, sum_add_distrib, mul_add]

/-- Linearity of `ZMod.prodDFT` under complex scalar multiplication. -/
theorem prodDFT_smul {N d : ℕ} [NeZero N] (c : ℂ) (f : (Fin d → ZMod N) → ℂ) :
    prodDFT (c • f) = c • prodDFT f := by
  ext m; simp only [prodDFT_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, mul_left_comm]

/-- Reflection equivariance $\widehat{x \mapsto f(-x)}(m) = \widehat{f}(-m)$ of `ZMod.prodDFT`. -/
theorem prodDFT_comp_neg {N d : ℕ} [NeZero N] (f : (Fin d → ZMod N) → ℂ)
    (m : Fin d → ZMod N) : prodDFT (fun x ↦ f (-x)) m = prodDFT f (-m) := by
  simp only [prodDFT_apply]; congr 1
  exact Fintype.sum_equiv (Equiv.neg (Fin d → ZMod N)) _ _ fun x ↦ by
    simp [dotProduct_neg, neg_dotProduct]

/-- Character orthogonality $\sum_x \chi(a \cdot x) = N^d\,\mathbf{1}_{a = 0}$. -/
theorem sum_stdAddChar_dotProduct {N d : ℕ} [NeZero N] (a : Fin d → ZMod N) :
    (∑ x : Fin d → ZMod N, ZMod.stdAddChar (dotProduct a x)) =
      if a = 0 then (N ^ d : ℂ) else 0 := by
  simpa only [dotAddChar_apply, dotAddChar_eq_zero_iff, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Nat.cast_pow] using AddChar.sum_eq_ite (dotAddChar a)

/-- Double discrete Fourier transform law $\widehat{\widehat{f}}(\xi) = f(-\xi)$. -/
theorem prodDFT_prodDFT {N d : ℕ} [NeZero N] (f : (Fin d → ZMod N) → ℂ)
    (ξ : Fin d → ZMod N) : prodDFT (prodDFT f) ξ = f (-ξ) := by
  let s : ℂ := (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
  rw [prodDFT_apply]; change s * ∑ m, prodDFT f m * ZMod.stdAddChar (-dotProduct ξ m) = f (-ξ)
  have hm (m : Fin d → ZMod N) : prodDFT f m * ZMod.stdAddChar (-dotProduct ξ m) =
      ∑ x, s * (f x * ZMod.stdAddChar (-dotProduct m x) * ZMod.stdAddChar (-dotProduct ξ m)) := by
    rw [prodDFT_apply, mul_sum, sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hm]; rw [sum_comm]
  have hinner (x : Fin d → ZMod N) :
      (∑ m, s * (f x * ZMod.stdAddChar (-dotProduct m x) * ZMod.stdAddChar (-dotProduct ξ m))) =
        s * f x * ∑ m, ZMod.stdAddChar (dotProduct (-(x + ξ)) m) := by
    rw [mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc (f x), ← AddChar.map_add_eq_mul, show -dotProduct m x + -dotProduct ξ m =
      dotProduct (-(x + ξ)) m by rw [dotProduct_comm m x, neg_dotProduct, add_dotProduct, neg_add]]
    ring
  simp_rw [hinner, sum_stdAddChar_dotProduct]
  have hite (x : Fin d → ZMod N) : s * f x * (if -(x + ξ) = 0 then (N ^ d : ℂ) else 0) =
      if x = -ξ then s * f x * (N ^ d : ℂ) else 0 := by
    have hiff : -(x + ξ) = 0 ↔ x = -ξ := by rw [neg_eq_zero, add_eq_zero_iff_eq_neg]
    by_cases hx : x = -ξ
    · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
    · rw [ite_eq_right (mt hiff.mp hx), ite_eq_right hx, mul_zero]
  simp_rw [hite]; rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    show s * (s * f (-ξ) * (N ^ d : ℂ)) = f (-ξ) * ((s * s) * (N ^ d : ℂ)) by ring,
    prodDFTScale_mul_self_complex, mul_one]

/-- Unitary Fourier inversion $N^{-d/2} \sum_m \widehat{f}(m)\,\chi(m \cdot x) = f(x)$. -/
theorem sum_prodDFT_mul_stdAddChar {N d : ℕ} [NeZero N] (f : (Fin d → ZMod N) → ℂ)
    (x : Fin d → ZMod N) : (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      (∑ m : Fin d → ZMod N, prodDFT f m * ZMod.stdAddChar (dotProduct m x)) = f x := by
  have h := prodDFT_prodDFT f (-x); rw [neg_neg] at h; rw [← h, prodDFT_apply]
  congr 2; ext m; rw [neg_dotProduct, neg_neg, dotProduct_comm]

private lemma parityConj_sum {ι : Type*} (s : Finset ι) (k : ℕ) (g : ι → ℂ) :
    AddCommGroup.parityConj k (∑ i ∈ s, g i) = ∑ i ∈ s, AddCommGroup.parityConj k (g i) := by
  rw [AddCommGroup.parityConj_def]; split_ifs with hk
  · simp [AddCommGroup.parityConj_of_even hk]
  · rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦
      (AddCommGroup.parityConj_of_odd (Nat.not_even_iff_odd.mp hk) (g i)).symm

private lemma parityConj_ofReal (k : ℕ) (r : ℝ) :
    AddCommGroup.parityConj k (r : ℂ) = (r : ℂ) := by
  rw [AddCommGroup.parityConj_def]; split_ifs <;> simp

private lemma parityConj_stdAddChar {N : ℕ} [NeZero N] (k : ℕ) (t : ZMod N) :
    AddCommGroup.parityConj k (ZMod.stdAddChar t) = ZMod.stdAddChar ((-1 : ℤ) ^ k • t) := by
  rw [AddCommGroup.parityConj_def]; split_ifs with hk
  · rw [Even.neg_one_pow hk, one_smul]
  · rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp hk), neg_one_smul, ← AddChar.inv_apply_eq_conj,
      AddChar.map_neg_eq_inv]

/-- Parity-conjugated Fourier inversion on `Fin d → ZMod N`. -/
theorem parityConj_apply_eq_sum_prodDFT {N d : ℕ} [NeZero N] (k : ℕ)
    (g : (Fin d → ZMod N) → ℂ) (y : Fin d → ZMod N) :
    AddCommGroup.parityConj k (g y) = (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      ∑ ξ : Fin d → ZMod N, AddCommGroup.parityConj k (prodDFT g ξ) *
        ZMod.stdAddChar ((-1 : ℤ) ^ k • dotProduct ξ y) := by
  conv_lhs => rw [← sum_prodDFT_mul_stdAddChar g y]
  rw [AddCommGroup.parityConj_mul_right, parityConj_ofReal, parityConj_sum]; congr 1
  exact Finset.sum_congr rfl fun ξ _ ↦ by
    rw [AddCommGroup.parityConj_mul_right, parityConj_stdAddChar]

/-- `ZMod.prodDFT` bundled as a `ℂ`-linear equivalence on `(Fin d → ZMod N) → ℂ`. -/
noncomputable def prodDFTLinearEquiv (N d : ℕ) [NeZero N] :
    ((Fin d → ZMod N) → ℂ) ≃ₗ[ℂ] ((Fin d → ZMod N) → ℂ) where
  toFun := prodDFT
  map_add' := prodDFT_add
  map_smul' := prodDFT_smul
  invFun g x := prodDFT g (-x)
  left_inv f := funext fun x ↦ by dsimp only; rw [prodDFT_prodDFT, neg_neg]
  right_inv g := funext fun m ↦ by dsimp only; rw [prodDFT_comp_neg, prodDFT_prodDFT, neg_neg]

@[simp] lemma prodDFTLinearEquiv_apply {N d : ℕ} [NeZero N] (f : (Fin d → ZMod N) → ℂ) :
    prodDFTLinearEquiv N d f = prodDFT f := rfl

@[simp] lemma prodDFTLinearEquiv_symm_apply {N d : ℕ} [NeZero N] (g : (Fin d → ZMod N) → ℂ)
    (x : Fin d → ZMod N) : (prodDFTLinearEquiv N d).symm g x = prodDFT g (-x) := rfl

/-- Vanishing equivalence $\widehat{f} = 0 \iff f = 0$ for `ZMod.prodDFT`. -/
@[simp] theorem prodDFT_eq_zero_iff {N d : ℕ} [NeZero N] {f : (Fin d → ZMod N) → ℂ} :
    prodDFT f = 0 ↔ f = 0 := (prodDFTLinearEquiv N d).map_eq_zero_iff

/-- Nonvanishing equivalence $\widehat{f} \ne 0 \iff f \ne 0$ for `ZMod.prodDFT`. -/
theorem prodDFT_ne_zero_iff {N d : ℕ} [NeZero N] {f : (Fin d → ZMod N) → ℂ} :
    prodDFT f ≠ 0 ↔ f ≠ 0 := prodDFT_eq_zero_iff.not

/-- Plancherel's identity $\sum_m \|\widehat{f}(m)\|^2 = \sum_x \|f(x)\|^2$ for `ZMod.prodDFT`. -/
theorem sum_norm_prodDFT_sq {N d : ℕ} [NeZero N] (f : (Fin d → ZMod N) → ℂ) :
    (∑ m : Fin d → ZMod N, ‖prodDFT f m‖ ^ 2) = ∑ x : Fin d → ZMod N, ‖f x‖ ^ 2 := by
  let s : ℂ := (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
  refine Complex.ofReal_inj.mp ?_
  simp only [Complex.ofReal_sum, Complex.ofReal_pow]; simp_rw [← Complex.mul_conj']
  have hterm (m : Fin d → ZMod N) : prodDFT f m * starRingEnd ℂ (prodDFT f m) =
      ∑ x, starRingEnd ℂ (f x) * (s * (prodDFT f m * ZMod.stdAddChar (dotProduct m x))) := by
    conv_lhs => rw [show starRingEnd ℂ (prodDFT f m) =
        s * ∑ x, starRingEnd ℂ (f x) * ZMod.stdAddChar (dotProduct m x) by
      rw [prodDFT_apply, map_mul, Complex.conj_ofReal, map_sum]; congr 1
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [map_mul, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]]
    rw [← mul_assoc, mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  simp_rw [hterm]; rw [sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [← mul_sum, ← mul_sum, sum_prodDFT_mul_stdAddChar, mul_comm]

/-- Canonical additive equivalence `(Fin 1 → ZMod N) ≃+ ZMod N` evaluating at `0`. -/
def finOneAddEquiv (N : ℕ) : (Fin 1 → ZMod N) ≃+ ZMod N where
  toFun x := x 0
  invFun a _ := a
  left_inv x := funext fun i ↦ by rw [Fin.eq_zero i]
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] lemma finOneAddEquiv_apply (N : ℕ) (x : Fin 1 → ZMod N) : finOneAddEquiv N x = x 0 := rfl

@[simp] lemma finOneAddEquiv_symm_apply (N : ℕ) (a : ZMod N) (i : Fin 1) :
    (finOneAddEquiv N).symm a i = a := rfl

/-- Compatibility between `ZMod.prodDFT` at dimension $d = 1$ and Mathlib's `ZMod.dft`. -/
theorem prodDFT_finOne_eq_dft {N : ℕ} [NeZero N] (g : ZMod N → ℂ) (m : Fin 1 → ZMod N) :
    prodDFT (fun x ↦ g (x 0)) m = (((N : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ZMod.dft g (m 0) := by
  have hdot (x : Fin 1 → ZMod N) : dotProduct m x = x 0 * m 0 := by
    change ∑ i : Fin 1, m i * x i = x 0 * m 0; rw [Fin.sum_univ_one, mul_comm]
  rw [prodDFT_apply, ZMod.dft_apply, Nat.cast_one]; congr 1
  refine Fintype.sum_equiv (finOneAddEquiv N).toEquiv
    (fun x ↦ g (x 0) * ZMod.stdAddChar (-dotProduct m x))
    (fun j ↦ ZMod.stdAddChar (-(j * m 0)) • g j) fun x ↦ ?_
  rw [hdot x]; simp [finOneAddEquiv_apply, smul_eq_mul, mul_comm]
end ProdDFT

/-! ### Orthogonal Annihilator Subgroup and Donoho–Stark / Matolcsi–Szűcs Uncertainty -/
section DonohoStark
private lemma card_addSubgroup_toFinset {α : Type*} [AddGroup α] [Finite α]
    (H : AddSubgroup α) : #(Set.toFinite (H : Set α)).toFinset = Nat.card H := by
  classical
  let _ := Fintype.ofFinite α
  have hf : (Set.toFinite (H : Set α)).toFinset = Finset.univ.filter (· ∈ H) := by
    ext x; rw [Set.Finite.mem_toFinset, Finset.mem_filter, SetLike.mem_coe]
    exact ⟨fun h ↦ ⟨Finset.mem_univ x, h⟩, And.right⟩
  rw [hf, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

private lemma sum_supportFinset_eq_univ {α β γ : Type*} [Fintype α] [Zero β] [AddCommMonoid γ]
    (f : α → β) (g : α → γ) (hg : ∀ x, f x = 0 → g x = 0) :
    ∑ x ∈ Function.supportFinset f, g x = ∑ x : α, g x :=
  Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦
    hg x (not_not.mp (mt Function.mem_supportFinset_iff.mpr hx))

/-- Dot-product orthogonal annihilator subgroup
$H^\perp = \{m \mid \forall h \in H, m \cdot h = 0\}$. -/
def dotOrtho {N d : ℕ} (H : AddSubgroup (Fin d → ZMod N)) : AddSubgroup (Fin d → ZMod N) where
  carrier := {m | ∀ h ∈ H, dotProduct m h = 0}
  zero_mem' _ _ := zero_dotProduct _
  add_mem' ha hb h hh := by rw [add_dotProduct, ha h hh, hb h hh, add_zero]
  neg_mem' ha h hh := by rw [neg_dotProduct, ha h hh, neg_zero]

/-- Definitional carrier formula for `ZMod.dotOrtho`. -/
lemma dotOrtho_def {N d : ℕ} (H : AddSubgroup (Fin d → ZMod N)) :
    (dotOrtho H : Set (Fin d → ZMod N)) = {m | ∀ h ∈ H, dotProduct m h = 0} := rfl

@[simp, grind =] lemma mem_dotOrtho_iff {N d : ℕ} {H : AddSubgroup (Fin d → ZMod N)}
    {m : Fin d → ZMod N} : m ∈ dotOrtho H ↔ ∀ h ∈ H, dotProduct m h = 0 := Iff.rfl

private lemma card_coset_finset {N d : ℕ} [NeZero N]
    (y : Fin d → ZMod N) (H : AddSubgroup (Fin d → ZMod N)) :
    #(Set.toFinite (y +ᵥ (H : Set (Fin d → ZMod N)))).toFinset = Nat.card H := by
  classical
  refine (Finset.card_bij (fun x _ ↦ -y + x) ?_ (fun _ _ _ _ h ↦ add_left_cancel h) ?_).trans
    (card_addSubgroup_toFinset H)
  · intro x hx; simp only [Set.Finite.mem_toFinset] at hx ⊢; exact (mem_leftAddCoset_iff y).mp hx
  · intro h hh; simp only [Set.Finite.mem_toFinset] at hh ⊢
    exact ⟨y + h, mem_leftAddCoset y hh, neg_add_cancel_left y h⟩

private lemma sum_subgroup_stdAddChar {N d : ℕ} [NeZero N]
    (H : AddSubgroup (Fin d → ZMod N)) (a : Fin d → ZMod N) :
    (∑ x : Fin d → ZMod N, (H : Set (Fin d → ZMod N)).indicator
        (fun x ↦ ZMod.stdAddChar (dotProduct a x)) x) =
      (dotOrtho H : Set (Fin d → ZMod N)).indicator (fun _ ↦ (Nat.card H : ℂ)) a := by
  classical
  let Hfin := (Set.toFinite (H : Set (Fin d → ZMod N))).toFinset
  have hfilter : (∑ x : Fin d → ZMod N, (H : Set (Fin d → ZMod N)).indicator
        (fun x ↦ ZMod.stdAddChar (dotProduct a x)) x) =
      ∑ x ∈ Hfin, ZMod.stdAddChar (dotProduct a x) := by
    simp_rw [Set.indicator_apply, SetLike.mem_coe, ← Finset.sum_filter]; congr 1; ext x; simp [Hfin]
  rw [hfilter, Set.indicator_apply, SetLike.mem_coe]
  split_ifs with ha
  · rw [Finset.sum_congr rfl fun x hx ↦ show ZMod.stdAddChar (dotProduct a x) = 1 by
      simp [ha x (by simpa [Hfin] using hx)], Finset.sum_const, nsmul_one,
      card_addSubgroup_toFinset]
  · rw [mem_dotOrtho_iff] at ha; push Not at ha; obtain ⟨h₀, hh₀, hne⟩ := ha
    have hbij : (∑ x ∈ Hfin, ZMod.stdAddChar (dotProduct a (x + h₀))) =
        ∑ y ∈ Hfin, ZMod.stdAddChar (dotProduct a y) := by
      refine Finset.sum_bij (fun x _ ↦ x + h₀) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
        (fun _ _ ↦ rfl)
      · intro x hx; simp only [Hfin, Set.Finite.mem_toFinset, SetLike.mem_coe] at hx ⊢
        exact H.add_mem hx hh₀
      · intro y hy; simp only [Hfin, Set.Finite.mem_toFinset, SetLike.mem_coe] at hy ⊢
        exact ⟨y - h₀, H.sub_mem hy hh₀, sub_add_cancel y h₀⟩
    have hshift : (∑ x ∈ Hfin, ZMod.stdAddChar (dotProduct a x)) =
        ZMod.stdAddChar (dotProduct a h₀) * ∑ x ∈ Hfin, ZMod.stdAddChar (dotProduct a x) := by
      conv_lhs => rw [← hbij]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
        rw [dotProduct_add, AddChar.map_add_eq_mul, mul_comm]
    have hzero : (1 - ZMod.stdAddChar (dotProduct a h₀)) *
        ∑ x ∈ Hfin, ZMod.stdAddChar (dotProduct a x) = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]; exact hshift
    exact (mul_eq_zero.mp hzero).resolve_left
      (sub_ne_zero.mpr (Ne.symm (mt stdAddChar_eq_one_iff.mp hne)))

private lemma prodDFT_modulatedCoset_apply {N d : ℕ} [NeZero N] {c : ℂ}
    {ξ y : Fin d → ZMod N} {H : AddSubgroup (Fin d → ZMod N)}
    [DecidablePred (· ∈ y +ᵥ (H : Set (Fin d → ZMod N)))] {f : (Fin d → ZMod N) → ℂ}
    (hf : ∀ x, f x = if x ∈ y +ᵥ (H : Set (Fin d → ZMod N)) then
      c * ZMod.stdAddChar (dotProduct ξ x) else 0) (m : Fin d → ZMod N) :
    prodDFT f m = (ξ +ᵥ (dotOrtho H : Set (Fin d → ZMod N))).indicator
      (fun m ↦ (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * c * (Nat.card H : ℂ) *
        ZMod.stdAddChar (dotProduct (ξ - m) y)) m := by
  classical
  rw [prodDFT_apply]
  have hreidx : (∑ x : Fin d → ZMod N, f x * ZMod.stdAddChar (-dotProduct m x)) =
      c * ZMod.stdAddChar (dotProduct (ξ - m) y) * ∑ x : Fin d → ZMod N,
        (H : Set (Fin d → ZMod N)).indicator
          (fun x ↦ ZMod.stdAddChar (dotProduct (ξ - m) x)) x := by
    rw [← Fintype.sum_equiv (Equiv.addLeft y)
      (fun x ↦ f (y + x) * ZMod.stdAddChar (-dotProduct m (y + x)))
      (fun x ↦ f x * ZMod.stdAddChar (-dotProduct m x)) (fun _ ↦ rfl), mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmem : y + x ∈ y +ᵥ (H : Set (Fin d → ZMod N)) ↔ x ∈ H := by
      rw [mem_leftAddCoset_iff, neg_add_cancel_left]; rfl
    rw [hf (y + x), Set.indicator_apply, SetLike.mem_coe]
    by_cases hx : x ∈ H
    · rw [ite_eq_left (hmem.mpr hx), ite_eq_left hx, mul_assoc, ← AddChar.map_add_eq_mul,
        show dotProduct ξ (y + x) + -dotProduct m (y + x) =
          dotProduct (ξ - m) y + dotProduct (ξ - m) x by
          simp only [dotProduct_add, sub_dotProduct]; abel, AddChar.map_add_eq_mul]; ring
    · rw [ite_eq_right (mt hmem.mp hx), ite_eq_right hx]; ring
  have hcoset : ξ - m ∈ dotOrtho H ↔ m ∈ ξ +ᵥ (dotOrtho H : Set (Fin d → ZMod N)) := by
    rw [mem_leftAddCoset_iff]; change ξ - m ∈ dotOrtho H ↔ -ξ + m ∈ dotOrtho H
    rw [← (dotOrtho H).neg_mem_iff, show -(ξ - m) = -ξ + m by abel]
  rw [hreidx, sum_subgroup_stdAddChar, Set.indicator_apply, Set.indicator_apply, SetLike.mem_coe]
  by_cases hm : m ∈ ξ +ᵥ (dotOrtho H : Set (Fin d → ZMod N))
  · rw [ite_eq_left (hcoset.mpr hm), ite_eq_left hm]; ring
  · rw [ite_eq_right (mt hcoset.mp hm), ite_eq_right hm]; ring

/-- Order-duality product formula $|H| \cdot |H^\perp| = N^d$ on `Fin d → ZMod N`. -/
theorem card_mul_card_dotOrtho {N d : ℕ} [NeZero N] (H : AddSubgroup (Fin d → ZMod N)) :
    Nat.card H * Nat.card (dotOrtho H) = N ^ d := by
  classical
  let f : (Fin d → ZMod N) → ℂ := fun x ↦ if x ∈ H then 1 else 0
  have hf (x : Fin d → ZMod N) :
      f x = if x ∈ (0 : Fin d → ZMod N) +ᵥ (H : Set (Fin d → ZMod N)) then
        (1 : ℂ) * ZMod.stdAddChar (dotProduct 0 x) else 0 := by simp [f, zero_vadd]
  have hdft (m : Fin d → ZMod N) : prodDFT f m = if m ∈ dotOrtho H then
      (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * (Nat.card H : ℂ) else 0 := by
    simpa [zero_vadd, Set.indicator_apply] using prodDFT_modulatedCoset_apply hf m
  have hrhs : (∑ x : Fin d → ZMod N, ‖f x‖ ^ 2) = (Nat.card H : ℝ) := by
    have hpt (x : Fin d → ZMod N) : ‖f x‖ ^ 2 = if x ∈ H then 1 else 0 := by
      simp only [f]; split_ifs <;> simp
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_one, ← card_addSubgroup_toFinset H]
    congr 2; ext x; simp
  have hlhs : (∑ m : Fin d → ZMod N, ‖prodDFT f m‖ ^ 2) =
      (Nat.card (dotOrtho H) : ℝ) * (((N : ℝ) ^ d)⁻¹ * (Nat.card H : ℝ) ^ 2) := by
    have hpt (m : Fin d → ZMod N) : ‖prodDFT f m‖ ^ 2 =
        if m ∈ dotOrtho H then ((N : ℝ) ^ d)⁻¹ * (Nat.card H : ℝ) ^ 2 else 0 := by
      rw [hdft m]; split_ifs
      · rw [norm_mul, Complex.norm_of_nonneg (prodDFTScale_pos N d).le, Complex.norm_natCast,
          mul_pow, sq ((N : ℝ) ^ (-(d : ℝ) / 2)), prodDFTScale_sq]
      · simp
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
    rw [← card_addSubgroup_toFinset (dotOrtho H)]; congr 2; ext m; simp
  have hpl := sum_norm_prodDFT_sq f; rw [hlhs, hrhs] at hpl
  have hH_pos : (0 : ℝ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  have hN_ne : (N : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have h1 : (Nat.card (dotOrtho H) : ℝ) * (((N : ℝ) ^ d)⁻¹ * (Nat.card H : ℝ) ^ 2) * (N : ℝ) ^ d =
      (Nat.card H : ℝ) * (N : ℝ) ^ d := congr_arg (· * (N : ℝ) ^ d) hpl
  rw [show (Nat.card (dotOrtho H) : ℝ) * (((N : ℝ) ^ d)⁻¹ * (Nat.card H : ℝ) ^ 2) * (N : ℝ) ^ d =
    ((N : ℝ) ^ d)⁻¹ * (N : ℝ) ^ d *
      ((Nat.card H : ℝ) * ((Nat.card H : ℝ) * (Nat.card (dotOrtho H) : ℝ))) by ring,
    inv_mul_cancel₀ hN_ne, one_mul] at h1
  exact_mod_cast mul_left_cancel₀ hH_pos.ne' h1

/-- Double-orthogonal involutivity $(H^\perp)^\perp = H$ on `Fin d → ZMod N`. -/
@[simp] theorem dotOrtho_dotOrtho {N d : ℕ} [NeZero N] (H : AddSubgroup (Fin d → ZMod N)) :
    dotOrtho (dotOrtho H) = H := by
  classical
  have hle : H ≤ dotOrtho (dotOrtho H) := fun h hh m hm ↦ (dotProduct_comm h m).trans (hm h hh)
  have h1 := card_mul_card_dotOrtho H; have h2 := card_mul_card_dotOrtho (dotOrtho H)
  have hpos : 0 < Nat.card (dotOrtho H) := Nat.card_pos
  have hfsub : (Set.toFinite (H : Set (Fin d → ZMod N))).toFinset ⊆
      (Set.toFinite (dotOrtho (dotOrtho H) : Set (Fin d → ZMod N))).toFinset := by
    intro x hx; simp only [Set.Finite.mem_toFinset, SetLike.mem_coe] at hx ⊢; exact hle hx
  have hfeq := Finset.eq_of_subset_of_card_le hfsub (by
    rw [card_addSubgroup_toFinset, card_addSubgroup_toFinset]; nlinarith)
  ext x; simpa using (Finset.ext_iff.mp hfeq x).symm

/-- Predicate asserting that $f$ is a nonzero modulated coset indicator
$c\,\chi(\xi \cdot x)\,\mathbf{1}_{y + H}(x)$. -/
def IsModulatedCosetIndicator {N d : ℕ} [NeZero N] (f : (Fin d → ZMod N) → ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∃ (ξ y : Fin d → ZMod N) (H : AddSubgroup (Fin d → ZMod N)),
    let _ : DecidablePred (· ∈ y +ᵥ (H : Set (Fin d → ZMod N))) := Classical.decPred _
    ∀ x, f x = if x ∈ y +ᵥ (H : Set (Fin d → ZMod N)) then
      c * ZMod.stdAddChar (dotProduct ξ x) else 0

/-- Definitional unfolding of `ZMod.IsModulatedCosetIndicator`. -/
lemma isModulatedCosetIndicator_def {N d : ℕ} [NeZero N] (f : (Fin d → ZMod N) → ℂ) :
    IsModulatedCosetIndicator f ↔
      ∃ c : ℂ, c ≠ 0 ∧ ∃ (ξ y : Fin d → ZMod N) (H : AddSubgroup (Fin d → ZMod N)),
        let _ : DecidablePred (· ∈ y +ᵥ (H : Set (Fin d → ZMod N))) := Classical.decPred _
        ∀ x, f x = if x ∈ y +ᵥ (H : Set (Fin d → ZMod N)) then
          c * ZMod.stdAddChar (dotProduct ξ x) else 0 := Iff.rfl

/-- Exact support set $y + H$ of a nonzero modulated coset indicator. -/
theorem coe_supportFinset_of_modulatedCoset {N d : ℕ} [NeZero N] {c : ℂ} (hc : c ≠ 0)
    {ξ y : Fin d → ZMod N} {H : AddSubgroup (Fin d → ZMod N)}
    [DecidablePred (· ∈ y +ᵥ (H : Set (Fin d → ZMod N)))] {f : (Fin d → ZMod N) → ℂ}
    (hf : ∀ x, f x = if x ∈ y +ᵥ (H : Set (Fin d → ZMod N)) then
      c * ZMod.stdAddChar (dotProduct ξ x) else 0) :
    (Function.supportFinset f : Set (Fin d → ZMod N)) = y +ᵥ (H : Set (Fin d → ZMod N)) := by
  ext x; rw [Finset.mem_coe, Function.mem_supportFinset_iff, hf x]
  split_ifs with hx
  · exact iff_of_true (mul_ne_zero hc (stdAddChar_ne_zero _)) hx
  · exact iff_of_false (not_not.mpr rfl) hx

/-- Support cardinality `Nat.card H` of a nonzero modulated coset indicator. -/
theorem card_supportFinset_of_modulatedCoset {N d : ℕ} [NeZero N] {c : ℂ} (hc : c ≠ 0)
    {ξ y : Fin d → ZMod N} {H : AddSubgroup (Fin d → ZMod N)}
    [DecidablePred (· ∈ y +ᵥ (H : Set (Fin d → ZMod N)))] {f : (Fin d → ZMod N) → ℂ}
    (hf : ∀ x, f x = if x ∈ y +ᵥ (H : Set (Fin d → ZMod N)) then
      c * ZMod.stdAddChar (dotProduct ξ x) else 0) :
    #(Function.supportFinset f) = Nat.card H := by
  rw [show Function.supportFinset f = (Set.toFinite (y +ᵥ (H : Set (Fin d → ZMod N)))).toFinset by
    rw [← Finset.coe_inj, coe_supportFinset_of_modulatedCoset hc hf, Set.Finite.coe_toFinset],
    card_coset_finset]

/-- Exact Fourier support set $\xi + H^\perp$ of a nonzero modulated coset indicator. -/
theorem coe_supportFinset_prodDFT_of_modulatedCoset {N d : ℕ} [NeZero N] {c : ℂ} (hc : c ≠ 0)
    {ξ y : Fin d → ZMod N} {H : AddSubgroup (Fin d → ZMod N)}
    [DecidablePred (· ∈ y +ᵥ (H : Set (Fin d → ZMod N)))] {f : (Fin d → ZMod N) → ℂ}
    (hf : ∀ x, f x = if x ∈ y +ᵥ (H : Set (Fin d → ZMod N)) then
      c * ZMod.stdAddChar (dotProduct ξ x) else 0) :
    (Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)) =
      ξ +ᵥ (dotOrtho H : Set (Fin d → ZMod N)) := by
  classical
  ext m; rw [Finset.mem_coe, Function.mem_supportFinset_iff, prodDFT_modulatedCoset_apply hf m,
    Set.indicator_apply]
  have hne : (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * c * (Nat.card H : ℂ) *
      ZMod.stdAddChar (dotProduct (ξ - m) y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (prodDFTScale_pos N d).ne') hc)
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (stdAddChar_ne_zero _)
  split_ifs with hm
  · exact iff_of_true hne hm
  · exact iff_of_false (not_not.mpr rfl) hm

/-- Fourier support cardinality `Nat.card (dotOrtho H)` of a nonzero modulated coset indicator. -/
theorem card_supportFinset_prodDFT_of_modulatedCoset {N d : ℕ} [NeZero N] {c : ℂ} (hc : c ≠ 0)
    {ξ y : Fin d → ZMod N} {H : AddSubgroup (Fin d → ZMod N)}
    [DecidablePred (· ∈ y +ᵥ (H : Set (Fin d → ZMod N)))] {f : (Fin d → ZMod N) → ℂ}
    (hf : ∀ x, f x = if x ∈ y +ᵥ (H : Set (Fin d → ZMod N)) then
      c * ZMod.stdAddChar (dotProduct ξ x) else 0) :
    #(Function.supportFinset (prodDFT f)) = Nat.card (dotOrtho H) := by
  rw [show Function.supportFinset (prodDFT f) =
      (Set.toFinite (ξ +ᵥ (dotOrtho H : Set (Fin d → ZMod N)))).toFinset by
    rw [← Finset.coe_inj, coe_supportFinset_prodDFT_of_modulatedCoset hc hf,
      Set.Finite.coe_toFinset], card_coset_finset]

/-- Every modulated coset indicator attains $|\mathrm{supp}(f)|\cdot |\mathrm{supp}(\widehat{f})| =
N^d$. -/
theorem card_supportFinset_mul_prodDFT_of_isModulatedCosetIndicator {N d : ℕ} [NeZero N]
    {f : (Fin d → ZMod N) → ℂ} (hf : IsModulatedCosetIndicator f) :
    #(Function.supportFinset f) * #(Function.supportFinset (prodDFT f)) = N ^ d := by
  obtain ⟨c, hc, ξ, y, H, hfx⟩ := hf
  let _ : DecidablePred (· ∈ y +ᵥ (H : Set (Fin d → ZMod N))) := Classical.decPred _
  rw [card_supportFinset_of_modulatedCoset hc hfx,
    card_supportFinset_prodDFT_of_modulatedCoset hc hfx, card_mul_card_dotOrtho]

/-- Every pure coset indicator $\mathbf{1}_{y + H}$ satisfies `ZMod.IsModulatedCosetIndicator`. -/
theorem isModulatedCosetIndicator_cosetIndicator {N d : ℕ} [NeZero N]
    (y : Fin d → ZMod N) (H : AddSubgroup (Fin d → ZMod N)) :
    IsModulatedCosetIndicator ((y +ᵥ (H : Set (Fin d → ZMod N))).indicator 1) := by
  refine ⟨1, one_ne_zero, 0, y, H, ?_⟩
  dsimp only; let _ : DecidablePred (· ∈ y +ᵥ (H : Set (Fin d → ZMod N))) := Classical.decPred _
  intro x; rw [Set.indicator_apply]; simp

private lemma cosetIndicator_eq_ite {N d : ℕ} [NeZero N] (y : Fin d → ZMod N)
    (H : AddSubgroup (Fin d → ZMod N)) [DecidablePred (· ∈ y +ᵥ (H : Set (Fin d → ZMod N)))]
    (x : Fin d → ZMod N) :
    ((y +ᵥ (H : Set (Fin d → ZMod N))).indicator (1 : (Fin d → ZMod N) → ℂ)) x =
      if x ∈ y +ᵥ (H : Set (Fin d → ZMod N)) then
        (1 : ℂ) * ZMod.stdAddChar (dotProduct 0 x) else 0 := by rw [Set.indicator_apply]; simp

/-- Exact support set $y + H$ of the pure coset indicator $\mathbf{1}_{y + H}$. -/
theorem coe_supportFinset_cosetIndicator {N d : ℕ} [NeZero N]
    (y : Fin d → ZMod N) (H : AddSubgroup (Fin d → ZMod N)) :
    (Function.supportFinset
      ((y +ᵥ (H : Set (Fin d → ZMod N))).indicator (1 : (Fin d → ZMod N) → ℂ)) :
        Set (Fin d → ZMod N)) = y +ᵥ (H : Set (Fin d → ZMod N)) := by
  classical
  exact coe_supportFinset_of_modulatedCoset one_ne_zero (cosetIndicator_eq_ite y H)

/-- Support cardinality `Nat.card H` of the pure coset indicator $\mathbf{1}_{y + H}$. -/
theorem card_supportFinset_cosetIndicator {N d : ℕ} [NeZero N]
    (y : Fin d → ZMod N) (H : AddSubgroup (Fin d → ZMod N)) :
    #(Function.supportFinset
      ((y +ᵥ (H : Set (Fin d → ZMod N))).indicator (1 : (Fin d → ZMod N) → ℂ))) = Nat.card H := by
  classical
  exact card_supportFinset_of_modulatedCoset one_ne_zero (cosetIndicator_eq_ite y H)

/-- For a pure coset indicator $f = \mathbf{1}_{y + H}$, the Fourier support is $H^\perp$. -/
theorem coe_supportFinset_prodDFT_cosetIndicator {N d : ℕ} [NeZero N]
    (y : Fin d → ZMod N) (H : AddSubgroup (Fin d → ZMod N)) :
    (Function.supportFinset
      (prodDFT ((y +ᵥ (H : Set (Fin d → ZMod N))).indicator 1)) : Set (Fin d → ZMod N)) =
      (dotOrtho H : Set (Fin d → ZMod N)) := by
  classical
  simpa [zero_vadd] using
    coe_supportFinset_prodDFT_of_modulatedCoset one_ne_zero (cosetIndicator_eq_ite y H)

/-- Fourier support cardinality `Nat.card (dotOrtho H)` of the pure coset indicator
$\mathbf{1}_{y + H}$. -/
theorem card_supportFinset_prodDFT_cosetIndicator {N d : ℕ} [NeZero N]
    (y : Fin d → ZMod N) (H : AddSubgroup (Fin d → ZMod N)) :
    #(Function.supportFinset (prodDFT ((y +ᵥ (H : Set (Fin d → ZMod N))).indicator 1))) =
      Nat.card (dotOrtho H) := by
  classical
  exact card_supportFinset_prodDFT_of_modulatedCoset one_ne_zero (cosetIndicator_eq_ite y H)

private lemma norm_sq_mul_pow_le_card_support_prodDFT {N d : ℕ} [NeZero N]
    (f : (Fin d → ZMod N) → ℂ) (x : Fin d → ZMod N) :
    (N : ℝ) ^ d * ‖f x‖ ^ 2 ≤
      #(Function.supportFinset (prodDFT f)) * ∑ y : Fin d → ZMod N, ‖f y‖ ^ 2 := by
  let Sf := Function.supportFinset (prodDFT f)
  have hinv : f x = (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      ∑ m ∈ Sf, prodDFT f m * ZMod.stdAddChar (dotProduct m x) := by
    rw [← sum_prodDFT_mul_stdAddChar f x]; congr 1
    exact (sum_supportFinset_eq_univ (prodDFT f) _ fun m hm ↦ by rw [hm, zero_mul]).symm
  have htri : ‖∑ m ∈ Sf, prodDFT f m * ZMod.stdAddChar (dotProduct m x)‖ ≤
      ∑ m ∈ Sf, ‖prodDFT f m‖ * 1 :=
    (norm_sum_le Sf _).trans (Finset.sum_le_sum fun m _ ↦ by simp)
  have hcs := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Sf (fun m ↦ ‖prodDFT f m‖) (fun _ ↦ (1 : ℝ)))
  rw [sum_supportFinset_eq_univ (prodDFT f) (fun m ↦ ‖prodDFT f m‖ ^ 2) fun m hm ↦ by
      rw [hm, norm_zero, zero_pow two_ne_zero],
    show (∑ _ ∈ Sf, (1 : ℝ) ^ 2) = (#Sf : ℝ) by simp, mul_comm, sum_norm_prodDFT_sq] at hcs
  have hN_pos : 0 < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))) d
  have hfx_sq : ‖f x‖ ^ 2 = ((N : ℝ) ^ d)⁻¹ *
      ‖∑ m ∈ Sf, prodDFT f m * ZMod.stdAddChar (dotProduct m x)‖ ^ 2 := by
    conv_lhs => rw [hinv]
    rw [norm_mul, Complex.norm_of_nonneg (prodDFTScale_pos N d).le, mul_pow,
      sq ((N : ℝ) ^ (-(d : ℝ) / 2)), prodDFTScale_sq]
  rwa [hfx_sq, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]

private lemma sum_support_norm_sq {α : Type*} [Fintype α] (f : α → ℂ) :
    (∑ x ∈ Function.supportFinset f, ‖f x‖ ^ 2) = ∑ x : α, ‖f x‖ ^ 2 :=
  sum_supportFinset_eq_univ f _ fun x hx ↦ by simp [hx]

/-- **Donoho–Stark uncertainty principle**:
$N^d \le |\mathrm{supp}(f)|\cdot |\mathrm{supp}(\widehat{f})|$
for every nonzero $f : (\mathbb{Z}/N\mathbb{Z})^d \to \mathbb{C}$. -/
theorem prodDFT_donoho_stark_uncertainty {N d : ℕ} [NeZero N] {f : (Fin d → ZMod N) → ℂ}
    (hf : f ≠ 0) :
    N ^ d ≤ #(Function.supportFinset f) * #(Function.supportFinset (prodDFT f)) := by
  obtain ⟨x₀, hx₀⟩ := Function.supportFinset_nonempty_iff.mpr hf
  have hS_pos : 0 < ∑ y : Fin d → ZMod N, ‖f y‖ ^ 2 := by
    rw [← sum_support_norm_sq f]; exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨x₀, hx₀, sq_pos_of_pos (norm_pos_iff.mpr (Function.mem_supportFinset_iff.mp hx₀))⟩
  have hsum_le : (N : ℝ) ^ d * ∑ y : Fin d → ZMod N, ‖f y‖ ^ 2 ≤
      (#(Function.supportFinset f) : ℝ) * #(Function.supportFinset (prodDFT f)) *
        ∑ y : Fin d → ZMod N, ‖f y‖ ^ 2 := by
    rw [← sum_support_norm_sq f, Finset.mul_sum]
    refine (Finset.sum_le_sum fun x _ ↦ norm_sq_mul_pow_le_card_support_prodDFT f x).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc, sum_support_norm_sq]
  exact_mod_cast le_of_mul_le_mul_right hsum_le hS_pos

private lemma norm_sq_eq_of_donoho_stark_eq {N d : ℕ} [NeZero N] {f : (Fin d → ZMod N) → ℂ}
    (heq : N ^ d = #(Function.supportFinset f) * #(Function.supportFinset (prodDFT f)))
    {x : Fin d → ZMod N} (hx : x ∈ Function.supportFinset f) :
    (N : ℝ) ^ d * ‖f x‖ ^ 2 =
      #(Function.supportFinset (prodDFT f)) * ∑ y : Fin d → ZMod N, ‖f y‖ ^ 2 := by
  have heqR : ((N : ℝ) ^ d) =
      (#(Function.supportFinset f) : ℝ) * #(Function.supportFinset (prodDFT f)) := by
    exact_mod_cast heq
  have hsum_eq : (∑ z ∈ Function.supportFinset f, (N : ℝ) ^ d * ‖f z‖ ^ 2) =
      ∑ _ ∈ Function.supportFinset f,
        (#(Function.supportFinset (prodDFT f)) : ℝ) * ∑ y : Fin d → ZMod N, ‖f y‖ ^ 2 := by
    rw [← mul_sum, sum_support_norm_sq, Finset.sum_const, nsmul_eq_mul, heqR, mul_assoc]
  exact (Finset.sum_eq_sum_iff_of_le
    (fun z _ ↦ norm_sq_mul_pow_le_card_support_prodDFT f z)).mp hsum_eq x hx

private lemma eq_one_of_norm_eq_one_of_norm_sum_eq_card {ι : Type*} {s : Finset ι} {w : ι → ℂ}
    (hnorm : ∀ i ∈ s, ‖w i‖ = 1) (hsum : ‖∑ i ∈ s, w i‖ = #s)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hw₀ : w i₀ = 1) : ∀ i ∈ s, w i = 1 := by
  have hcard_pos : 0 < #s := Finset.card_pos.mpr ⟨i₀, hi₀⟩
  have hcard_neR : (#s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hcard_neC : (#s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  let S : ℂ := ∑ i ∈ s, w i; let u : ℂ := S / (#s : ℂ)
  have hS_norm : ‖S‖ = (#s : ℝ) := hsum
  have hu_norm : ‖u‖ = 1 := by
    change ‖S / (#s : ℂ)‖ = 1; rw [norm_div, hS_norm, Complex.norm_natCast, div_self hcard_neR]
  have hpt (i : ι) (hi : i ∈ s) : ‖w i - u‖ ^ 2 = 2 - 2 * (w i * starRingEnd ℂ u).re := by
    have hw_sq : (w i).re * (w i).re + (w i).im * (w i).im = 1 := by
      have h := congr_arg (· ^ 2) (hnorm i hi)
      rwa [Complex.sq_norm, Complex.normSq_apply, one_pow] at h
    have hu_sq : u.re * u.re + u.im * u.im = 1 := by
      have h := congr_arg (· ^ 2) hu_norm
      rwa [Complex.sq_norm, Complex.normSq_apply, one_pow] at h
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linarith
  have hS_conj : (S * starRingEnd ℂ u).re = (#s : ℝ) := by
    have hmul : S * starRingEnd ℂ u = (#s : ℂ) := by
      change S * starRingEnd ℂ (S / (#s : ℂ)) = (#s : ℂ)
      rw [map_div₀, map_natCast, mul_div_assoc', Complex.mul_conj', hS_norm, Complex.ofReal_natCast,
        sq, mul_div_cancel_right₀ _ hcard_neC]
    rw [hmul, Complex.natCast_re]
  have hzero : ∑ i ∈ s, ‖w i - u‖ ^ 2 = 0 := by
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, show ∑ i ∈ s, (w i * starRingEnd ℂ u).re = (S * starRingEnd ℂ u).re by
        simp only [S, Finset.sum_mul, Complex.re_sum], hS_conj]; ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hzero
  have hu_eq : u = 1 :=
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hall i₀ hi₀)))).symm.trans hw₀
  exact fun i hi ↦ (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hall i hi)))).trans hu_eq

private lemma extremizer_eq_one_on_support {N d : ℕ} [NeZero N] {g : (Fin d → ZMod N) → ℂ}
    (hg0 : g 0 = 1) (hdft0 : prodDFT g 0 ≠ 0)
    (heq : N ^ d = #(Function.supportFinset g) * #(Function.supportFinset (prodDFT g))) :
    ∀ x ∈ Function.supportFinset g, g x = 1 := by
  let Eg := Function.supportFinset g
  have h0_mem : (0 : Fin d → ZMod N) ∈ Eg :=
    Function.mem_supportFinset_iff.mpr (hg0 ▸ one_ne_zero)
  have hN_pos : 0 < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))) d
  have hnorm_g (x : Fin d → ZMod N) (hx : x ∈ Eg) : ‖g x‖ = 1 := by
    have hx_eq := norm_sq_eq_of_donoho_stark_eq heq hx
    have h0_eq := norm_sq_eq_of_donoho_stark_eq heq h0_mem
    rw [hg0, norm_one, one_pow, mul_one] at h0_eq
    have hsq : ‖g x‖ ^ 2 = 1 := mul_left_cancel₀ hN_pos.ne' (by rw [hx_eq, ← h0_eq, mul_one])
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (g x)])
  have hsum_norm_sq : (∑ y : Fin d → ZMod N, ‖g y‖ ^ 2) = (#Eg : ℝ) := by
    rw [← sum_support_norm_sq g, Finset.sum_congr rfl fun x hx ↦ by rw [hnorm_g x hx, one_pow],
      Finset.sum_const, nsmul_one]
  have hcard_ddft : #(Function.supportFinset (prodDFT (prodDFT g))) = #Eg := by
    rw [show prodDFT (prodDFT g) = g ∘ Equiv.neg (Fin d → ZMod N) from funext (prodDFT_prodDFT g),
      Function.card_supportFinset_comp_equiv]
  have hdft0_eq := norm_sq_eq_of_donoho_stark_eq
    (by rw [hcard_ddft, mul_comm]; exact heq) (Function.mem_supportFinset_iff.mpr hdft0)
  rw [hcard_ddft, sum_norm_prodDFT_sq, hsum_norm_sq] at hdft0_eq
  have hdft0_val : prodDFT g 0 = (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * ∑ x ∈ Eg, g x := by
    rw [prodDFT_apply]; congr 1
    simp_rw [zero_dotProduct, neg_zero, AddChar.map_zero_eq_one, mul_one]
    exact (sum_supportFinset_eq_univ g g fun _ hx ↦ hx).symm
  have h1 : (N : ℝ) ^ d * ‖prodDFT g 0‖ ^ 2 = ‖∑ x ∈ Eg, g x‖ ^ 2 := by
    rw [hdft0_val, norm_mul, Complex.norm_of_nonneg (prodDFTScale_pos N d).le, mul_pow,
      sq ((N : ℝ) ^ (-(d : ℝ) / 2)), prodDFTScale_sq, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne',
      one_mul]
  have hsum_norm : ‖∑ x ∈ Eg, g x‖ = #Eg :=
    (sq_eq_sq₀ (norm_nonneg (∑ x ∈ Eg, g x)) (Nat.cast_nonneg #Eg)).mp (by linarith)
  exact eq_one_of_norm_eq_one_of_norm_sum_eq_card hnorm_g hsum_norm h0_mem hg0

private lemma exists_subgroup_of_normalized_extremizer {N d : ℕ} [NeZero N]
    {g : (Fin d → ZMod N) → ℂ} (hg0 : g 0 = 1) (hdft_g0 : prodDFT g 0 ≠ 0)
    (heq_g : N ^ d = #(Function.supportFinset g) * #(Function.supportFinset (prodDFT g))) :
    ∃ H : AddSubgroup (Fin d → ZMod N), ∀ x, (x ∈ H → g x = 1) ∧ (x ∉ H → g x = 0) := by
  classical
  let s : ℂ := (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
  have hg_one := extremizer_eq_one_on_support hg0 hdft_g0 heq_g
  let gtilde : (Fin d → ZMod N) → ℂ := (prodDFT g 0)⁻¹ • prodDFT g
  have hdft_gtilde0 : prodDFT gtilde 0 ≠ 0 := by
    rw [prodDFT_smul, Pi.smul_apply, smul_eq_mul, prodDFT_prodDFT, neg_zero, hg0, mul_one]
    exact inv_ne_zero hdft_g0
  have heq_gtilde : N ^ d =
      #(Function.supportFinset gtilde) * #(Function.supportFinset (prodDFT gtilde)) := by
    rw [Function.supportFinset_smul_of_ne_zero (inv_ne_zero hdft_g0) (prodDFT g), prodDFT_smul,
      Function.supportFinset_smul_of_ne_zero (inv_ne_zero hdft_g0),
      show prodDFT (prodDFT g) = g ∘ Equiv.neg (Fin d → ZMod N) from funext (prodDFT_prodDFT g),
      Function.card_supportFinset_comp_equiv, mul_comm]
    exact heq_g
  have hgtilde_one :=
    extremizer_eq_one_on_support (inv_mul_cancel₀ hdft_g0) hdft_gtilde0 heq_gtilde
  have hdft_g_const (m : Fin d → ZMod N) (hm : m ∈ Function.supportFinset (prodDFT g)) :
      prodDFT g m = prodDFT g 0 := by
    have hm' : m ∈ Function.supportFinset gtilde := by
      rwa [Function.supportFinset_smul_of_ne_zero (inv_ne_zero hdft_g0)]
    exact ((inv_mul_eq_one₀ hdft_g0).mp (hgtilde_one m hm')).symm
  have hdft_g0_val : prodDFT g 0 = s * #(Function.supportFinset g) := by
    rw [prodDFT_apply]; congr 1
    simp_rw [zero_dotProduct, neg_zero, AddChar.map_zero_eq_one, mul_one]
    rw [← sum_supportFinset_eq_univ g g fun _ hx ↦ hx,
      Finset.sum_congr rfl hg_one, Finset.sum_const, nsmul_one]
  have hortho : ∀ x ∈ Function.supportFinset g,
      ∀ m ∈ Function.supportFinset (prodDFT g), dotProduct m x = 0 := by
    intro x hx
    have hinv : s * (∑ m, prodDFT g m * ZMod.stdAddChar (dotProduct m x)) = g x :=
      sum_prodDFT_mul_stdAddChar g x
    rw [hg_one x hx, ← sum_supportFinset_eq_univ (prodDFT g) _ fun m hm ↦ by rw [hm, zero_mul],
      Finset.sum_congr rfl fun m hm ↦ by rw [hdft_g_const m hm], ← Finset.mul_sum,
      hdft_g0_val] at hinv
    have hEg_ne : (#(Function.supportFinset g) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨x, hx⟩).ne'
    have heqC : (N : ℂ) ^ d =
        (#(Function.supportFinset g) : ℂ) * #(Function.supportFinset (prodDFT g)) := by
      exact_mod_cast heq_g
    have hmul : s * (s * #(Function.supportFinset g) *
          ∑ m ∈ Function.supportFinset (prodDFT g), ZMod.stdAddChar (dotProduct m x)) *
        (N : ℂ) ^ d = 1 * (N : ℂ) ^ d := congr_arg (· * (N : ℂ) ^ d) hinv
    rw [show s * (s * #(Function.supportFinset g) *
          ∑ m ∈ Function.supportFinset (prodDFT g), ZMod.stdAddChar (dotProduct m x)) *
        (N : ℂ) ^ d = ((s * s) * (N ^ d : ℂ)) * ((#(Function.supportFinset g) : ℂ) *
          ∑ m ∈ Function.supportFinset (prodDFT g), ZMod.stdAddChar (dotProduct m x)) by ring,
      prodDFTScale_mul_self_complex, one_mul, one_mul, heqC] at hmul
    have hchar_one := eq_one_of_norm_eq_one_of_norm_sum_eq_card
      (s := Function.supportFinset (prodDFT g)) (w := fun m ↦ ZMod.stdAddChar (dotProduct m x))
      (fun m _ ↦ AddChar.norm_apply _ _)
      (by rw [mul_left_cancel₀ hEg_ne hmul, Complex.norm_natCast])
      (Function.mem_supportFinset_iff.mpr hdft_g0) (by simp)
    exact fun m hm ↦ stdAddChar_eq_one_iff.mp (hchar_one m hm)
  let K : AddSubgroup (Fin d → ZMod N) :=
    { carrier := {m | ∀ x ∈ Function.supportFinset g, dotProduct m x = 0}
      zero_mem' := fun _ _ ↦ zero_dotProduct _
      add_mem' := fun ha hb x hx ↦ by rw [add_dotProduct, ha x hx, hb x hx, add_zero]
      neg_mem' := fun ha x hx ↦ by rw [neg_dotProduct, ha x hx, neg_zero] }
  let H : AddSubgroup (Fin d → ZMod N) := dotOrtho K
  have hS_sub : Function.supportFinset (prodDFT g) ⊆
      (Set.toFinite (K : Set (Fin d → ZMod N))).toFinset := by
    intro m hm; rw [Set.Finite.mem_toFinset]; exact fun x hx ↦ hortho x hx m hm
  have hE_sub : Function.supportFinset g ⊆
      (Set.toFinite (H : Set (Fin d → ZMod N))).toFinset := by
    intro x hx; rw [Set.Finite.mem_toFinset, SetLike.mem_coe, mem_dotOrtho_iff]
    exact fun m hm ↦ (dotProduct_comm x m).trans (hm x hx)
  have hcard_K : #(Function.supportFinset (prodDFT g)) ≤ Nat.card K :=
    (Finset.card_le_card hS_sub).trans_eq (card_addSubgroup_toFinset K)
  have hcard_H : #(Function.supportFinset g) ≤ Nat.card H :=
    (Finset.card_le_card hE_sub).trans_eq (card_addSubgroup_toFinset H)
  have hprod_KH := card_mul_card_dotOrtho K
  have hS_pos : 0 < #(Function.supportFinset (prodDFT g)) :=
    Finset.card_pos.mpr ⟨0, Function.mem_supportFinset_iff.mpr hdft_g0⟩
  have hEg_eq : Function.supportFinset g = (Set.toFinite (H : Set (Fin d → ZMod N))).toFinset :=
    Finset.eq_of_subset_of_card_le hE_sub (by rw [card_addSubgroup_toFinset]; nlinarith)
  refine ⟨H, fun x ↦ ⟨fun hxH ↦ hg_one x ?_,
      fun hxH ↦ not_not.mp (mt Function.mem_supportFinset_iff.mpr ?_)⟩⟩
  · rw [hEg_eq, Set.Finite.mem_toFinset]; exact hxH
  · intro hx; apply hxH; rw [hEg_eq, Set.Finite.mem_toFinset] at hx; exact hx

/-- **Matolcsi–Szűcs equality characterization** for Donoho–Stark uncertainty on
`Fin d → ZMod N`: $N^d = |\mathrm{supp}(f)|\cdot |\mathrm{supp}(\widehat{f})|$ iff $f$ is a
modulated coset indicator. -/
theorem donoho_stark_eq_iff {N d : ℕ} [NeZero N] {f : (Fin d → ZMod N) → ℂ} (hf : f ≠ 0) :
    N ^ d = #(Function.supportFinset f) * #(Function.supportFinset (prodDFT f)) ↔
      IsModulatedCosetIndicator f := by
  classical
  refine ⟨fun heq ↦ ?_, fun hmod ↦
    (card_supportFinset_mul_prodDFT_of_isModulatedCosetIndicator hmod).symm⟩
  obtain ⟨y₀, hy₀⟩ := Function.supportFinset_nonempty_iff.mpr hf
  have hfy₀ : f y₀ ≠ 0 := Function.mem_supportFinset_iff.mp hy₀
  obtain ⟨ξ₀, hξ₀⟩ := Function.supportFinset_nonempty_iff.mpr (prodDFT_ne_zero_iff.mpr hf)
  have hdfξ₀ : prodDFT f ξ₀ ≠ 0 := Function.mem_supportFinset_iff.mp hξ₀
  let g : (Fin d → ZMod N) → ℂ := fun x ↦
    (f y₀)⁻¹ * ZMod.stdAddChar (-dotProduct ξ₀ x) * f (x + y₀)
  have hg0 : g 0 = 1 := by simp [g, inv_mul_cancel₀ hfy₀]
  have hdft_g (m : Fin d → ZMod N) :
      prodDFT g m = (f y₀)⁻¹ * ZMod.stdAddChar (dotProduct (ξ₀ + m) y₀) * prodDFT f (m + ξ₀) := by
    rw [prodDFT_apply, prodDFT_apply]
    have hsum : (∑ x : Fin d → ZMod N, g x * ZMod.stdAddChar (-dotProduct m x)) =
        (f y₀)⁻¹ * ZMod.stdAddChar (dotProduct (ξ₀ + m) y₀) *
          ∑ u : Fin d → ZMod N, f u * ZMod.stdAddChar (-dotProduct (m + ξ₀) u) := by
      rw [← Fintype.sum_equiv (Equiv.subRight y₀)
        (fun u ↦ g (u - y₀) * ZMod.stdAddChar (-dotProduct m (u - y₀)))
        (fun x ↦ g x * ZMod.stdAddChar (-dotProduct m x)) (fun _ ↦ rfl), mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [g, sub_add_cancel]
      rw [show (f y₀)⁻¹ * ZMod.stdAddChar (-dotProduct ξ₀ (u - y₀)) * f u *
            ZMod.stdAddChar (-dotProduct m (u - y₀)) =
          (f y₀)⁻¹ * f u * (ZMod.stdAddChar (-dotProduct ξ₀ (u - y₀)) *
            ZMod.stdAddChar (-dotProduct m (u - y₀))) by ring,
        ← AddChar.map_add_eq_mul, show -dotProduct ξ₀ (u - y₀) + -dotProduct m (u - y₀) =
          dotProduct (ξ₀ + m) y₀ + -dotProduct (m + ξ₀) u by
          simp only [dotProduct_sub, add_dotProduct]; abel, AddChar.map_add_eq_mul]; ring
    rw [hsum]; ring
  have heq_g : N ^ d = #(Function.supportFinset g) * #(Function.supportFinset (prodDFT g)) := by
    rw [show Function.supportFinset g = Function.supportFinset (f ∘ Equiv.addRight y₀) by
      ext x; simp only [Function.mem_supportFinset_iff, Function.comp_apply, Equiv.coe_addRight, g]
      exact mul_ne_zero_iff_left (mul_ne_zero (inv_ne_zero hfy₀) (stdAddChar_ne_zero _)),
      show Function.supportFinset (prodDFT g) =
        Function.supportFinset ((prodDFT f) ∘ Equiv.addRight ξ₀) by
      ext m; simp only [Function.mem_supportFinset_iff, Function.comp_apply, Equiv.coe_addRight,
        hdft_g m]
      exact mul_ne_zero_iff_left (mul_ne_zero (inv_ne_zero hfy₀) (stdAddChar_ne_zero _)),
      Function.card_supportFinset_comp_equiv, Function.card_supportFinset_comp_equiv]
    exact heq
  have hdft_g0 : prodDFT g 0 ≠ 0 := by
    rw [hdft_g 0, zero_add]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hfy₀) (stdAddChar_ne_zero _)) hdfξ₀
  obtain ⟨H, hg_ind⟩ := exists_subgroup_of_normalized_extremizer hg0 hdft_g0 heq_g
  refine ⟨f y₀ * ZMod.stdAddChar (-dotProduct ξ₀ y₀),
    mul_ne_zero hfy₀ (stdAddChar_ne_zero _), ξ₀, y₀, H, ?_⟩
  dsimp only; let _ : DecidablePred (· ∈ y₀ +ᵥ (H : Set (Fin d → ZMod N))) := Classical.decPred _
  intro z
  have hz_mem : z ∈ y₀ +ᵥ (H : Set (Fin d → ZMod N)) ↔ z - y₀ ∈ H := by
    rw [mem_leftAddCoset_iff, show -y₀ + z = z - y₀ by abel]; rfl
  have hnz : (f y₀)⁻¹ * ZMod.stdAddChar (-dotProduct ξ₀ (z - y₀)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hfy₀) (stdAddChar_ne_zero _)
  by_cases hz : z ∈ y₀ +ᵥ (H : Set (Fin d → ZMod N))
  · rw [ite_eq_left hz]
    have hgz1 : (f y₀)⁻¹ * ZMod.stdAddChar (-dotProduct ξ₀ (z - y₀)) * f z = 1 := by
      simpa only [g, sub_add_cancel] using (hg_ind (z - y₀)).1 (hz_mem.mp hz)
    have hmul : f y₀ * ZMod.stdAddChar (dotProduct ξ₀ (z - y₀)) *
        ((f y₀)⁻¹ * ZMod.stdAddChar (-dotProduct ξ₀ (z - y₀)) * f z) =
        f y₀ * ZMod.stdAddChar (dotProduct ξ₀ (z - y₀)) * 1 :=
      congr_arg (fun w ↦ f y₀ * ZMod.stdAddChar (dotProduct ξ₀ (z - y₀)) * w) hgz1
    have hlhs : f y₀ * ZMod.stdAddChar (dotProduct ξ₀ (z - y₀)) *
        ((f y₀)⁻¹ * ZMod.stdAddChar (-dotProduct ξ₀ (z - y₀)) * f z) = f z := by
      rw [show f y₀ * ZMod.stdAddChar (dotProduct ξ₀ (z - y₀)) *
          ((f y₀)⁻¹ * ZMod.stdAddChar (-dotProduct ξ₀ (z - y₀)) * f z) =
        (f y₀ * (f y₀)⁻¹) * (ZMod.stdAddChar (dotProduct ξ₀ (z - y₀)) *
          ZMod.stdAddChar (-dotProduct ξ₀ (z - y₀))) * f z by ring,
        mul_inv_cancel₀ hfy₀, ← AddChar.map_add_eq_mul, add_neg_cancel,
        AddChar.map_zero_eq_one, one_mul, one_mul]
    have hrhs : f y₀ * ZMod.stdAddChar (dotProduct ξ₀ (z - y₀)) * 1 =
        f y₀ * ZMod.stdAddChar (-dotProduct ξ₀ y₀) * ZMod.stdAddChar (dotProduct ξ₀ z) := by
      rw [mul_one, dotProduct_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
    exact hlhs.symm.trans (hmul.trans hrhs)
  · rw [ite_eq_right hz]
    have hgz0 : (f y₀)⁻¹ * ZMod.stdAddChar (-dotProduct ξ₀ (z - y₀)) * f z = 0 := by
      simpa only [g, sub_add_cancel] using (hg_ind (z - y₀)).2 (mt hz_mem.mpr hz)
    exact (mul_eq_zero.mp hgz0).resolve_left hnz
end DonohoStark

/-! ### Cube Subgroup $H_k$, Dual Phase Subgroup $L_k$, and $U^3$ Fourier Self-Duality -/
section CubeSelfDuality
/-- Additive homomorphism $(x, h) \mapsto (\omega \mapsto x + \omega \cdot h)$ parametrizing
$k$-dimensional cubes in `Fin d → ZMod N`. -/
def cubeParamHom (N d k : ℕ) :
    ((Fin d → ZMod N) × (Fin k → Fin d → ZMod N)) →+ ((Fin k → Bool) → Fin d → ZMod N) where
  toFun p ω := p.1 + AddCommGroup.cubeShift ω p.2
  map_zero' := funext fun _ ↦ by simp
  map_add' p q := funext fun ω ↦ by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, AddCommGroup.cubeShift_def]
    rw [show (∑ i : Fin k, if ω i then p.2 i + q.2 i else 0) =
        (∑ i : Fin k, if ω i then p.2 i else 0) + ∑ i : Fin k, if ω i then q.2 i else 0 by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> abel]
    abel

/-- Definitional unfolding of `ZMod.cubeParamHom`. -/
lemma cubeParamHom_def (N d k : ℕ) (p : (Fin d → ZMod N) × (Fin k → Fin d → ZMod N)) :
    cubeParamHom N d k p = fun ω ↦ p.1 + AddCommGroup.cubeShift ω p.2 := rfl

@[simp, grind =] lemma cubeParamHom_apply (N d k : ℕ)
    (p : (Fin d → ZMod N) × (Fin k → Fin d → ZMod N)) (ω : Fin k → Bool) :
    cubeParamHom N d k p ω = p.1 + AddCommGroup.cubeShift ω p.2 := rfl

/-- Injectivity of the hypercube parametrization `ZMod.cubeParamHom`. -/
theorem cubeParamHom_injective (N d k : ℕ) : Function.Injective (cubeParamHom N d k) := by
  rw [injective_iff_map_eq_zero]; intro p hp
  have h0 : p.1 = 0 := by simpa using congr_fun hp (fun _ ↦ false)
  have hh : p.2 = 0 := funext fun i ↦ by
    have hi := congr_fun hp (fun j ↦ decide (j = i))
    simpa only [cubeParamHom_apply, h0, zero_add, AddCommGroup.cubeShift_def, Pi.zero_apply,
      decide_eq_true_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hi
  exact Prod.ext h0 hh

/-- Primal cube subgroup $H_k = \mathrm{range}(\mathrm{cubeParamHom})$. -/
def cubeSubgroup (N d k : ℕ) : AddSubgroup ((Fin k → Bool) → Fin d → ZMod N) :=
  (cubeParamHom N d k).range

/-- Definitional unfolding of `ZMod.cubeSubgroup`. -/
lemma cubeSubgroup_def (N d k : ℕ) : cubeSubgroup N d k = (cubeParamHom N d k).range := rfl

@[simp, grind =] lemma mem_cubeSubgroup_iff {N d k : ℕ} {ξ : (Fin k → Bool) → Fin d → ZMod N} :
    ξ ∈ cubeSubgroup N d k ↔
      ∃ p : (Fin d → ZMod N) × (Fin k → Fin d → ZMod N), cubeParamHom N d k p = ξ := Iff.rfl

/-- Order of the primal cube subgroup $H_k$: $|H_k| = N^{d(k+1)}$. -/
theorem card_cubeSubgroup {N d k : ℕ} [NeZero N] :
    Nat.card (cubeSubgroup N d k) = N ^ (d * (k + 1)) := by
  have heq := Nat.card_congr (Equiv.ofInjective (cubeParamHom N d k) (cubeParamHom_injective N d k))
  change Nat.card (Set.range (cubeParamHom N d k)) = N ^ (d * (k + 1))
  rw [← heq]; simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, ← pow_mul, ← pow_add]; ring_nf

/-- Dual phase subgroup $L_k \le ((\mathbb{Z}/N\mathbb{Z})^d)^{\{0,1\}^k}$ cut out by the $k + 1$
signed hypercube balance equations. -/
def dualCubeSubgroup (N d k : ℕ) : AddSubgroup ((Fin k → Bool) → Fin d → ZMod N) where
  carrier := {ξ |
    (∑ ω : Fin k → Bool, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • ξ ω = 0) ∧
    ∀ i : Fin k,
      (∑ ω : Fin k → Bool with ω i = true, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • ξ ω = 0)}
  zero_mem' := ⟨by simp, fun _ ↦ by simp⟩
  add_mem' ha hb := ⟨by
      simp_rw [Pi.add_apply, smul_add]; rw [Finset.sum_add_distrib, ha.1, hb.1, add_zero],
    fun i ↦ by
      simp_rw [Pi.add_apply, smul_add]; rw [Finset.sum_add_distrib, ha.2 i, hb.2 i, add_zero]⟩
  neg_mem' ha := ⟨by
      simp_rw [Pi.neg_apply, smul_neg]; rw [Finset.sum_neg_distrib, ha.1, neg_zero],
    fun i ↦ by
      simp_rw [Pi.neg_apply, smul_neg]; rw [Finset.sum_neg_distrib, ha.2 i, neg_zero]⟩

/-- Definitional carrier formula for `ZMod.dualCubeSubgroup`. -/
lemma dualCubeSubgroup_def (N d k : ℕ) :
    (dualCubeSubgroup N d k : Set ((Fin k → Bool) → Fin d → ZMod N)) =
      {ξ | (∑ ω : Fin k → Bool, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • ξ ω = 0) ∧
        ∀ i : Fin k, (∑ ω : Fin k → Bool with ω i = true,
          (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • ξ ω = 0)} := rfl

@[simp, grind =] lemma mem_dualCubeSubgroup_iff {N d k : ℕ} {ξ : (Fin k → Bool) → Fin d → ZMod N} :
    ξ ∈ dualCubeSubgroup N d k ↔
      (∑ ω : Fin k → Bool, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • ξ ω = 0) ∧
      ∀ i : Fin k,
        (∑ ω : Fin k → Bool with ω i = true, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • ξ ω = 0) :=
  Iff.rfl

private lemma zsmul_dotProduct_left {N d : ℕ} (c : ℤ) (u v : Fin d → ZMod N) :
    c • dotProduct u v = dotProduct (c • u) v := by
  simp only [dotProduct, Finset.smul_sum, Pi.smul_apply, zsmul_eq_mul, mul_assoc]

private lemma sum_signed_dotProduct_cubeParam {N d k : ℕ}
    (ξ : (Fin k → Bool) → Fin d → ZMod N) (x : Fin d → ZMod N) (h : Fin k → Fin d → ZMod N) :
    (∑ ω : Fin k → Bool, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω •
        dotProduct (ξ ω) (x + AddCommGroup.cubeShift ω h)) =
      dotProduct (∑ ω : Fin k → Bool, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • ξ ω) x +
        ∑ i : Fin k, dotProduct (∑ ω : Fin k → Bool with ω i = true,
          (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • ξ ω) (h i) := by
  have hterm (ω : Fin k → Bool) :
      (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • dotProduct (ξ ω) (x + AddCommGroup.cubeShift ω h) =
        dotProduct ((-1 : ℤ) ^ AddCommGroup.cubeWeight ω • ξ ω) x + ∑ i : Fin k,
          if ω i = true then
            dotProduct ((-1 : ℤ) ^ AddCommGroup.cubeWeight ω • ξ ω) (h i) else 0 := by
    rw [zsmul_dotProduct_left, dotProduct_add, AddCommGroup.cubeShift_def, dotProduct_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  simp_rw [hterm]; rw [Finset.sum_add_distrib, ← sum_dotProduct, Finset.sum_comm]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_filter, ← sum_dotProduct]

private lemma stdAddChar_sum {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι) (f : ι → ZMod N) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih, Finset.prod_insert ha]

private lemma sum_cubeParam_stdAddChar {N d k : ℕ} [NeZero N]
    (ξ : (Fin k → Bool) → Fin d → ZMod N) [Decidable (ξ ∈ dualCubeSubgroup N d k)] :
    (∑ x : Fin d → ZMod N, ∑ h : (Fin k → Fin d → ZMod N),
        ZMod.stdAddChar (∑ ω : Fin k → Bool, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω •
          dotProduct (ξ ω) (x + AddCommGroup.cubeShift ω h))) =
      if ξ ∈ dualCubeSubgroup N d k then (N : ℂ) ^ (d * (k + 1)) else 0 := by
  simp_rw [sum_signed_dotProduct_cubeParam, AddChar.map_add_eq_mul, stdAddChar_sum,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_stdAddChar_dotProduct]
  rw [← Fintype.prod_sum (fun (i : Fin k) (u : Fin d → ZMod N) ↦
    ZMod.stdAddChar (dotProduct (∑ ω with ω i = true, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • ξ ω)
      u))]
  simp_rw [sum_stdAddChar_dotProduct]
  by_cases h0 : (∑ ω : Fin k → Bool, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • ξ ω) = 0
  · by_cases hall : ∀ i : Fin k,
        (∑ ω : Fin k → Bool with ω i = true, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • ξ ω) = 0
    · rw [ite_eq_left (mem_dualCubeSubgroup_iff.mpr ⟨h0, hall⟩), ite_eq_left h0]
      have hp (i : Fin k) : (if (∑ ω : Fin k → Bool with ω i = true,
          (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • ξ ω) = 0 then (N ^ d : ℂ) else 0) =
          (N ^ d : ℂ) := ite_eq_left (hall i)
      simp_rw [hp, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
      ring_nf
    · rw [ite_eq_right (fun hmem ↦ hall (mem_dualCubeSubgroup_iff.mp hmem).2)]
      push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀), mul_zero]
  · rw [ite_eq_right (fun hmem ↦ h0 (mem_dualCubeSubgroup_iff.mp hmem).1),
      ite_eq_right h0, zero_mul]

private lemma add_one_le_two_pow {k : ℕ} (hk : 1 ≤ k) : k + 1 ≤ 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => decide
  | succ m ih =>
    calc m + 1 + 1 + 1 ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := Nat.add_le_add ih Nat.one_le_two_pow
      _ = 2 ^ (m + 1 + 1) := by ring

/-- Order of the dual phase subgroup $L_k$ for $k \ge 1$: $|L_k| = N^{d(2^k - (k+1))}$. -/
theorem card_dualCubeSubgroup {N d k : ℕ} [NeZero N] (hk : 1 ≤ k) :
    Nat.card (dualCubeSubgroup N d k) = N ^ (d * (2 ^ k - (k + 1))) := by
  classical
  have h1 : (∑ ξ : (Fin k → Bool) → Fin d → ZMod N, ∑ x : Fin d → ZMod N,
      ∑ h : (Fin k → Fin d → ZMod N), ZMod.stdAddChar (∑ ω : Fin k → Bool,
        (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • dotProduct (ξ ω) (x + AddCommGroup.cubeShift ω h))) =
      (Nat.card (dualCubeSubgroup N d k) : ℂ) * (N : ℂ) ^ (d * (k + 1)) := by
    simp_rw [sum_cubeParam_stdAddChar]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1; rw [show #(Finset.univ.filter (fun ξ ↦ ξ ∈ dualCubeSubgroup N d k)) =
      Nat.card (dualCubeSubgroup N d k) by rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]]
  have h2 : (∑ ξ : (Fin k → Bool) → Fin d → ZMod N, ∑ x : Fin d → ZMod N,
      ∑ h : (Fin k → Fin d → ZMod N), ZMod.stdAddChar (∑ ω : Fin k → Bool,
        (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • dotProduct (ξ ω) (x + AddCommGroup.cubeShift ω h))) =
      (N : ℂ) ^ (d * 2 ^ k) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ((Fin k → Bool) → Fin d → ZMod N)))]
    have hinner (x : Fin d → ZMod N) (h : Fin k → Fin d → ZMod N) :
        (∑ ξ : (Fin k → Bool) → Fin d → ZMod N, ZMod.stdAddChar (∑ ω : Fin k → Bool,
          (-1 : ℤ) ^ AddCommGroup.cubeWeight ω •
            dotProduct (ξ ω) (x + AddCommGroup.cubeShift ω h))) =
          if (x, h) = 0 then (N : ℂ) ^ (d * 2 ^ k) else 0 := by
      rw [show (∑ ξ : (Fin k → Bool) → Fin d → ZMod N, ZMod.stdAddChar (∑ ω : Fin k → Bool,
            (-1 : ℤ) ^ AddCommGroup.cubeWeight ω •
              dotProduct (ξ ω) (x + AddCommGroup.cubeShift ω h))) =
          ∏ ω : Fin k → Bool, ∑ u : Fin d → ZMod N, ZMod.stdAddChar (dotProduct
            ((-1 : ℤ) ^ AddCommGroup.cubeWeight ω • (x + AddCommGroup.cubeShift ω h)) u) by
        rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        rw [stdAddChar_sum]; exact Finset.prod_congr rfl fun ω _ ↦ by
          rw [dotProduct_comm (ξ ω), zsmul_dotProduct_left]]
      simp_rw [sum_stdAddChar_dotProduct]
      have hsign (ω : Fin k → Bool) :
          (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • (x + AddCommGroup.cubeShift ω h) = 0 ↔
            x + AddCommGroup.cubeShift ω h = 0 := by
        refine ⟨fun hs ↦ ?_, fun hs ↦ by rw [hs, smul_zero]⟩
        have hs2 := congr_arg (fun v ↦ (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • v) hs
        rwa [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, smul_zero] at hs2
      by_cases hxh : (x, h) = (0 : (Fin d → ZMod N) × (Fin k → Fin d → ZMod N))
      · rw [ite_eq_left hxh]
        have hp0 (ω : Fin k → Bool) : (if (-1 : ℤ) ^ AddCommGroup.cubeWeight ω •
            (x + AddCommGroup.cubeShift ω h) = 0 then (N ^ d : ℂ) else 0) = (N ^ d : ℂ) := by
          rcases Prod.mk.inj hxh with ⟨rfl, rfl⟩; exact ite_eq_left ((hsign ω).mpr (by simp))
        simp_rw [hp0, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, ← pow_mul]
      · rw [ite_eq_right hxh]
        have hex : ∃ ω : Fin k → Bool, x + AddCommGroup.cubeShift ω h ≠ 0 := by
          by_contra! hall
          exact hxh (cubeParamHom_injective N d k ((funext hall).trans (map_zero _).symm))
        obtain ⟨ω₀, hω₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ ω₀) (ite_eq_right (mt (hsign ω₀).mp hω₀))
    simp_rw [hinner]; rw [← Finset.sum_product', Finset.univ_product_univ]
    exact (Finset.sum_ite_eq' Finset.univ (0 : (Fin d → ZMod N) × (Fin k → Fin d → ZMod N))
      (fun _ ↦ (N : ℂ) ^ (d * 2 ^ k))).trans (ite_eq_left (Finset.mem_univ _))
  have heqNat : Nat.card (dualCubeSubgroup N d k) * N ^ (d * (k + 1)) =
      N ^ (d * (2 ^ k - (k + 1))) * N ^ (d * (k + 1)) := by
    have hC : ((Nat.card (dualCubeSubgroup N d k) * N ^ (d * (k + 1)) : ℕ) : ℂ) =
        ((N ^ (d * 2 ^ k) : ℕ) : ℂ) := by push_cast; exact h1.symm.trans h2
    rw [Nat.cast_inj.mp hC, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel (add_one_le_two_pow hk)]
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne N))) heqNat

/-- **Fourier expansion of $\|g\|_{U^k}^{2^k}$** over the dual phase subgroup $L_k$ ($k \ge 1$). -/
theorem gowersNorm_pow_two_pow_eq_sum_dualCubeSubgroup {N d k : ℕ} [NeZero N] (hk : 1 ≤ k)
    (g : (Fin d → ZMod N) → ℂ) :
    ((AddCommGroup.gowersNorm k g) ^ (2 ^ k) : ℂ) =
      (((N : ℂ) ^ (d * 2 ^ (k - 1)))⁻¹) *
        ∑ ξ ∈ (Set.toFinite
          (dualCubeSubgroup N d k : Set ((Fin k → Bool) → Fin d → ZMod N))).toFinset,
          ∏ ω : Fin k → Bool,
            AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) (prodDFT g (ξ ω)) := by
  classical
  rw [← Complex.ofReal_pow, AddCommGroup.gowersNorm_pow_two_pow hk g,
    AddCommGroup.ofReal_gowersBoxDiag_re hk g, AddCommGroup.gowersBoxDiag_def,
    AddCommGroup.gowersBoxInner_def]
  have hscale_pow : ((((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) ^ (2 ^ k) =
      (((N : ℂ) ^ (d * 2 ^ (k - 1)))⁻¹) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hsq : ((((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) ^ 2 = ((N : ℂ) ^ d)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by simpa [sq] using prodDFTScale_mul_self_complex N d)
    rw [Nat.add_sub_cancel, show 2 ^ (m + 1) = 2 * 2 ^ m by ring, pow_mul, hsq, inv_pow, ← pow_mul]
  have hvertex (x : Fin d → ZMod N) (h : Fin k → Fin d → ZMod N) :
      (∏ ω : Fin k → Bool, AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
          (g (x + AddCommGroup.cubeShift ω h))) =
        (((N : ℂ) ^ (d * 2 ^ (k - 1)))⁻¹) * ∑ ξ : (Fin k → Bool) → Fin d → ZMod N,
          (∏ ω : Fin k → Bool,
            AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) (prodDFT g (ξ ω))) *
          ZMod.stdAddChar (∑ ω : Fin k → Bool, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω •
            dotProduct (ξ ω) (x + AddCommGroup.cubeShift ω h)) := by
    rw [Finset.prod_congr rfl fun ω _ ↦ parityConj_apply_eq_sum_prodDFT
      (AddCommGroup.cubeWeight ω) g (x + AddCommGroup.cubeShift ω h),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, hscale_pow, Fintype.prod_sum]
    congr 1; exact Finset.sum_congr rfl fun ξ _ ↦ by rw [Finset.prod_mul_distrib, stdAddChar_sum]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul]
  simp_rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul]
  rw [← Finset.mul_sum, ← mul_assoc, show ((Fintype.card (Fin d → ZMod N) : ℂ)⁻¹ *
      (Fintype.card (Fin k → Fin d → ZMod N) : ℂ)⁻¹) = (((N : ℂ) ^ (d * (k + 1)))⁻¹) by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, ← mul_inv,
      ← pow_mul, ← pow_add]; congr 2; ring]
  simp_rw [hvertex, ← Finset.mul_sum]
  rw [← mul_assoc, mul_comm (((N : ℂ) ^ (d * (k + 1)))⁻¹), mul_assoc]; congr 1
  simp_rw [Finset.sum_comm (t := (Finset.univ : Finset ((Fin k → Bool) → Fin d → ZMod N)))]
  rw [Finset.mul_sum]
  have hterm (ξ : (Fin k → Bool) → Fin d → ZMod N) :
      (((N : ℂ) ^ (d * (k + 1)))⁻¹) * ∑ x : Fin d → ZMod N, ∑ h : (Fin k → Fin d → ZMod N),
          (∏ ω : Fin k → Bool,
            AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) (prodDFT g (ξ ω))) *
          ZMod.stdAddChar (∑ ω : Fin k → Bool, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω •
            dotProduct (ξ ω) (x + AddCommGroup.cubeShift ω h)) =
        if ξ ∈ dualCubeSubgroup N d k then ∏ ω : Fin k → Bool,
          AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) (prodDFT g (ξ ω)) else 0 := by
    simp_rw [← Finset.mul_sum]; rw [sum_cubeParam_stdAddChar]
    have hN_ne : (N : ℂ) ^ (d * (k + 1)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N))
    split_ifs
    · rw [← mul_assoc, mul_comm (((N : ℂ) ^ (d * (k + 1)))⁻¹), mul_assoc,
        inv_mul_cancel₀ hN_ne, mul_one]
    · simp
  rw [Finset.sum_congr rfl fun ξ _ ↦ hterm ξ, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ξ; rw [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe]
  exact ⟨And.right, fun h ↦ ⟨Finset.mem_univ ξ, h⟩⟩

private def boolPairEquivFinTwo : (Bool × Bool) ≃ (Fin 2 → Bool) where
  toFun p i := if i = 0 then p.1 else p.2
  invFun ω := (ω 0, ω 1)
  left_inv p := by cases p; simp
  right_inv ω := funext fun i ↦ by fin_cases i <;> simp

private lemma mem_dualCubeSubgroup_two_iff {N d : ℕ} {ξ : (Fin 2 → Bool) → Fin d → ZMod N} :
    ξ ∈ dualCubeSubgroup N d 2 ↔ ∀ ω, ξ ω = ξ (fun _ ↦ false) := by
  let v (a b : Bool) : Fin 2 → Bool := boolPairEquivFinTwo (a, b)
  have hv00 : v false false = fun _ ↦ false := funext fun i ↦ by fin_cases i <;> rfl
  have hw : AddCommGroup.cubeWeight (v false false) = 0 ∧
      AddCommGroup.cubeWeight (v false true) = 1 ∧ AddCommGroup.cubeWeight (v true false) = 1 ∧
      AddCommGroup.cubeWeight (v true true) = 2 := by decide
  have hsum_all (F : (Fin 2 → Bool) → Fin d → ZMod N) : (∑ ω : Fin 2 → Bool, F ω) =
      F (v false false) + F (v false true) + F (v true false) + F (v true true) := by
    rw [← Fintype.sum_equiv boolPairEquivFinTwo (fun p ↦ F (v p.1 p.2)) F (fun _ ↦ rfl),
      Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; abel
  rw [mem_dualCubeSubgroup_iff]; refine ⟨fun ⟨htot, hi⟩ ω ↦ ?_, fun hconst ↦ ?_⟩
  · have h0 := hi 0; have h1 := hi 1
    rw [Finset.sum_filter] at h0 h1; rw [hsum_all] at htot h0 h1
    have hv_val : ∀ a b : Bool, (v a b) 0 = a ∧ (v a b) 1 = b := by decide
    simp only [hv_val, Bool.false_eq_true, ↓reduceIte, hw, pow_zero, pow_one, sq, mul_neg,
      mul_one, neg_neg, one_smul, neg_one_smul] at htot h0 h1
    have eq10 : ξ (v true false) = ξ (v true true) := (eq_of_sub_eq_zero
      (show ξ (v true true) - ξ (v true false) = 0 by
        rw [sub_eq_add_neg]; abel_nf at h0 ⊢; exact h0)).symm
    have eq01 : ξ (v false true) = ξ (v true true) := (eq_of_sub_eq_zero
      (show ξ (v true true) - ξ (v false true) = 0 by
        rw [sub_eq_add_neg]; abel_nf at h1 ⊢; exact h1)).symm
    have eq00 : ξ (v false false) = ξ (v true true) := by
      rw [eq10, eq01] at htot; exact eq_of_sub_eq_zero
        (show ξ (v false false) - ξ (v true true) = 0 by
          rw [sub_eq_add_neg]; abel_nf at htot ⊢; exact htot)
    rw [← boolPairEquivFinTwo.apply_symm_apply ω, ← hv00, eq00]
    change ξ (v (ω 0) (ω 1)) = ξ (v true true)
    cases ω 0 <;> cases ω 1 <;> first | exact eq00 | exact eq01 | exact eq10 | rfl
  · simp_rw [hconst]
    have hc_tot : (∑ ω : Fin 2 → Bool, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω) = 0 := by decide
    have hc_i (i : Fin 2) :
        (∑ ω : Fin 2 → Bool with ω i = true, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω) = 0 := by
      fin_cases i <;> decide
    exact ⟨by rw [← Finset.sum_smul, hc_tot, zero_smul],
      fun i ↦ by rw [← Finset.sum_smul, hc_i i, zero_smul]⟩

/-- **Exact $U^2$ fourth-moment identity** $\|\widehat{f}\|_{U^2}^4 = N^{-2d} \sum_x \|f(x)\|^4$. -/
theorem gowersNorm_two_prodDFT_pow_four {N d : ℕ} [NeZero N] (f : (Fin d → ZMod N) → ℂ) :
    (AddCommGroup.gowersNorm 2 (prodDFT f)) ^ 4 =
      ((N : ℝ) ^ (2 * d))⁻¹ * ∑ x : Fin d → ZMod N, ‖f x‖ ^ 4 := by
  classical
  refine Complex.ofReal_inj.mp ?_
  rw [Complex.ofReal_pow, show (4 : ℕ) = 2 ^ 2 by rfl,
    gowersNorm_pow_two_pow_eq_sum_dualCubeSubgroup (by decide : 1 ≤ 2) (prodDFT f),
    show d * 2 ^ (2 - 1) = 2 * d by ring]
  have hbij : (∑ ξ ∈ (Set.toFinite
          (dualCubeSubgroup N d 2 : Set ((Fin 2 → Bool) → Fin d → ZMod N))).toFinset,
        ∏ ω : Fin 2 → Bool,
          AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) (prodDFT (prodDFT f) (ξ ω))) =
      ∑ y : Fin d → ZMod N, ∏ ω : Fin 2 → Bool,
        AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) (f (-y)) := by
    refine (Finset.sum_bij (fun (y : Fin d → ZMod N) _ ↦ (fun _ : Fin 2 → Bool ↦ y)) ?_
      (fun _ _ _ _ h ↦ congr_fun h (fun _ ↦ false)) ?_ ?_).symm
    · intro y _; rw [Set.Finite.mem_toFinset, SetLike.mem_coe, mem_dualCubeSubgroup_two_iff]
      exact fun _ ↦ rfl
    · intro ξ hξ; rw [Set.Finite.mem_toFinset, SetLike.mem_coe, mem_dualCubeSubgroup_two_iff] at hξ
      exact ⟨ξ (fun _ ↦ false), Finset.mem_univ _, (funext hξ).symm⟩
    · intro y _; exact Finset.prod_congr rfl fun ω _ ↦ by rw [prodDFT_prodDFT]
  have hprod4 (z : ℂ) :
      (∏ ω : Fin 2 → Bool, AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) z) =
        ((‖z‖ ^ 4 : ℝ) : ℂ) := by
    rw [← Fintype.prod_equiv boolPairEquivFinTwo
      (fun p ↦ AddCommGroup.parityConj (AddCommGroup.cubeWeight (boolPairEquivFinTwo p)) z)
      (fun ω ↦ AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) z) (fun _ ↦ rfl),
      Fintype.prod_prod_type]; simp only [Fintype.prod_bool]
    rw [show AddCommGroup.cubeWeight (boolPairEquivFinTwo (false, false)) = 0 by decide,
      show AddCommGroup.cubeWeight (boolPairEquivFinTwo (false, true)) = 1 by decide,
      show AddCommGroup.cubeWeight (boolPairEquivFinTwo (true, false)) = 1 by decide,
      show AddCommGroup.cubeWeight (boolPairEquivFinTwo (true, true)) = 2 by decide,
      AddCommGroup.parityConj_zero, AddCommGroup.parityConj_one,
      AddCommGroup.parityConj_of_even (by decide),
      show (z * starRingEnd ℂ z) * (starRingEnd ℂ z * z) = (z * starRingEnd ℂ z) ^ 2 by ring,
      Complex.mul_conj']; push_cast; ring
  rw [hbij]; simp_rw [hprod4]
  rw [Fintype.sum_equiv (Equiv.neg (Fin d → ZMod N))
    (fun y ↦ ((‖f (-y)‖ ^ 4 : ℝ) : ℂ)) (fun x ↦ ((‖f x‖ ^ 4 : ℝ) : ℂ)) (fun _ ↦ rfl)]
  push_cast; rfl

private lemma cubeSubgroup_three_le_dualCubeSubgroup (N d : ℕ) :
    cubeSubgroup N d 3 ≤ dualCubeSubgroup N d 3 := by
  rintro ξ ⟨⟨x, h⟩, rfl⟩; rw [mem_dualCubeSubgroup_iff]
  have hexp (s : Finset (Fin 3 → Bool)) :
      (∑ ω ∈ s, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • cubeParamHom N d 3 (x, h) ω) =
        (∑ ω ∈ s, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω) • x + ∑ j : Fin 3,
          (∑ ω ∈ s, if ω j = true then (-1 : ℤ) ^ AddCommGroup.cubeWeight ω else 0) • h j := by
    have hpt (ω : Fin 3 → Bool) :
        (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • cubeParamHom N d 3 (x, h) ω =
          (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • x + ∑ j : Fin 3,
            (if ω j = true then (-1 : ℤ) ^ AddCommGroup.cubeWeight ω else 0) • h j := by
      rw [cubeParamHom_apply, smul_add, AddCommGroup.cubeShift_def, Finset.smul_sum]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    simp_rw [hpt]; rw [Finset.sum_add_distrib, Finset.sum_smul, Finset.sum_comm]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_smul).symm
  have hc0 : (∑ ω : Fin 3 → Bool, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω) = 0 := by decide
  have hc0_j (j : Fin 3) :
      (∑ ω : Fin 3 → Bool, if ω j = true then (-1 : ℤ) ^ AddCommGroup.cubeWeight ω else 0) =
        0 := by fin_cases j <;> decide
  have hci (i : Fin 3) :
      (∑ ω : Fin 3 → Bool with ω i = true, (-1 : ℤ) ^ AddCommGroup.cubeWeight ω) = 0 := by
    fin_cases i <;> decide
  have hci_j (i j : Fin 3) : (∑ ω : Fin 3 → Bool with ω i = true,
      if ω j = true then (-1 : ℤ) ^ AddCommGroup.cubeWeight ω else 0) = 0 := by
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [hexp, hc0, zero_smul, zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hc0_j j, zero_smul]
  · rw [hexp, hci i, zero_smul, zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hci_j i j, zero_smul]

/-- **Structural self-duality at $k = 3$**: $H_3 = L_3$ on `Fin d → ZMod N`. -/
theorem cubeSubgroup_eq_dualCubeSubgroup_three {N d : ℕ} [NeZero N] :
    cubeSubgroup N d 3 = dualCubeSubgroup N d 3 := by
  classical
  let T := (Fin 3 → Bool) → Fin d → ZMod N
  have hle := cubeSubgroup_three_le_dualCubeSubgroup N d
  have hsub : (Set.toFinite (cubeSubgroup N d 3 : Set T)).toFinset ⊆
      (Set.toFinite (dualCubeSubgroup N d 3 : Set T)).toFinset := by
    intro ξ hξ; rw [Set.Finite.mem_toFinset] at hξ ⊢; exact hle hξ
  have hfeq := Finset.eq_of_subset_of_card_le hsub (by
    rw [card_addSubgroup_toFinset, card_addSubgroup_toFinset, card_cubeSubgroup,
      card_dualCubeSubgroup (by decide : 1 ≤ 3)]
    exact le_refl _)
  ext ξ; have hξ := Finset.ext_iff.mp hfeq ξ
  rwa [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, SetLike.mem_coe, SetLike.mem_coe] at hξ

private lemma two_mul_add_one_eq_two_pow_iff {k : ℕ} (hk : 1 ≤ k) :
    2 * (k + 1) = 2 ^ k ↔ k = 3 := by
  refine ⟨fun h ↦ ?_, fun hk3 ↦ by subst hk3; rfl⟩
  by_cases hk4 : k < 4
  · interval_cases k <;> omega
  · push Not at hk4; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk4
    have hlt : 2 * (m + 4 + 1) < 2 ^ (m + 4) := by
      clear hk hk4 h; induction m with
      | zero => decide
      | succ m ih =>
        have hpos : 2 < 2 ^ (m + 4) := lt_of_lt_of_le (by decide : 2 < 2 ^ 4)
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 4 m))
        calc 2 * (m + 1 + 4 + 1) = 2 * (m + 4 + 1) + 2 := by ring
          _ < 2 ^ (m + 4) + 2 ^ (m + 4) := Nat.add_lt_add ih hpos
          _ = 2 ^ (m + 1 + 4) := by ring
    omega

/-- Among all degrees $k \ge 1$ on `Fin d → ZMod N` ($N \ge 2$, $d \ge 1$),
$H_k = L_k \iff k = 3$. -/
theorem cubeSubgroup_eq_dualCubeSubgroup_iff {N d k : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hd : 1 ≤ d) (hk : 1 ≤ k) : cubeSubgroup N d k = dualCubeSubgroup N d k ↔ k = 3 := by
  refine ⟨fun heq ↦ ?_, fun hk3 ↦ hk3 ▸ cubeSubgroup_eq_dualCubeSubgroup_three⟩
  have hcard := congr_arg (fun H : AddSubgroup ((Fin k → Bool) → Fin d → ZMod N) ↦ Nat.card H) heq
  rw [card_cubeSubgroup, card_dualCubeSubgroup hk] at hcard
  have hsub := Nat.eq_of_mul_eq_mul_left hd (Nat.pow_right_injective hN hcard)
  have hle := add_one_le_two_pow hk
  exact (two_mul_add_one_eq_two_pow_iff hk).mp (by omega)

/-- **Exact eighth-moment $U^3$ self-duality**: $\|\widehat{f}\|_{U^3}^8 = \|f\|_{U^3}^8$. -/
theorem gowersNorm_three_prodDFT_pow_eight {N d : ℕ} [NeZero N]
    (f : (Fin d → ZMod N) → ℂ) :
    (AddCommGroup.gowersNorm 3 (prodDFT f)) ^ 8 = (AddCommGroup.gowersNorm 3 f) ^ 8 := by
  classical
  let T := (Fin 3 → Bool) → Fin d → ZMod N
  refine Complex.ofReal_inj.mp ?_
  rw [Complex.ofReal_pow, show (8 : ℕ) = 2 ^ 3 by rfl,
    gowersNorm_pow_two_pow_eq_sum_dualCubeSubgroup (by decide : 1 ≤ 3) (prodDFT f),
    show (3 - 1 : ℕ) = 2 by rfl, show (2 ^ 2 : ℕ) = 4 by rfl,
    ← cubeSubgroup_eq_dualCubeSubgroup_three]
  have hneg : (∑ ξ ∈ (Set.toFinite (cubeSubgroup N d 3 : Set T)).toFinset,
        ∏ ω : Fin 3 → Bool,
          AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) (prodDFT (prodDFT f) (ξ ω))) =
      ∑ ξ ∈ (Set.toFinite (cubeSubgroup N d 3 : Set T)).toFinset,
        ∏ ω : Fin 3 → Bool, AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) (f (ξ ω)) := by
    refine Finset.sum_bij (fun ξ _ ↦ -ξ) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_ ?_
    · intro ξ hξ; rw [Set.Finite.mem_toFinset] at hξ ⊢; exact (cubeSubgroup N d 3).neg_mem hξ
    · intro η hη; rw [Set.Finite.mem_toFinset] at hη
      exact ⟨-η, (Set.Finite.mem_toFinset _).mpr ((cubeSubgroup N d 3).neg_mem hη), neg_neg η⟩
    · intro ξ _; exact Finset.prod_congr rfl fun ω _ ↦
        congr_arg (AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)) (prodDFT_prodDFT f (ξ ω))
  have hparam : (∑ ξ ∈ (Set.toFinite (cubeSubgroup N d 3 : Set T)).toFinset,
        ∏ ω : Fin 3 → Bool, AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) (f (ξ ω))) =
      ∑ x : Fin d → ZMod N, ∑ h : (Fin 3 → Fin d → ZMod N), ∏ ω : Fin 3 → Bool,
        AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
          (f (x + AddCommGroup.cubeShift ω h)) := by
    rw [← Finset.sum_product', Finset.univ_product_univ]
    refine (Finset.sum_bij
      (fun (p : (Fin d → ZMod N) × (Fin 3 → Fin d → ZMod N)) _ ↦ cubeParamHom N d 3 p) ?_
      (fun _ _ _ _ h ↦ cubeParamHom_injective N d 3 h) ?_ (fun _ _ ↦ rfl)).symm
    · intro p _; rw [Set.Finite.mem_toFinset, SetLike.mem_coe, mem_cubeSubgroup_iff]
      exact ⟨p, rfl⟩
    · intro ξ hξ; rw [Set.Finite.mem_toFinset, SetLike.mem_coe, mem_cubeSubgroup_iff] at hξ
      obtain ⟨p, rfl⟩ := hξ; exact ⟨p, Finset.mem_univ p, rfl⟩
  rw [hneg, hparam]
  have hrhs : ((AddCommGroup.gowersNorm 3 f) ^ 8 : ℂ) = (((N : ℂ) ^ (d * 4))⁻¹) *
      ∑ x : Fin d → ZMod N, ∑ h : (Fin 3 → Fin d → ZMod N), ∏ ω : Fin 3 → Bool,
        AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
          (f (x + AddCommGroup.cubeShift ω h)) := by
    have hpow := AddCommGroup.gowersNorm_pow_two_pow (by decide : 1 ≤ 3) f; norm_num at hpow
    rw [← Complex.ofReal_pow, hpow, AddCommGroup.ofReal_gowersBoxDiag_re (by decide : 1 ≤ 3) f,
      AddCommGroup.gowersBoxDiag_def, AddCommGroup.gowersBoxInner_def,
      Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul]
    simp_rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul]
    rw [← Finset.mul_sum, ← mul_assoc]; congr 1
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, ← mul_inv,
      ← pow_mul, ← pow_add]; congr 2; ring
  rw [← hrhs, Complex.ofReal_pow]; rfl

/-- **Exact $U^3$ Fourier self-duality**:
$\|\widehat{f}\|_{U^3} = \|f\|_{U^3}$ on `Fin d → ZMod N`. -/
@[simp, grind =] theorem gowersNorm_three_prodDFT {N d : ℕ} [NeZero N]
    (f : (Fin d → ZMod N) → ℂ) :
    AddCommGroup.gowersNorm 3 (prodDFT f) = AddCommGroup.gowersNorm 3 f := by
  have h8 : ((AddCommGroup.gowersNorm 3 (prodDFT f)) ^ 8) ^ (((8 : ℕ) : ℝ)⁻¹) =
      ((AddCommGroup.gowersNorm 3 f) ^ 8) ^ (((8 : ℕ) : ℝ)⁻¹) :=
    congr_arg (fun r : ℝ ↦ r ^ (((8 : ℕ) : ℝ)⁻¹)) (gowersNorm_three_prodDFT_pow_eight f)
  rwa [Real.pow_rpow_inv_natCast (AddCommGroup.gowersNorm_nonneg (by decide) _) (by decide),
    Real.pow_rpow_inv_natCast (AddCommGroup.gowersNorm_nonneg (by decide) _) (by decide)] at h8

/-- Failure of $U^k$ Fourier self-duality for every $k \ne 3$ ($k \ge 1$, $N \ge 2$, $d \ge 1$),
witnessed by `Pi.single 0 1`. -/
theorem exists_gowersNorm_prodDFT_ne {N d k : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 1 ≤ d)
    (hk : 1 ≤ k) (hk3 : k ≠ 3) :
    ∃ f : (Fin d → ZMod N) → ℂ,
      AddCommGroup.gowersNorm k (prodDFT f) ≠ AddCommGroup.gowersNorm k f := by
  let f : (Fin d → ZMod N) → ℂ := Pi.single 0 1
  refine ⟨f, fun heq ↦ hk3 ?_⟩
  have hdft_f : prodDFT f = (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • (1 : (Fin d → ZMod N) → ℂ) := by
    ext m; simp only [prodDFT_apply, f, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [Fintype.sum_eq_single (0 : Fin d → ZMod N)]
    · simp
    · intro x hx; rw [Pi.single_eq_of_ne hx, zero_mul]
  have hnorm_dft : (AddCommGroup.gowersNorm k (prodDFT f)) ^ (2 ^ k) =
      (((N : ℝ) ^ (d * 2 ^ (k - 1)))⁻¹) := by
    rw [hdft_f, AddCommGroup.gowersNorm_smul hk, AddCommGroup.gowersNorm_one_const, mul_one,
      Complex.norm_of_nonneg (prodDFTScale_pos N d).le]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, show 2 ^ (m + 1) = 2 * 2 ^ m by ring, pow_mul, sq, prodDFTScale_sq,
      inv_pow, ← pow_mul]
  have hnorm_f : (AddCommGroup.gowersNorm k f) ^ (2 ^ k) = (((N : ℝ) ^ (d * (k + 1)))⁻¹) := by
    refine Complex.ofReal_inj.mp ?_
    rw [AddCommGroup.gowersNorm_pow_two_pow hk f, AddCommGroup.ofReal_gowersBoxDiag_re hk f,
      AddCommGroup.gowersBoxDiag_def, AddCommGroup.gowersBoxInner_def,
      Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul]
    simp_rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul]
    rw [← Finset.mul_sum, ← mul_assoc, ← Finset.sum_product', Finset.univ_product_univ]
    have hsum1 : (∑ p : (Fin d → ZMod N) × (Fin k → Fin d → ZMod N), ∏ ω : Fin k → Bool,
        AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
          (f (p.1 + AddCommGroup.cubeShift ω p.2))) = 1 := by
      rw [Fintype.sum_eq_single (0 : (Fin d → ZMod N) × (Fin k → Fin d → ZMod N))]
      · exact Finset.prod_eq_one fun _ _ ↦ by simp [f]
      · intro p hp
        have hex : ∃ ω : Fin k → Bool, p.1 + AddCommGroup.cubeShift ω p.2 ≠ 0 := by
          by_contra! hall
          exact hp (cubeParamHom_injective N d k ((funext hall).trans (map_zero _).symm))
        obtain ⟨ω₀, hω₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ ω₀) (by simp [f, Pi.single_eq_of_ne hω₀])
    rw [hsum1, mul_one]; push_cast
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, ← mul_inv,
      ← pow_mul, ← pow_add]; congr 1; ring
  have hpow_eq : (AddCommGroup.gowersNorm k (prodDFT f)) ^ (2 ^ k) =
      (AddCommGroup.gowersNorm k f) ^ (2 ^ k) := congr_arg (· ^ (2 ^ k)) heq
  rw [hnorm_dft, hnorm_f, inv_inj] at hpow_eq
  have hnat : N ^ (d * 2 ^ (k - 1)) = N ^ (d * (k + 1)) := by exact_mod_cast hpow_eq
  have hd_cancel := Nat.eq_of_mul_eq_mul_left hd (Nat.pow_right_injective hN hnat)
  have hmul2 : 2 * (k + 1) = 2 ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel] at hd_cancel; rw [← hd_cancel]; ring
  exact (two_mul_add_one_eq_two_pow_iff hk).mp hmul2
end CubeSelfDuality
end ZMod
