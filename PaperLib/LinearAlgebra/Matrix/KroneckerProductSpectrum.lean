module

public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Matrix.PosDef

/-!
# Kronecker Product Spectra, Matrix Energy Multiplicativity, and Bipartite Block Scaling

This module develops the spectral theory of real Hermitian Kronecker products, multiplicativity of
characteristic-polynomial and Hermitian matrix energy, preservation of integral spectra under
Kronecker products, polynomial Schur characteristic identities for symmetric bipartite block
matrices `fromBlocks 0 B Bᵀ 0`, and rank-one constant-matrix Kronecker scaling of bipartite block
spectra and energies under standard Lean axioms on top of
`PaperLib.LinearAlgebra.Matrix.Kronecker`, `PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker`,
and `PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy`:

1. **Tensor coordinate vector helpers**: zero characterization (`Matrix.kroneckerVec_eq_zero_iff`,
   `Matrix.kroneckerVec_ne_zero`) and eigenvector product identity
   `Matrix.kronecker_mulVec_kroneckerVec_of_mulVec_eq_smul` for `PaperLib.Matrix.kroneckerVec`
   (imported from `PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker`).
2. **Spectrum, root multiset, energy, integrality, and spectral cancellation of real Hermitian
   Kronecker products**: unitary diagonalization of `A ⊗ₖ B` for real Hermitian `A` and `B`,
   explicit characteristic polynomial and root multiset formulas
   (`Matrix.IsHermitian.charpoly_kronecker_eq_prod`, `Matrix.IsHermitian.roots_charpoly_kronecker`),
   multiplicativity of `Matrix.charpolyEnergy` and `Matrix.IsHermitian.energy`, closure of
   `Matrix.HasIntegralSpectrum`, and characteristic-polynomial cancellation
   (`Matrix.IsHermitian.charpoly_eq_of_charpoly_kronecker_eq`).
3. **Symmetric bipartite block matrices and polynomial Schur identities**:
   `Matrix.bipartiteBlock B := fromBlocks 0 B Bᵀ 0`, polynomial Schur characteristic identities
   `X ^ |m| * (bipartiteBlock B).charpoly = ((B * Bᵀ).charpoly.comp (X ^ 2)) * X ^ |n|` and
   `X ^ |n| * (B * Bᵀ).charpoly = X ^ |m| * (Bᵀ * B).charpoly` over any commutative ring, rank
   doubling `(bipartiteBlock B).rank = 2 * B.rank` over any field, and zero-root multiplicity over
   `ℝ`.
4. **Rank-one constant-matrix Kronecker scaling of bipartite block spectra and energy**:
   `Matrix.constMatrix α β c`, rank-one characterization `(constMatrix α β c).rank = 1`, exact
   scaling of nonzero roots and full root multisets of `bipartiteBlock (constMatrix α β c₀ ⊗ₖ B)`
   by `c₀ * √(|α| * |β|)`, and unconditional nonnegatively scaled bipartite `charpolyEnergy`.

## Main declarations

- **Tensor coordinate vector helpers**: `Matrix.kronecker_mulVec_kroneckerVec_of_mulVec_eq_smul`,
  `Matrix.kroneckerVec_eq_zero_iff`, `Matrix.kroneckerVec_ne_zero`.
- **Real Hermitian Kronecker spectrum, energy & cancellation**:
  `Matrix.IsHermitian.charpoly_kronecker_eq_prod`, `Matrix.IsHermitian.roots_charpoly_kronecker`,
  `Matrix.IsHermitian.roots_charpoly_kronecker_eq_map_eigenvalues`,
  `Matrix.IsHermitian.mem_roots_charpoly_kronecker_iff`,
  `Matrix.IsHermitian.charpolyEnergy_kronecker`, `Matrix.IsHermitian.energy_kronecker`,
  `Matrix.IsHermitian.hasIntegralSpectrum_kronecker`,
  `Matrix.IsHermitian.charpoly_eq_of_charpoly_kronecker_eq`.
- **Bipartite block matrices & Schur identities**: `Matrix.bipartiteBlock`,
  `Matrix.bipartiteBlock_def`, `Matrix.isSymm_bipartiteBlock`, `Matrix.isHermitian_bipartiteBlock`,
  `Matrix.X_pow_mul_charpoly_bipartiteBlock`, `Matrix.X_pow_mul_charpoly_mul_transpose`,
  `Matrix.rank_bipartiteBlock`, `Matrix.count_zero_roots_charpoly_bipartiteBlock`.
- **Constant matrices & bipartite Kronecker scaling**: `Matrix.constMatrix`,
  `Matrix.constMatrix_def`, `Matrix.constMatrix_apply`, `Matrix.rank_constMatrix`,
  `Matrix.roots_charpoly_bipartiteBlock_constMatrix_kronecker_filter_ne_zero`,
  `Matrix.roots_charpoly_bipartiteBlock_constMatrix_kronecker`,
  `Matrix.charpolyEnergy_bipartiteBlock_constMatrix_kronecker`.
-/

public section

open scoped Kronecker Polynomial

namespace Matrix

open PaperLib.Matrix (kroneckerVec kroneckerVec_apply kronecker_mulVec_kroneckerVec)

/-! ### 1. Tensor Coordinate Vector Eigenvectors and Nonvanishing -/

section KroneckerVec

/-- If `A *ᵥ x = lam • x` and `B *ᵥ y = mu • y`, then `kroneckerVec x y` satisfies the eigenvalue
equation `(A ⊗ₖ B) *ᵥ kroneckerVec x y = (lam * mu) • kroneckerVec x y`. -/
theorem kronecker_mulVec_kroneckerVec_of_mulVec_eq_smul {m n R : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] {A : Matrix m m R} {B : Matrix n n R} {x : m → R} {y : n → R}
    {lam mu : R} (hA : A *ᵥ x = lam • x) (hB : B *ᵥ y = mu • y) :
    (A ⊗ₖ B) *ᵥ kroneckerVec x y = (lam * mu) • kroneckerVec x y := by
  rw [kronecker_mulVec_kroneckerVec, hA, hB]
  ext ⟨i, j⟩
  simp only [kroneckerVec_apply, Pi.smul_apply, smul_eq_mul]
  exact mul_mul_mul_comm lam (x i) mu (y j)

/-- Over `MulZeroClass` without zero divisors, `kroneckerVec x y = 0` if and only if `x = 0` or
`y = 0`. -/
@[simp]
theorem kroneckerVec_eq_zero_iff {m n R : Type*} [MulZeroClass R] [NoZeroDivisors R]
    {x : m → R} {y : n → R} :
    kroneckerVec x y = 0 ↔ x = 0 ∨ y = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne.1
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne.2
    have h0 := congrFun h (i, j)
    rw [kroneckerVec_apply, Pi.zero_apply] at h0
    exact mul_ne_zero hi hj h0
  · rintro (rfl | rfl) <;> ext ⟨i, j⟩ <;> simp

/-- Over `MulZeroClass` without zero divisors, the tensor coordinate vector `kroneckerVec x y` of
two nonzero vectors `x` and `y` is nonzero. -/
theorem kroneckerVec_ne_zero {m n R : Type*} [MulZeroClass R] [NoZeroDivisors R]
    {x : m → R} {y : n → R} (hx : x ≠ 0) (hy : y ≠ 0) :
    kroneckerVec x y ≠ 0 := by
  rw [ne_eq, kroneckerVec_eq_zero_iff]; push Not; exact ⟨hx, hy⟩

end KroneckerVec

/-! ### 2. Spectrum, Roots, Energy, and Integrality of Real Hermitian Kronecker Products -/

section HermitianKroneckerSpectrum

private lemma charpoly_kronecker_of_conjStarAlgAut_diagonal
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (U₁ : unitaryGroup m ℝ) (U₂ : unitaryGroup n ℝ) (d₁ : m → ℝ) (d₂ : n → ℝ)
    (hA : A = Unitary.conjStarAlgAut ℝ _ U₁ (diagonal d₁))
    (hB : B = Unitary.conjStarAlgAut ℝ _ U₂ (diagonal d₂)) :
    (A ⊗ₖ B).charpoly =
      ∏ p : m × n, (Polynomial.X - Polynomial.C (d₁ p.1 * d₂ p.2)) := by
  have hconj : A ⊗ₖ B =
      ((U₁ : Matrix m m ℝ) ⊗ₖ (U₂ : Matrix n n ℝ)) *
        diagonal (fun p : m × n ↦ d₁ p.1 * d₂ p.2) *
        (star (U₁ : Matrix m m ℝ) ⊗ₖ star (U₂ : Matrix n n ℝ)) := by
    rw [hA, hB, Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply,
      mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal]
  have hunit :
      (star (U₁ : Matrix m m ℝ) ⊗ₖ star (U₂ : Matrix n n ℝ)) *
        ((U₁ : Matrix m m ℝ) ⊗ₖ (U₂ : Matrix n n ℝ)) = 1 := by
    rw [← mul_kronecker_mul, Unitary.coe_star_mul_self, Unitary.coe_star_mul_self,
      one_kronecker_one]
  rw [hconj, charpoly_mul_comm, ← Matrix.mul_assoc, hunit, Matrix.one_mul, charpoly_diagonal]

private lemma multiset_map_product_map {α β γ δ ε : Type*} (s : Multiset α) (t : Multiset β)
    (f : α → γ) (g : β → δ) (h : γ × δ → ε) :
    (s.map f ×ˢ t.map g).map h = (s ×ˢ t).map (fun p ↦ h (f p.1, g p.2)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.map_map, ih]

private lemma multiset_sum_map_mul_left (c : ℝ) (t : Multiset ℝ) :
    (t.map (c * ·)).sum = c * t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons b t ih => simp [ih, mul_add]

private lemma multiset_sum_abs_product_mul (s t : Multiset ℝ) :
    (((s ×ˢ t).map fun p : ℝ × ℝ ↦ p.1 * p.2).map abs).sum =
      (s.map abs).sum * (t.map abs).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.map_add, Multiset.sum_add, ih,
      Multiset.map_map, Multiset.map_map, Multiset.map_cons, Multiset.sum_cons, add_mul]
    congr 1
    have hfn : ((abs ∘ fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ Prod.mk a) = ((|a| * ·) ∘ abs) :=
      funext fun x ↦ abs_mul a x
    rw [hfn, ← Multiset.map_map, multiset_sum_map_mul_left]

section Pair

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {A : Matrix m m ℝ} {B : Matrix n n ℝ}

/-- The characteristic polynomial of the Kronecker product `A ⊗ₖ B` of real Hermitian matrices `A`
and `B` splits into linear factors over all pairwise products of eigenvalues of `A` and `B`. -/
theorem IsHermitian.charpoly_kronecker_eq_prod (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).charpoly =
      ∏ p : m × n, (Polynomial.X - Polynomial.C (hA.eigenvalues p.1 * hB.eigenvalues p.2)) := by
  refine charpoly_kronecker_of_conjStarAlgAut_diagonal
    hA.eigenvectorUnitary hB.eigenvectorUnitary hA.eigenvalues hB.eigenvalues ?_ ?_
  · simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.spectral_theorem
  · simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hB.spectral_theorem

/-- The multiset of characteristic roots of `A ⊗ₖ B` for real Hermitian `A` and `B` equals the
multiset of pairwise products `hA.eigenvalues p.1 * hB.eigenvalues p.2` over `p : m × n`. -/
theorem IsHermitian.roots_charpoly_kronecker_eq_map_eigenvalues
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).charpoly.roots =
      Finset.univ.val.map (fun p : m × n ↦ hA.eigenvalues p.1 * hB.eigenvalues p.2) := by
  have hne :
      ∏ p : m × n, (Polynomial.X - Polynomial.C (hA.eigenvalues p.1 * hB.eigenvalues p.2)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  rw [hA.charpoly_kronecker_eq_prod hB, Polynomial.roots_prod _ _ hne]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]

/-- For real Hermitian matrices `A` and `B`, the root multiset of `(A ⊗ₖ B).charpoly` is the
pairwise product of the root multisets of `A.charpoly` and `B.charpoly`. -/
theorem IsHermitian.roots_charpoly_kronecker (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).charpoly.roots =
      (A.charpoly.roots ×ˢ B.charpoly.roots).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  have hrootsA : A.charpoly.roots = Finset.univ.val.map hA.eigenvalues := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.roots_charpoly_eq_eigenvalues
  have hrootsB : B.charpoly.roots = Finset.univ.val.map hB.eigenvalues := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hB.roots_charpoly_eq_eigenvalues
  have huniv : (Finset.univ : Finset (m × n)).val =
      (Finset.univ : Finset m).val ×ˢ (Finset.univ : Finset n).val := by
    rw [← Finset.product_val, Finset.univ_product_univ]
  rw [hA.roots_charpoly_kronecker_eq_map_eigenvalues hB, hrootsA, hrootsB,
    multiset_map_product_map, ← huniv]

/-- A real number `μ` is a characteristic root of `A ⊗ₖ B` (for real Hermitian `A` and `B`) if and
only if `μ = a * b` for characteristic roots `a` of `A` and `b` of `B`. -/
theorem IsHermitian.mem_roots_charpoly_kronecker_iff (hA : A.IsHermitian) (hB : B.IsHermitian)
    {μ : ℝ} :
    μ ∈ (A ⊗ₖ B).charpoly.roots ↔
      ∃ a ∈ A.charpoly.roots, ∃ b ∈ B.charpoly.roots, a * b = μ := by
  rw [hA.roots_charpoly_kronecker hB, Multiset.mem_map]
  simp only [Prod.exists, Multiset.mem_product]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hab⟩⟩

/-- Characteristic-polynomial matrix energy is multiplicative across Kronecker products of real
Hermitian matrices. -/
theorem IsHermitian.charpolyEnergy_kronecker (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).charpolyEnergy = A.charpolyEnergy * B.charpolyEnergy := by
  rw [charpolyEnergy_def, charpolyEnergy_def, charpolyEnergy_def, hA.roots_charpoly_kronecker hB,
    multiset_sum_abs_product_mul]

/-- Hermitian matrix energy is multiplicative across Kronecker products of real Hermitian matrices:
`(hA.kronecker hB).energy = hA.energy * hB.energy`. -/
theorem IsHermitian.energy_kronecker (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (hA.kronecker hB).energy = hA.energy * hB.energy := by
  rw [(hA.kronecker hB).energy_eq_charpolyEnergy, hA.energy_eq_charpolyEnergy,
    hB.energy_eq_charpolyEnergy, hA.charpolyEnergy_kronecker hB]

/-- The Kronecker product of two real Hermitian matrices with integral spectra also has integral
spectrum. -/
theorem IsHermitian.hasIntegralSpectrum_kronecker (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAi : A.HasIntegralSpectrum) (hBi : B.HasIntegralSpectrum) :
    (A ⊗ₖ B).HasIntegralSpectrum := by
  rw [hasIntegralSpectrum_iff] at hAi hBi ⊢
  intro μ hμ
  obtain ⟨a, ha, b, hb, rfl⟩ := (hA.mem_roots_charpoly_kronecker_iff hB).mp hμ
  obtain ⟨ka, rfl⟩ := hAi a ha
  obtain ⟨kb, rfl⟩ := hBi b hb
  exact ⟨ka * kb, by push_cast; rfl⟩

end Pair

private lemma multiset_eq_of_map_product_mul_eq {M T₁ T₂ : Multiset ℝ} {μ : ℝ}
    (hμ_mem : μ ∈ M) (hμ_pos : 0 < μ) (hμ_max : ∀ x ∈ M, |x| ≤ μ) (hμ_neg : -μ ∉ M)
    (hprod : (M ×ˢ T₁).map (fun p ↦ p.1 * p.2) = (M ×ˢ T₂).map (fun p ↦ p.1 * p.2)) :
    T₁ = T₂ := by
  have hM_pos : 0 < M.card := Multiset.card_pos_iff_exists_mem.mpr ⟨μ, hμ_mem⟩
  have hcard_eq : ∀ {U V : Multiset ℝ},
      (M ×ˢ U).map (fun p ↦ p.1 * p.2) = (M ×ˢ V).map (fun p ↦ p.1 * p.2) → U.card = V.card := by
    intro U V hUV
    have hc := congrArg Multiset.card hUV
    simp only [Multiset.card_map, Multiset.card_product] at hc
    exact Nat.eq_of_mul_eq_mul_left hM_pos hc
  suffices ∀ n (U V : Multiset ℝ), U.card = n →
      (M ×ˢ U).map (fun p ↦ p.1 * p.2) = (M ×ˢ V).map (fun p ↦ p.1 * p.2) → U = V from
    this T₁.card T₁ T₂ rfl hprod
  intro n; induction n with
  | zero =>
    intro U V hU hUV
    rw [Multiset.card_eq_zero.mp hU, Multiset.card_eq_zero.mp ((hcard_eq hUV).symm.trans hU)]
  | succ n ih =>
    intro U V hU hUV
    by_cases hnz : ∃ x ∈ U + V, x ≠ 0
    · obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hnz
      obtain ⟨z, hz_mem, hz_max⟩ :=
        Multiset.exists_max_image abs (fun h ↦ by simp [h] at hx₀_mem : U + V ≠ 0)
      have hz_pos : 0 < |z| := (abs_pos.mpr hx₀_ne).trans_le (hz_max x₀ hx₀_mem)
      have hmem_symm : ∀ {S₁ S₂ : Multiset ℝ},
          (M ×ˢ S₁).map (fun p ↦ p.1 * p.2) = (M ×ˢ S₂).map (fun p ↦ p.1 * p.2) →
          (∀ w ∈ S₂, |w| ≤ |z|) → z ∈ S₁ → z ∈ S₂ := by
        intro S₁ S₂ hS hS₂max hz₁
        have hmul_mem : μ * z ∈ (M ×ˢ S₂).map (fun p ↦ p.1 * p.2) := by
          rw [← hS, Multiset.mem_map]; exact ⟨(μ, z), Multiset.mem_product.mpr ⟨hμ_mem, hz₁⟩, rfl⟩
        obtain ⟨⟨a, w⟩, haw_mem, haw_eq⟩ := Multiset.mem_map.mp hmul_mem
        obtain ⟨ha, hw⟩ := Multiset.mem_product.mp haw_mem
        have habs : |a| * |w| = μ * |z| := by
          rw [← abs_mul, haw_eq, abs_mul, abs_of_pos hμ_pos]
        have ha_eq : |a| = μ := by nlinarith [hμ_max a ha, hS₂max w hw, abs_nonneg a]
        rcases le_or_gt 0 a with ha0 | ha0
        · obtain rfl : a = μ := by rwa [abs_of_nonneg ha0] at ha_eq
          exact mul_left_cancel₀ hμ_pos.ne' haw_eq ▸ hw
        · exact False.elim (hμ_neg ((by rw [abs_of_neg ha0] at ha_eq; linarith : a = -μ) ▸ ha))
      have hzU_max : ∀ w ∈ U, |w| ≤ |z| := fun w hw ↦ hz_max w (Multiset.mem_add.mpr (.inl hw))
      have hzV_max : ∀ w ∈ V, |w| ≤ |z| := fun w hw ↦ hz_max w (Multiset.mem_add.mpr (.inr hw))
      obtain ⟨hzU, hzV⟩ : z ∈ U ∧ z ∈ V :=
        (Multiset.mem_add.mp hz_mem).elim (fun hz ↦ ⟨hz, hmem_symm hUV hzV_max hz⟩)
          (fun hz ↦ ⟨hmem_symm hUV.symm hzU_max hz, hz⟩)
      have hexp (W : Multiset ℝ) (hzW : z ∈ W) : (M ×ˢ W).map (fun p ↦ p.1 * p.2) =
          M.map (· * z) + (M ×ˢ W.erase z).map (fun p ↦ p.1 * p.2) := by
        conv_lhs => rw [← Multiset.cons_erase hzW]
        rw [Multiset.product_cons, Multiset.map_add, Multiset.map_map]; rfl
      rw [hexp U hzU, hexp V hzV] at hUV
      have herase_eq := ih (U.erase z) (V.erase z)
        (by rw [Multiset.card_erase_of_mem hzU, hU]; rfl) (add_left_cancel hUV)
      rw [← Multiset.cons_erase hzU, ← Multiset.cons_erase hzV, herase_eq]
    · push Not at hnz
      have hU0 : U = Multiset.replicate U.card 0 :=
        Multiset.eq_replicate_card.mpr fun x hx ↦ hnz x (Multiset.mem_add.mpr (.inl hx))
      have hV0 : V = Multiset.replicate V.card 0 :=
        Multiset.eq_replicate_card.mpr fun x hx ↦ hnz x (Multiset.mem_add.mpr (.inr hx))
      rw [hU0, hV0, hcard_eq hUV]

private lemma charpoly_eq_prod_roots {p : Type*} [Fintype p] [DecidableEq p]
    {C : Matrix p p ℝ} (hC : C.IsHermitian) :
    C.charpoly = (C.charpoly.roots.map fun r : ℝ ↦ Polynomial.X - Polynomial.C r).prod := by
  have hr : C.charpoly.roots = Finset.univ.val.map hC.eigenvalues := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hC.roots_charpoly_eq_eigenvalues
  rw [hr, Multiset.map_map, hC.charpoly_eq, Finset.prod_eq_multiset_prod]
  rfl

/-- **Spectral cancellation for real Hermitian Kronecker products**: if `A`, `B₁`, and `B₂` are real
Hermitian matrices satisfying `(A ⊗ₖ B₁).charpoly = (A ⊗ₖ B₂).charpoly` and `A.charpoly` admits a
strictly positive spectral-radius root `μ > 0` (`|x| ≤ μ` for all roots `x` of `A.charpoly`) such
that `-μ` is not a root of `A.charpoly`, then `B₁.charpoly = B₂.charpoly`. -/
theorem IsHermitian.charpoly_eq_of_charpoly_kronecker_eq
    {l m n : Type*} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix l l ℝ} {B₁ : Matrix m m ℝ} {B₂ : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian)
    (hcp : (A ⊗ₖ B₁).charpoly = (A ⊗ₖ B₂).charpoly)
    {μ : ℝ} (hμ_mem : μ ∈ A.charpoly.roots) (hμ_pos : 0 < μ)
    (hμ_max : ∀ x ∈ A.charpoly.roots, |x| ≤ μ) (hμ_neg : -μ ∉ A.charpoly.roots) :
    B₁.charpoly = B₂.charpoly := by
  have hprod : (A.charpoly.roots ×ˢ B₁.charpoly.roots).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      (A.charpoly.roots ×ˢ B₂.charpoly.roots).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
    rw [← hA.roots_charpoly_kronecker hB₁, ← hA.roots_charpoly_kronecker hB₂, hcp]
  rw [charpoly_eq_prod_roots hB₁, charpoly_eq_prod_roots hB₂,
    multiset_eq_of_map_product_mul_eq hμ_mem hμ_pos hμ_max hμ_neg hprod]

end HermitianKroneckerSpectrum

/-! ### 3. Symmetric Bipartite Block Matrices, Schur Identities, and Rank -/

section BipartiteBlock

/-- The symmetric bipartite block matrix `fromBlocks 0 B Bᵀ 0` on `m ⊕ n` associated to a
rectangular matrix `B : Matrix m n R`. -/
def bipartiteBlock {m n R : Type*} [Zero R] (B : Matrix m n R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks 0 B Bᵀ 0

/-- Definitional expansion of `Matrix.bipartiteBlock`. -/
theorem bipartiteBlock_def {m n R : Type*} [Zero R] (B : Matrix m n R) :
    bipartiteBlock B = fromBlocks 0 B Bᵀ 0 := by unfold bipartiteBlock; rfl

@[simp, grind =]
theorem bipartiteBlock_apply_inl_inl {m n R : Type*} [Zero R] (B : Matrix m n R) (i₁ i₂ : m) :
    bipartiteBlock B (.inl i₁) (.inl i₂) = 0 := by unfold bipartiteBlock; rfl

@[simp, grind =]
theorem bipartiteBlock_apply_inl_inr {m n R : Type*} [Zero R] (B : Matrix m n R) (i : m) (j : n) :
    bipartiteBlock B (.inl i) (.inr j) = B i j := by unfold bipartiteBlock; rfl

@[simp, grind =]
theorem bipartiteBlock_apply_inr_inl {m n R : Type*} [Zero R] (B : Matrix m n R) (j : n) (i : m) :
    bipartiteBlock B (.inr j) (.inl i) = B i j := by unfold bipartiteBlock; rfl

@[simp, grind =]
theorem bipartiteBlock_apply_inr_inr {m n R : Type*} [Zero R] (B : Matrix m n R) (j₁ j₂ : n) :
    bipartiteBlock B (.inr j₁) (.inr j₂) = 0 := by unfold bipartiteBlock; rfl

@[simp, grind =]
theorem bipartiteBlock_zero {m n R : Type*} [Zero R] :
    bipartiteBlock (0 : Matrix m n R) = 0 := by ext (_ | _) (_ | _) <;> simp

@[simp, grind =]
theorem transpose_bipartiteBlock {m n R : Type*} [Zero R] (B : Matrix m n R) :
    (bipartiteBlock B)ᵀ = bipartiteBlock B := by ext (_ | _) (_ | _) <;> simp

/-- Every bipartite block matrix `bipartiteBlock B` is symmetric. -/
theorem isSymm_bipartiteBlock {m n R : Type*} [Zero R] (B : Matrix m n R) :
    (bipartiteBlock B).IsSymm := transpose_bipartiteBlock B

/-- Every real bipartite block matrix `bipartiteBlock B` is Hermitian. -/
theorem isHermitian_bipartiteBlock {m n : Type*} (B : Matrix m n ℝ) :
    (bipartiteBlock B).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_bipartiteBlock]

/-- Reindexing `bipartiteBlock B` by `Equiv.sumComm m n` swaps `B` with `Bᵀ`. -/
theorem reindex_sumComm_bipartiteBlock {m n R : Type*} [Zero R] (B : Matrix m n R) :
    reindex (Equiv.sumComm m n) (Equiv.sumComm m n) (bipartiteBlock B) = bipartiteBlock Bᵀ := by
  ext (_ | _) (_ | _) <;> simp

/-- Squaring `bipartiteBlock B` yields the block-diagonal Gram matrix
`fromBlocks (B * Bᵀ) 0 0 (Bᵀ * B)`. -/
theorem bipartiteBlock_mul_self {m n R : Type*} [Semiring R] [Fintype m] [Fintype n]
    (B : Matrix m n R) :
    bipartiteBlock B * bipartiteBlock B = fromBlocks (B * Bᵀ) 0 0 (Bᵀ * B) := by
  rw [bipartiteBlock_def, fromBlocks_multiply]; simp

/-- **Polynomial Schur identity for bipartite block matrices**: over any commutative ring `R`,
`X ^ |m| * (bipartiteBlock B).charpoly = ((B * Bᵀ).charpoly.comp (X ^ 2)) * X ^ |n|`. -/
theorem X_pow_mul_charpoly_bipartiteBlock {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] (B : Matrix m n R) :
    Polynomial.X ^ Fintype.card m * (bipartiteBlock B).charpoly =
      ((B * Bᵀ).charpoly.comp (Polynomial.X ^ 2)) * Polynomial.X ^ Fintype.card n := by
  let P : Matrix (m ⊕ n) (m ⊕ n) R[X] :=
    fromBlocks ((Polynomial.X : R[X]) • 1) (B.map Polynomial.C) 0 1
  have hcharmat : (bipartiteBlock B).charmatrix =
      fromBlocks ((Polynomial.X : R[X]) • 1) (-(B.map Polynomial.C))
        (-(Bᵀ.map Polynomial.C)) ((Polynomial.X : R[X]) • 1) := by
    ext (i | j) (i' | j')
    · by_cases h : i = i' <;> simp [charmatrix, h]
    · simp [charmatrix]
    · simp [charmatrix]
    · by_cases h : j = j' <;> simp [charmatrix, h]
  have hmul : P * (bipartiteBlock B).charmatrix =
      fromBlocks ((Polynomial.X ^ 2 : R[X]) • 1 - (B * Bᵀ).map Polynomial.C) 0
        (-(Bᵀ.map Polynomial.C)) ((Polynomial.X : R[X]) • 1) := by
    dsimp only [P]
    rw [hcharmat, fromBlocks_multiply]
    have hBB : B.map Polynomial.C * Bᵀ.map Polynomial.C = (B * Bᵀ).map Polynomial.C := by
      ext i₁ i₂; simp [Matrix.mul_apply]
    have h11 : ((Polynomial.X : R[X]) • (1 : Matrix m m R[X])) *
        ((Polynomial.X : R[X]) • 1) + B.map Polynomial.C * -(Bᵀ.map Polynomial.C) =
        (Polynomial.X ^ 2 : R[X]) • 1 - (B * Bᵀ).map Polynomial.C := by
      rw [Matrix.mul_neg, hBB, smul_mul_assoc, Matrix.one_mul, smul_smul, ← sq, sub_eq_add_neg]
    have h12 : ((Polynomial.X : R[X]) • (1 : Matrix m m R[X])) * -(B.map Polynomial.C) +
        B.map Polynomial.C * ((Polynomial.X : R[X]) • (1 : Matrix n n R[X])) = 0 :=
      Matrix.ext fun _ _ ↦ by simp
    rw [h11, h12]; simp
  have hdet := congrArg Matrix.det hmul
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂] at hdet
  have hP : ((Polynomial.X : R[X]) • (1 : Matrix m m R[X])).det * (1 : Matrix n n R[X]).det =
      Polynomial.X ^ Fintype.card m := by rw [det_smul, det_one, det_one, mul_one, mul_one]
  have hXn : ((Polynomial.X : R[X]) • (1 : Matrix n n R[X])).det =
      Polynomial.X ^ Fintype.card n := by rw [det_smul, det_one, mul_one]
  have hcomp : ((Polynomial.X ^ 2 : R[X]) • (1 : Matrix m m R[X]) -
      (B * Bᵀ).map Polynomial.C).det = (B * Bᵀ).charpoly.comp (Polynomial.X ^ 2) := by
    generalize B * Bᵀ = M
    rw [← Polynomial.expand_eq_comp_X_pow, charpoly, (Polynomial.expand R 2).map_det]
    congr 1
    refine Matrix.ext fun i₁ i₂ ↦ ?_
    by_cases h : i₁ = i₂ <;> simp [charmatrix, h]
  rwa [hP, hXn, hcomp, ← charpoly] at hdet

/-- **Rectangular product characteristic polynomial identity** (Schur–Flanders): over any
commutative ring `R`, `X ^ |n| * (B * Bᵀ).charpoly = X ^ |m| * (Bᵀ * B).charpoly`. -/
theorem X_pow_mul_charpoly_mul_transpose {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] (B : Matrix m n R) :
    Polynomial.X ^ Fintype.card n * (B * Bᵀ).charpoly =
      Polynomial.X ^ Fintype.card m * (Bᵀ * B).charpoly := by
  apply Polynomial.expand_injective (R := R) two_pos
  have hbB := X_pow_mul_charpoly_bipartiteBlock B
  have hbBT := X_pow_mul_charpoly_bipartiteBlock Bᵀ
  rw [transpose_transpose, ← reindex_sumComm_bipartiteBlock B, charpoly_reindex] at hbBT
  calc
    Polynomial.expand R 2 (Polynomial.X ^ Fintype.card n * (B * Bᵀ).charpoly)
        = Polynomial.X ^ Fintype.card n *
            (((B * Bᵀ).charpoly.comp (Polynomial.X ^ 2)) * Polynomial.X ^ Fintype.card n) := by
          rw [map_mul, map_pow, Polynomial.expand_X, Polynomial.expand_eq_comp_X_pow,
            pow_right_comm, sq]; ring
    _ = Polynomial.X ^ Fintype.card m *
          (Polynomial.X ^ Fintype.card n * (bipartiteBlock B).charpoly) := by
          rw [← hbB]; ring
    _ = Polynomial.X ^ Fintype.card m *
          (((Bᵀ * B).charpoly.comp (Polynomial.X ^ 2)) * Polynomial.X ^ Fintype.card m) := by
          rw [hbBT]
    _ = Polynomial.expand R 2 (Polynomial.X ^ Fintype.card m * (Bᵀ * B).charpoly) := by
          rw [map_mul, map_pow, Polynomial.expand_X, Polynomial.expand_eq_comp_X_pow,
            pow_right_comm, sq]; ring

private def rangeBipartiteBlockEquiv {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (B : Matrix m n K) :
    LinearMap.range (bipartiteBlock B).mulVecLin ≃ₗ[K]
      LinearMap.range B.mulVecLin × LinearMap.range Bᵀ.mulVecLin where
  toFun u :=
    (⟨fun i ↦ u.1 (.inl i), by
        obtain ⟨w, hw⟩ := u.2
        refine ⟨fun j ↦ w (.inr j), funext fun i ↦ ?_⟩
        simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hw (.inl i)⟩,
     ⟨fun j ↦ u.1 (.inr j), by
        obtain ⟨w, hw⟩ := u.2
        refine ⟨fun i ↦ w (.inl i), funext fun j ↦ ?_⟩
        simpa [mulVec, vecMul, dotProduct, Fintype.sum_sum_type, mul_comm] using
          congrFun hw (.inr j)⟩)
  invFun p :=
    ⟨Sum.elim p.1.1 p.2.1, by
      obtain ⟨y, hy⟩ := p.1.2; obtain ⟨x, hx⟩ := p.2.2
      refine ⟨Sum.elim x y, funext fun s ↦ ?_⟩
      rcases s with i | j
      · simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hy i
      · simpa [mulVec, vecMul, dotProduct, Fintype.sum_sum_type, mul_comm] using congrFun hx j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := Subtype.ext (funext fun s ↦ by rcases s with _ | _ <;> rfl)
  right_inv _ := rfl

/-- Over any field `K`, the rank of `bipartiteBlock B` is twice the rank of `B`. -/
@[simp, grind =]
theorem rank_bipartiteBlock {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (B : Matrix m n K) :
    (bipartiteBlock B).rank = 2 * B.rank := by
  rw [Matrix.rank, (rangeBipartiteBlockEquiv B).finrank_eq, Module.finrank_prod,
    ← Matrix.rank, ← Matrix.rank, rank_transpose, two_mul]

/-- The algebraic multiplicity of `0` as a characteristic root of `bipartiteBlock B` (for
`B : Matrix m n ℝ`) equals `|m| + |n| - 2 * B.rank`. -/
theorem count_zero_roots_charpoly_bipartiteBlock {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (B : Matrix m n ℝ) :
    (bipartiteBlock B).charpoly.roots.count 0 =
      Fintype.card m + Fintype.card n - 2 * B.rank := by
  let hBip := isHermitian_bipartiteBlock B
  have hroots : (bipartiteBlock B).charpoly.roots = Finset.univ.val.map hBip.eigenvalues := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hBip.roots_charpoly_eq_eigenvalues
  have hcount : (bipartiteBlock B).charpoly.roots.count 0 =
      (Finset.univ.filter fun x : m ⊕ n ↦ hBip.eigenvalues x = 0).card := by
    rw [hroots, Multiset.count_map]
    simpa [Finset.card_def, Finset.filter_val] using
      congrArg Multiset.card (Multiset.filter_congr
        (p := fun x ↦ (0 : ℝ) = hBip.eigenvalues x)
        (q := fun x ↦ hBip.eigenvalues x = 0) fun _ _ ↦ eq_comm)
  have hrank : (Finset.univ.filter fun x : m ⊕ n ↦ hBip.eigenvalues x ≠ 0).card = 2 * B.rank := by
    rw [← Fintype.card_subtype, ← hBip.rank_eq_card_non_zero_eigs, rank_bipartiteBlock]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (m ⊕ n))) (fun x : m ⊕ n ↦ hBip.eigenvalues x = 0)
  rw [Finset.card_univ, Fintype.card_sum, hrank] at hsum
  omega

end BipartiteBlock

/-! ### 4. Constant Matrices and Rank-One Kronecker Scaling of Bipartite Spectra -/

section ConstMatrixScaling

/-- The constant `α × β` matrix over `R` with every entry equal to `c`. -/
def constMatrix (α β : Type*) {R : Type*} (c : R) : Matrix α β R :=
  of fun _ _ ↦ c

/-- Definitional expansion of `Matrix.constMatrix`. -/
theorem constMatrix_def (α β : Type*) {R : Type*} (c : R) :
    constMatrix α β c = of fun _ _ ↦ c := by unfold constMatrix; rfl

@[simp, grind =]
theorem constMatrix_apply {α β R : Type*} (c : R) (i : α) (j : β) :
    constMatrix α β c i j = c := by unfold constMatrix; rfl

@[simp, grind =]
theorem constMatrix_zero (α β : Type*) {R : Type*} [Zero R] :
    constMatrix α β (0 : R) = 0 := by unfold constMatrix; rfl

@[simp, grind =]
theorem transpose_constMatrix (α β : Type*) {R : Type*} (c : R) :
    (constMatrix α β c)ᵀ = constMatrix β α c := by unfold constMatrix; rfl

/-- Product of two constant matrices over a semiring:
`constMatrix α β c₁ * constMatrix β γ c₂ = constMatrix α γ (|β| • (c₁ * c₂))`. -/
theorem constMatrix_mul_constMatrix {α β γ R : Type*} [Semiring R] [Fintype β]
    (c₁ c₂ : R) :
    constMatrix α β c₁ * constMatrix β γ c₂ =
      constMatrix α γ (Fintype.card β • (c₁ * c₂)) := by
  ext i k; simp [Matrix.mul_apply]

private noncomputable def rangeConstMatrixEquiv {K α β : Type*} [Field K] [Nonempty α]
    [Fintype β] [Nonempty β] {c : K} (hc : c ≠ 0) :
    LinearMap.range (constMatrix α β c).mulVecLin ≃ₗ[K] K := by
  classical
  let i₀ : α := Classical.arbitrary α
  let j₀ : β := Classical.arbitrary β
  exact
    { toFun := fun u ↦ u.1 i₀
      invFun := fun r ↦
        ⟨fun _ ↦ r, ⟨fun j ↦ if j = j₀ then c⁻¹ * r else 0,
          funext fun _ ↦ by simp [mulVec, dotProduct, mul_ite, mul_inv_cancel_left₀ hc]⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ Subtype.ext <| funext fun i ↦ by
        obtain ⟨v, hv⟩ := u.2
        have hi := congrFun hv i; have hi₀ := congrFun hv i₀
        simp only [mulVecLin_apply, mulVec, dotProduct, constMatrix_apply] at hi hi₀
        exact hi₀.symm.trans hi
      right_inv := fun _ ↦ rfl }

/-- Over any field `K`, a nonzero constant matrix `constMatrix α β c` on nonempty index types `α`
and `β` has rank `1`. -/
theorem rank_constMatrix {K α β : Type*} [Field K] [Nonempty α] [Fintype β] [Nonempty β]
    {c : K} (hc : c ≠ 0) :
    (constMatrix α β c).rank = 1 := by
  rw [Matrix.rank, (rangeConstMatrixEquiv hc).finrank_eq, Module.finrank_self]

private lemma exists_eigenvalues_constMatrix_one {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] :
    let hJ : (constMatrix α α (1 : ℝ)).IsHermitian := by ext i j; simp
    ∃ i₀ : α, hJ.eigenvalues i₀ = Fintype.card α ∧ ∀ i ≠ i₀, hJ.eigenvalues i = 0 := by
  intro hJ
  have hcard1 : (Finset.univ.filter fun i : α ↦ hJ.eigenvalues i ≠ 0).card = 1 := by
    rw [← Fintype.card_subtype, ← hJ.rank_eq_card_non_zero_eigs, rank_constMatrix one_ne_zero]
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
  have hrest : ∀ i ≠ i₀, hJ.eigenvalues i = 0 := fun i hi ↦ by
    by_contra hne
    have hmem : i ∈ Finset.univ.filter fun j : α ↦ hJ.eigenvalues j ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [hi₀, Finset.mem_singleton] at hmem; exact hi hmem
  refine ⟨i₀, ?_, hrest⟩
  have htr := hJ.trace_eq_sum_eigenvalues
  simp only [Matrix.trace, Matrix.diag_apply, constMatrix_apply, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ hrest i hi)
    (fun h ↦ False.elim (h (Finset.mem_univ i₀)))] at htr
  exact htr.symm

private lemma roots_filter_ne_zero_bipartiteBlock_of_charpoly_mul_transpose
    {p q r : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype r]
    (M : Matrix p q ℝ) (d : r → ℝ) (hd : ∀ j, 0 ≤ d j) (k : ℕ)
    (hcp : (M * Mᵀ).charpoly =
      (∏ j : r, (Polynomial.X - Polynomial.C (d j))) * Polynomial.X ^ k) :
    ((bipartiteBlock M).charpoly.roots.filter (· ≠ 0)) =
      (Finset.univ.val.bind fun j : r ↦
        ({Real.sqrt (d j), -Real.sqrt (d j)} : Multiset ℝ)).filter (· ≠ 0) := by
  have hcomp : (M * Mᵀ).charpoly.comp (Polynomial.X ^ 2) =
      (∏ j : r, (Polynomial.X - Polynomial.C (Real.sqrt (d j))) *
        (Polynomial.X - Polynomial.C (-Real.sqrt (d j)))) * Polynomial.X ^ (2 * k) := by
    rw [hcp, Polynomial.mul_comp, Polynomial.prod_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hsq : Polynomial.C (d j) = Polynomial.C (Real.sqrt (d j)) ^ 2 := by
      rw [← map_pow, Real.sq_sqrt (hd j)]
    rw [hsq, map_neg]; ring
  have hschur := X_pow_mul_charpoly_bipartiteBlock M
  rw [hcomp] at hschur
  have hP_monic :
      (∏ j : r, (Polynomial.X - Polynomial.C (Real.sqrt (d j))) *
        (Polynomial.X - Polynomial.C (-Real.sqrt (d j)))).Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun j _ ↦
      (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
  have hX_filter (N : ℕ) : (((Polynomial.X : ℝ[X]) ^ N).roots.filter (· ≠ 0)) = 0 := by
    rw [Polynomial.roots_X_pow, Multiset.filter_nsmul]; simp
  have hlhs :
      ((Polynomial.X ^ Fintype.card p * (bipartiteBlock M).charpoly).roots.filter (· ≠ 0)) =
        ((bipartiteBlock M).charpoly.roots.filter (· ≠ 0)) := by
    rw [Polynomial.roots_mul
      (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (bipartiteBlock M).charpoly_monic.ne_zero),
      Multiset.filter_add, hX_filter, zero_add]
  have hrhs :
      (((∏ j : r, (Polynomial.X - Polynomial.C (Real.sqrt (d j))) *
           (Polynomial.X - Polynomial.C (-Real.sqrt (d j)))) *
         Polynomial.X ^ (2 * k) * Polynomial.X ^ Fintype.card q).roots.filter (· ≠ 0)) =
      (Finset.univ.val.bind fun j : r ↦
        ({Real.sqrt (d j), -Real.sqrt (d j)} : Multiset ℝ)).filter (· ≠ 0) := by
    rw [mul_assoc, ← pow_add,
      Polynomial.roots_mul (mul_ne_zero hP_monic.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)),
      Multiset.filter_add, hX_filter, add_zero, Polynomial.roots_prod _ _ hP_monic.ne_zero]
    congr 1
    refine Multiset.bind_congr fun j _ ↦ ?_
    rw [Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  rw [← hlhs, hschur, hrhs]

private lemma charpoly_constMatrix_kronecker_mul_transpose
    {α β m n : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [Fintype m] [DecidableEq m] [Fintype n] (c₀ : ℝ) (B : Matrix m n ℝ) :
    let hBBT : (B * Bᵀ).IsHermitian := by
      simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_conjTranspose_self B
    let s := c₀ * Real.sqrt ((Fintype.card α * Fintype.card β : ℕ) : ℝ)
    ((constMatrix α β c₀ ⊗ₖ B) * (constMatrix α β c₀ ⊗ₖ B)ᵀ).charpoly =
      (∏ j : m, (Polynomial.X - Polynomial.C (s ^ 2 * hBBT.eigenvalues j))) *
        Polynomial.X ^ ((Fintype.card α - 1) * Fintype.card m) := by
  intro hBBT s
  let J : Matrix α α ℝ := constMatrix α α (1 : ℝ)
  let hJ : J.IsHermitian := by ext i j; simp [J]
  obtain ⟨i₀, hi₀, hrest⟩ := exists_eigenvalues_constMatrix_one (α := α)
  let r : ℝ := c₀ ^ 2 * Fintype.card β
  have hprod : (constMatrix α β c₀ ⊗ₖ B) * (constMatrix α β c₀ ⊗ₖ B)ᵀ = (r • J) ⊗ₖ (B * Bᵀ) := by
    rw [transpose_kronecker, ← mul_kronecker_mul, transpose_constMatrix,
      constMatrix_mul_constMatrix]
    congr 1; ext i₁ i₂; simp [J, r, sq, nsmul_eq_mul, mul_comm]
  have hrJ : r • J =
      Unitary.conjStarAlgAut ℝ _ hJ.eigenvectorUnitary (diagonal fun i ↦ r * hJ.eigenvalues i) := by
    simpa only [← map_smul, ← diagonal_smul, RCLike.ofReal_real_eq_id, Function.id_comp,
      Pi.smul_def, smul_eq_mul] using congrArg (r • ·) hJ.spectral_theorem
  have hBBT_spec : B * Bᵀ =
      Unitary.conjStarAlgAut ℝ _ hBBT.eigenvectorUnitary (diagonal hBBT.eigenvalues) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hBBT.spectral_theorem
  rw [hprod, charpoly_kronecker_of_conjStarAlgAut_diagonal
    hJ.eigenvectorUnitary hBBT.eigenvectorUnitary _ _ hrJ hBBT_spec,
    Fintype.prod_prod_type, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hs2 : r * hJ.eigenvalues i₀ = s ^ 2 := by
    have hnn : (0 : ℝ) ≤ ((Fintype.card α * Fintype.card β : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp only [r, s]; rw [hi₀, mul_pow, Real.sq_sqrt hnn, Nat.cast_mul]; ring
  congr 1
  · simp_rw [hs2]
  · have herase :
        ∏ x ∈ Finset.univ.erase i₀,
          ∏ j : m, (Polynomial.X - Polynomial.C (r * hJ.eigenvalues x * hBBT.eigenvalues j)) =
        ∏ _x ∈ Finset.univ.erase i₀, (Polynomial.X : ℝ[X]) ^ Fintype.card m := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      rw [hrest x (Finset.ne_of_mem_erase hx)]; simp
    rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, ← pow_mul, mul_comm]

/-- Scaling `B : Matrix m n ℝ` via Kronecker product with a positive constant matrix
`constMatrix α β c₀` (`0 < c₀`, nonempty `α, β`) scales all nonzero characteristic roots of
`bipartiteBlock B` by `c₀ * √(|α| * |β|)`. -/
theorem roots_charpoly_bipartiteBlock_constMatrix_kronecker_filter_ne_zero
    {α β m n : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {c₀ : ℝ} (hc₀ : 0 < c₀) (B : Matrix m n ℝ) :
    ((bipartiteBlock (constMatrix α β c₀ ⊗ₖ B)).charpoly.roots.filter (· ≠ 0)) =
      ((bipartiteBlock B).charpoly.roots.filter (· ≠ 0)).map
        (c₀ * Real.sqrt ((Fintype.card α * Fintype.card β : ℕ) : ℝ) * ·) := by
  let hBBT : (B * Bᵀ).IsHermitian := by
    simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_conjTranspose_self B
  let s := c₀ * Real.sqrt ((Fintype.card α * Fintype.card β : ℕ) : ℝ)
  have hs_pos : 0 < s := mul_pos hc₀
    (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos))
  have heig_nonneg (j : m) : 0 ≤ hBBT.eigenvalues j := by
    simpa [hBBT, conjTranspose_eq_transpose_of_trivial] using
      eigenvalues_self_mul_conjTranspose_nonneg B j
  have hB_cp : (B * Bᵀ).charpoly =
      (∏ j : m, (Polynomial.X - Polynomial.C (hBBT.eigenvalues j))) * Polynomial.X ^ 0 := by
    simpa [pow_zero, mul_one, RCLike.ofReal_real_eq_id] using hBBT.charpoly_eq
  have hB_roots := roots_filter_ne_zero_bipartiteBlock_of_charpoly_mul_transpose
    B hBBT.eigenvalues heig_nonneg 0 hB_cp
  have hJB_roots := roots_filter_ne_zero_bipartiteBlock_of_charpoly_mul_transpose
    (constMatrix α β c₀ ⊗ₖ B) (fun j : m ↦ s ^ 2 * hBBT.eigenvalues j)
    (fun j ↦ mul_nonneg (sq_nonneg s) (heig_nonneg j))
    ((Fintype.card α - 1) * Fintype.card m)
    (charpoly_constMatrix_kronecker_mul_transpose c₀ B)
  have hbind :
      (Finset.univ.val.bind fun j : m ↦
          ({Real.sqrt (s ^ 2 * hBBT.eigenvalues j),
            -Real.sqrt (s ^ 2 * hBBT.eigenvalues j)} : Multiset ℝ)) =
        (Finset.univ.val.bind fun j : m ↦
          ({Real.sqrt (hBBT.eigenvalues j), -Real.sqrt (hBBT.eigenvalues j)} : Multiset ℝ)).map
          (s * ·) := by
    rw [Multiset.map_bind]
    refine Multiset.bind_congr fun j _ ↦ ?_
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]; simp [mul_neg]
  rw [hJB_roots, hB_roots, hbind, Multiset.filter_map]
  exact congrArg (Multiset.map _) (Multiset.filter_congr fun x _ ↦ mul_ne_zero_iff_left hs_pos.ne')

/-- Full characteristic root multiset of `bipartiteBlock (constMatrix α β c₀ ⊗ₖ B)` for `0 < c₀`
and nonempty finite `α, β`, decomposing into `|α| * |m| + |β| * |n| - 2 * B.rank` zeros plus the
nonzero roots of `bipartiteBlock B` scaled by `c₀ * √(|α| * |β|)`. -/
theorem roots_charpoly_bipartiteBlock_constMatrix_kronecker
    {α β m n : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {c₀ : ℝ} (hc₀ : 0 < c₀) (B : Matrix m n ℝ) :
    (bipartiteBlock (constMatrix α β c₀ ⊗ₖ B)).charpoly.roots =
      Multiset.replicate
        (Fintype.card α * Fintype.card m + Fintype.card β * Fintype.card n - 2 * B.rank) 0 +
      ((bipartiteBlock B).charpoly.roots.filter (· ≠ 0)).map
        (c₀ * Real.sqrt ((Fintype.card α * Fintype.card β : ℕ) : ℝ) * ·) := by
  let R := (bipartiteBlock (constMatrix α β c₀ ⊗ₖ B)).charpoly.roots
  have hsplit : R = Multiset.replicate (R.count 0) 0 + R.filter (· ≠ 0) := by
    conv_lhs => rw [← Multiset.filter_add_not (· = (0 : ℝ)) R, Multiset.filter_eq']
  have hcnt : R.count 0 =
      Fintype.card α * Fintype.card m + Fintype.card β * Fintype.card n - 2 * B.rank := by
    rw [count_zero_roots_charpoly_bipartiteBlock, Fintype.card_prod, Fintype.card_prod,
      PaperLib.LinearAlgebra.Matrix.rank_kronecker, rank_constMatrix hc₀.ne', one_mul]
  change R = _
  rw [hsplit, hcnt, roots_charpoly_bipartiteBlock_constMatrix_kronecker_filter_ne_zero hc₀ B]

private lemma sum_map_abs_eq_filter_ne_zero (M : Multiset ℝ) :
    (M.map abs).sum = ((M.filter (· ≠ 0)).map abs).sum := by
  conv_lhs => rw [← Multiset.filter_add_not (· = (0 : ℝ)) M, Multiset.filter_eq']; simp

/-- Characteristic-polynomial energy of `bipartiteBlock (constMatrix α β c₀ ⊗ₖ B)` for arbitrary
finite `α, β, m, n` and `0 ≤ c₀`:
`(bipartiteBlock (constMatrix α β c₀ ⊗ₖ B)).charpolyEnergy =
(c₀ * √(|α| * |β|)) * (bipartiteBlock B).charpolyEnergy`. -/
theorem charpolyEnergy_bipartiteBlock_constMatrix_kronecker
    {α β m n : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (B : Matrix m n ℝ) :
    (bipartiteBlock (constMatrix α β c₀ ⊗ₖ B)).charpolyEnergy =
      (c₀ * Real.sqrt ((Fintype.card α * Fintype.card β : ℕ) : ℝ)) *
        (bipartiteBlock B).charpolyEnergy := by
  rcases isEmpty_or_nonempty α with hα | hα
  · have hzero : bipartiteBlock (constMatrix α β c₀ ⊗ₖ B) = 0 := by
      ext (⟨i, _⟩ | _) (⟨j, _⟩ | _); exacts [hα.elim i, hα.elim i, hα.elim j, rfl]
    simp [hzero, Fintype.card_eq_zero]
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have hzero : bipartiteBlock (constMatrix α β c₀ ⊗ₖ B) = 0 := by
      ext (_ | ⟨i, _⟩) (_ | ⟨j, _⟩); exacts [rfl, hβ.elim j, hβ.elim i, hβ.elim i]
    simp [hzero, Fintype.card_eq_zero]
  rcases eq_or_lt_of_le hc₀ with rfl | hc₀_pos
  · simp
  · let s := c₀ * Real.sqrt ((Fintype.card α * Fintype.card β : ℕ) : ℝ)
    have hs_nonneg : 0 ≤ s := mul_nonneg hc₀ (Real.sqrt_nonneg _)
    rw [charpolyEnergy_def, sum_map_abs_eq_filter_ne_zero,
      roots_charpoly_bipartiteBlock_constMatrix_kronecker_filter_ne_zero hc₀_pos B,
      Multiset.map_map]
    have habs : (abs ∘ (s * ·)) = ((s * ·) ∘ abs) :=
      funext fun x ↦ by simp [abs_mul, abs_of_nonneg hs_nonneg]
    rw [habs, ← Multiset.map_map, multiset_sum_map_mul_left,
      ← sum_map_abs_eq_filter_ne_zero, ← charpolyEnergy_def]

end ConstMatrixScaling

end Matrix
