/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.ToeplitzIndex
public import PaperLib.Analysis.Matrix.TransientGrowth.Pseudospectrum
public import PaperLib.Analysis.Toeplitz.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.Algebra.Polynomial
public import TauCeti.Analysis.Fourier.Hardy.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Analysis.Fourier.Hardy.Toeplitz
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Banded Toeplitz Pseudospectra and Exponential Resolvent Growth

For a finite-bandwidth complex sequence $c \colon \mathbb{Z} \to \mathbb{C}$ supported on
$[-w, w]$, the associated Laurent symbol on the unit circle $\mathbb{T} = \mathbb{R}/\mathbb{Z}$
is the trigonometric polynomial
\[
  a(t) = \sum_{\ell = -w}^{w} c_\ell e^{2\pi i \ell t} \in C(\mathbb{T}, \mathbb{C}),
\]
which induces both the Toeplitz operator $T_a$ on the boundary Hardy space $H^2(\mathbb{T})$ and
the $n \times n$ finite-section Toeplitz matrices $T_n(c) = (c_{i - j})_{0 \le i, j < n}$.

This module establishes the Reichel--Trefethen exponential pseudospectrum theorem for banded
Toeplitz matrices (Reichel and Trefethen, 1992; Trefethen and Embree, 2005) under standard Lean
axioms:

1. **Adjoint symmetry of matrix pseudospectra**
   (`Matrix.mem_pseudospectrum_iff_star_mem_conjTranspose`):
   $z \in \Lambda_\varepsilon(A) \iff \overline{z} \in \Lambda_\varepsilon(A^*)$ for any square
   complex matrix $A$.
2. **Banded Laurent symbols and Toeplitz operators** (`Matrix.bandedLaurentSymbol`,
   `Matrix.bandedToeplitzOperator`, `Matrix.spectrum_bandedToeplitzOperator`):
   conjugation, Fourier coefficients, Hardy-basis matrix entries matching the finite sections
   $T_n(c)$, and the Gohberg--Krein spectral characterization of $T_a$.
3. **Argument principle for polynomials on the unit circle**
   (`Matrix.circleWindingNumber_eval_fourier_one`): for any nonzero complex polynomial $P$ not
   vanishing on the unit circle, the circle winding number of $t \mapsto P(e^{2\pi i t})$ equals
   the number of roots of $P$ (counted with multiplicity) strictly inside the open unit disk.
4. **Reichel--Trefethen exponential pseudospectral membership and resolvent growth**
   (`Matrix.exists_eventually_mem_pseudospectrum_bandedToeplitz`,
   `Matrix.exists_eventually_resolvent_norm_ge_pow_bandedToeplitz`):
   for every $z \notin a(\mathbb{T})$ with nonzero winding number $\mathrm{wind}(a - z) \ne 0$,
   there exists $M > 1$ such that $z \in \Lambda_{M^{-n}}(T_n(c))$ for all sufficiently large $n$,
   and hence either $z \in \sigma(T_n(c))$ or $\|(z I - T_n(c))^{-1}\|_{2 \to 2} > M^n$.

## Main declarations

- `Matrix.mem_pseudospectrum_iff_star_mem_conjTranspose`: conjugate-transpose symmetry of
  $\Lambda_\varepsilon(A)$.
- `Matrix.bandedLaurentSymbol`, `Matrix.bandedLaurentSymbol_def`,
  `Matrix.bandedLaurentSymbol_apply`, `Matrix.star_bandedLaurentSymbol`,
  `Matrix.fourierCoeff_bandedLaurentSymbol`: Laurent symbol of a banded Toeplitz sequence.
- `Matrix.bandedToeplitzOperator`, `Matrix.bandedToeplitzOperator_def`,
  `Matrix.adjoint_bandedToeplitzOperator`,
  `Matrix.inner_hardyBasis_bandedToeplitzOperator_hardyBasis`,
  `Matrix.spectrum_bandedToeplitzOperator`: associated Hardy-space Toeplitz operator and its
  spectrum.
- `Matrix.circleWindingNumber_eval_fourier_one`: winding number of a polynomial along the unit
  circle.
- `Matrix.exists_eventually_mem_pseudospectrum_bandedToeplitz`,
  `Matrix.exists_eventually_resolvent_norm_ge_pow_bandedToeplitz`: exponential pseudospectrum
  membership and resolvent-norm growth for banded Toeplitz matrices at nonzero winding points.
-/

public section

noncomputable section

open Filter Polynomial Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Matrix

/-! ### Conjugate-Transpose Symmetry of Matrix Pseudospectra -/

section PseudospectrumConjTranspose

private theorem mem_spectrum_iff_star_mem_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ spectrum ℂ B ↔ star z ∈ spectrum ℂ Bᴴ := by
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hstar : star (z • (1 : Matrix ι ι ℂ) - B) = star z • (1 : Matrix ι ι ℂ) - Bᴴ := by
    simp [Matrix.star_eq_conjTranspose]
  constructor
  · intro h hunit
    apply h
    rw [← isUnit_star, hstar]
    exact hunit
  · intro h hunit
    apply h
    rw [← hstar]
    exact hunit.star

/-- Conjugate-transpose symmetry of the open $\varepsilon$-pseudospectrum:
`z ∈ A.pseudospectrum ε ↔ star z ∈ Aᴴ.pseudospectrum ε`. -/
theorem mem_pseudospectrum_iff_star_mem_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ε : ℝ) (z : ℂ) :
    z ∈ A.pseudospectrum ε ↔ star z ∈ Aᴴ.pseudospectrum ε := by
  rw [mem_pseudospectrum_iff_exists_add_spectrum, mem_pseudospectrum_iff_exists_add_spectrum]
  constructor
  · rintro ⟨E, hE, hspec⟩
    refine ⟨Eᴴ, ?_, ?_⟩
    · rwa [l2_opNorm_conjTranspose]
    · rw [← conjTranspose_add]
      exact (mem_spectrum_iff_star_mem_conjTranspose (A + E) z).mp hspec
  · rintro ⟨F, hF, hspec⟩
    refine ⟨Fᴴ, ?_, ?_⟩
    · rwa [l2_opNorm_conjTranspose]
    · rw [mem_spectrum_iff_star_mem_conjTranspose, conjTranspose_add, conjTranspose_conjTranspose]
      exact hspec

end PseudospectrumConjTranspose

/-! ### Banded Laurent Symbols and Hardy-Space Toeplitz Operators -/

section BandedSymbolAndOperator

/-- The banded Laurent trigonometric polynomial symbol on `UnitAddCircle` associated with
bandwidth `w : ℕ` and Fourier coefficient sequence `c : ℤ → ℂ`. -/
def bandedLaurentSymbol (w : ℕ) (c : ℤ → ℂ) : C(UnitAddCircle, ℂ) :=
  ∑ ℓ ∈ Finset.Icc (-(w : ℤ)) (w : ℤ), c ℓ • fourier (T := 1) ℓ

/-- Definitional expansion of `Matrix.bandedLaurentSymbol`. -/
theorem bandedLaurentSymbol_def (w : ℕ) (c : ℤ → ℂ) :
    bandedLaurentSymbol w c =
      ∑ ℓ ∈ Finset.Icc (-(w : ℤ)) (w : ℤ), c ℓ • fourier (T := 1) ℓ := by rfl

/-- Pointwise evaluation of `Matrix.bandedLaurentSymbol`. -/
@[simp]
theorem bandedLaurentSymbol_apply (w : ℕ) (c : ℤ → ℂ) (t : UnitAddCircle) :
    bandedLaurentSymbol w c t =
      ∑ ℓ ∈ Finset.Icc (-(w : ℤ)) (w : ℤ), c ℓ * fourier (T := 1) ℓ t := by
  rw [bandedLaurentSymbol_def]
  simp

private theorem star_fourier_one (ℓ : ℤ) :
    star (fourier (T := 1) ℓ) = fourier (T := 1) (-ℓ) := by
  ext t
  refine QuotientAddGroup.induction_on t fun x ↦ ?_
  simp only [ContinuousMap.star_apply, RCLike.star_def, fourier_coe_apply, Int.cast_neg,
    ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

/-- Pointwise complex conjugation of a banded Laurent symbol reverses and conjugates its
coefficient sequence. -/
@[simp]
theorem star_bandedLaurentSymbol (w : ℕ) (c : ℤ → ℂ) :
    star (bandedLaurentSymbol w c) = bandedLaurentSymbol w (fun k ↦ star (c (-k))) := by
  rw [bandedLaurentSymbol_def, bandedLaurentSymbol_def, star_sum]
  refine Finset.sum_equiv (Equiv.neg ℤ) (fun ℓ ↦ ?_) (fun ℓ _ ↦ ?_)
  · simp only [Finset.mem_Icc, Equiv.neg_apply]; omega
  · simp only [star_smul, star_fourier_one, Equiv.neg_apply, neg_neg]

/-- The `k`-th Fourier coefficient of `Matrix.bandedLaurentSymbol w c` equals `c k` for `|k| ≤ w`
and `0` otherwise. -/
@[simp]
theorem fourierCoeff_bandedLaurentSymbol (w : ℕ) (c : ℤ → ℂ) (k : ℤ) :
    fourierCoeff (bandedLaurentSymbol w c) k = if k.natAbs ≤ w then c k else 0 := by
  have hrep : ∀ f : C(UnitAddCircle, ℂ),
      fourierCoeff f k =
        (fourierBasis (T := 1)).repr
          (ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := 1)) ℂ f) k := fun f ↦ by
    rw [fourierBasis_repr]
    exact congr_fun (fourierCoeff_congr_ae
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1)) f)).symm k
  rw [hrep, bandedLaurentSymbol_def, map_sum, map_sum]
  simp only [lp.coeFn_sum, Finset.sum_apply]
  have hterm : ∀ ℓ ∈ Finset.Icc (-(w : ℤ)) (w : ℤ),
      ((fourierBasis (T := 1)).repr
        (ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := 1)) ℂ
          (c ℓ • fourier (T := 1) ℓ))) k =
        if k = ℓ then c ℓ else 0 := fun ℓ _ ↦ by
    rw [map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← hrep,
      fourierCoeff_fourier, Pi.single_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  have hiff : -(w : ℤ) ≤ k ∧ k ≤ (w : ℤ) ↔ k.natAbs ≤ w := by omega
  simp [Finset.mem_Icc, hiff]

/-- The bounded Toeplitz operator on `TauCeti.HardySpace` generated by
`Matrix.bandedLaurentSymbol w c`. -/
def bandedToeplitzOperator (w : ℕ) (c : ℤ → ℂ) :
    TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.continuousToeplitz (bandedLaurentSymbol w c)

/-- Definitional expansion of `Matrix.bandedToeplitzOperator`. -/
theorem bandedToeplitzOperator_def (w : ℕ) (c : ℤ → ℂ) :
    bandedToeplitzOperator w c = TauCeti.continuousToeplitz (bandedLaurentSymbol w c) := by rfl

/-- The Hilbert-space adjoint of `Matrix.bandedToeplitzOperator w c` is the banded Toeplitz
operator with reversed conjugated coefficients. -/
@[simp]
theorem adjoint_bandedToeplitzOperator (w : ℕ) (c : ℤ → ℂ) :
    ContinuousLinearMap.adjoint (bandedToeplitzOperator w c) =
      bandedToeplitzOperator w (fun k ↦ star (c (-k))) := by
  rw [bandedToeplitzOperator_def, bandedToeplitzOperator_def, TauCeti.adjoint_continuousToeplitz,
    star_bandedLaurentSymbol]

/-- In the orthonormal Hardy basis, the `(i, j)` matrix entry of
`Matrix.bandedToeplitzOperator w c` is `c (i - j)` for `|i - j| ≤ w` and `0` otherwise. -/
theorem inner_hardyBasis_bandedToeplitzOperator_hardyBasis (w : ℕ) (c : ℤ → ℂ) (i j : ℕ) :
    ⟪TauCeti.hardyBasis i, bandedToeplitzOperator w c (TauCeti.hardyBasis j)⟫_ℂ =
      if ((i : ℤ) - j).natAbs ≤ w then c ((i : ℤ) - j) else 0 := by
  rw [bandedToeplitzOperator_def, TauCeti.continuousToeplitz_apply,
    TauCeti.inner_hardyBasis_toeplitz_hardyBasis,
    fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp AddCircle.haarAddCircle _),
    fourierCoeff_bandedLaurentSymbol]

/-- The spectrum of `Matrix.bandedToeplitzOperator w c` is the union of the symbol curve and all
points off the curve around which the symbol has nonzero winding number. -/
theorem spectrum_bandedToeplitzOperator (w : ℕ) (c : ℤ → ℂ) :
    spectrum ℂ (bandedToeplitzOperator w c) =
      Set.range (bandedLaurentSymbol w c) ∪
        {μ : ℂ | (∀ t : UnitAddCircle, bandedLaurentSymbol w c t ≠ μ) ∧
          TauCeti.circleWindingNumber
            (bandedLaurentSymbol w c - ContinuousMap.const UnitAddCircle μ) ≠ 0} := by
  rw [bandedToeplitzOperator_def, TauCeti.spectrum_continuousToeplitz]

end BandedSymbolAndOperator

/-! ### Winding Number of Polynomials Along the Unit Circle -/

section PolynomialWinding

private theorem norm_fourier_one (k : ℤ) (t : UnitAddCircle) :
    ‖fourier (T := 1) k t‖ = 1 := by
  refine QuotientAddGroup.induction_on t fun x ↦ ?_
  rw [fourier_coe_apply]
  have harg : (2 * Real.pi * Complex.I * k * x / (1 : ℝ) : ℂ) =
      ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem exists_fourier_one_eq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t : UnitAddCircle, fourier (T := 1) 1 t = z := by
  refine ⟨((Complex.arg z / (2 * Real.pi) : ℝ) : UnitAddCircle), ?_⟩
  rw [fourier_coe_apply]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hexp : (2 * Real.pi * Complex.I * (1 : ℤ) * ((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ) /
      (1 : ℝ) : ℂ) = (Complex.arg z : ℂ) * Complex.I := by
    push_cast; field_simp [hpi]
  rw [hexp]
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

private theorem circleWindingNumber_fourier_one_sub_const_of_norm_lt {r : ℂ} (hr : ‖r‖ < 1) :
    (∀ t : UnitAddCircle,
        (fourier (T := 1) 1 - ContinuousMap.const UnitAddCircle r) t ≠ 0) ∧
      TauCeti.circleWindingNumber
        (fourier (T := 1) 1 - ContinuousMap.const UnitAddCircle r) = 1 := by
  have hlt : ∀ t : UnitAddCircle,
      ‖(fourier (T := 1) 1 - ContinuousMap.const UnitAddCircle r) t - fourier (T := 1) 1 t‖ <
        ‖fourier (T := 1) 1 t‖ := fun t ↦ by
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, sub_sub_cancel_left, norm_neg,
      norm_fourier_one]
    exact hr
  obtain ⟨hne, hwind⟩ := TauCeti.circleWindingNumber_eq_of_norm_sub_lt hlt
  exact ⟨hne, hwind.trans (TauCeti.circleWindingNumber_fourier 1)⟩

private theorem circleWindingNumber_fourier_one_sub_const_of_one_lt_norm {r : ℂ} (hr : 1 < ‖r‖) :
    (∀ t : UnitAddCircle,
        (fourier (T := 1) 1 - ContinuousMap.const UnitAddCircle r) t ≠ 0) ∧
      TauCeti.circleWindingNumber
        (fourier (T := 1) 1 - ContinuousMap.const UnitAddCircle r) = 0 := by
  have hlt : ∀ t : UnitAddCircle,
      ‖(fourier (T := 1) 1 - ContinuousMap.const UnitAddCircle r) t -
          ContinuousMap.const UnitAddCircle (-r) t‖ <
        ‖ContinuousMap.const UnitAddCircle (-r) t‖ := fun t ↦ by
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, sub_neg_eq_add,
      sub_add_cancel, norm_fourier_one, norm_neg]
    exact hr
  obtain ⟨hne, hwind⟩ := TauCeti.circleWindingNumber_eq_of_norm_sub_lt hlt
  have hnr : (-r : ℂ) ≠ 0 := by
    intro h0
    have : ‖r‖ = 0 := by simpa [h0] using (norm_neg r).symm
    linarith
  exact ⟨hne, hwind.trans (TauCeti.circleWindingNumber_const hnr)⟩

private theorem circleWindingNumber_prod_linear [DecidablePred fun r : ℂ ↦ ‖r‖ < 1]
    (S : Multiset ℂ) (hS : ∀ r ∈ S, ‖r‖ ≠ 1) :
    (∀ t : UnitAddCircle,
        (S.map fun r ↦ fourier (T := 1) 1 - ContinuousMap.const UnitAddCircle r).prod t ≠ 0) ∧
      TauCeti.circleWindingNumber
        (S.map fun r ↦ fourier (T := 1) 1 - ContinuousMap.const UnitAddCircle r).prod =
        ((S.filter (fun r : ℂ ↦ ‖r‖ < 1)).card : ℤ) := by
  induction S using Multiset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ by simp, by simp [TauCeti.circleWindingNumber_one]⟩
  | @cons r S ih =>
    have hr_ne : ‖r‖ ≠ 1 := hS r (Multiset.mem_cons_self r S)
    obtain ⟨hSne, hSwind⟩ := ih (fun x hx ↦ hS x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.map_cons, Multiset.prod_cons]
    rcases lt_or_gt_of_ne hr_ne with hr_lt | hr_gt
    · obtain ⟨hrne, hrwind⟩ := circleWindingNumber_fourier_one_sub_const_of_norm_lt hr_lt
      refine ⟨fun t ↦ mul_ne_zero (hrne t) (hSne t), ?_⟩
      rw [TauCeti.circleWindingNumber_mul hrne hSne, hrwind, hSwind,
        Multiset.filter_cons_of_pos S hr_lt, Multiset.card_cons]
      omega
    · obtain ⟨hrne, hrwind⟩ := circleWindingNumber_fourier_one_sub_const_of_one_lt_norm hr_gt
      refine ⟨fun t ↦ mul_ne_zero (hrne t) (hSne t), ?_⟩
      rw [TauCeti.circleWindingNumber_mul hrne hSne, hrwind, hSwind,
        Multiset.filter_cons_of_neg (p := fun x : ℂ ↦ ‖x‖ < 1) S (not_lt.mpr hr_gt.le)]
      omega

/-- **Argument principle for polynomials on the unit circle**: if `P : Polynomial ℂ` is nonzero
and does not vanish on the unit circle, then the winding number of `t ↦ P.eval (e^{2πit})` equals
the number of roots of `P` (with multiplicity) in the open unit disk `{r : ℂ | ‖r‖ < 1}`. -/
theorem circleWindingNumber_eval_fourier_one [DecidablePred fun r : ℂ ↦ ‖r‖ < 1]
    (P : Polynomial ℂ) (hP : P ≠ 0)
    (hne : ∀ t : UnitAddCircle, P.eval (fourier (T := 1) 1 t) ≠ 0) :
    TauCeti.circleWindingNumber
        ⟨fun t ↦ P.eval (fourier (T := 1) 1 t),
          P.continuous.comp (fourier (T := 1) 1).continuous⟩ =
      ((P.roots.filter (fun r : ℂ ↦ ‖r‖ < 1)).card : ℤ) := by
  have hroots : ∀ r ∈ P.roots, ‖r‖ ≠ 1 := by
    intro r hr hnorm
    obtain ⟨t, ht⟩ := exists_fourier_one_eq_of_norm_eq_one hnorm
    exact hne t (ht.symm ▸ (Polynomial.mem_roots hP).mp hr)
  have hsplit : P = Polynomial.C P.leadingCoeff *
      (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree).symm
  have hprod_eval : ∀ (S : Multiset ℂ) (t : UnitAddCircle),
      ((S.map fun r ↦ Polynomial.X - Polynomial.C r).prod).eval (fourier (T := 1) 1 t) =
        (S.map fun r ↦ fourier (T := 1) 1 - ContinuousMap.const UnitAddCircle r).prod t := by
    intro S t
    induction S using Multiset.induction_on with
    | empty => simp
    | @cons r S ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Multiset.map_cons, Multiset.prod_cons,
        ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply, ih]
  have hmap_eq : (⟨fun t ↦ P.eval (fourier (T := 1) 1 t),
        P.continuous.comp (fourier (T := 1) 1).continuous⟩ : C(UnitAddCircle, ℂ)) =
      ContinuousMap.const UnitAddCircle P.leadingCoeff *
        (P.roots.map fun r ↦ fourier (T := 1) 1 - ContinuousMap.const UnitAddCircle r).prod := by
    ext t
    conv_lhs => rw [hsplit]
    rw [ContinuousMap.coe_mk, Polynomial.eval_mul, Polynomial.eval_C, hprod_eval,
      ContinuousMap.mul_apply, ContinuousMap.const_apply]
  obtain ⟨hSne, hSwind⟩ := circleWindingNumber_prod_linear P.roots hroots
  have hlead : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  rw [hmap_eq, TauCeti.circleWindingNumber_mul (fun _ ↦ hlead) hSne,
    TauCeti.circleWindingNumber_const hlead, zero_add, hSwind]

end PolynomialWinding

/-! ### Reichel--Trefethen Exponential Pseudospectrum Theorem -/

section ReichelTrefethen

private def invLinearSeries (r : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ (-r⁻¹) * (r⁻¹) ^ k

private theorem linear_mul_invLinearSeries {r : ℂ} (hr : r ≠ 0) :
    ((Polynomial.X - Polynomial.C r : Polynomial ℂ) : PowerSeries ℂ) * invLinearSeries r = 1 := by
  ext k
  rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, sub_mul, map_sub]
  cases k with
  | zero =>
    simp [invLinearSeries, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul, hr]
  | succ m =>
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, invLinearSeries,
      PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, pow_succ']
    have hmul : r * ((-r⁻¹) * (r⁻¹ * r⁻¹ ^ m)) = -(r⁻¹ * r⁻¹ ^ m) := by
      calc r * ((-r⁻¹) * (r⁻¹ * r⁻¹ ^ m))
        _ = -(r * r⁻¹) * (r⁻¹ * r⁻¹ ^ m) := by ring
        _ = -(1 : ℂ) * (r⁻¹ * r⁻¹ ^ m) := by rw [mul_inv_cancel₀ hr]
        _ = -(r⁻¹ * r⁻¹ ^ m) := by ring
    rw [hmul]; ring

private theorem prod_linear_mul_prod_invLinearSeries (S : Multiset ℂ)
    (hS : ∀ r ∈ S, r ≠ 0) :
    (((S.map fun r ↦ Polynomial.X - Polynomial.C r).prod : Polynomial ℂ) : PowerSeries ℂ) *
      (S.map invLinearSeries).prod = 1 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons r S ih =>
    have hr : r ≠ 0 := hS r (Multiset.mem_cons_self r S)
    have hS' : ∀ x ∈ S, x ≠ 0 := fun x hx ↦ hS x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Polynomial.coe_mul, mul_mul_mul_comm, linear_mul_invLinearSeries hr, ih hS', one_mul]

private theorem constantCoeff_prod_invLinearSeries_ne_zero (S : Multiset ℂ)
    (hS : ∀ r ∈ S, r ≠ 0) :
    PowerSeries.constantCoeff (S.map invLinearSeries).prod ≠ 0 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons r S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
    exact mul_ne_zero (by simp [invLinearSeries, hS r (Multiset.mem_cons_self r S)])
      (ih fun x hx ↦ hS x (Multiset.mem_cons_of_mem hx))

private theorem norm_coeff_prod_invLinearSeries_le (S : Multiset ℂ) {ρ : ℝ} (hρ : 1 < ρ)
    (hS : ∀ r ∈ S, ρ ≤ ‖r‖) (k : ℕ) :
    ‖PowerSeries.coeff k (S.map invLinearSeries).prod‖ ≤
      (ρ⁻¹) ^ S.card * ((k + 1 : ℝ) ^ S.card) * (ρ⁻¹) ^ k := by
  have hρ_pos : 0 < ρ := by linarith
  have hinv_nonneg : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ_pos.le
  induction S using Multiset.induction_on generalizing k with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, PowerSeries.coeff_one, Multiset.card_zero,
      pow_zero, one_mul]
    split_ifs with hk
    · subst hk; simp
    · simp only [norm_zero]; exact pow_nonneg hinv_nonneg k
  | @cons r S ih =>
    have hr_inv : ‖r‖⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ_pos (hS r (Multiset.mem_cons_self r S))
    have hS' : ∀ x ∈ S, ρ ≤ ‖x‖ := fun x hx ↦ hS x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons, PowerSeries.coeff_mul, Multiset.card_cons]
    calc ‖∑ p ∈ Finset.antidiagonal k,
            PowerSeries.coeff p.1 (invLinearSeries r) *
              PowerSeries.coeff p.2 (S.map invLinearSeries).prod‖
      _ ≤ ∑ p ∈ Finset.antidiagonal k,
            ‖PowerSeries.coeff p.1 (invLinearSeries r)‖ *
              ‖PowerSeries.coeff p.2 (S.map invLinearSeries).prod‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
      _ ≤ ∑ _p ∈ Finset.antidiagonal k,
            (ρ⁻¹) ^ (S.card + 1) * ((k + 1 : ℝ) ^ S.card) * (ρ⁻¹) ^ k := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_add : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
          have hp2_le : p.2 ≤ k := by omega
          have h1 : ‖PowerSeries.coeff p.1 (invLinearSeries r)‖ ≤ ρ⁻¹ * (ρ⁻¹) ^ p.1 := by
            simp only [invLinearSeries, PowerSeries.coeff_mk, norm_mul, norm_neg, norm_inv,
              norm_pow]
            exact mul_le_mul hr_inv (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg r)) hr_inv p.1)
              (pow_nonneg (inv_nonneg.mpr (norm_nonneg r)) p.1) hinv_nonneg
          have h2 : ‖PowerSeries.coeff p.2 (S.map invLinearSeries).prod‖ ≤
              (ρ⁻¹) ^ S.card * ((k + 1 : ℝ) ^ S.card) * (ρ⁻¹) ^ p.2 := by
            refine (ih hS' p.2).trans ?_
            have hbase : (p.2 + 1 : ℝ) ^ S.card ≤ (k + 1 : ℝ) ^ S.card :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hp2_le 1) _
            gcongr
          calc ‖PowerSeries.coeff p.1 (invLinearSeries r)‖ *
                  ‖PowerSeries.coeff p.2 (S.map invLinearSeries).prod‖
            _ ≤ (ρ⁻¹ * (ρ⁻¹) ^ p.1) *
                  ((ρ⁻¹) ^ S.card * ((k + 1 : ℝ) ^ S.card) * (ρ⁻¹) ^ p.2) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = (ρ⁻¹) ^ (S.card + 1) * ((k + 1 : ℝ) ^ S.card) * (ρ⁻¹) ^ (p.1 + p.2) := by
                rw [pow_succ', pow_add]; ring
            _ = (ρ⁻¹) ^ (S.card + 1) * ((k + 1 : ℝ) ^ S.card) * (ρ⁻¹) ^ k := by rw [hp_add]
      _ = (ρ⁻¹) ^ (S.card + 1) * ((k + 1 : ℝ) ^ (S.card + 1)) * (ρ⁻¹) ^ k := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, pow_succ]
          push_cast; ring

private theorem natDegree_prod_linear_le (S : Multiset ℂ) :
    ((S.map fun r ↦ Polynomial.X - Polynomial.C r).prod).natDegree ≤ S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons r S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hdeg : (Polynomial.X - Polynomial.C r).natDegree = 1 := Polynomial.natDegree_X_sub_C r
    exact Polynomial.natDegree_mul_le.trans (by omega)

private theorem fourier_one_pow (k : ℕ) (t : UnitAddCircle) :
    (fourier (T := 1) 1 t) ^ k = fourier (T := 1) (k : ℤ) t := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, fourier_add]

private theorem bandedLaurentSymbol_eq_fourier_mul_eval_poly (w : ℕ) (c' : ℤ → ℂ)
    (t : UnitAddCircle) :
    bandedLaurentSymbol w c' t =
      fourier (T := 1) (-(w : ℤ)) t *
        (∑ j ∈ Finset.range (2 * w + 1),
          Polynomial.C (c' ((j : ℤ) - w)) * Polynomial.X ^ j).eval (fourier (T := 1) 1 t) := by
  rw [bandedLaurentSymbol_apply, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun ℓ _ ↦ (ℓ + w).toNat) ?_ ?_ ?_ ?_
  · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ; simp only [Finset.mem_range]; omega
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hEq; simp only [Finset.mem_Icc] at hℓ₁ hℓ₂; omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    exact ⟨(j : ℤ) - w, by simp only [Finset.mem_Icc]; omega, by omega⟩
  · intro ℓ hℓ
    simp only [Finset.mem_Icc] at hℓ
    have htoNat : (((ℓ + w).toNat : ℕ) : ℤ) = ℓ + w := by omega
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, fourier_one_pow, htoNat, add_sub_cancel_right]
    have hmul : fourier (T := 1) (-(w : ℤ)) t * fourier (T := 1) (ℓ + w) t =
        fourier (T := 1) ℓ t := by
      have hsub : -(w : ℤ) + (ℓ + w) = ℓ := by ring
      rw [← fourier_add, hsub]
    calc c' ℓ * fourier (T := 1) ℓ t
      _ = c' ℓ * (fourier (T := 1) (-(w : ℤ)) t * fourier (T := 1) (ℓ + w) t) := by rw [hmul]
      _ = fourier (T := 1) (-(w : ℤ)) t * (c' ℓ * fourier (T := 1) (ℓ + w) t) := by ring

private theorem bandedLaurentSymbol_shift (w : ℕ) (c : ℤ → ℂ) (z : ℂ) :
    bandedLaurentSymbol w c - ContinuousMap.const UnitAddCircle z =
      bandedLaurentSymbol w (fun k ↦ if k = 0 then c 0 - z else c k) := by
  ext t
  simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, bandedLaurentSymbol_apply]
  have hsplit : (∑ ℓ ∈ Finset.Icc (-(w : ℤ)) (w : ℤ),
        (if ℓ = 0 then c 0 - z else c ℓ) * fourier (T := 1) ℓ t) =
      ∑ ℓ ∈ Finset.Icc (-(w : ℤ)) (w : ℤ),
        (c ℓ * fourier (T := 1) ℓ t - (if ℓ = 0 then z * fourier (T := 1) 0 t else 0)) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    split_ifs with h0
    · subst h0; ring
    · ring
  rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(w : ℤ)) (w : ℤ) := by simp
  simp [h0mem]

private theorem toeplitz_shift (n : ℕ) (c : ℤ → ℂ) (z : ℂ) :
    Matrix.toeplitzOfInt n (fun k ↦ if k = 0 then c 0 - z else c k) =
      Matrix.toeplitzOfInt n c - z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [toeplitzOfInt_apply]
  · have hne : (i : ℤ) - j ≠ 0 := fun h ↦ hij (Fin.ext (by omega))
    simp [toeplitzOfInt_apply, hij, hne]

private theorem toeplitz_conjTranspose (n : ℕ) (c : ℤ → ℂ) :
    (Matrix.toeplitzOfInt n c)ᴴ = Matrix.toeplitzOfInt n (fun k ↦ star (c (-k))) := by
  ext i j
  simp only [conjTranspose_apply, toeplitzOfInt_apply, neg_sub]

private theorem exists_eventually_mem_pseudospectrum_bandedToeplitz_of_winding_neg (w : ℕ)
    (c : ℤ → ℂ) (hc : ∀ k : ℤ, w < k.natAbs → c k = 0) {z : ℂ}
    (hz : ∀ t : UnitAddCircle, bandedLaurentSymbol w c t ≠ z)
    (hwind : TauCeti.circleWindingNumber
      (bandedLaurentSymbol w c - ContinuousMap.const UnitAddCircle z) < 0) :
    ∃ M : ℝ, 1 < M ∧
      ∀ᶠ n : ℕ in Filter.atTop, z ∈ (Matrix.toeplitzOfInt n c).pseudospectrum ((M ^ n)⁻¹) := by
  classical
  let c' : ℤ → ℂ := fun k ↦ if k = 0 then c 0 - z else c k
  have hc' : ∀ k : ℤ, w < k.natAbs → c' k = 0 := fun k hk ↦ by
    have hk0 : k ≠ 0 := by omega
    simp [c', hk0, hc k hk]
  have hsym_eq : bandedLaurentSymbol w c - ContinuousMap.const UnitAddCircle z =
      bandedLaurentSymbol w c' := bandedLaurentSymbol_shift w c z
  have hsym_ne : ∀ t : UnitAddCircle, bandedLaurentSymbol w c' t ≠ 0 := fun t ↦ by
    have ht := DFunLike.congr_fun hsym_eq t
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply] at ht
    rw [← ht]
    exact sub_ne_zero.mpr (hz t)
  let P : Polynomial ℂ :=
    ∑ j ∈ Finset.range (2 * w + 1), Polynomial.C (c' ((j : ℤ) - w)) * Polynomial.X ^ j
  have hP_coeff : ∀ m : ℕ, P.coeff m = if m < 2 * w + 1 then c' ((m : ℤ) - w) else 0 := fun m ↦ by
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp [Polynomial.lcoeff_apply]
  let P_cont : C(UnitAddCircle, ℂ) :=
    ⟨fun t ↦ P.eval (fourier (T := 1) 1 t), P.continuous.comp (fourier (T := 1) 1).continuous⟩
  have hsym_factor : bandedLaurentSymbol w c' = fourier (T := 1) (-(w : ℤ)) * P_cont := by
    ext t; exact bandedLaurentSymbol_eq_fourier_mul_eval_poly w c' t
  have hfourier_ne : ∀ t : UnitAddCircle, fourier (T := 1) (-(w : ℤ)) t ≠ 0 := fun t h0 ↦ by
    have h1 := norm_fourier_one (-(w : ℤ)) t
    rw [h0, norm_zero] at h1; norm_num at h1
  have hP_ne_circle : ∀ t : UnitAddCircle, P.eval (fourier (T := 1) 1 t) ≠ 0 := fun t h0 ↦ by
    have hmul := DFunLike.congr_fun hsym_factor t
    simp only [ContinuousMap.mul_apply, P_cont, ContinuousMap.coe_mk, h0, mul_zero] at hmul
    exact hsym_ne t hmul
  have hP_ne_zero : P ≠ 0 := fun h0 ↦ by have := hP_ne_circle 0; simp [h0] at this
  have hwind_P : TauCeti.circleWindingNumber (bandedLaurentSymbol w c') =
      -(w : ℤ) + ((P.roots.filter (fun r : ℂ ↦ ‖r‖ < 1)).card : ℤ) := by
    rw [hsym_factor, TauCeti.circleWindingNumber_mul hfourier_ne hP_ne_circle,
      TauCeti.circleWindingNumber_fourier,
      circleWindingNumber_eval_fourier_one P hP_ne_zero hP_ne_circle]
  let S_lt : Multiset ℂ := P.roots.filter (fun r : ℂ ↦ ‖r‖ < 1)
  let S_gt : Multiset ℂ := P.roots.filter (fun r : ℂ ↦ 1 < ‖r‖)
  have hlt_w : S_lt.card < w := by
    rw [hsym_eq, hwind_P] at hwind; dsimp only [S_lt]; omega
  have hroots_ne_one : ∀ r ∈ P.roots, ‖r‖ ≠ 1 := fun r hr hnorm ↦ by
    obtain ⟨t, ht⟩ := exists_fourier_one_eq_of_norm_eq_one hnorm
    exact hP_ne_circle t (ht.symm ▸ (Polynomial.mem_roots hP_ne_zero).mp hr)
  have hroots_split : P.roots = S_lt + S_gt := by
    have hfilt : P.roots.filter (fun r : ℂ ↦ ¬ ‖r‖ < 1) = S_gt := by
      refine Multiset.filter_congr fun r hr ↦ ?_
      have hne := hroots_ne_one r hr
      exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) hne.symm, fun h ↦ not_lt.mpr h.le⟩
    rw [← hfilt]
    exact (Multiset.filter_add_not (fun r : ℂ ↦ ‖r‖ < 1) P.roots).symm
  have hSgt_gt : ∀ r ∈ S_gt, 1 < ‖r‖ := fun r hr ↦ (Multiset.mem_filter.mp hr).2
  have hSgt_ne_zero : ∀ r ∈ S_gt, r ≠ 0 := fun r hr h0 ↦ by
    have h := hSgt_gt r hr; rw [h0, norm_zero] at h; linarith
  let P_lt : Polynomial ℂ := (S_lt.map fun r ↦ Polynomial.X - Polynomial.C r).prod
  let P_gt : Polynomial ℂ := (S_gt.map fun r ↦ Polynomial.X - Polynomial.C r).prod
  have hP_decomp : P = (Polynomial.C P.leadingCoeff * P_lt) * P_gt := by
    have hsplit : P = Polynomial.C P.leadingCoeff *
        (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod :=
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        IsAlgClosed.card_roots_eq_natDegree).symm
    conv_lhs => rw [hsplit]
    rw [hroots_split, Multiset.map_add, Multiset.prod_add, mul_assoc]
  let V : PowerSeries ℂ := (S_gt.map invLinearSeries).prod
  have hPV : (P : PowerSeries ℂ) * V =
      ((Polynomial.C P.leadingCoeff * P_lt : Polynomial ℂ) : PowerSeries ℂ) := by
    conv_lhs => rw [hP_decomp]
    rw [Polynomial.coe_mul, mul_assoc,
      prod_linear_mul_prod_invLinearSeries S_gt hSgt_ne_zero, mul_one]
  let u : ℕ → ℂ := fun k ↦ PowerSeries.coeff k V
  have hu0_pos : 0 < ‖u 0‖ := norm_pos_iff.mpr <| by
    change PowerSeries.coeff 0 V ≠ 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact constantCoeff_prod_invLinearSeries_ne_zero S_gt hSgt_ne_zero
  have hdeg_lt : (Polynomial.C P.leadingCoeff * P_lt).natDegree < w :=
    (Polynomial.natDegree_C_mul_le _ _).trans_lt ((natDegree_prod_linear_le S_lt).trans_lt hlt_w)
  have hrec : ∀ j : ℕ,
      ∑ ℓ ∈ (Finset.Icc (-(w : ℤ)) (w : ℤ)).filter (fun ℓ ↦ 0 ≤ (j : ℤ) - ℓ),
        c' ℓ * u ((j : ℤ) - ℓ).toNat = 0 := by
    intro j
    have hcoeff0 : PowerSeries.coeff (j + w) ((P : PowerSeries ℂ) * V) = 0 := by
      rw [hPV, Polynomial.coeff_coe]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [PowerSeries.coeff_mul] at hcoeff0
    have hsum_eq :
        ∑ p ∈ Finset.antidiagonal (j + w), PowerSeries.coeff p.1 (P : PowerSeries ℂ) * u p.2 =
          ∑ ℓ ∈ (Finset.Icc (-(w : ℤ)) (w : ℤ)).filter (fun ℓ ↦ 0 ≤ (j : ℤ) - ℓ),
            c' ℓ * u ((j : ℤ) - ℓ).toNat := by
      have hfilt :
          ∑ p ∈ Finset.antidiagonal (j + w), PowerSeries.coeff p.1 (P : PowerSeries ℂ) * u p.2 =
            ∑ p ∈ (Finset.antidiagonal (j + w)).filter (fun p : ℕ × ℕ ↦ p.1 < 2 * w + 1),
              c' ((p.1 : ℤ) - w) * u p.2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Polynomial.coeff_coe, hP_coeff]; split_ifs <;> simp
      rw [hfilt]
      refine Finset.sum_bij (fun p _ ↦ (p.1 : ℤ) - w) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_Icc] at hp ⊢; omega
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp₁ hp₂
        ext <;> omega
      · intro ℓ hℓ
        simp only [Finset.mem_filter, Finset.mem_Icc] at hℓ
        exact ⟨((ℓ + w).toNat, ((j : ℤ) - ℓ).toNat),
          by simp only [Finset.mem_filter, Finset.mem_antidiagonal]; omega, by omega⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        congr 2; omega
    rw [← hsum_eq]; exact hcoeff0
  obtain ⟨ρ, hρ_gt, hρ_le⟩ : ∃ ρ : ℝ, 1 < ρ ∧ ∀ r ∈ S_gt, ρ ≤ ‖r‖ := by
    by_cases hne : S_gt.toFinset.Nonempty
    · obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := Finset.exists_min_image S_gt.toFinset (fun r : ℂ ↦ ‖r‖) hne
      have hr₀ : r₀ ∈ S_gt := Multiset.mem_toFinset.mp hr₀_mem
      exact ⟨‖r₀‖, hSgt_gt r₀ hr₀, fun r hr ↦ hr₀_min r (Multiset.mem_toFinset.mpr hr)⟩
    · exact ⟨2, by norm_num, fun r hr ↦ absurd ⟨r, Multiset.mem_toFinset.mpr hr⟩ hne⟩
  have hρ_pos : 0 < ρ := by linarith
  have hρ_inv_pos : 0 < ρ⁻¹ := inv_pos.mpr hρ_pos
  have hρ_inv_lt_one : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ_gt
  let d : ℕ := S_gt.card
  let C₀ : ℝ := (ρ⁻¹) ^ d
  have hC₀_nonneg : 0 ≤ C₀ := pow_nonneg hρ_inv_pos.le d
  have hu_bound : ∀ k : ℕ, ‖u k‖ ≤ C₀ * ((k + 1 : ℝ) ^ d) * (ρ⁻¹) ^ k := fun k ↦
    norm_coeff_prod_invLinearSeries_le S_gt hρ_gt hρ_le k
  let B : ℝ := (∑ ℓ ∈ Finset.Icc (-(w : ℤ)) (w : ℤ), ‖c' ℓ‖) * C₀
  have hB_nonneg : 0 ≤ B := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hC₀_nonneg
  let M : ℝ := (1 + ρ) / 2
  have hM_gt : 1 < M := by dsimp [M]; linarith
  have hM_lt : M < ρ := by dsimp [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hq_nonneg : 0 ≤ M / ρ := div_nonneg hM_pos.le hρ_pos.le
  have hq_lt_one : M / ρ < 1 := (div_lt_one hρ_pos).mpr hM_lt
  have hq_pos : 0 < M / ρ := div_pos hM_pos hρ_pos
  have htend : Tendsto
      (fun n : ℕ ↦ (‖u 0‖⁻¹ * B) * ((n + w + 1 : ℕ) : ℝ) ^ (d + 1) * (M / ρ) ^ n)
      atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ ↦ ((n + (w + 1) : ℕ) : ℝ) ^ (d + 1) *
        (M / ρ) ^ (n + (w + 1))) atTop (𝓝 0) :=
      (tendsto_pow_const_mul_const_pow_of_lt_one (d + 1) hq_nonneg hq_lt_one).comp
        (tendsto_add_atTop_nat (w + 1))
    have hconst : Tendsto (fun n : ℕ ↦ ((‖u 0‖⁻¹ * B) * ((M / ρ) ^ (w + 1))⁻¹) *
        (((n + (w + 1) : ℕ) : ℝ) ^ (d + 1) * (M / ρ) ^ (n + (w + 1)))) atTop (𝓝 0) := by
      simpa using hshift.const_mul ((‖u 0‖⁻¹ * B) * ((M / ρ) ^ (w + 1))⁻¹)
    refine hconst.congr fun n ↦ ?_
    have hpow_ne : (M / ρ) ^ (w + 1) ≠ 0 := pow_ne_zero _ hq_pos.ne'
    have hpow : (M / ρ) ^ (n + (w + 1)) = (M / ρ) ^ n * (M / ρ) ^ (w + 1) := pow_add _ _ _
    have hadd : n + (w + 1) = n + w + 1 := by omega
    rw [hpow, hadd]
    field_simp [hpow_ne]
  have hev_lt : ∀ᶠ n : ℕ in atTop,
      (‖u 0‖⁻¹ * B) * ((n + w + 1 : ℕ) : ℝ) ^ (d + 1) * (M / ρ) ^ n < 1 :=
    (tendsto_order.mp htend).2 1 zero_lt_one
  refine ⟨M, hM_gt, ?_⟩
  filter_upwards [hev_lt, eventually_ge_atTop 1] with n hn_lt hn_pos
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun k : Fin n ↦ u k.1)
  have hv_norm_ge : ‖u 0‖ ≤ ‖v‖ := by
    have h0 : v ⟨0, hn_pos⟩ = u 0 := rfl
    rw [← h0]; exact PiLp.norm_apply_le v ⟨0, hn_pos⟩
  have hv_norm_pos : 0 < ‖v‖ := hu0_pos.trans_le hv_norm_ge
  let y : EuclideanSpace ℂ (Fin n) := (Matrix.toeplitzOfInt n c').toEuclideanLin v
  have hy_coord : ∀ j : Fin n,
      y j = - ∑ ℓ ∈ (Finset.Icc (-(w : ℤ)) (w : ℤ)).filter (fun ℓ ↦ (n : ℤ) ≤ (j : ℤ) - ℓ),
        c' ℓ * u ((j : ℤ) - ℓ).toNat := by
    intro j
    have hyj : y j = ∑ k : Fin n, c' ((j : ℤ) - k) * u k.1 := by
      change ((Matrix.toeplitzOfInt n c') *ᵥ (fun k : Fin n ↦ u k.1)) j = _
      simp [mulVec, dotProduct, toeplitzOfInt_apply]
    let I := Finset.Icc (-(w : ℤ)) (w : ℤ)
    have hsplit_rec :
        (∑ ℓ ∈ I.filter (fun ℓ ↦ 0 ≤ (j : ℤ) - ℓ ∧ (j : ℤ) - ℓ < (n : ℤ)),
            c' ℓ * u ((j : ℤ) - ℓ).toNat) +
          (∑ ℓ ∈ I.filter (fun ℓ ↦ (n : ℤ) ≤ (j : ℤ) - ℓ),
            c' ℓ * u ((j : ℤ) - ℓ).toNat) = 0 := by
      have hdisj : Disjoint
          (I.filter (fun ℓ ↦ 0 ≤ (j : ℤ) - ℓ ∧ (j : ℤ) - ℓ < (n : ℤ)))
          (I.filter (fun ℓ ↦ (n : ℤ) ≤ (j : ℤ) - ℓ)) := by
        rw [Finset.disjoint_left]
        intro ℓ h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      have hunion :
          I.filter (fun ℓ ↦ 0 ≤ (j : ℤ) - ℓ ∧ (j : ℤ) - ℓ < (n : ℤ)) ∪
          I.filter (fun ℓ ↦ (n : ℤ) ≤ (j : ℤ) - ℓ) =
          I.filter (fun ℓ ↦ 0 ≤ (j : ℤ) - ℓ) := by
        ext ℓ; simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← Finset.sum_union hdisj, hunion]; exact hrec j.1
    have hmain_eq :
        ∑ k : Fin n, c' ((j : ℤ) - k) * u k.1 =
          ∑ ℓ ∈ I.filter (fun ℓ ↦ 0 ≤ (j : ℤ) - ℓ ∧ (j : ℤ) - ℓ < (n : ℤ)),
            c' ℓ * u ((j : ℤ) - ℓ).toNat := by
      have hfilt :
          ∑ k : Fin n, c' ((j : ℤ) - k) * u k.1 =
            ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ((j : ℤ) - k).natAbs ≤ w),
              c' ((j : ℤ) - k) * u k.1 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · rfl
        · rw [hc' _ (not_le.mp hk), zero_mul]
      rw [hfilt]
      refine Finset.sum_bij (fun k _ ↦ (j : ℤ) - k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ hEq; exact Fin.ext (by omega)
      · intro ℓ hℓ
        simp only [I, Finset.mem_filter, Finset.mem_Icc] at hℓ
        refine ⟨⟨((j : ℤ) - ℓ).toNat, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · change (j : ℤ) - (((j : ℤ) - ℓ).toNat : ℕ) = ℓ; omega
      · intro k _; congr 2; omega
    rw [hyj, hmain_eq]
    exact eq_neg_of_add_eq_zero_left hsplit_rec
  have hy_coord_bound : ∀ j : Fin n,
      ‖y j‖ ≤ B * ((n + w + 1 : ℕ) : ℝ) ^ d * (ρ⁻¹) ^ n := by
    intro j
    rw [hy_coord j, norm_neg]
    calc ‖∑ ℓ ∈ (Finset.Icc (-(w : ℤ)) (w : ℤ)).filter (fun ℓ ↦ (n : ℤ) ≤ (j : ℤ) - ℓ),
            c' ℓ * u ((j : ℤ) - ℓ).toNat‖
      _ ≤ ∑ ℓ ∈ (Finset.Icc (-(w : ℤ)) (w : ℤ)).filter (fun ℓ ↦ (n : ℤ) ≤ (j : ℤ) - ℓ),
            ‖c' ℓ‖ * ‖u ((j : ℤ) - ℓ).toNat‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
      _ ≤ ∑ ℓ ∈ (Finset.Icc (-(w : ℤ)) (w : ℤ)).filter (fun ℓ ↦ (n : ℤ) ≤ (j : ℤ) - ℓ),
            ‖c' ℓ‖ * (C₀ * ((n + w + 1 : ℕ) : ℝ) ^ d * (ρ⁻¹) ^ n) := by
          refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_Icc] at hℓ
          have hge_n : n ≤ ((j : ℤ) - ℓ).toNat := by omega
          have hle_nw : ((j : ℤ) - ℓ).toNat ≤ n + w := by omega
          have hu_le : ‖u ((j : ℤ) - ℓ).toNat‖ ≤ C₀ * ((n + w + 1 : ℕ) : ℝ) ^ d * (ρ⁻¹) ^ n := by
            refine (hu_bound ((j : ℤ) - ℓ).toNat).trans ?_
            have h1 : (((j : ℤ) - ℓ).toNat + 1 : ℝ) ^ d ≤ ((n + w + 1 : ℕ) : ℝ) ^ d :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hle_nw 1) d
            have h2 : (ρ⁻¹) ^ ((j : ℤ) - ℓ).toNat ≤ (ρ⁻¹) ^ n :=
              pow_le_pow_of_le_one hρ_inv_pos.le hρ_inv_lt_one.le hge_n
            gcongr
          exact mul_le_mul_of_nonneg_left hu_le (norm_nonneg _)
      _ ≤ ∑ ℓ ∈ Finset.Icc (-(w : ℤ)) (w : ℤ),
            ‖c' ℓ‖ * (C₀ * ((n + w + 1 : ℕ) : ℝ) ^ d * (ρ⁻¹) ^ n) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity
      _ = B * ((n + w + 1 : ℕ) : ℝ) ^ d * (ρ⁻¹) ^ n := by
          rw [← Finset.sum_mul]; dsimp only [B]; ring
  have hy_norm_le : ‖y‖ ≤ B * ((n + w + 1 : ℕ) : ℝ) ^ (d + 1) * (ρ⁻¹) ^ n := by
    have hsq : ‖y‖ ^ 2 ≤ (B * ((n + w + 1 : ℕ) : ℝ) ^ (d + 1) * (ρ⁻¹) ^ n) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ j : Fin n, ‖y j‖ ^ 2
        _ ≤ ∑ _j : Fin n, (B * ((n + w + 1 : ℕ) : ℝ) ^ d * (ρ⁻¹) ^ n) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hy_coord_bound j) 2
        _ = (n : ℝ) * (B * ((n + w + 1 : ℕ) : ℝ) ^ d * (ρ⁻¹) ^ n) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n + w + 1 : ℕ) : ℝ) ^ 2 * (B * ((n + w + 1 : ℕ) : ℝ) ^ d * (ρ⁻¹) ^ n) ^ 2 := by
            have hn_le : (n : ℝ) ≤ ((n + w + 1 : ℕ) : ℝ) ^ 2 := by
              exact_mod_cast (by nlinarith : n ≤ (n + w + 1) ^ 2)
            gcongr
        _ = (B * ((n + w + 1 : ℕ) : ℝ) ^ (d + 1) * (ρ⁻¹) ^ n) ^ 2 := by
            rw [pow_succ]; ring
    exact le_of_sq_le_sq hsq (by positivity)
  rw [mem_pseudospectrum_iff_exists_norm_one]
  refine ⟨inv_pos.mpr (pow_pos hM_pos n), ((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm_pos.le),
      inv_mul_cancel₀ hv_norm_pos.ne']
  · have hlin : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.toeplitzOfInt n c).toEuclideanLin
        (((‖v‖⁻¹ : ℝ) : ℂ) • v) = -(((‖v‖⁻¹ : ℝ) : ℂ) • y) := by
      have hneg : z • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.toeplitzOfInt n c =
          -(Matrix.toeplitzOfInt n c') := by
        rw [toeplitz_shift, neg_sub]
      rw [hneg, map_neg, LinearMap.neg_apply, map_smul]
    rw [hlin, norm_neg, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hv_norm_pos.le)]
    have hstep1 : ‖v‖⁻¹ * ‖y‖ ≤
        (‖u 0‖⁻¹ * B) * ((n + w + 1 : ℕ) : ℝ) ^ (d + 1) * (ρ⁻¹) ^ n := by
      have hinv_le : ‖v‖⁻¹ ≤ ‖u 0‖⁻¹ := inv_anti₀ hu0_pos hv_norm_ge
      calc ‖v‖⁻¹ * ‖y‖
        _ ≤ ‖u 0‖⁻¹ * (B * ((n + w + 1 : ℕ) : ℝ) ^ (d + 1) * (ρ⁻¹) ^ n) :=
            mul_le_mul hinv_le hy_norm_le (norm_nonneg _) (inv_nonneg.mpr hu0_pos.le)
        _ = (‖u 0‖⁻¹ * B) * ((n + w + 1 : ℕ) : ℝ) ^ (d + 1) * (ρ⁻¹) ^ n := by ring
    refine hstep1.trans_lt ?_
    have hM_pow_pos : 0 < M ^ n := pow_pos hM_pos n
    rw [← one_div (M ^ n), lt_div_iff₀ hM_pow_pos]
    calc (‖u 0‖⁻¹ * B) * ((n + w + 1 : ℕ) : ℝ) ^ (d + 1) * (ρ⁻¹) ^ n * M ^ n
      _ = (‖u 0‖⁻¹ * B) * ((n + w + 1 : ℕ) : ℝ) ^ (d + 1) * (M / ρ) ^ n := by
          rw [div_eq_mul_inv, mul_pow]; ring
      _ < 1 := hn_lt

/-- **Reichel--Trefethen exponential pseudospectrum theorem**: for a banded Toeplitz sequence
`c : ℤ → ℂ` with bandwidth `w` and any `z : ℂ` off the symbol curve around which the Laurent
symbol has nonzero winding number, there exists `M > 1` such that `z` belongs to the
`(M ^ n)⁻¹`-pseudospectrum of `Matrix.toeplitzOfInt n c` for all sufficiently large `n`. -/
theorem exists_eventually_mem_pseudospectrum_bandedToeplitz (w : ℕ) (c : ℤ → ℂ)
    (hc : ∀ k : ℤ, w < k.natAbs → c k = 0) {z : ℂ}
    (hz : ∀ t : UnitAddCircle, bandedLaurentSymbol w c t ≠ z)
    (hwind : TauCeti.circleWindingNumber
      (bandedLaurentSymbol w c - ContinuousMap.const UnitAddCircle z) ≠ 0) :
    ∃ M : ℝ, 1 < M ∧
      ∀ᶠ n : ℕ in Filter.atTop, z ∈ (Matrix.toeplitzOfInt n c).pseudospectrum ((M ^ n)⁻¹) := by
  rcases lt_or_gt_of_ne hwind with hneg | hpos
  · exact exists_eventually_mem_pseudospectrum_bandedToeplitz_of_winding_neg w c hc hz hneg
  · let cStar : ℤ → ℂ := fun k ↦ star (c (-k))
    have hcStar : ∀ k : ℤ, w < k.natAbs → cStar k = 0 := fun k hk ↦ by
      simp [cStar, hc (-k) (by simpa using hk)]
    have hzStar : ∀ t : UnitAddCircle, bandedLaurentSymbol w cStar t ≠ star z := fun t hEq ↦ by
      have hstar := DFunLike.congr_fun (star_bandedLaurentSymbol w c) t
      simp only [ContinuousMap.star_apply] at hstar
      rw [← hstar] at hEq
      exact hz t (star_injective hEq)
    have hsub_star :
        bandedLaurentSymbol w cStar - ContinuousMap.const UnitAddCircle (star z) =
          star (bandedLaurentSymbol w c - ContinuousMap.const UnitAddCircle z) := by
      ext t
      have hstar := DFunLike.congr_fun (star_bandedLaurentSymbol w c) t
      simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply,
        ContinuousMap.star_apply] at hstar ⊢
      rw [← hstar, star_sub]
    have hne_sub : ∀ t : UnitAddCircle,
        (bandedLaurentSymbol w c - ContinuousMap.const UnitAddCircle z) t ≠ 0 := fun t ↦ by
      simpa using sub_ne_zero.mpr (hz t)
    have hwindStar : TauCeti.circleWindingNumber
        (bandedLaurentSymbol w cStar - ContinuousMap.const UnitAddCircle (star z)) < 0 := by
      rw [hsub_star, TauCeti.circleWindingNumber_star hne_sub]
      omega
    obtain ⟨M, hM, hev⟩ := exists_eventually_mem_pseudospectrum_bandedToeplitz_of_winding_neg
      w cStar hcStar hzStar hwindStar
    refine ⟨M, hM, ?_⟩
    filter_upwards [hev] with n hn
    rw [mem_pseudospectrum_iff_star_mem_conjTranspose, toeplitz_conjTranspose]
    exact hn

/-- **Exponential resolvent growth for banded Toeplitz matrices**: under the hypotheses of
`Matrix.exists_eventually_mem_pseudospectrum_bandedToeplitz`, there exists `M > 1` such that for
all sufficiently large `n`, either `z ∈ spectrum ℂ (Matrix.toeplitzOfInt n c)` or the Euclidean `ℓ²`
operator norm of the resolvent satisfies `M ^ n < ‖(z • 1 - Matrix.toeplitzOfInt n c)⁻¹‖`. -/
theorem exists_eventually_resolvent_norm_ge_pow_bandedToeplitz (w : ℕ) (c : ℤ → ℂ)
    (hc : ∀ k : ℤ, w < k.natAbs → c k = 0) {z : ℂ}
    (hz : ∀ t : UnitAddCircle, bandedLaurentSymbol w c t ≠ z)
    (hwind : TauCeti.circleWindingNumber
      (bandedLaurentSymbol w c - ContinuousMap.const UnitAddCircle z) ≠ 0) :
    ∃ M : ℝ, 1 < M ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        z ∈ spectrum ℂ (Matrix.toeplitzOfInt n c) ∨
          M ^ n < ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.toeplitzOfInt n c)⁻¹‖ := by
  obtain ⟨M, hM, hev⟩ :=
    exists_eventually_mem_pseudospectrum_bandedToeplitz w c hc hz hwind
  refine ⟨M, hM, ?_⟩
  filter_upwards [hev] with n hn
  rw [mem_pseudospectrum_iff, inv_inv] at hn
  exact hn.2

end ReichelTrefethen

end Matrix
