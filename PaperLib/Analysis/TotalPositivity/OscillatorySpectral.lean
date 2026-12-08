module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.PluckerConvexHull
public import PaperLib.Analysis.TotalPositivity.BidiagonalOscillatory
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import PaperLib.LinearAlgebra.Matrix.SingularValueLimit
import PaperLib.LinearAlgebra.Matrix.SymmetricMetzler
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Spectral Theory of Oscillatory Matrices and Oriented Plücker Positivity

This module establishes the Gantmacher–Krein simple positive spectrum theorem, biorthogonal
real diagonalizability, strict sign constancy of leading compound Plücker vectors, and oriented
Plücker-positive spectral decompositions for real oscillatory matrices, entirely under standard
Lean axioms.

## Main declarations

* Gantmacher–Krein simple positive spectrum:
  `Matrix.exists_strictAnti_pos_charpoly_of_compoundMatrix_isPrimitive`,
  `Matrix.exists_strictAnti_pos_charpoly_of_compoundMatrix_isIrreducible_diag_pos`,
  `Matrix.IsOscillatory.exists_strictAnti_pos_charpoly`.
* Real diagonalizability and biorthogonal spectral decompositions:
  `Matrix.IsOscillatory.exists_spectral_decomposition`,
  `Matrix.exists_spectral_decomposition_finPosBidiagProd`.
* Leading Plücker sign constancy and oriented spectral decompositions:
  `Matrix.IsOscillatory.exists_pluckerVec_pos_or_neg`,
  `Matrix.IsOscillatory.exists_oriented_spectral_decomposition`.
* Concrete witnesses:
  `Matrix.exists_finPosBidiagProd_oscillatory_fin_two`,
  `Matrix.exists_finPosBidiagProd_oscillatory_not_totallyPositive_fin_three`.

## References

* F. R. Gantmacher and M. G. Krein, *Oscillation Matrices and Kernels and Small Vibrations
  of Mechanical Systems*, Revised ed., AMS Chelsea Publishing, 2002.
* S. M. Fallat and C. R. Johnson, *Totally Nonnegative Matrices*, Princeton University Press,
  2011.
-/

public section

open scoped Matrix BigOperators
open TauCeti.AlgebraicGeometry.KempfFlag

namespace Matrix

/-! ### 1. The Gantmacher–Krein simple positive spectrum theorem -/

section GantmacherKrein

open Polynomial

private lemma eval_charpoly_eq_det {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (M : Matrix ι ι K) (r : K) : M.charpoly.eval r = (r • (1 : Matrix ι ι K) - M).det := by
  have heval : M.charpoly.eval r = (M.charmatrix.map (evalRingHom r)).det := by
    rw [charpoly]; exact RingHom.map_det (evalRingHom r) M.charmatrix
  rw [heval]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [charmatrix]
  · simp [charmatrix, hij]

private lemma mem_spectrum_of_isRoot_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {z : ℂ} (hz : M.charpoly.IsRoot z) : z ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff]
  intro hunit
  have hdet_unit : IsUnit (algebraMap ℂ (Matrix ι ι ℂ) z - M).det :=
    (isUnit_iff_isUnit_det _).mp hunit
  have hdet_zero : (algebraMap ℂ (Matrix ι ι ℂ) z - M).det = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, ← eval_charpoly_eq_det]; exact hz
  rw [hdet_zero] at hdet_unit
  exact not_isUnit_zero hdet_unit

private lemma charpoly_compoundMatrix_map_ofReal_eq_prod {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (hT : (star U * A.map Complex.ofReal * U).IsUpperTriangular)
    (σ : Equiv.Perm (Fin n)) :
    ((compoundMatrix k A).map Complex.ofReal).charpoly =
      ∏ I : PluckerIdx n k,
        (X - C (∏ x ∈ I.1, (star U * A.map Complex.ofReal * U) (σ x) (σ x))) := by
  set Aℂ : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  set T : Matrix (Fin n) (Fin n) ℂ := star U * Aℂ * U
  have hUk : compoundMatrix k U ∈ unitaryGroup (PluckerIdx n k) ℂ :=
    pluckerCompoundMatrix_mem_unitaryGroup k hU
  have hstar_comp : star (compoundMatrix k U) = compoundMatrix k (star U) := by
    rw [star_eq_conjTranspose, pluckerCompoundMatrix_conjTranspose, ← star_eq_conjTranspose]
  have hT_comp : compoundMatrix k T =
      star (compoundMatrix k U) * compoundMatrix k Aℂ * compoundMatrix k U := by
    rw [hstar_comp, ← compoundMatrix_mul, ← compoundMatrix_mul]
  have hcp_eq : (compoundMatrix k Aℂ).charpoly = (compoundMatrix k T).charpoly := by
    rw [hT_comp, charpoly_mul_comm, ← Matrix.mul_assoc,
      mem_unitaryGroup_iff.mp hUk, Matrix.one_mul]
  have hmap : (compoundMatrix k A).map Complex.ofReal = compoundMatrix k Aℂ := by
    change (compoundMatrix k A).map Complex.ofRealHom = compoundMatrix k (A.map Complex.ofRealHom)
    exact compoundMatrix_map k Complex.ofRealHom A
  rw [hmap, hcp_eq, charpoly_compoundMatrix_of_isUpperTriangular hT]
  let e : PluckerIdx n k ≃ PluckerIdx n k :=
    { toFun := fun I ↦ ⟨I.1.map σ.toEmbedding, by simp [I.2]⟩
      invFun := fun I ↦ ⟨I.1.map σ.symm.toEmbedding, by simp [I.2]⟩
      left_inv := fun I ↦ Subtype.ext (by ext x; simp)
      right_inv := fun I ↦ Subtype.ext (by ext x; simp) }
  refine (Fintype.prod_equiv e _ _ fun I ↦ ?_).symm
  simp [e, Finset.prod_map]

private lemma fin_le_emb {n k : ℕ} (I : PluckerIdx n k) (r : Fin k) : r.1 ≤ (I.emb r).1 := by
  obtain ⟨m, hm⟩ := r
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hprev : m ≤ (I.emb ⟨m, by omega⟩).1 := ih (by omega)
    have hlt : (I.emb ⟨m, by omega⟩).1 < (I.emb ⟨m + 1, hm⟩).1 :=
      I.emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    dsimp only; omega

private lemma prod_norm_le_prefix {n k : ℕ} (hkn : k ≤ n) {ν : Fin n → ℂ}
    (hanti : Antitone fun i : Fin n ↦ ‖ν i‖) (I : PluckerIdx n k) :
    ∏ x ∈ I.1, ‖ν x‖ ≤ ∏ j : Fin k, ‖ν (Fin.castLE hkn j)‖ := by
  have himg : Finset.univ.image I.emb = I.1 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    change x ∈ Set.range I.emb ↔ x ∈ (I.1 : Set (Fin n))
    rw [PluckerIdx.range_emb]
  rw [← himg, Finset.prod_image (fun _ _ _ _ h ↦ I.emb.injective h)]
  refine Finset.prod_le_prod₀ (fun r _ ↦ norm_nonneg _) fun r _ ↦ ?_
  exact hanti (Fin.mk_le_mk.mpr (fin_le_emb I r))

private def prefixPlucker {n k : ℕ} (hkn : k ≤ n) : PluckerIdx n k :=
  ⟨Finset.univ.image (Fin.castLE hkn), by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hkn), Finset.card_univ,
      Fintype.card_fin]⟩

private lemma prefixPlucker_emb {n k : ℕ} (hkn : k ≤ n) (r : Fin k) :
    (prefixPlucker hkn).emb r = Fin.castLE hkn r := by
  have hlt : ∀ j : Fin k, ((prefixPlucker hkn).emb j).1 < k := fun j ↦ by
    have hmem := (prefixPlucker hkn).emb_mem j
    simp only [prefixPlucker, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    obtain ⟨a, ha⟩ := hmem
    have : a.1 = ((prefixPlucker hkn).emb j).1 := congrArg Fin.val ha
    omega
  have hle : r.1 ≤ ((prefixPlucker hkn).emb r).1 := fin_le_emb (prefixPlucker hkn) r
  have hge : ((prefixPlucker hkn).emb r).1 ≤ r.1 := by
    by_contra hgt; push Not at hgt
    have hstep : ∀ d : ℕ, (hd : r.1 + d < k) →
        r.1 + d + 1 ≤ ((prefixPlucker hkn).emb ⟨r.1 + d, hd⟩).1 := by
      intro d; induction d with
      | zero =>
        intro hd
        rw [show (⟨r.1 + 0, hd⟩ : Fin k) = r from Fin.ext (Nat.add_zero r.1)]; omega
      | succ d ih =>
        intro hd; have hprev := ih (by omega)
        have hlt_emb : ((prefixPlucker hkn).emb ⟨r.1 + d, by omega⟩).1 <
            ((prefixPlucker hkn).emb ⟨r.1 + (d + 1), hd⟩).1 :=
          (prefixPlucker hkn).emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
        omega
    have hlast := hstep (k - 1 - r.1) (by omega)
    have hlt_last := hlt ⟨r.1 + (k - 1 - r.1), by omega⟩
    omega
  exact Fin.ext (le_antisymm hge hle)

private lemma prod_prefixPlucker {n k : ℕ} (hkn : k ≤ n) (f : Fin n → ℂ) :
    ∏ x ∈ (prefixPlucker hkn).1, f x = ∏ j : Fin k, f (Fin.castLE hkn j) :=
  Finset.prod_image fun _ _ _ _ h ↦ Fin.castLE_injective hkn h

private def swapLastFun {n k : ℕ} (hkn : k < n) (j : Fin k) : Fin n :=
  if j.1 + 1 = k then ⟨k, hkn⟩ else ⟨j.1, by omega⟩

private lemma swapLastFun_injective {n k : ℕ} (hkn : k < n) :
    Function.Injective (swapLastFun hkn) := by
  intro a b hab
  simp only [swapLastFun] at hab
  split_ifs at hab with ha hb hb
  · exact Fin.ext (by omega)
  · have : k = b.1 := congrArg Fin.val hab; omega
  · have : a.1 = k := congrArg Fin.val hab; omega
  · exact Fin.ext (by simpa using congrArg Fin.val hab)

private def swapLastPrefixPlucker {n k : ℕ} (hkn : k < n) : PluckerIdx n k :=
  ⟨Finset.univ.image (swapLastFun hkn), by
    rw [Finset.card_image_of_injective _ (swapLastFun_injective hkn), Finset.card_univ,
      Fintype.card_fin]⟩

private lemma swapLastPrefixPlucker_ne_prefixPlucker {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    swapLastPrefixPlucker hkn ≠ prefixPlucker hkn.le := by
  intro heq
  have hmem : (⟨k, hkn⟩ : Fin n) ∈ (swapLastPrefixPlucker hkn).1 := by
    simp only [swapLastPrefixPlucker, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨k - 1, by omega⟩, ?_⟩
    simp [swapLastFun, show k - 1 + 1 = k by omega]
  rw [heq] at hmem
  simp only [prefixPlucker, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  obtain ⟨j, hj⟩ := hmem
  have : j.1 = k := congrArg Fin.val hj
  omega

private lemma prod_swapLastPrefixPlucker {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (f : Fin n → ℂ) :
    ∏ x ∈ (swapLastPrefixPlucker hkn).1, f x =
      (∏ j : Fin (k - 1), f ⟨j.1, by omega⟩) * f ⟨k, hkn⟩ := by
  change ∏ x ∈ Finset.univ.image (swapLastFun hkn), f x = _
  rw [Finset.prod_image (fun _ _ _ _ h ↦ swapLastFun_injective hkn h)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [swapLastFun, j.isLt.ne]
  · simp [swapLastFun]

private lemma prod_prefixPlucker_split {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (f : Fin n → ℂ) :
    ∏ j : Fin k, f (Fin.castLE hkn j) =
      (∏ j : Fin (k - 1), f ⟨j.1, by omega⟩) * f ⟨k - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Fin.prod_univ_castSucc]
  rfl

/-- **Gantmacher–Krein simple positive spectrum theorem (primitive-compound form)**: if
`A : Matrix (Fin n) (Fin n) ℝ` (`n > 0`) has primitive `k`-th compound matrix for every
`1 ≤ k ≤ n`, then `A` has `n` simple, strictly positive, strictly decreasing real eigenvalues
`lam 0 > lam 1 > ⋯ > lam (n - 1) > 0` factoring its real characteristic polynomial. -/
theorem exists_strictAnti_pos_charpoly_of_compoundMatrix_isPrimitive {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hprim : ∀ k, 1 ≤ k → k ≤ n → (compoundMatrix k A).IsPrimitive) :
    ∃ lam : Fin n → ℝ, StrictAnti lam ∧ (∀ k, 0 < lam k) ∧
      A.charpoly = ∏ k : Fin n, (X - C (lam k)) := by
  classical
  set Aℂ : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  obtain ⟨U, hU, hT⟩ := exists_mem_unitaryGroup_isUpperTriangular Aℂ
  set T : Matrix (Fin n) (Fin n) ℂ := star U * Aℂ * U
  let σ : Equiv.Perm (Fin n) := Tuple.sort fun i : Fin n ↦ OrderDual.toDual ‖T i i‖
  let ν : Fin n → ℂ := fun i ↦ T (σ i) (σ i)
  have hanti : Antitone fun i : Fin n ↦ ‖ν i‖ := by
    intro a b hab
    exact Tuple.monotone_sort (fun i : Fin n ↦ OrderDual.toDual ‖T i i‖) hab
  -- For each `1 ≤ k ≤ n`, identify the top `k`-fold product with the Perron root of `C_k(A)`.
  have hprefix : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n),
      ∃ ρ : ℝ, 0 < ρ ∧ (∏ j : Fin k, ν (Fin.castLE hkn j)) = (ρ : ℂ) ∧
        (∀ hkn' : k < n, ‖ν ⟨k, hkn'⟩‖ < ‖ν ⟨k - 1, by omega⟩‖) := by
    intro k hk1 hkn
    have hpk : (compoundMatrix k A).IsPrimitive := hprim k hk1 hkn
    have hirk : (compoundMatrix k A).IsIrreducible := hpk.isIrreducible
    have : Nonempty (PluckerIdx n k) := ⟨prefixPlucker hkn⟩
    obtain ⟨ρ, hρ_pos, v, hv_pos, hv_eq⟩ := hirk.exists_mulVec_eq_smul
    have hcp := charpoly_compoundMatrix_map_ofReal_eq_prod (k := k) A hU hT σ
    have hmult1 :
        ((compoundMatrix k A).map Complex.ofReal).charpoly.rootMultiplicity (ρ : ℂ) = 1 := by
      rw [rootMultiplicity_charpoly_ofReal]
      exact hirk.rootMultiplicity_charpoly_eq_one hv_pos hv_eq
    have hrootρ : ((compoundMatrix k A).map Complex.ofReal).charpoly.IsRoot (ρ : ℂ) := by
      have hne0 : ((compoundMatrix k A).map Complex.ofReal).charpoly ≠ 0 :=
        (charpoly_monic _).ne_zero
      exact (Polynomial.rootMultiplicity_pos hne0).mp (by omega)
    rw [hcp, IsRoot, eval_prod] at hrootρ
    obtain ⟨I₀, _, hI₀⟩ := Finset.prod_eq_zero_iff.mp hrootρ
    rw [eval_sub, eval_X, eval_C] at hI₀
    have hI₀_eq : ∏ x ∈ I₀.1, ν x = (ρ : ℂ) := (sub_eq_zero.mp hI₀).symm
    set Pk : ℂ := ∏ j : Fin k, ν (Fin.castLE hkn j)
    have hρ_le_Pk : ρ ≤ ‖Pk‖ := by
      have hnorm_I₀ : ρ = ∏ x ∈ I₀.1, ‖ν x‖ := by
        rw [← Real.norm_of_nonneg hρ_pos.le, ← Complex.norm_real, ← hI₀_eq, norm_prod]
      rw [hnorm_I₀, norm_prod]
      exact prod_norm_le_prefix hkn hanti I₀
    have hPk_spec : Pk ∈ spectrum ℂ ((compoundMatrix k A).map Complex.ofReal) := by
      refine mem_spectrum_of_isRoot_charpoly ?_
      rw [hcp, IsRoot, eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (prefixPlucker hkn)) ?_
      rw [eval_sub, eval_X, eval_C, prod_prefixPlucker hkn ν]
      exact sub_self Pk
    have hPk_eq : Pk = (ρ : ℂ) := by
      by_contra hne
      have hlt := hpk.norm_lt_of_mem_spectrum hv_pos hv_eq hPk_spec hne
      exact not_lt_of_ge hρ_le_Pk hlt
    refine ⟨ρ, hρ_pos, hPk_eq, fun hkn' ↦ ?_⟩
    set Qk : ℂ := ∏ x ∈ (swapLastPrefixPlucker hkn').1, ν x
    have hQk_spec : Qk ∈ spectrum ℂ ((compoundMatrix k A).map Complex.ofReal) := by
      refine mem_spectrum_of_isRoot_charpoly ?_
      rw [hcp, IsRoot, eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (swapLastPrefixPlucker hkn')) ?_
      rw [eval_sub, eval_X, eval_C]
      exact sub_self Qk
    have hQk_ne : Qk ≠ (ρ : ℂ) := by
      intro hQk_eq
      have hne_idx : swapLastPrefixPlucker hkn' ≠ prefixPlucker hkn :=
        swapLastPrefixPlucker_ne_prefixPlucker hk1 hkn'
      have hpair : ({prefixPlucker hkn, swapLastPrefixPlucker hkn'} :
          Finset (PluckerIdx n k)) ⊆ Finset.univ := Finset.subset_univ _
      have hdvd : (X - C (ρ : ℂ)) ^ 2 ∣
          ((compoundMatrix k A).map Complex.ofReal).charpoly := by
        rw [hcp]
        have hsub : ∏ I ∈ ({prefixPlucker hkn, swapLastPrefixPlucker hkn'} :
            Finset (PluckerIdx n k)), (X - C (∏ x ∈ I.1, ν x)) ∣
            ∏ I : PluckerIdx n k, (X - C (∏ x ∈ I.1, ν x)) :=
          Finset.prod_dvd_prod_of_subset _ _ _ hpair
        rw [Finset.prod_pair hne_idx.symm, prod_prefixPlucker hkn ν] at hsub
        change (X - C Pk) * (X - C Qk) ∣ _ at hsub
        rwa [hPk_eq, hQk_eq, ← sq] at hsub
      have hge2 : 2 ≤ ((compoundMatrix k A).map Complex.ofReal).charpoly.rootMultiplicity
          (ρ : ℂ) :=
        (Polynomial.le_rootMultiplicity_iff (charpoly_monic _).ne_zero).mpr hdvd
      omega
    have hQk_lt : ‖Qk‖ < ρ := hpk.norm_lt_of_mem_spectrum hv_pos hv_eq hQk_spec hQk_ne
    have hPk_norm : ‖Pk‖ = ρ := by
      rw [hPk_eq, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    have hQk_norm : ‖Qk‖ < ‖Pk‖ := hPk_norm.symm ▸ hQk_lt
    dsimp only [Qk] at hQk_norm
    rw [prod_swapLastPrefixPlucker hk1 hkn' ν, norm_mul] at hQk_norm
    have hPk_split :
        ‖Pk‖ = ‖∏ j : Fin (k - 1), ν ⟨j.1, by omega⟩‖ * ‖ν ⟨k - 1, by omega⟩‖ := by
      change ‖∏ j : Fin k, ν (Fin.castLE hkn j)‖ = _
      rw [prod_prefixPlucker_split hk1 hkn ν, norm_mul]
    rw [hPk_split] at hQk_norm
    have hpre_pos : 0 < ‖∏ j : Fin (k - 1), ν ⟨j.1, by omega⟩‖ := by
      have : 0 < ‖Pk‖ := hPk_norm.symm ▸ hρ_pos
      rw [hPk_split] at this
      exact pos_of_mul_pos_left this (norm_nonneg _)
    exact lt_of_mul_lt_mul_left hQk_norm hpre_pos.le
  -- Extract real positive eigenvalues `lam k = (ν k).re`.
  have hreal_pos : ∀ k : Fin n, 0 < (ν k).re ∧ ((ν k).re : ℂ) = ν k := by
    intro k
    obtain ⟨ρ₁, hρ₁, hP₁, _⟩ := hprefix (k.1 + 1) (by omega) k.2
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · have hk_eq : k = ⟨0, hn⟩ := Fin.ext hk0
      subst hk_eq
      have hν0 : ν ⟨0, hn⟩ = (ρ₁ : ℂ) := by
        rw [Fin.prod_univ_one] at hP₁
        exact hP₁
      rw [hν0]
      exact ⟨by simpa using hρ₁, by simp⟩
    · obtain ⟨ρ₀, hρ₀, hP₀, _⟩ := hprefix k.1 hkpos k.2.le
      have hsplit : (∏ j : Fin (k.1 + 1), ν (Fin.castLE k.2 j)) =
          (∏ j : Fin k.1, ν (Fin.castLE k.2.le j)) * ν k := by
        rw [Fin.prod_univ_castSucc]
        rfl
      rw [hP₁, hP₀] at hsplit
      have hνk : ν k = ((ρ₁ / ρ₀ : ℝ) : ℂ) := by
        have hρ₀c : (ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ₀.ne'
        apply mul_left_cancel₀ hρ₀c
        rw [← hsplit, Complex.ofReal_div, mul_div_cancel₀ _ hρ₀c]
      rw [hνk]
      exact ⟨by simpa using div_pos hρ₁ hρ₀, by simp⟩
  let lam : Fin n → ℝ := fun k ↦ (ν k).re
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ (hreal_pos k).1
  have hlam_coe : ∀ k, (lam k : ℂ) = ν k := fun k ↦ (hreal_pos k).2
  have hstep_lam : ∀ (i : ℕ) (hi : i + 1 < n), lam ⟨i + 1, hi⟩ < lam ⟨i, by omega⟩ := by
    intro i hi
    obtain ⟨_, _, _, hstep⟩ := hprefix (i + 1) (by omega) (by omega)
    have hlt := hstep hi
    have hnorm : ∀ j : Fin n, ‖ν j‖ = lam j := fun j ↦ by
      rw [← hlam_coe j, Complex.norm_real, Real.norm_of_nonneg (hlam_pos j).le]
    simpa [hnorm] using hlt
  have hlam_anti : StrictAnti lam := by
    intro a b hab
    have hdiff : ∀ d : ℕ, (hd : a.1 + d + 1 < n) → lam ⟨a.1 + d + 1, hd⟩ < lam a := by
      intro d
      induction d with
      | zero => intro hd; exact hstep_lam a.1 hd
      | succ d ih =>
        intro hd
        exact (hstep_lam (a.1 + d + 1) hd).trans (ih (by omega))
    have hb_eq : b = ⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hb_eq]
    exact hdiff (b.1 - a.1 - 1) (by omega)
  have hcp_real : A.charpoly = ∏ k : Fin n, (X - C (lam k)) := by
    have hmap_eq : A.charpoly.map Complex.ofRealHom =
        (∏ k : Fin n, (X - C (lam k))).map Complex.ofRealHom := by
      rw [← charpoly_map_ofReal A, charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hU hT,
        Polynomial.map_prod]
      refine (Fintype.prod_equiv σ _ _ fun k ↦ ?_).symm
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact congrArg (fun z : ℂ ↦ X - C z) (hlam_coe k)
    exact Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective hmap_eq
  exact ⟨lam, hlam_anti, hlam_pos, hcp_real⟩

/-- **Gantmacher–Krein simple positive spectrum theorem (irreducible + positive diagonal form)**:
if every compound matrix `compoundMatrix k A` (`1 ≤ k ≤ n`) of `A : Matrix (Fin n) (Fin n) ℝ`
is irreducible with strictly positive diagonal, then `A` has `n` simple, strictly positive,
strictly decreasing real eigenvalues. -/
theorem exists_strictAnti_pos_charpoly_of_compoundMatrix_isIrreducible_diag_pos {n : ℕ}
    (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hirr : ∀ k, 1 ≤ k → k ≤ n → (compoundMatrix k A).IsIrreducible)
    (hdiag : ∀ k, 1 ≤ k → k ≤ n → ∀ I : PluckerIdx n k, 0 < compoundMatrix k A I I) :
    ∃ lam : Fin n → ℝ, StrictAnti lam ∧ (∀ k, 0 < lam k) ∧
      A.charpoly = ∏ k : Fin n, (X - C (lam k)) :=
  exists_strictAnti_pos_charpoly_of_compoundMatrix_isPrimitive hn fun k hk1 hkn ↦
    PaperLib.Matrix.IsIrreducible.isPrimitive_of_diag_pos (hirr k hk1 hkn) (hdiag k hk1 hkn)

/-- **Gantmacher–Krein theorem for oscillatory matrices**: every `n × n` real oscillatory matrix
(`n > 0`) has `n` simple, strictly positive, strictly decreasing real eigenvalues. -/
theorem IsOscillatory.exists_strictAnti_pos_charpoly {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsOscillatory) :
    ∃ lam : Fin n → ℝ, StrictAnti lam ∧ (∀ k, 0 < lam k) ∧
      A.charpoly = ∏ k : Fin n, (X - C (lam k)) :=
  exists_strictAnti_pos_charpoly_of_compoundMatrix_isPrimitive hn fun _ hk1 hkn ↦
    hA.compoundMatrix_isPrimitive hk1 hkn

/-! ### 2. Real diagonalizability and biorthogonal spectral decomposition -/

private lemma exists_eigenvector_of_isRoot_charpoly {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {r : ℝ} (hr : A.charpoly.IsRoot r) : ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = r • v := by
  have hdet : (r • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det = 0 :=
    (eval_charpoly_eq_det A r).symm.trans hr
  have hnotunit : ¬ IsUnit (r • (1 : Matrix (Fin n) (Fin n) ℝ) - A) := by
    rw [isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero
  have hnotinj : ¬ Function.Injective (r • (1 : Matrix (Fin n) (Fin n) ℝ) - A).mulVec :=
    fun hinj ↦ hnotunit (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  obtain ⟨v, hv0, hv⟩ : ∃ v : Fin n → ℝ, v ≠ 0 ∧
      (r • (1 : Matrix (Fin n) (Fin n) ℝ) - A) *ᵥ v = 0 := by
    by_contra hall
    push Not at hall
    apply hnotinj
    intro x y hxy
    have hdiff : (r • (1 : Matrix (Fin n) (Fin n) ℝ) - A) *ᵥ (x - y) = 0 := by
      rw [mulVec_sub, hxy, sub_self]
    by_contra hne
    exact hall (x - y) (sub_ne_zero.mpr hne) hdiff
  refine ⟨v, hv0, ?_⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv
  exact hv.symm

private lemma isRoot_charpoly_of_mulVec_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {r : ℝ} {v : ι → ℝ} (hv0 : v ≠ 0) (hv : M *ᵥ v = r • v) :
    M.charpoly.IsRoot r := by
  have hnotinj : ¬ Function.Injective (r • (1 : Matrix ι ι ℝ) - M).mulVec := by
    intro hinj
    have hzero : (r • (1 : Matrix ι ι ℝ) - M) *ᵥ v = 0 := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, hv, sub_self]
    exact hv0 (hinj (by simpa using hzero))
  have hdet0 : (r • (1 : Matrix ι ι ℝ) - M).det = 0 := by
    by_contra hne
    exact hnotinj (mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)))
  exact (eval_charpoly_eq_det M r).trans hdet0

private lemma linearIndependent_eigenvectors {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hinj : Function.Injective lam) {u : Fin n → Fin n → ℝ}
    (hu0 : ∀ k, u k ≠ 0) (heig : ∀ k, A *ᵥ u k = lam k • u k) :
    LinearIndependent ℝ u := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _ i hi; exact absurd hi (Finset.notMem_empty i)
  | @insert k s hks ih =>
    intro c hsum
    have h1 : A *ᵥ (∑ i ∈ insert k s, c i • u i) = 0 := by rw [hsum, mulVec_zero]
    have h2 : lam k • (∑ i ∈ insert k s, c i • u i) = 0 := by rw [hsum, smul_zero]
    have hlin : ∀ t : Finset (Fin n),
        A *ᵥ (∑ i ∈ t, c i • u i) = ∑ i ∈ t, (c i * lam i) • u i := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t hat iht =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat, mulVec_add, mulVec_smul, heig a,
          smul_smul, iht]
    rw [hlin, Finset.sum_insert hks] at h1
    rw [Finset.sum_insert hks, smul_add, Finset.smul_sum] at h2
    have hsub : ∑ i ∈ s, (c i * (lam i - lam k)) • u i = 0 := by
      have h12 : (∑ i ∈ s, (c i * lam i) • u i) - (∑ i ∈ s, (lam k * c i) • u i) = 0 := by
        have := congrArg₂ (· - ·) h1 h2
        simp only [sub_self, smul_smul] at this
        have hcomm : c k * lam k = lam k * c k := mul_comm _ _
        rw [hcomm, add_sub_add_left_eq_sub] at this
        exact this
      rw [← Finset.sum_sub_distrib] at h12
      simpa [sub_smul, mul_sub, mul_comm] using h12
    have hs0 : ∀ i ∈ s, c i = 0 := fun i hi ↦ by
      have hmul := ih (fun j ↦ c j * (lam j - lam k)) hsub i hi
      have hdiff_ne : lam i - lam k ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hks (hinj h ▸ hi)
      exact (mul_eq_zero.mp hmul).resolve_right hdiff_ne
    have hck : c k = 0 := by
      rw [Finset.sum_insert hks, Finset.sum_eq_zero fun i hi ↦ by rw [hs0 i hi, zero_smul],
        add_zero, smul_eq_zero] at hsum
      exact hsum.resolve_right (hu0 k)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hck
    · exact hs0 i his

private lemma det_of_columns_ne_zero {n : ℕ} {u : Fin n → Fin n → ℝ}
    (hli : LinearIndependent ℝ u) : (of fun i k ↦ u k i).det ≠ 0 := by
  let U : Matrix (Fin n) (Fin n) ℝ := of fun i k ↦ u k i
  have hlin_vec : ∀ c : Fin n → ℝ, (∑ k, c k • u k) = U *ᵥ c := fun c ↦ by
    ext i; simp [U, mulVec, dotProduct, mul_comm]
  have hU_inj : Function.Injective U.mulVec := by
    intro c₁ c₂ hc
    have hdiff : ∑ k, (c₁ k - c₂ k) • u k = 0 := by
      rw [hlin_vec]
      change U *ᵥ (c₁ - c₂) = 0
      rw [mulVec_sub, hc, sub_self]
    ext k
    have := linearIndependent_iff'.mp hli Finset.univ (fun j ↦ c₁ j - c₂ j) hdiff k
      (Finset.mem_univ k)
    linarith
  intro hU0
  have := (isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hU_inj)
  exact not_isUnit_zero (hU0 ▸ this)

private lemma isPrimitive_of_compoundMatrix_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h1 : (compoundMatrix 1 A).IsPrimitive) : A.IsPrimitive := by
  let e : Fin n ≃ PluckerIdx n 1 :=
    { toFun := fun i ↦ ⟨{i}, Finset.card_singleton i⟩
      invFun := fun I ↦ I.emb 0
      left_inv := fun i ↦ by
        let I : PluckerIdx n 1 := ⟨{i}, Finset.card_singleton i⟩
        have hmem : I.emb 0 ∈ ({i} : Finset (Fin n)) := PluckerIdx.emb_mem I 0
        exact Finset.mem_singleton.mp hmem
      right_inv := fun I ↦ by
        apply Subtype.ext
        have himg : Finset.univ.image I.emb = I.1 := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          change x ∈ Set.range I.emb ↔ x ∈ (I.1 : Set (Fin n))
          rw [PluckerIdx.range_emb]
        rw [← himg]
        ext x
        simp }
  have hcomp_eq : ∀ i j : Fin n, compoundMatrix 1 A (e i) (e j) = A i j := by
    intro i j
    have hi : (e i).emb 0 = i := e.left_inv i
    have hj : (e j).emb 0 = j := e.left_inv j
    change (A.submatrix (e i).emb (e j).emb).det = A i j
    rw [det_fin_one, submatrix_apply, hi, hj]
  have hpow_eq : ∀ m i j, (compoundMatrix 1 A ^ m) (e i) (e j) = (A ^ m) i j := by
    intro m
    induction m with
    | zero =>
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, e.injective.ne hij]
    | succ m ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      rw [← Fintype.sum_equiv e _ _ fun l ↦ by rw [ih i l, hcomp_eq l j]]
  obtain ⟨hnn, m, hm, hpos⟩ := h1
  exact ⟨fun i j ↦ hcomp_eq i j ▸ hnn (e i) (e j), m, hm,
    fun i j ↦ hpow_eq m i j ▸ hpos (e i) (e j)⟩

/-- **Real diagonalizability and biorthogonal spectral decomposition for oscillatory matrices**:
every `n × n` real oscillatory matrix (`n > 0`) admits strictly positive, strictly decreasing
real eigenvalues `lam : Fin n → ℝ` together with biorthogonal right and left eigenvectors
`u, w : Fin n → Fin n → ℝ` whose dominant Perron eigenvectors `u 0` and `w 0` are strictly
positive, and whose eigenvector matrices `U` (columns `u k`) and `W` (rows `w k`) satisfy
`U * W = 1`, `W * U = 1`, and `A ^ m = U * diagonal (fun k ↦ (lam k) ^ m) * W` for all `m`. -/
theorem IsOscillatory.exists_spectral_decomposition {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsOscillatory) :
    ∃ (lam : Fin n → ℝ) (u w : Fin n → Fin n → ℝ),
      StrictAnti lam ∧
      (∀ k, 0 < lam k) ∧
      A.charpoly = ∏ k : Fin n, (X - C (lam k)) ∧
      (∀ k, A *ᵥ u k = lam k • u k) ∧
      (∀ k, w k ᵥ* A = lam k • w k) ∧
      (∀ k l, w k ⬝ᵥ u l = if k = l then 1 else 0) ∧
      (∀ i, 0 < u ⟨0, hn⟩ i) ∧
      (∀ i, 0 < w ⟨0, hn⟩ i) ∧
      let U : Matrix (Fin n) (Fin n) ℝ := of fun i k ↦ u k i
      let W : Matrix (Fin n) (Fin n) ℝ := of fun k j ↦ w k j
      U * W = 1 ∧ W * U = 1 ∧
        ∀ m : ℕ, A ^ m = U * diagonal (fun k ↦ (lam k) ^ m) * W := by
  classical
  obtain ⟨lam, hanti, hlam_pos, hcp⟩ := hA.exists_strictAnti_pos_charpoly hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hA_prim : A.IsPrimitive :=
    isPrimitive_of_compoundMatrix_one (hA.compoundMatrix_isPrimitive le_rfl hn)
  have hA_irr : A.IsIrreducible := hA_prim.isIrreducible
  obtain ⟨r, u₀, w₀, hr_pos, hu₀_pos, hw₀_pos, hAu₀, hw₀A, hw₀u₀⟩ :=
    exists_left_right_perron_eigenvectors hA_irr
  -- Identify the Perron root `r` with `lam ⟨0, hn⟩`.
  have hr_eq : r = lam ⟨0, hn⟩ := by
    have hne0 : u₀ ≠ 0 := fun h ↦ (hu₀_pos ⟨0, hn⟩).ne' (congrFun h ⟨0, hn⟩)
    have hr_root : A.charpoly.IsRoot r := isRoot_charpoly_of_mulVec_eq_smul hne0 hAu₀
    rw [hcp, IsRoot, eval_prod] at hr_root
    obtain ⟨k₀, _, hk₀⟩ := Finset.prod_eq_zero_iff.mp hr_root
    have hr_k₀ : r = lam k₀ := sub_eq_zero.mp (by simpa using hk₀)
    have hlam0_spec : (lam ⟨0, hn⟩ : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
      refine mem_spectrum_of_isRoot_charpoly ?_
      rw [charpoly_map_ofReal, hcp, Polynomial.map_prod, IsRoot, eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) ?_
      simp
    by_contra hne
    have hlt := hA_prim.norm_lt_of_mem_spectrum hu₀_pos hAu₀ hlam0_spec
      (Complex.ofReal_injective.ne (Ne.symm hne))
    rw [Complex.norm_real, Real.norm_of_nonneg (hlam_pos ⟨0, hn⟩).le] at hlt
    have hle : lam k₀ ≤ lam ⟨0, hn⟩ := hanti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le k₀.1))
    linarith
  rw [hr_eq] at hAu₀ hw₀A
  -- Choose right eigenvectors `u k`, taking `u ⟨0, hn⟩ = u₀`.
  have hex_u : ∀ k : Fin n, ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = lam k • v := fun k ↦ by
    refine exists_eigenvector_of_isRoot_charpoly ?_
    rw [hcp, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  let u : Fin n → Fin n → ℝ := fun k ↦
    if k = ⟨0, hn⟩ then u₀ else Classical.choose (hex_u k)
  have hu0_eq : u ⟨0, hn⟩ = u₀ := by simp [u]
  have hu_ne : ∀ k, u k ≠ 0 := fun k ↦ by
    by_cases hk : k = ⟨0, hn⟩
    · subst hk; simp only [u, ↓reduceIte]
      exact fun h ↦ (hu₀_pos ⟨0, hn⟩).ne' (congrFun h ⟨0, hn⟩)
    · simp only [u, hk, ↓reduceIte]; exact (Classical.choose_spec (hex_u k)).1
  have hAu : ∀ k, A *ᵥ u k = lam k • u k := fun k ↦ by
    by_cases hk : k = ⟨0, hn⟩
    · subst hk; simpa [u] using hAu₀
    · simp only [u, hk, ↓reduceIte]; exact (Classical.choose_spec (hex_u k)).2
  have hli : LinearIndependent ℝ u := linearIndependent_eigenvectors hanti.injective hu_ne hAu
  let U : Matrix (Fin n) (Fin n) ℝ := of fun i k ↦ u k i
  have hU_unit : IsUnit U.det := isUnit_iff_ne_zero.mpr (det_of_columns_ne_zero hli)
  let W : Matrix (Fin n) (Fin n) ℝ := U⁻¹
  have hUW : U * W = 1 := mul_nonsing_inv U hU_unit
  have hWU : W * U = 1 := nonsing_inv_mul U hU_unit
  let w : Fin n → Fin n → ℝ := fun k j ↦ W k j
  have hAU : A * U = U * diagonal lam := by
    ext i k
    have h1 : (A * U) i k = (A *ᵥ u k) i := by simp [U, Matrix.mul_apply, mulVec, dotProduct]
    have h2 : (U * diagonal lam) i k = lam k * u k i := by
      simp [U, Matrix.mul_diagonal, mul_comm]
    rw [h1, hAu k, Pi.smul_apply, smul_eq_mul, h2]
  have hWA : W * A = diagonal lam * W := by
    calc W * A = W * A * (U * W) := by rw [hUW, Matrix.mul_one]
      _ = W * (A * U) * W := by simp only [Matrix.mul_assoc]
      _ = W * (U * diagonal lam) * W := by rw [hAU]
      _ = (W * U) * diagonal lam * W := by simp only [Matrix.mul_assoc]
      _ = diagonal lam * W := by rw [hWU, Matrix.one_mul]
  have hwA : ∀ k, w k ᵥ* A = lam k • w k := fun k ↦ by
    ext j
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M k j) hWA
    rw [Matrix.diagonal_mul] at this
    simpa [w, Matrix.mul_apply, vecMul, dotProduct] using this
  have hwu : ∀ k l, w k ⬝ᵥ u l = if k = l then 1 else 0 := fun k l ↦ by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M k l) hWU
    simpa [w, U, Matrix.mul_apply, dotProduct, Matrix.one_apply] using this
  have hw0_eq : w ⟨0, hn⟩ = w₀ := by
    have hAt : Aᵀ *ᵥ w ⟨0, hn⟩ = lam ⟨0, hn⟩ • w ⟨0, hn⟩ := by
      rw [mulVec_transpose]; exact hwA ⟨0, hn⟩
    have hAt0 : Aᵀ *ᵥ w₀ = lam ⟨0, hn⟩ • w₀ := by
      rw [mulVec_transpose]; exact hw₀A
    obtain ⟨c, hc⟩ := hA_irr.transpose.exists_eq_smul_of_mulVec_eq_smul hw₀_pos hAt0 hAt
    have hc1 : c = 1 := by
      have hdot := hwu ⟨0, hn⟩ ⟨0, hn⟩
      simp only [↓reduceIte] at hdot
      rw [hc, hu0_eq, smul_dotProduct, hw₀u₀, smul_eq_mul, mul_one] at hdot
      exact hdot
    rw [hc, hc1, one_smul]
  have hpow : ∀ m : ℕ, A ^ m = U * diagonal (fun k ↦ (lam k) ^ m) * W := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, diagonal_one, Matrix.mul_one, hUW]
    | succ m ih =>
      have hA_eq : A = U * diagonal lam * W := by
        calc A = A * (U * W) := by rw [hUW, Matrix.mul_one]
          _ = (A * U) * W := by rw [Matrix.mul_assoc]
          _ = U * diagonal lam * W := by rw [hAU]
      calc A ^ (m + 1) = A ^ m * A := pow_succ A m
        _ = (U * diagonal (fun k ↦ (lam k) ^ m) * W) * (U * diagonal lam * W) := by
          rw [ih, hA_eq]
        _ = U * diagonal (fun k ↦ (lam k) ^ m) * (W * U) * diagonal lam * W := by
          simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun k ↦ (lam k) ^ m) * diagonal lam) * W := by
          rw [hWU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun k ↦ (lam k) ^ (m + 1)) * W := by
          rw [diagonal_mul_diagonal]
          have hfun : (fun k ↦ (lam k) ^ m * lam k) = fun k ↦ (lam k) ^ (m + 1) :=
            funext fun k ↦ (pow_succ (lam k) m).symm
          rw [hfun]
  refine ⟨lam, u, w, hanti, hlam_pos, hcp, hAu, hwA, hwu,
    fun i ↦ hu0_eq ▸ hu₀_pos i, fun i ↦ hw0_eq ▸ hw₀_pos i, hUW, hWU, hpow⟩

/-- Spectral decomposition corollary for finite positive bidiagonal factorizations with
`p, q ≥ 1`. -/
theorem exists_spectral_decomposition_finPosBidiagProd {n p q : ℕ} (hn : 0 < n)
    (hp : 0 < p) (hq : 0 < q) {a : Fin p → Fin n → ℝ} {d : Fin n → ℝ} {b : Fin q → Fin n → ℝ}
    (ha : ∀ r j, j.1 + 1 < n → 0 < a r j) (hd : ∀ i, 0 < d i)
    (hb : ∀ s i, i.1 + 1 < n → 0 < b s i) :
    let A := finPosBidiagProd a d b
    ∃ (lam : Fin n → ℝ) (u w : Fin n → Fin n → ℝ),
      StrictAnti lam ∧
      (∀ k, 0 < lam k) ∧
      A.charpoly = ∏ k : Fin n, (X - C (lam k)) ∧
      (∀ k, A *ᵥ u k = lam k • u k) ∧
      (∀ k, w k ᵥ* A = lam k • w k) ∧
      (∀ k l, w k ⬝ᵥ u l = if k = l then 1 else 0) ∧
      (∀ i, 0 < u ⟨0, hn⟩ i) ∧
      (∀ i, 0 < w ⟨0, hn⟩ i) ∧
      let U : Matrix (Fin n) (Fin n) ℝ := of fun i k ↦ u k i
      let W : Matrix (Fin n) (Fin n) ℝ := of fun k j ↦ w k j
      U * W = 1 ∧ W * U = 1 ∧
        ∀ m : ℕ, A ^ m = U * diagonal (fun k ↦ (lam k) ^ m) * W :=
  (isOscillatory_finPosBidiagProd hp hq ha hd hb).exists_spectral_decomposition hn

/-! ### 3. Leading Plücker sign constancy and oriented spectral decomposition -/

private lemma compoundMatrix_diagonal {n k : ℕ} {R : Type*} [CommRing R] (d : Fin n → R) :
    compoundMatrix k (diagonal d) =
      diagonal (fun I : PluckerIdx n k ↦ ∏ r : Fin k, d (I.emb r)) := by
  classical
  ext I J
  by_cases hIJ : I = J
  · subst hIJ
    change ((diagonal d).submatrix I.emb I.emb).det = _
    rw [diagonal_apply_eq]
    have hsub : (diagonal d).submatrix I.emb I.emb = diagonal (fun r : Fin k ↦ d (I.emb r)) := by
      ext a b
      simp [diagonal_apply, I.emb.injective.eq_iff]
    rw [hsub, det_diagonal]
  · change ((diagonal d).submatrix I.emb J.emb).det = _
    rw [diagonal_apply_ne _ hIJ]
    have hne : I.1 ≠ J.1 := fun h ↦ hIJ (Subtype.ext h)
    have hnot : ¬ I.1 ⊆ J.1 := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2]))
    obtain ⟨x, hxI, hxJ⟩ := Finset.not_subset.mp hnot
    have hxrange : x ∈ Set.range I.emb := by rw [PluckerIdx.range_emb]; exact hxI
    obtain ⟨r₀, hr₀⟩ := hxrange
    refine det_eq_zero_of_row_eq_zero r₀ fun c ↦ ?_
    simp only [submatrix_apply]
    have hneq : I.emb r₀ ≠ J.emb c := by
      intro heq
      exact hxJ (hr₀ ▸ heq ▸ J.emb_mem c)
    exact diagonal_apply_ne d hneq

private lemma charpoly_compoundMatrix_of_charpoly_eq_prod {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (hinj : Function.Injective lam)
    (hcp : A.charpoly = ∏ j : Fin n, (X - C (lam j))) :
    (compoundMatrix k A).charpoly =
      ∏ I : PluckerIdx n k, (X - C (∏ r : Fin k, lam (I.emb r))) := by
  classical
  have hex : ∀ j : Fin n, ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = lam j • v := fun j ↦ by
    refine exists_eigenvector_of_isRoot_charpoly ?_
    rw [hcp, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  let u : Fin n → Fin n → ℝ := fun j ↦ Classical.choose (hex j)
  have hu_ne : ∀ j, u j ≠ 0 := fun j ↦ (Classical.choose_spec (hex j)).1
  have hAu : ∀ j, A *ᵥ u j = lam j • u j := fun j ↦ (Classical.choose_spec (hex j)).2
  have hli : LinearIndependent ℝ u := linearIndependent_eigenvectors hinj hu_ne hAu
  let U : Matrix (Fin n) (Fin n) ℝ := of fun i j ↦ u j i
  have hU_unit : IsUnit U.det := isUnit_iff_ne_zero.mpr (det_of_columns_ne_zero hli)
  have hUW : U * U⁻¹ = 1 := mul_nonsing_inv U hU_unit
  have hWU : U⁻¹ * U = 1 := nonsing_inv_mul U hU_unit
  have hAU : A * U = U * diagonal lam := by
    ext i j
    have h1 : (A * U) i j = (A *ᵥ u j) i := by simp [U, Matrix.mul_apply, mulVec, dotProduct]
    have h2 : (U * diagonal lam) i j = lam j * u j i := by
      simp [U, Matrix.mul_diagonal, mul_comm]
    rw [h1, hAu j, Pi.smul_apply, smul_eq_mul, h2]
  have hdiag : U⁻¹ * A * U = diagonal lam := by
    rw [Matrix.mul_assoc, hAU, ← Matrix.mul_assoc, hWU, Matrix.one_mul]
  have hcomp_diag :
      compoundMatrix k U⁻¹ * compoundMatrix k A * compoundMatrix k U =
        diagonal (fun I : PluckerIdx n k ↦ ∏ r : Fin k, lam (I.emb r)) := by
    rw [← compoundMatrix_mul, ← compoundMatrix_mul, hdiag, compoundMatrix_diagonal]
  have hcomp_inv : compoundMatrix k U * compoundMatrix k U⁻¹ = 1 := by
    rw [← compoundMatrix_mul, hUW, compoundMatrix_one]
  calc (compoundMatrix k A).charpoly
      = (compoundMatrix k A * (compoundMatrix k U * compoundMatrix k U⁻¹)).charpoly := by
        rw [hcomp_inv, Matrix.mul_one]
    _ = ((compoundMatrix k A * compoundMatrix k U) * compoundMatrix k U⁻¹).charpoly := by
        rw [Matrix.mul_assoc]
    _ = (compoundMatrix k U⁻¹ * (compoundMatrix k A * compoundMatrix k U)).charpoly :=
        charpoly_mul_comm _ _
    _ = (compoundMatrix k U⁻¹ * compoundMatrix k A * compoundMatrix k U).charpoly := by
        rw [Matrix.mul_assoc]
    _ = (diagonal (fun I : PluckerIdx n k ↦ ∏ r : Fin k, lam (I.emb r))).charpoly := by
        rw [hcomp_diag]
    _ = ∏ I : PluckerIdx n k, (X - C (∏ r : Fin k, lam (I.emb r))) := charpoly_diagonal _

/-- **Leading Plücker sign constancy for oscillatory matrices**: let `A` be an `n × n` real
oscillatory matrix with simple positive eigenvalues `lam 0 > lam 1 > ⋯ > lam (n - 1) > 0`.
If `B : Matrix (Fin n) (Fin k) ℝ` (`1 ≤ k ≤ n`) has nonzero Plücker vector and satisfies
`A * B = B * diagonal (lam 0, …, lam (k - 1))`, then `pluckerVec B` is either everywhere
strictly positive or everywhere strictly negative. -/
theorem IsOscillatory.exists_pluckerVec_pos_or_neg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsOscillatory)
    {lam : Fin n → ℝ} (hanti : StrictAnti lam) (hlam_pos : ∀ j, 0 < lam j)
    (hcp : A.charpoly = ∏ j : Fin n, (X - C (lam j)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {B : Matrix (Fin n) (Fin k) ℝ} (hB_ne : pluckerVec B ≠ 0)
    (hAB : A * B = B * diagonal (fun r : Fin k ↦ lam ⟨r.1, by omega⟩)) :
    (∀ I : PluckerIdx n k, 0 < pluckerVec B I) ∨
      (∀ I : PluckerIdx n k, pluckerVec B I < 0) := by
  classical
  set C : Matrix (PluckerIdx n k) (PluckerIdx n k) ℝ := compoundMatrix k A
  have hC_prim : C.IsPrimitive := hA.compoundMatrix_isPrimitive hk1 hkn
  have hC_irr : C.IsIrreducible := hC_prim.isIrreducible
  have : Nonempty (PluckerIdx n k) := ⟨prefixPlucker hkn⟩
  obtain ⟨ρ, hρ_pos, p, hp_pos, hCp⟩ := hC_irr.exists_mulVec_eq_smul
  set P : ℝ := ∏ r : Fin k, lam ⟨r.1, by omega⟩
  have hP_pos : 0 < P := Finset.prod_pos fun r _ ↦ hlam_pos ⟨r.1, by omega⟩
  have hCB : C *ᵥ pluckerVec B = P • pluckerVec B := by
    calc C *ᵥ pluckerVec B = pluckerVec (A * B) := compoundMatrix_mulVec_pluckerVec A B
      _ = pluckerVec (B * diagonal (fun r : Fin k ↦ lam ⟨r.1, by omega⟩)) := by rw [hAB]
      _ = (diagonal (fun r : Fin k ↦ lam ⟨r.1, by omega⟩)).det • pluckerVec B :=
          pluckerVec_mul B _
      _ = P • pluckerVec B := by rw [det_diagonal]
  -- Show `P = ρ`.
  have hP_le : P ≤ ρ := by
    by_cases hPρ : P = ρ
    · exact hPρ.le
    · have hspec : (P : ℂ) ∈ spectrum ℂ (C.map Complex.ofReal) := by
        refine mem_spectrum_of_isRoot_charpoly ?_
        rw [charpoly_map_ofReal, IsRoot, eval_map]
        have hrootP : C.charpoly.IsRoot P := isRoot_charpoly_of_mulVec_eq_smul hB_ne hCB
        have hhom := Polynomial.eval₂_hom (p := C.charpoly) (f := Complex.ofRealHom) P
        change C.charpoly.eval₂ Complex.ofRealHom (Complex.ofRealHom P) = 0
        rw [hhom, hrootP, map_zero]
      have hlt := hC_prim.norm_lt_of_mem_spectrum hp_pos hCp hspec
        (Complex.ofReal_injective.ne hPρ)
      rw [Complex.norm_real, Real.norm_of_nonneg hP_pos.le] at hlt
      exact hlt.le
  have hρ_le : ρ ≤ P := by
    have hp_ne : p ≠ 0 := fun h ↦ (hp_pos (prefixPlucker hkn)).ne' (congrFun h _)
    have hrootρ : C.charpoly.IsRoot ρ := isRoot_charpoly_of_mulVec_eq_smul hp_ne hCp
    rw [charpoly_compoundMatrix_of_charpoly_eq_prod hanti.injective hcp, IsRoot, eval_prod]
      at hrootρ
    obtain ⟨I₀, _, hI₀⟩ := Finset.prod_eq_zero_iff.mp hrootρ
    rw [eval_sub, eval_X, eval_C] at hI₀
    have hρ_eq : ρ = ∏ r : Fin k, lam (I₀.emb r) := sub_eq_zero.mp hI₀
    rw [hρ_eq]
    refine Finset.prod_le_prod₀ (fun r _ ↦ (hlam_pos _).le) fun r _ ↦ ?_
    have hle : (⟨r.1, by omega⟩ : Fin n) ≤ I₀.emb r := Fin.mk_le_mk.mpr (fin_le_emb I₀ r)
    exact hanti.antitone hle
  have hPρ : P = ρ := le_antisymm hP_le hρ_le
  rw [hPρ] at hCB
  obtain ⟨c, hc⟩ := hC_irr.exists_eq_smul_of_mulVec_eq_smul hp_pos hCp hCB
  have hc_ne : c ≠ 0 := by
    intro hc0
    exact hB_ne (by rw [hc, hc0, zero_smul])
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · exact Or.inr fun I ↦ by
      rw [hc, Pi.smul_apply, smul_eq_mul]; exact mul_neg_of_neg_of_pos hc_neg (hp_pos I)
  · exact Or.inl fun I ↦ by
      rw [hc, Pi.smul_apply, smul_eq_mul]; exact mul_pos hc_pos (hp_pos I)

private lemma pluckerVec_dot_eq_one_of_mul_eq_one {n : ℕ} (k : Fin n)
    {u₁ w₁ : Fin n → Fin n → ℝ}
    (hWU₁ : (of fun a b ↦ w₁ a b) * (of fun a b ↦ u₁ b a) = 1) :
    ∑ I : PluckerIdx n (k.1 + 1),
      pluckerVec (of fun i (r : Fin (k.1 + 1)) ↦ w₁ ⟨r.1, by omega⟩ i) I *
        pluckerVec (of fun i (r : Fin (k.1 + 1)) ↦ u₁ ⟨r.1, by omega⟩ i) I = 1 := by
  let U₁ : Matrix (Fin n) (Fin n) ℝ := of fun a b ↦ u₁ b a
  let W₁ : Matrix (Fin n) (Fin n) ℝ := of fun a b ↦ w₁ a b
  let I₀ : PluckerIdx n (k.1 + 1) := prefixPlucker (by omega)
  have hcomp_one : compoundMatrix (k.1 + 1) W₁ * compoundMatrix (k.1 + 1) U₁ = 1 := by
    rw [← compoundMatrix_mul, hWU₁, compoundMatrix_one]
  have h1 := congrArg (fun M ↦ M I₀ I₀) hcomp_one
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hW_entry :
      pluckerVec (of fun i (r : Fin (k.1 + 1)) ↦ w₁ ⟨r.1, by omega⟩ i) I =
        compoundMatrix (k.1 + 1) W₁ I₀ I := by
    change ((of fun i (r : Fin (k.1 + 1)) ↦ w₁ ⟨r.1, by omega⟩ i).submatrix I.emb id).det =
      (W₁.submatrix I₀.emb I.emb).det
    rw [← det_transpose (W₁.submatrix I₀.emb I.emb)]
    congr 1
    ext a b
    simp only [transpose_apply, submatrix_apply, id_eq, of_apply, W₁]
    rw [prefixPlucker_emb (by omega) b]
    rfl
  have hU_entry :
      pluckerVec (of fun i (r : Fin (k.1 + 1)) ↦ u₁ ⟨r.1, by omega⟩ i) I =
        compoundMatrix (k.1 + 1) U₁ I I₀ := by
    change ((of fun i (r : Fin (k.1 + 1)) ↦ u₁ ⟨r.1, by omega⟩ i).submatrix I.emb id).det =
      (U₁.submatrix I.emb I₀.emb).det
    congr 1
    ext a b
    simp only [submatrix_apply, id_eq, of_apply, U₁]
    rw [prefixPlucker_emb (by omega) b]
    rfl
  rw [hW_entry, hU_entry]

/-- **Oriented spectral decomposition for oscillatory matrices**: every `n × n` real oscillatory
matrix (`n > 0`) admits a biorthogonal spectral decomposition `(lam, u, w)` as in
`IsOscillatory.exists_spectral_decomposition` whose eigenvectors are additionally oriented so that
for every `k : Fin n`, all `(k + 1) × (k + 1)` minors of `[u 0, …, u k]` and `[w 0, …, w k]` are
strictly positive. -/
theorem IsOscillatory.exists_oriented_spectral_decomposition {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsOscillatory) :
    ∃ (lam : Fin n → ℝ) (u w : Fin n → Fin n → ℝ),
      StrictAnti lam ∧
      (∀ k, 0 < lam k) ∧
      A.charpoly = ∏ k : Fin n, (X - C (lam k)) ∧
      (∀ k, A *ᵥ u k = lam k • u k) ∧
      (∀ k, w k ᵥ* A = lam k • w k) ∧
      (∀ k l, w k ⬝ᵥ u l = if k = l then 1 else 0) ∧
      (∀ i, 0 < u ⟨0, hn⟩ i) ∧
      (∀ i, 0 < w ⟨0, hn⟩ i) ∧
      (∀ (k : Fin n) (I : PluckerIdx n (k.1 + 1)),
        0 < pluckerVec (of fun i (r : Fin (k.1 + 1)) ↦ u ⟨r.1, by omega⟩ i) I) ∧
      (∀ (k : Fin n) (I : PluckerIdx n (k.1 + 1)),
        0 < pluckerVec (of fun i (r : Fin (k.1 + 1)) ↦ w ⟨r.1, by omega⟩ i) I) ∧
      let U : Matrix (Fin n) (Fin n) ℝ := of fun i k ↦ u k i
      let W : Matrix (Fin n) (Fin n) ℝ := of fun k j ↦ w k j
      U * W = 1 ∧ W * U = 1 ∧
        ∀ m : ℕ, A ^ m = U * diagonal (fun k ↦ (lam k) ^ m) * W := by
  classical
  obtain ⟨lam, u, w, hanti, hlam_pos, hcp, hAu, hwA, hwu, hu0_pos, hw0_pos, hUW, hWU, hpow⟩ :=
    hA.exists_spectral_decomposition hn
  let U : Matrix (Fin n) (Fin n) ℝ := of fun i k ↦ u k i
  let W : Matrix (Fin n) (Fin n) ℝ := of fun k j ↦ w k j
  let Bmat : (k : Fin n) → Matrix (Fin n) (Fin (k.1 + 1)) ℝ :=
    fun k ↦ of fun i (r : Fin (k.1 + 1)) ↦ u ⟨r.1, by omega⟩ i
  -- Every unoriented leading Plücker vector `pluckerVec (Bmat k)` has constant strict sign.
  have hB_sign : ∀ k : Fin n,
      (∀ I : PluckerIdx n (k.1 + 1), 0 < pluckerVec (Bmat k) I) ∨
        (∀ I : PluckerIdx n (k.1 + 1), pluckerVec (Bmat k) I < 0) := by
    intro k
    have hB_ne : pluckerVec (Bmat k) ≠ 0 := fun h0 ↦ by
      have hdot := pluckerVec_dot_eq_one_of_mul_eq_one k hWU
      simp [Bmat] at h0; simp [h0] at hdot
    have hAB : A * Bmat k = Bmat k * diagonal (fun r : Fin (k.1 + 1) ↦ lam ⟨r.1, by omega⟩) := by
      ext i r
      have h1 : (A * Bmat k) i r = (A *ᵥ u ⟨r.1, by omega⟩) i := by
        simp [Bmat, Matrix.mul_apply, mulVec, dotProduct]
      rw [h1, hAu ⟨r.1, by omega⟩, Pi.smul_apply, smul_eq_mul]
      simp [Bmat, Matrix.mul_diagonal, mul_comm]
    exact hA.exists_pluckerVec_pos_or_neg hanti hlam_pos hcp (by omega) (by omega) hB_ne hAB
  -- Define target prefix signs `ε k ∈ {1, -1}` and telescoping column signs `σ k ∈ {1, -1}`.
  let ε : Fin n → ℝ := fun k ↦
    if 0 < pluckerVec (Bmat k) (prefixPlucker (by omega)) then 1 else -1
  have hε_sq : ∀ k, ε k * ε k = 1 := fun k ↦ by dsimp only [ε]; split_ifs <;> norm_num
  have hε_pos : ∀ (k : Fin n) (I : PluckerIdx n (k.1 + 1)), 0 < ε k * pluckerVec (Bmat k) I := by
    intro k I
    rcases hB_sign k with hpos | hneg
    · have hε1 : ε k = 1 := ite_eq_left_iff.mpr fun h ↦ absurd (hpos _) h
      rw [hε1, one_mul]; exact hpos I
    · have hεm : ε k = -1 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hneg _).le)
      rw [hεm]; linarith [hneg I]
  have hε0 : ε ⟨0, hn⟩ = 1 := by
    refine ite_eq_left_iff.mpr fun h ↦ absurd ?_ h
    change 0 < ((Bmat ⟨0, hn⟩).submatrix (prefixPlucker (by omega)).emb id).det
    rw [det_fin_one, submatrix_apply, id_eq, prefixPlucker_emb (by omega) 0]
    exact hu0_pos ⟨0, hn⟩
  let σ : Fin n → ℝ := fun k ↦ if k.1 = 0 then ε k else ε k * ε ⟨k.1 - 1, by omega⟩
  have hσ_sq : ∀ k, σ k * σ k = 1 := fun k ↦ by
    dsimp only [σ]; split_ifs
    · exact hε_sq k
    · calc (ε k * ε ⟨k.1 - 1, by omega⟩) * (ε k * ε ⟨k.1 - 1, by omega⟩)
          = (ε k * ε k) * (ε ⟨k.1 - 1, by omega⟩ * ε ⟨k.1 - 1, by omega⟩) := by ring
        _ = 1 := by rw [hε_sq, hε_sq, mul_one]
  have hσ0 : σ ⟨0, hn⟩ = 1 := by simp [σ, hε0]
  have hprod_σ : ∀ (m : ℕ) (hm : m < n),
      ∏ r : Fin (m + 1), σ ⟨r.1, by omega⟩ = ε ⟨m, hm⟩ := by
    intro m; induction m with
    | zero => intro hm; rw [Fin.prod_univ_one]; simp [σ]
    | succ m ih =>
      intro hm; rw [Fin.prod_univ_castSucc]
      change (∏ r : Fin (m + 1), σ ⟨r.1, by omega⟩) * σ ⟨m + 1, hm⟩ = ε ⟨m + 1, hm⟩
      rw [ih (by omega)]
      simp only [σ, Nat.succ_ne_zero m, ↓reduceIte, Nat.add_sub_cancel]
      calc ε ⟨m, by omega⟩ * (ε ⟨m + 1, hm⟩ * ε ⟨m, by omega⟩)
          = (ε ⟨m, by omega⟩ * ε ⟨m, by omega⟩) * ε ⟨m + 1, hm⟩ := by ring
        _ = ε ⟨m + 1, hm⟩ := by rw [hε_sq, one_mul]
  let u' : Fin n → Fin n → ℝ := fun k ↦ σ k • u k
  let w' : Fin n → Fin n → ℝ := fun k ↦ σ k • w k
  let U' : Matrix (Fin n) (Fin n) ℝ := of fun i k ↦ u' k i
  let W' : Matrix (Fin n) (Fin n) ℝ := of fun k j ↦ w' k j
  have hDσ_sq : diagonal σ * diagonal σ = 1 := by
    rw [diagonal_mul_diagonal, show (fun k ↦ σ k * σ k) = fun _ ↦ (1 : ℝ) from funext hσ_sq,
      diagonal_one]
  have hU'_eq : U' = U * diagonal σ := by ext i k; simp [U', U, u', Matrix.mul_diagonal, mul_comm]
  have hW'_eq : W' = diagonal σ * W := by ext k j; simp [W', W, w', Matrix.diagonal_mul]
  have hU'W' : U' * W' = 1 := by
    rw [hU'_eq, hW'_eq]
    calc U * diagonal σ * (diagonal σ * W) = U * (diagonal σ * diagonal σ) * W := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDσ_sq, Matrix.mul_one, hUW]
  have hW'U' : W' * U' = 1 := by
    rw [hU'_eq, hW'_eq]
    calc diagonal σ * W * (U * diagonal σ) = diagonal σ * (W * U) * diagonal σ := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWU, Matrix.mul_one, hDσ_sq]
  have hpow' : ∀ m : ℕ, A ^ m = U' * diagonal (fun k ↦ (lam k) ^ m) * W' := fun m ↦ by
    rw [hU'_eq, hW'_eq, hpow m]
    have hdiag_comm : diagonal σ * diagonal (fun k ↦ (lam k) ^ m) * diagonal σ =
        diagonal (fun k ↦ (lam k) ^ m) := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext k
      calc σ k * lam k ^ m * σ k = (σ k * σ k) * lam k ^ m := by ring
        _ = lam k ^ m := by rw [hσ_sq, one_mul]
    calc U * diagonal (fun k ↦ (lam k) ^ m) * W
        = U * (diagonal σ * diagonal (fun k ↦ (lam k) ^ m) * diagonal σ) * W := by rw [hdiag_comm]
      _ = U * diagonal σ * diagonal (fun k ↦ (lam k) ^ m) * (diagonal σ * W) := by
          simp only [Matrix.mul_assoc]
  have hAu' : ∀ k, A *ᵥ u' k = lam k • u' k := fun k ↦ by
    dsimp only [u']; rw [mulVec_smul, hAu k, smul_comm]
  have hw'A : ∀ k, w' k ᵥ* A = lam k • w' k := fun k ↦ by
    dsimp only [w']; rw [smul_vecMul, hwA k, smul_comm]
  have hw'u' : ∀ k l, w' k ⬝ᵥ u' l = if k = l then 1 else 0 := fun k l ↦ by
    simpa [W', U', Matrix.mul_apply, dotProduct, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M k l) hW'U'
  have hu'0 : ∀ i, 0 < u' ⟨0, hn⟩ i := fun i ↦ by simp [u', hσ0, hu0_pos i]
  have hw'0 : ∀ i, 0 < w' ⟨0, hn⟩ i := fun i ↦ by simp [w', hσ0, hw0_pos i]
  have hplucker_u' : ∀ (k : Fin n) (I : PluckerIdx n (k.1 + 1)),
      0 < pluckerVec (of fun i (r : Fin (k.1 + 1)) ↦ u' ⟨r.1, by omega⟩ i) I := by
    intro k I
    have hmat : (of fun i (r : Fin (k.1 + 1)) ↦ u' ⟨r.1, by omega⟩ i) =
        Bmat k * diagonal (fun r : Fin (k.1 + 1) ↦ σ ⟨r.1, by omega⟩) := by
      ext i r; simp [Bmat, u', Matrix.mul_diagonal, mul_comm]
    rw [hmat, pluckerVec_mul, det_diagonal, hprod_σ k.1 k.2, Pi.smul_apply, smul_eq_mul]
    exact hε_pos k I
  have hplucker_w' : ∀ (k : Fin n) (I : PluckerIdx n (k.1 + 1)),
      0 < pluckerVec (of fun i (r : Fin (k.1 + 1)) ↦ w' ⟨r.1, by omega⟩ i) I := by
    intro k
    let Ck : Matrix (Fin n) (Fin (k.1 + 1)) ℝ :=
      of fun i (r : Fin (k.1 + 1)) ↦ w' ⟨r.1, by omega⟩ i
    have hdot := pluckerVec_dot_eq_one_of_mul_eq_one k hW'U'
    have hCk_ne : pluckerVec Ck ≠ 0 := fun h0 ↦ by simp [Ck] at h0; simp [h0] at hdot
    have hAtC : Aᵀ * Ck = Ck * diagonal (fun r : Fin (k.1 + 1) ↦ lam ⟨r.1, by omega⟩) := by
      ext i r
      have h1 : (Aᵀ * Ck) i r = (Aᵀ *ᵥ w' ⟨r.1, by omega⟩) i := by
        simp [Ck, Matrix.mul_apply, mulVec, dotProduct]
      rw [h1, mulVec_transpose, hw'A ⟨r.1, by omega⟩, Pi.smul_apply, smul_eq_mul]
      simp [Ck, Matrix.mul_diagonal, mul_comm]
    have hcp_t : Aᵀ.charpoly = ∏ j : Fin n, (X - C (lam j)) := by rw [charpoly_transpose, hcp]
    rcases hA.transpose.exists_pluckerVec_pos_or_neg hanti hlam_pos hcp_t
        (by omega) (by omega) hCk_ne hAtC with hpos | hneg
    · exact hpos
    · exfalso
      have hsum_le : ∑ I : PluckerIdx n (k.1 + 1),
          pluckerVec Ck I *
            pluckerVec (of fun i (r : Fin (k.1 + 1)) ↦ u' ⟨r.1, by omega⟩ i) I ≤ 0 :=
        Finset.sum_nonpos fun I _ ↦
          mul_nonpos_of_nonpos_of_nonneg (hneg I).le (hplucker_u' k I).le
      linarith
  exact ⟨lam, u', w', hanti, hlam_pos, hcp, hAu', hw'A, hw'u', hu'0, hw'0,
    hplucker_u', hplucker_w', hU'W', hW'U', hpow'⟩

end GantmacherKrein

/-! ### 4. Intended-domain witnesses -/

section Witnesses

open Polynomial

/-- Explicit `2 × 2` finite positive bidiagonal factorization witness:
`L(1) * diag(2, 1) * U(1) = ![![2, 2], ![2, 3]]` is oscillatory with two distinct positive real
eigenvalues. -/
theorem exists_finPosBidiagProd_oscillatory_fin_two :
    let a : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let d : Fin 2 → ℝ := ![2, 1]
    let b : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := finPosBidiagProd a d b
    A = of ![![2, 2], ![2, 3]] ∧ A.IsOscillatory ∧
      ∃ lam : Fin 2 → ℝ, StrictAnti lam ∧ (∀ k, 0 < lam k) ∧
        A.charpoly = ∏ k : Fin 2, (X - C (lam k)) := by
  intro a d b A
  have hA_eq : A = of ![![2, 2], ![2, 3]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, finPosBidiagProd_def, Matrix.mul_apply, Fin.sum_univ_two, a, d, b]
    norm_num
  have hOsc : A.IsOscillatory :=
    isOscillatory_finPosBidiagProd Nat.one_pos Nat.one_pos
      (fun _ _ _ ↦ zero_lt_one)
      (fun i ↦ by fin_cases i <;> simp [d])
      (fun _ _ _ ↦ zero_lt_one)
  exact ⟨hA_eq, hOsc, hOsc.exists_strictAnti_pos_charpoly (by omega)⟩

/-- Explicit `3 × 3` positive bidiagonal factorization witness:
`L(1, 1) * I * U(1, 1) = ![![1, 1, 0], ![1, 2, 1], ![0, 1, 2]]` is oscillatory (hence has three
simple strictly positive real eigenvalues) yet is not totally positive because its `(0, 2)` entry
vanishes. -/
theorem exists_finPosBidiagProd_oscillatory_not_totallyPositive_fin_three :
    let a : Fin 1 → Fin 3 → ℝ := fun _ _ ↦ 1
    let d : Fin 3 → ℝ := fun _ ↦ 1
    let b : Fin 1 → Fin 3 → ℝ := fun _ _ ↦ 1
    let A : Matrix (Fin 3) (Fin 3) ℝ := finPosBidiagProd a d b
    A = of ![![1, 1, 0], ![1, 2, 1], ![0, 1, 2]] ∧
      A.IsOscillatory ∧ ¬ A.IsTotallyPositive ∧
      ∃ lam : Fin 3 → ℝ, StrictAnti lam ∧ (∀ k, 0 < lam k) ∧
        A.charpoly = ∏ k : Fin 3, (X - C (lam k)) := by
  intro a d b A
  have hA_eq : A = of ![![1, 1, 0], ![1, 2, 1], ![0, 1, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, finPosBidiagProd_def, Matrix.mul_apply, Fin.sum_univ_three, a, d, b] <;> norm_num
  have hOsc : A.IsOscillatory :=
    isOscillatory_finPosBidiagProd Nat.one_pos Nat.one_pos
      (fun _ _ _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun _ _ _ ↦ zero_lt_one)
  have hnotTP : ¬ A.IsTotallyPositive := fun hTP ↦ by
    have h02 := hTP.entry_pos (0 : Fin 3) (2 : Fin 3)
    rw [hA_eq] at h02; simp at h02
  exact ⟨hA_eq, hOsc, hnotTP, hOsc.exists_strictAnti_pos_charpoly (by omega)⟩

end Witnesses

end Matrix
