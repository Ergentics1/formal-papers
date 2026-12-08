/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Power-Sum Isomorphism, the Jack Inner Product, and the Thoma Cone

Over a commutative $\mathbb{Q}$-algebra $R$, `TauCeti.SymmetricFunction R` is freely generated as
a polynomial algebra by $p_1, p_2, \dots$. This module develops:

1. **Power-sum algebra isomorphism & universal property**:
   `PaperLib.SymmetricFunction.psumAlgEquiv`, `PaperLib.SymmetricFunction.algHom_ext_psum`,
   and `PaperLib.SymmetricFunction.psumLift`.
2. **Jack inner product & $\theta$-involution**: `PaperLib.stableJackInner`,
   `PaperLib.SymmetricFunction.jackInner`, and `PaperLib.SymmetricFunction.omegaTheta` (symmetry,
   positive-definiteness for $\theta > 0$, nondegeneracy for $\theta \ne 0$, specialization to
   `TauCeti.SymmetricFunction.hallInner` and `TauCeti.SymmetricFunction.omega` at $\theta = 1$, and
   duality).
3. **Specializations & the Thoma cone**: `PaperLib.SymmetricFunction.specUnion`,
   `PaperLib.SymmetricFunction.specNSmul`, `PaperLib.SymmetricFunction.ThomaCone`,
   `PaperLib.SymmetricFunction.thomaSpec`, `PaperLib.SymmetricFunction.thomaSpec_pureAlpha`,
   `PaperLib.SymmetricFunction.thomaSpec_pureBeta`,
   `PaperLib.SymmetricFunction.thomaSpec_plancherel`, and
   `PaperLib.SymmetricFunction.thomaSpec_injective`.
-/

public section

namespace PaperLib

open TauCeti DirectSum Finset MvPolynomial

/-! ### 1. Power-sum algebra isomorphism and universal property -/

namespace SymmetricFunction

open TauCeti.SymmetricFunction

section PsumAlgEquiv

/-- Algebra homomorphism $R[X_0, X_1, \dots] \to \Lambda_R$ sending $X_r \mapsto p_{r+1}$. -/
@[expose] noncomputable def psumAlgHom (R : Type*) [CommSemiring R] :
    MvPolynomial ℕ R →ₐ[R] SymmetricFunction R :=
  aeval fun r ↦ DirectSum.of _ (r + 1) (stablePsum R (Nat.succ_ne_zero r))

/-- Definitional expansion of `PaperLib.SymmetricFunction.psumAlgHom`. -/
theorem psumAlgHom_def (R : Type*) [CommSemiring R] :
    psumAlgHom R = aeval fun r ↦ DirectSum.of _ (r + 1) (stablePsum R (Nat.succ_ne_zero r)) :=
  (rfl)

@[simp, grind =] theorem psumAlgHom_X (R : Type*) [CommSemiring R] (r : ℕ) :
    psumAlgHom R (X r) = DirectSum.of _ (r + 1) (stablePsum R (Nat.succ_ne_zero r)) :=
  aeval_X _ _

private noncomputable def gradedPsumBasis (R : Type*) [CommRing R] [Algebra ℚ R] :
    Module.Basis (Σ n : ℕ, n.Partition) R (SymmetricFunction R) :=
  DFinsupp.basis (stablePsumBasis R)

private theorem gradedPsumBasis_apply (R : Type*) [CommRing R] [Algebra ℚ R]
    (p : Σ n : ℕ, n.Partition) :
    gradedPsumBasis R p = DirectSum.of _ p.1 (stablePsumPartBases R p.2) := by
  refine (gradedPsumBasis R).repr.injective ?_; ext ⟨b, mu⟩
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  change _ = (stablePsumBasis R b).repr ((DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m))
    p.1 (stablePsumPartBases R p.2)) b) mu
  obtain ⟨a, lam⟩ := p; obtain rfl | hne := eq_or_ne b a
  · rw [DirectSum.of_eq_same, ← stablePsumBasis_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    exact if_congr
      ⟨fun h ↦ (Sigma.mk.inj_iff.mp h).2.eq, fun h ↦ congrArg (Sigma.mk b) h⟩ rfl rfl
  · rw [DirectSum.of_eq_of_ne _ _ _ hne, map_zero, Finsupp.zero_apply,
      ite_eq_right fun h ↦ hne (congrArg Sigma.fst h).symm]

private def expToPartParts (s : ℕ →₀ ℕ) : Multiset ℕ :=
  s.sum fun r c ↦ Multiset.replicate c (r + 1)

private def expToPart (s : ℕ →₀ ℕ) : Σ n : ℕ, n.Partition :=
  ⟨(expToPartParts s).sum, ⟨expToPartParts s, fun {k} hk ↦ by
    rw [expToPartParts, Finsupp.sum, Multiset.mem_sum] at hk
    obtain ⟨r, _, hkr⟩ := hk; obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hkr
    exact Nat.succ_pos r, rfl⟩⟩

private noncomputable def partToExp (p : Σ n : ℕ, n.Partition) : ℕ →₀ ℕ :=
  Finsupp.onFinset (p.2.parts.toFinset.image (· - 1)) (fun r ↦ p.2.parts.count (r + 1))
    fun _ hr ↦ Finset.mem_image.mpr ⟨_ + 1,
      Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hr)), by omega⟩

private theorem count_sum_replicate (F : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (∑ x ∈ F, Multiset.replicate (f x) (x + 1)).count k =
      if 0 < k ∧ k - 1 ∈ F then f (k - 1) else 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Multiset.count_add, Multiset.count_replicate, ih]
    by_cases hka : k = a + 1
    · subst hka; simp [ha]
    · rw [ite_eq_right fun h ↦ hka h.symm, zero_add]
      by_cases hk0 : 0 < k
      · simp [hk0, show k - 1 ≠ a by omega]
      · simp [hk0]

private theorem expToPart_equiv_left (s : ℕ →₀ ℕ) : partToExp (expToPart s) = s := by
  ext r; simp only [partToExp, Finsupp.onFinset_apply, expToPart, expToPartParts, Finsupp.sum,
    count_sum_replicate, Nat.succ_pos, Nat.add_sub_cancel, true_and]
  split_ifs with hr <;> [rfl; exact (Finsupp.notMem_support_iff.mp hr).symm]

private theorem expToPart_equiv_right (p : Σ n : ℕ, n.Partition) :
    expToPart (partToExp p) = p := by
  obtain ⟨n, μ⟩ := p
  have hparts : expToPartParts (partToExp ⟨n, μ⟩) = μ.parts := by
    refine Multiset.ext.mpr fun k ↦ ?_
    rw [expToPartParts, Finsupp.sum, count_sum_replicate, partToExp]
    simp only [Finsupp.onFinset_apply]
    split_ifs with hk
    · rw [show k - 1 + 1 = k by omega]
    · by_cases hk0 : 0 < k
      · simpa [partToExp, show k - 1 + 1 = k by omega] using
          (Finsupp.notMem_support_iff.mp fun hm ↦ hk ⟨hk0, hm⟩).symm
      · exact (Multiset.count_eq_zero.mpr fun hm ↦ hk0 (μ.parts_pos hm)).symm
  cases h : expToPart (partToExp ⟨n, μ⟩) with
  | mk m ν =>
    have hm : m = n := (congrArg Sigma.fst h).symm.trans
      (by change (expToPartParts (partToExp ⟨n, μ⟩)).sum = n; rw [hparts, μ.parts_sum])
    subst hm; exact congrArg (Sigma.mk m) (Nat.Partition.ext
      ((congrArg (fun q : Σ a : ℕ, a.Partition ↦ q.2.parts) h).symm.trans hparts))

private theorem prod_map_sum_replicate {A : Type*} [CommMonoid A] (F : Finset ℕ) (f : ℕ → ℕ)
    (g : ℕ → A) : ((∑ r ∈ F, Multiset.replicate (f r) (r + 1)).map g).prod =
      ∏ r ∈ F, g (r + 1) ^ f r := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate, ih, Finset.prod_insert ha]

private theorem psumAlgHom_monomial {R : Type*} [CommRing R] [Algebra ℚ R]
    (s : ℕ →₀ ℕ) (a : R) :
    psumAlgHom R (monomial s a) = a • gradedPsumBasis R (expToPart s) := by
  rw [monomial_eq, map_mul, psumAlgHom_def, aeval_C, gradedPsumBasis_apply, of_stablePsumPart_bases,
    Algebra.smul_def, Finsupp.prod, map_prod]; congr 1
  let g : ℕ → SymmetricFunction R := fun k ↦
    if hk : 0 < k then DirectSum.of _ k (stablePsum R (Nat.pos_iff_ne_zero.mp hk)) else 1
  have hpmap : Multiset.pmap (fun k hk ↦ (DirectSum.of _ k (stablePsum R
      (Nat.pos_iff_ne_zero.mp hk)) : SymmetricFunction R)) (expToPart s).2.parts
      (fun _ hk ↦ (expToPart s).2.parts_pos hk) = (expToPart s).2.parts.map g := by
    rw [← Multiset.pmap_eq_map (fun k ↦ 0 < k) g _ fun _ hk ↦ (expToPart s).2.parts_pos hk]
    exact Multiset.pmap_congr (q := fun k ↦ 0 < k) _ (H₁ := _) (H₂ := _)
      fun _ _ hk _ ↦ by simp [g, hk]
  rw [hpmap]; dsimp only [expToPart, expToPartParts]; rw [Finsupp.sum, prod_map_sum_replicate]
  exact (Finset.prod_congr rfl fun r _ ↦ by rw [map_pow, aeval_X]; simp [g]).symm

private theorem gradedPsumBasis_repr_psumAlgHom {R : Type*} [CommRing R] [Algebra ℚ R]
    (p : MvPolynomial ℕ R) (u : Σ n : ℕ, n.Partition) :
    (gradedPsumBasis R).repr (psumAlgHom R p) u = p.coeff (partToExp u) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [psumAlgHom_monomial, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, coeff_monomial]
    exact if_congr ⟨fun h ↦ by rw [← h, expToPart_equiv_left],
      fun h ↦ by rw [h, expToPart_equiv_right]⟩ rfl rfl
  | add p q hp hq => simp [map_add, hp, hq]

section
variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Over a commutative $\mathbb{Q}$-algebra $R$, `psumAlgHom R` is bijective. -/
theorem psumAlgHom_bijective : Function.Bijective (psumAlgHom R) := by
  refine ⟨fun p q hpq ↦ ?_, fun x ↦ ?_⟩
  · ext s; have h1 := gradedPsumBasis_repr_psumAlgHom p (expToPart s)
    have h2 := gradedPsumBasis_repr_psumAlgHom q (expToPart s)
    rw [expToPart_equiv_left] at h1 h2; rw [← h1, ← h2, hpq]
  · refine ⟨∑ u ∈ ((gradedPsumBasis R).repr x).support,
        monomial (partToExp u) ((gradedPsumBasis R).repr x u), ?_⟩
    rw [map_sum]; conv_rhs => rw [← (gradedPsumBasis R).linearCombination_repr x,
      Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [psumAlgHom_monomial, expToPart_equiv_right]

/-- **Power-sum algebra isomorphism**: $R[X_0, X_1, \dots] \simeq_R \Lambda_R$ via
$X_r \mapsto p_{r+1}$. -/
@[expose] noncomputable def psumAlgEquiv : MvPolynomial ℕ R ≃ₐ[R] SymmetricFunction R :=
  AlgEquiv.ofBijective (psumAlgHom R) (psumAlgHom_bijective R)

@[simp, grind =] theorem psumAlgEquiv_apply (p : MvPolynomial ℕ R) :
    psumAlgEquiv R p = psumAlgHom R p := (rfl)

@[simp, grind =] theorem psumAlgEquiv_symm_of_stablePsum (r : ℕ) :
    (psumAlgEquiv R).symm (DirectSum.of _ (r + 1) (stablePsum R (Nat.succ_ne_zero r))) = X r := by
  rw [AlgEquiv.symm_apply_eq, psumAlgEquiv_apply, psumAlgHom_X]
end

section
variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Two $R$-algebra homomorphisms out of $\Lambda_R$ are equal iff they agree on all $p_k$. -/
theorem algHom_ext_psum {A : Type*} [Semiring A] [Algebra R A]
    {f g : SymmetricFunction R →ₐ[R] A} :
    f = g ↔ ∀ (k : ℕ) (hk : k ≠ 0),
      f (DirectSum.of _ k (stablePsum R hk)) = g (DirectSum.of _ k (stablePsum R hk)) := by
  refine ⟨fun h k _ ↦ by rw [h], fun h ↦ AlgHom.ext fun x ↦ ?_⟩
  obtain ⟨p, rfl⟩ := (psumAlgEquiv R).surjective x
  exact DFunLike.congr_fun (MvPolynomial.algHom_ext (f := f.comp (psumAlgEquiv R).toAlgHom)
    (g := g.comp (psumAlgEquiv R).toAlgHom) fun r ↦ by
      simpa using h (r + 1) (Nat.succ_ne_zero r)) p

/-- Universal property of $\Lambda_R$: constructs the $R$-algebra homomorphism $\Lambda_R \to A$
sending $p_k \mapsto v_k$ for all $k \ge 1$. -/
@[expose] noncomputable def psumLift {A : Type*} [CommSemiring A] [Algebra R A] (v : ℕ → A) :
    SymmetricFunction R →ₐ[R] A :=
  (aeval fun r ↦ v (r + 1)).comp (psumAlgEquiv R).symm.toAlgHom

/-- Definitional expansion of `PaperLib.SymmetricFunction.psumLift`. -/
theorem psumLift_def {A : Type*} [CommSemiring A] [Algebra R A] (v : ℕ → A) :
    psumLift v = (aeval fun r ↦ v (r + 1)).comp (psumAlgEquiv R).symm.toAlgHom := (rfl)

@[simp, grind =] theorem psumLift_of_stablePsum {A : Type*} [CommSemiring A] [Algebra R A]
    (v : ℕ → A) {k : ℕ} (hk : k ≠ 0) :
    psumLift v (DirectSum.of _ k (stablePsum R hk)) = v k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [psumLift_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, psumAlgEquiv_symm_of_stablePsum,
    aeval_X]

@[simp, grind =] theorem psumLift_of_stablePsumPart {A : Type*} [CommSemiring A] [Algebra R A]
    (v : ℕ → A) {n : ℕ} (μ : n.Partition) :
    psumLift v (DirectSum.of _ n (stablePsumPartBases R μ)) = (μ.parts.map v).prod := by
  rw [of_stablePsumPart_bases]
  suffices h : ∀ (s : Multiset ℕ) (hs : ∀ k ∈ s, 0 < k),
      psumLift v (Multiset.pmap (fun k hk ↦ (DirectSum.of _ k (stablePsum R
        (Nat.pos_iff_ne_zero.mp hk)) : SymmetricFunction R)) s hs).prod = (s.map v).prod from
    h μ.parts fun _ hk ↦ μ.parts_pos hk
  intro s; induction s using Multiset.induction with
  | empty => intro _; simp
  | cons a s ih =>
    intro hs; rw [Multiset.pmap_cons, Multiset.prod_cons, map_mul, psumLift_of_stablePsum,
      ih fun k hk ↦ hs k (Multiset.mem_cons_of_mem hk), Multiset.map_cons, Multiset.prod_cons]
end
end PsumAlgEquiv
end SymmetricFunction

/-! ### 2. The Jack inner product and the $\theta$-involution -/

section StableJackInner

/-- **The degree-$n$ Jack inner product** $\langle p_\mu, p_\nu \rangle_\theta =
\delta_{\mu,\nu} z_\mu \theta^{-\ell(\mu)}$ on $\Lambda_{\mathbb{R}}^n$. -/
@[expose] noncomputable def stableJackInner (θ : ℝ) (n : ℕ) :
    stableSymmetricSubmodule ℝ n →ₗ[ℝ] stableSymmetricSubmodule ℝ n →ₗ[ℝ] ℝ :=
  (stablePsumBasis ℝ n).constr ℝ fun μ ↦ (stablePsumBasis ℝ n).constr ℝ fun ν ↦
    if μ = ν then (zPart μ : ℝ) * θ ^ (-(μ.parts.card : ℤ)) else 0

/-- Definitional expansion of `PaperLib.stableJackInner`. -/
theorem stableJackInner_def (θ : ℝ) (n : ℕ) :
    stableJackInner θ n = (stablePsumBasis ℝ n).constr ℝ fun μ ↦
      (stablePsumBasis ℝ n).constr ℝ fun ν ↦
        if μ = ν then (zPart μ : ℝ) * θ ^ (-(μ.parts.card : ℤ)) else 0 := (rfl)

@[simp, grind =] theorem stableJackInner_stablePsumPart (θ : ℝ) {n : ℕ} (μ ν : n.Partition) :
    stableJackInner θ n (stablePsumPartBases ℝ μ) (stablePsumPartBases ℝ ν) =
      if μ = ν then (zPart μ : ℝ) * θ ^ (-(μ.parts.card : ℤ)) else 0 := by
  rw [stableJackInner_def, ← stablePsumBasis_apply, ← stablePsumBasis_apply,
    Module.Basis.constr_basis, Module.Basis.constr_basis]

/-- Coordinate formula for `PaperLib.stableJackInner` in the power-sum basis. -/
theorem stableJackInner_apply (θ : ℝ) {n : ℕ} (f g : stableSymmetricSubmodule ℝ n) :
    stableJackInner θ n f g = ∑ μ : n.Partition, (stablePsumBasis ℝ n).repr f μ *
      (stablePsumBasis ℝ n).repr g μ * ((zPart μ : ℝ) * θ ^ (-(μ.parts.card : ℤ))) := by
  conv_lhs => rw [← (stablePsumBasis ℝ n).sum_repr f, ← (stablePsumBasis ℝ n).sum_repr g]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    stablePsumBasis_apply, stableJackInner_stablePsumPart, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-- Symmetry of the degree-$n$ Jack inner product. -/
theorem stableJackInner_comm (θ : ℝ) {n : ℕ} (f g : stableSymmetricSubmodule ℝ n) :
    stableJackInner θ n f g = stableJackInner θ n g f := by
  simp only [stableJackInner_apply, mul_comm]

/-- `PaperLib.stableJackInner` is a symmetric bilinear form. -/
theorem isSymm_stableJackInner (θ : ℝ) (n : ℕ) : (stableJackInner θ n).IsSymm :=
  LinearMap.isSymm_def.mpr fun f g ↦ stableJackInner_comm θ f g

/-- At $\theta = 1$, `PaperLib.stableJackInner` coincides with `TauCeti.stableHallInner`. -/
@[simp, grind =] theorem stableJackInner_one_eq_stableHallInner (n : ℕ) :
    stableJackInner 1 n = stableHallInner ℝ n :=
  LinearMap.BilinForm.ext_basis (stablePsumBasis ℝ n) fun μ ν ↦ by
    rw [stablePsumBasis_apply, stablePsumBasis_apply, stableJackInner_stablePsumPart,
      stableHallInner_stablePsumPart]; simp

/-- Positive-definiteness of `PaperLib.stableJackInner` for $\theta > 0$. -/
theorem stableJackInner_self_pos {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    {f : stableSymmetricSubmodule ℝ n} (hf : f ≠ 0) : 0 < stableJackInner θ n f f := by
  rw [stableJackInner_apply]
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ : n.Partition, (stablePsumBasis ℝ n).repr f μ ≠ 0 := by
    by_contra! h; exact hf ((stablePsumBasis ℝ n).ext_elem fun μ ↦ by simp [h μ])
  exact lt_of_lt_of_le (mul_pos (mul_self_pos.mpr hμ₀)
      (mul_pos (Nat.cast_pos.mpr (zPart_pos μ₀)) (zpow_pos hθ _)))
    (Finset.single_le_sum (fun μ _ ↦ mul_nonneg (mul_self_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (zpow_pos hθ _).le)) (Finset.mem_univ μ₀))

/-- Nondegeneracy of `PaperLib.stableJackInner` for $\theta \ne 0$. -/
theorem stableJackInner_nondegenerate {θ : ℝ} (hθ : θ ≠ 0) (n : ℕ) :
    (stableJackInner θ n).Nondegenerate := by
  have hl : LinearMap.SeparatingLeft (stableJackInner θ n) := fun f hf ↦ by
    refine (stablePsumBasis ℝ n).ext_elem fun μ ↦ ?_
    have h0 := hf (stablePsumPartBases ℝ μ); rw [stableJackInner_apply] at h0
    simp only [stablePsumBasis_repr_stablePsumPart, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, eq_comm (a := μ), Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, map_zero, Finsupp.zero_apply] at h0 ⊢
    exact (mul_eq_zero.mp h0).resolve_right
      (mul_ne_zero (Nat.cast_ne_zero.mpr (zPart_pos μ).ne') (zpow_ne_zero _ hθ))
  exact ⟨hl, fun g hg ↦ hl g fun f ↦ (stableJackInner_comm θ g f).trans (hg f)⟩
end StableJackInner

namespace SymmetricFunction

open TauCeti.SymmetricFunction

section JackInner

/-- **The graded Jack inner product** $\langle \cdot, \cdot \rangle_\theta$ on
$\Lambda_{\mathbb{R}}$. -/
@[expose] noncomputable def jackInner (θ : ℝ) : LinearMap.BilinForm ℝ (SymmetricFunction ℝ) :=
  DirectSum.toModule ℝ ℕ _ fun n ↦ LinearMap.compl₂ (stableJackInner θ n)
    (DirectSum.component ℝ ℕ (fun m ↦ stableSymmetricSubmodule ℝ m) n)

/-- Definitional expansion of `PaperLib.SymmetricFunction.jackInner`. -/
theorem jackInner_def (θ : ℝ) :
    jackInner θ = DirectSum.toModule ℝ ℕ _ fun n ↦ LinearMap.compl₂ (stableJackInner θ n)
      (DirectSum.component ℝ ℕ (fun m ↦ stableSymmetricSubmodule ℝ m) n) := (rfl)

@[simp, grind =] theorem jackInner_of_left (θ : ℝ) (n : ℕ)
    (f : stableSymmetricSubmodule ℝ n) (y : SymmetricFunction ℝ) :
    jackInner θ (DirectSum.of _ n f) y = stableJackInner θ n f (y n) := by
  change (jackInner θ (DirectSum.lof ℝ ℕ (fun m ↦ stableSymmetricSubmodule ℝ m) n f)) y = _
  rw [jackInner_def, DirectSum.toModule_lof, LinearMap.compl₂_apply,
    ← DirectSum.apply_eq_component]

/-- Symmetry of the graded Jack inner product on $\Lambda_{\mathbb{R}}$. -/
theorem jackInner_comm (θ : ℝ) (x y : SymmetricFunction ℝ) :
    jackInner θ x y = jackInner θ y x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add _ _ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | of n f => induction y using DirectSum.induction_on with
    | zero => simp
    | add _ _ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
    | of m g =>
      obtain rfl | h := eq_or_ne n m
      · simp only [jackInner_of_left, DirectSum.of_eq_same, stableJackInner_comm]
      · simp only [jackInner_of_left, DirectSum.of_eq_of_ne _ _ _ h,
          DirectSum.of_eq_of_ne _ _ _ h.symm, map_zero]

@[simp, grind =] theorem jackInner_of_right (θ : ℝ) (x : SymmetricFunction ℝ) (n : ℕ)
    (g : stableSymmetricSubmodule ℝ n) :
    jackInner θ x (DirectSum.of _ n g) = stableJackInner θ n (x n) g := by
  rw [jackInner_comm, jackInner_of_left, stableJackInner_comm]

/-- On homogeneous elements of the same degree $n$, `jackInner` agrees with `stableJackInner`. -/
theorem jackInner_of_same (θ : ℝ) (n : ℕ) (f g : stableSymmetricSubmodule ℝ n) :
    jackInner θ (DirectSum.of _ n f) (DirectSum.of _ n g) = stableJackInner θ n f g := by
  rw [jackInner_of_left, DirectSum.of_eq_same]

/-- Homogeneous symmetric functions of distinct degrees are orthogonal under `jackInner`. -/
theorem jackInner_of_ne (θ : ℝ) {n m : ℕ} (hnm : n ≠ m)
    (f : stableSymmetricSubmodule ℝ n) (g : stableSymmetricSubmodule ℝ m) :
    jackInner θ (DirectSum.of _ n f) (DirectSum.of _ m g) = 0 := by
  rw [jackInner_of_left, DirectSum.of_eq_of_ne _ _ _ hnm, map_zero]

/-- General evaluation of `PaperLib.SymmetricFunction.jackInner` on homogeneous summands. -/
theorem jackInner_of_of (θ : ℝ) (n m : ℕ) (f : stableSymmetricSubmodule ℝ n)
    (g : stableSymmetricSubmodule ℝ m) : jackInner θ (DirectSum.of _ n f) (DirectSum.of _ m g) =
      if h : n = m then stableJackInner θ n f (h ▸ g) else 0 := by
  split_ifs with h
  · subst h; exact jackInner_of_same θ n f g
  · exact jackInner_of_ne θ h f g

/-- `PaperLib.SymmetricFunction.jackInner` is a symmetric bilinear form on
$\Lambda_{\mathbb{R}}$. -/
theorem isSymm_jackInner (θ : ℝ) : (jackInner θ).IsSymm :=
  (LinearMap.BilinForm.isSymm_def (B := jackInner θ)).mpr (jackInner_comm θ)

/-- At $\theta = 1$, `PaperLib.SymmetricFunction.jackInner` agrees with `hallInner ℝ`. -/
@[simp, grind =] theorem jackInner_one_eq_hallInner : jackInner 1 = hallInner ℝ := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  induction x using DirectSum.induction_on with
  | zero => simp
  | add _ _ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | of n f => rw [jackInner_of_left, hallInner_of_left, stableJackInner_one_eq_stableHallInner]

/-- Positive-definiteness of `PaperLib.SymmetricFunction.jackInner` for $\theta > 0$. -/
theorem jackInner_self_pos {θ : ℝ} (hθ : 0 < θ) {x : SymmetricFunction ℝ} (hx : x ≠ 0) :
    0 < jackInner θ x x := by
  have hsupp (z : SymmetricFunction ℝ) : ∃ S : Finset ℕ, ∀ n ∉ S, z n = 0 := by
    induction z using DirectSum.induction_on with
    | zero => exact ⟨∅, fun _ _ ↦ rfl⟩
    | add _ _ h₁ h₂ =>
      obtain ⟨S₁, h₁⟩ := h₁; obtain ⟨S₂, h₂⟩ := h₂
      exact ⟨S₁ ∪ S₂, fun n hn ↦ by
        simp only [Finset.mem_union, not_or] at hn
        rw [DirectSum.add_apply, h₁ n hn.1, h₂ n hn.2, add_zero]⟩
    | of k _ => exact ⟨{k}, fun n hn ↦
        DirectSum.of_eq_of_ne _ _ _ fun h ↦ hn (Finset.mem_singleton.mpr h)⟩
  obtain ⟨S, hS⟩ := hsupp x
  have hx_eq : x =
      ∑ n ∈ S, DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule ℝ m)) n (x n) := by
    refine DirectSum.ext fun n ↦ ?_; rw [DFinsupp.finsetSum_apply]; by_cases hn : n ∈ S
    · rw [Finset.sum_eq_single_of_mem n hn
        (f := fun a ↦ (DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule ℝ m)) a (x a)) n)
        (fun a _ hne ↦ DirectSum.of_eq_of_ne _ _ _ hne.symm), DirectSum.of_eq_same]
    · rw [Finset.sum_eq_zero fun a ha ↦ DirectSum.of_eq_of_ne _ _ _ fun h ↦ by
          subst h; exact hn ha, hS n hn]
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, x n₀ ≠ 0 := by by_contra! h; exact hx (DirectSum.ext h)
  have hsum : jackInner θ x x = ∑ n ∈ S, stableJackInner θ n (x n) (x n) := by
    rw [congrArg (fun z ↦ jackInner θ z x) hx_eq, map_sum, LinearMap.sum_apply]
    simp only [jackInner_of_left]
  rw [hsum]; refine lt_of_lt_of_le (stableJackInner_self_pos hθ hn₀)
    (Finset.single_le_sum (f := fun n ↦ stableJackInner θ n (x n) (x n)) (fun n _ ↦ by
      by_cases hn : x n = 0 <;> [simp [hn]; exact (stableJackInner_self_pos hθ hn).le])
      (by by_contra hnot; exact hn₀ (hS n₀ hnot)))

/-- Nondegeneracy of `PaperLib.SymmetricFunction.jackInner` for $\theta \ne 0$. -/
theorem jackInner_nondegenerate {θ : ℝ} (hθ : θ ≠ 0) : (jackInner θ).Nondegenerate :=
  have hl : LinearMap.SeparatingLeft (jackInner θ) := fun x hx ↦
    DirectSum.ext fun n ↦ (stableJackInner_nondegenerate hθ n).1 (x n) fun g ↦ by
      simpa only [jackInner_of_right] using hx (DirectSum.of _ n g)
  ⟨hl, fun y hy ↦ hl y fun x ↦ (jackInner_comm θ y x).trans (hy x)⟩
end JackInner

section OmegaTheta

/-- Algebra endomorphism on $\Lambda_{\mathbb{R}}$ sending
$p_k \mapsto (-1)^{k-1}\theta^{-1} p_k$. -/
@[expose] noncomputable def omegaThetaHom (θ : ℝ) :
    SymmetricFunction ℝ →ₐ[ℝ] SymmetricFunction ℝ :=
  psumLift fun k ↦ if hk : k = 0 then 0 else
    ((-1 : ℝ) ^ (k - 1) * θ⁻¹) • DirectSum.of _ k (stablePsum ℝ hk)

/-- Evaluation of `omegaThetaHom` on power-sum generators. -/
theorem omegaThetaHom_of_stablePsum (θ : ℝ) {k : ℕ} (hk : k ≠ 0) :
    omegaThetaHom θ (DirectSum.of _ k (stablePsum ℝ hk)) =
      ((-1 : ℝ) ^ (k - 1) * θ⁻¹) • DirectSum.of _ k (stablePsum ℝ hk) := by
  rw [omegaThetaHom, psumLift_of_stablePsum, dite_eq_right (fun h ↦ (hk h).elim)]

/-- Left inverse identity for `omegaThetaHom`. -/
theorem omegaThetaHom_comp_inv {θ : ℝ} (hθ : θ ≠ 0) :
    (omegaThetaHom θ).comp (omegaThetaHom θ⁻¹) = AlgHom.id ℝ (SymmetricFunction ℝ) :=
  algHom_ext_psum.mpr fun k hk ↦ by
    rw [AlgHom.comp_apply, AlgHom.id_apply, omegaThetaHom_of_stablePsum θ⁻¹ hk, map_smul,
      omegaThetaHom_of_stablePsum θ hk, smul_smul, inv_inv]
    have hs : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [show ((-1 : ℝ) ^ (k - 1) * θ) * ((-1 : ℝ) ^ (k - 1) * θ⁻¹) = 1 by
      linear_combination (θ * θ⁻¹) * hs + mul_inv_cancel₀ hθ, one_smul]

/-- Right inverse identity for `omegaThetaHom`. -/
theorem omegaThetaHom_inv_comp {θ : ℝ} (hθ : θ ≠ 0) :
    (omegaThetaHom θ⁻¹).comp (omegaThetaHom θ) = AlgHom.id ℝ (SymmetricFunction ℝ) := by
  simpa only [inv_inv] using omegaThetaHom_comp_inv (inv_ne_zero hθ)

/-- **The $\theta$-deformed involution** $\omega_\theta$ on $\Lambda_{\mathbb{R}}$, sending
$p_k \mapsto (-1)^{k-1} \theta^{-1} p_k$ for $k \ge 1$ when $\theta \ne 0$ (and `AlgEquiv.refl`
at $\theta = 0$). -/
@[expose] noncomputable def omegaTheta (θ : ℝ) : SymmetricFunction ℝ ≃ₐ[ℝ] SymmetricFunction ℝ :=
  if hθ : θ = 0 then AlgEquiv.refl
  else AlgEquiv.ofAlgHom (omegaThetaHom θ) (omegaThetaHom θ⁻¹)
    (omegaThetaHom_comp_inv hθ) (omegaThetaHom_inv_comp hθ)

/-- At $\theta = 0$, `omegaTheta 0` defaults to `AlgEquiv.refl`. -/
theorem omegaTheta_zero : omegaTheta 0 = AlgEquiv.refl := dite_eq_left rfl

@[simp, grind =] theorem omegaTheta_of_stablePsum {θ : ℝ} (hθ : θ ≠ 0) {k : ℕ}
    (hk : k ≠ 0) :
    omegaTheta θ (DirectSum.of _ k (stablePsum ℝ hk)) =
      ((-1 : ℝ) ^ (k - 1) * θ⁻¹) • DirectSum.of _ k (stablePsum ℝ hk) := by
  rw [omegaTheta, dite_eq_right (fun h ↦ (hθ h).elim), AlgEquiv.ofAlgHom_apply,
    omegaThetaHom_of_stablePsum]

/-- At $\theta = 1$, `omegaTheta 1` equals the fundamental involution `omega ℝ`. -/
theorem omegaTheta_one_eq_omega : omegaTheta 1 = omega ℝ :=
  AlgEquiv.ext fun x ↦ DFunLike.congr_fun ((algHom_ext_psum
    (f := (omegaTheta 1).toAlgHom) (g := (omega ℝ).toAlgHom)).mpr fun k hk ↦ by
      have hpow : (-1 : SymmetricFunction ℝ) ^ (k + 1) = (-1 : SymmetricFunction ℝ) ^ (k - 1) := by
        rw [show k + 1 = k - 1 + 2 by omega, pow_add, neg_one_sq, mul_one]
      simp [omegaTheta_of_stablePsum one_ne_zero hk, Algebra.smul_def, hpow]) x

/-- Composing `omegaTheta θ` with `omegaTheta θ⁻¹` yields the identity for $\theta \ne 0$. -/
theorem omegaTheta_comp_inv {θ : ℝ} (hθ : θ ≠ 0) :
    (omegaTheta θ).trans (omegaTheta θ⁻¹) = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ by
    simp only [omegaTheta, dite_eq_right (fun h ↦ (hθ h).elim),
      dite_eq_right (fun h ↦ (inv_ne_zero hθ h).elim), AlgEquiv.trans_apply,
      AlgEquiv.ofAlgHom_apply, AlgEquiv.coe_refl, id_eq]
    exact DFunLike.congr_fun (omegaThetaHom_inv_comp hθ) x

/-- For $\theta \ne 0$, the inverse of `omegaTheta θ` is `omegaTheta θ⁻¹`. -/
@[simp, grind =] theorem omegaTheta_symm {θ : ℝ} (hθ : θ ≠ 0) :
    (omegaTheta θ).symm = omegaTheta θ⁻¹ := by
  refine AlgEquiv.ext fun x ↦ (omegaTheta θ).injective ?_
  simpa [AlgEquiv.trans_apply, inv_inv] using
    (DFunLike.congr_fun (omegaTheta_comp_inv (inv_ne_zero hθ)) x).symm

@[simp, grind =] theorem omegaTheta_apply_stablePsumPart {θ : ℝ} (hθ : θ ≠ 0) {n : ℕ}
    (μ : n.Partition) : omegaTheta θ (DirectSum.of _ n (stablePsumPartBases ℝ μ)) =
      ((-1 : ℝ) ^ (n - μ.parts.card) * θ⁻¹ ^ μ.parts.card) •
        DirectSum.of _ n (stablePsumPartBases ℝ μ) := by
  rw [of_stablePsumPart_bases]
  suffices h : ∀ (s : Multiset ℕ) (hs : ∀ k ∈ s, 0 < k),
      omegaTheta θ (Multiset.pmap (fun k hk ↦ (DirectSum.of _ k (stablePsum ℝ
        (Nat.pos_iff_ne_zero.mp hk)) : SymmetricFunction ℝ)) s hs).prod =
        ((-1 : ℝ) ^ (s.sum - s.card) * θ⁻¹ ^ s.card) • (Multiset.pmap (fun k hk ↦
          (DirectSum.of _ k (stablePsum ℝ (Nat.pos_iff_ne_zero.mp hk)) :
            SymmetricFunction ℝ)) s hs).prod ∧ s.card ≤ s.sum by
    simpa [μ.parts_sum] using (h μ.parts fun _ hk ↦ μ.parts_pos hk).1
  intro s; induction s using Multiset.induction with
  | empty => intro _; simp
  | cons a s ih =>
    intro hs; obtain ⟨ihp, _⟩ := ih fun k hk ↦ hs k (Multiset.mem_cons_of_mem hk)
    have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a s)
    refine ⟨?_, by rw [Multiset.sum_cons, Multiset.card_cons]; omega⟩
    rw [Multiset.pmap_cons, Multiset.prod_cons, map_mul, omegaTheta_of_stablePsum hθ, ihp,
      smul_mul_smul_comm]
    congr 1; rw [Multiset.sum_cons, Multiset.card_cons, mul_mul_mul_comm, ← pow_add,
      show a - 1 + (s.sum - s.card) = a + s.sum - (s.card + 1) by omega, ← pow_succ']

/-- **Jack inner product duality under `omegaTheta`**: for $\theta \ne 0$,
$\langle \omega_\theta(x), \omega_\theta(y) \rangle_{\theta^{-1}} = \langle x, y \rangle_\theta$. -/
theorem jackInner_omegaTheta {θ : ℝ} (hθ : θ ≠ 0) (x y : SymmetricFunction ℝ) :
    jackInner θ⁻¹ (omegaTheta θ x) (omegaTheta θ y) = jackInner θ x y := by
  have hbasis {n m : ℕ} (μ : n.Partition) (ν : m.Partition) :
      jackInner θ⁻¹ (omegaTheta θ (DirectSum.of _ n (stablePsumPartBases ℝ μ)))
        (omegaTheta θ (DirectSum.of _ m (stablePsumPartBases ℝ ν))) =
        jackInner θ (DirectSum.of _ n (stablePsumPartBases ℝ μ))
          (DirectSum.of _ m (stablePsumPartBases ℝ ν)) := by
    rw [omegaTheta_apply_stablePsumPart hθ, omegaTheta_apply_stablePsumPart hθ, map_smul,
      map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, jackInner_of_of, jackInner_of_of]
    split_ifs with hnm <;> [subst hnm; simp]
    rw [stableJackInner_stablePsumPart, stableJackInner_stablePsumPart]
    split_ifs with hμν <;> [subst hμν; simp]
    have hsign : (-1 : ℝ) ^ (n - μ.parts.card) * (-1 : ℝ) ^ (n - μ.parts.card) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hpow :
        θ⁻¹ ^ μ.parts.card * (θ⁻¹ ^ μ.parts.card * (θ⁻¹) ^ (-(μ.parts.card : ℤ))) =
        θ ^ (-(μ.parts.card : ℤ)) := by
      rw [inv_zpow, zpow_neg, inv_inv, zpow_natCast, ← mul_pow, inv_mul_cancel₀ hθ, one_pow,
        mul_one, inv_pow]
    linear_combination (zPart μ : ℝ) * (θ⁻¹ ^ μ.parts.card * (θ⁻¹ ^ μ.parts.card *
      (θ⁻¹) ^ (-(μ.parts.card : ℤ)))) * hsign + (zPart μ : ℝ) * hpow
  have hdecomp {k : ℕ} (f : stableSymmetricSubmodule ℝ k) :
      (DirectSum.of _ k f : SymmetricFunction ℝ) = ∑ μ : k.Partition,
        (stablePsumBasis ℝ k).repr f μ • DirectSum.of _ k (stablePsumPartBases ℝ μ) := by
    conv_lhs => rw [← (stablePsumBasis ℝ k).sum_repr f, ← DirectSum.lof_eq_of (R := ℝ)]
    simp only [map_sum, map_smul, DirectSum.lof_eq_of, stablePsumBasis_apply]
  induction x using DirectSum.induction_on with
  | zero => simp
  | add _ _ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | of n f => induction y using DirectSum.induction_on with
    | zero => simp
    | add _ _ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
    | of m g => rw [hdecomp f, hdecomp g]; simp only [map_sum, LinearMap.sum_apply,
        map_smul, LinearMap.smul_apply, smul_eq_mul, hbasis]
end OmegaTheta
end SymmetricFunction

/-! ### 3. Specializations and the Thoma cone -/

namespace SymmetricFunction

open TauCeti.SymmetricFunction

section SpecOperations

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Union of two specializations** $(\rho_1, \rho_2) := \rho_1 \boxplus \rho_2$. -/
@[expose] noncomputable def specUnion (ρ₁ ρ₂ : SymmetricFunction R →ₐ[R] A) :
    SymmetricFunction R →ₐ[R] A := plethysmAdd ρ₁ ρ₂

/-- Definitional expansion of `PaperLib.SymmetricFunction.specUnion`. -/
theorem specUnion_def (ρ₁ ρ₂ : SymmetricFunction R →ₐ[R] A) :
    specUnion ρ₁ ρ₂ = plethysmAdd ρ₁ ρ₂ := (rfl)

@[simp, grind =] theorem specUnion_of_stablePsum (ρ₁ ρ₂ : SymmetricFunction R →ₐ[R] A)
    {k : ℕ} (hk : k ≠ 0) : specUnion ρ₁ ρ₂ (DirectSum.of _ k (stablePsum R hk)) =
      ρ₁ (DirectSum.of _ k (stablePsum R hk)) + ρ₂ (DirectSum.of _ k (stablePsum R hk)) :=
  plethysmAdd_of_stablePsum ρ₁ ρ₂ hk

/-- Commutativity of specialization union. -/
theorem specUnion_comm (ρ₁ ρ₂ : SymmetricFunction R →ₐ[R] A) :
    specUnion ρ₁ ρ₂ = specUnion ρ₂ ρ₁ := plethysmAdd_comm ρ₁ ρ₂

/-- Associativity of specialization union. -/
theorem specUnion_assoc (ρ₁ ρ₂ ρ₃ : SymmetricFunction R →ₐ[R] A) :
    specUnion (specUnion ρ₁ ρ₂) ρ₃ = specUnion ρ₁ (specUnion ρ₂ ρ₃) :=
  plethysmAdd_assoc ρ₁ ρ₂ ρ₃

/-- **$n$-fold union specialization** $n\rho$ sending $p_k \mapsto n \rho(p_k)$ for $k \ge 1$. -/
@[expose] noncomputable def specNSmul :
    ℕ → (SymmetricFunction R →ₐ[R] A) → (SymmetricFunction R →ₐ[R] A)
  | 0, _ => (Algebra.ofId R A).comp (Bialgebra.counitAlgHom R (SymmetricFunction R))
  | n + 1, ρ => specUnion (specNSmul n ρ) ρ

@[simp, grind =] theorem specNSmul_zero (ρ : SymmetricFunction R →ₐ[R] A) :
    specNSmul 0 ρ = (Algebra.ofId R A).comp (Bialgebra.counitAlgHom R (SymmetricFunction R)) :=
  (rfl)

@[simp, grind =] theorem specNSmul_succ (n : ℕ) (ρ : SymmetricFunction R →ₐ[R] A) :
    specNSmul (n + 1) ρ = specUnion (specNSmul n ρ) ρ := (rfl)

@[simp, grind =] theorem specNSmul_of_stablePsum (n : ℕ) (ρ : SymmetricFunction R →ₐ[R] A)
    {k : ℕ} (hk : k ≠ 0) : specNSmul n ρ (DirectSum.of _ k (stablePsum R hk)) =
      (n : A) * ρ (DirectSum.of _ k (stablePsum R hk)) := by
  induction n with
  | zero => simp [specNSmul_zero, counit_of_ne_zero R hk]
  | succ n ih =>
    rw [specNSmul_succ, specUnion_of_stablePsum _ _ hk, ih, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]

end SpecOperations

section ThomaConeSection

/-- **The Thoma cone** $\Omega$: triples $(\alpha, \beta, \delta)$ of antitone nonnegative summable
sequences $\alpha, \beta : \mathbb{N} \to \mathbb{R}$ and $\delta \ge 0$ with
$\sum_{i=0}^\infty (\alpha_i + \beta_i) \le \delta$. -/
@[ext]
structure ThomaCone where
  /-- The alpha Thoma parameters $\alpha_0 \ge \alpha_1 \ge \dots \ge 0$. -/
  alpha : ℕ → ℝ
  /-- The beta Thoma parameters $\beta_0 \ge \beta_1 \ge \dots \ge 0$. -/
  beta : ℕ → ℝ
  /-- Non-negativity of the alpha parameters. -/
  alpha_nonneg : ∀ i, 0 ≤ alpha i
  /-- Non-negativity of the beta parameters. -/
  beta_nonneg : ∀ i, 0 ≤ beta i
  /-- Antitonicity $\alpha_0 \ge \alpha_1 \ge \dots$. -/
  alpha_antitone : Antitone alpha
  /-- Antitonicity $\beta_0 \ge \beta_1 \ge \dots$. -/
  beta_antitone : Antitone beta
  /-- The total mass / first power-sum parameter $\delta \ge 0$. -/
  delta : ℝ
  /-- Non-negativity of $\delta$. -/
  delta_nonneg : 0 ≤ delta
  /-- Summability of the alpha parameters. -/
  summable_alpha : Summable alpha
  /-- Summability of the beta parameters. -/
  summable_beta : Summable beta
  /-- Total mass constraint $\sum_{i=0}^\infty (\alpha_i + \beta_i) \le \delta$. -/
  tsum_add_le_delta : ∑' i, (alpha i + beta i) ≤ delta

namespace ThomaCone

/-- The zero point $(0, 0, 0)$ of the Thoma cone. -/
@[expose] def zero : ThomaCone where
  alpha := 0; beta := 0; alpha_nonneg := fun _ ↦ le_rfl; beta_nonneg := fun _ ↦ le_rfl
  alpha_antitone := antitone_const; beta_antitone := antitone_const; delta := 0
  delta_nonneg := le_rfl; summable_alpha := summable_zero; summable_beta := summable_zero
  tsum_add_le_delta := by simp

/-- Descending sort of a finite tuple extended by zeros to $\mathbb{N} \to \mathbb{R}$. -/
@[expose] noncomputable def sortExt {n : ℕ} (a : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hi : i < n then a (Tuple.sortDesc a ⟨i, hi⟩) else 0

/-- Non-negativity of `sortExt a` when `a ≥ 0`. -/
theorem sortExt_nonneg {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (i : ℕ) :
    0 ≤ sortExt a i := by by_cases hi : i < n <;> simp [sortExt, hi, ha]

/-- `sortExt a` is antitone when `a ≥ 0`. -/
theorem sortExt_antitone {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Antitone (sortExt a) := fun i j hij ↦ by
  by_cases hj : j < n
  · have hi : i < n := lt_of_le_of_lt hij hj; simp only [sortExt, hi, hj, ↓reduceDIte]
    exact Tuple.antitone_sortDesc a (Fin.mk_le_mk.mpr hij)
  · by_cases hi : i < n <;> simp [sortExt, hi, hj, ha]

/-- Power sums of `sortExt a` equal finite power sums of `a`. -/
theorem sortExt_pow_hasSum {n : ℕ} (a : Fin n → ℝ) {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun i ↦ sortExt a i ^ k) (∑ i : Fin n, a i ^ k) := by
  have hperm : ∑ i : Fin n, sortExt a i ^ k = ∑ i : Fin n, a (Tuple.sortDesc a i) ^ k :=
    Finset.sum_congr rfl fun i _ ↦ by simp [sortExt, i.isLt]
  have hsum : ∑ i ∈ Finset.range n, sortExt a i ^ k = ∑ i : Fin n, a i ^ k := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ sortExt a i ^ k), hperm]
    exact Equiv.sum_comp (Tuple.sortDesc a) fun i ↦ a i ^ k
  rw [← hsum]; exact hasSum_sum_of_ne_finset_zero fun i hi ↦ by
    simp [sortExt, show ¬ i < n by simpa using hi, zero_pow hk]

/-- `sortExt a` is summable. -/
theorem summable_sortExt {n : ℕ} (a : Fin n → ℝ) : Summable (sortExt a) := by
  simpa using (sortExt_pow_hasSum a one_ne_zero).summable

/-- `∑' i, sortExt a i ^ k = ∑ i : Fin n, a i ^ k` for $k \ne 0$. -/
theorem tsum_sortExt_pow {n : ℕ} (a : Fin n → ℝ) {k : ℕ} (hk : k ≠ 0) :
    ∑' i, sortExt a i ^ k = ∑ i : Fin n, a i ^ k := (sortExt_pow_hasSum a hk).tsum_eq

/-- **Pure alpha Thoma point** $\Alpha(a_0, \dots, a_{n-1})$. -/
@[expose] noncomputable def pureAlpha {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) : ThomaCone where
  alpha := sortExt a; beta := 0; alpha_nonneg := sortExt_nonneg ha; beta_nonneg := fun _ ↦ le_rfl
  alpha_antitone := sortExt_antitone ha; beta_antitone := antitone_const
  delta := ∑ i : Fin n, a i; delta_nonneg := Finset.sum_nonneg fun i _ ↦ ha i
  summable_alpha := summable_sortExt a; summable_beta := summable_zero
  tsum_add_le_delta := by simpa using (tsum_sortExt_pow a one_ne_zero).le

/-- **Pure beta Thoma point** $\Beta(b_0, \dots, b_{n-1})$. -/
@[expose] noncomputable def pureBeta {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) : ThomaCone where
  alpha := 0; beta := sortExt b; alpha_nonneg := fun _ ↦ le_rfl; beta_nonneg := sortExt_nonneg hb
  alpha_antitone := antitone_const; beta_antitone := sortExt_antitone hb
  delta := ∑ i : Fin n, b i; delta_nonneg := Finset.sum_nonneg fun i _ ↦ hb i
  summable_alpha := summable_zero; summable_beta := summable_sortExt b
  tsum_add_le_delta := by simpa using (tsum_sortExt_pow b one_ne_zero).le

/-- **Plancherel Thoma point** $\Planch(\delta)$ with $\alpha = \beta = 0$. -/
@[expose] def plancherel (δ : ℝ) (hδ : 0 ≤ δ) : ThomaCone where
  alpha := 0; beta := 0; alpha_nonneg := fun _ ↦ le_rfl; beta_nonneg := fun _ ↦ le_rfl
  alpha_antitone := antitone_const; beta_antitone := antitone_const; delta := δ
  delta_nonneg := hδ; summable_alpha := summable_zero; summable_beta := summable_zero
  tsum_add_le_delta := by simpa using hδ

@[simp, grind =] theorem zero_alpha (i : ℕ) : zero.alpha i = 0 := rfl

@[simp, grind =] theorem zero_beta (i : ℕ) : zero.beta i = 0 := rfl

@[simp, grind =] theorem zero_delta : zero.delta = 0 := rfl

@[simp, grind =] theorem pureAlpha_beta {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (i : ℕ) : (pureAlpha a ha).beta i = 0 := rfl

@[simp, grind =] theorem pureAlpha_delta {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (pureAlpha a ha).delta = ∑ i : Fin n, a i := rfl

@[simp, grind =] theorem pureBeta_alpha {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i)
    (i : ℕ) : (pureBeta b hb).alpha i = 0 := rfl

@[simp, grind =] theorem pureBeta_delta {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (pureBeta b hb).delta = ∑ i : Fin n, b i := rfl

@[simp, grind =] theorem plancherel_alpha (δ : ℝ) (hδ : 0 ≤ δ) (i : ℕ) :
    (plancherel δ hδ).alpha i = 0 := rfl

@[simp, grind =] theorem plancherel_beta (δ : ℝ) (hδ : 0 ≤ δ) (i : ℕ) :
    (plancherel δ hδ).beta i = 0 := rfl

@[simp, grind =] theorem plancherel_delta (δ : ℝ) (hδ : 0 ≤ δ) :
    (plancherel δ hδ).delta = δ := rfl

end ThomaCone

private theorem summable_antitone_pow {u : ℕ → ℝ} (hu_nn : ∀ i, 0 ≤ u i)
    (hu_anti : Antitone u) (hu_sum : Summable u) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun i ↦ u i ^ k := by
  refine .of_nonneg_of_le (fun i ↦ pow_nonneg (hu_nn i) k) (fun i ↦ ?_)
    (hu_sum.mul_left (u 0 ^ (k - 1)))
  conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hu_nn i) (hu_anti (Nat.zero_le i)) (k - 1)) (hu_nn i)

/-- Summability of $\sum_{i=0}^\infty (\alpha_i^k + (-\theta)^{k-1}\beta_i^k)$ for $k \ge 1$. -/
theorem summable_thomaSpec_term (θ : ℝ) (ω : ThomaCone) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun i ↦ ω.alpha i ^ k + (-θ) ^ (k - 1) * ω.beta i ^ k :=
  (summable_antitone_pow ω.alpha_nonneg ω.alpha_antitone ω.summable_alpha hk).add
    ((summable_antitone_pow ω.beta_nonneg ω.beta_antitone ω.summable_beta hk).mul_left _)

/-- **The Thoma specialization** $\rho_\omega : \Lambda_{\mathbb{R}} \to \mathbb{R}$ sending
$p_1 \mapsto \delta$ and $p_k \mapsto \sum_{i=0}^\infty (\alpha_i^k + (-\theta)^{k-1}\beta_i^k)$
for $k \ge 2$. -/
@[expose] noncomputable def thomaSpec (θ : ℝ) (ω : ThomaCone) : SymmetricFunction ℝ →ₐ[ℝ] ℝ :=
  psumLift fun k ↦
    if k = 1 then ω.delta else ∑' i, (ω.alpha i ^ k + (-θ) ^ (k - 1) * ω.beta i ^ k)

/-- Definitional expansion of `PaperLib.SymmetricFunction.thomaSpec`. -/
theorem thomaSpec_def (θ : ℝ) (ω : ThomaCone) :
    thomaSpec θ ω = psumLift fun k ↦ if k = 1 then ω.delta else
      ∑' i, (ω.alpha i ^ k + (-θ) ^ (k - 1) * ω.beta i ^ k) := (rfl)

@[simp, grind =] theorem thomaSpec_of_stablePsum (θ : ℝ) (ω : ThomaCone) {k : ℕ}
    (hk : k ≠ 0) : thomaSpec θ ω (DirectSum.of _ k (stablePsum ℝ hk)) =
      if k = 1 then ω.delta else ∑' i, (ω.alpha i ^ k + (-θ) ^ (k - 1) * ω.beta i ^ k) := by
  rw [thomaSpec_def, psumLift_of_stablePsum]

/-- Evaluation of `thomaSpec θ ω` on $p_1$ gives $\omega.\delta$. -/
theorem thomaSpec_of_stablePsum_one (θ : ℝ) (ω : ThomaCone) :
    thomaSpec θ ω (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) = ω.delta := by simp

/-- Evaluation of `thomaSpec θ ω` on $p_k$ for $k \ge 2$. -/
theorem thomaSpec_of_stablePsum_of_two_le (θ : ℝ) (ω : ThomaCone) {k : ℕ} (hk : 2 ≤ k) :
    thomaSpec θ ω (DirectSum.of _ k (stablePsum ℝ (by omega))) =
      ∑' i, (ω.alpha i ^ k + (-θ) ^ (k - 1) * ω.beta i ^ k) := by
  rw [thomaSpec_of_stablePsum, ite_eq_right (by omega)]

/-- **Pure alpha evaluation**: `thomaSpec θ (pureAlpha a ha)` evaluates $x_i \mapsto a_i$. -/
theorem thomaSpec_pureAlpha (θ : ℝ) {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    thomaSpec θ (ThomaCone.pureAlpha a ha) = (aeval a).comp (specialization ℝ n) := by
  refine algHom_ext_psum.mpr fun k hk ↦ ?_
  rw [thomaSpec_of_stablePsum, AlgHom.comp_apply, specialization_of,
    coe_stableSymmetricProj_stablePsum, psum, map_sum]; simp only [map_pow, aeval_X]
  split_ifs with hk1
  · subst hk1; simp
  · simp only [ThomaCone.pureAlpha_beta, zero_pow hk, mul_zero, add_zero]
    exact ThomaCone.tsum_sortExt_pow a hk

/-- **Pure beta evaluation**: for $\theta > 0$,
$\rho_{\Beta(b)} = \rho_{\Alpha(\theta b)} \circ \omega_\theta$. -/
theorem thomaSpec_pureBeta {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (b : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ b i) : thomaSpec θ (ThomaCone.pureBeta b hb) =
      (thomaSpec θ (ThomaCone.pureAlpha (fun i ↦ θ * b i)
        (fun i ↦ mul_nonneg hθ.le (hb i)))).comp (omegaTheta θ).toAlgHom := by
  refine algHom_ext_psum.mpr fun k hk ↦ ?_
  rw [thomaSpec_of_stablePsum, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    omegaTheta_of_stablePsum hθ.ne' hk, map_smul, thomaSpec_pureAlpha, AlgHom.comp_apply,
    specialization_of, coe_stableSymmetricProj_stablePsum, psum, map_sum, smul_eq_mul]
  simp only [map_pow, aeval_X, mul_pow, ← Finset.mul_sum]
  split_ifs with hk1
  · subst hk1; simp [Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hθ.ne']
  · simp only [ThomaCone.pureBeta_alpha, zero_pow hk, zero_add, tsum_mul_left]
    dsimp [ThomaCone.pureBeta]
    rw [ThomaCone.tsum_sortExt_pow b hk, show (-θ) ^ (k - 1) = (-1 : ℝ) ^ (k - 1) * θ ^ (k - 1)
      by rw [← mul_pow, neg_one_mul]]
    have hθk : θ⁻¹ * θ ^ k = θ ^ (k - 1) := by
      conv_lhs => rhs; rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul]
    linear_combination (∑ i : Fin n, b i ^ k) * ((-1 : ℝ) ^ (k - 1) * hθk.symm)

/-- **Plancherel evaluation**: `thomaSpec θ (plancherel δ hδ)` sends $p_1 \mapsto \delta$ and
$p_k \mapsto 0$ for $k \ge 2$. -/
theorem thomaSpec_plancherel (θ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {k : ℕ} (hk : k ≠ 0) :
    thomaSpec θ (ThomaCone.plancherel δ hδ) (DirectSum.of _ k (stablePsum ℝ hk)) =
      if k = 1 then δ else 0 := by
  rw [thomaSpec_of_stablePsum]; split_ifs with hk1 <;> simp [zero_pow hk]

/-! ### 4. Injectivity of the Thoma parameterization -/

private theorem antitone_pow_div_tendsto {u : ℕ → ℝ} (hu_nn : ∀ i, 0 ≤ u i)
    (hu_anti : Antitone u) (hu_sum : Summable u) {M : ℝ} (hM : 0 < M) (hu_le : ∀ i, u i ≤ M) :
    ∃ m : ℕ, (∀ i < m, u i = M) ∧ (∀ i ≥ m, u i < M) ∧
      Filter.Tendsto (fun k : ℕ ↦ (∑' i, u i ^ k) / M ^ k) Filter.atTop (nhds (m : ℝ)) := by
  have hex : ∃ N, u N < M :=
    let ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hu_sum.tendsto_atTop_zero.eventually (gt_mem_nhds hM)); ⟨N, hN N le_rfl⟩
  classical
  let m := Nat.find hex; have hm_lt : u m < M := Nat.find_spec hex
  have hbef : ∀ i < m, u i = M :=
    fun i hi ↦ le_antisymm (hu_le i) (not_lt.mp (Nat.find_min hex hi))
  refine ⟨m, hbef, fun i hi ↦ lt_of_le_of_lt (hu_anti hi) hm_lt, ?_⟩
  have hsplit (k : ℕ) (hk : 1 ≤ k) :
      (∑' i, u i ^ k) / M ^ k = (m : ℝ) + ∑' j, (u (m + j) / M) ^ k := by
    rw [← (summable_antitone_pow hu_nn hu_anti hu_sum hk).sum_add_tsum_nat_add m, add_div]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_congr rfl fun i hi ↦ by rw [hbef i (Finset.mem_range.mp hi)],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel_right₀ _ (pow_ne_zero k hM.ne')]
    · rw [← tsum_div_const]
      exact tsum_congr fun j ↦ by rw [div_pow, Nat.add_comm j m]
  have hshift : Summable fun j ↦ u (m + j) :=
    ((summable_nat_add_iff m).mpr hu_sum).congr fun j ↦ congrArg u (Nat.add_comm j m)
  have htail (k : ℕ) (hk : 1 ≤ k) : 0 ≤ ∑' j, (u (m + j) / M) ^ k ∧
      ∑' j, (u (m + j) / M) ^ k ≤ (u m / M) ^ (k - 1) * ((∑' j, u (m + j)) / M) := by
    have hnn (j : ℕ) : 0 ≤ (u (m + j) / M) ^ k := pow_nonneg (div_nonneg (hu_nn _) hM.le) k
    have hle (j : ℕ) : (u (m + j) / M) ^ k ≤ (u m / M) ^ (k - 1) * (u (m + j) / M) := by
      rw [show k = k - 1 + 1 by omega, pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (hu_nn _) hM.le)
        (div_le_div_of_nonneg_right (hu_anti (Nat.le_add_right m j)) hM.le) (k - 1))
        (div_nonneg (hu_nn _) hM.le)
    have hdom := (hshift.div_const M).mul_left ((u m / M) ^ (k - 1))
    exact ⟨tsum_nonneg hnn, ((Summable.of_nonneg_of_le hnn hle hdom).tsum_le_tsum hle
      hdom).trans_eq (by rw [tsum_mul_left, tsum_div_const])⟩
  have hlim0 : Filter.Tendsto (fun k : ℕ ↦ (u m / M) ^ (k - 1) * ((∑' j, u (m + j)) / M))
      Filter.atTop (nhds 0) := by
    simpa [zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (hu_nn m) hM.le) ((div_lt_one hM).mpr hm_lt)).comp
        (Filter.tendsto_sub_atTop_nat 1)).mul_const ((∑' j, u (m + j)) / M)
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
    (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ (htail k hk).1⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ (htail k hk).2⟩)
  simpa only [add_zero] using (tendsto_const_nhds (x := (m : ℝ)).add ht).congr'
    (by filter_upwards [Filter.eventually_ge_atTop 1] with k hk; exact (hsplit k hk).symm)

private structure PeeledPair (u₁ u₂ : ℕ → ℝ) where
  v₁ : ℕ → ℝ
  v₂ : ℕ → ℝ
  val : ℝ
  v₁_nn : ∀ i, 0 ≤ v₁ i
  v₂_nn : ∀ i, 0 ≤ v₂ i
  v₁_anti : Antitone v₁
  v₂_anti : Antitone v₂
  v₁_sum : Summable v₁
  v₂_sum : Summable v₂
  v₁_le : ∀ i, v₁ i ≤ val
  v₂_le : ∀ i, v₂ i ≤ val
  pos_ne : 0 < val → u₁ ≠ u₂
  mis : u₁ ≠ u₂ →
    0 < val ∧ ((v₁ 0 = val ∧ v₂ 0 < val) ∨ (v₂ 0 = val ∧ v₁ 0 < val))
  diff : ∀ {k : ℕ}, 1 ≤ k →
    ∑' i, v₁ i ^ k - ∑' i, v₂ i ^ k = ∑' i, u₁ i ^ k - ∑' i, u₂ i ^ k

private noncomputable def peelMismatch {u₁ u₂ : ℕ → ℝ} (hu₁_nn : ∀ i, 0 ≤ u₁ i)
    (hu₂_nn : ∀ i, 0 ≤ u₂ i) (hu₁_anti : Antitone u₁) (hu₂_anti : Antitone u₂)
    (hu₁_sum : Summable u₁) (hu₂_sum : Summable u₂) : PeeledPair u₁ u₂ := by
  classical
  by_cases heq : u₁ = u₂
  · exact ⟨0, 0, 0, fun _ ↦ le_rfl, fun _ ↦ le_rfl, antitone_const, antitone_const,
      summable_zero, summable_zero, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd heq h,
      fun {k} hk ↦ by subst heq; simp [zero_pow (by omega : k ≠ 0)]⟩
  · have hex : ∃ i, u₁ i ≠ u₂ i := Function.ne_iff.mp heq
    let i₀ := Nat.find hex; have hi₀ : u₁ i₀ ≠ u₂ i₀ := Nat.find_spec hex
    have hpre : ∀ j < i₀, u₁ j = u₂ j := fun j hj ↦ not_not.mp (Nat.find_min hex hj)
    let val := max (u₁ i₀) (u₂ i₀)
    have hval : 0 < val := by
      rcases lt_trichotomy (u₁ i₀) (u₂ i₀) with hlt | heq0 | hlt
      · exact (hu₁_nn i₀).trans_lt (hlt.trans_le (le_max_right _ _))
      · exact absurd heq0 hi₀
      · exact (hu₂_nn i₀).trans_lt (hlt.trans_le (le_max_left _ _))
    refine ⟨fun j ↦ u₁ (i₀ + j), fun j ↦ u₂ (i₀ + j), val, fun _ ↦ hu₁_nn _,
      fun _ ↦ hu₂_nn _, fun _ _ hab ↦ hu₁_anti (Nat.add_le_add_left hab i₀),
      fun _ _ hab ↦ hu₂_anti (Nat.add_le_add_left hab i₀),
      ((summable_nat_add_iff i₀).mpr hu₁_sum).congr
        (fun j ↦ congrArg u₁ (Nat.add_comm j i₀)),
      ((summable_nat_add_iff i₀).mpr hu₂_sum).congr
        (fun j ↦ congrArg u₂ (Nat.add_comm j i₀)),
      fun j ↦ (hu₁_anti (Nat.le_add_right i₀ j)).trans (le_max_left _ _),
      fun j ↦ (hu₂_anti (Nat.le_add_right i₀ j)).trans (le_max_right _ _),
      fun _ ↦ heq, fun _ ↦ ⟨hval, ?_⟩, fun {k} hk ↦ ?_⟩
    · rcases le_total (u₁ i₀) (u₂ i₀) with hle | hle
      · exact Or.inr ⟨by simp [val, max_eq_right hle], by
          rw [add_zero]; exact (lt_of_le_of_ne hle hi₀).trans_eq (max_eq_right hle).symm⟩
      · exact Or.inl ⟨by simp [val, max_eq_left hle], by
          rw [add_zero]; exact (lt_of_le_of_ne hle hi₀.symm).trans_eq (max_eq_left hle).symm⟩
    · have hs₁ :=
        (summable_antitone_pow hu₁_nn hu₁_anti hu₁_sum hk).sum_add_tsum_nat_add i₀
      have hs₂ :=
        (summable_antitone_pow hu₂_nn hu₂_anti hu₂_sum hk).sum_add_tsum_nat_add i₀
      have hfin : ∑ j ∈ Finset.range i₀, u₁ j ^ k =
          ∑ j ∈ Finset.range i₀, u₂ j ^ k :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hpre j (Finset.mem_range.mp hj)]
      have ht (u : ℕ → ℝ) : ∑' j, u (i₀ + j) ^ k = ∑' j, u (j + i₀) ^ k :=
        tsum_congr fun j ↦ by rw [Nat.add_comm]
      rw [ht u₁, ht u₂]; linarith

private theorem eq_zero_count_contradiction {v₁ v₂ : ℕ → ℝ} {M : ℝ} {m₁ m₂ : ℕ}
    (hm₁_eq : ∀ i < m₁, v₁ i = M) (hm₁_lt : ∀ i ≥ m₁, v₁ i < M)
    (hm₂_eq : ∀ i < m₂, v₂ i = M) (hm₂_lt : ∀ i ≥ m₂, v₂ i < M)
    (heq : m₁ = m₂)
    (h0 : (v₁ 0 = M ∧ v₂ 0 < M) ∨ (v₂ 0 = M ∧ v₁ 0 < M)) : False := by
  subst heq; rcases h0 with ⟨_, h2⟩ | ⟨_, h1⟩
  · exact absurd h2 (not_lt.mpr (hm₂_eq 0 (by by_contra! hm0; linarith [hm₁_lt 0 hm0])).ge)
  · exact absurd h1 (not_lt.mpr (hm₁_eq 0 (by by_contra! hm0; linarith [hm₂_lt 0 hm0])).ge)

private theorem tendsto_parity_limit {a₁ a₂ b₁ b₂ : ℕ → ℝ}
    {θ M ma₁ ma₂ mb₁ mb₂ : ℝ}
    (hta₁ : Filter.Tendsto (fun k ↦ (∑' i, a₁ i ^ k) / M ^ k) Filter.atTop (nhds ma₁))
    (hta₂ : Filter.Tendsto (fun k ↦ (∑' i, a₂ i ^ k) / M ^ k) Filter.atTop (nhds ma₂))
    (htb₁ : Filter.Tendsto (fun k ↦ (∑' i, b₁ i ^ k) / M ^ k) Filter.atTop (nhds mb₁))
    (htb₂ : Filter.Tendsto (fun k ↦ (∑' i, b₂ i ^ k) / M ^ k) Filter.atTop (nhds mb₂))
    (c : ℕ) (s : ℝ)
    (hseq : ∀ n : ℕ, θ * ((∑' i, a₁ i ^ (2 * n + c)) - (∑' i, a₂ i ^ (2 * n + c))) +
      s * ((∑' i, b₁ i ^ (2 * n + c)) - (∑' i, b₂ i ^ (2 * n + c))) = 0) :
    θ * (ma₁ - ma₂) + s * (mb₁ - mb₂) = 0 := by
  have hfn : Filter.Tendsto (fun n : ℕ ↦ 2 * n + c) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hlim := (((hta₁.comp hfn).sub (hta₂.comp hfn)).const_mul θ).add
    (((htb₁.comp hfn).sub (htb₂.comp hfn)).const_mul s)
  have hzero (n : ℕ) : θ * ((∑' i, a₁ i ^ (2 * n + c)) / M ^ (2 * n + c) -
        (∑' i, a₂ i ^ (2 * n + c)) / M ^ (2 * n + c)) +
      s * ((∑' i, b₁ i ^ (2 * n + c)) / M ^ (2 * n + c) -
        (∑' i, b₂ i ^ (2 * n + c)) / M ^ (2 * n + c)) = 0 := by
    have hdiv := congrArg (· / M ^ (2 * n + c)) (hseq n); rw [zero_div] at hdiv
    linear_combination hdiv
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hzero n).symm)

/-- **Injectivity of the Thoma parameterization**: for $\theta > 0$, distinct points of the Thoma
cone induce distinct algebra homomorphisms $\Lambda_{\mathbb{R}} \to \mathbb{R}$. -/
theorem thomaSpec_injective {θ : ℝ} (hθ : 0 < θ) : Function.Injective (thomaSpec θ) := by
  intro ω₁ ω₂ hspec
  have hdelta : ω₁.delta = ω₂.delta := by
    simpa using DFunLike.congr_fun hspec (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero))
  by_contra hne
  have hαβ : ω₁.alpha ≠ ω₂.alpha ∨ ω₁.beta ≠ ω₂.beta := by
    by_contra! h; exact hne (ThomaCone.ext h.1 h.2 hdelta)
  let pa := peelMismatch ω₁.alpha_nonneg ω₂.alpha_nonneg ω₁.alpha_antitone
    ω₂.alpha_antitone ω₁.summable_alpha ω₂.summable_alpha
  let pb := peelMismatch (fun i ↦ mul_nonneg hθ.le (ω₁.beta_nonneg i))
    (fun i ↦ mul_nonneg hθ.le (ω₂.beta_nonneg i))
    (fun _ _ hij ↦ mul_le_mul_of_nonneg_left (ω₁.beta_antitone hij) hθ.le)
    (fun _ _ hij ↦ mul_le_mul_of_nonneg_left (ω₂.beta_antitone hij) hθ.le)
    (ω₁.summable_beta.mul_left θ) (ω₂.summable_beta.mul_left θ)
  let M := max pa.val pb.val
  have hM_pos : 0 < M := by
    rcases hαβ with ha | hb
    · exact (pa.mis ha).1.trans_le (le_max_left _ _)
    · exact (pb.mis fun h ↦ hb (funext fun i ↦
        mul_left_cancel₀ hθ.ne' (congrFun h i))).1.trans_le (le_max_right _ _)
  obtain ⟨ma₁, hma₁_eq, hma₁_lt, hta₁⟩ := antitone_pow_div_tendsto
    pa.v₁_nn pa.v₁_anti pa.v₁_sum hM_pos fun i ↦ (pa.v₁_le i).trans (le_max_left _ _)
  obtain ⟨ma₂, hma₂_eq, hma₂_lt, hta₂⟩ := antitone_pow_div_tendsto
    pa.v₂_nn pa.v₂_anti pa.v₂_sum hM_pos fun i ↦ (pa.v₂_le i).trans (le_max_left _ _)
  obtain ⟨mb₁, hmb₁_eq, hmb₁_lt, htb₁⟩ := antitone_pow_div_tendsto
    pb.v₁_nn pb.v₁_anti pb.v₁_sum hM_pos fun i ↦ (pb.v₁_le i).trans (le_max_right _ _)
  obtain ⟨mb₂, hmb₂_eq, hmb₂_lt, htb₂⟩ := antitone_pow_div_tendsto
    pb.v₂_nn pb.v₂_anti pb.v₂_sum hM_pos fun i ↦ (pb.v₂_le i).trans (le_max_right _ _)
  have heq_peeled {k : ℕ} (hk : 2 ≤ k) :
      θ * ((∑' i, pa.v₁ i ^ k) - (∑' i, pa.v₂ i ^ k)) +
        (-1 : ℝ) ^ (k - 1) * ((∑' i, pb.v₁ i ^ k) - (∑' i, pb.v₂ i ^ k)) = 0 := by
    have hpk := DFunLike.congr_fun hspec (DirectSum.of _ k (stablePsum ℝ (by omega)))
    have hts (ω : ThomaCone) : (∑' i, (ω.alpha i ^ k + (-θ) ^ (k - 1) * ω.beta i ^ k)) =
        (∑' i, ω.alpha i ^ k) + (-θ) ^ (k - 1) * ∑' i, ω.beta i ^ k := by
      rw [(summable_antitone_pow ω.alpha_nonneg ω.alpha_antitone ω.summable_alpha
        (by omega)).tsum_add ((summable_antitone_pow ω.beta_nonneg ω.beta_antitone
          ω.summable_beta (by omega)).mul_left _), tsum_mul_left]
    rw [thomaSpec_of_stablePsum_of_two_le θ ω₁ hk,
      thomaSpec_of_stablePsum_of_two_le θ ω₂ hk, hts ω₁, hts ω₂] at hpk
    have hmul := congrArg (θ * ·) hpk
    have hθpow (u : ℕ → ℝ) : θ * ((-θ) ^ (k - 1) * ∑' i, u i ^ k) =
        (-1 : ℝ) ^ (k - 1) * ∑' i, (θ * u i) ^ k := by
      rw [← mul_assoc, neg_eq_neg_one_mul θ, mul_pow, mul_left_comm θ ((-1 : ℝ) ^ (k - 1)),
        ← pow_succ', show k - 1 + 1 = k by omega, mul_assoc, ← tsum_mul_left]
      exact congrArg _ (tsum_congr fun i ↦ (mul_pow θ (u i) k).symm)
    simp only [mul_add, hθpow] at hmul; rw [pa.diff (by omega), pb.diff (by omega)]
    change θ * (∑' i, ω₁.alpha i ^ k - ∑' i, ω₂.alpha i ^ k) +
      (-1 : ℝ) ^ (k - 1) * (∑' i, (θ * ω₁.beta i) ^ k - ∑' i, (θ * ω₂.beta i) ^ k) = 0
    linarith
  have heven := tendsto_parity_limit hta₁ hta₂ htb₁ htb₂ 2 (-1) fun n ↦ by
    have hk := heq_peeled (k := 2 * n + 2) (by omega)
    rwa [show (-1 : ℝ) ^ (2 * n + 2 - 1) = -1 by rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]] at hk
  have hodd := tendsto_parity_limit hta₁ hta₂ htb₁ htb₂ 3 1 fun n ↦ by
    have hk := heq_peeled (k := 2 * n + 3) (by omega)
    rwa [show (-1 : ℝ) ^ (2 * n + 3 - 1) = 1 by
      rw [show 2 * n + 3 - 1 = 2 * (n + 1) by omega, pow_mul, neg_one_sq, one_pow]] at hk
  have hma_eq : ma₁ = ma₂ := Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
    θ * ((ma₁ : ℝ) - (ma₂ : ℝ)) = 0)).resolve_left hθ.ne'))
  have hmb_eq : mb₁ = mb₂ :=
    Nat.cast_injective (sub_eq_zero.mp (by linarith : (mb₁ : ℝ) - (mb₂ : ℝ) = 0))
  rcases le_total pa.val pb.val with hle | hle
  · have hM_b : M = pb.val := max_eq_right hle
    exact eq_zero_count_contradiction hmb₁_eq hmb₁_lt hmb₂_eq hmb₂_lt hmb_eq
      (hM_b ▸ (pb.mis (pb.pos_ne (hM_b ▸ hM_pos))).2)
  · have hM_a : M = pa.val := max_eq_left hle
    exact eq_zero_count_contradiction hma₁_eq hma₁_lt hma₂_eq hma₂_lt hma_eq
      (hM_a ▸ (pa.mis (pa.pos_ne (hM_a ▸ hM_pos))).2)

end ThomaConeSection

/-! ### 5. Positive and negative nontrivial witnesses -/

section Witnesses

/-- Positive and negative witnesses on nontrivial domains for `psumAlgEquiv`, `jackInner`,
`omegaTheta`, and `thomaSpec`. -/
private theorem exists_thoma_positive_and_negative_witnesses {R : Type*} [CommRing R] [Algebra ℚ R]
    [Nontrivial R] :
    ((DirectSum.of _ 1 (stablePsum R one_ne_zero) : SymmetricFunction R) ≠ 0) ∧
    (jackInner 2 (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero))
      (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) = 2⁻¹) ∧
    (jackInner (-1) (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero))
      (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) = -1) ∧
    (jackInner 0 (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero))
      (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) = 0) ∧ (omegaTheta 2 ≠ AlgEquiv.refl) ∧
    (thomaSpec 2 (ThomaCone.pureAlpha ![1, 0] (fun i ↦ by fin_cases i <;> norm_num)) ≠
      thomaSpec 2 (ThomaCone.plancherel 1 zero_le_one)) ∧
    (∃ ω₁ ω₂ : ThomaCone, ω₁ ≠ ω₂ ∧ thomaSpec 0 ω₁ = thomaSpec 0 ω₂) := by
  have hjack (θ : ℝ) : jackInner θ (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero))
      (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) = θ⁻¹ := by
    rw [← stablePsumPart_indiscrete_bases one_ne_zero, jackInner_of_same,
      stableJackInner_stablePsumPart]
    simp only [↓reduceIte, zPart_indiscrete one_ne_zero,
      Nat.Partition.indiscrete_parts one_ne_zero, Multiset.card_singleton]; norm_num
  refine ⟨?_, hjack 2, by simpa using hjack (-1), by simpa using hjack 0, ?_, ?_, ?_⟩
  · intro h; have hx := congrArg (psumAlgEquiv R).symm h; rw [map_zero] at hx
    exact X_ne_zero 0 ((psumAlgEquiv_symm_of_stablePsum R 0).symm.trans hx)
  · intro h; have h1 := DFunLike.congr_fun h (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero))
    rw [omegaTheta_of_stablePsum (by norm_num) one_ne_zero, AlgEquiv.coe_refl, id_eq] at h1
    have hc := congrArg (fun x : SymmetricFunction ℝ ↦
      (stablePsumBasis ℝ 1).repr (x 1) (Nat.Partition.indiscrete 1)) h1
    simp only [DirectSum.smul_apply, DirectSum.of_eq_same, map_smul,
      ← stablePsumPart_indiscrete_bases one_ne_zero, stablePsumBasis_repr_stablePsumPart,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hc; norm_num at hc
  · intro h; have h2 := DFunLike.congr_fun h (DirectSum.of _ 2 (stablePsum ℝ (by norm_num)))
    rw [thomaSpec_pureAlpha, AlgHom.comp_apply, specialization_of,
      coe_stableSymmetricProj_stablePsum, psum, map_sum, Fin.sum_univ_two,
      thomaSpec_plancherel] at h2; norm_num at h2
  · refine ⟨ThomaCone.pureBeta ![1] (fun i ↦ by fin_cases i; exact zero_le_one),
      ThomaCone.plancherel 1 zero_le_one, fun h ↦ by
        have hb := congrArg (fun ω : ThomaCone ↦ ω.beta 0) h
        simp [ThomaCone.pureBeta, ThomaCone.sortExt] at hb,
      algHom_ext_psum.mpr fun k hk ↦ ?_⟩
    rw [thomaSpec_of_stablePsum, thomaSpec_plancherel]
    split_ifs with hk1 <;> [simp; simp [zero_pow (by omega : k - 1 ≠ 0)]]

end Witnesses
end SymmetricFunction
end PaperLib
