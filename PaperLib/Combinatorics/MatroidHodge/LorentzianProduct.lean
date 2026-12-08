module

public import PaperLib.Analysis.MvPolynomial.FischerInner.Discriminant
public import PaperLib.Combinatorics.MatroidHodge.LorentzianSupport
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.MatroidHodge.KahlerTensor
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Normalization, Directional Derivatives, Renaming, and Products of Lorentzian Polynomials

Develops the Brändén–Huh closure theorems for Lorentzian polynomials:
1. **Factorial normalization** (`MvPolynomial.IsLorentzian.normalizePoly`) over any linearly
   ordered field `K` via diagonal congruence and subtraction of a nonnegative diagonal matrix.
2. **$\mathrm{M}$-convexity closure** under arbitrary coordinate aggregation
   (`IsMConvex.image_mapDomain_any`), Minkowski sums (`IsMConvex.add`), and nonnegative
   directional derivatives (`IsMConvex.support_dirDeriv`).
3. **Directional derivatives** (`MvPolynomial.IsHomogeneous.dirDeriv`,
   `MvPolynomial.IsLorentzian.dirDeriv`) over `ℝ` (using `MvPolynomial.dirDeriv`), proved in
   degree `3` via Lorentzian reverse Cauchy–Schwarz, spectral decomposition of
   `D^{-1/2} M D^{-1/2}`, harmonicity on the support graph, and lower semicontinuity of `sigPos`.
4. **External products, arbitrary variable renaming, and products**
   (`MvPolynomial.IsLorentzian.externalMul`, `MvPolynomial.IsLorentzian.rename`,
   `MvPolynomial.IsLorentzian.mul`, `MvPolynomial.isLorentzian_finset_prod`,
   `Matroid.isLorentzian_finset_prod_basisGenPoly`).

## Main declarations
- `MvPolynomial.IsLorentzian.normalizePoly`.
- `IsMConvex.image_mapDomain_any`, `IsMConvex.add`, `IsMConvex.support_dirDeriv`.
- `MvPolynomial.IsHomogeneous.dirDeriv`, `MvPolynomial.IsLorentzian.dirDeriv`.
- `MvPolynomial.IsLorentzian.externalMul`, `MvPolynomial.IsLorentzian.rename`,
  `MvPolynomial.IsLorentzian.mul`, `MvPolynomial.isLorentzian_finset_prod`,
  `Matroid.isLorentzian_finset_prod_basisGenPoly`.
-/

@[expose] public section

open Finset MvPolynomial Filter Topology
open scoped Matrix

/-! ### 1. Factorial Normalization Preserves Lorentzianity -/

namespace MvPolynomial
section NormalizeLorentzian

private lemma finsupp_factorial_prod_pos {I K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (m : I →₀ ℕ) :
    (0 : K) < m.prod fun _ k ↦ (k.factorial : K) :=
  Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)

private lemma finsupp_factorial_prod_add_single {I K : Type*} [Field K]
    (α : I →₀ ℕ) (i : I) :
    ((α + Finsupp.single i 1).prod fun _ k ↦ (k.factorial : K)) =
      (α.prod fun _ k ↦ (k.factorial : K)) * ((α i : K) + 1) := by
  classical
  let s : Finset I := α.support ∪ {i}
  have hmem : i ∈ s := Finset.mem_union_right _ (Finset.mem_singleton_self i)
  have h1 : (α + Finsupp.single i 1).prod (fun _ k ↦ (k.factorial : K)) =
      ∏ v ∈ s, (((α + Finsupp.single i 1 : I →₀ ℕ) v).factorial : K) :=
    Finsupp.prod_of_support_subset _
      (Finsupp.support_add.trans (Finset.union_subset_union_right Finsupp.support_single_subset))
      _ (fun _ _ ↦ by simp)
  have h2 : (α.prod fun _ k ↦ (k.factorial : K)) = ∏ v ∈ s, ((α v).factorial : K) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_left _ (fun _ _ ↦ by simp)
  rw [h1, h2, ← Finset.mul_prod_erase s _ hmem, ← Finset.mul_prod_erase s _ hmem]
  have hrest : ∏ v ∈ s.erase i, (((α + Finsupp.single i 1 : I →₀ ℕ) v).factorial : K) =
      ∏ v ∈ s.erase i, ((α v).factorial : K) :=
    Finset.prod_congr rfl fun v hv ↦ by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hv), add_zero]
  rw [hrest, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]; push_cast; ring

private lemma scalarHessian_iterPDeriv_apply {I K : Type*} [CommRing K]
    (f : MvPolynomial I K) (α : I →₀ ℕ) (i j : I) :
    scalarHessian (MvPolynomial.iterPDeriv α f) i j =
      f.coeff (α + Finsupp.single i 1 + Finsupp.single j 1) *
        ((α + Finsupp.single i 1 + Finsupp.single j 1).prod fun _ k ↦ (k.factorial : K)) := by
  classical
  have hstep : MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.iterPDeriv α f)) =
      MvPolynomial.iterPDeriv (α + Finsupp.single i 1 + Finsupp.single j 1) f := by
    have hcomm : MvPolynomial.iterPDeriv (Finsupp.single i 1 + Finsupp.single j 1 + α) f =
        MvPolynomial.iterPDeriv (α + Finsupp.single i 1 + Finsupp.single j 1) f := by
      congr 1; abel_nf
    rw [← hcomm, iterPDeriv_add, iterPDeriv_add, mul_apply_eq_comp, mul_apply_eq_comp,
      iterPDeriv_single, iterPDeriv_single, pow_one, pow_one]; rfl
  rw [scalarHessian_apply, hstep]
  let β : I →₀ ℕ := α + Finsupp.single i 1 + Finsupp.single j 1
  conv_lhs => rw [f.as_sum, map_sum, map_sum]
  simp_rw [iterPDeriv_monomial, constantCoeff_monomial]
  have hkill : ∀ m : I →₀ ℕ, m ≠ β →
      (if m - β = 0 then f.coeff m * (β.prod fun w k ↦ ((m w).descFactorial k : K))
        else 0) = 0 := fun m hm ↦ by
    by_cases hsub : m - β = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub h]
      have hle : m ≤ β := tsub_eq_zero_iff_le.mp hsub
      have hlt : ∃ v ∈ β.support, m v < β v := by
        by_contra hall; push Not at hall
        exact hm (Finsupp.ext fun v ↦ le_antisymm (hle v) (by
          by_cases hv : v ∈ β.support
          · exact hall v hv
          · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le _))
      obtain ⟨v, hv, hltv⟩ := hlt
      have hprod0 : (β.prod fun w k ↦ ((m w).descFactorial k : K)) = 0 :=
        Finset.prod_eq_zero hv (show ((m v).descFactorial (β v) : K) = 0 by
          rw [Nat.descFactorial_eq_zero_iff_lt.mpr hltv, Nat.cast_zero])
      rw [hprod0, mul_zero]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hsub
  by_cases hβ : β ∈ f.support
  · rw [Finset.sum_eq_single β (fun m _ hm ↦ hkill m hm) (fun hnot ↦ absurd hβ hnot),
      tsub_self, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    congr 1; exact Finsupp.prod_congr fun _ _ ↦ by rw [Nat.descFactorial_self]
  · rw [notMem_support_iff.mp hβ, zero_mul]
    exact Finset.sum_eq_zero fun m hm ↦ hkill m fun h ↦ hβ (h ▸ hm)

/-- **Brändén–Huh Factorial Normalization Theorem**: if $f \in K[x_i : i \in I]$ is Lorentzian of
degree $d$ over a linearly ordered field $K$, then its factorial normalization
$N(f) = \sum_m \frac{f_m}{m!} x^m$ is also Lorentzian of degree $d$. -/
theorem IsLorentzian.normalizePoly {I K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype I] {d : ℕ} {f : MvPolynomial I K} (hf : f.IsLorentzian d) :
    (MvPolynomial.normalizePoly f).IsLorentzian d := by
  classical
  refine ⟨⟨hf.isHomogeneous.normalizePoly, normalizePoly_coeff_nonneg hf.coeff_nonneg,
    fun α hα ↦ ?_⟩, support_normalizePoly f ▸ hf.isMConvex_support⟩
  have hH : (scalarHessian (MvPolynomial.iterPDeriv α f)).HasLorentzianSignature := hf.1.2.2 α hα
  rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
    QuadraticForm.hasLorentzianBound_iff_exists_ker] at hH ⊢
  obtain ⟨φ, hφ⟩ := hH
  let D : (I → K) →ₗ[K] (I → K) :=
    { toFun := fun w i ↦ w i / ((α i : K) + 1)
      map_add' := fun _ _ ↦ _root_.funext fun _ ↦ add_div _ _ _
      map_smul' := fun _ _ ↦ _root_.funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc] }
  refine ⟨φ.comp D, fun w hw ↦ ?_⟩
  let cα : K := α.prod fun _ k ↦ (k.factorial : K)
  have hcα_pos : 0 < cα := finsupp_factorial_prod_pos α
  have hcα_ne : cα ≠ 0 := hcα_pos.ne'
  let H : Matrix I I K := scalarHessian (MvPolynomial.iterPDeriv α f)
  let H' : Matrix I I K := scalarHessian (MvPolynomial.iterPDeriv α (MvPolynomial.normalizePoly f))
  have hEntry : ∀ i j : I, H' i j = f.coeff (α + Finsupp.single i 1 + Finsupp.single j 1) :=
    fun i j ↦ by
      change scalarHessian (MvPolynomial.iterPDeriv α (MvPolynomial.normalizePoly f)) i j = _
      rw [scalarHessian_iterPDeriv_apply, coeff_normalizePoly,
        div_mul_cancel₀ _ (finsupp_factorial_prod_pos _).ne']
  have hcell : ∀ i j : I,
      cα⁻¹ * ((w i / ((α i : K) + 1)) * (H i j * (w j / ((α j : K) + 1)))) =
        w i * (H' i j * w j) +
          if j = i then f.coeff (α + Finsupp.single i 1 + Finsupp.single i 1) /
            ((α i : K) + 1) * w i ^ 2 else 0 := fun i j ↦ by
    have hi_ne : ((α i : K) + 1) ≠ 0 := (by positivity : (0 : K) < (α i : K) + 1).ne'
    have hj_ne : ((α j : K) + 1) ≠ 0 := (by positivity : (0 : K) < (α j : K) + 1).ne'
    rw [hEntry i j]
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hHii : H j j = cα * ((α j : K) + 1) * ((α j : K) + 2) *
          f.coeff (α + Finsupp.single j 1 + Finsupp.single j 1) := by
        change scalarHessian (MvPolynomial.iterPDeriv α f) j j = _
        rw [scalarHessian_iterPDeriv_apply, finsupp_factorial_prod_add_single,
          finsupp_factorial_prod_add_single, Finsupp.add_apply, Finsupp.single_eq_same]
        push_cast; ring
      rw [hHii]; field_simp; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji, add_zero]
      have hHij : H i j = cα * ((α i : K) + 1) * ((α j : K) + 1) *
          f.coeff (α + Finsupp.single i 1 + Finsupp.single j 1) := by
        change scalarHessian (MvPolynomial.iterPDeriv α f) i j = _
        rw [scalarHessian_iterPDeriv_apply, finsupp_factorial_prod_add_single,
          finsupp_factorial_prod_add_single, Finsupp.add_apply,
          Finsupp.single_eq_of_ne hji, add_zero]; ring
      rw [hHij]; field_simp
  have hQeq : cα⁻¹ * H.toQuadraticForm' (D w) = H'.toQuadraticForm' w +
      ∑ i : I, f.coeff (α + Finsupp.single i 1 + Finsupp.single i 1) / ((α i : K) + 1) *
        w i ^ 2 := by
    simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
      ← Finset.sum_add_distrib, D, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hcell i, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
  have hle1 : cα⁻¹ * H.toQuadraticForm' (D w) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hcα_pos.le) (hφ (D w) hw)
  have hge2 : 0 ≤ ∑ i : I, f.coeff (α + Finsupp.single i 1 + Finsupp.single i 1) /
      ((α i : K) + 1) * w i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (div_nonneg (hf.coeff_nonneg _) (by positivity)) (sq_nonneg _)
  change H'.toQuadraticForm' w ≤ 0; linarith

end NormalizeLorentzian
end MvPolynomial

/-! ### 2. M-Convexity Closure under Arbitrary Coordinate Aggregation and Directional Derivatives -/

section MConvexClosure

private lemma mapDomain_tsub_single_aux {W I : Type*} {a : W →₀ ℕ} {w : W} (hw : 1 ≤ a w)
    (π : W → I) :
    (a - Finsupp.single w 1).mapDomain π = a.mapDomain π - Finsupp.single (π w) 1 := by
  have h := congr_arg (Finsupp.mapDomain π) (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hw))
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single] at h; rw [← h, add_tsub_cancel_right]

private lemma mapDomain_apply_eq_sum_filter {W I : Type*} [DecidableEq I] (π : W → I)
    (γ : W →₀ ℕ) (v : I) (T : Finset W) (hT : γ.support ⊆ T) :
    (γ.mapDomain π) v = ∑ w ∈ T.filter (fun w : W ↦ π w = v), γ w := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_of_support_subset γ hT _ (fun _ _ ↦ Finsupp.single_zero _),
    Finset.sum_apply', Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finsupp.single_apply, eq_comm]

private lemma exists_fiber_lt_of_mapDomain_lt {W I : Type*} {π : W → I} {a b : W →₀ ℕ} {i : I}
    (hlt : (b.mapDomain π) i < (a.mapDomain π) i) :
    ∃ w : W, π w = i ∧ b w < a w := by
  classical
  let T : Finset W := a.support ∪ b.support
  rw [mapDomain_apply_eq_sum_filter π b i T Finset.subset_union_right,
    mapDomain_apply_eq_sum_filter π a i T Finset.subset_union_left] at hlt
  obtain ⟨w, hw, hltw⟩ := Finset.exists_lt_of_sum_lt hlt
  exact ⟨w, (Finset.mem_filter.mp hw).2, hltw⟩

/-- **M-Convexity under Arbitrary Coordinate Aggregation**: for any (not necessarily injective) map
$\pi : W \to I$, the image of an $\mathrm{M}$-convex set under `Finsupp.mapDomain π` is
$\mathrm{M}$-convex. -/
theorem IsMConvex.image_mapDomain_any {W I : Type*} (π : W → I) {S : Set (W →₀ ℕ)}
    (hS : IsMConvex S) : IsMConvex (Finsupp.mapDomain π '' S) := by
  classical
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ i hbi
  let α : I →₀ ℕ := a.mapDomain π; let β : I →₀ ℕ := b.mapDomain π
  have hbi' : β i < α i := hbi
  have hαi : 1 ≤ α i := by omega
  let step : ∀ (n : ℕ) (c : W →₀ ℕ), c ∈ S → (c - b).degree ≤ n →
      (c.mapDomain π = α ∨ ∃ k : I, k ≠ i ∧ β k ≤ α k ∧
        c.mapDomain π = α - Finsupp.single i 1 + Finsupp.single k 1) →
      ∃ j : I, α j < β j ∧ α - Finsupp.single i 1 + Finsupp.single j 1 ∈
        Finsupp.mapDomain π '' S := fun n ↦ by
    induction n with
    | zero =>
      intro c _ hdeg hst
      have hcb : c ≤ b :=
        tsub_eq_zero_iff_le.mp ((Finsupp.degree_eq_zero_iff (c - b)).mp (Nat.le_zero.mp hdeg))
      have hmap_le : c.mapDomain π ≤ β := fun v ↦ by
        let T : Finset W := c.support ∪ b.support
        rw [mapDomain_apply_eq_sum_filter π c v T Finset.subset_union_left,
          mapDomain_apply_eq_sum_filter π b v T Finset.subset_union_right]
        exact Finset.sum_le_sum fun w _ ↦ hcb w
      rcases hst with hEq | ⟨k, hki, hβk, hEq⟩
      · have := hmap_le i; rw [hEq] at this; omega
      · have := hmap_le k; rw [hEq, Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne hki] at this; omega
    | succ n ih =>
      intro c hcS hdeg hst
      have hstep_from : ∀ (r : I), (β r < (c.mapDomain π) r) →
          (c.mapDomain π - Finsupp.single r 1 = α - Finsupp.single i 1) →
          ∃ j : I, α j < β j ∧ α - Finsupp.single i 1 + Finsupp.single j 1 ∈
            Finsupp.mapDomain π '' S := fun r hβr hbase ↦ by
        obtain ⟨w₁, hw₁_eq, hw₁_lt⟩ := exists_fiber_lt_of_mapDomain_lt hβr
        obtain ⟨w₂, hw₂_lt, hc'S⟩ := hS c hcS b hb w₁ hw₁_lt
        let c' : W →₀ ℕ := c - Finsupp.single w₁ 1 + Finsupp.single w₂ 1
        have hw₁₂ : w₁ ≠ w₂ := fun h ↦ by subst h; omega
        have hsub_eq : c' - b = (c - b) - Finsupp.single w₁ 1 := by
          ext v; simp only [c', Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
          by_cases h1 : w₁ = v
          · subst h1; simp only [↓reduceIte, hw₁₂.symm]; omega
          · by_cases h2 : w₂ = v
            · subst h2; simp only [h1, ↓reduceIte]; omega
            · simp [h1, h2]
        have hdeg' : (c' - b).degree ≤ n := by
          have hle1 : Finsupp.single w₁ 1 ≤ c - b := by
            rw [Finsupp.single_le_iff, Finsupp.tsub_apply]; omega
          have hd := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle1)
          rw [map_add, Finsupp.degree_single, ← hsub_eq] at hd; omega
        have hc'_map : c'.mapDomain π = α - Finsupp.single i 1 + Finsupp.single (π w₂) 1 := by
          rw [Finsupp.mapDomain_add, mapDomain_tsub_single_aux (by omega) π,
            Finsupp.mapDomain_single, hw₁_eq, hbase]
        by_cases hpi : π w₂ = i
        · exact ih c' hc'S hdeg' (Or.inl (by
            rw [hc'_map, hpi, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hαi)]))
        · by_cases hlt : α (π w₂) < β (π w₂)
          · exact ⟨π w₂, hlt, c', hc'S, hc'_map⟩
          · exact ih c' hc'S hdeg' (Or.inr ⟨π w₂, hpi, not_lt.mp hlt, hc'_map⟩)
      rcases hst with hEq | ⟨k, hki, hβk, hEq⟩
      · exact hstep_from i (hEq.symm ▸ hbi') (by rw [hEq])
      · refine hstep_from k ?_ (by rw [hEq, add_tsub_cancel_right])
        rw [hEq, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hki]; omega
  exact step (a - b).degree a ha le_rfl (Or.inl rfl)

private lemma external_sum_inl_apply {I J : Type*} (a : I →₀ ℕ) (b : J →₀ ℕ) (i : I) :
    ((a.mapDomain (Sum.inl : I → I ⊕ J) + b.mapDomain (Sum.inr : J → I ⊕ J)) :
      (I ⊕ J) →₀ ℕ) (Sum.inl i) = a i := by
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
    Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]

private lemma external_sum_inr_apply {I J : Type*} (a : I →₀ ℕ) (b : J →₀ ℕ) (j : J) :
    ((a.mapDomain (Sum.inl : I → I ⊕ J) + b.mapDomain (Sum.inr : J → I ⊕ J)) :
      (I ⊕ J) →₀ ℕ) (Sum.inr j) = b j := by
  rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add]

/-- **M-Convexity of External Product**: the Cartesian product of two $\mathrm{M}$-convex sets
embedded into `(I ⊕ J) →₀ ℕ` is $\mathrm{M}$-convex. -/
theorem IsMConvex.externalAdd {I J : Type*} {S₁ : Set (I →₀ ℕ)} {S₂ : Set (J →₀ ℕ)}
    (h₁ : IsMConvex S₁) (h₂ : IsMConvex S₂) :
    IsMConvex {m : (I ⊕ J) →₀ ℕ | ∃ a ∈ S₁, ∃ b ∈ S₂,
      m = a.mapDomain Sum.inl + b.mapDomain Sum.inr} := by
  classical
  rintro _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, b₂, hb₂, rfl⟩ (i | j) hlt
  · rw [external_sum_inl_apply, external_sum_inl_apply] at hlt
    obtain ⟨i', hi'_lt, ha'⟩ := h₁ a₁ ha₁ a₂ ha₂ i hlt
    refine ⟨Sum.inl i', by rwa [external_sum_inl_apply, external_sum_inl_apply],
      a₁ - Finsupp.single i 1 + Finsupp.single i' 1, ha', b₁, hb₁, ?_⟩
    ext (u | v)
    · rw [external_sum_inl_apply, Finsupp.add_apply, Finsupp.tsub_apply, external_sum_inl_apply]
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Sum.inl.injEq]
    · rw [external_sum_inr_apply, Finsupp.add_apply, Finsupp.tsub_apply, external_sum_inr_apply]
      simp
  · rw [external_sum_inr_apply, external_sum_inr_apply] at hlt
    obtain ⟨j', hj'_lt, hb'⟩ := h₂ b₁ hb₁ b₂ hb₂ j hlt
    refine ⟨Sum.inr j', by rwa [external_sum_inr_apply, external_sum_inr_apply],
      a₁, ha₁, b₁ - Finsupp.single j 1 + Finsupp.single j' 1, hb', ?_⟩
    ext (u | v)
    · rw [external_sum_inl_apply, Finsupp.add_apply, Finsupp.tsub_apply, external_sum_inl_apply]
      simp
    · rw [external_sum_inr_apply, Finsupp.add_apply, Finsupp.tsub_apply, external_sum_inr_apply]
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Sum.inr.injEq]

/-- **M-Convexity of Minkowski Sums**: if $S_1, S_2 \subseteq (I \to_0 \mathbb{N})$ are
$\mathrm{M}$-convex, then their Minkowski sum $\{a + b \mid a \in S_1,\ b \in S_2\}$ is
$\mathrm{M}$-convex. -/
theorem IsMConvex.add {I : Type*} {S₁ S₂ : Set (I →₀ ℕ)} (h₁ : IsMConvex S₁) (h₂ : IsMConvex S₂) :
    IsMConvex {m : I →₀ ℕ | ∃ a ∈ S₁, ∃ b ∈ S₂, m = a + b} := by
  have hfold : ∀ a b : I →₀ ℕ,
      (a.mapDomain Sum.inl + b.mapDomain Sum.inr).mapDomain (Sum.elim id id) = a + b := fun a b ↦ by
    rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    have h1 : (Sum.elim id id ∘ Sum.inl : I → I) = id := funext fun _ ↦ rfl
    have h2 : (Sum.elim id id ∘ Sum.inr : I → I) = id := funext fun _ ↦ rfl
    rw [h1, h2, Finsupp.mapDomain_id, Finsupp.mapDomain_id]
  have heq : {m : I →₀ ℕ | ∃ a ∈ S₁, ∃ b ∈ S₂, m = a + b} =
      Finsupp.mapDomain (Sum.elim id id) ''
        {m : (I ⊕ I) →₀ ℕ | ∃ a ∈ S₁, ∃ b ∈ S₂,
          m = a.mapDomain Sum.inl + b.mapDomain Sum.inr} := Set.ext fun m ↦
    ⟨fun ⟨a, ha, b, hb, hm⟩ ↦ ⟨_, ⟨a, ha, b, hb, rfl⟩, (hfold a b).trans hm.symm⟩,
      fun ⟨_, ⟨a, ha, b, hb, rfl⟩, hm⟩ ↦ ⟨a, ha, b, hb, hm.symm.trans (hfold a b)⟩⟩
  rw [heq]; exact (h₁.externalAdd h₂).image_mapDomain_any (Sum.elim id id)

/-- **M-Convexity of Coordinate-Union Shifts**: if $S \subseteq (I \to_0 \mathbb{N})$ is
$\mathrm{M}$-convex and $T \subseteq I$, then $\{a \mid \exists t \in T,\, a + e_t \in S\}$ is
$\mathrm{M}$-convex. -/
theorem IsMConvex.union_shift {I : Type*} {S : Set (I →₀ ℕ)} (hS : IsMConvex S) (T : Set I) :
    IsMConvex {a : I →₀ ℕ | ∃ t ∈ T, a + Finsupp.single t 1 ∈ S} := by
  classical
  rintro a ⟨r, hrT, haS⟩ b ⟨s, hsT, hbS⟩ p hbp
  let a' : I →₀ ℕ := a + Finsupp.single r 1; let b' : I →₀ ℕ := b + Finsupp.single s 1
  have hap : 1 ≤ a p := by omega
  by_cases hlt' : b' p < a' p
  · obtain ⟨q, hq_lt, hcS⟩ := hS a' haS b' hbS p hlt'
    by_cases hqab : a q < b q
    · refine ⟨q, hqab, r, hrT, ?_⟩; convert hcS using 1
      ext v; simp only [a', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hvp : p = v <;> [subst hvp; skip] <;> simp only [↓reduceIte, *] <;> omega
    · have hqs : q = s := by
        by_contra hne
        have hbq : b' q = b q := by
          change b q + (Finsupp.single s 1) q = b q; rw [Finsupp.single_eq_of_ne hne, add_zero]
        have haq_ge : a q ≤ a' q := Nat.le_add_right _ _; omega
      subst hqs
      have hrq : r ≠ q := by
        rintro rfl; have : a' r = a r + 1 := by simp [a']
        have : b' r = b r + 1 := by simp [b']
        omega
      have has_eq : a q = b q := by
        have haq : a' q = a q := by
          change a q + (Finsupp.single r 1) q = a q; rw [Finsupp.single_eq_of_ne hrq.symm, add_zero]
        have hbq : b' q = b q + 1 := by simp [b']
        omega
      by_cases hrp : r = p
      · subst hrp
        have hasS : a + Finsupp.single q 1 ∈ S := by
          convert hcS using 1
          ext v; simp only [a', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hvr : r = v <;> [subst hvr; skip] <;> simp only [↓reduceIte, *] <;> omega
        have hlt_q : ((b + Finsupp.single q 1 : I →₀ ℕ) r) <
            ((a + Finsupp.single q 1 : I →₀ ℕ) r) := by simp only [Finsupp.add_apply]; omega
        obtain ⟨q', hq'_lt, hq'S⟩ := hS _ hasS _ hbS r hlt_q
        refine ⟨q', by simp only [Finsupp.add_apply] at hq'_lt; omega, q, hsT, ?_⟩
        convert hq'S using 1
        ext v; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hvr : r = v <;> [subst hvr; skip] <;> simp only [↓reduceIte, *] <;> omega
      · by_cases har : a r < b r
        · refine ⟨r, har, q, hsT, ?_⟩; convert hcS using 1
          ext v; simp only [a', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hvp : p = v <;> [subst hvp; skip] <;> simp only [↓reduceIte, *] <;> omega
        · let c : I →₀ ℕ := a' - Finsupp.single p 1 + Finsupp.single q 1
          have hcr_gt : b' r < c r := by
            have hcr : c r = a r + 1 := by simp [c, a', hrp, hrq]
            have hbr : b' r = b r := by simp [b', hrq]
            omega
          obtain ⟨q', hq'_lt, hq'S⟩ := hS c hcS b' hbS r hcr_gt
          have hq'q : q' ≠ q := by
            rintro rfl; have hb'q : b' q' = b q' + 1 := by simp [b']
            by_cases hpq : p = q'
            · subst hpq; have hcq : c p = a p := by simp [c, a', hrp]; omega
              omega
            · have hcq : c q' = a q' + 1 := by simp [c, a', hrq, hpq]
              omega
          have hq'p : q' ≠ p := by
            rintro rfl
            by_cases hqp : q = q'
            · subst hqp; have hp' : b q + 1 < a q := by simpa [a', b', hrp] using hlt'
              omega
            · have hcp : c q' = a q' - 1 := by simp [c, a', hrp, hqp]
              have hbp : b' q' = b q' := by simp [b', hqp]
              omega
          have hq'r : q' ≠ r := by rintro rfl; omega
          have haq'_lt : a q' < b q' := by
            have hcq' : c q' = a q' := by simp [c, a', Ne.symm hq'r, Ne.symm hq'p, Ne.symm hq'q]
            have hb'q' : b' q' = b q' := by simp [b', Ne.symm hq'q]
            omega
          refine ⟨q', haq'_lt, q, hsT, ?_⟩; convert hq'S using 1
          ext v; simp only [c, a', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hvp : p = v
          · subst hvp; simp only [↓reduceIte, hrp]; omega
          · by_cases hvr : r = v
            · subst hvr; simp only [↓reduceIte, hvp]; omega
            · simp only [↓reduceIte, hvp, hvr]; omega
  · have hps : p = s := by
      by_contra hne
      have hbp' : b' p = b p := by
        change b p + (Finsupp.single s 1) p = b p; rw [Finsupp.single_eq_of_ne hne, add_zero]
      have hap' : a p ≤ a' p := Nat.le_add_right _ _; omega
    subst hps
    have hpr : p ≠ r := by
      rintro rfl; have : a' p = a p + 1 := by simp [a']
      have : b' p = b p + 1 := by simp [b']
      omega
    have hap_eq : a p = b p + 1 := by
      have hap' : a' p = a p := by
        change a p + (Finsupp.single r 1) p = a p; rw [Finsupp.single_eq_of_ne hpr, add_zero]
      have hbp' : b' p = b p + 1 := by simp [b']
      omega
    by_cases har : a r < b r
    · refine ⟨r, har, p, hsT, ?_⟩; convert haS using 1
      ext v; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hvp : p = v <;> [subst hvp; skip] <;> simp only [↓reduceIte, *] <;> omega
    · have hbr_lt : b' r < a' r := by
        have ha'r : a' r = a r + 1 := by simp [a']
        have hb'r : b' r = b r := by simp [b', hpr]
        omega
      obtain ⟨q, hq_lt, hqS⟩ := hS a' haS b' hbS r hbr_lt
      have hqp : q ≠ p := by
        rintro rfl; have ha'p : a' q = a q := by simp [a', hpr.symm]
        have hb'p : b' q = b q + 1 := by simp [b']
        omega
      have hqr : q ≠ r := by rintro rfl; omega
      have haq_lt : a q < b q := by
        have ha'q : a' q = a q := by simp [a', Ne.symm hqr]
        have hb'q : b' q = b q := by simp [b', Ne.symm hqp]
        omega
      refine ⟨q, haq_lt, p, hsT, ?_⟩; convert hqS using 1
      ext v; simp only [a', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hvp : p = v
      · subst hvp; simp only [↓reduceIte, Ne.symm hpr]; omega
      · by_cases hvr : r = v
        · subst hvr; simp only [↓reduceIte, hvp]; omega
        · simp only [↓reduceIte, hvp, hvr]; omega

end MConvexClosure

/-! ### 3. Directional Derivatives and Brändén–Huh Preservation over ℝ -/

namespace MvPolynomial
section DirDerivBasic
variable {I R : Type*} [CommSemiring R] [Fintype I]

theorem dirDeriv_add (v : I → R) (f g : MvPolynomial I R) :
    dirDeriv v (f + g) = dirDeriv v f + dirDeriv v g :=
  map_add (dirDeriv v) f g

theorem pderiv_dirDeriv_comm (v : I → R) (i : I) (f : MvPolynomial I R) :
    MvPolynomial.pderiv i (dirDeriv v f) = dirDeriv v (MvPolynomial.pderiv i f) := by
  simp only [dirDeriv_apply, smul_eq_C_mul, map_sum, pderiv_C_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [pderiv_comm]

theorem coeff_dirDeriv (v : I → R) (f : MvPolynomial I R) (m : I →₀ ℕ) :
    (dirDeriv v f).coeff m =
      ∑ i : I, v i * (f.coeff (m + Finsupp.single i 1) * ((m i : R) + 1)) := by
  rw [dirDeriv_apply, coeff_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_C_mul, coeff_C_mul, coeff_pderiv]

/-- Directional differentiation lowers homogeneity degree by $1$. -/
theorem IsHomogeneous.dirDeriv (v : I → R) {d : ℕ} {f : MvPolynomial I R}
    (hf : f.IsHomogeneous d) : (MvPolynomial.dirDeriv v f).IsHomogeneous (d - 1) := by
  rw [dirDeriv_apply, ← mem_homogeneousSubmodule]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (hf.pderiv (i := i)))

theorem coeff_dirDeriv_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {v : I → K} (hv : ∀ i, 0 ≤ v i) {f : MvPolynomial I K} (hf : ∀ m, 0 ≤ f.coeff m)
    (m : I →₀ ℕ) : 0 ≤ (dirDeriv v f).coeff m :=
  coeff_dirDeriv v f m ▸
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (mul_nonneg (hf _) (by positivity))

end DirDerivBasic
end MvPolynomial

/-- **M-Convexity of Directional Derivative Support**: for a polynomial $f$ with nonnegative
coefficients and $\mathrm{M}$-convex support and any $v \ge 0$, the support of $D_v f$ is
$\mathrm{M}$-convex. -/
theorem IsMConvex.support_dirDeriv {I K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype I] {v : I → K} (hv : ∀ i, 0 ≤ v i)
    {f : MvPolynomial I K} (hf_nn : ∀ m, 0 ≤ f.coeff m)
    (hf_M : IsMConvex (f.support : Set (I →₀ ℕ))) :
    IsMConvex ((MvPolynomial.dirDeriv v f).support : Set (I →₀ ℕ)) := by
  have hs : ((MvPolynomial.dirDeriv v f).support : Set (I →₀ ℕ)) =
      {m : I →₀ ℕ | ∃ t ∈ {i : I | 0 < v i},
        m + Finsupp.single t 1 ∈ (f.support : Set (I →₀ ℕ))} := by
    ext m; simp only [Finset.mem_coe, mem_support_iff, Set.mem_ofPred_eq, coeff_dirDeriv]
    let term : I → K := fun i ↦ v i * (f.coeff (m + Finsupp.single i 1) * ((m i : K) + 1))
    constructor
    · intro hne
      have hpos : 0 < ∑ i : I, term i := lt_of_le_of_ne
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (mul_nonneg (hf_nn _) (by positivity)))
        (Ne.symm hne)
      obtain ⟨t, _, ht⟩ := Finset.exists_lt_of_sum_lt
        (show ∑ _i : I, (0 : K) < ∑ i : I, term i by rwa [Finset.sum_const_zero])
      have hvt : 0 < v t := (eq_or_lt_of_le (hv t)).resolve_left fun h0 ↦ by
        dsimp [term] at ht; rw [← h0, zero_mul] at ht; exact lt_irrefl _ ht
      exact ⟨t, hvt, fun h0 ↦ by
        dsimp [term] at ht; rw [h0, zero_mul, mul_zero] at ht; exact lt_irrefl _ ht⟩
    · rintro ⟨t, hvt, hct⟩
      have hterm : 0 < term t :=
        mul_pos hvt (mul_pos (lt_of_le_of_ne (hf_nn _) (Ne.symm hct)) (by positivity))
      exact (lt_of_lt_of_le hterm (Finset.single_le_sum (f := term)
        (fun i _ ↦ mul_nonneg (hv i) (mul_nonneg (hf_nn _) (by positivity)))
        (Finset.mem_univ t))).ne'
  rw [hs]; exact hf_M.union_shift {i : I | 0 < v i}

namespace MvPolynomial
section DirDerivReal

private lemma scalarHessian_dirDeriv {I : Type*} [Fintype I] (v : I → ℝ)
    (f : MvPolynomial I ℝ) :
    scalarHessian (dirDeriv v f) = ∑ i : I, v i • scalarHessian (MvPolynomial.pderiv i f) := by
  ext j k
  simp only [scalarHessian_apply, dirDeriv_apply, smul_eq_C_mul, map_sum, pderiv_C_mul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, constantCoeff_C]

private lemma scalarHessian_pderiv_nonneg {I : Type*} {f : MvPolynomial I ℝ}
    (hf : ∀ m, 0 ≤ f.coeff m) (i j k : I) :
    0 ≤ scalarHessian (MvPolynomial.pderiv i f) j k := by
  have h1 : scalarHessian (MvPolynomial.pderiv i f) j k =
      f.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) *
        ((Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1).prod
          fun _ n ↦ (n.factorial : ℝ)) := by
    simpa [iterPDeriv_single] using scalarHessian_iterPDeriv_apply f (Finsupp.single i 1) j k
  rw [h1]; exact mul_nonneg (hf _) (finsupp_factorial_prod_pos _).le

private lemma scalarHessian_pderiv_rotate {I : Type*} (f : MvPolynomial I ℝ) (i j k : I) :
    scalarHessian (MvPolynomial.pderiv j f) i k =
      scalarHessian (MvPolynomial.pderiv i f) j k := by
  have h1 : scalarHessian (MvPolynomial.pderiv j f) i k =
      f.coeff (Finsupp.single j 1 + Finsupp.single i 1 + Finsupp.single k 1) *
        ((Finsupp.single j 1 + Finsupp.single i 1 + Finsupp.single k 1).prod
          fun _ n ↦ (n.factorial : ℝ)) := by
    simpa [iterPDeriv_single] using scalarHessian_iterPDeriv_apply f (Finsupp.single j 1) i k
  have h2 : scalarHessian (MvPolynomial.pderiv i f) j k =
      f.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) *
        ((Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1).prod
          fun _ n ↦ (n.factorial : ℝ)) := by
    simpa [iterPDeriv_single] using scalarHessian_iterPDeriv_apply f (Finsupp.single i 1) j k
  rw [h1, h2, add_comm (Finsupp.single j 1) (Finsupp.single i 1)]

private lemma scalarHessian_dirDeriv_mulVec {I : Type*} [Fintype I] (v : I → ℝ)
    (f : MvPolynomial I ℝ) (w : I → ℝ) (i : I) :
    (scalarHessian (dirDeriv v f) *ᵥ w) i =
      v ⬝ᵥ (scalarHessian (MvPolynomial.pderiv i f) *ᵥ w) := by
  rw [Matrix.mulVec, dotProduct, dotProduct]
  simp_rw [Matrix.mulVec, dotProduct, scalarHessian_dirDeriv, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [scalarHessian_pderiv_rotate f i j k]; ring

private lemma scalarHessian_dirDeriv_entry_pos_iff {I : Type*} [Fintype I]
    {f : MvPolynomial I ℝ} (hf_hom : f.IsHomogeneous 3) (hf_nn : ∀ m, 0 ≤ f.coeff m)
    {v : I → ℝ} (hv : ∀ i, 0 < v i) (x y : I) :
    0 < scalarHessian (dirDeriv v f) x y ↔
      ∃ m ∈ f.support, Finsupp.single x 1 + Finsupp.single y 1 ≤ m := by
  classical
  rw [scalarHessian_dirDeriv, Matrix.sum_apply]
  let g : I → ℝ := fun t ↦
    v t * (f.coeff (Finsupp.single t 1 + Finsupp.single x 1 + Finsupp.single y 1) *
      ((Finsupp.single t 1 + Finsupp.single x 1 + Finsupp.single y 1).prod
        fun _ n ↦ (n.factorial : ℝ)))
  have hterm : ∀ t : I, (v t • scalarHessian (MvPolynomial.pderiv t f)) x y = g t := fun t ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul, g]; congr 1
    simpa [iterPDeriv_single] using scalarHessian_iterPDeriv_apply f (Finsupp.single t 1) x y
  simp_rw [hterm]
  constructor
  · intro hpos
    obtain ⟨t, _, ht⟩ := Finset.exists_lt_of_sum_lt
      (show ∑ _i : I, (0 : ℝ) < ∑ i : I, g i by rwa [Finset.sum_const_zero])
    have hct : f.coeff (Finsupp.single t 1 + Finsupp.single x 1 + Finsupp.single y 1) ≠ 0 :=
      fun h0 ↦ lt_irrefl (0 : ℝ) (by dsimp [g] at ht; rwa [h0, zero_mul, mul_zero] at ht)
    refine ⟨Finsupp.single t 1 + Finsupp.single x 1 + Finsupp.single y 1,
      mem_support_iff.mpr hct, ?_⟩
    rw [add_assoc (Finsupp.single t 1)]; exact le_add_of_nonneg_left fun _ ↦ Nat.zero_le _
  · rintro ⟨m, hm, hle⟩
    have hm_deg : m.degree = 3 := by
      rw [Finsupp.degree_apply]; exact (hf_hom.degree_eq_sum_deg_support hm).symm
    let r0 : I →₀ ℕ := m - (Finsupp.single x 1 + Finsupp.single y 1)
    have hsub_deg : r0.degree = 1 := by
      have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle)
      rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, hm_deg] at h
      change r0.degree + (1 + 1) = 3 at h; omega
    obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr
      (show r0 ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hsub_deg; omega)
    have hrem : r0 = Finsupp.single t 1 := by
      have hge : Finsupp.single t 1 ≤ r0 :=
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ht))
      have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hge)
      rw [map_add, Finsupp.degree_single, hsub_deg] at h
      have h0 := (Finsupp.degree_eq_zero_iff (r0 - Finsupp.single t 1)).mp (by omega)
      simpa [h0] using (tsub_add_cancel_of_le hge).symm
    have hm_eq : Finsupp.single t 1 + Finsupp.single x 1 + Finsupp.single y 1 = m := by
      rw [add_assoc, ← hrem]; exact tsub_add_cancel_of_le hle
    have hcm_pos : 0 < f.coeff m := lt_of_le_of_ne (hf_nn m) (Ne.symm (mem_support_iff.mp hm))
    have ht_pos : 0 < g t := by
      dsimp [g]; rw [hm_eq]
      exact mul_pos (hv t) (mul_pos hcm_pos (finsupp_factorial_prod_pos m))
    exact lt_of_lt_of_le ht_pos (Finset.single_le_sum (f := g)
      (fun s _ ↦ mul_nonneg (hv s).le (mul_nonneg (hf_nn _) (finsupp_factorial_prod_pos _).le))
      (Finset.mem_univ t))

private lemma finsupp_two_single_le {I : Type*} {a : I →₀ ℕ} {x y : I} (hxy : x ≠ y)
    (hx : 1 ≤ a x) (hy : 1 ≤ a y) : Finsupp.single x 1 + Finsupp.single y 1 ≤ a := fun z ↦ by
  classical
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases hxz : x = z
  · subst hxz; simp only [↓reduceIte, Ne.symm hxy]; omega
  · by_cases hyz : y = z
    · subst hyz; simp only [hxz, ↓reduceIte]; omega
    · simp only [hxz, hyz, ↓reduceIte]; omega

/-- Abstract spectral signature lemma for nonnegative symmetric matrices satisfying the Lorentzian
reverse Cauchy–Schwarz bound and positive-eigenvector uniqueness. -/
private lemma hasLorentzianSignature_of_spectral_data {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (v : I → ℝ) (sFin : Finset I)
    (hM_symm : M.IsSymm) (hM_nn : ∀ i j, 0 ≤ M i j) (hv : ∀ i, 0 < v i)
    (hsFin : ∀ i, i ∈ sFin ↔ 0 < (M *ᵥ v) i)
    (hCS : ∀ w : I → ℝ, M.toQuadraticForm' w ≤
      ∑ i ∈ sFin, ((M *ᵥ w) i) ^ 2 / ((M *ᵥ v) i / v i))
    (hadj_conn : ∀ (q : {x : I // x ∈ sFin} → ℝ) (i₀ : {x : I // x ∈ sFin}),
      (∀ k, q k ≤ q i₀) →
      (∀ i j : {x : I // x ∈ sFin}, q i = q i₀ → 0 < M i.1 j.1 → q j = q i₀) →
      ∀ j, q j = q i₀) :
    M.HasLorentzianSignature := by
  let S := {x : I // x ∈ sFin}
  have hMv_nn : ∀ i, 0 ≤ (M *ᵥ v) i := fun i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM_nn i j) (hv j).le
  have hM_zero_left : ∀ i j, i ∉ sFin → M i j = 0 := fun i j hi ↦ by
    have h0 : (M *ᵥ v) i = 0 := le_antisymm (not_lt.mp (mt (hsFin i).mpr hi)) (hMv_nn i)
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hM_nn i k) (hv k).le).mp h0 j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hsum).resolve_right (hv j).ne'
  have hM_zero_right : ∀ i j, j ∉ sFin → M i j = 0 := fun i j hj ↦
    (hM_symm.apply i j).symm.trans (hM_zero_left j i hj)
  let MS : Matrix S S ℝ := fun i j ↦ M i.1 j.1
  let d : S → ℝ := fun i ↦ (M *ᵥ v) i.1 / v i.1
  have hd_pos : ∀ i : S, 0 < d i := fun i ↦ div_pos ((hsFin i.1).mp i.2) (hv i.1)
  have hMS_symm : MS.IsSymm := Matrix.IsSymm.ext fun i j ↦ hM_symm.apply i.1 j.1
  have hM_quad_eq : ∀ w : I → ℝ,
      M.toQuadraticForm' w = MS.toQuadraticForm' (fun i : S ↦ w i.1) := fun w ↦ by
    rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, MS]
    trans ∑ i ∈ sFin, ∑ j ∈ sFin, w i * (M i j * w j)
    · rw [← Finset.sum_subset (Finset.subset_univ sFin)]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ sFin)]
        exact fun j _ hj ↦ by rw [hM_zero_right i j hj, zero_mul, mul_zero]
      · exact fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [hM_zero_left i j hi, zero_mul, mul_zero]
    · rw [← Finset.sum_coe_sort sFin (fun x ↦ ∑ j ∈ sFin, w x * (M x j * w j))]
      exact Finset.sum_congr rfl fun x _ ↦
        (Finset.sum_coe_sort sFin (fun y ↦ w x.1 * (M x.1 y * w y))).symm
  have hMS_mulVec : ∀ (u : S → ℝ) (i : S), (MS *ᵥ u) i =
      (M *ᵥ fun x : I ↦ if hx : x ∈ sFin then u ⟨x, hx⟩ else 0) i.1 := fun u i ↦ by
    simp only [Matrix.mulVec, dotProduct, MS]
    trans ∑ j ∈ sFin, M i.1 j * (if hj : j ∈ sFin then u ⟨j, hj⟩ else 0)
    · rw [← Finset.sum_coe_sort sFin
        (fun j ↦ M i.1 j * (if hj : j ∈ sFin then u ⟨j, hj⟩ else 0))]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
    · rw [← Finset.sum_subset (Finset.subset_univ sFin)]
      exact fun j _ hj ↦ by simp [hj]
  have hMS_v : ∀ i : S, (MS *ᵥ fun j : S ↦ v j.1) i = d i * v i.1 := fun i ↦ by
    rw [hMS_mulVec (fun j : S ↦ v j.1) i]
    have hEq : (M *ᵥ fun x : I ↦ if hx : x ∈ sFin then v x else 0) i.1 = (M *ᵥ v) i.1 := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ sFin <;> simp [hj, hM_zero_right i.1 j]
    rw [hEq, div_mul_cancel₀ _ (hv i.1).ne']
  let A : Matrix S S ℝ := fun i j ↦ MS i j / (Real.sqrt (d i) * Real.sqrt (d j))
  have hA_herm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <|
    Matrix.IsSymm.ext fun i j ↦ by dsimp [A]; rw [hMS_symm.apply i j, mul_comm]
  have hA_to_MS : ∀ (lam : ℝ) (y : S → ℝ), A *ᵥ y = lam • y →
      ∀ i : S, (MS *ᵥ fun j ↦ y j / Real.sqrt (d j)) i =
        lam * (d i * (y i / Real.sqrt (d i))) := fun lam y hAy i ↦ by
    have hAi : (A *ᵥ y) i = lam * y i := congrFun hAy i
    have hAi_exp : (A *ᵥ y) i = (MS *ᵥ fun j ↦ y j / Real.sqrt (d j)) i / Real.sqrt (d i) := by
      simp only [Matrix.mulVec, dotProduct, A, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdi : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd_pos i)).ne'
      have hdj : Real.sqrt (d j) ≠ 0 := (Real.sqrt_pos.mpr (hd_pos j)).ne'
      field_simp
    rw [hAi_exp] at hAi
    have hdi_pos : 0 < Real.sqrt (d i) := Real.sqrt_pos.mpr (hd_pos i)
    rw [(div_eq_iff hdi_pos.ne').mp hAi]
    have h2 : y i / Real.sqrt (d i) * Real.sqrt (d i) = y i := div_mul_cancel₀ _ hdi_pos.ne'
    calc lam * y i * Real.sqrt (d i)
        = lam * ((y i / Real.sqrt (d i) * Real.sqrt (d i)) * Real.sqrt (d i)) := by rw [h2]; ring
      _ = lam * (d i * (y i / Real.sqrt (d i))) := by
          rw [mul_assoc (y i / Real.sqrt (d i)), Real.mul_self_sqrt (hd_pos i).le]; ring
  have heig_le_sq : ∀ (lam : ℝ) (y : S → ℝ), y ≠ 0 → A *ᵥ y = lam • y → lam ≤ lam ^ 2 :=
    fun lam y hy hAy ↦ by
      let u : S → ℝ := fun i ↦ y i / Real.sqrt (d i)
      let w : I → ℝ := fun x ↦ if hx : x ∈ sFin then u ⟨x, hx⟩ else 0
      have hMSu : ∀ i : S, (MS *ᵥ u) i = lam * (d i * u i) := hA_to_MS lam y hAy
      have hMw_eq : ∀ i : S, (M *ᵥ w) i.1 = (MS *ᵥ u) i := fun i ↦ (hMS_mulVec u i).symm
      have hw_quad : M.toQuadraticForm' w = lam * (y ⬝ᵥ y) := by
        rw [hM_quad_eq]
        have hsub : (fun i : S ↦ w i.1) = u := _root_.funext fun i ↦ by simp [w, i.2]
        rw [hsub, Matrix.toQuadraticForm'_apply, dotProduct, dotProduct]
        simp_rw [hMSu, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [u]
        have hsq : Real.sqrt (d i) * Real.sqrt (d i) = d i := Real.mul_self_sqrt (hd_pos i).le
        calc (y i / Real.sqrt (d i)) * (lam * (d i * (y i / Real.sqrt (d i))))
            = lam * (y i * y i) * (d i / (Real.sqrt (d i) * Real.sqrt (d i))) := by ring
          _ = lam * (y i * y i) := by rw [hsq, div_self (hd_pos i).ne', mul_one]
      have hrhs : ∑ i ∈ sFin, ((M *ᵥ w) i) ^ 2 / ((M *ᵥ v) i / v i) = lam ^ 2 * (y ⬝ᵥ y) := by
        rw [← Finset.sum_coe_sort sFin (fun x ↦ ((M *ᵥ w) x) ^ 2 / ((M *ᵥ v) x / v x))]
        simp_rw [hMw_eq, hMSu, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [u]
        have hsq : Real.sqrt (d i) ^ 2 = d i := Real.sq_sqrt (hd_pos i).le
        have hdi : d i ≠ 0 := (hd_pos i).ne'
        have hsqrt_ne : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd_pos i)).ne'
        change (lam * (d i * (y i / Real.sqrt (d i)))) ^ 2 / d i = lam ^ 2 * (y i * y i)
        rw [show (lam * (d i * (y i / Real.sqrt (d i)))) ^ 2 / d i =
            lam ^ 2 * (y i * y i) * (d i / Real.sqrt (d i) ^ 2) by field_simp,
          hsq, div_self hdi, mul_one]
      have hcs := hCS w; rw [hw_quad, hrhs] at hcs
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
      exact le_of_mul_le_mul_right hcs (lt_of_lt_of_le (mul_self_pos.mpr hi₀)
        (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (y i)) (Finset.mem_univ i₀)))
  have heig_le_one : ∀ (lam : ℝ) (y : S → ℝ), y ≠ 0 → A *ᵥ y = lam • y → lam ≤ 1 :=
    fun lam y hy hAy ↦ by
      by_cases hne : Nonempty S
      · let u : S → ℝ := fun i ↦ y i / Real.sqrt (d i)
        let r : S → ℝ := fun i ↦ |u i| / v i.1
        obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
        have hr_pos : 0 < r i₀ := by
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
          exact lt_of_lt_of_le
            (div_pos (abs_pos.mpr (div_ne_zero hj (Real.sqrt_pos.mpr (hd_pos j)).ne')) (hv j.1))
            (hi₀_max j (Finset.mem_univ j))
        have habs : |lam| * (d i₀ * |u i₀|) ≤ d i₀ * |u i₀| := by
          have hvi0 : v i₀.1 ≠ 0 := (hv i₀.1).ne'
          calc |lam| * (d i₀ * |u i₀|)
              = |(MS *ᵥ u) i₀| := by
                rw [hA_to_MS lam y hAy i₀, abs_mul, abs_mul, abs_of_pos (hd_pos i₀)]
            _ ≤ ∑ j : S, |MS i₀ j * u j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : S, MS i₀ j * |u j| := Finset.sum_congr rfl fun j _ ↦ by
                rw [abs_mul, abs_of_nonneg (hM_nn i₀.1 j.1)]
            _ ≤ ∑ j : S, MS i₀ j * (r i₀ * v j.1) := Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left
                  ((div_le_iff₀ (hv j.1)).mp (hi₀_max j (Finset.mem_univ j))) (hM_nn i₀.1 j.1)
            _ = r i₀ * (MS *ᵥ fun j : S ↦ v j.1) i₀ := by
                rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
            _ = r i₀ * (d i₀ * v i₀.1) := by rw [hMS_v i₀]
            _ = d i₀ * |u i₀| := by simp only [r]; field_simp
        have hu_pos : 0 < |u i₀| := by
          simpa [r, div_mul_cancel₀ _ (hv i₀.1).ne'] using mul_pos hr_pos (hv i₀.1)
        exact (le_abs_self lam).trans
          (le_of_mul_le_mul_right (by simpa [one_mul] using habs) (mul_pos (hd_pos i₀) hu_pos))
      · exact absurd (_root_.funext fun i ↦ False.elim (hne ⟨i⟩)) hy
  have heig_one_unique : ∀ (y : S → ℝ), A *ᵥ y = y →
      ∃ c : ℝ, ∀ i : S, y i = c * (Real.sqrt (d i) * v i.1) := fun y hAy ↦ by
    by_cases hne : Nonempty S
    · let u : S → ℝ := fun i ↦ y i / Real.sqrt (d i)
      let q : S → ℝ := fun i ↦ u i / v i.1
      have hMSu : ∀ i : S, (MS *ᵥ u) i = d i * u i := fun i ↦ by
        simpa [one_mul] using hA_to_MS 1 y (by simpa using hAy) i
      have hharm : ∀ i : S, ∑ j : S, MS i j * v j.1 * (q i - q j) = 0 := fun i ↦ by
        have h1 : ∑ j : S, MS i j * v j.1 * q i = d i * u i := by
          rw [← Finset.sum_mul, show ∑ j : S, MS i j * v j.1 = d i * v i.1 from hMS_v i]
          simp only [q]; rw [mul_assoc, mul_div_cancel₀ _ (hv i.1).ne']
        have h2 : ∑ j : S, MS i j * v j.1 * q j = d i * u i := by
          rw [← hMSu i, Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun j _ ↦ by
            simp only [q]; rw [mul_assoc, mul_div_cancel₀ _ (hv j.1).ne']
        simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
      obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ q Finset.univ_nonempty
      have hmax_prop : ∀ i j : S, q i = q i₀ → 0 < M i.1 j.1 → q j = q i₀ := fun i j hqi hMij ↦ by
        have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ MS i k * v k.1 * (q i - q k) := fun k _ ↦
          mul_nonneg (mul_nonneg (hM_nn i.1 k.1) (hv k.1).le)
            (sub_nonneg.mpr (hqi ▸ hi₀_max k (Finset.mem_univ k)))
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (hharm i) j (Finset.mem_univ j)
        linarith [(mul_eq_zero.mp hterm0).resolve_left (mul_pos hMij (hv j.1)).ne']
      have hq_const := hadj_conn q i₀ (fun k ↦ hi₀_max k (Finset.mem_univ k)) hmax_prop
      refine ⟨q i₀, fun i ↦ ?_⟩
      have hu : u i = q i₀ * v i.1 := (div_eq_iff (hv i.1).ne').mp (hq_const i)
      have hy_i : y i = u i * Real.sqrt (d i) := by
        simp only [u]; rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hd_pos i)).ne']
      rw [hy_i, hu]; ring
    · exact ⟨0, fun i ↦ False.elim (hne ⟨i⟩)⟩
  let eig : S → ℝ := hA_herm.eigenvalues
  let evec : S → S → ℝ := fun i ↦ ⇑(hA_herm.eigenvectorBasis i)
  have hcard_pos : {i : S | 0 < eig i}.ncard ≤ 1 := by
    by_contra hgt
    obtain ⟨i₁, i₂, hi₁, hi₂, hne⟩ :=
      (Set.one_lt_ncard_iff (Set.toFinite {i : S | 0 < eig i})).mp (by omega)
    have hlam_eq : ∀ i : S, 0 < eig i → eig i = 1 := fun i hi ↦ by
      have hy : evec i ≠ 0 :=
        (WithLp.ofLp_eq_zero 2).ne.2 (hA_herm.eigenvectorBasis.orthonormal.ne_zero i)
      have h1 := heig_le_sq _ _ hy (hA_herm.mulVec_eigenvectorBasis i)
      have h2 := heig_le_one _ _ hy (hA_herm.mulVec_eigenvectorBasis i)
      nlinarith
    have hvec : ∀ i : S, 0 < eig i → A *ᵥ evec i = evec i := fun i hi ↦ by
      have h := hA_herm.mulVec_eigenvectorBasis i
      have he : hA_herm.eigenvalues i = 1 := hlam_eq i hi
      rwa [he, one_smul] at h
    obtain ⟨c₁, hc₁⟩ := heig_one_unique (evec i₁) (hvec i₁ hi₁)
    obtain ⟨c₂, hc₂⟩ := heig_one_unique (evec i₂) (hvec i₂ hi₂)
    have hortho : inner ℝ (hA_herm.eigenvectorBasis i₁) (hA_herm.eigenvectorBasis i₂) = 0 :=
      hA_herm.eigenvectorBasis.orthonormal.2 hne
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hortho
    have hdot : ∑ k : S, evec i₂ k * evec i₁ k = 0 := by
      simpa [dotProduct, evec] using hortho
    have hsum0 : (c₁ * c₂) * ∑ k : S, (Real.sqrt (d k) * v k.1) ^ 2 = 0 := by
      rw [Finset.mul_sum, ← hdot]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hc₁ k, hc₂ k]; ring
    have hpos_sum : 0 < ∑ k : S, (Real.sqrt (d k) * v k.1) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos (mul_pos (Real.sqrt_pos.mpr (hd_pos i₁)) (hv i₁.1)))
        (Finset.single_le_sum (f := fun k : S ↦ (Real.sqrt (d k) * v k.1) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₁))
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hsum0).resolve_right hpos_sum.ne') with hc10 | hc20
    · exact (WithLp.ofLp_eq_zero 2).ne.2 (hA_herm.eigenvectorBasis.orthonormal.ne_zero i₁)
        (_root_.funext fun k ↦ by change evec i₁ k = 0; rw [hc₁ k, hc10, zero_mul])
    · exact (WithLp.ofLp_eq_zero 2).ne.2 (hA_herm.eigenvectorBasis.orthonormal.ne_zero i₂)
        (_root_.funext fun k ↦ by change evec i₂ k = 0; rw [hc₂ k, hc20, zero_mul])
  let U : Matrix S S ℝ := hA_herm.eigenvectorUnitary
  have hA_spec : A = U * Matrix.diagonal eig * Uᵀ := by
    simpa [U, eig, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hA_herm.spectral_theorem
  let L : (I → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun w ↦ Uᵀ *ᵥ (fun i : S ↦ Real.sqrt (d i) * w i.1)
      map_add' := fun x y ↦ by rw [← Matrix.mulVec_add]; congr 1; ext i; simp [mul_add]
      map_smul' := fun c x ↦ by rw [← Matrix.mulVec_smul]; congr 1; ext i; simp [mul_left_comm] }
  have hM_eq_weighted : ∀ w : I → ℝ, M.toQuadraticForm' w = ∑ k : S, eig k * (L w k) ^ 2 :=
    fun w ↦ by
      rw [hM_quad_eq w, Matrix.toQuadraticForm'_apply]
      let z : S → ℝ := fun i ↦ Real.sqrt (d i) * w i.1
      have hMS_eq : ∀ i j : S, MS i j = Real.sqrt (d i) * A i j * Real.sqrt (d j) := fun i j ↦ by
        simp only [A]
        have hdi : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd_pos i)).ne'
        have hdj : Real.sqrt (d j) ≠ 0 := (Real.sqrt_pos.mpr (hd_pos j)).ne'
        field_simp
      have hquad_A : (fun i : S ↦ w i.1) ⬝ᵥ (MS *ᵥ fun i : S ↦ w i.1) = z ⬝ᵥ (A *ᵥ z) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, z]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hMS_eq i j]; ring
      have hspec_z : z ⬝ᵥ (A *ᵥ z) = (Uᵀ *ᵥ z) ⬝ᵥ (Matrix.diagonal eig *ᵥ (Uᵀ *ᵥ z)) := by
        rw [hA_spec, mul_assoc U, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [hquad_A, hspec_z]
      simp only [dotProduct, Matrix.mulVec_diagonal, L, LinearMap.coe_mk, AddHom.coe_mk, z]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
    QuadraticForm.hasLorentzianBound_iff_exists_ker]
  by_cases hne : {i : S | 0 < eig i}.Nonempty
  · obtain ⟨k₀, hk₀⟩ := hne
    have honly : ∀ k : S, 0 < eig k → k = k₀ := fun k hk ↦ by
      by_contra hne_k
      have hsub : ({k, k₀} : Set S) ⊆ {j : S | 0 < eig j} := by
        rintro x (rfl | rfl) <;> assumption
      have h2 := (Set.ncard_pair hne_k).symm.trans_le (Set.ncard_le_ncard hsub); omega
    refine ⟨(LinearMap.proj k₀).comp L, fun w hw ↦ ?_⟩
    rw [hM_eq_weighted w]
    refine Finset.sum_nonpos fun k _ ↦ ?_
    by_cases hk : k = k₀
    · subst hk; have hw0 : L w k = 0 := hw; simp [hw0]
    · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp fun hp ↦ hk (honly k hp)) (sq_nonneg _)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, fun w _ ↦ ?_⟩
    rw [hM_eq_weighted w]
    exact Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonpos_of_nonneg
      (not_lt.mp fun hp ↦ Set.notMem_empty k (hne ▸ hp)) (sq_nonneg _)

/-- Core degree-$3$ positive-direction lemma: if $f \in \mathbb{R}[x_i : i \in I]$ is Lorentzian of
degree $3$ and $v_i > 0$ for all $i \in I$, then $\mathrm{hess}_0(D_v f)$ has Lorentzian
signature. -/
private lemma hasLorentzianSignature_scalarHessian_dirDeriv_of_pos {I : Type*} [Fintype I]
    {f : MvPolynomial I ℝ} (hf : f.IsLorentzian 3) {v : I → ℝ} (hv : ∀ i, 0 < v i) :
    (scalarHessian (dirDeriv v f)).HasLorentzianSignature := by
  classical
  let M : Matrix I I ℝ := scalarHessian (dirDeriv v f)
  have hM_symm : M.IsSymm := scalarHessian_isSymm (dirDeriv v f)
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j ↦ by
    rw [show M i j = ∑ t : I, v t * scalarHessian (MvPolynomial.pderiv t f) i j by
      simp [M, scalarHessian_dirDeriv, Matrix.sum_apply, Matrix.smul_apply]]
    exact Finset.sum_nonneg fun t _ ↦
      mul_nonneg (hv t).le (scalarHessian_pderiv_nonneg hf.coeff_nonneg t i j)
  let sFin : Finset I := Finset.univ.filter (fun i : I ↦ 0 < (M *ᵥ v) i)
  have hsFin : ∀ i, i ∈ sFin ↔ 0 < (M *ᵥ v) i := fun i ↦ by simp [sFin]
  have hMv_nn : ∀ i, 0 ≤ (M *ᵥ v) i := fun i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM_nn i j) (hv j).le
  refine hasLorentzianSignature_of_spectral_data M v sFin hM_symm hM_nn hv hsFin ?_ ?_
  · intro w
    have hM_decomp : M.toQuadraticForm' w =
        ∑ i : I, v i * (scalarHessian (MvPolynomial.pderiv i f)).toQuadraticForm' w := by
      have hmat : M = ∑ i : I, v i • scalarHessian (MvPolynomial.pderiv i f) :=
        scalarHessian_dirDeriv v f
      rw [Matrix.toQuadraticForm'_apply, hmat]
      simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, Matrix.toQuadraticForm'_apply]
      trans ∑ b : I, ∑ i : I, ∑ a : I,
        w b * (v i * scalarHessian (MvPolynomial.pderiv i f) b a * w a)
      · exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hM_decomp]
    have hterm : ∀ i : I,
        v i * (scalarHessian (MvPolynomial.pderiv i f)).toQuadraticForm' w ≤
          if i ∈ sFin then ((M *ᵥ w) i) ^ 2 / ((M *ᵥ v) i / v i) else 0 := fun i ↦ by
      let Hi : Matrix I I ℝ := scalarHessian (MvPolynomial.pderiv i f)
      have hHi_symm : Hi.IsSymm := scalarHessian_isSymm (MvPolynomial.pderiv i f)
      have hHi_sig : Hi.HasLorentzianSignature := (isLorentzian_two_iff.mp (hf.pderiv i)).2.2.1
      have hv_Hi_v : v ⬝ᵥ (Hi *ᵥ v) = (M *ᵥ v) i := (scalarHessian_dirDeriv_mulVec v f v i).symm
      have hv_Hi_w : v ⬝ᵥ (Hi *ᵥ w) = (M *ᵥ w) i := (scalarHessian_dirDeriv_mulVec v f w i).symm
      by_cases hiS : i ∈ sFin
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hiS h]
        have hMvi_pos : 0 < (M *ᵥ v) i := (hsFin i).mp hiS
        have hcs := LinearMap.BilinForm.mul_self_le_sq_of_sigPos_le_one (Matrix.toBilin' Hi)
          (Matrix.isSymm_toBilin'_iff_isSymm.mpr hHi_symm)
          (Matrix.hasLorentzianSignature_iff.mp hHi_sig)
          (show 0 ≤ Matrix.toBilin' Hi v v by
            rw [Matrix.toBilin'_apply', hv_Hi_v]; exact hMvi_pos.le) (y := w)
        simp only [Matrix.toBilin'_apply', hv_Hi_v, hv_Hi_w] at hcs
        rw [div_div_eq_mul_div, le_div_iff₀ hMvi_pos]
        change v i * Hi.toQuadraticForm' w * (M *ᵥ v) i ≤ (M *ᵥ w) i ^ 2 * v i
        rw [Matrix.toQuadraticForm'_apply Hi w]
        calc v i * (w ⬝ᵥ Hi *ᵥ w) * (M *ᵥ v) i
            = v i * ((M *ᵥ v) i * (w ⬝ᵥ Hi *ᵥ w)) := by ring
          _ ≤ v i * (M *ᵥ w) i ^ 2 := mul_le_mul_of_nonneg_left hcs (hv i).le
          _ = (M *ᵥ w) i ^ 2 * v i := by ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiS]
        have h0 : v ⬝ᵥ (Hi *ᵥ v) = 0 :=
          hv_Hi_v ▸ le_antisymm (not_lt.mp (mt (hsFin i).mpr hiS)) (hMv_nn i)
        have hHi0 : Hi = 0 := Matrix.ext fun a b ↦ by
          have hsum_nn : ∀ x ∈ Finset.univ, 0 ≤ v x * (Hi *ᵥ v) x := fun x _ ↦
            mul_nonneg (hv x).le (Finset.sum_nonneg fun y _ ↦
              mul_nonneg (scalarHessian_pderiv_nonneg hf.coeff_nonneg i x y) (hv y).le)
          have ha0 := (Finset.sum_eq_zero_iff_of_nonneg hsum_nn).mp h0 a (Finset.mem_univ a)
          have hrow0 : (Hi *ᵥ v) a = 0 := (mul_eq_zero.mp ha0).resolve_left (hv a).ne'
          have hab0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
            mul_nonneg (scalarHessian_pderiv_nonneg hf.coeff_nonneg i a y) (hv y).le).mp
            hrow0 b (Finset.mem_univ b)
          exact (mul_eq_zero.mp hab0).resolve_right (hv b).ne'
        change v i * Hi.toQuadraticForm' w ≤ 0
        rw [hHi0, Matrix.toQuadraticForm'_apply, Matrix.zero_mulVec, dotProduct_zero, mul_zero]
    calc ∑ i : I, v i * (scalarHessian (MvPolynomial.pderiv i f)).toQuadraticForm' w
        ≤ ∑ i : I, if i ∈ sFin then ((M *ᵥ w) i) ^ 2 / ((M *ᵥ v) i / v i) else 0 :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ∑ i ∈ sFin, ((M *ᵥ w) i) ^ 2 / ((M *ᵥ v) i / v i) := by
          rw [← Finset.sum_filter]; congr 1; ext x; simp
  · intro q i₀ _ hmax_prop j
    by_cases hji : j = i₀
    · rw [hji]
    have hmem_supp : ∀ x : {x : I // x ∈ sFin}, ∃ m ∈ f.support, 1 ≤ m x.1 := fun x ↦ by
      have hxpos : 0 < ∑ y : I, M x.1 y * v y := (hsFin x.1).mp x.2
      obtain ⟨y, _, hypos⟩ := Finset.exists_lt_of_sum_lt
        (show ∑ _y : I, (0 : ℝ) < ∑ y : I, M x.1 y * v y by rwa [Finset.sum_const_zero])
      obtain ⟨m, hm, hle⟩ := (scalarHessian_dirDeriv_entry_pos_iff hf.isHomogeneous
        hf.coeff_nonneg hv x.1 y).mp (pos_of_mul_pos_left hypos (hv y).le)
      exact ⟨m, hm, by
        have := hle x.1; simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this; omega⟩
    have hadj : ∀ (x y : I) (hx : x ∈ sFin) (hy : y ∈ sFin),
        (∃ m ∈ f.support, Finsupp.single x 1 + Finsupp.single y 1 ≤ m) →
        q ⟨x, hx⟩ = q i₀ → q ⟨y, hy⟩ = q i₀ := fun x y hx hy hex hqx ↦
      hmax_prop ⟨x, hx⟩ ⟨y, hy⟩ hqx
        ((scalarHessian_dirDeriv_entry_pos_iff hf.isHomogeneous hf.coeff_nonneg hv x y).mpr hex)
    have hmemS_of_supp : ∀ (x : I) (m : I →₀ ℕ), m ∈ f.support → 1 ≤ m x → x ∈ sFin :=
      fun x m hm hmx ↦ by
        have hm_deg : m.degree = 3 := by
          rw [Finsupp.degree_apply]; exact (hf.isHomogeneous.degree_eq_sum_deg_support hm).symm
        have hsub_deg : (m - Finsupp.single x 1).degree = 2 := by
          have h := congr_arg Finsupp.degree
            (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hmx))
          rw [map_add, Finsupp.degree_single, hm_deg] at h; omega
        obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.mpr
          (show m - Finsupp.single x 1 ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hsub_deg; omega)
        have h1 : Finsupp.single y 1 ≤ m - Finsupp.single x 1 :=
          Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy))
        have hle : Finsupp.single x 1 + Finsupp.single y 1 ≤ m :=
          (add_le_add_right h1 _).trans_eq
            (by rw [add_comm, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hmx)])
        have hMxy : 0 < M x y :=
          (scalarHessian_dirDeriv_entry_pos_iff hf.isHomogeneous hf.coeff_nonneg hv x y).mpr
            ⟨m, hm, hle⟩
        exact (hsFin x).mpr (lt_of_lt_of_le (mul_pos hMxy (hv y))
          (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hM_nn x k) (hv k).le) (Finset.mem_univ y)))
    obtain ⟨a, ha_supp, ha_i⟩ := hmem_supp i₀
    obtain ⟨b, hb_supp, hb_j⟩ := hmem_supp j
    by_cases haj : 1 ≤ a j.1
    · exact hadj i₀.1 j.1 i₀.2 j.2
        ⟨a, ha_supp, finsupp_two_single_le (fun h ↦ hji (Subtype.ext h.symm)) ha_i haj⟩ rfl
    · obtain ⟨k, hbk_lt, hb'_supp⟩ := hf.isMConvex_support b hb_supp a ha_supp j.1 (by omega)
      let b' : I →₀ ℕ := b - Finsupp.single j.1 1 + Finsupp.single k 1
      have hak1 : 1 ≤ a k := by omega
      have hkS : k ∈ sFin := hmemS_of_supp k a ha_supp hak1
      have hqk : q ⟨k, hkS⟩ = q i₀ := by
        by_cases hki : k = i₀.1
        · exact congrArg q (Subtype.ext hki)
        · exact hadj i₀.1 k i₀.2 hkS
            ⟨a, ha_supp, finsupp_two_single_le (Ne.symm hki) ha_i hak1⟩ rfl
      have hb_deg : b.degree = 3 := by
        rw [Finsupp.degree_apply]; exact (hf.isHomogeneous.degree_eq_sum_deg_support hb_supp).symm
      have hsub_deg : (b - Finsupp.single j.1 1).degree = 2 := by
        have h := congr_arg Finsupp.degree
          (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hb_j))
        rw [map_add, Finsupp.degree_single, hb_deg] at h; omega
      obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.mpr
        (show b - Finsupp.single j.1 1 ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hsub_deg; omega)
      have h1 : Finsupp.single r 1 ≤ b - Finsupp.single j.1 1 :=
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr))
      have hle_b' : Finsupp.single k 1 + Finsupp.single r 1 ≤ b' :=
        (add_le_add_right h1 _).trans_eq (add_comm _ _)
      have hle_b : Finsupp.single r 1 + Finsupp.single j.1 1 ≤ b :=
        (add_le_add_left h1 _).trans_eq (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hb_j))
      have hrS : r ∈ sFin := hmemS_of_supp r b hb_supp (by
        have := hle_b r; simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this; omega)
      exact hadj r j.1 hrS j.2 ⟨b, hb_supp, hle_b⟩ (hadj k r hkS hrS ⟨b', hb'_supp, hle_b'⟩ hqk)

/-- Degree-$3$ nonnegative-direction lemma via lower semicontinuity of `sigPos`. -/
private lemma hasLorentzianSignature_scalarHessian_dirDeriv_of_nonneg {I : Type*} [Fintype I]
    {f : MvPolynomial I ℝ} (hf : f.IsLorentzian 3) {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (scalarHessian (dirDeriv v f)).HasLorentzianSignature := by
  classical
  rw [Matrix.hasLorentzianSignature_iff]
  let B : ℝ → LinearMap.BilinForm ℝ (I → ℝ) :=
    fun ε ↦ Matrix.toBilin' (scalarHessian (dirDeriv (fun i ↦ v i + ε) f))
  let B₀ : LinearMap.BilinForm ℝ (I → ℝ) := Matrix.toBilin' (scalarHessian (dirDeriv v f))
  have htend : ∀ x y : I → ℝ,
      Tendsto (fun ε ↦ B ε x y) (nhdsWithin 0 (Set.Ioi 0)) (nhds (B₀ x y)) := fun x y ↦ by
    let slope : ℝ := ∑ i : I, Matrix.toBilin' (scalarHessian (MvPolynomial.pderiv i f)) x y
    have hform : ∀ ε : ℝ, B ε x y = B₀ x y + ε * slope := fun ε ↦ by
      have hmat : scalarHessian (dirDeriv (fun i ↦ v i + ε) f) =
          scalarHessian (dirDeriv v f) + ε • ∑ i : I, scalarHessian (MvPolynomial.pderiv i f) := by
        rw [scalarHessian_dirDeriv, scalarHessian_dirDeriv, Finset.smul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [add_smul]
      change Matrix.toBilin' (scalarHessian (dirDeriv (fun i ↦ v i + ε) f)) x y = _
      rw [hmat, map_add, map_smul, map_sum]; simp [B₀, slope]
    simp_rw [hform]
    have hc : Continuous (fun ε : ℝ ↦ B₀ x y + ε * slope) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have ht0 : Tendsto (fun ε : ℝ ↦ B₀ x y + ε * slope) (nhds 0) (nhds (B₀ x y + 0 * slope)) :=
      hc.continuousAt.tendsto
    rw [zero_mul, add_zero] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), sigPos (B ε).toQuadraticMap ≤ 1 :=
    eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
      Matrix.hasLorentzianSignature_iff.mp (hasLorentzianSignature_scalarHessian_dirDeriv_of_pos hf
        (v := fun i ↦ v i + ε) (fun i ↦ add_pos_of_nonneg_of_pos (hv i) hε))
  exact LinearMap.BilinForm.sigPos_le_of_tendsto htend hle

/-- **Brändén–Huh Directional Derivative Theorem**: if $f \in \mathbb{R}[x_i : i \in I]$ is
Lorentzian of degree $d$ and $v \in \mathbb{R}_{\ge 0}^I$, then the directional derivative
$D_v f = \sum_{i \in I} v_i \partial_{x_i} f$ is Lorentzian of degree $d - 1$. -/
theorem IsLorentzian.dirDeriv {I : Type*} [Fintype I] {d : ℕ} {f : MvPolynomial I ℝ}
    (hf : f.IsLorentzian d) {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (MvPolynomial.dirDeriv v f).IsLorentzian (d - 1) := by
  induction d generalizing f with
  | zero =>
    have hf0 : MvPolynomial.dirDeriv v f = 0 := by
      ext m
      simp only [coeff_dirDeriv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [hf.isHomogeneous.coeff_eq_zero
          (show (m + Finsupp.single i 1).degree ≠ 0 by rw [map_add, Finsupp.degree_single]; omega),
          zero_mul, mul_zero]
    rw [hf0]; exact isLorentzian_zero 0
  | succ d ih =>
    rcases d with _ | _ | d
    · exact isLorentzian_zero_iff.mpr
        ⟨hf.isHomogeneous.dirDeriv v, coeff_dirDeriv_nonneg hv hf.coeff_nonneg⟩
    · exact isLorentzian_one_iff.mpr
        ⟨hf.isHomogeneous.dirDeriv v, coeff_dirDeriv_nonneg hv hf.coeff_nonneg⟩
    · rcases d with _ | d
      · exact isLorentzian_two_iff.mpr
          ⟨hf.isHomogeneous.dirDeriv v, coeff_dirDeriv_nonneg hv hf.coeff_nonneg,
            hasLorentzianSignature_scalarHessian_dirDeriv_of_nonneg hf hv,
            hf.isMConvex_support.support_dirDeriv hv hf.coeff_nonneg⟩
      · refine isLorentzian_succ_succ_succ_iff.mpr
          ⟨hf.isHomogeneous.dirDeriv v, hf.isMConvex_support.support_dirDeriv hv hf.coeff_nonneg,
            fun i ↦ ?_⟩
        rw [pderiv_dirDeriv_comm]; exact ih (hf.pderiv i)

end DirDerivReal
end MvPolynomial

/-! ### 4. External Products, Arbitrary Renaming, and Products of Lorentzian Polynomials -/

namespace MvPolynomial
section ExternalProduct

private lemma coeff_externalMul {I J K : Type*} [CommSemiring K]
    (f : MvPolynomial I K) (g : MvPolynomial J K) (m : (I ⊕ J) →₀ ℕ) :
    (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g).coeff m =
      f.coeff (m.comapDomain Sum.inl Sum.inl_injective.injOn) *
        g.coeff (m.comapDomain Sum.inr Sum.inr_injective.injOn) := by
  classical
  let m₁ : I →₀ ℕ := m.comapDomain Sum.inl Sum.inl_injective.injOn
  let m₂ : J →₀ ℕ := m.comapDomain Sum.inr Sum.inr_injective.injOn
  have hm_decomp : m₁.mapDomain Sum.inl + m₂.mapDomain Sum.inr = m := by
    ext (i | j)
    · rw [external_sum_inl_apply]; rfl
    · rw [external_sum_inr_apply]; rfl
  rw [coeff_mul, Finset.sum_eq_single (m₁.mapDomain Sum.inl, m₂.mapDomain Sum.inr)]
  · rw [coeff_rename_mapDomain _ Sum.inl_injective, coeff_rename_mapDomain _ Sum.inr_injective]
  · intro ⟨a, b⟩ hab hne
    by_contra hnz
    obtain ⟨a', ha'_eq, _⟩ := coeff_rename_ne_zero Sum.inl f a (left_ne_zero_of_mul hnz)
    obtain ⟨b', hb'_eq, _⟩ := coeff_rename_ne_zero Sum.inr g b (right_ne_zero_of_mul hnz)
    have hsum : a'.mapDomain Sum.inl + b'.mapDomain Sum.inr = m := by
      rw [ha'_eq, hb'_eq]; exact Finset.mem_antidiagonal.mp hab
    have ha'_id : a' = m₁ := Finsupp.ext fun i ↦ by
      have := Finsupp.ext_iff.mp hsum (Sum.inl i); rwa [external_sum_inl_apply] at this
    have hb'_id : b' = m₂ := Finsupp.ext fun j ↦ by
      have := Finsupp.ext_iff.mp hsum (Sum.inr j); rwa [external_sum_inr_apply] at this
    exact hne (Prod.ext (by rw [← ha'_eq, ha'_id]) (by rw [← hb'_eq, hb'_id]))
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hm_decomp) hnot

private lemma support_externalMul {I J K : Type*} [CommSemiring K] [NoZeroDivisors K]
    (f : MvPolynomial I K) (g : MvPolynomial J K) :
    ((MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g).support :
        Set ((I ⊕ J) →₀ ℕ)) =
      {m : (I ⊕ J) →₀ ℕ | ∃ a ∈ (f.support : Set (I →₀ ℕ)),
        ∃ b ∈ (g.support : Set (J →₀ ℕ)), m = a.mapDomain Sum.inl + b.mapDomain Sum.inr} := by
  classical
  ext m
  simp only [Finset.mem_coe, mem_support_iff, coeff_externalMul, mul_ne_zero_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hf, hg⟩
    refine ⟨m.comapDomain Sum.inl Sum.inl_injective.injOn, hf,
      m.comapDomain Sum.inr Sum.inr_injective.injOn, hg, ?_⟩
    ext (i | j)
    · rw [external_sum_inl_apply]; rfl
    · rw [external_sum_inr_apply]; rfl
  · rintro ⟨a, ha, b, hb, rfl⟩
    have h1 : (a.mapDomain Sum.inl + b.mapDomain Sum.inr).comapDomain Sum.inl
        Sum.inl_injective.injOn = a := Finsupp.ext fun i ↦ external_sum_inl_apply a b i
    have h2 : (a.mapDomain Sum.inl + b.mapDomain Sum.inr).comapDomain Sum.inr
        Sum.inr_injective.injOn = b := Finsupp.ext fun j ↦ external_sum_inr_apply a b j
    rw [h1, h2]; exact ⟨ha, hb⟩

private lemma pderiv_rename_inj {W σ K : Type*} [CommSemiring K] {ι : W → σ}
    (hι : Function.Injective ι) (f : MvPolynomial W K) (w : W) :
    MvPolynomial.pderiv (ι w) (MvPolynomial.rename ι f) =
      MvPolynomial.rename ι (MvPolynomial.pderiv w f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, rename_X, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, rename_X, hp]
    by_cases hkw : k = w
    · subst hkw; simp
    · rw [pderiv_X_of_ne hkw, pderiv_X_of_ne (hι.ne hkw)]; simp

private lemma pderiv_rename_notMem_range {W σ K : Type*} [CommSemiring K] {ι : W → σ} {s : σ}
    (hs : ∀ w, ι w ≠ s) (f : MvPolynomial W K) :
    MvPolynomial.pderiv s (MvPolynomial.rename ι f) = 0 := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, rename_X, pderiv_mul, hp, zero_mul, zero_add, pderiv_X_of_ne (hs k), mul_zero]

private lemma pderiv_inl_externalMul {I J K : Type*} [CommSemiring K]
    (f : MvPolynomial I K) (g : MvPolynomial J K) (i : I) :
    MvPolynomial.pderiv (Sum.inl i)
        (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g) =
      MvPolynomial.rename Sum.inl (MvPolynomial.pderiv i f) * MvPolynomial.rename Sum.inr g := by
  rw [pderiv_mul, pderiv_rename_inj Sum.inl_injective,
    pderiv_rename_notMem_range (fun _ ↦ by simp), mul_zero, add_zero]

private lemma pderiv_inr_externalMul {I J K : Type*} [CommSemiring K]
    (f : MvPolynomial I K) (g : MvPolynomial J K) (j : J) :
    MvPolynomial.pderiv (Sum.inr j)
        (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g) =
      MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr (MvPolynomial.pderiv j g) := by
  rw [pderiv_mul, pderiv_rename_notMem_range (fun _ ↦ by simp),
    pderiv_rename_inj Sum.inr_injective, zero_mul, zero_add]

private lemma isHomogeneous_rename {W I K : Type*} [CommSemiring K] (π : W → I) {d : ℕ}
    {f : MvPolynomial W K} (hf : f.IsHomogeneous d) :
    (MvPolynomial.rename π f).IsHomogeneous d := by
  rw [rename_eq_aeval]
  simpa [one_mul] using hf.aeval (X ∘ π) fun w ↦ isHomogeneous_X K (π w)

private lemma eq_C_coeff_zero_of_isHomogeneous_zero {W K : Type*} [CommSemiring K]
    {p : MvPolynomial W K} (hp : p.IsHomogeneous 0) : p = C (p.coeff 0) := by
  classical
  ext m; rw [coeff_C]; by_cases hm : 0 = m
  · subst hm; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, hp.coeff_eq_zero]
    exact fun hdeg ↦ hm ((Finsupp.degree_eq_zero_iff m).mp hdeg).symm

private lemma eval_eq_sum_of_isHomogeneous_one {W K : Type*} [CommSemiring K] [Fintype W]
    {p : MvPolynomial W K} (hp : p.IsHomogeneous 1) (z : W → K) :
    eval z p = ∑ w : W, p.coeff (Finsupp.single w 1) * z w := by
  classical
  have h1 := congrArg (eval z) (sum_X_mul_pderiv_eq hp)
  simp only [one_smul, map_sum, map_mul, eval_X] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hpc := eq_C_coeff_zero_of_isHomogeneous_zero (hp.pderiv (i := w))
  rw [coeff_pderiv, zero_add, Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one] at hpc
  rw [hpc, eval_C, mul_comm]

/-- **External Product of Lorentzian Polynomials** (over any linearly ordered field `K`): if
$f \in K[x_i : i \in I]$ is Lorentzian of degree $d_1$ and $g \in K[y_j : j \in J]$ is Lorentzian
of degree $d_2$, then $f(x) g(y) \in K[x_i, y_j]$ is Lorentzian of degree $d_1 + d_2$. -/
theorem IsLorentzian.externalMul {I J K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype I] [Fintype J] {d₁ d₂ : ℕ} {f : MvPolynomial I K} {g : MvPolynomial J K}
    (hf : f.IsLorentzian d₁) (hg : g.IsLorentzian d₂) :
    (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g).IsLorentzian (d₁ + d₂) := by
  classical
  suffices h : ∀ n d₁ d₂ : ℕ, d₁ + d₂ = n →
      ∀ (f : MvPolynomial I K) (g : MvPolynomial J K),
        f.IsLorentzian d₁ → g.IsLorentzian d₂ →
        (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g).IsLorentzian n from
    h (d₁ + d₂) d₁ d₂ rfl f g hf hg
  intro n; induction n with
  | zero =>
    intro d₁ d₂ hsum f g hf hg
    refine isLorentzian_zero_iff.mpr
      ⟨hsum ▸ (isHomogeneous_rename Sum.inl hf.isHomogeneous).mul
        (isHomogeneous_rename Sum.inr hg.isHomogeneous), fun m ↦ ?_⟩
    rw [coeff_externalMul]; exact mul_nonneg (hf.coeff_nonneg _) (hg.coeff_nonneg _)
  | succ n ih =>
    intro d₁ d₂ hsum f g hf hg
    have hhom :
        (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g).IsHomogeneous (n + 1) :=
      hsum ▸ (isHomogeneous_rename Sum.inl hf.isHomogeneous).mul
        (isHomogeneous_rename Sum.inr hg.isHomogeneous)
    have hnn : ∀ m, 0 ≤ (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g).coeff m :=
      fun m ↦ by rw [coeff_externalMul]; exact mul_nonneg (hf.coeff_nonneg _) (hg.coeff_nonneg _)
    have hM : IsMConvex ((MvPolynomial.rename Sum.inl f *
        MvPolynomial.rename Sum.inr g).support : Set ((I ⊕ J) →₀ ℕ)) := by
      rw [support_externalMul]; exact hf.isMConvex_support.externalAdd hg.isMConvex_support
    rcases n with _ | _ | n
    · exact isLorentzian_one_iff.mpr ⟨hhom, hnn⟩
    · refine isLorentzian_two_iff.mpr ⟨hhom, hnn, ?_, hM⟩
      rcases eq_or_ne d₁ 0 with rfl | hd1
      · obtain rfl : d₂ = 2 := by omega
        rw [eq_C_coeff_zero_of_isHomogeneous_zero hf.isHomogeneous, rename_C, ← smul_eq_C_mul]
        exact (isLorentzian_two_iff.mp ((hg.rename_injective Sum.inr_injective).smul_of_nonneg
          (hf.coeff_nonneg 0))).2.2.1
      · rcases eq_or_ne d₂ 0 with rfl | hd2
        · obtain rfl : d₁ = 2 := by omega
          rw [eq_C_coeff_zero_of_isHomogeneous_zero hg.isHomogeneous, rename_C, mul_comm,
            ← smul_eq_C_mul]
          exact (isLorentzian_two_iff.mp ((hf.rename_injective Sum.inl_injective).smul_of_nonneg
            (hg.coeff_nonneg 0))).2.2.1
        · obtain rfl : d₁ = 1 := by omega
          obtain rfl : d₂ = 1 := by omega
          rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
            QuadraticForm.hasLorentzianBound_iff_exists_ker]
          let φ : ((I ⊕ J) → K) →ₗ[K] K :=
            { toFun := fun z ↦ (∑ i : I, f.coeff (Finsupp.single i 1) * z (Sum.inl i)) +
                ∑ j : J, g.coeff (Finsupp.single j 1) * z (Sum.inr j)
              map_add' := fun _ _ ↦ by
                simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
              map_smul' := fun _ _ ↦ by
                simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_add]
                congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring }
          refine ⟨φ, fun z hz ↦ ?_⟩
          have hker : (∑ i : I, f.coeff (Finsupp.single i 1) * z (Sum.inl i)) +
              ∑ j : J, g.coeff (Finsupp.single j 1) * z (Sum.inr j) = 0 := hz
          rw [scalarHessian_toQuadraticForm'_eq_two_mul_eval hhom z, map_mul, eval_rename,
            eval_rename, eval_eq_sum_of_isHomogeneous_one hf.isHomogeneous,
            eval_eq_sum_of_isHomogeneous_one hg.isHomogeneous]
          change 2 * ((∑ i : I, f.coeff (Finsupp.single i 1) * z (Sum.inl i)) *
            ∑ j : J, g.coeff (Finsupp.single j 1) * z (Sum.inr j)) ≤ 0
          rw [eq_neg_of_add_eq_zero_right hker]
          nlinarith [sq_nonneg (∑ i : I, f.coeff (Finsupp.single i 1) * z (Sum.inl i))]
    · refine isLorentzian_succ_succ_succ_iff.mpr ⟨hhom, hM, fun v ↦ ?_⟩
      rcases v with i | j
      · rw [pderiv_inl_externalMul]
        rcases eq_or_ne d₁ 0 with rfl | hd1
        · rw [eq_C_coeff_zero_of_isHomogeneous_zero hf.isHomogeneous, pderiv_C, map_zero, zero_mul]
          exact isLorentzian_zero (n + 2)
        · exact ih (d₁ - 1) d₂ (by omega) (MvPolynomial.pderiv i f) g (hf.pderiv i) hg
      · rw [pderiv_inr_externalMul]
        rcases eq_or_ne d₂ 0 with rfl | hd2
        · rw [eq_C_coeff_zero_of_isHomogeneous_zero hg.isHomogeneous, pderiv_C, map_zero, mul_zero]
          exact isLorentzian_zero (n + 2)
        · exact ih d₁ (d₂ - 1) (by omega) f (MvPolynomial.pderiv j g) hf (hg.pderiv j)

end ExternalProduct

section RenameAndMulReal

private lemma coeff_rename_eq_sum_nonneg {W I : Type*} [DecidableEq I] (π : W → I)
    (f : MvPolynomial W ℝ) (m : I →₀ ℕ) :
    (MvPolynomial.rename π f).coeff m =
      ∑ a ∈ f.support.filter (fun a ↦ a.mapDomain π = m), f.coeff a := by
  classical
  conv_lhs => rw [f.as_sum, map_sum, coeff_sum]
  simp_rw [rename_monomial, coeff_monomial]; rw [Finset.sum_filter]

private lemma support_rename_of_nonneg {W I : Type*} (π : W → I)
    {f : MvPolynomial W ℝ} (hf : ∀ a, 0 ≤ f.coeff a) :
    ((MvPolynomial.rename π f).support : Set (I →₀ ℕ)) =
      Finsupp.mapDomain π '' (f.support : Set (W →₀ ℕ)) := by
  classical
  ext m
  simp only [Finset.mem_coe, mem_support_iff, Set.mem_image, coeff_rename_eq_sum_nonneg]
  constructor
  · intro hne
    let s := f.support.filter (fun a ↦ a.mapDomain π = m)
    have hpos : 0 < ∑ a ∈ s, f.coeff a :=
      lt_of_le_of_ne (Finset.sum_nonneg fun a _ ↦ hf a) (Ne.symm hne)
    obtain ⟨a, ha_mem, _⟩ := Finset.exists_lt_of_sum_lt
      (show ∑ _a ∈ s, (0 : ℝ) < ∑ a ∈ s, f.coeff a by rwa [Finset.sum_const_zero])
    obtain ⟨ha_supp, ha_map⟩ := Finset.mem_filter.mp ha_mem
    exact ⟨a, mem_support_iff.mp ha_supp, ha_map⟩
  · rintro ⟨a, ha_nz, rfl⟩
    have ha_pos : 0 < f.coeff a := lt_of_le_of_ne (hf a) (Ne.symm ha_nz)
    have ha_mem : a ∈ f.support.filter (fun b ↦ b.mapDomain π = a.mapDomain π) :=
      Finset.mem_filter.mpr ⟨mem_support_iff.mpr ha_nz, rfl⟩
    exact (lt_of_lt_of_le ha_pos (Finset.single_le_sum (fun b _ ↦ hf b) ha_mem)).ne'

private lemma pderiv_rename_eq_dirDeriv {W I : Type*} [Fintype W] [DecidableEq I] (π : W → I)
    (i : I) (f : MvPolynomial W ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.rename π f) =
      MvPolynomial.rename π (dirDeriv (fun w : W ↦ if π w = i then (1 : ℝ) else 0) f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [dirDeriv_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p w hp =>
    rw [map_mul, rename_X, pderiv_mul, hp]
    have hdir : dirDeriv (fun u : W ↦ if π u = i then (1 : ℝ) else 0) (p * X w) =
        dirDeriv (fun u : W ↦ if π u = i then (1 : ℝ) else 0) p * X w +
          p * C (if π w = i then (1 : ℝ) else 0) := by
      rw [dirDeriv_mul, dirDeriv_X]
    rw [hdir, map_add, map_mul, map_mul, rename_X, rename_C]
    by_cases hwi : π w = i
    · subst hwi; simp
    · rw [pderiv_X_of_ne hwi, mul_zero, add_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hwi,
        map_zero, mul_zero, add_zero]

/-- **Brändén–Huh Arbitrary Variable Renaming Theorem**: for any map $\pi : W \to I$ between finite
index sets (not necessarily injective), if $f \in \mathbb{R}[x_w : w \in W]$ is Lorentzian of
degree $d$, then `rename π f` is Lorentzian of degree $d$. -/
theorem IsLorentzian.rename {W I : Type*} [Fintype W] [Fintype I] (π : W → I) {d : ℕ}
    {f : MvPolynomial W ℝ} (hf : f.IsLorentzian d) :
    (MvPolynomial.rename π f).IsLorentzian d := by
  classical
  have hnn : ∀ g : MvPolynomial W ℝ, (∀ a, 0 ≤ g.coeff a) →
      ∀ m, 0 ≤ (MvPolynomial.rename π g).coeff m := fun g hg m ↦ by
    rw [coeff_rename_eq_sum_nonneg]; exact Finset.sum_nonneg fun a _ ↦ hg a
  have hM : ∀ g : MvPolynomial W ℝ, (∀ a, 0 ≤ g.coeff a) →
      IsMConvex (g.support : Set (W →₀ ℕ)) →
      IsMConvex ((MvPolynomial.rename π g).support : Set (I →₀ ℕ)) := fun g hg hM ↦ by
    rw [support_rename_of_nonneg π hg]; exact hM.image_mapDomain_any π
  induction d generalizing f with
  | zero =>
    exact isLorentzian_zero_iff.mpr
      ⟨isHomogeneous_rename π hf.isHomogeneous, hnn f hf.coeff_nonneg⟩
  | succ d ih =>
    rcases d with _ | _ | d
    · exact isLorentzian_one_iff.mpr
        ⟨isHomogeneous_rename π hf.isHomogeneous, hnn f hf.coeff_nonneg⟩
    · refine isLorentzian_two_iff.mpr
        ⟨isHomogeneous_rename π hf.isHomogeneous, hnn f hf.coeff_nonneg, ?_,
          hM f hf.coeff_nonneg hf.isMConvex_support⟩
      let L : (I → ℝ) →ₗ[ℝ] (W → ℝ) :=
        { toFun := fun x ↦ x ∘ π
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hH := (isLorentzian_two_iff.mp hf).2.2.1
      rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
        QuadraticForm.hasLorentzianBound_iff_exists_ker] at hH ⊢
      obtain ⟨φ, hφ⟩ := hH
      refine ⟨φ.comp L, fun x hx ↦ ?_⟩
      rw [scalarHessian_toQuadraticForm'_eq_two_mul_eval (isHomogeneous_rename π hf.isHomogeneous),
        eval_rename, ← scalarHessian_toQuadraticForm'_eq_two_mul_eval hf.isHomogeneous]
      exact hφ (L x) hx
    · refine isLorentzian_succ_succ_succ_iff.mpr
        ⟨isHomogeneous_rename π hf.isHomogeneous, hM f hf.coeff_nonneg hf.isMConvex_support,
          fun i ↦ ?_⟩
      rw [pderiv_rename_eq_dirDeriv]
      exact ih (hf.dirDeriv fun w ↦ by split_ifs <;> norm_num)

/-- **Brändén–Huh Product Theorem**: if $f, g \in \mathbb{R}[x_i : i \in I]$ are Lorentzian of
degrees $d_1$ and $d_2$, then $f g$ is Lorentzian of degree $d_1 + d_2$. -/
theorem IsLorentzian.mul {I : Type*} [Fintype I] {d₁ d₂ : ℕ} {f g : MvPolynomial I ℝ}
    (hf : f.IsLorentzian d₁) (hg : g.IsLorentzian d₂) :
    (f * g).IsLorentzian (d₁ + d₂) := by
  have heq : f * g = MvPolynomial.rename (Sum.elim id id)
      (MvPolynomial.rename (Sum.inl : I → I ⊕ I) f *
        MvPolynomial.rename (Sum.inr : I → I ⊕ I) g) := by
    rw [map_mul, rename_rename, rename_rename]
    have h1 : (Sum.elim id id ∘ Sum.inl : I → I) = id := _root_.funext fun _ ↦ rfl
    have h2 : (Sum.elim id id ∘ Sum.inr : I → I) = id := _root_.funext fun _ ↦ rfl
    rw [h1, h2]; simp [rename_id]
  rw [heq]; exact (hf.externalMul hg).rename (Sum.elim id id)

/-- Finite products of Lorentzian polynomials over $\mathbb{R}$ are Lorentzian of degree equal to
the sum of their degrees. -/
theorem isLorentzian_finset_prod {ι I : Type*} [Fintype I] (s : Finset ι)
    (f : ι → MvPolynomial I ℝ) (d : ι → ℕ) (h : ∀ j ∈ s, (f j).IsLorentzian (d j)) :
    (∏ j ∈ s, f j).IsLorentzian (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [Finset.prod_empty, Finset.sum_empty] using
      (isLorentzian_C_of_nonneg (I := I) (K := ℝ) zero_le_one)
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    exact (h a (Finset.mem_insert_self a t)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end RenameAndMulReal
end MvPolynomial

/-- **Finite Products of Matroid Basis-Generating Polynomials are Lorentzian**: for any finite
family of matroids $(M_j)_{j \in s}$ on a finite ambient set $I$, the product
$\prod_{j \in s} g_{M_j}(x) \in \mathbb{R}[x_i : i \in I]$ is Lorentzian of degree
$\sum_{j \in s} r(M_j)$, and consequently its factorial normalization
$N(\prod_{j \in s} g_{M_j})$ is also Lorentzian of the same degree. -/
theorem Matroid.isLorentzian_finset_prod_basisGenPoly {ι I : Type*} [Fintype I] (s : Finset ι)
    (M : ι → Matroid I) :
    (∏ j ∈ s, (M j).basisGenPoly ℝ).IsLorentzian (∑ j ∈ s, (M j).rank) :=
  MvPolynomial.isLorentzian_finset_prod s (fun j ↦ (M j).basisGenPoly ℝ) (fun j ↦ (M j).rank)
    fun j _ ↦ Matroid.isLorentzian_basisGenPoly (M j)
