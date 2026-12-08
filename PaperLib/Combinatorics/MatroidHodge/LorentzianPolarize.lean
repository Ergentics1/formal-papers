module

public import PaperLib.Combinatorics.MatroidHodge.LorentzianLogConcave

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Nat
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Closedness, Linear Substitutions, and Polarization of Lorentzian Polynomials

Develops the first half of the Brändén–Huh operator theory for Lorentzian polynomials, serving as
the foundation for `PaperLib.Combinatorics.MatroidHodge.LorentzianSymbol`:
1. **Coordinatewise degree bounds and finite multi-index boxes**
   (`MvPolynomial.finsuppOfFun`, `MvPolynomial.finsuppIic`, `MvPolynomial.HasDegBound`).
2. **Degree-$2$ Hessian criterion over $\mathbb{R}$**
   (`MvPolynomial.isLorentzian_two_iff_hasLorentzianSignature`): a degree-$2$ homogeneous real
   polynomial with nonnegative coefficients is Lorentzian if and only if its scalar Hessian has
   Lorentzian signature (automatically enforcing $\mathrm{M}$-convexity of the support).
3. **Closedness of the fixed-degree Lorentzian cone**
   (`MvPolynomial.isLorentzian_of_tendsto_coeff`): the set of degree-$d$ Lorentzian polynomials in
   $\mathbb{R}[x_i : i \in I]$ is closed under coefficientwise limits along any nontrivial filter.
4. **Nonnegative linear substitutions**
   (`MvPolynomial.substLinear`, `MvPolynomial.IsLorentzian.substLinear`): substituting nonnegative
   linear forms $x_i \mapsto \sum_j A_{ij} y_j$ preserves Lorentzianity of degree $d$.
5. **Polarization $\Pi_\kappa$**
   (`MvPolynomial.PolarizeIdx`, `MvPolynomial.polarize`, `MvPolynomial.IsLorentzian.polarize`):
   polarization maps $\kappa$-bounded Lorentzian polynomials of degree $d$ to multiaffine
   Lorentzian polynomials of degree $d$ and is right-invertible under fiber projection
   `Sigma.fst`.

## Main declarations

- `MvPolynomial.finsuppOfFun`, `MvPolynomial.finsuppIic`, `MvPolynomial.HasDegBound`.
- `MvPolynomial.isLorentzian_two_iff_hasLorentzianSignature`,
  `MvPolynomial.isLorentzian_of_tendsto_coeff`.
- `MvPolynomial.substLinear`, `MvPolynomial.substLinear_def`, `MvPolynomial.substLinear_X`,
  `MvPolynomial.eval_substLinear`, `MvPolynomial.IsHomogeneous.substLinear`,
  `MvPolynomial.IsLorentzian.substLinear`.
- `MvPolynomial.PolarizeIdx`, `MvPolynomial.polarize`, `MvPolynomial.coeff_polarize`,
  `MvPolynomial.hasDegBound_one_polarize`, `MvPolynomial.IsHomogeneous.polarize`,
  `MvPolynomial.rename_sigmaFst_polarize`, `MvPolynomial.IsLorentzian.polarize`.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix

namespace MvPolynomial

/-! ### 1. Finite Multi-Index Boxes and Coordinatewise Degree Bounds -/

section FinsuppBoxAndDegBound

/-- Convert a function $\kappa : I \to \mathbb{N}$ on a finite index set $I$ into a finitely
supported multi-index in $I \to_0 \mathbb{N}$. -/
noncomputable def finsuppOfFun {I : Type*} [Fintype I] (κ : I → ℕ) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm κ

/-- Definitional unfolding of `MvPolynomial.finsuppOfFun`. -/
lemma finsuppOfFun_def {I : Type*} [Fintype I] (κ : I → ℕ) :
    finsuppOfFun κ = Finsupp.equivFunOnFinite.symm κ := rfl

/-- Coordinate evaluation of `MvPolynomial.finsuppOfFun`. -/
@[simp, grind =]
theorem finsuppOfFun_apply {I : Type*} [Fintype I] (κ : I → ℕ) (i : I) :
    finsuppOfFun κ i = κ i := rfl

/-- The finite box $\{m : I \to_0 \mathbb{N} \mid \forall i,\, m_i \le \kappa_i\}$ of multi-indices
bounded coordinatewise by $\kappa : I \to \mathbb{N}$. -/
noncomputable def finsuppIic {I : Type*} [Fintype I] (κ : I → ℕ) : Finset (I →₀ ℕ) := by
  classical
  exact (Fintype.piFinset fun i : I ↦ Finset.Iic (κ i)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

/-- Membership in `MvPolynomial.finsuppIic` is coordinatewise dominance $m \le \kappa$. -/
@[simp, grind =]
theorem mem_finsuppIic {I : Type*} [Fintype I] {κ : I → ℕ} {m : I →₀ ℕ} :
    m ∈ finsuppIic κ ↔ (m : I → ℕ) ≤ κ := by
  classical
  simp only [finsuppIic, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Iic,
    Function.Embedding.coeFn_mk, Pi.le_def]
  exact ⟨fun ⟨g, hg, hgm⟩ i ↦ by subst hgm; exact hg i,
    fun hm ↦ ⟨m, hm, Finsupp.equivFunOnFinite.symm_apply_apply m⟩⟩

/-- A multivariate polynomial $f \in R[x_i : i \in I]$ has coordinatewise degree bound
$\kappa : I \to \mathbb{N}$ if every exponent $m \in \mathrm{supp}(f)$ satisfies $m \le \kappa$. -/
def HasDegBound {I R : Type*} [CommSemiring R] (κ : I → ℕ) (f : MvPolynomial I R) : Prop :=
  ∀ m ∈ f.support, (m : I → ℕ) ≤ κ

/-- Definitional unfolding of `MvPolynomial.HasDegBound`. -/
lemma hasDegBound_def {I R : Type*} [CommSemiring R] (κ : I → ℕ) (f : MvPolynomial I R) :
    HasDegBound κ f = (∀ m ∈ f.support, (m : I → ℕ) ≤ κ) := rfl

/-- Characterization of `MvPolynomial.HasDegBound`. -/
@[simp, grind =]
lemma hasDegBound_iff {I R : Type*} [CommSemiring R] {κ : I → ℕ} {f : MvPolynomial I R} :
    HasDegBound κ f ↔ ∀ m ∈ f.support, (m : I → ℕ) ≤ κ := Iff.rfl

/-- The zero polynomial satisfies every coordinatewise degree bound. -/
theorem hasDegBound_zero {I R : Type*} [CommSemiring R] (κ : I → ℕ) :
    HasDegBound κ (0 : MvPolynomial I R) := by
  simp [hasDegBound_iff]

/-- Coordinatewise degree bounds are closed under addition. -/
theorem HasDegBound.add {I R : Type*} [CommSemiring R] {κ : I → ℕ} {f g : MvPolynomial I R}
    (hf : HasDegBound κ f) (hg : HasDegBound κ g) : HasDegBound κ (f + g) := by
  classical
  rw [hasDegBound_iff] at hf hg ⊢
  exact fun m hm ↦ (Finset.mem_union.mp (support_add hm)).elim (hf m) (hg m)

/-- Coordinatewise degree bounds are closed under scalar multiplication. -/
theorem HasDegBound.smul {I R M : Type*} [CommSemiring R] [SMulZeroClass M R] {κ : I → ℕ}
    (c : M) {f : MvPolynomial I R} (hf : HasDegBound κ f) : HasDegBound κ (c • f) := by
  rw [hasDegBound_iff] at hf ⊢
  exact fun m hm ↦ hf m (support_smul hm)

/-- Characterization of `HasDegBound` for a single monomial. -/
theorem hasDegBound_monomial {I R : Type*} [CommSemiring R] {κ : I → ℕ} {m : I →₀ ℕ} {a : R}
    (hm : a ≠ 0 → (m : I → ℕ) ≤ κ) : HasDegBound κ (monomial m a) := by
  classical
  rw [hasDegBound_iff]
  intro n hn
  rw [support_monomial] at hn
  split_ifs at hn with ha
  · exact False.elim (Finset.notMem_empty n hn)
  · rw [Finset.mem_singleton.mp hn]; exact hm ha

/-- Partial differentiation lowers the $i$-th coordinate degree bound to $\kappa_i - 1$. -/
theorem HasDegBound.pderiv_update {I R : Type*} [CommSemiring R] [DecidableEq I] {κ : I → ℕ}
    {f : MvPolynomial I R} (hf : HasDegBound κ f) (i : I) :
    HasDegBound (Function.update κ i (κ i - 1)) (MvPolynomial.pderiv i f) := by
  rw [hasDegBound_iff] at hf ⊢
  intro m hm j
  rw [mem_support_iff, coeff_pderiv] at hm
  have hmem : m + Finsupp.single i 1 ∈ f.support :=
    mem_support_iff.mpr fun h0 ↦ hm (by rw [h0, zero_mul])
  have hle : (m + Finsupp.single i 1 : I →₀ ℕ) j ≤ κ j := hf _ hmem j
  rw [Finsupp.add_apply] at hle
  by_cases hji : j = i
  · subst hji; rw [Finsupp.single_eq_same] at hle; rw [Function.update_self]
    exact Nat.le_sub_one_of_lt hle
  · rw [Finsupp.single_eq_of_ne hji, add_zero] at hle
    rw [Function.update_of_ne hji]; exact hle

/-- Partial differentiation preserves any coordinatewise degree bound $\kappa$. -/
theorem HasDegBound.pderiv {I R : Type*} [CommSemiring R] {κ : I → ℕ} {f : MvPolynomial I R}
    (hf : HasDegBound κ f) (i : I) : HasDegBound κ (MvPolynomial.pderiv i f) := by
  classical
  rw [hasDegBound_iff]
  intro m hm j
  have hle := (hasDegBound_iff.mp (hf.pderiv_update i)) m hm j
  by_cases hji : j = i
  · subst hji; rw [Function.update_self] at hle; exact hle.trans (Nat.sub_le _ _)
  · rwa [Function.update_of_ne hji] at hle

/-- Iterated partial differentiation preserves any coordinatewise degree bound $\kappa$. -/
theorem HasDegBound.iterPDeriv {I R : Type*} [CommSemiring R] {κ : I → ℕ} {f : MvPolynomial I R}
    (hf : HasDegBound κ f) (α : I →₀ ℕ) : HasDegBound κ (MvPolynomial.iterPDeriv α f) := by
  classical
  rw [hasDegBound_iff] at hf ⊢
  intro m hm j
  rw [mem_support_iff] at hm
  conv_lhs at hm => rw [f.as_sum, map_sum, coeff_sum]
  obtain ⟨n, hn, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [iterPDeriv_monomial, coeff_monomial] at hne
  split_ifs at hne with hsub
  · rw [← hsub, Finsupp.tsub_apply]; exact (Nat.sub_le _ _).trans (hf n hn j)
  · exact False.elim (hne rfl)

end FinsuppBoxAndDegBound

/-! ### 2. Degree-2 Hessian Criterion and Closedness under Coefficientwise Limits -/

section DegTwoAndClosedness

private lemma deg_two_decomp {I : Type*} {m : I →₀ ℕ} (hm : m.degree = 2) {i : I} (hi : 0 < m i) :
    ∃ u : I, m = Finsupp.single i 1 + Finsupp.single u 1 := by
  classical
  have hle_i : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr hi
  have hsub : (m - Finsupp.single i 1).degree = 1 := by
    have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle_i)
    rw [map_add, Finsupp.degree_single, hm] at h; omega
  obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr
    (show m - Finsupp.single i 1 ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hsub; omega)
  have hge : Finsupp.single u 1 ≤ m - Finsupp.single i 1 :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu))
  have hd := congr_arg Finsupp.degree (tsub_add_cancel_of_le hge)
  rw [map_add, Finsupp.degree_single, hsub] at hd
  have h0 :=
    (Finsupp.degree_eq_zero_iff (m - Finsupp.single i 1 - Finsupp.single u 1)).mp (by omega)
  exact ⟨u, by rw [← (by simpa [h0] using (tsub_add_cancel_of_le hge).symm :
    m - Finsupp.single i 1 = Finsupp.single u 1), add_comm, tsub_add_cancel_of_le hle_i]⟩

private lemma quadForm_add_smul_symm {I : Type*} [Fintype I] [DecidableEq I] {H : Matrix I I ℝ}
    (hH : H.IsSymm) (x y : I → ℝ) (t : ℝ) :
    H.toQuadraticForm' (x + t • y) =
      H.toQuadraticForm' x + 2 * t * (x ⬝ᵥ (H *ᵥ y)) + t ^ 2 * H.toQuadraticForm' y := by
  have hxy : y ⬝ᵥ (H *ᵥ x) = x ⬝ᵥ (H *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      rw [hH.apply q p]; ring
  simp only [Matrix.toQuadraticForm'_apply, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hxy]
  ring

/-- **Brändén–Huh Degree-$2$ Hessian Characterization over $\mathbb{R}$**: a multivariate polynomial
$f \in \mathbb{R}[x_i : i \in I]$ on a finite index set $I$ is Lorentzian of degree $2$ if and only
if $f$ is homogeneous of degree $2$, has nonnegative coefficients, and its scalar Hessian has
Lorentzian signature (which automatically forces $\mathrm{supp}(f)$ to be $\mathrm{M}$-convex). -/
theorem isLorentzian_two_iff_hasLorentzianSignature {I : Type*} [Fintype I]
    {f : MvPolynomial I ℝ} :
    f.IsLorentzian 2 ↔
      f.IsHomogeneous 2 ∧ (∀ m : I →₀ ℕ, 0 ≤ f.coeff m) ∧
        (scalarHessian f).HasLorentzianSignature := by
  classical
  rw [isLorentzian_two_iff]
  refine ⟨fun ⟨hh, hnn, hH, _⟩ ↦ ⟨hh, hnn, hH⟩, fun ⟨hh, hnn, hH⟩ ↦ ⟨hh, hnn, hH, ?_⟩⟩
  let H : Matrix I I ℝ := scalarHessian f
  have hH_symm : H.IsSymm := scalarHessian_isSymm f
  have hH_entry : ∀ p q : I, H p q = f.coeff (Finsupp.single p 1 + Finsupp.single q 1) *
      (((Finsupp.single p 1 : I →₀ ℕ) q : ℝ) + 1) := fun p q ↦ by
    change scalarHessian f p q = _
    rw [scalarHessian_apply, constantCoeff_eq, coeff_pderiv, coeff_pderiv, zero_add,
      Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one]
  have hH_nn : ∀ p q : I, 0 ≤ H p q := fun p q ↦
    hH_entry p q ▸ mul_nonneg (hnn _) (by positivity)
  have hH_pos : ∀ p q : I, 0 < H p q ↔ Finsupp.single p 1 + Finsupp.single q 1 ∈ f.support :=
    fun p q ↦ by
      rw [hH_entry, mem_support_iff, mul_pos_iff_of_pos_right (by positivity)]
      exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (hnn _) (Ne.symm h)⟩
  obtain ⟨φ, hφ⟩ := QuadraticForm.hasLorentzianBound_iff_exists_ker.mp
    (QuadraticForm.hasLorentzianBound_iff.mpr (Matrix.hasLorentzianSignature_iff.mp hH))
  have hsingle_dot : ∀ p q : I, (Pi.single p (1 : ℝ)) ⬝ᵥ (H *ᵥ Pi.single q 1) = H p q := by
    intro p q; simp [dotProduct, Matrix.mulVec_single, Pi.single_apply]
  have hsingle_quad : ∀ p : I, H.toQuadraticForm' (Pi.single p 1) = H p p := fun p ↦ by
    rw [Matrix.toQuadraticForm'_apply]; exact hsingle_dot p p
  rw [isMConvex_iff]
  intro a ha b hb i hbi
  have hda : a.degree = 2 := by
    rw [Finsupp.degree_apply]; exact (hh.degree_eq_sum_deg_support (Finset.mem_coe.mp ha)).symm
  have hdb : b.degree = 2 := by
    rw [Finsupp.degree_apply]; exact (hh.degree_eq_sum_deg_support (Finset.mem_coe.mp hb)).symm
  obtain ⟨u, rfl⟩ := deg_two_decomp hda (by omega : 0 < a i)
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr
    (show b ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hdb; omega)
  obtain ⟨k, rfl⟩ := deg_two_decomp hdb (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
  have hHjk : 0 < H j k := (hH_pos j k).mpr (Finset.mem_coe.mp hb)
  have hHiu : 0 < H i u := (hH_pos i u).mpr (Finset.mem_coe.mp ha)
  let v : I → ℝ := Pi.single j 1 + Pi.single k 1
  have hQv : 0 < H.toQuadraticForm' v := by
    have hv_eq : H.toQuadraticForm' (Pi.single j 1 + (1 : ℝ) • Pi.single k 1) =
        H j j + 2 * H j k + H k k := by
      rw [quadForm_add_smul_symm hH_symm, hsingle_quad, hsingle_quad, hsingle_dot]; ring
    rw [one_smul] at hv_eq; change 0 < H.toQuadraticForm' (Pi.single j 1 + Pi.single k 1)
    rw [hv_eq]; linarith [hH_nn j j, hH_nn k k]
  have hφv : φ v ≠ 0 := fun hv0 ↦ hQv.not_ge (hφ v hv0)
  have hblock : ∀ u₀ : I, H u₀ j = 0 → H u₀ k = 0 → H u₀ u₀ = 0 ∧ φ (Pi.single u₀ 1) = 0 := by
    intro u₀ huj0 huk0
    let x : I → ℝ := Pi.single u₀ 1
    have hxv : x ⬝ᵥ (H *ᵥ v) = 0 := by
      simp only [x, v, Matrix.mulVec_add, dotProduct_add, hsingle_dot, huj0, huk0, add_zero]
    let c : ℝ := -φ x / φ v
    have hker : x + c • v ∈ LinearMap.ker φ := by
      simp only [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, c]; field_simp; ring
    have hle := hφ _ hker
    rw [quadForm_add_smul_symm hH_symm, hxv, mul_zero, add_zero, hsingle_quad] at hle
    have hc0 : c ^ 2 = 0 := le_antisymm
      (nonpos_of_mul_nonpos_left (by linarith [hH_nn u₀ u₀]) hQv) (sq_nonneg c)
    have hcx : φ x = 0 := by
      have hc_eq : c = 0 := sq_eq_zero_iff.mp hc0
      dsimp only [c] at hc_eq
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp hc_eq).resolve_right hφv)
    exact ⟨le_antisymm (by nlinarith) (hH_nn u₀ u₀), hcx⟩
  by_cases hui : u = i
  · subst hui
    by_cases hji : j = u
    · subst hji; have hki : k ≠ j := by rintro rfl; simp at hbi
      exact ⟨k, by simp [Finsupp.single_eq_of_ne hki], by simpa [add_tsub_cancel_right] using hb⟩
    · by_cases hki : k = u
      · subst hki
        exact ⟨j, by simp [Finsupp.single_eq_of_ne hji],
          by simpa [add_tsub_cancel_right, add_comm] using hb⟩
      · by_cases hij_m : Finsupp.single u 1 + Finsupp.single j 1 ∈ f.support
        · exact ⟨j, by simp [Finsupp.single_eq_of_ne hji],
            by simpa [add_tsub_cancel_right] using Finset.mem_coe.mpr hij_m⟩
        · by_cases hik_m : Finsupp.single u 1 + Finsupp.single k 1 ∈ f.support
          · exact ⟨k, by simp [Finsupp.single_eq_of_ne hki],
              by simpa [add_tsub_cancel_right] using Finset.mem_coe.mpr hik_m⟩
          · exfalso
            have h0 := (hblock u
              (le_antisymm (not_lt.mp (mt (hH_pos u j).mp hij_m)) (hH_nn u j))
              (le_antisymm (not_lt.mp (mt (hH_pos u k).mp hik_m)) (hH_nn u k))).1
            linarith
  · have hbi0 : (Finsupp.single j 1 + Finsupp.single k 1 : I →₀ ℕ) i = 0 := by
      have : (Finsupp.single i 1 + Finsupp.single u 1 : I →₀ ℕ) i = 1 := by
        simp [Finsupp.single_eq_of_ne (Ne.symm hui)]
      omega
    have hji : j ≠ i := fun h ↦ by subst h; simp at hbi0
    have hki : k ≠ i := fun h ↦ by subst h; simp at hbi0
    by_cases huj : u = j
    · subst huj
      refine ⟨k, ?_, by simpa [add_comm (Finsupp.single i 1), add_tsub_cancel_right] using hb⟩
      by_cases hku : k = u
      · subst hku; simp [Finsupp.single_eq_of_ne hki]
      · simp [Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hku]
    · by_cases huk : u = k
      · subst huk
        refine ⟨j, by simp [Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne (Ne.symm huj)], ?_⟩
        convert hb using 1; rw [add_comm (Finsupp.single i 1), add_tsub_cancel_right, add_comm]
      · by_cases huj_m : Finsupp.single u 1 + Finsupp.single j 1 ∈ f.support
        · exact ⟨j, by simp [Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne (Ne.symm huj)],
            by simpa [add_comm (Finsupp.single i 1), add_tsub_cancel_right] using
              Finset.mem_coe.mpr huj_m⟩
        · by_cases huk_m : Finsupp.single u 1 + Finsupp.single k 1 ∈ f.support
          · exact ⟨k, by simp [Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne (Ne.symm huk)],
              by simpa [add_comm (Finsupp.single i 1), add_tsub_cancel_right] using
                Finset.mem_coe.mpr huk_m⟩
          · exfalso
            have huj0 : H u j = 0 :=
              le_antisymm (not_lt.mp (mt (hH_pos u j).mp huj_m)) (hH_nn u j)
            have huk0 : H u k = 0 :=
              le_antisymm (not_lt.mp (mt (hH_pos u k).mp huk_m)) (hH_nn u k)
            obtain ⟨huu0, hφu0⟩ := hblock u huj0 huk0
            let y : I → ℝ := Pi.single i 1 + (-φ (Pi.single i 1) / φ v) • v
            have hφy : φ y = 0 := by
              simp only [y, map_add, map_smul, smul_eq_mul]; field_simp; ring
            have huy : (Pi.single u (1 : ℝ)) ⬝ᵥ (H *ᵥ y) = H u i := by
              simp only [y, v, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
                dotProduct_smul, smul_eq_mul, hsingle_dot, huj0, huk0, add_zero, mul_zero]
            have hHui : 0 < H u i := hH_symm.apply u i ▸ hHiu
            let t : ℝ := H u i / (|H.toQuadraticForm' y| + 1)
            have ht_pos : 0 < t := div_pos hHui (by positivity)
            have hker : Pi.single u 1 + t • y ∈ LinearMap.ker φ := by
              simp [LinearMap.mem_ker, hφu0, hφy]
            have hle := hφ _ hker
            rw [quadForm_add_smul_symm hH_symm, hsingle_quad, huu0, zero_add, huy] at hle
            have hdiv : 2 * H u i + t * H.toQuadraticForm' y ≤ 0 :=
              nonpos_of_mul_nonpos_right (by linarith) ht_pos
            have hlt : t * |H.toQuadraticForm' y| < H u i := by
              dsimp only [t]
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
              nlinarith [abs_nonneg (H.toQuadraticForm' y)]
            linarith [neg_abs_le (H.toQuadraticForm' y),
              mul_le_mul_of_nonneg_left (neg_abs_le (H.toQuadraticForm' y)) ht_pos.le,
              (show -(t * |H.toQuadraticForm' y|) = t * -|H.toQuadraticForm' y| by ring)]

private lemma coeff_iterPDeriv_eq {I R : Type*} [CommSemiring R] (α : I →₀ ℕ)
    (g : MvPolynomial I R) (m : I →₀ ℕ) :
    (MvPolynomial.iterPDeriv α g).coeff m =
      g.coeff (m + α) * (α.prod fun i k ↦ ((m i + k).descFactorial k : R)) := by
  classical
  conv_lhs => rw [g.as_sum, map_sum, coeff_sum]
  simp_rw [iterPDeriv_monomial, coeff_monomial]
  have hvanish : ∀ n : I →₀ ℕ, n ≠ m + α →
      (if n - α = m then g.coeff n * (α.prod fun i k ↦ ((n i).descFactorial k : R)) else 0) = 0 :=
    fun n hne ↦ by
      split_ifs with hsub
      · have hnotle : ¬ α ≤ n := fun hle ↦
          hne ((tsub_add_cancel_of_le hle).symm.trans (by rw [hsub]))
        have hex : ∃ i, n i < α i := by
          by_contra hall; push Not at hall; exact hnotle hall
        obtain ⟨i, hlt⟩ := hex
        have hi : i ∈ α.support := Finsupp.mem_support_iff.mpr (by omega)
        have h0 : (α.prod fun j k ↦ ((n j).descFactorial k : R)) = 0 := by
          rw [Finsupp.prod]
          exact Finset.prod_eq_zero hi (by simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt])
        rw [h0, mul_zero]
      · rfl
  have hprod_eq : (α.prod fun i k ↦ (((m + α) i).descFactorial k : R)) =
      α.prod fun i k ↦ ((m i + k).descFactorial k : R) :=
    Finsupp.prod_congr fun i _ ↦ by simp
  by_cases hmα : m + α ∈ g.support
  · rw [Finset.sum_eq_single (m + α) (fun n _ hn ↦ hvanish n hn) (fun h ↦ absurd hmα h),
      add_tsub_cancel_right]
    simp only [ite_true]; rw [hprod_eq]
  · rw [notMem_support_iff.mp hmα, zero_mul]
    exact Finset.sum_eq_zero fun n hn ↦ hvanish n fun h ↦ hmα (h ▸ hn)

private lemma eval_eq_sum_finsuppIic_of_isHomogeneous {I : Type*} [Fintype I] {r : ℕ}
    {g : MvPolynomial I ℝ} (hg : g.IsHomogeneous r) (z : I → ℝ) :
    eval z g = ∑ m ∈ finsuppIic (fun _ : I ↦ r), g.coeff m * (m.prod fun i k ↦ z i ^ k) := by
  rw [eval_eq]
  refine Finset.sum_subset (fun m hm ↦ mem_finsuppIic.mpr fun i ↦ ?_)
    fun m _ hm ↦ by rw [notMem_support_iff.mp hm, zero_mul]
  have hdeg : m.degree = r := by
    rw [Finsupp.degree_apply]; exact (hg.degree_eq_sum_deg_support hm).symm
  rw [← hdeg, Finsupp.degree_apply]
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

private lemma tendsto_sum_finset_real {ι α : Type*} {l : Filter ι} (s : Finset α)
    {g : α → ι → ℝ} {c : α → ℝ}
    (h : ∀ m ∈ s, Filter.Tendsto (g m) l (nhds (c m))) :
    Filter.Tendsto (fun n ↦ ∑ m ∈ s, g m n) l (nhds (∑ m ∈ s, c m)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun m hm ↦ h m (Finset.mem_insert_of_mem hm))

/-- **Closedness of the Fixed-Degree Lorentzian Cone under Coefficientwise Limits**: if a family
$(F_n)$ in $\mathbb{R}[x_i : i \in I]$ ($I$ finite) is eventually Lorentzian of degree $d$ along a
nontrivial filter $l$ and $[x^m]\, F_n \to [x^m]\, f$ for every multi-index $m$, then $f$ is
Lorentzian of degree $d$. -/
theorem isLorentzian_of_tendsto_coeff {ι I : Type*} [Fintype I] {l : Filter ι} [l.NeBot]
    {d : ℕ} {F : ι → MvPolynomial I ℝ} {f : MvPolynomial I ℝ}
    (hF : ∀ᶠ n in l, (F n).IsLorentzian d)
    (hlim : ∀ m : I →₀ ℕ, Filter.Tendsto (fun n ↦ (F n).coeff m) l (nhds (f.coeff m))) :
    f.IsLorentzian d := by
  have hf_hom : f.IsHomogeneous d := fun m hm ↦ by
    by_contra hdeg
    have hd : m.degree ≠ d := fun h ↦ by
      rw [Finsupp.degree_eq_weight_one] at h
      exact hdeg h
    have hev : (fun n ↦ (F n).coeff m) =ᶠ[l] fun _ ↦ 0 :=
      hF.mono fun n hn ↦ hn.isHomogeneous.coeff_eq_zero hd
    exact hm (tendsto_nhds_unique (hlim m) (tendsto_const_nhds.congr' hev.symm))
  have hf_nn : ∀ m : I →₀ ℕ, 0 ≤ f.coeff m := fun m ↦
    ge_of_tendsto (hlim m) (hF.mono fun n hn ↦ hn.coeff_nonneg m)
  refine (isLorentzian_iff_isStronglyLogConcave hf_hom).mpr
    (isStronglyLogConcave_iff.mpr ⟨hf_nn, fun α ↦ ?_⟩)
  by_cases hα0 : MvPolynomial.iterPDeriv α f = 0
  · exact Or.inl hα0
  · refine Or.inr ⟨convex_pi fun _ _ ↦ convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    let r : ℕ := d - α.sum fun _ k ↦ k
    have hcoeff_lim : ∀ m : I →₀ ℕ, Filter.Tendsto
        (fun n ↦ (MvPolynomial.iterPDeriv α (F n)).coeff m) l
        (nhds ((MvPolynomial.iterPDeriv α f).coeff m)) := fun m ↦ by
      simp_rw [coeff_iterPDeriv_eq]
      exact (hlim (m + α)).mul_const _
    have heval_lim : ∀ z : I → ℝ, Filter.Tendsto
        (fun n ↦ eval z (MvPolynomial.iterPDeriv α (F n))) l
        (nhds (eval z (MvPolynomial.iterPDeriv α f))) := fun z ↦ by
      have hsum : Filter.Tendsto
          (fun n ↦ ∑ m ∈ finsuppIic (fun _ : I ↦ r),
            (MvPolynomial.iterPDeriv α (F n)).coeff m * (m.prod fun i k ↦ z i ^ k)) l
          (nhds (∑ m ∈ finsuppIic (fun _ : I ↦ r),
            (MvPolynomial.iterPDeriv α f).coeff m * (m.prod fun i k ↦ z i ^ k))) :=
        tendsto_sum_finset_real _ fun m _ ↦ (hcoeff_lim m).mul_const _
      rw [← eval_eq_sum_finsuppIic_of_isHomogeneous (hf_hom.iterPDeriv α) z] at hsum
      exact hsum.congr' (hF.mono fun n hn ↦
        (eval_eq_sum_finsuppIic_of_isHomogeneous (hn.isHomogeneous.iterPDeriv α) z).symm)
    have hfα_nn : ∀ m, 0 ≤ (MvPolynomial.iterPDeriv α f).coeff m := fun m ↦ by
      rw [coeff_iterPDeriv_eq]
      exact mul_nonneg (hf_nn _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
    have hlog_lim : ∀ z ∈ Set.pi Set.univ (fun _ : I ↦ Set.Ioi (0 : ℝ)), Filter.Tendsto
        (fun n ↦ Real.log (eval z (MvPolynomial.iterPDeriv α (F n)))) l
        (nhds (Real.log (eval z (MvPolynomial.iterPDeriv α f)))) := fun z hz ↦ by
      have hp := eval_pos_of_ne_zero hfα_nn hα0 fun i ↦ hz i (Set.mem_univ i)
      exact (Real.continuousAt_log hp.ne').tendsto.comp (heval_lim z)
    obtain ⟨m₀, hm₀⟩ := support_nonempty.mpr hα0
    have hev_ne : ∀ᶠ n in l, MvPolynomial.iterPDeriv α (F n) ≠ 0 :=
      ((hcoeff_lim m₀).eventually_ne (mem_support_iff.mp hm₀)).mono fun n hn h0 ↦
        hn (by simp [h0])
    have hconv : Convex ℝ (Set.pi Set.univ fun _ : I ↦ Set.Ioi (0 : ℝ)) :=
      convex_pi fun _ _ ↦ convex_Ioi 0
    have hmid_mem := hconv hx hy ha hb hab
    exact le_of_tendsto_of_tendsto
      (((hlog_lim x hx).const_mul a).add ((hlog_lim y hy).const_mul b))
      (hlog_lim (a • x + b • y) hmid_mem)
      ((hF.and hev_ne).mono fun n ⟨hn_lor, hn_ne⟩ ↦ by
        have hc :=
          ((isStronglyLogConcave_iff.mp hn_lor.isStronglyLogConcave).2 α).resolve_left hn_ne
        simpa only [smul_eq_mul] using hc.2 hx hy ha hb hab)

end DegTwoAndClosedness

/-! ### 3. Nonnegative Linear Substitutions -/

section SubstLinear

/-- Linear variable substitution $X_i \mapsto \sum_{j \in J} A_{ij} X_j$ as an $R$-algebra
homomorphism $R[x_i : i \in I] \to_{\mathrm{Alg}} R[y_j : j \in J]$. -/
noncomputable def substLinear {I J R : Type*} [CommSemiring R] [Fintype J] (A : I → J → R) :
    MvPolynomial I R →ₐ[R] MvPolynomial J R :=
  aeval fun i ↦ ∑ j : J, C (A i j) * X j

/-- Definitional unfolding of `MvPolynomial.substLinear`. -/
lemma substLinear_def {I J R : Type*} [CommSemiring R] [Fintype J] (A : I → J → R) :
    substLinear A = aeval fun i ↦ ∑ j : J, C (A i j) * X j := rfl

/-- Evaluation of `MvPolynomial.substLinear` on a coordinate generator $X_i$. -/
@[simp, grind =]
theorem substLinear_X {I J R : Type*} [CommSemiring R] [Fintype J] (A : I → J → R) (i : I) :
    substLinear A (X i) = ∑ j : J, C (A i j) * X j :=
  aeval_X _ i

/-- Pointwise polynomial evaluation after `MvPolynomial.substLinear`. -/
@[simp, grind =]
theorem eval_substLinear {I J R : Type*} [CommSemiring R] [Fintype J] (A : I → J → R)
    (f : MvPolynomial I R) (y : J → R) :
    eval y (substLinear A f) = eval (fun i ↦ ∑ j : J, A i j * y j) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [substLinear_def]
  | add _ _ hp hq => simp [map_add, hp, hq]
  | mul_X _ i hp => simp [map_mul, hp]

/-- Linear variable substitutions preserve homogeneity of every degree $d$. -/
theorem IsHomogeneous.substLinear {I J R : Type*} [CommSemiring R] [Fintype J] (A : I → J → R)
    {d : ℕ} {f : MvPolynomial I R} (hf : f.IsHomogeneous d) :
    (MvPolynomial.substLinear A f).IsHomogeneous d := by
  rw [substLinear_def]
  simpa [one_mul] using
    hf.aeval _ fun i ↦ IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X (A i j) j

private lemma substLinear_eq_rename_scaleVars_blowUpVars {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (f : MvPolynomial I ℝ) :
    MvPolynomial.substLinear A f =
      MvPolynomial.rename (Prod.snd : I × J → J)
        (MvPolynomial.scaleVars (fun p : I × J ↦ A p.1 p.2)
          (MvPolynomial.blowUpVars (Prod.fst : I × J → I) f)) := by
  classical
  have h : MvPolynomial.substLinear A =
      (MvPolynomial.rename (Prod.snd : I × J → J)).comp
        ((MvPolynomial.scaleVars fun p : I × J ↦ A p.1 p.2).comp
          (MvPolynomial.blowUpVars (Prod.fst : I × J → I))) := by
    refine algHom_ext fun i ↦ ?_
    simp only [AlgHom.coe_comp, Function.comp_apply, substLinear_X, blowUpVars_X, map_sum,
      scaleVars_X, map_mul, rename_C, rename_X]
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    symm
    exact (Finset.sum_eq_single i (fun x _ hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx)
      (fun h ↦ absurd (Finset.mem_univ i) h)).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  exact DFunLike.congr_fun h f

/-- **Brändén–Huh Nonnegative Linear Substitution Theorem**: if $A : I \to J \to \mathbb{R}$ has
nonnegative entries ($A_{ij} \ge 0$) and $f \in \mathbb{R}[x_i : i \in I]$ is Lorentzian of degree
$d$, then `substLinear A f` is Lorentzian of degree $d$. -/
theorem IsLorentzian.substLinear {I J : Type*} [Fintype I] [Fintype J] {A : I → J → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {d : ℕ} {f : MvPolynomial I ℝ} (hf : f.IsLorentzian d) :
    (MvPolynomial.substLinear A f).IsLorentzian d := by
  have h1 := hf.blowUpVars (Prod.fst : I × J → I)
  have h2 := h1.scaleVars (fun p ↦ hA p.1 p.2)
  have h3 := h2.rename (Prod.snd : I × J → J)
  rw [← substLinear_eq_rename_scaleVars_blowUpVars] at h3
  exact h3

end SubstLinear

/-! ### 4. Polarization $\Pi_\kappa$ and Preservation of Lorentzianity -/

section Polarization

/-- Ambient polarized variable index type $\bigsqcup_{i \in I} \mathrm{Fin}(\kappa_i)$ associated
to a coordinate degree bound $\kappa : I \to \mathbb{N}$. -/
abbrev PolarizeIdx {I : Type*} (κ : I → ℕ) : Type _ := Σ i : I, Fin (κ i)

/-- Cardinality of the polarized index set `PolarizeIdx κ`. -/
theorem card_polarizeIdx {I : Type*} [Fintype I] (κ : I → ℕ) :
    Fintype.card (PolarizeIdx κ) = ∑ i : I, κ i := by
  simp [PolarizeIdx, Fintype.card_sigma]

/-- The Brändén–Huh polarization operator $\Pi_\kappa : K[x_i : i \in I] \to_K
K[x_{i, r} : (i, r) \in \mathrm{PolarizeIdx}(\kappa)]$, sending each monomial $x^\alpha$
($\alpha \le \kappa$) to
$\bigl(\prod_{i \in I} \binom{\kappa_i}{\alpha_i}\bigr)^{-1} \sum_{m \le \mathbf{1},\,
\pi_*(m) = \alpha} x^m$. -/
noncomputable def polarize {I K : Type*} [Field K] [Fintype I] (κ : I → ℕ) :
    MvPolynomial I K →ₗ[K] MvPolynomial (PolarizeIdx κ) K :=
  { toFun := fun f ↦
      ∑ m ∈ finsuppIic (fun _ : PolarizeIdx κ ↦ 1),
        monomial m (f.coeff (m.mapDomain Sigma.fst) /
          ∏ i : I, ((κ i).choose ((m.mapDomain Sigma.fst) i) : K))
    map_add' := fun f g ↦ by
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_div, map_add,
        Finset.sum_add_distrib]
    map_smul' := fun c f ↦ by
      simp only [coeff_smul, smul_eq_mul, mul_div_assoc, Finset.smul_sum, RingHom.id_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← smul_eq_mul, ← smul_monomial] }

/-- Definitional unfolding of `MvPolynomial.polarize`. -/
lemma polarize_def {I K : Type*} [Field K] [Fintype I] (κ : I → ℕ) (f : MvPolynomial I K) :
    polarize κ f = ∑ m ∈ finsuppIic (fun _ : PolarizeIdx κ ↦ 1),
      monomial m (f.coeff (m.mapDomain Sigma.fst) /
        ∏ i : I, ((κ i).choose ((m.mapDomain Sigma.fst) i) : K)) := rfl

/-- Coefficient extraction for `MvPolynomial.polarize`. -/
@[simp, grind =]
theorem coeff_polarize {I K : Type*} [Field K] [Fintype I] (κ : I → ℕ)
    (f : MvPolynomial I K) (m : PolarizeIdx κ →₀ ℕ) :
    (polarize κ f).coeff m =
      if (m : PolarizeIdx κ → ℕ) ≤ fun _ ↦ 1 then
        f.coeff (m.mapDomain Sigma.fst) /
          ∏ i : I, ((κ i).choose ((m.mapDomain Sigma.fst) i) : K)
      else 0 := by
  classical
  rw [polarize_def, coeff_sum]; simp_rw [coeff_monomial]
  by_cases hm : (m : PolarizeIdx κ → ℕ) ≤ fun _ ↦ 1
  · have hmem : m ∈ finsuppIic (fun _ : PolarizeIdx κ ↦ 1) := mem_finsuppIic.mpr hm
    rw [Finset.sum_eq_single m (fun b _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
      (fun h ↦ absurd hmem h)]
    simp [hm]
  · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ by
      subst h; exact False.elim (hm (mem_finsuppIic.mp hb))]
    simp [hm]

/-- Every polarized polynomial is multiaffine (has coordinatewise degree bound $1$). -/
theorem hasDegBound_one_polarize {I K : Type*} [Field K] [Fintype I] (κ : I → ℕ)
    (f : MvPolynomial I K) :
    HasDegBound (fun _ : PolarizeIdx κ ↦ 1) (polarize κ f) := by
  rw [hasDegBound_iff]
  intro m hm
  rw [mem_support_iff, coeff_polarize] at hm
  by_contra hnot
  simp [hnot] at hm

/-- Mapping a multi-index along any index map preserves total degree. -/
lemma degree_mapDomain_any {W I : Type*} (π : W → I) (m : W →₀ ℕ) :
    (m.mapDomain π).degree = m.degree := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [Finsupp.mapDomain_add, map_add, map_add, ih₁, ih₂]
  | single w k => rw [Finsupp.mapDomain_single, Finsupp.degree_single, Finsupp.degree_single]

/-- Polarization preserves homogeneity of every degree $d$. -/
theorem IsHomogeneous.polarize {I K : Type*} [Field K] [Fintype I] (κ : I → ℕ) {d : ℕ}
    {f : MvPolynomial I K} (hf : f.IsHomogeneous d) :
    (MvPolynomial.polarize κ f).IsHomogeneous d := by
  intro m hm
  rw [coeff_polarize] at hm
  split_ifs at hm with hle
  · have hfc : f.coeff (m.mapDomain Sigma.fst) ≠ 0 := fun h0 ↦ hm (by rw [h0, zero_div])
    have hf_deg := hf hfc
    have h1 : (Finsupp.weight (1 : PolarizeIdx κ → ℕ) m) = m.degree :=
      congrFun (congrArg DFunLike.coe
        (Finsupp.degree_eq_weight_one (σ := PolarizeIdx κ) (R := ℕ)).symm) m
    have h2 : (Finsupp.weight (1 : I → ℕ) (m.mapDomain Sigma.fst)) =
        (m.mapDomain Sigma.fst).degree :=
      congrFun (congrArg DFunLike.coe
        (Finsupp.degree_eq_weight_one (σ := I) (R := ℕ)).symm) (m.mapDomain Sigma.fst)
    change Finsupp.weight (1 : PolarizeIdx κ → ℕ) m = d
    change Finsupp.weight (1 : I → ℕ) (m.mapDomain Sigma.fst) = d at hf_deg
    rw [h1, ← degree_mapDomain_any Sigma.fst, ← h2]
    exact hf_deg
  · exact False.elim (hm rfl)

/-- Fiberwise coordinate formula for `Finsupp.mapDomain Sigma.fst`. -/
lemma mapDomain_sigmaFst_apply {I : Type*} {κ : I → ℕ}
    (m : PolarizeIdx κ →₀ ℕ) (i : I) :
    (m.mapDomain Sigma.fst) i = ∑ r : Fin (κ i), m ⟨i, r⟩ := by
  classical
  let emb : Fin (κ i) ↪ PolarizeIdx κ :=
    ⟨fun r ↦ ⟨i, r⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩
  let T : Finset (PolarizeIdx κ) := m.support ∪ Finset.univ.map emb
  have hsub : m.support ⊆ T := Finset.subset_union_left
  rw [Finsupp.mapDomain, Finsupp.sum_of_support_subset m hsub _ (fun _ _ ↦ Finsupp.single_zero _),
    Finset.sum_apply']
  have hfib : (∑ w ∈ T, (Finsupp.single w.1 (m w) : I →₀ ℕ) i) =
      ∑ w ∈ T.filter (fun w : PolarizeIdx κ ↦ w.1 = i), m w := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun w _ ↦ by simp [Finsupp.single_apply, eq_comm]
  rw [hfib]
  have hmap : T.filter (fun w : PolarizeIdx κ ↦ w.1 = i) = Finset.univ.map emb := by
    ext ⟨i', r'⟩
    simp only [T, emb, Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨_, h⟩ ↦ by subst h; exact ⟨r', rfl⟩, fun ⟨r, hr⟩ ↦ ?_⟩
    have hi : i' = i := (Sigma.mk.inj hr).1.symm
    subst hi; exact ⟨Or.inr ⟨r, hr⟩, rfl⟩
  rw [hmap, Finset.sum_map]; rfl

/-- Collapsing a multiaffine exponent on `PolarizeIdx κ` via `Sigma.fst` yields an exponent bounded
by $\kappa$. -/
lemma mapDomain_sigmaFst_le_of_le_one {I : Type*} {κ : I → ℕ}
    {m : PolarizeIdx κ →₀ ℕ} (hm : (m : PolarizeIdx κ → ℕ) ≤ fun _ ↦ 1) :
    (m.mapDomain Sigma.fst : I → ℕ) ≤ κ := fun i ↦ by
  rw [mapDomain_sigmaFst_apply]
  exact (Finset.sum_le_sum fun r _ ↦ hm ⟨i, r⟩).trans (by simp)

private lemma card_filter_polarize_fiber {I : Type*} [Fintype I] {κ : I → ℕ} {α : I →₀ ℕ}
    (_hα : (α : I → ℕ) ≤ κ)
    [DecidablePred fun m : PolarizeIdx κ →₀ ℕ ↦ m.mapDomain Sigma.fst = α] :
    ((finsuppIic (fun _ : PolarizeIdx κ ↦ 1)).filter
      (fun m : PolarizeIdx κ →₀ ℕ ↦ m.mapDomain Sigma.fst = α)).card =
      ∏ i : I, (κ i).choose (α i) := by
  classical
  let P := Fintype.piFinset fun i : I ↦
    Finset.powersetCard (α i) (Finset.univ : Finset (Fin (κ i)))
  have hP_card : P.card = ∏ i : I, (κ i).choose (α i) := by
    simp [P, Fintype.card_piFinset, Finset.card_powersetCard]
  rw [← hP_card]
  refine Finset.card_bij
    (fun (m : PolarizeIdx κ →₀ ℕ) _ i ↦ Finset.univ.filter fun r : Fin (κ i) ↦ m ⟨i, r⟩ = 1)
    (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_) (fun (S : ∀ i : I, Finset (Fin (κ i))) hS ↦ ?_)
  · obtain ⟨hm_le, hm_eq⟩ := Finset.mem_filter.mp hm
    have hle1 := mem_finsuppIic.mp hm_le
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hsum : ∑ r : Fin (κ i), m ⟨i, r⟩ = α i := by
      rw [← mapDomain_sigmaFst_apply, hm_eq]
    rw [← hsum, Finset.card_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : m ⟨i, r⟩ ≤ 1 := hle1 ⟨i, r⟩
    split_ifs with h1 <;> omega
  · have hle1 := mem_finsuppIic.mp (Finset.mem_filter.mp hm₁).1
    have hle2 := mem_finsuppIic.mp (Finset.mem_filter.mp hm₂).1
    ext ⟨i, r⟩
    have hiff := Finset.ext_iff.mp (congrFun heq i) r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiff
    have h1 : m₁ ⟨i, r⟩ ≤ 1 := hle1 ⟨i, r⟩
    have h2 : m₂ ⟨i, r⟩ ≤ 1 := hle2 ⟨i, r⟩
    omega
  · rw [Fintype.mem_piFinset] at hS
    let m : PolarizeIdx κ →₀ ℕ :=
      finsuppOfFun fun w ↦ if w.2 ∈ S w.1 then 1 else 0
    refine ⟨m, Finset.mem_filter.mpr ⟨mem_finsuppIic.mpr fun w ↦ ?_, ?_⟩, ?_⟩
    · simp only [m, finsuppOfFun_apply]; split_ifs <;> omega
    · ext i; rw [mapDomain_sigmaFst_apply]
      simp only [m, finsuppOfFun_apply, ← Finset.card_filter]
      have hfilt : (Finset.univ.filter fun x : Fin (κ i) ↦ x ∈ S i) = S i := by
        ext x; simp
      rw [hfilt]
      exact (Finset.mem_powersetCard.mp (hS i)).2
    · funext i; ext r
      simp [m, finsuppOfFun_apply]

/-- Collapsing fibers via `rename Sigma.fst` is a left inverse to `polarize κ` on polynomials with
coordinatewise degree bound $\kappa$ (over any field of characteristic zero). -/
theorem rename_sigmaFst_polarize {I K : Type*} [Field K] [CharZero K] [Fintype I] {κ : I → ℕ}
    {f : MvPolynomial I K} (hb : HasDegBound κ f) :
    rename Sigma.fst (polarize κ f) = f := by
  classical
  ext α
  rw [polarize_def, map_sum, coeff_sum]
  simp_rw [rename_monomial, coeff_monomial]
  have hsum : (∑ x ∈ finsuppIic (fun _ : PolarizeIdx κ ↦ 1),
      if x.mapDomain Sigma.fst = α then
        f.coeff (x.mapDomain Sigma.fst) / ∏ i : I, ((κ i).choose ((x.mapDomain Sigma.fst) i) : K)
      else 0) =
      ∑ _x ∈ (finsuppIic (fun _ : PolarizeIdx κ ↦ 1)).filter (fun x ↦ x.mapDomain Sigma.fst = α),
        (f.coeff α / ∏ i : I, ((κ i).choose (α i) : K)) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs with h <;> [rw [h]; rfl]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  by_cases hα : α ∈ f.support
  · have hle : (α : I → ℕ) ≤ κ := (hasDegBound_iff.mp hb) α hα
    rw [card_filter_polarize_fiber hle, Nat.cast_prod]
    have hprod_ne : (∏ i : I, ((κ i).choose (α i) : K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Nat.cast_ne_zero.mpr (Nat.choose_pos (hle i)).ne'
    exact mul_div_cancel₀ _ hprod_ne
  · rw [notMem_support_iff.mp hα, zero_div, mul_zero]

private lemma eval_polarize_deg_two_le {I : Type*} [Fintype I] (κ : I → ℕ) {f : MvPolynomial I ℝ}
    (hf : f.IsHomogeneous 2) (hnn : ∀ m, 0 ≤ f.coeff m) (hb : HasDegBound κ f)
    (x : PolarizeIdx κ → ℝ) :
    eval x (polarize κ f) ≤
      eval (fun i : I ↦ (κ i : ℝ)⁻¹ * ∑ r : Fin (κ i), x ⟨i, r⟩) f := by
  classical
  let y : I → ℝ := fun i ↦ (κ i : ℝ)⁻¹ * ∑ r : Fin (κ i), x ⟨i, r⟩
  suffices hmono : ∀ α ∈ f.support,
      eval x (polarize κ (monomial α (1 : ℝ))) ≤ eval y (monomial α 1) by
    conv_lhs => rw [f.as_sum, map_sum, map_sum]
    conv_rhs => rw [f.as_sum, map_sum]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    have hsm : monomial α (f.coeff α) = f.coeff α • monomial α (1 : ℝ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hsm, LinearMap.map_smul, smul_eq_C_mul, map_mul, eval_C, smul_eq_C_mul, map_mul, eval_C]
    exact mul_le_mul_of_nonneg_left (hmono α hα) (hnn α)
  intro α hα
  have hdeg : α.degree = 2 := by
    rw [Finsupp.degree_apply]; exact (hf.degree_eq_sum_deg_support hα).symm
  have hle_κ : (α : I → ℕ) ≤ κ := (hasDegBound_iff.mp hb) α hα
  obtain ⟨i, hi_supp⟩ := Finsupp.support_nonempty_iff.mpr
    (show α ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hdeg; omega)
  obtain ⟨u, rfl⟩ := deg_two_decomp hdeg (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_supp))
  let α₀ : I →₀ ℕ := Finsupp.single i 1 + Finsupp.single u 1
  let S := (finsuppIic (fun _ : PolarizeIdx κ ↦ 1)).filter fun m ↦ m.mapDomain Sigma.fst = α₀
  have hpol_eq : polarize κ (monomial α₀ (1 : ℝ)) =
      (∏ v : I, ((κ v).choose (α₀ v) : ℝ))⁻¹ • ∑ m ∈ S, monomial m (1 : ℝ) := by
    rw [polarize_def, Finset.smul_sum]
    simp_rw [coeff_monomial, smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h1 : α₀ = m.mapDomain Sigma.fst
    · have h2 : m.mapDomain Sigma.fst = α₀ := h1.symm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), h2, inv_eq_one_div]
    · have h2 : m.mapDomain Sigma.fst ≠ α₀ := fun h ↦ h1 h.symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2), zero_div, monomial_zero]
  change eval x (polarize κ (monomial α₀ (1 : ℝ))) ≤ eval y (monomial α₀ 1)
  rw [hpol_eq, smul_eq_C_mul, map_mul, eval_C, map_sum]
  by_cases hui : u = i
  · subst hui
    have hα_single : α₀ = Finsupp.single u 2 := by
      ext v; simp only [α₀, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
    have hκ2 : 2 ≤ κ u := by simpa [hα_single] using hle_κ u
    have hprod_choose : (∏ v : I, ((κ v).choose (α₀ v) : ℝ)) =
        (κ u : ℝ) * ((κ u : ℝ) - 1) / 2 := by
      rw [hα_single, Finset.prod_eq_single u
        (fun v _ hvu ↦ by
          rw [Finsupp.single_eq_of_ne hvu, Nat.choose_zero_right, Nat.cast_one])
        (fun h ↦ absurd (Finset.mem_univ u) h), Finsupp.single_eq_same, Nat.choose_two_right]
      have h2_dvd : 2 ∣ κ u * (κ u - 1) := by
        rcases Nat.even_or_odd (κ u) with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * (κ u - 1), by rw [hk]; ring⟩
        · exact ⟨κ u * k, by rw [hk, show 2 * k + 1 - 1 = 2 * k by omega]; ring⟩
      rw [Nat.cast_div h2_dvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      norm_num
    let P := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin (κ u) × Fin (κ u) ↦ p.1 < p.2
    have hS_sum : (∑ m ∈ S, eval x (monomial m (1 : ℝ))) =
        ∑ p ∈ P, x ⟨u, p.1⟩ * x ⟨u, p.2⟩ := by
      refine (Finset.sum_bij
        (fun (p : Fin (κ u) × Fin (κ u)) _ ↦
          Finsupp.single (⟨u, p.1⟩ : PolarizeIdx κ) 1 + Finsupp.single ⟨u, p.2⟩ 1)
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun m hm ↦ ?_)
        (fun p _ ↦ ?_)).symm
      · have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
        have hw_ne : (⟨u, p.1⟩ : PolarizeIdx κ) ≠ ⟨u, p.2⟩ :=
          fun h ↦ hne (eq_of_heq (Sigma.mk.inj h).2)
        refine Finset.mem_filter.mpr ⟨mem_finsuppIic.mpr fun w ↦ ?_, ?_⟩
        · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
          by_cases h1 : (⟨u, p.1⟩ : PolarizeIdx κ) = w
          · subst h1; simp [hw_ne.symm]
          · simp [h1]; split_ifs <;> omega
        · rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      · have hlt1 := (Finset.mem_filter.mp hp₁).2
        have hlt2 := (Finset.mem_filter.mp hp₂).2
        let w₁ : PolarizeIdx κ := ⟨u, p₁.1⟩
        let w₂ : PolarizeIdx κ := ⟨u, p₁.2⟩
        have hw12 : w₂ ≠ w₁ := fun h ↦ hlt1.ne' (eq_of_heq (Sigma.mk.inj h).2)
        have hne12 : (⟨u, p₁.1⟩ : PolarizeIdx κ) ≠ ⟨u, p₁.2⟩ := hw12.symm
        have hr1 : (Finsupp.single (⟨u, p₁.1⟩ : PolarizeIdx κ) 1 +
            Finsupp.single (⟨u, p₁.2⟩ : PolarizeIdx κ) 1 : PolarizeIdx κ →₀ ℕ) w₁ = 1 := by
          rw [Finsupp.add_apply]
          have h1 : (Finsupp.single (⟨u, p₁.1⟩ : PolarizeIdx κ) 1) w₁ = 1 := by
            change (Finsupp.single (⟨u, p₁.1⟩ : PolarizeIdx κ) 1) ⟨u, p₁.1⟩ = 1
            exact Finsupp.single_eq_same
          have h2 : (Finsupp.single (⟨u, p₁.2⟩ : PolarizeIdx κ) 1) w₁ = 0 := by
            change (Finsupp.single (⟨u, p₁.2⟩ : PolarizeIdx κ) 1) ⟨u, p₁.1⟩ = 0
            exact Finsupp.single_eq_of_ne hne12
          rw [h1, h2]
        have hr2 : (Finsupp.single (⟨u, p₁.1⟩ : PolarizeIdx κ) 1 +
            Finsupp.single (⟨u, p₁.2⟩ : PolarizeIdx κ) 1 : PolarizeIdx κ →₀ ℕ) w₂ = 1 := by
          rw [Finsupp.add_apply]
          have h1 : (Finsupp.single (⟨u, p₁.1⟩ : PolarizeIdx κ) 1) w₂ = 0 := by
            change (Finsupp.single (⟨u, p₁.1⟩ : PolarizeIdx κ) 1) ⟨u, p₁.2⟩ = 0
            exact Finsupp.single_eq_of_ne hne12.symm
          have h2 : (Finsupp.single (⟨u, p₁.2⟩ : PolarizeIdx κ) 1) w₂ = 1 := by
            change (Finsupp.single (⟨u, p₁.2⟩ : PolarizeIdx κ) 1) ⟨u, p₁.2⟩ = 1
            exact Finsupp.single_eq_same
          rw [h1, h2]
        rw [heq] at hr1 hr2
        have hc1 : p₁.1 = p₂.1 ∨ p₁.1 = p₂.2 := by
          by_contra hno; push Not at hno
          have ha : w₁ ≠ ⟨u, p₂.1⟩ := fun h ↦ hno.1 (eq_of_heq (Sigma.mk.inj h).2)
          have hb : w₁ ≠ ⟨u, p₂.2⟩ := fun h ↦ hno.2 (eq_of_heq (Sigma.mk.inj h).2)
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne hb] at hr1
          omega
        have hc2 : p₁.2 = p₂.1 ∨ p₁.2 = p₂.2 := by
          by_contra hno; push Not at hno
          have ha : w₂ ≠ ⟨u, p₂.1⟩ := fun h ↦ hno.1 (eq_of_heq (Sigma.mk.inj h).2)
          have hb : w₂ ≠ ⟨u, p₂.2⟩ := fun h ↦ hno.2 (eq_of_heq (Sigma.mk.inj h).2)
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne hb] at hr2
          omega
        ext <;> [skip; skip]
        · rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;> omega
        · rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;> omega
      · obtain ⟨hm_le, hm_map⟩ := Finset.mem_filter.mp hm
        have hle1 := mem_finsuppIic.mp hm_le
        let T := Finset.univ.filter fun r : Fin (κ u) ↦ m ⟨u, r⟩ = 1
        have hT_card : T.card = 2 := by
          have hsum : ∑ r : Fin (κ u), m ⟨u, r⟩ = 2 := by
            rw [← mapDomain_sigmaFst_apply, hm_map, hα_single, Finsupp.single_eq_same]
          rw [← hsum, Finset.card_filter]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hr_le : m ⟨u, r⟩ ≤ 1 := hle1 ⟨u, r⟩
          split_ifs <;> omega
        obtain ⟨a, b, hab, hTab⟩ := Finset.card_eq_two.mp hT_card
        let r₁ := min a b; let r₂ := max a b
        have hr12 : r₁ < r₂ := by
          rcases lt_or_gt_of_ne hab with h | h
          · simp [r₁, r₂, min_eq_left h.le, max_eq_right h.le, h]
          · simp [r₁, r₂, min_eq_right h.le, max_eq_left h.le, h]
        have hT_eq : T = {r₁, r₂} := by
          rcases le_total a b with h | h
          · simp [r₁, r₂, min_eq_left h, max_eq_right h, hTab]
          · rw [hTab, Finset.pair_comm]; simp [r₁, r₂, min_eq_right h, max_eq_left h]
        refine ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨by simp, hr12⟩, ?_⟩
        ext ⟨v, s⟩
        by_cases hvu : v = u
        · subst hvu
          have hmemT : s ∈ T ↔ s = r₁ ∨ s = r₂ := by rw [hT_eq]; simp
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hmemT
          have hs_le : m ⟨v, s⟩ ≤ 1 := hle1 ⟨v, s⟩
          simp only [Finsupp.add_apply, Finsupp.single_apply]
          have h1 : (⟨v, r₁⟩ : PolarizeIdx κ) = ⟨v, s⟩ ↔ r₁ = s :=
            ⟨fun h ↦ eq_of_heq (Sigma.mk.inj h).2, fun h ↦ by subst h; rfl⟩
          have h2 : (⟨v, r₂⟩ : PolarizeIdx κ) = ⟨v, s⟩ ↔ r₂ = s :=
            ⟨fun h ↦ eq_of_heq (Sigma.mk.inj h).2, fun h ↦ by subst h; rfl⟩
          simp only [h1, h2]
          by_cases hs1 : r₁ = s
          · subst hs1; simp [hr12.ne', hmemT.mpr (Or.inl rfl)]
          · by_cases hs2 : r₂ = s
            · subst hs2; simp [hs1, hmemT.mpr (Or.inr rfl)]
            · have hnot : m ⟨v, s⟩ ≠ 1 := fun h ↦
                (hmemT.mp h).elim (fun e ↦ hs1 e.symm) (fun e ↦ hs2 e.symm)
              simp [hs1, hs2]; omega
        · have hsum0 : ∑ t : Fin (κ v), m ⟨v, t⟩ = 0 := by
            rw [← mapDomain_sigmaFst_apply, hm_map, hα_single, Finsupp.single_eq_of_ne hvu]
          have hm0 : m ⟨v, s⟩ = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hsum0
              s (Finset.mem_univ s)
          have hn1 : (⟨v, s⟩ : PolarizeIdx κ) ≠ ⟨u, r₁⟩ := fun h ↦ hvu (Sigma.mk.inj h).1
          have hn2 : (⟨v, s⟩ : PolarizeIdx κ) ≠ ⟨u, r₂⟩ := fun h ↦ hvu (Sigma.mk.inj h).1
          dsimp only
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hn1, Finsupp.single_eq_of_ne hn2,
            add_zero, hm0]
      · rw [← mul_one (1 : ℝ), ← monomial_mul_monomial, map_mul, ← X, ← X, eval_X, eval_X]
    have hpair_id : 2 * ∑ p ∈ P, x ⟨u, p.1⟩ * x ⟨u, p.2⟩ =
        (∑ r : Fin (κ u), x ⟨u, r⟩) ^ 2 - ∑ r : Fin (κ u), (x ⟨u, r⟩) ^ 2 := by
      have htot : (∑ r : Fin (κ u), x ⟨u, r⟩) ^ 2 =
          ∑ p ∈ Finset.univ ×ˢ Finset.univ, x ⟨u, p.1⟩ * x ⟨u, p.2⟩ := by
        rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      let Q := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin (κ u) × Fin (κ u) ↦ p.2 < p.1
      let D := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin (κ u) × Fin (κ u) ↦ p.1 = p.2
      have hQP : ∑ p ∈ Q, x ⟨u, p.1⟩ * x ⟨u, p.2⟩ = ∑ p ∈ P, x ⟨u, p.1⟩ * x ⟨u, p.2⟩ :=
        Finset.sum_bij (fun p _ ↦ (p.2, p.1))
          (fun p hp ↦ Finset.mem_filter.mpr ⟨by simp, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          (fun p hp ↦
            ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨by simp, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
          (fun p _ ↦ mul_comm _ _)
      have hD : ∑ p ∈ D, x ⟨u, p.1⟩ * x ⟨u, p.2⟩ = ∑ r : Fin (κ u), (x ⟨u, r⟩) ^ 2 :=
        (Finset.sum_bij (fun r _ ↦ (r, r)) (fun _ _ ↦ Finset.mem_filter.mpr ⟨by simp, rfl⟩)
          (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
          (fun p hp ↦ ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hp).2⟩)
          (fun r _ ↦ sq (x ⟨u, r⟩))).symm
      have hunion : (Finset.univ ×ˢ Finset.univ : Finset (Fin (κ u) × Fin (κ u))) =
          (P ∪ Q) ∪ D := by
        ext ⟨r, s⟩; simp only [P, Q, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, and_true, true_and, true_iff]
        rcases lt_trichotomy r s with h | h | h <;> tauto
      have hdisj_PQ : Disjoint P Q := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
      have hdisj_PQD : Disjoint (P ∪ Q) D := Finset.disjoint_left.mpr fun p hp hd ↦ by
        have heq := (Finset.mem_filter.mp hd).2
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · exact (Finset.mem_filter.mp hp1).2.ne heq
        · exact (Finset.mem_filter.mp hp2).2.ne' heq
      rw [htot, hunion, Finset.sum_union hdisj_PQD, Finset.sum_union hdisj_PQ, hQP, hD]; ring
    have hcs : (∑ r : Fin (κ u), x ⟨u, r⟩) ^ 2 ≤
        (κ u : ℝ) * ∑ r : Fin (κ u), (x ⟨u, r⟩) ^ 2 := by
      have hnn_sq : 0 ≤ ∑ r : Fin (κ u), ∑ s : Fin (κ u), (x ⟨u, r⟩ - x ⟨u, s⟩) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : (∑ r : Fin (κ u), ∑ s : Fin (κ u), (x ⟨u, r⟩ - x ⟨u, s⟩) ^ 2) =
          2 * ((κ u : ℝ) * ∑ r : Fin (κ u), (x ⟨u, r⟩) ^ 2 -
            (∑ r : Fin (κ u), x ⟨u, r⟩) ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        have hsum2 : (∑ i_1 : Fin (κ u), x ⟨u, i_1⟩ * 2) =
            2 * ∑ i_1 : Fin (κ u), x ⟨u, i_1⟩ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
        have hsum3 : (∑ i_1 : Fin (κ u), 2 * x ⟨u, i_1⟩) =
            2 * ∑ i_1 : Fin (κ u), x ⟨u, i_1⟩ := by
          rw [Finset.mul_sum]
        rw [hsum3, sq]; ring
      linarith
    rw [hprod_choose, hS_sum, hα_single, eval_monomial, Finsupp.prod_single_index (by simp),
      one_mul]
    have hκ_pos : (0 : ℝ) < κ u := by exact_mod_cast (by omega : 0 < κ u)
    have hκ1_pos : (0 : ℝ) < (κ u : ℝ) - 1 := by
      have : (2 : ℝ) ≤ κ u := by exact_mod_cast hκ2
      linarith
    dsimp only [y]
    have hgoal :
        (((κ u : ℝ) * ((κ u : ℝ) - 1) / 2)⁻¹ * ∑ p ∈ P, x ⟨u, p.1⟩ * x ⟨u, p.2⟩) =
          ((∑ r : Fin (κ u), x ⟨u, r⟩) ^ 2 - ∑ r : Fin (κ u), (x ⟨u, r⟩) ^ 2) /
            ((κ u : ℝ) * ((κ u : ℝ) - 1)) := by
      rw [← hpair_id]; field_simp
    rw [hgoal, show ((κ u : ℝ)⁻¹ * ∑ r : Fin (κ u), x ⟨u, r⟩) ^ 2 =
        (∑ r : Fin (κ u), x ⟨u, r⟩) ^ 2 / (κ u : ℝ) ^ 2 by field_simp,
      div_le_div_iff₀ (mul_pos hκ_pos hκ1_pos) (sq_pos_of_pos hκ_pos)]
    nlinarith
  · have hiu : i ≠ u := fun h ↦ hui h.symm
    have hκi : 1 ≤ κ i := by
      have hi_le : α₀ i ≤ κ i := hle_κ i
      simp only [α₀, Finsupp.add_apply, Finsupp.single_eq_same] at hi_le; omega
    have hκu : 1 ≤ κ u := by
      have hu_le : α₀ u ≤ κ u := hle_κ u
      simp only [α₀, Finsupp.add_apply, Finsupp.single_eq_same] at hu_le; omega
    have hprod_choose :
        (∏ v : I, ((κ v).choose (α₀ v) : ℝ)) = (κ i : ℝ) * (κ u : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hui, Finset.mem_univ u⟩)]
      have hrest : ∏ v ∈ (Finset.univ.erase i).erase u, ((κ v).choose (α₀ v) : ℝ) = 1 :=
        Finset.prod_eq_one fun v hv ↦ by
          obtain ⟨hvu, hvi⟩ := Finset.mem_erase.mp hv
          have hvi' := (Finset.mem_erase.mp hvi).1
          rw [show α₀ v = 0 by
            change (Finsupp.single i 1 + Finsupp.single u 1 : I →₀ ℕ) v = 0
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hvi',
              Finsupp.single_eq_of_ne hvu, add_zero],
            Nat.choose_zero_right, Nat.cast_one]
      rw [hrest, mul_one]
      have hi_val : α₀ i = 1 := by
        change (Finsupp.single i 1 + Finsupp.single u 1 : I →₀ ℕ) i = 1
        rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hiu, add_zero]
      have hu_val : α₀ u = 1 := by
        change (Finsupp.single i 1 + Finsupp.single u 1 : I →₀ ℕ) u = 1
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hui, Finsupp.single_eq_same, zero_add]
      rw [hi_val, hu_val, Nat.choose_one_right, Nat.choose_one_right]
    have hS_sum : (∑ m ∈ S, eval x (monomial m (1 : ℝ))) =
        (∑ r : Fin (κ i), x ⟨i, r⟩) * (∑ s : Fin (κ u), x ⟨u, s⟩) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine (Finset.sum_bij
        (fun (p : Fin (κ i) × Fin (κ u)) _ ↦
          Finsupp.single (⟨i, p.1⟩ : PolarizeIdx κ) 1 + Finsupp.single ⟨u, p.2⟩ 1)
        (fun p _ ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun m hm ↦ ?_) (fun p _ ↦ ?_)).symm
      · have hw_ne : (⟨i, p.1⟩ : PolarizeIdx κ) ≠ ⟨u, p.2⟩ :=
          fun h ↦ hui (Sigma.mk.inj h).1.symm
        refine Finset.mem_filter.mpr ⟨mem_finsuppIic.mpr fun w ↦ ?_, ?_⟩
        · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
          by_cases h1 : (⟨i, p.1⟩ : PolarizeIdx κ) = w
          · subst h1; simp [hw_ne.symm]
          · simp [h1]; split_ifs <;> omega
        · rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      · have hr : p₁.1 = p₂.1 := by
          by_contra hne
          have hval := Finsupp.ext_iff.mp heq ⟨i, p₁.1⟩
          have hw1 : (⟨i, p₁.1⟩ : PolarizeIdx κ) ≠ ⟨u, p₁.2⟩ :=
            fun h ↦ hiu (Sigma.mk.inj h).1
          have hw2 : (⟨i, p₁.1⟩ : PolarizeIdx κ) ≠ ⟨i, p₂.1⟩ :=
            fun h ↦ hne (eq_of_heq (Sigma.mk.inj h).2)
          have hw3 : (⟨i, p₁.1⟩ : PolarizeIdx κ) ≠ ⟨u, p₂.2⟩ :=
            fun h ↦ hiu (Sigma.mk.inj h).1
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hw1, Finsupp.single_eq_of_ne hw2,
            Finsupp.single_eq_of_ne hw3] at hval
          omega
        have hs : p₁.2 = p₂.2 := by
          by_contra hne
          have hval := Finsupp.ext_iff.mp heq ⟨u, p₁.2⟩
          have hw1 : (⟨u, p₁.2⟩ : PolarizeIdx κ) ≠ ⟨i, p₁.1⟩ :=
            fun h ↦ hui (Sigma.mk.inj h).1
          have hw2 : (⟨u, p₁.2⟩ : PolarizeIdx κ) ≠ ⟨i, p₂.1⟩ :=
            fun h ↦ hui (Sigma.mk.inj h).1
          have hw3 : (⟨u, p₁.2⟩ : PolarizeIdx κ) ≠ ⟨u, p₂.2⟩ :=
            fun h ↦ hne (eq_of_heq (Sigma.mk.inj h).2)
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hw1,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne hw2,
            Finsupp.single_eq_of_ne hw3] at hval
          omega
        exact Prod.ext hr hs
      · obtain ⟨_, hm_map⟩ := Finset.mem_filter.mp hm
        have hsum_i : ∑ r : Fin (κ i), m ⟨i, r⟩ = 1 := by
          rw [← mapDomain_sigmaFst_apply, hm_map]
          change (Finsupp.single i 1 + Finsupp.single u 1 : I →₀ ℕ) i = 1
          rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hiu, add_zero]
        have hsum_u : ∑ s : Fin (κ u), m ⟨u, s⟩ = 1 := by
          rw [← mapDomain_sigmaFst_apply, hm_map]
          change (Finsupp.single i 1 + Finsupp.single u 1 : I →₀ ℕ) u = 1
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hui, Finsupp.single_eq_same, zero_add]
        obtain ⟨r, _, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ r, m ⟨i, r⟩ ≠ 0)
        obtain ⟨s, _, hs_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ s, m ⟨u, s⟩ ≠ 0)
        refine ⟨(r, s), by simp, ?_⟩
        have hle_m : Finsupp.single (⟨i, r⟩ : PolarizeIdx κ) 1 + Finsupp.single ⟨u, s⟩ 1 ≤ m :=
          fun w ↦ by
            simp only [Finsupp.add_apply, Finsupp.single_apply]
            have hw_ne : (⟨i, r⟩ : PolarizeIdx κ) ≠ ⟨u, s⟩ :=
              fun h ↦ hui (Sigma.mk.inj h).1.symm
            by_cases h1 : (⟨i, r⟩ : PolarizeIdx κ) = w
            · subst h1; simp only [↓reduceIte, hw_ne.symm]; omega
            · by_cases h2 : (⟨u, s⟩ : PolarizeIdx κ) = w
              · subst h2; simp only [h1, ↓reduceIte]; omega
              · simp [h1, h2]
        have hm_deg : m.degree = 2 := by
          rw [← degree_mapDomain_any Sigma.fst, hm_map]
          simp [α₀, map_add, Finsupp.degree_single]
        have hd := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle_m)
        rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, hm_deg] at hd
        have h0 := (Finsupp.degree_eq_zero_iff
          (m - (Finsupp.single (⟨i, r⟩ : PolarizeIdx κ) 1 + Finsupp.single ⟨u, s⟩ 1))).mp
          (by change (m - _).degree + (1 + 1) = 2 at hd; omega)
        have heq_m := (tsub_add_cancel_of_le hle_m).symm
        rw [h0, zero_add] at heq_m
        exact heq_m.symm
      · rw [← mul_one (1 : ℝ), ← monomial_mul_monomial, map_mul, ← X, ← X, eval_X, eval_X]
    rw [hprod_choose, hS_sum, ← mul_one (1 : ℝ), ← monomial_mul_monomial, map_mul, ← X, ← X,
      eval_X, eval_X]
    have hki_ne : (κ i : ℝ) ≠ 0 := by exact_mod_cast (by omega : κ i ≠ 0)
    have hku_ne : (κ u : ℝ) ≠ 0 := by exact_mod_cast (by omega : κ u ≠ 0)
    dsimp only [y]; field_simp; exact le_rfl

private lemma isMConvex_polarize_support {I : Type*} [Fintype I] (κ : I → ℕ)
    {f : MvPolynomial I ℝ} (hf_M : IsMConvex (f.support : Set (I →₀ ℕ))) :
    IsMConvex ((polarize κ f).support : Set (PolarizeIdx κ →₀ ℕ)) := by
  have hsupp : ∀ m : PolarizeIdx κ →₀ ℕ,
      m ∈ (polarize κ f).support ↔
        ((m : PolarizeIdx κ → ℕ) ≤ fun _ ↦ 1) ∧ m.mapDomain Sigma.fst ∈ f.support := fun m ↦ by
    rw [mem_support_iff, mem_support_iff, coeff_polarize]
    split_ifs with hle
    · have hle_κ := mapDomain_sigmaFst_le_of_le_one hle
      have hprod_ne : (∏ i : I, ((κ i).choose ((m.mapDomain Sigma.fst) i) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦
          Nat.cast_ne_zero.mpr (Nat.choose_pos (hle_κ i)).ne'
      exact ⟨fun h ↦ ⟨hle, fun h0 ↦ h (by rw [h0, zero_div])⟩,
        fun ⟨_, h⟩ ↦ div_ne_zero h hprod_ne⟩
    · simp [hle]
  rw [isMConvex_iff]
  intro a ha b hb w₁ hw₁
  obtain ⟨ha1, ha_s⟩ := (hsupp a).mp (Finset.mem_coe.mp ha)
  obtain ⟨hb1, hb_s⟩ := (hsupp b).mp (Finset.mem_coe.mp hb)
  have haw₁_le : a w₁ ≤ 1 := ha1 w₁
  have hbw₁_le : b w₁ ≤ 1 := hb1 w₁
  have haw₁ : a w₁ = 1 := by omega
  have htsub_map : (a - Finsupp.single w₁ 1).mapDomain Sigma.fst =
      a.mapDomain Sigma.fst - Finsupp.single w₁.1 1 := by
    have h := congr_arg (Finsupp.mapDomain Sigma.fst)
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega : 1 ≤ a w₁)))
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single] at h
    rw [← h, add_tsub_cancel_right]
  have hle1_swap : ∀ {w₂ : PolarizeIdx κ}, a w₂ = 0 →
      ((a - Finsupp.single w₁ 1 + Finsupp.single w₂ 1 : PolarizeIdx κ →₀ ℕ) :
        PolarizeIdx κ → ℕ) ≤ fun _ ↦ 1 := fun {w₂} haw₂ v ↦ by
    classical
    have hw₁₂ : w₁ ≠ w₂ := fun h ↦ by subst h; omega
    have hav : a v ≤ 1 := ha1 v
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hv1 : w₁ = v
    · subst hv1; simp [hw₁₂.symm, haw₁]
    · by_cases hv2 : w₂ = v
      · subst hv2; simp [hv1, haw₂]
      · simp [hv1, hv2, hav]
  by_cases hfib : ∃ r₂ : Fin (κ w₁.1), a ⟨w₁.1, r₂⟩ < b ⟨w₁.1, r₂⟩
  · obtain ⟨r₂, hr₂⟩ := hfib
    have hbr₂_le : b ⟨w₁.1, r₂⟩ ≤ 1 := hb1 ⟨w₁.1, r₂⟩
    have har₂ : a ⟨w₁.1, r₂⟩ = 0 := by omega
    refine ⟨⟨w₁.1, r₂⟩, hr₂, Finset.mem_coe.mpr ((hsupp _).mpr ⟨hle1_swap har₂, ?_⟩)⟩
    rw [Finsupp.mapDomain_add, htsub_map, Finsupp.mapDomain_single, tsub_add_cancel_of_le]
    · exact ha_s
    · rw [Finsupp.single_le_iff, mapDomain_sigmaFst_apply]
      have haw_pos : 1 ≤ a w₁ := by omega
      have haw_eq : a w₁ = a ⟨w₁.1, w₁.2⟩ := rfl
      rw [haw_eq] at haw_pos
      exact haw_pos.trans
        (Finset.single_le_sum (f := fun r ↦ a ⟨w₁.1, r⟩) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ w₁.2))
  · push Not at hfib
    have hlt_map : (b.mapDomain Sigma.fst) w₁.1 < (a.mapDomain Sigma.fst) w₁.1 := by
      rw [mapDomain_sigmaFst_apply, mapDomain_sigmaFst_apply]
      exact Finset.sum_lt_sum (fun r _ ↦ hfib r) ⟨w₁.2, Finset.mem_univ _, hw₁⟩
    obtain ⟨j, hj_lt, hj_mem⟩ := isMConvex_iff.mp hf_M _ (Finset.mem_coe.mp ha_s) _
      (Finset.mem_coe.mp hb_s) w₁.1 hlt_map
    rw [mapDomain_sigmaFst_apply, mapDomain_sigmaFst_apply] at hj_lt
    obtain ⟨r₂, _, hr₂_lt⟩ := Finset.exists_lt_of_sum_lt hj_lt
    have hbr₂_le : b ⟨j, r₂⟩ ≤ 1 := hb1 ⟨j, r₂⟩
    have har₂ : a ⟨j, r₂⟩ = 0 := by omega
    refine ⟨⟨j, r₂⟩, hr₂_lt, Finset.mem_coe.mpr ((hsupp _).mpr ⟨hle1_swap har₂, ?_⟩)⟩
    rw [Finsupp.mapDomain_add, htsub_map, Finsupp.mapDomain_single]
    exact Finset.mem_coe.mp hj_mem

private def polarizeErase {I : Type*} [DecidableEq I] (κ : I → ℕ) (w : PolarizeIdx κ)
    (u : PolarizeIdx (Function.update κ w.1 (κ w.1 - 1))) : PolarizeIdx κ :=
  if h : u.1 = w.1 then
    ⟨w.1, Fin.cast (Nat.sub_add_cancel w.2.pos)
      ((Fin.cast (Nat.sub_add_cancel w.2.pos).symm w.2).succAbove
        (Fin.cast (by rw [h, Function.update_self]) u.2))⟩
  else
    ⟨u.1, Fin.cast (by rw [Function.update_of_ne h]) u.2⟩

private lemma polarizeErase_fst {I : Type*} [DecidableEq I] (κ : I → ℕ) (w : PolarizeIdx κ)
    (u : PolarizeIdx (Function.update κ w.1 (κ w.1 - 1))) :
    (polarizeErase κ w u).1 = u.1 := by
  dsimp only [polarizeErase]
  split_ifs with h
  · exact h.symm
  · rfl

private lemma polarizeErase_ne {I : Type*} [DecidableEq I] (κ : I → ℕ) (w : PolarizeIdx κ)
    (u : PolarizeIdx (Function.update κ w.1 (κ w.1 - 1))) :
    polarizeErase κ w u ≠ w := fun heq ↦ by
  dsimp only [polarizeErase] at heq
  split_ifs at heq with h
  · have h2 : Fin.cast (Nat.sub_add_cancel w.2.pos)
        ((Fin.cast (Nat.sub_add_cancel w.2.pos).symm w.2).succAbove
          (Fin.cast (by rw [h, Function.update_self]) u.2)) = w.2 :=
      eq_of_heq (Sigma.mk.inj heq).2
    have h3 : (Fin.cast (Nat.sub_add_cancel w.2.pos).symm w.2).succAbove
        (Fin.cast (by rw [h, Function.update_self]) u.2) =
        Fin.cast (Nat.sub_add_cancel w.2.pos).symm w.2 :=
      Fin.ext (by simpa using congr_arg Fin.val h2)
    exact Fin.succAbove_ne _ _ h3
  · exact absurd (Sigma.mk.inj heq).1 h

private lemma polarizeErase_injective {I : Type*} [DecidableEq I] (κ : I → ℕ) (w : PolarizeIdx κ) :
    Function.Injective (polarizeErase κ w) := fun u₁ u₂ heq ↦ by
  have hf12 : u₁.1 = u₂.1 :=
    (polarizeErase_fst κ w u₁).symm.trans
      ((congr_arg Sigma.fst heq).trans (polarizeErase_fst κ w u₂))
  rcases u₁ with ⟨j₁, s₁⟩; rcases u₂ with ⟨j₂, s₂⟩
  dsimp only at hf12; subst hf12
  have hs_eq : (s₁ : ℕ) = (s₂ : ℕ) := by
    dsimp only [polarizeErase] at heq
    split_ifs at heq with hj
    · have hval : Fin.cast (Nat.sub_add_cancel w.2.pos)
          ((Fin.cast (Nat.sub_add_cancel w.2.pos).symm w.2).succAbove
            (Fin.cast (by rw [hj, Function.update_self]) s₁)) =
          Fin.cast (Nat.sub_add_cancel w.2.pos)
            ((Fin.cast (Nat.sub_add_cancel w.2.pos).symm w.2).succAbove
              (Fin.cast (by rw [hj, Function.update_self]) s₂)) :=
        eq_of_heq (Sigma.mk.inj heq).2
      have hsucc : (Fin.cast (Nat.sub_add_cancel w.2.pos).symm w.2).succAbove
          (Fin.cast (by rw [hj, Function.update_self]) s₁) =
          (Fin.cast (Nat.sub_add_cancel w.2.pos).symm w.2).succAbove
            (Fin.cast (by rw [hj, Function.update_self]) s₂) :=
        Fin.ext (by simpa using congr_arg Fin.val hval)
      simpa using congr_arg Fin.val (Fin.succAbove_right_injective hsucc)
    · have hval : Fin.cast (by rw [Function.update_of_ne hj]) s₁ =
          Fin.cast (by rw [Function.update_of_ne hj]) s₂ :=
        eq_of_heq (Sigma.mk.inj heq).2
      simpa using congr_arg Fin.val hval
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hs_eq))

private lemma polarizeErase_surjective_ne {I : Type*} [DecidableEq I] (κ : I → ℕ)
    (w v : PolarizeIdx κ) (hvw : v ≠ w) :
    ∃ u : PolarizeIdx (Function.update κ w.1 (κ w.1 - 1)), polarizeErase κ w u = v := by
  rcases v with ⟨j, s⟩
  by_cases hj : j = w.1
  · subst hj
    have hs_ne : s ≠ w.2 := fun h ↦ hvw (by subst h; rfl)
    let r₀' := Fin.cast (Nat.sub_add_cancel w.2.pos).symm w.2
    let s' := Fin.cast (Nat.sub_add_cancel w.2.pos).symm s
    have hs'_ne : s' ≠ r₀' :=
      fun h ↦ hs_ne (Fin.ext (by simpa [s', r₀'] using congr_arg Fin.val h))
    obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hs'_ne
    refine ⟨⟨w.1, Fin.cast (by rw [Function.update_self]) t⟩, ?_⟩
    dsimp only [polarizeErase]
    split_ifs with h
    · refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      simpa [s', r₀'] using congr_arg Fin.val ht
    · exact False.elim (h rfl)
  · refine ⟨⟨j, Fin.cast (by rw [Function.update_of_ne hj]) s⟩, ?_⟩
    dsimp only [polarizeErase]; rw [dite_eq_right (fun h ↦ absurd h hj)]
    refine Sigma.ext rfl (heq_of_eq (Fin.ext (by simp)))

private lemma pderiv_polarize_eq {I : Type*} [Fintype I] [DecidableEq I] (κ : I → ℕ)
    (w : PolarizeIdx κ) (f : MvPolynomial I ℝ) :
    MvPolynomial.pderiv w (polarize κ f) =
      (κ w.1 : ℝ)⁻¹ • rename (polarizeErase κ w)
        (polarize (Function.update κ w.1 (κ w.1 - 1)) (MvPolynomial.pderiv w.1 f)) := by
  classical
  let i₀ := w.1
  have hκ_pos : 1 ≤ κ i₀ := w.2.pos
  have hκ_eq : (κ i₀ - 1) + 1 = κ i₀ := Nat.sub_add_cancel hκ_pos
  let κ' := Function.update κ i₀ (κ i₀ - 1)
  let ι : PolarizeIdx κ' → PolarizeIdx κ := polarizeErase κ w
  have hι_fst : ∀ u, (ι u).1 = u.1 := polarizeErase_fst κ w
  have hι_ne_w : ∀ u, ι u ≠ w := polarizeErase_ne κ w
  have hι_inj : Function.Injective ι := polarizeErase_injective κ w
  have hι_surj : ∀ v, v ≠ w → ∃ u, ι u = v := fun v hvw ↦ polarizeErase_surjective_ne κ w v hvw
  ext m
  rw [coeff_pderiv, coeff_polarize, coeff_smul, smul_eq_mul]
  have hadd_le1 : ((m + Finsupp.single w 1 : PolarizeIdx κ →₀ ℕ) : PolarizeIdx κ → ℕ) ≤
      (fun _ ↦ 1) ↔ ((m : PolarizeIdx κ → ℕ) ≤ fun _ ↦ 1) ∧ m w = 0 := by
    constructor
    · intro h
      have hw : m w + 1 ≤ 1 := by simpa using h w
      exact ⟨fun v ↦ (Nat.le_add_right (m v) _).trans (h v), by omega⟩
    · rintro ⟨hle, hmw0⟩ v
      by_cases hvw : v = w
      · subst hvw; simp [hmw0]
      · rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hvw, add_zero]
        exact hle v
  by_cases hcond : ((m : PolarizeIdx κ → ℕ) ≤ fun _ ↦ 1) ∧ m w = 0
  · obtain ⟨hm_le1, hmw0⟩ := hcond
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hadd_le1.mpr ⟨hm_le1, hmw0⟩) h),
      hmw0, Nat.cast_zero, zero_add, mul_one]
    let n : PolarizeIdx κ' →₀ ℕ := m.comapDomain ι hι_inj.injOn
    have hn_map : n.mapDomain ι = m := by
      refine Finsupp.mapDomain_comapDomain ι hι_inj m fun v hv ↦ ?_
      have hvw : v ≠ w := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hv hmw0
      exact hι_surj v hvw
    have hn_le1 : (n : PolarizeIdx κ' → ℕ) ≤ fun _ ↦ 1 := fun u ↦ by
      simpa [n] using hm_le1 (ι u)
    have hren_coeff : (rename ι (polarize κ' (MvPolynomial.pderiv i₀ f))).coeff m =
        (polarize κ' (MvPolynomial.pderiv i₀ f)).coeff n := by
      rw [← hn_map, coeff_rename_mapDomain ι hι_inj]
    change f.coeff ((m + Finsupp.single w 1).mapDomain Sigma.fst) /
        ∏ i : I, ((κ i).choose (((m + Finsupp.single w 1).mapDomain Sigma.fst) i) : ℝ) =
      (κ i₀ : ℝ)⁻¹ * (rename ι (polarize κ' (MvPolynomial.pderiv i₀ f))).coeff m
    rw [hren_coeff, coeff_polarize, ite_eq_left_iff.mpr (fun h ↦ absurd hn_le1 h), coeff_pderiv]
    let α : I →₀ ℕ := n.mapDomain Sigma.fst
    have hm_fst : m.mapDomain Sigma.fst = α := by
      rw [← hn_map, ← Finsupp.mapDomain_comp]
      have hcomp : (Sigma.fst ∘ ι : PolarizeIdx κ' → I) = Sigma.fst := _root_.funext hι_fst
      rw [hcomp]
    have hadd_fst : (m + Finsupp.single w 1).mapDomain Sigma.fst = α + Finsupp.single i₀ 1 := by
      rw [Finsupp.mapDomain_add, hm_fst, Finsupp.mapDomain_single]
    rw [hadd_fst]
    have hα_le : (α : I → ℕ) ≤ κ' := mapDomain_sigmaFst_le_of_le_one hn_le1
    have hαi₀ : α i₀ ≤ κ i₀ - 1 := by simpa [κ'] using hα_le i₀
    have hprod_eq :
        (∏ i : I, ((κ i).choose (((α + Finsupp.single i₀ 1 : I →₀ ℕ) i)) : ℝ)) *
            ((α i₀ : ℝ) + 1) =
          (κ i₀ : ℝ) * ∏ i : I, ((κ' i).choose (α i) : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hrest :
          ∏ i ∈ Finset.univ.erase i₀,
              ((κ i).choose (((α + Finsupp.single i₀ 1 : I →₀ ℕ) i)) : ℝ) =
            ∏ i ∈ Finset.univ.erase i₀, ((κ' i).choose (α i) : ℝ) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
          simp [κ', hne]
      rw [hrest, Finsupp.add_apply, Finsupp.single_eq_same,
        show κ' i₀ = κ i₀ - 1 by simp [κ']]
      have habs : (κ i₀).choose (α i₀ + 1) * (α i₀ + 1) = κ i₀ * (κ i₀ - 1).choose (α i₀) := by
        have h1 : (κ i₀ - 1 + 1).choose (α i₀ + 1) * (α i₀ + 1) =
            (κ i₀ - 1 + 1) * (κ i₀ - 1).choose (α i₀) :=
          (Nat.add_one_mul_choose_eq (κ i₀ - 1) (α i₀)).symm
        simpa [hκ_eq] using h1
      have habsR : (((κ i₀).choose (α i₀ + 1) : ℝ) * ((α i₀ : ℝ) + 1)) =
          (κ i₀ : ℝ) * ((κ i₀ - 1).choose (α i₀) : ℝ) := by exact_mod_cast habs
      calc ((κ i₀).choose (α i₀ + 1) : ℝ) *
            (∏ i ∈ Finset.univ.erase i₀, ((κ' i).choose (α i) : ℝ)) * ((α i₀ : ℝ) + 1)
          = (((κ i₀).choose (α i₀ + 1) : ℝ) * ((α i₀ : ℝ) + 1)) *
              ∏ i ∈ Finset.univ.erase i₀, ((κ' i).choose (α i) : ℝ) := by ring
        _ = (κ i₀ : ℝ) * (((κ i₀ - 1).choose (α i₀) : ℝ) *
              ∏ i ∈ Finset.univ.erase i₀, ((κ' i).choose (α i) : ℝ)) := by rw [habsR]; ring
    have hki₀_ne : (κ i₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : κ i₀ ≠ 0)
    have hp1_ne :
        (∏ i : I, ((κ i).choose (((α + Finsupp.single i₀ 1 : I →₀ ℕ) i)) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.choose_pos (by
        by_cases hi : i = i₀
        · subst hi; simp; omega
        · have hle_i := hα_le i
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hi, add_zero]
          simp only [κ', Function.update_of_ne hi] at hle_i; exact hle_i)).ne'
    have hp2_ne : (∏ i : I, ((κ' i).choose (α i) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.choose_pos (hα_le i)).ne'
    change f.coeff (α + Finsupp.single i₀ 1) /
        ∏ i : I, ((κ i).choose (((α + Finsupp.single i₀ 1 : I →₀ ℕ) i)) : ℝ) =
      (κ i₀ : ℝ)⁻¹ * (f.coeff (α + Finsupp.single i₀ 1) * ((α i₀ : ℝ) + 1) /
        ∏ i : I, ((κ' i).choose (α i) : ℝ))
    have hmul :
        (κ i₀ : ℝ) * (∏ i : I, ((κ' i).choose (α i) : ℝ)) =
          (∏ i : I, ((κ i).choose (((α + Finsupp.single i₀ 1 : I →₀ ℕ) i)) : ℝ)) *
            ((α i₀ : ℝ) + 1) := hprod_eq.symm
    field_simp
    calc f.coeff (α + Finsupp.single i₀ 1) * (κ i₀ : ℝ) *
          ∏ i : I, ((κ' i).choose (α i) : ℝ)
        = f.coeff (α + Finsupp.single i₀ 1) *
            ((κ i₀ : ℝ) * ∏ i : I, ((κ' i).choose (α i) : ℝ)) := by ring
      _ = f.coeff (α + Finsupp.single i₀ 1) *
            ((∏ i : I, ((κ i).choose (((α + Finsupp.single i₀ 1 : I →₀ ℕ) i)) : ℝ)) *
              ((α i₀ : ℝ) + 1)) := by rw [hmul]
      _ = (f.coeff (α + Finsupp.single i₀ 1) *
            ∏ i : I, ((κ i).choose (((α + Finsupp.single i₀ 1 : I →₀ ℕ) i)) : ℝ)) *
              ((α i₀ : ℝ) + 1) := by ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hadd_le1.mp h) hcond), zero_mul]
    symm
    rw [mul_eq_zero]; right
    rw [polarize_def, map_sum, coeff_sum]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [rename_monomial, coeff_monomial]
    refine ite_eq_right_iff.mpr fun hnm ↦ False.elim (hcond ⟨?_, ?_⟩)
    · rw [← hnm]; intro v
      by_cases hv : v ∈ Set.range ι
      · obtain ⟨u, rfl⟩ := hv
        change (Finsupp.mapDomain ι n) (ι u) ≤ (fun _ ↦ 1) (ι u)
        rw [Finsupp.mapDomain_apply_of_injective hι_inj]
        exact mem_finsuppIic.mp hn u
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hv]; exact Nat.zero_le _
    · rw [← hnm]
      exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨u, hu⟩ ↦ hι_ne_w u hu

/-- **Brändén–Huh Polarization Preservation Theorem**: if $f \in \mathbb{R}[x_i : i \in I]$ is
Lorentzian of degree $d$ and satisfies `HasDegBound κ f`, then its polarization `polarize κ f` is
Lorentzian of degree $d$. -/
theorem IsLorentzian.polarize {I : Type*} [Fintype I] (κ : I → ℕ) {d : ℕ}
    {f : MvPolynomial I ℝ} (hf : f.IsLorentzian d) (hb : HasDegBound κ f) :
    (MvPolynomial.polarize κ f).IsLorentzian d := by
  classical
  have hnn_pol : ∀ (μ : I → ℕ) (g : MvPolynomial I ℝ),
      (∀ m, 0 ≤ g.coeff m) → ∀ m, 0 ≤ (MvPolynomial.polarize μ g).coeff m := by
    intro μ g hg m
    rw [coeff_polarize]
    split_ifs
    · exact div_nonneg (hg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    · exact le_rfl
  induction d generalizing f κ with
  | zero =>
    exact isLorentzian_zero_iff.mpr
      ⟨hf.isHomogeneous.polarize κ, hnn_pol κ f hf.coeff_nonneg⟩
  | succ d ih =>
    rcases d with _ | _ | n
    · exact isLorentzian_one_iff.mpr
        ⟨hf.isHomogeneous.polarize κ, hnn_pol κ f hf.coeff_nonneg⟩
    · refine isLorentzian_two_iff_hasLorentzianSignature.mpr
        ⟨hf.isHomogeneous.polarize κ, hnn_pol κ f hf.coeff_nonneg, ?_⟩
      have hHf := (isLorentzian_two_iff.mp hf).2.2.1
      rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
        QuadraticForm.hasLorentzianBound_iff_exists_ker] at hHf ⊢
      obtain ⟨φ, hφ⟩ := hHf
      let L : (PolarizeIdx κ → ℝ) →ₗ[ℝ] (I → ℝ) :=
        { toFun := fun x i ↦ (κ i : ℝ)⁻¹ * ∑ r : Fin (κ i), x ⟨i, r⟩
          map_add' := fun x₁ x₂ ↦ _root_.funext fun i ↦ by
            simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
          map_smul' := fun _ _ ↦ _root_.funext fun _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring }
      refine ⟨φ.comp L, fun x hx ↦ ?_⟩
      have hle_eval : eval x (MvPolynomial.polarize κ f) ≤ eval (L x) f :=
        eval_polarize_deg_two_le κ hf.isHomogeneous hf.coeff_nonneg hb x
      have hQ1 := scalarHessian_toQuadraticForm'_eq_two_mul_eval (hf.isHomogeneous.polarize κ) x
      have hQ2 := scalarHessian_toQuadraticForm'_eq_two_mul_eval hf.isHomogeneous (L x)
      have hker := hφ (L x) hx
      linarith
    · refine isLorentzian_succ_succ_succ_iff.mpr
        ⟨hf.isHomogeneous.polarize κ, isMConvex_polarize_support κ hf.isMConvex_support, fun w ↦ ?_⟩
      rw [pderiv_polarize_eq]
      have hpol_pd :=
        ih (Function.update κ w.1 (κ w.1 - 1)) (hf.pderiv w.1) (hb.pderiv_update w.1)
      exact (hpol_pd.rename _).smul_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))

end Polarization

end MvPolynomial

