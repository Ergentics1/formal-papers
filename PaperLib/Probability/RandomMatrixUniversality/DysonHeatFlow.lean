module

public import PaperLib.Probability.RandomMatrixUniversality.DysonContourDet

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Dyson Heat Flow on Contour Determinants and Continuous Extension

Establishes the Hermitian heat equation `Δ_{Herm} v = 2 N ∂_t v` for `contourDet`
(`contourDet_heat_pde`) via the radial Laplacian of unitarily invariant functions, and constructs
the uniformly bounded, jointly continuous extension `hgDetExt` of `hgDet` to `u ≥ 0` via Gaussian
convolution and Hermite--Genocchi simplex averages (`hgDetExt_of_pos`,
`bound_and_continuous_hgDetExt`, `hgDetExt_zero`), which evaluates to `∏ i, φ (a i)` at `u = 0`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ContDiff ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

namespace ProbabilityTheory

/-! ### Hermitian Radial Laplacian and Contour-Determinant Heat Equation -/

private def diagOfRealCLM (N : ℕ) : (Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ Matrix.diagonal fun j ↦ (x j : ℂ)
      map_add' := fun x y ↦ by ext i j; by_cases h : i = j <;> simp [h]
      map_smul' := fun r x ↦ by ext i j; by_cases h : i = j <;> simp [h] }

private lemma contDiffAt_deriv_one {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (deriv f) x := by
  have h : (deriv f) = fun s ↦ (fderiv ℝ f s) 1 := funext fun s ↦ rfl
  rw [h]
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private lemma iteratedDeriv_two_mul {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    iteratedDeriv 2 (fun s ↦ f s * g s) x =
      f x * iteratedDeriv 2 g x + 2 * deriv f x * deriv g x + iteratedDeriv 2 f x * g x := by
  have h1 : ∀ᶠ s in 𝓝 x, HasDerivAt (fun u ↦ f u * g u) (deriv f s * g s + f s * deriv g s) s := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with s hfs hgs
    exact (hfs.differentiableAt (by norm_num)).hasDerivAt.mul
      (hgs.differentiableAt (by norm_num)).hasDerivAt
  have hdf : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((contDiffAt_deriv_one hf).differentiableAt one_ne_zero).hasDerivAt
  have hdg : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((contDiffAt_deriv_one hg).differentiableAt one_ne_zero).hasDerivAt
  have h2 : HasDerivAt (fun s ↦ deriv f s * g s + f s * deriv g s)
      ((iteratedDeriv 2 f x * g x + deriv f x * deriv g x) +
        (deriv f x * deriv g x + f x * iteratedDeriv 2 g x)) x :=
    (hdf.mul (hg.differentiableAt (by norm_num)).hasDerivAt).add
      ((hf.differentiableAt (by norm_num)).hasDerivAt.mul hdg)
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    (Filter.EventuallyEq.deriv_eq (h1.mono fun _ h ↦ h.deriv)), h2.deriv]; ring

private lemma radial_laplacian_of_unitary_inv {N : ℕ} {f : Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hU : ∀ U : Matrix.unitaryGroup (Fin N) ℂ, ∀ X,
      f ((U : Matrix (Fin N) (Fin N) ℂ) * X * star (U : Matrix (Fin N) (Fin N) ℂ)) = f X)
    {a : Fin N → ℝ} (ha : Function.Injective a)
    (hf : ContDiffAt ℝ 2 f (Matrix.diagonal fun j ↦ (a j : ℂ))) :
    ∑ p : Fin N × Fin N,
        iteratedDeriv 2 (fun s : ℝ ↦
          f (Matrix.diagonal (fun j ↦ (a j : ℂ)) + (s : ℂ) • gueHBasis N p)) 0 =
      ∑ i : Fin N, iteratedDeriv 2 (fun s : ℝ ↦
          f (Matrix.diagonal fun k ↦ (Function.update a i (a i + s) k : ℂ))) 0 +
      2 * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
        (deriv (fun s : ℝ ↦ f (Matrix.diagonal fun k ↦ (Function.update a i (a i + s) k : ℂ))) 0 -
         deriv (fun s : ℝ ↦ f (Matrix.diagonal fun k ↦ (Function.update a j (a j + s) k : ℂ))) 0) /
          (a i - a j) := by
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun j ↦ (a j : ℂ)
  let g : (Fin N → ℝ) → ℝ := fun x ↦ f (diagOfRealCLM N x)
  have hg : ContDiffAt ℝ 2 g a := hf.comp a (diagOfRealCLM N).contDiff.contDiffAt
  have hpart (F : Fin N × Fin N → ℝ) :
      ∑ p : Fin N × Fin N, F p = ∑ i : Fin N, F (i, i) +
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (F (i, j) + F (j, i)) := by
    rw [Fintype.sum_prod_type]
    have hsplit (i : Fin N) : ∑ j : Fin N, F (i, j) =
        F (i, i) + ∑ j ∈ Finset.Ioi i, F (i, j) + ∑ j ∈ Finset.Iio i, F (i, j) := by
      have hu : (Finset.univ : Finset (Fin N)) = insert i (Finset.Ioi i ∪ Finset.Iio i) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
          Finset.mem_Ioi, Finset.mem_Iio, true_iff]
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h]
        · simp
        · simp [h]
      rw [hu, Finset.sum_insert (by simp), Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2))]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : ∑ i : Fin N, ∑ j ∈ Finset.Iio i, F (i, j) =
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, F (j, i) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      exact Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_Ioi.mpr (Finset.mem_Iio.mp (Finset.mem_sigma.mp hp).2)⟩)
        (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; simp_all)
        (fun q hq ↦ ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_Iio.mpr (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hq).2)⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hswap]; ring
  rw [hpart]
  have hdiag (i : Fin N) (s : ℝ) :
      D + (s : ℂ) • gueHBasis N (i, i) =
        Matrix.diagonal fun k ↦ (Function.update a i (a i + s) k : ℂ) := by
    ext p q
    simp only [D, gueHBasis_def, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.of_apply, ↓reduceIte, smul_eq_mul, Function.update_apply]
    by_cases hp : p = i <;> by_cases hq : q = i <;> by_cases hpq : p = q <;>
      simp_all [Complex.ofReal_add]
  have hsym (i j : Fin N) (hij : i < j) (s : ℝ) :
      f (D + (s : ℂ) • gueHBasis N (j, i)) = f (D + (s : ℂ) • gueHBasis N (i, j)) := by
    let w : Fin N → ℂ := fun k ↦ if k = i then Complex.I else 1
    have hWmem : Matrix.diagonal w ∈ Matrix.unitaryGroup (Fin N) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext p q; simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, w]
      by_cases hpq : p = q
      · subst q
        by_cases hpi : p = i
        · subst p; simp [mul_neg, Complex.I_mul_I]
        · simp [hpi]
      · simp [hpq]
    have hconj : Matrix.diagonal w * (D + (s : ℂ) • gueHBasis N (i, j)) *
        star (Matrix.diagonal w) = D + (s : ℂ) • gueHBasis N (j, i) := by
      ext p q
      simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        gueHBasis_def, Matrix.of_apply, hij.ne, hij.ne', hij, not_lt.mpr hij.le, ↓reduceIte,
        smul_eq_mul, Pi.star_apply, D, w]
      by_cases h1 : p = i ∧ q = j
      · rcases h1 with ⟨rfl, rfl⟩; simp [hij.ne, hij.ne']; ring
      · by_cases h2 : p = j ∧ q = i
        · rcases h2 with ⟨rfl, rfl⟩; simp [hij.ne']; ring
        · by_cases hpq : p = q
          · subst hpq; by_cases hpi : p = i
            · simp [hpi, hij.ne]; ring_nf; simp [Complex.I_sq]
            · simp [hpi]
          · simp only [h1, h2, hpq, or_self, ↓reduceIte, add_zero, mul_zero, zero_mul]
    rw [← hconj]; exact hU ⟨Matrix.diagonal w, hWmem⟩ _
  have hoff (i j : Fin N) (hij : i < j) :
      iteratedDeriv 2 (fun s : ℝ ↦ f (D + (s : ℂ) • gueHBasis N (i, j))) 0 =
        (deriv (fun s : ℝ ↦ g (Function.update a i (a i + s))) 0 -
         deriv (fun s : ℝ ↦ g (Function.update a j (a j + s))) 0) / (a i - a j) := by
    let d : ℝ := a i - a j
    have hd : d ≠ 0 := sub_ne_zero.mpr (ha.ne hij.ne)
    let δ : ℝ → ℝ := fun s ↦ (d / 2) * (Real.sqrt (1 + 2 * s ^ 2 / d ^ 2) - 1)
    let v : Fin N → ℝ := Pi.single i 1 - Pi.single j 1
    have hconj_eq (s : ℝ) : f (D + (s : ℂ) • gueHBasis N (i, j)) = g (a + δ s • v) := by
      have harg_pos : 0 < 1 + 2 * s ^ 2 / d ^ 2 := by positivity
      have hR_sq : Real.sqrt (1 + 2 * s ^ 2 / d ^ 2) ^ 2 = 1 + 2 * s ^ 2 / d ^ 2 :=
        Real.sq_sqrt harg_pos.le
      have hδ_sq : δ s * (d + δ s) = s ^ 2 / 2 := by
        dsimp only [δ]
        have hmul : (d / 2) * (Real.sqrt (1 + 2 * s ^ 2 / d ^ 2) - 1) *
            (d + (d / 2) * (Real.sqrt (1 + 2 * s ^ 2 / d ^ 2) - 1)) =
            (d ^ 2 / 4) * (Real.sqrt (1 + 2 * s ^ 2 / d ^ 2) ^ 2 - 1) := by ring
        rw [hmul, hR_sq]; field_simp [hd]; ring
      let u₁ : ℝ := d + δ s
      let u₂ : ℝ := s / Real.sqrt 2
      have hu₁_ne : u₁ ≠ 0 := by
        intro h0
        have hprod : d * u₁ = d ^ 2 / 2 * (Real.sqrt (1 + 2 * s ^ 2 / d ^ 2) + 1) := by
          dsimp only [u₁, δ]; ring
        have hpos : 0 < d ^ 2 / 2 * (Real.sqrt (1 + 2 * s ^ 2 / d ^ 2) + 1) := by
          have : 0 < d ^ 2 := sq_pos_of_ne_zero hd; positivity
        rw [h0, mul_zero] at hprod; linarith
      have hr_pos : 0 < u₁ ^ 2 + u₂ ^ 2 := by positivity
      let r : ℝ := Real.sqrt (u₁ ^ 2 + u₂ ^ 2)
      have hr_ne : r ≠ 0 := Real.sqrt_ne_zero'.mpr hr_pos
      have hr_sq : r ^ 2 = u₁ * (d + 2 * δ s) := by
        rw [Real.sq_sqrt hr_pos.le]
        have hu₂_sq : u₂ ^ 2 = s ^ 2 / 2 := by
          dsimp only [u₂]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hu₂_sq]; dsimp only [u₁]; linear_combination -hδ_sq
      let c : ℝ := u₁ / r
      let sn : ℝ := u₂ / r
      have hcsn : c ^ 2 + sn ^ 2 = 1 := by
        dsimp only [c, sn]; rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hr_pos.le,
          div_self hr_pos.ne']
      let Q : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun p q ↦
        if p = i ∧ q = i then (c : ℂ) else if p = i ∧ q = j then -(sn : ℂ)
        else if p = j ∧ q = i then (sn : ℂ) else if p = j ∧ q = j then (c : ℂ)
        else if p = q then 1 else 0
      have hQ_zero_ij {p k : Fin N} (hp : p = i ∨ p = j) (hki : k ≠ i) (hkj : k ≠ j) :
          Q p k = 0 := by
        rcases hp with rfl | rfl <;> simp [Q, hki, hkj, hki.symm, hkj.symm]
      have hQ_zero_oth {p k : Fin N} (hpi : p ≠ i) (hpj : p ≠ j) (hkp : k ≠ p) :
          Q p k = 0 := by simp [Q, hpi, hpj, hkp.symm]
      have hQmem : Q ∈ Matrix.unitaryGroup (Fin N) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]; ext p q
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.one_apply]
        by_cases hpi : p = i
        · subst p
          rw [Finset.sum_eq_add i j hij.ne
            (fun k _ ⟨hk1, hk2⟩ ↦ by rw [hQ_zero_ij (Or.inl rfl) hk1 hk2, zero_mul])
            (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
          by_cases hqi : q = i
          · subst q; simp [Q, hij.ne']
            have hC := congr_arg ((↑) : ℝ → ℂ) hcsn; push_cast at hC; linear_combination hC
          · by_cases hqj : q = j
            · subst q; simp [Q, hij.ne, hij.ne']; ring
            · simp [Q, hqi, hqj, hij.ne, hij.ne', Ne.symm hqi]
        · by_cases hpj : p = j
          · subst p
            rw [Finset.sum_eq_add i j hij.ne
              (fun k _ ⟨hk1, hk2⟩ ↦ by rw [hQ_zero_ij (Or.inr rfl) hk1 hk2, zero_mul])
              (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
            by_cases hqi : q = i
            · subst q; simp [Q, hij.ne, hij.ne']; ring
            · by_cases hqj : q = j
              · subst q; simp [Q, hij.ne, hij.ne']
                have hC := congr_arg ((↑) : ℝ → ℂ) hcsn; push_cast at hC; linear_combination hC
              · simp [Q, hqi, hqj, hij.ne, hij.ne', Ne.symm hqj]
          · rw [Finset.sum_eq_single p
              (fun k _ hkp ↦ by rw [hQ_zero_oth hpi hpj hkp, zero_mul])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            by_cases hpq : p = q
            · subst q; simp [Q, hpi, hpj]
            · simp [Q, hpi, hpj, hpq, Ne.symm hpq]
      have hQconj : Q * diagOfRealCLM N (a + δ s • v) * star Q =
          D + (s : ℂ) • gueHBasis N (i, j) := by
        have hx_i : (a + δ s • v) i = a i + δ s := by simp [v, hij.ne]
        have hx_j : (a + δ s • v) j = a j - δ s := by simp [v, hij.ne']; ring
        have hx_o (k : Fin N) (hki : k ≠ i) (hkj : k ≠ j) : (a + δ s • v) k = a k := by
          simp [v, hki, hkj]
        have hdiag_i : c ^ 2 * (a i + δ s) + sn ^ 2 * (a j - δ s) = a i := by
          have : r ^ 2 * (c ^ 2 * (a i + δ s) + sn ^ 2 * (a j - δ s) - a i) = 0 := by
            have hu₂_sq : u₂ ^ 2 = s ^ 2 / 2 := by
              dsimp only [u₂]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            have h1 : r ^ 2 * c ^ 2 = u₁ ^ 2 := by dsimp only [c]; field_simp [hr_ne]
            have h2 : r ^ 2 * sn ^ 2 = u₂ ^ 2 := by dsimp only [sn]; field_simp [hr_ne]
            calc r ^ 2 * (c ^ 2 * (a i + δ s) + sn ^ 2 * (a j - δ s) - a i)
                = (r ^ 2 * c ^ 2) * (a i + δ s) + (r ^ 2 * sn ^ 2) * (a j - δ s) -
                    r ^ 2 * a i := by ring
              _ = u₁ ^ 2 * (a i + δ s) + (s ^ 2 / 2) * (a j - δ s) - u₁ * (d + 2 * δ s) * a i := by
                  rw [h1, h2, hu₂_sq, hr_sq]
              _ = 0 := by dsimp only [u₁, d]; linear_combination -(a j - δ s) * hδ_sq
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hr_ne))
        have hdiag_j : sn ^ 2 * (a i + δ s) + c ^ 2 * (a j - δ s) = a j := by
          linear_combination (a i + a j) * hcsn - hdiag_i
        have hoff_ij : c * sn * ((a i + δ s) - (a j - δ s)) = s * (Real.sqrt 2)⁻¹ := by
          have h1 : c * sn * ((a i + δ s) - (a j - δ s)) =
              (u₁ * u₂ * (d + 2 * δ s)) / r ^ 2 := by
            dsimp only [c, sn, d]; field_simp [hr_ne]; ring
          rw [h1, hr_sq]
          have hd2 : d + 2 * δ s ≠ 0 := by
            have : d + 2 * δ s = d * Real.sqrt (1 + 2 * s ^ 2 / d ^ 2) := by dsimp only [δ]; ring
            rw [this]; exact mul_ne_zero hd (Real.sqrt_ne_zero'.mpr harg_pos)
          dsimp only [u₂]; field_simp [hu₁_ne, hd2]
        ext p q
        have hdiag_val : diagOfRealCLM N (a + δ s • v) =
            Matrix.diagonal (fun k ↦ ((a + δ s • v) k : ℂ)) := rfl
        rw [hdiag_val, Matrix.mul_apply]
        simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, gueHBasis_def,
          Matrix.of_apply, D, hij.ne, hij, ↓reduceIte, smul_eq_mul]
        by_cases hpi : p = i
        · subst p
          rw [Finset.sum_eq_add i j hij.ne
            (fun k _ ⟨hk1, hk2⟩ ↦ by rw [hQ_zero_ij (Or.inl rfl) hk1 hk2, zero_mul, zero_mul])
            (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
          rw [hx_i, hx_j]
          by_cases hqi : q = i
          · subst q; simp [Q, hij.ne']; simp only [hij.ne, ↓reduceIte, add_zero]
            have hC := congr_arg ((↑) : ℝ → ℂ) hdiag_i; push_cast at hC; linear_combination hC
          · by_cases hqj : q = j
            · subst q; simp [Q, hij.ne', Complex.ofReal_inv]
              simp only [hij.ne, ↓reduceIte, zero_add]
              have hC := congr_arg ((↑) : ℝ → ℂ) hoff_ij; push_cast at hC; linear_combination hC
            · simp [Q, hqi, hqj, hij.ne, hij.ne', Ne.symm hqi]
        · by_cases hpj : p = j
          · subst p
            rw [Finset.sum_eq_add i j hij.ne
              (fun k _ ⟨hk1, hk2⟩ ↦ by rw [hQ_zero_ij (Or.inr rfl) hk1 hk2, zero_mul, zero_mul])
              (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
            rw [hx_i, hx_j]
            by_cases hqi : q = i
            · subst q; simp [Q, hij.ne, hij.ne', Complex.ofReal_inv]
              have hC := congr_arg ((↑) : ℝ → ℂ) hoff_ij; push_cast at hC; linear_combination hC
            · by_cases hqj : q = j
              · subst q; simp [Q, hij.ne, hij.ne']
                have hC := congr_arg ((↑) : ℝ → ℂ) hdiag_j; push_cast at hC; linear_combination hC
              · simp [Q, hqi, hqj, hij.ne, hij.ne', Ne.symm hqj]
          · rw [Finset.sum_eq_single p
              (fun k _ hkp ↦ by rw [hQ_zero_oth hpi hpj hkp, zero_mul, zero_mul])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            rw [hx_o p hpi hpj]
            by_cases hpq : p = q
            · subst q; simp [Q, hpi, hpj]
            · simp [Q, hpi, hpj, hpq, Ne.symm hpq]
      rw [← hQconj]; exact hU ⟨Q, hQmem⟩ _
    simp_rw [hconj_eq]
    let φ₁ : ℝ → ℝ := fun u ↦ g (a + u • v)
    have hφ₁ : ContDiffAt ℝ 2 φ₁ 0 := by
      have hlin : ContDiff ℝ 2 (fun u : ℝ ↦ a + u • v) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have hg0 : ContDiffAt ℝ 2 g (a + (0 : ℝ) • v) := by simpa using hg
      exact ContDiffAt.comp (f := fun u : ℝ ↦ a + u • v) (g := g) (0 : ℝ) hg0 hlin.contDiffAt
    have hδ0 : δ 0 = 0 := by simp [δ]
    have hδ' (s : ℝ) : HasDerivAt δ (s / (d * Real.sqrt (1 + 2 * s ^ 2 / d ^ 2))) s := by
      have harg_pos : 0 < 1 + 2 * s ^ 2 / d ^ 2 := by positivity
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 + 2 * u ^ 2 / d ^ 2) (4 * s / d ^ 2) s :=
        (((((hasDerivAt_id s).pow 2).const_mul (2 : ℝ)).div_const (d ^ 2)).const_add 1).congr_deriv
          (by simp only [id_eq]; ring)
      have h2 := ((h1.sqrt harg_pos.ne').sub_const 1).const_mul (d / 2)
      refine h2.congr_deriv ?_
      have hsq : Real.sqrt (1 + 2 * s ^ 2 / d ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr harg_pos
      field_simp [hd, hsq]; ring
    have hδ'' : HasDerivAt (fun s : ℝ ↦ s / (d * Real.sqrt (1 + 2 * s ^ 2 / d ^ 2))) (1 / d) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ d * Real.sqrt (1 + 2 * s ^ 2 / d ^ 2)) 0 0 := by
        have harg : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s ^ 2 / d ^ 2) 0 0 :=
          (((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (2 : ℝ)).div_const (d ^ 2)).const_add 1
            ).congr_deriv (by simp only [id_eq]; ring)
        have hsq := (harg.sqrt (by norm_num : (1 : ℝ) + 2 * 0 ^ 2 / d ^ 2 ≠ 0)).const_mul d
        exact hsq.congr_deriv (by ring)
      have hdiv := (hasDerivAt_id (0 : ℝ)).div h1 (by simp [hd])
      exact hdiv.congr_deriv (by simp; field_simp [hd])
    have hfirst : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun u ↦ φ₁ (δ u))
        (deriv φ₁ (δ s) * (s / (d * Real.sqrt (1 + 2 * s ^ 2 / d ^ 2)))) s := by
      have hcontδ : ContinuousAt δ 0 := (hδ' 0).continuousAt
      have hev0 : ∀ᶠ u in 𝓝 (δ 0), DifferentiableAt ℝ φ₁ u := by
        rw [hδ0]; exact (hφ₁.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt (by norm_num)
      filter_upwards [hcontδ.eventually hev0] with s hs
      exact hs.hasDerivAt.comp s (hδ' s)
    have hcomp_d : DifferentiableAt ℝ (fun s ↦ deriv φ₁ (δ s)) 0 := by
      have h1 : DifferentiableAt ℝ (deriv φ₁) (δ 0) := by
        rw [hδ0]; exact (contDiffAt_deriv_one hφ₁).differentiableAt one_ne_zero
      exact h1.comp 0 (hδ' 0).differentiableAt
    have hsec : HasDerivAt (fun s ↦ deriv φ₁ (δ s) * (s / (d * Real.sqrt (1 + 2 * s ^ 2 / d ^ 2))))
        (deriv φ₁ 0 / d) 0 := by
      refine (hcomp_d.hasDerivAt.mul hδ'').congr_deriv ?_
      simp [hδ0, div_eq_mul_inv]
    have hderiv_φ₁ : deriv φ₁ 0 =
        deriv (fun s : ℝ ↦ g (Function.update a i (a i + s))) 0 -
        deriv (fun s : ℝ ↦ g (Function.update a j (a j + s))) 0 := by
      have hg_diff := (hg.differentiableAt (by norm_num)).hasFDerivAt
      have hupd (k : Fin N) : HasDerivAt (fun s : ℝ ↦ Function.update a k (a k + s))
          (Pi.single k (1 : ℝ)) 0 := by
        have hrew : (fun s : ℝ ↦ Function.update a k (a k + s)) =
            fun s ↦ a + s • Pi.single k (1 : ℝ) := by
          ext s m; by_cases hm : m = k <;> simp [hm]
        rw [hrew]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add a
      have h0 : HasDerivAt φ₁ (fderiv ℝ g a v) 0 := by
        have hlin : HasDerivAt (fun u : ℝ ↦ a + u • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
        have hg0 : HasFDerivAt g (fderiv ℝ g a) (a + (0 : ℝ) • v) := by simpa using hg_diff
        exact hg0.comp_hasDerivAt 0 hlin
      have hi_d : HasDerivAt (fun s : ℝ ↦ g (Function.update a i (a i + s)))
          (fderiv ℝ g a (Pi.single i 1)) 0 := by
        have hgi : HasFDerivAt g (fderiv ℝ g a) (Function.update a i (a i + 0)) := by
          simpa using hg_diff
        exact hgi.comp_hasDerivAt 0 (hupd i)
      have hj_d : HasDerivAt (fun s : ℝ ↦ g (Function.update a j (a j + s)))
          (fderiv ℝ g a (Pi.single j 1)) 0 := by
        have hgj : HasFDerivAt g (fderiv ℝ g a) (Function.update a j (a j + 0)) := by
          simpa using hg_diff
        exact hgj.comp_hasDerivAt 0 (hupd j)
      have hmap : fderiv ℝ g a v = fderiv ℝ g a (Pi.single i 1) - fderiv ℝ g a (Pi.single j 1) :=
        map_sub _ _ _
      rw [h0.deriv, hmap, hi_d.deriv, hj_d.deriv]
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      (Filter.EventuallyEq.deriv_eq (hfirst.mono fun _ h ↦ h.deriv)), hsec.deriv, hderiv_φ₁]
  have hg_eq (x : Fin N → ℝ) : g x = f (Matrix.diagonal fun k ↦ (x k : ℂ)) := rfl
  simp_rw [hg_eq] at hoff
  dsimp only [D] at hdiag hsym hoff
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦
      congr_arg (fun F ↦ iteratedDeriv 2 F 0) (funext fun s ↦ congr_arg f (hdiag i s))
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    simp_rw [hsym i j hij]
    rw [hoff i j hij]; ring

private lemma deriv_and_iteratedDeriv_two_prod_one_add {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (c : ι → ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∏ j ∈ S, (1 + c j * s)) (∑ j ∈ S, c j) 0 ∧
    iteratedDeriv 2 (fun s : ℝ ↦ ∏ j ∈ S, (1 + c j * s)) 0 =
      ∑ j ∈ S, ∑ k ∈ S.erase j, c j * c k := by
  induction S using Finset.induction with
  | empty =>
    refine ⟨by simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ), ?_⟩
    simp only [Finset.prod_empty, Finset.sum_empty]
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const]
  | @insert a S ha ih =>
    have hfa : ContDiffAt ℝ 2 (fun s : ℝ ↦ 1 + c a * s) 0 :=
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
    have hfS : ContDiffAt ℝ 2 (fun s : ℝ ↦ ∏ j ∈ S, (1 + c j * s)) 0 :=
      (contDiff_prod fun j _ ↦ contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
    have hda : HasDerivAt (fun s : ℝ ↦ 1 + c a * s) (c a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (c a)).const_add 1
    have hrew : (fun s : ℝ ↦ ∏ j ∈ insert a S, (1 + c j * s)) =
        fun s ↦ (1 + c a * s) * ∏ j ∈ S, (1 + c j * s) := by
      ext s; exact Finset.prod_insert ha
    rw [hrew]
    refine ⟨?_, ?_⟩
    · refine (hda.mul ih.1).congr_deriv ?_
      rw [Finset.sum_insert ha]; simp
    · rw [iteratedDeriv_two_mul hfa hfS, hda.deriv, ih.1.deriv, ih.2]
      have hda2 : iteratedDeriv 2 (fun s : ℝ ↦ 1 + c a * s) 0 = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have : deriv (fun s : ℝ ↦ 1 + c a * s) = fun _ ↦ c a := funext fun s ↦ by
          exact (((hasDerivAt_id s).const_mul (c a)).const_add 1).deriv.trans (by simp)
        rw [this, deriv_const]
      rw [hda2, Finset.sum_insert ha, Finset.erase_insert ha]
      have hsum : ∑ j ∈ S, ∑ k ∈ (insert a S).erase j, c j * c k =
          ∑ j ∈ S, (c j * c a + ∑ k ∈ S.erase j, c j * c k) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
        rw [Finset.erase_insert_of_ne hja.symm, Finset.sum_insert (by simp [ha])]
      rw [hsum, Finset.sum_add_distrib, Finset.mul_sum]
      simp only [mul_zero, add_zero, one_mul, Finset.prod_const_one]
      have hcomm : ∑ j ∈ S, c j * c a = ∑ k ∈ S, c a * c k :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      have h2sum : ∑ j ∈ S, 2 * c a * c j = 2 * ∑ k ∈ S, c a * c k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcomm, Finset.mul_sum, h2sum]; linarith

private lemma vandermonde_harmonic {N : ℕ} {a : Fin N → ℝ} (ha : Function.Injective a) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
      (a i - a j)⁻¹ * (a i - a k)⁻¹ = 0 := by
  let T : Finset (Fin N × Fin N × Fin N) :=
    Finset.univ.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  have hrew : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
      (a i - a j)⁻¹ * (a i - a k)⁻¹ = ∑ t ∈ T, (a t.1 - a t.2.1)⁻¹ * (a t.1 - a t.2.2)⁻¹ := by
    have h1 : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        (a i - a j)⁻¹ * (a i - a k)⁻¹ =
        ∑ j : Fin N, ∑ k : Fin N, if i ≠ j ∧ i ≠ k ∧ j ≠ k then
          (a i - a j)⁻¹ * (a i - a k)⁻¹ else 0 := fun i ↦ by
      have hsub (j : Fin N) :
          (∑ k : Fin N, if i ≠ j ∧ i ≠ k ∧ j ≠ k then
              (a i - a j)⁻¹ * (a i - a k)⁻¹ else 0) =
          if i ≠ j then ∑ k ∈ (Finset.univ.erase i).erase j,
              (a i - a j)⁻¹ * (a i - a k)⁻¹ else 0 := by
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            and_true]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Ne.symm h2, Ne.symm h1⟩,
            fun ⟨h1, h2⟩ ↦ ⟨Ne.symm h2, Ne.symm h1⟩⟩
      simp_rw [hsub]; rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp [ne_comm]
    simp_rw [h1, ← Fintype.sum_prod_type', ← Finset.sum_filter]; rfl
  rw [hrew]
  let rot : Fin N × Fin N × Fin N → Fin N × Fin N × Fin N := fun t ↦ (t.2.1, t.2.2, t.1)
  have hrot (f : Fin N × Fin N × Fin N → ℝ) : ∑ t ∈ T, f (rot t) = ∑ t ∈ T, f t :=
    Finset.sum_bij (fun t _ ↦ rot t)
      (fun t ht ↦ by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, rot] at ht ⊢; tauto)
      (fun t₁ _ t₂ _ h ↦ by
        rcases t₁ with ⟨a1, b1, c1⟩; rcases t₂ with ⟨a2, b2, c2⟩; simp_all [rot])
      (fun t ht ↦ ⟨(t.2.2, t.1, t.2.1), by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; tauto, rfl⟩)
      (fun _ _ ↦ rfl)
  have h3 : 3 * ∑ t ∈ T, (a t.1 - a t.2.1)⁻¹ * (a t.1 - a t.2.2)⁻¹ = 0 := by
    have h1 := hrot (fun t ↦ (a t.1 - a t.2.1)⁻¹ * (a t.1 - a t.2.2)⁻¹)
    have h2 := hrot (fun t ↦ (a (rot t).1 - a (rot t).2.1)⁻¹ * (a (rot t).1 - a (rot t).2.2)⁻¹)
    calc 3 * ∑ t ∈ T, (a t.1 - a t.2.1)⁻¹ * (a t.1 - a t.2.2)⁻¹
        = ∑ t ∈ T, ((a t.1 - a t.2.1)⁻¹ * (a t.1 - a t.2.2)⁻¹ +
            (a t.2.1 - a t.2.2)⁻¹ * (a t.2.1 - a t.1)⁻¹ +
            (a t.2.2 - a t.1)⁻¹ * (a t.2.2 - a t.2.1)⁻¹) := by
          simp only [Finset.sum_add_distrib]; dsimp only [rot] at h1 h2; linarith
      _ = ∑ t ∈ T, (0 : ℝ) := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          have h12 : a t.1 - a t.2.1 ≠ 0 := sub_ne_zero.mpr (ha.ne ht.1)
          have h23 : a t.2.1 - a t.2.2 ≠ 0 := sub_ne_zero.mpr (ha.ne ht.2.2)
          have h31 : a t.2.2 - a t.1 ≠ 0 := sub_ne_zero.mpr (ha.ne ht.2.1.symm)
          have h13 : a t.1 - a t.2.2 ≠ 0 := sub_ne_zero.mpr (ha.ne ht.2.1)
          have h21 : a t.2.1 - a t.1 ≠ 0 := sub_ne_zero.mpr (ha.ne ht.1.symm)
          have h32 : a t.2.2 - a t.2.1 ≠ 0 := sub_ne_zero.mpr (ha.ne ht.2.2.symm)
          field_simp [h12, h23, h31, h13, h21, h32]; ring
      _ = 0 := Finset.sum_const_zero
  linarith

private lemma vandermonde_heat_pde_radial {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t)
    {a : Fin N → ℝ} (ha : Function.Injective a) :
    ∑ i : Fin N, iteratedDeriv 2 (fun s : ℝ ↦ hgDet φ N t (Function.update a i (a i + s))) 0 +
      2 * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
        (deriv (fun s : ℝ ↦ hgDet φ N t (Function.update a i (a i + s))) 0 -
         deriv (fun s : ℝ ↦ hgDet φ N t (Function.update a j (a j + s))) 0) / (a i - a j) =
      2 * (N : ℝ) * deriv (fun s : ℝ ↦ hgDet φ N s a) t := by
  let Δ : (Fin N → ℝ) → ℝ := fun x ↦ (Matrix.vandermonde x).det
  let m : Fin N → ℝ → ℝ → ℝ := fun k s u ↦ (heatMoment φ N k s (u : ℂ)).re
  let F : ℝ → (Fin N → ℝ) → ℝ := fun s x ↦ (Matrix.of fun k j : Fin N ↦ m k s (x j)).det
  have hΔa : Δ a ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr ha
  have hΔ_upd (i : Fin N) (s : ℝ) :
      Δ (Function.update a i (a i + s)) =
        Δ a * ∏ j ∈ Finset.univ.erase i, (1 + (a i - a j)⁻¹ * s) := by
    simp only [Δ, Matrix.det_vandermonde]
    have hfactor (p : Fin N) (q : Fin N) (hpq : p < q) :
        Function.update a i (a i + s) q - Function.update a i (a i + s) p =
          (a q - a p) * (if q = i then 1 + (a i - a p)⁻¹ * s
            else if p = i then 1 + (a i - a q)⁻¹ * s else 1) := by
      by_cases hqi : q = i
      · subst hqi; have hpi : p ≠ q := hpq.ne
        have hne : a q - a p ≠ 0 := sub_ne_zero.mpr (ha.ne hpi.symm)
        simp [hpi]; field_simp [hne]; ring
      · by_cases hpi : p = i
        · subst hpi; have hne : a p - a q ≠ 0 := sub_ne_zero.mpr (ha.ne hpq.ne)
          simp [hqi]; field_simp [hne]; ring
        · simp [hqi, hpi]
    have hprod_eq : ∏ p : Fin N, ∏ q ∈ Finset.Ioi p,
          (Function.update a i (a i + s) q - Function.update a i (a i + s) p) =
        (∏ p : Fin N, ∏ q ∈ Finset.Ioi p, (a q - a p)) *
        (∏ p : Fin N, ∏ q ∈ Finset.Ioi p,
          if q = i then 1 + (a i - a p)⁻¹ * s
          else if p = i then 1 + (a i - a q)⁻¹ * s else 1) := by
      simp_rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun q hq ↦
        hfactor p q (Finset.mem_Ioi.mp hq)
    rw [hprod_eq]; congr 1
    have hsplit : (∏ p : Fin N, ∏ q ∈ Finset.Ioi p,
          if q = i then 1 + (a i - a p)⁻¹ * s
          else if p = i then 1 + (a i - a q)⁻¹ * s else 1) =
        (∏ p ∈ Finset.Iio i, (1 + (a i - a p)⁻¹ * s)) *
        (∏ q ∈ Finset.Ioi i, (1 + (a i - a q)⁻¹ * s)) := by
      have hinner (p : Fin N) :
          (∏ q ∈ Finset.Ioi p,
            if q = i then 1 + (a i - a p)⁻¹ * s
            else if p = i then 1 + (a i - a q)⁻¹ * s else 1) =
          if p < i then 1 + (a i - a p)⁻¹ * s
          else if p = i then ∏ q ∈ Finset.Ioi i, (1 + (a i - a q)⁻¹ * s) else 1 := by
        rcases lt_trichotomy p i with hpi | rfl | hip
        · simp only [hpi, ↓reduceIte]
          rw [Finset.prod_eq_single i (fun q _ hqi ↦ by simp [hqi, hpi.ne])
            (fun h ↦ absurd (Finset.mem_Ioi.mpr hpi) h)]; simp
        · simp only [lt_irrefl, ↓reduceIte]
          refine Finset.prod_congr rfl fun q hq ↦ by simp [(Finset.mem_Ioi.mp hq).ne']
        · simp only [not_lt.mpr hip.le, hip.ne', ↓reduceIte]
          exact Finset.prod_eq_one fun q hq ↦ by
            have hqi : q ≠ i := (hip.trans (Finset.mem_Ioi.mp hq)).ne'
            simp [hqi]
      simp_rw [hinner]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [lt_irrefl, ↓reduceIte]
      rw [mul_comm]; congr 1
      have hrew_p : ∀ p ∈ Finset.univ.erase i,
          (if p < i then 1 + (a i - a p)⁻¹ * s
            else if p = i then ∏ q ∈ Finset.Ioi i, (1 + (a i - a q)⁻¹ * s) else 1) =
          if p < i then 1 + (a i - a p)⁻¹ * s else 1 := fun p hp ↦ by
        simp [(Finset.mem_erase.mp hp).1]
      rw [Finset.prod_congr rfl hrew_p, ← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext p; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_Iio]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
    rw [hsplit, ← Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2))]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
      Finset.mem_univ, and_true]; exact ne_iff_lt_or_gt.symm
  have hF_eq (i : Fin N) : ∀ᶠ s in 𝓝 (0 : ℝ),
      F t (Function.update a i (a i + s)) =
        Δ (Function.update a i (a i + s)) * hgDet φ N t (Function.update a i (a i + s)) := by
    have hcont : Continuous fun s : ℝ ↦ Δ (Function.update a i (a i + s)) := by
      simp_rw [hΔ_upd]
      have hcd : ContDiff ℝ 1 (fun s : ℝ ↦
          Δ a * ∏ j ∈ Finset.univ.erase i, (1 + (a i - a j)⁻¹ * s)) :=
        contDiff_const.mul (contDiff_prod fun j _ ↦
          contDiff_const.add (contDiff_const.mul contDiff_id))
      exact hcd.continuous
    have hne : ∀ᶠ s in 𝓝 (0 : ℝ), Δ (Function.update a i (a i + s)) ≠ 0 :=
      (isOpen_ne.preimage hcont).mem_nhds (by simpa using hΔa)
    filter_upwards [hne] with s hs
    have hinj : Function.Injective (Function.update a i (a i + s)) :=
      Matrix.det_vandermonde_ne_zero_iff.mp hs
    rw [hgDet_eq_det_div_vandermonde hφ.continuous hsupp t hinj, mul_div_cancel₀ _ hs]
  have hg_cd (i : Fin N) :
      ContDiffAt ℝ 2 (fun s : ℝ ↦ hgDet φ N t (Function.update a i (a i + s))) 0 := by
    have hF_cd : ContDiff ℝ 2 (fun s : ℝ ↦ F t (Function.update a i (a i + s))) := by
      simp_rw [F, Matrix.det_apply', Matrix.of_apply]
      refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun j _ ↦ ?_)
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self]
        exact ((contDiff_heatMoment_re hφ.continuous hsupp N (σ j) t).of_le (by simp)).comp
          (contDiff_const.add contDiff_id)
      · simp only [Function.update_of_ne hji]; exact contDiff_const
    have hΔ_cd : ContDiff ℝ 2 (fun s : ℝ ↦ Δ (Function.update a i (a i + s))) := by
      simp_rw [hΔ_upd]
      exact contDiff_const.mul (contDiff_prod fun j _ ↦
        contDiff_const.add (contDiff_const.mul contDiff_id))
    have hq : ContDiffAt ℝ 2 (fun s : ℝ ↦ F t (Function.update a i (a i + s)) /
        Δ (Function.update a i (a i + s))) 0 :=
      hF_cd.contDiffAt.div hΔ_cd.contDiffAt (by simpa using hΔa)
    refine hq.congr_of_eventuallyEq ?_
    have hne : ∀ᶠ s in 𝓝 (0 : ℝ), Δ (Function.update a i (a i + s)) ≠ 0 :=
      (isOpen_ne.preimage hΔ_cd.continuous).mem_nhds (by simpa using hΔa)
    filter_upwards [hF_eq i, hne] with s h1 h2
    rw [h1, mul_div_cancel_left₀ _ h2]
  have hway1 : ∑ i : Fin N, iteratedDeriv 2 (fun s : ℝ ↦ F t (Function.update a i (a i + s))) 0 =
      Δ a * (∑ i : Fin N,
          iteratedDeriv 2 (fun s : ℝ ↦ hgDet φ N t (Function.update a i (a i + s))) 0 +
        2 * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
          (deriv (fun s : ℝ ↦ hgDet φ N t (Function.update a i (a i + s))) 0 -
           deriv (fun s : ℝ ↦ hgDet φ N t (Function.update a j (a j + s))) 0) / (a i - a j)) := by
    have hterm (i : Fin N) :
        iteratedDeriv 2 (fun s : ℝ ↦ F t (Function.update a i (a i + s))) 0 =
          Δ a * iteratedDeriv 2 (fun s : ℝ ↦ hgDet φ N t (Function.update a i (a i + s))) 0 +
          2 * (Δ a * ∑ j ∈ Finset.univ.erase i, (a i - a j)⁻¹) *
            deriv (fun s : ℝ ↦ hgDet φ N t (Function.update a i (a i + s))) 0 +
          (Δ a * ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
            (a i - a j)⁻¹ * (a i - a k)⁻¹) * hgDet φ N t a := by
      have hΔ_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ Δ (Function.update a i (a i + s))) 0 := by
        simp_rw [hΔ_upd]
        exact (contDiff_const.mul (contDiff_prod fun j _ ↦
          contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt
      rw [Filter.EventuallyEq.iteratedDeriv_eq 2 (hF_eq i), iteratedDeriv_two_mul hΔ_cd (hg_cd i)]
      have hp := deriv_and_iteratedDeriv_two_prod_one_add (Finset.univ.erase i)
        (fun j ↦ (a i - a j)⁻¹)
      have hΔ0 : Δ (Function.update a i (a i + 0)) = Δ a := by simp
      have hΔ1 : deriv (fun s : ℝ ↦ Δ (Function.update a i (a i + s))) 0 =
          Δ a * ∑ j ∈ Finset.univ.erase i, (a i - a j)⁻¹ := by
        simp_rw [hΔ_upd]; exact (hp.1.const_mul (Δ a)).deriv
      have hΔ2 : iteratedDeriv 2 (fun s : ℝ ↦ Δ (Function.update a i (a i + s))) 0 =
          Δ a * ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
            (a i - a j)⁻¹ * (a i - a k)⁻¹ := by
        simp_rw [hΔ_upd]; rw [iteratedDeriv_const_mul_field, hp.2]
      rw [hΔ0, hΔ1, hΔ2]; simp
    simp_rw [hterm, Finset.sum_add_distrib]
    have hharm : ∑ i : Fin N, (Δ a * ∑ j ∈ Finset.univ.erase i,
        ∑ k ∈ (Finset.univ.erase i).erase j, (a i - a j)⁻¹ * (a i - a k)⁻¹) *
        hgDet φ N t a = 0 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, vandermonde_harmonic ha, mul_zero, zero_mul]
    rw [hharm, add_zero]
    have hdrift : ∑ i : Fin N, (∑ j ∈ Finset.univ.erase i, (a i - a j)⁻¹) *
          deriv (fun s : ℝ ↦ hgDet φ N t (Function.update a i (a i + s))) 0 =
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
          (deriv (fun s : ℝ ↦ hgDet φ N t (Function.update a i (a i + s))) 0 -
           deriv (fun s : ℝ ↦ hgDet φ N t (Function.update a j (a j + s))) 0) / (a i - a j) := by
      let dg : Fin N → ℝ := fun i ↦
        deriv (fun s : ℝ ↦ hgDet φ N t (Function.update a i (a i + s))) 0
      change ∑ i : Fin N, (∑ j ∈ Finset.univ.erase i, (a i - a j)⁻¹) * dg i =
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (dg i - dg j) / (a i - a j)
      have hsplit (i : Fin N) : (∑ j ∈ Finset.univ.erase i, (a i - a j)⁻¹) * dg i =
          (∑ j ∈ Finset.Ioi i, dg i / (a i - a j)) + (∑ j ∈ Finset.Iio i, dg i / (a i - a j)) := by
        have hu : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
          ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_Ioi, Finset.mem_Iio]; exact ne_iff_lt_or_gt.trans or_comm
        rw [hu, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
          lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)), add_mul,
          Finset.sum_mul, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hswap : ∑ i : Fin N, ∑ j ∈ Finset.Iio i, dg i / (a i - a j) =
          ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, -(dg j / (a i - a j)) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
          (fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_Ioi.mpr (Finset.mem_Iio.mp (Finset.mem_sigma.mp hp).2)⟩)
          (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; simp_all)
          (fun q hq ↦ ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_Iio.mpr (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hq).2)⟩, rfl⟩)
          (fun p _ ↦ by simp only; rw [← neg_div_neg_eq]; ring)
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hfactor : ∑ i : Fin N, 2 * (Δ a * ∑ j ∈ Finset.univ.erase i, (a i - a j)⁻¹) *
        deriv (fun s : ℝ ↦ hgDet φ N t (Function.update a i (a i + s))) 0 =
        Δ a * (2 * ∑ i : Fin N, (∑ j ∈ Finset.univ.erase i, (a i - a j)⁻¹) *
          deriv (fun s : ℝ ↦ hgDet φ N t (Function.update a i (a i + s))) 0) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfactor, hdrift, ← Finset.mul_sum, ← mul_add]
  have hway2 : ∑ i : Fin N, iteratedDeriv 2 (fun s : ℝ ↦ F t (Function.update a i (a i + s))) 0 =
      2 * (N : ℝ) * (Δ a * deriv (fun s : ℝ ↦ hgDet φ N s a) t) := by
    have hm_t (k : Fin N) (u : ℝ) : DifferentiableAt ℝ (fun s : ℝ ↦ m k s u) t := by
      have hcd : ContDiffOn ℝ 2 (fun s : ℝ ↦ heatMoment φ N k s (u : ℂ)) (Set.Ioi (0 : ℝ)) :=
        (contDiffOn_heatMoment hφ hsupp hN k).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn
          fun s hs ↦ Set.mk_mem_prod hs (Set.mem_univ _)
      exact (Complex.reCLM.contDiff.comp_contDiffOn hcd).contDiffAt
        (isOpen_Ioi.mem_nhds ht) |>.differentiableAt (by norm_num)
    have hdt_F : HasDerivAt (fun s : ℝ ↦ F s a)
        (∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
          ∑ i : Fin N, (∏ j ∈ Finset.univ.erase i, m (σ j) t (a j)) *
            deriv (fun s : ℝ ↦ m (σ i) s (a i)) t) t := by
      have hrew : (fun s : ℝ ↦ F s a) = fun s ↦ ∑ σ : Equiv.Perm (Fin N),
          (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin N, m (σ j) s (a j) := by
        ext s; simp [F, Matrix.det_apply']
      rw [hrew]
      refine HasDerivAt.fun_sum fun σ _ ↦ ((HasDerivAt.fun_finsetProd fun j _ ↦
        (hm_t (σ j) (a j)).hasDerivAt).const_mul _).congr_deriv ?_
      simp [smul_eq_mul]
    have hF_t_eq : (fun s : ℝ ↦ F s a) = fun s ↦ Δ a * hgDet φ N s a := funext fun s ↦ by
      rw [hgDet_eq_det_div_vandermonde hφ.continuous hsupp s ha, mul_div_cancel₀ _ hΔa]
    have hdt_eq : deriv (fun s : ℝ ↦ F s a) t = Δ a * deriv (fun s : ℝ ↦ hgDet φ N s a) t := by
      rw [hF_t_eq, deriv_const_mul_field]
    rw [← hdt_eq, hdt_F.deriv]
    have hspatial (i : Fin N) :
        iteratedDeriv 2 (fun s : ℝ ↦ F t (Function.update a i (a i + s))) 0 =
        ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
          ((∏ j ∈ Finset.univ.erase i, m (σ j) t (a j)) *
            iteratedDeriv 2 (fun x : ℝ ↦ m (σ i) t x) (a i)) := by
      have hrew : (fun s : ℝ ↦ F t (Function.update a i (a i + s))) =
          fun s ↦ ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
            ((∏ j ∈ Finset.univ.erase i, m (σ j) t (a j)) * m (σ i) t (a i + s)) := by
        ext s; simp only [F, Matrix.det_apply', Matrix.of_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_comm]
        congr 1; refine Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrew]
      have hterm_cd (σ : Equiv.Perm (Fin N)) : ContDiffAt ℝ 2 (fun s : ℝ ↦
          (Equiv.Perm.sign σ : ℝ) *
            ((∏ j ∈ Finset.univ.erase i, m (σ j) t (a j)) * m (σ i) t (a i + s))) 0 :=
        contDiffAt_const.mul (contDiffAt_const.mul
          (((contDiff_heatMoment_re hφ.continuous hsupp N (σ i) t).of_le (by simp)).comp
            (contDiff_const.add contDiff_id)).contDiffAt)
      rw [iteratedDeriv_fun_sum fun σ _ ↦ hterm_cd σ]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
      congr 2
      simpa using congr_fun
        (iteratedDeriv_comp_const_add (n := 2) (f := fun x : ℝ ↦ m (σ i) t x) (s := a i)) 0
    simp_rw [hspatial]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← heatMoment_pde hφ hsupp hN (σ i : ℕ) ht (a i)]; ring
  have hcomb : Δ a * (∑ i : Fin N,
        iteratedDeriv 2 (fun s : ℝ ↦ hgDet φ N t (Function.update a i (a i + s))) 0 +
      2 * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
        (deriv (fun s : ℝ ↦ hgDet φ N t (Function.update a i (a i + s))) 0 -
         deriv (fun s : ℝ ↦ hgDet φ N t (Function.update a j (a j + s))) 0) / (a i - a j)) =
      Δ a * (2 * (N : ℝ) * deriv (fun s : ℝ ↦ hgDet φ N s a) t) := by
    rw [← hway1, hway2]; ring
  exact mul_left_cancel₀ hΔa hcomb

private lemma continuousOn_iteratedDeriv_two_dir {N : ℕ} {f : Matrix (Fin N) (Fin N) ℂ → ℝ}
    {U : Set (Matrix (Fin N) (Fin N) ℂ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (p : Fin N × Fin N) :
    ContinuousOn (fun X ↦ iteratedDeriv 2 (fun s : ℝ ↦ f (X + (s : ℂ) • gueHBasis N p)) 0) U := by
  have h2nd_eq (X : Matrix (Fin N) (Fin N) ℂ) (hX : X ∈ U) :
      iteratedDeriv 2 (fun s : ℝ ↦ f (X + (s : ℂ) • gueHBasis N p)) 0 =
        fderiv ℝ (fderiv ℝ f) X (gueHBasis N p) (gueHBasis N p) := by
    have hfX := hf.contDiffAt (hU.mem_nhds hX)
    have hsmul (u : ℝ) : X + (u : ℂ) • gueHBasis N p = X + u • gueHBasis N p := by
      ext i j; simp [Complex.real_smul]
    simp_rw [hsmul]
    have hlin (s : ℝ) : HasDerivAt (fun u : ℝ ↦ X + u • gueHBasis N p) (gueHBasis N p) s :=
      (((hasDerivAt_id s).smul_const (gueHBasis N p)).const_add X).congr_deriv (one_smul ℝ _)
    have h1 : ∀ᶠ (s : ℝ) in 𝓝 (0 : ℝ), HasDerivAt (fun u : ℝ ↦ f (X + u • gueHBasis N p))
        (fderiv ℝ f (X + s • gueHBasis N p) (gueHBasis N p)) s := by
      have hX0 : ContinuousAt (fun u : ℝ ↦ X + u • gueHBasis N p) 0 := (hlin 0).continuousAt
      have hev : ∀ᶠ Y in 𝓝 (X + (0 : ℝ) • gueHBasis N p), ContDiffAt ℝ 2 f Y := by
        rw [zero_smul, add_zero]; exact hfX.eventually (by simp)
      filter_upwards [hX0.eventually hev] with s hs
      exact (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hlin s)
    have hdf := (hfX.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hEv := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (gueHBasis N p) X)
    have hX_eq : X + (0 : ℝ) • gueHBasis N p = X := by simp
    rw [← hX_eq] at hEv
    have h2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (X + s • gueHBasis N p) (gueHBasis N p))
        (fderiv ℝ (fderiv ℝ f) X (gueHBasis N p) (gueHBasis N p)) 0 := by
      refine (hEv.comp_hasDerivAt 0 (hlin 0)).congr_deriv ?_
      rw [hX_eq]
      simp only [add_apply, ContinuousLinearMap.flip_apply]
      change (fderiv ℝ f X) 0 + _ = _
      rw [map_zero, zero_add]; rfl
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      Filter.EventuallyEq.deriv_eq (h1.mono fun _ h ↦ h.deriv), h2.deriv]
  have hfd2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) U :=
    (hf.fderiv_of_isOpen hU (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
  exact ((hfd2.clm_apply (continuousOn_const (c := gueHBasis N p))).clm_apply
    (continuousOn_const (c := gueHBasis N p))).congr h2nd_eq

private lemma continuousOn_hermLaplacian {N : ℕ} {f : Matrix (Fin N) (Fin N) ℂ → ℝ}
    {U : Set (Matrix (Fin N) (Fin N) ℂ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    ContinuousOn (fun X ↦ ∑ p : Fin N × Fin N,
      iteratedDeriv 2 (fun s : ℝ ↦ f (X + (s : ℂ) • gueHBasis N p)) 0) U :=
  continuousOn_finsetSum _ fun p _ ↦ continuousOn_iteratedDeriv_two_dir hU hf p

private lemma continuousOn_deriv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → ℝ} {t : ℝ} {U : Set E} (hU : IsOpen U) (ht : 0 < t)
    (hF : ContDiffOn ℝ 2 (fun q : ℝ × E ↦ F q.1 q.2) (Set.Ioi (0 : ℝ) ×ˢ U)) :
    ContinuousOn (fun X : E ↦ deriv (fun s : ℝ ↦ F s X) t) U := by
  have hdt_eq (X : E) (hX : X ∈ U) :
      deriv (fun s : ℝ ↦ F s X) t =
        fderiv ℝ (fun q : ℝ × E ↦ F q.1 q.2) (t, X) (1, 0) := by
    have hdiff := (hF.contDiffAt ((isOpen_Ioi.prod hU).mem_nhds
      (Set.mk_mem_prod ht hX))).differentiableAt (by norm_num)
    have hcurve : HasDerivAt (fun s : ℝ ↦ (s, X)) (1, (0 : E)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t X)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt t hcurve).deriv
  have hfd1 := hF.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod hU) (by norm_num)
  have hcont : ContinuousOn (fun X : E ↦
      fderiv ℝ (fun q : ℝ × E ↦ F q.1 q.2) (t, X) (1, 0)) U :=
    (hfd1.comp (continuous_const.prodMk continuous_id).continuousOn
      fun X hX ↦ Set.mk_mem_prod ht hX).clm_apply continuousOn_const
  exact hcont.congr hdt_eq

/-- **Hermitian heat equation for `contourDet`**: for every `L > 0`, `t > 0`, and Hermitian matrix
`H` with `‖H‖ < L`, the Hermitian Laplacian along `gueHBasis` equals `2 N` times the time
derivative. -/
theorem contourDet_heat_pde {L : ℝ} (hL : 0 < L) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (hHL : ‖H‖ < L) :
    ∑ p : Fin N × Fin N,
        iteratedDeriv 2 (fun s : ℝ ↦ contourDet L φ N t (H + (s : ℂ) • gueHBasis N p)) 0 =
      2 * (N : ℝ) * deriv (fun s : ℝ ↦ contourDet L φ N s H) t := by
  let Uopen : Set (Matrix (Fin N) (Fin N) ℂ) := {X | ‖X‖ < L}
  have hUopen : IsOpen Uopen := isOpen_lt continuous_norm continuous_const
  have hcd_pair := contDiffOn_contourDet hL hφ hsupp hN
  have hcd_x : ContDiffOn ℝ 2 (contourDet L φ N t) Uopen :=
    hcd_pair.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun X hX ↦ Set.mk_mem_prod ht hX
  have hdiag_inj : ∀ a : Fin N → ℝ, Function.Injective a →
      ‖Matrix.diagonal fun j ↦ (a j : ℂ)‖ < L →
      ∑ p : Fin N × Fin N,
          iteratedDeriv 2 (fun s : ℝ ↦
            contourDet L φ N t
              (Matrix.diagonal (fun j ↦ (a j : ℂ)) + (s : ℂ) • gueHBasis N p)) 0 =
        2 * (N : ℝ) * deriv (fun s : ℝ ↦
          contourDet L φ N s (Matrix.diagonal fun j ↦ (a j : ℂ))) t := by
    intro a ha haL
    rw [radial_laplacian_of_unitary_inv (contourDet_unitary_conj L φ N t) ha
      (hcd_x.contDiffAt (hUopen.mem_nhds haL))]
    have hupd_eq (i : Fin N) : ∀ᶠ s in 𝓝 (0 : ℝ),
        contourDet L φ N t (Matrix.diagonal fun k ↦ (Function.update a i (a i + s) k : ℂ)) =
          hgDet φ N t (Function.update a i (a i + s)) := by
      have hcont : Continuous fun s : ℝ ↦
          Matrix.diagonal fun k ↦ (Function.update a i (a i + s) k : ℂ) :=
        (continuous_diagonal_ofReal N).comp (continuous_pi fun k ↦ by
          by_cases hki : k = i
          · subst hki; simp only [Function.update_self]; fun_prop
          · simp only [Function.update_of_ne hki]; fun_prop)
      filter_upwards [(hUopen.preimage hcont).mem_nhds (by simpa [Uopen] using haL)] with s hs
      exact contourDet_diagonal_eq_hgDet hL hφ hsupp hN ht hs
    have ht_eq : ∀ᶠ s in 𝓝 t,
        contourDet L φ N s (Matrix.diagonal fun j ↦ (a j : ℂ)) = hgDet φ N s a := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact contourDet_diagonal_eq_hgDet hL hφ hsupp hN hs haL
    have h1 (i : Fin N) : iteratedDeriv 2 (fun s : ℝ ↦
        contourDet L φ N t (Matrix.diagonal fun k ↦ (Function.update a i (a i + s) k : ℂ))) 0 =
        iteratedDeriv 2 (fun s : ℝ ↦ hgDet φ N t (Function.update a i (a i + s))) 0 :=
      Filter.EventuallyEq.iteratedDeriv_eq 2 (hupd_eq i)
    have h2 (i : Fin N) : deriv (fun s : ℝ ↦
        contourDet L φ N t (Matrix.diagonal fun k ↦ (Function.update a i (a i + s) k : ℂ))) 0 =
        deriv (fun s : ℝ ↦ hgDet φ N t (Function.update a i (a i + s))) 0 :=
      Filter.EventuallyEq.deriv_eq (hupd_eq i)
    simp_rw [h1, h2]
    rw [Filter.EventuallyEq.deriv_eq ht_eq]
    exact vandermonde_heat_pde_radial hφ hsupp hN ht ha
  have hdiag_all : ∀ a : Fin N → ℝ, ‖Matrix.diagonal fun j ↦ (a j : ℂ)‖ < L →
      ∑ p : Fin N × Fin N,
          iteratedDeriv 2 (fun s : ℝ ↦
            contourDet L φ N t
              (Matrix.diagonal (fun j ↦ (a j : ℂ)) + (s : ℂ) • gueHBasis N p)) 0 =
        2 * (N : ℝ) * deriv (fun s : ℝ ↦
          contourDet L φ N s (Matrix.diagonal fun j ↦ (a j : ℂ))) t := by
    intro a haL
    have hcontD := continuous_diagonal_ofReal N
    have hVopen : IsOpen {x : Fin N → ℝ | ‖Matrix.diagonal fun j ↦ (x j : ℂ)‖ < L} :=
      isOpen_lt (continuous_norm.comp hcontD) continuous_const
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hVopen a haL
    have hseq (n : ℕ) : ∃ y : Fin N → ℝ, Function.Injective y ∧
        dist y a < min δ (1 / ((n : ℝ) + 1)) := by
      obtain ⟨y, _, hyi, hyd⟩ := Lagrange.exists_injective_mem_and_dist_lt (x := a) isOpen_univ
        (fun _ ↦ Set.mem_univ _) (lt_min hδpos (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
      exact ⟨y, hyi, hyd⟩
    choose y hy_inj hy_dist using hseq
    have hytend : Tendsto y atTop (𝓝 a) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
      refine ⟨M, fun n hn ↦ (hy_dist n).trans_le ((min_le_right _ _).trans_lt ?_).le⟩
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / ε < (n : ℝ) + 1 := hM.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
      have h2 := mul_lt_mul_of_pos_right h1 hε
      rwa [div_mul_cancel₀ _ hε.ne', mul_comm] at h2
    have hcont_L := continuousOn_hermLaplacian hUopen hcd_x
    have hcont_R : ContinuousOn (fun X ↦ 2 * (N : ℝ) *
        deriv (fun s : ℝ ↦ contourDet L φ N s X) t) Uopen :=
      continuousOn_const.mul (continuousOn_deriv_fst hUopen ht hcd_pair)
    have hLHS : Tendsto (fun n ↦ ∑ p : Fin N × Fin N,
          iteratedDeriv 2 (fun s : ℝ ↦ contourDet L φ N t
            (Matrix.diagonal (fun j ↦ (y n j : ℂ)) + (s : ℂ) • gueHBasis N p)) 0)
        atTop (𝓝 (∑ p : Fin N × Fin N,
          iteratedDeriv 2 (fun s : ℝ ↦ contourDet L φ N t
            (Matrix.diagonal (fun j ↦ (a j : ℂ)) + (s : ℂ) • gueHBasis N p)) 0)) := by
      have h1 := ((hcont_L.continuousAt (hUopen.mem_nhds haL)).tendsto).comp
        (hcontD.continuousAt.tendsto.comp hytend)
      simpa [Function.comp_def] using h1
    have hRHS : Tendsto (fun n ↦ 2 * (N : ℝ) *
          deriv (fun s : ℝ ↦ contourDet L φ N s (Matrix.diagonal fun j ↦ (y n j : ℂ))) t)
        atTop (𝓝 (2 * (N : ℝ) *
          deriv (fun s : ℝ ↦ contourDet L φ N s (Matrix.diagonal fun j ↦ (a j : ℂ))) t)) := by
      have h1 := ((hcont_R.continuousAt (hUopen.mem_nhds haL)).tendsto).comp
        (hcontD.continuousAt.tendsto.comp hytend)
      simpa [Function.comp_def] using h1
    refine tendsto_nhds_unique (hLHS.congr fun n ↦ ?_) hRHS
    exact hdiag_inj (y n) (hy_inj n) (hball (lt_of_lt_of_le (hy_dist n) (min_le_left _ _)))
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun j ↦ (hH.eigenvalues j : ℂ)
  have hspec : H = (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) * D *
      star (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) := by
    have hst := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] at hst; exact hst
  have hDnorm : ‖D‖ < L := by
    rw [← frobenius_norm_unitary_conj hH.eigenvectorUnitary, ← hspec]; exact hHL
  have hL_eq : ∑ p : Fin N × Fin N,
      iteratedDeriv 2 (fun s : ℝ ↦ contourDet L φ N t (H + (s : ℂ) • gueHBasis N p)) 0 =
      ∑ p : Fin N × Fin N,
        iteratedDeriv 2 (fun s : ℝ ↦ contourDet L φ N t (D + (s : ℂ) • gueHBasis N p)) 0 := by
    have hstarHU : star (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) * H *
        (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) = D := by
      let U : Matrix (Fin N) (Fin N) ℂ := hH.eigenvectorUnitary
      calc star U * H * U = star U * (U * D * star U) * U := by rw [hspec]
        _ = (star U * U) * D * (star U * U) := by simp only [Matrix.mul_assoc]
        _ = D := by rw [Unitary.coe_star_mul_self, one_mul, mul_one]
    rw [← sum_hermLaplacian_unitary_inv hH.eigenvectorUnitary
      (hcd_x.contDiffAt (hUopen.mem_nhds hHL))
      (contourDet_unitary_conj L φ N t hH.eigenvectorUnitary), hstarHU]
  have hR_eq : deriv (fun s : ℝ ↦ contourDet L φ N s H) t =
      deriv (fun s : ℝ ↦ contourDet L φ N s D) t := by
    refine congr_arg (fun F ↦ deriv F t) (funext fun s ↦ ?_)
    conv_lhs => rw [hspec]
    exact contourDet_unitary_conj L φ N s hH.eigenvectorUnitary D
  rw [hL_eq, hR_eq]
  exact hdiag_all hH.eigenvalues hDnorm

/-! ### Continuous Extension of `hgDet` to `t ≥ 0` -/

private lemma exists_bound_of_continuous_zero_outside {K : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : ∀ x, K < |x| → f x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : K < |x|
  · rw [h0 x hx, abs_zero]; exact le_max_right _ _
  · exact ((Real.norm_eq_abs _ ▸ hM x (abs_le.mp (not_lt.mp hx)))).trans (le_max_left _ _)

private lemma iteratedDeriv_zero_outside {K : ℝ} {f : ℝ → ℝ}
    (h0 : ∀ x, K < |x| → f x = 0) (m : ℕ) (x : ℝ) (hx : K < |x|) :
    iteratedDeriv m f x = 0 := by
  have hev : f =ᶠ[𝓝 x] (fun _ : ℝ ↦ (0 : ℝ)) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hx) h0
  rw [hev.iteratedDeriv_eq m]; cases m <;> simp

private lemma contDiff_iteratedDeriv_top {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m g) :=
  (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).symm.contDiff.comp
    (hg.iteratedFDeriv_right (i := m) (m := (⊤ : ℕ∞)) (by simp))

private lemma iteratedDeriv_integral_gaussianReal {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hsupp : HasCompactSupport g) (c : ℝ) (m : ℕ) :
    iteratedDeriv m (fun x : ℝ ↦ ∫ w : ℝ, g (x + c * w) ∂gaussianReal 0 1) =
      fun x : ℝ ↦ ∫ w : ℝ, iteratedDeriv m g (x + c * w) ∂gaussianReal 0 1 := by
  obtain ⟨K, _, hK⟩ := exists_bound_of_hasCompactSupport hsupp
  induction m with
  | zero => simp only [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]; ext x₀
    have hhm := contDiff_iteratedDeriv_top hg m
    have hhd := (contDiff_iteratedDeriv_top hg (m + 1)).continuous
    obtain ⟨M₀, _, hM₀⟩ := exists_bound_of_continuous_zero_outside hhm.continuous
      (iteratedDeriv_zero_outside hK m)
    obtain ⟨M₁, _, hM₁⟩ := exists_bound_of_continuous_zero_outside hhd
      (iteratedDeriv_zero_outside hK (m + 1))
    have hm_c (x : ℝ) : Continuous (fun w : ℝ ↦ iteratedDeriv m g (x + c * w)) :=
      hhm.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x w : ℝ ↦ iteratedDeriv m g (x + c * w))
      (F' := fun x w : ℝ ↦ iteratedDeriv (m + 1) g (x + c * w))
      (bound := fun _ : ℝ ↦ M₁) (s := Set.univ) (x₀ := x₀) (μ := gaussianReal 0 1)
      Filter.univ_mem (Eventually.of_forall fun x ↦ (hm_c x).aestronglyMeasurable)
      ((integrable_const M₀).mono' (hm_c x₀).aestronglyMeasurable
        (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hM₀ (x₀ + c * w)))
      (hhd.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun w x _ ↦ by simpa [Real.norm_eq_abs] using hM₁ (x + c * w))
      (integrable_const M₁)
      (ae_of_all _ fun w x _ ↦ by
        rw [iteratedDeriv_succ]
        simpa [Function.comp_def] using (hhm.differentiable (by simp)
          (x + c * w)).hasDerivAt.comp x ((hasDerivAt_id x).add_const (c * w)))).2.deriv

private lemma heatMoment_re_eq_integral_gaussianReal {φ : ℝ → ℝ} (hφ : Continuous φ)
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) (k : ℕ) (x : ℝ) :
    (heatMoment φ N k t (x : ℂ)).re =
      ∫ w : ℝ, (x + Real.sqrt (t / N) * w) ^ k * φ (x + Real.sqrt (t / N) * w)
        ∂gaussianReal 0 1 := by
  let v : ℝ≥0 := ⟨t / N, div_nonneg ht.le (Nat.cast_nonneg N)⟩
  have hv : v ≠ 0 :=
    fun h0 ↦ (div_pos ht (Nat.cast_pos.mpr hN)).ne' (congr_arg NNReal.toReal h0)
  rw [heatMoment_ofReal, Complex.ofReal_re, ← integral_add_right_eq_self (μ := volume)
    (fun y : ℝ ↦ y ^ k * φ y * gaussianHeatKernel t N (y - x)) x]
  have hrew : ∫ z : ℝ, (z + x) ^ k * φ (z + x) * gaussianHeatKernel t N (z + x - x) =
      ∫ z : ℝ, gaussianPDFReal 0 v z • ((z + x) ^ k * φ (z + x)) :=
    integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only
      rw [add_sub_cancel_right, gaussianHeatKernel_eq_gaussianPDFReal ht hN, smul_eq_mul, mul_comm]
      rfl)
  have hmap : (gaussianReal 0 1).map (Real.sqrt (t / N) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1
    exact Subtype.ext (by simpa [v] using Real.sq_sqrt (div_nonneg ht.le (Nat.cast_nonneg N)))
  have hm : AEStronglyMeasurable (fun z : ℝ ↦ (z + x) ^ k * φ (z + x))
      ((gaussianReal 0 1).map (Real.sqrt (t / N) * ·)) :=
    (((continuous_id.add continuous_const).pow k).mul
      (hφ.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  rw [hrew, ← integral_gaussianReal_eq_integral_smul hv, ← hmap, integral_map (by fun_prop) hm]
  exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only; rw [add_comm])

/-- Continuous extension of `hgDet φ N u a` to `u ≥ 0` via Gaussian convolution and
Hermite--Genocchi simplex averages. -/
def hgDetExt (φ : ℝ → ℝ) (N : ℕ) (u : ℝ) (a : Fin N → ℝ) : ℝ :=
  (Matrix.of fun k m : Fin N ↦
    Lagrange.simplexAverage
      (fun x : ℝ ↦ ∫ w : ℝ, iteratedDeriv (m : ℕ) (fun y : ℝ ↦ y ^ (k : ℕ) * φ y)
        (x + Real.sqrt (u / N) * w) ∂gaussianReal 0 1)
      (fun i : Fin ((m : ℕ) + 1) ↦ a (Fin.castLE (by omega) i))).det

/-- For `u > 0`, `hgDetExt φ N u a` agrees with `hgDet φ N u a`. -/
theorem hgDetExt_of_pos {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : 0 < u) (a : Fin N → ℝ) :
    hgDetExt φ N u a = hgDet φ N u a := by
  rw [hgDetExt, hgDet_def]; congr 1; ext k m
  simp only [Matrix.of_apply, Lagrange.hermiteGenocchi_apply]; congr 1; ext x
  have hfk : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ y ^ (k : ℕ) * φ y) :=
    (contDiff_id.pow (k : ℕ)).mul hφ
  have h0 : (fun y : ℝ ↦ (heatMoment φ N (k : ℕ) u (y : ℂ)).re) = fun y : ℝ ↦
      ∫ w : ℝ, (y + Real.sqrt (u / N) * w) ^ (k : ℕ) *
        φ (y + Real.sqrt (u / N) * w) ∂gaussianReal 0 1 :=
    funext fun y ↦ heatMoment_re_eq_integral_gaussianReal hφ.continuous hN hu k y
  rw [h0, iteratedDeriv_integral_gaussianReal hfk hsupp.mul_left]

/-- Uniform boundedness and joint continuity of `hgDetExt φ N` on `ℝ × ℝ^N`. -/
theorem bound_and_continuous_hgDetExt {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) (N : ℕ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ u a, |hgDetExt φ N u a| ≤ C) ∧
    Continuous (fun p : ℝ × (Fin N → ℝ) ↦ hgDetExt φ N p.1 p.2) := by
  obtain ⟨K, _, hK⟩ := exists_bound_of_hasCompactSupport hsupp
  have hentry (k m : Fin N) :
      (∃ B : ℝ, 0 ≤ B ∧ ∀ u (a : Fin N → ℝ),
        |Lagrange.simplexAverage
          (fun x ↦ ∫ w, iteratedDeriv (m : ℕ) (fun y : ℝ ↦ y ^ (k : ℕ) * φ y)
            (x + Real.sqrt (u / N) * w) ∂gaussianReal 0 1)
          (fun i : Fin ((m : ℕ) + 1) ↦ a (Fin.castLE (by omega) i))| ≤ B) ∧
      Continuous (fun p : ℝ × (Fin N → ℝ) ↦
        Lagrange.simplexAverage
          (fun x ↦ ∫ w, iteratedDeriv (m : ℕ) (fun y : ℝ ↦ y ^ (k : ℕ) * φ y)
            (x + Real.sqrt (p.1 / N) * w) ∂gaussianReal 0 1)
          (fun i : Fin ((m : ℕ) + 1) ↦ p.2 (Fin.castLE (by omega) i))) := by
    let h : ℝ → ℝ := iteratedDeriv (m : ℕ) (fun y : ℝ ↦ y ^ (k : ℕ) * φ y)
    have hh : Continuous h :=
      (contDiff_iteratedDeriv_top ((contDiff_id.pow (k : ℕ)).mul hφ) m).continuous
    obtain ⟨M₀, hM₀, hb0⟩ := exists_bound_of_continuous_zero_outside hh
      (iteratedDeriv_zero_outside (fun x hx ↦ by rw [hK x hx, mul_zero]) m)
    let H : ℝ × ℝ → ℝ := fun q ↦ ∫ w, h (q.2 + Real.sqrt (q.1 / N) * w) ∂gaussianReal 0 1
    have hH_bd (q : ℝ × ℝ) : |H q| ≤ M₀ := by
      have hint : Integrable (fun w ↦ h (q.2 + Real.sqrt (q.1 / N) * w)) (gaussianReal 0 1) :=
        (integrable_const M₀).mono'
          (hh.comp (continuous_const.add
            (continuous_const.mul continuous_id))).aestronglyMeasurable
          (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hb0 _)
      exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
        ((integral_mono hint.norm (integrable_const M₀) fun w ↦ by
          simpa [Real.norm_eq_abs] using hb0 _).trans_eq (by simp))
    have hH_cont : Continuous H := continuous_of_dominated (bound := fun _ : ℝ ↦ M₀)
      (fun q ↦ (hh.comp (continuous_const.add
        (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (fun q ↦ ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hb0 _)
      (integrable_const M₀) (ae_of_all _ fun w ↦ hh.comp (continuous_snd.add
        ((Real.continuous_sqrt.comp (continuous_fst.div_const _)).mul continuous_const)))
    have hfin : IsFiniteMeasure (volume.restrict (TauCeti.fullSimplex (m : ℕ))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (TauCeti.isCompact_fullSimplex m).measure_lt_top⟩
    have hproj : Continuous (fun p : (ℝ × (Fin N → ℝ)) × EuclideanSpace ℝ (Fin m) ↦
        ((fun i : Fin ((m : ℕ) + 1) ↦ p.1.2 (Fin.castLE (by omega) i)), p.2)) :=
      (continuous_pi fun i ↦ (continuous_apply _).comp
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd
    have hcb : Continuous (fun p : (ℝ × (Fin N → ℝ)) × EuclideanSpace ℝ (Fin m) ↦
        H (p.1.1, Lagrange.simplexBarycenter (fun i : Fin ((m : ℕ) + 1) ↦
          p.1.2 (Fin.castLE (by omega) i)) p.2)) :=
      hH_cont.comp ((continuous_fst.comp continuous_fst).prodMk
        ((Lagrange.contDiff_simplexBarycenter (n := 0)).continuous.comp hproj))
    refine ⟨⟨M₀ / ((m : ℕ).factorial : ℝ), by positivity, fun u a ↦ by
        simpa only [Real.norm_eq_abs] using Lagrange.norm_simplexAverage_le (m := m)
          (g := fun x ↦ H (u, x)) (M := M₀) fun y _ ↦ by
            simpa only [Real.norm_eq_abs] using hH_bd (u, y)⟩, ?_⟩
    simpa only [Lagrange.simplexAverage_apply, Function.comp_apply, id_eq] using
      continuous_of_dominated (μ := volume.restrict (TauCeti.fullSimplex (m : ℕ)))
        (bound := fun _ ↦ M₀)
        (fun p ↦ (hcb.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun p ↦ ae_of_all _ fun y ↦ by
          dsimp only [Function.comp_apply, id_eq]; rw [Real.norm_eq_abs]; exact hH_bd _)
        (integrable_const M₀)
        (ae_of_all _ fun y ↦ hcb.comp (continuous_id.prodMk continuous_const))
  choose B hB_nn hB using fun k m ↦ (hentry k m).1
  refine ⟨⟨∑ σ : Equiv.Perm (Fin N), ∏ m : Fin N, B (σ m) m,
      Finset.sum_nonneg fun σ _ ↦ Finset.prod_nonneg fun m _ ↦ hB_nn _ _, fun u a ↦ ?_⟩, ?_⟩
  · rw [hgDetExt, Matrix.det_apply']
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [abs_mul, hsign, one_mul, Finset.abs_prod]
    gcongr with m _; simpa only [Matrix.of_apply] using hB (σ m) m u a
  · have hfun : (fun p : ℝ × (Fin N → ℝ) ↦ hgDetExt φ N p.1 p.2) =
        fun p ↦ ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) * ∏ m : Fin N,
          Lagrange.simplexAverage
            (fun x ↦ ∫ w, iteratedDeriv (m : ℕ) (fun y : ℝ ↦ y ^ ((σ m : Fin N) : ℕ) * φ y)
              (x + Real.sqrt (p.1 / N) * w) ∂gaussianReal 0 1)
            (fun i : Fin ((m : ℕ) + 1) ↦ p.2 (Fin.castLE (by omega) i)) := by
      ext p; rw [hgDetExt, Matrix.det_apply']; simp_rw [Matrix.of_apply]
    rw [hfun]
    exact continuous_finsetSum _ fun σ _ ↦
      continuous_const.mul (continuous_finsetProd _ fun m _ ↦ (hentry (σ m) m).2)

/-- At `u = 0`, `hgDetExt φ N 0 a` evaluates to the multiplicative product `∏ i, φ (a i)`. -/
theorem hgDetExt_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) {N : ℕ} (a : Fin N → ℝ) :
    hgDetExt φ N 0 a = ∏ i : Fin N, φ (a i) := by
  have hcont_l : Continuous (hgDetExt φ N 0) :=
    (bound_and_continuous_hgDetExt hφ hsupp N).2.comp (continuous_const.prodMk continuous_id)
  have hcont_r : Continuous (fun x : Fin N → ℝ ↦ ∏ i : Fin N, φ (x i)) :=
    continuous_finsetProd _ fun i _ ↦ hφ.continuous.comp (continuous_apply i)
  refine Lagrange.eqOn_of_continuousOn_of_eq_on_injective isOpen_univ hcont_l.continuousOn
    hcont_r.continuousOn (fun x _ hx ↦ ?_) (fun _ ↦ Set.mem_univ _)
  have hrew : hgDetExt φ N 0 x = (Matrix.of fun k m : Fin N ↦
      Lagrange.hermiteGenocchi (m : ℕ) (fun y : ℝ ↦ y ^ (k : ℕ) * φ y)
        (fun i : Fin ((m : ℕ) + 1) ↦ x (Fin.castLE (by omega) i))).det := by
    rw [hgDetExt]; congr 1; ext k m
    simp only [Matrix.of_apply, Lagrange.hermiteGenocchi_apply, zero_div, Real.sqrt_zero, zero_mul,
      add_zero, integral_const, probReal_univ, one_smul]
  rw [hrew, det_hermiteGenocchi_eq_det_div_vandermonde (fun k y ↦ y ^ (k : ℕ) * φ y)
    (fun k ↦ (contDiff_id.pow (k : ℕ)).mul hφ) hx]
  have hmat : (Matrix.of fun k j : Fin N ↦ x j ^ (k : ℕ) * φ (x j)) =
      (Matrix.vandermonde x)ᵀ * Matrix.diagonal (fun j ↦ φ (x j)) := by
    ext k j; simp [Matrix.mul_diagonal, Matrix.vandermonde_apply]
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    mul_div_cancel_left₀ _ (Matrix.det_vandermonde_ne_zero_iff.mpr hx)]

end ProbabilityTheory
