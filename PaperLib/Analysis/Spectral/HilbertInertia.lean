/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Data.ENat.Lattice
public import TauCeti.Analysis.Normed.Module.Complexification
public import PaperLib.Analysis.Spectral.CompactPerturbation
public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
public import PaperLib.Analysis.Spectral.VariationalInertia

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Hilbert Inertia, Cain's Sylvester Law, Positive Square Root, and Rayleigh Spectral Radius

Infinite-dimensional spectral inertia theory for bounded and compact self-adjoint operators on
real Hilbert spaces:

* `ContinuousLinearMap.innerBilinForm`: the real bilinear form `(x, y) ↦ ⟪x, A y⟫_ℝ` associated
  with a bounded linear operator `A : H →L[ℝ] H`.
* `ContinuousLinearMap.posInertia`, `ContinuousLinearMap.negInertia`: the positive and negative
  inertia indices `posInertia A`, `negInertia A ∈ ℕ∞`, defined as the supremum of dimensions of
  finite-dimensional subspaces on which `A.innerBilinForm` is strictly positive or negative
  definite.
* Eigenbasis characterization (`posInertia_eq_enatCard_of_hilbertBasis`,
  `exists_hilbertBasis_posInertia_eq`): for a compact self-adjoint operator diagonalized in an
  eigenvector Hilbert basis, `posInertia A` equals the extended cardinality of positive
  eigenvalues.
* Simple positive eigenvalue (`exists_unique_pos_eigenvalue_of_posInertia_eq_one`): when a
  compact self-adjoint operator has `posInertia A = 1`, it has a unique positive spectral value
  `r > 0`, its real and complexified eigenspaces at `r` are one-dimensional with Riesz ascent `1`
  and algebraic multiplicity `1`, `A` is nonpositive on `(eigenspace A r)ᗮ`, and `r` is a
  simple spectral pole of `A.complexify` with rank-one point Riesz projection.
* Cain's Sylvester Law of Inertia (`posInertia_adjoint_comp_le`, `posInertia_adjoint_comp_eq`,
  `negInertia_adjoint_comp_eq`): congruence `M† ∘L A ∘L M` decreases inertia for arbitrary
  bounded `M` and preserves both `posInertia` and `negInertia` for continuous linear equivalences.
* Positive square root and Rayleigh quotient spectral radius (`ContinuousLinearMap.compactPosSqrt`,
  `gelfandRadius_eq_sSup_abs_rayleigh`, `gelfandRadius_eq_sSup_rayleigh_of_nonneg`,
  `gelfandRadius_compactPosSqrt_comp`): construction of the compact positive self-adjoint square
  root `Q` of a positive compact self-adjoint operator `A` (`Q * Q = A`), and identification of
  `gelfandRadius` with the supremum of Rayleigh quotients over the unit sphere.
* Concrete `[Nontrivial]` positive and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open scoped InnerProductSpace BigOperators lp ENNReal

noncomputable section

namespace ContinuousLinearMap

/-! ## Section 1: Inner-product bilinear form and Hilbert inertia -/

section BilinInertia

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The real bilinear form `(x, y) ↦ ⟪x, A y⟫_ℝ` associated with a bounded operator `A`. -/
def innerBilinForm (A : H →L[ℝ] H) : LinearMap.BilinForm ℝ H :=
  LinearMap.mk₂ ℝ (fun x y ↦ ⟪x, A y⟫_ℝ)
    (fun x y z ↦ inner_add_left x y (A z))
    (fun c x y ↦ inner_smul_left x (A y) c)
    (fun x y z ↦ by rw [map_add, inner_add_right])
    (fun c x y ↦ by rw [map_smul, inner_smul_right, smul_eq_mul])

theorem innerBilinForm_def (A : H →L[ℝ] H) :
    A.innerBilinForm = LinearMap.mk₂ ℝ (fun x y ↦ ⟪x, A y⟫_ℝ)
      (fun x y z ↦ inner_add_left x y (A z))
      (fun c x y ↦ inner_smul_left x (A y) c)
      (fun x y z ↦ by rw [map_add, inner_add_right])
      (fun c x y ↦ by rw [map_smul, inner_smul_right, smul_eq_mul]) := by rw [innerBilinForm]

@[simp]
theorem innerBilinForm_apply (A : H →L[ℝ] H) (x y : H) : A.innerBilinForm x y = ⟪x, A y⟫_ℝ := by
  rw [innerBilinForm]; rfl

@[simp]
theorem innerBilinForm_zero : (0 : H →L[ℝ] H).innerBilinForm = 0 := by ext x y; simp

@[simp]
theorem innerBilinForm_neg (A : H →L[ℝ] H) : (-A).innerBilinForm = -A.innerBilinForm := by
  ext x y; simp

@[simp]
theorem innerBilinForm_add (A B : H →L[ℝ] H) :
    (A + B).innerBilinForm = A.innerBilinForm + B.innerBilinForm := by
  ext x y; simp [inner_add_right]

@[simp]
theorem innerBilinForm_smul (c : ℝ) (A : H →L[ℝ] H) :
    (c • A).innerBilinForm = c • A.innerBilinForm := by
  ext x y; simp [inner_smul_right, smul_eq_mul]

theorem isSymm_innerBilinForm {A : H →L[ℝ] H} (hA : (A : H →ₗ[ℝ] H).IsSymmetric) :
    A.innerBilinForm.IsSymm :=
  ⟨fun x y ↦ by simp only [innerBilinForm_apply]; rw [← hA.apply_clm x y, real_inner_comm]⟩

theorem isSymm_innerBilinForm_of_isSelfAdjoint [CompleteSpace H] {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) : A.innerBilinForm.IsSymm :=
  isSymm_innerBilinForm (isSelfAdjoint_iff_isSymmetric.mp hA)

theorem innerBilinForm_adjoint_comp {H₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [CompleteSpace H]
    (A : H →L[ℝ] H) (M : H₁ →L[ℝ] H) (x y : H₁) :
    (M.adjoint ∘L A ∘L M).innerBilinForm x y = A.innerBilinForm (M x) (M y) := by
  simp [adjoint_inner_right]

/-- The positive inertia index of `A : H →L[ℝ] H`: the supremum in `ℕ∞` of `finrank ℝ V` over
finite-dimensional subspaces `V` on which `A.innerBilinForm` is strictly positive definite. -/
def posInertia (A : H →L[ℝ] H) : ℕ∞ :=
  ⨆ (V : Submodule ℝ H) (_ : FiniteDimensional ℝ V) (_ : A.innerBilinForm.IsPosDefOn V),
    (Module.finrank ℝ V : ℕ∞)

/-- The negative inertia index of `A : H →L[ℝ] H`, defined as `posInertia (-A)`. -/
def negInertia (A : H →L[ℝ] H) : ℕ∞ := posInertia (-A)

theorem posInertia_def (A : H →L[ℝ] H) :
    A.posInertia = ⨆ (V : Submodule ℝ H) (_ : FiniteDimensional ℝ V)
      (_ : A.innerBilinForm.IsPosDefOn V), (Module.finrank ℝ V : ℕ∞) := by rw [posInertia]

theorem negInertia_def (A : H →L[ℝ] H) : A.negInertia = (-A).posInertia := by rw [negInertia]

theorem le_posInertia_of_isPosDefOn {A : H →L[ℝ] H} {V : Submodule ℝ H}
    (hfin : FiniteDimensional ℝ V) (hpos : A.innerBilinForm.IsPosDefOn V) :
    (Module.finrank ℝ V : ℕ∞) ≤ A.posInertia := by
  rw [posInertia_def]; exact le_iSup_of_le V <| le_iSup_of_le hfin <| le_iSup_of_le hpos le_rfl

theorem posInertia_le_iff {A : H →L[ℝ] H} {n : ℕ∞} :
    A.posInertia ≤ n ↔ ∀ (V : Submodule ℝ H), FiniteDimensional ℝ V →
      A.innerBilinForm.IsPosDefOn V → (Module.finrank ℝ V : ℕ∞) ≤ n := by
  simp only [posInertia_def, iSup_le_iff]

theorem negInertia_eq_iSup (A : H →L[ℝ] H) :
    A.negInertia = ⨆ (V : Submodule ℝ H) (_ : FiniteDimensional ℝ V)
      (_ : A.innerBilinForm.IsNegDefOn V), (Module.finrank ℝ V : ℕ∞) := by
  simp only [negInertia_def, posInertia_def, innerBilinForm_neg,
    LinearMap.BilinForm.isPosDefOn_neg_iff]

theorem le_negInertia_of_isNegDefOn {A : H →L[ℝ] H} {V : Submodule ℝ H}
    (hfin : FiniteDimensional ℝ V) (hneg : A.innerBilinForm.IsNegDefOn V) :
    (Module.finrank ℝ V : ℕ∞) ≤ A.negInertia := by
  rw [negInertia_def]
  exact le_posInertia_of_isPosDefOn hfin
    (by simpa [innerBilinForm_neg, LinearMap.BilinForm.isPosDefOn_neg_iff] using hneg)

theorem negInertia_le_iff {A : H →L[ℝ] H} {n : ℕ∞} :
    A.negInertia ≤ n ↔ ∀ (V : Submodule ℝ H), FiniteDimensional ℝ V →
      A.innerBilinForm.IsNegDefOn V → (Module.finrank ℝ V : ℕ∞) ≤ n := by
  simp only [negInertia_eq_iSup, iSup_le_iff]

@[simp]
theorem posInertia_neg (A : H →L[ℝ] H) : (-A).posInertia = A.negInertia := by rw [negInertia_def]

@[simp]
theorem negInertia_neg (A : H →L[ℝ] H) : (-A).negInertia = A.posInertia := by
  rw [negInertia_def, neg_neg]

@[simp]
theorem posInertia_zero : (0 : H →L[ℝ] H).posInertia = 0 := by
  rw [← le_zero_iff, posInertia_le_iff]
  intro V _ hpos
  have hbot : V = ⊥ := eq_bot_iff.mpr fun u hu ↦ by
    by_contra hne
    have hlt := (LinearMap.BilinForm.isPosDefOn_iff _ _).mp hpos u hu hne; simp at hlt
  subst hbot; simp

@[simp]
theorem negInertia_zero : (0 : H →L[ℝ] H).negInertia = 0 := by
  rw [negInertia_def, neg_zero, posInertia_zero]

theorem posInertia_mono_of_le {A B : H →L[ℝ] H} (hAB : ∀ x : H, ⟪x, A x⟫_ℝ ≤ ⟪x, B x⟫_ℝ) :
    A.posInertia ≤ B.posInertia := by
  rw [posInertia_le_iff]
  intro V hfin hpos
  refine le_posInertia_of_isPosDefOn hfin ?_
  rw [LinearMap.BilinForm.isPosDefOn_iff] at hpos ⊢
  exact fun u hu hne ↦ (hpos u hu hne).trans_le (by simpa using hAB u)

theorem negInertia_mono_of_le {A B : H →L[ℝ] H} (hAB : ∀ x : H, ⟪x, A x⟫_ℝ ≤ ⟪x, B x⟫_ℝ) :
    B.negInertia ≤ A.negInertia := by
  rw [negInertia_def, negInertia_def]
  exact posInertia_mono_of_le fun x ↦ by simpa [inner_neg_right] using neg_le_neg (hAB x)

theorem posInertia_eq_zero_of_nonpos {A : H →L[ℝ] H} (hA : ∀ x : H, ⟪x, A x⟫_ℝ ≤ 0) :
    A.posInertia = 0 :=
  le_zero_iff.mp <| (posInertia_mono_of_le (B := 0) (fun x ↦ by simpa using hA x)).trans (by simp)

theorem posInertia_eq_zero_iff (A : H →L[ℝ] H) :
    A.posInertia = 0 ↔ ∀ x : H, ⟪x, A x⟫_ℝ ≤ 0 := by
  refine ⟨fun h0 x ↦ ?_, posInertia_eq_zero_of_nonpos⟩
  by_contra hx; rw [not_le] at hx
  have hxne : x ≠ 0 := fun h ↦ by subst h; simp at hx
  let V : Submodule ℝ H := Submodule.span ℝ {x}
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton x)
  have hpos : A.innerBilinForm.IsPosDefOn V := by
    rw [LinearMap.BilinForm.isPosDefOn_iff]
    intro u hu hune
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hc : c ≠ 0 := fun h ↦ hune (by simp [h])
    rw [innerBilinForm_apply, map_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, ← mul_assoc, ← sq]
    exact mul_pos (sq_pos_of_ne_zero hc) hx
  have hle : (Module.finrank ℝ V : ℕ∞) ≤ 0 := h0 ▸ le_posInertia_of_isPosDefOn hfin hpos
  rw [finrank_span_singleton hxne] at hle; simp at hle

theorem negInertia_eq_zero_iff (A : H →L[ℝ] H) :
    A.negInertia = 0 ↔ ∀ x : H, 0 ≤ ⟪x, A x⟫_ℝ := by
  rw [negInertia_def, posInertia_eq_zero_iff]; simp [inner_neg_right]

end BilinInertia

/-! ## Section 2: Eigenbasis characterization -/

section Eigenbasis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem hasSum_inner_of_hilbertBasis {ι : Type*} (A : H →L[ℝ] H)
    (b : HilbertBasis ι ℝ H) (ν : ι → ℝ) (hb : ∀ i : ι, A (b i) = ν i • b i) (x : H) :
    HasSum (fun i : ι ↦ ν i * (b.repr x i) ^ 2) ⟪x, A x⟫_ℝ := by
  refine ((innerSL ℝ x).hasSum (A.hasSum_smul_repr_of_apply_eq_smul b ν hb x)).congr_fun fun i ↦ ?_
  simp only [innerSL_apply_apply, inner_smul_right]
  rw [b.repr_apply_apply x i, real_inner_comm x (b i)]; ring

private theorem sum_inner_span_of_hilbertBasis {ι : Type*} (A : H →L[ℝ] H)
    (b : HilbertBasis ι ℝ H) (ν : ι → ℝ) (hb : ∀ i : ι, A (b i) = ν i • b i)
    (F : Finset ι) (c : ι → ℝ) :
    ⟪∑ i ∈ F, c i • b i, A (∑ i ∈ F, c i • b i)⟫_ℝ = ∑ i ∈ F, ν i * (c i) ^ 2 := by
  have hAx : A (∑ i ∈ F, c i • b i) = ∑ j ∈ F, (c j * ν j) • b j := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hb, smul_smul, mul_comm]
  rw [hAx, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · simp [inner_smul_left, inner_smul_right, b.orthonormal.1 i]; ring
  · intro j _ hji; simp [inner_smul_left, inner_smul_right, b.orthonormal.2 hji.symm]
  · intro hi'; exact (hi' hi).elim

private theorem card_finset_le_posInertia_of_hilbertBasis {ι : Type*} (A : H →L[ℝ] H)
    (b : HilbertBasis ι ℝ H) (ν : ι → ℝ) (hb : ∀ i : ι, A (b i) = ν i • b i)
    (F : Finset {i : ι // 0 < ν i}) :
    (F.card : ℕ∞) ≤ A.posInertia := by
  classical
  let G : Finset ι := F.image Subtype.val
  have hcard : G.card = F.card := Finset.card_image_of_injective F Subtype.val_injective
  let V : Submodule ℝ H := Submodule.span ℝ (Set.range fun i : G ↦ b i.1)
  have hlin : LinearIndependent ℝ (fun i : G ↦ b i.1) :=
    b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  have hfinV : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hfrV : Module.finrank ℝ V = F.card := by
    rw [finrank_span_eq_card hlin, Fintype.card_coe, hcard]
  have hposV : A.innerBilinForm.IsPosDefOn V := by
    rw [LinearMap.BilinForm.isPosDefOn_iff]
    intro u hu hune
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu
    obtain ⟨c, rfl⟩ := hu
    let c' : ι → ℝ := fun i ↦ if h : i ∈ G then c ⟨i, h⟩ else 0
    have hsum_eq : (c.sum fun i a ↦ a • b i.1) = ∑ i ∈ G, c' i • b i := by
      rw [Finsupp.sum_fintype _ _ (by simp), ← Finset.sum_attach G (fun i ↦ c' i • b i)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [c', i.2]
    rw [innerBilinForm_apply, hsum_eq, sum_inner_span_of_hilbertBasis A b ν hb G c']
    have hne_term : ∃ i ∈ G, c' i ≠ 0 := by
      by_contra hall; push Not at hall; apply hune; rw [hsum_eq]
      exact Finset.sum_eq_zero fun i hi ↦ by simp [hall i hi]
    obtain ⟨i₀, hi₀, hc₀⟩ := hne_term
    have hpos_i : ∀ i ∈ G, 0 < ν i := fun i hi ↦ by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hi; exact p.2
    exact Finset.sum_pos' (fun i hi ↦ mul_nonneg (hpos_i i hi).le (sq_nonneg _))
      ⟨i₀, hi₀, mul_pos (hpos_i i₀ hi₀) (sq_pos_of_ne_zero hc₀)⟩
  simpa [hfrV] using le_posInertia_of_isPosDefOn hfinV hposV

variable [CompleteSpace H]

omit [CompleteSpace H] in
/-- **Eigenbasis characterization of positive inertia.** If `A : H →L[ℝ] H` is diagonalized in a
Hilbert basis `b : HilbertBasis ι ℝ H` with eigenvalues `ν : ι → ℝ`, then `A.posInertia` equals
the extended cardinality of `{i : ι // 0 < ν i}`. -/
theorem posInertia_eq_enatCard_of_hilbertBasis {ι : Type*} (A : H →L[ℝ] H)
    (b : HilbertBasis ι ℝ H) (ν : ι → ℝ) (hb : ∀ i : ι, A (b i) = ν i • b i) :
    A.posInertia = ENat.card {i : ι // 0 < ν i} := by
  classical
  refine le_antisymm ?_ ?_
  · rw [posInertia_le_iff]
    intro V _ hpos
    by_cases hfinP : Finite {i : ι // 0 < ν i}
    · let : Fintype {i : ι // 0 < ν i} := Fintype.ofFinite {i : ι // 0 < ν i}
      let π : V →ₗ[ℝ] ({i : ι // 0 < ν i} → ℝ) :=
        { toFun := fun v p ↦ b.repr (v : H) p.1
          map_add' := fun u v ↦ by ext p; simp
          map_smul' := fun c v ↦ by ext p; simp }
      have hinj : Function.Injective π := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have hv0 : ∀ i : ι, ν i * (b.repr (v : H) i) ^ 2 ≤ 0 := fun i ↦ by
          by_cases hν : 0 < ν i
          · have hpi := congrFun hv ⟨i, hν⟩
            simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hpi; simp [hpi]
          · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hν) (sq_nonneg _)
        have hle : ⟪(v : H), A (v : H)⟫_ℝ ≤ 0 :=
          hasSum_le hv0 (hasSum_inner_of_hilbertBasis A b ν hb (v : H)) hasSum_zero
        by_contra hvne
        exact hle.not_gt ((LinearMap.BilinForm.isPosDefOn_iff _ _).mp hpos
          (v : H) v.2 (fun h ↦ hvne (Subtype.ext h)))
      have hrank : Module.finrank ℝ V ≤ Fintype.card {i : ι // 0 < ν i} := by
        simpa [Module.finrank_fintype_fun_eq_card] using π.finrank_le_finrank_of_injective hinj
      simpa [ENat.card_eq_coe_fintype_card] using (Nat.cast_le (α := ℕ∞)).mpr hrank
    · rw [not_finite_iff_infinite] at hfinP; simp
  · by_cases hfinP : Finite {i : ι // 0 < ν i}
    · let : Fintype {i : ι // 0 < ν i} := Fintype.ofFinite {i : ι // 0 < ν i}
      simpa [ENat.card_eq_coe_fintype_card] using
        card_finset_le_posInertia_of_hilbertBasis A b ν hb Finset.univ
    · rw [not_finite_iff_infinite] at hfinP
      rw [ENat.card_eq_top_of_infinite, top_le_iff]
      by_contra hne
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
      obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq {i : ι // 0 < ν i} (n + 1)
      have hle := card_finset_le_posInertia_of_hilbertBasis A b ν hb F
      rw [hF, ← hn] at hle
      exact absurd hle (not_le_of_gt (Nat.cast_lt.mpr (Nat.lt_succ_self n)))

omit [CompleteSpace H] in
/-- **Eigenbasis characterization of negative inertia.** -/
theorem negInertia_eq_enatCard_of_hilbertBasis {ι : Type*} (A : H →L[ℝ] H)
    (b : HilbertBasis ι ℝ H) (ν : ι → ℝ) (hb : ∀ i : ι, A (b i) = ν i • b i) :
    A.negInertia = ENat.card {i : ι // ν i < 0} := by
  rw [negInertia_def]
  have hbneg : ∀ i : ι, (-A) (b i) = (-ν i) • b i := fun i ↦ by simp [hb i]
  rw [posInertia_eq_enatCard_of_hilbertBasis (-A) b (-ν) hbneg]
  exact ENat.card_congr (Equiv.subtypeEquivRight fun i ↦ Left.neg_pos_iff)

/-- Every compact self-adjoint operator admits an eigenvector Hilbert basis whose positive and
negative eigenvalue counts match `posInertia` and `negInertia`. -/
theorem exists_hilbertBasis_posInertia_eq {A : H →L[ℝ] H} (hA : IsCompactOperator A)
    (hSA : IsSelfAdjoint A) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (ν : s → ℝ), ⇑b = ((↑) : s → H) ∧
      (∀ x : s, Module.End.HasEigenvector (A : Module.End ℝ H) (ν x) (x : H)) ∧
      A.posInertia = ENat.card {x : s // 0 < ν x} ∧
      A.negInertia = ENat.card {x : s // ν x < 0} := by
  obtain ⟨s, b, ν, hb_coe, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hA (isSelfAdjoint_iff_isSymmetric.mp hSA)
  have hb : ∀ x : s, A (b x) = ν x • b x := fun x ↦ by rw [hb_coe]; exact (hev x).apply_eq_smul
  exact ⟨s, b, ν, hb_coe, hev, posInertia_eq_enatCard_of_hilbertBasis A b ν hb,
    negInertia_eq_enatCard_of_hilbertBasis A b ν hb⟩

/-- For a compact self-adjoint operator `A`, `posInertia A = 0` iff `spectrum ℝ A ⊆ (-∞, 0]`. -/
theorem posInertia_eq_zero_iff_spectrum_nonpos {A : H →L[ℝ] H}
    (hA : IsCompactOperator A) (hSA : IsSelfAdjoint A) :
    A.posInertia = 0 ↔ ∀ μ ∈ spectrum ℝ A, μ ≤ 0 := by
  obtain ⟨s, b, ν, _, hev, hpos, _⟩ := exists_hilbertBasis_posInertia_eq hA hSA
  constructor
  · intro h0 μ hμ
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨v, hv⟩ := ((hA.hasEigenvalue_iff_mem_spectrum hlt.ne').mpr hμ).exists_hasEigenvector
    have hAv : A v = μ • v := hv.apply_eq_smul
    have hinner : 0 < ⟪v, A v⟫_ℝ := by
      rw [hAv, inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_pos hlt (sq_pos_of_pos (norm_pos_iff.mpr hv.2))
    exact ((posInertia_eq_zero_iff A).mp h0 v).not_gt hinner
  · intro hspec
    rw [hpos, ENat.card_eq_zero_iff_empty]
    refine ⟨fun ⟨x, hx⟩ ↦ hx.not_ge (hspec (ν x) ?_)⟩
    exact (hA.hasEigenvalue_iff_mem_spectrum hx.ne').mp
      (Module.End.hasEigenvalue_of_hasEigenvector (hev x))

/-- For a compact self-adjoint operator `A`, `negInertia A = 0` iff `spectrum ℝ A ⊆ [0, ∞)`. -/
theorem negInertia_eq_zero_iff_spectrum_nonneg {A : H →L[ℝ] H}
    (hA : IsCompactOperator A) (hSA : IsSelfAdjoint A) :
    A.negInertia = 0 ↔ ∀ μ ∈ spectrum ℝ A, 0 ≤ μ := by
  rw [negInertia_def, posInertia_eq_zero_iff_spectrum_nonpos hA.neg hSA.neg]
  constructor
  · intro h μ hμ
    have := h (-μ) (by rw [← spectrum.neg_eq, Set.mem_neg, neg_neg]; exact hμ)
    linarith
  · intro h μ hμ
    rw [← spectrum.neg_eq, Set.mem_neg] at hμ
    have := h (-μ) hμ
    linarith

end Eigenbasis

/-! ## Section 3: Complexification and simple positive eigenvalue when `posInertia A = 1` -/

section SimplePositive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The complexification of a compact real-linear operator is compact. -/
theorem isCompactOperator_complexify {A : H →L[ℝ] H} (hA : IsCompactOperator A) :
    IsCompactOperator A.complexify := by
  obtain ⟨K, hK, hball⟩ :=
    (isCompactOperator_iff_image_ball_subset_compact (A : H →ₗ[ℝ] H) zero_lt_one).mp hA
  refine (isCompactOperator_iff_image_ball_subset_compact
    (A.complexify : TauCeti.Complexification H →ₗ[ℂ] TauCeti.Complexification H) zero_lt_one).mpr
    ⟨(TauCeti.Complexification.equivProd H).symm '' (K ×ˢ K),
      (hK.prod hK).image (TauCeti.Complexification.equivProd H).symm.continuous, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hre : A z.re ∈ K := hball ⟨z.re, by
    simpa [Metric.mem_ball, dist_zero_right] using
      (TauCeti.Complexification.norm_re_le z).trans_lt hz, rfl⟩
  have him : A z.im ∈ K := hball ⟨z.im, by
    simpa [Metric.mem_ball, dist_zero_right] using
      (TauCeti.Complexification.norm_im_le z).trans_lt hz, rfl⟩
  exact ⟨(A z.re, A z.im), ⟨hre, him⟩, by ext <;> simp⟩

private lemma shiftedCLM_pow_complexify_ofReal (A : H →L[ℝ] H) (r : ℝ) (k : ℕ)
    (z : TauCeti.Complexification H) :
    ((shiftedCLM A.complexify (r : ℂ) ^ k) z).re = (shiftedCLM A r ^ k) z.re ∧
      ((shiftedCLM A.complexify (r : ℂ) ^ k) z).im = (shiftedCLM A r ^ k) z.im := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, pow_succ, mul_apply_eq_comp]
    have h1 : (shiftedCLM A.complexify (r : ℂ) z).re = shiftedCLM A r z.re := by
      simp [shiftedCLM_apply]
    have h2 : (shiftedCLM A.complexify (r : ℂ) z).im = shiftedCLM A r z.im := by
      simp [shiftedCLM_apply]
    obtain ⟨ih1, ih2⟩ := ih (shiftedCLM A.complexify (r : ℂ) z)
    rw [h1] at ih1; rw [h2] at ih2; exact ⟨ih1, ih2⟩

theorem mem_iteratedKernel_complexify_ofReal_iff (A : H →L[ℝ] H) (r : ℝ) (k : ℕ)
    (z : TauCeti.Complexification H) :
    z ∈ iteratedKernel A.complexify (r : ℂ) k ↔
      z.re ∈ iteratedKernel A r k ∧ z.im ∈ iteratedKernel A r k := by
  simp only [mem_iteratedKernel_iff]
  have h := shiftedCLM_pow_complexify_ofReal A r k z
  constructor
  · intro hz; rw [hz] at h; exact ⟨h.1.symm, h.2.symm⟩
  · rintro ⟨hre, him⟩; ext <;> [exact h.1.trans hre; exact h.2.trans him]

theorem hasAscent_complexify_ofReal_iff {A : H →L[ℝ] H} {r : ℝ} {α : ℕ} :
    HasAscent A.complexify (r : ℂ) α ↔ HasAscent A r α := by
  have hle : ∀ a b : ℕ, iteratedKernel A.complexify (r : ℂ) a ≤
      iteratedKernel A.complexify (r : ℂ) b ↔
        iteratedKernel A r a ≤ iteratedKernel A r b := fun a b ↦ by
    constructor
    · intro h x hx
      have hx' := h ((mem_iteratedKernel_complexify_ofReal_iff A r a
        (TauCeti.Complexification.ofReal x)).mpr
        ⟨by rw [TauCeti.Complexification.ofReal_re]; exact hx,
         by rw [TauCeti.Complexification.ofReal_im]; exact zero_mem (iteratedKernel A r a)⟩)
      have hx'' := ((mem_iteratedKernel_complexify_ofReal_iff A r b
        (TauCeti.Complexification.ofReal x)).mp hx').1
      rwa [TauCeti.Complexification.ofReal_re] at hx''
    · intro h z hz
      obtain ⟨h1, h2⟩ := (mem_iteratedKernel_complexify_ofReal_iff A r a z).mp hz
      exact (mem_iteratedKernel_complexify_ofReal_iff A r b z).mpr ⟨h h1, h h2⟩
  have heq : ∀ k m : ℕ, iteratedKernel A.complexify (r : ℂ) k =
      iteratedKernel A.complexify (r : ℂ) m ↔
        iteratedKernel A r k = iteratedKernel A r m := fun k m ↦ by simp only [le_antisymm_iff, hle]
  have hlt : ∀ k m : ℕ, iteratedKernel A.complexify (r : ℂ) k <
      iteratedKernel A.complexify (r : ℂ) m ↔
        iteratedKernel A r k < iteratedKernel A r m := fun k m ↦ by
    simp only [lt_iff_le_not_ge, hle]
  simp only [hasAscent_def, heq, hlt]

theorem algebraicMultiplicity_complexify_one_of_eq_one {A : H →L[ℝ] H} {r : ℝ}
    (h1 : A.algebraicMultiplicity r 1 = 1) :
    A.complexify.algebraicMultiplicity (r : ℂ) 1 = 1 := by
  rw [algebraicMultiplicity_def] at h1 ⊢
  obtain ⟨v, hv⟩ := finrank_eq_one_iff'.mp h1
  have hv_mem : (v : H) ∈ iteratedKernel A r 1 := v.2
  have hv_ne : (v : H) ≠ 0 := fun h ↦ hv.1 (Subtype.ext h)
  have hspan : iteratedKernel A.complexify (r : ℂ) 1 =
      Submodule.span ℂ {TauCeti.Complexification.ofReal (v : H)} := by
    ext z
    rw [mem_iteratedKernel_complexify_ofReal_iff, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨hre, him⟩
      obtain ⟨a, ha⟩ := hv.2 ⟨z.re, hre⟩
      obtain ⟨b, hb⟩ := hv.2 ⟨z.im, him⟩
      refine ⟨⟨a, b⟩, ?_⟩
      ext <;> [simpa using congrArg Subtype.val ha; simpa using congrArg Subtype.val hb]
    · rintro ⟨c, rfl⟩
      exact ⟨by simpa using (iteratedKernel A r 1).smul_mem c.re hv_mem,
        by simpa using (iteratedKernel A r 1).smul_mem c.im hv_mem⟩
  rw [hspan]
  exact finrank_span_singleton fun h ↦
    hv_ne (by simpa using congrArg TauCeti.Complexification.re h)

/-- A nonzero spectral point `s₀` of a compact complex operator `T` on a Banach space with Riesz
ascent `1` is a simple spectral pole, and the range of its point Riesz projection equals the
eigenspace `iteratedKernel T s₀ 1`. -/
theorem isSimpleSpectralPole_of_hasAscent_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsCompactOperator T)
    {s₀ : ℂ} (hs₀ : s₀ ≠ 0) (hmem : s₀ ∈ spectrum ℂ T) (hasc : T.HasAscent s₀ 1) :
    (T.toLinearMap.toPMap ⊤).IsSimpleSpectralPole s₀ ∧
      LinearMap.range ((T.toLinearMap.toPMap ⊤).pointRieszProjection s₀).toLinearMap =
        iteratedKernel T s₀ 1 := by
  have hnot_acc : ¬ AccPt s₀ (Filter.principal (spectrum ℂ T)) :=
    fun hacc ↦ hs₀ (hT.eq_zero_of_accPt_spectrum hacc)
  rw [accPt_iff_frequently] at hnot_acc
  have hev : ∀ᶠ z in nhds s₀, ¬ (z ≠ s₀ ∧ z ∈ spectrum ℂ T) := by
    simpa [Filter.not_frequently] using hnot_acc
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hev
  have hball : Metric.ball s₀ δ ∩ spectrum ℂ T = {s₀} := by
    ext z
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
    exact ⟨fun ⟨hz1, hz2⟩ ↦ by_contra fun hne ↦ hδ hz1 ⟨hne, hz2⟩,
      fun h ↦ by subst h; exact ⟨by simpa using hδpos, hmem⟩⟩
  let A := T.toLinearMap.toPMap ⊤
  have hballA : Metric.ball s₀ δ ∩ A.spectrum = {s₀} := by
    simpa [A, ContinuousLinearMap.spectrum_toPMap_top] using hball
  have hiso : A.IsIsolatedSpectralPoint s₀ :=
    LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨δ, hδpos, hballA⟩
  let C := TauCeti.Contour.circleCycle s₀ (δ / 2)
  have hC : A.IsSpectralCycle {s₀} C :=
    LinearPMap.isSpectralCycle_circleCycle hballA (half_pos hδpos) (half_lt_self hδpos)
  let M := LinearMap.range (A.rieszProjection C).toLinearMap
  have hclosedM : IsClosed (M : Set E) := LinearPMap.isClosed_range_rieszProjection hC
  have hcompleteM : CompleteSpace M := hclosedM.completeSpace_coe
  let B : M →L[ℂ] M := LinearPMap.spectralPartOnRange hC
  have hB_apply : ∀ w : M, (B w : E) = T (w : E) := fun w ↦
    LinearPMap.coe_spectralPartOnRange_apply hC w
  have hB_compact : IsCompactOperator B := by
    obtain ⟨K, hK, hKT⟩ :=
      (isCompactOperator_iff_image_ball_subset_compact (T : E →ₗ[ℂ] E) zero_lt_one).mp hT
    refine (isCompactOperator_iff_image_ball_subset_compact (B : M →ₗ[ℂ] M) zero_lt_one).mpr
      ⟨M.subtypeL ⁻¹' K, hclosedM.isClosedEmbedding_subtypeVal.isCompact_preimage hK, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [Set.mem_preimage, Submodule.coe_subtypeL]
    change (B y : E) ∈ K
    rw [hB_apply]
    exact hKT ⟨(y : E), by simpa [Metric.mem_ball, dist_zero_right] using hy, rfl⟩
  have hB_spec : spectrum ℂ B = {s₀} := LinearPMap.spectrum_spectralPartOnRange hC
  have hB_unit : IsUnit B := by
    have h0 : (0 : ℂ) ∉ spectrum ℂ B := by
      rw [hB_spec]; exact Set.mem_singleton_iff.not.mpr hs₀.symm
    simpa using (spectrum.notMem_iff.mp h0).neg
  obtain ⟨uB, huB⟩ := hB_unit
  have hid_compact : IsCompactOperator (id : M → M) := by
    have hmul : B * ((uB⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) = 1 := by
      rw [← huB, Units.mul_inv]
    have hid : ((B.comp ((uB⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M)) : M → M) = id :=
      funext fun y ↦ congrArg (fun f : M →L[ℂ] M ↦ f y) hmul
    exact hid ▸ hB_compact.comp_clm ((uB⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M)
  have hloc : LocallyCompactSpace M := isCompactOperator_id_iff_locallyCompactSpace.mp hid_compact
  have hfinM : FiniteDimensional ℂ M := FiniteDimensional.of_locallyCompactSpace ℂ
  let N : M →ₗ[ℂ] M := s₀ • (1 : M →ₗ[ℂ] M) - B.toLinearMap
  have hdisj : LinearMap.ker N ⊓ LinearMap.range N = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxker, y, rfl⟩
    have hNy : (N y : E) = shiftedCLM T s₀ (y : E) := by simp [N, shiftedCLM_apply, hB_apply]
    have hNNy : (N (N y) : E) = shiftedCLM T s₀ (N y : E) := by
      simp [N, shiftedCLM_apply, hB_apply]
    have hN2 : (shiftedCLM T s₀ ^ 2) (y : E) = 0 := by
      rw [pow_two, mul_apply_eq_comp, ← hNy, ← hNNy, LinearMap.mem_ker.mp hxker,
        ZeroMemClass.coe_zero]
    have hy2 : (y : E) ∈ iteratedKernel T s₀ 2 := hN2
    rw [hasc.1, mem_iteratedKernel_iff, pow_one] at hy2
    exact Subtype.ext (by rw [← hNy] at hy2; exact hy2)
  have hN_eq_zero : N = 0 := by
    by_contra hNne
    have hrange_ne : LinearMap.range N ≠ ⊥ := fun hbot ↦ hNne (LinearMap.range_eq_bot.mp hbot)
    have hfinR : FiniteDimensional ℂ (LinearMap.range N) := inferInstance
    have hntR : Nontrivial (LinearMap.range N) := Submodule.nontrivial_iff_ne_bot.mpr hrange_ne
    let NR : Module.End ℂ (LinearMap.range N) := N.restrict (fun z _ ↦ ⟨z, rfl⟩)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue NR
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hNv : N (v : M) = μ • (v : M) := congrArg Subtype.val hv.apply_eq_smul
    have hv_ne : (v : M) ≠ 0 := fun h ↦ hv.2 (Subtype.ext h)
    have hμ_ne : μ ≠ 0 := by
      rintro rfl; rw [zero_smul] at hNv
      have hmem0 : (v : M) ∈ LinearMap.ker N ⊓ LinearMap.range N := ⟨hNv, v.2⟩
      rw [hdisj, Submodule.mem_bot] at hmem0; exact hv_ne hmem0
    have hBv : B (v : M) = (s₀ - μ) • (v : M) := by
      have hsub : s₀ • (v : M) - B (v : M) = μ • (v : M) := hNv
      rw [sub_smul]
      exact eq_sub_of_add_eq (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp hsub).symm)
    have hmemB : s₀ - μ ∈ spectrum ℂ B := by
      refine spectrum.mem_iff.mpr fun hu ↦ ?_
      obtain ⟨g, hg⟩ := hu.exists_left_inv
      have h0 : (algebraMap ℂ (M →L[ℂ] M) (s₀ - μ) - B) (v : M) = 0 := by
        simp [Algebra.algebraMap_eq_smul_one, hBv]
      have hgv := congrArg (fun f : M →L[ℂ] M ↦ f (v : M)) hg
      change g ((algebraMap ℂ (M →L[ℂ] M) (s₀ - μ) - B) (v : M)) = (v : M) at hgv
      rw [h0, map_zero] at hgv
      exact hv_ne hgv.symm
    rw [hB_spec, Set.mem_singleton_iff, sub_eq_self] at hmemB; exact hμ_ne hmemB
  have hB_smul : B = s₀ • (1 : M →L[ℂ] M) := by
    ext y
    have h0 : (N y : E) = 0 := congrArg (fun f : M →ₗ[ℂ] M ↦ (f y : E)) hN_eq_zero
    have h1 : s₀ • (y : E) - (B y : E) = 0 := by simpa [N] using h0
    exact (eq_of_sub_eq_zero h1).symm
  have hsp : A.IsSimpleSpectralPole s₀ :=
    (LinearPMap.isSimpleSpectralPole_iff_spectralPartOnRange_eq_smul hiso hC).mpr hB_smul
  refine ⟨hsp, ?_⟩
  rw [(LinearPMap.isSimpleSpectralPole_iff_range_eq_eigenspace hiso).mp hsp]
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      Submodule.coe_subtype] at hu
    exact hu
  · intro hx; exact ⟨⟨x, Submodule.mem_top⟩, hx, rfl⟩

variable [CompleteSpace H]

/-- **Simple positive eigenvalue theorem.** If `A : H →L[ℝ] H` is compact and self-adjoint with
`A.posInertia = 1`, then there is a unique positive spectral value `r > 0`, which is a simple
real eigenvalue and a simple spectral pole of `A.complexify` with rank-one point Riesz
projection, and `A` is nonpositive on `(eigenspace A r)ᗮ`. -/
theorem exists_unique_pos_eigenvalue_of_posInertia_eq_one {A : H →L[ℝ] H}
    (hA : IsCompactOperator A) (hSA : IsSelfAdjoint A) (hpos : A.posInertia = 1) :
    ∃ r > 0, r ∈ spectrum ℝ A ∧
      Module.finrank ℝ (Module.End.eigenspace (A : Module.End ℝ H) r) = 1 ∧
      (∀ μ : ℝ, 0 < μ → μ ∈ spectrum ℝ A → μ = r) ∧
      (∀ x ∈ (Module.End.eigenspace (A : Module.End ℝ H) r)ᗮ, ⟪x, A x⟫_ℝ ≤ 0) ∧
      A.HasAscent r 1 ∧
      A.algebraicMultiplicity r 1 = 1 ∧
      A.complexify.HasAscent (r : ℂ) 1 ∧
      A.complexify.algebraicMultiplicity (r : ℂ) 1 = 1 ∧
      (A.complexify.toLinearMap.toPMap ⊤).IsSimpleSpectralPole (r : ℂ) ∧
      Module.finrank ℂ (LinearMap.range
        ((A.complexify.toLinearMap.toPMap ⊤).pointRieszProjection (r : ℂ)).toLinearMap) = 1 := by
  obtain ⟨s, b, ν, hb_coe, hev, hcard, _⟩ := exists_hilbertBasis_posInertia_eq hA hSA
  rw [hpos, eq_comm, ENat.card_eq_one_iff_unique] at hcard
  obtain ⟨u₀⟩ := hcard
  let x₀ : s := u₀.default.1
  let r : ℝ := ν x₀
  have hr_pos : 0 < r := u₀.default.2
  have hb : ∀ x : s, A (b x) = ν x • b x := fun x ↦ by rw [hb_coe]; exact (hev x).apply_eq_smul
  have hr_spec : r ∈ spectrum ℝ A :=
    (hA.hasEigenvalue_iff_mem_spectrum hr_pos.ne').mp
      (Module.End.hasEigenvalue_of_hasEigenvector (hev x₀))
  have hx₀_eig : (x₀ : H) ∈ Module.End.eigenspace (A : Module.End ℝ H) r := (hev x₀).1
  have hfin_eig : FiniteDimensional ℝ (Module.End.eigenspace (A : Module.End ℝ H) r) := by
    rw [← generalizedEigenspace_one_eq_eigenspace]
    exact finiteDimensional_iteratedKernel_of_isCompactOperator hA hr_pos.ne' 1
  have hpos_eig : A.innerBilinForm.IsPosDefOn (Module.End.eigenspace (A : Module.End ℝ H) r) := by
    rw [LinearMap.BilinForm.isPosDefOn_iff]
    intro v hv hvne
    have hAv : A v = r • v := Module.End.mem_eigenspace_iff.mp hv
    rw [innerBilinForm_apply, hAv, inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos hr_pos (sq_pos_of_pos (norm_pos_iff.mpr hvne))
  have hfr_le : Module.finrank ℝ (Module.End.eigenspace (A : Module.End ℝ H) r) ≤ 1 := by
    have hle := le_posInertia_of_isPosDefOn hfin_eig hpos_eig
    rw [hpos] at hle; exact_mod_cast hle
  have hfr_ge : 1 ≤ Module.finrank ℝ (Module.End.eigenspace (A : Module.End ℝ H) r) :=
    Submodule.one_le_finrank_iff.mpr fun hbot ↦ by
      rw [hbot, Submodule.mem_bot] at hx₀_eig; exact (hev x₀).2 hx₀_eig
  have hfr_eq : Module.finrank ℝ (Module.End.eigenspace (A : Module.End ℝ H) r) = 1 :=
    le_antisymm hfr_le hfr_ge
  have huniq : ∀ μ : ℝ, 0 < μ → μ ∈ spectrum ℝ A → μ = r := by
    intro μ hμ hμ_spec
    by_contra hne
    obtain ⟨v, hv⟩ := ((hA.hasEigenvalue_iff_mem_spectrum hμ.ne').mpr hμ_spec).exists_hasEigenvector
    have hAx₀ : A (x₀ : H) = r • (x₀ : H) := (hev x₀).apply_eq_smul
    have hAv : A v = μ • v := hv.apply_eq_smul
    have horth : ⟪(x₀ : H), v⟫_ℝ = 0 := by
      have hsym := (isSelfAdjoint_iff_isSymmetric.mp hSA).apply_clm (x₀ : H) v
      rw [hAx₀, hAv, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
      exact (mul_eq_zero.mp (by linarith)).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
    have horth' : ⟪v, (x₀ : H)⟫_ℝ = 0 := by rw [real_inner_comm, horth]
    have hli : LinearIndependent ℝ ![(x₀ : H), v] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : ⟪(x₀ : H), c 0 • (x₀ : H) + c 1 • v⟫_ℝ = 0 := by
        simpa [Fin.sum_univ_two] using congrArg (fun w ↦ ⟪(x₀ : H), w⟫_ℝ) hc
      have h1 : ⟪v, c 0 • (x₀ : H) + c 1 • v⟫_ℝ = 0 := by
        simpa [Fin.sum_univ_two] using congrArg (fun w ↦ ⟪v, w⟫_ℝ) hc
      rw [inner_add_right, inner_smul_right, inner_smul_right, horth, mul_zero, add_zero,
        real_inner_self_eq_norm_sq, mul_eq_zero] at h0
      rw [inner_add_right, inner_smul_right, inner_smul_right, horth', mul_zero, zero_add,
        real_inner_self_eq_norm_sq, mul_eq_zero] at h1
      fin_cases i
      · exact h0.resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hev x₀).2))
      · exact h1.resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv.2))
    let V : Submodule ℝ H := Submodule.span ℝ (Set.range ![(x₀ : H), v])
    have hfinV : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hfrV : Module.finrank ℝ V = 2 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hposV : A.innerBilinForm.IsPosDefOn V := by
      rw [LinearMap.BilinForm.isPosDefOn_iff]
      intro w hw hwne
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw
      obtain ⟨c, rfl⟩ := hw
      have hsum : (c.sum fun i a ↦ a • ![(x₀ : H), v] i) = c 0 • (x₀ : H) + c 1 • v := by
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; rfl
      rw [innerBilinForm_apply, hsum]
      have hquad : ⟪c 0 • (x₀ : H) + c 1 • v, A (c 0 • (x₀ : H) + c 1 • v)⟫_ℝ =
          r * (c 0) ^ 2 * ‖(x₀ : H)‖ ^ 2 + μ * (c 1) ^ 2 * ‖v‖ ^ 2 := by
        simp only [map_add, map_smul, hAx₀, hAv, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          horth, horth', mul_zero, add_zero, zero_add]
        ring
      rw [hquad]
      have hne01 : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
        by_contra h00; push Not at h00; apply hwne
        rw [hsum, h00.1, h00.2, zero_smul, zero_smul, add_zero]
      rcases hne01 with h0 | h1
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (mul_pos hr_pos (sq_pos_of_ne_zero h0))
            (sq_pos_of_pos (norm_pos_iff.mpr (hev x₀).2)))
          (mul_nonneg (mul_nonneg hμ.le (sq_nonneg _)) (sq_nonneg _))
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (mul_nonneg hr_pos.le (sq_nonneg _)) (sq_nonneg _))
          (mul_pos (mul_pos hμ (sq_pos_of_ne_zero h1))
            (sq_pos_of_pos (norm_pos_iff.mpr hv.2)))
    have hle2 := le_posInertia_of_isPosDefOn hfinV hposV
    rw [hpos, hfrV] at hle2; norm_num at hle2
  have horth_nonpos : ∀ x ∈ (Module.End.eigenspace (A : Module.End ℝ H) r)ᗮ, ⟪x, A x⟫_ℝ ≤ 0 := by
    intro x hx
    have hx₀ : b.repr x x₀ = 0 := by
      rw [b.repr_apply_apply, hb_coe, real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp hx (x₀ : H) hx₀_eig
    have hterm_le : ∀ y : s, ν y * (b.repr x y) ^ 2 ≤ 0 := fun y ↦ by
      by_cases hy : 0 < ν y
      · have hy_val : y = x₀ := congrArg Subtype.val (u₀.uniq ⟨y, hy⟩); simp [hy_val, hx₀]
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hy) (sq_nonneg _)
    exact hasSum_le hterm_le (hasSum_inner_of_hilbertBasis A b ν hb x) hasSum_zero
  have heig_ne_bot : iteratedKernel A r 1 ≠ ⊥ := fun hbot ↦ by
    rw [← generalizedEigenspace_def, generalizedEigenspace_one_eq_eigenspace] at hbot
    rw [hbot, Submodule.mem_bot] at hx₀_eig; exact (hev x₀).2 hx₀_eig
  have hasc : A.HasAscent r 1 := hasAscent_one_of_isSelfAdjoint hSA heig_ne_bot
  have halg : A.algebraicMultiplicity r 1 = 1 := by
    rw [algebraicMultiplicity_def, ← generalizedEigenspace_def,
      generalizedEigenspace_one_eq_eigenspace]
    exact hfr_eq
  have hascC : A.complexify.HasAscent (r : ℂ) 1 := hasAscent_complexify_ofReal_iff.mpr hasc
  have halgC : A.complexify.algebraicMultiplicity (r : ℂ) 1 = 1 :=
    algebraicMultiplicity_complexify_one_of_eq_one halg
  have hrC_spec : (r : ℂ) ∈ spectrum ℂ A.complexify := by
    refine spectrum.mem_iff.mpr fun hu ↦ ?_
    obtain ⟨g, hg⟩ := hu.exists_left_inv
    have hAx₀ : A (x₀ : H) = r • (x₀ : H) := (hev x₀).apply_eq_smul
    have h0 : (algebraMap ℂ (TauCeti.Complexification H →L[ℂ] TauCeti.Complexification H) (r : ℂ) -
        A.complexify) (TauCeti.Complexification.ofReal (x₀ : H)) = 0 := by
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        complexify_ofReal, hAx₀]
      ext <;> simp
    have hgx := congrArg (fun f : _ →L[ℂ] _ ↦ f (TauCeti.Complexification.ofReal (x₀ : H))) hg
    change g ((algebraMap ℂ (TauCeti.Complexification H →L[ℂ] TauCeti.Complexification H) (r : ℂ) -
        A.complexify) (TauCeti.Complexification.ofReal (x₀ : H))) =
      TauCeti.Complexification.ofReal (x₀ : H) at hgx
    rw [h0, map_zero] at hgx
    exact (hev x₀).2 (by simpa using congrArg TauCeti.Complexification.re hgx.symm)
  obtain ⟨hpole, hrange⟩ := isSimpleSpectralPole_of_hasAscent_one (isCompactOperator_complexify hA)
    (Complex.ofReal_ne_zero.mpr hr_pos.ne') hrC_spec hascC
  have hfr_proj : Module.finrank ℂ (LinearMap.range
      ((A.complexify.toLinearMap.toPMap ⊤).pointRieszProjection (r : ℂ)).toLinearMap) = 1 := by
    rw [hrange]; exact halgC
  exact ⟨r, hr_pos, hr_spec, hfr_eq, huniq, horth_nonpos, hasc, halg, hascC, halgC, hpole, hfr_proj⟩

end SimplePositive

/-! ## Section 4: Cain's Sylvester Law of Inertia -/

section Sylvester

variable {H H₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

/-- **Cain's Sylvester inertia inequality.** Congruence by an arbitrary bounded linear operator
`M : H₁ →L[ℝ] H` cannot increase `posInertia`. -/
theorem posInertia_adjoint_comp_le (A : H →L[ℝ] H) (M : H₁ →L[ℝ] H) :
    (M.adjoint ∘L A ∘L M).posInertia ≤ A.posInertia := by
  rw [posInertia_le_iff]
  intro V hfin hpos
  let W : Submodule ℝ H := V.map M.toLinearMap
  have hfinW : FiniteDimensional ℝ W := Module.Finite.map V M.toLinearMap
  have hinj : Function.Injective (M.toLinearMap.domRestrict V) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hune
    have hlt := (LinearMap.BilinForm.isPosDefOn_iff _ _).mp hpos (u : H₁) u.2
      (fun h ↦ hune (Subtype.ext h))
    have hMu : M (u : H₁) = 0 := hu
    rw [innerBilinForm_adjoint_comp, innerBilinForm_apply, hMu, map_zero, inner_zero_left] at hlt
    exact hlt.false
  have hrange : LinearMap.range (M.toLinearMap.domRestrict V) = W := by ext x; simp [W]
  have hfr : Module.finrank ℝ V = Module.finrank ℝ W := by
    rw [← hrange]; exact (LinearMap.finrank_range_of_inj hinj).symm
  have hposW : A.innerBilinForm.IsPosDefOn W := by
    rw [LinearMap.BilinForm.isPosDefOn_iff]
    rintro w ⟨u, huV, rfl⟩ hwne
    have hlt := (LinearMap.BilinForm.isPosDefOn_iff _ _).mp hpos u huV
      (fun h ↦ hwne (by simp [h]))
    rwa [innerBilinForm_adjoint_comp] at hlt
  rw [hfr]; exact le_posInertia_of_isPosDefOn hfinW hposW

/-- Congruence by an arbitrary bounded operator `M : H₁ →L[ℝ] H` cannot increase `negInertia`. -/
theorem negInertia_adjoint_comp_le (A : H →L[ℝ] H) (M : H₁ →L[ℝ] H) :
    (M.adjoint ∘L A ∘L M).negInertia ≤ A.negInertia := by
  rw [negInertia_def, negInertia_def]
  have heq : -(M.adjoint ∘L A ∘L M) = M.adjoint ∘L (-A) ∘L M := by ext x; simp
  rw [heq]; exact posInertia_adjoint_comp_le (-A) M

private lemma adjoint_comp_symm_adjoint_comp (A : H →L[ℝ] H) (M : H₁ ≃L[ℝ] H) :
    M.symm.toContinuousLinearMap.adjoint ∘L
        (M.toContinuousLinearMap.adjoint ∘L A ∘L M.toContinuousLinearMap) ∘L
      M.symm.toContinuousLinearMap = A := by
  ext x; apply ext_inner_left ℝ; intro y; simp [adjoint_inner_right]

/-- **Cain's Sylvester Law of Inertia (`posInertia`).** A continuous linear equivalence
`M : H₁ ≃L[ℝ] H` preserves `posInertia` under congruence `M† ∘L A ∘L M`. -/
theorem posInertia_adjoint_comp_eq (A : H →L[ℝ] H) (M : H₁ ≃L[ℝ] H) :
    (M.toContinuousLinearMap.adjoint ∘L A ∘L M.toContinuousLinearMap).posInertia =
      A.posInertia := by
  refine le_antisymm (posInertia_adjoint_comp_le A M.toContinuousLinearMap) ?_
  calc A.posInertia
      = (M.symm.toContinuousLinearMap.adjoint ∘L
          (M.toContinuousLinearMap.adjoint ∘L A ∘L M.toContinuousLinearMap) ∘L
          M.symm.toContinuousLinearMap).posInertia := by rw [adjoint_comp_symm_adjoint_comp]
    _ ≤ (M.toContinuousLinearMap.adjoint ∘L A ∘L M.toContinuousLinearMap).posInertia :=
        posInertia_adjoint_comp_le _ M.symm.toContinuousLinearMap

/-- **Cain's Sylvester Law of Inertia (`negInertia`).** A continuous linear equivalence
`M : H₁ ≃L[ℝ] H` preserves `negInertia` under congruence `M† ∘L A ∘L M`. -/
theorem negInertia_adjoint_comp_eq (A : H →L[ℝ] H) (M : H₁ ≃L[ℝ] H) :
    (M.toContinuousLinearMap.adjoint ∘L A ∘L M.toContinuousLinearMap).negInertia =
      A.negInertia := by
  rw [negInertia_def, negInertia_def]
  have heq : -(M.toContinuousLinearMap.adjoint ∘L A ∘L M.toContinuousLinearMap) =
      M.toContinuousLinearMap.adjoint ∘L (-A) ∘L M.toContinuousLinearMap := by ext x; simp
  rw [heq]; exact posInertia_adjoint_comp_eq (-A) M

end Sylvester

/-! ## Section 5: Compact positive square root and Rayleigh quotient spectral radius -/

section PosSqrtRayleigh

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def posSqrtSpec (A : H →L[ℝ] H) (hA : IsCompactOperator A)
    (hSA : IsSelfAdjoint A) :
    Σ (s : Set H), { p : HilbertBasis s ℝ H × (s → ℝ) //
      ⇑p.1 = ((↑) : s → H) ∧
      ∀ x : s, Module.End.HasEigenvector (A : Module.End ℝ H) (p.2 x) (x : H) } :=
  let h := exists_hilbertBasis_forall_hasEigenvector hA (isSelfAdjoint_iff_isSymmetric.mp hSA)
  ⟨h.choose, ⟨(h.choose_spec.choose, h.choose_spec.choose_spec.choose),
    h.choose_spec.choose_spec.choose_spec⟩⟩

private noncomputable def posSqrtDiag (A : H →L[ℝ] H) (hA : IsCompactOperator A)
    (hSA : IsSelfAdjoint A) : ℓ^∞((posSqrtSpec A hA hSA).1, ℝ) :=
  ⟨fun x ↦ Real.sqrt ((posSqrtSpec A hA hSA).2.1.2 x), memℓp_infty ⟨Real.sqrt ‖A‖, by
    rintro _ ⟨x, rfl⟩
    have hnorm1 : ‖(x : H)‖ = 1 := by
      rw [← congrFun (posSqrtSpec A hA hSA).2.2.1 x]
      exact (posSqrtSpec A hA hSA).2.1.1.orthonormal.1 x
    have hAx : A (x : H) = (posSqrtSpec A hA hSA).2.1.2 x • (x : H) :=
      ((posSqrtSpec A hA hSA).2.2.2 x).apply_eq_smul
    have hle : (posSqrtSpec A hA hSA).2.1.2 x ≤ ‖A‖ := by
      refine le_trans (le_abs_self _) ?_
      have hn : ‖A (x : H)‖ = |(posSqrtSpec A hA hSA).2.1.2 x| := by
        rw [hAx, norm_smul, Real.norm_eq_abs, hnorm1, mul_one]
      rw [← hn]; simpa [hnorm1] using A.le_opNorm (x : H)
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using Real.sqrt_le_sqrt hle⟩⟩

/-- The compact positive self-adjoint square root `Q` of a positive compact self-adjoint
operator `A : H →L[ℝ] H`. -/
def compactPosSqrt (A : H →L[ℝ] H) (hA : IsCompactOperator A) (hSA : IsSelfAdjoint A)
    (_hpos : ∀ x : H, 0 ≤ ⟪x, A x⟫_ℝ) : H →L[ℝ] H :=
  ((posSqrtSpec A hA hSA).2.1.1.repr.symm.toLinearIsometry.toContinuousLinearMap).comp
    ((lp.diagonalCLM (p := 2) (posSqrtDiag A hA hSA)).comp
      (posSqrtSpec A hA hSA).2.1.1.repr.toLinearIsometry.toContinuousLinearMap)

private lemma posSqrtDiag_apply (A : H →L[ℝ] H) (hA : IsCompactOperator A)
    (hSA : IsSelfAdjoint A) (x : (posSqrtSpec A hA hSA).1) :
    (posSqrtDiag A hA hSA) x = Real.sqrt ((posSqrtSpec A hA hSA).2.1.2 x) := rfl

private lemma posSqrt_apply_basis (A : H →L[ℝ] H) (hA : IsCompactOperator A)
    (hSA : IsSelfAdjoint A) (hpos : ∀ x : H, 0 ≤ ⟪x, A x⟫_ℝ)
    (x : (posSqrtSpec A hA hSA).1) :
    compactPosSqrt A hA hSA hpos ((posSqrtSpec A hA hSA).2.1.1 x) =
      Real.sqrt ((posSqrtSpec A hA hSA).2.1.2 x) • (posSqrtSpec A hA hSA).2.1.1 x := by
  classical
  rw [compactPosSqrt, comp_apply, comp_apply]
  change (posSqrtSpec A hA hSA).2.1.1.repr.symm
      (lp.diagonalCLM (p := 2) (posSqrtDiag A hA hSA)
        ((posSqrtSpec A hA hSA).2.1.1.repr ((posSqrtSpec A hA hSA).2.1.1 x))) = _
  rw [HilbertBasis.repr_self, lp.diagonalCLM_single, mul_one, posSqrtDiag_apply]
  have hsmul : Real.sqrt ((posSqrtSpec A hA hSA).2.1.2 x) =
      Real.sqrt ((posSqrtSpec A hA hSA).2.1.2 x) • (1 : ℝ) := (mul_one _).symm
  nth_rw 1 [hsmul]
  rw [lp.single_smul, map_smul, HilbertBasis.repr_symm_single]

private lemma posSqrt_eigenval_nonneg (A : H →L[ℝ] H) (hA : IsCompactOperator A)
    (hSA : IsSelfAdjoint A) (hpos : ∀ x : H, 0 ≤ ⟪x, A x⟫_ℝ)
    (x : (posSqrtSpec A hA hSA).1) :
    0 ≤ (posSqrtSpec A hA hSA).2.1.2 x := by
  have hnorm1 : ‖(x : H)‖ = 1 := by
    rw [← congrFun (posSqrtSpec A hA hSA).2.2.1 x]
    exact (posSqrtSpec A hA hSA).2.1.1.orthonormal.1 x
  have hAx : A (x : H) = (posSqrtSpec A hA hSA).2.1.2 x • (x : H) :=
    ((posSqrtSpec A hA hSA).2.2.2 x).apply_eq_smul
  have h0 := hpos (x : H)
  rwa [hAx, inner_smul_right, real_inner_self_eq_norm_sq, hnorm1, one_pow, mul_one] at h0

theorem compactPosSqrt_isSelfAdjoint (A : H →L[ℝ] H) (hA : IsCompactOperator A)
    (hSA : IsSelfAdjoint A) (hpos : ∀ x : H, 0 ≤ ⟪x, A x⟫_ℝ) :
    IsSelfAdjoint (compactPosSqrt A hA hSA hpos) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  let b := (posSqrtSpec A hA hSA).2.1.1
  let d := posSqrtDiag A hA hSA
  have hQ_apply : ∀ y z : H,
      ⟪compactPosSqrt A hA hSA hpos y, z⟫_ℝ = ∑' i, d i * b.repr y i * b.repr z i := by
    intro y z
    have hsum :=
      (compactPosSqrt A hA hSA hpos).hasSum_smul_repr_of_apply_eq_smul b (fun i ↦ d i)
        (fun i ↦ posSqrt_apply_basis A hA hSA hpos i) y
    have hinner : HasSum (fun i ↦ d i * b.repr y i * b.repr z i)
        ⟪z, compactPosSqrt A hA hSA hpos y⟫_ℝ :=
      ((innerSL ℝ z).hasSum hsum).congr_fun fun i ↦ by
        simp only [innerSL_apply_apply, inner_smul_right, b.repr_apply_apply z i,
          real_inner_comm z (b i)]
        ring
    rw [real_inner_comm]; exact hinner.tsum_eq.symm
  intro y z
  change ⟪compactPosSqrt A hA hSA hpos y, z⟫_ℝ = ⟪y, compactPosSqrt A hA hSA hpos z⟫_ℝ
  have hcomm : ⟪y, compactPosSqrt A hA hSA hpos z⟫_ℝ =
      ⟪compactPosSqrt A hA hSA hpos z, y⟫_ℝ :=
    real_inner_comm _ _
  rw [hcomm, hQ_apply y z, hQ_apply z y]
  exact tsum_congr fun i ↦ by ring

theorem compactPosSqrt_isCompactOperator (A : H →L[ℝ] H) (hA : IsCompactOperator A)
    (hSA : IsSelfAdjoint A) (hpos : ∀ x : H, 0 ≤ ⟪x, A x⟫_ℝ) :
    IsCompactOperator (compactPosSqrt A hA hSA hpos) := by
  let b := (posSqrtSpec A hA hSA).2.1.1
  let ν := (posSqrtSpec A hA hSA).2.1.2
  have hb : ∀ x, A (b x) = ν x • b x := fun x ↦ by
    rw [congrFun (posSqrtSpec A hA hSA).2.2.1 x]
    exact ((posSqrtSpec A hA hSA).2.2.2 x).apply_eq_smul
  have htend : Filter.Tendsto ν Filter.cofinite (nhds 0) :=
    hA.tendsto_cofinite_of_orthonormal b.orthonormal hb
  have hsqrt : Filter.Tendsto (fun t : ℝ ↦ ‖Real.sqrt t‖) (nhds 0) (nhds 0) := by
    simpa using (Real.continuous_sqrt.norm).tendsto 0
  have htend_norm : Filter.Tendsto (fun x ↦ ‖posSqrtDiag A hA hSA x‖) Filter.cofinite (nhds 0) :=
    hsqrt.comp htend
  have hdiag : IsCompactOperator (lp.diagonalCLM (p := 2) (posSqrtDiag A hA hSA)) :=
    lp.isCompactOperator_diagonalCLM (posSqrtDiag A hA hSA) htend_norm
  rw [compactPosSqrt]
  exact (hdiag.comp_clm
      ((posSqrtSpec A hA hSA).2.1.1.repr.toLinearIsometry.toContinuousLinearMap)).clm_comp
    ((posSqrtSpec A hA hSA).2.1.1.repr.symm.toLinearIsometry.toContinuousLinearMap)

theorem compactPosSqrt_comp_compactPosSqrt (A : H →L[ℝ] H) (hA : IsCompactOperator A)
    (hSA : IsSelfAdjoint A) (hpos : ∀ x : H, 0 ≤ ⟪x, A x⟫_ℝ) :
    compactPosSqrt A hA hSA hpos ∘L compactPosSqrt A hA hSA hpos = A := by
  let b := (posSqrtSpec A hA hSA).2.1.1
  let Q := compactPosSqrt A hA hSA hpos
  ext x
  have h1 := ((Q ∘L Q).hasSum (b.hasSum_repr x)).tsum_eq
  have h2 := (A.hasSum (b.hasSum_repr x)).tsum_eq
  rw [← h1, ← h2]
  refine tsum_congr fun i ↦ ?_
  rw [map_smul, map_smul]; congr 1
  rw [comp_apply, posSqrt_apply_basis, map_smul, posSqrt_apply_basis, smul_smul,
    Real.mul_self_sqrt (posSqrt_eigenval_nonneg A hA hSA hpos i),
    congrFun (posSqrtSpec A hA hSA).2.2.1 i]
  exact ((posSqrtSpec A hA hSA).2.2.2 i).apply_eq_smul.symm

@[simp]
theorem compactPosSqrt_mul_compactPosSqrt (A : H →L[ℝ] H) (hA : IsCompactOperator A)
    (hSA : IsSelfAdjoint A) (hpos : ∀ x : H, 0 ≤ ⟪x, A x⟫_ℝ) :
    compactPosSqrt A hA hSA hpos * compactPosSqrt A hA hSA hpos = A :=
  compactPosSqrt_comp_compactPosSqrt A hA hSA hpos

theorem inner_compactPosSqrt_self (A : H →L[ℝ] H) (hA : IsCompactOperator A)
    (hSA : IsSelfAdjoint A) (hpos : ∀ x : H, 0 ≤ ⟪x, A x⟫_ℝ) (y : H) :
    ‖compactPosSqrt A hA hSA hpos y‖ ^ 2 = ⟪y, A y⟫_ℝ := by
  let Q := compactPosSqrt A hA hSA hpos
  have hQsymm := isSelfAdjoint_iff_isSymmetric.mp (compactPosSqrt_isSelfAdjoint A hA hSA hpos)
  rw [← real_inner_self_eq_norm_sq, hQsymm.apply_clm y (Q y)]
  change ⟪y, (Q ∘L Q) y⟫_ℝ = ⟪y, A y⟫_ℝ
  rw [compactPosSqrt_comp_compactPosSqrt]

theorem compactPosSqrt_nonneg (A : H →L[ℝ] H) (hA : IsCompactOperator A)
    (hSA : IsSelfAdjoint A) (hpos : ∀ x : H, 0 ≤ ⟪x, A x⟫_ℝ) (x : H) :
    0 ≤ ⟪x, compactPosSqrt A hA hSA hpos x⟫_ℝ := by
  let b := (posSqrtSpec A hA hSA).2.1.1
  let ν := (posSqrtSpec A hA hSA).2.1.2
  have hsum := hasSum_inner_of_hilbertBasis (compactPosSqrt A hA hSA hpos) b
    (fun i ↦ Real.sqrt (ν i)) (posSqrt_apply_basis A hA hSA hpos) x
  exact hasSum_le (fun i ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) hasSum_zero hsum

private lemma norm_pow_two_pow_of_isSelfAdjoint {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (k : ℕ) : ‖T ^ (2 ^ k)‖ = ‖T‖ ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow_sa : IsSelfAdjoint (T ^ (2 ^ k)) := hT.pow (2 ^ k)
    have hsq : ‖(T ^ (2 ^ k)) ^ 2‖ = ‖T ^ (2 ^ k)‖ ^ 2 := by
      rw [pow_two]
      nth_rw 1 [← hpow_sa.star_eq]
      calc ‖star (T ^ (2 ^ k)) * T ^ (2 ^ k)‖
          = ‖T ^ (2 ^ k)‖ * ‖T ^ (2 ^ k)‖ := CStarRing.norm_star_mul_self
        _ = ‖T ^ (2 ^ k)‖ ^ 2 := (pow_two _).symm
    rw [pow_succ, pow_mul, hsq, ih, ← pow_mul]

/-- For every bounded self-adjoint operator `T` on a real Hilbert space,
`gelfandRadius T = ‖T‖`. -/
theorem gelfandRadius_eq_norm_of_isSelfAdjoint {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) :
    gelfandRadius T = ‖T‖ := by
  have htend := (tendsto_gelfandRadius T).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hconst : (fun k : ℕ ↦ ‖T ^ (2 ^ k)‖ ^ ((2 ^ k : ℕ) : ℝ)⁻¹) = fun _ ↦ ‖T‖ := by
    ext k
    rw [norm_pow_two_pow_of_isSelfAdjoint hT k, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg T)]
    have hne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_inv_cancel₀ hne, Real.rpow_one]
  rw [Function.comp_def, hconst] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- **Rayleigh quotient spectral radius formula.** For any bounded self-adjoint operator `T` on a
real Hilbert space, `gelfandRadius T = sSup { |⟪x, T x⟫_ℝ| | ‖x‖ = 1 }` (equal to `0` when
`Subsingleton H`). -/
theorem gelfandRadius_eq_sSup_abs_rayleigh {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) :
    gelfandRadius T = sSup {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = |⟪x, T x⟫_ℝ|} := by
  rw [gelfandRadius_eq_norm_of_isSelfAdjoint hT]
  by_cases hnt : Nontrivial H
  · have hnonempty : {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = |⟪x, T x⟫_ℝ|}.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
      refine ⟨|⟪‖x₀‖⁻¹ • x₀, T (‖x₀‖⁻¹ • x₀)⟫_ℝ|, ‖x₀‖⁻¹ • x₀, ?_, rfl⟩
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
    have hbdd : BddAbove {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = |⟪x, T x⟫_ℝ|} := by
      refine ⟨‖T‖, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      calc |⟪x, T x⟫_ℝ| ≤ ‖x‖ * ‖T x‖ := abs_real_inner_le_norm x (T x)
        _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x)
        _ = ‖T‖ := by rw [hx]; ring
    rw [T.norm_eq_iSup_rayleighQuotient hT.isSymmetric]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun x ↦ ?_
      by_cases hx : x = 0
      · subst hx
        simp only [rayleighQuotient_apply_zero, abs_zero]
        obtain ⟨r, hr⟩ := hnonempty
        obtain ⟨u, _, rfl⟩ := hr
        exact (abs_nonneg _).trans (le_csSup hbdd ⟨u, ‹_›, rfl⟩)
      · let u := ‖x‖⁻¹ • x
        have hu1 : ‖u‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
        have hray : |T.rayleighQuotient x| = |⟪u, T u⟫_ℝ| := by
          rw [← T.rayleigh_smul x (inv_ne_zero (norm_ne_zero_iff.mpr hx))]
          simp only [u, rayleighQuotient, reApplyInnerSelf_apply, RCLike.re_to_real, hu1,
            one_pow, div_one, real_inner_comm]
        rw [hray]
        exact le_csSup hbdd ⟨u, hu1, rfl⟩
    · refine Real.sSup_le ?_ (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
      rintro _ ⟨x, hx, rfl⟩
      have hray : |⟪x, T x⟫_ℝ| = |T.rayleighQuotient x| := by
        simp [rayleighQuotient, reApplyInnerSelf_apply, hx, real_inner_comm]
      rw [hray]; exact le_ciSup T.bddAbove_rayleighQuotient x
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Subsingleton.elim T 0, norm_zero]
    have hempty : {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = |⟪x, (0 : H →L[ℝ] H) x⟫_ℝ|} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx
      rw [Subsingleton.elim x 0, norm_zero] at hx
      exact False.elim (zero_ne_one hx)
    rw [hempty, Real.sSup_empty]

/-- For positive self-adjoint `T`, `gelfandRadius T = sSup { ⟪x, T x⟫_ℝ | ‖x‖ = 1 }`. -/
theorem gelfandRadius_eq_sSup_rayleigh_of_nonneg {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (hpos : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) :
    gelfandRadius T = sSup {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = ⟪x, T x⟫_ℝ} := by
  rw [gelfandRadius_eq_sSup_abs_rayleigh hT]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ by rw [abs_of_nonneg (hpos x)]

/-- **Rayleigh formula for `Q * M * Q`.** If `Q = compactPosSqrt A hA hSA hpos` and `M` is bounded,
self-adjoint, and positive, then
`gelfandRadius (Q * M * Q) = sSup { ⟪Q x, M (Q x)⟫_ℝ | ‖x‖ = 1 }`. -/
theorem gelfandRadius_compactPosSqrt_comp {A : H →L[ℝ] H} (hA : IsCompactOperator A)
    (hSA : IsSelfAdjoint A) (hpos : ∀ x : H, 0 ≤ ⟪x, A x⟫_ℝ) {M : H →L[ℝ] H}
    (hMSA : IsSelfAdjoint M) (hMpos : ∀ x : H, 0 ≤ ⟪x, M x⟫_ℝ) :
    gelfandRadius (compactPosSqrt A hA hSA hpos * M * compactPosSqrt A hA hSA hpos) =
      sSup {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧
        r = ⟪compactPosSqrt A hA hSA hpos x, M (compactPosSqrt A hA hSA hpos x)⟫_ℝ} := by
  let Q := compactPosSqrt A hA hSA hpos
  have hQSA := compactPosSqrt_isSelfAdjoint A hA hSA hpos
  have hQMQ_SA : IsSelfAdjoint (Q * M * Q) := by
    rw [IsSelfAdjoint, star_mul, star_mul, hQSA.star_eq, hMSA.star_eq, mul_assoc]
  have hQMQ_pos : ∀ x : H, 0 ≤ ⟪x, (Q * M * Q) x⟫_ℝ := fun x ↦ by
    change 0 ≤ ⟪x, Q (M (Q x))⟫_ℝ
    rw [← (isSelfAdjoint_iff_isSymmetric.mp hQSA).apply_clm x (M (Q x))]
    exact hMpos (Q x)
  rw [gelfandRadius_eq_sSup_rayleigh_of_nonneg hQMQ_SA hQMQ_pos]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  change r = ⟪x, Q (M (Q x))⟫_ℝ ↔ _
  rw [← (isSelfAdjoint_iff_isSymmetric.mp hQSA).apply_clm x (M (Q x))]

end PosSqrtRayleigh

/-! ## Section 6: Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma diagOpFin2_apply_basis (a b : ℝ) (i : Fin 2) :
    diagOpFin2 a b (EuclideanSpace.single i 1) =
      (if i = 0 then a else b) • EuclideanSpace.single i 1 := by
  ext j; fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]

private noncomputable def fin2Basis : HilbertBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis

private lemma fin2Basis_apply (i : Fin 2) : fin2Basis i = EuclideanSpace.single i 1 := by
  simp [fin2Basis, EuclideanSpace.basisFun_apply]

/-- **Positive witness (simple inertia & pole).** On `EuclideanSpace ℝ (Fin 2)`, `diagOpFin2 2 (-1)`
has `posInertia = 1`, `negInertia = 1`, unique positive eigenvalue `2`, simple spectral pole `2`
for its complexification, and preserves both inertias under congruence by `diagOpFin2 3 5`. -/
theorem witness_diagOpFin2_posInertia_one :
    (diagOpFin2 2 (-1)).posInertia = 1 ∧
      (diagOpFin2 2 (-1)).negInertia = 1 ∧
      (∀ μ : ℝ, 0 < μ → μ ∈ spectrum ℝ (diagOpFin2 2 (-1)) → μ = 2) ∧
      ((diagOpFin2 2 (-1)).complexify.toLinearMap.toPMap ⊤).IsSimpleSpectralPole 2 ∧
      ((diagOpFin2 3 5).adjoint ∘L diagOpFin2 2 (-1) ∘L diagOpFin2 3 5).posInertia = 1 := by
  have hb : ∀ i : Fin 2, diagOpFin2 2 (-1) (fin2Basis i) =
      (if i = 0 then (2 : ℝ) else -1) • fin2Basis i := fun i ↦ by
    rw [fin2Basis_apply, diagOpFin2_apply_basis]
  have hpos : (diagOpFin2 2 (-1)).posInertia = 1 := by
    rw [posInertia_eq_enatCard_of_hilbertBasis _ fin2Basis _ hb]
    have hcard : ({i : Fin 2 // 0 < if i = 0 then (2 : ℝ) else -1}) ≃ Unit :=
      { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨0, by norm_num⟩
        left_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> [rfl; (exfalso; norm_num at hi)]
        right_inv := fun _ ↦ rfl }
    rw [ENat.card_congr hcard, ENat.card_eq_coe_fintype_card]; simp
  have hneg : (diagOpFin2 2 (-1)).negInertia = 1 := by
    rw [negInertia_eq_enatCard_of_hilbertBasis _ fin2Basis _ hb]
    have hcard : ({i : Fin 2 // (if i = 0 then (2 : ℝ) else -1) < 0}) ≃ Unit :=
      { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨1, by norm_num⟩
        left_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> [(exfalso; norm_num at hi); rfl]
        right_inv := fun _ ↦ rfl }
    rw [ENat.card_congr hcard, ENat.card_eq_coe_fintype_card]; simp
  obtain ⟨r, _, _, _, huniq, _, _, _, _, _, hpole, _⟩ :=
    exists_unique_pos_eigenvalue_of_posInertia_eq_one
      (isCompactOperator_diagOpFin2 2 (-1)) (isSelfAdjoint_diagOpFin2 2 (-1)) hpos
  have h2_spec : (2 : ℝ) ∈ spectrum ℝ (diagOpFin2 2 (-1)) := by
    refine spectrum.mem_iff.mpr fun hu ↦ ?_
    obtain ⟨g, hg⟩ := hu.exists_left_inv
    have h0 : (algebraMap ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 2 -
        diagOpFin2 2 (-1)) (EuclideanSpace.single 0 1) = 0 := by
      ext j; fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one, EuclideanSpace.single]
    have hge := congrArg (fun f : _ →L[ℝ] _ ↦ f (EuclideanSpace.single 0 1)) hg
    change g ((algebraMap ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 2 -
        diagOpFin2 2 (-1)) (EuclideanSpace.single 0 1)) = EuclideanSpace.single 0 1 at hge
    rw [h0, map_zero] at hge
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hge
    simp [EuclideanSpace.single] at h1
  have hr2 : r = 2 := (huniq 2 (by norm_num) h2_spec).symm
  subst hr2
  let M : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.equivOfInverse (diagOpFin2 3 5) (diagOpFin2 (1 / 3) (1 / 5))
      (fun x ↦ by ext i; fin_cases i <;> simp)
      (fun x ↦ by ext i; fin_cases i <;> simp)
  have hsyl :
      ((diagOpFin2 3 5).adjoint ∘L diagOpFin2 2 (-1) ∘L diagOpFin2 3 5).posInertia = 1 := by
    change (M.toContinuousLinearMap.adjoint ∘L diagOpFin2 2 (-1) ∘L
      M.toContinuousLinearMap).posInertia = 1
    rw [posInertia_adjoint_comp_eq, hpos]
  exact ⟨hpos, hneg, huniq, hpole, hsyl⟩

/-- **Positive witness (square root and Gelfand radius).** For `diagOpFin2 4 9`, its positive
square root squares to `diagOpFin2 4 9` and has `gelfandRadius (diagOpFin2 4 9) = 9`. -/
theorem witness_diagOpFin2_posSqrt_rayleigh :
    let A := diagOpFin2 4 9
    have hpos : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪x, A x⟫_ℝ := fun x ↦ by
      simp only [A, PiLp.inner_apply, Fin.sum_univ_two, diagOpFin2_apply, Fin.isValue,
        ↓reduceIte, one_ne_zero, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    let Q := compactPosSqrt A (isCompactOperator_diagOpFin2 4 9)
      (isSelfAdjoint_diagOpFin2 4 9) hpos
    Q * Q = A ∧ gelfandRadius A = 9 := by
  intro A hpos Q
  refine ⟨compactPosSqrt_mul_compactPosSqrt A _ _ hpos, ?_⟩
  rw [gelfandRadius_eq_sSup_rayleigh_of_nonneg (isSelfAdjoint_diagOpFin2 4 9) hpos]
  have hbd : ∀ r ∈ {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 ∧ r = ⟪x, A x⟫_ℝ},
      r ≤ 9 := by
    rintro _ ⟨x, hx, rfl⟩
    have hxsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ ↦ t ^ 2) hx
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hval : ⟪x, A x⟫_ℝ = 4 * x 0 ^ 2 + 9 * x 1 ^ 2 := by
      simp [A, PiLp.inner_apply, Fin.sum_univ_two]; ring
    rw [hval]; nlinarith [sq_nonneg (x 0)]
  refine le_antisymm (Real.sSup_le hbd (by norm_num)) ?_
  refine le_csSup ⟨9, hbd⟩ ⟨EuclideanSpace.single 1 1, by simp [EuclideanSpace.single], ?_⟩
  simp [PiLp.inner_apply, EuclideanSpace.single]

/-- **Sharpness witness.** `diagOpFin2 1 1` has `posInertia = 2 ≠ 1`, and congruence by the
rank-one projection `diagOpFin2 1 0` strictly decreases `posInertia` of `diagOpFin2 (-1) 2`. -/
theorem witness_diagOpFin2_sharpness :
    (diagOpFin2 1 1).posInertia = 2 ∧
      ((diagOpFin2 1 0).adjoint ∘L diagOpFin2 (-1) 2 ∘L diagOpFin2 1 0).posInertia <
        (diagOpFin2 (-1) 2).posInertia := by
  have hb1 : ∀ i : Fin 2, diagOpFin2 1 1 (fin2Basis i) = (1 : ℝ) • fin2Basis i := fun i ↦ by
    rw [fin2Basis_apply, diagOpFin2_apply_basis]; simp
  have hpos1 : (diagOpFin2 1 1).posInertia = 2 := by
    rw [posInertia_eq_enatCard_of_hilbertBasis _ fin2Basis _ hb1]
    have hcard : ({i : Fin 2 // (0 : ℝ) < 1}) ≃ Fin 2 :=
      { toFun := Subtype.val, invFun := fun i ↦ ⟨i, by norm_num⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [ENat.card_congr hcard, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; rfl
  have hb2 : ∀ i : Fin 2, diagOpFin2 (-1) 2 (fin2Basis i) =
      (if i = 0 then (-1 : ℝ) else 2) • fin2Basis i := fun i ↦ by
    rw [fin2Basis_apply, diagOpFin2_apply_basis]
  have hpos2 : (diagOpFin2 (-1) 2).posInertia = 1 := by
    rw [posInertia_eq_enatCard_of_hilbertBasis _ fin2Basis _ hb2]
    have hcard : ({i : Fin 2 // 0 < if i = 0 then (-1 : ℝ) else 2}) ≃ Unit :=
      { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨1, by norm_num⟩
        left_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> [(exfalso; norm_num at hi); rfl]
        right_inv := fun _ ↦ rfl }
    rw [ENat.card_congr hcard, ENat.card_eq_coe_fintype_card]; simp
  have hcomp0 :
      ((diagOpFin2 1 0).adjoint ∘L diagOpFin2 (-1) 2 ∘L diagOpFin2 1 0).posInertia = 0 := by
    rw [posInertia_eq_zero_iff]
    intro x
    rw [comp_apply, comp_apply, adjoint_inner_right]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, diagOpFin2_apply, Fin.isValue, ↓reduceIte,
      one_mul, zero_mul, one_ne_zero, mul_zero, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (x 0)]
  rw [hcomp0, hpos2]
  exact ⟨hpos1, zero_lt_one⟩

end Witnesses

end ContinuousLinearMap

end
