/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.Sectorial
public import Mathlib.Analysis.Complex.Circle

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# von Neumann's Classification of `(1, 1)` Self-Adjoint Extensions

This module develops von Neumann's one-parameter classification of all self-adjoint extensions
for a densely defined closed symmetric operator `T : H →ₗ.[ℂ] H` on a complex Hilbert space `H`
having deficiency indices `(1, 1)`.

## Main declarations

* `LinearPMap.oneParamExtensionDom`, `LinearPMap.oneParamExtensionDom_def`,
  `LinearPMap.mem_oneParamExtensionDom_iff`, `LinearPMap.domain_le_oneParamExtensionDom`:
  the extension domain `dom(T) + ℂ (v_+ + ζ v_-)` for `ζ ∈ Circle`.
* `LinearPMap.oneParamExtension`, `LinearPMap.oneParamExtension_def`,
  `LinearPMap.oneParamExtension_domain`, `LinearPMap.oneParamExtension_apply`,
  `LinearPMap.le_oneParamExtension`, `LinearPMap.oneParamExtension_le_adjoint`,
  `LinearPMap.oneParamExtension_apply_decomp`:
  the one-parameter family of extensions `T_ζ = T† |_{dom(T) + ℂ (v_+ + ζ v_-)}`.
* `LinearPMap.inner_adjoint_sub_adjoint_inner_of_decomp`: the symplectic boundary identity
  `⟪u, T† v⟫ - ⟪T† u, v⟫ = 2i (⟪u_+, v_+⟫ - ⟪u_-, v_-⟫)` in von Neumann's first formula.
* `LinearPMap.isFormalAdjoint_oneParamExtension`,
  `LinearPMap.isSelfAdjoint_oneParamExtension`, `LinearPMap.oneParamExtension_injective`,
  `LinearPMap.existsUnique_oneParamExtension_of_isSelfAdjoint`:
  symmetry, self-adjointness, injectivity in `ζ ∈ Circle`, and exhaustiveness over all
  self-adjoint extensions when `T` is densely defined, closed, symmetric with deficiency indices
  `(1, 1)` and unit deficiency vectors `‖v_+‖ = ‖v_-‖ = 1`.
* `LinearPMap.oneParamExtensionEquivCircle`, `LinearPMap.oneParamExtensionAngle`,
  `LinearPMap.not_isEssentiallySelfAdjoint_of_closure_hasDeficiencyIndicesOneOne`,
  `LinearPMap.oneParamExtensionEquivCircleOfClosure`:
  the canonical bijection `{A // T ≤ A ∧ IsSelfAdjoint A} ≃ Circle`, angular parametrization
  via `Circle.exp θ`, and transfer to any densely defined symmetric operator whose closure has
  deficiency indices `(1, 1)`.
* `LinearPMap.exists_oneParamExtension_witness_l2`,
  `LinearPMap.not_isFormalAdjoint_nonUnitScalarExtension`:
  concrete positive witness on `ℓ²(ℕ, ℂ)` with deficiency indices `(1, 1)` and distinct
  self-adjoint extensions at `ζ = 1` and `ζ = -1`, together with a negative sharpness witness
  showing that `v_+ + (2 : ℂ) • v_-` fails symmetry.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis,
  Self-Adjointness*, Academic Press (1975), Section X.1 (Theorem X.2).
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapter 13.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Springer (1980), Section 8.2.
-/

@[expose] public section

noncomputable section

open Complex
open scoped InnerProductSpace LinearPMap ComplexConjugate

namespace LinearPMap

/-! ### Extension domains and one-parameter extensions -/

section ExtensionDomain

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The extension domain `dom(T) + ℂ (vPlus + (ζ : ℂ) • vMinus)` associated with a partial
linear map `T`, vectors `vPlus vMinus : H`, and a circle parameter `ζ : Circle`. -/
def oneParamExtensionDom (T : H →ₗ.[ℂ] H) (vPlus vMinus : H) (ζ : Circle) : Submodule ℂ H where
  carrier := {x : H | ∃ (x₀ : T.domain) (c : ℂ), x = (x₀ : H) + c • (vPlus + (ζ : ℂ) • vMinus)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨x₀, cx, rfl⟩ ⟨y₀, cy, rfl⟩
    refine ⟨x₀ + y₀, cx + cy, ?_⟩; simp only [Submodule.coe_add, add_smul]; abel
  smul_mem' := by
    rintro a x ⟨x₀, cx, rfl⟩
    exact ⟨a • x₀, a * cx, by simp only [Submodule.coe_smul, smul_add, smul_smul, mul_assoc]⟩

/-- Definitional carrier characterization of `LinearPMap.oneParamExtensionDom`. -/
theorem oneParamExtensionDom_def (T : H →ₗ.[ℂ] H) (vPlus vMinus : H) (ζ : Circle) :
    (oneParamExtensionDom T vPlus vMinus ζ : Set H) =
      {x : H | ∃ (x₀ : T.domain) (c : ℂ), x = (x₀ : H) + c • (vPlus + (ζ : ℂ) • vMinus)} := rfl

@[simp, grind =]
theorem mem_oneParamExtensionDom_iff (T : H →ₗ.[ℂ] H) (vPlus vMinus : H) (ζ : Circle) (x : H) :
    x ∈ oneParamExtensionDom T vPlus vMinus ζ ↔
      ∃ (x₀ : T.domain) (c : ℂ), x = (x₀ : H) + c • (vPlus + (ζ : ℂ) • vMinus) := Iff.rfl

/-- The domain of `T` is contained in `oneParamExtensionDom T vPlus vMinus ζ`. -/
theorem domain_le_oneParamExtensionDom (T : H →ₗ.[ℂ] H) (vPlus vMinus : H) (ζ : Circle) :
    T.domain ≤ oneParamExtensionDom T vPlus vMinus ζ := fun x hx ↦ ⟨⟨x, hx⟩, 0, by simp⟩

end ExtensionDomain

section OneParamExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem oneParamExtensionDom_le_adjoint_domain {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    {vPlus vMinus : H} (hvPlus : vPlus ∈ T.deficiencyPlus)
    (hvMinus : vMinus ∈ T.deficiencyMinus) (ζ : Circle) :
    oneParamExtensionDom T vPlus vMinus ζ ≤ T†.domain := by
  rintro x ⟨x₀, c, rfl⟩
  exact T†.domain.add_mem ((hsym.le_adjoint hd).1 x₀.2)
    (T†.domain.smul_mem c (T†.domain.add_mem (T.deficiencyPlus_le_adjoint_domain hvPlus)
      (T†.domain.smul_mem (ζ : ℂ) (T.deficiencyMinus_le_adjoint_domain hvMinus))))

/-- **von Neumann one-parameter extension.** Given a partial linear map `T`, vectors
`vPlus vMinus : H`, and a circle parameter `ζ : Circle`, `oneParamExtension T vPlus vMinus ζ`
restricts `T†` to `oneParamExtensionDom T vPlus vMinus ζ`. When `T` is densely defined and
symmetric with `vPlus ∈ K_+(T)` and `vMinus ∈ K_-(T)`, its domain equals
`oneParamExtensionDom T vPlus vMinus ζ` and it extends `T`. -/
def oneParamExtension (T : H →ₗ.[ℂ] H) (vPlus vMinus : H) (ζ : Circle) : H →ₗ.[ℂ] H :=
  T†.domRestrict (oneParamExtensionDom T vPlus vMinus ζ)

/-- Definitional expansion of `LinearPMap.oneParamExtension`. -/
theorem oneParamExtension_def (T : H →ₗ.[ℂ] H) (vPlus vMinus : H) (ζ : Circle) :
    oneParamExtension T vPlus vMinus ζ =
      T†.domRestrict (oneParamExtensionDom T vPlus vMinus ζ) := rfl

/-- `oneParamExtension` is a restriction of `T†`. -/
theorem oneParamExtension_le_adjoint (T : H →ₗ.[ℂ] H) (vPlus vMinus : H) (ζ : Circle) :
    oneParamExtension T vPlus vMinus ζ ≤ T† := domRestrict_le

/-- Under density, symmetry, and deficiency memberships `vPlus ∈ K_+(T)` and `vMinus ∈ K_-(T)`,
the domain of `oneParamExtension T vPlus vMinus ζ` equals `oneParamExtensionDom T vPlus vMinus ζ`.
-/
theorem oneParamExtension_domain {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) {vPlus vMinus : H} (hvPlus : vPlus ∈ T.deficiencyPlus)
    (hvMinus : vMinus ∈ T.deficiencyMinus) (ζ : Circle) :
    (oneParamExtension T vPlus vMinus ζ).domain = oneParamExtensionDom T vPlus vMinus ζ := by
  rw [oneParamExtension_def, domRestrict_domain,
    inf_eq_left.mpr (oneParamExtensionDom_le_adjoint_domain hd hsym hvPlus hvMinus ζ)]

/-- `oneParamExtension` extends `T` whenever `T` is densely defined and symmetric. -/
theorem le_oneParamExtension {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (vPlus vMinus : H) (ζ : Circle) :
    T ≤ oneParamExtension T vPlus vMinus ζ := by
  have hle := hsym.le_adjoint hd
  refine ⟨le_inf (domain_le_oneParamExtensionDom T vPlus vMinus ζ) hle.1, fun x y hxy ↦ ?_⟩
  exact (hle.2 (x := x) (y := ⟨(y : H),
    (oneParamExtension_le_adjoint T vPlus vMinus ζ).1 y.2⟩) hxy).trans
    ((oneParamExtension_le_adjoint T vPlus vMinus ζ).2 rfl).symm

@[simp]
theorem oneParamExtension_apply (T : H →ₗ.[ℂ] H) (vPlus vMinus : H) (ζ : Circle)
    (x : (oneParamExtension T vPlus vMinus ζ).domain) :
    oneParamExtension T vPlus vMinus ζ x =
      T† ⟨(x : H), (oneParamExtension_le_adjoint T vPlus vMinus ζ).1 x.2⟩ :=
  (oneParamExtension_le_adjoint T vPlus vMinus ζ).2 rfl

/-- Explicit action of `oneParamExtension` on decomposed vectors
`x = x₀ + c • (vPlus + (ζ : ℂ) • vMinus)`. -/
theorem oneParamExtension_apply_decomp {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) {vPlus vMinus : H} (hvPlus : vPlus ∈ T.deficiencyPlus)
    (hvMinus : vMinus ∈ T.deficiencyMinus) (ζ : Circle)
    (x : (oneParamExtension T vPlus vMinus ζ).domain) (x₀ : T.domain) (c : ℂ)
    (hx : (x : H) = (x₀ : H) + c • (vPlus + (ζ : ℂ) • vMinus)) :
    oneParamExtension T vPlus vMinus ζ x =
      T x₀ + (c * I) • vPlus - (c * (ζ : ℂ) * I) • vMinus := by
  have hx' : (x : H) = (x₀ : H) + ((⟨c • vPlus, T.deficiencyPlus.smul_mem c hvPlus⟩ :
      T.deficiencyPlus) : H) + ((⟨(c * (ζ : ℂ)) • vMinus,
      T.deficiencyMinus.smul_mem (c * (ζ : ℂ)) hvMinus⟩ : T.deficiencyMinus) : H) := by
    rw [hx]; simp only [smul_add, smul_smul]; abel
  rw [oneParamExtension_apply, adjoint_apply_of_decomp hd hsym _ x₀
    ⟨c • vPlus, T.deficiencyPlus.smul_mem c hvPlus⟩
    ⟨(c * (ζ : ℂ)) • vMinus, T.deficiencyMinus.smul_mem (c * (ζ : ℂ)) hvMinus⟩ hx']
  simp only [smul_smul, mul_comm I c, mul_comm I (c * (ζ : ℂ)), mul_assoc]

end OneParamExtension

/-! ### Symplectic boundary identity and symmetry of extensions -/

section SymplecticIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Symplectic boundary identity in von Neumann's first formula.** For a densely defined
symmetric operator `T` and any `u, v ∈ T†.domain` decomposed as `u = u₀ + u₊ + u₋` and
`v = v₀ + v₊ + v₋` with `u₀, v₀ ∈ T.domain`, `u₊, v₊ ∈ K_+(T)`, and `u₋, v₋ ∈ K_-(T)`,
`⟪u, T† v⟫ - ⟪T† u, v⟫ = 2i (⟪u₊, v₊⟫ - ⟪u₋, v₋⟫)`. -/
theorem inner_adjoint_sub_adjoint_inner_of_decomp {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    {u v : T†.domain} {u₀ v₀ : T.domain}
    {uPlus vPlus : T.deficiencyPlus} {uMinus vMinus : T.deficiencyMinus}
    (hu : (u : H) = (u₀ : H) + (uPlus : H) + (uMinus : H))
    (hv : (v : H) = (v₀ : H) + (vPlus : H) + (vMinus : H)) :
    ⟪(u : H), T† v⟫_ℂ - ⟪T† u, (v : H)⟫_ℂ =
      2 * Complex.I * (⟪(uPlus : H), (vPlus : H)⟫_ℂ - ⟪(uMinus : H), (vMinus : H)⟫_ℂ) := by
  have hTu : T† u = T u₀ + I • (uPlus : H) - I • (uMinus : H) :=
    adjoint_apply_of_decomp hd hsym u u₀ uPlus uMinus hu
  have hTv : T† v = T v₀ + I • (vPlus : H) - I • (vMinus : H) :=
    adjoint_apply_of_decomp hd hsym v v₀ vPlus vMinus hv
  have hu₀vPlus : ⟪T u₀, (vPlus : H)⟫_ℂ = I * ⟪(u₀ : H), (vPlus : H)⟫_ℂ := by
    obtain ⟨hD, hE⟩ := (mem_deficiencyPlus_iff T _).mp vPlus.2
    have h := (adjoint_isFormalAdjoint hd).symm u₀ ⟨(vPlus : H), hD⟩
    rwa [hE, inner_smul_right] at h
  have hu₀vMinus : ⟪T u₀, (vMinus : H)⟫_ℂ = -I * ⟪(u₀ : H), (vMinus : H)⟫_ℂ := by
    obtain ⟨hD, hE⟩ := (mem_deficiencyMinus_iff T _).mp vMinus.2
    have h := (adjoint_isFormalAdjoint hd).symm u₀ ⟨(vMinus : H), hD⟩
    rw [hE, inner_smul_right] at h; simpa only [neg_mul] using h
  have huPlusv₀ : ⟪(uPlus : H), T v₀⟫_ℂ = -I * ⟪(uPlus : H), (v₀ : H)⟫_ℂ := by
    obtain ⟨hD, hE⟩ := (mem_deficiencyPlus_iff T _).mp uPlus.2
    have h := adjoint_isFormalAdjoint hd ⟨(uPlus : H), hD⟩ v₀
    rw [hE, inner_smul_left, Complex.conj_I] at h; exact h.symm
  have huMinusv₀ : ⟪(uMinus : H), T v₀⟫_ℂ = I * ⟪(uMinus : H), (v₀ : H)⟫_ℂ := by
    obtain ⟨hD, hE⟩ := (mem_deficiencyMinus_iff T _).mp uMinus.2
    have h := adjoint_isFormalAdjoint hd ⟨(uMinus : H), hD⟩ v₀
    rw [hE, inner_smul_left, _root_.map_neg, Complex.conj_I, neg_neg] at h; exact h.symm
  have hT₀ : ⟪(u₀ : H), T v₀⟫_ℂ = ⟪T u₀, (v₀ : H)⟫_ℂ := (hsym u₀ v₀).symm
  rw [hu, hv, hTu, hTv]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  rw [hu₀vPlus, hu₀vMinus, huPlusv₀, huMinusv₀, hT₀]; ring

private theorem inner_symplectic_oneParam {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    {vPlus vMinus : H} (hvPlus : vPlus ∈ T.deficiencyPlus)
    (hvMinus : vMinus ∈ T.deficiencyMinus) (hnorm : ‖vPlus‖ = ‖vMinus‖)
    (ζ : Circle) (u v : (oneParamExtension T vPlus vMinus ζ).domain) :
    ⟪(u : H), oneParamExtension T vPlus vMinus ζ v⟫_ℂ =
      ⟪oneParamExtension T vPlus vMinus ζ u, (v : H)⟫_ℂ := by
  obtain ⟨u₀, a, hua⟩ := (mem_oneParamExtensionDom_iff T vPlus vMinus ζ (u : H)).mp
    ((oneParamExtension_domain hd hsym hvPlus hvMinus ζ) ▸ u.2)
  obtain ⟨v₀, b, hvb⟩ := (mem_oneParamExtensionDom_iff T vPlus vMinus ζ (v : H)).mp
    ((oneParamExtension_domain hd hsym hvPlus hvMinus ζ) ▸ v.2)
  have hua' : (u : H) = (u₀ : H) +
      ((⟨a • vPlus, T.deficiencyPlus.smul_mem a hvPlus⟩ : T.deficiencyPlus) : H) +
      ((⟨(a * (ζ : ℂ)) • vMinus,
        T.deficiencyMinus.smul_mem (a * (ζ : ℂ)) hvMinus⟩ : T.deficiencyMinus) : H) := by
    rw [hua]; simp only [smul_add, smul_smul]; abel
  have hvb' : (v : H) = (v₀ : H) +
      ((⟨b • vPlus, T.deficiencyPlus.smul_mem b hvPlus⟩ : T.deficiencyPlus) : H) +
      ((⟨(b * (ζ : ℂ)) • vMinus,
        T.deficiencyMinus.smul_mem (b * (ζ : ℂ)) hvMinus⟩ : T.deficiencyMinus) : H) := by
    rw [hvb]; simp only [smul_add, smul_smul]; abel
  have hsymp := inner_adjoint_sub_adjoint_inner_of_decomp hd hsym
    (u := ⟨(u : H), (oneParamExtension_le_adjoint T vPlus vMinus ζ).1 u.2⟩)
    (v := ⟨(v : H), (oneParamExtension_le_adjoint T vPlus vMinus ζ).1 v.2⟩) hua' hvb'
  have hdiff : ⟪(u : H), oneParamExtension T vPlus vMinus ζ v⟫_ℂ -
      ⟪oneParamExtension T vPlus vMinus ζ u, (v : H)⟫_ℂ =
      2 * Complex.I * (conj a * b * (⟪vPlus, vPlus⟫_ℂ -
        (conj (ζ : ℂ) * (ζ : ℂ)) * ⟪vMinus, vMinus⟫_ℂ)) := by
    rw [oneParamExtension_apply, oneParamExtension_apply, hsymp]
    simp only [inner_smul_left, inner_smul_right, _root_.map_mul]
    ring
  have hζ : conj (ζ : ℂ) * (ζ : ℂ) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  have hvv : ⟪vPlus, vPlus⟫_ℂ = ⟪vMinus, vMinus⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm]
  rw [hζ, one_mul, hvv, sub_self, mul_zero, mul_zero] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Every `oneParamExtension` constructed from equal-norm deficiency vectors `‖vPlus‖ = ‖vMinus‖`
is formally self-adjoint (symmetric). -/
theorem isFormalAdjoint_oneParamExtension {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) {vPlus vMinus : H} (hvPlus : vPlus ∈ T.deficiencyPlus)
    (hvMinus : vMinus ∈ T.deficiencyMinus) (hnorm : ‖vPlus‖ = ‖vMinus‖) (ζ : Circle) :
    (oneParamExtension T vPlus vMinus ζ).IsFormalAdjoint (oneParamExtension T vPlus vMinus ζ) :=
  fun u v ↦ (inner_symplectic_oneParam hd hsym hvPlus hvMinus hnorm ζ u v).symm

end SymplecticIdentity

/-! ### Self-adjointness, injectivity, and classification theorem -/

section Classification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma mem_deficiencySubspace_exists_smul {T : H →ₗ.[ℂ] H} {z : ℂ}
    (hfin : Module.finrank ℂ (T.deficiencySubspace z) = 1) {v : H}
    (hv : v ∈ T.deficiencySubspace z) (hv_ne : v ≠ 0) {w : H} (hw : w ∈ T.deficiencySubspace z) :
    ∃ a : ℂ, w = a • v := by
  have _ : FiniteDimensional ℂ (T.deficiencySubspace z) :=
    FiniteDimensional.of_finrank_pos (hfin.symm ▸ zero_lt_one)
  have hsp : T.deficiencySubspace z = Submodule.span ℂ {v} :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
      ((finrank_span_singleton hv_ne).trans hfin.symm)).symm
  rw [hsp, Submodule.mem_span_singleton] at hw
  obtain ⟨a, rfl⟩ := hw
  exact ⟨a, rfl⟩

private lemma adjoint_domain_mem_oneParamExtensionDom_of_sub {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hcl : T.IsClosed)
    (hidx : T.HasDeficiencyIndicesOneOne) {vPlus vMinus : H}
    (hvPlus : vPlus ∈ T.deficiencyPlus) (hvMinus : vMinus ∈ T.deficiencyMinus)
    (hvPlus_ne : vPlus ≠ 0) (hvMinus_ne : vMinus ≠ 0)
    (hnorm : ‖vPlus‖ = ‖vMinus‖) (ζ : Circle)
    {y : T†.domain}
    (hy : ∀ x : (oneParamExtension T vPlus vMinus ζ).domain,
      ⟪(x : H), T† y⟫_ℂ = ⟪oneParamExtension T vPlus vMinus ζ x, (y : H)⟫_ℂ) :
    (y : H) ∈ oneParamExtensionDom T vPlus vMinus ζ := by
  obtain ⟨⟨y₀, yP, yM⟩, hy_eq, -⟩ := existsUnique_decomp_adjoint_domain hd hsym hcl y
  obtain ⟨hfinP, hfinM⟩ := (hasDeficiencyIndicesOneOne_iff_finrank T).mp hidx
  obtain ⟨a, ha⟩ := mem_deficiencySubspace_exists_smul hfinP hvPlus hvPlus_ne yP.2
  obtain ⟨b, hb⟩ := mem_deficiencySubspace_exists_smul hfinM hvMinus hvMinus_ne yM.2
  have h1 : (vPlus + (ζ : ℂ) • vMinus) ∈ (oneParamExtension T vPlus vMinus ζ).domain := by
    rw [oneParamExtension_domain hd hsym hvPlus hvMinus ζ, mem_oneParamExtensionDom_iff]
    exact ⟨0, 1, by simp⟩
  let x : (oneParamExtension T vPlus vMinus ζ).domain := ⟨vPlus + (ζ : ℂ) • vMinus, h1⟩
  have hx_decomp : (x : H) = ((0 : T.domain) : H) +
      ((⟨vPlus, hvPlus⟩ : T.deficiencyPlus) : H) +
      ((⟨(ζ : ℂ) • vMinus, T.deficiencyMinus.smul_mem (ζ : ℂ) hvMinus⟩ :
        T.deficiencyMinus) : H) := by
    change vPlus + (ζ : ℂ) • vMinus = 0 + vPlus + (ζ : ℂ) • vMinus; rw [zero_add]
  have hy_decomp : (y : H) = (y₀ : H) + (yP : H) + (yM : H) := hy_eq
  have hsymp := inner_adjoint_sub_adjoint_inner_of_decomp hd hsym
    (u := ⟨(x : H), (oneParamExtension_le_adjoint T vPlus vMinus ζ).1 x.2⟩)
    (v := y) hx_decomp hy_decomp
  have hzero : ⟪(x : H), T† y⟫_ℂ - ⟪oneParamExtension T vPlus vMinus ζ x, (y : H)⟫_ℂ = 0 :=
    sub_eq_zero.mpr (hy x)
  rw [oneParamExtension_apply] at hzero
  change ⟪(x : H), T† y⟫_ℂ - ⟪T† ⟨(x : H), _⟩, (y : H)⟫_ℂ = 0 at hzero
  rw [hsymp] at hzero
  simp only [ha, hb, inner_smul_left, inner_smul_right] at hzero
  have hinner_eq : ⟪vPlus, vPlus⟫_ℂ = ⟪vMinus, vMinus⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm]
  have hfactor : 2 * Complex.I * (a - conj (ζ : ℂ) * b) * ⟪vPlus, vPlus⟫_ℂ = 0 := by
    rw [← hzero, hinner_eq]; ring
  have hcoeff : a - conj (ζ : ℂ) * b = 0 := by
    have hvv : ⟪vPlus, vPlus⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hvPlus_ne
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hvv)).resolve_left
      (by simp [Complex.I_ne_zero])
  have hb_eq : b = (ζ : ℂ) * a := by
    have hconj : conj (ζ : ℂ) * (ζ : ℂ) = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
    calc b = ((ζ : ℂ) * conj (ζ : ℂ)) * b := by rw [mul_comm (ζ : ℂ), hconj, one_mul]
      _ = (ζ : ℂ) * (conj (ζ : ℂ) * b) := mul_assoc _ _ _
      _ = (ζ : ℂ) * a := by rw [← sub_eq_zero.mp hcoeff]
  rw [mem_oneParamExtensionDom_iff]
  refine ⟨y₀, a, ?_⟩
  rw [hy_decomp, ha, hb, hb_eq]; simp only [smul_add, smul_smul, mul_comm a (ζ : ℂ)]; abel

/-- **Self-adjointness of von Neumann's one-parameter extensions.** If `T` is densely defined,
closed, and symmetric with deficiency indices `(1, 1)`, and `vPlus ∈ K_+(T)` and
`vMinus ∈ K_-(T)` are unit vectors (`‖vPlus‖ = 1`, `‖vMinus‖ = 1`), then
`oneParamExtension T vPlus vMinus ζ` is self-adjoint for every `ζ : Circle`. -/
theorem isSelfAdjoint_oneParamExtension {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hcl : T.IsClosed) (hidx : T.HasDeficiencyIndicesOneOne)
    {vPlus vMinus : H} (hvPlus : vPlus ∈ T.deficiencyPlus) (hvMinus : vMinus ∈ T.deficiencyMinus)
    (hvPlus_norm : ‖vPlus‖ = 1) (hvMinus_norm : ‖vMinus‖ = 1) (ζ : Circle) :
    IsSelfAdjoint (oneParamExtension T vPlus vMinus ζ) := by
  let A := oneParamExtension T vPlus vMinus ζ
  have hvPlus_ne : vPlus ≠ 0 := fun h ↦ by simp [h] at hvPlus_norm
  have hvMinus_ne : vMinus ≠ 0 := fun h ↦ by simp [h] at hvMinus_norm
  have hnorm : ‖vPlus‖ = ‖vMinus‖ := hvPlus_norm.trans hvMinus_norm.symm
  have hdA : Dense (A.domain : Set H) := hd.mono (le_oneParamExtension hd hsym vPlus vMinus ζ).1
  have hA_le_adj : A ≤ A† :=
    (isFormalAdjoint_oneParamExtension hd hsym hvPlus hvMinus hnorm ζ).le_adjoint hdA
  have hAdj_le_Tadj : A† ≤ T† := adjoint_antitone hd (le_oneParamExtension hd hsym vPlus vMinus ζ)
  have hdom : A†.domain = A.domain := by
    refine le_antisymm (fun y hy ↦ ?_) hA_le_adj.1
    have hyT : y ∈ T†.domain := hAdj_le_Tadj.1 hy
    have hTadj_eq : T† ⟨y, hyT⟩ = A† ⟨y, hy⟩ :=
      (hAdj_le_Tadj.2 (x := ⟨y, hy⟩) (y := ⟨y, hyT⟩) rfl).symm
    have hinner : ∀ x : A.domain, ⟪(x : H), T† ⟨y, hyT⟩⟫_ℂ = ⟪A x, y⟫_ℂ := fun x ↦ by
      rw [hTadj_eq]; exact ((adjoint_isFormalAdjoint hdA).symm x ⟨y, hy⟩).symm
    rw [oneParamExtension_domain hd hsym hvPlus hvMinus ζ]
    exact adjoint_domain_mem_oneParamExtensionDom_of_sub hd hsym hcl hidx hvPlus hvMinus
      hvPlus_ne hvMinus_ne hnorm ζ hinner
  rw [isSelfAdjoint_def]
  exact (eq_of_le_of_domain_eq hA_le_adj hdom.symm).symm

/-- **Injectivity in the circle parameter.** Under `T.IsClosed` and unit deficiency vectors
`‖vPlus‖ = 1`, `‖vMinus‖ = 1`, distinct circle parameters `ζ₁ ≠ ζ₂` produce distinct operators
`oneParamExtension`. -/
theorem oneParamExtension_injective {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hcl : T.IsClosed) {vPlus vMinus : H}
    (hvPlus : vPlus ∈ T.deficiencyPlus) (hvMinus : vMinus ∈ T.deficiencyMinus)
    (hvPlus_norm : ‖vPlus‖ = 1) (hvMinus_norm : ‖vMinus‖ = 1) :
    Function.Injective (oneParamExtension T vPlus vMinus) := by
  intro ζ₁ ζ₂ hEq
  have hdom : oneParamExtensionDom T vPlus vMinus ζ₁ = oneParamExtensionDom T vPlus vMinus ζ₂ := by
    simpa only [oneParamExtension_domain hd hsym hvPlus hvMinus] using
      congrArg LinearPMap.domain hEq
  have hmem : vPlus + (ζ₁ : ℂ) • vMinus ∈ oneParamExtensionDom T vPlus vMinus ζ₂ := by
    rw [← hdom, mem_oneParamExtensionDom_iff]; exact ⟨0, 1, by simp⟩
  obtain ⟨x₀, c, hx⟩ := (mem_oneParamExtensionDom_iff T vPlus vMinus ζ₂ _).mp hmem
  have hsum : (x₀ : H) +
      ((⟨(c - 1) • vPlus, T.deficiencyPlus.smul_mem (c - 1) hvPlus⟩ : T.deficiencyPlus) : H) +
      ((⟨(c * (ζ₂ : ℂ) - (ζ₁ : ℂ)) • vMinus,
        T.deficiencyMinus.smul_mem (c * (ζ₂ : ℂ) - (ζ₁ : ℂ)) hvMinus⟩ :
        T.deficiencyMinus) : H) = 0 := by
    simp only [sub_smul, one_smul]
    calc (x₀ : H) + (c • vPlus - vPlus) + ((c * (ζ₂ : ℂ)) • vMinus - (ζ₁ : ℂ) • vMinus)
        = (x₀ : H) + c • (vPlus + (ζ₂ : ℂ) • vMinus) - (vPlus + (ζ₁ : ℂ) • vMinus) := by
          simp only [smul_add, smul_smul]; abel
      _ = 0 := sub_eq_zero.mpr hx.symm
  obtain ⟨_, -, huniq⟩ := existsUnique_decomp_adjoint_domain hd hsym hcl (0 : T†.domain)
  have hp_eq := (huniq ⟨x₀, ⟨(c - 1) • vPlus, T.deficiencyPlus.smul_mem (c - 1) hvPlus⟩,
    ⟨(c * (ζ₂ : ℂ) - (ζ₁ : ℂ)) • vMinus,
      T.deficiencyMinus.smul_mem (c * (ζ₂ : ℂ) - (ζ₁ : ℂ)) hvMinus⟩⟩ hsum.symm).trans
    (huniq ⟨0, 0, 0⟩ (by simp)).symm
  have hvPlus_ne : vPlus ≠ 0 := fun h ↦ by simp [h] at hvPlus_norm
  have hvMinus_ne : vMinus ≠ 0 := fun h ↦ by simp [h] at hvMinus_norm
  have hP : (c - 1) • vPlus = 0 := congrArg (fun p ↦ (p.2.1 : H)) hp_eq
  have hM : (c * (ζ₂ : ℂ) - (ζ₁ : ℂ)) • vMinus = 0 := congrArg (fun p ↦ (p.2.2 : H)) hp_eq
  have hc1 : c = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hP).resolve_right hvPlus_ne)
  have hζ : c * (ζ₂ : ℂ) - (ζ₁ : ℂ) = 0 := (smul_eq_zero.mp hM).resolve_right hvMinus_ne
  rw [hc1, one_mul, sub_eq_zero] at hζ; exact Circle.ext hζ.symm

/-- **von Neumann's classification theorem for `(1, 1)` self-adjoint extensions.** Let `T` be a
densely defined closed symmetric operator on a complex Hilbert space `H` with deficiency indices
`(1, 1)`, and let `vPlus ∈ K_+(T)`, `vMinus ∈ K_-(T)` satisfy `‖vPlus‖ = 1`, `‖vMinus‖ = 1`.
Then every self-adjoint extension `A` of `T` equals `oneParamExtension T vPlus vMinus ζ` for a
unique `ζ : Circle`. -/
theorem existsUnique_oneParamExtension_of_isSelfAdjoint {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hcl : T.IsClosed)
    (hidx : T.HasDeficiencyIndicesOneOne) {vPlus vMinus : H}
    (hvPlus : vPlus ∈ T.deficiencyPlus) (hvMinus : vMinus ∈ T.deficiencyMinus)
    (hvPlus_norm : ‖vPlus‖ = 1) (hvMinus_norm : ‖vMinus‖ = 1)
    {A : H →ₗ.[ℂ] H} (hTA : T ≤ A) (hAsa : IsSelfAdjoint A) :
    ∃! ζ : Circle, A = oneParamExtension T vPlus vMinus ζ := by
  have hvPlus_ne : vPlus ≠ 0 := fun h ↦ by simp [h] at hvPlus_norm
  have hvMinus_ne : vMinus ≠ 0 := fun h ↦ by simp [h] at hvMinus_norm
  have hA_le_Tadj : A ≤ T† :=
    (hAsa.isFormalAdjoint.le_adjoint hAsa.dense_domain).trans (adjoint_antitone hd hTA)
  have hnot_dom : T.domain ≠ A.domain := fun hdom ↦ hvPlus_ne <| (Submodule.eq_bot_iff _).mp
    ((isSelfAdjoint_iff_deficiency_eq_bot hd hsym hcl).mp
      (eq_of_le_of_domain_eq hTA hdom ▸ hAsa)).1 vPlus hvPlus
  obtain ⟨y_raw, hyA, hyNotT⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hTA.1 hnot_dom)
  let y : T†.domain := ⟨y_raw, hA_le_Tadj.1 hyA⟩
  obtain ⟨⟨y₀, yP, yM⟩, hy_decomp, -⟩ := existsUnique_decomp_adjoint_domain hd hsym hcl y
  obtain ⟨hfinP, hfinM⟩ := (hasDeficiencyIndicesOneOne_iff_finrank T).mp hidx
  obtain ⟨a, ha⟩ := mem_deficiencySubspace_exists_smul hfinP hvPlus hvPlus_ne yP.2
  obtain ⟨b, hb⟩ := mem_deficiencySubspace_exists_smul hfinM hvMinus hvMinus_ne yM.2
  have hsym_yy : ⟪(y : H), T† y⟫_ℂ = ⟪T† y, (y : H)⟫_ℂ := by
    rw [← hA_le_Tadj.2 (x := ⟨y_raw, hyA⟩) (y := y) rfl]
    exact (hAsa.isFormalAdjoint ⟨y_raw, hyA⟩ ⟨y_raw, hyA⟩).symm
  have hsymp_yy := inner_adjoint_sub_adjoint_inner_of_decomp hd hsym hy_decomp hy_decomp
  rw [sub_eq_zero.mpr hsym_yy, ha, hb, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    norm_smul, norm_smul, hvPlus_norm, hvMinus_norm, mul_one, mul_one] at hsymp_yy
  have hnorm_ab : ‖a‖ = ‖b‖ := by
    have hsub : ((‖a‖ : ℂ) ^ 2 - (‖b‖ : ℂ) ^ 2) = 0 :=
      (mul_eq_zero.mp hsymp_yy.symm).resolve_left (by simp [Complex.I_ne_zero])
    have hsqC : ((‖a‖ ^ 2 : ℝ) : ℂ) = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_pow] using sub_eq_zero.mp hsub
    exact (sq_eq_sq₀ (norm_nonneg a) (norm_nonneg b)).mp (Complex.ofReal_inj.mp hsqC)
  have ha_ne : a ≠ 0 := fun ha0 ↦ by
    have hb0 : b = 0 := norm_eq_zero.mp (by rw [← hnorm_ab, ha0, norm_zero])
    have hy0_eq : y_raw = (y₀ : H) := by
      change (y : H) = (y₀ : H)
      rw [hy_decomp, ha, hb, ha0, hb0, zero_smul, zero_smul, add_zero, add_zero]
    exact hyNotT (hy0_eq ▸ y₀.2)
  let ζ : Circle := ⟨b / a, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, ← hnorm_ab, div_self (norm_ne_zero_iff.mpr ha_ne)])⟩
  have h_le_A : oneParamExtension T vPlus vMinus ζ ≤ A := by
    refine ⟨?_, fun x z hxz ↦ ?_⟩
    · rintro x hx
      rw [oneParamExtension_domain hd hsym hvPlus hvMinus ζ, mem_oneParamExtensionDom_iff] at hx
      obtain ⟨x₀, c, rfl⟩ := hx
      have hshift : vPlus + (ζ : ℂ) • vMinus = a⁻¹ • (y_raw - (y₀ : H)) := by
        have hy_diff : y_raw - (y₀ : H) = a • (vPlus + (ζ : ℂ) • vMinus) := by
          change (y : H) - (y₀ : H) = _
          rw [hy_decomp, ha, hb, ← div_mul_cancel₀ b ha_ne]
          simp only [smul_add, smul_smul, mul_comm a (ζ : ℂ)]; abel
        rw [hy_diff, smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
      rw [hshift, smul_smul]
      exact A.domain.add_mem (hTA.1 x₀.2)
        (A.domain.smul_mem (c * a⁻¹) (A.domain.sub_mem hyA (hTA.1 y₀.2)))
    · rw [oneParamExtension_apply, hA_le_Tadj.2 (x := z) (y := ⟨(z : H), hA_le_Tadj.1 z.2⟩) rfl]
      exact congrArg T† (Subtype.ext hxz)
  have hEq : A = oneParamExtension T vPlus vMinus ζ :=
    ((isSelfAdjoint_oneParamExtension hd hsym hcl hidx hvPlus hvMinus
      hvPlus_norm hvMinus_norm ζ).eq_of_le hAsa h_le_A).symm
  exact ⟨ζ, hEq, fun ζ' hEq' ↦ oneParamExtension_injective hd hsym hcl hvPlus hvMinus
    hvPlus_norm hvMinus_norm (hEq'.symm.trans hEq)⟩

/-- **Canonical circle parametrization of self-adjoint extensions.** For a densely defined closed
symmetric operator `T` with deficiency indices `(1, 1)` and unit deficiency vectors
`vPlus ∈ K_+(T)`, `vMinus ∈ K_-(T)`, the self-adjoint extensions of `T` are in canonical bijection
with `Circle`. -/
def oneParamExtensionEquivCircle (T : H →ₗ.[ℂ] H) (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hcl : T.IsClosed) (hidx : T.HasDeficiencyIndicesOneOne)
    {vPlus vMinus : H} (hvPlus : vPlus ∈ T.deficiencyPlus) (hvMinus : vMinus ∈ T.deficiencyMinus)
    (hvPlus_norm : ‖vPlus‖ = 1) (hvMinus_norm : ‖vMinus‖ = 1) :
    {A : H →ₗ.[ℂ] H // T ≤ A ∧ IsSelfAdjoint A} ≃ Circle where
  toFun A := (existsUnique_oneParamExtension_of_isSelfAdjoint hd hsym hcl hidx
    hvPlus hvMinus hvPlus_norm hvMinus_norm A.2.1 A.2.2).choose
  invFun ζ := ⟨oneParamExtension T vPlus vMinus ζ,
    le_oneParamExtension hd hsym vPlus vMinus ζ,
    isSelfAdjoint_oneParamExtension hd hsym hcl hidx hvPlus hvMinus
      hvPlus_norm hvMinus_norm ζ⟩
  left_inv A := by
    ext1
    exact ((existsUnique_oneParamExtension_of_isSelfAdjoint hd hsym hcl hidx
      hvPlus hvMinus hvPlus_norm hvMinus_norm A.2.1 A.2.2).choose_spec.1).symm
  right_inv ζ := by
    have huniq := existsUnique_oneParamExtension_of_isSelfAdjoint hd hsym hcl hidx
      hvPlus hvMinus hvPlus_norm hvMinus_norm
      (le_oneParamExtension hd hsym vPlus vMinus ζ)
      (isSelfAdjoint_oneParamExtension hd hsym hcl hidx hvPlus hvMinus
        hvPlus_norm hvMinus_norm ζ)
    exact (huniq.choose_spec.2 ζ rfl).symm

@[simp]
theorem oneParamExtensionEquivCircle_symm_apply (T : H →ₗ.[ℂ] H)
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hcl : T.IsClosed)
    (hidx : T.HasDeficiencyIndicesOneOne) {vPlus vMinus : H}
    (hvPlus : vPlus ∈ T.deficiencyPlus) (hvMinus : vMinus ∈ T.deficiencyMinus)
    (hvPlus_norm : ‖vPlus‖ = 1) (hvMinus_norm : ‖vMinus‖ = 1) (ζ : Circle) :
    ((oneParamExtensionEquivCircle T hd hsym hcl hidx hvPlus hvMinus
        hvPlus_norm hvMinus_norm).symm ζ : H →ₗ.[ℂ] H) =
      oneParamExtension T vPlus vMinus ζ := rfl

@[simp]
theorem oneParamExtensionEquivCircle_apply_oneParamExtension (T : H →ₗ.[ℂ] H)
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hcl : T.IsClosed)
    (hidx : T.HasDeficiencyIndicesOneOne) {vPlus vMinus : H}
    (hvPlus : vPlus ∈ T.deficiencyPlus) (hvMinus : vMinus ∈ T.deficiencyMinus)
    (hvPlus_norm : ‖vPlus‖ = 1) (hvMinus_norm : ‖vMinus‖ = 1) (ζ : Circle) :
    oneParamExtensionEquivCircle T hd hsym hcl hidx hvPlus hvMinus hvPlus_norm hvMinus_norm
        ⟨oneParamExtension T vPlus vMinus ζ, le_oneParamExtension hd hsym vPlus vMinus ζ,
          isSelfAdjoint_oneParamExtension hd hsym hcl hidx hvPlus hvMinus
            hvPlus_norm hvMinus_norm ζ⟩ = ζ :=
  (oneParamExtensionEquivCircle T hd hsym hcl hidx hvPlus hvMinus
    hvPlus_norm hvMinus_norm).right_inv ζ

/-- Angular parametrization of the `(1, 1)` self-adjoint extensions via `Circle.exp θ`
(`θ ∈ ℝ`, realizing `e^{iθ}`). -/
def oneParamExtensionAngle (T : H →ₗ.[ℂ] H) (vPlus vMinus : H) (θ : ℝ) : H →ₗ.[ℂ] H :=
  oneParamExtension T vPlus vMinus (Circle.exp θ)

/-- Definitional expansion of `LinearPMap.oneParamExtensionAngle`. -/
theorem oneParamExtensionAngle_def (T : H →ₗ.[ℂ] H) (vPlus vMinus : H) (θ : ℝ) :
    oneParamExtensionAngle T vPlus vMinus θ =
      oneParamExtension T vPlus vMinus (Circle.exp θ) := rfl

/-- Every `oneParamExtensionAngle` is self-adjoint under the `(1, 1)` unit-vector hypotheses. -/
theorem isSelfAdjoint_oneParamExtensionAngle {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (hcl : T.IsClosed) (hidx : T.HasDeficiencyIndicesOneOne)
    {vPlus vMinus : H} (hvPlus : vPlus ∈ T.deficiencyPlus) (hvMinus : vMinus ∈ T.deficiencyMinus)
    (hvPlus_norm : ‖vPlus‖ = 1) (hvMinus_norm : ‖vMinus‖ = 1) (θ : ℝ) :
    IsSelfAdjoint (oneParamExtensionAngle T vPlus vMinus θ) :=
  isSelfAdjoint_oneParamExtension hd hsym hcl hidx hvPlus hvMinus hvPlus_norm hvMinus_norm
    (Circle.exp θ)

/-- Every self-adjoint extension of `T` equals `oneParamExtensionAngle` for some angle `θ : ℝ`. -/
theorem exists_oneParamExtensionAngle_of_isSelfAdjoint {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hcl : T.IsClosed)
    (hidx : T.HasDeficiencyIndicesOneOne) {vPlus vMinus : H}
    (hvPlus : vPlus ∈ T.deficiencyPlus) (hvMinus : vMinus ∈ T.deficiencyMinus)
    (hvPlus_norm : ‖vPlus‖ = 1) (hvMinus_norm : ‖vMinus‖ = 1)
    {A : H →ₗ.[ℂ] H} (hTA : T ≤ A) (hAsa : IsSelfAdjoint A) :
    ∃ θ : ℝ, A = oneParamExtensionAngle T vPlus vMinus θ := by
  obtain ⟨ζ, hζ, _⟩ := existsUnique_oneParamExtension_of_isSelfAdjoint hd hsym hcl hidx
    hvPlus hvMinus hvPlus_norm hvMinus_norm hTA hAsa
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
  exact ⟨θ, hζ⟩

/-- Every densely defined symmetric operator whose closure has deficiency indices `(1, 1)` fails
to be essentially self-adjoint. -/
theorem not_isEssentiallySelfAdjoint_of_closure_hasDeficiencyIndicesOneOne {T₀ : H →ₗ.[ℂ] H}
    (hd : Dense (T₀.domain : Set H)) (hsym : T₀.IsFormalAdjoint T₀)
    (hidx : T₀.closure.HasDeficiencyIndicesOneOne) :
    ¬ T₀.IsEssentiallySelfAdjoint := by
  intro hesa
  have hcl : T₀.closure.IsClosed := (hsym.isClosable hd).closure_isClosed
  have hbot : T₀.closure.deficiencySubspace Complex.I = ⊥ :=
    ((isSelfAdjoint_iff_deficiency_eq_bot (dense_closure_domain hd)
      hsym.closure hcl).mp hesa.isSelfAdjoint_closure).1
  have hfin : Module.finrank ℂ (T₀.closure.deficiencySubspace Complex.I) = 1 :=
    ((hasDeficiencyIndicesOneOne_iff_finrank T₀.closure).mp hidx).1
  rw [hbot, finrank_bot] at hfin
  exact zero_ne_one hfin

/-- Transfer of the circle classification to any densely defined symmetric operator `T₀` whose
closure `T₀.closure` has deficiency indices `(1, 1)`: the self-adjoint extensions of `T₀` are
in canonical bijection with `Circle`. -/
def oneParamExtensionEquivCircleOfClosure (T₀ : H →ₗ.[ℂ] H)
    (hd : Dense (T₀.domain : Set H)) (hsym : T₀.IsFormalAdjoint T₀)
    (hidx : T₀.closure.HasDeficiencyIndicesOneOne) {vPlus vMinus : H}
    (hvPlus : vPlus ∈ T₀.closure.deficiencyPlus)
    (hvMinus : vMinus ∈ T₀.closure.deficiencyMinus)
    (hvPlus_norm : ‖vPlus‖ = 1) (hvMinus_norm : ‖vMinus‖ = 1) :
    {A : H →ₗ.[ℂ] H // T₀ ≤ A ∧ IsSelfAdjoint A} ≃ Circle :=
  let eClos : {A : H →ₗ.[ℂ] H // T₀ ≤ A ∧ IsSelfAdjoint A} ≃
      {A : H →ₗ.[ℂ] H // T₀.closure ≤ A ∧ IsSelfAdjoint A} :=
    { toFun := fun A ↦ ⟨A.1, by
        simpa only [A.2.2.isClosed.closure_eq] using A.2.2.isClosed.isClosable.closure_mono A.2.1,
        A.2.2⟩
      invFun := fun A ↦ ⟨A.1, T₀.le_closure.trans A.2.1, A.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  eClos.trans (oneParamExtensionEquivCircle T₀.closure (dense_closure_domain hd) hsym.closure
    (hsym.isClosable hd).closure_isClosed hidx hvPlus hvMinus hvPlus_norm hvMinus_norm)

@[simp]
theorem oneParamExtensionEquivCircleOfClosure_symm_apply (T₀ : H →ₗ.[ℂ] H)
    (hd : Dense (T₀.domain : Set H)) (hsym : T₀.IsFormalAdjoint T₀)
    (hidx : T₀.closure.HasDeficiencyIndicesOneOne) {vPlus vMinus : H}
    (hvPlus : vPlus ∈ T₀.closure.deficiencyPlus)
    (hvMinus : vMinus ∈ T₀.closure.deficiencyMinus)
    (hvPlus_norm : ‖vPlus‖ = 1) (hvMinus_norm : ‖vMinus‖ = 1) (ζ : Circle) :
    ((oneParamExtensionEquivCircleOfClosure T₀ hd hsym hidx hvPlus hvMinus
        hvPlus_norm hvMinus_norm).symm ζ : H →ₗ.[ℂ] H) =
      oneParamExtension T₀.closure vPlus vMinus ζ :=
  rfl

@[simp]
theorem oneParamExtensionEquivCircleOfClosure_apply_oneParamExtension (T₀ : H →ₗ.[ℂ] H)
    (hd : Dense (T₀.domain : Set H)) (hsym : T₀.IsFormalAdjoint T₀)
    (hidx : T₀.closure.HasDeficiencyIndicesOneOne) {vPlus vMinus : H}
    (hvPlus : vPlus ∈ T₀.closure.deficiencyPlus)
    (hvMinus : vMinus ∈ T₀.closure.deficiencyMinus)
    (hvPlus_norm : ‖vPlus‖ = 1) (hvMinus_norm : ‖vMinus‖ = 1) (ζ : Circle) :
    oneParamExtensionEquivCircleOfClosure T₀ hd hsym hidx hvPlus hvMinus hvPlus_norm hvMinus_norm
        ⟨oneParamExtension T₀.closure vPlus vMinus ζ,
          T₀.le_closure.trans
            (le_oneParamExtension (dense_closure_domain hd) hsym.closure vPlus vMinus ζ),
          isSelfAdjoint_oneParamExtension (dense_closure_domain hd) hsym.closure
            (hsym.isClosable hd).closure_isClosed hidx hvPlus hvMinus
            hvPlus_norm hvMinus_norm ζ⟩ = ζ :=
  (oneParamExtensionEquivCircleOfClosure T₀ hd hsym hidx hvPlus hvMinus
    hvPlus_norm hvMinus_norm).right_inv ζ

end Classification

/-! ### Concrete positive and negative witnesses on `ℓ²(ℕ, ℂ)` -/

section Witnesses

section L2OneOneWitness

private abbrev SeqHilbert : Type := lp (fun _ : ℕ ↦ ℂ) 2

private lemma summable_inv_nat_succ_sq :
    Summable (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ)) ^ 2) :=
  ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num))).congr fun _ ↦ by simp

private def diagDom : Submodule ℂ SeqHilbert where
  carrier := {x : SeqHilbert | Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x n) 2}
  zero_mem' := by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (0 : SeqHilbert) n) 2
    simpa only [lp.coeFn_zero, Pi.zero_apply, mul_zero] using
      (zero_mem_ℓp' (E := fun _ : ℕ ↦ ℂ) (p := 2))
  add_mem' := fun {x y} hx hy ↦ by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (x + y) n) 2
    convert hx.add hy using 1; ext n; simp [mul_add]
  smul_mem' := fun c {x} hx ↦ by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (c • x) n) 2
    convert hx.const_smul c using 1
    ext n; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

private def diagOp : SeqHilbert →ₗ.[ℂ] SeqHilbert where
  domain := diagDom
  toFun :=
    { toFun := fun x ↦ ⟨fun n ↦ ((n + 1 : ℕ) : ℂ) * x.1 n, x.2⟩
      map_add' := fun x y ↦ lp.ext <| funext fun n ↦ by
        change ((n + 1 : ℕ) : ℂ) * (x.1 + y.1) n =
          ((n + 1 : ℕ) : ℂ) * x.1 n + ((n + 1 : ℕ) : ℂ) * y.1 n
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c x ↦ lp.ext <| funext fun n ↦ by
        change ((n + 1 : ℕ) : ℂ) * (c • x.1) n = c * (((n + 1 : ℕ) : ℂ) * x.1 n)
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }

private lemma diagOp_isFormalAdjoint : diagOp.IsFormalAdjoint diagOp := fun x y ↦ by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  change _ * (starRingEnd ℂ) (((n + 1 : ℕ) : ℂ) * (x : SeqHilbert) n) =
    (((n + 1 : ℕ) : ℂ) * (y : SeqHilbert) n) * (starRingEnd ℂ) ((x : SeqHilbert) n)
  rw [_root_.map_mul, Complex.conj_natCast]; ring

private lemma diagOp_inv_exists (v : SeqHilbert) : ∃ x : diagOp.domain, diagOp x = v := by
  have hmem : Memℓp (fun n : ℕ ↦ (v n : ℂ) / ((n + 1 : ℕ) : ℂ)) 2 :=
    Memℓp.mono' (g := ⇑v) v.2 fun n ↦ by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  let x : SeqHilbert := ⟨fun n ↦ v n / ((n + 1 : ℕ) : ℂ), hmem⟩
  have hcancel : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (v n / ((n + 1 : ℕ) : ℂ))) = ⇑v :=
    funext fun n ↦ mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  exact ⟨⟨x, show Memℓp _ 2 by rw [hcancel]; exact v.2⟩, lp.ext hcancel⟩

private lemma diagOp_isSelfAdjoint : IsSelfAdjoint diagOp :=
  isSelfAdjoint_of_surjective_sub_smul diagOp_isFormalAdjoint (μ := 0) fun y ↦ by
    obtain ⟨x, hx⟩ := diagOp_inv_exists y
    exact ⟨x, by simpa only [RCLike.ofReal_zero, zero_smul, sub_zero] using hx⟩

private def w₀ : SeqHilbert :=
  ⟨fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℕ) : ℂ), by
    change Memℓp (fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℕ) : ℂ)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    exact summable_inv_nat_succ_sq.congr fun n ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_div, norm_one, Complex.norm_natCast]⟩

private lemma w₀_ne_zero : w₀ ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun f : SeqHilbert ↦ f 0) h
  change (1 : ℂ) / ((0 + 1 : ℕ) : ℂ) = 0 at h0; norm_num at h0

private lemma smul_w₀_not_mem_diagDom {a : ℂ} (ha : a ≠ 0) : a • w₀ ∉ diagOp.domain := by
  intro hmem
  have htend : Filter.Tendsto (fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℂ) * (a • w₀) n‖ ^ 2)
      Filter.atTop (nhds 0) :=
    (by simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp hmem :
      Summable _).tendsto_atTop_zero
  have hconst : ∀ n : ℕ, ‖((n + 1 : ℕ) : ℂ) * (a • w₀) n‖ ^ 2 = ‖a‖ ^ 2 := fun n ↦ by
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    congr 1; congr 1
    change ((n + 1 : ℕ) : ℂ) * (a * (1 / ((n + 1 : ℕ) : ℂ))) = a; field_simp [hne]
  exact ha (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (tendsto_nhds_unique tendsto_const_nhds (by simpa only [hconst] using htend))))

private def restrictedOneDom : Submodule ℂ SeqHilbert where
  carrier := {x : SeqHilbert | ∃ hx : x ∈ diagOp.domain, ⟪w₀, diagOp ⟨x, hx⟩⟫_ℂ = 0}
  zero_mem' := ⟨diagOp.domain.zero_mem, by
    change ⟪w₀, diagOp (0 : diagOp.domain)⟫_ℂ = 0; rw [map_zero, inner_zero_right]⟩
  add_mem' := fun {x y} ⟨hx, hx0⟩ ⟨hy, hy0⟩ ↦ ⟨diagOp.domain.add_mem hx hy, by
    change ⟪w₀, diagOp (⟨x, hx⟩ + ⟨y, hy⟩)⟫_ℂ = 0
    rw [map_add, inner_add_right, hx0, hy0, add_zero]⟩
  smul_mem' := fun c {x} ⟨hx, hx0⟩ ↦ ⟨diagOp.domain.smul_mem c hx, by
    change ⟪w₀, diagOp (c • ⟨x, hx⟩)⟫_ℂ = 0; rw [map_smul, inner_smul_right, hx0, mul_zero]⟩

private def restrictedOneDiagOp : SeqHilbert →ₗ.[ℂ] SeqHilbert :=
  diagOp.domRestrict restrictedOneDom

private lemma restrictedOneDiagOp_le : restrictedOneDiagOp ≤ diagOp := domRestrict_le

private lemma restrictedOneDiagOp_isFormalAdjoint :
    restrictedOneDiagOp.IsFormalAdjoint restrictedOneDiagOp :=
  diagOp_isFormalAdjoint.mono restrictedOneDiagOp_le restrictedOneDiagOp_le

private lemma restrictedOneDiagOp_domain : restrictedOneDiagOp.domain = restrictedOneDom :=
  inf_eq_left.mpr fun _ hx ↦ hx.1

private lemma restrictedOneDiagOp_isClosed : restrictedOneDiagOp.IsClosed := by
  have hgraph : (restrictedOneDiagOp.graph : Set (SeqHilbert × SeqHilbert)) =
      (diagOp.graph : Set (SeqHilbert × SeqHilbert)) ∩
        ((fun p : SeqHilbert × SeqHilbert ↦ ⟪w₀, p.2⟫_ℂ) ⁻¹' {0}) := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, mem_graph_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl, rfl⟩
      have hu1 : (u : SeqHilbert) ∈ diagOp.domain := restrictedOneDiagOp_le.1 u.2
      have hval : restrictedOneDiagOp u = diagOp ⟨(u : SeqHilbert), hu1⟩ :=
        restrictedOneDiagOp_le.2 rfl
      refine ⟨⟨⟨(u : SeqHilbert), hu1⟩, rfl, hval.symm⟩, ?_⟩
      rw [hval]
      exact (Submodule.mem_inf.mp u.2).1.2
    · rintro ⟨⟨u, rfl, rfl⟩, h0⟩
      refine ⟨⟨(u : SeqHilbert), ⟨⟨u.2, h0⟩, u.2⟩⟩, rfl, restrictedOneDiagOp_le.2 rfl⟩
  rw [IsClosed, hgraph]
  exact diagOp_isSelfAdjoint.isClosed.inter
    (isClosed_singleton.preimage (continuous_const.inner continuous_snd))

private lemma span_w₀_hasOrthogonalProjection :
    (Submodule.span ℂ ({w₀} : Set SeqHilbert)).HasOrthogonalProjection := by
  have _ : FiniteDimensional ℂ (Submodule.span ℂ ({w₀} : Set SeqHilbert)) :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  let _ : CompleteSpace (Submodule.span ℂ ({w₀} : Set SeqHilbert)) :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

private lemma restrictedOneDiagOp_dense :
    Dense (restrictedOneDiagOp.domain : Set SeqHilbert) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy; obtain ⟨z, hz⟩ := diagOp_inv_exists y
  have hzw : (z : SeqHilbert) ∈ (Submodule.span ℂ ({w₀} : Set SeqHilbert))ᗮᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv; obtain ⟨x, hx⟩ := diagOp_inv_exists v
    have hv0 : ⟪w₀, diagOp x⟫_ℂ = 0 :=
      hx ▸ (Submodule.mem_orthogonal _ v).mp hv w₀ (Submodule.subset_span (by simp))
    have hyx : ⟪y, (x : SeqHilbert)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ y).mp hy (x : SeqHilbert)
        (restrictedOneDiagOp_domain ▸ ⟨x.2, hv0⟩)
    calc ⟪v, (z : SeqHilbert)⟫_ℂ = ⟪diagOp x, (z : SeqHilbert)⟫_ℂ := by rw [hx]
      _ = ⟪(x : SeqHilbert), diagOp z⟫_ℂ := diagOp_isFormalAdjoint x z
      _ = conj ⟪y, (x : SeqHilbert)⟫_ℂ := by rw [hz, ← inner_conj_symm]
      _ = 0 := by rw [hyx, _root_.map_zero]
  let _ := span_w₀_hasOrthogonalProjection; rw [Submodule.orthogonal_orthogonal] at hzw
  obtain ⟨a, hab⟩ := Submodule.mem_span_singleton.mp hzw
  have ha0 : a = 0 := by by_contra hne; exact smul_w₀_not_mem_diagDom hne (hab ▸ z.2)
  have hz0 : z = 0 := Subtype.ext (show (z : SeqHilbert) = 0 by rw [← hab, ha0, zero_smul])
  rw [← hz, hz0, map_zero]

private lemma nat_succ_add_im_ne_zero (t : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.zero_re] at hre
  exact Nat.succ_ne_zero n (by exact_mod_cast hre)

private def defVecOne (t : ℝ) (w : SeqHilbert) : SeqHilbert :=
  ⟨fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * w n,
    Memℓp.mono' (g := ⇑w) w.2 fun n ↦ by
      rw [norm_mul, norm_div]
      have hre : (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I).re = ((n + 1 : ℕ) : ℝ) := by simp
      have hle : ‖((n + 1 : ℕ) : ℂ)‖ ≤ ‖((n + 1 : ℕ) : ℂ) - (t : ℂ) * I‖ := by
        rw [Complex.norm_natCast]
        exact (abs_of_nonneg (Nat.cast_nonneg _)).symm.trans_le
          (hre ▸ Complex.abs_re_le_norm _)
      have hpos : 0 < ‖((n + 1 : ℕ) : ℂ) - (t : ℂ) * I‖ :=
        lt_of_lt_of_le (by rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos n) hle
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right ((div_le_one hpos).mpr hle) (norm_nonneg _)⟩

private lemma defVecOne_smul (t : ℝ) (c : ℂ) (u : SeqHilbert) :
    defVecOne t (c • u) = c • defVecOne t u :=
  lp.ext <| funext fun n ↦ by
    change ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * (c * u n) =
      c * (((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * u n); ring

private lemma defVecOne_injective (t : ℝ) : Function.Injective (defVecOne t) := fun u v huv ↦ by
  apply lp.ext; funext n
  have hn := congrArg (fun f : SeqHilbert ↦ f n) huv
  have hden : ((n + 1 : ℕ) : ℂ) - (t : ℂ) * I ≠ 0 := by
    have h := nat_succ_add_im_ne_zero (-t) n; push_cast at h; simpa [sub_eq_add_neg] using h
  exact mul_left_cancel₀ (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hden) hn

private lemma inner_defVecOne_smul_sub (t : ℝ) (w : SeqHilbert) (x : diagOp.domain) :
    ⟪defVecOne t w, conj ((t : ℂ) * I) • (x : SeqHilbert) - diagOp x⟫_ℂ = -⟪w, diagOp x⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have h1 : (conj ((t : ℂ) * I) • (x : SeqHilbert) - diagOp x) n =
      -(((n + 1 : ℕ) : ℂ) + (t : ℂ) * I) * (x : SeqHilbert) n := by
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      _root_.map_mul, Complex.conj_ofReal, Complex.conj_I]
    change (t : ℂ) * (-I) * (x : SeqHilbert) n - ((n + 1 : ℕ) : ℂ) * (x : SeqHilbert) n = _; ring
  have h2 : (starRingEnd ℂ) (defVecOne t w n) =
      ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) + (t : ℂ) * I) * (starRingEnd ℂ) (w n) := by
    have hconj_den : (starRingEnd ℂ) (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) =
        ((n + 1 : ℕ) : ℂ) + (t : ℂ) * I := by
      rw [_root_.map_sub, _root_.map_mul, Complex.conj_natCast, Complex.conj_ofReal,
        Complex.conj_I]; ring
    change (starRingEnd ℂ) (((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * w n) = _
    rw [_root_.map_mul, _root_.map_div₀, Complex.conj_natCast, hconj_den]
  change (conj ((t : ℂ) * I) • (x : SeqHilbert) - diagOp x) n *
      (starRingEnd ℂ) (defVecOne t w n) = -((((n + 1 : ℕ) : ℂ) * (x : SeqHilbert) n) *
      (starRingEnd ℂ) (w n))
  rw [h1, h2]
  have hne := nat_succ_add_im_ne_zero t n
  field_simp [hne]

private lemma defVecOne_eq_span_deficiency (t : ℝ) :
    restrictedOneDiagOp.deficiencySubspace ((t : ℂ) * I) =
      Submodule.span ℂ ({defVecOne t w₀} : Set SeqHilbert) := by
  ext u
  rw [deficiencySubspace_eq_range_orthogonal restrictedOneDiagOp_dense, Submodule.mem_orthogonal']
  constructor
  · intro hu
    have hw_mem : Memℓp (fun n : ℕ ↦ (1 - (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)) * u n) 2 :=
      Memℓp.mono' (g := fun n ↦ ((1 + |t| : ℝ) : ℂ) * u n)
        (u.2.const_smul ((1 + |t| : ℝ) : ℂ)) fun n ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity : 0 ≤ 1 + |t|)]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
          calc ‖(1 : ℂ) - (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)‖
              ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * I / ((n + 1 : ℕ) : ℂ)‖ := norm_sub_le _ _
            _ = 1 + |t| / ((n + 1 : ℕ) : ℝ) := by
                rw [norm_one, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  Complex.norm_I, mul_one, Complex.norm_natCast]
            _ ≤ 1 + |t| := add_le_add_right (div_le_self (abs_nonneg t) hge) 1
    let w : SeqHilbert := ⟨fun n ↦ (1 - (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)) * u n, hw_mem⟩
    have hdw : defVecOne t w = u := lp.ext <| funext fun n ↦ by
      change ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) *
          ((1 - (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)) * u n) = u n
      have hnum : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hdn : ((n + 1 : ℕ) : ℂ) - (t : ℂ) * I ≠ 0 := by
        have h := nat_succ_add_im_ne_zero (-t) n; push_cast at h; simpa [sub_eq_add_neg] using h
      field_simp [hnum, hdn]
    have hw_orth : w ∈ (Submodule.span ℂ ({w₀} : Set SeqHilbert))ᗮᗮ := by
      rw [Submodule.mem_orthogonal]; intro v hv; obtain ⟨x, hx⟩ := diagOp_inv_exists v
      have hx0 : ⟪w₀, diagOp x⟫_ℂ = 0 :=
        hx ▸ (Submodule.mem_orthogonal _ v).mp hv w₀ (Submodule.subset_span (by simp))
      let xr : restrictedOneDiagOp.domain := ⟨(x : SeqHilbert),
        restrictedOneDiagOp_domain ▸ ⟨x.2, hx0⟩⟩
      have h0 : ⟪u, conj ((t : ℂ) * I) • (x : SeqHilbert) - diagOp x⟫_ℂ = 0 := hu _
        (LinearMap.mem_range.mpr ⟨xr, by rw [smulSub_apply, restrictedOneDiagOp_le.2 rfl]⟩)
      rw [← hdw, inner_defVecOne_smul_sub t w x, neg_eq_zero] at h0
      rw [← hx, ← inner_conj_symm, h0, _root_.map_zero]
    let _ := span_w₀_hasOrthogonalProjection; rw [Submodule.orthogonal_orthogonal] at hw_orth
    obtain ⟨a, hab⟩ := Submodule.mem_span_singleton.mp hw_orth
    exact Submodule.mem_span_singleton.mpr ⟨a, by rw [← hdw, ← hab, defVecOne_smul]⟩
  · intro hu y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    obtain ⟨a, hab⟩ := Submodule.mem_span_singleton.mp hu
    have hx_mem : (x : SeqHilbert) ∈ restrictedOneDom := (Submodule.mem_inf.mp x.2).1
    rw [← hab, inner_smul_left, smulSub_apply,
      restrictedOneDiagOp_le.2 (y := ⟨(x : SeqHilbert), hx_mem.1⟩) rfl,
      inner_defVecOne_smul_sub t w₀ ⟨(x : SeqHilbert), hx_mem.1⟩, hx_mem.2, neg_zero, mul_zero]

private lemma defVecOne_ne_zero (t : ℝ) : defVecOne t w₀ ≠ 0 := fun h ↦
  w₀_ne_zero (defVecOne_injective t (h.trans (lp.ext <| funext fun n ↦ by
    change ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * 0 = 0; simp).symm))

private noncomputable def unitDefL2 (t : ℝ) : SeqHilbert :=
  (‖defVecOne t w₀‖⁻¹ : ℝ) • defVecOne t w₀

private lemma unitDefL2_mem (t : ℝ) :
    unitDefL2 t ∈ restrictedOneDiagOp.deficiencySubspace ((t : ℂ) * I) := by
  rw [defVecOne_eq_span_deficiency t, Submodule.mem_span_singleton]
  exact ⟨((‖defVecOne t w₀‖⁻¹ : ℝ) : ℂ), rfl⟩

private lemma unitDefL2_norm (t : ℝ) : ‖unitDefL2 t‖ = 1 := by
  rw [unitDefL2, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (defVecOne_ne_zero t))]

/-- **Positive concrete witness on `ℓ²(ℕ, ℂ)`.** There exists a densely defined, closed,
symmetric operator `T` on `ℓ²(ℕ, ℂ)` with deficiency indices `(1, 1)` admitting two distinct
self-adjoint extensions `A₁` (`ζ = 1`) and `A₂` (`ζ = -1`) extending `T`. -/
theorem exists_oneParamExtension_witness_l2 :
    ∃ (T : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (A₁ A₂ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      Dense (T.domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧ T.IsFormalAdjoint T ∧ T.IsClosed ∧
      T.HasDeficiencyIndicesOneOne ∧ T ≤ A₁ ∧ IsSelfAdjoint A₁ ∧ T ≤ A₂ ∧ IsSelfAdjoint A₂ ∧
      A₁ ≠ A₂ := by
  have hrank : ∀ t : ℝ, Module.rank ℂ (restrictedOneDiagOp.deficiencySubspace ((t : ℂ) * I)) = 1 :=
    fun t ↦ by
      rw [defVecOne_eq_span_deficiency t]
      exact Module.rank_eq_one_iff_finrank_eq_one.mpr (finrank_span_singleton (defVecOne_ne_zero t))
  have hidx : restrictedOneDiagOp.HasDeficiencyIndicesOneOne :=
    (hasDeficiencyIndices_iff restrictedOneDiagOp 1 1).mpr
      ⟨by rw [← (by simp : ((1 : ℝ) : ℂ) * I = I)]; exact hrank 1,
       by rw [← (by simp : ((-1 : ℝ) : ℂ) * I = -I)]; exact hrank (-1)⟩
  have hP : unitDefL2 1 ∈ restrictedOneDiagOp.deficiencyPlus := by
    rw [deficiencyPlus_def]; simpa only [Complex.ofReal_one, one_mul] using unitDefL2_mem 1
  have hM : unitDefL2 (-1) ∈ restrictedOneDiagOp.deficiencyMinus := by
    rw [deficiencyMinus_def]
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] using unitDefL2_mem (-1)
  have hd := restrictedOneDiagOp_dense
  have hsym := restrictedOneDiagOp_isFormalAdjoint
  have hcl := restrictedOneDiagOp_isClosed
  have hn1 := unitDefL2_norm 1; have hn2 := unitDefL2_norm (-1)
  exact ⟨restrictedOneDiagOp,
    oneParamExtension restrictedOneDiagOp (unitDefL2 1) (unitDefL2 (-1)) 1,
    oneParamExtension restrictedOneDiagOp (unitDefL2 1) (unitDefL2 (-1)) (-1),
    hd, hsym, hcl, hidx, le_oneParamExtension hd hsym _ _ 1,
    isSelfAdjoint_oneParamExtension hd hsym hcl hidx hP hM hn1 hn2 1,
    le_oneParamExtension hd hsym _ _ (-1),
    isSelfAdjoint_oneParamExtension hd hsym hcl hidx hP hM hn1 hn2 (-1),
    fun hEq ↦ Circle.neg_ne_self (1 : Circle)
      (oneParamExtension_injective hd hsym hcl hP hM hn1 hn2 hEq).symm⟩

end L2OneOneWitness

/-- **Negative sharpness witness.** Extending a densely defined symmetric operator `T` by
`vPlus + (2 : ℂ) • vMinus` (a non-unitary scalar `2 : ℂ`, `‖(2 : ℂ)‖ ≠ 1`) with
`‖vPlus‖ = 1` and `‖vMinus‖ = 1` produces a domain extension of `T` inside `T†` that fails
to be symmetric (`¬ S.IsFormalAdjoint S`). -/
theorem not_isFormalAdjoint_nonUnitScalarExtension
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →ₗ.[ℂ] H) (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    {vPlus vMinus : H} (hvPlus : vPlus ∈ T.deficiencyPlus) (hvMinus : vMinus ∈ T.deficiencyMinus)
    (hvPlus_norm : ‖vPlus‖ = 1) (hvMinus_norm : ‖vMinus‖ = 1) :
    let S := T†.domRestrict (T.domain ⊔ Submodule.span ℂ {vPlus + (2 : ℂ) • vMinus})
    ¬ S.IsFormalAdjoint S := by
  intro S hSsym
  let w : H := vPlus + (2 : ℂ) • vMinus
  have hw_dom : w ∈ S.domain := ⟨Submodule.mem_sup_right (Submodule.subset_span rfl),
    T†.domain.add_mem (T.deficiencyPlus_le_adjoint_domain hvPlus)
      (T†.domain.smul_mem (2 : ℂ) (T.deficiencyMinus_le_adjoint_domain hvMinus))⟩
  have hw_adj : w ∈ T†.domain := (domRestrict_le (f := T†)).1 hw_dom
  have hinner : ⟪w, T† ⟨w, hw_adj⟩⟫_ℂ - ⟪T† ⟨w, hw_adj⟩, w⟫_ℂ = 0 := by
    rw [← (domRestrict_le (f := T†)).2 (x := ⟨w, hw_dom⟩) (y := ⟨w, hw_adj⟩) rfl,
      hSsym ⟨w, hw_dom⟩ ⟨w, hw_dom⟩, sub_self]
  have hw_decomp : (⟨w, hw_adj⟩ : T†.domain).1 = ((0 : T.domain) : H) +
      ((⟨vPlus, hvPlus⟩ : T.deficiencyPlus) : H) +
      ((⟨(2 : ℂ) • vMinus, T.deficiencyMinus.smul_mem (2 : ℂ) hvMinus⟩ :
        T.deficiencyMinus) : H) := by
    change vPlus + (2 : ℂ) • vMinus = 0 + vPlus + (2 : ℂ) • vMinus; rw [zero_add]
  have hsymp := inner_adjoint_sub_adjoint_inner_of_decomp hd hsym
    (u := ⟨w, hw_adj⟩) (v := ⟨w, hw_adj⟩) hw_decomp hw_decomp
  change ⟪w, T† ⟨w, hw_adj⟩⟫_ℂ - ⟪T† ⟨w, hw_adj⟩, w⟫_ℂ = _ at hsymp
  rw [hinner, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    norm_smul, hvPlus_norm, hvMinus_norm] at hsymp
  norm_num [Complex.ext_iff] at hsymp

end Witnesses

end LinearPMap

end
