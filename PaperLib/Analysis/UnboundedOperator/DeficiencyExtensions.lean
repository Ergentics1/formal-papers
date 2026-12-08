/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.Deficiency
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.PSeries

/-!
# Self-Adjoint Extensions for Deficiency `(1, 1)` (von Neumann Parametrization)

This module develops the boundary symplectic form and von Neumann's `U(1)` parametrization of
all self-adjoint extensions of a densely defined closed symmetric operator `A` on a complex Hilbert
space `H` with deficiency indices `(1, 1)`:

1. **Boundary symplectic form**: `ω_A(u, v) = ⟪u, A† v⟫ - ⟪A† u, v⟫` on `A†.domain`, vanishing
   when either argument lies in `A.domain`, and evaluating explicitly in von Neumann's
   decomposition `u = x₀ + c₊ φ₊ + c₋ φ₋` (`symplecticForm_deficiency_decomp`).
2. **Deficiency `(1, 1)` `U(1)` family**: `deficiencyExtensionDomain A phiP phiM z` and
   `deficiencyExtension A phiP phiM z` restricting `A†` to `D(A) ⊔ ℂ (phiP + z • phiM)`, proved
   symmetric whenever `‖phiP‖ = ‖phiM‖` and `‖z‖ = 1`, self-adjoint when `n_+(A) = n_-(A) = 1`,
   and exhaustively parametrizing every self-adjoint extension of `A` by a unique angle
   `θ ∈ [0, 2π)` (`existsUnique_theta_deficiencyExtension_eq_of_isSelfAdjoint`).
3. **Concrete `(1, 1)` `U(1)` witness on `ℓ²(ℕ, ℂ)`**: `exists_distinct_deficiencyExtensions_l2`.

## Main declarations

* `LinearPMap.symplecticForm`, `LinearPMap.symplecticForm_add_left`,
  `LinearPMap.symplecticForm_add_right`, `LinearPMap.symplecticForm_smul_left`,
  `LinearPMap.symplecticForm_smul_right`,
  `LinearPMap.symplecticForm_eq_zero_of_mem_domain_left`,
  `LinearPMap.symplecticForm_eq_zero_of_mem_domain_right`,
  `LinearPMap.symplecticForm_deficiency_decomp`
* `LinearPMap.deficiencyExtensionDomain`, `LinearPMap.deficiencyExtension`,
  `LinearPMap.deficiencyExtension_domain`, `LinearPMap.le_deficiencyExtension`,
  `LinearPMap.deficiencyExtension_apply`, `LinearPMap.isFormalAdjoint_deficiencyExtension`,
  `LinearPMap.isSelfAdjoint_deficiencyExtension`,
  `LinearPMap.existsUnique_theta_deficiencyExtension_eq_of_isSelfAdjoint`
* `LinearPMap.exists_distinct_deficiencyExtensions_l2`

## References

* M. A. Naimark, *Linear Differential Operators, Part II*, Ungar (1968).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis,
  Self-Adjointness*, Academic Press (1975), Section X.1.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapter 13.
-/

public section

noncomputable section

open Complex Filter Set
open scoped InnerProductSpace LinearPMap ComplexConjugate Topology

namespace LinearPMap

/-! ### Boundary symplectic form and von Neumann `(1, 1)` parametrization -/

section VonNeumannOneOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Symplectic
variable [CompleteSpace H]

/-- The boundary symplectic form `ω_A(u, v) = ⟪u, A† v⟫ - ⟪A† u, v⟫` on `A†.domain`. -/
@[expose] def symplecticForm (A : H →ₗ.[ℂ] H) (u v : A†.domain) : ℂ :=
  ⟪(u : H), A† v⟫_ℂ - ⟪A† u, (v : H)⟫_ℂ

theorem symplecticForm_def (A : H →ₗ.[ℂ] H) (u v : A†.domain) :
    A.symplecticForm u v = ⟪(u : H), A† v⟫_ℂ - ⟪A† u, (v : H)⟫_ℂ := rfl

lemma symplecticForm_eq_zero_of_mem_domain_left {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A)
    {u v : A†.domain} (hu : (u : H) ∈ A.domain) :
    A.symplecticForm u v = 0 := by
  have hle := hsym.le_adjoint hd
  have hAu : A† u = A ⟨(u : H), hu⟩ := (hle.2 (x := ⟨(u : H), hu⟩) (y := u) rfl).symm
  have hadj : ⟪(u : H), A† v⟫_ℂ = ⟪A ⟨(u : H), hu⟩, (v : H)⟫_ℂ :=
    ((adjoint_isFormalAdjoint hd).symm ⟨(u : H), hu⟩ v).symm
  rw [symplecticForm_def, hAu, hadj, sub_self]

lemma symplecticForm_eq_zero_of_mem_domain_right {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A)
    {u v : A†.domain} (hv : (v : H) ∈ A.domain) :
    A.symplecticForm u v = 0 := by
  have hle := hsym.le_adjoint hd
  have hAv : A† v = A ⟨(v : H), hv⟩ := (hle.2 (x := ⟨(v : H), hv⟩) (y := v) rfl).symm
  have hadj : ⟪A† u, (v : H)⟫_ℂ = ⟪(u : H), A ⟨(v : H), hv⟩⟫_ℂ :=
    adjoint_isFormalAdjoint hd u ⟨(v : H), hv⟩
  rw [symplecticForm_def, hAv, hadj, sub_self]

lemma symplecticForm_add_left (A : H →ₗ.[ℂ] H) (u₁ u₂ v : A†.domain) :
    A.symplecticForm (u₁ + u₂) v = A.symplecticForm u₁ v + A.symplecticForm u₂ v := by
  simp only [symplecticForm_def, Submodule.coe_add, map_add, inner_add_left]; ring

lemma symplecticForm_add_right (A : H →ₗ.[ℂ] H) (u v₁ v₂ : A†.domain) :
    A.symplecticForm u (v₁ + v₂) = A.symplecticForm u v₁ + A.symplecticForm u v₂ := by
  simp only [symplecticForm_def, Submodule.coe_add, map_add, inner_add_right]; ring

lemma symplecticForm_smul_left (A : H →ₗ.[ℂ] H) (c : ℂ) (u v : A†.domain) :
    A.symplecticForm (c • u) v = conj c * A.symplecticForm u v := by
  simp only [symplecticForm_def, Submodule.coe_smul, map_smul, inner_smul_left]; ring

lemma symplecticForm_smul_right (A : H →ₗ.[ℂ] H) (c : ℂ) (u v : A†.domain) :
    A.symplecticForm u (c • v) = c * A.symplecticForm u v := by
  simp only [symplecticForm_def, Submodule.coe_smul, map_smul, inner_smul_right]; ring

private lemma symplecticForm_plus_plus {A : H →ₗ.[ℂ] H} {phiP : H}
    (hphi : phiP ∈ A.deficiencyPlus) :
    A.symplecticForm ⟨phiP, A.deficiencyPlus_le_adjoint_domain hphi⟩
      ⟨phiP, A.deficiencyPlus_le_adjoint_domain hphi⟩ = 2 * I * (‖phiP‖ ^ 2 : ℂ) := by
  obtain ⟨_, hact⟩ := (mem_deficiencyPlus_iff A _).mp hphi
  have hact' : A† ⟨phiP, A.deficiencyPlus_le_adjoint_domain hphi⟩ = I • phiP := hact
  rw [symplecticForm_def, hact', inner_smul_right, inner_smul_left, Complex.conj_I,
    inner_self_eq_norm_sq_to_K]
  apply Complex.ext <;> simp <;> ring

private lemma symplecticForm_minus_minus {A : H →ₗ.[ℂ] H} {phiM : H}
    (hphi : phiM ∈ A.deficiencyMinus) :
    A.symplecticForm ⟨phiM, A.deficiencyMinus_le_adjoint_domain hphi⟩
      ⟨phiM, A.deficiencyMinus_le_adjoint_domain hphi⟩ = -(2 * I * (‖phiM‖ ^ 2 : ℂ)) := by
  obtain ⟨_, hact⟩ := (mem_deficiencyMinus_iff A _).mp hphi
  have hact' : A† ⟨phiM, A.deficiencyMinus_le_adjoint_domain hphi⟩ = (-I) • phiM := hact
  rw [symplecticForm_def, hact', inner_smul_right, inner_smul_left, _root_.map_neg,
    Complex.conj_I, inner_self_eq_norm_sq_to_K]
  apply Complex.ext <;> simp <;> ring

private lemma symplecticForm_plus_minus {A : H →ₗ.[ℂ] H} {phiP phiM : H}
    (hP : phiP ∈ A.deficiencyPlus) (hM : phiM ∈ A.deficiencyMinus) :
    A.symplecticForm ⟨phiP, A.deficiencyPlus_le_adjoint_domain hP⟩
      ⟨phiM, A.deficiencyMinus_le_adjoint_domain hM⟩ = 0 := by
  obtain ⟨_, h1⟩ := (mem_deficiencyPlus_iff A _).mp hP
  obtain ⟨_, h2⟩ := (mem_deficiencyMinus_iff A _).mp hM
  have h1' : A† ⟨phiP, A.deficiencyPlus_le_adjoint_domain hP⟩ = I • phiP := h1
  have h2' : A† ⟨phiM, A.deficiencyMinus_le_adjoint_domain hM⟩ = (-I) • phiM := h2
  rw [symplecticForm_def, h1', h2', inner_smul_right, inner_smul_left, Complex.conj_I]
  ring

private lemma symplecticForm_minus_plus {A : H →ₗ.[ℂ] H} {phiP phiM : H}
    (hP : phiP ∈ A.deficiencyPlus) (hM : phiM ∈ A.deficiencyMinus) :
    A.symplecticForm ⟨phiM, A.deficiencyMinus_le_adjoint_domain hM⟩
      ⟨phiP, A.deficiencyPlus_le_adjoint_domain hP⟩ = 0 := by
  obtain ⟨_, h1⟩ := (mem_deficiencyPlus_iff A _).mp hP
  obtain ⟨_, h2⟩ := (mem_deficiencyMinus_iff A _).mp hM
  have h1' : A† ⟨phiP, A.deficiencyPlus_le_adjoint_domain hP⟩ = I • phiP := h1
  have h2' : A† ⟨phiM, A.deficiencyMinus_le_adjoint_domain hM⟩ = (-I) • phiM := h2
  rw [symplecticForm_def, h1', h2', inner_smul_right, inner_smul_left, _root_.map_neg,
    Complex.conj_I]
  ring

/-- **Exact symplectic pairing in von Neumann's decomposition**: for `u = x₀ + cP phiP + cM phiM`
and `v = y₀ + dP phiP + dM phiM` in `A†.domain` (`x₀, y₀ ∈ A.domain`, `phiP ∈ K_+`,
`phiM ∈ K_-`), `ω_A(u, v) = 2i (conj cP dP ‖phiP‖² - conj cM dM ‖phiM‖²)`. -/
theorem symplecticForm_deficiency_decomp {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A)
    {phiP phiM : H} (hP : phiP ∈ A.deficiencyPlus) (hM : phiM ∈ A.deficiencyMinus)
    {u v : A†.domain} {x₀ y₀ : A.domain} {cP cM dP dM : ℂ}
    (hu : (u : H) = (x₀ : H) + cP • phiP + cM • phiM)
    (hv : (v : H) = (y₀ : H) + dP • phiP + dM • phiM) :
    A.symplecticForm u v =
      2 * I * (conj cP * dP * (‖phiP‖ ^ 2 : ℂ) - conj cM * dM * (‖phiM‖ ^ 2 : ℂ)) := by
  let x' : A†.domain := ⟨(x₀ : H), (hsym.le_adjoint hd).1 x₀.2⟩
  let y' : A†.domain := ⟨(y₀ : H), (hsym.le_adjoint hd).1 y₀.2⟩
  let p : A†.domain := ⟨phiP, A.deficiencyPlus_le_adjoint_domain hP⟩
  let m : A†.domain := ⟨phiM, A.deficiencyMinus_le_adjoint_domain hM⟩
  have hu' : u = x' + cP • p + cM • m := Subtype.ext hu
  have hv' : v = y' + dP • p + dM • m := Subtype.ext hv
  rw [hu', hv']
  simp only [symplecticForm_add_left, symplecticForm_add_right, symplecticForm_smul_left,
    symplecticForm_smul_right]
  have hl : ∀ w : A†.domain, A.symplecticForm x' w = 0 :=
    fun _ ↦ symplecticForm_eq_zero_of_mem_domain_left hd hsym x₀.2
  have hr : ∀ w : A†.domain, A.symplecticForm w y' = 0 :=
    fun _ ↦ symplecticForm_eq_zero_of_mem_domain_right hd hsym y₀.2
  simp only [hl, hr]
  dsimp only [p, m]
  rw [symplecticForm_plus_plus hP, symplecticForm_plus_minus hP hM,
    symplecticForm_minus_plus hP hM, symplecticForm_minus_minus hM]
  ring

end Symplectic

/-- The domain `D(A) ⊔ ℂ (phiP + z • phiM)` for the rank-1 extension parameterized by `z : ℂ`. -/
@[expose] def deficiencyExtensionDomain (A : H →ₗ.[ℂ] H) (phiP phiM : H) (z : ℂ) :
    Submodule ℂ H :=
  A.domain ⊔ Submodule.span ℂ {phiP + z • phiM}

theorem deficiencyExtensionDomain_def (A : H →ₗ.[ℂ] H) (phiP phiM : H) (z : ℂ) :
    A.deficiencyExtensionDomain phiP phiM z = A.domain ⊔ Submodule.span ℂ {phiP + z • phiM} := rfl

theorem mem_deficiencyExtensionDomain_iff (A : H →ₗ.[ℂ] H) (phiP phiM : H) (z : ℂ) (u : H) :
    u ∈ A.deficiencyExtensionDomain phiP phiM z ↔
      ∃ (x : A.domain) (zeta : ℂ), u = (x : H) + zeta • (phiP + z • phiM) := by
  rw [deficiencyExtensionDomain_def, Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, w, hw, rfl⟩
    obtain ⟨zeta, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨⟨x, hx⟩, zeta, rfl⟩
  · rintro ⟨x, zeta, rfl⟩
    exact ⟨(x : H), x.2, zeta • (phiP + z • phiM),
      Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩

section ExtensionComplete
variable [CompleteSpace H]

/-- The extension of `A` on `D(A) ⊔ ℂ (phiP + z • phiM)` obtained by restricting `A†`. -/
@[expose] def deficiencyExtension (A : H →ₗ.[ℂ] H) (phiP phiM : H) (z : ℂ) : H →ₗ.[ℂ] H :=
  A†.domRestrict (A.deficiencyExtensionDomain phiP phiM z)

theorem deficiencyExtension_def (A : H →ₗ.[ℂ] H) (phiP phiM : H) (z : ℂ) :
    A.deficiencyExtension phiP phiM z =
      A†.domRestrict (A.deficiencyExtensionDomain phiP phiM z) := rfl

/-- When `phiP ∈ K_+` and `phiM ∈ K_-`, the domain of `A.deficiencyExtension phiP phiM z` is
precisely `A.deficiencyExtensionDomain phiP phiM z`. -/
theorem deficiencyExtension_domain {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A)
    {phiP phiM : H} (hP : phiP ∈ A.deficiencyPlus) (hM : phiM ∈ A.deficiencyMinus) (z : ℂ) :
    (A.deficiencyExtension phiP phiM z).domain = A.deficiencyExtensionDomain phiP phiM z := by
  rw [deficiencyExtension_def, domRestrict_domain, inf_eq_left, deficiencyExtensionDomain_def]
  exact sup_le (hsym.le_adjoint hd).1
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (A†.domain.add_mem (A.deficiencyPlus_le_adjoint_domain hP)
        (A†.domain.smul_mem z (A.deficiencyMinus_le_adjoint_domain hM)))))

theorem le_deficiencyExtension {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A)
    {phiP phiM : H} (hP : phiP ∈ A.deficiencyPlus) (hM : phiM ∈ A.deficiencyMinus) (z : ℂ) :
    A ≤ A.deficiencyExtension phiP phiM z := by
  have hle_adj := hsym.le_adjoint hd
  refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [deficiencyExtension_domain hd hsym hP hM z]
    exact (le_sup_left : A.domain ≤ A.deficiencyExtensionDomain phiP phiM z) hx
  · have hact : (A.deficiencyExtension phiP phiM z) y = A† ⟨(y : H), y.2.2⟩ := rfl
    rw [hact]
    exact hle_adj.2 hxy

/-- Explicit action of `deficiencyExtension A phiP phiM z` on `x + zeta • (phiP + z • phiM)`. -/
theorem deficiencyExtension_apply {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A)
    {phiP phiM : H} (hP : phiP ∈ A.deficiencyPlus) (hM : phiM ∈ A.deficiencyMinus) (z : ℂ)
    (x : A.domain) (zeta : ℂ)
    (hx : (x : H) + zeta • (phiP + z • phiM) ∈ (A.deficiencyExtension phiP phiM z).domain) :
    A.deficiencyExtension phiP phiM z ⟨(x : H) + zeta • (phiP + z • phiM), hx⟩ =
      A x + zeta • (I • phiP - (I * z) • phiM) := by
  have hdom : (x : H) + zeta • (phiP + z • phiM) = (x : H) + zeta • phiP + (zeta * z) • phiM := by
    rw [smul_add, smul_smul]; abel
  have hadj := A.adjoint_apply_of_decomp hd hsym ⟨(x : H) + zeta • (phiP + z • phiM), hx.2⟩
    x ⟨zeta • phiP, A.deficiencyPlus.smul_mem zeta hP⟩
    ⟨(zeta * z) • phiM, A.deficiencyMinus.smul_mem _ hM⟩ hdom
  have hact : A.deficiencyExtension phiP phiM z ⟨(x : H) + zeta • (phiP + z • phiM), hx⟩ =
      A† ⟨(x : H) + zeta • (phiP + z • phiM), hx.2⟩ := rfl
  rw [hact]
  refine hadj.trans ?_
  change A x + I • (zeta • phiP) - I • ((zeta * z) • phiM) =
    A x + zeta • (I • phiP - (I * z) • phiM)
  rw [smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm I zeta,
    show I * (zeta * z) = zeta * (I * z) by ring, add_sub_assoc]

/-- Symmetry of `A.deficiencyExtension phiP phiM z` whenever `‖phiP‖ = ‖phiM‖` and `‖z‖ = 1`. -/
theorem isFormalAdjoint_deficiencyExtension {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A)
    {phiP phiM : H} (hP : phiP ∈ A.deficiencyPlus) (hM : phiM ∈ A.deficiencyMinus)
    (hnorm : ‖phiP‖ = ‖phiM‖) {z : ℂ} (hz : ‖z‖ = 1) :
    (A.deficiencyExtension phiP phiM z).IsFormalAdjoint (A.deficiencyExtension phiP phiM z) := by
  intro u v
  obtain ⟨x₁, z₁, hxu⟩ := (mem_deficiencyExtensionDomain_iff A phiP phiM z _).mp u.2.1
  obtain ⟨x₂, z₂, hxv⟩ := (mem_deficiencyExtensionDomain_iff A phiP phiM z _).mp v.2.1
  have hu' : (u : H) = (x₁ : H) + z₁ • phiP + (z₁ * z) • phiM := by
    rw [hxu, smul_add, smul_smul]; abel
  have hv' : (v : H) = (x₂ : H) + z₂ • phiP + (z₂ * z) • phiM := by
    rw [hxv, smul_add, smul_smul]; abel
  have homega := A.symplecticForm_deficiency_decomp hd hsym hP hM
    (u := ⟨u, u.2.2⟩) (v := ⟨v, v.2.2⟩) hu' hv'
  have hzz : conj z * z = 1 := by
    rw [Complex.conj_mul', hz, Complex.ofReal_one, one_pow]
  have homega0 : A.symplecticForm ⟨u, u.2.2⟩ ⟨v, v.2.2⟩ = 0 := by
    rw [homega, hnorm]
    calc 2 * I * (conj z₁ * z₂ * (‖phiM‖ ^ 2 : ℂ) -
            conj (z₁ * z) * (z₂ * z) * (‖phiM‖ ^ 2 : ℂ))
        = 2 * I * (conj z₁ * z₂ * (1 - conj z * z) * (‖phiM‖ ^ 2 : ℂ)) := by
            rw [_root_.map_mul]; ring
      _ = 0 := by rw [hzz, sub_self, mul_zero, zero_mul, mul_zero]
  rw [symplecticForm_def, sub_eq_zero] at homega0
  have hu_act : (A.deficiencyExtension phiP phiM z) u = A† ⟨(u : H), u.2.2⟩ := rfl
  have hv_act : (A.deficiencyExtension phiP phiM z) v = A† ⟨(v : H), v.2.2⟩ := rfl
  rw [hu_act, hv_act]
  exact homega0.symm

/-- **Self-adjointness of `A.deficiencyExtension phiP phiM z`** for `‖phiP‖ = ‖phiM‖ ≠ 0` and
`‖z‖ = 1` when `n_+(A) = n_-(A) = 1`. -/
theorem isSelfAdjoint_deficiencyExtension {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) (hcl : A.IsClosed)
    (h1p : A.deficiencyIndexPlus = 1) (h1m : A.deficiencyIndexMinus = 1)
    {phiP phiM : H} (hP : phiP ∈ A.deficiencyPlus) (hM : phiM ∈ A.deficiencyMinus)
    (hphi_ne : phiP ≠ 0) (hnorm : ‖phiP‖ = ‖phiM‖) {z : ℂ} (hz : ‖z‖ = 1) :
    IsSelfAdjoint (A.deficiencyExtension phiP phiM z) := by
  let ext := A.deficiencyExtension phiP phiM z
  have hext_sym : ext.IsFormalAdjoint ext :=
    isFormalAdjoint_deficiencyExtension hd hsym hP hM hnorm hz
  have hle : A ≤ ext := le_deficiencyExtension hd hsym hP hM z
  have hd_ext : Dense (ext.domain : Set H) := hd.mono hle.1
  have hle_adj : ext ≤ ext† := hext_sym.le_adjoint hd_ext
  have hadj_le_A : ext† ≤ A† := adjoint_antitone hd hle
  have hfin_p_fd : FiniteDimensional ℂ A.deficiencyPlus :=
    (deficiencyIndexPlus_lt_aleph0_iff A).mp (by rw [h1p]; exact Cardinal.natCast_lt_aleph0)
  have hfin_p : Module.finrank ℂ A.deficiencyPlus = 1 := by
    rw [← Nat.cast_inj (R := Cardinal), ← deficiencyIndexPlus_eq_finrank A, h1p]
    simp
  have hfin_m_fd : FiniteDimensional ℂ A.deficiencyMinus :=
    (deficiencyIndexMinus_lt_aleph0_iff A).mp (by rw [h1m]; exact Cardinal.natCast_lt_aleph0)
  have hfin_m : Module.finrank ℂ A.deficiencyMinus = 1 := by
    rw [← Nat.cast_inj (R := Cardinal), ← deficiencyIndexMinus_eq_finrank A, h1m]
    simp
  have hspan_p : A.deficiencyPlus = Submodule.span ℂ {phiP} := by
    have hle_sp : Submodule.span ℂ {phiP} ≤ A.deficiencyPlus :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hP)
    refine (Submodule.eq_of_le_of_finrank_eq hle_sp ?_).symm
    rw [hfin_p, finrank_span_singleton hphi_ne]
  have hphiM_ne : phiM ≠ 0 := by
    intro h0; apply hphi_ne; rw [← norm_eq_zero, hnorm, h0, norm_zero]
  have hspan_m : A.deficiencyMinus = Submodule.span ℂ {phiM} := by
    have hle_sp : Submodule.span ℂ {phiM} ≤ A.deficiencyMinus :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM)
    refine (Submodule.eq_of_le_of_finrank_eq hle_sp ?_).symm
    rw [hfin_m, finrank_span_singleton hphiM_ne]
  have hadj_le : ext† ≤ ext := by
    refine ⟨fun v hv ↦ ?_, fun x y hxy ↦ ?_⟩
    · have hvA : v ∈ A†.domain := hadj_le_A.1 hv
      obtain ⟨⟨y₀, dP_sub, dM_sub⟩, hv_decomp, _⟩ :=
        A.existsUnique_decomp_adjoint_domain hd hsym hcl ⟨v, hvA⟩
      obtain ⟨dP, hdP⟩ := Submodule.mem_span_singleton.mp (by rw [← hspan_p]; exact dP_sub.2)
      obtain ⟨dM, hdM⟩ := Submodule.mem_span_singleton.mp (by rw [← hspan_m]; exact dM_sub.2)
      have hv_eq : v = (y₀ : H) + dP • phiP + dM • phiM := by
        simpa only [hdP, hdM] using hv_decomp
      have hu_mem_ext : phiP + z • phiM ∈ ext.domain := by
        have hdom := (le_sup_right : Submodule.span ℂ {phiP + z • phiM} ≤
          A.deficiencyExtensionDomain phiP phiM z) (Submodule.subset_span rfl)
        exact ⟨hdom, A†.domain.add_mem (A.deficiencyPlus_le_adjoint_domain hP)
          (A†.domain.smul_mem z (A.deficiencyMinus_le_adjoint_domain hM))⟩
      let u_ext : ext.domain := ⟨phiP + z • phiM, hu_mem_ext⟩
      have hadj_uv : ext† ⟨v, hv⟩ = A† ⟨v, hvA⟩ := hadj_le_A.2 (x := ⟨v, hv⟩) (y := ⟨v, hvA⟩) rfl
      have hsym_ext := (adjoint_isFormalAdjoint hd_ext) ⟨v, hv⟩ u_ext
      have hext_u : ext u_ext = A† ⟨phiP + z • phiM, hu_mem_ext.2⟩ := rfl
      have homega0 : A.symplecticForm ⟨phiP + z • phiM, hu_mem_ext.2⟩ ⟨v, hvA⟩ = 0 := by
        rw [symplecticForm_def, ← hadj_uv, ← hext_u]
        have h2 : ⟪(u_ext : H), ext† ⟨v, hv⟩⟫_ℂ = ⟪ext u_ext, v⟫_ℂ := by
          rw [← inner_conj_symm (u_ext : H) (ext† ⟨v, hv⟩), hsym_ext, inner_conj_symm]
        rw [h2, sub_self]
      have homega := A.symplecticForm_deficiency_decomp hd hsym hP hM
        (u := ⟨phiP + z • phiM, hu_mem_ext.2⟩) (v := ⟨v, hvA⟩)
        (x₀ := 0) (y₀ := y₀) (cP := 1) (cM := z) (dP := dP) (dM := dM)
        (by simp) hv_eq
      rw [homega0, hnorm, _root_.map_one, one_mul] at homega
      have hne_fac : (2 * I * (‖phiM‖ ^ 2 : ℂ)) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) ?_
        exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hphiM_ne))
      have hdiff : dP - conj z * dM = 0 := by
        have hmul : (2 * I * (‖phiM‖ ^ 2 : ℂ)) * (dP - conj z * dM) = 0 := by
          linear_combination -homega
        exact (mul_eq_zero.mp hmul).resolve_left hne_fac
      have hzz : z * conj z = 1 := by
        rw [Complex.mul_conj', hz, Complex.ofReal_one, one_pow]
      have hd_rel : dM = z * dP := by
        calc dM = (z * conj z) * dM := by rw [hzz, one_mul]
          _ = z * (conj z * dM) := by ring
          _ = z * dP := by rw [sub_eq_zero.mp hdiff]
      refine ⟨?_, hvA⟩
      change v ∈ A.deficiencyExtensionDomain phiP phiM z
      rw [mem_deficiencyExtensionDomain_iff]
      refine ⟨y₀, dP, ?_⟩
      rw [hv_eq, hd_rel, smul_add, smul_smul, mul_comm dP z]; abel
    · exact hle_adj.2 hxy.symm |>.symm
  exact isSelfAdjoint_def.mpr (le_antisymm hadj_le hle_adj)

/-- **von Neumann's `U(1)` parametrization of self-adjoint extensions** when `n_+(A) = n_-(A) = 1`:
for any self-adjoint extension `B` of `A`, there exists a unique `θ ∈ [0, 2π)` such that
`B = A.deficiencyExtension phiP phiM (exp (θ * i))`. -/
theorem existsUnique_theta_deficiencyExtension_eq_of_isSelfAdjoint {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) (hcl : A.IsClosed)
    (h1p : A.deficiencyIndexPlus = 1) (h1m : A.deficiencyIndexMinus = 1)
    {phiP phiM : H} (hP : phiP ∈ A.deficiencyPlus) (hM : phiM ∈ A.deficiencyMinus)
    (hphi_ne : phiP ≠ 0) (hnorm : ‖phiP‖ = ‖phiM‖)
    {B : H →ₗ.[ℂ] H} (hle : A ≤ B) (hB : IsSelfAdjoint B) :
    ∃! θ : ℝ, θ ∈ Set.Ico 0 (2 * Real.pi) ∧
      B = A.deficiencyExtension phiP phiM (Complex.exp ((θ : ℂ) * I)) := by
  have hle_adj : B ≤ A† := (isSelfAdjoint_def.mp hB).symm.le.trans (adjoint_antitone hd hle)
  have hfin_p_fd : FiniteDimensional ℂ A.deficiencyPlus :=
    (deficiencyIndexPlus_lt_aleph0_iff A).mp (by rw [h1p]; exact Cardinal.natCast_lt_aleph0)
  have hfin_p : Module.finrank ℂ A.deficiencyPlus = 1 := by
    rw [← Nat.cast_inj (R := Cardinal), ← deficiencyIndexPlus_eq_finrank A, h1p]
    simp
  have hfin_m_fd : FiniteDimensional ℂ A.deficiencyMinus :=
    (deficiencyIndexMinus_lt_aleph0_iff A).mp (by rw [h1m]; exact Cardinal.natCast_lt_aleph0)
  have hfin_m : Module.finrank ℂ A.deficiencyMinus = 1 := by
    rw [← Nat.cast_inj (R := Cardinal), ← deficiencyIndexMinus_eq_finrank A, h1m]
    simp
  have hphiM_ne : phiM ≠ 0 := fun h0 ↦ hphi_ne (norm_eq_zero.mp (hnorm.trans (by simp [h0])))
  have hspan_p : A.deficiencyPlus = Submodule.span ℂ {phiP} :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hP))
      (by rw [hfin_p, finrank_span_singleton hphi_ne])).symm
  have hspan_m : A.deficiencyMinus = Submodule.span ℂ {phiM} :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM))
      (by rw [hfin_m, finrank_span_singleton hphiM_ne])).symm
  have hA_ne_B : A ≠ B := by
    intro heq
    have hSA : IsSelfAdjoint A := heq ▸ hB
    have h0 := ((isSelfAdjoint_iff_deficiencyIndex_eq_zero hd hsym hcl).mp hSA).1
    rw [h1p] at h0; exact one_ne_zero h0
  have hstrict : ∃ w ∈ B.domain, w ∉ A.domain := by
    by_contra hall; push Not at hall
    exact hA_ne_B (eq_of_le_of_domain_eq hle (le_antisymm hle.1 hall))
  obtain ⟨w, hwB, hwA⟩ := hstrict
  have hw_adj : w ∈ A†.domain := hle_adj.1 hwB
  obtain ⟨⟨y₀, dP_sub, dM_sub⟩, hw_decomp, _⟩ :=
    A.existsUnique_decomp_adjoint_domain hd hsym hcl ⟨w, hw_adj⟩
  obtain ⟨dP, hdP⟩ := Submodule.mem_span_singleton.mp (by rw [← hspan_p]; exact dP_sub.2)
  obtain ⟨dM, hdM⟩ := Submodule.mem_span_singleton.mp (by rw [← hspan_m]; exact dM_sub.2)
  have hw_eq : w = (y₀ : H) + dP • phiP + dM • phiM := by
    simpa only [hdP, hdM] using hw_decomp
  have homega0 : A.symplecticForm ⟨w, hw_adj⟩ ⟨w, hw_adj⟩ = 0 := by
    have hBw : A† ⟨w, hw_adj⟩ = B ⟨w, hwB⟩ :=
      (hle_adj.2 (x := ⟨w, hwB⟩) (y := ⟨w, hw_adj⟩) rfl).symm
    rw [symplecticForm_def, hBw, hB.isFormalAdjoint ⟨w, hwB⟩ ⟨w, hwB⟩, sub_self]
  have homega := A.symplecticForm_deficiency_decomp hd hsym hP hM
    (u := ⟨w, hw_adj⟩) (v := ⟨w, hw_adj⟩) hw_eq hw_eq
  rw [homega0, hnorm] at homega
  have hne_fac : (2 * I * (‖phiM‖ ^ 2 : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hphiM_ne)))
  have hnorm_d : ‖dP‖ = ‖dM‖ := by
    have hdiff : conj dP * dP - conj dM * dM = 0 :=
      (mul_eq_zero.mp (show (2 * I * (‖phiM‖ ^ 2 : ℂ)) * (conj dP * dP - conj dM * dM) = 0 by
        linear_combination -homega)).resolve_left hne_fac
    rw [Complex.conj_mul', Complex.conj_mul', sub_eq_zero] at hdiff
    have hr := congrArg Complex.re hdiff
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hr
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hr
  have hdP_ne : dP ≠ 0 := by
    intro h0
    have hdM_0 : dM = 0 := norm_eq_zero.mp (hnorm_d.symm.trans (by simp [h0]))
    apply hwA
    rw [hw_eq, h0, hdM_0, zero_smul, zero_smul, add_zero, add_zero]
    exact y₀.2
  let z : ℂ := dM / dP
  have hz_norm : ‖z‖ = 1 := by
    rw [norm_div, ← hnorm_d, div_self (norm_ne_zero_iff.mpr hdP_ne)]
  let θ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
  have hθ_mem : θ ∈ Set.Ico 0 (2 * Real.pi) := by
    have harg := z.arg_mem_Ioc
    dsimp only [θ]
    split_ifs with h
    · exact ⟨h, harg.2.trans_lt (by linarith [Real.pi_pos])⟩
    · constructor <;> linarith [harg.1, harg.2]
  have hz_exp : Complex.exp ((θ : ℂ) * I) = z := by
    have hmul := Complex.norm_mul_exp_arg_mul_I z
    rw [hz_norm, Complex.ofReal_one, one_mul] at hmul
    dsimp only [θ]
    split_ifs with h
    · exact hmul
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        show (2 : ℂ) * (Real.pi : ℂ) * I = 2 * Real.pi * I from rfl,
        Complex.exp_two_pi_mul_I, mul_one]
      exact hmul
  have hExt_eq_B : B = A.deficiencyExtension phiP phiM z := by
    have hExt_sa :=
      isSelfAdjoint_deficiencyExtension hd hsym hcl h1p h1m hP hM hphi_ne hnorm hz_norm
    have hmem_B : phiP + z • phiM ∈ B.domain := by
      have heq : phiP + z • phiM = dP⁻¹ • (w - (y₀ : H)) := by
        rw [hw_eq, show (y₀ : H) + dP • phiP + dM • phiM - (y₀ : H) = dP • phiP + dM • phiM by abel,
          smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hdP_ne, one_smul, inv_mul_eq_div]
      rw [heq]
      exact B.domain.smul_mem _ (B.domain.sub_mem hwB (hle.1 y₀.2))
    have hExt_le_B : A.deficiencyExtension phiP phiM z ≤ B := by
      have hdom_le : (A.deficiencyExtension phiP phiM z).domain ≤ B.domain := by
        intro u hu
        obtain ⟨x, zeta, rfl⟩ := (mem_deficiencyExtensionDomain_iff A phiP phiM z _).mp hu.1
        exact B.domain.add_mem (hle.1 x.2) (B.domain.smul_mem zeta hmem_B)
      refine ⟨hdom_le, fun x y hxy ↦ ?_⟩
      have hBx : (A.deficiencyExtension phiP phiM z) x = A† ⟨(x : H), x.2.2⟩ := rfl
      have hBy : B y = A† ⟨(y : H), hle_adj.1 y.2⟩ :=
        hle_adj.2 (x := y) (y := ⟨(y : H), hle_adj.1 y.2⟩) rfl
      rw [hBx, hBy]
      exact congrArg (A†) (Subtype.ext hxy)
    exact (hExt_sa.eq_of_le hB hExt_le_B).symm
  refine ⟨θ, ⟨hθ_mem, hz_exp.symm ▸ hExt_eq_B⟩, ?_⟩
  rintro θ' ⟨hθ'_mem, hB_eq⟩
  have hmem_ext : phiP + Complex.exp ((θ' : ℂ) * I) • phiM ∈
      (A.deficiencyExtension phiP phiM (Complex.exp ((θ : ℂ) * I))).domain := by
    rw [hz_exp, ← hExt_eq_B, hB_eq, deficiencyExtension_def, domRestrict_domain]
    refine ⟨?_, A†.domain.add_mem (A.deficiencyPlus_le_adjoint_domain hP)
      (A†.domain.smul_mem _ (A.deficiencyMinus_le_adjoint_domain hM))⟩
    exact (le_sup_right : Submodule.span ℂ {phiP + Complex.exp ((θ' : ℂ) * I) • phiM} ≤ _)
      (Submodule.subset_span rfl)
  obtain ⟨x, zeta, hxzeta⟩ := (mem_deficiencyExtensionDomain_iff A phiP phiM _ _).mp hmem_ext.1
  have h1 : (0 : H) + (1 : ℂ) • phiP + Complex.exp ((θ' : ℂ) * I) • phiM =
      (x : H) + zeta • phiP + (zeta * Complex.exp ((θ : ℂ) * I)) • phiM := by
    calc (0 : H) + (1 : ℂ) • phiP + Complex.exp ((θ' : ℂ) * I) • phiM
        = phiP + Complex.exp ((θ' : ℂ) * I) • phiM := by simp
      _ = (x : H) + zeta • (phiP + Complex.exp ((θ : ℂ) * I) • phiM) := hxzeta
      _ = (x : H) + zeta • phiP + (zeta * Complex.exp ((θ : ℂ) * I)) • phiM := by
            rw [smul_add, smul_smul]; abel
  have hp1 : phiP + Complex.exp ((θ' : ℂ) * I) • phiM ∈ A†.domain := hmem_ext.2
  obtain ⟨p, _, hp_uniq⟩ := A.existsUnique_decomp_adjoint_domain hd hsym hcl ⟨_, hp1⟩
  have h0_eq : ((0 : A.domain), (⟨phiP, hP⟩ : A.deficiencyPlus),
      (⟨Complex.exp ((θ' : ℂ) * I) • phiM, A.deficiencyMinus.smul_mem _ hM⟩ : A.deficiencyMinus)) =
      (x, (⟨zeta • phiP, A.deficiencyPlus.smul_mem zeta hP⟩ : A.deficiencyPlus),
      (⟨(zeta * Complex.exp ((θ : ℂ) * I)) • phiM, A.deficiencyMinus.smul_mem _ hM⟩ :
        A.deficiencyMinus)) := by
    have hp_left := hp_uniq ((0 : A.domain), ⟨phiP, hP⟩, ⟨Complex.exp ((θ' : ℂ) * I) • phiM,
      A.deficiencyMinus.smul_mem _ hM⟩) (by simp)
    have hp_right := hp_uniq (x, ⟨zeta • phiP, A.deficiencyPlus.smul_mem zeta hP⟩,
      ⟨(zeta * Complex.exp ((θ : ℂ) * I)) • phiM, A.deficiencyMinus.smul_mem _ hM⟩)
      (by simpa using (show phiP + Complex.exp ((θ' : ℂ) * I) • phiM =
        (x : H) + zeta • phiP + (zeta * Complex.exp ((θ : ℂ) * I)) • phiM by simpa using h1))
    exact hp_left.trans hp_right.symm
  have hzeta1 : zeta = 1 := by
    have hsp := congrArg (fun q : A.domain × A.deficiencyPlus × A.deficiencyMinus ↦ (q.2.1 : H))
      h0_eq
    dsimp only at hsp
    have hsm : (1 : ℂ) • phiP = zeta • phiP := by simpa using hsp
    exact (smul_left_injective ℂ hphi_ne hsm).symm
  have hexp_eq : Complex.exp ((θ' : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
    have hsm := congrArg (fun q : A.domain × A.deficiencyPlus × A.deficiencyMinus ↦ (q.2.2 : H))
      h0_eq
    dsimp only at hsm
    rw [hzeta1, one_mul] at hsm
    exact smul_left_injective ℂ hphiM_ne hsm
  have hdif_exp : Complex.exp (((θ' - θ : ℝ) : ℂ) * I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdif_exp
  have hk_real : θ' - θ = (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, mul_assoc, Complex.intCast_re, Complex.re_ofNat,
      Complex.ofReal_re, Complex.intCast_im, Complex.im_ofNat, Complex.ofReal_im] at him
    linarith
  have hk0 : k = 0 := by
    have hlow : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [hθ'_mem.1, hθ_mem.2]
    have hup : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hθ'_mem.2, hθ_mem.1]
    have hk_lt1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hk_gt_neg1 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
    have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast hk_gt_neg1, by exact_mod_cast hk_lt1⟩
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk_real
  linarith

end ExtensionComplete

end VonNeumannOneOne

/-! ### Parametrized `U(1)` distinct-extension witness on `ℓ²(ℕ, ℂ)` -/

section Witness

private abbrev WitnessSeq : Type := lp (fun _ : ℕ ↦ ℂ) 2

private lemma summable_inv_succ_sq : Summable (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ)) ^ 2) := by
  have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr h1).congr
    fun _ ↦ by simp

private def baseDiagDom : Submodule ℂ WitnessSeq where
  carrier := {x : WitnessSeq | Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x n) 2}
  zero_mem' := by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (0 : WitnessSeq) n) 2
    simpa only [lp.coeFn_zero, Pi.zero_apply, mul_zero] using
      (zero_mem_ℓp' (E := fun _ : ℕ ↦ ℂ) (p := 2))
  add_mem' := fun {x y} hx hy ↦ by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (x + y) n) 2
    convert hx.add hy using 1; ext n; simp [mul_add]
  smul_mem' := fun c {x} hx ↦ by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (c • x) n) 2
    convert hx.const_smul c using 1
    ext n; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

private def baseDiagOp : WitnessSeq →ₗ.[ℂ] WitnessSeq where
  domain := baseDiagDom
  toFun :=
    { toFun := fun x ↦ ⟨fun n ↦ ((n + 1 : ℕ) : ℂ) * x.1 n, x.2⟩
      map_add' := fun x y ↦ lp.ext <| funext fun n ↦ by
        change ((n + 1 : ℕ) : ℂ) * (x.1 + y.1) n =
          ((n + 1 : ℕ) : ℂ) * x.1 n + ((n + 1 : ℕ) : ℂ) * y.1 n
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c x ↦ lp.ext <| funext fun n ↦ by
        change ((n + 1 : ℕ) : ℂ) * (c • x.1) n = c * (((n + 1 : ℕ) : ℂ) * x.1 n)
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }

private lemma baseDiagOp_apply_coord (x : baseDiagOp.domain) (n : ℕ) :
    baseDiagOp x n = ((n + 1 : ℕ) : ℂ) * (x : WitnessSeq) n := rfl

private lemma baseDiagOp_isFormalAdjoint : baseDiagOp.IsFormalAdjoint baseDiagOp := fun x y ↦ by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [baseDiagOp_apply_coord, RCLike.inner_apply, map_mul, Complex.conj_natCast]; ring

private lemma baseDiagOp_inv_exists (v : WitnessSeq) :
    ∃ x : baseDiagOp.domain, baseDiagOp x = v := by
  have hmem : Memℓp (fun n : ℕ ↦ v n / ((n + 1 : ℕ) : ℂ)) 2 :=
    Memℓp.mono' (g := ⇑v) v.2 fun n ↦ by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  let x : WitnessSeq := ⟨fun n ↦ v n / ((n + 1 : ℕ) : ℂ), hmem⟩
  have hx_dom : x ∈ baseDiagOp.domain := by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (v n / ((n + 1 : ℕ) : ℂ))) 2
    have hEq : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (v n / ((n + 1 : ℕ) : ℂ))) = ⇑v :=
      funext fun n ↦ mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    rw [hEq]; exact v.2
  exact ⟨⟨x, hx_dom⟩, lp.ext <| funext fun n ↦
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))⟩

private def wStar : WitnessSeq :=
  ⟨fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℕ) : ℂ), by
    change Memℓp (fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℕ) : ℂ)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    exact summable_inv_succ_sq.congr fun n ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_div, norm_one, Complex.norm_natCast]⟩

private lemma smul_wStar_not_mem_baseDiagDom {a : ℂ} (ha : a ≠ 0) :
    a • wStar ∉ baseDiagOp.domain := by
  intro hmem
  have htend : Tendsto (fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℂ) * (a • wStar) n‖ ^ 2) atTop (𝓝 0) :=
    (by simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp hmem :
      Summable _).tendsto_atTop_zero
  have hconst : ∀ n : ℕ, ‖((n + 1 : ℕ) : ℂ) * (a • wStar) n‖ ^ 2 = ‖a‖ ^ 2 := fun n ↦ by
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h1 : (a • wStar) n = a * (1 / ((n + 1 : ℕ) : ℂ)) := rfl
    congr 1; congr 1; rw [h1]; field_simp [hne]
  have ht : Tendsto (fun _ : ℕ ↦ ‖a‖ ^ 2) atTop (𝓝 0) :=
    htend.congr (fun n ↦ hconst n)
  exact ha (norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds ht)))

private def restrOneDom : Submodule ℂ WitnessSeq where
  carrier := {x : WitnessSeq | ∃ hx : x ∈ baseDiagOp.domain, ⟪wStar, baseDiagOp ⟨x, hx⟩⟫_ℂ = 0}
  zero_mem' := ⟨baseDiagOp.domain.zero_mem, by
    change ⟪wStar, baseDiagOp (0 : baseDiagOp.domain)⟫_ℂ = 0
    rw [map_zero, inner_zero_right]⟩
  add_mem' := fun {x y} ⟨hx, hx0⟩ ⟨hy, hy0⟩ ↦
    ⟨baseDiagOp.domain.add_mem hx hy,
      by change ⟪wStar, baseDiagOp (⟨x, hx⟩ + ⟨y, hy⟩)⟫_ℂ = 0
         rw [map_add, inner_add_right, hx0, hy0, add_zero]⟩
  smul_mem' := fun c {x} ⟨hx, hx0⟩ ↦
    ⟨baseDiagOp.domain.smul_mem c hx,
      by change ⟪wStar, baseDiagOp (c • ⟨x, hx⟩)⟫_ℂ = 0
         rw [map_smul, inner_smul_right, hx0, mul_zero]⟩

private def restrOneOp : WitnessSeq →ₗ.[ℂ] WitnessSeq where
  domain := restrOneDom
  toFun :=
    { toFun := fun x ↦ baseDiagOp ⟨(x : WitnessSeq), x.2.1⟩
      map_add' := fun x y ↦ by
        change baseDiagOp (⟨(x : WitnessSeq), x.2.1⟩ + ⟨(y : WitnessSeq), y.2.1⟩) = _; rw [map_add]
      map_smul' := fun c x ↦ by
        change baseDiagOp (c • ⟨(x : WitnessSeq), x.2.1⟩) = _; rw [map_smul, RingHom.id_apply] }

private lemma restrOneOp_le : restrOneOp ≤ baseDiagOp :=
  ⟨fun _ hx ↦ hx.1, fun _ _ hxy ↦ congrArg baseDiagOp (Subtype.ext hxy)⟩

private lemma restrOneOp_isFormalAdjoint : restrOneOp.IsFormalAdjoint restrOneOp :=
  baseDiagOp_isFormalAdjoint.mono restrOneOp_le restrOneOp_le

private lemma baseDiagOp_isSelfAdjoint : IsSelfAdjoint baseDiagOp :=
  isSelfAdjoint_of_surjective_sub_smul baseDiagOp_isFormalAdjoint (μ := 0) fun y ↦ by
    obtain ⟨x, hx⟩ := baseDiagOp_inv_exists y
    exact ⟨x, by simpa only [RCLike.ofReal_zero, zero_smul, sub_zero] using hx⟩

private lemma restrOneOp_isClosed : restrOneOp.IsClosed := by
  have hgraph : (restrOneOp.graph : Set (WitnessSeq × WitnessSeq)) =
      (baseDiagOp.graph : Set (WitnessSeq × WitnessSeq)) ∩
        ((fun p : WitnessSeq × WitnessSeq ↦ ⟪wStar, p.2⟫_ℂ) ⁻¹' {0}) := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, mem_graph_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨u, hux, huy⟩ ↦ ⟨⟨⟨(u : WitnessSeq), u.2.1⟩, hux, huy⟩, huy ▸ u.2.2⟩,
      fun ⟨⟨u, hux, huy⟩, h0⟩ ↦ ⟨⟨(u : WitnessSeq), u.2, huy.symm ▸ h0⟩, hux, huy⟩⟩
  rw [IsClosed, hgraph]
  exact baseDiagOp_isSelfAdjoint.isClosed.inter
    (isClosed_singleton.preimage (continuous_const.inner continuous_snd))

private lemma span_wStar_hasOrthogonalProjection :
    (Submodule.span ℂ ({wStar} : Set WitnessSeq)).HasOrthogonalProjection := by
  have _ : FiniteDimensional ℂ (Submodule.span ℂ ({wStar} : Set WitnessSeq)) :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  have hcl : _root_.IsClosed ((Submodule.span ℂ ({wStar} : Set WitnessSeq)) : Set WitnessSeq) :=
    Submodule.isClosed_of_finiteDimensional _
  let _ : CompleteSpace (Submodule.span ℂ ({wStar} : Set WitnessSeq)) := hcl.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

private lemma restrOneOp_dense : Dense (restrOneOp.domain : Set WitnessSeq) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨z, hz⟩ := baseDiagOp_inv_exists y
  have hzw : (z : WitnessSeq) ∈ (Submodule.span ℂ ({wStar} : Set WitnessSeq))ᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    obtain ⟨x, hx⟩ := baseDiagOp_inv_exists v
    have hv0 : ⟪wStar, baseDiagOp x⟫_ℂ = 0 :=
      hx ▸ (Submodule.mem_orthogonal _ v).mp hv wStar (Submodule.subset_span rfl)
    have hyx : ⟪y, (x : WitnessSeq)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ y).mp hy (x : WitnessSeq) ⟨x.2, hv0⟩
    calc ⟪v, (z : WitnessSeq)⟫_ℂ = ⟪baseDiagOp x, (z : WitnessSeq)⟫_ℂ := by rw [hx]
      _ = ⟪(x : WitnessSeq), baseDiagOp z⟫_ℂ := baseDiagOp_isFormalAdjoint x z
      _ = conj ⟪y, (x : WitnessSeq)⟫_ℂ := by rw [hz, ← inner_conj_symm]
      _ = 0 := by rw [hyx, _root_.map_zero]
  let _ := span_wStar_hasOrthogonalProjection
  rw [Submodule.orthogonal_orthogonal] at hzw
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hzw
  have ha0 : a = 0 := by
    by_contra hne
    exact smul_wStar_not_mem_baseDiagDom hne (ha.symm ▸ z.2)
  have hz0 : z = 0 := Subtype.ext (show (z : WitnessSeq) = 0 by rw [← ha, ha0, zero_smul])
  rw [← hz, hz0, map_zero]

private lemma succ_add_im_ne_zero (t : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.zero_re] at hre
  exact Nat.succ_ne_zero n (by exact_mod_cast hre)

private def defVecOne (t : ℝ) : WitnessSeq :=
  ⟨fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * wStar n,
    Memℓp.mono' (g := ⇑wStar) wStar.2 fun n ↦ by
      rw [norm_mul, norm_div]
      have hre : (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I).re = ((n + 1 : ℕ) : ℝ) := by simp
      have hle : ‖((n + 1 : ℕ) : ℂ)‖ ≤ ‖((n + 1 : ℕ) : ℂ) - (t : ℂ) * I‖ := by
        rw [Complex.norm_natCast]
        exact (abs_of_nonneg (Nat.cast_nonneg _)).symm.trans_le (hre ▸ Complex.abs_re_le_norm _)
      have hpos : 0 < ‖((n + 1 : ℕ) : ℂ) - (t : ℂ) * I‖ :=
        lt_of_lt_of_le (by rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos n) hle
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right ((div_le_one hpos).mpr hle) (norm_nonneg _)⟩

private lemma defVecOne_apply (t : ℝ) (n : ℕ) :
    defVecOne t n = ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * wStar n := rfl

private lemma defVecOne_ne_zero (t : ℝ) : defVecOne t ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun f : WitnessSeq ↦ f 0) h
  have h1 : (1 : ℂ) - (t : ℂ) * I ≠ 0 := by
    have h' := succ_add_im_ne_zero (-t) 0; push_cast at h' ⊢; simpa [sub_eq_add_neg] using h'
  have hw0 : wStar 0 = 1 := by simp [wStar]
  rw [defVecOne_apply, lp.coeFn_zero, Pi.zero_apply] at h0
  norm_num at h0
  rw [hw0] at h0
  rcases h0 with h0 | h0
  · exact h1 h0
  · exact one_ne_zero h0

private lemma inner_defVecOne_smul_sub (t : ℝ) (x : baseDiagOp.domain) :
    ⟪defVecOne t, conj ((t : ℂ) * I) • (x : WitnessSeq) - baseDiagOp x⟫_ℂ =
      -⟪wStar, baseDiagOp x⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have h1 : (conj ((t : ℂ) * I) • (x : WitnessSeq) - baseDiagOp x) n =
      -(((n + 1 : ℕ) : ℂ) + (t : ℂ) * I) * (x : WitnessSeq) n := by
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      baseDiagOp_apply_coord, _root_.map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have h2 : (starRingEnd ℂ) (defVecOne t n) =
      ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) + (t : ℂ) * I) * (starRingEnd ℂ) (wStar n) := by
    have hconj_den : (starRingEnd ℂ) (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) =
        ((n + 1 : ℕ) : ℂ) + (t : ℂ) * I := by
      rw [_root_.map_sub, _root_.map_mul, Complex.conj_natCast, Complex.conj_ofReal,
        Complex.conj_I]; ring
    rw [defVecOne_apply, _root_.map_mul, _root_.map_div₀, Complex.conj_natCast, hconj_den]
  simp only [RCLike.inner_apply, h1, h2, baseDiagOp_apply_coord]
  have hne := succ_add_im_ne_zero t n
  field_simp [hne]

private lemma defVecOne_span_deficiency (t : ℝ) :
    restrOneOp.deficiencySubspace ((t : ℂ) * I) = Submodule.span ℂ {defVecOne t} := by
  ext u
  rw [deficiencySubspace_eq_range_orthogonal restrOneOp_dense, Submodule.mem_orthogonal']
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
    let w : WitnessSeq := ⟨fun n ↦ (1 - (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)) * u n, hw_mem⟩
    have hmul_w : ∀ v : WitnessSeq,
        (fun n ↦ (((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) *
          ((1 - (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)) * v n))) = ⇑v := fun v ↦ funext fun n ↦ by
      have hnum : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hdn : ((n + 1 : ℕ) : ℂ) - (t : ℂ) * I ≠ 0 := by
        have h := succ_add_im_ne_zero (-t) n; push_cast at h; simpa [sub_eq_add_neg] using h
      field_simp [hnum, hdn]
    have hw_orth : w ∈ (Submodule.span ℂ ({wStar} : Set WitnessSeq))ᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      obtain ⟨x, hx⟩ := baseDiagOp_inv_exists v
      have hx0 : ⟪wStar, baseDiagOp x⟫_ℂ = 0 :=
        hx ▸ (Submodule.mem_orthogonal _ v).mp hv wStar (Submodule.subset_span rfl)
      let xr : restrOneOp.domain := ⟨(x : WitnessSeq), x.2, hx0⟩
      have h0 : ⟪u, conj ((t : ℂ) * I) • (x : WitnessSeq) - baseDiagOp x⟫_ℂ = 0 :=
        hu _ (LinearMap.mem_range.mpr ⟨xr, restrOneOp.smulSub_apply (conj ((t : ℂ) * I)) xr⟩)
      have hsub_u : ⟪u, conj ((t : ℂ) * I) • (x : WitnessSeq) - baseDiagOp x⟫_ℂ =
          -⟪w, baseDiagOp x⟫_ℂ := by
        rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_neg]
        refine tsum_congr fun n ↦ ?_
        have h1 : (conj ((t : ℂ) * I) • (x : WitnessSeq) - baseDiagOp x) n =
            -(((n + 1 : ℕ) : ℂ) + (t : ℂ) * I) * (x : WitnessSeq) n := by
          simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            baseDiagOp_apply_coord, _root_.map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
        have hw_n : w n = (1 - (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)) * u n := rfl
        have hconj_wn : (starRingEnd ℂ) (w n) =
            (1 + (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)) * (starRingEnd ℂ) (u n) := by
          rw [hw_n, _root_.map_mul, _root_.map_sub, _root_.map_one, _root_.map_div₀, _root_.map_mul,
            Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]; ring
        simp only [RCLike.inner_apply, h1, hconj_wn, baseDiagOp_apply_coord]
        have hnum : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp [hnum]
      rw [hsub_u, neg_eq_zero] at h0
      rw [← hx, ← inner_conj_symm, h0, _root_.map_zero]
    let _ := span_wStar_hasOrthogonalProjection
    rw [Submodule.orthogonal_orthogonal] at hw_orth
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw_orth
    refine Submodule.mem_span_singleton.mpr ⟨c, lp.ext <| funext fun n ↦ ?_⟩
    have hcn : c * wStar n = w n := congrArg (fun f : WitnessSeq ↦ f n) hc
    have hcw := congrArg
      (fun z : ℂ ↦ ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * z) hcn
    dsimp only at hcw
    calc (c • defVecOne t) n
        = c * (((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * wStar n) := by
            rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, defVecOne_apply]
      _ = ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * (c * wStar n) := by ring
      _ = ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * w n := hcw
      _ = u n := by simpa [w] using congrFun (hmul_w u) n
  · intro hu y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [inner_smul_left, smulSub_apply]
    have hx' : restrOneOp x = baseDiagOp ⟨(x : WitnessSeq), x.2.1⟩ := rfl
    rw [hx', inner_defVecOne_smul_sub t ⟨(x : WitnessSeq), x.2.1⟩, x.2.2]
    simp

/-- Parametrized `U(1)` distinct-extension witness on `ℓ²(ℕ, ℂ)` showing that distinct angles
`θ ∈ [0, 2π)` produce distinct self-adjoint extensions of a `(1, 1)` closed symmetric operator. -/
theorem exists_distinct_deficiencyExtensions_l2 :
    ∃ (A : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (phiP phiM : lp (fun _ : ℕ ↦ ℂ) 2),
      Dense (A.domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      A.IsFormalAdjoint A ∧
      A.IsClosed ∧
      phiP ∈ A.deficiencyPlus ∧
      phiM ∈ A.deficiencyMinus ∧
      phiP ≠ 0 ∧
      ‖phiP‖ = ‖phiM‖ ∧
      IsSelfAdjoint (A.deficiencyExtension phiP phiM 1) ∧
      IsSelfAdjoint (A.deficiencyExtension phiP phiM (-1)) ∧
      A.deficiencyExtension phiP phiM 1 ≠ A.deficiencyExtension phiP phiM (-1) := by
  have hplus_span : restrOneOp.deficiencyPlus = Submodule.span ℂ {defVecOne 1} := by
    rw [deficiencyPlus_def, ← (by simp : ((1 : ℝ) : ℂ) * I = I), defVecOne_span_deficiency 1]
  have hminus_span : restrOneOp.deficiencyMinus = Submodule.span ℂ {defVecOne (-1)} := by
    rw [deficiencyMinus_def, ← (by simp : ((-1 : ℝ) : ℂ) * I = -I), defVecOne_span_deficiency (-1)]
  have hp_rank : restrOneOp.deficiencyIndexPlus = 1 := by
    have _ : FiniteDimensional ℂ restrOneOp.deficiencyPlus := by
      rw [hplus_span]; exact FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
    rw [deficiencyIndexPlus_eq_finrank, hplus_span,
      finrank_span_singleton (defVecOne_ne_zero 1)]
    simp
  have hm_rank : restrOneOp.deficiencyIndexMinus = 1 := by
    have _ : FiniteDimensional ℂ restrOneOp.deficiencyMinus := by
      rw [hminus_span]; exact FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
    rw [deficiencyIndexMinus_eq_finrank, hminus_span,
      finrank_span_singleton (defVecOne_ne_zero (-1))]
    simp
  have hphiP : defVecOne 1 ∈ restrOneOp.deficiencyPlus := by
    rw [hplus_span]; exact Submodule.subset_span rfl
  have hphiM_mem : defVecOne (-1) ∈ restrOneOp.deficiencyMinus := by
    rw [hminus_span]; exact Submodule.subset_span rfl
  let phiP := defVecOne 1
  let c : ℂ := ((‖phiP‖ / ‖defVecOne (-1)‖ : ℝ) : ℂ)
  let phiM := c • defVecOne (-1)
  have hphiP_ne : phiP ≠ 0 := defVecOne_ne_zero 1
  have hphiM_ne : defVecOne (-1) ≠ 0 := defVecOne_ne_zero (-1)
  have hnorm : ‖phiP‖ = ‖phiM‖ := by
    dsimp only [phiM, c]
    rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hphiM_ne)]
  have hphiM : phiM ∈ restrOneOp.deficiencyMinus := restrOneOp.deficiencyMinus.smul_mem c hphiM_mem
  have hSA1 := isSelfAdjoint_deficiencyExtension restrOneOp_dense restrOneOp_isFormalAdjoint
    restrOneOp_isClosed hp_rank hm_rank hphiP hphiM hphiP_ne hnorm (z := 1) (by simp)
  have hSAm1 := isSelfAdjoint_deficiencyExtension restrOneOp_dense restrOneOp_isFormalAdjoint
    restrOneOp_isClosed hp_rank hm_rank hphiP hphiM hphiP_ne hnorm (z := -1) (by simp)
  have hne_ext : restrOneOp.deficiencyExtension phiP phiM 1 ≠
      restrOneOp.deficiencyExtension phiP phiM (-1) := by
    intro heq
    have huniq := existsUnique_theta_deficiencyExtension_eq_of_isSelfAdjoint restrOneOp_dense
      restrOneOp_isFormalAdjoint restrOneOp_isClosed hp_rank hm_rank hphiP hphiM hphiP_ne hnorm
      (le_deficiencyExtension restrOneOp_dense restrOneOp_isFormalAdjoint hphiP hphiM 1) hSA1
    have h0 : Complex.exp ((0 : ℝ) * I) = 1 := by simp
    have hpi : Complex.exp (((Real.pi : ℝ) : ℂ) * I) = -1 := Complex.exp_pi_mul_I
    have h0_eq := huniq.unique ⟨⟨le_rfl, by positivity⟩, by rw [h0]⟩
      ⟨⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, by rw [hpi, ← heq]⟩
    linarith [Real.pi_pos]
  exact ⟨restrOneOp, phiP, phiM, restrOneOp_dense, restrOneOp_isFormalAdjoint, restrOneOp_isClosed,
    hphiP, hphiM, hphiP_ne, hnorm, hSA1, hSAm1, hne_ext⟩

end Witness

end LinearPMap

end
