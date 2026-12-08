module

public import PaperLib.InformationTheory.ConstacyclicQMDS.QuantumSingletonBound
public import PaperLib.InformationTheory.ConstacyclicQMDS.WeylOperator

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Stabilizer Projectors and the Ashikhmin–Knill Hermitian Stabilizer Theorem

This module constructs `q`-ary Hilbert-space quantum stabilizer codes on `QuditSpace F ι` from
symplectic-isotropic `F`-subspaces and `σ`-Hermitian self-orthogonal `E`-linear codes over a
quadratic finite-field extension `(E, σ)`:

1. **Commuting `p`-torsion stabilizer projectors and isotropic stabilizer codes**
   (`QuantumInformation.projOne`, `QuantumInformation.stabilizerProj`,
   `QuantumInformation.stabilizerCode`, `QuantumInformation.card_mul_finrank_stabilizerCode`,
   `QuantumInformation.detectsQuantumErrors_stabilizerCode`,
   `QuantumInformation.detectsQuantumErrorsPure_stabilizerCode`).
2. **Ashikhmin–Knill Hermitian stabilizer theorem and alphabet transport**
   (`QuantumInformation.hermitianStabilizerCode`,
   `QuantumInformation.ashikhmin_knill_hermitian_stabilizer`,
   `QuantumInformation.ashikhmin_knill_quantumMDS`,
   `QuantumInformation.quditAlphabetEquiv`,
   `QuantumInformation.exists_quantumMDS_of_hermitian_self_orthogonal`,
   `QuantumInformation.exists_quantumCodeQary_of_hermitian_self_orthogonal`).

## Main declarations

- `QuantumInformation.projOne`, `QuantumInformation.stabilizerProj`,
  `QuantumInformation.stabilizerCode`
- `QuantumInformation.card_mul_finrank_stabilizerCode`,
  `QuantumInformation.detectsQuantumErrors_stabilizerCode`,
  `QuantumInformation.detectsQuantumErrorsPure_stabilizerCode`
- `QuantumInformation.hermitianStabilizerCode`,
  `QuantumInformation.ashikhmin_knill_hermitian_stabilizer`,
  `QuantumInformation.ashikhmin_knill_quantumMDS`
- `QuantumInformation.quditAlphabetEquiv`,
  `QuantumInformation.exists_quantumMDS_of_hermitian_self_orthogonal`,
  `QuantumInformation.exists_quantumCodeQary_of_hermitian_self_orthogonal`
-/

@[expose] public section

open Finset Matrix BigOperators
open scoped InnerProductSpace

namespace QuantumInformation

open PaperLib.QuantumInformation

section SpectralProjectors

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Spectral `+1`-eigenspace projector `(1 / p) • ∑_{t = 0}^{p - 1} U^t` of a `p`-torsion
endomorphism `U`. -/
noncomputable def projOne (p : ℕ) (U : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  (p : ℂ)⁻¹ • ∑ t ∈ Finset.range p, U ^ t

/-- Cyclic invariance `U * projOne p U = projOne p U` when `1 ≤ p` and `U ^ p = 1`. -/
theorem mul_projOne_of_pow_eq_one {p : ℕ} (hp : 1 ≤ p)
    {U : V →ₗ[ℂ] V} (hUp : U ^ p = 1) :
    U * projOne p U = projOne p U := by
  rw [projOne, mul_smul_comm, Finset.mul_sum]
  congr 1
  have hsplit : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
    have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
    conv_lhs => rw [hp_eq, Finset.range_add_one]
  have hnot1 : p - 1 ∉ Finset.range (p - 1) := Finset.notMem_range_self
  conv_lhs => rw [hsplit, Finset.sum_insert hnot1]
  have htop : U * U ^ (p - 1) = U ^ 0 := by
    rw [← pow_succ', Nat.sub_add_cancel hp, hUp, pow_zero]
  rw [htop]
  have hshift : (∑ x ∈ Finset.range (p - 1), U * U ^ x) =
      ∑ y ∈ Finset.image (· + 1) (Finset.range (p - 1)), U ^ y := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.add_right_cancel h]
    exact Finset.sum_congr rfl fun t _ ↦ (pow_succ' U t).symm
  rw [hshift]
  have himg : insert 0 (Finset.image (· + 1) (Finset.range (p - 1))) = Finset.range p := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩) <;> omega
    · intro hk
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · exact Or.inr ⟨k - 1, by omega, by omega⟩
  have hnot0 : 0 ∉ Finset.image (· + 1) (Finset.range (p - 1)) := by simp
  rw [← Finset.sum_insert hnot0, himg]

/-- `U ^ k * projOne p U = projOne p U` for all `k : ℕ` when `1 ≤ p` and `U ^ p = 1`. -/
theorem pow_mul_projOne_of_pow_eq_one {p : ℕ} (hp : 1 ≤ p)
    {U : V →ₗ[ℂ] V} (hUp : U ^ p = 1) (k : ℕ) :
    U ^ k * projOne p U = projOne p U := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_assoc, mul_projOne_of_pow_eq_one hp hUp, ih]

/-- Idempotence `projOne p U * projOne p U = projOne p U` when `1 ≤ p` and `U ^ p = 1`. -/
theorem projOne_mul_self {p : ℕ} (hp : 1 ≤ p)
    {U : V →ₗ[ℂ] V} (hUp : U ^ p = 1) :
    projOne p U * projOne p U = projOne p U := by
  conv_lhs => enter [1]; rw [projOne]
  rw [smul_mul_assoc, Finset.sum_mul]
  have hterm : ∀ t ∈ Finset.range p, U ^ t * projOne p U = projOne p U :=
    fun t _ ↦ pow_mul_projOne_of_pow_eq_one hp hUp t
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℂ p (projOne p U), smul_smul]
  have hp_nz : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [inv_mul_cancel₀ hp_nz, one_smul]

/-- Commuting operators have commuting `projOne` projectors. -/
theorem commute_projOne (p : ℕ) {U₁ U₂ : V →ₗ[ℂ] V}
    (h : Commute U₁ U₂) : Commute (projOne p U₁) (projOne p U₂) := by
  change projOne p U₁ * projOne p U₂ = projOne p U₂ * projOne p U₁
  simp only [projOne, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  exact Commute.sum_right _ _ _ fun t₁ _ ↦ Commute.sum_left _ _ _ fun t₂ _ ↦ h.pow_pow t₂ t₁

/-- If `W` commutes with each `U r`, then `W` commutes with `(List.ofFn (projOne p ∘ U)).prod`. -/
theorem commute_listProd_projOne {m : ℕ} (p : ℕ) {W : V →ₗ[ℂ] V} {U : Fin m → V →ₗ[ℂ] V}
    (hcomm : ∀ r, Commute W (U r)) :
    Commute W (List.ofFn fun r ↦ projOne p (U r)).prod := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons]
    refine Commute.mul_right ?_ (ih fun r ↦ hcomm r.succ)
    change W * projOne p (U 0) = projOne p (U 0) * W
    rw [projOne, mul_smul_comm, smul_mul_assoc]
    congr 1
    exact Commute.sum_right _ _ _ fun t _ ↦ (hcomm 0).pow_right t

/-- Expansion of an ordered product `(List.ofFn fun r : Fin m ↦ projOne p (U r)).prod` as a sum over
`Fin m → Fin p` when `1 ≤ p`. -/
theorem listProd_projOne_eq_smul_sum {m p : ℕ} (hp : 1 ≤ p) (U : Fin m → V →ₗ[ℂ] V) :
    (List.ofFn fun r ↦ projOne p (U r)).prod =
      ((p : ℂ) ^ m)⁻¹ •
        ∑ a : Fin m → Fin p, (List.ofFn fun r ↦ U r ^ (a r).1).prod := by
  have _ : NeZero p := ⟨by omega⟩
  induction m with
  | zero =>
    have huniq : (Finset.univ : Finset (Fin 0 → Fin p)) = {Fin.elim0} := by
      ext f
      exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim f Fin.elim0),
        fun _ ↦ Finset.mem_univ f⟩
    rw [huniq, Finset.sum_singleton]
    simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun r ↦ U r.succ)]
    rw [projOne, ← Fin.sum_univ_eq_sum_range, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← mul_inv, ← pow_succ', Finset.sum_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    let eSplit : Fin p × (Fin m → Fin p) ≃ (Fin (m + 1) → Fin p) :=
      { toFun := fun ⟨t, a'⟩ ↦ Fin.cases t a'
        invFun := fun a ↦ (a 0, fun r ↦ a r.succ)
        left_inv := fun ⟨t, a'⟩ ↦ by ext <;> simp
        right_inv := fun a ↦ by ext j; cases j using Fin.cases <;> simp }
    rw [← Fintype.sum_prod_type (fun ta : Fin p × (Fin m → Fin p) ↦
      U 0 ^ ta.1.1 * (List.ofFn fun r ↦ U r.succ ^ (ta.2 r).1).prod)]
    refine (Equiv.sum_comp eSplit.symm _).symm.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [List.ofFn_succ, List.prod_cons]
    rfl

end SpectralProjectors

section HilbertProjectors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Self-adjointness `LinearMap.adjoint (projOne p U) = projOne p U` for unitary `p`-torsion `U`. -/
theorem adjoint_projOne {p : ℕ} (hp : 1 ≤ p)
    {U : H →ₗ[ℂ] H} (hUp : U ^ p = 1) (hU_unit : LinearMap.adjoint U * U = 1) :
    LinearMap.adjoint (projOne p U) = projOne p U := by
  have hmul_all : ∀ t : ℕ, LinearMap.adjoint (U ^ t) * U ^ t = 1 := by
    intro t
    induction t with
    | zero => simp
    | succ k ih =>
      have hcomp : U ^ (k + 1) = (U ^ k).comp U := by rw [pow_succ]; rfl
      rw [hcomp, LinearMap.adjoint_comp]
      change (LinearMap.adjoint U * LinearMap.adjoint (U ^ k)) * (U ^ k * U) = 1
      calc (LinearMap.adjoint U * LinearMap.adjoint (U ^ k)) * (U ^ k * U)
          = LinearMap.adjoint U * ((LinearMap.adjoint (U ^ k) * U ^ k) * U) := by noncomm_ring
        _ = 1 := by rw [ih, one_mul, hU_unit]
  have hadj_pow : ∀ t ∈ Finset.range p,
      LinearMap.adjoint (U ^ t) = U ^ ((p - t) % p) := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hright : U ^ t * U ^ ((p - t) % p) = 1 := by
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have hlt : p - t < p := by omega
        rw [Nat.mod_eq_of_lt hlt, ← pow_add, Nat.add_sub_of_le (by omega), hUp]
    calc LinearMap.adjoint (U ^ t)
        = LinearMap.adjoint (U ^ t) * (U ^ t * U ^ ((p - t) % p)) := by rw [hright, mul_one]
      _ = (LinearMap.adjoint (U ^ t) * U ^ t) * U ^ ((p - t) % p) := (mul_assoc _ _ _).symm
      _ = U ^ ((p - t) % p) := by rw [hmul_all t, one_mul]
  dsimp only [projOne]
  rw [map_smulₛₗ, map_sum]
  have hinv_conj : (starRingEnd ℂ) (p : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
    rw [map_inv₀, map_natCast]
  rw [hinv_conj]
  congr 1
  rw [Finset.sum_congr rfl hadj_pow]
  refine Finset.sum_bij (fun t _ ↦ (p - t) % p) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro t _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_range] at ht₁ ht₂
    by_cases h1 : t₁ = 0
    · subst h1
      rw [Nat.sub_zero, Nat.mod_self] at heq
      by_cases h2 : t₂ = 0
      · exact h2.symm
      · rw [Nat.mod_eq_of_lt (by omega : p - t₂ < p)] at heq; omega
    · by_cases h2 : t₂ = 0
      · subst h2
        rw [Nat.sub_zero, Nat.mod_self] at heq
        rw [Nat.mod_eq_of_lt (by omega : p - t₁ < p)] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega : p - t₁ < p),
          Nat.mod_eq_of_lt (by omega : p - t₂ < p)] at heq
        omega
  · intro s hs
    rw [Finset.mem_range] at hs
    refine ⟨(p - s) % p, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    by_cases hs0 : s = 0
    · subst hs0; simp
    · rw [Nat.mod_eq_of_lt (by omega : p - s < p),
        Nat.mod_eq_of_lt (by omega : p - (p - s) < p)]
      omega

/-- Ordered product of `projOne p (U r)` over `Fin m` for a commuting family of unitary
`p`-torsion operators is idempotent, self-adjoint, and absorbs every `U r₀`. -/
theorem listProd_projOne_properties {m p : ℕ} (hp : 1 ≤ p) (U : Fin m → H →ₗ[ℂ] H)
    (hUp : ∀ r, U r ^ p = 1) (hU_unit : ∀ r, LinearMap.adjoint (U r) * U r = 1)
    (hcomm : ∀ r₁ r₂, Commute (U r₁) (U r₂)) :
    (List.ofFn fun r ↦ projOne p (U r)).prod * (List.ofFn fun r ↦ projOne p (U r)).prod =
        (List.ofFn fun r ↦ projOne p (U r)).prod ∧
      LinearMap.adjoint (List.ofFn fun r ↦ projOne p (U r)).prod =
        (List.ofFn fun r ↦ projOne p (U r)).prod ∧
      ∀ r₀ : Fin m,
        U r₀ * (List.ofFn fun r ↦ projOne p (U r)).prod =
            (List.ofFn fun r ↦ projOne p (U r)).prod ∧
          (List.ofFn fun r ↦ projOne p (U r)).prod * U r₀ =
            (List.ofFn fun r ↦ projOne p (U r)).prod := by
  induction m with
  | zero =>
    refine ⟨by simp, ?_, fun r₀ ↦ Fin.elim0 r₀⟩
    change LinearMap.adjoint LinearMap.id = LinearMap.id
    exact LinearMap.adjoint_id
  | succ m ih =>
    obtain ⟨hidem, hadj, habs⟩ := ih (fun r ↦ U r.succ) (fun r ↦ hUp r.succ)
      (fun r ↦ hU_unit r.succ) (fun r₁ r₂ ↦ hcomm r₁.succ r₂.succ)
    set P₀ := projOne p (U 0)
    set P' := (List.ofFn fun r : Fin m ↦ projOne p (U r.succ)).prod
    have hcons : (List.ofFn fun r : Fin (m + 1) ↦ projOne p (U r)).prod = P₀ * P' := by
      rw [List.ofFn_succ, List.prod_cons]
    have hcomm_U_P' : ∀ r₀ : Fin (m + 1), Commute (U r₀) P' := fun r₀ ↦
      commute_listProd_projOne p fun r ↦ hcomm r₀ r.succ
    have hcomm_P₀_P' : Commute P₀ P' := by
      change P₀ * P' = P' * P₀
      dsimp only [P₀]
      rw [projOne, smul_mul_assoc, mul_smul_comm]
      congr 1
      exact Commute.sum_left _ _ _ fun t _ ↦ (hcomm_U_P' 0).pow_left t
    rw [hcons]
    refine ⟨?_, ?_, fun r₀ ↦ ?_⟩
    · calc (P₀ * P') * (P₀ * P')
          = P₀ * (P' * P₀) * P' := by noncomm_ring
        _ = P₀ * (P₀ * P') * P' := by rw [← hcomm_P₀_P'.eq]
        _ = (P₀ * P₀) * (P' * P') := by noncomm_ring
        _ = P₀ * P' := by rw [projOne_mul_self hp (hUp 0), hidem]
    · change LinearMap.adjoint (P₀.comp P') = P₀ * P'
      rw [LinearMap.adjoint_comp]
      change LinearMap.adjoint P' * LinearMap.adjoint P₀ = P₀ * P'
      rw [hadj, adjoint_projOne hp (hUp 0) (hU_unit 0), hcomm_P₀_P'.eq]
    · cases r₀ using Fin.cases with
      | zero =>
        have hleft : U 0 * (P₀ * P') = P₀ * P' := by
          rw [← mul_assoc, mul_projOne_of_pow_eq_one hp (hUp 0)]
        have hcomm0 : Commute (U 0) (P₀ * P') := by
          refine Commute.mul_right ?_ (hcomm_U_P' 0)
          change U 0 * projOne p (U 0) = projOne p (U 0) * U 0
          rw [projOne, mul_smul_comm, smul_mul_assoc]
          congr 1
          exact Commute.sum_right _ _ _ fun t _ ↦ (Commute.refl (U 0)).pow_right t
        exact ⟨hleft, hcomm0.eq.symm.trans hleft⟩
      | succ j =>
        have hcomm_Uj_P₀ : U j.succ * P₀ = P₀ * U j.succ := by
          dsimp only [P₀]
          rw [projOne, mul_smul_comm, smul_mul_assoc]
          congr 1
          exact Commute.sum_right _ _ _ fun t _ ↦ (hcomm j.succ 0).pow_right t
        refine ⟨?_, ?_⟩
        · rw [← mul_assoc, hcomm_Uj_P₀, mul_assoc, (habs j).1]
        · rw [mul_assoc, (habs j).2]

end HilbertProjectors

/-- Dimension-trace identity: for any idempotent self-adjoint operator `P` on `QuditSpace Q ι`,
`(Module.finrank ℂ (LinearMap.range P) : ℂ) = ∑ x : ι → Q, opMat P x x`. -/
theorem finrank_range_eq_sum_diag_of_isProj {Q ι : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype ι] [DecidableEq ι] {P : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι}
    (hP_idem : P * P = P) (hP_adj : LinearMap.adjoint P = P) :
    (Module.finrank ℂ (LinearMap.range P) : ℂ) = ∑ x : ι → Q, opMat P x x := by
  set K := Module.finrank ℂ (LinearMap.range P)
  let ob := stdOrthonormalBasis ℂ (LinearMap.range P)
  let b : Fin K → QuditSpace Q ι := fun r ↦ (ob r : QuditSpace Q ι)
  have hb_fix : ∀ r : Fin K, P (b r) = b r := by
    intro r
    obtain ⟨ξ, hξ⟩ := (ob r).2
    calc P (b r) = P (P ξ) := by rw [hξ]
      _ = (P * P) ξ := rfl
      _ = P ξ := by rw [hP_idem]
      _ = b r := hξ
  have hP_expand : ∀ ψ : QuditSpace Q ι, P ψ = ∑ r : Fin K, ⟪b r, ψ⟫_ℂ • b r := by
    intro ψ
    have hrepr := ob.sum_repr ⟨P ψ, LinearMap.mem_range_self P ψ⟩
    have hcoe := congrArg (Submodule.subtype (LinearMap.range P)) hrepr
    rw [map_sum] at hcoe
    refine hcoe.symm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [map_smul, OrthonormalBasis.repr_apply_apply]
    congr 1
    calc ⟪ob r, (⟨P ψ, LinearMap.mem_range_self P ψ⟩ : LinearMap.range P)⟫_ℂ
        = ⟪b r, P ψ⟫_ℂ := rfl
      _ = ⟪LinearMap.adjoint P (b r), ψ⟫_ℂ := (LinearMap.adjoint_inner_left P ψ (b r)).symm
      _ = ⟪b r, ψ⟫_ℂ := by rw [hP_adj, hb_fix r]
  have hop : ∀ x : ι → Q, opMat P x x = ∑ r : Fin K, (b r).ofLp x * star ((b r).ofLp x) := by
    intro x
    rw [opMat_def, hP_expand (quditKet x), inner_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_smul_right, inner_quditKet_right, inner_quditKet_left, mul_comm]
  simp_rw [hop]
  rw [Finset.sum_comm]
  have hunit : ∀ r : Fin K, (∑ x : ι → Q, (b r).ofLp x * star ((b r).ofLp x)) = 1 := by
    intro r
    have hnorm : ⟪b r, b r⟫_ℂ = 1 := by
      have h := orthonormal_iff_ite.mp ob.orthonormal r r
      simpa only [↓reduceIte, Submodule.coe_inner] using h
    rw [PiLp.inner_apply] at hnorm
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hnorm
    exact (RCLike.inner_apply ((b r).ofLp x) ((b r).ofLp x)).symm
  simp_rw [hunit]
  simp [K]

section PrimeSubfieldBasis

variable {F : Type*} [Field F] [Finite F]

/-- Canonical bijection `Fin (ringChar F) ≃ (⊥ : Subfield F)` sending `t ↦ (t.1 : ⊥)`. -/
noncomputable def finCharEquivBot : Fin (ringChar F) ≃ (⊥ : Subfield F) := by
  set p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hchar : CharP F p := ringChar.charP F
  let _ := Fintype.ofFinite (⊥ : Subfield F)
  have hinj : Function.Injective (fun t : Fin p ↦ ((t.1 : ℕ) : (⊥ : Subfield F))) := by
    intro t₁ t₂ heq
    have hF : ((t₁.1 : ℕ) : F) = ((t₂.1 : ℕ) : F) := congrArg Subtype.val heq
    wlog hle : t₁.1 ≤ t₂.1 generalizing t₁ t₂
    · exact (this heq.symm hF.symm (by omega)).symm
    have hsub : ((t₂.1 - t₁.1 : ℕ) : F) = 0 := by
      rw [Nat.cast_sub hle, hF, sub_self]
    have hdvd : p ∣ t₂.1 - t₁.1 := (CharP.cast_eq_zero_iff F p _).mp hsub
    have hlt : t₂.1 - t₁.1 < p := by omega
    have h0 : t₂.1 - t₁.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact Fin.ext (by omega)
  have hcard : Fintype.card (Fin p) = Fintype.card (⊥ : Subfield F) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Subfield.card_bot F p]
  exact Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)

/-- Coercion of `finCharEquivBot t` to `ℕ`-cast in `F`. -/
@[simp]
theorem coe_finCharEquivBot (t : Fin (ringChar F)) :
    (((finCharEquivBot t : (⊥ : Subfield F)) : F)) = (t.1 : F) :=
  rfl

end PrimeSubfieldBasis

section IsotropicPrimeCoordinates

variable {F ι : Type*} [Field F] [Finite F] [Finite ι]

/-- Chosen `(⊥ : Subfield F)`-basis of an isotropic `F`-subspace `S ≤ (ι → F) × (ι → F)`. -/
noncomputable def isotropicPrimeBasis (S : Submodule F ((ι → F) × (ι → F))) :
    Module.Basis
      (Fin (Module.finrank (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F))))
      (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F)) :=
  Module.finBasis (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F))

/-- Coordinate bijection `(Fin m → Fin (ringChar F)) ≃ S` over the prime subfield. -/
noncomputable def isotropicTupleEquiv (S : Submodule F ((ι → F) × (ι → F))) :
    (Fin (Module.finrank (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F))) →
      Fin (ringChar F)) ≃ S.restrictScalars (⊥ : Subfield F) :=
  (Equiv.arrowCongr (Equiv.refl _) finCharEquivBot).trans (isotropicPrimeBasis S).equivFun.symm

/-- Value of `isotropicTupleEquiv S a` as a `ℕ`-linear combination of `isotropicPrimeBasis S`. -/
theorem coe_isotropicTupleEquiv_apply (S : Submodule F ((ι → F) × (ι → F)))
    (a : Fin (Module.finrank (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F))) →
      Fin (ringChar F)) :
    (isotropicTupleEquiv S a).1 =
      ∑ r, (a r).1 • (isotropicPrimeBasis S r).1 := by
  have hsum : isotropicTupleEquiv S a =
      ∑ r, finCharEquivBot (a r) • isotropicPrimeBasis S r :=
    (isotropicPrimeBasis S).equivFun_symm_apply fun r ↦ finCharEquivBot (a r)
  have hcoe := congrArg (S.restrictScalars (⊥ : Subfield F)).subtype hsum
  rw [map_sum] at hcoe
  refine hcoe.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
  change (((finCharEquivBot (a r) : (⊥ : Subfield F)) : F)) • (isotropicPrimeBasis S r).1 =
    (a r).1 • (isotropicPrimeBasis S r).1
  rw [coe_finCharEquivBot, Nat.cast_smul_eq_nsmul]

end IsotropicPrimeCoordinates

/-- `ℕ`-linearity of `symplecticForm` in its first argument over finite sums. -/
theorem symplecticForm_sum_nsmul_left {R J : Type*} [CommRing R] [Fintype J] {m : ℕ}
    (v : Fin m → (J → R) × (J → R)) (a : Fin m → ℕ) (w : (J → R) × (J → R)) :
    symplecticForm (∑ r : Fin m, a r • v r) w = ∑ r : Fin m, a r • symplecticForm (v r) w := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, symplecticForm_add_left,
      ih (fun r ↦ v r.succ) (fun r ↦ a r.succ)]
    congr 1
    have hnsmul : ∀ t : ℕ, symplecticForm (t • v 0) w = t • symplecticForm (v 0) w := fun t ↦ by
      induction t with
      | zero => simp
      | succ t iht => rw [succ_nsmul, symplecticForm_add_left, iht, succ_nsmul]
    exact hnsmul (a 0)

section StabilizerProjectorAndCode

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

/-- An ordered product `(List.ofFn fun r : Fin m ↦ stabilizerGen (v r) ^ a r).prod` equals a
nonzero scalar times `weylOp (∑ r, a r • v r)`, with scalar `1` at `a = 0`. -/
theorem listProd_stabilizerGen_pow_eq_smul_weylOp {m : ℕ} (v : Fin m → (ι → F) × (ι → F))
    (a : Fin m → ℕ) :
    ∃ μ : ℂ, μ ≠ 0 ∧ ((∀ r, a r = 0) → μ = 1) ∧
      (List.ofFn fun r ↦ stabilizerGen (v r) ^ a r).prod =
        μ • weylOp (∑ r : Fin m, a r • v r) := by
  induction m with
  | zero =>
    exact ⟨1, one_ne_zero, fun _ ↦ rfl, by simp [weylOp_zero]⟩
  | succ m ih =>
    obtain ⟨μ', hμ'_ne, hμ'_zero, hprod'⟩ := ih (fun r ↦ v r.succ) (fun r ↦ a r.succ)
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, hprod']
    rw [stabilizerGen_def, smul_pow, weylOp_pow, smul_smul, smul_mul_assoc, mul_smul_comm,
      weylOp_mul, smul_smul, smul_smul, mul_assoc]
    let c0 := weylPhase (v 0) ^ a 0 *
      AddChar.FiniteField.stdAddChar F (((a 0).choose 2 : F) * ((v 0).2 ⬝ᵥ (v 0).1))
    let c1 := AddChar.FiniteField.stdAddChar F
      ((∑ r : Fin m, a r.succ • v r.succ).2 ⬝ᵥ (a 0 • v 0).1)
    refine ⟨c0 * (μ' * c1), ?_, ?_, rfl⟩
    · exact mul_ne_zero
        (mul_ne_zero (pow_ne_zero _ (weylPhase_ne_zero _))
          (AddChar.FiniteField.stdAddChar_apply_ne_zero F _))
        (mul_ne_zero hμ'_ne (AddChar.FiniteField.stdAddChar_apply_ne_zero F _))
    · intro hall
      have h0 := hall 0
      have hsucc := hμ'_zero fun r ↦ hall r.succ
      simp [c0, c1, h0, hsucc]

/-- **Stabilizer projector** `P_S` of an isotropic `F`-subspace `S ≤ (ι → F) × (ι → F)`. -/
noncomputable def stabilizerProj (S : Submodule F ((ι → F) × (ι → F))) :
    QuditSpace F ι →ₗ[ℂ] QuditSpace F ι :=
  (List.ofFn fun r ↦ projOne (ringChar F) (stabilizerGen ((isotropicPrimeBasis S r).1))).prod

/-- **Symplectic stabilizer quantum code** `stabilizerCode S ≤ QuditSpace F ι` defined as the range
of `stabilizerProj S`. -/
noncomputable def stabilizerCode (S : Submodule F ((ι → F) × (ι → F))) :
    Submodule ℂ (QuditSpace F ι) :=
  LinearMap.range (stabilizerProj S)

/-- Self-adjointness, idempotence, and generator absorption for `stabilizerProj S` on an
isotropic subspace `S ≤ symplecticDual S`. -/
theorem stabilizerProj_isSelfAdjoint_and_absorbs
    {S : Submodule F ((ι → F) × (ι → F))} (hS : S ≤ symplecticDual S) :
    stabilizerProj S * stabilizerProj S = stabilizerProj S ∧
      LinearMap.adjoint (stabilizerProj S) = stabilizerProj S ∧
      ∀ r : Fin (Module.finrank (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F))),
        stabilizerGen (isotropicPrimeBasis S r).1 * stabilizerProj S = stabilizerProj S ∧
          stabilizerProj S * stabilizerGen (isotropicPrimeBasis S r).1 = stabilizerProj S := by
  have hp_prime : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  let b := isotropicPrimeBasis S
  have hcomm_gen : ∀ r₁ r₂, Commute (stabilizerGen (b r₁).1) (stabilizerGen (b r₂).1) :=
    fun r₁ r₂ ↦ commute_stabilizerGen_of_symplecticForm_eq_zero (hS (b r₂).2 (b r₁).1 (b r₁).2)
  exact listProd_projOne_properties hp_prime.one_le
    (fun r ↦ stabilizerGen (b r).1)
    (fun r ↦ stabilizerGen_pow_ringChar (b r).1)
    (fun r ↦ adjoint_mul_stabilizerGen (b r).1)
    hcomm_gen

/-- Expansion of `stabilizerProj S` as the normalized sum over prime-field exponent tuples. -/
theorem stabilizerProj_eq_smul_sum (S : Submodule F ((ι → F) × (ι → F))) :
    stabilizerProj S =
      ((ringChar F : ℂ) ^
          Module.finrank (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F)))⁻¹ •
        ∑ a : Fin (Module.finrank (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F))) →
            Fin (ringChar F),
          (List.ofFn fun r ↦ stabilizerGen (isotropicPrimeBasis S r).1 ^ (a r).1).prod :=
  listProd_projOne_eq_smul_sum (CharP.char_is_prime F (ringChar F)).one_le _

/-- **Dimension formula for `stabilizerCode S`**: for any isotropic `F`-subspace
`S ≤ symplecticDual S`, `Nat.card S * dim_ℂ(stabilizerCode S) = |F|^|ι|`. -/
theorem card_mul_finrank_stabilizerCode
    {S : Submodule F ((ι → F) × (ι → F))} (hS : S ≤ symplecticDual S) :
    Nat.card S * Module.finrank ℂ (stabilizerCode S) =
      Fintype.card F ^ Fintype.card ι := by
  have hp_prime : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have _ : NeZero (ringChar F) := ⟨hp_prime.ne_zero⟩
  obtain ⟨hP_idem, hP_adj, _⟩ := stabilizerProj_isSelfAdjoint_and_absorbs hS
  have hcard_S : Nat.card S =
      (ringChar F) ^ Module.finrank (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F)) := by
    calc Nat.card S = Nat.card (S.restrictScalars (⊥ : Subfield F)) := rfl
      _ = Nat.card _ := Nat.card_congr (isotropicTupleEquiv S).symm
      _ = Fintype.card _ := Nat.card_eq_fintype_card
      _ = _ := by simp
  have hdim_c := finrank_range_eq_sum_diag_of_isProj hP_idem hP_adj
  change (Module.finrank ℂ (stabilizerCode S) : ℂ) = _ at hdim_c
  rw [stabilizerProj_eq_smul_sum S] at hdim_c
  have hdiag_sum : (∑ x : ι → F, opMat (((ringChar F : ℂ) ^
          Module.finrank (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F)))⁻¹ •
        ∑ a : Fin (Module.finrank (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F))) →
            Fin (ringChar F),
          (List.ofFn fun r ↦
            stabilizerGen (isotropicPrimeBasis S r).1 ^ (a r).1).prod) x x) =
      ((ringChar F : ℂ) ^
          Module.finrank (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F)))⁻¹ *
        (Fintype.card F : ℂ) ^ Fintype.card ι := by
    have hlin : ∀ x : ι → F, opMat (((ringChar F : ℂ) ^
            Module.finrank (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F)))⁻¹ •
          ∑ a : Fin (Module.finrank (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F))) →
              Fin (ringChar F),
            (List.ofFn fun r ↦
              stabilizerGen (isotropicPrimeBasis S r).1 ^ (a r).1).prod) x x =
        ((ringChar F : ℂ) ^
            Module.finrank (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F)))⁻¹ *
          ∑ a : Fin (Module.finrank (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F))) →
              Fin (ringChar F),
            opMat ((List.ofFn fun r ↦
              stabilizerGen (isotropicPrimeBasis S r).1 ^ (a r).1).prod) x x :=
      fun x ↦ by
        simp only [opMat_smul, opMat_sum]
    simp_rw [hlin, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    let a₀ : Fin (Module.finrank (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F))) →
        Fin (ringChar F) := fun _ ↦ ⟨0, hp_prime.pos⟩
    rw [Finset.sum_eq_single_of_mem a₀ (Finset.mem_univ a₀)]
    · have ha₀ : (List.ofFn fun r ↦
          stabilizerGen (isotropicPrimeBasis S r).1 ^ (a₀ r).1).prod = weylOp 0 := by
        obtain ⟨μ, _, hμ1, heq⟩ := listProd_stabilizerGen_pow_eq_smul_weylOp
          (fun r ↦ (isotropicPrimeBasis S r).1) (fun r ↦ (a₀ r).1)
        rw [heq, hμ1 (fun _ ↦ rfl), one_smul]
        simp [a₀]
      rw [ha₀, sum_diag_opMat_weylOp]
      simp
    · intro a _ hne
      obtain ⟨μ, _, _, hμ_eq⟩ := listProd_stabilizerGen_pow_eq_smul_weylOp
        (fun r ↦ (isotropicPrimeBasis S r).1) (fun r ↦ (a r).1)
      have hlin2 : (∑ x : ι → F, opMat ((List.ofFn fun r ↦
            stabilizerGen (isotropicPrimeBasis S r).1 ^ (a r).1).prod) x x) =
          μ * ∑ x : ι → F,
            opMat (weylOp (∑ r, (a r).1 • (isotropicPrimeBasis S r).1)) x x := by
        rw [hμ_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ opMat_smul _ _ _ _
      have hw_ne0 : (∑ r, (a r).1 • (isotropicPrimeBasis S r).1) ≠ 0 := by
        rw [← coe_isotropicTupleEquiv_apply S a]
        intro h0
        apply hne
        refine (isotropicTupleEquiv S).injective (Subtype.ext ?_)
        rw [h0, coe_isotropicTupleEquiv_apply S a₀]
        simp [a₀]
      rw [hlin2, sum_diag_opMat_weylOp]
      simp only [hw_ne0, ↓reduceIte, mul_zero]
  rw [hdiag_sum] at hdim_c
  have hpm_nz : ((ringChar F : ℂ) ^
      Module.finrank (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F))) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
  have hmul_c : ((ringChar F : ℂ) ^
        Module.finrank (⊥ : Subfield F) (S.restrictScalars (⊥ : Subfield F))) *
      (Module.finrank ℂ (stabilizerCode S) : ℂ) =
      (Fintype.card F : ℂ) ^ Fintype.card ι := by
    rw [hdim_c, mul_inv_cancel_left₀ hpm_nz]
  rw [hcard_S]
  exact_mod_cast hmul_c

/-- Every `w ∈ S` acts by a nonzero scalar on `stabilizerCode S`. -/
theorem weylOp_inner_of_mem_stabilizer
    {S : Submodule F ((ι → F) × (ι → F))} (hS : S ≤ symplecticDual S)
    {w : (ι → F) × (ι → F)} (hwS : w ∈ S) :
    ∃ c : ℂ, ∀ ψ ∈ stabilizerCode S, ∀ φ ∈ stabilizerCode S,
      ⟪ψ, weylOp w φ⟫_ℂ = c * ⟪ψ, φ⟫_ℂ := by
  obtain ⟨_, _, hP_abs⟩ := stabilizerProj_isSelfAdjoint_and_absorbs hS
  let a := (isotropicTupleEquiv S).symm ⟨w, hwS⟩
  have hwa : ∑ r, (a r).1 • (isotropicPrimeBasis S r).1 = w := by
    rw [← coe_isotropicTupleEquiv_apply S a, Equiv.apply_symm_apply]
  obtain ⟨μ, hμ_ne, _, hprod_a⟩ := listProd_stabilizerGen_pow_eq_smul_weylOp
    (fun r ↦ (isotropicPrimeBasis S r).1) (fun r ↦ (a r).1)
  rw [hwa] at hprod_a
  have hpow_abs : ∀ r (k : ℕ),
      stabilizerGen (isotropicPrimeBasis S r).1 ^ k * stabilizerProj S = stabilizerProj S := by
    intro r k
    induction k with
    | zero => simp
    | succ k ihk => rw [pow_succ, mul_assoc, (hP_abs r).1, ihk]
  have hprod_fix : (List.ofFn fun r ↦
      stabilizerGen (isotropicPrimeBasis S r).1 ^ (a r).1).prod *
      stabilizerProj S = stabilizerProj S := by
    have hlist : ∀ L : List (QuditSpace F ι →ₗ[ℂ] QuditSpace F ι),
        (∀ op ∈ L, op * stabilizerProj S = stabilizerProj S) →
          L.prod * stabilizerProj S = stabilizerProj S := by
      intro L hL
      induction L with
      | nil => simp
      | cons op L ih =>
        rw [List.prod_cons, mul_assoc, ih fun x hx ↦ hL x (List.mem_cons_of_mem op hx),
          hL op List.mem_cons_self]
    refine hlist _ fun op hop ↦ ?_
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hop
    exact hpow_abs r (a r).1
  refine ⟨μ⁻¹, fun ψ _ φ hφ ↦ ?_⟩
  obtain ⟨ξ, rfl⟩ := hφ
  have hweyl_act : weylOp w (stabilizerProj S ξ) = μ⁻¹ • stabilizerProj S ξ := by
    calc weylOp w (stabilizerProj S ξ)
        = (μ⁻¹ • (μ • weylOp w)) (stabilizerProj S ξ) := by
            rw [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
      _ = μ⁻¹ • ((List.ofFn fun r ↦
            stabilizerGen (isotropicPrimeBasis S r).1 ^ (a r).1).prod *
            stabilizerProj S) ξ := by
            rw [← hprod_a]; rfl
      _ = μ⁻¹ • stabilizerProj S ξ := by rw [hprod_fix]
  rw [hweyl_act, inner_smul_right]

/-- Every `w ∉ symplecticDual S` has vanishing matrix elements `⟪ψ, weylOp w φ⟫_ℂ = 0` on
`stabilizerCode S`. -/
theorem weylOp_inner_eq_zero_of_not_mem_symplecticDual
    {S : Submodule F ((ι → F) × (ι → F))} (hS : S ≤ symplecticDual S)
    {w : (ι → F) × (ι → F)} (hw_dual : w ∉ symplecticDual S) :
    ∀ ψ ∈ stabilizerCode S, ∀ φ ∈ stabilizerCode S,
      ⟪ψ, weylOp w φ⟫_ℂ = 0 := by
  obtain ⟨_, hP_adj, hP_abs⟩ := stabilizerProj_isSelfAdjoint_and_absorbs hS
  have hex_r₀ : ∃ r₀,
      AddChar.FiniteField.stdAddChar F (symplecticForm (isotropicPrimeBasis S r₀).1 w) ≠ 1 := by
    by_contra hall_one
    push Not at hall_one
    apply hw_dual
    rw [mem_symplecticDual]
    intro s hs
    by_contra hs_ne
    obtain ⟨lam, hlam_ne⟩ : ∃ lam : F,
        AddChar.FiniteField.stdAddChar F (lam * symplecticForm s w) ≠ 1 := by
      by_contra htriv
      push Not at htriv
      have h1 : (AddChar.FiniteField.stdAddChar F).mulShift (symplecticForm s w) = 1 := by
        ext c
        simpa only [AddChar.mulShift_apply, one_apply, mul_comm] using htriv c
      exact hs_ne
        (by_contra fun hnz ↦ (AddChar.FiniteField.isPrimitive_stdAddChar F hnz) h1)
    let a' := (isotropicTupleEquiv S).symm ⟨lam • s, S.smul_mem lam hs⟩
    have hs'_sum : lam • s = ∑ r, (a' r).1 • (isotropicPrimeBasis S r).1 := by
      have h := (coe_isotropicTupleEquiv_apply S a').symm
      exact ((Equiv.apply_symm_apply (isotropicTupleEquiv S)
        ⟨lam • s, S.smul_mem lam hs⟩) ▸ h).symm
    have hform_sum : symplecticForm (lam • s) w =
        ∑ r, (a' r).1 • symplecticForm (isotropicPrimeBasis S r).1 w := by
      rw [hs'_sum]
      exact symplecticForm_sum_nsmul_left (fun r ↦ (isotropicPrimeBasis S r).1)
        (fun r ↦ (a' r).1) w
    have hchar1 : AddChar.FiniteField.stdAddChar F (symplecticForm (lam • s) w) = 1 := by
      rw [hform_sum]
      have hprod_char : ∀ T_set,
          AddChar.FiniteField.stdAddChar F
            (∑ r ∈ T_set, (a' r).1 • symplecticForm (isotropicPrimeBasis S r).1 w) = 1 :=
        fun T_set ↦ by
          induction T_set using Finset.induction_on with
          | empty => simp
          | @insert r T_set hr ihT =>
            rw [Finset.sum_insert hr, AddChar.map_add_eq_mul, ihT, mul_one,
              AddChar.map_nsmul_eq_pow, hall_one r, one_pow]
      exact hprod_char Finset.univ
    rw [symplecticForm_smul_left] at hchar1
    exact hlam_ne hchar1
  obtain ⟨r₀, hr₀⟩ := hex_r₀
  have hP_right : stabilizerProj S * stabilizerGen (isotropicPrimeBasis S r₀).1 =
      stabilizerProj S := (hP_abs r₀).2
  have hP_right_adj : LinearMap.adjoint (stabilizerGen (isotropicPrimeBasis S r₀).1) *
      stabilizerProj S = stabilizerProj S := by
    have hadj := congrArg LinearMap.adjoint hP_right
    change LinearMap.adjoint
      ((stabilizerProj S).comp (stabilizerGen (isotropicPrimeBasis S r₀).1)) =
      LinearMap.adjoint (stabilizerProj S) at hadj
    rw [LinearMap.adjoint_comp, hP_adj] at hadj
    exact hadj
  set Q_op := stabilizerProj S * (weylOp w * stabilizerProj S)
  have hQ_eig : Q_op =
      AddChar.FiniteField.stdAddChar F (symplecticForm (isotropicPrimeBasis S r₀).1 w) • Q_op := by
    calc Q_op
        = (stabilizerProj S * stabilizerGen (isotropicPrimeBasis S r₀).1) *
            (weylOp w * (LinearMap.adjoint (stabilizerGen (isotropicPrimeBasis S r₀).1) *
              stabilizerProj S)) := by
            rw [hP_right, hP_right_adj]
      _ = stabilizerProj S *
            ((stabilizerGen (isotropicPrimeBasis S r₀).1 *
              (weylOp w * LinearMap.adjoint (stabilizerGen (isotropicPrimeBasis S r₀).1))) *
              stabilizerProj S) := by noncomm_ring
      _ = AddChar.FiniteField.stdAddChar F
            (symplecticForm (isotropicPrimeBasis S r₀).1 w) • Q_op := by
            rw [stabilizerGen_conj, smul_mul_assoc, mul_smul_comm]
  have hQ_zero : Q_op = 0 := by
    have hsub : ((1 : ℂ) -
        AddChar.FiniteField.stdAddChar F (symplecticForm (isotropicPrimeBasis S r₀).1 w)) •
        Q_op = 0 := by
      rw [sub_smul, one_smul, ← hQ_eig, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hr₀.symm)
  intro ψ hψ φ hφ
  obtain ⟨ξ₁, rfl⟩ := hψ
  obtain ⟨ξ₂, rfl⟩ := hφ
  calc ⟪stabilizerProj S ξ₁, weylOp w (stabilizerProj S ξ₂)⟫_ℂ
      = ⟪ξ₁, LinearMap.adjoint (stabilizerProj S) (weylOp w (stabilizerProj S ξ₂))⟫_ℂ :=
          (LinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪ξ₁, Q_op ξ₂⟫_ℂ := by rw [hP_adj]; rfl
    _ = 0 := by rw [hQ_zero, LinearMap.zero_apply, inner_zero_right]

/-- Every `w ∉ symplecticDual S` has vanishing matrix elements `⟪ψ, weylOp w φ⟫_ℂ = 0` on
`stabilizerCode S`. -/
theorem weylOp_inner_of_not_mem_symplecticDual
    {S : Submodule F ((ι → F) × (ι → F))} (hS : S ≤ symplecticDual S)
    {w : (ι → F) × (ι → F)} (hw_dual : w ∉ symplecticDual S) :
    ∃ c : ℂ, ∀ ψ ∈ stabilizerCode S, ∀ φ ∈ stabilizerCode S,
      ⟪ψ, weylOp w φ⟫_ℂ = c * ⟪ψ, φ⟫_ℂ :=
  ⟨0, fun ψ hψ φ hφ ↦ by
    rw [zero_mul]
    exact weylOp_inner_eq_zero_of_not_mem_symplecticDual hS hw_dual ψ hψ φ hφ⟩

/-- **Knill–Laflamme error detection of `stabilizerCode S`**: if `S ≤ symplecticDual S` and every
`w ∈ symplecticDual S \ S` has `symplecticWeight w ≥ d` (`d ≥ 1`), then `stabilizerCode S`
detects `d - 1` quantum errors. -/
theorem detectsQuantumErrors_stabilizerCode
    {S : Submodule F ((ι → F) × (ι → F))} (hS : S ≤ symplecticDual S)
    {d : ℕ} (hd1 : 1 ≤ d)
    (hdist : ∀ w ∈ symplecticDual S, w ∉ S → d ≤ symplecticWeight w) :
    DetectsQuantumErrors (stabilizerCode S) (d - 1) := by
  intro T hT E hE
  have hweyl_kl : ∀ w : (ι → F) × (ι → F), symplecticSupp w ⊆ T →
      ∃ c : ℂ, ∀ ψ ∈ stabilizerCode S, ∀ φ ∈ stabilizerCode S,
        ⟪ψ, weylOp w φ⟫_ℂ = c * ⟪ψ, φ⟫_ℂ := by
    intro w hwT
    by_cases hw_dual : w ∈ symplecticDual S
    · have hwt : symplecticWeight w < d := by
        have hle := Finset.card_le_card hwT
        change symplecticWeight w ≤ T.card at hle
        omega
      have hwS : w ∈ S := by
        by_contra hnotS
        exact Nat.not_le_of_lt hwt (hdist w hw_dual hnotS)
      exact weylOp_inner_of_mem_stabilizer hS hwS
    · exact weylOp_inner_of_not_mem_symplecticDual hS hw_dual
  obtain ⟨M, rfl⟩ := eq_sum_localKetBra_of_isSupportedOn hE
  have hkb_kl : ∀ u v : T → F,
      ∃ c : ℂ, ∀ ψ ∈ stabilizerCode S, ∀ φ ∈ stabilizerCode S,
        ⟪ψ, localKetBra T u v φ⟫_ℂ = c * ⟪ψ, φ⟫_ℂ := by
    intro u v
    obtain ⟨hexp, hsupp⟩ := localKetBra_eq_sum_weylOp T u v
    rw [hexp]
    choose cw hcw using fun z : T → F ↦ hweyl_kl _ (hsupp z)
    refine ⟨((Fintype.card F : ℂ) ^ T.card)⁻¹ *
        ∑ z : T → F, AddChar.FiniteField.stdAddChar F (-(∑ i : T, z i * u i)) * cw z,
      fun ψ hψ φ hφ ↦ ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hcw z ψ hψ φ hφ]
    ring
  choose c_uv hc_uv using hkb_kl
  refine ⟨∑ u : T → F, ∑ v : T → F, M u v * c_uv u v, fun ψ hψ φ hφ ↦ ?_⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hc_uv u v ψ hψ φ hφ, mul_assoc]

/-- **Pure Knill–Laflamme error detection of `stabilizerCode S`**: if `S ≤ symplecticDual S` and
every nonzero `w ∈ symplecticDual S` has `symplecticWeight w ≥ d` (`d ≥ 1`), then
`stabilizerCode S` purely detects `d - 1` quantum errors. -/
theorem detectsQuantumErrorsPure_stabilizerCode
    {S : Submodule F ((ι → F) × (ι → F))} (hS : S ≤ symplecticDual S)
    {d : ℕ} (hd1 : 1 ≤ d)
    (hdist : ∀ w ∈ symplecticDual S, w ≠ 0 → d ≤ symplecticWeight w) :
    DetectsQuantumErrorsPure (stabilizerCode S) (d - 1) := by
  intro T hT E hE ψ hψ φ hφ
  have hweyl_pure : ∀ w : (ι → F) × (ι → F), symplecticSupp w ⊆ T →
      ⟪ψ, weylOp w φ⟫_ℂ =
        (((Fintype.card F : ℂ) ^ Fintype.card ι)⁻¹ *
          ∑ x : ι → F, opMat (weylOp w) x x) * ⟪ψ, φ⟫_ℂ := by
    intro w hwT
    rw [sum_diag_opMat_weylOp]
    by_cases hw0 : w = 0
    · subst hw0
      have hq_nz : ((Fintype.card F : ℂ) ^ Fintype.card ι) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      simp only [↓reduceIte, weylOp_zero]
      rw [inv_mul_cancel₀ hq_nz, one_mul]
      rfl
    · have hwt : symplecticWeight w < d := by
        have hle := Finset.card_le_card hwT
        change symplecticWeight w ≤ T.card at hle
        omega
      have hw_not_dual : w ∉ symplecticDual S := fun hw_dual ↦
        Nat.not_le_of_lt hwt (hdist w hw_dual hw0)
      simp only [hw0, ↓reduceIte, mul_zero, zero_mul]
      exact weylOp_inner_eq_zero_of_not_mem_symplecticDual hS hw_not_dual ψ hψ φ hφ
  have hkb_pure : ∀ u v : T → F,
      ⟪ψ, localKetBra T u v φ⟫_ℂ =
        (((Fintype.card F : ℂ) ^ Fintype.card ι)⁻¹ *
          ∑ x : ι → F, opMat (localKetBra T u v) x x) * ⟪ψ, φ⟫_ℂ := by
    intro u v
    obtain ⟨hexp, hsupp⟩ := localKetBra_eq_sum_weylOp T u v
    rw [hexp]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum,
      opMat_smul, opMat_sum]
    have htr : (∑ x : ι → F, ((Fintype.card F : ℂ) ^ T.card)⁻¹ *
          ∑ z : T → F, AddChar.FiniteField.stdAddChar F (-(∑ i : T, z i * u i)) *
            opMat (weylOp (extZeroOn T (fun i ↦ v i - u i), extZeroOn T z)) x x) =
        ((Fintype.card F : ℂ) ^ T.card)⁻¹ *
          ∑ z : T → F, AddChar.FiniteField.stdAddChar F (-(∑ i : T, z i * u i)) *
            ∑ x : ι → F,
              opMat (weylOp (extZeroOn T (fun i ↦ v i - u i), extZeroOn T z)) x x := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
    rw [htr]
    simp_rw [hweyl_pure _ (hsupp _)]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  obtain ⟨M, rfl⟩ := eq_sum_localKetBra_of_isSupportedOn hE
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
    opMat_sum, opMat_smul]
  have htr : (∑ x : ι → F, ∑ u : T → F, ∑ v : T → F, M u v * opMat (localKetBra T u v) x x) =
      ∑ u : T → F, ∑ v : T → F, M u v * ∑ x : ι → F, opMat (localKetBra T u v) x x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
  rw [htr]
  simp_rw [hkb_pure]
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
    Finset.sum_congr rfl fun x _ ↦ by ring

end StabilizerProjectorAndCode

section AshikhminKnillAndAlphabetTransport

/-- Unitary Hilbert-space isomorphism `QuditSpace Q₁ ι ≃ₗᵢ[ℂ] QuditSpace Q₂ ι` induced by an
alphabet bijection `e : Q₁ ≃ Q₂`. -/
noncomputable def quditAlphabetEquiv {Q₁ Q₂ ι : Type*} [Fintype Q₁] [Fintype Q₂] [Fintype ι]
    [DecidableEq ι] (e : Q₁ ≃ Q₂) :
    QuditSpace Q₁ ι ≃ₗᵢ[ℂ] QuditSpace Q₂ ι where
  toFun ψ := WithLp.toLp 2 fun y ↦ ψ.ofLp fun i ↦ e.symm (y i)
  map_add' ψ φ := by ext y; rfl
  map_smul' c ψ := by ext y; rfl
  invFun φ := WithLp.toLp 2 fun x ↦ φ.ofLp fun i ↦ e (x i)
  left_inv ψ := by
    ext x
    change ψ.ofLp (fun i ↦ e.symm (e (x i))) = ψ.ofLp x
    simp
  right_inv φ := by
    ext y
    change φ.ofLp (fun i ↦ e (e.symm (y i))) = φ.ofLp y
    simp
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun y : ι → Q₂ ↦ ψ.ofLp fun i ↦ e.symm (y i) :
          QuditSpace Q₂ ι)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let ePi : (ι → Q₂) ≃ (ι → Q₁) := Equiv.arrowCongr (Equiv.refl ι) e.symm
      exact Equiv.sum_comp ePi fun x ↦ ‖ψ.ofLp x‖ ^ 2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate action of `quditAlphabetEquiv e`. -/
@[simp]
theorem quditAlphabetEquiv_apply_ofLp {Q₁ Q₂ ι : Type*} [Fintype Q₁] [Fintype Q₂] [Fintype ι]
    [DecidableEq ι] (e : Q₁ ≃ Q₂) (ψ : QuditSpace Q₁ ι) (y : ι → Q₂) :
    (quditAlphabetEquiv e ψ).ofLp y = ψ.ofLp fun i ↦ e.symm (y i) :=
  rfl

/-- Transport of a quantum code subspace along `quditAlphabetEquiv e` preserves `IsQuantumCode`. -/
theorem IsQuantumCode.map_quditAlphabetEquiv {Q₁ Q₂ ι : Type*} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] [Fintype ι] [DecidableEq ι] (e : Q₁ ≃ Q₂)
    {C : Submodule ℂ (QuditSpace Q₁ ι)} {K d : ℕ} (hC : IsQuantumCode C K d) :
    IsQuantumCode (C.map (quditAlphabetEquiv (ι := ι) e).toLinearEquiv.toLinearMap) K d := by
  rcases hC with ⟨hK1, hd1, hdim, hdet, hdn, hpure⟩
  let U := quditAlphabetEquiv (ι := ι) e
  let pull : (QuditSpace Q₂ ι →ₗ[ℂ] QuditSpace Q₂ ι) → (QuditSpace Q₁ ι →ₗ[ℂ] QuditSpace Q₁ ι) :=
    fun E₂ ↦ U.symm.toLinearEquiv.toLinearMap.comp (E₂.comp U.toLinearEquiv.toLinearMap)
  have hU_ket : ∀ x : ι → Q₁, U (quditKet x) = quditKet (fun i ↦ e (x i)) := by
    intro x
    ext y
    rw [quditAlphabetEquiv_apply_ofLp, quditKet_apply, quditKet_apply]
    have hiff : (fun i ↦ e.symm (y i)) = x ↔ y = fun i ↦ e (x i) :=
      ⟨fun h ↦ funext fun i ↦ by rw [← congrFun h i, e.apply_symm_apply],
       fun h ↦ funext fun i ↦ by rw [congrFun h i, e.symm_apply_apply]⟩
    by_cases h : y = fun i ↦ e (x i)
    · simp only [h, Equiv.symm_apply_apply, ↓reduceIte]
    · have h' : (fun i ↦ e.symm (y i)) ≠ x := fun hx ↦ h (hiff.mp hx)
      simp only [h', h, ↓reduceIte]
  have hmat : ∀ (E₂ : QuditSpace Q₂ ι →ₗ[ℂ] QuditSpace Q₂ ι) (x y : ι → Q₁),
      opMat (pull E₂) x y = opMat E₂ (fun i ↦ e (x i)) (fun i ↦ e (y i)) := by
    intro E₂ x y
    rw [opMat_def, opMat_def]
    dsimp only [pull]
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    change ⟪quditKet x, U.symm (E₂ (U (quditKet y)))⟫_ℂ = _
    rw [← U.inner_map_map (quditKet x), U.apply_symm_apply, hU_ket x, hU_ket y]
  have hsupp : ∀ (S : Finset ι) (E₂ : QuditSpace Q₂ ι →ₗ[ℂ] QuditSpace Q₂ ι),
      IsSupportedOn S E₂ → IsSupportedOn S (pull E₂) := by
    intro S E₂ ⟨M₂, hM₂⟩
    refine ⟨fun u v ↦ M₂ (fun i ↦ e (u i)) (fun i ↦ e (v i)), fun x y ↦ ?_⟩
    rw [hmat E₂ x y, hM₂]
    have hout_iff : (∀ i ∉ S, e (x i) = e (y i)) ↔ ∀ i ∉ S, x i = y i :=
      forall_congr' fun _ ↦ imp_congr_right fun _ ↦ e.apply_eq_iff_eq
    by_cases hout : ∀ i ∉ S, x i = y i
    · have hout' : ∀ i ∉ S, e (x i) = e (y i) := hout_iff.mpr hout
      simp only [eq_true hout, eq_true hout', ↓reduceIte]
    · have hout' : ¬ ∀ i ∉ S, e (x i) = e (y i) := fun h ↦ hout (hout_iff.mp h)
      simp only [eq_false hout, eq_false hout', ↓reduceIte]
  have hinner : ∀ (E₂ : QuditSpace Q₂ ι →ₗ[ℂ] QuditSpace Q₂ ι) (ψ₁ ψ₂ : QuditSpace Q₁ ι),
      ⟪U ψ₁, E₂ (U ψ₂)⟫_ℂ = ⟪ψ₁, pull E₂ ψ₂⟫_ℂ := by
    intro E₂ ψ₁ ψ₂
    dsimp only [pull]
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    change ⟪U ψ₁, E₂ (U ψ₂)⟫_ℂ = ⟪ψ₁, U.symm (E₂ (U ψ₂))⟫_ℂ
    rw [← U.inner_map_map ψ₁, U.apply_symm_apply]
  have htrace : ∀ E₂ : QuditSpace Q₂ ι →ₗ[ℂ] QuditSpace Q₂ ι,
      (∑ x : ι → Q₁, opMat (pull E₂) x x) = ∑ y : ι → Q₂, opMat E₂ y y := by
    intro E₂
    let ePi : (ι → Q₁) ≃ (ι → Q₂) := Equiv.arrowCongr (Equiv.refl ι) e
    rw [← Equiv.sum_comp ePi fun y ↦ opMat E₂ y y]
    exact Finset.sum_congr rfl fun x _ ↦ hmat E₂ x x
  refine ⟨hK1, hd1, ?_, ?_, hdn, ?_⟩
  · rw [← (U.toLinearEquiv.submoduleMap C).finrank_eq]; exact hdim
  · intro S hS E₂ hE₂
    obtain ⟨c, hc⟩ := hdet S hS (pull E₂) (hsupp S E₂ hE₂)
    refine ⟨c, ?_⟩
    rintro _ ⟨ψ₁, hψ₁, rfl⟩ _ ⟨ψ₂, hψ₂, rfl⟩
    change ⟪U ψ₁, E₂ (U ψ₂)⟫_ℂ = c * ⟪U ψ₁, U ψ₂⟫_ℂ
    rw [hinner E₂ ψ₁ ψ₂, U.inner_map_map ψ₁ ψ₂]
    exact hc ψ₁ hψ₁ ψ₂ hψ₂
  · intro hK S hS E₂ hE₂
    rintro _ ⟨ψ₁, hψ₁, rfl⟩ _ ⟨ψ₂, hψ₂, rfl⟩
    change ⟪U ψ₁, E₂ (U ψ₂)⟫_ℂ =
      (((Fintype.card Q₂ : ℂ) ^ Fintype.card ι)⁻¹ * ∑ y : ι → Q₂, opMat E₂ y y) *
        ⟪U ψ₁, U ψ₂⟫_ℂ
    rw [hinner E₂ ψ₁ ψ₂, U.inner_map_map ψ₁ ψ₂, ← Fintype.card_congr e, ← htrace E₂]
    exact hpure hK S hS (pull E₂) (hsupp S E₂ hE₂) ψ₁ hψ₁ ψ₂ hψ₂

/-- Transport along `quditAlphabetEquiv e` preserves `IsQuantumCodeQary`. -/
theorem IsQuantumCodeQary.map_quditAlphabetEquiv {Q₁ Q₂ ι : Type*} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] [Fintype ι] [DecidableEq ι] (e : Q₁ ≃ Q₂)
    {C : Submodule ℂ (QuditSpace Q₁ ι)} {k d : ℕ} (hC : IsQuantumCodeQary C k d) :
    IsQuantumCodeQary (C.map (quditAlphabetEquiv (ι := ι) e).toLinearEquiv.toLinearMap) k d := by
  rw [isQuantumCodeQary_def] at hC ⊢
  rw [← Fintype.card_congr e]
  exact IsQuantumCode.map_quditAlphabetEquiv e hC

/-- Transport along `quditAlphabetEquiv e` preserves `IsQuantumMDS`. -/
theorem IsQuantumMDS.map_quditAlphabetEquiv {Q₁ Q₂ ι : Type*} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] [Fintype ι] [DecidableEq ι] (e : Q₁ ≃ Q₂)
    {C : Submodule ℂ (QuditSpace Q₁ ι)} {k d : ℕ} (hC : IsQuantumMDS C k d) :
    IsQuantumMDS (C.map (quditAlphabetEquiv (ι := ι) e).toLinearEquiv.toLinearMap) k d :=
  ⟨hC.1.map_quditAlphabetEquiv e, hC.2.1, hC.2.2⟩

/-- **Hermitian stabilizer quantum code** `hermitianStabilizerCode σ C` on `QuditSpace F ι`
attached to a `σ`-Hermitian self-orthogonal `E`-linear code `C ≤ ι → E`. -/
noncomputable def hermitianStabilizerCode {E ι : Type*} [Field E] [Fintype E]
    [Fintype ι] [DecidableEq ι] (σ : E ≃+* E)
    [hσ : FiniteField.IsQuadraticInvolution (σ : E →+* E)]
    [Fintype ((σ : E →+* E).eqLocusField (RingHom.id E))]
    [DecidableEq ((σ : E →+* E).eqLocusField (RingHom.id E))]
    (C : Submodule E (ι → E)) :
    Submodule ℂ (QuditSpace ((σ : E →+* E).eqLocusField (RingHom.id E)) ι) :=
  let hβ := Classical.choose_spec (exists_normal_basis_quadraticInvolution σ)
  stabilizerCode (symplecticCodePullback hσ.involutive hβ.1 hβ.2.1 C)

/-- **Ashikhmin–Knill Hermitian stabilizer theorem**: if `C ≤ ι → E` is `σ`-Hermitian
self-orthogonal (`C ≤ σ.galoisDual C`) of `E`-dimension `k = Module.finrank E C`, `1 ≤ d ≤ n + 1`,
every `w ∈ σ.galoisDual C \ C` has `hammingNorm w ≥ d`, and in the self-dual case `2k = n` every
nonzero `w ∈ σ.galoisDual C` has `hammingNorm w ≥ d`, then `hermitianStabilizerCode σ C` is an
`[[n, n - 2k, d]]_q` quantum code over the fixed subfield `F` (`|F| = q`). -/
theorem ashikhmin_knill_hermitian_stabilizer {E ι : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Fintype ι] [DecidableEq ι] (σ : E ≃+* E)
    [hσ : FiniteField.IsQuadraticInvolution (σ : E →+* E)]
    [Fintype ((σ : E →+* E).eqLocusField (RingHom.id E))]
    [DecidableEq ((σ : E →+* E).eqLocusField (RingHom.id E))]
    {C : Submodule E (ι → E)} (hC : C ≤ σ.galoisDual C) {d : ℕ} (hd1 : 1 ≤ d)
    (hdn : d ≤ Fintype.card ι + 1)
    (hdist : ∀ w ∈ σ.galoisDual C, w ∉ C → d ≤ hammingNorm w)
    (hpure : 2 * Module.finrank E C = Fintype.card ι →
      ∀ w ∈ σ.galoisDual C, w ≠ 0 → d ≤ hammingNorm w) :
    IsQuantumCodeQary (hermitianStabilizerCode σ C)
      (Fintype.card ι - 2 * Module.finrank E C) d := by
  let F := (σ : E →+* E).eqLocusField (RingHom.id E)
  set q := Fintype.card F
  set n := Fintype.card ι
  set k := Module.finrank E C
  have h2k_le : 2 * k ≤ n := TauCeti.two_mul_finrank_le_card_of_le_galoisDual hC
  have hinv : Function.Involutive σ := hσ.involutive
  have hβ := Classical.choose_spec (exists_normal_basis_quadraticInvolution σ)
  have hS_iso : symplecticCodePullback hinv hβ.1 hβ.2.1 C ≤
      symplecticDual (symplecticCodePullback hinv hβ.1 hβ.2.1 C) :=
    symplecticCodePullback_le_symplecticDual hinv hβ.1 hβ.2.1 hC
  have hcard_dim := card_mul_finrank_stabilizerCode hS_iso
  let eSC : symplecticCodePullback hinv hβ.1 hβ.2.1 C ≃ C :=
    { toFun := fun s ↦ ⟨normalWordEquiv ι hinv hβ.1 hβ.2.1 s.1, s.2⟩
      invFun := fun c ↦ ⟨(normalWordEquiv ι hinv hβ.1 hβ.2.1).symm c.1, by
        rw [mem_symplecticCodePullback, LinearEquiv.apply_symm_apply]; exact c.2⟩
      left_inv := fun s ↦ Subtype.ext (LinearEquiv.symm_apply_apply _ s.1)
      right_inv := fun c ↦ Subtype.ext (LinearEquiv.apply_symm_apply _ c.1) }
  have hcard_S : Nat.card (symplecticCodePullback hinv hβ.1 hβ.2.1 C) = q ^ (2 * k) := by
    have hcard_C : Nat.card C = (Fintype.card E) ^ k := by
      rw [← Nat.card_eq_fintype_card (α := E)]
      exact Module.natCard_eq_pow_finrank
    have hcard_E : Fintype.card E = q ^ 2 := by
      rw [← Nat.card_eq_fintype_card,
        FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := (σ : E →+* E)),
        Nat.card_eq_fintype_card]
    rw [Nat.card_congr eSC, hcard_C, hcard_E, ← pow_mul]
  have hq_pos : 0 < q := Fintype.card_pos
  have hdim_eq : Module.finrank ℂ (hermitianStabilizerCode σ C) = q ^ (n - 2 * k) := by
    change Module.finrank ℂ (stabilizerCode (symplecticCodePullback hinv hβ.1 hβ.2.1 C)) =
      q ^ (n - 2 * k)
    rw [hcard_S] at hcard_dim
    have hrhs : q ^ n = q ^ (2 * k) * q ^ (n - 2 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [hrhs] at hcard_dim
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hq_pos _) hcard_dim
  refine ⟨Nat.one_le_pow _ q hq_pos, hd1, hdim_eq, ?_, hdn, ?_⟩
  · refine detectsQuantumErrors_stabilizerCode hS_iso hd1 fun w hw_dual hw_notS ↦ ?_
    rw [symplecticDual_symplecticCodePullback, mem_symplecticCodePullback] at hw_dual
    rw [mem_symplecticCodePullback] at hw_notS
    rw [← hammingNorm_normalWordEquiv hinv hβ.1 hβ.2.1 w]
    exact hdist _ hw_dual hw_notS
  · intro hK1
    change q ^ (n - 2 * k) = 1 at hK1
    have hq_gt1 : 1 < q := Fintype.one_lt_card
    have h2k_eq : 2 * k = n := by
      have hsub0 : n - 2 * k = 0 := by
        by_contra hne
        have hgt : 1 < q ^ (n - 2 * k) := lt_of_lt_of_le hq_gt1 (Nat.le_self_pow hne q)
        omega
      omega
    refine detectsQuantumErrorsPure_stabilizerCode hS_iso hd1 fun w hw_dual hw_ne0 ↦ ?_
    rw [symplecticDual_symplecticCodePullback, mem_symplecticCodePullback] at hw_dual
    rw [← hammingNorm_normalWordEquiv hinv hβ.1 hβ.2.1 w]
    refine hpure h2k_eq _ hw_dual ?_
    intro h0
    exact hw_ne0 ((normalWordEquiv ι hinv hβ.1 hβ.2.1).injective (by rw [h0, map_zero]))

/-- **Ashikhmin–Knill Quantum MDS Theorem**: if `C ≤ ι → E` is `σ`-Hermitian self-orthogonal and
either `C = ⊥` or `TauCeti.IsMDS C`, then `hermitianStabilizerCode σ C` is an
`[[n, n - 2k, k + 1]]_q` quantum MDS code (`k = Module.finrank E C`). -/
theorem ashikhmin_knill_quantumMDS {E ι : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Fintype ι] [DecidableEq ι] (σ : E ≃+* E)
    [hσ : FiniteField.IsQuadraticInvolution (σ : E →+* E)]
    [Fintype ((σ : E →+* E).eqLocusField (RingHom.id E))]
    [DecidableEq ((σ : E →+* E).eqLocusField (RingHom.id E))]
    {C : Submodule E (ι → E)} (hC : C ≤ σ.galoisDual C) (hmds : C = ⊥ ∨ TauCeti.IsMDS C) :
    IsQuantumMDS (hermitianStabilizerCode σ C)
      (Fintype.card ι - 2 * Module.finrank E C) (Module.finrank E C + 1) := by
  set n := Fintype.card ι
  set k := Module.finrank E C
  have h2k_le : 2 * k ≤ n := TauCeti.two_mul_finrank_le_card_of_le_galoisDual hC
  have hdist_all : ∀ w ∈ σ.galoisDual C, w ≠ 0 → k + 1 ≤ hammingNorm w := by
    intro w hw_dual hw_ne0
    rcases hmds with rfl | hC_mds
    · dsimp only [k]
      rw [finrank_bot, zero_add]
      have hex : ∃ i : ι, w i ≠ 0 := by
        by_contra hall; push Not at hall; exact hw_ne0 (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    · obtain ⟨hC_ne_bot, _⟩ := (TauCeti.isMDS_def C).mp hC_mds
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne_bot
      have hk_pos : 0 < k := Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨v, hv_mem⟩, fun h ↦ hv_ne (congrArg Subtype.val h)⟩
      have hC_ne_top : C ≠ ⊤ := by
        intro htop
        have hdim_top : k = n := by
          dsimp only [k, n]
          rw [htop, finrank_top, Module.finrank_pi]
        omega
      have hdual_mds : TauCeti.IsMDS (σ.galoisDual C) :=
        (TauCeti.isMDS_galoisDual_iff hσ.involutive hC_ne_bot hC_ne_top).mpr hC_mds
      have hdim_dual : Module.finrank E (σ.galoisDual C) = n - k := by
        have hsum := RingEquiv.finrank_add_finrank_galoisDual σ C
        omega
      have hdmin : Set.hammingMinDist (σ.galoisDual C : Set (ι → E)) = k + 1 := by
        have heq := ((TauCeti.isMDS_def (σ.galoisDual C)).mp hdual_mds).2
        rw [hdim_dual] at heq
        omega
      have hle := Set.hammingMinDist_le_hammingNorm (σ.galoisDual C).zero_mem hw_dual hw_ne0
      omega
  refine ⟨ashikhmin_knill_hermitian_stabilizer σ hC (Nat.succ_pos k) (by omega)
      (fun w hw_dual hw_notC ↦ hdist_all w hw_dual fun h0 ↦ hw_notC (h0 ▸ C.zero_mem))
      (fun _ ↦ hdist_all),
    by omega, by omega⟩

/-- **Alphabet-polymorphic Ashikhmin–Knill Quantum MDS Theorem**: for any finite alphabet `Q` of
cardinality `Fintype.card Q = Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E))` (`q`), any
`σ`-Hermitian self-orthogonal `E`-linear code `C ≤ ι → E` (`C = ⊥ ∨ IsMDS C`) produces an
`[[n, n - 2k, k + 1]]_q` quantum MDS code in `QuditSpace Q ι`. -/
theorem exists_quantumMDS_of_hermitian_self_orthogonal {E Q ι : Type*} [Field E] [Finite E]
    [DecidableEq E] [Fintype Q] [DecidableEq Q] [Fintype ι] [DecidableEq ι] (σ : E ≃+* E)
    [FiniteField.IsQuadraticInvolution (σ : E →+* E)]
    (hq : Fintype.card Q = Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)))
    {C : Submodule E (ι → E)} (hC : C ≤ σ.galoisDual C) (hmds : C = ⊥ ∨ TauCeti.IsMDS C) :
    ∃ Q_code : Submodule ℂ (QuditSpace Q ι),
      IsQuantumMDS Q_code (Fintype.card ι - 2 * Module.finrank E C) (Module.finrank E C + 1) := by
  classical
  let _ := Fintype.ofFinite E
  let F := (σ : E →+* E).eqLocusField (RingHom.id E)
  let _ := Fintype.ofFinite F
  have hcard : Fintype.card F = Fintype.card Q := by
    rw [hq, Nat.card_eq_fintype_card]
  let eFQ : F ≃ Q := Fintype.equivOfCardEq hcard
  have hbase := ashikhmin_knill_quantumMDS σ hC hmds
  refine ⟨(hermitianStabilizerCode σ C).map
      (quditAlphabetEquiv (ι := ι) eFQ).toLinearEquiv.toLinearMap, ?_⟩
  exact hbase.map_quditAlphabetEquiv eFQ

/-- **Alphabet-polymorphic Ashikhmin–Knill Stabilizer Theorem**: for any finite alphabet `Q` of
cardinality `q`, any `σ`-Hermitian self-orthogonal `C ≤ ι → E` with `1 ≤ d ≤ n + 1`,
dual-complement weight `≥ d`, and dual nonzero weight `≥ d` in the self-dual case `2k = n`
produces an `[[n, n - 2k, d]]_q` quantum code in `QuditSpace Q ι`. -/
theorem exists_quantumCodeQary_of_hermitian_self_orthogonal {E Q ι : Type*} [Field E] [Finite E]
    [DecidableEq E] [Fintype Q] [DecidableEq Q] [Fintype ι] [DecidableEq ι] (σ : E ≃+* E)
    [FiniteField.IsQuadraticInvolution (σ : E →+* E)]
    (hq : Fintype.card Q = Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)))
    {C : Submodule E (ι → E)} (hC : C ≤ σ.galoisDual C) {d : ℕ} (hd1 : 1 ≤ d)
    (hdn : d ≤ Fintype.card ι + 1)
    (hdist : ∀ w ∈ σ.galoisDual C, w ∉ C → d ≤ hammingNorm w)
    (hpure : 2 * Module.finrank E C = Fintype.card ι →
      ∀ w ∈ σ.galoisDual C, w ≠ 0 → d ≤ hammingNorm w) :
    ∃ Q_code : Submodule ℂ (QuditSpace Q ι),
      IsQuantumCodeQary Q_code (Fintype.card ι - 2 * Module.finrank E C) d := by
  classical
  let _ := Fintype.ofFinite E
  let F := (σ : E →+* E).eqLocusField (RingHom.id E)
  let _ := Fintype.ofFinite F
  have hcard : Fintype.card F = Fintype.card Q := by
    rw [hq, Nat.card_eq_fintype_card]
  let eFQ : F ≃ Q := Fintype.equivOfCardEq hcard
  have hbase := ashikhmin_knill_hermitian_stabilizer σ hC hd1 hdn hdist hpure
  refine ⟨(hermitianStabilizerCode σ C).map
      (quditAlphabetEquiv (ι := ι) eFQ).toLinearEquiv.toLinearMap, ?_⟩
  exact hbase.map_quditAlphabetEquiv eFQ

end AshikhminKnillAndAlphabetTransport

end QuantumInformation
