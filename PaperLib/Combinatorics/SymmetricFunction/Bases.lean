module

public import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
public import TauCeti.RepresentationTheory.Symmetric.Stable.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Omega

import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Partition-Indexed Bases and the Hall Inner Product on Symmetric Functions

This module develops the classical partition-indexed symmetric functions, their basis structures in
each homogeneous degree of `TauCeti.SymmetricFunction R`, and dual-basis pairings for the stable
Hall inner product.

## Main declarations

- `TauCeti.symmetricHomogeneousSnocZeroEquiv`, `TauCeti.stableSymmetricProjSemiringEquiv`
- `TauCeti.stableMsymm`, `TauCeti.stableEsymmPart`, `TauCeti.stableHsymmPart`,
  `TauCeti.stablePsumPartBases`
- `TauCeti.stableMsymmBasis`, `TauCeti.stableEsymmBasis`, `TauCeti.stableHsymmBasis`,
  `TauCeti.stablePsumBasis`
- `TauCeti.stableHallInner_stableHsymmPart_stableMsymm`,
  `TauCeti.stableHallInner_stablePsumPart_stableSchur`
-/

public section

namespace TauCeti

open MvPolynomial DirectSum Finset

/-! ### Stability of monomial symmetric polynomials and semiring projections -/

section MonomialStability

variable {R : Type*} [CommSemiring R]

private theorem coeff_aeval_snoc_zero (d : ℕ) (p : MvPolynomial (Fin (d + 1)) R) (u : Fin d →₀ ℕ) :
    (aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) p).coeff u =
      p.coeff (Finsupp.mapDomain Fin.castSucc u) := by
  induction p using MvPolynomial.induction_on' with
  | monomial v r =>
    have hmap (w : Fin d →₀ ℕ) (i : Fin (d + 1)) :
        Finsupp.mapDomain Fin.castSucc w i = Fin.lastCases 0 (fun j ↦ w j) i :=
      Fin.lastCases
        (by rw [Fin.lastCases_last, Finsupp.mapDomain_of_notMem_range]
            rintro ⟨j, hj⟩; exact (Fin.castSucc_lt_last j).ne hj)
        (fun j ↦ by rw [Fin.lastCases_castSucc,
          Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective d)]) i
    by_cases hv : v (Fin.last d) = 0
    · have hv_eq : v = Finsupp.mapDomain Fin.castSucc
          (v.comapDomain Fin.castSucc (Fin.castSucc_injective d).injOn) := by
        ext i; rw [hmap]
        induction i using Fin.lastCases with
        | last => rw [Fin.lastCases_last, hv]
        | cast j => rw [Fin.lastCases_castSucc]; rfl
      rw [hv_eq, ← rename_monomial, aeval_rename,
        show Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0 ∘ Fin.castSucc = X from
          funext fun j ↦ Fin.snoc_castSucc _ _ j,
        aeval_X_left_apply, coeff_rename_mapDomain _ (Fin.castSucc_injective d)]
    · rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finset.prod_eq_zero (Finset.mem_univ (Fin.last d)) (by rw [Fin.snoc_last, zero_pow hv]),
        mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_monomial, eq_comm,
        ite_eq_right_iff]
      intro heq
      simpa [hmap, hv] using DFunLike.congr_fun heq (Fin.last d)
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hp, hq]

/-- Specializing $x_d \mapsto 0$ sends $m_\mu(x_0, \dots, x_d)$ to $m_\mu(x_0, \dots, x_{d-1})$. -/
theorem aeval_snoc_zero_msymm (d : ℕ) {n : ℕ} (μ : n.Partition) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (msymm (Fin (d + 1)) R μ) =
      msymm (Fin d) R μ := by
  let emb : Fin d ↪ Fin (d + 1) := ⟨Fin.castSucc, Fin.castSucc_injective d⟩
  ext u; rw [coeff_aeval_snoc_zero]
  have hdeg : (Finsupp.mapDomain Fin.castSucc u).degree = u.degree := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_castSucc,
      Finsupp.mapDomain_of_notMem_range _ _
        (by rintro ⟨j, hj⟩; exact (Fin.castSucc_lt_last j).ne hj), add_zero]
    exact Finset.sum_congr rfl fun j _ ↦
      Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective d) u j
  by_cases hu : u.degree = n
  · have hu' : (Finsupp.mapDomain Fin.castSucc u).degree = n := hdeg.trans hu
    rw [coeff_msymm R μ hu', coeff_msymm R μ hu]
    refine congrArg (fun ν ↦ if ν = μ then (1 : R) else 0) (Nat.Partition.ext ?_)
    change (weightPartition (Finsupp.mapDomain emb u) hu').parts = (weightPartition u hu).parts
    rw [weightPartition_parts, weightPartition_parts, Finsupp.support_mapDomain_embedding emb u,
      Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun j _ ↦
      Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective d) u j
  · rw [coeff_msymm_eq_zero_of_degree_ne R μ (hdeg.symm ▸ hu),
      coeff_msymm_eq_zero_of_degree_ne R μ hu]

/-- Specializing $x_d \mapsto 0$ preserves symmetric homogeneous polynomials of degree $n$. -/
theorem aeval_snoc_zero_mem_symmetricHomogeneousSubmodule {n d : ℕ}
    {p : MvPolynomial (Fin (d + 1)) R} (hp : p ∈ symmetricHomogeneousSubmodule (Fin (d + 1)) R n) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) p ∈
      symmetricHomogeneousSubmodule (Fin d) R n := by
  have hspan : p ∈ Submodule.span R
      (Set.range fun ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin (d + 1))} ↦
        (msymm (Fin (d + 1)) R ν.1 : MvPolynomial (Fin (d + 1)) R)) := by
    have hmap := Submodule.mem_map_of_mem
      (f := (symmetricHomogeneousSubmodule (Fin (d + 1)) R n).subtype)
      ((msymmBasis (Fin (d + 1)) R n).mem_span ⟨p, hp⟩)
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    simpa only [Function.comp_def, Submodule.subtype_apply, coe_msymmBasis] using hmap
  refine Submodule.span_induction (fun _ h ↦ ?_) (zero_mem _)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hspan
  obtain ⟨ν, rfl⟩ := h
  exact (aeval_snoc_zero_msymm (R := R) d ν.1).symm ▸ msymm_mem_symmetricHomogeneousSubmodule ν.1

variable (R) in
/-- The $R$-linear zero-specialization map $\rho_d^n : \Lambda_{R,d+1}^n \to \Lambda_{R,d}^n$. -/
noncomputable def symmetricHomogeneousSnocZero (n d : ℕ) :
    symmetricHomogeneousSubmodule (Fin (d + 1)) R n →ₗ[R]
      symmetricHomogeneousSubmodule (Fin d) R n :=
  LinearMap.codRestrict (symmetricHomogeneousSubmodule (Fin d) R n)
    ((aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)).toLinearMap.comp
      (symmetricHomogeneousSubmodule (Fin (d + 1)) R n).subtype)
    fun p ↦ aeval_snoc_zero_mem_symmetricHomogeneousSubmodule p.2

variable (R) in
/-- Definitional expansion of `TauCeti.symmetricHomogeneousSnocZero`. -/
theorem symmetricHomogeneousSnocZero_def (n d : ℕ) :
    symmetricHomogeneousSnocZero R n d =
      LinearMap.codRestrict (symmetricHomogeneousSubmodule (Fin d) R n)
        ((aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)).toLinearMap.comp
          (symmetricHomogeneousSubmodule (Fin (d + 1)) R n).subtype)
        fun p ↦ aeval_snoc_zero_mem_symmetricHomogeneousSubmodule p.2 := (rfl)

@[simp, grind =] theorem coe_symmetricHomogeneousSnocZero_apply (n d : ℕ)
    (p : symmetricHomogeneousSubmodule (Fin (d + 1)) R n) :
    (symmetricHomogeneousSnocZero R n d p : MvPolynomial (Fin d) R) =
      aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
        (p : MvPolynomial (Fin (d + 1)) R) := (rfl)

/-- Whenever $n \le d$, $\rho_d^n : \Lambda_{R,d+1}^n \to \Lambda_{R,d}^n$ is bijective. -/
theorem aeval_snoc_zero_symmetricHomogeneous_bijective {n d : ℕ} (hn : n ≤ d) :
    Function.Bijective (symmetricHomogeneousSnocZero R n d) := by
  let b₁ := (msymmBasis (Fin (d + 1)) R n).reindex
    (partitionEquivSchurIndex (Fin (d + 1)) n (by simpa using hn.trans d.le_succ)).symm
  let b₀ := (msymmBasis (Fin d) R n).reindex
    (partitionEquivSchurIndex (Fin d) n (by simpa using hn)).symm
  suffices symmetricHomogeneousSnocZero R n d = (b₁.equiv b₀ (.refl _)).toLinearMap by
    exact this ▸ (b₁.equiv b₀ (.refl _)).bijective
  refine b₁.ext fun μ ↦ Subtype.ext ?_
  change (symmetricHomogeneousSnocZero R n d (b₁ μ) : MvPolynomial (Fin d) R) =
    b₁.equiv b₀ (.refl _) (b₁ μ)
  rw [b₁.equiv_apply, Equiv.refl_apply, coe_symmetricHomogeneousSnocZero_apply]
  simp only [b₁, b₀, Module.Basis.reindex_apply, Equiv.symm_symm, coe_msymmBasis,
    partitionEquivSchurIndex_apply, aeval_snoc_zero_msymm]

variable (R) in
/-- For $n \le d$, the linear equivalence $\rho_d^n : \Lambda_{R,d+1}^n \simeq \Lambda_{R,d}^n$. -/
noncomputable def symmetricHomogeneousSnocZeroEquiv {n d : ℕ} (hn : n ≤ d) :
    symmetricHomogeneousSubmodule (Fin (d + 1)) R n ≃ₗ[R]
      symmetricHomogeneousSubmodule (Fin d) R n :=
  LinearEquiv.ofBijective (symmetricHomogeneousSnocZero R n d)
    (aeval_snoc_zero_symmetricHomogeneous_bijective hn)

@[simp, grind =] theorem symmetricHomogeneousSnocZeroEquiv_apply {n d : ℕ} (hn : n ≤ d)
    (p : symmetricHomogeneousSubmodule (Fin (d + 1)) R n) :
    symmetricHomogeneousSnocZeroEquiv R hn p = symmetricHomogeneousSnocZero R n d p := (rfl)

/-- For $n \le d$, `stableSymmetricProj R n d` is injective over any commutative semiring. -/
theorem stableSymmetricProj_injective_of_le {n d : ℕ} (hn : n ≤ d) :
    Function.Injective (stableSymmetricProj R n d) := by
  refine fun f g hfg ↦ stableSymmetricSubmodule_ext fun e ↦ ?_
  rcases le_total e d with hed | hde
  · clear hn
    induction d, hed using Nat.le_induction with
    | base => exact hfg
    | succ k _ ih =>
      exact ih (Subtype.ext (by rw [← aeval_snoc_zero_stableSymmetricProj k f,
        ← aeval_snoc_zero_stableSymmetricProj k g, hfg]))
  · induction e, hde using Nat.le_induction with
    | base => exact hfg
    | succ k hdk ih =>
      refine (aeval_snoc_zero_symmetricHomogeneous_bijective (R := R) (hn.trans hdk)).1
        (Subtype.ext ?_)
      rw [coe_symmetricHomogeneousSnocZero_apply, coe_symmetricHomogeneousSnocZero_apply,
        aeval_snoc_zero_stableSymmetricProj, aeval_snoc_zero_stableSymmetricProj, ih]

/-- Over any commutative semiring $R$, $\pi_d^n : \Lambda_R^n \to \Lambda_{R,d}^n$ is surjective. -/
theorem stableSymmetricProj_surjective_semiring (n d : ℕ) :
    Function.Surjective (stableSymmetricProj R n d) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (msymmBasis (Fin d) R n).span_eq, Submodule.span_le]
  rintro _ ⟨μ, rfl⟩
  refine ⟨⟨fun e ↦ ⟨msymm (Fin e) R μ.1, msymm_mem_symmetricHomogeneousSubmodule μ.1⟩,
    mem_stableSymmetricSubmodule.mpr fun e ↦ aeval_snoc_zero_msymm e μ.1⟩, Subtype.ext ?_⟩
  rw [stableSymmetricProj_mk, coe_msymmBasis]

/-- For $n \le d$, $\pi_d^n : \Lambda_R^n \to \Lambda_{R,d}^n$ is bijective. -/
theorem stableSymmetricProj_bijective_of_le {n d : ℕ} (hn : n ≤ d) :
    Function.Bijective (stableSymmetricProj R n d) :=
  ⟨stableSymmetricProj_injective_of_le hn, stableSymmetricProj_surjective_semiring n d⟩

variable (R) in
/-- For $n \le d$, the linear equivalence $\pi_d^n : \Lambda_R^n \simeq \Lambda_{R,d}^n$. -/
noncomputable def stableSymmetricProjSemiringEquiv {n d : ℕ} (hn : n ≤ d) :
    stableSymmetricSubmodule R n ≃ₗ[R] symmetricHomogeneousSubmodule (Fin d) R n :=
  LinearEquiv.ofBijective (stableSymmetricProj R n d) (stableSymmetricProj_bijective_of_le hn)

@[simp, grind =] theorem stableSymmetricProjSemiringEquiv_apply {n d : ℕ} (hn : n ≤ d)
    (f : stableSymmetricSubmodule R n) :
    stableSymmetricProjSemiringEquiv R hn f = stableSymmetricProj R n d f := (rfl)

end MonomialStability

/-! ### Stable monomial and multiplicative partition families -/

section StablePartitionFamilies

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- For $\mu \vdash n$ and finite $\sigma$, $e_\mu$ is symmetric and homogeneous of degree $n$. -/
theorem esymmPart_mem_symmetricHomogeneousSubmodule {σ : Type*} [Fintype σ] (μ : n.Partition) :
    esymmPart σ R μ ∈ symmetricHomogeneousSubmodule σ R n := by
  rw [esymmPart]
  simpa only [μ.parts_sum] using prod_map_mem_symmetricHomogeneousSubmodule (esymm σ R)
    (fun k ↦ mem_symmetricHomogeneousSubmodule.mpr ⟨esymm_isSymmetric σ R k, isHomogeneous_esymm k⟩)
    μ.parts

private theorem aeval_snoc_zero_esymm (d k : ℕ) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (esymm (Fin (d + 1)) R k) =
      esymm (Fin d) R k := by
  rw [← schurPoly_ones, ← schurPoly_ones, aeval_snoc_zero_schurPoly]

/-- Zero-specialization stability of elementary symmetric polynomial products $e_\mu$. -/
theorem aeval_snoc_zero_esymmPart (d : ℕ) (μ : n.Partition) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (esymmPart (Fin (d + 1)) R μ) =
      esymmPart (Fin d) R μ := by
  rw [esymmPart, esymmPart, map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun k _ ↦ aeval_snoc_zero_esymm d k)

/-- Zero-specialization stability of complete homogeneous symmetric polynomial products $h_\mu$. -/
theorem aeval_snoc_zero_hsymmPart (d : ℕ) (μ : n.Partition) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (hsymmPart (Fin (d + 1)) R μ) =
      hsymmPart (Fin d) R μ := by
  rw [hsymmPart, hsymmPart, map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun k _ ↦ aeval_snoc_zero_hsymm d k)

/-- Zero-specialization stability of power-sum symmetric polynomial products $p_\mu$. -/
theorem aeval_snoc_zero_psumPart (d : ℕ) (μ : n.Partition) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (psumPart (Fin (d + 1)) R μ) =
      psumPart (Fin d) R μ := by
  rw [psumPart, psumPart, map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod
    (Multiset.map_congr rfl fun k hk ↦ aeval_snoc_zero_psum d (μ.parts_pos hk).ne')

variable (R)

/-- The **monomial symmetric function** $m_\mu \in \Lambda_R^n$ of $\mu \vdash n$. -/
noncomputable def stableMsymm (μ : n.Partition) : stableSymmetricSubmodule R n :=
  ⟨fun d ↦ ⟨msymm (Fin d) R μ, msymm_mem_symmetricHomogeneousSubmodule μ⟩,
    mem_stableSymmetricSubmodule.mpr fun d ↦ aeval_snoc_zero_msymm d μ⟩

/-- Definitional expansion of `TauCeti.stableMsymm`. -/
theorem stableMsymm_def (μ : n.Partition) :
    stableMsymm R μ = ⟨fun d ↦ ⟨msymm (Fin d) R μ, msymm_mem_symmetricHomogeneousSubmodule μ⟩,
      mem_stableSymmetricSubmodule.mpr fun d ↦ aeval_snoc_zero_msymm d μ⟩ := (rfl)

/-- The **elementary symmetric function product** $e_\mu \in \Lambda_R^n$ of $\mu \vdash n$. -/
noncomputable def stableEsymmPart (μ : n.Partition) : stableSymmetricSubmodule R n :=
  ⟨fun d ↦ ⟨esymmPart (Fin d) R μ, esymmPart_mem_symmetricHomogeneousSubmodule μ⟩,
    mem_stableSymmetricSubmodule.mpr fun d ↦ aeval_snoc_zero_esymmPart d μ⟩

/-- Definitional expansion of `TauCeti.stableEsymmPart`. -/
theorem stableEsymmPart_def (μ : n.Partition) : stableEsymmPart R μ =
    ⟨fun d ↦ ⟨esymmPart (Fin d) R μ, esymmPart_mem_symmetricHomogeneousSubmodule μ⟩,
      mem_stableSymmetricSubmodule.mpr fun d ↦ aeval_snoc_zero_esymmPart d μ⟩ := (rfl)

/-- The **complete homogeneous symmetric function product** $h_\mu \in \Lambda_R^n$. -/
noncomputable def stableHsymmPart (μ : n.Partition) : stableSymmetricSubmodule R n :=
  ⟨fun d ↦ ⟨hsymmPart (Fin d) R μ, hsymmPart_mem_symmetricHomogeneousSubmodule μ⟩,
    mem_stableSymmetricSubmodule.mpr fun d ↦ aeval_snoc_zero_hsymmPart d μ⟩

/-- Definitional expansion of `TauCeti.stableHsymmPart`. -/
theorem stableHsymmPart_def (μ : n.Partition) : stableHsymmPart R μ =
    ⟨fun d ↦ ⟨hsymmPart (Fin d) R μ, hsymmPart_mem_symmetricHomogeneousSubmodule μ⟩,
      mem_stableSymmetricSubmodule.mpr fun d ↦ aeval_snoc_zero_hsymmPart d μ⟩ := (rfl)

/-- The **power-sum symmetric function product** $p_\mu \in \Lambda_R^n$ of $\mu \vdash n$. -/
noncomputable abbrev stablePsumPartBases (μ : n.Partition) : stableSymmetricSubmodule R n :=
  stablePsumPart R μ

/-- Definitional expansion of `TauCeti.stablePsumPartBases`. -/
theorem stablePsumPart_def (μ : n.Partition) : stablePsumPartBases R μ =
    ⟨fun d ↦ ⟨psumPart (Fin d) R μ, psumPart_mem_symmetricHomogeneousSubmodule R μ⟩,
      mem_stableSymmetricSubmodule.mpr fun d ↦ aeval_snoc_zero_psumPart d μ⟩ :=
  stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    rw [coe_stableSymmetricProj_stablePsumPart, stableSymmetricProj_mk]

variable {R}

@[simp, grind =] theorem coe_stableSymmetricProj_stableMsymm (d : ℕ) (μ : n.Partition) :
    (stableSymmetricProj R n d (stableMsymm R μ) : MvPolynomial (Fin d) R) = msymm (Fin d) R μ := by
  rw [stableMsymm_def, stableSymmetricProj_mk]

@[simp, grind =] theorem coe_stableSymmetricProj_stableEsymmPart (d : ℕ) (μ : n.Partition) :
    (stableSymmetricProj R n d (stableEsymmPart R μ) : MvPolynomial (Fin d) R) =
      esymmPart (Fin d) R μ := by
  rw [stableEsymmPart_def, stableSymmetricProj_mk]

@[simp, grind =] theorem coe_stableSymmetricProj_stableHsymmPart (d : ℕ) (μ : n.Partition) :
    (stableSymmetricProj R n d (stableHsymmPart R μ) : MvPolynomial (Fin d) R) =
      hsymmPart (Fin d) R μ := by
  rw [stableHsymmPart_def, stableSymmetricProj_mk]

@[grind =] theorem coe_stableSymmetricProj_stablePsumPart_bases (d : ℕ) (μ : n.Partition) :
    (stableSymmetricProj R n d (stablePsumPartBases R μ) : MvPolynomial (Fin d) R) =
      psumPart (Fin d) R μ := by
  rw [stablePsumPart_def, stableSymmetricProj_mk]

@[simp, grind =] theorem stableMsymm_zero (μ : (0 : ℕ).Partition) :
    stableMsymm R μ = stableSymmetricOne R :=
  Subsingleton.elim μ (.indiscrete 0) ▸ stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp)

@[simp, grind =] theorem stableEsymmPart_zero (μ : (0 : ℕ).Partition) :
    stableEsymmPart R μ = stableSymmetricOne R :=
  Subsingleton.elim μ (.indiscrete 0) ▸ stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp)

@[simp, grind =] theorem stableHsymmPart_zero (μ : (0 : ℕ).Partition) :
    stableHsymmPart R μ = stableSymmetricOne R :=
  Subsingleton.elim μ (.indiscrete 0) ▸ stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp)

@[simp, grind =] theorem stablePsumPart_zero_bases (μ : (0 : ℕ).Partition) :
    stablePsumPartBases R μ = stableSymmetricOne R :=
  Subsingleton.elim μ (.indiscrete 0) ▸ stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp)

@[simp, grind =] theorem stableEsymmPart_indiscrete (hn : n ≠ 0) :
    stableEsymmPart R (_root_.Nat.Partition.indiscrete n) = stableEsymm R n :=
  stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp [esymmPart, hn])

@[simp, grind =] theorem stableHsymmPart_indiscrete (hn : n ≠ 0) :
    stableHsymmPart R (_root_.Nat.Partition.indiscrete n) = stableHsymm R n :=
  stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp [hsymmPart, hn])

@[simp, grind =] theorem stablePsumPart_indiscrete_bases (hn : n ≠ 0) :
    stablePsumPartBases R (_root_.Nat.Partition.indiscrete n) = stablePsum R hn :=
  stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp [psumPart, hn])

/-- **Stable Kostka expansion**: $s_\mu = \sum_{\nu \vdash n} K_{\mu,\nu} m_\nu$. -/
theorem stableSchur_eq_sum_kostkaNumber_smul_stableMsymm (μ : n.Partition) :
    stableSchur R μ = ∑ ν : n.Partition, (kostkaNumber μ ν : R) • stableMsymm R ν :=
  stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext <| by
    simp [map_sum, schurPoly_eq_sum_kostkaNumber_smul_msymm]

/-- **Stable Young rule**: $h_\nu = \sum_{\mu \vdash n} K_{\mu,\nu} s_\mu$ in $\Lambda_R^n$. -/
theorem stableHsymmPart_eq_sum_kostkaNumber_smul_stableSchur (ν : n.Partition) :
    stableHsymmPart R ν = ∑ μ : n.Partition, (kostkaNumber μ ν : R) • stableSchur R μ :=
  stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext <| by
    simp [map_sum, hsymmPart_eq_sum_kostkaNumber_smul_schurPoly]

namespace SymmetricFunction

variable (R)

/-- In $\Lambda_R$, $e_\mu$ equals the product $\prod_{k \in \mu} e_k$ of elementary generators. -/
theorem of_stableEsymmPart (μ : n.Partition) :
    (DirectSum.of _ n (stableEsymmPart R μ) : SymmetricFunction R) =
      (μ.parts.map fun k ↦ DirectSum.of _ k (stableEsymm R k)).prod :=
  ext_specialization fun d ↦ by
    rw [specialization_of, coe_stableSymmetricProj_stableEsymmPart, esymmPart,
      map_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun k _ ↦ by simp)

/-- In $\Lambda_R$, $h_\mu$ equals the product $\prod_{k \in \mu} h_k$ of complete generators. -/
theorem of_stableHsymmPart (μ : n.Partition) :
    (DirectSum.of _ n (stableHsymmPart R μ) : SymmetricFunction R) =
      (μ.parts.map fun k ↦ DirectSum.of _ k (stableHsymm R k)).prod :=
  ext_specialization fun d ↦ by
    rw [specialization_of, coe_stableSymmetricProj_stableHsymmPart, hsymmPart,
      map_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun k _ ↦ by simp)

/-- In $\Lambda_R$, $p_\mu$ equals the product $\prod_{k \in \mu} p_k$ of power-sum generators. -/
theorem of_stablePsumPart_bases (μ : n.Partition) :
    (DirectSum.of _ n (stablePsumPartBases R μ) : SymmetricFunction R) =
      (Multiset.pmap (fun k hk ↦ DirectSum.of _ k (stablePsum R (Nat.pos_iff_ne_zero.mp hk)))
        μ.parts (fun _ hk ↦ μ.parts_pos hk)).prod :=
  ext_specialization fun d ↦ by
    rw [specialization_of, coe_stableSymmetricProj_stablePsumPart_bases, psumPart,
      map_multiset_prod, Multiset.map_pmap]
    refine congrArg Multiset.prod ((Multiset.pmap_congr μ.parts fun k _ hk _ ↦ ?_).trans
      (Multiset.pmap_eq_map (fun k : ℕ ↦ 0 < k) (psum (Fin d) R) μ.parts
        fun _ hk ↦ μ.parts_pos hk)).symm
    rw [specialization_of, coe_stableSymmetricProj_stablePsum]

end SymmetricFunction

end StablePartitionFamilies

/-! ### Monomial basis and complete polynomial freedom -/

section MonomialBasis

variable (R : Type*) [CommSemiring R]

/-- **Monomial basis of degree $n$**: $(m_\mu)_{\mu \vdash n}$ is an $R$-basis of $\Lambda_R^n$. -/
noncomputable def stableMsymmBasis (n : ℕ) :
    Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  ((msymmBasis (Fin n) R n).reindex
      (partitionEquivSchurIndex (Fin n) n (by simp)).symm).map
    (stableSymmetricProjSemiringEquiv R (le_rfl : n ≤ n)).symm

variable {R} {n : ℕ}

@[simp, grind =] theorem stableMsymmBasis_apply (μ : n.Partition) :
    stableMsymmBasis R n μ = stableMsymm R μ :=
  (stableSymmetricProjSemiringEquiv R (le_rfl : n ≤ n)).injective <| Subtype.ext <| by
    simp [stableMsymmBasis]

@[simp, grind =] theorem stableMsymmBasis_repr_stableMsymm (μ : n.Partition) :
    (stableMsymmBasis R n).repr (stableMsymm R μ) = Finsupp.single μ 1 := by
  rw [← stableMsymmBasis_apply, Module.Basis.repr_self]

/-- Coordinates in `TauCeti.stableMsymmBasis` agree with `TauCeti.msymmBasis` for $d \ge n$. -/
theorem stableMsymmBasis_repr_apply {d : ℕ} (hn : n ≤ d) (f : stableSymmetricSubmodule R n)
    (μ : n.Partition) :
    (stableMsymmBasis R n).repr f μ =
      (msymmBasis (Fin d) R n).repr (stableSymmetricProj R n d f)
        (partitionEquivSchurIndex (Fin d) n (by simpa using hn) μ) := by
  have hb : (stableMsymmBasis R n).map (stableSymmetricProjSemiringEquiv R hn) =
      (msymmBasis (Fin d) R n).reindex
        (partitionEquivSchurIndex (Fin d) n (by simpa using hn)).symm :=
    Module.Basis.eq_of_apply_eq fun _ ↦ Subtype.ext (by simp)
  have h := congrArg (fun b : Module.Basis _ _ _ ↦
    b.repr (stableSymmetricProjSemiringEquiv R hn f) μ) hb
  simp only [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    Module.Basis.repr_reindex_apply, Equiv.symm_symm] at h
  rwa [stableSymmetricProjSemiringEquiv_apply] at h

@[simp, grind =] theorem stableMsymmBasis_repr_stableSchur (μ ν : n.Partition) :
    (stableMsymmBasis R n).repr (stableSchur R μ) ν = (kostkaNumber μ ν : R) := by
  rw [stableMsymmBasis_repr_apply (le_rfl : n ≤ n),
    show stableSymmetricProj R n n (stableSchur R μ) = ⟨schurPoly (Fin n) R μ,
      schurPoly_mem_symmetricHomogeneousSubmodule μ⟩ from
      Subtype.ext (coe_stableSymmetricProj_stableSchur n μ),
    msymmBasis_repr_schurPoly, partitionEquivSchurIndex_apply]

end MonomialBasis

namespace SymmetricFunction

section HsymmAlgHomSemiring

variable (R : Type*) [CommSemiring R]

/-- Definitional expansion of `TauCeti.SymmetricFunction.hsymmAlgHom`. -/
theorem hsymmAlgHom_def :
    hsymmAlgHom R = aeval fun r ↦ DirectSum.of _ (r + 1) (stableHsymm R (r + 1)) :=
  MvPolynomial.algHom_ext fun r ↦ by simp [hsymmAlgHom_X]

end HsymmAlgHomSemiring

section HsymmAlgEquivRing

variable (R : Type*) [CommRing R]

/-- **Stable $h$–$e$ convolution**: $\sum_{r=0}^m h_r (-1)^{m-r} e_{m-r} = \delta_{m,0}$. -/
theorem sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm (m : ℕ) :
    (∑ r ∈ range (m + 1), DirectSum.of _ r (stableHsymm R r) *
      ((-1 : SymmetricFunction R) ^ (m - r) * DirectSum.of _ (m - r) (stableEsymm R (m - r)))) =
      if m = 0 then 1 else 0 :=
  ext_specialization fun d ↦ by
    rw [map_sum]
    simp only [map_mul, map_pow, map_neg, map_one, specialization_of,
      coe_stableSymmetricProj_stableHsymm, coe_stableSymmetricProj_stableEsymm]
    rw [sum_range_hsymm_mul_neg_one_pow_mul_esymm R m]
    split_ifs <;> simp

/-- **Reflected $e$–$h$ convolution**: $\sum_{r=0}^m e_r (-1)^{m-r} h_{m-r} = \delta_{m,0}$. -/
theorem sum_range_of_stableEsymm_mul_neg_one_pow_mul_of_stableHsymm (m : ℕ) :
    (∑ r ∈ range (m + 1), DirectSum.of _ r (stableEsymm R r) *
      ((-1 : SymmetricFunction R) ^ (m - r) * DirectSum.of _ (m - r) (stableHsymm R (m - r)))) =
      if m = 0 then 1 else 0 := by
  let eG (r : ℕ) : SymmetricFunction R := DirectSum.of _ r (stableEsymm R r)
  let hG (r : ℕ) : SymmetricFunction R := DirectSum.of _ r (stableHsymm R r)
  change (∑ r ∈ range (m + 1), eG r * ((-1 : SymmetricFunction R) ^ (m - r) * hG (m - r))) = _
  rcases eq_or_ne m 0 with rfl | hm
  · simp [eG, hG]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    have h0 : (∑ r ∈ range (m + 1), hG r * ((-1) ^ (m - r) * eG (m - r))) = 0 := by
      simpa [eG, hG, hm] using sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm R m
    have hflip := Finset.sum_range_reflect (fun r ↦ hG r * ((-1) ^ (m - r) * eG (m - r))) (m + 1)
    simp only [Nat.add_sub_cancel_right] at hflip
    have hmul : (-1 : SymmetricFunction R) ^ m *
        (∑ r ∈ range (m + 1), eG r * ((-1) ^ (m - r) * hG (m - r))) = 0 := by
      rw [mul_sum, ← h0, ← hflip]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hle : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have hpow : (-1 : SymmetricFunction R) ^ r =
          (-1 : SymmetricFunction R) ^ m * (-1 : SymmetricFunction R) ^ (m - r) := by
        rw [← pow_add, show m + (m - r) = r + 2 * (m - r) by omega, pow_add, pow_mul,
          neg_one_sq, one_pow, mul_one]
      rw [Nat.sub_sub_self hle, hpow]
      ring
    have hneg : (-1 : SymmetricFunction R) ^ m * (-1 : SymmetricFunction R) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [← one_mul (∑ r ∈ range (m + 1), _)]
    nth_rw 1 [← hneg]
    rw [mul_assoc, hmul, mul_zero]

/-- Substituting $h_r$ for $e_r$ sends each generator $e_n$ to $h_n$. -/
theorem hsymmAlgHom_esymmAlgEquiv_symm_of_stableEsymm (n : ℕ) :
    hsymmAlgHom R ((esymmAlgEquiv R).symm (DirectSum.of _ n (stableEsymm R n))) =
      DirectSum.of _ n (stableHsymm R n) := by
  cases n with
  | zero => simp
  | succ r => rw [esymmAlgEquiv_symm_of_stableEsymm, hsymmAlgHom_X]

/-- Substituting $h_r$ for $e_r$ in the elementary expansion of $h_n$ recovers $e_n$. -/
theorem hsymmAlgHom_esymmAlgEquiv_symm_of_stableHsymm (n : ℕ) :
    hsymmAlgHom R ((esymmAlgEquiv R).symm (DirectSum.of _ n (stableHsymm R n))) =
      DirectSum.of _ n (stableEsymm R n) := by
  rw [← omega_esymmAlgHom, ← esymmAlgEquiv_apply, AlgEquiv.apply_symm_apply, omega_of_stableHsymm]

/-- Over a commutative ring $R$, $\Phi_h : R[X_0, X_1, \dots] \to \Lambda_R$ is bijective. -/
theorem hsymmAlgHom_bijective : Function.Bijective (hsymmAlgHom R) :=
  ⟨hsymmAlgHom_injective R, hsymmAlgHom_surjective R⟩

variable {R} in
/-- Algebra homomorphisms out of $\Lambda_R$ are determined by their values on $h_1, h_2, \dots$. -/
theorem algHom_ext_hsymm {A : Type*} [Semiring A] [Algebra R A] {f g : SymmetricFunction R →ₐ[R] A}
    (h : ∀ r, f (DirectSum.of _ (r + 1) (stableHsymm R (r + 1))) =
      g (DirectSum.of _ (r + 1) (stableHsymm R (r + 1)))) : f = g :=
  algHom_ext_of_stableHsymm h

end HsymmAlgEquivRing

end SymmetricFunction

/-! ### The stable Hall inner product, dual bases, and multiplicative bases -/

section StableHallInner

variable (R : Type*) [CommRing R]

/-- **Stable Frobenius formula**: $p_\rho = \sum_{\mu \vdash n} \chi^\mu(\rho) s_\mu$. -/
theorem stablePsumPart_eq_sum_spechtCharValue_smul_stableSchur {n : ℕ} (ρ : n.Partition) :
    stablePsumPartBases R ρ = ∑ μ : n.Partition, spechtCharValue μ ρ • stableSchur R μ :=
  stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext <| by
    simp [map_sum, psumPart_eq_sum_spechtCharValue_smul_schurPoly]

/-- Definitional expansion of `TauCeti.stableHallInner`. -/
theorem stableHallInner_def (n : ℕ) : stableHallInner R n = (stableSchurBasis R n).toDual := by
  refine LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ ?_
  rw [stableHallInner_apply, Module.Basis.toDual_apply_eq_sum]

variable {R} {n : ℕ}

/-- For $d \ge n$, `TauCeti.stableHallInner` agrees with `TauCeti.hallInner` under $\pi_d^n$. -/
theorem stableHallInner_eq_hallInner {d : ℕ} (hn : n ≤ d) (f g : stableSymmetricSubmodule R n) :
    stableHallInner R n f g =
      hallInner (Fin d) R n (stableSymmetricProj R n d f) (stableSymmetricProj R n d g) :=
  (hallInner_stableSymmetricProj hn f g).symm

@[simp, grind =] theorem stableSchurBasis_repr_stableHsymmPart (ν μ : n.Partition) :
    (stableSchurBasis R n).repr (stableHsymmPart R ν) μ = (kostkaNumber μ ν : R) := by
  rw [stableHsymmPart_eq_sum_kostkaNumber_smul_stableSchur, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, ← stableSchurBasis_apply, Module.Basis.repr_self, Finsupp.smul_single,
    smul_eq_mul, mul_one, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

namespace SymmetricFunction

variable (R)

/-- Definitional expansion of `TauCeti.SymmetricFunction.hallInner`. -/
theorem hallInner_def :
    hallInner R = DirectSum.toModule R ℕ _ fun n ↦
      LinearMap.compl₂ (stableHallInner R n)
        (DirectSum.component R ℕ (fun m ↦ stableSymmetricSubmodule R m) n) := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n f =>
    change hallInner R (DirectSum.of _ n f) y =
      (DirectSum.toModule R ℕ _ (fun m ↦ LinearMap.compl₂ (stableHallInner R m)
        (DirectSum.component R ℕ (fun k ↦ stableSymmetricSubmodule R k) m))
        (DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n f)) y
    rw [hallInner_of_left, DirectSum.toModule_lof, LinearMap.compl₂_apply,
      ← DirectSum.apply_eq_component]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]

variable {R}

@[simp, grind =]
theorem hallInner_of_right (x : SymmetricFunction R) (n : ℕ) (g : stableSymmetricSubmodule R n) :
    hallInner R x (DirectSum.of _ n g) = stableHallInner R n (x n) g := by
  rw [hallInner_comm, hallInner_of_left, stableHallInner_comm]

/-- On homogeneous elements of the same degree $n$, `hallInner` agrees with `stableHallInner`. -/
theorem hallInner_of_same (n : ℕ) (f g : stableSymmetricSubmodule R n) :
    hallInner R (DirectSum.of _ n f) (DirectSum.of _ n g) = stableHallInner R n f g :=
  hallInner_of_of f g

/-- Homogeneous symmetric functions of distinct degrees are orthogonal under `hallInner`. -/
theorem hallInner_of_ne {n m : ℕ} (hnm : n ≠ m) (f : stableSymmetricSubmodule R n)
    (g : stableSymmetricSubmodule R m) :
    hallInner R (DirectSum.of _ n f) (DirectSum.of _ m g) = 0 :=
  hallInner_of_of_of_ne hnm f g

end SymmetricFunction

/-- Pairing $h_\nu$ on the left extracts the $\nu$-coordinate in `TauCeti.stableMsymmBasis`. -/
@[simp, grind =]
theorem stableHallInner_stableHsymmPart_left (ν : n.Partition) (f : stableSymmetricSubmodule R n) :
    stableHallInner R n (stableHsymmPart R ν) f = (stableMsymmBasis R n).repr f ν := by
  rw [stableHallInner_eq_hallInner (le_rfl : n ≤ n), stableMsymmBasis_repr_apply (le_rfl : n ≤ n),
    show stableSymmetricProj R n n (stableHsymmPart R ν) = ⟨hsymmPart (Fin n) R ν,
      hsymmPart_mem_symmetricHomogeneousSubmodule ν⟩ from
      Subtype.ext (coe_stableSymmetricProj_stableHsymmPart n ν),
    hallInner_hsymmPart_left ν (by simpa using ν.card_parts_le), msymmBasis_repr_apply,
    partitionEquivSchurIndex_apply]

/-- Pairing $h_\nu$ on the right extracts the $\nu$-coordinate in `TauCeti.stableMsymmBasis`. -/
theorem stableHallInner_stableHsymmPart_right (f : stableSymmetricSubmodule R n) (ν : n.Partition) :
    stableHallInner R n f (stableHsymmPart R ν) = (stableMsymmBasis R n).repr f ν :=
  (stableHallInner_comm f _).trans (stableHallInner_stableHsymmPart_left ν f)

/-- **Duality**: $\langle h_\lambda, m_\mu \rangle_n = \delta_{\lambda,\mu}$. -/
theorem stableHallInner_stableHsymmPart_stableMsymm (lam mu : n.Partition) :
    stableHallInner R n (stableHsymmPart R lam) (stableMsymm R mu) = if lam = mu then 1 else 0 := by
  rw [stableHallInner_stableHsymmPart_left, stableMsymmBasis_repr_stableMsymm, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- **Frobenius character pairing**: $\langle p_\rho, s_\mu \rangle_n = \chi^\mu(\rho)$. -/
theorem stableHallInner_stablePsumPart_stableSchur (ρ μ : n.Partition) :
    stableHallInner R n (stablePsumPartBases R ρ) (stableSchur R μ) = spechtCharValue μ ρ := by
  rw [stableHallInner_eq_hallInner (le_rfl : n ≤ n),
    show stableSymmetricProj R n n (stablePsumPartBases R ρ) = ⟨psumPart (Fin n) R ρ,
      psumPart_mem_symmetricHomogeneousSubmodule R ρ⟩ from
      Subtype.ext (coe_stableSymmetricProj_stablePsumPart_bases n ρ),
    show stableSymmetricProj R n n (stableSchur R μ) =
      schurPolyBasis (Fin n) R n ⟨μ, by simpa using μ.card_parts_le⟩ from
      Subtype.ext ((coe_stableSymmetricProj_stableSchur n μ).trans
        (coe_schurPolyBasis ⟨μ, by simpa using μ.card_parts_le⟩).symm),
    hallInner_psumPart_schurPolyBasis]

@[simp, grind =] theorem stableSchurBasis_repr_stablePsumPart (ρ μ : n.Partition) :
    (stableSchurBasis R n).repr (stablePsumPartBases R ρ) μ = spechtCharValue μ ρ := by
  rw [← stableHallInner_stableSchur_right, stableHallInner_stablePsumPart_stableSchur]

end StableHallInner

section EsymmHsymmBases

variable (R : Type*) [CommRing R]

/-- **Complete homogeneous basis**: $(h_\mu)_{\mu \vdash n}$ is an $R$-basis of $\Lambda_R^n$. -/
noncomputable def stableHsymmBasis (n : ℕ) :
    Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  (stableMsymmBasis R n).dualBasis.map (stableSchurBasis R n).toDualEquiv.symm

@[simp, grind =] theorem stableHsymmBasis_apply {n : ℕ} (μ : n.Partition) :
    stableHsymmBasis R n μ = stableHsymmPart R μ := by
  refine (stableSchurBasis R n).toDualEquiv.injective ?_
  simp only [stableHsymmBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Module.Basis.coe_dualBasis, Module.Basis.toDualEquiv_apply, ← stableHallInner_def]
  ext f
  exact (stableHallInner_stableHsymmPart_left μ f).symm

@[simp, grind =] theorem stableHsymmBasis_repr_stableHsymmPart {n : ℕ} (μ : n.Partition) :
    (stableHsymmBasis R n).repr (stableHsymmPart R μ) = Finsupp.single μ 1 :=
  stableHsymmBasis_apply R μ ▸ (stableHsymmBasis R n).repr_self μ

private noncomputable def omegaDegLin (n : ℕ) :
    stableSymmetricSubmodule R n →ₗ[R] stableSymmetricSubmodule R n :=
  (DirectSum.component R ℕ (fun m ↦ stableSymmetricSubmodule R m) n).comp
    (((SymmetricFunction.hsymmAlgHom R).comp
        (SymmetricFunction.esymmAlgEquiv R).symm.toAlgHom).toLinearMap.comp
      (DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n))

private theorem omegaDegLin_stableHsymmPart {n : ℕ} (μ : n.Partition) :
    omegaDegLin R n (stableHsymmPart R μ) = stableEsymmPart R μ := by
  let ω := (SymmetricFunction.hsymmAlgHom R).comp (SymmetricFunction.esymmAlgEquiv R).symm.toAlgHom
  change (ω (DirectSum.of _ n (stableHsymmPart R μ))) n = stableEsymmPart R μ
  rw [SymmetricFunction.of_stableHsymmPart, map_multiset_prod, Multiset.map_map]
  refine (congrArg (fun s : Multiset (SymmetricFunction R) ↦ s.prod n)
    (Multiset.map_congr rfl fun k _ ↦
      SymmetricFunction.hsymmAlgHom_esymmAlgEquiv_symm_of_stableHsymm R k)).trans ?_
  rw [← SymmetricFunction.of_stableEsymmPart, DirectSum.of_eq_same]

private theorem omegaDegLin_stableEsymmPart {n : ℕ} (μ : n.Partition) :
    omegaDegLin R n (stableEsymmPart R μ) = stableHsymmPart R μ := by
  let ω := (SymmetricFunction.hsymmAlgHom R).comp (SymmetricFunction.esymmAlgEquiv R).symm.toAlgHom
  change (ω (DirectSum.of _ n (stableEsymmPart R μ))) n = stableHsymmPart R μ
  rw [SymmetricFunction.of_stableEsymmPart, map_multiset_prod, Multiset.map_map]
  refine (congrArg (fun s : Multiset (SymmetricFunction R) ↦ s.prod n)
    (Multiset.map_congr rfl fun k _ ↦
      SymmetricFunction.hsymmAlgHom_esymmAlgEquiv_symm_of_stableEsymm R k)).trans ?_
  rw [← SymmetricFunction.of_stableHsymmPart, DirectSum.of_eq_same]

private noncomputable def omegaDegEquiv (n : ℕ) :
    stableSymmetricSubmodule R n ≃ₗ[R] stableSymmetricSubmodule R n :=
  have hsq : (omegaDegLin R n).comp (omegaDegLin R n) = LinearMap.id :=
    (stableHsymmBasis R n).ext fun μ ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, stableHsymmBasis_apply,
        omegaDegLin_stableHsymmPart, omegaDegLin_stableEsymmPart]
  LinearEquiv.ofLinearMap (omegaDegLin R n) (omegaDegLin R n) hsq hsq

/-- **Elementary basis**: $(e_\mu)_{\mu \vdash n}$ is an $R$-basis of $\Lambda_R^n$. -/
noncomputable def stableEsymmBasis (n : ℕ) :
    Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  (stableHsymmBasis R n).map (omegaDegEquiv R n)

@[simp, grind =] theorem stableEsymmBasis_apply {n : ℕ} (μ : n.Partition) :
    stableEsymmBasis R n μ = stableEsymmPart R μ := by
  rw [stableEsymmBasis, Module.Basis.map_apply, stableHsymmBasis_apply]
  exact omegaDegLin_stableHsymmPart R μ

@[simp, grind =] theorem stableEsymmBasis_repr_stableEsymmPart {n : ℕ} (μ : n.Partition) :
    (stableEsymmBasis R n).repr (stableEsymmPart R μ) = Finsupp.single μ 1 :=
  stableEsymmBasis_apply R μ ▸ (stableEsymmBasis R n).repr_self μ

end EsymmHsymmBases

section PsumBasis

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- **Power-sum basis**: over a $\mathbb{Q}$-algebra $R$, $(p_\mu)_{\mu \vdash n}$ is a basis. -/
noncomputable def stablePsumBasis (n : ℕ) :
    Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  (psumPartBasis (Fin n) R (by simp : n ≤ Fintype.card (Fin n))).map
    (stableSymmetricProjEquiv R (le_rfl : n ≤ n)).symm

variable {R} {n : ℕ}

@[simp, grind =] theorem stablePsumBasis_apply (μ : n.Partition) :
    stablePsumBasis R n μ = stablePsumPartBases R μ :=
  (stableSymmetricProjEquiv R (le_rfl : n ≤ n)).injective <| Subtype.ext <| by
    simp [stablePsumBasis]

@[simp, grind =] theorem stablePsumBasis_repr_stablePsumPart (μ : n.Partition) :
    (stablePsumBasis R n).repr (stablePsumPartBases R μ) = Finsupp.single μ 1 := by
  rw [← stablePsumBasis_apply, Module.Basis.repr_self]

/-- Coordinates in `TauCeti.stablePsumBasis` agree with `TauCeti.psumPartBasis` for $d \ge n$. -/
theorem stablePsumBasis_repr_apply {d : ℕ} (hn : n ≤ d) (f : stableSymmetricSubmodule R n)
    (μ : n.Partition) :
    (stablePsumBasis R n).repr f μ =
      (psumPartBasis (Fin d) R (by simpa using hn)).repr (stableSymmetricProj R n d f) μ := by
  have hb : (stablePsumBasis R n).map (stableSymmetricProjEquiv R hn) =
      psumPartBasis (Fin d) R (by simpa using hn) :=
    Module.Basis.eq_of_apply_eq fun _ ↦ Subtype.ext (by simp)
  have h := congrArg (fun b : Module.Basis _ _ _ ↦
    b.repr (stableSymmetricProjEquiv R hn f) μ) hb
  simp only [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
  rwa [stableSymmetricProjEquiv_apply] at h

end PsumBasis

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Over any nontrivial commutative ring $R$, $e_2 \ne h_2$ in $\Lambda_R^2$. -/
theorem stableEsymm_two_ne_stableHsymm_two : stableEsymm R 2 ≠ stableHsymm R 2 := by
  intro h
  have heval := congrArg (fun f ↦ MvPolynomial.eval ![1, 0]
    (stableSymmetricProj R 2 2 f : MvPolynomial (Fin 2) R)) h
  have hp : powersetCard 2 (univ : Finset (Fin 2)) = {univ} := by decide
  simp [eval_hsymm_fin_two, esymm, hp, Fin.prod_univ_two, Finset.sum_range_succ] at heval

/-- Distinct elements of `stableHsymmBasis R 2` are non-orthogonal (`⟨h_{(1,1)}, h_{(2)}⟩_2 ≠ 0`),
unlike `stableSchurBasis R 2` (`⟨s_{(1,1)}, s_{(2)}⟩_2 = 0`). -/
theorem stableHallInner_stableHsymm_two_ne_zero :
    Nat.Partition.ones 2 ≠ _root_.Nat.Partition.indiscrete 2 ∧
      stableHallInner R 2 (stableSchur R (Nat.Partition.ones 2))
        (stableSchur R (_root_.Nat.Partition.indiscrete 2)) = 0 ∧
      stableHallInner R 2 (stableHsymmPart R (Nat.Partition.ones 2))
        (stableHsymmPart R (_root_.Nat.Partition.indiscrete 2)) ≠ 0 := by
  have hne : Nat.Partition.ones 2 ≠ _root_.Nat.Partition.indiscrete 2 := fun h ↦ by
    simpa [Nat.Partition.ones_parts] using congrArg (fun μ : (2 : ℕ).Partition ↦ μ.parts.card) h
  refine ⟨hne, by rw [stableHallInner_stableSchur, ite_eq_right_iff.mpr fun h ↦ absurd h hne], ?_⟩
  rw [show stableHsymmPart R (Nat.Partition.ones 2) =
    stablePsumPartBases R (Nat.Partition.ones 2) from
      stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp [hsymmPart, psumPart]),
    show stableHsymmPart R (_root_.Nat.Partition.indiscrete 2) =
      stableSchur R (_root_.Nat.Partition.indiscrete 2) from
      stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp),
    stableHallInner_stablePsumPart_stableSchur, spechtCharValue_indiscrete, Int.cast_one]
  exact one_ne_zero

end Witnesses

end TauCeti
