module

public import PaperLib.Combinatorics.SymmetricFunction.Omega

/-!
# Stable Newton Identities and Power-Sum Evaluation Homomorphism in `SymmetricFunction`

This module develops the ring-general power-sum structure on `TauCeti.SymmetricFunction R`:

1. **Stable Newton identities (`SymPowerSum.natCast_mul_of_stableEsymm_eq_sum`,
   `SymPowerSum.natCast_mul_of_stableHsymm_eq_sum`,
   `SymPowerSum.of_stablePsum_eq_natCast_mul_stableHsymm_sub`)**:
   Lifting `MvPolynomial.mul_esymm_eq_sum` to `TauCeti.SymmetricFunction R` via
   `TauCeti.SymmetricFunction.specialization`, and applying `TauCeti.SymmetricFunction.omega` to
   deduce the complete-homogeneous Newton identity
   $k h_k = \sum_{i=0}^{k-1} h_i p_{k-i}$ over any commutative ring $R$.
2. **Power-sum evaluation homomorphism (`SymPowerSum.mvPartitionMonomial`,
   `SymPowerSum.psumAlgHom`)**:
   Defining the $R$-algebra homomorphism $\Phi_p : R[X_1, X_2, \dots] \to \Lambda_R$ sending
   $X_n \mapsto p_n$ ($n \in \mathbb{N}_+$) and $X_\mu \mapsto p_\mu$ over any commutative semiring
   $R$, together with variable-bound triangularity `SymPowerSum.vars_mvPartitionMonomial_lt`.

## Main declarations

- `SymPowerSum.natCast_mul_of_stableEsymm_eq_sum`,
  `SymPowerSum.natCast_mul_of_stableHsymm_eq_sum`,
  `SymPowerSum.of_stablePsum_eq_natCast_mul_stableHsymm_sub`
- `SymPowerSum.mvPartitionMonomial`, `SymPowerSum.mvPartitionMonomial_def`,
  `SymPowerSum.mvPartitionMonomial_zero`, `SymPowerSum.mvPartitionMonomial_indiscrete`,
  `SymPowerSum.vars_mvPartitionMonomial_lt`
- `SymPowerSum.psumAlgHom`, `SymPowerSum.psumAlgHom_def`, `SymPowerSum.psumAlgHom_X`,
  `SymPowerSum.psumAlgHom_mvPartitionMonomial`
-/

public section

namespace SymPowerSum

open TauCeti DirectSum Finset MvPolynomial
open TauCeti.SymmetricFunction

section NewtonIdentities

variable {R : Type*} [CommRing R]

private lemma of_stablePsum_congr {a b : ℕ} (h : a = b) (ha : a ≠ 0) (hb : b ≠ 0) :
    (DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) a (stablePsum R ha) :
        SymmetricFunction R) =
      DirectSum.of _ b (stablePsum R hb) := by
  subst h
  rfl

/-- **Stable Newton identity (elementary form)**: over any commutative ring $R$ and for every
$k \in \mathbb{N}$,
$$k e_k = (-1)^{k + 1} \sum_{i = 0}^{k - 1} (-1)^i e_i p_{k - i}.$$ -/
theorem natCast_mul_of_stableEsymm_eq_sum (k : ℕ) :
    (k : SymmetricFunction R) * DirectSum.of _ k (stableEsymm R k) =
      (-1 : SymmetricFunction R) ^ (k + 1) *
        ∑ i : Fin k, (-1 : SymmetricFunction R) ^ (i : ℕ) *
          DirectSum.of _ (i : ℕ) (stableEsymm R i) *
          DirectSum.of _ (k - i) (stablePsum R (Nat.sub_ne_zero_of_lt i.isLt)) := by
  refine ext_specialization fun d ↦ ?_
  rw [map_mul, map_natCast, specialization_of, coe_stableSymmetricProj_stableEsymm,
    mul_esymm_eq_sum (Fin d) R k, map_mul, map_pow, map_neg, map_one, map_sum]
  congr 1
  refine (Finset.sum_bij (s := (Finset.univ : Finset (Fin k)))
    (t := Finset.filter (·.1 < k) (Finset.antidiagonal k))
    (fun i _ ↦ (i.1, k - i.1))
    (fun i _ ↦ mem_filter.mpr ⟨mem_antidiagonal.mpr (Nat.add_sub_cancel' i.isLt.le), i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg Prod.fst h))
    (fun a ha ↦ ⟨⟨a.1, (mem_filter.mp ha).2⟩, Finset.mem_univ _,
      Prod.ext rfl (by
        dsimp only
        have hanti := mem_antidiagonal.mp (mem_filter.mp ha).1
        omega)⟩)
    fun i _ ↦ by
      simp only [map_mul, map_pow, map_neg, map_one, specialization_of,
        coe_stableSymmetricProj_stableEsymm, coe_stableSymmetricProj_stablePsum]).symm

/-- **Stable Newton identity (complete homogeneous form)**: over any commutative ring $R$ and for
every $k \in \mathbb{N}$,
$$k h_k = \sum_{i = 0}^{k - 1} h_i p_{k - i}.$$ -/
theorem natCast_mul_of_stableHsymm_eq_sum (k : ℕ) :
    (k : SymmetricFunction R) * DirectSum.of _ k (stableHsymm R k) =
      ∑ i : Fin k, DirectSum.of _ (i : ℕ) (stableHsymm R i) *
        DirectSum.of _ (k - i) (stablePsum R (Nat.sub_ne_zero_of_lt i.isLt)) := by
  have h := congrArg (omega R) (natCast_mul_of_stableEsymm_eq_sum (R := R) k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, omega_of_stableEsymm,
    omega_of_stablePsum] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heven : Even ((k + 1) + ((i : ℕ) + (k - (i : ℕ) + 1))) := by
    have hik : (i : ℕ) + 1 ≤ k := i.isLt
    refine ⟨k + 1, ?_⟩
    omega
  calc
    (-1 : SymmetricFunction R) ^ (k + 1) *
        ((-1) ^ (i : ℕ) * DirectSum.of _ (i : ℕ) (stableHsymm R i) *
          ((-1) ^ (k - (i : ℕ) + 1) *
            DirectSum.of _ (k - (i : ℕ)) (stablePsum R (Nat.sub_ne_zero_of_lt i.isLt))))
        = (-1 : SymmetricFunction R) ^ ((k + 1) + ((i : ℕ) + (k - (i : ℕ) + 1))) *
            (DirectSum.of _ (i : ℕ) (stableHsymm R i) *
              DirectSum.of _ (k - (i : ℕ)) (stablePsum R (Nat.sub_ne_zero_of_lt i.isLt))) := by
          rw [pow_add, pow_add]; ring
    _ = DirectSum.of _ (i : ℕ) (stableHsymm R i) *
          DirectSum.of _ (k - (i : ℕ)) (stablePsum R (Nat.sub_ne_zero_of_lt i.isLt)) := by
          rw [heven.neg_one_pow, one_mul]

/-- Isolating $p_{n+1}$ from the complete homogeneous Newton identity:
$$p_{n+1} = (n + 1) h_{n+1} - \sum_{i = 0}^{n - 1} h_{i + 1} p_{n - i}.$$ -/
theorem of_stablePsum_eq_natCast_mul_stableHsymm_sub (n : ℕ) :
    DirectSum.of _ (n + 1) (stablePsum R (Nat.succ_ne_zero n)) =
      ((n + 1 : ℕ) : SymmetricFunction R) * DirectSum.of _ (n + 1) (stableHsymm R (n + 1)) -
        ∑ i : Fin n, DirectSum.of _ (i.1 + 1) (stableHsymm R (i.1 + 1)) *
          DirectSum.of _ (n - i.1) (stablePsum R (Nat.sub_ne_zero_of_lt i.isLt)) := by
  have h := natCast_mul_of_stableHsymm_eq_sum (R := R) (n + 1)
  rw [Fin.sum_univ_succ] at h
  have h0 : (DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) (0 : Fin (n + 1)).1
        (stableHsymm R (0 : Fin (n + 1)).1) : SymmetricFunction R) *
      DirectSum.of _ (n + 1 - (0 : Fin (n + 1)).1)
        (stablePsum R (Nat.sub_ne_zero_of_lt (0 : Fin (n + 1)).isLt)) =
      DirectSum.of _ (n + 1) (stablePsum R (Nat.succ_ne_zero n)) := by
    change (DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) 0 (stableHsymm R 0) :
        SymmetricFunction R) *
      DirectSum.of _ (n + 1 - 0) (stablePsum R (Nat.sub_ne_zero_of_lt (0 : Fin (n + 1)).isLt)) = _
    rw [stableHsymm_zero, of_stableSymmetricOne, one_mul]
    exact of_stablePsum_congr (Nat.sub_zero (n + 1)) _ (Nat.succ_ne_zero n)
  have hsum : (∑ i : Fin n,
        (DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) i.succ.1
          (stableHsymm R i.succ.1) : SymmetricFunction R) *
          DirectSum.of _ (n + 1 - i.succ.1)
            (stablePsum R (Nat.sub_ne_zero_of_lt i.succ.isLt))) =
      ∑ i : Fin n,
        (DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) (i.1 + 1)
          (stableHsymm R (i.1 + 1)) : SymmetricFunction R) *
          DirectSum.of _ (n - i.1) (stablePsum R (Nat.sub_ne_zero_of_lt i.isLt)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_succ]
    congr 1
    exact of_stablePsum_congr (by omega) _ _
  rw [h0, hsum] at h
  exact eq_sub_of_add_eq h.symm

end NewtonIdentities

section PsumAlgHomSemiring

variable (R : Type*) [CommSemiring R]

/-- The monomial $\prod_{k \in \mu} X_k \in R[X_1, X_2, \dots]$ associated with a partition
$\mu \vdash n$. -/
noncomputable def mvPartitionMonomial {n : ℕ} (μ : n.Partition) : MvPolynomial ℕ+ R :=
  (μ.parts.map fun k ↦
    if hk : 0 < k then (X (Nat.toPNat k hk) : MvPolynomial ℕ+ R) else 1).prod

/-- Definitional expansion of `SymPowerSum.mvPartitionMonomial`. -/
theorem mvPartitionMonomial_def {n : ℕ} (μ : n.Partition) :
    mvPartitionMonomial R μ =
      (μ.parts.map fun k ↦
        if hk : 0 < k then (X (Nat.toPNat k hk) : MvPolynomial ℕ+ R) else 1).prod := (rfl)

@[simp, grind =] theorem mvPartitionMonomial_zero (μ : (0 : ℕ).Partition) :
    mvPartitionMonomial R μ = 1 := by
  have h : μ = Nat.Partition.indiscrete 0 := Subsingleton.elim _ _
  subst h
  simp [mvPartitionMonomial_def]

@[simp, grind =] theorem mvPartitionMonomial_indiscrete (n : ℕ+) :
    mvPartitionMonomial R (Nat.Partition.indiscrete (n : ℕ)) = X n := by
  rw [mvPartitionMonomial_def, Nat.Partition.indiscrete_parts n.ne_zero, Multiset.map_singleton,
    Multiset.prod_singleton, dite_eq_left n.pos]
  rfl

private lemma mem_vars_X {k m : ℕ+} (h : k ∈ (X m : MvPolynomial ℕ+ R).vars) : k = m := by
  classical
  obtain ⟨d, hd, hkd⟩ := (MvPolynomial.mem_vars_iff_mem_support k).mp h
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hd
  split_ifs at hd with hdm
  · subst hdm
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset hkd)
  · exact absurd rfl hd

private lemma vars_multiset_prod_subset' (s : Multiset (MvPolynomial ℕ+ R)) :
    ∀ k ∈ s.prod.vars, ∃ q ∈ s, k ∈ q.vars := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    intro k hk
    rw [Multiset.prod_cons] at hk
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul a s.prod hk) with hka | hks
    · exact ⟨a, Multiset.mem_cons_self a s, hka⟩
    · obtain ⟨q, hqs, hkq⟩ := ih k hks
      exact ⟨q, Multiset.mem_cons_of_mem hqs, hkq⟩

/-- Every variable appearing in `mvPartitionMonomial R μ` when $\mu \ne (n)$ is strictly less than
$n$. -/
theorem vars_mvPartitionMonomial_lt {n : ℕ+} {μ : (n : ℕ).Partition}
    (hμ : μ ≠ Nat.Partition.indiscrete (n : ℕ)) :
    ∀ k ∈ (mvPartitionMonomial R μ).vars, k < n := by
  intro k hk
  rw [mvPartitionMonomial_def] at hk
  obtain ⟨q, hq_mem, hkq⟩ := vars_multiset_prod_subset' R _ k hk
  obtain ⟨m, hm_part, rfl⟩ := Multiset.mem_map.mp hq_mem
  have hm_pos : 0 < m := μ.parts_pos hm_part
  rw [dite_eq_left hm_pos] at hkq
  have hkeq : k = Nat.toPNat m hm_pos := mem_vars_X R hkq
  subst hkeq
  change m < (n : ℕ)
  by_contra! hge
  have hsum : μ.parts.sum = (n : ℕ) := μ.parts_sum
  have hle : m ≤ μ.parts.sum := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ hm_part
  have hmeq : m = (n : ℕ) := le_antisymm (hle.trans hsum.le) hge
  have hparts : μ.parts = {(n : ℕ)} := by
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hm_part
    have htsum : t.sum = 0 := by
      have hs := hsum
      rw [ht, Multiset.sum_cons, hmeq] at hs
      omega
    have ht0 : t = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
      have hx_pos : 0 < x := μ.parts_pos (ht ▸ Multiset.mem_cons_of_mem hx)
      have hx_le : x ≤ t.sum := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ hx
      omega
    simpa [ht0, hmeq] using ht
  exact hμ (Nat.Partition.ext (by
    rw [hparts, Nat.Partition.indiscrete_parts n.ne_zero]))

/-- The $R$-algebra homomorphism $\Phi_p : R[X_1, X_2, \dots] \to \Lambda_R$, $X_n \mapsto p_n$. -/
noncomputable def psumAlgHom : MvPolynomial ℕ+ R →ₐ[R] SymmetricFunction R :=
  aeval fun n : ℕ+ ↦
    (DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) (n : ℕ) (stablePsum R n.ne_zero) :
      SymmetricFunction R)

/-- Definitional expansion of `SymPowerSum.psumAlgHom`. -/
theorem psumAlgHom_def :
    psumAlgHom R = aeval fun n : ℕ+ ↦
      (DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) (n : ℕ) (stablePsum R n.ne_zero) :
        SymmetricFunction R) := (rfl)

@[simp, grind =] theorem psumAlgHom_X (n : ℕ+) :
    psumAlgHom R (X n) =
      (DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) (n : ℕ) (stablePsum R n.ne_zero) :
        SymmetricFunction R) := aeval_X _ _

private lemma multiset_map_eq_pmap {α : Type*} (s : Multiset ℕ)
    (hs : ∀ k ∈ s, 0 < k) (f : ∀ k, 0 < k → α) :
    (s.map fun k ↦ if hk : 0 < k then f k hk else f 1 Nat.one_pos) =
      s.pmap f hs := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 0 < a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ k ∈ s, 0 < k := fun k hk ↦ hs k (Multiset.mem_cons_of_mem hk)
    rw [Multiset.map_cons, Multiset.pmap_cons, dite_eq_left ha, ih hs']

/-- Evaluating `psumAlgHom R` on `mvPartitionMonomial R μ` yields $p_\mu$. -/
@[simp, grind =] theorem psumAlgHom_mvPartitionMonomial {n : ℕ} (μ : n.Partition) :
    psumAlgHom R (mvPartitionMonomial R μ) = DirectSum.of _ n (stablePsumPartBases R μ) := by
  rw [mvPartitionMonomial_def, map_multiset_prod, of_stablePsumPart_bases, Multiset.map_map]
  congr 1
  have hlhs : (μ.parts.map
      ((psumAlgHom R : MvPolynomial ℕ+ R → SymmetricFunction R) ∘
        fun k ↦ if hk : 0 < k then (X (Nat.toPNat k hk) : MvPolynomial ℕ+ R) else 1)) =
      μ.parts.map fun k ↦
        if hk : 0 < k then (DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) k
          (stablePsum R hk.ne') : SymmetricFunction R) else
          (DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) 1
            (stablePsum R Nat.one_ne_zero) : SymmetricFunction R) := by
    refine Multiset.map_congr rfl fun k hk ↦ ?_
    have hkpos : 0 < k := μ.parts_pos hk
    simp only [Function.comp_apply, dite_eq_left hkpos, psumAlgHom_X]
    rfl
  rw [hlhs]
  exact multiset_map_eq_pmap μ.parts (fun _ hk ↦ μ.parts_pos hk)
    (fun k hk ↦ (DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) k
      (stablePsum R (Nat.pos_iff_ne_zero.mp hk)) : SymmetricFunction R))

end PsumAlgHomSemiring

end SymPowerSum
