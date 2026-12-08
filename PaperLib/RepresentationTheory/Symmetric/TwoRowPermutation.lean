module

public import PaperLib.Combinatorics.Young.DominanceKostka
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
public import TauCeti.GroupTheory.Perm.Partition
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.LinearAlgebra.Charpoly.Permutation
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Rep.OfMulAction
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup

/-!
# Two-Row Young Permutation Modules and Subset Actions

This module identifies the tabloid basis and permutation representation of any two-row Young
permutation module $M^{(n - r, r)}$ ($2r \le n$) with the permutation action of $S_n$ on
$r$-element subsets of $\{0, \dots, n - 1\}$, and specializes Young's rule to two-row partitions:

1. **Tabloid bijection with $r$-element subsets**: Writing $A_{n,r} := \{x \in \mathrm{Fin}\,n \mid
   n - r \le x\}$, the Young subgroup of $(n - r, r)$ equals $\mathrm{Stab}_{S_n}(A_{n,r})$. Since
   $S_n$ acts transitively on `Set.powersetCard (Fin n) r`, this yields an $S_n$-equivariant
   bijection $S_n / Y_{(n-r, r)} \simeq \binom{\mathrm{Fin}\,n}{r}$ and hence an isomorphism
   $M^{(n - r, r)} \cong R\bigl[\binom{\mathrm{Fin}\,n}{r}\bigr]$ over every commutative ring $R$.
2. **Characteristic polynomials and characters**: Over any commutative ring $R$, the
   characteristic polynomial of $\sigma \in S_n$ on $M^{(n - r, r)}$ equals that of $\sigma$ acting
   on `Set.powersetCard (Fin n) r`. When $r = 1$ ($n \ge 2$),
   $M^{(n - 1, 1)} \cong R[\mathrm{Fin}\,n]$, so its characteristic polynomial equals
   $\prod_{d \in \mathrm{cyc}(\sigma)} (X^d - 1)$.
3. **Two-row Young's rule and splittings**: Using the closed formula
   $K_{\lambda, (n - r, r)} = \mathbf{1}_{\lambda = (n - j, j),\, j \le r}$, over any field $k$
   the character of $M^{(n - r, r)}$ equals $\sum_{j = 0}^r \chi^{(n - j, j)}$. Over $\mathbb{Q}$
   and $\mathbb{C}$ this upgrades to $M^{(n - r, r)} \cong \bigoplus_{j = 0}^r S^{(n - j, j)}$.
   In addition, over $\mathbb{C}$ for $n \ge 2$ we obtain
   $M_{\mathbb{C}}^{(n - 1, 1)} \cong S_{\mathbb{C}}^{(n - 1, 1)} \oplus S_{\mathbb{C}}^{(n)}$,
   and over both $\mathbb{Q}$ and $\mathbb{C}$ for $n \ge 4$ we obtain
   $$M^{(n - 2, 2)} \cong S^{(n - 2, 2)} \oplus M^{(n - 1, 1)}$$
   with the corresponding characteristic polynomial factorization
   $\chi_{M^{(n - 2, 2)}}(\sigma; X) =
   \chi_{S^{(n - 2, 2)}}(\sigma; X) \cdot \chi_{M^{(n - 1, 1)}}(\sigma; X)$.
4. **Concrete checks**: Explicit dimension and decomposition examples for $S_5$.

## Main declarations

* `Nat.Partition.twoRowSubset`, `Nat.Partition.mem_twoRowSubset_iff`,
  `Nat.Partition.val_twoRowSubset`: canonical $r$-element subset stabilized by the Young subgroup
  of $(n - r, r)$.
* `Nat.Partition.youngSubgroup_twoRow_eq_stabilizer`, `Nat.Partition.twoRowTabloidEquiv`,
  `Nat.Partition.twoRowTabloidEquiv_mk`, `Nat.Partition.twoRowTabloidEquiv_smul`,
  `Nat.Partition.twoRowTabloidEquiv_symm_smul`, `Nat.Partition.youngSubgroup_twoRow_index`:
  $S_n$-equivariant bijection between two-row tabloids and `Set.powersetCard (Fin n) r`.
* `Rep.permutationModuleTwoRowIso`, `Rep.permutationModuleTwoRowIso_hom_hom_single`,
  `Rep.permutationModuleTwoRowIso_inv_hom_single`, `Rep.finrank_permutationModule_twoRow`,
  `Rep.permutationModuleTwoRowOneIso`: ring-general permutation module isomorphisms onto subset and
  point actions.
* `Representation.char_permutationModule_twoRow`,
  `Representation.char_permutationModule_twoRow_eq_sum_spechtChar`,
  `Representation.charpoly_permutationModule_twoRow`,
  `Representation.charpoly_permutationModule_twoRow_one`: two-row characters and characteristic
  polynomials.
* `FDRep.charpoly_biprod`, `FDRep.finBiprod`, `FDRep.char_finBiprod`,
  `FDRep.nonempty_iso_permutationModuleFDRep_twoRow_two`,
  `FDRep.nonempty_iso_permutationModuleFDRep_twoRow_two_ℂ`,
  `FDRep.nonempty_iso_permutationModuleFDRep_twoRow_one_ℂ`,
  `FDRep.nonempty_iso_permutationModuleFDRep_twoRow_sum`,
  `FDRep.nonempty_iso_permutationModuleFDRep_twoRow_sum_ℂ`,
  `FDRep.charpoly_permutationModuleFDRep_twoRow_two`,
  `FDRep.charpoly_permutationModuleFDRep_twoRow_two_ℂ`: bundled two-row Young decompositions and
  characteristic polynomial factorizations over $\mathbb{Q}$ and $\mathbb{C}$.
* `Rep.finrank_permutationModule_twoRow_five_two`,
  `FDRep.nonempty_iso_permutationModuleFDRep_five_two_ℂ`: non-vacuity and sharpness witnesses.
-/

public section

open CategoryTheory

/-! ### Canonical Subset Stabilizer and Two-Row Tabloid Bijection -/

namespace Nat.Partition

private def tailFinEquiv (n r : ℕ) (hr : r ≤ n) :
    {x : Fin n // n - r ≤ (x : ℕ)} ≃ Fin r where
  toFun x := ⟨(x.1 : ℕ) - (n - r), by omega⟩
  invFun i := ⟨⟨(n - r) + (i : ℕ), by omega⟩, by simp⟩
  left_inv x := Subtype.ext (Fin.ext (by dsimp; have := x.2; omega))
  right_inv i := Fin.ext (by simp)

/-- Canonical $r$-element subset $\{x \in \mathrm{Fin}\,n \mid n - r \le x\}$ stabilized by the
Young subgroup of $(n - r, r)$. -/
def twoRowSubset (n r : ℕ) (hr : r ≤ n) : Set.powersetCard (Fin n) r :=
  ⟨Finset.univ.filter fun x : Fin n ↦ n - r ≤ (x : ℕ), by
    rw [Set.powersetCard.mem_iff]
    exact (Fintype.card_subtype _).symm.trans
      ((Fintype.card_congr (tailFinEquiv n r hr)).trans (Fintype.card_fin r))⟩

/-- Membership criterion in `Nat.Partition.twoRowSubset`. -/
@[simp]
theorem mem_twoRowSubset_iff {n r : ℕ} (hr : r ≤ n) (x : Fin n) :
    x ∈ twoRowSubset n r hr ↔ n - r ≤ (x : ℕ) := by
  change x ∈ Finset.univ.filter (fun y : Fin n ↦ n - r ≤ (y : ℕ)) ↔ _
  simp

/-- Underlying `Finset` of `Nat.Partition.twoRowSubset`. -/
theorem val_twoRowSubset {n r : ℕ} (hr : r ≤ n) :
    (twoRowSubset n r hr).val = Finset.univ.filter fun x : Fin n ↦ n - r ≤ (x : ℕ) :=
  (rfl)

private theorem getElem_sort_parts_twoRow {n r : ℕ} (hr : 2 * r ≤ n) (hr_pos : 0 < r)
    (i : ℕ) (h : i < ((twoRow n r hr).parts.sort (· ≥ ·)).length) :
    ((twoRow n r hr).parts.sort (· ≥ ·))[i] = [n - r, r].getD i 0 := by
  have hsort := sort_parts_twoRow n r hr
  rw [ite_eq_left hr_pos] at hsort
  rw [← List.getD_eq_getElem _ (0 : ℕ) h, hsort]

private theorem youngBlock_twoRow_eq_one_iff {n r : ℕ} (hr : 2 * r ≤ n) (hr_pos : 0 < r)
    (x : Fin n) :
    (TauCeti.youngBlock (twoRow n r hr) x : ℕ) = 1 ↔ n - r ≤ (x : ℕ) := by
  have hsort := sort_parts_twoRow n r hr
  rw [ite_eq_left hr_pos] at hsort
  obtain ⟨⟨⟨i_val, hi_mem⟩, j⟩, rfl⟩ := (TauCeti.youngBlocksEquiv (twoRow n r hr)).surjective x
  rw [TauCeti.youngBlock_youngBlocksEquiv]
  have hlen : ((twoRow n r hr).parts.sort (· ≥ ·)).length = 2 := by rw [hsort]; rfl
  have hi_lt : i_val < 2 := hlen ▸ hi_mem
  have hy := TauCeti.youngBlocksEquiv_apply (twoRow n r hr) ⟨⟨i_val, hi_mem⟩, j⟩
  dsimp only at hy
  rcases i_val with _ | _ | i_val
  · rw [Fin.sum_univ_zero, zero_add] at hy
    have hj_lt : (j : ℕ) < n - r := by
      refine lt_of_lt_of_eq j.2 ?_
      rw [List.get_eq_getElem, getElem_sort_parts_twoRow hr hr_pos 0 hi_mem]
      rfl
    change (0 : ℕ) = 1 ↔ _
    rw [hy]
    constructor <;> omega
  · rw [Fin.sum_univ_one] at hy
    have hidx : ((twoRow n r hr).parts.sort (· ≥ ·)).get
        (Fin.castLE (le_of_lt hi_mem) (0 : Fin (0 + 1))) = n - r := by
      rw [List.get_eq_getElem]
      simpa [Fin.val_castLE] using getElem_sort_parts_twoRow hr hr_pos 0 (by omega)
    rw [hidx] at hy
    change (1 : ℕ) = 1 ↔ _
    rw [hy]
    constructor <;> omega
  · exact absurd hi_lt (by omega)

open scoped Pointwise in
/-- **The Young subgroup of `(n - r, r)` is the stabilizer of `twoRowSubset n r`.** -/
theorem youngSubgroup_twoRow_eq_stabilizer (n r : ℕ) (hr : 2 * r ≤ n) :
    TauCeti.youngSubgroup (twoRow n r hr) =
      MulAction.stabilizer (Equiv.Perm (Fin n)) (twoRowSubset n r (by omega)) := by
  ext σ
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [twoRow_zero, TauCeti.youngSubgroup_indiscrete, Subgroup.mem_top, true_iff,
      MulAction.mem_stabilizer_iff]
    ext x
    rw [Set.powersetCard.coe_smul, Finset.mem_smul_finset]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : n - 0 ≤ (y : ℕ) := (mem_twoRowSubset_iff (by omega) y).mp hy
      omega
    · intro hx
      have hx' : n - 0 ≤ (x : ℕ) := (mem_twoRowSubset_iff (by omega) x).mp hx
      omega
  · rw [TauCeti.mem_youngSubgroup_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff,
      Set.powersetCard.coe_smul, Finset.ext_iff]
    have hsort := sort_parts_twoRow n r hr
    rw [ite_eq_left hr_pos] at hsort
    have hlen : ((twoRow n r hr).parts.sort (· ≥ ·)).length = 2 := by rw [hsort]; rfl
    constructor
    · intro hcomp x
      have hx_mem : x ∈ (σ • (twoRowSubset n r (by omega) : Finset (Fin n))) ↔
          σ⁻¹ x ∈ twoRowSubset n r (by omega) := by
        rw [Finset.mem_smul_finset]
        constructor
        · rintro ⟨y, hy, hyx⟩
          have hy_eq : y = σ⁻¹ x := (Equiv.eq_symm_apply σ).mpr hyx
          rwa [hy_eq] at hy
        · intro h
          exact ⟨σ⁻¹ x, h, by simp [Equiv.Perm.smul_def]⟩
      have hmem_x : x ∈ (twoRowSubset n r (by omega) : Finset (Fin n)) ↔
          x ∈ twoRowSubset n r (by omega) := Iff.rfl
      rw [hx_mem, hmem_x, mem_twoRowSubset_iff, mem_twoRowSubset_iff,
        ← youngBlock_twoRow_eq_one_iff hr hr_pos (σ⁻¹ x),
        ← youngBlock_twoRow_eq_one_iff hr hr_pos x]
      have hsig := congrArg (fun f ↦ f (σ⁻¹ x)) hcomp
      simp only [Function.comp_apply] at hsig
      rw [show σ (σ⁻¹ x) = x from by rw [← Equiv.Perm.mul_apply, mul_inv_cancel,
        Equiv.Perm.one_apply]] at hsig
      rw [hsig]
    · intro hset
      ext x
      have hiff := hset (σ x)
      rw [Finset.mem_smul_finset] at hiff
      have hlhs : (∃ y ∈ (twoRowSubset n r (by omega) : Finset (Fin n)),
          σ • y = σ x) ↔ n - r ≤ (x : ℕ) := by
        constructor
        · rintro ⟨y, hy, hyx⟩
          have hy' : y = x := σ.injective (by simpa [Equiv.Perm.smul_def] using hyx)
          subst hy'
          exact (mem_twoRowSubset_iff (by omega) y).mp hy
        · intro hx
          exact ⟨x, (mem_twoRowSubset_iff (by omega) x).mpr hx, rfl⟩
      have hrhs : σ x ∈ (twoRowSubset n r (by omega) : Finset (Fin n)) ↔
          n - r ≤ (σ x : ℕ) := mem_twoRowSubset_iff (by omega) (σ x)
      rw [hlhs, hrhs, ← youngBlock_twoRow_eq_one_iff hr hr_pos x,
        ← youngBlock_twoRow_eq_one_iff hr hr_pos (σ x)] at hiff
      have h1 : (TauCeti.youngBlock (twoRow n r hr) (σ x) : ℕ) < 2 := by
        rw [← hlen]; exact (TauCeti.youngBlock (twoRow n r hr) (σ x)).2
      have h2 : (TauCeti.youngBlock (twoRow n r hr) x : ℕ) < 2 := by
        rw [← hlen]; exact (TauCeti.youngBlock (twoRow n r hr) x).2
      dsimp only [Function.comp_apply]
      generalize (TauCeti.youngBlock (twoRow n r hr) (σ x) : ℕ) = a at h1 hiff ⊢
      generalize (TauCeti.youngBlock (twoRow n r hr) x : ℕ) = b at h2 hiff ⊢
      omega

/-- **The two-row tabloids are the $r$-element subsets**: for $2r \le n$, left cosets of the
Young subgroup of $(n - r, r)$ in $S_n$ biject equivariantly with `Set.powersetCard (Fin n) r`. -/
noncomputable def twoRowTabloidEquiv (n r : ℕ) (hr : 2 * r ≤ n) :
    (Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (twoRow n r hr)) ≃
      Set.powersetCard (Fin n) r :=
  have : MulAction.IsPretransitive (Equiv.Perm (Fin n)) (Set.powersetCard (Fin n) r) :=
    Set.powersetCard.isPretransitive
  (Subgroup.quotientEquivOfEq (youngSubgroup_twoRow_eq_stabilizer n r hr)).trans
    (TauCeti.quotientStabilizerEquiv (Equiv.Perm (Fin n)) (twoRowSubset n r (by omega)))

/-- Evaluating `twoRowTabloidEquiv` on the coset of `g` returns `g • twoRowSubset n r`. -/
@[simp]
theorem twoRowTabloidEquiv_mk (n r : ℕ) (hr : 2 * r ≤ n) (g : Equiv.Perm (Fin n)) :
    twoRowTabloidEquiv n r hr
        (g : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (twoRow n r hr)) =
      g • twoRowSubset n r (by omega) := by
  have : MulAction.IsPretransitive (Equiv.Perm (Fin n)) (Set.powersetCard (Fin n) r) :=
    Set.powersetCard.isPretransitive
  rw [twoRowTabloidEquiv, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk]
  exact TauCeti.quotientStabilizerEquiv_mk _ _ _

/-- `twoRowTabloidEquiv` is $S_n$-equivariant. -/
@[simp]
theorem twoRowTabloidEquiv_smul (n r : ℕ) (hr : 2 * r ≤ n)
    (σ : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (twoRow n r hr)) :
    twoRowTabloidEquiv n r hr (σ • q) = σ • twoRowTabloidEquiv n r hr q := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, twoRowTabloidEquiv_mk, twoRowTabloidEquiv_mk,
      mul_smul]

/-- The inverse of `twoRowTabloidEquiv` is $S_n$-equivariant. -/
@[simp]
theorem twoRowTabloidEquiv_symm_smul (n r : ℕ) (hr : 2 * r ≤ n)
    (σ : Equiv.Perm (Fin n)) (s : Set.powersetCard (Fin n) r) :
    (twoRowTabloidEquiv n r hr).symm (σ • s) = σ • (twoRowTabloidEquiv n r hr).symm s := by
  apply (twoRowTabloidEquiv n r hr).injective
  rw [twoRowTabloidEquiv_smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The index of the Young subgroup of `(n - r, r)` equals `Nat.choose n r`. -/
theorem youngSubgroup_twoRow_index (n r : ℕ) (hr : 2 * r ≤ n) :
    (TauCeti.youngSubgroup (twoRow n r hr)).index = n.choose r := by
  rw [Subgroup.index_eq_card, Nat.card_congr (twoRowTabloidEquiv n r hr), Set.powersetCard.card,
    Nat.card_fin]

end Nat.Partition

/-! ### Two-Row Permutation Modules and Subset Actions -/

namespace Rep

/-- **Two-row permutation module isomorphism**: over any commutative ring $R$, for $2r \le n$,
the Young permutation module $M^{(n - r, r)}$ is isomorphic to the permutation representation on
`Set.powersetCard (Fin n) r`. -/
noncomputable def permutationModuleTwoRowIso (R : Type*) [CommRing R] (n r : ℕ)
    (hr : 2 * r ≤ n) :
    TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n r hr) ≅
      Rep.ofMulAction R (Equiv.Perm (Fin n)) (Set.powersetCard (Fin n) r) :=
  TauCeti.ofMulActionIsoCongr R (Nat.Partition.twoRowTabloidEquiv n r hr)
    (Nat.Partition.twoRowTabloidEquiv_smul n r hr)

/-- Forward action of `Rep.permutationModuleTwoRowIso` on a tabloid basis vector. -/
@[simp]
theorem permutationModuleTwoRowIso_hom_hom_single (R : Type*) [CommRing R] (n r : ℕ)
    (hr : 2 * r ≤ n) (g : Equiv.Perm (Fin n)) (c : R) :
    (permutationModuleTwoRowIso R n r hr).hom.hom
        (MonoidAlgebra.single
          (g : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (Nat.Partition.twoRow n r hr)) c) =
      MonoidAlgebra.single (g • Nat.Partition.twoRowSubset n r (by omega)) c := by
  rw [permutationModuleTwoRowIso, TauCeti.ofMulActionIsoCongr_hom_hom_single,
    Nat.Partition.twoRowTabloidEquiv_mk]

/-- Inverse action of `Rep.permutationModuleTwoRowIso` on a subset basis vector. -/
@[simp]
theorem permutationModuleTwoRowIso_inv_hom_single (R : Type*) [CommRing R] (n r : ℕ)
    (hr : 2 * r ≤ n) (s : Set.powersetCard (Fin n) r) (c : R) :
    (permutationModuleTwoRowIso R n r hr).inv.hom (MonoidAlgebra.single s c) =
      MonoidAlgebra.single ((Nat.Partition.twoRowTabloidEquiv n r hr).symm s) c := by
  rw [permutationModuleTwoRowIso, TauCeti.ofMulActionIsoCongr_inv_hom_single]

/-- Dimension of the two-row permutation module: $\dim_R M^{(n - r, r)} = \binom{n}{r}$. -/
theorem finrank_permutationModule_twoRow (R : Type*) [CommRing R] [Nontrivial R] (n r : ℕ)
    (hr : 2 * r ≤ n) :
    Module.finrank R
        (TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n r hr)).V = n.choose r := by
  rw [TauCeti.finrank_permutationModule_eq_index, Nat.Partition.youngSubgroup_twoRow_index]

private noncomputable def powersetCardOneEquiv (n : ℕ) :
    Set.powersetCard (Fin n) 1 ≃ Fin n :=
  (Equiv.ofBijective _ (Set.powersetCard.mulActionHom_singleton_bijective
    (Equiv.Perm (Fin n)) (Fin n))).symm

private theorem powersetCardOneEquiv_smul (n : ℕ) (σ : Equiv.Perm (Fin n))
    (s : Set.powersetCard (Fin n) 1) :
    powersetCardOneEquiv n (σ • s) = σ • powersetCardOneEquiv n s := by
  set e := Equiv.ofBijective _ (Set.powersetCard.mulActionHom_singleton_bijective
    (Equiv.Perm (Fin n)) (Fin n))
  apply e.injective
  have he : ∀ g : Equiv.Perm (Fin n), ∀ x : Fin n, e (g • x) = g • e x :=
    (Set.powersetCard.mulActionHom_singleton (Equiv.Perm (Fin n)) (Fin n)).map_smul'
  change e ((powersetCardOneEquiv n) (σ • s)) = e (σ • (powersetCardOneEquiv n) s)
  rw [he, show e (powersetCardOneEquiv n (σ • s)) = σ • s from e.apply_symm_apply _,
    show e (powersetCardOneEquiv n s) = s from e.apply_symm_apply _]

/-- **Natural permutation isomorphism for $M^{(n - 1, 1)}$**: over any commutative ring $R$, for
$n \ge 2$, $M^{(n - 1, 1)}$ is isomorphic to $R[\mathrm{Fin}\,n]$. -/
noncomputable def permutationModuleTwoRowOneIso (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n 1 hn) ≅
      Rep.ofMulAction R (Equiv.Perm (Fin n)) (Fin n) :=
  (permutationModuleTwoRowIso R n 1 hn).trans
    (TauCeti.ofMulActionIsoCongr R (powersetCardOneEquiv n) (powersetCardOneEquiv_smul n))

end Rep

/-! ### Characters and Characteristic Polynomials of Two-Row Permutation Modules -/

namespace Representation

/-- Over any field $k$, the character of $M^{(n - r, r)}$ at $\sigma \in S_n$ counts the
$r$-element subsets fixed by $\sigma$. -/
theorem char_permutationModule_twoRow (k : Type*) [Field k] {n r : ℕ} (hr : 2 * r ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    (TauCeti.permutationModule (R := k) (Nat.Partition.twoRow n r hr)).ρ.character σ =
      (Nat.card {s : Set.powersetCard (Fin n) r // σ • s = s} : k) := by
  let e := Representation.equivOfIso (Rep.permutationModuleTwoRowIso k n r hr)
  rw [Representation.char_iso e, TauCeti.char_ofMulAction]

/-- **Two-row Young's rule on characters**: for every field $k$, every $2r \le n$, and every
$\sigma \in S_n$,
$$\chi_{M^{(n - r, r)}}(\sigma) = \sum_{j = 0}^r \chi^{(n - j, j)}(\sigma).$$ -/
theorem char_permutationModule_twoRow_eq_sum_spechtChar (k : Type*) [Field k] {n r : ℕ}
    (hr : 2 * r ≤ n) (σ : Equiv.Perm (Fin n)) :
    (TauCeti.permutationModule (R := k) (Nat.Partition.twoRow n r hr)).ρ.character σ =
      ∑ j : Fin (r + 1), (TauCeti.spechtChar (Nat.Partition.twoRow n j.1 (by omega)) σ : k) := by
  have hq : ((Nat.card
        {q : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (Nat.Partition.twoRow n r hr) //
          σ • q = q} : ℤ) : ℚ) =
      ((∑ j : Fin (r + 1),
        TauCeti.spechtChar (Nat.Partition.twoRow n j.1 (by omega)) σ : ℤ) : ℚ) := by
    have h1 := TauCeti.char_permutationModule (R := ℚ) (Nat.Partition.twoRow n r hr) σ
    have h2 := TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar
      (Nat.Partition.twoRow n r hr) σ
    have hsum_part : (∑ l : n.Partition,
        (TauCeti.kostkaNumber l (Nat.Partition.twoRow n r hr) : ℚ) *
          (TauCeti.spechtChar l σ : ℚ)) =
        ∑ j : Fin (r + 1),
          (TauCeti.spechtChar (Nat.Partition.twoRow n j.1 (by omega)) σ : ℚ) := by
      let f : Fin (r + 1) → n.Partition := fun j ↦ Nat.Partition.twoRow n j.1 (by omega)
      have hf_inj : Function.Injective f := fun j₁ j₂ hj ↦
        Fin.ext (Nat.Partition.twoRow_inj hj)
      have hzero : ∀ l ∈ (Finset.univ : Finset n.Partition),
          l ∉ Finset.univ.image f →
          (TauCeti.kostkaNumber l (Nat.Partition.twoRow n r hr) : ℚ) *
            (TauCeti.spechtChar l σ : ℚ) = 0 := by
        intro l _ hl
        have hnot : ¬ ∃ (j : ℕ) (hj : j ≤ r), l = Nat.Partition.twoRow n j (by omega) := by
          rintro ⟨j, hj, rfl⟩
          exact hl (Finset.mem_image.mpr ⟨⟨j, Nat.lt_succ_of_le hj⟩, Finset.mem_univ _, rfl⟩)
        rw [TauCeti.kostkaNumber_twoRow_eq_zero_of_not hr hnot, Nat.cast_zero, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) hzero,
        Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TauCeti.kostkaNumber_twoRow_of_le hr (Nat.lt_succ_iff.mp j.2), Nat.cast_one, one_mul]
    rw [h1] at h2
    push_cast
    exact h2.trans hsum_part
  have hz := Int.cast_injective (α := ℚ) hq
  have hk := congrArg (Int.cast : ℤ → k) hz
  rw [TauCeti.char_permutationModule (R := k) (Nat.Partition.twoRow n r hr) σ]
  push_cast at hk ⊢
  exact hk

/-- Over any commutative ring $R$, the characteristic polynomial of $\sigma \in S_n$ on
$M^{(n - r, r)}$ equals that of $\sigma$ acting on `Set.powersetCard (Fin n) r`. -/
theorem charpoly_permutationModule_twoRow (R : Type*) [CommRing R] {n r : ℕ} (hr : 2 * r ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n r hr)).ρ σ).charpoly =
      (Representation.ofMulAction R (Equiv.Perm (Fin n)) (Set.powersetCard (Fin n) r)
        σ).charpoly := by
  let e := Representation.equivOfIso (Rep.permutationModuleTwoRowIso R n r hr)
  have hconj : e.toLinearEquiv.conj
      ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n r hr)).ρ σ) =
      Representation.ofMulAction R (Equiv.Perm (Fin n)) (Set.powersetCard (Fin n) r) σ := by
    refine LinearMap.ext fun v ↦ ?_
    have hinter := LinearMap.congr_fun (e.isIntertwining' σ) (e.toLinearEquiv.symm v)
    simp only [LinearMap.comp_apply] at hinter
    change (e.toLinearEquiv : _ → _)
        ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n r hr)).ρ σ
          (e.toLinearEquiv.symm v)) = _
    have h1 : (e.toLinearEquiv : _ → _)
          ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n r hr)).ρ σ
            (e.toLinearEquiv.symm v)) =
        (e.toLinearMap : _ → _)
          ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n r hr)).ρ σ
            (e.toLinearEquiv.symm v)) := rfl
    have h2 : (e.toLinearMap : _ → _) (e.toLinearEquiv.symm v) = v :=
      e.toLinearEquiv.apply_symm_apply v
    rw [h1, hinter, h2]
  rw [← hconj, LinearEquiv.charpoly_conj]

/-- Over any commutative ring $R$, the characteristic polynomial of $\sigma \in S_n$ on
$M^{(n - 1, 1)}$ ($n \ge 2$) equals $\prod_{d \in \mathrm{cyc}(\sigma)} (X^d - 1)$. -/
theorem charpoly_permutationModule_twoRow_one (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n 1 hn)).ρ σ).charpoly =
      (σ.fullCycleType.map fun d ↦ Polynomial.X ^ d - 1).prod := by
  let e := Representation.equivOfIso (Rep.permutationModuleTwoRowOneIso R hn)
  have hconj : e.toLinearEquiv.conj
      ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n 1 hn)).ρ σ) =
      Representation.ofMulAction R (Equiv.Perm (Fin n)) (Fin n) σ := by
    refine LinearMap.ext fun v ↦ ?_
    have hinter := LinearMap.congr_fun (e.isIntertwining' σ) (e.toLinearEquiv.symm v)
    simp only [LinearMap.comp_apply] at hinter
    change (e.toLinearEquiv : _ → _)
        ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n 1 hn)).ρ σ
          (e.toLinearEquiv.symm v)) = _
    have h1 : (e.toLinearEquiv : _ → _)
          ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n 1 hn)).ρ σ
            (e.toLinearEquiv.symm v)) =
        (e.toLinearMap : _ → _)
          ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n 1 hn)).ρ σ
            (e.toLinearEquiv.symm v)) := rfl
    have h2 : (e.toLinearMap : _ → _) (e.toLinearEquiv.symm v) = v :=
      e.toLinearEquiv.apply_symm_apply v
    rw [h1, hinter, h2]
  rw [← LinearEquiv.charpoly_conj e.toLinearEquiv
    ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n 1 hn)).ρ σ), hconj]
  have hperm : (MulAction.toPerm σ : Equiv.Perm (Fin n)) = σ := rfl
  change (Representation.ofMulAction R (Equiv.Perm (Fin n)) (Fin n) σ).charpoly = _
  rw [Representation.charpoly_ofMulAction, hperm]

end Representation

/-! ### Bundled Direct-Sum Decompositions in `FDRep ℚ` and `FDRep ℂ` -/

namespace FDRep

open CategoryTheory Limits

private noncomputable def biprodEquivProd {k : Type*} {G : Type*} [Field k] [Monoid G]
    (X Y : FDRep k G) :
    _root_.Representation.Equiv (X ⊞ Y).ρ (_root_.Representation.prod X.ρ Y.ρ) where
  toFun v :=
    ((biprod.fst : X ⊞ Y ⟶ X).hom.hom.hom v, (biprod.snd : X ⊞ Y ⟶ Y).hom.hom.hom v)
  invFun w :=
    (biprod.inl : X ⟶ X ⊞ Y).hom.hom.hom w.1 + (biprod.inr : Y ⟶ X ⊞ Y).hom.hom.hom w.2
  map_add' v₁ v₂ := by simp
  map_smul' c v := by simp
  left_inv v := by
    change (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr :
      X ⊞ Y ⟶ X ⊞ Y).hom.hom.hom v = (𝟙 (X ⊞ Y) : X ⊞ Y ⟶ X ⊞ Y).hom.hom.hom v
    rw [biprod.total]
  right_inv w := by
    have h11 := congrArg (fun t : X ⟶ X ↦ t.hom.hom.hom w.1) (biprod.inl_fst (X := X) (Y := Y))
    have h12 := congrArg (fun t : X ⟶ Y ↦ t.hom.hom.hom w.1) (biprod.inl_snd (X := X) (Y := Y))
    have h21 := congrArg (fun t : Y ⟶ X ↦ t.hom.hom.hom w.2) (biprod.inr_fst (X := X) (Y := Y))
    have h22 := congrArg (fun t : Y ⟶ Y ↦ t.hom.hom.hom w.2) (biprod.inr_snd (X := X) (Y := Y))
    simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply, Action.id_hom,
      FGModuleCat.hom_hom_id, LinearMap.id_apply, Action.zero_hom] at h11 h12 h21 h22
    ext <;> simp_all
  isIntertwining' g := by
    refine LinearMap.ext fun v ↦ ?_
    have hf := LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biprod.fst : X ⊞ Y ⟶ X) g) v
    have hs := LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biprod.snd : X ⊞ Y ⟶ Y) g) v
    ext
    · exact hf
    · exact hs

/-- **Multiplicativity of characteristic polynomials on binary biproducts** in `FDRep k G`. -/
theorem charpoly_biprod {k : Type*} {G : Type*} [Field k] [Monoid G]
    (X Y : FDRep k G) (g : G) :
    ((X ⊞ Y).ρ g).charpoly = (X.ρ g).charpoly * (Y.ρ g).charpoly := by
  let e := biprodEquivProd X Y
  have hconj : e.toLinearEquiv.conj ((X ⊞ Y).ρ g) = (X.ρ g).prodMap (Y.ρ g) := by
    refine LinearMap.ext fun v ↦ ?_
    have hinter := LinearMap.congr_fun (e.isIntertwining' g) (e.toLinearEquiv.symm v)
    simp only [LinearMap.comp_apply] at hinter
    change (e.toLinearEquiv : _ → _) ((X ⊞ Y).ρ g (e.toLinearEquiv.symm v)) = _
    have h1 : (e.toLinearEquiv : _ → _) ((X ⊞ Y).ρ g (e.toLinearEquiv.symm v)) =
        (e.toLinearMap : _ → _) ((X ⊞ Y).ρ g (e.toLinearEquiv.symm v)) := rfl
    have h2 : (e.toLinearMap : _ → _) (e.toLinearEquiv.symm v) = v :=
      e.toLinearEquiv.apply_symm_apply v
    rw [h1, hinter, h2]
    rfl
  rw [← LinearEquiv.charpoly_conj e.toLinearEquiv ((X ⊞ Y).ρ g), hconj, LinearMap.charpoly_prodMap]

/-- Iterated binary biproduct of a nonempty finite family `Fin (m + 1) → FDRep k G`. -/
noncomputable def finBiprod {k : Type*} {G : Type*} [Field k] [Monoid G] :
    ∀ {m : ℕ}, (Fin (m + 1) → FDRep k G) → FDRep k G
  | 0, F => F 0
  | _ + 1, F => finBiprod (fun j ↦ F j.castSucc) ⊞ F (Fin.last _)

/-- Additivity of the character on `FDRep.finBiprod`. -/
theorem char_finBiprod {k : Type*} {G : Type*} [Field k] [Monoid G] :
    ∀ {m : ℕ} (F : Fin (m + 1) → FDRep k G) (g : G),
      (finBiprod F).character g = ∑ j : Fin (m + 1), (F j).character g
  | 0, F, g => by simp [finBiprod]
  | m + 1, F, g => by
    rw [finBiprod, FDRep.char_biprod, Pi.add_apply, char_finBiprod]
    exact (Fin.sum_univ_castSucc (fun j : Fin (m + 2) ↦ (F j).character g)).symm

private theorem char_permutationModuleFDRep_eq (R : Type*) [Field R] {n : ℕ} (μ : n.Partition)
    (σ : Equiv.Perm (Fin n)) :
    (TauCeti.permutationModuleFDRep (R := R) μ).character σ =
      (TauCeti.permutationModule (R := R) μ).ρ.character σ :=
  (TauCeti.char_permutationModuleFDRep μ σ).trans (TauCeti.char_permutationModule μ σ).symm

/-- **Two-row splitting $M^{(n - 2, 2)} \cong S^{(n - 2, 2)} \oplus M^{(n - 1, 1)}$ over
$\mathbb{Q}$**, for every $n \ge 4$. -/
theorem nonempty_iso_permutationModuleFDRep_twoRow_two {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℚ) (Nat.Partition.twoRow n 2 hn) ≅
      TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow n 2 hn) ⊞
        TauCeti.permutationModuleFDRep (R := ℚ) (Nat.Partition.twoRow n 1 (by omega))) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [FDRep.char_biprod, Pi.add_apply, ← TauCeti.spechtChar_cast,
    char_permutationModuleFDRep_eq, char_permutationModuleFDRep_eq,
    Representation.char_permutationModule_twoRow_eq_sum_spechtChar ℚ hn σ,
    Representation.char_permutationModule_twoRow_eq_sum_spechtChar ℚ (by omega : 2 * 1 ≤ n) σ,
    Fin.sum_univ_three, Fin.sum_univ_two]
  dsimp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  ring

/-- **Two-row splitting $M^{(n - 2, 2)} \cong S^{(n - 2, 2)} \oplus M^{(n - 1, 1)}$ over
$\mathbb{C}$**, for every $n \ge 4$. -/
theorem nonempty_iso_permutationModuleFDRep_twoRow_two_ℂ {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 2 hn) ≅
      TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 hn) ⊞
        TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 1 (by omega))) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [FDRep.char_biprod, Pi.add_apply, TauCeti.character_spechtModuleℂ_intCast,
    char_permutationModuleFDRep_eq, char_permutationModuleFDRep_eq,
    Representation.char_permutationModule_twoRow_eq_sum_spechtChar ℂ hn σ,
    Representation.char_permutationModule_twoRow_eq_sum_spechtChar ℂ (by omega : 2 * 1 ≤ n) σ,
    Fin.sum_univ_three, Fin.sum_univ_two]
  dsimp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  ring

/-- **Complex standard splitting $M^{(n - 1, 1)} \cong S^{(n - 1, 1)} \oplus S^{(n)}$**, for
every $n \ge 2$. -/
theorem nonempty_iso_permutationModuleFDRep_twoRow_one_ℂ {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 1 hn) ≅
      TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 1 hn) ⊞
        TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [FDRep.char_biprod, Pi.add_apply, TauCeti.character_spechtModuleℂ_intCast,
    TauCeti.character_spechtModuleℂ_intCast, char_permutationModuleFDRep_eq,
    Representation.char_permutationModule_twoRow_eq_sum_spechtChar ℂ hn σ, Fin.sum_univ_two]
  dsimp only [Fin.val_zero, Fin.val_one]
  rw [Nat.Partition.twoRow_zero, add_comm]

/-- **Young's rule for two-row permutation modules over $\mathbb{Q}$**: for every $2r \le n$,
$M^{(n - r, r)}$ is isomorphic to the direct sum of $S^{(n - j, j)}$ for $0 \le j \le r$. -/
theorem nonempty_iso_permutationModuleFDRep_twoRow_sum {n r : ℕ} (hr : 2 * r ≤ n) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℚ) (Nat.Partition.twoRow n r hr) ≅
      finBiprod fun j : Fin (r + 1) ↦
        TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow n j.1 (by omega))) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [char_finBiprod, char_permutationModuleFDRep_eq,
    Representation.char_permutationModule_twoRow_eq_sum_spechtChar ℚ hr σ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact TauCeti.spechtChar_cast _ _

/-- **Young's rule for two-row permutation modules over $\mathbb{C}$**: for every $2r \le n$,
$M^{(n - r, r)}$ is isomorphic to the direct sum of $S_{\mathbb{C}}^{(n - j, j)}$ for
$0 \le j \le r$. -/
theorem nonempty_iso_permutationModuleFDRep_twoRow_sum_ℂ {n r : ℕ} (hr : 2 * r ≤ n) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n r hr) ≅
      finBiprod fun j : Fin (r + 1) ↦
        TauCeti.spechtModuleℂ (Nat.Partition.twoRow n j.1 (by omega))) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [char_finBiprod, char_permutationModuleFDRep_eq,
    Representation.char_permutationModule_twoRow_eq_sum_spechtChar ℂ hr σ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.character_spechtModuleℂ_intCast]

/-- **Characteristic polynomial factorization for $(n - 2, 2)$ over $\mathbb{Q}$**: for every
$n \ge 4$ and $\sigma \in S_n$,
$$\chi_{M^{(n - 2, 2)}}(\sigma; X)
= \chi_{S^{(n - 2, 2)}}(\sigma; X) \cdot \chi_{M^{(n - 1, 1)}}(\sigma; X).$$ -/
theorem charpoly_permutationModuleFDRep_twoRow_two {n : ℕ} (hn : 4 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.permutationModuleFDRep (R := ℚ) (Nat.Partition.twoRow n 2 hn)).ρ σ).charpoly =
      ((TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow n 2 hn)).ρ σ).charpoly *
        ((TauCeti.permutationModuleFDRep (R := ℚ) (Nat.Partition.twoRow n 1 (by omega))).ρ
          σ).charpoly := by
  obtain ⟨iso⟩ := nonempty_iso_permutationModuleFDRep_twoRow_two hn
  have hconj := FDRep.Iso.conj_ρ iso σ
  have hcp := congrArg LinearMap.charpoly hconj
  rw [LinearEquiv.charpoly_conj] at hcp
  exact hcp.symm.trans (charpoly_biprod _ _ σ)

/-- **Characteristic polynomial factorization for $(n - 2, 2)$ over $\mathbb{C}$**: for every
$n \ge 4$ and $\sigma \in S_n$,
$$\chi_{M_{\mathbb{C}}^{(n - 2, 2)}}(\sigma; X)
= \chi_{S_{\mathbb{C}}^{(n - 2, 2)}}(\sigma; X) \cdot
  \chi_{M_{\mathbb{C}}^{(n - 1, 1)}}(\sigma; X).$$ -/
theorem charpoly_permutationModuleFDRep_twoRow_two_ℂ {n : ℕ} (hn : 4 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 2 hn)).ρ σ).charpoly =
      ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 hn)).ρ σ).charpoly *
        ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 1 (by omega))).ρ
          σ).charpoly := by
  obtain ⟨iso⟩ := nonempty_iso_permutationModuleFDRep_twoRow_two_ℂ hn
  have hconj := FDRep.Iso.conj_ρ iso σ
  have hcp := congrArg LinearMap.charpoly hconj
  rw [LinearEquiv.charpoly_conj] at hcp
  exact hcp.symm.trans (charpoly_biprod _ _ σ)

end FDRep

/-! ### Non-Vacuity and Sharpness Witnesses on $S_5$ -/

namespace Rep

/-- Concrete $S_5$ dimension witness: $\dim_{\mathbb{Q}} M^{(3, 2)} = \binom{5}{2} = 10$. -/
theorem finrank_permutationModule_twoRow_five_two :
    Module.finrank ℚ (TauCeti.permutationModule (R := ℚ)
      (Nat.Partition.twoRow 5 2 (by decide))).V = 10 :=
  (finrank_permutationModule_twoRow ℚ 5 2 (by decide)).trans (by decide)

end Rep

namespace FDRep

/-- Concrete $S_5$ complex splitting witness:
$M_{\mathbb{C}}^{(3, 2)} \cong S_{\mathbb{C}}^{(3, 2)} \oplus M_{\mathbb{C}}^{(4, 1)}$. -/
theorem nonempty_iso_permutationModuleFDRep_five_two_ℂ :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow 5 2 (by decide)) ≅
      TauCeti.spechtModuleℂ (Nat.Partition.twoRow 5 2 (by decide)) ⊞
        TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow 5 1 (by decide))) :=
  nonempty_iso_permutationModuleFDRep_twoRow_two_ℂ (n := 5) (by decide)

end FDRep
