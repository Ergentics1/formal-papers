/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
public import PaperLib.RingTheory.Polynomial.MultiplicityInterpolation
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nested Unshuffle Cocycles, Marcus's Sum-Determinant Formula, and Infinite Cauchy–Binet

Over arbitrary commutative rings, topological commutative rings, normed commutative rings, and
nonarchimedean (including complete ultrametric) commutative rings, this module extends
`PaperLib.LinearAlgebra.Determinant.LaplaceExpansion` and
`TauCeti.LinearAlgebra.ExteriorPower.Plucker` with five general determinant identities:

1. **Nested unshuffle sign cocycle** (`Set.powersetCard.subsetInSuperset`,
   `Set.powersetCard.sdiffInCompl`, `Set.powersetCard.sign_mul_sign_sdiff`): for nested subsets
   `I ⊆ I''` of a finite linearly ordered type `α`, sorting `I ⊔ (I'' \ I) ⊔ I''ᶜ` in two stages
   yields `sign I * sign (I'' \ I in Iᶜ) = sign I'' * sign (I in I'')`.
2. **Summed Laplace minor identity** (`Matrix.submatrixPowersetCard`,
   `Matrix.sum_powersetCard_sign_mul_det_compl_eq_choose_smul_det`): summing the signed
   `m × m` times `(n - m) × (n - m)` complementary minor products over all pairs `(I, J)` of
   `m`-subsets produces `((Fintype.card α).choose m) • A.det`.
3. **Marcus's determinant expansion of a matrix sum**
   (`Matrix.det_add_eq_sum_powersetCard_minors`): expanding `(A + B).det` over all pairs of
   equal-size subsets `(I, J)` expresses `(A + B).det` as the signed sum of
   `det A[I, J] * det B[Iᶜ, Jᶜ]`.
4. **Finite Cauchy–Binet for two and three factors and arbitrary submatrices**
   (`Matrix.det_mul_eq_sum_powersetCard_fin`, `PaperLib.Matrix.det_mul_eq_sum_powersetCard`,
   `Matrix.det_submatrixPowersetCard_mul`, `Matrix.det_mul_mul_eq_sum_powersetCard_fin`):
   matrix-level Cauchy–Binet expansions for `A * B`, `(A * B)[I, J]`, and `A * B * C` over finite
   linearly ordered middle index types.
5. **Topological, complete normed, and nonarchimedean infinite Cauchy–Binet**
   (`Matrix.infiniteMul`, `Matrix.tendsto_det_partialMul_powersetCard`,
   `Matrix.hasSum_det_of_hasSum_mul_nonarchimedean`,
   `Matrix.det_infiniteMul_eq_tsum_powersetCard_nonarchimedean`,
   `Matrix.det_infiniteMul_mul_eq_tsum_powersetCard_nonarchimedean`,
   `Matrix.det_infiniteMul_eq_tsum_powersetCard_ultrametric`,
   `Matrix.det_infiniteMul_mul_eq_tsum_powersetCard_ultrametric`,
   `Matrix.hasSum_det_of_summable_norm`,
   `Matrix.det_infiniteMul_eq_tsum_powersetCard_of_summable_norm`): infinite Cauchy–Binet over
   arbitrary linearly ordered index sets `ι` (such as `ℕ`) via sequential finite truncations in
   any topological commutative ring, unconditional `HasSum`/`tsum` convergence in nonarchimedean
   and ultrametric rings under entrywise summability of `A * B`, and unconditional convergence in
   complete normed commutative rings under entrywise norm summability.

## Main declarations

* `Set.powersetCard.subsetInSuperset`, `Set.powersetCard.sdiffInCompl`,
  `Set.powersetCard.sign_mul_sign_sdiff`
* `Matrix.submatrixPowersetCard`,
  `Matrix.sum_powersetCard_sign_mul_det_compl_eq_choose_smul_det_fin`,
  `Matrix.sum_powersetCard_sign_mul_det_compl_eq_choose_smul_det`,
  `Matrix.det_add_eq_sum_powersetCard_minors_fin`,
  `Matrix.det_add_eq_sum_powersetCard_minors`
* `Matrix.det_mul_eq_sum_powersetCard_fin`, `PaperLib.Matrix.det_mul_eq_sum_powersetCard`,
  `Matrix.det_submatrixPowersetCard_mul`, `Matrix.det_mul_mul_eq_sum_powersetCard_fin`
* `Matrix.infiniteMul`, `Matrix.tendsto_det_partialMul_powersetCard`,
  `Matrix.hasSum_det_of_hasSum_mul_nonarchimedean`,
  `Matrix.det_infiniteMul_eq_tsum_powersetCard_nonarchimedean`,
  `Matrix.det_infiniteMul_mul_eq_tsum_powersetCard_nonarchimedean`,
  `Matrix.det_infiniteMul_eq_tsum_powersetCard_ultrametric`,
  `Matrix.det_infiniteMul_mul_eq_tsum_powersetCard_ultrametric`,
  `Matrix.hasSum_det_of_summable_norm`,
  `Matrix.det_infiniteMul_eq_tsum_powersetCard_of_summable_norm`
* `Matrix.cauchyBinetWitnessA`, `Matrix.cauchyBinetWitnessB`,
  `Matrix.det_mul_cauchyBinetWitness_eq_twenty_two`
-/

public section

open Finset Filter
open scoped BigOperators Topology

/-! ### 1. Nested unshuffle sign cocycle on `Set.powersetCard` -/

namespace Set.powersetCard

section SignCocycle

variable {α : Type*} [LinearOrder α]

/-- Given `I : Set.powersetCard α m` and `I'' : Set.powersetCard α n` with `I.val ⊆ I''.val`, views
`I` as an `m`-element subset of the subtype `↥I''.val`. -/
def subsetInSuperset {m n : ℕ} (I : Set.powersetCard α m) (I'' : Set.powersetCard α n)
    (hsub : I.val ⊆ I''.val) : Set.powersetCard ↥I''.val m :=
  ⟨I''.val.attach.filter (fun x ↦ x.1 ∈ I.val), by
    have hbij : (I''.val.attach.filter (fun x ↦ x.1 ∈ I.val)).card = I.val.card := by
      refine Finset.card_bij (fun x _ ↦ x.1)
        (fun x hx ↦ (Finset.mem_filter.mp hx).2)
        (fun x₁ _ x₂ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, hsub hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hy⟩, rfl⟩)
    rw [Set.powersetCard.mem_iff, hbij, Set.powersetCard.card_eq I]⟩

@[simp]
theorem mem_subsetInSuperset_iff {m n : ℕ} (I : Set.powersetCard α m)
    (I'' : Set.powersetCard α n) (hsub : I.val ⊆ I''.val) (x : ↥I''.val) :
    x ∈ subsetInSuperset I I'' hsub ↔ x.1 ∈ I.val := by
  change x ∈ I''.val.attach.filter (fun y ↦ y.1 ∈ I.val) ↔ x.1 ∈ I.val
  simp

/-- Given `I : Set.powersetCard α m` and `I'' : Set.powersetCard α (m + m')` with `I.val ⊆ I''.val`
inside a finite type `α`, views `I'' \ I` as an `m'`-element subset of `↥(I.valᶜ)`. -/
def sdiffInCompl [Fintype α] {m m' : ℕ} (I : Set.powersetCard α m)
    (I'' : Set.powersetCard α (m + m')) (hsub : I.val ⊆ I''.val) :
    Set.powersetCard ↥(I.valᶜ) m' :=
  ⟨(I.valᶜ).attach.filter (fun x ↦ x.1 ∈ I''.val), by
    have hsdiff_card : (I''.val \ I.val).card = m' := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Set.powersetCard.card_eq I'',
        Set.powersetCard.card_eq I, Nat.add_sub_cancel_left]
    have hbij : ((I.valᶜ).attach.filter (fun x ↦ x.1 ∈ I''.val)).card =
        (I''.val \ I.val).card := by
      refine Finset.card_bij (fun x _ ↦ x.1)
        (fun x hx ↦ Finset.mem_sdiff.mpr
          ⟨(Finset.mem_filter.mp hx).2, Finset.mem_compl.mp x.2⟩)
        (fun x₁ _ x₂ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, Finset.mem_compl.mpr (Finset.mem_sdiff.mp hy).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_sdiff.mp hy).1⟩, rfl⟩)
    rw [Set.powersetCard.mem_iff, hbij, hsdiff_card]⟩

@[simp]
theorem mem_sdiffInCompl_iff [Fintype α] {m m' : ℕ} (I : Set.powersetCard α m)
    (I'' : Set.powersetCard α (m + m')) (hsub : I.val ⊆ I''.val) (x : ↥(I.valᶜ)) :
    x ∈ sdiffInCompl I I'' hsub ↔ x.1 ∈ I''.val := by
  change x ∈ (I.valᶜ).attach.filter (fun y ↦ y.1 ∈ I''.val) ↔ x.1 ∈ I''.val
  simp

private theorem orderEmbOfFin_same_eq {β : Type*} [LinearOrder β] {k : ℕ}
    {A B : Finset β} (hAB : A = B) (hA : A.card = k) (hB : B.card = k) (j : Fin k) :
    A.orderEmbOfFin hA j = B.orderEmbOfFin hB j := by
  subst hAB
  rfl

private theorem val_orderEmbOfFin_attach_filter {S T : Finset α} {k : ℕ}
    (_hsub : T ⊆ S) (hF : (S.attach.filter (fun x ↦ x.1 ∈ T)).card = k) (hT : T.card = k)
    (i : Fin k) :
    ((S.attach.filter (fun x ↦ x.1 ∈ T)).orderEmbOfFin hF i).1 = T.orderEmbOfFin hT i := by
  let emb : Fin k ↪o α :=
    ((S.attach.filter (fun x ↦ x.1 ∈ T)).orderEmbOfFin hF).trans
      (OrderEmbedding.subtype fun x ↦ x ∈ S)
  have huniq : emb = T.orderEmbOfFin hT :=
    Finset.orderEmbOfFin_unique' (f := emb) hT fun j ↦
      (Finset.mem_filter.mp
        (Finset.orderEmbOfFin_mem (S.attach.filter (fun y ↦ y.1 ∈ T)) hF j)).2
  exact congrArg (fun f : Fin k ↪o α ↦ f i) huniq

private theorem orderEmbOfFin_disjUnion_univ [Fintype α] {a b : ℕ} (hab : a + b = Fintype.card α)
    (s : Set.powersetCard α a) (t : Set.powersetCard α b) (hst : Disjoint s.val t.val) :
    (disjUnion hst).val.orderEmbOfFin (Set.powersetCard.card_eq (disjUnion hst)) =
      (Finset.univ : Finset α).orderEmbOfFin (Finset.card_univ.trans hab.symm) :=
  Finset.orderEmbOfFin_unique' (Finset.card_univ.trans hab.symm) fun _ ↦ Finset.mem_univ _

private theorem val_orderEmbOfFin_univ_coe (S : Finset α) {N : ℕ} (hS : S.card = N)
    (hU : (Finset.univ : Finset ↥S).card = N) (j : Fin N) :
    ((Finset.univ : Finset ↥S).orderEmbOfFin hU j).1 = S.orderEmbOfFin hS j := by
  have hfilter : (Finset.univ : Finset ↥S) = S.attach.filter (fun x ↦ x.1 ∈ S) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_filter, Finset.mem_attach, true_and, true_iff]
    exact x.2
  have hF : (S.attach.filter (fun x ↦ x.1 ∈ S)).card = N := hfilter ▸ hU
  have heq := orderEmbOfFin_same_eq hfilter hU hF j
  exact (congrArg Subtype.val heq).trans (val_orderEmbOfFin_attach_filter Subset.rfl hF hS j)

/-- Abstract permutation comparison for three-block unshuffles, taking opaque permutations and
enumeration functions so `whnf` never unfolds `Set.powersetCard` constructions. -/
private theorem permCongr_three_block_eq {m m' k : ℕ}
    (eR : Fin ((m + m') + k) ↪o α) (eL : Fin (m + (m' + k)) ↪o α)
    (heRL : ∀ z : Fin ((m + m') + k), eL (finCongr (Nat.add_assoc m m' k) z) = eR z)
    (f₁ : Fin m → α) (f₂ : Fin m' → α) (f₃ : Fin k → α)
    (g₁₂ : Fin (m + m') → α) (g₂₃ : Fin (m' + k) → α)
    (σ₁₂ : Equiv.Perm (Fin (m + m'))) (σ₂₃ : Equiv.Perm (Fin (m' + k)))
    (π_I'' : Equiv.Perm (Fin ((m + m') + k))) (π_I : Equiv.Perm (Fin (m + (m' + k))))
    (hπ_I'' : ∀ z, eR (π_I'' z) = Sum.elim g₁₂ f₃ (finSumFinEquiv.symm z))
    (hπ_I : ∀ z, eL (π_I z) = Sum.elim f₁ g₂₃ (finSumFinEquiv.symm z))
    (hσ₁₂ : ∀ w, g₁₂ (σ₁₂ w) = Sum.elim f₁ f₂ (finSumFinEquiv.symm w))
    (hσ₂₃ : ∀ w, g₂₃ (σ₂₃ w) = Sum.elim f₂ f₃ (finSumFinEquiv.symm w)) :
    (finCongr (Nat.add_assoc m m' k)).permCongr
        ((finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ₁₂ (Equiv.refl (Fin k)))).trans π_I'') =
      (finSumFinEquiv.permCongr (Equiv.Perm.sumCongr (Equiv.refl (Fin m)) σ₂₃)).trans π_I := by
  let cAssoc : Fin ((m + m') + k) ≃ Fin (m + (m' + k)) := finCongr (Nat.add_assoc m m' k)
  apply Equiv.Perm.ext
  intro z
  apply eL.injective
  rw [Equiv.permCongr_apply, heRL]
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective z
  rcases y with a | w
  · have hc_symm : (finCongr (Nat.add_assoc m m' k)).symm (finSumFinEquiv (Sum.inl a)) =
        finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl a))) := by
      ext; simp
    rw [hc_symm]
    simp only [Equiv.trans_apply, Equiv.permCongr_apply, finSumFinEquiv.symm_apply_apply,
      Equiv.Perm.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, hπ_I'', hπ_I, Sum.elim_inl, hσ₁₂]
  · obtain ⟨bc, rfl⟩ := finSumFinEquiv.surjective w
    rcases bc with b | c
    · have hc_symm : (finCongr (Nat.add_assoc m m' k)).symm
          (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl b)))) =
          finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr b))) := by
        ext; simp
      rw [hc_symm]
      simp only [Equiv.trans_apply, Equiv.permCongr_apply, finSumFinEquiv.symm_apply_apply,
        Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr, hπ_I'', hπ_I, Sum.elim_inl,
        Sum.elim_inr, hσ₁₂, hσ₂₃]
    · have hc_symm : (finCongr (Nat.add_assoc m m' k)).symm
          (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr c)))) =
          finSumFinEquiv (Sum.inr c) := by
        ext; simp [Nat.add_assoc]
      rw [hc_symm]
      simp only [Equiv.trans_apply, Equiv.permCongr_apply, finSumFinEquiv.symm_apply_apply,
        Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, hπ_I'', hπ_I, Sum.elim_inr,
        hσ₂₃]

/-- **Nested unshuffle sign cocycle**: for subsets `I ⊆ I''` of a finite linearly ordered type `α`
with `#I = m` and `#I'' = m + m'`, the product of unshuffle signs satisfies
`sign I * sign (sdiffInCompl I I'' hsub) = sign I'' * sign (subsetInSuperset I I'' hsub)`. -/
theorem sign_mul_sign_sdiff [Fintype α] {m m' : ℕ} (I : Set.powersetCard α m)
    (I'' : Set.powersetCard α (m + m')) (hsub : I.val ⊆ I''.val) :
    Set.powersetCard.sign I * Set.powersetCard.sign (sdiffInCompl I I'' hsub) =
      Set.powersetCard.sign I'' * Set.powersetCard.sign (subsetInSuperset I I'' hsub) := by
  have hmI'' : m + m' ≤ Fintype.card α := by
    simpa [Set.powersetCard.card_eq I''] using Finset.card_le_univ I''.val
  set k := Fintype.card α - (m + m')
  have hN_R : (m + m') + k = Fintype.card α := Nat.add_sub_of_le hmI''
  have hN_L : m + (m' + k) = Fintype.card α := by omega
  have hIc_card : (m' + k) + m = Fintype.card α := by omega
  let Ic : Set.powersetCard α (m' + k) := compl hIc_card I
  have hdisj_I : Disjoint I.val Ic.val :=
    (disjoint_iff_eq_compl (m := m) hN_L).2 ((compl hIc_card).symm_apply_apply I).symm
  have hI''c_card : k + (m + m') = Fintype.card α := by omega
  let I''c : Set.powersetCard α k := compl hI''c_card I''
  have hdisj_I'' : Disjoint I''.val I''c.val :=
    (disjoint_iff_eq_compl (m := m + m') hN_R).2 ((compl hI''c_card).symm_apply_apply I'').symm
  let u₁ : Set.powersetCard ↥I''.val m := subsetInSuperset I I'' hsub
  have hu₁₂_card : m + m' = Fintype.card ↥I''.val := by
    rw [Fintype.card_coe, Set.powersetCard.card_eq I'']
  have hu₂_card : m' + m = Fintype.card ↥I''.val := by omega
  let u₂ : Set.powersetCard ↥I''.val m' := compl hu₂_card u₁
  have hdisj_u : Disjoint u₁.val u₂.val :=
    (disjoint_iff_eq_compl (m := m) hu₁₂_card).2 ((compl hu₂_card).symm_apply_apply u₁).symm
  let v₁ : Set.powersetCard ↥(I.valᶜ) m' := sdiffInCompl I I'' hsub
  have hv₁₂_card : m' + k = Fintype.card ↥(I.valᶜ) := by
    rw [Fintype.card_coe, Finset.card_compl, Set.powersetCard.card_eq I]; omega
  have hv₂_card : k + m' = Fintype.card ↥(I.valᶜ) := by omega
  let v₂ : Set.powersetCard ↥(I.valᶜ) k := compl hv₂_card v₁
  have hdisj_v : Disjoint v₁.val v₂.val :=
    (disjoint_iff_eq_compl (m := m') hv₁₂_card).2 ((compl hv₂_card).symm_apply_apply v₁).symm
  have hsdiff_card : (I''.val \ I.val).card = m' := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Set.powersetCard.card_eq I'',
      Set.powersetCard.card_eq I, Nat.add_sub_cancel_left]
  have hu₂_filter : u₂.val = I''.val.attach.filter (fun x ↦ x.1 ∈ I''.val \ I.val) := by
    ext x
    change x ∈ (u₁.val)ᶜ ↔ x ∈ I''.val.attach.filter (fun y ↦ y.1 ∈ I''.val \ I.val)
    simp [u₁, subsetInSuperset, Finset.mem_sdiff]
  have hv₁_filter : v₁.val = (I.valᶜ).attach.filter (fun x ↦ x.1 ∈ I''.val \ I.val) := by
    ext x
    change x ∈ (I.valᶜ).attach.filter (fun y ↦ y.1 ∈ I''.val) ↔
      x ∈ (I.valᶜ).attach.filter (fun y ↦ y.1 ∈ I''.val \ I.val)
    simp [Finset.mem_sdiff, Finset.mem_compl.mp x.2]
  have hv₂_filter : v₂.val = (I.valᶜ).attach.filter (fun x ↦ x.1 ∈ I''c.val) := by
    ext x
    change x ∈ (v₁.val)ᶜ ↔ x ∈ (I.valᶜ).attach.filter (fun y ↦ y.1 ∈ (I''.val)ᶜ)
    simp [v₁, sdiffInCompl]
  let eR : Fin ((m + m') + k) ↪o α :=
    (Finset.univ : Finset α).orderEmbOfFin (Finset.card_univ.trans hN_R.symm)
  let eL : Fin (m + (m' + k)) ↪o α :=
    (Finset.univ : Finset α).orderEmbOfFin (Finset.card_univ.trans hN_L.symm)
  have heRL : ∀ z : Fin ((m + m') + k), eL (finCongr (Nat.add_assoc m m' k) z) = eR z := fun _ ↦
    Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  have hπ_I'' : ∀ z : Fin ((m + m') + k),
      eR (permOfDisjoint hdisj_I'' z) = Sum.elim
        (I''.val.orderEmbOfFin (Set.powersetCard.card_eq I''))
        (I''c.val.orderEmbOfFin (Set.powersetCard.card_eq I''c)) (finSumFinEquiv.symm z) :=
    fun z ↦ by
      have hu := orderEmbOfFin_permOfDisjoint I'' I''c hdisj_I'' z
      rwa [orderEmbOfFin_disjUnion_univ hN_R I'' I''c hdisj_I''] at hu
  have hπ_I : ∀ z : Fin (m + (m' + k)),
      eL (permOfDisjoint hdisj_I z) = Sum.elim
        (I.val.orderEmbOfFin (Set.powersetCard.card_eq I))
        (Ic.val.orderEmbOfFin (Set.powersetCard.card_eq Ic)) (finSumFinEquiv.symm z) :=
    fun z ↦ by
      have hu := orderEmbOfFin_permOfDisjoint I Ic hdisj_I z
      rwa [orderEmbOfFin_disjUnion_univ hN_L I Ic hdisj_I] at hu
  have hσ₁₂ : ∀ w : Fin (m + m'),
      I''.val.orderEmbOfFin (Set.powersetCard.card_eq I'') (permOfDisjoint hdisj_u w) =
        Sum.elim (I.val.orderEmbOfFin (Set.powersetCard.card_eq I))
          ((I''.val \ I.val).orderEmbOfFin hsdiff_card) (finSumFinEquiv.symm w) := fun w ↦ by
    have hu := congrArg Subtype.val (orderEmbOfFin_permOfDisjoint u₁ u₂ hdisj_u w)
    rw [orderEmbOfFin_disjUnion_univ hu₁₂_card u₁ u₂ hdisj_u,
      val_orderEmbOfFin_univ_coe I''.val (Set.powersetCard.card_eq I'') _
        (permOfDisjoint hdisj_u w)] at hu
    rw [hu]
    rcases finSumFinEquiv.symm w with a | b
    · exact val_orderEmbOfFin_attach_filter hsub
        (Set.powersetCard.card_eq u₁) (Set.powersetCard.card_eq I) a
    · have hF : (I''.val.attach.filter (fun x ↦ x.1 ∈ I''.val \ I.val)).card = m' :=
        hu₂_filter ▸ Set.powersetCard.card_eq u₂
      have heq := orderEmbOfFin_same_eq hu₂_filter (Set.powersetCard.card_eq u₂) hF b
      exact (congrArg Subtype.val heq).trans
        (val_orderEmbOfFin_attach_filter Finset.sdiff_subset hF hsdiff_card b)
  have hσ₂₃ : ∀ w : Fin (m' + k),
      Ic.val.orderEmbOfFin (Set.powersetCard.card_eq Ic) (permOfDisjoint hdisj_v w) =
        Sum.elim ((I''.val \ I.val).orderEmbOfFin hsdiff_card)
          (I''c.val.orderEmbOfFin (Set.powersetCard.card_eq I''c)) (finSumFinEquiv.symm w) :=
    fun w ↦ by
      have hu := congrArg Subtype.val (orderEmbOfFin_permOfDisjoint v₁ v₂ hdisj_v w)
      rw [orderEmbOfFin_disjUnion_univ hv₁₂_card v₁ v₂ hdisj_v,
        val_orderEmbOfFin_univ_coe (I.valᶜ) (Set.powersetCard.card_eq Ic) _
          (permOfDisjoint hdisj_v w)] at hu
      change (I.valᶜ).orderEmbOfFin (Set.powersetCard.card_eq Ic) (permOfDisjoint hdisj_v w) = _
      rw [hu]
      rcases finSumFinEquiv.symm w with b | c
      · have hsdiff_compl : I''.val \ I.val ⊆ I.valᶜ := fun x hx ↦
          Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
        have hF : ((I.valᶜ).attach.filter (fun x ↦ x.1 ∈ I''.val \ I.val)).card = m' :=
          hv₁_filter ▸ Set.powersetCard.card_eq v₁
        have heq := orderEmbOfFin_same_eq hv₁_filter (Set.powersetCard.card_eq v₁) hF b
        exact (congrArg Subtype.val heq).trans
          (val_orderEmbOfFin_attach_filter hsdiff_compl hF hsdiff_card b)
      · have hI''c_compl : I''c.val ⊆ I.valᶜ := Finset.compl_subset_compl.mpr hsub
        have hF : ((I.valᶜ).attach.filter (fun x ↦ x.1 ∈ I''c.val)).card = k :=
          hv₂_filter ▸ Set.powersetCard.card_eq v₂
        have heq := orderEmbOfFin_same_eq hv₂_filter (Set.powersetCard.card_eq v₂) hF c
        exact (congrArg Subtype.val heq).trans
          (val_orderEmbOfFin_attach_filter hI''c_compl hF (Set.powersetCard.card_eq I''c) c)
  have hcong := permCongr_three_block_eq eR eL heRL
    (I.val.orderEmbOfFin (Set.powersetCard.card_eq I))
    ((I''.val \ I.val).orderEmbOfFin hsdiff_card)
    (I''c.val.orderEmbOfFin (Set.powersetCard.card_eq I''c))
    (I''.val.orderEmbOfFin (Set.powersetCard.card_eq I''))
    (Ic.val.orderEmbOfFin (Set.powersetCard.card_eq Ic))
    (permOfDisjoint hdisj_u) (permOfDisjoint hdisj_v)
    (permOfDisjoint hdisj_I'') (permOfDisjoint hdisj_I)
    hπ_I'' hπ_I hσ₁₂ hσ₂₃
  have hsign_eq := congrArg Equiv.Perm.sign hcong
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_trans, Equiv.Perm.sign_trans,
    Equiv.Perm.sign_permCongr, Equiv.Perm.sign_permCongr,
    Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_sumCongr,
    Equiv.Perm.sign_refl, Equiv.Perm.sign_refl, mul_one, one_mul,
    ← sign_eq_permOfDisjoint_sign hN_R I'' I''c hdisj_I'',
    ← sign_eq_permOfDisjoint_sign hu₁₂_card u₁ u₂ hdisj_u,
    ← sign_eq_permOfDisjoint_sign hN_L I Ic hdisj_I,
    ← sign_eq_permOfDisjoint_sign hv₁₂_card v₁ v₂ hdisj_v] at hsign_eq
  exact hsign_eq.symm

end SignCocycle

end Set.powersetCard

/-! ### 2. Ordered submatrices, summed Laplace expansion, and Marcus's `det (A + B)` formula -/

namespace Matrix

section SubmatrixPowersetCard

/-- The `r × c` submatrix `A[I, J]` of `A : Matrix α β R` indexed by the increasing enumerations of
`I : Set.powersetCard α r` and `J : Set.powersetCard β c`. -/
def submatrixPowersetCard {α β R : Type*} [LinearOrder α] [LinearOrder β] {r c : ℕ}
    (A : Matrix α β R) (I : Set.powersetCard α r) (J : Set.powersetCard β c) :
    Matrix (Fin r) (Fin c) R :=
  A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm I) (Set.powersetCard.ofFinEmbEquiv.symm J)

@[simp]
theorem submatrixPowersetCard_apply {α β R : Type*} [LinearOrder α] [LinearOrder β] {r c : ℕ}
    (A : Matrix α β R) (I : Set.powersetCard α r) (J : Set.powersetCard β c)
    (i : Fin r) (j : Fin c) :
    A.submatrixPowersetCard I J i j =
      A (Set.powersetCard.ofFinEmbEquiv.symm I i) (Set.powersetCard.ofFinEmbEquiv.symm J j) := by
  rfl

@[simp]
theorem transpose_submatrixPowersetCard {α β R : Type*} [LinearOrder α] [LinearOrder β] {r c : ℕ}
    (A : Matrix α β R) (I : Set.powersetCard α r) (J : Set.powersetCard β c) :
    (A.submatrixPowersetCard I J)ᵀ = Aᵀ.submatrixPowersetCard J I := by
  rfl

@[simp]
theorem map_submatrixPowersetCard {R S : Type*} (f : R → S)
    {α β : Type*} [LinearOrder α] [LinearOrder β] {r c : ℕ}
    (A : Matrix α β R) (I : Set.powersetCard α r) (J : Set.powersetCard β c) :
    (A.submatrixPowersetCard I J).map f = (A.map f).submatrixPowersetCard I J := by
  rfl

end SubmatrixPowersetCard

section LaplaceAndMarcus

variable {R : Type*} [CommRing R]

private noncomputable def finOrderIsoOfCard {α : Type*} [LinearOrder α] [Fintype α] :
    Fin (Fintype.card α) ≃o α :=
  ((Finset.univ : Finset α).orderIsoOfFin Finset.card_univ).trans
    { toFun := Subtype.val
      invFun := fun a ↦ ⟨a, Finset.mem_univ a⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

private noncomputable def powersetCardOrderIsoEquiv {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (m : ℕ) : Set.powersetCard α m ≃ Set.powersetCard β m :=
  Set.powersetCard.ofFinEmbEquiv.symm.trans
    ({ toFun := fun f ↦ f.trans e.toOrderEmbedding
       invFun := fun g ↦ g.trans e.symm.toOrderEmbedding
       left_inv := fun f ↦ by ext i; simp
       right_inv := fun g ↦ by ext i; simp } : (Fin m ↪o α) ≃ (Fin m ↪o β)) |>.trans
    Set.powersetCard.ofFinEmbEquiv

private theorem ofFinEmbEquiv_symm_powersetCardOrderIsoEquiv {α β : Type*}
    [LinearOrder α] [LinearOrder β] (e : α ≃o β) {m : ℕ} (s : Set.powersetCard α m) (i : Fin m) :
    Set.powersetCard.ofFinEmbEquiv.symm (powersetCardOrderIsoEquiv e m s) i =
      e (Set.powersetCard.ofFinEmbEquiv.symm s i) := by
  simp [powersetCardOrderIsoEquiv]

private theorem mem_powersetCardOrderIsoEquiv_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) {m : ℕ} (s : Set.powersetCard α m) (b : β) :
    b ∈ powersetCardOrderIsoEquiv e m s ↔ e.symm b ∈ s := by
  rw [← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem,
    ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
  simp only [Set.mem_range, ofFinEmbEquiv_symm_powersetCardOrderIsoEquiv]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (e.symm_apply_eq.mpr hi.symm).symm⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, by rw [hi, OrderIso.apply_symm_apply]⟩⟩

private theorem compl_powersetCardOrderIsoEquiv {α β : Type*} [LinearOrder α] [Fintype α]
    [LinearOrder β] [Fintype β] (e : α ≃o β) {m l : ℕ} (hlm : l + m = Fintype.card α)
    (hlm' : l + m = Fintype.card β) (s : Set.powersetCard α m) :
    Set.powersetCard.compl hlm' (powersetCardOrderIsoEquiv e m s) =
      powersetCardOrderIsoEquiv e l (Set.powersetCard.compl hlm s) := by
  ext b
  rw [Set.powersetCard.mem_coe_iff, Set.powersetCard.mem_coe_iff,
    Set.powersetCard.mem_compl, mem_powersetCardOrderIsoEquiv_iff,
    mem_powersetCardOrderIsoEquiv_iff, Set.powersetCard.mem_compl]

private theorem sign_powersetCardOrderIsoEquiv {α β : Type*} [LinearOrder α] [Fintype α]
    [LinearOrder β] [Fintype β] (e : α ≃o β) {m : ℕ} (s : Set.powersetCard α m) :
    Set.powersetCard.sign (powersetCardOrderIsoEquiv e m s) = Set.powersetCard.sign s := by
  have hm : m ≤ Fintype.card α := by
    simpa [Set.powersetCard.card_eq s] using Finset.card_le_univ s.val
  set l := Fintype.card α - m
  have hml_a : m + l = Fintype.card α := Nat.add_sub_of_le hm
  have hlm_a : l + m = Fintype.card α := by omega
  have hcard_eq : Fintype.card β = Fintype.card α := Fintype.card_congr e.toEquiv.symm
  have hml_b : m + l = Fintype.card β := hcard_eq ▸ hml_a
  have hlm_b : l + m = Fintype.card β := hcard_eq ▸ hlm_a
  let t : Set.powersetCard α l := Set.powersetCard.compl hlm_a s
  have hst : Disjoint s.val t.val :=
    (Set.powersetCard.disjoint_iff_eq_compl (m := m) hml_a).2
      ((Set.powersetCard.compl hlm_a).symm_apply_apply s).symm
  let s' := powersetCardOrderIsoEquiv e m s
  let t' := powersetCardOrderIsoEquiv e l t
  have ht' : t' = Set.powersetCard.compl hlm_b s' :=
    (compl_powersetCardOrderIsoEquiv e hlm_a hlm_b s).symm
  have hst' : Disjoint s'.val t'.val := by
    rw [ht']
    exact (Set.powersetCard.disjoint_iff_eq_compl (m := m) hml_b).2
      ((Set.powersetCard.compl hlm_b).symm_apply_apply s').symm
  rw [Set.powersetCard.sign_eq_permOfDisjoint_sign hml_a s t hst,
    Set.powersetCard.sign_eq_permOfDisjoint_sign hml_b s' t' hst']
  suffices hperm : Set.powersetCard.permOfDisjoint hst' = Set.powersetCard.permOfDisjoint hst by
    rw [hperm]
  apply Equiv.Perm.ext
  intro j
  let e_u_a := (Finset.univ : Finset α).orderEmbOfFin (Finset.card_univ.trans hml_a.symm)
  let e_u_b := (Finset.univ : Finset β).orderEmbOfFin (Finset.card_univ.trans hml_b.symm)
  have heb : ∀ z : Fin (m + l), e_u_b z = e (e_u_a z) := by
    have huniq : e_u_a.trans e.toOrderEmbedding = e_u_b :=
      Finset.orderEmbOfFin_unique' (f := e_u_a.trans e.toOrderEmbedding)
        (Finset.card_univ.trans hml_b.symm) fun _ ↦ Finset.mem_univ _
    exact fun z ↦ (congrArg (fun f : Fin (m + l) ↪o β ↦ f z) huniq).symm
  apply e_u_b.injective
  have hu_b := Set.powersetCard.orderEmbOfFin_permOfDisjoint s' t' hst' j
  rw [Set.powersetCard.orderEmbOfFin_disjUnion_univ hml_b s' t' hst'] at hu_b
  have hu_a := Set.powersetCard.orderEmbOfFin_permOfDisjoint s t hst j
  rw [Set.powersetCard.orderEmbOfFin_disjUnion_univ hml_a s t hst] at hu_a
  rw [hu_b, heb, hu_a]
  rcases finSumFinEquiv.symm j with a | b
  · simp only [Sum.elim_inl, ← Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact ofFinEmbEquiv_symm_powersetCardOrderIsoEquiv e s a
  · simp only [Sum.elim_inr, ← Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact ofFinEmbEquiv_symm_powersetCardOrderIsoEquiv e t b

/-- **Summed Laplace minor expansion** (`Fin n` form): for `m ≤ n` and
`A : Matrix (Fin n) (Fin n) R`, summing `(sign I * sign J) • (det A[I, J] * det A[Iᶜ, Jᶜ])` over
all `m`-element row and column subsets `I, J` yields `(n.choose m) • A.det`. -/
theorem sum_powersetCard_sign_mul_det_compl_eq_choose_smul_det_fin {n m : ℕ}
    (hlm : (n - m) + m = Fintype.card (Fin n)) (A : Matrix (Fin n) (Fin n) R) :
    (∑ I : Set.powersetCard (Fin n) m, ∑ J : Set.powersetCard (Fin n) m,
      (Set.powersetCard.sign I * Set.powersetCard.sign J) •
        ((A.submatrixPowersetCard I J).det *
          (A.submatrixPowersetCard (Set.powersetCard.compl hlm I)
            (Set.powersetCard.compl hlm J)).det)) =
      (n.choose m) • A.det := by
  have hinner : ∀ I : Set.powersetCard (Fin n) m,
      (∑ J : Set.powersetCard (Fin n) m,
        (Set.powersetCard.sign I * Set.powersetCard.sign J) •
          ((A.submatrixPowersetCard I J).det *
            (A.submatrixPowersetCard (Set.powersetCard.compl hlm I)
              (Set.powersetCard.compl hlm J)).det)) = A.det := by
    intro I
    have heq : Set.powersetCard.sign I • A.rowMinorSum I.val (Set.powersetCard.card_eq I) =
        ∑ J : Set.powersetCard (Fin n) m,
          (Set.powersetCard.sign I * Set.powersetCard.sign J) •
            ((A.submatrixPowersetCard I J).det *
              (A.submatrixPowersetCard (Set.powersetCard.compl hlm I)
                (Set.powersetCard.compl hlm J)).det) := by
      rw [Matrix.rowMinorSum_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [smul_smul]
      rfl
    rw [← heq]
    have hlap := Matrix.det_eq_sign_mul_rowMinorSum A I.val (Set.powersetCard.card_eq I)
    have hI_eq : (⟨I.val, Set.powersetCard.card_eq I⟩ : Set.powersetCard (Fin n) m) = I :=
      Subtype.ext rfl
    rw [hI_eq] at hlap
    exact hlap.symm
  have hcard : Fintype.card (Set.powersetCard (Fin n) m) = n.choose m := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  simp only [hinner, Finset.sum_const, Finset.card_univ, hcard]

/-- **Summed Laplace minor expansion** over any finite linearly ordered index type `α`: if
`l + m = Fintype.card α`, summing `(sign I * sign J) • (det A[I, J] * det A[Iᶜ, Jᶜ])` over all
`I, J : Set.powersetCard α m` yields `((Fintype.card α).choose m) • A.det`. -/
theorem sum_powersetCard_sign_mul_det_compl_eq_choose_smul_det {α : Type*} [LinearOrder α]
    [Fintype α] {m l : ℕ} (hlm : l + m = Fintype.card α) (A : Matrix α α R) :
    (∑ I : Set.powersetCard α m, ∑ J : Set.powersetCard α m,
      (Set.powersetCard.sign I * Set.powersetCard.sign J) •
        ((A.submatrixPowersetCard I J).det *
          (A.submatrixPowersetCard (Set.powersetCard.compl hlm I)
            (Set.powersetCard.compl hlm J)).det)) =
      (Fintype.card α).choose m • A.det := by
  let e : Fin (Fintype.card α) ≃o α := finOrderIsoOfCard
  have hlm_fin : (Fintype.card α - m) + m = Fintype.card (Fin (Fintype.card α)) := by
    rw [Fintype.card_fin]; omega
  have hl_eq : Fintype.card α - m = l := by omega
  subst hl_eq
  let A' : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) R := A.submatrix e e
  have hdetA : A'.det = A.det := Matrix.det_submatrix_equiv_self e.toEquiv A
  rw [← hdetA, ← sum_powersetCard_sign_mul_det_compl_eq_choose_smul_det_fin hlm_fin A']
  rw [← (powersetCardOrderIsoEquiv e m).sum_comp]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← (powersetCardOrderIsoEquiv e m).sum_comp]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [sign_powersetCardOrderIsoEquiv e I, sign_powersetCardOrderIsoEquiv e J,
    compl_powersetCardOrderIsoEquiv e hlm_fin hlm I,
    compl_powersetCardOrderIsoEquiv e hlm_fin hlm J]
  congr 2 <;>
    (congr 1; ext i j
     simp [A', submatrixPowersetCard, ofFinEmbEquiv_symm_powersetCardOrderIsoEquiv])

/-- **Marcus's determinant formula for a sum of two matrices** (`Fin n` form): for any
`A, B : Matrix (Fin n) (Fin n) R`, `(A + B).det` equals the sum over `0 ≤ m ≤ n` and all pairs of
`m`-subsets `I, J` of `Fin n` of `(sign I * sign J) • (det A[I, J] * det B[Iᶜ, Jᶜ])`. -/
theorem det_add_eq_sum_powersetCard_minors_fin {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    (A + B).det =
      ∑ m : Fin (n + 1),
        ∑ I : Set.powersetCard (Fin n) m.val, ∑ J : Set.powersetCard (Fin n) m.val,
          (Set.powersetCard.sign I * Set.powersetCard.sign J) •
            ((A.submatrixPowersetCard I J).det *
              (B.submatrixPowersetCard
                (Set.powersetCard.compl (m := n - m.val)
                  (by rw [Fintype.card_fin]; exact Nat.sub_add_cancel (Nat.lt_succ_iff.mp m.isLt))
                    I)
                (Set.powersetCard.compl (m := n - m.val)
                  (by rw [Fintype.card_fin]; exact Nat.sub_add_cancel (Nat.lt_succ_iff.mp m.isLt))
                    J)).det) := by
  rw [Matrix.det_add_eq_sum_rowBlend A B]
  let eqv : (Σ m : Fin (n + 1), Set.powersetCard (Fin n) m.val) ≃ Finset (Fin n) :=
    { toFun := fun p ↦ p.2.val
      invFun := fun S ↦ ⟨⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩,
        ⟨S, rfl⟩⟩
      left_inv := fun ⟨⟨m, hm⟩, S⟩ ↦ by
        have hSc : S.val.card = m := Set.powersetCard.card_eq S
        ext <;> simp [hSc]
      right_inv := fun _ ↦ rfl }
  rw [← eqv.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  change (Matrix.rowBlend I.val A B).det = _
  have hlap :=
    Matrix.det_eq_sign_mul_rowMinorSum (Matrix.rowBlend I.val A B) I.val
      (Set.powersetCard.card_eq I)
  have hI_eq : (⟨I.val, Set.powersetCard.card_eq I⟩ : Set.powersetCard (Fin n) m.val) = I :=
    Subtype.ext rfl
  rw [hI_eq, Matrix.rowMinorSum_def, Finset.smul_sum] at hlap
  rw [hlap]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [smul_smul]
  refine congrArg (_ • ·) (congrArg₂ (· * ·) ?_ ?_)
  · congr 1
    ext i j
    simp only [Matrix.submatrix_apply, submatrixPowersetCard_apply,
      Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact Matrix.rowBlend_apply_of_mem A B
      (Finset.orderEmbOfFin_mem I.val (Set.powersetCard.card_eq I) i) _
  · congr 1
    ext i j
    simp only [Matrix.submatrix_apply, submatrixPowersetCard_apply,
      Set.powersetCard.ofFinEmbEquiv_symm_apply, Set.powersetCard.coe_compl]
    have hIc : I.valᶜ.card = n - m.val := by
      rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq I]
    have hi : (I.valᶜ.orderEmbOfFin hIc i) ∉ I.val :=
      Finset.mem_compl.mp (Finset.orderEmbOfFin_mem I.valᶜ hIc i)
    exact Matrix.rowBlend_apply_of_notMem A B hi _

/-- **Marcus's determinant formula for a sum of two matrices** over any finite linearly ordered
index type `α`. -/
theorem det_add_eq_sum_powersetCard_minors {α : Type*} [LinearOrder α] [Fintype α]
    (A B : Matrix α α R) :
    (A + B).det =
      ∑ m : Fin (Fintype.card α + 1),
        ∑ I : Set.powersetCard α m.val, ∑ J : Set.powersetCard α m.val,
          (Set.powersetCard.sign I * Set.powersetCard.sign J) •
            ((A.submatrixPowersetCard I J).det *
              (B.submatrixPowersetCard
                (Set.powersetCard.compl (m := Fintype.card α - m.val)
                  (Nat.sub_add_cancel (Nat.lt_succ_iff.mp m.isLt)) I)
                (Set.powersetCard.compl (m := Fintype.card α - m.val)
                  (Nat.sub_add_cancel (Nat.lt_succ_iff.mp m.isLt)) J)).det) := by
  let e : Fin (Fintype.card α) ≃o α := finOrderIsoOfCard
  have hdet : (A + B).det = ((A + B).submatrix e e).det :=
    (Matrix.det_submatrix_equiv_self e.toEquiv (A + B)).symm
  have hadd_sub : (A + B).submatrix e e = A.submatrix e e + B.submatrix e e := rfl
  rw [hdet, hadd_sub, det_add_eq_sum_powersetCard_minors_fin]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← (powersetCardOrderIsoEquiv e m.val).sum_comp]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← (powersetCardOrderIsoEquiv e m.val).sum_comp]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hlm_fin : (Fintype.card α - m.val) + m.val = Fintype.card (Fin (Fintype.card α)) := by
    rw [Fintype.card_fin]; exact Nat.sub_add_cancel (Nat.lt_succ_iff.mp m.isLt)
  have hlm_a : (Fintype.card α - m.val) + m.val = Fintype.card α :=
    Nat.sub_add_cancel (Nat.lt_succ_iff.mp m.isLt)
  rw [sign_powersetCardOrderIsoEquiv e I, sign_powersetCardOrderIsoEquiv e J,
    compl_powersetCardOrderIsoEquiv e hlm_fin hlm_a I,
    compl_powersetCardOrderIsoEquiv e hlm_fin hlm_a J]
  congr 2 <;>
    (congr 1; ext i j
     simp [submatrixPowersetCard, ofFinEmbEquiv_symm_powersetCardOrderIsoEquiv])

end LaplaceAndMarcus

/-! ### 3. Finite Cauchy–Binet for two and three factors -/

section FiniteCauchyBinet

variable {R : Type*} [CommRing R]

/-- **Finite Cauchy–Binet formula** (`Fin n × β` times `β × Fin n`): over any commutative ring `R`
and finite linearly ordered middle index type `β`, `(A * B).det` equals the sum over
`s : Set.powersetCard β n` of `det A[univ, s] * det B[s, univ]`. -/
theorem det_mul_eq_sum_powersetCard_fin {n : ℕ} {β : Type*} [LinearOrder β] [Fintype β]
    (A : Matrix (Fin n) β R) (B : Matrix β (Fin n) R) :
    (A * B).det =
      ∑ s : Set.powersetCard β n,
        (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
          (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det := by
  have hmul : A * B = Matrix.of A.row * (Matrix.of Bᵀ.row).transpose := by
    ext i j; rfl
  rw [hmul, TauCeti.det_mul_transpose_eq_sum_plucker_mul]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg₂ (· * ·) ?_ ?_
  · rw [TauCeti.plucker_apply]; rfl
  · rw [TauCeti.plucker_apply, ← Matrix.det_transpose]; rfl

/-- **Finite Cauchy–Binet formula** over any finite linearly ordered outer index type `α` and
finite linearly ordered middle index type `β`. -/
theorem _root_.PaperLib.Matrix.det_mul_eq_sum_powersetCard {α β : Type*} [LinearOrder α]
    [Fintype α] [LinearOrder β] [Fintype β] (A : Matrix α β R) (B : Matrix β α R) :
    (A * B).det =
      ∑ s : Set.powersetCard β (Fintype.card α),
        (A.submatrix ((Finset.univ : Finset α).orderEmbOfFin Finset.card_univ)
            (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
          (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
            ((Finset.univ : Finset α).orderEmbOfFin Finset.card_univ)).det := by
  let e : Fin (Fintype.card α) ≃ α := finOrderIsoOfCard.toEquiv
  have hsub : (A * B).submatrix e e = A.submatrix e id * B.submatrix id e := by
    ext i j; simp [Matrix.mul_apply]
  rw [← Matrix.det_submatrix_equiv_self e (A * B), hsub, det_mul_eq_sum_powersetCard_fin]
  rfl

/-- **Submatrix Cauchy–Binet formula**: for any `k`-element row subset `I` of `α` and `k`-element
column subset `J` of `γ`, the `(I, J)`-minor of `A * B` expands over `s : Set.powersetCard β k`. -/
theorem det_submatrixPowersetCard_mul {α β γ : Type*} [LinearOrder α] [LinearOrder β] [Fintype β]
    [LinearOrder γ] {k : ℕ} (A : Matrix α β R) (B : Matrix β γ R)
    (I : Set.powersetCard α k) (J : Set.powersetCard γ k) :
    ((A * B).submatrixPowersetCard I J).det =
      ∑ s : Set.powersetCard β k,
        (A.submatrixPowersetCard I s).det * (B.submatrixPowersetCard s J).det := by
  have hmul : (A * B).submatrixPowersetCard I J =
      A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm I) id *
        B.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm J) := by
    ext i j; simp [submatrixPowersetCard, Matrix.mul_apply]
  rw [hmul, det_mul_eq_sum_powersetCard_fin]
  rfl

/-- **Triple-product finite Cauchy–Binet formula**: for `A : Matrix (Fin n) β R`,
`B : Matrix β γ R`, and `C : Matrix γ (Fin n) R` over finite linearly ordered types `β, γ`,
`(A * B * C).det` expands over `(s, t) ∈ Set.powersetCard β n × Set.powersetCard γ n`. -/
theorem det_mul_mul_eq_sum_powersetCard_fin {n : ℕ} {β γ : Type*} [LinearOrder β] [Fintype β]
    [LinearOrder γ] [Fintype γ] (A : Matrix (Fin n) β R) (B : Matrix β γ R)
    (C : Matrix γ (Fin n) R) :
    (A * B * C).det =
      ∑ s : Set.powersetCard β n, ∑ t : Set.powersetCard γ n,
        (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
          (B.submatrixPowersetCard s t).det *
          (C.submatrix (Set.powersetCard.ofFinEmbEquiv.symm t) id).det := by
  rw [Matrix.mul_assoc, det_mul_eq_sum_powersetCard_fin A (B * C)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hBC : (B * C).submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id =
      B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id * C := by
    ext i j; simp [Matrix.mul_apply]
  rw [hBC, det_mul_eq_sum_powersetCard_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mul_assoc]
  rfl

end FiniteCauchyBinet

/-! ### 4. Topological, complete normed, and nonarchimedean infinite Cauchy–Binet -/

section InfiniteCauchyBinet

/-- Entrywise infinite matrix product `(infiniteMul A B)_{i, k} = ∑' j : ι, A i j * B j k` over an
arbitrary index type `ι` in a topological semiring `R`. -/
noncomputable def infiniteMul {α ι γ R : Type*} [Mul R] [AddCommMonoid R] [TopologicalSpace R]
    (A : Matrix α ι R) (B : Matrix ι γ R) : Matrix α γ R :=
  Matrix.of fun i k ↦ ∑' j : ι, A i j * B j k

@[simp]
theorem infiniteMul_apply {α ι γ R : Type*} [Mul R] [AddCommMonoid R] [TopologicalSpace R]
    (A : Matrix α ι R) (B : Matrix ι γ R) (i : α) (k : γ) :
    infiniteMul A B i k = ∑' j : ι, A i j * B j k := by
  rfl

/-- **Sequential topological-ring Cauchy–Binet**: over any topological commutative ring `R`, if the
partial matrix products `∑_{j < N} A i j * B j k` converge to `M i k` as `N → ∞`, then the finite
Cauchy–Binet minor sums over `n`-subsets of `Fin N` converge to `M.det`. -/
theorem tendsto_det_partialMul_powersetCard {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {n : ℕ} (A : Matrix (Fin n) ℕ R) (B : Matrix ℕ (Fin n) R)
    (M : Matrix (Fin n) (Fin n) R)
    (hconv : ∀ i k : Fin n,
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, A i j * B j k) atTop (𝓝 (M i k))) :
    Tendsto
      (fun N : ℕ ↦
        ∑ s : Set.powersetCard (Fin N) n,
          (A.submatrix id (Fin.val ∘ Set.powersetCard.ofFinEmbEquiv.symm s)).det *
            (B.submatrix (Fin.val ∘ Set.powersetCard.ofFinEmbEquiv.symm s) id).det)
      atTop (𝓝 M.det) := by
  let P : ℕ → Matrix (Fin n) (Fin n) R :=
    fun N ↦ A.submatrix id (Fin.val : Fin N → ℕ) * B.submatrix (Fin.val : Fin N → ℕ) id
  have hP_entry : ∀ (N : ℕ) (i k : Fin n),
      P N i k = ∑ j ∈ Finset.range N, A i j * B j k := fun N i k ↦ by
    change ∑ j : Fin N, A i j.val * B j.val k = ∑ j ∈ Finset.range N, A i j * B j k
    exact Fin.sum_univ_eq_sum_range (fun j ↦ A i j * B j k) N
  have hP_tendsto : Tendsto P atTop (𝓝 M) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun k ↦
      (hconv i k).congr fun N ↦ (hP_entry N i k).symm
  have hdet_tendsto : Tendsto (fun N ↦ (P N).det) atTop (𝓝 M.det) :=
    (continuous_id.matrix_det.tendsto M).comp hP_tendsto
  refine hdet_tendsto.congr fun N ↦ ?_
  dsimp only [P]
  rw [det_mul_eq_sum_powersetCard_fin]
  rfl

/-- Canonical bijection between pairs `(s, τ) ∈ Set.powersetCard ι n × Perm (Fin n)` and injective
tuples `v : Fin n → ι` over any linearly ordered type `ι`. -/
private noncomputable def powersetCardPermEquivInj {ι : Type*} [LinearOrder ι] (n : ℕ) :
    Set.powersetCard ι n × Equiv.Perm (Fin n) ≃ {v : Fin n → ι // Function.Injective v} where
  toFun p :=
    ⟨Set.powersetCard.ofFinEmbEquiv.symm p.1 ∘ p.2,
      (Set.powersetCard.ofFinEmbEquiv.symm p.1).injective.comp p.2.injective⟩
  invFun v :=
    let s : Set.powersetCard ι n := Set.powersetCard.ofFinEmb n ι ⟨v.1, v.2⟩
    let f : Fin n → Fin n := fun i ↦
      (Set.powersetCard.orderIsoOfFin s).symm
        ⟨v.1 i, (Set.powersetCard.mem_ofFinEmb_iff_mem_range n ι ⟨v.1, v.2⟩ (v.1 i)).mpr ⟨i, rfl⟩⟩
    have hf : Function.Injective f := fun i₁ i₂ h ↦
      v.2 (congrArg Subtype.val ((Set.powersetCard.orderIsoOfFin s).symm.injective h))
    (s, Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf))
  left_inv := fun ⟨s, τ⟩ ↦ by
    set v : Fin n → ι := Set.powersetCard.ofFinEmbEquiv.symm s ∘ τ
    have hv : Function.Injective v :=
      (Set.powersetCard.ofFinEmbEquiv.symm s).injective.comp τ.injective
    let s' : Set.powersetCard ι n := Set.powersetCard.ofFinEmb n ι ⟨v, hv⟩
    have hs_eq : s' = s := by
      ext x
      rw [Set.powersetCard.mem_coe_iff, Set.powersetCard.mem_coe_iff,
        Set.powersetCard.mem_ofFinEmb_iff_mem_range,
        ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨τ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨τ.symm j, by simp [v, hj]⟩⟩
    refine Prod.ext hs_eq ?_
    apply Equiv.Perm.ext
    intro i
    apply (Set.powersetCard.ofFinEmbEquiv.symm s).injective
    let j₀ : Fin n :=
      (Set.powersetCard.orderIsoOfFin s').symm
        ⟨v i, (Set.powersetCard.mem_ofFinEmb_iff_mem_range n ι ⟨v, hv⟩ (v i)).mpr ⟨i, rfl⟩⟩
    have happ : Set.powersetCard.ofFinEmbEquiv.symm s' j₀ = v i :=
      congrArg Subtype.val ((Set.powersetCard.orderIsoOfFin s').apply_symm_apply _)
    have hord_eq : Set.powersetCard.ofFinEmbEquiv.symm s j₀ =
        Set.powersetCard.ofFinEmbEquiv.symm s' j₀ :=
      congrArg (fun t ↦ Set.powersetCard.ofFinEmbEquiv.symm t j₀) hs_eq.symm
    exact hord_eq.trans happ
  right_inv := fun ⟨v, hv⟩ ↦ by
    ext i
    let s := Set.powersetCard.ofFinEmb n ι ⟨v, hv⟩
    exact congrArg Subtype.val ((Set.powersetCard.orderIsoOfFin s).apply_symm_apply
      ⟨v i, (Set.powersetCard.mem_ofFinEmb_iff_mem_range n ι ⟨v, hv⟩ (v i)).mpr ⟨i, rfl⟩⟩)

@[simp]
private theorem coe_powersetCardPermEquivInj_apply {ι : Type*} [LinearOrder ι] (n : ℕ)
    (p : Set.powersetCard ι n × Equiv.Perm (Fin n)) :
    ((powersetCardPermEquivInj n p) : Fin n → ι) =
      Set.powersetCard.ofFinEmbEquiv.symm p.1 ∘ p.2 :=
  rfl

private theorem det_mul_prod_eq_leibniz_sum {R ι : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) ι R) (B : Matrix ι (Fin n) R) (v : Fin n → ι) :
    (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, (A (σ i) (v i) * B (v i) i)) =
      (A.submatrix id v).det * ∏ i : Fin n, B (v i) i := by
  rw [Matrix.det_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.prod_mul_distrib, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
  simp only [Matrix.submatrix_apply, id_eq]
  ring

private theorem sum_perm_fib_eq_minor_prod {R ι : Type*} [CommRing R] [LinearOrder ι] {n : ℕ}
    (A : Matrix (Fin n) ι R) (B : Matrix ι (Fin n) R) (s : Set.powersetCard ι n) :
    (∑ τ : Equiv.Perm (Fin n),
      (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s ∘ τ)).det *
        ∏ i : Fin n, B (Set.powersetCard.ofFinEmbEquiv.symm s (τ i)) i) =
      (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
        (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det := by
  rw [Matrix.det_apply (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hsub : A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s ∘ τ) =
      (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).submatrix id τ := rfl
  rw [hsub, Matrix.det_permute', Units.smul_def]
  simp only [Matrix.submatrix_apply, id_eq, zsmul_eq_mul]
  ring

private noncomputable def consTupleEquiv (ι : Type*) (m : ℕ) :
    ι × (Fin m → ι) ≃ (Fin (m + 1) → ι) where
  toFun p := @Fin.cons m (fun _ ↦ ι) p.1 p.2
  invFun v := (v 0, Fin.tail v)
  left_inv := fun ⟨x, w⟩ ↦ by dsimp; rw [Fin.cons_zero, Fin.tail_cons]
  right_inv v := Fin.cons_self_tail v

@[simp]
private theorem consTupleEquiv_apply (ι : Type*) (m : ℕ) (p : ι × (Fin m → ι)) :
    consTupleEquiv ι m p = @Fin.cons m (fun _ ↦ ι) p.1 p.2 :=
  rfl

attribute [irreducible] powersetCardPermEquivInj consTupleEquiv

private theorem hasSum_fin_zero_prod {R ι : Type*} [CommRing R] [TopologicalSpace R] :
    HasSum (fun _ : Fin 0 → ι ↦ (1 : R)) 1 := by
  have h := hasSum_fintype (fun _ : Fin 0 → ι ↦ (1 : R))
  have hsum : (∑ _ : Fin 0 → ι, (1 : R)) = 1 := by
    have huniv : (Finset.univ : Finset (Fin 0 → ι)) = {default} := by
      ext v; simp [Subsingleton.elim v default]
    rw [huniv, Finset.sum_singleton]
  rwa [hsum] at h

private theorem hasSum_fintype_prod_nonarchimedean {R ι : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] {m : ℕ} (f : Fin m → ι → R) (c : Fin m → R)
    (hf : ∀ a : Fin m, HasSum (f a) (c a)) :
    HasSum (fun v : Fin m → ι ↦ ∏ a : Fin m, f a (v a)) (∏ a : Fin m, c a) := by
  induction m with
  | zero =>
      simpa only [Fin.prod_univ_zero] using (hasSum_fin_zero_prod (R := R) (ι := ι))
  | succ m ih =>
      have ih_step := ih (fun a : Fin m ↦ f a.succ) (fun a : Fin m ↦ c a.succ) (fun a ↦ hf a.succ)
      have hmul := (hf 0).mul_of_nonarchimedean ih_step
      rw [Fin.prod_univ_succ, ← (consTupleEquiv ι m).hasSum_iff]
      refine hmul.congr_fun fun p ↦ ?_
      simp only [Function.comp_apply, consTupleEquiv_apply]
      exact Fin.prod_univ_succ (fun a : Fin (m + 1) ↦ f a (@Fin.cons m (fun _ ↦ ι) p.1 p.2 a))

/-- **Nonarchimedean infinite Cauchy–Binet (`HasSum` form)**: over any nonarchimedean topological
commutative ring `R` and linearly ordered index type `ι`, if `∑_j A i j * B j k` has unconditional
sum `M i k` for every `i, k : Fin n`, then the minor products `det A[univ, s] * det B[s, univ]`
have unconditional sum `M.det` over `s : Set.powersetCard ι n`. -/
theorem hasSum_det_of_hasSum_mul_nonarchimedean {R ι : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [LinearOrder ι] {n : ℕ}
    (A : Matrix (Fin n) ι R) (B : Matrix ι (Fin n) R) (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ i k : Fin n, HasSum (fun j : ι ↦ A i j * B j k) (M i k)) :
    HasSum
      (fun s : Set.powersetCard ι n ↦
        (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
          (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det)
      M.det := by
  have hsigma : ∀ σ : Equiv.Perm (Fin n),
      HasSum (fun v : Fin n → ι ↦ Equiv.Perm.sign σ • ∏ i : Fin n, (A (σ i) (v i) * B (v i) i))
        (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i) := fun σ ↦ by
    have hprod := hasSum_fintype_prod_nonarchimedean
      (fun i j ↦ A (σ i) j * B j i) (fun i ↦ M (σ i) i) (fun i ↦ hM (σ i) i)
    simpa only [Units.smul_def, zsmul_eq_mul] using hprod.mul_left ((Equiv.Perm.sign σ : ℤ) : R)
  have htot : HasSum
      (fun v : Fin n → ι ↦ (A.submatrix id v).det * ∏ i : Fin n, B (v i) i) M.det := by
    have hs := hasSum_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      fun σ _ ↦ hsigma σ
    rw [← Matrix.det_apply] at hs
    exact hs.congr_fun fun v ↦ (det_mul_prod_eq_leibniz_sum A B v).symm
  have hinj : HasSum
      (fun v : {v : Fin n → ι // Function.Injective v} ↦
        (A.submatrix id v.1).det * ∏ i : Fin n, B (v.1 i) i) M.det := by
    refine (Function.Injective.hasSum_iff Subtype.val_injective ?_).mpr htot
    intro v hv_not_mem
    have hnot_inj : ¬ Function.Injective v := fun hv ↦ hv_not_mem ⟨⟨v, hv⟩, rfl⟩
    obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hnot_inj
    have hdet0 : (A.submatrix id v).det = 0 :=
      Matrix.det_zero_of_column_eq hij_ne (fun r ↦ by simp [hij_eq])
    rw [hdet0, zero_mul]
  have hprod_equiv : HasSum
      (fun p : Set.powersetCard ι n × Equiv.Perm (Fin n) ↦
        (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm p.1 ∘ p.2)).det *
          ∏ i : Fin n, B (Set.powersetCard.ofFinEmbEquiv.symm p.1 (p.2 i)) i) M.det := by
    refine ((powersetCardPermEquivInj n).hasSum_iff.mpr hinj).congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, coe_powersetCardPermEquivInj_apply]
  refine hprod_equiv.prod_fiberwise fun s ↦ ?_
  rw [← sum_perm_fib_eq_minor_prod A B s]
  exact hasSum_fintype _

/-- **Nonarchimedean infinite Cauchy–Binet (`tsum` form)**: in a `T0` nonarchimedean topological
commutative ring `R`, entrywise summability of `A * B` implies summability of the minor products
and `(infiniteMul A B).det = ∑' s, det A[univ, s] * det B[s, univ]`. -/
theorem det_infiniteMul_eq_tsum_powersetCard_nonarchimedean {R ι : Type*} [CommRing R]
    [UniformSpace R] [IsUniformAddGroup R] [NonarchimedeanRing R] [T0Space R] [LinearOrder ι]
    {n : ℕ} (A : Matrix (Fin n) ι R) (B : Matrix ι (Fin n) R)
    (hAB : ∀ i k : Fin n, Summable fun j : ι ↦ A i j * B j k) :
    Summable
        (fun s : Set.powersetCard ι n ↦
          (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
            (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det) ∧
      (infiniteMul A B).det =
        ∑' s : Set.powersetCard ι n,
          (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
            (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det := by
  have hhas := hasSum_det_of_hasSum_mul_nonarchimedean A B (infiniteMul A B)
    fun i k ↦ (hAB i k).hasSum
  exact ⟨hhas.summable, hhas.tsum_eq.symm⟩

/-- **Nonarchimedean triple-product infinite Cauchy–Binet**: if `B * C` is entrywise summable and
`A * (B * C)` is entrywise summable, then `(infiniteMul A (infiniteMul B C)).det` expands as the
iterated `tsum` over `s : Set.powersetCard ι n` and `t : Set.powersetCard κ n`. -/
theorem det_infiniteMul_mul_eq_tsum_powersetCard_nonarchimedean {R ι κ : Type*} [CommRing R]
    [UniformSpace R] [IsUniformAddGroup R] [NonarchimedeanRing R] [T0Space R]
    [LinearOrder ι] [LinearOrder κ] {n : ℕ}
    (A : Matrix (Fin n) ι R) (B : Matrix ι κ R) (C : Matrix κ (Fin n) R)
    (hBC : ∀ (r : ι) (k : Fin n), Summable fun q : κ ↦ B r q * C q k)
    (hABC : ∀ i k : Fin n, Summable fun r : ι ↦ A i r * infiniteMul B C r k) :
    (infiniteMul A (infiniteMul B C)).det =
      ∑' s : Set.powersetCard ι n, ∑' t : Set.powersetCard κ n,
        (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
          (B.submatrixPowersetCard s t).det *
          (C.submatrix (Set.powersetCard.ofFinEmbEquiv.symm t) id).det := by
  rw [(det_infiniteMul_eq_tsum_powersetCard_nonarchimedean A (infiniteMul B C) hABC).2]
  refine tsum_congr fun s ↦ ?_
  have hsubBC : (infiniteMul B C).submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id =
      infiniteMul (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id) C := rfl
  have hinner := hasSum_det_of_hasSum_mul_nonarchimedean
    (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id) C
    (infiniteMul (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id) C)
    fun i k ↦ (hBC (Set.powersetCard.ofFinEmbEquiv.symm s i) k).hasSum
  have hmul_left := hinner.mul_left (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det
  rw [hsubBC, ← hmul_left.tsum_eq]
  refine tsum_congr fun t ↦ ?_
  rw [mul_assoc]
  rfl

/-- **Ultrametric infinite Cauchy–Binet**: specialization of
`det_infiniteMul_eq_tsum_powersetCard_nonarchimedean` to any ultrametric normed commutative ring
(such as `ℤ_[p]`, `ℚ_[p]`, `ℂ_[p]`, or Tate algebras). -/
theorem det_infiniteMul_eq_tsum_powersetCard_ultrametric {R ι : Type*} [NormedCommRing R]
    [IsUltrametricDist R] [LinearOrder ι] {n : ℕ}
    (A : Matrix (Fin n) ι R) (B : Matrix ι (Fin n) R)
    (hAB : ∀ i k : Fin n, Summable fun j : ι ↦ A i j * B j k) :
    Summable
        (fun s : Set.powersetCard ι n ↦
          (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
            (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det) ∧
      (infiniteMul A B).det =
        ∑' s : Set.powersetCard ι n,
          (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
            (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det :=
  det_infiniteMul_eq_tsum_powersetCard_nonarchimedean A B hAB

/-- **Ultrametric triple-product infinite Cauchy–Binet** over any ultrametric normed commutative
ring. -/
theorem det_infiniteMul_mul_eq_tsum_powersetCard_ultrametric {R ι κ : Type*} [NormedCommRing R]
    [IsUltrametricDist R] [LinearOrder ι] [LinearOrder κ] {n : ℕ}
    (A : Matrix (Fin n) ι R) (B : Matrix ι κ R) (C : Matrix κ (Fin n) R)
    (hBC : ∀ (r : ι) (k : Fin n), Summable fun q : κ ↦ B r q * C q k)
    (hABC : ∀ i k : Fin n, Summable fun r : ι ↦ A i r * infiniteMul B C r k) :
    (infiniteMul A (infiniteMul B C)).det =
      ∑' s : Set.powersetCard ι n, ∑' t : Set.powersetCard κ n,
        (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
          (B.submatrixPowersetCard s t).det *
          (C.submatrix (Set.powersetCard.ofFinEmbEquiv.symm t) id).det :=
  det_infiniteMul_mul_eq_tsum_powersetCard_nonarchimedean A B C hBC hABC

private theorem hasSum_fintype_prod_of_summable_norm {R ι : Type*} [NormedCommRing R]
    [CompleteSpace R] {m : ℕ} (f : Fin m → ι → R)
    (hf : ∀ a : Fin m, Summable fun j : ι ↦ ‖f a j‖) :
    (Summable fun v : Fin m → ι ↦ ‖∏ a : Fin m, f a (v a)‖) ∧
      HasSum (fun v : Fin m → ι ↦ ∏ a : Fin m, f a (v a)) (∏ a : Fin m, ∑' j : ι, f a j) := by
  induction m with
  | zero =>
      exact ⟨(hasSum_fintype _).summable, by
        simpa only [Fin.prod_univ_zero] using (hasSum_fin_zero_prod (R := R) (ι := ι))⟩
  | succ m ih =>
      obtain ⟨ih_norm, ih_has⟩ := ih (fun a : Fin m ↦ f a.succ) (fun a ↦ hf a.succ)
      have h0_norm : Summable fun j : ι ↦ ‖f 0 j‖ := hf 0
      have hmul_norm : Summable fun p : ι × (Fin m → ι) ↦
          ‖f 0 p.1 * ∏ a : Fin m, f a.succ (p.2 a)‖ :=
        Summable.mul_norm (R := R) (f := f 0)
          (g := fun v : Fin m → ι ↦ ∏ a : Fin m, f a.succ (v a)) h0_norm ih_norm
      have hmul_has : HasSum
          (fun p : ι × (Fin m → ι) ↦ f 0 p.1 * ∏ a : Fin m, f a.succ (p.2 a))
          ((∑' j : ι, f 0 j) * ∏ a : Fin m, ∑' j : ι, f a.succ j) :=
        (Summable.of_norm (E := R) h0_norm).hasSum.mul ih_has
          (Summable.of_norm (E := R) hmul_norm)
      refine ⟨?_, ?_⟩
      · rw [← (consTupleEquiv ι m).summable_iff]
        refine hmul_norm.congr fun p ↦ ?_
        simp only [Function.comp_apply, consTupleEquiv_apply]
        exact (congrArg Norm.norm
          (Fin.prod_univ_succ (fun a : Fin (m + 1) ↦ f a (@Fin.cons m (fun _ ↦ ι) p.1 p.2 a)))).symm
      · rw [Fin.prod_univ_succ, ← (consTupleEquiv ι m).hasSum_iff]
        refine hmul_has.congr_fun fun p ↦ ?_
        simp only [Function.comp_apply, consTupleEquiv_apply]
        exact Fin.prod_univ_succ (fun a : Fin (m + 1) ↦ f a (@Fin.cons m (fun _ ↦ ι) p.1 p.2 a))

/-- **Complete normed-ring infinite Cauchy–Binet (`HasSum` form)**: over any complete normed
commutative ring `R` (including `ℝ`, `ℂ`, Banach algebras, and `p`-adic fields), if
`∑_j ‖A i j * B j k‖ < ∞` for all `i, k : Fin n`, then the minor products converge unconditionally
to `(infiniteMul A B).det`. -/
theorem hasSum_det_of_summable_norm {R ι : Type*} [NormedCommRing R] [CompleteSpace R]
    [LinearOrder ι] {n : ℕ} (A : Matrix (Fin n) ι R) (B : Matrix ι (Fin n) R)
    (hAB : ∀ i k : Fin n, Summable fun j : ι ↦ ‖A i j * B j k‖) :
    HasSum
      (fun s : Set.powersetCard ι n ↦
        (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
          (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det)
      (infiniteMul A B).det := by
  have hsigma : ∀ σ : Equiv.Perm (Fin n),
      HasSum (fun v : Fin n → ι ↦ Equiv.Perm.sign σ • ∏ i : Fin n, (A (σ i) (v i) * B (v i) i))
        (Equiv.Perm.sign σ • ∏ i : Fin n, infiniteMul A B (σ i) i) := fun σ ↦ by
    have hprod := (hasSum_fintype_prod_of_summable_norm
      (fun i j ↦ A (σ i) j * B j i) (fun i ↦ hAB (σ i) i)).2
    simpa only [Units.smul_def, zsmul_eq_mul, infiniteMul_apply] using
      hprod.mul_left ((Equiv.Perm.sign σ : ℤ) : R)
  have htot : HasSum
      (fun v : Fin n → ι ↦ (A.submatrix id v).det * ∏ i : Fin n, B (v i) i)
      (infiniteMul A B).det := by
    have hs := hasSum_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      fun σ _ ↦ hsigma σ
    rw [← Matrix.det_apply] at hs
    exact hs.congr_fun fun v ↦ (det_mul_prod_eq_leibniz_sum A B v).symm
  have hinj : HasSum
      (fun v : {v : Fin n → ι // Function.Injective v} ↦
        (A.submatrix id v.1).det * ∏ i : Fin n, B (v.1 i) i) (infiniteMul A B).det := by
    refine (Function.Injective.hasSum_iff Subtype.val_injective ?_).mpr htot
    intro v hv_not_mem
    have hnot_inj : ¬ Function.Injective v := fun hv ↦ hv_not_mem ⟨⟨v, hv⟩, rfl⟩
    obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hnot_inj
    have hdet0 : (A.submatrix id v).det = 0 :=
      Matrix.det_zero_of_column_eq hij_ne (fun r ↦ by simp [hij_eq])
    rw [hdet0, zero_mul]
  have hprod_equiv : HasSum
      (fun p : Set.powersetCard ι n × Equiv.Perm (Fin n) ↦
        (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm p.1 ∘ p.2)).det *
          ∏ i : Fin n, B (Set.powersetCard.ofFinEmbEquiv.symm p.1 (p.2 i)) i)
      (infiniteMul A B).det := by
    refine ((powersetCardPermEquivInj n).hasSum_iff.mpr hinj).congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, coe_powersetCardPermEquivInj_apply]
  refine hprod_equiv.prod_fiberwise fun s ↦ ?_
  rw [← sum_perm_fib_eq_minor_prod A B s]
  exact hasSum_fintype _

/-- **Complete normed-ring infinite Cauchy–Binet (`tsum` form)**. -/
theorem det_infiniteMul_eq_tsum_powersetCard_of_summable_norm {R ι : Type*} [NormedCommRing R]
    [CompleteSpace R] [LinearOrder ι] {n : ℕ} (A : Matrix (Fin n) ι R) (B : Matrix ι (Fin n) R)
    (hAB : ∀ i k : Fin n, Summable fun j : ι ↦ ‖A i j * B j k‖) :
    Summable
        (fun s : Set.powersetCard ι n ↦
          (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
            (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det) ∧
      (infiniteMul A B).det =
        ∑' s : Set.powersetCard ι n,
          (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
            (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det := by
  have hhas := hasSum_det_of_summable_norm A B hAB
  exact ⟨hhas.summable, hhas.tsum_eq.symm⟩

end InfiniteCauchyBinet

/-! ### 5. Concrete non-vacuity witness -/

section Witness

/-- Concrete `2 × 3` integer matrix `[[1, 2, 1], [0, 1, 3]]` for non-vacuity verification of
rectangular Cauchy–Binet. -/
def cauchyBinetWitnessA : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of ![![1, 2, 1], ![0, 1, 3]]

/-- Concrete `3 × 2` integer matrix `[[1, 0], [2, 1], [1, 2]]`. -/
def cauchyBinetWitnessB : Matrix (Fin 3) (Fin 2) ℤ :=
  Matrix.of ![![1, 0], ![2, 1], ![1, 2]]

/-- Explicit evaluation verifying that `det (cauchyBinetWitnessA * cauchyBinetWitnessB) = 22`
equals the sum of its three `2 × 2` minor products `1 * 1 + 3 * 2 + 5 * 3 = 22`. -/
theorem det_mul_cauchyBinetWitness_eq_twenty_two :
    (∑ s : Set.powersetCard (Fin 3) 2,
      (cauchyBinetWitnessA.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
        (cauchyBinetWitnessB.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det) = 22 := by
  rw [← det_mul_eq_sum_powersetCard_fin, Matrix.det_fin_two]
  simp [cauchyBinetWitnessA, cauchyBinetWitnessB, Matrix.mul_apply, Fin.sum_univ_three]

end Witness

end Matrix
