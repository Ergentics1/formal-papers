/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIISplit
public import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIInftyPartition

import PaperLib.Analysis.OperatorAlgebraClassification.StateStandardForm

/-!
# Projection Structure in Separable Type III Factors

This module establishes foundational Murray–von Neumann projection properties for separable
concrete von Neumann algebras `M` with `NoTracialCorner M` (or no nonzero abelian projections):
* Absence of nonzero abelian projections (`no_abelian_of_noTracialCorner`),
* Exact projection halving and dyadic partitions without assuming a trace
  (`exists_halving_of_no_abelian`, `exists_dyadic_partition_no_abelian`),
* Inheritance of `NoTracialCorner` by corner algebras (`noTracialCorner_corner`),
* Dyadic partial sums (`dyadicSum`), dyadic counts (`dyadicCount`), and their monotonicity,
  doubling, and approximate additivity bounds (`dyadicCount_double_le`, `dyadicCount_succ_le`,
  `dyadicCount_add_ge`, `dyadicCount_add_le`) for finite projection-central algebras.
-/

@[expose] public section

open Filter Topology TauCeti TopologicalSpace
open scoped ComplexOrder ENNReal InnerProductSpace NNReal

namespace VonNeumannAlgebra

section TypeIIIProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma nontrivial_cornerSubspace_aux {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    Nontrivial (cornerSubspace p.1) := by
  have hex : ∃ x : H, p.1 x ≠ 0 := by
    by_contra h
    push Not at h
    exact hp0 (Subtype.ext (ContinuousLinearMap.ext h))
  obtain ⟨x, hx⟩ := hex
  have hmem : p.1 x ∈ cornerSubspace p.1 := mem_cornerSubspace_iff.mpr <| by
    have hid : p.1 * p.1 = p.1 := (isStarProjection_coe hp).isIdempotentElem.eq
    calc p.1 (p.1 x) = (p.1 * p.1) x := (mul_apply_eq_comp p.1 p.1 x).symm
      _ = p.1 x := by rw [hid]
  exact ⟨⟨⟨p.1 x, hmem⟩, 0, fun h0 ↦ hx (congrArg Subtype.val h0)⟩⟩

/-- In a separable concrete von Neumann algebra with `NoTracialCorner`, every abelian projection
equals `0`. -/
theorem no_abelian_of_noTracialCorner [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hnt : NoTracialCorner M) {q : M} (hq : StarProjection.IsAbelianProjection q) :
    q = 0 := by
  by_contra hq0
  have hqp : IsStarProjection q := hq.isStarProjection
  have _ : SeparableSpace (cornerSubspace q.1) := separableSpace_cornerSubspace q.1
  have _ : Nontrivial (cornerSubspace q.1) := nontrivial_cornerSubspace_aux hqp hq0
  let Mq := cornerVonNeumannAlgebra M q.2 (isStarProjection_coe hqp)
  obtain ⟨τ, hτ1, hτ_fa, _, hτ_ul⟩ := exists_faithful_diag_state Mq
  have hτ_tr : τ.IsTracialState := by
    refine ⟨hτ1, fun x y ↦ ?_⟩
    have hcomm : x * y = y * x := by
      apply Subtype.ext
      apply Function.LeftInverse.injective (compressOp_liftCornerOp q.1)
      change liftCornerOp q.1 (x.1 * y.1) = liftCornerOp q.1 (y.1 * x.1)
      rw [liftCornerOp_mul, liftCornerOp_mul]
      let lx : M := ⟨liftCornerOp q.1 x.1, x.2⟩
      let ly : M := ⟨liftCornerOp q.1 y.1, y.2⟩
      have hx_q : q.1 * lx.1 * q.1 = lx.1 := by
        have hm := mul_liftCornerOp_eq (isStarProjection_coe hqp) x.1
        rw [hm.1, hm.2]
      have hy_q : q.1 * ly.1 * q.1 = ly.1 := by
        have hm := mul_liftCornerOp_eq (isStarProjection_coe hqp) y.1
        rw [hm.1, hm.2]
      have hcomm_M : q * lx * q * (q * ly * q) = q * ly * q * (q * lx * q) :=
        hq.2 lx ly
      have hval := congrArg Subtype.val hcomm_M
      change (q.1 * lx.1 * q.1) * (q.1 * ly.1 * q.1) =
        (q.1 * ly.1 * q.1) * (q.1 * lx.1 * q.1) at hval
      rwa [hx_q, hy_q] at hval
    rw [hcomm]
  exact hnt q hqp hq0 τ ⟨hτ_tr, hτ_fa, hτ_ul⟩

/-- Exact halving of any projection in a separable concrete von Neumann algebra with no nonzero
abelian projections. -/
theorem exists_halving_of_no_abelian [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {p : M} (hp : IsStarProjection p) :
    ∃ a b : M, IsStarProjection a ∧ IsStarProjection b ∧ a * b = 0 ∧ a + b = p ∧
      StarProjection.MurrayVonNeumannEquiv a b := by
  classical
  let P : Set (Set (M × M)) :=
    {S | (∀ z ∈ S, IsStarProjection z.1 ∧ IsStarProjection z.2 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0 ∧
        StarProjection.ProjLe z.1 p ∧ StarProjection.ProjLe z.2 p ∧
        z.1 * z.2 = 0 ∧ StarProjection.MurrayVonNeumannEquiv z.1 z.2) ∧
      S.Pairwise fun z₁ z₂ ↦
        z₁.1 * z₂.1 = 0 ∧ z₁.1 * z₂.2 = 0 ∧ z₁.2 * z₂.1 = 0 ∧
          z₁.2 * z₂.2 = 0}
  obtain ⟨S, hSP, hSmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun z ⟨T, hTc, hzT⟩ ↦ (hc hTc).1 z hzT,
      fun z₁ ⟨T₁, hT₁, hz₁⟩ z₂ ⟨T₂, hT₂, hz₂⟩ hne ↦
        (hch.total hT₁ hT₂).elim (fun h ↦ (hc hT₂).2 (h hz₁) hz₂ hne)
          (fun h ↦ (hc hT₁).2 hz₁ (h hz₂) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hS_fst_count : (Prod.fst '' S).Countable := by
    refine countable_orthog_projections_of_separableSpace ?_ ?_
    · rintro x ⟨z, hzS, rfl⟩
      exact ⟨(hSP.1 z hzS).1, (hSP.1 z hzS).2.2.1⟩
    · rintro x ⟨z₁, hz₁, rfl⟩ y ⟨z₂, hz₂, rfl⟩ hxy
      have hne : z₁ ≠ z₂ := fun h ↦ hxy (congrArg Prod.fst h)
      exact (hSP.2 hz₁ hz₂ hne).1
  have hS_inj : Set.InjOn Prod.fst S := fun z₁ hz₁ z₂ hz₂ hfst ↦ by
    by_contra hne
    have h0 : z₁.1 * z₂.1 = 0 := (hSP.2 hz₁ hz₂ hne).1
    rw [← hfst, (hSP.1 z₁ hz₁).1.isIdempotentElem.eq] at h0
    exact (hSP.1 z₁ hz₁).2.2.1 h0
  have hS_count : S.Countable := by
    have _ : Countable (Prod.fst '' S) := hS_fst_count.to_subtype
    exact Function.Injective.countable
      (f := fun z : S ↦ (⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩ : Prod.fst '' S))
      fun z₁ z₂ h ↦ Subtype.ext (hS_inj z₁.2 z₂.2 (congrArg Subtype.val h))
  obtain ⟨ι, hι_inj⟩ := Set.countable_iff_exists_injective.mp hS_count
  let f : ℕ → M × M :=
    fun n ↦ if h : ∃ s : S, ι s = n then (Classical.choose h).1 else (0, 0)
  let aSeq : ℕ → M := fun n ↦ (f n).1
  let bSeq : ℕ → M := fun n ↦ (f n).2
  have hf_mem : ∀ n, f n = (0, 0) ∨ f n ∈ S := fun n ↦ by
    dsimp [f]; split_ifs with h
    · right; exact (Classical.choose h).2
    · left; rfl
  have ha_proj : ∀ n, IsStarProjection (aSeq n) := fun n ↦ by
    rcases hf_mem n with h0 | hs
    · have h1 : (f n).1 = 0 := congrArg Prod.fst h0
      rw [show aSeq n = 0 from h1]; exact IsStarProjection.zero M
    · exact (hSP.1 _ hs).1
  have hb_proj : ∀ n, IsStarProjection (bSeq n) := fun n ↦ by
    rcases hf_mem n with h0 | hs
    · have : (f n).2 = 0 := congrArg Prod.snd h0
      rw [show bSeq n = 0 from this]; exact IsStarProjection.zero M
    · exact (hSP.1 _ hs).2.1
  have ha_le : ∀ n, StarProjection.ProjLe (aSeq n) p := fun n ↦ by
    rcases hf_mem n with h0 | hs
    · rw [show aSeq n = 0 from congrArg Prod.fst h0]
      exact StarProjection.projLe_zero_left p
    · exact (hSP.1 _ hs).2.2.2.2.1
  have hb_le : ∀ n, StarProjection.ProjLe (bSeq n) p := fun n ↦ by
    rcases hf_mem n with h0 | hs
    · rw [show bSeq n = 0 from congrArg Prod.snd h0]; exact StarProjection.projLe_zero_left p
    · exact (hSP.1 _ hs).2.2.2.2.2.1
  have h_pair_orth : ∀ i j, i ≠ j →
      aSeq i * aSeq j = 0 ∧ aSeq i * bSeq j = 0 ∧ bSeq i * aSeq j = 0 ∧ bSeq i * bSeq j = 0 :=
    fun i j hij ↦ by
    dsimp [aSeq, bSeq, f]
    split_ifs with hi hj
    · have hne : Classical.choose hi ≠ Classical.choose hj := fun heq ↦
        hij ((Classical.choose_spec hi).symm.trans
          ((congrArg ι heq).trans (Classical.choose_spec hj)))
      exact hSP.2 (Classical.choose hi).2 (Classical.choose hj).2
        (fun hv ↦ hne (Subtype.ext hv))
    · simp
    · simp
    · simp
  have hab_orth : ∀ i j, aSeq i * bSeq j = 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      rcases hf_mem i with h0 | hs
      · rw [show aSeq i = 0 from congrArg Prod.fst h0, zero_mul]
      · exact (hSP.1 _ hs).2.2.2.2.2.2.1
    · exact (h_pair_orth i j hij).2.1
  have ha_orth : ∀ i j, i ≠ j → aSeq i * aSeq j = 0 :=
    fun i j hij ↦ (h_pair_orth i j hij).1
  have hb_orth : ∀ i j, i ≠ j → bSeq i * bSeq j = 0 :=
    fun i j hij ↦ (h_pair_orth i j hij).2.2.2
  have hab_eq : ∀ n, StarProjection.MurrayVonNeumannEquiv (aSeq n) (bSeq n) := fun n ↦ by
    rcases hf_mem n with h0 | hs
    · rw [show aSeq n = 0 from congrArg Prod.fst h0,
        show bSeq n = 0 from congrArg Prod.snd h0]
      exact StarProjection.murrayVonNeumannEquiv_refl (IsStarProjection.zero M)
    · exact (hSP.1 _ hs).2.2.2.2.2.2.2
  let a : M := projSupFamily aSeq
  let b : M := projSupFamily bSeq
  have ha : IsStarProjection a := isStarProjection_projSupFamily aSeq
  have hb : IsStarProjection b := isStarProjection_projSupFamily bSeq
  have hab0 : a * b = 0 := projSupFamily_mul_eq_zero ha_proj hb fun i ↦
    StarProjection.mul_eq_zero_symm_of_isStarProjection hb (ha_proj i)
      (projSupFamily_mul_eq_zero hb_proj (ha_proj i) fun j ↦
        StarProjection.mul_eq_zero_symm_of_isStarProjection (ha_proj i) (hb_proj j) (hab_orth i j))
  have ha_le_p : StarProjection.ProjLe a p := projSupFamily_projLe ha_proj hp ha_le
  have hb_le_p : StarProjection.ProjLe b p := projSupFamily_projLe hb_proj hp hb_le
  have hab_le_p : StarProjection.ProjLe (a + b) p := by
    rw [StarProjection.projLe_iff, add_mul, ha_le_p.mul_eq, hb_le_p.mul_eq]
  have hab_proj : IsStarProjection (a + b) := ha.add hb hab0
  let R : M := p - (a + b)
  have hR_proj : IsStarProjection R := hab_le_p.isStarProjection_sub hab_proj hp
  have hR_eq0 : R = 0 := by
    by_contra hR0
    obtain ⟨u, v, hu, hv, hu0, hv0, huR, hvR, huv0, huv_eq⟩ :=
      exists_nonzero_equiv_orthogonal_subproj hno_ab hR_proj hR0
    have hR_le_p : StarProjection.ProjLe R p := by
      rw [StarProjection.projLe_iff, sub_mul, hp.isIdempotentElem.eq, hab_le_p.mul_eq]
    have hu_p : StarProjection.ProjLe u p := huR.trans hR_le_p
    have hv_p : StarProjection.ProjLe v p := hvR.trans hR_le_p
    have hR_ab : ∀ z ∈ S, z.1 * R = 0 ∧ z.2 * R = 0 := fun z hzS ↦ by
      have hz1_le : StarProjection.ProjLe z.1 (a + b) := by
        have hfn : f (ι ⟨z, hzS⟩) = z := by
          have hex : ∃ s : S, ι s = ι ⟨z, hzS⟩ := ⟨⟨z, hzS⟩, rfl⟩
          dsimp [f]; simp only [hex, ↓reduceDIte]
          exact congrArg Subtype.val (hι_inj (Classical.choose_spec hex))
        have hza : StarProjection.ProjLe z.1 a := by
          rw [← hfn]; exact projLe_projSupFamily aSeq ha_proj (ι ⟨z, hzS⟩)
        exact hza.trans (by
          rw [StarProjection.projLe_iff, mul_add, ha.isIdempotentElem.eq, hab0, add_zero])
      have hzb_le : StarProjection.ProjLe z.2 (a + b) := by
        have hfn : f (ι ⟨z, hzS⟩) = z := by
          have hex : ∃ s : S, ι s = ι ⟨z, hzS⟩ := ⟨⟨z, hzS⟩, rfl⟩
          dsimp [f]; simp only [hex, ↓reduceDIte]
          exact congrArg Subtype.val (hι_inj (Classical.choose_spec hex))
        have hzb : StarProjection.ProjLe z.2 b := by
          rw [← hfn]; exact projLe_projSupFamily bSeq hb_proj (ι ⟨z, hzS⟩)
        exact hzb.trans (by
          rw [StarProjection.projLe_iff, mul_add,
            StarProjection.mul_eq_zero_symm_of_isStarProjection ha hb hab0,
            hb.isIdempotentElem.eq, zero_add])
      have habR : (a + b) * R = 0 := hab_le_p.mul_sub hab_proj
      exact ⟨by rw [← hz1_le.mul_eq, mul_assoc, habR, mul_zero],
        by rw [← hzb_le.mul_eq, mul_assoc, habR, mul_zero]⟩
    have hS'_mem : insert (u, v) S ∈ P := by
      refine ⟨?_, ?_⟩
      · rintro z (rfl | hz)
        · exact ⟨hu, hv, hu0, hv0, hu_p, hv_p, huv0, huv_eq⟩
        · exact hSP.1 z hz
      · intro z₁ hz₁ z₂ hz₂ hne
        have horth_to_uv : ∀ z ∈ S,
            z.1 * u = 0 ∧ z.1 * v = 0 ∧ z.2 * u = 0 ∧ z.2 * v = 0 := fun z hzS ↦ by
          obtain ⟨h1, h2⟩ := hR_ab z hzS
          have hur : u = R * u := (huR.mul_eq_right hu hR_proj).symm
          have hvr : v = R * v := (hvR.mul_eq_right hv hR_proj).symm
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hur, ← mul_assoc, h1, zero_mul]
          · rw [hvr, ← mul_assoc, h1, zero_mul]
          · rw [hur, ← mul_assoc, h2, zero_mul]
          · rw [hvr, ← mul_assoc, h2, zero_mul]
        rcases hz₁ with rfl | hz₁ <;> rcases hz₂ with rfl | hz₂
        · exact absurd rfl hne
        · obtain ⟨h1, h2, h3, h4⟩ := horth_to_uv z₂ hz₂
          exact ⟨StarProjection.mul_eq_zero_symm_of_isStarProjection (hSP.1 _ hz₂).1 hu h1,
            StarProjection.mul_eq_zero_symm_of_isStarProjection (hSP.1 _ hz₂).2.1 hu h3,
            StarProjection.mul_eq_zero_symm_of_isStarProjection (hSP.1 _ hz₂).1 hv h2,
            StarProjection.mul_eq_zero_symm_of_isStarProjection (hSP.1 _ hz₂).2.1 hv h4⟩
        · exact horth_to_uv z₁ hz₁
        · exact hSP.2 hz₁ hz₂ hne
    have hnot : (u, v) ∉ S := fun huvS ↦ hu0 <| by
      have h1 := (hR_ab (u, v) huvS).1
      dsimp only at h1
      rwa [huR.mul_eq] at h1
    exact hnot (hSmax hS'_mem (Set.subset_insert (u, v) S) (Set.mem_insert (u, v) S))
  have hsum : a + b = p := by
    have : p - (a + b) = 0 := hR_eq0
    exact (sub_eq_zero.mp this).symm
  exact ⟨a, b, ha, hb, hab0, hsum,
    murrayVonNeumannEquiv_projSupFamily ha_proj hb_proj ha_orth hb_orth hab_eq⟩

/-- Dyadic partition of any projection into `2 ^ k` pairwise orthogonal mutually equivalent
projections in a separable concrete von Neumann algebra with no nonzero abelian projections. -/
theorem exists_dyadic_partition_no_abelian [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    (k : ℕ) {p : M} (hp : IsStarProjection p) :
    ∃ q : Fin (2 ^ k) → M, (∀ i, IsStarProjection (q i)) ∧
      (∀ i j, i ≠ j → q i * q j = 0) ∧
      (∀ i j, StarProjection.MurrayVonNeumannEquiv (q i) (q j)) ∧
      ∑ i : Fin (2 ^ k), q i = p := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ p, fun _ ↦ hp, fun i j hij ↦ False.elim (hij ?_),
      fun _ _ ↦ StarProjection.murrayVonNeumannEquiv_refl hp, by simp⟩
    exact Fin.ext (by have hi := i.isLt; have hj := j.isLt; simp only [pow_zero] at hi hj; omega)
  | succ k ih =>
    obtain ⟨q, hq, horth, heq, hsum⟩ := ih
    let z0 : Fin (2 ^ k) := ⟨0, pow_pos (by decide) k⟩
    obtain ⟨a0, b0, ha0, hb0, hab0_orth, hab0_sum, hab0_eq⟩ :=
      exists_halving_of_no_abelian hno_ab (hq z0)
    choose v hv_star hv_mul using fun i : Fin (2 ^ k) ↦
      StarProjection.murrayVonNeumannEquiv_iff.mp (heq z0 i)
    let w : Fin (2 ^ k) → M := fun i ↦ q i * v i * q z0
    have hw_star : ∀ i, star (w i) * w i = q z0 := fun i ↦
      (StarProjection.normalized_partialIsometry_of_star_mul (hq z0) (hq i)
        (hv_star i) (hv_mul i)).1
    have hw_mul : ∀ i, w i * star (w i) = q i := fun i ↦
      (StarProjection.normalized_partialIsometry_of_star_mul (hq z0) (hq i)
        (hv_star i) (hv_mul i)).2.1
    have ha0_le : StarProjection.ProjLe a0 (q z0) := by
      rw [StarProjection.projLe_iff, ← hab0_sum, mul_add, ha0.isIdempotentElem.eq,
        hab0_orth, add_zero]
    have hb0_le : StarProjection.ProjLe b0 (q z0) := by
      rw [StarProjection.projLe_iff, ← hab0_sum, mul_add,
        StarProjection.mul_eq_zero_symm_of_isStarProjection ha0 hb0 hab0_orth,
        hb0.isIdempotentElem.eq, zero_add]
    let a : Fin (2 ^ k) → M := fun i ↦ w i * a0 * star (w i)
    let b : Fin (2 ^ k) → M := fun i ↦ w i * b0 * star (w i)
    have ha_proj : ∀ i, IsStarProjection (a i) := fun i ↦
      isStarProjection_conj_of_projLe ha0 (hw_star i ▸ ha0_le)
    have hb_proj : ∀ i, IsStarProjection (b i) := fun i ↦
      isStarProjection_conj_of_projLe hb0 (hw_star i ▸ hb0_le)
    have ha_eq : ∀ i, StarProjection.MurrayVonNeumannEquiv a0 (a i) := fun i ↦
      murrayVonNeumannEquiv_conj_of_projLe ha0 (hw_star i ▸ ha0_le)
    have hb_eq : ∀ i, StarProjection.MurrayVonNeumannEquiv b0 (b i) := fun i ↦
      murrayVonNeumannEquiv_conj_of_projLe hb0 (hw_star i ▸ hb0_le)
    have ha_le : ∀ i, StarProjection.ProjLe (a i) (q i) := fun i ↦
      hw_mul i ▸ projLe_conj_mul_star_self (hw_star i ▸ hq z0)
    have hb_le : ∀ i, StarProjection.ProjLe (b i) (q i) := fun i ↦
      hw_mul i ▸ projLe_conj_mul_star_self (hw_star i ▸ hq z0)
    have hab_i_orth : ∀ i, a i * b i = 0 := fun i ↦ by
      dsimp [a, b]
      rw [conj_mul_conj_of_projLe (hw_star i ▸ ha0_le), hab0_orth, mul_zero, zero_mul]
    have hab_i_sum : ∀ i, a i + b i = q i := fun i ↦ by
      dsimp [a, b]
      calc w i * a0 * star (w i) + w i * b0 * star (w i)
          = w i * (a0 + b0) * star (w i) := by rw [mul_add, add_mul]
        _ = w i * q z0 * star (w i) := by rw [hab0_sum]
        _ = (w i * (star (w i) * w i)) * star (w i) := by rw [hw_star i]
        _ = (w i * star (w i)) * (w i * star (w i)) := by simp only [mul_assoc]
        _ = q i := by rw [hw_mul i, (hq i).isIdempotentElem.eq]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    let f : Fin (2 ^ (k + 1)) → M := fun j ↦
      if h : j.1 < 2 ^ k then a ⟨j.1, h⟩ else b ⟨j.1 - 2 ^ k, by omega⟩
    have hf_proj : ∀ j, IsStarProjection (f j) := fun j ↦ by
      dsimp [f]; split_ifs with h
      · exact ha_proj _
      · exact hb_proj _
    have hf_orth : ∀ j₁ j₂, j₁ ≠ j₂ → f j₁ * f j₂ = 0 := fun j₁ j₂ hj ↦ by
      have horth_sub {x y : M} {i₁ i₂ : Fin (2 ^ k)} (hx : IsStarProjection x)
          (hy : IsStarProjection y) (hxi : StarProjection.ProjLe x (q i₁))
          (hyi : StarProjection.ProjLe y (q i₂)) (hi : i₁ ≠ i₂) : x * y = 0 := by
        rw [← hxi.mul_eq, ← hyi.mul_eq_right hy (hq i₂), mul_assoc x (q i₁),
          ← mul_assoc (q i₁) (q i₂), horth i₁ i₂ hi, zero_mul, mul_zero]
      dsimp [f]
      split_ifs with h1 h2 h2
      · have hi : (⟨j₁.1, h1⟩ : Fin (2 ^ k)) ≠ ⟨j₂.1, h2⟩ := fun e ↦
          hj (Fin.ext (congrArg (Fin.val (n := 2 ^ k)) e))
        exact horth_sub (ha_proj _) (ha_proj _) (ha_le _) (ha_le _) hi
      · by_cases hi : j₁.1 = j₂.1 - 2 ^ k
        · have he : (⟨j₁.1, h1⟩ : Fin (2 ^ k)) = ⟨j₂.1 - 2 ^ k, by omega⟩ := Fin.ext hi
          rw [he]; exact hab_i_orth _
        · refine horth_sub (ha_proj _) (hb_proj _) (ha_le _) (hb_le _) ?_
          intro e; exact hi (congrArg (Fin.val (n := 2 ^ k)) e)
      · by_cases hi : j₁.1 - 2 ^ k = j₂.1
        · have he : (⟨j₁.1 - 2 ^ k, by omega⟩ : Fin (2 ^ k)) = ⟨j₂.1, h2⟩ := Fin.ext hi
          rw [he]
          exact StarProjection.mul_eq_zero_symm_of_isStarProjection (ha_proj _) (hb_proj _)
            (hab_i_orth _)
        · refine horth_sub (hb_proj _) (ha_proj _) (hb_le _) (ha_le _) ?_
          intro e; exact hi (congrArg (Fin.val (n := 2 ^ k)) e)
      · have hi : (⟨j₁.1 - 2 ^ k, by omega⟩ : Fin (2 ^ k)) ≠
            ⟨j₂.1 - 2 ^ k, by omega⟩ := fun e ↦
          hj (Fin.ext (by have := congrArg (Fin.val (n := 2 ^ k)) e; dsimp at this; omega))
        exact horth_sub (hb_proj _) (hb_proj _) (hb_le _) (hb_le _) hi
    have hf_eq0 : ∀ j, StarProjection.MurrayVonNeumannEquiv a0 (f j) := fun j ↦ by
      dsimp [f]; split_ifs with h
      · exact ha_eq _
      · exact hab0_eq.trans ha0 hb0 (hb_proj _) (hb_eq _)
    have hf_eq : ∀ j₁ j₂, StarProjection.MurrayVonNeumannEquiv (f j₁) (f j₂) :=
      fun j₁ j₂ ↦ (hf_eq0 j₁).symm.trans (hf_proj j₁) ha0 (hf_proj j₂) (hf_eq0 j₂)
    have hf_sum : ∑ j : Fin (2 ^ (k + 1)), f j = p := by
      have hcast := Equiv.sum_comp (finCongr hpow).symm f
      rw [← hcast, Fin.sum_univ_add]
      have hL : (∑ i : Fin (2 ^ k), f ((finCongr hpow).symm (Fin.castAdd (2 ^ k) i))) =
          ∑ i : Fin (2 ^ k), a i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [f]; simp only [i.isLt, ↓reduceDIte]
      have hR : (∑ i : Fin (2 ^ k), f ((finCongr hpow).symm (Fin.natAdd (2 ^ k) i))) =
          ∑ i : Fin (2 ^ k), b i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [f]
        simp only [show ¬ (2 ^ k + i.1 < 2 ^ k) by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left]
      rw [hL, hR, ← Finset.sum_add_distrib]
      simpa only [hab_i_sum] using hsum
    exact ⟨f, hf_proj, hf_orth, hf_eq, hf_sum⟩

private noncomputable def cornerCornerIso {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p)
    (q : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) :
    cornerSubspace q.1 ≃ₗᵢ[ℂ]
      cornerSubspace (⟨liftCornerOp p.1 q.1, q.2⟩ : M).1 :=
  let r : M := ⟨liftCornerOp p.1 q.1, q.2⟩
  let hp' := isStarProjection_coe hp
  have hv_mem_p (v : cornerSubspace r.1) : v.1 ∈ cornerSubspace p.1 :=
    mem_cornerSubspace_iff.mpr <| by
      have hvr := mem_cornerSubspace_iff.mp v.2
      have hpr : p.1 * r.1 = r.1 := (mul_liftCornerOp_eq hp' q.1).1
      calc p.1 v.1 = p.1 (r.1 v.1) := by rw [hvr]
        _ = (p.1 * r.1) v.1 := (mul_apply_eq_comp p.1 r.1 v.1).symm
        _ = r.1 v.1 := by rw [hpr]
        _ = v.1 := hvr
  { toFun := fun u ↦ ⟨u.1.1, mem_cornerSubspace_iff.mpr <| by
      change liftCornerOp p.1 q.1 u.1.1 = u.1.1
      rw [liftCornerOp_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u.1]
      exact congrArg Subtype.val (mem_cornerSubspace_iff.mp u.2)⟩
    invFun := fun v ↦ ⟨⟨v.1, hv_mem_p v⟩, mem_cornerSubspace_iff.mpr <| by
      apply Subtype.ext
      let vp : cornerSubspace p.1 := ⟨v.1, hv_mem_p v⟩
      have h := liftCornerOp_apply p.1 q.1 v.1
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self vp] at h
      exact h.symm.trans (mem_cornerSubspace_iff.mp v.2)⟩
    left_inv := fun u ↦ Subtype.ext (Subtype.ext rfl)
    right_inv := fun v ↦ Subtype.ext rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    norm_map' := fun _ ↦ rfl }

private lemma liftCornerOp_cornerCornerIso {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p)
    (q : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp))
    (A : cornerSubspace q.1 →L[ℂ] cornerSubspace q.1) :
    let U := cornerCornerIso hp q
    let r : M := ⟨liftCornerOp p.1 q.1, q.2⟩
    let B : cornerSubspace r.1 →L[ℂ] cornerSubspace r.1 :=
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (A.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    liftCornerOp r.1 B = liftCornerOp p.1 (liftCornerOp q.1 A) := by
  intro U r B
  ext x
  let xp : cornerSubspace p.1 := (cornerSubspace p.1).orthogonalProjectionOnto x
  let xq : cornerSubspace q.1 := (cornerSubspace q.1).orthogonalProjectionOnto xp
  have hproj_r : (cornerSubspace r.1).orthogonalProjectionOnto x = U xq := by
    apply Subtype.ext
    change ((cornerSubspace r.1).starProjection x : H) = (U xq : H)
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (U xq).2 fun z hz ↦ ?_
    have hz_eq : z = (U (U.symm ⟨z, hz⟩) : H) :=
      congrArg Subtype.val (U.apply_symm_apply ⟨z, hz⟩).symm
    have hzx : ⟪x, z⟫_ℂ = ⟪(U xq : H), z⟫_ℂ := by
      let u : cornerSubspace q.1 := U.symm ⟨z, hz⟩
      have hzu : z = u.1.1 := by rw [hz_eq]; rfl
      have huxq : (U xq : H) = xq.1.1 := rfl
      rw [hzu, huxq]
      have h1 : ⟪x, u.1.1⟫_ℂ = ⟪xp.1, u.1.1⟫_ℂ :=
        ((cornerSubspace p.1).inner_orthogonalProjectionOnto_eq_of_mem_right u.1 x).symm
      have h2 : ⟪xp.1, u.1.1⟫_ℂ = ⟪xq.1.1, u.1.1⟫_ℂ :=
        ((cornerSubspace q.1).inner_orthogonalProjectionOnto_eq_of_mem_right u xp).symm
      exact h1.trans h2
    rw [inner_sub_left, hzx, sub_self]
  rw [liftCornerOp_apply, hproj_r]
  have hB : B (U xq) = U (A xq) := by
    change U (A (U.symm (U xq))) = U (A xq)
    rw [U.symm_apply_apply]
  rw [hB]
  rfl

private lemma conj_star_of_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (U : E₁ ≃ₗᵢ[ℂ] E₂) (B : E₂ →L[ℂ] E₂) :
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((star B).comp U.toContinuousLinearEquiv.toContinuousLinearMap) =
      star (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (B.comp U.toContinuousLinearEquiv.toContinuousLinearMap)) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ ?_
  have hL : ⟪v, U.symm ((star B) (U u))⟫_ℂ = ⟪B (U v), U u⟫_ℂ := by
    calc ⟪v, U.symm ((star B) (U u))⟫_ℂ
        = ⟪U v, U (U.symm ((star B) (U u)))⟫_ℂ := (U.inner_map_map _ _).symm
      _ = ⟪U v, (star B) (U u)⟫_ℂ := by rw [U.apply_symm_apply]
      _ = ⟪B (U v), U u⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hR : ⟪v, (star (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (B.comp U.toContinuousLinearEquiv.toContinuousLinearMap))) u⟫_ℂ =
      ⟪B (U v), U u⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    change ⟪U.symm (B (U v)), u⟫_ℂ = ⟪B (U v), U u⟫_ℂ
    calc ⟪U.symm (B (U v)), u⟫_ℂ
        = ⟪U (U.symm (B (U v))), U u⟫_ℂ := (U.inner_map_map _ _).symm
      _ = ⟪B (U v), U u⟫_ℂ := by rw [U.apply_symm_apply]
  exact hL.trans hR.symm

private lemma conj_mul_of_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (U : E₁ ≃ₗᵢ[ℂ] E₂) (B₁ B₂ : E₂ →L[ℂ] E₂) :
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((B₁ * B₂).comp U.toContinuousLinearEquiv.toContinuousLinearMap) =
      (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (B₁.comp U.toContinuousLinearEquiv.toContinuousLinearMap)) *
        (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (B₂.comp U.toContinuousLinearEquiv.toContinuousLinearMap)) := by
  ext u
  simp

private lemma conj_algebraMap_of_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (U : E₁ ≃ₗᵢ[ℂ] E₂) (c : ℂ) :
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((algebraMap ℂ (E₂ →L[ℂ] E₂) c).comp
          U.toContinuousLinearEquiv.toContinuousLinearMap) =
      algebraMap ℂ (E₁ →L[ℂ] E₁) c := by
  ext u
  simp [Algebra.algebraMap_eq_smul_one]

private noncomputable def cornerCornerStarAlgHom {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p)
    (q : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp))
    (hq : IsStarProjection q) :
    cornerVonNeumannAlgebra M (q.2 : liftCornerOp p.1 q.1 ∈ M)
        (isStarProjection_coe (hq.map (cornerEmbed M p.2 (isStarProjection_coe hp)))) →⋆ₐ[ℂ]
      cornerVonNeumannAlgebra (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp))
        q.2 (isStarProjection_coe hq) where
  toFun B :=
    ⟨(cornerCornerIso hp q).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (B.1.comp (cornerCornerIso hp q).toContinuousLinearEquiv.toContinuousLinearMap), by
      change liftCornerOp p.1 (liftCornerOp q.1 _) ∈ M
      rw [← liftCornerOp_cornerCornerIso hp q _]
      have hB_eq : (cornerCornerIso hp q).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (((cornerCornerIso hp q).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (B.1.comp (cornerCornerIso hp q).toContinuousLinearEquiv.toContinuousLinearMap)).comp
            (cornerCornerIso hp q).symm.toContinuousLinearEquiv.toContinuousLinearMap) = B.1 := by
        ext v; simp
      rw [hB_eq]
      exact B.2⟩
  map_one' := Subtype.ext <| by ext u; simp
  map_mul' B₁ B₂ := Subtype.ext <|
    conj_mul_of_linearIsometryEquiv (cornerCornerIso hp q) B₁.1 B₂.1
  map_zero' := Subtype.ext <| by ext u; simp
  map_add' B₁ B₂ := Subtype.ext <| by ext u; simp
  commutes' c := Subtype.ext <|
    conj_algebraMap_of_linearIsometryEquiv (cornerCornerIso hp q) c
  map_star' B := Subtype.ext <|
    conj_star_of_linearIsometryEquiv (cornerCornerIso hp q) B.1

private lemma cornerCornerStarAlgHom_injective {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p)
    (q : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp))
    (hq : IsStarProjection q) :
    Function.Injective (cornerCornerStarAlgHom hp q hq) := fun B₁ B₂ h ↦ Subtype.ext <| by
  ext v
  have hv := congrArg (fun x ↦ (cornerCornerIso hp q) (x.1 ((cornerCornerIso hp q).symm v))) h
  simpa [cornerCornerStarAlgHom] using hv

private lemma pullback_tracial_of_linearIsometryEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (U : H₂ ≃ₗᵢ[ℂ] H₁) (e : M₁ →⋆ₐ[ℂ] M₂) (he_inj : Function.Injective e)
    (hconj : ∀ (y : M₁) (u : H₂), (e y).1 u = U.symm (y.1 (U u)))
    (τ₂ : M₂ →ₚ[ℂ] ℂ)
    (hτ₂ : τ₂.IsTracialState ∧ τ₂.IsFaithful ∧ IsUltraweakNormLimit τ₂) :
    ∃ τ₁ : M₁ →ₚ[ℂ] ℂ,
      τ₁.IsTracialState ∧ τ₁.IsFaithful ∧ IsUltraweakNormLimit τ₁ := by
  let τ₁ : M₁ →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
    (τ₂.toLinearMap.comp e.toLinearMap) fun x hx ↦ by
      obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      have he : e x = star (e y) * e y := by rw [hy, map_mul, map_star]
      change 0 ≤ τ₂ (e x); rw [he]
      exact τ₂.map_nonneg (star_mul_self_nonneg (e y))
  refine ⟨τ₁,
    ⟨by change τ₂ (e 1) = 1; rw [map_one, hτ₂.1.map_one],
     fun x y ↦ by
       change τ₂ (e (x * y)) = τ₂ (e (y * x))
       have hxy : e (x * y) = e x * e y := map_mul e x y
       have hyx : e (y * x) = e y * e x := map_mul e y x
       rw [hxy, hyx, hτ₂.1.map_mul_comm]⟩,
    fun x hx ↦ by
      change τ₂ (e (star x * x)) = 0 at hx
      have hsxx : e (star x * x) = star (e x) * e x := by rw [map_mul, map_star]
      rw [hsxx] at hx
      exact he_inj ((hτ₂.2.1 _ hx).trans (map_zero e).symm),
    fun ε hε ↦ by
      obtain ⟨n, η, ξ, happrox⟩ := hτ₂.2.2 ε hε
      refine ⟨n, fun i ↦ U (η i), fun i ↦ U (ξ i), fun y ↦ ?_⟩
      have hsum : ∑ i : Fin n, ⟪U (η i), y.1 (U (ξ i))⟫_ℂ =
          ∑ i : Fin n, ⟪η i, (e y).1 (ξ i)⟫_ℂ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hconj y (ξ i), ← U.inner_map_map (η i) (U.symm (y.1 (U (ξ i)))),
          U.apply_symm_apply]
      have hnorm : ‖e y‖ ≤ ‖y‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun u ↦ ?_
        change ‖(e y).1 u‖ ≤ ‖y.1‖ * ‖u‖
        rw [hconj y u, U.symm.norm_map]
        exact (ContinuousLinearMap.le_opNorm y.1 (U u)).trans_eq (by rw [U.norm_map])
      change ‖τ₂ (e y) - ∑ i : Fin n, ⟪U (η i), y.1 (U (ξ i))⟫_ℂ‖ ≤ ε * ‖y‖
      rw [hsum]
      exact (happrox (e y)).trans (mul_le_mul_of_nonneg_left hnorm hε.le)⟩

/-- `NoTracialCorner` passes to every corner von Neumann algebra `p M p`. -/
theorem noTracialCorner_corner {M : VonNeumannAlgebra H}
    (hnt : NoTracialCorner M) {p : M} (hp : IsStarProjection p) :
    NoTracialCorner (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) := by
  let hp' := isStarProjection_coe hp
  intro q hq hq0 τq hτq
  let r : M := ⟨liftCornerOp p.1 q.1, q.2⟩
  have hr : IsStarProjection r := hq.map (cornerEmbed M p.2 hp')
  have hr0 : r ≠ 0 := fun h ↦
    hq0 (cornerEmbed_injective M p.2 hp' (h.trans (map_zero _).symm))
  obtain ⟨τr, hτr⟩ := pullback_tracial_of_linearIsometryEquiv (cornerCornerIso hp q)
    (cornerCornerStarAlgHom hp q hq) (cornerCornerStarAlgHom_injective hp q hq)
    (fun _ _ ↦ rfl) τq hτq
  exact hnt r hr hr0 τr hτr

lemma murrayVonNeumannEquiv_finset_sum {M : VonNeumannAlgebra H}
    {ι : Type*} (s : Finset ι) {p q : ι → M}
    (hp : ∀ i ∈ s, IsStarProjection (p i)) (hq : ∀ i ∈ s, IsStarProjection (q i))
    (hp_orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0)
    (hq_orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q i * q j = 0)
    (heq : ∀ i ∈ s, StarProjection.MurrayVonNeumannEquiv (p i) (q i)) :
    StarProjection.MurrayVonNeumannEquiv (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [StarProjection.murrayVonNeumannEquiv_refl (IsStarProjection.zero M)]
  | @insert a s ha ih =>
    have hps : ∀ i ∈ s, IsStarProjection (p i) :=
      fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    have hqs : ∀ i ∈ s, IsStarProjection (q i) :=
      fun i hi ↦ hq i (Finset.mem_insert_of_mem hi)
    have hp_os : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0 := fun i hi j hj hij ↦
      hp_orth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hq_os : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q i * q j = 0 := fun i hi j hj hij ↦
      hq_orth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have heqs : ∀ i ∈ s, StarProjection.MurrayVonNeumannEquiv (p i) (q i) :=
      fun i hi ↦ heq i (Finset.mem_insert_of_mem hi)
    have hpa : p a * ∑ i ∈ s, p i = 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun i hi ↦
        hp_orth a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    have hqa : q a * ∑ i ∈ s, q i = 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun i hi ↦
        hq_orth a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (heq a (Finset.mem_insert_self _ _)).add
      (hp a (Finset.mem_insert_self _ _)) (isStarProjection_finset_sum s p hps hp_os)
      (hq a (Finset.mem_insert_self _ _)) (isStarProjection_finset_sum s q hqs hq_os)
      hpa hqa (ih hps hqs hp_os hq_os heqs)

lemma murrayVonNeumannSubequiv_finset_sum {M : VonNeumannAlgebra H}
    {ι : Type*} (s : Finset ι) {p q : ι → M}
    (hp : ∀ i ∈ s, IsStarProjection (p i)) (hq : ∀ i ∈ s, IsStarProjection (q i))
    (hp_orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0)
    (hq_orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q i * q j = 0)
    (hsub : ∀ i ∈ s, StarProjection.MurrayVonNeumannSubequiv (p i) (q i)) :
    StarProjection.MurrayVonNeumannSubequiv (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [StarProjection.murrayVonNeumannSubequiv_refl (IsStarProjection.zero M)]
  | @insert a s ha ih =>
    have hps : ∀ i ∈ s, IsStarProjection (p i) :=
      fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    have hqs : ∀ i ∈ s, IsStarProjection (q i) :=
      fun i hi ↦ hq i (Finset.mem_insert_of_mem hi)
    have hp_os : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0 := fun i hi j hj hij ↦
      hp_orth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hq_os : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q i * q j = 0 := fun i hi j hj hij ↦
      hq_orth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hsubs : ∀ i ∈ s, StarProjection.MurrayVonNeumannSubequiv (p i) (q i) :=
      fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi)
    have hpa : p a * ∑ i ∈ s, p i = 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun i hi ↦
        hp_orth a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    have hqa : q a * ∑ i ∈ s, q i = 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun i hi ↦
        hq_orth a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hsub a (Finset.mem_insert_self _ _)).add
      (hp a (Finset.mem_insert_self _ _)) (isStarProjection_finset_sum s p hps hp_os)
      (hq a (Finset.mem_insert_self _ _)) (isStarProjection_finset_sum s q hqs hq_os)
      hpa hqa (ih hps hqs hp_os hq_os hsubs)

lemma eq_zero_of_murrayVonNeumannEquiv_zero' {M : VonNeumannAlgebra H} {p : M}
    (heq : StarProjection.MurrayVonNeumannEquiv p 0) : p = 0 := by
  rcases heq with ⟨v, hvp, hv0⟩
  have hsv : star v = 0 := star_mul_self_eq_zero.mp (by simpa using hv0)
  have hv : v = 0 := by simpa using congrArg star hsv
  rw [← hvp, hv, mul_zero]

lemma isFiniteProjection_of_projLe_aux {M : VonNeumannAlgebra H} {p q : M}
    (hp : StarProjection.IsFiniteProjection p) (hq : IsStarProjection q)
    (hqp : StarProjection.ProjLe q p) : StarProjection.IsFiniteProjection q := by
  refine StarProjection.isFiniteProjection_iff.mpr ⟨hq, fun r hr hrq heq ↦ ?_⟩
  have h1 : IsStarProjection (p - q) := hqp.isStarProjection_sub hq hp.1
  have hqr : q * (p - q) = 0 := hqp.mul_sub hq
  have hrp_orth : r * (p - q) = 0 := by
    calc r * (p - q) = (r * q) * (p - q) := by rw [hrq.mul_eq]
      _ = r * (q * (p - q)) := mul_assoc _ _ _
      _ = 0 := by rw [hqr, mul_zero]
  have hr1_proj : IsStarProjection (r + (p - q)) := hr.add h1 hrp_orth
  have hpq_le : StarProjection.ProjLe (p - q) p := by
    rw [StarProjection.projLe_iff, sub_mul, hp.1.isIdempotentElem.eq, hqp.mul_eq]
  have hr1_le : StarProjection.ProjLe (r + (p - q)) p := by
    rw [StarProjection.projLe_iff, add_mul, (hrq.trans hqp).mul_eq, hpq_le.mul_eq]
  have heq_p : StarProjection.MurrayVonNeumannEquiv p (r + (p - q)) := by
    have hsum : q + (p - q) = p := add_sub_cancel q p
    have h12 := heq.add hq h1 hr h1 hqr hrp_orth (StarProjection.murrayVonNeumannEquiv_refl h1)
    rwa [hsum] at h12
  have hfull := hp.2 (r + (p - q)) hr1_proj hr1_le heq_p
  exact add_right_cancel (hfull.trans (add_sub_cancel q p).symm)

lemma isFiniteProjection_one_corner {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) (hpfin : StarProjection.IsFiniteProjection p) :
    StarProjection.IsFiniteProjection
      (1 : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) := by
  let hp' := isStarProjection_coe hp
  let ι := cornerEmbed M p.2 hp'
  have hι1 : ι 1 = p := Subtype.ext (liftCornerOp_one hp')
  refine StarProjection.isFiniteProjection_iff.mpr ⟨.one _, fun q hq _ heq ↦ ?_⟩
  have hιq : IsStarProjection (ι q) := hq.map ι
  have hιq_le : StarProjection.ProjLe (ι q) p :=
    StarProjection.projLe_iff.mpr <| Subtype.ext (mul_liftCornerOp_eq hp' q.1).2
  have hι_eq : StarProjection.MurrayVonNeumannEquiv p (ι q) := by
    have h0 := heq.map ι
    rwa [hι1] at h0
  exact cornerEmbed_injective M p.2 hp'
    ((hpfin.2 (ι q) hιq hιq_le hι_eq).trans hι1.symm)

lemma isDiffuse_of_no_abelian [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0) :
    StarProjection.IsDiffuse M := by
  rw [StarProjection.isDiffuse_iff]
  intro q hq
  obtain ⟨a, b, ha, hb, hab0, hab, heq⟩ :=
    exists_halving_of_no_abelian hno_ab hq.isStarProjection
  have ha_le : StarProjection.ProjLe a q := by
    rw [StarProjection.projLe_iff, ← hab, mul_add, ha.isIdempotentElem.eq, hab0, add_zero]
  rcases hq.eq_zero_or_eq_of_projLe ha ha_le with rfl | rfl
  · rw [zero_add] at hab; subst hab
    exact hq.ne_zero (eq_zero_of_murrayVonNeumannEquiv_zero' heq.symm)
  · have hb0 : b = 0 := add_left_cancel (hab.trans (add_zero a).symm)
    subst hb0
    exact hq.ne_zero (eq_zero_of_murrayVonNeumannEquiv_zero' heq)

/-- Partial sum of the first `m` dyadic projections at level `k`. -/
noncomputable def dyadicSum {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) (k m : ℕ) : M :=
  ∑ i : Fin (2 ^ k), if i.1 < m then e k i else 0

theorem dyadicSum_def {M : VonNeumannAlgebra H} (e : ∀ k : ℕ, Fin (2 ^ k) → M) (k m : ℕ) :
    dyadicSum e k m = ∑ i : Fin (2 ^ k), if i.1 < m then e k i else 0 := rfl

lemma isStarProjection_dyadicSum {M : VonNeumannAlgebra H}
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0) (k m : ℕ) :
    IsStarProjection (dyadicSum e k m) := by
  refine isStarProjection_finset_sum Finset.univ _ (fun i _ ↦ ?_) (fun i _ j _ hij ↦ ?_)
  · split_ifs
    · exact he_proj k i
    · exact .zero M
  · split_ifs
    · exact he_orth k i j hij
    · simp
    · simp
    · simp

@[simp] lemma dyadicSum_zero {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) (k : ℕ) :
    dyadicSum e k 0 = 0 := by
  simp [dyadicSum]

lemma dyadicSum_full {M : VonNeumannAlgebra H} {e : ∀ k : ℕ, Fin (2 ^ k) → M}
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1) (k : ℕ) {m : ℕ} (hm : 2 ^ k ≤ m) :
    dyadicSum e k m = 1 := by
  rw [dyadicSum, ← he_sum k]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le i.isLt hm) h]

lemma dyadicSum_projLe {M : VonNeumannAlgebra H}
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0) (k : ℕ)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    StarProjection.ProjLe (dyadicSum e k m₁) (dyadicSum e k m₂) := by
  rw [StarProjection.projLe_iff]
  dsimp [dyadicSum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : i.1 < m₁
  · have h2 : i.1 < m₂ := lt_of_lt_of_le h1 hm
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), Finset.mul_sum, Finset.sum_eq_single i]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), (he_proj k i).isIdempotentElem.eq]
    · intro j _ hji; split_ifs
      · exact he_orth k i j hji.symm
      · simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]

lemma dyadicSum_add {M : VonNeumannAlgebra H}
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (k : ℕ) {m n : ℕ} (hmn : m + n ≤ 2 ^ k) :
    ∃ R : M, IsStarProjection R ∧ dyadicSum e k m * R = 0 ∧
      dyadicSum e k m + R = dyadicSum e k (m + n) ∧
      StarProjection.MurrayVonNeumannEquiv R (dyadicSum e k n) := by
  let R : M := ∑ i : Fin (2 ^ k), if m ≤ i.1 ∧ i.1 < m + n then e k i else 0
  have hR_proj : IsStarProjection R := by
    refine isStarProjection_finset_sum Finset.univ _ (fun i _ ↦ ?_) (fun i _ j _ hij ↦ ?_)
    · split_ifs
      · exact he_proj k i
      · exact .zero M
    · split_ifs
      · exact he_orth k i j hij
      · simp
      · simp
      · simp
  have hSR_orth : dyadicSum e k m * R = 0 := by
    dsimp [dyadicSum, R]
    rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h1 h2
    · exact he_orth k i j (fun h ↦ by subst h; omega)
    · simp
    · simp
    · simp
  have hSR_sum : dyadicSum e k m + R = dyadicSum e k (m + n) := by
    dsimp [dyadicSum, R]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : i.1 < m
    · simp [h1, show i.1 < m + n by omega]
    · by_cases h2 : i.1 < m + n
      · simp [h1, h2, show m ≤ i.1 by omega]
      · simp [h1, h2]
  have hR_eq_fin : R = ∑ j : Fin n, e k ⟨m + j.1, by omega⟩ := by
    dsimp [R]
    have hsplit : (∑ i : Fin (2 ^ k), if m ≤ i.1 ∧ i.1 < m + n then e k i else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ m ≤ i.1 ∧ i.1 < m + n),
          e k i := by
      rw [Finset.sum_filter]
    rw [hsplit]
    symm
    refine Finset.sum_bij (s := (Finset.univ : Finset (Fin n)))
      (t := Finset.univ.filter (fun i : Fin (2 ^ k) ↦ m ≤ i.1 ∧ i.1 < m + n))
      (fun j _ ↦ (⟨m + j.1, by omega⟩ : Fin (2 ^ k)))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by
        have := congrArg (Fin.val (n := 2 ^ k)) h; dsimp at this; omega))
      (fun i hi ↦ by
        have hi' := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.1 - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ ↦ rfl)
  have hSn_eq_fin : dyadicSum e k n = ∑ j : Fin n, e k ⟨j.1, by omega⟩ := by
    dsimp [dyadicSum]
    have hsplit : (∑ i : Fin (2 ^ k), if i.1 < n then e k i else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < n), e k i := by
      rw [Finset.sum_filter]
    rw [hsplit]
    symm
    refine Finset.sum_bij (s := (Finset.univ : Finset (Fin n)))
      (t := Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < n))
      (fun j _ ↦ (⟨j.1, by omega⟩ : Fin (2 ^ k)))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; exact j.isLt⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val (n := 2 ^ k)) h))
      (fun i hi ↦ by
        have hi' := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.1, hi'⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hR_equiv : StarProjection.MurrayVonNeumannEquiv R (dyadicSum e k n) := by
    rw [hR_eq_fin, hSn_eq_fin]
    refine murrayVonNeumannEquiv_finset_sum Finset.univ
      (fun j _ ↦ he_proj k _) (fun j _ ↦ he_proj k _)
      (fun j₁ _ j₂ _ hij ↦ he_orth k _ _ (fun h ↦ hij (Fin.ext (by
        have := congrArg (Fin.val (n := 2 ^ k)) h; dsimp at this; omega))))
      (fun j₁ _ j₂ _ hij ↦ he_orth k _ _ (fun h ↦ hij (Fin.ext (by
        have := congrArg (Fin.val (n := 2 ^ k)) h; dsimp at this; omega))))
      (fun j _ ↦ he_equiv k _ _)
  exact ⟨R, hR_proj, hSR_orth, hSR_sum, hR_equiv⟩

lemma dyadicSum_subequiv_iff {M : VonNeumannAlgebra H}
    (h1ne0 : (1 : M) ≠ 0) (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    (k : ℕ) {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ 2 ^ k) (_hm₂ : m₂ ≤ 2 ^ k) :
    StarProjection.MurrayVonNeumannSubequiv (dyadicSum e k m₁) (dyadicSum e k m₂) ↔
      m₁ ≤ m₂ := by
  constructor
  · intro hsub
    by_contra hlt
    have hm21 : m₂ + 1 ≤ m₁ := not_le.mp hlt
    have hm2_le : m₂ + 1 ≤ 2 ^ k := hm21.trans hm₁
    have hS1_proj := isStarProjection_dyadicSum he_proj he_orth k m₁
    have hS2_proj := isStarProjection_dyadicSum he_proj he_orth k m₂
    have hS21_proj := isStarProjection_dyadicSum he_proj he_orth k (m₂ + 1)
    have hS1_fin : StarProjection.IsFiniteProjection (dyadicSum e k m₁) :=
      isFiniteProjection_of_projLe_aux hfin1 hS1_proj (StarProjection.projLe_one_right _)
    obtain ⟨r, hr, hr_le, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
    have hle_S1 : StarProjection.ProjLe r (dyadicSum e k m₁) :=
      hr_le.trans ((dyadicSum_projLe he_proj he_orth k (Nat.le_succ m₂)).trans
        (dyadicSum_projLe he_proj he_orth k hm21))
    have hr_eq : r = dyadicSum e k m₁ := hS1_fin.2 r hr hle_S1 heq
    have hS21_le_S2 : StarProjection.ProjLe (dyadicSum e k (m₂ + 1)) (dyadicSum e k m₂) := by
      have h1 : StarProjection.ProjLe (dyadicSum e k (m₂ + 1)) (dyadicSum e k m₁) :=
        dyadicSum_projLe he_proj he_orth k hm21
      rw [← hr_eq] at h1
      exact h1.trans hr_le
    have hS21_eq : dyadicSum e k (m₂ + 1) = dyadicSum e k m₂ :=
      hS21_le_S2.antisymm hS21_proj hS2_proj (dyadicSum_projLe he_proj he_orth k (Nat.le_succ m₂))
    obtain ⟨R, hR_proj, _, hR_sum, hR_eq⟩ :=
      dyadicSum_add he_proj he_orth he_equiv k (n := 1) hm2_le
    have hR0 : R = 0 := by
      have := hR_sum.trans hS21_eq
      exact add_left_cancel (this.trans (add_zero (dyadicSum e k m₂)).symm)
    have hS1_eq0 : dyadicSum e k 1 = 0 :=
      eq_zero_of_murrayVonNeumannEquiv_zero' (hR0 ▸ hR_eq).symm
    have he0_eq0 : e k ⟨0, pow_pos (by decide) k⟩ = 0 := by
      have h1 : dyadicSum e k 1 = e k ⟨0, pow_pos (by decide) k⟩ := by
        dsimp [dyadicSum]
        rw [Finset.sum_eq_single ⟨0, pow_pos (by decide) k⟩]
        · simp
        · intro j _ hj
          have hj0 : ¬ j.1 < 1 := fun h ↦ hj (Fin.ext (by dsimp; omega))
          simp [hj0]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact h1.symm.trans hS1_eq0
    have hall0 : ∀ i : Fin (2 ^ k), e k i = 0 := fun i ↦
      eq_zero_of_murrayVonNeumannEquiv_zero'
        (he0_eq0 ▸ (he_equiv k i ⟨0, pow_pos (by decide) k⟩))
    have h1eq0 : (1 : M) = 0 := by
      rw [← he_sum k]
      exact Finset.sum_eq_zero fun i _ ↦ hall0 i
    exact h1ne0 h1eq0
  · intro hm
    exact (dyadicSum_projLe he_proj he_orth k hm).murrayVonNeumannSubequiv
      (isStarProjection_dyadicSum he_proj he_orth k m₁)

lemma murrayVonNeumannEquiv_of_partition_le {M : VonNeumannAlgebra H}
    (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {n : ℕ} (hn : 0 < n) {p q : Fin n → M}
    (hp : ∀ i, IsStarProjection (p i)) (hq : ∀ i, IsStarProjection (q i))
    (hp_orth : ∀ i j, i ≠ j → p i * p j = 0)
    (hq_orth : ∀ i j, i ≠ j → q i * q j = 0)
    (hp_eq : ∀ i j, StarProjection.MurrayVonNeumannEquiv (p i) (p j))
    (hq_eq : ∀ i j, StarProjection.MurrayVonNeumannEquiv (q i) (q j))
    (hp_sum : ∑ i : Fin n, p i = 1) (_hq_sum : ∑ i : Fin n, q i = 1)
    (hle : StarProjection.MurrayVonNeumannSubequiv (p ⟨0, hn⟩) (q ⟨0, hn⟩)) :
    StarProjection.MurrayVonNeumannEquiv (p ⟨0, hn⟩) (q ⟨0, hn⟩) := by
  have hsub : ∀ i : Fin n, StarProjection.MurrayVonNeumannSubequiv (p i) (q i) := fun i ↦
    (((hp_eq i ⟨0, hn⟩).murrayVonNeumannSubequiv (hp ⟨0, hn⟩)).trans
      (hp i) (hp ⟨0, hn⟩) hle).trans
      (hp i) (hq ⟨0, hn⟩) ((hq_eq ⟨0, hn⟩ i).murrayVonNeumannSubequiv (hq i))
  choose r hr hrq hpr using fun i ↦ StarProjection.murrayVonNeumannSubequiv_iff.mp (hsub i)
  have hr_orth : ∀ i j, i ≠ j → r i * r j = 0 := fun i j hij ↦ by
    calc r i * r j = (r i * q i) * (q j * r j) := by
          rw [(hrq i).mul_eq, (hrq j).mul_eq_right (hr j) (hq j)]
      _ = r i * ((q i * q j) * r j) := by simp only [mul_assoc]
      _ = 0 := by rw [hq_orth i j hij, zero_mul, mul_zero]
  have hr_sum_proj : IsStarProjection (∑ i : Fin n, r i) :=
    isStarProjection_finset_sum Finset.univ r (fun i _ ↦ hr i) (fun i _ j _ ↦ hr_orth i j)
  have heq1 : StarProjection.MurrayVonNeumannEquiv (1 : M) (∑ i : Fin n, r i) := by
    rw [← hp_sum]
    exact murrayVonNeumannEquiv_finset_sum Finset.univ (fun i _ ↦ hp i) (fun i _ ↦ hr i)
      (fun i _ j _ ↦ hp_orth i j) (fun i _ j _ ↦ hr_orth i j) (fun i _ ↦ hpr i)
  have hr_sum_eq1 : ∑ i : Fin n, r i = 1 :=
    hfin1.2 _ hr_sum_proj (StarProjection.projLe_one_right _) heq1
  have hr0 : r ⟨0, hn⟩ = q ⟨0, hn⟩ := by
    calc r ⟨0, hn⟩ = q ⟨0, hn⟩ * r ⟨0, hn⟩ :=
          ((hrq ⟨0, hn⟩).mul_eq_right (hr ⟨0, hn⟩) (hq ⟨0, hn⟩)).symm
      _ = ∑ i : Fin n, q ⟨0, hn⟩ * r i := by
          symm
          refine Finset.sum_eq_single (⟨0, hn⟩ : Fin n) (fun i _ hi ↦ ?_)
            (fun h ↦ absurd (Finset.mem_univ _) h)
          rw [← (hrq i).mul_eq_right (hr i) (hq i), ← mul_assoc, hq_orth ⟨0, hn⟩ i hi.symm,
            zero_mul]
      _ = q ⟨0, hn⟩ * ∑ i : Fin n, r i := (Finset.mul_sum _ _ _).symm
      _ = q ⟨0, hn⟩ := by rw [hr_sum_eq1, mul_one]
  exact hr0 ▸ hpr ⟨0, hn⟩

lemma murrayVonNeumannEquiv_of_partition {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M) (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {n : ℕ} (hn : 0 < n) {p q : Fin n → M}
    (hp : ∀ i, IsStarProjection (p i)) (hq : ∀ i, IsStarProjection (q i))
    (hp_orth : ∀ i j, i ≠ j → p i * p j = 0)
    (hq_orth : ∀ i j, i ≠ j → q i * q j = 0)
    (hp_eq : ∀ i j, StarProjection.MurrayVonNeumannEquiv (p i) (p j))
    (hq_eq : ∀ i j, StarProjection.MurrayVonNeumannEquiv (q i) (q j))
    (hp_sum : ∑ i : Fin n, p i = 1) (hq_sum : ∑ i : Fin n, q i = 1) :
    StarProjection.MurrayVonNeumannEquiv (p ⟨0, hn⟩) (q ⟨0, hn⟩) := by
  rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral
      hPC (hp ⟨0, hn⟩) (hq ⟨0, hn⟩) with h | h
  · exact murrayVonNeumannEquiv_of_partition_le hfin1 hn hp hq hp_orth hq_orth hp_eq hq_eq
      hp_sum hq_sum h
  · exact (murrayVonNeumannEquiv_of_partition_le hfin1 hn hq hp hq_orth hp_orth hq_eq hp_eq
      hq_sum hp_sum h).symm

lemma dyadicSum_double {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M) (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    (k : ℕ) {m : ℕ} (_hm : m ≤ 2 ^ k) :
    StarProjection.MurrayVonNeumannEquiv (dyadicSum e k m) (dyadicSum e (k + 1) (2 * m)) := by
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
  let g : Fin (2 ^ k) → M := fun i ↦
    e (k + 1) ⟨2 * i.1, by omega⟩ + e (k + 1) ⟨2 * i.1 + 1, by omega⟩
  have hg_proj : ∀ i, IsStarProjection (g i) := fun i ↦
    (he_proj (k + 1) _).add (he_proj (k + 1) _)
      (he_orth (k + 1) _ _ (fun h ↦ by
        have := congrArg (Fin.val (n := 2 ^ (k + 1))) h; dsimp at this; omega))
  have hg_orth : ∀ i j, i ≠ j → g i * g j = 0 := fun i j hij ↦ by
    dsimp [g]
    have hne : ∀ a b : ℕ, a < 2 → b < 2 → 2 * i.1 + a ≠ 2 * j.1 + b := fun a b ha hb h ↦
      hij (Fin.ext (by omega))
    rw [add_mul, mul_add, mul_add]
    rw [he_orth (k + 1) _ _ (fun h ↦ hne 0 0 (by decide) (by decide)
          (congrArg (Fin.val (n := 2 ^ (k + 1))) h)),
      he_orth (k + 1) _ _ (fun h ↦ hne 0 1 (by decide) (by decide)
          (congrArg (Fin.val (n := 2 ^ (k + 1))) h)),
      he_orth (k + 1) _ _ (fun h ↦ hne 1 0 (by decide) (by decide)
          (congrArg (Fin.val (n := 2 ^ (k + 1))) h)),
      he_orth (k + 1) _ _ (fun h ↦ hne 1 1 (by decide) (by decide)
          (congrArg (Fin.val (n := 2 ^ (k + 1))) h))]
    simp
  have hg_equiv : ∀ i j, StarProjection.MurrayVonNeumannEquiv (g i) (g j) := fun i j ↦ by
    dsimp [g]
    exact (he_equiv (k + 1) _ _).add (he_proj (k + 1) _) (he_proj (k + 1) _)
      (he_proj (k + 1) _) (he_proj (k + 1) _)
      (he_orth (k + 1) _ _ (fun h ↦ by
        have := congrArg (Fin.val (n := 2 ^ (k + 1))) h; dsimp at this; omega))
      (he_orth (k + 1) _ _ (fun h ↦ by
        have := congrArg (Fin.val (n := 2 ^ (k + 1))) h; dsimp at this; omega))
      (he_equiv (k + 1) _ _)
  have hg_sum : ∑ i : Fin (2 ^ k), g i = 1 := by
    rw [← he_sum (k + 1)]
    let φ : Fin (2 ^ k) × Fin 2 → Fin (2 ^ (k + 1)) := fun x ↦
      ⟨2 * x.1.1 + x.2.1, by omega⟩
    have hbij : ∑ x : Fin (2 ^ k) × Fin 2, e (k + 1) (φ x) =
        ∑ j : Fin (2 ^ (k + 1)), e (k + 1) j := by
      refine Finset.sum_bij (fun x _ ↦ φ x)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
      · intro x _ y _ hxy
        have hval := congrArg (Fin.val (n := 2 ^ (k + 1))) hxy
        dsimp [φ] at hval
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro j _
        exact ⟨(⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩),
          Finset.mem_univ _, Fin.ext (by dsimp [φ]; omega)⟩
    rw [← hbij, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_two]; rfl
  have he0_g0 : StarProjection.MurrayVonNeumannEquiv
      (e k ⟨0, pow_pos (by decide) k⟩) (g ⟨0, pow_pos (by decide) k⟩) :=
    murrayVonNeumannEquiv_of_partition hPC hfin1 (pow_pos (by decide) k) (he_proj k) hg_proj
      (he_orth k) hg_orth (he_equiv k) hg_equiv (he_sum k) hg_sum
  have hg_all : ∀ i : Fin (2 ^ k), StarProjection.MurrayVonNeumannEquiv (e k i) (g i) := fun i ↦
    ((he_equiv k i ⟨0, pow_pos (by decide) k⟩).trans
      (he_proj k _) (he_proj k _) (hg_proj _) he0_g0).trans
      (he_proj k _) (hg_proj _) (hg_proj _) (hg_equiv _ _)
  have hS_k : dyadicSum e k m =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < m), e k i := by
    dsimp [dyadicSum]; rw [Finset.sum_filter]
  have hS_k1 : dyadicSum e (k + 1) (2 * m) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < m), g i := by
    dsimp [dyadicSum]
    conv_lhs => rw [← Finset.sum_filter]
    let φ : Fin (2 ^ k) × Fin 2 → Fin (2 ^ (k + 1)) := fun x ↦
      ⟨2 * x.1.1 + x.2.1, by omega⟩
    have hbij :
        ∑ x ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < m) ×ˢ
            (Finset.univ : Finset (Fin 2)),
          e (k + 1) (φ x) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ (k + 1)) ↦ j.1 < 2 * m), e (k + 1) j := by
      refine Finset.sum_bij (fun x _ ↦ φ x) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro x hx
        have hx1 := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [φ]; omega⟩
      · intro x _ y _ hxy
        have hval := congrArg (Fin.val (n := 2 ^ (k + 1))) hxy
        dsimp [φ] at hval
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        refine ⟨(⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Finset.mem_univ _⟩,
          Fin.ext (by dsimp [φ]; omega)⟩
    rw [← hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_two]; rfl
  rw [hS_k, hS_k1]
  exact murrayVonNeumannEquiv_finset_sum _ (fun i _ ↦ he_proj k i) (fun i _ ↦ hg_proj i)
    (fun i _ j _ ↦ he_orth k i j) (fun i _ j _ ↦ hg_orth i j) (fun i _ ↦ hg_all i)

/-- Set of dyadic counts `m` whose partial sum subequates to `q`. -/
noncomputable def dyadicFinset {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) (q : M) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 ^ k + 1)).filter
    (fun m ↦ StarProjection.MurrayVonNeumannSubequiv (dyadicSum e k m) q)

lemma dyadicFinset_nonempty {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) {q : M} (_hq : IsStarProjection q) (k : ℕ) :
    (dyadicFinset e q k).Nonempty := by
  classical
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩⟩
  rw [dyadicSum_zero]
  exact (StarProjection.projLe_zero_left q).murrayVonNeumannSubequiv (.zero M)

/-- Maximum dyadic count `m` at level `k` whose partial sum subequates to `q`. -/
noncomputable def dyadicCount {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) (q : M) (k : ℕ) : ℕ :=
  have _ : (dyadicFinset e q k).Nonempty := by
    classical
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩⟩
    rw [dyadicSum_zero]
    exact (StarProjection.projLe_zero_left q).murrayVonNeumannSubequiv (IsStarProjection.zero M)
  (dyadicFinset e q k).max' (by assumption)

lemma dyadicCount_mem {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) {q : M} (hq : IsStarProjection q) (k : ℕ) :
    dyadicCount e q k ∈ dyadicFinset e q k :=
  Finset.max'_mem _ (dyadicFinset_nonempty e hq k)

lemma dyadicCount_le {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) {q : M} (hq : IsStarProjection q) (k : ℕ) :
    dyadicCount e q k ≤ 2 ^ k := by
  classical
  have hmem := (Finset.mem_filter.mp (dyadicCount_mem e hq k)).1
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)

lemma dyadicCount_subequiv {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) {q : M} (hq : IsStarProjection q) (k : ℕ) :
    StarProjection.MurrayVonNeumannSubequiv (dyadicSum e k (dyadicCount e q k)) q := by
  classical
  exact (Finset.mem_filter.mp (dyadicCount_mem e hq k)).2

lemma le_dyadicCount {M : VonNeumannAlgebra H}
    (e : ∀ k : ℕ, Fin (2 ^ k) → M) {q : M} {k m : ℕ} (hm : m ≤ 2 ^ k)
    (hsub : StarProjection.MurrayVonNeumannSubequiv (dyadicSum e k m) q) :
    m ≤ dyadicCount e q k := by
  classical
  refine Finset.le_max' (dyadicFinset e q k) m ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hsub⟩

lemma subequiv_dyadicCount_succ {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    {q : M} (hq : IsStarProjection q) (k : ℕ) (hlt : dyadicCount e q k < 2 ^ k) :
    StarProjection.MurrayVonNeumannSubequiv q (dyadicSum e k (dyadicCount e q k + 1)) := by
  have hnot : ¬ StarProjection.MurrayVonNeumannSubequiv
      (dyadicSum e k (dyadicCount e q k + 1)) q := fun hsub ↦ by
    have hle := le_dyadicCount e (by omega : dyadicCount e q k + 1 ≤ 2 ^ k) hsub
    omega
  exact (murrayVonNeumannSubequiv_or_of_isProjectionCentral hPC
    (isStarProjection_dyadicSum he_proj he_orth k (dyadicCount e q k + 1)) hq).resolve_left hnot

lemma dyadicCount_double_le {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M) (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    {q : M} (hq : IsStarProjection q) (k : ℕ) :
    2 * dyadicCount e q k ≤ dyadicCount e q (k + 1) := by
  have hle := dyadicCount_le e hq k
  have hpow : 2 * dyadicCount e q k ≤ 2 ^ (k + 1) := by rw [pow_succ']; omega
  refine le_dyadicCount e hpow ?_
  have hdbl := (dyadicSum_double hPC hfin1 he_proj he_orth he_equiv he_sum k hle).symm
  exact (hdbl.murrayVonNeumannSubequiv (isStarProjection_dyadicSum he_proj he_orth k _)).trans
    (isStarProjection_dyadicSum he_proj he_orth (k + 1) _)
    (isStarProjection_dyadicSum he_proj he_orth k _)
    (dyadicCount_subequiv e hq k)

lemma dyadicCount_succ_le {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M) (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    {q : M} (hq : IsStarProjection q) (k : ℕ) :
    dyadicCount e q (k + 1) ≤ 2 * dyadicCount e q k + 1 := by
  by_cases hfull : dyadicCount e q k = 2 ^ k
  · have hle := dyadicCount_le e hq (k + 1)
    rw [pow_succ'] at hle; omega
  · have hlt : dyadicCount e q k < 2 ^ k := lt_of_le_of_ne (dyadicCount_le e hq k) hfull
    by_contra hgt
    have hge : 2 * (dyadicCount e q k + 1) ≤ dyadicCount e q (k + 1) := by omega
    have hsub1 : StarProjection.MurrayVonNeumannSubequiv
        (dyadicSum e (k + 1) (2 * (dyadicCount e q k + 1))) q :=
      ((dyadicSum_projLe he_proj he_orth (k + 1) hge).murrayVonNeumannSubequiv
        (isStarProjection_dyadicSum he_proj he_orth (k + 1) _)).trans
        (isStarProjection_dyadicSum he_proj he_orth (k + 1) _)
        (isStarProjection_dyadicSum he_proj he_orth (k + 1) _)
        (dyadicCount_subequiv e hq (k + 1))
    have hdbl := dyadicSum_double hPC hfin1 he_proj he_orth he_equiv he_sum k
      (Nat.succ_le_of_lt hlt)
    have hsub2 : StarProjection.MurrayVonNeumannSubequiv
        (dyadicSum e k (dyadicCount e q k + 1)) q :=
      (hdbl.murrayVonNeumannSubequiv (isStarProjection_dyadicSum he_proj he_orth (k + 1) _)).trans
        (isStarProjection_dyadicSum he_proj he_orth k _)
        (isStarProjection_dyadicSum he_proj he_orth (k + 1) _) hsub1
    have hcontra := le_dyadicCount e (Nat.succ_le_of_lt hlt) hsub2
    omega

lemma dyadicCount_mono {M : VonNeumannAlgebra H}
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    {q₁ q₂ : M} (hq₁ : IsStarProjection q₁) (_hq₂ : IsStarProjection q₂)
    (hsub : StarProjection.MurrayVonNeumannSubequiv q₁ q₂) (k : ℕ) :
    dyadicCount e q₁ k ≤ dyadicCount e q₂ k := by
  refine le_dyadicCount e (dyadicCount_le e hq₁ k) ?_
  exact (dyadicCount_subequiv e hq₁ k).trans
    (isStarProjection_dyadicSum he_proj he_orth k _) hq₁ hsub

lemma dyadicCount_congr {M : VonNeumannAlgebra H}
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    {q₁ q₂ : M} (hq₁ : IsStarProjection q₁) (hq₂ : IsStarProjection q₂)
    (heq : StarProjection.MurrayVonNeumannEquiv q₁ q₂) (k : ℕ) :
    dyadicCount e q₁ k = dyadicCount e q₂ k :=
  le_antisymm
    (dyadicCount_mono he_proj he_orth hq₁ hq₂ (heq.murrayVonNeumannSubequiv hq₂) k)
    (dyadicCount_mono he_proj he_orth hq₂ hq₁ (heq.symm.murrayVonNeumannSubequiv hq₁) k)

lemma dyadicCount_add_ge {M : VonNeumannAlgebra H}
    (h1ne0 : (1 : M) ≠ 0) (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1)
    {q₁ q₂ : M} (hq₁ : IsStarProjection q₁) (hq₂ : IsStarProjection q₂)
    (horth : q₁ * q₂ = 0) (k : ℕ) :
    dyadicCount e q₁ k + dyadicCount e q₂ k ≤ dyadicCount e (q₁ + q₂) k := by
  set c₁ := dyadicCount e q₁ k
  set c₂ := dyadicCount e q₂ k
  have hc₁ : c₁ ≤ 2 ^ k := dyadicCount_le e hq₁ k
  have hc₂ : c₂ ≤ 2 ^ k := dyadicCount_le e hq₂ k
  have hsum_le : c₁ + c₂ ≤ 2 ^ k := by
    by_contra hgt
    have hlt : 2 ^ k < c₁ + c₂ := not_le.mp hgt
    set m := 2 ^ k - c₁
    have hm1 : m + 1 ≤ c₂ := by omega
    have hm_le : m + 1 ≤ 2 ^ k := hm1.trans hc₂
    obtain ⟨R₁, hR₁_proj, hS_R₁, hR₁_sum, hR₁_eq⟩ :=
      dyadicSum_add he_proj he_orth he_equiv k (m := m) (n := 1) hm_le
    have hS1_sub : StarProjection.MurrayVonNeumannSubequiv (dyadicSum e k (m + 1)) q₂ :=
      ((dyadicSum_projLe he_proj he_orth k hm1).murrayVonNeumannSubequiv
        (isStarProjection_dyadicSum he_proj he_orth k (m + 1))).trans
        (isStarProjection_dyadicSum he_proj he_orth k (m + 1))
        (isStarProjection_dyadicSum he_proj he_orth k c₂) (dyadicCount_subequiv e hq₂ k)
    obtain ⟨u, hu, huq₂, heq_u⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hS1_sub
    have heq_u' : StarProjection.MurrayVonNeumannEquiv (dyadicSum e k m + R₁) u := by
      rwa [hR₁_sum]
    rcases heq_u' with ⟨w, hw1, hw2⟩
    let u₀ : M := w * dyadicSum e k m * star w
    let u₁ : M := w * R₁ * star w
    have hSm_proj := isStarProjection_dyadicSum he_proj he_orth k m
    have hSm_le : StarProjection.ProjLe (dyadicSum e k m) (dyadicSum e k m + R₁) := by
      rw [StarProjection.projLe_iff, mul_add, hSm_proj.isIdempotentElem.eq, hS_R₁, add_zero]
    have hR₁_le : StarProjection.ProjLe R₁ (dyadicSum e k m + R₁) := by
      rw [StarProjection.projLe_iff, mul_add,
        StarProjection.mul_eq_zero_symm_of_isStarProjection hSm_proj hR₁_proj hS_R₁,
        hR₁_proj.isIdempotentElem.eq, zero_add]
    have hu₀_proj : IsStarProjection u₀ :=
      isStarProjection_conj_of_projLe hSm_proj (hw1 ▸ hSm_le)
    have hu₁_proj : IsStarProjection u₁ :=
      isStarProjection_conj_of_projLe hR₁_proj (hw1 ▸ hR₁_le)
    have hu₀_eq : StarProjection.MurrayVonNeumannEquiv (dyadicSum e k m) u₀ :=
      murrayVonNeumannEquiv_conj_of_projLe hSm_proj (hw1 ▸ hSm_le)
    have hu₁_eq : StarProjection.MurrayVonNeumannEquiv R₁ u₁ :=
      murrayVonNeumannEquiv_conj_of_projLe hR₁_proj (hw1 ▸ hR₁_le)
    have hu₀₁_orth : u₀ * u₁ = 0 := by
      dsimp [u₀, u₁]
      rw [conj_mul_conj_of_projLe (hw1 ▸ hSm_le), hS_R₁, mul_zero, zero_mul]
    have hu₀₁_sum : u₀ + u₁ = u := by
      dsimp [u₀, u₁]
      calc w * dyadicSum e k m * star w + w * R₁ * star w
          = w * (dyadicSum e k m + R₁) * star w := by rw [mul_add, add_mul]
        _ = w * (star w * w) * star w := by rw [hw1]
        _ = (w * star w) * (w * star w) := by simp only [mul_assoc]
        _ = u := by rw [hw2, hu.isIdempotentElem.eq]
    have hu₀_le_u : StarProjection.ProjLe u₀ u := by
      rw [StarProjection.projLe_iff, ← hu₀₁_sum, mul_add, hu₀_proj.isIdempotentElem.eq,
        hu₀₁_orth, add_zero]
    have hu₁_le_u : StarProjection.ProjLe u₁ u := by
      rw [StarProjection.projLe_iff, ← hu₀₁_sum, mul_add,
        StarProjection.mul_eq_zero_symm_of_isStarProjection hu₀_proj hu₁_proj hu₀₁_orth,
        hu₁_proj.isIdempotentElem.eq, zero_add]
    have hu₁_ne0 : u₁ ≠ 0 := fun h0 ↦ by
      have hR1_0 : R₁ = 0 := eq_zero_of_murrayVonNeumannEquiv_zero' (h0 ▸ hu₁_eq)
      have hS1_0 : dyadicSum e k 1 = 0 :=
        eq_zero_of_murrayVonNeumannEquiv_zero' (hR1_0 ▸ hR₁_eq).symm
      have he0_0 : e k ⟨0, pow_pos (by decide) k⟩ = 0 := by
        have h1 : dyadicSum e k 1 = e k ⟨0, pow_pos (by decide) k⟩ := by
          dsimp [dyadicSum]
          rw [Finset.sum_eq_single ⟨0, pow_pos (by decide) k⟩]
          · simp
          · intro j _ hj; simp [show ¬ j.1 < 1 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact h1.symm.trans hS1_0
      exact h1ne0 (by
        rw [← he_sum k]
        exact Finset.sum_eq_zero fun i _ ↦
          eq_zero_of_murrayVonNeumannEquiv_zero'
            (he0_0 ▸ (he_equiv k i ⟨0, pow_pos (by decide) k⟩)))
    obtain ⟨v, hv, hvq₁, heq_v⟩ :=
      StarProjection.murrayVonNeumannSubequiv_iff.mp (dyadicCount_subequiv e hq₁ k)
    have hvu₀_orth : v * u₀ = 0 := by
      have hu₀_q₂ : StarProjection.ProjLe u₀ q₂ := hu₀_le_u.trans huq₂
      calc v * u₀ = (v * q₁) * (q₂ * u₀) := by
            rw [hvq₁.mul_eq, hu₀_q₂.mul_eq_right hu₀_proj hq₂]
        _ = v * ((q₁ * q₂) * u₀) := by simp only [mul_assoc]
        _ = 0 := by rw [horth, zero_mul, mul_zero]
    have hvu₁_orth : (v + u₀) * u₁ = 0 := by
      have hvu₁ : v * u₁ = 0 := by
        have hu₁_q₂ : StarProjection.ProjLe u₁ q₂ := hu₁_le_u.trans huq₂
        calc v * u₁ = (v * q₁) * (q₂ * u₁) := by
              rw [hvq₁.mul_eq, hu₁_q₂.mul_eq_right hu₁_proj hq₂]
          _ = v * ((q₁ * q₂) * u₁) := by simp only [mul_assoc]
          _ = 0 := by rw [horth, zero_mul, mul_zero]
      rw [add_mul, hvu₁, hu₀₁_orth, add_zero]
    obtain ⟨R, hR_proj, hc₁_R, hsum_1, hR_eq⟩ :=
      dyadicSum_add he_proj he_orth he_equiv k (m := c₁) (n := m) (by omega)
    have hsum_eq1 : dyadicSum e k c₁ + R = 1 :=
      hsum_1.trans (dyadicSum_full he_sum k (by omega))
    have h1_eq : StarProjection.MurrayVonNeumannEquiv (1 : M) (v + u₀) := by
      rw [← hsum_eq1]
      exact heq_v.add (isStarProjection_dyadicSum he_proj he_orth k c₁) hR_proj hv hu₀_proj
        hc₁_R hvu₀_orth (hR_eq.trans hR_proj hSm_proj hu₀_proj hu₀_eq)
    have hvu₀_eq1 : v + u₀ = 1 :=
      hfin1.2 (v + u₀) (hv.add hu₀_proj hvu₀_orth) (StarProjection.projLe_one_right _) h1_eq
    have hu₁_eq0 : u₁ = 0 := by
      calc u₁ = 1 * u₁ := (one_mul u₁).symm
        _ = (v + u₀) * u₁ := by rw [hvu₀_eq1]
        _ = 0 := hvu₁_orth
    exact hu₁_ne0 hu₁_eq0
  obtain ⟨R, hR_proj, hc₁_R, hsum_c, hR_eq⟩ :=
    dyadicSum_add he_proj he_orth he_equiv k (m := c₁) (n := c₂) hsum_le
  refine le_dyadicCount e hsum_le ?_
  rw [← hsum_c]
  have hR_sub : StarProjection.MurrayVonNeumannSubequiv R q₂ :=
    (hR_eq.murrayVonNeumannSubequiv (isStarProjection_dyadicSum he_proj he_orth k c₂)).trans
      hR_proj (isStarProjection_dyadicSum he_proj he_orth k c₂) (dyadicCount_subequiv e hq₂ k)
  exact (dyadicCount_subequiv e hq₁ k).add
    (isStarProjection_dyadicSum he_proj he_orth k c₁) hR_proj hq₁ hq₂ hc₁_R horth hR_sub

lemma dyadicCount_add_le {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M)
    {e : ∀ k : ℕ, Fin (2 ^ k) → M} (he_proj : ∀ k i, IsStarProjection (e k i))
    (he_orth : ∀ k i j, i ≠ j → e k i * e k j = 0)
    (he_equiv : ∀ k i j, StarProjection.MurrayVonNeumannEquiv (e k i) (e k j))
    {q₁ q₂ : M} (hq₁ : IsStarProjection q₁) (hq₂ : IsStarProjection q₂)
    (horth : q₁ * q₂ = 0) (k : ℕ)
    (h1ne0 : (1 : M) ≠ 0) (hfin1 : StarProjection.IsFiniteProjection (1 : M))
    (he_sum : ∀ k, ∑ i : Fin (2 ^ k), e k i = 1) :
    dyadicCount e (q₁ + q₂) k ≤ dyadicCount e q₁ k + dyadicCount e q₂ k + 2 := by
  set c₁ := dyadicCount e q₁ k
  set c₂ := dyadicCount e q₂ k
  set c := dyadicCount e (q₁ + q₂) k
  have hq₁₂ : IsStarProjection (q₁ + q₂) := hq₁.add hq₂ horth
  by_cases hbd : c₁ + c₂ + 2 ≤ 2 ^ k
  · have hlt₁ : c₁ < 2 ^ k := by omega
    have hlt₂ : c₂ < 2 ^ k := by omega
    have hsub₁ := subequiv_dyadicCount_succ hPC he_proj he_orth hq₁ k hlt₁
    have hsub₂ := subequiv_dyadicCount_succ hPC he_proj he_orth hq₂ k hlt₂
    obtain ⟨R, hR_proj, hS_R, hsum_R, hR_eq⟩ :=
      dyadicSum_add he_proj he_orth he_equiv k (m := c₁ + 1) (n := c₂ + 1) (by omega)
    have hsub₂' : StarProjection.MurrayVonNeumannSubequiv q₂ R :=
      hsub₂.trans hq₂ (isStarProjection_dyadicSum he_proj he_orth k (c₂ + 1))
        (hR_eq.symm.murrayVonNeumannSubequiv hR_proj)
    have hq₁₂_sub : StarProjection.MurrayVonNeumannSubequiv
        (q₁ + q₂) (dyadicSum e k (c₁ + c₂ + 2)) := by
      have heq_m : c₁ + 1 + (c₂ + 1) = c₁ + c₂ + 2 := by omega
      rw [← heq_m, ← hsum_R]
      exact hsub₁.add hq₁ hq₂
        (isStarProjection_dyadicSum he_proj he_orth k (c₁ + 1)) hR_proj horth hS_R hsub₂'
    have hc_sub : StarProjection.MurrayVonNeumannSubequiv
        (dyadicSum e k c) (dyadicSum e k (c₁ + c₂ + 2)) :=
      (dyadicCount_subequiv e hq₁₂ k).trans
        (isStarProjection_dyadicSum he_proj he_orth k c) hq₁₂ hq₁₂_sub
    exact (dyadicSum_subequiv_iff h1ne0 hfin1 he_proj he_orth he_equiv he_sum k
      (dyadicCount_le e hq₁₂ k) hbd).mp hc_sub
  · have hc_le := dyadicCount_le e hq₁₂ k
    omega

end TypeIIIProjection

end VonNeumannAlgebra
