/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.SemidirectProduct.CompanionCert

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Root Isolation, Logarithm Bounds, and Invertibility for Companion Certificates

This module proves the root-isolation, logarithm-interval, and matrix-invertibility lemmas
underlying companion certificate verification for `CompanionCert`.

## Main Results

- `factorCert_roots`: extracts exact real and complex roots (with their conjugates) of each factor
  polynomial from `FactorCertValid`, matching the certificate centers and accounting for all roots.
- `logEntry_bounds`: converts `LogEntryValid` into strict positivity of `‖u(z)‖` and rigorous lower
  and upper bounds on `Real.log ‖u(z)‖` for every `z` in the isolating disk `B(c, δ)` with
  `‖z‖ ≤ R - 1`.
- `invCert_det_ne_zero`: proves that any real `r × r` matrix trapped entrywise within the certified
  interval bounds from `InvCertValid` has nonzero determinant, via an `ℓ^∞` perturbation argument.

## References

- G. Levitt and V. Metaftsis, *Rank of mapping tori and companion matrices*,
  Enseign. Math. (2) **58** (2012), no. 1–2, 189–203. DOI: `10.4171/LEM/58-1-9`.
-/

public section

namespace PaperLib.FreeByCyclic

open scoped _root_.Polynomial _root_.Matrix

section RootIsolationAndLogs

private lemma eval_conj_poly (p : Polynomial ℤ) (z : ℂ) :
    Polynomial.eval (star z) (p.map (Int.castRingHom ℂ)) =
      star (Polynomial.eval z (p.map (Int.castRingHom ℂ))) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.map_add, Polynomial.eval_add, star_add, ih₁, ih₂]
  | monomial k a =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Int.coe_castRingHom,
      star_mul', star_pow, Complex.star_def, map_intCast, mul_comm]

private lemma prod_norm_lt_exists {s : Multiset ℂ} {c : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hprod : (s.map fun z ↦ ‖c - z‖).prod < δ ^ s.card) :
    ∃ z ∈ s, ‖c - z‖ < δ := by
  by_contra h
  push Not at h
  have hge : ∀ t : Multiset ℂ, (∀ z ∈ t, δ ≤ ‖c - z‖) →
      δ ^ t.card ≤ (t.map fun z ↦ ‖c - z‖).prod := by
    intro t
    induction t using Multiset.induction_on with
    | empty => intro _; simp
    | cons a t ih =>
      intro ht
      simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
      exact mul_le_mul (ht a (Multiset.mem_cons_self a t))
        (ih fun z hz ↦ ht z (Multiset.mem_cons_of_mem hz)) (pow_nonneg hδ.le _) (norm_nonneg _)
  linarith [hge s h]

private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma eval_eq_prod_sub_roots {p : Polynomial ℤ} (hp : p.Monic) (c : ℂ) :
    Polynomial.eval c (p.map (Int.castRingHom ℂ)) =
      (((p.map (Int.castRingHom ℂ)).roots).map fun z ↦ c - z).prod := by
  set pℂ : Polynomial ℂ := p.map (Int.castRingHom ℂ)
  have hpℂ_monic : pℂ.Monic := hp.map (Int.castRingHom ℂ)
  have hsp : Polynomial.Splits pℂ := IsAlgClosed.splits pℂ
  have hfac := hsp.eq_prod_roots_of_monic hpℂ_monic
  have hev := congrArg (Polynomial.eval c) hfac
  simpa [Polynomial.eval_multiset_prod, Multiset.map_map] using hev

/-- From `FactorCertValid fc`, extract exact lists `reals : List ℝ` and `cx : List ℂ` matching the
certificate centers within radius `qVal fc.2.1` and accounting for all roots of `toPoly fc.1.1`. -/
theorem factorCert_roots {fc : FactorCert} (hfc : FactorCertValid fc) :
    ∃ (reals : List ℝ) (cx : List ℂ),
      reals.length = fc.2.2.1.length ∧
      cx.length = fc.2.2.2.length ∧
      (∀ i (hi : i < reals.length),
        ‖(reals[i] : ℂ) - cqVal (cqOfReal (fc.2.2.1.getD i (0, 1)))‖ < qVal fc.2.1) ∧
      (∀ i (hi : i < cx.length),
        ‖cx[i] - cqVal (fc.2.2.2.getD i (cqOfInt 0))‖ < qVal fc.2.1) ∧
      ((toPoly fc.1.1).map (Int.castRingHom ℂ)).roots =
        ↑(reals.map ((↑) : ℝ → ℂ) ++ cx ++ cx.map star) := by
  obtain ⟨hplen, hplast, _he, hδv, hδpos_q, _hδle1, hre_v, hcx_v, hdeg_eq, _hne, hsep, hsmall⟩ :=
    hfc
  set p : Polynomial ℤ := toPoly fc.1.1
  set pℂ : Polynomial ℂ := p.map (Int.castRingHom ℂ)
  set δ : ℝ := qVal fc.2.1
  set d : ℕ := fc.1.1.length - 1
  set allC : List CQPair := factorAllCenters fc
  have hpm : p.Monic ∧ p.natDegree = d := toPoly_monic_of_last (by omega) hplast
  have hpℂ_monic : pℂ.Monic := hpm.1.map (Int.castRingHom ℂ)
  have hpℂ_deg : pℂ.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hpm.2]
  have hcard : pℂ.roots.card = d := by
    rw [← (IsAlgClosed.splits pℂ).natDegree_eq_card_roots, hpℂ_deg]
  have hδpos : 0 < δ := by
    have := (qLt_iff (qValid_qInt 0) hδv).mp hδpos_q
    simpa [qVal_qInt, δ] using this
  have hallC_len : allC.length = d := by
    simp only [allC, factorAllCenters_def, List.length_append, List.length_map]
    omega
  have hallC_valid : ∀ c ∈ allC, cqValid c := by
    intro c hc
    simp only [allC, factorAllCenters_def, List.mem_append, List.mem_map] at hc
    rcases hc with (⟨x, hx, rfl⟩ | hc) | ⟨w, hw, rfl⟩
    · exact cqValid_cqOfReal (hre_v x hx)
    · exact (hcx_v c hc).1
    · exact cqValid_cqConj (hcx_v w hw).1
  -- For every index i < d, there is a root z_i ∈ pℂ.roots strictly inside B(c_i, δ)
  have hex_root : ∀ i : Fin d,
      ∃ z ∈ pℂ.roots, ‖cqVal (allC.getD i.1 (cqOfInt 0)) - z‖ < δ := by
    intro i
    have hi_lt : i.1 < allC.length := by omega
    have hget : allC.getD i.1 (cqOfInt 0) = allC[i.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]; rfl
    rw [hget]
    set ci := allC[i.1]
    have hci_mem : ci ∈ allC := List.getElem_mem hi_lt
    have hci_v : cqValid ci := hallC_valid ci hci_mem
    have hlt_q := hsmall ci hci_mem
    have hlt_r : ‖Polynomial.eval (cqVal ci) pℂ‖ ^ 2 < (δ ^ 2) ^ d := by
      have h1 := (qLt_iff (qValid_cqNormSq (cqValid_polyEvalCQ fc.1.1 hci_v))
        (qValid_qPow (qValid_qMul hδv hδv) d)).mp hlt_q
      rw [qVal_cqNormSq (cqValid_polyEvalCQ fc.1.1 hci_v), cqVal_polyEvalCQ fc.1.1 hci_v,
        qVal_qPow, qVal_qMul] at h1
      simpa [sq, δ] using h1
    have hlt_norm : ‖Polynomial.eval (cqVal ci) pℂ‖ < δ ^ d := by
      have hpow : (δ ^ d) ^ 2 = (δ ^ 2) ^ d := by ring
      rw [← hpow] at hlt_r
      nlinarith [norm_nonneg (Polynomial.eval (cqVal ci) pℂ), pow_nonneg hδpos.le d]
    rw [eval_eq_prod_sub_roots hpm.1 (cqVal ci), norm_multiset_prod_complex,
      Multiset.map_map] at hlt_norm
    refine prod_norm_lt_exists hδpos ?_
    simpa [hcard, Function.comp_def] using hlt_norm
  choose zf hzf_mem hzf_dist using hex_root
  -- Centers are separated by ≥ 2 δ
  have hcenter_sep : ∀ i j : Fin d, i ≠ j →
      2 * δ ≤ ‖cqVal (allC.getD i.1 (cqOfInt 0)) - cqVal (allC.getD j.1 (cqOfInt 0))‖ := by
    intro i j hij
    wlog hlt : i.1 < j.1 generalizing i j
    · have hgt : j.1 < i.1 := by omega
      have h := this j i hij.symm hgt
      rwa [norm_sub_rev]
    have hi_lt : i.1 < allC.length := by omega
    have hj_lt : j.1 < allC.length := by omega
    have hci_v : cqValid (allC.getD i.1 (cqOfInt 0)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
      exact hallC_valid _ (List.getElem_mem hi_lt)
    have hcj_v : cqValid (allC.getD j.1 (cqOfInt 0)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
      exact hallC_valid _ (List.getElem_mem hj_lt)
    have hq := hsep i.1 (List.mem_range.mpr i.2) j.1 (List.mem_range.mpr j.2) hlt
    have hr := (qLe_iff (qValid_qMul (qValid_qInt 4) (qValid_qMul hδv hδv))
      (qValid_cqNormSq (cqValid_cqSub hci_v hcj_v))).mp hq
    rw [qVal_qMul, qVal_qMul, qVal_cqNormSq (cqValid_cqSub hci_v hcj_v),
      cqVal_cqSub hci_v hcj_v] at hr
    rw [qVal_qInt] at hr
    have h4 : ((4 : ℤ) : ℝ) = 4 := by norm_num
    rw [h4] at hr
    nlinarith [norm_nonneg (cqVal (allC.getD i.1 (cqOfInt 0)) -
      cqVal (allC.getD j.1 (cqOfInt 0)))]
  -- Hence zf is injective
  have hzf_inj : Function.Injective zf := by
    intro i j heq
    by_contra hne
    have h1 := hcenter_sep i j hne
    have h2 := hzf_dist i
    have h3 := hzf_dist j
    have htri : ‖cqVal (allC.getD i.1 (cqOfInt 0)) - cqVal (allC.getD j.1 (cqOfInt 0))‖ ≤
        ‖cqVal (allC.getD i.1 (cqOfInt 0)) - zf i‖ +
        ‖cqVal (allC.getD j.1 (cqOfInt 0)) - zf j‖ := by
      have : cqVal (allC.getD i.1 (cqOfInt 0)) - cqVal (allC.getD j.1 (cqOfInt 0)) =
          (cqVal (allC.getD i.1 (cqOfInt 0)) - zf i) -
            (cqVal (allC.getD j.1 (cqOfInt 0)) - zf j) := by rw [heq]; ring
      rw [this]
      exact norm_sub_le _ _
    linarith
  -- Therefore pℂ.roots equals ↑(List.ofFn zf)
  have hroots_eq : pℂ.roots = ↑(List.ofFn zf) := by
    have hnd : (List.ofFn zf).Nodup := List.nodup_ofFn.mpr hzf_inj
    have hle : (↑(List.ofFn zf) : Multiset ℂ) ≤ pℂ.roots := by
      rw [Multiset.le_iff_count]
      intro z
      by_cases hz : z ∈ List.ofFn zf
      · rw [Multiset.coe_count, List.count_eq_one_of_mem hnd hz]
        rcases List.mem_ofFn.mp hz with ⟨i, rfl⟩
        exact Multiset.count_pos.mpr (hzf_mem i)
      · rw [Multiset.coe_count, List.count_eq_zero_of_not_mem hz]
        exact Nat.zero_le _
    exact (Multiset.eq_of_le_of_card_le hle (by simp [hcard])).symm
  -- Uniqueness of root in each disk B(c_i, δ)
  have huniq : ∀ (i : Fin d) (z : ℂ), z ∈ pℂ.roots →
      ‖cqVal (allC.getD i.1 (cqOfInt 0)) - z‖ < δ → z = zf i := by
    intro i z hz hdist
    rw [hroots_eq, Multiset.mem_coe, List.mem_ofFn] at hz
    rcases hz with ⟨j, rfl⟩
    by_contra hne
    have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
    have h1 := hcenter_sep i j hij
    have h2 := hzf_dist j
    have htri : ‖cqVal (allC.getD i.1 (cqOfInt 0)) - cqVal (allC.getD j.1 (cqOfInt 0))‖ ≤
        ‖cqVal (allC.getD i.1 (cqOfInt 0)) - zf j‖ +
        ‖cqVal (allC.getD j.1 (cqOfInt 0)) - zf j‖ := by
      have : cqVal (allC.getD i.1 (cqOfInt 0)) - cqVal (allC.getD j.1 (cqOfInt 0)) =
          (cqVal (allC.getD i.1 (cqOfInt 0)) - zf j) -
            (cqVal (allC.getD j.1 (cqOfInt 0)) - zf j) := by ring
      rw [this]
      exact norm_sub_le _ _
    linarith
  -- Roots in the real centers are real; roots in conjugate centers are conjugates
  let r1 := fc.2.2.1.length
  let r2 := fc.2.2.2.length
  let reals : List ℝ := List.ofFn fun i : Fin r1 ↦ (zf ⟨i.1, by omega⟩).re
  let cx : List ℂ := List.ofFn fun i : Fin r2 ↦ zf ⟨r1 + i.1, by omega⟩
  have hre_getD : ∀ i : Fin r1,
      allC.getD i.1 (cqOfInt 0) = cqOfReal (fc.2.2.1.getD i.1 (0, 1)) := by
    intro i
    have hi1 : i.1 < r1 := i.2
    have hi_all : i.1 < allC.length := by omega
    have h1 : allC.getD i.1 (cqOfInt 0) = allC[i.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_all]; rfl
    have h2 : fc.2.2.1.getD i.1 (0, 1) = fc.2.2.1[i.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]; rfl
    rw [h1, h2]
    simp only [allC, factorAllCenters_def]
    rw [List.getElem_append_left (by simp [r1]; omega),
      List.getElem_append_left (by simp [r1, hi1]), List.getElem_map]
  have hcx_getD : ∀ i : Fin r2,
      allC.getD (r1 + i.1) (cqOfInt 0) = fc.2.2.2.getD i.1 (cqOfInt 0) := by
    intro i
    have hi2 : i.1 < r2 := i.2
    have hi_all : r1 + i.1 < allC.length := by omega
    have h1 : allC.getD (r1 + i.1) (cqOfInt 0) = allC[r1 + i.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_all]; rfl
    have h2 : fc.2.2.2.getD i.1 (cqOfInt 0) = fc.2.2.2[i.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]; rfl
    rw [h1, h2]
    simp only [allC, factorAllCenters_def]
    rw [List.getElem_append_left (by simp [r1, r2, hi2]),
      List.getElem_append_right (by simp [r1])]
    simp only [List.length_map, r1, Nat.add_sub_cancel_left]
  have hconj_getD : ∀ i : Fin r2,
      allC.getD (r1 + r2 + i.1) (cqOfInt 0) = cqConj (fc.2.2.2.getD i.1 (cqOfInt 0)) := by
    intro i
    have hi2 : i.1 < r2 := i.2
    have hi_all : r1 + r2 + i.1 < allC.length := by omega
    have h1 : allC.getD (r1 + r2 + i.1) (cqOfInt 0) = allC[r1 + r2 + i.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_all]; rfl
    have h2 : fc.2.2.2.getD i.1 (cqOfInt 0) = fc.2.2.2[i.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]; rfl
    rw [h1, h2]
    simp only [allC, factorAllCenters_def]
    rw [List.getElem_append_right (by simp [r1, r2])]
    simp only [List.length_append, List.length_map, r1, r2, Nat.add_sub_cancel_left,
      List.getElem_map]
  have hstar_mem : ∀ z ∈ pℂ.roots, star z ∈ pℂ.roots := by
    intro z hz
    rw [Polynomial.mem_roots hpℂ_monic.ne_zero, Polynomial.IsRoot] at hz ⊢
    rw [eval_conj_poly, hz, star_zero]
  have hzf_real : ∀ i : Fin r1, ((zf ⟨i.1, by omega⟩).re : ℂ) = zf ⟨i.1, by omega⟩ := by
    intro i
    let idx : Fin d := ⟨i.1, by omega⟩
    have hst : star (zf idx) = zf idx := by
      refine huniq idx (star (zf idx)) (hstar_mem _ (hzf_mem idx)) ?_
      have hc_real : star (cqVal (allC.getD idx.1 (cqOfInt 0))) =
          cqVal (allC.getD idx.1 (cqOfInt 0)) := by
        rw [show idx.1 = i.1 from rfl, hre_getD i, cqVal_cqOfReal]
        simp
      calc ‖cqVal (allC.getD idx.1 (cqOfInt 0)) - star (zf idx)‖
          = ‖star (cqVal (allC.getD idx.1 (cqOfInt 0)) - zf idx)‖ := by rw [star_sub, hc_real]
        _ = ‖cqVal (allC.getD idx.1 (cqOfInt 0)) - zf idx‖ := norm_star _
        _ < δ := hzf_dist idx
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im hst
      simp only [Complex.star_def, Complex.conj_im] at him
      simp only [Complex.ofReal_im]
      linarith
  have hzf_conj : ∀ i : Fin r2,
      star (zf ⟨r1 + i.1, by omega⟩) = zf ⟨r1 + r2 + i.1, by omega⟩ := by
    intro i
    let idx1 : Fin d := ⟨r1 + i.1, by omega⟩
    let idx2 : Fin d := ⟨r1 + r2 + i.1, by omega⟩
    refine huniq idx2 (star (zf idx1)) (hstar_mem _ (hzf_mem idx1)) ?_
    have hc_conj : cqVal (allC.getD idx2.1 (cqOfInt 0)) =
        star (cqVal (allC.getD idx1.1 (cqOfInt 0))) := by
      rw [show idx2.1 = r1 + r2 + i.1 from rfl, hconj_getD i,
        show idx1.1 = r1 + i.1 from rfl, hcx_getD i, cqVal_cqConj]
    calc ‖cqVal (allC.getD idx2.1 (cqOfInt 0)) - star (zf idx1)‖
        = ‖star (cqVal (allC.getD idx1.1 (cqOfInt 0)) - zf idx1)‖ := by rw [star_sub, hc_conj]
      _ = ‖cqVal (allC.getD idx1.1 (cqOfInt 0)) - zf idx1‖ := norm_star _
      _ < δ := hzf_dist idx1
  refine ⟨reals, cx, by simp [reals, r1], by simp [cx, r2], ?_, ?_, ?_⟩
  · intro i hi
    have hi1 : i < r1 := by simpa [reals] using hi
    have hget : reals[i] = (zf ⟨i, by omega⟩).re := by simp [reals]
    rw [hget, hzf_real ⟨i, hi1⟩, norm_sub_rev, ← hre_getD ⟨i, hi1⟩]
    exact hzf_dist ⟨i, by omega⟩
  · intro i hi
    have hi2 : i < r2 := by simpa [cx] using hi
    have hget : cx[i] = zf ⟨r1 + i, by omega⟩ := by simp [cx]
    rw [hget, norm_sub_rev, ← hcx_getD ⟨i, hi2⟩]
    exact hzf_dist ⟨r1 + i, by omega⟩
  · rw [hroots_eq]
    congr 1
    refine List.ext_getElem (by simp [reals, cx, r1, r2]; omega) fun k hk₁ hk₂ ↦ ?_
    have hk_lt : k < d := by simpa using hk₁
    rw [List.getElem_ofFn]
    by_cases h1 : k < r1
    · rw [List.getElem_append_left (by simp [reals, cx, r1, r2]; omega),
        List.getElem_append_left (by simp [reals, r1]; omega), List.getElem_map]
      simp only [reals, List.getElem_ofFn]
      exact (hzf_real ⟨k, h1⟩).symm
    · by_cases h2 : k < r1 + r2
      · rw [List.getElem_append_left (by simp [reals, cx, r1, r2]; omega),
          List.getElem_append_right (by simp [reals, r1]; omega)]
        simp only [reals, cx, List.length_map, List.length_ofFn, List.getElem_ofFn]
        congr 1; ext; dsimp only; omega
      · rw [List.getElem_append_right (by simp [reals, cx, r1, r2]; omega), List.getElem_map]
        simp only [reals, cx, List.length_append, List.length_map, List.length_ofFn,
          List.getElem_ofFn]
        have h3 : k - (r1 + r2) < r2 := by
          have : r1 + 2 * r2 = d := hdeg_eq
          omega
        have heq := hzf_conj ⟨k - (r1 + r2), h3⟩
        rw [heq]
        congr 1; ext; dsimp only; omega

/-- From `LogEntryValid`, deduce strict positivity of `‖u(z)‖` and rigorous interval bounds on
`Real.log ‖u(z)‖` for every `z` in the disk `B(c, δ)` with `‖z‖ ≤ R - 1`. -/
theorem logEntry_bounds {u : PolyList} {c : CQPair} {δ : QPair} {R L_entry : ℕ}
    {le : LogEntryCert} (hle : LogEntryValid u c δ R L_entry le)
    (hc : cqValid c) (hδv : qValid δ) (hδpos : 0 < qVal δ) (hδle1 : qVal δ ≤ 1)
    (hR : 1 ≤ R) {z : ℂ} (hdist : ‖z - cqVal c‖ < qVal δ) (hzR : ‖z‖ ≤ (R : ℝ) - 1) :
    0 < ‖Polynomial.eval z ((toPoly u).map (Int.castRingHom ℂ))‖ ∧
    qVal le.2.1.1 ≤ Real.log ‖Polynomial.eval z ((toPoly u).map (Int.castRingHom ℂ))‖ ∧
    Real.log ‖Polynomial.eval z ((toPoly u).map (Int.castRingHom ℂ))‖ ≤ qVal le.2.1.2 ∧
    |Real.log ‖Polynomial.eval z ((toPoly u).map (Int.castRingHom ℂ))‖| ≤ (L_entry : ℝ) := by
  obtain ⟨hrLo_v, hrLo_pos_q, hrHi_v, hlLo_v, hlHi_v, hN, hlo_sq, hlip_le, hhi_sq,
    hlo_sub_pos, hlo_exp, hhi_add_nn, hhi_exp, habs_lo, habs_hi⟩ := hle
  set rLo := qVal le.1.1
  set rHi := qVal le.1.2
  set lLo := qVal le.2.1.1
  set lHi := qVal le.2.1.2
  set N := le.2.2
  set lip := (polyLipBoundL u R : ℝ) * qVal δ
  set uℂ := (toPoly u).map (Int.castRingHom ℂ)
  have hlip_v : qValid (qMul (qNat (polyLipBoundL u R)) δ) :=
    qValid_qMul (qValid_qNat _) hδv
  have hlip_val : qVal (qMul (qNat (polyLipBoundL u R)) δ) = lip := by
    rw [qVal_qMul, qVal_qNat]
  have hev_v : qValid (cqNormSq (polyEvalCQ u c)) :=
    qValid_cqNormSq (cqValid_polyEvalCQ u hc)
  have hev_val : qVal (cqNormSq (polyEvalCQ u c)) = ‖Polynomial.eval (cqVal c) uℂ‖ ^ 2 := by
    rw [qVal_cqNormSq (cqValid_polyEvalCQ u hc), cqVal_polyEvalCQ u hc]
  have hrLo_pos : 0 < rLo := by
    have := (qLt_iff (qValid_qInt 0) hrLo_v).mp hrLo_pos_q
    simpa [qVal_qInt, rLo] using this
  have hlip_nn : 0 ≤ lip := mul_nonneg (Nat.cast_nonneg _) hδpos.le
  have hlo_sq_r : (rLo + lip) ^ 2 ≤ ‖Polynomial.eval (cqVal c) uℂ‖ ^ 2 := by
    have h := (qLe_iff (qValid_qMul (qValid_qAdd hrLo_v hlip_v) (qValid_qAdd hrLo_v hlip_v))
      hev_v).mp hlo_sq
    rw [qVal_qMul, qVal_qAdd hrLo_v hlip_v, hlip_val, hev_val] at h
    simpa [sq] using h
  have hlip_le_r : lip ≤ rHi := by
    have h := (qLe_iff hlip_v hrHi_v).mp hlip_le
    rwa [hlip_val] at h
  have hhi_sq_r : ‖Polynomial.eval (cqVal c) uℂ‖ ^ 2 ≤ (rHi - lip) ^ 2 := by
    have h := (qLe_iff hev_v
      (qValid_qMul (qValid_qSub hrHi_v hlip_v) (qValid_qSub hrHi_v hlip_v))).mp hhi_sq
    rw [hev_val, qVal_qMul, qVal_qSub hrHi_v hlip_v, hlip_val] at h
    simpa [sq] using h
  have huc_lo : rLo + lip ≤ ‖Polynomial.eval (cqVal c) uℂ‖ := by
    nlinarith [norm_nonneg (Polynomial.eval (cqVal c) uℂ)]
  have huc_hi : ‖Polynomial.eval (cqVal c) uℂ‖ ≤ rHi - lip := by
    nlinarith [norm_nonneg (Polynomial.eval (cqVal c) uℂ)]
  have hcR : ‖cqVal c‖ ≤ (R : ℝ) := by
    have h1 : ‖cqVal c‖ ≤ ‖z‖ + ‖z - cqVal c‖ := by
      have : cqVal c = z - (z - cqVal c) := by ring
      conv_lhs => rw [this]
      exact norm_sub_le z (z - cqVal c)
    linarith
  have hzR' : ‖z‖ ≤ (R : ℝ) := by linarith
  have hlip_diff : ‖Polynomial.eval z uℂ - Polynomial.eval (cqVal c) uℂ‖ ≤ lip := by
    calc ‖Polynomial.eval z uℂ - Polynomial.eval (cqVal c) uℂ‖
        ≤ (polyLipBoundL u R : ℝ) * ‖z - cqVal c‖ := norm_eval_sub_le_lip u hR hzR' hcR
      _ ≤ (polyLipBoundL u R : ℝ) * qVal δ :=
          mul_le_mul_of_nonneg_left hdist.le (Nat.cast_nonneg _)
  have hdiff_abs : |‖Polynomial.eval z uℂ‖ - ‖Polynomial.eval (cqVal c) uℂ‖| ≤ lip :=
    (abs_norm_sub_norm_le _ _).trans hlip_diff
  have huz_lo : rLo ≤ ‖Polynomial.eval z uℂ‖ := by linarith [(abs_le.mp hdiff_abs).1]
  have huz_hi : ‖Polynomial.eval z uℂ‖ ≤ rHi := by linarith [(abs_le.mp hdiff_abs).2]
  have huz_pos : 0 < ‖Polynomial.eval z uℂ‖ := lt_of_lt_of_le hrLo_pos huz_lo
  -- Lower bound: lLo ≤ Real.log ‖u(z)‖
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlo_sub_v : qValid (qSub (1, 1) (qDivN le.2.1.1 N)) :=
    qValid_qSub (qValid_qInt 1) (qValid_qDivN hlLo_v hN)
  have hlo_sub_r : 0 < 1 - lLo / (N : ℝ) := by
    have h := (qLt_iff (show qValid (0, 1) from le_rfl) hlo_sub_v).mp hlo_sub_pos
    rw [qVal_qSub (show qValid (1, 1) from le_rfl) (qValid_qDivN hlLo_v hN), qVal_qDivN] at h
    simpa [qVal_def, lLo] using h
  have hlo_exp_r : 1 ≤ rLo * (1 - lLo / (N : ℝ)) ^ N := by
    have h := (qLe_iff (show qValid (1, 1) from le_rfl)
      (qValid_qMul hrLo_v (qValid_qPow hlo_sub_v N))).mp hlo_exp
    rw [qVal_qMul, qVal_qPow, qVal_qSub (show qValid (1, 1) from le_rfl) (qValid_qDivN hlLo_v hN),
      qVal_qDivN] at h
    simpa [qVal_def, rLo, lLo] using h
  have hlog_lo : lLo ≤ Real.log ‖Polynomial.eval z uℂ‖ := by
    have h1 : 1 - lLo / (N : ℝ) ≤ Real.exp (-lLo / (N : ℝ)) := by
      have := Real.add_one_le_exp (-lLo / (N : ℝ))
      linarith [neg_div (N : ℝ) lLo]
    have h2 : (1 - lLo / (N : ℝ)) ^ N ≤ Real.exp (-lLo) := by
      calc (1 - lLo / (N : ℝ)) ^ N
          ≤ (Real.exp (-lLo / (N : ℝ))) ^ N := pow_le_pow_left₀ hlo_sub_r.le h1 N
        _ = Real.exp ((N : ℝ) * (-lLo / (N : ℝ))) := (Real.exp_nat_mul _ N).symm
        _ = Real.exp (-lLo) := by rw [mul_div_cancel₀ _ hN_pos.ne']
    have h3 : 1 ≤ rLo * Real.exp (-lLo) :=
      hlo_exp_r.trans (mul_le_mul_of_nonneg_left h2 hrLo_pos.le)
    have h4 : Real.exp lLo ≤ ‖Polynomial.eval z uℂ‖ := by
      have hexp_pos : 0 < Real.exp lLo := Real.exp_pos lLo
      have hmul : Real.exp lLo * 1 ≤ Real.exp lLo * (rLo * Real.exp (-lLo)) :=
        mul_le_mul_of_nonneg_left h3 hexp_pos.le
      have hcancel : Real.exp lLo * (rLo * Real.exp (-lLo)) = rLo := by
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      linarith
    exact (Real.le_log_iff_exp_le huz_pos).mpr h4
  -- Upper bound: Real.log ‖u(z)‖ ≤ lHi
  have hhi_add_v : qValid (qAdd (1, 1) (qDivN le.2.1.2 N)) :=
    qValid_qAdd (qValid_qInt 1) (qValid_qDivN hlHi_v hN)
  have hhi_add_r : 0 ≤ 1 + lHi / (N : ℝ) := by
    have h := (qLe_iff (show qValid (0, 1) from le_rfl) hhi_add_v).mp hhi_add_nn
    rw [qVal_qAdd (show qValid (1, 1) from le_rfl) (qValid_qDivN hlHi_v hN), qVal_qDivN] at h
    simpa [qVal_def, lHi] using h
  have hhi_exp_r : rHi ≤ (1 + lHi / (N : ℝ)) ^ N := by
    have h := (qLe_iff hrHi_v (qValid_qPow hhi_add_v N)).mp hhi_exp
    rw [qVal_qPow, qVal_qAdd (show qValid (1, 1) from le_rfl) (qValid_qDivN hlHi_v hN),
      qVal_qDivN] at h
    simpa [qVal_def, rHi, lHi] using h
  have hlog_hi : Real.log ‖Polynomial.eval z uℂ‖ ≤ lHi := by
    have h1 : 1 + lHi / (N : ℝ) ≤ Real.exp (lHi / (N : ℝ)) := by
      linarith [Real.add_one_le_exp (lHi / (N : ℝ))]
    have h2 : (1 + lHi / (N : ℝ)) ^ N ≤ Real.exp lHi := by
      calc (1 + lHi / (N : ℝ)) ^ N
          ≤ (Real.exp (lHi / (N : ℝ))) ^ N := pow_le_pow_left₀ hhi_add_r h1 N
        _ = Real.exp ((N : ℝ) * (lHi / (N : ℝ))) := (Real.exp_nat_mul _ N).symm
        _ = Real.exp lHi := by rw [mul_div_cancel₀ _ hN_pos.ne']
    exact (Real.log_le_iff_le_exp huz_pos).mpr (huz_hi.trans (hhi_exp_r.trans h2))
  have habs_lo_r : |lLo| ≤ (L_entry : ℝ) := by
    have h := (qLe_iff (qValid_qAbs hlLo_v) (qValid_qNat L_entry)).mp habs_lo
    rwa [qVal_qAbs, qVal_qNat] at h
  have habs_hi_r : |lHi| ≤ (L_entry : ℝ) := by
    have h := (qLe_iff (qValid_qAbs hlHi_v) (qValid_qNat L_entry)).mp habs_hi
    rwa [qVal_qAbs, qVal_qNat] at h
  have habs_log : |Real.log ‖Polynomial.eval z uℂ‖| ≤ (L_entry : ℝ) := by
    rw [abs_le]
    exact ⟨by linarith [(abs_le.mp habs_lo_r).1], by linarith [(abs_le.mp habs_hi_r).2]⟩
  exact ⟨huz_pos, hlog_lo, hlog_hi, habs_log⟩

private lemma foldl_qAdd_valid {α : Type*} (l : List α) (f : α → QPair) (init : QPair)
    (hinit : qValid init) (hf : ∀ a ∈ l, qValid (f a)) :
    qValid (l.foldl (fun acc a ↦ qAdd acc (f a)) init) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    exact ih (qAdd init (f x)) (qValid_qAdd hinit (hf x (by simp)))
      (fun a ha ↦ hf a (by simp [ha]))

private lemma foldl_qAdd_val {α : Type*} (l : List α) (f : α → QPair) (init : QPair)
    (hinit : qValid init) (hf : ∀ a ∈ l, qValid (f a)) :
    qVal (l.foldl (fun acc a ↦ qAdd acc (f a)) init) =
      qVal init + (l.map fun a ↦ qVal (f a)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (qAdd init (f x)) (qValid_qAdd hinit (hf x (by simp)))
      (fun a ha ↦ hf a (by simp [ha])), qVal_qAdd hinit (hf x (by simp))]
    ring

private lemma list_map_range_sum_real (r : ℕ) (f : ℕ → ℝ) :
    ((List.range r).map f).sum = ∑ k : Fin r, f k.1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

/-- From `InvCertValid`, any real `r × r` matrix `M` trapped entrywise between `lLo` and `lHi`
has nonzero determinant. -/
theorem invCert_det_ne_zero {r : ℕ} {logBounds : List (List LogEntryCert)} {ic : InvCert}
    (hic : InvCertValid r logBounds ic) {M : _root_.Matrix (Fin r) (Fin r) ℝ}
    (hbounds : ∀ i j : Fin r,
      let defLE : LogEntryCert := (((1, 1), (1, 1)), ((0, 1), (0, 1)), 1)
      let le := (logBounds.getD i.1 []).getD j.1 defLE
      qValid le.2.1.1 ∧ qValid le.2.1.2 ∧ qVal le.2.1.1 ≤ M i j ∧ M i j ≤ qVal le.2.1.2) :
    M.det ≠ 0 := by
  obtain ⟨hεv, hεpos_q, hQlen, hQilen, hQrows, hQirows, hprod, herr, hnorm⟩ := hic
  set Ql := ic.1.1
  set Qil := ic.1.2
  set ε := qVal ic.2
  have hQ_v : ∀ i j : Fin r, qValid ((Ql.getD i.1 []).getD j.1 (0, 1)) := by
    intro i j
    have hi : i.1 < Ql.length := by omega
    have hrow_mem : Ql[i.1] ∈ Ql := List.getElem_mem hi
    have hrow_len : Ql[i.1].length = r := (hQrows Ql[i.1] hrow_mem).1
    have hj : j.1 < Ql[i.1].length := by omega
    have hrow : Ql.getD i.1 [] = Ql[i.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact (hQrows Ql[i.1] hrow_mem).2 _ (List.getElem_mem hj)
  have hQi_v : ∀ i j : Fin r, qValid ((Qil.getD i.1 []).getD j.1 (0, 1)) := by
    intro i j
    have hi : i.1 < Qil.length := by omega
    have hrow_mem : Qil[i.1] ∈ Qil := List.getElem_mem hi
    have hrow_len : Qil[i.1].length = r := (hQirows Qil[i.1] hrow_mem).1
    have hj : j.1 < Qil[i.1].length := by omega
    have hrow : Qil.getD i.1 [] = Qil[i.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact (hQirows Qil[i.1] hrow_mem).2 _ (List.getElem_mem hj)
  let Q : _root_.Matrix (Fin r) (Fin r) ℝ := fun i j ↦ qVal ((Ql.getD i.1 []).getD j.1 (0, 1))
  let Qi : _root_.Matrix (Fin r) (Fin r) ℝ := fun i j ↦ qVal ((Qil.getD i.1 []).getD j.1 (0, 1))
  have hQiQ : Qi * Q = 1 := by
    ext i j
    rw [_root_.Matrix.mul_apply, _root_.Matrix.one_apply]
    have hq := hprod i.1 (List.mem_range.mpr i.2) j.1 (List.mem_range.mpr j.2)
    have hvalid_entry : qValid (qMatMulEntry Qil Ql r i.1 j.1) := by
      refine foldl_qAdd_valid _ _ (0, 1) (qValid_qInt 0) fun k hk ↦ ?_
      have hk_lt : k < r := List.mem_range.mp hk
      exact qValid_qMul (hQi_v i ⟨k, hk_lt⟩) (hQ_v ⟨k, hk_lt⟩ j)
    have hval_entry : qVal (qMatMulEntry Qil Ql r i.1 j.1) = ∑ k : Fin r, Qi i k * Q k j := by
      rw [qMatMulEntry_def, foldl_qAdd_val _ _ (0, 1) (qValid_qInt 0) (fun k hk ↦
        qValid_qMul (hQi_v i ⟨k, List.mem_range.mp hk⟩) (hQ_v ⟨k, List.mem_range.mp hk⟩ j))]
      have h0 : qVal ((0 : ℤ), (1 : ℕ)) = 0 := by simp [qVal_def]
      rw [h0, zero_add, list_map_range_sum_real]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [qVal_qMul]
    have hr := (qEq_iff hvalid_entry (by split_ifs <;> exact qValid_qInt _)).mp hq
    rw [hval_entry] at hr
    by_cases hij : i = j
    · subst hij
      simpa [qVal_def] using hr
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      simpa [hij, hne, qVal_def] using hr
  have hdiff : ∀ i j : Fin r, |Q i j - M i j| ≤ ε := by
    intro i j
    obtain ⟨hlv, hhv, hlo, hhi⟩ := hbounds i j
    have he := herr i.1 (List.mem_range.mpr i.2) j.1 (List.mem_range.mpr j.2)
    have h1 := (qLe_iff (qValid_qAbs (qValid_qSub hlv (hQ_v i j))) hεv).mp he.1
    have h2 := (qLe_iff (qValid_qAbs (qValid_qSub hhv (hQ_v i j))) hεv).mp he.2
    rw [qVal_qAbs, qVal_qSub hlv (hQ_v i j)] at h1
    rw [qVal_qAbs, qVal_qSub hhv (hQ_v i j)] at h2
    rw [abs_le] at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩
  intro hdet0
  obtain ⟨x, hx_ne, hMx⟩ := _root_.Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    exact hx_ne (Subsingleton.elim x 0)
  let _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin r ↦ |x i|) Finset.univ_nonempty
  have hxi₀_pos : 0 < |x i₀| := by
    by_contra hle
    have h0 : |x i₀| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
    apply hx_ne
    ext j
    have hj : |x j| ≤ 0 := (hi₀_max j (Finset.mem_univ j)).trans h0.le
    exact abs_eq_zero.mp (le_antisymm hj (abs_nonneg _))
  have hx_eq : x = Qi *ᵥ ((Q - M) *ᵥ x) := by
    rw [_root_.Matrix.sub_mulVec, hMx, sub_zero, _root_.Matrix.mulVec_mulVec, hQiQ,
      _root_.Matrix.one_mulVec]
  have hrow_val : qVal (qRowL1Norm Qil r i₀.1) = ∑ k : Fin r, |Qi i₀ k| := by
    rw [qRowL1Norm_def, foldl_qAdd_val _ _ (0, 1) (qValid_qInt 0) (fun k hk ↦
      qValid_qAbs (hQi_v i₀ ⟨k, List.mem_range.mp hk⟩))]
    have h0 : qVal ((0 : ℤ), (1 : ℕ)) = 0 := by simp [qVal_def]
    rw [h0, zero_add, list_map_range_sum_real]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [qVal_qAbs]
  have hrow_v : qValid (qRowL1Norm Qil r i₀.1) :=
    foldl_qAdd_valid _ _ (0, 1) (qValid_qInt 0) fun k hk ↦
      qValid_qAbs (hQi_v i₀ ⟨k, List.mem_range.mp hk⟩)
  have hlt1 : (r : ℝ) * ε * (∑ k : Fin r, |Qi i₀ k|) < 1 := by
    have hq := hnorm i₀.1 (List.mem_range.mpr i₀.2)
    have hr := (qLt_iff (qValid_qMul (qValid_qMul (qValid_qNat r) hεv) hrow_v)
      (qValid_qInt 1)).mp hq
    rw [qVal_qMul, qVal_qMul, qVal_qNat, hrow_val, qVal_qInt] at hr
    simpa [ε] using hr
  have hbound : |x i₀| ≤ ((r : ℝ) * ε * ∑ k : Fin r, |Qi i₀ k|) * |x i₀| := by
    conv_lhs => rw [hx_eq]
    rw [_root_.Matrix.mulVec, dotProduct]
    calc |∑ k : Fin r, Qi i₀ k * ((Q - M) *ᵥ x) k|
        ≤ ∑ k : Fin r, |Qi i₀ k * ((Q - M) *ᵥ x) k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin r, |Qi i₀ k| * |((Q - M) *ᵥ x) k| := by
          refine Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
      _ ≤ ∑ k : Fin r, |Qi i₀ k| * ((r : ℝ) * ε * |x i₀|) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [_root_.Matrix.mulVec, dotProduct]
          calc |∑ j : Fin r, (Q k j - M k j) * x j|
              ≤ ∑ j : Fin r, |(Q k j - M k j) * x j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin r, |Q k j - M k j| * |x j| := by
                refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
            _ ≤ ∑ _j : Fin r, ε * |x i₀| := by
                refine Finset.sum_le_sum fun j _ ↦
                  mul_le_mul (hdiff k j) (hi₀_max j (Finset.mem_univ j))
                    (abs_nonneg _) (by
                      have := (qLt_iff (qValid_qInt 0) hεv).mp hεpos_q
                      simpa [qVal_qInt, ε] using this.le)
            _ = (r : ℝ) * ε * |x i₀| := by simp [Finset.sum_const, mul_assoc]
      _ = ((r : ℝ) * ε * ∑ k : Fin r, |Qi i₀ k|) * |x i₀| := by
          rw [← Finset.sum_mul]; ring
  nlinarith

end RootIsolationAndLogs


end PaperLib.FreeByCyclic
