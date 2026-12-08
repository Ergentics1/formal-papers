module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareExt

/-!
# Reduct-Tower Decoding, First-Order Compression, and Representations

This module develops the reduct-tower decoding and compression machinery needed for Jensen's
$\Box_\kappa$ construction under $V = L$:

1. `ZFSet.ReductDec`: single-valued surjective decoding from `jensen (reductOrd ρ A)` onto
   `jensen ρ` via `unifDelta0A` applied to a universal 4-ary `Delta0A` satisfaction formula.
2. `ZFSet.IsTowerS1` and `ZFSet.IsTowerD1`: $\Sigma_1(A_k)$ and $\Delta_1(A_k)$ relations on
   `reductTower β' k`, closed under Boolean operations, quantifiers, and upward-to-downward
   compression across `ReductDec` (`ZFSet.exists_masterCode_of_isTowerS1`,
   `ZFSet.isTowerD1_succ_of_s1`, `ZFSet.IsTowerS1.pullback_reductDec`,
   `ZFSet.IsTowerD1.all_pullback_reductDec`).
3. `ZFSet.TowerRep`: reduct-tower representations of transitive sets `V ⊇ jensen β'`, together
   with the base representation `ZFSet.towerRepBase` for `jensen β'` and lifting operations
   `ZFSet.TowerRep.lift` and `ZFSet.TowerRep.liftN` along `ReductDec`.
-/

@[expose] public section

universe u

open scoped Cardinal FirstOrder Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### 1. Tuple Unpacking and Single-Valued Reduct Decoding -/

private theorem exists_mem_pair_left (a b : ZFSet.{u}) :
    ∃ w ∈ pair a b, a ∈ w :=
  ⟨{a}, by simp [pair], by simp⟩

private theorem exists_mem_pair_right (a b : ZFSet.{u}) :
    ∃ w ∈ pair a b, b ∈ w :=
  ⟨{a, b}, by simp [pair], by simp⟩

private theorem fin_snoc_mk_lt {n : ℕ} {α : Type*} (f : Fin n → α) (x : α)
    {k : ℕ} (hk : k < n) (hk' : k < n + 1 := Nat.lt_succ_of_lt hk) :
    Fin.snoc (α := fun _ ↦ α) f x ⟨k, hk'⟩ = f ⟨k, hk⟩ := by
  simpa [Fin.castSucc] using Fin.snoc_castSucc (α := fun _ ↦ α) x f ⟨k, hk⟩

private theorem fin_snoc_mk_eq {n : ℕ} {α : Type*} (f : Fin n → α) (x : α)
    (hn : n < n + 1 := Nat.lt_succ_self n) :
    Fin.snoc (α := fun _ ↦ α) f x ⟨n, hn⟩ = x := by
  simpa [Fin.last] using Fin.snoc_last (α := fun _ ↦ α) x f

/-- For every `m : ℕ`, the relation `t = vecToTuple xs` is `Delta0A (m + 1)`. -/
theorem exists_delta0A_eq_vecToTuple : ∀ m : ℕ,
    ∃ θ : Delta0A (m + 1), ∀ (A : Set ZFSet.{u}) (t : ZFSet.{u}) (xs : Fin m → ZFSet.{u}),
      θ.Eval A (Fin.cons t xs) ↔ t = vecToTuple xs := by
  intro m
  induction m with
  | zero =>
    refine ⟨(Delta0A.bdEx (0 : Fin 1) Delta0A.falsum.not).not, fun A t xs ↦ ?_⟩
    simp only [Delta0A.eval_not, Delta0A.eval_bdEx, Delta0A.eval_falsum, not_false_eq_true,
      and_true, vecToTuple_zero]
    constructor
    · intro h; ext z; simp only [notMem_empty, iff_false]
      exact fun hz ↦ h ⟨z, hz⟩
    · rintro rfl ⟨z, hz⟩; exact notMem_empty z hz
  | succ m ih =>
    obtain ⟨θ', hθ'⟩ := ih
    let idxT : Fin (m + 4) := (0 : Fin (m + 2)).castSucc.castSucc
    let idxX0 : Fin (m + 4) := (0 : Fin (m + 1)).succ.castSucc.castSucc
    let idxB : Fin (m + 4) := Fin.last (m + 3)
    let fP : Fin 3 → Fin (m + 4) := ![idxT, idxX0, idxB]
    let fRest : Fin (m + 1) → Fin (m + 4) :=
      Fin.cases idxB (fun j : Fin m ↦ j.succ.succ.castSucc.castSucc)
    let inner : Delta0A (m + 4) := (d0AEqPair.mapVars fP).and (θ'.mapVars fRest)
    let θ : Delta0A (m + 2) :=
      Delta0A.bdEx (0 : Fin (m + 2)) (Delta0A.bdEx (Fin.last (m + 2)) inner)
    refine ⟨θ, fun A t xs ↦ ?_⟩
    simp only [θ, inner, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval]
    have hComp : ∀ w b : ZFSet.{u},
        Fin.snoc (Fin.snoc (Fin.cons t xs) w) b ∘ fP = ![t, xs 0, b] ∧
        Fin.snoc (Fin.snoc (Fin.cons t xs) w) b ∘ fRest = Fin.cons b (xs ∘ Fin.succ) := by
      intro w b
      refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_⟩
      · match r with
        | 0 => simp only [Function.comp_apply, fP, idxT, Matrix.cons_val_zero,
            Fin.snoc_castSucc, Fin.cons_zero]
        | 1 => simp only [Function.comp_apply, fP, idxX0, Matrix.cons_val_one,
            Matrix.cons_val_zero, Fin.snoc_castSucc, Fin.cons_succ]
        | 2 => simp only [Function.comp_apply, fP, idxB, Matrix.cons_val, Fin.snoc_last]
      · cases r using Fin.cases with
        | zero => simp only [Function.comp_apply, fRest, idxB, Fin.cases_zero,
            Fin.snoc_last, Fin.cons_zero]
        | succ j => simp only [Function.comp_apply, fRest, Fin.cases_succ,
            Fin.snoc_castSucc, Fin.cons_succ]
    constructor
    · rintro ⟨w, _, b, _, hP, hR⟩
      rw [(hComp w b).1, eval_d0A_eq_pair] at hP
      rw [(hComp w b).2, hθ'] at hR
      rw [hP, hR]; rfl
    · intro ht
      let b := vecToTuple (xs ∘ Fin.succ)
      have htb : t = pair (xs 0) b := ht
      obtain ⟨w, hwt, hbw⟩ := exists_mem_pair_right (xs 0) b
      refine ⟨w, htb ▸ hwt, b, by simpa using hbw, ?_, ?_⟩
      · rw [(hComp w b).1, eval_d0A_eq_pair]; exact htb
      · rw [(hComp w b).2, hθ']

theorem exists_sat4A_formula :
    ∃ ψ : Delta0A 10, ∀ {ρ : Ordinal.{u}} {A : Set ZFSet.{u}},
      0 < ρ → IsAmenable ρ A →
      ∀ {pTup e y : ZFSet.{u}}, pTup ∈ jensen ρ → e ∈ jensen ρ → y ∈ jensen ρ →
        ((∃ z ∈ jensen ρ,
            ψ.Eval A (Fin.snoc (Fin.snoc
              ![pTup, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2, natZF.{u} 3,
                natZF.{u} 4, natZF.{u} 5, e] y) z)) ↔
          ∃ (θ : Delta0A 4) (x : ZFSet.{u}), x ∈ jensen ρ ∧ e = pair θ.toZFCode.{u} x ∧
            ∃ v ∈ jensen ρ, θ.Eval A ![pTup, x, y, v]) := by
  -- 21 variables: 0=pTup, 1..6=n0..n5, 7=e, 8=y, 9=z,
  -- 10=u, 11=a, 12=D, 13=F, 14=T, 15=D4, 16=ck, 17=x, 18=c, 19=v, 20=t
  have hD0Part : IsD0 21 (fun ys : Fin 21 → ZFSet.{u} ↦
      (ys 10).IsTransitive ∧ ys 0 ∈ ys 10 ∧ ys 17 ∈ ys 10 ∧ ys 8 ∈ ys 10 ∧
      ys 19 ∈ ys 10 ∧
      IsLocalSat (ys 10) (ys 11) (ys 12) (ys 13) (ys 14) ∧
      (∀ q ∈ ys 13, ∀ c' k', q = pair c' k' →
        (∃ pl, c' = pair (ys 1) pl ∧ pl = ∅) ∨
        (∃ pl, c' = pair (ys 2) pl ∧ ∃ i j, pl = pair i j ∧ i ∈ k' ∧ j ∈ k') ∨
        (∃ pl, c' = pair (ys 3) pl ∧ ∃ i j, pl = pair i j ∧ i ∈ k' ∧ j ∈ k') ∨
        (∃ i, c' = pair (ys 4) i ∧ i ∈ k') ∨
        (∃ pl, c' = pair (ys 5) pl ∧
          ∃ c₁ c₂, pl = pair c₁ c₂ ∧ pair c₁ k' ∈ ys 13 ∧
            pair c₂ k' ∈ ys 13) ∨
        (∃ pl, c' = pair (ys 6) pl ∧
          ∃ b c₁, pl = pair b c₁ ∧ b ∈ k' ∧
            pair c₁ (insert k' k') ∈ ys 13)) ∧
      ys 7 = pair (ys 18) (ys 17) ∧ ys 16 = pair (ys 18) (ys 5) ∧
      ys 16 ∈ ys 13 ∧ pair (ys 5) (ys 15) ∈ ys 12 ∧ ys 20 ∈ ys 15 ∧
      ((∀ q ∈ ys 20, q = pair (ys 1) (ys 0) ∨ q = pair (ys 2) (ys 17) ∨
        q = pair (ys 3) (ys 8) ∨ q = pair (ys 4) (ys 19)) ∧
        pair (ys 1) (ys 0) ∈ ys 20 ∧ pair (ys 2) (ys 17) ∈ ys 20 ∧
        pair (ys 3) (ys 8) ∈ ys 20 ∧ pair (ys 4) (ys 19) ∈ ys 20) ∧
      pair (ys 16) (ys 20) ∈ ys 14) :=
    (isD0_isTransitive.relabel ![10]).and <|
      (IsD0.of_mem 0 10).and <| (IsD0.of_mem 17 10).and <| (IsD0.of_mem 8 10).and <|
      (IsD0.of_mem 19 10).and <|
      (isD0_isLocalSat.relabel ![10, 11, 12, 13, 14]).and <|
      (isD0_isGoodCodeSet.relabel ![13, 1, 2, 3, 4, 5, 6]).and <|
      (isD0_eq_pair.relabel ![7, 18, 17]).and <| (isD0_eq_pair.relabel ![16, 18, 5]).and <|
      (IsD0.of_mem 16 13).and <| (isD0_pair_mem.relabel ![5, 15, 12]).and <|
      (IsD0.of_mem 20 15).and <|
      (isD0_eq_encodeVec4_rel.relabel ![20, 0, 17, 8, 19, 1, 2, 3, 4]).and
        (isD0_pair_mem.relabel ![16, 20, 14])
  obtain ⟨φD0, hφD0⟩ := Delta0A.exists_delta0A_of_isD0 hD0Part
  let inner21 : Delta0A 21 := (d0AEqSepA.mapVars ![10, 11]).and φD0
  let bZ (k : ℕ) : Fin (k + 10) := ⟨9, by omega⟩
  let ψ : Delta0A 10 :=
    Delta0A.bdEx (bZ 0) <| Delta0A.bdEx (bZ 1) <| Delta0A.bdEx (bZ 2) <|
    Delta0A.bdEx (bZ 3) <| Delta0A.bdEx (bZ 4) <| Delta0A.bdEx (bZ 5) <|
    Delta0A.bdEx (bZ 6) <| Delta0A.bdEx (bZ 7) <| Delta0A.bdEx (bZ 8) <|
    Delta0A.bdEx (bZ 9) <| Delta0A.bdEx (bZ 10) inner21
  refine ⟨ψ, ?_⟩
  intro ρ A hρ hA pTup e y hpTup _ hyJ
  have htr := isTransitive_jensen ρ
  have hrc := isRudClosedSet_jensen_of_pos hρ
  let qs8 : Fin 8 → ZFSet.{u} :=
    ![pTup, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2, natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e]
  have hEval : ∀ z : ZFSet.{u}, ψ.Eval A (Fin.snoc (Fin.snoc qs8 y) z) ↔
      ∃ u ∈ z, ∃ a ∈ z, ∃ D ∈ z, ∃ F ∈ z, ∃ T ∈ z, ∃ D4 ∈ z, ∃ ck ∈ z,
      ∃ x ∈ z, ∃ c ∈ z, ∃ v ∈ z, ∃ t ∈ z,
        a = u.sep (· ∈ A) ∧ u.IsTransitive ∧ pTup ∈ u ∧ x ∈ u ∧ y ∈ u ∧
        v ∈ u ∧
        IsLocalSat u a D F T ∧ IsGoodCodeSet F ∧
        e = pair c x ∧ ck = pair c (natZF.{u} 4) ∧ ck ∈ F ∧ pair (natZF.{u} 4) D4 ∈ D ∧
        t ∈ D4 ∧ t = encodeVec ![pTup, x, y, v] ∧ pair ck t ∈ T := by
    intro z
    simp only [ψ, inner21, bZ, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval]
    refine exists_congr fun u ↦ and_congr Iff.rfl (exists_congr fun a ↦ and_congr Iff.rfl
      (exists_congr fun D ↦ and_congr Iff.rfl (exists_congr fun F ↦ and_congr Iff.rfl
      (exists_congr fun T ↦ and_congr Iff.rfl (exists_congr fun D4 ↦ and_congr Iff.rfl
      (exists_congr fun ck ↦ and_congr Iff.rfl (exists_congr fun x ↦ and_congr Iff.rfl
      (exists_congr fun c ↦ and_congr Iff.rfl (exists_congr fun v ↦ and_congr Iff.rfl
      (exists_congr fun t ↦ and_congr Iff.rfl ?_))))))))))
    let env : Fin 21 → ZFSet.{u} :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc qs8 y) z) u) a) D) F) T)
          D4) ck) x) c) v) t
    have hSep : env ∘ ![10, 11] = ![u, a] := funext fun r ↦ by
      match r with | 0 => rfl | 1 => rfl
    change d0AEqSepA.Eval A (env ∘ ![10, 11]) ∧ φD0.Eval A env ↔ _
    rw [hSep, eval_d0A_eq_sepA, hφD0]
    have hVals : env 0 = pTup ∧ env 1 = natZF.{u} 0 ∧ env 2 = natZF.{u} 1 ∧
        env 3 = natZF.{u} 2 ∧ env 4 = natZF.{u} 3 ∧ env 5 = natZF.{u} 4 ∧
        env 6 = natZF.{u} 5 ∧ env 7 = e ∧ env 8 = y ∧ env 10 = u ∧ env 11 = a ∧
        env 12 = D ∧ env 13 = F ∧ env 14 = T ∧ env 15 = D4 ∧ env 16 = ck ∧
        env 17 = x ∧ env 18 = c ∧ env 19 = v ∧ env 20 = t := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl⟩
    simp only [hVals.1, hVals.2.1, hVals.2.2.1, hVals.2.2.2.1, hVals.2.2.2.2.1, hVals.2.2.2.2.2.1,
      hVals.2.2.2.2.2.2.1, hVals.2.2.2.2.2.2.2.1, hVals.2.2.2.2.2.2.2.2.1,
      hVals.2.2.2.2.2.2.2.2.2.1, hVals.2.2.2.2.2.2.2.2.2.2.1, hVals.2.2.2.2.2.2.2.2.2.2.2.1,
      hVals.2.2.2.2.2.2.2.2.2.2.2.2.1, hVals.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      eq_comm (a := a), ← eq_encodeVec4_iff]; rfl
  constructor
  · rintro ⟨z, hzJ, hψ⟩
    obtain ⟨u, _, a, _, D, _, F, _, T, _, D4, _, ck, _, x, hxz, c, _, v, hvz, t, _,
      haEq, huTr, hp0u, hxu, hyu, hvu, hSat, hGood, heEq, hckEq, hckF, hD4D, htD4, htEq, hT⟩ :=
      (hEval z).mp hψ
    obtain ⟨θ, rfl⟩ := exists_delta0A_of_isGoodCodeSet hGood c 4 (hckEq ▸ hckF)
    have hEv := (isLocalSat_sound huTr haEq hSat θ (hckEq ▸ hckF) hD4D ![pTup, x, y, v]
      (fun i ↦ by match i with | 0 => exact hp0u | 1 => exact hxu
                               | 2 => exact hyu | 3 => exact hvu)
      (htEq ▸ htD4)).mp (hckEq ▸ htEq ▸ hT)
    exact ⟨θ, x, htr.mem_trans hxz hzJ, heEq, v, htr.mem_trans hvz hzJ, hEv⟩
  · rintro ⟨θ, x, hxJ, heEq, v, hvJ, hEv⟩
    obtain ⟨ν₁, hν₁, hpν⟩ := exists_sStage_of_mem_jensen hρ hpTup
    obtain ⟨ν₂, hν₂, hxν⟩ := exists_sStage_of_mem_jensen hρ hxJ
    obtain ⟨ν₃, hν₃, hyν⟩ := exists_sStage_of_mem_jensen hρ hyJ
    obtain ⟨ν₄, hν₄, hvν⟩ := exists_sStage_of_mem_jensen hρ hvJ
    let ν := max (max ν₁ ν₂) (max ν₃ ν₄)
    have hν : ν < Ordinal.omega0 * ρ := max_lt (max_lt hν₁ hν₂) (max_lt hν₃ hν₄)
    let u := sStage ν
    have huJ : u ∈ jensen ρ := (sStage_sOrder_mem_jensen hν).1
    have hpu : pTup ∈ u := sStage_subset_of_le (le_trans (le_max_left _ _) (le_max_left _ _)) hpν
    have hxu : x ∈ u := sStage_subset_of_le (le_trans (le_max_right _ _) (le_max_left _ _)) hxν
    have hyu : y ∈ u := sStage_subset_of_le (le_trans (le_max_left _ _) (le_max_right _ _)) hyν
    have hvu : v ∈ u := sStage_subset_of_le (le_trans (le_max_right _ _) (le_max_right _ _)) hvν
    obtain ⟨D, hDJ, F, hFJ, T, hTJ, hFeq, hSat, hckF, hD4D, hTiff⟩ :=
      exists_isLocalSat hρ hA huJ (isTransitive_sStage ν) θ
    let a := u.sep (· ∈ A)
    let D4 := finSeqsOfLen 4 u
    let ck := pair θ.toZFCode.{u} (natZF.{u} 4)
    let t := encodeVec ![pTup, x, y, v]
    have haJ : a ∈ jensen ρ := hA.2 u huJ
    have hD4J : D4 ∈ jensen ρ := finSeqsOfLen_mem_jensen hρ huJ 4
    have hckJ : ck ∈ jensen ρ :=
      hrc.pair_mem (θ.toZFCode_mem_jensen hρ) (natZF_mem_jensen hρ 4)
    have htJ : t ∈ jensen ρ := encodeVec_mem_jensen hρ ![pTup, x, y, v] (fun i ↦ by
      match i with | 0 => exact hpTup | 1 => exact hxJ | 2 => exact hyJ | 3 => exact hvJ)
    let z : ZFSet.{u} := insert u (insert a (insert D (insert F (insert T (insert D4
      (insert ck (insert x (insert θ.toZFCode.{u} (insert v {t})))))))))
    have hzJ : z ∈ jensen ρ :=
      hrc.insert_mem huJ (hrc.insert_mem haJ (hrc.insert_mem hDJ (hrc.insert_mem hFJ
        (hrc.insert_mem hTJ (hrc.insert_mem hD4J (hrc.insert_mem hckJ (hrc.insert_mem hxJ
          (hrc.insert_mem (θ.toZFCode_mem_jensen hρ) (hrc.insert_mem hvJ
            (hrc.singleton_mem htJ))))))))))
    have htD4 : t ∈ D4 := (mem_finSeqsOfLen_iff 4 t).mpr ⟨![pTup, x, y, v], fun i ↦ by
      match i with | 0 => exact hpu | 1 => exact hxu | 2 => exact hyu | 3 => exact hvu, rfl⟩
    have hT : pair ck t ∈ T := (hTiff ![pTup, x, y, v] (fun i ↦ by
      match i with | 0 => exact hpu | 1 => exact hxu | 2 => exact hyu | 3 => exact hvu)).mpr hEv
    refine ⟨z, hzJ, (hEval z).mpr ⟨u, by simp [z], a, by simp [z], D, by simp [z],
      F, by simp [z], T, by simp [z], D4, by simp [z], ck, by simp [z], x, by simp [z],
      θ.toZFCode.{u}, by simp [z], v, by simp [z], t, by simp [z], rfl, isTransitive_sStage ν,
      hpu, hxu, hyu, hvu, hSat, hFeq ▸ isGoodCodeSet_subformSet θ, heEq, rfl, hckF, hD4D,
      htD4, rfl, hT⟩⟩

/-- Canonical uniformized universal 4-ary `Delta0A` formula for single-valued reduct decoding. -/
noncomputable def sat4AForm : Delta0A 10 := Classical.choose exists_sat4A_formula.{u}

/-- Uniformized decoding formula `unifDelta0A sat4AForm`. -/
noncomputable def reductDecForm : Delta0A 10 := unifDelta0A.{u} sat4AForm.{u}

/-- Single-valued surjective decoding relation `ReductDec ρ A e y` from
`e ∈ jensen (reductOrd ρ A)` to `y ∈ jensen ρ`, using `reductParam ρ A`. -/
def ReductDec (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) (e y : ZFSet.{u}) : Prop :=
  e ∈ jensen (reductOrd ρ A) ∧ y ∈ jensen ρ ∧
  ∃ z ∈ jensen ρ, reductDecForm.{u}.Eval A (Fin.snoc (Fin.snoc
    ![ordListToTuple (reductParam ρ A), natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
      natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y) z)

theorem reductDec_unique {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} {e y₁ y₂ : ZFSet.{u}}
    (h1 : ReductDec ρ A e y₁) (h2 : ReductDec ρ A e y₂) : y₁ = y₂ := by
  obtain ⟨_, _, z₁, hz₁, hev₁⟩ := h1
  obtain ⟨_, _, z₂, hz₂, hev₂⟩ := h2
  exact unifDelta0A_unique sat4AForm.{u} hz₁ hz₂ hev₁ hev₂

theorem reductDec_surj {ρ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hA : IsAmenable ρ A) (hHasP : ∃ p, IsReductParam ρ A p)
    {y : ZFSet.{u}} (hy : y ∈ jensen ρ) :
    ∃ e, ReductDec ρ A e y := by
  have hτ : 0 < reductOrd ρ A := reductOrd_pos hρ
  have hτle : reductOrd ρ A ≤ ρ := reductOrd_le hρ
  have hrcτ := isRudClosedSet_jensen_of_pos hτ
  let p := reductParam ρ A
  have hpSpec : IsReductParam ρ A p := reductParam_spec hHasP
  have hpJ : ordListToTuple p ∈ jensen ρ :=
    ordListToTuple_mem_jensen hρ fun o ho ↦ reductParam_lt ρ A o ho
  let pVec : Fin p.length → ZFSet.{u} := fun i ↦ (p.get i).toZFSet
  have hSetEq : {z : ZFSet.{u} | ∃ o ∈ p, z = o.toZFSet} = Set.range pVec := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_range, pVec]
    exact ⟨fun ⟨o, ho, hz⟩ ↦
        let ⟨i, hi⟩ := List.get_of_mem ho; ⟨i, hi.symm ▸ hz.symm⟩,
      fun ⟨i, hi⟩ ↦ ⟨p.get i, List.get_mem p i, hi.symm⟩⟩
  have hyHull :
      y ∈ StrictHullA ρ A ({z | z ∈ jensen (reductOrd ρ A)} ∪ Set.range pVec) :=
    hSetEq ▸ hpSpec.2.2 y hy
  obtain ⟨θ, x, hxτ, ⟨v, hvJ, hθv⟩, hUniq⟩ :=
    exists_delta0A4_of_mem_strictHullA hτ pVec hyHull
  have hpTupEq : vecToTuple pVec = ordListToTuple p := vecToTuple_get_eq_ordListToTuple p
  rw [hpTupEq] at hθv hUniq
  let e : ZFSet.{u} := pair θ.toZFCode.{u} x
  have heτ : e ∈ jensen (reductOrd ρ A) := hrcτ.pair_mem (θ.toZFCode_mem_jensen hτ) hxτ
  have heJ : e ∈ jensen ρ := jensen_subset_of_le hτle heτ
  have hex : ∃ y' ∈ jensen ρ, ∃ z ∈ jensen ρ, sat4AForm.{u}.Eval A (Fin.snoc (Fin.snoc
      ![ordListToTuple p, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2, natZF.{u} 3,
        natZF.{u} 4, natZF.{u} 5, e] y') z) := by
    refine ⟨y, hy, (Classical.choose_spec exists_sat4A_formula.{u} hρ hA hpJ heJ hy).mpr
      ⟨θ, x, jensen_subset_of_le hτle hxτ, rfl, v, hvJ, hθv⟩⟩
  obtain ⟨y', ⟨hy'J, z, hzJ, hev⟩, _⟩ := unifDelta0A_exists_unique hρ sat4AForm.{u} hex
  obtain ⟨z', hz'J, hsat'⟩ := unifDelta0A_sound sat4AForm.{u} hzJ hev
  obtain ⟨θ', x', _, heEq, v', hv'J, hθ'v⟩ :=
    (Classical.choose_spec exists_sat4A_formula.{u} hρ hA hpJ heJ hy'J).mp ⟨z', hz'J, hsat'⟩
  obtain ⟨hcEq, hxEq⟩ := pair_inj.mp heEq
  have hθEq : θ' = θ := Delta0A.toZFCode_injective hcEq.symm
  subst hθEq; subst hxEq
  have hyEq : y' = y := hUniq y' hy'J ⟨v', hv'J, hθ'v⟩
  rw [hyEq] at hev
  exact ⟨e, heτ, hy, z, hzJ, hev⟩

/-! ### 2. $\Sigma_1(A_k)$ and $\Delta_1(A_k)$ Relations on `reductTower` -/

/-- An `m`-ary relation `R` is $\Sigma_1(A_k)$ on `(reductTower β' k)` with one parameter `c`. -/
def IsTowerS1 (β' : Ordinal.{u}) (k m : ℕ) (R : (Fin m → ZFSet.{u}) → Prop) : Prop :=
  ∃ (φ : Delta0A (m + 2)) (c : ZFSet.{u}),
    c ∈ jensen (reductTower β' k).1 ∧
    ∀ xs : Fin m → ZFSet.{u}, (∀ i, xs i ∈ jensen (reductTower β' k).1) →
      (R xs ↔ ∃ z ∈ jensen (reductTower β' k).1,
        φ.Eval (reductTower β' k).2 (Fin.snoc (Fin.cons c xs) z))

/-- An `m`-ary relation `R` is $\Delta_1(A_k)$ on `(reductTower β' k)` if both `R` and `¬ R` are
`IsTowerS1`. -/
def IsTowerD1 (β' : Ordinal.{u}) (k m : ℕ) (R : (Fin m → ZFSet.{u}) → Prop) : Prop :=
  IsTowerS1 β' k m R ∧ IsTowerS1 β' k m (fun xs ↦ ¬ R xs)

theorem IsTowerS1.congr {β' : Ordinal.{u}} {k m : ℕ} {R₁ R₂ : (Fin m → ZFSet.{u}) → Prop}
    (h : IsTowerS1 β' k m R₁)
    (heq : ∀ xs, (∀ i, xs i ∈ jensen (reductTower β' k).1) → (R₁ xs ↔ R₂ xs)) :
    IsTowerS1 β' k m R₂ := by
  obtain ⟨φ, c, hcJ, hφ⟩ := h
  exact ⟨φ, c, hcJ, fun xs hxs ↦ (heq xs hxs).symm.trans (hφ xs hxs)⟩

theorem IsTowerD1.congr {β' : Ordinal.{u}} {k m : ℕ} {R₁ R₂ : (Fin m → ZFSet.{u}) → Prop}
    (h : IsTowerD1 β' k m R₁)
    (heq : ∀ xs, (∀ i, xs i ∈ jensen (reductTower β' k).1) → (R₁ xs ↔ R₂ xs)) :
    IsTowerD1 β' k m R₂ :=
  ⟨h.1.congr heq, h.2.congr fun xs hxs ↦ not_congr (heq xs hxs)⟩

theorem IsTowerD1.not {β' : Ordinal.{u}} {k m : ℕ} {R : (Fin m → ZFSet.{u}) → Prop}
    (h : IsTowerD1 β' k m R) : IsTowerD1 β' k m (fun xs ↦ ¬ R xs) :=
  ⟨h.2, h.1.congr fun _ _ ↦ not_not.symm⟩

theorem IsTowerS1.of_delta0A {β' : Ordinal.{u}} (hβ' : 0 < β') (k m : ℕ)
    (φ : Delta0A (m + 1)) {c : ZFSet.{u}} (hcJ : c ∈ jensen (reductTower β' k).1) :
    IsTowerS1 β' k m (fun xs ↦ φ.Eval (reductTower β' k).2 (Fin.cons c xs)) := by
  have hρ := reductTower_pos hβ' k
  refine ⟨φ.mapVars Fin.castSucc, c, hcJ, fun xs _ ↦ ?_⟩
  simp only [Delta0A.mapVars_eval]
  have hComp : ∀ z, Fin.snoc (Fin.cons c xs) z ∘ Fin.castSucc = Fin.cons c xs :=
    fun z ↦ funext fun i ↦ Fin.snoc_castSucc _ _ _
  exact ⟨fun h ↦ ⟨∅, (isRudClosedSet_jensen_of_pos hρ).empty_mem,
      (hComp ∅).symm ▸ h⟩,
    fun ⟨z, _, hz⟩ ↦ (hComp z) ▸ hz⟩

theorem IsTowerD1.of_delta0A {β' : Ordinal.{u}} (hβ' : 0 < β') (k m : ℕ)
    (φ : Delta0A (m + 1)) {c : ZFSet.{u}} (hcJ : c ∈ jensen (reductTower β' k).1) :
    IsTowerD1 β' k m (fun xs ↦ φ.Eval (reductTower β' k).2 (Fin.cons c xs)) :=
  ⟨IsTowerS1.of_delta0A hβ' k m φ hcJ,
    (IsTowerS1.of_delta0A hβ' k m φ.not hcJ).congr fun _ _ ↦ Delta0A.eval_not _ _ _⟩

theorem IsTowerD1.of_isD0 {β' : Ordinal.{u}} (hβ' : 0 < β') (k m : ℕ)
    {R : (Fin m → ZFSet.{u}) → Prop} (hR : IsD0 m R) :
    IsTowerD1 β' k m R := by
  have hρ := reductTower_pos hβ' k
  obtain ⟨φ, hφ⟩ := Delta0A.exists_delta0A_of_isD0 hR
  refine (IsTowerD1.of_delta0A hβ' k m (φ.mapVars Fin.succ)
    (isRudClosedSet_jensen_of_pos hρ).empty_mem).congr fun xs _ ↦ ?_
  rw [Delta0A.mapVars_eval, hφ]
  have hEq : Fin.cons (∅ : ZFSet.{u}) xs ∘ Fin.succ = xs :=
    funext fun i ↦ Fin.cons_succ _ _ _
  rw [hEq]

theorem IsTowerD1.of_eq {β' : Ordinal.{u}} (hβ' : 0 < β') (k m : ℕ) (i j : Fin m) :
    IsTowerD1 β' k m (fun xs ↦ xs i = xs j) :=
  IsTowerD1.of_isD0 hβ' k m (IsD0.of_eq i j)

theorem IsTowerD1.of_mem {β' : Ordinal.{u}} (hβ' : 0 < β') (k m : ℕ) (i j : Fin m) :
    IsTowerD1 β' k m (fun xs ↦ xs i ∈ xs j) :=
  IsTowerD1.of_isD0 hβ' k m (IsD0.of_mem i j)

theorem IsTowerD1.of_const {β' : Ordinal.{u}} (hβ' : 0 < β') (k m : ℕ) (p : Prop) :
    IsTowerD1 β' k m (fun _ ↦ p) :=
  IsTowerD1.of_isD0 hβ' k m (IsD0.constProp p)

theorem IsTowerD1.of_eq_const {β' : Ordinal.{u}} (hβ' : 0 < β') (k m : ℕ) (i : Fin m)
    {a : ZFSet.{u}} (haJ : a ∈ jensen (reductTower β' k).1) :
    IsTowerD1 β' k m (fun xs ↦ xs i = a) := by
  refine (IsTowerD1.of_delta0A hβ' k m (Delta0A.eq i.succ 0) haJ).congr fun xs _ ↦ ?_
  simp [Delta0A.eval_eq]

theorem IsTowerS1.relabel {β' : Ordinal.{u}} {k m n : ℕ} {R : (Fin m → ZFSet.{u}) → Prop}
    (h : IsTowerS1 β' k m R) (f : Fin m → Fin n) :
    IsTowerS1 β' k n (fun xs ↦ R (xs ∘ f)) := by
  obtain ⟨φ, c, hcJ, hφ⟩ := h
  let g : Fin (m + 2) → Fin (n + 2) :=
    Fin.snoc (Fin.cases (0 : Fin (n + 1)).castSucc (fun i ↦ (f i).succ.castSucc))
      (Fin.last (n + 1))
  refine ⟨φ.mapVars g, c, hcJ, fun xs hxs ↦ ?_⟩
  dsimp only
  rw [hφ (xs ∘ f) (fun i ↦ hxs (f i))]
  refine exists_congr fun z ↦ and_congr Iff.rfl ?_
  rw [Delta0A.mapVars_eval]
  refine iff_of_eq (congrArg (φ.Eval (reductTower β' k).2) (funext fun r ↦ ?_))
  cases r using Fin.lastCases with
  | last => simp [g]
  | cast r1 =>
    cases r1 using Fin.cases with
    | zero => simp [g]
    | succ i => simp only [Function.comp_apply, g, Fin.snoc_castSucc, Fin.cases_succ,
        Fin.cons_succ]

theorem IsTowerD1.relabel {β' : Ordinal.{u}} {k m n : ℕ} {R : (Fin m → ZFSet.{u}) → Prop}
    (h : IsTowerD1 β' k m R) (f : Fin m → Fin n) :
    IsTowerD1 β' k n (fun xs ↦ R (xs ∘ f)) :=
  ⟨h.1.relabel f, h.2.relabel f⟩

theorem IsTowerS1.and {β' : Ordinal.{u}} (hβ' : 0 < β') {k m : ℕ}
    {R₁ R₂ : (Fin m → ZFSet.{u}) → Prop}
    (h1 : IsTowerS1 β' k m R₁) (h2 : IsTowerS1 β' k m R₂) :
    IsTowerS1 β' k m (fun xs ↦ R₁ xs ∧ R₂ xs) := by
  have hρ := reductTower_pos hβ' k
  have hrc := isRudClosedSet_jensen_of_pos hρ
  have htr := isTransitive_jensen (reductTower β' k).1
  obtain ⟨φ₁, c₁, hc₁, hφ₁⟩ := h1
  obtain ⟨φ₂, c₂, hc₂, hφ₂⟩ := h2
  let idxC : Fin (m + 10) := ⟨0, by omega⟩
  let idxZ : Fin (m + 10) := ⟨m + 1, by omega⟩
  let idxC1 : Fin (m + 10) := ⟨m + 3, by omega⟩
  let idxC2 : Fin (m + 10) := ⟨m + 5, by omega⟩
  let idxZ1 : Fin (m + 10) := ⟨m + 7, by omega⟩
  let idxZ2 : Fin (m + 10) := ⟨m + 9, by omega⟩
  let f1 : Fin (m + 2) → Fin (m + 10) :=
    Fin.snoc (Fin.cases idxC1 (fun i : Fin m ↦ ⟨i.1 + 1, by omega⟩)) idxZ1
  let f2 : Fin (m + 2) → Fin (m + 10) :=
    Fin.snoc (Fin.cases idxC2 (fun i : Fin m ↦ ⟨i.1 + 1, by omega⟩)) idxZ2
  let body : Delta0A (m + 10) :=
    ((d0AEqPair.mapVars ![idxC, idxC1, idxC2]).and
      (d0AEqPair.mapVars ![idxZ, idxZ1, idxZ2])).and
        ((φ₁.mapVars f1).and (φ₂.mapVars f2))
  let ψ : Delta0A (m + 2) :=
    Delta0A.bdEx ⟨0, by omega⟩ <| Delta0A.bdEx ⟨m + 2, by omega⟩ <|
    Delta0A.bdEx ⟨0, by omega⟩ <| Delta0A.bdEx ⟨m + 4, by omega⟩ <|
    Delta0A.bdEx ⟨m + 1, by omega⟩ <| Delta0A.bdEx ⟨m + 6, by omega⟩ <|
    Delta0A.bdEx ⟨m + 1, by omega⟩ <| Delta0A.bdEx ⟨m + 8, by omega⟩ body
  refine ⟨ψ, pair c₁ c₂, hrc.pair_mem hc₁ hc₂, fun xs hxs ↦ ?_⟩
  dsimp only
  rw [hφ₁ xs hxs, hφ₂ xs hxs]
  have hEval : ∀ z, ψ.Eval (reductTower β' k).2 (Fin.snoc (Fin.cons (pair c₁ c₂) xs) z) ↔
      ∃ z₁ z₂, z = pair z₁ z₂ ∧
        φ₁.Eval (reductTower β' k).2 (Fin.snoc (Fin.cons c₁ xs) z₁) ∧
        φ₂.Eval (reductTower β' k).2 (Fin.snoc (Fin.cons c₂ xs) z₂) := by
    intro z
    simp only [ψ, body, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval]
    have hComp : ∀ w₁ a₁ w₂ a₂ u₁ z₁ u₂ z₂ : ZFSet.{u},
        let env := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.cons (pair c₁ c₂) xs) z) w₁) a₁) w₂) a₂)
            u₁) z₁) u₂) z₂
        env ∘ ![idxC, idxC1, idxC2] = ![pair c₁ c₂, a₁, a₂] ∧
        env ∘ ![idxZ, idxZ1, idxZ2] = ![z, z₁, z₂] ∧
        env ∘ f1 = Fin.snoc (Fin.cons a₁ xs) z₁ ∧
        env ∘ f2 = Fin.snoc (Fin.cons a₂ xs) z₂ := by
      intro w₁ a₁ w₂ a₂ u₁ z₁ u₂ z₂
      have hEnv : ∀ i : Fin m,
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc (Fin.cons (pair c₁ c₂) xs) z) w₁) a₁) w₂) a₂) u₁) z₁) u₂)
            z₂ : Fin (m + 10) → ZFSet.{u}) ⟨i.1 + 1, by omega⟩ = xs i := fun i ↦ by
        rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
          fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
          fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
          fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
          fin_snoc_mk_lt _ _ (by omega)]
        exact Fin.cons_succ _ _ i
      refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_,
        funext fun r ↦ ?_, funext fun r ↦ ?_⟩
      · match r with
        | 0 =>
          dsimp only [Function.comp_apply, Matrix.cons_val_zero, idxC]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega)]; rfl
        | 1 =>
          simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, idxC1]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_eq]
        | 2 =>
          simp only [Function.comp_apply, Matrix.cons_val, idxC2]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_eq]
      · match r with
        | 0 =>
          simp only [Function.comp_apply, Matrix.cons_val_zero, idxZ]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_eq]
        | 1 =>
          simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, idxZ1]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_eq]
        | 2 =>
          simp only [Function.comp_apply, Matrix.cons_val, idxZ2, fin_snoc_mk_eq]
      · cases r using Fin.lastCases with
        | last =>
          simp only [Function.comp_apply, f1, Fin.snoc_last, idxZ1]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_eq]
        | cast r1 =>
          cases r1 using Fin.cases with
          | zero =>
            simp only [Function.comp_apply, f1, Fin.snoc_castSucc, Fin.cases_zero,
              Fin.cons_zero, idxC1]
            rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
              fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
              fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_eq]
          | succ i =>
            simp only [Function.comp_apply, f1, Fin.snoc_castSucc, Fin.cases_succ,
              Fin.cons_succ]
            exact hEnv i
      · cases r using Fin.lastCases with
        | last =>
          simp only [Function.comp_apply, f2, Fin.snoc_last, idxZ2]; rw [fin_snoc_mk_eq]
        | cast r1 =>
          cases r1 using Fin.cases with
          | zero =>
            simp only [Function.comp_apply, f2, Fin.snoc_castSucc, Fin.cases_zero,
              Fin.cons_zero, idxC2]
            rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
              fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_eq]
          | succ i =>
            simp only [Function.comp_apply, f2, Fin.snoc_castSucc, Fin.cases_succ,
              Fin.cons_succ]
            exact hEnv i
    constructor
    · rintro ⟨w₁, _, a₁, _, w₂, _, a₂, _, u₁, _, z₁, _, u₂, _, z₂, _,
        ⟨hCP, hZP⟩, hE1, hE2⟩
      obtain ⟨h1', h2', h3', h4'⟩ := hComp w₁ a₁ w₂ a₂ u₁ z₁ u₂ z₂
      rw [h1', eval_d0A_eq_pair] at hCP
      rw [h2', eval_d0A_eq_pair] at hZP
      obtain ⟨rfl, rfl⟩ := pair_inj.mp hCP
      rw [h3'] at hE1; rw [h4'] at hE2
      exact ⟨z₁, z₂, hZP, hE1, hE2⟩
    · rintro ⟨z₁, z₂, rfl, hE1, hE2⟩
      obtain ⟨w₁, hw₁, ha₁⟩ := exists_mem_pair_left c₁ c₂
      obtain ⟨w₂, hw₂, ha₂⟩ := exists_mem_pair_right c₁ c₂
      obtain ⟨u₁, hu₁, hz₁⟩ := exists_mem_pair_left z₁ z₂
      obtain ⟨u₂, hu₂, hz₂⟩ := exists_mem_pair_right z₁ z₂
      refine ⟨w₁, by rw [fin_snoc_mk_lt _ _ (by omega)]; exact hw₁,
        c₁, by rw [fin_snoc_mk_eq]; exact ha₁,
        w₂, by rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega)]; exact hw₂,
        c₂, by rw [fin_snoc_mk_eq]; exact ha₂,
        u₁, by rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_eq]; exact hu₁,
        z₁, by rw [fin_snoc_mk_eq]; exact hz₁,
        u₂, by rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_eq]; exact hu₂,
        z₂, by rw [fin_snoc_mk_eq]; exact hz₂, ?_⟩
      obtain ⟨h1', h2', h3', h4'⟩ := hComp w₁ c₁ w₂ c₂ u₁ z₁ u₂ z₂
      rw [h1', eval_d0A_eq_pair, h2', eval_d0A_eq_pair, h3', h4']
      exact ⟨⟨rfl, rfl⟩, hE1, hE2⟩
  constructor
  · rintro ⟨⟨z₁, hz₁, hE1⟩, ⟨z₂, hz₂, hE2⟩⟩
    exact ⟨pair z₁ z₂, hrc.pair_mem hz₁ hz₂,
      (hEval _).mpr ⟨z₁, z₂, rfl, hE1, hE2⟩⟩
  · rintro ⟨z, hzJ, hψ⟩
    obtain ⟨z₁, z₂, rfl, hE1, hE2⟩ := (hEval z).mp hψ
    obtain ⟨u₁, hu₁, hz₁⟩ := exists_mem_pair_left z₁ z₂
    obtain ⟨u₂, hu₂, hz₂⟩ := exists_mem_pair_right z₁ z₂
    exact ⟨⟨z₁, htr.mem_trans hz₁ (htr.mem_trans hu₁ hzJ), hE1⟩,
      ⟨z₂, htr.mem_trans hz₂ (htr.mem_trans hu₂ hzJ), hE2⟩⟩

theorem IsTowerS1.or {β' : Ordinal.{u}} (hβ' : 0 < β') {k m : ℕ}
    {R₁ R₂ : (Fin m → ZFSet.{u}) → Prop}
    (h1 : IsTowerS1 β' k m R₁) (h2 : IsTowerS1 β' k m R₂) :
    IsTowerS1 β' k m (fun xs ↦ R₁ xs ∨ R₂ xs) := by
  have hρ := reductTower_pos hβ' k
  have hrc := isRudClosedSet_jensen_of_pos hρ
  obtain ⟨φ₁, c₁, hc₁, hφ₁⟩ := h1
  obtain ⟨φ₂, c₂, hc₂, hφ₂⟩ := h2
  let idxC : Fin (m + 6) := ⟨0, by omega⟩
  let idxZ : Fin (m + 6) := ⟨m + 1, by omega⟩
  let idxC1 : Fin (m + 6) := ⟨m + 3, by omega⟩
  let idxC2 : Fin (m + 6) := ⟨m + 5, by omega⟩
  let f1 : Fin (m + 2) → Fin (m + 6) :=
    Fin.snoc (Fin.cases idxC1 (fun i : Fin m ↦ ⟨i.1 + 1, by omega⟩)) idxZ
  let f2 : Fin (m + 2) → Fin (m + 6) :=
    Fin.snoc (Fin.cases idxC2 (fun i : Fin m ↦ ⟨i.1 + 1, by omega⟩)) idxZ
  let body : Delta0A (m + 6) :=
    (d0AEqPair.mapVars ![idxC, idxC1, idxC2]).and ((φ₁.mapVars f1).or (φ₂.mapVars f2))
  let ψ : Delta0A (m + 2) :=
    Delta0A.bdEx ⟨0, by omega⟩ <| Delta0A.bdEx ⟨m + 2, by omega⟩ <|
    Delta0A.bdEx ⟨0, by omega⟩ <| Delta0A.bdEx ⟨m + 4, by omega⟩ body
  refine ⟨ψ, pair c₁ c₂, hrc.pair_mem hc₁ hc₂, fun xs hxs ↦ ?_⟩
  dsimp only
  rw [hφ₁ xs hxs, hφ₂ xs hxs]
  have hEval : ∀ z, ψ.Eval (reductTower β' k).2 (Fin.snoc (Fin.cons (pair c₁ c₂) xs) z) ↔
      φ₁.Eval (reductTower β' k).2 (Fin.snoc (Fin.cons c₁ xs) z) ∨
      φ₂.Eval (reductTower β' k).2 (Fin.snoc (Fin.cons c₂ xs) z) := by
    intro z
    simp only [ψ, body, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.eval_or,
      Delta0A.mapVars_eval]
    have hComp : ∀ w₁ a₁ w₂ a₂ : ZFSet.{u},
        let env := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.cons (pair c₁ c₂) xs) z) w₁) a₁) w₂) a₂
        env ∘ ![idxC, idxC1, idxC2] = ![pair c₁ c₂, a₁, a₂] ∧
        env ∘ f1 = Fin.snoc (Fin.cons a₁ xs) z ∧
        env ∘ f2 = Fin.snoc (Fin.cons a₂ xs) z := by
      intro w₁ a₁ w₂ a₂
      have hEnv : ∀ i : Fin m,
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc (Fin.cons (pair c₁ c₂) xs) z) w₁) a₁) w₂) a₂ :
              Fin (m + 6) → ZFSet.{u}) ⟨i.1 + 1, by omega⟩ = xs i := fun i ↦ by
        rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
          fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
          fin_snoc_mk_lt _ _ (by omega)]
        exact Fin.cons_succ _ _ i
      refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_, funext fun r ↦ ?_⟩
      · match r with
        | 0 =>
          dsimp only [Function.comp_apply, Matrix.cons_val_zero, idxC]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega)]; rfl
        | 1 =>
          simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, idxC1]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_eq]
        | 2 =>
          simp only [Function.comp_apply, Matrix.cons_val, idxC2, fin_snoc_mk_eq]
      · cases r using Fin.lastCases with
        | last =>
          simp only [Function.comp_apply, f1, Fin.snoc_last, idxZ]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_eq]
        | cast r1 =>
          cases r1 using Fin.cases with
          | zero =>
            simp only [Function.comp_apply, f1, Fin.snoc_castSucc, Fin.cases_zero,
              Fin.cons_zero, idxC1]
            rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_eq]
          | succ i =>
            simp only [Function.comp_apply, f1, Fin.snoc_castSucc, Fin.cases_succ,
              Fin.cons_succ]
            exact hEnv i
      · cases r using Fin.lastCases with
        | last =>
          simp only [Function.comp_apply, f2, Fin.snoc_last, idxZ]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_eq]
        | cast r1 =>
          cases r1 using Fin.cases with
          | zero =>
            simp only [Function.comp_apply, f2, Fin.snoc_castSucc, Fin.cases_zero,
              Fin.cons_zero, idxC2]
            rw [fin_snoc_mk_eq]
          | succ i =>
            simp only [Function.comp_apply, f2, Fin.snoc_castSucc, Fin.cases_succ,
              Fin.cons_succ]
            exact hEnv i
    constructor
    · rintro ⟨w₁, _, a₁, _, w₂, _, a₂, _, hCP, hOr⟩
      obtain ⟨h1', h2', h3'⟩ := hComp w₁ a₁ w₂ a₂
      rw [h1', eval_d0A_eq_pair] at hCP
      obtain ⟨rfl, rfl⟩ := pair_inj.mp hCP
      rwa [h2', h3'] at hOr
    · intro hOr
      obtain ⟨w₁, hw₁, ha₁⟩ := exists_mem_pair_left c₁ c₂
      obtain ⟨w₂, hw₂, ha₂⟩ := exists_mem_pair_right c₁ c₂
      refine ⟨w₁, by rw [fin_snoc_mk_lt _ _ (by omega)]; exact hw₁,
        c₁, by rw [fin_snoc_mk_eq]; exact ha₁,
        w₂, by rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega)]; exact hw₂,
        c₂, by rw [fin_snoc_mk_eq]; exact ha₂, ?_⟩
      obtain ⟨h1', h2', h3'⟩ := hComp w₁ c₁ w₂ c₂
      rw [h1', eval_d0A_eq_pair, h2', h3']
      exact ⟨rfl, hOr⟩
  constructor
  · rintro (⟨z, hz, hE⟩ | ⟨z, hz, hE⟩)
    · exact ⟨z, hz, (hEval z).mpr (Or.inl hE)⟩
    · exact ⟨z, hz, (hEval z).mpr (Or.inr hE)⟩
  · rintro ⟨z, hz, hψ⟩
    rcases (hEval z).mp hψ with hE | hE
    · exact Or.inl ⟨z, hz, hE⟩
    · exact Or.inr ⟨z, hz, hE⟩

theorem IsTowerD1.and {β' : Ordinal.{u}} (hβ' : 0 < β') {k m : ℕ}
    {R₁ R₂ : (Fin m → ZFSet.{u}) → Prop}
    (h1 : IsTowerD1 β' k m R₁) (h2 : IsTowerD1 β' k m R₂) :
    IsTowerD1 β' k m (fun xs ↦ R₁ xs ∧ R₂ xs) :=
  ⟨h1.1.and hβ' h2.1, (h1.2.or hβ' h2.2).congr fun _ _ ↦ not_and_or.symm⟩

theorem IsTowerD1.or {β' : Ordinal.{u}} (hβ' : 0 < β') {k m : ℕ}
    {R₁ R₂ : (Fin m → ZFSet.{u}) → Prop}
    (h1 : IsTowerD1 β' k m R₁) (h2 : IsTowerD1 β' k m R₂) :
    IsTowerD1 β' k m (fun xs ↦ R₁ xs ∨ R₂ xs) :=
  ⟨h1.1.or hβ' h2.1, (h1.2.and hβ' h2.2).congr fun _ _ ↦ not_or.symm⟩

theorem IsTowerD1.imp {β' : Ordinal.{u}} (hβ' : 0 < β') {k m : ℕ}
    {R₁ R₂ : (Fin m → ZFSet.{u}) → Prop}
    (h1 : IsTowerD1 β' k m R₁) (h2 : IsTowerD1 β' k m R₂) :
    IsTowerD1 β' k m (fun xs ↦ R₁ xs → R₂ xs) :=
  (h1.not.or hβ' h2).congr fun _ _ ↦ imp_iff_not_or.symm

theorem IsTowerD1.iff {β' : Ordinal.{u}} (hβ' : 0 < β') {k m : ℕ}
    {R₁ R₂ : (Fin m → ZFSet.{u}) → Prop}
    (h1 : IsTowerD1 β' k m R₁) (h2 : IsTowerD1 β' k m R₂) :
    IsTowerD1 β' k m (fun xs ↦ R₁ xs ↔ R₂ xs) :=
  ((h1.imp hβ' h2).and hβ' (h2.imp hβ' h1)).congr fun _ _ ↦ iff_iff_implies_and_implies.symm

/-- Existential quantification over `jensen (reductTower β' k).1` preserves `IsTowerS1`. -/
theorem IsTowerS1.ex {β' : Ordinal.{u}} (hβ' : 0 < β') {k m : ℕ}
    {R : (Fin (m + 1) → ZFSet.{u}) → Prop} (h : IsTowerS1 β' k (m + 1) R) :
    IsTowerS1 β' k m (fun xs ↦ ∃ w ∈ jensen (reductTower β' k).1, R (Fin.snoc xs w)) := by
  have hρ := reductTower_pos hβ' k
  have hrc := isRudClosedSet_jensen_of_pos hρ
  have htr := isTransitive_jensen (reductTower β' k).1
  obtain ⟨φ, c, hcJ, hφ⟩ := h
  let idxZ : Fin (m + 6) := ⟨m + 1, by omega⟩
  let idxW : Fin (m + 6) := ⟨m + 3, by omega⟩
  let idxU : Fin (m + 6) := ⟨m + 5, by omega⟩
  let f : Fin (m + 3) → Fin (m + 6) :=
    Fin.snoc (Fin.snoc (Fin.cases ⟨0, by omega⟩ (fun i : Fin m ↦ ⟨i.1 + 1, by omega⟩))
      idxW) idxU
  let body : Delta0A (m + 6) := (d0AEqPair.mapVars ![idxZ, idxW, idxU]).and (φ.mapVars f)
  let ψ : Delta0A (m + 2) :=
    Delta0A.bdEx ⟨m + 1, by omega⟩ <| Delta0A.bdEx ⟨m + 2, by omega⟩ <|
    Delta0A.bdEx ⟨m + 1, by omega⟩ <| Delta0A.bdEx ⟨m + 4, by omega⟩ body
  refine ⟨ψ, c, hcJ, fun xs hxs ↦ ?_⟩
  have hEval : ∀ z, ψ.Eval (reductTower β' k).2 (Fin.snoc (Fin.cons c xs) z) ↔
      ∃ w u, z = pair w u ∧
        φ.Eval (reductTower β' k).2 (Fin.snoc (Fin.cons c (Fin.snoc xs w)) u) := by
    intro z
    simp only [ψ, body, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval]
    have hComp : ∀ t₁ w t₂ u : ZFSet.{u},
        let env := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.cons c xs) z) t₁) w) t₂) u
        env ∘ ![idxZ, idxW, idxU] = ![z, w, u] ∧
        env ∘ f = Fin.snoc (Fin.cons c (Fin.snoc xs w)) u := by
      intro t₁ w t₂ u
      refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_⟩
      · match r with
        | 0 =>
          simp only [Function.comp_apply, Matrix.cons_val_zero, idxZ]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_eq]
        | 1 =>
          simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, idxW]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_eq]
        | 2 =>
          simp only [Function.comp_apply, Matrix.cons_val, idxU, fin_snoc_mk_eq]
      · cases r using Fin.lastCases with
        | last =>
          simp only [Function.comp_apply, f, Fin.snoc_last, idxU]; rw [fin_snoc_mk_eq]
        | cast r1 =>
          cases r1 using Fin.lastCases with
          | last =>
            simp only [Function.comp_apply, f, Fin.snoc_castSucc, Fin.snoc_last, idxW]
            rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_eq]
            have hL : (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ := rfl
            rw [hL, Fin.cons_succ, Fin.snoc_last]
          | cast r2 =>
            cases r2 using Fin.cases with
            | zero =>
              simp only [Function.comp_apply, f, Fin.snoc_castSucc, Fin.cases_zero]
              rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
                fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
                fin_snoc_mk_lt _ _ (by omega)]; rfl
            | succ i =>
              simp only [Function.comp_apply, f, Fin.snoc_castSucc, Fin.cases_succ]
              rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
                fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
                fin_snoc_mk_lt _ _ (by omega)]
              have hS : i.succ.castSucc = i.castSucc.succ := rfl
              rw [hS, Fin.cons_succ, Fin.snoc_castSucc]; exact Fin.cons_succ _ _ i
    constructor
    · rintro ⟨t₁, _, w, _, t₂, _, u, _, hP, hE⟩
      obtain ⟨h1', h2'⟩ := hComp t₁ w t₂ u
      rw [h1', eval_d0A_eq_pair] at hP; rw [h2'] at hE
      exact ⟨w, u, hP, hE⟩
    · rintro ⟨w, u, rfl, hE⟩
      obtain ⟨t₁, ht₁, hw⟩ := exists_mem_pair_left w u
      obtain ⟨t₂, ht₂, hu⟩ := exists_mem_pair_right w u
      refine ⟨t₁, by rw [fin_snoc_mk_eq]; exact ht₁,
        w, by rw [fin_snoc_mk_eq]; exact hw,
        t₂, by rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_eq]; exact ht₂,
        u, by rw [fin_snoc_mk_eq]; exact hu, ?_⟩
      obtain ⟨h1', h2'⟩ := hComp t₁ w t₂ u
      rw [h1', eval_d0A_eq_pair, h2']
      exact ⟨rfl, hE⟩
  constructor
  · rintro ⟨w, hwJ, hRw⟩
    obtain ⟨u, huJ, hφu⟩ := (hφ (Fin.snoc xs w) (fun i ↦ by
      cases i using Fin.lastCases with
      | last => simpa using hwJ | cast j => simpa using hxs j)).mp hRw
    exact ⟨pair w u, hrc.pair_mem hwJ huJ, (hEval _).mpr ⟨w, u, rfl, hφu⟩⟩
  · rintro ⟨z, hzJ, hψ⟩
    obtain ⟨w, u, rfl, hE⟩ := (hEval z).mp hψ
    obtain ⟨t₁, ht₁, hw⟩ := exists_mem_pair_left w u
    obtain ⟨t₂, ht₂, hu⟩ := exists_mem_pair_right w u
    have hwJ : w ∈ jensen (reductTower β' k).1 := htr.mem_trans hw (htr.mem_trans ht₁ hzJ)
    have huJ : u ∈ jensen (reductTower β' k).1 := htr.mem_trans hu (htr.mem_trans ht₂ hzJ)
    refine ⟨w, hwJ, (hφ (Fin.snoc xs w) (fun i ↦ by
      cases i using Fin.lastCases with
      | last => simpa using hwJ | cast j => simpa using hxs j)).mpr ⟨u, huJ, hE⟩⟩

/-- **Master Compression Theorem**: every $\Sigma_1(A_k)$ relation on `(reductTower β' k)`
compresses to a $\Delta_1(A_{k+1})$ relation on `(reductTower β' (k + 1))` (and in fact is
represented directly by membership in `A_{k+1}`). -/
theorem exists_masterCode_of_isTowerS1 {β' : Ordinal.{u}} (hβ' : 0 < β') {k m : ℕ}
    {R : (Fin m → ZFSet.{u}) → Prop} (hR : IsTowerS1 β' k m R) :
    ∃ (c₀ a₀ : ZFSet.{u}),
      c₀ ∈ jensen (reductTower β' (k + 1)).1 ∧
      a₀ ∈ jensen (reductTower β' (k + 1)).1 ∧
      ∀ xs : Fin m → ZFSet.{u}, (∀ i, xs i ∈ jensen (reductTower β' (k + 1)).1) →
        (R xs ↔ pair c₀ (pair a₀ (vecToTuple xs)) ∈ (reductTower β' (k + 1)).2) := by
  set ρk := (reductTower β' k).1
  set Ak := (reductTower β' k).2
  set ρ1 := (reductTower β' (k + 1)).1
  have hρk : 0 < ρk := reductTower_pos hβ' k
  have hρ1 : 0 < ρ1 := reductTower_pos hβ' (k + 1)
  have hρ1le : ρ1 ≤ ρk := reductTower_le_succ hβ' k
  have hrc1 := isRudClosedSet_jensen_of_pos hρ1
  obtain ⟨φ, c, hcJ, hφ⟩ := hR
  let fOrd : Fin (m + 2) → Fin (m + 2) :=
    Fin.snoc (Fin.cases (Fin.natAdd m (0 : Fin 2)) (fun i : Fin m ↦ Fin.castAdd 2 i))
      (Fin.natAdd m (1 : Fin 2))
  obtain ⟨ψ1, hψ1⟩ := exists_delta0A_pack_vec (k := 2) (φ.mapVars fOrd)
  let ψ2 : Delta0A 3 := ψ1.mapVars ![1, 0, 2]
  have hψ2 : ∀ (xs : Fin m → ZFSet.{u}) (z : ZFSet.{u}),
      ψ2.Eval Ak (Fin.snoc (Fin.snoc ![c] (vecToTuple xs)) z) ↔
        φ.Eval Ak (Fin.snoc (Fin.cons c xs) z) := by
    intro xs z
    have hVec1 : Fin.snoc (Fin.snoc ![c] (vecToTuple xs)) z ∘ ![1, 0, 2] =
        Fin.cons (vecToTuple xs) ![c, z] :=
      funext fun r ↦ by match r with | 0 => rfl | 1 => rfl | 2 => rfl
    rw [Delta0A.mapVars_eval, hVec1, hψ1, Delta0A.mapVars_eval]
    refine iff_of_eq (congrArg (φ.Eval Ak) (funext fun r ↦ ?_))
    cases r using Fin.lastCases with
    | last => simp [fOrd, Fin.append_right]
    | cast r1 =>
      cases r1 using Fin.cases with
      | zero => simp [fOrd, Fin.append_right]
      | succ i =>
        simp only [Function.comp_apply, fOrd, Fin.snoc_castSucc, Fin.cases_succ, Fin.cons_succ]
        exact Fin.append_left xs ![c, z] i
  have hpSpec : IsReductParam ρk Ak (reductParam ρk Ak) :=
    reductParam_spec (reductTower_hasParam hβ' k)
  obtain ⟨ψ3, a₀, ha₀, hψ3⟩ := exists_delta0A3_of_sigma1_with_hull_params
    hρk hρ1 hρ1le hpSpec.2.2 (n := 1) ψ2 ![c] (fun i ↦ by match i with | 0 => exact hcJ)
  refine ⟨ψ3.toZFCode.{u}, a₀, ψ3.toZFCode_mem_jensen hρ1, ha₀, fun xs hxs ↦ ?_⟩
  have ht1 : vecToTuple xs ∈ jensen ρ1 := vecToTuple_mem_jensen hρ1 xs hxs
  have hxsK : ∀ i, xs i ∈ jensen ρk := fun i ↦ jensen_subset_of_le hρ1le (hxs i)
  rw [hφ xs hxsK]
  have hEq1 : (∃ z ∈ jensen ρk, φ.Eval Ak (Fin.snoc (Fin.cons c xs) z)) ↔
      (∃ z ∈ jensen ρk, ψ2.Eval Ak (Fin.snoc (Fin.snoc ![c] (vecToTuple xs)) z)) :=
    exists_congr fun z ↦ and_congr Iff.rfl (hψ2 xs z).symm
  rw [hEq1, hψ3 (vecToTuple xs) ht1]
  change _ ↔ pair ψ3.toZFCode.{u} (pair a₀ (vecToTuple xs)) ∈ reductPred ρk Ak
  rw [reductPred_def]
  constructor
  · intro hEx
    exact ⟨hrc1.pair_mem (ψ3.toZFCode_mem_jensen hρ1) (hrc1.pair_mem ha₀ ht1),
      ψ3, pair a₀ (vecToTuple xs), hrc1.pair_mem ha₀ ht1, rfl, hEx⟩
  · rintro ⟨_, ψ', x', _, hEq, hEx⟩
    obtain ⟨hc', hx'⟩ := pair_inj.mp hEq
    have hψEq : ψ' = ψ3 := Delta0A.toZFCode_injective hc'.symm
    subst hψEq; subst hx'
    exact hEx

theorem isTowerD1_succ_of_s1 {β' : Ordinal.{u}} (hβ' : 0 < β') {k m : ℕ}
    {R : (Fin m → ZFSet.{u}) → Prop} (hR : IsTowerS1 β' k m R) :
    IsTowerD1 β' (k + 1) m R := by
  set ρ1 := (reductTower β' (k + 1)).1
  set A1 := (reductTower β' (k + 1)).2
  have hρ1 : 0 < ρ1 := reductTower_pos hβ' (k + 1)
  have hrc1 := isRudClosedSet_jensen_of_pos hρ1
  obtain ⟨c₀, a₀, hc₀, ha₀, hMC⟩ := exists_masterCode_of_isTowerS1 hβ' hR
  obtain ⟨θTup, hθTup⟩ := exists_delta0A_eq_vecToTuple.{u} m
  let idxC : Fin (m + 10) := ⟨0, by omega⟩
  let idxP : Fin (m + 10) := ⟨m + 1, by omega⟩
  let idxC0 : Fin (m + 10) := ⟨m + 3, by omega⟩
  let idxA0 : Fin (m + 10) := ⟨m + 5, by omega⟩
  let idxQ : Fin (m + 10) := ⟨m + 7, by omega⟩
  let idxT : Fin (m + 10) := ⟨m + 9, by omega⟩
  let fTup : Fin (m + 1) → Fin (m + 10) :=
    Fin.cases idxT (fun i : Fin m ↦ ⟨i.1 + 1, by omega⟩)
  let eqBody : Delta0A (m + 10) :=
    (d0AEqPair.mapVars ![idxC, idxC0, idxA0]).and <|
      (d0AEqPair.mapVars ![idxP, idxC0, idxQ]).and <|
        (d0AEqPair.mapVars ![idxQ, idxA0, idxT]).and (θTup.mapVars fTup)
  let eqForm : Delta0A (m + 2) :=
    Delta0A.bdEx ⟨0, by omega⟩ <| Delta0A.bdEx ⟨m + 2, by omega⟩ <|
    Delta0A.bdEx ⟨0, by omega⟩ <| Delta0A.bdEx ⟨m + 4, by omega⟩ <|
    Delta0A.bdEx ⟨m + 1, by omega⟩ <| Delta0A.bdEx ⟨m + 6, by omega⟩ <|
    Delta0A.bdEx ⟨m + 7, by omega⟩ <| Delta0A.bdEx ⟨m + 8, by omega⟩ eqBody
  have hEqEval : ∀ (xs : Fin m → ZFSet.{u}) (p : ZFSet.{u}),
      eqForm.Eval A1 (Fin.snoc (Fin.cons (pair c₀ a₀) xs) p) ↔
        p = pair c₀ (pair a₀ (vecToTuple xs)) := by
    intro xs p
    simp only [eqForm, eqBody, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval]
    have hComp : ∀ w₁ c' w₂ a' u₁ q v₁ t : ZFSet.{u},
        let env := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.cons (pair c₀ a₀) xs) p) w₁) c') w₂) a')
            u₁) q) v₁) t
        env ∘ ![idxC, idxC0, idxA0] = ![pair c₀ a₀, c', a'] ∧
        env ∘ ![idxP, idxC0, idxQ] = ![p, c', q] ∧
        env ∘ ![idxQ, idxA0, idxT] = ![q, a', t] ∧
        env ∘ fTup = Fin.cons t xs := by
      intro w₁ c' w₂ a' u₁ q v₁ t
      refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_,
        funext fun r ↦ ?_, funext fun r ↦ ?_⟩
      · match r with
        | 0 =>
          simp only [Function.comp_apply, Matrix.cons_val_zero, idxC]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega)]; rfl
        | 1 =>
          simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, idxC0]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_eq]
        | 2 =>
          simp only [Function.comp_apply, Matrix.cons_val, idxA0]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_eq]
      · match r with
        | 0 =>
          simp only [Function.comp_apply, Matrix.cons_val_zero, idxP]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_eq]
        | 1 =>
          simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, idxC0]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_eq]
        | 2 =>
          simp only [Function.comp_apply, Matrix.cons_val, idxQ]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_eq]
      · match r with
        | 0 =>
          simp only [Function.comp_apply, Matrix.cons_val_zero, idxQ]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_eq]
        | 1 =>
          simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, idxA0]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_eq]
        | 2 =>
          simp only [Function.comp_apply, Matrix.cons_val, idxT, fin_snoc_mk_eq]
      · cases r using Fin.cases with
        | zero =>
          simp only [Function.comp_apply, fTup, Fin.cases_zero, Fin.cons_zero, idxT,
            fin_snoc_mk_eq]
        | succ i =>
          simp only [Function.comp_apply, fTup, Fin.cases_succ, Fin.cons_succ]
          rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
            fin_snoc_mk_lt _ _ (by omega)]
          exact Fin.cons_succ _ _ i
    constructor
    · rintro ⟨w₁, _, c', _, w₂, _, a', _, u₁, _, q, _, v₁, _, t, _, h1, h2, h3, h4⟩
      obtain ⟨e1, e2, e3, e4⟩ := hComp w₁ c' w₂ a' u₁ q v₁ t
      rw [e1, eval_d0A_eq_pair] at h1; rw [e2, eval_d0A_eq_pair] at h2
      rw [e3, eval_d0A_eq_pair] at h3; rw [e4, hθTup] at h4
      obtain ⟨rfl, rfl⟩ := pair_inj.mp h1
      rw [h2, h3, h4]
    · rintro rfl
      let t := vecToTuple xs
      let q := pair a₀ t
      obtain ⟨w₁, hw₁, hc'⟩ := exists_mem_pair_left c₀ a₀
      obtain ⟨w₂, hw₂, ha'⟩ := exists_mem_pair_right c₀ a₀
      obtain ⟨u₁, hu₁, hq'⟩ := exists_mem_pair_right c₀ q
      obtain ⟨v₁, hv₁, ht'⟩ := exists_mem_pair_right a₀ t
      refine ⟨w₁, ?_, c₀, ?_, w₂, ?_, a₀, ?_, u₁, ?_, q, ?_, v₁, ?_, t, ?_, ?_⟩
      · rw [fin_snoc_mk_lt _ _ (by omega)]; exact hw₁
      · rw [fin_snoc_mk_eq]; exact hc'
      · rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
          fin_snoc_mk_lt _ _ (by omega)]; exact hw₂
      · rw [fin_snoc_mk_eq]; exact ha'
      · rw [fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
          fin_snoc_mk_lt _ _ (by omega), fin_snoc_mk_lt _ _ (by omega),
          fin_snoc_mk_eq]; exact hu₁
      · rw [fin_snoc_mk_eq]; exact hq'
      · rw [fin_snoc_mk_eq]; exact hv₁
      · rw [fin_snoc_mk_eq]; exact ht'
      · obtain ⟨e1, e2, e3, e4⟩ := hComp w₁ c₀ w₂ a₀ u₁ q v₁ t
        rw [e1, eval_d0A_eq_pair, e2, eval_d0A_eq_pair, e3, eval_d0A_eq_pair, e4, hθTup]
        exact ⟨rfl, rfl, rfl, rfl⟩
  let φPos : Delta0A (m + 2) := eqForm.and (Delta0A.pred (Fin.last (m + 1)))
  let φNeg : Delta0A (m + 2) := eqForm.and (Delta0A.pred (Fin.last (m + 1))).not
  refine ⟨⟨φPos, pair c₀ a₀, hrc1.pair_mem hc₀ ha₀, fun xs hxs ↦ ?_⟩,
    ⟨φNeg, pair c₀ a₀, hrc1.pair_mem hc₀ ha₀, fun xs hxs ↦ ?_⟩⟩
  · rw [hMC xs hxs]
    have hpJ : pair c₀ (pair a₀ (vecToTuple xs)) ∈ jensen ρ1 :=
      hrc1.pair_mem hc₀ (hrc1.pair_mem ha₀ (vecToTuple_mem_jensen hρ1 xs hxs))
    constructor
    · intro hIn
      refine ⟨pair c₀ (pair a₀ (vecToTuple xs)), hpJ, ?_⟩
      simp only [φPos, Delta0A.eval_and, Delta0A.eval_pred, Fin.snoc_last]
      exact ⟨(hEqEval xs _).mpr rfl, hIn⟩
    · rintro ⟨p, _, hp⟩
      simp only [φPos, Delta0A.eval_and, Delta0A.eval_pred, Fin.snoc_last] at hp
      exact ((hEqEval xs p).mp hp.1) ▸ hp.2
  · dsimp only
    rw [hMC xs hxs]
    have hpJ : pair c₀ (pair a₀ (vecToTuple xs)) ∈ jensen ρ1 :=
      hrc1.pair_mem hc₀ (hrc1.pair_mem ha₀ (vecToTuple_mem_jensen hρ1 xs hxs))
    constructor
    · intro hNot
      refine ⟨pair c₀ (pair a₀ (vecToTuple xs)), hpJ, ?_⟩
      simp only [φNeg, Delta0A.eval_and, Delta0A.eval_not, Delta0A.eval_pred, Fin.snoc_last]
      exact ⟨(hEqEval xs _).mpr rfl, hNot⟩
    · rintro ⟨p, _, hp⟩
      simp only [φNeg, Delta0A.eval_and, Delta0A.eval_not, Delta0A.eval_pred, Fin.snoc_last] at hp
      exact ((hEqEval xs p).mp hp.1) ▸ hp.2

theorem isTowerS1_reductDec {β' : Ordinal.{u}} (hβ' : 0 < β') (k : ℕ) :
    IsTowerS1 β' k 2 (fun xs ↦
      ReductDec (reductTower β' k).1 (reductTower β' k).2 (xs 0) (xs 1)) := by
  set ρk := (reductTower β' k).1
  set Ak := (reductTower β' k).2
  set ρ1 := (reductTower β' (k + 1)).1
  have hρk : 0 < ρk := reductTower_pos hβ' k
  have hρ1le : ρ1 ≤ ρk := reductTower_le_succ hβ' k
  let p := reductParam ρk Ak
  have hpJ : ordListToTuple p ∈ jensen ρk :=
    ordListToTuple_mem_jensen hρk fun o ho ↦ reductParam_lt ρk Ak o ho
  let qs7 : Fin 7 → ZFSet.{u} :=
    ![ordListToTuple p, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2, natZF.{u} 3,
      natZF.{u} 4, natZF.{u} 5]
  have hqs7J : ∀ i, qs7 i ∈ jensen ρk := fun i ↦ by
    match i with
    | 0 => exact hpJ | 1 => exact natZF_mem_jensen hρk 0
    | 2 => exact natZF_mem_jensen hρk 1 | 3 => exact natZF_mem_jensen hρk 2
    | 4 => exact natZF_mem_jensen hρk 3 | 5 => exact natZF_mem_jensen hρk 4
    | 6 => exact natZF_mem_jensen hρk 5
  obtain ⟨ψPack, hψPack⟩ := exists_delta0A_pack_vec (n := 7) (k := 3) reductDecForm.{u}
  have hCore : IsTowerS1 β' k 2 (fun xs ↦ ∃ z ∈ jensen ρk,
      reductDecForm.{u}.Eval Ak
        (Fin.snoc (Fin.snoc (Fin.snoc qs7 (xs 0)) (xs 1)) z)) := by
    refine ⟨ψPack, vecToTuple qs7, vecToTuple_mem_jensen hρk qs7 hqs7J, fun xs _ ↦ ?_⟩
    refine exists_congr fun z ↦ and_congr Iff.rfl ?_
    let y3 : Fin 3 → ZFSet.{u} := ![xs 0, xs 1, z]
    have hV : (Fin.snoc (Fin.cons (vecToTuple qs7) xs) z : Fin 4 → ZFSet.{u}) =
        Fin.cons (vecToTuple qs7) y3 :=
      funext fun (r : Fin 4) ↦ by
        match r with
        | 0 => rfl
        | 1 => exact (fin_snoc_mk_lt _ z (k := 1) (by omega)).trans rfl
        | 2 => exact (fin_snoc_mk_lt _ z (k := 2) (by omega)).trans rfl
        | 3 => exact fin_snoc_mk_eq _ z
    rw [hV, hψPack]
    refine iff_of_eq (congrArg (reductDecForm.{u}.Eval Ak) (funext fun r ↦ ?_))
    match r with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
    | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl
  rcases hρ1le.eq_or_lt with hEq | hLt
  · refine hCore.congr fun xs hxs ↦ ?_
    have hx0 : xs 0 ∈ jensen ρk := hxs 0
    have hx1 : xs 1 ∈ jensen ρk := hxs 1
    change _ ↔ ReductDec ρk Ak (xs 0) (xs 1)
    simp only [ReductDec, show reductOrd ρk Ak = ρk from hEq, hx0, hx1, true_and]
    refine exists_congr fun z ↦ and_congr Iff.rfl
      (iff_of_eq (congrArg (reductDecForm.{u}.Eval Ak) (funext fun r ↦ ?_)))
    match r with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
    | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl
  · have hJ1 : jensen ρ1 ∈ jensen ρk := jensen_mem_of_lt hLt
    have hMem1 : IsTowerS1 β' k 2 (fun xs ↦ xs 0 ∈ jensen ρ1) :=
      (IsTowerS1.of_delta0A hβ' k 2 (Delta0A.mem 1 0) hJ1).congr fun xs _ ↦ by
        simp [Delta0A.eval_mem]
    refine (hMem1.and hβ' hCore).congr fun xs hxs ↦ ?_
    have hx1 : xs 1 ∈ jensen ρk := hxs 1
    change xs 0 ∈ jensen ρ1 ∧ _ ↔ ReductDec ρk Ak (xs 0) (xs 1)
    simp only [ReductDec, hx1, true_and]
    refine and_congr Iff.rfl (exists_congr fun z ↦ and_congr Iff.rfl
      (iff_of_eq (congrArg (reductDecForm.{u}.Eval Ak) (funext fun r ↦ ?_))))
    match r with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
    | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl


/-- Pulling back any `IsTowerS1` relation at level `k` along `ReductDec` produces an `IsTowerD1`
relation at level `k + 1`. -/
theorem IsTowerS1.pullback_reductDec {β' : Ordinal.{u}} (hβ' : 0 < β') {k : ℕ} :
    ∀ {m : ℕ} {R : (Fin m → ZFSet.{u}) → Prop}, IsTowerS1 β' k m R →
      IsTowerD1 β' (k + 1) m (fun es ↦
        ∃ ys : Fin m → ZFSet.{u},
          (∀ i, ReductDec (reductTower β' k).1 (reductTower β' k).2 (es i) (ys i)) ∧
          R ys) := by
  set ρk := (reductTower β' k).1
  set Ak := (reductTower β' k).2
  have hAux : ∀ (r m : ℕ) (R : (Fin (r + m) → ZFSet.{u}) → Prop),
      IsTowerS1 β' k (r + m) R →
      IsTowerS1 β' k (r + m) (fun xs ↦
        ∃ ys : Fin r → ZFSet.{u},
          (∀ i : Fin r, ReductDec ρk Ak (xs (Fin.castAdd m i)) (ys i)) ∧
          R (Fin.append ys (fun j : Fin m ↦ xs (Fin.natAdd r j)))) := by
    intro r
    induction r with
    | zero =>
      intro m R hR
      refine hR.congr fun xs _ ↦ ?_
      have hAp : ∀ (ys : Fin 0 → ZFSet.{u}),
          Fin.append ys (fun j : Fin m ↦ xs (Fin.natAdd 0 j)) = xs := fun ys ↦
        funext fun i ↦ by
          cases i using Fin.addCases with
          | left u => exact Fin.elim0 u
          | right v =>
            rw [Fin.append_right]
      constructor
      · intro h; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, (hAp Fin.elim0).symm ▸ h⟩
      · rintro ⟨ys, _, h⟩; exact hAp ys ▸ h
    | succ r ih =>
      intro m R hR
      let fOrdR : Fin (r + 1 + m) → Fin (r + (m + 1)) :=
        Fin.addCases (m := r + 1) (n := m)
          (fun u ↦ u.lastCases (Fin.natAdd r (0 : Fin (m + 1)))
            (fun u' : Fin r ↦ Fin.castAdd (m + 1) u'))
          (fun v : Fin m ↦ Fin.natAdd r v.succ)
      let R' : (Fin (r + (m + 1)) → ZFSet.{u}) → Prop := fun ws ↦ R (ws ∘ fOrdR)
      have hR' : IsTowerS1 β' k (r + (m + 1)) R' := hR.relabel fOrdR
      have hIH := ih (m + 1) R' hR'
      let idxER : Fin (r + 1 + m + 1) := (Fin.castAdd m (Fin.last r)).castSucc
      let idxY : Fin (r + 1 + m + 1) := Fin.last (r + 1 + m)
      let fStep : Fin (r + (m + 1)) → Fin (r + 1 + m + 1) :=
        Fin.addCases (m := r) (n := m + 1)
          (fun u : Fin r ↦ (Fin.castAdd m u.castSucc).castSucc)
          (fun v : Fin (m + 1) ↦
            Fin.cases idxY (fun j : Fin m ↦ (Fin.natAdd (r + 1) j).castSucc) v)
      have hDec : IsTowerS1 β' k (r + 1 + m + 1)
          (fun ws ↦ ReductDec ρk Ak (ws idxER) (ws idxY)) :=
        (isTowerS1_reductDec hβ' k).relabel ![idxER, idxY]
      have hBoth := (hDec.and hβ' (hIH.relabel fStep)).ex hβ'
      refine hBoth.congr fun xs _ ↦ ?_
      constructor
      · rintro ⟨y, _, hDecY, ys', hYs', hRY⟩
        refine ⟨Fin.snoc ys' y, fun i ↦ ?_, ?_⟩
        · cases i using Fin.lastCases with
          | last => simpa [idxER, idxY] using hDecY
          | cast u =>
            have h1 := hYs' u
            simp only [Function.comp_apply, fStep, Fin.addCases_left, Fin.snoc_castSucc] at h1
            simpa using h1
        · convert hRY using 1
          funext a
          cases a using Fin.addCases with
          | left u =>
            cases u using Fin.lastCases with
            | last => simp [fOrdR, fStep, idxY]
            | cast u' => simp [fOrdR, fStep, Fin.append_left]
          | right v =>
            simp only [Fin.append_right, Function.comp_apply, fOrdR, Fin.addCases_right,
              fStep, Fin.cases_succ, Fin.snoc_castSucc]
      · rintro ⟨ys, hYs, hRys⟩
        have hyJ : ys (Fin.last r) ∈ jensen ρk := (hYs (Fin.last r)).2.1
        refine ⟨ys (Fin.last r), hyJ, ?_, fun u ↦ ys u.castSucc, fun u ↦ ?_, ?_⟩
        · simpa [idxER, idxY] using hYs (Fin.last r)
        · simp only [Function.comp_apply, fStep, Fin.addCases_left, Fin.snoc_castSucc]
          exact hYs u.castSucc
        · convert hRys using 1
          funext a
          cases a using Fin.addCases with
          | left u =>
            cases u using Fin.lastCases with
            | last => simp [fOrdR, fStep, idxY]
            | cast u' => simp [fOrdR, fStep, Fin.append_left]
          | right v =>
            simp only [Fin.append_right, Function.comp_apply, fOrdR, Fin.addCases_right,
              fStep, Fin.cases_succ, Fin.snoc_castSucc]
  intro m R hR
  have hS := hAux m 0 (fun xs ↦ R (xs ∘ Fin.castAdd 0)) (hR.relabel (Fin.castAdd 0))
  let f0 : Fin (m + 0) → Fin m := Fin.cast (Nat.add_zero m)
  have hS' : IsTowerS1 β' k m (fun es ↦
      ∃ ys : Fin m → ZFSet.{u}, (∀ i, ReductDec ρk Ak (es i) (ys i)) ∧ R ys) :=
    (hS.relabel f0).congr fun es _ ↦ by
      refine exists_congr fun ys ↦ and_congr (forall_congr' fun i ↦ ?_) ?_
      · have hfi : f0 (Fin.castAdd 0 i) = i := by ext; rfl
        simp only [Function.comp_apply, hfi]
      · refine iff_of_eq (congrArg R (funext fun i ↦ ?_))
        exact Fin.append_left ys _ i
  exact isTowerD1_succ_of_s1 hβ' hS'

/-- Universal quantification over `jensen ρ_k` pulled back along `ReductDec` produces `IsTowerD1`
at level `k + 1`. -/
theorem IsTowerD1.all_pullback_reductDec {β' : Ordinal.{u}} (hβ' : 0 < β') {k m : ℕ}
    {R : (Fin (m + 1) → ZFSet.{u}) → Prop} (hR : IsTowerD1 β' k (m + 1) R) :
    IsTowerD1 β' (k + 1) m (fun es ↦
      ∃ ys : Fin m → ZFSet.{u},
        (∀ i, ReductDec (reductTower β' k).1 (reductTower β' k).2 (es i) (ys i)) ∧
        ∀ w ∈ jensen (reductTower β' k).1, R (Fin.snoc ys w)) := by
  set ρk := (reductTower β' k).1
  set Ak := (reductTower β' k).2
  have hDom : IsTowerD1 β' (k + 1) m (fun es ↦
      ∃ ys : Fin m → ZFSet.{u}, ∀ i, ReductDec ρk Ak (es i) (ys i)) :=
    ((IsTowerD1.of_const hβ' k m True).1.pullback_reductDec hβ').congr fun _ _ ↦
      exists_congr fun _ ↦ iff_of_eq (and_true _)
  have hBad : IsTowerD1 β' (k + 1) m (fun es ↦
      ∃ ys : Fin m → ZFSet.{u},
        (∀ i, ReductDec ρk Ak (es i) (ys i)) ∧
        ∃ w ∈ jensen ρk, ¬ R (Fin.snoc ys w)) :=
    (hR.2.ex hβ').pullback_reductDec hβ'
  refine (hDom.and hβ' hBad.not).congr fun es _ ↦ ?_
  constructor
  · rintro ⟨⟨ys, hYs⟩, hNot⟩
    refine ⟨ys, hYs, fun w hw ↦ ?_⟩
    by_contra hnw
    exact hNot ⟨ys, hYs, w, hw, hnw⟩
  · rintro ⟨ys, hYs, hAll⟩
    refine ⟨⟨ys, hYs⟩, ?_⟩
    rintro ⟨ys', hYs', w, hw, hnw⟩
    have hEq : ys' = ys := funext fun i ↦ reductDec_unique (hYs' i) (hYs i)
    exact hnw (hEq ▸ hAll w hw)

/-! ### 3. Reduct-Tower Representations -/

/-- A reduct-tower representation of a transitive set `V ⊇ jensen β'` at level `level` of
`reductTower β'`. -/
structure TowerRep (β' : Ordinal.{u}) (V : ZFSet.{u}) where
  /-- Reduct tower level at which `V` is coded. -/
  level : ℕ
  jensen_sub : jensen β' ⊆ V
  /-- Set-theoretic graph of the partial decoding relation from
  `jensen (reductTower β' level).1` onto `V`. -/
  decGraph : ZFSet.{u}
  dom_sub : ∀ e v, pair e v ∈ decGraph → e ∈ jensen (reductTower β' level).1
  ran_sub : ∀ e v, pair e v ∈ decGraph → v ∈ V
  unique : ∀ e v₁ v₂, pair e v₁ ∈ decGraph → pair e v₂ ∈ decGraph → v₁ = v₂
  surj : ∀ v ∈ V, ∃ e, pair e v ∈ decGraph
  dom_d1 : IsTowerD1 β' level 1 (fun xs ↦ ∃ v, pair (xs 0) v ∈ decGraph)
  eq_d1 : IsTowerD1 β' level 2
    (fun xs ↦ ∃ v₁ v₂, pair (xs 0) v₁ ∈ decGraph ∧ pair (xs 1) v₂ ∈ decGraph ∧ v₁ = v₂)
  mem_d1 : IsTowerD1 β' level 2
    (fun xs ↦ ∃ v₁ v₂, pair (xs 0) v₁ ∈ decGraph ∧ pair (xs 1) v₂ ∈ decGraph ∧ v₁ ∈ v₂)
  val_d1 : IsTowerD1 β' level 2
    (fun xs ↦ xs 1 ∈ jensen (reductTower β' level).1 ∧ pair (xs 0) (xs 1) ∈ decGraph)

/-- Partial decoding relation extracted from `TowerRep.decGraph`. -/
def TowerRep.dec {β' : Ordinal.{u}} {V : ZFSet.{u}} (rep : TowerRep β' V)
    (e v : ZFSet.{u}) : Prop :=
  pair e v ∈ rep.decGraph

/-- Base `TowerRep` for `V = jensen β'` at level `0`. -/
noncomputable def towerRepBase {β' : Ordinal.{u}} (hβ' : 0 < β') :
    TowerRep β' (jensen β') :=
  let decGraph0 : ZFSet.{u} :=
    ((jensen β').prod (jensen β')).sep fun p ↦ ∃ e ∈ jensen β', p = pair e e
  have hDec0 : ∀ e v, pair e v ∈ decGraph0 ↔ e ∈ jensen β' ∧ e = v := fun e v ↦ by
    simp only [decGraph0, mem_sep, pair_mem_prod]
    constructor
    · rintro ⟨_, x, hx, hEq⟩
      obtain ⟨rfl, rfl⟩ := pair_inj.mp hEq
      exact ⟨hx, rfl⟩
    · rintro ⟨he, rfl⟩
      exact ⟨⟨he, he⟩, e, he, rfl⟩
  { level := 0
    jensen_sub := subset_rfl
    decGraph := decGraph0
    dom_sub := fun _ _ h ↦ ((hDec0 _ _).mp h).1
    ran_sub := fun _ _ h ↦ let ⟨h1, h2⟩ := (hDec0 _ _).mp h; h2 ▸ h1
    unique := fun _ _ _ h1 h2 ↦
      ((hDec0 _ _).mp h1).2.symm.trans ((hDec0 _ _).mp h2).2
    surj := fun v hv ↦ ⟨v, (hDec0 v v).mpr ⟨hv, rfl⟩⟩
    dom_d1 := (IsTowerD1.of_const hβ' 0 1 True).congr fun xs hxs ↦
      ⟨fun _ ↦ ⟨xs 0, (hDec0 _ _).mpr ⟨hxs 0, rfl⟩⟩, fun _ ↦ trivial⟩
    eq_d1 := (IsTowerD1.of_eq hβ' 0 2 0 1).congr fun xs hxs ↦
      ⟨fun h ↦ ⟨xs 0, xs 1, (hDec0 _ _).mpr ⟨hxs 0, rfl⟩, (hDec0 _ _).mpr ⟨hxs 1, rfl⟩, h⟩,
        fun ⟨_, _, h1, h2, h⟩ ↦
          ((hDec0 _ _).mp h1).2.trans (h.trans ((hDec0 _ _).mp h2).2.symm)⟩
    mem_d1 := (IsTowerD1.of_mem hβ' 0 2 0 1).congr fun xs hxs ↦
      ⟨fun h ↦ ⟨xs 0, xs 1, (hDec0 _ _).mpr ⟨hxs 0, rfl⟩, (hDec0 _ _).mpr ⟨hxs 1, rfl⟩, h⟩,
        fun ⟨_, _, h1, h2, h⟩ ↦
          ((hDec0 _ _).mp h1).2 ▸ ((hDec0 _ _).mp h2).2 ▸ h⟩
    val_d1 := (IsTowerD1.of_eq hβ' 0 2 0 1).congr fun _ hxs ↦
      ⟨fun h ↦ ⟨hxs 1, (hDec0 _ _).mpr ⟨hxs 0, h⟩⟩,
        fun ⟨_, h⟩ ↦ ((hDec0 _ _).mp h).2⟩ }

/-- Lifting a `TowerRep β' V` from level `k` to level `k + 1` along `ReductDec`. -/
noncomputable def TowerRep.lift {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}}
    (rep : TowerRep β' V) : TowerRep β' V :=
  let k := rep.level
  let ρk := (reductTower β' k).1
  let Ak := (reductTower β' k).2
  let ρ1 := (reductTower β' (k + 1)).1
  let dec' : ZFSet.{u} → ZFSet.{u} → Prop := fun e v ↦
    ∃ e', ReductDec ρk Ak e e' ∧ rep.dec e' v
  let decGraph' : ZFSet.{u} :=
    ((jensen ρ1).prod V).sep fun p ↦ ∃ e v, p = pair e v ∧ dec' e v
  have hDec' : ∀ e v, pair e v ∈ decGraph' ↔ dec' e v := fun e v ↦ by
    simp only [decGraph', mem_sep, pair_mem_prod]
    constructor
    · rintro ⟨_, e₀, v₀, hEq, h⟩
      obtain ⟨rfl, rfl⟩ := pair_inj.mp hEq
      exact h
    · rintro ⟨e', hR, hD⟩
      exact ⟨⟨hR.1, rep.ran_sub _ _ hD⟩, e, v, rfl, e', hR, hD⟩
  { level := k + 1
    jensen_sub := rep.jensen_sub
    decGraph := decGraph'
    dom_sub := fun _ _ h ↦ let ⟨_, hR, _⟩ := (hDec' _ _).mp h; hR.1
    ran_sub := fun _ _ h ↦ let ⟨_, _, hD⟩ := (hDec' _ _).mp h; rep.ran_sub _ _ hD
    unique := fun _ _ _ h1 h2 ↦ by
      obtain ⟨e₁, hR1, hD1⟩ := (hDec' _ _).mp h1
      obtain ⟨e₂, hR2, hD2⟩ := (hDec' _ _).mp h2
      exact rep.unique e₁ _ _ hD1 (reductDec_unique hR1 hR2 ▸ hD2)
    surj := fun v hv ↦ by
      obtain ⟨e', he'⟩ := rep.surj v hv
      obtain ⟨e, he⟩ := reductDec_surj (reductTower_pos hβ' k) (reductTower_amenable hβ' k)
        (reductTower_hasParam hβ' k) (rep.dom_sub e' v he')
      exact ⟨e, (hDec' e v).mpr ⟨e', he, he'⟩⟩
    dom_d1 := (rep.dom_d1.1.pullback_reductDec hβ').congr fun es _ ↦ by
      simp only [hDec']
      constructor
      · rintro ⟨ys, hYs, v, hv⟩; exact ⟨v, ys 0, hYs 0, hv⟩
      · rintro ⟨v, e', hR, hv⟩
        exact ⟨![e'], fun i ↦ by match i with | 0 => exact hR, v, hv⟩
    eq_d1 := (rep.eq_d1.1.pullback_reductDec hβ').congr fun es _ ↦ by
      simp only [hDec']
      constructor
      · rintro ⟨ys, hYs, v₁, v₂, h1, h2, hEq⟩
        exact ⟨v₁, v₂, ⟨ys 0, hYs 0, h1⟩, ⟨ys 1, hYs 1, h2⟩, hEq⟩
      · rintro ⟨v₁, v₂, ⟨e₁, hR1, h1⟩, ⟨e₂, hR2, h2⟩, hEq⟩
        exact ⟨![e₁, e₂], fun i ↦ by match i with | 0 => exact hR1 | 1 => exact hR2,
          v₁, v₂, h1, h2, hEq⟩
    mem_d1 := (rep.mem_d1.1.pullback_reductDec hβ').congr fun es _ ↦ by
      simp only [hDec']
      constructor
      · rintro ⟨ys, hYs, v₁, v₂, h1, h2, hM⟩
        exact ⟨v₁, v₂, ⟨ys 0, hYs 0, h1⟩, ⟨ys 1, hYs 1, h2⟩, hM⟩
      · rintro ⟨v₁, v₂, ⟨e₁, hR1, h1⟩, ⟨e₂, hR2, h2⟩, hM⟩
        exact ⟨![e₁, e₂], fun i ↦ by match i with | 0 => exact hR1 | 1 => exact hR2,
          v₁, v₂, h1, h2, hM⟩
    val_d1 := by
      have hS1 : IsTowerS1 β' k 2 (fun xs ↦
          ∃ e' ∈ jensen ρk, ReductDec ρk Ak (xs 0) e' ∧
            (xs 1 ∈ jensen ρk ∧ rep.dec e' (xs 1))) :=
        (((isTowerS1_reductDec hβ' k).relabel (![0, 2] : Fin 2 → Fin 3)).and hβ'
          (rep.val_d1.1.relabel (![2, 1] : Fin 2 → Fin 3))).ex hβ'
      refine (isTowerD1_succ_of_s1 hβ' hS1).congr fun xs hxs ↦ ?_
      have hx1k : xs 1 ∈ jensen ρk :=
        jensen_subset_of_le (reductTower_le_succ hβ' k) (hxs 1)
      simp only [hDec']
      constructor
      · rintro ⟨e', _, hR, _, hD⟩; exact ⟨hxs 1, e', hR, hD⟩
      · rintro ⟨_, e', hR, hD⟩; exact ⟨e', hR.2.1, hR, hx1k, hD⟩ }

/-- Lift a `TowerRep` by `d` levels. -/
noncomputable def TowerRep.liftN {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}} :
    (d : ℕ) → TowerRep β' V → TowerRep β' V
  | 0, rep => rep
  | d + 1, rep => (rep.lift hβ').liftN hβ' d

@[simp] theorem towerRepBase_level {β' : Ordinal.{u}} (hβ' : 0 < β') :
    (towerRepBase hβ').level = 0 := rfl

@[simp] theorem towerRep_lift_level {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}}
    (rep : TowerRep β' V) :
    (rep.lift hβ').level = rep.level + 1 := rfl

@[simp] theorem towerRep_liftN_zero {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}}
    (rep : TowerRep β' V) :
    rep.liftN hβ' 0 = rep := rfl

@[simp] theorem towerRep_liftN_succ {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}}
    (d : ℕ) (rep : TowerRep β' V) :
    rep.liftN hβ' (d + 1) = (rep.lift hβ').liftN hβ' d := rfl

@[simp] theorem towerRep_liftN_level {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}} :
    ∀ (d : ℕ) (rep : TowerRep β' V), (rep.liftN hβ' d).level = rep.level + d
  | 0, _ => by simp
  | d + 1, rep => by
    rw [towerRep_liftN_succ, towerRep_liftN_level hβ' d (rep.lift hβ'), towerRep_lift_level]
    omega

theorem towerRepBase_dec_iff {β' : Ordinal.{u}} (hβ' : 0 < β') (e v : ZFSet.{u}) :
    (towerRepBase hβ').dec e v ↔ e ∈ jensen β' ∧ e = v := by
  dsimp only [TowerRep.dec, towerRepBase]
  simp only [mem_sep, pair_mem_prod]
  constructor
  · rintro ⟨_, x, hx, hEq⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.mp hEq
    exact ⟨hx, rfl⟩
  · rintro ⟨he, rfl⟩
    exact ⟨⟨he, he⟩, e, he, rfl⟩

theorem towerRep_lift_dec_iff {β' : Ordinal.{u}} (hβ' : 0 < β') {V : ZFSet.{u}}
    (rep : TowerRep β' V) (e v : ZFSet.{u}) :
    (rep.lift hβ').dec e v ↔
      ∃ e', ReductDec (reductTower β' rep.level).1 (reductTower β' rep.level).2 e e' ∧
        rep.dec e' v := by
  dsimp only [TowerRep.dec, TowerRep.lift]
  simp only [mem_sep, pair_mem_prod]
  constructor
  · rintro ⟨_, e₀, v₀, hEq, h⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.mp hEq
    exact h
  · rintro ⟨e', hR, hD⟩
    exact ⟨⟨hR.1, rep.ran_sub _ _ hD⟩, e, v, rfl, e', hR, hD⟩

end ZFSet
