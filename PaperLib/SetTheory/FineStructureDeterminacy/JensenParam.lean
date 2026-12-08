module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenHull

/-!
# Standard Fine-Structural Parameters `p_n(J_α)`

This module proves Pillar C6, Part 2: for every ordinal `α > 0` and level `n ≥ 1`, there exists
a `List.Lex (· < ·)`-minimal strictly decreasing list `p` of ordinals `< ω * α` whose
$\Sigma_n$-Skolem hull over `sigmaProjectum n (jensen α) ∪ p` covers all of `jensen α`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Order

universe u

namespace ZFSet

open PaperLib.SetTheory.FineStructureDeterminacy

private lemma relMap_mem_coe_iff {C : ZFClass.{u}} (x y : C) :
    Structure.RelMap (L := Language.set) memSymb ![x, y] ↔ x.1 ∈ y.1 := Iff.rfl

/-- Pull back a strictly decreasing list `q` of ordinals `< ω * β` through an `∈`- and
`IsOrdinal`-preserving embedding `π : jensen β → jensen β` with preimages `qPre`, yielding a
strictly decreasing list `qBar` of the same length with `qBar ≤ q` pointwise. -/
private lemma pullback_ord_list_le {β : Ordinal.{u}} {π : ZFSet.{u} → ZFSet.{u}}
    (hord : ∀ x ∈ jensen β, x.IsOrdinal ↔ (π x).IsOrdinal)
    (hmem : ∀ x₁ ∈ jensen β, ∀ x₂ ∈ jensen β, x₁ ∈ x₂ ↔ π x₁ ∈ π x₂)
    {q : List Ordinal.{u}} (hqPair : q.Pairwise (· > ·))
    (qPre : Fin q.length → ZFSet.{u})
    (hqPreB : ∀ j, qPre j ∈ jensen β)
    (hqPreEq : ∀ j, π (qPre j) = (q.get j).toZFSet) :
    ∃ (qBar : List Ordinal.{u}) (hlen : qBar.length = q.length),
      qBar.Pairwise (· > ·) ∧ (∀ o ∈ qBar, o < Ordinal.omega0 * β) ∧
      (∀ j : Fin q.length, qPre j = (qBar.get ⟨j.1, hlen.symm ▸ j.2⟩).toZFSet) ∧
      (∀ j : Fin qBar.length, qBar.get j ≤ q.get ⟨j.1, hlen ▸ j.2⟩) := by
  let qBarFn : Fin q.length → Ordinal.{u} := fun j ↦ (qPre j).rank
  have hqBarFn : ∀ j : Fin q.length, qPre j = (qBarFn j).toZFSet := fun j ↦
    ((hord (qPre j) (hqPreB j)).mpr (hqPreEq j ▸ isOrdinal_toZFSet (q.get j))).toZFSet_rank_eq.symm
  let qBar : List Ordinal.{u} := List.ofFn qBarFn
  have hlen : qBar.length = q.length := List.length_ofFn
  have hget : ∀ j : Fin q.length, qBar.get ⟨j.1, hlen.symm ▸ j.2⟩ = qBarFn j :=
    fun j ↦ by simp [qBar]
  have hget' : ∀ i : Fin qBar.length, qBar.get i = qBarFn ⟨i.1, hlen ▸ i.2⟩ :=
    fun i ↦ by simp [qBar]
  refine ⟨qBar, hlen, ?_, ?_, ?_, ?_⟩
  · refine List.pairwise_iff_get.mpr fun i j hij ↦ ?_
    have hi : i.1 < q.length := hlen ▸ i.2
    have hj : j.1 < q.length := hlen ▸ j.2
    have hqgt : q.get ⟨j.1, hj⟩ < q.get ⟨i.1, hi⟩ := List.pairwise_iff_get.mp hqPair _ _ hij
    have hm : (q.get ⟨j.1, hj⟩).toZFSet ∈ (q.get ⟨i.1, hi⟩).toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr hqgt
    rw [← hqPreEq ⟨j.1, hj⟩, ← hqPreEq ⟨i.1, hi⟩,
      ← hmem _ (hqPreB _) _ (hqPreB _), hqBarFn, hqBarFn,
      Ordinal.toZFSet_mem_toZFSet_iff] at hm
    rw [hget' i, hget' j]
    exact hm
  · intro o ho
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ho
    exact toZFSet_mem_jensen_iff.mp (hqBarFn j ▸ hqPreB j)
  · intro j; rw [hget j]; exact hqBarFn j
  · intro j
    have hj : j.1 < q.length := hlen ▸ j.2
    rw [hget' j]
    exact ord_le_of_mem_preserving (fun x hx hxo ↦ (hord x hx).mp hxo)
      (fun x hx y hy hxy ↦ (hmem x hx y hy).mp hxy)
      (toZFSet_mem_jensen_iff.mp (by rw [← hqBarFn ⟨j.1, hj⟩]; exact hqPreB ⟨j.1, hj⟩))
      (by rw [← hqBarFn ⟨j.1, hj⟩]; exact hqPreEq ⟨j.1, hj⟩)

/-! ### 1. Branch A: Failure of `HasLevyCollection α n` -/

private lemma exists_hullParam_of_not_hasLevyCollection {α : Ordinal.{u}} {n : ℕ}
    (hα : 0 < α) (hn : 1 ≤ n) (hnotColl : ¬ HasLevyCollection α n)
    (hρlt : sigmaProjectum n (jensen α) < Ordinal.omega0 * α) :
    ∃ p : List Ordinal.{u},
      p.Pairwise (· > ·) ∧ (∀ o ∈ p, o < Ordinal.omega0 * α) ∧
      ∀ y ∈ jensen α, InJensenSigmaHull α n (sigmaProjectum n (jensen α)) p y := by
  let ρ : Ordinal.{u} := sigmaProjectum n (jensen α)
  let GoodA : List Ordinal.{u} → Prop := fun q ↦
    q.Pairwise (· > ·) ∧ (∀ o ∈ q, o < Ordinal.omega0 * α) ∧
    ∃ A : ZFSet.{u}, A ⊆ ρ.toZFSet ∧ A ∉ jensen α ∧
      ∃ (r : ℕ) (φ : Language.set.BoundedFormula Empty ((r + q.length) + 1))
        (ξ : Fin r → Ordinal.{u})
        (hξM : ∀ i, (ξ i).toZFSet ∈ jensen α)
        (hqM : ∀ j : Fin q.length, (q.get j).toZFSet ∈ jensen α),
        (∀ i, ξ i < ρ) ∧
        ∀ z : (jensen α : ZFClass.{u}), z.1 ∈ A ↔
          φ.Realize Empty.elim
            (Fin.cons z (@Fin.addCases r q.length (fun _ ↦ (jensen α : ZFClass.{u}))
              (fun i ↦ ⟨(ξ i).toZFSet, hξM i⟩)
              (fun j ↦ ⟨(q.get j).toZFSet, hqM j⟩)))
  have hExGoodA : ∃ q : {l : List Ordinal.{u} // l.Pairwise (· > ·)}, GoodA q.1 := by
    obtain ⟨A, hAρ, ⟨_, m, ps, φ₀, hφ₀S, hAdef⟩, hAnot⟩ := exists_projectum_witness hρlt
    obtain ⟨q₀, r₀, ψ₀, ξ₀, hξ₀M, hq₀M, hq₀Pair, hq₀Lt, hξ₀lt, _, hψ₀R⟩ :=
      replace_params_by_ord_list (ρ := ρ) hα hn ps φ₀ hφ₀S
    exact ⟨⟨q₀, hq₀Pair⟩, hq₀Pair, hq₀Lt, A, hAρ, hAnot, r₀, ψ₀, ξ₀, hξ₀M, hq₀M, hξ₀lt,
      fun z ↦ (hAdef z).trans (hψ₀R z)⟩
  let qMinSub := WellFounded.min wf_lex_pairwise_gt {q | GoodA q.1} hExGoodA
  have hqGood : GoodA qMinSub.1 := WellFounded.min_mem wf_lex_pairwise_gt {q | GoodA q.1} hExGoodA
  have hqMin : ∀ q' : List Ordinal.{u}, GoodA q' → ¬ List.Lex (· < ·) q' qMinSub.1 :=
    fun q' hq' hlex ↦ WellFounded.not_lt_min wf_lex_pairwise_gt {q | GoodA q.1} (x := ⟨q', hq'.1⟩)
      hq' hlex
  let q : List Ordinal.{u} := qMinSub.1
  obtain ⟨hqPair, hqLt, A, hAρ, hAnot, r, φ, ξ, hξM, hqM, hξlt, hAdef⟩ := hqGood
  let qSet : ZFSet.{u} := ⋃ j : Fin q.length, ({(q.get j).toZFSet} : ZFSet.{u})
  let S : ZFSet.{u} := ρ.toZFSet ∪ qSet
  have hρSub : ρ.toZFSet ⊆ jensen α := fun x hx ↦ by
    obtain ⟨η, hηρ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact toZFSet_mem_jensen_iff.mpr (lt_trans hηρ hρlt)
  have hqSetSub : qSet ⊆ jensen α := fun x hx ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    rw [mem_singleton.mp hj]; exact hqM j
  have hSU : S ⊆ jensen α := fun x hx ↦
    (mem_union.mp hx).elim (fun h ↦ hρSub h) (fun h ↦ hqSetSub h)
  let H : ZFSet.{u} := skolemHull (jensen α) (sOrder (Ordinal.omega0 * α)) S
  have hHU : H ⊆ jensen α := skolemHull_subset hSU
  have hwo : IsWellOrder (jensen α)
      (fun a b : jensen α ↦ pair a.1 b.1 ∈ sOrder (Ordinal.omega0 * α)) := by
    rw [← sStage_omega0_mul α]; exact isWellOrder_sOrder (Ordinal.omega0 * α)
  obtain ⟨β, π, hmap, _, hβα, hsurj, hinj, hmem, hfix, _, hπElem⟩ :=
    exists_jensen_iso_of_elementary_subset hα hHU (skolemHull_isElementary hSU hwo)
  have hTfix : ∀ t ∈ ρ.toZFSet, t ∈ jensen β ∧ π t = t :=
    (hfix ρ.toZFSet (isOrdinal_toZFSet ρ).isTransitive
      (fun _ ht ↦ subset_skolemHull _ _ _ (mem_union.mpr (Or.inl ht)))).1
  have hqPre : ∀ j : Fin q.length, ∃ x ∈ jensen β, π x = (q.get j).toZFSet := fun j ↦
    hsurj (q.get j).toZFSet (subset_skolemHull _ _ _ (mem_union.mpr (Or.inr
      (mem_iUnion.mpr ⟨j, mem_singleton.mpr rfl⟩))))
  choose qPre hqPreB hqPreEq using hqPre
  have hξB : ∀ i : Fin r, (ξ i).toZFSet ∈ jensen β := fun i ↦
    (hTfix (ξ i).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξlt i))).1
  have hξFix : ∀ i : Fin r, π (ξ i).toZFSet = (ξ i).toZFSet := fun i ↦
    (hTfix (ξ i).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξlt i))).2
  have hAB : A ⊆ jensen β := fun x hx ↦ (hTfix x (hAρ hx)).1
  have hADefB : ∀ z : (jensen β : ZFClass.{u}), z.1 ∈ A ↔
      φ.Realize Empty.elim
        (Fin.cons z (@Fin.addCases r q.length (fun _ ↦ (jensen β : ZFClass.{u}))
          (fun i ↦ ⟨(ξ i).toZFSet, hξB i⟩) (fun j ↦ ⟨qPre j, hqPreB j⟩))) := by
    intro z
    let xsB : Fin ((r + q.length) + 1) → (jensen β : ZFClass.{u}) :=
      Fin.cons z (@Fin.addCases r q.length (fun _ ↦ (jensen β : ZFClass.{u}))
        (fun i ↦ ⟨(ξ i).toZFSet, hξB i⟩) (fun j ↦ ⟨qPre j, hqPreB j⟩))
    change z.1 ∈ A ↔ φ.Realize Empty.elim xsB
    rw [hπElem φ xsB]
    have hArg : (fun i : Fin ((r + q.length) + 1) ↦
        (⟨π (xsB i).1, hHU (hmap _ (xsB i).2)⟩ : (jensen α : ZFClass.{u}))) =
        Fin.cons ⟨π z.1, hHU (hmap z.1 z.2)⟩
          (@Fin.addCases r q.length (fun _ ↦ (jensen α : ZFClass.{u}))
            (fun i ↦ ⟨(ξ i).toZFSet, hξM i⟩) (fun j ↦ ⟨(q.get j).toZFSet, hqM j⟩)) := by
      funext idx
      cases idx using Fin.cases with
      | zero => rfl
      | succ idx1 =>
        refine Fin.addCases (m := r) (n := q.length) (fun i ↦ ?_) (fun j ↦ ?_) idx1
        · apply Subtype.ext; simp [xsB, hξFix i]
        · apply Subtype.ext; simp [xsB, hqPreEq j]
    rw [hArg, ← hAdef ⟨π z.1, hHU (hmap z.1 z.2)⟩]
    change z.1 ∈ A ↔ π z.1 ∈ A
    constructor
    · intro hzA; rw [(hTfix z.1 (hAρ hzA)).2]; exact hzA
    · intro hπzA
      obtain ⟨hMemB, hFix⟩ := hTfix (π z.1) (hAρ hπzA)
      have hzEq : z.1 = π z.1 := hinj z.1 z.2 (π z.1) hMemB hFix.symm
      rw [hzEq]; exact hπzA
  have hAβ1 : A ∈ jensen (β + 1) := mem_jensen_add_one_of_realize hAB _ φ hADefB
  have hβαEq : β = α := by
    by_contra hne
    exact hAnot (jensen_subset_of_le (Order.succ_le_of_lt (lt_of_le_of_ne hβα hne)) hAβ1)
  subst hβαEq
  have hπOrd : ∀ x ∈ jensen β, x.IsOrdinal ↔ (π x).IsOrdinal := by
    intro x hx
    obtain ⟨φO, _, hφOR⟩ := isD0_isOrdinal.{u}.exists_boundedFormula_jensen
    have hE := hπElem φO ![⟨x, hx⟩]
    rw [hφOR β ![⟨x, hx⟩], hφOR β] at hE
    simpa using hE
  obtain ⟨qBar, hqBarLen, hqBarPair, hqBarLt, hqBarPre, hqBarLe⟩ :=
    pullback_ord_list_le hπOrd hmem hqPair qPre hqPreB hqPreEq
  have hqBarM : ∀ j : Fin qBar.length, (qBar.get j).toZFSet ∈ jensen β :=
    fun j ↦ toZFSet_mem_jensen_iff.mpr (hqBarLt _ (List.get_mem qBar j))
  have hqBarGood : GoodA qBar := by
    refine ⟨hqBarPair, hqBarLt, A, hAρ, hAnot, r,
      mapVars (Fin.cons 0 (Fin.addCases (m := r) (n := q.length)
        (fun i : Fin r ↦ (Fin.castAdd qBar.length i).succ)
        (fun j : Fin q.length ↦ (Fin.natAdd r ⟨j.1, hqBarLen.symm ▸ j.2⟩).succ))) φ,
      ξ, hξM, hqBarM, hξlt, fun z ↦ ?_⟩
    rw [hADefB z, mapVars_realize]
    refine iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun idx ↦ ?_))
    cases idx using Fin.cases with
    | zero => simp
    | succ idx1 =>
      refine Fin.addCases (m := r) (n := q.length) (fun i ↦ ?_) (fun j ↦ ?_) idx1
      · apply Subtype.ext; simp
      · apply Subtype.ext
        simp only [Function.comp_apply, Fin.cons_succ, Fin.addCases_right]
        exact hqBarPre j
  have hqBarEq : qBar = q := by
    by_contra hne
    exact hqMin qBar hqBarGood (list_lex_of_pointwise_le hqBarLen hqBarLe hne)
  have hSfix : ∀ s ∈ S, π s = s := by
    intro s hs
    rcases mem_union.mp hs with hsρ | hsq
    · exact (hTfix s hsρ).2
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hsq
      rw [mem_singleton.mp hj]
      have hqj : qBar.get ⟨j.1, hqBarLen.symm ▸ j.2⟩ = q.get j := by cases hqBarEq; rfl
      calc π (q.get j).toZFSet
          = π (qBar.get ⟨j.1, hqBarLen.symm ▸ j.2⟩).toZFSet := by rw [hqj]
        _ = π (qPre j) := by rw [← hqBarPre j]
        _ = (q.get j).toZFSet := hqPreEq j
  have hHfix : ∀ y ∈ H, π y = y := by
    intro y hyH
    obtain ⟨x, hxB, hxEq⟩ := hsurj y hyH
    obtain ⟨hyJ, k, ps, φy, hpsS, huniq⟩ := unique_fo_def_of_mem_skolemHull hα hSU y hyH
    have hφy : φy.Realize Empty.elim (Fin.cons ⟨y, hyJ⟩ ps) := (huniq ⟨y, hyJ⟩).mp rfl
    have hφx : φy.Realize Empty.elim (Fin.cons ⟨x, hxB⟩ ps) := by
      let xsX : Fin (k + 1) → (jensen β : ZFClass.{u}) := Fin.cons ⟨x, hxB⟩ ps
      change φy.Realize Empty.elim xsX
      rw [hπElem φy xsX]
      have hArg : (fun i : Fin (k + 1) ↦
          (⟨π (xsX i).1, hHU (hmap _ (xsX i).2)⟩ : (jensen β : ZFClass.{u}))) =
          Fin.cons ⟨y, hyJ⟩ ps := by
        funext i
        cases i using Fin.cases with
        | zero => exact Subtype.ext hxEq
        | succ j => exact Subtype.ext (hSfix (ps j).1 (hpsS j))
      rwa [hArg]
    have hxy : x = y := congrArg Subtype.val ((huniq ⟨x, hxB⟩).mpr hφx)
    exact (congrArg π hxy.symm).trans hxEq
  have hAllH : ∀ x ∈ jensen β, x ∈ H := fun x hx ↦ by
    have hπxH : π x ∈ H := hmap x hx
    have hEq : π x = x := hinj (π x) (hHU hπxH) x hx (hHfix (π x) hπxH)
    exact hEq ▸ hπxH
  obtain ⟨rC, params, htrans⟩ :=
    exists_isLevySigma_equiv_of_not_hasLevyCollection hα hn hnotColl
  have hParOrd : ∀ j : Fin rC, ∃ (l : List Ordinal.{u}),
      (∀ o ∈ l, o < Ordinal.omega0 * β) ∧
      ∀ (p : List Ordinal.{u}) (hpM : ∀ idx : Fin p.length, (p.get idx).toZFSet ∈ jensen β),
        (∀ o ∈ l, o ∈ p) → InJensenSigmaHull β n ρ p (params j).1 := by
    intro j
    obtain ⟨_, rj, φj, ξj, hξjM, _, hξjlt, hφjS, huniqj⟩ :=
      inJensenSigmaHull_iff.mp (mem_inJensenSigmaHull_full hα (params j).2)
    refine ⟨List.ofFn ξj, fun o ho ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ho; exact hξjlt i, fun p hpM hsub ↦ ?_⟩
    have hfind : ∀ i : Fin rj, ∃ idx : Fin p.length, p.get idx = ξj i := fun i ↦
      List.mem_iff_get.mp (hsub _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    choose idx hidx using hfind
    let fMap : Fin ((rj + 0) + 1) → Fin ((0 + p.length) + 1) :=
      Fin.cons 0 (Fin.addCases (m := rj) (n := 0)
        (fun i : Fin rj ↦ (Fin.natAdd 0 (idx i)).succ) Fin.elim0)
    refine inJensenSigmaHull_iff.mpr ⟨(params j).2, 0, mapVars fMap φj, Fin.elim0,
      fun i ↦ i.elim0, hpM, fun i ↦ i.elim0, (isLevySigma_mapVars hφjS fMap).mono hn, fun z ↦ ?_⟩
    rw [huniqj z, mapVars_realize]
    refine iff_of_eq (congrArg (φj.Realize Empty.elim) (funext fun i ↦ ?_))
    cases i using Fin.cases with
    | zero => simp only [Function.comp_apply, fMap, Fin.cons_zero]
    | succ k =>
      refine Fin.addCases (m := rj) (n := 0) (fun a ↦ ?_) (fun e ↦ e.elim0) k
      apply Subtype.ext
      simp only [Function.comp_apply, fMap, Fin.cons_succ]
      rw [Fin.addCases_left (m := rj) (n := 0), Fin.addCases_left (m := rj) (n := 0),
        Fin.cons_succ, Fin.addCases_right (m := 0) (n := p.length)]
      exact congrArg Ordinal.toZFSet (hidx a).symm
  choose lPar hlParLt hlParH using hParOrd
  let allExtra : List Ordinal.{u} := (List.ofFn lPar).flatten
  obtain ⟨p, hpPair, hpMem⟩ := exists_mergeOrdDec allExtra hqPair
  have hpLt : ∀ o ∈ p, o < Ordinal.omega0 * β := by
    intro o ho
    rcases (hpMem o).mp ho with h1 | h2
    · rw [List.mem_flatten] at h1
      obtain ⟨l, hl, hol⟩ := h1
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      exact hlParLt j o hol
    · exact hqLt o h2
  have hpM : ∀ j : Fin p.length, (p.get j).toZFSet ∈ jensen β :=
    fun j ↦ toZFSet_mem_jensen_iff.mpr (hpLt _ (List.get_mem p j))
  have hSInHull : ∀ s ∈ S, InJensenSigmaHull β n ρ p s := by
    intro s hs
    rcases mem_union.mp hs with hsρ | hsq
    · obtain ⟨η, hηρ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hsρ
      exact inJensenSigmaHull_of_ord_lt hpM hηρ (hρSub hsρ)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hsq
      rw [mem_singleton.mp hj]
      have hmemP : q.get j ∈ p := (hpMem _).mpr (Or.inr (List.get_mem q j))
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmemP
      exact hidx ▸ inJensenSigmaHull_of_mem_list hpM idx
  have hParInHull : ∀ j : Fin rC, InJensenSigmaHull β n ρ p (params j).1 := fun j ↦
    hlParH j p hpM fun o ho ↦
      (hpMem o).mpr (Or.inl (List.mem_flatten.mpr ⟨lPar j, List.mem_ofFn.mpr ⟨j, rfl⟩, ho⟩))
  refine ⟨p, hpPair, hpLt, fun y hy ↦ ?_⟩
  obtain ⟨hyJ, k, ps, φy, hpsS, huniqy⟩ := unique_fo_def_of_mem_skolemHull hα hSU y (hAllH y hy)
  obtain ⟨ψy, hψyS, hψyR⟩ := htrans (k + 1) φy
  let fRe : Fin ((k + 1) + rC) → Fin ((k + rC) + 1) :=
    Fin.addCases (m := k + 1) (n := rC)
      (Fin.cons 0 (fun i : Fin k ↦ (Fin.castAdd rC i).succ))
      (fun j : Fin rC ↦ (Fin.natAdd k j).succ)
  let allP : Fin (k + rC) → (jensen β : ZFClass.{u}) := Fin.addCases ps params
  have hallP : ∀ i : Fin (k + rC), InJensenSigmaHull β n ρ p (allP i).1 := fun i ↦
    Fin.addCases (m := k) (n := rC) (motive := fun i ↦ InJensenSigmaHull β n ρ p (allP i).1)
      (fun a ↦ by simpa [allP] using hSInHull (ps a).1 (hpsS a))
      (fun b ↦ by simpa [allP] using hParInHull b) i
  refine inJensenSigmaHull_of_unique_def hn hpM allP hallP (isLevySigma_mapVars hψyS fRe) hyJ
    fun z ↦ ?_
  rw [huniqy z, hψyR (Fin.cons z ps), mapVars_realize]
  refine iff_of_eq (congrArg (ψy.Realize Empty.elim) (funext fun idx ↦ ?_))
  refine Fin.addCases (m := k + 1) (n := rC) (fun i ↦ ?_) (fun j ↦ ?_) idx
  · cases i using Fin.cases with
    | zero => simp only [Function.comp_apply, fRe, Fin.addCases_left, Fin.cons_zero]
    | succ a => simp only [Function.comp_apply, fRe, Fin.addCases_left, Fin.cons_succ, allP]
  · simp only [Function.comp_apply, fRe, Fin.addCases_right, Fin.cons_succ, allP]

/-! ### 2. Branch B: Satisfaction of `HasLevyCollection α (k + 1)` -/

private lemma exists_hullParam_of_hasLevyCollection {α : Ordinal.{u}} {k : ℕ}
    (hα : 0 < α) (hColl : HasLevyCollection α (k + 1))
    (hρlt : sigmaProjectum (k + 1) (jensen α) < Ordinal.omega0 * α) :
    ∃ q : List Ordinal.{u},
      q.Pairwise (· > ·) ∧ (∀ o ∈ q, o < Ordinal.omega0 * α) ∧
      ∀ y ∈ jensen α, InJensenSigmaHull α (k + 1) (sigmaProjectum (k + 1) (jensen α)) q y := by
  classical
  let ρ : Ordinal.{u} := sigmaProjectum (k + 1) (jensen α)
  let GoodB : List Ordinal.{u} → Prop := fun q ↦
    q.Pairwise (· > ·) ∧ (∀ o ∈ q, o < Ordinal.omega0 * α) ∧
    ∃ A : ZFSet.{u}, A ⊆ ρ.toZFSet ∧ A ∉ jensen α ∧
      ∃ (r : ℕ) (θ : Language.set.BoundedFormula Empty (((r + q.length) + 1) + 1))
        (ξ : Fin r → Ordinal.{u})
        (hξM : ∀ i, (ξ i).toZFSet ∈ jensen α)
        (hqM : ∀ j : Fin q.length, (q.get j).toZFSet ∈ jensen α),
        (∀ i, ξ i < ρ) ∧ IsLevyPi k θ ∧
        ∀ z : (jensen α : ZFClass.{u}), z.1 ∈ A ↔
          θ.ex.Realize Empty.elim
            (Fin.cons z (@Fin.addCases r q.length (fun _ ↦ (jensen α : ZFClass.{u}))
              (fun i ↦ ⟨(ξ i).toZFSet, hξM i⟩)
              (fun j ↦ ⟨(q.get j).toZFSet, hqM j⟩)))
  have hExGoodB : ∃ q : {l : List Ordinal.{u} // l.Pairwise (· > ·)}, GoodB q.1 := by
    obtain ⟨A, hAρ, ⟨_, m, ps, φ₀, hφ₀S, hAdef⟩, hAnot⟩ := exists_projectum_witness hρlt
    obtain ⟨q₀, r₀, ψ₀, ξ₀, hξ₀M, hq₀M, hq₀Pair, hq₀Lt, hξ₀lt, hψ₀S, hψ₀R⟩ :=
      replace_params_by_ord_list (ρ := ρ) hα (Nat.succ_le_succ (Nat.zero_le k)) ps φ₀ hφ₀S
    obtain ⟨θ₀, hθ₀Pi, hθ₀R⟩ := exists_isLevyPi_ex_of_hasLevyCollection hα hColl hψ₀S
    refine ⟨⟨q₀, hq₀Pair⟩, hq₀Pair, hq₀Lt, A, hAρ, hAnot, r₀, θ₀, ξ₀, hξ₀M, hq₀M, hξ₀lt, hθ₀Pi,
      fun z ↦ (hAdef z).trans ((hψ₀R z).trans ?_)⟩
    rw [BoundedFormula.realize_ex]
    exact hθ₀R _
  let qMinSub := WellFounded.min wf_lex_pairwise_gt {q | GoodB q.1} hExGoodB
  have hqGood : GoodB qMinSub.1 := WellFounded.min_mem wf_lex_pairwise_gt {q | GoodB q.1} hExGoodB
  have hqMin : ∀ q' : List Ordinal.{u}, GoodB q' → ¬ List.Lex (· < ·) q' qMinSub.1 :=
    fun q' hq' hlex ↦ WellFounded.not_lt_min wf_lex_pairwise_gt {q | GoodB q.1} (x := ⟨q', hq'.1⟩)
      hq' hlex
  let q : List Ordinal.{u} := qMinSub.1
  obtain ⟨hqPair, hqLt, A, hAρ, hAnot, r, θ, ξ, hξM, hqM, hξlt, hθPi, hAdef⟩ := hqGood
  let H : ZFSet.{u} := (jensen α).sep (InJensenSigmaHull α (k + 1) ρ q)
  have hHU : H ⊆ jensen α := fun _ hx ↦ (mem_sep.mp hx).1
  obtain ⟨hHDelta0, hHPiEx, hHExEx⟩ := inJensenSigmaHull_elem_pres (ρ := ρ) hα hColl hqM
  let HType : Type (u + 1) := ↥(H : ZFClass.{u})
  let relH : HType → HType → Prop := Subrel (· ∈ ·) (· ∈ H)
  have hwf : WellFounded relH :=
    wellFounded_of_rel_imp_mem (f := fun x : HType ↦ x.1) fun _ _ h ↦ h
  have hsmall : Small.{u} HType := ZFSet.small_coe H
  have hext : Relation.IsExtensional relH := by
    refine Relation.isExtensional_iff.mpr fun a b hab ↦ ?_
    by_contra hne
    have hneq : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
    have hex : ∃ z : (jensen α : ZFClass.{u}),
        (z.1 ∈ a.1 ∧ z.1 ∉ b.1) ∨ (z.1 ∈ b.1 ∧ z.1 ∉ a.1) := by
      by_contra hall
      push Not at hall
      apply hneq; ext z
      exact ⟨fun hza ↦ (hall ⟨z, (isTransitive_jensen α).mem_trans hza (hHU a.2)⟩).1 hza,
        fun hzb ↦ (hall ⟨z, (isTransitive_jensen α).mem_trans hzb (hHU b.2)⟩).2 hzb⟩
    let memZA : Language.set.BoundedFormula Empty 3 :=
      (Term.var (Sum.inr 2)).bdMem (Term.var (Sum.inr 0))
    let memZB : Language.set.BoundedFormula Empty 3 :=
      (Term.var (Sum.inr 2)).bdMem (Term.var (Sum.inr 1))
    let φDiff : Language.set.BoundedFormula Empty 3 :=
      (memZA ⊓ memZB.not) ⊔ (memZB ⊓ memZA.not)
    have hφDiffS : IsLevySigma (k + 1) φDiff :=
      (((BoundedFormula.IsDelta0.mem _ _).inf (BoundedFormula.IsDelta0.mem _ _).not).sup
        ((BoundedFormula.IsDelta0.mem _ _).inf (BoundedFormula.IsDelta0.mem _ _).not)).isLevySigma
          (k + 1)
    obtain ⟨z₀, hz₀⟩ := hex
    have hSnoc : ∀ z : (jensen α : ZFClass.{u}),
        φDiff.Realize Empty.elim
          (Fin.snoc (fun i : Fin 2 ↦
            (⟨(![a, b] i).1, hHU (![a, b] i).2⟩ : (jensen α : ZFClass.{u})))
            z) ↔ (z.1 ∈ a.1 ∧ z.1 ∉ b.1) ∨ (z.1 ∈ b.1 ∧ z.1 ∉ a.1) := fun z ↦ by
      simp only [φDiff, memZA, memZB, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, Term.realize_bdMem, Term.realize_var, Sum.elim_inr,
        relMap_mem_coe_iff]
      rfl
    obtain ⟨w, hw⟩ := inJensenSigmaHull_tarskiVaught_sigma (ρ := ρ) hα hColl hqM
      φDiff hφDiffS ![a, b] ⟨z₀, (hSnoc z₀).mpr hz₀⟩
    rcases (hSnoc ⟨w.1, hHU w.2⟩).mp hw with ⟨hwa, hwb⟩ | ⟨hwb, hwa⟩
    · exact hwb ((hab w).mp hwa)
    · exact hwa ((hab w).mpr hwb)
  let M : ZFSet.{u} := @mostowskiCollapseSet.{u, u + 1} HType relH hwf hsmall
  have hMtr : M.IsTransitive := @isTransitive_mostowskiCollapseSet HType relH hwf hsmall
  let iso := @mostowskiCollapseSetLanguageEquiv.{u, u + 1} HType relH hwf hsmall hext
  let π : ZFSet.{u} → ZFSet.{u} := fun z ↦ if hz : z ∈ M then (iso.symm ⟨z, hz⟩).1 else ∅
  have hπH : ∀ x ∈ M, π x ∈ H := fun x hx ↦ by
    simp only [π, hx, ↓reduceDIte]; exact (iso.symm ⟨x, hx⟩).2
  have hπIso : ∀ {m : ℕ} (φ : Language.set.BoundedFormula Empty m) (xs : Fin m → (M : ZFClass.{u})),
      φ.Realize Empty.elim xs ↔ φ.Realize (M := HType) Empty.elim (iso.symm ∘ xs) := by
    intro m φ xs
    have h1 := (FirstOrder.Language.StrongHomClass.realize_boundedFormula iso.symm φ
      (v := Empty.elim) (xs := xs)).symm
    have h2 : (iso.symm ∘ (Empty.elim : Empty → (M : ZFClass.{u}))) = Empty.elim :=
      funext fun e ↦ e.elim
    rwa [h2] at h1
  have hπVal : ∀ {m : ℕ} (xs : Fin m → (M : ZFClass.{u})),
      (fun i ↦ (⟨(iso.symm (xs i)).1, hHU (iso.symm (xs i)).2⟩ : (jensen α : ZFClass.{u}))) =
      (fun i ↦ (⟨π (xs i).1, hHU (hπH _ (xs i).2)⟩ : (jensen α : ZFClass.{u}))) := fun xs ↦ by
    funext i; apply Subtype.ext; simp [π]
  have hπDelta0 : ∀ {m : ℕ} (φ : Language.set.BoundedFormula Empty m)
      (xs : Fin m → (M : ZFClass.{u})), φ.IsDelta0 →
      (φ.Realize Empty.elim xs ↔
        φ.Realize Empty.elim
          (fun i ↦ (⟨π (xs i).1, hHU (hπH _ (xs i).2)⟩ : (jensen α : ZFClass.{u})))) := by
    intro m φ xs hD0
    rw [hπIso φ xs, hHDelta0 φ hD0 (iso.symm ∘ xs)]
    dsimp only [Function.comp_apply]
    rw [hπVal xs]
  have hπPiEx : ∀ {m : ℕ} (ψ : Language.set.BoundedFormula Empty (m + 1))
      (xs : Fin m → (M : ZFClass.{u})), IsLevyPi k ψ →
      (ψ.ex.Realize Empty.elim xs ↔
        ψ.ex.Realize Empty.elim
          (fun i ↦ (⟨π (xs i).1, hHU (hπH _ (xs i).2)⟩ : (jensen α : ZFClass.{u})))) := by
    intro m ψ xs hPi
    rw [hπIso ψ.ex xs, hHPiEx ψ hPi (iso.symm ∘ xs)]
    dsimp only [Function.comp_apply]
    rw [hπVal xs]
  have hπExEx : ∀ {m : ℕ} (ψ : Language.set.BoundedFormula Empty (m + 2))
      (xs : Fin m → (M : ZFClass.{u})), ψ.IsDelta0 →
      (ψ.ex.ex.Realize Empty.elim xs ↔
        ψ.ex.ex.Realize Empty.elim
          (fun i ↦ (⟨π (xs i).1, hHU (hπH _ (xs i).2)⟩ : (jensen α : ZFClass.{u})))) := by
    intro m ψ xs hD0
    rw [hπIso ψ.ex.ex xs, hHExEx ψ hD0 (iso.symm ∘ xs)]
    dsimp only [Function.comp_apply]
    rw [hπVal xs]
  obtain ⟨β, ⟨hβα, hMeq⟩, _⟩ := jensen_condensation_of_strictSigma1 hα hMtr
    (fun x hx ↦ hHU (hπH x hx)) (fun m φ xs hkind ↦ by
      rcases hkind with hD0 | ⟨ψ, hD0, rfl⟩ | ⟨ψ, hD0, rfl⟩
      · exact hπDelta0 φ xs hD0
      · exact hπPiEx ψ xs (hD0.isLevyPi k)
      · exact hπExEx ψ xs hD0)
  have hMeqR : ∀ {m : ℕ} (φ : Language.set.BoundedFormula Empty m)
      (xs : Fin m → (jensen β : ZFClass.{u})),
      φ.Realize Empty.elim xs ↔
        φ.Realize Empty.elim (fun i ↦ (⟨(xs i).1, hMeq.symm ▸ (xs i).2⟩ : (M : ZFClass.{u}))) := by
    intro m φ xs
    revert hMeq
    generalize M = M'
    rintro rfl
    rfl
  have hmap : ∀ x ∈ jensen β, π x ∈ H := fun x hx ↦ hπH x (hMeq.symm ▸ hx)
  have hinj : ∀ x₁ ∈ jensen β, ∀ x₂ ∈ jensen β, π x₁ = π x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hx₁M : x₁ ∈ M := hMeq.symm ▸ hx₁
    have hx₂M : x₂ ∈ M := hMeq.symm ▸ hx₂
    simp only [π, hx₁M, hx₂M, ↓reduceDIte] at hEq
    exact congrArg Subtype.val (iso.symm.injective (Subtype.ext hEq))
  have hsurj : ∀ y ∈ H, ∃ x ∈ jensen β, π x = y := by
    intro y hyH
    let c : ZFSet.{u} := (iso ⟨y, hyH⟩).1
    have hcM : c ∈ M := (iso ⟨y, hyH⟩).2
    refine ⟨c, hMeq ▸ hcM, ?_⟩
    simp only [π, hcM, ↓reduceDIte, c]
    exact congrArg Subtype.val (iso.symm_apply_apply ⟨y, hyH⟩)
  have hmem : ∀ x₁ ∈ jensen β, ∀ x₂ ∈ jensen β, x₁ ∈ x₂ ↔ π x₁ ∈ π x₂ := by
    intro x₁ hx₁ x₂ hx₂
    let φM : Language.set.BoundedFormula Empty 2 :=
      (Term.var (Sum.inr 0)).bdMem (Term.var (Sum.inr 1))
    have hE := hπDelta0 φM ![⟨x₁, hMeq.symm ▸ hx₁⟩, ⟨x₂, hMeq.symm ▸ hx₂⟩]
      (BoundedFormula.IsDelta0.mem _ _)
    simpa [φM, Term.realize_bdMem, relMap_mem_coe_iff] using hE
  have hρSubH : ρ.toZFSet ⊆ H := fun x hx ↦ by
    obtain ⟨η, hηρ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    have hηM : η.toZFSet ∈ jensen α := toZFSet_mem_jensen_iff.mpr (lt_trans hηρ hρlt)
    exact mem_sep.mpr ⟨hηM, inJensenSigmaHull_of_ord_lt hqM hηρ hηM⟩
  have hTfix : ∀ t ∈ ρ.toZFSet, t ∈ jensen β ∧ π t = t := by
    intro t
    refine WellFounded.induction (wellFounded_of_rel_imp_mem (f := id) fun _ _ h ↦ h) t
      (C := fun t ↦ t ∈ ρ.toZFSet → t ∈ jensen β ∧ π t = t) fun t ih htρ ↦ ?_
    obtain ⟨x, hxB, hxEq⟩ := hsurj t (hρSubH htρ)
    have hxt : x = t := by
      ext z
      constructor
      · intro hzx
        have hzB : z ∈ jensen β := (isTransitive_jensen β).mem_trans hzx hxB
        have hπzt : π z ∈ t := hxEq ▸ (hmem z hzB x hxB).mp hzx
        have hπzρ : π z ∈ ρ.toZFSet := (isOrdinal_toZFSet ρ).isTransitive.mem_trans hπzt htρ
        obtain ⟨hMemB, hFix⟩ := ih (π z) hπzt hπzρ
        exact (hinj z hzB (π z) hMemB hFix.symm) ▸ hπzt
      · intro hzt
        have hzρ : z ∈ ρ.toZFSet := (isOrdinal_toZFSet ρ).isTransitive.mem_trans hzt htρ
        obtain ⟨hzB, hzFix⟩ := ih z hzt hzρ
        exact (hmem z hzB x hxB).mpr (by rw [hzFix, hxEq]; exact hzt)
    exact ⟨hxt ▸ hxB, hxt ▸ hxEq⟩
  have hqPre : ∀ j : Fin q.length, ∃ x ∈ jensen β, π x = (q.get j).toZFSet := fun j ↦
    hsurj (q.get j).toZFSet (mem_sep.mpr ⟨hqM j, inJensenSigmaHull_of_mem_list hqM j⟩)
  choose qPre hqPreB hqPreEq using hqPre
  have hξB : ∀ i : Fin r, (ξ i).toZFSet ∈ jensen β := fun i ↦
    (hTfix (ξ i).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξlt i))).1
  have hξFix : ∀ i : Fin r, π (ξ i).toZFSet = (ξ i).toZFSet := fun i ↦
    (hTfix (ξ i).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξlt i))).2
  have hAB : A ⊆ jensen β := fun x hx ↦ (hTfix x (hAρ hx)).1
  have hADefB : ∀ z : (jensen β : ZFClass.{u}), z.1 ∈ A ↔
      θ.ex.Realize Empty.elim
        (Fin.cons z (@Fin.addCases r q.length (fun _ ↦ (jensen β : ZFClass.{u}))
          (fun i ↦ ⟨(ξ i).toZFSet, hξB i⟩) (fun j ↦ ⟨qPre j, hqPreB j⟩))) := by
    intro z
    let xsJ : Fin ((r + q.length) + 1) → (jensen β : ZFClass.{u}) :=
      Fin.cons z (@Fin.addCases r q.length (fun _ ↦ (jensen β : ZFClass.{u}))
        (fun i ↦ ⟨(ξ i).toZFSet, hξB i⟩) (fun j ↦ ⟨qPre j, hqPreB j⟩))
    let xsB : Fin ((r + q.length) + 1) → (M : ZFClass.{u}) :=
      fun i ↦ ⟨(xsJ i).1, hMeq.symm ▸ (xsJ i).2⟩
    change z.1 ∈ A ↔ θ.ex.Realize Empty.elim xsJ
    rw [hMeqR θ.ex xsJ, hπPiEx θ xsB hθPi]
    have hArg : (fun i : Fin ((r + q.length) + 1) ↦
        (⟨π (xsB i).1, hHU (hπH _ (xsB i).2)⟩ : (jensen α : ZFClass.{u}))) =
        Fin.cons ⟨π z.1, hHU (hmap z.1 z.2)⟩
          (@Fin.addCases r q.length (fun _ ↦ (jensen α : ZFClass.{u}))
            (fun i ↦ ⟨(ξ i).toZFSet, hξM i⟩) (fun j ↦ ⟨(q.get j).toZFSet, hqM j⟩)) := by
      funext idx
      cases idx using Fin.cases with
      | zero => rfl
      | succ idx1 =>
        refine Fin.addCases (m := r) (n := q.length) (fun i ↦ ?_) (fun j ↦ ?_) idx1
        · apply Subtype.ext; simp [xsB, xsJ, hξFix i]
        · apply Subtype.ext; simp [xsB, xsJ, hqPreEq j]
    rw [hArg, ← hAdef ⟨π z.1, hHU (hmap z.1 z.2)⟩]
    change z.1 ∈ A ↔ π z.1 ∈ A
    constructor
    · intro hzA; rw [(hTfix z.1 (hAρ hzA)).2]; exact hzA
    · intro hπzA
      obtain ⟨hMemB, hFix⟩ := hTfix (π z.1) (hAρ hπzA)
      have hzEq : z.1 = π z.1 := hinj z.1 z.2 (π z.1) hMemB hFix.symm
      rw [hzEq]; exact hπzA
  have hAβ1 : A ∈ jensen (β + 1) := mem_jensen_add_one_of_realize hAB _ θ.ex hADefB
  have hβαEq : β = α := by
    by_contra hne
    exact hAnot (jensen_subset_of_le (Order.succ_le_of_lt (lt_of_le_of_ne hβα hne)) hAβ1)
  subst hβαEq
  have hπOrd : ∀ x ∈ jensen β, x.IsOrdinal ↔ (π x).IsOrdinal := by
    intro x hx
    obtain ⟨φO, hφOD0, hφOR⟩ := isD0_isOrdinal.{u}.exists_boundedFormula_jensen
    let v : Fin 1 → (jensen β : ZFClass.{u}) := ![⟨x, hx⟩]
    have hE := (hMeqR φO v).trans (hπDelta0 φO (fun i ↦ ⟨(v i).1, hMeq.symm ▸ (v i).2⟩) hφOD0)
    rw [hφOR β v, hφOR β] at hE
    simpa [v] using hE
  obtain ⟨qBar, hqBarLen, hqBarPair, hqBarLt, hqBarPre, hqBarLe⟩ :=
    pullback_ord_list_le hπOrd hmem hqPair qPre hqPreB hqPreEq
  have hqBarM : ∀ j : Fin qBar.length, (qBar.get j).toZFSet ∈ jensen β :=
    fun j ↦ toZFSet_mem_jensen_iff.mpr (hqBarLt _ (List.get_mem qBar j))
  have hqBarGood : GoodB qBar := by
    let fQ : Fin (((r + q.length) + 1) + 1) → Fin (((r + qBar.length) + 1) + 1) :=
      Fin.snoc
        (Fin.cons (0 : Fin ((r + qBar.length) + 1)).castSucc
          (Fin.addCases (m := r) (n := q.length)
            (fun i : Fin r ↦ (Fin.castAdd qBar.length i).succ.castSucc)
            (fun j : Fin q.length ↦ (Fin.natAdd r ⟨j.1, hqBarLen.symm ▸ j.2⟩).succ.castSucc)))
        (Fin.last ((r + qBar.length) + 1))
    refine ⟨hqBarPair, hqBarLt, A, hAρ, hAnot, r, mapVars fQ θ, ξ, hξM, hqBarM, hξlt,
      isLevyPi_mapVars hθPi fQ, fun z ↦ ?_⟩
    rw [hADefB z, BoundedFormula.realize_ex, BoundedFormula.realize_ex]
    refine exists_congr fun w ↦ ?_
    rw [mapVars_realize]
    refine iff_of_eq (congrArg (θ.Realize Empty.elim) (funext fun idx ↦ ?_))
    cases idx using Fin.lastCases with
    | last =>
      dsimp only [Function.comp_apply, fQ, q]
      rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]
    | cast idx0 =>
      cases idx0 using Fin.cases with
      | zero => simp only [Function.comp_apply, fQ, Fin.snoc_castSucc, Fin.cons_zero]
      | succ idx1 =>
        refine Fin.addCases (m := r) (n := q.length) (fun i ↦ ?_) (fun j ↦ ?_) idx1
        · apply Subtype.ext
          simp only [Function.comp_apply, fQ, Fin.snoc_castSucc, Fin.cons_succ, Fin.addCases_left]
        · apply Subtype.ext
          simp only [Function.comp_apply, fQ, Fin.snoc_castSucc, Fin.cons_succ, Fin.addCases_right]
          exact hqBarPre j
  have hqBarEq : qBar = q := by
    by_contra hne
    exact hqMin qBar hqBarGood (list_lex_of_pointwise_le hqBarLen hqBarLe hne)
  have hqFix : ∀ j : Fin q.length, π (q.get j).toZFSet = (q.get j).toZFSet := fun j ↦ by
    have hqj : qBar.get ⟨j.1, hqBarLen.symm ▸ j.2⟩ = q.get j := by cases hqBarEq; rfl
    calc π (q.get j).toZFSet
        = π (qBar.get ⟨j.1, hqBarLen.symm ▸ j.2⟩).toZFSet := by rw [hqj]
      _ = π (qPre j) := by rw [← hqBarPre j]
      _ = (q.get j).toZFSet := hqPreEq j
  refine ⟨q, hqPair, hqLt, fun x hx ↦ ?_⟩
  have hπxH : π x ∈ H := hmap x hx
  obtain ⟨hπxJ, rx, φx, ξx, hξxM, hqxM, hξxlt, hφxS, huniqx⟩ :=
    inJensenSigmaHull_iff.mp (mem_sep.mp hπxH).2
  obtain ⟨θx, hθxPi, hθxR⟩ := exists_isLevyPi_ex_of_hasLevyCollection hα hColl hφxS
  have hθxTrue : θx.ex.Realize Empty.elim
      (Fin.cons ⟨π x, hπxJ⟩ (@Fin.addCases rx q.length (fun _ ↦ (jensen β : ZFClass.{u}))
        (fun i ↦ ⟨(ξx i).toZFSet, hξxM i⟩) (fun j ↦ ⟨(q.get j).toZFSet, hqxM j⟩))) := by
    rw [BoundedFormula.realize_ex, ← hθxR]
    exact (huniqx ⟨π x, hπxJ⟩).mp rfl
  have hξxFix : ∀ i : Fin rx, (ξx i).toZFSet ∈ jensen β ∧ π (ξx i).toZFSet = (ξx i).toZFSet :=
    fun i ↦ hTfix (ξx i).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξxlt i))
  let xsJ : Fin ((rx + q.length) + 1) → (jensen β : ZFClass.{u}) :=
    Fin.cons ⟨x, hx⟩ (@Fin.addCases rx q.length (fun _ ↦ (jensen β : ZFClass.{u}))
      (fun i ↦ ⟨(ξx i).toZFSet, hξxM i⟩) (fun j ↦ ⟨(q.get j).toZFSet, hqxM j⟩))
  let xsM : Fin ((rx + q.length) + 1) → (M : ZFClass.{u}) :=
    fun i ↦ ⟨(xsJ i).1, hMeq.symm ▸ (xsJ i).2⟩
  have hPull : θx.ex.Realize Empty.elim xsM := by
    rw [hπPiEx θx xsM hθxPi]
    have hArg : (fun i : Fin ((rx + q.length) + 1) ↦
        (⟨π (xsM i).1, hHU (hπH _ (xsM i).2)⟩ : (jensen β : ZFClass.{u}))) =
        Fin.cons ⟨π x, hπxJ⟩ (@Fin.addCases rx q.length (fun _ ↦ (jensen β : ZFClass.{u}))
          (fun i ↦ ⟨(ξx i).toZFSet, hξxM i⟩) (fun j ↦ ⟨(q.get j).toZFSet, hqxM j⟩)) := by
      funext idx
      cases idx using Fin.cases with
      | zero => rfl
      | succ idx1 =>
        refine Fin.addCases (m := rx) (n := q.length) (fun i ↦ ?_) (fun j ↦ ?_) idx1
        · apply Subtype.ext
          simp only [xsM, xsJ, Fin.cons_succ, Fin.addCases_left]
          exact (hξxFix i).2
        · apply Subtype.ext
          simp only [xsM, xsJ, Fin.cons_succ, Fin.addCases_right]
          exact hqFix j
    rwa [hArg]
  have hθxAtX : θx.ex.Realize Empty.elim xsJ := (hMeqR θx.ex xsJ).mpr hPull
  rw [BoundedFormula.realize_ex, ← hθxR] at hθxAtX
  have hxEq : x = π x := congrArg Subtype.val ((huniqx ⟨x, hx⟩).mpr hθxAtX)
  exact hxEq ▸ (mem_sep.mp hπxH).2

/-! ### 3. Main Theorem: Existence of Jensen's Standard Parameter `p_n(J_α)` -/

/-- **Existence of Jensen's Standard Parameter `p_n(J_α)` (Pillar C6, Part 2)**: for every ordinal
`0 < α` and level `1 ≤ n`, there exists a `List.Lex (· < ·)`-minimal strictly decreasing list
`p` of ordinals `< ω * α` such that every `y ∈ jensen α` belongs to the $\Sigma_n$-Skolem hull of
`sigmaProjectum n (jensen α) ∪ p` inside `(jensen α, ∈)`. -/
theorem exists_isStandardJensenParam_aux {α : Ordinal.{u}} {n : ℕ}
    (hα : 0 < α) (hn : 1 ≤ n) :
    ∃ p : List Ordinal.{u},
      (p.Pairwise (· > ·) ∧ (∀ ξ ∈ p, ξ < Ordinal.omega0 * α) ∧
        ∀ y ∈ jensen α,
          ∃ hy : y ∈ jensen α,
            ∃ (r : ℕ) (φ : Language.set.BoundedFormula Empty ((r + p.length) + 1))
              (ξ : Fin r → Ordinal.{u})
              (hξM : ∀ i, (ξ i).toZFSet ∈ jensen α)
              (hpM : ∀ j : Fin p.length, (p.get j).toZFSet ∈ jensen α),
              (∀ i, ξ i < sigmaProjectum n (jensen α)) ∧ IsLevySigma n φ ∧
              ∀ z : (jensen α : ZFClass.{u}), z = ⟨y, hy⟩ ↔
                φ.Realize Empty.elim
                  (Fin.cons z (@Fin.addCases r p.length (fun _ ↦ (jensen α : ZFClass.{u}))
                    (fun i ↦ ⟨(ξ i).toZFSet, hξM i⟩)
                    (fun j ↦ ⟨(p.get j).toZFSet, hpM j⟩)))) ∧
      ∀ q : List Ordinal.{u},
        (q.Pairwise (· > ·) ∧ (∀ ξ ∈ q, ξ < Ordinal.omega0 * α) ∧
          ∀ y ∈ jensen α,
            ∃ hy : y ∈ jensen α,
              ∃ (r : ℕ) (φ : Language.set.BoundedFormula Empty ((r + q.length) + 1))
                (ξ : Fin r → Ordinal.{u})
                (hξM : ∀ i, (ξ i).toZFSet ∈ jensen α)
                (hqM : ∀ j : Fin q.length, (q.get j).toZFSet ∈ jensen α),
                (∀ i, ξ i < sigmaProjectum n (jensen α)) ∧ IsLevySigma n φ ∧
                ∀ z : (jensen α : ZFClass.{u}), z = ⟨y, hy⟩ ↔
                  φ.Realize Empty.elim
                    (Fin.cons z (@Fin.addCases r q.length (fun _ ↦ (jensen α : ZFClass.{u}))
                      (fun i ↦ ⟨(ξ i).toZFSet, hξM i⟩)
                      (fun j ↦ ⟨(q.get j).toZFSet, hqM j⟩)))) →
        ¬ List.Lex (· < ·) q p := by
  let HullParam : List Ordinal.{u} → Prop := fun p ↦
    p.Pairwise (· > ·) ∧ (∀ o ∈ p, o < Ordinal.omega0 * α) ∧
    ∀ y ∈ jensen α, InJensenSigmaHull α n (sigmaProjectum n (jensen α)) p y
  have hEx : ∃ p : {l : List Ordinal.{u} // l.Pairwise (· > ·)}, HullParam p.1 := by
    have hρle : sigmaProjectum n (jensen α) ≤ Ordinal.omega0 * α := by
      rw [← rank_jensen α]; exact sigmaProjectum_le_rank n (jensen α)
    rcases lt_or_eq_of_le hρle with hρlt | hρeq
    · by_cases hColl : HasLevyCollection α n
      · cases n with
        | zero => exact (Nat.not_succ_le_zero 0 hn).elim
        | succ k =>
          obtain ⟨q, hqPair, hqLt, hqCov⟩ :=
            exists_hullParam_of_hasLevyCollection hα hColl hρlt
          exact ⟨⟨q, hqPair⟩, hqPair, hqLt, hqCov⟩
      · obtain ⟨p, hpPair, hpLt, hpCov⟩ :=
          exists_hullParam_of_not_hasLevyCollection hα hn hColl hρlt
        exact ⟨⟨p, hpPair⟩, hpPair, hpLt, hpCov⟩
    · refine ⟨⟨[], List.Pairwise.nil⟩, List.Pairwise.nil,
        fun _ h ↦ (List.not_mem_nil h).elim, fun y hy ↦ ?_⟩
      rw [hρeq]
      exact inJensenSigmaHull_mono_level hn (mem_inJensenSigmaHull_full hα hy)
  let pMin := WellFounded.min wf_lex_pairwise_gt {p | HullParam p.1} hEx
  have hMinMem := WellFounded.min_mem wf_lex_pairwise_gt {p | HullParam p.1} hEx
  exact ⟨pMin.1,
    ⟨hMinMem.1, hMinMem.2.1, fun y hy ↦ inJensenSigmaHull_iff.mp (hMinMem.2.2 y hy)⟩,
    fun q hq hlex ↦ WellFounded.not_lt_min wf_lex_pairwise_gt {p | HullParam p.1}
      (x := ⟨q, hq.1⟩) ⟨hq.1, hq.2.1, fun y hy ↦ inJensenSigmaHull_iff.mpr (hq.2.2 y hy)⟩ hlex⟩

end ZFSet
