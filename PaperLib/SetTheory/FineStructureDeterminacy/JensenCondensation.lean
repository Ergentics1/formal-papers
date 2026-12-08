module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenOrder
public import PaperLib.SetTheory.InnerModel.MostowskiCollapse

/-!
# Jensen Condensation and Internal `<_L`-Skolem Hulls

Establishes Pillar **C7** (Jensen Condensation) of `ZFSet.godel_jensen_fine_structure` in Lean with
standard axioms,
together with the general internal `<_L`-Skolem hull construction over positive Jensen levels
`jensen θ` and its Mostowski collapse onto a smaller Jensen level `jensen β` (`β ≤ θ`):

1. **Jensen Condensation (`ZFSet.jensen_condensation_aux`)**: for every `α > 0`, every transitive
   set `M`, and every $\Sigma_1$-elementary set embedding `π : (M, ∈) → (jensen α, ∈)`, there
   exists a unique ordinal `β ≤ α` such that `M = jensen β`.
2. **Canonical `<_L`-Skolem hulls (`ZFSet.skolemStep`, `ZFSet.skolemIter`, `ZFSet.skolemHull`)**:
   for `0 < θ` and `A ⊆ jensen θ`, `skolemHull (jensen θ) (sOrder (ω * θ)) A` is an elementary
   substructure of `(jensen θ, ∈)` (`ZFSet.skolemHull_isElementary`), belongs to
   `constructibleClass` whenever `A ∈ constructibleClass`, and collapses via Mostowski collapse +
   Jensen Condensation onto `jensen β` (`β ≤ θ`) via a first-order isomorphism fixing every element
   of any transitive `T ⊆ H` and every `X ∈ H` with `X ⊆ T`, while preserving `sOrder`
   (`ZFSet.exists_jensen_iso_of_elementary_subset`).

## Main declarations
* `ZFSet.jensen_condensation_aux`.
* `ZFSet.skolemStep`, `ZFSet.skolemIter`, `ZFSet.skolemHull`,
  `ZFSet.skolemHull_mem_constructibleClass`, `ZFSet.skolemHull_isElementary`.
* `ZFSet.exists_jensen_iso_of_elementary_subset`.
-/

@[expose] public section

universe u

open scoped Cardinal FirstOrder Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

private lemma pair_mem_left_right_tr {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {a b : ZFSet.{u}} (h : pair a b ∈ M) : a ∈ M ∧ b ∈ M := by
  have h1 : ({a} : ZFSet.{u}) ∈ M := hM.mem_of_mem h (by simp [pair])
  have h2 : ({a, b} : ZFSet.{u}) ∈ M := hM.mem_of_mem h (by simp [pair])
  exact ⟨hM.mem_of_mem h1 (mem_singleton.mpr rfl), hM.mem_of_mem h2 (by simp)⟩

/-! ### 1. Jensen Condensation (Pillar C7) -/

/-- **Strict $\Sigma_1$ Jensen Condensation**: if `0 < α`, `M` is a transitive set, and
`π : (M, ∈) → (jensen α, ∈)` preserves all $\Delta_0$, single-existential $\exists \Delta_0$, and
double-existential $\exists \exists \Delta_0$ formulas, then `M = jensen β` for a unique ordinal
`β ≤ α`. -/
theorem jensen_condensation_of_strictSigma1 {α : Ordinal.{u}} {M : ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}}
    (hα : 0 < α) (hM : M.IsTransitive) (hmap : ∀ x ∈ M, π x ∈ jensen α)
    (helem : ∀ ⦃k : ℕ⦄ (φ : Language.set.BoundedFormula Empty k) (xs : Fin k → (M : ZFClass.{u})),
      (φ.IsDelta0 ∨ (∃ ψ : Language.set.BoundedFormula Empty (k + 1), ψ.IsDelta0 ∧ φ = ψ.ex) ∨
        (∃ ψ : Language.set.BoundedFormula Empty (k + 2), ψ.IsDelta0 ∧ φ = ψ.ex.ex)) →
      (φ.Realize Empty.elim xs ↔
        φ.Realize Empty.elim
          (fun i ↦ (⟨π (xs i).1, hmap _ (xs i).2⟩ : (jensen α : ZFClass.{u}))))) :
    ∃! β : Ordinal.{u}, β ≤ α ∧ M = jensen β := by
  have htrM : ZFClass.IsTransitiveClass (M : ZFClass.{u}) :=
    ZFClass.isTransitiveClass_coe_iff.mpr hM
  have htrJ : ZFClass.IsTransitiveClass (jensen α : ZFClass.{u}) :=
    ZFClass.isTransitiveClass_coe_iff.mpr (isTransitive_jensen α)
  have hlimα : IsSuccLimit (Ordinal.omega0 * α) :=
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hα
  -- Helper: π preserves `∈` (atomic Δ₀ formula).
  have hmem_pres : ∀ {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M),
      x ∈ y ↔ π x ∈ π y := by
    intro x y hx hy
    let φ : Language.set.BoundedFormula Empty 2 :=
      Term.bdMem (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))
    have hD0 : φ.IsDelta0 := BoundedFormula.IsDelta0.mem _ _
    let xs : Fin 2 → (M : ZFClass.{u}) := ![⟨x, hx⟩, ⟨y, hy⟩]
    have h1 := helem φ xs (Or.inl hD0)
    have hL : φ.Realize Empty.elim xs ↔ x ∈ y := by
      simp [φ, xs, Term.realize_bdMem]
    have hR : φ.Realize Empty.elim
        (fun i ↦ (⟨π (xs i).1, hmap _ (xs i).2⟩ : (jensen α : ZFClass.{u}))) ↔ π x ∈ π y := by
      simp [φ, xs, Term.realize_bdMem]
    exact hL.symm.trans (h1.trans hR)
  -- (a) ∅ ∈ M via Σ₁ pullback of `∃ e, e = ∅`.
  have hemptyM : (∅ : ZFSet.{u}) ∈ M := by
    obtain ⟨θ, hθD0, hθR⟩ := (isD0_eq_empty.{u}).toBoundedFormula
    have h0J : (∅ : ZFSet.{u}) ∈ jensen α :=
      Ordinal.toZFSet_zero ▸ toZFSet_mem_jensen_iff.mpr hlimα.pos
    have hJ : θ.ex.Realize (M := (jensen α : ZFClass.{u})) Empty.elim Fin.elim0 := by
      rw [BoundedFormula.realize_ex]
      refine ⟨⟨∅, h0J⟩, ?_⟩
      let ys : Fin 1 → (jensen α : ZFClass.{u}) := Fin.snoc Fin.elim0 ⟨∅, h0J⟩
      have habs := hθD0.realize_subtype_iff htrJ Empty.elim ys
      have hv1 : Subtype.val ∘ (Empty.elim : Empty → (jensen α : ZFClass.{u})) = Empty.elim :=
        funext fun e ↦ e.elim
      have hv2 : Subtype.val ∘ ys = ![∅] := funext fun i ↦ match i with | 0 => rfl
      rw [hv1, hv2, ← hθR] at habs
      exact habs.mp rfl
    have hM1 : θ.ex.Realize (M := (M : ZFClass.{u})) Empty.elim Fin.elim0 := by
      let xs0 : Fin 0 → (M : ZFClass.{u}) := Fin.elim0
      have h1 := helem θ.ex xs0 (Or.inr (Or.inl ⟨θ, hθD0, rfl⟩))
      have hfe : (fun i : Fin 0 ↦ (⟨π (xs0 i).1, hmap _ (xs0 i).2⟩ :
          (jensen α : ZFClass.{u}))) = Fin.elim0 := funext fun i ↦ i.elim0
      rw [hfe] at h1
      exact h1.mpr hJ
    rw [BoundedFormula.realize_ex] at hM1
    obtain ⟨e, he⟩ := hM1
    let ys : Fin 1 → (M : ZFClass.{u}) := Fin.snoc Fin.elim0 e
    have habs := hθD0.realize_subtype_iff htrM Empty.elim ys
    have hv1 : Subtype.val ∘ (Empty.elim : Empty → (M : ZFClass.{u})) = Empty.elim :=
      funext fun e ↦ e.elim
    have hv2 : Subtype.val ∘ ys = ![e.1] := funext fun i ↦ match i with | 0 => rfl
    rw [hv1, hv2, ← hθR] at habs
    have heEq : e.1 = ∅ := habs.mpr he
    exact heEq ▸ e.2
  -- (b) Every x ∈ M belongs to sStage o for some o.toZFSet ∈ M.
  have hmem_sStage : ∀ x ∈ M, ∃ o : Ordinal.{u}, o.toZFSet ∈ M ∧ x ∈ sStage o := by
    intro x hxM
    obtain ⟨θ, hθD0, hθR⟩ := (isD0_inSStage.{u}).toBoundedFormula
    have hπS : π x ∈ sStage (Ordinal.omega0 * α) :=
      (ZFSet.ext_iff.mp (sStage_omega0_mul α) (π x)).mpr (hmap x hxM)
    rw [sStage_of_isSuccLimit hlimα, mem_iUnion] at hπS
    obtain ⟨⟨ν, hν⟩, hπν⟩ := hπS
    have hseqJ : sOrdSeq ν ∈ jensen α := sOrdSeq_mem_jensen hν
    have hνJ : ν.toZFSet ∈ jensen α := toZFSet_mem_jensen_iff.mpr hν
    have hJ : θ.ex.ex.Realize (M := (jensen α : ZFClass.{u})) Empty.elim
        ![⟨π x, hmap x hxM⟩] := by
      rw [BoundedFormula.realize_ex]
      refine ⟨⟨ν.toZFSet, hνJ⟩, ?_⟩
      rw [BoundedFormula.realize_ex]
      refine ⟨⟨sOrdSeq ν, hseqJ⟩, ?_⟩
      let ys : Fin 3 → (jensen α : ZFClass.{u}) :=
        Fin.snoc (Fin.snoc ![⟨π x, hmap x hxM⟩] ⟨ν.toZFSet, hνJ⟩) ⟨sOrdSeq ν, hseqJ⟩
      have habs := hθD0.realize_subtype_iff htrJ Empty.elim ys
      have hv1 : Subtype.val ∘ (Empty.elim : Empty → (jensen α : ZFClass.{u})) = Empty.elim :=
        funext fun e ↦ e.elim
      have hv2 : Subtype.val ∘ ys = ![π x, ν.toZFSet, sOrdSeq ν] :=
        funext fun i ↦ match i with | 0 | 1 | 2 => rfl
      rw [hv1, hv2, ← hθR] at habs
      exact habs.mp (inSStage_iff.mpr ⟨ν, rfl, rfl, hπν⟩)
    let xs1 : Fin 1 → (M : ZFClass.{u}) := ![⟨x, hxM⟩]
    have h1 := helem θ.ex.ex xs1 (Or.inr (Or.inr ⟨θ, hθD0, rfl⟩))
    have hfe : (fun i : Fin 1 ↦ (⟨π (xs1 i).1, hmap _ (xs1 i).2⟩ :
        (jensen α : ZFClass.{u}))) = ![⟨π x, hmap x hxM⟩] :=
      funext fun i ↦ match i with | 0 => rfl
    rw [hfe] at h1
    have hM1 := h1.mpr hJ
    rw [BoundedFormula.realize_ex] at hM1
    obtain ⟨v, hv⟩ := hM1
    rw [BoundedFormula.realize_ex] at hv
    obtain ⟨F, hF⟩ := hv
    let ysM : Fin 3 → (M : ZFClass.{u}) := Fin.snoc (Fin.snoc xs1 v) F
    have habs := hθD0.realize_subtype_iff htrM Empty.elim ysM
    have hv1 : Subtype.val ∘ (Empty.elim : Empty → (M : ZFClass.{u})) = Empty.elim :=
      funext fun e ↦ e.elim
    have hv2 : Subtype.val ∘ ysM = ![x, v.1, F.1] :=
      funext fun i ↦ match i with | 0 | 1 | 2 => rfl
    rw [hv1, hv2, ← hθR] at habs
    obtain ⟨o, hvEq, _, hxo⟩ := inSStage_iff.mp (habs.mpr hF)
    exact ⟨o, hvEq ▸ v.2, hxo⟩
  -- (c) π sends ordinals in M to ordinals in jensen α.
  have hord_pres : ∀ {o : Ordinal.{u}} (ho : o.toZFSet ∈ M), (π o.toZFSet).IsOrdinal := by
    intro o ho
    obtain ⟨θ, hθD0, hθR⟩ := (isD0_isOrdinal.{u}).toBoundedFormula
    let xs1 : Fin 1 → (M : ZFClass.{u}) := ![⟨o.toZFSet, ho⟩]
    have h1 := helem θ xs1 (Or.inl hθD0)
    have hfe : (fun i : Fin 1 ↦ (⟨π (xs1 i).1, hmap _ (xs1 i).2⟩ :
        (jensen α : ZFClass.{u}))) = ![⟨π o.toZFSet, hmap _ ho⟩] :=
      funext fun i ↦ match i with | 0 => rfl
    rw [hfe] at h1
    have hM1 : θ.Realize Empty.elim xs1 := by
      have habs := hθD0.realize_subtype_iff htrM Empty.elim xs1
      have hv1 : Subtype.val ∘ (Empty.elim : Empty → (M : ZFClass.{u})) = Empty.elim :=
        funext fun e ↦ e.elim
      have hv2 : Subtype.val ∘ xs1 = ![o.toZFSet] := funext fun i ↦ match i with | 0 => rfl
      rw [hv1, hv2, ← hθR] at habs
      exact habs.mp (isOrdinal_toZFSet o)
    have hJ1 := h1.mp hM1
    let ys1 : Fin 1 → (jensen α : ZFClass.{u}) := ![⟨π o.toZFSet, hmap _ ho⟩]
    have habs := hθD0.realize_subtype_iff htrJ Empty.elim ys1
    have hv1 : Subtype.val ∘ (Empty.elim : Empty → (jensen α : ZFClass.{u})) = Empty.elim :=
      funext fun e ↦ e.elim
    have hv2 : Subtype.val ∘ ys1 = ![π o.toZFSet] := funext fun i ↦ match i with | 0 => rfl
    rw [hv1, hv2, ← hθR] at habs
    exact habs.mpr hJ1
  -- (d) For o.toZFSet ∈ M: (o + 1).toZFSet ∈ M and sOrdSeq o ∈ M.
  have hsuccM : ∀ {o : Ordinal.{u}}, o.toZFSet ∈ M → (o + 1).toZFSet ∈ M := by
    intro o ho
    have hπOrd := hord_pres ho
    let o' : Ordinal.{u} := (π o.toZFSet).rank
    have hπEq : π o.toZFSet = o'.toZFSet := hπOrd.toZFSet_rank_eq.symm
    have ho'lt : o' < Ordinal.omega0 * α :=
      toZFSet_mem_jensen_iff.mp (hπEq ▸ hmap _ ho)
    have ho'1 : (o' + 1).toZFSet ∈ jensen α :=
      toZFSet_mem_jensen_iff.mpr (hlimα.add_one_lt ho'lt)
    have hD0ins : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 1 = insert (xs 0) (xs 0)) :=
      isD0_eq_insert.relabel ![1, 0, 0]
    obtain ⟨θ, hθD0, hθR⟩ := hD0ins.toBoundedFormula
    have hJ : θ.ex.Realize (M := (jensen α : ZFClass.{u})) Empty.elim
        ![⟨π o.toZFSet, hmap _ ho⟩] := by
      rw [BoundedFormula.realize_ex]
      refine ⟨⟨(o' + 1).toZFSet, ho'1⟩, ?_⟩
      let ys : Fin 2 → (jensen α : ZFClass.{u}) :=
        Fin.snoc ![⟨π o.toZFSet, hmap _ ho⟩] ⟨(o' + 1).toZFSet, ho'1⟩
      have habs := hθD0.realize_subtype_iff htrJ Empty.elim ys
      have hv1 : Subtype.val ∘ (Empty.elim : Empty → (jensen α : ZFClass.{u})) = Empty.elim :=
        funext fun e ↦ e.elim
      have hv2 : Subtype.val ∘ ys = ![π o.toZFSet, (o' + 1).toZFSet] :=
        funext fun i ↦ match i with | 0 | 1 => rfl
      rw [hv1, hv2, ← hθR] at habs
      exact habs.mp (by rw [hπEq]; exact toZFSet_add_one_eq_insert o')
    let xs1 : Fin 1 → (M : ZFClass.{u}) := ![⟨o.toZFSet, ho⟩]
    have h1 := helem θ.ex xs1 (Or.inr (Or.inl ⟨θ, hθD0, rfl⟩))
    have hfe : (fun i : Fin 1 ↦ (⟨π (xs1 i).1, hmap _ (xs1 i).2⟩ :
        (jensen α : ZFClass.{u}))) = ![⟨π o.toZFSet, hmap _ ho⟩] :=
      funext fun i ↦ match i with | 0 => rfl
    rw [hfe] at h1
    have hM1 := h1.mpr hJ
    rw [BoundedFormula.realize_ex] at hM1
    obtain ⟨w, hw⟩ := hM1
    let ysM : Fin 2 → (M : ZFClass.{u}) := Fin.snoc xs1 w
    have habs := hθD0.realize_subtype_iff htrM Empty.elim ysM
    have hv1 : Subtype.val ∘ (Empty.elim : Empty → (M : ZFClass.{u})) = Empty.elim :=
      funext fun e ↦ e.elim
    have hv2 : Subtype.val ∘ ysM = ![o.toZFSet, w.1] :=
      funext fun i ↦ match i with | 0 | 1 => rfl
    rw [hv1, hv2, ← hθR] at habs
    have hwEq : w.1 = (o + 1).toZFSet := (habs.mpr hw).trans (toZFSet_add_one_eq_insert o).symm
    exact hwEq ▸ w.2
  have hseqM : ∀ {o : Ordinal.{u}}, o.toZFSet ∈ M → sOrdSeq o ∈ M := by
    intro o ho
    have hπOrd := hord_pres ho
    let o' : Ordinal.{u} := (π o.toZFSet).rank
    have hπEq : π o.toZFSet = o'.toZFSet := hπOrd.toZFSet_rank_eq.symm
    have ho'lt : o' < Ordinal.omega0 * α :=
      toZFSet_mem_jensen_iff.mp (hπEq ▸ hmap _ ho)
    have hseqJ : sOrdSeq o' ∈ jensen α := sOrdSeq_mem_jensen ho'lt
    obtain ⟨θ, hθD0, hθR⟩ := (isD0_isSOrdSeq.{u}).toBoundedFormula
    have hJ : θ.ex.Realize (M := (jensen α : ZFClass.{u})) Empty.elim
        ![⟨π o.toZFSet, hmap _ ho⟩] := by
      rw [BoundedFormula.realize_ex]
      refine ⟨⟨sOrdSeq o', hseqJ⟩, ?_⟩
      let ys : Fin 2 → (jensen α : ZFClass.{u}) :=
        Fin.snoc ![⟨π o.toZFSet, hmap _ ho⟩] ⟨sOrdSeq o', hseqJ⟩
      have habs := hθD0.realize_subtype_iff htrJ Empty.elim ys
      have hv1 : Subtype.val ∘ (Empty.elim : Empty → (jensen α : ZFClass.{u})) = Empty.elim :=
        funext fun e ↦ e.elim
      have hv2 : Subtype.val ∘ ys = ![π o.toZFSet, sOrdSeq o'] :=
        funext fun i ↦ match i with | 0 | 1 => rfl
      rw [hv1, hv2, ← hθR] at habs
      exact habs.mp (isSOrdSeq_iff.mpr ⟨o', hπEq, rfl⟩)
    let xs1 : Fin 1 → (M : ZFClass.{u}) := ![⟨o.toZFSet, ho⟩]
    have h1 := helem θ.ex xs1 (Or.inr (Or.inl ⟨θ, hθD0, rfl⟩))
    have hfe : (fun i : Fin 1 ↦ (⟨π (xs1 i).1, hmap _ (xs1 i).2⟩ :
        (jensen α : ZFClass.{u}))) = ![⟨π o.toZFSet, hmap _ ho⟩] :=
      funext fun i ↦ match i with | 0 => rfl
    rw [hfe] at h1
    have hM1 := h1.mpr hJ
    rw [BoundedFormula.realize_ex] at hM1
    obtain ⟨F, hF⟩ := hM1
    let ysM : Fin 2 → (M : ZFClass.{u}) := Fin.snoc xs1 F
    have habs := hθD0.realize_subtype_iff htrM Empty.elim ysM
    have hv1 : Subtype.val ∘ (Empty.elim : Empty → (M : ZFClass.{u})) = Empty.elim :=
      funext fun e ↦ e.elim
    have hv2 : Subtype.val ∘ ysM = ![o.toZFSet, F.1] :=
      funext fun i ↦ match i with | 0 | 1 => rfl
    rw [hv1, hv2, ← hθR] at habs
    obtain ⟨o'', hoEq, hFEq⟩ := isSOrdSeq_iff.mp (habs.mpr hF)
    have ho'' : o'' = o := (Ordinal.toZFSet_injective hoEq).symm
    exact (hFEq.trans (congrArg sOrdSeq ho'')) ▸ F.2
  -- (e) Ord ∩ M is a nonzero limit ordinal γ = ω * β (β > 0).
  have hexOut : {o : Ordinal.{u} | o.toZFSet ∉ M}.Nonempty :=
    ⟨M.rank, fun h ↦ by
      have hlt := rank_lt_of_mem h
      rw [Ordinal.rank_toZFSet] at hlt
      exact lt_irrefl _ hlt⟩
  let γ : Ordinal.{u} := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) _ hexOut
  have hγNot : γ.toZFSet ∉ M := WellFounded.min_mem _ _ hexOut
  have hγMem : ∀ o : Ordinal.{u}, o.toZFSet ∈ M ↔ o < γ := fun o ↦ by
    constructor
    · intro ho
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
      · exact hγNot ho
      · exact hγNot (hM.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) ho)
    · intro hlt
      by_contra hnot
      exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) _ hnot hlt
  have hγPos : 0 < γ := (hγMem 0).mp (Ordinal.toZFSet_zero ▸ hemptyM)
  have hγLim : IsSuccLimit γ := by
    refine Ordinal.isSuccLimit_iff.mpr ⟨hγPos.ne',
      Order.isSuccPrelimit_iff_succ_lt.mpr fun o ho ↦ ?_⟩
    rw [Order.succ_eq_add_one]
    exact (hγMem (o + 1)).mp (hsuccM ((hγMem o).mpr ho))
  let β : Ordinal.{u} := γ / Ordinal.omega0
  have hγEq : Ordinal.omega0 * β = γ := by
    have hdiv := Ordinal.div_add_mod γ Ordinal.omega0
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt γ Ordinal.omega0_ne_zero)
    cases n with
    | zero => simpa [β, hn] using hdiv
    | succ k =>
      have hsucc : γ = Order.succ (Ordinal.omega0 * β + (k : Ordinal.{u})) := by
        rw [← hdiv, hn, Nat.cast_succ, ← add_assoc, Order.succ_eq_add_one]
      exact (Order.not_isSuccLimit_succ _ (hsucc ▸ hγLim)).elim
  -- (f) M = jensen β.
  have hMeq : M = jensen β := by
    rw [← sStage_omega0_mul β, hγEq]
    ext x
    constructor
    · intro hxM
      obtain ⟨o, hoM, hxo⟩ := hmem_sStage x hxM
      exact sStage_subset_of_le ((hγMem o).mp hoM).le hxo
    · intro hxS
      rw [sStage_of_isSuccLimit hγLim, mem_iUnion] at hxS
      obtain ⟨⟨o, hoγ⟩, hxo⟩ := hxS
      have hseq := hseqM ((hγMem o).mpr hoγ)
      have hp : pair o.toZFSet (pair (sStage o) (sOrder o)) ∈ sOrdSeq o :=
        pair_mem_sOrdSeq_iff.mpr ⟨le_rfl, rfl⟩
      have hvalM : pair (sStage o) (sOrder o) ∈ M :=
        (pair_mem_left_right_tr htrM (htrM.mem_of_mem hseq hp)).2
      have hsM : sStage o ∈ M := (pair_mem_left_right_tr htrM hvalM).1
      exact hM.mem_trans hxo hsM
  -- (g) β ≤ α via order-preservation on ordinals.
  have hle_ord : ∀ o : Ordinal.{u}, o < γ → o ≤ (π o.toZFSet).rank := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro hoγ
      refine le_of_forall_lt fun ξ hξo ↦ ?_
      have hξM : ξ.toZFSet ∈ M := (hγMem ξ).mpr (hξo.trans hoγ)
      have hoM : o.toZFSet ∈ M := (hγMem o).mpr hoγ
      have hπmem : π ξ.toZFSet ∈ π o.toZFSet :=
        (hmem_pres hξM hoM).mp (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξo)
      exact (ih ξ hξo (hξo.trans hoγ)).trans_lt (rank_lt_of_mem hπmem)
  have hγle : γ ≤ Ordinal.omega0 * α := by
    refine le_of_forall_lt fun o hoγ ↦ ?_
    have hoM : o.toZFSet ∈ M := (hγMem o).mpr hoγ
    have hπOrd := hord_pres hoM
    have hπJ : (π o.toZFSet).rank.toZFSet ∈ jensen α := by
      rw [hπOrd.toZFSet_rank_eq]; exact hmap _ hoM
    exact (hle_ord o hoγ).trans_lt (toZFSet_mem_jensen_iff.mp hπJ)
  have hβα : β ≤ α := by
    by_contra hlt
    have h1 : Ordinal.omega0 * α < Ordinal.omega0 * β :=
      mul_lt_mul_of_pos_left (lt_of_not_ge hlt) Ordinal.omega0_pos
    exact (hγEq ▸ h1).not_ge hγle
  exact ⟨β, ⟨hβα, hMeq⟩, fun β' ⟨_, hEq'⟩ ↦ jensen_injective (hEq'.symm.trans hMeq)⟩

/-- **Pillar C7 (Jensen Condensation)**: if `0 < α`, `M` is a transitive set, and
`π : (M, ∈) → (jensen α, ∈)` is $\Sigma_1$-elementary (preserving all `IsDelta0 ∨ IsLevySigma 1`
formulas), then `M = jensen β` for a unique ordinal `β ≤ α`. -/
theorem jensen_condensation_aux {α : Ordinal.{u}} {M : ZFSet.{u}} {π : ZFSet.{u} → ZFSet.{u}}
    (hα : 0 < α) (hM : M.IsTransitive) (hmap : ∀ x ∈ M, π x ∈ jensen α)
    (helem : ∀ ⦃k : ℕ⦄ (φ : Language.set.BoundedFormula Empty k) (xs : Fin k → (M : ZFClass.{u})),
      (φ.IsDelta0 ∨ PaperLib.SetTheory.FineStructureDeterminacy.IsLevySigma 1 φ) →
      (φ.Realize Empty.elim xs ↔
        φ.Realize Empty.elim
          (fun i ↦ (⟨π (xs i).1, hmap _ (xs i).2⟩ : (jensen α : ZFClass.{u}))))) :
    ∃! β : Ordinal.{u}, β ≤ α ∧ M = jensen β :=
  jensen_condensation_of_strictSigma1 hα hM hmap fun _ _ xs h ↦ helem _ xs <| by
    rcases h with h0 | ⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩
    · exact Or.inl h0
    · exact Or.inr (hψ.isLevySigma 1).ex
    · exact Or.inr (hψ.isLevySigma 1).ex.ex

/-! ### 2. Canonical `<_L`-Skolem Hulls over `jensen θ` -/

/-- One-step `<_L`-Skolem closure of `B ⊆ U` with respect to a strict well-order `R` on `U`:
adjoins the `R`-least witness in `U` for every coded pair `(c, s) ∈ formAll × finSeqs B`
that has a witness in `U`. -/
noncomputable def skolemStep (U R B : ZFSet.{u}) : ZFSet.{u} :=
  B ∪ U.sep (fun w ↦ ∃ c ∈ formAll, ∃ s ∈ finSeqs U, ∃ n ∈ ZFSet.omega,
    IsFinSeq n B s ∧
    (∃ s' ∈ finSeqs U, IsExt s n w s' ∧ pair c s' ∈ satAll U) ∧
    ∀ w' ∈ U, (∃ s' ∈ finSeqs U, IsExt s n w' s' ∧ pair c s' ∈ satAll U) →
      w' = w ∨ pair w w' ∈ R)

/-- Definitional unfolding of `ZFSet.skolemStep`. -/
theorem skolemStep_def (U R B : ZFSet.{u}) :
    skolemStep U R B =
      B ∪ U.sep (fun w ↦ ∃ c ∈ formAll, ∃ s ∈ finSeqs U, ∃ n ∈ ZFSet.omega,
        IsFinSeq n B s ∧
        (∃ s' ∈ finSeqs U, IsExt s n w s' ∧ pair c s' ∈ satAll U) ∧
        ∀ w' ∈ U, (∃ s' ∈ finSeqs U, IsExt s n w' s' ∧ pair c s' ∈ satAll U) →
          w' = w ∨ pair w w' ∈ R) := rfl

@[simp] theorem mem_skolemStep_iff {U R B w : ZFSet.{u}} :
    w ∈ skolemStep U R B ↔
      w ∈ B ∨ (w ∈ U ∧ ∃ c ∈ formAll, ∃ s ∈ finSeqs U, ∃ n ∈ ZFSet.omega,
        IsFinSeq n B s ∧
        (∃ s' ∈ finSeqs U, IsExt s n w s' ∧ pair c s' ∈ satAll U) ∧
        ∀ w' ∈ U, (∃ s' ∈ finSeqs U, IsExt s n w' s' ∧ pair c s' ∈ satAll U) →
          w' = w ∨ pair w w' ∈ R) := by
  simp only [skolemStep_def, mem_union, mem_sep]

theorem subset_skolemStep (U R B : ZFSet.{u}) : B ⊆ skolemStep U R B :=
  fun _ h ↦ mem_skolemStep_iff.mpr (Or.inl h)

theorem skolemStep_subset {U R B : ZFSet.{u}} (hBU : B ⊆ U) : skolemStep U R B ⊆ U := by
  intro w hw
  rcases mem_skolemStep_iff.mp hw with hB | ⟨hU, _⟩
  · exact hBU hB
  · exact hU

/-- Finite `n`-step iterate of `skolemStep U R` starting from `A`. -/
noncomputable def skolemIter (U R A : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => A
  | n + 1 => skolemStep U R (skolemIter U R A n)

@[simp] theorem skolemIter_zero (U R A : ZFSet.{u}) : skolemIter U R A 0 = A := rfl

@[simp] theorem skolemIter_succ (U R A : ZFSet.{u}) (n : ℕ) :
    skolemIter U R A (n + 1) = skolemStep U R (skolemIter U R A n) := rfl

theorem skolemIter_mono {U R A : ZFSet.{u}} {m n : ℕ} (h : m ≤ n) :
    skolemIter U R A m ⊆ skolemIter U R A n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.le_succ_iff.mp h with hle | rfl
    · exact (ih hle).trans (subset_skolemStep _ _ _)
    · exact fun _ hx ↦ hx

theorem skolemIter_subset {U R A : ZFSet.{u}} (hAU : A ⊆ U) (n : ℕ) :
    skolemIter U R A n ⊆ U := by
  induction n with
  | zero => exact hAU
  | succ n ih => exact skolemStep_subset ih

/-- Full canonical `<_L`-Skolem hull `⋃_{n < ω} skolemIter U R A n` of `A` inside `(U, ∈)`. -/
noncomputable def skolemHull (U R A : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ n : ℕ, skolemIter U R A n

/-- Definitional unfolding of `ZFSet.skolemHull`. -/
theorem skolemHull_def (U R A : ZFSet.{u}) :
    skolemHull U R A = ⋃ n : ℕ, skolemIter U R A n := rfl

@[simp] theorem mem_skolemHull_iff {U R A x : ZFSet.{u}} :
    x ∈ skolemHull U R A ↔ ∃ n : ℕ, x ∈ skolemIter U R A n := by
  simp only [skolemHull_def, mem_iUnion]

theorem subset_skolemHull (U R A : ZFSet.{u}) : A ⊆ skolemHull U R A :=
  fun _ hx ↦ mem_skolemHull_iff.mpr ⟨0, hx⟩

theorem skolemHull_subset {U R A : ZFSet.{u}} (hAU : A ⊆ U) : skolemHull U R A ⊆ U := by
  intro x hx
  obtain ⟨n, hn⟩ := mem_skolemHull_iff.mp hx
  exact skolemIter_subset hAU n hn

private def IsFinSeqW' (w n u s : ZFSet.{u}) : Prop :=
  n ∈ w ∧ (∀ p ∈ s, ∃ k ∈ n, ∃ a ∈ u, p = pair k a) ∧
  (∀ k ∈ n, ∃ a ∈ u, pair k a ∈ s) ∧
  (∀ k a₁, pair k a₁ ∈ s → ∀ k' a₂, pair k' a₂ ∈ s → k = k' → a₁ = a₂)

private lemma isD0_isFinSeqW' :
    IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦ IsFinSeqW' (xs 0) (xs 1) (xs 2) (xs 3)) :=
  isD0_isFinSeq

private lemma isFinSeqW'_omega_iff {n u s : ZFSet.{u}} :
    IsFinSeqW' ZFSet.omega n u s ↔ IsFinSeq n u s := Iff.rfl

private def IsSkolemStepRel (U R w FA Q SA B B' : ZFSet.{u}) : Prop :=
  (∀ x ∈ B', x ∈ B ∨ (x ∈ U ∧ ∃ c ∈ FA, ∃ s ∈ Q, ∃ n ∈ w,
    IsFinSeqW' w n B s ∧
    (∃ s' ∈ Q, IsExt s n x s' ∧ pair c s' ∈ SA) ∧
    ∀ x' ∈ U, (∃ s' ∈ Q, IsExt s n x' s' ∧ pair c s' ∈ SA) →
      x' = x ∨ pair x x' ∈ R)) ∧
  (∀ x ∈ B, x ∈ B') ∧
  ∀ x ∈ U, (∃ c ∈ FA, ∃ s ∈ Q, ∃ n ∈ w,
    IsFinSeqW' w n B s ∧
    (∃ s' ∈ Q, IsExt s n x s' ∧ pair c s' ∈ SA) ∧
    ∀ x' ∈ U, (∃ s' ∈ Q, IsExt s n x' s' ∧ pair c s' ∈ SA) →
      x' = x ∨ pair x x' ∈ R) → x ∈ B'

private lemma isD0_skolemWitness :
    IsD0 8 (fun xs : Fin 8 → ZFSet.{u} ↦
      ∃ c ∈ xs 3, ∃ s ∈ xs 4, ∃ n ∈ xs 2,
        IsFinSeqW' (xs 2) n (xs 6) s ∧
        (∃ s' ∈ xs 4, IsExt s n (xs 7) s' ∧ pair c s' ∈ xs 5) ∧
        ∀ x' ∈ xs 0, (∃ s' ∈ xs 4, IsExt s n x' s' ∧ pair c s' ∈ xs 5) →
          x' = xs 7 ∨ pair (xs 7) x' ∈ xs 1) := by
  have hW : IsD0 6 (fun xs : Fin 6 → ZFSet.{u} ↦
      ∃ s' ∈ xs 0, IsExt (xs 1) (xs 2) (xs 3) s' ∧ pair (xs 4) s' ∈ xs 5) :=
    IsD0.bdEx 0 ((isD0_isExt.relabel ![2, 3, 4, 0]).and (isD0_pair_mem.relabel ![5, 0, 6]))
  exact IsD0.bdEx (n := 8) 3 <| IsD0.bdEx 5 <| IsD0.bdEx 4 <|
    (isD0_isFinSeqW'.relabel ![5, 0, 9, 1]).and <|
    (hW.relabel ![7, 1, 0, 10, 2, 8]).and <|
    IsD0.bdAll 3 ((hW.relabel ![8, 2, 1, 0, 3, 9]).imp
      ((IsD0.of_eq 0 11).or (isD0_pair_mem.relabel ![11, 0, 5])))

private lemma isD0_isSkolemStepRel :
    IsD0 8 (fun xs : Fin 8 → ZFSet.{u} ↦
      IsSkolemStepRel (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7)) :=
  (IsD0.bdAll 7 ((IsD0.of_mem 0 7).or
      ((IsD0.of_mem 0 1).and (isD0_skolemWitness.relabel ![1, 2, 3, 4, 5, 6, 7, 0])))).and <|
    (IsD0.bdAll 6 (IsD0.of_mem 0 8)).and <|
    IsD0.bdAll 0 ((isD0_skolemWitness.relabel ![1, 2, 3, 4, 5, 6, 7, 0]).imp (IsD0.of_mem 0 8))

private lemma isSkolemStepRel_iff {U R B B' : ZFSet.{u}} :
    IsSkolemStepRel U R ZFSet.omega formAll (finSeqs U) (satAll U) B B' ↔
      B' = skolemStep U R B := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    ext x; rw [mem_skolemStep_iff]
    exact ⟨fun hx ↦ h1 x hx, fun h ↦ h.elim (h2 x) (fun ⟨hxU, hw⟩ ↦ h3 x hxU hw)⟩
  · rintro rfl
    refine ⟨fun x hx ↦ mem_skolemStep_iff.mp hx, fun x hx ↦ mem_skolemStep_iff.mpr (Or.inl hx),
      fun x hxU hw ↦ mem_skolemStep_iff.mpr (Or.inr ⟨hxU, hw⟩)⟩

theorem skolemStep_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {U R B : ZFSet.{u}} (hUM : U ∈ M) (hRM : R ∈ M) (hBM : B ∈ M) :
    skolemStep U R B ∈ M := by
  have hw : ZFSet.omega ∈ M := omega_eq_toZFSet_omega0 ▸ hM.2.2 Ordinal.omega0
  have hFA := formAll_mem_of_isInnerModel hM
  have hQ := finSeqs_mem_of_isInnerModel hM hUM
  have hSA := satAll_mem_of_isInnerModel hM hUM
  have hP : IsD0 8 (fun xs : Fin 8 → ZFSet.{u} ↦
      ∃ c ∈ xs 4, ∃ s ∈ xs 5, ∃ n ∈ xs 3,
        IsFinSeqW' (xs 3) n (xs 7) s ∧
        (∃ s' ∈ xs 5, IsExt s n (xs 0) s' ∧ pair c s' ∈ xs 6) ∧
        ∀ x' ∈ xs 1, (∃ s' ∈ xs 5, IsExt s n x' s' ∧ pair c s' ∈ xs 6) →
          x' = xs 0 ∨ pair (xs 0) x' ∈ xs 2) :=
    isD0_skolemWitness.relabel ![1, 2, 3, 4, 5, 6, 7, 0]
  have hSep := hP.sep_mem_of_comprehension hM.isTransitiveClass hM.satisfiesComprehension hUM
    ![⟨U, hUM⟩, ⟨R, hRM⟩, ⟨ZFSet.omega, hw⟩, ⟨formAll, hFA⟩, ⟨finSeqs U, hQ⟩,
      ⟨satAll U, hSA⟩, ⟨B, hBM⟩]
  exact hM.isRudimentaryClosed.union_mem hBM hSep

private noncomputable def skolemPrefix (U R A : ZFSet.{u}) (k : ℕ) : ZFSet.{u} :=
  ⋃ j : Fin (k + 1), ({pair (natZF j.1) (skolemIter U R A j.1)} : ZFSet.{u})

private lemma mem_skolemPrefix_iff {U R A p : ZFSet.{u}} {k : ℕ} :
    p ∈ skolemPrefix U R A k ↔ ∃ j ≤ k, p = pair (natZF j) (skolemIter U R A j) := by
  simp only [skolemPrefix, mem_iUnion, mem_singleton]
  exact ⟨fun ⟨j, h⟩ ↦ ⟨j.1, Nat.lt_succ_iff.mp j.2, h⟩,
    fun ⟨j, hj, h⟩ ↦ ⟨⟨j, Nat.lt_succ_of_le hj⟩, h⟩⟩

private def IsSkolemPrefix (U R w FA Q SA A e n F : ZFSet.{u}) : Prop :=
  e = ∅ ∧ n ∈ w ∧
  (∀ p ∈ F, ∃ j v, p = pair j v ∧ (j ∈ n ∨ j = n)) ∧
  (∀ j ∈ insert n n, ∃ j' v, pair j' v ∈ F ∧ j' = j) ∧
  (∀ j₁ v₁, pair j₁ v₁ ∈ F → ∀ j₂ v₂, pair j₂ v₂ ∈ F → j₁ = j₂ → v₁ = v₂) ∧
  (∀ j v, pair j v ∈ F → j = e → v = A) ∧
  (∀ j v, pair j v ∈ F → ∀ k ∈ n, j = insert k k →
    ∀ k' v₀, pair k' v₀ ∈ F → k' = k → IsSkolemStepRel U R w FA Q SA v₀ v)

private lemma isD0_isSkolemPrefix :
    IsD0 10 (fun xs : Fin 10 → ZFSet.{u} ↦
      IsSkolemPrefix (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7) (xs 8) (xs 9)) := by
  have h0 : IsD0 10 (fun xs : Fin 10 → ZFSet.{u} ↦ xs 7 = ∅) := isD0_eq_empty.relabel ![7]
  have h1 : IsD0 10 (fun xs : Fin 10 → ZFSet.{u} ↦ xs 8 ∈ xs 2) := IsD0.of_mem 8 2
  have h2 : IsD0 10 (fun xs : Fin 10 → ZFSet.{u} ↦
      ∀ p ∈ xs 9, ∃ j v, p = pair j v ∧ (j ∈ xs 8 ∨ j = xs 8)) :=
    IsD0.bdAll 9 <| IsD0.bdEx_eq_pair 0 ((IsD0.of_mem 0 11).or (IsD0.of_eq 0 11))
  have h3 : IsD0 10 (fun xs : Fin 10 → ZFSet.{u} ↦
      ∀ j ∈ insert (xs 8) (xs 8), ∃ j' v, pair j' v ∈ xs 9 ∧ j' = j) :=
    IsD0.bdAll_insert_self 8 <| IsD0.bdEx_pair_mem 10 (IsD0.of_eq 0 2)
  have h4 : IsD0 10 (fun xs : Fin 10 → ZFSet.{u} ↦
      ∀ j₁ v₁, pair j₁ v₁ ∈ xs 9 → ∀ j₂ v₂, pair j₂ v₂ ∈ xs 9 → j₁ = j₂ → v₁ = v₂) :=
    IsD0.bdAll_pair_mem 9 <| IsD0.bdAll_pair_mem 11 ((IsD0.of_eq 2 0).imp (IsD0.of_eq 3 1))
  have h5 : IsD0 10 (fun xs : Fin 10 → ZFSet.{u} ↦
      ∀ j v, pair j v ∈ xs 9 → j = xs 7 → v = xs 6) :=
    IsD0.bdAll_pair_mem 9 ((IsD0.of_eq 0 9).imp (IsD0.of_eq 1 8))
  have h6 : IsD0 10 (fun xs : Fin 10 → ZFSet.{u} ↦
      ∀ j v, pair j v ∈ xs 9 → ∀ k ∈ xs 8, j = insert k k →
        ∀ k' v₀, pair k' v₀ ∈ xs 9 → k' = k →
          IsSkolemStepRel (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) v₀ v) :=
    IsD0.bdAll_pair_mem 9 <| IsD0.bdAll 10 <| (isD0_eq_insert.relabel ![1, 0, 0]).imp <|
      IsD0.bdAll_pair_mem 12 <| (IsD0.of_eq 0 2).imp <|
        isD0_isSkolemStepRel.relabel ![5, 6, 7, 8, 9, 10, 1, 4]
  exact h0.and (h1.and (h2.and (h3.and (h4.and (h5.and h6)))))

private lemma isSkolemPrefix_iff {U R A n F : ZFSet.{u}} :
    IsSkolemPrefix U R ZFSet.omega formAll (finSeqs U) (satAll U) A ∅ n F ↔
      ∃ k : ℕ, n = natZF k ∧ F = skolemPrefix U R A k := by
  constructor
  · rintro ⟨_, hn, hdom, htot, hfun, hzero, hsucc⟩
    obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp hn
    have hval : ∀ j ≤ k, pair (natZF j) (skolemIter U R A j) ∈ F := by
      intro j
      induction j with
      | zero =>
        intro _
        have h0in : natZF 0 ∈ insert (natZF k) (natZF k) := by
          rw [← natZF_succ, natZF_mem_natZF_iff]; exact Nat.zero_lt_succ k
        obtain ⟨j', v, hp, rfl⟩ := htot (natZF 0) h0in
        have hv : v = A := hzero _ _ hp natZF_zero
        exact hv ▸ hp
      | succ m ih =>
        intro hle
        have hmp := ih (Nat.le_of_succ_le hle)
        have hsin : natZF (m + 1) ∈ insert (natZF k) (natZF k) := by
          rw [← natZF_succ, natZF_mem_natZF_iff]; exact Nat.lt_succ_of_le hle
        obtain ⟨j', v, hp, rfl⟩ := htot (natZF (m + 1)) hsin
        have hmk : natZF m ∈ natZF k := natZF_mem_natZF_iff.mpr (Nat.lt_of_succ_le hle)
        have hst := hsucc _ _ hp _ hmk (natZF_succ m) _ _ hmp rfl
        have hv : v = skolemIter U R A (m + 1) := isSkolemStepRel_iff.mp hst
        exact hv ▸ hp
    refine ⟨k, rfl, ?_⟩
    ext p; rw [mem_skolemPrefix_iff]
    constructor
    · intro hp
      obtain ⟨j, v, rfl, hj⟩ := hdom p hp
      have hj' : j ∈ insert (natZF k) (natZF k) := mem_insert_iff.mpr hj.symm
      rw [← natZF_succ] at hj'
      obtain ⟨m, hmk, rfl⟩ := mem_natZF_iff.mp hj'
      exact ⟨m, Nat.lt_succ_iff.mp hmk, congrArg (pair (natZF m))
        (hfun _ v hp _ _ (hval m (Nat.lt_succ_iff.mp hmk)) rfl)⟩
    · rintro ⟨m, hmk, rfl⟩; exact hval m hmk
  · rintro ⟨k, rfl, rfl⟩
    refine ⟨rfl, natZF_mem_omega k, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨m, hmk, rfl⟩ := mem_skolemPrefix_iff.mp hp
      refine ⟨natZF m, _, rfl, ?_⟩
      have hm : natZF m ∈ insert (natZF k) (natZF k) := by
        rw [← natZF_succ, natZF_mem_natZF_iff]; exact Nat.lt_succ_of_le hmk
      exact (mem_insert_iff.mp hm).symm
    · intro j hj
      rw [← natZF_succ] at hj
      obtain ⟨m, hmk, rfl⟩ := mem_natZF_iff.mp hj
      exact ⟨natZF m, _, mem_skolemPrefix_iff.mpr ⟨m, Nat.lt_succ_iff.mp hmk, rfl⟩, rfl⟩
    · intro j₁ v₁ hp₁ j₂ v₂ hp₂ heq
      obtain ⟨m₁, _, h1⟩ := mem_skolemPrefix_iff.mp hp₁
      obtain ⟨m₂, _, h2⟩ := mem_skolemPrefix_iff.mp hp₂
      obtain ⟨rfl, rfl⟩ := pair_injective h1
      obtain ⟨rfl, rfl⟩ := pair_injective h2
      rw [natZF_injective heq]
    · intro j v hp hj
      obtain ⟨m, _, h1⟩ := mem_skolemPrefix_iff.mp hp
      obtain ⟨rfl, rfl⟩ := pair_injective h1
      have hm : m = 0 := natZF_injective (hj.trans natZF_zero.symm)
      subst hm; rfl
    · intro j v hp m' hm' hjeq m'' v₀ hp₀ hm''
      obtain ⟨m₁, _, h1⟩ := mem_skolemPrefix_iff.mp hp
      obtain ⟨rfl, rfl⟩ := pair_injective h1
      obtain ⟨m₀, _, h2⟩ := mem_skolemPrefix_iff.mp hp₀
      obtain ⟨rfl, rfl⟩ := pair_injective h2
      subst hm''
      have hm1 : m₁ = m₀ + 1 := natZF_injective (hjeq.trans (natZF_succ m₀).symm)
      subst hm1
      exact isSkolemStepRel_iff.mpr rfl

private lemma skolemPrefix_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {U R A : ZFSet.{u}} (hUM : U ∈ M) (hRM : R ∈ M) (hAM : A ∈ M) (k : ℕ) :
    skolemPrefix U R A k ∈ M ∧ skolemIter U R A k ∈ M := by
  have hrc := hM.isRudimentaryClosed
  induction k with
  | zero =>
    let e0 : ZFSet.{u} := pair (natZF 0) A
    have hEq : skolemPrefix U R A 0 = ({e0} : ZFSet.{u}) := by
      ext p; simp only [mem_skolemPrefix_iff, mem_singleton]
      exact ⟨fun ⟨j, hj, hp⟩ ↦ by obtain rfl := Nat.le_zero.mp hj; exact hp,
        fun hp ↦ ⟨0, le_rfl, hp⟩⟩
    have hn0 : natZF.{u} 0 ∈ M := natZF_def 0 ▸ hM.2.2 (0 : Ordinal.{u})
    exact ⟨hEq ▸ hrc.singleton_mem (hrc.pair_mem hn0 hAM), hAM⟩
  | succ k ih =>
    have hIt : skolemIter U R A (k + 1) ∈ M :=
      skolemStep_mem_of_isInnerModel hM hUM hRM ih.2
    let eS : ZFSet.{u} := pair (natZF (k + 1)) (skolemIter U R A (k + 1))
    have hEq : skolemPrefix U R A (k + 1) = skolemPrefix U R A k ∪ ({eS} : ZFSet.{u}) := by
      ext p; simp only [mem_skolemPrefix_iff, mem_union, mem_singleton]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.le_succ_iff.mp hj with hle | rfl
        · exact Or.inl ⟨j, hle, rfl⟩
        · exact Or.inr rfl
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, Nat.le_succ_of_le hj, rfl⟩
        · exact ⟨k + 1, le_rfl, rfl⟩
    have hnS : natZF.{u} (k + 1) ∈ M := natZF_def (k + 1) ▸ hM.2.2 ((k + 1 : ℕ) : Ordinal.{u})
    exact ⟨hEq ▸ hrc.union_mem ih.1 (hrc.singleton_mem (hrc.pair_mem hnS hIt)), hIt⟩

/-- The indexed sequence `⋃_{k < ω} {(natZF k, skolemIter U R A k)}` belongs to any inner model
containing `U`, `R`, `A`. -/
theorem skolemSeq_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {U R A : ZFSet.{u}} (hUM : U ∈ M) (hRM : R ∈ M) (hAM : A ∈ M) :
    (⋃ k : ℕ, ({pair (natZF k) (skolemIter U R A k)} : ZFSet.{u})) ∈ M := by
  have hw : ZFSet.omega ∈ M := omega_eq_toZFSet_omega0 ▸ hM.2.2 Ordinal.omega0
  have hFA := formAll_mem_of_isInnerModel hM
  have hQ := finSeqs_mem_of_isInnerModel hM hUM
  have hSA := satAll_mem_of_isInnerModel hM hUM
  have he := hM.isRudimentaryClosed.empty_mem
  have hP : IsD0 10 (fun xs : Fin 10 → ZFSet.{u} ↦
      IsSkolemPrefix (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7) (xs 8) (xs 9) (xs 0) (xs 1)) :=
    isD0_isSkolemPrefix.relabel ![2, 3, 4, 5, 6, 7, 8, 9, 0, 1]
  obtain ⟨S, hSM, hS⟩ := hP.replacement_mem hM hw
      ![⟨U, hUM⟩, ⟨R, hRM⟩, ⟨ZFSet.omega, hw⟩, ⟨formAll, hFA⟩, ⟨finSeqs U, hQ⟩,
        ⟨satAll U, hSA⟩, ⟨A, hAM⟩, ⟨∅, he⟩] fun n hn ↦ by
    obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp hn
    refine ⟨skolemPrefix U R A k,
      ⟨(skolemPrefix_mem_of_isInnerModel hM hUM hRM hAM k).1,
        isSkolemPrefix_iff.mpr ⟨k, rfl, rfl⟩⟩, ?_⟩
    rintro F ⟨_, hF⟩
    change IsSkolemPrefix U R ZFSet.omega formAll (finSeqs U) (satAll U) A ∅ (natZF k) F at hF
    obtain ⟨k', hk', hFeq⟩ := isSkolemPrefix_iff.mp hF
    rw [hFeq, natZF_injective hk']
  have hEq : (⋃ k : ℕ, ({pair (natZF k) (skolemIter U R A k)} : ZFSet.{u})) = ⋃₀ S := by
    ext p; simp only [mem_iUnion, mem_singleton, mem_sUnion]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨skolemPrefix U R A k, (hS _).mpr
        ⟨(skolemPrefix_mem_of_isInnerModel hM hUM hRM hAM k).1, natZF k, natZF_mem_omega k,
          isSkolemPrefix_iff.mpr ⟨k, rfl, rfl⟩⟩,
        mem_skolemPrefix_iff.mpr ⟨k, le_rfl, rfl⟩⟩
    · rintro ⟨F, hFS, hpF⟩
      obtain ⟨_, n, _, hF⟩ := (hS F).mp hFS
      change IsSkolemPrefix U R ZFSet.omega formAll (finSeqs U) (satAll U) A ∅ n F at hF
      obtain ⟨k, _, hFeq⟩ := isSkolemPrefix_iff.mp hF
      rw [hFeq] at hpF
      obtain ⟨j, _, rfl⟩ := mem_skolemPrefix_iff.mp hpF
      exact ⟨j, rfl⟩
  exact hEq ▸ hM.isRudimentaryClosed.sUnion_mem hSM

/-- The full `<_L`-Skolem hull `skolemHull U R A` belongs to any inner model containing `U`,
`R`, `A`. -/
theorem skolemHull_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {U R A : ZFSet.{u}} (hUM : U ∈ M) (hRM : R ∈ M) (hAM : A ∈ M) :
    skolemHull U R A ∈ M := by
  let Seq := ⋃ k : ℕ, ({pair (natZF k) (skolemIter U R A k)} : ZFSet.{u})
  have hSeqM : Seq ∈ M := skolemSeq_mem_of_isInnerModel hM hUM hRM hAM
  have hEq : skolemHull U R A = ⋃₀ (zfRan Seq) := by
    ext x; simp only [mem_skolemHull_iff, mem_sUnion, mem_zfRan_iff, Seq, mem_iUnion, mem_singleton]
    constructor
    · rintro ⟨k, hx⟩; exact ⟨skolemIter U R A k, ⟨natZF k, k, rfl⟩, hx⟩
    · rintro ⟨B, ⟨_, k, hpair⟩, hx⟩
      obtain ⟨_, rfl⟩ := pair_injective hpair
      exact ⟨k, hx⟩
  exact hEq ▸ hM.isRudimentaryClosed.sUnion_mem (zfRan_mem_of_isInnerModel hM hSeqM)

/-- **Tarski–Vaught theorem for `skolemHull`**: if `R` strictly well-orders `U` and `A ⊆ U`, then
`H := skolemHull U R A` is a full first-order elementary substructure of `(U, ∈)`. -/
theorem skolemHull_isElementary {U R A : ZFSet.{u}} (hAU : A ⊆ U)
    (hwo : IsWellOrder U (fun x y : U ↦ pair x.1 y.1 ∈ R)) :
    let H := skolemHull U R A
    ∀ {k : ℕ} (φ : Language.set.BoundedFormula Empty k) (xs : Fin k → (H : ZFClass.{u})),
      φ.Realize Empty.elim xs ↔
        φ.Realize Empty.elim
          (fun i ↦ (⟨(xs i).1, skolemHull_subset hAU (xs i).2⟩ : (U : ZFClass.{u}))) := by
  intro H k φ
  have hHU : H ⊆ U := skolemHull_subset hAU
  induction φ with
  | falsum => intro _; rfl
  | equal t₁ t₂ =>
    intro xs
    cases t₁ with
    | var v₁ =>
      cases v₁ with
      | inl e => exact e.elim
      | inr i₁ =>
        cases t₂ with
        | var v₂ =>
          cases v₂ with
          | inl e => exact e.elim
          | inr i₂ =>
            simp only [BoundedFormula.Realize, Term.realize, Sum.elim_inr]
            exact ⟨fun h ↦ Subtype.ext (by rw [h]),
              fun h ↦ Subtype.ext (Subtype.mk.inj h)⟩
        | func f _ => exact f.elim
    | func f _ => exact f.elim
  | rel r ts =>
    intro xs
    cases r
    have ht : ∀ (t : Language.set.Term (Empty ⊕ Fin _)),
        (t.realize (Sum.elim Empty.elim xs)).1 =
          (t.realize (Sum.elim Empty.elim
            (fun i ↦ (⟨(xs i).1, hHU (xs i).2⟩ : (U : ZFClass.{u}))))).1 := by
      intro t
      cases t with
      | var v =>
        cases v with
        | inl e => exact e.elim
        | inr i => rfl
      | func f _ => exact f.elim
    simp only [BoundedFormula.Realize, Structure.RelMap, Subrel]
    change (Term.realize (Sum.elim Empty.elim xs) (ts 0)).1 ∈
        (Term.realize (Sum.elim Empty.elim xs) (ts 1)).1 ↔
      (Term.realize (Sum.elim Empty.elim
        (fun i ↦ (⟨(xs i).1, hHU (xs i).2⟩ : (U : ZFClass.{u})))) (ts 0)).1 ∈
      (Term.realize (Sum.elim Empty.elim
        (fun i ↦ (⟨(xs i).1, hHU (xs i).2⟩ : (U : ZFClass.{u})))) (ts 1)).1
    rw [ht (ts 0), ht (ts 1)]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs
    simp only [BoundedFormula.realize_imp]
    exact imp_congr (ih₁ xs) (ih₂ xs)
  | @all k ψ ih =>
    intro xs
    have hsnoc : ∀ (a : (H : ZFClass.{u})),
        let ys : Fin (k + 1) → (H : ZFClass.{u}) := Fin.snoc xs a
        (fun i : Fin (k + 1) ↦ (⟨(ys i).1, hHU (ys i).2⟩ : (U : ZFClass.{u}))) =
        Fin.snoc (fun i ↦ (⟨(xs i).1, hHU (xs i).2⟩ : (U : ZFClass.{u})))
          ⟨a.1, hHU a.2⟩ := fun a ↦ by
      ext i
      cases i using Fin.lastCases with
      | last => simp [Fin.snoc_last]
      | cast j => simp [Fin.snoc_castSucc]
    simp only [BoundedFormula.realize_all]
    constructor
    · intro hall y
      by_contra hnot
      have hexm : ∃ m : ℕ, ∀ i : Fin k, (xs i).1 ∈ skolemIter U R A m := by
        have hstep : ∀ (j : ℕ) (hj : j ≤ k),
            ∃ m : ℕ, ∀ i : Fin k, i.1 < j → (xs i).1 ∈ skolemIter U R A m := by
          intro j
          induction j with
          | zero => intro _; exact ⟨0, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
          | succ j ihj =>
            intro hj
            obtain ⟨m₁, hm₁⟩ := ihj (Nat.le_of_succ_le hj)
            obtain ⟨m₂, hm₂⟩ := mem_skolemHull_iff.mp (xs ⟨j, hj⟩).2
            refine ⟨max m₁ m₂, fun i hi ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · exact skolemIter_mono (le_max_left m₁ m₂) (hm₁ i hlt)
            · have hiEq : i = ⟨j, hj⟩ := Fin.ext heq
              exact hiEq ▸ skolemIter_mono (le_max_right m₁ m₂) hm₂
        obtain ⟨m, hm⟩ := hstep k le_rfl
        exact ⟨m, fun i ↦ hm i i.2⟩
      obtain ⟨m, hm⟩ := hexm
      let ps : Fin k → (U : ZFClass.{u}) := fun i ↦ ⟨(xs i).1, hHU (xs i).2⟩
      let S : Set U := {w : U | ¬ ψ.Realize Empty.elim (Fin.snoc ps w)}
      have hSne : S.Nonempty := ⟨y, hnot⟩
      obtain ⟨w₀, hw₀S, hw₀min⟩ := hwo.wf.has_min S hSne
      have hw₀Step : w₀.1 ∈ skolemIter U R A (m + 1) := by
        rw [skolemIter_succ, mem_skolemStep_iff]
        refine Or.inr ⟨w₀.2, codeBF ψ.not, codeBF_mem_formAll ψ.not,
          encodeTuple ps, encodeTuple_mem_finSeqs ps, natZF k, natZF_mem_omega k, ?_, ?_, ?_⟩
        · have hfin := isFinSeq_encodeTuple ps
          refine ⟨natZF_mem_omega k, fun p hp ↦ ?_, fun i hi ↦ ?_, hfin.2.2.2⟩
          · obtain ⟨j, rfl⟩ := (mem_encodeTuple_iff ps).mp hp
            exact ⟨natZF j.1, natZF_mem_natZF_iff.mpr j.2, (ps j).1, hm j, rfl⟩
          · obtain ⟨j, hjk, rfl⟩ := mem_natZF_iff.mp hi
            exact ⟨(ps ⟨j, hjk⟩).1, hm ⟨j, hjk⟩,
              (mem_encodeTuple_iff ps).mpr ⟨⟨j, hjk⟩, rfl⟩⟩
        · refine ⟨encodeTuple (Fin.snoc ps w₀), encodeTuple_mem_finSeqs _,
            isExt_iff.mpr (encodeTuple_snoc ps w₀), ?_⟩
          rw [← realize_iff_codeBF_mem_satAll ψ.not (Fin.snoc ps w₀), BoundedFormula.realize_not]
          exact hw₀S
        · intro w' hw'U ⟨s', _, hext, hsat⟩
          have hs'Eq : s' = encodeTuple (Fin.snoc ps ⟨w', hw'U⟩) :=
            (isExt_iff.mp hext).trans (encodeTuple_snoc ps ⟨w', hw'U⟩).symm
          rw [hs'Eq, ← realize_iff_codeBF_mem_satAll ψ.not (Fin.snoc ps ⟨w', hw'U⟩),
            BoundedFormula.realize_not] at hsat
          by_contra hnor
          push Not at hnor
          have hlt : pair w' w₀.1 ∈ R := by
            by_contra hnotlt
            have hEq := hwo.trichotomous w₀ ⟨w', hw'U⟩ hnor.2 hnotlt
            exact hnor.1 (Subtype.mk.inj hEq).symm
          exact hw₀min ⟨w', hw'U⟩ hsat hlt
      have hw₀H : w₀.1 ∈ H := mem_skolemHull_iff.mpr ⟨m + 1, hw₀Step⟩
      have hgood := (ih (Fin.snoc xs ⟨w₀.1, hw₀H⟩)).mp (hall ⟨w₀.1, hw₀H⟩)
      rw [hsnoc ⟨w₀.1, hw₀H⟩] at hgood
      exact hw₀S hgood
    · intro hall a
      have h1 := hall ⟨a.1, hHU a.2⟩
      rw [← hsnoc a] at h1
      exact (ih (Fin.snoc xs a)).mpr h1

/-! ### 3. Mostowski Collapse of Elementary Substructures of `jensen θ` -/

private lemma realize_cast_set {A B : ZFSet.{u}} (hAB : A = B) {k : ℕ}
    (φ : Language.set.BoundedFormula Empty k) (xs : Fin k → (A : ZFClass.{u})) :
    φ.Realize Empty.elim xs ↔
      φ.Realize Empty.elim (fun i ↦ (⟨(xs i).1, hAB ▸ (xs i).2⟩ : (B : ZFClass.{u}))) := by
  subst hAB; rfl

/-- Collapsing any elementary substructure `H ⊆ jensen θ` (`0 < θ`) via Mostowski collapse and
Jensen Condensation yields a unique `β ≤ θ` and an `∈`-isomorphism `π : jensen β → H` which is
elementary into `jensen θ`, fixes every element of any transitive `T ⊆ H` and every `X ∈ H` with
`X ⊆ T`, and is an order-isomorphism between `sOrder (ω * β)` and `sOrder (ω * θ)|_H`. -/
theorem exists_jensen_iso_of_elementary_subset {θ : Ordinal.{u}} (hθ : 0 < θ)
    {H : ZFSet.{u}} (hHU : H ⊆ jensen θ)
    (helem : ∀ {k : ℕ} (φ : Language.set.BoundedFormula Empty k) (xs : Fin k → (H : ZFClass.{u})),
      φ.Realize Empty.elim xs ↔
        φ.Realize Empty.elim (fun i ↦ (⟨(xs i).1, hHU (xs i).2⟩ : (jensen θ : ZFClass.{u})))) :
    ∃ (β : Ordinal.{u}) (π : ZFSet.{u} → ZFSet.{u}) (hmap : ∀ x ∈ jensen β, π x ∈ H),
      0 < β ∧ β ≤ θ ∧
      (∀ y ∈ H, ∃ x ∈ jensen β, π x = y) ∧
      (∀ x₁ ∈ jensen β, ∀ x₂ ∈ jensen β, π x₁ = π x₂ → x₁ = x₂) ∧
      (∀ x₁ ∈ jensen β, ∀ x₂ ∈ jensen β, x₁ ∈ x₂ ↔ π x₁ ∈ π x₂) ∧
      (∀ (T : ZFSet.{u}), T.IsTransitive → T ⊆ H →
        (∀ t ∈ T, t ∈ jensen β ∧ π t = t) ∧
        ∀ X ∈ H, X ⊆ T → X ∈ jensen β ∧ π X = X) ∧
      (∀ x₁ ∈ jensen β, ∀ x₂ ∈ jensen β,
        pair x₁ x₂ ∈ sOrder (Ordinal.omega0 * β) ↔
          pair (π x₁) (π x₂) ∈ sOrder (Ordinal.omega0 * θ)) ∧
      ∀ {k : ℕ} (φ : Language.set.BoundedFormula Empty k) (xs : Fin k → (jensen β : ZFClass.{u})),
        φ.Realize Empty.elim xs ↔
          φ.Realize Empty.elim
            (fun i ↦ (⟨π (xs i).1, hHU (hmap _ (xs i).2)⟩ : (jensen θ : ZFClass.{u}))) := by
  classical
  let HType : Type (u + 1) := ↥(H : ZFClass.{u})
  let r : HType → HType → Prop := Subrel (· ∈ ·) (· ∈ H)
  have hwf : WellFounded r :=
    wellFounded_of_rel_imp_mem (f := fun x : HType ↦ x.1) fun _ _ h ↦ h
  have hsmall : Small.{u} HType := ZFSet.small_coe H
  have hsmall_pred : ∀ a : HType, Small.{u} {b : HType // r b a} :=
    small_predecessors_of_injective_of_rel_imp_mem Subtype.val_injective fun _ _ h ↦ h
  have hext : Relation.IsExtensional r := by
    refine Relation.isExtensional_iff.mpr fun a b hab ↦ ?_
    let mem0 : Language.set.BoundedFormula Empty 3 :=
      Term.bdMem (Term.var (Sum.inr 2)) (Term.var (Sum.inr 0))
    let mem1 : Language.set.BoundedFormula Empty 3 :=
      Term.bdMem (Term.var (Sum.inr 2)) (Term.var (Sum.inr 1))
    let φExt : Language.set.BoundedFormula Empty 2 :=
      (mem0.iff mem1).all.imp (Term.var (Sum.inr 0) =' Term.var (Sum.inr 1))
    have hJ : φExt.Realize (M := (jensen θ : ZFClass.{u})) Empty.elim
        ![⟨a.1, hHU a.2⟩, ⟨b.1, hHU b.2⟩] := by
      simp only [φExt, mem0, mem1, Term.realize_bdMem, BoundedFormula.realize_iff,
        BoundedFormula.realize_bdEqual, BoundedFormula.Realize, Term.realize, Sum.elim_inr]
      intro hall
      apply Subtype.ext
      ext z
      constructor
      · intro hza
        exact (hall ⟨z, (isTransitive_jensen θ).mem_trans hza (hHU a.2)⟩).mp hza
      · intro hzb
        exact (hall ⟨z, (isTransitive_jensen θ).mem_trans hzb (hHU b.2)⟩).mpr hzb
    let xs2 : Fin 2 → (H : ZFClass.{u}) := ![a, b]
    have hH := (helem φExt xs2).mpr (by
      have hfe : (fun i : Fin 2 ↦ (⟨(xs2 i).1, hHU (xs2 i).2⟩ :
          (jensen θ : ZFClass.{u}))) = ![⟨a.1, hHU a.2⟩, ⟨b.1, hHU b.2⟩] :=
        funext fun i ↦ match i with | 0 | 1 => rfl
      rwa [hfe])
    simp only [φExt, mem0, mem1, Term.realize_bdMem, xs2, BoundedFormula.realize_iff,
      BoundedFormula.realize_bdEqual, BoundedFormula.Realize, Term.realize, Sum.elim_inr] at hH
    exact hH hab
  let M : ZFSet.{u} := @mostowskiCollapseSet.{u, u + 1} HType r hwf hsmall
  have hMtr : M.IsTransitive := @isTransitive_mostowskiCollapseSet HType r hwf hsmall
  let iso := @mostowskiCollapseSetLanguageEquiv.{u, u + 1} HType r hwf hsmall hext
  let π : ZFSet.{u} → ZFSet.{u} := fun z ↦
    if hz : z ∈ M then (iso.symm ⟨z, hz⟩).1 else ∅
  have hπM : ∀ x ∈ M, π x ∈ H := fun x hx ↦ by
    simp only [π, hx, ↓reduceDIte]
    exact (iso.symm ⟨x, hx⟩).2
  have hπ_elem : ∀ {k : ℕ} (φ : Language.set.BoundedFormula Empty k)
      (xs : Fin k → (M : ZFClass.{u})),
      φ.Realize Empty.elim xs ↔
        φ.Realize Empty.elim
          (fun i ↦ (⟨π (xs i).1, hHU (hπM _ (xs i).2)⟩ : (jensen θ : ZFClass.{u}))) := by
    intro k φ xs
    have hiso : φ.Realize Empty.elim xs ↔
        φ.Realize (M := HType) (iso.symm ∘ Empty.elim) (iso.symm ∘ xs) := by
      exact (FirstOrder.Language.StrongHomClass.realize_boundedFormula iso.symm φ).symm
    have he1 : (iso.symm ∘ (Empty.elim : Empty → (M : ZFClass.{u}))) = Empty.elim :=
      funext fun e ↦ e.elim
    rw [he1] at hiso
    have hHtoJ := helem φ (iso.symm ∘ xs)
    have hval : (fun i ↦ (⟨((iso.symm ∘ xs) i).1, hHU ((iso.symm ∘ xs) i).2⟩ :
        (jensen θ : ZFClass.{u}))) =
        (fun i ↦ (⟨π (xs i).1, hHU (hπM _ (xs i).2)⟩ : (jensen θ : ZFClass.{u}))) := by
      funext i
      apply Subtype.ext
      have hmi : (xs i).1 ∈ M := (xs i).2
      dsimp only [Function.comp_apply, π]
      simp only [hmi, ↓reduceDIte]
      rfl
    rw [hval] at hHtoJ
    exact hiso.trans hHtoJ
  obtain ⟨β, ⟨hβθ, hMeq⟩, _⟩ := jensen_condensation_aux hθ hMtr
    (fun x hx ↦ hHU (hπM x hx)) (fun _ φ xs _ ↦ hπ_elem φ xs)
  have hβpos : 0 < β := by
    by_contra h0
    have hβ0 : β = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hMe : M = ∅ := hMeq.trans (hβ0 ▸ jensen_zero)
    have h0J : (∅ : ZFSet.{u}) ∈ jensen θ :=
      Ordinal.toZFSet_zero ▸ toZFSet_mem_jensen_iff.mpr
        (Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hθ).pos
    obtain ⟨θe, hθeD0, hθeR⟩ := (isD0_eq_empty.{u}).toBoundedFormula
    have hJex : θe.ex.Realize (M := (jensen θ : ZFClass.{u})) Empty.elim Fin.elim0 := by
      rw [BoundedFormula.realize_ex]
      refine ⟨⟨∅, h0J⟩, ?_⟩
      let ys : Fin 1 → (jensen θ : ZFClass.{u}) := Fin.snoc Fin.elim0 ⟨∅, h0J⟩
      have habs := hθeD0.realize_subtype_iff
        (ZFClass.isTransitiveClass_coe_iff.mpr (isTransitive_jensen θ)) Empty.elim ys
      have hv1 : Subtype.val ∘ (Empty.elim : Empty → (jensen θ : ZFClass.{u})) = Empty.elim :=
        funext fun e ↦ e.elim
      have hv2 : Subtype.val ∘ ys = ![∅] := funext fun i ↦ match i with | 0 => rfl
      rw [hv1, hv2, ← hθeR] at habs
      exact habs.mp rfl
    let xs0 : Fin 0 → (H : ZFClass.{u}) := Fin.elim0
    have hHex := (helem θe.ex xs0).mpr (by
      have hfe : (fun i : Fin 0 ↦ (⟨(xs0 i).1, hHU (xs0 i).2⟩ :
          (jensen θ : ZFClass.{u}))) = Fin.elim0 := funext fun i ↦ i.elim0
      rwa [hfe])
    rw [BoundedFormula.realize_ex] at hHex
    obtain ⟨a, _⟩ := hHex
    have haM : @mostowskiCollapse.{u, u + 1} HType r hwf hsmall_pred a ∈ M :=
      @mostowskiCollapse_mem_mostowskiCollapseSet HType r hwf hsmall a
    exact notMem_empty _ (hMe ▸ haM)
  have hmap : ∀ x ∈ jensen β, π x ∈ H := fun x hx ↦ hπM x (hMeq.symm ▸ hx)
  refine ⟨β, π, hmap, hβpos, hβθ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hyH
    let c : ZFSet.{u} := @mostowskiCollapse.{u, u + 1} HType r hwf hsmall_pred ⟨y, hyH⟩
    have hcM : c ∈ M := @mostowskiCollapse_mem_mostowskiCollapseSet HType r hwf hsmall ⟨y, hyH⟩
    refine ⟨c, hMeq ▸ hcM, ?_⟩
    simp only [π, hcM, ↓reduceDIte]
    have h1 := @mostowskiCollapseSetLanguageEquiv_symm_apply HType r hwf hsmall hext ⟨y, hyH⟩ hcM
    exact congrArg Subtype.val h1
  · intro x₁ hx₁ x₂ hx₂ heq
    have hm₁ : x₁ ∈ M := hMeq.symm ▸ hx₁
    have hm₂ : x₂ ∈ M := hMeq.symm ▸ hx₂
    simp only [π, hm₁, hm₂, ↓reduceDIte] at heq
    have hsub : iso.symm ⟨x₁, hm₁⟩ = iso.symm ⟨x₂, hm₂⟩ := Subtype.ext heq
    exact Subtype.mk.inj (iso.symm.injective hsub)
  · intro x₁ hx₁ x₂ hx₂
    have hm₁ : x₁ ∈ M := hMeq.symm ▸ hx₁
    have hm₂ : x₂ ∈ M := hMeq.symm ▸ hx₂
    let φm : Language.set.BoundedFormula Empty 2 :=
      Term.bdMem (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))
    let xs : Fin 2 → (M : ZFClass.{u}) := ![⟨x₁, hm₁⟩, ⟨x₂, hm₂⟩]
    have h1 := hπ_elem φm xs
    simpa [φm, xs, Term.realize_bdMem] using h1
  · intro T hTtr hTH
    have hfixT : ∀ (t : ZFSet.{u}) (htT : t ∈ T),
        @mostowskiCollapse.{u, u + 1} HType r hwf hsmall_pred ⟨t, hTH htT⟩ = t := by
      intro t
      induction h : t.rank using WellFoundedLT.induction generalizing t with
      | ind rk ih =>
        intro htT
        ext z
        rw [@mem_mostowskiCollapse_iff HType r hwf hsmall_pred]
        constructor
        · rintro ⟨a, hat, rfl⟩
          have haT : a.1 ∈ T := hTtr.mem_trans hat htT
          have heq := ih a.1.rank (h ▸ rank_lt_of_mem hat) a.1 rfl haT
          exact heq.symm ▸ hat
        · intro hzt
          have hzT : z ∈ T := hTtr.mem_trans hzt htT
          exact ⟨⟨z, hTH hzT⟩, hzt, ih z.rank (h ▸ rank_lt_of_mem hzt) z rfl hzT⟩
    have hTpart : ∀ t ∈ T, t ∈ jensen β ∧ π t = t := fun t htT ↦ by
      have hc : @mostowskiCollapse.{u, u + 1} HType r hwf hsmall_pred ⟨t, hTH htT⟩ = t :=
        hfixT t htT
      have htM : t ∈ M :=
        hc ▸ @mostowskiCollapse_mem_mostowskiCollapseSet HType r hwf hsmall ⟨t, hTH htT⟩
      refine ⟨hMeq ▸ htM, ?_⟩
      simp only [π, htM, ↓reduceDIte]
      have h1 := @mostowskiCollapseSetLanguageEquiv_symm_apply HType r hwf hsmall hext
        ⟨t, hTH htT⟩ (hc.symm ▸ htM)
      have h2 : iso.symm ⟨t, htM⟩ = ⟨t, hTH htT⟩ := by
        convert h1 using 2
        exact Subtype.ext hc.symm
      exact congrArg Subtype.val h2
    refine ⟨hTpart, fun X hXH hXT ↦ ?_⟩
    have hXc : @mostowskiCollapse.{u, u + 1} HType r hwf hsmall_pred ⟨X, hXH⟩ = X := by
      ext z
      rw [@mem_mostowskiCollapse_iff HType r hwf hsmall_pred]
      constructor
      · rintro ⟨a, haX, rfl⟩
        have haT : a.1 ∈ T := hXT haX
        exact (hfixT a.1 haT).symm ▸ haX
      · intro hzX
        have hzT : z ∈ T := hXT hzX
        exact ⟨⟨z, hTH hzT⟩, hzX, hfixT z hzT⟩
    have hXM : X ∈ M :=
      hXc ▸ @mostowskiCollapse_mem_mostowskiCollapseSet HType r hwf hsmall ⟨X, hXH⟩
    refine ⟨hMeq ▸ hXM, ?_⟩
    simp only [π, hXM, ↓reduceDIte]
    have h1 := @mostowskiCollapseSetLanguageEquiv_symm_apply HType r hwf hsmall hext
      ⟨X, hXH⟩ (hXc.symm ▸ hXM)
    have h2 : iso.symm ⟨X, hXM⟩ = ⟨X, hXH⟩ := by
      convert h1 using 2
      exact Subtype.ext hXc.symm
    exact congrArg Subtype.val h2
  · intro x₁ hx₁ x₂ hx₂
    rw [← realize_phiGlobalWL_jensen_iff hβpos ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩,
      ← realize_phiGlobalWL_jensen_iff hθ ⟨π x₁, hHU (hmap x₁ hx₁)⟩ ⟨π x₂, hHU (hmap x₂ hx₂)⟩]
    have hm₁ : x₁ ∈ M := hMeq.symm ▸ hx₁
    have hm₂ : x₂ ∈ M := hMeq.symm ▸ hx₂
    let xsB : Fin 2 → (jensen β : ZFClass.{u}) := ![⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩]
    have hL := realize_cast_set hMeq.symm phiGlobalWL.{u} xsB
    have h1 := hπ_elem phiGlobalWL.{u}
      (fun i ↦ (⟨(xsB i).1, hMeq.symm ▸ (xsB i).2⟩ : (M : ZFClass.{u})))
    have hR : (fun i : Fin 2 ↦ (⟨π (xsB i).1, hHU (hπM _ (hMeq.symm ▸ (xsB i).2))⟩ :
          (jensen θ : ZFClass.{u}))) =
        ![⟨π x₁, hHU (hmap x₁ hx₁)⟩, ⟨π x₂, hHU (hmap x₂ hx₂)⟩] :=
      funext fun i ↦ match i with | 0 | 1 => rfl
    rw [hR] at h1
    exact hL.trans h1
  · intro k φ xs
    have hL := realize_cast_set hMeq.symm φ xs
    have h1 := hπ_elem φ (fun i ↦ (⟨(xs i).1, hMeq.symm ▸ (xs i).2⟩ : (M : ZFClass.{u})))
    exact hL.trans h1

end ZFSet
