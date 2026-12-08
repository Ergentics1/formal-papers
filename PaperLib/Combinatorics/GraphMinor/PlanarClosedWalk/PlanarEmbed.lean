module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarAccess

/-!
# Finite Planar Map Surgery and Local-Planarity Criterion

This module provides finite planar map construction primitives (empty graphs, disjoint unions,
bridge and chord addition, edge deletion and isolated-vertex restriction preserving local
rotations) and proves the **Master Local-Planarity Theorem**
(`SimpleGraph.isLocalPlanarScheme_and_isWagnerPlanar_of_finite_embed`): if every finite subset of a
connected locally finite graph `(H, R)` embeds into a finite genus-0 planar map preserving edges on
`F` and full neighborhoods and `R.rot` at interior vertices of `F`, then `H` is both Wagner-planar
and locally planar with rotation scheme `R`.

## Main declarations

* `SimpleGraph.botRot`, `SimpleGraph.sumGraph`, `SimpleGraph.sumRot`,
  `SimpleGraph.isPlanarMap_sum`: empty graphs and disjoint unions of finite planar maps.
* `SimpleGraph.isPlanarMap_of_deleteEdgeDart_bridge`,
  `SimpleGraph.isPlanarMap_of_deleteEdgeDart_chord`: adding a bridge or face-splitting chord.
* `SimpleGraph.exists_isPlanarMap_deleteEdges_outside`,
  `SimpleGraph.isPlanarMap_induce_of_isolated_compl`: restricting a finite planar map to an induced
  subgraph while preserving local rotations.
* `SimpleGraph.isLocalPlanarScheme_and_isWagnerPlanar_of_finite_embed`: Master Local-Planarity
  Theorem deducing both `IsLocalPlanarScheme` and `IsWagnerPlanar` from finite local planar
  realizability.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Empty Maps, Disjoint Unions, Deletion, and Restriction -/

section BasicPlanarOps

variable {U U₁ U₂ : Type*}

/-- Canonical rotation system on the empty graph `⊥`. -/
def botRot (U : Type*) : (⊥ : SimpleGraph U).RotationScheme where
  rot := 1
  fst_rot d := d.adj.elim
  sameCycle_of_fst_eq {d₁} _ := d₁.adj.elim

/-- Disjoint union of two simple graphs on `U₁ ⊕ U₂`. -/
def sumGraph (M₁ : SimpleGraph U₁) (M₂ : SimpleGraph U₂) : SimpleGraph (U₁ ⊕ U₂) where
  Adj
    | .inl a, .inl b => M₁.Adj a b
    | .inr a, .inr b => M₂.Adj a b
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with a | a <;> rcases y with b | b
    · exact h.symm
    · exact h.elim
    · exact h.elim
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases x with a | a
    · exact M₁.loopless.irrefl a h
    · exact M₂.loopless.irrefl a h⟩

@[simp] lemma sumGraph_adj_inl_inl (M₁ : SimpleGraph U₁) (M₂ : SimpleGraph U₂) (a b : U₁) :
    (sumGraph M₁ M₂).Adj (.inl a) (.inl b) ↔ M₁.Adj a b := Iff.rfl

@[simp] lemma sumGraph_adj_inr_inr (M₁ : SimpleGraph U₁) (M₂ : SimpleGraph U₂) (a b : U₂) :
    (sumGraph M₁ M₂).Adj (.inr a) (.inr b) ↔ M₂.Adj a b := Iff.rfl

@[simp] lemma sumGraph_adj_inl_inr (M₁ : SimpleGraph U₁) (M₂ : SimpleGraph U₂) (a : U₁) (b : U₂) :
    ¬ (sumGraph M₁ M₂).Adj (.inl a) (.inr b) := id

@[simp] lemma sumGraph_adj_inr_inl (M₁ : SimpleGraph U₁) (M₂ : SimpleGraph U₂) (a : U₂) (b : U₁) :
    ¬ (sumGraph M₁ M₂).Adj (.inr a) (.inl b) := id

/-- Equivalence between darts of `sumGraph M₁ M₂` and `M₁.Dart ⊕ M₂.Dart`. -/
def sumGraphDartEquiv (M₁ : SimpleGraph U₁) (M₂ : SimpleGraph U₂) :
    (sumGraph M₁ M₂).Dart ≃ M₁.Dart ⊕ M₂.Dart where
  toFun
    | ⟨(.inl a, .inl b), hadj⟩ => .inl ⟨(a, b), hadj⟩
    | ⟨(.inr a, .inr b), hadj⟩ => .inr ⟨(a, b), hadj⟩
    | ⟨(.inl _, .inr _), hadj⟩ => hadj.elim
    | ⟨(.inr _, .inl _), hadj⟩ => hadj.elim
  invFun
    | .inl d => ⟨(.inl d.fst, .inl d.snd), d.adj⟩
    | .inr d => ⟨(.inr d.fst, .inr d.snd), d.adj⟩
  left_inv d := by
    rcases d with ⟨⟨a | a, b | b⟩, hadj⟩
    · rfl
    · exact hadj.elim
    · exact hadj.elim
    · rfl
  right_inv := by
    rintro (d | d) <;> rfl

/-- Disjoint union of two rotation schemes on `sumGraph M₁ M₂`. -/
def sumRot {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (R₁ : M₁.RotationScheme) (R₂ : M₂.RotationScheme) : (sumGraph M₁ M₂).RotationScheme :=
  let e := sumGraphDartEquiv M₁ M₂
  let p : Equiv.Perm (M₁.Dart ⊕ M₂.Dart) := Equiv.sumCongr R₁.rot R₂.rot
  { rot := e.symm.permCongr p
    fst_rot := fun d ↦ by
      rcases d with ⟨⟨a | a, b | b⟩, hadj⟩
      · exact congrArg Sum.inl (R₁.fst_rot ⟨(a, b), hadj⟩)
      · exact hadj.elim
      · exact hadj.elim
      · exact congrArg Sum.inr (R₂.fst_rot ⟨(a, b), hadj⟩)
    sameCycle_of_fst_eq := fun {x y} hfst ↦ by
      rcases x with ⟨⟨a₁ | a₁, b₁ | b₁⟩, h1⟩ <;> rcases y with ⟨⟨a₂ | a₂, b₂ | b₂⟩, h2⟩
      · obtain ⟨k, hk⟩ := R₁.sameCycle_of_fst_eq (d₁ := ⟨(a₁, b₁), h1⟩) (d₂ := ⟨(a₂, b₂), h2⟩)
          (Sum.inl.inj hfst)
        refine ⟨k, ?_⟩
        have hpow : (e.symm.permCongr p) ^ k = e.symm.permCongr (p ^ k) :=
          (map_zpow (Equiv.permCongrHom e.symm) p k).symm
        have hp : ∀ m : ℤ, (p ^ m) (.inl ⟨(a₁, b₁), h1⟩) =
            .inl ((R₁.rot ^ m) ⟨(a₁, b₁), h1⟩) := fun m ↦ by
          induction m using Int.induction_on with
          | zero => rfl
          | succ n ih =>
            rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, zpow_add, zpow_one,
              Equiv.Perm.mul_apply]; rfl
          | pred n ih =>
            rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih,
              zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]; rfl
        rw [hpow, Equiv.permCongr_apply, Equiv.symm_symm]
        change e.symm ((p ^ k) (.inl ⟨(a₁, b₁), h1⟩)) = ⟨(.inl a₂, .inl b₂), h2⟩
        rw [hp k, hk]; rfl
      · exact h2.elim
      · exact h2.elim
      · exact Sum.inl_ne_inr hfst |>.elim
      · exact h1.elim
      · exact h1.elim
      · exact h1.elim
      · exact h1.elim
      · exact h1.elim
      · exact h1.elim
      · exact h1.elim
      · exact h1.elim
      · exact Sum.inr_ne_inl hfst |>.elim
      · exact h2.elim
      · exact h2.elim
      · obtain ⟨k, hk⟩ := R₂.sameCycle_of_fst_eq (d₁ := ⟨(a₁, b₁), h1⟩) (d₂ := ⟨(a₂, b₂), h2⟩)
          (Sum.inr.inj hfst)
        refine ⟨k, ?_⟩
        have hpow : (e.symm.permCongr p) ^ k = e.symm.permCongr (p ^ k) :=
          (map_zpow (Equiv.permCongrHom e.symm) p k).symm
        have hp : ∀ m : ℤ, (p ^ m) (.inr ⟨(a₁, b₁), h1⟩) =
            .inr ((R₂.rot ^ m) ⟨(a₁, b₁), h1⟩) := fun m ↦ by
          induction m using Int.induction_on with
          | zero => rfl
          | succ n ih =>
            rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, zpow_add, zpow_one,
              Equiv.Perm.mul_apply]; rfl
          | pred n ih =>
            rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih,
              zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]; rfl
        rw [hpow, Equiv.permCongr_apply, Equiv.symm_symm]
        change e.symm ((p ^ k) (.inr ⟨(a₁, b₁), h1⟩)) = ⟨(.inr a₂, .inr b₂), h2⟩
        rw [hp k, hk]; rfl }

lemma sumRot_rot_inl {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (R₁ : M₁.RotationScheme) (R₂ : M₂.RotationScheme) (d : M₁.Dart) :
    (sumRot R₁ R₂).rot ⟨(.inl d.fst, .inl d.snd), d.adj⟩ =
      ⟨(.inl (R₁.rot d).fst, .inl (R₁.rot d).snd), (R₁.rot d).adj⟩ := rfl

lemma sumRot_rot_inr {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (R₁ : M₁.RotationScheme) (R₂ : M₂.RotationScheme) (d : M₂.Dart) :
    (sumRot R₁ R₂).rot ⟨(.inr d.fst, .inr d.snd), d.adj⟩ =
      ⟨(.inr (R₂.rot d).fst, .inr (R₂.rot d).snd), (R₂.rot d).adj⟩ := rfl

private lemma permOrbitCount_sumCongr [Finite U₁] [Finite U₂]
    (f₁ : Equiv.Perm U₁) (f₂ : Equiv.Perm U₂) :
    permOrbitCount (Equiv.sumCongr f₁ f₂) = permOrbitCount f₁ + permOrbitCount f₂ := by
  let p := Equiv.sumCongr f₁ f₂
  have hp_inl : ∀ (k : ℤ) (a : U₁), (p ^ k) (.inl a) = .inl ((f₁ ^ k) a) := fun k a ↦ by
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, zpow_add, zpow_one,
        Equiv.Perm.mul_apply]; rfl
    | pred n ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]; rfl
  have hp_inr : ∀ (k : ℤ) (a : U₂), (p ^ k) (.inr a) = .inr ((f₂ ^ k) a) := fun k a ↦ by
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, zpow_add, zpow_one,
        Equiv.Perm.mul_apply]; rfl
    | pred n ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]; rfl
  rw [permOrbitCount_def, permOrbitCount_def, permOrbitCount_def]
  have _ : Finite (Quotient (Equiv.Perm.SameCycle.setoid f₁)) := Quotient.finite _
  have _ : Finite (Quotient (Equiv.Perm.SameCycle.setoid f₂)) := Quotient.finite _
  rw [← Nat.card_sum]
  let qL : Quotient (Equiv.Perm.SameCycle.setoid f₁) →
      Quotient (Equiv.Perm.SameCycle.setoid p) :=
    Quotient.map' Sum.inl (fun x y h ↦ by rcases h with ⟨k, hk⟩; exact ⟨k, by rw [hp_inl, hk]⟩)
  let qR : Quotient (Equiv.Perm.SameCycle.setoid f₂) →
      Quotient (Equiv.Perm.SameCycle.setoid p) :=
    Quotient.map' Sum.inr (fun x y h ↦ by rcases h with ⟨k, hk⟩; exact ⟨k, by rw [hp_inr, hk]⟩)
  refine Nat.card_congr (Equiv.ofBijective (Sum.elim qL qR) ⟨?_, ?_⟩).symm
  · rintro (q₁ | q₁) (q₂ | q₂) h
    · refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦ ?_) h
      obtain ⟨k, hk⟩ := Quotient.exact hxy
      rw [hp_inl] at hk
      exact congrArg Sum.inl (Quotient.sound ⟨k, Sum.inl.inj hk⟩)
    · refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦ ?_) h
      obtain ⟨k, hk⟩ := Quotient.exact hxy
      rw [hp_inl] at hk
      exact (Sum.inl_ne_inr hk).elim
    · refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦ ?_) h
      obtain ⟨k, hk⟩ := Quotient.exact hxy
      rw [hp_inr] at hk
      exact (Sum.inr_ne_inl hk).elim
    · refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦ ?_) h
      obtain ⟨k, hk⟩ := Quotient.exact hxy
      rw [hp_inr] at hk
      exact congrArg Sum.inr (Quotient.sound ⟨k, Sum.inr.inj hk⟩)
  · intro q
    refine Quotient.inductionOn q fun x ↦ ?_
    rcases x with a | b
    · exact ⟨.inl ⟦a⟧, rfl⟩
    · exact ⟨.inr ⟦b⟧, rfl⟩

/-- Disjoint union of two finite genus-0 planar maps is a genus-0 planar map. -/
theorem isPlanarMap_sum [Finite U₁] [Finite U₂]
    {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    {R₁ : M₁.RotationScheme} {R₂ : M₂.RotationScheme}
    (hP₁ : R₁.IsPlanarMap) (hP₂ : R₂.IsPlanarMap) :
    (sumRot R₁ R₂).IsPlanarMap := by
  let M := sumGraph M₁ M₂
  let R := sumRot R₁ R₂
  have hV : Nat.card (U₁ ⊕ U₂) = Nat.card U₁ + Nat.card U₂ := Nat.card_sum
  have hE : Nat.card M.edgeSet = Nat.card M₁.edgeSet + Nat.card M₂.edgeSet := by
    rw [← Nat.card_sum]
    let f : M₁.edgeSet ⊕ M₂.edgeSet → M.edgeSet := Sum.elim
      (fun ⟨s, hs⟩ ↦ ⟨Sym2.map Sum.inl s, by
        induction s using Sym2.ind with | _ a b => exact hs⟩)
      (fun ⟨s, hs⟩ ↦ ⟨Sym2.map Sum.inr s, by
        induction s using Sym2.ind with | _ a b => exact hs⟩)
    refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩).symm
    · rintro (⟨s₁, h₁⟩ | ⟨s₁, h₁⟩) (⟨s₂, h₂⟩ | ⟨s₂, h₂⟩) h
      · have hval := congrArg Subtype.val h
        induction s₁ using Sym2.ind with | _ a₁ b₁ =>
        induction s₂ using Sym2.ind with | _ a₂ b₂ =>
        change s((.inl a₁ : U₁ ⊕ U₂), .inl b₁) = s(.inl a₂, .inl b₂) at hval
        rw [Sym2.eq_iff] at hval
        have h' : s(a₁, b₁) = s(a₂, b₂) := Sym2.eq_iff.mpr (by
          rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩
          · exact Or.inr ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩)
        exact congrArg Sum.inl (Subtype.ext h')
      · have hval := congrArg Subtype.val h
        induction s₁ using Sym2.ind with | _ a₁ b₁ =>
        induction s₂ using Sym2.ind with | _ a₂ b₂ =>
        change s((.inl a₁ : U₁ ⊕ U₂), .inl b₁) = s(.inr a₂, .inr b₂) at hval
        rw [Sym2.eq_iff] at hval
        rcases hval with ⟨h', _⟩ | ⟨h', _⟩ <;> exact (Sum.inl_ne_inr h').elim
      · have hval := congrArg Subtype.val h
        induction s₁ using Sym2.ind with | _ a₁ b₁ =>
        induction s₂ using Sym2.ind with | _ a₂ b₂ =>
        change s((.inr a₁ : U₁ ⊕ U₂), .inr b₁) = s(.inl a₂, .inl b₂) at hval
        rw [Sym2.eq_iff] at hval
        rcases hval with ⟨h', _⟩ | ⟨h', _⟩ <;> exact (Sum.inr_ne_inl h').elim
      · have hval := congrArg Subtype.val h
        induction s₁ using Sym2.ind with | _ a₁ b₁ =>
        induction s₂ using Sym2.ind with | _ a₂ b₂ =>
        change s((.inr a₁ : U₁ ⊕ U₂), .inr b₁) = s(.inr a₂, .inr b₂) at hval
        rw [Sym2.eq_iff] at hval
        have h' : s(a₁, b₁) = s(a₂, b₂) := Sym2.eq_iff.mpr (by
          rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Sum.inr.inj h1, Sum.inr.inj h2⟩
          · exact Or.inr ⟨Sum.inr.inj h1, Sum.inr.inj h2⟩)
        exact congrArg Sum.inr (Subtype.ext h')
    · rintro ⟨s, hs⟩
      induction s using Sym2.ind with | _ x y =>
      rcases x with a | a <;> rcases y with b | b
      · exact ⟨.inl ⟨s(a, b), hs⟩, Subtype.ext rfl⟩
      · exact hs.elim
      · exact hs.elim
      · exact ⟨.inr ⟨s(a, b), hs⟩, Subtype.ext rfl⟩
  have hI : isoCount M = isoCount M₁ + isoCount M₂ := by
    change Nat.card {v : U₁ ⊕ U₂ // ∀ w, ¬ M.Adj v w} =
      Nat.card {v : U₁ // ∀ w, ¬ M₁.Adj v w} + Nat.card {v : U₂ // ∀ w, ¬ M₂.Adj v w}
    rw [← Nat.card_sum]
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦
          match x, hx with
          | .inl a, ha => .inl ⟨a, fun b h ↦ ha (.inl b) h⟩
          | .inr a, ha => .inr ⟨a, fun b h ↦ ha (.inr b) h⟩
        invFun := Sum.elim
          (fun ⟨a, ha⟩ ↦ ⟨.inl a, fun y h ↦ by
            rcases y with b | b
            · exact ha b h
            · exact h⟩)
          (fun ⟨a, ha⟩ ↦ ⟨.inr a, fun y h ↦ by
            rcases y with b | b
            · exact h
            · exact ha b h⟩)
        left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
        right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl }
  have hC : compCount M = compCount M₁ + compCount M₂ := by
    change Nat.card M.ConnectedComponent =
      Nat.card M₁.ConnectedComponent + Nat.card M₂.ConnectedComponent
    rw [← Nat.card_sum]
    let ι₁ : M₁ →g M := { toFun := Sum.inl, map_rel' := id }
    let ι₂ : M₂ →g M := { toFun := Sum.inr, map_rel' := id }
    have hreach_inl : ∀ a b : U₁, M.Reachable (.inl a) (.inl b) → M₁.Reachable a b := by
      intro a b ⟨w⟩
      have hstay : ∀ {x y : U₁ ⊕ U₂} (p : M.Walk x y) (a₀ : U₁), x = .inl a₀ →
          ∃ b₀ : U₁, y = .inl b₀ ∧ M₁.Reachable a₀ b₀ := by
        intro x y p
        induction p with
        | nil => intro a₀ hx; exact ⟨a₀, hx, .refl a₀⟩
        | @cons u v z huv _ ih =>
          intro a₀ hu
          subst hu
          rcases v with v₁ | v₂
          · obtain ⟨b₀, hz, hr⟩ := ih v₁ rfl
            exact ⟨b₀, hz, (show M₁.Adj a₀ v₁ from huv).reachable.trans hr⟩
          · exact huv.elim
      obtain ⟨b₀, hb, hr⟩ := hstay w a rfl
      exact (Sum.inl.inj hb) ▸ hr
    have hreach_inr : ∀ a b : U₂, M.Reachable (.inr a) (.inr b) → M₂.Reachable a b := by
      intro a b ⟨w⟩
      have hstay : ∀ {x y : U₁ ⊕ U₂} (p : M.Walk x y) (a₀ : U₂), x = .inr a₀ →
          ∃ b₀ : U₂, y = .inr b₀ ∧ M₂.Reachable a₀ b₀ := by
        intro x y p
        induction p with
        | nil => intro a₀ hx; exact ⟨a₀, hx, .refl a₀⟩
        | @cons u v z huv _ ih =>
          intro a₀ hu
          subst hu
          rcases v with v₁ | v₂
          · exact huv.elim
          · obtain ⟨b₀, hz, hr⟩ := ih v₂ rfl
            exact ⟨b₀, hz, (show M₂.Adj a₀ v₂ from huv).reachable.trans hr⟩
      obtain ⟨b₀, hb, hr⟩ := hstay w a rfl
      exact (Sum.inr.inj hb) ▸ hr
    have hnot_cross : ∀ (a : U₁) (b : U₂), ¬ M.Reachable (.inl a) (.inr b) := by
      intro a b ⟨w⟩
      have hstay : ∀ {x y : U₁ ⊕ U₂} (p : M.Walk x y), (∃ a₀, x = .inl a₀) →
          ∃ b₀, y = .inl b₀ := by
        intro x y p
        induction p with
        | nil => exact id
        | @cons u v z huv _ ih =>
          rintro ⟨a₀, rfl⟩
          rcases v with v₁ | v₂
          · exact ih ⟨v₁, rfl⟩
          · exact huv.elim
      obtain ⟨b₀, hb⟩ := hstay w ⟨a, rfl⟩
      exact Sum.inr_ne_inl hb
    refine Nat.card_congr (Equiv.ofBijective
      (Sum.elim (ConnectedComponent.map ι₁) (ConnectedComponent.map ι₂)) ⟨?_, ?_⟩).symm
    · rintro (c₁ | c₁) (c₂ | c₂) h
      · refine ConnectedComponent.ind (fun a ↦ ConnectedComponent.ind (fun b hab ↦ ?_) c₂) c₁ h
        exact congrArg Sum.inl (ConnectedComponent.sound (hreach_inl a b
          (ConnectedComponent.exact hab)))
      · refine ConnectedComponent.ind (fun a ↦ ConnectedComponent.ind (fun b hab ↦ ?_) c₂) c₁ h
        exact (hnot_cross a b (ConnectedComponent.exact hab)).elim
      · refine ConnectedComponent.ind (fun a ↦ ConnectedComponent.ind (fun b hab ↦ ?_) c₂) c₁ h
        exact (hnot_cross b a (ConnectedComponent.exact hab).symm).elim
      · refine ConnectedComponent.ind (fun a ↦ ConnectedComponent.ind (fun b hab ↦ ?_) c₂) c₁ h
        exact congrArg Sum.inr (ConnectedComponent.sound (hreach_inr a b
          (ConnectedComponent.exact hab)))
    · intro c
      refine ConnectedComponent.ind (fun x ↦ ?_) c
      rcases x with a | b
      · exact ⟨.inl (M₁.connectedComponentMk a), rfl⟩
      · exact ⟨.inr (M₂.connectedComponentMk b), rfl⟩
  have hO : permOrbitCount R.facePerm =
      permOrbitCount R₁.facePerm + permOrbitCount R₂.facePerm := by
    have _ : Finite M₁.Dart :=
      Finite.of_injective (fun d : M₁.Dart ↦ d.toProd) (fun _ _ h ↦ Dart.ext _ _ h)
    have _ : Finite M₂.Dart :=
      Finite.of_injective (fun d : M₂.Dart ↦ d.toProd) (fun _ _ h ↦ Dart.ext _ _ h)
    have hfp : R.facePerm =
        (sumGraphDartEquiv M₁ M₂).symm.permCongr (Equiv.sumCongr R₁.facePerm R₂.facePerm) := by
      refine Equiv.ext fun d ↦ ?_
      rcases d with ⟨⟨a | a, b | b⟩, hadj⟩ <;> try exact hadj.elim
      · exact Dart.ext _ _ rfl
      · exact Dart.ext _ _ rfl
    rw [hfp, permOrbitCount_congr, permOrbitCount_sumCongr]
  rw [isPlanarMap_iff] at hP₁ hP₂ ⊢
  change (Nat.card (U₁ ⊕ U₂) : ℤ) - (Nat.card M.edgeSet : ℤ) +
      ((permOrbitCount R.facePerm : ℤ) + (isoCount M : ℤ)) = 2 * (compCount M : ℤ)
  change (Nat.card U₁ : ℤ) - (Nat.card M₁.edgeSet : ℤ) +
      ((permOrbitCount R₁.facePerm : ℤ) + (isoCount M₁ : ℤ)) = 2 * (compCount M₁ : ℤ) at hP₁
  change (Nat.card U₂ : ℤ) - (Nat.card M₂.edgeSet : ℤ) +
      ((permOrbitCount R₂.facePerm : ℤ) + (isoCount M₂ : ℤ)) = 2 * (compCount M₂ : ℤ) at hP₂
  rw [hV, hE, hO, hI, hC]
  omega

/-- Adding a bridge edge back to a finite planar map preserves `RotationScheme.IsPlanarMap`. -/
theorem isPlanarMap_of_deleteEdgeDart_bridge [Finite U] {M : SimpleGraph U}
    {R : M.RotationScheme} (d₁ : M.Dart)
    (hP : (R.deleteEdgeDart d₁).IsPlanarMap)
    (hbr : ¬ (M.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd) :
    R.IsPlanarMap := by
  have hE := card_edgeSet_deleteEdgeDart d₁
  have hF := (R.faceCount_deleteEdgeDart d₁).1 (R.sameCycle_of_not_reachable_deleteEdge d₁ hbr)
  have hC := (compCount_deleteEdgeDart d₁).2 hbr
  rw [isPlanarMap_iff] at hP ⊢
  change (Nat.card U : ℤ) - (Nat.card (M.deleteEdges {d₁.edge}).edgeSet : ℤ) +
      ((R.deleteEdgeDart d₁).faceCount : ℤ) =
    2 * (compCount (M.deleteEdges {d₁.edge}) : ℤ) at hP
  change (Nat.card U : ℤ) - (Nat.card M.edgeSet : ℤ) + (R.faceCount : ℤ) =
    2 * (compCount M : ℤ)
  omega

/-- Adding a face-splitting chord back to a finite planar map preserves
`RotationScheme.IsPlanarMap`. -/
theorem isPlanarMap_of_deleteEdgeDart_chord [Finite U] {M : SimpleGraph U}
    {R : M.RotationScheme} (d₁ : M.Dart)
    (hP : (R.deleteEdgeDart d₁).IsPlanarMap)
    (hreach : (M.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd)
    (hnot : ¬ R.facePerm.SameCycle d₁ d₁.symm) :
    R.IsPlanarMap := by
  have hE := card_edgeSet_deleteEdgeDart d₁
  have hF := (R.faceCount_deleteEdgeDart d₁).2 hnot
  have hC := (compCount_deleteEdgeDart d₁).1 hreach
  rw [isPlanarMap_iff] at hP ⊢
  change (Nat.card U : ℤ) - (Nat.card (M.deleteEdges {d₁.edge}).edgeSet : ℤ) +
      ((R.deleteEdgeDart d₁).faceCount : ℤ) =
    2 * (compCount (M.deleteEdges {d₁.edge}) : ℤ) at hP
  change (Nat.card U : ℤ) - (Nat.card M.edgeSet : ℤ) + (R.faceCount : ℤ) =
    2 * (compCount M : ℤ)
  omega

/-- Deleting an edge `d₁.edge` not incident to `d.fst` leaves `R.rot d` unchanged. -/
lemma deleteEdgeDart_rot_of_fst_notMem {M : SimpleGraph U} (R : M.RotationScheme) (d₁ : M.Dart)
    (d : (M.deleteEdges {d₁.edge}).Dart) (hnot : d.fst ∉ d₁.edge) :
    ((R.deleteEdgeDart d₁).rot d).snd =
      (R.rot ⟨d.toProd, (deleteEdges_adj.mp d.adj).1⟩).snd := by
  classical
  have hne1 : d.fst ≠ d₁.fst := fun h ↦ hnot (h ▸ Sym2.mem_mk_left _ _)
  have hne2 : d.fst ≠ d₁.snd := fun h ↦ hnot (h ▸ Sym2.mem_mk_right _ _)
  have hfp := (R.facePerm_deleteEdgeDart_eq d₁).2.2.2
  have hstep := congrArg (fun f ↦ f d.symm) hfp
  rw [RotationScheme.facePerm_apply, Dart.symm_symm] at hstep
  let d0 : M.Dart := ⟨d.toProd, (deleteEdges_adj.mp d.adj).1⟩
  have hfst_rot : (R.rot d0).fst = d.fst := R.fst_rot d0
  have h1 : R.rot d0 ≠ d₁ :=
    fun h ↦ hne1 (hfst_rot.symm.trans (congrArg (fun z : M.Dart ↦ z.fst) h))
  have h2 : R.rot d0 ≠ R.rot d₁ := fun h ↦ hne1 (hfst_rot.symm.trans
    ((congrArg (fun z : M.Dart ↦ z.fst) h).trans (R.fst_rot d₁)))
  have h3 : R.rot d0 ≠ d₁.symm :=
    fun h ↦ hne2 (hfst_rot.symm.trans (congrArg (fun z : M.Dart ↦ z.fst) h))
  have h4 : R.rot d0 ≠ R.rot d₁.symm := fun h ↦ hne2 (hfst_rot.symm.trans
    ((congrArg (fun z : M.Dart ↦ z.fst) h).trans (R.fst_rot d₁.symm)))
  have hsnd := congrArg (fun z : (M.deleteEdges {d₁.edge}).Dart ↦ z.snd) hstep
  rw [hsnd]
  change (Equiv.swap d₁.symm (R.rot d₁.symm) (Equiv.swap d₁ (R.rot d₁) (R.facePerm d0.symm))).snd =
    (R.rot d0).snd
  rw [RotationScheme.facePerm_apply, Dart.symm_symm,
    Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]

/-- Deleting all edges outside a vertex subset `A ⊆ U` preserves `RotationScheme.IsPlanarMap` and
preserves `R.rot` at every vertex whose `M`-neighbors all lie in `A`. -/
theorem exists_isPlanarMap_deleteEdges_outside [Finite U] {M : SimpleGraph U}
    {R : M.RotationScheme} (hP : R.IsPlanarMap) (A : Set U) :
    let M' := M.deleteEdges {e : Sym2 U | ∃ u ∈ e, u ∉ A}
    ∃ R' : M'.RotationScheme, R'.IsPlanarMap ∧
      ∀ (d : M'.Dart), d.fst ∈ A → (∀ u, M.Adj d.fst u → u ∈ A) →
        (R'.rot d).snd = (R.rot ⟨d.toProd, (deleteEdges_adj.mp d.adj).1⟩).snd := by
  classical
  let E_out : Set (Sym2 U) := {e ∈ M.edgeSet | ∃ u ∈ e, u ∉ A}
  have hEfin : E_out.Finite := Set.toFinite _
  suffices h : ∀ (L : Finset (Sym2 U)),
      (∀ e ∈ L, e ∈ M.edgeSet ∧ ∃ u ∈ e, u ∉ A) →
      ∃ R' : (M.deleteEdges (L : Set (Sym2 U))).RotationScheme, R'.IsPlanarMap ∧
        ∀ (d : (M.deleteEdges (L : Set (Sym2 U))).Dart),
          d.fst ∈ A → (∀ u, M.Adj d.fst u → u ∈ A) →
          (R'.rot d).snd = (R.rot ⟨d.toProd, (deleteEdges_adj.mp d.adj).1⟩).snd by
    obtain ⟨R₁, hP₁, hrot₁⟩ := h hEfin.toFinset (fun e he ↦ hEfin.mem_toFinset.mp he)
    have hEq : M.deleteEdges (hEfin.toFinset : Set (Sym2 U)) =
        M.deleteEdges {e : Sym2 U | ∃ u ∈ e, u ∉ A} := by
      ext u v
      simp only [deleteEdges_adj, Finset.mem_coe, Set.Finite.mem_toFinset, E_out]
      exact ⟨fun ⟨huv, hnot⟩ ↦ ⟨huv, fun hex ↦ hnot ⟨huv, hex⟩⟩,
        fun ⟨huv, hnot⟩ ↦ ⟨huv, fun ⟨_, hex⟩ ↦ hnot hex⟩⟩
    let iso := isoOfEq hEq
    refine ⟨iso.mapRotationScheme R₁, iso.isPlanarMap_mapRotationScheme.mpr hP₁,
      fun d hdA hnb ↦ ?_⟩
    have hmap := Iso.mapRotationScheme_rot_apply iso R₁ (iso.symm.dartEquiv d)
    have hsymm : iso.dartEquiv (iso.symm.dartEquiv d) = d := by apply Dart.ext; rfl
    rw [hsymm] at hmap
    change (iso.dartEquiv (R₁.rot (iso.symm.dartEquiv d))).snd = _
    exact hrot₁ (iso.symm.dartEquiv d) hdA hnb
  intro L
  induction L using Finset.induction_on with
  | empty =>
    intro _
    have hEq : M = M.deleteEdges ((∅ : Finset (Sym2 U)) : Set (Sym2 U)) := by
      ext u v; simp
    let iso := isoOfEq hEq
    refine ⟨iso.mapRotationScheme R, iso.isPlanarMap_mapRotationScheme.mpr hP, fun d _ _ ↦ ?_⟩
    have hmap := Iso.mapRotationScheme_rot_apply iso R (iso.symm.dartEquiv d)
    have hsymm : iso.dartEquiv (iso.symm.dartEquiv d) = d := by apply Dart.ext; rfl
    rw [hsymm] at hmap
    rfl
  | @insert e s hes ih =>
    intro hL
    obtain ⟨R₁, hP₁, hrot₁⟩ := ih (fun e' he' ↦ hL e' (Finset.mem_insert_of_mem he'))
    have hMe : e ∈ M.edgeSet := (hL e (Finset.mem_insert_self e s)).1
    let p := e.out
    have hp : s(p.1, p.2) = e := Quot.out_eq e
    have hp_adj : (M.deleteEdges (s : Set (Sym2 U))).Adj p.1 p.2 := by
      rw [deleteEdges_adj]
      refine ⟨by rw [← mem_edgeSet, hp]; exact hMe, ?_⟩
      rw [hp]; exact hes
    let d₁ : (M.deleteEdges (s : Set (Sym2 U))).Dart := ⟨(p.1, p.2), hp_adj⟩
    have hd₁ : d₁.edge = e := hp
    have hEq : (M.deleteEdges (s : Set (Sym2 U))).deleteEdges {d₁.edge} =
        M.deleteEdges ((insert e s : Finset (Sym2 U)) : Set (Sym2 U)) := by
      ext u v
      simp only [hd₁, deleteEdges_adj, Set.mem_singleton_iff, Finset.coe_insert, Set.mem_insert_iff]
      tauto
    let iso := isoOfEq hEq
    refine ⟨iso.mapRotationScheme (R₁.deleteEdgeDart d₁),
      iso.isPlanarMap_mapRotationScheme.mpr (hP₁.deleteEdgeDart d₁).1, fun d hdA hnb ↦ ?_⟩
    have hmap := Iso.mapRotationScheme_rot_apply iso (R₁.deleteEdgeDart d₁) (iso.symm.dartEquiv d)
    have hsymm : iso.dartEquiv (iso.symm.dartEquiv d) = d := by apply Dart.ext; rfl
    rw [hsymm] at hmap
    change ((R₁.deleteEdgeDart d₁).rot (iso.symm.dartEquiv d)).snd = _
    have hnot_e : d.fst ∉ d₁.edge := by
      rw [hd₁]
      intro hmem
      obtain ⟨hMe', u, hu_e, huA⟩ := hL e (Finset.mem_insert_self e s)
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hmem hu_e
        have hab : M.Adj a b := hMe'
        rcases hmem with h1 | h1 <;> rcases hu_e with h2 | h2
        · exact huA (by rw [h2, ← h1]; exact hdA)
        · exact huA (by rw [h2]; exact hnb b (by rw [h1]; exact hab))
        · exact huA (by rw [h2]; exact hnb a (by rw [h1]; exact hab.symm))
        · exact huA (by rw [h2, ← h1]; exact hdA)
    rw [deleteEdgeDart_rot_of_fst_notMem R₁ d₁ (iso.symm.dartEquiv d) hnot_e]
    exact hrot₁ ⟨d.toProd, (deleteEdges_adj.mp (iso.symm.dartEquiv d).adj).1⟩ hdA hnb

/-- Removing isolated vertices outside `A ⊆ U` preserves `RotationScheme.IsPlanarMap` and
`R.rot`. -/
theorem isPlanarMap_induce_of_isolated_compl [Finite U] {M : SimpleGraph U}
    {R : M.RotationScheme} (hP : R.IsPlanarMap) (A : Set U)
    (hiso : ∀ u : U, u ∉ A → ∀ w : U, ¬ M.Adj u w) :
    ∃ RA : (M.induce A).RotationScheme, RA.IsPlanarMap ∧
      ∀ d : (M.induce A).Dart,
        (RA.rot d).snd.1 = (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd := by
  classical
  let e_vert : U ≃ A ⊕ {u : U // u ∉ A} :=
    { toFun := fun u ↦ if h : u ∈ A then .inl ⟨u, h⟩ else .inr ⟨u, h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun u ↦ by by_cases h : u ∈ A <;> simp [h]
      right_inv := by
        rintro (⟨u, h⟩ | ⟨u, h⟩) <;> simp [h] }
  let iso : M ≃g sumGraph (M.induce A) (⊥ : SimpleGraph {u : U // u ∉ A}) :=
    { toEquiv := e_vert
      map_rel_iff' := fun {x y} ↦ by
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
        · simp only [e_vert, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, sumGraph_adj_inl_inl]; rfl
        · simp only [e_vert, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, sumGraph_adj_inl_inr, false_iff]
          exact fun h ↦ hiso y hy x h.symm
        · simp only [e_vert, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, sumGraph_adj_inr_inl, false_iff]
          exact fun h ↦ hiso x hx y h
        · simp only [e_vert, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, sumGraph_adj_inr_inr,
            bot_adj, false_iff]
          exact fun h ↦ hiso x hx y h }
  let Rsum := iso.mapRotationScheme R
  have hPsum : Rsum.IsPlanarMap := iso.isPlanarMap_mapRotationScheme.mpr hP
  let dEq : (M.induce A).Dart ≃
      (sumGraph (M.induce A) (⊥ : SimpleGraph {u : U // u ∉ A})).Dart :=
    { toFun := fun d ↦ ⟨(.inl d.fst, .inl d.snd), d.adj⟩
      invFun := fun
        | ⟨(.inl a, .inl b), hab⟩ => ⟨(a, b), hab⟩
        | ⟨(.inl _, .inr _), hab⟩ => hab.elim
        | ⟨(.inr _, .inl _), hab⟩ => hab.elim
        | ⟨(.inr _, .inr _), hab⟩ => hab.elim
      left_inv := fun _ ↦ rfl
      right_inv := fun
        | ⟨(.inl _, .inl _), _⟩ => rfl
        | ⟨(.inl _, .inr _), hab⟩ => hab.elim
        | ⟨(.inr _, .inl _), hab⟩ => hab.elim
        | ⟨(.inr _, .inr _), hab⟩ => hab.elim }
  let RA : (M.induce A).RotationScheme :=
    { rot := dEq.symm.permCongr Rsum.rot
      fst_rot := fun d ↦ by
        have h := Rsum.fst_rot (dEq d)
        change (dEq.symm (Rsum.rot (dEq d))).fst = d.fst
        rcases hrot : Rsum.rot (dEq d) with ⟨⟨a | a, b | b⟩, hab⟩
        · rw [hrot] at h; exact Sum.inl.inj h
        · exact hab.elim
        · exact hab.elim
        · exact hab.elim
      sameCycle_of_fst_eq := fun {x y} hfst ↦ by
        obtain ⟨k, hk⟩ := Rsum.sameCycle_of_fst_eq (d₁ := dEq x) (d₂ := dEq y)
          (congrArg Sum.inl hfst)
        refine ⟨k, ?_⟩
        have hpow : (dEq.symm.permCongr Rsum.rot) ^ k = dEq.symm.permCongr (Rsum.rot ^ k) :=
          (map_zpow (Equiv.permCongrHom dEq.symm) Rsum.rot k).symm
        rw [hpow, Equiv.permCongr_apply, Equiv.symm_symm, hk, dEq.symm_apply_apply] }
  have hPRA : RA.IsPlanarMap := by
    let B := {u : U // u ∉ A}
    let Gsum := sumGraph (M.induce A) (⊥ : SimpleGraph B)
    have hV : Nat.card (A ⊕ B) = Nat.card A + Nat.card B := Nat.card_sum
    have hE : Nat.card Gsum.edgeSet = Nat.card (M.induce A).edgeSet := by
      let f : (M.induce A).edgeSet → Gsum.edgeSet := fun ⟨s, hs⟩ ↦
        ⟨Sym2.map Sum.inl s, by induction s using Sym2.ind with | _ a b => exact hs⟩
      refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩).symm
      · rintro ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ h
        have hval := congrArg Subtype.val h
        induction s₁ using Sym2.ind with | _ a₁ b₁ =>
        induction s₂ using Sym2.ind with | _ a₂ b₂ =>
        change s((.inl a₁ : A ⊕ B), .inl b₁) = s(.inl a₂, .inl b₂) at hval
        rw [Sym2.eq_iff] at hval
        have h' : s(a₁, b₁) = s(a₂, b₂) := Sym2.eq_iff.mpr (by
          rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩
          · exact Or.inr ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩)
        exact Subtype.ext h'
      · rintro ⟨s, hs⟩
        induction s using Sym2.ind with | _ x y =>
        rcases x with a | a <;> rcases y with b | b
        · exact ⟨⟨s(a, b), hs⟩, Subtype.ext rfl⟩
        · exact hs.elim
        · exact hs.elim
        · exact hs.elim
    have hO : permOrbitCount Rsum.facePerm = permOrbitCount RA.facePerm := by
      have hfp : Rsum.facePerm = dEq.permCongr RA.facePerm := by
        refine Equiv.ext fun d ↦ ?_
        rcases d with ⟨⟨a | a, b | b⟩, hab⟩ <;> try exact hab.elim
        change Rsum.rot (dEq ⟨(b, a), hab.symm⟩) =
          dEq (dEq.symm (Rsum.rot (dEq ⟨(b, a), hab.symm⟩)))
        exact (dEq.apply_symm_apply _).symm
      rw [hfp, permOrbitCount_congr]
    have hI : isoCount Gsum = isoCount (M.induce A) + Nat.card B := by
      change Nat.card {v : A ⊕ B // ∀ w, ¬ Gsum.Adj v w} =
        Nat.card {v : A // ∀ w, ¬ (M.induce A).Adj v w} + Nat.card B
      rw [← Nat.card_sum]
      refine Nat.card_congr
        { toFun := fun ⟨x, hx⟩ ↦
            match x, hx with
            | .inl a, ha => .inl ⟨a, fun b h ↦ ha (.inl b) h⟩
            | .inr b, _ => .inr b
          invFun := Sum.elim
            (fun ⟨a, ha⟩ ↦ ⟨.inl a, fun y h ↦ by
              rcases y with b | b
              · exact ha b h
              · exact h⟩)
            (fun b ↦ ⟨.inr b, fun y h ↦ by rcases y with a | a <;> exact h⟩)
          left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
          right_inv := by rintro (⟨_, _⟩ | _) <;> rfl }
    have hC : compCount Gsum = compCount (M.induce A) + Nat.card B := by
      change Nat.card Gsum.ConnectedComponent =
        Nat.card (M.induce A).ConnectedComponent + Nat.card B
      rw [← Nat.card_sum]
      let ι₁ : M.induce A →g Gsum := { toFun := Sum.inl, map_rel' := id }
      have hstay : ∀ {x y : A ⊕ B} (p : Gsum.Walk x y),
          (∀ a, x = .inl a → ∃ b, y = .inl b ∧ (M.induce A).Reachable a b) ∧
          (∀ b, x = .inr b → y = .inr b) := by
        intro x y p
        induction p with
        | nil => exact ⟨fun a h ↦ ⟨a, h, .refl a⟩, fun _ h ↦ h⟩
        | @cons u v z huv _ ih =>
          refine ⟨fun a hu ↦ ?_, fun b hu ↦ ?_⟩
          · subst hu
            rcases v with v₁ | v₂
            · obtain ⟨b, hz, hr⟩ := ih.1 v₁ rfl
              exact ⟨b, hz, (show (M.induce A).Adj a v₁ from huv).reachable.trans hr⟩
            · exact huv.elim
          · subst hu
            rcases v with v₁ | v₂ <;> exact huv.elim
      refine Nat.card_congr (Equiv.ofBijective
        (Sum.elim (ConnectedComponent.map ι₁) (fun b ↦ Gsum.connectedComponentMk (.inr b)))
        ⟨?_, ?_⟩).symm
      · rintro (c₁ | b₁) (c₂ | b₂) h
        · refine ConnectedComponent.ind (fun a₁ ↦ ConnectedComponent.ind (fun a₂ ha ↦ ?_) c₂) c₁ h
          obtain ⟨w⟩ := ConnectedComponent.exact ha
          obtain ⟨b, hb, hr⟩ := (hstay w).1 a₁ rfl
          exact congrArg Sum.inl (ConnectedComponent.sound ((Sum.inl.inj hb) ▸ hr))
        · refine ConnectedComponent.ind (fun a₁ ha ↦ ?_) c₁ h
          obtain ⟨w⟩ := ConnectedComponent.exact ha
          obtain ⟨_, hb, _⟩ := (hstay w).1 a₁ rfl
          exact (Sum.inr_ne_inl hb).elim
        · refine ConnectedComponent.ind (fun a₂ ha ↦ ?_) c₂ h
          obtain ⟨w⟩ := ConnectedComponent.exact ha
          exact (Sum.inl_ne_inr ((hstay w).2 b₁ rfl)).elim
        · obtain ⟨w⟩ := ConnectedComponent.exact h
          exact congrArg Sum.inr (Sum.inr.inj ((hstay w).2 b₁ rfl)).symm
      · intro c
        refine ConnectedComponent.ind (fun x ↦ ?_) c
        rcases x with a | b
        · exact ⟨.inl ((M.induce A).connectedComponentMk a), rfl⟩
        · exact ⟨.inr b, rfl⟩
    rw [isPlanarMap_iff] at hPsum ⊢
    change (Nat.card (A ⊕ B) : ℤ) - (Nat.card Gsum.edgeSet : ℤ) +
        ((permOrbitCount Rsum.facePerm : ℤ) + (isoCount Gsum : ℤ)) = 2 * (compCount Gsum : ℤ)
      at hPsum
    change (Nat.card A : ℤ) - (Nat.card (M.induce A).edgeSet : ℤ) +
        ((permOrbitCount RA.facePerm : ℤ) + (isoCount (M.induce A) : ℤ)) =
      2 * (compCount (M.induce A) : ℤ)
    rw [hV, hE, hO, hI, hC] at hPsum
    omega
  refine ⟨RA, hPRA, fun d ↦ ?_⟩
  let dM : M.Dart := ⟨(d.fst.1, d.snd.1), d.adj⟩
  have hdeq : iso.dartEquiv dM = dEq d := by
    apply Dart.ext; apply Prod.ext
    · change e_vert d.fst.1 = .inl d.fst
      simp [e_vert, d.fst.2]
    · change e_vert d.snd.1 = .inl d.snd
      simp [e_vert, d.snd.2]
  have hrot_eq : Rsum.rot (dEq d) = iso.dartEquiv (R.rot dM) := by
    rw [← hdeq]
    exact Iso.mapRotationScheme_rot_apply iso R dM
  have h2 : dEq (RA.rot d) = Rsum.rot (dEq d) := dEq.apply_symm_apply _
  rw [hrot_eq] at h2
  have hsnd := congrArg
    (fun z : (sumGraph (M.induce A) (⊥ : SimpleGraph {u : U // u ∉ A})).Dart ↦ z.snd) h2
  change Sum.inl (RA.rot d).snd = e_vert (R.rot dM).snd at hsnd
  have hmem : (R.rot dM).snd ∈ A := by
    by_contra hnot
    exact hiso _ hnot _ ((R.fst_rot dM) ▸ (R.rot dM).adj.symm)
  have hev : e_vert (R.rot dM).snd = Sum.inl ⟨(R.rot dM).snd, hmem⟩ := by
    dsimp only [e_vert, Equiv.coe_fn_mk]
    simp only [hmem, ↓reduceDIte]
  rw [hev] at hsnd
  exact congrArg Subtype.val (Sum.inl.inj hsnd)

end BasicPlanarOps

/-! ### 2. Master Local-Planarity Theorem -/

section MasterLocalPlanar

universe u

private lemma isMinor_induce_finite_of_isMinor {K_V : Type*} [Finite K_V]
    {K : SimpleGraph K_V} {W : Type u} {H : SimpleGraph W} (hmin : K.IsMinor H) :
    ∃ F : Set W, F.Finite ∧ K.IsMinor (H.induce F) := by
  classical
  obtain ⟨B, hBne, hBconn, hBdisj, hBadj⟩ := (isMinor_iff K H).mp hmin
  let r : K_V → W := fun a ↦ (hBne a).choose
  have hr : ∀ a, r a ∈ B a := fun a ↦ (hBne a).choose_spec
  let pairWit : ∀ a b : K_V, K.Adj a b → {p : W × W // p.1 ∈ B a ∧ p.2 ∈ B b ∧ H.Adj p.1 p.2} :=
    fun a b hab ↦
      let h := hBadj hab
      ⟨(h.choose, h.choose_spec.2.choose),
        h.choose_spec.1, h.choose_spec.2.choose_spec.1, h.choose_spec.2.choose_spec.2⟩
  let pts : K_V → Set W := fun a ↦
    {r a} ∪ ⋃ (b : K_V) (hab : K.Adj a b), {(pairWit a b hab).1.1} ∪
      ⋃ (b : K_V) (hba : K.Adj b a), {(pairWit b a hba).1.2}
  have hpts_sub : ∀ a, pts a ⊆ B a := by
    intro a x hx
    rcases hx with rfl | hx
    · exact hr a
    · rcases Set.mem_iUnion₂.mp hx with ⟨b, hab, rfl | hx'⟩
      · exact (pairWit a b hab).2.1
      · rcases Set.mem_iUnion₂.mp hx' with ⟨b', hba, rfl⟩
        exact (pairWit b' a hba).2.2.1
  have hpts_fin : ∀ a, (pts a).Finite := fun a ↦
    (Set.finite_singleton _).union
      (Set.finite_iUnion fun b ↦ Set.finite_iUnion fun _ ↦
        (Set.finite_singleton _).union
          (Set.finite_iUnion fun b' ↦ Set.finite_iUnion fun _ ↦ Set.finite_singleton _))
  let walkSet : ∀ a, (x : pts a) → Set W := fun a x ↦
    let w := ((hBconn a).preconnected ⟨r a, hr a⟩ ⟨x.1, hpts_sub a x.2⟩).some
    {v : W | ∃ y ∈ w.support, y.1 = v}
  let B' : K_V → Set W := fun a ↦ {r a} ∪ ⋃ x : pts a, walkSet a x
  have hB'_sub : ∀ a, B' a ⊆ B a := by
    intro a v hv
    rcases hv with rfl | hv
    · exact hr a
    · obtain ⟨x, y, _, rfl⟩ := Set.mem_iUnion.mp hv
      exact y.2
  have hB'_fin : ∀ a, (B' a).Finite := fun a ↦ by
    have _ : Finite (pts a) := (hpts_fin a).to_subtype
    refine (Set.finite_singleton _).union (Set.finite_iUnion fun x ↦ ?_)
    let w := ((hBconn a).preconnected ⟨r a, hr a⟩ ⟨x.1, hpts_sub a x.2⟩).some
    exact ((List.finite_toSet w.support).image Subtype.val).subset
      (fun v ⟨y, hy, hye⟩ ↦ ⟨y, hy, hye⟩)
  have hB'_pts : ∀ a, pts a ⊆ B' a := fun a x hx ↦ by
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩)
    let w := ((hBconn a).preconnected ⟨r a, hr a⟩ ⟨x, hpts_sub a hx⟩).some
    exact ⟨⟨x, hpts_sub a hx⟩, w.end_mem_support, rfl⟩
  have hB'_conn : ∀ a, (H.induce (B' a)).Connected := fun a ↦ by
    refine (connected_iff _).mpr ⟨fun y₁ y₂ ↦ ?_, ⟨⟨r a, Or.inl rfl⟩⟩⟩
    have hto_root : ∀ y : B' a, (H.induce (B' a)).Reachable ⟨r a, Or.inl rfl⟩ y := fun y ↦ by
      rcases y.2 with hy | hy
      · have heq : y = ⟨r a, Or.inl rfl⟩ := Subtype.ext hy
        rw [heq]
      · obtain ⟨x, z, hz_mem, hzv⟩ := Set.mem_iUnion.mp hy
        let w := ((hBconn a).preconnected ⟨r a, hr a⟩ ⟨x.1, hpts_sub a x.2⟩).some
        let w' := w.takeUntil z hz_mem
        have hw'_sub : ∀ u ∈ w'.support, u.1 ∈ B' a := fun u hu ↦
          Or.inr (Set.mem_iUnion.mpr ⟨x, u, w.support_takeUntil_subset_support hz_mem hu, rfl⟩)
        let p : (H.induce (B' a)).Walk ⟨r a, Or.inl rfl⟩ ⟨z.1, Or.inr
              (Set.mem_iUnion.mpr ⟨x, z, hz_mem, rfl⟩)⟩ :=
          (w'.map { toFun := Subtype.val, map_rel' := id }).induce (B' a) (fun v hv ↦ by
            rw [Walk.support_map] at hv
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
            exact hw'_sub u hu)
        have hreach : (H.induce (B' a)).Reachable ⟨r a, Or.inl rfl⟩
            ⟨z.1, Or.inr (Set.mem_iUnion.mpr ⟨x, z, hz_mem, rfl⟩)⟩ := ⟨p⟩
        have hy_eq : (⟨z.1, Or.inr (Set.mem_iUnion.mpr ⟨x, z, hz_mem, rfl⟩)⟩ : B' a) = y :=
          Subtype.ext hzv
        exact hy_eq ▸ hreach
    exact (hto_root y₁).symm.trans (hto_root y₂)
  let F : Set W := ⋃ a : K_V, B' a
  have hFfin : F.Finite := Set.finite_iUnion hB'_fin
  refine ⟨F, hFfin, (isMinor_iff K (H.induce F)).mpr ⟨fun a ↦ {x : F | x.1 ∈ B' a},
    ?_, ?_, ?_, ?_⟩⟩
  · intro a
    exact ⟨⟨r a, Set.mem_iUnion.mpr ⟨a, Or.inl rfl⟩⟩, Or.inl rfl⟩
  · intro a
    refine (connected_iff _).mpr ⟨fun x y ↦ ?_,
      ⟨⟨⟨r a, Set.mem_iUnion.mpr ⟨a, Or.inl rfl⟩⟩, Or.inl rfl⟩⟩⟩
    obtain ⟨w⟩ := (hB'_conn a).preconnected ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
    let φ : H.induce (B' a) →g (H.induce F).induce {z : F | z.1 ∈ B' a} :=
      { toFun := fun z ↦ ⟨⟨z.1, Set.mem_iUnion.mpr ⟨a, z.2⟩⟩, z.2⟩
        map_rel' := id }
    exact ⟨w.map φ⟩
  · intro a b hab
    refine Set.disjoint_left.mpr fun x hxa hxb ↦
      Set.disjoint_left.mp (hBdisj hab) (hB'_sub a hxa) (hB'_sub b hxb)
  · intro a b hab
    have hp1 : (pairWit a b hab).1.1 ∈ B' a :=
      hB'_pts a (Or.inr (Set.mem_iUnion₂.mpr ⟨b, hab, Or.inl rfl⟩))
    have hp2 : (pairWit a b hab).1.2 ∈ B' b :=
      hB'_pts b (Or.inr (Set.mem_iUnion₂.mpr ⟨a, hab.symm, Or.inr
        (Set.mem_iUnion₂.mpr ⟨a, hab, rfl⟩)⟩))
    exact ⟨⟨(pairWit a b hab).1.1, Set.mem_iUnion.mpr ⟨a, hp1⟩⟩, hp1,
      ⟨(pairWit a b hab).1.2, Set.mem_iUnion.mpr ⟨b, hp2⟩⟩, hp2, (pairWit a b hab).2.2.2⟩

/-- **Master Local-Planarity Theorem**: if every finite subset `F ⊆ W` of a connected, locally
finite graph `(H, R)` embeds into a finite genus-0 planar map preserving adjacency on `F` and full
neighborhoods and `R.rot` at interior vertices of `F`, then `H` is locally planar with scheme `R`
AND Wagner-planar. -/
theorem isLocalPlanarScheme_and_isWagnerPlanar_of_finite_embed {W : Type u}
    (H : SimpleGraph W) [H.LocallyFinite] (hconn : H.Connected)
    (R : H.RotationScheme)
    (hembed : ∀ F : Set W, F.Finite →
      ∃ (U : Type u) (_ : Finite U) (M : SimpleGraph U) (RM : M.RotationScheme)
        (ι : F → U),
        RM.IsPlanarMap ∧ Function.Injective ι ∧
        (∀ x y : F, M.Adj (ι x) (ι y) ↔ H.Adj x.1 y.1) ∧
        (∀ x : F, (∀ w : W, H.Adj x.1 w → w ∈ F) →
          (∀ u : U, M.Adj (ι x) u → ∃ y : F, u = ι y) ∧
          ∀ (d : H.Dart), d.fst = x.1 → ∀ (y : F), d.snd = y.1 →
            ∀ (hadj : M.Adj (ι x) (ι y)),
            ∃ r : F, (RM.rot ⟨(ι x, ι y), hadj⟩).snd = ι r ∧ (R.rot d).snd = r.1)) :
    H.IsLocalPlanarScheme R ∧ H.IsWagnerPlanar := by
  classical
  constructor
  · -- Part 1: `H.IsLocalPlanarScheme R`.
    intro S B hSfin hBfin hB4 hB2 hSB
    have hBne : B.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      subst h; simp at hB4
    have _ : Finite (H.CompContractV B) := finite_compContractV hconn hBfin hBne
    have _ : Finite (H.induce Bᶜ).ConnectedComponent :=
      Finite.of_injective
        (Sum.inr : (H.induce Bᶜ).ConnectedComponent → H.CompContractV B) Sum.inr_injective
    let attach (c : (H.induce Bᶜ).ConnectedComponent) : Set B :=
      {b : B | ∃ x : (Bᶜ : Set W), (H.induce Bᶜ).connectedComponentMk x = c ∧ H.Adj b.1 x.1}
    let root (c : (H.induce Bᶜ).ConnectedComponent) : (Bᶜ : Set W) := c.exists_rep.choose
    have hroot : ∀ c, (H.induce Bᶜ).connectedComponentMk (root c) = c :=
      fun c ↦ c.exists_rep.choose_spec
    let attachWit (c : (H.induce Bᶜ).ConnectedComponent) (b : attach c) : (Bᶜ : Set W) :=
      b.2.choose
    have hattachWit : ∀ c (b : attach c),
        (H.induce Bᶜ).connectedComponentMk (attachWit c b) = c ∧ H.Adj b.1.1 (attachWit c b).1 :=
      fun c b ↦ b.2.choose_spec
    let coreWalk (c : (H.induce Bᶜ).ConnectedComponent) (b : attach c) :
        (H.induce Bᶜ).Walk (root c) (attachWit c b) :=
      (ConnectedComponent.exact ((hroot c).trans (hattachWit c b).1.symm)).some
    let core (c : (H.induce Bᶜ).ConnectedComponent) : Set W :=
      {(root c).1} ∪ ⋃ b : attach c, {v : W | ∃ z ∈ (coreWalk c b).support, z.1 = v}
    have hcore_sub_c : ∀ c v, v ∈ core c →
        ∃ hv : v ∈ Bᶜ, (H.induce Bᶜ).connectedComponentMk ⟨v, hv⟩ = c := by
      intro c v hv
      rcases hv with rfl | hv
      · exact ⟨(root c).2, hroot c⟩
      · obtain ⟨b, z, hz, rfl⟩ := Set.mem_iUnion.mp hv
        refine ⟨z.2, ?_⟩
        have hr : (H.induce Bᶜ).Reachable (root c) z := ⟨(coreWalk c b).takeUntil z hz⟩
        exact (ConnectedComponent.sound hr).symm.trans (hroot c)
    have hcore_fin : ∀ c, (core c).Finite := fun c ↦ by
      have _ : Finite B := hBfin.to_subtype
      have _ : Finite (attach c) := Subtype.finite
      refine (Set.finite_singleton _).union (Set.finite_iUnion fun b ↦ ?_)
      exact ((List.finite_toSet (coreWalk c b).support).image Subtype.val).subset
        (fun v ⟨z, hz, hze⟩ ↦ ⟨z, hz, hze⟩)
    have hcore_conn : ∀ c, (H.induce (core c)).Connected := fun c ↦ by
      refine (connected_iff _).mpr ⟨fun y₁ y₂ ↦ ?_, ⟨⟨(root c).1, Or.inl rfl⟩⟩⟩
      have hto : ∀ y : core c, (H.induce (core c)).Reachable ⟨(root c).1, Or.inl rfl⟩ y := by
        intro y
        rcases y.2 with hy | hy
        · have : y = ⟨(root c).1, Or.inl rfl⟩ := Subtype.ext hy; rw [this]
        · obtain ⟨b, z, hz, hzv⟩ := Set.mem_iUnion.mp hy
          let w' := (coreWalk c b).takeUntil z hz
          let p := (w'.map { toFun := Subtype.val, map_rel' := id }).induce (core c)
            (fun v hv ↦ by
              rw [Walk.support_map] at hv
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
              exact Or.inr (Set.mem_iUnion.mpr
                ⟨b, u, (coreWalk c b).support_takeUntil_subset_support hz hu, rfl⟩))
          have hy_eq : (⟨z.1, Or.inr (Set.mem_iUnion.mpr ⟨b, z, hz, rfl⟩)⟩ : core c) = y :=
            Subtype.ext hzv
          exact hy_eq ▸ ⟨p⟩
      exact (hto y₁).symm.trans (hto y₂)
    let F : Set W := B ∪ ⋃ c : (H.induce Bᶜ).ConnectedComponent, core c
    have hFfin : F.Finite := hBfin.union (Set.finite_iUnion hcore_fin)
    obtain ⟨U, _, M, RM, ι, hPM, hι_inj, hι_adj, hι_int⟩ := hembed F hFfin
    let A : Set U := Set.range ι
    obtain ⟨R₁, hP₁, hrot₁⟩ := exists_isPlanarMap_deleteEdges_outside hPM A
    let M₁ := M.deleteEdges {e : Sym2 U | ∃ u ∈ e, u ∉ A}
    have hM₁_iso : ∀ u : U, u ∉ A → ∀ w : U, ¬ M₁.Adj u w := fun u hu w hadj ↦
      (deleteEdges_adj.mp hadj).2 ⟨u, Sym2.mem_mk_left u w, hu⟩
    obtain ⟨RA, hPRA, hrotA⟩ := isPlanarMap_induce_of_isolated_compl hP₁ A hM₁_iso
    let eFA : F ≃ A := Equiv.ofBijective (fun x ↦ ⟨ι x, ⟨x, rfl⟩⟩)
      ⟨fun _ _ h ↦ hι_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    let isoFA : H.induce F ≃g M₁.induce A :=
      { toEquiv := eFA
        map_rel_iff' := fun {x y} ↦ by
          change M₁.Adj (ι x) (ι y) ↔ H.Adj x.1 y.1
          rw [deleteEdges_adj, hι_adj]
          refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
          rintro ⟨u, hu, huA⟩
          rcases Sym2.mem_iff.mp hu with rfl | rfl
          · exact huA ⟨x, rfl⟩
          · exact huA ⟨y, rfl⟩ }
    let RF : (H.induce F).RotationScheme := isoFA.symm.mapRotationScheme RA
    have hPRF : RF.IsPlanarMap := isoFA.symm.isPlanarMap_mapRotationScheme.mpr hPRA
    let φ : F → H.CompContractV B := fun x ↦
      if hx : x.1 ∈ B then .inl ⟨x.1, hx⟩
      else .inr ((H.induce Bᶜ).connectedComponentMk ⟨x.1, hx⟩)
    have hφ_core : ∀ c (x : F), x.1 ∈ core c → φ x = .inr c := fun c x hx ↦ by
      obtain ⟨hnotB, hc⟩ := hcore_sub_c c x.1 hx
      have hnotB' : x.1 ∉ B := hnotB
      simp only [φ, hnotB', ↓reduceDIte, hc]
    have hφ_surj : Function.Surjective φ := by
      rintro (b | c)
      · exact ⟨⟨b.1, Or.inl b.2⟩, by simp [φ, b.2]⟩
      · exact ⟨⟨(root c).1, Or.inr (Set.mem_iUnion.mpr ⟨c, Or.inl rfl⟩)⟩,
          hφ_core c _ (Or.inl rfl)⟩
    have hφ_fib : ∀ y : H.CompContractV B, ((H.induce F).induce (φ ⁻¹' {y})).Connected := by
      rintro (b | c)
      · refine (connected_iff _).mpr ⟨fun x₁ x₂ ↦ ?_,
          ⟨⟨⟨b.1, Or.inl b.2⟩, by simp [φ, b.2]⟩⟩⟩
        have heq : ∀ x : (φ ⁻¹' {.inl b} : Set F), x.1.1 = b.1 := fun x ↦ by
          have hx : φ x.1 = .inl b := x.2
          by_cases hB : x.1.1 ∈ B
          · simp only [φ, hB, ↓reduceDIte] at hx
            exact congrArg Subtype.val (Sum.inl.inj hx)
          · simp [φ, hB] at hx
        have : x₁ = x₂ := Subtype.ext (Subtype.ext ((heq x₁).trans (heq x₂).symm))
        rw [this]
      · have hfib_eq : ∀ x : F, φ x = .inr c ↔ x.1 ∈ core c := fun x ↦ by
          constructor
          · intro hx
            by_cases hB : x.1 ∈ B
            · simp [φ, hB] at hx
            · simp only [φ, hB, ↓reduceDIte] at hx
              have hc : (H.induce Bᶜ).connectedComponentMk ⟨x.1, hB⟩ = c := Sum.inr.inj hx
              rcases x.2 with hB' | hU
              · exact (hB hB').elim
              · obtain ⟨c', hc'⟩ := Set.mem_iUnion.mp hU
                obtain ⟨_, hcc'⟩ := hcore_sub_c c' x.1 hc'
                have hceq : c' = c := hcc'.symm.trans hc
                exact hceq ▸ hc'
          · exact hφ_core c x
        refine (connected_iff _).mpr ⟨fun x₁ x₂ ↦ ?_,
          ⟨⟨⟨(root c).1, Or.inr (Set.mem_iUnion.mpr ⟨c, Or.inl rfl⟩)⟩,
            hφ_core c _ (Or.inl rfl)⟩⟩⟩
        obtain ⟨w⟩ := (hcore_conn c).preconnected
          ⟨x₁.1.1, (hfib_eq x₁.1).mp x₁.2⟩ ⟨x₂.1.1, (hfib_eq x₂.1).mp x₂.2⟩
        let ψ : H.induce (core c) →g (H.induce F).induce (φ ⁻¹' {.inr c}) :=
          { toFun := fun z ↦
              ⟨⟨z.1, Or.inr (Set.mem_iUnion.mpr ⟨c, z.2⟩)⟩, hφ_core c _ z.2⟩
            map_rel' := id }
        exact ⟨w.map ψ⟩
    have hφ_adj : ∀ y₁ y₂ : H.CompContractV B,
        (H.componentContract B).Adj y₁ y₂ ↔
          y₁ ≠ y₂ ∧ ∃ u v : F, φ u = y₁ ∧ φ v = y₂ ∧ (H.induce F).Adj u v := by
      intro y₁ y₂
      have hfib_core : ∀ c (u : F), φ u = .inr c → u.1 ∈ core c := fun c u hu ↦ by
        by_cases hB : u.1 ∈ B
        · simp [φ, hB] at hu
        · simp only [φ, hB, ↓reduceDIte] at hu
          rcases u.2 with hB' | hU
          · exact (hB hB').elim
          · obtain ⟨c', hc'⟩ := Set.mem_iUnion.mp hU
            obtain ⟨_, hcc'⟩ := hcore_sub_c c' u.1 hc'
            exact (hcc'.symm.trans (Sum.inr.inj hu)) ▸ hc'
      rcases y₁ with b₁ | c₁ <;> rcases y₂ with b₂ | c₂
      · rw [componentContract_adj_inl_inl]
        constructor
        · intro hadj
          exact ⟨fun h ↦ hadj.ne (congrArg Subtype.val (Sum.inl.inj h)),
            ⟨b₁.1, Or.inl b₁.2⟩, ⟨b₂.1, Or.inl b₂.2⟩, by simp [φ, b₁.2], by simp [φ, b₂.2], hadj⟩
        · rintro ⟨_, u, v, hu, hv, huv⟩
          have huB : u.1 = b₁.1 := by
            by_cases h : u.1 ∈ B
            · simp only [φ, h, ↓reduceDIte] at hu; exact congrArg Subtype.val (Sum.inl.inj hu)
            · simp [φ, h] at hu
          have hvB : v.1 = b₂.1 := by
            by_cases h : v.1 ∈ B
            · simp only [φ, h, ↓reduceDIte] at hv; exact congrArg Subtype.val (Sum.inl.inj hv)
            · simp [φ, h] at hv
          exact huB ▸ hvB ▸ huv
      · constructor
        · rintro ⟨_, u, hu, v, hv, hadj⟩
          have hu' : u = b₁.1 := hu
          obtain ⟨hvB, hvc⟩ := hv
          have hb_att : b₁ ∈ attach c₂ := ⟨⟨v, hvB⟩, hvc, hu' ▸ hadj⟩
          let w := attachWit c₂ ⟨b₁, hb_att⟩
          have hw_core : w.1 ∈ core c₂ :=
            Or.inr (Set.mem_iUnion.mpr ⟨⟨b₁, hb_att⟩, w, (coreWalk c₂ ⟨b₁, hb_att⟩).end_mem_support,
              rfl⟩)
          exact ⟨Sum.inl_ne_inr, ⟨b₁.1, Or.inl b₁.2⟩,
            ⟨w.1, Or.inr (Set.mem_iUnion.mpr ⟨c₂, hw_core⟩)⟩,
            by simp [φ, b₁.2], hφ_core c₂ _ hw_core, (hattachWit c₂ ⟨b₁, hb_att⟩).2⟩
        · rintro ⟨_, u, v, hu, hv, huv⟩
          have huB : u.1 = b₁.1 := by
            by_cases h : u.1 ∈ B
            · simp only [φ, h, ↓reduceDIte] at hu
              have hB_eq : (⟨u.1, h⟩ : B) = b₁ := Sum.inl.inj hu
              exact congrArg Subtype.val hB_eq
            · simp [φ, h] at hu
          obtain ⟨hvBc, hvc⟩ := hcore_sub_c c₂ v.1 (hfib_core c₂ v hv)
          exact ⟨Sum.inl_ne_inr, b₁.1, rfl, v.1, ⟨hvBc, hvc⟩, huB ▸ huv⟩
      · constructor
        · rintro ⟨_, u, hu, v, hv, hadj⟩
          obtain ⟨huB, huc⟩ := hu
          have hv' : v = b₂.1 := hv
          have hb_att : b₂ ∈ attach c₁ := ⟨⟨u, huB⟩, huc, (hv' ▸ hadj).symm⟩
          let w := attachWit c₁ ⟨b₂, hb_att⟩
          have hw_core : w.1 ∈ core c₁ :=
            Or.inr (Set.mem_iUnion.mpr ⟨⟨b₂, hb_att⟩, w, (coreWalk c₁ ⟨b₂, hb_att⟩).end_mem_support,
              rfl⟩)
          exact ⟨Sum.inr_ne_inl, ⟨w.1, Or.inr (Set.mem_iUnion.mpr ⟨c₁, hw_core⟩)⟩,
            ⟨b₂.1, Or.inl b₂.2⟩, hφ_core c₁ _ hw_core, by simp [φ, b₂.2],
            (hattachWit c₁ ⟨b₂, hb_att⟩).2.symm⟩
        · rintro ⟨_, u, v, hu, hv, huv⟩
          have hvB : v.1 = b₂.1 := by
            by_cases h : v.1 ∈ B
            · simp only [φ, h, ↓reduceDIte] at hv
              have hB_eq : (⟨v.1, h⟩ : B) = b₂ := Sum.inl.inj hv
              exact congrArg Subtype.val hB_eq
            · simp [φ, h] at hv
          obtain ⟨huBc, huc⟩ := hcore_sub_c c₁ u.1 (hfib_core c₁ u hu)
          exact ⟨Sum.inr_ne_inl, u.1, ⟨huBc, huc⟩, b₂.1, rfl, hvB ▸ huv⟩
      · constructor
        · intro hadj; exact (componentContract_not_adj_inr_inr _ _ hadj).elim
        · rintro ⟨hne, u, v, hu, hv, huv⟩
          obtain ⟨huBc, huc⟩ := hcore_sub_c c₁ u.1 (hfib_core c₁ u hu)
          obtain ⟨hvBc, hvc⟩ := hcore_sub_c c₂ v.1 (hfib_core c₂ v hv)
          have hadj_bc : (H.induce Bᶜ).Adj ⟨u.1, huBc⟩ ⟨v.1, hvBc⟩ := huv
          have hceq : c₁ = c₂ :=
            huc.symm.trans ((ConnectedComponent.sound hadj_bc.reachable).trans hvc)
          exact (hne (congrArg Sum.inr hceq)).elim
    let SF : Set F := {x : F | x.1 ∈ S}
    have hsing : ∀ x ∈ SF, (∀ u : F, φ u = φ x → u = x) ∧
        ∀ w : F, (H.induce F).Adj x w → ∀ u : F, φ u = φ w → u = w := by
      intro x hxS
      have huniqB : ∀ z : F, z.1 ∈ B → ∀ u : F, φ u = φ z → u = z := fun z hzB u hu ↦ by
        simp only [φ, hzB, ↓reduceDIte] at hu
        by_cases huB : u.1 ∈ B
        · simp only [huB, ↓reduceDIte] at hu
          have hB_eq : (⟨u.1, huB⟩ : B) = ⟨z.1, hzB⟩ := Sum.inl.inj hu
          have hval : u.1 = z.1 := congrArg (Subtype.val : B → W) hB_eq
          exact Subtype.ext hval
        · simp [huB] at hu
      exact ⟨huniqB x (hSB x.1 hxS).1, fun w hxw ↦ huniqB w ((hSB x.1 hxS).2 w.1 hxw)⟩
    have _ : Finite F := hFfin.to_subtype
    obtain ⟨RB, hPRB, hRB_agree⟩ :=
      exists_isPlanarMap_contractPartition hPRF (H.componentContract B) φ hφ_surj hφ_fib hφ_adj
        SF hsing
    refine ⟨RB, hPRB, fun d hv ↦ ?_⟩
    have hvB : d.fst ∈ B := (hSB d.fst hv).1
    have hwB : d.snd ∈ B := (hSB d.fst hv).2 d.snd d.adj
    have hrB : (R.rot d).snd ∈ B :=
      (hSB d.fst hv).2 (R.rot d).snd ((R.fst_rot d) ▸ (R.rot d).adj)
    let xF : F := ⟨d.fst, Or.inl hvB⟩
    let yF : F := ⟨d.snd, Or.inl hwB⟩
    let dF : (H.induce F).Dart := ⟨(xF, yF), d.adj⟩
    have hstep := hRB_agree dF hv
    have hφx : φ xF = .inl ⟨d.fst, hvB⟩ := by simp [φ, xF, hvB]
    have hφy : φ yF = .inl ⟨d.snd, hwB⟩ := by simp [φ, yF, hwB]
    have hx_int : ∀ w : W, H.Adj xF.1 w → w ∈ F := fun w hw ↦ Or.inl ((hSB d.fst hv).2 w hw)
    have hRF_snd : (RF.rot dF).snd.1 = (R.rot d).snd := by
      have hmap := Iso.mapRotationScheme_rot_apply isoFA.symm RA (isoFA.dartEquiv dF)
      have hinv : isoFA.symm.dartEquiv (isoFA.dartEquiv dF) = dF :=
        Dart.ext _ _ (Prod.ext (isoFA.symm_apply_apply _) (isoFA.symm_apply_apply _))
      rw [hinv] at hmap
      have h1 : (RF.rot dF).snd = isoFA.symm (RA.rot (isoFA.dartEquiv dF)).snd := by
        rw [hmap]; rfl
      have h2 : ι (RF.rot dF).snd = (RA.rot (isoFA.dartEquiv dF)).snd.1 := by
        have h3 := congrArg (fun z : F ↦ (isoFA z).1) h1
        have h4 : (isoFA (RF.rot dF).snd).1 = ι (RF.rot dF).snd := rfl
        rw [h4, isoFA.apply_symm_apply] at h3
        exact h3
      rw [hrotA] at h2
      have h3 : (R₁.rot ⟨((isoFA.dartEquiv dF).fst.1, (isoFA.dartEquiv dF).snd.1),
          (isoFA.dartEquiv dF).adj⟩).snd =
          (RM.rot ⟨(ι xF, ι yF), (hι_adj xF yF).mpr d.adj⟩).snd :=
        hrot₁ _ ⟨xF, rfl⟩ (fun u hu ↦ by
          obtain ⟨z, rfl⟩ := (hι_int xF hx_int).1 u hu
          exact ⟨z, rfl⟩)
      rw [h3] at h2
      obtain ⟨r, hrM, hrH⟩ := (hι_int xF hx_int).2 d rfl yF rfl ((hι_adj xF yF).mpr d.adj)
      rw [hrM] at h2
      have hreq : (RF.rot dF).snd = r := hι_inj h2
      rw [hreq, hrH]
    let dB : (H.componentContract B).Dart :=
      ⟨(.inl ⟨d.fst, hvB⟩, .inl ⟨d.snd, hwB⟩), (componentContract_adj_inl_inl _ _).mpr d.adj⟩
    let dB' : (H.componentContract B).Dart :=
      ⟨(φ xF, φ yF), (hφ_adj _ _).mpr
        ⟨fun h ↦ d.adj.ne (congrArg Subtype.val ((hsing xF hv).1 yF h.symm).symm),
        xF, yF, rfl, rfl, d.adj⟩⟩
    have hdB_eq : dB = dB' := Dart.ext _ _ (Prod.ext hφx.symm hφy.symm)
    change (RB.rot dB).fst = _ ∧ (RB.rot dB).snd = _
    rw [hdB_eq]
    refine ⟨hstep.1.trans hφx, hstep.2.trans ?_⟩
    have hrfB : (RF.rot dF).snd.1 ∈ B := hRF_snd ▸ hrB
    simp only [φ, hrfB, ↓reduceDIte]
    exact congrArg Sum.inl (Subtype.ext hRF_snd)
  · -- Part 2: `H.IsWagnerPlanar`.
    have hnot_fin : ∀ (K_V : Type) [Finite K_V] (K : SimpleGraph K_V),
        (∀ (U : Type u) [Finite U] (M : SimpleGraph U) (RM : M.RotationScheme),
          RM.IsPlanarMap → ¬ K.IsMinor M) → ¬ K.IsMinor H := by
      intro K_V _ K hno hKH
      obtain ⟨F, hFfin, hKF⟩ := isMinor_induce_finite_of_isMinor hKH
      obtain ⟨U, _, M, RM, ι, hPM, hι_inj, hι_adj, _⟩ := hembed F hFfin
      have hKM : K.IsMinor M := by
        obtain ⟨B, hBne, hBconn, hBdisj, hBadj⟩ := (isMinor_iff K (H.induce F)).mp hKF
        refine (isMinor_iff K M).mpr ⟨fun a ↦ ι '' B a, ?_, ?_, ?_, ?_⟩
        · intro a; exact (hBne a).image ι
        · intro a
          obtain ⟨x₀, hx₀⟩ := hBne a
          refine (connected_iff _).mpr ⟨?_, ⟨⟨ι x₀, x₀, hx₀, rfl⟩⟩⟩
          rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
          obtain ⟨w⟩ := (hBconn a).preconnected ⟨x, hx⟩ ⟨y, hy⟩
          let f : (H.induce F).induce (B a) →g M.induce (ι '' B a) :=
            { toFun := fun z ↦ ⟨ι z.1, z.1, z.2, rfl⟩
              map_rel' := fun hz ↦ (hι_adj _ _).mpr hz }
          exact ⟨w.map f⟩
        · intro a b hab
          refine Set.disjoint_left.mpr ?_
          rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
          exact Set.disjoint_left.mp (hBdisj hab) hx (hι_inj hxy ▸ hy)
        · intro a b hab
          obtain ⟨x, hx, y, hy, hxy⟩ := hBadj hab
          exact ⟨ι x, ⟨x, hx, rfl⟩, ι y, ⟨y, hy, rfl⟩, (hι_adj x y).mpr hxy⟩
      exact hno U M RM hPM hKM
    refine ⟨hnot_fin (Fin 5) (completeGraph (Fin 5)) (fun U _ M RM hPM ↦ hPM.isWagnerPlanar.1),
      hnot_fin (Fin 3 ⊕ Fin 3) (completeBipartiteGraph (Fin 3) (Fin 3))
        (fun U _ M RM hPM ↦ hPM.isWagnerPlanar.2)⟩

end MasterLocalPlanar

end SimpleGraph
