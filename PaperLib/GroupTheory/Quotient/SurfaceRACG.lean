module

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.GroupTheory.Quotient.Hopfian
public import TauCeti.GroupTheory.SurfaceGroup.Basic

import TauCeti.GroupTheory.SurfaceGroup.LowGenus

/-!
# Embeddability of Surface Groups and Free Products into Finite Right-Angled Coxeter Groups

`Group.EmbedsInFiniteRACG` characterizes groups embedding into the right-angled Coxeter group of a
finite simple graph. We prove permanence, residual finiteness, Hopficity, and free-product closure,
develop Klein four-group semidirect representations and presented-group endomorphism descent, and
construct explicit finite RACG embeddings for free groups and closed surface groups.

## Main declarations
* `SimpleGraph.racgCongr`, `Group.EmbedsInFiniteRACG`, `Group.EmbedsInFiniteRACG.of_injective_racg`,
  `Group.embedsInFiniteRACG_iff_exists_fin`, `Group.embedsInFiniteRACG_iff_univ`,
  `Group.EmbedsInFiniteRACG.of_injective`, `MulEquiv.embedsInFiniteRACG_iff`,
  `Group.EmbedsInFiniteRACG.residuallyFinite`, `Group.EmbedsInFiniteRACG.isHopfian`,
  `Group.multiplicativeIntToEdgelessFinTwoRACG`, `Group.not_embedsInFiniteRACG_multiplicative_rat`
* `Group.kleinFourAction`, `Group.kleinFourPerm`, `Group.kleinFourLeftReg`,
  `SimpleGraph.injective_of_racgLift_comp_eq_kleinFourLeftReg`, `PresentedGroup.endomorphismLift`,
  `FreeGroup.toEdgelessBoolRACG`, `FreeGroup.toEdgelessBoolRACG_injective`
* `TauCeti.SurfaceGroup.nonorientableRACGGraph`, `TauCeti.SurfaceGroup.Nonorientable.toRACGHom`,
  `TauCeti.SurfaceGroup.Nonorientable.toRACGHom_injective`,
  `TauCeti.SurfaceGroup.orientableRACGGraph`, `TauCeti.SurfaceGroup.orientableRACGQ`,
  `TauCeti.SurfaceGroup.Orientable.toRACGHom`, `Group.instEmbedsInFiniteRACGMultiplicativeZModTwo`,
  `TauCeti.SurfaceGroup.Orientable.toRACGHom_injective`
* `SimpleGraph.coprodIRACGEquiv`, `Monoid.Coprod.instEmbedsInFiniteRACG`,
  `Monoid.CoprodI.instEmbedsInFiniteRACG`,
  `Monoid.Coprod.surface_freeGroup_embedsInFiniteRACG_residuallyFinite_isHopfian`
-/
public section

/-! ### Part 1: Graph Isomorphisms and Embeddability into Finite Right-Angled Coxeter Groups -/
namespace SimpleGraph
section RacgCongr
variable {V W X : Type*} {Γ : SimpleGraph V} {Δ : SimpleGraph W} {Ω : SimpleGraph X}
/-- Multiplicative isomorphism `W(Γ) ≃* W(Δ)` induced by a graph isomorphism `e : Γ ≃g Δ`. -/
noncomputable def racgCongr (e : Γ ≃g Δ) :
    Γ.RightAngledCoxeterGroup ≃* Δ.RightAngledCoxeterGroup := MonoidHom.toMulEquiv
    (Γ.racgLift (fun v ↦ Δ.racgSimple (e v)) (fun v ↦ Δ.racgSimple_mul_self (e v))
      fun h ↦ Δ.commute_racgSimple_of_adj (e.map_adj_iff.mpr h))
    (Δ.racgLift (fun w ↦ Γ.racgSimple (e.symm w)) (fun w ↦ Γ.racgSimple_mul_self (e.symm w))
      fun h ↦ Γ.commute_racgSimple_of_adj (e.symm.map_adj_iff.mpr h))
    (Γ.racg_hom_ext fun v ↦ by simp) (Δ.racg_hom_ext fun w ↦ by simp)

/-- Definitional unfolding of `SimpleGraph.racgCongr`. -/
theorem racgCongr_def (e : Γ ≃g Δ) : racgCongr e = MonoidHom.toMulEquiv
    (Γ.racgLift (fun v ↦ Δ.racgSimple (e v)) (fun v ↦ Δ.racgSimple_mul_self (e v))
      fun h ↦ Δ.commute_racgSimple_of_adj (e.map_adj_iff.mpr h))
    (Δ.racgLift (fun w ↦ Γ.racgSimple (e.symm w)) (fun w ↦ Γ.racgSimple_mul_self (e.symm w))
      fun h ↦ Γ.commute_racgSimple_of_adj (e.symm.map_adj_iff.mpr h))
    (Γ.racg_hom_ext fun v ↦ by simp) (Δ.racg_hom_ext fun w ↦ by simp) := by rfl

/-- Evaluating `SimpleGraph.racgCongr e` on a Coxeter generator `Γ.racgSimple v`. -/
@[simp, grind =] theorem racgCongr_racgSimple (e : Γ ≃g Δ) (v : V) :
    racgCongr e (Γ.racgSimple v) = Δ.racgSimple (e v) := by
  exact Γ.racgLift_racgSimple _ _ (fun h ↦ Δ.commute_racgSimple_of_adj (e.map_adj_iff.mpr h)) v

/-- Evaluating `(SimpleGraph.racgCongr e).symm` on a Coxeter generator `Δ.racgSimple w`. -/
@[simp, grind =] theorem racgCongr_symm_racgSimple (e : Γ ≃g Δ) (w : W) :
    (racgCongr e).symm (Δ.racgSimple w) = Γ.racgSimple (e.symm w) := by
  exact Δ.racgLift_racgSimple _ _ (fun h ↦ Γ.commute_racgSimple_of_adj (e.symm.map_adj_iff.mpr h)) w

/-- The identity graph isomorphism induces the identity automorphism on `W(Γ)`. -/
@[simp, grind =] theorem racgCongr_refl :
    racgCongr (Iso.refl : Γ ≃g Γ) = MulEquiv.refl Γ.RightAngledCoxeterGroup :=
  MulEquiv.toMonoidHom_injective (Γ.racg_hom_ext fun v ↦ by simp)

/-- Composition of graph isomorphisms induces composition of right-angled Coxeter isomorphisms. -/
theorem racgCongr_trans (e₁ : Γ ≃g Δ) (e₂ : Δ ≃g Ω) :
    racgCongr (e₁.trans e₂) = (racgCongr e₁).trans (racgCongr e₂) :=
  MulEquiv.toMonoidHom_injective (Γ.racg_hom_ext fun v ↦ by simp)
end RacgCongr
end SimpleGraph
section EmbedsInFiniteRACG
universe u v
/-- `G` embeds into a finite RACG if there exists an injective `G →* W(Γ)` for a finite `Γ`. -/
class Group.EmbedsInFiniteRACG (G : Type u) [Group G] : Prop where
  /-- Existence of a finite simple graph `Γ` and an injective homomorphism `G →* W(Γ)`. -/
  exists_injective : ∃ (V : Type) (_ : Finite V) (Γ : SimpleGraph V)
    (f : G →* Γ.RightAngledCoxeterGroup), Function.Injective f

/-- Unfolding characterization of `Group.EmbedsInFiniteRACG`. -/
@[simp, grind =] theorem Group.embedsInFiniteRACG_iff (G : Type u) [Group G] :
    Group.EmbedsInFiniteRACG G ↔ ∃ (V : Type) (_ : Finite V) (Γ : SimpleGraph V)
      (f : G →* Γ.RightAngledCoxeterGroup), Function.Injective f :=
  ⟨(·.exists_injective), fun h ↦ ⟨h⟩⟩

/-- Any injective `G →* W(Γ)` on a finite `V` in any universe witnesses `EmbedsInFiniteRACG G`. -/
theorem Group.EmbedsInFiniteRACG.of_injective_racg {G : Type u} [Group G] {V : Type v} [Finite V]
    {Γ : SimpleGraph V} (f : G →* Γ.RightAngledCoxeterGroup) (hf : Function.Injective f) :
    Group.EmbedsInFiniteRACG G := let iso := (SimpleGraph.Iso.comap (Finite.equivFin V).symm Γ).symm
  ⟨⟨Fin (Nat.card V), inferInstance, _, (SimpleGraph.racgCongr iso).toMonoidHom.comp f,
    (SimpleGraph.racgCongr iso).injective.comp hf⟩⟩

/-- `G` embeds into a finite RACG iff it embeds into `W(Γ)` for some `Γ : SimpleGraph (Fin n)`. -/
theorem Group.embedsInFiniteRACG_iff_exists_fin (G : Type u) [Group G] :
    Group.EmbedsInFiniteRACG G ↔ ∃ (n : ℕ) (Γ : SimpleGraph (Fin n))
      (f : G →* Γ.RightAngledCoxeterGroup), Function.Injective f := by
  refine ⟨fun ⟨⟨V, hV, Γ, f, hf⟩⟩ ↦ ?_, fun ⟨n, Γ, f, hf⟩ ↦ ⟨⟨Fin n, inferInstance, Γ, f, hf⟩⟩⟩
  let iso := (SimpleGraph.Iso.comap (Finite.equivFin V).symm Γ).symm
  exact ⟨Nat.card V, _, (SimpleGraph.racgCongr iso).toMonoidHom.comp f,
    (SimpleGraph.racgCongr iso).injective.comp hf⟩

/-- Universe-polymorphic characterization of `Group.EmbedsInFiniteRACG` in any universe `v`. -/
theorem Group.embedsInFiniteRACG_iff_univ (G : Type u) [Group G] :
    Group.EmbedsInFiniteRACG G ↔ ∃ (V : Type v) (_ : Finite V) (Γ : SimpleGraph V)
      (f : G →* Γ.RightAngledCoxeterGroup), Function.Injective f := by
  refine ⟨fun h ↦ ?_, fun ⟨V, hV, Γ, f, hf⟩ ↦ @EmbedsInFiniteRACG.of_injective_racg G _ V hV Γ f hf⟩
  obtain ⟨n, Γ, f, hf⟩ := (Group.embedsInFiniteRACG_iff_exists_fin G).mp h
  let iso := (SimpleGraph.Iso.comap (Equiv.ulift.{v} (α := Fin n)) Γ).symm
  exact ⟨ULift.{v} (Fin n), inferInstance, _, (SimpleGraph.racgCongr iso).toMonoidHom.comp f,
    (SimpleGraph.racgCongr iso).injective.comp hf⟩
end EmbedsInFiniteRACG
namespace SimpleGraph
/-- Every right-angled Coxeter group on a finite simple graph embeds into a finite RACG. -/
instance instEmbedsInFiniteRACGRightAngledCoxeterGroup {V : Type*} [Finite V]
    (Γ : SimpleGraph V) : Group.EmbedsInFiniteRACG Γ.RightAngledCoxeterGroup :=
  .of_injective_racg (MonoidHom.id _) Function.injective_id

/-- Every right-angled Artin group on a finite simple graph embeds into a finite RACG. -/
instance instEmbedsInFiniteRACGRightAngledArtinGroup {V : Type*} [Finite V]
    (Γ : SimpleGraph V) : Group.EmbedsInFiniteRACG Γ.RightAngledArtinGroup :=
  .of_injective_racg Γ.davisJanuszkiewiczHom Γ.davisJanuszkiewiczHom_injective
end SimpleGraph
/-- Embeddability into a finite RACG pulls back along injective group homomorphisms. -/
theorem Group.EmbedsInFiniteRACG.of_injective {G H : Type*} [Group G] [Group H]
    [Group.EmbedsInFiniteRACG H] (f : G →* H) (hf : Function.Injective f) :
    Group.EmbedsInFiniteRACG G := let ⟨V, hV, Γ, g, hg⟩ := exists_injective (G := H)
  ⟨⟨V, hV, Γ, g.comp f, hg.comp hf⟩⟩

/-- Embeddability into a finite right-angled Coxeter group is invariant under group isomorphism. -/
theorem MulEquiv.embedsInFiniteRACG_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.EmbedsInFiniteRACG G ↔ Group.EmbedsInFiniteRACG H :=
  ⟨fun _ ↦ .of_injective e.symm.toMonoidHom e.symm.injective,
   fun _ ↦ .of_injective e.toMonoidHom e.injective⟩

/-- Every group that embeds into a finite right-angled Coxeter group is residually finite. -/
theorem Group.EmbedsInFiniteRACG.residuallyFinite {G : Type*} [Group G]
    [Group.EmbedsInFiniteRACG G] : Group.ResiduallyFinite G :=
  let ⟨_, _, _, f, hf⟩ := exists_injective (G := G); .of_injective (f := f) hf

/-- Every finitely generated group embedding into a finite right-angled Coxeter group is Hopfian. -/
theorem Group.EmbedsInFiniteRACG.isHopfian {G : Type*} [Group G] [Group.FG G]
    [Group.EmbedsInFiniteRACG G] : Group.IsHopfian G := by
  have := residuallyFinite (G := G); exact inferInstance

/-- Homomorphism `Multiplicative ℤ →* W(⊥_{Fin 2})` sending `ofAdd n` to `(s_1 * s_0) ^ n`. -/
noncomputable def Group.multiplicativeIntToEdgelessFinTwoRACG :
    Multiplicative ℤ →* (⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup :=
  zpowersHom _ ((⊥ : SimpleGraph (Fin 2)).racgSimple 1 * (⊥ : SimpleGraph (Fin 2)).racgSimple 0)

/-- Definitional unfolding of `Group.multiplicativeIntToEdgelessFinTwoRACG`. -/
theorem Group.multiplicativeIntToEdgelessFinTwoRACG_def :
    Group.multiplicativeIntToEdgelessFinTwoRACG = zpowersHom _
      ((⊥ : SimpleGraph (Fin 2)).racgSimple 1 * (⊥ : SimpleGraph (Fin 2)).racgSimple 0) := by rfl

/-- Evaluating `Group.multiplicativeIntToEdgelessFinTwoRACG` on `Multiplicative.ofAdd n`. -/
@[simp, grind =] theorem Group.multiplicativeIntToEdgelessFinTwoRACG_ofAdd (n : ℤ) :
    Group.multiplicativeIntToEdgelessFinTwoRACG (.ofAdd n) =
      ((⊥ : SimpleGraph (Fin 2)).racgSimple 1 *
        (⊥ : SimpleGraph (Fin 2)).racgSimple 0) ^ n := by rfl

/-- `Group.multiplicativeIntToEdgelessFinTwoRACG` is injective (`s_1 * s_0` has infinite order). -/
theorem Group.multiplicativeIntToEdgelessFinTwoRACG_injective :
    Function.Injective Group.multiplicativeIntToEdgelessFinTwoRACG := by
  have hord : orderOf ((⊥ : SimpleGraph (Fin 2)).racgSimple 1 *
      (⊥ : SimpleGraph (Fin 2)).racgSimple 0) = 0 := by
    rw [SimpleGraph.racgSimple_def, SimpleGraph.racgSimple_def,
      CoxeterSystem.orderOf_simple_mul_simple]
    exact SimpleGraph.rightAngledCoxeterMatrix_apply_of_not_adj ⊥ (by decide) (by simp)
  refine (injective_iff_map_eq_one _).mpr fun x hx ↦ ?_
  by_contra hx1; exact (orderOf_eq_zero_iff.mp hord) (isOfFinOrder_iff_zpow_eq_one.mpr
    ⟨Multiplicative.toAdd x, fun h0 ↦ hx1 (Multiplicative.toAdd.injective h0), hx⟩)
namespace Group
/-- `Multiplicative ℤ` embeds into a finite right-angled Coxeter group. -/
instance instEmbedsInFiniteRACGMultiplicativeInt :
    Group.EmbedsInFiniteRACG (Multiplicative ℤ) := .of_injective_racg
  Group.multiplicativeIntToEdgelessFinTwoRACG Group.multiplicativeIntToEdgelessFinTwoRACG_injective
end Group
/-- `Multiplicative ℚ` does not embed into any finite right-angled Coxeter group. -/
theorem Group.not_embedsInFiniteRACG_multiplicative_rat :
    ¬ Group.EmbedsInFiniteRACG (Multiplicative ℚ) := fun h ↦
  AddGroup.not_residuallyFinite_rat (Group.residuallyFinite_multiplicative_iff.mp
    (@Group.EmbedsInFiniteRACG.residuallyFinite (Multiplicative ℚ) _ h))

/-! ### Part 2: Klein Four-Group Representations, Endomorphism Descent, and Free Groups -/
namespace Group
section KleinFourAction
variable {G : Type*} [Group G] (αx αy : G →* G)
/-- Action of `(b₁, b₂) ∈ Bool × Bool` on `G` generated by `αx, αy : G →* G`. -/
def kleinFourAction (b₁ b₂ : Bool) : G →* G := match b₁, b₂ with
  | false, false => .id G | true, false => αx | false, true => αy | true, true => αx.comp αy

/-- Definitional unfolding of `Group.kleinFourAction`. -/
theorem kleinFourAction_def (b₁ b₂ : Bool) : kleinFourAction αx αy b₁ b₂ = match b₁, b₂ with
  | false, false => .id G | true, false => αx | false, true => αy | true, true => αx.comp αy := by
  rfl

/-- Evaluating `Group.kleinFourAction αx αy false false` acts as the identity. -/
@[simp, grind =] theorem kleinFourAction_false_false (g : G) :
    kleinFourAction αx αy false false g = g := by rfl

/-- Evaluating `Group.kleinFourAction αx αy true false` applies `αx`. -/
@[simp, grind =] theorem kleinFourAction_true_false (g : G) :
    kleinFourAction αx αy true false g = αx g := by rfl

/-- Evaluating `Group.kleinFourAction αx αy false true` applies `αy`. -/
@[simp, grind =] theorem kleinFourAction_false_true (g : G) :
    kleinFourAction αx αy false true g = αy g := by rfl

/-- Evaluating `Group.kleinFourAction αx αy true true` applies `αx ∘ αy`. -/
@[simp, grind =] theorem kleinFourAction_true_true (g : G) :
    kleinFourAction αx αy true true g = αx (αy g) := by rfl

/-- Composition law for `Group.kleinFourAction` under commuting involutive endomorphisms. -/
theorem kleinFourAction_comp {αx αy : G →* G} (hαx : αx.comp αx = MonoidHom.id G)
    (hαy : αy.comp αy = MonoidHom.id G) (hcomm : αx.comp αy = αy.comp αx) (b₁ c₁ b₂ c₂ : Bool) :
    (kleinFourAction αx αy b₁ c₁).comp (kleinFourAction αx αy b₂ c₂) =
      kleinFourAction αx αy (Bool.xor b₁ b₂) (Bool.xor c₁ c₂) := by
  cases b₁ <;> cases c₁ <;> cases b₂ <;> cases c₂ <;>
    simp only [Bool.xor_false, Bool.false_xor, Bool.xor_self] <;> dsimp [kleinFourAction] <;>
    try simp only [MonoidHom.comp_id]
  · exact hαy
  · exact hcomm.symm
  · rw [← MonoidHom.comp_assoc, ← hcomm, MonoidHom.comp_assoc, hαy, MonoidHom.comp_id]
  · exact hαx
  · rw [← MonoidHom.comp_assoc, hαx, MonoidHom.id_comp]
  · rw [MonoidHom.comp_assoc, hαy, MonoidHom.comp_id]
  · rw [hcomm, MonoidHom.comp_assoc, hαx, MonoidHom.comp_id]
  · rw [MonoidHom.comp_assoc, ← MonoidHom.comp_assoc αy, ← hcomm, MonoidHom.comp_assoc, hαy,
      MonoidHom.comp_id, hαx]
end KleinFourAction
section KleinFourPerm
variable {G : Type*} [Group G] (αx αy : G →* G) (hαx : αx.comp αx = MonoidHom.id G)
  (hαy : αy.comp αy = MonoidHom.id G) (hcomm : αx.comp αy = αy.comp αx)
private lemma kleinFourAction_involutive {αx αy : G →* G} (hαx : αx.comp αx = MonoidHom.id G)
    (hαy : αy.comp αy = MonoidHom.id G) (hcomm : αx.comp αy = αy.comp αx) (b₁ b₂ : Bool) (x : G) :
    kleinFourAction αx αy b₁ b₂ (kleinFourAction αx αy b₁ b₂ x) = x := by
  simpa [Bool.xor_self] using DFunLike.congr_fun (kleinFourAction_comp hαx hαy hcomm b₁ b₂ b₁ b₂) x

/-- Semidirect permutation `π(h, b₁, b₂)` on `G × Bool × Bool` for commuting involutions. -/
def kleinFourPerm (h : G) (b₁ b₂ : Bool) : Equiv.Perm (G × Bool × Bool) where
  toFun p := (h * kleinFourAction αx αy b₁ b₂ p.1, Bool.xor b₁ p.2.1, Bool.xor b₂ p.2.2)
  invFun p := (kleinFourAction αx αy b₁ b₂ (h⁻¹ * p.1), Bool.xor b₁ p.2.1, Bool.xor b₂ p.2.2)
  left_inv := fun ⟨g, c₁, c₂⟩ ↦ Prod.ext
    (by dsimp only; rw [inv_mul_cancel_left, kleinFourAction_involutive hαx hαy hcomm])
    (Prod.ext (by cases b₁ <;> cases c₁ <;> rfl) (by cases b₂ <;> cases c₂ <;> rfl))
  right_inv := fun ⟨g, c₁, c₂⟩ ↦ Prod.ext
    (by dsimp only; rw [kleinFourAction_involutive hαx hαy hcomm, mul_inv_cancel_left])
    (Prod.ext (by cases b₁ <;> cases c₁ <;> rfl) (by cases b₂ <;> cases c₂ <;> rfl))

/-- Pointwise unfolding of `Group.kleinFourPerm`. -/
theorem kleinFourPerm_def (h : G) (b₁ b₂ : Bool) (p : G × Bool × Bool) :
    kleinFourPerm αx αy hαx hαy hcomm h b₁ b₂ p =
      (h * kleinFourAction αx αy b₁ b₂ p.1, Bool.xor b₁ p.2.1, Bool.xor b₂ p.2.2) := by rfl

/-- Evaluating `Group.kleinFourPerm` on a triple `(g, c₁, c₂)`. -/
@[simp, grind =] theorem kleinFourPerm_apply (h g : G) (b₁ b₂ c₁ c₂ : Bool) :
    kleinFourPerm αx αy hαx hαy hcomm h b₁ b₂ (g, c₁, c₂) =
      (h * kleinFourAction αx αy b₁ b₂ g, Bool.xor b₁ c₁, Bool.xor b₂ c₂) := by rfl

/-- `Group.kleinFourPerm` at `(1, false, false)` is the identity permutation. -/
@[simp, grind =] theorem kleinFourPerm_one :
    kleinFourPerm αx αy hαx hαy hcomm 1 false false = 1 := by ext ⟨g, c₁, c₂⟩ <;> simp

/-- Semidirect multiplication formula for `Group.kleinFourPerm`. -/
theorem kleinFourPerm_mul (h₁ : G) (b₁ c₁ : Bool) (h₂ : G) (b₂ c₂ : Bool) :
    kleinFourPerm αx αy hαx hαy hcomm h₁ b₁ c₁ * kleinFourPerm αx αy hαx hαy hcomm h₂ b₂ c₂ =
      kleinFourPerm αx αy hαx hαy hcomm (h₁ * kleinFourAction αx αy b₁ c₁ h₂)
        (Bool.xor b₁ b₂) (Bool.xor c₁ c₂) := by
  ext ⟨g, d₁, d₂⟩ <;> simp only [Equiv.Perm.mul_apply, kleinFourPerm_apply, map_mul, mul_assoc]
  · rw [← MonoidHom.comp_apply, kleinFourAction_comp hαx hαy hcomm]
  · cases b₁ <;> cases b₂ <;> cases d₁ <;> rfl
  · cases c₁ <;> cases c₂ <;> cases d₂ <;> rfl

private lemma kleinFourPerm_mul_self_eq_one {h : G} {b₁ b₂ : Bool}
    (hh : h * kleinFourAction αx αy b₁ b₂ h = 1) :
    kleinFourPerm αx αy hαx hαy hcomm h b₁ b₂ * kleinFourPerm αx αy hαx hαy hcomm h b₁ b₂ = 1 := by
  rw [kleinFourPerm_mul, hh, Bool.xor_self, Bool.xor_self, kleinFourPerm_one]

private lemma kleinFourPerm_commute {h₁ : G} {b₁ c₁ : Bool} {h₂ : G} {b₂ c₂ : Bool}
    (h : h₁ * kleinFourAction αx αy b₁ c₁ h₂ = h₂ * kleinFourAction αx αy b₂ c₂ h₁) :
    Commute (kleinFourPerm αx αy hαx hαy hcomm h₁ b₁ c₁)
      (kleinFourPerm αx αy hαx hαy hcomm h₂ b₂ c₂) := by
  rw [commute_iff_eq, kleinFourPerm_mul, kleinFourPerm_mul, h, Bool.xor_comm b₁ b₂,
    Bool.xor_comm c₁ c₂]

/-- Left-regular homomorphism `G →* Equiv.Perm (G × Bool × Bool)` via `g ↦ π(g, false, false)`. -/
def kleinFourLeftReg : G →* Equiv.Perm (G × Bool × Bool) where
  toFun g := kleinFourPerm αx αy hαx hαy hcomm g false false
  map_one' := kleinFourPerm_one αx αy hαx hαy hcomm
  map_mul' _ _ := by rw [kleinFourPerm_mul]; rfl

/-- Definitional unfolding of `Group.kleinFourLeftReg`. -/
theorem kleinFourLeftReg_def (g : G) : kleinFourLeftReg αx αy hαx hαy hcomm g =
    kleinFourPerm αx αy hαx hαy hcomm g false false := by rfl

/-- Evaluating `Group.kleinFourLeftReg` on `(x, c₁, c₂)` multiplies `x` on the left by `g`. -/
@[simp, grind =] theorem kleinFourLeftReg_apply (g x : G) (c₁ c₂ : Bool) :
    kleinFourLeftReg αx αy hαx hαy hcomm g (x, c₁, c₂) = (g * x, c₁, c₂) := by
  simp [kleinFourLeftReg]

/-- The left-regular homomorphism `Group.kleinFourLeftReg` is injective. -/
theorem kleinFourLeftReg_injective : Function.Injective (kleinFourLeftReg αx αy hαx hαy hcomm) :=
  fun _ _ h ↦ by simpa using congrArg Prod.fst (Equiv.Perm.ext_iff.mp h (1, false, false))
end KleinFourPerm
end Group
/-- Right-angled Coxeter group injectivity criterion via `Group.kleinFourLeftReg`. -/
theorem SimpleGraph.injective_of_racgLift_comp_eq_kleinFourLeftReg {V : Type*} (Γ : SimpleGraph V)
    {G : Type*} [Group G] (αx αy : G →* G) (hαx : αx.comp αx = MonoidHom.id G)
    (hαy : αy.comp αy = MonoidHom.id G) (hcomm : αx.comp αy = αy.comp αx)
    (φ : G →* Γ.RightAngledCoxeterGroup) (ρ : V → Equiv.Perm (G × Bool × Bool))
    (hsq : ∀ v : V, ρ v * ρ v = 1) (hadj : ∀ {u v : V}, Γ.Adj u v → Commute (ρ u) (ρ v))
    (hcomp : (Γ.racgLift ρ hsq hadj).comp φ = Group.kleinFourLeftReg αx αy hαx hαy hcomm) :
    Function.Injective φ := Function.Injective.of_comp (f := Γ.racgLift ρ hsq hadj) <| by
    change Function.Injective ((Γ.racgLift ρ hsq hadj).comp φ)
    rw [hcomp]; exact Group.kleinFourLeftReg_injective αx αy hαx hαy hcomm
namespace PresentedGroup
section EndomorphismLift
variable {S : Type*} {rels : Set (FreeGroup S)}
/-- A relation-preserving endomorphism of `FreeGroup S` descends to `PresentedGroup rels`. -/
def endomorphismLift (f : FreeGroup S →* FreeGroup S)
    (hf : ∀ r ∈ rels, PresentedGroup.mk rels (f r) = 1) :
    PresentedGroup rels →* PresentedGroup rels :=
  PresentedGroup.toGroup (f := fun s ↦ PresentedGroup.mk rels (f (FreeGroup.of s))) <| by
    have hlift : FreeGroup.lift (fun s ↦ PresentedGroup.mk rels (f (FreeGroup.of s))) =
        (PresentedGroup.mk rels).comp f := FreeGroup.ext_hom _ _ fun _ ↦ FreeGroup.lift_apply_of
    intro r hr; rw [hlift, MonoidHom.comp_apply]; exact hf r hr

/-- Definitional unfolding of `PresentedGroup.endomorphismLift`. -/
theorem endomorphismLift_def (f : FreeGroup S →* FreeGroup S)
    (hf : ∀ r ∈ rels, PresentedGroup.mk rels (f r) = 1) : endomorphismLift f hf =
      PresentedGroup.toGroup (f := fun s ↦ PresentedGroup.mk rels (f (FreeGroup.of s))) (by
        have hlift : FreeGroup.lift (fun s ↦ PresentedGroup.mk rels (f (FreeGroup.of s))) =
            (PresentedGroup.mk rels).comp f := FreeGroup.ext_hom _ _ fun _ ↦ FreeGroup.lift_apply_of
        intro r hr; rw [hlift, MonoidHom.comp_apply]; exact hf r hr) := by rfl

/-- Evaluating `PresentedGroup.endomorphismLift f hf` on a generator `of s`. -/
@[simp, grind =] theorem endomorphismLift_of (f : FreeGroup S →* FreeGroup S)
    (hf : ∀ r ∈ rels, PresentedGroup.mk rels (f r) = 1) (s : S) :
    endomorphismLift f hf (.of s) = .mk rels (f (.of s)) := PresentedGroup.toGroup.of _

/-- Intertwining identity `(endomorphismLift f hf).comp (mk rels) = (mk rels).comp f`. -/
@[simp, grind =] theorem endomorphismLift_comp_mk (f : FreeGroup S →* FreeGroup S)
    (hf : ∀ r ∈ rels, PresentedGroup.mk rels (f r) = 1) :
    (endomorphismLift f hf).comp (PresentedGroup.mk rels) = (PresentedGroup.mk rels).comp f :=
  FreeGroup.ext_hom _ _ fun s ↦ endomorphismLift_of f hf s

/-- Evaluating `PresentedGroup.endomorphismLift f hf` on `PresentedGroup.mk rels w`. -/
@[simp, grind =] theorem endomorphismLift_mk (f : FreeGroup S →* FreeGroup S)
    (hf : ∀ r ∈ rels, PresentedGroup.mk rels (f r) = 1) (w : FreeGroup S) :
    endomorphismLift f hf (PresentedGroup.mk rels w) = PresentedGroup.mk rels (f w) :=
  DFunLike.congr_fun (endomorphismLift_comp_mk f hf) w

/-- Uniqueness of `PresentedGroup.endomorphismLift` intertwining `PresentedGroup.mk rels`. -/
theorem endomorphismLift_unique {f : FreeGroup S →* FreeGroup S}
    (hf : ∀ r ∈ rels, PresentedGroup.mk rels (f r) = 1)
    {g : PresentedGroup rels →* PresentedGroup rels}
    (hg : g.comp (PresentedGroup.mk rels) = (PresentedGroup.mk rels).comp f) :
    g = endomorphismLift f hf := (MonoidHom.cancel_right (PresentedGroup.mk_surjective rels)).mp
    (hg.trans (endomorphismLift_comp_mk f hf).symm)

/-- Existence and uniqueness of the descended endomorphism on `PresentedGroup rels`. -/
theorem existsUnique_endomorphismLift (f : FreeGroup S →* FreeGroup S)
    (hf : ∀ r ∈ rels, PresentedGroup.mk rels (f r) = 1) :
    ∃! g : PresentedGroup rels →* PresentedGroup rels,
      g.comp (PresentedGroup.mk rels) = (PresentedGroup.mk rels).comp f :=
  ⟨endomorphismLift f hf, endomorphismLift_comp_mk f hf, fun _ hg ↦ endomorphismLift_unique hf hg⟩

/-- An involutive relation-preserving endomorphism of `FreeGroup S` descends to an involution. -/
theorem endomorphismLift_comp_self {f : FreeGroup S →* FreeGroup S}
    (hf : ∀ r ∈ rels, PresentedGroup.mk rels (f r) = 1)
    (hinv : f.comp f = MonoidHom.id (FreeGroup S)) :
    (endomorphismLift f hf).comp (endomorphismLift f hf) = MonoidHom.id (PresentedGroup rels) :=
  (MonoidHom.cancel_right (PresentedGroup.mk_surjective rels)).mp <| by
    rw [MonoidHom.comp_assoc, endomorphismLift_comp_mk, ← MonoidHom.comp_assoc,
      endomorphismLift_comp_mk, MonoidHom.comp_assoc, hinv, MonoidHom.comp_id, MonoidHom.id_comp]

/-- Commuting relation-preserving endomorphisms descend to commuting endomorphisms. -/
theorem endomorphismLift_comm {fx fy : FreeGroup S →* FreeGroup S}
    (hfx : ∀ r ∈ rels, PresentedGroup.mk rels (fx r) = 1)
    (hfy : ∀ r ∈ rels, PresentedGroup.mk rels (fy r) = 1) (hcomm : fx.comp fy = fy.comp fx) :
    (endomorphismLift fx hfx).comp (endomorphismLift fy hfy) =
      (endomorphismLift fy hfy).comp (endomorphismLift fx hfx) :=
  (MonoidHom.cancel_right (PresentedGroup.mk_surjective rels)).mp <| by
    rw [MonoidHom.comp_assoc, endomorphismLift_comp_mk fy hfy, ← MonoidHom.comp_assoc,
      endomorphismLift_comp_mk fx hfx, MonoidHom.comp_assoc, hcomm, ← MonoidHom.comp_assoc,
      ← endomorphismLift_comp_mk fy hfy, MonoidHom.comp_assoc, ← endomorphismLift_comp_mk fx hfx,
      ← MonoidHom.comp_assoc]
end EndomorphismLift
end PresentedGroup
namespace FreeGroup
/-- Homomorphism `FreeGroup A →* W(⊥_{A × Bool})` sending `a` to `s_{(a, true)} s_{(a, false)}`. -/
noncomputable def toEdgelessBoolRACG (A : Type*) :
    FreeGroup A →* (⊥ : SimpleGraph (A × Bool)).RightAngledCoxeterGroup :=
  FreeGroup.lift fun a ↦ (⊥ : SimpleGraph (A × Bool)).racgSimple (a, true) *
    (⊥ : SimpleGraph (A × Bool)).racgSimple (a, false)

/-- Definitional unfolding of `FreeGroup.toEdgelessBoolRACG`. -/
theorem toEdgelessBoolRACG_def (A : Type*) : toEdgelessBoolRACG A = FreeGroup.lift fun a ↦
    (⊥ : SimpleGraph (A × Bool)).racgSimple (a, true) *
      (⊥ : SimpleGraph (A × Bool)).racgSimple (a, false) := by rfl

/-- Evaluating `FreeGroup.toEdgelessBoolRACG A` on a generator `FreeGroup.of a`. -/
@[simp, grind =] theorem toEdgelessBoolRACG_of (A : Type*) (a : A) :
    toEdgelessBoolRACG A (FreeGroup.of a) = (⊥ : SimpleGraph (A × Bool)).racgSimple (a, true) *
      (⊥ : SimpleGraph (A × Bool)).racgSimple (a, false) := FreeGroup.lift_apply_of

private def freeInvEnd (A : Type*) : FreeGroup A →* FreeGroup A := FreeGroup.lift fun a ↦ (.of a)⁻¹

@[simp] private lemma freeInvEnd_of (A : Type*) (a : A) :
    freeInvEnd A (FreeGroup.of a) = (FreeGroup.of a)⁻¹ := FreeGroup.lift_apply_of

/-- For any type `A`, `FreeGroup.toEdgelessBoolRACG A` is injective. -/
theorem toEdgelessBoolRACG_injective (A : Type*) : Function.Injective (toEdgelessBoolRACG A) := by
  have hαx : (freeInvEnd A).comp (freeInvEnd A) = .id _ := FreeGroup.ext_hom _ _ fun a ↦ by simp
  have hαy : (MonoidHom.id (FreeGroup A)).comp (MonoidHom.id _) = MonoidHom.id _ := rfl
  have hcomm : (freeInvEnd A).comp (MonoidHom.id _) = (MonoidHom.id _).comp (freeInvEnd A) := rfl
  let ρ : A × Bool → Equiv.Perm (FreeGroup A × Bool × Bool) := fun p ↦ Group.kleinFourPerm
    (freeInvEnd A) (MonoidHom.id _) hαx hαy hcomm (if p.2 then FreeGroup.of p.1 else 1) true false
  have hsq : ∀ p : A × Bool, ρ p * ρ p = 1 := fun ⟨_, b⟩ ↦ by
    cases b <;> exact Group.kleinFourPerm_mul_self_eq_one _ _ hαx hαy hcomm (by simp)
  refine SimpleGraph.injective_of_racgLift_comp_eq_kleinFourLeftReg (⊥ : SimpleGraph (A × Bool))
    (freeInvEnd A) (MonoidHom.id _) hαx hαy hcomm (toEdgelessBoolRACG A) ρ hsq False.elim
    (FreeGroup.ext_hom _ _ fun a ↦ ?_)
  rw [MonoidHom.comp_apply, toEdgelessBoolRACG_of, MonoidHom.map_mul,
    SimpleGraph.racgLift_racgSimple, SimpleGraph.racgLift_racgSimple]
  dsimp only [ρ]; rw [Group.kleinFourPerm_mul]; simp [Group.kleinFourLeftReg_def]

/-- Every free group on a finite generating type embeds into a finite right-angled Coxeter group. -/
instance instEmbedsInFiniteRACG {A : Type*} [Finite A] : Group.EmbedsInFiniteRACG (FreeGroup A) :=
  .of_injective_racg (toEdgelessBoolRACG A) (toEdgelessBoolRACG_injective A)
end FreeGroup

/-! ### Part 3: Closed Non-Orientable and Orientable Surface Group Embeddings -/
namespace SimpleGraph
@[simp] private lemma racgSimple_mul_cancel_left {V : Type*} (Γ : SimpleGraph V) (v : V)
    (x : Γ.RightAngledCoxeterGroup) : Γ.racgSimple v * (Γ.racgSimple v * x) = x := by
  rw [← mul_assoc, Γ.racgSimple_mul_self, one_mul]
end SimpleGraph
namespace TauCeti.SurfaceGroup
private lemma list_ofFn_prod_mul_inv_telescope {G : Type*} [Group G] : ∀ (n : ℕ)
    (T : Fin (n + 1) → G), (List.ofFn fun m : Fin n ↦ T m.castSucc * (T m.succ)⁻¹).prod =
      T 0 * (T (Fin.last n))⁻¹
  | 0, _ => by simp | n + 1, T => by
    have ih := list_ofFn_prod_mul_inv_telescope n fun j : Fin (n + 1) ↦ T j.castSucc
    rw [List.ofFn_succ', List.prod_concat]; simp only [Fin.castSucc_zero] at ih
    simp only [Fin.succ_castSucc, ih, Fin.succ_last]; simp [mul_assoc]

private lemma list_ofFn_prod_inv_mul_telescope {G : Type*} [Group G] (n : ℕ) (T : Fin (n + 1) → G) :
    (List.ofFn fun m : Fin n ↦ (T m.castSucc)⁻¹ * T m.succ).prod = (T 0)⁻¹ * T (Fin.last n) := by
  simpa using list_ofFn_prod_mul_inv_telescope n fun j ↦ (T j)⁻¹

private def prefixProd {M : Type*} [Monoid M] {n : ℕ} (f : Fin n → M) : ℕ → M
  | 0 => 1 | m + 1 => prefixProd f m * if hm : m < n then f ⟨m, hm⟩ else 1

private lemma prefixProd_castSucc {M : Type*} [Monoid M] {n : ℕ} (f : Fin (n + 1) → M) :
    ∀ {m : ℕ}, m ≤ n → prefixProd f m = prefixProd (fun i : Fin n ↦ f i.castSucc) m
  | 0, _ => rfl | m + 1, hm => by
    have hlt : m < n := Nat.lt_of_succ_le hm
    simp only [prefixProd, hlt, Nat.lt_succ_of_lt hlt, ↓reduceDIte,
      prefixProd_castSucc f (Nat.le_of_lt hlt)]; rfl

private lemma prefixProd_self_eq_ofFn_prod {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (f : Fin n → M), prefixProd f n = (List.ofFn f).prod
  | 0, _ => by simp [prefixProd] | n + 1, f => by
    rw [List.ofFn_succ', List.prod_concat]; simp only [prefixProd, Nat.lt_succ_self, ↓reduceDIte,
      prefixProd_castSucc f le_rfl, prefixProd_self_eq_ofFn_prod]; rfl

private lemma fg_presentedGroup_of_finite {S : Type*} [Finite S] (rels : Set (FreeGroup S)) :
    Group.FG (PresentedGroup rels) := Group.fg_iff.mpr
  ⟨Set.range PresentedGroup.of, PresentedGroup.closure_range_of rels, Set.finite_range _⟩

private def natParity : ℕ → Bool | 0 => false | m + 1 => !natParity m

private lemma xor_natParity_true (m : ℕ) : Bool.xor (natParity m) true = natParity (m + 1) := by
  simp only [natParity]; cases natParity m <;> rfl

/-- Vertex type `{z} ⊔ {w_0, …, w_k}` of `Λ_k` for `S⁻(k, 0)`. -/
inductive NonorientableRACGVertex (k : ℕ) : Type
  /-- The central reflection vertex `z`. -/ | z : NonorientableRACGVertex k
  /-- The path vertex `w_j` (`0 ≤ j ≤ k`). -/ | w (j : Fin (k + 1)) : NonorientableRACGVertex k
  deriving DecidableEq

/-- The vertex type `NonorientableRACGVertex k` is finite. -/
instance instFiniteNonorientableRACGVertex (k : ℕ) : Finite (NonorientableRACGVertex k) :=
  .of_equiv (Unit ⊕ Fin (k + 1))
    { toFun := fun | .inl () => .z | .inr j => .w j, invFun := fun | .z => .inl () | .w j => .inr j
      left_inv := by rintro (_ | _) <;> rfl, right_inv := by rintro (_ | _) <;> rfl }

/-- Finite simple graph `Λ_k` on `NonorientableRACGVertex k`. -/
def nonorientableRACGGraph (k : ℕ) : SimpleGraph (NonorientableRACGVertex k) where
  Adj x y := match x, y with
    | .z, .w j | .w j, .z => j = 0 ∨ j = Fin.last k
    | .w i, .w j => (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) | .z, .z => False
  symm := ⟨by rintro (_ | i) (_ | j) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun | .z, h => h | .w _, h => by omega⟩

/-- Definitional unfolding of adjacency in `TauCeti.SurfaceGroup.nonorientableRACGGraph k`. -/
theorem nonorientableRACGGraph_def (k : ℕ) (x y : NonorientableRACGVertex k) :
    (nonorientableRACGGraph k).Adj x y ↔ match x, y with
      | .z, .w j | .w j, .z => j = 0 ∨ j = Fin.last k
      | .w i, .w j => (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) | .z, .z => False := Iff.rfl

/-- Adjacency between `z` and `w j` in `nonorientableRACGGraph k` holds iff `j = 0` or `j = k`. -/
@[simp, grind =] theorem nonorientableRACGGraph_adj_z_w (k : ℕ) (j : Fin (k + 1)) :
    (nonorientableRACGGraph k).Adj .z (.w j) ↔ j = 0 ∨ j = Fin.last k := Iff.rfl

/-- Adjacency between `w j` and `z` in `nonorientableRACGGraph k` holds iff `j = 0` or `j = k`. -/
@[simp, grind =] theorem nonorientableRACGGraph_adj_w_z (k : ℕ) (j : Fin (k + 1)) :
    (nonorientableRACGGraph k).Adj (.w j) .z ↔ j = 0 ∨ j = Fin.last k := Iff.rfl

/-- Two path vertices `w i` and `w j` are adjacent in `nonorientableRACGGraph k` iff their indices
differ by `1`. -/
@[simp, grind =] theorem nonorientableRACGGraph_adj_w_w (k : ℕ) (i j : Fin (k + 1)) :
    (nonorientableRACGGraph k).Adj (.w i) (.w j) ↔
      (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := Iff.rfl
namespace Nonorientable
/-- Vanishing of the non-orientable surface word on `s_{w_m} s_z s_{w_{m+1}}` in `W(Λ_k)`. -/
theorem nonorientableWord_racg_eq_one (k : ℕ) :
    nonorientableWord (fun m : Fin k ↦ (nonorientableRACGGraph k).racgSimple (.w m.castSucc) *
      (nonorientableRACGGraph k).racgSimple .z *
      (nonorientableRACGGraph k).racgSimple (.w m.succ)) Fin.elim0 = 1 := by
  let s := (nonorientableRACGGraph k).racgSimple
  let T : Fin (k + 1) → _ := fun j ↦ (s (.w j) * s .z) ^ 2
  have hT : ∀ {j : Fin (k + 1)}, (j = 0 ∨ j = Fin.last k) → T j = 1 := fun {j} hj ↦ by
    have hc := ((nonorientableRACGGraph k).commute_racgSimple_of_adj (u := .w j) (v := .z)
      hj).symm.eq
    dsimp only [T, s]; rw [sq, mul_assoc, ← mul_assoc _ _ (s .z), hc]; simp [s, mul_assoc]
  have hfn : (fun m : Fin k ↦ (s (.w m.castSucc) * s .z * s (.w m.succ)) ^ 2) =
      fun m : Fin k ↦ T m.castSucc * (T m.succ)⁻¹ := funext fun m ↦ by
    have hc := ((nonorientableRACGGraph k).commute_racgSimple_of_adj (u := .w m.succ)
      (v := .w m.castSucc) (Or.inr (by simp))).eq
    dsimp only [T, s]; simp only [sq, mul_inv_rev, SimpleGraph.racgSimple_inv, mul_assoc]
    rw [← mul_assoc (s (.w m.succ)), hc]; simp [mul_assoc]
  rw [nonorientableWord_def, List.ofFn_zero, List.prod_nil, mul_one, hfn,
    list_ofFn_prod_mul_inv_telescope, hT (Or.inl rfl), hT (Or.inr rfl), inv_one, mul_one]

/-- Homomorphism `S⁻(k, 0) →* W(Λ_k)` sending `c_m` to `s_{w_m} * s_z * s_{w_{m+1}}`. -/
noncomputable def toRACGHom (k : ℕ) :
    Nonorientable k 0 →* (nonorientableRACGGraph k).RightAngledCoxeterGroup := lift
  (fun m ↦ (nonorientableRACGGraph k).racgSimple (.w m.castSucc) *
    (nonorientableRACGGraph k).racgSimple .z * (nonorientableRACGGraph k).racgSimple (.w m.succ))
  Fin.elim0 (nonorientableWord_racg_eq_one k)

/-- Definitional unfolding of `TauCeti.SurfaceGroup.Nonorientable.toRACGHom`. -/
theorem toRACGHom_def (k : ℕ) : toRACGHom k = lift
    (fun m ↦ (nonorientableRACGGraph k).racgSimple (.w m.castSucc) *
      (nonorientableRACGGraph k).racgSimple .z * (nonorientableRACGGraph k).racgSimple (.w m.succ))
    Fin.elim0 (nonorientableWord_racg_eq_one k) := by rfl

/-- Evaluating `TauCeti.SurfaceGroup.Nonorientable.toRACGHom k` on the generator `c k 0 m`. -/
@[simp, grind =] theorem toRACGHom_c (k : ℕ) (m : Fin k) :
    toRACGHom k (c k 0 m) = (nonorientableRACGGraph k).racgSimple (.w m.castSucc) *
      (nonorientableRACGGraph k).racgSimple .z *
      (nonorientableRACGGraph k).racgSimple (.w m.succ) := lift_c _ _ _ m

private def nonorientableR (k : ℕ) : ℕ → Nonorientable k 0 := prefixProd fun i ↦ c k 0 i ^ 2

private def nonorientableP (k : ℕ) : ℕ → Nonorientable k 0 := prefixProd fun i ↦ c k 0 i

@[simp] private lemma nonorientableR_zero (k : ℕ) : nonorientableR k 0 = 1 := rfl

@[simp] private lemma nonorientableP_zero (k : ℕ) : nonorientableP k 0 = 1 := rfl

private lemma nonorientableR_step (k : ℕ) {m : ℕ} (hm : m < k) : nonorientableR k (m + 1) =
    nonorientableR k m * c k 0 ⟨m, hm⟩ ^ 2 := by simp [nonorientableR, prefixProd, hm]

private lemma nonorientableP_step (k : ℕ) {m : ℕ} (hm : m < k) : nonorientableP k (m + 1) =
    nonorientableP k m * c k 0 ⟨m, hm⟩ := by simp [nonorientableP, prefixProd, hm]

private lemma nonorientableR_self (k : ℕ) : nonorientableR k k = 1 := by
  have hw := nonorientableWord_c_peripheral k 0
  rw [nonorientableWord_def, List.ofFn_zero, List.prod_nil, mul_one] at hw
  exact (prefixProd_self_eq_ofFn_prod _).trans hw

private def nonorientableAlphaX (k : ℕ) : Nonorientable k 0 →* Nonorientable k 0 :=
  lift (fun m ↦ nonorientableR k m * (c k 0 m)⁻¹ * (nonorientableR k m)⁻¹) Fin.elim0 <| by
    have hfn : (fun m : Fin k ↦ (nonorientableR k m * (c k 0 m)⁻¹ * (nonorientableR k m)⁻¹) ^ 2) =
        fun m ↦ nonorientableR k m.castSucc * (nonorientableR k m.succ)⁻¹ := funext fun m ↦ by
      rw [Fin.val_castSucc, Fin.val_succ, nonorientableR_step k m.isLt]; simp [sq, mul_assoc]
    rw [nonorientableWord_def, List.ofFn_zero, List.prod_nil, mul_one, hfn,
      list_ofFn_prod_mul_inv_telescope k fun j ↦ nonorientableR k j, Fin.val_zero, Fin.val_last,
      nonorientableR_zero, nonorientableR_self, inv_one, mul_one]

private def nonorientableAlphaY (k : ℕ) : Nonorientable k 0 →* Nonorientable k 0 := lift
  (fun m ↦ if natParity m then
      nonorientableP k m * (nonorientableR k m)⁻¹ * (c k 0 m)⁻¹ * (nonorientableP k m)⁻¹
    else nonorientableP k m * nonorientableR k m * c k 0 m * (nonorientableP k m)⁻¹) Fin.elim0 <| by
    let U : Fin (k + 1) → Nonorientable k 0 := fun j ↦ nonorientableP k j *
      (if natParity j then nonorientableR k j else (nonorientableR k j)⁻¹) * (nonorientableP k j)⁻¹
    have hfn : (fun m : Fin k ↦ (if natParity m then
        nonorientableP k m * (nonorientableR k m)⁻¹ * (c k 0 m)⁻¹ * (nonorientableP k m)⁻¹
      else nonorientableP k m * nonorientableR k m * c k 0 m * (nonorientableP k m)⁻¹) ^ 2) =
        fun m : Fin k ↦ (U m.castSucc)⁻¹ * U m.succ := funext fun m ↦ by
      dsimp only [U]; rw [Fin.val_castSucc, Fin.val_succ, nonorientableR_step k m.isLt,
        nonorientableP_step k m.isLt]; cases hpar : natParity m <;> simp [natParity, hpar, sq,
          mul_assoc]
    have hUk : U (Fin.last k) = 1 := by
      dsimp only [U]; rw [Fin.val_last, nonorientableR_self]; cases natParity k <;> simp
    rw [nonorientableWord_def, List.ofFn_zero, List.prod_nil, mul_one, hfn,
      list_ofFn_prod_inv_mul_telescope, show U 0 = 1 by simp [U, natParity], hUk, inv_one, mul_one]

@[simp] private lemma nonorientableAlphaX_c (k : ℕ) (m : Fin k) : nonorientableAlphaX k (c k 0 m) =
    nonorientableR k m * (c k 0 m)⁻¹ * (nonorientableR k m)⁻¹ := lift_c _ _ _ m

@[simp] private lemma nonorientableAlphaY_c (k : ℕ) (m : Fin k) : nonorientableAlphaY k (c k 0 m) =
    if natParity m then
      nonorientableP k m * (nonorientableR k m)⁻¹ * (c k 0 m)⁻¹ * (nonorientableP k m)⁻¹
    else nonorientableP k m * nonorientableR k m * c k 0 m *
      (nonorientableP k m)⁻¹ := lift_c _ _ _ m

private lemma nonorientableAlpha_R_P (k : ℕ) : ∀ {m : ℕ}, m ≤ k →
    nonorientableAlphaX k (nonorientableR k m) = (nonorientableR k m)⁻¹ ∧
    nonorientableAlphaX k (nonorientableP k m) = nonorientableP k m * (nonorientableR k m)⁻¹ ∧
    nonorientableAlphaY k (nonorientableP k m) = (if natParity m then
      nonorientableR k m * (nonorientableP k m)⁻¹ else (nonorientableP k m)⁻¹) ∧
    nonorientableAlphaY k (nonorientableR k m) = nonorientableP k m *
      (if natParity m then nonorientableR k m else (nonorientableR k m)⁻¹) * (nonorientableP k m)⁻¹
  | 0, _ => by simp [natParity] | m + 1, hm => by
    have hlt : m < k := Nat.lt_of_succ_le hm
    obtain ⟨hxR, hxP, hyP, hyR⟩ := nonorientableAlpha_R_P k (Nat.le_of_lt hlt)
    have hR := nonorientableR_step k hlt; have hP := nonorientableP_step k hlt
    refine ⟨by rw [hR, map_mul, map_pow, hxR, nonorientableAlphaX_c]; simp [sq, mul_assoc],
      by rw [hP, hR, map_mul, hxP, nonorientableAlphaX_c]; simp [sq, mul_assoc],
      by rw [hP, hR, map_mul, hyP, nonorientableAlphaY_c]
         cases hpar : natParity m <;> simp [natParity, hpar, sq, mul_assoc],
      by rw [hP, hR, map_mul, map_pow, hyR, nonorientableAlphaY_c]
         cases hpar : natParity m <;> simp [natParity, hpar, sq, mul_assoc]⟩

/-- For every `k : ℕ`, `TauCeti.SurfaceGroup.Nonorientable.toRACGHom k` is injective. -/
theorem toRACGHom_injective (k : ℕ) : Function.Injective (toRACGHom k) := by
  have hαx : (nonorientableAlphaX k).comp (nonorientableAlphaX k) = .id _ := hom_ext
    (fun m ↦ by simp [(nonorientableAlpha_R_P k (Nat.le_of_lt m.isLt)).1, mul_assoc]) (·.elim0)
  have hαy : (nonorientableAlphaY k).comp (nonorientableAlphaY k) = MonoidHom.id _ :=
    hom_ext (fun m ↦ by obtain ⟨_, _, hyP, hyR⟩ := nonorientableAlpha_R_P k (Nat.le_of_lt m.isLt)
                        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, nonorientableAlphaY_c]
                        cases hpar : natParity m <;> simp [hpar, hyP, hyR, mul_assoc]) (·.elim0)
  have hcomm : (nonorientableAlphaX k).comp (nonorientableAlphaY k) =
      (nonorientableAlphaY k).comp (nonorientableAlphaX k) := hom_ext (fun m ↦ by
    obtain ⟨hxR, hxP, _, hyR⟩ := nonorientableAlpha_R_P k (Nat.le_of_lt m.isLt)
    simp only [MonoidHom.comp_apply, nonorientableAlphaX_c, nonorientableAlphaY_c]
    cases hpar : natParity m <;> simp [hpar, hxR, hxP, hyR, mul_assoc]) (·.elim0)
  have hact_Pinv : ∀ {j : ℕ}, j ≤ k → Group.kleinFourAction (nonorientableAlphaX k)
      (nonorientableAlphaY k) (natParity j) true (nonorientableP k j)⁻¹ = nonorientableP k j :=
    fun hj ↦ by obtain ⟨hxR, hxP, hyP, _⟩ := nonorientableAlpha_R_P k hj
                cases hpar : natParity _ <;> simp [hpar, hxR, hxP, hyP, mul_assoc]
  let ρ : NonorientableRACGVertex k → Equiv.Perm (Nonorientable k 0 × Bool × Bool) := fun
    | .z => Group.kleinFourPerm _ _ hαx hαy hcomm 1 true false
    | .w j => Group.kleinFourPerm _ _ hαx hαy hcomm (nonorientableP k j)⁻¹ (natParity j) true
  have hsq : ∀ v : NonorientableRACGVertex k, ρ v * ρ v = 1 := fun
    | .z => Group.kleinFourPerm_mul_self_eq_one _ _ hαx hαy hcomm (by simp)
    | .w j => Group.kleinFourPerm_mul_self_eq_one _ _ hαx hαy hcomm
        (by rw [hact_Pinv (Nat.le_of_lt_succ j.isLt), inv_mul_cancel])
  have hw_step : ∀ {m : ℕ}, m < k → Commute
      (Group.kleinFourPerm _ _ hαx hαy hcomm (nonorientableP k m)⁻¹ (natParity m) true)
      (Group.kleinFourPerm _ _ hαx hαy hcomm (nonorientableP k (m + 1))⁻¹
        (natParity (m + 1)) true) := fun {m} hm ↦ by
    refine Group.kleinFourPerm_commute _ _ hαx hαy hcomm ?_
    obtain ⟨_, hxPm, hyPm, _⟩ := nonorientableAlpha_R_P k (Nat.le_of_lt hm)
    obtain ⟨_, _, hyPm1, _⟩ := nonorientableAlpha_R_P k (Nat.succ_le_of_lt hm)
    cases hpar : natParity m <;> simp only [natParity, hpar, Bool.not_false, Bool.not_true,
      Group.kleinFourAction_false_true, Group.kleinFourAction_true_true, map_inv, hyPm1, hyPm,
      ↓reduceIte] <;> simp [hxPm, nonorientableR_step k hm, nonorientableP_step k hm, sq, mul_assoc]
  have hz_end : ∀ {j : Fin (k + 1)}, (j = 0 ∨ j = Fin.last k) → Commute (ρ .z) (ρ (.w j))
    | _, .inl rfl => Group.kleinFourPerm_commute _ _ hαx hαy hcomm (by simp)
    | _, .inr rfl => Group.kleinFourPerm_commute _ _ hαx hαy hcomm
        (by simp [(nonorientableAlpha_R_P k le_rfl).2.1, nonorientableR_self])
  have hadj : ∀ {u v : NonorientableRACGVertex k},
      (nonorientableRACGGraph k).Adj u v → Commute (ρ u) (ρ v)
    | .z, .w _, h => hz_end h | .w _, .z, h => (hz_end h).symm
    | .w i, .w _, .inl hij => by dsimp only [ρ]; rw [← hij]; exact hw_step (by omega)
    | .w _, .w j, .inr hji => by dsimp only [ρ]; rw [← hji]; exact (hw_step (by omega)).symm
  refine SimpleGraph.injective_of_racgLift_comp_eq_kleinFourLeftReg (nonorientableRACGGraph k)
    _ _ hαx hαy hcomm (toRACGHom k) ρ hsq hadj (hom_ext (fun m ↦ ?_) (·.elim0))
  simp only [MonoidHom.comp_apply, toRACGHom_c, map_mul, SimpleGraph.racgLift_racgSimple, ρ]
  rw [Fin.val_castSucc, Fin.val_succ, Group.kleinFourPerm_mul, map_one, mul_one, Bool.xor_false,
    xor_natParity_true, Group.kleinFourPerm_mul, Bool.xor_self, Bool.xor_self,
    hact_Pinv (Nat.succ_le_of_lt m.isLt), nonorientableP_step k m.isLt, inv_mul_cancel_left,
    Group.kleinFourLeftReg_def]

/-- Every non-orientable surface group `S⁻(k, m)` is finitely generated. -/
instance instGroupFGNonorientable (k m : ℕ) : Group.FG (Nonorientable k m) := by
  have : Finite (NonorientableGenerator k m) := .of_equiv (Fin k ⊕ Fin m)
    { toFun := fun | .inl i => .c i | .inr j => .peripheral j
      invFun := fun | .c i => .inl i | .peripheral j => .inr j
      left_inv := by rintro (_ | _) <;> rfl, right_inv := by rintro (_ | _) <;> rfl }
  exact fg_presentedGroup_of_finite _

/-- Every closed non-orientable surface group `S⁻(k, 0)` embeds into a finite RACG. -/
instance instEmbedsInFiniteRACGNonorientableZero (k : ℕ) :
    Group.EmbedsInFiniteRACG (Nonorientable k 0) :=
  .of_injective_racg (toRACGHom k) (toRACGHom_injective k)

/-- Every closed non-orientable surface group `S⁻(k, 0)` is residually finite. -/
instance instResiduallyFiniteNonorientableZero (k : ℕ) :
    Group.ResiduallyFinite (Nonorientable k 0) := Group.EmbedsInFiniteRACG.residuallyFinite

/-- Every closed non-orientable surface group `S⁻(k, 0)` is Hopfian. -/
instance instIsHopfianNonorientableZero (k : ℕ) :
    Group.IsHopfian (Nonorientable k 0) := inferInstance
end Nonorientable
end TauCeti.SurfaceGroup
namespace Group
/-- `Multiplicative (ZMod 2)` embeds into a finite right-angled Coxeter group via `S⁻(1, 0)`. -/
instance instEmbedsInFiniteRACGMultiplicativeZModTwo :
    Group.EmbedsInFiniteRACG (Multiplicative (ZMod 2)) := (MulEquiv.embedsInFiniteRACG_iff
  TauCeti.SurfaceGroup.Nonorientable.projectivePlaneEquiv).mp inferInstance
end Group
namespace TauCeti.SurfaceGroup
/-- Vertex type `{v_0, v_1} ⊔ {u_0, …, u_{g-1}} ⊔ {p_0, …, p_{g-1}}` of `Δ_g` for `S⁺(g, 0)`. -/
inductive OrientableRACGVertex (g : ℕ) : Type
  /-- The base reflection vertex `v_0`. -/ | v0 : OrientableRACGVertex g
  /-- The auxiliary reflection vertex `v_1`. -/ | v1 : OrientableRACGVertex g
  /-- The handle vertex `u_m` (`0 ≤ m < g`). -/ | u (m : Fin g) : OrientableRACGVertex g
  /-- The handle bridge vertex `p_m` (`0 ≤ m < g`). -/ | p (m : Fin g) : OrientableRACGVertex g
  deriving DecidableEq

/-- The vertex type `OrientableRACGVertex g` is finite. -/
instance instFiniteOrientableRACGVertex (g : ℕ) : Finite (OrientableRACGVertex g) :=
  .of_equiv (Bool ⊕ (Fin g ⊕ Fin g))
    { toFun | .inl false => .v0 | .inl true => .v1 | .inr (.inl m) => .u m | .inr (.inr m) => .p m
      invFun | .v0 => .inl false | .v1 => .inl true | .u m => .inr (.inl m) | .p m => .inr (.inr m)
      left_inv := by rintro ((_ | _) | (_ | _)) <;> rfl
      right_inv := by rintro (_ | _ | _ | _) <;> rfl }

/-- Finite simple graph `Δ_g` on `OrientableRACGVertex g`. -/
def orientableRACGGraph (g : ℕ) : SimpleGraph (OrientableRACGVertex g) where
  Adj x y := match x, y with
    | .v0, .v1 | .v1, .v0 => True | .v0, .p n | .p n, .v0 => (n : ℕ) + 1 = g
    | .v1, .u m | .u m, .v1 => (m : ℕ) = 0
    | .u m, .p n | .p n, .u m => (m : ℕ) = (n : ℕ) ∨ (m : ℕ) = (n : ℕ) + 1 | _, _ => False
  symm := ⟨by rintro (_ | _ | m | n) (_ | _ | m' | n') h <;> exact h⟩
  loopless := ⟨by rintro (_ | _ | m | n) h <;> exact h⟩

/-- Definitional unfolding of adjacency in `TauCeti.SurfaceGroup.orientableRACGGraph g`. -/
theorem orientableRACGGraph_def (g : ℕ) (x y : OrientableRACGVertex g) :
    (orientableRACGGraph g).Adj x y ↔ match x, y with
      | .v0, .v1 | .v1, .v0 => True | .v0, .p n | .p n, .v0 => (n : ℕ) + 1 = g
      | .v1, .u m | .u m, .v1 => (m : ℕ) = 0
      | .u m, .p n | .p n, .u m => (m : ℕ) = (n : ℕ) ∨ (m : ℕ) = (n : ℕ) + 1
      | _, _ => False := Iff.rfl

/-- The reflection vertices `v0` and `v1` are adjacent in `orientableRACGGraph g`. -/
@[simp] theorem orientableRACGGraph_adj_v0_v1 (g : ℕ) :
    (orientableRACGGraph g).Adj .v0 .v1 := trivial

/-- Adjacency between `v0` and `p n` in `orientableRACGGraph g` holds iff `n + 1 = g`. -/
@[simp, grind =] theorem orientableRACGGraph_adj_v0_p (g : ℕ) (n : Fin g) :
    (orientableRACGGraph g).Adj .v0 (.p n) ↔ (n : ℕ) + 1 = g := Iff.rfl

/-- Adjacency between `v1` and `u m` in `orientableRACGGraph g` holds iff `m = 0`. -/
@[simp, grind =] theorem orientableRACGGraph_adj_v1_u (g : ℕ) (m : Fin g) :
    (orientableRACGGraph g).Adj .v1 (.u m) ↔ (m : ℕ) = 0 := Iff.rfl

/-- Adjacency between `u m` and `p n` in `orientableRACGGraph g` holds iff `m = n` or
`m = n + 1`. -/
@[simp, grind =] theorem orientableRACGGraph_adj_u_p (g : ℕ) (m n : Fin g) :
    (orientableRACGGraph g).Adj (.u m) (.p n) ↔ (m : ℕ) = (n : ℕ) ∨ (m : ℕ) = (n : ℕ) + 1 := Iff.rfl

/-- Element `Q_j ∈ W(Δ_g)` (`0 ≤ j ≤ g`) with `Q_0 = 1` and `Q_{i+1} = s_{v_1} s_{p_i}`. -/
noncomputable def orientableRACGQ (g : ℕ) (j : Fin (g + 1)) :
    (orientableRACGGraph g).RightAngledCoxeterGroup := Fin.cases 1
  (fun i ↦ (orientableRACGGraph g).racgSimple .v1 * (orientableRACGGraph g).racgSimple (.p i)) j

/-- Definitional unfolding of `TauCeti.SurfaceGroup.orientableRACGQ`. -/
theorem orientableRACGQ_def (g : ℕ) (j : Fin (g + 1)) :
    orientableRACGQ g j = Fin.cases 1 (fun i ↦ (orientableRACGGraph g).racgSimple .v1 *
      (orientableRACGGraph g).racgSimple (.p i)) j := by rfl

/-- The initial element `TauCeti.SurfaceGroup.orientableRACGQ g 0` equals `1`. -/
@[simp, grind =] theorem orientableRACGQ_zero (g : ℕ) : orientableRACGQ g 0 = 1 := by rfl

/-- Evaluating `TauCeti.SurfaceGroup.orientableRACGQ g` at `i.succ` yields `s_{v_1} * s_{p_i}`. -/
@[simp, grind =] theorem orientableRACGQ_succ (g : ℕ) (i : Fin g) : orientableRACGQ g i.succ =
    (orientableRACGGraph g).racgSimple .v1 * (orientableRACGGraph g).racgSimple (.p i) := by rfl
namespace Orientable
/-- Vanishing of the orientable surface word on `(Q_m s_{v_0} s_{u_m} Q_m⁻¹)⁻¹` and
`(Q_{m+1} Q_m⁻¹)⁻¹` in `W(Δ_g)`. -/
theorem orientableWord_racg_eq_one (g : ℕ) : orientableWord
    (fun m : Fin g ↦ (orientableRACGQ g m.castSucc * (orientableRACGGraph g).racgSimple .v0 *
      (orientableRACGGraph g).racgSimple (.u m) * (orientableRACGQ g m.castSucc)⁻¹)⁻¹)
    (fun m : Fin g ↦ (orientableRACGQ g m.succ * (orientableRACGQ g m.castSucc)⁻¹)⁻¹)
    Fin.elim0 = 1 := by
  let s := (orientableRACGGraph g).racgSimple; let Q := orientableRACGQ g
  let T : Fin (g + 1) → _ := fun j ↦ Q j * s .v0 * (Q j)⁻¹ * s .v0
  have hTg : T (Fin.last g) = 1 := by
    cases g with | zero => simp [T, Q, s] | succ g' =>
      have hcQ : Commute (Q (Fin.last (g' + 1))) (s .v0) := by
        dsimp only [Q, s]; rw [← Fin.succ_last, orientableRACGQ_succ]
        exact ((orientableRACGGraph (g' + 1)).commute_racgSimple_of_adj (u := .v1) (v := .v0)
          trivial).mul_left ((orientableRACGGraph (g' + 1)).commute_racgSimple_of_adj (u := .v0)
            (v := .p (Fin.last g')) (by simp)).symm
      dsimp only [T, s]; rw [hcQ.eq]; simp [s, mul_assoc]
  have hcomm_u : ∀ m : Fin g, Commute ((Q m.castSucc)⁻¹ * Q m.succ) (s (.u m)) := fun m ↦ by
    have hpm := ((orientableRACGGraph g).commute_racgSimple_of_adj (u := .u m) (v := .p m)
      (Or.inl rfl)).symm
    cases hm : m.castSucc using Fin.cases with
    | zero => simpa [Q, s] using ((orientableRACGGraph g).commute_racgSimple_of_adj (u := .v1)
        (v := .u m) (by simpa using congrArg Fin.val hm)).mul_left hpm
    | succ i =>
      rw [show (Q i.succ)⁻¹ * Q m.succ = s (.p i) * s (.p m) by simp [Q, s, mul_assoc]]
      exact ((orientableRACGGraph g).commute_racgSimple_of_adj (u := .u m) (v := .p i)
        (Or.inr (by simpa using congrArg Fin.val hm))).symm.mul_left hpm
  have hfn : (fun m : Fin g ↦ ((Q m.castSucc * s .v0 * s (.u m) * (Q m.castSucc)⁻¹)⁻¹)⁻¹ *
      ((Q m.succ * (Q m.castSucc)⁻¹)⁻¹)⁻¹ *
      (Q m.castSucc * s .v0 * s (.u m) * (Q m.castSucc)⁻¹)⁻¹ * (Q m.succ * (Q m.castSucc)⁻¹)⁻¹) =
      fun m : Fin g ↦ T m.castSucc * (T m.succ)⁻¹ := funext fun m ↦ by
    have hc := (hcomm_u m).symm.eq; dsimp only [T, s]
    simp only [inv_inv, mul_inv_rev, SimpleGraph.racgSimple_inv, mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (Q m.castSucc)⁻¹ (Q m.succ),
      ← mul_assoc ((orientableRACGGraph g).racgSimple (.u m)), hc]; simp [s, mul_assoc]
  rw [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one, hfn,
    list_ofFn_prod_mul_inv_telescope, show T 0 = 1 by simp [T, Q, s], hTg, inv_one, mul_one]

/-- Homomorphism `S⁺(g, 0) →* W(Δ_g)` on generators `a_m` and `b_m`. -/
noncomputable def toRACGHom (g : ℕ) :
    Orientable g 0 →* (orientableRACGGraph g).RightAngledCoxeterGroup := lift
  (fun m ↦ (orientableRACGQ g m.castSucc * (orientableRACGGraph g).racgSimple .v0 *
    (orientableRACGGraph g).racgSimple (.u m) * (orientableRACGQ g m.castSucc)⁻¹)⁻¹)
  (fun m ↦ (orientableRACGQ g m.succ * (orientableRACGQ g m.castSucc)⁻¹)⁻¹)
  Fin.elim0 (orientableWord_racg_eq_one g)

/-- Definitional unfolding of `TauCeti.SurfaceGroup.Orientable.toRACGHom`. -/
theorem toRACGHom_def (g : ℕ) : toRACGHom g = lift (fun m ↦ (orientableRACGQ g m.castSucc *
      (orientableRACGGraph g).racgSimple .v0 * (orientableRACGGraph g).racgSimple (.u m) *
      (orientableRACGQ g m.castSucc)⁻¹)⁻¹)
    (fun m ↦ (orientableRACGQ g m.succ * (orientableRACGQ g m.castSucc)⁻¹)⁻¹)
    Fin.elim0 (orientableWord_racg_eq_one g) := by rfl

/-- Evaluating `TauCeti.SurfaceGroup.Orientable.toRACGHom g` on the generator `a g 0 m`. -/
@[simp, grind =] theorem toRACGHom_a (g : ℕ) (m : Fin g) : toRACGHom g (a g 0 m) =
    (orientableRACGQ g m.castSucc * (orientableRACGGraph g).racgSimple .v0 *
      (orientableRACGGraph g).racgSimple (.u m) *
      (orientableRACGQ g m.castSucc)⁻¹)⁻¹ := lift_a _ _ _ _ m

/-- Evaluating `TauCeti.SurfaceGroup.Orientable.toRACGHom g` on the generator `b g 0 m`. -/
@[simp, grind =] theorem toRACGHom_b (g : ℕ) (m : Fin g) : toRACGHom g (b g 0 m) =
    (orientableRACGQ g m.succ * (orientableRACGQ g m.castSucc)⁻¹)⁻¹ := lift_b _ _ _ _ m

private def orientableC (g : ℕ) : ℕ → Orientable g 0 :=
  prefixProd fun i ↦ (a g 0 i)⁻¹ * (b g 0 i)⁻¹ * a g 0 i * b g 0 i

private def orientableB (g : ℕ) : ℕ → Orientable g 0 := prefixProd fun i ↦ b g 0 i

@[simp] private lemma orientableC_zero (g : ℕ) : orientableC g 0 = 1 := rfl

@[simp] private lemma orientableB_zero (g : ℕ) : orientableB g 0 = 1 := rfl

private lemma orientableC_step (g : ℕ) {m : ℕ} (hm : m < g) : orientableC g (m + 1) =
    orientableC g m * ((a g 0 ⟨m, hm⟩)⁻¹ * (b g 0 ⟨m, hm⟩)⁻¹ * a g 0 ⟨m, hm⟩ * b g 0 ⟨m, hm⟩) := by
  simp [orientableC, prefixProd, hm]

private lemma orientableB_step (g : ℕ) {m : ℕ} (hm : m < g) :
    orientableB g (m + 1) = orientableB g m * b g 0 ⟨m, hm⟩ := by simp [orientableB, prefixProd, hm]

private lemma orientableC_self (g : ℕ) : orientableC g g = 1 := by
  have hw := orientableWord_a_b_peripheral g 0
  rw [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one] at hw
  exact (prefixProd_self_eq_ofFn_prod _).trans hw

private def orientableAlphaX (g : ℕ) : Orientable g 0 →* Orientable g 0 :=
  lift (fun m ↦ orientableC g m * (a g 0 m)⁻¹ * (orientableC g m)⁻¹)
    (fun m ↦ orientableC g m * b g 0 m * (orientableC g ((m : ℕ) + 1))⁻¹) Fin.elim0 <| by
    have hfn : (fun m : Fin g ↦ (orientableC g m * (a g 0 m)⁻¹ * (orientableC g m)⁻¹)⁻¹ *
        (orientableC g m * b g 0 m * (orientableC g ((m : ℕ) + 1))⁻¹)⁻¹ *
        (orientableC g m * (a g 0 m)⁻¹ * (orientableC g m)⁻¹) *
        (orientableC g m * b g 0 m * (orientableC g ((m : ℕ) + 1))⁻¹)) =
        fun m : Fin g ↦ orientableC g m.castSucc * (orientableC g m.succ)⁻¹ := funext fun m ↦ by
      rw [Fin.val_castSucc, Fin.val_succ, orientableC_step g m.isLt]; simp [mul_assoc]
    rw [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one, hfn,
      list_ofFn_prod_mul_inv_telescope g fun j ↦ orientableC g j, Fin.val_zero, Fin.val_last,
      orientableC_zero, orientableC_self, inv_one, mul_one]

private def orientableAlphaY (g : ℕ) : Orientable g 0 →* Orientable g 0 :=
  lift (fun m ↦ orientableB g m * a g 0 m * (orientableC g m)⁻¹ * (orientableB g m)⁻¹)
    (fun m ↦ orientableB g m * (b g 0 m)⁻¹ * (orientableB g m)⁻¹) Fin.elim0 <| by
    let V : Fin (g + 1) → _ := fun j ↦ orientableB g j * (orientableC g j)⁻¹ * (orientableB g j)⁻¹
    have hfn : (fun m : Fin g ↦ (orientableB g m * a g 0 m * (orientableC g m)⁻¹ *
        (orientableB g m)⁻¹)⁻¹ *
          (orientableB g m * (b g 0 m)⁻¹ * (orientableB g m)⁻¹)⁻¹ *
          (orientableB g m * a g 0 m * (orientableC g m)⁻¹ * (orientableB g m)⁻¹) *
          (orientableB g m * (b g 0 m)⁻¹ * (orientableB g m)⁻¹)) =
        fun m : Fin g ↦ (V m.castSucc)⁻¹ * V m.succ := funext fun m ↦ by
      dsimp only [V]; rw [Fin.val_castSucc, Fin.val_succ, orientableC_step g m.isLt,
        orientableB_step g m.isLt]; simp [mul_assoc]
    rw [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one, hfn,
      list_ofFn_prod_inv_mul_telescope]; dsimp only [V]
    rw [Fin.val_zero, Fin.val_last, orientableB_zero, orientableC_zero, orientableC_self]; simp

@[simp] private lemma orientableAlphaX_a (g : ℕ) (m : Fin g) : orientableAlphaX g (a g 0 m) =
    orientableC g m * (a g 0 m)⁻¹ * (orientableC g m)⁻¹ := lift_a _ _ _ _ m

@[simp] private lemma orientableAlphaX_b (g : ℕ) (m : Fin g) : orientableAlphaX g (b g 0 m) =
    orientableC g m * b g 0 m * (orientableC g ((m : ℕ) + 1))⁻¹ := lift_b _ _ _ _ m

@[simp] private lemma orientableAlphaY_a (g : ℕ) (m : Fin g) : orientableAlphaY g (a g 0 m) =
    orientableB g m * a g 0 m * (orientableC g m)⁻¹ * (orientableB g m)⁻¹ := lift_a _ _ _ _ m

@[simp] private lemma orientableAlphaY_b (g : ℕ) (m : Fin g) : orientableAlphaY g (b g 0 m) =
    orientableB g m * (b g 0 m)⁻¹ * (orientableB g m)⁻¹ := lift_b _ _ _ _ m

private lemma orientableAlpha_C_B (g : ℕ) : ∀ {m : ℕ}, m ≤ g →
    orientableAlphaX g (orientableC g m) = (orientableC g m)⁻¹ ∧
    orientableAlphaX g (orientableB g m) = orientableB g m * (orientableC g m)⁻¹ ∧
    orientableAlphaY g (orientableB g m) = (orientableB g m)⁻¹ ∧
    orientableAlphaY g (orientableC g m) =
      orientableB g m * (orientableC g m)⁻¹ * (orientableB g m)⁻¹
  | 0, _ => by simp | m + 1, hm => by
    have hlt : m < g := Nat.lt_of_succ_le hm
    obtain ⟨hxC, hxB, hyB, hyC⟩ := orientableAlpha_C_B g (Nat.le_of_lt hlt)
    have hC := orientableC_step g hlt; have hB := orientableB_step g hlt
    refine ⟨by rw [hC, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, hxC,
        orientableAlphaX_a, orientableAlphaX_b, hC]; simp [mul_assoc],
      by rw [hB, map_mul, hxB, orientableAlphaX_b]; simp [mul_assoc],
      by rw [hB, map_mul, hyB, orientableAlphaY_b]; simp [mul_assoc],
      by rw [hC, hB, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, hyC,
        orientableAlphaY_a, orientableAlphaY_b]; simp [mul_assoc]⟩

/-- For every `g : ℕ`, `TauCeti.SurfaceGroup.Orientable.toRACGHom g` is injective. -/
theorem toRACGHom_injective (g : ℕ) : Function.Injective (toRACGHom g) := by
  have hαx : (orientableAlphaX g).comp (orientableAlphaX g) = MonoidHom.id _ := hom_ext
    (fun m ↦ by simp [(orientableAlpha_C_B g (Nat.le_of_lt m.isLt)).1, mul_assoc])
    (fun m ↦ by simp [(orientableAlpha_C_B g (Nat.le_of_lt m.isLt)).1,
      (orientableAlpha_C_B g (Nat.succ_le_of_lt m.isLt)).1, mul_assoc]) (·.elim0)
  have hαy : (orientableAlphaY g).comp (orientableAlphaY g) = MonoidHom.id _ := hom_ext (fun m ↦ by
      obtain ⟨_, _, hyBm, hyCm⟩ := orientableAlpha_C_B g (Nat.le_of_lt m.isLt)
      simp [hyBm, hyCm, mul_assoc])
    (fun m ↦ by simp [(orientableAlpha_C_B g (Nat.le_of_lt m.isLt)).2.2.1, mul_assoc]) (·.elim0)
  have hcomm : (orientableAlphaX g).comp (orientableAlphaY g) =
      (orientableAlphaY g).comp (orientableAlphaX g) := hom_ext (fun m ↦ by
      obtain ⟨hxCm, hxBm, _, hyCm⟩ := orientableAlpha_C_B g (Nat.le_of_lt m.isLt)
      simp [hxCm, hxBm, hyCm, mul_assoc]) (fun m ↦ by
      obtain ⟨_, hxBm, _, hyCm⟩ := orientableAlpha_C_B g (Nat.le_of_lt m.isLt)
      simp [hxBm, hyCm, (orientableAlpha_C_B g (Nat.succ_le_of_lt m.isLt)).2.2.2,
        orientableB_step g m.isLt, mul_assoc]) (·.elim0)
  let Uelt : Fin g → Orientable g 0 := fun m ↦ orientableB g m * a g 0 m * (orientableB g m)⁻¹
  have hfx_U : ∀ m : Fin g, orientableAlphaX g (Uelt m) = (Uelt m)⁻¹ := fun m ↦ by
    simp [Uelt, (orientableAlpha_C_B g (Nat.le_of_lt m.isLt)).2.1, mul_assoc]
  have hfy_U : ∀ m : Fin g, orientableAlphaY g (Uelt m) = a g 0 m * (orientableC g m)⁻¹ :=
    fun m ↦ by simp [Uelt, (orientableAlpha_C_B g (Nat.le_of_lt m.isLt)).2.2.1, mul_assoc]
  let ρ : OrientableRACGVertex g → Equiv.Perm (Orientable g 0 × Bool × Bool) := fun
    | .v0 => Group.kleinFourPerm _ _ hαx hαy hcomm 1 true false
    | .v1 => Group.kleinFourPerm _ _ hαx hαy hcomm 1 false true
    | .u m => Group.kleinFourPerm _ _ hαx hαy hcomm (Uelt m) true false
    | .p m => Group.kleinFourPerm _ _ hαx hαy hcomm (orientableB g ((m : ℕ) + 1)) false true
  have hsq : ∀ v : OrientableRACGVertex g, ρ v * ρ v = 1 := fun
    | .v0 | .v1 => Group.kleinFourPerm_mul_self_eq_one _ _ hαx hαy hcomm (by simp)
    | .u m => Group.kleinFourPerm_mul_self_eq_one _ _ hαx hαy hcomm (by simp [hfx_U m])
    | .p m => Group.kleinFourPerm_mul_self_eq_one _ _ hαx hαy hcomm
        (by simp [(orientableAlpha_C_B g (Nat.succ_le_of_lt m.isLt)).2.2.1])
  have hv0_p : ∀ {n : Fin g}, (n : ℕ) + 1 = g → Commute (ρ .v0) (ρ (.p n)) := fun hn ↦
    Group.kleinFourPerm_commute _ _ hαx hαy hcomm
      (by simp [hn, (orientableAlpha_C_B g le_rfl).2.1, orientableC_self])
  have hv1_u : ∀ {m : Fin g}, (m : ℕ) = 0 → Commute (ρ .v1) (ρ (.u m)) := fun hm ↦
    Group.kleinFourPerm_commute _ _ hαx hαy hcomm
      (by rw [Group.kleinFourAction_false_true, hfy_U]; simp [Uelt, hm])
  have hu_p : ∀ {m n : Fin g}, ((m : ℕ) = (n : ℕ) ∨ (m : ℕ) = (n : ℕ) + 1) →
      Commute (ρ (.u m)) (ρ (.p n)) := fun {m n} hmn ↦ by
    refine Group.kleinFourPerm_commute _ _ hαx hαy hcomm ?_
    simp only [Group.kleinFourAction_true_false, Group.kleinFourAction_false_true,
      (orientableAlpha_C_B g (Nat.succ_le_of_lt n.isLt)).2.1, hfy_U m]
    rcases hmn with hmn | hmn; · cases Fin.ext hmn; simp [Uelt, orientableC_step g m.isLt,
      orientableB_step g m.isLt, mul_assoc]
    · simp [Uelt, ← hmn, mul_assoc]
  have hadj : ∀ {x y : OrientableRACGVertex g},
      (orientableRACGGraph g).Adj x y → Commute (ρ x) (ρ y)
    | .v0, .v1, _ | .v1, .v0, _ => Group.kleinFourPerm_commute _ _ hαx hαy hcomm (by simp)
    | .v0, .p _, h => hv0_p h | .p _, .v0, h => (hv0_p h).symm
    | .v1, .u _, h => hv1_u h | .u _, .v1, h => (hv1_u h).symm
    | .u _, .p _, h => hu_p h | .p _, .u _, h => (hu_p h).symm
  let ρtilde := (orientableRACGGraph g).racgLift ρ hsq hadj
  let L := Group.kleinFourLeftReg _ _ hαx hαy hcomm
  have hQ : ∀ j : Fin (g + 1), ρtilde (orientableRACGQ g j) = L (orientableB g j)⁻¹ :=
    Fin.cases (by simp [ρtilde, L]) fun i ↦ by
      rw [orientableRACGQ_succ, MonoidHom.map_mul, SimpleGraph.racgLift_racgSimple,
        SimpleGraph.racgLift_racgSimple]; dsimp only [ρ]; rw [Group.kleinFourPerm_mul]
      simp [L, Group.kleinFourLeftReg_def, (orientableAlpha_C_B g (Nat.succ_le_of_lt i.isLt)).2.2.1]
  refine SimpleGraph.injective_of_racgLift_comp_eq_kleinFourLeftReg (orientableRACGGraph g)
    _ _ hαx hαy hcomm (toRACGHom g) ρ hsq hadj (hom_ext (fun m ↦ ?_) (fun m ↦ ?_) (·.elim0))
  · have hv0u : ρ .v0 * ρ (.u m) = L (orientableB g m * (a g 0 m)⁻¹ * (orientableB g m)⁻¹) := by
      dsimp only [ρ]; rw [Group.kleinFourPerm_mul, Group.kleinFourAction_true_false, hfx_U m]
      simp [L, Group.kleinFourLeftReg_def, Uelt, mul_assoc]
    rw [MonoidHom.comp_apply, toRACGHom_a, map_inv, MonoidHom.map_mul, MonoidHom.map_mul,
      MonoidHom.map_mul, SimpleGraph.racgLift_racgSimple, SimpleGraph.racgLift_racgSimple, map_inv]
    change (ρtilde _ * ρ .v0 * ρ (.u m) * (ρtilde _)⁻¹)⁻¹ = L (a g 0 m)
    rw [mul_assoc _ (ρ .v0) (ρ (.u m)), hQ, Fin.val_castSucc, hv0u, ← map_inv, ← MonoidHom.map_mul,
      ← MonoidHom.map_mul, ← map_inv]; congr 1; simp [mul_assoc]
  · simp only [MonoidHom.comp_apply, toRACGHom_b, map_inv, map_mul]
    rw [hQ, hQ, Fin.val_succ, Fin.val_castSucc, ← map_inv, ← MonoidHom.map_mul, ← map_inv]
    congr 1; simp [orientableB_step g m.isLt, mul_assoc]

/-- Every orientable surface group `S⁺(g, m)` is finitely generated. -/
instance instGroupFGOrientable (g m : ℕ) : Group.FG (Orientable g m) := by
  have : Finite (OrientableGenerator g m) := .of_equiv ((Fin g ⊕ Fin g) ⊕ Fin m)
    { toFun | .inl (.inl i) => .a i | .inl (.inr i) => .b i | .inr j => .peripheral j
      invFun | .a i => .inl (.inl i) | .b i => .inl (.inr i) | .peripheral j => .inr j
      left_inv := by rintro ((_ | _) | _) <;> rfl, right_inv := by rintro (_ | _ | _) <;> rfl }
  exact fg_presentedGroup_of_finite _

/-- Every closed orientable surface group `S⁺(g, 0)` embeds into a finite RACG. -/
instance instEmbedsInFiniteRACGOrientableZero (g : ℕ) : Group.EmbedsInFiniteRACG (Orientable g 0) :=
  .of_injective_racg (toRACGHom g) (toRACGHom_injective g)

/-- Every closed orientable surface group `S⁺(g, 0)` is residually finite. -/
instance instResiduallyFiniteOrientableZero (g : ℕ) : Group.ResiduallyFinite (Orientable g 0) :=
  Group.EmbedsInFiniteRACG.residuallyFinite

/-- Every closed orientable surface group `S⁺(g, 0)` is Hopfian. -/
instance instIsHopfianOrientableZero (g : ℕ) : Group.IsHopfian (Orientable g 0) := inferInstance
end Orientable
end TauCeti.SurfaceGroup

/-! ### Part 4: Disjoint-Union Right-Angled Coxeter Groups and Surface Free Products -/
namespace SimpleGraph
/-- Definitional unfolding of adjacency in `SimpleGraph.sigmaGraph Γ`. -/
theorem sigmaGraph_def {ι : Type*} {V : ι → Type*} (Γ : ∀ i, SimpleGraph (V i)) (x y : Σ i, V i) :
    (sigmaGraph Γ).Adj x y ↔ ∃ h : x.1 = y.1, (Γ x.1).Adj x.2 (h ▸ y.2) := Iff.rfl

/-- Two vertices in the same component `i` are adjacent in `sigmaGraph Γ` iff adjacent in `Γ i`. -/
theorem sigmaGraph_adj_mk_self {ι : Type*} {V : ι → Type*}
    (Γ : ∀ i, SimpleGraph (V i)) {i : ι} {u v : V i} :
    (sigmaGraph Γ).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (Γ i).Adj u v := sigmaGraph_adj_mk_mk Γ u v

/-- Vertices in distinct components of `SimpleGraph.sigmaGraph Γ` are non-adjacent. -/
theorem sigmaGraph_not_adj_of_ne {ι : Type*} {V : ι → Type*} (Γ : ∀ i, SimpleGraph (V i))
    {x y : Σ i, V i} (hne : x.1 ≠ y.1) : ¬ (sigmaGraph Γ).Adj x y := fun ⟨h, _⟩ ↦ hne h

private lemma coprodI_of_racgSimple_comm {ι : Type*} {V : ι → Type*} (Γ : ∀ i, SimpleGraph (V i))
    {x y : Σ i, V i} (hadj : (sigmaGraph Γ).Adj x y) : Commute
    (Monoid.CoprodI.of (M := fun i ↦ (Γ i).RightAngledCoxeterGroup) ((Γ x.1).racgSimple x.2))
    (Monoid.CoprodI.of (M := fun i ↦ (Γ i).RightAngledCoxeterGroup) ((Γ y.1).racgSimple y.2)) := by
  rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩; obtain ⟨h, hij⟩ := (sigmaGraph_def Γ _ _).mp hadj
  dsimp only at h hij; subst h; exact ((Γ i).commute_racgSimple_of_adj hij).map
    (Monoid.CoprodI.of (M := fun k ↦ (Γ k).RightAngledCoxeterGroup))

/-- Canonical group isomorphism `Asterisk_i W(Γ_i) ≃* W(∐_i Γ_i)`. -/
noncomputable def coprodIRACGEquiv {ι : Type*} {V : ι → Type*} (Γ : ∀ i, SimpleGraph (V i)) :
    Monoid.CoprodI (fun i ↦ (Γ i).RightAngledCoxeterGroup) ≃*
      (sigmaGraph Γ).RightAngledCoxeterGroup := MonoidHom.toMulEquiv
    (Monoid.CoprodI.lift fun i ↦ (Γ i).racgLift (fun u ↦ (sigmaGraph Γ).racgSimple ⟨i, u⟩)
      (fun u ↦ (sigmaGraph Γ).racgSimple_mul_self ⟨i, u⟩)
      fun hadj ↦ (sigmaGraph Γ).commute_racgSimple_of_adj ((sigmaGraph_adj_mk_self Γ).mpr hadj))
    ((sigmaGraph Γ).racgLift (fun x ↦ Monoid.CoprodI.of (M := fun i ↦ (Γ i).RightAngledCoxeterGroup)
        ((Γ x.1).racgSimple x.2)) (fun x ↦ by rw [← map_mul, (Γ x.1).racgSimple_mul_self, map_one])
      fun hadj ↦ coprodI_of_racgSimple_comm Γ hadj)
    (Monoid.CoprodI.ext_hom _ _ fun i ↦ (Γ i).racg_hom_ext fun u ↦ by
      simp only [MonoidHom.comp_apply, Monoid.CoprodI.lift_of, SimpleGraph.racgLift_racgSimple,
        MonoidHom.id_apply]) ((sigmaGraph Γ).racg_hom_ext fun ⟨i, u⟩ ↦ by
      rw [MonoidHom.comp_apply, SimpleGraph.racgLift_racgSimple, Monoid.CoprodI.lift_of,
        SimpleGraph.racgLift_racgSimple, MonoidHom.id_apply])

/-- Pointwise unfolding of `SimpleGraph.coprodIRACGEquiv`. -/
theorem coprodIRACGEquiv_def {ι : Type*} {V : ι → Type*} (Γ : ∀ i, SimpleGraph (V i))
    (x : Monoid.CoprodI (fun i ↦ (Γ i).RightAngledCoxeterGroup)) : coprodIRACGEquiv Γ x =
      Monoid.CoprodI.lift (fun i ↦ (Γ i).racgLift (fun u ↦ (sigmaGraph Γ).racgSimple ⟨i, u⟩)
        (fun u ↦ (sigmaGraph Γ).racgSimple_mul_self ⟨i, u⟩) fun h ↦
          (sigmaGraph Γ).commute_racgSimple_of_adj ((sigmaGraph_adj_mk_self Γ).mpr h)) x := by rfl

/-- Evaluating `SimpleGraph.coprodIRACGEquiv Γ` on an embedded Coxeter generator. -/
@[simp, grind =] theorem coprodIRACGEquiv_of_racgSimple {ι : Type*} {V : ι → Type*}
    (Γ : ∀ i, SimpleGraph (V i)) (i : ι) (u : V i) :
    coprodIRACGEquiv Γ (Monoid.CoprodI.of (M := fun j ↦ (Γ j).RightAngledCoxeterGroup)
      ((Γ i).racgSimple u)) = (sigmaGraph Γ).racgSimple ⟨i, u⟩ := by
  rw [coprodIRACGEquiv_def, Monoid.CoprodI.lift_of, SimpleGraph.racgLift_racgSimple]

/-- Evaluating `(SimpleGraph.coprodIRACGEquiv Γ).symm` on a generator of `W(sigmaGraph Γ)`. -/
@[simp, grind =] theorem coprodIRACGEquiv_symm_racgSimple {ι : Type*} {V : ι → Type*}
    (Γ : ∀ i, SimpleGraph (V i)) (i : ι) (u : V i) :
    (coprodIRACGEquiv Γ).symm ((sigmaGraph Γ).racgSimple ⟨i, u⟩) =
      Monoid.CoprodI.of (M := fun j ↦ (Γ j).RightAngledCoxeterGroup) ((Γ i).racgSimple u) :=
  (sigmaGraph Γ).racgLift_racgSimple _ _ (fun hadj ↦ coprodI_of_racgSimple_comm Γ hadj) ⟨i, u⟩
end SimpleGraph
namespace Monoid.CoprodI
/-- Finite-index free products of groups embedding into finite RACGs embed into a finite RACG. -/
instance instEmbedsInFiniteRACG {ι : Type*} [Finite ι] (M : ι → Type*) [∀ i, Group (M i)]
    [∀ i, Group.EmbedsInFiniteRACG (M i)] : Group.EmbedsInFiniteRACG (CoprodI M) := by
  choose V hV Γ f hf using fun i ↦ Group.EmbedsInFiniteRACG.exists_injective (G := M i)
  exact .of_injective_racg ((SimpleGraph.coprodIRACGEquiv Γ).toMonoidHom.comp (map f))
    ((SimpleGraph.coprodIRACGEquiv Γ).injective.comp (map_injective hf))

/-- Finite-index free products of finitely generated groups in `EmbedsInFiniteRACG` are Hopfian. -/
theorem isHopfian_of_embedsInFiniteRACG {ι : Type*} [Finite ι] (M : ι → Type*) [∀ i, Group (M i)]
    [∀ i, Group.FG (M i)] [∀ i, Group.EmbedsInFiniteRACG (M i)] : Group.IsHopfian (CoprodI M) :=
  Group.EmbedsInFiniteRACG.isHopfian
end Monoid.CoprodI
namespace Monoid.Coprod
/-- The binary free product of two groups embedding into finite RACGs embeds into a finite RACG. -/
instance instEmbedsInFiniteRACG (G H : Type*) [Group G] [Group H]
    [Group.EmbedsInFiniteRACG G] [Group.EmbedsInFiniteRACG H] :
    Group.EmbedsInFiniteRACG (Coprod G H) := by
  have : ∀ b : Bool, Group.EmbedsInFiniteRACG (boolFamily G H b) := fun b ↦ by
    cases b <;> exact (MulEquiv.embedsInFiniteRACG_iff MulEquiv.ulift).mpr inferInstance
  exact (MulEquiv.embedsInFiniteRACG_iff (mulEquivCoprodIBool G H)).mpr inferInstance

/-- Binary free products of finitely generated groups embedding into finite RACGs are Hopfian. -/
theorem isHopfian_of_embedsInFiniteRACG (G H : Type*) [Group G] [Group H]
    [Group.FG G] [Group.FG H] [Group.EmbedsInFiniteRACG G] [Group.EmbedsInFiniteRACG H] :
    Group.IsHopfian (Coprod G H) := Group.EmbedsInFiniteRACG.isHopfian

/-- For any finite family `(S i)` of groups each isomorphic to `S⁺(g, 0)`, `S⁻(k, 0)`, or
`Multiplicative (ZMod 2)` and any finite type `A`, the free product `(Asterisk_i S_i) * F_A` embeds
into a finite right-angled Coxeter group and is residually finite and Hopfian. -/
theorem surface_freeGroup_embedsInFiniteRACG_residuallyFinite_isHopfian
    {I : Type*} [Finite I] {S : I → Type*} [∀ i, Group (S i)] (A : Type*) [Finite A]
    (hS : ∀ i : I, (∃ g : ℕ, Nonempty (S i ≃* TauCeti.SurfaceGroup.Orientable g 0)) ∨
      (∃ k : ℕ, Nonempty (S i ≃* TauCeti.SurfaceGroup.Nonorientable k 0)) ∨
      Nonempty (S i ≃* Multiplicative (ZMod 2))) :
    Group.EmbedsInFiniteRACG (Coprod (CoprodI S) (FreeGroup A)) ∧
      Group.ResiduallyFinite (Coprod (CoprodI S) (FreeGroup A)) ∧
      Group.IsHopfian (Coprod (CoprodI S) (FreeGroup A)) := by
  have : ∀ i, Group.EmbedsInFiniteRACG (S i) := fun i ↦ by
    rcases hS i with ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨⟨e⟩⟩ <;>
      exact (MulEquiv.embedsInFiniteRACG_iff e).mpr inferInstance
  have : ∀ i, Group.FG (S i) := fun i ↦ by
    have : Group.FG (Multiplicative (ZMod 2)) := Group.fg_of_surjective
      (f := TauCeti.SurfaceGroup.Nonorientable.projectivePlaneEquiv.toMonoidHom)
      TauCeti.SurfaceGroup.Nonorientable.projectivePlaneEquiv.surjective
    rcases hS i with ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨⟨e⟩⟩ <;>
      exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  exact ⟨inferInstance, Group.EmbedsInFiniteRACG.residuallyFinite,
    Group.EmbedsInFiniteRACG.isHopfian⟩
end Monoid.Coprod
end
