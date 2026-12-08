module

public import PaperLib.GroupTheory.GraphOfGroups.FundamentalGroupoid
public import Mathlib.GroupTheory.Complement

/-!
# Higgins's Coset Normal Form for Graphs of Groups

Parameterizes Higgins's van der Waerden normal-form representation of `𝔸`-paths for any
`𝔸 : GraphOfGroups.{u, v, w, x} Γ` by an arbitrary family of normalized right-coset transversals
`hS : 𝔸.IsRightTransversal S`.

## Main declarations

* `TauCeti.GraphOfGroups.ωHom`, `TauCeti.GraphOfGroups.αHom`, `Path.Homotopic.dart_omegaHom`
* `TauCeti.GraphOfGroups.IsRightTransversal`, `exists_isRightTransversal`,
  `defaultRightTransversal`, `IsRightTransversal.existsUnique_ω_mul_mem`,
  `IsRightTransversal.existsUnique_ωHom_mul_mem`, `IsRightTransversal.cosetRep`,
  `IsRightTransversal.cosetCoord`
* `TauCeti.GraphOfGroups.RawTail`, `RawTail.IsNormal`, `NormalTail`, `CosetNormalWord`,
  `IsRightTransversal.evalPath`, `IsRightTransversal.toNormalWord`,
  `IsRightTransversal.existsUnique_normalWord_homotopic`, `Path.homotopic_iff_toNormalWord_eq`,
  `IsRightTransversal.quotientPathEquivNormalWord`, `FundamentalGroupoid.homEquivNormalWord`,
  `π₁.equivNormalWord`, `Path.ofVertex_homotopic_iff`
-/

@[expose] public section

universe u v w x

namespace TauCeti.GraphOfGroups

section BoundaryHoms
variable {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ)

/-- The target boundary monomorphism `A_e →* A_b` attached to a quiver arrow `e : a ⟶ b` of `Γ`. -/
def ωHom {a b : Γ.V} (e : a ⟶ b) : 𝔸.edgeGroup (Γ.toGeomEdge e.1) →* 𝔸.vertexGroup b :=
  (MulEquiv.cast (M := 𝔸.vertexGroup) e.2.2).toMonoidHom.comp (𝔸.ω e.1)

/-- Definitional unfolding of `𝔸.ωHom e` via `MulEquiv.cast` and `𝔸.ω e.1`. -/
theorem ωHom_def {a b : Γ.V} (e : a ⟶ b) :
    𝔸.ωHom e = (MulEquiv.cast (M := 𝔸.vertexGroup) e.2.2).toMonoidHom.comp (𝔸.ω e.1) := (rfl)

/-- The source boundary monomorphism `A_e →* A_a` attached to a quiver arrow `e : a ⟶ b` of `Γ`. -/
def αHom {a b : Γ.V} (e : a ⟶ b) : 𝔸.edgeGroup (Γ.toGeomEdge e.1) →* 𝔸.vertexGroup a :=
  (MulEquiv.cast (M := 𝔸.vertexGroup) e.2.1).toMonoidHom.comp (𝔸.α e.1)

/-- Definitional unfolding of `𝔸.αHom e` via `MulEquiv.cast` and `𝔸.α e.1`. -/
theorem αHom_def {a b : Γ.V} (e : a ⟶ b) :
    𝔸.αHom e = (MulEquiv.cast (M := 𝔸.vertexGroup) e.2.1).toMonoidHom.comp (𝔸.α e.1) := (rfl)

/-- The target boundary monomorphism `𝔸.ωHom e` of a quiver arrow is injective. -/
theorem ωHom_injective {a b : Γ.V} (e : a ⟶ b) : Function.Injective (𝔸.ωHom e) := by
  rcases e with ⟨d, _, rfl⟩; exact 𝔸.ω_injective d

/-- The source boundary monomorphism `𝔸.αHom e` of a quiver arrow is injective. -/
theorem αHom_injective {a b : Γ.V} (e : a ⟶ b) : Function.Injective (𝔸.αHom e) := by
  rcases e with ⟨d, rfl, _⟩; exact 𝔸.α_injective d

private theorem ωHom_eq_of_val_eq {a b : Γ.V} (e : a ⟶ b) {d : Γ.E} (he : e.1 = d)
    (ht : Γ.tgt d = b) (c : 𝔸.edgeGroup (Γ.toGeomEdge e.1)) :
    𝔸.ωHom e c = MulEquiv.cast (M := 𝔸.vertexGroup) ht
      (𝔸.ω d (MulEquiv.cast (M := 𝔸.edgeGroup) (congrArg Γ.toGeomEdge he) c)) := by
  rcases e with ⟨_, _, hb⟩; dsimp at he; subst he; subst ht
  obtain rfl : hb = rfl := Subsingleton.elim _ _; rfl

private theorem αHom_eq_of_val_eq {a b : Γ.V} (e : a ⟶ b) {d : Γ.E} (he : e.1 = d)
    (hs : Γ.src d = a) (c : 𝔸.edgeGroup (Γ.toGeomEdge e.1)) :
    𝔸.αHom e c = MulEquiv.cast (M := 𝔸.vertexGroup) hs
      (𝔸.α d (MulEquiv.cast (M := 𝔸.edgeGroup) (congrArg Γ.toGeomEdge he) c)) := by
  rcases e with ⟨_, ha, _⟩; dsimp at he; subst he; subst hs
  obtain rfl : ha = rfl := Subsingleton.elim _ _; rfl

/-- Evaluating `𝔸.ωHom` on the canonical quiver dart `Γ.dart d` recovers `𝔸.ω d`. -/
@[simp] theorem ωHom_dart (d : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge (Γ.dart d).1)) :
    𝔸.ωHom (Γ.dart d) c =
      𝔸.ω d (MulEquiv.cast (M := 𝔸.edgeGroup) (congrArg Γ.toGeomEdge (Γ.dart_val d)) c) :=
  ωHom_eq_of_val_eq 𝔸 (Γ.dart d) (Γ.dart_val d) rfl c

/-- Evaluating `𝔸.αHom` on the canonical quiver dart `Γ.dart d` recovers `𝔸.α d`. -/
@[simp] theorem αHom_dart (d : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge (Γ.dart d).1)) :
    𝔸.αHom (Γ.dart d) c =
      𝔸.α d (MulEquiv.cast (M := 𝔸.edgeGroup) (congrArg Γ.toGeomEdge (Γ.dart_val d)) c) :=
  αHom_eq_of_val_eq 𝔸 (Γ.dart d) (Γ.dart_val d) rfl c

/-- The terminal boundary map of a reversed quiver dart agrees with the initial map `αHom`. -/
@[simp] theorem ωHom_reverse {a b : Γ.V} (e : a ⟶ b)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge (Quiver.reverse e).1)) :
    𝔸.ωHom (Quiver.reverse e) c = 𝔸.αHom e (MulEquiv.cast (M := 𝔸.edgeGroup)
      ((congrArg Γ.toGeomEdge (Γ.reverse_val e)).trans (Γ.toGeomEdge_rev e.1)) c) := by
  rw [ωHom_eq_of_val_eq 𝔸 (Quiver.reverse e) (Γ.reverse_val e) ((Γ.tgt_rev e.1).trans e.2.1) c,
    𝔸.ω_rev_apply, αHom_eq_of_val_eq 𝔸 e rfl e.2.1]; simp only [MulEquiv.cast_apply, cast_cast]

/-- The initial boundary map of a reversed quiver dart agrees with the terminal map `ωHom`. -/
@[simp] theorem αHom_reverse {a b : Γ.V} (e : a ⟶ b)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge (Quiver.reverse e).1)) :
    𝔸.αHom (Quiver.reverse e) c = 𝔸.ωHom e (MulEquiv.cast (M := 𝔸.edgeGroup)
      ((congrArg Γ.toGeomEdge (Γ.reverse_val e)).trans (Γ.toGeomEdge_rev e.1)) c) := by
  have aux : ∀ (f : a ⟶ b) (hf : f = e) (d : 𝔸.edgeGroup (Γ.toGeomEdge f.1)),
      𝔸.ωHom f d = 𝔸.ωHom e
        (MulEquiv.cast (M := 𝔸.edgeGroup) (congrArg Γ.toGeomEdge (congrArg Subtype.val hf)) d) := by
    rintro _ rfl _; rfl
  let c₀ := MulEquiv.cast (M := 𝔸.edgeGroup)
    (congrArg Γ.toGeomEdge (congrArg Subtype.val (Quiver.reverse_reverse e))).symm
    (MulEquiv.cast (M := 𝔸.edgeGroup)
      ((congrArg Γ.toGeomEdge (Γ.reverse_val e)).trans (Γ.toGeomEdge_rev e.1)) c)
  have key := 𝔸.ωHom_reverse (Quiver.reverse e) c₀
  rw [aux _ (Quiver.reverse_reverse e)] at key
  refine (congrArg (𝔸.αHom (Quiver.reverse e)) ?_).trans (key.symm.trans (congrArg (𝔸.ωHom e) ?_))
  all_goals simp only [c₀, MulEquiv.cast_apply, cast_cast, cast_eq]

variable {𝔸} in
/-- Moving an edge-group element across a quiver arrow `e : a ⟶ b` gives homotopic `𝔸`-paths:
`p · e · ωHom e c ~ p · αHom e c · e`. -/
theorem Path.Homotopic.dart_omegaHom {x : 𝔸.LetterVertex} {a b : Γ.V}
    (e : a ⟶ b) (c : 𝔸.edgeGroup (Γ.toGeomEdge e.1)) (p : 𝔸.Path x ⟨a⟩) :
    Path.Homotopic ((p.cons (.dart e)).cons (.vertex (𝔸.ωHom e c)))
      ((p.cons (.vertex (𝔸.αHom e c))).cons (.dart e)) := by
  rcases e with ⟨d, rfl, rfl⟩
  change Path.Homotopic
    ((p.cons (.dart (⟨d, rfl, rfl⟩ : Γ.src d ⟶ Γ.tgt d))).cons (.vertex (𝔸.ω d c)))
    ((p.cons (.vertex (𝔸.α d c))).cons (.dart (⟨d, rfl, rfl⟩ : Γ.src d ⟶ Γ.tgt d)))
  rw [show (⟨d, rfl, rfl⟩ : Γ.src d ⟶ Γ.tgt d) = Γ.dart d from Subtype.ext (Γ.dart_val d).symm]
  exact Path.Homotopic.dart_ω d c p
end BoundaryHoms

section RightTransversal
variable {Γ : SerreGraph.{u, v}}
/-- A family `S` of subsets `S e ⊆ A_{tgt e}` indexed by darts `e : Γ.E` is a family of normalized
right-coset transversals for `𝔸` if each `S e` is a right complement to `(𝔸.ω e).range` in
`A_{tgt e}` and `1 ∈ S e`. -/
def IsRightTransversal (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    (S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))) : Prop :=
  ∀ e : Γ.E, Subgroup.IsComplement ((𝔸.ω e).range : Set (𝔸.vertexGroup (Γ.tgt e))) (S e) ∧
    (1 : 𝔸.vertexGroup (Γ.tgt e)) ∈ S e

/-- `𝔸.IsRightTransversal S` holds iff each `S e` is a right complement to `(𝔸.ω e).range`
containing `1`. -/
@[simp, grind =] theorem isRightTransversal_iff (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    (S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))) :
    𝔸.IsRightTransversal S ↔ ∀ e : Γ.E,
      Subgroup.IsComplement ((𝔸.ω e).range : Set (𝔸.vertexGroup (Γ.tgt e))) (S e) ∧
        (1 : 𝔸.vertexGroup (Γ.tgt e)) ∈ S e := Iff.rfl

/-- Every graph of groups admits a family of normalized right-coset transversals. -/
theorem exists_isRightTransversal (𝔸 : GraphOfGroups.{u, v, w, x} Γ) :
    ∃ S, 𝔸.IsRightTransversal S := by
  choose S hS using fun e : Γ.E ↦ ((𝔸.ω e).range).exists_isComplement_right 1; exact ⟨S, hS⟩

/-- Classical choice of a family of normalized right-coset transversals for `𝔸`. -/
noncomputable def defaultRightTransversal (𝔸 : GraphOfGroups.{u, v, w, x} Γ) :
    ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e)) := (exists_isRightTransversal 𝔸).choose

/-- `𝔸.defaultRightTransversal` is a family of normalized right-coset transversals for `𝔸`. -/
theorem isRightTransversal_defaultRightTransversal (𝔸 : GraphOfGroups.{u, v, w, x} Γ) :
    𝔸.IsRightTransversal 𝔸.defaultRightTransversal := (exists_isRightTransversal 𝔸).choose_spec

namespace IsRightTransversal
variable {𝔸 : GraphOfGroups.{u, v, w, x} Γ} {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))}
/-- Each `S e` in a normalized right-coset transversal family is a right complement to
`(𝔸.ω e).range`. -/
theorem isComplement (hS : 𝔸.IsRightTransversal S) (e : Γ.E) :
    Subgroup.IsComplement ((𝔸.ω e).range : Set (𝔸.vertexGroup (Γ.tgt e))) (S e) := (hS e).1

/-- Each `S e` in a normalized right-coset transversal family contains `1`. -/
theorem one_mem (hS : 𝔸.IsRightTransversal S) (e : Γ.E) :
    (1 : 𝔸.vertexGroup (Γ.tgt e)) ∈ S e := (hS e).2

/-- Unique right-coset factorization along a dart `d : Γ.E`: every `g ∈ A_{tgt d}` factors uniquely
as `g = ω_d(c) * s` with `c ∈ A_d` and `s ∈ S d`. -/
theorem existsUnique_ω_mul_mem (hS : 𝔸.IsRightTransversal S) (d : Γ.E)
    (g : 𝔸.vertexGroup (Γ.tgt d)) :
    ∃! cs : 𝔸.edgeGroup (Γ.toGeomEdge d) × 𝔸.vertexGroup (Γ.tgt d),
      cs.2 ∈ S d ∧ 𝔸.ω d cs.1 * cs.2 = g := by
  obtain ⟨⟨⟨_, c, rfl⟩, ⟨s, hs⟩⟩, hmul, hunique⟩ := (hS d).1.existsUnique g
  refine ⟨(c, s), ⟨hs, hmul⟩, fun ⟨c', s'⟩ ⟨hs', hmul'⟩ ↦ ?_⟩
  have heq := hunique (⟨𝔸.ω d c', c', rfl⟩, ⟨s', hs'⟩) hmul'
  exact Prod.ext (𝔸.ω_injective d (congrArg (fun p ↦ p.1.1) heq)) (congrArg (fun p ↦ p.2.1) heq)

/-- Unique right-coset factorization along a quiver arrow `e : a ⟶ b`: every `g ∈ A_b` factors
uniquely as `g = ωHom e c * s` with `c ∈ A_{e.1}` and the cast of `s` in `S e.1`. -/
theorem existsUnique_ωHom_mul_mem (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (e : a ⟶ b)
    (g : 𝔸.vertexGroup b) :
    ∃! cs : 𝔸.edgeGroup (Γ.toGeomEdge e.1) × 𝔸.vertexGroup b,
      MulEquiv.cast (M := 𝔸.vertexGroup) e.2.2.symm cs.2 ∈ S e.1 ∧ 𝔸.ωHom e cs.1 * cs.2 = g := by
  rcases e with ⟨d, _, rfl⟩; exact hS.existsUnique_ω_mul_mem d g

/-- Right-coset representative `ρ_e(g) ∈ A_b` with respect to `S e.1`. -/
noncomputable def cosetRep (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (e : a ⟶ b)
    (g : 𝔸.vertexGroup b) : 𝔸.vertexGroup b := (hS.existsUnique_ωHom_mul_mem e g).exists.choose.2

/-- Definitional unfolding of `hS.cosetRep e g` as the chosen transversal representative. -/
theorem cosetRep_def (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (e : a ⟶ b) (g : 𝔸.vertexGroup b) :
    hS.cosetRep e g = (hS.existsUnique_ωHom_mul_mem e g).exists.choose.2 := (rfl)

/-- Edge-group coordinate `c_e(g) ∈ A_{e.1}` satisfying `ωHom e c_e(g) * ρ_e(g) = g`. -/
noncomputable def cosetCoord (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (e : a ⟶ b)
    (g : 𝔸.vertexGroup b) : 𝔸.edgeGroup (Γ.toGeomEdge e.1) :=
  (hS.existsUnique_ωHom_mul_mem e g).exists.choose.1

/-- Definitional unfolding of `hS.cosetCoord e g` as the chosen edge-group coordinate. -/
theorem cosetCoord_def (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (e : a ⟶ b)
    (g : 𝔸.vertexGroup b) :
    hS.cosetCoord e g = (hS.existsUnique_ωHom_mul_mem e g).exists.choose.1 := (rfl)

/-- The cast of `hS.cosetRep e g` along `e.2.2.symm` belongs to the transversal `S e.1`. -/
theorem cosetRep_mem (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (e : a ⟶ b) (g : 𝔸.vertexGroup b) :
    MulEquiv.cast (M := 𝔸.vertexGroup) e.2.2.symm (hS.cosetRep e g) ∈ S e.1 :=
  (hS.existsUnique_ωHom_mul_mem e g).exists.choose_spec.1

/-- Along `Γ.dart d`, the right-coset representative `hS.cosetRep (Γ.dart d) g` lies in `S d`. -/
theorem cosetRep_dart_mem (hS : 𝔸.IsRightTransversal S) (d : Γ.E) (g : 𝔸.vertexGroup (Γ.tgt d)) :
    hS.cosetRep (Γ.dart d) g ∈ S d := by
  have aux : ∀ {b : Γ.V} (f : Γ.src d ⟶ b) (hd : f.1 = d) (hb : Γ.tgt d = b) (s : 𝔸.vertexGroup b),
      MulEquiv.cast (M := 𝔸.vertexGroup) f.2.2.symm s ∈ S f.1 →
        MulEquiv.cast (M := 𝔸.vertexGroup) hb.symm s ∈ S d := by
    rintro _ ⟨_, _, ht⟩ hd hb s hs; dsimp at hd hs; subst hd; subst hb
    obtain rfl : ht = rfl := Subsingleton.elim _ _; exact hs
  exact aux (Γ.dart d) (Γ.dart_val d) rfl _ (hS.cosetRep_mem (Γ.dart d) g)

/-- Right-coset factorization `ωHom e (hS.cosetCoord e g) * hS.cosetRep e g = g`. -/
theorem ωHom_cosetCoord_mul_cosetRep (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (e : a ⟶ b)
    (g : 𝔸.vertexGroup b) : 𝔸.ωHom e (hS.cosetCoord e g) * hS.cosetRep e g = g :=
  (hS.existsUnique_ωHom_mul_mem e g).exists.choose_spec.2

/-- Uniqueness of coordinates in `ωHom e c * s = g` with `s` in `S e.1`. -/
theorem eq_cosetCoord_and_cosetRep_of_mem (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} {e : a ⟶ b}
    {c : 𝔸.edgeGroup (Γ.toGeomEdge e.1)} {s g : 𝔸.vertexGroup b}
    (hs : MulEquiv.cast (M := 𝔸.vertexGroup) e.2.2.symm s ∈ S e.1) (hmul : 𝔸.ωHom e c * s = g) :
    c = hS.cosetCoord e g ∧ s = hS.cosetRep e g :=
  Prod.ext_iff.mp ((hS.existsUnique_ωHom_mul_mem e g).unique (y₁ := (c, s)) ⟨hs, hmul⟩
    ⟨hS.cosetRep_mem e g, hS.ωHom_cosetCoord_mul_cosetRep e g⟩)

/-- `hS.cosetRep e s = s` holds iff `s` (transported to `tgt e.1`) lies in the transversal
`S e.1`. -/
@[simp] theorem cosetRep_eq_self_iff (hS : 𝔸.IsRightTransversal S) {a b : Γ.V}
    (e : a ⟶ b) (s : 𝔸.vertexGroup b) :
    hS.cosetRep e s = s ↔ MulEquiv.cast (M := 𝔸.vertexGroup) e.2.2.symm s ∈ S e.1 :=
  ⟨fun h ↦ h ▸ hS.cosetRep_mem e s, fun hs ↦
    (hS.eq_cosetCoord_and_cosetRep_of_mem hs (by rw [map_one, one_mul])).2.symm⟩

/-- `hS.cosetRep e g = 1` holds iff `g` lies in the range of `𝔸.ωHom e`. -/
@[simp, grind =] theorem cosetRep_eq_one_iff (hS : 𝔸.IsRightTransversal S) {a b : Γ.V}
    (e : a ⟶ b) (g : 𝔸.vertexGroup b) : hS.cosetRep e g = 1 ↔ g ∈ (𝔸.ωHom e).range := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [← hS.ωHom_cosetCoord_mul_cosetRep e g, h, mul_one]; exact ⟨hS.cosetCoord e g, rfl⟩
  · subst hc; refine (hS.eq_cosetCoord_and_cosetRep_of_mem ?_ (mul_one _)).2.symm
    simpa only [map_one] using hS.one_mem e.1

/-- Left multiplication by an element of `(𝔸.ωHom e).range` preserves `hS.cosetRep e`. -/
@[simp] theorem cosetRep_ωHom_mul (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (e : a ⟶ b)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e.1)) (g : 𝔸.vertexGroup b) :
    hS.cosetRep e (𝔸.ωHom e c * g) = hS.cosetRep e g :=
  (hS.eq_cosetCoord_and_cosetRep_of_mem (c := c * hS.cosetCoord e g) (hS.cosetRep_mem e g)
    (by rw [map_mul, mul_assoc, hS.ωHom_cosetCoord_mul_cosetRep])).2.symm

/-- Left multiplication by `𝔸.ωHom e c` left-multiplies `hS.cosetCoord e` by `c`. -/
@[simp] theorem cosetCoord_ωHom_mul (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (e : a ⟶ b)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e.1)) (g : 𝔸.vertexGroup b) :
    hS.cosetCoord e (𝔸.ωHom e c * g) = c * hS.cosetCoord e g :=
  (hS.eq_cosetCoord_and_cosetRep_of_mem (s := hS.cosetRep e g) (hS.cosetRep_mem e g)
    (by rw [map_mul, mul_assoc, hS.ωHom_cosetCoord_mul_cosetRep])).1.symm

/-- `hS.cosetRep e` is idempotent. -/
@[simp] theorem cosetRep_cosetRep (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (e : a ⟶ b)
    (g : 𝔸.vertexGroup b) : hS.cosetRep e (hS.cosetRep e g) = hS.cosetRep e g :=
  (hS.cosetRep_eq_self_iff e _).mpr (hS.cosetRep_mem e g)

/-- The edge-group coordinate of a transversal representative `hS.cosetRep e g` is `1`. -/
@[simp] theorem cosetCoord_cosetRep (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (e : a ⟶ b)
    (g : 𝔸.vertexGroup b) : hS.cosetCoord e (hS.cosetRep e g) = 1 :=
  (hS.eq_cosetCoord_and_cosetRep_of_mem (hS.cosetRep_mem e g) (by rw [map_one, one_mul])).1.symm

/-- The transversal representative of `1` is `1`. -/
@[simp] theorem cosetRep_one (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (e : a ⟶ b) :
    hS.cosetRep e 1 = 1 := (hS.cosetRep_eq_one_iff e 1).mpr (𝔸.ωHom e).range.one_mem

/-- The edge-group coordinate of `1` is `1`. -/
@[simp] theorem cosetCoord_one (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (e : a ⟶ b) :
    hS.cosetCoord e 1 = 1 := by simpa only [hS.cosetRep_one] using hS.cosetCoord_cosetRep e 1
end IsRightTransversal
end RightTransversal

section NormalForm
variable {Γ : SerreGraph.{u, v}}
private theorem ofVertex_eq_nil_cons {𝔸 : GraphOfGroups.{u, v, w, x} Γ} {a : Γ.V}
    (g : 𝔸.vertexGroup a) :
    Path.ofVertex g = (Quiver.Path.nil : 𝔸.Path ⟨a⟩ ⟨a⟩).cons (.vertex g) := by
  simpa only [Quiver.Path.nil_comp] using Path.comp_ofVertex (Quiver.Path.nil : 𝔸.Path ⟨a⟩ ⟨a⟩) g

private theorem ofDart_eq_nil_cons {𝔸 : GraphOfGroups.{u, v, w, x} Γ} {a b : Γ.V} (e : a ⟶ b) :
    Path.ofDart e = (Quiver.Path.nil : 𝔸.Path ⟨a⟩ ⟨a⟩).cons (.dart e) := by
  simpa only [Quiver.Path.nil_comp] using Path.comp_ofDart (Quiver.Path.nil : 𝔸.Path ⟨a⟩ ⟨a⟩) e

private theorem ofVertex_comp_ofVertex_homotopic {𝔸 : GraphOfGroups.{u, v, w, x} Γ} {a : Γ.V}
    (g h : 𝔸.vertexGroup a) :
    Path.Homotopic ((Path.ofVertex (𝔸 := 𝔸) g).comp (Path.ofVertex h)) (Path.ofVertex (g * h)) := by
  rw [Path.comp_ofVertex, ofVertex_eq_nil_cons g, ofVertex_eq_nil_cons (g * h)]
  exact Path.Homotopic.mul .nil g h

/-- Unconstrained tail of dart-transversal pairs `(e₁, s₁) · … · (e_k, s_k)` ending at `z`. -/
inductive RawTail (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (z : Γ.V) : Γ.V → Type (max u v w)
  /-- Empty tail at the target vertex `z`. -/
  | nil : RawTail 𝔸 z z
  /-- Prepend a quiver arrow `e : a ⟶ b` and vertex element `s : A_b` to a tail from `b` to `z`. -/
  | cons {a b : Γ.V} (e : a ⟶ b) (s : 𝔸.vertexGroup b) (t : RawTail 𝔸 z b) : RawTail 𝔸 z a

namespace RawTail
variable {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
  {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))} {z : Γ.V}

/-- Normalization predicate on a `RawTail` relative to `hS`: every vertex entry satisfies
`hS.cosetRep e s = s`, and no consecutive `e, 1, rev e` backtrack occurs. -/
def IsNormal (hS : 𝔸.IsRightTransversal S) : ∀ {a : Γ.V}, RawTail 𝔸 z a → Prop
  | _, .nil => True
  | _, .cons (b := b) e s t => hS.cosetRep e s = s ∧
      (∀ {c : Γ.V} (e' : b ⟶ c) (s' : 𝔸.vertexGroup c) (t' : RawTail 𝔸 z c),
        t = .cons e' s' t' → ¬(e'.1 = Γ.rev e.1 ∧ s = 1)) ∧ IsNormal hS t

/-- The empty raw tail is normalized. -/
@[simp] theorem isNormal_nil (hS : 𝔸.IsRightTransversal S) :
    (RawTail.nil : RawTail 𝔸 z z).IsNormal hS := True.intro

/-- `RawTail.cons e s t` is normalized iff `s` is a transversal representative, no forbidden
`(rev e, 1)` cancellation occurs at the head of `t`, and `t` is normalized. -/
@[simp, grind =] theorem isNormal_cons (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (e : a ⟶ b)
    (s : 𝔸.vertexGroup b) (t : RawTail 𝔸 z b) :
    (RawTail.cons e s t).IsNormal hS ↔ hS.cosetRep e s = s ∧
      (∀ {c : Γ.V} (e' : b ⟶ c) (s' : 𝔸.vertexGroup c) (t' : RawTail 𝔸 z c),
        t = .cons e' s' t' → ¬(e'.1 = Γ.rev e.1 ∧ s = 1)) ∧ t.IsNormal hS := Iff.rfl

/-- Characterization of `RawTail.IsNormal` on `cons` directly via membership in `S e.1`. -/
theorem isNormal_cons_iff_mem (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (e : a ⟶ b)
    (s : 𝔸.vertexGroup b) (t : RawTail 𝔸 z b) :
    (RawTail.cons e s t).IsNormal hS ↔ MulEquiv.cast (M := 𝔸.vertexGroup) e.2.2.symm s ∈ S e.1 ∧
      (∀ {c : Γ.V} (e' : b ⟶ c) (s' : 𝔸.vertexGroup c) (t' : RawTail 𝔸 z c),
        t = .cons e' s' t' → ¬(e'.1 = Γ.rev e.1 ∧ s = 1)) ∧ t.IsNormal hS := by
  rw [isNormal_cons, hS.cosetRep_eq_self_iff]

/-- A single-step `RawTail` whose vertex entry equals its `hS`-coset representative is normal. -/
theorem isNormal_cons_nil (hS : 𝔸.IsRightTransversal S) {a : Γ.V} (e : a ⟶ z)
    (s : 𝔸.vertexGroup z) (hs : hS.cosetRep e s = s) : (RawTail.cons e s .nil).IsNormal hS := by
  rw [isNormal_cons]; refine ⟨hs, ?_, True.intro⟩; intro _ _ _ _ h; cases h

/-- Prepending `(e, hS.cosetRep e g)` preserves normality when no head pinch occurs. -/
theorem isNormal_cons_cons_of_not (hS : 𝔸.IsRightTransversal S) {a b c : Γ.V} (e : a ⟶ b)
    (g : 𝔸.vertexGroup b) (e' : b ⟶ c) (s' : 𝔸.vertexGroup c) (t' : RawTail 𝔸 z c)
    (ht : (RawTail.cons e' s' t').IsNormal hS) (h : ¬(e'.1 = Γ.rev e.1 ∧ hS.cosetRep e g = 1)) :
    (RawTail.cons e (hS.cosetRep e g) (.cons e' s' t')).IsNormal hS :=
  ⟨hS.cosetRep_cosetRep e g, fun {_} _ _ _ heq ↦ by
    injection heq with _ hc₁ he₁ _ _; subst hc₁; rw [← eq_of_heq he₁]; exact h, ht⟩

/-- Ordered list of darts in a `RawTail`. -/
def darts : ∀ {a : Γ.V}, RawTail 𝔸 z a → List Γ.E
  | _, .nil => []
  | _, .cons e _ t => e.1 :: t.darts

/-- The empty raw tail traverses the empty dart list. -/
@[simp, grind =] theorem darts_nil : (RawTail.nil : RawTail 𝔸 z z).darts = [] := (rfl)

/-- Prepending `(e, s)` to a raw tail prepends `e.1` to its dart list. -/
@[simp, grind =] theorem darts_cons {a b : Γ.V} (e : a ⟶ b) (s : 𝔸.vertexGroup b)
    (t : RawTail 𝔸 z b) : (RawTail.cons e s t).darts = e.1 :: t.darts := (rfl)

/-- Number of darts in a `RawTail`. -/
def dartLength : ∀ {a : Γ.V}, RawTail 𝔸 z a → ℕ
  | _, .nil => 0
  | _, .cons _ _ t => t.dartLength + 1

/-- The empty raw tail has dart length `0`. -/
@[simp, grind =] theorem dartLength_nil : (RawTail.nil : RawTail 𝔸 z z).dartLength = 0 := (rfl)

/-- Prepending `(e, s)` to a raw tail increases its dart length by `1`. -/
@[simp, grind =] theorem dartLength_cons {a b : Γ.V} (e : a ⟶ b) (s : 𝔸.vertexGroup b)
    (t : RawTail 𝔸 z b) : (RawTail.cons e s t).dartLength = t.dartLength + 1 := (rfl)

/-- The length of a raw tail's dart list `t.darts` equals `t.dartLength`. -/
@[simp] theorem darts_length_eq_dartLength {a : Γ.V} (t : RawTail 𝔸 z a) :
    t.darts.length = t.dartLength := by induction t with | nil => rfl | cons _ _ _ ih => simp [ih]

/-- The `𝔸`-path read off a `RawTail`. -/
def toPath : ∀ {a : Γ.V}, RawTail 𝔸 z a → 𝔸.Path ⟨a⟩ ⟨z⟩
  | _, .nil => .nil
  | _, .cons e s t => ((Path.ofDart e).comp (Path.ofVertex s)).comp t.toPath

/-- The `𝔸`-path of the empty raw tail is `Quiver.Path.nil`. -/
@[simp, grind =] theorem toPath_nil : (RawTail.nil : RawTail 𝔸 z z).toPath = .nil := (rfl)

/-- The `𝔸`-path of `RawTail.cons e s t` prepends `e` and `s` to `t.toPath`. -/
@[simp, grind =] theorem toPath_cons {a b : Γ.V} (e : a ⟶ b) (s : 𝔸.vertexGroup b)
    (t : RawTail 𝔸 z b) :
    (RawTail.cons e s t).toPath = ((Path.ofDart e).comp (Path.ofVertex s)).comp t.toPath := (rfl)
end RawTail

/-- A normalized tail of dart-transversal pairs from `a` to `z` with respect to `hS`. -/
abbrev NormalTail {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
    {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))} (hS : 𝔸.IsRightTransversal S)
    (z a : Γ.V) : Type (max u v w) := { t : RawTail 𝔸 z a // t.IsNormal hS }

/-- Higgins's normal-form word `(g₀; t)` from `a` to `z` relative to `hS`. -/
abbrev CosetNormalWord {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
    {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))} (hS : 𝔸.IsRightTransversal S)
    (z a : Γ.V) : Type (max u v w) := 𝔸.vertexGroup a × NormalTail hS z a

namespace CosetNormalWord
variable {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
  {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))} {hS : 𝔸.IsRightTransversal S} {z : Γ.V}

/-- Ordered list of darts traversed by a `CosetNormalWord`. -/
def darts {a : Γ.V} (w : CosetNormalWord hS z a) : List Γ.E := w.2.1.darts

/-- Definitional unfolding of `CosetNormalWord.darts` as the dart list of its normalized tail. -/
theorem darts_def {a : Γ.V} (w : CosetNormalWord hS z a) : w.darts = w.2.1.darts := (rfl)

/-- The dart list of a normalized word `(g, t)` is `t.1.darts`. -/
@[simp, grind =] theorem darts_mk {a : Γ.V} (g : 𝔸.vertexGroup a) (t : NormalTail hS z a) :
    CosetNormalWord.darts (g, t) = t.1.darts := (rfl)

/-- Number of darts in a `CosetNormalWord`. -/
def dartLength {a : Γ.V} (w : CosetNormalWord hS z a) : ℕ := w.2.1.dartLength

/-- Definitional unfolding of `CosetNormalWord.dartLength` as the dart length of its tail. -/
theorem dartLength_def {a : Γ.V} (w : CosetNormalWord hS z a) :
    w.dartLength = w.2.1.dartLength := (rfl)

/-- The dart length of a normalized word `(g, t)` is `t.1.dartLength`. -/
@[simp, grind =] theorem dartLength_mk {a : Γ.V} (g : 𝔸.vertexGroup a) (t : NormalTail hS z a) :
    CosetNormalWord.dartLength (g, t) = t.1.dartLength := (rfl)

/-- The length of a normalized word's dart list `w.darts` equals `w.dartLength`. -/
@[simp] theorem darts_length_eq_dartLength {a : Γ.V} (w : CosetNormalWord hS z a) :
    w.darts.length = w.dartLength := w.2.1.darts_length_eq_dartLength

/-- The `𝔸`-path represented by a `CosetNormalWord`. -/
def toPath {a : Γ.V} (w : CosetNormalWord hS z a) : 𝔸.Path ⟨a⟩ ⟨z⟩ :=
  (Path.ofVertex w.1).comp w.2.1.toPath

/-- Definitional unfolding of `CosetNormalWord.toPath` from head element and tail path. -/
theorem toPath_def {a : Γ.V} (w : CosetNormalWord hS z a) :
    w.toPath = (Path.ofVertex w.1).comp w.2.1.toPath := (rfl)

/-- The `𝔸`-path of `(g, t)` concatenates `Path.ofVertex g` with `t.1.toPath`. -/
@[simp, grind =] theorem toPath_mk {a : Γ.V} (g : 𝔸.vertexGroup a) (t : NormalTail hS z a) :
    CosetNormalWord.toPath (g, t) = (Path.ofVertex g).comp t.1.toPath := (rfl)
end CosetNormalWord

namespace IsRightTransversal
variable {𝔸 : GraphOfGroups.{u, v, w, x} Γ} {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))}
/-- Van der Waerden left action of a vertex-group element `h : A_a` on `CosetNormalWord hS z a`. -/
def actVertex (hS : 𝔸.IsRightTransversal S) {z a : Γ.V} (h : 𝔸.vertexGroup a)
    (w : CosetNormalWord hS z a) : CosetNormalWord hS z a := (h * w.1, w.2)

/-- Definitional unfolding of `hS.actVertex h w` by left-multiplying the head element. -/
theorem actVertex_def (hS : 𝔸.IsRightTransversal S) {z a : Γ.V} (h : 𝔸.vertexGroup a)
    (w : CosetNormalWord hS z a) : hS.actVertex h w = (h * w.1, w.2) := (rfl)

/-- Left vertex action `hS.actVertex h` sends `(g, t)` to `(h * g, t)`. -/
@[simp, grind =] theorem actVertex_mk (hS : 𝔸.IsRightTransversal S) {z a : Γ.V}
    (h g : 𝔸.vertexGroup a) (t : NormalTail hS z a) : hS.actVertex h (g, t) = (h * g, t) := (rfl)

/-- Van der Waerden left action of a quiver arrow `e : a ⟶ b` on `CosetNormalWord hS z b`. -/
noncomputable def actDart (hS : 𝔸.IsRightTransversal S) {z a b : Γ.V} (e : a ⟶ b)
    (w : CosetNormalWord hS z b) : CosetNormalWord hS z a := by
  classical
  rcases w with ⟨g, ⟨t, ht⟩⟩
  cases t with
  | nil => exact (𝔸.αHom e (hS.cosetCoord e g),
      ⟨.cons e (hS.cosetRep e g) .nil, RawTail.isNormal_cons_nil hS e _ (hS.cosetRep_cosetRep e g)⟩)
  | @cons _ c e' s' t' =>
    exact if h : e'.1 = Γ.rev e.1 ∧ hS.cosetRep e g = 1 then
      have hc : c = a := by rw [← e'.2.2, h.1, Γ.tgt_rev, e.2.1]
      (𝔸.αHom e (hS.cosetCoord e g) * MulEquiv.cast (M := 𝔸.vertexGroup) hc s',
        ⟨hc ▸ t', by subst hc; exact ht.2.2⟩)
    else (𝔸.αHom e (hS.cosetCoord e g), ⟨.cons e (hS.cosetRep e g) (.cons e' s' t'),
      RawTail.isNormal_cons_cons_of_not hS e g e' s' t' ht h⟩)

/-- Left dart action on an empty-tail normal word factors `g` via `cosetCoord` and
`cosetRep`. -/
@[simp] theorem actDart_nil (hS : 𝔸.IsRightTransversal S) {z a : Γ.V} (e : a ⟶ z)
    (g : 𝔸.vertexGroup z) (ht : (RawTail.nil : RawTail 𝔸 z z).IsNormal hS) :
    hS.actDart e (g, ⟨.nil, ht⟩) = (𝔸.αHom e (hS.cosetCoord e g),
      ⟨.cons e (hS.cosetRep e g) .nil,
        RawTail.isNormal_cons_nil hS e _ (hS.cosetRep_cosetRep e g)⟩) := (rfl)

/-- Pinch branch of `hS.actDart` when `e'` reverses `e` and `hS.cosetRep e g = 1`. -/
theorem actDart_cons_pos (hS : 𝔸.IsRightTransversal S) {z a b : Γ.V} (e : a ⟶ b)
    (g : 𝔸.vertexGroup b) (e' : b ⟶ a) (s' : 𝔸.vertexGroup a) (t' : RawTail 𝔸 z a)
    (ht : (RawTail.cons e' s' t').IsNormal hS) (h : e'.1 = Γ.rev e.1 ∧ hS.cosetRep e g = 1) :
    hS.actDart e (g, ⟨.cons e' s' t', ht⟩) =
      (𝔸.αHom e (hS.cosetCoord e g) * s', ⟨t', ht.2.2⟩) := by
  dsimp [actDart]; exact dite_eq_left_of_eq_true (eq_true h)

/-- Prepend branch of `hS.actDart` when no pinch occurs at the head of the tail. -/
theorem actDart_cons_neg (hS : 𝔸.IsRightTransversal S) {z a b c : Γ.V} (e : a ⟶ b)
    (g : 𝔸.vertexGroup b) (e' : b ⟶ c) (s' : 𝔸.vertexGroup c) (t' : RawTail 𝔸 z c)
    (ht : (RawTail.cons e' s' t').IsNormal hS) (h : ¬(e'.1 = Γ.rev e.1 ∧ hS.cosetRep e g = 1)) :
    hS.actDart e (g, ⟨.cons e' s' t', ht⟩) =
      (𝔸.αHom e (hS.cosetCoord e g), ⟨.cons e (hS.cosetRep e g) (.cons e' s' t'),
        RawTail.isNormal_cons_cons_of_not hS e g e' s' t' ht h⟩) := by
  dsimp [actDart]; exact dite_eq_right_of_eq_false (eq_false h)

/-- The identity vertex element acts trivially on normalized words. -/
@[simp] theorem actVertex_one (hS : 𝔸.IsRightTransversal S) {z a : Γ.V}
    (w : CosetNormalWord hS z a) : hS.actVertex 1 w = w := by cases w; simp

/-- Vertex-group action on normalized words is associative. -/
@[simp] theorem actVertex_mul (hS : 𝔸.IsRightTransversal S) {z a : Γ.V} (g h : 𝔸.vertexGroup a)
    (w : CosetNormalWord hS z a) : hS.actVertex g (hS.actVertex h w) = hS.actVertex (g * h) w := by
  cases w; simp [mul_assoc]

/-- The dart action intertwines `𝔸.ωHom e c` with `𝔸.αHom e c`. -/
@[simp] theorem actDart_actVertex_ωHom (hS : 𝔸.IsRightTransversal S) {z a b : Γ.V} (e : a ⟶ b)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e.1)) (w : CosetNormalWord hS z b) :
    hS.actDart e (hS.actVertex (𝔸.ωHom e c) w) =
      hS.actVertex (𝔸.αHom e c) (hS.actDart e w) := by
  classical
  rcases w with ⟨g, ⟨t, ht⟩⟩
  cases t with
  | nil => ext <;> simp [map_mul]
  | @cons _ _ e' s' t' =>
    dsimp [actDart, actVertex]; simp only [hS.cosetRep_ωHom_mul, hS.cosetCoord_ωHom_mul]
    split_ifs with h
    · ext; · simp [map_mul, mul_assoc]
      rfl
    · ext; · simp [map_mul]
      rfl

private theorem cancel_reverse_coord (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (e : a ⟶ b)
    (g : 𝔸.vertexGroup a) :
    𝔸.αHom e (hS.cosetCoord e (𝔸.αHom (Quiver.reverse e) (hS.cosetCoord (Quiver.reverse e) g))) *
      hS.cosetRep (Quiver.reverse e) g = g := by
  set c := hS.cosetCoord (Quiver.reverse e) g
  let c' := MulEquiv.cast (M := 𝔸.edgeGroup)
    ((congrArg Γ.toGeomEdge (Γ.reverse_val e)).trans (Γ.toGeomEdge_rev e.1)) c
  have hc' : hS.cosetCoord e (𝔸.αHom (Quiver.reverse e) c) = c' := by
    rw [show 𝔸.αHom (Quiver.reverse e) c = 𝔸.ωHom e c' * 1 by simp [c'],
      hS.cosetCoord_ωHom_mul, hS.cosetCoord_one, mul_one]
  have hα' : 𝔸.αHom e c' = 𝔸.ωHom (Quiver.reverse e) c := by simp [c']
  rw [hc', hα']; exact hS.ωHom_cosetCoord_mul_cosetRep (Quiver.reverse e) g

/-- Applying `hS.actDart e` after `hS.actDart (Quiver.reverse e)` is the identity. -/
@[simp] theorem actDart_reverse (hS : 𝔸.IsRightTransversal S) {z a b : Γ.V} (e : a ⟶ b)
    (w : CosetNormalWord hS z a) : hS.actDart e (hS.actDart (Quiver.reverse e) w) = w := by
  classical
  rcases w with ⟨g, ⟨t, ht⟩⟩
  have hcond : (Quiver.reverse e).1 = Γ.rev e.1 ∧
      hS.cosetRep e (𝔸.αHom (Quiver.reverse e) (hS.cosetCoord (Quiver.reverse e) g)) = 1 :=
    ⟨Γ.reverse_val e, (hS.cosetRep_eq_one_iff e _).mpr (by rw [αHom_reverse]; exact ⟨_, rfl⟩)⟩
  cases t with
  | nil =>
    rw [actDart_nil, hS.actDart_cons_pos e _ (Quiver.reverse e) _ .nil _ hcond]
    exact Prod.ext (hS.cancel_reverse_coord e g) rfl
  | @cons _ c e' s' t' =>
    by_cases h : e'.1 = Γ.rev (Quiver.reverse e).1 ∧ hS.cosetRep (Quiver.reverse e) g = 1
    · have hc : b = c := by have h₂ := e'.2.2; rwa [h.1, Γ.reverse_val, Γ.rev_rev, e.2.2] at h₂
      subst hc; obtain rfl : e = e' := Subtype.ext (by simpa using h.1.symm)
      rw [hS.actDart_cons_pos (Quiver.reverse e) g e s' t' ht h]
      have hg_eq : g = 𝔸.ωHom (Quiver.reverse e) (hS.cosetCoord (Quiver.reverse e) g) := by
        simpa [h.2] using (hS.ωHom_cosetCoord_mul_cosetRep (Quiver.reverse e) g).symm
      let c₁ : 𝔸.edgeGroup (Γ.toGeomEdge e.1) := MulEquiv.cast (M := 𝔸.edgeGroup)
        ((congrArg Γ.toGeomEdge (Γ.reverse_val e)).trans (Γ.toGeomEdge_rev e.1))
        (hS.cosetCoord (Quiver.reverse e) g)
      have hα_eq :
          𝔸.αHom (Quiver.reverse e) (hS.cosetCoord (Quiver.reverse e) g) = 𝔸.ωHom e c₁ := by
        simp [c₁]
      have hrep : hS.cosetRep e (𝔸.αHom (Quiver.reverse e) (hS.cosetCoord (Quiver.reverse e) g) *
          s') = s' := by rw [hα_eq, hS.cosetRep_ωHom_mul, ht.1]
      have hcrd : hS.cosetCoord e (𝔸.αHom (Quiver.reverse e) (hS.cosetCoord (Quiver.reverse e) g) *
          s') = c₁ := by rw [hα_eq, hS.cosetCoord_ωHom_mul, ← ht.1, hS.cosetCoord_cosetRep, mul_one]
      have hαc₁ : 𝔸.αHom e c₁ = g := by rw [hg_eq]; simp [c₁]
      cases t' with
      | nil =>
        rw [actDart_nil]
        exact Prod.ext (by dsimp; rw [hcrd, hαc₁]) (Subtype.ext (by dsimp; rw [hrep]))
      | @cons _ _ e'' s'' t'' =>
        have hnot : ¬(e''.1 = Γ.rev e.1 ∧ hS.cosetRep e
            (𝔸.αHom (Quiver.reverse e) (hS.cosetCoord (Quiver.reverse e) g) * s') = 1) := by
          rw [hrep]; exact ht.2.1 e'' s'' t'' rfl
        rw [hS.actDart_cons_neg e _ e'' s'' t'' ht.2.2 hnot]
        exact Prod.ext (by dsimp; rw [hcrd, hαc₁]) (Subtype.ext (by dsimp; rw [hrep]))
    · rw [hS.actDart_cons_neg (Quiver.reverse e) g e' s' t' ht h,
        hS.actDart_cons_pos e _ (Quiver.reverse e) _ (.cons e' s' t') _ hcond]
      exact Prod.ext (hS.cancel_reverse_coord e g) rfl

/-- Van der Waerden action of a single `𝔸`-letter on a normal word. -/
noncomputable def actLetter (hS : 𝔸.IsRightTransversal S) {z : Γ.V} :
    ∀ {x y : 𝔸.LetterVertex}, 𝔸.Letter x y → CosetNormalWord hS z y.as → CosetNormalWord hS z x.as
  | _, _, .vertex g, w => hS.actVertex g w
  | _, _, .dart e, w => hS.actDart e w

/-- Letter action of `Letter.vertex g` agrees with `hS.actVertex g`. -/
@[simp] theorem actLetter_vertex (hS : 𝔸.IsRightTransversal S) {z a : Γ.V} (g : 𝔸.vertexGroup a)
    (w : CosetNormalWord hS z a) : hS.actLetter (Letter.vertex g) w = hS.actVertex g w := (rfl)

/-- Letter action of `Letter.dart e` agrees with `hS.actDart e`. -/
@[simp] theorem actLetter_dart (hS : 𝔸.IsRightTransversal S) {z a b : Γ.V} (e : a ⟶ b)
    (w : CosetNormalWord hS z b) : hS.actLetter (Letter.dart e) w = hS.actDart e w := (rfl)

/-- Right-to-left van der Waerden evaluation of an `𝔸`-path on a normal word. -/
noncomputable def evalPath (hS : 𝔸.IsRightTransversal S) {z : Γ.V} {x : 𝔸.LetterVertex} :
    ∀ {y : 𝔸.LetterVertex}, 𝔸.Path x y → CosetNormalWord hS z y.as → CosetNormalWord hS z x.as
  | _, .nil, w => w
  | _, .cons p l, w => evalPath hS p (hS.actLetter l w)

/-- Evaluating the empty `𝔸`-path acts trivially on a normalized word. -/
@[simp, grind =] theorem evalPath_nil (hS : 𝔸.IsRightTransversal S) {z : Γ.V} {x : 𝔸.LetterVertex}
    (w : CosetNormalWord hS z x.as) : hS.evalPath (.nil : 𝔸.Path x x) w = w := (rfl)

/-- Evaluating `p.cons l` applies `hS.actLetter l` and then evaluates `p`. -/
@[simp] theorem evalPath_cons (hS : 𝔸.IsRightTransversal S) {z : Γ.V} {x y u : 𝔸.LetterVertex}
    (p : 𝔸.Path x y) (l : 𝔸.Letter y u) (w : CosetNormalWord hS z u.as) :
    hS.evalPath (p.cons l) w = hS.evalPath p (hS.actLetter l w) := (rfl)

/-- Evaluating `p.cons (.vertex g)` applies `hS.actVertex g` and then evaluates `p`. -/
@[grind =] theorem evalPath_cons_vertex (hS : 𝔸.IsRightTransversal S) {z : Γ.V}
    {x : 𝔸.LetterVertex} {a : Γ.V} (p : 𝔸.Path x ⟨a⟩) (g : 𝔸.vertexGroup a)
    (w : CosetNormalWord hS z a) :
    hS.evalPath (p.cons (.vertex g)) w = hS.evalPath p (hS.actVertex g w) := (rfl)

/-- Evaluating `p.cons (.dart e)` applies `hS.actDart e` and then evaluates `p`. -/
@[grind =] theorem evalPath_cons_dart (hS : 𝔸.IsRightTransversal S) {z : Γ.V}
    {x : 𝔸.LetterVertex} {a b : Γ.V} (p : 𝔸.Path x ⟨a⟩) (e : a ⟶ b) (w : CosetNormalWord hS z b) :
    hS.evalPath (p.cons (.dart e)) w = hS.evalPath p (hS.actDart e w) := (rfl)

/-- Path evaluation on normalized words is associative under path concatenation. -/
@[simp] theorem evalPath_comp (hS : 𝔸.IsRightTransversal S) {z : Γ.V} {x y u : 𝔸.LetterVertex}
    (p : 𝔸.Path x y) (q : 𝔸.Path y u) (w : CosetNormalWord hS z u.as) :
    hS.evalPath (p.comp q) w = hS.evalPath p (hS.evalPath q w) := by
  induction q with | nil => rfl | cons q l ih => rw [Quiver.Path.comp_cons, evalPath_cons,
    evalPath_cons, ih]

/-- Evaluating `Path.ofVertex g` agrees with `hS.actVertex g`. -/
@[simp] theorem evalPath_ofVertex (hS : 𝔸.IsRightTransversal S) {z a : Γ.V} (g : 𝔸.vertexGroup a)
    (w : CosetNormalWord hS z a) : hS.evalPath (Path.ofVertex g) w = hS.actVertex g w := by
  rw [ofVertex_eq_nil_cons, evalPath_cons_vertex, evalPath_nil]

/-- Evaluating `Path.ofDart e` agrees with `hS.actDart e`. -/
@[simp] theorem evalPath_ofDart (hS : 𝔸.IsRightTransversal S) {z a b : Γ.V} (e : a ⟶ b)
    (w : CosetNormalWord hS z b) : hS.evalPath (Path.ofDart e) w = hS.actDart e w := by
  rw [ofDart_eq_nil_cons, evalPath_cons_dart, evalPath_nil]

/-- Higgins's normal-form representative of an `𝔸`-path `p : 𝔸.Path ⟨a⟩ ⟨b⟩` relative to `hS`. -/
noncomputable def toNormalWord (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) :
    CosetNormalWord hS b a := hS.evalPath p (1, ⟨.nil, RawTail.isNormal_nil hS⟩)

/-- Definitional unfolding of `hS.toNormalWord p` via `hS.evalPath` on the trivial word. -/
theorem toNormalWord_def (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) :
    hS.toNormalWord p = hS.evalPath p (1, ⟨.nil, RawTail.isNormal_nil hS⟩) := (rfl)

/-- The normal form of the empty path is `(1, nil)`. -/
@[simp] theorem toNormalWord_nil (hS : 𝔸.IsRightTransversal S) {a : Γ.V} :
    hS.toNormalWord (.nil : 𝔸.Path ⟨a⟩ ⟨a⟩) = (1, ⟨.nil, RawTail.isNormal_nil hS⟩) := (rfl)

/-- The normal form of `Path.ofVertex g` is `(g, nil)`. -/
@[simp] theorem toNormalWord_ofVertex (hS : 𝔸.IsRightTransversal S) {a : Γ.V}
    (g : 𝔸.vertexGroup a) :
    hS.toNormalWord (Path.ofVertex g) = (g, ⟨.nil, RawTail.isNormal_nil hS⟩) := by
  simp [toNormalWord]

/-- Left-concatenating with `Path.ofVertex g` applies `hS.actVertex g` to the normal form. -/
@[simp] theorem toNormalWord_comp_ofVertex (hS : 𝔸.IsRightTransversal S) {a c : Γ.V}
    (g : 𝔸.vertexGroup a) (q : 𝔸.Path ⟨a⟩ ⟨c⟩) :
    hS.toNormalWord ((Path.ofVertex g).comp q) = hS.actVertex g (hS.toNormalWord q) := by
  rw [toNormalWord_def, toNormalWord_def, evalPath_comp, evalPath_ofVertex]

/-- Left-concatenating with `Path.ofDart e` applies `hS.actDart e` to the normal form. -/
@[simp] theorem toNormalWord_comp_ofDart (hS : 𝔸.IsRightTransversal S) {a b c : Γ.V}
    (e : a ⟶ b) (q : 𝔸.Path ⟨b⟩ ⟨c⟩) :
    hS.toNormalWord ((Path.ofDart e).comp q) = hS.actDart e (hS.toNormalWord q) := by
  rw [toNormalWord_def, toNormalWord_def, evalPath_comp, evalPath_ofDart]

private theorem ofDart_comp_ofVertex_homotopic (hS : 𝔸.IsRightTransversal S) {a b : Γ.V}
    (e : a ⟶ b) (g : 𝔸.vertexGroup b) :
    Path.Homotopic ((Path.ofDart (𝔸 := 𝔸) e).comp (Path.ofVertex g))
      (((Path.ofVertex (𝔸.αHom e (hS.cosetCoord e g))).comp (Path.ofDart e)).comp
        (Path.ofVertex (hS.cosetRep e g))) := by
  conv_lhs => rw [← hS.ωHom_cosetCoord_mul_cosetRep e g]
  refine ((ofVertex_comp_ofVertex_homotopic _ _).symm.comp_left (Path.ofDart e)).trans ?_
  rw [← Quiver.Path.comp_assoc]
  refine (?_ : Path.Homotopic ((Path.ofDart e).comp (Path.ofVertex (𝔸.ωHom e (hS.cosetCoord e g))))
    ((Path.ofVertex (𝔸.αHom e (hS.cosetCoord e g))).comp (Path.ofDart e))).comp_right _
  rw [Path.comp_ofVertex, Path.comp_ofDart, ofDart_eq_nil_cons, ofVertex_eq_nil_cons]
  exact Path.Homotopic.dart_omegaHom e (hS.cosetCoord e g) .nil

private theorem toPath_actDart_homotopic (hS : 𝔸.IsRightTransversal S) {z a b : Γ.V} (e : a ⟶ b)
    (w : CosetNormalWord hS z b) :
    (hS.actDart e w).toPath.Homotopic ((Path.ofDart e).comp w.toPath) := by
  classical
  rcases w with ⟨g, ⟨t, ht⟩⟩
  cases t with
  | nil =>
    rw [actDart_nil, CosetNormalWord.toPath_mk, CosetNormalWord.toPath_mk, RawTail.toPath_cons,
      RawTail.toPath_nil, Quiver.Path.comp_nil, Quiver.Path.comp_nil, ← Quiver.Path.comp_assoc]
    exact (hS.ofDart_comp_ofVertex_homotopic e g).symm
  | @cons _ c e' s' t' =>
    by_cases h : e'.1 = Γ.rev e.1 ∧ hS.cosetRep e g = 1
    · have hc : a = c := by rw [← e'.2.2, h.1, Γ.tgt_rev, e.2.1]
      subst hc; obtain rfl : e' = Quiver.reverse e := Subtype.ext (h.1.trans (Γ.reverse_val e).symm)
      rw [hS.actDart_cons_pos e g (Quiver.reverse e) s' t' ht h, CosetNormalWord.toPath_mk,
        CosetNormalWord.toPath_mk, RawTail.toPath_cons]
      conv_rhs => rw [show g = 𝔸.ωHom e (hS.cosetCoord e g) by
        simpa [h.2] using (hS.ωHom_cosetCoord_mul_cosetRep e g).symm]
      have h₁ : Path.Homotopic ((Path.ofDart e).comp
          ((Path.ofVertex (𝔸.ωHom e (hS.cosetCoord e g))).comp (Path.ofDart (Quiver.reverse e))))
          (Path.ofVertex (𝔸.αHom e (hS.cosetCoord e g))) := by
        rw [← Quiver.Path.comp_assoc, Path.comp_ofVertex, Path.comp_ofDart, ofDart_eq_nil_cons,
          ofVertex_eq_nil_cons]
        exact ((Path.Homotopic.dart_omegaHom e (hS.cosetCoord e g) .nil).cons
          (.dart (Quiver.reverse e))).trans (Path.Homotopic.dart_reverse _ e)
      have h₂ := (h₁.comp_right (Path.ofVertex s')).trans
        (ofVertex_comp_ofVertex_homotopic (𝔸.αHom e (hS.cosetCoord e g)) s')
      exact (by simpa only [Quiver.Path.comp_assoc] using h₂.comp_right t'.toPath :
        Path.Homotopic _ _).symm
    · rw [hS.actDart_cons_neg e g e' s' t' ht h, CosetNormalWord.toPath_mk,
        CosetNormalWord.toPath_mk, RawTail.toPath_cons, RawTail.toPath_cons,
        ← Quiver.Path.comp_assoc (Path.ofVertex _), ← Quiver.Path.comp_assoc (Path.ofVertex _),
        ← Quiver.Path.comp_assoc (Path.ofDart e)]
      exact ((hS.ofDart_comp_ofVertex_homotopic e g).symm).comp_right _

/-- Evaluating a path `p` on a normal word `w` represents the concatenation `p.comp w.toPath`. -/
theorem toPath_evalPath_homotopic (hS : 𝔸.IsRightTransversal S) {z a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩)
    (w : CosetNormalWord hS z b) : (hS.evalPath p w).toPath.Homotopic (p.comp w.toPath) := by
  have aux : ∀ {y : 𝔸.LetterVertex} (p : 𝔸.Path ⟨a⟩ y) (w : CosetNormalWord hS z y.as),
      (hS.evalPath p w).toPath.Homotopic ((show 𝔸.Path ⟨a⟩ ⟨y.as⟩ from p).comp w.toPath) := by
    intro y p; induction p with
    | nil => intro w; rw [evalPath_nil, Quiver.Path.nil_comp]; exact .refl _
    | cons p l ih =>
      intro w; rcases l with g | e
      · rw [evalPath_cons_vertex]; refine (ih (hS.actVertex g w)).trans ?_
        rcases w with ⟨g', t⟩
        rw [actVertex_mk, CosetNormalWord.toPath_mk, CosetNormalWord.toPath_mk,
          ← Path.comp_ofVertex (p : 𝔸.Path ⟨a⟩ ⟨_⟩) g, Quiver.Path.comp_assoc]
        exact (((ofVertex_comp_ofVertex_homotopic g g').symm.comp_right t.1.toPath).trans
          (by rw [Quiver.Path.comp_assoc]; exact .refl _)).comp_left _
      · rw [evalPath_cons_dart]; refine (ih (hS.actDart e w)).trans ?_
        rw [← Path.comp_ofDart (p : 𝔸.Path ⟨a⟩ ⟨_⟩) e, Quiver.Path.comp_assoc]
        exact (hS.toPath_actDart_homotopic e w).comp_left _
  exact aux p w

/-- For every `𝔸`-path `p`, `(hS.toNormalWord p).toPath` is homotopic to `p`. -/
theorem toPath_toNormalWord_homotopic (hS : 𝔸.IsRightTransversal S) {a b : Γ.V}
    (p : 𝔸.Path ⟨a⟩ ⟨b⟩) : (hS.toNormalWord p).toPath.Homotopic p :=
  (hS.toPath_evalPath_homotopic p (1, ⟨.nil, RawTail.isNormal_nil hS⟩)).trans
    (by simpa only [CosetNormalWord.toPath_mk, RawTail.toPath_nil, Quiver.Path.comp_nil,
      Path.comp_ofVertex] using Path.Homotopic.one p)

private theorem actDart_normalCons (hS : 𝔸.IsRightTransversal S) {z a b : Γ.V} (e : a ⟶ b)
    (s : 𝔸.vertexGroup b) (t : RawTail 𝔸 z b) (hn : (RawTail.cons e s t).IsNormal hS) :
    hS.actDart e (s, ⟨t, hn.2.2⟩) = (1, ⟨.cons e s t, hn⟩) := by
  have hs_coord : hS.cosetCoord e s = 1 := by rw [← hn.1]; exact hS.cosetCoord_cosetRep e s
  cases t with
  | nil => rw [actDart_nil]; ext <;> simp [hs_coord, hn.1]
  | @cons _ _ e' s' t' =>
    have hnot : ¬(e'.1 = Γ.rev e.1 ∧ hS.cosetRep e s = 1) := by rw [hn.1]; exact hn.2.1 e' s' t' rfl
    rw [hS.actDart_cons_neg e s e' s' t' hn.2.2 hnot]; ext <;> simp [hs_coord, hn.1]

/-- Evaluating the path of a normal word yields the normal word itself. -/
@[simp] theorem toNormalWord_toPath (hS : 𝔸.IsRightTransversal S) {z a : Γ.V}
    (w : CosetNormalWord hS z a) : hS.toNormalWord w.toPath = w := by
  rcases w with ⟨g, ⟨t, ht⟩⟩; rw [CosetNormalWord.toPath_mk, toNormalWord_comp_ofVertex]
  suffices ∀ {a : Γ.V} (t : RawTail 𝔸 z a) (ht : t.IsNormal hS),
      hS.toNormalWord t.toPath = (1, ⟨t, ht⟩) by rw [this t ht]; ext <;> simp
  intro a t ht; induction t with
  | nil => rfl
  | cons e s t ih => rw [RawTail.toPath_cons, Quiver.Path.comp_assoc, toNormalWord_comp_ofDart,
      toNormalWord_comp_ofVertex, ih ht.2.2, actVertex_mk, mul_one, hS.actDart_normalCons e s t ht]
end IsRightTransversal

/-- Homotopic `𝔸`-paths induce the same van der Waerden action on `CosetNormalWord hS`. -/
theorem Path.Homotopic.evalPath_eq {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
    {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))} (hS : 𝔸.IsRightTransversal S)
    {z : Γ.V} {x y : 𝔸.LetterVertex} {p q : 𝔸.Path x y}
    (h : p.Homotopic q) (w : CosetNormalWord hS z y.as) : hS.evalPath p w = hS.evalPath q w := by
  induction h with
  | refl => rfl
  | symm _ ih => exact (ih w).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ w).trans (ih₂ w)
  | cons _ l ih => rw [hS.evalPath_cons, hS.evalPath_cons]; exact ih _
  | mul _ _ _ | one _ | dart_reverse _ _ => simp
  | dart_ω d c p =>
    simp only [hS.evalPath_cons_vertex, hS.evalPath_cons_dart]
    let c' := MulEquiv.cast (M := 𝔸.edgeGroup) (congrArg Γ.toGeomEdge (Γ.dart_val d)).symm c
    rw [show 𝔸.ω d c = 𝔸.ωHom (Γ.dart d) c' by simp [c'],
      show 𝔸.α d c = 𝔸.αHom (Γ.dart d) c' by simp [c'], hS.actDart_actVertex_ωHom]

/-- Homotopic `𝔸`-paths have equal `hS.toNormalWord`. -/
theorem Path.Homotopic.toNormalWord_eq {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
    {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))} (hS : 𝔸.IsRightTransversal S)
    {a b : Γ.V} {p q : 𝔸.Path ⟨a⟩ ⟨b⟩} (h : p.Homotopic q) :
    hS.toNormalWord p = hS.toNormalWord q := h.evalPath_eq hS (1, ⟨.nil, RawTail.isNormal_nil hS⟩)

/-- **Higgins's Normal Form Theorem (existence and uniqueness)**: every `𝔸`-path `p` from `a` to
`b` is homotopic to `w.toPath` for a unique `w : CosetNormalWord hS b a`
(namely `hS.toNormalWord p`). -/
theorem IsRightTransversal.existsUnique_normalWord_homotopic {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
    {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))} (hS : 𝔸.IsRightTransversal S)
    {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) : ∃! w : CosetNormalWord hS b a, p.Homotopic w.toPath :=
  ⟨hS.toNormalWord p, (hS.toPath_toNormalWord_homotopic p).symm, fun w hw ↦
    (hS.toNormalWord_toPath w).symm.trans (hw.toNormalWord_eq hS).symm⟩

/-- **Higgins's Normal Form Theorem (homotopy characterization)**: two `𝔸`-paths from `a` to `b`
are homotopic if and only if their normal words coincide. -/
theorem Path.homotopic_iff_toNormalWord_eq {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
    {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))} (hS : 𝔸.IsRightTransversal S)
    {a b : Γ.V} {p q : 𝔸.Path ⟨a⟩ ⟨b⟩} : p.Homotopic q ↔ hS.toNormalWord p = hS.toNormalWord q :=
  ⟨fun h ↦ h.toNormalWord_eq hS, fun h ↦
    (h ▸ (hS.toPath_toNormalWord_homotopic p).symm).trans (hS.toPath_toNormalWord_homotopic q)⟩

/-- Equivalence between homotopy classes of `𝔸`-paths from `a` to `b` and
`CosetNormalWord hS b a`. -/
noncomputable def IsRightTransversal.quotientPathEquivNormalWord {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
    {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))} (hS : 𝔸.IsRightTransversal S) (a b : Γ.V) :
    Quotient (Path.setoid 𝔸 ⟨a⟩ ⟨b⟩) ≃ CosetNormalWord hS b a where
  toFun := Quotient.lift hS.toNormalWord fun _ _ h ↦ h.toNormalWord_eq hS
  invFun w := Quotient.mk (Path.setoid 𝔸 ⟨a⟩ ⟨b⟩) w.toPath
  left_inv := Quotient.ind fun p ↦ Quotient.sound (hS.toPath_toNormalWord_homotopic p)
  right_inv := hS.toNormalWord_toPath

/-- Forward evaluation of `quotientPathEquivNormalWord` on a path homotopy class. -/
@[simp] theorem IsRightTransversal.quotientPathEquivNormalWord_mk
    {𝔸 : GraphOfGroups.{u, v, w, x} Γ} {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))}
    (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) :
    hS.quotientPathEquivNormalWord a b (Quotient.mk (Path.setoid 𝔸 ⟨a⟩ ⟨b⟩) p) =
      hS.toNormalWord p := (rfl)

/-- Inverse evaluation of `quotientPathEquivNormalWord` sends `w` to the class of `w.toPath`. -/
@[simp] theorem IsRightTransversal.quotientPathEquivNormalWord_symm_apply
    {𝔸 : GraphOfGroups.{u, v, w, x} Γ} {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))}
    (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (w : CosetNormalWord hS b a) :
    (hS.quotientPathEquivNormalWord a b).symm w =
      Quotient.mk (Path.setoid 𝔸 ⟨a⟩ ⟨b⟩) w.toPath := (rfl)

/-- Equivalence between morphisms `(⟨a⟩ : FundamentalGroupoid 𝔸) ⟶ ⟨b⟩` and
`CosetNormalWord hS b a`. -/
noncomputable def FundamentalGroupoid.homEquivNormalWord {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
    {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))} (hS : 𝔸.IsRightTransversal S) (a b : Γ.V) :
    ((⟨a⟩ : FundamentalGroupoid 𝔸) ⟶ ⟨b⟩) ≃ CosetNormalWord hS b a :=
  hS.quotientPathEquivNormalWord a b

/-- Forward evaluation of `FundamentalGroupoid.homEquivNormalWord` on `quotMk p`. -/
@[simp] theorem FundamentalGroupoid.homEquivNormalWord_quotMk {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
    {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))} (hS : 𝔸.IsRightTransversal S)
    {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) :
    FundamentalGroupoid.homEquivNormalWord hS a b (FundamentalGroupoid.quotMk p) =
      hS.toNormalWord p := by
  rw [FundamentalGroupoid.quotMk_def]; rfl

/-- Inverse evaluation of `FundamentalGroupoid.homEquivNormalWord` sends `w` to
`quotMk w.toPath`. -/
@[simp] theorem FundamentalGroupoid.homEquivNormalWord_symm_apply
    {𝔸 : GraphOfGroups.{u, v, w, x} Γ} {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))}
    (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} (w : CosetNormalWord hS b a) :
    (FundamentalGroupoid.homEquivNormalWord hS a b).symm w =
      FundamentalGroupoid.quotMk w.toPath :=
  (FundamentalGroupoid.quotMk_def w.toPath).symm

/-- Equivalence between `π₁(𝔸, a)` and closed normal words `CosetNormalWord hS a a`. -/
noncomputable def π₁.equivNormalWord {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
    {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))} (hS : 𝔸.IsRightTransversal S) (a : Γ.V) :
    π₁ 𝔸 a ≃ CosetNormalWord hS a a where
  toFun := π₁.lift hS.toNormalWord fun _ _ h ↦ h.toNormalWord_eq hS
  invFun w := π₁.mk w.toPath
  left_inv g := π₁.induction_on g fun p ↦ by
    rw [π₁.lift_mk]; exact π₁.mk_eq_mk_iff.mpr (hS.toPath_toNormalWord_homotopic p)
  right_inv w := by rw [π₁.lift_mk]; exact hS.toNormalWord_toPath w

/-- Forward evaluation of `π₁.equivNormalWord` on `π₁.mk p`. -/
@[simp] theorem π₁.equivNormalWord_mk {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
    {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))} (hS : 𝔸.IsRightTransversal S)
    {a : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨a⟩) :
    π₁.equivNormalWord hS a (π₁.mk p) = hS.toNormalWord p := π₁.lift_mk _ _ p

/-- Inverse evaluation of `π₁.equivNormalWord` sends `w` to `π₁.mk w.toPath`. -/
@[simp] theorem π₁.equivNormalWord_symm_apply {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
    {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))} (hS : 𝔸.IsRightTransversal S)
    {a : Γ.V} (w : CosetNormalWord hS a a) :
    (π₁.equivNormalWord hS a).symm w = π₁.mk w.toPath := (rfl)

/-- Two single-vertex `𝔸`-paths are homotopic if and only if their vertex-group elements are
equal. -/
@[simp, grind =] theorem Path.ofVertex_homotopic_iff {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
    {a : Γ.V} {g h : 𝔸.vertexGroup a} :
    (Path.ofVertex (𝔸 := 𝔸) g).Homotopic (Path.ofVertex h) ↔ g = h := by
  let hS := 𝔸.isRightTransversal_defaultRightTransversal
  rw [Path.homotopic_iff_toNormalWord_eq hS, hS.toNormalWord_ofVertex, hS.toNormalWord_ofVertex,
    Prod.mk.injEq, and_iff_left rfl]
end NormalForm

section Witnesses
private def bs22DoubleHom : Multiplicative ℤ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (2 * Multiplicative.toAdd x)
  map_one' := rfl
  map_mul' x y := Multiplicative.toAdd.injective (by
    change 2 * (Multiplicative.toAdd x + Multiplicative.toAdd y) =
      2 * Multiplicative.toAdd x + 2 * Multiplicative.toAdd y; omega)

private theorem bs22DoubleHom_injective : Function.Injective bs22DoubleHom := fun x y h ↦
  Multiplicative.toAdd.injective (by
    have h' : 2 * Multiplicative.toAdd x = 2 * Multiplicative.toAdd y :=
      congrArg Multiplicative.toAdd h; omega)

private abbrev bs22 : GraphOfGroups.{0, 0, 0, 0} (SerreGraph.rose Unit) :=
  loop bs22DoubleHom bs22DoubleHom bs22DoubleHom_injective bs22DoubleHom_injective

private theorem bs22_nontrivial : Nontrivial (bs22.vertexGroup ()) :=
  ⟨Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd (1 : ℤ),
    fun h ↦ by have : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h; omega⟩

/-- Positive witness for `IsRightTransversal` on `BS(2, 2)` over `Multiplicative ℤ`. -/
theorem exists_nontrivial_isRightTransversal :
    ∃ (𝔸 : GraphOfGroups.{0, 0, 0, 0} (SerreGraph.rose Unit)) (v : (SerreGraph.rose Unit).V)
      (_ : Nontrivial (𝔸.vertexGroup v))
      (S : ∀ e : (SerreGraph.rose Unit).E, Set (𝔸.vertexGroup ((SerreGraph.rose Unit).tgt e))),
      𝔸.IsRightTransversal S ∧ ∃ e, (S e).Nontrivial := by
  let S : ∀ e : (SerreGraph.rose Unit).E, Set (bs22.vertexGroup ((SerreGraph.rose Unit).tgt e)) :=
    fun _ ↦ {Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd (1 : ℤ)}
  have hS : bs22.IsRightTransversal S := by
    rintro ⟨⟨⟩, b⟩; have hω : bs22.ω ((), b) = bs22DoubleHom := by cases b <;> rfl
    refine ⟨⟨?_, ?_⟩, Or.inl rfl⟩
    · rintro ⟨⟨_, c₁, rfl⟩, ⟨s₁, hs₁⟩⟩ ⟨⟨_, c₂, rfl⟩, ⟨s₂, hs₂⟩⟩ hmul
      dsimp at hmul; rw [hω] at hmul
      have hadd : 2 * @Multiplicative.toAdd ℤ c₁ + @Multiplicative.toAdd ℤ s₁ =
          2 * @Multiplicative.toAdd ℤ c₂ + @Multiplicative.toAdd ℤ s₂ :=
        congrArg (@Multiplicative.toAdd ℤ) hmul
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · obtain rfl : c₁ = c₂ := (@Multiplicative.toAdd ℤ).injective (by
          change _ + (0 : ℤ) = _ + (0 : ℤ) at hadd; omega); rfl
      · exfalso; change _ + (0 : ℤ) = _ + (1 : ℤ) at hadd; omega
      · exfalso; change _ + (1 : ℤ) = _ + (0 : ℤ) at hadd; omega
      · obtain rfl : c₁ = c₂ := (@Multiplicative.toAdd ℤ).injective (by
          change _ + (1 : ℤ) = _ + (1 : ℤ) at hadd; omega); rfl
    · intro g; let n : ℤ := @Multiplicative.toAdd ℤ g
      let c₀ : Multiplicative ℤ := Multiplicative.ofAdd (n / 2)
      have hr : (Multiplicative.ofAdd (n % 2) : Multiplicative ℤ) ∈ S ((), b) :=
        (by omega : n % 2 = 0 ∨ n % 2 = 1).imp (congrArg Multiplicative.ofAdd)
          (congrArg Multiplicative.ofAdd)
      refine ⟨(⟨bs22.ω ((), b) c₀, c₀, rfl⟩, ⟨Multiplicative.ofAdd (n % 2), hr⟩), ?_⟩
      dsimp; rw [hω]; apply (@Multiplicative.toAdd ℤ).injective
      change 2 * (n / 2) + n % 2 = n; omega
  exact ⟨bs22, (), bs22_nontrivial, S, hS, ((), true), ⟨Multiplicative.ofAdd (0 : ℤ), Or.inl rfl,
    Multiplicative.ofAdd (1 : ℤ), Set.mem_insert_of_mem _ rfl,
    fun h ↦ by have : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h; omega⟩⟩

/-- Negative witness for `IsRightTransversal` on `BS(2, 2)` over `Multiplicative ℤ`. -/
theorem exists_nontrivial_not_isRightTransversal :
    ∃ (𝔸 : GraphOfGroups.{0, 0, 0, 0} (SerreGraph.rose Unit)) (v : (SerreGraph.rose Unit).V)
      (_ : Nontrivial (𝔸.vertexGroup v))
      (S : ∀ e : (SerreGraph.rose Unit).E, Set (𝔸.vertexGroup ((SerreGraph.rose Unit).tgt e))),
      (∀ e, (1 : 𝔸.vertexGroup ((SerreGraph.rose Unit).tgt e)) ∈ S e) ∧
        ¬ 𝔸.IsRightTransversal S := by
  let S : ∀ e : (SerreGraph.rose Unit).E, Set (bs22.vertexGroup ((SerreGraph.rose Unit).tgt e)) :=
    fun _ ↦ {Multiplicative.ofAdd (0 : ℤ)}
  refine ⟨bs22, (), bs22_nontrivial, S, fun _ ↦ rfl, fun hS ↦ ?_⟩
  obtain ⟨⟨⟨_, c, rfl⟩, ⟨_, rfl⟩⟩, hmul⟩ := (hS ((), true)).1.2 (Multiplicative.ofAdd (1 : ℤ))
  have hadd : 2 * @Multiplicative.toAdd ℤ c + 0 = 1 := congrArg (@Multiplicative.toAdd ℤ) hmul
  omega
end Witnesses

end TauCeti.GraphOfGroups
