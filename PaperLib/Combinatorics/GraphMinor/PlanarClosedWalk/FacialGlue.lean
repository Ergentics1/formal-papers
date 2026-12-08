module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.EdgeInsert

/-!
# Gluing Two Finite Maps Along Induced Facial Paths

Given two finite graphs with rotation schemes `(M₁, R₁)` and `(M₂, R₂)` and two induced facial
paths `p₁ : Fin (m + 1) → U₁` (traversed forward by `R₁.facePerm`) and `p₂ : Fin (m + 1) → U₂`
(traversed backward by `R₂.facePerm`) with `m ≥ 1`, this module constructs the glued graph
`glueGraph M₁ M₂ p₁ p₂` on `GlueV U₁ p₂ := U₁ ⊕ {u : U₂ // u ∉ Set.range p₂}` and its glued
rotation scheme `glueRot`.

The key design trick is to define the glued face permutation `glueFacePermAux` directly on the
disjoint union of kept darts `GlueExtDart₁ ⊕ GlueExtDart₂` (deleting the `m` forward path darts of
`M₁` and the `m` backward path darts of `M₂`, and splicing the two cut face cycles together) and
then set `glueRot := faceP * dartSymmPerm`. This handles arbitrary vertex degrees (including
degree-1 endpoints) uniformly without case splits.

## Main declarations

* `SimpleGraph.GlueV`, `SimpleGraph.glueInl`, `SimpleGraph.glueInr`, `SimpleGraph.glueGraph`:
  vertex type, canonical embeddings, and glued simple graph.
* `SimpleGraph.glueRot`: glued rotation scheme on `glueGraph`.
* `SimpleGraph.glueRot_rot_inl_of_notMem`, `SimpleGraph.glueRot_rot_inr_of_notMem`,
  `SimpleGraph.glueRot_rot_path_interior`: exact rotation formulas at non-path and interior path
  vertices.
* `SimpleGraph.glueRot_facePerm_inl_of_snd_notMem`,
  `SimpleGraph.glueRot_facePerm_inr_of_snd_notMem`: exact preservation of `facePerm` on all darts
  whose head lies outside the glued path.
-/

@[expose] public section

namespace SimpleGraph

section FacialGlue

variable {U₁ U₂ : Type*} {m : ℕ}

/-- Vertex type of gluing `U₁` and `U₂` along `p₁ : Fin (m + 1) → U₁` and `p₂ : Fin (m + 1) → U₂`:
keeps `U₁` intact and appends the complement of `Set.range p₂` in `U₂`. -/
abbrev GlueV (U₁ : Type*) {U₂ : Type*} {m : ℕ} (p₂ : Fin (m + 1) → U₂) :=
  U₁ ⊕ {u : U₂ // u ∉ Set.range p₂}

/-- Canonical embedding of `U₁` into `GlueV U₁ p₂`. -/
def glueInl (p₂ : Fin (m + 1) → U₂) (u : U₁) : GlueV U₁ p₂ := .inl u

/-- Canonical embedding of `U₂` into `GlueV U₁ p₂`, mapping `p₂ i ↦ .inl (p₁ i)`. -/
noncomputable def glueInr (p₁ : Fin (m + 1) → U₁) (p₂ : Fin (m + 1) → U₂) (u : U₂) :
    GlueV U₁ p₂ := by
  classical
  exact if h : ∃ i : Fin (m + 1), p₂ i = u then .inl (p₁ h.choose) else .inr ⟨u, h⟩

@[simp] lemma glueInl_injective (p₂ : Fin (m + 1) → U₂) :
    Function.Injective (glueInl (U₁ := U₁) p₂) :=
  Sum.inl_injective

lemma glueInr_path (p₁ : Fin (m + 1) → U₁) {p₂ : Fin (m + 1) → U₂}
    (hp₂_inj : Function.Injective p₂) (i : Fin (m + 1)) :
    glueInr p₁ p₂ (p₂ i) = .inl (p₁ i) := by
  classical
  have hex : ∃ j : Fin (m + 1), p₂ j = p₂ i := ⟨i, rfl⟩
  simp only [glueInr, hex, ↓reduceDIte]
  exact congrArg (fun k ↦ Sum.inl (p₁ k)) (hp₂_inj hex.choose_spec)

lemma glueInr_of_notMem (p₁ : Fin (m + 1) → U₁) (p₂ : Fin (m + 1) → U₂)
    {u : U₂} (hu : u ∉ Set.range p₂) :
    glueInr p₁ p₂ u = .inr ⟨u, hu⟩ := by
  classical
  have hnot : ¬ ∃ i : Fin (m + 1), p₂ i = u := hu
  simp only [glueInr, hnot, ↓reduceDIte]

lemma glueInr_injective {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂}
    (hp₁_inj : Function.Injective p₁) :
    Function.Injective (glueInr p₁ p₂) := by
  classical
  intro u v h
  by_cases hu : ∃ i, p₂ i = u <;> by_cases hv : ∃ j, p₂ j = v
  · simp only [glueInr, hu, hv, ↓reduceDIte] at h
    have hi := hp₁_inj (Sum.inl.inj h)
    rw [← hu.choose_spec, hi, hv.choose_spec]
  · simp only [glueInr, hu, hv, ↓reduceDIte] at h
    exact (Sum.inl_ne_inr h).elim
  · simp only [glueInr, hu, hv, ↓reduceDIte] at h
    exact (Sum.inr_ne_inl h).elim
  · simp only [glueInr, hu, hv, ↓reduceDIte] at h
    exact congrArg Subtype.val (Sum.inr.inj h)

lemma glueInl_eq_glueInr_iff {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂}
    (hp₂_inj : Function.Injective p₂) (u₁ : U₁) (u₂ : U₂) :
    glueInl p₂ u₁ = glueInr p₁ p₂ u₂ ↔ ∃ i : Fin (m + 1), p₁ i = u₁ ∧ p₂ i = u₂ := by
  classical
  constructor
  · intro h
    by_cases hu : ∃ i, p₂ i = u₂
    · simp only [glueInl, glueInr, hu, ↓reduceDIte] at h
      exact ⟨hu.choose, (Sum.inl.inj h).symm, hu.choose_spec⟩
    · simp only [glueInl, glueInr, hu, ↓reduceDIte] at h
      exact (Sum.inl_ne_inr h).elim
  · rintro ⟨i, rfl, rfl⟩
    exact (glueInr_path p₁ hp₂_inj i).symm

/-- Glued graph of `M₁` and `M₂` along `p₁` and `p₂`. -/
def glueGraph (M₁ : SimpleGraph U₁) (M₂ : SimpleGraph U₂)
    (p₁ : Fin (m + 1) → U₁) (p₂ : Fin (m + 1) → U₂) : SimpleGraph (GlueV U₁ p₂) where
  Adj
    | .inl a, .inl b => M₁.Adj a b
    | .inl a, .inr b => ∃ i : Fin (m + 1), p₁ i = a ∧ M₂.Adj (p₂ i) b.1
    | .inr a, .inl b => ∃ i : Fin (m + 1), p₁ i = b ∧ M₂.Adj a.1 (p₂ i)
    | .inr a, .inr b => M₂.Adj a.1 b.1
  symm := ⟨fun x y h ↦ by
    rcases x with a | a <;> rcases y with b | b
    · exact h.symm
    · rcases h with ⟨i, hi, hab⟩; exact ⟨i, hi, hab.symm⟩
    · rcases h with ⟨i, hi, hab⟩; exact ⟨i, hi, hab.symm⟩
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases x with a | a
    · exact M₁.loopless.irrefl a h
    · exact M₂.loopless.irrefl a.1 h⟩

@[simp] lemma glueGraph_adj_inl_inl (M₁ : SimpleGraph U₁) (M₂ : SimpleGraph U₂)
    (p₁ : Fin (m + 1) → U₁) (p₂ : Fin (m + 1) → U₂) (a b : U₁) :
    (glueGraph M₁ M₂ p₁ p₂).Adj (.inl a) (.inl b) ↔ M₁.Adj a b := Iff.rfl

@[simp] lemma glueGraph_adj_inr_inr (M₁ : SimpleGraph U₁) (M₂ : SimpleGraph U₂)
    (p₁ : Fin (m + 1) → U₁) (p₂ : Fin (m + 1) → U₂)
    (a b : {u : U₂ // u ∉ Set.range p₂}) :
    (glueGraph M₁ M₂ p₁ p₂).Adj (.inr a) (.inr b) ↔ M₂.Adj a.1 b.1 := Iff.rfl

lemma glueGraph_adj_glueInr_iff {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂}
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (a b : U₂) :
    (glueGraph M₁ M₂ p₁ p₂).Adj (glueInr p₁ p₂ a) (glueInr p₁ p₂ b) ↔ M₂.Adj a b := by
  classical
  by_cases ha : ∃ i, p₂ i = a <;> by_cases hb : ∃ j, p₂ j = b
  · rcases ha with ⟨i, rfl⟩; rcases hb with ⟨j, rfl⟩
    rw [glueInr_path p₁ hp₂_inj i, glueInr_path p₁ hp₂_inj j, glueGraph_adj_inl_inl,
      hp₁_adj, hp₂_adj]
  · rcases ha with ⟨i, rfl⟩
    rw [glueInr_path p₁ hp₂_inj i, glueInr_of_notMem p₁ p₂ hb]
    change (∃ k, p₁ k = p₁ i ∧ M₂.Adj (p₂ k) b) ↔ M₂.Adj (p₂ i) b
    exact ⟨fun ⟨k, hk, hadj⟩ ↦ (hp₁_inj hk) ▸ hadj, fun hadj ↦ ⟨i, rfl, hadj⟩⟩
  · rcases hb with ⟨j, rfl⟩
    rw [glueInr_of_notMem p₁ p₂ ha, glueInr_path p₁ hp₂_inj j]
    change (∃ k, p₁ k = p₁ j ∧ M₂.Adj a (p₂ k)) ↔ M₂.Adj a (p₂ j)
    exact ⟨fun ⟨k, hk, hadj⟩ ↦ (hp₁_inj hk) ▸ hadj, fun hadj ↦ ⟨j, rfl, hadj⟩⟩
  · rw [glueInr_of_notMem p₁ p₂ ha, glueInr_of_notMem p₁ p₂ hb, glueGraph_adj_inr_inr]

lemma glueGraph_adj_inl_of_notMem {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂}
    {a : U₁} (ha : a ∉ Set.range p₁) {w : GlueV U₁ p₂}
    (hadj : (glueGraph M₁ M₂ p₁ p₂).Adj (.inl a) w) :
    ∃ b : U₁, w = .inl b ∧ M₁.Adj a b := by
  rcases w with b | b
  · exact ⟨b, rfl, hadj⟩
  · rcases hadj with ⟨i, hi, _⟩
    exact (ha ⟨i, hi⟩).elim

lemma glueGraph_adj_inr_of_notMem {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂}
    (hp₂_inj : Function.Injective p₂)
    {a : U₂} (ha : a ∉ Set.range p₂) {w : GlueV U₁ p₂}
    (hadj : (glueGraph M₁ M₂ p₁ p₂).Adj (glueInr p₁ p₂ a) w) :
    ∃ b : U₂, w = glueInr p₁ p₂ b ∧ M₂.Adj a b := by
  rw [glueInr_of_notMem p₁ p₂ ha] at hadj
  rcases w with b | b
  · rcases hadj with ⟨i, rfl, hab⟩
    exact ⟨p₂ i, (glueInr_path p₁ hp₂_inj i).symm, hab⟩
  · exact ⟨b.1, (glueInr_of_notMem p₁ p₂ b.2).symm, hadj⟩

/-- Forward path dart `p₁ i → p₁ (i + 1)` in `M₁`. -/
def gluePathDart₁ {M₁ : SimpleGraph U₁} {p₁ : Fin (m + 1) → U₁}
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (i : Fin m) : M₁.Dart :=
  ⟨(p₁ i.castSucc, p₁ i.succ), (hp₁_adj _ _).mpr (Or.inl rfl)⟩

/-- Backward path dart `p₂ (i + 1) → p₂ i` in `M₂`. -/
def gluePathDart₂ {M₂ : SimpleGraph U₂} {p₂ : Fin (m + 1) → U₂}
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (i : Fin m) : M₂.Dart :=
  ⟨(p₂ i.succ, p₂ i.castSucc), (hp₂_adj _ _).mpr (Or.inr rfl)⟩

/-- Kept darts of `M₁`: all darts except the forward path darts `gluePathDart₁ i`. -/
abbrev GlueExtDart₁ {M₁ : SimpleGraph U₁} {p₁ : Fin (m + 1) → U₁}
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :=
  {d : M₁.Dart // ∀ i : Fin m, d ≠ gluePathDart₁ hp₁_adj i}

/-- Kept darts of `M₂`: all darts except the backward path darts `gluePathDart₂ i`. -/
abbrev GlueExtDart₂ {M₂ : SimpleGraph U₂} {p₂ : Fin (m + 1) → U₂}
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :=
  {d : M₂.Dart // ∀ i : Fin m, d ≠ gluePathDart₂ hp₂_adj i}

/-- Embed a dart of `M₁` into `glueGraph M₁ M₂ p₁ p₂`. -/
def glueDartInl (M₂ : SimpleGraph U₂) (p₁ : Fin (m + 1) → U₁) (p₂ : Fin (m + 1) → U₂)
    {M₁ : SimpleGraph U₁} (d : M₁.Dart) : (glueGraph M₁ M₂ p₁ p₂).Dart :=
  ⟨(.inl d.fst, .inl d.snd), d.adj⟩

/-- Embed a dart of `M₂` into `glueGraph M₁ M₂ p₁ p₂`. -/
noncomputable def glueDartInr {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂}
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (d : M₂.Dart) : (glueGraph M₁ M₂ p₁ p₂).Dart :=
  ⟨(glueInr p₁ p₂ d.fst, glueInr p₁ p₂ d.snd),
    (glueGraph_adj_glueInr_iff hp₁_inj hp₂_inj hp₁_adj hp₂_adj d.fst d.snd).mpr d.adj⟩

lemma glueDartInl_injective {M₁ : SimpleGraph U₁} (M₂ : SimpleGraph U₂)
    (p₁ : Fin (m + 1) → U₁) (p₂ : Fin (m + 1) → U₂) :
    Function.Injective (glueDartInl M₂ p₁ p₂ (M₁ := M₁)) := fun _ _ h ↦
  Dart.ext _ _ (Prod.ext (Sum.inl.inj (congrArg (fun z ↦ z.fst) h))
    (Sum.inl.inj (congrArg (fun z ↦ z.snd) h)))

lemma glueDartInr_injective {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂}
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    Function.Injective (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj) := fun _ _ h ↦
  Dart.ext _ _ (Prod.ext
    (glueInr_injective hp₁_inj (congrArg (fun z ↦ z.fst) h))
    (glueInr_injective hp₁_inj (congrArg (fun z ↦ z.snd) h)))

lemma glueDartInl_path_eq_glueDartInr {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂}
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (i : Fin m) :
    glueDartInl M₂ p₁ p₂ (gluePathDart₁ hp₁_adj i) =
      glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj (gluePathDart₂ hp₂_adj i).symm := by
  apply Dart.ext; apply Prod.ext
  · exact (glueInr_path p₁ hp₂_inj i.castSucc).symm
  · exact (glueInr_path p₁ hp₂_inj i.succ).symm

lemma glueDartInl_path_symm_eq_glueDartInr {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂}
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (i : Fin m) :
    glueDartInl M₂ p₁ p₂ (gluePathDart₁ hp₁_adj i).symm =
      glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj (gluePathDart₂ hp₂_adj i) := by
  apply Dart.ext; apply Prod.ext
  · exact (glueInr_path p₁ hp₂_inj i.succ).symm
  · exact (glueInr_path p₁ hp₂_inj i.castSucc).symm

/-- Bijection between `GlueExtDart₁ ⊕ GlueExtDart₂` and `(glueGraph M₁ M₂ p₁ p₂).Dart`. -/
noncomputable def glueDartEquiv {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂}
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    GlueExtDart₁ hp₁_adj ⊕ GlueExtDart₂ hp₂_adj ≃ (glueGraph M₁ M₂ p₁ p₂).Dart :=
  Equiv.ofBijective
    (Sum.elim (fun x ↦ glueDartInl M₂ p₁ p₂ x.1)
      (fun y ↦ glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj y.1))
    ⟨by
      rintro (⟨x₁, hx₁⟩ | ⟨y₁, hy₁⟩) (⟨x₂, hx₂⟩ | ⟨y₂, hy₂⟩) h
      · exact congrArg Sum.inl (Subtype.ext (glueDartInl_injective M₂ p₁ p₂ h))
      · have h1 := congrArg (fun z ↦ z.fst) h
        have h2 := congrArg (fun z ↦ z.snd) h
        obtain ⟨i, hi1, hi2⟩ := (glueInl_eq_glueInr_iff hp₂_inj x₁.fst y₂.fst).mp h1
        obtain ⟨j, hj1, hj2⟩ := (glueInl_eq_glueInr_iff hp₂_inj x₁.snd y₂.snd).mp h2
        have hadj := (hp₁_adj i j).mp (hi1.symm ▸ hj1.symm ▸ x₁.adj)
        rcases hadj with hinc | hdec
        · have hi_lt : i.1 < m := by omega
          have hj_eq : j = (⟨i.1, hi_lt⟩ : Fin m).succ := Fin.ext (by simp; omega)
          have hi_eq : i = (⟨i.1, hi_lt⟩ : Fin m).castSucc := Fin.ext rfl
          exact (hx₁ ⟨i.1, hi_lt⟩ (Dart.ext _ _ (Prod.ext
            (hi1.symm.trans (congrArg p₁ hi_eq)) (hj1.symm.trans (congrArg p₁ hj_eq))))).elim
        · have hj_lt : j.1 < m := by omega
          have hi_eq : i = (⟨j.1, hj_lt⟩ : Fin m).succ := Fin.ext (by simp; omega)
          have hj_eq : j = (⟨j.1, hj_lt⟩ : Fin m).castSucc := Fin.ext rfl
          exact (hy₂ ⟨j.1, hj_lt⟩ (Dart.ext _ _ (Prod.ext
            (hi2.symm.trans (congrArg p₂ hi_eq)) (hj2.symm.trans (congrArg p₂ hj_eq))))).elim
      · have h1 := congrArg (fun z ↦ z.fst) h.symm
        have h2 := congrArg (fun z ↦ z.snd) h.symm
        obtain ⟨i, hi1, hi2⟩ := (glueInl_eq_glueInr_iff hp₂_inj x₂.fst y₁.fst).mp h1
        obtain ⟨j, hj1, hj2⟩ := (glueInl_eq_glueInr_iff hp₂_inj x₂.snd y₁.snd).mp h2
        have hadj := (hp₁_adj i j).mp (hi1.symm ▸ hj1.symm ▸ x₂.adj)
        rcases hadj with hinc | hdec
        · have hi_lt : i.1 < m := by omega
          have hj_eq : j = (⟨i.1, hi_lt⟩ : Fin m).succ := Fin.ext (by simp; omega)
          have hi_eq : i = (⟨i.1, hi_lt⟩ : Fin m).castSucc := Fin.ext rfl
          exact (hx₂ ⟨i.1, hi_lt⟩ (Dart.ext _ _ (Prod.ext
            (hi1.symm.trans (congrArg p₁ hi_eq)) (hj1.symm.trans (congrArg p₁ hj_eq))))).elim
        · have hj_lt : j.1 < m := by omega
          have hi_eq : i = (⟨j.1, hj_lt⟩ : Fin m).succ := Fin.ext (by simp; omega)
          have hj_eq : j = (⟨j.1, hj_lt⟩ : Fin m).castSucc := Fin.ext rfl
          exact (hy₁ ⟨j.1, hj_lt⟩ (Dart.ext _ _ (Prod.ext
            (hi2.symm.trans (congrArg p₂ hi_eq)) (hj2.symm.trans (congrArg p₂ hj_eq))))).elim
      · exact congrArg Sum.inr
          (Subtype.ext (glueDartInr_injective hp₁_inj hp₂_inj hp₁_adj hp₂_adj h)),
    by
      classical
      intro d
      rcases d with ⟨⟨a | a, b | b⟩, hadj⟩
      · let d₁ : M₁.Dart := ⟨(a, b), hadj⟩
        by_cases hpath : ∃ i : Fin m, d₁ = gluePathDart₁ hp₁_adj i
        · rcases hpath with ⟨i, hi⟩
          refine ⟨.inr ⟨(gluePathDart₂ hp₂_adj i).symm, fun j hj ↦ ?_⟩, ?_⟩
          · have h1 := hp₂_inj (congrArg (fun z ↦ z.fst) hj)
            have h2 := hp₂_inj (congrArg (fun z ↦ z.snd) hj)
            have : i.1 = j.1 + 1 ∧ i.1 + 1 = j.1 :=
              ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
            omega
          · change glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj (gluePathDart₂ hp₂_adj i).symm = _
            rw [← glueDartInl_path_eq_glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj i, ← hi]
            rfl
        · push Not at hpath
          exact ⟨.inl ⟨d₁, hpath⟩, rfl⟩
      · rcases hadj with ⟨i, hi, hab⟩
        let d₂ : M₂.Dart := ⟨(p₂ i, b.1), hab⟩
        refine ⟨.inr ⟨d₂, fun j hj ↦ b.2 ⟨j.castSucc, (congrArg (fun z ↦ z.snd) hj).symm⟩⟩, ?_⟩
        apply Dart.ext; apply Prod.ext
        · change glueInr p₁ p₂ (p₂ i) = .inl a
          rw [glueInr_path p₁ hp₂_inj i, hi]
        · exact glueInr_of_notMem p₁ p₂ b.2
      · rcases hadj with ⟨i, hi, hab⟩
        let d₂ : M₂.Dart := ⟨(a.1, p₂ i), hab⟩
        refine ⟨.inr ⟨d₂, fun j hj ↦ a.2 ⟨j.succ, (congrArg (fun z ↦ z.fst) hj).symm⟩⟩, ?_⟩
        apply Dart.ext; apply Prod.ext
        · exact glueInr_of_notMem p₁ p₂ a.2
        · change glueInr p₁ p₂ (p₂ i) = .inl b
          rw [glueInr_path p₁ hp₂_inj i, hi]
      · let d₂ : M₂.Dart := ⟨(a.1, b.1), hadj⟩
        refine ⟨.inr ⟨d₂, fun j hj ↦ a.2 ⟨j.succ, (congrArg (fun z ↦ z.fst) hj).symm⟩⟩, ?_⟩
        apply Dart.ext; apply Prod.ext
        · exact glueInr_of_notMem p₁ p₂ a.2
        · exact glueInr_of_notMem p₁ p₂ b.2⟩

lemma RotationScheme.snd_of_eq_facePerm_inv {U : Type*} {M : SimpleGraph U}
    (R : M.RotationScheme) {d e : M.Dart} (h : d = R.facePerm⁻¹ e) : d.snd = e.fst := by
  have h1 := R.fst_facePerm d
  have h2 : R.facePerm d = e := by rw [h, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  rw [h2] at h1
  exact h1.symm

lemma glueFacePerm_mem_ext₁ {M₁ : SimpleGraph U₁} (R₁ : M₁.RotationScheme)
    {p₁ : Fin (m + 1) → U₁} (hm : 1 ≤ m)
    (hp₁_inj : Function.Injective p₁)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hface₁ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₁.facePerm (gluePathDart₁ hp₁_adj i) = gluePathDart₁ hp₁_adj ⟨i.1 + 1, hi⟩) :
    let e₀ := gluePathDart₁ hp₁_adj ⟨0, hm⟩
    let em := gluePathDart₁ hp₁_adj ⟨m - 1, by omega⟩
    (∀ i : Fin m, R₁.facePerm⁻¹ e₀ ≠ gluePathDart₁ hp₁_adj i) ∧
    (∀ i : Fin m, R₁.facePerm em ≠ gluePathDart₁ hp₁_adj i) ∧
    (∀ x : GlueExtDart₁ hp₁_adj, x.1 ≠ R₁.facePerm⁻¹ e₀ →
      ∀ i : Fin m, R₁.facePerm x.1 ≠ gluePathDart₁ hp₁_adj i) ∧
    (∀ x : GlueExtDart₁ hp₁_adj, x.1 ≠ R₁.facePerm em →
      ∀ i : Fin m, R₁.facePerm⁻¹ x.1 ≠ gluePathDart₁ hp₁_adj i) := by
  intro e₀ em
  refine ⟨fun i h ↦ ?_, fun i h ↦ ?_, fun x hx i h ↦ ?_, fun x hx i h ↦ ?_⟩
  · have h1 : R₁.facePerm (gluePathDart₁ hp₁_adj i) = e₀ := by
      rw [← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have hfst :=
      (R₁.fst_facePerm (gluePathDart₁ hp₁_adj i)).symm.trans (congrArg (fun z ↦ z.fst) h1)
    have : i.succ = (⟨0, hm⟩ : Fin m).castSucc := hp₁_inj hfst
    have := congrArg Fin.val this; simp at this
  · have hfst := (R₁.fst_facePerm em).symm.trans (congrArg (fun z ↦ z.fst) h)
    have : (⟨m - 1, by omega⟩ : Fin m).succ = i.castSucc := hp₁_inj hfst
    have := congrArg Fin.val this; simp at this; omega
  · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hi : i = ⟨0, hm⟩ := Fin.ext hi0
      rw [hi] at h
      exact hx (by dsimp only [e₀]; rw [← h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
    · have hi_eq : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
      have hprev := hface₁ ⟨i.1 - 1, by omega⟩ (by change i.1 - 1 + 1 < m; omega)
      rw [← hi_eq] at hprev
      exact x.2 ⟨i.1 - 1, by omega⟩ (R₁.facePerm.injective (h.trans hprev.symm))
  · rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt i.2) with hilt | hieq
    · have hnext := hface₁ i (by omega)
      have hx_eq : x.1 = gluePathDart₁ hp₁_adj ⟨i.1 + 1, by omega⟩ := by
        rw [← hnext, ← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      exact x.2 ⟨i.1 + 1, by omega⟩ hx_eq
    · have hi : i = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext hieq
      rw [hi] at h
      exact hx (by dsimp only [em]; rw [← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply])

lemma glueFacePerm_mem_ext₂ {M₂ : SimpleGraph U₂} (R₂ : M₂.RotationScheme)
    {p₂ : Fin (m + 1) → U₂} (hm : 1 ≤ m)
    (hp₂_inj : Function.Injective p₂)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hface₂ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₂.facePerm (gluePathDart₂ hp₂_adj ⟨i.1 + 1, hi⟩) = gluePathDart₂ hp₂_adj i) :
    let e₀ := gluePathDart₂ hp₂_adj ⟨0, hm⟩
    let em := gluePathDart₂ hp₂_adj ⟨m - 1, by omega⟩
    (∀ i : Fin m, R₂.facePerm⁻¹ em ≠ gluePathDart₂ hp₂_adj i) ∧
    (∀ i : Fin m, R₂.facePerm e₀ ≠ gluePathDart₂ hp₂_adj i) ∧
    (∀ y : GlueExtDart₂ hp₂_adj, y.1 ≠ R₂.facePerm⁻¹ em →
      ∀ i : Fin m, R₂.facePerm y.1 ≠ gluePathDart₂ hp₂_adj i) ∧
    (∀ y : GlueExtDart₂ hp₂_adj, y.1 ≠ R₂.facePerm e₀ →
      ∀ i : Fin m, R₂.facePerm⁻¹ y.1 ≠ gluePathDart₂ hp₂_adj i) := by
  intro e₀ em
  refine ⟨fun i h ↦ ?_, fun i h ↦ ?_, fun y hy i h ↦ ?_, fun y hy i h ↦ ?_⟩
  · have h1 : R₂.facePerm (gluePathDart₂ hp₂_adj i) = em := by
      rw [← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have hfst :=
      (R₂.fst_facePerm (gluePathDart₂ hp₂_adj i)).symm.trans (congrArg (fun z ↦ z.fst) h1)
    have : i.castSucc = (⟨m - 1, by omega⟩ : Fin m).succ := hp₂_inj hfst
    have := congrArg Fin.val this; simp at this; omega
  · have hfst := (R₂.fst_facePerm e₀).symm.trans (congrArg (fun z ↦ z.fst) h)
    have : (⟨0, hm⟩ : Fin m).castSucc = i.succ := hp₂_inj hfst
    have := congrArg Fin.val this; simp at this
  · rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt i.2) with hilt | hieq
    · have hprev := hface₂ i (by omega)
      exact y.2 ⟨i.1 + 1, by omega⟩ (R₂.facePerm.injective (h.trans hprev.symm))
    · have hi : i = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext hieq
      rw [hi] at h
      exact hy (by dsimp only [em]; rw [← h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
  · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hi : i = ⟨0, hm⟩ := Fin.ext hi0
      rw [hi] at h
      exact hy (by dsimp only [e₀]; rw [← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply])
    · have hi_eq : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
      have hnext := hface₂ ⟨i.1 - 1, by omega⟩ (by change i.1 - 1 + 1 < m; omega)
      rw [← hi_eq] at hnext
      have hy_eq : y.1 = gluePathDart₂ hp₂_adj ⟨i.1 - 1, by omega⟩ := by
        rw [← hnext, ← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      exact y.2 ⟨i.1 - 1, by omega⟩ hy_eq

/-- Spliced face permutation on `GlueExtDart₁ ⊕ GlueExtDart₂`. -/
noncomputable def glueFacePermAux {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (R₁ : M₁.RotationScheme) (R₂ : M₂.RotationScheme)
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂} (hm : 1 ≤ m)
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hface₁ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₁.facePerm (gluePathDart₁ hp₁_adj i) = gluePathDart₁ hp₁_adj ⟨i.1 + 1, hi⟩)
    (hface₂ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₂.facePerm (gluePathDart₂ hp₂_adj ⟨i.1 + 1, hi⟩) = gluePathDart₂ hp₂_adj i) :
    Equiv.Perm (GlueExtDart₁ hp₁_adj ⊕ GlueExtDart₂ hp₂_adj) := by
  classical
  have h1 := glueFacePerm_mem_ext₁ R₁ hm hp₁_inj hp₁_adj hface₁
  have h2 := glueFacePerm_mem_ext₂ R₂ hm hp₂_inj hp₂_adj hface₂
  let d₁_in : GlueExtDart₁ hp₁_adj := ⟨R₁.facePerm⁻¹ (gluePathDart₁ hp₁_adj ⟨0, hm⟩), h1.1⟩
  let d₁_out : GlueExtDart₁ hp₁_adj :=
    ⟨R₁.facePerm (gluePathDart₁ hp₁_adj ⟨m - 1, by omega⟩), h1.2.1⟩
  let d₂_in : GlueExtDart₂ hp₂_adj :=
    ⟨R₂.facePerm⁻¹ (gluePathDart₂ hp₂_adj ⟨m - 1, by omega⟩), h2.1⟩
  let d₂_out : GlueExtDart₂ hp₂_adj := ⟨R₂.facePerm (gluePathDart₂ hp₂_adj ⟨0, hm⟩), h2.2.1⟩
  refine
    { toFun := fun
        | .inl x => if hx : x = d₁_in then .inr d₂_out
            else .inl ⟨R₁.facePerm x.1, h1.2.2.1 x (fun h ↦ hx (Subtype.ext h))⟩
        | .inr y => if hy : y = d₂_in then .inl d₁_out
            else .inr ⟨R₂.facePerm y.1, h2.2.2.1 y (fun h ↦ hy (Subtype.ext h))⟩
      invFun := fun
        | .inl x => if hx : x = d₁_out then .inr d₂_in
            else .inl ⟨R₁.facePerm⁻¹ x.1, h1.2.2.2 x (fun h ↦ hx (Subtype.ext h))⟩
        | .inr y => if hy : y = d₂_out then .inl d₁_in
            else .inr ⟨R₂.facePerm⁻¹ y.1, h2.2.2.2 y (fun h ↦ hy (Subtype.ext h))⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro (x | y)
    · by_cases hx : x = d₁_in
      · subst hx; simp only [↓reduceDIte]
      · have hne : (⟨R₁.facePerm x.1, h1.2.2.1 x (fun h ↦ hx (Subtype.ext h))⟩ :
            GlueExtDart₁ hp₁_adj) ≠ d₁_out := fun h ↦
          x.2 ⟨m - 1, by omega⟩ (R₁.facePerm.injective (congrArg Subtype.val h))
        simp only [hx, hne, ↓reduceDIte]
        exact congrArg Sum.inl (Subtype.ext (R₁.facePerm.symm_apply_apply x.1))
    · by_cases hy : y = d₂_in
      · subst hy; simp only [↓reduceDIte]
      · have hne : (⟨R₂.facePerm y.1, h2.2.2.1 y (fun h ↦ hy (Subtype.ext h))⟩ :
            GlueExtDart₂ hp₂_adj) ≠ d₂_out := fun h ↦
          y.2 ⟨0, hm⟩ (R₂.facePerm.injective (congrArg Subtype.val h))
        simp only [hy, hne, ↓reduceDIte]
        exact congrArg Sum.inr (Subtype.ext (R₂.facePerm.symm_apply_apply y.1))
  · rintro (x | y)
    · by_cases hx : x = d₁_out
      · subst hx; simp only [↓reduceDIte]
      · have hne : (⟨R₁.facePerm⁻¹ x.1, h1.2.2.2 x (fun h ↦ hx (Subtype.ext h))⟩ :
            GlueExtDart₁ hp₁_adj) ≠ d₁_in := fun h ↦
          x.2 ⟨0, hm⟩ (R₁.facePerm⁻¹.injective (congrArg Subtype.val h))
        simp only [hx, hne, ↓reduceDIte]
        exact congrArg Sum.inl (Subtype.ext (R₁.facePerm.apply_symm_apply x.1))
    · by_cases hy : y = d₂_out
      · subst hy; simp only [↓reduceDIte]
      · have hne : (⟨R₂.facePerm⁻¹ y.1, h2.2.2.2 y (fun h ↦ hy (Subtype.ext h))⟩ :
            GlueExtDart₂ hp₂_adj) ≠ d₂_in := fun h ↦
          y.2 ⟨m - 1, by omega⟩ (R₂.facePerm⁻¹.injective (congrArg Subtype.val h))
        simp only [hy, hne, ↓reduceDIte]
        exact congrArg Sum.inr (Subtype.ext (R₂.facePerm.apply_symm_apply y.1))

lemma glueFacePermAux_inl_eq {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (R₁ : M₁.RotationScheme) (R₂ : M₂.RotationScheme)
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂} (hm : 1 ≤ m)
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hface₁ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₁.facePerm (gluePathDart₁ hp₁_adj i) = gluePathDart₁ hp₁_adj ⟨i.1 + 1, hi⟩)
    (hface₂ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₂.facePerm (gluePathDart₂ hp₂_adj ⟨i.1 + 1, hi⟩) = gluePathDart₂ hp₂_adj i) :
    glueFacePermAux R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
      (.inl ⟨R₁.facePerm⁻¹ (gluePathDart₁ hp₁_adj ⟨0, hm⟩),
        (glueFacePerm_mem_ext₁ R₁ hm hp₁_inj hp₁_adj hface₁).1⟩) =
      .inr ⟨R₂.facePerm (gluePathDart₂ hp₂_adj ⟨0, hm⟩),
        (glueFacePerm_mem_ext₂ R₂ hm hp₂_inj hp₂_adj hface₂).2.1⟩ := by
  dsimp only [glueFacePermAux, Equiv.coe_fn_mk]
  simp only [↓reduceDIte]

lemma glueFacePermAux_inr_eq {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (R₁ : M₁.RotationScheme) (R₂ : M₂.RotationScheme)
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂} (hm : 1 ≤ m)
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hface₁ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₁.facePerm (gluePathDart₁ hp₁_adj i) = gluePathDart₁ hp₁_adj ⟨i.1 + 1, hi⟩)
    (hface₂ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₂.facePerm (gluePathDart₂ hp₂_adj ⟨i.1 + 1, hi⟩) = gluePathDart₂ hp₂_adj i) :
    glueFacePermAux R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
      (.inr ⟨R₂.facePerm⁻¹ (gluePathDart₂ hp₂_adj ⟨m - 1, by omega⟩),
        (glueFacePerm_mem_ext₂ R₂ hm hp₂_inj hp₂_adj hface₂).1⟩) =
      .inl ⟨R₁.facePerm (gluePathDart₁ hp₁_adj ⟨m - 1, by omega⟩),
        (glueFacePerm_mem_ext₁ R₁ hm hp₁_inj hp₁_adj hface₁).2.1⟩ := by
  dsimp only [glueFacePermAux, Equiv.coe_fn_mk]
  simp only [↓reduceDIte]

lemma glueFacePermAux_inl_ne {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (R₁ : M₁.RotationScheme) (R₂ : M₂.RotationScheme)
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂} (hm : 1 ≤ m)
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hface₁ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₁.facePerm (gluePathDart₁ hp₁_adj i) = gluePathDart₁ hp₁_adj ⟨i.1 + 1, hi⟩)
    (hface₂ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₂.facePerm (gluePathDart₂ hp₂_adj ⟨i.1 + 1, hi⟩) = gluePathDart₂ hp₂_adj i)
    (x : GlueExtDart₁ hp₁_adj) (hx : x.1 ≠ R₁.facePerm⁻¹ (gluePathDart₁ hp₁_adj ⟨0, hm⟩)) :
    glueFacePermAux R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂ (.inl x) =
      .inl ⟨R₁.facePerm x.1,
        (glueFacePerm_mem_ext₁ R₁ hm hp₁_inj hp₁_adj hface₁).2.2.1 x hx⟩ := by
  have hne : x ≠ ⟨R₁.facePerm⁻¹ (gluePathDart₁ hp₁_adj ⟨0, hm⟩),
      (glueFacePerm_mem_ext₁ R₁ hm hp₁_inj hp₁_adj hface₁).1⟩ :=
    fun h ↦ hx (congrArg Subtype.val h)
  dsimp only [glueFacePermAux, Equiv.coe_fn_mk]
  simp only [hne, ↓reduceDIte]

lemma glueFacePermAux_inv_inl_ne {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (R₁ : M₁.RotationScheme) (R₂ : M₂.RotationScheme)
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂} (hm : 1 ≤ m)
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hface₁ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₁.facePerm (gluePathDart₁ hp₁_adj i) = gluePathDart₁ hp₁_adj ⟨i.1 + 1, hi⟩)
    (hface₂ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₂.facePerm (gluePathDart₂ hp₂_adj ⟨i.1 + 1, hi⟩) = gluePathDart₂ hp₂_adj i)
    (x : GlueExtDart₁ hp₁_adj) (hx : x.1 ≠ R₁.facePerm (gluePathDart₁ hp₁_adj ⟨m - 1, by omega⟩)) :
    (glueFacePermAux R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂)⁻¹ (.inl x) =
      .inl ⟨R₁.facePerm⁻¹ x.1,
        (glueFacePerm_mem_ext₁ R₁ hm hp₁_inj hp₁_adj hface₁).2.2.2 x hx⟩ := by
  have hne : x ≠ ⟨R₁.facePerm (gluePathDart₁ hp₁_adj ⟨m - 1, by omega⟩),
      (glueFacePerm_mem_ext₁ R₁ hm hp₁_inj hp₁_adj hface₁).2.1⟩ :=
    fun h ↦ hx (congrArg Subtype.val h)
  rw [Equiv.Perm.inv_def]
  dsimp only [glueFacePermAux, Equiv.coe_fn_symm_mk]
  simp only [hne, ↓reduceDIte]

lemma glueFacePermAux_inr_ne {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (R₁ : M₁.RotationScheme) (R₂ : M₂.RotationScheme)
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂} (hm : 1 ≤ m)
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hface₁ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₁.facePerm (gluePathDart₁ hp₁_adj i) = gluePathDart₁ hp₁_adj ⟨i.1 + 1, hi⟩)
    (hface₂ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₂.facePerm (gluePathDart₂ hp₂_adj ⟨i.1 + 1, hi⟩) = gluePathDart₂ hp₂_adj i)
    (y : GlueExtDart₂ hp₂_adj)
    (hy : y.1 ≠ R₂.facePerm⁻¹ (gluePathDart₂ hp₂_adj ⟨m - 1, by omega⟩)) :
    glueFacePermAux R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂ (.inr y) =
      .inr ⟨R₂.facePerm y.1,
        (glueFacePerm_mem_ext₂ R₂ hm hp₂_inj hp₂_adj hface₂).2.2.1 y hy⟩ := by
  have hne : y ≠ ⟨R₂.facePerm⁻¹ (gluePathDart₂ hp₂_adj ⟨m - 1, by omega⟩),
      (glueFacePerm_mem_ext₂ R₂ hm hp₂_inj hp₂_adj hface₂).1⟩ :=
    fun h ↦ hy (congrArg Subtype.val h)
  dsimp only [glueFacePermAux, Equiv.coe_fn_mk]
  simp only [hne, ↓reduceDIte]

lemma glueFacePermAux_inv_inr_ne {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (R₁ : M₁.RotationScheme) (R₂ : M₂.RotationScheme)
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂} (hm : 1 ≤ m)
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hface₁ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₁.facePerm (gluePathDart₁ hp₁_adj i) = gluePathDart₁ hp₁_adj ⟨i.1 + 1, hi⟩)
    (hface₂ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₂.facePerm (gluePathDart₂ hp₂_adj ⟨i.1 + 1, hi⟩) = gluePathDart₂ hp₂_adj i)
    (y : GlueExtDart₂ hp₂_adj) (hy : y.1 ≠ R₂.facePerm (gluePathDart₂ hp₂_adj ⟨0, hm⟩)) :
    (glueFacePermAux R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂)⁻¹ (.inr y) =
      .inr ⟨R₂.facePerm⁻¹ y.1,
        (glueFacePerm_mem_ext₂ R₂ hm hp₂_inj hp₂_adj hface₂).2.2.2 y hy⟩ := by
  have hne : y ≠ ⟨R₂.facePerm (gluePathDart₂ hp₂_adj ⟨0, hm⟩),
      (glueFacePerm_mem_ext₂ R₂ hm hp₂_inj hp₂_adj hface₂).2.1⟩ :=
    fun h ↦ hy (congrArg Subtype.val h)
  rw [Equiv.Perm.inv_def]
  dsimp only [glueFacePermAux, Equiv.coe_fn_symm_mk]
  simp only [hne, ↓reduceDIte]

lemma sameCycle_step_until_avoid {α β : Type*} [Finite α]
    (f : Equiv.Perm α) (g : Equiv.Perm β) (ι : α → β)
    (P : α → Prop) (hP : ∀ z, P z → P (f z))
    (a_last a_del : α) (hfa : f a_last = a_del)
    (hstep : ∀ z : α, P z → z ≠ a_last → z ≠ a_del → g (ι z) = ι (f z))
    {x : α} (hPx : P x) (hx_del : x ≠ a_del) (hsc : f.SameCycle x a_last) :
    g.SameCycle (ι x) (ι a_last) := by
  classical
  have hex : ∃ n : ℕ, (f ^ n) x = a_last := hsc.exists_nat_pow_eq
  let n := Nat.find hex
  have hn : (f ^ n) x = a_last := Nat.find_spec hex
  have hPpow : ∀ k : ℕ, P ((f ^ k) x) := fun k ↦ by
    induction k with
    | zero => exact hPx
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hP _ ih
  have hpow : ∀ k : ℕ, k ≤ n → (g ^ k) (ι x) = ι ((f ^ k) x) := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ j ih =>
      have hj_ne_last : (f ^ j) x ≠ a_last := Nat.find_min hex (by omega)
      have hj_ne_del : (f ^ j) x ≠ a_del := by
        intro h
        cases j with
        | zero => exact hx_del h
        | succ r =>
          rw [pow_succ', Equiv.Perm.mul_apply] at h
          exact Nat.find_min hex (by omega) (f.injective (h.trans hfa.symm))
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hstep _ (hPpow j) hj_ne_last hj_ne_del,
        ← Equiv.Perm.mul_apply, ← pow_succ']
  exact ⟨(n : ℤ), by rw [zpow_natCast, hpow n le_rfl, hn]⟩

lemma sameCycle_step_until {α β : Type*} [Finite α]
    (f : Equiv.Perm α) (g : Equiv.Perm β) (ι : α → β)
    (P : α → Prop) (hP : ∀ z, P z → P (f z))
    (a_last : α) (hstep : ∀ z : α, P z → z ≠ a_last → g (ι z) = ι (f z))
    {x : α} (hPx : P x) (hsc : f.SameCycle x a_last) :
    g.SameCycle (ι x) (ι a_last) := by
  classical
  have hex : ∃ n : ℕ, (f ^ n) x = a_last := hsc.exists_nat_pow_eq
  let n := Nat.find hex
  have hn : (f ^ n) x = a_last := Nat.find_spec hex
  have hPpow : ∀ k : ℕ, P ((f ^ k) x) := fun k ↦ by
    induction k with
    | zero => exact hPx
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hP _ ih
  have hpow : ∀ k : ℕ, k ≤ n → (g ^ k) (ι x) = ι ((f ^ k) x) := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ j ih =>
      have hj_ne_last : (f ^ j) x ≠ a_last := Nat.find_min hex (by omega)
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hstep _ (hPpow j) hj_ne_last,
        ← Equiv.Perm.mul_apply, ← pow_succ']
  exact ⟨(n : ℤ), by rw [zpow_natCast, hpow n le_rfl, hn]⟩

/-- Glued rotation scheme on `glueGraph M₁ M₂ p₁ p₂`, defined via `faceP * dartSymmPerm`. -/
noncomputable def glueRot [Finite U₁] [Finite U₂]
    {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (R₁ : M₁.RotationScheme) (R₂ : M₂.RotationScheme)
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂} (hm : 1 ≤ m)
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hface₁ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₁.facePerm (gluePathDart₁ hp₁_adj i) = gluePathDart₁ hp₁_adj ⟨i.1 + 1, hi⟩)
    (hface₂ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₂.facePerm (gluePathDart₂ hp₂_adj ⟨i.1 + 1, hi⟩) = gluePathDart₂ hp₂_adj i) :
    (glueGraph M₁ M₂ p₁ p₂).RotationScheme := by
  classical
  let e := glueDartEquiv hp₁_inj hp₂_inj hp₁_adj hp₂_adj
  let φ := glueFacePermAux R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
  let faceP : Equiv.Perm (glueGraph M₁ M₂ p₁ p₂).Dart := e.permCongr φ
  let rotP : Equiv.Perm (glueGraph M₁ M₂ p₁ p₂).Dart :=
    faceP * dartSymmPerm (glueGraph M₁ M₂ p₁ p₂)
  have h1ext := glueFacePerm_mem_ext₁ R₁ hm hp₁_inj hp₁_adj hface₁
  have h2ext := glueFacePerm_mem_ext₂ R₂ hm hp₂_inj hp₂_adj hface₂
  have hface_fst : ∀ d : (glueGraph M₁ M₂ p₁ p₂).Dart, (faceP d).fst = d.snd := fun d ↦ by
    obtain ⟨z, rfl⟩ := e.surjective d
    dsimp only [faceP]
    rw [Equiv.permCongr_apply, e.symm_apply_apply]
    rcases z with x | y
    · change (e (φ (.inl x))).fst = .inl x.1.snd
      by_cases hx : x.1 = R₁.facePerm⁻¹ (gluePathDart₁ hp₁_adj ⟨0, hm⟩)
      · have hxe : x = ⟨R₁.facePerm⁻¹ (gluePathDart₁ hp₁_adj ⟨0, hm⟩), h1ext.1⟩ := Subtype.ext hx
        rw [hxe, show φ (.inl _) = _ from
          glueFacePermAux_inl_eq R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂]
        change glueInr p₁ p₂ (R₂.facePerm (gluePathDart₂ hp₂_adj ⟨0, hm⟩)).fst =
          .inl (R₁.facePerm⁻¹ (gluePathDart₁ hp₁_adj ⟨0, hm⟩)).snd
        rw [R₂.fst_facePerm, R₁.snd_of_eq_facePerm_inv rfl]
        exact glueInr_path p₁ hp₂_inj ⟨0, by omega⟩
      · rw [show φ (.inl x) = _ from
          glueFacePermAux_inl_ne R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂ x hx]
        exact congrArg Sum.inl (R₁.fst_facePerm x.1)
    · change (e (φ (.inr y))).fst = glueInr p₁ p₂ y.1.snd
      by_cases hy : y.1 = R₂.facePerm⁻¹ (gluePathDart₂ hp₂_adj ⟨m - 1, by omega⟩)
      · have hye : y = ⟨R₂.facePerm⁻¹ (gluePathDart₂ hp₂_adj ⟨m - 1, by omega⟩), h2ext.1⟩ :=
          Subtype.ext hy
        rw [hye, show φ (.inr _) = _ from
          glueFacePermAux_inr_eq R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂]
        change Sum.inl (R₁.facePerm (gluePathDart₁ hp₁_adj ⟨m - 1, by omega⟩)).fst =
          glueInr p₁ p₂ (R₂.facePerm⁻¹ (gluePathDart₂ hp₂_adj ⟨m - 1, by omega⟩)).snd
        rw [R₁.fst_facePerm, R₂.snd_of_eq_facePerm_inv rfl]
        exact (glueInr_path p₁ hp₂_inj (⟨m - 1, by omega⟩ : Fin m).succ).symm
      · rw [show φ (.inr y) = _ from
          glueFacePermAux_inr_ne R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂ y hy]
        exact congrArg (glueInr p₁ p₂) (R₂.fst_facePerm y.1)
  have hface_inl : ∀ d : M₁.Dart, (∀ i : Fin m, d ≠ gluePathDart₁ hp₁_adj i) →
      d ≠ R₁.facePerm⁻¹ (gluePathDart₁ hp₁_adj ⟨0, hm⟩) →
      faceP (glueDartInl M₂ p₁ p₂ d) = glueDartInl M₂ p₁ p₂ (R₁.facePerm d) := by
    intro d hd hne
    have h1 : e.symm (glueDartInl M₂ p₁ p₂ d) = .inl ⟨d, hd⟩ := e.symm_apply_eq.mpr rfl
    change e (φ (e.symm (glueDartInl M₂ p₁ p₂ d))) = _
    rw [h1, show φ (.inl ⟨d, hd⟩) = _ from
      glueFacePermAux_inl_ne R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂ ⟨d, hd⟩ hne]
    rfl
  have hface_inr : ∀ d : M₂.Dart, (∀ i : Fin m, d ≠ gluePathDart₂ hp₂_adj i) →
      d ≠ R₂.facePerm⁻¹ (gluePathDart₂ hp₂_adj ⟨m - 1, by omega⟩) →
      faceP (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj d) =
        glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj (R₂.facePerm d) := by
    intro d hd hne
    have h1 : e.symm (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj d) = .inr ⟨d, hd⟩ :=
      e.symm_apply_eq.mpr rfl
    change e (φ (e.symm (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj d))) = _
    rw [h1, show φ (.inr ⟨d, hd⟩) = _ from
      glueFacePermAux_inr_ne R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂ ⟨d, hd⟩ hne]
    rfl
  have hrot_inl : ∀ d : M₁.Dart, (∀ i : Fin m, d.symm ≠ gluePathDart₁ hp₁_adj i) →
      d.symm ≠ R₁.facePerm⁻¹ (gluePathDart₁ hp₁_adj ⟨0, hm⟩) →
      rotP (glueDartInl M₂ p₁ p₂ d) = glueDartInl M₂ p₁ p₂ (R₁.rot d) := by
    intro d hd hne
    change faceP (glueDartInl M₂ p₁ p₂ d).symm = _
    exact hface_inl d.symm hd hne
  have hrot_inr : ∀ d : M₂.Dart, (∀ i : Fin m, d.symm ≠ gluePathDart₂ hp₂_adj i) →
      d.symm ≠ R₂.facePerm⁻¹ (gluePathDart₂ hp₂_adj ⟨m - 1, by omega⟩) →
      rotP (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj d) =
        glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj (R₂.rot d) := by
    intro d hd hne
    change faceP (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj d).symm = _
    exact hface_inr d.symm hd hne
  have hsymm_path₁ : ∀ (d : M₁.Dart) (i : Fin m),
      d.symm = gluePathDart₁ hp₁_adj i ↔ d = (gluePathDart₁ hp₁_adj i).symm := fun d i ↦
    ⟨fun h ↦ by rw [← Dart.symm_symm d, h], fun h ↦ by rw [h, Dart.symm_symm]⟩
  have hsymm_path₂ : ∀ (d : M₂.Dart) (i : Fin m),
      d.symm = gluePathDart₂ hp₂_adj i ↔ d = (gluePathDart₂ hp₂_adj i).symm := fun d i ↦
    ⟨fun h ↦ by rw [← Dart.symm_symm d, h], fun h ↦ by rw [h, Dart.symm_symm]⟩
  have _ : Finite M₁.Dart :=
    Finite.of_injective (fun d : M₁.Dart ↦ d.toProd) (fun _ _ h ↦ Dart.ext _ _ h)
  have _ : Finite M₂.Dart :=
    Finite.of_injective (fun d : M₂.Dart ↦ d.toProd) (fun _ _ h ↦ Dart.ext _ _ h)
  refine ⟨rotP, fun d ↦ hface_fst d.symm, fun {x y} hfst ↦ ?_⟩
  let v := x.fst
  suffices hbase : ∃ d₀ : (glueGraph M₁ M₂ p₁ p₂).Dart,
      ∀ d : (glueGraph M₁ M₂ p₁ p₂).Dart, d.fst = v → rotP.SameCycle d d₀ by
    obtain ⟨d₀, hd₀⟩ := hbase
    exact (hd₀ x rfl).trans (hd₀ y hfst.symm).symm
  rcases hv : v with u₁ | u₂
  · by_cases hmem : ∃ k : Fin (m + 1), p₁ k = u₁
    · rcases hmem with ⟨k, rfl⟩
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · -- Case `k = 0`: base vertex `.inl (p₁ 0)`.
        have hk : k = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hk0
        subst hk
        let e₁₀ := gluePathDart₁ hp₁_adj ⟨0, hm⟩
        let e₂₀ := gluePathDart₂ hp₂_adj ⟨0, hm⟩
        let d₁_in := R₁.facePerm⁻¹ e₁₀
        let d₀ := glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj e₂₀.symm
        have hd₁_in_fst : d₁_in.symm.fst = p₁ ⟨0, by omega⟩ :=
          R₁.snd_of_eq_facePerm_inv rfl
        have hreach₂ : ∀ z : M₂.Dart, z.fst = p₂ ⟨0, by omega⟩ →
            rotP.SameCycle (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj z) d₀ := by
          intro z hzfst
          refine sameCycle_step_until R₂.rot rotP
            (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj)
            (fun w ↦ w.fst = p₂ ⟨0, by omega⟩) (fun w hw ↦ (R₂.fst_rot w).trans hw)
            e₂₀.symm (fun w hwfst hwne ↦ hrot_inr w (fun i hi ↦ ?_) (fun h ↦ ?_))
            hzfst (R₂.sameCycle_of_fst_eq hzfst)
          · have hwi := (hsymm_path₂ w i).mp hi
            have hi0 : i = ⟨0, hm⟩ := Fin.ext
              (congrArg Fin.val (hp₂_inj (hwfst.symm.trans (congrArg (fun z ↦ z.fst) hwi)))).symm
            rw [hi0] at hwi; exact hwne hwi
          · have h1 := R₂.snd_of_eq_facePerm_inv h
            have := congrArg Fin.val (hp₂_inj (hwfst.symm.trans h1))
            simp only [Fin.val_succ] at this; omega
        refine ⟨d₀, fun d hd_fst ↦ ?_⟩
        obtain ⟨z, rfl⟩ := e.surjective d
        rcases z with a | b
        · have hafst : a.1.fst = p₁ ⟨0, by omega⟩ := Sum.inl.inj hd_fst
          have ha_reach : rotP.SameCycle (glueDartInl M₂ p₁ p₂ a.1)
              (glueDartInl M₂ p₁ p₂ d₁_in.symm) := by
            refine sameCycle_step_until_avoid R₁.rot rotP (glueDartInl M₂ p₁ p₂)
              (fun w ↦ w.fst = p₁ ⟨0, by omega⟩) (fun w hw ↦ (R₁.fst_rot w).trans hw)
              d₁_in.symm e₁₀ (by change R₁.facePerm d₁_in = e₁₀; simp [d₁_in])
              (fun w hwfst hwlast _ ↦ hrot_inl w (fun i hi ↦ ?_) (fun h ↦ hwlast
                (by rw [← Dart.symm_symm w, h])))
              hafst (a.2 ⟨0, hm⟩) (R₁.sameCycle_of_fst_eq (hafst.trans hd₁_in_fst.symm))
            have hwi := (hsymm_path₁ w i).mp hi
            have := congrArg Fin.val (hp₁_inj (hwfst.symm.trans (congrArg (fun z ↦ z.fst) hwi)))
            simp only [Fin.val_succ] at this; omega
          have hstep_jump : rotP (glueDartInl M₂ p₁ p₂ d₁_in.symm) =
              glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj (R₂.facePerm e₂₀) := by
            change faceP (glueDartInl M₂ p₁ p₂ d₁_in) = _
            have h1 : e.symm (glueDartInl M₂ p₁ p₂ d₁_in) = .inl ⟨d₁_in, h1ext.1⟩ :=
              e.symm_apply_eq.mpr rfl
            change e (φ (e.symm (glueDartInl M₂ p₁ p₂ d₁_in))) = _
            rw [h1, show φ (.inl ⟨d₁_in, h1ext.1⟩) = _ from
              glueFacePermAux_inl_eq R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂]
            rfl
          have hsc_jump : rotP.SameCycle (glueDartInl M₂ p₁ p₂ d₁_in.symm)
              (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj (R₂.facePerm e₂₀)) :=
            ⟨1, by simpa using hstep_jump⟩
          exact ha_reach.trans (hsc_jump.trans (hreach₂ _ (R₂.fst_facePerm e₂₀)))
        · have hbfst : b.1.fst = p₂ ⟨0, by omega⟩ :=
            glueInr_injective hp₁_inj (hd_fst.trans (glueInr_path p₁ hp₂_inj ⟨0, by omega⟩).symm)
          exact hreach₂ b.1 hbfst
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ k.2) with hk_lt | hk_eq
        · -- Case `0 < k < m`: interior path vertex `.inl (p₁ k)`.
          let i_prev : Fin m := ⟨k.1 - 1, by omega⟩
          let i_next : Fin m := ⟨k.1, hk_lt⟩
          have hk_prev : i_prev.succ = k := Fin.ext (by simp [i_prev]; omega)
          have hk_next : i_next.castSucc = k := Fin.ext rfl
          let e₁p := gluePathDart₁ hp₁_adj i_prev
          let e₁n := gluePathDart₁ hp₁_adj i_next
          let e₂p := gluePathDart₂ hp₂_adj i_prev
          let e₂n := gluePathDart₂ hp₂_adj i_next
          let d₀ := glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj e₂n.symm
          have hidx_lt : i_prev.1 + 1 < m := by change k.1 - 1 + 1 < m; omega
          have hidx : i_next = ⟨i_prev.1 + 1, hidx_lt⟩ :=
            Fin.ext (by change k.1 = (k.1 - 1) + 1; omega)
          have hreach₂ : ∀ z : M₂.Dart, z.fst = p₂ k → z ≠ e₂p →
              rotP.SameCycle (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj z) d₀ := by
            intro z hzfst hzne
            refine sameCycle_step_until_avoid R₂.rot rotP
              (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj)
              (fun w ↦ w.fst = p₂ k) (fun w hw ↦ (R₂.fst_rot w).trans hw)
              e₂n.symm e₂p (by
                change R₂.facePerm e₂n = e₂p
                rw [show e₂n = gluePathDart₂ hp₂_adj ⟨i_prev.1 + 1, hidx_lt⟩ from by rw [← hidx]]
                exact hface₂ i_prev hidx_lt)
              (fun w hwfst hwlast _ ↦ hrot_inr w (fun i hi ↦ ?_) (fun h ↦ ?_))
              hzfst hzne (R₂.sameCycle_of_fst_eq (hzfst.trans (congrArg p₂ hk_next.symm)))
            · have hwi := (hsymm_path₂ w i).mp hi
              have hi_eq : i = i_next := Fin.ext
                (congrArg Fin.val (hp₂_inj (hwfst.symm.trans (congrArg (fun z ↦ z.fst) hwi)))).symm
              rw [hi_eq] at hwi; exact hwlast hwi
            · have h1 := R₂.snd_of_eq_facePerm_inv h
              have := congrArg Fin.val (hp₂_inj (hwfst.symm.trans h1))
              simp only [Fin.val_succ] at this; omega
          refine ⟨d₀, fun d hd_fst ↦ ?_⟩
          obtain ⟨z, rfl⟩ := e.surjective d
          rcases z with a | b
          · have hafst : a.1.fst = p₁ k := Sum.inl.inj hd_fst
            have ha_reach : rotP.SameCycle (glueDartInl M₂ p₁ p₂ a.1)
                (glueDartInl M₂ p₁ p₂ e₁p.symm) := by
              refine sameCycle_step_until_avoid R₁.rot rotP (glueDartInl M₂ p₁ p₂)
                (fun w ↦ w.fst = p₁ k) (fun w hw ↦ (R₁.fst_rot w).trans hw)
                e₁p.symm e₁n (by
                  change R₁.facePerm e₁p = e₁n
                  rw [show e₁n = gluePathDart₁ hp₁_adj ⟨i_prev.1 + 1, hidx_lt⟩ from by rw [← hidx]]
                  exact hface₁ i_prev hidx_lt)
                (fun w hwfst hwlast _ ↦ hrot_inl w (fun i hi ↦ ?_) (fun h ↦ ?_))
                hafst (a.2 i_next) (R₁.sameCycle_of_fst_eq (hafst.trans (congrArg p₁ hk_prev.symm)))
              · have hwi := (hsymm_path₁ w i).mp hi
                have hi_eq : i = i_prev := Fin.ext (by
                  have hval :=
                    congrArg Fin.val (hp₁_inj (hwfst.symm.trans (congrArg (fun z ↦ z.fst) hwi)))
                  simp only [Fin.val_succ] at hval; change i.1 = k.1 - 1; omega)
                rw [hi_eq] at hwi; exact hwlast hwi
              · have h1 := R₁.snd_of_eq_facePerm_inv h
                have := congrArg Fin.val (hp₁_inj (hwfst.symm.trans h1))
                simp only [Fin.val_castSucc] at this; omega
            have hstep_jump : rotP (glueDartInl M₂ p₁ p₂ e₁p.symm) =
                glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj (R₂.rot e₂p) := by
              change faceP (glueDartInl M₂ p₁ p₂ e₁p) = _
              rw [glueDartInl_path_eq_glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj i_prev]
              exact hface_inr e₂p.symm (fun j hj ↦ by
                have h1 := congrArg Fin.val (hp₂_inj (congrArg (fun z ↦ z.fst) hj))
                have h2 := congrArg Fin.val (hp₂_inj (congrArg (fun z ↦ z.snd) hj))
                simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega)
                (fun h ↦ by
                  have h1 := R₂.snd_of_eq_facePerm_inv h
                  have := congrArg Fin.val (hp₂_inj h1)
                  simp only [Fin.val_succ, i_prev] at this; omega)
            have hrot_ne : R₂.rot e₂p ≠ e₂p := by
              intro hfix
              have hsc := R₂.sameCycle_of_fst_eq
                (d₁ := e₂p) (d₂ := e₂n.symm) (congrArg p₂ (hk_prev.trans hk_next.symm))
              obtain ⟨r, hr⟩ := hsc.exists_nat_pow_eq
              have hfixn : ∀ t : ℕ, (R₂.rot ^ t) e₂p = e₂p := fun t ↦ by
                induction t with
                | zero => rfl
                | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
              rw [hfixn r] at hr
              have := congrArg Fin.val (hp₂_inj (congrArg (fun z ↦ z.snd) hr))
              simp only [Fin.val_castSucc, Fin.val_succ] at this
              change k.1 - 1 = k.1 + 1 at this; omega
            have hsc_jump : rotP.SameCycle (glueDartInl M₂ p₁ p₂ e₁p.symm)
                (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj (R₂.rot e₂p)) :=
              ⟨1, by simpa using hstep_jump⟩
            exact ha_reach.trans (hsc_jump.trans
              (hreach₂ _ ((R₂.fst_rot e₂p).trans (congrArg p₂ hk_prev)) hrot_ne))
          · have hbfst : b.1.fst = p₂ k :=
              glueInr_injective hp₁_inj (hd_fst.trans (glueInr_path p₁ hp₂_inj k).symm)
            exact hreach₂ b.1 hbfst (b.2 i_prev)
        · -- Case `k = m`: base vertex `.inl (p₁ m)`.
          have hk : k = (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).succ :=
            Fin.ext (by simp; omega)
          subst hk
          let e₁m := gluePathDart₁ hp₁_adj ⟨m - 1, by omega⟩
          let e₂m := gluePathDart₂ hp₂_adj ⟨m - 1, by omega⟩
          let d₂_in := R₂.facePerm⁻¹ e₂m
          let d₀ := glueDartInl M₂ p₁ p₂ e₁m.symm
          have hd₂_in_fst : d₂_in.symm.fst = p₂ (⟨m - 1, by omega⟩ : Fin m).succ :=
            R₂.snd_of_eq_facePerm_inv rfl
          have hreach₁ : ∀ z : M₁.Dart, z.fst = p₁ (⟨m - 1, by omega⟩ : Fin m).succ →
              rotP.SameCycle (glueDartInl M₂ p₁ p₂ z) d₀ := by
            intro z hzfst
            refine sameCycle_step_until R₁.rot rotP (glueDartInl M₂ p₁ p₂)
              (fun w ↦ w.fst = p₁ (⟨m - 1, by omega⟩ : Fin m).succ)
              (fun w hw ↦ (R₁.fst_rot w).trans hw)
              e₁m.symm (fun w hwfst hwne ↦ hrot_inl w (fun i hi ↦ ?_) (fun h ↦ ?_))
              hzfst (R₁.sameCycle_of_fst_eq hzfst)
            · have hwi := (hsymm_path₁ w i).mp hi
              have him : i = ⟨m - 1, by omega⟩ := Fin.ext (by
                have hval :=
                  congrArg Fin.val (hp₁_inj (hwfst.symm.trans (congrArg (fun z ↦ z.fst) hwi)))
                simp only [Fin.val_succ] at hval; change i.1 = m - 1; omega)
              rw [him] at hwi; exact hwne hwi
            · have h1 := R₁.snd_of_eq_facePerm_inv h
              have := congrArg Fin.val (hp₁_inj (hwfst.symm.trans h1))
              simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
          refine ⟨d₀, fun d hd_fst ↦ ?_⟩
          obtain ⟨z, rfl⟩ := e.surjective d
          rcases z with a | b
          · exact hreach₁ a.1 (Sum.inl.inj hd_fst)
          · have hbfst : b.1.fst = p₂ (⟨m - 1, by omega⟩ : Fin m).succ :=
              glueInr_injective hp₁_inj (hd_fst.trans
                (glueInr_path p₁ hp₂_inj (⟨m - 1, by omega⟩ : Fin m).succ).symm)
            have hb_reach : rotP.SameCycle (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj b.1)
                (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj d₂_in.symm) := by
              refine sameCycle_step_until_avoid R₂.rot rotP
                (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj)
                (fun w ↦ w.fst = p₂ (⟨m - 1, by omega⟩ : Fin m).succ)
                (fun w hw ↦ (R₂.fst_rot w).trans hw)
                d₂_in.symm e₂m (by change R₂.facePerm d₂_in = e₂m; simp [d₂_in])
                (fun w hwfst hwlast _ ↦ hrot_inr w (fun i hi ↦ ?_) (fun h ↦ hwlast
                  (by rw [← Dart.symm_symm w, h])))
                hbfst (b.2 ⟨m - 1, by omega⟩) (R₂.sameCycle_of_fst_eq (hbfst.trans hd₂_in_fst.symm))
              have hwi := (hsymm_path₂ w i).mp hi
              have := congrArg Fin.val (hp₂_inj (hwfst.symm.trans (congrArg (fun z ↦ z.fst) hwi)))
              simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
            have hstep_jump : rotP (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj d₂_in.symm) =
                glueDartInl M₂ p₁ p₂ (R₁.facePerm e₁m) := by
              change faceP (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj d₂_in) = _
              have h1 : e.symm (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj d₂_in) =
                  .inr ⟨d₂_in, h2ext.1⟩ := e.symm_apply_eq.mpr rfl
              change e (φ (e.symm (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj d₂_in))) = _
              rw [h1, show φ (.inr ⟨d₂_in, h2ext.1⟩) = _ from
                glueFacePermAux_inr_eq R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂]
              rfl
            have hsc_jump : rotP.SameCycle
                (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj d₂_in.symm)
                (glueDartInl M₂ p₁ p₂ (R₁.facePerm e₁m)) :=
              ⟨1, by simpa using hstep_jump⟩
            exact hb_reach.trans (hsc_jump.trans (hreach₁ _ (R₁.fst_facePerm e₁m)))
    · -- Case `u₁ ∉ Set.range p₁`: `rotP` matches `R₁.rot` on all darts out of `.inl u₁`.
      have hlift : ∀ d : (glueGraph M₁ M₂ p₁ p₂).Dart, d.fst = .inl u₁ →
          ∃ a : M₁.Dart, d = glueDartInl M₂ p₁ p₂ a ∧ a.fst = u₁ := fun d hd ↦ by
        obtain ⟨b, hb, hadj⟩ := glueGraph_adj_inl_of_notMem hmem (hd ▸ d.adj)
        exact ⟨⟨(u₁, b), hadj⟩, Dart.ext _ _ (Prod.ext hd hb), rfl⟩
      obtain ⟨a₀, hx_eq, ha₀⟩ := hlift x hv
      refine ⟨x, fun d hd ↦ ?_⟩
      obtain ⟨a, rfl, ha⟩ := hlift d hd
      rw [hx_eq]
      refine sameCycle_step_until R₁.rot rotP (glueDartInl M₂ p₁ p₂)
        (fun w ↦ w.fst = u₁) (fun w hw ↦ (R₁.fst_rot w).trans hw) a₀
        (fun w hwfst _ ↦ hrot_inl w (fun i hi ↦ ?_) (fun h ↦ ?_))
        ha (R₁.sameCycle_of_fst_eq (ha.trans ha₀.symm))
      · have hwi := (hsymm_path₁ w i).mp hi
        exact hmem ⟨i.succ, (congrArg (fun z ↦ z.fst) hwi).symm.trans hwfst⟩
      · have h1 := R₁.snd_of_eq_facePerm_inv h
        exact hmem ⟨⟨0, by omega⟩, h1.symm.trans hwfst⟩
  · -- Case `.inr u₂` (`u₂.1 ∉ Set.range p₂`): `rotP` matches `R₂.rot`.
    have hlift : ∀ d : (glueGraph M₁ M₂ p₁ p₂).Dart, d.fst = .inr u₂ →
        ∃ b : M₂.Dart, d = glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj b ∧ b.fst = u₂.1 :=
      fun d hd ↦ by
        have hadj : (glueGraph M₁ M₂ p₁ p₂).Adj (glueInr p₁ p₂ u₂.1) d.snd := by
          rw [glueInr_of_notMem p₁ p₂ u₂.2]; exact hd ▸ d.adj
        obtain ⟨b, hb, hM₂⟩ := glueGraph_adj_inr_of_notMem hp₂_inj u₂.2 hadj
        exact ⟨⟨(u₂.1, b), hM₂⟩,
          Dart.ext _ _ (Prod.ext (hd.trans (glueInr_of_notMem p₁ p₂ u₂.2).symm) hb), rfl⟩
    obtain ⟨b₀, hx_eq, hb₀⟩ := hlift x hv
    refine ⟨x, fun d hd ↦ ?_⟩
    obtain ⟨b, rfl, hb⟩ := hlift d hd
    rw [hx_eq]
    refine sameCycle_step_until R₂.rot rotP (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj)
      (fun w ↦ w.fst = u₂.1) (fun w hw ↦ (R₂.fst_rot w).trans hw) b₀
      (fun w hwfst _ ↦ hrot_inr w (fun i hi ↦ ?_) (fun h ↦ ?_))
      hb (R₂.sameCycle_of_fst_eq (hb.trans hb₀.symm))
    · have hwi := (hsymm_path₂ w i).mp hi
      exact u₂.2 ⟨i.castSucc, (congrArg (fun z ↦ z.fst) hwi).symm.trans hwfst⟩
    · have h1 := R₂.snd_of_eq_facePerm_inv h
      exact u₂.2 ⟨(⟨m - 1, by omega⟩ : Fin m).succ, h1.symm.trans hwfst⟩

lemma glueRot_facePerm_eq [Finite U₁] [Finite U₂]
    {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (R₁ : M₁.RotationScheme) (R₂ : M₂.RotationScheme)
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂} (hm : 1 ≤ m)
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hface₁ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₁.facePerm (gluePathDart₁ hp₁_adj i) = gluePathDart₁ hp₁_adj ⟨i.1 + 1, hi⟩)
    (hface₂ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₂.facePerm (gluePathDart₂ hp₂_adj ⟨i.1 + 1, hi⟩) = gluePathDart₂ hp₂_adj i) :
    (glueRot R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂).facePerm =
      (glueDartEquiv hp₁_inj hp₂_inj hp₁_adj hp₂_adj).permCongr
        (glueFacePermAux R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂) := by
  refine Equiv.ext fun d ↦ ?_
  rw [RotationScheme.facePerm_apply]
  unfold glueRot
  simp only [Equiv.Perm.mul_apply, dartSymmPerm_apply, Dart.symm_symm]

/-- `glueRot.facePerm` agrees with `R₁.facePerm` on every dart of `M₁` with head outside
`Set.range p₁`. -/
lemma glueRot_facePerm_inl_of_snd_notMem [Finite U₁] [Finite U₂]
    {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (R₁ : M₁.RotationScheme) (R₂ : M₂.RotationScheme)
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂} (hm : 1 ≤ m)
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hface₁ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₁.facePerm (gluePathDart₁ hp₁_adj i) = gluePathDart₁ hp₁_adj ⟨i.1 + 1, hi⟩)
    (hface₂ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₂.facePerm (gluePathDart₂ hp₂_adj ⟨i.1 + 1, hi⟩) = gluePathDart₂ hp₂_adj i)
    {d : M₁.Dart} (hd : d.snd ∉ Set.range p₁) :
    (glueRot R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂).facePerm
        (glueDartInl M₂ p₁ p₂ d) =
      glueDartInl M₂ p₁ p₂ (R₁.facePerm d) := by
  classical
  rw [glueRot_facePerm_eq]
  have hd_ext : ∀ i : Fin m, d ≠ gluePathDart₁ hp₁_adj i := fun i hi ↦
    hd ⟨i.succ, (congrArg (fun z ↦ z.snd) hi).symm⟩
  have hd_ne_in : d ≠ R₁.facePerm⁻¹ (gluePathDart₁ hp₁_adj ⟨0, hm⟩) := fun h ↦
    hd ⟨⟨0, by omega⟩, (R₁.snd_of_eq_facePerm_inv h).symm⟩
  let e := glueDartEquiv hp₁_inj hp₂_inj hp₁_adj hp₂_adj
  have h1 : e.symm (glueDartInl M₂ p₁ p₂ d) = .inl ⟨d, hd_ext⟩ := e.symm_apply_eq.mpr rfl
  change e (glueFacePermAux R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
    (e.symm (glueDartInl M₂ p₁ p₂ d))) = _
  rw [h1, glueFacePermAux_inl_ne R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
    ⟨d, hd_ext⟩ hd_ne_in]
  rfl

/-- `glueRot.facePerm` agrees with `R₂.facePerm` on every dart of `M₂` with head outside
`Set.range p₂`. -/
lemma glueRot_facePerm_inr_of_snd_notMem [Finite U₁] [Finite U₂]
    {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (R₁ : M₁.RotationScheme) (R₂ : M₂.RotationScheme)
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂} (hm : 1 ≤ m)
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hface₁ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₁.facePerm (gluePathDart₁ hp₁_adj i) = gluePathDart₁ hp₁_adj ⟨i.1 + 1, hi⟩)
    (hface₂ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₂.facePerm (gluePathDart₂ hp₂_adj ⟨i.1 + 1, hi⟩) = gluePathDart₂ hp₂_adj i)
    {d : M₂.Dart} (hd : d.snd ∉ Set.range p₂) :
    (glueRot R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂).facePerm
        (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj d) =
      glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj (R₂.facePerm d) := by
  classical
  rw [glueRot_facePerm_eq]
  have hd_ext : ∀ i : Fin m, d ≠ gluePathDart₂ hp₂_adj i := fun i hi ↦
    hd ⟨i.castSucc, (congrArg (fun z ↦ z.snd) hi).symm⟩
  have hd_ne_in : d ≠ R₂.facePerm⁻¹ (gluePathDart₂ hp₂_adj ⟨m - 1, by omega⟩) := fun h ↦
    hd ⟨(⟨m - 1, by omega⟩ : Fin m).succ, (R₂.snd_of_eq_facePerm_inv h).symm⟩
  let e := glueDartEquiv hp₁_inj hp₂_inj hp₁_adj hp₂_adj
  have h1 : e.symm (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj d) = .inr ⟨d, hd_ext⟩ :=
    e.symm_apply_eq.mpr rfl
  change e (glueFacePermAux R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
    (e.symm (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj d))) = _
  rw [h1, glueFacePermAux_inr_ne R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
    ⟨d, hd_ext⟩ hd_ne_in]
  rfl

/-- `glueRot.rot` agrees with `R₁.rot` at vertices of `U₁` outside `Set.range p₁`. -/
lemma glueRot_rot_inl_of_notMem [Finite U₁] [Finite U₂]
    {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (R₁ : M₁.RotationScheme) (R₂ : M₂.RotationScheme)
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂} (hm : 1 ≤ m)
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hface₁ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₁.facePerm (gluePathDart₁ hp₁_adj i) = gluePathDart₁ hp₁_adj ⟨i.1 + 1, hi⟩)
    (hface₂ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₂.facePerm (gluePathDart₂ hp₂_adj ⟨i.1 + 1, hi⟩) = gluePathDart₂ hp₂_adj i)
    {d : M₁.Dart} (hd : d.fst ∉ Set.range p₁) :
    (glueRot R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂).rot
        (glueDartInl M₂ p₁ p₂ d) =
      glueDartInl M₂ p₁ p₂ (R₁.rot d) := by
  have hfp := glueRot_facePerm_inl_of_snd_notMem R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj
    hface₁ hface₂ (d := d.symm) hd
  rw [RotationScheme.facePerm_apply, RotationScheme.facePerm_apply, Dart.symm_symm] at hfp
  exact hfp

/-- `glueRot.rot` agrees with `R₂.rot` at vertices of `U₂` outside `Set.range p₂`. -/
lemma glueRot_rot_inr_of_notMem [Finite U₁] [Finite U₂]
    {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (R₁ : M₁.RotationScheme) (R₂ : M₂.RotationScheme)
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂} (hm : 1 ≤ m)
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hface₁ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₁.facePerm (gluePathDart₁ hp₁_adj i) = gluePathDart₁ hp₁_adj ⟨i.1 + 1, hi⟩)
    (hface₂ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₂.facePerm (gluePathDart₂ hp₂_adj ⟨i.1 + 1, hi⟩) = gluePathDart₂ hp₂_adj i)
    {d : M₂.Dart} (hd : d.fst ∉ Set.range p₂) :
    (glueRot R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂).rot
        (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj d) =
      glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj (R₂.rot d) := by
  have hfp := glueRot_facePerm_inr_of_snd_notMem R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj
    hface₁ hface₂ (d := d.symm) hd
  rw [RotationScheme.facePerm_apply, RotationScheme.facePerm_apply, Dart.symm_symm] at hfp
  exact hfp

/-- Exact `glueRot.rot` at an interior glued vertex `p₁ k` (`0 < k < m`) on all 4 dart types. -/
lemma glueRot_rot_path_interior [Finite U₁] [Finite U₂]
    {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (R₁ : M₁.RotationScheme) (R₂ : M₂.RotationScheme)
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂} (hm : 1 ≤ m)
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hface₁ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₁.facePerm (gluePathDart₁ hp₁_adj i) = gluePathDart₁ hp₁_adj ⟨i.1 + 1, hi⟩)
    (hface₂ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₂.facePerm (gluePathDart₂ hp₂_adj ⟨i.1 + 1, hi⟩) = gluePathDart₂ hp₂_adj i)
    (k : Fin (m + 1)) (hk0 : 0 < k.1) (hkm : k.1 < m) :
    let Rg := glueRot R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
    let i_prev : Fin m := ⟨k.1 - 1, by omega⟩
    let i_next : Fin m := ⟨k.1, hkm⟩
    (∀ d : M₁.Dart, d.fst = p₁ k → d ≠ (gluePathDart₁ hp₁_adj i_prev).symm →
      Rg.rot (glueDartInl M₂ p₁ p₂ d) = glueDartInl M₂ p₁ p₂ (R₁.rot d)) ∧
    Rg.rot (glueDartInl M₂ p₁ p₂ (gluePathDart₁ hp₁_adj i_prev).symm) =
      glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj (R₂.rot (gluePathDart₂ hp₂_adj i_prev)) ∧
    (∀ d : M₂.Dart, d.fst = p₂ k → d ≠ (gluePathDart₂ hp₂_adj i_next).symm →
      Rg.rot (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj d) =
        glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj (R₂.rot d)) ∧
    Rg.rot (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj (gluePathDart₂ hp₂_adj i_next).symm) =
      glueDartInl M₂ p₁ p₂ (R₁.rot (gluePathDart₁ hp₁_adj i_next)) := by
  classical
  intro Rg i_prev i_next
  let e := glueDartEquiv hp₁_inj hp₂_inj hp₁_adj hp₂_adj
  let φ := glueFacePermAux R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
  have hfp_eq := glueRot_facePerm_eq R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
  have hrot_eq_fp : ∀ d : (glueGraph M₁ M₂ p₁ p₂).Dart, Rg.rot d = e (φ (e.symm d.symm)) :=
    fun d ↦ by
      have h := congrArg (fun f ↦ f d.symm) hfp_eq
      rw [RotationScheme.facePerm_apply, Dart.symm_symm] at h
      exact h
  refine ⟨fun d hdfst hdne ↦ ?_, ?_, fun d hdfst hdne ↦ ?_, ?_⟩
  · rw [hrot_eq_fp]
    have hd_ext : ∀ i : Fin m, d.symm ≠ gluePathDart₁ hp₁_adj i := fun i hi ↦ by
      have hdi : d = (gluePathDart₁ hp₁_adj i).symm := by rw [← Dart.symm_symm d, hi]
      have hi_eq : i = i_prev := Fin.ext (by
        have hv := congrArg Fin.val (hp₁_inj (hdfst.symm.trans (congrArg (fun z ↦ z.fst) hdi)))
        simp [i_prev] at hv ⊢; omega)
      exact hdne (hi_eq ▸ hdi)
    have hd_ne_in : d.symm ≠ R₁.facePerm⁻¹ (gluePathDart₁ hp₁_adj ⟨0, hm⟩) := fun h ↦ by
      have h1 := R₁.snd_of_eq_facePerm_inv h
      have := congrArg Fin.val (hp₁_inj (hdfst.symm.trans h1))
      simp only [Fin.val_castSucc] at this; omega
    have hs : e.symm (glueDartInl M₂ p₁ p₂ d).symm = .inl ⟨d.symm, hd_ext⟩ :=
      e.symm_apply_eq.mpr rfl
    rw [hs, show φ (.inl ⟨d.symm, hd_ext⟩) = _ from
      glueFacePermAux_inl_ne R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
        ⟨d.symm, hd_ext⟩ hd_ne_in]
    rfl
  · rw [hrot_eq_fp]
    have hsym : (glueDartInl M₂ p₁ p₂ (gluePathDart₁ hp₁_adj i_prev).symm).symm =
        glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj (gluePathDart₂ hp₂_adj i_prev).symm := by
      exact glueDartInl_path_eq_glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj i_prev
    rw [hsym]
    have hd_ext : ∀ i : Fin m, (gluePathDart₂ hp₂_adj i_prev).symm ≠ gluePathDart₂ hp₂_adj i :=
      fun i hi ↦ by
        have h1 := congrArg Fin.val (hp₂_inj (congrArg (fun z ↦ z.fst) hi))
        have h2 := congrArg Fin.val (hp₂_inj (congrArg (fun z ↦ z.snd) hi))
        simp at h1 h2; omega
    have hd_ne_in : (gluePathDart₂ hp₂_adj i_prev).symm ≠
        R₂.facePerm⁻¹ (gluePathDart₂ hp₂_adj ⟨m - 1, by omega⟩) := fun h ↦ by
      have h1 := R₂.snd_of_eq_facePerm_inv h
      have := congrArg Fin.val (hp₂_inj h1)
      simp only [Fin.val_succ, i_prev] at this; omega
    have hs : e.symm (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj
        (gluePathDart₂ hp₂_adj i_prev).symm) = .inr ⟨(gluePathDart₂ hp₂_adj i_prev).symm, hd_ext⟩ :=
      e.symm_apply_eq.mpr rfl
    rw [hs, show φ (.inr ⟨(gluePathDart₂ hp₂_adj i_prev).symm, hd_ext⟩) = _ from
      glueFacePermAux_inr_ne R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
        ⟨(gluePathDart₂ hp₂_adj i_prev).symm, hd_ext⟩ hd_ne_in]
    rfl
  · rw [hrot_eq_fp]
    have hd_ext : ∀ i : Fin m, d.symm ≠ gluePathDart₂ hp₂_adj i := fun i hi ↦ by
      have hdi : d = (gluePathDart₂ hp₂_adj i).symm := by rw [← Dart.symm_symm d, hi]
      have hi_eq : i = i_next := Fin.ext (by
        have hv := congrArg Fin.val (hp₂_inj (hdfst.symm.trans (congrArg (fun z ↦ z.fst) hdi)))
        simp [i_next] at hv ⊢; omega)
      exact hdne (hi_eq ▸ hdi)
    have hd_ne_in : d.symm ≠ R₂.facePerm⁻¹ (gluePathDart₂ hp₂_adj ⟨m - 1, by omega⟩) := fun h ↦ by
      have h1 := R₂.snd_of_eq_facePerm_inv h
      have := congrArg Fin.val (hp₂_inj (hdfst.symm.trans h1))
      simp only [Fin.val_succ] at this; omega
    have hs : e.symm (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj d).symm =
        .inr ⟨d.symm, hd_ext⟩ := e.symm_apply_eq.mpr rfl
    rw [hs, show φ (.inr ⟨d.symm, hd_ext⟩) = _ from
      glueFacePermAux_inr_ne R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
        ⟨d.symm, hd_ext⟩ hd_ne_in]
    rfl
  · rw [hrot_eq_fp]
    have hsym : (glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj
        (gluePathDart₂ hp₂_adj i_next).symm).symm =
        glueDartInl M₂ p₁ p₂ (gluePathDart₁ hp₁_adj i_next).symm := by
      exact (glueDartInl_path_symm_eq_glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj i_next).symm
    rw [hsym]
    have hd_ext : ∀ i : Fin m, (gluePathDart₁ hp₁_adj i_next).symm ≠ gluePathDart₁ hp₁_adj i :=
      fun i hi ↦ by
        have h1 := congrArg Fin.val (hp₁_inj (congrArg (fun z ↦ z.fst) hi))
        have h2 := congrArg Fin.val (hp₁_inj (congrArg (fun z ↦ z.snd) hi))
        simp at h1 h2; omega
    have hd_ne_in : (gluePathDart₁ hp₁_adj i_next).symm ≠
        R₁.facePerm⁻¹ (gluePathDart₁ hp₁_adj ⟨0, hm⟩) := fun h ↦ by
      have h1 := R₁.snd_of_eq_facePerm_inv h
      have := congrArg Fin.val (hp₁_inj h1)
      simp only [Fin.val_castSucc, i_next] at this; omega
    have hs : e.symm (glueDartInl M₂ p₁ p₂ (gluePathDart₁ hp₁_adj i_next).symm) =
        .inl ⟨(gluePathDart₁ hp₁_adj i_next).symm, hd_ext⟩ :=
      e.symm_apply_eq.mpr rfl
    rw [hs, show φ (.inl ⟨(gluePathDart₁ hp₁_adj i_next).symm, hd_ext⟩) = _ from
      glueFacePermAux_inl_ne R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
        ⟨(gluePathDart₁ hp₁_adj i_next).symm, hd_ext⟩ hd_ne_in]
    rfl


end FacialGlue

end SimpleGraph
