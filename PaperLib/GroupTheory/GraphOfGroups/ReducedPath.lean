module

public import PaperLib.GroupTheory.GraphOfGroups.NormalForm
public import TauCeti.GroupTheory.GraphOfGroups.NormalForm

/-!
# Alternating Words, Serre's Reduced Path Theorem, and Subgroup Injectivity

For an arbitrary graph of groups `𝔸 : GraphOfGroups.{u, v, w, x} Γ` over a Serre graph `Γ`
(allowing loops, parallel edges, disconnected graphs, and arbitrary universes), this module
develops Serre's intrinsic notion of reduced alternating `𝔸`-words, proves Serre's Reduced Path
Theorem across any family of normalized right-coset transversals, and deduces injectivity of edge
group homomorphisms into `π₁(𝔸, a)` (building on `π₁.vertexHom_injective` from
`TauCeti.GroupTheory.GraphOfGroups.NormalForm`) together with the edge amalgamation intersection
formula.

* **Alternating words and intrinsic reducedness (`Word`, `Word.IsReduced`)**: Every `𝔸`-path
  between vertices is homotopic to a reduced alternating `𝔸`-word (`exists_isReduced_homotopic`,
  `exists_isReduced_homotopic_of_word`).
* **Serre's Reduced Path Theorem (`Word.IsReduced.darts_toNormalWord`,
  `Word.IsReduced.not_homotopic_ofVertex`, `Word.IsReduced.mk_toPath_ne_one`)**: For any family of
  normalized right-coset transversals `hS : 𝔸.IsRightTransversal S` and any reduced alternating word
  `w`, Higgins's normal form `hS.toNormalWord w.toPath` traverses the exact same ordered sequence of
  darts `w.darts`. Consequently, no closed reduced word of positive dart length is homotopic to a
  single vertex element or the empty path, and `[w] ≠ 1` in `π₁(𝔸, a)`.
* **Subgroup injectivity and amalgamation intersection (`π₁.edgeHom_injective`,
  `π₁.inf_range_vertexHom_cons_dart`)**: Conjugated edge homomorphisms inject into `π₁(𝔸, a)` (using
  `π₁.vertexHom_injective` from `TauCeti` and `π₁.conjPathEquiv` from `FundamentalGroupoid`), and
  `(vertexHom p).range ⊓ (vertexHom (p.cons (.dart (Γ.dart e)))).range = (edgeHom e p).range`.

## Main declarations

* `TauCeti.GraphOfGroups.Word`, `Word.dartLength`, `Word.darts`, `Word.toGraphPath`, `Word.toPath`,
  `Word.IsReduced`, `Word.exists_isReduced_homotopic_of_word`, `Word.exists_isReduced_homotopic`
* `TauCeti.GraphOfGroups.Word.IsReduced.darts_toNormalWord`,
  `Word.IsReduced.dartLength_toNormalWord`, `Word.IsReduced.not_homotopic_ofVertex`,
  `Word.IsReduced.not_homotopic_nil`, `Word.IsReduced.mk_toPath_ne_one`
* `TauCeti.GraphOfGroups.π₁.edgeHom`, `π₁.edgeHom_injective`,
  `π₁.edgeHom_eq_vertexHom_tgt_comp_ω`, `π₁.inf_range_vertexHom_dart`,
  `π₁.inf_range_vertexHom_cons_dart`
* `TauCeti.GraphOfGroups.exists_nontrivial_word_isReduced`,
  `TauCeti.GraphOfGroups.exists_nontrivial_word_not_isReduced`
-/

@[expose] public section

universe u v w x

namespace TauCeti.GraphOfGroups

/-! ### Alternating words and Serre's intrinsic reducedness -/

section AlternatingWords

variable {Γ : SerreGraph.{u, v}}

/-- Alternating `𝔸`-words `g₀ · e₁ · g₁ · … · e_k · g_k` between vertices of `Γ`. -/
inductive Word (𝔸 : GraphOfGroups.{u, v, w, x} Γ) : Γ.V → Γ.V → Type (max u v w)
  /-- A zero-dart word consisting of a single vertex-group element. -/
  | single {a : Γ.V} (g : 𝔸.vertexGroup a) : Word 𝔸 a a
  /-- Prepend a vertex-group element `g` and a quiver arrow `e : a ⟶ b` to an alternating word. -/
  | cons {a b c : Γ.V} (g : 𝔸.vertexGroup a) (e : a ⟶ b) (w : Word 𝔸 b c) : Word 𝔸 a c

namespace Word

variable {𝔸 : GraphOfGroups.{u, v, w, x} Γ}

private theorem ofVertex_eq_nil_cons {a : Γ.V} (g : 𝔸.vertexGroup a) :
    Path.ofVertex g = (Quiver.Path.nil : 𝔸.Path ⟨a⟩ ⟨a⟩).cons (.vertex g) := by
  simpa only [Quiver.Path.nil_comp] using Path.comp_ofVertex (Quiver.Path.nil : 𝔸.Path ⟨a⟩ ⟨a⟩) g

private theorem ofDart_eq_nil_cons {a b : Γ.V} (e : a ⟶ b) :
    Path.ofDart e = (Quiver.Path.nil : 𝔸.Path ⟨a⟩ ⟨a⟩).cons (.dart e) := by
  simpa only [Quiver.Path.nil_comp] using Path.comp_ofDart (Quiver.Path.nil : 𝔸.Path ⟨a⟩ ⟨a⟩) e

private theorem ofVertex_comp_ofVertex_homotopic {a : Γ.V} (g h : 𝔸.vertexGroup a) :
    Path.Homotopic ((Path.ofVertex (𝔸 := 𝔸) g).comp (Path.ofVertex h)) (Path.ofVertex (g * h)) := by
  rw [Path.comp_ofVertex, ofVertex_eq_nil_cons g, ofVertex_eq_nil_cons (g * h)]
  exact Path.Homotopic.mul .nil g h

private theorem ofVertex_one_homotopic_nil {a : Γ.V} :
    Path.Homotopic (Path.ofVertex (1 : 𝔸.vertexGroup a)) .nil := by
  rw [ofVertex_eq_nil_cons]; exact Path.Homotopic.one .nil

/-- The number of darts in an alternating `𝔸`-word. -/
def dartLength : ∀ {a b : Γ.V}, Word 𝔸 a b → ℕ
  | _, _, .single _ => 0
  | _, _, .cons _ _ w => w.dartLength + 1

/-- A single-vertex alternating word has dart length `0`. -/
@[simp, grind =] theorem dartLength_single {a : Γ.V} (g : 𝔸.vertexGroup a) :
    (Word.single (𝔸 := 𝔸) g).dartLength = 0 := (rfl)

/-- Prepending a vertex element and dart increases the dart length by `1`. -/
@[simp, grind =] theorem dartLength_cons {a b c : Γ.V} (g : 𝔸.vertexGroup a) (e : a ⟶ b)
    (w : Word 𝔸 b c) : (Word.cons g e w).dartLength = w.dartLength + 1 := (rfl)

/-- The ordered list of darts traversed by an alternating `𝔸`-word. -/
def darts : ∀ {a b : Γ.V}, Word 𝔸 a b → List Γ.E
  | _, _, .single _ => []
  | _, _, .cons _ e w => e.1 :: w.darts

/-- A single-vertex alternating word traverses the empty dart list. -/
@[simp, grind =] theorem darts_single {a : Γ.V} (g : 𝔸.vertexGroup a) :
    (Word.single (𝔸 := 𝔸) g).darts = [] := (rfl)

/-- Prepending a vertex element and dart prepends `e.1` to the dart list. -/
@[simp, grind =] theorem darts_cons {a b c : Γ.V} (g : 𝔸.vertexGroup a) (e : a ⟶ b)
    (w : Word 𝔸 b c) : (Word.cons g e w).darts = e.1 :: w.darts := (rfl)

/-- The length of the dart list `w.darts` equals `w.dartLength`. -/
@[simp] theorem darts_length_eq_dartLength {a b : Γ.V} (w : Word 𝔸 a b) :
    w.darts.length = w.dartLength := by
  induction w with | single _ => rfl | cons _ _ _ ih => simp [ih]

/-- The underlying Serre-graph path of an alternating `𝔸`-word. -/
def toGraphPath : ∀ {a b : Γ.V}, Word 𝔸 a b → Γ.Path a b
  | _, _, .single _ => .nil
  | _, _, .cons _ e w => e.toPath.comp w.toGraphPath

/-- The underlying Serre-graph path of a single-vertex word is empty. -/
@[simp] theorem toGraphPath_single {a : Γ.V} (g : 𝔸.vertexGroup a) :
    (Word.single (𝔸 := 𝔸) g).toGraphPath = .nil := (rfl)

/-- The underlying Serre-graph path of `Word.cons g e w` prepends `e.toPath` to `w.toGraphPath`. -/
@[simp] theorem toGraphPath_cons {a b c : Γ.V} (g : 𝔸.vertexGroup a) (e : a ⟶ b) (w : Word 𝔸 b c) :
    (Word.cons g e w).toGraphPath = e.toPath.comp w.toGraphPath := (rfl)

/-- The dart list of `w.toGraphPath` coincides with `w.darts`. -/
@[simp] theorem darts_toGraphPath {a b : Γ.V} (w : Word 𝔸 a b) :
    SerreGraph.Path.darts Γ w.toGraphPath = w.darts := by
  induction w with | single _ => simp | cons _ _ _ ih => simp [ih]

/-- The `𝔸`-path read off an alternating `𝔸`-word. -/
def toPath : ∀ {a b : Γ.V}, Word 𝔸 a b → 𝔸.Path ⟨a⟩ ⟨b⟩
  | _, _, .single g => Path.ofVertex g
  | _, _, .cons g e w => ((Path.ofVertex g).comp (Path.ofDart e)).comp w.toPath

/-- The `𝔸`-path of a single-vertex word `Word.single g` is `Path.ofVertex g`. -/
@[simp, grind =] theorem toPath_single {a : Γ.V} (g : 𝔸.vertexGroup a) :
    (Word.single (𝔸 := 𝔸) g).toPath = Path.ofVertex g := (rfl)

/-- The `𝔸`-path of `Word.cons g e w` concatenates `g`, `e`, and `w.toPath`. -/
@[simp, grind =] theorem toPath_cons {a b c : Γ.V} (g : 𝔸.vertexGroup a) (e : a ⟶ b)
    (w : Word 𝔸 b c) :
    (Word.cons g e w).toPath = ((Path.ofVertex g).comp (Path.ofDart e)).comp w.toPath := (rfl)

/-- Serre's intrinsic (transversal-free) reducedness condition on alternating `𝔸`-words: no
consecutive pair `e₁, g₂, e₂` with `e₂.1 = Γ.rev e₁.1` has `g₂ ∈ (𝔸.ωHom e₁).range`. -/
def IsReduced : ∀ {a b : Γ.V}, Word 𝔸 a b → Prop
  | _, _, .single _ => True
  | _, _, .cons _ _ (.single _) => True
  | _, _, .cons _ e₁ (.cons g₂ e₂ w) =>
      (e₂.1 = Γ.rev e₁.1 → g₂ ∉ (𝔸.ωHom e₁).range) ∧ IsReduced (.cons g₂ e₂ w)

/-- Every single-vertex alternating word is reduced. -/
@[simp] theorem isReduced_single {a : Γ.V} (g : 𝔸.vertexGroup a) :
    (Word.single (𝔸 := 𝔸) g).IsReduced := True.intro

/-- Every length-`1` alternating word is reduced. -/
@[simp] theorem isReduced_cons_single {a b : Γ.V} (g₁ : 𝔸.vertexGroup a) (e : a ⟶ b)
    (g₂ : 𝔸.vertexGroup b) : (Word.cons g₁ e (.single g₂)).IsReduced := True.intro

/-- Reducedness of `Word.cons g₁ e₁ (.cons g₂ e₂ w)` holds iff there is no pinch at `(e₁, g₂, e₂)`
and the tail `Word.cons g₂ e₂ w` is reduced. -/
@[simp, grind =] theorem isReduced_cons_cons {a b c d : Γ.V} (g₁ : 𝔸.vertexGroup a) (e₁ : a ⟶ b)
    (g₂ : 𝔸.vertexGroup b) (e₂ : b ⟶ c) (w : Word 𝔸 c d) :
    (Word.cons g₁ e₁ (.cons g₂ e₂ w)).IsReduced ↔
      (e₂.1 = Γ.rev e₁.1 → g₂ ∉ (𝔸.ωHom e₁).range) ∧ (Word.cons g₂ e₂ w).IsReduced := Iff.rfl

private def mulRight : ∀ {a b : Γ.V}, Word 𝔸 a b → 𝔸.vertexGroup b → Word 𝔸 a b
  | _, _, .single g, h => .single (g * h)
  | _, _, .cons g e w, h => .cons g e (mulRight w h)

private theorem toPath_mulRight_homotopic {a b : Γ.V} (w : Word 𝔸 a b) (h : 𝔸.vertexGroup b) :
    Path.Homotopic (mulRight w h).toPath (w.toPath.cons (.vertex h)) := by
  induction w with
  | single g =>
    rw [mulRight, toPath_single, toPath_single, ← Path.comp_ofVertex]
    exact (ofVertex_comp_ofVertex_homotopic g h).symm
  | cons g e w ih =>
    rw [mulRight, toPath_cons, toPath_cons, ← Quiver.Path.comp_cons]
    exact (ih h).comp_left ((Path.ofVertex g).comp (Path.ofDart e))

private def snocDart : ∀ {a b c : Γ.V}, Word 𝔸 a b → (b ⟶ c) → Word 𝔸 a c
  | _, _, _, .single g, e => .cons g e (.single 1)
  | _, _, _, .cons g f w, e => .cons g f (snocDart w e)

private theorem toPath_snocDart_homotopic {a b c : Γ.V} (w : Word 𝔸 a b) (e : b ⟶ c) :
    Path.Homotopic (snocDart w e).toPath (w.toPath.cons (.dart e)) := by
  induction w with
  | single g =>
    rw [snocDart, toPath_cons, toPath_single, Path.comp_ofDart, Path.comp_ofVertex]
    exact Path.Homotopic.one _
  | cons g f w ih =>
    rw [snocDart, toPath_cons, toPath_cons, ← Quiver.Path.comp_cons]
    exact (ih e).comp_left ((Path.ofVertex g).comp (Path.ofDart f))

private def ofPathAux {a : Γ.V} : ∀ {y : 𝔸.LetterVertex}, 𝔸.Path ⟨a⟩ y → Word 𝔸 a y.as
  | _, .nil => .single 1
  | _, .cons p (.vertex h) => mulRight (ofPathAux p) h
  | _, .cons p (.dart e) => snocDart (ofPathAux p) e

private theorem toPath_ofPathAux_homotopic {a : Γ.V} :
    ∀ {y : 𝔸.LetterVertex} (p : 𝔸.Path ⟨a⟩ y),
      Path.Homotopic (ofPathAux p).toPath (show 𝔸.Path ⟨a⟩ ⟨y.as⟩ from p)
  | _, .nil => by rw [ofPathAux, toPath_single]; exact ofVertex_one_homotopic_nil
  | _, .cons p (.vertex h) =>
    (toPath_mulRight_homotopic (ofPathAux p) h).trans ((toPath_ofPathAux_homotopic p).cons _)
  | _, .cons p (.dart e) =>
    (toPath_snocDart_homotopic (ofPathAux p) e).trans ((toPath_ofPathAux_homotopic p).cons _)

private def mulLeft {a b : Γ.V} (h : 𝔸.vertexGroup a) : Word 𝔸 a b → Word 𝔸 a b
  | .single g => .single (h * g)
  | .cons g e w => .cons (h * g) e w

private theorem dartLength_mulLeft {a b : Γ.V} (h : 𝔸.vertexGroup a) (w : Word 𝔸 a b) :
    (mulLeft h w).dartLength = w.dartLength := by cases w <;> rfl

private theorem toPath_mulLeft_homotopic {a b : Γ.V} (h : 𝔸.vertexGroup a) (w : Word 𝔸 a b) :
    Path.Homotopic (mulLeft h w).toPath ((Path.ofVertex h).comp w.toPath) := by
  cases w with
  | single g => exact (ofVertex_comp_ofVertex_homotopic h g).symm
  | cons g e w =>
    rw [mulLeft, toPath_cons, toPath_cons, ← Quiver.Path.comp_assoc, ← Quiver.Path.comp_assoc]
    exact (((ofVertex_comp_ofVertex_homotopic h g).symm).comp_right (Path.ofDart e)).comp_right
      w.toPath

private theorem pinch_homotopic {a b : Γ.V} (g₁ : 𝔸.vertexGroup a) (e₁ : a ⟶ b)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e₁.1)) :
    Path.Homotopic
      (((Path.ofVertex g₁).comp (Path.ofDart e₁)).comp
        ((Path.ofVertex (𝔸.ωHom e₁ c)).comp (Path.ofDart (Quiver.reverse e₁))))
      (Path.ofVertex (g₁ * 𝔸.αHom e₁ c)) := by
  rw [← Quiver.Path.comp_assoc, Path.comp_ofDart, Path.comp_ofVertex, Path.comp_ofDart]
  refine ((Path.Homotopic.dart_omegaHom e₁ c (Path.ofVertex g₁)).cons
    (.dart (Quiver.reverse e₁))).trans ((Path.Homotopic.dart_reverse _ e₁).trans ?_)
  rw [← Path.comp_ofVertex]; exact ofVertex_comp_ofVertex_homotopic g₁ (𝔸.αHom e₁ c)

/-- Every alternating `𝔸`-word is homotopic to a reduced alternating `𝔸`-word of no greater dart
length. -/
theorem exists_isReduced_homotopic_of_word {a b : Γ.V} (w : Word 𝔸 a b) :
    ∃ w' : Word 𝔸 a b,
      w'.IsReduced ∧ w'.dartLength ≤ w.dartLength ∧ Path.Homotopic w.toPath w'.toPath := by
  classical
  suffices ∀ n : ℕ, ∀ {a b : Γ.V} (w : Word 𝔸 a b), w.dartLength ≤ n →
      ∃ w' : Word 𝔸 a b, w'.IsReduced ∧ w'.dartLength ≤ w.dartLength ∧
        Path.Homotopic w.toPath w'.toPath from this w.dartLength w le_rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b w hlen
    cases w with
    | single g => exact ⟨.single g, True.intro, le_rfl, .refl _⟩
    | cons g₁ e₁ w₁ =>
      obtain ⟨u, hu_red, hu_len, hu_hom⟩ := ih w₁.dartLength (Nat.lt_of_succ_le hlen) w₁ le_rfl
      have hcons_hom : Path.Homotopic (Word.cons g₁ e₁ w₁).toPath (Word.cons g₁ e₁ u).toPath :=
        hu_hom.comp_left _
      cases u with
      | single g₂ => exact ⟨.cons g₁ e₁ (.single g₂), True.intro, by simp, hcons_hom⟩
      | @cons _ c _ g₂ e₂ u₂ =>
        by_cases hpinch : e₂.1 = Γ.rev e₁.1 ∧ g₂ ∈ (𝔸.ωHom e₁).range
        · rcases hpinch with ⟨hrev, c₀, rfl⟩
          have hc : a = c := by rw [← e₂.2.2, hrev, Γ.tgt_rev, e₁.2.1]
          subst hc
          obtain rfl : e₂ = Quiver.reverse e₁ := Subtype.ext (hrev.trans (Γ.reverse_val e₁).symm)
          let wp : Word 𝔸 a b := mulLeft (g₁ * 𝔸.αHom e₁ c₀) u₂
          have hp_len : wp.dartLength < n := by
            simp only [dartLength_cons] at hlen hu_len; dsimp [wp]; rw [dartLength_mulLeft]; omega
          obtain ⟨w'', hw''_red, hw''_len, hw''_hom⟩ := ih wp.dartLength hp_len wp le_rfl
          have hstep : Path.Homotopic
              (Word.cons g₁ e₁ (.cons (𝔸.ωHom e₁ c₀) (Quiver.reverse e₁) u₂)).toPath wp.toPath := by
            rw [toPath_cons, toPath_cons, ← Quiver.Path.comp_assoc]
            exact ((pinch_homotopic g₁ e₁ c₀).comp_right u₂.toPath).trans
              (toPath_mulLeft_homotopic (g₁ * 𝔸.αHom e₁ c₀) u₂).symm
          refine ⟨w'', hw''_red, ?_, hcons_hom.trans (hstep.trans hw''_hom)⟩
          simp only [dartLength_cons] at hu_len ⊢
          dsimp [wp] at hw''_len; rw [dartLength_mulLeft] at hw''_len; omega
        · refine ⟨.cons g₁ e₁ (.cons g₂ e₂ u₂), ⟨fun hrev hm ↦ hpinch ⟨hrev, hm⟩, hu_red⟩, ?_,
            hcons_hom⟩
          simp only [dartLength_cons] at hu_len ⊢; omega

/-- Every `𝔸`-path between vertices is homotopic to a reduced alternating `𝔸`-word. -/
theorem exists_isReduced_homotopic {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) :
    ∃ w : Word 𝔸 a b, w.IsReduced ∧ p.Homotopic w.toPath := by
  obtain ⟨w, hw_red, _, hw_hom⟩ := exists_isReduced_homotopic_of_word (ofPathAux p)
  exact ⟨w, hw_red, (toPath_ofPathAux_homotopic p).symm.trans hw_hom⟩

end Word

end AlternatingWords

/-! ### Serre's Reduced Path Theorem and subgroup injectivity -/

section ReducedPathTheorem

variable {Γ : SerreGraph.{u, v}}

private theorem toNormalWord_word_cons_aux {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
    {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))} (hS : 𝔸.IsRightTransversal S) :
    ∀ {a b : Γ.V} (w : Word 𝔸 a b), w.IsReduced →
      match w with
      | .single g =>
        hS.toNormalWord (Word.single g).toPath = (g, ⟨.nil, RawTail.isNormal_nil hS⟩)
      | .cons g₁ e₁ w₁ =>
        ∃ c₁ : 𝔸.edgeGroup (Γ.toGeomEdge e₁.1), ∃ s₁ : 𝔸.vertexGroup _,
          ∃ t₁ : RawTail 𝔸 b _, ∃ hn₁,
            t₁.darts = w₁.darts ∧ hS.toNormalWord (Word.cons g₁ e₁ w₁).toPath =
              (g₁ * 𝔸.αHom e₁ c₁, ⟨.cons e₁ s₁ t₁, hn₁⟩)
  | _, _, .single g, _ => hS.toNormalWord_ofVertex g
  | _, _, .cons g₁ e₁ (.single g₂), _ => by
    refine ⟨hS.cosetCoord e₁ g₂, hS.cosetRep e₁ g₂, .nil,
      RawTail.isNormal_cons_nil hS e₁ _ (hS.cosetRep_cosetRep e₁ g₂), rfl, ?_⟩
    rw [Word.toPath_cons, Word.toPath_single, Quiver.Path.comp_assoc, hS.toNormalWord_comp_ofVertex,
      hS.toNormalWord_comp_ofDart, hS.toNormalWord_ofVertex, hS.actDart_nil, hS.actVertex_mk]
  | a₀, _, .cons g₁ e₁ (.cons (b := c₁) g₂ e₂ w₂), hw => by
    obtain ⟨hno_pinch, hw₁⟩ := (Word.isReduced_cons_cons g₁ e₁ g₂ e₂ w₂).mp hw
    obtain ⟨c₂, s₂, t₂, hn₂, hd₂, heq₂⟩ := toNormalWord_word_cons_aux hS (.cons g₂ e₂ w₂) hw₁
    have hnot_cond : ¬(e₂.1 = Γ.rev e₁.1 ∧ hS.cosetRep e₁ (g₂ * 𝔸.αHom e₂ c₂) = 1) := by
      rintro ⟨hrev, hrep1⟩
      have hmem_prod : g₂ * 𝔸.αHom e₂ c₂ ∈ (𝔸.ωHom e₁).range :=
        (hS.cosetRep_eq_one_iff e₁ _).mp hrep1
      have hc₁ : a₀ = c₁ := by rw [← e₂.2.2, hrev, Γ.tgt_rev, e₁.2.1]
      subst hc₁
      obtain rfl : e₂ = Quiver.reverse e₁ := Subtype.ext (hrev.trans (Γ.reverse_val e₁).symm)
      have hmem_α : 𝔸.αHom (Quiver.reverse e₁) c₂ ∈ (𝔸.ωHom e₁).range := by
        rw [αHom_reverse]; exact ⟨_, rfl⟩
      exact hno_pinch hrev (by
        have hmem := mul_mem hmem_prod (inv_mem hmem_α); rwa [mul_inv_cancel_right] at hmem)
    have heval : hS.toNormalWord (Word.cons g₁ e₁ (.cons g₂ e₂ w₂)).toPath =
        hS.actVertex g₁ (hS.actDart e₁ (hS.toNormalWord (Word.cons g₂ e₂ w₂).toPath)) := by
      rw [Word.toPath_cons, Quiver.Path.comp_assoc, hS.toNormalWord_comp_ofVertex,
        hS.toNormalWord_comp_ofDart]
    rw [heq₂, hS.actDart_cons_neg e₁ _ e₂ s₂ t₂ hn₂ hnot_cond, hS.actVertex_mk] at heval
    exact ⟨hS.cosetCoord e₁ (g₂ * 𝔸.αHom e₂ c₂), hS.cosetRep e₁ (g₂ * 𝔸.αHom e₂ c₂),
      .cons e₂ s₂ t₂, RawTail.isNormal_cons_cons_of_not hS e₁ _ e₂ s₂ t₂ hn₂ hnot_cond,
      by simp [hd₂], heval⟩

namespace Word

variable {𝔸 : GraphOfGroups.{u, v, w, x} Γ}

/-- For any family of normalized right-coset transversals `hS` and every reduced alternating
`𝔸`-word `w`, Higgins's normal form `hS.toNormalWord w.toPath` traverses the exact same ordered list
of darts as `w`. -/
theorem IsReduced.darts_toNormalWord {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))}
    (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} {w : Word 𝔸 a b} (hw : w.IsReduced) :
    (hS.toNormalWord w.toPath).darts = w.darts := by
  cases w with
  | single g => simp
  | cons g₁ e₁ w₁ =>
    obtain ⟨_, _, t₁, _, hd₁, heq⟩ := toNormalWord_word_cons_aux hS (.cons g₁ e₁ w₁) hw
    rw [heq]; simpa using hd₁

/-- For any family of normalized right-coset transversals `hS` and every reduced alternating
`𝔸`-word `w`, `(hS.toNormalWord w.toPath).dartLength = w.dartLength`. -/
theorem IsReduced.dartLength_toNormalWord {S : ∀ e : Γ.E, Set (𝔸.vertexGroup (Γ.tgt e))}
    (hS : 𝔸.IsRightTransversal S) {a b : Γ.V} {w : Word 𝔸 a b} (hw : w.IsReduced) :
    (hS.toNormalWord w.toPath).dartLength = w.dartLength := by
  rw [← CosetNormalWord.darts_length_eq_dartLength, hw.darts_toNormalWord hS,
    darts_length_eq_dartLength]

/-- **Serre's Reduced Path Theorem (path form)**: a closed reduced alternating `𝔸`-word of positive
dart length is not homotopic to a single vertex-group element. -/
theorem IsReduced.not_homotopic_ofVertex {a : Γ.V} {w : Word 𝔸 a a} (hw : w.IsReduced)
    (hlen : 0 < w.dartLength) (g : 𝔸.vertexGroup a) :
    ¬ w.toPath.Homotopic (Path.ofVertex g) := by
  intro h
  let hS := 𝔸.isRightTransversal_defaultRightTransversal
  have hnf := congrArg CosetNormalWord.dartLength (h.toNormalWord_eq hS)
  rw [hw.dartLength_toNormalWord hS, hS.toNormalWord_ofVertex, CosetNormalWord.dartLength_mk,
    RawTail.dartLength_nil] at hnf
  omega

/-- **Serre's Reduced Path Theorem (empty-path form)**: a closed reduced alternating `𝔸`-word of
positive dart length is not homotopic to the empty path. -/
theorem IsReduced.not_homotopic_nil {a : Γ.V} {w : Word 𝔸 a a} (hw : w.IsReduced)
    (hlen : 0 < w.dartLength) : ¬ w.toPath.Homotopic .nil :=
  fun h ↦ hw.not_homotopic_ofVertex hlen 1 (h.trans ofVertex_one_homotopic_nil.symm)

/-- **Serre's Reduced Path Theorem (`π₁` form)**: a closed reduced alternating `𝔸`-word of positive
dart length represents a nontrivial element of `π₁(𝔸, a)`. -/
theorem IsReduced.mk_toPath_ne_one {a : Γ.V} {w : Word 𝔸 a a} (hw : w.IsReduced)
    (hlen : 0 < w.dartLength) : π₁.mk w.toPath ≠ 1 := by
  rw [ne_eq, ← π₁.mk_nil, π₁.mk_eq_mk_iff]; exact hw.not_homotopic_nil hlen

end Word

section InjectivityAndIntersection

variable {𝔸 : GraphOfGroups.{u, v, w, x} Γ}

/-- The edge-group homomorphism `A_e →* π₁(𝔸, a)` obtained by conjugating `𝔸.α e` along a path `p`
from `a` to `Γ.src e`. -/
def π₁.edgeHom {a : Γ.V} (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    𝔸.edgeGroup (Γ.toGeomEdge e) →* π₁ 𝔸 a := (π₁.vertexHom p).comp (𝔸.α e)

/-- Definitional unfolding of `π₁.edgeHom e p` as `(π₁.vertexHom p).comp (𝔸.α e)`. -/
theorem π₁.edgeHom_def {a : Γ.V} (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    π₁.edgeHom e p = (π₁.vertexHom p).comp (𝔸.α e) := (rfl)

/-- Evaluation of `π₁.edgeHom e p` at an edge-group element `c`. -/
@[simp] theorem π₁.edgeHom_apply {a : Γ.V} (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) : π₁.edgeHom e p c = π₁.vertexHom p (𝔸.α e c) := (rfl)

/-- Every edge-group homomorphism `π₁.edgeHom e p : A_e →* π₁(𝔸, a)` is injective. -/
theorem π₁.edgeHom_injective {a : Γ.V} (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    Function.Injective (π₁.edgeHom e p) := (π₁.vertexHom_injective p).comp (𝔸.α_injective e)

/-- Conjugating `𝔸.ω e` along `p.cons (.dart (Γ.dart e))` agrees with `π₁.edgeHom e p`. -/
theorem π₁.edgeHom_eq_vertexHom_tgt_comp_ω {a : Γ.V} (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    π₁.edgeHom e p = (π₁.vertexHom (p.cons (.dart (Γ.dart e)))).comp (𝔸.ω e) := by
  ext c; simp only [π₁.edgeHom_apply, MonoidHom.comp_apply, π₁.vertexHom_apply]
  apply π₁.mk_eq_mk_iff.mpr
  rw [← Path.comp_ofDart, Quiver.Path.reverse_comp, Path.reverse_ofDart,
    Path.comp_ofDart, Path.comp_ofVertex, Path.comp_ofVertex]
  refine (((Path.Homotopic.dart_ω e c p).comp_right
    ((Path.ofDart (Quiver.reverse (Γ.dart e))).comp p.reverse)).trans ?_).symm
  rw [← Quiver.Path.comp_assoc, Path.comp_ofDart]
  exact (Path.Homotopic.dart_reverse _ (Γ.dart e)).comp_right p.reverse

/-- **Edge Amalgamation Intersection Formula (basepoint at `Γ.src e`)**: inside `π₁(𝔸, src e)`, the
intersection of `A_{src e}` and `(Γ.dart e) · A_{tgt e} · (Γ.dart e)⁻¹` is the amalgamated subgroup
`α_e(A_e)`. -/
theorem π₁.inf_range_vertexHom_dart (e : Γ.E) :
    (π₁.vertexHom (𝔸 := 𝔸) (.nil : 𝔸.Path ⟨Γ.src e⟩ ⟨Γ.src e⟩)).range ⊓
        (π₁.vertexHom (Path.ofDart (Γ.dart e))).range =
      ((π₁.vertexHom (.nil : 𝔸.Path ⟨Γ.src e⟩ ⟨Γ.src e⟩)).comp (𝔸.α e)).range := by
  apply le_antisymm
  · rintro x ⟨⟨g, rfl⟩, ⟨h, hh⟩⟩
    rw [π₁.vertexHom_nil_apply, π₁.vertexHom_apply, Path.reverse_ofDart, π₁.mk_eq_mk_iff] at hh
    by_cases hmem : h ∈ (𝔸.ωHom (Γ.dart e)).range
    · rcases hmem with ⟨c, rfl⟩
      let c' := MulEquiv.cast (M := 𝔸.edgeGroup) (congrArg Γ.toGeomEdge (Γ.dart_val e)) c
      rw [𝔸.ωHom_dart e c] at hh; refine ⟨c', ?_⟩
      have heq := DFunLike.congr_fun (π₁.edgeHom_eq_vertexHom_tgt_comp_ω (𝔸 := 𝔸) e .nil) c'
      rw [π₁.edgeHom_apply, MonoidHom.comp_apply, ← Word.ofDart_eq_nil_cons] at heq
      rw [MonoidHom.comp_apply, heq, π₁.vertexHom_apply, Path.reverse_ofDart,
        π₁.vertexHom_nil_apply]
      exact π₁.mk_eq_mk_iff.mpr hh
    · exfalso
      let w : Word 𝔸 (Γ.src e) (Γ.src e) :=
        .cons 1 (Γ.dart e) (.cons h (Quiver.reverse (Γ.dart e)) (.single 1))
      have hw_red : w.IsReduced := ⟨fun _ ↦ hmem, True.intro⟩
      have hw_hom : w.toPath.Homotopic (Path.ofVertex g) := by
        dsimp [w, Word.toPath]
        have h1L : Path.Homotopic
            ((Path.ofVertex (1 : 𝔸.vertexGroup (Γ.src e))).comp (Path.ofDart (Γ.dart e)))
            (Path.ofDart (Γ.dart e)) := by
          simpa only [Quiver.Path.nil_comp] using
            Word.ofVertex_one_homotopic_nil.comp_right (Path.ofDart (Γ.dart e))
        have h1R : Path.Homotopic
            (((Path.ofVertex h).comp (Path.ofDart (Quiver.reverse (Γ.dart e)))).comp
              (Path.ofVertex 1))
            ((Path.ofVertex h).comp (Path.ofDart (Quiver.reverse (Γ.dart e)))) := by
          rw [Path.comp_ofVertex]; exact Path.Homotopic.one _
        exact (h1L.comp h1R).trans (by simpa only [Quiver.Path.comp_assoc] using hh)
      exact hw_red.not_homotopic_ofVertex (by simp [w]) g hw_hom
  · rintro x ⟨c, rfl⟩
    refine ⟨⟨𝔸.α e c, rfl⟩, ⟨𝔸.ω e c, ?_⟩⟩
    have heq := DFunLike.congr_fun (π₁.edgeHom_eq_vertexHom_tgt_comp_ω (𝔸 := 𝔸) e .nil) c
    simpa only [π₁.edgeHom_apply, MonoidHom.comp_apply, ← Word.ofDart_eq_nil_cons] using heq.symm

/-- **Conjugated Edge Amalgamation Intersection Formula**: along any path `p` from `a` to
`Γ.src e`, the intersection inside `π₁(𝔸, a)` of `p · A_{src e} · p⁻¹` and
`(p · e) · A_{tgt e} · (p · e)⁻¹` equals `(π₁.edgeHom e p).range`. -/
theorem π₁.inf_range_vertexHom_cons_dart {a : Γ.V} (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    (π₁.vertexHom p).range ⊓ (π₁.vertexHom (p.cons (.dart (Γ.dart e)))).range =
      (π₁.edgeHom e p).range := by
  have hnil : (π₁.conjPathEquiv p).toMonoidHom.comp
      (π₁.vertexHom (.nil : 𝔸.Path ⟨Γ.src e⟩ ⟨Γ.src e⟩)) = π₁.vertexHom p := by
    rw [π₁.conjPathEquiv_vertexHom, Quiver.Path.comp_nil]
  have hmap_src : (π₁.vertexHom (.nil : 𝔸.Path ⟨Γ.src e⟩ ⟨Γ.src e⟩)).range.map
      (π₁.conjPathEquiv p).toMonoidHom = (π₁.vertexHom p).range := by
    rw [MonoidHom.map_range, hnil]
  have hmap_tgt : (π₁.vertexHom (Path.ofDart (Γ.dart e))).range.map
      (π₁.conjPathEquiv p).toMonoidHom = (π₁.vertexHom (p.cons (.dart (Γ.dart e)))).range := by
    rw [MonoidHom.map_range, π₁.conjPathEquiv_vertexHom, Path.comp_ofDart]
  have hmap_edge : (((π₁.vertexHom (.nil : 𝔸.Path ⟨Γ.src e⟩ ⟨Γ.src e⟩)).comp (𝔸.α e)).range).map
      (π₁.conjPathEquiv p).toMonoidHom = (π₁.edgeHom e p).range := by
    rw [MonoidHom.map_range, ← MonoidHom.comp_assoc, hnil, π₁.edgeHom_def]
  rw [← hmap_src, ← hmap_tgt, ← hmap_edge, ← π₁.inf_range_vertexHom_dart]
  ext y; simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  refine ⟨?_, fun ⟨x, ⟨hx₁, hx₂⟩, hy⟩ ↦ ⟨⟨x, hx₁, hy⟩, ⟨x, hx₂, hy⟩⟩⟩
  rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx⟩⟩
  cases (π₁.conjPathEquiv p).injective hx; exact ⟨x₁, ⟨hx₁, hx₂⟩, rfl⟩

end InjectivityAndIntersection

end ReducedPathTheorem

/-! ### Non-vacuity and non-tautology witnesses for `Word.IsReduced` -/

section Witnesses

private def intDoubleHom : Multiplicative ℤ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (Multiplicative.toAdd x + Multiplicative.toAdd x)
  map_one' := rfl
  map_mul' x y := Multiplicative.toAdd.injective (by
    change (Multiplicative.toAdd x + Multiplicative.toAdd y) +
        (Multiplicative.toAdd x + Multiplicative.toAdd y) =
      (Multiplicative.toAdd x + Multiplicative.toAdd x) +
        (Multiplicative.toAdd y + Multiplicative.toAdd y); omega)

private theorem intDoubleHom_injective : Function.Injective intDoubleHom := fun x y h ↦
  Multiplicative.toAdd.injective (by
    have h' : Multiplicative.toAdd x + Multiplicative.toAdd x =
      Multiplicative.toAdd y + Multiplicative.toAdd y := congrArg Multiplicative.toAdd h
    omega)

/-- Positive witness for `Word.IsReduced`: on the Baumslag–Solitar loop `BS(2, 2)` (with nontrivial
vertex group `ℤ`), the dart-length-`2` closed word `e · 1 · rev e` with odd turn element `ofAdd 1`
is reduced and represents a nontrivial element of `π₁`. -/
theorem exists_nontrivial_word_isReduced :
    ∃ (𝔸 : GraphOfGroups.{0, 0, 0, 0} (SerreGraph.rose Unit))
      (v : (SerreGraph.rose Unit).V) (_ : Nontrivial (𝔸.vertexGroup v)) (w : Word 𝔸 v v),
      w.dartLength = 2 ∧ w.IsReduced ∧ ¬ w.toPath.Homotopic .nil ∧ π₁.mk w.toPath ≠ 1 := by
  let 𝔸 := loop intDoubleHom intDoubleHom intDoubleHom_injective intDoubleHom_injective
  let v : (SerreGraph.rose Unit).V := default
  have hne : (Multiplicative.ofAdd (0 : ℤ) : 𝔸.vertexGroup v) ≠ Multiplicative.ofAdd (1 : ℤ) :=
    fun h ↦ by have : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h; omega
  let d₀ : (SerreGraph.rose Unit).E := ((), true)
  let e : v ⟶ v := (SerreGraph.rose Unit).dart d₀
  let g_odd : 𝔸.vertexGroup v := Multiplicative.ofAdd (1 : ℤ)
  let w : Word 𝔸 v v := .cons 1 e (.cons g_odd (Quiver.reverse e) (.single 1))
  have hw : w.IsReduced := by
    refine ⟨fun _ ⟨c, hc⟩ ↦ ?_, True.intro⟩
    let c' : Multiplicative ℤ := MulEquiv.cast (M := 𝔸.edgeGroup)
      (congrArg (SerreGraph.rose Unit).toGeomEdge ((SerreGraph.rose Unit).dart_val d₀)) c
    have hω : 𝔸.ω d₀ c' = g_odd := (𝔸.ωHom_dart d₀ c).symm.trans hc
    rw [loop_ω_true intDoubleHom intDoubleHom intDoubleHom_injective intDoubleHom_injective] at hω
    have hc' : Multiplicative.toAdd c' + Multiplicative.toAdd c' = 1 :=
      congrArg Multiplicative.toAdd (hω : intDoubleHom c' = Multiplicative.ofAdd (1 : ℤ))
    omega
  have hlen : 0 < w.dartLength := by simp [w]
  exact ⟨𝔸, v, ⟨Multiplicative.ofAdd (0 : ℤ), _, hne⟩, w, rfl, hw,
    hw.not_homotopic_nil hlen, hw.mk_toPath_ne_one hlen⟩

/-- Negative witness for `Word.IsReduced`: on the Baumslag–Solitar loop `BS(2, 2)` (with nontrivial
vertex group `ℤ`), the dart-length-`2` closed word `e · 2 · rev e` with even turn element `ofAdd 2`
is not reduced. -/
theorem exists_nontrivial_word_not_isReduced :
    ∃ (𝔸 : GraphOfGroups.{0, 0, 0, 0} (SerreGraph.rose Unit))
      (v : (SerreGraph.rose Unit).V) (_ : Nontrivial (𝔸.vertexGroup v)) (w : Word 𝔸 v v),
      w.dartLength = 2 ∧ ¬ w.IsReduced := by
  let 𝔸 := loop intDoubleHom intDoubleHom intDoubleHom_injective intDoubleHom_injective
  let v : (SerreGraph.rose Unit).V := default
  have hne : (Multiplicative.ofAdd (0 : ℤ) : 𝔸.vertexGroup v) ≠ Multiplicative.ofAdd (1 : ℤ) :=
    fun h ↦ by have : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h; omega
  let d₀ : (SerreGraph.rose Unit).E := ((), true)
  let e : v ⟶ v := (SerreGraph.rose Unit).dart d₀
  let g_even : 𝔸.vertexGroup v := Multiplicative.ofAdd (2 : ℤ)
  let w : Word 𝔸 v v := .cons 1 e (.cons g_even (Quiver.reverse e) (.single 1))
  have hnot : ¬ w.IsReduced := by
    intro h; apply h.1 ((SerreGraph.rose Unit).reverse_val e)
    refine ⟨Multiplicative.ofAdd (1 : ℤ), (𝔸.ωHom_dart d₀ (Multiplicative.ofAdd (1 : ℤ))).trans ?_⟩
    exact DFunLike.congr_fun
      (loop_ω_true intDoubleHom intDoubleHom intDoubleHom_injective intDoubleHom_injective)
      (Multiplicative.ofAdd (1 : ℤ))
  exact ⟨𝔸, v, ⟨Multiplicative.ofAdd (0 : ℤ), _, hne⟩, w, rfl, hnot⟩

end Witnesses

end TauCeti.GraphOfGroups
