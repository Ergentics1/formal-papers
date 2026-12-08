module

public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
public import PaperLib.Combinatorics.HereditaryGraph.Cochromatic
public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.NumberTheory.PseudoCographsPolar.Cograph

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Near-Optimal Colourability, Comparable Vertices, Linear Forests, and Paw-Free Graphs

Reusable infrastructure for near-optimal colourability of hereditary graph classes, the Lovász
$\vartheta$-function ceiling reduction, comparable-vertex deletion, linear forests, Wagon's
$\binom{\omega + 1}{2}$ bound on $2K_2$-free graphs, and Olariu's characterization of paw-free
graphs on canonical Mathlib `SimpleGraph` carriers.

## Main declarations

- `SimpleGraph.IsChiBoundedClassWith`, `SimpleGraph.IsChiBoundedClass`,
  `SimpleGraph.IsNearOptimalColorableWith`, `SimpleGraph.IsNearOptimalColorable`,
  `SimpleGraph.IsNearOptimalColorableForWith`, `SimpleGraph.IsNearOptimalColorableFor`,
  `SimpleGraph.FreePairGraphClass`,
  `SimpleGraph.isNearOptimalColorable_iff_exists_forall_cliqueNum_ge`,
  `SimpleGraph.isChiBoundedFor_iff_forall_completeGraph_isNearOptimalColorable`,
  `SimpleGraph.gyarfasSumnerConjecture_iff_forall_isAcyclic`.
- `SimpleGraph.chromaticNumber_eq_natCeil_lovaszTheta_compl_of_max_bound`,
  `SimpleGraph.cliqueNum_le_of_lovaszTheta_compl_le`,
  `SimpleGraph.IsPerfect.lovaszTheta_compl_eq_chromaticNumber`,
  `SimpleGraph.IsPerfect.lovaszTheta_compl_eq_cliqueNum`.
- `SimpleGraph.AreComparable`, `SimpleGraph.not_adj_of_neighborSet_subset`,
  `SimpleGraph.chromaticNumber_induce_compl_singleton_of_neighborSet_subset`,
  `SimpleGraph.cliqueNum_induce_compl_singleton_of_neighborSet_subset`,
  `SimpleGraph.exists_induce_no_comparable_chromaticNumber_cliqueNum`.
- `SimpleGraph.IsLinearForest`, `SimpleGraph.isLinearForest_iff_isAcyclic_and_isClawFree`,
  `SimpleGraph.isLinearForest_iff_forall_connectedComponent_iso_pathGraph`,
  `SimpleGraph.tfae_isLinearForest`, `SimpleGraph.exists_cycleGraph_embedding_of_not_isAcyclic`.
- `SimpleGraph.colorable_choose_add_one_two_of_twoK2Graph_free`,
  `SimpleGraph.chromaticNumber_le_choose_cliqueNum_add_one_of_twoK2Graph_free`,
  `SimpleGraph.isChiBoundedForWith_twoK2Graph`, `SimpleGraph.isChiBoundedFor_twoK2Graph`.
- `SimpleGraph.IsCompleteMultipartite.isPerfect`,
  `SimpleGraph.pawGraphIsoJoinSumPathGraph`,
  `SimpleGraph.Connected.isInducedSubgraphFree_pawGraph_iff`,
  `SimpleGraph.isInducedSubgraphFree_pawGraph_iff_forall_connectedComponent`,
  `SimpleGraph.isNearOptimalColorable_pawGraph_iff_cliqueThree`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph (lovaszTheta)

/-! ### 1. Class-Level $\chi$-Boundedness and Near-Optimal Colourability -/

section NearOptimal

variable {V W W₁ W₂ W₁' W₂' : Type*}

/-- A graph class `X` is **$\chi$-bounded with binding function `f : ℕ → ℕ`** if every finite
graph `G` in `X` (over `Type`) satisfies `χ(G) ≤ f(ω(G))`. -/
def IsChiBoundedClassWith (X : GraphClass) (f : ℕ → ℕ) : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), X G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)

lemma isChiBoundedClassWith_def (X : GraphClass) (f : ℕ → ℕ) :
    IsChiBoundedClassWith X f ↔
      ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        X G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := Iff.rfl

/-- `Type`-level chromatic-number bound from `SimpleGraph.IsChiBoundedClassWith`. -/
theorem IsChiBoundedClassWith.chromaticNumber_le_of_type {V₀ : Type} [Finite V₀]
    {X : GraphClass} {f : ℕ → ℕ} {G : SimpleGraph V₀}
    (hf : IsChiBoundedClassWith X f) (hG : X G) :
    G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := hf V₀ G hG

/-- Universe-polymorphic chromatic-number bound from `SimpleGraph.IsChiBoundedClassWith`,
transported to `Fin (Nat.card V)` via `Finite.equivFin V`. -/
theorem IsChiBoundedClassWith.chromaticNumber_le [Finite V] {X : GraphClass} {f : ℕ → ℕ}
    {G : SimpleGraph V} (hf : IsChiBoundedClassWith X f)
    (hG : X (G.comap (Finite.equivFin V).symm)) :
    G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
  have hbound := hf (Fin (Nat.card V)) (G.comap e.symm) hG
  rwa [chromaticNumber_congr iso, cliqueNum_congr iso] at hbound

/-- Universe-polymorphic colorability bound from `SimpleGraph.IsChiBoundedClassWith`. -/
theorem IsChiBoundedClassWith.colorable [Finite V] {X : GraphClass} {f : ℕ → ℕ}
    {G : SimpleGraph V} (hf : IsChiBoundedClassWith X f)
    (hG : X (G.comap (Finite.equivFin V).symm)) :
    G.Colorable (f G.cliqueNum) :=
  chromaticNumber_le_iff_colorable.mp (hf.chromaticNumber_le hG)

/-- `Type`-level colorability bound from `SimpleGraph.IsChiBoundedClassWith`. -/
theorem IsChiBoundedClassWith.colorable_of_type {V₀ : Type} [Finite V₀]
    {X : GraphClass} {f : ℕ → ℕ} {G : SimpleGraph V₀}
    (hf : IsChiBoundedClassWith X f) (hG : X G) :
    G.Colorable (f G.cliqueNum) :=
  chromaticNumber_le_iff_colorable.mp (hf V₀ G hG)

/-- Pointwise larger functions remain $\chi$-binding functions for `X`. -/
lemma IsChiBoundedClassWith.mono_right {X : GraphClass} {f g : ℕ → ℕ}
    (hf : IsChiBoundedClassWith X f) (hfg : ∀ ω, f ω ≤ g ω) : IsChiBoundedClassWith X g :=
  fun V _ G hG ↦ (hf V G hG).trans (Nat.cast_le.mpr (hfg G.cliqueNum))

/-- Subclasses inherit $\chi$-binding functions. -/
lemma IsChiBoundedClassWith.mono_left {X Y : GraphClass} {f : ℕ → ℕ}
    (hY : IsChiBoundedClassWith Y f) (hXY : X.Subset Y) : IsChiBoundedClassWith X f :=
  fun V _ G hG ↦ hY V G (hXY G hG)

/-- To prove `IsChiBoundedClassWith X f`, it suffices to show that every finite graph `G` in `X`
that is `(ω + 1)`-clique-free is `f ω`-colorable. -/
theorem IsChiBoundedClassWith.of_forall_cliqueFree_colorable {X : GraphClass} {f : ℕ → ℕ}
    (h : ∀ (V : Type) [Finite V] (G : SimpleGraph V) (ω : ℕ),
      X G → G.CliqueFree (ω + 1) → G.Colorable (f ω)) :
    IsChiBoundedClassWith X f := by
  intro V _ G hG
  have hcf : G.CliqueFree (G.cliqueNum + 1) := fun s hs ↦ by
    have hle := hs.isClique.card_le_cliqueNum; rw [hs.card_eq] at hle; omega
  exact chromaticNumber_le_iff_colorable.mpr (h V G G.cliqueNum hG hcf)

/-- A single-graph $\chi$-binding function `H.IsChiBoundedForWith f` is equivalent to
`IsChiBoundedClassWith` on the class of induced-`H`-free graphs. -/
theorem isChiBoundedForWith_iff_isChiBoundedClassWith (H : SimpleGraph W) (f : ℕ → ℕ) :
    H.IsChiBoundedForWith f ↔ IsChiBoundedClassWith (fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree H) f :=
  Iff.rfl

/-- For `H` over `Type`, `H.IsChiBoundedForWith f` is equivalent to `IsChiBoundedClassWith` on
`FreeGraphClass` of the isomorphism class of `H`. -/
theorem isChiBoundedForWith_iff_freeGraphClass {W₀ : Type} (H : SimpleGraph W₀) (f : ℕ → ℕ) :
    H.IsChiBoundedForWith f ↔
      IsChiBoundedClassWith (FreeGraphClass (fun ⦃_⦄ K ↦ Nonempty (K ≃g H))) f :=
  ⟨fun hf V _ G hG ↦ hf V G (hG H ⟨Iso.refl⟩),
    fun hf V _ G hG ↦ hf V G fun _ _ ⟨e⟩ ↦ (Iso.isInducedSubgraphFree_iff_right G e).mpr hG⟩

/-- If `H` is $\chi$-bounded with `f` and every graph in `X` is induced-`H`-free, then `X` is
$\chi$-bounded with `f`. -/
theorem isChiBoundedClassWith_of_forall_isInducedSubgraphFree {X : GraphClass}
    {H : SimpleGraph W} {f : ℕ → ℕ} (hf : H.IsChiBoundedForWith f)
    (hXH : ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G → G.IsInducedSubgraphFree H) :
    IsChiBoundedClassWith X f :=
  fun V _ G hG ↦ hf V G (hXH G hG)

/-- A graph class `X` is **$\chi$-bounded** if it admits a $\chi$-binding function `f : ℕ → ℕ`. -/
def IsChiBoundedClass (X : GraphClass) : Prop := ∃ f : ℕ → ℕ, IsChiBoundedClassWith X f

lemma isChiBoundedClass_def (X : GraphClass) :
    IsChiBoundedClass X ↔ ∃ f : ℕ → ℕ, IsChiBoundedClassWith X f := Iff.rfl

/-- Subclasses of $\chi$-bounded classes are $\chi$-bounded. -/
lemma IsChiBoundedClass.mono {X Y : GraphClass} (hY : IsChiBoundedClass Y) (hXY : X.Subset Y) :
    IsChiBoundedClass X := let ⟨f, hf⟩ := hY; ⟨f, hf.mono_left hXY⟩

/-- Every $\chi$-bounded graph class admits a monotone $\chi$-binding function. -/
theorem IsChiBoundedClass.exists_monotone_chiBound {X : GraphClass} (hX : IsChiBoundedClass X) :
    ∃ f : ℕ → ℕ, Monotone f ∧ IsChiBoundedClassWith X f := by
  obtain ⟨g, hg⟩ := hX
  let f : ℕ → ℕ := Nat.rec (g 0) fun n acc ↦ max acc (g (n + 1))
  exact ⟨f, monotone_nat_of_le_succ fun _ ↦ le_max_left _ _,
    hg.mono_right (by rintro (_ | _); exacts [le_rfl, le_max_right _ _])⟩

/-- Bridge between single-graph `IsChiBoundedFor` and class-level `IsChiBoundedClass`. -/
theorem isChiBoundedFor_iff_isChiBoundedClass (H : SimpleGraph W) :
    H.IsChiBoundedFor ↔ IsChiBoundedClass (fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree H) := Iff.rfl

private lemma natCast_max_enat (a b : ℕ) : ((max a b : ℕ) : ℕ∞) = max (a : ℕ∞) (b : ℕ∞) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.cast_le.mpr h)]
  · rw [max_eq_left h, max_eq_left (Nat.cast_le.mpr h)]

/-- A graph class `X` is **near-optimal colourable with constant `c : ℕ`** if every finite graph
`G` in `X` satisfies `χ(G) ≤ max(c, ω(G))`. -/
def IsNearOptimalColorableWith (X : GraphClass) (c : ℕ) : Prop :=
  IsChiBoundedClassWith X (fun ω ↦ max c ω)

lemma isNearOptimalColorableWith_def (X : GraphClass) (c : ℕ) :
    IsNearOptimalColorableWith X c ↔ IsChiBoundedClassWith X (fun ω ↦ max c ω) := Iff.rfl

/-- Explicit chromatic-number bound `χ(G) ≤ max c ω(G)` for `IsNearOptimalColorableWith`. -/
lemma isNearOptimalColorableWith_iff (X : GraphClass) (c : ℕ) :
    IsNearOptimalColorableWith X c ↔
      ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        X G → G.chromaticNumber ≤ (max c G.cliqueNum : ℕ) := Iff.rfl

/-- Universe-polymorphic chromatic-number bound for `IsNearOptimalColorableWith`. -/
theorem IsNearOptimalColorableWith.chromaticNumber_le [Finite V] {X : GraphClass} {c : ℕ}
    {G : SimpleGraph V} (hc : IsNearOptimalColorableWith X c)
    (hG : X (G.comap (Finite.equivFin V).symm)) :
    G.chromaticNumber ≤ max (c : ℕ∞) (G.cliqueNum : ℕ∞) :=
  natCast_max_enat c G.cliqueNum ▸ IsChiBoundedClassWith.chromaticNumber_le hc hG

/-- Universe-polymorphic colorability bound for `IsNearOptimalColorableWith`. -/
theorem IsNearOptimalColorableWith.colorable [Finite V] {X : GraphClass} {c : ℕ}
    {G : SimpleGraph V} (hc : IsNearOptimalColorableWith X c)
    (hG : X (G.comap (Finite.equivFin V).symm)) :
    G.Colorable (max c G.cliqueNum) := IsChiBoundedClassWith.colorable hc hG

lemma IsNearOptimalColorableWith.mono_right {X : GraphClass} {c₁ c₂ : ℕ}
    (hc : IsNearOptimalColorableWith X c₁) (hle : c₁ ≤ c₂) : IsNearOptimalColorableWith X c₂ :=
  IsChiBoundedClassWith.mono_right hc fun ω ↦ max_le_max_right ω hle

lemma IsNearOptimalColorableWith.mono_left {X Y : GraphClass} {c : ℕ}
    (hY : IsNearOptimalColorableWith Y c) (hXY : X.Subset Y) : IsNearOptimalColorableWith X c :=
  IsChiBoundedClassWith.mono_left hY hXY

/-- A graph class `X` is **near-optimal colourable** if there exists a constant `c : ℕ` such that
every finite graph `G` in `X` satisfies `χ(G) ≤ max(c, ω(G))`. -/
def IsNearOptimalColorable (X : GraphClass) : Prop := ∃ c : ℕ, IsNearOptimalColorableWith X c

lemma isNearOptimalColorable_def (X : GraphClass) :
    IsNearOptimalColorable X ↔ ∃ c : ℕ, IsNearOptimalColorableWith X c := Iff.rfl

/-- Every near-optimal colourable class is $\chi$-bounded. -/
lemma IsNearOptimalColorable.isChiBoundedClass {X : GraphClass} (hX : IsNearOptimalColorable X) :
    IsChiBoundedClass X := let ⟨c, hc⟩ := hX; ⟨fun ω ↦ max c ω, hc⟩

/-- Subclasses of near-optimal colourable classes are near-optimal colourable. -/
lemma IsNearOptimalColorable.mono {X Y : GraphClass} (hY : IsNearOptimalColorable Y)
    (hXY : X.Subset Y) : IsNearOptimalColorable X := let ⟨c, hc⟩ := hY; ⟨c, hc.mono_left hXY⟩

/-- Single-forbidden-graph near-optimal colourability with constant `c`. -/
def IsNearOptimalColorableForWith (H : SimpleGraph W) (c : ℕ) : Prop :=
  IsNearOptimalColorableWith (fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree H) c

lemma isNearOptimalColorableForWith_def (H : SimpleGraph W) (c : ℕ) :
    H.IsNearOptimalColorableForWith c ↔
      IsNearOptimalColorableWith (fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree H) c := Iff.rfl

/-- Single-forbidden-graph near-optimal colourability: `Free(H)` is near-optimal colourable. -/
def IsNearOptimalColorableFor (H : SimpleGraph W) : Prop :=
  IsNearOptimalColorable (fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree H)

lemma isNearOptimalColorableFor_def (H : SimpleGraph W) :
    H.IsNearOptimalColorableFor ↔
      IsNearOptimalColorable (fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree H) := Iff.rfl

lemma IsNearOptimalColorableFor.mono_left {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h₂ : H₂.IsNearOptimalColorableFor) (h : H₁ ⊴ H₂) : H₁.IsNearOptimalColorableFor :=
  h₂.mono fun _ _ hG ↦ hG.mono_right h

lemma IsNearOptimalColorableFor.congr_left {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : H₁.IsNearOptimalColorableFor ↔ H₂.IsNearOptimalColorableFor :=
  ⟨fun h ↦ h.mono_left e.symm.isIndContained, fun h ↦ h.mono_left e.isIndContained⟩

/-- The hereditary graph class $\mathrm{Free}(H_1, H_2)$ of graphs that are both induced-`H₁`-free
and induced-`H₂`-free. -/
def FreePairGraphClass (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) : GraphClass :=
  fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree H₁ ∧ G.IsInducedSubgraphFree H₂

lemma freePairGraphClass_def (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    FreePairGraphClass H₁ H₂ =
      fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree H₁ ∧ G.IsInducedSubgraphFree H₂ := rfl

@[simp, grind =] lemma freePairGraphClass_apply (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    {V₀ : Type} (G : SimpleGraph V₀) :
    FreePairGraphClass H₁ H₂ G ↔ G.IsInducedSubgraphFree H₁ ∧ G.IsInducedSubgraphFree H₂ :=
  Iff.rfl

/-- Every pair-forbidden class `FreePairGraphClass H₁ H₂` is hereditary. -/
theorem isHereditaryGraphClass_freePairGraphClass (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    IsHereditaryGraphClass (FreePairGraphClass H₁ H₂) :=
  ⟨fun _ _ _ _ e hG ↦
    ⟨(e.isInducedSubgraphFree_iff_left H₁).mp hG.1,
      (e.isInducedSubgraphFree_iff_left H₂).mp hG.2⟩,
    fun _ _ s hG ↦ ⟨hG.1.induce s, hG.2.induce s⟩⟩

/-- Symmetry of `FreePairGraphClass H₁ H₂` in the two forbidden graphs. -/
theorem freePairGraphClass_comm (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    FreePairGraphClass H₁ H₂ = FreePairGraphClass H₂ H₁ := by
  funext _ _; exact propext and_comm

/-- Near-optimal colourability of `FreePairGraphClass H₁ H₂` is symmetric in `H₁` and `H₂`. -/
theorem isNearOptimalColorable_freePairGraphClass_comm (H₁ : SimpleGraph W₁)
    (H₂ : SimpleGraph W₂) :
    IsNearOptimalColorable (FreePairGraphClass H₁ H₂) ↔
      IsNearOptimalColorable (FreePairGraphClass H₂ H₁) := by rw [freePairGraphClass_comm]

/-- Monotonicity of `FreePairGraphClass` under induced-subgraph containment `⊴`. -/
theorem freePairGraphClass_mono {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {H₁' : SimpleGraph W₁'} {H₂' : SimpleGraph W₂'} (h₁ : H₁ ⊴ H₁') (h₂ : H₂ ⊴ H₂') :
    (FreePairGraphClass H₁ H₂).Subset (FreePairGraphClass H₁' H₂') :=
  fun _ _ hG ↦ ⟨hG.1.mono_right h₁, hG.2.mono_right h₂⟩

/-- Near-optimal colourability of `FreePairGraphClass` is downward closed under `⊴`. -/
theorem IsNearOptimalColorable.mono_freePairGraphClass {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {H₁' : SimpleGraph W₁'} {H₂' : SimpleGraph W₂'}
    (h : IsNearOptimalColorable (FreePairGraphClass H₁' H₂'))
    (h₁ : H₁ ⊴ H₁') (h₂ : H₂ ⊴ H₂') :
    IsNearOptimalColorable (FreePairGraphClass H₁ H₂) := h.mono (freePairGraphClass_mono h₁ h₂)

/-- Near-optimal colourability of `FreePairGraphClass` is invariant under graph isomorphisms of the
two forbidden graphs. -/
theorem isNearOptimalColorable_freePairGraphClass_congr
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {H₁' : SimpleGraph W₁'} {H₂' : SimpleGraph W₂'}
    (e₁ : H₁ ≃g H₁') (e₂ : H₂ ≃g H₂') :
    IsNearOptimalColorable (FreePairGraphClass H₁ H₂) ↔
      IsNearOptimalColorable (FreePairGraphClass H₁' H₂') :=
  ⟨fun h ↦ h.mono_freePairGraphClass e₁.symm.isIndContained e₂.symm.isIndContained,
    fun h ↦ h.mono_freePairGraphClass e₁.isIndContained e₂.isIndContained⟩

/-- **Large-clique perfection characterization of near-optimal colourability.** A $\chi$-bounded
graph class `X` is near-optimal colourable if and only if there exists a clique threshold `g : ℕ`
such that every finite graph `G` in `X` with `g ≤ ω(G)` satisfies `χ(G) = ω(G)`. -/
theorem isNearOptimalColorable_iff_exists_forall_cliqueNum_ge {X : GraphClass}
    (hX : IsChiBoundedClass X) :
    IsNearOptimalColorable X ↔
      ∃ g : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        X G → g ≤ G.cliqueNum → G.chromaticNumber = (G.cliqueNum : ℕ∞) := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun V _ G hG hle ↦ ?_⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  · refine le_antisymm ?_ G.cliqueNum_le_chromaticNumber
    have hb : G.chromaticNumber ≤ (max c G.cliqueNum : ℕ) := hc V G hG
    rwa [max_eq_right hle] at hb
  · rcases Nat.eq_zero_or_pos g with rfl | hg_pos
    · refine ⟨0, fun V _ G hG ↦ ?_⟩
      change G.chromaticNumber ≤ (max 0 G.cliqueNum : ℕ)
      rw [hg V G hG (Nat.zero_le _), max_eq_right (Nat.zero_le _)]
    · obtain ⟨f, hf_mono, hf⟩ := hX.exists_monotone_chiBound
      refine ⟨f (g - 1), fun V _ G hG ↦ ?_⟩
      change G.chromaticNumber ≤ (max (f (g - 1)) G.cliqueNum : ℕ)
      by_cases hle : g ≤ G.cliqueNum
      · rw [hg V G hG hle]; exact Nat.cast_le.mpr (le_max_right _ _)
      · exact (hf V G hG).trans
          (Nat.cast_le.mpr ((hf_mono (by omega : G.cliqueNum ≤ g - 1)).trans (le_max_left _ _)))

/-- **Complete-graph pair characterization of $\chi$-boundedness.** For any graph `H`, the class
$\mathrm{Free}(H)$ is $\chi$-bounded if and only if for every $n \in \mathbb{N}$, the class
$\mathrm{Free}(H, K_n)$ is near-optimal colourable. -/
theorem isChiBoundedFor_iff_forall_completeGraph_isNearOptimalColorable (H : SimpleGraph W) :
    H.IsChiBoundedFor ↔
      ∀ n : ℕ, IsNearOptimalColorable (FreePairGraphClass H (⊤ : SimpleGraph (Fin n))) := by
  refine ⟨fun hH n ↦ ?_, fun h ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | _
    · exact ⟨0, fun V _ G hG ↦ absurd hG.2 (not_isInducedSubgraphFree_of_isEmpty G _)⟩
    · obtain ⟨f, hf_mono, hf⟩ := hH.exists_monotone_chiBound
      refine ⟨f (n - 1), fun V _ G hG ↦ ?_⟩
      have hcf : G.CliqueFree n := (isInducedSubgraphFree_top_iff_cliqueFree G n).mp hG.2
      have hcl : G.cliqueNum ≤ n - 1 := by
        by_contra hgt; obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
        exact hcf.mono (by omega : n ≤ G.cliqueNum) s hs
      exact (hf V G hG.1).trans (Nat.cast_le.mpr ((hf_mono hcl).trans (le_max_left _ _)))
  · choose c hc using fun ω ↦ h (ω + 1)
    refine ⟨fun ω ↦ max (c ω) ω, fun V _ G hG ↦ ?_⟩
    have hcf : G.CliqueFree (G.cliqueNum + 1) := fun s hs ↦ by
      have hle := hs.isClique.card_le_cliqueNum; rw [hs.card_eq] at hle; omega
    exact hc G.cliqueNum V G ⟨hG, (isInducedSubgraphFree_top_iff_cliqueFree G _).mpr hcf⟩

private noncomputable def forestToTreeGraph (F : SimpleGraph W) : SimpleGraph (Option W) where
  Adj a b :=
    match a, b with
    | none, some v => v = (F.connectedComponentMk v).out
    | some u, none => u = (F.connectedComponentMk u).out
    | some u, some v => F.Adj u v
    | none, none => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b; exacts [h, h, h, h.symm]⟩
  loopless := ⟨fun a h ↦ by cases a; exacts [h, F.loopless.irrefl _ h]⟩

private lemma isTree_forestToTreeGraph {F : SimpleGraph W} (hF : F.IsAcyclic) :
    (forestToTreeGraph F).IsTree := by
  let T := forestToTreeGraph F
  have hreach_none : ∀ x : Option W, T.Reachable none x := by
    rintro (_ | u)
    · exact Reachable.refl none
    · let c := F.connectedComponentMk u
      have hmk : F.connectedComponentMk c.out = c := c.out_eq
      have hrep : T.Adj none (some c.out) := by
        change c.out = (F.connectedComponentMk c.out).out
        rw [hmk]
      obtain ⟨p⟩ : F.Reachable c.out u := ConnectedComponent.exact hmk
      exact hrep.reachable.trans ⟨p.map ⟨some, fun hadj ↦ hadj⟩⟩
  have hconn : T.Connected :=
    { preconnected := fun x y ↦ (hreach_none x).symm.trans (hreach_none y), nonempty := ⟨none⟩ }
  have walk_some : ∀ {a b : Option W} (q : T.Walk a b), none ∉ q.support →
      ∀ {u v : W} (ha : a = some u) (hb : b = some v),
        ∃ qF : F.Walk u v, qF.map (⟨some, fun h ↦ h⟩ : F →g T) = q.copy ha hb := by
    intro a b q
    induction q with
    | nil =>
      intro _ u v hau hbu
      have huv : u = v := Option.some.inj (hau.symm.trans hbu)
      subst huv; subst hau; exact ⟨.nil, rfl⟩
    | @cons x y z hadj q ih =>
      intro hnone u v hxu hzv
      subst hxu
      have hy_ne : y ≠ none := fun hy ↦ hnone (List.mem_cons_of_mem _ (hy ▸ q.start_mem_support))
      obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.mp hy_ne
      obtain ⟨qF, hqF⟩ := ih (fun hm ↦ hnone (List.mem_cons_of_mem _ hm)) rfl hzv
      have hadjF : F.Adj u w := hadj
      exact ⟨.cons hadjF qF, by rw [Walk.map_cons, hqF, Walk.copy_cons]⟩
  refine ⟨hconn, ?_⟩
  intro x c hc
  classical
  by_cases hnone : none ∈ c.support
  · let c' := c.rotate none hnone
    have hc' : c'.IsCycle := hc.rotate hnone
    have ha_adj : T.Adj none c'.snd := c'.adj_snd hc'.not_nil
    have hb_adj : T.Adj none c'.penultimate := (c'.adj_penultimate hc'.not_nil).symm
    rcases h1 : c'.snd with _ | u
    · rw [h1] at ha_adj; exact ha_adj
    · rcases h2 : c'.penultimate with _ | v
      · rw [h2] at hb_adj; exact hb_adj
      · have hu_out : u = (F.connectedComponentMk u).out := by rw [h1] at ha_adj; exact ha_adj
        have hv_out : v = (F.connectedComponentMk v).out := by rw [h2] at hb_adj; exact hb_adj
        have hne_uv : u ≠ v := fun huv ↦ hc'.snd_ne_penultimate (by rw [h1, h2, huv])
        have hc'_len : 3 ≤ c'.length := hc'.three_le_length
        have htail_nn : ¬ c'.tail.Nil := by
          rw [← Walk.length_eq_zero_iff, Walk.length_tail]; omega
        let p := c'.tail.dropLast
        have hp_none : none ∉ p.support := by
          intro hmem
          have hnd : c'.support.tail.Nodup := hc'.support_nodup
          have hts : c'.tail.support = c'.support.tail := c'.support_tail_of_not_nil hc'.not_nil
          rw [← hts, ← c'.tail.support_dropLast_concat htail_nn] at hnd
          exact (List.nodup_append.mp hnd).2.2 none hmem none (List.mem_singleton_self none) rfl
        have hpen : c'.tail.penultimate = c'.penultimate := by
          change c'.tail.getVert (c'.tail.length - 1) = c'.getVert (c'.length - 1)
          rw [Walk.tail, Walk.drop_getVert, Walk.drop_length]; congr 1; omega
        obtain ⟨qF, _⟩ := walk_some p hp_none h1 (hpen.trans h2)
        have hcc : F.connectedComponentMk u = F.connectedComponentMk v :=
          ConnectedComponent.sound ⟨qF⟩
        exact hne_uv (by rw [hu_out, hv_out, hcc])
  · rcases x with _ | u
    · exact hnone c.start_mem_support
    · obtain ⟨cF, hcF⟩ := walk_some c hnone rfl rfl
      exact hF cF (Walk.IsCycle.of_map (by rw [hcF]; exact hc))

/-- Every acyclic graph (forest) embeds as an induced subgraph into a tree on `Option W`. -/
theorem exists_tree_option_isIndContained_of_isAcyclic {F : SimpleGraph W} (hF : F.IsAcyclic) :
    ∃ T : SimpleGraph (Option W), T.IsTree ∧ F ⊴ T :=
  ⟨forestToTreeGraph F, isTree_forestToTreeGraph hF, ⟨⟨⟨some, Option.some_injective W⟩, Iff.rfl⟩⟩⟩

/-- **Forest equivalence for the Gyárfás–Sumner Conjecture.** Every finite tree is $\chi$-bounded
if and only if every finite acyclic graph (forest) is $\chi$-bounded. -/
theorem gyarfasSumnerConjecture_iff_forall_isAcyclic :
    GyarfasSumnerConjecture ↔
      ∀ (W : Type) [Finite W] (F : SimpleGraph W), F.IsAcyclic → F.IsChiBoundedFor := by
  refine ⟨fun hGS W _ F hF ↦ ?_, fun h W _ T hT ↦ h W T hT.isAcyclic⟩
  obtain ⟨T, hT, hFT⟩ := exists_tree_option_isIndContained_of_isAcyclic hF
  exact (hGS (Option W) T hT).mono_left hFT

end NearOptimal

/-! ### 2. Lovász $\vartheta$-Function Reduction -/

section LovaszThetaReduction

/-- Upper bound on the clique number from an upper bound on `lovaszTheta Gᶜ`. -/
theorem cliqueNum_le_of_lovaszTheta_compl_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (h : lovaszTheta Gᶜ ≤ (k : ℝ)) :
    G.cliqueNum ≤ k := by
  classical
  exact_mod_cast (G.cliqueNum_le_lovaszTheta_compl.trans h)

/-- **Lovász $\vartheta$-function ceiling reduction for near-optimal colourable graphs.** Let `G`
be a nonempty finite simple graph satisfying `G.chromaticNumber ≤ max c G.cliqueNum` with `1 ≤ c`.
If `((c - 1 : ℕ) : ℝ) < lovaszTheta Gᶜ`, then `G.chromaticNumber = (⌈lovaszTheta Gᶜ⌉₊ : ℕ∞)`. -/
theorem chromaticNumber_eq_natCeil_lovaszTheta_compl_of_max_bound {V : Type*}
    [Fintype V] [Nonempty V] {G : SimpleGraph V} {c : ℕ} (hc : 1 ≤ c)
    (hbound : G.chromaticNumber ≤ max (c : ℕ∞) (G.cliqueNum : ℕ∞))
    (htheta : ((c - 1 : ℕ) : ℝ) < lovaszTheta Gᶜ) :
    G.chromaticNumber = (⌈lovaszTheta Gᶜ⌉₊ : ℕ∞) := by
  classical
  have hne_top : G.chromaticNumber ≠ ⊤ := chromaticNumber_ne_top_iff_exists.mpr
    ⟨Fintype.card V, G.colorable_of_fintype⟩
  have hchi_le_max : G.chromaticNumber.toNat ≤ max c G.cliqueNum := by
    have hb : (G.chromaticNumber.toNat : ℕ∞) ≤ ((max c G.cliqueNum : ℕ) : ℕ∞) := by
      rwa [ENat.natCast_toNat hne_top, natCast_max_enat]
    exact Nat.cast_le.mp hb
  have hceil_le_chi : ⌈lovaszTheta Gᶜ⌉₊ ≤ G.chromaticNumber.toNat :=
    Nat.ceil_le.mpr G.lovaszTheta_compl_le_chromaticNumber
  have hc_le_ceil : c ≤ ⌈lovaszTheta Gᶜ⌉₊ := by
    have hlt : c - 1 < ⌈lovaszTheta Gᶜ⌉₊ := Nat.lt_ceil.mpr htheta
    omega
  have homega_le_ceil : G.cliqueNum ≤ ⌈lovaszTheta Gᶜ⌉₊ := by
    have hle_real : (G.cliqueNum : ℝ) ≤ (⌈lovaszTheta Gᶜ⌉₊ : ℝ) :=
      G.cliqueNum_le_lovaszTheta_compl.trans (Nat.le_ceil _)
    exact_mod_cast hle_real
  have heq_nat : G.chromaticNumber.toNat = ⌈lovaszTheta Gᶜ⌉₊ :=
    le_antisymm (hchi_le_max.trans (max_le hc_le_ceil homega_le_ceil)) hceil_le_chi
  rw [← ENat.natCast_toNat hne_top, heq_nat]

/-- On any nonempty finite perfect graph `G`, `lovaszTheta Gᶜ` equals `(G.cliqueNum : ℝ)`. -/
theorem IsPerfect.lovaszTheta_compl_eq_cliqueNum {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} (hG : G.IsPerfect) :
    lovaszTheta Gᶜ = (G.cliqueNum : ℝ) := by
  classical
  refine le_antisymm ?_ G.cliqueNum_le_lovaszTheta_compl
  have huniv : (G.induce (Set.univ : Set V)).chromaticNumber =
      ((G.induce (Set.univ : Set V)).cliqueNum : ℕ∞) := hG Set.finite_univ
  rw [chromaticNumber_congr G.induceUnivIso, cliqueNum_congr G.induceUnivIso] at huniv
  have htoNat : G.chromaticNumber.toNat = G.cliqueNum := by rw [huniv]; rfl
  simpa [htoNat] using G.lovaszTheta_compl_le_chromaticNumber

/-- On any nonempty finite perfect graph `G`, `lovaszTheta Gᶜ` equals
`(G.chromaticNumber.toNat : ℝ)`. -/
theorem IsPerfect.lovaszTheta_compl_eq_chromaticNumber {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} (hG : G.IsPerfect) :
    lovaszTheta Gᶜ = (G.chromaticNumber.toNat : ℝ) := by
  have huniv : (G.induce (Set.univ : Set V)).chromaticNumber =
      ((G.induce (Set.univ : Set V)).cliqueNum : ℕ∞) := hG Set.finite_univ
  rw [chromaticNumber_congr G.induceUnivIso, cliqueNum_congr G.induceUnivIso] at huniv
  have htoNat : G.chromaticNumber.toNat = G.cliqueNum := by rw [huniv]; rfl
  rw [hG.lovaszTheta_compl_eq_cliqueNum, htoNat]

end LovaszThetaReduction

/-! ### 3. Comparable Vertices and Dominated-Vertex Deletion -/

section ComparableVertices

variable {V W : Type*}

/-- Two vertices `u, v` of `G` are **comparable** if one of their open neighborhoods is contained
in the other: `N_G(u) ⊆ N_G(v)` or `N_G(v) ⊆ N_G(u)`. -/
def AreComparable (G : SimpleGraph V) (u v : V) : Prop :=
  G.neighborSet u ⊆ G.neighborSet v ∨ G.neighborSet v ⊆ G.neighborSet u

lemma areComparable_def (G : SimpleGraph V) (u v : V) :
    G.AreComparable u v ↔
      G.neighborSet u ⊆ G.neighborSet v ∨ G.neighborSet v ⊆ G.neighborSet u := Iff.rfl

@[simp, grind =] lemma areComparable_iff (G : SimpleGraph V) (u v : V) :
    G.AreComparable u v ↔
      G.neighborSet u ⊆ G.neighborSet v ∨ G.neighborSet v ⊆ G.neighborSet u := Iff.rfl

lemma areComparable_refl (G : SimpleGraph V) (u : V) : G.AreComparable u u :=
  Or.inl Set.Subset.rfl

@[symm] lemma AreComparable.symm {G : SimpleGraph V} {u v : V} (h : G.AreComparable u v) :
    G.AreComparable v u := Or.symm h

lemma areComparable_comm (G : SimpleGraph V) (u v : V) :
    G.AreComparable u v ↔ G.AreComparable v u := or_comm

lemma Iso.areComparable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    H.AreComparable (e u) (e v) ↔ G.AreComparable u v := by
  have hsub : ∀ a b : V, H.neighborSet (e a) ⊆ H.neighborSet (e b) ↔
      G.neighborSet a ⊆ G.neighborSet b := fun a b ↦
    ⟨fun h x hx ↦ e.map_adj_iff.mp (h (e.map_adj_iff.mpr hx)),
     fun h y hy ↦ by
       have hy' : G.Adj a (e.symm y) := by
         simpa using (e.symm.map_adj_iff (v := e a) (w := y)).mpr hy
       simpa using (e.map_adj_iff (v := b) (w := e.symm y)).mpr (h hy')⟩
  rw [H.areComparable_iff, G.areComparable_iff, hsub u v, hsub v u]

/-- If `N_G(u) ⊆ N_G(v)`, then `u` and `v` are automatically non-adjacent in `G` (since `v ∉ N_G(v)`
by irreflexivity). -/
theorem not_adj_of_neighborSet_subset {G : SimpleGraph V} {u v : V}
    (h : G.neighborSet u ⊆ G.neighborSet v) : ¬ G.Adj u v :=
  fun huv ↦ G.loopless.irrefl v (h huv)

/-- Comparable vertices are automatically non-adjacent in `G`. -/
theorem AreComparable.not_adj {G : SimpleGraph V} {u v : V} (h : G.AreComparable u v) :
    ¬ G.Adj u v :=
  h.elim not_adj_of_neighborSet_subset fun hvu huv ↦ not_adj_of_neighborSet_subset hvu huv.symm

/-- If `u₁ ≠ u₂` and `N_G(u₁) ⊆ N_G(u₂)`, any `k`-coloring of `G - u₁` extends to `G` by assigning
`u₁` the color of `u₂`. -/
theorem colorable_iff_induce_compl_singleton_of_neighborSet_subset {G : SimpleGraph V}
    {u₁ u₂ : V} (hne : u₁ ≠ u₂) (hsub : G.neighborSet u₁ ⊆ G.neighborSet u₂) (k : ℕ) :
    (G.induce ({u₁}ᶜ : Set V)).Colorable k ↔ G.Colorable k := by
  refine ⟨fun ⟨C⟩ ↦ ?_, fun h ↦ h.induce _⟩
  classical
  refine ⟨Coloring.mk
    (fun x ↦ if hx : x = u₁ then C ⟨u₂, hne.symm⟩ else C ⟨x, hx⟩) ?_⟩
  intro x y hxy
  by_cases hx : x = u₁ <;> by_cases hy : y = u₁
  · exact absurd (hx.trans hy.symm) (G.ne_of_adj hxy)
  · subst hx; simp only [↓reduceDIte, hy]; exact C.valid (hsub hxy)
  · subst hy; simp only [hx, ↓reduceDIte]; exact C.valid (hsub hxy.symm).symm
  · simp only [hx, hy, ↓reduceDIte]; exact C.valid hxy

/-- Deleting a dominated vertex `u₁` (`u₁ ≠ u₂` with `N_G(u₁) ⊆ N_G(u₂)`) preserves the chromatic
number of `G`. -/
theorem chromaticNumber_induce_compl_singleton_of_neighborSet_subset {G : SimpleGraph V}
    {u₁ u₂ : V} (hne : u₁ ≠ u₂) (hsub : G.neighborSet u₁ ⊆ G.neighborSet u₂) :
    (G.induce ({u₁}ᶜ : Set V)).chromaticNumber = G.chromaticNumber := by
  have heq : {k : ℕ | (G.induce ({u₁}ᶜ : Set V)).Colorable k} = {k : ℕ | G.Colorable k} := by
    ext k; exact colorable_iff_induce_compl_singleton_of_neighborSet_subset hne hsub k
  rw [chromaticNumber_eq_biInf, chromaticNumber_eq_biInf]
  simp only [Set.mem_ofPred_eq] at heq ⊢
  exact iInf_congr fun k ↦ iInf_congr_Prop
    (colorable_iff_induce_compl_singleton_of_neighborSet_subset hne hsub k) fun _ ↦ rfl

/-- Deleting a dominated vertex `u₁` (`u₁ ≠ u₂` with `N_G(u₁) ⊆ N_G(u₂)`) preserves the clique
number of any finite graph `G`. -/
theorem cliqueNum_induce_compl_singleton_of_neighborSet_subset [Finite V] {G : SimpleGraph V}
    {u₁ u₂ : V} (hne : u₁ ≠ u₂) (hsub : G.neighborSet u₁ ⊆ G.neighborSet u₂) :
    (G.induce ({u₁}ᶜ : Set V)).cliqueNum = G.cliqueNum := by
  classical
  refine le_antisymm (G.cliqueNum_induce_le _) ?_
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  have hnadj : ¬ G.Adj u₁ u₂ := not_adj_of_neighborSet_subset hsub
  by_cases hu₁ : u₁ ∈ K
  · have hu₂ : u₂ ∉ K := fun hu₂ ↦ hnadj (hK.1 hu₁ hu₂ hne)
    let K' : Finset V := insert u₂ (K.erase u₁)
    have hu₂_erase : u₂ ∉ K.erase u₁ := fun h ↦ hu₂ (Finset.mem_of_mem_erase h)
    have hK'_card : K'.card = G.cliqueNum := by
      rw [Finset.card_insert_of_notMem hu₂_erase, Finset.card_erase_of_mem hu₁, hK.2]
      have : 1 ≤ K.card := Finset.card_pos.mpr ⟨u₁, hu₁⟩
      rw [← hK.2]; omega
    have hK'_cl : G.IsClique (K' : Set V) := by
      intro x hx y hy hxy
      simp only [K', Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
        Set.mem_sdiff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | ⟨hxK, hxu₁⟩ <;> rcases hy with rfl | ⟨hyK, hyu₁⟩
      · exact absurd rfl hxy
      · exact hsub (hK.1 hu₁ hyK (Ne.symm hyu₁))
      · exact (hsub (hK.1 hu₁ hxK (Ne.symm hxu₁))).symm
      · exact hK.1 hxK hyK hxy
    have hK'_sub : ∀ x ∈ K', x ≠ u₁ := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hne.symm) fun h ↦ (Finset.mem_erase.mp h).1
    let fL₁ : K' ↪ ({u₁}ᶜ : Set V) :=
      ⟨fun x ↦ ⟨x.1, hK'_sub x.1 x.2⟩,
       fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val (p := (· ∈ ({u₁}ᶜ : Set V)))) h)⟩
    let L : Finset ({u₁}ᶜ : Set V) := K'.attach.map fL₁
    have hL : (G.induce ({u₁}ᶜ : Set V)).IsClique (L : Set ({u₁}ᶜ : Set V)) := by
      intro a ha b hb hab
      obtain ⟨xa, _, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨xb, _, rfl⟩ := Finset.mem_map.mp hb
      exact hK'_cl xa.2 xb.2 (fun h ↦ hab (Subtype.ext h))
    have hle := hL.card_le_cliqueNum
    rwa [Finset.card_map, Finset.card_attach, hK'_card] at hle
  · let fL₂ : K ↪ ({u₁}ᶜ : Set V) :=
      ⟨fun x ↦ ⟨x.1, fun h ↦ hu₁ (h ▸ x.2)⟩,
       fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val (p := (· ∈ ({u₁}ᶜ : Set V)))) h)⟩
    let L : Finset ({u₁}ᶜ : Set V) := K.attach.map fL₂
    have hL : (G.induce ({u₁}ᶜ : Set V)).IsClique (L : Set ({u₁}ᶜ : Set V)) := by
      intro a ha b hb hab
      obtain ⟨xa, _, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨xb, _, rfl⟩ := Finset.mem_map.mp hb
      exact hK.1 xa.2 xb.2 (fun h ↦ hab (Subtype.ext h))
    have hle := hL.card_le_cliqueNum
    rwa [Finset.card_map, Finset.card_attach, hK.2] at hle

/-- Every finite simple graph `G` admits a vertex subset `S ⊆ V` such that `G.induce S` has no
distinct comparable vertices and preserves both `chromaticNumber` and `cliqueNum`. -/
theorem exists_induce_no_comparable_chromaticNumber_cliqueNum [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V,
      (∀ x y : S, x ≠ y → ¬ (G.induce S).AreComparable x y) ∧
        (G.induce S).chromaticNumber = G.chromaticNumber ∧
        (G.induce S).cliqueNum = G.cliqueNum := by
  classical
  suffices ∀ n : ℕ, ∀ (U : Set V), U.ncard ≤ n →
      ∃ S ⊆ U,
        (∀ x y : S, x ≠ y → ¬ (G.induce S).AreComparable x y) ∧
          (G.induce S).chromaticNumber = (G.induce U).chromaticNumber ∧
          (G.induce S).cliqueNum = (G.induce U).cliqueNum by
    obtain ⟨S, _, hcomp, hchi, hcl⟩ := this (Set.univ : Set V).ncard Set.univ le_rfl
    exact ⟨S, hcomp,
      hchi.trans (chromaticNumber_congr G.induceUnivIso),
      hcl.trans (cliqueNum_congr G.induceUnivIso)⟩
  intro n
  induction n with
  | zero =>
    intro U hU
    refine ⟨U, Set.Subset.rfl, ?_, rfl, rfl⟩
    have hU0 : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp (Nat.eq_zero_of_le_zero hU)
    rintro ⟨x, hx⟩
    exact absurd (hU0 ▸ hx) (Set.notMem_empty x)
  | succ n ih =>
    intro U hU
    by_cases hex : ∃ x y : U, x ≠ y ∧ (G.induce U).AreComparable x y
    · obtain ⟨x, y, hxy, hcomp⟩ := hex
      obtain ⟨u₁, u₂, hne, hsub⟩ : ∃ u₁ u₂ : U, u₁ ≠ u₂ ∧
          (G.induce U).neighborSet u₁ ⊆ (G.induce U).neighborSet u₂ :=
        hcomp.elim (fun h ↦ ⟨x, y, hxy, h⟩) (fun h ↦ ⟨y, x, hxy.symm, h⟩)
      let U' : Set V := U \ {u₁.1}
      have hU'_ncard : U'.ncard ≤ n := by
        have hdiff : U'.ncard = U.ncard - 1 := Set.ncard_sdiff_singleton_of_mem u₁.2
        have hpos : 1 ≤ U.ncard := (Set.ncard_pos (Set.toFinite U)).mpr ⟨u₁.1, u₁.2⟩
        omega
      let iso : G.induce U' ≃g (G.induce U).induce ({u₁}ᶜ : Set U) :=
        { toFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, fun h ↦ z.2.2 (congrArg Subtype.val h)⟩
          invFun := fun z ↦ ⟨z.1.1, ⟨z.1.2, fun h ↦ z.2 (Subtype.ext h)⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      have hchi_step : (G.induce U').chromaticNumber = (G.induce U).chromaticNumber :=
        (chromaticNumber_congr iso).trans
          (chromaticNumber_induce_compl_singleton_of_neighborSet_subset hne hsub)
      have hcl_step : (G.induce U').cliqueNum = (G.induce U).cliqueNum :=
        (cliqueNum_congr iso).trans
          (cliqueNum_induce_compl_singleton_of_neighborSet_subset hne hsub)
      obtain ⟨S, hSU', hS_comp, hS_chi, hS_cl⟩ := ih U' hU'_ncard
      exact ⟨S, hSU'.trans Set.sdiff_subset, hS_comp,
        hS_chi.trans hchi_step, hS_cl.trans hcl_step⟩
    · push Not at hex
      exact ⟨U, Set.Subset.rfl, hex, rfl, rfl⟩

end ComparableVertices

/-! ### 4. Linear Forests and Chordless Cycle Extraction -/

section LinearForests

variable {V W : Type*}

/-- A graph `G` is a **linear forest** if it is acyclic, locally finite (every neighbor set is
finite), and every vertex has at most `2` neighbors. -/
def IsLinearForest (G : SimpleGraph V) : Prop :=
  G.IsAcyclic ∧ ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ 2

lemma isLinearForest_def (G : SimpleGraph V) :
    G.IsLinearForest ↔
      G.IsAcyclic ∧ ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ 2 := Iff.rfl

/-- On a finite vertex type, `G.IsLinearForest` simplifies to acyclicity and maximum degree at most
`2`. -/
theorem isLinearForest_iff_of_finite [Finite V] (G : SimpleGraph V) :
    G.IsLinearForest ↔ G.IsAcyclic ∧ ∀ v : V, (G.neighborSet v).ncard ≤ 2 :=
  and_congr_right fun _ ↦ ⟨fun h v ↦ (h v).2, fun h v ↦ ⟨Set.toFinite _, h v⟩⟩

/-- Claw-freeness is equivalent to induced-`optionStarGraph 3`-freeness on every simple graph. -/
theorem isClawFree_iff_isInducedSubgraphFree_optionStarGraph_three (G : SimpleGraph V) :
    G.IsClawFree ↔ G.IsInducedSubgraphFree (optionStarGraph 3) := by
  rw [isClawFree_iff, isInducedSubgraphFree_iff]
  refine ⟨fun h ↦ ⟨fun f ↦ ?_⟩, fun h v t ht hnt ↦ ?_⟩
  · classical
    let s : Finset V := Finset.univ.image (fun i : Fin 3 ↦ f (some i))
    have hinj : Function.Injective (fun i : Fin 3 ↦ f (some i)) :=
      fun _ _ heq ↦ Option.some.inj (f.injective heq)
    have hs_sub : (s : Set V) ⊆ G.neighborSet (f none) := fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact f.map_rel_iff'.mpr (optionStarGraph_adj_none_some 3 i)
    have hs_ind : G.IsNIndepSet 3 s := ⟨fun x hx y hy _ hadj ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact not_optionStarGraph_adj_some_some 3 i j (f.map_rel_iff'.mp hadj),
      by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
    exact h (f none) s hs_sub hs_ind
  · classical
    obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (by simp [hnt.2] : Fintype.card t = 3)
    let φ : Option (Fin 3) → V
      | none => v
      | some i => (e.symm i).1
    have hφ_inj : Function.Injective φ := by
      rintro (_ | i) (_ | j) heq
      · rfl
      · dsimp [φ] at heq
        have hv : G.Adj v (e.symm j).1 := ht (e.symm j).2
        rw [← heq] at hv; exact (G.loopless.irrefl v hv).elim
      · dsimp [φ] at heq
        have hv : G.Adj v (e.symm i).1 := ht (e.symm i).2
        rw [heq] at hv; exact (G.loopless.irrefl v hv).elim
      · exact congrArg some (e.symm.injective (Subtype.ext heq))
    refine h.false ⟨⟨φ, hφ_inj⟩, fun {a b} ↦ ?_⟩
    rcases a with _ | i <;> rcases b with _ | j
    · simp [φ]
    · simp only [φ, optionStarGraph_adj_none_some, iff_true]; exact ht (e.symm j).2
    · simp only [φ, optionStarGraph_adj_some_none, iff_true]; exact (ht (e.symm i).2).symm
    · simp only [φ, not_optionStarGraph_adj_some_some, iff_false]
      exact fun hadj ↦ hnt.1 (e.symm i).2 (e.symm j).2 (G.ne_of_adj hadj) hadj

/-- **Claw-free characterization of linear forests.** On any simple graph `G`, `G` is a linear
forest if and only if `G` is acyclic and claw-free. -/
theorem isLinearForest_iff_isAcyclic_and_isClawFree (G : SimpleGraph V) :
    G.IsLinearForest ↔ G.IsAcyclic ∧ G.IsClawFree := by
  rw [isLinearForest_def, isClawFree_iff]
  refine and_congr_right fun hA ↦ ⟨fun hdeg v t ht hnt ↦ ?_, fun hclaw v ↦ ?_⟩
  · have hle := Set.ncard_le_ncard ht (hdeg v).1
    rw [Set.ncard_coe_finset, hnt.2] at hle
    have := (hdeg v).2; omega
  · classical
    by_contra hbad
    have hex3 : ∃ t : Finset V, (t : Set V) ⊆ G.neighborSet v ∧ t.card = 3 := by
      by_cases hfin : (G.neighborSet v).Finite
      · have hgt : 3 ≤ (G.neighborSet v).ncard := by
          by_contra hlt; exact hbad ⟨hfin, by omega⟩
        obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq
          (by rwa [← Set.ncard_eq_toFinset_card _ hfin] : 3 ≤ hfin.toFinset.card)
        exact ⟨t, fun x hx ↦ hfin.mem_toFinset.mp (ht_sub hx), ht_card⟩
      · have hinf : (G.neighborSet v).Infinite := hfin
        exact hinf.exists_subset_card_eq 3
    obtain ⟨t, ht_sub, ht_card⟩ := hex3
    have ht_ind : G.IsIndepSet (t : Set V) := fun x hx y hy _ hadj ↦ by
      have hvx : G.Adj v x := ht_sub hx
      have hvy : G.Adj v y := ht_sub hy
      have hp1 : (Walk.cons hvx (Walk.cons hadj Walk.nil)).IsPath := by
        rw [Walk.isPath_def]; simp [hvx.ne, hadj.ne, hvy.ne]
      have hp2 : (Walk.cons hvy Walk.nil).IsPath := by rw [Walk.isPath_def]; simp [hvy.ne]
      have hlen := congrArg (fun p : G.Path v y ↦ p.1.length)
        ((hA.subsingleton_path v y).elim ⟨_, hp1⟩ ⟨_, hp2⟩)
      simp at hlen
    exact hclaw v t ht_sub ⟨ht_ind, ht_card⟩

/-- Equivalent characterization via induced-`optionStarGraph 3`-freeness. -/
theorem isLinearForest_iff_isAcyclic_and_optionStarGraph_three_free (G : SimpleGraph V) :
    G.IsLinearForest ↔ G.IsAcyclic ∧ G.IsInducedSubgraphFree (optionStarGraph 3) := by
  rw [isLinearForest_iff_isAcyclic_and_isClawFree,
    isClawFree_iff_isInducedSubgraphFree_optionStarGraph_three]

/-- Negation characterization of linear forests: `G` fails to be a linear forest iff `G` contains a
cycle or a claw. -/
theorem not_isLinearForest_iff (G : SimpleGraph V) :
    ¬ G.IsLinearForest ↔ ¬ G.IsAcyclic ∨ ¬ G.IsClawFree := by
  rw [isLinearForest_iff_isAcyclic_and_isClawFree, not_and_or]

/-- Linear forests are closed downwards under induced embeddings. -/
theorem IsLinearForest.of_embedding {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (h : G₂.IsLinearForest) (f : G₁ ↪g G₂) : G₁.IsLinearForest := by
  rw [isLinearForest_iff_isAcyclic_and_optionStarGraph_three_free] at h ⊢
  exact ⟨h.1.comap f.toHom f.injective, h.2.of_embedding f⟩

/-- Linear forests are hereditary under `SimpleGraph.induce`. -/
theorem IsLinearForest.induce {G : SimpleGraph V} (h : G.IsLinearForest) (S : Set V) :
    (G.induce S).IsLinearForest := h.of_embedding (Embedding.induce S)

/-- Graph isomorphisms preserve linear forests. -/
theorem Iso.isLinearForest_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    G₁.IsLinearForest ↔ G₂.IsLinearForest :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Every path graph `pathGraph n` is a linear forest. -/
theorem isLinearForest_pathGraph (n : ℕ) : (pathGraph n).IsLinearForest := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [isLinearForest_iff_of_finite]
    exact ⟨fun u ↦ Fin.elim0 u, fun u ↦ Fin.elim0 u⟩
  · rw [isLinearForest_iff_of_finite]
    refine ⟨(isTree_pathGraph.mpr hn.ne').isAcyclic, fun v ↦ ?_⟩
    have hsub : (pathGraph n).neighborSet v ⊆
        {w : Fin n | (v : ℕ) + 1 = (w : ℕ) ∨ (w : ℕ) + 1 = (v : ℕ)} := fun w hw ↦ by
      rwa [mem_neighborSet, pathGraph_adj] at hw
    let S : Finset (Fin n) :=
      (if h1 : v.1 + 1 < n then {⟨v.1 + 1, h1⟩} else ∅) ∪
      (if h2 : 1 ≤ v.1 then {⟨v.1 - 1, by omega⟩} else ∅)
    have hS : {w : Fin n | (v : ℕ) + 1 = (w : ℕ) ∨ (w : ℕ) + 1 = (v : ℕ)} ⊆ (S : Set (Fin n)) := by
      intro w hw
      simp only [S, Finset.coe_union, Set.mem_union]
      rcases hw with hw1 | hw2
      · refine Or.inl ?_
        have hlt : v.1 + 1 < n := hw1 ▸ w.2
        simp [hlt, Fin.ext_iff, hw1.symm]
      · refine Or.inr ?_
        have hge : 1 ≤ v.1 := by omega
        simp [hge, Fin.ext_iff]; omega
    calc ((pathGraph n).neighborSet v).ncard
        ≤ (S : Set (Fin n)).ncard := Set.ncard_le_ncard (hsub.trans hS) (Set.toFinite _)
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ (if h1 : v.1 + 1 < n then ({⟨v.1 + 1, h1⟩} : Finset (Fin n)).card else 0) +
          (if h2 : 1 ≤ v.1 then ({⟨v.1 - 1, by omega⟩} : Finset (Fin n)).card else 0) := by
          refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_) <;> (split_ifs <;> simp)
      _ ≤ 1 + 1 := add_le_add (by split_ifs <;> simp) (by split_ifs <;> simp)
      _ = 2 := rfl

/-- **Path-component characterization of finite linear forests.** A finite graph `G` is a linear
forest if and only if every connected component `c : G.ConnectedComponent` induces a graph
isomorphic to `pathGraph m` for some `1 ≤ m`. -/
theorem isLinearForest_iff_forall_connectedComponent_iso_pathGraph [Finite V] (G : SimpleGraph V) :
    G.IsLinearForest ↔
      ∀ c : G.ConnectedComponent, ∃ m : ℕ, 1 ≤ m ∧ Nonempty (G.induce c.supp ≃g pathGraph m) := by
  classical
  refine ⟨fun hLF c ↦ ?_, fun hcomp ↦ ?_⟩
  · have hLF_c : (G.induce c.supp).IsLinearForest := hLF.induce c.supp
    have : Fintype c.supp := Fintype.ofFinite _
    have htree : (G.induce c.supp).IsTree := ⟨c.connected_toSimpleGraph, hLF_c.1⟩
    have hdeg : ∀ x : c.supp, (G.induce c.supp).degree x ≤ 2 := fun x ↦ by
      rw [← ncard_neighborSet]; exact (hLF_c.2 x).2
    exact ⟨Fintype.card c.supp, Fintype.card_pos_iff.mpr htree.connected.nonempty,
      htree.nonempty_iso_pathGraph_of_degree_le_two hdeg⟩
  · rw [isLinearForest_iff_isAcyclic_and_optionStarGraph_three_free]
    have hcomp_lf : ∀ c : G.ConnectedComponent, (G.induce c.supp).IsLinearForest := fun c ↦ by
      obtain ⟨m, _, ⟨e⟩⟩ := hcomp c
      exact e.isLinearForest_iff.mpr (isLinearForest_pathGraph m)
    refine ⟨?_, ?_⟩
    · intro u cyc hcyc
      let c := G.connectedComponentMk u
      have hsub : ∀ z ∈ cyc.support, z ∈ c.supp := fun z hz ↦ by
        rw [ConnectedComponent.mem_supp_iff]
        exact (ConnectedComponent.sound (cyc.takeUntil z hz).reachable).symm
      let cyc_c := cyc.induce c.supp hsub
      have hcyc_c : cyc_c.IsCycle := Walk.IsCycle.of_map (Walk.map_induce cyc hsub ▸ hcyc)
      exact (hcomp_lf c).1 cyc_c hcyc_c
    · rw [isInducedSubgraphFree_iff]
      refine ⟨fun f ↦ ?_⟩
      let c := G.connectedComponentMk (f none)
      have h0 : f none ∈ c.supp := rfl
      have hmem : ∀ x : Option (Fin 3), f x ∈ c.supp := by
        rintro (_ | i)
        · exact h0
        · exact c.mem_supp_of_adj_mem_supp h0
            (f.map_rel_iff'.mpr (optionStarGraph_adj_none_some 3 i))
      let f' : optionStarGraph 3 ↪g G.induce c.supp :=
        ⟨⟨fun x ↦ ⟨f x, hmem x⟩, fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩,
          fun {_ _} ↦ f.map_rel_iff'⟩
      have hfree_c := ((isLinearForest_iff_isAcyclic_and_optionStarGraph_three_free _).mp
        (hcomp_lf c)).2
      exact (isInducedSubgraphFree_iff _ _).mp hfree_c |>.false f'

/-- Four-way equivalence (`List.TFAE`) for finite linear forests. -/
theorem tfae_isLinearForest [Finite V] (G : SimpleGraph V) :
    [G.IsLinearForest,
     G.IsAcyclic ∧ G.IsClawFree,
     G.IsAcyclic ∧ G.IsInducedSubgraphFree (optionStarGraph 3),
     ∀ c : G.ConnectedComponent,
       ∃ m : ℕ, 1 ≤ m ∧ Nonempty (G.induce c.supp ≃g pathGraph m)].TFAE := by
  tfae_have 1 ↔ 2 := G.isLinearForest_iff_isAcyclic_and_isClawFree
  tfae_have 1 ↔ 3 := G.isLinearForest_iff_isAcyclic_and_optionStarGraph_three_free
  tfae_have 1 ↔ 4 := G.isLinearForest_iff_forall_connectedComponent_iso_pathGraph
  tfae_finish

private lemma isAcyclic_of_isChordal_of_cliqueNum_le_two :
    ∀ (n : ℕ) {U : Type*} [Fintype U] (J : SimpleGraph U),
      Fintype.card U ≤ n → J.IsChordal → J.cliqueNum ≤ 2 → J.IsAcyclic
  | 0, U, _, _, hcard, _, _ => by
    have : IsEmpty U := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hcard)
    exact fun w ↦ isEmptyElim w
  | n + 1, U, _, J, hcard, hJ_ch, hJ_cl => by
    classical
    rcases isEmpty_or_nonempty U with _ | hNE
    · exact fun w ↦ isEmptyElim w
    · obtain ⟨v, _, hv_deg⟩ := hJ_ch.exists_isSimplicial_degree_add_one_le_cliqueNum
      have hv_le1 : J.degree v ≤ 1 := by omega
      let U' : Set U := {v}ᶜ
      let fU' : Fintype U' := Fintype.ofFinite U'
      have hcard' : Fintype.card U' ≤ n := by
        have hc1 : Fintype.card U' = Fintype.card U - 1 := by simp [U']
        have hp1 : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr hNE
        omega
      have hJ'_acyc := isAcyclic_of_isChordal_of_cliqueNum_le_two n (J.induce U') hcard'
        (hJ_ch.induce U') ((J.cliqueNum_induce_le U').trans hJ_cl)
      intro w cyc hcyc
      by_cases hv_mem : v ∈ cyc.support
      · let cyc' := cyc.rotate v hv_mem
        have hcyc' : cyc'.IsCycle := hcyc.rotate hv_mem
        have hadj1 : J.Adj v cyc'.snd := cyc'.adj_snd hcyc'.not_nil
        have hadj2 : J.Adj v cyc'.penultimate := (cyc'.adj_penultimate hcyc'.not_nil).symm
        have hpair : ({cyc'.snd, cyc'.penultimate} : Finset U) ⊆ J.neighborFinset v := fun z hz ↦
          (Finset.mem_insert.mp hz).elim
            (fun h ↦ h ▸ (mem_neighborFinset J v _).mpr hadj1)
            (fun h ↦ Finset.mem_singleton.mp h ▸ (mem_neighborFinset J v _).mpr hadj2)
        have hcard2 : 2 ≤ (J.neighborFinset v).card :=
          Finset.card_pair hcyc'.snd_ne_penultimate ▸ Finset.card_le_card hpair
        rw [card_neighborFinset_eq_degree] at hcard2; omega
      · have hsubU' : ∀ z ∈ cyc.support, z ∈ U' := fun _ hz hzv ↦ hv_mem (hzv ▸ hz)
        exact hJ'_acyc (cyc.induce U' hsubU')
          (Walk.IsCycle.of_map (Walk.map_induce cyc hsubU' ▸ hcyc))

/-- **Chordless cycle extraction.** Every non-acyclic graph `G` contains an induced copy of
`cycleGraph m` for some `3 ≤ m`. -/
theorem exists_cycleGraph_embedding_of_not_isAcyclic {G : SimpleGraph V} (h : ¬ G.IsAcyclic) :
    ∃ m : ℕ, 3 ≤ m ∧ Nonempty (cycleGraph m ↪g G) := by
  classical
  by_cases hcf : G.CliqueFree 3
  · have hnch : ¬ G.IsChordal := fun hch ↦ by
      rw [not_isAcyclic_iff_exists_isCycle] at h
      obtain ⟨_, c, hc⟩ := h
      let S : Finset V := c.support.toFinset
      have hsub : ∀ z ∈ c.support, z ∈ (S : Set V) := fun _ hz ↦ List.mem_toFinset.mpr hz
      have hnot_acyc : ¬ (G.induce (S : Set V)).IsAcyclic := fun hA ↦
        hA (c.induce (S : Set V) hsub) (Walk.IsCycle.of_map (Walk.map_induce c hsub ▸ hc))
      let fS : Fintype S := Fintype.ofFinite S
      have hcf_S : (G.induce (S : Set V)).CliqueFree 3 :=
        hcf.comap (Embedding.induce (S : Set V)).toCopy.isContained
      have hcl_le2 : (G.induce (S : Set V)).cliqueNum ≤ 2 := by
        by_contra hgt; obtain ⟨K, hK⟩ := (G.induce (S : Set V)).exists_isNClique_cliqueNum
        exact hcf_S.mono (by omega : 3 ≤ (G.induce (S : Set V)).cliqueNum) K hK
      exact hnot_acyc (isAcyclic_of_isChordal_of_cliqueNum_le_two (Fintype.card S)
        (G.induce (S : Set V)) le_rfl (hch.induce _) hcl_le2)
    rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding] at hnch
    push Not at hnch
    obtain ⟨m, hm4, hne⟩ := hnch
    exact ⟨m, by omega, hne⟩
  · have hnotfree : ¬ G.IsInducedSubgraphFree (⊤ : SimpleGraph (Fin 3)) :=
      mt (isInducedSubgraphFree_top_iff_cliqueFree G 3).mp hcf
    rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hnotfree
    obtain ⟨f⟩ := hnotfree
    let iso3 : cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) :=
      { toEquiv := Equiv.refl (Fin 3)
        map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide }
    exact ⟨3, le_rfl, ⟨f.comp iso3.toEmbedding⟩⟩

end LinearForests

/-! ### 5. Wagon's Theorem on $2K_2$-Free Graphs -/

section WagonTheorem

/-- **Wagon's theorem (1980), clique-free form.** Every finite induced-$2K_2$-free and
$(\omega + 1)$-clique-free simple graph is $\binom{\omega + 1}{2}$-colorable. -/
theorem colorable_choose_add_one_two_of_twoK2Graph_free_of_cliqueFree {V : Type*} [Finite V]
    {G : SimpleGraph V} {ω : ℕ} (hfree : G.IsInducedSubgraphFree twoK2Graph)
    (hcf : G.CliqueFree (ω + 1)) : G.Colorable (Nat.choose (ω + 1) 2) := by
  classical
  let k := G.cliqueNum
  have hk_le : k ≤ ω := by
    by_contra hgt; obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
    exact hcf.mono (by omega : ω + 1 ≤ k) K hK
  suffices G.Colorable (Nat.choose (k + 1) 2) from
    this.mono (Nat.choose_le_choose 2 (Nat.add_le_add_right hk_le 1))
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hcf1 : G.CliqueFree 1 := fun s hs ↦ by
      have hle := hs.isClique.card_le_cliqueNum; rw [hs.card_eq] at hle; omega
    have : IsEmpty V := cliqueFree_one.mp hcf1
    exact Colorable.of_isEmpty _
  · obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
    have hK_card : K.card = k := hK.2
    obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (by simp [hK_card] : Fintype.card K = k)
    let v : Fin k → V := fun i ↦ (e.symm i).1
    have hv_mem : ∀ i : Fin k, v i ∈ K := fun i ↦ (e.symm i).2
    have hv_inj : Function.Injective v := fun _ _ h ↦ e.symm.injective (Subtype.ext h)
    have hv_adj : ∀ {i j : Fin k}, i ≠ j → G.Adj (v i) (v j) :=
      fun hij ↦ hK.1 (hv_mem _) (hv_mem _) (hv_inj.ne hij)
    let Pairs := (Finset.univ : Finset (Fin k)).powersetCard 2
    let U : Fin k → Set V := fun i ↦
      {x : V | x = v i ∨ (x ∉ K ∧ ¬ G.Adj x (v i) ∧ ∀ j : Fin k, j ≠ i → G.Adj x (v j))}
    let S : Pairs → Set V := fun p ↦ {x : V | x ∉ K ∧ ∀ i ∈ p.1, ¬ G.Adj x (v i)}
    have mem_to_idx : ∀ {z : V} (hz : z ∈ K), z = v (e ⟨z, hz⟩) :=
      fun hz ↦ congrArg Subtype.val (e.symm_apply_apply ⟨_, hz⟩).symm
    have hU_indep : ∀ i : Fin k, G.IsIndepSet (U i) := by
      intro i x hx y hy hxy hadj
      rcases hx with rfl | ⟨hxK, hx_na, hx_all⟩ <;>
        rcases hy with rfl | ⟨hyK, hy_na, hy_all⟩
      · exact hxy rfl
      · exact hy_na hadj.symm
      · exact hx_na hadj
      · let K' : Finset V := insert x (insert y (K.erase (v i)))
        have hx_not_in : x ∉ insert y (K.erase (v i)) := by
          rw [Finset.mem_insert, Finset.mem_erase]
          rintro (rfl | ⟨_, h⟩); exacts [hxy rfl, hxK h]
        have hy_not_in : y ∉ K.erase (v i) := fun h ↦ hyK (Finset.mem_of_mem_erase h)
        have hK'_cl : G.IsClique (K' : Set V) := by
          intro a ha b hb hab
          simp only [K', Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
            Set.mem_sdiff, Set.mem_singleton_iff] at ha hb
          have idx_ne : ∀ {z : V} (hzK : z ∈ K), z ≠ v i → e ⟨z, hzK⟩ ≠ i :=
            fun hzK hzne hji ↦ hzne (hji ▸ mem_to_idx hzK)
          rcases ha with rfl | rfl | ⟨haK, hane⟩ <;>
            rcases hb with rfl | rfl | ⟨hbK, hbne⟩
          · exact absurd rfl hab
          · exact hadj
          · rw [mem_to_idx hbK]; exact hx_all _ (idx_ne hbK hbne)
          · exact hadj.symm
          · exact absurd rfl hab
          · rw [mem_to_idx hbK]; exact hy_all _ (idx_ne hbK hbne)
          · rw [mem_to_idx haK]; exact (hx_all _ (idx_ne haK hane)).symm
          · rw [mem_to_idx haK]; exact (hy_all _ (idx_ne haK hane)).symm
          · exact hK.1 haK hbK hab
        have hle := hK'_cl.card_le_cliqueNum
        rw [Finset.card_insert_of_notMem hx_not_in, Finset.card_insert_of_notMem hy_not_in,
          Finset.card_erase_of_mem (hv_mem i), hK_card] at hle; omega
    have hS_indep : ∀ p : Pairs, G.IsIndepSet (S p) := by
      intro p x ⟨_, hx⟩ y ⟨_, hy⟩ _ hadj
      obtain ⟨i, j, hij, hp_eq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp p.2).2
      have hi : i ∈ p.1 := hp_eq ▸ Finset.mem_insert_self i {j}
      have hj : j ∈ p.1 := hp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      exact (isInducedSubgraphFree_iff G twoK2Graph).mp hfree |>.false
        (twoK2GraphEmbedding hadj (hv_adj hij) (hx i hi) (hx j hj) (hy i hi) (hy j hj))
    have hcov : ∀ x : V, (∃ i : Fin k, x ∈ U i) ∨ ∃ p : Pairs, x ∈ S p := by
      intro x
      by_cases hxK : x ∈ K
      · exact Or.inl ⟨e ⟨x, hxK⟩, Or.inl (mem_to_idx hxK)⟩
      · let nonNbrs : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ ¬ G.Adj x (v i))
        have hnonNbrs_ne : nonNbrs.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hall : ∀ i : Fin k, G.Adj x (v i) := fun i ↦ by
            by_contra hna
            exact Finset.notMem_empty i (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hna⟩)
          have hcl : G.IsClique ((insert x K : Finset V) : Set V) := by
            intro a ha b hb hab
            rcases Finset.mem_insert.mp ha with rfl | haK <;>
              rcases Finset.mem_insert.mp hb with rfl | hbK
            · exact absurd rfl hab
            · rw [mem_to_idx hbK]; exact hall _
            · rw [mem_to_idx haK]; exact (hall _).symm
            · exact hK.1 haK hbK hab
          have hle := hcl.card_le_cliqueNum
          rw [Finset.card_insert_of_notMem hxK, hK_card] at hle; omega
        by_cases hcard1 : nonNbrs.card ≤ 1
        · obtain ⟨i, hi⟩ := hnonNbrs_ne
          refine Or.inl ⟨i, Or.inr ⟨hxK, (Finset.mem_filter.mp hi).2, fun j hji ↦ ?_⟩⟩
          by_contra hna
          have hj : j ∈ nonNbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hna⟩
          have : 2 ≤ nonNbrs.card := Finset.card_pair hji ▸ Finset.card_le_card
            (Finset.insert_subset_iff.mpr ⟨hj, Finset.singleton_subset_iff.mpr hi⟩)
          omega
        · obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ nonNbrs.card)
          refine Or.inr ⟨⟨t, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, ht_card⟩⟩, hxK, ?_⟩
          exact fun i hi ↦ (Finset.mem_filter.mp (ht_sub hi)).2
    let Idx := Fin k ⊕ Pairs
    let P : Idx → Set V
      | .inl i => U i
      | .inr p => S p
    have hP_indep : ∀ idx : Idx, G.IsIndepSet (P idx)
      | .inl i => hU_indep i
      | .inr p => hS_indep p
    have hP_color : ∀ idx : Idx, (G.induce (P idx)).Colorable 1 := fun idx ↦ by
      have hbot : G.induce (P idx) = ⊥ := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨fun hadj ↦ hP_indep idx ha hb (G.ne_of_adj hadj) hadj, False.elim⟩
      exact hbot ▸ ⟨Coloring.mk (fun _ ↦ 0) (by simp)⟩
    have huniv : (Set.univ : Set V) ⊆ ⋃ idx ∈ (Finset.univ : Finset Idx), P idx := fun x _ ↦ by
      simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
      exact (hcov x).elim (fun ⟨i, hi⟩ ↦ ⟨.inl i, hi⟩) (fun ⟨p, hp⟩ ↦ ⟨.inr p, hp⟩)
    have hcol_sum := colorable_induce_of_subset_biUnion huniv fun idx _ ↦ hP_color idx
    have hsum_eq : (∑ _idx ∈ (Finset.univ : Finset Idx), 1) = Nat.choose (k + 1) 2 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, Nat.choose_succ_succ k 1, Nat.choose_one_right, add_comm]
    rw [hsum_eq] at hcol_sum
    exact hcol_sum.of_hom G.induceUnivIso.symm.toHom

/-- **Wagon's theorem (1980), colorability form.** Every finite induced-$2K_2$-free simple graph
`G` is $\binom{\omega(G) + 1}{2}$-colorable. -/
theorem colorable_choose_add_one_two_of_twoK2Graph_free {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : G.IsInducedSubgraphFree twoK2Graph) :
    G.Colorable (Nat.choose (G.cliqueNum + 1) 2) := by
  refine colorable_choose_add_one_two_of_twoK2Graph_free_of_cliqueFree h (fun s hs ↦ ?_)
  have hle := hs.isClique.card_le_cliqueNum; rw [hs.card_eq] at hle; omega

/-- **Wagon's theorem (1980), chromatic-number form.** Every finite induced-$2K_2$-free simple
graph `G` satisfies $\chi(G) \le \binom{\omega(G) + 1}{2}$. -/
theorem chromaticNumber_le_choose_cliqueNum_add_one_of_twoK2Graph_free {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : G.IsInducedSubgraphFree twoK2Graph) :
    G.chromaticNumber ≤ (Nat.choose (G.cliqueNum + 1) 2 : ℕ∞) :=
  chromaticNumber_le_iff_colorable.mpr (colorable_choose_add_one_two_of_twoK2Graph_free h)

/-- `twoK2Graph` is $\chi$-bounded with explicit quadratic binding function
$\omega \mapsto \binom{\omega + 1}{2}$. -/
theorem isChiBoundedForWith_twoK2Graph :
    twoK2Graph.IsChiBoundedForWith (fun ω ↦ Nat.choose (ω + 1) 2) :=
  fun _ _ _ h ↦ chromaticNumber_le_choose_cliqueNum_add_one_of_twoK2Graph_free h

/-- The class of $2K_2$-free graphs is $\chi$-bounded. -/
theorem isChiBoundedFor_twoK2Graph : twoK2Graph.IsChiBoundedFor :=
  ⟨_, isChiBoundedForWith_twoK2Graph⟩

end WagonTheorem

/-! ### 6. Complete Multipartite Graphs and Olariu's Paw-Free Theorem -/

section OlariuPawFree

variable {V W : Type*}

/-- Every complete multipartite graph is Berge-perfect. -/
theorem IsCompleteMultipartite.isPerfect {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) :
    G.IsPerfect := hG.isCograph.isPerfect

/-- Every finite complete multipartite graph satisfies `χ(G) = ω(G)`. -/
theorem IsCompleteMultipartite.chromaticNumber_eq_cliqueNum [Finite V] {G : SimpleGraph V}
    (hG : G.IsCompleteMultipartite) :
    G.chromaticNumber = (G.cliqueNum : ℕ∞) := hG.isCograph.chromaticNumber_eq_cliqueNum

/-- Complete multipartiteness is equivalent to induced-`(pathGraph 3)ᶜ`-freeness. -/
theorem isCompleteMultipartite_iff_isInducedSubgraphFree_compl_pathGraph_three
    (G : SimpleGraph V) :
    G.IsCompleteMultipartite ↔ G.IsInducedSubgraphFree (pathGraph 3)ᶜ := by
  rw [isInducedSubgraphFree_iff]
  exact ⟨fun h ↦ ⟨fun f ↦ not_isCompleteMultipartite_of_pathGraph3ComplEmbedding f h⟩,
    fun h ↦ by_contra fun hnot ↦ h.false (pathGraph3ComplEmbeddingOf hnot)⟩

/-- Canonical graph isomorphism identifying `pawGraph` on `Fin 4` with the join
`((pathGraph 2 ⊕g pathGraph 1).join (pathGraph 1))` ($(K_2 + K_1) \vee K_1$). -/
def pawGraphIsoJoinSumPathGraph :
    pawGraph ≃g ((pathGraph 2 ⊕g pathGraph 1).join (pathGraph 1)) where
  toFun | 0 => .inl (.inl 0) | 1 => .inl (.inl 1) | 2 => .inr 0 | 3 => .inl (.inr 0)
  invFun | .inl (.inl 0) => 0 | .inl (.inl 1) => 1 | .inl (.inr 0) => 3 | .inr 0 => 2
  left_inv u := by fin_cases u <;> rfl
  right_inv v := by rcases v with (u | u) | u <;> fin_cases u <;> rfl
  map_rel_iff' {u v} := by fin_cases u <;> fin_cases v <;> simp [pawGraph_adj, pathGraph_adj]

@[simp] theorem pawGraphIsoJoinSumPathGraph_zero :
    pawGraphIsoJoinSumPathGraph 0 = .inl (.inl 0) := rfl

@[simp] theorem pawGraphIsoJoinSumPathGraph_one :
    pawGraphIsoJoinSumPathGraph 1 = .inl (.inl 1) := rfl

@[simp] theorem pawGraphIsoJoinSumPathGraph_two :
    pawGraphIsoJoinSumPathGraph 2 = .inr 0 := rfl

@[simp] theorem pawGraphIsoJoinSumPathGraph_three :
    pawGraphIsoJoinSumPathGraph 3 = .inl (.inr 0) := rfl

/-- Construct an induced embedding `pawGraph ↪g G` from a triangle `{a, b, c}` and a pendant vertex
`d` adjacent to `c` and non-adjacent to `a` and `b`. -/
def pawGraphEmbedding {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) :
    pawGraph ↪g G where
  toFun | 0 => a | 1 => b | 2 => c | 3 => d
  inj' := by
    have had_ne : a ≠ d := fun h ↦ hnbd (h ▸ hab.symm)
    have hbd_ne : b ≠ d := fun h ↦ hnad (h ▸ hab)
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp at hij <;>
      first | rfl | exact absurd hij (by first
        | exact hab.ne | exact hab.ne.symm | exact hac.ne | exact hac.ne.symm
        | exact hbc.ne | exact hbc.ne.symm | exact hcd.ne | exact hcd.ne.symm
        | exact had_ne | exact had_ne.symm | exact hbd_ne | exact hbd_ne.symm)
  map_rel_iff' {i j} := by
    have hba := hab.symm; have hca := hac.symm; have hcb := hbc.symm; have hdc := hcd.symm
    have hnda : ¬ G.Adj d a := fun h ↦ hnad h.symm
    have hndb : ¬ G.Adj d b := fun h ↦ hnbd h.symm
    fin_cases i <;> fin_cases j <;>
      simp [pawGraph_adj, hab, hba, hac, hca, hbc, hcb, hcd, hdc, hnad, hnda, hnbd, hndb]

/-- Canonical triangle embedding `(⊤ : SimpleGraph (Fin 3)) ↪g pawGraph`. -/
def topFinThreeEmbeddingPawGraph : (⊤ : SimpleGraph (Fin 3)) ↪g pawGraph where
  toFun i := ⟨i.1, by omega⟩
  inj' _ _ h := Fin.ext (Fin.mk.inj h)
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- `K₃` is an induced subgraph of `pawGraph`. -/
theorem top_fin_three_isIndContained_pawGraph : (⊤ : SimpleGraph (Fin 3)) ⊴ pawGraph :=
  ⟨topFinThreeEmbeddingPawGraph⟩

private lemma exists_triangle_every_vertex_of_connected_paw_free {G : SimpleGraph V}
    (hconn : G.Connected) (hpaw : G.IsInducedSubgraphFree pawGraph) (hnot_cf : ¬ G.CliqueFree 3) :
    ∀ v : V, ∃ p q : V, G.Adj v p ∧ G.Adj v q ∧ G.Adj p q := by
  have hnot_free : ¬ G.IsInducedSubgraphFree (⊤ : SimpleGraph (Fin 3)) :=
    mt (isInducedSubgraphFree_top_iff_cliqueFree G 3).mp hnot_cf
  rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hnot_free
  obtain ⟨f⟩ := hnot_free
  let Tset : Set V := {v : V | ∃ p q : V, G.Adj v p ∧ G.Adj v q ∧ G.Adj p q}
  have hf0 : f 0 ∈ Tset :=
    ⟨f 1, f 2, f.map_rel_iff'.mpr (by decide), f.map_rel_iff'.mpr (by decide),
      f.map_rel_iff'.mpr (by decide)⟩
  have hstep : ∀ {u w : V}, u ∈ Tset → G.Adj u w → w ∈ Tset := by
    intro u w ⟨p, q, hup, huq, hpq⟩ huw
    by_cases hwp : G.Adj w p
    · exact ⟨u, p, huw.symm, hwp, hup⟩
    · by_cases hwq : G.Adj w q
      · exact ⟨u, q, huw.symm, hwq, huq⟩
      · exfalso
        exact (isInducedSubgraphFree_iff G pawGraph).mp hpaw |>.false
          (pawGraphEmbedding hpq hup.symm huq.symm huw (fun h ↦ hwp h.symm) (fun h ↦ hwq h.symm))
  have walk_step : ∀ {a b : V}, G.Walk a b → a ∈ Tset → b ∈ Tset := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hadj _ ih => exact fun ha ↦ ih (hstep ha hadj)
  intro v
  obtain ⟨p⟩ := hconn (f 0) v
  exact walk_step p hf0

private lemma isCograph_of_forall_triangle_of_paw_free {G : SimpleGraph V}
    (hpaw : G.IsInducedSubgraphFree pawGraph)
    (htri : ∀ v : V, ∃ p q : V, G.Adj v p ∧ G.Adj v q ∧ G.Adj p q) :
    G.IsCograph := by
  rw [isCograph_iff_forall_four]
  intro y w x z ⟨hyw, hwx, hxz, hnyx, hnyz, hnwz⟩
  have no_paw : ∀ {a b c d : V}, G.Adj a b → G.Adj a c → G.Adj b c →
      G.Adj c d → ¬ G.Adj a d → ¬ G.Adj b d → False := fun hab hac hbc hcd hnad hnbd ↦
    (isInducedSubgraphFree_iff G pawGraph).mp hpaw |>.false
      (pawGraphEmbedding hab hac hbc hcd hnad hnbd)
  obtain ⟨u, v, hwu, hwv, huv⟩ := htri w
  obtain ⟨t, hwt, hyt⟩ : ∃ t : V, G.Adj w t ∧ G.Adj y t := by
    by_cases hyu : G.Adj y u
    · exact ⟨u, hwu, hyu⟩
    · by_cases hyv : G.Adj y v
      · exact ⟨v, hwv, hyv⟩
      · exact (no_paw huv hwu.symm hwv.symm hyw.symm (fun h ↦ hyu h.symm) (fun h ↦ hyv h.symm)).elim
  have htx : G.Adj t x := by
    by_contra hntx
    exact no_paw hyt hyw hwt.symm hwx hnyx hntx
  have htz : G.Adj t z := by
    by_contra hntz
    exact no_paw hwt hwx htx hxz hnwz hntz
  exact no_paw hxz htx.symm htz.symm hyt.symm (fun h ↦ hnyx h.symm) (fun h ↦ hnyz h.symm)

/-- **Olariu's theorem (1988), connected form.** A connected simple graph `G` is induced-paw-free
if and only if `G` is either triangle-free (`G.CliqueFree 3`) or complete multipartite
(`G.IsCompleteMultipartite`). -/
theorem Connected.isInducedSubgraphFree_pawGraph_iff {G : SimpleGraph V} (hconn : G.Connected) :
    G.IsInducedSubgraphFree pawGraph ↔ G.CliqueFree 3 ∨ G.IsCompleteMultipartite := by
  refine ⟨fun hpaw ↦ ?_, fun h ↦ ?_⟩
  · by_cases hcf : G.CliqueFree 3
    · exact Or.inl hcf
    · refine Or.inr ?_
      have htri := exists_triangle_every_vertex_of_connected_paw_free hconn hpaw hcf
      have hcog := isCograph_of_forall_triangle_of_paw_free hpaw htri
      by_contra hnot_mp
      obtain ⟨y, x, z, ⟨hxz, hnyx, hnyz⟩⟩ :=
        exists_isPathGraph3Compl_of_not_isCompleteMultipartite hnot_mp
      classical
      let P : ℕ → Prop := fun len ↦ ∃ p : G.Walk y x, p.length = len
      obtain ⟨p₀⟩ := hconn y x
      have hexP : ∃ len, P len := ⟨p₀.length, p₀, rfl⟩
      let d := Nat.find hexP
      obtain ⟨p, hp_len⟩ := Nat.find_spec hexP
      have hy_ne_x : y ≠ x := fun h ↦ hnyz (h ▸ hxz)
      rcases p with _ | @⟨_, w, _, hadj1, q⟩
      · exact hy_ne_x rfl
      · rcases q with _ | @⟨_, v₂, _, hadj2, r⟩
        · exact hnyx hadj1
        · rcases r with _ | @⟨_, v₃, _, hadj3, s⟩
          · by_cases hwz : G.Adj w z
            · exact (isInducedSubgraphFree_iff G pawGraph).mp hpaw |>.false
                (pawGraphEmbedding hxz hadj2.symm hwz.symm hadj1.symm
                  (fun h ↦ hnyx h.symm) (fun h ↦ hnyz h.symm))
            · exact isCograph_iff_forall_four.mp hcog y w x z
                ⟨hadj1, hadj2, hxz, hnyx, hnyz, hwz⟩
          · have hmin : ∀ {k : ℕ}, P k → d ≤ k := fun hk ↦ Nat.find_min' hexP hk
            have hnwv₃ : ¬ G.Adj w v₃ := fun h13 ↦ by
              have hlt := hmin ⟨Walk.cons hadj1 (Walk.cons h13 s), rfl⟩
              simp only [Walk.length_cons] at hp_len hlt; omega
            have hnyv₂ : ¬ G.Adj y v₂ := fun hy2 ↦ by
              have hlt := hmin ⟨Walk.cons hy2 (Walk.cons hadj3 s), rfl⟩
              simp only [Walk.length_cons] at hp_len hlt; omega
            have hnyv₃ : ¬ G.Adj y v₃ := fun hy3 ↦ by
              have hlt := hmin ⟨Walk.cons hy3 s, rfl⟩
              simp only [Walk.length_cons] at hp_len hlt; omega
            exact isCograph_iff_forall_four.mp hcog y w v₂ v₃
              ⟨hadj1, hadj2, hadj3, hnyv₂, hnyv₃, hnwv₃⟩
  · rcases h with hcf | hmp
    · exact ((isInducedSubgraphFree_top_iff_cliqueFree G 3).mpr hcf).mono_right
        top_fin_three_isIndContained_pawGraph
    · rw [isInducedSubgraphFree_iff]
      refine ⟨fun f ↦ ?_⟩
      have h03 : ¬ G.Adj (f 0) (f 3) := mt f.map_rel_iff'.mp (by decide)
      have h31 : ¬ G.Adj (f 3) (f 1) := mt f.map_rel_iff'.mp (by decide)
      have h01 : G.Adj (f 0) (f 1) := f.map_rel_iff'.mpr (by decide)
      exact hmp.trans (f 0) (f 3) (f 1) h03 h31 h01

/-- **Olariu's theorem (1988), componentwise form.** An arbitrary simple graph `G` is
induced-paw-free if and only if every connected component of `G` is either triangle-free or
complete multipartite. -/
theorem isInducedSubgraphFree_pawGraph_iff_forall_connectedComponent (G : SimpleGraph V) :
    G.IsInducedSubgraphFree pawGraph ↔
      ∀ c : G.ConnectedComponent,
        (G.induce c.supp).CliqueFree 3 ∨ (G.induce c.supp).IsCompleteMultipartite := by
  refine ⟨fun hpaw c ↦ (c.connected_toSimpleGraph.isInducedSubgraphFree_pawGraph_iff).mp
    (hpaw.induce c.supp), fun hcomp ↦ ?_⟩
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  let c := G.connectedComponentMk (f 2)
  have h2 : f 2 ∈ c.supp := rfl
  have hmem : ∀ i : Fin 4, f i ∈ c.supp := fun i ↦ by
    fin_cases i
    · exact c.mem_supp_of_adj_mem_supp h2 (f.map_rel_iff'.mpr (by decide))
    · exact c.mem_supp_of_adj_mem_supp h2 (f.map_rel_iff'.mpr (by decide))
    · exact h2
    · exact c.mem_supp_of_adj_mem_supp h2 (f.map_rel_iff'.mpr (by decide))
  let f' : pawGraph ↪g G.induce c.supp :=
    ⟨⟨fun i ↦ ⟨f i, hmem i⟩, fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩,
      fun {_ _} ↦ f.map_rel_iff'⟩
  have hpaw_c : (G.induce c.supp).IsInducedSubgraphFree pawGraph :=
    (c.connected_toSimpleGraph.isInducedSubgraphFree_pawGraph_iff).mpr (hcomp c)
  exact (isInducedSubgraphFree_iff _ _).mp hpaw_c |>.false f'

/-- **Reduction of paw-free near-optimal colourability to triangle-free near-optimal
colourability.** For every graph `H`, the class $\mathrm{Free}(H, \text{paw})$ is near-optimal
colourable if and only if $\mathrm{Free}(H, K_3)$ is near-optimal colourable. -/
theorem isNearOptimalColorable_pawGraph_iff_cliqueThree (H : SimpleGraph W) :
    IsNearOptimalColorable (FreePairGraphClass H pawGraph) ↔
      IsNearOptimalColorable (FreePairGraphClass H (⊤ : SimpleGraph (Fin 3))) := by
  refine ⟨fun h ↦ h.mono_freePairGraphClass ⟨Embedding.refl⟩ top_fin_three_isIndContained_pawGraph,
    fun ⟨c, hc⟩ ↦ ⟨c, fun V _ G ⟨hGH, hGpaw⟩ ↦ ?_⟩⟩
  rw [chromaticNumber_le_iff_colorable, colorable_iff_forall_connectedComponent]
  intro comp
  change (G.induce comp.supp).Colorable (max c G.cliqueNum)
  have hcomp_H : (G.induce comp.supp).IsInducedSubgraphFree H := hGH.induce comp.supp
  have hcl_le : (G.induce comp.supp).cliqueNum ≤ G.cliqueNum := G.cliqueNum_induce_le comp.supp
  rcases (isInducedSubgraphFree_pawGraph_iff_forall_connectedComponent G).mp hGpaw comp with
    hcf | hmp
  · have hK3 : (G.induce comp.supp).IsInducedSubgraphFree (⊤ : SimpleGraph (Fin 3)) :=
      (isInducedSubgraphFree_top_iff_cliqueFree _ 3).mpr hcf
    let e : comp.supp ≃ Fin (Nat.card comp.supp) := Finite.equivFin comp.supp
    let iso : (G.induce comp.supp).comap e.symm ≃g G.induce comp.supp :=
      Iso.comap e.symm (G.induce comp.supp)
    have hmem : FreePairGraphClass H (⊤ : SimpleGraph (Fin 3))
        ((G.induce comp.supp).comap e.symm) :=
      ⟨(iso.isInducedSubgraphFree_iff_left H).mpr hcomp_H,
       (iso.isInducedSubgraphFree_iff_left _).mpr hK3⟩
    exact (IsNearOptimalColorableWith.colorable hc hmem).mono (max_le_max_left c hcl_le)
  · have hcol : (G.induce comp.supp).Colorable (G.induce comp.supp).cliqueNum :=
      chromaticNumber_le_iff_colorable.mp hmp.chromaticNumber_eq_cliqueNum.le
    exact hcol.mono (hcl_le.trans (le_max_right c G.cliqueNum))

end OlariuPawFree

/-! ### 7. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Every cograph (`P₄`-free graph) is near-optimal colourable with constant `0`. -/
theorem isNearOptimalColorableForWith_pathGraph_four :
    (pathGraph 4).IsNearOptimalColorableForWith 0 := by
  intro V _ G hG
  have hcog : G.IsCograph := (isCograph_iff_isInducedSubgraphFree G).mpr hG
  change G.chromaticNumber ≤ (max 0 G.cliqueNum : ℕ)
  rw [hcog.chromaticNumber_eq_cliqueNum, max_eq_right (Nat.zero_le _)]

/-- `Free(P₄)` is near-optimal colourable. -/
theorem isNearOptimalColorableFor_pathGraph_four : (pathGraph 4).IsNearOptimalColorableFor :=
  ⟨0, isNearOptimalColorableForWith_pathGraph_four⟩

/-- Positive witness for `AreComparable`: in `pathGraph 3`, the two endpoints `0` and `2` share
the same neighborhood `{1}` and are therefore comparable. -/
theorem areComparable_pathGraph_three_zero_two :
    (pathGraph 3).AreComparable 0 2 := by
  refine Or.inl fun x hx ↦ ?_
  fin_cases x <;> simp_all [pathGraph_adj]

/-- Negative witness for `AreComparable`: in `pathGraph 4`, the internal vertices `1` and `2` are
adjacent and therefore not comparable. -/
theorem not_areComparable_pathGraph_four_one_two :
    ¬ (pathGraph 4).AreComparable 1 2 := fun h ↦ h.not_adj (by decide)

/-- Negative witness for `IsLinearForest`: `cycleGraph 3` is not a linear forest. -/
theorem not_isLinearForest_cycleGraph_three : ¬ (cycleGraph 3).IsLinearForest :=
  fun h ↦ h.1 (cycleGraph.cycle 0) cycleGraph.isCycle_cycle

/-- Negative witness for `IsLinearForest`: the claw `optionStarGraph 3` is acyclic yet not a
linear forest. -/
theorem not_isLinearForest_optionStarGraph_three :
    ¬ (optionStarGraph 3).IsLinearForest := by
  rw [isLinearForest_iff_isAcyclic_and_optionStarGraph_three_free]
  exact fun ⟨_, hfree⟩ ↦ (isInducedSubgraphFree_iff _ _).mp hfree |>.false Embedding.refl

/-- Separation witness for Olariu's theorem: `diamondGraph` on `Fin 4` is connected, paw-free, and
complete multipartite, while containing a triangle (`¬ diamondGraph.CliqueFree 3`). -/
theorem diamondGraph_olariu_witness :
    diamondGraph.Connected ∧ diamondGraph.IsInducedSubgraphFree pawGraph ∧
      diamondGraph.IsCompleteMultipartite ∧ ¬ diamondGraph.CliqueFree 3 := by
  have hmp : diamondGraph.IsCompleteMultipartite := ⟨by
    intro a b c hab hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [diamondGraph_adj]⟩
  have hconn : diamondGraph.Connected :=
    { preconnected := fun u v ↦ by
        have h1 : ∀ x : Fin 4, diamondGraph.Reachable 1 x := fun x ↦ by
          fin_cases x
          · exact Adj.reachable (by decide)
          · exact Reachable.refl 1
          · exact Adj.reachable (by decide)
          · exact Adj.reachable (by decide)
        exact (h1 u).symm.trans (h1 v)
      nonempty := ⟨0⟩ }
  exact ⟨hconn, (hconn.isInducedSubgraphFree_pawGraph_iff).mpr (Or.inr hmp), hmp,
    fun hcf ↦ hcf {0, 1, 2} ⟨by decide, by decide⟩⟩

end Witnesses

end SimpleGraph
