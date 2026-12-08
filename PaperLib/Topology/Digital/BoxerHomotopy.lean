module

public import PaperLib.Topology.Digital.Basic
public import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Boxer and Khalimsky Digital Homotopy, Deformation Retracts, and Homotopy Equivalence

This module develops Cartesian-product (Boxer) and Khalimsky digital homotopy calculi on top of
`PaperLib.Topology.Digital.Basic`, unifying both pointed/curried and uncurried/box-product
formulations onto `SimpleGraph.IsBoxerHomotopic` and `SimpleGraph.IsBoxerHomotopy`, together with
relative homotopy `SimpleGraph.IsDigitalHomotopicRel`, pointed and unpointed contractibility
(`SimpleGraph.IsPointedBoxerContractible`, `SimpleGraph.IsBoxerContractible`,
`SimpleGraph.IsBoxerContractibleIn`), strong digital deformation retracts, subset retractions,
homotopic thinning, and digital homotopy equivalences (`SimpleGraph.IsBoxerHomotopyEquiv`,
`SimpleGraph.IsBoxerHomotopyEquivMap`).
-/

@[expose] public section

namespace SimpleGraph

variable {V W U : Type*}

/-! ### 2. Digital Homotopy Notions and Calculus -/

/-- A **Khalimsky digital homotopy** from `f` to `g` is a map `H : V → [0, m]_ℤ → W` (`0 < m`)
joining `f` at `0` to `g` at `m` whose spatial slices `fun x ↦ H x t` are digitally
`(G₁, G₂)`-continuous. -/
def IsKhalimskyHomotopic (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (f g : V → W) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (H : V → Set.Icc (0 : ℤ) m → W),
    (∀ x, H x ⟨0, by simp⟩ = f x) ∧ (∀ x, H x ⟨m, by simp⟩ = g x) ∧
    ∀ t, G₁.DigitalContinuous G₂ (fun x ↦ H x t)

/-- Definitional expansion of `SimpleGraph.IsKhalimskyHomotopic`. -/
lemma isKhalimskyHomotopic_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (f g : V → W) :
    G₁.IsKhalimskyHomotopic G₂ f g =
      (∃ (m : ℕ) (_ : 0 < m) (H : V → Set.Icc (0 : ℤ) m → W),
        (∀ x, H x ⟨0, by simp⟩ = f x) ∧ (∀ x, H x ⟨m, by simp⟩ = g x) ∧
        ∀ t, G₁.DigitalContinuous G₂ (fun x ↦ H x t)) := rfl

/-- Two maps `f, g : V → W` are Khalimsky `(G₁, G₂)`-homotopic if and only if both `f` and `g` are
digitally `(G₁, G₂)`-continuous. -/
@[simp]
theorem isKhalimskyHomotopic_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {f g : V → W} :
    G₁.IsKhalimskyHomotopic G₂ f g ↔
      G₁.DigitalContinuous G₂ f ∧ G₁.DigitalContinuous G₂ g := by
  constructor
  · rintro ⟨m, _, H, h0, hm, hslice⟩
    exact ⟨by simpa [funext h0] using hslice ⟨0, by simp⟩,
      by simpa [funext hm] using hslice ⟨m, by simp⟩⟩
  · rintro ⟨hf, hg⟩
    refine ⟨1, Nat.one_pos, fun x t ↦ if t.1 = 0 then f x else g x,
      fun _ ↦ by simp, fun _ ↦ by simp, fun t ↦ ?_⟩
    by_cases ht : t.1 = 0
    · simpa [ht] using hf
    · simpa [ht] using hg

/-- A **Boxer digital homotopy** from `f` to `g` is a Khalimsky homotopy whose temporal paths
`H x : [0, m]_ℤ → W` are also digitally continuous. -/
def IsBoxerHomotopic (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (f g : V → W) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (H : V → Set.Icc (0 : ℤ) m → W),
    (∀ x, H x ⟨0, by simp⟩ = f x) ∧ (∀ x, H x ⟨m, by simp⟩ = g x) ∧
    (∀ t, G₁.DigitalContinuous G₂ (fun x ↦ H x t)) ∧
    ∀ x, (digitalIntervalGraph 0 m).DigitalContinuous G₂ (H x)

/-- Definitional expansion of `SimpleGraph.IsBoxerHomotopic`. -/
lemma isBoxerHomotopic_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (f g : V → W) :
    G₁.IsBoxerHomotopic G₂ f g =
      (∃ (m : ℕ) (_ : 0 < m) (H : V → Set.Icc (0 : ℤ) m → W),
        (∀ x, H x ⟨0, by simp⟩ = f x) ∧ (∀ x, H x ⟨m, by simp⟩ = g x) ∧
        (∀ t, G₁.DigitalContinuous G₂ (fun x ↦ H x t)) ∧
        ∀ x, (digitalIntervalGraph 0 m).DigitalContinuous G₂ (H x)) := rfl

/-- Logical characterization of `SimpleGraph.IsBoxerHomotopic`. -/
lemma isBoxerHomotopic_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {f g : V → W} :
    G₁.IsBoxerHomotopic G₂ f g ↔
      ∃ (m : ℕ) (_ : 0 < m) (H : V → Set.Icc (0 : ℤ) m → W),
        (∀ x, H x ⟨0, by simp⟩ = f x) ∧ (∀ x, H x ⟨m, by simp⟩ = g x) ∧
        (∀ t, G₁.DigitalContinuous G₂ (fun x ↦ H x t)) ∧
        ∀ x, (digitalIntervalGraph 0 m).DigitalContinuous G₂ (H x) := Iff.rfl

/-- A **pointed Boxer homotopy** at `(x₀, y₀)` is a Boxer homotopy `H` fixing `H x₀ t = y₀` for
all `t`. -/
def IsPointedBoxerHomotopic (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    (x₀ : V) (y₀ : W) (f g : V → W) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (H : V → Set.Icc (0 : ℤ) m → W),
    (∀ x, H x ⟨0, by simp⟩ = f x) ∧ (∀ x, H x ⟨m, by simp⟩ = g x) ∧
    (∀ t, G₁.DigitalContinuous G₂ (fun x ↦ H x t)) ∧
    (∀ x, (digitalIntervalGraph 0 m).DigitalContinuous G₂ (H x)) ∧ ∀ t, H x₀ t = y₀

/-- Definitional expansion of `SimpleGraph.IsPointedBoxerHomotopic`. -/
lemma isPointedBoxerHomotopic_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    (x₀ : V) (y₀ : W) (f g : V → W) :
    G₁.IsPointedBoxerHomotopic G₂ x₀ y₀ f g =
      (∃ (m : ℕ) (_ : 0 < m) (H : V → Set.Icc (0 : ℤ) m → W),
        (∀ x, H x ⟨0, by simp⟩ = f x) ∧ (∀ x, H x ⟨m, by simp⟩ = g x) ∧
        (∀ t, G₁.DigitalContinuous G₂ (fun x ↦ H x t)) ∧
        (∀ x, (digitalIntervalGraph 0 m).DigitalContinuous G₂ (H x)) ∧ ∀ t, H x₀ t = y₀) := rfl

/-- Logical characterization of `SimpleGraph.IsPointedBoxerHomotopic`. -/
lemma isPointedBoxerHomotopic_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {x₀ : V} {y₀ : W} {f g : V → W} :
    G₁.IsPointedBoxerHomotopic G₂ x₀ y₀ f g ↔
      ∃ (m : ℕ) (_ : 0 < m) (H : V → Set.Icc (0 : ℤ) m → W),
        (∀ x, H x ⟨0, by simp⟩ = f x) ∧ (∀ x, H x ⟨m, by simp⟩ = g x) ∧
        (∀ t, G₁.DigitalContinuous G₂ (fun x ↦ H x t)) ∧
        (∀ x, (digitalIntervalGraph 0 m).DigitalContinuous G₂ (H x)) ∧ ∀ t, H x₀ t = y₀ := Iff.rfl

/-- A **Han digital homotopy relative to `A`** is a Boxer homotopy `H` satisfying
`H x t = f x = g x` for all `x ∈ A` and all `t`. -/
def IsDigitalHomotopicRel (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    (A : Set V) (f g : V → W) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (H : V → Set.Icc (0 : ℤ) m → W),
    (∀ x, H x ⟨0, by simp⟩ = f x) ∧ (∀ x, H x ⟨m, by simp⟩ = g x) ∧
    (∀ t, G₁.DigitalContinuous G₂ (fun x ↦ H x t)) ∧
    (∀ x, (digitalIntervalGraph 0 m).DigitalContinuous G₂ (H x)) ∧
    ∀ t, ∀ x ∈ A, H x t = f x ∧ f x = g x

/-- Definitional expansion of `SimpleGraph.IsDigitalHomotopicRel`. -/
lemma isDigitalHomotopicRel_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    (A : Set V) (f g : V → W) :
    G₁.IsDigitalHomotopicRel G₂ A f g =
      (∃ (m : ℕ) (_ : 0 < m) (H : V → Set.Icc (0 : ℤ) m → W),
        (∀ x, H x ⟨0, by simp⟩ = f x) ∧ (∀ x, H x ⟨m, by simp⟩ = g x) ∧
        (∀ t, G₁.DigitalContinuous G₂ (fun x ↦ H x t)) ∧
        (∀ x, (digitalIntervalGraph 0 m).DigitalContinuous G₂ (H x)) ∧
        ∀ t, ∀ x ∈ A, H x t = f x ∧ f x = g x) := rfl

/-- Logical characterization of `SimpleGraph.IsDigitalHomotopicRel`. -/
lemma isDigitalHomotopicRel_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {A : Set V} {f g : V → W} :
    G₁.IsDigitalHomotopicRel G₂ A f g ↔
      ∃ (m : ℕ) (_ : 0 < m) (H : V → Set.Icc (0 : ℤ) m → W),
        (∀ x, H x ⟨0, by simp⟩ = f x) ∧ (∀ x, H x ⟨m, by simp⟩ = g x) ∧
        (∀ t, G₁.DigitalContinuous G₂ (fun x ↦ H x t)) ∧
        (∀ x, (digitalIntervalGraph 0 m).DigitalContinuous G₂ (H x)) ∧
        ∀ t, ∀ x ∈ A, H x t = f x ∧ f x = g x := Iff.rfl

/-- Allowing `m = 0` in `SimpleGraph.IsDigitalHomotopicRel` defines the exact same relation. -/
theorem isDigitalHomotopicRel_iff_nonneg {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {A : Set V} {f g : V → W} :
    G₁.IsDigitalHomotopicRel G₂ A f g ↔
      ∃ (m : ℕ) (H : V → Set.Icc (0 : ℤ) m → W),
        (∀ x, H x ⟨0, by simp⟩ = f x) ∧
        (∀ x, H x ⟨m, by simp⟩ = g x) ∧
        (∀ t, G₁.DigitalContinuous G₂ (fun x ↦ H x t)) ∧
        (∀ x, (digitalIntervalGraph 0 m).DigitalContinuous G₂ (H x)) ∧
        ∀ t, ∀ x ∈ A, H x t = f x ∧ f x = g x := by
  constructor
  · rintro ⟨m, _, H, h⟩; exact ⟨m, H, h⟩
  · rintro ⟨m, H, h0, hm, hsp, htm, hrel⟩
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · have hfg : ∀ x, f x = g x := fun x ↦ (h0 x).symm.trans (hm x)
      have hf : G₁.DigitalContinuous G₂ f := by
        simpa [funext h0] using hsp ⟨0, by simp⟩
      refine ⟨1, Nat.one_pos, fun x _ ↦ f x, fun _ ↦ rfl, hfg, fun _ ↦ hf,
        fun x ↦ digitalContinuous_const _ _ (f x), fun _ x hx ↦ ⟨rfl, hfg x⟩⟩
    · exact ⟨m, hpos, H, h0, hm, hsp, htm, hrel⟩

/-- Antitonicity of relative digital homotopy in the fixed subset `A`: if `A ⊆ B` and
`f ≃_{rel B} g`, then `f ≃_{rel A} g`. -/
lemma IsDigitalHomotopicRel.mono {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {A B : Set V} {f g : V → W} (hAB : A ⊆ B)
    (h : G₁.IsDigitalHomotopicRel G₂ B f g) :
    G₁.IsDigitalHomotopicRel G₂ A f g := by
  rcases h with ⟨m, hm, H, h0, hm', hsp, htm, hrel⟩
  exact ⟨m, hm, H, h0, hm', hsp, htm, fun t x hx ↦ hrel t x (hAB hx)⟩

/-- Relative digital homotopy with respect to `∅` coincides with Boxer homotopy. -/
@[simp]
theorem isDigitalHomotopicRel_empty_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f g : V → W} :
    G₁.IsDigitalHomotopicRel G₂ ∅ f g ↔ G₁.IsBoxerHomotopic G₂ f g := by
  constructor
  · rintro ⟨m, hm, H, h0, hm', hsp, htm, _⟩
    exact ⟨m, hm, H, h0, hm', hsp, htm⟩
  · rintro ⟨m, hm, H, h0, hm', hsp, htm⟩
    exact ⟨m, hm, H, h0, hm', hsp, htm, fun _ _ hx ↦ False.elim hx⟩

/-- Relative digital homotopy with respect to `{x₀}` coincides with pointed Boxer homotopy at
`(x₀, f x₀)`. -/
@[simp]
theorem isDigitalHomotopicRel_singleton_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {x₀ : V} {f g : V → W} :
    G₁.IsDigitalHomotopicRel G₂ {x₀} f g ↔
      G₁.IsPointedBoxerHomotopic G₂ x₀ (f x₀) f g := by
  constructor
  · rintro ⟨m, hm, H, h0, hm', hsp, htm, hrel⟩
    exact ⟨m, hm, H, h0, hm', hsp, htm, fun t ↦ (hrel t x₀ rfl).1⟩
  · rintro ⟨m, hm, H, h0, hm', hsp, htm, hpt⟩
    refine ⟨m, hm, H, h0, hm', hsp, htm, fun t x hx ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    have hfg : f x₀ = g x₀ :=
      (h0 x₀).symm.trans ((hpt ⟨0, by simp⟩).trans ((hpt ⟨m, by simp⟩).symm.trans (hm' x₀)))
    exact ⟨hpt t, hfg⟩

/-- Characterization of pointed Boxer homotopy at `(x₀, y₀)` via relative homotopy at `{x₀}`. -/
lemma isPointedBoxerHomotopic_iff_rel {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {x₀ : V} {y₀ : W} {f g : V → W} :
    G₁.IsPointedBoxerHomotopic G₂ x₀ y₀ f g ↔
      f x₀ = y₀ ∧ G₁.IsDigitalHomotopicRel G₂ {x₀} f g := by
  constructor
  · rintro ⟨m, hm, H, h0, hm', hsp, htm, hpt⟩
    have hfx : f x₀ = y₀ := (h0 x₀).symm.trans (hpt ⟨0, by simp⟩)
    refine ⟨hfx, m, hm, H, h0, hm', hsp, htm, fun t x hx ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    have hfg : f x₀ = g x₀ :=
      (h0 x₀).symm.trans ((hpt ⟨0, by simp⟩).trans ((hpt ⟨m, by simp⟩).symm.trans (hm' x₀)))
    exact ⟨(hpt t).trans hfx.symm, hfg⟩
  · rintro ⟨rfl, hrel⟩
    exact isDigitalHomotopicRel_singleton_iff.mp hrel

/-- Every Boxer homotopy is a Khalimsky homotopy. -/
lemma IsBoxerHomotopic.isKhalimskyHomotopic {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f g : V → W} (h : G₁.IsBoxerHomotopic G₂ f g) :
    G₁.IsKhalimskyHomotopic G₂ f g := by
  rcases h with ⟨m, hm, H, h0, hm', hsp, _⟩
  exact ⟨m, hm, H, h0, hm', hsp⟩

/-- Every pointed Boxer homotopy is a Boxer homotopy. -/
lemma IsPointedBoxerHomotopic.isBoxerHomotopic {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {x₀ : V} {y₀ : W} {f g : V → W} (h : G₁.IsPointedBoxerHomotopic G₂ x₀ y₀ f g) :
    G₁.IsBoxerHomotopic G₂ f g := by
  rcases h with ⟨m, hm, H, h0, hm', hsp, htm, _⟩
  exact ⟨m, hm, H, h0, hm', hsp, htm⟩

/-- Every Boxer-homotopic pair of maps consists of digitally continuous maps. -/
lemma IsBoxerHomotopic.digitalContinuous_left {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f g : V → W} (h : G₁.IsBoxerHomotopic G₂ f g) : G₁.DigitalContinuous G₂ f :=
  (isKhalimskyHomotopic_iff.mp h.isKhalimskyHomotopic).1

/-- The right endpoint of a Boxer homotopy is digitally continuous. -/
lemma IsBoxerHomotopic.digitalContinuous_right {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f g : V → W} (h : G₁.IsBoxerHomotopic G₂ f g) : G₁.DigitalContinuous G₂ g :=
  (isKhalimskyHomotopic_iff.mp h.isKhalimskyHomotopic).2

/-- Reflexivity of relative digital homotopy on digitally continuous maps. -/
theorem IsDigitalHomotopicRel.refl {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {A : Set V} {f : V → W} (hf : G₁.DigitalContinuous G₂ f) :
    G₁.IsDigitalHomotopicRel G₂ A f f :=
  ⟨1, Nat.one_pos, fun x _ ↦ f x, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ hf,
    fun x ↦ digitalContinuous_const _ _ (f x), fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Symmetry of relative digital homotopy. -/
theorem IsDigitalHomotopicRel.symm {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {A : Set V} {f g : V → W} (h : G₁.IsDigitalHomotopicRel G₂ A f g) :
    G₁.IsDigitalHomotopicRel G₂ A g f := by
  rcases h with ⟨m, hm, H, h0, hm', hsp, htm, hrel⟩
  refine ⟨m, hm, fun x t ↦ H x ⟨m - t.1, sub_nonneg.mpr t.2.2, sub_le_self _ t.2.1⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simpa [sub_zero] using hm' x
  · intro x; simpa [sub_self] using h0 x
  · intro t; exact hsp ⟨m - t.1, sub_nonneg.mpr t.2.2, sub_le_self _ t.2.1⟩
  · intro x s t hst
    rw [digitalIntervalGraph_adj] at hst
    have hadj : (digitalIntervalGraph 0 m).Adj
        ⟨m - s.1, sub_nonneg.mpr s.2.2, sub_le_self _ s.2.1⟩
        ⟨m - t.1, sub_nonneg.mpr t.2.2, sub_le_self _ t.2.1⟩ := by
      rw [digitalIntervalGraph_adj]
      simpa [show (m : ℤ) - s.1 - (m - t.1) = t.1 - s.1 by ring, abs_sub_comm] using hst
    exact htm x hadj
  · intro t x hx
    obtain ⟨hHx, hfg⟩ := hrel ⟨m - t.1, sub_nonneg.mpr t.2.2, sub_le_self _ t.2.1⟩ x hx
    exact ⟨hHx.trans hfg, hfg.symm⟩

/-- Transitivity of relative digital homotopy, obtained by concatenating homotopies on `[0, m₁]`
and `[m₁, m₁ + m₂]`. -/
theorem IsDigitalHomotopicRel.trans {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {A : Set V} {f g k : V → W}
    (h₁ : G₁.IsDigitalHomotopicRel G₂ A f g) (h₂ : G₁.IsDigitalHomotopicRel G₂ A g k) :
    G₁.IsDigitalHomotopicRel G₂ A f k := by
  rcases h₁ with ⟨m₁, hm₁, H₁, h₁0, h₁m, h₁sp, h₁tm, h₁rel⟩
  rcases h₂ with ⟨m₂, hm₂, H₂, h₂0, h₂m, h₂sp, h₂tm, h₂rel⟩
  have hle_sum : ∀ {z : ℤ}, z ∈ Set.Icc (0 : ℤ) ((m₁ + m₂ : ℕ) : ℤ) → z ≤ (m₁ : ℤ) + m₂ := by
    intro z hz; exact_mod_cast hz.2
  let H : V → Set.Icc (0 : ℤ) ((m₁ + m₂ : ℕ) : ℤ) → W := fun x t ↦
    if ht : t.1 ≤ m₁ then H₁ x ⟨t.1, t.2.1, ht⟩
    else H₂ x ⟨t.1 - m₁, by omega, by have := hle_sum t.2; omega⟩
  refine ⟨m₁ + m₂, Nat.add_pos_left hm₁ m₂, H, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [H, Int.natCast_nonneg m₁, ↓reduceDIte]
    exact h₁0 x
  · intro x
    have hnot : ¬ ((m₁ + m₂ : ℕ) : ℤ) ≤ m₁ := by omega
    simp only [H, hnot, ↓reduceDIte]
    have hpt : (⟨((m₁ + m₂ : ℕ) : ℤ) - m₁, by omega, by push_cast; omega⟩ :
        Set.Icc (0 : ℤ) m₂) = ⟨m₂, by simp⟩ := Subtype.ext (by push_cast; ring)
    rw [hpt]
    exact h₂m x
  · intro t
    by_cases ht : t.1 ≤ m₁
    · simpa [H, ht] using h₁sp ⟨t.1, t.2.1, ht⟩
    · have := hle_sum t.2
      simpa [H, ht] using h₂sp ⟨t.1 - m₁, by omega, by omega⟩
  · intro x s t hst
    have hs_le := hle_sum s.2
    have ht_le := hle_sum t.2
    rw [digitalIntervalGraph_adj] at hst
    have hcross : ∀ u v : Set.Icc (0 : ℤ) ((m₁ + m₂ : ℕ) : ℤ),
        u.1 ≤ m₁ → ¬ v.1 ≤ m₁ → |u.1 - v.1| = 1 →
        H x u = H x v ∨ G₂.Adj (H x u) (H x v) := by
      intro u v hu hv huv
      have hv_le := hle_sum v.2
      have hu_eq : u.1 = m₁ := by rw [abs_eq zero_le_one] at huv; omega
      have hv_eq : v.1 = m₁ + 1 := by rw [abs_eq zero_le_one] at huv; omega
      have hu1 : (⟨u.1, u.2.1, hu⟩ : Set.Icc (0 : ℤ) m₁) = ⟨m₁, by simp⟩ := Subtype.ext hu_eq
      have hv2 : (⟨v.1 - m₁, by omega, by omega⟩ : Set.Icc (0 : ℤ) m₂) =
          ⟨1, by simp only [Set.mem_Icc]; omega⟩ := Subtype.ext (by dsimp; omega)
      have heq_u : H x u = H₂ x ⟨0, by simp⟩ := by
        simp only [H, hu, ↓reduceDIte, hu1, h₁m x, h₂0 x]
      have heq_v : H x v = H₂ x ⟨1, by simp only [Set.mem_Icc]; omega⟩ := by
        simp only [H, hv, ↓reduceDIte, hv2]
      rw [heq_u, heq_v]
      exact h₂tm x (by rw [digitalIntervalGraph_adj]; norm_num)
    by_cases hs : s.1 ≤ m₁ <;> by_cases ht : t.1 ≤ m₁
    · simp only [H, hs, ht, ↓reduceDIte]
      exact h₁tm x (by simpa [digitalIntervalGraph_adj] using hst)
    · exact hcross s t hs ht hst
    · rw [abs_sub_comm] at hst
      exact (hcross t s ht hs hst).imp Eq.symm SimpleGraph.Adj.symm
    · simp only [H, hs, ht, ↓reduceDIte]
      have hadj : (digitalIntervalGraph 0 m₂).Adj
          ⟨s.1 - m₁, by omega, by omega⟩ ⟨t.1 - m₁, by omega, by omega⟩ := by
        rw [digitalIntervalGraph_adj]
        simpa [show s.1 - m₁ - (t.1 - m₁) = s.1 - t.1 by ring] using hst
      exact h₂tm x hadj
  · intro t x hx
    obtain ⟨h1x, hfg⟩ := h₁rel ⟨0, by simp⟩ x hx
    obtain ⟨_, hgk⟩ := h₂rel ⟨0, by simp⟩ x hx
    refine ⟨?_, hfg.trans hgk⟩
    by_cases ht : t.1 ≤ m₁
    · simp only [H, ht, ↓reduceDIte]
      exact (h₁rel ⟨t.1, t.2.1, ht⟩ x hx).1
    · have := hle_sum t.2
      simp only [H, ht, ↓reduceDIte]
      exact (h₂rel ⟨t.1 - m₁, by omega, by omega⟩ x hx).1.trans hfg.symm

/-- Reflexivity of Boxer homotopy on digitally continuous maps. -/
theorem IsBoxerHomotopic.refl {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f : V → W} (hf : G₁.DigitalContinuous G₂ f) : G₁.IsBoxerHomotopic G₂ f f :=
  isDigitalHomotopicRel_empty_iff.mp (IsDigitalHomotopicRel.refl hf)

/-- Symmetry of Boxer homotopy. -/
theorem IsBoxerHomotopic.symm {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f g : V → W} (h : G₁.IsBoxerHomotopic G₂ f g) : G₁.IsBoxerHomotopic G₂ g f :=
  isDigitalHomotopicRel_empty_iff.mp (isDigitalHomotopicRel_empty_iff.mpr h).symm

/-- Transitivity of Boxer homotopy. -/
theorem IsBoxerHomotopic.trans {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f g k : V → W} (h₁ : G₁.IsBoxerHomotopic G₂ f g) (h₂ : G₁.IsBoxerHomotopic G₂ g k) :
    G₁.IsBoxerHomotopic G₂ f k :=
  isDigitalHomotopicRel_empty_iff.mp
    ((isDigitalHomotopicRel_empty_iff.mpr h₁).trans (isDigitalHomotopicRel_empty_iff.mpr h₂))

/-- Reflexivity of pointed Boxer homotopy on digitally continuous maps preserving the basepoint. -/
theorem IsPointedBoxerHomotopic.refl {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {x₀ : V} {y₀ : W} {f : V → W} (hf : G₁.DigitalContinuous G₂ f) (hxy : f x₀ = y₀) :
    G₁.IsPointedBoxerHomotopic G₂ x₀ y₀ f f :=
  isPointedBoxerHomotopic_iff_rel.mpr ⟨hxy, IsDigitalHomotopicRel.refl hf⟩

/-- Symmetry of pointed Boxer homotopy. -/
theorem IsPointedBoxerHomotopic.symm {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {x₀ : V} {y₀ : W} {f g : V → W} (h : G₁.IsPointedBoxerHomotopic G₂ x₀ y₀ f g) :
    G₁.IsPointedBoxerHomotopic G₂ x₀ y₀ g f := by
  rcases isPointedBoxerHomotopic_iff_rel.mp h with ⟨hfx, hrel⟩
  have hgx : g x₀ = y₀ := by
    rcases hrel with ⟨_, _, _, _, _, _, _, hrel⟩
    exact ((hrel ⟨0, by simp⟩ x₀ rfl).2.symm).trans hfx
  exact isPointedBoxerHomotopic_iff_rel.mpr ⟨hgx, hrel.symm⟩

/-- Transitivity of pointed Boxer homotopy. -/
theorem IsPointedBoxerHomotopic.trans {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {x₀ : V} {y₀ : W} {f g k : V → W}
    (h₁ : G₁.IsPointedBoxerHomotopic G₂ x₀ y₀ f g)
    (h₂ : G₁.IsPointedBoxerHomotopic G₂ x₀ y₀ g k) :
    G₁.IsPointedBoxerHomotopic G₂ x₀ y₀ f k := by
  rcases isPointedBoxerHomotopic_iff_rel.mp h₁ with ⟨hfx, hrel₁⟩
  rcases isPointedBoxerHomotopic_iff_rel.mp h₂ with ⟨_, hrel₂⟩
  exact isPointedBoxerHomotopic_iff_rel.mpr ⟨hfx, hrel₁.trans hrel₂⟩

/-- Left whiskering of a relative digital homotopy by a digitally continuous map `k`. -/
theorem IsDigitalHomotopicRel.comp_left {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {G₃ : SimpleGraph U} {A : Set V} {f₁ f₂ : V → W} {k : W → U}
    (hk : G₂.DigitalContinuous G₃ k) (h : G₁.IsDigitalHomotopicRel G₂ A f₁ f₂) :
    G₁.IsDigitalHomotopicRel G₃ A (k ∘ f₁) (k ∘ f₂) := by
  rcases h with ⟨m, hm, H, h0, hm', hsp, htm, hrel⟩
  refine ⟨m, hm, fun x t ↦ k (H x t), fun x ↦ congrArg k (h0 x),
    fun x ↦ congrArg k (hm' x), fun t ↦ hk.comp (hsp t), fun x ↦ hk.comp (htm x),
    fun t x hx ↦ ?_⟩
  obtain ⟨hH, hf⟩ := hrel t x hx
  exact ⟨congrArg k hH, congrArg k hf⟩

/-- Right whiskering of a relative digital homotopy by a digitally continuous map `h` pulls back
the fixed subset to `h ⁻¹' A`. -/
theorem IsDigitalHomotopicRel.comp_right {G₀ : SimpleGraph U} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {A : Set V} {f₁ f₂ : V → W} {h : U → V}
    (hh : G₀.DigitalContinuous G₁ h) (hrel : G₁.IsDigitalHomotopicRel G₂ A f₁ f₂) :
    G₀.IsDigitalHomotopicRel G₂ (h ⁻¹' A) (f₁ ∘ h) (f₂ ∘ h) := by
  rcases hrel with ⟨m, hm, H, h0, hm', hsp, htm, hA⟩
  exact ⟨m, hm, fun u t ↦ H (h u) t, fun u ↦ h0 (h u), fun u ↦ hm' (h u),
    fun t ↦ (hsp t).comp hh, fun u ↦ htm (h u), fun t u hu ↦ hA t (h u) hu⟩

/-- Horizontal composition of Boxer homotopies: if `f₁ ≃ f₂` and `g₁ ≃ g₂`, then
`g₁ ∘ f₁ ≃ g₂ ∘ f₂`. -/
theorem IsBoxerHomotopic.comp {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {G₃ : SimpleGraph U} {f₁ f₂ : V → W} {g₁ g₂ : W → U}
    (hg : G₂.IsBoxerHomotopic G₃ g₁ g₂) (hf : G₁.IsBoxerHomotopic G₂ f₁ f₂) :
    G₁.IsBoxerHomotopic G₃ (g₁ ∘ f₁) (g₂ ∘ f₂) := by
  have h1 : G₁.IsBoxerHomotopic G₃ (g₁ ∘ f₁) (g₂ ∘ f₁) :=
    isDigitalHomotopicRel_empty_iff.mp
      ((isDigitalHomotopicRel_empty_iff.mpr hg).comp_right hf.digitalContinuous_left)
  have h2 : G₁.IsBoxerHomotopic G₃ (g₂ ∘ f₁) (g₂ ∘ f₂) :=
    isDigitalHomotopicRel_empty_iff.mp
      ((isDigitalHomotopicRel_empty_iff.mpr hf).comp_left hg.digitalContinuous_right)
  exact h1.trans h2

/-! ### 3. Contractibility, Deformation Retracts, Thinning, and Homotopy Equivalence -/

/-- A simple graph `G` is **pointed digitally contractible** at `x₀` if `id` is digitally
homotopic to the constant map `fun _ ↦ x₀` relative to `{x₀}`. -/
def IsPointedBoxerContractible (G : SimpleGraph V) (x₀ : V) : Prop :=
  G.IsDigitalHomotopicRel G {x₀} id (fun _ ↦ x₀)

/-- Definitional expansion of `SimpleGraph.IsPointedBoxerContractible`. -/
lemma isPointedBoxerContractible_def (G : SimpleGraph V) (x₀ : V) :
    G.IsPointedBoxerContractible x₀ = G.IsDigitalHomotopicRel G {x₀} id (fun _ ↦ x₀) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsPointedBoxerContractible`. -/
@[simp]
lemma isPointedBoxerContractible_iff {G : SimpleGraph V} {x₀ : V} :
    G.IsPointedBoxerContractible x₀ ↔ G.IsDigitalHomotopicRel G {x₀} id (fun _ ↦ x₀) :=
  Iff.rfl

/-- Every pointed digitally contractible graph admits a Boxer homotopy from `id` to `fun _ ↦ x₀`. -/
lemma IsPointedBoxerContractible.isBoxerHomotopic {G : SimpleGraph V} {x₀ : V}
    (h : G.IsPointedBoxerContractible x₀) : G.IsBoxerHomotopic G id (fun _ ↦ x₀) :=
  isDigitalHomotopicRel_empty_iff.mp (h.mono (Set.empty_subset _))

/-- A subset `A : Set V` is a **strong digital deformation retract** of `G` if there is a
digitally continuous retraction `r : V → A` such that `Subtype.val ∘ r` is digitally homotopic to
`id` relative to `A`. -/
def IsStrongDigitalDeformationRetract (G : SimpleGraph V) (A : Set V) : Prop :=
  ∃ r : V → A, G.DigitalContinuous (G.induce A) r ∧ (∀ a : A, r a.1 = a) ∧
    G.IsDigitalHomotopicRel G A (Subtype.val ∘ r) id

/-- Definitional expansion of `SimpleGraph.IsStrongDigitalDeformationRetract`. -/
lemma isStrongDigitalDeformationRetract_def (G : SimpleGraph V) (A : Set V) :
    G.IsStrongDigitalDeformationRetract A =
      (∃ r : V → A, G.DigitalContinuous (G.induce A) r ∧ (∀ a : A, r a.1 = a) ∧
        G.IsDigitalHomotopicRel G A (Subtype.val ∘ r) id) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsStrongDigitalDeformationRetract`. -/
lemma isStrongDigitalDeformationRetract_iff {G : SimpleGraph V} {A : Set V} :
    G.IsStrongDigitalDeformationRetract A ↔
      ∃ r : V → A, G.DigitalContinuous (G.induce A) r ∧ (∀ a : A, r a.1 = a) ∧
        G.IsDigitalHomotopicRel G A (Subtype.val ∘ r) id :=
  Iff.rfl

/-- A vertex `x : V` is a **strongly digitally deformation retractable point** of `G` if `{x}ᶜ` is
a strong digital deformation retract of `G`. -/
def IsStrongDigitalDeformationRetractablePoint (G : SimpleGraph V) (x : V) : Prop :=
  G.IsStrongDigitalDeformationRetract {x}ᶜ

/-- Definitional expansion of `SimpleGraph.IsStrongDigitalDeformationRetractablePoint`. -/
lemma isStrongDigitalDeformationRetractablePoint_def (G : SimpleGraph V) (x : V) :
    G.IsStrongDigitalDeformationRetractablePoint x = G.IsStrongDigitalDeformationRetract {x}ᶜ :=
  rfl

/-- Logical characterization of `SimpleGraph.IsStrongDigitalDeformationRetractablePoint`. -/
@[simp]
lemma isStrongDigitalDeformationRetractablePoint_iff {G : SimpleGraph V} {x : V} :
    G.IsStrongDigitalDeformationRetractablePoint x ↔ G.IsStrongDigitalDeformationRetract {x}ᶜ :=
  Iff.rfl

/-- A **digital homotopic thinning** of `G` is a descending chain `Vseq 0 ⊇ Vseq 1 ⊇ ... ⊇ Vseq s`
starting at `Vseq 0 = Set.univ` in which each `Vseq (j + 1)` is a strong deformation retract of
`G.induce (Vseq j)`. -/
def IsDigitalHomotopicThinning (G : SimpleGraph V) {s : ℕ} (Vseq : Fin (s + 1) → Set V) : Prop :=
  Vseq 0 = Set.univ ∧
    (∀ j : Fin s, Vseq j.succ ⊆ Vseq j.castSucc) ∧
    ∀ j : Fin s, (G.induce (Vseq j.castSucc)).IsStrongDigitalDeformationRetract
      (Subtype.val ⁻¹' Vseq j.succ)

/-- Definitional expansion of `SimpleGraph.IsDigitalHomotopicThinning`. -/
lemma isDigitalHomotopicThinning_def (G : SimpleGraph V) {s : ℕ} (Vseq : Fin (s + 1) → Set V) :
    G.IsDigitalHomotopicThinning Vseq =
      (Vseq 0 = Set.univ ∧ (∀ j : Fin s, Vseq j.succ ⊆ Vseq j.castSucc) ∧
        ∀ j : Fin s, (G.induce (Vseq j.castSucc)).IsStrongDigitalDeformationRetract
          (Subtype.val ⁻¹' Vseq j.succ)) := rfl

/-- Logical characterization of `SimpleGraph.IsDigitalHomotopicThinning`. -/
lemma isDigitalHomotopicThinning_iff {G : SimpleGraph V} {s : ℕ} {Vseq : Fin (s + 1) → Set V} :
    G.IsDigitalHomotopicThinning Vseq ↔
      Vseq 0 = Set.univ ∧ (∀ j : Fin s, Vseq j.succ ⊆ Vseq j.castSucc) ∧
        ∀ j : Fin s, (G.induce (Vseq j.castSucc)).IsStrongDigitalDeformationRetract
          (Subtype.val ⁻¹' Vseq j.succ) := Iff.rfl

/-- Two simple graphs `G₁` and `G₂` are **digitally homotopy equivalent** if there exist
digitally continuous maps `f : V → W` and `g : W → V` such that `g ∘ f ≃ id` and
`f ∘ g ≃ id` in the sense of Boxer homotopy. -/
def IsBoxerHomotopyEquiv (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) : Prop :=
  ∃ (f : V → W) (g : W → V), G₁.DigitalContinuous G₂ f ∧ G₂.DigitalContinuous G₁ g ∧
    G₁.IsBoxerHomotopic G₁ (g ∘ f) id ∧ G₂.IsBoxerHomotopic G₂ (f ∘ g) id

/-- Definitional expansion of `SimpleGraph.IsBoxerHomotopyEquiv`. -/
lemma isBoxerHomotopyEquiv_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    G₁.IsBoxerHomotopyEquiv G₂ =
      (∃ (f : V → W) (g : W → V), G₁.DigitalContinuous G₂ f ∧ G₂.DigitalContinuous G₁ g ∧
        G₁.IsBoxerHomotopic G₁ (g ∘ f) id ∧ G₂.IsBoxerHomotopic G₂ (f ∘ g) id) := rfl

/-- Logical characterization of `SimpleGraph.IsBoxerHomotopyEquiv`. -/
lemma isBoxerHomotopyEquiv_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} :
    G₁.IsBoxerHomotopyEquiv G₂ ↔
      ∃ (f : V → W) (g : W → V), G₁.DigitalContinuous G₂ f ∧ G₂.DigitalContinuous G₁ g ∧
        G₁.IsBoxerHomotopic G₁ (g ∘ f) id ∧ G₂.IsBoxerHomotopic G₂ (f ∘ g) id := Iff.rfl

/-- Reflexivity of digital homotopy equivalence. -/
theorem IsBoxerHomotopyEquiv.refl (G : SimpleGraph V) : G.IsBoxerHomotopyEquiv G :=
  ⟨id, id, digitalContinuous_id G, digitalContinuous_id G,
    IsBoxerHomotopic.refl (digitalContinuous_id G), IsBoxerHomotopic.refl (digitalContinuous_id G)⟩

/-- Symmetry of digital homotopy equivalence. -/
theorem IsBoxerHomotopyEquiv.symm {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (h : G₁.IsBoxerHomotopyEquiv G₂) : G₂.IsBoxerHomotopyEquiv G₁ := by
  rcases h with ⟨f, g, hf, hg, hgf, hfg⟩
  exact ⟨g, f, hg, hf, hfg, hgf⟩

/-- Transitivity of digital homotopy equivalence. -/
theorem IsBoxerHomotopyEquiv.trans {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {G₃ : SimpleGraph U} (h₁₂ : G₁.IsBoxerHomotopyEquiv G₂)
    (h₂₃ : G₂.IsBoxerHomotopyEquiv G₃) : G₁.IsBoxerHomotopyEquiv G₃ := by
  rcases h₁₂ with ⟨f₁, g₁, hf₁, hg₁, hgf₁, hfg₁⟩
  rcases h₂₃ with ⟨f₂, g₂, hf₂, hg₂, hgf₂, hfg₂⟩
  refine ⟨f₂ ∘ f₁, g₁ ∘ g₂, hf₂.comp hf₁, hg₁.comp hg₂, ?_, ?_⟩
  · have hid : (g₁ ∘ g₂) ∘ (f₂ ∘ f₁) = g₁ ∘ (g₂ ∘ f₂) ∘ f₁ := rfl
    have hmid : G₁.IsBoxerHomotopic G₁ (g₁ ∘ (g₂ ∘ f₂) ∘ f₁) (g₁ ∘ id ∘ f₁) :=
      (IsBoxerHomotopic.refl hg₁).comp (hgf₂.comp (IsBoxerHomotopic.refl hf₁))
    rw [hid]
    exact hmid.trans hgf₁
  · have hid : (f₂ ∘ f₁) ∘ (g₁ ∘ g₂) = f₂ ∘ (f₁ ∘ g₁) ∘ g₂ := rfl
    have hmid : G₃.IsBoxerHomotopic G₃ (f₂ ∘ (f₁ ∘ g₁) ∘ g₂) (f₂ ∘ id ∘ g₂) :=
      (IsBoxerHomotopic.refl hf₂).comp (hfg₁.comp (IsBoxerHomotopic.refl hg₂))
    rw [hid]
    exact hmid.trans hfg₂

/-- Every graph isomorphism induces a digital homotopy equivalence. -/
theorem Iso.isBoxerHomotopyEquiv {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : G₁.IsBoxerHomotopyEquiv G₂ := by
  refine ⟨e, e.symm, e.toHom.digitalContinuous, e.symm.toHom.digitalContinuous, ?_, ?_⟩
  · have hgf : (e.symm : W → V) ∘ (e : V → W) = id := funext e.symm_apply_apply
    rw [hgf]
    exact IsBoxerHomotopic.refl (digitalContinuous_id G₁)
  · have hfg : (e : V → W) ∘ (e.symm : W → V) = id := funext e.apply_symm_apply
    rw [hfg]
    exact IsBoxerHomotopic.refl (digitalContinuous_id G₂)

/-- Graph isomorphisms transfer Boxer homotopy between conjugates. -/
theorem Iso.isBoxerHomotopic_iff {V' W' : Type*} {G₁ : SimpleGraph V} {G₁' : SimpleGraph V'}
    {G₂ : SimpleGraph W} {G₂' : SimpleGraph W'}
    (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') {f g : V → W} :
    G₁'.IsBoxerHomotopic G₂' (e₂ ∘ f ∘ e₁.symm) (e₂ ∘ g ∘ e₁.symm) ↔
      G₁.IsBoxerHomotopic G₂ f g := by
  constructor
  · intro h
    have he₂ : G₂'.DigitalContinuous G₂ e₂.symm := e₂.symm.toHom.digitalContinuous
    have he₁ : G₁.DigitalContinuous G₁' e₁ := e₁.toHom.digitalContinuous
    have hcomp := (IsBoxerHomotopic.refl he₂).comp (h.comp (IsBoxerHomotopic.refl he₁))
    have h1 : (e₂.symm : W' → W) ∘ (e₂ ∘ f ∘ e₁.symm) ∘ (e₁ : V → V') = f := by ext x; simp
    have h2 : (e₂.symm : W' → W) ∘ (e₂ ∘ g ∘ e₁.symm) ∘ (e₁ : V → V') = g := by ext x; simp
    rwa [h1, h2] at hcomp
  · intro h
    have he₂ : G₂.DigitalContinuous G₂' e₂ := e₂.toHom.digitalContinuous
    have he₁ : G₁'.DigitalContinuous G₁ e₁.symm := e₁.symm.toHom.digitalContinuous
    exact (IsBoxerHomotopic.refl he₂).comp (h.comp (IsBoxerHomotopic.refl he₁))

private lemma iso_pointedDigitalContractible_mp {A B : Type*} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (φ : GA ≃g GB) (a₀ : A)
    (h : GA.IsPointedBoxerContractible a₀) : GB.IsPointedBoxerContractible (φ a₀) := by
  have h1 := h.comp_left φ.toHom.digitalContinuous
  have h2 := h1.comp_right φ.symm.toHom.digitalContinuous
  have hpre : (φ.symm : B → A) ⁻¹' {a₀} = {φ a₀} := by
    ext b
    change φ.symm b = a₀ ↔ b = φ a₀
    exact RelIso.symm_apply_eq φ
  have hl : (φ.toHom ∘ id) ∘ (φ.symm.toHom : B → A) = id := by ext b; simp
  have hr : (φ.toHom ∘ fun _ : A ↦ a₀) ∘ (φ.symm.toHom : B → A) = fun _ ↦ φ a₀ := rfl
  rwa [isPointedBoxerContractible_iff, ← hpre, ← hl, ← hr]

/-- Graph isomorphisms preserve pointed digital contractibility. -/
theorem Iso.isPointedDigitalContractible_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (x₀ : V) :
    G₁.IsPointedBoxerContractible x₀ ↔ G₂.IsPointedBoxerContractible (e x₀) :=
  ⟨iso_pointedDigitalContractible_mp e x₀, fun h ↦ by
    simpa using iso_pointedDigitalContractible_mp e.symm (e x₀) h⟩

/-- Every strong digital deformation retract `A` of `G` is digitally homotopy equivalent to `G`. -/
theorem IsStrongDigitalDeformationRetract.isDigitalHomotopyEquiv {G : SimpleGraph V} {A : Set V}
    (h : G.IsStrongDigitalDeformationRetract A) :
    G.IsBoxerHomotopyEquiv (G.induce A) := by
  rcases h with ⟨r, hr_cont, hr_ret, hrel⟩
  have hval_cont : (G.induce A).DigitalContinuous G Subtype.val :=
    (Embedding.induce A).toHom.digitalContinuous
  refine ⟨r, Subtype.val, hr_cont, hval_cont, ?_, ?_⟩
  · exact isDigitalHomotopicRel_empty_iff.mp (hrel.mono (Set.empty_subset A))
  · have hcomp : r ∘ Subtype.val = id := funext hr_ret
    rw [hcomp]
    exact IsBoxerHomotopic.refl (digitalContinuous_id _)

private def induceNestedIso {G : SimpleGraph V} {S T : Set V} (hST : T ⊆ S) :
    (G.induce S).induce (Subtype.val ⁻¹' T) ≃g G.induce T where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, hST y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Every digital homotopic thinning chain `Vseq 0 ⊇ ... ⊇ Vseq s` gives a digital homotopy
equivalence between `G` and `G.induce (Vseq (Fin.last s))`. -/
theorem IsDigitalHomotopicThinning.isDigitalHomotopyEquiv {G : SimpleGraph V} {s : ℕ}
    {Vseq : Fin (s + 1) → Set V} (h : G.IsDigitalHomotopicThinning Vseq) :
    G.IsBoxerHomotopyEquiv (G.induce (Vseq (Fin.last s))) := by
  rcases h with ⟨h0, hsub, hsdr⟩
  have hstep : ∀ k : ℕ, (hk : k ≤ s) →
      G.IsBoxerHomotopyEquiv (G.induce (Vseq ⟨k, Nat.lt_succ_of_le hk⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : (⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1)) = 0 := rfl
      rw [heq, h0]
      exact (induceUnivIso G).symm.isBoxerHomotopyEquiv
    | succ k ih =>
      intro hk
      let j : Fin s := ⟨k, hk⟩
      have heq1 := (hsdr j).isDigitalHomotopyEquiv
      have heq2 := (@induceNestedIso V G _ _ (hsub j)).isBoxerHomotopyEquiv
      have hj_cast : j.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ := rfl
      have hj_succ : j.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      rw [← hj_succ]
      exact (ih (Nat.le_of_lt hk)).trans (hj_cast ▸ heq1.trans heq2)
  simpa [Fin.last] using hstep s le_rfl

/-- If `(G, x₀)` is pointed digitally contractible, then `{x₀}` is a strong digital deformation
retract of `G`. -/
theorem IsStrongDigitalDeformationRetract.of_pointedContractible {G : SimpleGraph V} {x₀ : V}
    (h : G.IsPointedBoxerContractible x₀) :
    G.IsStrongDigitalDeformationRetract {x₀} := by
  refine ⟨fun _ ↦ ⟨x₀, rfl⟩, digitalContinuous_const G (G.induce {x₀}) ⟨x₀, rfl⟩,
    fun a ↦ Subtype.ext a.2.symm, ?_⟩
  exact h.symm

/-- Every pointed digitally contractible graph is digitally homotopy equivalent to the singleton
induced graph `G.induce {x₀}`. -/
theorem IsPointedBoxerContractible.isBoxerHomotopyEquiv_singleton {G : SimpleGraph V} {x₀ : V}
    (h : G.IsPointedBoxerContractible x₀) :
    G.IsBoxerHomotopyEquiv (G.induce {x₀}) :=
  (IsStrongDigitalDeformationRetract.of_pointedContractible h).isDigitalHomotopyEquiv


/-! ### 4. Uncurried Boxer Homotopies, Unpointed Contractibility, and Subset Retractions -/

section UncurriedBoxerAndContractibility

variable {X Y Z W : Type*} {ρ : SimpleGraph X} {κ : SimpleGraph Y} {μ : SimpleGraph Z}
  {ν : SimpleGraph W}

/-- Uncurried length-`m` Boxer (Cartesian-product) digital homotopy `G : Y × [0, m]_ℤ → Z` from `g`
to `h` (allowing `m : ℕ` including `m = 0`). -/
def IsBoxerHomotopy (κ : SimpleGraph Y) (μ : SimpleGraph Z) (m : ℕ) (g h : Y → Z)
    (G : Y × Set.Icc (0 : ℤ) m → Z) : Prop :=
  (∀ u, G (u, digitalIntervalZero m) = g u) ∧ (∀ u, G (u, digitalIntervalEnd m) = h u) ∧
    (∀ t, κ.DigitalContinuous μ (fun u ↦ G (u, t))) ∧
    (∀ u, (digitalIntervalGraph 0 m).DigitalContinuous μ (fun t ↦ G (u, t)))

/-- Definitional unfolding of `SimpleGraph.IsBoxerHomotopy`. -/
theorem isBoxerHomotopy_def (κ : SimpleGraph Y) (μ : SimpleGraph Z) (m : ℕ) (g h : Y → Z)
    (G : Y × Set.Icc (0 : ℤ) m → Z) :
    IsBoxerHomotopy κ μ m g h G =
      ((∀ u, G (u, digitalIntervalZero m) = g u) ∧ (∀ u, G (u, digitalIntervalEnd m) = h u) ∧
        (∀ t, κ.DigitalContinuous μ (fun u ↦ G (u, t))) ∧
        (∀ u, (digitalIntervalGraph 0 m).DigitalContinuous μ (fun t ↦ G (u, t)))) := rfl

/-- Logical characterization of `SimpleGraph.IsBoxerHomotopy`. -/
@[simp, grind =] theorem isBoxerHomotopy_iff {m : ℕ} {g h : Y → Z}
    {G : Y × Set.Icc (0 : ℤ) m → Z} :
    IsBoxerHomotopy κ μ m g h G ↔
      (∀ u, G (u, digitalIntervalZero m) = g u) ∧ (∀ u, G (u, digitalIntervalEnd m) = h u) ∧
        (∀ t, κ.DigitalContinuous μ (fun u ↦ G (u, t))) ∧
        (∀ u, (digitalIntervalGraph 0 m).DigitalContinuous μ (fun t ↦ G (u, t))) := Iff.rfl

/-- `IsBoxerHomotopy κ μ m g h G` is equivalent to Cartesian-product digital continuity on
`κ □ digitalIntervalGraph 0 m` with endpoints `g` and `h`. -/
theorem isBoxerHomotopy_iff_boxProd {m : ℕ} {g h : Y → Z} {G : Y × Set.Icc (0 : ℤ) m → Z} :
    IsBoxerHomotopy κ μ m g h G ↔
      (∀ u, G (u, digitalIntervalZero m) = g u) ∧ (∀ u, G (u, digitalIntervalEnd m) = h u) ∧
        (κ □ digitalIntervalGraph 0 m).DigitalContinuous μ G := by
  rw [isBoxerHomotopy_iff, digitalContinuous_boxProd_iff]

/-- Equivalence of `SimpleGraph.IsBoxerHomotopic` (defined with `0 < m`) and existence of an
uncurried `IsBoxerHomotopy` of arbitrary length `m : ℕ`. -/
theorem isBoxerHomotopic_iff_exists_isBoxerHomotopy {g h : Y → Z} :
    κ.IsBoxerHomotopic μ g h ↔
      ∃ m : ℕ, ∃ G : Y × Set.Icc (0 : ℤ) m → Z, IsBoxerHomotopy κ μ m g h G := by
  constructor
  · rintro ⟨m, _, H, h0, hm, hX, hT⟩
    exact ⟨m, fun p ↦ H p.1 p.2, h0, hm, hX, hT⟩
  · rintro ⟨m, G, h0, hm, hX, hT⟩
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have hgh : ∀ u, g u = h u := fun u ↦ (h0 u).symm.trans (hm u)
      have hg : κ.DigitalContinuous μ g := by
        simpa only [funext h0] using hX (digitalIntervalZero 0)
      exact ⟨1, Nat.one_pos, fun u _ ↦ g u, fun _ ↦ rfl, hgh,
        fun _ ↦ hg, fun u ↦ digitalContinuous_const _ _ (g u)⟩
    · exact ⟨m, hmpos, fun u t ↦ G (u, t), h0, hm, hX, hT⟩

/-- Postcomposition preserves `IsBoxerHomotopic`. -/
theorem IsBoxerHomotopic.comp_left {g₁ g₂ : Y → Z} {k : Z → W}
    (hk : μ.DigitalContinuous ν k) (H : κ.IsBoxerHomotopic μ g₁ g₂) :
    κ.IsBoxerHomotopic ν (k ∘ g₁) (k ∘ g₂) := by
  obtain ⟨m, hm, F, h0, h1, hX, hT⟩ := H
  exact ⟨m, hm, fun u t ↦ k (F u t), fun u ↦ congrArg k (h0 u), fun u ↦ congrArg k (h1 u),
    fun t ↦ hk.comp (hX t), fun u ↦ hk.comp (hT u)⟩

/-- Precomposition preserves `IsBoxerHomotopic`. -/
theorem IsBoxerHomotopic.comp_right {g₁ g₂ : Y → Z} {f : X → Y}
    (H : κ.IsBoxerHomotopic μ g₁ g₂) (hf : ρ.DigitalContinuous κ f) :
    ρ.IsBoxerHomotopic μ (g₁ ∘ f) (g₂ ∘ f) := by
  obtain ⟨m, hm, F, h0, h1, hX, hT⟩ := H
  exact ⟨m, hm, fun x t ↦ F (f x) t, fun x ↦ h0 (f x), fun x ↦ h1 (f x),
    fun t ↦ (hX t).comp hf, fun x ↦ hT (f x)⟩

/-- Predicate asserting that a specific map `g : Y → Z` is a Boxer digital homotopy equivalence. -/
def IsBoxerHomotopyEquivMap (κ : SimpleGraph Y) (μ : SimpleGraph Z) (g : Y → Z) : Prop :=
  κ.DigitalContinuous μ g ∧ ∃ h : Z → Y, μ.DigitalContinuous κ h ∧
    κ.IsBoxerHomotopic κ (h ∘ g) id ∧ μ.IsBoxerHomotopic μ (g ∘ h) id

/-- Definitional unfolding of `SimpleGraph.IsBoxerHomotopyEquivMap`. -/
theorem isBoxerHomotopyEquivMap_def (κ : SimpleGraph Y) (μ : SimpleGraph Z) (g : Y → Z) :
    IsBoxerHomotopyEquivMap κ μ g =
      (κ.DigitalContinuous μ g ∧ ∃ h : Z → Y, μ.DigitalContinuous κ h ∧
        κ.IsBoxerHomotopic κ (h ∘ g) id ∧ μ.IsBoxerHomotopic μ (g ∘ h) id) := rfl

/-- Characterization of `IsBoxerHomotopyEquiv κ μ` via `IsBoxerHomotopyEquivMap`. -/
theorem isDigitalHomotopyEquiv_iff_exists_map :
    κ.IsBoxerHomotopyEquiv μ ↔ ∃ g : Y → Z, IsBoxerHomotopyEquivMap κ μ g :=
  ⟨fun ⟨f, g, hf, hg, h1, h2⟩ ↦ ⟨f, hf, g, hg, h1, h2⟩,
    fun ⟨f, hf, g, hg, h1, h2⟩ ↦ ⟨f, g, hf, hg, h1, h2⟩⟩

/-- The identity map is a Boxer digital homotopy equivalence. -/
theorem isBoxerHomotopyEquivMap_id (κ : SimpleGraph Y) : IsBoxerHomotopyEquivMap κ κ id :=
  ⟨digitalContinuous_id κ, id, digitalContinuous_id κ,
    IsBoxerHomotopic.refl (digitalContinuous_id κ),
    IsBoxerHomotopic.refl (digitalContinuous_id κ)⟩

/-- Composition of Boxer digital homotopy equivalences is a Boxer digital homotopy equivalence. -/
theorem IsBoxerHomotopyEquivMap.comp {g : Z → W} {f : Y → Z}
    (hg : IsBoxerHomotopyEquivMap μ ν g) (hf : IsBoxerHomotopyEquivMap κ μ f) :
    IsBoxerHomotopyEquivMap κ ν (g ∘ f) := by
  rcases hg with ⟨hgc, g', hg'c, hg1, hg2⟩
  rcases hf with ⟨hfc, f', hf'c, hf1, hf2⟩
  refine ⟨hgc.comp hfc, f' ∘ g', hf'c.comp hg'c, ?_, ?_⟩
  · exact ((hg1.comp_left hf'c).comp_right hfc).trans hf1
  · exact ((hf2.comp_left hgc).comp_right hg'c).trans hg2

/-- Every unbundled digital isomorphism is a Boxer digital homotopy equivalence. -/
theorem Digital.IsDigitalIso.isBoxerHomotopyEquivMap {g : Y → Z}
    (hg : PaperLib.SimpleGraph.Digital.IsDigitalIso κ μ g) :
    IsBoxerHomotopyEquivMap κ μ g := by
  obtain ⟨e, rfl⟩ := PaperLib.SimpleGraph.Digital.isDigitalIso_iff_exists_iso.mp hg
  refine ⟨e.digitalContinuous, e.symm, e.digitalContinuous_symm, ?_, ?_⟩
  · have h1 : (e.symm ∘ e : Y → Y) = id := funext e.left_inv
    rw [h1]; exact IsBoxerHomotopic.refl (digitalContinuous_id κ)
  · have h2 : (e ∘ e.symm : Z → Z) = id := funext e.right_inv
    rw [h2]; exact IsBoxerHomotopic.refl (digitalContinuous_id μ)

/-- Unpointed Boxer digital contractibility of `(Y, κ)`: `Y` is nonempty and `id` is Boxer
homotopic to some constant map. -/
def IsBoxerContractible (κ : SimpleGraph Y) : Prop :=
  Nonempty Y ∧ ∃ y₀ : Y, κ.IsBoxerHomotopic κ id (fun _ ↦ y₀)

/-- Definitional unfolding of `SimpleGraph.IsBoxerContractible`. -/
theorem isBoxerContractible_def (κ : SimpleGraph Y) :
    IsBoxerContractible κ = (Nonempty Y ∧ ∃ y₀ : Y, κ.IsBoxerHomotopic κ id (fun _ ↦ y₀)) := rfl

/-- Logical characterization of `SimpleGraph.IsBoxerContractible`. -/
@[simp, grind =] theorem isBoxerContractible_iff :
    IsBoxerContractible κ ↔ Nonempty Y ∧ ∃ y₀ : Y, κ.IsBoxerHomotopic κ id (fun _ ↦ y₀) := Iff.rfl

/-- Every Boxer-contractible digital graph is connected. -/
theorem IsBoxerContractible.connected (h : IsBoxerContractible κ) : κ.Connected := by
  rcases h with ⟨hne, y₀, H⟩
  obtain ⟨m, _, F, h0, hm, _, hT⟩ := H
  have hreach : ∀ u : Y, κ.Reachable u y₀ := fun u ↦ by
    have hr := (hT u).reachable
      (preconnected_digitalIntervalGraph 0 m (digitalIntervalZero m) (digitalIntervalEnd m))
    change κ.Reachable (F u ⟨0, _⟩) (F u ⟨m, _⟩) at hr
    rwa [h0 u, hm u] at hr
  exact { preconnected := fun u v ↦ (hreach u).trans (hreach v).symm, nonempty := hne }

/-- The digital $0$-sphere `digitalSphereGraph 0 l` is not Boxer-contractible for any `l`. -/
theorem not_isBoxerContractible_digitalSphereGraph_zero (l : ℕ) :
    ¬ IsBoxerContractible (digitalSphereGraph 0 l) :=
  fun h ↦ not_connected_digitalSphereGraph_zero l h.connected

/-- Subspace Boxer contractibility of `U ⊆ Y` inside `(Y, κ)`. -/
def IsBoxerContractibleIn (κ : SimpleGraph Y) (U : Set Y) : Prop :=
  U = ∅ ∨ ∃ y₀ : Y, (κ.induce U).IsBoxerHomotopic κ Subtype.val (fun _ ↦ y₀)

/-- Definitional unfolding of `SimpleGraph.IsBoxerContractibleIn`. -/
theorem isBoxerContractibleIn_def (κ : SimpleGraph Y) (U : Set Y) :
    IsBoxerContractibleIn κ U =
      (U = ∅ ∨ ∃ y₀ : Y, (κ.induce U).IsBoxerHomotopic κ Subtype.val (fun _ ↦ y₀)) := rfl

/-- Logical characterization of `SimpleGraph.IsBoxerContractibleIn`. -/
@[simp, grind =] theorem isBoxerContractibleIn_iff {U : Set Y} :
    IsBoxerContractibleIn κ U ↔
      U = ∅ ∨ ∃ y₀ : Y, (κ.induce U).IsBoxerHomotopic κ Subtype.val (fun _ ↦ y₀) := Iff.rfl

/-- In a nonempty ambient `(Y, κ)`, `IsBoxerContractibleIn κ U` holds iff `Subtype.val : U → Y`
is Boxer-homotopic to a constant map. -/
theorem isBoxerContractibleIn_iff_of_nonempty [Nonempty Y] {U : Set Y} :
    IsBoxerContractibleIn κ U ↔
      ∃ y₀ : Y, (κ.induce U).IsBoxerHomotopic κ Subtype.val (fun _ ↦ y₀) := by
  refine ⟨fun h ↦ h.elim (fun hU ↦ ?_) id, Or.inr⟩
  refine ⟨Classical.arbitrary Y, 1, Nat.one_pos, fun u _ ↦ u.1, fun _ ↦ rfl,
    fun u ↦ False.elim (by rw [hU] at u; exact u.2),
    fun _ ↦ digitalContinuous_subtypeVal κ U,
    fun u ↦ False.elim (by rw [hU] at u; exact u.2)⟩

/-- Digital retraction `r : Y → U` of `(Y, κ)` onto a subset `U ⊆ Y`. -/
def IsDigitalSubsetRetraction (κ : SimpleGraph Y) (U : Set Y) (r : Y → U) : Prop :=
  κ.DigitalContinuous (κ.induce U) r ∧ ∀ u : U, r u.1 = u

/-- Definitional unfolding of `SimpleGraph.IsDigitalSubsetRetraction`. -/
theorem isDigitalSubsetRetraction_def (κ : SimpleGraph Y) (U : Set Y) (r : Y → U) :
    IsDigitalSubsetRetraction κ U r =
      (κ.DigitalContinuous (κ.induce U) r ∧ ∀ u : U, r u.1 = u) := rfl

/-- Logical characterization of `SimpleGraph.IsDigitalSubsetRetraction`. -/
@[simp, grind =] theorem isDigitalSubsetRetraction_iff {U : Set Y} {r : Y → U} :
    IsDigitalSubsetRetraction κ U r ↔
      κ.DigitalContinuous (κ.induce U) r ∧ ∀ u : U, r u.1 = u := Iff.rfl

/-- Every digital subset retraction is surjective. -/
theorem IsDigitalSubsetRetraction.surjective {U : Set Y} {r : Y → U}
    (hr : IsDigitalSubsetRetraction κ U r) : Function.Surjective r := fun u ↦ ⟨u.1, hr.2 u⟩

end UncurriedBoxerAndContractibility

end SimpleGraph
