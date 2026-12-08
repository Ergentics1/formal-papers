module

public import PaperLib.Computability.CommunicationComplexity.InteractiveProtocol

/-!
# Communication Trees, Local Protocols, Cross-Fooling Sets, and Lower Bounds

Adaptive deterministic two-player communication trees and local protocols for partial and total
functions $f : X \times Y \to \mathrm{Option}\,Z$:

1. **Communication trees (`CommTree`)**: `CommTree X Y Λ`, `depth`, `numLeaves`
   (`one_le_numLeaves`, `numLeaves_le_two_pow`), `reachLabel`, `mapLeaves`, `restrict`, and
   `InteractiveProtocol.toCommTree`.
2. **Leaf partitions**: `CommTree.leafRegions` and `CommTree.leafIndex`, partitioning $X \times Y$
   into pairwise disjoint leaf rectangles on which `P.reachLabel` is constant.
3. **Global and local semantics**: `CommTree.runGlobal`, `CommTree.ComputesPartial`,
   `CommTree.ComputesPartialOn`, `CommTree.Computes`, `CommTree.runLocal`,
   `CommTree.ComputesLocal`, `CommTree.toLocal`, `HasClassicalComplexity`,
   `HasLocalClassicalComplexity`, `classicalComplexity`, and `localClassicalComplexity`.
4. **Monochromaticity, collapse, and lower bounds**: `IsPartialMono`,
   `isPartialMono_some_iff_isMonochromatic`,
   `exists_leafPartition_isPartialMono_of_hasLocalClassicalComplexity`,
   `hasLocalClassicalComplexity_iff_hasClassicalComplexity_total`,
   `localClassicalComplexity_eq_classicalComplexity_total`, `IsCrossFoolingSet`, range and
   cross-fooling bounds, `root_split_of_computes`, and
   `not_hasClassicalComplexity_succ_of_partition_fooling`.
5. **Witnesses**: constants (`0`), non-constants (`≥ 1`), `eqFun Bool` (`≥ 2`), and `partialDiag`
   on `Fin n → Bool` (`localClassicalComplexity = 0`, `n ≤ classicalComplexity`).
-/

@[expose] public section

namespace CommunicationComplexity

variable {X Y Z Λ Λ' X' Y' : Type*}

/-! ### Adaptive Communication Trees and Interactive Simulation -/

/-- Adaptive deterministic two-player communication tree on $X \times Y$ with leaf labels in
$\Lambda$. -/
inductive CommTree (X Y Λ : Type*) where
  /-- Terminal leaf node emitting a label in $\Lambda$. -/
  | leaf (label : Λ)
  /-- Alice decision node branching to `zero` on `false` and `one` on `true`. -/
  | alice (decideBit : X → Bool) (zero one : CommTree X Y Λ)
  /-- Bob decision node branching to `zero` on `false` and `one` on `true`. -/
  | bob (decideBit : Y → Bool) (zero one : CommTree X Y Λ)

/-- Height (worst-case bit depth) of a communication tree. -/
def CommTree.depth : CommTree X Y Λ → ℕ
  | .leaf _ => 0 | .alice _ z o => 1 + max z.depth o.depth | .bob _ z o => 1 + max z.depth o.depth

lemma CommTree.depth_def (P : CommTree X Y Λ) : P.depth = match P with
  | .leaf _ => 0 | .alice _ z o => 1 + max z.depth o.depth
  | .bob _ z o => 1 + max z.depth o.depth := by cases P <;> rfl

@[simp, grind =] lemma CommTree.depth_leaf (l : Λ) :
    (CommTree.leaf l : CommTree X Y Λ).depth = 0 := rfl

@[simp, grind =] lemma CommTree.depth_alice (d : X → Bool) (z o : CommTree X Y Λ) :
    (CommTree.alice d z o).depth = 1 + max z.depth o.depth := rfl

@[simp, grind =] lemma CommTree.depth_bob (d : Y → Bool) (z o : CommTree X Y Λ) :
    (CommTree.bob d z o).depth = 1 + max z.depth o.depth := rfl

/-- Number of leaves in a communication tree. -/
def CommTree.numLeaves : CommTree X Y Λ → ℕ
  | .leaf _ => 1 | .alice _ z o => z.numLeaves + o.numLeaves
  | .bob _ z o => z.numLeaves + o.numLeaves

lemma CommTree.numLeaves_def (P : CommTree X Y Λ) : P.numLeaves = match P with
  | .leaf _ => 1 | .alice _ z o => z.numLeaves + o.numLeaves
  | .bob _ z o => z.numLeaves + o.numLeaves := by cases P <;> rfl

@[simp, grind =] lemma CommTree.numLeaves_leaf (l : Λ) :
    (CommTree.leaf l : CommTree X Y Λ).numLeaves = 1 := rfl

@[simp, grind =] lemma CommTree.numLeaves_alice (d : X → Bool) (z o : CommTree X Y Λ) :
    (CommTree.alice d z o).numLeaves = z.numLeaves + o.numLeaves := rfl

@[simp, grind =] lemma CommTree.numLeaves_bob (d : Y → Bool) (z o : CommTree X Y Λ) :
    (CommTree.bob d z o).numLeaves = z.numLeaves + o.numLeaves := rfl

/-- Every communication tree has at least one leaf. -/
theorem CommTree.one_le_numLeaves (P : CommTree X Y Λ) : 1 ≤ P.numLeaves := by
  induction P with | leaf _ => simp | alice _ _ _ _ _ => simp; omega | bob _ _ _ _ _ => simp; omega

private lemma add_le_two_pow_succ_max {a b d₁ d₂ : ℕ} (ha : a ≤ 2 ^ d₁) (hb : b ≤ 2 ^ d₂) :
    a + b ≤ 2 ^ (1 + max d₁ d₂) := by
  have h₁ := ha.trans (Nat.pow_le_pow_right (by omega) (le_max_left d₁ d₂))
  have h₂ := hb.trans (Nat.pow_le_pow_right (by omega) (le_max_right d₁ d₂))
  rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_two]; exact Nat.add_le_add h₁ h₂

/-- A communication tree of depth $d$ has at most $2^d$ leaves. -/
theorem CommTree.numLeaves_le_two_pow (P : CommTree X Y Λ) : P.numLeaves ≤ 2 ^ P.depth := by
  induction P with
  | leaf _ => simp
  | alice _ _ _ ihz iho => exact add_le_two_pow_succ_max ihz iho
  | bob _ _ _ ihz iho => exact add_le_two_pow_succ_max ihz iho

/-- Leaf label reached by executing a communication tree on $(x, y) \in X \times Y$. -/
def CommTree.reachLabel : CommTree X Y Λ → X → Y → Λ
  | .leaf label, _, _ => label
  | .alice d z o, x, y => if d x then o.reachLabel x y else z.reachLabel x y
  | .bob d z o, x, y => if d y then o.reachLabel x y else z.reachLabel x y

lemma CommTree.reachLabel_def (P : CommTree X Y Λ) (x : X) (y : Y) : P.reachLabel x y = match P with
  | .leaf l => l | .alice d z o => if d x then o.reachLabel x y else z.reachLabel x y
  | .bob d z o => if d y then o.reachLabel x y else z.reachLabel x y := by cases P <;> rfl

@[simp, grind =] lemma CommTree.reachLabel_leaf (l : Λ) (x : X) (y : Y) :
    (CommTree.leaf l : CommTree X Y Λ).reachLabel x y = l := rfl

@[simp, grind =] lemma CommTree.reachLabel_alice (d : X → Bool) (z o : CommTree X Y Λ) (x : X)
    (y : Y) : (CommTree.alice d z o).reachLabel x y =
      if d x then o.reachLabel x y else z.reachLabel x y := rfl

@[simp, grind =] lemma CommTree.reachLabel_bob (d : Y → Bool) (z o : CommTree X Y Λ) (x : X)
    (y : Y) : (CommTree.bob d z o).reachLabel x y =
      if d y then o.reachLabel x y else z.reachLabel x y := rfl

/-- Relabel all leaves of a communication tree via $\varphi : \Lambda \to \Lambda'$. -/
def CommTree.mapLeaves : CommTree X Y Λ → (Λ → Λ') → CommTree X Y Λ'
  | .leaf label, φ => .leaf (φ label)
  | .alice d z o, φ => .alice d (z.mapLeaves φ) (o.mapLeaves φ)
  | .bob d z o, φ => .bob d (z.mapLeaves φ) (o.mapLeaves φ)

lemma CommTree.mapLeaves_def (P : CommTree X Y Λ) (φ : Λ → Λ') : P.mapLeaves φ = match P with
  | .leaf l => .leaf (φ l) | .alice d z o => .alice d (z.mapLeaves φ) (o.mapLeaves φ)
  | .bob d z o => .bob d (z.mapLeaves φ) (o.mapLeaves φ) := by cases P <;> rfl

@[simp, grind =] lemma CommTree.mapLeaves_leaf (l : Λ) (φ : Λ → Λ') :
    (CommTree.leaf l : CommTree X Y Λ).mapLeaves φ = .leaf (φ l) := rfl

@[simp, grind =] lemma CommTree.mapLeaves_alice (d : X → Bool) (z o : CommTree X Y Λ)
    (φ : Λ → Λ') :
    (CommTree.alice d z o).mapLeaves φ = .alice d (z.mapLeaves φ) (o.mapLeaves φ) := rfl

@[simp, grind =] lemma CommTree.mapLeaves_bob (d : Y → Bool) (z o : CommTree X Y Λ)
    (φ : Λ → Λ') :
    (CommTree.bob d z o).mapLeaves φ = .bob d (z.mapLeaves φ) (o.mapLeaves φ) := rfl

@[simp, grind =] lemma CommTree.depth_mapLeaves (P : CommTree X Y Λ) (φ : Λ → Λ') :
    (P.mapLeaves φ).depth = P.depth := by induction P <;> simp [*]

@[simp, grind =] lemma CommTree.numLeaves_mapLeaves (P : CommTree X Y Λ) (φ : Λ → Λ') :
    (P.mapLeaves φ).numLeaves = P.numLeaves := by induction P <;> simp [*]

@[simp, grind =] lemma CommTree.reachLabel_mapLeaves (P : CommTree X Y Λ) (φ : Λ → Λ')
    (x : X) (y : Y) : (P.mapLeaves φ).reachLabel x y = φ (P.reachLabel x y) := by
  induction P with
  | leaf _ => simp
  | alice d _ _ ihz iho => cases h : d x <;> simp [h, ihz, iho]
  | bob d _ _ ihz iho => cases h : d y <;> simp [h, ihz, iho]

/-- Pullback of a communication tree along $\iota_X : X' \to X$, $\iota_Y : Y' \to Y$. -/
def CommTree.restrict : CommTree X Y Λ → (X' → X) → (Y' → Y) → CommTree X' Y' Λ
  | .leaf label, _, _ => .leaf label
  | .alice d z o, ιX, ιY => .alice (d ∘ ιX) (z.restrict ιX ιY) (o.restrict ιX ιY)
  | .bob d z o, ιX, ιY => .bob (d ∘ ιY) (z.restrict ιX ιY) (o.restrict ιX ιY)

lemma CommTree.restrict_def (P : CommTree X Y Λ) (ιX : X' → X) (ιY : Y' → Y) :
    P.restrict ιX ιY = match P with
      | .leaf l => .leaf l | .alice d z o => .alice (d ∘ ιX) (z.restrict ιX ιY) (o.restrict ιX ιY)
      | .bob d z o => .bob (d ∘ ιY) (z.restrict ιX ιY) (o.restrict ιX ιY) := by cases P <;> rfl

@[simp, grind =] lemma CommTree.restrict_leaf (l : Λ) (ιX : X' → X) (ιY : Y' → Y) :
    (CommTree.leaf l : CommTree X Y Λ).restrict ιX ιY = .leaf l := rfl

@[simp, grind =] lemma CommTree.restrict_alice (d : X → Bool) (z o : CommTree X Y Λ)
    (ιX : X' → X) (ιY : Y' → Y) : (CommTree.alice d z o).restrict ιX ιY =
      .alice (d ∘ ιX) (z.restrict ιX ιY) (o.restrict ιX ιY) := rfl

@[simp, grind =] lemma CommTree.restrict_bob (d : Y → Bool) (z o : CommTree X Y Λ)
    (ιX : X' → X) (ιY : Y' → Y) : (CommTree.bob d z o).restrict ιX ιY =
      .bob (d ∘ ιY) (z.restrict ιX ιY) (o.restrict ιX ιY) := rfl

@[simp, grind =] lemma CommTree.depth_restrict (P : CommTree X Y Λ) (ιX : X' → X) (ιY : Y' → Y) :
    (P.restrict ιX ιY).depth = P.depth := by induction P <;> simp [*]

@[simp, grind =] lemma CommTree.numLeaves_restrict (P : CommTree X Y Λ)
    (ιX : X' → X) (ιY : Y' → Y) : (P.restrict ιX ιY).numLeaves = P.numLeaves := by
  induction P <;> simp [*]

@[simp, grind =] lemma CommTree.reachLabel_restrict (P : CommTree X Y Λ)
    (ιX : X' → X) (ιY : Y' → Y) (x' : X') (y' : Y') :
    (P.restrict ιX ιY).reachLabel x' y' = P.reachLabel (ιX x') (ιY y') := by
  induction P with
  | leaf _ => simp
  | alice d _ _ ihz iho => cases h : d (ιX x') <;> simp [h, ihz, iho]
  | bob d _ _ ihz iho => cases h : d (ιY y') <;> simp [h, ihz, iho]

/-- Recursive subtree of an interactive protocol with `r` rounds remaining after `m` rounds with
prior transcript `hist`. -/
def InteractiveProtocol.toCommTreeFrom {c : ℕ} (P : InteractiveProtocol X Y Z c) :
    ∀ (r m : ℕ), m + r = c → (Fin m → Bool) → CommTree X Y Z
  | 0, _, hm, hist => .leaf (P.out (hist ∘ Fin.cast hm.symm))
  | r + 1, m, hm, hist =>
    let t : Fin c := ⟨m, by omega⟩
    let ext b (i : Fin (m + 1)) := if hi : i.1 < m then hist ⟨i.1, hi⟩ else b
    if P.aliceSpeaks t hist then .alice (fun x ↦ P.aliceBit t x hist)
      (P.toCommTreeFrom r (m + 1) (by omega) (ext false))
      (P.toCommTreeFrom r (m + 1) (by omega) (ext true))
    else .bob (fun y ↦ P.bobBit t y hist) (P.toCommTreeFrom r (m + 1) (by omega) (ext false))
      (P.toCommTreeFrom r (m + 1) (by omega) (ext true))

private lemma InteractiveProtocol.depth_toCommTreeFrom {c : ℕ} (P : InteractiveProtocol X Y Z c) :
    ∀ (r m : ℕ) (hm : m + r = c) (hist : Fin m → Bool), (P.toCommTreeFrom r m hm hist).depth = r
  | 0, _, _, _ => by simp [InteractiveProtocol.toCommTreeFrom]
  | r + 1, m, hm, hist => by
    rw [InteractiveProtocol.toCommTreeFrom]; dsimp only
    split_ifs <;> simp [P.depth_toCommTreeFrom r (m + 1), Nat.add_comm]

private lemma InteractiveProtocol.reachLabel_toCommTreeFrom {c : ℕ}
    (P : InteractiveProtocol X Y Z c) (x : X) (y : Y) :
    ∀ (r m : ℕ) (hm : m + r = c) (hist : Fin m → Bool),
      hist = P.partialTranscript x y m (by omega) →
      (P.toCommTreeFrom r m hm hist).reachLabel x y = P.run x y
  | 0, m, hm, hist, hhist => by
    cases hm; subst hhist
    simp [InteractiveProtocol.toCommTreeFrom, InteractiveProtocol.run_eq,
      InteractiveProtocol.transcript_eq]
  | r + 1, m, hm, hist, hhist => by
    rw [InteractiveProtocol.toCommTreeFrom]; dsimp only
    have hm1 : m + 1 ≤ c := by omega
    let prev := P.partialTranscript x y m (by omega)
    have hnext (b : Bool) (hb : P.stepBit x y ⟨m, hm1⟩ prev = b) :
        (fun i : Fin (m + 1) ↦ if hi : i.1 < m then hist ⟨i.1, hi⟩ else b) =
          P.partialTranscript x y (m + 1) hm1 := by
      ext i; by_cases hi : i.1 < m
      · simp [hi, hhist]
      · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.2 hi)
        subst him; simp only [hi, ↓reduceDIte, P.partialTranscript_succ_self x y m hm1]
        exact hb.symm
    split_ifs with hs
    · have hb0 : P.aliceBit ⟨m, hm1⟩ x hist = P.stepBit x y ⟨m, hm1⟩ prev := by
        rw [hhist] at hs; simp [hs, hhist, prev]
      rw [CommTree.reachLabel_alice, hb0]; cases hb : P.stepBit x y ⟨m, hm1⟩ prev <;>
        simp [P.reachLabel_toCommTreeFrom x y r (m + 1) (by omega) _ (hnext _ hb)]
    · have hb0 : P.bobBit ⟨m, hm1⟩ y hist = P.stepBit x y ⟨m, hm1⟩ prev := by
        rw [hhist] at hs; simp [hs, hhist, prev]
      rw [CommTree.reachLabel_bob, hb0]; cases hb : P.stepBit x y ⟨m, hm1⟩ prev <;>
        simp [P.reachLabel_toCommTreeFrom x y r (m + 1) (by omega) _ (hnext _ hb)]

/-- Canonical embedding of a $c$-bit interactive protocol into a depth-$c$ `CommTree`. -/
def InteractiveProtocol.toCommTree {c : ℕ} (P : InteractiveProtocol X Y Z c) : CommTree X Y Z :=
  P.toCommTreeFrom c 0 (Nat.zero_add c) Fin.elim0

lemma InteractiveProtocol.toCommTree_def {c : ℕ} (P : InteractiveProtocol X Y Z c) :
    P.toCommTree = P.toCommTreeFrom c 0 (Nat.zero_add c) Fin.elim0 := rfl

@[simp, grind =] lemma InteractiveProtocol.depth_toCommTree {c : ℕ}
    (P : InteractiveProtocol X Y Z c) : P.toCommTree.depth = c :=
  P.depth_toCommTreeFrom c 0 (Nat.zero_add c) Fin.elim0

lemma InteractiveProtocol.depth_toCommTree_le {c : ℕ} (P : InteractiveProtocol X Y Z c) :
    P.toCommTree.depth ≤ c := P.depth_toCommTree.le

@[simp, grind =] lemma InteractiveProtocol.reachLabel_toCommTree {c : ℕ}
    (P : InteractiveProtocol X Y Z c) (x : X) (y : Y) : P.toCommTree.reachLabel x y = P.run x y :=
  P.reachLabel_toCommTreeFrom x y c 0 (Nat.zero_add c) Fin.elim0 (funext fun i ↦ Fin.elim0 i)

/-! ### Leaf Region Partition -/

private lemma fin_add_cases {m n : ℕ} (i : Fin (m + n)) :
    (∃ j : Fin m, i = Fin.castAdd n j) ∨ (∃ j : Fin n, i = Fin.natAdd m j) := by
  by_cases hi : i.1 < m
  · exact Or.inl ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨i.1 - m, by omega⟩, Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩

/-- Combinatorial rectangle and leaf label associated to each leaf index of a tree. -/
def CommTree.leafRegions : ∀ (P : CommTree X Y Λ), Fin P.numLeaves → Set X × Set Y × Λ
  | .leaf label, _ => (Set.univ, Set.univ, label)
  | .alice d z o, i => Fin.addCases
      (fun j ↦ let r := z.leafRegions j; ({x | d x = false} ∩ r.1, r.2.1, r.2.2))
      (fun j ↦ let r := o.leafRegions j; ({x | d x = true} ∩ r.1, r.2.1, r.2.2)) i
  | .bob d z o, i => Fin.addCases
      (fun j ↦ let r := z.leafRegions j; (r.1, {y | d y = false} ∩ r.2.1, r.2.2))
      (fun j ↦ let r := o.leafRegions j; (r.1, {y | d y = true} ∩ r.2.1, r.2.2)) i

@[simp, grind =] lemma CommTree.leafRegions_leaf (l : Λ)
    (i : Fin (CommTree.leaf l : CommTree X Y Λ).numLeaves) :
    (CommTree.leaf l : CommTree X Y Λ).leafRegions i = (Set.univ, Set.univ, l) := rfl

@[simp, grind =] lemma CommTree.leafRegions_alice_castAdd (d : X → Bool) (z o : CommTree X Y Λ)
    (j : Fin z.numLeaves) : (CommTree.alice d z o).leafRegions (Fin.castAdd o.numLeaves j) =
      ({x | d x = false} ∩ (z.leafRegions j).1, (z.leafRegions j).2.1, (z.leafRegions j).2.2) :=
  Fin.addCases_left j

@[simp, grind =] lemma CommTree.leafRegions_alice_natAdd (d : X → Bool) (z o : CommTree X Y Λ)
    (j : Fin o.numLeaves) : (CommTree.alice d z o).leafRegions (Fin.natAdd z.numLeaves j) =
      ({x | d x = true} ∩ (o.leafRegions j).1, (o.leafRegions j).2.1, (o.leafRegions j).2.2) :=
  Fin.addCases_right j

@[simp, grind =] lemma CommTree.leafRegions_bob_castAdd (d : Y → Bool) (z o : CommTree X Y Λ)
    (j : Fin z.numLeaves) : (CommTree.bob d z o).leafRegions (Fin.castAdd o.numLeaves j) =
      ((z.leafRegions j).1, {y | d y = false} ∩ (z.leafRegions j).2.1, (z.leafRegions j).2.2) :=
  Fin.addCases_left j

@[simp, grind =] lemma CommTree.leafRegions_bob_natAdd (d : Y → Bool) (z o : CommTree X Y Λ)
    (j : Fin o.numLeaves) : (CommTree.bob d z o).leafRegions (Fin.natAdd z.numLeaves j) =
      ((o.leafRegions j).1, {y | d y = true} ∩ (o.leafRegions j).2.1, (o.leafRegions j).2.2) :=
  Fin.addCases_right j

/-- Leaf index reached by executing a communication tree on $(x, y) \in X \times Y$. -/
def CommTree.leafIndex : ∀ (P : CommTree X Y Λ), X → Y → Fin P.numLeaves
  | .leaf _, _, _ => ⟨0, by simp⟩
  | .alice d z o, x, y => if d x then Fin.natAdd z.numLeaves (o.leafIndex x y)
      else Fin.castAdd o.numLeaves (z.leafIndex x y)
  | .bob d z o, x, y => if d y then Fin.natAdd z.numLeaves (o.leafIndex x y)
      else Fin.castAdd o.numLeaves (z.leafIndex x y)

@[simp, grind =] lemma CommTree.leafIndex_leaf (l : Λ) (x : X) (y : Y) :
    (CommTree.leaf l : CommTree X Y Λ).leafIndex x y = ⟨0, by simp⟩ := rfl

@[simp, grind =] lemma CommTree.leafIndex_alice (d : X → Bool) (z o : CommTree X Y Λ) (x : X)
    (y : Y) : (CommTree.alice d z o).leafIndex x y = if d x then
      Fin.natAdd z.numLeaves (o.leafIndex x y) else Fin.castAdd o.numLeaves (z.leafIndex x y) := rfl

@[simp, grind =] lemma CommTree.leafIndex_bob (d : Y → Bool) (z o : CommTree X Y Λ) (x : X)
    (y : Y) : (CommTree.bob d z o).leafIndex x y = if d y then
      Fin.natAdd z.numLeaves (o.leafIndex x y) else Fin.castAdd o.numLeaves (z.leafIndex x y) := rfl

/-- Inputs $(x, y)$ belong to the leaf region indexed by `P.leafIndex x y`. -/
theorem CommTree.mem_leafRegions_leafIndex (P : CommTree X Y Λ) (x : X) (y : Y) :
    x ∈ (P.leafRegions (P.leafIndex x y)).1 ∧ y ∈ (P.leafRegions (P.leafIndex x y)).2.1 := by
  induction P with
  | leaf _ => simp only [leafIndex_leaf, leafRegions_leaf, Set.mem_univ, and_self]
  | alice d _ _ ihz iho => cases hx : d x <;> simp [hx, ihz, iho]
  | bob d _ _ ihz iho => cases hy : d y <;> simp [hy, ihz, iho]

private lemma disjoint_prod_bool_left {g : X → Bool} {A₁ A₂ : Set X} {B₁ B₂ : Set Y} :
    Disjoint (({x | g x = false} ∩ A₁) ×ˢ B₁) (({x | g x = true} ∩ A₂) ×ˢ B₂) :=
  Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨hx₁, _⟩ ⟨hx₂, _⟩ ↦ Bool.false_ne_true (hx₁.1.symm.trans hx₂.1)

private lemma disjoint_prod_bool_right {g : Y → Bool} {A₁ A₂ : Set X} {B₁ B₂ : Set Y} :
    Disjoint (A₁ ×ˢ ({y | g y = false} ∩ B₁)) (A₂ ×ˢ ({y | g y = true} ∩ B₂)) :=
  Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨_, hy₁⟩ ⟨_, hy₂⟩ ↦ Bool.false_ne_true (hy₁.1.symm.trans hy₂.1)

/-- Distinct leaves of a communication tree have pairwise disjoint rectangles. -/
theorem CommTree.pairwise_disjoint_leafRegions (P : CommTree X Y Λ) :
    Pairwise fun i j ↦ Disjoint ((P.leafRegions i).1 ×ˢ (P.leafRegions i).2.1)
      ((P.leafRegions j).1 ×ˢ (P.leafRegions j).2.1) := by
  induction P with
  | leaf _ => intro i j hne
              exact absurd (Fin.ext (by have hi := i.2; have hj := j.2; simp at hi hj; omega)) hne
  | alice _ _ _ ihz iho =>
    have hs {S₁ S₂ : Set X} {T : Set Y} :=
      Set.prod_mono (Set.inter_subset_right : S₁ ∩ S₂ ⊆ S₂) (Set.Subset.rfl : T ⊆ T)
    intro i j hne; rcases fin_add_cases i with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      rcases fin_add_cases j with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp only [leafRegions_alice_castAdd, leafRegions_alice_natAdd]
    exacts [(ihz fun h ↦ hne (congrArg _ h)).mono hs hs, disjoint_prod_bool_left,
      disjoint_prod_bool_left.symm, (iho fun h ↦ hne (congrArg _ h)).mono hs hs]
  | bob _ _ _ ihz iho =>
    have hs {S : Set X} {T₁ T₂ : Set Y} :=
      Set.prod_mono (Set.Subset.rfl : S ⊆ S) (Set.inter_subset_right : T₁ ∩ T₂ ⊆ T₂)
    intro i j hne; rcases fin_add_cases i with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      rcases fin_add_cases j with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp only [leafRegions_bob_castAdd, leafRegions_bob_natAdd]
    exacts [(ihz fun h ↦ hne (congrArg _ h)).mono hs hs, disjoint_prod_bool_right,
      disjoint_prod_bool_right.symm, (iho fun h ↦ hne (congrArg _ h)).mono hs hs]

/-- Every input pair $(x, y) \in X \times Y$ belongs to a unique leaf region of $P$. -/
theorem CommTree.existsUnique_leafRegions (P : CommTree X Y Λ) (x : X) (y : Y) :
    ∃! i, x ∈ (P.leafRegions i).1 ∧ y ∈ (P.leafRegions i).2.1 := by
  refine ⟨P.leafIndex x y, P.mem_leafRegions_leafIndex x y, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (P.pairwise_disjoint_leafRegions hne)
    (show (x, y) ∈ _ ×ˢ _ from ⟨hj.1, hj.2⟩)
    (show (x, y) ∈ _ ×ˢ _ from
      ⟨(P.mem_leafRegions_leafIndex x y).1, (P.mem_leafRegions_leafIndex x y).2⟩)

/-- On every leaf region $i$, `P.reachLabel` agrees constantly with `(P.leafRegions i).2.2`. -/
theorem CommTree.reachLabel_eq_of_mem_leafRegions (P : CommTree X Y Λ) {x : X} {y : Y}
    {i : Fin P.numLeaves} (hx : x ∈ (P.leafRegions i).1) (hy : y ∈ (P.leafRegions i).2.1) :
    P.reachLabel x y = (P.leafRegions i).2.2 := by
  induction P with
  | leaf _ => rfl
  | alice _ _ _ ihz iho =>
    rcases fin_add_cases i with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [leafRegions_alice_castAdd,
      leafRegions_alice_natAdd, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx hy ⊢ <;>
      [simp [hx.1, ihz hx.2 hy]; simp [hx.1, iho hx.2 hy]]
  | bob _ _ _ ihz iho =>
    rcases fin_add_cases i with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [leafRegions_bob_castAdd,
      leafRegions_bob_natAdd, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx hy ⊢ <;>
      [simp [hy.1, ihz hx hy.2]; simp [hy.1, iho hx hy.2]]

/-! ### Global and Local Computation Semantics and Complexity -/

/-- Global output of a communication tree $P : \mathrm{CommTree}\,X\,Y\,Z$ on $(x, y)$. -/
def CommTree.runGlobal (P : CommTree X Y Z) (x : X) (y : Y) : Z := P.reachLabel x y

lemma CommTree.runGlobal_def (P : CommTree X Y Z) (x : X) (y : Y) :
    P.runGlobal x y = P.reachLabel x y := rfl

@[simp, grind =] lemma CommTree.runGlobal_eq (P : CommTree X Y Z) (x : X) (y : Y) :
    P.runGlobal x y = P.reachLabel x y := rfl

@[grind =] lemma InteractiveProtocol.runGlobal_toCommTree {c : ℕ}
    (P : InteractiveProtocol X Y Z c) (x : X) (y : Y) :
    P.toCommTree.runGlobal x y = P.run x y := by simp [CommTree.runGlobal_eq]

/-- A communication tree $P$ computes $f : X \times Y \to \mathrm{Option}\,Z$ globally. -/
def CommTree.ComputesPartial (P : CommTree X Y Z) (f : X × Y → Option Z) : Prop :=
  ∀ x y z, f (x, y) = some z → P.runGlobal x y = z

lemma CommTree.computesPartial_def (P : CommTree X Y Z) (f : X × Y → Option Z) :
    P.ComputesPartial f = ∀ x y z, f (x, y) = some z → P.runGlobal x y = z := rfl

@[simp, grind =] lemma CommTree.computesPartial_iff {P : CommTree X Y Z} {f : X × Y → Option Z} :
    P.ComputesPartial f ↔ ∀ x y z, f (x, y) = some z → P.runGlobal x y = z := Iff.rfl

/-- A communication tree $P$ computes $f$ globally on $R \subseteq X \times Y$. -/
def CommTree.ComputesPartialOn (P : CommTree X Y Z) (f : X × Y → Option Z) (R : Set (X × Y)) :
    Prop := ∀ x y z, (x, y) ∈ R → f (x, y) = some z → P.runGlobal x y = z

lemma CommTree.computesPartialOn_def (P : CommTree X Y Z) (f : X × Y → Option Z)
    (R : Set (X × Y)) : P.ComputesPartialOn f R =
      ∀ x y z, (x, y) ∈ R → f (x, y) = some z → P.runGlobal x y = z := rfl

@[simp, grind =] lemma CommTree.computesPartialOn_iff {P : CommTree X Y Z} {f : X × Y → Option Z}
    {R : Set (X × Y)} : P.ComputesPartialOn f R ↔
      ∀ x y z, (x, y) ∈ R → f (x, y) = some z → P.runGlobal x y = z := Iff.rfl

lemma CommTree.ComputesPartialOn.mono {P : CommTree X Y Z} {f : X × Y → Option Z}
    {R₁ R₂ : Set (X × Y)} (hP : P.ComputesPartialOn f R₂) (hsub : R₁ ⊆ R₂) :
    P.ComputesPartialOn f R₁ := fun x y z hxy hz ↦ hP x y z (hsub hxy) hz

lemma CommTree.ComputesPartial.computesPartialOn {P : CommTree X Y Z} {f : X × Y → Option Z}
    (hP : P.ComputesPartial f) (R : Set (X × Y)) : P.ComputesPartialOn f R :=
  fun x y z _ hz ↦ hP x y z hz

/-- A communication tree $P$ computes a total function $f : X \times Y \to Z$. -/
def CommTree.Computes (P : CommTree X Y Z) (f : X × Y → Z) : Prop :=
  ∀ x y, P.runGlobal x y = f (x, y)

lemma CommTree.computes_def (P : CommTree X Y Z) (f : X × Y → Z) :
    P.Computes f = ∀ x y, P.runGlobal x y = f (x, y) := rfl

@[simp, grind =] lemma CommTree.computes_iff {P : CommTree X Y Z} {f : X × Y → Z} :
    P.Computes f ↔ ∀ x y, P.runGlobal x y = f (x, y) := Iff.rfl

lemma CommTree.computes_iff_computesPartial {P : CommTree X Y Z} {f : X × Y → Z} :
    P.Computes f ↔ P.ComputesPartial (some ∘ f) :=
  ⟨fun h x y _ hz ↦ (h x y).trans (Option.some.inj hz), fun h x y ↦ h x y (f (x, y)) rfl⟩

@[grind =] lemma InteractiveProtocol.computes_toCommTree_iff {c : ℕ}
    {P : InteractiveProtocol X Y Z c} {f : X × Y → Z} : P.toCommTree.Computes f ↔ P.Computes f := by
  simp [CommTree.computes_iff, InteractiveProtocol.computes_iff]

/-- Local output of a local communication tree: `some (p x)` when `p x = q y`, else `none`. -/
noncomputable def CommTree.runLocal (P : CommTree X Y ((X → Z) × (Y → Z))) (x : X) (y : Y) :
    Option Z := by
  classical
  exact if (P.reachLabel x y).1 x = (P.reachLabel x y).2 y then some ((P.reachLabel x y).1 x)
    else none

lemma CommTree.runLocal_def (P : CommTree X Y ((X → Z) × (Y → Z))) (x : X) (y : Y) :
    P.runLocal x y = @ite (Option Z) ((P.reachLabel x y).1 x = (P.reachLabel x y).2 y)
        (Classical.propDecidable _) (some ((P.reachLabel x y).1 x)) none := rfl

@[simp, grind =] lemma CommTree.runLocal_eq_some_iff (P : CommTree X Y ((X → Z) × (Y → Z)))
    (x : X) (y : Y) (z : Z) :
    P.runLocal x y = some z ↔ (P.reachLabel x y).1 x = z ∧ (P.reachLabel x y).2 y = z := by
  classical rw [CommTree.runLocal_def]; split_ifs with h
  · exact ⟨fun hz ↦ ⟨Option.some.inj hz, h.symm.trans (Option.some.inj hz)⟩,
      fun ⟨hx, _⟩ ↦ congrArg some hx⟩
  · exact ⟨fun hn ↦ by simp at hn, fun ⟨hx, hy⟩ ↦ absurd (hx.trans hy.symm) h⟩

@[simp, grind =] lemma CommTree.runLocal_eq_none_iff (P : CommTree X Y ((X → Z) × (Y → Z)))
    (x : X) (y : Y) : P.runLocal x y = none ↔ (P.reachLabel x y).1 x ≠ (P.reachLabel x y).2 y := by
  classical rw [CommTree.runLocal_def]; split_ifs with h <;> simp [h]

/-- A local communication tree $P$ computes $f : X \times Y \to \mathrm{Option}\,Z$ locally. -/
def CommTree.ComputesLocal (P : CommTree X Y ((X → Z) × (Y → Z))) (f : X × Y → Option Z) : Prop :=
  ∀ x y z, f (x, y) = some z → P.runLocal x y = some z

lemma CommTree.computesLocal_def (P : CommTree X Y ((X → Z) × (Y → Z))) (f : X × Y → Option Z) :
    P.ComputesLocal f = ∀ x y z, f (x, y) = some z → P.runLocal x y = some z := rfl

@[simp, grind =] lemma CommTree.computesLocal_iff {P : CommTree X Y ((X → Z) × (Y → Z))}
    {f : X × Y → Option Z} :
    P.ComputesLocal f ↔ ∀ x y z, f (x, y) = some z → P.runLocal x y = some z := Iff.rfl

/-- Lift a global communication tree to a local one with constant predictors at each leaf. -/
def CommTree.toLocal (P : CommTree X Y Z) : CommTree X Y ((X → Z) × (Y → Z)) :=
  P.mapLeaves (fun z ↦ (fun _ ↦ z, fun _ ↦ z))

lemma CommTree.toLocal_def (P : CommTree X Y Z) :
    P.toLocal = P.mapLeaves (fun z ↦ (fun _ ↦ z, fun _ ↦ z)) := rfl

@[simp, grind =] lemma CommTree.depth_toLocal (P : CommTree X Y Z) : P.toLocal.depth = P.depth :=
  P.depth_mapLeaves _

@[simp, grind =] lemma CommTree.numLeaves_toLocal (P : CommTree X Y Z) :
    P.toLocal.numLeaves = P.numLeaves := P.numLeaves_mapLeaves _

@[simp, grind =] lemma CommTree.reachLabel_toLocal (P : CommTree X Y Z) (x : X) (y : Y) :
    P.toLocal.reachLabel x y = (fun _ ↦ P.reachLabel x y, fun _ ↦ P.reachLabel x y) :=
  P.reachLabel_mapLeaves _ x y

@[simp, grind =] lemma CommTree.runLocal_toLocal (P : CommTree X Y Z) (x : X) (y : Y) :
    P.toLocal.runLocal x y = some (P.runGlobal x y) := by rw [CommTree.runLocal_eq_some_iff]; simp

lemma CommTree.ComputesPartial.computesLocal_toLocal {P : CommTree X Y Z} {f : X × Y → Option Z}
    (hP : P.ComputesPartial f) : P.toLocal.ComputesLocal f :=
  fun x y z hz ↦ by rw [CommTree.runLocal_toLocal, hP x y z hz]

/-- Predicate asserting that $f$ is computed globally by a communication tree of depth $\le d$. -/
def HasClassicalComplexity (f : X × Y → Option Z) (d : ℕ) : Prop :=
  ∃ P : CommTree X Y Z, P.depth ≤ d ∧ P.ComputesPartial f

lemma hasClassicalComplexity_def (f : X × Y → Option Z) (d : ℕ) :
    HasClassicalComplexity f d = ∃ P : CommTree X Y Z, P.depth ≤ d ∧ P.ComputesPartial f := rfl

@[simp, grind =] lemma hasClassicalComplexity_iff {f : X × Y → Option Z} {d : ℕ} :
    HasClassicalComplexity f d ↔ ∃ P : CommTree X Y Z, P.depth ≤ d ∧ P.ComputesPartial f := Iff.rfl

lemma HasClassicalComplexity.mono {f : X × Y → Option Z} {d₁ d₂ : ℕ}
    (h : HasClassicalComplexity f d₁) (hd : d₁ ≤ d₂) : HasClassicalComplexity f d₂ :=
  let ⟨P, hPd, hP⟩ := h; ⟨P, hPd.trans hd, hP⟩

lemma HasClassicalComplexity.comp {f : X × Y → Option Z} {d : ℕ}
    (h : HasClassicalComplexity f d) (ιX : X' → X) (ιY : Y' → Y) :
    HasClassicalComplexity (fun p ↦ f (ιX p.1, ιY p.2)) d :=
  let ⟨P, hPd, hP⟩ := h
  ⟨P.restrict ιX ιY, by simpa using hPd, fun x' y' z hz ↦ by
    simpa [CommTree.runGlobal_eq] using hP (ιX x') (ιY y') z hz⟩

theorem HasClassicalComplexity.of_interactiveProtocol {c : ℕ} {P : InteractiveProtocol X Y Z c}
    {f : X × Y → Z} (hP : P.Computes f) : HasClassicalComplexity (some ∘ f) c :=
  ⟨P.toCommTree, P.depth_toCommTree_le, CommTree.computes_iff_computesPartial.mp
    (InteractiveProtocol.computes_toCommTree_iff.mpr hP)⟩

/-- Predicate asserting that $f$ is computed locally by a local tree of depth $\le d$. -/
def HasLocalClassicalComplexity (f : X × Y → Option Z) (d : ℕ) : Prop :=
  ∃ P : CommTree X Y ((X → Z) × (Y → Z)), P.depth ≤ d ∧ P.ComputesLocal f

lemma hasLocalClassicalComplexity_def (f : X × Y → Option Z) (d : ℕ) :
    HasLocalClassicalComplexity f d =
      ∃ P : CommTree X Y ((X → Z) × (Y → Z)), P.depth ≤ d ∧ P.ComputesLocal f := rfl

@[simp, grind =] lemma hasLocalClassicalComplexity_iff {f : X × Y → Option Z} {d : ℕ} :
    HasLocalClassicalComplexity f d ↔
      ∃ P : CommTree X Y ((X → Z) × (Y → Z)), P.depth ≤ d ∧ P.ComputesLocal f := Iff.rfl

lemma HasLocalClassicalComplexity.mono {f : X × Y → Option Z} {d₁ d₂ : ℕ}
    (h : HasLocalClassicalComplexity f d₁) (hd : d₁ ≤ d₂) : HasLocalClassicalComplexity f d₂ :=
  let ⟨P, hPd, hP⟩ := h; ⟨P, hPd.trans hd, hP⟩

lemma HasLocalClassicalComplexity.comp {f : X × Y → Option Z} {d : ℕ}
    (h : HasLocalClassicalComplexity f d) (ιX : X' → X) (ιY : Y' → Y) :
    HasLocalClassicalComplexity (fun p ↦ f (ιX p.1, ιY p.2)) d :=
  let ⟨P, hPd, hP⟩ := h
  ⟨(P.restrict ιX ιY).mapLeaves (fun pq ↦ (pq.1 ∘ ιX, pq.2 ∘ ιY)), by simpa using hPd,
    fun x' y' z hz ↦ by
      rw [CommTree.runLocal_eq_some_iff]
      simpa [CommTree.runLocal_eq_some_iff] using hP (ιX x') (ιY y') z hz⟩

theorem HasClassicalComplexity.hasLocalClassicalComplexity {f : X × Y → Option Z} {d : ℕ}
    (h : HasClassicalComplexity f d) : HasLocalClassicalComplexity f d :=
  let ⟨P, hPd, hP⟩ := h; ⟨P.toLocal, by simpa using hPd, hP.computesLocal_toLocal⟩

/-- Deterministic global tree communication complexity of $f$ (defaults to `0` if unbounded). -/
noncomputable def classicalComplexity (f : X × Y → Option Z) : ℕ :=
  sInf {d | HasClassicalComplexity f d}

lemma classicalComplexity_def (f : X × Y → Option Z) :
    classicalComplexity f = sInf {d | HasClassicalComplexity f d} := rfl

lemma classicalComplexity_le_of_exists {f : X × Y → Option Z} {d : ℕ}
    (h : HasClassicalComplexity f d) : classicalComplexity f ≤ d := Nat.sInf_le h

lemma le_classicalComplexity_of_forall_not {f : X × Y → Option Z} {b d₀ : ℕ}
    (hEx : HasClassicalComplexity f d₀) (hLow : ∀ d < b, ¬ HasClassicalComplexity f d) :
    b ≤ classicalComplexity f :=
  le_csInf ⟨d₀, hEx⟩ fun d hd ↦ by by_contra hlt; exact hLow d (Nat.lt_of_not_ge hlt) hd

/-- Deterministic local tree communication complexity of $f$ (defaults to `0` if unbounded). -/
noncomputable def localClassicalComplexity (f : X × Y → Option Z) : ℕ :=
  sInf {d | HasLocalClassicalComplexity f d}

lemma localClassicalComplexity_def (f : X × Y → Option Z) :
    localClassicalComplexity f = sInf {d | HasLocalClassicalComplexity f d} := rfl

lemma localClassicalComplexity_le_of_exists {f : X × Y → Option Z} {d : ℕ}
    (h : HasLocalClassicalComplexity f d) : localClassicalComplexity f ≤ d := Nat.sInf_le h

lemma le_localClassicalComplexity_of_forall_not {f : X × Y → Option Z} {b d₀ : ℕ}
    (hEx : HasLocalClassicalComplexity f d₀) (hLow : ∀ d < b, ¬ HasLocalClassicalComplexity f d) :
    b ≤ localClassicalComplexity f :=
  le_csInf ⟨d₀, hEx⟩ fun d hd ↦ by by_contra hlt; exact hLow d (Nat.lt_of_not_ge hlt) hd

/-- Local complexity never exceeds global complexity whenever a finite-depth tree exists. -/
theorem localClassicalComplexity_le_classicalComplexity {f : X × Y → Option Z}
    (hEx : ∃ d, HasClassicalComplexity f d) :
    localClassicalComplexity f ≤ classicalComplexity f :=
  let ⟨d₀, hd₀⟩ := hEx
  le_csInf ⟨d₀, hd₀⟩ fun _ hd ↦ localClassicalComplexity_le_of_exists hd.hasLocalClassicalComplexity

/-! ### Partial Monochromaticity, Total-Function Collapse, and Lower Bounds -/

/-- $R \subseteq X \times Y$ is *partially monochromatic* for $f$ if $f$ agrees rowwise and
columnwise within $R$ on defined cells. -/
def IsPartialMono (f : X × Y → Option Z) (R : Set (X × Y)) : Prop :=
  (∀ ⦃x y₁ y₂ z₁ z₂⦄,
    (x, y₁) ∈ R → (x, y₂) ∈ R → f (x, y₁) = some z₁ → f (x, y₂) = some z₂ → z₁ = z₂) ∧
  (∀ ⦃x₁ x₂ y z₁ z₂⦄,
    (x₁, y) ∈ R → (x₂, y) ∈ R → f (x₁, y) = some z₁ → f (x₂, y) = some z₂ → z₁ = z₂)

lemma isPartialMono_def (f : X × Y → Option Z) (R : Set (X × Y)) : IsPartialMono f R =
    ((∀ ⦃x y₁ y₂ z₁ z₂⦄,
      (x, y₁) ∈ R → (x, y₂) ∈ R → f (x, y₁) = some z₁ → f (x, y₂) = some z₂ → z₁ = z₂) ∧
    (∀ ⦃x₁ x₂ y z₁ z₂⦄,
      (x₁, y) ∈ R → (x₂, y) ∈ R → f (x₁, y) = some z₁ → f (x₂, y) = some z₂ → z₁ = z₂)) := rfl

@[simp, grind =] lemma isPartialMono_iff {f : X × Y → Option Z} {R : Set (X × Y)} :
    IsPartialMono f R ↔
      (∀ ⦃x y₁ y₂ z₁ z₂⦄,
        (x, y₁) ∈ R → (x, y₂) ∈ R → f (x, y₁) = some z₁ → f (x, y₂) = some z₂ → z₁ = z₂) ∧
      (∀ ⦃x₁ x₂ y z₁ z₂⦄,
        (x₁, y) ∈ R → (x₂, y) ∈ R → f (x₁, y) = some z₁ → f (x₂, y) = some z₂ → z₁ = z₂) := Iff.rfl

lemma IsPartialMono.mono {f : X × Y → Option Z} {R₁ R₂ : Set (X × Y)}
    (h : IsPartialMono f R₂) (hsub : R₁ ⊆ R₂) : IsPartialMono f R₁ :=
  ⟨fun _ _ _ _ _ h₁ h₂ ↦ h.1 (hsub h₁) (hsub h₂), fun _ _ _ _ _ h₁ h₂ ↦ h.2 (hsub h₁) (hsub h₂)⟩

/-- On a combinatorial rectangle, `IsPartialMono (some ∘ f)` coincides with `IsMonochromatic f`. -/
theorem isPartialMono_some_iff_isMonochromatic {f : X × Y → Z} {R : Set (X × Y)}
    (hR : IsCombRectangle R) : IsPartialMono (some ∘ f) R ↔ IsMonochromatic f R := by
  rw [isPartialMono_iff, isMonochromatic_iff]
  refine ⟨fun ⟨hr, hc⟩ p₁ p₂ hp₁ hp₂ ↦ ?_, fun hm ↦ ?_⟩
  · have hcc := (isCombRectangle_iff_isCrossClosed.mp hR) hp₁ hp₂
    exact (hr hp₁ hcc rfl rfl).trans (hc hcc hp₂ rfl rfl)
  · constructor <;> intro _ _ _ _ _ h₁ h₂ hz₁ hz₂
    · exact (Option.some.inj hz₁).symm.trans ((hm h₁ h₂).trans (Option.some.inj hz₂))
    · exact (Option.some.inj hz₁).symm.trans ((hm h₁ h₂).trans (Option.some.inj hz₂))

/-- Any partial function computed locally in depth $d$ admits a partition of $X \times Y$ into
at most $2^d$ disjoint partially monochromatic combinatorial rectangles. -/
theorem exists_leafPartition_isPartialMono_of_hasLocalClassicalComplexity
    {f : X × Y → Option Z} {d : ℕ} (h : HasLocalClassicalComplexity f d) :
    ∃ k ≤ 2 ^ d, ∃ (A : Fin k → Set X) (B : Fin k → Set Y),
      (Pairwise fun i j ↦ Disjoint (A i ×ˢ B i) (A j ×ˢ B j)) ∧
      (∀ x y, ∃! i, (x, y) ∈ A i ×ˢ B i) ∧ ∀ i, IsPartialMono f (A i ×ˢ B i) := by
  rcases h with ⟨P, hPd, hP⟩
  refine ⟨P.numLeaves, P.numLeaves_le_two_pow.trans (Nat.pow_le_pow_right (by omega) hPd),
    fun i ↦ (P.leafRegions i).1, fun i ↦ (P.leafRegions i).2.1, P.pairwise_disjoint_leafRegions,
    (fun x y ↦ by simpa only [Set.mem_prod] using P.existsUnique_leafRegions x y), fun i ↦ ?_⟩
  refine ⟨fun x y₁ y₂ z₁ z₂ h₁ h₂ hf₁ hf₂ ↦ ?_, fun x₁ x₂ y z₁ z₂ h₁ h₂ hf₁ hf₂ ↦ ?_⟩
  · have h1 := ((P.runLocal_eq_some_iff x y₁ z₁).mp (hP x y₁ z₁ hf₁)).1
    have h2 := ((P.runLocal_eq_some_iff x y₂ z₂).mp (hP x y₂ z₂ hf₂)).1
    rw [P.reachLabel_eq_of_mem_leafRegions h₁.1 h₁.2] at h1
    rw [P.reachLabel_eq_of_mem_leafRegions h₂.1 h₂.2] at h2; exact h1.symm.trans h2
  · have h1 := ((P.runLocal_eq_some_iff x₁ y z₁).mp (hP x₁ y z₁ hf₁)).2
    have h2 := ((P.runLocal_eq_some_iff x₂ y z₂).mp (hP x₂ y z₂ hf₂)).2
    rw [P.reachLabel_eq_of_mem_leafRegions h₁.1 h₁.2] at h1
    rw [P.reachLabel_eq_of_mem_leafRegions h₂.1 h₂.2] at h2; exact h1.symm.trans h2

private noncomputable def relabelLocalToGlobal [Nonempty Z] :
    CommTree X Y ((X → Z) × (Y → Z)) → Set X → Set Y → CommTree X Y Z
  | .leaf (p, _), A, B => by
    classical exact if h : (A ×ˢ B).Nonempty then .leaf (p h.some.1)
      else .leaf (Classical.arbitrary Z)
  | .alice d z o, A, B => .alice d (relabelLocalToGlobal z ({x | d x = false} ∩ A) B)
      (relabelLocalToGlobal o ({x | d x = true} ∩ A) B)
  | .bob d z o, A, B => .bob d (relabelLocalToGlobal z A ({y | d y = false} ∩ B))
      (relabelLocalToGlobal o A ({y | d y = true} ∩ B))

private lemma depth_relabelLocalToGlobal [Nonempty Z]
    (P : CommTree X Y ((X → Z) × (Y → Z))) (A : Set X) (B : Set Y) :
    (relabelLocalToGlobal P A B).depth = P.depth := by
  induction P generalizing A B with
  | leaf pq => rcases pq with ⟨_, _⟩; dsimp only [relabelLocalToGlobal]; split_ifs <;> rfl
  | alice _ _ _ ihz iho => simp [relabelLocalToGlobal, ihz, iho]
  | bob _ _ _ ihz iho => simp [relabelLocalToGlobal, ihz, iho]

private lemma reachLabel_relabelLocalToGlobal [Nonempty Z] {f : X × Y → Z} :
    ∀ (P : CommTree X Y ((X → Z) × (Y → Z))) (A : Set X) (B : Set Y),
      (∀ x' y', (x', y') ∈ A ×ˢ B → P.runLocal x' y' = some (f (x', y'))) →
      ∀ x y, (x, y) ∈ A ×ˢ B → (relabelLocalToGlobal P A B).reachLabel x y = f (x, y)
  | .leaf (p, q), A, B, hP, x, y, hxy => by
    have hne : (A ×ˢ B).Nonempty := ⟨(x, y), hxy⟩
    have h1 := ((CommTree.leaf (p, q)).runLocal_eq_some_iff x y _).mp (hP x y hxy)
    have h2 := ((CommTree.leaf (p, q)).runLocal_eq_some_iff x hne.some.2 _).mp
      (hP x hne.some.2 ⟨hxy.1, hne.some_mem.2⟩)
    have h3 := ((CommTree.leaf (p, q)).runLocal_eq_some_iff hne.some.1 hne.some.2 _).mp
      (hP hne.some.1 hne.some.2 hne.some_mem)
    simp only [relabelLocalToGlobal, hne, ↓reduceDIte, CommTree.reachLabel_leaf]
    exact h3.1.trans (h3.2.symm.trans (h2.2.trans (h2.1.symm.trans h1.1)))
  | .alice d z o, A, B, hP, x, y, hxy => by
    cases hx : d x <;> simp only [relabelLocalToGlobal, CommTree.reachLabel_alice, hx,
      Bool.false_eq_true, ↓reduceIte]
    · exact reachLabel_relabelLocalToGlobal z _ B (fun x' y' hx' ↦ by
        simpa [CommTree.runLocal_eq_some_iff, show d x' = false from hx'.1.1]
          using hP x' y' ⟨hx'.1.2, hx'.2⟩) x y ⟨⟨hx, hxy.1⟩, hxy.2⟩
    · exact reachLabel_relabelLocalToGlobal o _ B (fun x' y' hx' ↦ by
        simpa [CommTree.runLocal_eq_some_iff, show d x' = true from hx'.1.1]
          using hP x' y' ⟨hx'.1.2, hx'.2⟩) x y ⟨⟨hx, hxy.1⟩, hxy.2⟩
  | .bob d z o, A, B, hP, x, y, hxy => by
    cases hy : d y <;> simp only [relabelLocalToGlobal, CommTree.reachLabel_bob, hy,
      Bool.false_eq_true, ↓reduceIte]
    · exact reachLabel_relabelLocalToGlobal z A _ (fun x' y' hy' ↦ by
        simpa [CommTree.runLocal_eq_some_iff, show d y' = false from hy'.2.1]
          using hP x' y' ⟨hy'.1, hy'.2.2⟩) x y ⟨hxy.1, ⟨hy, hxy.2⟩⟩
    · exact reachLabel_relabelLocalToGlobal o A _ (fun x' y' hy' ↦ by
        simpa [CommTree.runLocal_eq_some_iff, show d y' = true from hy'.2.1]
          using hP x' y' ⟨hy'.1, hy'.2.2⟩) x y ⟨hxy.1, ⟨hy, hxy.2⟩⟩

/-- **Local-to-Global Equivalence for Total Functions**: assuming `[Nonempty Z]`, a total
function $f : X \times Y \to Z$ has local tree complexity $\le d$ iff it has global classical
tree complexity $\le d$. -/
theorem hasLocalClassicalComplexity_iff_hasClassicalComplexity_total [Nonempty Z]
    {f : X × Y → Z} {d : ℕ} :
    HasLocalClassicalComplexity (some ∘ f) d ↔ HasClassicalComplexity (some ∘ f) d := by
  refine ⟨fun ⟨P, hPd, hP⟩ ↦ ⟨relabelLocalToGlobal P Set.univ Set.univ,
    by simpa [depth_relabelLocalToGlobal] using hPd, ?_⟩,
    HasClassicalComplexity.hasLocalClassicalComplexity⟩
  rw [← CommTree.computes_iff_computesPartial, CommTree.computes_iff]
  exact fun x y ↦ reachLabel_relabelLocalToGlobal P Set.univ Set.univ
    (fun x' y' _ ↦ hP x' y' (f (x', y')) rfl) x y ⟨trivial, trivial⟩

/-- For total functions $f : X \times Y \to Z$ with `[Nonempty Z]`, local and classical tree
complexities coincide. -/
theorem localClassicalComplexity_eq_classicalComplexity_total [Nonempty Z] {f : X × Y → Z} :
    localClassicalComplexity (some ∘ f) = classicalComplexity (some ∘ f) := by
  simp only [localClassicalComplexity_def, classicalComplexity_def,
    hasLocalClassicalComplexity_iff_hasClassicalComplexity_total]

/-- $F \subseteq X \times Y$ is a *cross-fooling set* for $f : X \times Y \to Z$ if no two
distinct points of $F$ lie in a common $f$-monochromatic rectangle. -/
def IsCrossFoolingSet (f : X × Y → Z) (F : Set (X × Y)) : Prop :=
  ∀ ⦃p₁ p₂ : X × Y⦄, p₁ ∈ F → p₂ ∈ F → p₁ ≠ p₂ →
    ¬ (f p₁ = f p₂ ∧ f (p₁.1, p₂.2) = f p₁ ∧ f (p₂.1, p₁.2) = f p₁)

lemma isCrossFoolingSet_def (f : X × Y → Z) (F : Set (X × Y)) : IsCrossFoolingSet f F =
    ∀ ⦃p₁ p₂ : X × Y⦄, p₁ ∈ F → p₂ ∈ F → p₁ ≠ p₂ →
      ¬ (f p₁ = f p₂ ∧ f (p₁.1, p₂.2) = f p₁ ∧ f (p₂.1, p₁.2) = f p₁) := rfl

@[simp, grind =] lemma isCrossFoolingSet_iff {f : X × Y → Z} {F : Set (X × Y)} :
    IsCrossFoolingSet f F ↔ ∀ ⦃p₁ p₂ : X × Y⦄, p₁ ∈ F → p₂ ∈ F → p₁ ≠ p₂ →
      ¬ (f p₁ = f p₂ ∧ f (p₁.1, p₂.2) = f p₁ ∧ f (p₂.1, p₁.2) = f p₁) := Iff.rfl

lemma IsCrossFoolingSet.mono {f : X × Y → Z} {F₁ F₂ : Set (X × Y)}
    (hF : IsCrossFoolingSet f F₂) (hsub : F₁ ⊆ F₂) : IsCrossFoolingSet f F₁ :=
  fun _ _ hp₁ hp₂ hne ↦ hF (hsub hp₁) (hsub hp₂) hne

/-- Every ordinary fooling set for $f$ is a cross-fooling set for $f$. -/
theorem IsFoolingSet.isCrossFoolingSet {f : X × Y → Z} {F : Set (X × Y)}
    (hF : IsFoolingSet f F) : IsCrossFoolingSet f F := by
  rw [isFoolingSet_iff] at hF; rcases hF with ⟨z₀, hz₀⟩; rw [isFoolingSetForVal_iff] at hz₀
  intro p₁ p₂ hp₁ hp₂ hne ⟨_, h12, h21⟩
  exact (hz₀.2 p₁ hp₁ p₂ hp₂ hne).elim (fun h ↦ h (h12.trans (hz₀.1 p₁ hp₁)))
    (fun h ↦ h (h21.trans (hz₀.1 p₁ hp₁)))

/-- $F$ is a cross-fooling set for $f$ iff every $f$-monochromatic rectangle meets $F$ in at most
one point. -/
theorem isCrossFoolingSet_iff_forall_rect {f : X × Y → Z} {F : Set (X × Y)} :
    IsCrossFoolingSet f F ↔
      ∀ R : Set (X × Y), IsCombRectangle R → IsMonochromatic f R → (R ∩ F).Subsingleton := by
  refine ⟨fun hF R hR hm p₁ hp₁ p₂ hp₂ ↦ ?_, fun hrect p₁ p₂ hp₁ hp₂ hne ⟨heq, h12, h21⟩ ↦ ?_⟩
  · by_contra hne; have hcc := isCombRectangle_iff_isCrossClosed.mp hR
    rw [isMonochromatic_iff] at hm
    exact hF hp₁.2 hp₂.2 hne
      ⟨hm hp₁.1 hp₂.1, hm (hcc hp₁.1 hp₂.1) hp₁.1, hm (hcc hp₂.1 hp₁.1) hp₁.1⟩
  · let R : Set (X × Y) := ({p₁.1, p₂.1} : Set X) ×ˢ ({p₁.2, p₂.2} : Set Y)
    have hm : IsMonochromatic f R := by
      rw [isMonochromatic_iff]; rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha₁, hb₁⟩ ⟨ha₂, hb₂⟩
      have hv : ∀ a b, (a = p₁.1 ∨ a = p₂.1) → (b = p₁.2 ∨ b = p₂.2) → f (a, b) = f p₁ := by
        rintro a b (rfl | rfl) (rfl | rfl); exacts [rfl, h12, h21, heq.symm]
      exact (hv a₁ b₁ ha₁ hb₁).trans (hv a₂ b₂ ha₂ hb₂).symm
    exact hne (hrect R (isCombRectangle_prod _ _) hm
      ⟨⟨Or.inl rfl, Or.inl rfl⟩, hp₁⟩ ⟨⟨Or.inr rfl, Or.inr rfl⟩, hp₂⟩)

/-- Cross-fooling sets are closed under finite Cartesian products on `(Fin n → X) × (Fin n → Y)`. -/
theorem isCrossFoolingSet_piProd {n : ℕ} {f : Fin n → X × Y → Z} {F : Fin n → Set (X × Y)}
    (hF : ∀ i, IsCrossFoolingSet (f i) (F i)) :
    IsCrossFoolingSet (fun p : (Fin n → X) × (Fin n → Y) ↦ fun i ↦ f i (p.1 i, p.2 i))
      {p : (Fin n → X) × (Fin n → Y) | ∀ i, (p.1 i, p.2 i) ∈ F i} := by
  intro p₁ p₂ hp₁ hp₂ hne ⟨heq, h12, h21⟩
  obtain ⟨i, hi⟩ : ∃ i, (p₁.1 i, p₁.2 i) ≠ (p₂.1 i, p₂.2 i) := by
    by_contra hall; push Not at hall
    exact hne (Prod.ext (funext fun i ↦ congrArg Prod.fst (hall i))
      (funext fun i ↦ congrArg Prod.snd (hall i)))
  exact hF i (hp₁ i) (hp₂ i) hi ⟨congrFun heq i, congrFun h12 i, congrFun h21 i⟩

/-- Direct-product closure of cross-fooling sets along $n$-tuples `(Fin n → X) × (Fin n → Y)`. -/
theorem IsCrossFoolingSet.piProd {f : X × Y → Z} {F : Set (X × Y)}
    (hF : IsCrossFoolingSet f F) (n : ℕ) :
    IsCrossFoolingSet (fun p : (Fin n → X) × (Fin n → Y) ↦ fun i ↦ f (p.1 i, p.2 i))
      {p : (Fin n → X) × (Fin n → Y) | ∀ i, (p.1 i, p.2 i) ∈ F} :=
  isCrossFoolingSet_piProd (fun _ ↦ hF)

/-- **Range Cardinality Lower Bound**: if `HasClassicalComplexity f d`, any finite set
$S \subseteq Z$ of attained values satisfies $|S| \le 2^d$. -/
theorem card_range_le_two_pow_of_hasClassicalComplexity {f : X × Y → Option Z} {d : ℕ}
    (h : HasClassicalComplexity f d) {S : Finset Z}
    (hS : ∀ z ∈ S, ∃ x y, f (x, y) = some z) : S.card ≤ 2 ^ d := by
  classical
  rcases h with ⟨P, hPd, hP⟩
  have hsub : S ⊆ Finset.univ.image (fun i : Fin P.numLeaves ↦ (P.leafRegions i).2.2) := by
    intro z hz; rcases hS z hz with ⟨x, y, hxy⟩; have hm := P.mem_leafRegions_leafIndex x y
    exact Finset.mem_image.mpr ⟨P.leafIndex x y, Finset.mem_univ _, by
      rw [← P.reachLabel_eq_of_mem_leafRegions hm.1 hm.2, ← P.runGlobal_eq, hP x y z hxy]⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_fin]; exact P.numLeaves_le_two_pow.trans (Nat.pow_le_pow_right (by omega) hPd)

/-- **Restricted Cross-Fooling Lower Bound**: a depth-$\le d$ tree computing `some ∘ f` on
$A \times B$ bounds every finite cross-fooling set $F \subseteq A \times B$ by $|F| \le 2^d$. -/
theorem card_crossFoolingSet_le_two_pow_of_computesPartialOn {P : CommTree X Y Z} {d : ℕ}
    {f : X × Y → Z} {A : Set X} {B : Set Y} {F : Finset (X × Y)}
    (hd : P.depth ≤ d) (hP : P.ComputesPartialOn (some ∘ f) (A ×ˢ B))
    (hFA : (F : Set (X × Y)) ⊆ A ×ˢ B) (hF : IsCrossFoolingSet f (F : Set (X × Y))) :
    F.card ≤ 2 ^ d := by
  classical
  have hinj : Set.InjOn (fun p : X × Y ↦ P.leafIndex p.1 p.2) (F : Set (X × Y)) := by
    intro p₁ hp₁ p₂ hp₂ heq; dsimp only at heq; set i := P.leafIndex p₁.1 p₁.2
    let R : Set (X × Y) := ((P.leafRegions i).1 ∩ A) ×ˢ ((P.leafRegions i).2.1 ∩ B)
    have hm : IsMonochromatic f R := by
      rw [isMonochromatic_iff]; rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h₁ h₂
      have hf x y (hx : x ∈ (P.leafRegions i).1 ∩ A) (hy : y ∈ (P.leafRegions i).2.1 ∩ B) :
          f (x, y) = (P.leafRegions i).2.2 := by
        rw [← hP x y (f (x, y)) ⟨hx.2, hy.2⟩ rfl, CommTree.runGlobal_eq,
          P.reachLabel_eq_of_mem_leafRegions hx.1 hy.1]
      exact (hf x₁ y₁ h₁.1 h₁.2).trans (hf x₂ y₂ h₂.1 h₂.2).symm
    have hm₁ := P.mem_leafRegions_leafIndex p₁.1 p₁.2
    have hm₂ := P.mem_leafRegions_leafIndex p₂.1 p₂.2; rw [← heq] at hm₂
    exact (isCrossFoolingSet_iff_forall_rect.mp hF R (isCombRectangle_prod _ _) hm)
      ⟨⟨⟨hm₁.1, (hFA hp₁).1⟩, ⟨hm₁.2, (hFA hp₁).2⟩⟩, hp₁⟩
      ⟨⟨⟨hm₂.1, (hFA hp₂).1⟩, ⟨hm₂.2, (hFA hp₂).2⟩⟩, hp₂⟩
  rw [← Finset.card_image_of_injOn hinj]; refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_fin]; exact P.numLeaves_le_two_pow.trans (Nat.pow_le_pow_right (by omega) hd)

/-- **Global Cross-Fooling Lower Bound**: if `HasClassicalComplexity (some ∘ f) d` holds, then
every finite cross-fooling set $F$ for $f$ satisfies $|F| \le 2^d$. -/
theorem card_crossFoolingSet_le_two_pow {f : X × Y → Z} {d : ℕ}
    (h : HasClassicalComplexity (some ∘ f) d) {F : Finset (X × Y)}
    (hF : IsCrossFoolingSet f (F : Set (X × Y))) : F.card ≤ 2 ^ d :=
  let ⟨_, hPd, hP⟩ := h
  card_crossFoolingSet_le_two_pow_of_computesPartialOn hPd
    (hP.computesPartialOn (Set.univ ×ˢ Set.univ)) (fun _ _ ↦ ⟨trivial, trivial⟩) hF

/-- **Root-Split Decomposition**: any depth-$\le d + 1$ tree computing $f : X \times Y \to Z$
induces either a disjoint horizontal split $A_0 \sqcup A_1 = X$ or a disjoint vertical split
$B_0 \sqcup B_1 = Y$ with depth-$\le d$ trees computing `some ∘ f` on each half. -/
theorem root_split_of_computes {P : CommTree X Y Z} {d : ℕ} {f : X × Y → Z}
    (hd : P.depth ≤ d + 1) (hP : P.Computes f) :
    (∃ (A₀ A₁ : Set X) (P₀ P₁ : CommTree X Y Z), A₀ ∪ A₁ = Set.univ ∧ Disjoint A₀ A₁ ∧
      P₀.depth ≤ d ∧ P₁.depth ≤ d ∧ P₀.ComputesPartialOn (some ∘ f) (A₀ ×ˢ Set.univ) ∧
      P₁.ComputesPartialOn (some ∘ f) (A₁ ×ˢ Set.univ)) ∨
    (∃ (B₀ B₁ : Set Y) (P₀ P₁ : CommTree X Y Z), B₀ ∪ B₁ = Set.univ ∧ Disjoint B₀ B₁ ∧
      P₀.depth ≤ d ∧ P₁.depth ≤ d ∧ P₀.ComputesPartialOn (some ∘ f) (Set.univ ×ˢ B₀) ∧
      P₁.ComputesPartialOn (some ∘ f) (Set.univ ×ˢ B₁)) := by
  cases P with
  | leaf l =>
    exact Or.inl ⟨Set.univ, ∅, .leaf l, .leaf l, Set.union_empty _, disjoint_bot_right,
      Nat.zero_le d, Nat.zero_le d,
      (CommTree.computes_iff_computesPartial.mp hP).computesPartialOn _, fun _ _ _ h ↦ h.1.elim⟩
  | alice g z o =>
    refine Or.inl ⟨{x | g x = false}, {x | g x = true}, z, o, by ext x; cases g x <;> simp,
      Set.disjoint_left.mpr fun x h0 h1 ↦ Bool.false_ne_true (h0.symm.trans h1),
      by simp only [CommTree.depth_alice] at hd; omega,
      by simp only [CommTree.depth_alice] at hd; omega,
      fun x y w h hw ↦ by
        simpa [CommTree.runGlobal_eq, show g x = false from h.1, Option.some.inj hw] using hP x y,
      fun x y w h hw ↦ by
        simpa [CommTree.runGlobal_eq, show g x = true from h.1, Option.some.inj hw] using hP x y⟩
  | bob g z o =>
    refine Or.inr ⟨{y | g y = false}, {y | g y = true}, z, o, by ext y; cases g y <;> simp,
      Set.disjoint_left.mpr fun y h0 h1 ↦ Bool.false_ne_true (h0.symm.trans h1),
      by simp only [CommTree.depth_bob] at hd; omega,
      by simp only [CommTree.depth_bob] at hd; omega,
      fun x y w h hw ↦ by
        simpa [CommTree.runGlobal_eq, show g y = false from h.2, Option.some.inj hw] using hP x y,
      fun x y w h hw ↦ by
        simpa [CommTree.runGlobal_eq, show g y = true from h.2, Option.some.inj hw] using hP x y⟩

/-- **Recursive Partition Cross-Fooling Lower Bound**: if every disjoint horizontal split of $X$
and every disjoint vertical split of $Y$ puts a cross-fooling set of size $> 2^d$ in one half,
then `¬ HasClassicalComplexity (some ∘ f) (d + 1)`. -/
theorem not_hasClassicalComplexity_succ_of_partition_fooling {f : X × Y → Z} {d : ℕ}
    (hH : ∀ A₀ A₁ : Set X, A₀ ∪ A₁ = Set.univ → Disjoint A₀ A₁ →
      (∃ F : Finset (X × Y), (F : Set (X × Y)) ⊆ A₀ ×ˢ Set.univ ∧
        IsCrossFoolingSet f (F : Set (X × Y)) ∧ 2 ^ d < F.card) ∨
      (∃ F : Finset (X × Y), (F : Set (X × Y)) ⊆ A₁ ×ˢ Set.univ ∧
        IsCrossFoolingSet f (F : Set (X × Y)) ∧ 2 ^ d < F.card))
    (hV : ∀ B₀ B₁ : Set Y, B₀ ∪ B₁ = Set.univ → Disjoint B₀ B₁ →
      (∃ F : Finset (X × Y), (F : Set (X × Y)) ⊆ Set.univ ×ˢ B₀ ∧
        IsCrossFoolingSet f (F : Set (X × Y)) ∧ 2 ^ d < F.card) ∨
      (∃ F : Finset (X × Y), (F : Set (X × Y)) ⊆ Set.univ ×ˢ B₁ ∧
        IsCrossFoolingSet f (F : Set (X × Y)) ∧ 2 ^ d < F.card)) :
    ¬ HasClassicalComplexity (some ∘ f) (d + 1) := by
  rintro ⟨P, hPd, hP⟩
  rcases root_split_of_computes hPd (CommTree.computes_iff_computesPartial.mpr hP) with
    ⟨A₀, A₁, P₀, P₁, hU, hdisj, hd₀, hd₁, hP₀, hP₁⟩ |
    ⟨B₀, B₁, P₀, P₁, hU, hdisj, hd₀, hd₁, hP₀, hP₁⟩
  · rcases hH A₀ A₁ hU hdisj with ⟨F, hFA, hF, hlt⟩ | ⟨F, hFA, hF, hlt⟩
    · exact absurd (card_crossFoolingSet_le_two_pow_of_computesPartialOn hd₀ hP₀ hFA hF) hlt.not_ge
    · exact absurd (card_crossFoolingSet_le_two_pow_of_computesPartialOn hd₁ hP₁ hFA hF) hlt.not_ge
  · rcases hV B₀ B₁ hU hdisj with ⟨F, hFB, hF, hlt⟩ | ⟨F, hFB, hF, hlt⟩
    · exact absurd (card_crossFoolingSet_le_two_pow_of_computesPartialOn hd₀ hP₀ hFB hF) hlt.not_ge
    · exact absurd (card_crossFoolingSet_le_two_pow_of_computesPartialOn hd₁ hP₁ hFB hF) hlt.not_ge

/-! ### Separation Witnesses and Benchmarks -/

/-- Every constant partial function has classical communication complexity $0$. -/
theorem hasClassicalComplexity_const (z : Z) : HasClassicalComplexity (fun _ : X × Y ↦ some z) 0 :=
  ⟨.leaf z, le_rfl, fun _ _ _ hw ↦ Option.some.inj hw⟩

@[simp] theorem classicalComplexity_const (z : Z) :
    classicalComplexity (fun _ : X × Y ↦ some z) = 0 :=
  Nat.eq_zero_of_le_zero (classicalComplexity_le_of_exists (hasClassicalComplexity_const z))

theorem hasLocalClassicalComplexity_const (z : Z) :
    HasLocalClassicalComplexity (fun _ : X × Y ↦ some z) 0 :=
  (hasClassicalComplexity_const z).hasLocalClassicalComplexity

@[simp] theorem localClassicalComplexity_const (z : Z) :
    localClassicalComplexity (fun _ : X × Y ↦ some z) = 0 :=
  Nat.eq_zero_of_le_zero
    (localClassicalComplexity_le_of_exists (hasLocalClassicalComplexity_const z))

/-- Any partial function attaining two distinct values has no depth-$0$ communication tree. -/
theorem not_hasClassicalComplexity_zero_of_ne {f : X × Y → Option Z} {p₁ p₂ : X × Y}
    {z₁ z₂ : Z} (h₁ : f p₁ = some z₁) (h₂ : f p₂ = some z₂) (hne : z₁ ≠ z₂) :
    ¬ HasClassicalComplexity f 0 := by
  classical
  intro hc
  have hle := card_range_le_two_pow_of_hasClassicalComplexity hc (S := {z₁, z₂}) fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact ⟨_, _, by assumption⟩
  rw [Finset.card_pair hne] at hle; omega

/-- Any partial function attaining two distinct values and admitting a finite-depth tree has
classical communication complexity at least $1$. -/
theorem one_le_classicalComplexity_of_ne {f : X × Y → Option Z} {p₁ p₂ : X × Y}
    {z₁ z₂ : Z} {d₀ : ℕ} (hEx : HasClassicalComplexity f d₀) (h₁ : f p₁ = some z₁)
    (h₂ : f p₂ = some z₂) (hne : z₁ ≠ z₂) : 1 ≤ classicalComplexity f :=
  le_classicalComplexity_of_forall_not hEx fun d hd ↦ by
    obtain rfl : d = 0 := by omega
    exact not_hasClassicalComplexity_zero_of_ne h₁ h₂ hne

/-- Non-vacuity and non-tautology witness on any `[Nontrivial]` carrier. -/
lemma exists_hasClassicalComplexity_and_not {α : Type*} [Nontrivial α] :
    (∃ f : α × α → Option α, HasClassicalComplexity f 0) ∧
      (∃ f : α × α → Option α, ¬ HasClassicalComplexity f 0) := by
  obtain ⟨u, v, hne⟩ := exists_pair_ne α
  exact ⟨⟨fun _ ↦ some u, hasClassicalComplexity_const u⟩, ⟨some ∘ Prod.fst,
    not_hasClassicalComplexity_zero_of_ne (p₁ := (u, u)) (p₂ := (v, u)) rfl rfl hne⟩⟩

private lemma eqFun_bool_pair_witness (p₁ p₂ : Bool × Bool) (hdiff : eqFun Bool p₁ ≠ eqFun Bool p₂)
    {R : Set (Bool × Bool)} (h₁ : p₁ ∈ R) (h₂ : p₂ ∈ R) :
    ∃ F : Finset (Bool × Bool), (F : Set (Bool × Bool)) ⊆ R ∧
      IsCrossFoolingSet (eqFun Bool) (F : Set (Bool × Bool)) ∧ 2 ^ 0 < F.card := by
  refine ⟨{p₁, p₂}, fun p hp ↦ ?_, fun q₁ q₂ hq₁ hq₂ hqne ⟨heq, _, _⟩ ↦ ?_, ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp; rcases hp with rfl | rfl <;> assumption
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hq₁ hq₂
    rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl
    exacts [hqne rfl, hdiff heq, hdiff heq.symm, hqne rfl]
  · rw [Finset.card_pair (fun heq ↦ hdiff (congrArg (eqFun Bool) heq))]; decide

/-- Single-bit equality `eqFun Bool` requires tree depth $2$. -/
theorem not_hasClassicalComplexity_one_eqFun_bool :
    ¬ HasClassicalComplexity (some ∘ eqFun Bool) 1 := by
  refine not_hasClassicalComplexity_succ_of_partition_fooling (d := 0) (fun A₀ A₁ hU _ ↦ ?_)
    (fun B₀ B₁ hU _ ↦ ?_)
  · rcases show false ∈ A₀ ∪ A₁ from hU.symm ▸ Set.mem_univ false with hf | hf
    · exact Or.inl (eqFun_bool_pair_witness (false, false) (false, true) (by decide)
        ⟨hf, trivial⟩ ⟨hf, trivial⟩)
    · exact Or.inr (eqFun_bool_pair_witness (false, false) (false, true) (by decide)
        ⟨hf, trivial⟩ ⟨hf, trivial⟩)
  · rcases show false ∈ B₀ ∪ B₁ from hU.symm ▸ Set.mem_univ false with hf | hf
    · exact Or.inl (eqFun_bool_pair_witness (false, false) (true, false) (by decide)
        ⟨trivial, hf⟩ ⟨trivial, hf⟩)
    · exact Or.inr (eqFun_bool_pair_witness (false, false) (true, false) (by decide)
        ⟨trivial, hf⟩ ⟨trivial, hf⟩)

/-- Partial diagonal function on $\alpha \times \alpha$: `some x` when $x = y$, else `none`. -/
def partialDiag (α : Type*) [DecidableEq α] (p : α × α) : Option α :=
  if p.1 = p.2 then some p.1 else none

lemma partialDiag_def (α : Type*) [DecidableEq α] (p : α × α) :
    partialDiag α p = if p.1 = p.2 then some p.1 else none := rfl

@[simp, grind =] lemma partialDiag_apply (α : Type*) [DecidableEq α] (x y : α) :
    partialDiag α (x, y) = if x = y then some x else none := rfl

/-- The partial diagonal has local classical complexity $0$ on every decidable domain. -/
theorem hasLocalClassicalComplexity_partialDiag (α : Type*) [DecidableEq α] :
    HasLocalClassicalComplexity (partialDiag α) 0 := by
  refine ⟨.leaf (id, id), le_rfl, fun x y z hz ↦ ?_⟩
  rw [partialDiag_apply] at hz; split_ifs at hz with hxy
  have hxz : x = z := Option.some.inj hz
  rw [CommTree.runLocal_eq_some_iff]; exact ⟨hxz, hxy.symm.trans hxz⟩

@[simp] theorem localClassicalComplexity_partialDiag (α : Type*) [DecidableEq α] :
    localClassicalComplexity (partialDiag α) = 0 :=
  Nat.eq_zero_of_le_zero
    (localClassicalComplexity_le_of_exists (hasLocalClassicalComplexity_partialDiag α))

private def sendVecProtocol (n : ℕ) :
    InteractiveProtocol (Fin n → Bool) (Fin n → Bool) (Fin n → Bool) n where
  aliceSpeaks _ _ := true; aliceBit t x _ := x t; bobBit _ _ _ := false; out τ := τ

private lemma partialTranscript_sendVecProtocol (n : ℕ) (x y : Fin n → Bool) :
    ∀ (m : ℕ) (hm : m ≤ n) (i : Fin m),
      (sendVecProtocol n).partialTranscript x y m hm i = x ⟨i.1, lt_of_lt_of_le i.2 hm⟩
  | 0, _, i => Fin.elim0 i
  | m + 1, hm, i => by
    by_cases hi : i.1 < m
    · rw [InteractiveProtocol.partialTranscript_succ_lt (sendVecProtocol n) x y m hm hi]
      exact partialTranscript_sendVecProtocol n x y m (Nat.le_of_succ_le hm) ⟨i.1, hi⟩
    · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.2 hi)
      subst him
      rw [InteractiveProtocol.partialTranscript_succ_self, InteractiveProtocol.stepBit_eq]; rfl

/-- The partial diagonal on $n$-bit strings has a depth-$n$ global communication tree. -/
theorem hasClassicalComplexity_partialDiag (n : ℕ) :
    HasClassicalComplexity (partialDiag (Fin n → Bool)) n := by
  refine ⟨(sendVecProtocol n).toCommTree, (sendVecProtocol n).depth_toCommTree_le, ?_⟩
  intro x y z hz; rw [partialDiag_apply] at hz; split_ifs at hz
  rw [InteractiveProtocol.runGlobal_toCommTree, InteractiveProtocol.run_eq,
    InteractiveProtocol.transcript_eq]
  exact (funext fun i ↦ partialTranscript_sendVecProtocol n x y n le_rfl i).trans
    (Option.some.inj hz)

/-- The partial diagonal on $n$-bit strings requires classical communication complexity at least
$n$, strictly separating classical from local complexity ($0 < n$) for $n \ge 1$. -/
theorem le_classicalComplexity_partialDiag (n : ℕ) :
    n ≤ classicalComplexity (partialDiag (Fin n → Bool)) := by
  refine le_classicalComplexity_of_forall_not (hasClassicalComplexity_partialDiag n) ?_
  intro d _ hc
  have hle := card_range_le_two_pow_of_hasClassicalComplexity hc
    (S := (Finset.univ : Finset (Fin n → Bool))) fun x _ ↦ ⟨x, x, by simp⟩
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  have hpow : d ≥ n := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle; omega

@[simp] theorem classicalComplexity_partialDiag (n : ℕ) :
    classicalComplexity (partialDiag (Fin n → Bool)) = n :=
  le_antisymm (classicalComplexity_le_of_exists (hasClassicalComplexity_partialDiag n))
    (le_classicalComplexity_partialDiag n)

end CommunicationComplexity
