module

public import PaperLib.Logic.ReverseMathematics.ArithmeticalFormula
public import PaperLib.Logic.ReverseMathematics.Basic

/-!
# Relativized Henkin Type Hierarchies: Combinators, Binary Trees, Lattice, and Set Codes

This module provides the base definitions for seven-sorted relativized Henkin type hierarchies
($\mathcal{L}_\omega$): pair encodings, bounded and unbounded minimization combinators, coded
binary trees, the `HenkinHierarchy` structure and its `CompleteLattice` instance, characteristic
and open/closed real-set codes, and the second-order $\omega$-model projection
`HenkinHierarchy.omegaModel`.

## Main declarations

- `encodeSeqNatPair`, `decodePairNat`, `decodePairSeq`, `bddMin`, `unbddMin`, `IsCodedBinaryTree`,
  `IsInfiniteCodedTree`, `IsBinaryBranch`, `allZeroTree`.
- `HenkinHierarchy`, `HenkinHierarchy.instCompleteLattice`, `HenkinHierarchy.RepresentsRealSet`,
  `HenkinHierarchy.HasOpenSetCode`, `HenkinHierarchy.HasClosedSetCode`,
  `HenkinHierarchy.RepresentsNatSet`, `HenkinHierarchy.omegaModel`,
  `HenkinHierarchy.omegaModel_eq_image_seqs`.
-/

@[expose] public section

section CombinatorsAndBinaryTrees

/-- $\{0, 1\}$-valued pair encoding $\mathrm{enc}(f, n) : \mathbb{N} \to \mathbb{N}$ placing
$\mathbf{1}_{j = n}$ on fiber $0$ and $\mathbf{1}_{j = f(k)}$ on fiber $k + 1$. -/
def encodeSeqNatPair (f : ℕ → ℕ) (n p : ℕ) : ℕ :=
  if p.unpair.1 = 0 then (if p.unpair.2 = n then 1 else 0)
  else (if p.unpair.2 = f (p.unpair.1 - 1) then 1 else 0)

/-- Definitional unfolding of `encodeSeqNatPair`. -/
theorem encodeSeqNatPair_def (f : ℕ → ℕ) (n p : ℕ) : encodeSeqNatPair f n p =
    if p.unpair.1 = 0 then (if p.unpair.2 = n then 1 else 0)
    else (if p.unpair.2 = f (p.unpair.1 - 1) then 1 else 0) := rfl

/-- Every value of `encodeSeqNatPair` is at most $1$. -/
theorem encodeSeqNatPair_le_one (f : ℕ → ℕ) (n p : ℕ) : encodeSeqNatPair f n p ≤ 1 := by
  rw [encodeSeqNatPair_def]; split_ifs <;> omega

/-- On fiber $0$, `encodeSeqNatPair f n` equals the indicator of $j = n$. -/
@[simp, grind =] theorem encodeSeqNatPair_pair_zero (f : ℕ → ℕ) (n j : ℕ) :
    encodeSeqNatPair f n (Nat.pair 0 j) = if j = n then 1 else 0 := by simp [encodeSeqNatPair_def]

/-- On fiber $k + 1$, `encodeSeqNatPair f n` equals the indicator of $j = f(k)$. -/
@[simp, grind =] theorem encodeSeqNatPair_pair_succ (f : ℕ → ℕ) (n k j : ℕ) :
    encodeSeqNatPair f n (Nat.pair (k + 1) j) = if j = f k then 1 else 0 := by
  simp [encodeSeqNatPair_def]

/-- Bounded minimization $\mu_{<b}(h)(n)$, returning the least $m < b(n)$ with
$h(\langle n, m \rangle) = 0$ or $b(n)$ if none exists. -/
def bddMin (b h : ℕ → ℕ) (n : ℕ) : ℕ :=
  if hex : ∃ m < b n, h (Nat.pair n m) = 0 then Nat.find hex else b n

/-- Definitional unfolding of `bddMin`. -/
theorem bddMin_def (b h : ℕ → ℕ) (n : ℕ) :
    bddMin b h n = if hex : ∃ m < b n, h (Nat.pair n m) = 0 then Nat.find hex else b n := rfl

/-- Bounded minimization never exceeds the bound $b(n)$. -/
theorem bddMin_le (b h : ℕ → ℕ) (n : ℕ) : bddMin b h n ≤ b n := by
  rw [bddMin_def]; split_ifs with hex; exacts [(Nat.find_spec hex).1.le, le_rfl]

/-- `bddMin b h n < b n` iff some $m < b(n)$ satisfies $h(\langle n, m \rangle) = 0$. -/
@[simp, grind =] theorem bddMin_lt_iff {b h : ℕ → ℕ} {n : ℕ} :
    bddMin b h n < b n ↔ ∃ m < b n, h (Nat.pair n m) = 0 := by
  rw [bddMin_def]; split_ifs with hex
  · exact ⟨fun _ ↦ hex, fun _ ↦ (Nat.find_spec hex).1⟩
  · exact ⟨fun hlt ↦ False.elim ((lt_irrefl _) hlt), fun h ↦ False.elim (hex h)⟩

/-- Specification of `bddMin b h n` when a witness below $b(n)$ exists. -/
theorem bddMin_spec {b h : ℕ → ℕ} {n : ℕ} (hex : ∃ m < b n, h (Nat.pair n m) = 0) :
    bddMin b h n < b n ∧ h (Nat.pair n (bddMin b h n)) = 0 ∧
      ∀ m < bddMin b h n, h (Nat.pair n m) ≠ 0 := by
  rw [bddMin_def, dite_eq_left hex]
  exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun m hm h0 ↦ Nat.find_min hex hm ⟨hm.trans (Nat.find_spec hex).1, h0⟩⟩

/-- When no $m < b(n)$ satisfies $h(\langle n, m \rangle) = 0$, `bddMin b h n` equals $b(n)$. -/
theorem bddMin_eq_of_forall_ne_zero {b h : ℕ → ℕ} {n : ℕ}
    (hall : ∀ m < b n, h (Nat.pair n m) ≠ 0) : bddMin b h n = b n := by
  rw [bddMin_def, dite_eq_right fun ⟨m, hm, h0⟩ ↦ hall m hm h0]

/-- Unbounded minimization $\mu(h)(n)$, returning the least $m \in \mathbb{N}$ with
$h(\langle n, m \rangle) = 0$ or $0$ if none exists. -/
noncomputable def unbddMin (h : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical exact if hex : ∃ m : ℕ, h (Nat.pair n m) = 0 then Nat.find hex else 0

/-- Definitional unfolding of `unbddMin`. -/
theorem unbddMin_def (h : ℕ → ℕ) (n : ℕ) :
    unbddMin h n = @dite ℕ (∃ m : ℕ, h (Nat.pair n m) = 0) (Classical.propDecidable _)
      (fun hex ↦ Nat.find hex) (fun _ ↦ 0) := rfl

/-- Specification of `unbddMin h n` when some $m$ satisfies $h(\langle n, m \rangle) = 0$. -/
theorem unbddMin_spec {h : ℕ → ℕ} {n : ℕ} (hex : ∃ m : ℕ, h (Nat.pair n m) = 0) :
    h (Nat.pair n (unbddMin h n)) = 0 := by
  rw [unbddMin_def, dite_eq_left hex]; exact Nat.find_spec hex

/-- Minimality of `unbddMin h n`: every $m$ with $h(\langle n, m \rangle) = 0$ bounds it above. -/
theorem unbddMin_le {h : ℕ → ℕ} {n m : ℕ} (hm : h (Nat.pair n m) = 0) : unbddMin h n ≤ m := by
  have hex : ∃ k : ℕ, h (Nat.pair n k) = 0 := ⟨m, hm⟩
  rw [unbddMin_def, dite_eq_left hex]; exact Nat.find_min' hex hm

/-- Every $m < \mathrm{unbddMin}\;h\;n$ satisfies $h(\langle n, m \rangle) \ne 0$. -/
theorem unbddMin_lt_imp_ne_zero {h : ℕ → ℕ} {n m : ℕ} (hlt : m < unbddMin h n) :
    h (Nat.pair n m) ≠ 0 := fun hm ↦ not_le_of_gt hlt (unbddMin_le hm)

/-- When no $m$ satisfies $h(\langle n, m \rangle) = 0$, `unbddMin h n` defaults to $0$. -/
theorem unbddMin_eq_zero_of_forall_ne_zero {h : ℕ → ℕ} {n : ℕ}
    (hall : ∀ m : ℕ, h (Nat.pair n m) ≠ 0) : unbddMin h n = 0 := by
  rw [unbddMin_def, dite_eq_right (not_exists.mpr hall)]

/-- Left-inverse number decoder recovering $n$ from $\alpha = \mathrm{enc}(f, n)$ on fiber $0$. -/
noncomputable def decodePairNat (α : ℕ → ℕ) : ℕ :=
  unbddMin (fun p ↦ 1 - α (Nat.pair 0 p.unpair.2)) 0

/-- Definitional unfolding of `decodePairNat`. -/
theorem decodePairNat_def (α : ℕ → ℕ) :
    decodePairNat α = unbddMin (fun p ↦ 1 - α (Nat.pair 0 p.unpair.2)) 0 := rfl

/-- Left-inverse sequence decoder recovering $f$ from $\alpha = \mathrm{enc}(f, n)$. -/
noncomputable def decodePairSeq (α : ℕ → ℕ) (k : ℕ) : ℕ :=
  unbddMin (fun p ↦ 1 - α (Nat.pair (p.unpair.1 + 1) p.unpair.2)) k

/-- Definitional unfolding of `decodePairSeq`. -/
theorem decodePairSeq_def (α : ℕ → ℕ) (k : ℕ) :
    decodePairSeq α k = unbddMin (fun p ↦ 1 - α (Nat.pair (p.unpair.1 + 1) p.unpair.2)) k := rfl

/-- `decodePairNat` recovers $n$ from `encodeSeqNatPair f n`. -/
@[simp, grind =] theorem decodePairNat_encodeSeqNatPair (f : ℕ → ℕ) (n : ℕ) :
    decodePairNat (encodeSeqNatPair f n) = n := by
  let g : ℕ → ℕ := fun p ↦ 1 - encodeSeqNatPair f n (Nat.pair 0 p.unpair.2)
  change unbddMin g 0 = n; by_contra hne
  have hspec : 1 - encodeSeqNatPair f n (Nat.pair 0 (Nat.pair 0 (unbddMin g 0)).unpair.2) = 0 :=
    unbddMin_spec (h := g) (n := 0) ⟨n, by simp [g]⟩
  rw [Nat.unpair_pair, encodeSeqNatPair_pair_zero, ite_eq_right hne] at hspec
  exact Nat.one_ne_zero hspec

/-- Pointwise recovery of $f(k)$ by `decodePairSeq` on `encodeSeqNatPair f n`. -/
@[simp, grind =] theorem decodePairSeq_encodeSeqNatPair_apply (f : ℕ → ℕ) (n k : ℕ) :
    decodePairSeq (encodeSeqNatPair f n) k = f k := by
  let g : ℕ → ℕ := fun p ↦ 1 - encodeSeqNatPair f n (Nat.pair (p.unpair.1 + 1) p.unpair.2)
  change unbddMin g k = f k; by_contra hne
  have hspec : 1 - encodeSeqNatPair f n
      (Nat.pair ((Nat.pair k (unbddMin g k)).unpair.1 + 1)
        (Nat.pair k (unbddMin g k)).unpair.2) = 0 :=
    unbddMin_spec (h := g) (n := k) ⟨f k, by simp [g]⟩
  rw [Nat.unpair_pair, encodeSeqNatPair_pair_succ, ite_eq_right hne] at hspec
  exact Nat.one_ne_zero hspec

/-- `decodePairSeq` recovers $f$ from `encodeSeqNatPair f n`. -/
@[simp, grind =] theorem decodePairSeq_encodeSeqNatPair (f : ℕ → ℕ) (n : ℕ) :
    decodePairSeq (encodeSeqNatPair f n) = f := funext (decodePairSeq_encodeSeqNatPair_apply f n)

/-- Injectivity equivalence for `encodeSeqNatPair`. -/
@[simp, grind =] theorem encodeSeqNatPair_inj {f₁ f₂ : ℕ → ℕ} {n₁ n₂ : ℕ} :
    encodeSeqNatPair f₁ n₁ = encodeSeqNatPair f₂ n₂ ↔ f₁ = f₂ ∧ n₁ = n₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  · rw [← decodePairSeq_encodeSeqNatPair f₁ n₁, ← decodePairSeq_encodeSeqNatPair f₂ n₂, h]
  · rw [← decodePairNat_encodeSeqNatPair f₁ n₁, ← decodePairNat_encodeSeqNatPair f₂ n₂, h]

/-- Uncurried `encodeSeqNatPair` is injective on $(\mathbb{N} \to \mathbb{N}) \times \mathbb{N}$. -/
theorem injective_uncurry_encodeSeqNatPair :
    Function.Injective (Function.uncurry encodeSeqNatPair) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (encodeSeqNatPair_inj.mp h).1 (encodeSeqNatPair_inj.mp h).2

/-- $T : \mathbb{N} \to \mathbb{N}$ codes a binary tree ($\le 1$ entries, prefix-closed). -/
def IsCodedBinaryTree (T : ℕ → ℕ) : Prop := ∀ σ : List ℕ, T (encodeSeq σ) = 1 →
    (∀ x ∈ σ, x ≤ 1) ∧ ∀ τ : List ℕ, τ <+: σ → T (encodeSeq τ) = 1

/-- Definitional unfolding of `IsCodedBinaryTree`. -/
theorem isCodedBinaryTree_def (T : ℕ → ℕ) : IsCodedBinaryTree T =
    (∀ σ : List ℕ, T (encodeSeq σ) = 1 →
      (∀ x ∈ σ, x ≤ 1) ∧ ∀ τ : List ℕ, τ <+: σ → T (encodeSeq τ) = 1) := rfl

/-- Equivalence characterization of `IsCodedBinaryTree`. -/
@[simp, grind =] theorem isCodedBinaryTree_iff {T : ℕ → ℕ} : IsCodedBinaryTree T ↔
    ∀ σ : List ℕ, T (encodeSeq σ) = 1 →
      (∀ x ∈ σ, x ≤ 1) ∧ ∀ τ : List ℕ, τ <+: σ → T (encodeSeq τ) = 1 := Iff.rfl

/-- $T : \mathbb{N} \to \mathbb{N}$ is an infinite coded tree (a node of every length $n$). -/
def IsInfiniteCodedTree (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∃ σ : List ℕ, σ.length = n ∧ T (encodeSeq σ) = 1

/-- Definitional unfolding of `IsInfiniteCodedTree`. -/
theorem isInfiniteCodedTree_def (T : ℕ → ℕ) :
    IsInfiniteCodedTree T = (∀ n : ℕ, ∃ σ : List ℕ, σ.length = n ∧ T (encodeSeq σ) = 1) := rfl

/-- Equivalence characterization of `IsInfiniteCodedTree`. -/
@[simp, grind =] theorem isInfiniteCodedTree_iff {T : ℕ → ℕ} :
    IsInfiniteCodedTree T ↔ ∀ n : ℕ, ∃ σ : List ℕ, σ.length = n ∧ T (encodeSeq σ) = 1 := Iff.rfl

/-- $f : \mathbb{N} \to \mathbb{N}$ is an infinite binary branch of $T$. -/
def IsBinaryBranch (T f : ℕ → ℕ) : Prop := (∀ n : ℕ, f n ≤ 1) ∧ ∀ n : ℕ, T (encodeNatPrefix f n) = 1

/-- Definitional unfolding of `IsBinaryBranch`. -/
theorem isBinaryBranch_def (T f : ℕ → ℕ) :
    IsBinaryBranch T f = ((∀ n : ℕ, f n ≤ 1) ∧ ∀ n : ℕ, T (encodeNatPrefix f n) = 1) := rfl

/-- Equivalence characterization of `IsBinaryBranch`. -/
@[simp, grind =] theorem isBinaryBranch_iff {T f : ℕ → ℕ} :
    IsBinaryBranch T f ↔ (∀ n : ℕ, f n ≤ 1) ∧ ∀ n : ℕ, T (encodeNatPrefix f n) = 1 := Iff.rfl

/-- The constant-$1$ sequence does not code a binary tree, since $[2]$ has entry $2 > 1$. -/
theorem not_isCodedBinaryTree_const_one : ¬ IsCodedBinaryTree (fun _ ↦ 1) := by
  intro h; have h2 := (h [2] rfl).1 2 List.mem_cons_self; omega

/-- The constant-$0$ sequence vacuously codes the empty binary tree. -/
theorem isCodedBinaryTree_const_zero : IsCodedBinaryTree (fun _ ↦ 0) := by rintro _ ⟨⟩

/-- The constant-$0$ sequence is not an infinite coded tree. -/
theorem not_isInfiniteCodedTree_const_zero : ¬ IsInfiniteCodedTree (fun _ ↦ 0) := by
  intro h; obtain ⟨_, _, ⟨⟩⟩ := h 0

/-- Canonical all-zeros binary tree $T_0 : \mathbb{N} \to \mathbb{N}$. -/
def allZeroTree (s : ℕ) : ℕ := if ∀ x ∈ decodeSeq s, x = 0 then 1 else 0

/-- Definitional unfolding of `allZeroTree`. -/
theorem allZeroTree_def (s : ℕ) : allZeroTree s = if ∀ x ∈ decodeSeq s, x = 0 then 1 else 0 := rfl

/-- The empty sequence code $0$ belongs to `allZeroTree`. -/
@[simp, grind =] theorem allZeroTree_zero : allZeroTree 0 = 1 := by simp [allZeroTree_def]

/-- `allZeroTree (encodeSeq σ) = 1` iff every entry of $\sigma$ is $0$. -/
@[simp, grind =] theorem allZeroTree_encodeSeq_eq_one_iff {σ : List ℕ} :
    allZeroTree (encodeSeq σ) = 1 ↔ ∀ x ∈ σ, x = 0 := by
  by_cases h : ∀ x ∈ σ, x = 0 <;> simp [allZeroTree_def, h]

/-- `allZeroTree` codes a binary tree. -/
theorem isCodedBinaryTree_allZeroTree : IsCodedBinaryTree allZeroTree := by
  intro σ hσ; rw [allZeroTree_encodeSeq_eq_one_iff] at hσ
  exact ⟨fun x hx ↦ by rw [hσ x hx]; omega, fun τ ⟨w, hw⟩ ↦ allZeroTree_encodeSeq_eq_one_iff.mpr
    fun x hx ↦ hσ x (hw ▸ List.mem_append_left w hx)⟩

/-- `allZeroTree` is an infinite coded tree, witnessed by `List.replicate n 0`. -/
theorem isInfiniteCodedTree_allZeroTree : IsInfiniteCodedTree allZeroTree :=
  fun n ↦ ⟨List.replicate n 0, List.length_replicate,
    allZeroTree_encodeSeq_eq_one_iff.mpr fun _ hx ↦ List.eq_of_mem_replicate hx⟩

/-- The constant-$0$ sequence is an infinite binary branch of `allZeroTree`. -/
theorem isBinaryBranch_allZeroTree_const_zero : IsBinaryBranch allZeroTree (fun _ ↦ 0) := by
  refine ⟨fun _ ↦ Nat.zero_le 1, fun n ↦ ?_⟩
  rw [← encodeSeq_ofFn_eq_encodeNatPrefix, allZeroTree_encodeSeq_eq_one_iff]; simp

/-- `allZeroTree` is not an infinite binary branch of itself since `allZeroTree 0 = 1`. -/
theorem not_isBinaryBranch_allZeroTree_self : ¬ IsBinaryBranch allZeroTree allZeroTree := by
  rintro ⟨_, hbr⟩; have h1 := hbr 1
  rw [← encodeSeq_ofFn_eq_encodeNatPrefix, allZeroTree_encodeSeq_eq_one_iff] at h1
  have h0 : allZeroTree 0 = 0 := h1 (allZeroTree 0) (by simp)
  rw [allZeroTree_zero] at h0; exact Nat.one_ne_zero h0

end CombinatorsAndBinaryTrees

section HierarchyLatticeAndSetCodes

/-- Seven-sorted relativized Henkin type hierarchy $\mathcal{M}$ in $\mathcal{L}_\omega$. -/
@[ext]
structure HenkinHierarchy where
  /-- Number-sequence carrier $\mathcal{S} \subseteq \mathbb{N}^{\mathbb{N}}$. -/
  seqs : Set (ℕ → ℕ)
  /-- Real-number carrier $\mathcal{R} \subseteq \mathbb{R}$. -/
  reals : Set ℝ
  /-- Real-sequence carrier $\mathcal{R}^{\mathbb{N}} \subseteq \mathbb{R}^{\mathbb{N}}$. -/
  realSeqs : Set (ℕ → ℝ)
  /-- Real-function carrier $\mathcal{F} \subseteq \mathbb{R}^{\mathbb{R}}$. -/
  realFuns : Set (ℝ → ℝ)
  /-- Type-2 functional carrier $\mathcal{B}_1 \subseteq \mathbb{N}^{\mathbb{N}} \to \mathbb{N}$. -/
  baireFuns1 : Set ((ℕ → ℕ) → ℕ)
  /-- Parameterized type-2 functional carrier $\mathcal{B}_2$. -/
  baireFuns2 : Set ((ℕ → ℕ) → ℕ → ℕ)
  /-- Type-3 functional carrier $\mathcal{T}_3$. -/
  type3Funs : Set (((ℕ → ℕ) → ℕ) → ℕ)

namespace HenkinHierarchy

/-- Simultaneous carrier-inclusion ordering on `HenkinHierarchy`. -/
instance instLE : LE HenkinHierarchy where
  le M₁ M₂ := M₁.seqs ⊆ M₂.seqs ∧ M₁.reals ⊆ M₂.reals ∧ M₁.realSeqs ⊆ M₂.realSeqs ∧
    M₁.realFuns ⊆ M₂.realFuns ∧ M₁.baireFuns1 ⊆ M₂.baireFuns1 ∧
    M₁.baireFuns2 ⊆ M₂.baireFuns2 ∧ M₁.type3Funs ⊆ M₂.type3Funs

/-- Order characterization on `HenkinHierarchy` by componentwise carrier inclusion. -/
theorem le_iff {M₁ M₂ : HenkinHierarchy} : M₁ ≤ M₂ ↔
    M₁.seqs ⊆ M₂.seqs ∧ M₁.reals ⊆ M₂.reals ∧ M₁.realSeqs ⊆ M₂.realSeqs ∧
      M₁.realFuns ⊆ M₂.realFuns ∧ M₁.baireFuns1 ⊆ M₂.baireFuns1 ∧
      M₁.baireFuns2 ⊆ M₂.baireFuns2 ∧ M₁.type3Funs ⊆ M₂.type3Funs := Iff.rfl

/-- Full classical Henkin hierarchy $\mathcal{V}_\omega$ (`⊤`). -/
instance instTop : Top HenkinHierarchy := ⟨⟨.univ, .univ, .univ, .univ, .univ, .univ, .univ⟩⟩

/-- Empty Henkin hierarchy $\mathcal{M}_\emptyset$ (`⊥`). -/
instance instBot : Bot HenkinHierarchy := ⟨⟨∅, ∅, ∅, ∅, ∅, ∅, ∅⟩⟩

/-- Componentwise binary union on `HenkinHierarchy`. -/
instance instMax : Max HenkinHierarchy where
  max M₁ M₂ := ⟨M₁.seqs ∪ M₂.seqs, M₁.reals ∪ M₂.reals, M₁.realSeqs ∪ M₂.realSeqs,
    M₁.realFuns ∪ M₂.realFuns, M₁.baireFuns1 ∪ M₂.baireFuns1,
    M₁.baireFuns2 ∪ M₂.baireFuns2, M₁.type3Funs ∪ M₂.type3Funs⟩

/-- Componentwise binary intersection on `HenkinHierarchy`. -/
instance instMin : Min HenkinHierarchy where
  min M₁ M₂ := ⟨M₁.seqs ∩ M₂.seqs, M₁.reals ∩ M₂.reals, M₁.realSeqs ∩ M₂.realSeqs,
    M₁.realFuns ∩ M₂.realFuns, M₁.baireFuns1 ∩ M₂.baireFuns1,
    M₁.baireFuns2 ∩ M₂.baireFuns2, M₁.type3Funs ∩ M₂.type3Funs⟩

/-- Componentwise arbitrary union on `HenkinHierarchy`. -/
instance instSupSet : SupSet HenkinHierarchy where
  sSup S := ⟨⋃ M ∈ S, M.seqs, ⋃ M ∈ S, M.reals, ⋃ M ∈ S, M.realSeqs,
    ⋃ M ∈ S, M.realFuns, ⋃ M ∈ S, M.baireFuns1, ⋃ M ∈ S, M.baireFuns2, ⋃ M ∈ S, M.type3Funs⟩

/-- Componentwise arbitrary intersection on `HenkinHierarchy`. -/
instance instInfSet : InfSet HenkinHierarchy where
  sInf S := ⟨⋂ M ∈ S, M.seqs, ⋂ M ∈ S, M.reals, ⋂ M ∈ S, M.realSeqs,
    ⋂ M ∈ S, M.realFuns, ⋂ M ∈ S, M.baireFuns1, ⋂ M ∈ S, M.baireFuns2, ⋂ M ∈ S, M.type3Funs⟩

/-- Sequence carrier of `⊤`. -/
@[simp] theorem top_seqs : (⊤ : HenkinHierarchy).seqs = Set.univ := rfl

/-- Real carrier of `⊤`. -/
@[simp] theorem top_reals : (⊤ : HenkinHierarchy).reals = Set.univ := rfl

/-- Real-sequence carrier of `⊤`. -/
@[simp] theorem top_realSeqs : (⊤ : HenkinHierarchy).realSeqs = Set.univ := rfl

/-- Real-function carrier of `⊤`. -/
@[simp] theorem top_realFuns : (⊤ : HenkinHierarchy).realFuns = Set.univ := rfl

/-- Type-2 functional carrier of `⊤`. -/
@[simp] theorem top_baireFuns1 : (⊤ : HenkinHierarchy).baireFuns1 = Set.univ := rfl

/-- Parameterized type-2 functional carrier of `⊤`. -/
@[simp] theorem top_baireFuns2 : (⊤ : HenkinHierarchy).baireFuns2 = Set.univ := rfl

/-- Type-3 functional carrier of `⊤`. -/
@[simp] theorem top_type3Funs : (⊤ : HenkinHierarchy).type3Funs = Set.univ := rfl

/-- Sequence carrier of `⊥`. -/
@[simp] theorem bot_seqs : (⊥ : HenkinHierarchy).seqs = ∅ := rfl

/-- Real carrier of `⊥`. -/
@[simp] theorem bot_reals : (⊥ : HenkinHierarchy).reals = ∅ := rfl

/-- Real-sequence carrier of `⊥`. -/
@[simp] theorem bot_realSeqs : (⊥ : HenkinHierarchy).realSeqs = ∅ := rfl

/-- Real-function carrier of `⊥`. -/
@[simp] theorem bot_realFuns : (⊥ : HenkinHierarchy).realFuns = ∅ := rfl

/-- Type-2 functional carrier of `⊥`. -/
@[simp] theorem bot_baireFuns1 : (⊥ : HenkinHierarchy).baireFuns1 = ∅ := rfl

/-- Parameterized type-2 functional carrier of `⊥`. -/
@[simp] theorem bot_baireFuns2 : (⊥ : HenkinHierarchy).baireFuns2 = ∅ := rfl

/-- Type-3 functional carrier of `⊥`. -/
@[simp] theorem bot_type3Funs : (⊥ : HenkinHierarchy).type3Funs = ∅ := rfl

/-- Partial order on `HenkinHierarchy` by simultaneous carrier inclusion. -/
instance instPartialOrder : PartialOrder HenkinHierarchy where
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
    h₁.2.2.2.1.trans h₂.2.2.2.1, h₁.2.2.2.2.1.trans h₂.2.2.2.2.1,
    h₁.2.2.2.2.2.1.trans h₂.2.2.2.2.2.1, h₁.2.2.2.2.2.2.trans h₂.2.2.2.2.2.2⟩
  le_antisymm _ _ h₁ h₂ := HenkinHierarchy.ext (h₁.1.antisymm h₂.1) (h₁.2.1.antisymm h₂.2.1)
    (h₁.2.2.1.antisymm h₂.2.2.1) (h₁.2.2.2.1.antisymm h₂.2.2.2.1)
    (h₁.2.2.2.2.1.antisymm h₂.2.2.2.2.1) (h₁.2.2.2.2.2.1.antisymm h₂.2.2.2.2.2.1)
    (h₁.2.2.2.2.2.2.antisymm h₂.2.2.2.2.2.2)

/-- Complete lattice structure on `HenkinHierarchy` ordered by simultaneous carrier inclusion. -/
instance instCompleteLattice : CompleteLattice HenkinHierarchy := Function.Injective.completeLattice
    (fun M ↦ (M.seqs, M.reals, M.realSeqs, M.realFuns, M.baireFuns1, M.baireFuns2, M.type3Funs))
    (fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h ↦ by cases h; rfl)
    (fun {_ _} ↦ by simp [le_iff])
    (fun {_ _} ↦ by simp [lt_iff_le_not_ge, le_iff, and_assoc])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ by ext <;> simp [sSup, Prod.fst_iSup, Prod.snd_iSup])
    (fun _ ↦ by ext <;> simp [sInf, Prod.fst_iInf, Prod.snd_iInf]) rfl rfl

/-- Sequence carrier of binary join `M₁ ⊔ M₂`. -/
@[simp] theorem sup_seqs (M₁ M₂ : HenkinHierarchy) : (M₁ ⊔ M₂).seqs = M₁.seqs ∪ M₂.seqs := rfl

/-- Real carrier of binary join `M₁ ⊔ M₂`. -/
@[simp] theorem sup_reals (M₁ M₂ : HenkinHierarchy) : (M₁ ⊔ M₂).reals = M₁.reals ∪ M₂.reals := rfl

/-- Real-sequence carrier of binary join `M₁ ⊔ M₂`. -/
@[simp] theorem sup_realSeqs (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊔ M₂).realSeqs = M₁.realSeqs ∪ M₂.realSeqs := rfl

/-- Real-function carrier of binary join `M₁ ⊔ M₂`. -/
@[simp] theorem sup_realFuns (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊔ M₂).realFuns = M₁.realFuns ∪ M₂.realFuns := rfl

/-- Type-2 functional carrier of binary join `M₁ ⊔ M₂`. -/
@[simp] theorem sup_baireFuns1 (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊔ M₂).baireFuns1 = M₁.baireFuns1 ∪ M₂.baireFuns1 := rfl

/-- Parameterized type-2 functional carrier of binary join `M₁ ⊔ M₂`. -/
@[simp] theorem sup_baireFuns2 (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊔ M₂).baireFuns2 = M₁.baireFuns2 ∪ M₂.baireFuns2 := rfl

/-- Type-3 functional carrier of binary join `M₁ ⊔ M₂`. -/
@[simp] theorem sup_type3Funs (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊔ M₂).type3Funs = M₁.type3Funs ∪ M₂.type3Funs := rfl

/-- Sequence carrier of binary meet `M₁ ⊓ M₂`. -/
@[simp] theorem inf_seqs (M₁ M₂ : HenkinHierarchy) : (M₁ ⊓ M₂).seqs = M₁.seqs ∩ M₂.seqs := rfl

/-- Real carrier of binary meet `M₁ ⊓ M₂`. -/
@[simp] theorem inf_reals (M₁ M₂ : HenkinHierarchy) : (M₁ ⊓ M₂).reals = M₁.reals ∩ M₂.reals := rfl

/-- Real-sequence carrier of binary meet `M₁ ⊓ M₂`. -/
@[simp] theorem inf_realSeqs (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊓ M₂).realSeqs = M₁.realSeqs ∩ M₂.realSeqs := rfl

/-- Real-function carrier of binary meet `M₁ ⊓ M₂`. -/
@[simp] theorem inf_realFuns (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊓ M₂).realFuns = M₁.realFuns ∩ M₂.realFuns := rfl

/-- Type-2 functional carrier of binary meet `M₁ ⊓ M₂`. -/
@[simp] theorem inf_baireFuns1 (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊓ M₂).baireFuns1 = M₁.baireFuns1 ∩ M₂.baireFuns1 := rfl

/-- Parameterized type-2 functional carrier of binary meet `M₁ ⊓ M₂`. -/
@[simp] theorem inf_baireFuns2 (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊓ M₂).baireFuns2 = M₁.baireFuns2 ∩ M₂.baireFuns2 := rfl

/-- Type-3 functional carrier of binary meet `M₁ ⊓ M₂`. -/
@[simp] theorem inf_type3Funs (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊓ M₂).type3Funs = M₁.type3Funs ∩ M₂.type3Funs := rfl

/-- Sequence carrier of supremum `sSup S`. -/
@[simp] theorem sSup_seqs (S : Set HenkinHierarchy) : (sSup S).seqs = ⋃ M ∈ S, M.seqs := rfl

/-- Real carrier of supremum `sSup S`. -/
@[simp] theorem sSup_reals (S : Set HenkinHierarchy) : (sSup S).reals = ⋃ M ∈ S, M.reals := rfl

/-- Real-sequence carrier of supremum `sSup S`. -/
@[simp] theorem sSup_realSeqs (S : Set HenkinHierarchy) :
    (sSup S).realSeqs = ⋃ M ∈ S, M.realSeqs := rfl

/-- Real-function carrier of supremum `sSup S`. -/
@[simp] theorem sSup_realFuns (S : Set HenkinHierarchy) :
    (sSup S).realFuns = ⋃ M ∈ S, M.realFuns := rfl

/-- Type-2 functional carrier of supremum `sSup S`. -/
@[simp] theorem sSup_baireFuns1 (S : Set HenkinHierarchy) :
    (sSup S).baireFuns1 = ⋃ M ∈ S, M.baireFuns1 := rfl

/-- Parameterized type-2 functional carrier of supremum `sSup S`. -/
@[simp] theorem sSup_baireFuns2 (S : Set HenkinHierarchy) :
    (sSup S).baireFuns2 = ⋃ M ∈ S, M.baireFuns2 := rfl

/-- Type-3 functional carrier of supremum `sSup S`. -/
@[simp] theorem sSup_type3Funs (S : Set HenkinHierarchy) :
    (sSup S).type3Funs = ⋃ M ∈ S, M.type3Funs := rfl

/-- Sequence carrier of infimum `sInf S`. -/
@[simp] theorem sInf_seqs (S : Set HenkinHierarchy) : (sInf S).seqs = ⋂ M ∈ S, M.seqs := rfl

/-- Real carrier of infimum `sInf S`. -/
@[simp] theorem sInf_reals (S : Set HenkinHierarchy) : (sInf S).reals = ⋂ M ∈ S, M.reals := rfl

/-- Real-sequence carrier of infimum `sInf S`. -/
@[simp] theorem sInf_realSeqs (S : Set HenkinHierarchy) :
    (sInf S).realSeqs = ⋂ M ∈ S, M.realSeqs := rfl

/-- Real-function carrier of infimum `sInf S`. -/
@[simp] theorem sInf_realFuns (S : Set HenkinHierarchy) :
    (sInf S).realFuns = ⋂ M ∈ S, M.realFuns := rfl

/-- Type-2 functional carrier of infimum `sInf S`. -/
@[simp] theorem sInf_baireFuns1 (S : Set HenkinHierarchy) :
    (sInf S).baireFuns1 = ⋂ M ∈ S, M.baireFuns1 := rfl

/-- Parameterized type-2 functional carrier of infimum `sInf S`. -/
@[simp] theorem sInf_baireFuns2 (S : Set HenkinHierarchy) :
    (sInf S).baireFuns2 = ⋂ M ∈ S, M.baireFuns2 := rfl

/-- Type-3 functional carrier of infimum `sInf S`. -/
@[simp] theorem sInf_type3Funs (S : Set HenkinHierarchy) :
    (sInf S).type3Funs = ⋂ M ∈ S, M.type3Funs := rfl

/-- Default element `⊤` of `HenkinHierarchy`. -/
instance instInhabited : Inhabited HenkinHierarchy := ⟨⊤⟩

/-- `HenkinHierarchy` is nontrivial (`⊥ ≠ ⊤`), witnessed by $0 \in \mathcal{R}_\top$. -/
instance instNontrivial : Nontrivial HenkinHierarchy := ⟨⟨⊥, ⊤, fun h ↦ by
    have h0 : (0 : ℝ) ∈ (⊥ : HenkinHierarchy).reals := h.symm ▸ Set.mem_univ 0; exact h0⟩⟩

/-- $A \subseteq \mathbb{R}$ is represented by some nonnegative $F \in \mathcal{F}$. -/
def RepresentsRealSet (M : HenkinHierarchy) (A : Set ℝ) : Prop :=
  ∃ F ∈ M.realFuns, ∀ x : ℝ, 0 ≤ F x ∧ (x ∈ A ↔ 0 < F x)

/-- Equivalence characterization of `HenkinHierarchy.RepresentsRealSet`. -/
@[simp, grind =] theorem representsRealSet_iff {M : HenkinHierarchy} {A : Set ℝ} :
    M.RepresentsRealSet A ↔ ∃ F ∈ M.realFuns, ∀ x : ℝ, 0 ≤ F x ∧ (x ∈ A ↔ 0 < F x) := Iff.rfl

/-- $O \subseteq \mathbb{R}$ has an open-set code $O = \bigcup_n (a_n, b_n)$ in $\mathcal{M}$. -/
def HasOpenSetCode (M : HenkinHierarchy) (O : Set ℝ) : Prop :=
  ∃ a ∈ M.realSeqs, ∃ b ∈ M.realSeqs, O = ⋃ n : ℕ, Set.Ioo (a n) (b n)

/-- Equivalence characterization of `HenkinHierarchy.HasOpenSetCode`. -/
@[simp, grind =] theorem hasOpenSetCode_iff {M : HenkinHierarchy} {O : Set ℝ} :
    M.HasOpenSetCode O ↔ ∃ a ∈ M.realSeqs, ∃ b ∈ M.realSeqs, O = ⋃ n, Set.Ioo (a n) (b n) := Iff.rfl

/-- $C \subseteq \mathbb{R}$ has a closed-set code if $C^{\mathrm{c}}$ has an open-set code. -/
def HasClosedSetCode (M : HenkinHierarchy) (C : Set ℝ) : Prop := M.HasOpenSetCode Cᶜ

/-- Equivalence characterization of `HenkinHierarchy.HasClosedSetCode`. -/
@[grind =] theorem hasClosedSetCode_iff {M : HenkinHierarchy} {C : Set ℝ} :
    M.HasClosedSetCode C ↔ M.HasOpenSetCode Cᶜ := Iff.rfl

/-- Complement equivalence between `HasClosedSetCode` and `HasOpenSetCode`. -/
@[simp, grind =] theorem hasClosedSetCode_compl_iff {M : HenkinHierarchy} {O : Set ℝ} :
    M.HasClosedSetCode Oᶜ ↔ M.HasOpenSetCode O := by rw [hasClosedSetCode_iff, compl_compl]

/-- Every open-coded subset of $\mathbb{R}$ in $\mathcal{M}$ is Euclidean open. -/
theorem HasOpenSetCode.isOpen {M : HenkinHierarchy} {O : Set ℝ} (hO : M.HasOpenSetCode O) :
    IsOpen O := by rcases hO with ⟨_, _, _, _, rfl⟩; exact isOpen_iUnion fun _ ↦ isOpen_Ioo

/-- Every closed-coded subset of $\mathbb{R}$ in $\mathcal{M}$ is Euclidean closed. -/
theorem HasClosedSetCode.isClosed {M : HenkinHierarchy} {C : Set ℝ} (hC : M.HasClosedSetCode C) :
    IsClosed C := isOpen_compl_iff.mp hC.isOpen

/-- $X \subseteq \mathbb{N}$ is represented in $\mathcal{M}$ by some $\chi \in \mathcal{S}$. -/
def RepresentsNatSet (M : HenkinHierarchy) (X : Set ℕ) : Prop :=
  ∃ χ ∈ M.seqs, ∀ n : ℕ, n ∈ X ↔ χ n = 1

/-- Equivalence characterization of `HenkinHierarchy.RepresentsNatSet`. -/
@[simp, grind =] theorem representsNatSet_iff {M : HenkinHierarchy} {X : Set ℕ} :
    M.RepresentsNatSet X ↔ ∃ χ ∈ M.seqs, ∀ n : ℕ, n ∈ X ↔ χ n = 1 := Iff.rfl

/-- Second-order $\omega$-model projection $\mathcal{M}_2(\mathcal{M})$. -/
def omegaModel (M : HenkinHierarchy) : Set (Set ℕ) := {X : Set ℕ | M.RepresentsNatSet X}

/-- Definitional unfolding of `HenkinHierarchy.omegaModel`. -/
theorem omegaModel_def (M : HenkinHierarchy) :
    M.omegaModel = {X : Set ℕ | M.RepresentsNatSet X} := rfl

/-- Membership characterization of `M.omegaModel`. -/
@[simp, grind =] theorem mem_omegaModel_iff {M : HenkinHierarchy} {X : Set ℕ} :
    X ∈ M.omegaModel ↔ M.RepresentsNatSet X := Iff.rfl

/-- `M.omegaModel` is the image of `M.seqs` under `χ ↦ {n | χ n = 1}`. -/
theorem omegaModel_eq_image_seqs (M : HenkinHierarchy) :
    M.omegaModel = (fun χ : ℕ → ℕ ↦ {n : ℕ | χ n = 1}) '' M.seqs := by
  ext X; simp only [mem_omegaModel_iff, representsNatSet_iff, Set.mem_image, Set.ext_iff,
    Set.mem_ofPred_eq]
  exact exists_congr fun χ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ Iff.comm

end HenkinHierarchy

end HierarchyLatticeAndSetCodes
