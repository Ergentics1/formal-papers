module

public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndepNum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Ramsey.DiagonalBounds

/-!
# Foundations of Erdős–Hajnal Theory: Homogeneous Numbers, Cographs, and Virality

Reusable Layer-3 foundations of Erdős–Hajnal theory on canonical Mathlib `SimpleGraph` carriers:
homogeneous number $\kappa(G) = \max(\alpha(G), \omega(G))$, induced-subgraph freeness and labelled
copy counts $\mathrm{ind}_H(G)$, the class-level and single-graph Erdős–Hajnal properties, the open
Erdős–Hajnal Conjecture, the sharp cograph bound $|V(G)| \le \kappa(G)^2$, $\varepsilon$-sparsity,
$\varepsilon$-restrictedness, the polynomial Rödl property, Nguyen–Scott–Seymour virality, and
nontrivial positive and negative witnesses.

## Main declarations

- `SimpleGraph.homogNum`, `SimpleGraph.homogNum_compl`, `SimpleGraph.homogNum_eq_zero_iff`,
  `SimpleGraph.homogNum_pos`, `SimpleGraph.homogNum_le_indepNum_mul_cliqueNum`,
  `SimpleGraph.indepNum_congr`, `SimpleGraph.indepNum_sum`, `SimpleGraph.homogNum_congr`,
  `SimpleGraph.compl_induce`, `SimpleGraph.homogNum_induce_le`.
- `SimpleGraph.IsInducedSubgraphFree`, `SimpleGraph.indCopyCount`, `SimpleGraph.indCopyCount_compl`.
- `SimpleGraph.HasErdosHajnalProperty`, `SimpleGraph.hasErdosHajnalProperty_def`,
  `SimpleGraph.HasErdosHajnalProperty.mono`, `SimpleGraph.hasErdosHajnalProperty_compl_iff`,
  `SimpleGraph.hasErdosHajnalProperty_iff_exists_pow_bound`, `SimpleGraph.ErdosHajnalConjecture`,
  `SimpleGraph.erdosHajnalConjecture_def`.
- `SimpleGraph.HasErdosHajnalGraph`, `SimpleGraph.card_le_homogNum_sq_of_isCograph`,
  `SimpleGraph.rpow_half_le_homogNum_of_isCograph`, `SimpleGraph.exists_isCograph_homogNum_eq`,
  `SimpleGraph.not_rpow_le_homogNum_of_isCograph_of_half_lt`,
  `SimpleGraph.hasErdosHajnalGraph_pathGraph_four`.
- `SimpleGraph.IsEpsSparse`, `SimpleGraph.isEpsSparse_of_subsingleton`,
  `SimpleGraph.isEpsSparse_induce_singleton`, `SimpleGraph.IsEpsRestricted`,
  `SimpleGraph.natCard_le_mul_indepNum_of_degree_le`, `SimpleGraph.HasPolyRodl`,
  `SimpleGraph.rpow_inv_two_mul_add_one_le_homogNum_of_polyRodl`,
  `SimpleGraph.hasErdosHajnalProperty_of_polyRodl`, `SimpleGraph.IsViral`,
  `SimpleGraph.isViral_compl_iff`, `SimpleGraph.isViral_imp_hasErdosHajnalGraph`.
- `SimpleGraph.not_hasErdosHajnalProperty_univ`, `SimpleGraph.not_isViral_of_isEmpty`,
  `SimpleGraph.isViral_top_fin_two`, `SimpleGraph.isViral_bot_fin_two`,
  `SimpleGraph.not_isEpsRestricted_cycleGraph_five`, `SimpleGraph.homogNum_pathGraph_four`,
  `SimpleGraph.homogNum_cycleGraph_five`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Homogeneous Number -/

section HomogNum

variable {V W : Type*}

/-- The **homogeneous number** $\kappa(G) = \max(\alpha(G), \omega(G))$ of a simple graph `G`,
giving the largest order of an independent set or clique in `G`. -/
noncomputable def homogNum (G : SimpleGraph V) : ℕ := max G.indepNum G.cliqueNum

lemma homogNum_def (G : SimpleGraph V) : G.homogNum = max G.indepNum G.cliqueNum := rfl

lemma indepNum_le_homogNum (G : SimpleGraph V) : G.indepNum ≤ G.homogNum := le_max_left _ _

lemma cliqueNum_le_homogNum (G : SimpleGraph V) : G.cliqueNum ≤ G.homogNum := le_max_right _ _

@[simp, grind =] lemma homogNum_compl (G : SimpleGraph V) : Gᶜ.homogNum = G.homogNum := by
  rw [homogNum_def, homogNum_def, indepNum_compl, cliqueNum_compl, max_comm]

@[simp, grind =] lemma homogNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.homogNum = 0 := by
  rw [homogNum_def, ← cliqueNum_compl, cliqueNum_of_isEmpty, cliqueNum_of_isEmpty, max_self]

lemma homogNum_pos [Finite V] [Nonempty V] (G : SimpleGraph V) : 0 < G.homogNum :=
  lt_of_lt_of_le (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite) G.cliqueNum_le_homogNum

/-- A finite graph has homogeneous number `0` if and only if its vertex set is empty. -/
@[grind =] lemma homogNum_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.homogNum = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ G.homogNum_pos.ne' h, fun _ ↦ G.homogNum_of_isEmpty⟩

lemma one_le_homogNum [Finite V] [Nonempty V] (G : SimpleGraph V) : 1 ≤ G.homogNum := G.homogNum_pos

lemma homogNum_le_natCard [Finite V] (G : SimpleGraph V) : G.homogNum ≤ Nat.card V := by
  rw [homogNum_def, ← cliqueNum_compl]
  exact max_le Gᶜ.cliqueNum_le_natCard G.cliqueNum_le_natCard

private lemma two_le_cliqueNum_of_adj [Finite V] {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    2 ≤ G.cliqueNum := by
  classical
  have hcl : G.IsClique (({u, v} : Finset V) : Set V) := fun a ha b hb hab ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | exact h | exact h.symm
  simpa [Finset.card_pair (G.ne_of_adj h)] using hcl.card_le_cliqueNum

/-- Every finite graph on at least two vertices has a homogeneous set of size at least `2`. -/
lemma two_le_homogNum_of_nontrivial [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    2 ≤ G.homogNum := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  by_cases hadj : G.Adj u v
  · exact (two_le_cliqueNum_of_adj hadj).trans G.cliqueNum_le_homogNum
  · have h : 2 ≤ Gᶜ.cliqueNum := two_le_cliqueNum_of_adj (G := Gᶜ) ⟨huv, hadj⟩
    exact (cliqueNum_compl (G := G) ▸ h).trans G.indepNum_le_homogNum

@[simp] lemma homogNum_top [Finite V] : (⊤ : SimpleGraph V).homogNum = Nat.card V :=
  le_antisymm (homogNum_le_natCard _) (by simpa [cliqueNum_top] using cliqueNum_le_homogNum ⊤)

@[simp] lemma homogNum_bot [Finite V] : (⊥ : SimpleGraph V).homogNum = Nat.card V := by
  rw [← homogNum_compl, compl_bot, homogNum_top]

/-- Graph isomorphisms preserve the independence number. -/
lemma indepNum_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.indepNum = H.indepNum := by
  rw [← cliqueNum_compl, ← cliqueNum_compl]; exact cliqueNum_congr e.compl

/-- Graph isomorphisms preserve the homogeneous number. -/
lemma homogNum_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.homogNum = H.homogNum := by
  rw [homogNum_def, homogNum_def, indepNum_congr e, cliqueNum_congr e]

/-- Complement commutes with taking an induced subgraph. -/
@[simp] lemma compl_induce (G : SimpleGraph V) (s : Set V) : (G.induce s)ᶜ = Gᶜ.induce s := by
  ext ⟨u, hu⟩ ⟨v, hv⟩; simp [compl_adj]

/-- Independence number of a disjoint sum of finite simple graphs. -/
@[simp] theorem indepNum_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).indepNum = G.indepNum + H.indepNum := by
  rw [← cliqueNum_compl, compl_sum_eq_join_compl, cliqueNum_join, cliqueNum_compl, cliqueNum_compl]

/-- Passing to an induced subgraph cannot increase the homogeneous number. -/
lemma homogNum_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).homogNum ≤ G.homogNum := by
  rw [homogNum_def, homogNum_def, ← cliqueNum_compl, ← cliqueNum_compl, compl_induce]
  exact max_le_max (Gᶜ.cliqueNum_induce_le s) (G.cliqueNum_induce_le s)

/-- An induced embedding cannot increase the homogeneous number. -/
lemma Embedding.homogNum_le [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    G.homogNum ≤ H.homogNum := by
  rw [homogNum_congr (⟨Equiv.ofInjective f f.injective, fun {a b} ↦ f.map_rel_iff'⟩ :
    G ≃g H.induce (Set.range f))]
  exact H.homogNum_induce_le (Set.range f)

lemma indepNum_mul_cliqueNum_le_homogNum_sq (G : SimpleGraph V) :
    G.indepNum * G.cliqueNum ≤ G.homogNum ^ 2 :=
  sq G.homogNum ▸ Nat.mul_le_mul G.indepNum_le_homogNum G.cliqueNum_le_homogNum

/-- Every nonempty finite graph satisfies $\kappa(G) \le \alpha(G)\,\omega(G)$. -/
lemma homogNum_le_indepNum_mul_cliqueNum [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.homogNum ≤ G.indepNum * G.cliqueNum := by
  have hind : 0 < G.indepNum :=
    cliqueNum_compl (G := G) ▸ Nat.pos_of_ne_zero Gᶜ.cliqueNum_ne_zero_of_finite
  have hcl : 0 < G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  rw [homogNum_def]
  exact max_le (Nat.le_mul_of_pos_right _ hcl) (Nat.le_mul_of_pos_left _ hind)

end HomogNum

/-! ### 2. Induced-Subgraph Freeness and Labelled Induced Copy Counts -/

section InducedCopies

variable {V V₁ V₂ W W₁ W₂ : Type*}

/-- A graph `G` is **induced-`H`-free** if `H` does not embed into `G` as an induced subgraph. -/
def IsInducedSubgraphFree (G : SimpleGraph V) (H : SimpleGraph W) : Prop := ¬ (H ⊴ G)

lemma isInducedSubgraphFree_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsInducedSubgraphFree H ↔ ¬ (H ⊴ G) := Iff.rfl

@[grind =] lemma isInducedSubgraphFree_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsInducedSubgraphFree H ↔ IsEmpty (H ↪g G) := by
  rw [isInducedSubgraphFree_def, IsIndContained, not_nonempty_iff]

@[simp, grind =] lemma isInducedSubgraphFree_compl_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    Gᶜ.IsInducedSubgraphFree Hᶜ ↔ G.IsInducedSubgraphFree H := by
  rw [isInducedSubgraphFree_def, isInducedSubgraphFree_def, compl_isIndContained_compl]

lemma IsInducedSubgraphFree.mono_right {G : SimpleGraph V} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (hG : G.IsInducedSubgraphFree H₁) (h : H₁ ⊴ H₂) :
    G.IsInducedSubgraphFree H₂ := fun h₂ ↦ hG (h.trans h₂)

lemma IsInducedSubgraphFree.of_embedding {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H : SimpleGraph W} (hG₂ : G₂.IsInducedSubgraphFree H) (f : G₁ ↪g G₂) :
    G₁.IsInducedSubgraphFree H := fun h ↦ hG₂ (h.trans f.isIndContained)

lemma IsInducedSubgraphFree.induce {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsInducedSubgraphFree H) (s : Set V) : (G.induce s).IsInducedSubgraphFree H :=
  hG.of_embedding (Embedding.induce s)

lemma Iso.isInducedSubgraphFree_iff_left {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (H : SimpleGraph W) :
    G₁.IsInducedSubgraphFree H ↔ G₂.IsInducedSubgraphFree H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

lemma Iso.isInducedSubgraphFree_iff_right (G : SimpleGraph V) {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    G.IsInducedSubgraphFree H₁ ↔ G.IsInducedSubgraphFree H₂ :=
  ⟨fun h ↦ h.mono_right e.isIndContained, fun h ↦ h.mono_right e.symm.isIndContained⟩

lemma isCograph_iff_isInducedSubgraphFree (G : SimpleGraph V) :
    G.IsCograph ↔ G.IsInducedSubgraphFree (pathGraph 4) := by
  rw [isCograph_def, isInducedSubgraphFree_iff]

/-- The **labelled induced copy count** $\mathrm{ind}_H(G)$: the number of embeddings `H ↪g G`. -/
noncomputable def indCopyCount (G : SimpleGraph V) (H : SimpleGraph W) : ℕ := Nat.card (H ↪g G)

lemma indCopyCount_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.indCopyCount H = Nat.card (H ↪g G) := rfl

private def embeddingComplEquiv (G : SimpleGraph V) (H : SimpleGraph W) :
    (Hᶜ ↪g Gᶜ) ≃ (H ↪g G) where
  toFun f := ⟨f.toEmbedding, fun {a b} ↦ by
    by_cases hab : a = b
    · subst hab; simp
    · have h := f.map_rel_iff' (a := a) (b := b)
      simp only [compl_adj, ne_eq, f.toEmbedding.injective.eq_iff, hab, not_false_eq_true,
        true_and] at h
      exact not_iff_not.mp h⟩
  invFun f := ⟨f.toEmbedding, fun {a b} ↦ by
    simp only [compl_adj, ne_eq, f.toEmbedding.injective.eq_iff, f.map_rel_iff']⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma indCopyCount_compl (G : SimpleGraph V) (H : SimpleGraph W) :
    Gᶜ.indCopyCount Hᶜ = G.indCopyCount H := Nat.card_congr (embeddingComplEquiv G H)

lemma indCopyCount_congr_left {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (H : SimpleGraph W) : G₁.indCopyCount H = G₂.indCopyCount H :=
  Nat.card_congr ⟨fun f ↦ e.toEmbedding.comp f, fun f ↦ e.symm.toEmbedding.comp f,
    fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩

lemma indCopyCount_congr_right (G : SimpleGraph V) {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : G.indCopyCount H₁ = G.indCopyCount H₂ :=
  Nat.card_congr ⟨fun f ↦ f.comp e.symm.toEmbedding, fun f ↦ f.comp e.toEmbedding,
    fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩

private lemma finite_embedding [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    Finite (H ↪g G) := Finite.of_injective (fun f : H ↪g G ↦ (f : W → V)) DFunLike.coe_injective

lemma indCopyCount_eq_zero_iff [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.indCopyCount H = 0 ↔ G.IsInducedSubgraphFree H := by
  rw [indCopyCount_def, Nat.card_eq_zero, isInducedSubgraphFree_iff]
  exact ⟨fun h ↦ h.elim id fun hinf ↦
    absurd hinf (not_infinite_iff_finite.mpr (finite_embedding G H)), Or.inl⟩

lemma indCopyCount_le_of_embedding [Finite V₂] [Finite W]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ ↪g G₂) (H : SimpleGraph W) :
    G₁.indCopyCount H ≤ G₂.indCopyCount H := by
  have : Finite (H ↪g G₂) := finite_embedding G₂ H
  exact Nat.card_le_card_of_injective (fun g : H ↪g G₁ ↦ f.comp g) fun _ _ h ↦ by
    ext x; exact f.injective (DFunLike.congr_fun h x)

lemma indCopyCount_induce_le [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    (s : Set V) : (G.induce s).indCopyCount H ≤ G.indCopyCount H :=
  indCopyCount_le_of_embedding (Embedding.induce s) H

end InducedCopies

/-! ### 3. Class-Level Erdős–Hajnal Property and Conjecture -/

section ErdosHajnalProperty

/-- A graph class `P` satisfies the **Erdős–Hajnal property** if there exists $\varepsilon > 0$
such that every graph $G$ on `Fin n` ($n \ge 1$) in `P` satisfies
$n^\varepsilon \le \max(\alpha(G), \omega(G))$. -/
def HasErdosHajnalProperty (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    1 ≤ n → P G → ((n : ℝ) ^ ε) ≤ (max G.indepNum G.cliqueNum : ℝ)

lemma hasErdosHajnalProperty_def (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) :
    HasErdosHajnalProperty P ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        1 ≤ n → P G → ((n : ℝ) ^ ε) ≤ (max G.indepNum G.cliqueNum : ℝ) := Iff.rfl

lemma hasErdosHajnalProperty_iff_homogNum (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) :
    HasErdosHajnalProperty P ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        1 ≤ n → P G → ((n : ℝ) ^ ε) ≤ (G.homogNum : ℝ) := by
  simp only [hasErdosHajnalProperty_def, homogNum_def, Nat.cast_max]

/-- The Erdős–Hajnal property is downward closed under inclusion of graph classes. -/
lemma HasErdosHajnalProperty.mono {P Q : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (hQ : HasErdosHajnalProperty Q)
    (hPQ : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n → P G → Q G) :
    HasErdosHajnalProperty P := by
  obtain ⟨ε, hε, h⟩ := hQ; exact ⟨ε, hε, fun n G hn hP ↦ h n G hn (hPQ n G hn hP)⟩

/-- A graph class satisfies the Erdős–Hajnal property if and only if the class of complements of
its members satisfies the Erdős–Hajnal property. -/
lemma hasErdosHajnalProperty_compl_iff {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop} :
    HasErdosHajnalProperty (fun G ↦ P Gᶜ) ↔ HasErdosHajnalProperty P := by
  rw [hasErdosHajnalProperty_def, hasErdosHajnalProperty_def]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦
    ⟨fun h n G hn hP ↦ by simpa [max_comm] using h n Gᶜ hn (by simpa using hP),
      fun h n G hn hP ↦ by simpa [max_comm] using h n Gᶜ hn hP⟩

/-- A graph class `P` satisfies the Erdős–Hajnal property if and only if there exists
$k \in \mathbb{N}$ such that every graph $G$ on `Fin n` ($n \ge 1$) in `P` satisfies
$n \le \max(\alpha(G), \omega(G))^k$. -/
theorem hasErdosHajnalProperty_iff_exists_pow_bound
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop} :
    HasErdosHajnalProperty P ↔
      ∃ k : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        1 ≤ n → P G → n ≤ (max G.indepNum G.cliqueNum) ^ k := by
  rw [hasErdosHajnalProperty_def]
  refine ⟨fun ⟨ε, hε, h⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_ge (1 / ε)
    refine ⟨k, fun n G hn hP ↦ ?_⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) ε) (h n G hn hP)
      (inv_nonneg.mpr hε.le)
    rw [Real.rpow_rpow_inv (Nat.cast_nonneg n) hε.ne'] at hpow
    have hcomb := hpow.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast G.one_le_homogNum : (1 : ℝ) ≤ (max G.indepNum G.cliqueNum : ℝ))
      (one_div ε ▸ hk))
    rw [Real.rpow_natCast] at hcomb; exact_mod_cast hcomb
  · refine ⟨((k + 1 : ℕ) : ℝ)⁻¹, by positivity, fun n G hn hP ↦ ?_⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hreal : (n : ℝ) ≤ (max G.indepNum G.cliqueNum : ℝ) ^ (k + 1) := by
      exact_mod_cast (hk n G hn hP).trans (Nat.pow_le_pow_right G.one_le_homogNum (Nat.le_succ k))
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hreal (by positivity :
      (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero k)] at hpow

/-- Large-$n$ reduction: to prove the Erdős–Hajnal property for `P`, it suffices to prove a
polynomial homogeneous-set lower bound for all graphs of order $n \ge n_0$. -/
theorem hasErdosHajnalProperty_of_large_n {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (n₀ : ℕ) {c : ℝ} (hc : 0 < c)
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      n₀ ≤ n → 1 ≤ n → P G → ((n : ℝ) ^ c) ≤ (G.homogNum : ℝ)) :
    HasErdosHajnalProperty P := by
  rw [hasErdosHajnalProperty_iff_homogNum]
  let k : ℕ := max n₀ 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  refine ⟨min c ((k : ℝ)⁻¹), lt_min hc (inv_pos.mpr hk_pos), fun n G hn hP ↦ ?_⟩
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hbig : n₀ ≤ n
  · exact (Real.rpow_le_rpow_of_exponent_le h1n (min_le_left _ _)).trans (h n G hbig hn hP)
  · by_cases hn1 : n = 1
    · subst hn1; have : Nonempty (Fin 1) := ⟨0⟩
      simpa using (show (1 : ℝ) ≤ (G.homogNum : ℝ) by exact_mod_cast G.one_le_homogNum)
    · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
      have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast (lt_of_lt_of_le (by omega : n < k) Nat.lt_two_pow_self.le).le
      calc (n : ℝ) ^ min c (k : ℝ)⁻¹
          ≤ (n : ℝ) ^ (k : ℝ)⁻¹ := Real.rpow_le_rpow_of_exponent_le h1n (min_le_right _ _)
        _ ≤ ((2 : ℝ) ^ k) ^ (k : ℝ)⁻¹ :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (inv_nonneg.mpr hk_pos.le)
        _ = 2 := Real.pow_rpow_inv_natCast (by norm_num) (by omega)
        _ ≤ (G.homogNum : ℝ) := by exact_mod_cast G.two_le_homogNum_of_nontrivial

/-- The **Erdős–Hajnal Conjecture** asserts that for every finite graph `F`, the class of `F`-free
graphs satisfies the Erdős–Hajnal property. -/
def ErdosHajnalConjecture : Prop :=
  ∀ (m : ℕ) (F : SimpleGraph (Fin m)), HasErdosHajnalProperty (fun G ↦ ¬ (F ⊴ G))

lemma erdosHajnalConjecture_def :
    ErdosHajnalConjecture ↔
      ∀ (m : ℕ) (F : SimpleGraph (Fin m)), HasErdosHajnalProperty (fun G ↦ ¬ (F ⊴ G)) := Iff.rfl

end ErdosHajnalProperty

/-! ### 4. Single-Graph Erdős–Hajnal Property and Cograph Bound -/

section SingleGraphAndCographs

variable {V W W₁ W₂ : Type*}

/-- A graph `H` satisfies the **Erdős–Hajnal property** if the class of induced-`H`-free finite
graphs satisfies `SimpleGraph.HasErdosHajnalProperty`. -/
def HasErdosHajnalGraph (H : SimpleGraph W) : Prop :=
  HasErdosHajnalProperty (fun G ↦ G.IsInducedSubgraphFree H)

lemma hasErdosHajnalGraph_def (H : SimpleGraph W) :
    HasErdosHajnalGraph H ↔ HasErdosHajnalProperty (fun G ↦ ¬ (H ⊴ G)) := Iff.rfl

lemma erdosHajnalConjecture_iff_forall_hasErdosHajnalGraph :
    ErdosHajnalConjecture ↔ ∀ (m : ℕ) (F : SimpleGraph (Fin m)), HasErdosHajnalGraph F := Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.HasErdosHajnalGraph` over arbitrary
finite non-empty vertex types. -/
theorem hasErdosHajnalGraph_iff_forall_finite.{u} (H : SimpleGraph W) :
    HasErdosHajnalGraph H ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ (V : Type u) [Finite V] [Nonempty V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree H → ((Nat.card V : ℝ) ^ ε) ≤ (G.homogNum : ℝ) := by
  rw [hasErdosHajnalGraph_def, hasErdosHajnalProperty_iff_homogNum]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦
    ⟨fun h V _ _ G hfree ↦ ?_, fun h n G hn hfree ↦ ?_⟩
  · obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
    have hcard : Nat.card V = m := by simpa using Nat.card_congr e
    simpa [homogNum_congr iso, ← hcard] using
      h m (G.comap e.symm) (hcard ▸ Nat.card_pos) ((iso.isInducedSubgraphFree_iff_left H).mpr hfree)
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hbound := h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u})
      ((iso.isInducedSubgraphFree_iff_left H).mpr hfree)
    rwa [homogNum_congr iso, Nat.card_congr Equiv.ulift.{u}, Nat.card_fin] at hbound

@[simp, grind =]
lemma hasErdosHajnalGraph_compl_iff (H : SimpleGraph W) :
    HasErdosHajnalGraph Hᶜ ↔ HasErdosHajnalGraph H := by
  rw [HasErdosHajnalGraph, HasErdosHajnalGraph, ← hasErdosHajnalProperty_compl_iff]
  apply iff_of_eq; congr 1; funext n G; exact propext (isInducedSubgraphFree_compl_iff G H)

lemma HasErdosHajnalGraph.of_isIndContained {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hH₂ : HasErdosHajnalGraph H₂) (h : H₁ ⊴ H₂) : HasErdosHajnalGraph H₁ :=
  hH₂.mono fun _ _ _ hfree ↦ hfree.mono_right h

lemma Iso.hasErdosHajnalGraph_iff {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : HasErdosHajnalGraph H₁ ↔ HasErdosHajnalGraph H₂ :=
  ⟨fun h ↦ h.of_isIndContained e.symm.isIndContained, fun h ↦ h.of_isIndContained e.isIndContained⟩

/-- **Cograph product bound.** Every finite cograph satisfies $|V(G)| \le \alpha(G)\omega(G)$. -/
theorem card_le_indepNum_mul_cliqueNum_of_isCograph [Fintype V] {G : SimpleGraph V}
    (hG : G.IsCograph) : Fintype.card V ≤ G.indepNum * G.cliqueNum := by
  classical
  have hχ : G.chromaticNumber = (G.cliqueNum : ℕ∞) := hG.chromaticNumber_eq_cliqueNum
  obtain ⟨c⟩ : G.Colorable G.cliqueNum := by
    have h := G.colorable_of_chromaticNumber_ne_top (by rw [hχ]; exact ENat.natCast_ne_top _)
    rwa [hχ, ENat.toNat_natCast] at h
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  calc ∑ i : Fin G.cliqueNum, (Finset.univ.filter (fun v ↦ c v = i)).card
      ≤ ∑ _i : Fin G.cliqueNum, G.indepNum := Finset.sum_le_sum fun i _ ↦
        (show G.IsIndepSet (Finset.univ.filter (fun v ↦ c v = i) : Set V) from
          fun u hu v hv _ hadj ↦ by
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
            exact c.valid hadj (hu.trans hv.symm)).card_le_indepNum
    _ = G.indepNum * G.cliqueNum := by simp [Nat.mul_comm]

/-- **Cograph Erdős–Hajnal bound.** Every finite cograph satisfies $|V(G)| \le \kappa(G)^2$. -/
theorem card_le_homogNum_sq_of_isCograph [Fintype V] {G : SimpleGraph V}
    (hG : G.IsCograph) : Fintype.card V ≤ G.homogNum ^ 2 :=
  (card_le_indepNum_mul_cliqueNum_of_isCograph hG).trans G.indepNum_mul_cliqueNum_le_homogNum_sq

/-- **Cograph Erdős–Hajnal bound (explicit exponent `1 / 2`).** Every finite cograph satisfies
$|V(G)|^{1/2} \le \kappa(G)$. -/
theorem rpow_half_le_homogNum_of_isCograph [Finite V] {G : SimpleGraph V}
    (hG : G.IsCograph) : (Nat.card V : ℝ) ^ (1 / 2 : ℝ) ≤ (G.homogNum : ℝ) := by
  have : Fintype V := Fintype.ofFinite V
  have hsq : (Nat.card V : ℝ) ≤ (G.homogNum : ℝ) ^ (2 : ℝ) := by
    rw [Nat.card_eq_fintype_card, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast card_le_homogNum_sq_of_isCograph hG
  calc (Nat.card V : ℝ) ^ (1 / 2 : ℝ)
      ≤ ((G.homogNum : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hsq (by norm_num)
    _ = (G.homogNum : ℝ) := by rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num

/-- **Cograph sharpness witness ($m K_m$).** For every $m \in \mathbb{N}$, the disjoint union of $m$
copies of $K_m$ is a cograph on $m^2$ vertices with $\alpha(G) = \omega(G) = \kappa(G) = m$. -/
theorem exists_isCograph_homogNum_eq (m : ℕ) :
    ∃ G : SimpleGraph (Fin (m * m)),
      G.IsCograph ∧ G.indepNum = m ∧ G.cliqueNum = m ∧ G.homogNum = m := by
  let H : SimpleGraph (Fin m × Fin m) :=
    ⟨fun a b ↦ a.1 = b.1 ∧ a.2 ≠ b.2, ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩,
      ⟨fun _ ⟨_, h2⟩ ↦ h2 rfl⟩⟩
  have hHcograph : H.IsCograph := (isCograph_iff_isInducedSubgraphFree H).mpr fun ⟨f⟩ ↦ by
    have h01 : H.Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
    have h12 : H.Adj (f 1) (f 2) := f.map_rel_iff.mpr (by decide)
    have h02 : ¬ H.Adj (f 0) (f 2) := fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
    exact h02 ⟨h01.1.trans h12.1, fun h2 ↦
      absurd (f.injective (Prod.ext (h01.1.trans h12.1) h2)) (by decide)⟩
  have hHind : H.indepNum = m := le_antisymm
    (by
      obtain ⟨I, hI⟩ := H.exists_isNIndepSet_indepNum
      have hinj : Set.InjOn Prod.fst (I : Set (Fin m × Fin m)) := fun a ha b hb hab ↦
        by_contra fun hne ↦ hI.1 ha hb hne ⟨hab, fun h2 ↦ hne (Prod.ext hab h2)⟩
      exact hI.2.symm ▸ (Finset.card_image_of_injOn hinj).symm ▸
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
    (by
      rcases Nat.eq_zero_or_pos m with rfl | hm; · exact Nat.zero_le _
      let I := Finset.univ.image (fun i : Fin m ↦ (i, (⟨0, hm⟩ : Fin m)))
      have hI : H.IsIndepSet (I : Set (Fin m × Fin m)) := by
        rintro _ ha _ hb hab ⟨h1, _⟩
        simp only [I, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
        obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; exact hab (congrArg (·, _) h1)
      have hc : I.card = m := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]
      exact le_of_eq_of_le hc.symm hI.card_le_indepNum)
  have hHcl : H.cliqueNum = m := le_antisymm
    (by
      obtain ⟨K, hK⟩ := H.exists_isNClique_cliqueNum
      have hinj : Set.InjOn Prod.snd (K : Set (Fin m × Fin m)) := fun a ha b hb hab ↦
        by_contra fun hne ↦ (hK.1 ha hb hne).2 hab
      exact hK.2.symm ▸ (Finset.card_image_of_injOn hinj).symm ▸
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
    (by
      rcases Nat.eq_zero_or_pos m with rfl | hm; · exact Nat.zero_le _
      let K := Finset.univ.image (fun j : Fin m ↦ ((⟨0, hm⟩ : Fin m), j))
      have hK : H.IsClique (K : Set (Fin m × Fin m)) := by
        rintro _ ha _ hb hab
        simp only [K, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
        obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; exact ⟨rfl, fun h ↦ hab (congrArg _ h)⟩
      have hc : K.card = m := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_fin]
      exact le_of_eq_of_le hc.symm hK.card_le_cliqueNum)
  let e : H ≃g H.comap finProdFinEquiv.symm := ⟨finProdFinEquiv, fun {_ _} ↦ by simp [comap_adj]⟩
  exact ⟨H.comap finProdFinEquiv.symm, (isCograph_iff_isInducedSubgraphFree _).mpr
      ((e.isInducedSubgraphFree_iff_left _).mp
        ((isCograph_iff_isInducedSubgraphFree H).mp hHcograph)),
    by rw [← indepNum_congr e, hHind], by rw [← cliqueNum_congr e, hHcl],
    by rw [← homogNum_congr e, homogNum_def, hHind, hHcl, max_self]⟩

/-- **Sharpness of the cograph exponent `1 / 2`.** For every $\varepsilon > 1 / 2$, there exist
arbitrarily large finite cographs $G$ on `Fin n` ($n \ge 1$) with $\kappa(G) < n^\varepsilon$. -/
theorem exists_isCograph_homogNum_lt_rpow {ε : ℝ} (hε : 1 / 2 < ε) (n₀ : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      n₀ ≤ n ∧ 1 ≤ n ∧ G.IsCograph ∧ (G.homogNum : ℝ) < (n : ℝ) ^ ε := by
  let m : ℕ := max 2 n₀
  have hm2 : 2 ≤ m := le_max_left 2 n₀
  obtain ⟨G, hG, _, _, hhom⟩ := exists_isCograph_homogNum_eq m
  refine ⟨m * m, G, (le_max_right 2 n₀).trans (Nat.le_mul_self m), by nlinarith, hG, ?_⟩
  rw [hhom]
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ < (m : ℝ) ^ (2 * ε) := Real.rpow_lt_rpow_of_exponent_lt hm1 (by linarith)
    _ = ((m : ℝ) ^ (2 : ℝ)) ^ ε := Real.rpow_mul (Nat.cast_nonneg m) 2 ε
    _ = ((m * m : ℕ) : ℝ) ^ ε := by
        congr 1; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; ring

/-- No exponent $\varepsilon > 1 / 2$ holds uniformly for all nonempty finite cographs. -/
theorem not_rpow_le_homogNum_of_isCograph_of_half_lt {ε : ℝ} (hε : 1 / 2 < ε) :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        1 ≤ n → G.IsCograph → (n : ℝ) ^ ε ≤ (G.homogNum : ℝ) := fun h ↦ by
  obtain ⟨n, G, _, hn, hG, hlt⟩ := exists_isCograph_homogNum_lt_rpow hε 1
  exact not_lt_of_ge (h n G hn hG) hlt

/-- The class of finite cographs satisfies the Erdős–Hajnal property (with exponent `1 / 2`). -/
theorem hasErdosHajnalProperty_isCograph : HasErdosHajnalProperty (fun G ↦ G.IsCograph) :=
  (hasErdosHajnalProperty_iff_homogNum _).mpr
    ⟨1 / 2, by norm_num, fun n G _ hG ↦ by
      simpa [Nat.card_fin] using rpow_half_le_homogNum_of_isCograph hG⟩

/-- The four-vertex path $P_4$ satisfies the Erdős–Hajnal property. -/
theorem hasErdosHajnalGraph_pathGraph_four : HasErdosHajnalGraph (pathGraph 4) :=
  hasErdosHajnalProperty_isCograph.mono fun _ G _ hfree ↦
    (isCograph_iff_isInducedSubgraphFree G).mpr hfree

end SingleGraphAndCographs

/-! ### 5. $\varepsilon$-Sparsity, $\varepsilon$-Restrictedness, Polynomial Rödl, and Virality -/

section PolyRodlAndVirality

variable {V W W₁ W₂ : Type*}

/-- A graph `G` is **$\varepsilon$-sparse** if every vertex has at most $\varepsilon |V(G)|$
neighbors. -/
def IsEpsSparse (G : SimpleGraph V) (ε : ℝ) : Prop :=
  ∀ v : V, ((G.neighborSet v).ncard : ℝ) ≤ ε * (Nat.card V : ℝ)

lemma isEpsSparse_def (G : SimpleGraph V) (ε : ℝ) :
    G.IsEpsSparse ε ↔ ∀ v : V, ((G.neighborSet v).ncard : ℝ) ≤ ε * (Nat.card V : ℝ) := Iff.rfl

lemma isEpsSparse_iff_degree [Fintype V] (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (ε : ℝ) : G.IsEpsSparse ε ↔ ∀ v : V, (G.degree v : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
  rw [isEpsSparse_def, Nat.card_eq_fintype_card]
  exact forall_congr' fun v ↦ by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, card_neighborSet_eq_degree]

lemma IsEpsSparse.mono {G : SimpleGraph V} {ε₁ ε₂ : ℝ} (h : G.IsEpsSparse ε₁) (hle : ε₁ ≤ ε₂) :
    G.IsEpsSparse ε₂ := fun v ↦ (h v).trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))

lemma isEpsSparse_bot {ε : ℝ} (hε : 0 ≤ ε) : (⊥ : SimpleGraph V).IsEpsSparse ε := fun v ↦ by
  rw [show ((⊥ : SimpleGraph V).neighborSet v) = ∅ by ext; simp, Set.ncard_empty, Nat.cast_zero]
  exact mul_nonneg hε (Nat.cast_nonneg _)

/-- Every graph on a subsingleton vertex type is $\varepsilon$-sparse for $\varepsilon \ge 0$. -/
lemma isEpsSparse_of_subsingleton [Subsingleton V] (G : SimpleGraph V) {ε : ℝ} (hε : 0 ≤ ε) :
    G.IsEpsSparse ε := fun v ↦ by
  have hnb : G.neighborSet v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦
    G.loopless.irrefl v (Subsingleton.elim w v ▸ hw)
  rw [hnb, Set.ncard_empty, Nat.cast_zero]
  exact mul_nonneg hε (Nat.cast_nonneg _)

/-- Every singleton induced subgraph is $\varepsilon$-sparse for every $\varepsilon \ge 0$. -/
lemma isEpsSparse_induce_singleton (G : SimpleGraph V) (v : V) {ε : ℝ} (hε : 0 ≤ ε) :
    (G.induce ({v} : Set V)).IsEpsSparse ε :=
  have : Subsingleton ({v} : Set V) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
  isEpsSparse_of_subsingleton _ hε

lemma Iso.isEpsSparse_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {ε : ℝ} :
    G.IsEpsSparse ε ↔ H.IsEpsSparse ε := by
  rw [isEpsSparse_def, isEpsSparse_def, Nat.card_congr e.toEquiv]
  have hnc : ∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := fun v ↦ by
    rw [← Set.ncard_image_of_injective _ e.injective, e.image_neighborSet]
  exact ⟨fun h w ↦ by simpa [hnc (e.symm w), e.apply_symm_apply] using h (e.symm w),
    fun h v ↦ by simpa [← hnc v] using h (e v)⟩

/-- A graph `G` is **$\varepsilon$-restricted** if either `G` or its complement `Gᶜ` is
$\varepsilon$-sparse. -/
def IsEpsRestricted (G : SimpleGraph V) (ε : ℝ) : Prop := G.IsEpsSparse ε ∨ Gᶜ.IsEpsSparse ε

lemma isEpsRestricted_def (G : SimpleGraph V) (ε : ℝ) :
    G.IsEpsRestricted ε ↔ G.IsEpsSparse ε ∨ Gᶜ.IsEpsSparse ε := Iff.rfl

@[simp, grind =]
lemma isEpsRestricted_compl_iff (G : SimpleGraph V) (ε : ℝ) :
    Gᶜ.IsEpsRestricted ε ↔ G.IsEpsRestricted ε := by
  rw [isEpsRestricted_def, isEpsRestricted_def, compl_compl, or_comm]

lemma IsEpsRestricted.mono {G : SimpleGraph V} {ε₁ ε₂ : ℝ} (h : G.IsEpsRestricted ε₁)
    (hle : ε₁ ≤ ε₂) : G.IsEpsRestricted ε₂ :=
  h.elim (fun h1 ↦ Or.inl (h1.mono hle)) (fun h2 ↦ Or.inr (h2.mono hle))

lemma Iso.isEpsRestricted_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {ε : ℝ} :
    G.IsEpsRestricted ε ↔ H.IsEpsRestricted ε := by
  rw [isEpsRestricted_def, isEpsRestricted_def, e.isEpsSparse_iff, e.compl.isEpsSparse_iff]

private lemma natCard_le_mul_indepNum_of_degree_le_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) {D : ℝ},
      0 ≤ D → Fintype.card V = n → (∀ v : V, ((G.neighborSet v).ncard : ℝ) ≤ D) →
      (n : ℝ) ≤ (1 + D) * (G.indepNum : ℝ) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G D hD hcard hdeg; classical
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [Nat.cast_zero]; positivity
    · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (hcard.symm ▸ hn_pos)
      let s : Set V := {u : V | u ≠ v ∧ ¬ G.Adj v u}
      let G' : SimpleGraph s := G.induce s
      have hs_lt : Fintype.card s < n := hcard ▸ Fintype.card_lt_of_injective_of_notMem
        Subtype.val Subtype.val_injective (b := v) (fun ⟨⟨_, hu⟩, huv⟩ ↦ hu.1 huv)
      have hih := ih (Fintype.card s) hs_lt G' hD rfl fun u ↦ (Nat.cast_le.mpr <| by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        exact Set.ncard_le_ncard (by rintro _ ⟨w, hw, rfl⟩; exact hw) (Set.toFinite _)).trans
        (hdeg u.1)
      obtain ⟨I', hI'⟩ := G'.exists_isNIndepSet_indepNum
      let I : Finset V := insert v (I'.map ⟨Subtype.val, Subtype.val_injective⟩)
      have hv_not : v ∉ I'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        exact fun u _ huv ↦ u.2.1 huv
      have hI_indep : G.IsIndepSet (I : Set V) := fun a ha b hb hab hadj ↦ by
        simp only [I, Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
          Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at ha hb
        rcases ha with rfl | ⟨u, hu, rfl⟩ <;> rcases hb with rfl | ⟨w, hw, rfl⟩
        · exact hab rfl
        · exact w.2.2 hadj
        · exact u.2.2 hadj.symm
        · exact hI'.1 hu hw (fun h ↦ hab (congrArg Subtype.val h)) hadj
      have hind_r : (G'.indepNum : ℝ) + 1 ≤ (G.indepNum : ℝ) := by
        exact_mod_cast (by simpa [I, Finset.card_insert_of_notMem hv_not, hI'.2] using
          hI_indep.card_le_indepNum : G'.indepNum + 1 ≤ G.indepNum)
      have hpart : n ≤ Fintype.card s + 1 + (G.neighborSet v).ncard := by
        have hsub : (Finset.univ : Finset V) ⊆
            insert v (s.toFinset ∪ (G.neighborSet v).toFinset) := fun u _ ↦ by
          simp only [Finset.mem_insert, Finset.mem_union, Set.mem_toFinset, s,
            Set.mem_ofPred_eq, mem_neighborSet]; tauto
        have h1 := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) 1))
        rw [Finset.card_univ, hcard, Set.toFinset_card] at h1
        rw [Set.ncard_eq_toFinset_card']; omega
      have hpart_r : (n : ℝ) ≤ (Fintype.card s : ℝ) + (1 + D) := by
        have : (n : ℝ) ≤ (Fintype.card s : ℝ) + 1 + ((G.neighborSet v).ncard : ℝ) := by
          exact_mod_cast hpart
        linarith [hdeg v]
      nlinarith

/-- **Greedy degree bound.** If every vertex of a finite graph `G` has degree at most $D \ge 0$,
then $|V(G)| \le (1 + D) \cdot \alpha(G)$. -/
theorem natCard_le_mul_indepNum_of_degree_le [Finite V] {G : SimpleGraph V} {D : ℝ} (hD : 0 ≤ D)
    (hdeg : ∀ v : V, ((G.neighborSet v).ncard : ℝ) ≤ D) :
    (Nat.card V : ℝ) ≤ (1 + D) * (G.indepNum : ℝ) := by
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact natCard_le_mul_indepNum_of_degree_le_aux (Fintype.card V) G hD rfl hdeg

/-- Every finite $\varepsilon$-sparse graph ($\varepsilon \ge 0$) satisfies
$|V(G)| \le (1 + \varepsilon |V(G)|) \cdot \alpha(G)$. -/
theorem natCard_le_mul_indepNum_of_isEpsSparse [Finite V] {G : SimpleGraph V} {ε : ℝ}
    (hε : 0 ≤ ε) (hsp : G.IsEpsSparse ε) :
    (Nat.card V : ℝ) ≤ (1 + ε * (Nat.card V : ℝ)) * (G.indepNum : ℝ) :=
  natCard_le_mul_indepNum_of_degree_le (by positivity) hsp

/-- Every finite $\varepsilon$-restricted graph ($\varepsilon \ge 0$) satisfies
$|V(G)| \le (1 + \varepsilon |V(G)|) \cdot \kappa(G)$. -/
theorem natCard_le_mul_homogNum_of_isEpsRestricted [Finite V] {G : SimpleGraph V} {ε : ℝ}
    (hε : 0 ≤ ε) (hres : G.IsEpsRestricted ε) :
    (Nat.card V : ℝ) ≤ (1 + ε * (Nat.card V : ℝ)) * (G.homogNum : ℝ) := by
  have hfac : 0 ≤ 1 + ε * (Nat.card V : ℝ) := by positivity
  rcases hres with hsp | hcosp
  · exact (natCard_le_mul_indepNum_of_isEpsSparse hε hsp).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr G.indepNum_le_homogNum) hfac)
  · exact (indepNum_compl (G := G) ▸ natCard_le_mul_indepNum_of_isEpsSparse hε hcosp).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr G.cliqueNum_le_homogNum) hfac)

/-- Every finite $\varepsilon$-restricted graph of order at least $\varepsilon^{-1}$
($\varepsilon > 0$) has homogeneous number at least $(2\varepsilon)^{-1}$. -/
theorem inv_two_mul_le_homogNum_of_isEpsRestricted [Finite V] {G : SimpleGraph V} {ε : ℝ}
    (hε : 0 < ε) (hres : G.IsEpsRestricted ε) (hcard : ε⁻¹ ≤ (Nat.card V : ℝ)) :
    (2 * ε)⁻¹ ≤ (G.homogNum : ℝ) := by
  have hV_pos : (0 : ℝ) < (Nat.card V : ℝ) := lt_of_lt_of_le (inv_pos.mpr hε) hcard
  have h1 : 1 ≤ ε * (Nat.card V : ℝ) := by
    have := mul_le_mul_of_nonneg_left hcard hε.le; rwa [mul_inv_cancel₀ hε.ne'] at this
  have hstep : (Nat.card V : ℝ) ≤ (2 * ε * (Nat.card V : ℝ)) * (G.homogNum : ℝ) :=
    (natCard_le_mul_homogNum_of_isEpsRestricted hε.le hres).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  rw [inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < 2 * ε)]
  exact le_of_mul_le_mul_left (by linarith :
    (Nat.card V : ℝ) * 1 ≤ (Nat.card V : ℝ) * ((G.homogNum : ℝ) * (2 * ε))) hV_pos

/-- A graph `H` satisfies the **polynomial Rödl property** if there exists $d > 0$ such that
for every $H$-free graph $G$ on `Fin n` ($n \ge 1$) and every $\varepsilon \in (0, 1/2)$, there is
an $\varepsilon$-restricted subset $S \subseteq \mathrm{Fin}\, n$ with
$|S| \ge \varepsilon^d n$. -/
def HasPolyRodl (H : SimpleGraph W) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n →
    G.IsInducedSubgraphFree H → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ S : Finset (Fin n), (G.induce (S : Set (Fin n))).IsEpsRestricted ε ∧
        ε ^ d * (n : ℝ) ≤ (S.card : ℝ)

lemma hasPolyRodl_def (H : SimpleGraph W) :
    HasPolyRodl H ↔
      ∃ d : ℝ, 0 < d ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n →
        G.IsInducedSubgraphFree H → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
          ∃ S : Finset (Fin n), (G.induce (S : Set (Fin n))).IsEpsRestricted ε ∧
            ε ^ d * (n : ℝ) ≤ (S.card : ℝ) := Iff.rfl

private lemma hasPolyRodl_compl_imp {H : SimpleGraph W} (hH : HasPolyRodl H) : HasPolyRodl Hᶜ := by
  obtain ⟨d, hd, h⟩ := hH
  refine ⟨d, hd, fun n G hn hfree ε hε0 hε1 ↦ ?_⟩
  obtain ⟨S, hres, hcard⟩ := h n Gᶜ hn
    (by rwa [← isInducedSubgraphFree_compl_iff, compl_compl] at hfree) ε hε0 hε1
  exact ⟨S, by rwa [← compl_induce, isEpsRestricted_compl_iff] at hres, hcard⟩

@[simp, grind =]
lemma hasPolyRodl_compl_iff (H : SimpleGraph W) : HasPolyRodl Hᶜ ↔ HasPolyRodl H :=
  ⟨fun h ↦ by simpa [compl_compl] using hasPolyRodl_compl_imp h, hasPolyRodl_compl_imp⟩

lemma HasPolyRodl.of_isIndContained {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hH₂ : HasPolyRodl H₂) (h : H₁ ⊴ H₂) : HasPolyRodl H₁ := by
  obtain ⟨d, hd, hrodl⟩ := hH₂; exact ⟨d, hd, fun n G hn hfree ↦ hrodl n G hn (hfree.mono_right h)⟩

lemma Iso.hasPolyRodl_iff {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    HasPolyRodl H₁ ↔ HasPolyRodl H₂ :=
  ⟨fun h ↦ h.of_isIndContained e.symm.isIndContained, fun h ↦ h.of_isIndContained e.isIndContained⟩

/-- **Explicit-exponent polynomial Rödl to Erdős–Hajnal bound.** If a graph `G` on `Fin n`
($n \ge 1$) admits $\varepsilon$-restricted induced subgraphs of size at least $\varepsilon^d n$
for every $\varepsilon \in (0, 1/2)$ ($d > 0$), then $n^{1 / (2(d + 1))} \le \kappa(G)$. -/
theorem rpow_inv_two_mul_add_one_le_homogNum_of_polyRodl {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 1 ≤ n) {d : ℝ} (hd : 0 < d)
    (hrodl : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ S : Finset (Fin n), (G.induce (S : Set (Fin n))).IsEpsRestricted ε ∧
        ε ^ d * (n : ℝ) ≤ (S.card : ℝ)) :
    (n : ℝ) ^ ((2 * (d + 1))⁻¹ : ℝ) ≤ (G.homogNum : ℝ) := by
  let c : ℝ := (2 * (d + 1))⁻¹
  have hc : 0 < c := by positivity
  by_cases hn1 : n = 1
  · subst hn1; have : Nonempty (Fin 1) := ⟨0⟩
    simpa using (show (1 : ℝ) ≤ (G.homogNum : ℝ) by exact_mod_cast G.one_le_homogNum)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1_lt_n : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    by_cases hsmall : (n : ℝ) ≤ (2 : ℝ) ^ (2 * (d + 1))
    · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
      calc (n : ℝ) ^ c
          ≤ ((2 : ℝ) ^ (2 * (d + 1))) ^ c := Real.rpow_le_rpow hn_pos.le hsmall hc.le
        _ = 2 := by rw [← Real.rpow_mul (by norm_num), mul_inv_cancel₀ (by positivity),
            Real.rpow_one]
        _ ≤ (G.homogNum : ℝ) := by exact_mod_cast G.two_le_homogNum_of_nontrivial
    · push Not at hsmall
      let ε : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ (-c)
      have hε0 : 0 < ε := by positivity
      have hnc_lt : (n : ℝ) ^ (-c) < 1 := by
        rw [Real.rpow_neg hn_pos.le, inv_lt_one_iff₀]; exact Or.inr (Real.one_lt_rpow h1_lt_n hc)
      obtain ⟨S, hres, hScard⟩ := hrodl ε hε0 (by dsimp [ε]; linarith)
      have hcard_inv : ε⁻¹ ≤ (Nat.card (S : Set (Fin n)) : ℝ) := by
        rw [show (Nat.card (S : Set (Fin n)) : ℝ) = (S.card : ℝ) by simp]
        refine le_trans ?_ hScard
        rw [inv_le_iff_one_le_mul₀ hε0, show ε ^ d * (n : ℝ) * ε = ε ^ (d + 1) * (n : ℝ) by
          rw [Real.rpow_add hε0, Real.rpow_one]; ring]
        rw [show ε ^ (d + 1) = (2 : ℝ) ^ (-(d + 1)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) by
          rw [show ε = (2 : ℝ)⁻¹ * (n : ℝ) ^ (-c) by simp [ε],
            Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num), ← Real.rpow_mul hn_pos.le]
          congr 2; dsimp [c]; field_simp,
          mul_assoc, ← Real.rpow_add_one hn_pos.ne', show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by ring]
        have h2pow : (2 : ℝ) ^ (d + 1) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
          have h := Real.rpow_le_rpow (by positivity) hsmall.le (by positivity : (0 : ℝ) ≤ 1 / 2)
          rwa [← Real.rpow_mul (by norm_num), show 2 * (d + 1) * (1 / 2 : ℝ) = d + 1 by ring] at h
        have hm := mul_le_mul_of_nonneg_left h2pow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(d + 1)))
        rwa [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero] at hm
      have hκS := inv_two_mul_le_homogNum_of_isEpsRestricted hε0 hres hcard_inv
      rw [show (2 * ε)⁻¹ = (n : ℝ) ^ c by
        dsimp [ε]; rw [show 2 * (1 / 2 * (n : ℝ) ^ (-c)) = (n : ℝ) ^ (-c) by ring,
          Real.rpow_neg hn_pos.le, inv_inv]] at hκS
      exact hκS.trans (Nat.cast_le.mpr (G.homogNum_induce_le (S : Set (Fin n))))

/-- Any class satisfying the polynomial Rödl property at exponent $d > 0$ has the Erdős–Hajnal
property (with explicit exponent $(2(d + 1))^{-1}$). -/
theorem hasErdosHajnalProperty_of_polyRodl
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop} {d : ℝ} (hd : 0 < d)
    (hrodl : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n → P G →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ S : Finset (Fin n), (G.induce (S : Set (Fin n))).IsEpsRestricted ε ∧
          ε ^ d * (n : ℝ) ≤ (S.card : ℝ)) :
    HasErdosHajnalProperty P :=
  (hasErdosHajnalProperty_iff_homogNum P).mpr
    ⟨(2 * (d + 1))⁻¹, by positivity, fun n G hn hP ↦
      rpow_inv_two_mul_add_one_le_homogNum_of_polyRodl hn hd (hrodl n G hn hP)⟩

/-- The polynomial Rödl property implies the Erdős–Hajnal property. -/
theorem HasPolyRodl.hasErdosHajnalGraph {H : SimpleGraph W} (hH : HasPolyRodl H) :
    HasErdosHajnalGraph H := by
  obtain ⟨d, hd, hrodl⟩ := hH; exact hasErdosHajnalProperty_of_polyRodl hd hrodl

/-- A graph `H` is **viral** (Nguyen–Scott–Seymour) if there exists $d > 0$ such that for every
graph $G$ on `Fin n` ($n \ge 1$) and every $\varepsilon \in (0, 1/2)$ satisfying
$\mathrm{ind}_H(G) \le (\varepsilon^d n)^{|V(H)|}$, there exists an $\varepsilon$-restricted
subset $S \subseteq \mathrm{Fin}\, n$ with $|S| \ge \varepsilon^d n$. -/
def IsViral (H : SimpleGraph W) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      (G.indCopyCount H : ℝ) ≤ (ε ^ d * (n : ℝ)) ^ (Nat.card W) →
      ∃ S : Finset (Fin n), (G.induce (S : Set (Fin n))).IsEpsRestricted ε ∧
        ε ^ d * (n : ℝ) ≤ (S.card : ℝ)

lemma isViral_def (H : SimpleGraph W) :
    IsViral H ↔
      ∃ d : ℝ, 0 < d ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n →
        ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
          (G.indCopyCount H : ℝ) ≤ (ε ^ d * (n : ℝ)) ^ (Nat.card W) →
          ∃ S : Finset (Fin n), (G.induce (S : Set (Fin n))).IsEpsRestricted ε ∧
            ε ^ d * (n : ℝ) ≤ (S.card : ℝ) := Iff.rfl

private lemma isViral_compl_imp {H : SimpleGraph W} (hH : IsViral H) : IsViral Hᶜ := by
  obtain ⟨d, hd, h⟩ := hH
  refine ⟨d, hd, fun n G hn ε hε0 hε1 hcnt ↦ ?_⟩
  obtain ⟨S, hres, hcard⟩ := h n Gᶜ hn ε hε0 hε1 (by rwa [← indCopyCount_compl, compl_compl])
  exact ⟨S, by rwa [← compl_induce, isEpsRestricted_compl_iff] at hres, hcard⟩

@[simp, grind =]
lemma isViral_compl_iff (H : SimpleGraph W) : IsViral Hᶜ ↔ IsViral H :=
  ⟨fun h ↦ by simpa [compl_compl] using isViral_compl_imp h, isViral_compl_imp⟩

lemma Iso.isViral_iff {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    IsViral H₁ ↔ IsViral H₂ := by
  rw [isViral_def, isViral_def]
  refine exists_congr fun d ↦ and_congr_right fun _ ↦
    forall_congr' fun n ↦ forall_congr' fun G ↦ imp_congr_right fun _ ↦
      forall_congr' fun ε ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [indCopyCount_congr_right G e, Nat.card_congr e.toEquiv]

/-- Every viral finite graph has the polynomial Rödl property. -/
theorem IsViral.hasPolyRodl [Finite W] {H : SimpleGraph W} (hH : IsViral H) : HasPolyRodl H := by
  obtain ⟨d, hd, hviral⟩ := hH
  refine ⟨d, hd, fun n G hn hfree ε hε0 hε1 ↦ hviral n G hn ε hε0 hε1 ?_⟩
  rw [(indCopyCount_eq_zero_iff G H).mpr hfree, Nat.cast_zero]; positivity

/-- Every viral finite graph has the Erdős–Hajnal property. -/
theorem isViral_imp_hasErdosHajnalGraph [Finite W] {H : SimpleGraph W} (hH : IsViral H) :
    HasErdosHajnalGraph H :=
  hH.hasPolyRodl.hasErdosHajnalGraph

end PolyRodlAndVirality

/-! ### 6. Nontrivial Positive and Negative Witnesses -/

section Witnesses

private lemma mul_add_three_lt_two_pow (k : ℕ) : (k + 3) * k < 2 ^ (k + 2) := by
  have hlin : ∀ m : ℕ, 2 * m + 4 ≤ 2 ^ (m + 2) := fun m ↦ by
    induction m with
    | zero => decide
    | succ m ih =>
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 2 ≤ m + 2 by omega)
      rw [pow_succ]; omega
  induction k with
  | zero => decide
  | succ k ih =>
    have := hlin k; have : (k + 1 + 3) * (k + 1) = (k + 3) * k + (2 * k + 4) := by ring
    rw [pow_succ]; omega

private lemma cliqueNum_lt_of_cliqueFree {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hcf : G.CliqueFree r) : G.cliqueNum < r := by
  by_contra hge; push Not at hge
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (hs.2 ▸ hge)
  exact hcf t ⟨hs.1.subset ht_sub, ht_card⟩

private lemma cliqueFree_three_of_forall {V : Type*} {G : SimpleGraph V}
    (h : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c) : G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
  exact h a b c (hs.1 (by simp) (by simp) hab) (hs.1 (by simp) (by simp) hbc)
    (hs.1 (by simp) (by simp) hac)

private lemma homogNum_eq_two_of_cliqueFree_three {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (h1 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (h2 : ∀ a b c : V, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c) : G.homogNum = 2 := by
  apply le_antisymm _ G.two_le_homogNum_of_nontrivial
  have hc1 := cliqueNum_lt_of_cliqueFree (cliqueFree_three_of_forall h1)
  have hc2 := cliqueNum_lt_of_cliqueFree (cliqueFree_three_of_forall h2)
  rw [homogNum_def, ← cliqueNum_compl]; omega

/-- Negative witness for `SimpleGraph.HasErdosHajnalProperty`: the universal class of all finite
graphs does not have the Erdős–Hajnal property (via Erdős's probabilistic diagonal Ramsey lower
bound). -/
theorem not_hasErdosHajnalProperty_univ : ¬ HasErdosHajnalProperty (fun _ ↦ True) := by
  rw [hasErdosHajnalProperty_iff_exists_pow_bound]
  rintro ⟨k, hk⟩
  let r : ℕ := 2 ^ (k + 3)
  have hr3 : 3 ≤ r :=
    le_trans (by decide : 3 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
  have hr_half : r / 2 = 2 ^ (k + 2) := by
    dsimp [r]; rw [show k + 3 = (k + 2) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide)]
  let n : ℕ := 2 ^ (r / 2)
  have hlt := two_pow_div_two_lt_cliqueRamsey hr3
  rw [lt_cliqueRamsey_iff, isEdgeRamsey₂_iff] at hlt; push Not at hlt
  obtain ⟨C, h0, h1⟩ := hlt
  let G : SimpleGraph (Fin n) := C.labelGraph 0
  have hmax_le : max G.indepNum G.cliqueNum ≤ r := by
    have hc1 : G.cliqueNum < r := cliqueNum_lt_of_cliqueFree fun s hs ↦
      not_nonempty_iff.mpr h0 ((not_cliqueFree_iff_top_isContained r).mp fun h ↦ h s hs)
    have hc2 : G.indepNum < r := cliqueNum_compl (G := G) ▸ cliqueNum_lt_of_cliqueFree fun s hs ↦
      not_nonempty_iff.mpr h1 <| TopEdgeLabeling.labelGraph_one_eq_compl C ▸
        (not_cliqueFree_iff_top_isContained r).mp fun h ↦ h s hs
    omega
  have hbound := (hk n G (Nat.one_le_pow _ _ (by decide)) trivial).trans
    (Nat.pow_le_pow_left hmax_le k)
  have hrk_lt : r ^ k < n := by
    dsimp [n, r]; rw [hr_half, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (mul_add_three_lt_two_pow k)
  omega

/-- Sharpness of the non-emptiness hypothesis in virality: an empty graph is never viral, since
$\mathrm{ind}_H(G) = 1 = (\varepsilon^d n)^0$ holds vacuously for every graph `G`. -/
theorem not_isViral_of_isEmpty {W : Type*} [IsEmpty W] (H : SimpleGraph W) : ¬ IsViral H := by
  rintro ⟨d, hd, hviral⟩
  apply not_hasErdosHajnalProperty_univ
  refine hasErdosHajnalProperty_of_polyRodl hd fun n G hn _ ε hε0 hε1 ↦ hviral n G hn ε hε0 hε1 ?_
  have : Unique (H ↪g G) :=
    ⟨⟨⟨Function.Embedding.ofIsEmpty, fun {a} ↦ isEmptyElim a⟩⟩,
      fun _ ↦ by ext a; exact isEmptyElim a⟩
  simp [indCopyCount_def]

/-- Exact homogeneous number of the nontrivial graph `pathGraph 4`: $\kappa(P_4) = 2$. -/
theorem homogNum_pathGraph_four : (pathGraph 4).homogNum = 2 :=
  homogNum_eq_two_of_cliqueFree_three (by decide) (by decide)

/-- Exact homogeneous number of the self-complementary 5-cycle: $\kappa(C_5) = 2$. -/
theorem homogNum_cycleGraph_five : (cycleGraph 5).homogNum = 2 :=
  homogNum_eq_two_of_cliqueFree_three (by decide) (by decide)

/-- Positive witness on `Fin 4`: the edgeless graph on `Fin 4` is `(1/4)`-sparse. -/
theorem isEpsSparse_bot_fin_four : (⊥ : SimpleGraph (Fin 4)).IsEpsSparse (1 / 4) :=
  isEpsSparse_bot (by norm_num)

/-- Negative witness on `Fin 5`: the 5-cycle is not `(1/3)`-restricted, since every vertex has
both degree `2` and co-degree `2`, strictly exceeding `(1/3) * 5`. -/
theorem not_isEpsRestricted_cycleGraph_five : ¬ (cycleGraph 5).IsEpsRestricted (1 / 3) := by
  rw [isEpsRestricted_def, isEpsSparse_iff_degree, isEpsSparse_iff_degree]
  rintro (h | h)
  · have h0 := h 0; rw [show (cycleGraph 5).degree 0 = 2 by decide, Fintype.card_fin] at h0
    norm_num at h0
  · have h0 := h 0; rw [show (cycleGraph 5)ᶜ.degree 0 = 2 by decide, Fintype.card_fin] at h0
    norm_num at h0

/-- The labelled induced copy count of $K_2$ in a finite graph $G$ equals the sum of its vertex
degrees $\sum_v \deg_G(v)$. -/
theorem indCopyCount_top_fin_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] :
    G.indCopyCount (⊤ : SimpleGraph (Fin 2)) = ∑ v : V, G.degree v := by
  let e : ((⊤ : SimpleGraph (Fin 2)) ↪g G) ≃ Σ v : V, G.neighborSet v :=
    { toFun := fun f ↦ ⟨f 0, f 1, f.map_rel_iff'.mpr (by decide)⟩
      invFun := fun p ↦
        { toFun := fun i ↦ if i = 0 then p.1 else p.2.1
          inj' := fun i j hij ↦ by
            have := G.ne_of_adj p.2.2; fin_cases i <;> fin_cases j <;> simp_all
          map_rel_iff' := fun {i j} ↦ by
            fin_cases i <;> fin_cases j <;>
              first | exact iff_of_true p.2.2 (by decide) |
                exact iff_of_true p.2.2.symm (by decide) | simp }
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [indCopyCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun v _ ↦ G.card_neighborSet_eq_degree v

/-- Positive `[Nontrivial]` witness for `SimpleGraph.IsViral`: the complete graph $K_2$ is viral
with exponent $d = 2$. -/
theorem isViral_top_fin_two : IsViral (⊤ : SimpleGraph (Fin 2)) := by
  refine ⟨2, by norm_num, fun n G hn ε hε0 hε1 hcnt ↦ ?_⟩
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcnt' : (∑ v : Fin n, (G.degree v : ℝ)) ≤ ε ^ 4 * (n : ℝ) ^ 2 := by
    rw [indCopyCount_top_fin_two G, Nat.card_fin, Real.rpow_two, mul_pow, ← pow_mul] at hcnt
    norm_num at hcnt; simpa [Nat.cast_sum] using hcnt
  let S := Finset.univ.filter (fun v : Fin n ↦ (G.degree v : ℝ) ≤ 2 * ε ^ 4 * (n : ℝ))
  let B := Finset.univ.filter (fun v : Fin n ↦ 2 * ε ^ 4 * (n : ℝ) < (G.degree v : ℝ))
  have hSB : (S.card : ℝ) + (B.card : ℝ) = (n : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun v : Fin n ↦ (G.degree v : ℝ) ≤ 2 * ε ^ 4 * (n : ℝ))
    exact_mod_cast (by simpa only [Finset.card_univ, Fintype.card_fin, not_le, S, B] using h :
      S.card + B.card = n)
  have hB_lt : (B.card : ℝ) < (n : ℝ) / 2 := by
    by_cases hB : B.Nonempty
    · have hcomb : (B.card : ℝ) * (2 * ε ^ 4 * (n : ℝ)) < ε ^ 4 * (n : ℝ) ^ 2 :=
        lt_of_lt_of_le (by simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_lt_sum_of_nonempty hB fun v hv ↦ (Finset.mem_filter.mp hv).2)
          ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _).trans hcnt')
      have : 0 < 2 * ε ^ 4 * (n : ℝ) := by positivity
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty, Nat.cast_zero]; linarith
  have hS_gt : (n : ℝ) / 2 < (S.card : ℝ) := by linarith
  refine ⟨S, Or.inl fun v ↦ ?_, by
    rw [Real.rpow_two]; nlinarith [show ε ^ 2 ≤ 1 / 2 by nlinarith]⟩
  have hdeg_le : ((G.induce (S : Set (Fin n))).neighborSet v).ncard ≤ G.degree v.1 := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← G.card_neighborSet_eq_degree v.1,
      ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact Set.ncard_le_ncard (by rintro _ ⟨w, hw, rfl⟩; exact hw) (Set.toFinite _)
  have h4ε3 : 4 * ε ^ 3 ≤ 1 := by linarith [pow_le_pow_left₀ hε0.le hε1.le 3]
  rw [show (Nat.card (S : Set (Fin n)) : ℝ) = (S.card : ℝ) by simp]
  calc (((G.induce (S : Set (Fin n))).neighborSet v).ncard : ℝ)
      ≤ (G.degree v.1 : ℝ) := Nat.cast_le.mpr hdeg_le
    _ ≤ 2 * ε ^ 4 * (n : ℝ) := (Finset.mem_filter.mp v.2).2
    _ ≤ 2 * ε ^ 4 * (2 * (S.card : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ ε * (S.card : ℝ) := by nlinarith [mul_nonneg hε0.le (Nat.cast_nonneg (α := ℝ) S.card)]

/-- Positive `[Nontrivial]` witness for `SimpleGraph.IsViral`: the edgeless graph $\overline{K_2}$
is viral. -/
theorem isViral_bot_fin_two : IsViral (⊥ : SimpleGraph (Fin 2)) := by
  rw [← compl_top, isViral_compl_iff]; exact isViral_top_fin_two

end Witnesses

end SimpleGraph
