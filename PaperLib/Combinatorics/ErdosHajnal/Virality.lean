module

public import PaperLib.Combinatorics.ErdosHajnal.Basic

import PaperLib.Combinatorics.ErdosHajnal.KleitmanWinston

/-!
# Virality and the Polynomial Rödl Property

This file formalizes the Bucić–Fox–Pham equivalence between the Erdős–Hajnal property, the
polynomial Rödl property, and virality (Nguyen–Scott–Seymour) for finite families of nonempty
finite graphs and for single nonempty finite graphs.

Together with `PaperLib.Combinatorics.ErdosHajnal.Rodl` (`thm:eh_rodl`) and
`PaperLib.Combinatorics.ErdosHajnal.KleitmanWinston` (`lem:eh_kleitman_winston`), this
completes Subsection 2 (`subsec:eh_virality`).
The nonemptiness hypothesis `[∀ i, Nonempty (W i)]` matching `thm:eh_viral_iff_poly_rodl` is sharp
(`SimpleGraph.hasErdosHajnalGraph_of_isEmpty`, `SimpleGraph.hasPolyRodl_of_isEmpty`,
`SimpleGraph.not_isViral_of_isEmpty`); in the proof of `HasErdosHajnalFamily.isViralFamily`,
clamping the Erdős–Hajnal exponent to `c := min c₀ 1` handles $K_1$ uniformly.

## Main declarations

- `SimpleGraph.HasErdosHajnalFamily`: the Erdős–Hajnal property for a family of forbidden induced
  subgraphs.
- `SimpleGraph.HasPolyRodlFamily`: the polynomial Rödl property for a family of forbidden induced
  subgraphs.
- `SimpleGraph.IsViralFamily`: virality (Nguyen–Scott–Seymour) for a family of forbidden induced
  subgraphs.
- `SimpleGraph.hasErdosHajnalFamily_congr`, `SimpleGraph.hasPolyRodlFamily_congr`,
  `SimpleGraph.isViralFamily_congr`: family isomorphism invariance.
- `SimpleGraph.IsViralFamily.hasPolyRodlFamily`,
  `SimpleGraph.HasPolyRodlFamily.hasErdosHajnalFamily`: direct implications for families.
- `SimpleGraph.HasErdosHajnalFamily.isViralFamily`: the Bucić–Fox–Pham converse proving that every
  finite family of nonempty finite graphs with the Erdős–Hajnal property is viral, via the
  Kleitman–Winston container bound and double counting over $s$-vertex subsets.
- `SimpleGraph.hasErdosHajnalFamily_iff_hasPolyRodlFamily`,
  `SimpleGraph.hasPolyRodlFamily_iff_isViralFamily`,
  `SimpleGraph.hasErdosHajnalFamily_iff_isViralFamily`: the full three-way equivalence for finite
  families of nonempty finite graphs.
- `SimpleGraph.hasErdosHajnalGraph_iff_hasPolyRodl`, `SimpleGraph.hasPolyRodl_iff_isViral`,
  `SimpleGraph.hasErdosHajnalGraph_iff_isViral`: single-graph equivalence
  (`thm:eh_viral_iff_poly_rodl`).
- `SimpleGraph.hasPolyRodl_pathGraph_four`, `SimpleGraph.isViral_pathGraph_four`: corollaries for
  $P_4$, together with positive/negative `[Nontrivial]` witnesses and sharpness witnesses for
  `[Nonempty W₀]`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Family-Level Erdős–Hajnal, Polynomial Rödl, and Virality -/

section FamilyDefs

variable {ι : Type*} {W : ι → Type*}

/-- A family `F` of graphs satisfies the **Erdős–Hajnal property** if the class of finite graphs
forbidding every `F i` as an induced subgraph satisfies `SimpleGraph.HasErdosHajnalProperty`. -/
def HasErdosHajnalFamily (F : ∀ i : ι, SimpleGraph (W i)) : Prop :=
  HasErdosHajnalProperty (fun G ↦ ∀ i, G.IsInducedSubgraphFree (F i))

lemma hasErdosHajnalFamily_def (F : ∀ i : ι, SimpleGraph (W i)) :
    HasErdosHajnalFamily F ↔
      HasErdosHajnalProperty (fun G ↦ ∀ i, G.IsInducedSubgraphFree (F i)) := Iff.rfl

/-- A family `F` of graphs satisfies the **polynomial Rödl property** if there exists $d > 0$ such
that for every graph $G$ on `Fin n` ($n \ge 1$) forbidding every `F i` as an induced subgraph and
every $\varepsilon \in (0, 1/2)$, there exists an $\varepsilon$-restricted subset
$S \subseteq \mathrm{Fin}\, n$ with $|S| \ge \varepsilon^d n$. -/
def HasPolyRodlFamily (F : ∀ i : ι, SimpleGraph (W i)) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n →
    (∀ i, G.IsInducedSubgraphFree (F i)) → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ S : Finset (Fin n), (G.induce (S : Set (Fin n))).IsEpsRestricted ε ∧
        ε ^ d * (n : ℝ) ≤ (S.card : ℝ)

lemma hasPolyRodlFamily_def (F : ∀ i : ι, SimpleGraph (W i)) :
    HasPolyRodlFamily F ↔
      ∃ d : ℝ, 0 < d ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n →
        (∀ i, G.IsInducedSubgraphFree (F i)) → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
          ∃ S : Finset (Fin n), (G.induce (S : Set (Fin n))).IsEpsRestricted ε ∧
            ε ^ d * (n : ℝ) ≤ (S.card : ℝ) := Iff.rfl

/-- A family `F` of graphs is **viral** (Nguyen–Scott–Seymour) if there exists $d > 0$ such that
for every graph $G$ on `Fin n` ($n \ge 1$) and every $\varepsilon \in (0, 1/2)$ satisfying
$\mathrm{ind}_{F_i}(G) \le (\varepsilon^d n)^{|V(F_i)|}$ for all `i`, there exists an
$\varepsilon$-restricted subset $S \subseteq \mathrm{Fin}\, n$ with $|S| \ge \varepsilon^d n$. -/
def IsViralFamily (F : ∀ i : ι, SimpleGraph (W i)) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      (∀ i, (G.indCopyCount (F i) : ℝ) ≤ (ε ^ d * (n : ℝ)) ^ (Nat.card (W i))) →
      ∃ S : Finset (Fin n), (G.induce (S : Set (Fin n))).IsEpsRestricted ε ∧
        ε ^ d * (n : ℝ) ≤ (S.card : ℝ)

lemma isViralFamily_def (F : ∀ i : ι, SimpleGraph (W i)) :
    IsViralFamily F ↔
      ∃ d : ℝ, 0 < d ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n →
        ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
          (∀ i, (G.indCopyCount (F i) : ℝ) ≤ (ε ^ d * (n : ℝ)) ^ (Nat.card (W i))) →
          ∃ S : Finset (Fin n), (G.induce (S : Set (Fin n))).IsEpsRestricted ε ∧
            ε ^ d * (n : ℝ) ≤ (S.card : ℝ) := Iff.rfl

@[simp]
lemma hasErdosHajnalFamily_compl_iff (F : ∀ i : ι, SimpleGraph (W i)) :
    HasErdosHajnalFamily (fun i ↦ (F i)ᶜ) ↔ HasErdosHajnalFamily F := by
  rw [hasErdosHajnalFamily_def, hasErdosHajnalFamily_def, ← hasErdosHajnalProperty_compl_iff]
  apply iff_of_eq; congr 1; funext n G
  exact propext (forall_congr' fun i ↦ isInducedSubgraphFree_compl_iff G (F i))

private lemma hasPolyRodlFamily_compl_imp {F : ∀ i : ι, SimpleGraph (W i)}
    (hF : HasPolyRodlFamily F) : HasPolyRodlFamily (fun i ↦ (F i)ᶜ) := by
  obtain ⟨d, hd, h⟩ := hF
  refine ⟨d, hd, fun n G hn hfree ε hε0 hε1 ↦ ?_⟩
  obtain ⟨S, hres, hcard⟩ := h n Gᶜ hn
    (fun i ↦ by have hi := hfree i; rwa [← isInducedSubgraphFree_compl_iff, compl_compl] at hi)
    ε hε0 hε1
  exact ⟨S, by rwa [← compl_induce, isEpsRestricted_compl_iff] at hres, hcard⟩

@[simp]
lemma hasPolyRodlFamily_compl_iff (F : ∀ i : ι, SimpleGraph (W i)) :
    HasPolyRodlFamily (fun i ↦ (F i)ᶜ) ↔ HasPolyRodlFamily F :=
  ⟨fun h ↦ by simpa only [compl_compl] using hasPolyRodlFamily_compl_imp h,
    hasPolyRodlFamily_compl_imp⟩

private lemma isViralFamily_compl_imp {F : ∀ i : ι, SimpleGraph (W i)}
    (hF : IsViralFamily F) : IsViralFamily (fun i ↦ (F i)ᶜ) := by
  obtain ⟨d, hd, h⟩ := hF
  refine ⟨d, hd, fun n G hn ε hε0 hε1 hcnt ↦ ?_⟩
  obtain ⟨S, hres, hcard⟩ := h n Gᶜ hn ε hε0 hε1
    (fun i ↦ by have hi := hcnt i; rwa [← indCopyCount_compl, compl_compl] at hi)
  exact ⟨S, by rwa [← compl_induce, isEpsRestricted_compl_iff] at hres, hcard⟩

@[simp]
lemma isViralFamily_compl_iff (F : ∀ i : ι, SimpleGraph (W i)) :
    IsViralFamily (fun i ↦ (F i)ᶜ) ↔ IsViralFamily F :=
  ⟨fun h ↦ by simpa only [compl_compl] using isViralFamily_compl_imp h, isViralFamily_compl_imp⟩

/-- The family Erdős–Hajnal property is invariant under reindexing and member isomorphism. -/
lemma hasErdosHajnalFamily_congr {ι₁ ι₂ : Type*} {W₁ : ι₁ → Type*} {W₂ : ι₂ → Type*}
    {F₁ : ∀ i : ι₁, SimpleGraph (W₁ i)} {F₂ : ∀ j : ι₂, SimpleGraph (W₂ j)}
    (e : ι₁ ≃ ι₂) (he : ∀ i, F₁ i ≃g F₂ (e i)) :
    HasErdosHajnalFamily F₁ ↔ HasErdosHajnalFamily F₂ := by
  rw [hasErdosHajnalFamily_def, hasErdosHajnalFamily_def]
  apply iff_of_eq; congr 1; funext n G
  exact propext ⟨fun h j ↦ by
      obtain ⟨i, rfl⟩ := e.surjective j
      exact ((he i).isInducedSubgraphFree_iff_right G).mp (h i),
    fun h i ↦ ((he i).isInducedSubgraphFree_iff_right G).mpr (h (e i))⟩

/-- The family polynomial Rödl property is invariant under reindexing and member isomorphism. -/
lemma hasPolyRodlFamily_congr {ι₁ ι₂ : Type*} {W₁ : ι₁ → Type*} {W₂ : ι₂ → Type*}
    {F₁ : ∀ i : ι₁, SimpleGraph (W₁ i)} {F₂ : ∀ j : ι₂, SimpleGraph (W₂ j)}
    (e : ι₁ ≃ ι₂) (he : ∀ i, F₁ i ≃g F₂ (e i)) :
    HasPolyRodlFamily F₁ ↔ HasPolyRodlFamily F₂ := by
  rw [hasPolyRodlFamily_def, hasPolyRodlFamily_def]
  refine exists_congr fun d ↦ and_congr_right fun _ ↦
    forall_congr' fun n ↦ forall_congr' fun G ↦ imp_congr_right fun _ ↦ imp_congr_left ?_
  exact ⟨fun h j ↦ by
      obtain ⟨i, rfl⟩ := e.surjective j
      exact ((he i).isInducedSubgraphFree_iff_right G).mp (h i),
    fun h i ↦ ((he i).isInducedSubgraphFree_iff_right G).mpr (h (e i))⟩

/-- Family virality is invariant under reindexing and member isomorphism. -/
lemma isViralFamily_congr {ι₁ ι₂ : Type*} {W₁ : ι₁ → Type*} {W₂ : ι₂ → Type*}
    {F₁ : ∀ i : ι₁, SimpleGraph (W₁ i)} {F₂ : ∀ j : ι₂, SimpleGraph (W₂ j)}
    (e : ι₁ ≃ ι₂) (he : ∀ i, F₁ i ≃g F₂ (e i)) :
    IsViralFamily F₁ ↔ IsViralFamily F₂ := by
  rw [isViralFamily_def, isViralFamily_def]
  refine exists_congr fun d ↦ and_congr_right fun _ ↦
    forall_congr' fun n ↦ forall_congr' fun G ↦ imp_congr_right fun _ ↦
      forall_congr' fun ε ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_left ?_
  exact ⟨fun h j ↦ by
      obtain ⟨i, rfl⟩ := e.surjective j
      have hi := h i
      rwa [indCopyCount_congr_right G (he i), Nat.card_congr (he i).toEquiv] at hi,
    fun h i ↦ by
      have hj := h (e i)
      rwa [← indCopyCount_congr_right G (he i), ← Nat.card_congr (he i).toEquiv] at hj⟩

lemma hasErdosHajnalFamily_unique_iff [Unique ι] (F : ∀ i : ι, SimpleGraph (W i)) :
    HasErdosHajnalFamily F ↔ HasErdosHajnalGraph (F default) := by
  rw [hasErdosHajnalFamily_def, hasErdosHajnalGraph_def]
  apply iff_of_eq; congr 1; funext n G
  exact propext ⟨fun h ↦ h default, fun h i ↦ Unique.eq_default i ▸ h⟩

lemma hasPolyRodlFamily_unique_iff [Unique ι] (F : ∀ i : ι, SimpleGraph (W i)) :
    HasPolyRodlFamily F ↔ HasPolyRodl (F default) := by
  rw [hasPolyRodlFamily_def, hasPolyRodl_def]
  refine exists_congr fun d ↦ and_congr_right fun _ ↦
    forall_congr' fun n ↦ forall_congr' fun G ↦ imp_congr_right fun _ ↦ ?_
  exact imp_congr_left ⟨fun h ↦ h default, fun h i ↦ Unique.eq_default i ▸ h⟩

lemma isViralFamily_unique_iff [Unique ι] (F : ∀ i : ι, SimpleGraph (W i)) :
    IsViralFamily F ↔ IsViral (F default) := by
  rw [isViralFamily_def, isViral_def]
  refine exists_congr fun d ↦ and_congr_right fun _ ↦
    forall_congr' fun n ↦ forall_congr' fun G ↦ imp_congr_right fun _ ↦
      forall_congr' fun ε ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  exact imp_congr_left ⟨fun h ↦ h default, fun h i ↦ Unique.eq_default i ▸ h⟩

lemma HasErdosHajnalFamily.of_mem {F : ∀ i : ι, SimpleGraph (W i)} {i₀ : ι}
    (h : HasErdosHajnalGraph (F i₀)) : HasErdosHajnalFamily F := h.mono fun _ _ _ hfree ↦ hfree i₀

lemma HasPolyRodlFamily.of_mem {F : ∀ i : ι, SimpleGraph (W i)} {i₀ : ι}
    (h : HasPolyRodl (F i₀)) : HasPolyRodlFamily F := by
  obtain ⟨d, hd, hrodl⟩ := h; exact ⟨d, hd, fun n G hn hfree ↦ hrodl n G hn (hfree i₀)⟩

lemma IsViralFamily.of_mem {F : ∀ i : ι, SimpleGraph (W i)} {i₀ : ι}
    (h : IsViral (F i₀)) : IsViralFamily F := by
  obtain ⟨d, hd, hviral⟩ := h
  exact ⟨d, hd, fun n G hn ε hε0 hε1 hcnt ↦ hviral n G hn ε hε0 hε1 (hcnt i₀)⟩

/-- Every viral family of finite graphs has the polynomial Rödl property. -/
theorem IsViralFamily.hasPolyRodlFamily [∀ i, Finite (W i)] {F : ∀ i : ι, SimpleGraph (W i)}
    (hF : IsViralFamily F) : HasPolyRodlFamily F := by
  obtain ⟨d, hd, hviral⟩ := hF
  refine ⟨d, hd, fun n G hn hfree ε hε0 hε1 ↦ hviral n G hn ε hε0 hε1 fun i ↦ ?_⟩
  rw [(indCopyCount_eq_zero_iff G (F i)).mpr (hfree i), Nat.cast_zero]; positivity

/-- Every family of graphs with the polynomial Rödl property has the Erdős–Hajnal property
(with explicit exponent $(2(d + 1))^{-1}$ via `hasErdosHajnalProperty_of_polyRodl`). -/
theorem HasPolyRodlFamily.hasErdosHajnalFamily {F : ∀ i : ι, SimpleGraph (W i)}
    (hF : HasPolyRodlFamily F) : HasErdosHajnalFamily F := by
  obtain ⟨d, hd, hrodl⟩ := hF; exact hasErdosHajnalProperty_of_polyRodl hd hrodl

/-- An empty family forbids nothing, hence fails the Erdős–Hajnal property. -/
theorem not_hasErdosHajnalFamily_of_isEmpty [IsEmpty ι] (F : ∀ i : ι, SimpleGraph (W i)) :
    ¬ HasErdosHajnalFamily F := fun h ↦
  not_hasErdosHajnalProperty_univ (h.mono fun _ _ _ _ i ↦ isEmptyElim i)

end FamilyDefs

/-! ### 2. Bucić–Fox–Pham Converse via Kleitman–Winston Containers -/

section BucicFoxPham

private lemma choose_le_pow (a b : ℕ) : a.choose b ≤ a ^ b := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow a b)

private lemma choose_sub_mul_pow_le (r : ℕ) :
    ∀ {a b : ℕ}, r ≤ b → b ≤ a → (a - r).choose (b - r) * a ^ r ≤ a.choose b * b ^ r := by
  induction r with
  | zero => intro _ _ _ _; simp
  | succ r ih =>
    intro a b hrb hba
    let a' := a - r
    let b' := b - r
    have ha'_pos : 1 ≤ a' := by dsimp [a']; omega
    have hb'_pos : 1 ≤ b' := by dsimp [b']; omega
    have hstep1 : (a' - 1).choose (b' - 1) * a' = a'.choose b' * b' := by
      have h := Nat.add_one_mul_choose_eq (a' - 1) (b' - 1)
      rw [Nat.sub_add_cancel ha'_pos, Nat.sub_add_cancel hb'_pos] at h; linarith
    have hba' : b' * a ≤ b * a' := by
      dsimp [a', b']
      rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm b r]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left r hba) (b * a)
    have hstep3 : (a' - 1).choose (b' - 1) * a ≤ a'.choose b' * b :=
      Nat.le_of_mul_le_mul_right (by
        calc ((a' - 1).choose (b' - 1) * a) * a'
            = ((a' - 1).choose (b' - 1) * a') * a := by ring
          _ = a'.choose b' * (b' * a) := by rw [hstep1]; ring
          _ ≤ a'.choose b' * (b * a') := Nat.mul_le_mul_left _ hba'
          _ = (a'.choose b' * b) * a' := by ring) (by omega)
    rw [show a - (r + 1) = a' - 1 by dsimp [a']; omega,
      show b - (r + 1) = b' - 1 by dsimp [b']; omega, pow_succ, pow_succ]
    calc (a' - 1).choose (b' - 1) * (a ^ r * a)
        = ((a' - 1).choose (b' - 1) * a) * a ^ r := by ring
      _ ≤ (a'.choose b' * b) * a ^ r := Nat.mul_le_mul_right _ hstep3
      _ = (a'.choose b' * a ^ r) * b := by ring
      _ ≤ (a.choose b * b ^ r) * b := Nat.mul_le_mul_right _ (ih (by omega) hba)
      _ = a.choose b * (b ^ r * b) := by ring

private noncomputable def supersetFinsets {V : Type*} [Fintype V] (s : ℕ) (A : Finset V) :
    Finset (Finset V) := by
  classical
  exact ((Finset.univ : Finset V).powersetCard s).filter (fun X ↦ A ⊆ X)

private noncomputable def homogSubsets {n : ℕ} (G : SimpleGraph (Fin n)) (s k : ℕ) :
    Finset (Finset (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (Fin n)).powersetCard s).filter
    (fun X ↦ k ≤ (G.induce (X : Set (Fin n))).homogNum)

private noncomputable def copySubsets {n : ℕ} (G : SimpleGraph (Fin n)) {W₀ : Type*}
    (H : SimpleGraph W₀) (s : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (Fin n)).powersetCard s).filter
    (fun X ↦ H ⊴ G.induce (X : Set (Fin n)))

private lemma card_supersetFinsets {V : Type*} [Fintype V] (A : Finset V) {s : ℕ}
    (hAs : A.card ≤ s) :
    (supersetFinsets s A).card = (Fintype.card V - A.card).choose (s - A.card) := by
  classical
  have hc : (Finset.univ \ A).card = Fintype.card V - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
  rw [← hc, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun X _ ↦ X \ A) (fun X hX ↦ ?_) (fun X₁ hX₁ X₂ hX₂ heq ↦ ?_)
    (fun T hT ↦ ?_)
  · simp only [supersetFinsets, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at hX ⊢
    exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ X) Finset.Subset.rfl, by
      rw [Finset.card_sdiff_of_subset hX.2, hX.1]⟩
  · simp only [supersetFinsets, Finset.mem_filter] at hX₁ hX₂
    rw [← Finset.sdiff_union_of_subset hX₁.2, heq, Finset.sdiff_union_of_subset hX₂.2]
  · simp only [Finset.mem_powersetCard] at hT
    have hdisj : Disjoint T A := Disjoint.mono_left hT.1 Finset.sdiff_disjoint
    refine ⟨T ∪ A, ?_, Finset.union_sdiff_cancel_right hdisj⟩
    simp only [supersetFinsets, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    exact ⟨by rw [Finset.card_union_of_disjoint hdisj, hT.2]; omega, Finset.subset_union_right⟩

private lemma four_mul_lt_four_pow {k : ℕ} (hk : 2 ≤ k) : 4 * k < 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h4 : 4 ≤ 4 ^ k := le_trans (by decide : 4 ≤ 4 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
    rw [pow_succ]; omega

private lemma exists_viral_exponent {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {t M : ℕ}
    (ht : 1 ≤ t) (hM : 1 ≤ M) :
    ∃ d : ℝ, 8 / c + 8 ≤ d ∧ (M : ℝ) ^ c ≤ 4 * d ∧
      4 * (t : ℝ) * (4 * d) ^ (1 / c) ≤ (2 : ℝ) ^ (d / 4) := by
  let q : ℕ := Nat.ceil (1 / c)
  have hq_ge : 1 / c ≤ (q : ℝ) := Nat.le_ceil (1 / c)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := 4 * (t : ℝ) * (4 : ℝ) ^ q * ((q + 1).factorial : ℝ) /
    (Real.log 2 / 4) ^ (q + 1)
  let d : ℝ := max (8 / c + 8) (max (M : ℝ) C)
  have hd_ge1 : 8 / c + 8 ≤ d := le_max_left _ _
  have hd_geM : (M : ℝ) ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have hd_geC : C ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_ge1
  have hd_ge8 : (8 : ℝ) ≤ d := by linarith [div_pos (by norm_num : (0 : ℝ) < 8) hc0]
  have h4d_ge1 : (1 : ℝ) ≤ 4 * d := by linarith
  refine ⟨d, hd_ge1, ?_, ?_⟩
  · have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    calc (M : ℝ) ^ c ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 hc1
      _ = (M : ℝ) := Real.rpow_one _
      _ ≤ 4 * d := by linarith
  · have hpow_le : (4 * d) ^ (1 / c) ≤ (4 : ℝ) ^ q * d ^ q := by
      calc (4 * d) ^ (1 / c)
          ≤ (4 * d) ^ (q : ℝ) := Real.rpow_le_rpow_of_exponent_le h4d_ge1 hq_ge
        _ = (4 * d) ^ q := Real.rpow_natCast _ q
        _ = (4 : ℝ) ^ q * d ^ q := mul_pow _ _ q
    have hexp_ge :
        (d * (Real.log 2 / 4)) ^ (q + 1) / ((q + 1).factorial : ℝ) ≤ (2 : ℝ) ^ (d / 4) := by
      rw [Real.rpow_def_of_pos two_pos]
      simpa [show Real.log 2 * (d / 4) = d * (Real.log 2 / 4) by ring] using
        Real.pow_div_factorial_le_exp (x := d * (Real.log 2 / 4)) (by positivity) (q + 1)
    have hcoeff : 4 * (t : ℝ) * (4 : ℝ) ^ q ≤
        d * (Real.log 2 / 4) ^ (q + 1) / ((q + 1).factorial : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hd_geC (by positivity : 0 ≤ (Real.log 2 / 4) ^ (q + 1))
      dsimp [C] at h1
      rwa [div_mul_cancel₀ _ (by positivity)] at h1
    calc 4 * (t : ℝ) * (4 * d) ^ (1 / c)
        ≤ 4 * (t : ℝ) * ((4 : ℝ) ^ q * d ^ q) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (4 * (t : ℝ) * (4 : ℝ) ^ q) * d ^ q := by ring
      _ ≤ (d * (Real.log 2 / 4) ^ (q + 1) / ((q + 1).factorial : ℝ)) * d ^ q :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (d * (Real.log 2 / 4)) ^ (q + 1) / ((q + 1).factorial : ℝ) := by
          rw [mul_pow, pow_succ']; ring
      _ ≤ (2 : ℝ) ^ (d / 4) := hexp_ge

private lemma card_homogSubsets_nat_bound {n : ℕ} (G : SimpleGraph (Fin n)) {s k : ℕ}
    (hks : k ≤ s) (hsn : s ≤ n) :
    (homogSubsets G s k).card * n ^ k ≤
      (G.nIndepSetCount k + Gᶜ.nIndepSetCount k) * (n.choose s * s ^ k) := by
  classical
  have hsub : homogSubsets G s k ⊆ (G.indepSetFinset k ∪ Gᶜ.indepSetFinset k).biUnion
      (supersetFinsets s) := by
    intro X hX
    simp only [homogSubsets, Finset.mem_filter] at hX
    have hpush : ∀ (J : SimpleGraph (Fin n)), k ≤ (J.induce (X : Set (Fin n))).indepNum →
        ∃ K : Finset (Fin n), J.IsNIndepSet k K ∧ K ⊆ X := fun J hind ↦ by
      obtain ⟨K', hK'⟩ := (J.induce (X : Set (Fin n))).exists_isNIndepSet_indepNum
      obtain ⟨K₀, hK₀, hK₀c⟩ := Finset.exists_subset_card_eq (hK'.2 ▸ hind)
      refine ⟨K₀.map ⟨Subtype.val, Subtype.val_injective⟩,
        ⟨fun a ha b hb hab hadj ↦ ?_, by simpa using hK₀c⟩, fun x hx ↦ ?_⟩
      · rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
        exact hK'.1 (hK₀ ha') (hK₀ hb') (fun h ↦ hab (congrArg Subtype.val h)) hadj
      · rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
    have hmax := hX.2; rw [homogNum_def] at hmax
    rcases le_max_iff.mp hmax with hind | hcl
    · obtain ⟨K, hKm, hKX⟩ := hpush G hind
      exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_union_left _ (mem_indepSetFinset_iff.mpr hKm),
        by simp only [supersetFinsets, Finset.mem_filter]; exact ⟨hX.1, hKX⟩⟩
    · rw [← indepNum_compl, compl_induce] at hcl
      obtain ⟨K, hKm, hKX⟩ := hpush Gᶜ hcl
      exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_union_right _ (mem_indepSetFinset_iff.mpr hKm),
        by simp only [supersetFinsets, Finset.mem_filter]; exact ⟨hX.1, hKX⟩⟩
  have h1 : (homogSubsets G s k).card ≤
      (G.nIndepSetCount k + Gᶜ.nIndepSetCount k) * (n - k).choose (s - k) := by
    calc (homogSubsets G s k).card
        ≤ ∑ K ∈ G.indepSetFinset k ∪ Gᶜ.indepSetFinset k, (supersetFinsets s K).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = ∑ _K ∈ G.indepSetFinset k ∪ Gᶜ.indepSetFinset k, (n - k).choose (s - k) := by
          refine Finset.sum_congr rfl fun K hK ↦ ?_
          have hKc : K.card = k := by
            rcases Finset.mem_union.mp hK with h | h <;>
              exact (mem_indepSetFinset_iff.mp h).card_eq
          simpa [hKc, Fintype.card_fin] using card_supersetFinsets K (hKc ▸ hks)
      _ = (G.indepSetFinset k ∪ Gᶜ.indepSetFinset k).card * (n - k).choose (s - k) := by simp
      _ ≤ (G.nIndepSetCount k + Gᶜ.nIndepSetCount k) * (n - k).choose (s - k) := by
          rw [indepSetCount_eq_card_indepSetFinset, indepSetCount_eq_card_indepSetFinset]
          exact Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
  calc (homogSubsets G s k).card * n ^ k
      ≤ ((G.nIndepSetCount k + Gᶜ.nIndepSetCount k) * (n - k).choose (s - k)) * n ^ k :=
        Nat.mul_le_mul_right _ h1
    _ = (G.nIndepSetCount k + Gᶜ.nIndepSetCount k) * ((n - k).choose (s - k) * n ^ k) := by ring
    _ ≤ (G.nIndepSetCount k + Gᶜ.nIndepSetCount k) * (n.choose s * s ^ k) :=
        Nat.mul_le_mul_left _ (choose_sub_mul_pow_le k hks hsn)

private lemma card_homogSubsets_lt_half {n : ℕ} (G : SimpleGraph (Fin n))
    {m r s k : ℕ} {ε d : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hmn : (m : ℝ) < 2 * ε ^ d * (n : ℝ)) (h2εd : 2 * ε ^ d < 1)
    (h2rk : 2 * r ≤ k) (hk3 : 3 ≤ k) (hks : k ≤ s) (hsn : s ≤ n)
    (hs_bound : (s : ℝ) * (2 * ε ^ d) ^ (1 / 2 : ℝ) ≤ ε ^ 2)
    (hiG : G.nIndepSetCount k ≤ ∑ j ∈ Finset.range (min r k + 1), n.choose j * m.choose (k - j))
    (hiGc : Gᶜ.nIndepSetCount k ≤ ∑ j ∈ Finset.range (min r k + 1), n.choose j * m.choose (k - j)) :
    ((homogSubsets G s k).card : ℝ) < (n.choose s : ℝ) / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsum_bound : ((G.nIndepSetCount k + Gᶜ.nIndepSetCount k : ℕ) : ℝ) * (s : ℝ) ^ k <
      (n : ℝ) ^ k / 2 := by
    have hmin : min r k = r := Nat.min_eq_left (by omega)
    have hkw : ((G.nIndepSetCount k + Gᶜ.nIndepSetCount k : ℕ) : ℝ) ≤
        2 * ∑ j ∈ Finset.range (r + 1), (n : ℝ) ^ j * (m : ℝ) ^ (k - j) := by
      have hnat : G.nIndepSetCount k + Gᶜ.nIndepSetCount k ≤
          2 * ∑ j ∈ Finset.range (r + 1), n ^ j * m ^ (k - j) := by
        rw [hmin] at hiG hiGc
        have hle := Finset.sum_le_sum (s := Finset.range (r + 1))
          (fun j _ ↦ Nat.mul_le_mul (choose_le_pow n j) (choose_le_pow m (k - j)))
        omega
      exact_mod_cast hnat
    have hterm : ∀ j ∈ Finset.range (r + 1),
        (n : ℝ) ^ j * (m : ℝ) ^ (k - j) * (s : ℝ) ^ k ≤
          ((s : ℝ) * (2 * ε ^ d) ^ (1 / 2 : ℝ)) ^ k * (n : ℝ) ^ k := fun j hj ↦ by
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjk : j ≤ k := by omega
      have hmn_div : (m : ℝ) / (n : ℝ) ≤ 2 * ε ^ d := (div_le_iff₀ hn_pos).mpr hmn.le
      have h2ε_pos : 0 < 2 * ε ^ d := by positivity
      have hpow1 : ((m : ℝ) / (n : ℝ)) ^ (k - j) ≤ (2 * ε ^ d) ^ (k - r) :=
        (pow_le_pow_left₀ (by positivity) hmn_div (k - j)).trans
          (pow_le_pow_of_le_one h2ε_pos.le h2εd.le (by omega))
      have hpow2 : (2 * ε ^ d) ^ (k - r) ≤ ((2 * ε ^ d) ^ (1 / 2 : ℝ)) ^ k := by
        rw [← Real.rpow_natCast (2 * ε ^ d), ← Real.rpow_natCast ((2 * ε ^ d) ^ (1 / 2 : ℝ)),
          ← Real.rpow_mul h2ε_pos.le]
        refine Real.rpow_le_rpow_of_exponent_ge h2ε_pos h2εd.le ?_
        have : 2 * (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2rk
        rw [Nat.cast_sub (by omega : r ≤ k)]; linarith
      have hsplit : (n : ℝ) ^ j * (m : ℝ) ^ (k - j) =
          ((m : ℝ) / (n : ℝ)) ^ (k - j) * (n : ℝ) ^ k := by
        rw [div_pow, div_mul_eq_mul_div,
          show (n : ℝ) ^ k = (n : ℝ) ^ j * (n : ℝ) ^ (k - j) by
            rw [← pow_add, Nat.add_sub_of_le hjk]]
        field_simp [hn_pos.ne']
      rw [hsplit, mul_pow]
      have := mul_le_mul_of_nonneg_right (hpow1.trans hpow2)
        (by positivity : 0 ≤ (s : ℝ) ^ k * (n : ℝ) ^ k)
      linarith
    have h4k : (4 : ℝ) * (k : ℝ) < (4 : ℝ) ^ k := by exact_mod_cast four_mul_lt_four_pow (by omega)
    have hε2k : ε ^ (2 * k) < (1 / 4 : ℝ) ^ k := by
      rw [pow_mul]
      exact pow_lt_pow_left₀ (by nlinarith) (by positivity) (by omega)
    have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ k)
    calc ((G.nIndepSetCount k + Gᶜ.nIndepSetCount k : ℕ) : ℝ) * (s : ℝ) ^ k
        ≤ (2 * ∑ j ∈ Finset.range (r + 1), (n : ℝ) ^ j * (m : ℝ) ^ (k - j)) * (s : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hkw (by positivity)
      _ = 2 * ∑ j ∈ Finset.range (r + 1), (n : ℝ) ^ j * (m : ℝ) ^ (k - j) * (s : ℝ) ^ k := by
          rw [mul_assoc, Finset.sum_mul]
      _ ≤ 2 * ∑ _j ∈ Finset.range (r + 1),
            ((s : ℝ) * (2 * ε ^ d) ^ (1 / 2 : ℝ)) ^ k * (n : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
      _ = 2 * ((r + 1 : ℕ) : ℝ) * ((s : ℝ) * (2 * ε ^ d) ^ (1 / 2 : ℝ)) ^ k * (n : ℝ) ^ k := by
          simp [mul_assoc]
      _ ≤ 2 * (k : ℝ) * (ε ^ 2) ^ k * (n : ℝ) ^ k := by
          have h1 := pow_le_pow_left₀ (by positivity) hs_bound k
          have h2 : 2 * ((r + 1 : ℕ) : ℝ) * ((s : ℝ) * (2 * ε ^ d) ^ (1 / 2 : ℝ)) ^ k ≤
              2 * (k : ℝ) * (ε ^ 2) ^ k :=
            mul_le_mul (by linarith) h1 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 * (k : ℝ) * ε ^ (2 * k) * (n : ℝ) ^ k := by rw [← pow_mul]
      _ < 2 * (k : ℝ) * (1 / 4 : ℝ) ^ k * (n : ℝ) ^ k := by gcongr
      _ < (n : ℝ) ^ k / 2 := by
          have hfrac : 2 * (k : ℝ) * (1 / 4 : ℝ) ^ k < 1 / 2 := by
            rw [one_div, inv_pow, mul_inv_lt_iff₀ (by positivity)]; linarith
          nlinarith [pow_pos hn_pos k]
  have hBad_r : ((homogSubsets G s k).card : ℝ) * (n : ℝ) ^ k ≤
      ((G.nIndepSetCount k + Gᶜ.nIndepSetCount k : ℕ) : ℝ) * (s : ℝ) ^ k * (n.choose s : ℝ) := by
    have h : ((homogSubsets G s k).card : ℝ) * (n : ℝ) ^ k ≤
        ((G.nIndepSetCount k + Gᶜ.nIndepSetCount k : ℕ) : ℝ) *
          ((n.choose s : ℝ) * (s : ℝ) ^ k) := by
      exact_mod_cast card_homogSubsets_nat_bound G hks hsn
    linarith
  have hchoose_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsn
  refine lt_of_mul_lt_mul_right (a := (n : ℝ) ^ k) ?_ (by positivity)
  calc ((homogSubsets G s k).card : ℝ) * (n : ℝ) ^ k
      ≤ ((G.nIndepSetCount k + Gᶜ.nIndepSetCount k : ℕ) : ℝ) * (s : ℝ) ^ k * (n.choose s : ℝ) :=
        hBad_r
    _ < ((n : ℝ) ^ k / 2) * (n.choose s : ℝ) := mul_lt_mul_of_pos_right hsum_bound hchoose_pos
    _ = ((n.choose s : ℝ) / 2) * (n : ℝ) ^ k := by ring

private lemma card_copySubsets_le {n : ℕ} (G : SimpleGraph (Fin n))
    {W₀ : Type*} [Finite W₀] (H : SimpleGraph W₀) {s : ℕ} (hhs : Nat.card W₀ ≤ s) :
    (copySubsets G H s).card ≤
      G.indCopyCount H * (n - Nat.card W₀).choose (s - Nat.card W₀) := by
  classical
  have : Fintype W₀ := Fintype.ofFinite W₀
  have hfin : Finite (H ↪g G) :=
    Finite.of_injective (fun f : H ↪g G ↦ (f : W₀ → Fin n)) DFunLike.coe_injective
  have : Fintype (H ↪g G) := Fintype.ofFinite (H ↪g G)
  have hsub : copySubsets G H s ⊆
      (Finset.univ : Finset (H ↪g G)).biUnion
        (fun f ↦ supersetFinsets s (Finset.univ.image f)) := by
    intro X hX
    simp only [copySubsets, Finset.mem_filter] at hX
    obtain ⟨g⟩ := hX.2
    let f : H ↪g G := (Embedding.induce (X : Set (Fin n))).comp g
    refine Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, ?_⟩
    simp only [supersetFinsets, Finset.mem_filter]
    refine ⟨hX.1, fun v hv ↦ ?_⟩
    rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
    exact (g w).2
  calc (copySubsets G H s).card
      ≤ ∑ f : H ↪g G, (supersetFinsets s (Finset.univ.image f)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ _f : H ↪g G, (n - Nat.card W₀).choose (s - Nat.card W₀) := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        have hfc : (Finset.univ.image f).card = Nat.card W₀ := by
          rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ,
            Nat.card_eq_fintype_card]
        simpa [hfc, Fintype.card_fin] using
          card_supersetFinsets (Finset.univ.image f) (hfc ▸ hhs)
    _ = G.indCopyCount H * (n - Nat.card W₀).choose (s - Nat.card W₀) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, indCopyCount_def,
          ← Nat.card_eq_fintype_card]

private lemma viral_param_inequalities {c d ε : ℝ} {n t M : ℕ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (ht1 : 1 ≤ t) (hM1 : 1 ≤ M)
    (hd_ge : 8 / c + 8 ≤ d) (h4d_geM : (M : ℝ) ^ c ≤ 4 * d)
    (hd_exp : 4 * (t : ℝ) * (4 * d) ^ (1 / c) ≤ (2 : ℝ) ^ (d / 4))
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hεdn_gt1 : 1 < ε ^ d * (n : ℝ)) :
    let m : ℕ := Nat.ceil (ε ^ d * (n : ℝ))
    let r : ℕ := Nat.floor (ε⁻¹ * Real.log ((n : ℝ) / m)) + 1
    let s : ℕ := Nat.ceil ((4 * d * ε ^ (-2 : ℝ)) ^ (1 / c))
    let k : ℕ := Nat.ceil ((s : ℝ) ^ c)
    2 * ε ^ d < 1 ∧ (m : ℝ) < 2 * ε ^ d * (n : ℝ) ∧ 1 ≤ m ∧ m ≤ n ∧ M ≤ s ∧
      2 * r ≤ k ∧ 3 ≤ k ∧ k ≤ s ∧ s ≤ n ∧
      2 * (t : ℝ) * (s : ℝ) < ε ^ (-d) ∧
      (s : ℝ) * (2 * ε ^ d) ^ (1 / 2 : ℝ) ≤ ε ^ 2 := by
  intro m r s k
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_ge
  have hd_ge8 : (8 : ℝ) ≤ d := by linarith [div_pos (by norm_num : (0 : ℝ) < 8) hc0]
  have hε_lt1 : ε < 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra h; push Not at h
    have hn0 : (n : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg n)
    rw [hn0, mul_zero] at hεdn_gt1; linarith
  have h2εd_lt1 : 2 * ε ^ d < 1 := by
    have h1 : ε ^ d ≤ ε ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε0 hε_lt1.le (by linarith)
    have h2 : ε ^ (2 : ℝ) < 1 / 4 := by rw [Real.rpow_two]; nlinarith
    linarith
  have hm_ge : ε ^ d * (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm1 : 1 ≤ m := Nat.ceil_pos.mpr (by positivity)
  have hm_lt : (m : ℝ) < 2 * ε ^ d * (n : ℝ) :=
    (Nat.ceil_lt_add_one (by positivity)).trans (by linarith)
  have hmn : m ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hεinv2 : (4 : ℝ) < ε ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hε0.le, Real.rpow_natCast,
      lt_inv_comm₀ (by norm_num) (by positivity)]
    nlinarith
  have hr_le : (r : ℝ) ≤ 2 * d * ε ^ (-2 : ℝ) := by
    have hnm_le : (n : ℝ) / m ≤ ε ^ (-d) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ)), Real.rpow_neg hε0.le]
      have := mul_le_mul_of_nonneg_left hm_ge (by positivity : 0 ≤ (ε ^ d)⁻¹)
      rwa [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hε0 d).ne', one_mul] at this
    have hlog_le : Real.log ((n : ℝ) / m) ≤ d * ε⁻¹ := by
      calc Real.log ((n : ℝ) / m)
          ≤ Real.log (ε ^ (-d)) := Real.log_le_log (by positivity) hnm_le
        _ = d * Real.log ε⁻¹ := by rw [Real.log_rpow hε0, Real.log_inv]; ring
        _ ≤ d * ε⁻¹ := mul_le_mul_of_nonneg_left
            (by linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hε0)]) hd_pos.le
    have hinv_eq : ε⁻¹ * (d * ε⁻¹) = d * ε ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hε0.le, Real.rpow_natCast,
        sq, mul_inv]; ring
    have hfloor : (Nat.floor (ε⁻¹ * Real.log ((n : ℝ) / m)) : ℝ) ≤ d * ε ^ (-2 : ℝ) :=
      (Nat.floor_le (mul_nonneg (inv_nonneg.mpr hε0.le)
        (Real.log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast hmn))))).trans
        (by rw [← hinv_eq]; exact mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hε0.le))
    dsimp [r]; push_cast; nlinarith
  have hs_base_gt : (M : ℝ) < (4 * d * ε ^ (-2 : ℝ)) ^ (1 / c) := by
    have h1 : (M : ℝ) ^ c < 4 * d * ε ^ (-2 : ℝ) := by
      have : 4 * d < 4 * d * ε ^ (-2 : ℝ) := lt_mul_of_one_lt_right (by positivity) (by linarith)
      linarith
    have h2 := Real.rpow_lt_rpow (by positivity) h1 (by positivity : 0 < 1 / c)
    rwa [← Real.rpow_mul (Nat.cast_nonneg M), mul_one_div_cancel hc0.ne', Real.rpow_one] at h2
  have hs_geM : M ≤ s := by
    have : (M : ℝ) ≤ (s : ℝ) := hs_base_gt.le.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hs_le : (s : ℝ) ≤ 2 * (4 * d) ^ (1 / c) * ε ^ (-(2 / c)) := by
    have hgt1 : 1 < (4 * d * ε ^ (-2 : ℝ)) ^ (1 / c) :=
      lt_of_le_of_lt (by exact_mod_cast hM1) hs_base_gt
    have hsplit : (4 * d * ε ^ (-2 : ℝ)) ^ (1 / c) = (4 * d) ^ (1 / c) * ε ^ (-(2 / c)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hε0.le]
      congr 2; ring
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (4 * d * ε ^ (-2 : ℝ)) ^ (1 / c))
    linarith
  have hsc_ge : 4 * d * ε ^ (-2 : ℝ) ≤ (s : ℝ) ^ c := by
    have h := Real.rpow_le_rpow (by positivity)
      (Nat.le_ceil ((4 * d * ε ^ (-2 : ℝ)) ^ (1 / c))) hc0.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hc0.ne', Real.rpow_one] at h
  have h2rk : 2 * r ≤ k := by
    have : 2 * (r : ℝ) ≤ (k : ℝ) := (by linarith : 2 * (r : ℝ) ≤ 4 * d * ε ^ (-2 : ℝ)).trans
      (hsc_ge.trans (Nat.le_ceil ((s : ℝ) ^ c)))
    exact_mod_cast this
  have hk3 : 3 ≤ k := by
    have : (3 : ℝ) ≤ (k : ℝ) := by nlinarith [hsc_ge.trans (Nat.le_ceil ((s : ℝ) ^ c))]
    exact_mod_cast this
  have hks : k ≤ s := Nat.ceil_le.mpr <| by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (hM1.trans hs_geM)
    exact (Real.rpow_le_rpow_of_exponent_le hs1 hc1).trans (by rw [Real.rpow_one])
  have h2_lt_ε : (2 : ℝ) ^ (d / 4) < ε ^ (-(d / 4)) := by
    rw [Real.rpow_neg hε0.le, ← Real.inv_rpow hε0.le]
    exact Real.rpow_lt_rpow (by norm_num)
      (by rw [lt_inv_comm₀ two_pos hε0]; linarith) (by positivity)
  have h8c : 8 / c = 4 * (2 / c) := by ring
  have h2ts_lt : 2 * (t : ℝ) * (s : ℝ) < ε ^ (-d) := by
    calc 2 * (t : ℝ) * (s : ℝ)
        ≤ 2 * (t : ℝ) * (2 * (4 * d) ^ (1 / c) * ε ^ (-(2 / c))) :=
          mul_le_mul_of_nonneg_left hs_le (by positivity)
      _ = (4 * (t : ℝ) * (4 * d) ^ (1 / c)) * ε ^ (-(2 / c)) := by ring
      _ ≤ (2 : ℝ) ^ (d / 4) * ε ^ (-(2 / c)) := mul_le_mul_of_nonneg_right hd_exp (by positivity)
      _ < ε ^ (-(d / 4)) * ε ^ (-(2 / c)) := mul_lt_mul_of_pos_right h2_lt_ε (by positivity)
      _ = ε ^ (-(d / 4 + 2 / c)) := by rw [← Real.rpow_add hε0]; congr 1; ring
      _ ≤ ε ^ (-d) := Real.rpow_le_rpow_of_exponent_ge hε0 hε_lt1.le (by linarith)
  have hsn : s ≤ n := by
    have hεinv_n : ε ^ (-d) < (n : ℝ) := by
      rw [Real.rpow_neg hε0.le, inv_lt_comm₀ (Real.rpow_pos_of_pos hε0 d) hn_pos,
        inv_lt_iff_one_lt_mul₀ hn_pos]
      exact hεdn_gt1
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    exact_mod_cast (show (s : ℝ) < (n : ℝ) by nlinarith).le
  have hs_bound : (s : ℝ) * (2 * ε ^ d) ^ (1 / 2 : ℝ) ≤ ε ^ 2 := by
    have h2sqrt : 2 * (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 4 * (t : ℝ) := by
      have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
      have hle2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        nlinarith [Real.rpow_pos_of_pos two_pos (1 / 2 : ℝ)]
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      nlinarith
    calc (s : ℝ) * (2 * ε ^ d) ^ (1 / 2 : ℝ)
        ≤ (2 * (4 * d) ^ (1 / c) * ε ^ (-(2 / c))) *
            ((2 : ℝ) ^ (1 / 2 : ℝ) * ε ^ (d / 2)) := by
          rw [Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_mul hε0.le,
            show d * (1 / 2 : ℝ) = d / 2 by ring]
          exact mul_le_mul_of_nonneg_right hs_le (by positivity)
      _ = (2 * (2 : ℝ) ^ (1 / 2 : ℝ)) * (4 * d) ^ (1 / c) *
            (ε ^ (-(2 / c)) * ε ^ (d / 2)) := by ring
      _ ≤ (4 * (t : ℝ) * (4 * d) ^ (1 / c)) * ε ^ (d / 2 - 2 / c) := by
          rw [← Real.rpow_add hε0, show -(2 / c) + d / 2 = d / 2 - 2 / c by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2sqrt (by positivity)) (by positivity)
      _ ≤ (2 : ℝ) ^ (d / 4) * ε ^ (d / 2 - 2 / c) :=
          mul_le_mul_of_nonneg_right hd_exp (by positivity)
      _ ≤ ε ^ (-(d / 4)) * ε ^ (d / 2 - 2 / c) :=
          mul_le_mul_of_nonneg_right h2_lt_ε.le (by positivity)
      _ = ε ^ (d / 4 - 2 / c) := by rw [← Real.rpow_add hε0]; congr 1; ring
      _ ≤ ε ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε0 hε_lt1.le (by linarith)
      _ = ε ^ 2 := Real.rpow_two ε
  exact ⟨h2εd_lt1, hm_lt, hm1, hmn, hs_geM, h2rk, hk3, hks, hsn, h2ts_lt, hs_bound⟩

private lemma viral_pigeonhole_contradiction {ι : Type*} [Fintype ι] [Nonempty ι]
    {W : ι → Type*} [∀ i, Finite (W i)] [∀ i, Nonempty (W i)]
    (F : ∀ i : ι, SimpleGraph (W i)) {n s : ℕ} (G : SimpleGraph (Fin n)) {c d ε : ℝ}
    (hε0 : 0 < ε) (hEH : ∀ (m : ℕ) (J : SimpleGraph (Fin m)), 1 ≤ m →
      (∀ i, J.IsInducedSubgraphFree (F i)) → (m : ℝ) ^ c ≤ (J.homogNum : ℝ))
    (hcnt : ∀ i, (G.indCopyCount (F i) : ℝ) ≤ (ε ^ d * (n : ℝ)) ^ (Nat.card (W i)))
    (hs1 : 1 ≤ s) (hsn : s ≤ n) (hhs_all : ∀ i, Nat.card (W i) ≤ s)
    (h2ts_lt : 2 * (Fintype.card ι : ℝ) * (s : ℝ) < ε ^ (-d))
    (hBad : ((homogSubsets G s (Nat.ceil ((s : ℝ) ^ c))).card : ℝ) < (n.choose s : ℝ) / 2) :
    False := by
  classical
  let k : ℕ := Nat.ceil ((s : ℝ) ^ c)
  let t : ℕ := Fintype.card ι
  have ht1 : 1 ≤ t := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let Ω := (Finset.univ : Finset (Fin n)).powersetCard s
  let Good := Ω.filter (fun X : Finset (Fin n) ↦ (G.induce (X : Set (Fin n))).homogNum < k)
  have hGood_gt : (n.choose s : ℝ) / 2 < (Good.card : ℝ) := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Ω)
      (p := fun X : Finset (Fin n) ↦ k ≤ (G.induce (X : Set (Fin n))).homogNum)
    have hΩc : Ω.card = n.choose s := by simp [Ω]
    have hsum_r : ((homogSubsets G s k).card : ℝ) + (Good.card : ℝ) = (n.choose s : ℝ) := by
      exact_mod_cast (by simpa only [homogSubsets, Ω, Good, not_le, hΩc] using hsum)
    linarith
  have hGood_cover : Good ⊆ Finset.univ.biUnion (fun i : ι ↦ copySubsets G (F i) s) := by
    intro X hX
    simp only [Good, Finset.mem_filter] at hX
    have hXc : X.card = s := (Finset.mem_powersetCard.mp hX.1).2
    have hnotfree : ¬ ∀ i : ι, (G.induce (X : Set (Fin n))).IsInducedSubgraphFree (F i) := by
      intro hfree
      let eX : Fin s ≃ (X : Set (Fin n)) := (Fintype.equivFinOfCardEq (by simp [hXc])).symm
      let G' : SimpleGraph (Fin s) := (G.induce (X : Set (Fin n))).comap eX
      let iso : G' ≃g G.induce (X : Set (Fin n)) := Iso.comap eX _
      have hsc := hEH s G' hs1
        (fun i ↦ (iso.isInducedSubgraphFree_iff_left (F i)).mpr (hfree i))
      rw [homogNum_congr iso] at hsc
      have hlt : ((G.induce (X : Set (Fin n))).homogNum : ℝ) < (s : ℝ) ^ c :=
        Nat.lt_ceil.mp hX.2
      linarith
    push Not at hnotfree
    obtain ⟨i, hi⟩ := hnotfree
    rw [isInducedSubgraphFree_def, not_not] at hi
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    simp only [copySubsets, Finset.mem_filter]
    exact ⟨hX.1, hi⟩
  have hsum_gt : (n.choose s : ℝ) / 2 < ∑ i : ι, ((copySubsets G (F i) s).card : ℝ) :=
    hGood_gt.trans_le (by exact_mod_cast ((Finset.card_le_card hGood_cover).trans
      Finset.card_biUnion_le))
  have hex_i : ∃ i : ι, (n.choose s : ℝ) / (2 * (t : ℝ)) < ((copySubsets G (F i) s).card : ℝ) := by
    by_contra hall; push Not at hall
    have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hall i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
    have : (t : ℝ) * ((n.choose s : ℝ) / (2 * (t : ℝ))) = (n.choose s : ℝ) / 2 := by
      field_simp [(by positivity : (0 : ℝ) < (t : ℝ)).ne']
    linarith
  obtain ⟨i, hi⟩ := hex_i
  let h := Nat.card (W i)
  have hh1 : 1 ≤ h := Nat.card_pos
  have hhs : h ≤ s := hhs_all i
  have hcnt_lt : (n.choose s : ℝ) / (2 * (t : ℝ)) <
      (G.indCopyCount (F i) : ℝ) * ((n - h).choose (s - h) : ℝ) :=
    hi.trans_le (by exact_mod_cast card_copySubsets_le G (F i) hhs)
  have hbin : ((n - h).choose (s - h) : ℝ) * (n : ℝ) ^ h ≤ (n.choose s : ℝ) * (s : ℝ) ^ h := by
    exact_mod_cast choose_sub_mul_pow_le h hhs hsn
  have hchoose_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsn
  have hnh_lt : (n : ℝ) ^ h < 2 * (t : ℝ) * (G.indCopyCount (F i) : ℝ) * (s : ℝ) ^ h := by
    have h1 : (n.choose s : ℝ) * ((n : ℝ) ^ h / (2 * (t : ℝ))) <
        (n.choose s : ℝ) * ((G.indCopyCount (F i) : ℝ) * (s : ℝ) ^ h) := by
      calc (n.choose s : ℝ) * ((n : ℝ) ^ h / (2 * (t : ℝ)))
          = ((n.choose s : ℝ) / (2 * (t : ℝ))) * (n : ℝ) ^ h := by ring
        _ < ((G.indCopyCount (F i) : ℝ) * ((n - h).choose (s - h) : ℝ)) * (n : ℝ) ^ h :=
            mul_lt_mul_of_pos_right hcnt_lt (pow_pos hn_pos h)
        _ = (G.indCopyCount (F i) : ℝ) * (((n - h).choose (s - h) : ℝ) * (n : ℝ) ^ h) := by ring
        _ ≤ (G.indCopyCount (F i) : ℝ) * ((n.choose s : ℝ) * (s : ℝ) ^ h) :=
            mul_le_mul_of_nonneg_left hbin (Nat.cast_nonneg _)
        _ = (n.choose s : ℝ) * ((G.indCopyCount (F i) : ℝ) * (s : ℝ) ^ h) := by ring
    have h2 := lt_of_mul_lt_mul_left h1 hchoose_pos.le
    rw [div_lt_iff₀ (by positivity)] at h2
    linarith
  have h2t_pow : 2 * (t : ℝ) ≤ (2 * (t : ℝ)) ^ h := by
    have ht1r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    exact le_self_pow₀ (by linarith) (by omega)
  have hεd_2ts : ε ^ d * (2 * (t : ℝ) * (s : ℝ)) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h2ts_lt.le (Real.rpow_pos_of_pos hε0 d).le
    rwa [← Real.rpow_add hε0, add_neg_cancel, Real.rpow_zero] at h
  have hnh_le : 2 * (t : ℝ) * (G.indCopyCount (F i) : ℝ) * (s : ℝ) ^ h ≤ (n : ℝ) ^ h := by
    calc 2 * (t : ℝ) * (G.indCopyCount (F i) : ℝ) * (s : ℝ) ^ h
        ≤ (2 * (t : ℝ)) ^ h * (G.indCopyCount (F i) : ℝ) * (s : ℝ) ^ h :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2t_pow (Nat.cast_nonneg _)) (by positivity)
      _ = (G.indCopyCount (F i) : ℝ) * (2 * (t : ℝ) * (s : ℝ)) ^ h := by rw [mul_pow]; ring
      _ ≤ (ε ^ d * (n : ℝ)) ^ h * (2 * (t : ℝ) * (s : ℝ)) ^ h :=
          mul_le_mul_of_nonneg_right (hcnt i) (by positivity)
      _ = (ε ^ d * (2 * (t : ℝ) * (s : ℝ))) ^ h * (n : ℝ) ^ h := by
          rw [← mul_pow, ← mul_pow]; congr 1; ring
      _ ≤ 1 ^ h * (n : ℝ) ^ h :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hεd_2ts h) (by positivity)
      _ = (n : ℝ) ^ h := by simp
  linarith

/-- **Bucić–Fox–Pham Converse.** Every finite family of nonempty finite graphs satisfying the
Erdős–Hajnal property is viral. -/
theorem HasErdosHajnalFamily.isViralFamily {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] {F : ∀ i : ι, SimpleGraph (W i)}
    (hF : HasErdosHajnalFamily F) : IsViralFamily F := by
  classical
  by_cases hι : Nonempty ι
  swap
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    exact False.elim (not_hasErdosHajnalFamily_of_isEmpty F hF)
  have : Fintype ι := Fintype.ofFinite ι
  rw [hasErdosHajnalFamily_def, hasErdosHajnalProperty_iff_homogNum] at hF
  obtain ⟨c₀, hc₀, hEH₀⟩ := hF
  let c : ℝ := min c₀ 1
  have hc0 : 0 < c := lt_min hc₀ zero_lt_one
  have hc1 : c ≤ 1 := min_le_right _ _
  have hEH : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n →
      (∀ i, G.IsInducedSubgraphFree (F i)) → (n : ℝ) ^ c ≤ (G.homogNum : ℝ) := fun n G hn hfree ↦
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (min_le_left _ _)).trans
      (hEH₀ n G hn hfree)
  let t : ℕ := Fintype.card ι
  have ht1 : 1 ≤ t := Fintype.card_pos
  let M : ℕ := Finset.univ.sup (fun i : ι ↦ Nat.card (W i))
  have hM_ge : ∀ i : ι, Nat.card (W i) ≤ M :=
    fun i ↦ Finset.le_sup (f := fun j : ι ↦ Nat.card (W j)) (Finset.mem_univ i)
  have hM1 : 1 ≤ M := by
    obtain ⟨i₀⟩ := hι; exact (Nat.card_pos (α := W i₀)).trans_le (hM_ge i₀)
  obtain ⟨d, hd_ge, h4d_geM, hd_exp⟩ := exists_viral_exponent hc0 hc1 ht1 hM1
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_ge
  refine ⟨d, hd_pos, fun n G hn ε hε0 hε1 hcnt ↦ ?_⟩
  by_contra hno; push Not at hno
  have hεdn_gt1 : 1 < ε ^ d * (n : ℝ) := by
    by_contra hle; push Not at hle
    let v₀ : Fin n := ⟨0, hn⟩
    have hres : (G.induce (({v₀} : Finset (Fin n)) : Set (Fin n))).IsEpsRestricted ε :=
      Or.inl (Finset.coe_singleton v₀ ▸ isEpsSparse_induce_singleton G v₀ hε0.le)
    exact absurd (hno {v₀} hres) (by simpa using hle)
  let m : ℕ := Nat.ceil (ε ^ d * (n : ℝ))
  let s : ℕ := Nat.ceil ((4 * d * ε ^ (-2 : ℝ)) ^ (1 / c))
  let k : ℕ := Nat.ceil ((s : ℝ) ^ c)
  obtain ⟨h2εd_lt1, hm_lt, hm1, hmn, hs_geM, h2rk, hk3, hks, hsn, h2ts_lt, hs_bound⟩ :=
    viral_param_inequalities hc0 hc1 ht1 hM1 hd_ge h4d_geM hd_exp hε0 hε1 hεdn_gt1
  have hnot_res : ∀ U : Finset (Fin n), m ≤ U.card →
      ¬ (G.induce (U : Set (Fin n))).IsEpsSparse ε ∧
      ¬ (Gᶜ.induce (U : Set (Fin n))).IsEpsSparse ε := fun U hU ↦ by
    have hle : ε ^ d * (n : ℝ) ≤ (U.card : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hU)
    have h := mt (fun hres ↦ hno U hres) (not_lt.mpr hle)
    rw [isEpsRestricted_def, compl_induce, not_or] at h
    exact h
  have hmn' : m ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hmn
  have hkwG := kleitman_winston_of_not_isEpsSparse G hε0 (by linarith) hm1 hmn'
    (fun U hU ↦ (hnot_res U hU).1) k
  have hkwGc := kleitman_winston_of_not_isEpsSparse Gᶜ hε0 (by linarith) hm1 hmn'
    (fun U hU ↦ (hnot_res U hU).2) k
  simp only [Fintype.card_fin] at hkwG hkwGc
  have hBad := card_homogSubsets_lt_half G hε0 hε1 hm_lt h2εd_lt1 h2rk hk3 hks hsn hs_bound
    hkwG hkwGc
  exact viral_pigeonhole_contradiction F G hε0 hEH hcnt (hM1.trans hs_geM) hsn
    (fun i ↦ (hM_ge i).trans hs_geM) h2ts_lt hBad

/-- For a finite family of nonempty finite graphs, the Erdős–Hajnal property is equivalent to the
polynomial Rödl property. -/
theorem hasErdosHajnalFamily_iff_hasPolyRodlFamily {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] (F : ∀ i : ι, SimpleGraph (W i)) :
    HasErdosHajnalFamily F ↔ HasPolyRodlFamily F :=
  ⟨fun h ↦ h.isViralFamily.hasPolyRodlFamily, HasPolyRodlFamily.hasErdosHajnalFamily⟩

/-- For a finite family of nonempty finite graphs, the polynomial Rödl property is equivalent to
virality. -/
theorem hasPolyRodlFamily_iff_isViralFamily {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] (F : ∀ i : ι, SimpleGraph (W i)) :
    HasPolyRodlFamily F ↔ IsViralFamily F :=
  ⟨fun h ↦ h.hasErdosHajnalFamily.isViralFamily, IsViralFamily.hasPolyRodlFamily⟩

/-- For a finite family of nonempty finite graphs, the Erdős–Hajnal property is equivalent to
virality. -/
theorem hasErdosHajnalFamily_iff_isViralFamily {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] (F : ∀ i : ι, SimpleGraph (W i)) :
    HasErdosHajnalFamily F ↔ IsViralFamily F :=
  ⟨HasErdosHajnalFamily.isViralFamily, fun h ↦ h.hasPolyRodlFamily.hasErdosHajnalFamily⟩

end BucicFoxPham

/-! ### 3. Single-Graph Equivalence -/

section SingleGraph

variable {W₀ : Type*}

/-- Every nonempty finite graph with the Erdős–Hajnal property is viral. -/
theorem HasErdosHajnalGraph.isViral [Finite W₀] [Nonempty W₀] {H : SimpleGraph W₀}
    (hH : HasErdosHajnalGraph H) : IsViral H :=
  (isViralFamily_unique_iff (fun _ : Unit ↦ H)).mp
    ((hasErdosHajnalFamily_unique_iff (fun _ : Unit ↦ H)).mpr hH).isViralFamily

/-- Every nonempty finite graph with the Erdős–Hajnal property has the polynomial Rödl property. -/
theorem HasErdosHajnalGraph.hasPolyRodl [Finite W₀] [Nonempty W₀] {H : SimpleGraph W₀}
    (hH : HasErdosHajnalGraph H) : HasPolyRodl H := hH.isViral.hasPolyRodl

/-- **Bucić–Fox–Pham Equivalence (Erdős–Hajnal ↔ Polynomial Rödl).** A nonempty finite graph has
the Erdős–Hajnal property if and only if it has the polynomial Rödl property. -/
theorem hasErdosHajnalGraph_iff_hasPolyRodl [Finite W₀] [Nonempty W₀] (H : SimpleGraph W₀) :
    HasErdosHajnalGraph H ↔ HasPolyRodl H :=
  ⟨HasErdosHajnalGraph.hasPolyRodl, HasPolyRodl.hasErdosHajnalGraph⟩

/-- **Bucić–Fox–Pham Equivalence (Polynomial Rödl ↔ Virality).** A nonempty finite graph has the
polynomial Rödl property if and only if it is viral. -/
theorem hasPolyRodl_iff_isViral [Finite W₀] [Nonempty W₀] (H : SimpleGraph W₀) :
    HasPolyRodl H ↔ IsViral H := ⟨fun h ↦ h.hasErdosHajnalGraph.isViral, IsViral.hasPolyRodl⟩

/-- **Bucić–Fox–Pham Equivalence (Erdős–Hajnal ↔ Virality).** A nonempty finite graph has the
Erdős–Hajnal property if and only if it is viral. -/
theorem hasErdosHajnalGraph_iff_isViral [Finite W₀] [Nonempty W₀] (H : SimpleGraph W₀) :
    HasErdosHajnalGraph H ↔ IsViral H :=
  ⟨HasErdosHajnalGraph.isViral, isViral_imp_hasErdosHajnalGraph⟩

end SingleGraph

/-! ### 4. Corollaries and Nontrivial Positive / Negative Witnesses -/

section Witnesses

/-- Positive witness: the four-vertex path $P_4$ has the polynomial Rödl property. -/
theorem hasPolyRodl_pathGraph_four : HasPolyRodl (pathGraph 4) :=
  hasErdosHajnalGraph_pathGraph_four.hasPolyRodl

/-- Positive witness: the four-vertex path $P_4$ is viral. -/
theorem isViral_pathGraph_four : IsViral (pathGraph 4) := hasErdosHajnalGraph_pathGraph_four.isViral

/-- Positive `[Nontrivial]` witness for `SimpleGraph.IsViralFamily`: $\{K_2, \overline{K_2}\}$. -/
theorem isViralFamily_pair_top_bot_fin_two :
    IsViralFamily (fun b : Bool ↦ if b then (⊤ : SimpleGraph (Fin 2)) else ⊥) :=
  IsViralFamily.of_mem (i₀ := true) isViral_top_fin_two

/-- Positive `[Nontrivial]` witness for `SimpleGraph.HasPolyRodlFamily`:
$\{K_2, \overline{K_2}\}$. -/
theorem hasPolyRodlFamily_pair_top_bot_fin_two :
    HasPolyRodlFamily (fun b : Bool ↦ if b then (⊤ : SimpleGraph (Fin 2)) else ⊥) :=
  isViralFamily_pair_top_bot_fin_two.hasPolyRodlFamily

/-- Positive `[Nontrivial]` witness for `SimpleGraph.HasErdosHajnalFamily`:
$\{K_2, \overline{K_2}\}$. -/
theorem hasErdosHajnalFamily_pair_top_bot_fin_two :
    HasErdosHajnalFamily (fun b : Bool ↦ if b then (⊤ : SimpleGraph (Fin 2)) else ⊥) :=
  hasPolyRodlFamily_pair_top_bot_fin_two.hasErdosHajnalFamily

/-- Negative witness: an empty family does not have the polynomial Rödl property. -/
theorem not_hasPolyRodlFamily_of_isEmpty {ι : Type*} [IsEmpty ι] {W : ι → Type*}
    (F : ∀ i : ι, SimpleGraph (W i)) : ¬ HasPolyRodlFamily F :=
  fun h ↦ not_hasErdosHajnalFamily_of_isEmpty F h.hasErdosHajnalFamily

/-- Negative witness: an empty family is not viral. -/
theorem not_isViralFamily_of_isEmpty {ι : Type*} [IsEmpty ι] {W : ι → Type*}
    (F : ∀ i : ι, SimpleGraph (W i)) : ¬ IsViralFamily F :=
  have : ∀ i, Finite (W i) := fun i ↦ isEmptyElim i
  fun h ↦ not_hasPolyRodlFamily_of_isEmpty F h.hasPolyRodlFamily

/-- Negative witness on any index type: a family consisting solely of empty graphs is not viral. -/
theorem not_isViralFamily_of_forall_isEmpty {ι : Type*} {W : ι → Type*} [∀ i, IsEmpty (W i)]
    (F : ∀ i : ι, SimpleGraph (W i)) : ¬ IsViralFamily F := by
  rintro ⟨d, hd, hviral⟩
  apply not_hasErdosHajnalProperty_univ
  have hrodl : HasPolyRodlFamily (fun _ : Empty ↦ (⊥ : SimpleGraph Empty)) := by
    refine ⟨d, hd, fun n G hn _ ε hε0 hε1 ↦ hviral n G hn ε hε0 hε1 fun i ↦ ?_⟩
    have : Unique (F i ↪g G) :=
      ⟨⟨⟨Function.Embedding.ofIsEmpty, fun {a} ↦ isEmptyElim a⟩⟩,
        fun _ ↦ by ext a; exact isEmptyElim a⟩
    simp [indCopyCount_def]
  exact hrodl.hasErdosHajnalFamily.mono fun _ _ _ _ i ↦ isEmptyElim i

/-- Sharpness of `[Nonempty W₀]` in `hasErdosHajnalGraph_iff_isViral`: an empty graph vacuously
satisfies `SimpleGraph.HasErdosHajnalGraph` while failing `SimpleGraph.IsViral`. -/
theorem hasErdosHajnalGraph_of_isEmpty {W₀ : Type*} [IsEmpty W₀] (H : SimpleGraph W₀) :
    HasErdosHajnalGraph H := by
  rw [hasErdosHajnalGraph_def, hasErdosHajnalProperty_def]
  exact ⟨1, zero_lt_one, fun _ _ _ hfree ↦
    False.elim (hfree ⟨⟨Function.Embedding.ofIsEmpty, fun {a} ↦ isEmptyElim a⟩⟩)⟩

/-- Sharpness of `[Nonempty W₀]` in `hasPolyRodl_iff_isViral`: an empty graph vacuously satisfies
`SimpleGraph.HasPolyRodl` while failing `SimpleGraph.IsViral`. -/
theorem hasPolyRodl_of_isEmpty {W₀ : Type*} [IsEmpty W₀] (H : SimpleGraph W₀) :
    HasPolyRodl H := by
  rw [hasPolyRodl_def]
  exact ⟨1, zero_lt_one, fun _ _ _ hfree ↦ False.elim ((isInducedSubgraphFree_iff _ _).mp hfree
    |>.false ⟨Function.Embedding.ofIsEmpty, fun {a} ↦ isEmptyElim a⟩)⟩

end Witnesses

end SimpleGraph
