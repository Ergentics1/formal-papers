module

public import PaperLib.Combinatorics.Chessboard.QueenLines
public import PaperLib.Combinatorics.Domination.Basic

/-!
# Queen Graph Domination Bounds

Domination bounds and exact domination benchmarks on the finite square Queen graphs
`queenGraphFin n` (on `Fin n × Fin n`) and `queenGraph (squareBoard n)` (on
$\{1, \ldots, n\}^2 \subseteq \mathbb{Z} \times \mathbb{Z}$):

- degree positivity and non-isolation for $n \ge 2$, strengthening to the universal minimum
  degree lower bound $3(n - 1) \le \deg(u)$ for every cell $u$;
- P. H. Spencer's universal lower bound $n - 1 \le 2 |S|$ for every dominating set $S$ of
  `queenGraphFin n` (and `queenGraph (squareBoard n)`), yielding
  $n - 1 \le 2 \gamma(\mathcal{Q}_n)$ and $\lfloor n / 2 \rfloor \le \gamma(\mathcal{Q}_n)$;
- small exact domination numbers ($\gamma(\mathcal{Q}_n) = 1$ for $1 \le n \le 3$, and $0$ for
  $n = 0$), the order-$8$ upper bound $\gamma(\mathcal{Q}_8) \le 5$ via an explicit $5$-queen
  dominating set `queenDomSet8` (combining with $4 \le \gamma(\mathcal{Q}_8)$), and the exact
  order-$12$ domination number $\gamma(\mathcal{Q}_{12}) = 6$ via `queenDomSet12` and Spencer's
  lower bound.

## Main declarations

- **Degree positivity and non-isolation**:
  `three_mul_sub_one_le_degree_queenGraph_squareBoard`,
  `three_mul_sub_one_le_degree_queenGraphFin`,
  `three_le_degree_queenGraph_squareBoard`, `three_le_degree_queenGraphFin`,
  `one_le_degree_queenGraph_squareBoard`, `one_le_degree_queenGraphFin`,
  `exists_adj_queenGraph_squareBoard`, `exists_adj_queenGraphFin`.
- **Spencer's domination lower bound**:
  `sub_one_le_two_mul_card_of_isDominatingSet_queenGraphFin`,
  `sub_one_le_two_mul_card_of_isDominatingSet_queenGraph_squareBoard`,
  `sub_one_le_two_mul_dominationNumber_queenGraphFin`,
  `sub_one_le_two_mul_dominationNumber_queenGraph_squareBoard`,
  `div_two_le_dominationNumber_queenGraphFin`,
  `div_two_le_dominationNumber_queenGraph_squareBoard`.
- **Exact benchmarks and dominating sets**:
  `queenDomSet8`, `queenDomSet8_def`, `card_queenDomSet8`, `isDominatingSet_queenDomSet8`,
  `queenDomSet12`, `queenDomSet12_def`, `card_queenDomSet12`, `isDominatingSet_queenDomSet12`,
  `dominationNumber_queenGraphFin_zero`, `dominationNumber_queenGraph_squareBoard_zero`,
  `dominationNumber_queenGraphFin_one`, `dominationNumber_queenGraph_squareBoard_one`,
  `dominationNumber_queenGraphFin_two`, `dominationNumber_queenGraph_squareBoard_two`,
  `dominationNumber_queenGraphFin_three`, `dominationNumber_queenGraph_squareBoard_three`,
  `four_le_dominationNumber_queenGraphFin_eight`,
  `four_le_dominationNumber_queenGraph_squareBoard_eight`,
  `dominationNumber_queenGraphFin_eight_le`,
  `dominationNumber_queenGraph_squareBoard_eight_le`,
  `dominationNumber_queenGraphFin_twelve`, `dominationNumber_queenGraph_squareBoard_twelve`.
-/

@[expose] public section

namespace Combinatorics.Chessboard

open SimpleGraph

/-! ### 1. Degree Positivity and Non-Isolation -/

section DegreePositivity

/-- Every cell $u$ of `squareBoard n` has degree at least $3(n - 1)$ in
`queenGraph (squareBoard n)`. -/
theorem three_mul_sub_one_le_degree_queenGraph_squareBoard {n : ℕ} (u : squareBoard n) :
    3 * (n - 1) ≤ (queenGraph (squareBoard n)).degree u := by
  have hu := mem_squareBoard_iff.mp u.2
  have hn : 1 ≤ n := by omega
  have hdeg := degree_queenGraph_squareBoard_int hn u
  have hZ : (3 * ((n : ℤ) - 1)) ≤ ((queenGraph (squareBoard n)).degree u : ℤ) := by
    rcases le_or_gt 0 (u.1.1 - u.1.2) with h1 | h1 <;>
      rcases le_or_gt 0 (u.1.1 + u.1.2 - n - 1) with h2 | h2 <;>
      simp only [abs_of_nonneg, abs_of_neg, h1, h2] at hdeg <;> omega
  omega

/-- Every cell $u$ of `Fin n × Fin n` has degree at least $3(n - 1)$ in `queenGraphFin n`. -/
theorem three_mul_sub_one_le_degree_queenGraphFin {n : ℕ} (u : Fin n × Fin n) :
    3 * (n - 1) ≤ (queenGraphFin n).degree u := by
  have heq : (queenGraphFin n).degree u =
      (queenGraph (squareBoard n)).degree ((queenGraphFinIso n).symm u) := by
    have hdeg := (queenGraphFinIso n).degree_eq ((queenGraphFinIso n).symm u)
    rwa [(queenGraphFinIso n).apply_symm_apply u] at hdeg
  rw [heq]
  exact three_mul_sub_one_le_degree_queenGraph_squareBoard ((queenGraphFinIso n).symm u)

/-- For $n \ge 2$, every cell of `squareBoard n` has degree at least $3$ in
`queenGraph (squareBoard n)`. -/
theorem three_le_degree_queenGraph_squareBoard {n : ℕ} (hn : 2 ≤ n) (u : squareBoard n) :
    3 ≤ (queenGraph (squareBoard n)).degree u := by
  have h := three_mul_sub_one_le_degree_queenGraph_squareBoard u
  omega

/-- For $n \ge 2$, every cell of `Fin n × Fin n` has degree at least $3$ in `queenGraphFin n`. -/
theorem three_le_degree_queenGraphFin {n : ℕ} (hn : 2 ≤ n) (u : Fin n × Fin n) :
    3 ≤ (queenGraphFin n).degree u := by
  have h := three_mul_sub_one_le_degree_queenGraphFin u
  omega

/-- For $n \ge 2$, every cell of `squareBoard n` has degree at least $1$ in
`queenGraph (squareBoard n)`. -/
theorem one_le_degree_queenGraph_squareBoard {n : ℕ} (hn : 2 ≤ n) (u : squareBoard n) :
    1 ≤ (queenGraph (squareBoard n)).degree u :=
  (by omega : 1 ≤ 3).trans (three_le_degree_queenGraph_squareBoard hn u)

/-- For $n \ge 2$, every cell of `Fin n × Fin n` has degree at least $1$ in `queenGraphFin n`. -/
theorem one_le_degree_queenGraphFin {n : ℕ} (hn : 2 ≤ n) (u : Fin n × Fin n) :
    1 ≤ (queenGraphFin n).degree u :=
  (by omega : 1 ≤ 3).trans (three_le_degree_queenGraphFin hn u)

/-- For $n \ge 2$, `queenGraph (squareBoard n)` has no isolated vertices: every cell is adjacent
to at least one cell. -/
theorem exists_adj_queenGraph_squareBoard {n : ℕ} (hn : 2 ≤ n) (u : squareBoard n) :
    ∃ v, (queenGraph (squareBoard n)).Adj u v :=
  ((queenGraph (squareBoard n)).degree_pos_iff_exists_adj u).mp
    (one_le_degree_queenGraph_squareBoard hn u)

/-- For $n \ge 2$, `queenGraphFin n` has no isolated vertices: every cell is adjacent to at least
one cell. -/
theorem exists_adj_queenGraphFin {n : ℕ} (hn : 2 ≤ n) (u : Fin n × Fin n) :
    ∃ v, (queenGraphFin n).Adj u v :=
  ((queenGraphFin n).degree_pos_iff_exists_adj u).mp (one_le_degree_queenGraphFin hn u)

end DegreePositivity

/-! ### 2. P. H. Spencer's Universal Lower Bound -/

section SpencerLowerBound

private lemma card_filter_sub_eq_le_two {n : ℕ} (r₁ r₂ c₁ c₂ : Fin n)
    (P₀ : Finset (Fin n × Fin n))
    (hP₀ : ∀ p ∈ P₀, r₁ ≤ p.1 ∧ p.1 ≤ r₂ ∧ c₁ ≤ p.2 ∧ p.2 ≤ c₂ ∧
      (p.1 = r₁ ∨ p.1 = r₂ ∨ p.2 = c₁ ∨ p.2 = c₂))
    (d : ℤ) : (P₀.filter fun p ↦ (p.1 : ℤ) - p.2 = d).card ≤ 2 := by
  classical
  let T := P₀.filter fun p ↦ (p.1 : ℤ) - p.2 = d
  let f : Fin n × Fin n → ℤ := fun p ↦ (p.1 : ℤ)
  have hinj : Set.InjOn f (T : Set (Fin n × Fin n)) := by
    intro p hp q hq hpq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    dsimp [f] at hpq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let a : ℤ := max (r₁ : ℤ) ((c₁ : ℤ) + d)
  let b : ℤ := min (r₂ : ℤ) ((c₂ : ℤ) + d)
  have hsub : T.image f ⊆ {a, b} := by
    intro x hx
    obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpP, hpd⟩ := Finset.mem_filter.mp hpT
    obtain ⟨hr1, hr2, hc1, hc2, hbd⟩ := hP₀ p hpP
    have hr1' : (r₁ : ℤ) ≤ p.1 := by exact_mod_cast hr1
    have hr2' : (p.1 : ℤ) ≤ r₂ := by exact_mod_cast hr2
    have hc1' : (c₁ : ℤ) ≤ p.2 := by exact_mod_cast hc1
    have hc2' : (p.2 : ℤ) ≤ c₂ := by exact_mod_cast hc2
    have hbd' : (p.1 : ℤ) = r₁ ∨ (p.1 : ℤ) = r₂ ∨ (p.2 : ℤ) = c₁ ∨ (p.2 : ℤ) = c₂ := by
      rcases hbd with h | h | h | h
      · exact Or.inl (congrArg Fin.val h |> congrArg Nat.cast)
      · exact Or.inr (Or.inl (congrArg Fin.val h |> congrArg Nat.cast))
      · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val h |> congrArg Nat.cast)))
      · exact Or.inr (Or.inr (Or.inr (congrArg Fin.val h |> congrArg Nat.cast)))
    have hmem : f p = a ∨ f p = b := by
      dsimp [f, a, b]
      omega
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  calc
    T.card = (T.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({a, b} : Finset ℤ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

private lemma card_filter_add_eq_le_two {n : ℕ} (r₁ r₂ c₁ c₂ : Fin n)
    (P₀ : Finset (Fin n × Fin n))
    (hP₀ : ∀ p ∈ P₀, r₁ ≤ p.1 ∧ p.1 ≤ r₂ ∧ c₁ ≤ p.2 ∧ p.2 ≤ c₂ ∧
      (p.1 = r₁ ∨ p.1 = r₂ ∨ p.2 = c₁ ∨ p.2 = c₂))
    (s : ℤ) : (P₀.filter fun p ↦ (p.1 : ℤ) + p.2 = s).card ≤ 2 := by
  classical
  let T := P₀.filter fun p ↦ (p.1 : ℤ) + p.2 = s
  let f : Fin n × Fin n → ℤ := fun p ↦ (p.1 : ℤ)
  have hinj : Set.InjOn f (T : Set (Fin n × Fin n)) := by
    intro p hp q hq hpq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    dsimp [f] at hpq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let a : ℤ := max (r₁ : ℤ) (s - (c₂ : ℤ))
  let b : ℤ := min (r₂ : ℤ) (s - (c₁ : ℤ))
  have hsub : T.image f ⊆ {a, b} := by
    intro x hx
    obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpP, hps⟩ := Finset.mem_filter.mp hpT
    obtain ⟨hr1, hr2, hc1, hc2, hbd⟩ := hP₀ p hpP
    have hr1' : (r₁ : ℤ) ≤ p.1 := by exact_mod_cast hr1
    have hr2' : (p.1 : ℤ) ≤ r₂ := by exact_mod_cast hr2
    have hc1' : (c₁ : ℤ) ≤ p.2 := by exact_mod_cast hc1
    have hc2' : (p.2 : ℤ) ≤ c₂ := by exact_mod_cast hc2
    have hbd' : (p.1 : ℤ) = r₁ ∨ (p.1 : ℤ) = r₂ ∨ (p.2 : ℤ) = c₁ ∨ (p.2 : ℤ) = c₂ := by
      rcases hbd with h | h | h | h
      · exact Or.inl (congrArg Fin.val h |> congrArg Nat.cast)
      · exact Or.inr (Or.inl (congrArg Fin.val h |> congrArg Nat.cast))
      · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val h |> congrArg Nat.cast)))
      · exact Or.inr (Or.inr (Or.inr (congrArg Fin.val h |> congrArg Nat.cast)))
    have hmem : f p = a ∨ f p = b := by
      dsimp [f, a, b]
      omega
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  calc
    T.card = (T.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({a, b} : Finset ℤ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- **Spencer's universal lower bound** for any dominating finset $S$ of `queenGraphFin n`:
$n - 1 \le 2 |S|$. -/
theorem sub_one_le_two_mul_card_of_isDominatingSet_queenGraphFin {n : ℕ}
    {S : Finset (Fin n × Fin n)}
    (hS : (queenGraphFin n).IsDominatingSet (S : Set (Fin n × Fin n))) : n - 1 ≤ 2 * S.card := by
  classical
  by_cases hle : n - 1 ≤ S.card
  · omega
  have hlt : S.card + 2 ≤ n := by omega
  let R₀ : Finset (Fin n) := Finset.univ \ S.image Prod.fst
  let C₀ : Finset (Fin n) := Finset.univ \ S.image Prod.snd
  have hR₀_card : n - S.card ≤ R₀.card := by
    have hsub : S.image Prod.fst ⊆ Finset.univ := Finset.subset_univ _
    have hsd : R₀.card = (Finset.univ : Finset (Fin n)).card - (S.image Prod.fst).card :=
      Finset.card_sdiff_of_subset hsub
    have himg : (S.image Prod.fst).card ≤ S.card := Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at hsd
    omega
  have hC₀_card : n - S.card ≤ C₀.card := by
    have hsub : S.image Prod.snd ⊆ Finset.univ := Finset.subset_univ _
    have hsd : C₀.card = (Finset.univ : Finset (Fin n)).card - (S.image Prod.snd).card :=
      Finset.card_sdiff_of_subset hsub
    have himg : (S.image Prod.snd).card ≤ S.card := Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at hsd
    omega
  have hR₀_two : 2 ≤ R₀.card := by omega
  have hC₀_two : 2 ≤ C₀.card := by omega
  have hR₀_ne : R₀.Nonempty := Finset.card_pos.mp (by omega)
  have hC₀_ne : C₀.Nonempty := Finset.card_pos.mp (by omega)
  let r₁ : Fin n := R₀.min' hR₀_ne
  let r₂ : Fin n := R₀.max' hR₀_ne
  let c₁ : Fin n := C₀.min' hC₀_ne
  let c₂ : Fin n := C₀.max' hC₀_ne
  have hr₁_mem : r₁ ∈ R₀ := R₀.min'_mem hR₀_ne
  have hr₂_mem : r₂ ∈ R₀ := R₀.max'_mem hR₀_ne
  have hc₁_mem : c₁ ∈ C₀ := C₀.min'_mem hC₀_ne
  have hc₂_mem : c₂ ∈ C₀ := C₀.max'_mem hC₀_ne
  have hr_ne : r₁ ≠ r₂ := by
    intro heq
    have hsub : R₀ ⊆ {r₁} := fun r hr ↦ by
      have h1 : r₁ ≤ r := R₀.min'_le r hr
      have h2 : r ≤ r₂ := R₀.le_max' r hr
      rw [← heq] at h2
      exact Finset.mem_singleton.mpr (le_antisymm h2 h1)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hcard
    omega
  have hc_ne : c₁ ≠ c₂ := by
    intro heq
    have hsub : C₀ ⊆ {c₁} := fun c hc ↦ by
      have h1 : c₁ ≤ c := C₀.min'_le c hc
      have h2 : c ≤ c₂ := C₀.le_max' c hc
      rw [← heq] at h2
      exact Finset.mem_singleton.mpr (le_antisymm h2 h1)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hcard
    omega
  let A : Finset (Fin n × Fin n) := {r₁, r₂} ×ˢ C₀
  let B : Finset (Fin n × Fin n) := R₀ ×ˢ {c₁, c₂}
  let P₀ : Finset (Fin n × Fin n) := A ∪ B
  have hinter : A ∩ B = ({r₁, r₂} : Finset (Fin n)) ×ˢ ({c₁, c₂} : Finset (Fin n)) := by
    ext ⟨r, c⟩
    simp only [A, B, Finset.mem_inter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2.2⟩, fun ⟨hr, hc⟩ ↦ ⟨⟨hr, ?_⟩, ⟨?_, hc⟩⟩⟩
    · rcases hc with rfl | rfl <;> assumption
    · rcases hr with rfl | rfl <;> assumption
  have hP₀_card : P₀.card + 4 = 2 * C₀.card + 2 * R₀.card := by
    have h := Finset.card_union_add_card_inter A B
    have hA : A.card = 2 * C₀.card := by
      simp [A, Finset.card_product, Finset.card_pair hr_ne]
    have hB : B.card = 2 * R₀.card := by
      simp [B, Finset.card_product, Finset.card_pair hc_ne, mul_comm]
    have hAB : (A ∩ B).card = 4 := by
      rw [hinter, Finset.card_product, Finset.card_pair hr_ne, Finset.card_pair hc_ne]
    rw [hA, hB, hAB] at h
    exact h
  have hP₀_bounds : ∀ p ∈ P₀, r₁ ≤ p.1 ∧ p.1 ≤ r₂ ∧ c₁ ≤ p.2 ∧ p.2 ≤ c₂ ∧
      (p.1 = r₁ ∨ p.1 = r₂ ∨ p.2 = c₁ ∨ p.2 = c₂) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpA | hpB
    · obtain ⟨hr, hc⟩ := Finset.mem_product.mp hpA
      have hrR : p.1 ∈ R₀ := by
        rcases Finset.mem_insert.mp hr with h1 | h2
        · exact h1 ▸ hr₁_mem
        · exact (Finset.mem_singleton.mp h2) ▸ hr₂_mem
      refine ⟨R₀.min'_le _ hrR, R₀.le_max' _ hrR, C₀.min'_le _ hc, C₀.le_max' _ hc, ?_⟩
      rcases Finset.mem_insert.mp hr with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp h2))
    · obtain ⟨hr, hc⟩ := Finset.mem_product.mp hpB
      have hcC : p.2 ∈ C₀ := by
        rcases Finset.mem_insert.mp hc with h1 | h2
        · exact h1 ▸ hc₁_mem
        · exact (Finset.mem_singleton.mp h2) ▸ hc₂_mem
      refine ⟨R₀.min'_le _ hr, R₀.le_max' _ hr, C₀.min'_le _ hcC, C₀.le_max' _ hcC, ?_⟩
      rcases Finset.mem_insert.mp hc with h1 | h2
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h2)))
  have hP₀_unocc : ∀ p ∈ P₀, p.1 ∈ R₀ ∧ p.2 ∈ C₀ := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpA | hpB
    · obtain ⟨hr, hc⟩ := Finset.mem_product.mp hpA
      rcases Finset.mem_insert.mp hr with h1 | h2
      · exact ⟨h1 ▸ hr₁_mem, hc⟩
      · exact ⟨(Finset.mem_singleton.mp h2) ▸ hr₂_mem, hc⟩
    · obtain ⟨hr, hc⟩ := Finset.mem_product.mp hpB
      rcases Finset.mem_insert.mp hc with h1 | h2
      · exact ⟨hr, h1 ▸ hc₁_mem⟩
      · exact ⟨hr, (Finset.mem_singleton.mp h2) ▸ hc₂_mem⟩
  let cover : (Fin n × Fin n) → Finset (Fin n × Fin n) := fun q ↦
    (P₀.filter fun p ↦ (p.1 : ℤ) - p.2 = (q.1 : ℤ) - q.2) ∪
      (P₀.filter fun p ↦ (p.1 : ℤ) + p.2 = (q.1 : ℤ) + q.2)
  have hP₀_sub : P₀ ⊆ S.biUnion cover := by
    intro p hpP
    obtain ⟨hpR, hpC⟩ := hP₀_unocc p hpP
    have hpR' : p.1 ∉ S.image Prod.fst := (Finset.mem_sdiff.mp hpR).2
    have hpC' : p.2 ∉ S.image Prod.snd := (Finset.mem_sdiff.mp hpC).2
    have hpS : p ∉ (S : Set (Fin n × Fin n)) := fun hpS ↦
      hpR' (Finset.mem_image.mpr ⟨p, Finset.mem_coe.mp hpS, rfl⟩)
    obtain ⟨q, hqS, hadj⟩ := (isDominatingSet_iff.mp hS p).resolve_left hpS
    have hqS' : q ∈ S := Finset.mem_coe.mp hqS
    have hq1 : p.1 ≠ q.1 := fun h ↦ hpR' (Finset.mem_image.mpr ⟨q, hqS', h.symm⟩)
    have hq2 : p.2 ≠ q.2 := fun h ↦ hpC' (Finset.mem_image.mpr ⟨q, hqS', h.symm⟩)
    rw [queenGraphFin_adj, queenAdj_iff_sub_or_add] at hadj
    have hdiag : (p.1 : ℤ) - p.2 = (q.1 : ℤ) - q.2 ∨ (p.1 : ℤ) + p.2 = (q.1 : ℤ) + q.2 := by
      rcases hadj.2 with h1 | h2 | h3 | h4
      · exact absurd (Fin.ext (by omega)) hq1
      · exact absurd (Fin.ext (by omega)) hq2
      · exact Or.inl h3
      · exact Or.inr h4
    refine Finset.mem_biUnion.mpr ⟨q, hqS', ?_⟩
    rcases hdiag with hd | ha
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpP, hd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP, ha⟩)
  have hcover_le : ∀ q, (cover q).card ≤ 4 := fun q ↦ by
    have h1 := card_filter_sub_eq_le_two r₁ r₂ c₁ c₂ P₀ hP₀_bounds ((q.1 : ℤ) - q.2)
    have h2 := card_filter_add_eq_le_two r₁ r₂ c₁ c₂ P₀ hP₀_bounds ((q.1 : ℤ) + q.2)
    exact (Finset.card_union_le _ _).trans (by omega)
  have hP₀_le : P₀.card ≤ 4 * S.card := by
    calc
      P₀.card ≤ (S.biUnion cover).card := Finset.card_le_card hP₀_sub
      _ ≤ ∑ q ∈ S, (cover q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ S, 4 := Finset.sum_le_sum fun q _ ↦ hcover_le q
      _ = 4 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Spencer's universal lower bound** for any dominating finset $S$ of
`queenGraph (squareBoard n)`: $n - 1 \le 2 |S|$. -/
theorem sub_one_le_two_mul_card_of_isDominatingSet_queenGraph_squareBoard {n : ℕ}
    {S : Finset (squareBoard n)}
    (hS : (queenGraph (squareBoard n)).IsDominatingSet (S : Set (squareBoard n))) :
    n - 1 ≤ 2 * S.card := by
  classical
  let e := queenGraphFinIso n
  have himg : (queenGraphFin n).IsDominatingSet
      ((S.image e : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
    simpa [Finset.coe_image] using (e.isDominatingSet_image_iff (S : Set (squareBoard n))).mpr hS
  have hle := sub_one_le_two_mul_card_of_isDominatingSet_queenGraphFin himg
  have hcard : (S.image e).card ≤ S.card := Finset.card_image_le
  omega

/-- **Spencer's domination number lower bound** on `queenGraphFin n`:
$n - 1 \le 2 \gamma(\mathcal{Q}^{\mathrm{fin}}_n)$. -/
theorem sub_one_le_two_mul_dominationNumber_queenGraphFin (n : ℕ) :
    n - 1 ≤ 2 * (queenGraphFin n).dominationNumber := by
  obtain ⟨S, hS, hcard⟩ := (queenGraphFin n).exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard]
  exact sub_one_le_two_mul_card_of_isDominatingSet_queenGraphFin hS

/-- **Spencer's domination number lower bound** on `queenGraph (squareBoard n)`:
$n - 1 \le 2 \gamma(\mathcal{Q}_n)$. -/
theorem sub_one_le_two_mul_dominationNumber_queenGraph_squareBoard (n : ℕ) :
    n - 1 ≤ 2 * (queenGraph (squareBoard n)).dominationNumber := by
  rw [(queenGraphFinIso n).dominationNumber_eq]
  exact sub_one_le_two_mul_dominationNumber_queenGraphFin n

/-- Integer-division form of Spencer's bound on `queenGraphFin n`:
$\lfloor n / 2 \rfloor \le \gamma(\mathcal{Q}^{\mathrm{fin}}_n)$. -/
theorem div_two_le_dominationNumber_queenGraphFin (n : ℕ) :
    n / 2 ≤ (queenGraphFin n).dominationNumber := by
  have h := sub_one_le_two_mul_dominationNumber_queenGraphFin n
  omega

/-- Integer-division form of Spencer's bound on `queenGraph (squareBoard n)`:
$\lfloor n / 2 \rfloor \le \gamma(\mathcal{Q}_n)$. -/
theorem div_two_le_dominationNumber_queenGraph_squareBoard (n : ℕ) :
    n / 2 ≤ (queenGraph (squareBoard n)).dominationNumber := by
  have h := sub_one_le_two_mul_dominationNumber_queenGraph_squareBoard n
  omega

end SpencerLowerBound

/-! ### 3. Small Exact Values and Order-8 and Order-12 Benchmarks -/

section Benchmarks

/-- An explicit $5$-queen dominating set on `Fin 8 × Fin 8` witnessing
$\gamma(\mathcal{Q}_8) \le 5$. -/
def queenDomSet8 : Finset (Fin 8 × Fin 8) := {(0, 0), (0, 1), (1, 5), (4, 0), (5, 4)}

lemma queenDomSet8_def :
    queenDomSet8 = {(0, 0), (0, 1), (1, 5), (4, 0), (5, 4)} := rfl

@[simp, grind =] lemma card_queenDomSet8 : queenDomSet8.card = 5 := by decide

/-- `queenDomSet8` is a dominating set of `queenGraphFin 8`. -/
theorem isDominatingSet_queenDomSet8 :
    (queenGraphFin 8).IsDominatingSet (queenDomSet8 : Set (Fin 8 × Fin 8)) := by decide

/-- An explicit $6$-queen dominating set on `Fin 12 × Fin 12` witnessing
$\gamma(\mathcal{Q}_{12}) \le 6$. -/
def queenDomSet12 : Finset (Fin 12 × Fin 12) :=
  {(0, 0), (2, 4), (4, 10), (6, 6), (8, 2), (10, 8)}

lemma queenDomSet12_def :
    queenDomSet12 = {(0, 0), (2, 4), (4, 10), (6, 6), (8, 2), (10, 8)} := rfl

@[simp, grind =] lemma card_queenDomSet12 : queenDomSet12.card = 6 := by decide

private lemma odd_subgrid_queenDom12 : ∀ a b : Fin 6,
    (a : ℤ) - b = 0 ∨ (a : ℤ) - b = -1 ∨ (a : ℤ) + b = 2 ∨ (a : ℤ) - b = -3 ∨
      (a : ℤ) + b = 6 ∨ (a : ℤ) + b = 5 ∨ (a : ℤ) - b = 3 ∨ (a : ℤ) + b = 4 ∨
      (a : ℤ) - b = 1 ∨ (a : ℤ) + b = 8 := by
  decide

/-- `queenDomSet12` is a dominating set of `queenGraphFin 12`. -/
theorem isDominatingSet_queenDomSet12 :
    (queenGraphFin 12).IsDominatingSet (queenDomSet12 : Set (Fin 12 × Fin 12)) := by
  rw [SimpleGraph.isDominatingSet_iff]
  rintro ⟨x, y⟩
  refine or_iff_not_imp_left.mpr fun hu ↦ ?_
  have hmem : ∀ q ∈ queenDomSet12, (q : Fin 12 × Fin 12) ∈
      (queenDomSet12 : Set (Fin 12 × Fin 12)) := fun _ h ↦ h
  have hit : ∀ q : Fin 12 × Fin 12, q ∈ queenDomSet12 →
      ((x : ℤ) = q.1 ∨ (y : ℤ) = q.2 ∨
        (x : ℤ) - y = (q.1 : ℤ) - q.2 ∨ (x : ℤ) + y = (q.1 : ℤ) + q.2) →
      ∃ v ∈ (queenDomSet12 : Set (Fin 12 × Fin 12)), (queenGraphFin 12).Adj (x, y) v := by
    intro q hq hline
    have hne : (x, y) ≠ q := fun heq ↦ hu (heq ▸ hmem q hq)
    refine ⟨q, hmem q hq, (queenGraphFin_adj.trans queenAdj_iff_sub_or_add).mpr ?_⟩
    refine ⟨fun heq ↦ ?_, hline⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hq00 : ((0, 0) : Fin 12 × Fin 12) ∈ queenDomSet12 := by simp [queenDomSet12_def]
  have hq24 : ((2, 4) : Fin 12 × Fin 12) ∈ queenDomSet12 := by simp [queenDomSet12_def]
  have hq4a : ((4, 10) : Fin 12 × Fin 12) ∈ queenDomSet12 := by simp [queenDomSet12_def]
  have hq66 : ((6, 6) : Fin 12 × Fin 12) ∈ queenDomSet12 := by simp [queenDomSet12_def]
  have hq82 : ((8, 2) : Fin 12 × Fin 12) ∈ queenDomSet12 := by simp [queenDomSet12_def]
  have hqa8 : ((10, 8) : Fin 12 × Fin 12) ∈ queenDomSet12 := by simp [queenDomSet12_def]
  by_cases hx : x.1 % 2 = 0
  · have hcases : x.1 = 0 ∨ x.1 = 2 ∨ x.1 = 4 ∨ x.1 = 6 ∨ x.1 = 8 ∨ x.1 = 10 := by omega
    rcases hcases with h | h | h | h | h | h
    · exact hit _ hq00 (Or.inl (by dsimp; omega))
    · exact hit _ hq24 (Or.inl (by dsimp; omega))
    · exact hit _ hq4a (Or.inl (by dsimp; omega))
    · exact hit _ hq66 (Or.inl (by dsimp; omega))
    · exact hit _ hq82 (Or.inl (by dsimp; omega))
    · exact hit _ hqa8 (Or.inl (by dsimp; omega))
  · by_cases hy : y.1 % 2 = 0
    · have hcases : y.1 = 0 ∨ y.1 = 2 ∨ y.1 = 4 ∨ y.1 = 6 ∨ y.1 = 8 ∨ y.1 = 10 := by omega
      rcases hcases with h | h | h | h | h | h
      · exact hit _ hq00 (Or.inr (Or.inl (by dsimp; omega)))
      · exact hit _ hq82 (Or.inr (Or.inl (by dsimp; omega)))
      · exact hit _ hq24 (Or.inr (Or.inl (by dsimp; omega)))
      · exact hit _ hq66 (Or.inr (Or.inl (by dsimp; omega)))
      · exact hit _ hqa8 (Or.inr (Or.inl (by dsimp; omega)))
      · exact hit _ hq4a (Or.inr (Or.inl (by dsimp; omega)))
    · have hxN : x.1 = 2 * (x.1 / 2) + 1 := by omega
      have hyN : y.1 = 2 * (y.1 / 2) + 1 := by omega
      have hxZ : (x : ℤ) = 2 * ((x.1 / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hxN
      have hyZ : (y : ℤ) = 2 * ((y.1 / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hyN
      have hodd := odd_subgrid_queenDom12 ⟨x.1 / 2, by omega⟩ ⟨y.1 / 2, by omega⟩
      dsimp at hodd
      rcases hodd with h | h | h | h | h | h | h | h | h | h
      · exact hit _ hq00 (Or.inr (Or.inr (Or.inl (by dsimp; omega))))
      · exact hit _ hq24 (Or.inr (Or.inr (Or.inl (by dsimp; omega))))
      · exact hit _ hq24 (Or.inr (Or.inr (Or.inr (by dsimp; omega))))
      · exact hit _ hq4a (Or.inr (Or.inr (Or.inl (by dsimp; omega))))
      · exact hit _ hq4a (Or.inr (Or.inr (Or.inr (by dsimp; omega))))
      · exact hit _ hq66 (Or.inr (Or.inr (Or.inr (by dsimp; omega))))
      · exact hit _ hq82 (Or.inr (Or.inr (Or.inl (by dsimp; omega))))
      · exact hit _ hq82 (Or.inr (Or.inr (Or.inr (by dsimp; omega))))
      · exact hit _ hqa8 (Or.inr (Or.inr (Or.inl (by dsimp; omega))))
      · exact hit _ hqa8 (Or.inr (Or.inr (Or.inr (by dsimp; omega))))

/-- On the empty $0 \times 0$ board, `queenGraphFin 0` has domination number $0$. -/
theorem dominationNumber_queenGraphFin_zero : (queenGraphFin 0).dominationNumber = 0 :=
  (queenGraphFin 0).dominationNumber_of_isEmpty

/-- On the empty $0 \times 0$ square board, `queenGraph (squareBoard 0)` has domination number $0$.
-/
theorem dominationNumber_queenGraph_squareBoard_zero :
    (queenGraph (squareBoard 0)).dominationNumber = 0 := by
  rw [(queenGraphFinIso 0).dominationNumber_eq]
  exact dominationNumber_queenGraphFin_zero

/-- On the $1 \times 1$ board, `queenGraphFin 1` has domination number $1$. -/
theorem dominationNumber_queenGraphFin_one : (queenGraphFin 1).dominationNumber = 1 := by
  refine le_antisymm ?_ (queenGraphFin 1).one_le_dominationNumber_of_nonempty
  have hdom : (queenGraphFin 1).IsDominatingSet (({(0, 0)} : Finset (Fin 1 × Fin 1)) :
      Set (Fin 1 × Fin 1)) := by decide
  exact ((queenGraphFin 1).dominationNumber_le_of_isDominatingSet hdom).trans_eq (by decide)

/-- On the $1 \times 1$ square board, `queenGraph (squareBoard 1)` has domination number $1$. -/
theorem dominationNumber_queenGraph_squareBoard_one :
    (queenGraph (squareBoard 1)).dominationNumber = 1 := by
  rw [(queenGraphFinIso 1).dominationNumber_eq]
  exact dominationNumber_queenGraphFin_one

/-- On the $2 \times 2$ board, `queenGraphFin 2` has domination number $1$. -/
theorem dominationNumber_queenGraphFin_two : (queenGraphFin 2).dominationNumber = 1 := by
  refine le_antisymm ?_ (queenGraphFin 2).one_le_dominationNumber_of_nonempty
  have hdom : (queenGraphFin 2).IsDominatingSet (({(0, 0)} : Finset (Fin 2 × Fin 2)) :
      Set (Fin 2 × Fin 2)) := by decide
  exact ((queenGraphFin 2).dominationNumber_le_of_isDominatingSet hdom).trans_eq (by decide)

/-- On the $2 \times 2$ square board, `queenGraph (squareBoard 2)` has domination number $1$. -/
theorem dominationNumber_queenGraph_squareBoard_two :
    (queenGraph (squareBoard 2)).dominationNumber = 1 := by
  rw [(queenGraphFinIso 2).dominationNumber_eq]
  exact dominationNumber_queenGraphFin_two

/-- On the $3 \times 3$ board, `queenGraphFin 3` has domination number $1$ (dominated by the center
$(1, 1)$). -/
theorem dominationNumber_queenGraphFin_three : (queenGraphFin 3).dominationNumber = 1 := by
  refine le_antisymm ?_ (queenGraphFin 3).one_le_dominationNumber_of_nonempty
  have hdom : (queenGraphFin 3).IsDominatingSet (({(1, 1)} : Finset (Fin 3 × Fin 3)) :
      Set (Fin 3 × Fin 3)) := by decide
  exact ((queenGraphFin 3).dominationNumber_le_of_isDominatingSet hdom).trans_eq (by decide)

/-- On the $3 \times 3$ square board, `queenGraph (squareBoard 3)` has domination number $1$. -/
theorem dominationNumber_queenGraph_squareBoard_three :
    (queenGraph (squareBoard 3)).dominationNumber = 1 := by
  rw [(queenGraphFinIso 3).dominationNumber_eq]
  exact dominationNumber_queenGraphFin_three

/-- Spencer's lower bound on the $8 \times 8$ board: $4 \le \gamma(\mathcal{Q}^{\mathrm{fin}}_8)$.
-/
theorem four_le_dominationNumber_queenGraphFin_eight :
    4 ≤ (queenGraphFin 8).dominationNumber :=
  by simpa using div_two_le_dominationNumber_queenGraphFin 8

/-- Spencer's lower bound on `squareBoard 8`: $4 \le \gamma(\mathcal{Q}_8)$. -/
theorem four_le_dominationNumber_queenGraph_squareBoard_eight :
    4 ≤ (queenGraph (squareBoard 8)).dominationNumber := by
  rw [(queenGraphFinIso 8).dominationNumber_eq]
  exact four_le_dominationNumber_queenGraphFin_eight

/-- Upper bound on the $8 \times 8$ Queen domination number:
$\gamma(\mathcal{Q}^{\mathrm{fin}}_8) \le 5$. -/
theorem dominationNumber_queenGraphFin_eight_le :
    (queenGraphFin 8).dominationNumber ≤ 5 :=
  ((queenGraphFin 8).dominationNumber_le_of_isDominatingSet isDominatingSet_queenDomSet8).trans_eq
    card_queenDomSet8

/-- Upper bound on the $8 \times 8$ square-board Queen domination number:
$\gamma(\mathcal{Q}_8) \le 5$. -/
theorem dominationNumber_queenGraph_squareBoard_eight_le :
    (queenGraph (squareBoard 8)).dominationNumber ≤ 5 := by
  rw [(queenGraphFinIso 8).dominationNumber_eq]
  exact dominationNumber_queenGraphFin_eight_le

/-- Exact order-$12$ Queen domination number on `Fin 12 × Fin 12`:
$\gamma(\mathcal{Q}^{\mathrm{fin}}_{12}) = 6$. -/
theorem dominationNumber_queenGraphFin_twelve :
    (queenGraphFin 12).dominationNumber = 6 := by
  refine le_antisymm ?_ ?_
  · exact ((queenGraphFin 12).dominationNumber_le_of_isDominatingSet
      isDominatingSet_queenDomSet12).trans_eq card_queenDomSet12
  · simpa using div_two_le_dominationNumber_queenGraphFin 12

/-- Exact order-$12$ Queen domination number on `squareBoard 12`:
$\gamma(\mathcal{Q}_{12}) = 6$. -/
theorem dominationNumber_queenGraph_squareBoard_twelve :
    (queenGraph (squareBoard 12)).dominationNumber = 6 := by
  rw [(queenGraphFinIso 12).dominationNumber_eq]
  exact dominationNumber_queenGraphFin_twelve

end Benchmarks

end Combinatorics.Chessboard
