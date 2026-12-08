module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Meta.Megatheorem

import PaperLib.Combinatorics.GraphMinor.Contraction
import Mathlib.Combinatorics.Compactness

/-!
# The Four Color Theorem for Wagner-Planar Simple Graphs

This module declares the canonical **Four Color Theorem** `megatheorem` for finite Wagner-planar
simple graphs (graphs excluding $K_5$ and $K_{3,3}$ as connected branch-set minors), derives its
key `@[megatheorem_corollary]` consequences across arbitrary (possibly infinite) vertex types, and
establishes (under standard Lean axioms) foundational equivalences, base cases, and
hypothesis-sharpness counterexamples on canonical `SimpleGraph` carriers:

1. **Foundations (under standard Lean axioms) and base cases
   (`prop:sd_four_color_base_and_sharpness`)**:
   - De Bruijn–Erdős compactness (`PaperLib.FourColor.colorable_of_forall_finite_induce`) proved
     via `Finset.rado_selection_subtype`.
   - Decomposition of $4$-colorable graphs into a supremum of two bipartite graphs
     (`PaperLib.FourColor.colorable_four_iff_exists_sup_colorable_two`).
   - Acyclic graphs (forests) on arbitrary vertex types are Wagner-planar and $4$-colorable
     (`PaperLib.FourColor.IsAcyclic.isWagnerPlanar`,
     `PaperLib.FourColor.IsAcyclic.colorable_four`, reusing Mathlib's
     `SimpleGraph.IsAcyclic.colorable_two`).
   - Finite graphs of treewidth at most $3$ are $4$-colorable
     (`PaperLib.FourColor.HasTreewidthLe.colorable_four`).
   - Concrete finite and infinite Wagner-planar base cases: $K_4$ on `Fin 4`
     (`PaperLib.FourColor.isWagnerPlanar_completeGraph_fin4`,
     `PaperLib.FourColor.colorable_four_completeGraph_fin4`,
     `PaperLib.FourColor.chromaticNumber_completeGraph_fin4`) and the doubly infinite integer
     Hasse path `SimpleGraph.hasse ℤ` (`PaperLib.FourColor.colorable_two_hasse_int`,
     `PaperLib.FourColor.colorable_four_hasse_int`).
2. **Sharpness (under standard Lean axioms) and hypothesis-necessity counterexamples
   (`prop:sd_four_color_base_and_sharpness`)**:
   - Dropping Wagner planarity fails on $K_5$:
     `PaperLib.FourColor.chromaticNumber_completeGraph_fin5` and
     `PaperLib.FourColor.not_colorable_four_completeGraph_fin5` (paired with
     `SimpleGraph.not_isWagnerPlanar_completeGraph_fin5`).
   - Tightness of the bound $4$: $K_4$ is Wagner-planar yet not $3$-colorable
     (`PaperLib.FourColor.not_colorable_three_completeGraph_fin4`).
   - Non-converse witness: $K_{3,3}$ is not Wagner-planar yet is $2$-colorable and $4$-colorable
     (`PaperLib.FourColor.not_isWagnerPlanar_completeBipartiteGraph_fin3`,
     `PaperLib.FourColor.colorable_two_completeBipartiteGraph_fin3`,
     `PaperLib.FourColor.colorable_four_completeBipartiteGraph_fin3`).
3. **Canonical Four Color Theorem megatheorem and consequences
   (`thm:sd_four_color`, `cor:sd_four_color_consequences`)**:
   - `PaperLib.FourColor.IsWagnerPlanar.colorable_four`: every finite Wagner-planar simple graph
     is $4$-colorable.
   - `PaperLib.FourColor.IsWagnerPlanar.colorable_four_general`: removal of `[Finite V]` via De
     Bruijn–Erdős compactness.
   - `PaperLib.FourColor.IsWagnerPlanar.chromaticNumber_le_four`: $\chi(G) \le 4$ in `ℕ∞`.
   - `PaperLib.FourColor.IsWagnerPlanar.exists_indepSet_four_mul_card_ge`: existence of an
     independent set of size at least $|V|/4$ on every finite Wagner-planar graph.
   - `PaperLib.FourColor.IsWagnerPlanar.exists_sup_colorable_two`: decomposition as a supremum of
     two $2$-colorable spanning subgraphs.
   - `PaperLib.FourColor.IsWagnerPlanar.colorable_four_of_isMinor`: $4$-colorability of every
     minor of a Wagner-planar graph.

## Main results

* `PaperLib.FourColor.colorable_of_forall_finite_induce`,
  `PaperLib.FourColor.colorable_four_iff_exists_sup_colorable_two`
* `PaperLib.FourColor.IsAcyclic.isWagnerPlanar`, `PaperLib.FourColor.IsAcyclic.colorable_four`,
  `PaperLib.FourColor.HasTreewidthLe.colorable_four`
* `PaperLib.FourColor.isWagnerPlanar_completeGraph_fin4`,
  `PaperLib.FourColor.colorable_four_completeGraph_fin4`,
  `PaperLib.FourColor.chromaticNumber_completeGraph_fin4`,
  `PaperLib.FourColor.colorable_two_hasse_int`,
  `PaperLib.FourColor.colorable_four_hasse_int`
* `PaperLib.FourColor.chromaticNumber_completeGraph_fin5`,
  `PaperLib.FourColor.not_colorable_four_completeGraph_fin5`,
  `PaperLib.FourColor.not_colorable_three_completeGraph_fin4`,
  `PaperLib.FourColor.not_isWagnerPlanar_completeBipartiteGraph_fin3`,
  `PaperLib.FourColor.colorable_two_completeBipartiteGraph_fin3`,
  `PaperLib.FourColor.colorable_four_completeBipartiteGraph_fin3`
* `PaperLib.FourColor.IsWagnerPlanar.colorable_four`
* `PaperLib.FourColor.IsWagnerPlanar.colorable_four_general`,
  `PaperLib.FourColor.IsWagnerPlanar.chromaticNumber_le_four`,
  `PaperLib.FourColor.IsWagnerPlanar.exists_indepSet_four_mul_card_ge`,
  `PaperLib.FourColor.IsWagnerPlanar.exists_sup_colorable_two`,
  `PaperLib.FourColor.IsWagnerPlanar.colorable_four_of_isMinor`

## References

* K. Appel and W. Haken, "Every planar map is four colorable. Part I: Discharging",
  *Illinois J. Math.* 21 (1977), no. 3, 429–490, `doi:10.1215/ijm/1256049011`; and
  K. Appel, W. Haken, and J. Koch, "Part II: Reducibility", *Illinois J. Math.* 21 (1977),
  491–567, `doi:10.1215/ijm/1256049012`.
* N. Robertson, D. P. Sanders, P. Seymour, and R. Thomas, "The Four-Colour Theorem",
  *J. Combin. Theory Ser. B* 70 (1997), no. 1, 2–44, `doi:10.1006/jctb.1997.1750`.
* G. Gonthier, "Formal Proof—The Four-Color Theorem", *Notices Amer. Math. Soc.* 55 (2008),
  no. 11, 1382–1393.
* K. Wagner, "Über eine Eigenschaft der ebenen Komplexe", *Math. Ann.* 114 (1937), 570–590,
  `doi:10.1007/bf01594196`.
* N. G. de Bruijn and P. Erdős, "A colour problem for infinite graphs and a problem in the theory
  of relations", *Nederl. Akad. Wetensch. Proc. Ser. A* 54 (*Indag. Math.* 13) (1951), 371–373.
* G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC, 2008,
  `doi:10.1201/9780429438868`.
-/

public section

namespace PaperLib.FourColor

open _root_.SimpleGraph

section StandardAxiomsFoundations

/-- **De Bruijn–Erdős compactness theorem**: a simple graph `G` on an arbitrary vertex type `V` is
`k`-colorable whenever every finite induced subgraph `G.induce (S : Set V)` is `k`-colorable. -/
theorem colorable_of_forall_finite_induce {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : ∀ S : Finset V, (G.induce (S : Set V)).Colorable k) : G.Colorable k := by
  classical
  let g : (S : Finset V) → (x : S) → Fin k := fun S x ↦ (h S).some ⟨x.1, x.2⟩
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype (β := fun _ : V ↦ Fin k) g
  refine ⟨Coloring.mk χ fun {u v} hadj ↦ ?_⟩
  let S : Finset V := {u, v}
  obtain ⟨T, hST, hagree⟩ := hχ S
  have huS : u ∈ S := Finset.mem_insert_self u {v}
  have hvS : v ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have hu := hagree ⟨u, huS⟩
  have hv := hagree ⟨v, hvS⟩
  rw [hu, hv]
  exact (h T).some.valid (v := ⟨u, hST huS⟩) (w := ⟨v, hST hvS⟩) hadj

/-- A simple graph `G` is `4`-colorable if and only if it is the supremum of two `2`-colorable
(bipartite) simple graphs on the same vertex type `V`. -/
theorem colorable_four_iff_exists_sup_colorable_two {V : Type*} {G : SimpleGraph V} :
    G.Colorable 4 ↔
      ∃ B₁ B₂ : SimpleGraph V, G = B₁ ⊔ B₂ ∧ B₁.Colorable 2 ∧ B₂.Colorable 2 := by
  constructor
  · rintro ⟨c⟩
    let b₁ : V → Fin 2 := fun v ↦ ⟨(c v).val / 2, by omega⟩
    let b₂ : V → Fin 2 := fun v ↦ ⟨(c v).val % 2, by omega⟩
    let B₁ : SimpleGraph V :=
      { Adj := fun u v ↦ G.Adj u v ∧ b₁ u ≠ b₁ v
        symm := ⟨fun _ _ ⟨hadj, hne⟩ ↦ ⟨hadj.symm, hne.symm⟩⟩
        loopless := ⟨fun _ ⟨_, hne⟩ ↦ hne rfl⟩ }
    let B₂ : SimpleGraph V :=
      { Adj := fun u v ↦ G.Adj u v ∧ b₂ u ≠ b₂ v
        symm := ⟨fun _ _ ⟨hadj, hne⟩ ↦ ⟨hadj.symm, hne.symm⟩⟩
        loopless := ⟨fun _ ⟨_, hne⟩ ↦ hne rfl⟩ }
    refine ⟨B₁, B₂, ?_, ⟨Coloring.mk b₁ fun h ↦ h.2⟩, ⟨Coloring.mk b₂ fun h ↦ h.2⟩⟩
    ext u v
    simp only [sup_adj, B₁, B₂]
    constructor
    · intro hadj
      have hne : (c u).val ≠ (c v).val := Fin.val_ne_of_ne (c.valid hadj)
      by_cases hdiv : (c u).val / 2 = (c v).val / 2
      · right
        exact ⟨hadj, fun hmod ↦ hne (by
          have hmod' : (c u).val % 2 = (c v).val % 2 := congrArg Fin.val hmod
          omega)⟩
      · left
        exact ⟨hadj, fun h ↦ hdiv (congrArg Fin.val h)⟩
    · rintro (⟨hadj, _⟩ | ⟨hadj, _⟩)
      · exact hadj
      · exact hadj
  · rintro ⟨B₁, B₂, rfl, ⟨c₁⟩, ⟨c₂⟩⟩
    let c : V → Fin 4 := fun v ↦ ⟨2 * (c₁ v).val + (c₂ v).val, by omega⟩
    refine ⟨Coloring.mk c fun {u v} hadj ↦ ?_⟩
    simp only [ne_eq, Fin.ext_iff, c]
    rcases hadj with h₁ | h₂
    · have hne : (c₁ u).val ≠ (c₁ v).val := Fin.val_ne_of_ne (c₁.valid h₁)
      omega
    · have hne : (c₂ u).val ≠ (c₂ v).val := Fin.val_ne_of_ne (c₂.valid h₂)
      omega

private lemma isMinor_completeGraph_fin3_completeGraph_fin5 :
    IsMinor (completeGraph (Fin 3)) (completeGraph (Fin 5)) :=
  IsMinor.of_injective_of_adj (f := Fin.castLE (by decide))
    (Fin.castLE_injective _) fun _ _ hne ↦ (Fin.castLE_injective _).ne hne

private lemma isMinor_completeGraph_fin3_completeBipartiteGraph_fin3 :
    IsMinor (completeGraph (Fin 3)) (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  let B : Fin 3 → Set (Fin 3 ⊕ Fin 3) := fun
    | 0 => {Sum.inl 0}
    | 1 => {Sum.inr 0}
    | 2 => {Sum.inl 1, Sum.inr 1}
  refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i <;> simp [B]
  · intro i
    fin_cases i
    · exact (connected_iff _).mpr
        ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ by simp_all [B], ⟨⟨Sum.inl 0, by simp [B]⟩⟩⟩
    · exact (connected_iff _).mpr
        ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ by simp_all [B], ⟨⟨Sum.inr 0, by simp [B]⟩⟩⟩
    · refine (connected_iff _).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨Sum.inl 1, by simp [B]⟩⟩⟩
      have hadj : ((completeBipartiteGraph (Fin 3) (Fin 3)).induce (B 2)).Adj
          ⟨Sum.inl 1, by simp [B]⟩ ⟨Sum.inr 1, by simp [B]⟩ := by simp
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact .refl _
      · exact hadj.reachable
      · exact hadj.symm.reachable
      · exact .refl _
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [B, Set.disjoint_left]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨Sum.inl 0, by simp [B], Sum.inr 0, by simp [B], by simp⟩
    · exact ⟨Sum.inl 0, by simp [B], Sum.inr 1, by simp [B], by simp⟩
    · exact ⟨Sum.inr 0, by simp [B], Sum.inl 0, by simp [B], by simp⟩
    · exact absurd rfl hij
    · exact ⟨Sum.inr 0, by simp [B], Sum.inl 1, by simp [B], by simp⟩
    · exact ⟨Sum.inr 1, by simp [B], Sum.inl 0, by simp [B], by simp⟩
    · exact ⟨Sum.inl 1, by simp [B], Sum.inr 0, by simp [B], by simp⟩
    · exact absurd rfl hij

/-- Every acyclic simple graph (forest) on an arbitrary vertex type `V` is Wagner-planar. -/
theorem IsAcyclic.isWagnerPlanar {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.IsWagnerPlanar := by
  have h3 : ¬ IsMinor (completeGraph (Fin 3)) G :=
    isAcyclic_iff_not_isMinor_completeGraph_fin3.mp hG
  exact ⟨fun h5 ↦ h3 (isMinor_completeGraph_fin3_completeGraph_fin5.trans h5),
    fun h33 ↦ h3 (isMinor_completeGraph_fin3_completeBipartiteGraph_fin3.trans h33)⟩

/-- Every acyclic simple graph (forest) on an arbitrary vertex type `V` is `4`-colorable. -/
theorem IsAcyclic.colorable_four {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.Colorable 4 :=
  hG.colorable_two.mono (by decide)

/-- Every finite simple graph of treewidth at most `3` is `4`-colorable in Lean with standard
axioms. -/
theorem HasTreewidthLe.colorable_four {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.HasTreewidthLe 3) : G.Colorable 4 :=
  G.colorable_treewidth_add_one.mono
    (Nat.add_le_add_right (treewidth_le_iff_hasTreewidthLe.mpr hG) 1)

/-- The complete graph $K_4$ on `Fin 4` is Wagner-planar. -/
theorem isWagnerPlanar_completeGraph_fin4 : (completeGraph (Fin 4)).IsWagnerPlanar :=
  isWagnerPlanar_of_card_le_four (completeGraph (Fin 4)) (by simp)

/-- The complete graph $K_4$ on `Fin 4` is `4`-colorable. -/
theorem colorable_four_completeGraph_fin4 : (completeGraph (Fin 4)).Colorable 4 :=
  ⟨Coloring.mk id fun h ↦ h⟩

/-- The complete graph $K_4$ on `Fin 4` has chromatic number `4`. -/
theorem chromaticNumber_completeGraph_fin4 : (completeGraph (Fin 4)).chromaticNumber = 4 := by
  simp

/-- The doubly infinite integer Hasse path graph `SimpleGraph.hasse ℤ` is `2`-colorable. -/
theorem colorable_two_hasse_int : (hasse ℤ).Colorable 2 := by
  refine ⟨Coloring.mk (fun n : ℤ ↦ ⟨(n % 2).toNat, by omega⟩) fun {m n} hadj ↦ ?_⟩
  rcases adj_hasse_int_iff.mp hadj with rfl | rfl <;>
    simp only [ne_eq, Fin.ext_iff] <;> omega

/-- The doubly infinite integer Hasse path graph `SimpleGraph.hasse ℤ` is `4`-colorable. -/
theorem colorable_four_hasse_int : (hasse ℤ).Colorable 4 :=
  colorable_two_hasse_int.mono (by decide)

end StandardAxiomsFoundations

section StandardAxiomsSharpness

/-- The complete graph $K_5$ on `Fin 5` has chromatic number `5`. -/
theorem chromaticNumber_completeGraph_fin5 : (completeGraph (Fin 5)).chromaticNumber = 5 := by
  simp

/-- Sharpness witness for Wagner planarity: the complete graph $K_5$ on `Fin 5` is not
`4`-colorable (paired with `SimpleGraph.not_isWagnerPlanar_completeGraph_fin5`). -/
theorem not_colorable_four_completeGraph_fin5 : ¬ (completeGraph (Fin 5)).Colorable 4 := by
  intro h
  have hle := h.chromaticNumber_le
  rw [chromaticNumber_completeGraph_fin5] at hle
  norm_cast at hle

/-- Tightness of the color bound `4`: the Wagner-planar complete graph $K_4$ on `Fin 4` is not
`3`-colorable. -/
theorem not_colorable_three_completeGraph_fin4 : ¬ (completeGraph (Fin 4)).Colorable 3 := by
  intro h
  have hle := h.chromaticNumber_le
  rw [chromaticNumber_completeGraph_fin4] at hle
  norm_cast at hle

/-- The complete bipartite graph $K_{3,3}$ on `Fin 3 ⊕ Fin 3` is not Wagner-planar. -/
theorem not_isWagnerPlanar_completeBipartiteGraph_fin3 :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsWagnerPlanar :=
  fun h ↦ h.not_isMinor_completeBipartiteGraph_fin3 (IsMinor.refl _)

/-- The complete bipartite graph $K_{3,3}$ on `Fin 3 ⊕ Fin 3` is `2`-colorable. -/
theorem colorable_two_completeBipartiteGraph_fin3 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Colorable 2 := by
  refine ⟨Coloring.mk (fun v : Fin 3 ⊕ Fin 3 ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) v) ?_⟩
  intro u v hadj
  cases u <;> cases v <;> simp at hadj ⊢

/-- Non-converse witness: the non-Wagner-planar complete bipartite graph $K_{3,3}$ is nevertheless
`4`-colorable, showing that `4`-colorability does not imply Wagner planarity. -/
theorem colorable_four_completeBipartiteGraph_fin3 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Colorable 4 :=
  colorable_two_completeBipartiteGraph_fin3.mono (by decide)

end StandardAxiomsSharpness

section FourColorTheorem

/-- **The Four Color Theorem** (K. Appel and W. Haken, "Every planar map is four colorable. Part I:
Discharging", *Illinois J. Math.* 21 (1977), no. 3, 429–490, `doi:10.1215/ijm/1256049011`;
K. Appel, W. Haken, and J. Koch, "Part II: Reducibility", *Illinois J. Math.* 21 (1977), 491–567,
`doi:10.1215/ijm/1256049012`; N. Robertson, D. P. Sanders, P. Seymour, and R. Thomas, "The
Four-Colour Theorem", *J. Combin. Theory Ser. B* 70 (1997), no. 1, 2–44,
`doi:10.1006/jctb.1997.1750`; combined with K. Wagner, "Über eine Eigenschaft der ebenen Komplexe",
*Math. Ann.* 114 (1937), 570–590, `doi:10.1007/bf01594196`; see also G. Gonthier, "Formal
Proof—The Four-Color Theorem", *Notices Amer. Math. Soc.* 55 (2008), no. 11, 1382–1393): every
finite Wagner-planar simple graph (excluding $K_5$ and $K_{3,3}$ as connected branch-set minors) is
`4`-colorable. -/
megatheorem IsWagnerPlanar.colorable_four {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) : G.Colorable 4

/-- Every Wagner-planar simple graph on an arbitrary (possibly infinite) vertex type `V` is
`4`-colorable, by combining the finite Four Color Theorem with De Bruijn–Erdős compactness. -/
@[megatheorem_corollary]
theorem IsWagnerPlanar.colorable_four_general {V : Type*} {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) : G.Colorable 4 :=
  colorable_of_forall_finite_induce fun S ↦
    IsWagnerPlanar.colorable_four (hG.of_isMinor (isMinor_induce G (S : Set V)))

/-- Every Wagner-planar simple graph on an arbitrary vertex type `V` has chromatic number at most
`4` in `ℕ∞`. -/
@[megatheorem_corollary]
theorem IsWagnerPlanar.chromaticNumber_le_four {V : Type*} {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) : G.chromaticNumber ≤ 4 :=
  (IsWagnerPlanar.colorable_four_general hG).chromaticNumber_le

/-- Every finite Wagner-planar simple graph `G` on `V` admits an independent vertex subset
`s : Finset V` satisfying `Fintype.card V ≤ 4 * s.card`. -/
@[megatheorem_corollary]
theorem IsWagnerPlanar.exists_indepSet_four_mul_card_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) :
    ∃ s : Finset V, G.IsIndepSet (s : Set V) ∧ Fintype.card V ≤ 4 * s.card := by
  classical
  obtain ⟨c⟩ := IsWagnerPlanar.colorable_four hG
  let S : Fin 4 → Finset V := fun i ↦ Finset.univ.filter (fun v ↦ c v = i)
  have hsum : ∑ i : Fin 4, (S i).card = Fintype.card V := by
    simpa [S] using (Finset.card_eq_sum_card_fiberwise (f := fun v ↦ c v)
      (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin 4)))
      (fun _ _ ↦ Finset.mem_univ _)).symm
  have hex : ∃ i : Fin 4, Fintype.card V ≤ 4 * (S i).card := by
    by_contra! hlt
    have hsum_lt : ∑ i : Fin 4, 4 * (S i).card < ∑ _i : Fin 4, Fintype.card V :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin 4)) fun i _ ↦ hlt i
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_lt
    omega
  obtain ⟨i, hi⟩ := hex
  refine ⟨S i, ?_, hi⟩
  intro u hu v hv _ hadj
  simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
  exact c.valid hadj (hu.trans hv.symm)

/-- Every Wagner-planar simple graph on an arbitrary vertex type `V` is the supremum of two
`2`-colorable (bipartite) simple graphs on `V`. -/
@[megatheorem_corollary]
theorem IsWagnerPlanar.exists_sup_colorable_two {V : Type*} {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) :
    ∃ B₁ B₂ : SimpleGraph V, G = B₁ ⊔ B₂ ∧ B₁.Colorable 2 ∧ B₂.Colorable 2 :=
  colorable_four_iff_exists_sup_colorable_two.mp (IsWagnerPlanar.colorable_four_general hG)

/-- Every minor of a Wagner-planar simple graph is `4`-colorable. -/
@[megatheorem_corollary]
theorem IsWagnerPlanar.colorable_four_of_isMinor {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.IsWagnerPlanar) (hHG : IsMinor H G) : H.Colorable 4 :=
  IsWagnerPlanar.colorable_four_general (hG.of_isMinor hHG)

end FourColorTheorem

end PaperLib.FourColor
