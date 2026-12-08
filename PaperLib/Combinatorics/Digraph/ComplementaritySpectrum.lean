module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.MetricGirth
public import PaperLib.Combinatorics.Digraph.SpectralRadius
public import PaperLib.LinearAlgebra.Matrix.ComplementaritySpectrum

import Mathlib.Data.List.TFAE
import Mathlib.Data.Set.Card
import Mathlib.Tactic.TFAE

/-!
# Complementarity Spectrum of Finite Directed Graphs

This module develops the complementarity spectrum `Digraph.complSpectrum` of finite directed graphs
(`Digraph V`, permitting self-loops unless looplessness is assumed explicitly) via the adjacency
matrix complementarity spectrum `(adjMatrix D ℝ).complSpectrum`, bridging `Matrix.complSpectrum`
with strongly connected induced subdigraphs, strongly connected components (`Digraph.SCC`), directed
cycles (`Digraph.directedCycle`), and the `[0, 1)` spectral gap:

1. **Complementarity spectrum of a digraph (`Digraph.complSpectrum`)**:
   definition via `adjMatrix D ℝ`, nonnegativity, finiteness, nonemptiness on `[Nonempty V]`,
   boundedness by `D.spectralRadius` with `sSup D.complSpectrum = D.spectralRadius`,
   isomorphism invariance (`Digraph.Iso.complSpectrum_eq`), converse invariance
   (`Digraph.complSpectrum_reverse`), and containment of `D.spectralRadius` and
   `(D.induce S).spectralRadius`.
2. **Strongly connected induced subdigraph and SCC decompositions**:
   characterization `Digraph.mem_complSpectrum_iff_exists_induce_isStronglyConnected` showing that
   `r ∈ D.complSpectrum` iff `r = (D.induce S).spectralRadius` for some nonempty vertex subset `S`
   whose induced subdigraph is strongly connected (`complSpectrum_eq_image_stronglyConnected`),
   induced monotonicity `complSpectrum_induce_subset`, and the strongly connected component union
   decomposition `Digraph.complSpectrum_eq_iUnion_scc`.
3. **Directed-cycle predicate (`Digraph.IsCycleDigraph`), cyclic extraction, and spectral
   classifications (`ncard = 1`, `ncard = 2`, `ncard = 3`)**:
   extraction of an induced directed cycle of minimal length (via `Digraph.egirth`) in any finite
   non-acyclic loopless digraph
   (`Digraph.IsLoopless.exists_induce_iso_directedCycle_of_not_isAcyclic`), containment of `0` and
   `1` in `D.complSpectrum`, characterization `D.IsCycleDigraph ↔ D.spectralRadius = 1` for
   finite strongly connected digraphs on at least two vertices, three-way `List.TFAE`
   classifications for `D.complSpectrum = {0}` and `D.complSpectrum = {0, 1}`, unconditional
   necessity (`→`) of isolated/cyclic proper strongly connected induced subdigraphs when
   `D.complSpectrum.ncard = 3`, and the sharp two-way equivalence when `D` is finite, loopless,
   strongly connected on at least two vertices, and not itself a directed cycle.
4. **Non-vacuity and sharpness witnesses on `Fin 3`**:
   explicit calculations on `directedCycle 3` (showing why `¬ D.IsCycleDigraph` is sharp for the
   two-way `ncard = 3` equivalence) and `directedCycle 3` plus a chord `0 → 2` (a loopless strongly
   connected non-cycle digraph whose proper strongly connected induced subdigraphs are singletons
   and directed cycles, giving `complSpectrum = {0, 1, ρ}` of cardinality `3`).

## Main declarations

- `Digraph.complSpectrum`, `Digraph.complSpectrum_def`, `Digraph.mem_complSpectrum_iff`,
  `Digraph.complSpectrum_isEmpty`, `Digraph.nonneg_of_mem_complSpectrum`,
  `Digraph.complSpectrum_finite`, `Digraph.complSpectrum_nonempty`,
  `Digraph.le_spectralRadius_of_mem_complSpectrum`, `Digraph.sSup_complSpectrum_eq_spectralRadius`,
  `Digraph.spectralRadius_mem_complSpectrum`, `Digraph.complSpectrum_reverse`,
  `Digraph.Iso.complSpectrum_eq`, `Digraph.complSpectrum_induce_subset`,
  `Digraph.spectralRadius_induce_mem_complSpectrum`
- `Digraph.mem_complSpectrum_iff_exists_induce_isStronglyConnected`,
  `Digraph.complSpectrum_eq_image_stronglyConnected`, `Digraph.complSpectrum_eq_iUnion_scc`
- `Digraph.IsCycleDigraph`, `Digraph.isCycleDigraph_directedCycle`,
  `Digraph.IsCycleDigraph.isLoopless`, `Digraph.IsCycleDigraph.isStronglyConnected`,
  `Digraph.IsCycleDigraph.nontrivial`, `Digraph.IsCycleDigraph.spectralRadius_eq_one`,
  `Digraph.Iso.isCycleDigraph_iff`, `Digraph.IsCycleDigraph.complSpectrum_eq`,
  `Digraph.IsLoopless.exists_induce_iso_directedCycle_of_not_isAcyclic`,
  `Digraph.zero_mem_complSpectrum_of_isLoopless`, `Digraph.one_mem_complSpectrum_of_not_isAcyclic`,
  `Digraph.IsStronglyConnected.isCycleDigraph_iff_spectralRadius_eq_one`,
  `Digraph.tfae_complSpectrum_eq_singleton_zero`, `Digraph.tfae_complSpectrum_eq_zero_one`,
  `Digraph.forall_subsingleton_or_isCycleDigraph_of_ncard_complSpectrum_eq_three`,
  `Digraph.ncard_complSpectrum_eq_three_iff`
- `Digraph.directedCycle_three_complSpectrum`,
  `Digraph.exists_fin_three_ncard_complSpectrum_eq_three`
-/

@[expose] public section

open Finset Function Relation
open scoped Matrix
open PaperLib.Digraph (adjMatrix adjMatrix_apply)

namespace Digraph

/-! ### 1. Complementarity Spectrum of Finite Digraphs -/

section BasicComplSpectrum

variable {V W : Type*}

/-- The complementarity spectrum of a finite directed graph `D`, defined as
`(adjMatrix D ℝ).complSpectrum`. -/
noncomputable def complSpectrum [Fintype V] (D : Digraph V) : Set ℝ :=
  (adjMatrix D ℝ).complSpectrum

lemma complSpectrum_def [Fintype V] (D : Digraph V) :
    D.complSpectrum = (adjMatrix D ℝ).complSpectrum := rfl

@[simp, grind =] theorem mem_complSpectrum_iff [Fintype V] (D : Digraph V) (r : ℝ) :
    r ∈ D.complSpectrum ↔ r ∈ (adjMatrix D ℝ).complSpectrum := Iff.rfl

private lemma adjMatrix_nonneg' (D : Digraph V) (i j : V) : 0 ≤ adjMatrix D ℝ i j := by
  classical
  simp only [adjMatrix_apply]
  split_ifs <;> norm_num

private lemma adjMatrix_induce (D : Digraph V) (S : Set V) :
    adjMatrix (D.induce S) ℝ = Matrix.submatrixClass (adjMatrix D ℝ) S := by
  classical
  ext u v
  simp [Matrix.submatrixClass_apply, adjMatrix_apply]

/-- On an empty vertex type, `D.complSpectrum` is empty. -/
@[simp] theorem complSpectrum_isEmpty [Fintype V] [IsEmpty V] (D : Digraph V) :
    D.complSpectrum = ∅ :=
  Matrix.complSpectrum_isEmpty (adjMatrix D ℝ)

/-- Every element of `D.complSpectrum` is nonnegative. -/
theorem nonneg_of_mem_complSpectrum [Fintype V] {D : Digraph V} {r : ℝ} (hr : r ∈ D.complSpectrum) :
    0 ≤ r :=
  Matrix.nonneg_of_mem_complSpectrum_of_nonneg (adjMatrix_nonneg' D) hr

/-- The complementarity spectrum of any finite digraph is finite. -/
theorem complSpectrum_finite [Fintype V] (D : Digraph V) : D.complSpectrum.Finite :=
  Matrix.complSpectrum_finite_of_nonneg (adjMatrix_nonneg' D)

/-- The complementarity spectrum of any finite digraph on a nonempty vertex type is nonempty. -/
theorem complSpectrum_nonempty [Fintype V] [Nonempty V] (D : Digraph V) :
    D.complSpectrum.Nonempty :=
  Matrix.complSpectrum_nonempty_of_nonneg (adjMatrix_nonneg' D)

/-- Every complementarity eigenvalue of a finite digraph is at most `D.spectralRadius`. -/
theorem le_spectralRadius_of_mem_complSpectrum [Fintype V] {D : Digraph V} {r : ℝ}
    (hr : r ∈ D.complSpectrum) : r ≤ D.spectralRadius :=
  Matrix.le_perronRoot_of_mem_complSpectrum (adjMatrix_nonneg' D) hr

/-- On a nonempty finite vertex type, `sSup D.complSpectrum = D.spectralRadius`. -/
theorem sSup_complSpectrum_eq_spectralRadius [Fintype V] [Nonempty V] (D : Digraph V) :
    sSup D.complSpectrum = D.spectralRadius :=
  Matrix.sSup_complSpectrum_eq_perronRoot (adjMatrix_nonneg' D)

/-- The adjacency spectral radius `D.spectralRadius` always belongs to `D.complSpectrum` when `V`
is nonempty. -/
theorem spectralRadius_mem_complSpectrum [Fintype V] [Nonempty V] (D : Digraph V) :
    D.spectralRadius ∈ D.complSpectrum :=
  Matrix.perronRoot_mem_complSpectrum_of_nonneg (adjMatrix_nonneg' D)

/-- Arc reversal preserves the complementarity spectrum: `D.reverse.complSpectrum =
D.complSpectrum`. -/
@[simp, grind =] theorem complSpectrum_reverse [Fintype V] (D : Digraph V) :
    D.reverse.complSpectrum = D.complSpectrum := by
  rw [complSpectrum_def, complSpectrum_def, ← adjMatrix_transpose]
  exact Matrix.complSpectrum_transpose_of_nonneg (adjMatrix_nonneg' D)

/-- Isomorphic finite digraphs have identical complementarity spectra. -/
theorem Iso.complSpectrum_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.complSpectrum = E.complSpectrum := by
  rw [complSpectrum_def, complSpectrum_def, ← φ.adjMatrix_submatrix]
  exact Matrix.complSpectrum_reindex φ.toEquiv (adjMatrix E ℝ)

/-- The complementarity spectrum of any induced subdigraph `D.induce S` is contained in
`D.complSpectrum`. -/
theorem complSpectrum_induce_subset [Fintype V] (D : Digraph V) (S : Set V) [Fintype S] :
    (D.induce S).complSpectrum ⊆ D.complSpectrum := by
  rw [complSpectrum_def, complSpectrum_def, adjMatrix_induce]
  exact Matrix.complSpectrum_submatrixClass_subset (adjMatrix_nonneg' D) S

/-- The adjacency spectral radius of any nonempty induced subdigraph lies in `D.complSpectrum`. -/
theorem spectralRadius_induce_mem_complSpectrum [Fintype V] (D : Digraph V) {S : Set V}
    [Fintype S] (hS : S.Nonempty) : (D.induce S).spectralRadius ∈ D.complSpectrum := by
  have _ : Nonempty S := ⟨⟨hS.some, hS.some_mem⟩⟩
  exact D.complSpectrum_induce_subset S (D.induce S).spectralRadius_mem_complSpectrum

end BasicComplSpectrum

/-! ### 2. Strongly Connected Induced Subdigraph and SCC Decompositions -/

section SubdigraphAndSCC

variable {V : Type*}

private theorem reflTransGen_map_of_hom {U W : Type*} {G : Digraph U} {H : Digraph W}
    (f : G.Hom H) {a b : U} (hab : ReflTransGen G.Adj a b) :
    ReflTransGen H.Adj (f a) (f b) := by
  induction hab with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail (f.map_rel hxy)

private theorem Iso.isStronglyConnected_iff' {U W : Type*} {G : Digraph U} {H : Digraph W}
    (φ : G.Iso H) : G.IsStronglyConnected ↔ H.IsStronglyConnected := by
  constructor
  · intro hG x y
    have h := reflTransGen_map_of_hom φ.toRelEmbedding.toRelHom (hG (φ.symm x) (φ.symm y))
    simpa only [RelEmbedding.coe_toRelHom, RelIso.coe_toRelEmbedding, φ.apply_symm_apply] using h
  · intro hH u v
    have h := reflTransGen_map_of_hom φ.symm.toRelEmbedding.toRelHom (hH (φ u) (φ v))
    simpa only [RelEmbedding.coe_toRelHom, RelIso.coe_toRelEmbedding, φ.symm_apply_apply] using h

private theorem reflTransGen_induce_val {D : Digraph V} {S : Set V} {a b : S}
    (hab : ReflTransGen (D.induce S).Adj a b) : ReflTransGen D.Adj a.1 b.1 := by
  induction hab with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail (induce_adj.mp hxy)

private def induceIsoOfEq (D : Digraph V) {S T : Set V} (h : S = T) :
    (D.induce S).Iso (D.induce T) where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by intro a b; simp only [induce_adj]; rfl

@[instance_reducible]
private noncomputable def unique_of_subsingleton_nonempty {α : Type*} (hsub : Subsingleton α)
    (hne : Nonempty α) : Unique α :=
  ⟨⟨hne.some⟩, fun a ↦ hsub.elim a hne.some⟩

/-- **Induced strongly connected subdigraph characterization**: `r ∈ D.complSpectrum` if and only if
`r = (D.induce S).spectralRadius` for some nonempty vertex subset `S : Set V` whose induced
subdigraph `D.induce S` is strongly connected. -/
theorem mem_complSpectrum_iff_exists_induce_isStronglyConnected [Fintype V] {D : Digraph V}
    {r : ℝ} :
    r ∈ D.complSpectrum ↔
      ∃ (S : Set V) (_ : Fintype S),
        S.Nonempty ∧ (D.induce S).IsStronglyConnected ∧ (D.induce S).spectralRadius = r := by
  classical
  rw [mem_complSpectrum_iff, Matrix.mem_complSpectrum_iff_exists_finset_submatrix
    (adjMatrix_nonneg' D)]
  constructor
  · rintro ⟨S, hS_ne, hS_irr, hS_rad⟩
    refine ⟨(S : Set V), inferInstance, Finset.coe_nonempty.mpr hS_ne, ?_, ?_⟩
    · rcases hS_irr with hcard | hirr
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
        have _ : Unique (({v} : Finset V) : Set V) :=
          ⟨⟨⟨v, by simp⟩⟩, fun a ↦ Subtype.ext (by simpa using a.2)⟩
        exact isStronglyConnected_of_subsingleton _
      · rw [← adjMatrix_induce] at hirr
        exact ((isIrreducible_adjMatrix_iff (D.induce (S : Set V))).mp hirr).1
    · rwa [spectralRadius_def, adjMatrix_induce]
  · rintro ⟨S, hFinS, hS_ne, hS_sc, hS_rad⟩
    let S' : Finset V := @Set.toFinset V S hFinS
    have hS'_coe : (S' : Set V) = S := @Set.coe_toFinset V S hFinS
    have hS'_ne : S'.Nonempty := Finset.coe_nonempty.mp (hS'_coe ▸ hS_ne)
    let hiso : (D.induce (S' : Set V)).Iso (D.induce S) := induceIsoOfEq D hS'_coe
    refine ⟨S', hS'_ne, ?_, ?_⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hS'_ne.card_pos) with h1 | hgt1
      · exact Or.inl h1.symm
      · right
        obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S'.card)
        have _ : Nontrivial (S' : Set V) :=
          ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (congrArg Subtype.val h)⟩⟩
        have hsc' : (D.induce (S' : Set V)).IsStronglyConnected :=
          hiso.isStronglyConnected_iff'.mpr hS_sc
        rw [← adjMatrix_induce]
        exact hsc'.isIrreducible_adjMatrix
    · rw [← hS_rad, ← hiso.spectralRadius_eq, spectralRadius_def, adjMatrix_induce]

/-- `D.complSpectrum` equals the set of spectral radii of all nonempty strongly connected induced
subdigraphs of `D`. -/
theorem complSpectrum_eq_image_stronglyConnected [Fintype V] (D : Digraph V) :
    D.complSpectrum =
      {r : ℝ | ∃ (S : Set V) (_ : Fintype S),
        S.Nonempty ∧ (D.induce S).IsStronglyConnected ∧ (D.induce S).spectralRadius = r} :=
  Set.ext fun _ ↦ mem_complSpectrum_iff_exists_induce_isStronglyConnected

private lemma nonempty_stronglyConnected_subset_scc {D : Digraph V} {S : Set V}
    (hSne : S.Nonempty) (hSsc : (D.induce S).IsStronglyConnected) :
    ∃ C : D.SCC, S ⊆ C.carrier := by
  obtain ⟨v₀, hv₀⟩ := hSne
  refine ⟨D.toSCC v₀, fun v hv ↦ ?_⟩
  rw [SCC.mem_carrier, toSCC_eq_iff]
  exact ⟨reflTransGen_induce_val (hSsc ⟨v, hv⟩ ⟨v₀, hv₀⟩),
    reflTransGen_induce_val (hSsc ⟨v₀, hv₀⟩ ⟨v, hv⟩)⟩

/-- **Strongly connected component union formula**: the complementarity spectrum of a finite
digraph is the union of the complementarity spectra of its strongly connected components:
`D.complSpectrum = ⋃ C : D.SCC, (D.induce (C.finset : Set V)).complSpectrum`. -/
theorem complSpectrum_eq_iUnion_scc [Fintype V] (D : Digraph V) :
    D.complSpectrum = ⋃ C : D.SCC, (D.induce (C.finset : Set V)).complSpectrum := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · intro r hr
    obtain ⟨S, _, hSne, hSsc, rfl⟩ :=
      mem_complSpectrum_iff_exists_induce_isStronglyConnected.mp hr
    obtain ⟨C, hSC⟩ := nonempty_stronglyConnected_subset_scc hSne hSsc
    have hSC' : S ⊆ (C.finset : Set V) := by simpa only [SCC.coe_finset] using hSC
    refine Set.mem_iUnion.mpr ⟨C, ?_⟩
    let T : Set (C.finset : Set V) := Subtype.val ⁻¹' S
    have hTne : T.Nonempty := by
      obtain ⟨v, hv⟩ := hSne
      exact ⟨⟨v, hSC' hv⟩, hv⟩
    let e : T ≃ S :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, hSC' x.2⟩, x.2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    have hiso : ((D.induce (C.finset : Set V)).induce T).Iso (D.induce S) :=
      { toEquiv := e
        map_rel_iff' := by intro a b; simp only [induce_adj]; rfl }
    rw [← hiso.spectralRadius_eq]
    exact (D.induce (C.finset : Set V)).spectralRadius_induce_mem_complSpectrum hTne
  · refine Set.iUnion_subset fun C ↦ ?_
    exact D.complSpectrum_induce_subset (C.finset : Set V)

end SubdigraphAndSCC

/-! ### 3. Directed-Cycle Digraphs, Cycle Extraction, and Spectral Classifications -/

section CycleAndClassifications

variable {V W : Type*}

/-- A digraph `D` is a (loopless) directed cycle digraph if it is isomorphic to `directedCycle n`
for some `n ≥ 2`. -/
def IsCycleDigraph (D : Digraph V) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ Nonempty (D.Iso (directedCycle n))

lemma isCycleDigraph_def (D : Digraph V) :
    D.IsCycleDigraph = ∃ n : ℕ, 2 ≤ n ∧ Nonempty (D.Iso (directedCycle n)) := rfl

@[grind =] theorem isCycleDigraph_iff {D : Digraph V} :
    D.IsCycleDigraph ↔ ∃ n : ℕ, 2 ≤ n ∧ Nonempty (D.Iso (directedCycle n)) := .rfl

/-- Isomorphic digraphs preserve and reflect `Digraph.IsCycleDigraph`. -/
theorem Iso.isCycleDigraph_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsCycleDigraph ↔ E.IsCycleDigraph := by
  constructor <;> rintro ⟨n, hn, ⟨ψ⟩⟩
  · exact ⟨n, hn, ⟨φ.symm.trans ψ⟩⟩
  · exact ⟨n, hn, ⟨φ.trans ψ⟩⟩

/-- Every directed cycle `directedCycle n` with `2 ≤ n` satisfies `IsCycleDigraph`. -/
theorem isCycleDigraph_directedCycle {n : ℕ} (hn : 2 ≤ n) : (directedCycle n).IsCycleDigraph :=
  ⟨n, hn, ⟨RelIso.refl _⟩⟩

/-- Every directed cycle digraph is loopless. -/
theorem IsCycleDigraph.isLoopless {D : Digraph V} (hD : D.IsCycleDigraph) : D.IsLoopless := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := hD
  exact φ.isLoopless_iff.mpr (isLoopless_directedCycle hn)

/-- Every directed cycle digraph has at least two vertices. -/
theorem IsCycleDigraph.nontrivial {D : Digraph V} (hD : D.IsCycleDigraph) : Nontrivial V := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := hD
  exact ⟨⟨φ.symm ⟨0, by omega⟩, φ.symm ⟨1, by omega⟩, fun h ↦ by
    simpa [Fin.ext_iff] using φ.symm.injective h⟩⟩

/-- Every directed cycle digraph is strongly connected. -/
theorem IsCycleDigraph.isStronglyConnected {D : Digraph V} (hD : D.IsCycleDigraph) :
    D.IsStronglyConnected := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := hD
  have hsc : (directedCycle n).IsStronglyConnected :=
    isStronglyConnected_iff_quiver.mpr
      (hasDirectedHamiltonCycle_cycle (by omega)).isStronglyConnected
  exact φ.isStronglyConnected_iff'.mpr hsc

/-- Every finite directed cycle digraph has adjacency spectral radius `1`. -/
theorem IsCycleDigraph.spectralRadius_eq_one [Fintype V] {D : Digraph V} (hD : D.IsCycleDigraph) :
    D.spectralRadius = 1 := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := hD
  exact φ.spectralRadius_eq.trans (spectralRadius_directedCycle (by omega))

/-- Every directed cycle digraph `D` on a finite vertex type has `D.complSpectrum = {0, 1}`. -/
theorem IsCycleDigraph.complSpectrum_eq [Fintype V] {D : Digraph V} (hD : D.IsCycleDigraph) :
    D.complSpectrum = {0, 1} := by
  classical
  have _ : Nontrivial V := hD.nontrivial
  have hL : D.IsLoopless := hD.isLoopless
  have hsc : D.IsStronglyConnected := hD.isStronglyConnected
  have hρ : D.spectralRadius = 1 := hD.spectralRadius_eq_one
  refine Set.Subset.antisymm ?_ ?_
  · intro r hr
    obtain ⟨S, hFinS, _, _, rfl⟩ :=
      mem_complSpectrum_iff_exists_induce_isStronglyConnected.mp hr
    let S' : Finset V := @Set.toFinset V S hFinS
    have hS'_coe : (S' : Set V) = S := @Set.coe_toFinset V S hFinS
    by_cases hU : S' = Finset.univ
    · have hSU : S = Set.univ := by rw [← hS'_coe, hU, Finset.coe_univ]
      let hiso : (D.induce S).Iso D :=
        { toEquiv :=
            { toFun := Subtype.val
              invFun := fun v ↦ ⟨v, hSU ▸ Set.mem_univ v⟩
              left_inv := fun _ ↦ Subtype.ext rfl
              right_inv := fun _ ↦ rfl }
          map_rel_iff' := by intro a b; simp only [induce_adj]; rfl }
      simp [hiso.spectralRadius_eq, hρ]
    · have hlt : (D.induce S).spectralRadius < 1 := by
        have hiso : (D.induce (S' : Set V)).Iso (D.induce S) := induceIsoOfEq D hS'_coe
        rw [← hiso.spectralRadius_eq, ← hρ]
        exact hsc.spectralRadius_induce_lt hU
      rcases (D.induce S).spectralRadius_eq_zero_or_one_le with h0 | h1
      · simp [h0]
      · linarith
  · rintro r (rfl | rfl)
    · obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
      have h0 : (D.induce ({v₀} : Set V)).spectralRadius = 0 := by
        have _ : Unique ({v₀} : Set V) :=
          ⟨⟨⟨v₀, rfl⟩⟩, fun a ↦ Subtype.ext a.2⟩
        exact spectralRadius_singleton_loopless (hL.induce {v₀})
      rw [← h0]
      exact D.spectralRadius_induce_mem_complSpectrum (Set.singleton_nonempty v₀)
    · rw [← hρ]
      exact D.spectralRadius_mem_complSpectrum

private lemma arrowWalk_directedCycle_steps {n : ℕ} (hn : 0 < n) (i : Fin n) (k : ℕ) :
    ∃ p : TauCeti.ArrowWalk (directedCycle n).AdjHom i ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩,
      p.length = k := by
  induction k with
  | zero =>
    have hi : i = (⟨(i.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) :=
      Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
    rw [← hi]
    exact ⟨TauCeti.ArrowWalk.nil (Q := (directedCycle n).AdjHom) i, rfl⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    let mid : Fin n := ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩
    let nxt : Fin n := ⟨(i.val + (k + 1)) % n, Nat.mod_lt _ hn⟩
    have hadj : (directedCycle n).Adj mid nxt := by
      rw [directedCycle_adj]
      change ((i.val + k) % n + 1) % n = (i.val + (k + 1)) % n
      rw [Nat.mod_add_mod, add_assoc]
    refine ⟨p.cons ⟨hadj⟩, ?_⟩
    change p.length + 1 = k + 1
    rw [hp]

private lemma egirth_le_succ_length_of_walk_adj {D : Digraph V} {u v u' : V} (hu : u' = u)
    (p : TauCeti.ArrowWalk D.AdjHom v u') (hadj : D.Adj u v) :
    D.egirth ≤ ((p.length + 1 : ℕ) : ℕ∞) := by
  subst hu
  simpa using egirth_le_length_of_closed_walk (p.cons ⟨hadj⟩) (Nat.succ_pos _)

private lemma egirth_induce_directedCycle_le {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (C : D.IndexedCycle t) (heg : (t : ℕ∞) = D.egirth) (i j : Fin t)
    (hadj : D.Adj (C.vertex i) (C.vertex j)) : (i.val + 1) % t = j.val := by
  by_contra hne
  have hij : j ≠ i := by
    intro hji
    subst hji
    have hc1 : ((TauCeti.ArrowWalk.nil (Q := D.AdjHom) (C.vertex j)).cons ⟨hadj⟩).IsCycle :=
      TauCeti.ArrowWalk.isCycle_loop (Q := D.AdjHom) ⟨hadj⟩
    have hle := egirth_le_length_of_isCycle hc1
    rw [← heg] at hle
    have hle' : t ≤ 1 := Nat.cast_le.mp hle
    omega
  have ht0 : 0 < t := by omega
  let m : ℕ := (i.val + t - j.val) % t
  have hm_lt : m < t := Nat.mod_lt _ ht0
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    have hdvd : t ∣ i.val + t - j.val := Nat.dvd_of_mod_eq_zero hm0
    have hi' := i.isLt
    have hj' := j.isLt
    rcases hdvd with ⟨q, hq⟩
    have hq_lt : q < 2 := Nat.lt_of_mul_lt_mul_left (a := t) (by omega)
    have hq01 : q = 0 ∨ q = 1 := by omega
    rcases hq01 with rfl | rfl
    · omega
    · exact hij (Fin.ext (by omega))
  have hm_ne_pred : m ≠ t - 1 := by
    intro hmpred
    have hi' := i.isLt
    have hj' := j.isLt
    have hsum : (j.val + m) % t = i.val := by
      dsimp [m]
      rw [Nat.add_mod_mod, show j.val + (i.val + t - j.val) = i.val + t by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi']
    have hstep : (i.val + 1) % t = j.val := by
      rw [← hsum, hmpred, Nat.mod_add_mod, show j.val + (t - 1) + 1 = j.val + t by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj']
    exact hne hstep
  have hm_le : m ≤ t - 2 := by omega
  let φ : (directedCycle t).Hom D := ⟨C.vertex, fun {a b} hab ↦ by
    have hmod : (a.val + 1) % t = b.val := (directedCycle_adj a b).mp hab
    have hb : (⟨(a.val + 1) % t, Nat.mod_lt _ ht0⟩ : Fin t) = b := Fin.ext hmod
    exact hb ▸ C.adj_step a⟩
  obtain ⟨p, hp⟩ := arrowWalk_directedCycle_steps ht0 j m
  have hend : (⟨(j.val + m) % t, Nat.mod_lt _ ht0⟩ : Fin t) = i := by
    ext
    dsimp [m]
    have hi' := i.isLt
    have hj' := j.isLt
    rw [Nat.add_mod_mod, show j.val + (i.val + t - j.val) = i.val + t by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi']
  have hclosed := egirth_le_succ_length_of_walk_adj (congrArg C.vertex hend)
    (φ.mapArrowWalk p) hadj
  rw [φ.length_mapArrowWalk, hp, ← heg] at hclosed
  have hle : t ≤ m + 1 := Nat.cast_le.mp hclosed
  omega

/-- Every finite non-acyclic loopless digraph contains an induced directed cycle of length `≥ 2`. -/
theorem IsLoopless.exists_induce_iso_directedCycle_of_not_isAcyclic {D : Digraph V}
    (hL : D.IsLoopless) (hnot : ¬ D.IsAcyclic) :
    ∃ (S : Set V) (n : ℕ), 2 ≤ n ∧ Nonempty ((D.induce S).Iso (directedCycle n)) := by
  have heg_ne : D.egirth ≠ ⊤ := egirth_ne_top_iff_not_isAcyclic.mpr hnot
  obtain ⟨v, c, hc, hlen⟩ := exists_isCycle_length_eq_egirth_of_ne_top heg_ne
  have h2 : 2 ≤ c.length := hL.two_le_length_of_isCycle hc
  obtain ⟨C⟩ := (exists_isCycle_length_eq_iff_nonempty_indexedCycle (by omega)).mp ⟨v, c, hc, rfl⟩
  let S : Set V := Set.range C.vertex
  let e : Fin c.length ≃ S := Equiv.ofInjective C.vertex C.injective
  refine ⟨S, c.length, h2, ⟨(RelIso.symm ⟨e, fun {i j} ↦ ?_⟩)⟩⟩
  refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
  · have hadj' : D.Adj (C.vertex i) (C.vertex j) := induce_adj.mp hadj
    exact (directedCycle_adj i j).mpr (egirth_induce_directedCycle_le h2 C hlen i j hadj')
  · have hmod : (i.val + 1) % c.length = j.val := (directedCycle_adj i j).mp hadj
    have hj : (⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩ : Fin c.length) = j :=
      Fin.ext hmod
    exact induce_adj.mpr (hj ▸ C.adj_step i)

/-- Every loopless finite digraph on a nonempty vertex type has `0 ∈ D.complSpectrum`. -/
theorem zero_mem_complSpectrum_of_isLoopless [Fintype V] [Nonempty V] {D : Digraph V}
    (hL : D.IsLoopless) : (0 : ℝ) ∈ D.complSpectrum := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h0 : (D.induce ({v₀} : Set V)).spectralRadius = 0 := by
    have _ : Unique ({v₀} : Set V) := ⟨⟨⟨v₀, rfl⟩⟩, fun a ↦ Subtype.ext a.2⟩
    exact spectralRadius_singleton_loopless (hL.induce {v₀})
  rw [← h0]
  exact D.spectralRadius_induce_mem_complSpectrum (Set.singleton_nonempty v₀)

/-- Every non-acyclic finite loopless digraph has `1 ∈ D.complSpectrum`. -/
theorem one_mem_complSpectrum_of_not_isAcyclic [Fintype V] {D : Digraph V} (hL : D.IsLoopless)
    (hnot : ¬ D.IsAcyclic) : (1 : ℝ) ∈ D.complSpectrum := by
  classical
  obtain ⟨S, n, hn, ⟨φ⟩⟩ := hL.exists_induce_iso_directedCycle_of_not_isAcyclic hnot
  have hSne : S.Nonempty := by
    let v : Fin n := ⟨0, by omega⟩
    exact ⟨(φ.symm v).1, (φ.symm v).2⟩
  have hrad : (D.induce S).spectralRadius = 1 :=
    φ.spectralRadius_eq.trans (spectralRadius_directedCycle (by omega))
  rw [← hrad]
  exact D.spectralRadius_induce_mem_complSpectrum hSne

private lemma stronglyConnected_outDegree_one_iso_directedCycle [Fintype V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsStronglyConnected) (hdeg : ∀ v : V, D.outDegree v = 1) :
    D.IsCycleDigraph := by
  classical
  have hout : ∀ v : V, ∃! w : V, D.Adj v w := fun v ↦ by
    have hcard : #{w : V | D.Adj v w} = 1 := by rw [← D.outDegree_eq_card_filter]; exact hdeg v
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    refine ⟨w, ?_, fun y hy ↦ ?_⟩
    · have hmem : w ∈ Finset.univ.filter fun u ↦ D.Adj v u := by rw [hw]; simp
      exact (Finset.mem_filter.mp hmem).2
    · have hmem : y ∈ Finset.univ.filter fun u ↦ D.Adj v u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
      rw [hw] at hmem
      exact Finset.mem_singleton.mp hmem
  choose f hf_adj hf_uniq using hout
  have hreach : ∀ (v₀ w : V), ReflTransGen D.Adj v₀ w → ∃ k : ℕ, f^[k] v₀ = w := by
    intro v₀ w hvw
    induction hvw with
    | refl => exact ⟨0, rfl⟩
    | @tail a b _ hab ih =>
      obtain ⟨k, rfl⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      exact (hf_uniq (f^[k] v₀) b hab).symm
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  let n : ℕ := Fintype.card V
  have hn2 : 2 ≤ n := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial V›
  have hex_ret : ∃ t : ℕ, 1 ≤ t ∧ f^[t] v₀ = v₀ := by
    obtain ⟨w, hw_ne⟩ := exists_ne v₀
    obtain ⟨k₁, hk₁⟩ := hreach v₀ w (hD v₀ w)
    obtain ⟨k₂, hk₂⟩ := hreach w v₀ (hD w v₀)
    have hk12_pos : 1 ≤ k₁ + k₂ := by
      by_contra h0
      have h1 : k₁ = 0 := by omega
      subst h1
      exact hw_ne hk₁.symm
    refine ⟨k₁ + k₂, hk12_pos, ?_⟩
    rw [add_comm, Function.iterate_add_apply, hk₁, hk₂]
  let t : ℕ := Nat.find hex_ret
  have ht_spec : 1 ≤ t ∧ f^[t] v₀ = v₀ := Nat.find_spec hex_ret
  have hmod_step : ∀ k : ℕ, f^[k] v₀ = f^[k % t] v₀ := by
    intro k
    have hk := Nat.div_add_mod k t
    have hpow : ∀ q : ℕ, f^[t * q] v₀ = v₀ := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih => rw [mul_add, mul_one, Function.iterate_add_apply, ht_spec.2, ih]
    calc f^[k] v₀ = f^[t * (k / t) + k % t] v₀ := by rw [hk]
      _ = f^[k % t] (f^[t * (k / t)] v₀) := by rw [add_comm, Function.iterate_add_apply]
      _ = f^[k % t] v₀ := by rw [hpow]
  have hsurj : ∀ w : V, ∃ i : Fin t, f^[i.val] v₀ = w := fun w ↦ by
    obtain ⟨k, rfl⟩ := hreach v₀ w (hD v₀ w)
    exact ⟨⟨k % t, Nat.mod_lt _ ht_spec.1⟩, (hmod_step k).symm⟩
  have hinj_lt : ∀ a b : Fin t, a.val < b.val → f^[a.val] v₀ = f^[b.val] v₀ → False := by
    intro a b hlt hab
    have hdiff_lt : b.val - a.val < t := by omega
    have hdiff_pos : 1 ≤ b.val - a.val := by omega
    have hloop : f^[b.val - a.val] (f^[a.val] v₀) = f^[a.val] v₀ := by
      rw [← Function.iterate_add_apply, show b.val - a.val + a.val = b.val by omega]
      exact hab.symm
    have hret : f^[b.val - a.val] v₀ = v₀ := by
      calc f^[b.val - a.val] v₀
          = f^[b.val - a.val] (f^[t] v₀) := by rw [ht_spec.2]
        _ = f^[t - a.val] (f^[b.val - a.val] (f^[a.val] v₀)) := by
            rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
              ← Function.iterate_add_apply]
            congr 1; omega
        _ = f^[t - a.val] (f^[a.val] v₀) := by rw [hloop]
        _ = f^[t] v₀ := by
            rw [← Function.iterate_add_apply]
            congr 1; omega
        _ = v₀ := ht_spec.2
    exact Nat.find_min hex_ret hdiff_lt ⟨hdiff_pos, hret⟩
  have hinj : Injective (fun i : Fin t ↦ f^[i.val] v₀) := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact (hinj_lt i j hlt hij).elim
    · exact Fin.ext heq
    · exact (hinj_lt j i hgt hij.symm).elim
  let e : Fin t ≃ V := Equiv.ofBijective (fun i : Fin t ↦ f^[i.val] v₀) ⟨hinj, hsurj⟩
  have hcard : t = n := by simpa [n] using Fintype.card_congr e
  have ht2 : 2 ≤ t := hcard ▸ hn2
  refine ⟨t, ht2, ⟨RelIso.symm ⟨e, fun {i j} ↦ ?_⟩⟩⟩
  change D.Adj (e i) (e j) ↔ (directedCycle t).Adj i j
  constructor
  · intro hadj
    change D.Adj (f^[i.val] v₀) (f^[j.val] v₀) at hadj
    have hsucc : f^[i.val + 1] v₀ = f^[j.val] v₀ := by
      rw [Function.iterate_succ_apply']
      exact (hf_uniq (f^[i.val] v₀) (f^[j.val] v₀) hadj).symm
    rw [hmod_step (i.val + 1)] at hsucc
    have hfin : (⟨(i.val + 1) % t, Nat.mod_lt _ ht_spec.1⟩ : Fin t) = j := hinj hsucc
    exact (directedCycle_adj i j).mpr (congrArg Fin.val hfin)
  · intro hcyc
    have hfin : j = ⟨(i.val + 1) % t, Nat.mod_lt _ ht_spec.1⟩ :=
      Fin.ext ((directedCycle_adj i j).mp hcyc).symm
    change D.Adj (f^[i.val] v₀) (f^[j.val] v₀)
    rw [hfin, ← hmod_step (i.val + 1), Function.iterate_succ_apply']
    exact hf_adj (f^[i.val] v₀)

/-- For a finite strongly connected digraph on at least two vertices, `D.IsCycleDigraph ↔
D.spectralRadius = 1`. -/
theorem IsStronglyConnected.isCycleDigraph_iff_spectralRadius_eq_one [Fintype V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsStronglyConnected) :
    D.IsCycleDigraph ↔ D.spectralRadius = 1 := by
  classical
  refine ⟨IsCycleDigraph.spectralRadius_eq_one, fun hρ ↦ ?_⟩
  have hmin_pos : ∀ v : V, 1 ≤ D.outDegree v := fun v ↦ by
    obtain ⟨w, hw⟩ := exists_ne v
    rcases Relation.ReflTransGen.cases_head (hD v w) with rfl | ⟨u, hvu, _⟩
    · exact absurd rfl hw
    · rw [outDegree_eq_card_filter]
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu⟩⟩
  have hreg : ∀ v : V, D.outDegree v = D.maxOutDegree := by
    rw [← hD.spectralRadius_eq_maxOutDegree_iff, hρ]
    by_contra hmax
    have hmax_ne : D.maxOutDegree ≠ 1 := fun h ↦ hmax (by exact_mod_cast h.symm)
    have hge1 : 1 ≤ D.maxOutDegree := by
      obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
      exact (hmin_pos v₀).trans (D.outDegree_le_maxOutDegree v₀)
    have hgt1 : 1 < D.maxOutDegree := lt_of_le_of_ne hge1 hmax_ne.symm
    have hmin_ge1 : 1 ≤ D.minOutDegree := le_minOutDegree_iff.mpr hmin_pos
    have hne : ∃ u v : V, D.outDegree u ≠ D.outDegree v := by
      by_contra hall
      push Not at hall
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty D.outDegree
      have hmax_eq : D.maxOutDegree = D.outDegree w := by
        rw [maxOutDegree_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]; exact hw
      have hconst : ∀ u : V, D.outDegree u = D.maxOutDegree :=
        fun u ↦ (hall u w).trans hmax_eq.symm
      have hrad : D.spectralRadius = D.maxOutDegree :=
        spectralRadius_eq_of_forall_outDegree_eq hconst
      rw [hρ] at hrad
      have : D.maxOutDegree = 1 := by exact_mod_cast hrad.symm
      omega
    have hle := hD.minOutDegree_lt_spectralRadius hne
    rw [hρ] at hle
    have hmin_lt : D.minOutDegree < 1 := by exact_mod_cast hle
    omega
  have hmax1 : D.maxOutDegree = 1 := by
    have := hD.spectralRadius_eq_maxOutDegree_iff.mpr hreg
    rw [hρ] at this
    exact_mod_cast this.symm
  exact stronglyConnected_outDegree_one_iso_directedCycle hD fun v ↦ (hreg v).trans hmax1

/-- For a finite strongly connected digraph on at least two vertices,
`1 < D.spectralRadius ↔ ¬ D.IsCycleDigraph`. -/
theorem IsStronglyConnected.one_lt_spectralRadius_iff_not_isCycleDigraph [Fintype V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsStronglyConnected) :
    1 < D.spectralRadius ↔ ¬ D.IsCycleDigraph := by
  have h1 : 1 ≤ D.spectralRadius := by
    refine one_le_spectralRadius_of_not_isAcyclic fun hacyc ↦ ?_
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    exact huv (hacyc.eq_of_reflTransGen (hD u v) (hD v u))
  rw [hD.isCycleDigraph_iff_spectralRadius_eq_one]
  exact ⟨fun h heq ↦ h.ne' heq, fun hne ↦ lt_of_le_of_ne h1 (Ne.symm hne)⟩

/-- **Classification of digraphs with one complementarity eigenvalue (`#Π(D) = 1`)**: for any
finite loopless digraph on a nonempty vertex type, the three statements are equivalent:
(a) `D.complSpectrum = {0}`, (b) `D.complSpectrum.ncard = 1`, (c) `D.IsAcyclic`. -/
theorem tfae_complSpectrum_eq_singleton_zero [Fintype V] [Nonempty V] {D : Digraph V}
    (hL : D.IsLoopless) :
    List.TFAE [
      D.complSpectrum = {0},
      D.complSpectrum.ncard = 1,
      D.IsAcyclic
    ] := by
  tfae_have 1 → 2 := fun h ↦ by rw [h, Set.ncard_singleton]
  tfae_have 2 → 3 := fun h ↦ by
    by_contra hnot
    have hsub : ({0, 1} : Set ℝ) ⊆ D.complSpectrum := by
      rintro r (rfl | rfl)
      · exact zero_mem_complSpectrum_of_isLoopless hL
      · exact one_mem_complSpectrum_of_not_isAcyclic hL hnot
    have h2 : 2 ≤ D.complSpectrum.ncard := by
      have hcard : ({0, 1} : Set ℝ).ncard = 2 := Set.ncard_pair zero_ne_one
      rw [← hcard]
      exact Set.ncard_le_ncard hsub D.complSpectrum_finite
    omega
  tfae_have 3 → 1 := fun hacyc ↦ by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
      (zero_mem_complSpectrum_of_isLoopless hL))
    intro r hr
    obtain ⟨S, _, _, _, rfl⟩ := mem_complSpectrum_iff_exists_induce_isStronglyConnected.mp hr
    rw [Set.mem_singleton_iff, (hacyc.induce S).spectralRadius_eq_zero]
  tfae_finish

/-- **Classification of digraphs with two complementarity eigenvalues (`#Π(D) = 2`)**: for any
finite loopless digraph, the three statements are equivalent:
(a) `D.complSpectrum = {0, 1}`, (b) `D.complSpectrum.ncard = 2`,
(c) `D` is not acyclic and every strongly connected component of `D` is either a singleton vertex
or a directed cycle digraph. -/
theorem tfae_complSpectrum_eq_zero_one [Fintype V] {D : Digraph V} (hL : D.IsLoopless) :
    List.TFAE [
      D.complSpectrum = {0, 1},
      D.complSpectrum.ncard = 2,
      ¬ D.IsAcyclic ∧
        ∀ C : D.SCC, Subsingleton C.carrier ∨ (D.induce (C.finset : Set V)).IsCycleDigraph
    ] := by
  tfae_have 1 → 2 := fun h ↦ by rw [h, Set.ncard_pair zero_ne_one]
  tfae_have 2 → 3 := fun hcard ↦ by
    have hnot : ¬ D.IsAcyclic := by
      intro hacyc
      rcases isEmpty_or_nonempty V with hE | hNE
      · rw [D.complSpectrum_isEmpty, Set.ncard_empty] at hcard; omega
      · have h1 := ((tfae_complSpectrum_eq_singleton_zero hL).out 3 2).mp hacyc
        omega
    have h01 : D.complSpectrum = {0, 1} := by
      have hne : Nonempty V := by
        by_contra hE
        rw [not_nonempty_iff] at hE
        exact hnot (isAcyclic_of_isEmpty D)
      have hsub : ({0, 1} : Set ℝ) ⊆ D.complSpectrum := by
        rintro r (rfl | rfl)
        · exact zero_mem_complSpectrum_of_isLoopless hL
        · exact one_mem_complSpectrum_of_not_isAcyclic hL hnot
      exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, Set.ncard_pair zero_ne_one])
        D.complSpectrum_finite).symm
    refine ⟨hnot, fun C ↦ ?_⟩
    rcases subsingleton_or_nontrivial C.carrier with hsub | hnt
    · exact Or.inl hsub
    · right
      have hnt' : Nontrivial (C.finset : Set V) := by
        rw [C.coe_finset]
        exact hnt
      have hiso : (D.induce (C.finset : Set V)).Iso (D.induce C.carrier) :=
        induceIsoOfEq D C.coe_finset
      have hscC : (D.induce (C.finset : Set V)).IsStronglyConnected :=
        hiso.isStronglyConnected_iff'.mpr (isStronglyConnected_induce_scc C)
      have hrad_mem : (D.induce (C.finset : Set V)).spectralRadius ∈ ({0, 1} : Set ℝ) := by
        rw [← h01]
        exact D.spectralRadius_induce_mem_complSpectrum
          (Finset.coe_nonempty.mpr C.finset_nonempty)
      have hrad_pos : 0 < (D.induce (C.finset : Set V)).spectralRadius := hscC.spectralRadius_pos
      have hrad1 : (D.induce (C.finset : Set V)).spectralRadius = 1 := by
        rcases hrad_mem with h0 | h1
        · linarith
        · exact h1
      exact hscC.isCycleDigraph_iff_spectralRadius_eq_one.mpr hrad1
  tfae_have 3 → 1 := by
    rintro ⟨hnot, hC⟩
    have _ : Nonempty V := by
      by_contra hE
      rw [not_nonempty_iff] at hE
      exact hnot (isAcyclic_of_isEmpty D)
    refine Set.Subset.antisymm ?_ ?_
    · rw [D.complSpectrum_eq_iUnion_scc]
      refine Set.iUnion_subset fun C ↦ ?_
      rcases hC C with hsub | hcyc
      · have hsub' : Subsingleton (C.finset : Set V) := by rw [C.coe_finset]; exact hsub
        have hne' : Nonempty (C.finset : Set V) :=
          ⟨⟨C.finset_nonempty.choose, Finset.mem_coe.mpr C.finset_nonempty.choose_spec⟩⟩
        have _ : Unique (C.finset : Set V) := unique_of_subsingleton_nonempty hsub' hne'
        intro r hr
        rw [complSpectrum_def,
          Matrix.complSpectrum_eq_singleton_of_unique (adjMatrix_nonneg' _ _ _),
          Set.mem_singleton_iff, ← spectralRadius_def,
          spectralRadius_singleton_loopless (hL.induce _)] at hr
        simp [hr]
      · rw [hcyc.complSpectrum_eq]
    · rintro r (rfl | rfl)
      · exact zero_mem_complSpectrum_of_isLoopless hL
      · exact one_mem_complSpectrum_of_not_isAcyclic hL hnot
  tfae_finish

/-- **Structural necessity for `#Π(D) = 3`**: if a finite loopless strongly connected digraph `D`
has `D.complSpectrum.ncard = 3`, then `Nontrivial V`, `¬ D.IsCycleDigraph`, `1 < D.spectralRadius`,
`D.complSpectrum = {0, 1, D.spectralRadius}`, and every nonempty proper strongly connected induced
subdigraph of `D` is either a singleton vertex or a directed cycle digraph. -/
theorem forall_subsingleton_or_isCycleDigraph_of_ncard_complSpectrum_eq_three [Fintype V]
    {D : Digraph V} (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hcard : D.complSpectrum.ncard = 3) :
    Nontrivial V ∧ ¬ D.IsCycleDigraph ∧ 1 < D.spectralRadius ∧
      D.complSpectrum = {0, 1, D.spectralRadius} ∧
      ∀ S : Set V, S.Nonempty → S ≠ Set.univ → (D.induce S).IsStronglyConnected →
        Subsingleton S ∨ (D.induce S).IsCycleDigraph := by
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    rcases isEmpty_or_nonempty V with hE | hNE
    · rw [D.complSpectrum_isEmpty, Set.ncard_empty] at hcard; omega
    · have hacyc : D.IsAcyclic := fun v hv ↦ by
        obtain ⟨u, huv, _⟩ := TransGen.head'_iff.mp hv
        exact hL v (Subsingleton.elim u v ▸ huv)
      have h1 := ((tfae_complSpectrum_eq_singleton_zero hL).out 3 2).mp hacyc
      omega
  have hnotC : ¬ D.IsCycleDigraph := fun hcyc ↦ by
    have h2 : D.complSpectrum.ncard = 2 := by rw [hcyc.complSpectrum_eq, Set.ncard_pair zero_ne_one]
    omega
  have h1ρ : 1 < D.spectralRadius := hD.one_lt_spectralRadius_iff_not_isCycleDigraph.mpr hnotC
  have hnot_acyc : ¬ D.IsAcyclic := fun hacyc ↦ by linarith [hacyc.spectralRadius_eq_zero]
  have hsub01ρ : ({0, 1, D.spectralRadius} : Set ℝ) ⊆ D.complSpectrum := by
    rintro r (rfl | rfl | rfl)
    · exact zero_mem_complSpectrum_of_isLoopless hL
    · exact one_mem_complSpectrum_of_not_isAcyclic hL hnot_acyc
    · exact D.spectralRadius_mem_complSpectrum
  have hcard01ρ : ({0, 1, D.spectralRadius} : Set ℝ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair (by linarith)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    push Not
    exact ⟨by norm_num, by linarith⟩
  have h01ρ : D.complSpectrum = {0, 1, D.spectralRadius} :=
    (Set.eq_of_subset_of_ncard_le hsub01ρ (by rw [hcard, hcard01ρ])
      D.complSpectrum_finite).symm
  refine ⟨hnt, hnotC, h1ρ, h01ρ, fun S hSne hSne_univ hSsc ↦ ?_⟩
  classical
  rcases subsingleton_or_nontrivial S with hsub | hntS
  · exact Or.inl hsub
  · right
    let S' : Finset V := S.toFinset
    have hS'_ne_univ : S' ≠ Finset.univ := fun hU ↦ hSne_univ (by
      simpa [S', Set.toFinset_eq_univ] using hU)
    have hS_lt_ρ : (D.induce S).spectralRadius < D.spectralRadius := by
      have hiso : (D.induce (S' : Set V)).Iso (D.induce S) := induceIsoOfEq D (Set.coe_toFinset S)
      rw [← hiso.spectralRadius_eq]
      exact hD.spectralRadius_induce_lt hS'_ne_univ
    have hS_mem : (D.induce S).spectralRadius ∈ ({0, 1, D.spectralRadius} : Set ℝ) := by
      rw [← h01ρ]
      exact D.spectralRadius_induce_mem_complSpectrum hSne
    have hS_pos : 0 < (D.induce S).spectralRadius := hSsc.spectralRadius_pos
    have hS_eq1 : (D.induce S).spectralRadius = 1 := by
      rcases hS_mem with h0 | h1 | hρ
      · linarith
      · exact h1
      · rw [Set.mem_singleton_iff] at hρ
        linarith
    exact hSsc.isCycleDigraph_iff_spectralRadius_eq_one.mpr hS_eq1

/-- **Sharp structural characterization for `#Π(D) = 3`**: for a finite loopless strongly
connected digraph `D` on at least two vertices that is not a directed cycle digraph,
`D.complSpectrum.ncard = 3` holds if and only if every nonempty proper strongly connected induced
subdigraph of `D` is either a singleton vertex or a directed cycle digraph. -/
theorem ncard_complSpectrum_eq_three_iff [Fintype V] [Nontrivial V] {D : Digraph V}
    (hL : D.IsLoopless) (hD : D.IsStronglyConnected) (hnotC : ¬ D.IsCycleDigraph) :
    D.complSpectrum.ncard = 3 ↔
      ∀ S : Set V, S.Nonempty → S ≠ Set.univ → (D.induce S).IsStronglyConnected →
        Subsingleton S ∨ (D.induce S).IsCycleDigraph := by
  classical
  refine ⟨fun hcard ↦ (forall_subsingleton_or_isCycleDigraph_of_ncard_complSpectrum_eq_three
    hL hD hcard).2.2.2.2, fun hall ↦ ?_⟩
  have h1ρ : 1 < D.spectralRadius := hD.one_lt_spectralRadius_iff_not_isCycleDigraph.mpr hnotC
  have hnot_acyc : ¬ D.IsAcyclic := fun hacyc ↦ by linarith [hacyc.spectralRadius_eq_zero]
  have h01ρ : D.complSpectrum = {0, 1, D.spectralRadius} := by
    refine Set.Subset.antisymm ?_ ?_
    · intro r hr
      obtain ⟨S, _, hSne, hSsc, rfl⟩ :=
        mem_complSpectrum_iff_exists_induce_isStronglyConnected.mp hr
      by_cases hU : S = Set.univ
      · subst hU
        have hiso : (D.induce Set.univ).Iso D :=
          { toEquiv := Equiv.Set.univ V
            map_rel_iff' := by intro a b; simp only [induce_adj]; rfl }
        simp [hiso.spectralRadius_eq]
      · rcases hall S hSne hU hSsc with hsub | hcyc
        · have _ : Unique S := unique_of_subsingleton_nonempty hsub ⟨⟨hSne.some, hSne.some_mem⟩⟩
          simp [spectralRadius_singleton_loopless (hL.induce S)]
        · simp [hcyc.spectralRadius_eq_one]
    · rintro r (rfl | rfl | rfl)
      · exact zero_mem_complSpectrum_of_isLoopless hL
      · exact one_mem_complSpectrum_of_not_isAcyclic hL hnot_acyc
      · exact D.spectralRadius_mem_complSpectrum
  rw [h01ρ, Set.ncard_insert_of_notMem, Set.ncard_pair (by linarith)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  push Not
  exact ⟨by norm_num, by linarith⟩

end CycleAndClassifications

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- On `Fin 3`, `directedCycle 3` is loopless, strongly connected, and has every nonempty proper
strongly connected induced subdigraph a singleton, yet `(directedCycle 3).complSpectrum = {0, 1}`
has cardinality `2 ≠ 3`, witnessing sharpness of `¬ D.IsCycleDigraph` in
`Digraph.ncard_complSpectrum_eq_three_iff`. -/
theorem directedCycle_three_complSpectrum :
    (directedCycle 3).IsLoopless ∧
      (directedCycle 3).IsStronglyConnected ∧
      (∀ S : Set (Fin 3), S.Nonempty → S ≠ Set.univ →
        ((directedCycle 3).induce S).IsStronglyConnected → Subsingleton S) ∧
      (directedCycle 3).complSpectrum = {0, 1} ∧
      (directedCycle 3).complSpectrum.ncard = 2 := by
  classical
  have hcyc : (directedCycle 3).IsCycleDigraph := isCycleDigraph_directedCycle (by decide)
  have hL := hcyc.isLoopless
  have hsc := hcyc.isStronglyConnected
  have hspec := hcyc.complSpectrum_eq
  have hcard : (directedCycle 3).complSpectrum.ncard = 2 := by
    rw [hspec, Set.ncard_pair zero_ne_one]
  refine ⟨hL, hsc, fun S hSne hSU hSsc ↦ ?_, hspec, hcard⟩
  by_contra hnt
  rw [not_subsingleton_iff_nontrivial] at hnt
  have hnot_acyc : ¬ ((directedCycle 3).induce S).IsAcyclic := fun hacyc ↦ by
    obtain ⟨u, v, huv⟩ := exists_pair_ne S
    exact huv (hacyc.eq_of_reflTransGen (hSsc u v) (hSsc v u))
  have h1 : 1 ≤ ((directedCycle 3).induce S).spectralRadius :=
    one_le_spectralRadius_of_not_isAcyclic hnot_acyc
  have hS'_ne : S.toFinset ≠ Finset.univ := fun hU ↦ hSU (by simpa [Set.toFinset_eq_univ] using hU)
  have hiso : ((directedCycle 3).induce (S.toFinset : Set (Fin 3))).Iso
      ((directedCycle 3).induce S) := induceIsoOfEq _ (Set.coe_toFinset S)
  have hlt : ((directedCycle 3).induce S).spectralRadius < (directedCycle 3).spectralRadius := by
    rw [← hiso.spectralRadius_eq]
    exact hsc.spectralRadius_induce_lt hS'_ne
  linarith [hcyc.spectralRadius_eq_one]

/-- Positive non-vacuity witness on `Fin 3`: `directedCycle 3 ⊔ ofArcSet {(0, 2)}` is loopless,
strongly connected, not a directed cycle digraph, and has complementarity spectrum `{0, 1, ρ}` of
cardinality `3`. -/
theorem exists_fin_three_ncard_complSpectrum_eq_three :
    ∃ D : Digraph (Fin 3),
      D.IsLoopless ∧ D.IsStronglyConnected ∧ ¬ D.IsCycleDigraph ∧
      1 < D.spectralRadius ∧
      D.complSpectrum = {0, 1, D.spectralRadius} ∧
      D.complSpectrum.ncard = 3 := by
  classical
  let D : Digraph (Fin 3) := directedCycle 3 ⊔ ofArcSet {(0, 2)}
  have hL : D.IsLoopless := fun v hv ↦ by
    rcases hv with hv | hv
    · exact isLoopless_directedCycle (by decide) v hv
    · fin_cases v <;> simp at hv
  have hC_sc : (directedCycle 3).IsStronglyConnected :=
    (isCycleDigraph_directedCycle (by decide)).isStronglyConnected
  have hD_sc : D.IsStronglyConnected := hC_sc.mono le_sup_left
  have hlt : directedCycle 3 < D := lt_of_le_of_ne le_sup_left fun heq ↦ by
    have hadj : D.Adj 0 2 := Or.inr rfl
    rw [← heq] at hadj
    simp [directedCycle_adj] at hadj
  have h1ρ : 1 < D.spectralRadius := by
    have := hD_sc.spectralRadius_lt_of_lt_right hlt
    rwa [spectralRadius_directedCycle (by decide)] at this
  have hnotC : ¬ D.IsCycleDigraph := fun hcyc ↦ by linarith [hcyc.spectralRadius_eq_one]
  have hall : ∀ S : Set (Fin 3), S.Nonempty → S ≠ Set.univ → (D.induce S).IsStronglyConnected →
      Subsingleton S ∨ (D.induce S).IsCycleDigraph := by
    intro S hSne hSU hSsc
    rcases subsingleton_or_nontrivial S with hsub | hntS
    · exact Or.inl hsub
    · right
      have hcard_lt : S.toFinset.card < 3 := by
        have hlt_univ : S.toFinset ⊂ Finset.univ :=
          Finset.ssubset_univ_iff.mpr fun hU ↦ hSU (by simpa [Set.toFinset_eq_univ] using hU)
        simpa using Finset.card_lt_card hlt_univ
      have h2_le : 2 ≤ S.toFinset.card := by
        have h1 : 1 < Fintype.card S := Fintype.one_lt_card_iff_nontrivial.mpr hntS
        rw [← Set.toFinset_card] at h1
        exact h1
      have hcard2 : S.toFinset.card = 2 := by omega
      obtain ⟨a0, b0, hab0, hSab0⟩ := Finset.card_eq_two.mp hcard2
      have haS : a0 ∈ S := Set.mem_toFinset.mp (hSab0 ▸ Finset.mem_insert_self a0 {b0})
      have hbS : b0 ∈ S :=
        Set.mem_toFinset.mp (hSab0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b0))
      let a : S := ⟨a0, haS⟩
      let b : S := ⟨b0, hbS⟩
      have hab : a ≠ b := fun h ↦ hab0 (congrArg Subtype.val h)
      have hSab : ∀ x : S, x = a ∨ x = b := fun x ↦ by
        have hx : x.1 ∈ ({a0, b0} : Finset (Fin 3)) := hSab0 ▸ Set.mem_toFinset.mpr x.2
        rcases Finset.mem_insert.mp hx with hxa | hxb
        · exact Or.inl (Subtype.ext hxa)
        · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp hxb))
      have h_ab : (D.induce S).Adj a b := by
        rcases Relation.ReflTransGen.cases_head (hSsc a b) with h | ⟨c, hac, _⟩
        · exact absurd h hab
        · have hc_eq : c = b := by
            rcases hSab c with rfl | rfl
            · exact absurd hac ((hL.induce S).not_adj_self a)
            · rfl
          exact hc_eq ▸ hac
      have h_ba : (D.induce S).Adj b a := by
        rcases Relation.ReflTransGen.cases_head (hSsc b a) with h | ⟨c, hbc, _⟩
        · exact absurd h hab.symm
        · have hc_eq : c = a := by
            rcases hSab c with rfl | rfl
            · rfl
            · exact absurd hbc ((hL.induce S).not_adj_self b)
          exact hc_eq ▸ hbc
      have h_aa : ¬ D.Adj a.1 a.1 := hL a.1
      have h_bb : ¬ D.Adj b.1 b.1 := hL b.1
      have h_ab' : D.Adj a.1 b.1 := induce_adj.mp h_ab
      have h_ba' : D.Adj b.1 a.1 := induce_adj.mp h_ba
      let e : S ≃ Fin 2 :=
        { toFun := fun x ↦ if x = a then 0 else 1
          invFun := fun i ↦ if i = 0 then a else b
          left_inv := fun x ↦ by rcases hSab x with rfl | rfl <;> simp [hab.symm]
          right_inv := fun i ↦ by fin_cases i <;> simp [hab.symm] }
      refine ⟨2, le_rfl, ⟨⟨e, fun {x y} ↦ ?_⟩⟩⟩
      simp only [induce_adj]
      rcases hSab x with rfl | rfl <;> rcases hSab y with rfl | rfl
      · simp [e, h_aa, directedCycle_adj]
      · simp [e, hab.symm, h_ab', directedCycle_adj]
      · simp [e, hab.symm, h_ba', directedCycle_adj]
      · simp [e, hab.symm, h_bb, directedCycle_adj]
  have hncard : D.complSpectrum.ncard = 3 :=
    (ncard_complSpectrum_eq_three_iff hL hD_sc hnotC).mpr hall
  have hspec : D.complSpectrum = {0, 1, D.spectralRadius} :=
    (forall_subsingleton_or_isCycleDigraph_of_ncard_complSpectrum_eq_three hL hD_sc
      hncard).2.2.2.1
  exact ⟨D, hL, hD_sc, hnotC, h1ρ, hspec, hncard⟩

end Witnesses

end Digraph
