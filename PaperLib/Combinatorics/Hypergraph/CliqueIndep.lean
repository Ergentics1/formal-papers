module

public import PaperLib.Combinatorics.Hypergraph.DeCaen
public import PaperLib.Combinatorics.Hypergraph.TwoGraph
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.PiLex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cliques, Weak Independence Numbers, and Lexicographic First-Difference Combinatorics

This module extends cliques, clique numbers, and weak independence numbers (building on
`TauCeti.UniformHypergraph.indepNum` from `PaperLib.Combinatorics.Hypergraph.DeCaen`) together
with lexicographic first-difference combinatorics on `TauCeti.UniformHypergraph`:

1. **Cliques, clique numbers, and weak independence API** (`IsClique`, `IsNClique`,
   `IsNWeakIndep`, `cliqueNum`, `IsWeakIndep.card_le_indepNum`, `indepNum_le_iff`): downward
   closure, vacuous small-subset cliques and weak independent sets, maximum attainment,
   complementation duality `H.edgeCompl.cliqueNum = H.indepNum` and
   `H.edgeCompl.indepNum = H.cliqueNum`, functoriality along `IsInducedEmbed` and `mapEquiv`,
   and exact compatibility with `SimpleGraph.cliqueNum` and `SimpleGraph.indepNum` via
   `SimpleGraph.toUniformHypergraph`.
2. **First-difference index on lexicographic products** (`Pi.firstDiff`): symmetry, lexicographic
   order characterization `α < β ↔ ofLex α (firstDiff α β) < ofLex β (firstDiff α β)`, ultrametric
   triangle inequality, consecutive distinctness on `Lex (I → Fin 2)` chains, exact interval-minimum
   formula along strictly increasing binary chains, and uniqueness of the minimum index on every
   nonempty interval.
3. **Non-vacuity witnesses** on `Fin 2`: the single-edge graph `K₂` on `Fin 2` separated from
   `empty 2 (Fin 2)` together with explicit `Pi.firstDiff` evaluations on `Lex (Fin 2 → Fin 2)`.

## Main declarations

- `TauCeti.UniformHypergraph.IsClique`, `IsNClique`, `IsNWeakIndep`, `cliqueNum`
- `TauCeti.UniformHypergraph.IsWeakIndep.card_le_indepNum`, `indepNum_le_iff`,
  `exists_isNWeakIndep_indepNum`, `min_card_sub_one_le_indepNum`, `indepNum_mapEquiv`
- `TauCeti.UniformHypergraph.isClique_compl_iff_isWeakIndep`,
  `isWeakIndep_compl_iff_isClique`, `cliqueNum_compl`, `indepNum_compl`
- `SimpleGraph.isClique_toUniformHypergraph_iff`,
  `SimpleGraph.isWeakIndep_toUniformHypergraph_iff_isIndepSet`,
  `SimpleGraph.cliqueNum_toUniformHypergraph`, `SimpleGraph.indepNum_toUniformHypergraph`
- `Pi.firstDiff`, `Pi.lex_lt_iff_ofLex_lt_firstDiff`, `Pi.min_firstDiff_le`,
  `Pi.firstDiff_ne_of_lt_of_lt`, `Pi.firstDiff_eq_min_of_lt_of_lt`,
  `Pi.firstDiff_strictMono_eq_inf'`, `Pi.existsUnique_mem_Ico_firstDiff_eq_inf'`
- `TauCeti.UniformHypergraph.singleEdgeFin2`, `exists_nontrivial_cliqueIndep_witnesses`
-/

@[expose] public section

open Finset

/-! ### 1. Cliques, Clique Numbers, and Weak Independence Numbers -/

namespace TauCeti.UniformHypergraph

section CliqueAndIndep

variable {r : ℕ} {U V : Type*}

/-- A finite vertex subset `C : Finset V` is a **clique** of an `r`-uniform hypergraph `H` if every
`r`-element subset `e ⊆ C` belongs to `H.edges`. -/
def IsClique (H : UniformHypergraph r V) (C : Finset V) : Prop :=
  ∀ ⦃e : Finset V⦄, #e = r → e ⊆ C → e ∈ H.edges

/-- Definitional unfolding of `H.IsClique C`. -/
lemma isClique_def (H : UniformHypergraph r V) (C : Finset V) :
    H.IsClique C = (∀ ⦃e : Finset V⦄, #e = r → e ⊆ C → e ∈ H.edges) := by rfl

/-- Characterization of `H.IsClique C`. -/
@[simp, grind =] lemma isClique_iff {H : UniformHypergraph r V} {C : Finset V} :
    H.IsClique C ↔ ∀ ⦃e : Finset V⦄, #e = r → e ⊆ C → e ∈ H.edges := Iff.rfl

instance [DecidableEq V] (H : UniformHypergraph r V) : DecidablePred H.IsClique := fun C ↦
  decidable_of_iff (∀ e ∈ C.powersetCard r, e ∈ H.edges)
    ⟨fun h _ her heC ↦ h _ (mem_powersetCard.mpr ⟨heC, her⟩),
     fun h _ he ↦ h (mem_powersetCard.mp he).2 (mem_powersetCard.mp he).1⟩

/-- A finite vertex subset `C : Finset V` is an **`s`-clique** of `H` if `C` is a clique of `H` of
cardinality `s`. -/
def IsNClique (H : UniformHypergraph r V) (s : ℕ) (C : Finset V) : Prop :=
  H.IsClique C ∧ #C = s

/-- Definitional unfolding of `H.IsNClique s C`. -/
lemma isNClique_def (H : UniformHypergraph r V) (s : ℕ) (C : Finset V) :
    H.IsNClique s C = (H.IsClique C ∧ #C = s) := by rfl

/-- Characterization of `H.IsNClique s C`. -/
@[simp, grind =] lemma isNClique_iff {H : UniformHypergraph r V} {s : ℕ} {C : Finset V} :
    H.IsNClique s C ↔ H.IsClique C ∧ #C = s := Iff.rfl

lemma IsNClique.isClique {H : UniformHypergraph r V} {s : ℕ} {C : Finset V}
    (h : H.IsNClique s C) : H.IsClique C := h.1

lemma IsNClique.card_eq {H : UniformHypergraph r V} {s : ℕ} {C : Finset V}
    (h : H.IsNClique s C) : #C = s := h.2

/-- A finite vertex subset `I : Finset V` is a **weak `s`-independent set** of `H` if `I` is a
weak independent set of `H` of cardinality `s`. -/
def IsNWeakIndep (H : UniformHypergraph r V) (s : ℕ) (I : Finset V) : Prop :=
  H.IsWeakIndep I ∧ #I = s

/-- Definitional unfolding of `H.IsNWeakIndep s I`. -/
lemma isNWeakIndep_def (H : UniformHypergraph r V) (s : ℕ) (I : Finset V) :
    H.IsNWeakIndep s I = (H.IsWeakIndep I ∧ #I = s) := by rfl

/-- Characterization of `H.IsNWeakIndep s I`. -/
@[simp, grind =] lemma isNWeakIndep_iff {H : UniformHypergraph r V} {s : ℕ} {I : Finset V} :
    H.IsNWeakIndep s I ↔ H.IsWeakIndep I ∧ #I = s := Iff.rfl

lemma IsNWeakIndep.isWeakIndep {H : UniformHypergraph r V} {s : ℕ} {I : Finset V}
    (h : H.IsNWeakIndep s I) : H.IsWeakIndep I := h.1

lemma IsNWeakIndep.card_eq {H : UniformHypergraph r V} {s : ℕ} {I : Finset V}
    (h : H.IsNWeakIndep s I) : #I = s := h.2

/-- Cliques are closed downwards under subset inclusion. -/
lemma IsClique.subset {H : UniformHypergraph r V} {C₁ C₂ : Finset V}
    (hC₂ : H.IsClique C₂) (hsub : C₁ ⊆ C₂) : H.IsClique C₁ :=
  fun _ her heC₁ ↦ hC₂ her (heC₁.trans hsub)

/-- Every vertex subset `S : Finset V` with `#S < r` is vacuously a clique of `H`. -/
lemma isClique_of_card_lt (H : UniformHypergraph r V) {S : Finset V} (hS : #S < r) :
    H.IsClique S :=
  fun _ her heS ↦ absurd (her ▸ card_le_card heS) (not_le_of_gt hS)

/-- When `1 ≤ r`, the empty set is a clique of every `r`-uniform hypergraph. -/
lemma isClique_empty (H : UniformHypergraph r V) (hr : 1 ≤ r) : H.IsClique ∅ :=
  H.isClique_of_card_lt (by rw [card_empty]; exact hr)

/-- Every vertex subset `S : Finset V` with `#S < r` is a weak independent set of `H`. -/
lemma isWeakIndep_of_lt_card (H : UniformHypergraph r V) {S : Finset V} (hS : #S < r) :
    H.IsWeakIndep S :=
  isWeakIndep_iff.mpr fun e he heS ↦
    absurd (H.edge_card e he ▸ card_le_card heS) (not_le_of_gt hS)

/-- In the complete `r`-uniform hypergraph on `V`, every vertex subset is a clique. -/
lemma isClique_complete [Fintype V] (C : Finset V) :
    (complete r V).IsClique C :=
  fun _ her _ ↦ mem_edges_complete.mpr her

/-- In the empty `r`-uniform hypergraph on `V`, every vertex subset is weakly independent. -/
lemma isWeakIndep_empty_hypergraph (I : Finset V) :
    (empty r V).IsWeakIndep I := by
  simp [isWeakIndep_iff]

/-- In `H.induce S`, a subset `C ⊆ S` is a clique iff `C` is a clique of `H`. -/
lemma isClique_induce_iff [DecidableEq V] {H : UniformHypergraph r V} {S C : Finset V}
    (hCS : C ⊆ S) : (H.induce S).IsClique C ↔ H.IsClique C :=
  ⟨fun h _ her heC ↦ (mem_induce_edges_iff.mp (h her heC)).1,
   fun h _ her heC ↦ mem_induce_edges_iff.mpr ⟨h her heC, heC.trans hCS⟩⟩

/-- In `H.induce S`, a subset `I ⊆ S` is weakly independent iff `I` is weakly independent in
`H`. -/
lemma isWeakIndep_induce_iff [DecidableEq V] {H : UniformHypergraph r V} {S I : Finset V}
    (hIS : I ⊆ S) : (H.induce S).IsWeakIndep I ↔ H.IsWeakIndep I :=
  ⟨fun h ↦ isWeakIndep_iff.mpr fun e he heI ↦
      isWeakIndep_iff.mp h e (mem_induce_edges_iff.mpr ⟨he, heI.trans hIS⟩) heI,
   fun h ↦ isWeakIndep_iff.mpr fun e he heI ↦
      isWeakIndep_iff.mp h e (mem_induce_edges_iff.mp he).1 heI⟩

/-- The **clique number** `ω(H)` of an `r`-uniform hypergraph `H` on `V`: the supremum in `ℕ` of
cardinalities `#C` of finite cliques `C : Finset V` of `H` (attained when `V` is finite and
`1 ≤ r`). -/
noncomputable def cliqueNum (H : UniformHypergraph r V) : ℕ :=
  sSup {s : ℕ | ∃ C : Finset V, H.IsNClique s C}

/-- Definitional unfolding of `H.cliqueNum`. -/
lemma cliqueNum_def (H : UniformHypergraph r V) :
    H.cliqueNum = sSup {s : ℕ | ∃ C : Finset V, H.IsNClique s C} := by rfl

private lemma bddAbove_isNClique {V : Type*} [Finite V] (H : UniformHypergraph r V) :
    BddAbove {s : ℕ | ∃ C : Finset V, H.IsNClique s C} := by
  have := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨C, _, hcard⟩ ↦ hcard ▸ card_le_univ C⟩

/-- Every clique `C` of `H` has cardinality at most `H.cliqueNum`. -/
lemma IsClique.card_le_cliqueNum [Finite V] {H : UniformHypergraph r V} {C : Finset V}
    (hC : H.IsClique C) : #C ≤ H.cliqueNum :=
  le_csSup H.bddAbove_isNClique ⟨C, hC, rfl⟩

/-- Every weak independent set `I` of `H` has cardinality at most `H.indepNum`. -/
lemma IsWeakIndep.card_le_indepNum [Fintype V] [DecidableEq V] {H : UniformHypergraph r V}
    {I : Finset V} (hI : H.IsWeakIndep I) : #I ≤ H.indepNum :=
  H.card_le_indepNum_of_isWeakIndep hI

/-- Upper bound criterion for `H.cliqueNum`: if every clique of `H` has size at most `k`, then
`H.cliqueNum ≤ k`. -/
lemma cliqueNum_le_iff [Finite V] {H : UniformHypergraph r V} {k : ℕ} :
    H.cliqueNum ≤ k ↔ ∀ C : Finset V, H.IsClique C → #C ≤ k :=
  ⟨fun hk _ hC ↦ hC.card_le_cliqueNum.trans hk,
   fun h ↦ csSup_le' fun _ ⟨C, hC, hcard⟩ ↦ hcard ▸ h C hC⟩

/-- Upper bound criterion for `H.indepNum`: if every weak independent set of `H` has size at most
`k`, then `H.indepNum ≤ k`. -/
lemma indepNum_le_iff [Fintype V] [DecidableEq V] {H : UniformHypergraph r V} {k : ℕ} :
    H.indepNum ≤ k ↔ ∀ I : Finset V, H.IsWeakIndep I → #I ≤ k :=
  ⟨fun hk _ hI ↦ hI.card_le_indepNum.trans hk,
   fun h ↦ by rw [indepNum_def]; exact Finset.sup_le fun I hI ↦ h I (mem_filter.mp hI).2⟩

/-- When `1 ≤ r` or `∅ ∈ H.edges`, `H.cliqueNum` is attained by a clique of `H`. For arbitrary `r`,
`H.cliqueNum` is always attained because `∅` is a clique whenever `1 ≤ r` and when `r = 0` either
`∅ ∈ H.edges` (so `univ` is a clique) or no clique exists (`cliqueNum = 0`, attained only when
`∅ ∈ H.edges`). In particular, for `1 ≤ r`, there exists `C` with `H.IsNClique H.cliqueNum C`. -/
theorem exists_isNClique_cliqueNum [Finite V] (H : UniformHypergraph r V) (hr : 1 ≤ r) :
    ∃ C : Finset V, H.IsNClique H.cliqueNum C :=
  Nat.sSup_mem (s := {s : ℕ | ∃ C : Finset V, H.IsNClique s C})
    ⟨0, ∅, H.isClique_empty hr, card_empty⟩ H.bddAbove_isNClique

/-- For `1 ≤ r`, `H.indepNum` is attained by a weak independent set of `H`. -/
theorem exists_isNWeakIndep_indepNum [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (hr : 1 ≤ r) : ∃ I : Finset V, H.IsNWeakIndep H.indepNum I :=
  let ⟨I, hI, hIc⟩ := H.exists_isWeakIndep_card_eq_indepNum hr
  ⟨I, hI, hIc⟩

/-- The clique number of `H` is at most `Fintype.card V`. -/
theorem cliqueNum_le_card [Fintype V] (H : UniformHypergraph r V) :
    H.cliqueNum ≤ Fintype.card V :=
  cliqueNum_le_iff.mpr fun C _ ↦ card_le_univ C

/-- For `1 ≤ r`, every `r`-uniform hypergraph on `V` has `min (Fintype.card V) (r - 1) ≤
H.cliqueNum`. -/
theorem min_card_sub_one_le_cliqueNum [Fintype V] (H : UniformHypergraph r V) (hr : 1 ≤ r) :
    min (Fintype.card V) (r - 1) ≤ H.cliqueNum := by
  obtain ⟨S, -, hScard⟩ := exists_subset_card_eq (s := (univ : Finset V))
    (by simp : min (Fintype.card V) (r - 1) ≤ #(univ : Finset V))
  exact hScard ▸ (H.isClique_of_card_lt (by omega)).card_le_cliqueNum

/-- Every `r`-uniform hypergraph on `V` with `1 ≤ r` has `min (Fintype.card V) (r - 1) ≤
H.indepNum`. -/
theorem min_card_sub_one_le_indepNum [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (hr : 1 ≤ r) : min (Fintype.card V) (r - 1) ≤ H.indepNum := by
  obtain ⟨S, -, hScard⟩ := exists_subset_card_eq (s := (univ : Finset V))
    (by simp : min (Fintype.card V) (r - 1) ≤ #(univ : Finset V))
  exact hScard ▸ (H.isWeakIndep_of_lt_card (by omega)).card_le_indepNum

/-- Exact clique number of the complete `r`-uniform hypergraph: `Fintype.card V`. -/
@[simp] theorem cliqueNum_complete [Fintype V] :
    (complete r V).cliqueNum = Fintype.card V :=
  le_antisymm (complete r V).cliqueNum_le_card
    (by simpa using (isClique_complete (r := r) (univ : Finset V)).card_le_cliqueNum)

/-- Exact clique number of the empty `r`-uniform hypergraph for `1 ≤ r`:
`min (Fintype.card V) (r - 1)`. -/
@[simp] theorem cliqueNum_empty [Fintype V] {r : ℕ} (hr : 1 ≤ r) :
    (empty r V).cliqueNum = min (Fintype.card V) (r - 1) := by
  refine le_antisymm (cliqueNum_le_iff.mpr fun C hC ↦ ?_)
    ((empty r V).min_card_sub_one_le_cliqueNum hr)
  refine le_min (card_le_univ C) ?_
  by_contra! hlt
  obtain ⟨e, heC, her⟩ := exists_subset_card_eq (by omega : r ≤ #C)
  have hem := hC her heC
  rw [edges_empty] at hem
  exact notMem_empty e hem

/-! ### Complementation Duality and Functoriality -/

/-- **Clique–weak-independence complementation duality**: in the hypergraph complement
`H.edgeCompl`, `S` is a clique of `H.edgeCompl` if and only if `S` is a weak independent set of
`H`. -/
theorem isClique_compl_iff_isWeakIndep [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {S : Finset V} :
    H.edgeCompl.IsClique S ↔ H.IsWeakIndep S := by
  simp only [isClique_iff, mem_edgeCompl_edges_iff, isWeakIndep_iff]
  exact ⟨fun h e he heS ↦ (h (H.edge_card e he) heS).2 he,
         fun h e her heS ↦ ⟨her, fun he ↦ h e he heS⟩⟩

/-- Dual **complementation equivalence**: `S` is a weak independent set of `H.edgeCompl` if and
only if `S` is a clique of `H`. -/
theorem isWeakIndep_compl_iff_isClique [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {S : Finset V} :
    H.edgeCompl.IsWeakIndep S ↔ H.IsClique S := by
  rw [← isClique_compl_iff_isWeakIndep, edgeCompl_edgeCompl]

/-- The clique number of `H.edgeCompl` equals the weak independence number of `H`. -/
@[simp, grind =] theorem cliqueNum_compl [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    H.edgeCompl.cliqueNum = H.indepNum :=
  le_antisymm
    (cliqueNum_le_iff.mpr fun _ hC ↦ (isClique_compl_iff_isWeakIndep.mp hC).card_le_indepNum)
    (indepNum_le_iff.mpr fun _ hI ↦ (isClique_compl_iff_isWeakIndep.mpr hI).card_le_cliqueNum)

/-- The weak independence number of `H.edgeCompl` equals the clique number of `H`. -/
@[simp, grind =] theorem indepNum_compl [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    H.edgeCompl.indepNum = H.cliqueNum := by
  rw [← cliqueNum_compl, edgeCompl_edgeCompl]

/-- Induced embeddings preserve and reflect cliques via `Finset.image`. -/
theorem IsInducedEmbed.isClique_iff [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} {f : U → V} (hf : F.IsInducedEmbed H f) {C : Finset U} :
    H.IsClique (C.image f) ↔ F.IsClique C := by
  rcases isInducedEmbed_iff.mp hf with ⟨hfinj, hiff⟩
  refine ⟨fun h e her heC ↦ (hiff her).mpr
      (h (by rwa [card_image_of_injective e hfinj]) (image_subset_image heC)),
    fun h e' her' he'C ↦ ?_⟩
  classical
  let e : Finset U := C.filter fun u ↦ f u ∈ e'
  have himg : e.image f = e' := by
    ext v
    simp only [e, mem_image, mem_filter]
    refine ⟨fun ⟨u, ⟨_, hfu⟩, hfv⟩ ↦ hfv ▸ hfu, fun hv ↦ ?_⟩
    obtain ⟨u, huC, rfl⟩ := mem_image.mp (he'C hv)
    exact ⟨u, ⟨huC, hv⟩, rfl⟩
  have her : #e = r := by rw [← card_image_of_injective e hfinj, himg, her']
  rw [← himg]
  exact (hiff her).mp (h her (filter_subset _ C))

/-- Induced embeddings preserve and reflect weak independent sets via `Finset.image`. -/
theorem IsInducedEmbed.isWeakIndep_iff [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} {f : U → V} (hf : F.IsInducedEmbed H f) {I : Finset U} :
    H.IsWeakIndep (I.image f) ↔ F.IsWeakIndep I := by
  rcases isInducedEmbed_iff.mp hf with ⟨hfinj, hiff⟩
  refine ⟨fun h ↦ TauCeti.UniformHypergraph.isWeakIndep_iff.mpr fun e he heI ↦
      TauCeti.UniformHypergraph.isWeakIndep_iff.mp h (e.image f)
        ((hiff (F.edge_card e he)).mp he) (image_subset_image heI),
    fun h ↦ TauCeti.UniformHypergraph.isWeakIndep_iff.mpr fun e' he' he'I ↦ ?_⟩
  classical
  let e : Finset U := I.filter fun u ↦ f u ∈ e'
  have himg : e.image f = e' := by
    ext v
    simp only [e, mem_image, mem_filter]
    refine ⟨fun ⟨u, ⟨_, hfu⟩, hfv⟩ ↦ hfv ▸ hfu, fun hv ↦ ?_⟩
    obtain ⟨u, huI, rfl⟩ := mem_image.mp (he'I hv)
    exact ⟨u, ⟨huI, hv⟩, rfl⟩
  have her : #e = r := by rw [← card_image_of_injective e hfinj, himg, H.edge_card e' he']
  exact TauCeti.UniformHypergraph.isWeakIndep_iff.mp h e ((hiff her).mpr (himg.symm ▸ he'))
    (filter_subset _ I)

/-- Monotonicity of `cliqueNum` along an induced embedding `F.IsInducedEmbed H f`. -/
theorem IsInducedEmbed.cliqueNum_le [Finite U] [Finite V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} {f : U → V}
    (hf : F.IsInducedEmbed H f) : F.cliqueNum ≤ H.cliqueNum := by
  refine cliqueNum_le_iff.mpr fun C hC ↦ ?_
  rw [← card_image_of_injective C (isInducedEmbed_iff.mp hf).1]
  exact (hf.isClique_iff.mpr hC).card_le_cliqueNum

/-- Monotonicity of `indepNum` along an induced embedding `F.IsInducedEmbed H f`. -/
theorem IsInducedEmbed.indepNum_le [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} {f : U → V}
    (hf : F.IsInducedEmbed H f) : F.indepNum ≤ H.indepNum := by
  refine indepNum_le_iff.mpr fun I hI ↦ ?_
  rw [← card_image_of_injective I (isInducedEmbed_iff.mp hf).1]
  exact (hf.isWeakIndep_iff.mpr hI).card_le_indepNum

/-- Isomorphic `r`-uniform hypergraphs have equal clique numbers. -/
theorem Iso.cliqueNum_eq [Finite U] [Finite V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : F.Iso H) : F.cliqueNum = H.cliqueNum := by
  classical
  exact le_antisymm φ.isInducedEmbed.cliqueNum_le φ.symm.isInducedEmbed.cliqueNum_le

/-- Pushing forward along `φ : U ≃ V` preserves `cliqueNum`. -/
@[simp] theorem cliqueNum_mapEquiv [Finite U] [Finite V] (φ : U ≃ V)
    (F : UniformHypergraph r U) : (F.mapEquiv φ).cliqueNum = F.cliqueNum :=
  (F.isoMapEquiv φ).symm.cliqueNum_eq

/-- Pushing forward along `φ : U ≃ V` preserves `indepNum`. -/
@[simp] theorem indepNum_mapEquiv [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (φ : U ≃ V) (F : UniformHypergraph r U) : (F.mapEquiv φ).indepNum = F.indepNum :=
  (F.isoMapEquiv φ).symm.indepNum_eq

end CliqueAndIndep

end TauCeti.UniformHypergraph

/-! ### Bridge to `SimpleGraph` Cliques and Independent Sets -/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A vertex subset `S : Finset V` is a clique of `G.toUniformHypergraph` if and only if `S` is a
clique of `G`. -/
@[grind =] theorem isClique_toUniformHypergraph_iff {S : Finset V} :
    G.toUniformHypergraph.IsClique S ↔ G.IsClique (S : Set V) := by
  rw [TauCeti.UniformHypergraph.isClique_iff, SimpleGraph.isClique_iff]
  refine ⟨fun h u hu v hv huv ↦ ?_, fun h e he2 heS ↦ ?_⟩
  · exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mp
      (h (card_pair huv) (insert_subset hu (singleton_subset_iff.mpr hv)))
  · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
    rw [SimpleGraph.insert_mem_toUniformHypergraph_edges]
    exact h (heS (mem_insert_self u {v})) (heS (mem_insert_of_mem (mem_singleton_self v))) huv

/-- A vertex subset `S : Finset V` is an `s`-clique of `G.toUniformHypergraph` if and only if `S`
is an `s`-clique of `G`. -/
@[grind =] theorem isNClique_toUniformHypergraph_iff {s : ℕ} {S : Finset V} :
    G.toUniformHypergraph.IsNClique s S ↔ G.IsNClique s S := by
  rw [TauCeti.UniformHypergraph.isNClique_iff, G.isClique_toUniformHypergraph_iff,
    SimpleGraph.isNClique_iff]

/-- A vertex subset `S : Finset V` is a weak independent set of `G.toUniformHypergraph` if and
only if `S` is an independent set of `G`. -/
@[grind =] theorem isWeakIndep_toUniformHypergraph_iff_isIndepSet {S : Finset V} :
    G.toUniformHypergraph.IsWeakIndep S ↔ G.IsIndepSet (S : Set V) := by
  rw [TauCeti.UniformHypergraph.isWeakIndep_iff, SimpleGraph.isIndepSet_iff]
  refine ⟨fun h u hu v hv _ hadj ↦ h {u, v}
      (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hadj)
      (insert_subset hu (singleton_subset_iff.mpr hv)),
    fun h e he heS ↦ ?_⟩
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (G.toUniformHypergraph.edge_card e he)
  exact h (heS (mem_insert_self u {v})) (heS (mem_insert_of_mem (mem_singleton_self v))) huv
    (SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he)

/-- A vertex subset `S : Finset V` is a weak `s`-independent set of `G.toUniformHypergraph` if
and only if `S` is an `s`-independent set of `G`. -/
@[grind =] theorem isNWeakIndep_toUniformHypergraph_iff {s : ℕ} {S : Finset V} :
    G.toUniformHypergraph.IsNWeakIndep s S ↔ G.IsNIndepSet s S := by
  rw [TauCeti.UniformHypergraph.isNWeakIndep_iff,
    G.isWeakIndep_toUniformHypergraph_iff_isIndepSet, SimpleGraph.isNIndepSet_iff]

/-- Exact equality `G.toUniformHypergraph.cliqueNum = G.cliqueNum`. -/
@[simp, grind =] theorem cliqueNum_toUniformHypergraph :
    G.toUniformHypergraph.cliqueNum = G.cliqueNum := by
  simp only [TauCeti.UniformHypergraph.cliqueNum_def, SimpleGraph.cliqueNum,
    G.isNClique_toUniformHypergraph_iff]

/-- Exact equality `G.toUniformHypergraph.indepNum = G.indepNum`. -/
@[simp, grind =] theorem indepNum_toUniformHypergraph :
    G.toUniformHypergraph.indepNum = G.indepNum := by
  refine le_antisymm
    (TauCeti.UniformHypergraph.indepNum_le_iff.mpr fun I hI ↦
      (G.isWeakIndep_toUniformHypergraph_iff_isIndepSet.mp hI).card_le_indepNum)
    ?_
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hns := G.isNWeakIndep_toUniformHypergraph_iff.mpr hs
  exact hns.card_eq ▸ hns.isWeakIndep.card_le_indepNum

end SimpleGraph

/-! ### 2. Combinatorial Laws of the First-Difference Index on Lexicographic Products -/

namespace Pi

section FirstDiffGeneral

variable {I B : Type*} [Fintype I]

lemma nonempty_filter_ofLex_ne [DecidableEq B] {α β : Lex (I → B)} (h : α ≠ β) :
    (univ.filter fun i : I ↦ ofLex α i ≠ ofLex β i).Nonempty := by
  by_contra! hemp
  apply h
  apply ofLex_inj.mp
  ext i
  by_contra hne
  exact notMem_empty i (hemp ▸ mem_filter.mpr ⟨mem_univ i, hne⟩)

variable [LinearOrder I]

/-- The **first-difference index** `δ(α, β) = min {i : I | α i ≠ β i}` of two distinct elements
`α ≠ β` in the lexicographic product `Lex (I → B)` over a finite linearly ordered index type `I`. -/
def firstDiff [DecidableEq B] {α β : Lex (I → B)} (h : α ≠ β) : I :=
  (univ.filter fun i : I ↦ ofLex α i ≠ ofLex β i).min' (nonempty_filter_ofLex_ne h)

/-- Definitional unfolding of `Pi.firstDiff`. -/
lemma firstDiff_def [DecidableEq B] {α β : Lex (I → B)} (h : α ≠ β) :
    firstDiff h =
      (univ.filter fun i : I ↦ ofLex α i ≠ ofLex β i).min' (nonempty_filter_ofLex_ne h) := by rfl

/-- At `firstDiff h`, `α` and `β` differ. -/
lemma ofLex_ne_firstDiff [DecidableEq B] {α β : Lex (I → B)} (h : α ≠ β) :
    ofLex α (firstDiff h) ≠ ofLex β (firstDiff h) :=
  (mem_filter.mp (min'_mem _ (nonempty_filter_ofLex_ne h))).2

/-- Below `firstDiff h`, `α` and `β` agree at every coordinate `j < firstDiff h`. -/
lemma ofLex_eq_of_lt_firstDiff [DecidableEq B] {α β : Lex (I → B)} (h : α ≠ β) {j : I}
    (hj : j < firstDiff h) : ofLex α j = ofLex β j := by
  by_contra hne
  exact not_le_of_gt hj (min'_le _ j (mem_filter.mpr ⟨mem_univ j, hne⟩))

/-- Any coordinate `i : I` where `α` and `β` differ satisfies `firstDiff h ≤ i`. -/
lemma firstDiff_le_of_ne [DecidableEq B] {α β : Lex (I → B)} (h : α ≠ β) {i : I}
    (hi : ofLex α i ≠ ofLex β i) : firstDiff h ≤ i :=
  min'_le _ i (mem_filter.mpr ⟨mem_univ i, hi⟩)

/-- Unique characterization of `firstDiff h` as the coordinate where `α` and `β` first differ. -/
theorem firstDiff_eq_iff [DecidableEq B] {α β : Lex (I → B)} (h : α ≠ β) {i : I} :
    firstDiff h = i ↔ (∀ j < i, ofLex α j = ofLex β j) ∧ ofLex α i ≠ ofLex β i := by
  refine ⟨fun hi ↦ hi ▸ ⟨fun _ hj ↦ ofLex_eq_of_lt_firstDiff h hj, ofLex_ne_firstDiff h⟩, ?_⟩
  rintro ⟨hpre, hne⟩
  refine le_antisymm (firstDiff_le_of_ne h hne) ?_
  by_contra! hlt
  exact ofLex_ne_firstDiff h (hpre _ hlt)

/-- Symmetry of the first-difference index: `δ(α, β) = δ(β, α)`. -/
theorem firstDiff_comm [DecidableEq B] {α β : Lex (I → B)} (h : α ≠ β) :
    firstDiff h = firstDiff h.symm := by
  rw [firstDiff_eq_iff]
  exact ⟨fun j hj ↦ (ofLex_eq_of_lt_firstDiff h.symm hj).symm, (ofLex_ne_firstDiff h.symm).symm⟩

/-- **Lexicographic order characterization via `firstDiff`**: for `α ≠ β` in `Lex (I → B)`,
`α < β` holds if and only if `ofLex α (firstDiff h) < ofLex β (firstDiff h)`. -/
theorem lex_lt_iff_ofLex_lt_firstDiff [LinearOrder B] {α β : Lex (I → B)} (h : α ≠ β) :
    α < β ↔ ofLex α (firstDiff h) < ofLex β (firstDiff h) := by
  refine ⟨?_, fun hlt ↦ ⟨firstDiff h, fun j hj ↦ ofLex_eq_of_lt_firstDiff h hj, hlt⟩⟩
  rintro ⟨i, hpre, hlt⟩
  have hi : firstDiff h = i := (firstDiff_eq_iff h).mpr ⟨hpre, hlt.ne⟩
  rwa [hi]

/-- Whenever `α < β`, `ofLex α (firstDiff α.ne_of_lt) < ofLex β (firstDiff α.ne_of_lt)`. -/
lemma ofLex_lt_firstDiff_of_lt [LinearOrder B] {α β : Lex (I → B)} (h : α < β) :
    ofLex α (firstDiff h.ne) < ofLex β (firstDiff h.ne) :=
  (lex_lt_iff_ofLex_lt_firstDiff h.ne).mp h

/-- **Ultrametric triangle inequality** for `firstDiff`: for pairwise distinct `α, β, γ`,
`min (δ(α, β)) (δ(β, γ)) ≤ δ(α, γ)`. -/
theorem min_firstDiff_le [DecidableEq B] {α β γ : Lex (I → B)}
    (hab : α ≠ β) (hbc : β ≠ γ) (hac : α ≠ γ) :
    min (firstDiff hab) (firstDiff hbc) ≤ firstDiff hac := by
  by_contra! hlt
  have h1 : ofLex α (firstDiff hac) = ofLex β (firstDiff hac) :=
    ofLex_eq_of_lt_firstDiff hab (lt_of_lt_of_le hlt (min_le_left _ _))
  have h2 : ofLex β (firstDiff hac) = ofLex γ (firstDiff hac) :=
    ofLex_eq_of_lt_firstDiff hbc (lt_of_lt_of_le hlt (min_le_right _ _))
  exact ofLex_ne_firstDiff hac (h1.trans h2)

/-- **Strict ultrametric equality**: if `δ(α, β) ≠ δ(β, γ)`, then
`δ(α, γ) = min (δ(α, β)) (δ(β, γ))`. -/
theorem firstDiff_eq_min_of_ne [DecidableEq B] {α β γ : Lex (I → B)}
    (hab : α ≠ β) (hbc : β ≠ γ) (hac : α ≠ γ) (hne : firstDiff hab ≠ firstDiff hbc) :
    firstDiff hac = min (firstDiff hab) (firstDiff hbc) := by
  refine le_antisymm ?_ (min_firstDiff_le hab hbc hac)
  rcases hne.lt_or_gt with hlt | hgt
  · rw [min_eq_left hlt.le]
    refine firstDiff_le_of_ne hac fun heq ↦ ofLex_ne_firstDiff hab ?_
    exact heq.trans (ofLex_eq_of_lt_firstDiff hbc hlt).symm
  · rw [min_eq_right hgt.le]
    refine firstDiff_le_of_ne hac fun heq ↦ ofLex_ne_firstDiff hbc ?_
    exact (ofLex_eq_of_lt_firstDiff hab hgt).symm.trans heq

end FirstDiffGeneral

section FirstDiffBinary

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- **Consecutive distinctness on `Lex (I → Fin 2)`**: if `α < β < γ` in `Lex (I → Fin 2)`, then
`δ(α, β) ≠ δ(β, γ)`. -/
theorem firstDiff_ne_of_lt_of_lt {α β γ : Lex (I → Fin 2)} (hab : α < β) (hbc : β < γ) :
    firstDiff hab.ne ≠ firstDiff hbc.ne := by
  intro heq
  have h1 := ofLex_lt_firstDiff_of_lt hab
  have h2 := ofLex_lt_firstDiff_of_lt hbc
  rw [← heq] at h2
  omega

/-- On `Lex (I → Fin 2)`, whenever `α < β < γ`, `δ(α, γ) = min (δ(α, β)) (δ(β, γ))`. -/
theorem firstDiff_eq_min_of_lt_of_lt {α β γ : Lex (I → Fin 2)} (hab : α < β) (hbc : β < γ) :
    firstDiff (hab.trans hbc).ne = min (firstDiff hab.ne) (firstDiff hbc.ne) :=
  firstDiff_eq_min_of_ne hab.ne hbc.ne (hab.trans hbc).ne (firstDiff_ne_of_lt_of_lt hab hbc)

/-- **Interval-minimum identity along a strictly increasing binary chain**: for any strictly
increasing sequence `α : Fin (m + 1) → Lex (I → Fin 2)` and `0 ≤ a < b ≤ m`,
`δ(α a, α b) = min_{t ∈ [a, b)} δ(α t, α (t + 1))`. -/
theorem firstDiff_strictMono_eq_inf' {m : ℕ} {α : Fin (m + 1) → Lex (I → Fin 2)}
    (hα : StrictMono α) {a b : ℕ} (hab : a < b) (hbm : b ≤ m) :
    firstDiff (hα (by exact_mod_cast hab : (⟨a, by omega⟩ : Fin (m + 1)) < ⟨b, by omega⟩)).ne =
      (Ico a b).attach.inf' (by simp [nonempty_Ico, hab]) fun t ↦
        firstDiff (hα (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t.1) :
          (⟨t.1, by have := mem_Ico.mp t.2; omega⟩ : Fin (m + 1)) <
          ⟨t.1 + 1, by have := mem_Ico.mp t.2; omega⟩)).ne := by
  suffices h : ∀ d a (hb : a + (d + 1) ≤ m),
      firstDiff (hα (Fin.mk_lt_mk.mpr (by omega : a < a + (d + 1)) :
        (⟨a, by omega⟩ : Fin (m + 1)) < ⟨a + (d + 1), by omega⟩)).ne =
      (Ico a (a + (d + 1))).attach.inf' (by simp [nonempty_Ico]) fun t ↦
        firstDiff (hα (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t.1) :
          (⟨t.1, by have := mem_Ico.mp t.2; omega⟩ : Fin (m + 1)) <
          ⟨t.1 + 1, by have := mem_Ico.mp t.2; omega⟩)).ne by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    subst hd
    exact h d a hbm
  intro d
  induction d with
  | zero =>
    intro a hb
    have hIco : (Ico a (a + 1)).attach = {⟨a, mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self a⟩⟩} := by
      ext ⟨x, hx⟩
      simp only [mem_attach, mem_singleton, Subtype.mk.injEq, true_iff]
      have := mem_Ico.mp hx
      omega
    have hne : (Ico a (a + 1)).attach.Nonempty := by simp
    have hin : (Ico a (a + 1)).attach.inf' hne (fun t ↦
        firstDiff (hα (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t.1) :
          (⟨t.1, by have := mem_Ico.mp t.2; omega⟩ : Fin (m + 1)) <
          ⟨t.1 + 1, by have := mem_Ico.mp t.2; omega⟩)).ne) =
        firstDiff (hα (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a) :
          (⟨a, by omega⟩ : Fin (m + 1)) < ⟨a + 1, by omega⟩)).ne := by
      refine le_antisymm ?_ ?_
      · exact inf'_le _ (mem_attach _ ⟨a, mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self a⟩⟩)
      · refine le_inf' _ _ fun ⟨t, ht⟩ _ ↦ ?_
        have hta : t = a := by have := mem_Ico.mp ht; omega
        subst hta; exact le_rfl
    exact hin.symm
  | succ d ih =>
    intro a hb
    have h12 : (⟨a, by omega⟩ : Fin (m + 1)) < ⟨a + (d + 1), by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    have h23 : (⟨a + (d + 1), by omega⟩ : Fin (m + 1)) < ⟨a + (d + 1 + 1), by omega⟩ :=
      Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
    have hstep := firstDiff_eq_min_of_lt_of_lt (hα h12) (hα h23)
    have hih := ih a (by omega)
    refine hstep.trans (le_antisymm ?_ ?_)
    · refine le_inf' _ _ fun ⟨t, ht⟩ _ ↦ ?_
      rcases (Nat.lt_succ_iff_lt_or_eq.mp (mem_Ico.mp ht).2) with hlt | rfl
      · refine (min_le_left _ _).trans ?_
        rw [hih]
        exact inf'_le _ (mem_attach _ ⟨t, mem_Ico.mpr ⟨(mem_Ico.mp ht).1, hlt⟩⟩)
      · exact min_le_right _ _
    · refine le_min ?_ ?_
      · rw [hih]
        refine le_inf' _ _ fun ⟨t, ht⟩ _ ↦ ?_
        have ht' : t ∈ Ico a (a + (d + 1 + 1)) :=
          mem_Ico.mpr ⟨(mem_Ico.mp ht).1, (mem_Ico.mp ht).2.trans (Nat.lt_succ_self _)⟩
        exact inf'_le _ (mem_attach _ ⟨t, ht'⟩)
      · have hlast : a + (d + 1) ∈ Ico a (a + (d + 1 + 1)) :=
          mem_Ico.mpr ⟨by omega, Nat.lt_succ_self _⟩
        exact inf'_le _ (mem_attach _ ⟨a + (d + 1), hlast⟩)

/-- **Uniqueness of the minimum first-difference index along a binary chain**: on every nonempty
index interval `Ico a b` (`a < b ≤ m`), there is a unique index `p ∈ Ico a b` attaining
`min_{t ∈ Ico a b} δ(α t, α (t + 1))`, and every `q ∈ Ico a b` with `q ≠ p` satisfies
`δ(α p, α (p + 1)) < δ(α q, α (q + 1))`. -/
theorem existsUnique_mem_Ico_firstDiff_eq_inf' {m : ℕ} {α : Fin (m + 1) → Lex (I → Fin 2)}
    (hα : StrictMono α) {a b : ℕ} (hab : a < b) (hbm : b ≤ m) :
    let δ : (t : ℕ) → t < m → I := fun t ht ↦
      firstDiff (hα (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t) :
        (⟨t, by omega⟩ : Fin (m + 1)) < ⟨t + 1, by omega⟩)).ne
    let μ : I := (Ico a b).attach.inf' (by simp [nonempty_Ico, hab])
      fun t ↦ δ t.1 (lt_of_lt_of_le (mem_Ico.mp t.2).2 hbm)
    ∃! p : ℕ, ∃ hp : p ∈ Ico a b, δ p (lt_of_lt_of_le (mem_Ico.mp hp).2 hbm) = μ := by
  intro δ μ
  obtain ⟨⟨p, hp⟩, -, hp_eq⟩ := exists_mem_eq_inf'
    (s := (Ico a b).attach) (by simp [nonempty_Ico, hab])
    (fun t ↦ δ t.1 (lt_of_lt_of_le (mem_Ico.mp t.2).2 hbm))
  have huniq : ∀ {p₁ p₂ : ℕ} (hp₁ : p₁ ∈ Ico a b) (hp₂ : p₂ ∈ Ico a b),
      p₁ < p₂ →
      δ p₁ (lt_of_lt_of_le (mem_Ico.mp hp₁).2 hbm) = μ →
      δ p₂ (lt_of_lt_of_le (mem_Ico.mp hp₂).2 hbm) = μ → False := by
    intro p₁ p₂ hp₁ hp₂ hlt h1 h2
    have hp₂m : p₂ < m := lt_of_lt_of_le (mem_Ico.mp hp₂).2 hbm
    have hlt12 : (⟨p₁, by omega⟩ : Fin (m + 1)) < ⟨p₂, by omega⟩ := Fin.mk_lt_mk.mpr hlt
    have hlt23 : (⟨p₂, by omega⟩ : Fin (m + 1)) < ⟨p₂ + 1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (Nat.lt_succ_self p₂)
    have hinf12 := firstDiff_strictMono_eq_inf' hα hlt (by omega : p₂ ≤ m)
    have hle_sub : μ ≤ firstDiff (hα hlt12).ne := by
      rw [hinf12]
      refine le_inf' _ _ fun ⟨t, ht⟩ _ ↦ ?_
      have ht_ab : t ∈ Ico a b :=
        mem_Ico.mpr ⟨(mem_Ico.mp hp₁).1.trans (mem_Ico.mp ht).1,
          (mem_Ico.mp ht).2.trans (mem_Ico.mp hp₂).2⟩
      exact inf'_le _ (mem_attach _ ⟨t, ht_ab⟩)
    have hge_sub : firstDiff (hα hlt12).ne ≤ μ := by
      rw [hinf12, ← h1]
      exact inf'_le _ (mem_attach _ ⟨p₁, mem_Ico.mpr ⟨le_rfl, hlt⟩⟩)
    have heq12 : firstDiff (hα hlt12).ne = μ := le_antisymm hge_sub hle_sub
    exact firstDiff_ne_of_lt_of_lt (hα hlt12) (hα hlt23) (heq12.trans h2.symm)
  refine ⟨p, ⟨hp, hp_eq.symm⟩, ?_⟩
  rintro q ⟨hq, hq_eq⟩
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · exact False.elim (huniq hp hq hlt hp_eq.symm hq_eq)
  · rfl
  · exact False.elim (huniq hq hp hgt hq_eq hp_eq.symm)

end FirstDiffBinary

end Pi

/-! ### 3. Non-Vacuity Witnesses on `Fin 2` -/

namespace TauCeti.UniformHypergraph

section Witnesses

/-- The single-edge `2`-uniform hypergraph `K₂` (`edges = {{0, 1}}`) on `Fin 2`. -/
def singleEdgeFin2 : UniformHypergraph 2 (Fin 2) where
  edges := {{0, 1}}
  edge_card e he := by rw [mem_singleton.mp he]; decide

/-- The hyperedge finset of `singleEdgeFin2` is `{{0, 1}}`. -/
@[simp] lemma edges_singleEdgeFin2 : singleEdgeFin2.edges = {{0, 1}} := by rfl

/-- Exact clique number `singleEdgeFin2.cliqueNum = 2`. -/
theorem cliqueNum_singleEdgeFin2 : singleEdgeFin2.cliqueNum = 2 := by
  have hcomp : singleEdgeFin2 = complete 2 (Fin 2) := by
    ext e; rw [edges_singleEdgeFin2, mem_edges_complete]; revert e; decide
  rw [hcomp, cliqueNum_complete, Fintype.card_fin]

/-- Exact weak independence number `singleEdgeFin2.indepNum = 1`. -/
theorem indepNum_singleEdgeFin2 : singleEdgeFin2.indepNum = 1 := by
  have hcomp : singleEdgeFin2 = complete 2 (Fin 2) := by
    ext e; rw [edges_singleEdgeFin2, mem_edges_complete]; revert e; decide
  rw [hcomp, indepNum_complete (by decide), Fintype.card_fin]; decide

private def b00 : Lex (Fin 2 → Fin 2) := toLex (fun _ ↦ 0)

private def b01 : Lex (Fin 2 → Fin 2) := toLex (fun i ↦ if i = 0 then 0 else 1)

private def b10 : Lex (Fin 2 → Fin 2) := toLex (fun i ↦ if i = 0 then 1 else 0)

private lemma lt_b00_b01 : b00 < b01 :=
  ⟨1, fun j hj ↦ by fin_cases j <;> [simp [b00, b01]; exact absurd hj (lt_irrefl 1)], by decide⟩

private lemma lt_b01_b10 : b01 < b10 := ⟨0, fun _ hj ↦ absurd hj (Fin.not_lt_zero _), by decide⟩

/-- Concrete non-vacuity witness for `cliqueNum`, `indepNum`, and `Pi.firstDiff` on `Fin 2`. -/
theorem exists_nontrivial_cliqueIndep_witnesses :
    singleEdgeFin2.cliqueNum = 2 ∧ singleEdgeFin2.indepNum = 1 ∧
      (empty 2 (Fin 2)).cliqueNum = 1 ∧ (empty 2 (Fin 2)).indepNum = 2 ∧
      ∃ (α β γ : Lex (Fin 2 → Fin 2)) (hab : α < β) (hbc : β < γ),
        Pi.firstDiff hab.ne ≠ Pi.firstDiff hbc.ne := by
  refine ⟨cliqueNum_singleEdgeFin2, indepNum_singleEdgeFin2, ?_, ?_,
    b00, b01, b10, lt_b00_b01, lt_b01_b10, Pi.firstDiff_ne_of_lt_of_lt lt_b00_b01 lt_b01_b10⟩
  · rw [cliqueNum_empty (by decide), Fintype.card_fin]; decide
  · rw [indepNum_empty, Fintype.card_fin]

end Witnesses

end TauCeti.UniformHypergraph
