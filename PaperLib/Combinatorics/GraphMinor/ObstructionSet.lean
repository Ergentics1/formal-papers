module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.WellQuasiOrder
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import PaperLib.Order.WellQuasiOrder.ForbiddenBasis

import PaperLib.Order.WellQuasiOrder.Basic

/-!
# Quotient Poset of Finite Graphs, Canonical Obstruction Sets, and Descending Chains

This module develops the order-theoretic obstruction API for finite simple graphs under
`SimpleGraph.IsMinor`, bridging `PaperLib.Combinatorics.GraphMinor.WellQuasiOrder` with
`PaperLib.Order.WellQuasiOrder.ForbiddenBasis`:

1. **Minor size monotonicity and strict antisymmetry (under standard Lean axioms)**: edge-set
   injections,
   `edgeFinset` and `Nat.card` monotonicity, isomorphism invariance of `edgeSet.ncard`, and
   exact characterization of `|V| + |E|` equality by isomorphism.
2. **Quotient poset `FinGraphIso` and skeletal representatives (under standard Lean axioms)**:
   `liftFinGraph`,
   `finGraphIsoSetoid`, `FinGraphIso` (`PartialOrder`, `WellFoundedLT`, `Nontrivial`),
   `skeletalFinGraphs`, and `skeletalRepr`.
3. **Minor-closed predicates and canonical obstruction sets (under standard Lean axioms)**:
   `IsMinorClosedPred`
   (complementing `IsMinorClosed`), `IsMinorMinimalObstruction`, `minorObstructionSet`,
   `finGraphIsoClass`, bridges to `Order.minimalObstructions` / `Order.IsForbiddenBasis`,
   antichain uniqueness, and evaluations on `F₀`-minor-free graphs, edgeless graphs, and forests.
4. **standard Lean axioms WQO equivalences, minimal-head bad sequences, and base cases**:
   equivalences of
   `WellQuasiOrdered finMinorRel` with `WellQuasiOrderedLE FinGraphIso` and universe-polymorphic
   sequences, Nash-Williams minimal-head bad sequences, and unconditional base cases.
5. **Standard-Lean-axioms WQO equivalences for obstruction finiteness and descending chains**:
   full equivalences of `WellQuasiOrdered finMinorRel` with finiteness of
   `Order.minimalObstructions` and `minorObstructionSet`, finite `Finset` forbidden-minor bases
   (including conditional characterizations for `HasTreewidthLe` and `HasPathwidthLe`), and
   descending chain stabilization (DCC) for lower sets in `FinGraphIso`, `IsMinorClosed` classes,
   and `IsMinorClosedPred` predicates. (Unconditional `@[megatheorem_corollary]` instantiations
   via the Robertson–Seymour megatheorem live downstream in
   `PaperLib.Combinatorics.GraphMinor.RobertsonSeymour` and
   `PaperLib.Combinatorics.GraphMinor.TanglesGridMinor`.)

## Main declarations

* `SimpleGraph.IsMinorModel.exists_edgeSet_injective`, `SimpleGraph.IsMinor.card_edgeFinset_le`,
  `SimpleGraph.Iso.ncard_edgeSet_eq`, `SimpleGraph.IsMinor.natCard_le`,
  `SimpleGraph.IsMinor.natCard_add_ncard_edgeSet_le`,
  `SimpleGraph.IsMinor.natCard_add_ncard_edgeSet_eq_iff_nonempty_iso`,
  `SimpleGraph.IsMinor.natCard_add_ncard_edgeSet_lt_of_not_iso`
* `SimpleGraph.liftFinGraph`, `SimpleGraph.liftFinGraphIso`, `SimpleGraph.finGraphIsoSetoid`,
  `SimpleGraph.FinGraphIso`, `SimpleGraph.FinGraphIso.mk`, `SimpleGraph.toFinGraphIso`,
  `SimpleGraph.instPartialOrderFinGraphIso`, `SimpleGraph.instWellFoundedLTFinGraphIso`,
  `SimpleGraph.skeletalFinGraphs`, `SimpleGraph.skeletalRepr`
* `SimpleGraph.IsMinorClosedPred`, `SimpleGraph.isMinorClosedPred_iff_iso_and_isMinor`,
  `SimpleGraph.IsMinorMinimalObstruction`, `SimpleGraph.minorObstructionSet`,
  `SimpleGraph.finGraphIsoClass`, `SimpleGraph.eq_minimalObstructions_finGraphIso_of_isAntichain`,
  `SimpleGraph.pairwise_not_isMinor_minorObstructionSet`,
  `SimpleGraph.mem_iff_forall_minorObstructionSet_not_isMinor`,
  `SimpleGraph.exists_mem_minorObstructionSet_isMinor_of_not`,
  `SimpleGraph.minorObstructionSet_isMinorFree`, `SimpleGraph.minorObstructionSet_eq_bot`,
  `SimpleGraph.minorObstructionSet_isAcyclic`
* `SimpleGraph.wellQuasiOrdered_finMinorRel_iff_wellQuasiOrderedLE_finGraphIso`,
  `SimpleGraph.wellQuasiOrdered_finMinorRel_iff_forall_seq`,
  `SimpleGraph.exists_minimal_head_bad_seq_of_not_wellQuasiOrdered_finMinorRel`,
  `SimpleGraph.exists_lt_isMinor_of_forall_eq_bot`,
  `SimpleGraph.exists_lt_isMinor_of_forall_eq_top`, `SimpleGraph.exists_lt_isMinor_of_natCard_le`
* `SimpleGraph.wellQuasiOrdered_finMinorRel_iff_forall_finite_minimalObstructions`,
  `SimpleGraph.wellQuasiOrdered_finMinorRel_iff_forall_finite_minorObstructionSet`,
  `SimpleGraph.minorObstructionSet_finite_and_mem_iff_of_wqo`,
  `SimpleGraph.exists_finset_minorObstructionSet_of_wqo`,
  `SimpleGraph.wellQuasiOrdered_finMinorRel_iff_forall_exists_finset_minorObstructionSet`,
  `SimpleGraph.exists_finset_minorObstructionSet_hasTreewidthLe_of_wqo`,
  `SimpleGraph.exists_finset_minorObstructionSet_hasPathwidthLe_of_wqo`,
  `SimpleGraph.wellQuasiOrdered_finMinorRel_iff_forall_antitone_isLowerSet_finGraphIso`,
  `SimpleGraph.wellQuasiOrdered_finMinorRel_iff_forall_antitone_isMinorClosed`,
  `SimpleGraph.wellQuasiOrdered_finMinorRel_iff_forall_antitone_isMinorClosedPred`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Section 1: Minor size monotonicity and strict antisymmetry (under standard Lean axioms) -/

section MinorSizeMonotonicity

variable {W V : Type*}

private lemma isMinorModel_eq_of_mem {H : SimpleGraph W} {G : SimpleGraph V}
    {φ : W → Set V} (hφ : IsMinorModel H G φ) {w₁ w₂ : W} {v : V}
    (h₁ : v ∈ φ w₁) (h₂ : v ∈ φ w₂) : w₁ = w₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (hφ.disjoint hne) h₁ h₂

/-- Every minor model of `H` in `G` induces an injection from `H.edgeSet` into `G.edgeSet` by
selecting one witness edge between the disjoint branch sets of each edge's endpoints. -/
theorem IsMinorModel.exists_edgeSet_injective {H : SimpleGraph W} {G : SimpleGraph V}
    {φ : W → Set V} (hφ : IsMinorModel H G φ) :
    ∃ ψ : H.edgeSet → G.edgeSet, Function.Injective ψ := by
  have hex : ∀ e : H.edgeSet, ∃ e' : G.edgeSet, ∃ w₁ w₂ : W, ∃ v₁ ∈ φ w₁, ∃ v₂ ∈ φ w₂,
      e.1 = s(w₁, w₂) ∧ e'.1 = s(v₁, v₂) := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with
    | h w₁ w₂ =>
      obtain ⟨v₁, hv₁, v₂, hv₂, hadj⟩ := hφ.exists_adj (H.mem_edgeSet.mp he)
      exact ⟨⟨s(v₁, v₂), G.mem_edgeSet.mpr hadj⟩, w₁, w₂, v₁, hv₁, v₂, hv₂, rfl, rfl⟩
  refine ⟨fun e ↦ (hex e).choose, fun e₁ e₂ hψ ↦ Subtype.ext ?_⟩
  obtain ⟨w₁, w₂, v₁, hv₁, v₂, hv₂, he₁, hψ₁⟩ := (hex e₁).choose_spec
  obtain ⟨u₁, u₂, x₁, hx₁, x₂, hx₂, he₂, hψ₂⟩ := (hex e₂).choose_spec
  have hsym : s(v₁, v₂) = s(x₁, x₂) := hψ₁.symm.trans ((congrArg Subtype.val hψ).trans hψ₂)
  rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [he₁, he₂, isMinorModel_eq_of_mem hφ hv₁ hx₁, isMinorModel_eq_of_mem hφ hv₂ hx₂]
  · rw [he₁, he₂, isMinorModel_eq_of_mem hφ hv₁ hx₂, isMinorModel_eq_of_mem hφ hv₂ hx₁,
      Sym2.eq_swap]

/-- `Finset`-cardinality form of edge monotonicity for minors: if `IsMinor H G` and both edge sets
are `Fintype`, then `H.edgeFinset.card ≤ G.edgeFinset.card`. -/
theorem IsMinor.card_edgeFinset_le {H : SimpleGraph W} {G : SimpleGraph V}
    [Fintype H.edgeSet] [Fintype G.edgeSet] (h : IsMinor H G) :
    H.edgeFinset.card ≤ G.edgeFinset.card := by
  obtain ⟨_, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := hφ.exists_edgeSet_injective
  simpa only [edgeFinset, Set.toFinset_card] using Fintype.card_le_of_injective ψ hψ

/-- Graph isomorphisms preserve the edge count `SimpleGraph.edgeSet` via `Set.ncard`. -/
theorem Iso.ncard_edgeSet_eq {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) :
    H.edgeSet.ncard = G.edgeSet.ncard := by
  have himg : Sym2.map e '' H.edgeSet = G.edgeSet := by
    ext x
    induction x using Sym2.ind with
    | h v₁ v₂ =>
      simp only [Set.mem_image, mem_edgeSet]
      refine ⟨?_, fun hadj ↦ ⟨s(e.symm v₁, e.symm v₂), e.map_rel_iff.mp (by simpa using hadj),
        by simp⟩⟩
      rintro ⟨y, hy, hmap⟩
      induction y using Sym2.ind with
      | h w₁ w₂ =>
        rw [mem_edgeSet] at hy
        rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e.map_rel_iff.mpr hy
        · exact (e.map_rel_iff.mpr hy).symm
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

/-- Vertex-cardinality monotonicity for minors of finite simple graphs (`Nat.card`). -/
theorem IsMinor.natCard_le [Finite W] [Finite V] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsMinor H G) : Nat.card W ≤ Nat.card V := by
  cases nonempty_fintype W; cases nonempty_fintype V
  simpa only [Nat.card_eq_fintype_card] using h.card_le

/-- Combined vertex-and-edge monotonicity for minors of finite simple graphs. -/
theorem IsMinor.natCard_add_ncard_edgeSet_le [Finite W] [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : IsMinor H G) :
    Nat.card W + H.edgeSet.ncard ≤ Nat.card V + G.edgeSet.ncard :=
  Nat.add_le_add h.natCard_le h.ncard_edgeSet_le

private lemma nonempty_iso_of_isMinorModel_of_natCard_eq_of_ncard_edgeSet_eq
    [Finite W] [Finite V] {H : SimpleGraph W} {G : SimpleGraph V} {φ : W → Set V}
    (hφ : IsMinorModel H G φ) (hV : Nat.card W = Nat.card V)
    (hE : H.edgeSet.ncard = G.edgeSet.ncard) : Nonempty (H ≃g G) := by
  cases nonempty_fintype W; cases nonempty_fintype V
  let f : W → V := fun w ↦ (hφ.nonempty w).some
  have hf_mem : ∀ w, f w ∈ φ w := fun w ↦ (hφ.nonempty w).some_mem
  have hf_inj : Function.Injective f :=
    fun w₁ w₂ heq ↦ isMinorModel_eq_of_mem hφ (hf_mem w₁) (heq ▸ hf_mem w₂)
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by simpa only [Nat.card_eq_fintype_card] using hV⟩
  have hsing : ∀ w v, v ∈ φ w → v = f w := fun w v hv ↦ by
    obtain ⟨w', rfl⟩ := hf_bij.2 v
    exact congrArg f (isMinorModel_eq_of_mem hφ (hf_mem w') hv)
  have hf_adj : ∀ {w₁ w₂}, H.Adj w₁ w₂ → G.Adj (f w₁) (f w₂) := fun hadj ↦ by
    obtain ⟨v₁, hv₁, v₂, hv₂, hadjG⟩ := hφ.exists_adj hadj
    rwa [hsing _ v₁ hv₁, hsing _ v₂ hv₂] at hadjG
  have hsub : Sym2.map f '' H.edgeSet ⊆ G.edgeSet := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | h w₁ w₂ => exact G.mem_edgeSet.mpr (hf_adj (H.mem_edgeSet.mp he))
  have heq_edge : Sym2.map f '' H.edgeSet = G.edgeSet := Set.eq_of_subset_of_ncard_le hsub
    (by rw [Set.ncard_image_of_injective _ (Sym2.map.injective hf_inj), hE]) (Set.toFinite _)
  refine ⟨⟨Equiv.ofBijective f hf_bij, fun {w₁ w₂} ↦ ⟨fun hadj ↦ ?_, hf_adj⟩⟩⟩
  obtain ⟨e, he, hmap⟩ : Sym2.map f s(w₁, w₂) ∈ Sym2.map f '' H.edgeSet :=
    heq_edge.symm ▸ G.mem_edgeSet.mpr hadj
  exact H.mem_edgeSet.mp ((Sym2.map.injective hf_inj hmap) ▸ he)

/-- For finite simple graphs `H` and `G` with `IsMinor H G`, combined size equality
`Nat.card W + H.edgeSet.ncard = Nat.card V + G.edgeSet.ncard` holds iff `Nonempty (H ≃g G)`. -/
theorem IsMinor.natCard_add_ncard_edgeSet_eq_iff_nonempty_iso [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsMinor H G) :
    Nat.card W + H.edgeSet.ncard = Nat.card V + G.edgeSet.ncard ↔ Nonempty (H ≃g G) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ by rw [Nat.card_congr e.toEquiv, e.ncard_edgeSet_eq]⟩
  have hV := h.natCard_le; have hE := h.ncard_edgeSet_le; obtain ⟨_, hφ⟩ := h
  exact nonempty_iso_of_isMinorModel_of_natCard_eq_of_ncard_edgeSet_eq hφ (by omega) (by omega)

/-- Strict size monotonicity for proper minors of finite simple graphs: if `IsMinor H G` and
`¬ Nonempty (H ≃g G)`, then `Nat.card W + H.edgeSet.ncard < Nat.card V + G.edgeSet.ncard`. -/
theorem IsMinor.natCard_add_ncard_edgeSet_lt_of_not_iso [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsMinor H G) (hniso : ¬ Nonempty (H ≃g G)) :
    Nat.card W + H.edgeSet.ncard < Nat.card V + G.edgeSet.ncard :=
  lt_of_le_of_ne h.natCard_add_ncard_edgeSet_le
    fun heq ↦ hniso (h.natCard_add_ncard_edgeSet_eq_iff_nonempty_iso.mp heq)

end MinorSizeMonotonicity

/-! ### Section 2: Quotient poset `FinGraphIso` and skeletal representatives (in Lean with standard
axioms) -/

section QuotientPosetAndSkeletal

universe u

/-- Canonical universe lift of a finite simple graph on `Fin n` to `ULift.{u} (Fin n)`. -/
def liftFinGraph {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (ULift.{u} (Fin n)) :=
  G.comap Equiv.ulift

/-- Definitional expansion of `SimpleGraph.liftFinGraph`. -/
lemma liftFinGraph_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    liftFinGraph.{u} G = G.comap Equiv.ulift := rfl

/-- Adjacency characterization for `SimpleGraph.liftFinGraph`. -/
@[simp, grind =] lemma liftFinGraph_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (x y : ULift.{u} (Fin n)) : (liftFinGraph.{u} G).Adj x y ↔ G.Adj x.down y.down := Iff.rfl

/-- Canonical graph isomorphism between `SimpleGraph.liftFinGraph G` and `G`. -/
def liftFinGraphIso {n : ℕ} (G : SimpleGraph (Fin n)) : liftFinGraph.{u} G ≃g G :=
  Iso.comap Equiv.ulift G

/-- Definitional expansion of `SimpleGraph.liftFinGraphIso`. -/
lemma liftFinGraphIso_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    liftFinGraphIso.{u} G = Iso.comap Equiv.ulift G := rfl

/-- Forward evaluation of `SimpleGraph.liftFinGraphIso`. -/
@[simp, grind =] lemma liftFinGraphIso_apply {n : ℕ} (G : SimpleGraph (Fin n))
    (x : ULift.{u} (Fin n)) : liftFinGraphIso.{u} G x = x.down := rfl

/-- Inverse evaluation of `SimpleGraph.liftFinGraphIso`. -/
@[simp, grind =] lemma liftFinGraphIso_symm_apply {n : ℕ} (G : SimpleGraph (Fin n))
    (i : Fin n) : (liftFinGraphIso.{u} G).symm i = ULift.up i := rfl

/-- Graph isomorphism setoid on `Σ n : ℕ, SimpleGraph (Fin n)`. -/
@[instance_reducible]
def finGraphIsoSetoid : Setoid (Σ n : ℕ, SimpleGraph (Fin n)) where
  r x y := Nonempty (x.2 ≃g y.2)
  iseqv :=
    { refl := fun _ ↦ ⟨Iso.refl⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Relation characterization for `SimpleGraph.finGraphIsoSetoid`. -/
@[simp, grind =] lemma finGraphIsoSetoid_rel_iff {x y : Σ n : ℕ, SimpleGraph (Fin n)} :
    finGraphIsoSetoid.r x y ↔ Nonempty (x.2 ≃g y.2) := Iff.rfl

/-- The type of isomorphism classes of finite simple graphs, formed as the quotient of
`Σ n : ℕ, SimpleGraph (Fin n)` by graph isomorphism. -/
def FinGraphIso : Type := Quotient finGraphIsoSetoid

/-- Canonical projection from `Σ n : ℕ, SimpleGraph (Fin n)` to `SimpleGraph.FinGraphIso`. -/
def FinGraphIso.mk (x : Σ n : ℕ, SimpleGraph (Fin n)) : FinGraphIso :=
  Quotient.mk finGraphIsoSetoid x

/-- Definitional expansion of `SimpleGraph.FinGraphIso.mk`. -/
lemma FinGraphIso.mk_def (x : Σ n : ℕ, SimpleGraph (Fin n)) :
    FinGraphIso.mk x = Quotient.mk finGraphIsoSetoid x := rfl

/-- Equality characterization for `SimpleGraph.FinGraphIso.mk`: two representatives yield the same
isomorphism class if and only if they are isomorphic. -/
@[simp, grind =] lemma mk_eq_mk_finGraphIso_iff {x y : Σ n : ℕ, SimpleGraph (Fin n)} :
    FinGraphIso.mk x = FinGraphIso.mk y ↔ Nonempty (x.2 ≃g y.2) :=
  ⟨Quotient.exact, fun h ↦ Quotient.sound h⟩

/-- Canonical isomorphism class in `SimpleGraph.FinGraphIso` associated to any finite simple
graph `G`. -/
noncomputable def toFinGraphIso {V : Type*} [Finite V] (G : SimpleGraph V) : FinGraphIso :=
  FinGraphIso.mk ⟨Nat.card V, G.comap (Finite.equivFin V).symm⟩

/-- Definitional expansion of `SimpleGraph.toFinGraphIso`. -/
lemma toFinGraphIso_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    toFinGraphIso G = FinGraphIso.mk ⟨Nat.card V, G.comap (Finite.equivFin V).symm⟩ := rfl

/-- Every chosen canonical representative `(toFinGraphIso G).out.2` is isomorphic to `G`. -/
lemma nonempty_iso_out_toFinGraphIso {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nonempty ((toFinGraphIso G).out.2 ≃g G) := by
  obtain ⟨e₀⟩ : Nonempty ((toFinGraphIso G).out.2 ≃g G.comap (Finite.equivFin V).symm) :=
    Quotient.exact (Quotient.out_eq (toFinGraphIso G))
  exact ⟨e₀.trans (Iso.comap (Finite.equivFin V).symm G)⟩

/-- Two finite simple graphs have equal classes in `SimpleGraph.FinGraphIso` iff they are
isomorphic. -/
@[simp, grind =] theorem toFinGraphIso_eq_iff {W V : Type*} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} :
    toFinGraphIso H = toFinGraphIso G ↔ Nonempty (H ≃g G) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ Quotient.sound ?_⟩
  · obtain ⟨eH⟩ := nonempty_iso_out_toFinGraphIso H
    obtain ⟨eG⟩ := nonempty_iso_out_toFinGraphIso G
    rw [heq] at eH
    exact ⟨eH.symm.trans eG⟩
  · exact ⟨(Iso.comap (Finite.equivFin W).symm H).trans
      (e.trans (Iso.comap (Finite.equivFin V).symm G).symm)⟩

/-- Partial order on isomorphism classes of finite simple graphs induced by `SimpleGraph.IsMinor`;
antisymmetry holds unconditionally by `SimpleGraph.IsMinor.nonempty_iso_of_isMinor`. -/
instance instPartialOrderFinGraphIso : PartialOrder FinGraphIso where
  le := Quotient.lift₂ (fun x y : Σ n : ℕ, SimpleGraph (Fin n) ↦ IsMinor x.2 y.2)
    fun _ _ _ _ ⟨ex⟩ ⟨ey⟩ ↦ propext (ex.isMinor_congr_left.trans ey.isMinor_congr_right)
  le_refl := Quotient.ind fun x ↦ IsMinor.refl x.2
  le_trans a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    exact IsMinor.trans
  le_antisymm := Quotient.ind₂ fun _ _ hxy hyx ↦
    Quotient.sound (IsMinor.nonempty_iso_of_isMinor hxy hyx)

/-- Order characterization on `SimpleGraph.FinGraphIso.mk`: `mk x ≤ mk y` iff `IsMinor x.2 y.2`. -/
@[simp, grind =] lemma mk_le_mk_finGraphIso_iff {x y : Σ n : ℕ, SimpleGraph (Fin n)} :
    FinGraphIso.mk x ≤ FinGraphIso.mk y ↔ IsMinor x.2 y.2 := Iff.rfl

/-- Strict order characterization on `SimpleGraph.FinGraphIso.mk`: `mk x < mk y` iff `x.2` is a
non-isomorphic minor of `y.2`. -/
lemma mk_lt_mk_finGraphIso_iff {x y : Σ n : ℕ, SimpleGraph (Fin n)} :
    FinGraphIso.mk x < FinGraphIso.mk y ↔ IsMinor x.2 y.2 ∧ ¬ Nonempty (x.2 ≃g y.2) := by
  rw [lt_iff_le_not_ge, mk_le_mk_finGraphIso_iff, mk_le_mk_finGraphIso_iff]
  exact and_congr_right fun hxy ↦ not_congr
    ⟨fun hyx ↦ hxy.nonempty_iso_of_isMinor hyx, fun ⟨e⟩ ↦ e.symm.toCopy.isMinor⟩

/-- Order characterization for `SimpleGraph.toFinGraphIso`: `toFinGraphIso H ≤ toFinGraphIso G`
iff `IsMinor H G`. -/
@[simp, grind =] lemma toFinGraphIso_le_iff {W V : Type*} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} :
    toFinGraphIso H ≤ toFinGraphIso G ↔ IsMinor H G :=
  (Iso.comap (Finite.equivFin W).symm H).isMinor_congr_left.trans
    (Iso.comap (Finite.equivFin V).symm G).isMinor_congr_right

/-- Strict order characterization for `SimpleGraph.toFinGraphIso`:
`toFinGraphIso H < toFinGraphIso G` iff `H` is a non-isomorphic minor of `G`. -/
lemma toFinGraphIso_lt_iff {W V : Type*} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} :
    toFinGraphIso H < toFinGraphIso G ↔ IsMinor H G ∧ ¬ Nonempty (H ≃g G) := by
  rw [lt_iff_le_not_ge, toFinGraphIso_le_iff, toFinGraphIso_le_iff]
  exact and_congr_right fun hHG ↦ not_congr
    ⟨fun hGH ↦ hHG.nonempty_iso_of_isMinor hGH, fun ⟨e⟩ ↦ e.symm.toCopy.isMinor⟩

/-- Applying `SimpleGraph.toFinGraphIso` to `SimpleGraph.liftFinGraph G` recovers
`FinGraphIso.mk ⟨n, G⟩`. -/
lemma toFinGraphIso_liftFinGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    toFinGraphIso (liftFinGraph.{u} G) = FinGraphIso.mk ⟨n, G⟩ :=
  Quotient.sound ⟨(Iso.comap (Finite.equivFin (ULift.{u} (Fin n))).symm (liftFinGraph.{u} G)).trans
    (liftFinGraphIso.{u} G)⟩

/-- Applying `SimpleGraph.toFinGraphIso` to the universe lift of `c.out.2` recovers `c`. -/
@[simp, grind =] lemma toFinGraphIso_liftFinGraph_out (c : FinGraphIso) :
    toFinGraphIso (liftFinGraph.{u} c.out.2) = c :=
  (toFinGraphIso_liftFinGraph.{u} c.out.2).trans (Quotient.out_eq c)

/-- Strict minor inequality on `SimpleGraph.FinGraphIso` is unconditionally well-founded via the
natural-number measure `|V(G)| + |E(G)|`. -/
instance instWellFoundedLTFinGraphIso : WellFoundedLT FinGraphIso :=
  Subrelation.wf (q := (· < ·))
    (r := InvImage (· < ·) fun c : FinGraphIso ↦ c.out.1 + c.out.2.edgeSet.ncard)
    (fun {c₁ c₂} hlt ↦ by
      have h₁ : FinGraphIso.mk c₁.out = c₁ := Quotient.out_eq c₁
      have h₂ : FinGraphIso.mk c₂.out = c₂ := Quotient.out_eq c₂
      rw [← h₁, ← h₂, mk_lt_mk_finGraphIso_iff] at hlt
      have hcard := hlt.1.natCard_add_ncard_edgeSet_lt_of_not_iso hlt.2
      rwa [Nat.card_fin, Nat.card_fin] at hcard)
    (InvImage.wf _ wellFounded_lt)

/-- `SimpleGraph.FinGraphIso` is nontrivial, witnessed by `⊥` and `K₂` on `Fin 2`. -/
instance instNontrivialFinGraphIso : Nontrivial FinGraphIso :=
  ⟨⟨FinGraphIso.mk ⟨2, ⊥⟩, FinGraphIso.mk ⟨2, completeGraph (Fin 2)⟩, fun h ↦ by
    obtain ⟨e⟩ := mk_eq_mk_finGraphIso_iff.mp h
    exact (e.symm.map_rel_iff.mpr (by decide : (completeGraph (Fin 2)).Adj 0 1) :
      (⊥ : SimpleGraph (Fin 2)).Adj _ _)⟩⟩

/-- Skeletal set of canonical representatives of all isomorphism classes of finite simple graphs
on `Fin n`, selecting `Quotient.out` per isomorphism class. -/
noncomputable def skeletalFinGraphs : Set (Σ n : ℕ, SimpleGraph (Fin n)) :=
  Set.range (Quotient.out (s := finGraphIsoSetoid))

/-- Definitional expansion of `SimpleGraph.skeletalFinGraphs`. -/
lemma skeletalFinGraphs_def :
    skeletalFinGraphs = Set.range (Quotient.out (s := finGraphIsoSetoid)) := rfl

/-- Membership characterization for `SimpleGraph.skeletalFinGraphs`. -/
@[simp, grind =] lemma mem_skeletalFinGraphs_iff {F : Σ n : ℕ, SimpleGraph (Fin n)} :
    F ∈ skeletalFinGraphs ↔ ∃ c : FinGraphIso, c.out = F := Iff.rfl

/-- Canonical representative in `SimpleGraph.skeletalFinGraphs` isomorphic to a finite simple
graph `G`. -/
noncomputable def skeletalRepr {V : Type*} [Finite V] (G : SimpleGraph V) :
    Σ n : ℕ, SimpleGraph (Fin n) := (toFinGraphIso G).out

/-- Definitional expansion of `SimpleGraph.skeletalRepr`. -/
lemma skeletalRepr_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    skeletalRepr G = (toFinGraphIso G).out := rfl

/-- Every `skeletalRepr G` belongs to `SimpleGraph.skeletalFinGraphs`. -/
lemma skeletalRepr_mem_skeletalFinGraphs {V : Type*} [Finite V] (G : SimpleGraph V) :
    skeletalRepr G ∈ skeletalFinGraphs := ⟨toFinGraphIso G, rfl⟩

/-- Projecting `skeletalRepr G` to `FinGraphIso` recovers `toFinGraphIso G`. -/
@[simp, grind =] lemma mk_skeletalRepr {V : Type*} [Finite V] (G : SimpleGraph V) :
    FinGraphIso.mk (skeletalRepr G) = toFinGraphIso G := Quotient.out_eq (toFinGraphIso G)

/-- The canonical skeletal representative `(skeletalRepr G).2` is isomorphic to `G`. -/
lemma nonempty_iso_skeletalRepr {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nonempty ((skeletalRepr G).2 ≃g G) := nonempty_iso_out_toFinGraphIso G

/-- The vertex count `(skeletalRepr G).1` equals `Nat.card V`. -/
@[simp, grind =] lemma fst_skeletalRepr {V : Type*} [Finite V] (G : SimpleGraph V) :
    (skeletalRepr G).1 = Nat.card V := by
  obtain ⟨e⟩ := nonempty_iso_skeletalRepr G
  simpa only [Nat.card_fin] using Nat.card_congr e.toEquiv

/-- Two finite simple graphs have equal skeletal representatives iff they are isomorphic. -/
@[simp, grind =] lemma skeletalRepr_eq_iff {W V : Type*} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} :
    skeletalRepr H = skeletalRepr G ↔ Nonempty (H ≃g G) :=
  ⟨fun h ↦ toFinGraphIso_eq_iff.mp (by rw [← mk_skeletalRepr H, ← mk_skeletalRepr G, h]),
    fun h ↦ congrArg Quotient.out (toFinGraphIso_eq_iff.mpr h)⟩

/-- Any two isomorphic members of `SimpleGraph.skeletalFinGraphs` are equal. -/
lemma eq_of_mem_skeletalFinGraphs_of_iso {F₁ F₂ : Σ n : ℕ, SimpleGraph (Fin n)}
    (h₁ : F₁ ∈ skeletalFinGraphs) (h₂ : F₂ ∈ skeletalFinGraphs) (hiso : Nonempty (F₁.2 ≃g F₂.2)) :
    F₁ = F₂ := by
  obtain ⟨c₁, rfl⟩ := h₁; obtain ⟨c₂, rfl⟩ := h₂
  have hc : c₁ = c₂ := by rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]; exact Quotient.sound hiso
  rw [hc]

/-- Every finite simple graph `G` is isomorphic to a unique representative in
`SimpleGraph.skeletalFinGraphs`. -/
theorem existsUnique_mem_skeletalFinGraphs_iso {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃! F : Σ n : ℕ, SimpleGraph (Fin n), F ∈ skeletalFinGraphs ∧ Nonempty (F.2 ≃g G) := by
  refine ⟨skeletalRepr G, ⟨skeletalRepr_mem_skeletalFinGraphs G, nonempty_iso_skeletalRepr G⟩,
    fun F ⟨hF, ⟨eF⟩⟩ ↦ ?_⟩
  obtain ⟨eG⟩ := nonempty_iso_skeletalRepr G
  exact eq_of_mem_skeletalFinGraphs_of_iso hF (skeletalRepr_mem_skeletalFinGraphs G)
    ⟨eF.trans eG.symm⟩

end QuotientPosetAndSkeletal

/-! ### Section 3: Minor-closed predicates and canonical obstruction sets (in Lean with standard
axioms) -/

section MinorClosedPredAndObstructions

universe u

/-- A universe-`u` graph property `P` is *minor-closed* (`SimpleGraph.IsMinorClosedPred P`) if
whenever `G` is a finite simple graph satisfying `P G` and `H` is a finite minor of `G`, one has
`P H`. This complements `SimpleGraph.IsMinorClosed` on `Set (Σ n : ℕ, SimpleGraph (Fin n))`. -/
def IsMinorClosedPred (P : ∀ {X : Type u}, SimpleGraph X → Prop) : Prop :=
  ∀ ⦃Y X : Type u⦄ [Finite Y] [Finite X] {H : SimpleGraph Y} {G : SimpleGraph X},
    P G → IsMinor H G → P H

/-- Definitional expansion of `SimpleGraph.IsMinorClosedPred`. -/
lemma isMinorClosedPred_def (P : ∀ {X : Type u}, SimpleGraph X → Prop) :
    IsMinorClosedPred P =
      ∀ ⦃Y X : Type u⦄ [Finite Y] [Finite X] {H : SimpleGraph Y} {G : SimpleGraph X},
        P G → IsMinor H G → P H := rfl

/-- Characterization of `SimpleGraph.IsMinorClosedPred`: `P` is preserved downward under finite
graph minors. -/
@[grind =] lemma isMinorClosedPred_iff {P : ∀ {X : Type u}, SimpleGraph X → Prop} :
    IsMinorClosedPred P ↔
      ∀ ⦃Y X : Type u⦄ [Finite Y] [Finite X] {H : SimpleGraph Y} {G : SimpleGraph X},
        P G → IsMinor H G → P H := Iff.rfl

/-- Every minor-closed graph predicate is invariant under graph isomorphism on finite types. -/
theorem IsMinorClosedPred.iso {P : ∀ {X : Type u}, SimpleGraph X → Prop}
    (hP : IsMinorClosedPred P) {Y X : Type u} [Finite Y] [Finite X]
    {H : SimpleGraph Y} {G : SimpleGraph X} (e : H ≃g G) : P H ↔ P G :=
  ⟨fun hH ↦ hP hH e.symm.toCopy.isMinor, fun hG ↦ hP hG e.toCopy.isMinor⟩

/-- A universe-`u` graph property satisfies `SimpleGraph.IsMinorClosedPred` iff it is both
isomorphism-invariant and downward-closed under `SimpleGraph.IsMinor` on finite simple graphs. -/
theorem isMinorClosedPred_iff_iso_and_isMinor {P : ∀ {X : Type u}, SimpleGraph X → Prop} :
    IsMinorClosedPred P ↔
      (∀ ⦃Y X : Type u⦄ [Finite Y] [Finite X] {H : SimpleGraph Y} {G : SimpleGraph X},
        Nonempty (H ≃g G) → (P H ↔ P G)) ∧
      ∀ ⦃Y X : Type u⦄ [Finite Y] [Finite X] {H : SimpleGraph Y} {G : SimpleGraph X},
        P G → IsMinor H G → P H :=
  ⟨fun hP ↦ ⟨fun _ _ _ _ _ _ ⟨e⟩ ↦ hP.iso e, hP⟩, fun h ↦ h.2⟩

/-- The universal graph predicate is minor-closed. -/
@[simp] theorem isMinorClosedPred_true :
    IsMinorClosedPred (fun {_ : Type u} (_ : SimpleGraph _) ↦ True) := fun _ _ _ _ _ _ _ _ ↦ trivial

/-- The empty graph predicate is minor-closed. -/
@[simp] theorem isMinorClosedPred_false :
    IsMinorClosedPred (fun {_ : Type u} (_ : SimpleGraph _) ↦ False) := fun _ _ _ _ _ _ h _ ↦ h

/-- The conjunction of two minor-closed graph predicates is minor-closed. -/
theorem IsMinorClosedPred.and {P Q : ∀ {X : Type u}, SimpleGraph X → Prop}
    (hP : IsMinorClosedPred P) (hQ : IsMinorClosedPred Q) :
    IsMinorClosedPred (fun {X : Type u} (G : SimpleGraph X) ↦ P G ∧ Q G) :=
  fun _ _ _ _ _ _ hG hHG ↦ ⟨hP hG.1 hHG, hQ hG.2 hHG⟩

/-- The disjunction of two minor-closed graph predicates is minor-closed. -/
theorem IsMinorClosedPred.or {P Q : ∀ {X : Type u}, SimpleGraph X → Prop}
    (hP : IsMinorClosedPred P) (hQ : IsMinorClosedPred Q) :
    IsMinorClosedPred (fun {X : Type u} (G : SimpleGraph X) ↦ P G ∨ Q G) :=
  fun _ _ _ _ _ _ hG hHG ↦ hG.elim (fun h ↦ Or.inl (hP h hHG)) (fun h ↦ Or.inr (hQ h hHG))

/-- An arbitrary indexed intersection of minor-closed graph predicates is minor-closed. -/
theorem isMinorClosedPred_iInter {ι : Sort*} {C : ι → ∀ {X : Type u}, SimpleGraph X → Prop}
    (hC : ∀ i, IsMinorClosedPred (C i)) :
    IsMinorClosedPred (fun {X : Type u} (G : SimpleGraph X) ↦ ∀ i, C i G) :=
  fun _ _ _ _ _ _ hG hHG i ↦ hC i (hG i) hHG

/-- An arbitrary indexed union of minor-closed graph predicates is minor-closed. -/
theorem isMinorClosedPred_iUnion {ι : Sort*} {C : ι → ∀ {X : Type u}, SimpleGraph X → Prop}
    (hC : ∀ i, IsMinorClosedPred (C i)) :
    IsMinorClosedPred (fun {X : Type u} (G : SimpleGraph X) ↦ ∃ i, C i G) :=
  fun _ _ _ _ _ _ ⟨i, hi⟩ hHG ↦ ⟨i, hC i hi hHG⟩

/-- Excluding a fixed graph `F₀` as a minor defines a minor-closed graph predicate. -/
theorem isMinorClosedPred_not_isMinor {W₀ : Type*} (F₀ : SimpleGraph W₀) :
    IsMinorClosedPred (fun {X : Type u} (G : SimpleGraph X) ↦ ¬ IsMinor F₀ G) :=
  fun _ _ _ _ _ _ hG hHG hmin ↦ hG (hmin.trans hHG)

/-- Excluding every graph in a family `F` as a minor defines a minor-closed graph predicate. -/
theorem isMinorClosedPred_forall_not_isMinor {ι : Sort*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) :
    IsMinorClosedPred (fun {X : Type u} (G : SimpleGraph X) ↦ ∀ i, ¬ IsMinor (F i) G) :=
  isMinorClosedPred_iInter fun i ↦ isMinorClosedPred_not_isMinor (F i)

/-- The predicate of being edgeless (`G = ⊥`) is minor-closed. -/
theorem isMinorClosedPred_eq_bot :
    IsMinorClosedPred (fun {X : Type u} (G : SimpleGraph X) ↦ G = ⊥) :=
  fun _ _ _ _ _ _ hG hHG ↦ hHG.eq_bot_of_eq_bot hG

/-- The predicate of being acyclic (`SimpleGraph.IsAcyclic`) is minor-closed. -/
theorem isMinorClosedPred_isAcyclic :
    IsMinorClosedPred (fun {X : Type u} (G : SimpleGraph X) ↦ G.IsAcyclic) :=
  fun _ _ _ _ _ _ hG hHG ↦ isAcyclic_iff_not_isMinor_completeGraph_fin3.mpr fun hmin ↦
    isAcyclic_iff_not_isMinor_completeGraph_fin3.mp hG (hmin.trans hHG)

/-- Having treewidth at most `k` (`SimpleGraph.HasTreewidthLe k`) is minor-closed. -/
theorem isMinorClosedPred_hasTreewidthLe (k : ℕ) :
    IsMinorClosedPred (fun {X : Type u} (G : SimpleGraph X) ↦ G.HasTreewidthLe k) :=
  fun _ _ _ _ _ _ hG hHG ↦ HasTreewidthLe.of_isMinor hHG hG

/-- Having pathwidth at most `k` (`SimpleGraph.HasPathwidthLe k`) is minor-closed. -/
theorem isMinorClosedPred_hasPathwidthLe (k : ℕ) :
    IsMinorClosedPred (fun {X : Type u} (G : SimpleGraph X) ↦ G.HasPathwidthLe k) :=
  fun _ _ _ _ _ _ hG hHG ↦ HasPathwidthLe.of_isMinor hHG hG

/-- Negative separation witness for `SimpleGraph.IsMinorClosedPred`: the isomorphism-invariant
predicate `G ≃g K₂` is not minor-closed because `⊥` on `Fin 2` is a proper minor of `K₂`. -/
theorem not_isMinorClosedPred_iso_completeGraph_fin2 :
    ¬ IsMinorClosedPred
        (fun {X : Type} (G : SimpleGraph X) ↦ Nonempty (G ≃g completeGraph (Fin 2))) := by
  intro hclosed
  obtain ⟨e⟩ := hclosed (H := (⊥ : SimpleGraph (Fin 2))) (G := completeGraph (Fin 2))
    ⟨Iso.refl⟩ (IsMinor.of_le bot_le)
  exact (e.symm.map_rel_iff.mpr (by decide : (completeGraph (Fin 2)).Adj 0 1) :
    (⊥ : SimpleGraph (Fin 2)).Adj _ _)

/-- A simple graph `F` on `W` is a *minor-minimal obstruction* to `P` if `¬ P F` and every finite
proper minor `H` of `F` satisfies `P H`. -/
def IsMinorMinimalObstruction (P : ∀ {X : Type u}, SimpleGraph X → Prop)
    {W : Type u} (F : SimpleGraph W) : Prop :=
  ¬ P F ∧ ∀ ⦃U : Type u⦄ [Finite U] {H : SimpleGraph U},
    IsMinor H F → ¬ Nonempty (H ≃g F) → P H

/-- Definitional expansion of `SimpleGraph.IsMinorMinimalObstruction`. -/
lemma isMinorMinimalObstruction_def (P : ∀ {X : Type u}, SimpleGraph X → Prop)
    {W : Type u} (F : SimpleGraph W) :
    IsMinorMinimalObstruction P F =
      (¬ P F ∧ ∀ ⦃U : Type u⦄ [Finite U] {H : SimpleGraph U},
        IsMinor H F → ¬ Nonempty (H ≃g F) → P H) := rfl

/-- Characterization of `SimpleGraph.IsMinorMinimalObstruction`: `F` fails `P` while every finite
non-isomorphic minor of `F` satisfies `P`. -/
@[simp, grind =] lemma isMinorMinimalObstruction_iff
    {P : ∀ {X : Type u}, SimpleGraph X → Prop} {W : Type u} {F : SimpleGraph W} :
    IsMinorMinimalObstruction P F ↔
      ¬ P F ∧ ∀ ⦃U : Type u⦄ [Finite U] {H : SimpleGraph U},
        IsMinor H F → ¬ Nonempty (H ≃g F) → P H := Iff.rfl

/-- For a minor-closed predicate `P`, `IsMinorMinimalObstruction P` is isomorphism-invariant on
finite vertex types. -/
theorem Iso.isMinorMinimalObstruction_iff {P : ∀ {X : Type u}, SimpleGraph X → Prop}
    (hP : IsMinorClosedPred P) {W₁ W₂ : Type u} [Finite W₁] [Finite W₂] {F₁ : SimpleGraph W₁}
    {F₂ : SimpleGraph W₂} (e : F₁ ≃g F₂) :
    IsMinorMinimalObstruction P F₁ ↔ IsMinorMinimalObstruction P F₂ := by
  refine ⟨fun ⟨hn₁, hmin₁⟩ ↦ ⟨fun h₂ ↦ hn₁ ((hP.iso e).mpr h₂), fun U _ H hHF₂ hniso ↦ ?_⟩,
    fun ⟨hn₂, hmin₂⟩ ↦ ⟨fun h₁ ↦ hn₂ ((hP.iso e).mp h₁), fun U _ H hHF₁ hniso ↦ ?_⟩⟩
  · exact hmin₁ (e.isMinor_congr_right.mpr hHF₂) fun ⟨eH⟩ ↦ hniso ⟨eH.trans e⟩
  · exact hmin₂ (e.isMinor_congr_right.mp hHF₁) fun ⟨eH⟩ ↦ hniso ⟨eH.trans e.symm⟩

/-- If `F₁` and `F₂` are finite minor-minimal obstructions to `P` with `IsMinor F₁ F₂`, then
`Nonempty (F₁ ≃g F₂)`. -/
theorem IsMinorMinimalObstruction.nonempty_iso_of_isMinor
    {P : ∀ {X : Type u}, SimpleGraph X → Prop} {W₁ W₂ : Type u} [Finite W₁]
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂} (h₁ : IsMinorMinimalObstruction P F₁)
    (h₂ : IsMinorMinimalObstruction P F₂) (hmin : IsMinor F₁ F₂) :
    Nonempty (F₁ ≃g F₂) := by
  by_contra hniso
  exact h₁.1 (h₂.2 hmin hniso)

/-- Canonical skeletal minor-minimal obstruction set `SimpleGraph.minorObstructionSet P`,
consisting of all `F ∈ skeletalFinGraphs` whose universe-`u` lift is a minor-minimal obstruction
to `P`. -/
def minorObstructionSet (P : ∀ {X : Type u}, SimpleGraph X → Prop) :
    Set (Σ n : ℕ, SimpleGraph (Fin n)) :=
  {F : Σ n : ℕ, SimpleGraph (Fin n) |
    F ∈ skeletalFinGraphs ∧ IsMinorMinimalObstruction P (liftFinGraph.{u} F.2)}

/-- Definitional expansion of `SimpleGraph.minorObstructionSet`. -/
lemma minorObstructionSet_def (P : ∀ {X : Type u}, SimpleGraph X → Prop) :
    minorObstructionSet P =
      {F : Σ n : ℕ, SimpleGraph (Fin n) |
        F ∈ skeletalFinGraphs ∧ IsMinorMinimalObstruction P (liftFinGraph.{u} F.2)} := rfl

/-- Membership characterization for `SimpleGraph.minorObstructionSet`. -/
@[simp, grind =] lemma mem_minorObstructionSet_iff {P : ∀ {X : Type u}, SimpleGraph X → Prop}
    {F : Σ n : ℕ, SimpleGraph (Fin n)} :
    F ∈ minorObstructionSet P ↔
      F ∈ skeletalFinGraphs ∧ IsMinorMinimalObstruction P (liftFinGraph.{u} F.2) := Iff.rfl

/-- Subset of isomorphism classes in `SimpleGraph.FinGraphIso` satisfying `P`. -/
def finGraphIsoClass (P : ∀ {X : Type u}, SimpleGraph X → Prop) : Set FinGraphIso :=
  {c : FinGraphIso | P (liftFinGraph.{u} c.out.2)}

/-- Definitional expansion of `SimpleGraph.finGraphIsoClass`. -/
lemma finGraphIsoClass_def (P : ∀ {X : Type u}, SimpleGraph X → Prop) :
    finGraphIsoClass P = {c : FinGraphIso | P (liftFinGraph.{u} c.out.2)} := rfl

/-- Membership characterization for `SimpleGraph.finGraphIsoClass`. -/
@[simp, grind =] lemma mem_finGraphIsoClass_iff {P : ∀ {X : Type u}, SimpleGraph X → Prop}
    {c : FinGraphIso} :
    c ∈ finGraphIsoClass P ↔ P (liftFinGraph.{u} c.out.2) := Iff.rfl

/-- For a minor-closed predicate `P`, `toFinGraphIso G ∈ finGraphIsoClass P` iff `P G`. -/
theorem toFinGraphIso_mem_finGraphIsoClass_iff {P : ∀ {X : Type u}, SimpleGraph X → Prop}
    (hP : IsMinorClosedPred P) {V : Type u} [Finite V] {G : SimpleGraph V} :
    toFinGraphIso G ∈ finGraphIsoClass P ↔ P G := by
  obtain ⟨e₀⟩ := nonempty_iso_out_toFinGraphIso G
  exact hP.iso ((liftFinGraphIso.{u} (toFinGraphIso G).out.2).trans e₀)

/-- If `P` is minor-closed, then `finGraphIsoClass P` is a lower set in `FinGraphIso`. -/
theorem isLowerSet_finGraphIsoClass {P : ∀ {X : Type u}, SimpleGraph X → Prop}
    (hP : IsMinorClosedPred P) : IsLowerSet (finGraphIsoClass P) := by
  intro c₂ c₁ hle hc₂
  have h₁ : FinGraphIso.mk c₁.out = c₁ := Quotient.out_eq c₁
  have h₂ : FinGraphIso.mk c₂.out = c₂ := Quotient.out_eq c₂
  rw [← h₁, ← h₂, mk_le_mk_finGraphIso_iff] at hle
  exact hP hc₂ ((liftFinGraphIso.{u} c₁.out.2).isMinor_congr_left.mpr
    ((liftFinGraphIso.{u} c₂.out.2).isMinor_congr_right.mpr hle))

/-- For a minor-closed predicate `P`, `c ∈ Order.minimalObstructions (finGraphIsoClass P)` iff
`liftFinGraph.{u} c.out.2` is a minor-minimal obstruction to `P`. -/
theorem mem_minimalObstructions_finGraphIsoClass_iff {P : ∀ {X : Type u}, SimpleGraph X → Prop}
    (hP : IsMinorClosedPred P) {c : FinGraphIso} :
    c ∈ Order.minimalObstructions (finGraphIsoClass P) ↔
      IsMinorMinimalObstruction P (liftFinGraph.{u} c.out.2) := by
  rw [Order.mem_minimalObstructions, Order.isMinimalObstruction_iff, mem_finGraphIsoClass_iff,
    isMinorMinimalObstruction_iff]
  refine and_congr_right fun _ ↦ ⟨fun hlt U _ H hHF hniso ↦ ?_, fun hmin d hdc ↦ ?_⟩
  · have hle : toFinGraphIso H ≤ c := by
      rw [← toFinGraphIso_liftFinGraph_out.{u} c, toFinGraphIso_le_iff]; exact hHF
    have hne : toFinGraphIso H ≠ c := fun heq ↦ hniso <| by
      rwa [← toFinGraphIso_liftFinGraph_out.{u} c, toFinGraphIso_eq_iff] at heq
    exact (toFinGraphIso_mem_finGraphIsoClass_iff hP).mp (hlt (lt_of_le_of_ne hle hne))
  · have hle : IsMinor (liftFinGraph.{u} d.out.2) (liftFinGraph.{u} c.out.2) := by
      rw [← toFinGraphIso_le_iff, toFinGraphIso_liftFinGraph_out.{u},
        toFinGraphIso_liftFinGraph_out.{u}]; exact hdc.le
    have hniso : ¬ Nonempty (liftFinGraph.{u} d.out.2 ≃g liftFinGraph.{u} c.out.2) := fun hiso ↦
      hdc.ne (by rw [← toFinGraphIso_liftFinGraph_out.{u} d,
        ← toFinGraphIso_liftFinGraph_out.{u} c, toFinGraphIso_eq_iff]; exact hiso)
    exact hmin hle hniso

/-- For any minor-closed predicate `P`, pushing `Order.minimalObstructions (finGraphIsoClass P)`
forward along `Quotient.out` recovers `SimpleGraph.minorObstructionSet P`. -/
theorem image_out_minimalObstructions_eq_minorObstructionSet
    {P : ∀ {X : Type u}, SimpleGraph X → Prop} (hP : IsMinorClosedPred P) :
    (fun c : FinGraphIso ↦ c.out) '' Order.minimalObstructions (finGraphIsoClass P) =
      minorObstructionSet P := by
  ext F
  exact ⟨fun ⟨c, hc, hEq⟩ ↦
      hEq ▸ ⟨⟨c, rfl⟩, (mem_minimalObstructions_finGraphIsoClass_iff hP).mp hc⟩,
    fun ⟨⟨c, hEq⟩, hmin⟩ ↦
      ⟨c, (mem_minimalObstructions_finGraphIsoClass_iff hP).mpr (hEq ▸ hmin), hEq⟩⟩

/-- Unconditional (under standard Lean axioms) forbidden basis on `FinGraphIso`:
`Order.minimalObstructions` is an
`Order.IsForbiddenBasis` for `finGraphIsoClass P`. -/
theorem isForbiddenBasis_minimalObstructions_finGraphIsoClass
    {P : ∀ {X : Type u}, SimpleGraph X → Prop} (hP : IsMinorClosedPred P) :
    Order.IsForbiddenBasis (finGraphIsoClass P)
      (Order.minimalObstructions (finGraphIsoClass P)) :=
  Order.isForbiddenBasis_minimalObstructions (isLowerSet_finGraphIsoClass hP)

/-- Unconditional antichain uniqueness in `SimpleGraph.FinGraphIso` (under standard Lean axioms):
every antichain
forbidden basis `F` for `C : Set FinGraphIso` equals `Order.minimalObstructions C`. -/
theorem eq_minimalObstructions_finGraphIso_of_isAntichain {C F : Set FinGraphIso}
    (hbasis : Order.IsForbiddenBasis C F) (hanti : IsAntichain (· ≤ ·) F) :
    F = Order.minimalObstructions C :=
  hbasis.eq_minimalObstructions_of_isAntichain hanti

/-- Distinct graphs in `SimpleGraph.minorObstructionSet P` are unconditionally pairwise
minor-incomparable. -/
theorem pairwise_not_isMinor_minorObstructionSet (P : ∀ {X : Type u}, SimpleGraph X → Prop) :
    (minorObstructionSet P).Pairwise fun F₁ F₂ ↦ ¬ IsMinor F₁.2 F₂.2 := by
  rintro F₁ ⟨hs₁, hm₁⟩ F₂ ⟨hs₂, hm₂⟩ hne hmin
  obtain ⟨e⟩ := hm₁.nonempty_iso_of_isMinor hm₂ ((liftFinGraphIso.{u} F₁.2).isMinor_congr_left.mpr
    ((liftFinGraphIso.{u} F₂.2).isMinor_congr_right.mpr hmin))
  exact hne (eq_of_mem_skeletalFinGraphs_of_iso hs₁ hs₂
    ⟨(liftFinGraphIso.{u} F₁.2).symm.trans (e.trans (liftFinGraphIso.{u} F₂.2))⟩)

/-- Distinct graphs in `SimpleGraph.minorObstructionSet P` are pairwise non-isomorphic. -/
theorem pairwise_not_iso_minorObstructionSet (P : ∀ {X : Type u}, SimpleGraph X → Prop) :
    (minorObstructionSet P).Pairwise fun F₁ F₂ ↦ ¬ Nonempty (F₁.2 ≃g F₂.2) :=
  fun _ h₁ _ h₂ hne ⟨e⟩ ↦ pairwise_not_isMinor_minorObstructionSet P h₁ h₂ hne e.toCopy.isMinor

/-- Unconditional forbidden-minor characterization: for any minor-closed predicate `P` and finite
simple graph `G`, `P G` holds iff no graph in `minorObstructionSet P` is a minor of `G`. -/
theorem mem_iff_forall_minorObstructionSet_not_isMinor {P : ∀ {X : Type u}, SimpleGraph X → Prop}
    (hP : IsMinorClosedPred P) {V : Type u} [Finite V] {G : SimpleGraph V} :
    P G ↔ ∀ F ∈ minorObstructionSet P, ¬ IsMinor F.2 G := by
  rw [← toFinGraphIso_mem_finGraphIsoClass_iff hP,
    (isForbiddenBasis_minimalObstructions_finGraphIsoClass hP).mem_iff,
    ← image_out_minimalObstructions_eq_minorObstructionSet hP]
  refine ⟨fun h _ ⟨c, hc, hEq⟩ hFG ↦ h c hc ?_, fun h c hc hle ↦ h c.out ⟨c, hc, rfl⟩ ?_⟩
  · subst hEq; rw [← toFinGraphIso_liftFinGraph_out.{u} c, toFinGraphIso_le_iff]
    exact (liftFinGraphIso.{u} c.out.2).isMinor_congr_left.mpr hFG
  · rw [← toFinGraphIso_liftFinGraph_out.{u} c, toFinGraphIso_le_iff] at hle
    exact (liftFinGraphIso.{u} c.out.2).isMinor_congr_left.mp hle

/-- Every finite simple graph violating a minor-closed predicate `P` has a minor in
`minorObstructionSet P`. -/
theorem exists_mem_minorObstructionSet_isMinor_of_not {P : ∀ {X : Type u}, SimpleGraph X → Prop}
    (hP : IsMinorClosedPred P) {V : Type u} [Finite V] {G : SimpleGraph V} (hG : ¬ P G) :
    ∃ F ∈ minorObstructionSet P, IsMinor F.2 G := by
  by_contra hall; push Not at hall
  exact hG ((mem_iff_forall_minorObstructionSet_not_isMinor hP).mpr hall)

private lemma pred_eq_not_isMinor_of_iff {P : ∀ {X : Type u}, SimpleGraph X → Prop}
    {W₀ : Type*} {F₀ : SimpleGraph W₀}
    (hP : ∀ {X : Type u} (G : SimpleGraph X), P G ↔ ¬ IsMinor F₀ G) :
    (fun {X : Type u} (G : SimpleGraph X) ↦ P G) =
      (fun {X : Type u} (G : SimpleGraph X) ↦ ¬ IsMinor F₀ G) := by
  funext X G; exact propext (hP G)

/-- For any finite simple graph `F₀`, the minor-minimal obstructions to excluding `F₀` as a minor
are precisely the finite simple graphs isomorphic to `F₀`. -/
theorem isMinorMinimalObstruction_isMinorFree_iff {W₀ : Type*} {W : Type u}
    [Finite W₀] [Finite W] (F₀ : SimpleGraph W₀) (F : SimpleGraph W) :
    IsMinorMinimalObstruction (fun {X : Type u} (G : SimpleGraph X) ↦ ¬ IsMinor F₀ G) F ↔
      Nonempty (F ≃g F₀) := by
  refine ⟨fun ⟨hn, hmin⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨fun hF ↦ hF e.symm.toCopy.isMinor,
    fun U _ H hHF hniso ↦ by_contra fun hnot ↦ ?_⟩⟩
  · push Not at hn
    obtain ⟨e₀⟩ := nonempty_iso_skeletalRepr F₀
    let eL : liftFinGraph.{u} (skeletalRepr F₀).2 ≃g F₀ :=
      (liftFinGraphIso.{u} (skeletalRepr F₀).2).trans e₀
    by_contra hniso
    have hfree := hmin (eL.toCopy.isMinor.trans hn) fun ⟨e⟩ ↦ hniso ⟨e.symm.trans eL⟩
    exact hfree eL.symm.toCopy.isMinor
  · push Not at hnot
    exact hniso (hHF.nonempty_iso_of_isMinor (e.toCopy.isMinor.trans hnot))

/-- Under standard Lean axioms, concrete obstruction evaluation: for any finite simple graph `F₀`,
the skeletal
obstruction set of the `F₀`-minor-free class is `{skeletalRepr F₀}`. -/
theorem minorObstructionSet_isMinorFree {W₀ : Type*} [Finite W₀] (F₀ : SimpleGraph W₀) :
    minorObstructionSet (fun {X : Type u} (G : SimpleGraph X) ↦ ¬ IsMinor F₀ G) =
      {skeletalRepr F₀} := by
  ext F
  simp only [mem_minorObstructionSet_iff, isMinorMinimalObstruction_isMinorFree_iff,
    Set.mem_singleton_iff]
  have hlift : Nonempty (liftFinGraph.{u} F.2 ≃g F₀) ↔ Nonempty (F.2 ≃g F₀) :=
    ⟨fun ⟨e⟩ ↦ ⟨(liftFinGraphIso.{u} F.2).symm.trans e⟩,
      fun ⟨e⟩ ↦ ⟨(liftFinGraphIso.{u} F.2).trans e⟩⟩
  rw [hlift]
  exact ⟨fun hF ↦ (existsUnique_mem_skeletalFinGraphs_iso F₀).unique hF
    ⟨skeletalRepr_mem_skeletalFinGraphs F₀, nonempty_iso_skeletalRepr F₀⟩,
    fun hEq ↦ hEq ▸ ⟨skeletalRepr_mem_skeletalFinGraphs F₀, nonempty_iso_skeletalRepr F₀⟩⟩

/-- A finite simple graph `F` is a minor-minimal obstruction to `G = ⊥` iff `F ≃g K₂`. -/
theorem isMinorMinimalObstruction_eq_bot_iff {W : Type u} [Finite W] (F : SimpleGraph W) :
    IsMinorMinimalObstruction (fun {X : Type u} (G : SimpleGraph X) ↦ G = ⊥) F ↔
      Nonempty (F ≃g completeGraph (Fin 2)) := by
  rw [pred_eq_not_isMinor_of_iff (fun _ ↦ eq_bot_iff_not_isMinor_completeGraph_fin2),
    isMinorMinimalObstruction_isMinorFree_iff]

/-- Under standard Lean axioms, obstruction set of edgeless graphs: `{skeletalRepr (completeGraph
(Fin 2))}`. -/
theorem minorObstructionSet_eq_bot :
    minorObstructionSet (fun {X : Type u} (G : SimpleGraph X) ↦ G = ⊥) =
      {skeletalRepr (completeGraph (Fin 2))} := by
  rw [pred_eq_not_isMinor_of_iff (fun _ ↦ eq_bot_iff_not_isMinor_completeGraph_fin2),
    minorObstructionSet_isMinorFree]

/-- A finite simple graph `F` is a minor-minimal obstruction to forests iff `F ≃g K₃`. -/
theorem isMinorMinimalObstruction_isAcyclic_iff {W : Type u} [Finite W] (F : SimpleGraph W) :
    IsMinorMinimalObstruction (fun {X : Type u} (G : SimpleGraph X) ↦ G.IsAcyclic) F ↔
      Nonempty (F ≃g completeGraph (Fin 3)) := by
  rw [pred_eq_not_isMinor_of_iff (fun _ ↦ isAcyclic_iff_not_isMinor_completeGraph_fin3),
    isMinorMinimalObstruction_isMinorFree_iff]

/-- Under standard Lean axioms, obstruction set of forests: `{skeletalRepr (completeGraph (Fin
3))}`. -/
theorem minorObstructionSet_isAcyclic :
    minorObstructionSet (fun {X : Type u} (G : SimpleGraph X) ↦ G.IsAcyclic) =
      {skeletalRepr (completeGraph (Fin 3))} := by
  rw [pred_eq_not_isMinor_of_iff (fun _ ↦ isAcyclic_iff_not_isMinor_completeGraph_fin3),
    minorObstructionSet_isMinorFree]

/-- Positive separation witness: $K_2$ is a minor-minimal obstruction to edgeless graphs. -/
theorem isMinorMinimalObstruction_eq_bot_completeGraph_fin2 :
    IsMinorMinimalObstruction (fun {X : Type} (G : SimpleGraph X) ↦ G = ⊥)
      (completeGraph (Fin 2)) :=
  (isMinorMinimalObstruction_eq_bot_iff (completeGraph (Fin 2))).mpr ⟨Iso.refl⟩

/-- Negative separation witness: $K_3$ is not a minor-minimal obstruction to edgeless graphs. -/
theorem not_isMinorMinimalObstruction_eq_bot_completeGraph_fin3 :
    ¬ IsMinorMinimalObstruction (fun {X : Type} (G : SimpleGraph X) ↦ G = ⊥)
      (completeGraph (Fin 3)) := by
  rw [isMinorMinimalObstruction_eq_bot_iff]; rintro ⟨e⟩; simpa using Nat.card_congr e.toEquiv

/-- Positive separation witness: $K_3$ is a minor-minimal obstruction to forests. -/
theorem isMinorMinimalObstruction_isAcyclic_completeGraph_fin3 :
    IsMinorMinimalObstruction (fun {X : Type} (G : SimpleGraph X) ↦ G.IsAcyclic)
      (completeGraph (Fin 3)) :=
  (isMinorMinimalObstruction_isAcyclic_iff (completeGraph (Fin 3))).mpr ⟨Iso.refl⟩

/-- Negative separation witness: $K_4$ is not a minor-minimal obstruction to forests. -/
theorem not_isMinorMinimalObstruction_isAcyclic_completeGraph_fin4 :
    ¬ IsMinorMinimalObstruction (fun {X : Type} (G : SimpleGraph X) ↦ G.IsAcyclic)
      (completeGraph (Fin 4)) := by
  rw [isMinorMinimalObstruction_isAcyclic_iff]; rintro ⟨e⟩; simpa using Nat.card_congr e.toEquiv

end MinorClosedPredAndObstructions

/-! ### Section 4: standard Lean axioms WQO equivalences, minimal-head bad sequence, and base
cases -/

section StandardAxiomsWQOEquivalences

universe u

/-- Under standard Lean axioms, equivalence: `WellQuasiOrdered finMinorRel` holds iff
`WellQuasiOrderedLE FinGraphIso`
holds on the isomorphism-class poset. -/
theorem wellQuasiOrdered_finMinorRel_iff_wellQuasiOrderedLE_finGraphIso :
    WellQuasiOrdered finMinorRel ↔ WellQuasiOrderedLE FinGraphIso := by
  rw [Order.wellQuasiOrderedLE_iff_forall_isGoodSeq]
  constructor
  · intro hwqo q
    obtain ⟨i, j, hij, hmin⟩ := hwqo fun n ↦ (q n).out
    refine ⟨i, j, hij, ?_⟩
    rw [← Quotient.out_eq (q i), ← Quotient.out_eq (q j)]
    exact mk_le_mk_finGraphIso_iff.mpr (finMinorRel_iff.mp hmin)
  · intro hwqo f
    obtain ⟨i, j, hij, hle⟩ := hwqo fun n ↦ FinGraphIso.mk (f n)
    exact ⟨i, j, hij, finMinorRel_iff.mpr (mk_le_mk_finGraphIso_iff.mp hle)⟩

/-- Under standard Lean axioms, equivalence: `WellQuasiOrdered finMinorRel` holds iff every
sequence of finite simple
graphs on arbitrary finite vertex types in universe `u` has indices `i < j` with
`IsMinor (G i) (G j)`. -/
theorem wellQuasiOrdered_finMinorRel_iff_forall_seq :
    WellQuasiOrdered finMinorRel ↔
      ∀ (V : ℕ → Type u) [∀ n, Finite (V n)] (G : ∀ n, SimpleGraph (V n)),
        ∃ i j : ℕ, i < j ∧ IsMinor (G i) (G j) := by
  constructor
  · intro hwqo V _ G
    let f : ℕ → Σ n : ℕ, SimpleGraph (Fin n) :=
      fun n ↦ ⟨Nat.card (V n), (G n).comap (Finite.equivFin (V n)).symm⟩
    obtain ⟨i, j, hij, hmin⟩ := hwqo f
    exact ⟨i, j, hij, (Iso.comap (Finite.equivFin (V i)).symm (G i)).isMinor_congr_left.mp
      ((Iso.comap (Finite.equivFin (V j)).symm (G j)).isMinor_congr_right.mp
        (finMinorRel_iff.mp hmin))⟩
  · intro hall f
    obtain ⟨i, j, hij, hmin⟩ := hall (fun n ↦ ULift.{u} (Fin (f n).1))
      (fun n ↦ liftFinGraph.{u} (f n).2)
    exact ⟨i, j, hij, finMinorRel_iff.mpr ((liftFinGraphIso.{u} (f i).2).isMinor_congr_left.mp
      ((liftFinGraphIso.{u} (f j).2).isMinor_congr_right.mp hmin))⟩

/-- Nash-Williams initial step for minimal bad sequences (under standard Lean axioms): if
`¬ WellQuasiOrdered finMinorRel`, then there exists a minor-bad sequence `(G n)` of finite simple
graphs in universe `u` whose initial graph `G 0` minimizes `Nat.card (V 0) + (G 0).edgeSet.ncard`
among all bad sequences and is excluded as a minor by every `G n` (`1 ≤ n`). -/
theorem exists_minimal_head_bad_seq_of_not_wellQuasiOrdered_finMinorRel
    (hnot : ¬ WellQuasiOrdered finMinorRel) :
    ∃ (V : ℕ → Type u) (_ : ∀ n, Finite (V n)) (G : ∀ n, SimpleGraph (V n)),
      (¬ ∃ i j : ℕ, i < j ∧ IsMinor (G i) (G j)) ∧
      (∀ n : ℕ, 1 ≤ n → ¬ IsMinor (G 0) (G n)) ∧
      ∀ (V' : ℕ → Type u) [∀ n, Finite (V' n)] (G' : ∀ n, SimpleGraph (V' n)),
        Nat.card (V' 0) + (G' 0).edgeSet.ncard < Nat.card (V 0) + (G 0).edgeSet.ncard →
        ∃ i j : ℕ, i < j ∧ IsMinor (G' i) (G' j) := by
  classical
  let BadSize (s : ℕ) : Prop :=
    ∃ (V : ℕ → Type u) (_ : ∀ n, Finite (V n)) (G : ∀ n, SimpleGraph (V n)),
      Nat.card (V 0) + (G 0).edgeSet.ncard = s ∧ ¬ ∃ i j : ℕ, i < j ∧ IsMinor (G i) (G j)
  have hex : ∃ s : ℕ, BadSize s := by
    rw [wellQuasiOrdered_finMinorRel_iff_forall_seq.{u}] at hnot
    simp only [not_forall] at hnot
    obtain ⟨V, hfin, G, hbad⟩ := hnot
    exact ⟨Nat.card (V 0) + (G 0).edgeSet.ncard, V, hfin, G, rfl, hbad⟩
  obtain ⟨V, hfin, G, hs, hbad⟩ := Nat.find_spec hex
  refine ⟨V, hfin, G, hbad, fun n hn hmin ↦ hbad ⟨0, n, hn, hmin⟩,
    fun V' hfin' G' hlt ↦ by_contra fun hbad' ↦ ?_⟩
  exact Nat.find_min hex (hs ▸ hlt) ⟨V', hfin', G', rfl, hbad'⟩

private lemma exists_lt_injective_seq (V : ℕ → Type u) [∀ n, Finite (V n)] :
    ∃ i j : ℕ, i < j ∧ ∃ f : V i → V j, Function.Injective f := by
  obtain ⟨i, j, hij, hcard⟩ := Nat.isGoodSeq (fun n ↦ Nat.card (V n))
  refine ⟨i, j, hij, (Finite.equivFin (V j)).symm ∘ Fin.castLE hcard ∘ Finite.equivFin (V i),
    (Finite.equivFin (V j)).symm.injective.comp
      ((Fin.castLE_injective hcard).comp (Finite.equivFin (V i)).injective)⟩

/-- standard Lean axioms WQO base case: every sequence of edgeless finite simple graphs in
universe `u`
admits indices `i < j` with `IsMinor (G i) (G j)`. -/
theorem exists_lt_isMinor_of_forall_eq_bot (V : ℕ → Type u) [∀ n, Finite (V n)]
    (G : ∀ n, SimpleGraph (V n)) (hbot : ∀ n, G n = ⊥) :
    ∃ i j : ℕ, i < j ∧ IsMinor (G i) (G j) := by
  obtain ⟨i, j, hij, f, hf⟩ := exists_lt_injective_seq V
  exact ⟨i, j, hij, hbot i ▸ IsMinor.of_injective_of_adj hf fun _ _ hadj ↦ hadj.elim⟩

/-- standard Lean axioms WQO base case: every sequence of complete finite simple graphs in
universe `u`
admits indices `i < j` with `IsMinor (G i) (G j)`. -/
theorem exists_lt_isMinor_of_forall_eq_top (V : ℕ → Type u) [∀ n, Finite (V n)]
    (G : ∀ n, SimpleGraph (V n)) (htop : ∀ n, G n = ⊤) :
    ∃ i j : ℕ, i < j ∧ IsMinor (G i) (G j) := by
  obtain ⟨i, j, hij, f, hf⟩ := exists_lt_injective_seq V
  exact ⟨i, j, hij, htop j ▸ IsMinor.of_injective_of_adj hf fun _ _ hadj ↦ hf.ne hadj.ne⟩

/-- standard Lean axioms WQO base case: every sequence of finite simple graphs in universe `u`
with uniformly
bounded vertex cardinality `Nat.card (V n) ≤ B` admits `i < j` with `IsMinor (G i) (G j)`. -/
theorem exists_lt_isMinor_of_natCard_le (V : ℕ → Type u) [∀ n, Finite (V n)]
    (G : ∀ n, SimpleGraph (V n)) {B : ℕ} (hB : ∀ n, Nat.card (V n) ≤ B) :
    ∃ i j : ℕ, i < j ∧ IsMinor (G i) (G j) := by
  let f : ℕ → Σ n : ℕ, SimpleGraph (Fin n) :=
    fun n ↦ ⟨Nat.card (V n), (G n).comap (Finite.equivFin (V n)).symm⟩
  obtain ⟨i, j, hij, hmin⟩ :=
    (Set.partiallyWellOrderedOn_iff_exists_lt.mp (partiallyWellOrderedOn_bounded_card B)) f hB
  exact ⟨i, j, hij, (Iso.comap (Finite.equivFin (V i)).symm (G i)).isMinor_congr_left.mp
    ((Iso.comap (Finite.equivFin (V j)).symm (G j)).isMinor_congr_right.mp
      (finMinorRel_iff.mp hmin))⟩

end StandardAxiomsWQOEquivalences

/-! ### Section 5: Standard-Lean-axioms WQO equivalences for obstruction finiteness and descending
chains -/

section WQOObstructionAndDCCEquivalences

universe u

private def predOfFinGraphIsoSet (C : Set FinGraphIso) {X : Type u} (G : SimpleGraph X) : Prop :=
  ∃ h : Finite X, @toFinGraphIso X h G ∈ C

private lemma isMinorClosedPred_predOfFinGraphIsoSet {C : Set FinGraphIso} (hC : IsLowerSet C) :
    IsMinorClosedPred (predOfFinGraphIsoSet.{u} C) := by
  intro Y X hY hX H G ⟨hX', hG⟩ hHG
  exact ⟨hY, hC (toFinGraphIso_le_iff.mpr hHG) hG⟩

private lemma finGraphIsoClass_predOfFinGraphIsoSet (C : Set FinGraphIso) :
    finGraphIsoClass (predOfFinGraphIsoSet.{u} C) = C := by
  ext c
  simp only [mem_finGraphIsoClass_iff, predOfFinGraphIsoSet]
  refine ⟨fun ⟨_, hc⟩ ↦ ?_, fun hc ↦ ⟨inferInstance, ?_⟩⟩
  · simpa only [toFinGraphIso_liftFinGraph_out.{u}] using hc
  · simpa only [toFinGraphIso_liftFinGraph_out.{u}] using hc

/-- Under standard Lean axioms, `WellQuasiOrdered finMinorRel` holds if and only if every subset
`C : Set FinGraphIso` has finitely many minimal obstructions `Order.minimalObstructions C`. -/
theorem wellQuasiOrdered_finMinorRel_iff_forall_finite_minimalObstructions :
    WellQuasiOrdered finMinorRel ↔
      ∀ C : Set FinGraphIso, (Order.minimalObstructions C).Finite := by
  rw [wellQuasiOrdered_finMinorRel_iff_wellQuasiOrderedLE_finGraphIso]
  refine ⟨fun hwqo C ↦ @Order.finite_minimalObstructions _ _ hwqo C, fun hfin ↦ ?_⟩
  rw [wellQuasiOrderedLE_iff]
  refine ⟨inferInstance, fun A hA ↦ ?_⟩
  let C : Set FinGraphIso := (upperClosure A : Set FinGraphIso)ᶜ
  have hbasis : Order.IsForbiddenBasis C A :=
    Order.isForbiddenBasis_iff_eq_compl_upperClosure.mpr rfl
  rw [hbasis.eq_minimalObstructions_of_isAntichain hA]
  exact hfin C

/-- Under standard Lean axioms, `WellQuasiOrdered finMinorRel` holds if and only if every
minor-closed graph predicate `P` in universe `u` has a finite canonical skeletal obstruction set
`SimpleGraph.minorObstructionSet P`. -/
theorem wellQuasiOrdered_finMinorRel_iff_forall_finite_minorObstructionSet :
    WellQuasiOrdered finMinorRel ↔
      ∀ (P : ∀ {X : Type u}, SimpleGraph X → Prop),
        IsMinorClosedPred P → (minorObstructionSet P).Finite := by
  rw [wellQuasiOrdered_finMinorRel_iff_wellQuasiOrderedLE_finGraphIso]
  refine ⟨fun hwqo P hP ↦ ?_, fun hfin ↦ ?_⟩
  · rw [← image_out_minimalObstructions_eq_minorObstructionSet hP]
    exact (@Order.finite_minimalObstructions _ _ hwqo (finGraphIsoClass P)).image _
  · rw [wellQuasiOrderedLE_iff]
    refine ⟨inferInstance, fun A hA ↦ ?_⟩
    let C : Set FinGraphIso := (upperClosure A : Set FinGraphIso)ᶜ
    have hbasis : Order.IsForbiddenBasis C A :=
      Order.isForbiddenBasis_iff_eq_compl_upperClosure.mpr rfl
    have hP : IsMinorClosedPred (predOfFinGraphIsoSet.{u} C) :=
      isMinorClosedPred_predOfFinGraphIsoSet hbasis.isLowerSet
    have himg : ((fun c : FinGraphIso ↦ c.out) '' A).Finite := by
      rw [hbasis.eq_minimalObstructions_of_isAntichain hA,
        ← finGraphIsoClass_predOfFinGraphIsoSet.{u} C,
        image_out_minimalObstructions_eq_minorObstructionSet hP]
      exact hfin (predOfFinGraphIsoSet.{u} C) hP
    exact himg.of_finite_image fun x _ y _ hxy ↦ by
      rw [← Quotient.out_eq x, ← Quotient.out_eq y]
      exact congrArg FinGraphIso.mk hxy

/-- Conditional finiteness and membership characterization for `SimpleGraph.minorObstructionSet P`
assuming `WellQuasiOrdered finMinorRel`. -/
theorem minorObstructionSet_finite_and_mem_iff_of_wqo
    (hwqo : WellQuasiOrdered finMinorRel)
    (P : ∀ {X : Type u}, SimpleGraph X → Prop) (hP : IsMinorClosedPred P) :
    (minorObstructionSet P).Finite ∧
      ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
        P G ↔ ∀ F ∈ minorObstructionSet P, ¬ IsMinor F.2 G :=
  ⟨wellQuasiOrdered_finMinorRel_iff_forall_finite_minorObstructionSet.{u}.mp hwqo P hP,
    fun {_} _ {_} ↦ mem_iff_forall_minorObstructionSet_not_isMinor hP⟩

/-- Assuming `WellQuasiOrdered finMinorRel`, every minor-closed predicate `P` admits a `Finset`
realization of `SimpleGraph.minorObstructionSet P`, forming an antichain characterizing `P` on
finite simple graphs by excluded minors. -/
theorem exists_finset_minorObstructionSet_of_wqo
    (hwqo : WellQuasiOrdered finMinorRel)
    (P : ∀ {X : Type u}, SimpleGraph X → Prop) (hP : IsMinorClosedPred P) :
    ∃ 𝒪 : Finset (Σ n : ℕ, SimpleGraph (Fin n)),
      (𝒪 : Set (Σ n : ℕ, SimpleGraph (Fin n))) = minorObstructionSet P ∧
      IsAntichain finMinorRel (𝒪 : Set (Σ n : ℕ, SimpleGraph (Fin n))) ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V), P G ↔ ∀ H ∈ 𝒪, ¬ IsMinor H.2 G := by
  classical
  have hfin := wellQuasiOrdered_finMinorRel_iff_forall_finite_minorObstructionSet.{u}.mp hwqo P hP
  refine ⟨hfin.toFinset, hfin.coe_toFinset, ?_, fun G ↦ ?_⟩
  · rw [hfin.coe_toFinset]
    exact pairwise_not_isMinor_minorObstructionSet P
  · simpa only [Finset.mem_coe, hfin.mem_toFinset] using
      (mem_iff_forall_minorObstructionSet_not_isMinor hP (G := G))

/-- Under standard Lean axioms, `WellQuasiOrdered finMinorRel` holds if and only if every
minor-closed predicate `P` in universe `u` admits a `Finset` antichain realization of
`SimpleGraph.minorObstructionSet P` characterizing `P` by excluded minors. -/
theorem wellQuasiOrdered_finMinorRel_iff_forall_exists_finset_minorObstructionSet :
    WellQuasiOrdered finMinorRel ↔
      ∀ (P : ∀ {X : Type u}, SimpleGraph X → Prop), IsMinorClosedPred P →
        ∃ 𝒪 : Finset (Σ n : ℕ, SimpleGraph (Fin n)),
          (𝒪 : Set (Σ n : ℕ, SimpleGraph (Fin n))) = minorObstructionSet P ∧
          IsAntichain finMinorRel (𝒪 : Set (Σ n : ℕ, SimpleGraph (Fin n))) ∧
          ∀ {V : Type u} [Finite V] (G : SimpleGraph V), P G ↔ ∀ H ∈ 𝒪, ¬ IsMinor H.2 G := by
  refine ⟨fun hwqo P hP ↦ exists_finset_minorObstructionSet_of_wqo hwqo P hP, fun h ↦ ?_⟩
  rw [wellQuasiOrdered_finMinorRel_iff_forall_finite_minorObstructionSet.{u}]
  intro P hP
  obtain ⟨𝒪, hEq, -, -⟩ := h P hP
  rw [← hEq]
  exact 𝒪.finite_toSet

/-- Assuming `WellQuasiOrdered finMinorRel`, bounded treewidth (`HasTreewidthLe k`) admits a
`Finset` antichain realization of its canonical minor obstruction set. -/
theorem exists_finset_minorObstructionSet_hasTreewidthLe_of_wqo
    (hwqo : WellQuasiOrdered finMinorRel) (k : ℕ) :
    ∃ 𝒪 : Finset (Σ n : ℕ, SimpleGraph (Fin n)),
      (𝒪 : Set (Σ n : ℕ, SimpleGraph (Fin n))) =
        minorObstructionSet (fun {X : Type u} (G : SimpleGraph X) ↦ G.HasTreewidthLe k) ∧
      (∀ H ∈ 𝒪, ¬ H.2.HasTreewidthLe k) ∧
      IsAntichain finMinorRel (𝒪 : Set (Σ n : ℕ, SimpleGraph (Fin n))) ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.HasTreewidthLe k ↔ ∀ H ∈ 𝒪, ¬ IsMinor H.2 G := by
  obtain ⟨𝒪, hEq, hanti, hmem⟩ :=
    exists_finset_minorObstructionSet_of_wqo hwqo _ (isMinorClosedPred_hasTreewidthLe.{u} k)
  refine ⟨𝒪, hEq, fun H hH htw ↦ ?_, hanti, hmem⟩
  have hH_mem : H ∈ minorObstructionSet _ := hEq ▸ (Finset.mem_coe.mpr hH)
  exact (mem_minorObstructionSet_iff.mp hH_mem).2.1
    ((liftFinGraphIso.{u} H.2).hasTreewidthLe_iff.mpr htw)

/-- Assuming `WellQuasiOrdered finMinorRel`, bounded pathwidth (`HasPathwidthLe k`) admits a
`Finset` antichain realization of its canonical minor obstruction set. -/
theorem exists_finset_minorObstructionSet_hasPathwidthLe_of_wqo
    (hwqo : WellQuasiOrdered finMinorRel) (k : ℕ) :
    ∃ 𝒪 : Finset (Σ n : ℕ, SimpleGraph (Fin n)),
      (𝒪 : Set (Σ n : ℕ, SimpleGraph (Fin n))) =
        minorObstructionSet (fun {X : Type u} (G : SimpleGraph X) ↦ G.HasPathwidthLe k) ∧
      (∀ H ∈ 𝒪, ¬ H.2.HasPathwidthLe k) ∧
      IsAntichain finMinorRel (𝒪 : Set (Σ n : ℕ, SimpleGraph (Fin n))) ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.HasPathwidthLe k ↔ ∀ H ∈ 𝒪, ¬ IsMinor H.2 G := by
  obtain ⟨𝒪, hEq, hanti, hmem⟩ :=
    exists_finset_minorObstructionSet_of_wqo hwqo _ (isMinorClosedPred_hasPathwidthLe.{u} k)
  refine ⟨𝒪, hEq, fun H hH hpw ↦ ?_, hanti, hmem⟩
  have hH_mem : H ∈ minorObstructionSet _ := hEq ▸ (Finset.mem_coe.mpr hH)
  exact (mem_minorObstructionSet_iff.mp hH_mem).2.1
    ((liftFinGraphIso.{u} H.2).hasPathwidthLe_iff.mpr hpw)

/-- Under standard Lean axioms, `WellQuasiOrdered finMinorRel` holds if and only if every antitone
sequence `C 0 ⊇ C 1 ⊇ ⋯` of lower sets in `SimpleGraph.FinGraphIso` stabilizes (DCC). -/
theorem wellQuasiOrdered_finMinorRel_iff_forall_antitone_isLowerSet_finGraphIso :
    WellQuasiOrdered finMinorRel ↔
      ∀ (C : ℕ → Set FinGraphIso), (∀ n, IsLowerSet (C n)) → Antitone C →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C n = C N := by
  rw [wellQuasiOrdered_finMinorRel_iff_wellQuasiOrderedLE_finGraphIso]
  constructor
  · intro hwqo C hlow hanti
    classical
    let Cinf : Set FinGraphIso := ⋂ n : ℕ, C n
    have hbasis := Order.isForbiddenBasis_minimalObstructions (isLowerSet_iInter hlow)
    have hfin : (Order.minimalObstructions Cinf).Finite :=
      @Order.finite_minimalObstructions _ _ hwqo Cinf
    have hex : ∀ c : hfin.toFinset, ∃ m : ℕ, c.1 ∉ C m := fun c ↦ by
      have hc : c.1 ∉ Cinf := (hfin.mem_toFinset.mp c.2).notMem
      simpa only [Cinf, Set.mem_iInter, not_forall] using hc
    let N : ℕ := hfin.toFinset.attach.sup fun c ↦ (hex c).choose
    refine ⟨N, fun n hn ↦ Set.ext fun x ↦ ⟨fun hxn ↦ hanti hn hxn, fun hxN ↦ ?_⟩⟩
    have hxinf : x ∈ Cinf := hbasis.mem_iff.mpr fun c hc hcx ↦ by
      let cSub : hfin.toFinset := ⟨c, hfin.mem_toFinset.mpr hc⟩
      exact (hex cSub).choose_spec (hanti
        (Finset.le_sup (f := fun d ↦ (hex d).choose) (Finset.mem_attach _ cSub))
        (hlow N hcx hxN))
    exact Set.mem_iInter.mp hxinf n
  · intro hdcc
    rw [wellQuasiOrderedLE_iff]
    refine ⟨inferInstance, fun A hA ↦ by_contra fun hinf ↦ ?_⟩
    have : Infinite A := Set.infinite_coe_iff.mpr hinf
    let a : ℕ ↪ FinGraphIso := (Infinite.natEmbedding A).trans (Function.Embedding.subtype _)
    have ha_mem : ∀ n, a n ∈ A := fun n ↦ (Infinite.natEmbedding A n).2
    let C : ℕ → Set FinGraphIso := fun n ↦ (upperClosure (a '' Set.Iio n) : Set FinGraphIso)ᶜ
    have hlow : ∀ n, IsLowerSet (C n) := fun n ↦ (upperClosure _).upper.compl
    have hanti : Antitone C := by
      rintro m n hmn x hxC ⟨_, ⟨k, hk, rfl⟩, hle⟩
      exact hxC ⟨a k, ⟨k, lt_of_lt_of_le hk hmn, rfl⟩, hle⟩
    obtain ⟨N, hN⟩ := hdcc C hlow hanti
    have hmemN : a N ∈ C N := by
      rintro ⟨y, ⟨k, hk, rfl⟩, hle⟩
      exact hA (ha_mem k) (ha_mem N) (a.injective.ne (Nat.ne_of_lt hk)) hle
    have hnotN1 : a N ∉ C (N + 1) :=
      fun h ↦ h (subset_upperClosure ⟨N, Nat.lt_succ_self N, rfl⟩)
    exact hnotN1 ((hN (N + 1) (Nat.le_succ N)).symm ▸ hmemN)

/-- Under standard Lean axioms, `WellQuasiOrdered finMinorRel` holds if and only if every antitone
sequence `ℱ 0 ⊇ ℱ 1 ⊇ ⋯` of `SimpleGraph.IsMinorClosed` classes stabilizes (DCC). -/
theorem wellQuasiOrdered_finMinorRel_iff_forall_antitone_isMinorClosed :
    WellQuasiOrdered finMinorRel ↔
      ∀ (ℱ : ℕ → Set (Σ n : ℕ, SimpleGraph (Fin n))),
        (∀ n, IsMinorClosed (ℱ n)) → Antitone ℱ →
          ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ℱ n = ℱ N := by
  rw [wellQuasiOrdered_finMinorRel_iff_forall_antitone_isLowerSet_finGraphIso]
  constructor
  · intro hdcc ℱ hclosed hanti
    let C : ℕ → Set FinGraphIso := fun n ↦ {c : FinGraphIso | c.out ∈ ℱ n}
    have hC_mem : ∀ (n : ℕ) (G : Σ n : ℕ, SimpleGraph (Fin n)),
        FinGraphIso.mk G ∈ C n ↔ G ∈ ℱ n := fun n G ↦ by
      obtain ⟨e⟩ := mk_eq_mk_finGraphIso_iff.mp (Quotient.out_eq (FinGraphIso.mk G))
      exact ⟨fun h ↦ hclosed n h e.symm.toCopy.isMinor, fun h ↦ hclosed n h e.toCopy.isMinor⟩
    have hC_lower : ∀ n, IsLowerSet (C n) := fun n c₂ c₁ hle hc₂ ↦ by
      have h₁ : FinGraphIso.mk c₁.out = c₁ := Quotient.out_eq c₁
      have h₂ : FinGraphIso.mk c₂.out = c₂ := Quotient.out_eq c₂
      rw [← h₁, ← h₂, mk_le_mk_finGraphIso_iff] at hle
      exact hclosed n hc₂ hle
    have hC_anti : Antitone C := fun _ _ hmn _ hc ↦ hanti hmn hc
    obtain ⟨N, hN⟩ := hdcc C hC_lower hC_anti
    refine ⟨N, fun n hn ↦ Set.ext fun G ↦ ?_⟩
    rw [← hC_mem n G, ← hC_mem N G, hN n hn]
  · intro hdcc C hlow hanti
    let ℱ : ℕ → Set (Σ n : ℕ, SimpleGraph (Fin n)) := fun n ↦ {G | FinGraphIso.mk G ∈ C n}
    have hℱ_closed : ∀ n, IsMinorClosed (ℱ n) :=
      fun n G H hH hGH ↦ hlow n (mk_le_mk_finGraphIso_iff.mpr hGH) hH
    have hℱ_anti : Antitone ℱ := fun _ _ hmn _ hG ↦ hanti hmn hG
    obtain ⟨N, hN⟩ := hdcc ℱ hℱ_closed hℱ_anti
    refine ⟨N, fun n hn ↦ Set.ext fun c ↦ ?_⟩
    have hc : FinGraphIso.mk c.out = c := Quotient.out_eq c
    have hEq := Set.ext_iff.mp (hN n hn) c.out
    rw [← hc]
    exact hEq

/-- Under standard Lean axioms, `WellQuasiOrdered finMinorRel` holds if and only if every
pointwise-antitone sequence of `SimpleGraph.IsMinorClosedPred` predicates stabilizes on all finite
simple graphs in universe `u` (DCC). -/
theorem wellQuasiOrdered_finMinorRel_iff_forall_antitone_isMinorClosedPred :
    WellQuasiOrdered finMinorRel ↔
      ∀ (P : ℕ → ∀ {X : Type u}, SimpleGraph X → Prop),
        (∀ n, IsMinorClosedPred (P n)) →
        (∀ ⦃m n : ℕ⦄, m ≤ n → ∀ {X : Type u} (G : SimpleGraph X), P n G → P m G) →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∀ {V : Type u} [Finite V] (G : SimpleGraph V), P n G ↔ P N G := by
  rw [wellQuasiOrdered_finMinorRel_iff_forall_antitone_isLowerSet_finGraphIso]
  constructor
  · intro hdcc P hclosed hanti
    let C : ℕ → Set FinGraphIso := fun n ↦ finGraphIsoClass (P n)
    have hC_lower : ∀ n, IsLowerSet (C n) := fun n ↦ isLowerSet_finGraphIsoClass (hclosed n)
    have hC_anti : Antitone C := fun _ _ hmn c hc ↦ hanti hmn (liftFinGraph.{u} c.out.2) hc
    obtain ⟨N, hN⟩ := hdcc C hC_lower hC_anti
    refine ⟨N, fun n hn V _ G ↦ ?_⟩
    rw [← toFinGraphIso_mem_finGraphIsoClass_iff (hclosed n),
      ← toFinGraphIso_mem_finGraphIsoClass_iff (hclosed N)]
    change toFinGraphIso G ∈ C n ↔ toFinGraphIso G ∈ C N
    rw [hN n hn]
  · intro hdcc C hlow hanti
    let P : ℕ → ∀ {X : Type u}, SimpleGraph X → Prop := fun n ↦ predOfFinGraphIsoSet.{u} (C n)
    have hP_closed : ∀ n, IsMinorClosedPred (P n) :=
      fun n ↦ isMinorClosedPred_predOfFinGraphIsoSet (hlow n)
    have hP_anti : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ {X : Type u} (G : SimpleGraph X), P n G → P m G :=
      fun _ _ hmn _ _ ⟨hfin, hG⟩ ↦ ⟨hfin, hanti hmn hG⟩
    obtain ⟨N, hN⟩ := hdcc P hP_closed hP_anti
    refine ⟨N, fun n hn ↦ Set.ext fun c ↦ ?_⟩
    have hfin : Finite (ULift.{u} (Fin c.out.1)) := inferInstance
    have hiff := hN n hn (liftFinGraph.{u} c.out.2)
    simpa only [P, predOfFinGraphIsoSet, toFinGraphIso_liftFinGraph_out.{u}, exists_prop, hfin,
      true_and] using hiff

end WQOObstructionAndDCCEquivalences

end SimpleGraph
