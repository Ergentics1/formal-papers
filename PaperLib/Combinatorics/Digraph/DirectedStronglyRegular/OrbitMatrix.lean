module

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Basic
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition

/-!
# Equitable Partitions and Orbit Matrices of Directed Strongly Regular Graphs

Equitable vertex partitions, automorphism group actions, row and column orbit matrices, quadratic
orbit-matrix equations, and Cayley DSRG criteria for finite directed strongly regular graphs
(DSRGs), built on `PaperLib.Combinatorics.Digraph.Cayley`,
`PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Basic`, and
`PaperLib.LinearAlgebra.Matrix.EquitablePartition` under standard Lean axioms.

## Main definitions

- `PaperLib.Digraph.IsEquitablePartition`: out-neighborhood equitable vertex partition with
  quotient matrix `B : Matrix ι ι ℕ`.
- `PaperLib.Digraph.IsAutAction`, `PaperLib.Digraph.orbitSet`: automorphism group actions and
  orbit fibers on `MulAction.orbitRel.Quotient G V`.
- `PaperLib.Digraph.rowOrbitMatrix`, `PaperLib.Digraph.colOrbitMatrix`: canonical row and column
  orbit matrices.
- `PaperLib.Digraph.IsRowOrbitMatrix`, `PaperLib.Digraph.IsColOrbitMatrix`: abstract row and
  column DSRG orbit-matrix predicates.
- `PaperLib.Digraph.dsrgSixZModTwoAction`, `PaperLib.Digraph.dsrgSixZModThreeAction`: concrete
  automorphism actions on `PaperLib.Digraph.dsrgSix`.

## Main results

- `PaperLib.Digraph.IsEquitablePartition.matrixIsEquitablePartition`,
  `PaperLib.Digraph.IsEquitablePartition.charpoly_dvd_adjMatrix`,
  `PaperLib.Digraph.IsEquitablePartition.sum_row_eq_outDegree`: bridge to
  `Matrix.IsEquitablePartition`, characteristic polynomial divisibility, and row sums.
- `PaperLib.Digraph.IsAutAction.rowOrbitMatrix_apply`,
  `PaperLib.Digraph.IsAutAction.colOrbitMatrix_apply`,
  `PaperLib.Digraph.IsAutAction.colOrbitMatrix_eq_rowOrbitMatrix_reverse`,
  `PaperLib.Digraph.IsAutAction.isEquitablePartition_rowOrbitMatrix`,
  `PaperLib.Digraph.IsAutAction.charpoly_rowOrbitMatrix_dvd`,
  `PaperLib.Digraph.IsAutAction.ncard_orbitSet_mul_rowOrbitMatrix`,
  `PaperLib.Digraph.IsAutAction.colOrbitMatrix_eq_div`: representative independence, converse
  transposition, characteristic polynomial divisibility, and orbit-matrix reciprocity.
- `PaperLib.Digraph.IsAutAction.sum_rowOrbitMatrix_mul_rowOrbitMatrix`,
  `PaperLib.Digraph.IsDSRGWith.sum_rowOrbitMatrix_mul_rowOrbitMatrix`,
  `PaperLib.Digraph.IsDSRGWith.sum_colOrbitMatrix_mul_colOrbitMatrix`,
  `PaperLib.Digraph.isRowOrbitMatrix_iff_div`, `PaperLib.Digraph.isColOrbitMatrix_iff_div`,
  `PaperLib.Digraph.IsDSRGWith.isRowOrbitMatrix`,
  `PaperLib.Digraph.IsDSRGWith.isColOrbitMatrix`,
  `PaperLib.Digraph.isRowOrbitMatrix_iff_isColOrbitMatrix_of_mul`: quadratic orbit-matrix
  equations and reciprocity equivalence.
- `PaperLib.Digraph.cayley_isDSRGWith_iff`: combinatorial Cayley DSRG criterion.

## References

- A. M. Duval, *A directed graph version of strongly regular graphs*, J. Combin. Theory Ser. A
  **47** (1988), 71–100, doi:10.1016/0097-3165(88)90043-x.
- M. Klin, A. Munemasa, M. Muzychuk, and P.-H. Zieschang, *Directed strongly regular graphs
  obtained from coherent algebras*, Linear Algebra Appl. **377** (2004), 83–109,
  doi:10.1016/j.laa.2003.06.020.
- C. D. Godsil, *Compact graphs and equitable partitions*, Linear Algebra Appl. **255** (1997),
  259–266, doi:10.1016/s0024-3795(97)83595-1.
- C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer, New York, 2001,
  doi:10.1007/978-1-4613-0163-9.
-/

public section

open Finset Function
open scoped Matrix

namespace PaperLib.Digraph

open _root_.Digraph

private lemma ncard_outNeighbor_inter_finset_eq_sum {V : Type*} (D : _root_.Digraph V)
    (u : V) (S : Finset V) :
    (D.outNeighborSet u ∩ (S : Set V)).ncard = ∑ v ∈ S, adjMatrix D ℕ u v := by
  classical
  have hset : D.outNeighborSet u ∩ (S : Set V) =
      ((S.filter fun v : V ↦ D.Adj u v : Finset V) : Set V) := by
    ext v; simp [and_comm]
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hadj : D.Adj u v <;> simp [hadj]

private lemma ncard_inNeighbor_inter_finset_eq_sum {V : Type*} (D : _root_.Digraph V)
    (v : V) (S : Finset V) :
    (D.inNeighborSet v ∩ (S : Set V)).ncard = ∑ u ∈ S, adjMatrix D ℕ u v := by
  rw [← outNeighborSet_reverse, ncard_outNeighbor_inter_finset_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← adjMatrix_transpose D ℕ]
  rfl

/-! ### 1. Equitable Partitions of Digraphs -/

section EquitablePartitions

/-- A vertex partition `part : V → ι` of a digraph `D` is equitable with quotient matrix
`B : Matrix ι ι ℕ` if for every pair of parts `(i, j)` and every vertex `x` with `part x = i`,
the number of out-neighbors of `x` in part `j` equals `B i j`. -/
@[expose] def IsEquitablePartition {V ι : Type*} (D : _root_.Digraph V) (part : V → ι)
    (B : Matrix ι ι ℕ) : Prop :=
  ∀ i j : ι, ∀ x : V, part x = i → (D.outNeighborSet x ∩ {y : V | part y = j}).ncard = B i j

/-- Definitional unfolding of `PaperLib.Digraph.IsEquitablePartition`. -/
lemma isEquitablePartition_def {V ι : Type*} (D : _root_.Digraph V) (part : V → ι)
    (B : Matrix ι ι ℕ) :
    IsEquitablePartition D part B =
      ∀ i j : ι, ∀ x : V, part x = i →
        (D.outNeighborSet x ∩ {y : V | part y = j}).ncard = B i j := rfl

/-- Characterization of `PaperLib.Digraph.IsEquitablePartition`. -/
@[grind =]
theorem isEquitablePartition_iff {V ι : Type*} {D : _root_.Digraph V} {part : V → ι}
    {B : Matrix ι ι ℕ} :
    IsEquitablePartition D part B ↔
      ∀ i j : ι, ∀ x : V, part x = i →
        (D.outNeighborSet x ∩ {y : V | part y = j}).ncard = B i j := .rfl

/-- Equivalent `Finset.filter`-cardinality characterization of
`PaperLib.Digraph.IsEquitablePartition` on a finite vertex type with decidable adjacency and part
equality. -/
theorem isEquitablePartition_iff_filter_card {V ι : Type*} [Fintype V] [DecidableEq ι]
    {D : _root_.Digraph V} [DecidableRel D.Adj] {part : V → ι} {B : Matrix ι ι ℕ} :
    IsEquitablePartition D part B ↔
      ∀ i j : ι, ∀ x : V, part x = i →
        (Finset.univ.filter fun y : V ↦ D.Adj x y ∧ part y = j).card = B i j := by
  have hcard : ∀ (x : V) (j : ι),
      (D.outNeighborSet x ∩ {y : V | part y = j}).ncard =
        (Finset.univ.filter fun y : V ↦ D.Adj x y ∧ part y = j).card := fun x j ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext y; simp
  simp only [isEquitablePartition_iff, hcard]

/-- In an equitable partition `IsEquitablePartition D part B`, the number of out-neighbors of `x`
in part `j` equals `B (part x) j`. -/
theorem IsEquitablePartition.ncard_outNeighborSet_inter {V ι : Type*} {D : _root_.Digraph V}
    {part : V → ι} {B : Matrix ι ι ℕ} (h : IsEquitablePartition D part B)
    (x : V) (j : ι) :
    (D.outNeighborSet x ∩ {y : V | part y = j}).ncard = B (part x) j :=
  h (part x) j x rfl

/-- An equitable partition of a finite digraph `D` induces a `Matrix.IsEquitablePartition` of
its adjacency matrix `adjMatrix D R` over any semiring `R`. -/
theorem IsEquitablePartition.matrixIsEquitablePartition {V ι : Type*} [Fintype V]
    [DecidableEq ι] {D : _root_.Digraph V} {part : V → ι} {B : Matrix ι ι ℕ}
    (h : IsEquitablePartition D part B) (R : Type*) [Semiring R] :
    Matrix.IsEquitablePartition part (B.map (Nat.cast : ℕ → R)) (adjMatrix D R) := by
  classical
  rw [Matrix.isEquitablePartition_iff]
  intro x j
  have hncard := (isEquitablePartition_iff_filter_card.mp h) (part x) j x rfl
  have hsum :
      ∑ y ∈ Finset.univ.filter (fun y : V ↦ part y = j), adjMatrix D R x y =
        ((Finset.univ.filter fun y : V ↦ D.Adj x y ∧ part y = j).card : R) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hadj : D.Adj x y <;> by_cases hp : part y = j <;> simp [hadj, hp]
  rw [hsum, hncard, Matrix.map_apply]

/-- Over any field `K`, if `part : V → ι` is a surjective equitable partition of `D` with
quotient matrix `B`, then the characteristic polynomial of `B.map Nat.cast` divides that of
`adjMatrix D K`. -/
theorem IsEquitablePartition.charpoly_dvd_adjMatrix {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {D : _root_.Digraph V} {part : V → ι} {B : Matrix ι ι ℕ}
    (h : IsEquitablePartition D part B) (hpart : Function.Surjective part)
    (K : Type*) [Field K] :
    (B.map (Nat.cast : ℕ → K)).charpoly ∣ (adjMatrix D K).charpoly :=
  (h.matrixIsEquitablePartition K).charpoly_dvd hpart

/-- In an equitable partition `IsEquitablePartition D part B` on finite types, the `part x`-row
sum of `B` equals the outdegree `D.outDegree x`. -/
theorem IsEquitablePartition.sum_row_eq_outDegree {V ι : Type*} [Fintype V] [Fintype ι]
    {D : _root_.Digraph V} {part : V → ι} {B : Matrix ι ι ℕ}
    (h : IsEquitablePartition D part B) (x : V) :
    ∑ j : ι, B (part x) j = D.outDegree x := by
  classical
  have hentry : ∀ j : ι, B (part x) j =
      ∑ y ∈ Finset.univ.filter (fun y : V ↦ part y = j),
        if D.Adj x y then 1 else 0 := fun j ↦ by
    rw [← (isEquitablePartition_iff_filter_card.mp h) (part x) j x rfl, Finset.card_filter,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hadj : D.Adj x y <;> by_cases hp : part y = j <;> simp [hadj, hp]
  simp_rw [hentry]
  rw [Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset ι))
    (fun y _ ↦ Finset.mem_univ (part y)), ← Finset.card_filter, ← D.outDegree_eq_card_filter]

end EquitablePartitions

/-! ### 2. Automorphism Group Actions, Orbits, and Row/Column Orbit Matrices -/

section AutActionAndOrbitMatrices

/-- A group `G` acting on the vertex set `V` acts by digraph automorphisms on `D` if every
`g : G` preserves and reflects directed adjacency. -/
@[expose] def IsAutAction (G V : Type*) [Group G] [MulAction G V] (D : _root_.Digraph V) : Prop :=
  ∀ (g : G) (u v : V), D.Adj (g • u) (g • v) ↔ D.Adj u v

/-- Definitional unfolding of `PaperLib.Digraph.IsAutAction`. -/
lemma isAutAction_def (G V : Type*) [Group G] [MulAction G V] (D : _root_.Digraph V) :
    IsAutAction G V D = ∀ (g : G) (u v : V), D.Adj (g • u) (g • v) ↔ D.Adj u v := rfl

/-- Characterization of `PaperLib.Digraph.IsAutAction`. -/
@[grind =]
theorem isAutAction_iff (G V : Type*) [Group G] [MulAction G V] (D : _root_.Digraph V) :
    IsAutAction G V D ↔ ∀ (g : G) (u v : V), D.Adj (g • u) (g • v) ↔ D.Adj u v := .rfl

/-- An automorphism group action on `D` is also an automorphism group action on `D.reverse`. -/
theorem IsAutAction.reverse {G V : Type*} [Group G] [MulAction G V] {D : _root_.Digraph V}
    (h : IsAutAction G V D) : IsAutAction G V D.reverse :=
  fun g u v ↦ h g v u

/-- For an automorphism group action `IsAutAction G V D`, the out-neighborhood of `g • x` is
the `g`-image of the out-neighborhood of `x`. -/
theorem IsAutAction.outNeighborSet_smul {G V : Type*} [Group G] [MulAction G V]
    {D : _root_.Digraph V} (h : IsAutAction G V D) (g : G) (x : V) :
    D.outNeighborSet (g • x) = (g • ·) '' D.outNeighborSet x := by
  ext y
  refine ⟨fun hy ↦ ⟨g⁻¹ • y, (h g x (g⁻¹ • y)).mp (by simpa using hy), smul_inv_smul g y⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  exact (h g x z).mpr hz

/-- For an automorphism group action `IsAutAction G V D`, the in-neighborhood of `g • x` is
the `g`-image of the in-neighborhood of `x`. -/
theorem IsAutAction.inNeighborSet_smul {G V : Type*} [Group G] [MulAction G V]
    {D : _root_.Digraph V} (h : IsAutAction G V D) (g : G) (x : V) :
    D.inNeighborSet (g • x) = (g • ·) '' D.inNeighborSet x := by
  rw [← outNeighborSet_reverse, h.reverse.outNeighborSet_smul g x, outNeighborSet_reverse]

/-- The vertex subset of `V` corresponding to an orbit `ω : MulAction.orbitRel.Quotient G V`. -/
@[expose] def orbitSet (G V : Type*) [Group G] [MulAction G V]
    (ω : MulAction.orbitRel.Quotient G V) : Set V :=
  {x : V | Quotient.mk'' x = ω}

/-- Definitional unfolding of `PaperLib.Digraph.orbitSet`. -/
lemma orbitSet_def (G V : Type*) [Group G] [MulAction G V]
    (ω : MulAction.orbitRel.Quotient G V) :
    orbitSet G V ω = {x : V | Quotient.mk'' x = ω} := rfl

/-- Membership characterization for `PaperLib.Digraph.orbitSet`. -/
@[simp, grind =]
theorem mem_orbitSet_iff {G V : Type*} [Group G] [MulAction G V]
    {ω : MulAction.orbitRel.Quotient G V} {x : V} :
    x ∈ orbitSet G V ω ↔ Quotient.mk'' x = ω := .rfl

/-- Decidable membership in `PaperLib.Digraph.orbitSet` when orbit quotient equality is
decidable. -/
instance instDecidableMemOrbitSet {G V : Type*} [Group G] [MulAction G V]
    [DecidableEq (MulAction.orbitRel.Quotient G V)]
    (ω : MulAction.orbitRel.Quotient G V) :
    DecidablePred (· ∈ orbitSet G V ω) :=
  fun x ↦ decidable_of_iff (Quotient.mk'' x = ω) mem_orbitSet_iff.symm

/-- Every orbit `ω : MulAction.orbitRel.Quotient G V` is nonempty as a subset of `V`. -/
theorem orbitSet_nonempty (G V : Type*) [Group G] [MulAction G V]
    (ω : MulAction.orbitRel.Quotient G V) : (orbitSet G V ω).Nonempty := by
  induction ω using Quotient.inductionOn' with
  | h x => exact ⟨x, rfl⟩

/-- Every orbit under a group action on a finite type `V` has positive cardinality. -/
theorem ncard_orbitSet_pos (G V : Type*) [Group G] [MulAction G V] [Finite V]
    (ω : MulAction.orbitRel.Quotient G V) : 0 < (orbitSet G V ω).ncard :=
  (Set.ncard_pos (Set.toFinite _)).mpr (orbitSet_nonempty G V ω)

/-- Orbit membership is invariant under the group action. -/
theorem smul_mem_orbitSet_iff {G V : Type*} [Group G] [MulAction G V]
    (g : G) {ω : MulAction.orbitRel.Quotient G V} {x : V} :
    g • x ∈ orbitSet G V ω ↔ x ∈ orbitSet G V ω := by
  have hq : Quotient.mk'' (g • x) = Quotient.mk'' x :=
    Quotient.eq''.mpr (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)
  rw [mem_orbitSet_iff, mem_orbitSet_iff, hq]

/-- Any two vertices in the same orbit `orbitSet G V ω` are related by some group element. -/
theorem orbitSet_transitive {G V : Type*} [Group G] [MulAction G V]
    {ω : MulAction.orbitRel.Quotient G V} {x y : V}
    (hx : x ∈ orbitSet G V ω) (hy : y ∈ orbitSet G V ω) :
    ∃ g : G, g • x = y :=
  Quotient.eq''.mp ((mem_orbitSet_iff.mp hy).trans (mem_orbitSet_iff.mp hx).symm)

/-- The cardinalities of the orbits partition `Fintype.card V`. -/
theorem sum_ncard_orbitSet (G V : Type*) [Group G] [MulAction G V]
    [Fintype V] [Fintype (MulAction.orbitRel.Quotient G V)] :
    ∑ ω : MulAction.orbitRel.Quotient G V, (orbitSet G V ω).ncard = Fintype.card V := by
  classical
  have hcard : ∀ ω : MulAction.orbitRel.Quotient G V,
      (orbitSet G V ω).ncard =
        ∑ _x ∈ Finset.univ.filter (fun x : V ↦ Quotient.mk'' x = ω), (1 : ℕ) := fun ω ↦ by
    rw [Finset.sum_const, smul_eq_mul, mul_one, ← Set.ncard_coe_finset]
    congr 1; ext x; simp
  simp_rw [hcard]
  rw [Finset.sum_fiberwise_of_maps_to
    (t := (Finset.univ : Finset (MulAction.orbitRel.Quotient G V)))
    (fun x _ ↦ Finset.mem_univ (Quotient.mk'' x))]
  simp

/-- The row orbit matrix of a digraph `D` under an action of `G` on `V`, whose `(ω₁, ω₂)`
entry counts out-neighbors in `orbitSet G V ω₂` from a chosen representative of `ω₁`. -/
@[expose] noncomputable def rowOrbitMatrix (G : Type*) {V : Type*} [Group G] [MulAction G V]
    (D : _root_.Digraph V) :
    Matrix (MulAction.orbitRel.Quotient G V) (MulAction.orbitRel.Quotient G V) ℕ :=
  Matrix.of fun ω₁ ω₂ ↦
    (D.outNeighborSet (orbitSet_nonempty G V ω₁).some ∩ orbitSet G V ω₂).ncard

/-- Definitional unfolding of `PaperLib.Digraph.rowOrbitMatrix`. -/
lemma rowOrbitMatrix_def (G : Type*) {V : Type*} [Group G] [MulAction G V]
    (D : _root_.Digraph V) :
    rowOrbitMatrix G D = Matrix.of fun ω₁ ω₂ ↦
      (D.outNeighborSet (orbitSet_nonempty G V ω₁).some ∩ orbitSet G V ω₂).ncard := rfl

/-- Entrywise unfolding of `PaperLib.Digraph.rowOrbitMatrix` using the canonical `.some`
representative. -/
@[simp, grind =]
theorem rowOrbitMatrix_apply_some (G : Type*) {V : Type*} [Group G] [MulAction G V]
    (D : _root_.Digraph V) (ω₁ ω₂ : MulAction.orbitRel.Quotient G V) :
    rowOrbitMatrix G D ω₁ ω₂ =
      (D.outNeighborSet (orbitSet_nonempty G V ω₁).some ∩ orbitSet G V ω₂).ncard := rfl

/-- The column orbit matrix of a digraph `D` under an action of `G` on `V`, whose `(ω₁, ω₂)`
entry counts in-neighbors in `orbitSet G V ω₁` of a chosen representative of `ω₂`. -/
@[expose] noncomputable def colOrbitMatrix (G : Type*) {V : Type*} [Group G] [MulAction G V]
    (D : _root_.Digraph V) :
    Matrix (MulAction.orbitRel.Quotient G V) (MulAction.orbitRel.Quotient G V) ℕ :=
  Matrix.of fun ω₁ ω₂ ↦
    (D.inNeighborSet (orbitSet_nonempty G V ω₂).some ∩ orbitSet G V ω₁).ncard

/-- Definitional unfolding of `PaperLib.Digraph.colOrbitMatrix`. -/
lemma colOrbitMatrix_def (G : Type*) {V : Type*} [Group G] [MulAction G V]
    (D : _root_.Digraph V) :
    colOrbitMatrix G D = Matrix.of fun ω₁ ω₂ ↦
      (D.inNeighborSet (orbitSet_nonempty G V ω₂).some ∩ orbitSet G V ω₁).ncard := rfl

/-- Entrywise unfolding of `PaperLib.Digraph.colOrbitMatrix` using the canonical `.some`
representative. -/
@[simp, grind =]
theorem colOrbitMatrix_apply_some (G : Type*) {V : Type*} [Group G] [MulAction G V]
    (D : _root_.Digraph V) (ω₁ ω₂ : MulAction.orbitRel.Quotient G V) :
    colOrbitMatrix G D ω₁ ω₂ =
      (D.inNeighborSet (orbitSet_nonempty G V ω₂).some ∩ orbitSet G V ω₁).ncard := rfl

/-- Representative independence of `PaperLib.Digraph.rowOrbitMatrix`: for an automorphism group
action `IsAutAction G V D` and any vertex `x ∈ orbitSet G V ω₁`, `rowOrbitMatrix G D ω₁ ω₂` equals
`(D.outNeighborSet x ∩ orbitSet G V ω₂).ncard`. -/
theorem IsAutAction.rowOrbitMatrix_apply {G V : Type*} [Group G] [MulAction G V]
    {D : _root_.Digraph V} (h : IsAutAction G V D) {ω₁ : MulAction.orbitRel.Quotient G V} {x : V}
    (hx : x ∈ orbitSet G V ω₁) (ω₂ : MulAction.orbitRel.Quotient G V) :
    rowOrbitMatrix G D ω₁ ω₂ = (D.outNeighborSet x ∩ orbitSet G V ω₂).ncard := by
  obtain ⟨g, hg⟩ := orbitSet_transitive (orbitSet_nonempty G V ω₁).some_mem hx
  rw [rowOrbitMatrix_apply_some, ← hg, h.outNeighborSet_smul]
  have himg : (g • ·) '' (D.outNeighborSet (orbitSet_nonempty G V ω₁).some ∩ orbitSet G V ω₂) =
      ((g • ·) '' D.outNeighborSet (orbitSet_nonempty G V ω₁).some) ∩ orbitSet G V ω₂ := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      exact ⟨⟨z, hz1, rfl⟩, (smul_mem_orbitSet_iff g).mpr hz2⟩
    · rintro ⟨⟨z, hz1, rfl⟩, hy2⟩
      exact ⟨z, ⟨hz1, (smul_mem_orbitSet_iff g).mp hy2⟩, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ (MulAction.injective g)]

/-- Representative independence of `PaperLib.Digraph.colOrbitMatrix`: for an automorphism group
action `IsAutAction G V D` and any vertex `y ∈ orbitSet G V ω₂`, `colOrbitMatrix G D ω₁ ω₂` equals
`(D.inNeighborSet y ∩ orbitSet G V ω₁).ncard`. -/
theorem IsAutAction.colOrbitMatrix_apply {G V : Type*} [Group G] [MulAction G V]
    {D : _root_.Digraph V} (h : IsAutAction G V D) (ω₁ : MulAction.orbitRel.Quotient G V)
    {ω₂ : MulAction.orbitRel.Quotient G V} {y : V} (hy : y ∈ orbitSet G V ω₂) :
    colOrbitMatrix G D ω₁ ω₂ = (D.inNeighborSet y ∩ orbitSet G V ω₁).ncard := by
  have heq : colOrbitMatrix G D ω₁ ω₂ = rowOrbitMatrix G D.reverse ω₂ ω₁ := rfl
  rw [heq, h.reverse.rowOrbitMatrix_apply hy ω₁, outNeighborSet_reverse]

/-- For an automorphism group action `IsAutAction G V D`, the column orbit matrix of `D` equals
the transpose of the row orbit matrix of `D.reverse`. -/
theorem IsAutAction.colOrbitMatrix_eq_rowOrbitMatrix_reverse {G V : Type*}
    [Group G] [MulAction G V] {D : _root_.Digraph V} (h : IsAutAction G V D) :
    colOrbitMatrix G D = (rowOrbitMatrix G D.reverse)ᵀ := by
  ext ω₁ ω₂
  have hy := (orbitSet_nonempty G V ω₂).some_mem
  rw [Matrix.transpose_apply, h.colOrbitMatrix_apply ω₁ hy, h.reverse.rowOrbitMatrix_apply hy ω₁,
    outNeighborSet_reverse]

/-- The orbit quotient map `Quotient.mk''` is an equitable partition of `D` with quotient
matrix `rowOrbitMatrix G D` for any automorphism group action `IsAutAction G V D`. -/
theorem IsAutAction.isEquitablePartition_rowOrbitMatrix {G V : Type*} [Group G] [MulAction G V]
    {D : _root_.Digraph V} (h : IsAutAction G V D) :
    IsEquitablePartition D (Quotient.mk'' : V → MulAction.orbitRel.Quotient G V)
      (rowOrbitMatrix G D) := by
  intro ω₁ ω₂ x hx
  exact (h.rowOrbitMatrix_apply ((mem_orbitSet_iff).mpr hx) ω₂).symm

/-- For an automorphism group action `IsAutAction G V D` on a finite vertex set `V`, the
characteristic polynomial of `rowOrbitMatrix G D` divides that of `adjMatrix D K` over any field
`K`. -/
theorem IsAutAction.charpoly_rowOrbitMatrix_dvd {G V : Type*} [Group G] [MulAction G V]
    [Fintype V] [DecidableEq V] [Fintype (MulAction.orbitRel.Quotient G V)]
    [DecidableEq (MulAction.orbitRel.Quotient G V)]
    {D : _root_.Digraph V} (h : IsAutAction G V D) (K : Type*) [Field K] :
    ((rowOrbitMatrix G D).map (Nat.cast : ℕ → K)).charpoly ∣ (adjMatrix D K).charpoly :=
  h.isEquitablePartition_rowOrbitMatrix.charpoly_dvd_adjMatrix Quotient.mk''_surjective K

/-- **Fundamental orbit-matrix reciprocity**: for any automorphism group action `IsAutAction G V D`
on a finite vertex type `V` and any orbits `ω₁, ω₂`,
`|orbitSet G V ω₁| * rowOrbitMatrix G D ω₁ ω₂ = |orbitSet G V ω₂| * colOrbitMatrix G D ω₁ ω₂`. -/
theorem IsAutAction.ncard_orbitSet_mul_rowOrbitMatrix {G V : Type*} [Group G] [MulAction G V]
    [Finite V] {D : _root_.Digraph V} (h : IsAutAction G V D)
    (ω₁ ω₂ : MulAction.orbitRel.Quotient G V) :
    (orbitSet G V ω₁).ncard * rowOrbitMatrix G D ω₁ ω₂ =
      (orbitSet G V ω₂).ncard * colOrbitMatrix G D ω₁ ω₂ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let B₁ : Finset V := Finset.univ.filter fun u : V ↦ u ∈ orbitSet G V ω₁
  let B₂ : Finset V := Finset.univ.filter fun v : V ↦ v ∈ orbitSet G V ω₂
  have hB₁_set : (B₁ : Set V) = orbitSet G V ω₁ := by ext u; simp [B₁]
  have hB₂_set : (B₂ : Set V) = orbitSet G V ω₂ := by ext v; simp [B₂]
  have hB₁_card : B₁.card = (orbitSet G V ω₁).ncard := by
    rw [← Set.ncard_coe_finset, hB₁_set]
  have hB₂_card : B₂.card = (orbitSet G V ω₂).ncard := by
    rw [← Set.ncard_coe_finset, hB₂_set]
  have hrow_sum : ∀ u ∈ B₁,
      ∑ v ∈ B₂, adjMatrix D ℕ u v = rowOrbitMatrix G D ω₁ ω₂ := fun u hu ↦ by
    have hu' : u ∈ orbitSet G V ω₁ := (Finset.mem_filter.mp hu).2
    rw [h.rowOrbitMatrix_apply hu' ω₂, ← hB₂_set]
    exact (ncard_outNeighbor_inter_finset_eq_sum D u B₂).symm
  have hcol_sum : ∀ v ∈ B₂,
      ∑ u ∈ B₁, adjMatrix D ℕ u v = colOrbitMatrix G D ω₁ ω₂ := fun v hv ↦ by
    have hv' : v ∈ orbitSet G V ω₂ := (Finset.mem_filter.mp hv).2
    rw [h.colOrbitMatrix_apply ω₁ hv', ← hB₁_set]
    exact (ncard_inNeighbor_inter_finset_eq_sum D v B₁).symm
  have h1 : #(D.interedges B₁ B₂) = (orbitSet G V ω₁).ncard * rowOrbitMatrix G D ω₁ ω₂ := by
    rw [D.card_interedges_eq_sum B₁ B₂, Finset.sum_congr rfl hrow_sum, Finset.sum_const,
      smul_eq_mul, hB₁_card]
  have h2 : #(D.interedges B₁ B₂) = (orbitSet G V ω₂).ncard * colOrbitMatrix G D ω₁ ω₂ := by
    have hcomm : (∑ u ∈ B₁, ∑ v ∈ B₂, adjMatrix D ℕ u v) =
        ∑ v ∈ B₂, ∑ u ∈ B₁, adjMatrix D ℕ u v := Finset.sum_comm
    rw [D.card_interedges_eq_sum B₁ B₂, hcomm, Finset.sum_congr rfl hcol_sum,
      Finset.sum_const, smul_eq_mul, hB₂_card]
  exact h1.symm.trans h2

/-- Field-division form of orbit-matrix reciprocity over any characteristic-zero field `K`:
`colOrbitMatrix G D ω₁ ω₂ = (|ω₁| / |ω₂|) * rowOrbitMatrix G D ω₁ ω₂`. -/
theorem IsAutAction.colOrbitMatrix_eq_div {G V : Type*} [Group G] [MulAction G V]
    [Finite V] {D : Digraph V} (h : IsAutAction G V D)
    (ω₁ ω₂ : MulAction.orbitRel.Quotient G V) (K : Type*) [Field K] [CharZero K] :
    (colOrbitMatrix G D ω₁ ω₂ : K) =
      ((orbitSet G V ω₁).ncard : K) / (orbitSet G V ω₂).ncard * rowOrbitMatrix G D ω₁ ω₂ := by
  have hmul := congrArg (Nat.cast (R := K)) (h.ncard_orbitSet_mul_rowOrbitMatrix ω₁ ω₂)
  have hpos : ((orbitSet G V ω₂).ncard : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ncard_orbitSet_pos G V ω₂).ne'
  push_cast at hmul
  rw [div_mul_eq_mul_div, eq_div_iff hpos, mul_comm]
  exact hmul.symm

end AutActionAndOrbitMatrices

/-! ### 3. DSRG Orbit-Matrix Equations and Abstract Orbit-Matrix Predicates -/

section DSRGOrbitMatrixEquations

/-- For an automorphism group action `IsAutAction G V D` on a finite vertex type `V`, the
`(ω₁, ω₃)` entry of `(rowOrbitMatrix G D)^2` sums the directed `2`-walk counts from any fixed
vertex `x ∈ orbitSet G V ω₁` to all vertices `y ∈ orbitSet G V ω₃`. -/
theorem IsAutAction.sum_rowOrbitMatrix_mul_rowOrbitMatrix {G V : Type*} [Group G] [MulAction G V]
    [Fintype V] [Fintype (MulAction.orbitRel.Quotient G V)]
    [DecidableEq (MulAction.orbitRel.Quotient G V)]
    {D : _root_.Digraph V} (h : IsAutAction G V D) {ω₁ : MulAction.orbitRel.Quotient G V} {x : V}
    (hx : x ∈ orbitSet G V ω₁) (ω₃ : MulAction.orbitRel.Quotient G V) :
    ∑ ω₂ : MulAction.orbitRel.Quotient G V,
        rowOrbitMatrix G D ω₁ ω₂ * rowOrbitMatrix G D ω₂ ω₃ =
      ∑ y ∈ Finset.univ.filter (fun y : V ↦ y ∈ orbitSet G V ω₃),
        (D.outNeighborSet x ∩ D.inNeighborSet y).ncard := by
  classical
  let F : MulAction.orbitRel.Quotient G V → Finset V := fun ω' ↦
    Finset.univ.filter fun v : V ↦ v ∈ orbitSet G V ω'
  have hF_set : ∀ ω', orbitSet G V ω' = (F ω' : Set V) := fun ω' ↦ by
    ext v; simp [F]
  have hentry : ∀ (ω : MulAction.orbitRel.Quotient G V) {u : V}, u ∈ orbitSet G V ω →
      ∀ ω', rowOrbitMatrix G D ω ω' = ∑ v ∈ F ω', adjMatrix D ℕ u v := fun ω u hu ω' ↦ by
    rw [h.rowOrbitMatrix_apply hu ω', hF_set ω']
    exact ncard_outNeighbor_inter_finset_eq_sum D u (F ω')
  calc ∑ ω₂ : MulAction.orbitRel.Quotient G V,
          rowOrbitMatrix G D ω₁ ω₂ * rowOrbitMatrix G D ω₂ ω₃
      = ∑ ω₂ : MulAction.orbitRel.Quotient G V,
          (∑ z ∈ F ω₂, adjMatrix D ℕ x z) * rowOrbitMatrix G D ω₂ ω₃ :=
          Finset.sum_congr rfl fun ω₂ _ ↦ by rw [hentry ω₁ hx ω₂]
    _ = ∑ ω₂ : MulAction.orbitRel.Quotient G V,
          ∑ z ∈ F ω₂, adjMatrix D ℕ x z * ∑ y ∈ F ω₃, adjMatrix D ℕ z y :=
          Finset.sum_congr rfl fun ω₂ _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun z hz ↦ by
              rw [hentry ω₂ (Finset.mem_filter.mp hz).2 ω₃]
    _ = ∑ z : V, adjMatrix D ℕ x z * ∑ y ∈ F ω₃, adjMatrix D ℕ z y := by
          have hfib : ∀ ω₂ : MulAction.orbitRel.Quotient G V,
              F ω₂ = Finset.univ.filter (fun z : V ↦ Quotient.mk'' z = ω₂) := fun ω₂ ↦ by
            ext z; simp [F]
          simp_rw [hfib]
          exact Finset.sum_fiberwise_of_maps_to
            (t := (Finset.univ : Finset (MulAction.orbitRel.Quotient G V)))
            (fun z _ ↦ Finset.mem_univ (Quotient.mk'' z)) _
    _ = ∑ y ∈ F ω₃, ∑ z : V, adjMatrix D ℕ x z * adjMatrix D ℕ z y := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ y ∈ F ω₃, (D.outNeighborSet x ∩ D.inNeighborSet y).ncard :=
          Finset.sum_congr rfl fun y _ ↦ by
            have hmul : (∑ z : V, adjMatrix D ℕ x z * adjMatrix D ℕ z y) =
                (adjMatrix D ℕ * adjMatrix D ℕ) x y := Matrix.mul_apply.symm
            rw [hmul, adjMatrix_mul_adjMatrix_apply, Nat.cast_id]

/-- Quadratic orbit-matrix equation for the row orbit matrix of a `(v, k, t, l, μ)`-DSRG
over `ℤ`. -/
theorem IsDSRGWith.sum_rowOrbitMatrix_mul_rowOrbitMatrix {G V : Type*} [Group G] [MulAction G V]
    [Fintype V] [Fintype (MulAction.orbitRel.Quotient G V)]
    [DecidableEq (MulAction.orbitRel.Quotient G V)]
    {D : _root_.Digraph V} {v k t l μ : ℕ} (hD : IsDSRGWith D v k t l μ) (hG : IsAutAction G V D)
    (ω₁ ω₃ : MulAction.orbitRel.Quotient G V) :
    ∑ ω₂ : MulAction.orbitRel.Quotient G V,
        (rowOrbitMatrix G D ω₁ ω₂ : ℤ) * rowOrbitMatrix G D ω₂ ω₃ =
      ((t : ℤ) - μ) * (if ω₁ = ω₃ then 1 else 0) +
        ((l : ℤ) - μ) * rowOrbitMatrix G D ω₁ ω₃ +
        (μ : ℤ) * (orbitSet G V ω₃).ncard := by
  classical
  let x := (orbitSet_nonempty G V ω₁).some
  have hx : x ∈ orbitSet G V ω₁ := (orbitSet_nonempty G V ω₁).some_mem
  have h2walk := congrArg (Nat.cast (R := ℤ))
    (hG.sum_rowOrbitMatrix_mul_rowOrbitMatrix hx ω₃)
  push_cast at h2walk
  rw [h2walk]
  let F₃ := Finset.univ.filter (fun y : V ↦ y ∈ orbitSet G V ω₃)
  have hsq : ∀ y : V,
      ((D.outNeighborSet x ∩ D.inNeighborSet y).ncard : ℤ) =
        ((t : ℤ) - μ) * (if x = y then 1 else 0) +
          ((l : ℤ) - μ) * adjMatrix D ℤ x y + (μ : ℤ) := fun y ↦ by
    have hmat := congr_fun (congr_fun (hD.adjMatrix_sq_eq_add_allOnes ℤ) x) y
    rw [adjMatrix_mul_adjMatrix_apply] at hmat
    simpa only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      AssociationScheme.allOnes_apply, smul_eq_mul, mul_one] using hmat
  have hsum_eq :
      ∑ y ∈ F₃, ((D.outNeighborSet x ∩ D.inNeighborSet y).ncard : ℤ) =
        ((t : ℤ) - μ) * (∑ y ∈ F₃, if x = y then (1 : ℤ) else 0) +
          ((l : ℤ) - μ) * (∑ y ∈ F₃, adjMatrix D ℤ x y) +
          (μ : ℤ) * (F₃.card : ℤ) := by
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      mul_comm (F₃.card : ℤ) (μ : ℤ)]
  have hdiag : (∑ y ∈ F₃, if x = y then (1 : ℤ) else 0) = if ω₁ = ω₃ then 1 else 0 := by
    have hxF : x ∈ F₃ ↔ ω₁ = ω₃ := by
      simp [F₃, (mem_orbitSet_iff).mp hx]
    by_cases h13 : ω₁ = ω₃
    · have hxmem : x ∈ F₃ := hxF.mpr h13
      rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [Ne.symm hyx])
        (fun hnx ↦ absurd hxmem hnx)]
      simp [h13]
    · have hxnot : x ∉ F₃ := mt hxF.mp h13
      have hzero : ∑ y ∈ F₃, (if x = y then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          have hne : x ≠ y := fun heq ↦ hxnot (heq ▸ hy)
          simp [hne]
      simp [h13, hzero]
  have hF₃_set : orbitSet G V ω₃ = (F₃ : Set V) := by ext y; simp [F₃]
  have hadj : ∑ y ∈ F₃, adjMatrix D ℤ x y = (rowOrbitMatrix G D ω₁ ω₃ : ℤ) := by
    have hnat := congrArg (Nat.cast (R := ℤ)) (ncard_outNeighbor_inter_finset_eq_sum D x F₃)
    push_cast at hnat
    rw [hG.rowOrbitMatrix_apply hx ω₃, hF₃_set, hnat]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact (natCast_adjMatrix_apply D x y).symm
  have hcard : (F₃.card : ℤ) = ((orbitSet G V ω₃).ncard : ℤ) := by
    congr 1; rw [hF₃_set, Set.ncard_coe_finset]
  rw [hsum_eq, hdiag, hadj, hcard]

/-- Quadratic orbit-matrix equation for the column orbit matrix of a `(v, k, t, l, μ)`-DSRG
over `ℤ`. -/
theorem IsDSRGWith.sum_colOrbitMatrix_mul_colOrbitMatrix {G V : Type*} [Group G] [MulAction G V]
    [Fintype V] [Fintype (MulAction.orbitRel.Quotient G V)]
    [DecidableEq (MulAction.orbitRel.Quotient G V)]
    {D : _root_.Digraph V} {v k t l μ : ℕ} (hD : IsDSRGWith D v k t l μ) (hG : IsAutAction G V D)
    (ω₁ ω₃ : MulAction.orbitRel.Quotient G V) :
    ∑ ω₂ : MulAction.orbitRel.Quotient G V,
        (colOrbitMatrix G D ω₁ ω₂ : ℤ) * colOrbitMatrix G D ω₂ ω₃ =
      ((t : ℤ) - μ) * (if ω₁ = ω₃ then 1 else 0) +
        ((l : ℤ) - μ) * colOrbitMatrix G D ω₁ ω₃ +
        (μ : ℤ) * (orbitSet G V ω₁).ncard := by
  have hrev := hD.reverse.sum_rowOrbitMatrix_mul_rowOrbitMatrix hG.reverse ω₃ ω₁
  rw [hG.colOrbitMatrix_eq_rowOrbitMatrix_reverse]
  simp only [Matrix.transpose_apply]
  have hmul :
      ∑ ω₂ : MulAction.orbitRel.Quotient G V,
          (rowOrbitMatrix G D.reverse ω₂ ω₁ : ℤ) * rowOrbitMatrix G D.reverse ω₃ ω₂ =
        ∑ ω₂ : MulAction.orbitRel.Quotient G V,
          (rowOrbitMatrix G D.reverse ω₃ ω₂ : ℤ) * rowOrbitMatrix G D.reverse ω₂ ω₁ :=
    Finset.sum_congr rfl fun ω₂ _ ↦ mul_comm _ _
  rw [hmul, hrev]
  have heq : (if ω₃ = ω₁ then (1 : ℤ) else 0) = if ω₁ = ω₃ then 1 else 0 := by
    by_cases h13 : ω₁ = ω₃ <;> simp [h13, eq_comm]
  rw [heq]

/-- A matrix `R : Matrix ι ι ℕ` is a row orbit matrix of a `(v, k, t, l, μ)`-DSRG with respect
to orbit sizes `n : ι → ℕ` if every `n i > 0`, `∑ i, n i = v`, every row sum of `R` equals `k`,
every `n`-weighted column sum satisfies `∑ i, n i * R i j = n j * k`, and `R` satisfies the
quadratic DSRG orbit equation in `ℤ`. -/
@[expose] def IsRowOrbitMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℕ) (n : ι → ℕ) (v k t l μ : ℕ) : Prop :=
  (∀ i, 0 < n i) ∧
    ∑ i, n i = v ∧
    (∀ i, ∑ j, R i j = k) ∧
    (∀ j, ∑ i, n i * R i j = n j * k) ∧
    ∀ i m, ∑ j, (R i j : ℤ) * R j m =
      ((t : ℤ) - μ) * (if i = m then 1 else 0) + ((l : ℤ) - μ) * R i m + (μ : ℤ) * n m

/-- Definitional unfolding of `PaperLib.Digraph.IsRowOrbitMatrix`. -/
lemma isRowOrbitMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℕ) (n : ι → ℕ) (v k t l μ : ℕ) :
    IsRowOrbitMatrix R n v k t l μ =
      ((∀ i, 0 < n i) ∧
        ∑ i, n i = v ∧
        (∀ i, ∑ j, R i j = k) ∧
        (∀ j, ∑ i, n i * R i j = n j * k) ∧
        ∀ i m, ∑ j, (R i j : ℤ) * R j m =
          ((t : ℤ) - μ) * (if i = m then 1 else 0) + ((l : ℤ) - μ) * R i m + (μ : ℤ) * n m) :=
  rfl

/-- Characterization of `PaperLib.Digraph.IsRowOrbitMatrix`. -/
@[grind =]
theorem isRowOrbitMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℕ) (n : ι → ℕ) (v k t l μ : ℕ) :
    IsRowOrbitMatrix R n v k t l μ ↔
      (∀ i, 0 < n i) ∧
        ∑ i, n i = v ∧
        (∀ i, ∑ j, R i j = k) ∧
        (∀ j, ∑ i, n i * R i j = n j * k) ∧
        ∀ i m, ∑ j, (R i j : ℤ) * R j m =
          ((t : ℤ) - μ) * (if i = m then 1 else 0) + ((l : ℤ) - μ) * R i m + (μ : ℤ) * n m :=
  .rfl

/-- Field-division characterization of `PaperLib.Digraph.IsRowOrbitMatrix` over any
characteristic-zero field `K`, replacing the integer weighted column sum condition with
`∑ i, ((n i : K) / n j) * R i j = k`. -/
theorem isRowOrbitMatrix_iff_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℕ) (n : ι → ℕ) (v k t l μ : ℕ) (K : Type*) [Field K] [CharZero K] :
    IsRowOrbitMatrix R n v k t l μ ↔
      (∀ i, 0 < n i) ∧
        ∑ i, n i = v ∧
        (∀ i, ∑ j, R i j = k) ∧
        (∀ j, ∑ i, ((n i : K) / n j) * R i j = k) ∧
        ∀ i m, ∑ j, (R i j : ℤ) * R j m =
          ((t : ℤ) - μ) * (if i = m then 1 else 0) + ((l : ℤ) - μ) * R i m + (μ : ℤ) * n m := by
  rw [isRowOrbitMatrix_iff]
  refine and_congr_right fun hn ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ forall_congr' fun j ↦ ?_
  have hnj : (n j : K) ≠ 0 := Nat.cast_ne_zero.mpr (hn j).ne'
  have hsum : ∑ i, ((n i : K) / n j) * R i j = (∑ i, (n i : K) * R i j) / n j := by
    simp_rw [div_mul_eq_mul_div, Finset.sum_div]
  rw [hsum, div_eq_iff hnj, mul_comm (k : K) (n j : K)]
  exact_mod_cast Iff.rfl

/-- A matrix `C : Matrix ι ι ℕ` is a column orbit matrix of a `(v, k, t, l, μ)`-DSRG with
respect to orbit sizes `n : ι → ℕ` if every `n i > 0`, `∑ i, n i = v`, every column sum of `C`
equals `k`, every `n`-weighted row sum satisfies `∑ j, n j * C i j = n i * k`, and `C` satisfies
the quadratic DSRG orbit equation in `ℤ`. -/
@[expose] def IsColOrbitMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℕ) (n : ι → ℕ) (v k t l μ : ℕ) : Prop :=
  (∀ i, 0 < n i) ∧
    ∑ i, n i = v ∧
    (∀ j, ∑ i, C i j = k) ∧
    (∀ i, ∑ j, n j * C i j = n i * k) ∧
    ∀ i m, ∑ j, (C i j : ℤ) * C j m =
      ((t : ℤ) - μ) * (if i = m then 1 else 0) + ((l : ℤ) - μ) * C i m + (μ : ℤ) * n i

/-- Definitional unfolding of `PaperLib.Digraph.IsColOrbitMatrix`. -/
lemma isColOrbitMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℕ) (n : ι → ℕ) (v k t l μ : ℕ) :
    IsColOrbitMatrix C n v k t l μ =
      ((∀ i, 0 < n i) ∧
        ∑ i, n i = v ∧
        (∀ j, ∑ i, C i j = k) ∧
        (∀ i, ∑ j, n j * C i j = n i * k) ∧
        ∀ i m, ∑ j, (C i j : ℤ) * C j m =
          ((t : ℤ) - μ) * (if i = m then 1 else 0) + ((l : ℤ) - μ) * C i m + (μ : ℤ) * n i) :=
  rfl

/-- Characterization of `PaperLib.Digraph.IsColOrbitMatrix`. -/
@[grind =]
theorem isColOrbitMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℕ) (n : ι → ℕ) (v k t l μ : ℕ) :
    IsColOrbitMatrix C n v k t l μ ↔
      (∀ i, 0 < n i) ∧
        ∑ i, n i = v ∧
        (∀ j, ∑ i, C i j = k) ∧
        (∀ i, ∑ j, n j * C i j = n i * k) ∧
        ∀ i m, ∑ j, (C i j : ℤ) * C j m =
          ((t : ℤ) - μ) * (if i = m then 1 else 0) + ((l : ℤ) - μ) * C i m + (μ : ℤ) * n i :=
  .rfl

/-- Field-division characterization of `PaperLib.Digraph.IsColOrbitMatrix` over any
characteristic-zero field `K`, replacing the integer weighted row sum condition with
`∑ j, ((n j : K) / n i) * C i j = k`. -/
theorem isColOrbitMatrix_iff_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℕ) (n : ι → ℕ) (v k t l μ : ℕ) (K : Type*) [Field K] [CharZero K] :
    IsColOrbitMatrix C n v k t l μ ↔
      (∀ i, 0 < n i) ∧
        ∑ i, n i = v ∧
        (∀ j, ∑ i, C i j = k) ∧
        (∀ i, ∑ j, ((n j : K) / n i) * C i j = k) ∧
        ∀ i m, ∑ j, (C i j : ℤ) * C j m =
          ((t : ℤ) - μ) * (if i = m then 1 else 0) + ((l : ℤ) - μ) * C i m + (μ : ℤ) * n i := by
  rw [isColOrbitMatrix_iff]
  refine and_congr_right fun hn ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  have hni : (n i : K) ≠ 0 := Nat.cast_ne_zero.mpr (hn i).ne'
  have hsum : ∑ j, ((n j : K) / n i) * C i j = (∑ j, (n j : K) * C i j) / n i := by
    simp_rw [div_mul_eq_mul_div, Finset.sum_div]
  rw [hsum, div_eq_iff hni, mul_comm (k : K) (n i : K)]
  exact_mod_cast Iff.rfl

/-- Reciprocity equivalence between row orbit matrices and column orbit matrices: if
`n i * R i j = n j * C i j` for all `i, j`, then `IsRowOrbitMatrix R n v k t l μ` holds if and
only if `IsColOrbitMatrix C n v k t l μ`. -/
theorem isRowOrbitMatrix_iff_isColOrbitMatrix_of_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R C : Matrix ι ι ℕ} {n : ι → ℕ} {v k t l μ : ℕ}
    (hmul : ∀ i j, n i * R i j = n j * C i j) :
    IsRowOrbitMatrix R n v k t l μ ↔ IsColOrbitMatrix C n v k t l μ := by
  rw [isRowOrbitMatrix_iff, isColOrbitMatrix_iff]
  have hmulZ : ∀ i j, (n i : ℤ) * (R i j : ℤ) = (n j : ℤ) * (C i j : ℤ) := fun i j ↦ by
    exact_mod_cast hmul i j
  constructor
  · rintro ⟨hn, hv, hrowR, hcolR, hquadR⟩
    refine ⟨hn, hv, fun j ↦ ?_, fun i ↦ ?_, fun i m ↦ ?_⟩
    · apply Nat.eq_of_mul_eq_mul_left (hn j)
      rw [Finset.mul_sum]
      calc ∑ i, n j * C i j = ∑ i, n i * R i j := Finset.sum_congr rfl fun i _ ↦ (hmul i j).symm
        _ = n j * k := hcolR j
    · calc ∑ j, n j * C i j = ∑ j, n i * R i j := Finset.sum_congr rfl fun j _ ↦ (hmul i j).symm
        _ = n i * ∑ j, R i j := (Finset.mul_sum _ _ _).symm
        _ = n i * k := by rw [hrowR i]
    · have hnm : (n m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (hn m).ne'
      apply mul_left_cancel₀ hnm
      have hlhs :
          (n m : ℤ) * ∑ j, (C i j : ℤ) * C j m =
            (n i : ℤ) * ∑ j, (R i j : ℤ) * R j m := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc (n m : ℤ) * ((C i j : ℤ) * C j m)
            = (C i j : ℤ) * ((n m : ℤ) * C j m) := by ring
          _ = (C i j : ℤ) * ((n j : ℤ) * R j m) := by rw [hmulZ j m]
          _ = ((n j : ℤ) * C i j) * R j m := by ring
          _ = ((n i : ℤ) * R i j) * R j m := by rw [hmulZ i j]
          _ = (n i : ℤ) * ((R i j : ℤ) * R j m) := by ring
      have hdiag :
          (n m : ℤ) * (if i = m then 1 else 0) = (n i : ℤ) * (if i = m then 1 else 0) := by
        split_ifs with him <;> simp [him]
      calc (n m : ℤ) * ∑ j, (C i j : ℤ) * C j m
          = (n i : ℤ) * ∑ j, (R i j : ℤ) * R j m := hlhs
        _ = ((t : ℤ) - μ) * ((n i : ℤ) * (if i = m then 1 else 0)) +
              ((l : ℤ) - μ) * ((n i : ℤ) * (R i m : ℤ)) +
              (μ : ℤ) * (n m : ℤ) * (n i : ℤ) := by rw [hquadR i m]; ring
        _ = ((t : ℤ) - μ) * ((n m : ℤ) * (if i = m then 1 else 0)) +
              ((l : ℤ) - μ) * ((n m : ℤ) * (C i m : ℤ)) +
              (μ : ℤ) * (n m : ℤ) * (n i : ℤ) := by rw [hdiag, hmulZ i m]
        _ = (n m : ℤ) * (((t : ℤ) - μ) * (if i = m then 1 else 0) +
              ((l : ℤ) - μ) * (C i m : ℤ) + (μ : ℤ) * (n i : ℤ)) := by ring
  · rintro ⟨hn, hv, hcolC, hrowC, hquadC⟩
    refine ⟨hn, hv, fun i ↦ ?_, fun j ↦ ?_, fun i m ↦ ?_⟩
    · apply Nat.eq_of_mul_eq_mul_left (hn i)
      rw [Finset.mul_sum]
      calc ∑ j, n i * R i j = ∑ j, n j * C i j := Finset.sum_congr rfl fun j _ ↦ hmul i j
        _ = n i * k := hrowC i
    · calc ∑ i, n i * R i j = ∑ i, n j * C i j := Finset.sum_congr rfl fun i _ ↦ hmul i j
        _ = n j * ∑ i, C i j := (Finset.mul_sum _ _ _).symm
        _ = n j * k := by rw [hcolC j]
    · have hni : (n i : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (hn i).ne'
      apply mul_left_cancel₀ hni
      have hlhs :
          (n i : ℤ) * ∑ j, (R i j : ℤ) * R j m =
            (n m : ℤ) * ∑ j, (C i j : ℤ) * C j m := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc (n i : ℤ) * ((R i j : ℤ) * R j m)
            = ((n i : ℤ) * R i j) * R j m := by ring
          _ = ((n j : ℤ) * C i j) * R j m := by rw [hmulZ i j]
          _ = (C i j : ℤ) * ((n j : ℤ) * R j m) := by ring
          _ = (C i j : ℤ) * ((n m : ℤ) * C j m) := by rw [hmulZ j m]
          _ = (n m : ℤ) * ((C i j : ℤ) * C j m) := by ring
      have hdiag :
          (n i : ℤ) * (if i = m then 1 else 0) = (n m : ℤ) * (if i = m then 1 else 0) := by
        split_ifs with him <;> simp [him]
      calc (n i : ℤ) * ∑ j, (R i j : ℤ) * R j m
          = (n m : ℤ) * ∑ j, (C i j : ℤ) * C j m := hlhs
        _ = ((t : ℤ) - μ) * ((n m : ℤ) * (if i = m then 1 else 0)) +
              ((l : ℤ) - μ) * ((n m : ℤ) * (C i m : ℤ)) +
              (μ : ℤ) * (n i : ℤ) * (n m : ℤ) := by rw [hquadC i m]; ring
        _ = ((t : ℤ) - μ) * ((n i : ℤ) * (if i = m then 1 else 0)) +
              ((l : ℤ) - μ) * ((n i : ℤ) * (R i m : ℤ)) +
              (μ : ℤ) * (n i : ℤ) * (n m : ℤ) := by rw [hdiag, hmulZ i m]
        _ = (n i : ℤ) * (((t : ℤ) - μ) * (if i = m then 1 else 0) +
              ((l : ℤ) - μ) * (R i m : ℤ) + (μ : ℤ) * (n m : ℤ)) := by ring

/-- For any `(v, k, t, l, μ)`-DSRG `D` with automorphism group action `IsAutAction G V D` and
orbit indexing `e : ι ≃ MulAction.orbitRel.Quotient G V`, the indexed row orbit matrix satisfies
`PaperLib.Digraph.IsRowOrbitMatrix` with respect to the orbit sizes
`n i = (orbitSet G V (e i)).ncard`. -/
theorem IsDSRGWith.isRowOrbitMatrix {G V ι : Type*} [Group G] [MulAction G V]
    [Fintype V] [Fintype ι] [DecidableEq ι]
    {D : _root_.Digraph V} {v k t l μ : ℕ} (hD : IsDSRGWith D v k t l μ)
    (hG : IsAutAction G V D) (e : ι ≃ MulAction.orbitRel.Quotient G V) :
    IsRowOrbitMatrix (Matrix.of fun i j ↦ rowOrbitMatrix G D (e i) (e j))
      (fun i ↦ (orbitSet G V (e i)).ncard) v k t l μ := by
  let _ : Fintype (MulAction.orbitRel.Quotient G V) := Fintype.ofEquiv ι e
  let _ : DecidableEq (MulAction.orbitRel.Quotient G V) := e.symm.decidableEq
  refine ⟨fun i ↦ ncard_orbitSet_pos G V (e i), ?_, fun i ↦ ?_, fun j ↦ ?_, fun i m ↦ ?_⟩
  · rw [Equiv.sum_comp e (fun ω ↦ (orbitSet G V ω).ncard), sum_ncard_orbitSet, hD.card_eq]
  · let x := (orbitSet_nonempty G V (e i)).some
    have hx : Quotient.mk'' x = e i := (orbitSet_nonempty G V (e i)).some_mem
    simp only [Matrix.of_apply]
    rw [Equiv.sum_comp e (fun ω ↦ rowOrbitMatrix G D (e i) ω), ← hx,
      hG.isEquitablePartition_rowOrbitMatrix.sum_row_eq_outDegree x, hD.outDegree_eq x]
  · simp only [Matrix.of_apply]
    have hmul :
        ∑ i, (orbitSet G V (e i)).ncard * rowOrbitMatrix G D (e i) (e j) =
          ∑ i, (orbitSet G V (e j)).ncard * colOrbitMatrix G D (e i) (e j) :=
      Finset.sum_congr rfl fun i _ ↦ hG.ncard_orbitSet_mul_rowOrbitMatrix (e i) (e j)
    rw [hmul, ← Finset.mul_sum]
    congr 1
    let y := (orbitSet_nonempty G V (e j)).some
    have hy : Quotient.mk'' y = e j := (orbitSet_nonempty G V (e j)).some_mem
    have hrev :
        ∑ i, colOrbitMatrix G D (e i) (e j) =
          ∑ i, rowOrbitMatrix G D.reverse (e j) (e i) := by
      rw [hG.colOrbitMatrix_eq_rowOrbitMatrix_reverse]
      simp
    rw [hrev, Equiv.sum_comp e (fun ω ↦ rowOrbitMatrix G D.reverse (e j) ω), ← hy,
      hG.reverse.isEquitablePartition_rowOrbitMatrix.sum_row_eq_outDegree y, outDegree_reverse,
      hD.inDegree_eq y]
  · simp only [Matrix.of_apply]
    rw [Equiv.sum_comp e (fun ω ↦ (rowOrbitMatrix G D (e i) ω : ℤ) * rowOrbitMatrix G D ω (e m)),
      hD.sum_rowOrbitMatrix_mul_rowOrbitMatrix hG (e i) (e m)]
    have hdiag : (if e i = e m then (1 : ℤ) else 0) = if i = m then 1 else 0 := by
      simp [e.injective.eq_iff]
    rw [hdiag]

/-- For any `(v, k, t, l, μ)`-DSRG `D` with automorphism group action `IsAutAction G V D` and
orbit indexing `e : ι ≃ MulAction.orbitRel.Quotient G V`, the indexed column orbit matrix satisfies
`PaperLib.Digraph.IsColOrbitMatrix` with respect to the orbit sizes
`n i = (orbitSet G V (e i)).ncard`. -/
theorem IsDSRGWith.isColOrbitMatrix {G V ι : Type*} [Group G] [MulAction G V]
    [Fintype V] [Fintype ι] [DecidableEq ι]
    {D : _root_.Digraph V} {v k t l μ : ℕ} (hD : IsDSRGWith D v k t l μ)
    (hG : IsAutAction G V D) (e : ι ≃ MulAction.orbitRel.Quotient G V) :
    IsColOrbitMatrix (Matrix.of fun i j ↦ colOrbitMatrix G D (e i) (e j))
      (fun i ↦ (orbitSet G V (e i)).ncard) v k t l μ :=
  (isRowOrbitMatrix_iff_isColOrbitMatrix_of_mul
    (fun i j ↦ hG.ncard_orbitSet_mul_rowOrbitMatrix (e i) (e j))).mp
    (hD.isRowOrbitMatrix hG e)

end DSRGOrbitMatrixEquations

/-! ### 4. Cayley DSRG Criterion and Concrete Witnesses -/

section CayleyAndWitnesses

/-- **Cayley DSRG criterion**: for a finite group `G` and connection set `S : Finset G`,
`cayley G (S : Set G)` is a `(Fintype.card G, S.card, t, l, μ)`-DSRG if and only if `1 ∉ S` and
for every `g : G`, the number of `z ∈ S` with `z⁻¹ * g ∈ S` equals `t` if `g = 1`, `l` if `g ∈ S`,
and `μ` otherwise. -/
theorem cayley_isDSRGWith_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) {t l μ : ℕ} :
    IsDSRGWith (cayley G (S : Set G)) (Fintype.card G) S.card t l μ ↔
      (1 : G) ∉ S ∧
        ∀ g : G, (S.filter fun z ↦ z⁻¹ * g ∈ S).card =
          if g = 1 then t else if g ∈ S then l else μ := by
  let D := cayley G (S : Set G)
  have h2walk : ∀ x y : G,
      (D.outNeighborSet x ∩ D.inNeighborSet y).ncard =
        (S.filter fun z ↦ z⁻¹ * (x⁻¹ * y) ∈ S).card := fun x y ↦ by
    have hset : D.outNeighborSet x ∩ D.inNeighborSet y =
        (((S.filter fun z ↦ z⁻¹ * (x⁻¹ * y) ∈ S).image (x * ·) : Finset G) : Set G) := by
      ext w
      simp only [Set.mem_inter_iff, mem_outNeighborSet_iff, mem_inNeighborSet_iff, cayley_adj,
        Finset.mem_coe, Finset.mem_image, Finset.mem_filter, D]
      refine ⟨fun ⟨hxw, hwy⟩ ↦ ⟨x⁻¹ * w, ⟨hxw, ?_⟩, mul_inv_cancel_left x w⟩, ?_⟩
      · simpa [mul_inv_rev, mul_assoc] using hwy
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        refine ⟨by simpa using hz1, ?_⟩
        simpa [mul_inv_rev, mul_assoc] using hz2
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ (mul_right_injective x)]
  have hreg : D.IsRegularOfDegree S.card := fun x ↦
    ⟨by rw [outDegree_eq_ncard, ncard_outNeighborSet_cayley, Set.ncard_coe_finset],
     by rw [inDegree_eq_ncard, ncard_inNeighborSet_cayley, Set.ncard_coe_finset]⟩
  constructor
  · intro h
    refine ⟨(isLoopless_cayley_iff (S : Set G)).mp h.isLoopless, fun g ↦ ?_⟩
    have hg_eq : (S.filter fun z ↦ z⁻¹ * g ∈ S).card =
        (D.outNeighborSet 1 ∩ D.inNeighborSet g).ncard := by
      rw [h2walk 1 g, inv_one, one_mul]
    rw [hg_eq]
    split_ifs with hg1 hgS
    · subst hg1; exact h.ncard_inter_self 1
    · have hadj : D.Adj 1 g := by simp [D, hgS]
      exact h.ncard_inter_of_adj hadj
    · have hna : ¬ D.Adj 1 g := by simp [D, hgS]
      exact h.ncard_inter_of_not_adj (Ne.symm hg1) hna
  · rintro ⟨h1, hcount⟩
    refine ⟨rfl, (isLoopless_cayley_iff (S : Set G)).mpr h1, hreg,
      fun x ↦ ?_, fun x y hxy hadj ↦ ?_, fun x y hxy hna ↦ ?_⟩
    · rw [h2walk x x, inv_mul_cancel, hcount 1]; simp
    · have hg1 : x⁻¹ * y ≠ 1 := fun h ↦ hxy (inv_mul_eq_one.mp h)
      have hgS : x⁻¹ * y ∈ S := (cayley_adj (S : Set G) x y).mp hadj
      rw [h2walk x y, hcount (x⁻¹ * y)]; simp [hg1, hgS]
    · have hg1 : x⁻¹ * y ≠ 1 := fun h ↦ hxy (inv_mul_eq_one.mp h)
      have hgS : x⁻¹ * y ∉ S := fun h ↦ hna ((cayley_adj (S : Set G) x y).mpr h)
      rw [h2walk x y, hcount (x⁻¹ * y)]; simp [hg1, hgS]

private instance : DecidableRel dsrgSix.Adj := fun u v ↦ by rw [dsrgSix_adj]; infer_instance

/-- Action of `Multiplicative (ZMod 2)` on `Fin 6` swapping `(0, 3)`, `(1, 5)`, and `(2, 4)`. -/
@[expose, instance_reducible]
def dsrgSixZModTwoAction : MulAction (Multiplicative (ZMod 2)) (Fin 6) where
  smul g x := if g.toAdd = 0 then x else
    match x with
    | 0 => 3
    | 1 => 5
    | 2 => 4
    | 3 => 0
    | 4 => 2
    | 5 => 1
  one_smul x := by revert x; decide
  mul_smul g h x := by revert g h x; decide

/-- Definitional unfolding of `PaperLib.Digraph.dsrgSixZModTwoAction`. -/
lemma dsrgSixZModTwoAction_def :
    dsrgSixZModTwoAction = {
      smul := fun g x ↦ if g.toAdd = 0 then x else
        match x with
        | 0 => 3
        | 1 => 5
        | 2 => 4
        | 3 => 0
        | 4 => 2
        | 5 => 1
      one_smul := fun x ↦ by revert x; decide
      mul_smul := fun g h x ↦ by revert g h x; decide } := rfl

/-- Evaluation of `PaperLib.Digraph.dsrgSixZModTwoAction`. -/
@[simp, grind =]
theorem dsrgSixZModTwoAction_smul (g : Multiplicative (ZMod 2)) (x : Fin 6) :
    dsrgSixZModTwoAction.smul g x = if g.toAdd = 0 then x else
      match x with
      | 0 => 3
      | 1 => 5
      | 2 => 4
      | 3 => 0
      | 4 => 2
      | 5 => 1 := rfl

/-- Action of `Multiplicative (ZMod 3)` on `Fin 6` cycling `0 → 1 → 2 → 0` and
`3 → 4 → 5 → 3`. -/
@[expose, instance_reducible]
def dsrgSixZModThreeAction : MulAction (Multiplicative (ZMod 3)) (Fin 6) where
  smul g x := ⟨(x.val / 3) * 3 + (x.val + g.toAdd.val) % 3, by omega⟩
  one_smul x := by revert x; decide
  mul_smul g h x := by revert g h x; decide

/-- Definitional unfolding of `PaperLib.Digraph.dsrgSixZModThreeAction`. -/
lemma dsrgSixZModThreeAction_def :
    dsrgSixZModThreeAction = {
      smul := fun g x ↦ ⟨(x.val / 3) * 3 + (x.val + g.toAdd.val) % 3, by omega⟩
      one_smul := fun x ↦ by revert x; decide
      mul_smul := fun g h x ↦ by revert g h x; decide } := rfl

/-- Evaluation of `PaperLib.Digraph.dsrgSixZModThreeAction`. -/
@[simp, grind =]
theorem dsrgSixZModThreeAction_smul (g : Multiplicative (ZMod 3)) (x : Fin 6) :
    dsrgSixZModThreeAction.smul g x =
      ⟨(x.val / 3) * 3 + (x.val + g.toAdd.val) % 3, by omega⟩ := rfl

section ZModTwoWitness

attribute [local instance] dsrgSixZModTwoAction

private def zmodTwoOrbitIndex (x : Fin 6) : Fin 3 :=
  match x with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 2
  | 5 => 1

private def zmodTwoOrbitRep (i : Fin 3) : Fin 6 :=
  match i with
  | 0 => 0
  | 1 => 1
  | 2 => 2

private def zmodTwoOrbitEquiv :
    Fin 3 ≃ MulAction.orbitRel.Quotient (Multiplicative (ZMod 2)) (Fin 6) where
  toFun i := Quotient.mk'' (zmodTwoOrbitRep i)
  invFun ω := Quotient.liftOn' ω zmodTwoOrbitIndex fun a b hab ↦ by
    rcases hab with ⟨g, rfl⟩
    revert g b; decide
  left_inv i := by revert i; decide
  right_inv ω := Quotient.inductionOn' ω fun x ↦ Quotient.sound' (by
    change ∃ g : Multiplicative (ZMod 2), g • x = zmodTwoOrbitRep (zmodTwoOrbitIndex x)
    revert x; decide)

/-- Witness on `dsrgSix` with the `Multiplicative (ZMod 2)` action (`0 ↔ 3, 1 ↔ 5, 2 ↔ 4`):
the action is an automorphism action, the induced `3 × 3` row and column orbit matrices satisfy
`IsRowOrbitMatrix` and `IsColOrbitMatrix` for `(6, 2, 1, 0, 1)` with orbit sizes `(2, 2, 2)`, and
`rowOrbitMatrix ≠ (colOrbitMatrix)ᵀ`. -/
private theorem exists_dsrgSix_zmodTwo_orbitMatrix_witness :
    ∃ (e : Fin 3 ≃ MulAction.orbitRel.Quotient (Multiplicative (ZMod 2)) (Fin 6)),
      IsAutAction (Multiplicative (ZMod 2)) (Fin 6) dsrgSix ∧
        IsRowOrbitMatrix
          (Matrix.of fun i j ↦ rowOrbitMatrix (Multiplicative (ZMod 2)) dsrgSix (e i) (e j))
          (fun i ↦ (orbitSet (Multiplicative (ZMod 2)) (Fin 6) (e i)).ncard) 6 2 1 0 1 ∧
        IsColOrbitMatrix
          (Matrix.of fun i j ↦ colOrbitMatrix (Multiplicative (ZMod 2)) dsrgSix (e i) (e j))
          (fun i ↦ (orbitSet (Multiplicative (ZMod 2)) (Fin 6) (e i)).ncard) 6 2 1 0 1 ∧
        rowOrbitMatrix (Multiplicative (ZMod 2)) dsrgSix ≠
          (colOrbitMatrix (Multiplicative (ZMod 2)) dsrgSix)ᵀ := by
  have hAut : IsAutAction (Multiplicative (ZMod 2)) (Fin 6) dsrgSix := by
    intro g u v; revert g u v; decide
  have hDSRG := isProperDSRGWith_dsrgSix.isDSRGWith
  refine ⟨zmodTwoOrbitEquiv, hAut, hDSRG.isRowOrbitMatrix hAut zmodTwoOrbitEquiv,
    hDSRG.isColOrbitMatrix hAut zmodTwoOrbitEquiv, fun heq ↦ ?_⟩
  have h01 := congr_fun (congr_fun heq (zmodTwoOrbitEquiv 0)) (zmodTwoOrbitEquiv 1)
  have hmem0 : (0 : Fin 6) ∈ orbitSet (Multiplicative (ZMod 2)) (Fin 6) (zmodTwoOrbitEquiv 0) :=
    rfl
  rw [Matrix.transpose_apply, hAut.rowOrbitMatrix_apply hmem0 (zmodTwoOrbitEquiv 1),
    hAut.colOrbitMatrix_apply (zmodTwoOrbitEquiv 1) hmem0] at h01
  have hy_iff : ∀ y : Fin 6,
      Quotient.mk'' y = zmodTwoOrbitEquiv 1 ↔ y = 1 ∨ y = 5 := fun y ↦ by
    rw [← zmodTwoOrbitEquiv.apply_symm_apply (Quotient.mk'' y),
      zmodTwoOrbitEquiv.injective.eq_iff]
    change zmodTwoOrbitIndex y = 1 ↔ y = 1 ∨ y = 5
    revert y; decide
  have hrow1 : (dsrgSix.outNeighborSet 0 ∩
      orbitSet (Multiplicative (ZMod 2)) (Fin 6) (zmodTwoOrbitEquiv 1)).ncard = 1 := by
    have hset : dsrgSix.outNeighborSet 0 ∩
        orbitSet (Multiplicative (ZMod 2)) (Fin 6) (zmodTwoOrbitEquiv 1) =
        ({1} : Set (Fin 6)) := by
      ext y
      simp only [Set.mem_inter_iff, mem_outNeighborSet_iff, mem_orbitSet_iff,
        Set.mem_singleton_iff, hy_iff]
      revert y; decide
    rw [hset, Set.ncard_singleton]
  have hcol0 : (dsrgSix.inNeighborSet 0 ∩
      orbitSet (Multiplicative (ZMod 2)) (Fin 6) (zmodTwoOrbitEquiv 1)).ncard = 0 := by
    have hset : dsrgSix.inNeighborSet 0 ∩
        orbitSet (Multiplicative (ZMod 2)) (Fin 6) (zmodTwoOrbitEquiv 1) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, mem_inNeighborSet_iff, mem_orbitSet_iff,
        Set.mem_empty_iff_false, iff_false, not_and, hy_iff]
      revert y; decide
    rw [hset, Set.ncard_empty]
  omega

end ZModTwoWitness

section ZModThreeWitness

attribute [local instance] dsrgSixZModThreeAction

private def zmodThreeOrbitIndex (x : Fin 6) : Fin 2 :=
  if x.val < 3 then 0 else 1

private def zmodThreeOrbitRep (i : Fin 2) : Fin 6 :=
  if i = 0 then 0 else 3

private def zmodThreeOrbitEquiv :
    Fin 2 ≃ MulAction.orbitRel.Quotient (Multiplicative (ZMod 3)) (Fin 6) where
  toFun i := Quotient.mk'' (zmodThreeOrbitRep i)
  invFun ω := Quotient.liftOn' ω zmodThreeOrbitIndex fun a b hab ↦ by
    rcases hab with ⟨g, rfl⟩
    revert g b; decide
  left_inv i := by revert i; decide
  right_inv ω := Quotient.inductionOn' ω fun x ↦ Quotient.sound' (by
    change ∃ g : Multiplicative (ZMod 3), g • x = zmodThreeOrbitRep (zmodThreeOrbitIndex x)
    revert x; decide)

/-- Witness on `dsrgSix` with the `Multiplicative (ZMod 3)` action (`0 → 1 → 2 → 0`,
`3 → 4 → 5 → 3`): the action is an automorphism action and the induced `2 × 2` row and column
orbit matrices satisfy `IsRowOrbitMatrix` and `IsColOrbitMatrix` for `(6, 2, 1, 0, 1)` with
orbit sizes `(3, 3)`. -/
private theorem exists_dsrgSix_zmodThree_orbitMatrix_witness :
    ∃ (e : Fin 2 ≃ MulAction.orbitRel.Quotient (Multiplicative (ZMod 3)) (Fin 6)),
      IsAutAction (Multiplicative (ZMod 3)) (Fin 6) dsrgSix ∧
        IsRowOrbitMatrix
          (Matrix.of fun i j ↦ rowOrbitMatrix (Multiplicative (ZMod 3)) dsrgSix (e i) (e j))
          (fun i ↦ (orbitSet (Multiplicative (ZMod 3)) (Fin 6) (e i)).ncard) 6 2 1 0 1 ∧
        IsColOrbitMatrix
          (Matrix.of fun i j ↦ colOrbitMatrix (Multiplicative (ZMod 3)) dsrgSix (e i) (e j))
          (fun i ↦ (orbitSet (Multiplicative (ZMod 3)) (Fin 6) (e i)).ncard) 6 2 1 0 1 := by
  have hAut : IsAutAction (Multiplicative (ZMod 3)) (Fin 6) dsrgSix := by
    intro g u v; revert g u v; decide
  have hDSRG := isProperDSRGWith_dsrgSix.isDSRGWith
  exact ⟨zmodThreeOrbitEquiv, hAut, hDSRG.isRowOrbitMatrix hAut zmodThreeOrbitEquiv,
    hDSRG.isColOrbitMatrix hAut zmodThreeOrbitEquiv⟩

end ZModThreeWitness

/-- Witness for `PaperLib.Digraph.cayley_isDSRGWith_iff`: on `Multiplicative (ZMod 3)`, the
singleton connection set `{Multiplicative.ofAdd 1}` yields a `(3, 1, 0, 0, 1)`-DSRG. -/
private theorem exists_zmodThree_cayley_isDSRGWith_witness :
    ∃ S : Finset (Multiplicative (ZMod 3)),
      S.card = 1 ∧ IsDSRGWith (cayley (Multiplicative (ZMod 3)) (S : Set _)) 3 1 0 0 1 := by
  let S : Finset (Multiplicative (ZMod 3)) := {Multiplicative.ofAdd 1}
  refine ⟨S, rfl, ?_⟩
  change IsDSRGWith (cayley (Multiplicative (ZMod 3)) (S : Set _))
    (Fintype.card (Multiplicative (ZMod 3))) S.card 0 0 1
  exact (cayley_isDSRGWith_iff S (t := 0) (l := 0) (μ := 1)).mpr (by decide)

/-- Negative witness on `directedCycleFour`: `directedCycleFour` is not a DSRG, its `4 × 4`
adjacency matrix (row orbit matrix under the trivial group action) does not satisfy
`PaperLib.Digraph.IsRowOrbitMatrix` for any `(4, 1, t, l, μ)`, and its `2 × 2` quotient matrix
under the `(0 2)(1 3)` involution does not satisfy `PaperLib.Digraph.IsRowOrbitMatrix` for
`t = 0`. -/
private theorem exists_directedCycleFour_not_isRowOrbitMatrix_witness :
    ¬ IsDSRG directedCycleFour ∧
      (∀ t l μ : ℕ, ¬ IsRowOrbitMatrix (adjMatrix directedCycleFour ℕ) (fun _ : Fin 4 ↦ 1)
        4 1 t l μ) ∧
      ∀ l μ : ℕ, ¬ IsRowOrbitMatrix (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1)
        (fun _ : Fin 2 ↦ 2) 4 1 0 l μ := by
  refine ⟨not_isDSRG_directedCycleFour, fun t l μ hR ↦ ?_, fun l μ hR ↦ ?_⟩
  · obtain ⟨_, _, _, _, hquad⟩ := (isRowOrbitMatrix_iff _ _ _ _ _ _ _).mp hR
    have h02 := hquad 0 2
    have h03 := hquad 0 3
    have hadj_val : ∀ x y : Fin 4,
        adjMatrix directedCycleFour ℕ x y = if (x.val + 1) % 4 = y.val then 1 else 0 :=
      fun x y ↦ by
        by_cases hadj : directedCycleFour.Adj x y
        · have hadj' : (x.val + 1) % 4 = y.val := (directedCycleFour_adj x y).mp hadj
          simp [adjMatrix_apply_of_adj hadj, hadj']
        · have hadj' : ¬ (x.val + 1) % 4 = y.val := by
            simpa [directedCycleFour_adj] using hadj
          simp [adjMatrix_apply_of_not_adj hadj, hadj']
    simp only [hadj_val, Fin.sum_univ_four] at h02 h03
    norm_num at h02 h03
    omega
  · obtain ⟨_, _, _, _, hquad⟩ := (isRowOrbitMatrix_iff _ _ _ _ _ _ _).mp hR
    have h00 := hquad 0 0
    have h01 := hquad 0 1
    simp only [Matrix.of_apply, Fin.sum_univ_two] at h00 h01
    norm_num at h00 h01
    omega

end CayleyAndWitnesses

end PaperLib.Digraph
