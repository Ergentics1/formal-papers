module

public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import PaperLib.RingTheory.StanleyReisner.EdgeRingDim
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndepNum
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SimpleGraph.Kneser
import PaperLib.RingTheory.GradedResolution.DisjointSum
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Projective Dimension, Depth, and the Cohen–Macaulay Bound for Graph Edge Rings

Over a field `k` and finite vertex type `V`, this module develops the graded homological invariants
`SimpleGraph.edgeRingDim`, `SimpleGraph.edgeRingProjDim`, and `SimpleGraph.edgeRingDepth` of a
graph edge ring `G.EdgeRing k = MvPolynomial V k ⧸ G.edgeIdeal k` (across independent universes for
`V` and `k`), proves the graded Auslander–Buchsbaum formula, disjoint-sum additivity, minimal
vertex-cover and degree lower bounds on projective dimension, unmixedness of edge rings satisfying
`edgeRingDepth = edgeRingDim`, Ravindra's combinatorial bound `2 * G.indepNum ≤ Nat.card V` for
well-covered graphs without isolated vertices (and the resulting Gitler–Valencia bound for
Cohen–Macaulay edge rings), and concrete evaluations and sharpness witnesses.

1. **Monomiality, homogeneity, and properness of edge ideals**:
   `G.edgeIdeal R` is a squarefree monomial ideal (hence monomial and `ℤ`-homogeneous for
   `TauCeti.mvPolynomialGrade V R`), contained in `MvPolynomial.idealOfVars V R` (and strictly so
   over `[Nontrivial R]` and `[Nonempty V]`).
2. **Universe-polymorphic homological invariants (`edgeRingDim`, `edgeRingProjDim`,
   `edgeRingDepth`)**:
   Defined as `ℕ`-valued invariants of `G : SimpleGraph V` (`V : Type u`) over `R : Type v`
   `[CommRing R]`, with `@[simp]` bridges over `k : Type v` `[Field k] [Finite V]` to
   `G.indepNum`, `CategoryTheory.projectiveDimension`,
   `Ideal.depth (MvPolynomial.idealOfVars V k)`, and (when `V, k : Type u` share a universe)
   `TauCeti.polyPd`.
3. **Graded Auslander–Buchsbaum, positive depth, isomorphism invariance, and disjoint sums**:
   `G.edgeRingProjDim k + G.edgeRingDepth k = Nat.card V`, `1 ≤ G.edgeRingDepth k` when
   `[Nonempty V]`, evaluations on `⊥`, `⊤`, and `[IsEmpty V]`, invariance under `G ≃g H`, and
   additivity on `G ⊕g H`.
4. **Minimal vertex-cover and vertex-degree lower bounds on projective dimension**:
   Localizing `G.EdgeRing k` at the coordinate prime `MvPolynomial.coordVarIdeal k C` of a minimal
   vertex cover `C` yields the residue field of a regular local ring of Krull dimension `C.ncard`,
   giving `C.ncard ≤ G.edgeRingProjDim k`, `G.edgeRingDepth k ≤ G.indepNum`, and
   `G.degree u ≤ G.edgeRingProjDim k`.
5. **Unmixedness and the Ravindra–Gitler–Valencia Cohen–Macaulay bound**:
   If `G.edgeRingDepth k = G.edgeRingDim k`, every maximal independent set of `G` has cardinality
   `G.indepNum` (`G` is well-covered). By Ravindra's strong-induction theorem on well-covered
   graphs without isolated vertices, `2 * G.indepNum ≤ Nat.card V` whenever `G` has no isolated
   vertices (in particular whenever `G.Connected` and `2 ≤ Nat.card V`).
6. **Concrete evaluations and sharpness witnesses**:
   On `⊥ : SimpleGraph (Fin 1)` over `ℚ`, `edgeRingDepth = edgeRingDim = 1` while
   `2 * indepNum = 2 > 1 = Fintype.card (Fin 1)` (showing the no-isolated-vertices hypothesis is
   sharp), and on `(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))`,
   `edgeRingProjDim = edgeRingDepth = edgeRingDim = 2` with `2 * indepNum = 4 = card` (showing the
   constant `2` is sharp on a graph without isolated vertices that is neither `⊤` nor `⊥`).

## Main declarations

- `SimpleGraph.isSquarefreeMonomialIdeal_edgeIdeal`, `SimpleGraph.isMonomialIdeal_edgeIdeal`,
  `SimpleGraph.isHomogeneous_edgeIdeal`, `SimpleGraph.edgeIdeal_le_idealOfVars`,
  `SimpleGraph.edgeIdeal_lt_idealOfVars`, `SimpleGraph.edgeIdeal_sum`.
- `SimpleGraph.edgeRingDim`, `SimpleGraph.edgeRingProjDim`, `SimpleGraph.edgeRingDepth`,
  `SimpleGraph.edgeRingDim_eq_indepNum`, `SimpleGraph.coe_edgeRingDim`,
  `SimpleGraph.coe_edgeRingProjDim`, `SimpleGraph.coe_edgeRingDepth`,
  `SimpleGraph.coe_edgeRingProjDim_eq_polyPd`.
- `SimpleGraph.edgeRingProjDim_add_edgeRingDepth`,
  `SimpleGraph.edgeRingProjDim_add_edgeRingDepth_eq_card`, `SimpleGraph.edgeRingProjDim_le_natCard`,
  `SimpleGraph.edgeRingProjDim_le_card`, `SimpleGraph.one_le_edgeRingDepth`,
  `SimpleGraph.edgeRingProjDim_lt_natCard`, `SimpleGraph.edgeRingProjDim_lt_card`,
  `SimpleGraph.edgeRingProjDim_bot`, `SimpleGraph.edgeRingDepth_bot`,
  `SimpleGraph.edgeRingProjDim_of_isEmpty`, `SimpleGraph.edgeRingDepth_of_isEmpty`,
  `SimpleGraph.Iso.edgeRingDim_eq`, `SimpleGraph.Iso.edgeRingProjDim_eq`,
  `SimpleGraph.Iso.edgeRingDepth_eq`, `SimpleGraph.edgeRingDim_sum`,
  `SimpleGraph.edgeRingProjDim_sum`, `SimpleGraph.edgeRingDepth_sum`.
- `SimpleGraph.isMinimalVertexCover_compl_iff`,
  `SimpleGraph.ncard_le_edgeRingProjDim_of_isMinimalVertexCover`,
  `SimpleGraph.card_le_edgeRingProjDim_of_isMinimalVertexCover`,
  `SimpleGraph.edgeRingDepth_le_indepNum`, `SimpleGraph.edgeRingDepth_le_edgeRingDim`,
  `SimpleGraph.edgeRingDepth_top`, `SimpleGraph.edgeRingProjDim_top`,
  `SimpleGraph.ncard_neighborSet_le_edgeRingProjDim`, `SimpleGraph.degree_le_edgeRingProjDim`.
- `SimpleGraph.ncard_eq_indepNum_of_edgeRingDepth_eq_edgeRingDim`,
  `SimpleGraph.two_mul_indepNum_le_natCard_of_maximal_indepSet_ncard_eq`,
  `SimpleGraph.two_mul_indepNum_le_natCard_of_edgeRingDepth_eq_edgeRingDim`,
  `SimpleGraph.two_mul_indepNum_le_card_of_edgeRingDepth_eq_edgeRingDim`,
  `SimpleGraph.Connected.two_mul_indepNum_le_natCard_of_edgeRingDepth_eq_edgeRingDim`,
  `SimpleGraph.Connected.two_mul_indepNum_le_card_of_edgeRingDepth_eq_edgeRingDim`.
- `SimpleGraph.edgeRingProjDim_bot_fin_one`, `SimpleGraph.edgeRingDepth_bot_fin_one`,
  `SimpleGraph.edgeRingDim_bot_fin_one`,
  `SimpleGraph.isolated_vertex_sharpness_bot_fin_one`,
  `SimpleGraph.two_matching_fin_two_attain_cm_bound`.
-/

public section

namespace SimpleGraph

open CategoryTheory CategoryTheory.Abelian

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-! ### 1. Monomiality, Homogeneity, Properness, and Disjoint-Sum Decomposition of Edge Ideals -/

section EdgeIdealHomogeneous
variable {V W : Type*}

/-- For every simple graph `G` and commutative semiring `R`, `G.edgeIdeal R` is a squarefree
monomial ideal. -/
theorem isSquarefreeMonomialIdeal_edgeIdeal (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    MvPolynomial.IsSquarefreeMonomialIdeal (G.edgeIdeal R) := by
  rw [edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet]
  exact MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal R G.indepLowerSet

/-- For every simple graph `G` and commutative semiring `R`, `G.edgeIdeal R` is a monomial ideal. -/
theorem isMonomialIdeal_edgeIdeal (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    MvPolynomial.IsMonomialIdeal (G.edgeIdeal R) :=
  (G.isSquarefreeMonomialIdeal_edgeIdeal R).isMonomialIdeal

/-- Over any commutative ring `R`, `G.edgeIdeal R` is `ℤ`-homogeneous with respect to
`TauCeti.mvPolynomialGrade V R`. -/
theorem isHomogeneous_edgeIdeal (R : Type*) [CommRing R] (G : SimpleGraph V) :
    (G.edgeIdeal R).IsHomogeneous (TauCeti.mvPolynomialGrade V R) :=
  TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V R (G.isMonomialIdeal_edgeIdeal R)

/-- Every edge ideal `G.edgeIdeal R` is contained in the coordinate variable ideal
`MvPolynomial.idealOfVars V R`. -/
theorem edgeIdeal_le_idealOfVars (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    G.edgeIdeal R ≤ MvPolynomial.idealOfVars V R := by
  rw [edgeIdeal_def, Ideal.span_le]
  rintro _ ⟨u, v, _, rfl⟩
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self u))

/-- Over `[Nontrivial R]` and `[Nonempty V]`, `G.edgeIdeal R` is strictly contained in
`MvPolynomial.idealOfVars V R` (since single variables have singleton independent support). -/
theorem edgeIdeal_lt_idealOfVars (R : Type*) [CommSemiring R] [Nontrivial R] [Nonempty V]
    (G : SimpleGraph V) :
    G.edgeIdeal R < MvPolynomial.idealOfVars V R := by
  refine lt_of_le_of_ne (G.edgeIdeal_le_idealOfVars R) fun heq ↦ ?_
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have hmem : (MvPolynomial.X v : MvPolynomial V R) ∈ G.edgeIdeal R :=
    heq ▸ Ideal.subset_span (Set.mem_range_self v)
  have hsupp : Finsupp.single v 1 ∈ (MvPolynomial.X v : MvPolynomial V R).support := by
    rw [MvPolynomial.X, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
    exact Finset.mem_singleton_self _
  have hnot := (mem_edgeIdeal_iff.mp hmem) (Finsupp.single v 1) hsupp
  rw [Finsupp.support_single v one_ne_zero, Finset.coe_singleton,
    ← mem_indepLowerSet_iff] at hnot
  exact hnot (G.singleton_mem_indepLowerSet v)

/-- The edge ideal of a disjoint sum `G ⊕g H` equals the sum of the variable-renamed edge ideals
along `Sum.inl` and `Sum.inr`. -/
theorem edgeIdeal_sum (R : Type*) [CommSemiring R] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).edgeIdeal R =
      Ideal.map (MvPolynomial.rename Sum.inl).toRingHom (G.edgeIdeal R) ⊔
        Ideal.map (MvPolynomial.rename Sum.inr).toRingHom (H.edgeIdeal R) := by
  rw [edgeIdeal_def, edgeIdeal_def, edgeIdeal_def, Ideal.map_span, Ideal.map_span,
    ← Ideal.span_union]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨u | u, v | v, hadj, rfl⟩
    · exact Or.inl ⟨MvPolynomial.X u * MvPolynomial.X v, ⟨u, v, sum_adj_inl.mp hadj, rfl⟩,
        by simp⟩
    · exact (not_adj_sum_inl_inr u v hadj).elim
    · exact (not_adj_sum_inl_inr v u hadj.symm).elim
    · exact Or.inr ⟨MvPolynomial.X u * MvPolynomial.X v, ⟨u, v, sum_adj_inr.mp hadj, rfl⟩,
        by simp⟩
  · rintro (⟨_, ⟨u, v, hadj, rfl⟩, rfl⟩ | ⟨_, ⟨u, v, hadj, rfl⟩, rfl⟩)
    · exact ⟨Sum.inl u, Sum.inl v, sum_adj_inl.mpr hadj, by simp⟩
    · exact ⟨Sum.inr u, Sum.inr v, sum_adj_inr.mpr hadj, by simp⟩

end EdgeIdealHomogeneous

/-! ### 2. Universe-Polymorphic Homological Invariants of Graph Edge Rings -/

section RingEquivTransport
universe w w₁ w₂

private noncomputable def restrictScalarsQuotientIso {R R' : Type w} [CommRing R] [CommRing R']
    (e : R ≃+* R') (I : Ideal R) :
    (ModuleCat.restrictScalars e.toRingHom).obj
      (ModuleCat.of R' (R' ⧸ Ideal.map e.toRingHom I)) ≅
      ModuleCat.of R (R ⧸ I) := by
  let qEquiv : (R ⧸ I) ≃+* (R' ⧸ Ideal.map e.toRingHom I) := Ideal.quotientEquiv I _ e rfl
  let M' : ModuleCat.{w} R' := ModuleCat.of R' (R' ⧸ Ideal.map e.toRingHom I)
  let _ : Module R M' := Module.compHom M' e.toRingHom
  refine LinearEquiv.toModuleIso
    { toFun := fun (x : M') ↦ qEquiv.symm x
      invFun := fun (y : R ⧸ I) ↦ qEquiv y
      left_inv := qEquiv.apply_symm_apply
      right_inv := qEquiv.symm_apply_apply
      map_add' := qEquiv.symm.map_add
      map_smul' := fun r (x : M') ↦ ?_ }
  change qEquiv.symm (Ideal.Quotient.mk _ (e r) * x) = Ideal.Quotient.mk I r * qEquiv.symm x
  have hr : qEquiv (Ideal.Quotient.mk I r) = Ideal.Quotient.mk (Ideal.map e.toRingHom I) (e r) :=
    rfl
  rw [← hr, map_mul, qEquiv.symm_apply_apply]

private lemma projectiveDimension_quotient_of_ringEquiv {R R' : Type w} [CommRing R] [CommRing R']
    (e : R ≃+* R') (I : Ideal R) :
    projectiveDimension (ModuleCat.of R (R ⧸ I)) =
      projectiveDimension (ModuleCat.of R' (R' ⧸ Ideal.map e.toRingHom I)) := by
  let E : ModuleCat.{w} R' ≌ ModuleCat.{w} R :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  rw [← projectiveDimension_eq_of_iso (restrictScalarsQuotientIso e I)]
  exact E.projectiveDimension_functor_obj (ModuleCat.of R' (R' ⧸ Ideal.map e.toRingHom I))

private noncomputable def restrictScalarsQuotientULiftIso {R : Type w₁} {R' : Type w₂}
    [CommRing R] [CommRing R'] (e : R ≃+* R') (I : Ideal R) :
    (ModuleCat.restrictScalars.{max w₁ w₂} e.toRingHom).obj
      (ModuleCat.of R' (ULift.{w₁} (R' ⧸ Ideal.map e.toRingHom I))) ≅
      ModuleCat.of R (ULift.{w₂} (R ⧸ I)) := by
  let qEquiv : (R ⧸ I) ≃+* (R' ⧸ Ideal.map e.toRingHom I) := Ideal.quotientEquiv I _ e rfl
  let M' : ModuleCat.{max w₁ w₂} R' :=
    ModuleCat.of R' (ULift.{w₁} (R' ⧸ Ideal.map e.toRingHom I))
  let _ : Module R M' := Module.compHom M' e.toRingHom
  refine LinearEquiv.toModuleIso
    { toFun := fun (x : M') ↦ ULift.up (qEquiv.symm x.down)
      invFun := fun (y : ULift.{w₂} (R ⧸ I)) ↦ ULift.up (qEquiv y.down)
      left_inv := fun x ↦ ULift.ext (qEquiv.apply_symm_apply x.down)
      right_inv := fun y ↦ ULift.ext (qEquiv.symm_apply_apply y.down)
      map_add' := fun x y ↦ ULift.ext (qEquiv.symm.map_add x.down y.down)
      map_smul' := fun r (x : M') ↦ ?_ }
  apply ULift.ext
  change qEquiv.symm (Ideal.Quotient.mk _ (e r) * x.down) =
    Ideal.Quotient.mk I r * qEquiv.symm x.down
  have hr : qEquiv (Ideal.Quotient.mk I r) = Ideal.Quotient.mk (Ideal.map e.toRingHom I) (e r) :=
    rfl
  rw [← hr, map_mul, qEquiv.symm_apply_apply]

private lemma ideal_depth_quotient_of_ringEquiv {R : Type w₁} {R' : Type w₂}
    [CommRing R] [CommRing R'] (e : R ≃+* R') (m I : Ideal R) :
    m.depth (ModuleCat.of R (R ⧸ I)) =
      (Ideal.map e.toRingHom m).depth (ModuleCat.of R' (R' ⧸ Ideal.map e.toRingHom I)) := by
  have : Small.{max w₁ w₂} R := ⟨⟨ULift.{w₂} R, ⟨Equiv.ulift.symm⟩⟩⟩
  have : Small.{max w₁ w₂} R' := ⟨⟨ULift.{w₁} R', ⟨Equiv.ulift.symm⟩⟩⟩
  let E : ModuleCat.{max w₁ w₂} R' ≌ ModuleCat.{max w₁ w₂} R :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  let N' : ModuleCat.{max w₁ w₂} R' :=
    ModuleCat.of R' (ULift.{w₁} (R' ⧸ Ideal.map e.toRingHom m))
  let M' : ModuleCat.{max w₁ w₂} R' :=
    ModuleCat.of R' (ULift.{w₁} (R' ⧸ Ideal.map e.toRingHom I))
  have hL : m.depth (ModuleCat.of R (R ⧸ I)) =
      (ModuleCat.of R (ULift.{w₂} (R ⧸ m))).depth (ModuleCat.of R (ULift.{w₂} (R ⧸ I))) :=
    ModuleCat.depth_eq_of_linearEquiv
      ((Shrink.linearEquiv.{w₁} R (R ⧸ m)).trans ULift.moduleEquiv.symm)
      ULift.moduleEquiv.symm
  have hR : (Ideal.map e.toRingHom m).depth (ModuleCat.of R' (R' ⧸ Ideal.map e.toRingHom I)) =
      N'.depth M' :=
    ModuleCat.depth_eq_of_linearEquiv
      ((Shrink.linearEquiv.{w₂} R' (R' ⧸ Ideal.map e.toRingHom m)).trans ULift.moduleEquiv.symm)
      ULift.moduleEquiv.symm
  rw [hL, hR,
    ModuleCat.depth_eq_of_iso_left _ (restrictScalarsQuotientULiftIso e m).symm,
    ModuleCat.depth_eq_of_iso_right _ (restrictScalarsQuotientULiftIso e I).symm]
  simp only [ModuleCat.depth]
  congr 1; ext n
  exact forall₂_congr fun i _ ↦ (E.extAddEquiv N' M' i).symm.subsingleton_congr

private lemma map_edgeIdeal_of_ringEquiv {U₁ U₂ R₁ R₂ : Type*} [CommSemiring R₁]
    [CommSemiring R₂] {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂} (f : G₁ ≃g G₂)
    (e : MvPolynomial U₁ R₁ ≃+* MvPolynomial U₂ R₂)
    (hX : ∀ x : U₁, e (MvPolynomial.X x) = MvPolynomial.X (f x)) :
    Ideal.map e.toRingHom (G₁.edgeIdeal R₁) = G₂.edgeIdeal R₂ := by
  rw [edgeIdeal_def, edgeIdeal_def, Ideal.map_span]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  constructor
  · rintro ⟨_, ⟨a, b, hadj, rfl⟩, rfl⟩
    exact ⟨f a, f b, f.map_rel_iff.mpr hadj, by rw [map_mul, hX, hX]⟩
  · rintro ⟨a', b', hadj, rfl⟩
    exact ⟨MvPolynomial.X (f.symm a') * MvPolynomial.X (f.symm b'),
      ⟨f.symm a', f.symm b', f.symm.map_rel_iff.mpr hadj, rfl⟩,
      by rw [map_mul, hX, hX, f.apply_symm_apply, f.apply_symm_apply]⟩

private lemma map_idealOfVars_of_ringEquiv {U₁ U₂ R₁ R₂ : Type*} [CommRing R₁]
    [CommRing R₂] (f : U₁ ≃ U₂) (e : MvPolynomial U₁ R₁ ≃+* MvPolynomial U₂ R₂)
    (hX : ∀ x : U₁, e (MvPolynomial.X x) = MvPolynomial.X (f x)) :
    Ideal.map e.toRingHom (MvPolynomial.idealOfVars U₁ R₁) =
      MvPolynomial.idealOfVars U₂ R₂ := by
  rw [MvPolynomial.idealOfVars, MvPolynomial.idealOfVars, Ideal.map_span]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_range, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨f a, (hX a).symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨MvPolynomial.X (f.symm b), ⟨f.symm b, rfl⟩, by rw [hX, f.apply_symm_apply]⟩

end RingEquivTransport

section HomologicalInvariants
universe u v
variable {V : Type u}

/-- The `ℕ`-valued Krull dimension of the graph edge ring `G.EdgeRing R` over a commutative ring
`R` (agreeing over a field `k` and `[Finite V]` with `G.indepNum` and
`ringKrullDim (G.EdgeRing k)`). -/
noncomputable def edgeRingDim (R : Type v) [CommRing R] (G : SimpleGraph V) : ℕ :=
  ((ringKrullDim (G.EdgeRing R)).unbotD 0).toNat

/-- Definitional formula for `SimpleGraph.edgeRingDim`. -/
lemma edgeRingDim_def (R : Type v) [CommRing R] (G : SimpleGraph V) :
    G.edgeRingDim R = ((ringKrullDim (G.EdgeRing R)).unbotD 0).toNat := (rfl)

/-- Over a field `k` and `[Finite V]`, `G.edgeRingDim k` equals the independence number
`G.indepNum`. -/
@[simp, grind =] theorem edgeRingDim_eq_indepNum (k : Type v) [Field k] [Finite V]
    (G : SimpleGraph V) :
    G.edgeRingDim k = G.indepNum := by
  rw [edgeRingDim_def, G.ringKrullDim_edgeRing k]
  rfl

/-- Coercing `G.edgeRingDim k` to `WithBot ℕ∞` recovers `ringKrullDim (G.EdgeRing k)`. -/
theorem coe_edgeRingDim (k : Type v) [Field k] [Finite V] (G : SimpleGraph V) :
    (G.edgeRingDim k : WithBot ℕ∞) = ringKrullDim (G.EdgeRing k) := by
  rw [edgeRingDim_eq_indepNum, G.ringKrullDim_edgeRing k]

/-- The `ℕ`-valued projective dimension of `G.EdgeRing R` as a module over `MvPolynomial V R`
(agreeing over a field `k` and `[Finite V]` with `CategoryTheory.projectiveDimension`). -/
noncomputable def edgeRingProjDim (R : Type v) [CommRing R] (G : SimpleGraph V) : ℕ :=
  ((projectiveDimension (ModuleCat.of (MvPolynomial V R) (G.EdgeRing R))).unbotD 0).toNat

/-- Definitional formula for `SimpleGraph.edgeRingProjDim`. -/
lemma edgeRingProjDim_def (R : Type v) [CommRing R] (G : SimpleGraph V) :
    G.edgeRingProjDim R =
      ((projectiveDimension (ModuleCat.of (MvPolynomial V R) (G.EdgeRing R))).unbotD 0).toNat :=
  (rfl)

/-- The `ℕ`-valued homogeneous maximal-ideal depth of `G.EdgeRing R` over `MvPolynomial V R` with
respect to `MvPolynomial.idealOfVars V R`. -/
noncomputable def edgeRingDepth (R : Type v) [CommRing R] (G : SimpleGraph V) : ℕ :=
  (Ideal.depth (MvPolynomial.idealOfVars V R)
    (ModuleCat.of (MvPolynomial V R) (G.EdgeRing R))).toNat

/-- Definitional formula for `SimpleGraph.edgeRingDepth`. -/
lemma edgeRingDepth_def (R : Type v) [CommRing R] (G : SimpleGraph V) :
    G.edgeRingDepth R =
      (Ideal.depth (MvPolynomial.idealOfVars V R)
        (ModuleCat.of (MvPolynomial V R) (G.EdgeRing R))).toNat := (rfl)

private noncomputable def uliftGraph (G : SimpleGraph V) : SimpleGraph (ULift.{v} V) :=
  G.comap ULift.down

private def uliftGraphIso (G : SimpleGraph V) : G ≃g G.uliftGraph where
  toEquiv := Equiv.ulift.symm
  map_rel_iff' := Iff.rfl

private noncomputable def mvPolyULiftRingEquiv (k : Type v) [CommSemiring k] :
    MvPolynomial V k ≃+* MvPolynomial (ULift.{v} V) (ULift.{u} k) :=
  (MvPolynomial.mapEquiv V (ULift.ringEquiv : ULift.{u} k ≃+* k).symm).trans
    (MvPolynomial.renameEquiv (ULift.{u} k) Equiv.ulift.symm).toRingEquiv

private lemma mvPolyULiftRingEquiv_X (k : Type v) [CommSemiring k] (x : V) :
    mvPolyULiftRingEquiv k (MvPolynomial.X x) = MvPolynomial.X (ULift.up x) := by
  simp [mvPolyULiftRingEquiv]

private lemma map_mvPolyULiftRingEquiv_edgeIdeal (k : Type v) [CommRing k] (G : SimpleGraph V) :
    Ideal.map (mvPolyULiftRingEquiv k).toRingHom (G.edgeIdeal k) =
      G.uliftGraph.edgeIdeal (ULift.{u} k) :=
  map_edgeIdeal_of_ringEquiv G.uliftGraphIso (mvPolyULiftRingEquiv k) (mvPolyULiftRingEquiv_X k)

private lemma map_mvPolyULiftRingEquiv_idealOfVars (k : Type v) [CommRing k] :
    Ideal.map (mvPolyULiftRingEquiv (V := V) k).toRingHom (MvPolynomial.idealOfVars V k) =
      MvPolynomial.idealOfVars (ULift.{v} V) (ULift.{u} k) := by
  rw [MvPolynomial.idealOfVars, MvPolynomial.idealOfVars, Ideal.map_span]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_range, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨ULift.up a, (mvPolyULiftRingEquiv_X k a).symm⟩
  · rintro ⟨⟨a⟩, rfl⟩
    exact ⟨MvPolynomial.X a, ⟨a, rfl⟩, mvPolyULiftRingEquiv_X k a⟩

private lemma exists_pd_depth_eq_natCard (k : Type v) [Field k] [Finite V] (G : SimpleGraph V) :
    ∃ (p d : ℕ),
      projectiveDimension (ModuleCat.of (MvPolynomial V k) (G.EdgeRing k)) = (p : WithBot ℕ∞) ∧
      Ideal.depth (MvPolynomial.idealOfVars V k)
        (ModuleCat.of (MvPolynomial V k) (G.EdgeRing k)) = (d : ℕ∞) ∧
      p + d = Nat.card V := by
  let V' := ULift.{v} V
  let k' := ULift.{u} k
  have : Fintype V' := Fintype.ofFinite V'
  let _ := TauCeti.mvPolynomialGradedAlgebra V' k'
  let M' := TauCeti.quotientIdealObj V' k'
    (G.uliftGraph.edgeIdeal k') (G.uliftGraph.isHomogeneous_edgeIdeal k')
  have : Nontrivial M' := G.uliftGraph.instNontrivialEdgeRing k'
  have hpd_ne_bot : TauCeti.polyPd M' ≠ ⊥ := fun hbot ↦ by
    have hsub : Subsingleton M' := (TauCeti.polyPd_eq_bot_iff M').mp hbot
    exact not_subsingleton M' hsub
  obtain ⟨p, hp⟩ := WithBot.ne_bot_iff_exists.mp hpd_ne_bot
  have hpd' : projectiveDimension (ModuleCat.of (MvPolynomial V' k') (G.uliftGraph.EdgeRing k')) =
      (p : WithBot ℕ∞) := by
    have h := TauCeti.polyPd_eq_projectiveDimension M'
    rw [← hp] at h
    exact h.symm
  have hab := TauCeti.polyPd_add_depth_eq_card M'
  rw [← hp] at hab
  change (p : WithBot ℕ∞) +
    (Ideal.depth (MvPolynomial.idealOfVars V' k')
      (ModuleCat.of (MvPolynomial V' k') (G.uliftGraph.EdgeRing k')) : WithBot ℕ∞) =
    (Fintype.card V' : WithBot ℕ∞) at hab
  have hdep_ne_top : Ideal.depth (MvPolynomial.idealOfVars V' k')
      (ModuleCat.of (MvPolynomial V' k') (G.uliftGraph.EdgeRing k')) ≠ ⊤ := by
    intro htop
    rw [htop] at hab
    exact (ENat.natCast_ne_top (Fintype.card V')) (WithBot.coe_inj.mp hab.symm)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hdep_ne_top
  rw [← hd] at hab
  have hsum : p + d = Nat.card V := by
    have hsum' : p + d = Fintype.card V' := by exact_mod_cast hab
    rwa [← Nat.card_eq_fintype_card, Nat.card_ulift] at hsum'
  have hpdV : projectiveDimension (ModuleCat.of (MvPolynomial V k) (G.EdgeRing k)) =
      (p : WithBot ℕ∞) := by
    rw [projectiveDimension_quotient_of_ringEquiv (mvPolyULiftRingEquiv k) (G.edgeIdeal k),
      map_mvPolyULiftRingEquiv_edgeIdeal]
    exact hpd'
  have hdepV : Ideal.depth (MvPolynomial.idealOfVars V k)
      (ModuleCat.of (MvPolynomial V k) (G.EdgeRing k)) = (d : ℕ∞) := by
    rw [ideal_depth_quotient_of_ringEquiv (mvPolyULiftRingEquiv k)
      (MvPolynomial.idealOfVars V k) (G.edgeIdeal k),
      map_mvPolyULiftRingEquiv_idealOfVars, map_mvPolyULiftRingEquiv_edgeIdeal]
    exact hd.symm
  exact ⟨p, d, hpdV, hdepV, hsum⟩

/-- Coercing `G.edgeRingProjDim k` to `WithBot ℕ∞` recovers the categorical projective dimension
of `G.EdgeRing k` over `MvPolynomial V k`. -/
@[simp] theorem coe_edgeRingProjDim (k : Type v) [Field k] [Finite V] (G : SimpleGraph V) :
    (G.edgeRingProjDim k : WithBot ℕ∞) =
      projectiveDimension (ModuleCat.of (MvPolynomial V k) (G.EdgeRing k)) := by
  obtain ⟨p, _, hp, -, -⟩ := G.exists_pd_depth_eq_natCard k
  rw [edgeRingProjDim_def, hp]
  rfl

/-- Coercing `G.edgeRingDepth k` to `ℕ∞` recovers `Ideal.depth (MvPolynomial.idealOfVars V k)` of
`G.EdgeRing k` over `MvPolynomial V k`. -/
@[simp] theorem coe_edgeRingDepth (k : Type v) [Field k] [Finite V] (G : SimpleGraph V) :
    (G.edgeRingDepth k : ℕ∞) =
      Ideal.depth (MvPolynomial.idealOfVars V k)
        (ModuleCat.of (MvPolynomial V k) (G.EdgeRing k)) := by
  obtain ⟨_, d, -, hd, -⟩ := G.exists_pd_depth_eq_natCard k
  rw [edgeRingDepth_def, hd, ENat.toNat_natCast]

/-- When `V` and `k` share a universe `u`, coercing `G.edgeRingProjDim k` to `WithBot ℕ` agrees
with `TauCeti.polyPd` of the graded quotient `TauCeti.quotientIdealObj V k (G.edgeIdeal k) _`. -/
@[simp] theorem coe_edgeRingProjDim_eq_polyPd (k : Type u) [Field k] [Finite V]
    (G : SimpleGraph V) :
    (G.edgeRingProjDim k : WithBot ℕ) =
      TauCeti.polyPd
        (TauCeti.quotientIdealObj V k (G.edgeIdeal k) (G.isHomogeneous_edgeIdeal k)) := by
  let M := TauCeti.quotientIdealObj V k (G.edgeIdeal k) (G.isHomogeneous_edgeIdeal k)
  have h := TauCeti.polyPd_eq_projectiveDimension M
  change ((TauCeti.polyPd M).map (Nat.cast : ℕ → ℕ∞) : WithBot ℕ∞) =
    projectiveDimension (ModuleCat.of (MvPolynomial V k) (G.EdgeRing k)) at h
  rw [← coe_edgeRingProjDim] at h
  cases hM : TauCeti.polyPd M with
  | bot =>
    rw [hM] at h
    exact absurd h.symm WithBot.coe_ne_bot
  | coe d =>
    rw [hM, WithBot.map_coe] at h
    have hd : d = G.edgeRingProjDim k := by exact_mod_cast h
    exact congrArg (fun n : ℕ ↦ (n : WithBot ℕ)) hd.symm

end HomologicalInvariants

/-! ### 3. Graded Auslander–Buchsbaum, Positive Depth, Isomorphism, and Disjoint Sums -/

section AuslanderBuchsbaumAndDisjointSum
universe u₁ u₂ v
variable {V : Type u₁} {W : Type u₂}

/-- **Graded Auslander–Buchsbaum formula for graph edge rings**: for every simple graph `G` on a
finite vertex type `V` and field `k`, `G.edgeRingProjDim k + G.edgeRingDepth k = Nat.card V`. -/
theorem edgeRingProjDim_add_edgeRingDepth (k : Type v) [Field k] [Finite V] (G : SimpleGraph V) :
    G.edgeRingProjDim k + G.edgeRingDepth k = Nat.card V := by
  obtain ⟨p, d, hp, hd, hsum⟩ := G.exists_pd_depth_eq_natCard k
  have hp' : G.edgeRingProjDim k = p := by
    have := G.coe_edgeRingProjDim k
    rw [hp] at this
    exact_mod_cast this
  have hd' : G.edgeRingDepth k = d := by
    have := G.coe_edgeRingDepth k
    rw [hd] at this
    exact_mod_cast this
  rwa [hp', hd']

/-- `Fintype.card` form of `SimpleGraph.edgeRingProjDim_add_edgeRingDepth`. -/
theorem edgeRingProjDim_add_edgeRingDepth_eq_card (k : Type v) [Field k] [Fintype V]
    (G : SimpleGraph V) :
    G.edgeRingProjDim k + G.edgeRingDepth k = Fintype.card V := by
  rw [edgeRingProjDim_add_edgeRingDepth, Nat.card_eq_fintype_card]

/-- Hilbert syzygy bound for edge rings: `G.edgeRingProjDim k ≤ Nat.card V`. -/
theorem edgeRingProjDim_le_natCard (k : Type v) [Field k] [Finite V] (G : SimpleGraph V) :
    G.edgeRingProjDim k ≤ Nat.card V := by
  have := G.edgeRingProjDim_add_edgeRingDepth k
  omega

/-- `Fintype.card` form of `SimpleGraph.edgeRingProjDim_le_natCard`. -/
theorem edgeRingProjDim_le_card (k : Type v) [Field k] [Fintype V] (G : SimpleGraph V) :
    G.edgeRingProjDim k ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact G.edgeRingProjDim_le_natCard k

/-- `G.edgeRingDim k` is at most `Nat.card V`. -/
theorem edgeRingDim_le_natCard (k : Type v) [Field k] [Finite V] (G : SimpleGraph V) :
    G.edgeRingDim k ≤ Nat.card V := by
  rw [edgeRingDim_eq_indepNum]
  exact G.indepNum_le_natCard

/-- **Positive depth of nonempty edge rings**: over any field `k` and nonempty finite vertex type
`V`, the homogeneous maximal ideal `MvPolynomial.idealOfVars V k` is never an associated prime of
`G.EdgeRing k`, so `1 ≤ G.edgeRingDepth k`. -/
theorem one_le_edgeRingDepth (k : Type v) [Field k] [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.edgeRingDepth k := by
  by_contra hlt
  have h0 : G.edgeRingDepth k = 0 := by omega
  have hdep0 : Ideal.depth (MvPolynomial.idealOfVars V k)
      (ModuleCat.of (MvPolynomial V k) (G.EdgeRing k)) = 0 := by
    rw [← coe_edgeRingDepth, h0]; rfl
  rw [Ideal.depth, ModuleCat.depth_eq_zero_iff_nontrivial_linearMap] at hdep0
  let S := MvPolynomial V k
  let m := MvPolynomial.idealOfVars V k
  have hsub : Subsingleton (Shrink.{max u₁ v} (S ⧸ m) →ₗ[S] G.EdgeRing k) := by
    refine (LinearEquiv.congrLeft (G.EdgeRing k) S
      (Shrink.linearEquiv.{max u₁ v} S (S ⧸ m))).subsingleton_congr.mpr ?_
    refine subsingleton_of_forall_eq 0 fun φ ↦ LinearMap.ext fun q ↦ ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hr : Ideal.Quotient.mk m r = r • Ideal.Quotient.mk m (1 : S) := by
      change Ideal.Quotient.mk m r = Ideal.Quotient.mk m r * Ideal.Quotient.mk m 1
      rw [← map_mul, mul_one]
    rw [hr, map_smul, LinearMap.zero_apply]
    suffices h1 : φ (Ideal.Quotient.mk m (1 : S)) = 0 by rw [h1, smul_zero]
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (φ (Ideal.Quotient.mk m (1 : S)))
    suffices hmem : f ∈ G.edgeIdeal k by
      rw [← hf, Ideal.Quotient.eq_zero_iff_mem]
      exact hmem
    by_contra hnot
    classical
    rw [mem_edgeIdeal_iff] at hnot
    push Not at hnot
    obtain ⟨d, hd_supp, hd_indep⟩ := hnot
    have hmul : ∀ u : V, MvPolynomial.X u * f ∈ G.edgeIdeal k := fun u ↦ by
      have hx0 : (MvPolynomial.X u : S) • Ideal.Quotient.mk m (1 : S) = 0 := by
        change Ideal.Quotient.mk m (MvPolynomial.X u * 1) = 0
        rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_range_self u)
      have hφ0 : φ ((MvPolynomial.X u : S) • Ideal.Quotient.mk m (1 : S)) = 0 := by
        rw [hx0, map_zero]
      rw [map_smul, ← hf] at hφ0
      exact Ideal.Quotient.eq_zero_iff_mem.mp hφ0
    by_cases hd0 : d = 0
    · subst hd0
      obtain ⟨v⟩ := ‹Nonempty V›
      have hcoeff : (MvPolynomial.X v * f).coeff (Finsupp.single v 1) ≠ 0 := by
        have h0c : (MvPolynomial.X v * f).coeff (Finsupp.single v 1 + 0) ≠ 0 := by
          rw [MvPolynomial.coeff_X_mul]
          exact MvPolynomial.mem_support_iff.mp hd_supp
        rwa [add_zero] at h0c
      have hm_supp : Finsupp.single v 1 ∈ (MvPolynomial.X v * f).support :=
        MvPolynomial.mem_support_iff.mpr hcoeff
      have hind : G.IsIndepSet ((Finsupp.single v 1).support : Set V) := by
        rw [Finsupp.support_single v one_ne_zero, Finset.coe_singleton,
          ← mem_indepLowerSet_iff]
        exact G.singleton_mem_indepLowerSet v
      exact (mem_edgeIdeal_iff.mp (hmul v)) _ hm_supp hind
    · obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hd0
      have hcoeff : (MvPolynomial.X v * f).coeff (Finsupp.single v 1 + d) ≠ 0 := by
        rw [MvPolynomial.coeff_X_mul]
        exact MvPolynomial.mem_support_iff.mp hd_supp
      have hm_supp : Finsupp.single v 1 + d ∈ (MvPolynomial.X v * f).support :=
        MvPolynomial.mem_support_iff.mpr hcoeff
      have hsupp_eq : (Finsupp.single v 1 + d).support = d.support := by
        ext u
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply]
        by_cases huv : u = v
        · subst huv
          have hdv : d u ≠ 0 := Finsupp.mem_support_iff.mp hv
          simp [hdv]
        · have h0u : (Finsupp.single v 1) u = 0 := Finsupp.single_eq_of_ne huv
          rw [h0u, zero_add]
      exact (mem_edgeIdeal_iff.mp (hmul v)) _ hm_supp (hsupp_eq ▸ hd_indep)
  exact not_subsingleton _ hsub

/-- Over a nonempty finite vertex type `V`, `G.edgeRingProjDim k < Nat.card V`. -/
theorem edgeRingProjDim_lt_natCard (k : Type v) [Field k] [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    G.edgeRingProjDim k < Nat.card V := by
  have hsum := G.edgeRingProjDim_add_edgeRingDepth k
  have hpos := G.one_le_edgeRingDepth k
  omega

/-- `Fintype.card` form of `SimpleGraph.edgeRingProjDim_lt_natCard`. -/
theorem edgeRingProjDim_lt_card (k : Type v) [Field k] [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    G.edgeRingProjDim k < Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact G.edgeRingProjDim_lt_natCard k

/-- Over a field `k` and `[Finite V]`, the edgeless graph `⊥` has projective dimension `0`. -/
@[simp] theorem edgeRingProjDim_bot (k : Type v) [Field k] [Finite V] :
    (⊥ : SimpleGraph V).edgeRingProjDim k = 0 := by
  let S := MvPolynomial V k
  have hiso : ModuleCat.of S ((⊥ : SimpleGraph V).EdgeRing k) ≅ ModuleCat.of S S :=
    ((Submodule.quotEquivOfEqBot _ (edgeIdeal_bot k)).trans
      (LinearEquiv.refl S S)).toModuleIso
  have hle : projectiveDimension (ModuleCat.of S ((⊥ : SimpleGraph V).EdgeRing k)) ≤ 0 := by
    rw [projectiveDimension_eq_of_iso hiso]
    exact Projective.projectiveDimension_le_zero (ModuleCat.of S S)
  rw [← coe_edgeRingProjDim] at hle
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle)

/-- Over a field `k` and `[Finite V]`, the edgeless graph `⊥` has depth `Nat.card V`. -/
@[simp] theorem edgeRingDepth_bot (k : Type v) [Field k] [Finite V] :
    (⊥ : SimpleGraph V).edgeRingDepth k = Nat.card V := by
  have := (⊥ : SimpleGraph V).edgeRingProjDim_add_edgeRingDepth k
  rw [edgeRingProjDim_bot, zero_add] at this
  exact this

/-- On an empty vertex type `[IsEmpty V]`, every graph has projective dimension `0`. -/
@[simp] theorem edgeRingProjDim_of_isEmpty (k : Type v) [Field k] [IsEmpty V]
    (G : SimpleGraph V) :
    G.edgeRingProjDim k = 0 := by
  have := G.edgeRingProjDim_le_natCard k
  rw [Nat.card_eq_zero.mpr (Or.inl ‹IsEmpty V›)] at this
  omega

/-- On an empty vertex type `[IsEmpty V]`, every graph has depth `0`. -/
@[simp] theorem edgeRingDepth_of_isEmpty (k : Type v) [Field k] [IsEmpty V]
    (G : SimpleGraph V) :
    G.edgeRingDepth k = 0 := by
  have := G.edgeRingProjDim_add_edgeRingDepth k
  rw [edgeRingProjDim_of_isEmpty, Nat.card_eq_zero.mpr (Or.inl ‹IsEmpty V›), zero_add] at this
  exact this

/-- Graph isomorphisms preserve `SimpleGraph.edgeRingDim`. -/
theorem Iso.edgeRingDim_eq (R : Type v) [CommRing R]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeRingDim R = H.edgeRingDim R := by
  rw [edgeRingDim_def, edgeRingDim_def, ringKrullDim_edgeRing_eq_of_iso R e]

/-- Graph isomorphisms preserve `SimpleGraph.edgeRingDepth` across arbitrary vertex universes. -/
theorem Iso.edgeRingDepth_eq (k : Type v) [Field k] [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeRingDepth k = H.edgeRingDepth k := by
  let eR : MvPolynomial V k ≃+* MvPolynomial W k :=
    (MvPolynomial.renameEquiv k e.toEquiv).toRingEquiv
  have hI : Ideal.map eR.toRingHom (G.edgeIdeal k) = H.edgeIdeal k :=
    map_rename_edgeIdeal_of_iso k e
  have hm : Ideal.map eR.toRingHom (MvPolynomial.idealOfVars V k) =
      MvPolynomial.idealOfVars W k :=
    map_idealOfVars_of_ringEquiv e.toEquiv eR fun x ↦ by simp [eR]
  have hdep : (G.edgeRingDepth k : ℕ∞) = (H.edgeRingDepth k : ℕ∞) := by
    rw [coe_edgeRingDepth, coe_edgeRingDepth,
      ideal_depth_quotient_of_ringEquiv eR (MvPolynomial.idealOfVars V k) (G.edgeIdeal k),
      hm, hI]
  exact_mod_cast hdep

/-- Graph isomorphisms preserve `SimpleGraph.edgeRingProjDim` across arbitrary vertex universes. -/
theorem Iso.edgeRingProjDim_eq (k : Type v) [Field k] [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeRingProjDim k = H.edgeRingProjDim k := by
  have hG := G.edgeRingProjDim_add_edgeRingDepth k
  have hH := H.edgeRingProjDim_add_edgeRingDepth k
  have hcard : Nat.card V = Nat.card W := Nat.card_congr e.toEquiv
  have hdep := e.edgeRingDepth_eq k
  omega

/-- `SimpleGraph.edgeRingDim` is additive on disjoint sums `G ⊕g H`. -/
theorem edgeRingDim_sum (k : Type v) [Field k] [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).edgeRingDim k = G.edgeRingDim k + H.edgeRingDim k := by
  rw [edgeRingDim_eq_indepNum, edgeRingDim_eq_indepNum, edgeRingDim_eq_indepNum]
  exact indepNum_sum_eq_add G H

/-- **Disjoint-sum additivity of projective dimension**: `(G ⊕g H).edgeRingProjDim k` equals
`G.edgeRingProjDim k + H.edgeRingProjDim k`. -/
@[simp] theorem edgeRingProjDim_sum (k : Type v) [Field k] [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).edgeRingProjDim k = G.edgeRingProjDim k + H.edgeRingProjDim k := by
  let V' := ULift.{max u₂ v} V
  let W' := ULift.{max u₁ v} W
  let k' := ULift.{max u₁ u₂} k
  let G' : SimpleGraph V' := G.comap ULift.down
  let H' : SimpleGraph W' := H.comap ULift.down
  let eG : G ≃g G' := { toEquiv := Equiv.ulift.symm, map_rel_iff' := Iff.rfl }
  let eH : H ≃g H' := { toEquiv := Equiv.ulift.symm, map_rel_iff' := Iff.rfl }
  let eGH : G ⊕g H ≃g G' ⊕g H' := Iso.sumCongr eG eH
  have hUk : ∀ {U : Type (max u₁ (max u₂ v))} [Finite U] (K : SimpleGraph U),
      K.edgeRingProjDim k = K.edgeRingProjDim k' := fun {U} _ K ↦ by
    let eK : MvPolynomial U k ≃+* MvPolynomial U k' :=
      MvPolynomial.mapEquiv U (ULift.ringEquiv : k' ≃+* k).symm
    have hIK : Ideal.map eK.toRingHom (K.edgeIdeal k) = K.edgeIdeal k' :=
      map_edgeIdeal_of_ringEquiv Iso.refl eK fun x ↦ by simp [eK]
    have hmK : Ideal.map eK.toRingHom (MvPolynomial.idealOfVars U k) =
        MvPolynomial.idealOfVars U k' :=
      map_idealOfVars_of_ringEquiv (Equiv.refl U) eK fun x ↦ by simp [eK]
    have hdep : (K.edgeRingDepth k : ℕ∞) = (K.edgeRingDepth k' : ℕ∞) := by
      rw [coe_edgeRingDepth, coe_edgeRingDepth,
        ideal_depth_quotient_of_ringEquiv eK (MvPolynomial.idealOfVars U k) (K.edgeIdeal k),
        hmK, hIK]
    have hdk : K.edgeRingDepth k = K.edgeRingDepth k' := by exact_mod_cast hdep
    have h1 := K.edgeRingProjDim_add_edgeRingDepth k
    have h2 := K.edgeRingProjDim_add_edgeRingDepth k'
    omega
  rw [eGH.edgeRingProjDim_eq k, eG.edgeRingProjDim_eq k, eH.edgeRingProjDim_eq k,
    hUk (G' ⊕g H'), hUk G', hUk H']
  have hdisj := TauCeti.polyPd_quotientIdealObj_disjointSum
    (G'.edgeIdeal k') (G'.isHomogeneous_edgeIdeal k')
    (H'.edgeIdeal k') (H'.isHomogeneous_edgeIdeal k')
  have heq : TauCeti.polyPd (TauCeti.quotientIdealObj (V' ⊕ W') k'
      ((G' ⊕g H').edgeIdeal k') ((G' ⊕g H').isHomogeneous_edgeIdeal k')) =
      TauCeti.polyPd (TauCeti.quotientIdealObj V' k' (G'.edgeIdeal k')
        (G'.isHomogeneous_edgeIdeal k')) +
      TauCeti.polyPd (TauCeti.quotientIdealObj W' k' (H'.edgeIdeal k')
        (H'.isHomogeneous_edgeIdeal k')) :=
    (TauCeti.polyPd_of_iso (eqToIso (by congr 1; exact edgeIdeal_sum k' G' H'))).trans hdisj
  rw [← coe_edgeRingProjDim_eq_polyPd, ← coe_edgeRingProjDim_eq_polyPd,
    ← coe_edgeRingProjDim_eq_polyPd] at heq
  exact_mod_cast heq

/-- **Disjoint-sum additivity of depth**: `(G ⊕g H).edgeRingDepth k` equals
`G.edgeRingDepth k + H.edgeRingDepth k`. -/
@[simp] theorem edgeRingDepth_sum (k : Type v) [Field k] [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).edgeRingDepth k = G.edgeRingDepth k + H.edgeRingDepth k := by
  have hGH := (G ⊕g H).edgeRingProjDim_add_edgeRingDepth k
  have hG := G.edgeRingProjDim_add_edgeRingDepth k
  have hH := H.edgeRingProjDim_add_edgeRingDepth k
  rw [edgeRingProjDim_sum, Nat.card_sum] at hGH
  omega

end AuslanderBuchsbaumAndDisjointSum

/-! ### 4. Minimal Vertex-Cover and Degree Bounds on Projective Dimension -/

section MinimalVertexCoverBounds
universe u v
variable {V : Type u}

/-- Complement duality between minimal vertex covers and maximal independent sets: `Cᶜ` is a
minimal vertex cover of `G` if and only if `I` is a maximal independent set of `G`. -/
theorem isMinimalVertexCover_compl_iff {G : SimpleGraph V} {I : Set V} :
    G.IsMinimalVertexCover Iᶜ ↔ Maximal G.IsIndepSet I := by
  rw [isMinimalVertexCover_iff, Maximal, isVertexCover_compl]
  refine and_congr_right fun _ ↦ ⟨fun hmin T hT hIT ↦ ?_, fun hmax D hD hDI ↦ ?_⟩
  · have hsub := hmin (isVertexCover_compl.mpr hT) (Set.compl_subset_compl.mpr hIT)
    exact Set.compl_subset_compl.mp hsub
  · have hsub := hmax (isIndepSet_compl_iff_isVertexCover.mpr hD)
      (Set.subset_compl_comm.mp hDI)
    exact Set.compl_subset_comm.mp hsub

private lemma exists_subset_maximal_isIndepSet {W : Type*} [Finite W] {G : SimpleGraph W}
    {S : Set W} (hS : G.IsIndepSet S) :
    ∃ I : Set W, S ⊆ I ∧ Maximal G.IsIndepSet I := by
  obtain ⟨I, hSI, hIfacet⟩ := LowerSet.exists_subset_isFacet (mem_indepLowerSet_iff.mpr hS)
  obtain ⟨h1, h2⟩ := LowerSet.isFacet_iff.mp hIfacet
  exact ⟨I, hSI, ⟨mem_indepLowerSet_iff.mp h1, fun T hT ↦ h2 (mem_indepLowerSet_iff.mpr hT)⟩⟩

private lemma ncard_le_height_coordVarIdeal (k : Type v) [Field k] [Finite V] (C : Set V) :
    (C.ncard : ℕ∞) ≤ (MvPolynomial.coordVarIdeal k C).height := by
  let S := MvPolynomial V k
  let p := MvPolynomial.coordVarIdeal k C
  have hp : p.IsPrime := MvPolynomial.isPrime_coordVarIdeal k C
  let s : Finset V := C.toFinite.toFinset
  have hsC : (s : Set V) = C := Set.Finite.coe_toFinset _
  have hsmul : p • (⊤ : Submodule S S) < ⊤ := by
    rw [lt_top_iff_ne_top, smul_eq_mul, Ideal.mul_top]
    exact hp.ne_top
  have hann : Module.annihilator S S ≤ p := fun r hr ↦ by
    have h1 := Module.mem_annihilator.mp hr (1 : S)
    rw [smul_eq_mul, mul_one] at h1
    exact h1 ▸ p.zero_mem
  calc (C.ncard : ℕ∞)
      = (s.card : ℕ∞) := by rw [← hsC, Set.ncard_coe_finset]
    _ ≤ p.depth (ModuleCat.of S S) := by
        rw [Ideal.depth_eq_sSup_length_isRegular p (ModuleCat.of S S) hsmul]
        refine le_sSup ⟨s.toList.map (MvPolynomial.X : V → S),
          MvPolynomial.isRegular_map_X (R := k) s.toList s.nodup_toList,
          fun _ hr ↦ ?_, by simp [Finset.length_toList]⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        change MvPolynomial.X x ∈ MvPolynomial.coordVarIdeal k C
        rw [MvPolynomial.coordVarIdeal_def]
        exact Ideal.subset_span ⟨x, hsC ▸ Finset.mem_toList.mp hx, rfl⟩
    _ ≤ p.height :=
        p.depth_le_height (ModuleCat.of S S) p le_rfl hann

/-- **Minimal vertex-cover lower bound on projective dimension**: for every minimal vertex cover
`C : Set V` of a finite simple graph `G` and every field `k`, `C.ncard ≤ G.edgeRingProjDim k`. -/
theorem ncard_le_edgeRingProjDim_of_isMinimalVertexCover (k : Type v) [Field k] [Finite V]
    {G : SimpleGraph V} {C : Set V} (hC : G.IsMinimalVertexCover C) :
    C.ncard ≤ G.edgeRingProjDim k := by
  let S := MvPolynomial V k
  let p := MvPolynomial.coordVarIdeal k C
  have hp_def : p = Ideal.span (MvPolynomial.X '' C) := MvPolynomial.coordVarIdeal_def k C
  have hp : p.IsPrime := MvPolynomial.isPrime_coordVarIdeal k C
  let Rp := Localization.AtPrime p
  have : IsRegularLocalRing Rp := IsRegularRing.isRegularLocalRing_localization p
  have hle : G.edgeIdeal k ≤ p := by
    rw [edgeIdeal_le_prime_iff hp]
    intro u v hadj
    rcases hC.isVertexCover hadj with hu | hv
    · left; change MvPolynomial.X u ∈ MvPolynomial.coordVarIdeal k C
      rw [MvPolynomial.coordVarIdeal_def]; exact Ideal.subset_span ⟨u, hu, rfl⟩
    · right; change MvPolynomial.X v ∈ MvPolynomial.coordVarIdeal k C
      rw [MvPolynomial.coordVarIdeal_def]; exact Ideal.subset_span ⟨v, hv, rfl⟩
  have hmap_eq : Ideal.map (algebraMap S Rp) (G.edgeIdeal k) = Ideal.map (algebraMap S Rp) p := by
    refine le_antisymm (Ideal.map_mono hle) ?_
    have hsub_comap : Ideal.span (MvPolynomial.X '' C) ≤
        Ideal.comap (algebraMap S Rp) (Ideal.map (algebraMap S Rp) (G.edgeIdeal k)) := by
      rw [Ideal.span_le]
      rintro _ ⟨z, hzC, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      have hex : ∃ w ∉ C, G.Adj w z := by
        by_contra hall
        push Not at hall
        have hcov : G.IsVertexCover (C \ {z}) := by
          intro a b hadj
          by_cases ha : a = z
          · subst ha
            exact Or.inr ⟨by_contra fun hbC ↦ hall b hbC hadj.symm, hadj.ne.symm⟩
          · by_cases hb : b = z
            · subst hb
              exact Or.inl ⟨by_contra fun haC ↦ hall a haC hadj, hadj.ne⟩
            · rcases hC.isVertexCover hadj with haC | hbC
              · exact Or.inl ⟨haC, ha⟩
              · exact Or.inr ⟨hbC, hb⟩
        have hsub := (isMinimalVertexCover_iff.mp hC).2 hcov Set.sdiff_subset
        exact (hsub hzC).2 rfl
      obtain ⟨w, hwC, hadj⟩ := hex
      have hXw : (MvPolynomial.X w : S) ∈ p.primeCompl := by
        change MvPolynomial.X w ∉ MvPolynomial.coordVarIdeal k C
        rw [MvPolynomial.mem_coordVarIdeal_iff]
        intro hmem
        classical
        have hsupp : Finsupp.single w 1 ∈ (MvPolynomial.X w : S).support := by
          rw [MvPolynomial.X, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
          exact Finset.mem_singleton_self _
        obtain ⟨i, hiC, hne⟩ := hmem _ hsupp
        have hiw : i = w := by
          by_contra h
          exact hne (Finsupp.single_eq_of_ne h)
        exact hwC (hiw ▸ hiC)
      obtain ⟨u_unit, hu_unit⟩ := IsLocalization.map_units Rp ⟨MvPolynomial.X w, hXw⟩
      have hprod : algebraMap S Rp (MvPolynomial.X w * MvPolynomial.X z) ∈
          Ideal.map (algebraMap S Rp) (G.edgeIdeal k) :=
        Ideal.mem_map_of_mem _ (G.mul_X_mem_edgeIdeal_of_adj k hadj)
      rw [map_mul, ← hu_unit] at hprod
      have hinv := Ideal.mul_mem_left _ (↑u_unit⁻¹ : Rp) hprod
      rwa [← mul_assoc, Units.inv_mul, one_mul] at hinv
    exact Ideal.map_le_iff_le_comap.mpr (hp_def.trans_le hsub_comap)
  have heq_max : (G.edgeIdeal k).localized' Rp p.primeCompl (Algebra.linearMap S Rp) =
      IsLocalRing.maximalIdeal Rp := by
    rw [Ideal.localized'_eq_map, hmap_eq, IsLocalization.AtPrime.map_eq_maximalIdeal p Rp]
  let eLoc : (ModuleCat.of S (G.EdgeRing k)).localizedModule p.primeCompl ≅
      ModuleCat.of Rp (Shrink.{max u v} (Rp ⧸ IsLocalRing.maximalIdeal Rp)) := by
    let e1 := Shrink.linearEquiv.{max u v} Rp (LocalizedModule p.primeCompl (G.EdgeRing k))
    let e2 := (IsLocalizedModule.linearEquiv p.primeCompl
      (LocalizedModule.mkLinearMap p.primeCompl (S ⧸ G.edgeIdeal k))
      ((G.edgeIdeal k).toLocalizedQuotient' Rp p.primeCompl (Algebra.linearMap S Rp)))
      |>.extendScalarsOfIsLocalization p.primeCompl Rp
    exact ((e1.trans e2).trans ((Submodule.quotEquivOfEq _ _ heq_max).trans
      (Shrink.linearEquiv.{max u v} Rp _).symm)).toModuleIso
  have hpd_le : (C.ncard : WithBot ℕ∞) ≤ (G.edgeRingProjDim k : WithBot ℕ∞) := by
    calc (C.ncard : WithBot ℕ∞)
        ≤ (p.height : WithBot ℕ∞) := WithBot.coe_le_coe.mpr (ncard_le_height_coordVarIdeal k C)
      _ = ringKrullDim Rp := (IsLocalization.AtPrime.ringKrullDim_eq_height p Rp).symm
      _ = projectiveDimension
            (ModuleCat.of Rp (Shrink.{max u v} (Rp ⧸ IsLocalRing.maximalIdeal Rp))) :=
          TauCeti.IsRegularLocalRing.projectiveDimension_quotient_maximalIdeal_eq_ringKrullDim.symm
      _ = projectiveDimension ((ModuleCat.of S (G.EdgeRing k)).localizedModule p.primeCompl) :=
          (projectiveDimension_eq_of_iso eLoc).symm
      _ ≤ projectiveDimension (ModuleCat.of S (G.EdgeRing k)) :=
          ModuleCat.projectiveDimension_le_projectiveDimension_of_isLocalizedModule p.primeCompl _
      _ = (G.edgeRingProjDim k : WithBot ℕ∞) := (G.coe_edgeRingProjDim k).symm
  exact_mod_cast hpd_le

/-- `Finset.card` form of `SimpleGraph.ncard_le_edgeRingProjDim_of_isMinimalVertexCover`. -/
theorem card_le_edgeRingProjDim_of_isMinimalVertexCover (k : Type v) [Field k] [Finite V]
    {G : SimpleGraph V} {C : Finset V} (hC : G.IsMinimalVertexCover (C : Set V)) :
    C.card ≤ G.edgeRingProjDim k := by
  rw [← Set.ncard_coe_finset]
  exact ncard_le_edgeRingProjDim_of_isMinimalVertexCover k hC

/-- **Depth-at-most-dimension inequality for edge rings**: `G.edgeRingDepth k ≤ G.indepNum`. -/
theorem edgeRingDepth_le_indepNum (k : Type v) [Field k] [Finite V] (G : SimpleGraph V) :
    G.edgeRingDepth k ≤ G.indepNum := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hmax : Maximal G.IsIndepSet (s : Set V) := by
    refine ⟨hs.isIndepSet, fun T hT hsT ↦ ?_⟩
    have hle : T.ncard ≤ (s : Set V).ncard := by
      let t : Finset V := T.toFinite.toFinset
      have ht : (t : Set V) = T := Set.Finite.coe_toFinset _
      rw [← ht, Set.ncard_coe_finset, Set.ncard_coe_finset, hs.card_eq]
      exact (ht.symm ▸ hT).card_le_indepNum
    exact (Set.eq_of_subset_of_ncard_le hsT hle (Set.toFinite T)).symm.subset
  have hcov := ncard_le_edgeRingProjDim_of_isMinimalVertexCover k
    (isMinimalVertexCover_compl_iff.mpr hmax)
  have hcompl : (s : Set V).ncard + ((s : Set V)ᶜ).ncard = Nat.card V := by
    rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
      Set.union_compl_self, Set.ncard_univ]
  rw [Set.ncard_coe_finset, hs.card_eq] at hcompl
  have hab := G.edgeRingProjDim_add_edgeRingDepth k
  omega

/-- `G.edgeRingDepth k` is at most `G.edgeRingDim k`. -/
theorem edgeRingDepth_le_edgeRingDim (k : Type v) [Field k] [Finite V] (G : SimpleGraph V) :
    G.edgeRingDepth k ≤ G.edgeRingDim k := by
  rw [edgeRingDim_eq_indepNum]
  exact G.edgeRingDepth_le_indepNum k

/-- Over a field `k` and nonempty finite `V`, the complete graph `⊤` has edge-ring depth `1`. -/
@[simp] theorem edgeRingDepth_top (k : Type v) [Field k] [Finite V] [Nonempty V] :
    (⊤ : SimpleGraph V).edgeRingDepth k = 1 := by
  refine le_antisymm ?_ ((⊤ : SimpleGraph V).one_le_edgeRingDepth k)
  simpa using (⊤ : SimpleGraph V).edgeRingDepth_le_indepNum k

/-- Over a field `k` and nonempty finite `V`, the complete graph `⊤` has projective dimension
`Nat.card V - 1`. -/
@[simp] theorem edgeRingProjDim_top (k : Type v) [Field k] [Finite V] [Nonempty V] :
    (⊤ : SimpleGraph V).edgeRingProjDim k = Nat.card V - 1 := by
  have hab := (⊤ : SimpleGraph V).edgeRingProjDim_add_edgeRingDepth k
  rw [edgeRingDepth_top] at hab
  omega

/-- For every vertex `u` of a finite simple graph `G`, `(G.neighborSet u).ncard` is at most
`G.edgeRingProjDim k`. -/
theorem ncard_neighborSet_le_edgeRingProjDim (k : Type v) [Field k] [Finite V]
    (G : SimpleGraph V) (u : V) :
    (G.neighborSet u).ncard ≤ G.edgeRingProjDim k := by
  obtain ⟨I, huI, hmax⟩ := exists_subset_maximal_isIndepSet
    (mem_indepLowerSet_iff.mp (G.singleton_mem_indepLowerSet u))
  have hsub : G.neighborSet u ⊆ Iᶜ := fun w hwu hwI ↦
    hmax.1 (huI (Set.mem_singleton u)) hwI hwu.ne hwu
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (ncard_le_edgeRingProjDim_of_isMinimalVertexCover k
      (isMinimalVertexCover_compl_iff.mpr hmax))

/-- **Vertex-degree lower bound on projective dimension**: for every vertex `u` of `G`,
`G.degree u ≤ G.edgeRingProjDim k`. -/
theorem degree_le_edgeRingProjDim (k : Type v) [Field k] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.degree u ≤ G.edgeRingProjDim k := by
  rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  exact G.ncard_neighborSet_le_edgeRingProjDim k u

end MinimalVertexCoverBounds

/-! ### 5. Unmixedness and the Ravindra–Gitler–Valencia Cohen–Macaulay Bound -/

section RavindraGitlerValencia
universe u v
variable {V : Type u}

/-- **Unmixedness (well-coveredness) of Cohen–Macaulay edge rings**: if
`G.edgeRingDepth k = G.edgeRingDim k`, then every maximal independent set `I` of `G` satisfies
`I.ncard = G.indepNum`. -/
theorem ncard_eq_indepNum_of_edgeRingDepth_eq_edgeRingDim {k : Type v} [Field k] [Finite V]
    {G : SimpleGraph V} (hcm : G.edgeRingDepth k = G.edgeRingDim k) {I : Set V}
    (hI : Maximal G.IsIndepSet I) :
    I.ncard = G.indepNum := by
  rw [edgeRingDim_eq_indepNum] at hcm
  have hIle : I.ncard ≤ G.indepNum := by
    let s : Finset V := I.toFinite.toFinset
    have hs : (s : Set V) = I := Set.Finite.coe_toFinset _
    rw [← hs, Set.ncard_coe_finset]
    exact (hs.symm ▸ hI.1).card_le_indepNum
  have hcov := ncard_le_edgeRingProjDim_of_isMinimalVertexCover k
    (isMinimalVertexCover_compl_iff.mpr hI)
  have hcompl : I.ncard + (Iᶜ).ncard = Nat.card V := by
    rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
      Set.union_compl_self, Set.ncard_univ]
  have hab := G.edgeRingProjDim_add_edgeRingDepth k
  omega

private lemma indepNum_eq_of_forall_maximal_ncard_eq {W : Type u} [Finite W] {H : SimpleGraph W}
    {m : ℕ} (h : ∀ ⦃J : Set W⦄, Maximal H.IsIndepSet J → J.ncard = m) :
    H.indepNum = m := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := H.exists_isNIndepSet_indepNum
    obtain ⟨J, hsJ, hJ⟩ := exists_subset_maximal_isIndepSet hs.isIndepSet
    rw [← hs.card_eq, ← Set.ncard_coe_finset, ← h hJ]
    exact Set.ncard_le_ncard hsJ (Set.toFinite J)
  · obtain ⟨J, -, hJ⟩ := exists_subset_maximal_isIndepSet
      (mem_indepLowerSet_iff.mp H.empty_mem_indepLowerSet)
    rw [← h hJ]
    let t : Finset W := J.toFinite.toFinset
    have ht : (t : Set W) = J := Set.Finite.coe_toFinset _
    rw [← ht, Set.ncard_coe_finset]
    exact (ht.symm ▸ hJ.1).card_le_indepNum

private lemma maximal_insert_closedNbhd_compl {W : Type u} (G : SimpleGraph W) (u : W)
    {J : Set ↥{x : W | x ≠ u ∧ ¬ G.Adj u x}}
    (hJ : Maximal (G.induce {x : W | x ≠ u ∧ ¬ G.Adj u x}).IsIndepSet J) :
    Maximal G.IsIndepSet (insert u (Subtype.val '' J)) := by
  let U : Set W := {x : W | x ≠ u ∧ ¬ G.Adj u x}
  have hJ'_ind : G.IsIndepSet (insert u (Subtype.val '' J)) := by
    intro x hx y hy hxy hadj
    rcases hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hy with rfl | ⟨b, hb, rfl⟩
    · exact hxy rfl
    · exact b.2.2 hadj
    · exact a.2.2 hadj.symm
    · exact hJ.1 ha hb (fun h ↦ hxy (congrArg Subtype.val h)) hadj
  refine ⟨hJ'_ind, fun K hK hJK z hzK ↦ ?_⟩
  by_cases hzu : z = u
  · exact Or.inl hzu
  · have hzU : z ∈ U := ⟨hzu, fun hadj ↦ hK (hJK (Set.mem_insert u _)) hzK (Ne.symm hzu) hadj⟩
    let K_U : Set ↥U := {x : ↥U | x.1 ∈ K}
    have hKU_ind : (G.induce U).IsIndepSet K_U := fun a ha b hb hab hadj ↦
      hK ha hb (fun h ↦ hab (Subtype.ext h)) hadj
    have hJKU : J ⊆ K_U := fun a ha ↦ hJK (Or.inr ⟨a, ha, rfl⟩)
    exact Or.inr ⟨⟨z, hzU⟩, hJ.2 hKU_ind hJKU hzK, rfl⟩

private lemma maximal_union_isolated_induce {W : Type u} [Finite W] (G : SimpleGraph W)
    (U : Set W) :
    let W₀ : Set W := {z : W | z ∈ U ∧ ∀ y ∈ U, ¬ G.Adj z y}
    let U₁ : Set W := U \ W₀
    ∀ ⦃K : Set ↥U₁⦄, Maximal (G.induce U₁).IsIndepSet K →
      ∃ J : Set ↥U, Maximal (G.induce U).IsIndepSet J ∧ J.ncard = W₀.ncard + K.ncard := by
  intro W₀ U₁ K hK
  let J : Set ↥U := {x : ↥U | x.1 ∈ W₀ ∨ ∃ a ∈ K, a.1 = x.1}
  have hJ_ind : (G.induce U).IsIndepSet J := by
    intro x hx y hy hxy hadj
    rcases hx with hx0 | ⟨a, ha, hax⟩
    · exact hx0.2 y.1 y.2 hadj
    · rcases hy with hy0 | ⟨b, hb, hby⟩
      · exact hy0.2 x.1 x.2 hadj.symm
      · have hab : a ≠ b := fun h ↦ hxy (Subtype.ext (hax.symm.trans (h ▸ hby)))
        exact hK.1 ha hb hab (by change G.Adj a.1 b.1; rwa [hax, hby])
  have hJ_max : Maximal (G.induce U).IsIndepSet J := by
    refine ⟨hJ_ind, fun L hL hJL x hxL ↦ ?_⟩
    by_cases hx0 : x.1 ∈ W₀
    · exact Or.inl hx0
    · have hx1 : x.1 ∈ U₁ := ⟨x.2, hx0⟩
      let L₁ : Set ↥U₁ := {b : ↥U₁ | (⟨b.1, b.2.1⟩ : ↥U) ∈ L}
      have hL₁_ind : (G.induce U₁).IsIndepSet L₁ := fun a ha b hb hab hadj ↦
        hL ha hb (fun h ↦ hab (Subtype.ext (congrArg (Subtype.val : ↥U → W) h))) hadj
      have hKL₁ : K ⊆ L₁ := fun b hb ↦ hJL (Or.inr ⟨b, hb, rfl⟩)
      exact Or.inr ⟨⟨x.1, hx1⟩, hK.2 hL₁_ind hKL₁ hxL, rfl⟩
  have himg : Subtype.val '' J = W₀ ∪ Subtype.val '' K := by
    ext z; constructor
    · rintro ⟨x, hx0 | ⟨a, ha, hax⟩, rfl⟩
      · exact Or.inl hx0
      · exact Or.inr ⟨a, ha, hax⟩
    · rintro (hz0 | ⟨a, ha, rfl⟩)
      · exact ⟨⟨z, hz0.1⟩, Or.inl hz0, rfl⟩
      · exact ⟨⟨a.1, a.2.1⟩, Or.inr ⟨a, ha, rfl⟩, rfl⟩
  have hdisj : Disjoint W₀ (Subtype.val '' K) :=
    Set.disjoint_left.mpr fun z hz0 ⟨a, _, haz⟩ ↦ a.2.2 (haz ▸ hz0)
  refine ⟨J, hJ_max, ?_⟩
  rw [← Set.ncard_image_of_injective J Subtype.val_injective, himg,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective K Subtype.val_injective]

private lemma ravindra_strong_ind (n : ℕ) :
    ∀ {W : Type u} [Finite W] (G : SimpleGraph W),
      Nat.card W = n →
      (∀ ⦃I : Set W⦄, Maximal G.IsIndepSet I → I.ncard = G.indepNum) →
      (∀ v : W, ∃ w : W, G.Adj v w) →
      2 * G.indepNum ≤ Nat.card W := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ G hcard hwell hiso
    by_cases hneW : Nonempty W
    · have hset_ne : ((fun v : W ↦ (G.neighborSet v).ncard) '' Set.univ).Nonempty :=
        Set.image_nonempty.mpr Set.univ_nonempty
      obtain ⟨u, -, hu_eq⟩ := Nat.sInf_mem hset_ne
      have hu_min : ∀ v : W, (G.neighborSet u).ncard ≤ (G.neighborSet v).ncard := fun v ↦ by
        rw [show (G.neighborSet u).ncard = sInf _ from hu_eq]
        exact Nat.sInf_le ⟨v, Set.mem_univ v, rfl⟩
      let δ := (G.neighborSet u).ncard
      have hδ_pos : 1 ≤ δ := by
        obtain ⟨w, hwu⟩ := hiso u
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hwu⟩
      let U : Set W := {x : W | x ≠ u ∧ ¬ G.Adj u x}
      let H : SimpleGraph ↥U := G.induce U
      have hH_max : ∀ ⦃J : Set ↥U⦄, Maximal H.IsIndepSet J → J.ncard + 1 = G.indepNum := by
        intro J hJ
        have hu_notMem : u ∉ Subtype.val '' J := by rintro ⟨a, -, hau⟩; exact a.2.1 hau
        have hncard : (insert u (Subtype.val '' J)).ncard = J.ncard + 1 := by
          rw [Set.ncard_insert_of_notMem hu_notMem (Set.toFinite _),
            Set.ncard_image_of_injective J Subtype.val_injective]
        rw [← hncard, hwell (maximal_insert_closedNbhd_compl G u hJ)]
      let W₀ : Set W := {z : W | z ∈ U ∧ ∀ y ∈ U, ¬ G.Adj z y}
      let c := W₀.ncard
      let U₁ : Set W := U \ W₀
      let H' : SimpleGraph ↥U₁ := G.induce U₁
      have hH'_no_iso : ∀ x : ↥U₁, ∃ y : ↥U₁, H'.Adj x y := by
        rintro ⟨x, hxU, hxW₀⟩
        have hnot : ¬ ∀ y ∈ U, ¬ G.Adj x y := fun hall ↦ hxW₀ ⟨hxU, hall⟩
        push Not at hnot
        obtain ⟨y, hyU, hadj⟩ := hnot
        exact ⟨⟨y, hyU, fun ⟨_, hyall⟩ ↦ hyall x hxU hadj.symm⟩, hadj⟩
      have hH'_max : ∀ ⦃K : Set ↥U₁⦄, Maximal H'.IsIndepSet K →
          c + 1 + K.ncard = G.indepNum := fun K hK ↦ by
        obtain ⟨J, hJ_max, hJcard⟩ := maximal_union_isolated_induce G U hK
        rw [← hH_max hJ_max, hJcard]
        change W₀.ncard + 1 + K.ncard = W₀.ncard + K.ncard + 1
        ring
      obtain ⟨K₀, -, hK₀⟩ := exists_subset_maximal_isIndepSet
        (mem_indepLowerSet_iff.mp H'.empty_mem_indepLowerSet)
      have hc1_le : c + 1 ≤ G.indepNum := by
        have := hH'_max hK₀; omega
      have hH'_well : ∀ ⦃K : Set ↥U₁⦄, Maximal H'.IsIndepSet K → K.ncard = H'.indepNum := by
        have hm : ∀ ⦃K : Set ↥U₁⦄, Maximal H'.IsIndepSet K → K.ncard = G.indepNum - (c + 1) :=
          fun K hK ↦ by have := hH'_max hK; omega
        rw [indepNum_eq_of_forall_maximal_ncard_eq hm]
        exact hm
      have hH'_indep : c + 1 + H'.indepNum = G.indepNum := by
        rw [← hH'_well hK₀]
        exact hH'_max hK₀
      have hpart : 1 + δ + c + Nat.card ↥U₁ = Nat.card W := by
        let A : Set W := {u} ∪ G.neighborSet u
        have huN : u ∉ G.neighborSet u := G.loopless.irrefl u
        have hA : A.ncard = 1 + δ := by
          change ({u} ∪ G.neighborSet u).ncard = 1 + δ
          rw [Set.singleton_union, Set.ncard_insert_of_notMem huN (Set.toFinite _), add_comm]
        have hAU : Disjoint A U :=
          Set.disjoint_left.mpr fun x hx hxU ↦ hx.elim
            (fun hxu ↦ hxU.1 (Set.mem_singleton_iff.mp hxu)) (fun hxn ↦ hxU.2 hxn)
        have hAW₀ : Disjoint A W₀ := hAU.mono_right fun _ hz ↦ hz.1
        have hAU₁ : Disjoint (A ∪ W₀) U₁ :=
          Set.disjoint_left.mpr fun x hx ⟨hxU, hxW₀⟩ ↦ hx.elim
            (fun hxA ↦ Set.disjoint_left.mp hAU hxA hxU) (fun h ↦ hxW₀ h)
        have huniv : (A ∪ W₀) ∪ U₁ = Set.univ := by
          ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
          by_cases hxu : x = u
          · exact Or.inl (Or.inl (Or.inl (Set.mem_singleton_iff.mpr hxu)))
          · by_cases hxn : G.Adj u x
            · exact Or.inl (Or.inl (Or.inr hxn))
            · by_cases hx0 : x ∈ W₀
              · exact Or.inl (Or.inr hx0)
              · exact Or.inr ⟨⟨hxu, hxn⟩, hx0⟩
        have htot : ((A ∪ W₀) ∪ U₁).ncard = Nat.card W := by rw [huniv, Set.ncard_univ]
        rw [Set.ncard_union_eq hAU₁ (Set.toFinite _) (Set.toFinite _),
          Set.ncard_union_eq hAW₀ (Set.toFinite _) (Set.toFinite _), hA,
          ← Nat.card_coe_set_eq U₁] at htot
        exact htot
      have hlt : Nat.card ↥U₁ < n := by omega
      have hIH := ih (Nat.card ↥U₁) hlt H' rfl hH'_well hH'_no_iso
      by_cases hc0 : c = 0
      · omega
      · have hW₀_nbhd : ∀ z ∈ W₀, G.neighborSet z = G.neighborSet u := by
          intro z hz
          have hsub : G.neighborSet z ⊆ G.neighborSet u := by
            intro v hv
            by_cases hvu : v = u
            · subst hvu; exact (hz.1.2 hv.symm).elim
            · by_contra hnu
              exact hz.2 v ⟨hvu, hnu⟩ hv
          exact Set.eq_of_subset_of_ncard_le hsub (hu_min z) (Set.toFinite _)
        let Nu := G.neighborSet u
        obtain ⟨J₀, -, hJ₀⟩ := exists_subset_maximal_isIndepSet
          (mem_indepLowerSet_iff.mp (G.induce Nu).empty_mem_indepLowerSet)
        let J : Set W := Subtype.val '' J₀
        have hJ_sub : J ⊆ Nu := by rintro _ ⟨a, -, rfl⟩; exact a.2
        have hJ_le_δ : J.ncard ≤ δ := Set.ncard_le_ncard hJ_sub (Set.toFinite _)
        have hJ_ind : G.IsIndepSet J := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hadj
          exact hJ₀.1 ha hb (fun h ↦ hne (congrArg Subtype.val h)) hadj
        have hJ_ne : J.Nonempty := by
          obtain ⟨w, hw⟩ := hiso u
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          have hwJ₀ : (⟨w, hw⟩ : ↥Nu) ∈ J₀ :=
            hJ₀.2 (mem_indepLowerSet_iff.mp ((G.induce Nu).singleton_mem_indepLowerSet ⟨w, hw⟩))
              (fun a ha ↦ (Set.eq_empty_iff_forall_notMem.mp hempty a.1 ⟨a, ha, rfl⟩).elim)
              (Set.mem_singleton _)
          exact Set.eq_empty_iff_forall_notMem.mp hempty w ⟨⟨w, hw⟩, hwJ₀, rfl⟩
        obtain ⟨Istar, hJI, hIstar⟩ := exists_subset_maximal_isIndepSet hJ_ind
        have hIstar_card : Istar.ncard = G.indepNum := hwell hIstar
        obtain ⟨w₀, hw₀J⟩ := hJ_ne
        have hw₀Nu : w₀ ∈ Nu := hJ_sub hw₀J
        have hw₀I : w₀ ∈ Istar := hJI hw₀J
        have hu_not_I : u ∉ Istar := fun huI ↦
          hIstar.1 huI hw₀I hw₀Nu.ne hw₀Nu
        have hW₀_disj : Disjoint Istar W₀ := by
          refine Set.disjoint_left.mpr fun z hzI hz0 ↦ ?_
          have hzw₀ : G.Adj z w₀ := by
            change w₀ ∈ G.neighborSet z
            rwa [hW₀_nbhd z hz0]
          exact hIstar.1 hzI hw₀I hzw₀.ne hzw₀
        have hINu_eq : Istar ∩ Nu = J := by
          refine Set.Subset.antisymm (fun x ⟨hxI, hxNu⟩ ↦ ?_) (Set.subset_inter hJI hJ_sub)
          let L : Set ↥Nu := {a : ↥Nu | a.1 ∈ Istar}
          have hL_ind : (G.induce Nu).IsIndepSet L := fun a ha b hb hab hadj ↦
            hIstar.1 ha hb (fun h ↦ hab (Subtype.ext h)) hadj
          have hJ₀L : J₀ ⊆ L := fun a ha ↦ hJI ⟨a, ha, rfl⟩
          exact ⟨⟨x, hxNu⟩, hJ₀.2 hL_ind hJ₀L hxI, rfl⟩
        have hdiff_sub : Istar \ J ⊆ U₁ := by
          intro x ⟨hxI, hxJ⟩
          have hxNu : x ∉ Nu := fun h ↦ hxJ (hINu_eq ▸ ⟨hxI, h⟩)
          have hxu : x ≠ u := fun h ↦ hu_not_I (h ▸ hxI)
          exact ⟨⟨hxu, hxNu⟩, fun hx0 ↦ Set.disjoint_left.mp hW₀_disj hxI hx0⟩
        let Kstar : Set ↥U₁ := {a : ↥U₁ | a.1 ∈ Istar \ J}
        have hKstar_ind : H'.IsIndepSet Kstar := fun a ha b hb hab hadj ↦
          hIstar.1 ha.1 hb.1 (fun h ↦ hab (Subtype.ext h)) hadj
        have hKstar_img : Subtype.val '' Kstar = Istar \ J := by
          ext x; exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, hdiff_sub hx⟩, hx, rfl⟩⟩
        have hdiff_le : (Istar \ J).ncard ≤ H'.indepNum := by
          rw [← hKstar_img, Set.ncard_image_of_injective Kstar Subtype.val_injective]
          let t : Finset ↥U₁ := Kstar.toFinite.toFinset
          have ht : (t : Set ↥U₁) = Kstar := Set.Finite.coe_toFinset _
          rw [← ht, Set.ncard_coe_finset]
          exact (ht.symm ▸ hKstar_ind).card_le_indepNum
        have hsplit : (Istar \ J).ncard + J.ncard = G.indepNum := by
          rw [← hIstar_card, ← Set.ncard_union_eq disjoint_sdiff_self_left
            (Set.toFinite _) (Set.toFinite _), Set.sdiff_union_of_subset hJI]
        omega
    · rw [not_nonempty_iff] at hneW
      rw [indepNum_of_isEmpty, Nat.card_eq_zero.mpr (Or.inl hneW)]

/-- **Ravindra's theorem on well-covered graphs**: if every maximal independent set of a finite
simple graph `G` has cardinality `G.indepNum` and `G` has no isolated vertices, then
`2 * G.indepNum ≤ Nat.card V`. -/
theorem two_mul_indepNum_le_natCard_of_maximal_indepSet_ncard_eq [Finite V] {G : SimpleGraph V}
    (hwell : ∀ ⦃I : Set V⦄, Maximal G.IsIndepSet I → I.ncard = G.indepNum)
    (hiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    2 * G.indepNum ≤ Nat.card V :=
  ravindra_strong_ind (Nat.card V) G rfl hwell hiso

/-- **Ravindra–Gitler–Valencia Cohen–Macaulay bound**: if `G.edgeRingDepth k = G.edgeRingDim k`
and `G` has no isolated vertices, then `2 * G.indepNum ≤ Nat.card V`. -/
theorem two_mul_indepNum_le_natCard_of_edgeRingDepth_eq_edgeRingDim {k : Type v} [Field k]
    [Finite V] {G : SimpleGraph V} (hcm : G.edgeRingDepth k = G.edgeRingDim k)
    (hiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    2 * G.indepNum ≤ Nat.card V :=
  two_mul_indepNum_le_natCard_of_maximal_indepSet_ncard_eq
    (fun _ hI ↦ ncard_eq_indepNum_of_edgeRingDepth_eq_edgeRingDim hcm hI) hiso

/-- `Fintype.card` form of
`SimpleGraph.two_mul_indepNum_le_natCard_of_edgeRingDepth_eq_edgeRingDim`. -/
theorem two_mul_indepNum_le_card_of_edgeRingDepth_eq_edgeRingDim {k : Type v} [Field k]
    [Fintype V] {G : SimpleGraph V} (hcm : G.edgeRingDepth k = G.edgeRingDim k)
    (hiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    2 * G.indepNum ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact two_mul_indepNum_le_natCard_of_edgeRingDepth_eq_edgeRingDim hcm hiso

private lemma Connected.exists_adj_of_two_le_natCard {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Nat.card V) (v : V) :
    ∃ w : V, G.Adj v w := by
  have : Nontrivial V := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    by_cases hne : Nonempty V
    · obtain ⟨x⟩ := hne
      have : Unique V := { default := x, uniq := fun y ↦ hnot.elim y x }
      have h1 : Nat.card V = 1 := Nat.card_unique
      omega
    · rw [not_nonempty_iff] at hne
      have h0 : Nat.card V = 0 := Nat.card_eq_zero.mpr (Or.inl hne)
      omega
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v u
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj _ => exact ⟨w, hadj⟩

/-- **Connected Cohen–Macaulay edge-ring bound**: if `G` is connected with `2 ≤ Nat.card V` and
`G.edgeRingDepth k = G.edgeRingDim k`, then `2 * G.indepNum ≤ Nat.card V`. -/
theorem Connected.two_mul_indepNum_le_natCard_of_edgeRingDepth_eq_edgeRingDim {k : Type v}
    [Field k] [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (hcard : 2 ≤ Nat.card V)
    (hcm : G.edgeRingDepth k = G.edgeRingDim k) :
    2 * G.indepNum ≤ Nat.card V :=
  SimpleGraph.two_mul_indepNum_le_natCard_of_edgeRingDepth_eq_edgeRingDim hcm
    (hconn.exists_adj_of_two_le_natCard hcard)

/-- `Fintype.card` form of
`SimpleGraph.Connected.two_mul_indepNum_le_natCard_of_edgeRingDepth_eq_edgeRingDim`. -/
theorem Connected.two_mul_indepNum_le_card_of_edgeRingDepth_eq_edgeRingDim {k : Type v}
    [Field k] [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (hcm : G.edgeRingDepth k = G.edgeRingDim k) :
    2 * G.indepNum ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card] at hcard ⊢
  exact hconn.two_mul_indepNum_le_natCard_of_edgeRingDepth_eq_edgeRingDim hcard hcm

end RavindraGitlerValencia

/-! ### 6. Concrete Evaluations and Sharpness Witnesses over `ℚ` -/

section ConcreteWitnesses

/-- On the single-vertex edgeless graph `⊥ : SimpleGraph (Fin 1)` over `ℚ`, the projective
dimension is `0`. -/
theorem edgeRingProjDim_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).edgeRingProjDim ℚ = 0 :=
  edgeRingProjDim_bot ℚ

/-- On the single-vertex edgeless graph `⊥ : SimpleGraph (Fin 1)` over `ℚ`, the depth is `1`. -/
theorem edgeRingDepth_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).edgeRingDepth ℚ = 1 := by
  rw [edgeRingDepth_bot, Nat.card_fin]

/-- On the single-vertex edgeless graph `⊥ : SimpleGraph (Fin 1)` over `ℚ`, the dimension is `1`. -/
theorem edgeRingDim_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).edgeRingDim ℚ = 1 := by
  rw [edgeRingDim_eq_indepNum, indepNum_bot, Nat.card_fin]

/-- **Isolated-vertex sharpness in the Cohen–Macaulay bound**: on `⊥ : SimpleGraph (Fin 1)` over
`ℚ`, `edgeRingDepth = edgeRingDim = 1` whereas `Fintype.card (Fin 1) < 2 * indepNum`. -/
theorem isolated_vertex_sharpness_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).edgeRingDepth ℚ = (⊥ : SimpleGraph (Fin 1)).edgeRingDim ℚ ∧
      (⊥ : SimpleGraph (Fin 1)).edgeRingDim ℚ = 1 ∧
      Fintype.card (Fin 1) < 2 * (⊥ : SimpleGraph (Fin 1)).indepNum := by
  rw [edgeRingDepth_bot_fin_one, edgeRingDim_bot_fin_one, indepNum_bot, Nat.card_fin,
    Fintype.card_fin]
  decide

/-- **Non-complete, non-edgeless sharpness witness attaining `2 * indepNum = card`**: on the
2-matching `(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))` over `ℚ`, there are no
isolated vertices, the graph is neither `⊤` nor `⊥`, `edgeRingProjDim = edgeRingDepth =
edgeRingDim = 2`, and `2 * indepNum = 4 = Fintype.card (Fin 2 ⊕ Fin 2)`. -/
theorem two_matching_fin_two_attain_cm_bound :
    let G := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
    G ≠ ⊤ ∧ G ≠ ⊥ ∧ (∀ v, ∃ w, G.Adj v w) ∧
      G.edgeRingProjDim ℚ = 2 ∧ G.edgeRingDepth ℚ = 2 ∧ G.edgeRingDim ℚ = 2 ∧
      2 * G.indepNum = Fintype.card (Fin 2 ⊕ Fin 2) := by
  intro G
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro htop
    have hadj : G.Adj (Sum.inl 0) (Sum.inr 0) := by rw [htop]; decide
    exact not_adj_sum_inl_inr 0 0 hadj
  · intro hbot
    have hadj : G.Adj (Sum.inl 0) (Sum.inl 1) := sum_adj_inl.mpr (by decide)
    rw [hbot] at hadj
    exact hadj
  · rintro (v | v)
    · exact ⟨Sum.inl (v + 1), sum_adj_inl.mpr (by fin_cases v <;> decide)⟩
    · exact ⟨Sum.inr (v + 1), sum_adj_inr.mpr (by fin_cases v <;> decide)⟩
  · rw [edgeRingProjDim_sum, edgeRingProjDim_top, Nat.card_fin]
  · rw [edgeRingDepth_sum, edgeRingDepth_top]
  · rw [edgeRingDim_sum, edgeRingDim_eq_indepNum, indepNum_top_of_nonempty]
  · rw [indepNum_sum_eq_add, indepNum_top_of_nonempty, Fintype.card_sum, Fintype.card_fin]

end ConcreteWitnesses

end SimpleGraph

end
