module

public import PaperLib.AlgebraicTopology.RationalHomotopy.Halperin.Exterior
public import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence

import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import TauCeti.Algebra.Homology.DG.Algebra.KoszulTwist
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.RingTheory.KoszulComplex.Basic
import TauCeti.RingTheory.KoszulComplex.Regular

/-!
# Pure Regular Sullivan Differential Graded Algebras and Koszul Cohomology

This module defines `TauCeti.PureSullivanData`, packaging a pure regular Sullivan differential
graded algebra `Λ(V_even ⊕ V_rel ⊕ V_ext)` over a field `K` with `Invertible (2 : K)`, proves the
Base Koszul Cohomology Theorem identifying `H*(Λ(V_even ⊕ V_rel), d_base)` with the
complete-intersection quotient `K[x_1, …, x_p] ⧸ (g_1, …, g_r)` as a graded `K`-algebra, and
establishes the Künneth factorization of full cohomology and exact generator space dimensions.

## Main declarations

* `TauCeti.PureSullivanData`: bundled data of a pure regular Sullivan DGA over `K`.
* `TauCeti.PureSullivanData.baseGrading`, `TauCeti.PureSullivanData.genGrading`,
  `TauCeti.PureSullivanData.baseDifferential`, `TauCeti.PureSullivanData.isDGAlgebra_base`,
  `TauCeti.PureSullivanData.differential`, `TauCeti.PureSullivanData.isDGAlgebra`.
* `TauCeti.PureSullivanData.baseCohomologyEquivQuotient`,
  `TauCeti.PureSullivanData.base_cohomology_eq_bot_of_neg`,
  `TauCeti.PureSullivanData.baseCohomologyLinearEquivQuotientPiece`: graded Koszul isomorphism
  `H*(Λ(V_even ⊕ V_rel), d_base) ≃ₐ[K] K[x_1, …, x_p] ⧸ (g_1, …, g_r)`.
* `TauCeti.PureSullivanData.cohomology_eq_bot_of_neg`,
  `TauCeti.PureSullivanData.hasFiniteGradedDim_base_of_cohomology`,
  `TauCeti.PureSullivanData.hilbertPoincarePoly_cohomology_eq`: Künneth factorization of the
  cohomology Hilbert–Poincaré polynomial into the base Koszul cohomology and exterior factor.
* `TauCeti.PureSullivanData.hasFiniteGradedDim_genGrading`,
  `TauCeti.PureSullivanData.evenGradedDim_genGrading`,
  `TauCeti.PureSullivanData.oddGradedDim_genGrading`,
  `TauCeti.PureSullivanData.gradedEulerChar_genGrading`: exact even/odd dimensions and homotopy
  Euler characteristic of the generating graded vector space `V = V_even ⊕ V_rel ⊕ V_ext`.
-/

open scoped DirectSum TensorProduct

public section

namespace TauCeti

/-- Bundled data of a **pure regular Sullivan differential graded algebra** over a field `K` with
`Invertible (2 : K)`:
- `p` even generators of degrees `2 * a i` (`1 ≤ a i`),
- `r` odd relation generators of degrees `2 * b j - 1` (`1 ≤ b j`) whose differentials are a
  homogeneous weakly regular sequence `g : Fin r → MvPolynomial (Fin p) K` of weighted degrees
  `2 * b j`,
- `k` odd exterior generators of degrees `2 * c l + 1` with zero differential. -/
structure PureSullivanData (K : Type*) [Field K] [Invertible (2 : K)] where
  /-- Number of even-degree generators. -/
  p : ℕ
  /-- Number of odd-degree generators with nonzero differential (Koszul relations). -/
  r : ℕ
  /-- Number of odd-degree generators with zero differential (exterior factor). -/
  k : ℕ
  /-- Half-degrees of the even generators (`deg x_i = 2 * a i`). -/
  a : Fin p → ℕ
  /-- Half-degrees of the relations (`deg y_j = 2 * b j - 1`, `deg g_j = 2 * b j`). -/
  b : Fin r → ℕ
  /-- Half-degree shifts of the exterior odd generators (`deg z_l = 2 * c l + 1`). -/
  c : Fin k → ℕ
  /-- Even generators lie in positive even degrees `2 * a i ≥ 2`. -/
  ha : ∀ i, 1 ≤ a i
  /-- Relation degrees are positive even (`2 * b j ≥ 2`, so `deg y_j ≥ 1`). -/
  hb : ∀ j, 1 ≤ b j
  /-- The homogeneous polynomial relations `d(y_j) = g_j ∈ K[x_1, …, x_p]`. -/
  g : Fin r → MvPolynomial (Fin p) K
  /-- Each relation `g j` is weighted-homogeneous of degree `2 * b j`. -/
  hg : ∀ j, (g j).IsWeightedHomogeneous (fun i ↦ 2 * a i) (2 * b j)
  /-- The relations `g_1, …, g_r` form a weakly regular sequence in `K[x_1, …, x_p]`. -/
  hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin p) K) (List.ofFn g)

namespace PureSullivanData

variable {K : Type*} [Field K] [Invertible (2 : K)] (M : PureSullivanData K)

/-- The internal grading on the even generator space `V_even = Fin M.p →₀ K`. -/
@[expose]
noncomputable def evenGrading : InternalGrading K (Fin M.p →₀ K) ℤ :=
  pureEvenGrading K M.a

/-- The internal grading on the odd relation generator space `V_rel = Fin M.r →₀ K`. -/
@[expose]
noncomputable def relGrading : InternalGrading K (Fin M.r →₀ K) ℤ :=
  pureRelGrading K M.b

/-- The internal grading on the odd exterior generator space `V_ext = Fin M.k →₀ K`. -/
@[expose]
noncomputable def extGrading : InternalGrading K (Fin M.k →₀ K) ℤ :=
  pureExtGrading K M.c

/-- The base two-stage generator grading on `V_even ⊕ V_rel`. -/
@[expose]
noncomputable def baseGrading : InternalGrading K ((Fin M.p →₀ K) × (Fin M.r →₀ K)) ℤ :=
  M.evenGrading.prod M.relGrading

/-- The full generator grading on `(V_even ⊕ V_rel) ⊕ V_ext`. -/
@[expose]
noncomputable def genGrading :
    InternalGrading K (((Fin M.p →₀ K) × (Fin M.r →₀ K)) × (Fin M.k →₀ K)) ℤ :=
  M.baseGrading.prod M.extGrading

/-- The linear map `V_rel → Λ(V_even)` sending each odd relation generator `y_j` to `g_j`. -/
@[expose]
noncomputable def baseRelMap : (Fin M.r →₀ K) →ₗ[K] SignedSym M.evenGrading :=
  Finsupp.linearCombination K (fun j : Fin M.r ↦ pureEvenPolyEquiv K M.a (M.g j))

/-- `baseRelMap` is homogeneous of cohomological degree `+1`. -/
theorem isHomogeneous_baseRelMap :
    LinearMap.IsHomogeneous M.baseRelMap M.relGrading.piece
      (signedSymPiece M.evenGrading) 1 := by
  refine LinearMap.isHomogeneous_def.2 fun q v hv ↦ ?_
  rw [← Finsupp.sum_single v, map_finsuppSum]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  have hdeg : 2 * (M.b j : ℤ) - 1 = q :=
    (InternalGrading.mem_finsupp_piece_iff.1 hv) j (Finsupp.mem_support_iff.1 hj)
  change Finsupp.linearCombination K (fun j : Fin M.r ↦ pureEvenPolyEquiv K M.a (M.g j))
      (Finsupp.single j (v j)) ∈ signedSymPiece M.evenGrading (q + 1)
  rw [Finsupp.linearCombination_single]
  refine Submodule.smul_mem _ _ ?_
  have hmem : pureEvenPolyEquiv K M.a (M.g j) ∈
      signedSymPiece M.evenGrading ((2 * M.b j : ℕ) : ℤ) :=
    pureEvenPolyEquiv_mem_signedSymPiece M.a
      ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2 (M.hg j))
  have hq : ((2 * M.b j : ℕ) : ℤ) = q + 1 := by push_cast; omega
  rwa [hq] at hmem

/-- The two-stage generator differential on `V_even ⊕ V_rel`. -/
@[expose]
noncomputable def baseGeneratorDiff :
    (Fin M.p →₀ K) × (Fin M.r →₀ K) →ₗ[K] SignedSym M.baseGrading :=
  SignedSym.twoStageDifferential M.evenGrading M.relGrading M.baseRelMap

/-- `baseGeneratorDiff` is homogeneous of cohomological degree `+1`. -/
theorem isHomogeneous_baseGeneratorDiff :
    LinearMap.IsHomogeneous M.baseGeneratorDiff M.baseGrading.piece
      (signedSymPiece M.baseGrading) 1 :=
  SignedSym.isHomogeneous_twoStageDifferential M.isHomogeneous_baseRelMap

/-- The full Koszul differential `d_base` on `Λ(V_even ⊕ V_rel)`. -/
@[expose]
noncomputable def baseDifferential :
    SignedSym M.baseGrading →ₗ[K] SignedSym M.baseGrading :=
  SignedSym.liftDerivation M.baseGeneratorDiff M.isHomogeneous_baseGeneratorDiff (uzpow_one (-1))

/-- `d_base` equips `SignedSym M.baseGrading` with a differential graded algebra structure. -/
theorem isDGAlgebra_base :
    IsDGAlgebra (signedSymPiece M.baseGrading) M.baseDifferential :=
  SignedSym.isDGAlgebra_twoStageDifferential M.isHomogeneous_baseRelMap

/-- The full pure Sullivan differential `d = d_base ⊗ 1` on `Λ((V_even ⊕ V_rel) ⊕ V_ext)`. -/
@[expose]
noncomputable def differential : SignedSym M.genGrading →ₗ[K] SignedSym M.genGrading :=
  SignedSym.prodDifferential M.baseGrading M.extGrading M.baseDifferential 0

/-- `M.differential` equips `SignedSym M.genGrading` with a differential graded algebra
structure. -/
theorem isDGAlgebra : IsDGAlgebra (signedSymPiece M.genGrading) M.differential :=
  SignedSym.isDGAlgebra_prodDifferential M.isDGAlgebra_base (isDGAlgebra_zero _)

/-- `M.evenGrading` is concentrated in strictly positive degrees. -/
theorem evenGrading_piece_eq_bot_of_nonpos {q : ℤ} (hq : q ≤ 0) :
    M.evenGrading.piece q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  ext i
  by_contra hi
  have hdeg := (InternalGrading.mem_finsupp_piece_iff.1 hv) i hi
  have hai := M.ha i
  omega

/-- `M.relGrading` is concentrated in strictly positive degrees. -/
theorem relGrading_piece_eq_bot_of_nonpos {q : ℤ} (hq : q ≤ 0) :
    M.relGrading.piece q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  ext j
  by_contra hj
  have hdeg := (InternalGrading.mem_finsupp_piece_iff.1 hv) j hj
  have hbj := M.hb j
  omega

/-- `M.baseGrading` is concentrated in strictly positive degrees. -/
theorem baseGrading_piece_eq_bot_of_nonpos {q : ℤ} (hq : q ≤ 0) :
    M.baseGrading.piece q = ⊥ := by
  rw [baseGrading, InternalGrading.prod_piece, M.evenGrading_piece_eq_bot_of_nonpos hq,
    M.relGrading_piece_eq_bot_of_nonpos hq, Submodule.prod_bot]

/-! ### Base Koszul Cohomology Theorem -/

private noncomputable def polyToBase :
    MvPolynomial (Fin M.p) K →ₐ[K] SignedSym M.baseGrading :=
  (SignedSym.inl M.evenGrading M.relGrading).toAlgHom.comp (pureEvenPolyEquiv K M.a).toAlgHom

private theorem evenGrading_signedSymPiece_odd_eq_bot {q : ℤ} (hq : (-1 : ℤˣ) ^ q = -1) :
    signedSymPiece M.evenGrading q = ⊥ := by
  rw [signedSymPiece_eq_span, Submodule.span_eq_bot]
  rintro x ⟨n, d, v, hv, rfl, rfl⟩
  have hex : ∃ i, (-1 : ℤˣ) ^ d i = -1 := by
    by_contra! hall
    have h1 : ∀ i : Fin n, (-1 : ℤˣ) ^ d i = 1 := fun i ↦
      (Int.units_eq_one_or ((-1 : ℤˣ) ^ d i)).resolve_right (hall i)
    have hprod : ∀ s : Finset (Fin n), (-1 : ℤˣ) ^ (∑ i ∈ s, d i) = 1 := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => rw [Finset.sum_insert hi, zpow_add, h1 i, ih, mul_one]
    rw [hprod Finset.univ] at hq
    exact absurd hq (by decide)
  obtain ⟨i, hi⟩ := hex
  have hvi : v i = 0 :=
    (Submodule.eq_bot_iff _).mp (pureEvenGrading_piece_uzpow_neg_one_eq_bot M.a (d i) hi) _ (hv i)
  exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, by rw [hvi, map_zero]⟩)

private theorem polyToBase_comm (f : MvPolynomial (Fin M.p) K) (x : SignedSym M.baseGrading) :
    M.polyToBase f * x = x * M.polyToBase f := by
  dsimp only [polyToBase, baseGrading] at x ⊢
  change SignedSym.inl M.evenGrading M.relGrading (pureEvenPolyEquiv K M.a f) * x =
    x * SignedSym.inl M.evenGrading M.relGrading (pureEvenPolyEquiv K M.a f)
  induction pureEvenPolyEquiv K M.a f using
      DirectSum.Decomposition.inductionOn (signedSymPiece M.evenGrading) with
  | zero => simp
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]
  | @homogeneous p a =>
    obtain ⟨a, ha⟩ := a
    dsimp only
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ p) with hp | hp
    · induction x using
          DirectSum.Decomposition.inductionOn
            (signedSymPiece (M.evenGrading.prod M.relGrading)) with
      | zero => simp
      | add y z hy hz => rw [mul_add, add_mul, hy, hz]
      | @homogeneous q y =>
        obtain ⟨y, hy⟩ := y
        dsimp only
        have hinl : SignedSym.inl M.evenGrading M.relGrading a ∈
            signedSymPiece (M.evenGrading.prod M.relGrading) p :=
          (SignedSym.inl M.evenGrading M.relGrading).map_mem ha
        rw [SignedSym.mul_eq_uzpow_smul_mul (M.evenGrading.prod M.relGrading) hinl hy, zpow_mul,
          hp, one_zpow, one_smul]
    · have ha0 : a = 0 := (Submodule.eq_bot_iff _).mp
        (M.evenGrading_signedSymPiece_odd_eq_bot hp) _ ha
      simp [ha0]

private theorem base_odd_gen_anticomm (j j' : Fin M.r) :
    SignedSym.generator M.baseGrading (0, Finsupp.single j 1) *
      SignedSym.generator M.baseGrading (0, Finsupp.single j' 1) =
    -(SignedSym.generator M.baseGrading (0, Finsupp.single j' 1) *
      SignedSym.generator M.baseGrading (0, Finsupp.single j 1)) := by
  have hj : ((0 : Fin M.p →₀ K), Finsupp.single j (1 : K)) ∈
      M.baseGrading.piece (2 * (M.b j : ℤ) - 1) := by
    rw [baseGrading, InternalGrading.prod_piece, Submodule.mem_prod]
    exact ⟨zero_mem _, InternalGrading.single_mem_finsupp_piece j 1⟩
  have hj' : ((0 : Fin M.p →₀ K), Finsupp.single j' (1 : K)) ∈
      M.baseGrading.piece (2 * (M.b j' : ℤ) - 1) := by
    rw [baseGrading, InternalGrading.prod_piece, Submodule.mem_prod]
    exact ⟨zero_mem _, InternalGrading.single_mem_finsupp_piece j' 1⟩
  have hsign : (-1 : ℤˣ) ^ ((2 * (M.b j : ℤ) - 1) * (2 * (M.b j' : ℤ) - 1)) = -1 := by
    rw [zpow_mul]
    have hodd : ∀ m : ℕ, (-1 : ℤˣ) ^ (2 * (m : ℤ) - 1) = -1 := fun m ↦ by
      have h : (2 * (m : ℤ) - 1) = 2 * ((m : ℤ) - 1) + 1 := by ring
      rw [h, ← Int.negOnePow_def, Int.negOnePow_two_mul_add_one]
    rw [hodd (M.b j), hodd (M.b j')]
  simpa [hsign] using SignedSym.generator_mul_generator M.baseGrading hj hj'

private theorem base_rel_sum_sq_zero (v : Fin M.r → MvPolynomial (Fin M.p) K) :
    (∑ j : Fin M.r, M.polyToBase (v j) *
        SignedSym.generator M.baseGrading (0, Finsupp.single j 1)) *
      (∑ j : Fin M.r, M.polyToBase (v j) *
        SignedSym.generator M.baseGrading (0, Finsupp.single j 1)) = 0 := by
  set S := ∑ j : Fin M.r, M.polyToBase (v j) *
    SignedSym.generator M.baseGrading (0, Finsupp.single j 1)
  have hneg : S * S = -(S * S) := by
    dsimp only [S]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have h1 := M.polyToBase_comm (v j)
      (SignedSym.generator M.baseGrading (0, Finsupp.single j' 1))
    have h2 := M.polyToBase_comm (v j')
      (SignedSym.generator M.baseGrading (0, Finsupp.single j 1))
    calc (M.polyToBase (v j) * SignedSym.generator M.baseGrading (0, Finsupp.single j 1)) *
          (M.polyToBase (v j') * SignedSym.generator M.baseGrading (0, Finsupp.single j' 1))
      _ = M.polyToBase (v j) * (SignedSym.generator M.baseGrading (0, Finsupp.single j 1) *
          M.polyToBase (v j')) * SignedSym.generator M.baseGrading (0, Finsupp.single j' 1) := by
            simp only [mul_assoc]
      _ = (M.polyToBase (v j) * M.polyToBase (v j')) *
          (SignedSym.generator M.baseGrading (0, Finsupp.single j 1) *
          SignedSym.generator M.baseGrading (0, Finsupp.single j' 1)) := by
            rw [← h2]; simp only [mul_assoc]
      _ = (M.polyToBase (v j') * M.polyToBase (v j)) *
          -(SignedSym.generator M.baseGrading (0, Finsupp.single j' 1) *
          SignedSym.generator M.baseGrading (0, Finsupp.single j 1)) := by
            rw [← map_mul, mul_comm (v j) (v j'), map_mul, M.base_odd_gen_anticomm j j']
      _ = -(M.polyToBase (v j') * (M.polyToBase (v j) *
          SignedSym.generator M.baseGrading (0, Finsupp.single j' 1)) *
          SignedSym.generator M.baseGrading (0, Finsupp.single j 1)) := by
            simp only [mul_neg, mul_assoc]
      _ = -((M.polyToBase (v j') * SignedSym.generator M.baseGrading (0, Finsupp.single j' 1)) *
          (M.polyToBase (v j) * SignedSym.generator M.baseGrading (0, Finsupp.single j 1))) := by
            rw [h1]; simp only [mul_assoc]
  have h2S : (2 : K) • (S * S) = 0 := by
    rw [two_smul]
    conv_rhs => rw [← add_neg_cancel (S * S)]
    rw [← hneg]
  calc S * S = (⅟(2 : K) * 2) • (S * S) := by rw [invOf_mul_self, one_smul]
    _ = ⅟(2 : K) • ((2 : K) • (S * S)) := mul_smul _ _ _
    _ = 0 := by rw [h2S, smul_zero]

private noncomputable def koszulToBaseAlg :
    letI : Algebra (MvPolynomial (Fin M.p) K) (SignedSym M.baseGrading) :=
      RingHom.toAlgebra' M.polyToBase.toRingHom M.polyToBase_comm
    ExteriorAlgebra (MvPolynomial (Fin M.p) K) (Fin M.r → MvPolynomial (Fin M.p) K) →ₐ[
      MvPolynomial (Fin M.p) K] SignedSym M.baseGrading := by
  let R := MvPolynomial (Fin M.p) K
  letI : Algebra R (SignedSym M.baseGrading) :=
    RingHom.toAlgebra' M.polyToBase.toRingHom M.polyToBase_comm
  let f : (Fin M.r → R) →ₗ[R] SignedSym M.baseGrading :=
    { toFun := fun v ↦ ∑ j : Fin M.r, M.polyToBase (v j) *
        SignedSym.generator M.baseGrading (0, Finsupp.single j 1)
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, mul_assoc,
          ← Finset.mul_sum]
        rfl }
  exact ExteriorAlgebra.lift R ⟨f, M.base_rel_sum_sq_zero⟩

private noncomputable def koszulToBase :
    ExteriorAlgebra (MvPolynomial (Fin M.p) K) (Fin M.r → MvPolynomial (Fin M.p) K) →ₐ[K]
      SignedSym M.baseGrading := by
  let R := MvPolynomial (Fin M.p) K
  letI : Algebra R (SignedSym M.baseGrading) :=
    RingHom.toAlgebra' M.polyToBase.toRingHom M.polyToBase_comm
  have : IsScalarTower K R (SignedSym M.baseGrading) :=
    IsScalarTower.of_algebraMap_eq' (by ext r; exact (M.polyToBase.commutes r).symm)
  exact M.koszulToBaseAlg.restrictScalars K

private theorem koszulToBase_algebraMap (f : MvPolynomial (Fin M.p) K) :
    M.koszulToBase (algebraMap (MvPolynomial (Fin M.p) K) _ f) = M.polyToBase f := by
  let R := MvPolynomial (Fin M.p) K
  let : Algebra R (SignedSym M.baseGrading) :=
    RingHom.toAlgebra' M.polyToBase.toRingHom M.polyToBase_comm
  exact AlgHom.commutes M.koszulToBaseAlg f

private theorem koszulToBase_ι (v : Fin M.r → MvPolynomial (Fin M.p) K) :
    M.koszulToBase (ExteriorAlgebra.ι (MvPolynomial (Fin M.p) K) v) =
      ∑ j : Fin M.r, M.polyToBase (v j) *
        SignedSym.generator M.baseGrading (0, Finsupp.single j 1) := by
  let R := MvPolynomial (Fin M.p) K
  let : Algebra R (SignedSym M.baseGrading) :=
    RingHom.toAlgebra' M.polyToBase.toRingHom M.polyToBase_comm
  change M.koszulToBaseAlg (ExteriorAlgebra.ι R v) = _
  simp only [koszulToBaseAlg, ExteriorAlgebra.lift_ι_apply]
  rfl

private theorem koszulToBase_ι_single (j : Fin M.r) :
    M.koszulToBase (ExteriorAlgebra.ι (MvPolynomial (Fin M.p) K) (Pi.single j 1)) =
      SignedSym.generator M.baseGrading (0, Finsupp.single j 1) := by
  rw [koszulToBase_ι, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
  · intro hj; exact absurd (Finset.mem_univ j) hj

private noncomputable def baseToKoszul :
    SignedSym M.baseGrading →ₐ[K]
      ExteriorAlgebra (MvPolynomial (Fin M.p) K) (Fin M.r → MvPolynomial (Fin M.p) K) := by
  let R := MvPolynomial (Fin M.p) K
  let E := ExteriorAlgebra R (Fin M.r → R)
  let fEven : (Fin M.p →₀ K) →ₗ[K] E :=
    Finsupp.linearCombination K (fun i : Fin M.p ↦ algebraMap R E (MvPolynomial.X i))
  let fRel : (Fin M.r →₀ K) →ₗ[K] E :=
    Finsupp.linearCombination K (fun j : Fin M.r ↦ ExteriorAlgebra.ι R (Pi.single j (1 : R)))
  let f : ((Fin M.p →₀ K) × (Fin M.r →₀ K)) →ₗ[K] E := fEven.coprod fRel
  refine SignedSym.lift M.baseGrading f fun p q x y hx hy ↦ ?_
  rw [baseGrading, InternalGrading.prod_piece, Submodule.mem_prod] at hx hy
  have hev_comm : ∀ (u : Fin M.p →₀ K) (z : E), fEven u * z = z * fEven u := fun u z ↦ by
    rw [← Finsupp.sum_single u, map_finsuppSum]
    simp only [fEven, Finsupp.linearCombination_single, Finsupp.sum, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, Algebra.commutes]
  have hfRel_eq : ∀ u : Fin M.r →₀ K,
      fRel u = ExteriorAlgebra.ι R (fun j : Fin M.r ↦ (MvPolynomial.C (u j) : R)) := fun u ↦ by
    conv_lhs => rw [← Finsupp.sum_single u, map_finsuppSum]
    simp only [fRel, Finsupp.linearCombination_single, Finsupp.sum]
    have hvec : (fun j : Fin M.r ↦ (MvPolynomial.C (u j) : R)) =
        ∑ j ∈ u.support, (MvPolynomial.C (u j) : R) • (Pi.single j (1 : R) : Fin M.r → R) := by
      ext j
      rw [Finset.sum_apply]
      by_cases hj : j ∈ u.support
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hjj'; simp [Pi.single_eq_of_ne (Ne.symm hjj')]
        · intro h; exact absurd hj h
      · rw [Finsupp.notMem_support_iff.1 hj, map_zero, Finset.sum_eq_zero]
        intro j' hj'
        have hne : j ≠ j' := fun h ↦ hj (h ▸ hj')
        simp [Pi.single_eq_of_ne hne]
    rw [hvec, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
  have hrel_anti : ∀ (u v : Fin M.r →₀ K), fRel u * fRel v = -(fRel v * fRel u) := fun u v ↦ by
    rw [hfRel_eq u, hfRel_eq v]
    have hsq := ExteriorAlgebra.ι_sq_zero (R := R)
      ((fun j : Fin M.r ↦ (MvPolynomial.C (u j) : R)) +
       (fun j : Fin M.r ↦ (MvPolynomial.C (v j) : R)))
    rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero (R := R),
      ExteriorAlgebra.ι_sq_zero (R := R), zero_add, add_zero] at hsq
    exact eq_neg_of_add_eq_zero_left hsq
  have hrel_zero_of_even : ∀ (m : ℤ), (-1 : ℤˣ) ^ m = 1 → ∀ w, w ∈ M.relGrading.piece m → w = 0 :=
    fun m hm w hw ↦ by
      ext j
      by_contra hj
      have hdeg := (InternalGrading.mem_finsupp_piece_iff.1 hw) j hj
      have hodd : (-1 : ℤˣ) ^ (2 * (M.b j : ℤ) - 1) = -1 := by
        have h : (2 * (M.b j : ℤ) - 1) = 2 * ((M.b j : ℤ) - 1) + 1 := by ring
        rw [h, ← Int.negOnePow_def, Int.negOnePow_two_mul_add_one]
      rw [← hdeg, hodd] at hm
      exact absurd hm (by decide)
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ p) with hp | hp
  · have hx2 : x.2 = 0 := hrel_zero_of_even p hp x.2 hx.2
    have hfx : f x = fEven x.1 := by simp [f, hx2]
    rw [hfx, zpow_mul, hp, one_zpow, one_smul]
    exact hev_comm x.1 (f y)
  · rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ q) with hq | hq
    · have hy2 : y.2 = 0 := hrel_zero_of_even q hq y.2 hy.2
      have hfy : f y = fEven y.1 := by simp [f, hy2]
      have hpq : (-1 : ℤˣ) ^ (p * q) = 1 := by rw [mul_comm, zpow_mul, hq, one_zpow]
      rw [hfy, hpq, one_smul]
      exact (hev_comm y.1 (f x)).symm
    · have hx1 : x.1 = 0 :=
        (Submodule.eq_bot_iff _).mp (pureEvenGrading_piece_uzpow_neg_one_eq_bot M.a p hp) _ hx.1
      have hy1 : y.1 = 0 :=
        (Submodule.eq_bot_iff _).mp (pureEvenGrading_piece_uzpow_neg_one_eq_bot M.a q hq) _ hy.1
      have hfx : f x = fRel x.2 := by simp [f, hx1]
      have hfy : f y = fRel y.2 := by simp [f, hy1]
      have hpq : (-1 : ℤˣ) ^ (p * q) = -1 := by rw [zpow_mul, hp, hq]
      rw [hfx, hfy, hpq, Units.neg_smul, one_smul]
      exact hrel_anti x.2 y.2

private theorem baseToKoszul_comp_koszulToBase :
    M.baseToKoszul.comp M.koszulToBase = AlgHom.id K _ := by
  let R := MvPolynomial (Fin M.p) K
  let E := ExteriorAlgebra R (Fin M.r → R)
  have hpoly : ∀ f : R, M.baseToKoszul (M.polyToBase f) = algebraMap R E f := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, M.polyToBase.commutes, M.baseToKoszul.commutes,
        ← IsScalarTower.algebraMap_apply]
    | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X f i hf =>
      rw [map_mul, map_mul, map_mul, hf]
      congr 1
      change M.baseToKoszul (SignedSym.inl M.evenGrading M.relGrading
        (pureEvenPolyEquiv K M.a (MvPolynomial.X i))) = algebraMap R E (MvPolynomial.X i)
      rw [pureEvenPolyEquiv_X]
      change M.baseToKoszul (SignedSym.inl M.evenGrading M.relGrading
        (SignedSym.generator M.evenGrading (Finsupp.single i 1))) = _
      rw [SignedSym.inl_generator]
      change M.baseToKoszul (SignedSym.generator M.baseGrading (Finsupp.single i 1, 0)) = _
      simp [baseToKoszul]
      rfl
  ext u
  change M.baseToKoszul (M.koszulToBase u) = u
  induction u using ExteriorAlgebra.induction with
  | algebraMap f => rw [koszulToBase_algebraMap, hpoly]
  | ι v =>
    rw [koszulToBase_ι, map_sum]
    have hv : v = ∑ j : Fin M.r, v j • Pi.single j (1 : R) := by
      ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro j' _ hjj'; simp [Pi.single_eq_of_ne (Ne.symm hjj')]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    conv_rhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, hpoly, LinearMap.map_smul, Algebra.smul_def]
    congr 1
    simp [baseToKoszul]
  | mul a b ha hb => simp [map_mul, ha, hb]
  | add a b ha hb => simp [map_add, ha, hb]

private theorem koszulToBase_comp_baseToKoszul :
    M.koszulToBase.comp M.baseToKoszul = AlgHom.id K _ := by
  apply SignedSym.hom_ext
  rintro ⟨u, v⟩
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  have huv : ((u, v) : (Fin M.p →₀ K) × (Fin M.r →₀ K)) = (u, 0) + (0, v) := by
    ext <;> simp
  rw [huv, map_add, map_add, map_add]
  congr 1
  · have hu : (u, (0 : Fin M.r →₀ K)) =
        ∑ i ∈ u.support, u i • (Finsupp.single i (1 : K), (0 : Fin M.r →₀ K)) := by
      apply Prod.ext
      · rw [Prod.fst_sum]
        simp only [Prod.smul_fst, Finsupp.smul_single, smul_eq_mul, mul_one]
        exact (Finsupp.sum_single u).symm
      · rw [Prod.snd_sum]; simp
    rw [hu, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, map_smul]
    congr 1
    simp only [baseToKoszul, SignedSym.lift_generator, LinearMap.coprod_apply, map_zero, add_zero,
      Finsupp.linearCombination_single, one_smul]
    rw [koszulToBase_algebraMap]
    change SignedSym.inl M.evenGrading M.relGrading
      (pureEvenPolyEquiv K M.a (MvPolynomial.X i)) = _
    rw [pureEvenPolyEquiv_X]
    exact SignedSym.inl_generator M.evenGrading M.relGrading _
  · have hv : ((0 : Fin M.p →₀ K), v) =
        ∑ j ∈ v.support, v j • ((0 : Fin M.p →₀ K), Finsupp.single j (1 : K)) := by
      apply Prod.ext
      · rw [Prod.fst_sum]; simp
      · rw [Prod.snd_sum]
        simp only [Prod.smul_snd, Finsupp.smul_single, smul_eq_mul, mul_one]
        exact (Finsupp.sum_single v).symm
    rw [hv, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, map_smul]
    congr 1
    simp only [baseToKoszul, SignedSym.lift_generator, LinearMap.coprod_apply, map_zero, zero_add,
      Finsupp.linearCombination_single, one_smul]
    exact M.koszulToBase_ι_single j

private noncomputable def koszulBaseEquiv :
    ExteriorAlgebra (MvPolynomial (Fin M.p) K) (Fin M.r → MvPolynomial (Fin M.p) K) ≃ₐ[K]
      SignedSym M.baseGrading :=
  AlgEquiv.ofAlgHom M.koszulToBase M.baseToKoszul
    M.koszulToBase_comp_baseToKoszul M.baseToKoszul_comp_koszulToBase

private theorem koszulTwist_polyToBase (f : MvPolynomial (Fin M.p) K) :
    (InternalGrading.ofDecomposition (signedSymPiece M.baseGrading)).koszulTwist 1
      (M.polyToBase f) = M.polyToBase f := by
  dsimp only [polyToBase, baseGrading]
  change (InternalGrading.ofDecomposition
      (signedSymPiece (M.evenGrading.prod M.relGrading))).koszulTwist 1
    (SignedSym.inl M.evenGrading M.relGrading (pureEvenPolyEquiv K M.a f)) =
    SignedSym.inl M.evenGrading M.relGrading (pureEvenPolyEquiv K M.a f)
  induction pureEvenPolyEquiv K M.a f using
      DirectSum.Decomposition.inductionOn (signedSymPiece M.evenGrading) with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | @homogeneous p a =>
    obtain ⟨a, ha⟩ := a
    dsimp only
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ p) with hp | hp
    · have hinl : SignedSym.inl M.evenGrading M.relGrading a ∈
          signedSymPiece (M.evenGrading.prod M.relGrading) p :=
        (SignedSym.inl M.evenGrading M.relGrading).map_mem ha
      rw [InternalGrading.koszulTwist_ofDecomposition_apply_of_mem _ hinl, one_mul,
        Int.negOnePow_def, hp]
      simp
    · have ha0 : a = 0 := (Submodule.eq_bot_iff _).mp
        (M.evenGrading_signedSymPiece_odd_eq_bot hp) _ ha
      simp [ha0]

private theorem koszulToBase_involute (u : ExteriorAlgebra (MvPolynomial (Fin M.p) K)
    (Fin M.r → MvPolynomial (Fin M.p) K)) :
    M.koszulToBase (CliffordAlgebra.involute u) =
      (InternalGrading.ofDecomposition (signedSymPiece M.baseGrading)).koszulTwist 1
        (M.koszulToBase u) := by
  induction u using ExteriorAlgebra.induction with
  | algebraMap f =>
    rw [AlgHom.commutes, koszulToBase_algebraMap, M.koszulTwist_polyToBase]
  | ι v =>
    rw [CliffordAlgebra.involute_ι, map_neg, koszulToBase_ι, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [InternalGrading.koszulTwist_ofDecomposition_mul, M.koszulTwist_polyToBase]
    have hj : SignedSym.generator M.baseGrading (0, Finsupp.single j (1 : K)) ∈
        signedSymPiece M.baseGrading (2 * (M.b j : ℤ) - 1) := by
      refine generator_mem_signedSymPiece _ ?_
      rw [baseGrading, InternalGrading.prod_piece, Submodule.mem_prod]
      exact ⟨zero_mem _, InternalGrading.single_mem_finsupp_piece j 1⟩
    rw [InternalGrading.koszulTwist_ofDecomposition_apply_of_mem _ hj, one_mul]
    have hodd : (2 * (M.b j : ℤ) - 1).negOnePow = -1 := by
      have h : (2 * (M.b j : ℤ) - 1) = 2 * ((M.b j : ℤ) - 1) + 1 := by ring
      rw [h, Int.negOnePow_two_mul_add_one]
    rw [hodd]
    simp
  | mul a b ha hb =>
    rw [map_mul, map_mul, ha, hb, map_mul, InternalGrading.koszulTwist_ofDecomposition_mul]
  | add a b ha hb => simp [map_add, ha, hb]

private theorem polyToBase_X (i : Fin M.p) :
    M.polyToBase (MvPolynomial.X i) =
      SignedSym.generator M.baseGrading (Finsupp.single i 1, 0) := by
  change SignedSym.inl M.evenGrading M.relGrading (pureEvenPolyEquiv K M.a (MvPolynomial.X i)) = _
  rw [pureEvenPolyEquiv_X]
  exact SignedSym.inl_generator M.evenGrading M.relGrading (Finsupp.single i 1)

private theorem baseDifferential_polyToBase (f : MvPolynomial (Fin M.p) K) :
    M.baseDifferential (M.polyToBase f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, M.polyToBase.commutes]
    exact M.isDGAlgebra_base.map_algebraMap r
  | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
  | mul_X f i hf =>
    have hX : M.baseDifferential (M.polyToBase (MvPolynomial.X i)) = 0 := by
      rw [M.polyToBase_X, baseDifferential, SignedSym.liftDerivation_generator]
      change SignedSym.inl M.evenGrading M.relGrading (M.baseRelMap 0) = 0
      simp
    rw [map_mul, M.isDGAlgebra_base.toIsNonUnitalDGAlgebra.leibniz_koszulTwist, hf, hX]
    simp

private theorem baseDifferential_koszulToBase
    (u : ExteriorAlgebra (MvPolynomial (Fin M.p) K) (Fin M.r → MvPolynomial (Fin M.p) K)) :
    M.baseDifferential (M.koszulToBase u) =
      M.koszulToBase (CliffordAlgebra.contractLeft
        (Q := (0 : QuadraticForm (MvPolynomial (Fin M.p) K)
          (Fin M.r → MvPolynomial (Fin M.p) K)))
        (Fintype.linearCombination (MvPolynomial (Fin M.p) K) M.g) u) := by
  let R := MvPolynomial (Fin M.p) K
  let φ : Module.Dual R (Fin M.r → R) := Fintype.linearCombination R M.g
  induction u using ExteriorAlgebra.induction with
  | algebraMap f =>
    rw [koszulToBase_algebraMap, M.baseDifferential_polyToBase,
      CliffordAlgebra.contractLeft_algebraMap, map_zero]
  | ι v =>
    rw [CliffordAlgebra.contractLeft_ι, koszulToBase_algebraMap, koszulToBase_ι, map_sum]
    have hphi : φ v = ∑ j : Fin M.r, v j * M.g j := by
      simp [φ, Fintype.linearCombination_apply, smul_eq_mul]
    rw [hphi, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [M.isDGAlgebra_base.toIsNonUnitalDGAlgebra.leibniz_koszulTwist,
      M.baseDifferential_polyToBase, zero_mul, zero_add, M.koszulTwist_polyToBase, map_mul]
    congr 1
    rw [baseDifferential, SignedSym.liftDerivation_generator]
    change SignedSym.inl M.evenGrading M.relGrading (M.baseRelMap (Finsupp.single j 1)) =
      SignedSym.inl M.evenGrading M.relGrading (pureEvenPolyEquiv K M.a (M.g j))
    congr 1
    change Finsupp.linearCombination K (fun j : Fin M.r ↦ pureEvenPolyEquiv K M.a (M.g j))
      (Finsupp.single j 1) = pureEvenPolyEquiv K M.a (M.g j)
    simp
  | mul a b ha hb =>
    rw [map_mul, M.isDGAlgebra_base.toIsNonUnitalDGAlgebra.leibniz_koszulTwist, ha, hb,
      CliffordAlgebra.contractLeft_mul, map_add, map_mul, map_mul, M.koszulToBase_involute]
  | add a b ha hb => simp [map_add, ha, hb]

private theorem decompose_finset_sum {ι α M' : Type*} [DecidableEq ι] [AddCommMonoid M']
    {σ : Type*} [SetLike σ M'] [AddSubmonoidClass σ M'] (𝒜 : ι → σ)
    [DirectSum.Decomposition 𝒜] (s : Finset α) (f : α → M') (q : ι) :
    DirectSum.decompose 𝒜 (∑ a ∈ s, f a) q = ∑ a ∈ s, DirectSum.decompose 𝒜 (f a) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.decompose_add,
      DirectSum.add_apply, ih]

private theorem coe_zeroEquiv_symm {R M' : Type*} [CommRing R] [AddCommGroup M'] [Module R M']
    (r : R) :
    ((exteriorPower.zeroEquiv R M').symm r : ExteriorAlgebra R M') =
      algebraMap R (ExteriorAlgebra R M') r := by
  rw [exteriorPower.zeroEquiv_symm_apply, Submodule.coe_smul, exteriorPower.ιMulti_apply_coe]
  simp [Algebra.algebraMap_eq_smul_one]

private theorem decompose_contractLeft {R M' : Type*} [CommRing R] [AddCommGroup M'] [Module R M']
    (φ : Module.Dual R M') (u : ExteriorAlgebra R M') (q : ℕ) :
    DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n M')
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M')) φ u) q =
      koszulDifferential φ q
        (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n M') u (q + 1)) := by
  classical
  have hu : u = ∑ n ∈ (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n M') u).support,
      (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n M') u n : ExteriorAlgebra R M') :=
    (DirectSum.sum_support_decompose (fun n : ℕ ↦ ⋀[R]^n M') u).symm
  have hzero_piece : (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n M') u 0 : ExteriorAlgebra R M') =
      algebraMap R (ExteriorAlgebra R M')
        (exteriorPower.zeroEquiv R M' (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n M') u 0)) := by
    have h := congrArg Subtype.val ((exteriorPower.zeroEquiv R M').symm_apply_apply
      (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n M') u 0))
    rw [coe_zeroEquiv_symm] at h
    exact h.symm
  conv_lhs => rw [hu]
  rw [map_sum, decompose_finset_sum]
  by_cases hq : q + 1 ∈ (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n M') u).support
  · rw [Finset.sum_eq_single (q + 1)]
    · have hmem : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M')) φ
          (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n M') u (q + 1) : ExteriorAlgebra R M') ∈
          ⋀[R]^q M' :=
        ExteriorAlgebra.contractLeft_mem_exteriorPower φ
          (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n M') u (q + 1)).2
      exact Subtype.ext (by
        rw [DirectSum.decompose_of_mem_same (fun n : ℕ ↦ ⋀[R]^n M') hmem,
          coe_koszulDifferential_apply])
    · intro n _ hnq
      rcases n with _ | n
      · rw [hzero_piece, CliffordAlgebra.contractLeft_algebraMap, DirectSum.decompose_zero,
          DirectSum.zero_apply]
      · have hmem : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M')) φ
            (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n M') u (n + 1) : ExteriorAlgebra R M') ∈
            ⋀[R]^n M' :=
          ExteriorAlgebra.contractLeft_mem_exteriorPower φ
            (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n M') u (n + 1)).2
        exact Subtype.ext (by
          rw [DirectSum.decompose_of_mem_ne (fun n : ℕ ↦ ⋀[R]^n M') hmem (by omega)]; rfl)
    · intro h; exact absurd hq h
  · have hzero : DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n M') u (q + 1) = 0 := by
      simpa [DFinsupp.mem_support_iff] using hq
    rw [hzero, map_zero]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hnq : n ≠ q + 1 := fun h ↦ hq (h ▸ hn)
    rcases n with _ | n
    · rw [hzero_piece, CliffordAlgebra.contractLeft_algebraMap, DirectSum.decompose_zero,
        DirectSum.zero_apply]
    · have hmem : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M')) φ
          (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n M') u (n + 1) : ExteriorAlgebra R M') ∈
          ⋀[R]^n M' :=
        ExteriorAlgebra.contractLeft_mem_exteriorPower φ
          (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n M') u (n + 1)).2
      exact Subtype.ext (by
        rw [DirectSum.decompose_of_mem_ne (fun n : ℕ ↦ ⋀[R]^n M') hmem (by omega)]; rfl)

private noncomputable def polyToBaseCohom :
    MvPolynomial (Fin M.p) K →ₐ[K] M.isDGAlgebra_base.Cohomology :=
  (Ideal.Quotient.mkₐ K M.isDGAlgebra_base.boundaries.asIdeal).comp
    (M.polyToBase.codRestrict M.isDGAlgebra_base.cycles fun f ↦
      M.isDGAlgebra_base.mem_cycles.mpr (M.baseDifferential_polyToBase f))

private theorem polyToBaseCohom_apply (f : MvPolynomial (Fin M.p) K) :
    M.polyToBaseCohom f = Ideal.Quotient.mk M.isDGAlgebra_base.boundaries.asIdeal
      ⟨M.polyToBase f, M.isDGAlgebra_base.mem_cycles.mpr (M.baseDifferential_polyToBase f)⟩ := by
  dsimp only [polyToBaseCohom]
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  rfl

private theorem polyToBaseCohom_surjective : Function.Surjective M.polyToBaseCohom := by
  classical
  let R := MvPolynomial (Fin M.p) K
  let φ : Module.Dual R (Fin M.r → R) := Fintype.linearCombination R M.g
  intro c
  obtain ⟨⟨z, hz⟩, rfl⟩ := Ideal.Quotient.mk_surjective c
  let u := M.koszulBaseEquiv.symm z
  have hdu : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin M.r → R))) φ u = 0 := by
    apply M.koszulBaseEquiv.injective
    change M.koszulToBase _ = M.koszulToBase 0
    rw [← M.baseDifferential_koszulToBase, map_zero]
    have hzu : M.koszulToBase u = z := M.koszulBaseEquiv.apply_symm_apply z
    rw [hzu]
    exact M.isDGAlgebra_base.mem_cycles.mp hz
  have hex : ∀ q : ℕ, ∃ w : ⋀[R]^(q + 2) (Fin M.r → R),
      koszulDifferential φ (q + 1) w =
        DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n (Fin M.r → R)) u (q + 1) := fun q ↦ by
    have hker : koszulDifferential φ q
        (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n (Fin M.r → R)) u (q + 1)) = 0 := by
      rw [← decompose_contractLeft φ u q, hdu, DirectSum.decompose_zero, DirectSum.zero_apply]
    have hexact := (koszulComplex.exactAt_succ_iff φ q).mp
      (koszulComplex.exactAt_of_isWeaklyRegular M.g M.hreg q)
    exact (hexact _).mp hker
  choose w hw using hex
  let s := (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n (Fin M.r → R)) u).support
  let W : ExteriorAlgebra R (Fin M.r → R) :=
    ∑ n ∈ s, match n with
      | 0 => 0
      | q + 1 => (w q : ExteriorAlgebra R (Fin M.r → R))
  have hW : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin M.r → R))) φ W =
      u - (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n (Fin M.r → R)) u 0 :
        ExteriorAlgebra R (Fin M.r → R)) := by
    have hu : u = ∑ n ∈ s,
        (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n (Fin M.r → R)) u n :
          ExteriorAlgebra R (Fin M.r → R)) :=
      (DirectSum.sum_support_decompose (fun n : ℕ ↦ ⋀[R]^n (Fin M.r → R)) u).symm
    rw [map_sum]
    have hsum : ∑ n ∈ s,
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin M.r → R))) φ
          (match n with | 0 => 0 | q + 1 => (w q : ExteriorAlgebra R (Fin M.r → R))) +
        (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n (Fin M.r → R)) u 0 :
          ExteriorAlgebra R (Fin M.r → R)) = u := by
      conv_rhs => rw [hu]
      by_cases h0 : 0 ∈ s
      · rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
        simp only [map_zero, zero_add]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn0 : n ≠ 0 := (Finset.mem_erase.1 hn).1
        rcases Nat.exists_eq_succ_of_ne_zero hn0 with ⟨q, rfl⟩
        simpa only [← coe_koszulDifferential_apply] using congrArg Subtype.val (hw q)
      · have h0val : (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n (Fin M.r → R)) u 0 :
            ExteriorAlgebra R (Fin M.r → R)) = 0 := by
          have : DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n (Fin M.r → R)) u 0 = 0 := by
            simpa [s, DFinsupp.mem_support_iff] using h0
          simp [this]
        rw [h0val, add_zero]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn0 : n ≠ 0 := fun h ↦ h0 (h ▸ hn)
        rcases Nat.exists_eq_succ_of_ne_zero hn0 with ⟨q, rfl⟩
        simpa only [← coe_koszulDifferential_apply] using congrArg Subtype.val (hw q)
    exact eq_sub_of_add_eq hsum
  let r : R := exteriorPower.zeroEquiv R (Fin M.r → R)
    (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n (Fin M.r → R)) u 0)
  have hu0 : (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n (Fin M.r → R)) u 0 :
      ExteriorAlgebra R (Fin M.r → R)) = algebraMap R _ r := by
    have h := congrArg Subtype.val ((exteriorPower.zeroEquiv R (Fin M.r → R)).symm_apply_apply
      (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n (Fin M.r → R)) u 0))
    rw [coe_zeroEquiv_symm] at h
    exact h.symm
  refine ⟨r, ?_⟩
  rw [M.polyToBaseCohom_apply, ← sub_eq_zero, ← map_sub,
    M.isDGAlgebra_base.quotientMk_eq_zero_iff, M.isDGAlgebra_base.mem_boundaries]
  refine ⟨-M.koszulToBase W, ?_⟩
  change M.baseDifferential (-M.koszulToBase W) = M.polyToBase r - z
  rw [map_neg, M.baseDifferential_koszulToBase, hW, hu0, map_sub, koszulToBase_algebraMap]
  have hzu : M.koszulToBase u = z := M.koszulBaseEquiv.apply_symm_apply z
  rw [hzu, neg_sub]

private theorem ker_polyToBaseCohom :
    RingHom.ker M.polyToBaseCohom.toRingHom = Ideal.ofList (List.ofFn M.g) := by
  let R := MvPolynomial (Fin M.p) K
  let φ : Module.Dual R (Fin M.r → R) := Fintype.linearCombination R M.g
  ext r
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, M.polyToBaseCohom_apply,
    M.isDGAlgebra_base.quotientMk_eq_zero_iff, M.isDGAlgebra_base.mem_boundaries]
  have hrange : LinearMap.range φ = Ideal.ofList (List.ofFn M.g) := by
    rw [Fintype.range_linearCombination, Ideal.ofList]
    congr 1
    ext x
    simp only [Set.mem_range, List.mem_ofFn]
    exact Iff.rfl
  rw [← hrange, ← map_zeroEquiv_range_koszulDifferential_zero φ]
  constructor
  · rintro ⟨w, hw⟩
    have hw' : M.baseDifferential w = M.polyToBase r := hw
    let W := M.koszulBaseEquiv.symm w
    have hW : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin M.r → R))) φ W =
        algebraMap R _ r := by
      apply M.koszulBaseEquiv.injective
      simp only [koszulBaseEquiv, AlgEquiv.ofAlgHom_apply]
      rw [← M.baseDifferential_koszulToBase, koszulToBase_algebraMap]
      have hWw : M.koszulToBase W = w := M.koszulBaseEquiv.apply_symm_apply w
      rw [hWw, hw']
    have h0 := decompose_contractLeft φ W 0
    rw [hW] at h0
    have hmem0 : (algebraMap R (ExteriorAlgebra R (Fin M.r → R)) r) ∈ ⋀[R]^0 (Fin M.r → R) := by
      rw [← coe_zeroEquiv_symm]
      exact ((exteriorPower.zeroEquiv R (Fin M.r → R)).symm r).2
    have hdec0 : DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n (Fin M.r → R))
        (algebraMap R (ExteriorAlgebra R (Fin M.r → R)) r) 0 =
        (exteriorPower.zeroEquiv R (Fin M.r → R)).symm r :=
      Subtype.ext (by
        rw [DirectSum.decompose_of_mem_same (fun n : ℕ ↦ ⋀[R]^n (Fin M.r → R)) hmem0,
          coe_zeroEquiv_symm])
    rw [hdec0] at h0
    exact ⟨(exteriorPower.zeroEquiv R (Fin M.r → R)).symm r,
      ⟨DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n (Fin M.r → R)) W 1, h0.symm⟩,
      by simp⟩
  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
    refine ⟨M.koszulToBase (y : ExteriorAlgebra R (Fin M.r → R)), ?_⟩
    change M.baseDifferential (M.koszulToBase (y : ExteriorAlgebra R (Fin M.r → R))) =
      M.polyToBase (exteriorPower.zeroEquiv R (Fin M.r → R) (koszulDifferential φ 0 y))
    rw [M.baseDifferential_koszulToBase, ← koszulToBase_algebraMap]
    congr 1
    have h := congrArg Subtype.val
      ((exteriorPower.zeroEquiv R (Fin M.r → R)).symm_apply_apply (koszulDifferential φ 0 y))
    rw [coe_zeroEquiv_symm, coe_koszulDifferential_apply] at h
    exact h.symm

/-- **Base Koszul Cohomology Theorem:** the cohomology algebra of the two-stage Koszul Sullivan DGA
`(Λ(V_even ⊕ V_rel), d_base)` is isomorphic as a `K`-algebra to the complete-intersection quotient
`MvPolynomial (Fin M.p) K ⧸ Ideal.ofList (List.ofFn M.g)`. -/
noncomputable def baseCohomologyEquivQuotient :
    (MvPolynomial (Fin M.p) K ⧸ Ideal.ofList (List.ofFn M.g)) ≃ₐ[K]
      M.isDGAlgebra_base.Cohomology :=
  (Ideal.quotientEquivAlgOfEq K M.ker_polyToBaseCohom.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective M.polyToBaseCohom_surjective)

private theorem baseCohomologyEquivQuotient_mk (f : MvPolynomial (Fin M.p) K) :
    M.baseCohomologyEquivQuotient (Ideal.Quotient.mk (Ideal.ofList (List.ofFn M.g)) f) =
      M.polyToBaseCohom f := by
  rfl

private theorem polyToBaseCohom_mem_cohomologyGrading {n : ℕ} {f : MvPolynomial (Fin M.p) K}
    (hf : f ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun i ↦ 2 * M.a i) n) :
    M.polyToBaseCohom f ∈ M.isDGAlgebra_base.cohomologyGrading (n : ℤ) := by
  rw [M.polyToBaseCohom_apply]
  refine M.isDGAlgebra_base.mem_cohomologyGrading.mpr
    ⟨⟨M.polyToBase f, M.isDGAlgebra_base.mem_cycles.mpr (M.baseDifferential_polyToBase f)⟩,
      ?_, rfl⟩
  exact (SignedSym.inl M.evenGrading M.relGrading).map_mem
    (pureEvenPolyEquiv_mem_signedSymPiece M.a hf)

private theorem baseCohomologyEquivQuotient_mem_cohomologyGrading (n : ℕ)
    {x : MvPolynomial (Fin M.p) K ⧸ Ideal.ofList (List.ofFn M.g)}
    (hx : x ∈ GradedAlgebra.quotientPiece
      (MvPolynomial.weightedHomogeneousSubmodule K (fun i ↦ 2 * M.a i))
      (Ideal.ofList (List.ofFn M.g)) n) :
    M.baseCohomologyEquivQuotient x ∈ M.isDGAlgebra_base.cohomologyGrading (n : ℤ) := by
  obtain ⟨f, hf, rfl⟩ := (GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
  rw [M.baseCohomologyEquivQuotient_mk]
  exact M.polyToBaseCohom_mem_cohomologyGrading hf

omit [Invertible (2 : K)] in
private theorem cohomology_eq_zero_of_sum_ne {A : Type*} [Ring A] [Algebra K A]
    {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A} (h : IsDGAlgebra 𝒜 d)
    {α : Type*} (s : Finset α) (g : α → h.Cohomology) (deg : α → ℤ) (q : ℤ)
    (hmem : ∀ a ∈ s, g a ∈ h.cohomologyGrading (deg a))
    (hne : ∀ a ∈ s, deg a ≠ q)
    {y : h.Cohomology} (hy : y ∈ h.cohomologyGrading q) (heq : y = ∑ a ∈ s, g a) :
    y = 0 := by
  have hdec := congrArg (fun z ↦ (DirectSum.decompose h.cohomologyGrading z q : h.Cohomology)) heq
  rw [DirectSum.decompose_of_mem_same h.cohomologyGrading hy,
    decompose_finset_sum h.cohomologyGrading, Submodule.coe_sum] at hdec
  rw [hdec]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [DirectSum.decompose_of_mem_ne h.cohomologyGrading (hmem a ha) (hne a ha)]

omit [Invertible (2 : K)] in
private theorem cohomology_eq_filter_sum {A : Type*} [Ring A] [Algebra K A]
    {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A} (h : IsDGAlgebra 𝒜 d)
    {α : Type*} (s : Finset α) (g : α → h.Cohomology) (deg : α → ℤ) (q : ℤ)
    (hmem : ∀ a ∈ s, g a ∈ h.cohomologyGrading (deg a))
    {y : h.Cohomology} (hy : y ∈ h.cohomologyGrading q) (heq : y = ∑ a ∈ s, g a) :
    y = ∑ a ∈ s.filter (fun a ↦ deg a = q), g a := by
  classical
  have hdec := congrArg (fun z ↦ (DirectSum.decompose h.cohomologyGrading z q : h.Cohomology)) heq
  rw [DirectSum.decompose_of_mem_same h.cohomologyGrading hy,
    decompose_finset_sum h.cohomologyGrading, Submodule.coe_sum] at hdec
  rw [hdec, ← Finset.sum_filter_add_sum_filter_not s (fun a ↦ deg a = q)]
  have h1 : ∑ a ∈ s.filter (fun a ↦ deg a = q),
      (DirectSum.decompose h.cohomologyGrading (g a) q : h.Cohomology) =
      ∑ a ∈ s.filter (fun a ↦ deg a = q), g a := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hda : deg a = q := (Finset.mem_filter.1 ha).2
    rw [DirectSum.decompose_of_mem_same h.cohomologyGrading
      (hda ▸ hmem a (Finset.mem_filter.1 ha).1)]
  have h2 : ∑ a ∈ s.filter (fun a ↦ ¬ deg a = q),
      (DirectSum.decompose h.cohomologyGrading (g a) q : h.Cohomology) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hda : deg a ≠ q := (Finset.mem_filter.1 ha).2
    rw [DirectSum.decompose_of_mem_ne h.cohomologyGrading
      (hmem a (Finset.mem_filter.1 ha).1) hda]
  rw [h1, h2, add_zero]

/-- Negative-degree cohomology of the base Koszul Sullivan DGA vanishes. -/
theorem base_cohomology_eq_bot_of_neg {q : ℤ} (hq : q < 0) :
    M.isDGAlgebra_base.cohomologyGrading q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨f, rfl⟩ := M.polyToBaseCohom_surjective y
  have hf_sum : M.polyToBaseCohom f =
      ∑ s ∈ f.support, M.polyToBaseCohom (MvPolynomial.monomial s (f.coeff s)) := by
    conv_lhs => rw [f.as_sum]
    exact map_sum M.polyToBaseCohom _ _
  exact cohomology_eq_zero_of_sum_ne M.isDGAlgebra_base f.support
    (fun s ↦ M.polyToBaseCohom (MvPolynomial.monomial s (f.coeff s)))
    (fun s ↦ ((Finsupp.weight (fun i ↦ 2 * M.a i) s : ℕ) : ℤ)) q
    (fun s _ ↦ M.polyToBaseCohom_mem_cohomologyGrading
      ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
        (MvPolynomial.isWeightedHomogeneous_monomial (fun i ↦ 2 * M.a i) s (f.coeff s) rfl)))
    (fun s _ ↦ by omega) hy hf_sum

/-- **Graded Base Koszul Cohomology Isomorphism:** for every `n : ℕ`, the degree-`n` piece of the
complete-intersection quotient `K[x_1, …, x_p] ⧸ (g_1, …, g_r)` is linearly isomorphic to
`H^n(Λ(V_even ⊕ V_rel), d_base)`. -/
noncomputable def baseCohomologyLinearEquivQuotientPiece (n : ℕ) :
    GradedAlgebra.quotientPiece
      (MvPolynomial.weightedHomogeneousSubmodule K (fun i ↦ 2 * M.a i))
      (Ideal.ofList (List.ofFn M.g)) n ≃ₗ[K]
      M.isDGAlgebra_base.cohomologyGrading (n : ℤ) := by
  classical
  have hmap : (GradedAlgebra.quotientPiece
      (MvPolynomial.weightedHomogeneousSubmodule K (fun i ↦ 2 * M.a i))
      (Ideal.ofList (List.ofFn M.g)) n).map M.baseCohomologyEquivQuotient.toLinearMap =
      M.isDGAlgebra_base.cohomologyGrading (n : ℤ) := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨x, hx, rfl⟩
      exact M.baseCohomologyEquivQuotient_mem_cohomologyGrading n hx
    · intro y hy
      obtain ⟨f, rfl⟩ := M.polyToBaseCohom_surjective y
      let fn : MvPolynomial (Fin M.p) K :=
        ∑ s ∈ f.support.filter
            (fun s ↦ ((Finsupp.weight (fun i ↦ 2 * M.a i) s : ℕ) : ℤ) = (n : ℤ)),
          MvPolynomial.monomial s (f.coeff s)
      have hfn_mem : fn ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun i ↦ 2 * M.a i) n := by
        refine Submodule.sum_mem _ fun s hs ↦ ?_
        have hwt : Finsupp.weight (fun i ↦ 2 * M.a i) s = n :=
          Int.ofNat.inj (Finset.mem_filter.1 hs).2
        exact (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
          (MvPolynomial.isWeightedHomogeneous_monomial (fun i ↦ 2 * M.a i) s (f.coeff s) hwt)
      have hsplit : M.polyToBaseCohom f =
          ∑ s ∈ f.support, M.polyToBaseCohom (MvPolynomial.monomial s (f.coeff s)) := by
        conv_lhs => rw [f.as_sum]
        exact map_sum M.polyToBaseCohom _ _
      have heq_fn : M.polyToBaseCohom f = M.polyToBaseCohom fn := by
        rw [map_sum]
        exact cohomology_eq_filter_sum M.isDGAlgebra_base f.support
          (fun s ↦ M.polyToBaseCohom (MvPolynomial.monomial s (f.coeff s)))
          (fun s ↦ ((Finsupp.weight (fun i ↦ 2 * M.a i) s : ℕ) : ℤ)) (n : ℤ)
          (fun s _ ↦ M.polyToBaseCohom_mem_cohomologyGrading
            ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
              (MvPolynomial.isWeightedHomogeneous_monomial (fun i ↦ 2 * M.a i) s (f.coeff s) rfl)))
          hy hsplit
      refine ⟨Ideal.Quotient.mk (Ideal.ofList (List.ofFn M.g)) fn,
        GradedAlgebra.mk_mem_quotientPiece _ _ hfn_mem, ?_⟩
      exact M.baseCohomologyEquivQuotient_mk fn |>.trans heq_fn.symm
  exact (M.baseCohomologyEquivQuotient.toLinearEquiv.submoduleMap _).trans
    (LinearEquiv.ofEq _ _ hmap)

/-! ### Full cohomology Künneth factorization and generator space dimensions -/

/-- Negative-degree cohomology of the full pure Sullivan DGA `M` vanishes. -/
theorem cohomology_eq_bot_of_neg {q : ℤ} (hq : q < 0) :
    M.isDGAlgebra.cohomologyGrading q = ⊥ :=
  cohomologyGrading_prodDifferential_eq_bot_of_neg M.isDGAlgebra_base
    (isDGAlgebra_zero (signedSymPiece M.extGrading))
    (fun _ hp ↦ M.base_cohomology_eq_bot_of_neg hp)
    (fun _ hp ↦ cohomologyGrading_pureExt_eq_bot_of_neg M.c hp) hq

/-- If the full pure Sullivan DGA `M` has finite graded cohomology dimension, then its base
Koszul DGA also has finite graded cohomology dimension. -/
theorem hasFiniteGradedDim_base_of_cohomology
    (hfin : HasFiniteGradedDim K (fun n : ℕ ↦ M.isDGAlgebra.cohomologyGrading (n : ℤ))) :
    HasFiniteGradedDim K (fun n : ℕ ↦ M.isDGAlgebra_base.cohomologyGrading (n : ℤ)) :=
  hasFiniteGradedDim_left_of_cohomology_prodDifferential M.isDGAlgebra_base
    (isDGAlgebra_zero (signedSymPiece M.extGrading))
    (fun _ hp ↦ M.base_cohomology_eq_bot_of_neg hp)
    (fun _ hp ↦ cohomologyGrading_pureExt_eq_bot_of_neg M.c hp)
    (nontrivial_cohomology_pureExt_zero M.c) hfin

/-- **Künneth Factorization of Pure Sullivan Cohomology:** when `M` has finite graded cohomology
dimension, its cohomology Hilbert–Poincaré polynomial factors as the product of the base Koszul
cohomology Hilbert–Poincaré polynomial and the exterior factor `∏ l, (1 + X ^ (2 * c l + 1))`. -/
theorem hilbertPoincarePoly_cohomology_eq
    (hfin : HasFiniteGradedDim K (fun n : ℕ ↦ M.isDGAlgebra.cohomologyGrading (n : ℤ))) :
    hilbertPoincarePoly K (fun n : ℕ ↦ M.isDGAlgebra.cohomologyGrading (n : ℤ)) =
      hilbertPoincarePoly K (fun n : ℕ ↦ M.isDGAlgebra_base.cohomologyGrading (n : ℤ)) *
        ∏ l : Fin M.k, (1 + Polynomial.X ^ (2 * M.c l + 1)) := by
  have hbase := M.hasFiniteGradedDim_base_of_cohomology hfin
  have hprod : hilbertPoincarePoly K (fun n : ℕ ↦ M.isDGAlgebra.cohomologyGrading (n : ℤ)) =
      hilbertPoincarePoly K (fun n : ℕ ↦ M.isDGAlgebra_base.cohomologyGrading (n : ℤ)) *
        hilbertPoincarePoly K (fun n : ℕ ↦
          (isDGAlgebra_zero (signedSymPiece M.extGrading)).cohomologyGrading (n : ℤ)) :=
    hilbertPoincarePoly_cohomology_prodDifferential M.isDGAlgebra_base
      (isDGAlgebra_zero (signedSymPiece M.extGrading))
      (fun _ hp ↦ M.base_cohomology_eq_bot_of_neg hp)
      (fun _ hp ↦ cohomologyGrading_pureExt_eq_bot_of_neg M.c hp)
      hbase (hasFiniteGradedDim_cohomology_pureExt M.c)
  exact hprod.trans (congrArg _ (hilbertPoincarePoly_cohomology_pureExt M.c))

omit [Invertible (2 : K)] in
private theorem hasFiniteGradedDim_finsupp_grading {n : ℕ} (d : Fin n → ℕ) :
    HasFiniteGradedDim K (fun m : ℕ ↦
      (InternalGrading.finsupp K (fun i : Fin n ↦ (d i : ℤ))).piece (m : ℤ)) := by
  have : ∀ m : ℕ, Module.Finite K
      ((InternalGrading.finsupp K (fun i : Fin n ↦ (d i : ℤ))).piece (m : ℤ)) := fun _ ↦
    inferInstance
  let N : ℕ := Finset.univ.sup d
  refine HasFiniteGradedDim.of_gt_subsingleton (N := N) fun m hm ↦ ?_
  have hbot : (InternalGrading.finsupp K (fun i : Fin n ↦ (d i : ℤ))).piece (m : ℤ) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    ext i
    by_contra hi
    have hdeg := (InternalGrading.mem_finsupp_piece_iff.1 hv) i hi
    have hle : d i ≤ N := Finset.le_sup (Finset.mem_univ i)
    omega
  rw [hbot]; infer_instance

omit [Invertible (2 : K)] in
private theorem finrank_finsupp_grading_piece {n : ℕ} (d : Fin n → ℕ) (m : ℕ) :
    Module.finrank K
      ((InternalGrading.finsupp K (fun i : Fin n ↦ (d i : ℤ))).piece (m : ℤ)) =
      (Finset.univ.filter fun i : Fin n ↦ d i = m).card := by
  let S := Finset.univ.filter fun i : Fin n ↦ d i = m
  let e : (S → K) ≃ₗ[K]
      (InternalGrading.finsupp K (fun i : Fin n ↦ (d i : ℤ))).piece (m : ℤ) :=
    { toFun := fun f ↦
        ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ if hi : i ∈ S then f ⟨i, hi⟩ else 0), by
          rw [InternalGrading.mem_finsupp_piece_iff]
          intro i hi
          by_cases hmem : i ∈ S
          · have hdi : d i = m := (Finset.mem_filter.1 hmem).2
            exact_mod_cast hdi
          · exact absurd (by simp [hmem]) hi⟩
      invFun := fun v i ↦ v.1 i.1
      map_add' := fun f g ↦ by
        apply Subtype.ext; ext i; by_cases h : i ∈ S <;> simp [h]
      map_smul' := fun r f ↦ by
        apply Subtype.ext; ext i; by_cases h : i ∈ S <;> simp [h]
      left_inv := fun f ↦ by
        ext ⟨i, hi⟩; simp [hi]
      right_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext; ext i
        by_cases h : i ∈ S
        · simp [h]
        · have hvi0 : v i = 0 := by
            by_contra hvi
            have hdeg := (InternalGrading.mem_finsupp_piece_iff.1 hv) i hvi
            have hdi : d i = m := by omega
            exact h (Finset.mem_filter.2 ⟨Finset.mem_univ i, hdi⟩)
          simp [h, hvi0] }
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card K, Fintype.card_coe]

omit [Invertible (2 : K)] in
private theorem evenOddGradedDim_finsupp_of_even {n : ℕ} (d : Fin n → ℕ)
    (heven : ∀ i, Even (d i)) :
    evenGradedDim K (fun m : ℕ ↦
      (InternalGrading.finsupp K (fun i : Fin n ↦ (d i : ℤ))).piece (m : ℤ)) = n ∧
    oddGradedDim K (fun m : ℕ ↦
      (InternalGrading.finsupp K (fun i : Fin n ↦ (d i : ℤ))).piece (m : ℤ)) = 0 := by
  let N : ℕ := Finset.univ.sup d
  have hzero : ∀ m > N, Module.finrank K
      ((InternalGrading.finsupp K (fun i : Fin n ↦ (d i : ℤ))).piece (m : ℤ)) = 0 := fun m hm ↦ by
    rw [finrank_finsupp_grading_piece]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have hle : d i ≤ N := Finset.le_sup (Finset.mem_univ i)
    omega
  constructor
  · rw [evenGradedDim_eq_sum_range hzero]
    simp_rw [finrank_finsupp_grading_piece]
    have hsum : ∑ m ∈ Finset.range (N + 1),
        (if Even m then (Finset.univ.filter fun i : Fin n ↦ d i = m).card else 0) =
        ∑ m ∈ Finset.range (N + 1), (Finset.univ.filter fun i : Fin n ↦ d i = m).card := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hm
      · rfl
      · symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hdi
        exact hm (hdi ▸ heven i)
    rw [hsum, ← Finset.card_biUnion]
    · have hunion : (Finset.range (N + 1)).biUnion
          (fun m ↦ Finset.univ.filter fun i : Fin n ↦ d i = m) = Finset.univ := by
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        exact ⟨d i, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)), rfl⟩
      rw [hunion, Finset.card_fin]
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i ha hb
      exact hab ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  · rw [oddGradedDim_eq_sum_range hzero]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    split_ifs with hm
    · rw [finrank_finsupp_grading_piece, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hdi
      exact (Nat.not_odd_iff_even.2 (heven i)) (hdi ▸ hm)
    · rfl

omit [Invertible (2 : K)] in
private theorem evenOddGradedDim_finsupp_of_odd {n : ℕ} (d : Fin n → ℕ)
    (hodd : ∀ i, Odd (d i)) :
    evenGradedDim K (fun m : ℕ ↦
      (InternalGrading.finsupp K (fun i : Fin n ↦ (d i : ℤ))).piece (m : ℤ)) = 0 ∧
    oddGradedDim K (fun m : ℕ ↦
      (InternalGrading.finsupp K (fun i : Fin n ↦ (d i : ℤ))).piece (m : ℤ)) = n := by
  let N : ℕ := Finset.univ.sup d
  have hzero : ∀ m > N, Module.finrank K
      ((InternalGrading.finsupp K (fun i : Fin n ↦ (d i : ℤ))).piece (m : ℤ)) = 0 := fun m hm ↦ by
    rw [finrank_finsupp_grading_piece]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have hle : d i ≤ N := Finset.le_sup (Finset.mem_univ i)
    omega
  constructor
  · rw [evenGradedDim_eq_sum_range hzero]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    split_ifs with hm
    · rw [finrank_finsupp_grading_piece, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hdi
      exact (Nat.not_even_iff_odd.2 (hodd i)) (hdi ▸ hm)
    · rfl
  · rw [oddGradedDim_eq_sum_range hzero]
    simp_rw [finrank_finsupp_grading_piece]
    have hsum : ∑ m ∈ Finset.range (N + 1),
        (if Odd m then (Finset.univ.filter fun i : Fin n ↦ d i = m).card else 0) =
        ∑ m ∈ Finset.range (N + 1), (Finset.univ.filter fun i : Fin n ↦ d i = m).card := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hm
      · rfl
      · symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hdi
        exact hm (hdi ▸ hodd i)
    rw [hsum, ← Finset.card_biUnion]
    · have hunion : (Finset.range (N + 1)).biUnion
          (fun m ↦ Finset.univ.filter fun i : Fin n ↦ d i = m) = Finset.univ := by
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        exact ⟨d i, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)), rfl⟩
      rw [hunion, Finset.card_fin]
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i ha hb
      exact hab ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)

private theorem relGrading_eq_natCast :
    M.relGrading = InternalGrading.finsupp K (fun j : Fin M.r ↦ ((2 * M.b j - 1 : ℕ) : ℤ)) := by
  unfold relGrading pureRelGrading
  congr 1
  funext j
  have hbj := M.hb j
  omega

private theorem evenGrading_eq_natCast :
    M.evenGrading = InternalGrading.finsupp K (fun i : Fin M.p ↦ ((2 * M.a i : ℕ) : ℤ)) := by
  unfold evenGrading pureEvenGrading
  congr 1

private theorem extGrading_eq_natCast :
    M.extGrading = InternalGrading.finsupp K (fun l : Fin M.k ↦ ((2 * M.c l + 1 : ℕ) : ℤ)) := by
  unfold extGrading pureExtGrading
  congr 1

omit [Invertible (2 : K)] in
/-- Degreewise linear equivalence `(G.prod H).piece q ≃ₗ[K] G.piece q × H.piece q`. -/
noncomputable def prodPieceLinearEquiv {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (G : InternalGrading K V ℤ) (H : InternalGrading K W ℤ) (q : ℤ) :
    (G.prod H).piece q ≃ₗ[K] G.piece q × H.piece q where
  toFun z :=
    (⟨z.1.1, (Submodule.mem_prod.1 (by simpa only [InternalGrading.prod_piece] using z.2)).1⟩,
      ⟨z.1.2, (Submodule.mem_prod.1 (by simpa only [InternalGrading.prod_piece] using z.2)).2⟩)
  invFun z := ⟨(z.1.1, z.2.1), by
    rw [InternalGrading.prod_piece, Submodule.mem_prod]
    exact ⟨z.1.2, z.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [Invertible (2 : K)] in
/-- Degreewise `K`-linear equivalences preserve `evenGradedDim`. -/
theorem evenGradedDim_congr_equiv {V W : ℕ → Type*}
    [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)]
    (e : ∀ n, V n ≃ₗ[K] W n) :
    evenGradedDim K V = evenGradedDim K W := by
  simp only [evenGradedDim, (e _).finrank_eq]

omit [Invertible (2 : K)] in
/-- Degreewise `K`-linear equivalences preserve `oddGradedDim`. -/
theorem oddGradedDim_congr_equiv {V W : ℕ → Type*}
    [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)]
    (e : ∀ n, V n ≃ₗ[K] W n) :
    oddGradedDim K V = oddGradedDim K W := by
  simp only [oddGradedDim, (e _).finrank_eq]

/-- The generating graded vector space `V = (V_even ⊕ V_rel) ⊕ V_ext` of `M` has finite graded
dimension. -/
theorem hasFiniteGradedDim_genGrading :
    HasFiniteGradedDim K (fun n : ℕ ↦ M.genGrading.piece (n : ℤ)) := by
  have hev : HasFiniteGradedDim K (fun n : ℕ ↦ M.evenGrading.piece (n : ℤ)) := by
    rw [M.evenGrading_eq_natCast]; exact hasFiniteGradedDim_finsupp_grading _
  have hrel : HasFiniteGradedDim K (fun n : ℕ ↦ M.relGrading.piece (n : ℤ)) := by
    rw [M.relGrading_eq_natCast]; exact hasFiniteGradedDim_finsupp_grading _
  have hext : HasFiniteGradedDim K (fun n : ℕ ↦ M.extGrading.piece (n : ℤ)) := by
    rw [M.extGrading_eq_natCast]; exact hasFiniteGradedDim_finsupp_grading _
  have hbase : HasFiniteGradedDim K (fun n : ℕ ↦ M.baseGrading.piece (n : ℤ)) :=
    (HasFiniteGradedDim.congr fun n ↦
      prodPieceLinearEquiv M.evenGrading M.relGrading (n : ℤ)).mpr
        (HasFiniteGradedDim.prod hev hrel)
  exact (HasFiniteGradedDim.congr fun n ↦
    prodPieceLinearEquiv M.baseGrading M.extGrading (n : ℤ)).mpr
      (HasFiniteGradedDim.prod hbase hext)

/-- The total even-degree generator dimension of `M` equals `M.p`. -/
theorem evenGradedDim_genGrading :
    evenGradedDim K (fun n : ℕ ↦ M.genGrading.piece (n : ℤ)) = M.p := by
  have hev : HasFiniteGradedDim K (fun n : ℕ ↦ M.evenGrading.piece (n : ℤ)) := by
    rw [M.evenGrading_eq_natCast]; exact hasFiniteGradedDim_finsupp_grading _
  have hrel : HasFiniteGradedDim K (fun n : ℕ ↦ M.relGrading.piece (n : ℤ)) := by
    rw [M.relGrading_eq_natCast]; exact hasFiniteGradedDim_finsupp_grading _
  have hext : HasFiniteGradedDim K (fun n : ℕ ↦ M.extGrading.piece (n : ℤ)) := by
    rw [M.extGrading_eq_natCast]; exact hasFiniteGradedDim_finsupp_grading _
  have hbase : HasFiniteGradedDim K (fun n : ℕ ↦ M.baseGrading.piece (n : ℤ)) :=
    (HasFiniteGradedDim.congr fun n ↦
      prodPieceLinearEquiv M.evenGrading M.relGrading (n : ℤ)).mpr
        (HasFiniteGradedDim.prod hev hrel)
  let eGen (n : ℕ) :
      M.genGrading.piece (n : ℤ) ≃ₗ[K] M.baseGrading.piece (n : ℤ) × M.extGrading.piece (n : ℤ) :=
    prodPieceLinearEquiv M.baseGrading M.extGrading (n : ℤ)
  let eBase (n : ℕ) :
      M.baseGrading.piece (n : ℤ) ≃ₗ[K] M.evenGrading.piece (n : ℤ) × M.relGrading.piece (n : ℤ) :=
    prodPieceLinearEquiv M.evenGrading M.relGrading (n : ℤ)
  rw [evenGradedDim_congr_equiv eGen, evenGradedDim_prod hbase hext,
    evenGradedDim_congr_equiv eBase, evenGradedDim_prod hev hrel,
    M.evenGrading_eq_natCast, M.relGrading_eq_natCast, M.extGrading_eq_natCast,
    (evenOddGradedDim_finsupp_of_even (fun i ↦ 2 * M.a i) (fun i ↦ even_two_mul _)).1,
    (evenOddGradedDim_finsupp_of_odd (fun j ↦ 2 * M.b j - 1) (fun j ↦ by
      have hbj := M.hb j; exact ⟨M.b j - 1, by omega⟩)).1,
    (evenOddGradedDim_finsupp_of_odd (fun l ↦ 2 * M.c l + 1) (fun l ↦ ⟨M.c l, rfl⟩)).1]
  omega

/-- The total odd-degree generator dimension of `M` equals `M.r + M.k`. -/
theorem oddGradedDim_genGrading :
    oddGradedDim K (fun n : ℕ ↦ M.genGrading.piece (n : ℤ)) = M.r + M.k := by
  have hev : HasFiniteGradedDim K (fun n : ℕ ↦ M.evenGrading.piece (n : ℤ)) := by
    rw [M.evenGrading_eq_natCast]; exact hasFiniteGradedDim_finsupp_grading _
  have hrel : HasFiniteGradedDim K (fun n : ℕ ↦ M.relGrading.piece (n : ℤ)) := by
    rw [M.relGrading_eq_natCast]; exact hasFiniteGradedDim_finsupp_grading _
  have hext : HasFiniteGradedDim K (fun n : ℕ ↦ M.extGrading.piece (n : ℤ)) := by
    rw [M.extGrading_eq_natCast]; exact hasFiniteGradedDim_finsupp_grading _
  have hbase : HasFiniteGradedDim K (fun n : ℕ ↦ M.baseGrading.piece (n : ℤ)) :=
    (HasFiniteGradedDim.congr fun n ↦
      prodPieceLinearEquiv M.evenGrading M.relGrading (n : ℤ)).mpr
        (HasFiniteGradedDim.prod hev hrel)
  let eGen (n : ℕ) :
      M.genGrading.piece (n : ℤ) ≃ₗ[K] M.baseGrading.piece (n : ℤ) × M.extGrading.piece (n : ℤ) :=
    prodPieceLinearEquiv M.baseGrading M.extGrading (n : ℤ)
  let eBase (n : ℕ) :
      M.baseGrading.piece (n : ℤ) ≃ₗ[K] M.evenGrading.piece (n : ℤ) × M.relGrading.piece (n : ℤ) :=
    prodPieceLinearEquiv M.evenGrading M.relGrading (n : ℤ)
  rw [oddGradedDim_congr_equiv eGen, oddGradedDim_prod hbase hext,
    oddGradedDim_congr_equiv eBase, oddGradedDim_prod hev hrel,
    M.evenGrading_eq_natCast, M.relGrading_eq_natCast, M.extGrading_eq_natCast,
    (evenOddGradedDim_finsupp_of_even (fun i ↦ 2 * M.a i) (fun i ↦ even_two_mul _)).2,
    (evenOddGradedDim_finsupp_of_odd (fun j ↦ 2 * M.b j - 1) (fun j ↦ by
      have hbj := M.hb j; exact ⟨M.b j - 1, by omega⟩)).2,
    (evenOddGradedDim_finsupp_of_odd (fun l ↦ 2 * M.c l + 1) (fun l ↦ ⟨M.c l, rfl⟩)).2]
  omega

/-- The graded (homotopy) Euler characteristic of the generator space `V` of `M` equals
`(M.p : ℤ) - ((M.r + M.k : ℕ) : ℤ)`. -/
theorem gradedEulerChar_genGrading :
    gradedEulerChar K (fun n : ℕ ↦ M.genGrading.piece (n : ℤ)) =
      (M.p : ℤ) - ((M.r + M.k : ℕ) : ℤ) := by
  rw [gradedEulerChar_eq_evenGradedDim_sub_oddGradedDim M.hasFiniteGradedDim_genGrading,
    M.evenGradedDim_genGrading, M.oddGradedDim_genGrading]

/-- If every relation polynomial `M.g j` is decomposable (minimal, every monomial in its support has
total degree `≥ 2`) and `M.p ≠ 0`, then the base cohomology Betti sum `P₀.eval 1` is at least `2`.
-/
theorem two_le_eval_one_base_of_minimal
    (hbase : HasFiniteGradedDim K (fun n : ℕ ↦ M.isDGAlgebra_base.cohomologyGrading (n : ℤ)))
    {P₀ : Polynomial ℤ}
    (hP₀ : P₀ = hilbertPoincarePoly K (fun n : ℕ ↦ M.isDGAlgebra_base.cohomologyGrading (n : ℤ)))
    (h0 : P₀.coeff 0 = 1)
    (hmin : ∀ j : Fin M.r, ∀ s ∈ (M.g j).support, 2 ≤ s.sum fun _ c ↦ c)
    (hp_ne : M.p ≠ 0) : 2 ≤ P₀.eval 1 := by
  let i0 : Fin M.p := ⟨0, Nat.pos_of_ne_zero hp_ne⟩
  let J : Ideal (MvPolynomial (Fin M.p) K) :=
    { carrier := {f | ∀ s ∈ f.support, 2 ≤ s.sum fun _ c ↦ c}
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg s hs ↦ by
        rcases Finset.mem_union.1 (MvPolynomial.support_add hs) with hsf | hsg
        · exact hf s hsf
        · exact hg s hsg
      smul_mem' := fun r {f} hf s hs ↦ by
        have hne : (r * f).coeff s ≠ 0 := MvPolynomial.mem_support_iff.1 hs
        rw [MvPolynomial.coeff_mul] at hne
        obtain ⟨pq, hpq_mem, hpq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have hf_ne : f.coeff pq.2 ≠ 0 := right_ne_zero_of_mul hpq_ne
        have h2 : 2 ≤ pq.2.sum fun _ c ↦ c := hf pq.2 (MvPolynomial.mem_support_iff.2 hf_ne)
        have hsum_eq : s.sum (fun _ c ↦ c) =
            pq.1.sum (fun _ c ↦ c) + pq.2.sum (fun _ c ↦ c) := by
          rw [← (Finset.mem_antidiagonal.1 hpq_mem)]
          exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        omega }
  have hI_le : Ideal.ofList (List.ofFn M.g) ≤ J := by
    rw [Ideal.ofList, Ideal.span_le]
    intro f hf
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
    exact hmin j
  have hX_notMem : (MvPolynomial.X i0 : MvPolynomial (Fin M.p) K) ∉
      Ideal.ofList (List.ofFn M.g) := by
    intro hX
    have hXJ := hI_le hX (Finsupp.single i0 1) (by simp [MvPolynomial.support_X])
    rw [Finsupp.sum_single_index rfl] at hXJ
    omega
  let 𝒲 := MvPolynomial.weightedHomogeneousSubmodule K (fun i ↦ 2 * M.a i)
  let xq : GradedAlgebra.quotientPiece 𝒲 (Ideal.ofList (List.ofFn M.g)) (2 * M.a i0) :=
    ⟨Ideal.Quotient.mk _ (MvPolynomial.X i0),
      GradedAlgebra.mk_mem_quotientPiece _ _
        ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
          (MvPolynomial.isWeightedHomogeneous_X K _ i0))⟩
  have hxq_ne : xq ≠ 0 := fun h0' ↦
    hX_notMem (Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Subtype.val h0'))
  have hpos_q : 0 < Module.finrank K
      (GradedAlgebra.quotientPiece 𝒲 (Ideal.ofList (List.ofFn M.g)) (2 * M.a i0)) := by
    have : Nontrivial
        (GradedAlgebra.quotientPiece 𝒲 (Ideal.ofList (List.ofFn M.g)) (2 * M.a i0)) :=
      ⟨⟨xq, 0, hxq_ne⟩⟩
    have : Module.Finite K (M.isDGAlgebra_base.cohomologyGrading ((2 * M.a i0 : ℕ) : ℤ)) :=
      hbase.finite (2 * M.a i0)
    have : Module.Finite K
        (GradedAlgebra.quotientPiece 𝒲 (Ideal.ofList (List.ofFn M.g)) (2 * M.a i0)) :=
      Module.Finite.equiv (M.baseCohomologyLinearEquivQuotientPiece (2 * M.a i0)).symm
    exact Module.finrank_pos
  have hnonneg : ∀ n, 0 ≤ P₀.coeff n := fun n ↦ by
    rw [hP₀, coeff_hilbertPoincarePoly hbase n]; exact Nat.cast_nonneg _
  have hpos_c : 1 ≤ P₀.coeff (2 * M.a i0) := by
    have hfr := (M.baseCohomologyLinearEquivQuotientPiece (2 * M.a i0)).finrank_eq
    change Module.finrank K
        (GradedAlgebra.quotientPiece 𝒲 (Ideal.ofList (List.ofFn M.g)) (2 * M.a i0)) = _ at hfr
    rw [hP₀, coeff_hilbertPoincarePoly hbase (2 * M.a i0), ← hfr]
    omega
  have hne0 : (0 : ℕ) ≠ 2 * M.a i0 := by have := M.ha i0; omega
  have hsub : ({0, 2 * M.a i0} : Finset ℕ) ⊆ P₀.support := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl <;> (rw [Polynomial.mem_support_iff]; omega)
  rw [Polynomial.eval_eq_sum]
  have hpair : P₀.coeff 0 + P₀.coeff (2 * M.a i0) ≤ ∑ n ∈ P₀.support, P₀.coeff n :=
    calc P₀.coeff 0 + P₀.coeff (2 * M.a i0)
      _ = ∑ n ∈ ({0, 2 * M.a i0} : Finset ℕ), P₀.coeff n := (Finset.sum_pair hne0).symm
      _ ≤ ∑ n ∈ P₀.support, P₀.coeff n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hnonneg n
  have hsum_eq : P₀.sum (fun e a ↦ a * (1 : ℤ) ^ e) = ∑ n ∈ P₀.support, P₀.coeff n := by
    rw [Polynomial.sum_def]; exact Finset.sum_congr rfl fun n _ ↦ by simp
  rw [hsum_eq]; omega

end PureSullivanData

end TauCeti
