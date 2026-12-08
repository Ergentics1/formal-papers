module

public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import PaperLib.RepresentationTheory.HallAlgebra.FockHeisenberg
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Power-Sum Plethysm, Deformed Heisenberg Operators, and Cyclic Exterior Traces

This module constructs the power-sum polynomial presentation
`MvPolynomial ℕ+ R ≃ₐ[R] TauCeti.SymmetricFunction R` over any commutative $\mathbb{Q}$-algebra
$R$, develops the classical and $(q_1, q_2)$-deformed Heisenberg operators together with the
deformed Hall inner product and origin-pushforward intertwiner, proves the plethystic exponential
vertex identity, and establishes the rational kernel $\zeta(x)$ together with the $d$-dimensional
cyclic-shift exterior-power trace theorem.

## Main declarations

- `PaperLib.RepresentationTheory.Symmetric.psumAlgHom`,
  `PaperLib.RepresentationTheory.Symmetric.psumAlgEquiv`,
  `PaperLib.RepresentationTheory.Symmetric.psumAlgHom_weightedHomogeneousComponent`,
  `TauCeti.SymmetricFunction.algHom_ext_psum`: power-sum polynomial freedom and weighted grading.
- `TauCeti.SymmetricFunction.psumMulOp`, `TauCeti.SymmetricFunction.psumAdjOp`,
  `TauCeti.SymmetricFunction.deformedPsumAdjOp`,
  `TauCeti.SymmetricFunction.originPushforwardAlgHom`,
  `TauCeti.SymmetricFunction.deformedHallInner`: Heisenberg operators, origin pushforward,
  deformed Hall inner product, commutation relations, and Hall adjointness.
- `TauCeti.SymmetricFunction.plethysticShiftAlgHom`, `TauCeti.SymmetricFunction.psumShiftDerivSeq`,
  `TauCeti.SymmetricFunction.plethysticExpCoeff`, `TauCeti.SymmetricFunction.plethysticExpPoly`,
  `TauCeti.SymmetricFunction.plethysticShiftAlgHom_eq_plethysticExpPoly`: additive plethystic
  shifts and the plethystic exponential vertex identity.
- `TauCeti.SymmetricFunction.zetaKernel`, `TauCeti.SymmetricFunction.zetaKernel_inv_mul`,
  `TauCeti.SymmetricFunction.zetaLogCoeff`, `TauCeti.SymmetricFunction.cycleShiftPerm`,
  `TauCeti.SymmetricFunction.cycleShiftSign`, `TauCeti.SymmetricFunction.cycleShiftExteriorTrace`,
  `TauCeti.SymmetricFunction.cycleShiftExteriorTrace_eq_prod`: rational kernel $\zeta(x)$ and
  $d$-dimensional cyclic-shift exterior-power trace theorem.
-/

@[expose] public section

open DirectSum Finset MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Power-sum polynomial ring and graded algebra isomorphism -/

section PsumAlgHom

variable (R : Type*) [CommSemiring R]

namespace PaperLib.RepresentationTheory.Symmetric

open TauCeti TauCeti.SymmetricFunction

/-- The $R$-algebra homomorphism $R[X_1, X_2, \dots] \to \Lambda_R$ sending $X_k \mapsto p_k$. -/
noncomputable def psumAlgHom : MvPolynomial ℕ+ R →ₐ[R] SymmetricFunction R :=
  MvPolynomial.aeval fun k : ℕ+ ↦ DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)

@[simp, grind =] theorem psumAlgHom_X (k : ℕ+) :
    psumAlgHom R (MvPolynomial.X k) = DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero) :=
  MvPolynomial.aeval_X _ _

/-- Specializing `psumAlgHom` to $d$ variables substitutes $p_k(x_0, \dots, x_{d-1})$. -/
theorem specialization_psumAlgHom (d : ℕ) (p : MvPolynomial ℕ+ R) :
    specialization R d (psumAlgHom R p) =
      MvPolynomial.aeval (fun k : ℕ+ ↦ psum (Fin d) R (k : ℕ)) p :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (specialization R d).comp (psumAlgHom R))
    (g := MvPolynomial.aeval fun k : ℕ+ ↦ psum (Fin d) R (k : ℕ)) fun _ ↦ by
      simp [psumAlgHom_X]) p

end PaperLib.RepresentationTheory.Symmetric

namespace TauCeti.SymmetricFunction

open PaperLib.RepresentationTheory.Symmetric

/-- Definitional expansion of `PaperLib.RepresentationTheory.Symmetric.psumAlgHom`. -/
theorem psumAlgHom_def :
    psumAlgHom R =
      MvPolynomial.aeval fun k : ℕ+ ↦ DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero) := rfl

private def weightFinsuppToPartition {n : ℕ} (s : ℕ+ →₀ ℕ)
    (hs : Finsupp.weight PNat.val s = n) : n.Partition where
  parts := s.sum fun k m ↦ Multiset.replicate m (k : ℕ)
  parts_pos := by
    intro i hi; rw [Finsupp.sum, Multiset.mem_sum] at hi
    obtain ⟨k, _, hk⟩ := hi; exact Multiset.eq_of_mem_replicate hk ▸ k.pos
  parts_sum := by
    rw [Finsupp.sum, Multiset.sum_sum]
    simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_comm] using hs

/-- Convert a partition $\mu \vdash n$ into its part-multiplicity multi-index
$\mathbb{N}_+ \to_0 \mathbb{N}$. -/
noncomputable def partitionToFinsupp {n : ℕ} (μ : n.Partition) : ℕ+ →₀ ℕ :=
  Finsupp.onFinset (μ.parts.toFinset.preimage PNat.val fun _ _ _ _ h ↦ PNat.coe_injective h)
    (fun k ↦ μ.parts.count (k : ℕ)) (fun _ hk ↦ Finset.mem_preimage.mpr
      (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hk))))

@[simp, grind =] theorem partitionToFinsupp_apply {n : ℕ} (μ : n.Partition) (k : ℕ+) :
    partitionToFinsupp μ k = μ.parts.count (k : ℕ) := rfl

@[simp, grind =] theorem weight_partitionToFinsupp {n : ℕ} (μ : n.Partition) :
    Finsupp.weight PNat.val (partitionToFinsupp μ) = n := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hbij : (∑ k ∈ (partitionToFinsupp μ).support, (partitionToFinsupp μ k) • (k : ℕ)) =
      ∑ i ∈ μ.parts.toFinset, μ.parts.count i * i :=
    Finset.sum_bij (fun k _ ↦ (k : ℕ))
      (fun k hk ↦ Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))))
      (fun _ _ _ _ h ↦ PNat.coe_injective h)
      (fun i hi ↦ ⟨⟨i, μ.parts_pos (Multiset.mem_toFinset.mp hi)⟩,
        Finsupp.mem_support_iff.mpr (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hi)).ne',
        rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij]; simpa [Finset.sum_multiset_count, smul_eq_mul, mul_comm] using μ.parts_sum

private theorem partitionToFinsupp_weightFinsuppToPartition {n : ℕ} (s : ℕ+ →₀ ℕ)
    (hs : Finsupp.weight PNat.val s = n) :
    partitionToFinsupp (weightFinsuppToPartition s hs) = s := by
  classical
  ext k
  change Multiset.count (k : ℕ) (∑ j ∈ s.support, Multiset.replicate (s j) (j : ℕ)) = s k
  rw [Multiset.count_sum', Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    rw [Multiset.count_replicate, ite_eq_right fun h ↦ hjk (PNat.coe_injective h)]
  · intro hk; rw [Finsupp.notMem_support_iff.mp hk, Multiset.replicate_zero, Multiset.count_zero]

private theorem weightFinsuppToPartition_partitionToFinsupp {n : ℕ} (μ : n.Partition) :
    weightFinsuppToPartition (partitionToFinsupp μ) (weight_partitionToFinsupp μ) = μ := by
  classical
  refine Nat.Partition.ext (Multiset.ext.mpr fun i ↦ ?_)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Multiset.count_eq_zero_of_notMem fun h ↦ Nat.lt_irrefl 0 (μ.parts_pos h),
      Multiset.count_eq_zero_of_notMem fun h ↦ Nat.lt_irrefl 0
        ((weightFinsuppToPartition _ _).parts_pos h)]
  · exact DFunLike.congr_fun (partitionToFinsupp_weightFinsuppToPartition (partitionToFinsupp μ)
      (weight_partitionToFinsupp μ)) (⟨i, hi⟩ : ℕ+)

private theorem prod_map_sum_replicate {α M : Type*} [CommMonoid M] {ι : Type*}
    (t : Finset ι) (g : ι → ℕ) (v : ι → α) (f : α → M) :
    ((∑ k ∈ t, Multiset.replicate (g k) (v k)).map f).prod = ∏ k ∈ t, f (v k) ^ g k := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate, ih, Finset.prod_insert ha]

private theorem psumAlgHom_monomial (s : ℕ+ →₀ ℕ) (a : R) :
    psumAlgHom R (MvPolynomial.monomial s a) =
      DirectSum.of _ (Finsupp.weight PNat.val s)
        (a • stablePsumPartBases R (weightFinsuppToPartition s rfl)) :=
  ext_specialization fun d ↦ by
    rw [specialization_psumAlgHom, specialization_of, map_smul, Submodule.coe_smul,
      coe_stableSymmetricProj_stablePsumPart_bases, MvPolynomial.aeval_monomial, psumPart,
      Algebra.smul_def, Finsupp.prod]
    exact congrArg (algebraMap R _ a * ·)
      (prod_map_sum_replicate s.support (fun k ↦ s k) (fun k : ℕ+ ↦ (k : ℕ)) (psum (Fin d) R)).symm

@[simp, grind =] theorem psumAlgHom_monomial_partitionToFinsupp {n : ℕ} (μ : n.Partition) :
    psumAlgHom R (MvPolynomial.monomial (partitionToFinsupp μ) 1) =
      DirectSum.of _ n (stablePsumPartBases R μ) :=
  ext_specialization fun d ↦ by
    rw [psumAlgHom_monomial, one_smul, specialization_of, specialization_of,
      coe_stableSymmetricProj_stablePsumPart_bases, coe_stableSymmetricProj_stablePsumPart_bases]
    have hp : (weightFinsuppToPartition (partitionToFinsupp μ) rfl).parts = μ.parts :=
      congrArg Nat.Partition.parts (weightFinsuppToPartition_partitionToFinsupp μ)
    simp [psumPart, hp]

end TauCeti.SymmetricFunction

namespace PaperLib.RepresentationTheory.Symmetric

open TauCeti TauCeti.SymmetricFunction

/-- `psumAlgHom` intertwines weight-$n$ components and degree-$n$ summands of $\Lambda_R$. -/
theorem psumAlgHom_weightedHomogeneousComponent (p : MvPolynomial ℕ+ R) (n : ℕ) :
    psumAlgHom R (MvPolynomial.weightedHomogeneousComponent PNat.val n p) =
      DirectSum.of _ n (psumAlgHom R p n) := by
  induction p using MvPolynomial.induction_on' with
  | add _ _ hp hq => simp only [map_add, DirectSum.add_apply, hp, hq]
  | monomial s a =>
    rw [MvPolynomial.weightedHomogeneousComponent_of_mem
      (MvPolynomial.isWeightedHomogeneous_monomial PNat.val s a rfl), psumAlgHom_monomial]
    split_ifs with h
    · subst h; rw [DirectSum.of_eq_same, psumAlgHom_monomial]
    · rw [map_zero, DirectSum.of_eq_of_ne _ _ _ h, map_zero]

end PaperLib.RepresentationTheory.Symmetric

namespace TauCeti.SymmetricFunction

open PaperLib.RepresentationTheory.Symmetric

/-- A weighted-homogeneous polynomial of weight $n$ in the power sums maps into degree $n$. -/
theorem psumAlgHom_of_isWeightedHomogeneous {p : MvPolynomial ℕ+ R} {n : ℕ}
    (hp : p.IsWeightedHomogeneous PNat.val n) :
    psumAlgHom R p = DirectSum.of _ n (psumAlgHom R p n) := by
  conv_lhs => rw [← MvPolynomial.weightedHomogeneousComponent_eq_self hp]
  exact psumAlgHom_weightedHomogeneousComponent R p n

end TauCeti.SymmetricFunction

end PsumAlgHom

section PsumAlgEquiv

variable (R : Type*) [CommRing R] [Algebra ℚ R]

namespace PaperLib.RepresentationTheory.Symmetric

open TauCeti TauCeti.SymmetricFunction

/-- Over any commutative $\mathbb{Q}$-algebra $R$, `psumAlgHom R` is injective. -/
theorem psumAlgHom_injective : Function.Injective (psumAlgHom R) := by
  classical
  refine (injective_iff_map_eq_zero _).mpr fun p hp ↦ MvPolynomial.ext _ _ fun s ↦ ?_
  set n := Finsupp.weight PNat.val s
  set q := MvPolynomial.weightedHomogeneousComponent PNat.val n p
  have hq0 : psumAlgHom R q = 0 := by
    rw [psumAlgHom_weightedHomogeneousComponent, hp, DirectSum.zero_apply, map_zero]
  have hq_hom := MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := PNat.val) n p
  have hq_exp : q = ∑ μ : n.Partition,
      q.coeff (partitionToFinsupp μ) • MvPolynomial.monomial (partitionToFinsupp μ) 1 := by
    ext t; rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases ht : Finsupp.weight PNat.val t = n
    · rw [Finset.sum_eq_single (weightFinsuppToPartition t ht)]
      · rw [partitionToFinsupp_weightFinsuppToPartition, ite_eq_left rfl]
      · intro μ _ hμ; refine ite_eq_right fun h ↦ hμ ?_
        subst h; exact (weightFinsuppToPartition_partitionToFinsupp μ).symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact Classical.byContradiction fun hne ↦ ht (hq_hom hne)
      · intro μ _; refine ite_eq_right fun (h : partitionToFinsupp μ = t) ↦
          ht (h ▸ weight_partitionToFinsupp μ)
  have hlin : ∑ μ : n.Partition, q.coeff (partitionToFinsupp μ) • psumPart (Fin n) R μ = 0 := by
    have hspec : specialization R n (psumAlgHom R q) = 0 := by rw [hq0, map_zero]
    rw [hq_exp, map_sum, map_sum] at hspec
    exact (Finset.sum_congr rfl fun μ _ ↦ by
      rw [map_smul, map_smul, psumAlgHom_monomial_partitionToFinsupp, specialization_of,
        coe_stableSymmetricProj_stablePsumPart_bases]).symm.trans hspec
  have hqs := Fintype.linearIndependent_iff.mp
    (linearIndependent_psumPart (Fin n) R (by simp : n ≤ Fintype.card (Fin n)))
    (fun μ ↦ q.coeff (partitionToFinsupp μ)) hlin (weightFinsuppToPartition s rfl)
  rw [partitionToFinsupp_weightFinsuppToPartition] at hqs
  simpa [q, n, MvPolynomial.coeff_weightedHomogeneousComponent] using hqs

/-- Over any commutative $\mathbb{Q}$-algebra $R$, `psumAlgHom R` is surjective. -/
theorem psumAlgHom_surjective : Function.Surjective (psumAlgHom R) := fun x ↦ by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ hx hy => obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, map_add _ _ _⟩
  | of n f =>
    refine ⟨∑ μ : n.Partition,
        (stablePsumBasis R n).repr f μ • MvPolynomial.monomial (partitionToFinsupp μ) 1, ?_⟩
    rw [map_sum, Finset.sum_congr rfl fun μ _ ↦ (by
      rw [map_smul, psumAlgHom_monomial_partitionToFinsupp]
      exact (map_smul (DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n) _ _).symm :
        psumAlgHom R _ = DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n
          ((stablePsumBasis R n).repr f μ • stablePsumPartBases R μ)), ← map_sum]
    exact congrArg (DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n)
      (by simpa only [stablePsumBasis_apply] using (stablePsumBasis R n).sum_repr f)

end PaperLib.RepresentationTheory.Symmetric

namespace TauCeti.SymmetricFunction

open PaperLib.RepresentationTheory.Symmetric

/-- Over any commutative $\mathbb{Q}$-algebra $R$, `psumAlgHom R` is bijective. -/
theorem psumAlgHom_bijective : Function.Bijective (psumAlgHom R) :=
  ⟨psumAlgHom_injective R, psumAlgHom_surjective R⟩

end TauCeti.SymmetricFunction

namespace PaperLib.RepresentationTheory.Symmetric

open TauCeti TauCeti.SymmetricFunction

/-- **Power-sum polynomial freedom**: over any commutative $\mathbb{Q}$-algebra $R$, $\Lambda_R$ is
canonically isomorphic to $R[X_1, X_2, \dots]$ via $X_k \mapsto p_k$. -/
noncomputable def psumAlgEquiv : MvPolynomial ℕ+ R ≃ₐ[R] SymmetricFunction R :=
  AlgEquiv.ofBijective (psumAlgHom R) (psumAlgHom_bijective R)

@[simp, grind =] theorem psumAlgEquiv_apply (p : MvPolynomial ℕ+ R) :
    psumAlgEquiv R p = psumAlgHom R p := rfl

@[simp, grind =] theorem psumAlgEquiv_symm_of_stablePsum (k : ℕ+) :
    (psumAlgEquiv R).symm (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) = MvPolynomial.X k := by
  rw [AlgEquiv.symm_apply_eq, psumAlgEquiv_apply, psumAlgHom_X]

/-- Degree-$n$ symmetric functions map to weight-$n$ polynomials under `(psumAlgEquiv R).symm`. -/
theorem isWeightedHomogeneous_psumAlgEquiv_symm_of {n : ℕ} (f : stableSymmetricSubmodule R n) :
    ((psumAlgEquiv R).symm (DirectSum.of _ n f)).IsWeightedHomogeneous PNat.val n := by
  have heq : MvPolynomial.weightedHomogeneousComponent PNat.val n
      ((psumAlgEquiv R).symm (DirectSum.of _ n f)) =
      (psumAlgEquiv R).symm (DirectSum.of _ n f) :=
    (psumAlgEquiv R).injective (by
      rw [psumAlgEquiv_apply, psumAlgHom_weightedHomogeneousComponent, ← psumAlgEquiv_apply,
        AlgEquiv.apply_symm_apply, DirectSum.of_eq_same])
  exact heq ▸ MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous n _

end PaperLib.RepresentationTheory.Symmetric

namespace TauCeti.SymmetricFunction

open PaperLib.RepresentationTheory.Symmetric

/-- Definitional expansion of `PaperLib.RepresentationTheory.Symmetric.psumAlgEquiv`. -/
theorem psumAlgEquiv_def :
    psumAlgEquiv R = AlgEquiv.ofBijective (psumAlgHom R) (psumAlgHom_bijective R) := rfl

theorem psumAlgEquiv_X (k : ℕ+) :
    psumAlgEquiv R (MvPolynomial.X k) = DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero) :=
  psumAlgHom_X R k

@[simp, grind =] theorem psumAlgEquiv_symm_of_stablePsumPart {n : ℕ} (μ : n.Partition) :
    (psumAlgEquiv R).symm (DirectSum.of _ n (stablePsumPartBases R μ)) =
      MvPolynomial.monomial (partitionToFinsupp μ) 1 := by
  rw [AlgEquiv.symm_apply_eq, psumAlgEquiv_apply, psumAlgHom_monomial_partitionToFinsupp]

/-- An element $f \in \Lambda_R$ vanishes above degree $N$ iff `(psumAlgEquiv R).symm f` has
weighted total degree at most $N$. -/
theorem weightedTotalDegree_psumAlgEquiv_symm_le_iff (f : SymmetricFunction R) (N : ℕ) :
    ((psumAlgEquiv R).symm f).weightedTotalDegree PNat.val ≤ N ↔ ∀ n, N < n → f n = 0 := by
  classical
  refine ⟨fun hdeg n hn ↦ ?_, fun hvan ↦ ?_⟩
  · have h0 :
        MvPolynomial.weightedHomogeneousComponent PNat.val n ((psumAlgEquiv R).symm f) = 0 :=
      MvPolynomial.ext _ _ fun s ↦ by
        rw [MvPolynomial.coeff_weightedHomogeneousComponent]
        split_ifs with hs
        · by_contra hne
          have := MvPolynomial.le_weightedTotalDegree PNat.val
            (MvPolynomial.mem_support_iff.mpr hne)
          omega
        · rfl
    have hof := psumAlgHom_weightedHomogeneousComponent R ((psumAlgEquiv R).symm f) n
    rw [h0, map_zero, ← psumAlgEquiv_apply, AlgEquiv.apply_symm_apply] at hof
    simpa [DirectSum.of_eq_same] using congrArg (fun x : SymmetricFunction R ↦ x n) hof.symm
  · rw [MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
    intro s hs; by_contra hgt; push Not at hgt
    have hcomp := psumAlgHom_weightedHomogeneousComponent R ((psumAlgEquiv R).symm f)
      (Finsupp.weight PNat.val s)
    rw [show psumAlgHom R ((psumAlgEquiv R).symm f) = f from (psumAlgEquiv R).apply_symm_apply f,
      hvan _ hgt, map_zero] at hcomp
    have hcs := congrArg (fun q : MvPolynomial ℕ+ R ↦ q.coeff s)
      (psumAlgHom_injective R (hcomp.trans (map_zero _).symm))
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, ite_eq_left rfl] at hcs
    exact (MvPolynomial.mem_support_iff.mp hs) hcs

variable {R} in
/-- Algebra homomorphisms out of $\Lambda_R$ over a $\mathbb{Q}$-algebra $R$ are determined by
their values on the power sums $p_k$. -/
theorem algHom_ext_psum {A : Type*} [Semiring A] [Algebra R A]
    {f g : SymmetricFunction R →ₐ[R] A}
    (h : ∀ k : ℕ+, f (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) =
      g (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero))) : f = g :=
  AlgHom.ext fun x ↦ by
    obtain ⟨p, rfl⟩ := (psumAlgEquiv R).surjective x
    exact DFunLike.congr_fun (MvPolynomial.algHom_ext (f := f.comp (psumAlgEquiv R).toAlgHom)
      (g := g.comp (psumAlgEquiv R).toAlgHom) fun k ↦ by simpa [psumAlgEquiv_X] using h k) p

end TauCeti.SymmetricFunction

end PsumAlgEquiv

namespace TauCeti.SymmetricFunction

open PaperLib.RepresentationTheory.Symmetric

/-! ### Classical and $(q_1, q_2)$-deformed Heisenberg operators and Hall inner product -/

section HeisenbergOperators

/-- Multiplication by the $k$-th power-sum symmetric function $p_k$ on $\Lambda_R$. -/
noncomputable def psumMulOp (R : Type*) [CommSemiring R] (k : ℕ+) :
    Module.End R (SymmetricFunction R) :=
  LinearMap.mulLeft R (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero))

/-- Definitional expansion of `TauCeti.SymmetricFunction.psumMulOp`. -/
theorem psumMulOp_def (R : Type*) [CommSemiring R] (k : ℕ+) :
    psumMulOp R k = LinearMap.mulLeft R (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) := rfl

@[simp, grind =] theorem psumMulOp_apply (R : Type*) [CommSemiring R] (k : ℕ+)
    (f : SymmetricFunction R) :
    psumMulOp R k f = DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero) * f := rfl

/-- Power-sum multiplication operators commute pairwise. -/
theorem lie_psumMulOp_psumMulOp (R : Type*) [CommRing R] (k l : ℕ+) :
    ⁅psumMulOp R k, psumMulOp R l⁆ = 0 :=
  LinearMap.ext fun f ↦ by
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, psumMulOp_apply,
      LinearMap.zero_apply]; ring

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The classical adjoint derivation $p_k^\dagger = k \partial / \partial p_k$ on $\Lambda_R$. -/
noncomputable def psumAdjOp (k : ℕ+) : Module.End R (SymmetricFunction R) :=
  (psumAlgEquiv R).toLinearEquiv.conj ((k : R) • (MvPolynomial.pderiv k).toLinearMap)

/-- Definitional expansion of `TauCeti.SymmetricFunction.psumAdjOp`. -/
theorem psumAdjOp_def (k : ℕ+) :
    psumAdjOp R k =
      (psumAlgEquiv R).toLinearEquiv.conj ((k : R) • (MvPolynomial.pderiv k).toLinearMap) := rfl

@[simp, grind =] theorem psumAdjOp_apply (k : ℕ+) (f : SymmetricFunction R) :
    psumAdjOp R k f =
      psumAlgEquiv R ((k : R) • MvPolynomial.pderiv k ((psumAlgEquiv R).symm f)) := rfl

theorem psumAdjOp_psumAlgEquiv (k : ℕ+) (p : MvPolynomial ℕ+ R) :
    psumAdjOp R k (psumAlgEquiv R p) = psumAlgEquiv R ((k : R) • MvPolynomial.pderiv k p) := by
  rw [psumAdjOp_apply, AlgEquiv.symm_apply_apply]

theorem psumAdjOp_one (k : ℕ+) : psumAdjOp R k 1 = 0 := by
  rw [psumAdjOp_apply, map_one, MvPolynomial.pderiv_one, smul_zero, map_zero]

/-- `psumAdjOp R k` satisfies the Leibniz rule on $\Lambda_R$. -/
theorem psumAdjOp_mul (k : ℕ+) (f g : SymmetricFunction R) :
    psumAdjOp R k (f * g) = psumAdjOp R k f * g + f * psumAdjOp R k g := by
  obtain ⟨p, rfl⟩ := (psumAlgEquiv R).surjective f
  obtain ⟨q, rfl⟩ := (psumAlgEquiv R).surjective g
  rw [← map_mul, psumAdjOp_psumAlgEquiv, MvPolynomial.pderiv_mul, smul_add, map_add,
    ← smul_mul_assoc, ← mul_smul_comm, map_mul, map_mul, psumAdjOp_psumAlgEquiv,
    psumAdjOp_psumAlgEquiv]

theorem psumAdjOp_of_stablePsum (k l : ℕ+) :
    psumAdjOp R k (DirectSum.of _ (l : ℕ) (stablePsum R l.ne_zero)) =
      if k = l then (k : R) • 1 else 0 := by
  rw [psumAdjOp_apply, psumAlgEquiv_symm_of_stablePsum, MvPolynomial.pderiv_X, Pi.single_apply]
  by_cases h : k = l
  · subst h; simp
  · simp [h, Ne.symm h]

section

variable {R}

/-- The $(q_1, q_2)$-deformed affine-plane adjoint derivation
$p_{k,q_1,q_2}^\dagger = (1 - q_1^k)(1 - q_2^k) p_k^\dagger$ on $\Lambda_R$. -/
noncomputable def deformedPsumAdjOp (q₁ q₂ : R) (k : ℕ+) :
    Module.End R (SymmetricFunction R) :=
  ((1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) • psumAdjOp R k

/-- Definitional expansion of `TauCeti.SymmetricFunction.deformedPsumAdjOp`. -/
theorem deformedPsumAdjOp_def (q₁ q₂ : R) (k : ℕ+) :
    deformedPsumAdjOp q₁ q₂ k = ((1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) • psumAdjOp R k := rfl

@[simp, grind =] theorem deformedPsumAdjOp_apply (q₁ q₂ : R) (k : ℕ+) (f : SymmetricFunction R) :
    deformedPsumAdjOp q₁ q₂ k f = ((1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) • psumAdjOp R k f :=
  rfl

/-- `deformedPsumAdjOp q₁ q₂ k` satisfies the Leibniz rule on $\Lambda_R$. -/
theorem deformedPsumAdjOp_mul (q₁ q₂ : R) (k : ℕ+) (f g : SymmetricFunction R) :
    deformedPsumAdjOp q₁ q₂ k (f * g) =
      deformedPsumAdjOp q₁ q₂ k f * g + f * deformedPsumAdjOp q₁ q₂ k g := by
  simp only [deformedPsumAdjOp_apply, psumAdjOp_mul, smul_add, smul_mul_assoc, mul_smul_comm]

end

/-- Classical power-sum adjoint derivations commute pairwise. -/
theorem lie_psumAdjOp_psumAdjOp (k l : ℕ+) : ⁅psumAdjOp R k, psumAdjOp R l⁆ = 0 :=
  LinearMap.ext fun f ↦ by
    obtain ⟨p, rfl⟩ := (psumAlgEquiv R).surjective f
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, psumAdjOp_psumAlgEquiv,
      LinearMap.zero_apply, map_smul, MvPolynomial.pderiv_comm k l p, smul_comm (k : R) (l : R),
      sub_self]

/-- **Classical Heisenberg commutation relation**:
$[p_k^\dagger, p_l] = k \delta_{k,l} \cdot \mathrm{id}$. -/
theorem lie_psumAdjOp_psumMulOp (k l : ℕ+) :
    ⁅psumAdjOp R k, psumMulOp R l⁆ = if k = l then (k : R) • 1 else 0 :=
  LinearMap.ext fun f ↦ by
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, psumMulOp_apply,
      psumMulOp_apply, psumAdjOp_mul, psumAdjOp_of_stablePsum, add_sub_cancel_right]
    split_ifs <;> simp

section

variable {R}

/-- $(q_1, q_2)$-deformed adjoint derivations commute pairwise. -/
theorem lie_deformedPsumAdjOp_deformedPsumAdjOp (q₁ q₂ : R) (k l : ℕ+) :
    ⁅deformedPsumAdjOp q₁ q₂ k, deformedPsumAdjOp q₁ q₂ l⁆ = 0 := by
  have h := lie_psumAdjOp_psumAdjOp R k l
  rw [Ring.lie_def, sub_eq_zero] at h
  rw [deformedPsumAdjOp_def, deformedPsumAdjOp_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, mul_comm ((1 - q₁ ^ (k : ℕ)) * _), h,
    sub_self]

/-- **$(q_1, q_2)$-deformed Heisenberg commutation relation**:
$[p_{k,q_1,q_2}^\dagger, p_l] = \delta_{k,l} k (1 - q_1^k)(1 - q_2^k) \cdot \mathrm{id}$. -/
theorem lie_deformedPsumAdjOp_psumMulOp (q₁ q₂ : R) (k l : ℕ+) :
    ⁅deformedPsumAdjOp q₁ q₂ k, psumMulOp R l⁆ =
      if k = l then ((k : R) * (1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) • 1 else 0 := by
  rw [deformedPsumAdjOp_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    ← Ring.lie_def, lie_psumAdjOp_psumMulOp]
  split_ifs
  · rw [smul_smul]; congr 1; ring
  · simp

/-- The **origin-pushforward algebra endomorphism** $\Phi_{q_1, q_2} : \Lambda_R \to \Lambda_R$
sending $p_k \mapsto (1 - q_1^k)(1 - q_2^k) p_k$. -/
noncomputable def originPushforwardAlgHom (q₁ q₂ : R) :
    SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  (MvPolynomial.aeval fun k : ℕ+ ↦
    ((1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) •
      DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)).comp (psumAlgEquiv R).symm.toAlgHom

/-- Definitional expansion of `TauCeti.SymmetricFunction.originPushforwardAlgHom`. -/
theorem originPushforwardAlgHom_def (q₁ q₂ : R) :
    originPushforwardAlgHom q₁ q₂ =
      (MvPolynomial.aeval fun k : ℕ+ ↦
        ((1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) •
          DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)).comp
        (psumAlgEquiv R).symm.toAlgHom := rfl

@[simp, grind =] theorem originPushforwardAlgHom_of_stablePsum (q₁ q₂ : R) (k : ℕ+) :
    originPushforwardAlgHom q₁ q₂ (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) =
      ((1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) •
        DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero) := by
  simp [originPushforwardAlgHom_def]

private theorem originPushforwardAlgHom_psumAlgEquiv_monomial (q₁ q₂ : R) (s : ℕ+ →₀ ℕ) :
    originPushforwardAlgHom q₁ q₂ (psumAlgEquiv R (MvPolynomial.monomial s 1)) =
      (s.prod fun k m ↦ ((1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) ^ m) •
        psumAlgEquiv R (MvPolynomial.monomial s 1) := by
  rw [originPushforwardAlgHom_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply, MvPolynomial.aeval_monomial, map_one, one_mul, psumAlgEquiv_apply,
    psumAlgHom_def, MvPolynomial.aeval_monomial, map_one, one_mul, Algebra.smul_def,
    map_finsuppProd, Finsupp.prod, Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [smul_pow, Algebra.smul_def]

/-- Action of `originPushforwardAlgHom` on power-sum partition products $p_\lambda$. -/
theorem originPushforwardAlgHom_of_stablePsumPart (q₁ q₂ : R) {n : ℕ} (lam : n.Partition) :
    originPushforwardAlgHom q₁ q₂ (DirectSum.of _ n (stablePsumPartBases R lam)) =
      (lam.parts.map fun i ↦ (1 - q₁ ^ i) * (1 - q₂ ^ i)).prod •
        DirectSum.of _ n (stablePsumPartBases R lam) := by
  rw [← psumAlgHom_monomial_partitionToFinsupp R lam, ← psumAlgEquiv_apply,
    originPushforwardAlgHom_psumAlgEquiv_monomial]
  congr 1
  have hp : lam.parts = (weightFinsuppToPartition (partitionToFinsupp lam)
      (weight_partitionToFinsupp lam)).parts :=
    (congrArg Nat.Partition.parts (weightFinsuppToPartition_partitionToFinsupp lam)).symm
  rw [hp]; exact (prod_map_sum_replicate (partitionToFinsupp lam).support
    (fun k ↦ partitionToFinsupp lam k) (fun k : ℕ+ ↦ (k : ℕ))
    (fun i ↦ (1 - q₁ ^ i) * (1 - q₂ ^ i))).symm

/-- `originPushforwardAlgHom` intertwines `psumAdjOp` and `deformedPsumAdjOp`. -/
theorem psumAdjOp_originPushforwardAlgHom (q₁ q₂ : R) (k : ℕ+) (f : SymmetricFunction R) :
    psumAdjOp R k (originPushforwardAlgHom q₁ q₂ f) =
      originPushforwardAlgHom q₁ q₂ (deformedPsumAdjOp q₁ q₂ k f) := by
  obtain ⟨p, rfl⟩ := (psumAlgEquiv R).surjective f
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : psumAlgEquiv R (MvPolynomial.C a) = a • (1 : SymmetricFunction R) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
    simp [h1]
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | mul_X p l ih =>
    rw [map_mul, psumAlgEquiv_X, map_mul, originPushforwardAlgHom_of_stablePsum, psumAdjOp_mul,
      deformedPsumAdjOp_mul, map_add, map_mul, map_mul, ih, originPushforwardAlgHom_of_stablePsum]
    simp only [deformedPsumAdjOp_apply, psumAdjOp_of_stablePsum, map_smul]
    split_ifs with hkl
    · subst hkl; rw [map_smul, map_one]
    · simp

end

private def zFinsupp (s : ℕ+ →₀ ℕ) : ℕ :=
  s.prod fun k m ↦ (k : ℕ) ^ m * Nat.factorial m

private theorem zFinsupp_eq_zPart (s : ℕ+ →₀ ℕ) :
    zFinsupp s = zPart (weightFinsuppToPartition s rfl) := by
  classical
  set μ := weightFinsuppToPartition s rfl
  have hcount : ∀ k : ℕ+, μ.parts.count (k : ℕ) = s k :=
    DFunLike.congr_fun (partitionToFinsupp_weightFinsuppToPartition s rfl)
  have hsupp : μ.parts.toFinset = s.support.image PNat.val := by
    ext i; simp only [Multiset.mem_toFinset, Finset.mem_image, Finsupp.mem_support_iff]
    refine ⟨fun hi ↦ ⟨(⟨i, μ.parts_pos hi⟩ : ℕ+), ?_, rfl⟩,
      fun ⟨k, hk, hki⟩ ↦ hki ▸ Multiset.count_pos.mp (Nat.pos_of_ne_zero (hcount k ▸ hk))⟩
    rw [← hcount (⟨i, μ.parts_pos hi⟩ : ℕ+)]; exact (Multiset.count_pos.mpr hi).ne'
  rw [zPart_def, hsupp, Finset.prod_image fun _ _ _ _ h ↦ PNat.coe_injective h, zFinsupp,
    Finsupp.prod]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [partMultiplicity_eq_count, hcount k]

private theorem zFinsupp_add_single (s : ℕ+ →₀ ℕ) (k : ℕ+) :
    zFinsupp (s + Finsupp.single k 1) = zFinsupp s * (k : ℕ) * (s k + 1) := by
  classical
  let t : ℕ+ →₀ ℕ := s + Finsupp.single k 1
  have hprod : ∀ u : ℕ+ →₀ ℕ, u.support ⊆ insert k s.support →
      zFinsupp u = ∏ j ∈ insert k (s.support.erase k), (j : ℕ) ^ u j * Nat.factorial (u j) := by
    intro u hu
    rw [show insert k (s.support.erase k) = insert k s.support by ext x; simp [or_iff_not_imp_left],
      zFinsupp, Finsupp.prod, Finset.prod_subset hu]
    intro j _ hj; rw [Finsupp.notMem_support_iff.mp hj]; simp
  have ht_sub : t.support ⊆ insert k s.support := fun j hj ↦ by
    by_cases hkj : k = j
    · subst hkj; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr (by
        simpa [t, hkj] using Finsupp.mem_support_iff.mp hj))
  have hrest : ∏ j ∈ s.support.erase k, (j : ℕ) ^ t j * Nat.factorial (t j) =
      ∏ j ∈ s.support.erase k, (j : ℕ) ^ s j * Nat.factorial (s j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [t, (Finset.mem_erase.mp hj).1.symm]
  change zFinsupp t = _
  rw [hprod t ht_sub, hprod s (Finset.subset_insert _ _),
    Finset.prod_insert (Finset.notMem_erase k _), Finset.prod_insert (Finset.notMem_erase k _),
    hrest, show t k = s k + 1 by simp [t], pow_succ, Nat.factorial_succ]; ring

omit [Algebra ℚ R] in
private theorem hallInner_psumAlgHom_monomial (s t : ℕ+ →₀ ℕ) :
    hallInner R (psumAlgHom R (MvPolynomial.monomial s 1))
        (psumAlgHom R (MvPolynomial.monomial t 1)) =
      if s = t then (zFinsupp s : R) else 0 := by
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left rfl, psumAlgHom_monomial, one_smul, hallInner_of_same,
      stableHallInner_stablePsumPart, ite_eq_left rfl, zFinsupp_eq_zPart]
  · rw [ite_eq_right hst, psumAlgHom_monomial, psumAlgHom_monomial, one_smul, one_smul]
    by_cases hdeg : Finsupp.weight PNat.val s = Finsupp.weight PNat.val t
    · have hof : DirectSum.of (fun n ↦ stableSymmetricSubmodule R n) (Finsupp.weight PNat.val t)
          (stablePsumPartBases R (weightFinsuppToPartition t rfl)) =
          DirectSum.of (fun n ↦ stableSymmetricSubmodule R n) (Finsupp.weight PNat.val s)
            (stablePsumPartBases R (weightFinsuppToPartition t hdeg.symm)) :=
        ext_specialization fun d ↦ by
          simp only [specialization_of, coe_stableSymmetricProj_stablePsumPart_bases, psumPart]; rfl
      rw [hof, hallInner_of_same, stableHallInner_stablePsumPart]
      refine ite_eq_right fun heq ↦ hst ?_
      rw [← partitionToFinsupp_weightFinsuppToPartition s rfl,
        ← partitionToFinsupp_weightFinsuppToPartition t hdeg.symm]
      exact congrArg partitionToFinsupp heq
    · exact hallInner_of_ne hdeg _ _

/-- **Classical Hall adjointness**: `psumAdjOp R k` is adjoint to `psumMulOp R k` with respect to
`TauCeti.SymmetricFunction.hallInner R`. -/
theorem hallInner_psumMulOp (k : ℕ+) (f g : SymmetricFunction R) :
    hallInner R (psumMulOp R k f) g = hallInner R f (psumAdjOp R k g) := by
  obtain ⟨p, rfl⟩ := (psumAlgEquiv R).surjective f
  obtain ⟨q, rfl⟩ := (psumAlgEquiv R).surjective g
  induction p using MvPolynomial.induction_on' with
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | monomial s a =>
    induction q using MvPolynomial.induction_on' with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial t b =>
      have hsm : ∀ (u : ℕ+ →₀ ℕ) (r : R), MvPolynomial.monomial u r =
          r • MvPolynomial.monomial u (1 : R) := fun u r ↦ by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [psumMulOp_apply, ← psumAlgEquiv_X, ← map_mul, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul, add_comm (Finsupp.single k 1) s,
        psumAdjOp_psumAlgEquiv, MvPolynomial.pderiv_monomial, MvPolynomial.smul_monomial,
        hsm (s + Finsupp.single k 1) a, hsm t b, hsm s a,
        hsm (t - Finsupp.single k 1) ((k : R) • (b * (t k : R)))]
      simp only [map_smul, LinearMap.smul_apply, psumAlgEquiv_apply, hallInner_psumAlgHom_monomial,
        smul_eq_mul]
      split_ifs with h1 h2 h2
      · subst h1; rw [zFinsupp_add_single, Finsupp.add_apply, Finsupp.single_eq_same]; push_cast
        ring
      · exact absurd (h1 ▸ (add_tsub_cancel_right s (Finsupp.single k 1)).symm) h2
      · by_cases htk : t k = 0
        · simp [htk]
        · refine absurd (h2 ▸ Finsupp.ext fun j ↦ ?_) h1
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hkj : k = j
          · subst hkj; simp only [↓reduceIte]; omega
          · simp [hkj]
      · simp

section

variable {R}

/-- Self-adjointness of `originPushforwardAlgHom` with respect to `hallInner R`. -/
theorem hallInner_originPushforwardAlgHom_comm (q₁ q₂ : R) (f g : SymmetricFunction R) :
    hallInner R (originPushforwardAlgHom q₁ q₂ f) g =
      hallInner R f (originPushforwardAlgHom q₁ q₂ g) := by
  obtain ⟨p, rfl⟩ := (psumAlgEquiv R).surjective f
  obtain ⟨q, rfl⟩ := (psumAlgEquiv R).surjective g
  induction p using MvPolynomial.induction_on' with
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | monomial s a =>
    induction q using MvPolynomial.induction_on' with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial t b =>
      have hsm : ∀ (u : ℕ+ →₀ ℕ) (r : R), MvPolynomial.monomial u r =
          r • MvPolynomial.monomial u (1 : R) := fun u r ↦ by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsm s a, hsm t b]
      simp only [map_smul, LinearMap.smul_apply, originPushforwardAlgHom_psumAlgEquiv_monomial]
      simp only [psumAlgEquiv_apply, hallInner_psumAlgHom_monomial, smul_eq_mul]
      split_ifs with hst
      · subst hst; ring
      · simp

/-- The **$(q_1, q_2)$-deformed Hall inner product** on $\Lambda_R$, defined by
$\langle f, g \rangle_{q_1, q_2} = \langle \Phi_{q_1, q_2}(f), g \rangle$. -/
noncomputable def deformedHallInner (q₁ q₂ : R) :
    LinearMap.BilinForm R (SymmetricFunction R) :=
  (hallInner R).comp (originPushforwardAlgHom q₁ q₂).toLinearMap LinearMap.id

/-- Definitional expansion of `TauCeti.SymmetricFunction.deformedHallInner`. -/
theorem deformedHallInner_def (q₁ q₂ : R) :
    deformedHallInner q₁ q₂ =
      (hallInner R).comp (originPushforwardAlgHom q₁ q₂).toLinearMap LinearMap.id := rfl

@[simp, grind =] theorem deformedHallInner_apply (q₁ q₂ : R) (f g : SymmetricFunction R) :
    deformedHallInner q₁ q₂ f g = hallInner R (originPushforwardAlgHom q₁ q₂ f) g := rfl

/-- `originPushforwardAlgHom` intertwines `deformedHallInner` with `hallInner` on the right. -/
theorem deformedHallInner_eq_hallInner_right (q₁ q₂ : R) (f g : SymmetricFunction R) :
    deformedHallInner q₁ q₂ f g = hallInner R f (originPushforwardAlgHom q₁ q₂ g) :=
  hallInner_originPushforwardAlgHom_comm q₁ q₂ f g

/-- Symmetry of the $(q_1, q_2)$-deformed Hall inner product. -/
theorem deformedHallInner_comm (q₁ q₂ : R) (f g : SymmetricFunction R) :
    deformedHallInner q₁ q₂ f g = deformedHallInner q₁ q₂ g f := by
  rw [deformedHallInner_apply, hallInner_comm, ← deformedHallInner_eq_hallInner_right]

/-- `deformedHallInner q₁ q₂` is a symmetric bilinear form on $\Lambda_R$. -/
theorem isSymm_deformedHallInner (q₁ q₂ : R) :
    (deformedHallInner q₁ q₂).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr (deformedHallInner_comm q₁ q₂)

/-- Orthogonality of power-sum products under `deformedHallInner q₁ q₂`:
$\langle p_\lambda, p_\mu \rangle_{q_1, q_2} = \delta_{\lambda, \mu} z_\lambda
\prod_{i \in \lambda} (1 - q_1^i)(1 - q_2^i)$. -/
theorem deformedHallInner_of_stablePsumPart (q₁ q₂ : R) {n : ℕ} (lam mu : n.Partition) :
    deformedHallInner q₁ q₂ (DirectSum.of _ n (stablePsumPartBases R lam))
        (DirectSum.of _ n (stablePsumPartBases R mu)) =
      if lam = mu then
        (zPart lam : R) * (lam.parts.map fun i ↦ (1 - q₁ ^ i) * (1 - q₂ ^ i)).prod
      else 0 := by
  rw [deformedHallInner_apply, originPushforwardAlgHom_of_stablePsumPart, map_smul,
    LinearMap.smul_apply, hallInner_of_same, stableHallInner_stablePsumPart, smul_eq_mul]
  split_ifs
  · exact mul_comm _ _
  · exact mul_zero _

/-- **$(q_1, q_2)$-deformed Hall adjointness**: `deformedPsumAdjOp q₁ q₂ k` is adjoint to
`psumMulOp R k` with respect to `deformedHallInner q₁ q₂`. -/
theorem deformedHallInner_psumMulOp (q₁ q₂ : R) (k : ℕ+) (f g : SymmetricFunction R) :
    deformedHallInner q₁ q₂ (psumMulOp R k f) g =
      deformedHallInner q₁ q₂ f (deformedPsumAdjOp q₁ q₂ k g) := by
  rw [deformedHallInner_apply, psumMulOp_apply, map_mul, originPushforwardAlgHom_of_stablePsum,
    smul_mul_assoc, map_smul, LinearMap.smul_apply, ← psumMulOp_apply, hallInner_psumMulOp,
    ← map_smul, ← deformedPsumAdjOp_apply, ← deformedHallInner_apply]

end

end HeisenbergOperators

/-! ### Plethystic shift substitution and exponential vertex identity -/

section PlethysticExponential

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The **additive plethystic shift homomorphism** $\Lambda_R \to \Lambda_R[z]$ sending
$p_k \mapsto p_k + c_k z^k$. -/
noncomputable def plethysticShiftAlgHom (c : ℕ+ → R) :
    SymmetricFunction R →ₐ[R] Polynomial (SymmetricFunction R) :=
  (MvPolynomial.aeval fun k : ℕ+ ↦
    Polynomial.C (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) +
      Polynomial.C (algebraMap R (SymmetricFunction R) (c k)) * Polynomial.X ^ (k : ℕ)).comp
    (psumAlgEquiv R).symm.toAlgHom

/-- Definitional expansion of `TauCeti.SymmetricFunction.plethysticShiftAlgHom`. -/
theorem plethysticShiftAlgHom_def (c : ℕ+ → R) :
    plethysticShiftAlgHom R c =
      (MvPolynomial.aeval fun k : ℕ+ ↦
        Polynomial.C (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) +
          Polynomial.C (algebraMap R (SymmetricFunction R) (c k)) * Polynomial.X ^ (k : ℕ)).comp
        (psumAlgEquiv R).symm.toAlgHom := rfl

@[simp, grind =] theorem plethysticShiftAlgHom_of_stablePsum (c : ℕ+ → R) (k : ℕ+) :
    plethysticShiftAlgHom R c (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) =
      Polynomial.C (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) +
        Polynomial.C (algebraMap R (SymmetricFunction R) (c k)) * Polynomial.X ^ (k : ℕ) := by
  simp [plethysticShiftAlgHom_def]

/-- The $\mathbb{N}$-indexed sequence of scaled adjoint derivations $D_k = c_k p_k^\dagger$ for
$k \ge 1$ and $D_0 = 0$. -/
noncomputable def psumShiftDerivSeq (c : ℕ+ → R) (k : ℕ) : Module.End R (SymmetricFunction R) :=
  if hk : k ≠ 0 then
    c (⟨k, Nat.pos_of_ne_zero hk⟩ : ℕ+) • psumAdjOp R (⟨k, Nat.pos_of_ne_zero hk⟩ : ℕ+)
  else 0

/-- Definitional expansion of `TauCeti.SymmetricFunction.psumShiftDerivSeq`. -/
theorem psumShiftDerivSeq_def (c : ℕ+ → R) (k : ℕ) :
    psumShiftDerivSeq R c k =
      if hk : k ≠ 0 then
        c (⟨k, Nat.pos_of_ne_zero hk⟩ : ℕ+) • psumAdjOp R (⟨k, Nat.pos_of_ne_zero hk⟩ : ℕ+)
      else 0 := rfl

@[simp, grind =] theorem psumShiftDerivSeq_zero (c : ℕ+ → R) :
    psumShiftDerivSeq R c 0 = 0 := by simp [psumShiftDerivSeq_def]

@[simp, grind =] theorem psumShiftDerivSeq_pnat (c : ℕ+ → R) (k : ℕ+) :
    psumShiftDerivSeq R c (k : ℕ) = c k • psumAdjOp R k := by
  rw [psumShiftDerivSeq_def, dite_eq_left k.ne_zero]; rfl

private theorem psumShiftDerivSeq_mul (c : ℕ+ → R) (m : ℕ) (f g : SymmetricFunction R) :
    psumShiftDerivSeq R c m (f * g) =
      psumShiftDerivSeq R c m f * g + f * psumShiftDerivSeq R c m g := by
  by_cases hm : m = 0
  · subst hm; simp
  · let km : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm⟩
    rw [show m = (km : ℕ) from rfl, psumShiftDerivSeq_pnat, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, psumAdjOp_mul, smul_add, smul_mul_assoc,
      mul_smul_comm]

/-- Fuel-bounded recursion for the divided-power exponential endomorphism. -/
noncomputable def plethysticExpCoeffAux (c : ℕ+ → R) :
    ℕ → ℕ → Module.End R (SymmetricFunction R)
  | _, 0 => 1
  | 0, _ + 1 => 0
  | fuel + 1, d + 1 =>
    algebraMap ℚ R ((d + 1 : ℕ) : ℚ)⁻¹ •
      ∑ m ∈ Finset.Icc 1 (d + 1),
        psumShiftDerivSeq R c m * plethysticExpCoeffAux c fuel (d + 1 - m)

private theorem plethysticExpCoeffAux_eq_of_le (c : ℕ+ → R) :
    ∀ d f₁ f₂, d ≤ f₁ → d ≤ f₂ →
      plethysticExpCoeffAux R c f₁ d = plethysticExpCoeffAux R c f₂ d
  | 0, f₁, f₂, _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | d + 1, 0, _, h₁, _ => absurd h₁ (Nat.not_succ_le_zero d)
  | d + 1, _ + 1, 0, _, h₂ => absurd h₂ (Nat.not_succ_le_zero d)
  | d + 1, f₁ + 1, f₂ + 1, h₁, h₂ =>
    congrArg (algebraMap ℚ R ((d + 1 : ℕ) : ℚ)⁻¹ • ·)
      (Finset.sum_congr rfl fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        exact congrArg (psumShiftDerivSeq R c m * ·)
          (plethysticExpCoeffAux_eq_of_le c (d + 1 - m) f₁ f₂ (by omega) (by omega)))

/-- The degree-$d$ divided-power exponential endomorphism $E_d(c) \in \mathrm{End}_R(\Lambda_R)$ of
$\exp\bigl(\sum_{k \ge 1} c_k p_k^\dagger z^k / k\bigr)$. -/
noncomputable def plethysticExpCoeff (c : ℕ+ → R) (d : ℕ) :
    Module.End R (SymmetricFunction R) :=
  plethysticExpCoeffAux R c d d

/-- Definitional expansion of `TauCeti.SymmetricFunction.plethysticExpCoeff`. -/
theorem plethysticExpCoeff_def (c : ℕ+ → R) (d : ℕ) :
    plethysticExpCoeff R c d = plethysticExpCoeffAux R c d d := rfl

@[simp, grind =] theorem plethysticExpCoeff_zero (c : ℕ+ → R) :
    plethysticExpCoeff R c 0 = 1 := rfl

/-- Recursive formula for `plethysticExpCoeff` at degree $d + 1$. -/
theorem plethysticExpCoeff_succ (c : ℕ+ → R) (d : ℕ) :
    plethysticExpCoeff R c (d + 1) =
      algebraMap ℚ R ((d + 1 : ℕ) : ℚ)⁻¹ •
        ∑ m ∈ Finset.Icc 1 (d + 1),
          psumShiftDerivSeq R c m * plethysticExpCoeff R c (d + 1 - m) := by
  change plethysticExpCoeffAux R c (d + 1) (d + 1) = _
  rw [plethysticExpCoeffAux]
  exact congrArg (algebraMap ℚ R ((d + 1 : ℕ) : ℚ)⁻¹ • ·)
    (Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      exact congrArg (psumShiftDerivSeq R c m * ·)
        (plethysticExpCoeffAux_eq_of_le R c (d + 1 - m) d (d + 1 - m) (by omega) le_rfl))

/-- Agreement of `plethysticExpCoeff` with `FockSpaceHeisenberg.fockExp` for any compatible
$\mathbb{Q}$-algebra structure on $\mathrm{End}_R(\Lambda_R)$. -/
theorem plethysticExpCoeff_eq_fockExp [Algebra ℚ (Module.End R (SymmetricFunction R))]
    (hcomp : ∀ q : ℚ,
      algebraMap ℚ (Module.End R (SymmetricFunction R)) q = algebraMap ℚ R q • 1)
    (c : ℕ+ → R) (d : ℕ) :
    plethysticExpCoeff R c d = FockSpaceHeisenberg.fockExp (psumShiftDerivSeq R c) d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases d with _ | d
    · rw [plethysticExpCoeff_zero, FockSpaceHeisenberg.fockExp_zero]
    · rw [plethysticExpCoeff_succ, FockSpaceHeisenberg.fockExp_succ]
      rw [Algebra.smul_def (R := ℚ), hcomp, smul_mul_assoc, one_mul]
      exact congrArg (algebraMap ℚ R ((d + 1 : ℕ) : ℚ)⁻¹ • ·)
        (Finset.sum_congr rfl fun m hm ↦ by
          rw [Finset.mem_Icc] at hm
          exact congrArg (psumShiftDerivSeq R c m * ·) (ih (d + 1 - m) (by omega)))

private theorem coeff_plethysticShiftAlgHom_zero (c : ℕ+ → R) (f : SymmetricFunction R) :
    (plethysticShiftAlgHom R c f).coeff 0 = f := by
  obtain ⟨p, rfl⟩ := (psumAlgEquiv R).surjective f
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgHom.commutes]
    exact Polynomial.coeff_C_zero
  | add _ _ hp hq => rw [map_add, map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p k ih =>
    rw [map_mul, map_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
      ← Polynomial.coeff_zero_eq_eval_zero, ih, psumAlgEquiv_X, plethysticShiftAlgHom_of_stablePsum,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, zero_pow k.ne_zero, mul_zero, add_zero]

private theorem coeff_plethysticShiftAlgHom_ode (c : ℕ+ → R) (f : SymmetricFunction R) (k : ℕ) :
    (k : R) • (plethysticShiftAlgHom R c f).coeff k =
      ∑ m ∈ Finset.Icc 1 k,
        psumShiftDerivSeq R c m ((plethysticShiftAlgHom R c f).coeff (k - m)) := by
  obtain ⟨p, rfl⟩ := (psumAlgEquiv R).surjective f
  induction p using MvPolynomial.induction_on generalizing k with
  | C a =>
    have h1 : psumAlgEquiv R (MvPolynomial.C a) = algebraMap R (SymmetricFunction R) a := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    have hC : algebraMap R (Polynomial (SymmetricFunction R)) a =
        Polynomial.C (algebraMap R (SymmetricFunction R) a) := rfl
    rw [h1, AlgHom.commutes, hC]
    rcases k with _ | k
    · simp
    · rw [Polynomial.coeff_C_succ, smul_zero]; symm
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      by_cases hmk : m = k + 1
      · subst hmk
        let kp : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
        rw [Nat.sub_self, Polynomial.coeff_C_zero, Algebra.algebraMap_eq_smul_one,
          show k + 1 = (kp : ℕ) from rfl, psumShiftDerivSeq_pnat, LinearMap.smul_apply, map_smul,
          psumAdjOp_one, smul_zero, smul_zero]
      · rw [show k + 1 - m = (k - m) + 1 by omega, Polynomial.coeff_C_succ, map_zero]
  | add _ _ hp hq =>
    simp only [map_add, Polynomial.coeff_add, smul_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p l ih =>
    set g := psumAlgEquiv R p
    set x : SymmetricFunction R := DirectSum.of _ (l : ℕ) (stablePsum R l.ne_zero)
    have hcoeff : ∀ r : ℕ, (plethysticShiftAlgHom R c (g * x)).coeff r =
        (plethysticShiftAlgHom R c g).coeff r * x +
          if (l : ℕ) ≤ r then c l • (plethysticShiftAlgHom R c g).coeff (r - (l : ℕ)) else 0 :=
      fun r ↦ by
        rw [map_mul, plethysticShiftAlgHom_of_stablePsum, mul_add, Polynomial.coeff_add,
          Polynomial.coeff_mul_C, ← mul_assoc, Polynomial.coeff_mul_X_pow',
          Polynomial.coeff_mul_C, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    have hterm : ∀ m ∈ Finset.Icc 1 k,
        psumShiftDerivSeq R c m ((plethysticShiftAlgHom R c (g * x)).coeff (k - m)) =
          psumShiftDerivSeq R c m ((plethysticShiftAlgHom R c g).coeff (k - m)) * x +
          ((if m = (l : ℕ) then (((l : ℕ) : R) * c l) •
            (plethysticShiftAlgHom R c g).coeff (k - (l : ℕ)) else 0) +
          (if (l : ℕ) ≤ k - m then
            c l • psumShiftDerivSeq R c m ((plethysticShiftAlgHom R c g).coeff (k - m - (l : ℕ)))
          else 0)) := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      rw [hcoeff (k - m), map_add, psumShiftDerivSeq_mul, add_assoc]
      congr 1; congr 1
      · let km : ℕ+ := ⟨m, hm.1⟩
        rw [show m = (km : ℕ) from rfl, psumShiftDerivSeq_pnat, LinearMap.smul_apply,
          psumAdjOp_of_stablePsum]
        by_cases hkl : km = l
        · subst hkl
          rw [ite_eq_left rfl, ite_eq_left rfl, smul_smul, mul_smul_comm, mul_one, mul_comm]
        · rw [ite_eq_right hkl, ite_eq_right fun h ↦ hkl (PNat.coe_injective h), smul_zero,
            mul_zero]
      · split_ifs
        · rw [map_smul]
        · rw [map_zero]
    rw [map_mul, psumAlgEquiv_X, hcoeff k, smul_add, Finset.sum_congr rfl hterm,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← ih k, smul_mul_assoc]
    congr 1
    by_cases hlk : (l : ℕ) ≤ k
    · have h1 : (∑ m ∈ Finset.Icc 1 k,
          if m = (l : ℕ) then (((l : ℕ) : R) * c l) •
            (plethysticShiftAlgHom R c g).coeff (k - (l : ℕ)) else 0) =
          (((l : ℕ) : R) * c l) • (plethysticShiftAlgHom R c g).coeff (k - (l : ℕ)) := by
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr ⟨l.pos, hlk⟩)]
      have h2 : (∑ m ∈ Finset.Icc 1 k, if (l : ℕ) ≤ k - m then
          c l • psumShiftDerivSeq R c m ((plethysticShiftAlgHom R c g).coeff (k - m - (l : ℕ)))
          else 0) = c l • (((k - (l : ℕ) : ℕ) : R) •
            (plethysticShiftAlgHom R c g).coeff (k - (l : ℕ))) := by
        rw [ih (k - (l : ℕ)), Finset.smul_sum,
          ← Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le k (l : ℕ)))]
        · exact Finset.sum_congr rfl fun m hm ↦ by
            rw [Finset.mem_Icc] at hm
            rw [ite_eq_left (by omega : (l : ℕ) ≤ k - m), Nat.sub_right_comm]
        · intro m hm hnot; rw [Finset.mem_Icc] at hm hnot; exact ite_eq_right (by omega)
      rw [ite_eq_left hlk, h1, h2, smul_smul, smul_smul, ← add_smul]
      congr 1
      have hkl : ((l : ℕ) : R) + ((k - (l : ℕ) : ℕ) : R) = (k : R) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hlk]
      calc (k : R) * c l = (((l : ℕ) : R) + ((k - (l : ℕ) : ℕ) : R)) * c l := by rw [hkl]
        _ = ((l : ℕ) : R) * c l + c l * ((k - (l : ℕ) : ℕ) : R) := by ring
    · rw [ite_eq_right hlk, smul_zero, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro m hm; rw [Finset.mem_Icc] at hm; exact ite_eq_right (by omega)
      · intro m hm; rw [Finset.mem_Icc] at hm; exact ite_eq_right (by omega)

/-- The $d$-th polynomial coefficient of `plethysticShiftAlgHom R c f` equals
`plethysticExpCoeff R c d f`. -/
@[simp, grind =] theorem coeff_plethysticShiftAlgHom (c : ℕ+ → R) (f : SymmetricFunction R)
    (d : ℕ) :
    (plethysticShiftAlgHom R c f).coeff d = plethysticExpCoeff R c d f := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases d with _ | d
    · rw [plethysticExpCoeff_zero, one_apply_eq_self, coeff_plethysticShiftAlgHom_zero]
    · rw [plethysticExpCoeff_succ]
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp]
      have hsum : (∑ m ∈ Finset.Icc 1 (d + 1),
          psumShiftDerivSeq R c m (plethysticExpCoeff R c (d + 1 - m) f)) =
          ((d + 1 : ℕ) : R) • (plethysticShiftAlgHom R c f).coeff (d + 1) := by
        rw [coeff_plethysticShiftAlgHom_ode]
        exact Finset.sum_congr rfl fun m hm ↦ by
          rw [Finset.mem_Icc] at hm; rw [ih (d + 1 - m) (by omega)]
      rw [hsum, smul_smul, ← map_natCast (algebraMap ℚ R) (d + 1), ← map_mul,
        inv_mul_cancel₀ (by positivity : ((d + 1 : ℕ) : ℚ) ≠ 0), map_one, one_smul]

/-- **Leibniz convolution property** of the divided-power exponential operators:
$E_d(c)(f g) = \sum_{u = 0}^d E_u(c)(f) E_{d - u}(c)(g)$. -/
theorem plethysticExpCoeff_mul (c : ℕ+ → R) (d : ℕ) (f g : SymmetricFunction R) :
    plethysticExpCoeff R c d (f * g) =
      ∑ u ∈ Finset.range (d + 1),
        plethysticExpCoeff R c u f * plethysticExpCoeff R c (d - u) g := by
  rw [← coeff_plethysticShiftAlgHom, map_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun u v ↦ (plethysticShiftAlgHom R c f).coeff u * (plethysticShiftAlgHom R c g).coeff v)]
  simp only [coeff_plethysticShiftAlgHom]

private theorem natDegree_plethysticShiftAlgHom_le (c : ℕ+ → R) (p : MvPolynomial ℕ+ R) :
    (plethysticShiftAlgHom R c (psumAlgEquiv R p)).natDegree ≤ p.weightedTotalDegree PNat.val := by
  classical
  have hmon : ∀ (s : ℕ+ →₀ ℕ) (a : R),
      (plethysticShiftAlgHom R c (psumAlgEquiv R (MvPolynomial.monomial s a))).natDegree ≤
        Finsupp.weight PNat.val s := fun s a ↦ by
    induction s using Finsupp.induction with
    | zero =>
      rw [MvPolynomial.monomial_zero', ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
        AlgHom.commutes]
      exact (Polynomial.natDegree_C _).le
    | single_add k m s _ _ ih =>
      have hdegX : (plethysticShiftAlgHom R c
          (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero))).natDegree ≤ (k : ℕ) := by
        rw [plethysticShiftAlgHom_of_stablePsum]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [Polynomial.natDegree_C]; exact Nat.zero_le _
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
      have hwt : Finsupp.weight PNat.val (Finsupp.single k m + s) =
          m * (k : ℕ) + Finsupp.weight PNat.val s := by
        rw [map_add, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul]
      rw [show MvPolynomial.monomial (Finsupp.single k m + s) a =
          MvPolynomial.X k ^ m * MvPolynomial.monomial s a by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul],
        map_mul, map_pow, psumAlgEquiv_X, map_mul, map_pow, hwt]
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left m hdegX)) ih)
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum, map_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦
    (hmon s (p.coeff s)).trans (MvPolynomial.le_weightedTotalDegree PNat.val hs)

/-- The truncated divided-power exponential polynomial
$\sum_{d = 0}^N E_d(c)(f)\, z^d \in \Lambda_R[z]$. -/
noncomputable def plethysticExpPoly (c : ℕ+ → R) (N : ℕ) (f : SymmetricFunction R) :
    Polynomial (SymmetricFunction R) :=
  ∑ d ∈ Finset.range (N + 1), Polynomial.C (plethysticExpCoeff R c d f) * Polynomial.X ^ d

/-- Definitional expansion of `TauCeti.SymmetricFunction.plethysticExpPoly`. -/
theorem plethysticExpPoly_def (c : ℕ+ → R) (N : ℕ) (f : SymmetricFunction R) :
    plethysticExpPoly R c N f =
      ∑ d ∈ Finset.range (N + 1), Polynomial.C (plethysticExpCoeff R c d f) * Polynomial.X ^ d :=
  rfl

@[simp, grind =] theorem coeff_plethysticExpPoly (c : ℕ+ → R) (N : ℕ) (f : SymmetricFunction R)
    (d : ℕ) :
    (plethysticExpPoly R c N f).coeff d =
      if d ≤ N then plethysticExpCoeff R c d f else 0 := by
  rw [plethysticExpPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

/-- **Plethystic Exponential Identity** (weighted-degree form): whenever `(psumAlgEquiv R).symm f`
has weighted total degree $\le N$, the additive plethystic shift equals `plethysticExpPoly R c N f`.
-/
theorem plethysticShiftAlgHom_eq_plethysticExpPoly_of_weightedTotalDegree (c : ℕ+ → R) {N : ℕ}
    {f : SymmetricFunction R} (hf : ((psumAlgEquiv R).symm f).weightedTotalDegree PNat.val ≤ N) :
    plethysticShiftAlgHom R c f = plethysticExpPoly R c N f :=
  AddMonoidAlgebra.ext <| DFunLike.ext _ _ fun d ↦ by
    rw [coeff_plethysticExpPoly]
    split_ifs with hd
    · exact coeff_plethysticShiftAlgHom R c f d
    · have hdeg := (natDegree_plethysticShiftAlgHom_le R c ((psumAlgEquiv R).symm f)).trans hf
      rw [AlgEquiv.apply_symm_apply] at hdeg
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (Nat.lt_of_not_ge hd))

/-- **Plethystic Exponential Identity**: for every $f \in \Lambda_R$ vanishing above degree $N$,
the additive plethystic shift $f[X] \mapsto f[p_k + c_k z^k]$ coincides with the divided-power
exponential polynomial $\sum_{d = 0}^N E_d(c)(f)\, z^d$. -/
theorem plethysticShiftAlgHom_eq_plethysticExpPoly (c : ℕ+ → R) {N : ℕ}
    {f : SymmetricFunction R} (hf : ∀ n, N < n → f n = 0) :
    plethysticShiftAlgHom R c f = plethysticExpPoly R c N f :=
  plethysticShiftAlgHom_eq_plethysticExpPoly_of_weightedTotalDegree R c
    ((weightedTotalDegree_psumAlgEquiv_symm_le_iff R f N).mpr hf)

section

variable {R}

/-- Positive $(q_1, q_2)$-deformed plethystic exponential identity:
$f[X + (1 - q_1)(1 - q_2) z] = \exp\bigl(\sum_{k \ge 1} p_{k,q_1,q_2}^\dagger z^k / k\bigr) f[X]$.
-/
theorem plethysticShiftAlgHom_deformed_add (q₁ q₂ : R) {N : ℕ} {f : SymmetricFunction R}
    (hf : ∀ n, N < n → f n = 0) :
    plethysticShiftAlgHom R (fun k ↦ (1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) f =
      plethysticExpPoly R (fun k ↦ (1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ))) N f :=
  plethysticShiftAlgHom_eq_plethysticExpPoly R _ hf

/-- Negative $(q_1, q_2)$-deformed plethystic exponential identity:
$f[X - (1 - q_1)(1 - q_2) z] = \exp\bigl(-\sum_{k \ge 1} p_{k,q_1,q_2}^\dagger z^k / k\bigr) f[X]$.
-/
theorem plethysticShiftAlgHom_deformed_sub (q₁ q₂ : R) {N : ℕ} {f : SymmetricFunction R}
    (hf : ∀ n, N < n → f n = 0) :
    plethysticShiftAlgHom R (fun k ↦ -((1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ)))) f =
      plethysticExpPoly R (fun k ↦ -((1 - q₁ ^ (k : ℕ)) * (1 - q₂ ^ (k : ℕ)))) N f :=
  plethysticShiftAlgHom_eq_plethysticExpPoly R _ hf

end

end PlethysticExponential

/-! ### Rational kernel $\zeta(x)$ and $d$-dimensional cyclic-shift exterior-power trace -/

section ZetaKernelAndCyclicTrace

/-- The $(q_1, q_2)$-deformed rational vertex kernel
$\zeta(x) = \frac{(1 - x q_1)(1 - x q_2)}{(1 - x)(1 - x q_1 q_2)}$. -/
def zetaKernel {F : Type*} [Field F] (q₁ q₂ x : F) : F :=
  (1 - x * q₁) * (1 - x * q₂) / ((1 - x) * (1 - x * q₁ * q₂))

/-- Definitional expansion of `TauCeti.SymmetricFunction.zetaKernel`. -/
theorem zetaKernel_def {F : Type*} [Field F] (q₁ q₂ x : F) :
    zetaKernel q₁ q₂ x = (1 - x * q₁) * (1 - x * q₂) / ((1 - x) * (1 - x * q₁ * q₂)) := rfl

/-- The logarithmic expansion coefficient $(1 - q_1^k)(1 - q_2^k)$ of $\zeta(x)$. -/
def zetaLogCoeff {R : Type*} [Ring R] (q₁ q₂ : R) (k : ℕ) : R :=
  (1 - q₁ ^ k) * (1 - q₂ ^ k)

/-- Definitional expansion of `TauCeti.SymmetricFunction.zetaLogCoeff`. -/
theorem zetaLogCoeff_def {R : Type*} [Ring R] (q₁ q₂ : R) (k : ℕ) :
    zetaLogCoeff q₁ q₂ k = (1 - q₁ ^ k) * (1 - q₂ ^ k) := rfl

@[simp, grind =] theorem zetaLogCoeff_zero {R : Type*} [Ring R] (q₁ q₂ : R) :
    zetaLogCoeff q₁ q₂ 0 = 0 := by simp [zetaLogCoeff_def]

/-- Symmetry of `zetaLogCoeff` in $q_1$ and $q_2$. -/
theorem zetaLogCoeff_comm {R : Type*} [CommRing R] (q₁ q₂ : R) (k : ℕ) :
    zetaLogCoeff q₁ q₂ k = zetaLogCoeff q₂ q₁ k := by simp only [zetaLogCoeff_def, mul_comm]

/-- Symmetry of `zetaKernel` in $q_1$ and $q_2$. -/
theorem zetaKernel_comm {F : Type*} [Field F] (q₁ q₂ x : F) :
    zetaKernel q₁ q₂ x = zetaKernel q₂ q₁ x := by simp only [zetaKernel_def]; ring

@[simp, grind =] theorem zetaKernel_zero {F : Type*} [Field F] (q₁ q₂ : F) :
    zetaKernel q₁ q₂ 0 = 1 := by simp [zetaKernel_def]

/-- Partial-fraction identity
$\zeta(x) - 1 = \frac{(1 - q_1)(1 - q_2) x}{(1 - x)(1 - x q_1 q_2)}$. -/
theorem zetaKernel_sub_one {F : Type*} [Field F] {q₁ q₂ x : F}
    (hx : 1 - x ≠ 0) (hxq : 1 - x * q₁ * q₂ ≠ 0) :
    zetaKernel q₁ q₂ x - 1 = (1 - q₁) * (1 - q₂) * x / ((1 - x) * (1 - x * q₁ * q₂)) := by
  rw [zetaKernel_def]; field_simp [hx, hxq]; ring

/-- **Inversion symmetry of $\zeta$**: $\zeta((x q_1 q_2)^{-1}) = \zeta(x)$ for nonzero
$q_1, q_2, x$. -/
theorem zetaKernel_inv_mul {F : Type*} [Field F] {q₁ q₂ x : F}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (hx : x ≠ 0) :
    zetaKernel q₁ q₂ ((x * q₁ * q₂)⁻¹) = zetaKernel q₁ q₂ x := by
  rw [zetaKernel_def, zetaKernel_def]
  by_cases h1 : 1 - x = 0
  · obtain rfl : x = 1 := (sub_eq_zero.mp h1).symm
    have hden : 1 - (1 * q₁ * q₂)⁻¹ * q₁ * q₂ = 0 := by field_simp [hq₁, hq₂]; ring
    rw [h1, hden, zero_mul, mul_zero, div_zero, div_zero]
  · by_cases h2 : 1 - x * q₁ * q₂ = 0
    · rw [h2, inv_eq_one.mpr (sub_eq_zero.mp h2).symm, sub_self, zero_mul, mul_zero, div_zero,
        div_zero]
    · have h1' : 1 - (x * q₁ * q₂)⁻¹ * q₁ * q₂ ≠ 0 := fun h ↦ h1 (by
        have hq : (x * q₁ * q₂)⁻¹ * q₁ * q₂ = x⁻¹ := by field_simp [hx, hq₁, hq₂]
        rw [hq, sub_eq_zero] at h; simp [inv_eq_one.mp h.symm])
      have h2' : 1 - (x * q₁ * q₂)⁻¹ ≠ 0 := fun h ↦ h2 (by
        rw [sub_eq_zero] at h; simp [inv_eq_one.mp h.symm])
      rw [div_eq_div_iff (mul_ne_zero h2' h1') (mul_ne_zero h1 h2)]
      field_simp [hq₁, hq₂, hx]; ring

/-- Every shift-invariant subset $S \subseteq \mathbb{Z}/k\mathbb{Z}$ ($k \ne 0$) is either empty
or all of $\mathbb{Z}/k\mathbb{Z}$. -/
theorem eq_empty_or_univ_of_image_add_one {k : ℕ} [NeZero k] {S : Finset (ZMod k)}
    (hS : S = S.image (· + 1)) : S = ∅ ∨ S = Finset.univ := by
  by_cases hne : S.Nonempty
  · right; obtain ⟨x₀, hx₀⟩ := hne
    have hstep : ∀ n : ℕ, x₀ + (n : ZMod k) ∈ S := fun n ↦ by
      induction n with
      | zero => simpa using hx₀
      | succ n ih =>
        rw [hS, Nat.cast_add, Nat.cast_one, ← add_assoc]
        exact Finset.mem_image_of_mem (· + 1) ih
    refine Finset.eq_univ_iff_forall.mpr fun y ↦ ?_
    have h := hstep (y - x₀).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)

/-- The cyclic-shift permutation $x \mapsto x + 1$ restricted to a shift-invariant subset
$S \subseteq \mathbb{Z}/k\mathbb{Z}$. -/
noncomputable def cycleShiftPerm {k : ℕ} {S : Finset (ZMod k)}
    (hS : S = S.image (· + 1)) : Equiv.Perm {x : ZMod k // x ∈ S} where
  toFun x := ⟨x.1 + 1, (Finset.ext_iff.mp hS (x.1 + 1)).mpr (Finset.mem_image_of_mem (· + 1) x.2)⟩
  invFun x := ⟨x.1 - 1, by
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp ((Finset.ext_iff.mp hS x.1).mp x.2)
    rwa [← hyx, add_sub_cancel_right]⟩
  left_inv x := Subtype.ext (add_sub_cancel_right x.1 1)
  right_inv x := Subtype.ext (sub_add_cancel x.1 1)

@[simp, grind =] theorem coe_cycleShiftPerm_apply {k : ℕ} {S : Finset (ZMod k)}
    (hS : S = S.image (· + 1)) (x : {x : ZMod k // x ∈ S}) :
    (cycleShiftPerm hS x : ZMod k) = x.1 + 1 := rfl

@[simp, grind =] theorem coe_cycleShiftPerm_symm_apply {k : ℕ} {S : Finset (ZMod k)}
    (hS : S = S.image (· + 1)) (x : {x : ZMod k // x ∈ S}) :
    ((cycleShiftPerm hS).symm x : ZMod k) = x.1 - 1 := rfl

/-- The sign of the cyclic shift $x \mapsto x + 1$ on $\mathbb{Z}/k\mathbb{Z}$ ($k \ne 0$) equals
$(-1)^{k - 1}$. -/
theorem sign_addRight_one_zmod (k : ℕ) [NeZero k] :
    (Equiv.Perm.sign (Equiv.addRight (1 : ZMod k)) : ℤ) = (-1 : ℤ) ^ (k - 1) := by
  cases k with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    let e : Fin (m + 1) ≃ ZMod (m + 1) := (ZMod.finEquiv (m + 1)).toEquiv
    have hconj : Equiv.addRight (1 : ZMod (m + 1)) = e.permCongr (finRotate (m + 1)) := by
      ext x; obtain ⟨i, rfl⟩ := e.surjective x
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      change (ZMod.finEquiv (m + 1)) i + 1 = (ZMod.finEquiv (m + 1)) (finRotate (m + 1) i)
      rw [show finRotate (m + 1) i = i + 1 from Fin.ext (by rw [coe_finRotate, Fin.val_add_one]),
        map_add, map_one]
    rw [hconj, Equiv.Perm.sign_permCongr, sign_finRotate]; norm_cast

/-- The exterior-basis sign of the cyclic shift on $S \subseteq \mathbb{Z}/k\mathbb{Z}$:
the sign of $x \mapsto x + 1$ on $S$ when $S$ is shift-invariant, and $0$ otherwise. -/
noncomputable def cycleShiftSign {k : ℕ} (S : Finset (ZMod k)) : ℤ :=
  if h : S = S.image (· + 1) then (Equiv.Perm.sign (cycleShiftPerm h) : ℤ) else 0

/-- Definitional expansion of `TauCeti.SymmetricFunction.cycleShiftSign`. -/
theorem cycleShiftSign_def {k : ℕ} (S : Finset (ZMod k)) :
    cycleShiftSign S =
      if h : S = S.image (· + 1) then (Equiv.Perm.sign (cycleShiftPerm h) : ℤ) else 0 := rfl

@[simp, grind =] theorem cycleShiftSign_empty (k : ℕ) :
    cycleShiftSign (∅ : Finset (ZMod k)) = 1 := by
  have hemp : (∅ : Finset (ZMod k)) = (∅ : Finset (ZMod k)).image (· + 1) := by simp
  rw [cycleShiftSign_def, dite_eq_left hemp,
    show cycleShiftPerm hemp = 1 from Subsingleton.elim _ _, map_one, Units.val_one]

@[simp, grind =] theorem cycleShiftSign_univ (k : ℕ) [NeZero k] :
    cycleShiftSign (Finset.univ : Finset (ZMod k)) = (-1 : ℤ) ^ (k - 1) := by
  have huniv : (Finset.univ : Finset (ZMod k)) = Finset.univ.image (· + 1) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
    exact ⟨x - 1, sub_add_cancel x 1⟩
  let e : {x : ZMod k // x ∈ (Finset.univ : Finset (ZMod k))} ≃ ZMod k :=
    Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _
  rw [cycleShiftSign_def, dite_eq_left huniv, ← Equiv.Perm.sign_permCongr e (cycleShiftPerm huniv),
    show e.permCongr (cycleShiftPerm huniv) = Equiv.addRight (1 : ZMod k) from
      Equiv.ext fun x ↦ by simp [e, Equiv.permCongr_apply],
    sign_addRight_one_zmod]

/-- The alternating trace of the cyclic shift $+1$ on the $2^{dk}$-element exterior basis
`Fin d → Finset (ZMod k)` weighted by torus characters `q : Fin d → R`. -/
noncomputable def cycleShiftExteriorTrace {R : Type*} [CommRing R] {d k : ℕ} [NeZero k]
    (q : Fin d → R) : R :=
  ∑ S ∈ Finset.univ.filter (fun S : Fin d → Finset (ZMod k) ↦ ∀ a, S a = (S a).image (· + 1)),
    ∏ a : Fin d, (-1 : R) ^ (S a).card * (cycleShiftSign (S a) : R) * q a ^ (S a).card

/-- Definitional expansion of `TauCeti.SymmetricFunction.cycleShiftExteriorTrace`. -/
theorem cycleShiftExteriorTrace_def {R : Type*} [CommRing R] {d k : ℕ} [NeZero k]
    (q : Fin d → R) :
    cycleShiftExteriorTrace (k := k) q =
      ∑ S ∈ Finset.univ.filter
        (fun S : Fin d → Finset (ZMod k) ↦ ∀ a, S a = (S a).image (· + 1)),
        ∏ a : Fin d, (-1 : R) ^ (S a).card * (cycleShiftSign (S a) : R) * q a ^ (S a).card := rfl

/-- The filtered trace over shift-invariant tuples equals the full sum over all $2^{dk}$ exterior
basis elements. -/
theorem cycleShiftExteriorTrace_eq_sum_univ {R : Type*} [CommRing R] {d k : ℕ} [NeZero k]
    (q : Fin d → R) :
    cycleShiftExteriorTrace (k := k) q =
      ∑ S : Fin d → Finset (ZMod k),
        ∏ a : Fin d, (-1 : R) ^ (S a).card * (cycleShiftSign (S a) : R) * q a ^ (S a).card := by
  rw [cycleShiftExteriorTrace_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs with h
  · rfl
  · push Not at h; obtain ⟨a, ha⟩ := h; symm
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    rw [cycleShiftSign_def, dite_eq_right ha, Int.cast_zero, mul_zero, zero_mul]

/-- **$d$-dimensional cyclic-shift exterior-power trace theorem**: for any $d \in \mathbb{N}$,
$k \ne 0$, and weights $q : \mathrm{Fin}\, d \to R$, the alternating trace of the $k$-cycle $+1$
equals $\prod_{a = 0}^{d - 1} (1 - q_a^k)$. -/
theorem cycleShiftExteriorTrace_eq_prod {R : Type*} [CommRing R] {d k : ℕ} [NeZero k]
    (q : Fin d → R) :
    cycleShiftExteriorTrace (k := k) q = ∏ a : Fin d, (1 - q a ^ k) := by
  classical
  have hfilt : Finset.univ.filter
      (fun S : Fin d → Finset (ZMod k) ↦ ∀ a, S a = (S a).image (· + 1)) =
      Fintype.piFinset (fun _ : Fin d ↦ ({∅, Finset.univ} : Finset (Finset (ZMod k)))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.mem_insert, Finset.mem_singleton]
    refine forall_congr' fun a ↦ ⟨eq_empty_or_univ_of_image_add_one, ?_⟩
    rintro (h | h)
    · simp [h]
    · rw [h]; ext x; simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
      exact ⟨x - 1, sub_add_cancel x 1⟩
  rw [cycleShiftExteriorTrace_def, hfilt]; symm
  have hterm : ∀ a : Fin d, 1 - q a ^ k =
      ∑ T ∈ ({∅, Finset.univ} : Finset (Finset (ZMod k))),
        (-1 : R) ^ T.card * (cycleShiftSign T : R) * q a ^ T.card := fun a ↦ by
    have hne : (∅ : Finset (ZMod k)) ≠ Finset.univ := fun h ↦
      Finset.notMem_empty 0 (h ▸ Finset.mem_univ 0)
    have hkpos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    rw [Finset.sum_pair hne, Finset.card_empty, pow_zero, cycleShiftSign_empty, Int.cast_one,
      mul_one, pow_zero, mul_one, Finset.card_univ, ZMod.card k, cycleShiftSign_univ,
      Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add,
      show k + (k - 1) = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow,
      one_mul, neg_one_mul, ← sub_eq_add_neg]
  rw [Finset.prod_congr rfl fun a _ ↦ hterm a, Finset.prod_univ_sum]

/-- Surface ($d = 2$) cyclic-shift exterior trace: equals $(1 - q_1^k)(1 - q_2^k) = \zeta_k$. -/
theorem cycleShiftExteriorTrace_fin_two {R : Type*} [CommRing R] {k : ℕ} [NeZero k] (q₁ q₂ : R) :
    cycleShiftExteriorTrace (k := k) (![q₁, q₂] : Fin 2 → R) = (1 - q₁ ^ k) * (1 - q₂ ^ k) := by
  rw [cycleShiftExteriorTrace_eq_prod, Fin.prod_univ_two]; rfl

/-- Denominator-free conormal bundle factorization of the $d = 2$ cyclic-shift exterior trace. -/
theorem cycleShiftExteriorTrace_fin_two_conormal {R : Type*} [CommRing R] {k : ℕ} [NeZero k]
    (q₁ q₂ : R) :
    ((1 - q₁) * (1 - q₂)) *
        ((∑ i ∈ Finset.range k, q₁ ^ i) * (∑ j ∈ Finset.range k, q₂ ^ j)) =
      cycleShiftExteriorTrace (k := k) (![q₁, q₂] : Fin 2 → R) := by
  have hgeom : ∀ x : R, (1 - x) * ∑ i ∈ Finset.range k, x ^ i = 1 - x ^ k := fun x ↦ by
    simpa [mul_comm] using geom_sum_mul_neg x k
  rw [cycleShiftExteriorTrace_fin_two, ← hgeom q₁, ← hgeom q₂]; ring

/-- Field quotient form of the conormal cyclic-shift exterior trace:
$\mathrm{Tr}_{\bigwedge^\bullet(N^*_{S | S^k})}(\omega_k) = \frac{(1 - q_1^k)(1 - q_2^k)}
{(1 - q_1)(1 - q_2)}$. -/
theorem cycleShiftExteriorTrace_fin_two_div {F : Type*} [Field F] {k : ℕ} [NeZero k]
    {q₁ q₂ : F} (hq₁ : q₁ ≠ 1) (hq₂ : q₂ ≠ 1) :
    cycleShiftExteriorTrace (k := k) (![q₁, q₂] : Fin 2 → F) / ((1 - q₁) * (1 - q₂)) =
      (∑ i ∈ Finset.range k, q₁ ^ i) * (∑ j ∈ Finset.range k, q₂ ^ j) := by
  have h1 : (1 - q₁) * (1 - q₂) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hq₁.symm) (sub_ne_zero.mpr hq₂.symm)
  rw [← cycleShiftExteriorTrace_fin_two_conormal q₁ q₂, mul_div_cancel_left₀ _ h1]

end ZetaKernelAndCyclicTrace

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Over any nontrivial commutative $\mathbb{Q}$-algebra $R$, the Heisenberg commutator
$[p_k^\dagger, p_k]$ is nonzero for every $k \in \mathbb{N}_+$. -/
theorem lie_psumAdjOp_psumMulOp_ne_zero (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (k : ℕ+) : ⁅psumAdjOp R k, psumMulOp R k⁆ ≠ 0 := by
  rw [lie_psumAdjOp_psumMulOp, ite_eq_left rfl]
  intro h
  have h1 := congrArg (fun T : Module.End R (SymmetricFunction R) ↦ T 1) h
  rw [LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply] at h1
  have h0 : ((k : ℕ) : R) = 0 := by
    simpa [map_smul, map_one, map_zero] using
      congrArg (fun x ↦ MvPolynomial.constantCoeff ((psumAlgEquiv R).symm x)) h1
  have hk : ((k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  exact one_ne_zero (calc (1 : R)
    _ = algebraMap ℚ R (((k : ℕ) : ℚ)⁻¹ * (k : ℕ)) := by rw [inv_mul_cancel₀ hk, map_one]
    _ = algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ * ((k : ℕ) : R) := by rw [map_mul, map_natCast]
    _ = 0 := by rw [h0, mul_zero])

/-- Non-vacuity witness for `deformedHallInner`: over $\mathbb{Q}$ with $q_1 = 2, q_2 = 3$,
$\langle p_{(1)}, p_{(1)} \rangle_{2, 3} = 2 \ne 0$, while at $q_1 = 1$ the form degenerates on
$p_{(1)}$. -/
theorem deformedHallInner_witness :
    deformedHallInner (2 : ℚ) 3
        (DirectSum.of _ 1 (stablePsumPartBases ℚ (Nat.Partition.indiscrete 1)))
        (DirectSum.of _ 1 (stablePsumPartBases ℚ (Nat.Partition.indiscrete 1))) = 2 ∧
      deformedHallInner (1 : ℚ) 3
        (DirectSum.of _ 1 (stablePsumPartBases ℚ (Nat.Partition.indiscrete 1)))
        (DirectSum.of _ 1 (stablePsumPartBases ℚ (Nat.Partition.indiscrete 1))) = 0 := by
  rw [deformedHallInner_of_stablePsumPart, deformedHallInner_of_stablePsumPart,
    ite_eq_left rfl, ite_eq_left rfl]
  norm_num [Nat.Partition.indiscrete_parts]

/-- Non-vacuity witness for `zetaKernel` and its inversion symmetry at $(q_1, q_2, x) = (2, 3, 5)$
over $\mathbb{Q}$. -/
theorem zetaKernel_witness :
    zetaKernel (2 : ℚ) 3 5 ≠ 0 ∧ zetaKernel (2 : ℚ) 3 5 ≠ 1 ∧
      zetaKernel (2 : ℚ) 3 ((5 * 2 * 3 : ℚ)⁻¹) = zetaKernel (2 : ℚ) 3 5 :=
  ⟨by norm_num [zetaKernel_def], by norm_num [zetaKernel_def],
    zetaKernel_inv_mul (by norm_num) (by norm_num) (by norm_num)⟩

end Witnesses

end TauCeti.SymmetricFunction
