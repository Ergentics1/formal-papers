module

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import PaperLib.Analysis.CStarAlgebra.Inclusion.Basic
import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
public import PaperLib.Analysis.VonNeumannAlgebra.NormalTraceTomita
public import PaperLib.Analysis.VonNeumannAlgebra.PimsnerPopa
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap

/-!
# Faithfulness, Existence, and Watatani Uniqueness of C⋆-Conditional Expectations

This module develops faithfulness properties, finite-dimensional existence via the GNS orthogonal
projection, Watatani uniqueness, and the equivalence between faithfulness and existence of a finite
right Pimsner–Popa quasi-basis for $C^*$-conditional expectations
(`TauCeti.CStarConditionalExpectation`).

## Main definitions

* `PaperLib.CStarConditionalExpectation.congr`: transport of a $C^*$-conditional expectation along
  intertwining unital $*$-algebra equivalences.
* `PaperLib.Matrix.botScalarConditionalExpectation`,
  `PaperLib.Matrix.botDiagZeroConditionalExpectation`: normalized scalar and corner conditional
  expectations onto `⊥` inside $M_n(\mathbb{C})$ and $M_2(\mathbb{C})$.

## Main results

* `PaperLib.CStarConditionalExpectation.isFaithful_iff_lt`,
  `PaperLib.CStarConditionalExpectation.IsFaithful.pos_of_ne_zero`,
  `PaperLib.CStarConditionalExpectation.IsFaithful.eq_zero_of_map_star_mul_self`,
  `PaperLib.CStarConditionalExpectation.IsFaithful.map_star_mul_self_eq_zero_iff`,
  `PaperLib.CStarConditionalExpectation.IsTracePreserving.isFaithful`: faithfulness API for
  $C^*$-conditional expectations (`TauCeti.CStarConditionalExpectation.IsFaithful`).
* `PaperLib.CStarConditionalExpectation.congr_apply`,
  `PaperLib.CStarConditionalExpectation.isFaithful_iff_of_starAlgEquiv`,
  `PaperLib.CStarConditionalExpectation.isFaithful_congr_iff`: conjugation and equivalence
  invariance under unital $*$-algebra equivalences.
* `PaperLib.CStarAlgebra.exists_faithful_tracialState_of_finiteDimensional`,
  `PaperLib.CStarConditionalExpectation.exists_tracePreserving_of_finiteDimensional`,
  `PaperLib.CStarConditionalExpectation.exists_isFaithful_of_finiteDimensional`: faithful tracial
  states and existence of trace-preserving and faithful $C^*$-conditional expectations onto
  arbitrary unital $*$-subalgebras in finite dimension.
* `PaperLib.CStarConditionalExpectation.eq_of_isRightQuasiBasis_of_centralizer_le`: Watatani
  uniqueness for $C^*$-conditional expectations admitting a finite right quasi-basis when the
  relative commutant lies in the subalgebra.
* `PaperLib.CStarConditionalExpectation.isFaithful_of_isRightQuasiBasis`,
  `PaperLib.CStarConditionalExpectation.exists_isRightQuasiBasis_of_isFaithful`,
  `PaperLib.CStarConditionalExpectation.isFaithful_iff_exists_isRightQuasiBasis`: equivalence
  between faithfulness and finite right Pimsner–Popa quasi-bases.
* `PaperLib.Matrix.isTracePreserving_botScalarConditionalExpectation`,
  `PaperLib.Matrix.isFaithful_botScalarConditionalExpectation`,
  `PaperLib.Matrix.isRightQuasiBasis_botScalarConditionalExpectation`,
  `PaperLib.Matrix.not_isFaithful_botDiagZeroConditionalExpectation`,
  `PaperLib.Matrix.not_exists_isRightQuasiBasis_botDiagZeroConditionalExpectation`: positive and
  negative faithfulness and quasi-basis results on $M_2(\mathbb{C})$.

## References

* M. V. Pimsner and S. Popa, *Entropy and index for subfactors*, Ann. Sci. École Norm. Sup. **19**
  (1986), 57–106, DOI `10.24033/asens.1504`.
* J. Renault, *Cartan subalgebras in $C^*$-algebras*, Irish Math. Soc. Bull. **61** (2008),
  29–63, DOI `10.33232/bims.0061.29.63`.
* D. R. Pitts, *Structure for regular inclusions. I*, J. Operator Theory **78** (2017), 357–416,
  DOI `10.7900/jot.2016sep15.2128`.
* B. Blackadar, *Operator Algebras*, Springer, 2006, DOI `10.1007/3-540-28517-2`.
* N. P. Brown and N. Ozawa, *$C^*$-Algebras and Finite-Dimensional Approximations*,
  American Mathematical Society, 2008, DOI `10.1090/gsm/088`.
-/

public section

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder InnerProductSpace

namespace PaperLib

open scoped _root_.PaperLib.CStarAlgebra.Inclusion

/-! ### Faithfulness and StarAlgEquiv invariance -/

namespace CStarConditionalExpectation

section Faithful

variable {A B : Type*} [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [_root_.CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {ι : B →⋆ₐ[ℂ] A}

/-- A $C^*$-conditional expectation $E$ is faithful if and only if $0 < E(a^* a)$ for every
nonzero $a \in A$. -/
theorem isFaithful_iff_lt (E : TauCeti.CStarConditionalExpectation ι) :
    E.IsFaithful ↔ ∀ a : A, a ≠ 0 → 0 < E (star a * a) := by
  refine ⟨fun hE a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · exact lt_of_le_of_ne (map_nonneg E (star_mul_self_nonneg a)) (Ne.symm (mt (hE a) ha))
  · by_contra hne
    exact (h a hne).ne' ha

/-- Under a faithful $C^*$-conditional expectation $E$, $0 < E(a^* a)$ whenever $a \ne 0$. -/
theorem IsFaithful.pos_of_ne_zero {E : TauCeti.CStarConditionalExpectation ι} (hE : E.IsFaithful)
    {a : A} (ha : a ≠ 0) : 0 < E (star a * a) :=
  (isFaithful_iff_lt E).mp hE a ha

/-- Under a faithful $C^*$-conditional expectation $E$, $E(a^* a) = 0$ forces $a = 0$. -/
theorem IsFaithful.eq_zero_of_map_star_mul_self {E : TauCeti.CStarConditionalExpectation ι}
    (hE : E.IsFaithful) {a : A} (ha : E (star a * a) = 0) : a = 0 :=
  hE a ha

/-- Under a faithful $C^*$-conditional expectation $E$, $E(a^* a) = 0$ if and only if $a = 0$. -/
lemma IsFaithful.map_star_mul_self_eq_zero_iff {E : TauCeti.CStarConditionalExpectation ι}
    (hE : E.IsFaithful) (a : A) :
    E (star a * a) = 0 ↔ a = 0 :=
  ⟨fun ha ↦ IsFaithful.eq_zero_of_map_star_mul_self hE ha, fun ha ↦ by rw [ha, mul_zero, map_zero]⟩

/-- Any $\tau$-preserving $C^*$-conditional expectation with respect to a faithful positive linear
functional $\tau$ is faithful. -/
theorem IsTracePreserving.isFaithful {E : TauCeti.CStarConditionalExpectation ι} {τ : A →ₚ[ℂ] ℂ}
    (hE : E.IsTracePreserving τ) (hτ : τ.IsFaithful) : E.IsFaithful :=
  fun _ hx ↦ hE.eq_zero_of_map_star_mul_self hτ hx

end Faithful

section Congr

variable {A B A' B' : Type*}
  [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [_root_.CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [_root_.CStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
  [_root_.CStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']

/-- Transport a $C^*$-conditional expectation $E : A \to B$ along unital $*$-algebra equivalences
`eA : A ≃⋆ₐ[ℂ] A'` and `eB : B ≃⋆ₐ[ℂ] B'` intertwining the inclusions `ι` and `ι'`. -/
@[expose] noncomputable def congr {ι : B →⋆ₐ[ℂ] A} {ι' : B' →⋆ₐ[ℂ] A'}
    (E : TauCeti.CStarConditionalExpectation ι)
    (eA : A ≃⋆ₐ[ℂ] A') (eB : B ≃⋆ₐ[ℂ] B') (hι : ∀ b : B, eA (ι b) = ι' (eB b)) :
    TauCeti.CStarConditionalExpectation ι' :=
  let hinv (b' : B') : eA.symm (ι' b') = ι (eB.symm b') :=
    eA.symm_apply_eq.mpr (by rw [hι, eB.apply_symm_apply])
  let φ : A' →ₚ[ℂ] B' :=
    PositiveLinearMap.mk₀
      { toFun := fun a' ↦ eB (E (eA.symm a'))
        map_add' := fun x y ↦ by simp
        map_smul' := fun c x ↦ by simp }
      fun x hx ↦ by
        change (0 : B') ≤ eB (E (eA.symm x))
        rw [← map_zero eB, PaperLib.StarAlgEquiv.map_le_map_iff_of_cstar eB]
        refine map_nonneg E ?_
        rw [← map_zero eA.symm, PaperLib.StarAlgEquiv.map_le_map_iff_of_cstar eA.symm]
        exact hx
  { toPositiveLinearMap := φ
    map_one' := by
      change eB (E (eA.symm 1)) = 1
      simp
    map_mul_left' := fun b' a' ↦ by
      change eB (E (eA.symm (ι' b' * a'))) = b' * eB (E (eA.symm a'))
      rw [map_mul eA.symm, hinv b', E.map_mul_left, map_mul eB, eB.apply_symm_apply]
    map_mul_right' := fun a' b' ↦ by
      change eB (E (eA.symm (a' * ι' b'))) = eB (E (eA.symm a')) * b'
      rw [map_mul eA.symm, hinv b', E.map_mul_right, map_mul eB, eB.apply_symm_apply] }

/-- Evaluation of `PaperLib.CStarConditionalExpectation.congr`. -/
@[simp, grind =]
lemma congr_apply {ι : B →⋆ₐ[ℂ] A} {ι' : B' →⋆ₐ[ℂ] A'}
    (E : TauCeti.CStarConditionalExpectation ι)
    (eA : A ≃⋆ₐ[ℂ] A') (eB : B ≃⋆ₐ[ℂ] B') (hι : ∀ b : B, eA (ι b) = ι' (eB b)) (a' : A') :
    congr E eA eB hι a' = eB (E (eA.symm a')) := (rfl)

/-- Any two $C^*$-conditional expectations intertwined by unital $*$-algebra equivalences `eA` and
`eB` are simultaneously faithful. -/
theorem isFaithful_iff_of_starAlgEquiv {ι : B →⋆ₐ[ℂ] A} {ι' : B' →⋆ₐ[ℂ] A'}
    (E : TauCeti.CStarConditionalExpectation ι) (E' : TauCeti.CStarConditionalExpectation ι')
    (eA : A ≃⋆ₐ[ℂ] A') (eB : B ≃⋆ₐ[ℂ] B') (hE : ∀ a : A, eB (E a) = E' (eA a)) :
    E'.IsFaithful ↔ E.IsFaithful := by
  refine ⟨fun h' a ha ↦ eA.injective ?_, fun h a' ha' ↦ ?_⟩
  · have ha' : E' (star (eA a) * eA a) = 0 := by
      rw [← map_star eA, ← map_mul eA, ← hE (star a * a), ha, map_zero]
    exact (h' (eA a) ha').trans (map_zero eA).symm
  · have hEq : eB (E (star (eA.symm a') * eA.symm a')) = eB 0 := by
      rw [hE, map_mul eA, map_star eA, eA.apply_symm_apply, ha', map_zero]
    have ha : E (star (eA.symm a') * eA.symm a') = 0 := EquivLike.injective eB hEq
    simpa using congrArg eA (h (eA.symm a') ha)

/-- Faithfulness is invariant under conjugation by unital $*$-algebra equivalences. -/
theorem isFaithful_congr_iff {ι : B →⋆ₐ[ℂ] A} {ι' : B' →⋆ₐ[ℂ] A'}
    (E : TauCeti.CStarConditionalExpectation ι) (eA : A ≃⋆ₐ[ℂ] A') (eB : B ≃⋆ₐ[ℂ] B')
    (hι : ∀ b : B, eA (ι b) = ι' (eB b)) :
    (congr E eA eB hι).IsFaithful ↔ E.IsFaithful :=
  isFaithful_iff_of_starAlgEquiv E (congr E eA eB hι) eA eB fun a ↦ by simp

end Congr

end CStarConditionalExpectation

/-! ### Finite-dimensional faithful tracial states and GNS conditional expectations -/

namespace CStarAlgebra

/-- Every nontrivial finite-dimensional unital complex $C^*$-algebra admits a faithful tracial
state, constructed by averaging normalized matrix traces over its Wedderburn–Artin block
decomposition. -/
theorem exists_faithful_tracialState_of_finiteDimensional (A : Type*)
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [Nontrivial A] :
    ∃ τ : A →ₚ[ℂ] ℂ, τ.IsTracialState ∧ τ.IsFaithful := by
  obtain ⟨l, n, hn, ⟨π⟩⟩ := PaperLib.CStarAlgebra.exists_starAlgEquiv_pi_matrix_complex A
  have hne : ∀ i : Fin l, NeZero (n i) := fun i ↦ ⟨(hn i).ne'⟩
  have hl_pos : 0 < l := Nat.pos_of_ne_zero fun hl0 ↦ by
    have h01 : (0 : A) = 1 := π.injective (funext fun i ↦ Fin.elim0 (hl0 ▸ i))
    exact zero_ne_one h01
  have hl_ne : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl_pos.ne'
  let τ : A →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀
      { toFun := fun a ↦ (l : ℂ)⁻¹ * ∑ i : Fin l, _root_.Matrix.normalizedTrace (n i) (π a i)
        map_add' := fun a b ↦ by
          simp [map_add, Finset.sum_add_distrib, mul_add]
        map_smul' := fun c a ↦ by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul]
          rw [← Finset.mul_sum, mul_left_comm]
          rfl }
      fun a ha ↦ by
        obtain ⟨s, hs⟩ := _root_.CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
        have hcomp : ∀ i : Fin l, 0 ≤ _root_.Matrix.normalizedTrace (n i) (π a i) := fun i ↦ by
          apply (_root_.Matrix.normalizedTrace (n i)).map_nonneg
          rw [hs, map_mul π, map_star π, Pi.mul_apply, Pi.star_apply]
          exact star_mul_self_nonneg (π s i)
        have hsum : 0 ≤ ∑ i : Fin l, _root_.Matrix.normalizedTrace (n i) (π a i) :=
          Finset.sum_nonneg fun i _ ↦ hcomp i
        have hinv : (0 : ℂ) ≤ (l : ℂ)⁻¹ := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
          exact Complex.zero_le_real.mpr (by positivity)
        exact mul_nonneg hinv hsum
  refine ⟨τ, ⟨?_, ?_⟩, ?_⟩
  · have _ : ∀ i : Fin l, _root_.Matrix.normalizedTrace (n i) (π 1 i) = 1 := fun i ↦ by
      have _ : NeZero (n i) := hne i
      simp
    change (l : ℂ)⁻¹ * ∑ i : Fin l, _root_.Matrix.normalizedTrace (n i) (π 1 i) = 1
    simp [inv_mul_cancel₀ hl_ne]
  · intro x y
    change (l : ℂ)⁻¹ * ∑ i : Fin l, _root_.Matrix.normalizedTrace (n i) (π (x * y) i) =
      (l : ℂ)⁻¹ * ∑ i : Fin l, _root_.Matrix.normalizedTrace (n i) (π (y * x) i)
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne_i : NeZero (n i) := hne i
    simpa [map_mul π] using
      (_root_.Matrix.isTracialState_normalizedTrace (n i)).map_mul_comm (π x i) (π y i)
  · intro x hx
    change (l : ℂ)⁻¹ *
        ∑ i : Fin l, _root_.Matrix.normalizedTrace (n i) (π (star x * x) i) = 0 at hx
    have hsum : ∑ i : Fin l, _root_.Matrix.normalizedTrace (n i) (π (star x * x) i) = 0 :=
      (mul_eq_zero.mp hx).resolve_left (inv_ne_zero hl_ne)
    have hre : ∑ i : Fin l, (_root_.Matrix.normalizedTrace (n i) (π (star x * x) i)).re = 0 := by
      simpa using congrArg Complex.re hsum
    have hpos (i : Fin l) : 0 ≤ _root_.Matrix.normalizedTrace (n i) (π (star x * x) i) := by
      apply (_root_.Matrix.normalizedTrace (n i)).map_nonneg
      rw [map_mul π, map_star π, Pi.mul_apply, Pi.star_apply]
      exact star_mul_self_nonneg (π x i)
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin l)),
        0 ≤ (_root_.Matrix.normalizedTrace (n i) (π (star x * x) i)).re :=
      fun i _ ↦ (Complex.le_def.mp (hpos i)).1
    rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hre
    refine EquivLike.injective π (funext fun i ↦ ?_)
    have hi_zero : _root_.Matrix.normalizedTrace (n i) (star (π x i) * π x i) = 0 := by
      rw [← Pi.star_apply, ← Pi.mul_apply, ← map_star π, ← map_mul π]
      exact Complex.ext (hre i (Finset.mem_univ i)) (Complex.le_def.mp (hpos i)).2.symm
    have hne_i : NeZero (n i) := hne i
    simpa using _root_.Matrix.isFaithful_normalizedTrace (n i) (π x i) hi_zero

end CStarAlgebra

namespace CStarConditionalExpectation

private structure GNSVec (E : Type*) where
  val : E

private lemma gnsVec_val_injective (E : Type*) : Function.Injective (GNSVec.val : GNSVec E → E) :=
  fun x y h ↦ by cases x; cases y; exact congrArg GNSVec.mk h

private instance {E : Type*} [Zero E] : Zero (GNSVec E) := ⟨⟨0⟩⟩

private instance {E : Type*} [Add E] : Add (GNSVec E) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private instance {E : Type*} [Neg E] : Neg (GNSVec E) := ⟨fun x ↦ ⟨-x.val⟩⟩

private instance {E : Type*} [Sub E] : Sub (GNSVec E) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private instance {E : Type*} [SMul ℕ E] : SMul ℕ (GNSVec E) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

private instance {E : Type*} [SMul ℤ E] : SMul ℤ (GNSVec E) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

private instance {E : Type*} [SMul ℂ E] : SMul ℂ (GNSVec E) := ⟨fun c x ↦ ⟨c • x.val⟩⟩

private instance {E : Type*} [AddCommGroup E] : AddCommGroup (GNSVec E) :=
  (gnsVec_val_injective E).addCommGroup GNSVec.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance {E : Type*} [AddCommGroup E] [Module ℂ E] : Module ℂ (GNSVec E) :=
  (gnsVec_val_injective E).module ℂ
    { toFun := GNSVec.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

@[simp] private lemma gnsVec_val_zero {E : Type*} [AddCommGroup E] :
    (0 : GNSVec E).val = 0 := rfl

@[simp] private lemma gnsVec_val_add {E : Type*} [AddCommGroup E] (x y : GNSVec E) :
    (x + y).val = x.val + y.val := rfl

@[simp] private lemma gnsVec_val_neg {E : Type*} [AddCommGroup E] (x : GNSVec E) :
    (-x).val = -x.val := rfl

@[simp] private lemma gnsVec_val_sub {E : Type*} [AddCommGroup E] (x y : GNSVec E) :
    (x - y).val = x.val - y.val := rfl

@[simp] private lemma gnsVec_val_smul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (c : ℂ) (x : GNSVec E) : (c • x).val = c • x.val := rfl

private def gnsVecLinearEquiv (E : Type*) [AddCommGroup E] [Module ℂ E] :
    GNSVec E ≃ₗ[ℂ] E where
  toFun := GNSVec.val
  invFun := GNSVec.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma exists_gnsProjMap_of_finiteDimensional {A : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    (B : _root_.StarSubalgebra ℂ A) (τ : A →ₚ[ℂ] ℂ)
    (hτ_tr : τ.IsTracialState) (hτ_faith : τ.IsFaithful) :
    ∃ E : A →ₗ[ℂ] B, E 1 = 1 ∧ (∀ x : A, 0 ≤ x → 0 ≤ E x) ∧
      (∀ b : B, ∀ x : A, E (b * x) = b * E x) ∧
      (∀ x : A, ∀ b : B, E (x * b) = E x * b) ∧
      (∀ x : A, τ (E x : A) = τ x) := by
  let core : InnerProductSpace.Core ℂ (GNSVec A) :=
    { inner := fun x y ↦ τ (star x.val * y.val)
      conj_inner_symm := fun x y ↦ by
        rw [← RCLike.star_def, ← map_star τ, star_mul, star_star]
      add_left := fun x y z ↦ by simp [star_add, add_mul, map_add]
      smul_left := fun x y c ↦ by
        rw [gnsVec_val_smul, star_smul, smul_mul_assoc, map_smul, smul_eq_mul]
        rfl
      re_inner_nonneg := fun x ↦ by
        have hpos : 0 ≤ τ (star x.val * x.val) := τ.map_nonneg (star_mul_self_nonneg x.val)
        exact (Complex.le_def.mp hpos).1
      definite := fun x hx ↦ gnsVec_val_injective A (hτ_faith x.val hx) }
  let instNACG : NormedAddCommGroup (GNSVec A) := core.toNormedAddCommGroup
  let instIPS : InnerProductSpace ℂ (GNSVec A) := InnerProductSpace.ofCore core.toCore
  have hfin_GNS : FiniteDimensional ℂ (GNSVec A) :=
    (gnsVecLinearEquiv A).symm.finiteDimensional
  let V : Submodule ℂ (GNSVec A) :=
    B.toSubalgebra.toSubmodule.comap (gnsVecLinearEquiv A).toLinearMap
  have hfin_V : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le (le_top : V ≤ ⊤)
  have hcomp_V : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let P : GNSVec A →L[ℂ] GNSVec A := V.starProjection
  let E : A →ₗ[ℂ] B :=
    { toFun := fun x ↦ ⟨(P ⟨x⟩).val, V.starProjection_apply_mem ⟨x⟩⟩
      map_add' := fun x y ↦ Subtype.ext (congrArg GNSVec.val (P.map_add ⟨x⟩ ⟨y⟩))
      map_smul' := fun c x ↦ Subtype.ext (congrArg GNSVec.val (P.map_smul c ⟨x⟩)) }
  have hproj : ∀ (b : B) (x : A), τ (star (b : A) * (E x : A)) = τ (star (b : A) * x) := by
    intro b x
    have hperp : ⟪⟨x⟩ - P ⟨x⟩, (⟨(b : A)⟩ : GNSVec A)⟫_ℂ = 0 :=
      Submodule.starProjection_inner_eq_zero (K := V) ⟨x⟩ ⟨(b : A)⟩ b.2
    have hconj := congrArg (starRingEnd ℂ) hperp
    rw [map_zero, inner_conj_symm, inner_sub_right, sub_eq_zero] at hconj
    exact hconj.symm
  have htrace : ∀ x : A, τ (E x : A) = τ x := fun x ↦ by
    simpa only [OneMemClass.coe_one, star_one, one_mul] using hproj 1 x
  have hone : E 1 = 1 := by
    apply Subtype.ext
    have hmem : (⟨1⟩ : GNSVec A) ∈ V := B.one_mem
    exact congrArg GNSVec.val (V.starProjection_eq_self_iff.mpr hmem)
  have hleft : ∀ (b : B) (x : A), E (b * x) = b * E x := by
    intro b x
    set d : B := E (b * x) - b * E x
    have hzero : τ (star (d : A) * (d : A)) = 0 := by
      have h1 : τ (star (d : A) * (E (b * x) : A)) = τ (star (d : A) * ((b : A) * x)) :=
        hproj d (b * x)
      have h2 : τ (star (d : A) * ((b : A) * x)) = τ (star (d : A) * ((b : A) * (E x : A))) := by
        calc τ (star (d : A) * ((b : A) * x))
            = τ (star ((star b * d : B) : A) * x) := by
              simp only [StarMemClass.coe_star, MulMemClass.coe_mul, star_mul, star_star, mul_assoc]
          _ = τ (star ((star b * d : B) : A) * (E x : A)) := (hproj (star b * d) x).symm
          _ = τ (star (d : A) * ((b : A) * (E x : A))) := by
              simp only [StarMemClass.coe_star, MulMemClass.coe_mul, star_mul, star_star, mul_assoc]
      calc τ (star (d : A) * (d : A))
          = τ (star (d : A) * ((E (b * x) : A) - (b : A) * (E x : A))) := rfl
        _ = τ (star (d : A) * (E (b * x) : A)) - τ (star (d : A) * ((b : A) * (E x : A))) := by
            rw [mul_sub, map_sub]
        _ = 0 := by rw [h1, h2, sub_self]
    exact sub_eq_zero.mp (Subtype.ext (hτ_faith (d : A) hzero))
  have hstar : ∀ x : A, E (star x) = star (E x) := by
    intro x
    set d : B := E (star x) - star (E x)
    have hpair : τ (star (d : A) * (E (star x) : A)) = τ (star (d : A) * star (E x : A)) := by
      calc τ (star (d : A) * (E (star x) : A))
          = τ (star (d : A) * star x) := hproj d (star x)
        _ = τ (star (x * (d : A))) := by rw [star_mul]
        _ = star (τ (x * (d : A))) := map_star τ (x * (d : A))
        _ = star (τ ((d : A) * x)) := by rw [hτ_tr.map_mul_comm x (d : A)]
        _ = star (τ (star ((star d : B) : A) * x)) := by simp
        _ = star (τ (star ((star d : B) : A) * (E x : A))) := by rw [hproj (star d) x]
        _ = star (τ ((d : A) * (E x : A))) := by simp
        _ = τ (star ((d : A) * (E x : A))) := (map_star τ _).symm
        _ = τ (star (E x : A) * star (d : A)) := by rw [star_mul]
        _ = τ (star (d : A) * star (E x : A)) := hτ_tr.map_mul_comm _ _
    have hzero : τ (star (d : A) * (d : A)) = 0 := by
      calc τ (star (d : A) * (d : A))
          = τ (star (d : A) * ((E (star x) : A) - star (E x : A))) := rfl
        _ = τ (star (d : A) * (E (star x) : A)) - τ (star (d : A) * star (E x : A)) := by
            rw [mul_sub, map_sub]
        _ = 0 := by rw [hpair, sub_self]
    exact sub_eq_zero.mp (Subtype.ext (hτ_faith (d : A) hzero))
  have hright : ∀ (x : A) (b : B), E (x * b) = E x * b := by
    intro x b
    calc E (x * b) = E (star (star (b : A) * star x)) := by simp
      _ = star (E (star b * star x)) := hstar _
      _ = star (star b * E (star x)) := by rw [hleft (star b) (star x)]
      _ = star (E (star x)) * b := by rw [star_mul, star_star]
      _ = E x * b := by rw [hstar x, star_star]
  have hnonneg : ∀ x : A, 0 ≤ x → 0 ≤ E x := by
    intro x hx
    have hsa : IsSelfAdjoint (E x) := by
      change star (E x) = E x
      rw [← hstar x, hx.isSelfAdjoint.star_eq]
    set p : B := (E x)⁻
    set s : B := CFC.sqrt p
    have hp_nonneg : 0 ≤ p := CFC.negPart_nonneg (E x)
    have hs_sa : IsSelfAdjoint s := (CFC.sqrt_nonneg p).isSelfAdjoint
    have hss : s * s = p := CFC.sqrt_mul_sqrt_self p hp_nonneg
    have hs_posPart : s * (E x)⁺ = 0 := by
      have hsq : star (s * (E x)⁺) * (s * (E x)⁺) = 0 := by
        calc star (s * (E x)⁺) * (s * (E x)⁺)
            = (E x)⁺ * (s * s) * (E x)⁺ := by
              rw [star_mul, hs_sa.star_eq, (CFC.posPart_nonneg (E x)).isSelfAdjoint.star_eq]
              simp only [mul_assoc]
          _ = ((E x)⁺ * p) * (E x)⁺ := by rw [hss]
          _ = 0 := by rw [CFC.posPart_mul_negPart (E x), zero_mul]
      exact IsProperStar.eq_zero_of_star_mul_self_eq_zero hsq
    have hconj_eq : s * E x * s = -(star p * p) := by
      calc s * E x * s = s * ((E x)⁺ - p) * s := by rw [CFC.posPart_sub_negPart (E x)]
        _ = (s * (E x)⁺) * s - s * p * s := by rw [mul_sub, sub_mul]
        _ = -(s * (s * s) * s) := by rw [hs_posPart, zero_mul, zero_sub, hss]
        _ = -((s * s) * (s * s)) := by simp only [mul_assoc]
        _ = -(star p * p) := by rw [hss, hp_nonneg.isSelfAdjoint.star_eq]
    have htau_le : τ (star (p : A) * (p : A)) ≤ 0 := by
      have hs_coe : star (s : A) = (s : A) := by
        rw [← StarMemClass.coe_star, hs_sa.star_eq]
      have hsxs : 0 ≤ (s : A) * x * (s : A) := by
        simpa [hs_coe] using star_left_conjugate_nonneg hx (s : A)
      have htau_nonneg : 0 ≤ τ ((s : A) * x * (s : A)) := τ.map_nonneg hsxs
      have heq : τ (star (p : A) * (p : A)) = -τ ((s : A) * x * (s : A)) := by
        calc τ (star (p : A) * (p : A))
            = -τ ((-(star p * p) : B) : A) := by simp
          _ = -τ ((s * E x * s : B) : A) := by rw [hconj_eq]
          _ = -τ ((E ((s : A) * x * (s : A)) : B) : A) := by
              rw [hright (↑s * x) s, hleft s x, MulMemClass.coe_mul, MulMemClass.coe_mul]
          _ = -τ ((s : A) * x * (s : A)) := by rw [htrace]
      rw [heq]
      exact neg_nonpos.mpr htau_nonneg
    have hp_zero : (p : A) = 0 :=
      hτ_faith (p : A) (le_antisymm htau_le (τ.map_nonneg (star_mul_self_nonneg (p : A))))
    have hpB_zero : p = 0 := Subtype.ext hp_zero
    exact (CFC.negPart_eq_zero_iff (E x)).mp hpB_zero
  exact ⟨E, hone, hnonneg, hleft, hright, htrace⟩

/-- **Existence of trace-preserving $C^*$-conditional expectations in finite dimension**: for any
unital $*$-subalgebra `B` of a finite-dimensional $C^*$-algebra `A` and any faithful tracial state
`τ` on `A`, there exists a $C^*$-conditional expectation $E : A \to B$ preserving `τ` (and hence
faithful). -/
theorem exists_tracePreserving_of_finiteDimensional {A : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    (B : _root_.StarSubalgebra ℂ A) (τ : A →ₚ[ℂ] ℂ)
    (hτ_tr : τ.IsTracialState) (hτ_faith : τ.IsFaithful) :
    ∃ E : TauCeti.CStarConditionalExpectation B.subtype, E.IsTracePreserving τ := by
  obtain ⟨E₀, hone, hnonneg, hleft, hright, htrace⟩ :=
    exists_gnsProjMap_of_finiteDimensional B τ hτ_tr hτ_faith
  refine ⟨{ PositiveLinearMap.mk₀ E₀ hnonneg with
    map_one' := hone
    map_mul_left' := hleft
    map_mul_right' := hright }, htrace⟩

/-- **Existence of faithful $C^*$-conditional expectations in finite dimension**: every unital
$*$-subalgebra `B` of an arbitrary finite-dimensional $C^*$-algebra `A` admits a faithful
$C^*$-conditional expectation onto `B`. -/
theorem exists_isFaithful_of_finiteDimensional {A : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    (B : _root_.StarSubalgebra ℂ A) :
    ∃ E : TauCeti.CStarConditionalExpectation B.subtype, E.IsFaithful := by
  obtain hsub | hnontriv := subsingleton_or_nontrivial A
  · have hsubB : Subsingleton B := Subtype.coe_injective.subsingleton
    refine ⟨{ toFun := fun _ ↦ 0
              map_add' := fun _ _ ↦ Subsingleton.elim _ _
              map_smul' := fun _ _ ↦ Subsingleton.elim _ _
              monotone' := fun _ _ _ ↦ (Subsingleton.elim _ _).le
              map_one' := Subsingleton.elim _ _
              map_mul_left' := fun _ _ ↦ Subsingleton.elim _ _
              map_mul_right' := fun _ _ ↦ Subsingleton.elim _ _ },
      fun a _ ↦ Subsingleton.elim a 0⟩
  · obtain ⟨τ, hτ_tr, hτ_faith⟩ :=
      PaperLib.CStarAlgebra.exists_faithful_tracialState_of_finiteDimensional A
    obtain ⟨E, hE⟩ := exists_tracePreserving_of_finiteDimensional B τ hτ_tr hτ_faith
    exact ⟨E, IsTracePreserving.isFaithful hE hτ_faith⟩

/-! ### Watatani uniqueness for C⋆-conditional expectations -/

/-- **Watatani uniqueness theorem**: if a $C^*$-conditional expectation $E : A \to B$ along
$\iota : B \to A$ admits a finite right Pimsner–Popa quasi-basis and the relative commutant
$\iota(B)' \cap A$ is contained in $\iota(B)$, then $E$ is the unique $C^*$-conditional
expectation along $\iota$. -/
theorem eq_of_isRightQuasiBasis_of_centralizer_le {A B : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [_root_.CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : B →⋆ₐ[ℂ] A} (E F : TauCeti.CStarConditionalExpectation ι)
    {κ : Type*} [Fintype κ] {u : κ → A}
    (hu : _root_.StarSubalgebra.IsRightQuasiBasis (ι.toLinearMap.comp E.toLinearMap) u)
    (hcent : ∀ z : A, (∀ b : B, ι b * z = z * ι b) → z ∈ Set.range ι) :
    F = E := by
  have hexp_right (y : A) : ∑ j : κ, ι (E (y * u j)) * star (u j) = y := by
    calc ∑ j : κ, ι (E (y * u j)) * star (u j)
        = ∑ j : κ, star (u j * ι (E (star (u j) * star y))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [star_mul, ← map_star ι, ← map_star E, star_mul, star_star, star_star]
      _ = star (∑ j : κ, u j * ι (E (star (u j) * star y))) := (star_sum _ _).symm
      _ = y := by
          have h := congrArg star (hu (star y))
          simpa using h
  have hF_sum (y : A) : F y = ∑ j : κ, E (y * u j) * F (star (u j)) := by
    calc F y = F (∑ j : κ, ι (E (y * u j)) * star (u j)) := by rw [hexp_right y]
      _ = ∑ j : κ, E (y * u j) * F (star (u j)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ F.map_mul_left _ _
  let z : A := ∑ j : κ, u j * ι (F (star (u j)))
  have hF_eq (x : A) : F x = E (x * z) := by
    calc F x = ∑ j : κ, E (x * u j) * F (star (u j)) := hF_sum x
      _ = ∑ j : κ, E (x * u j * ι (F (star (u j)))) :=
          Finset.sum_congr rfl fun j _ ↦ (E.map_mul_right _ _).symm
      _ = E (x * z) := by
          rw [← map_sum]
          congr 1
          simp only [z, Finset.mul_sum, mul_assoc]
  have hz_comm : ∀ b : B, ι b * z = z * ι b := by
    intro b
    calc ι b * z = ∑ j : κ, (ι b * u j) * ι (F (star (u j))) := by
          simp only [z, Finset.mul_sum, mul_assoc]
      _ = ∑ j : κ, (∑ k : κ, u k * ι (E (star (u k) * (ι b * u j)))) * ι (F (star (u j))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hbu := hu (ι b * u j)
          simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom,
            TauCeti.CStarConditionalExpectation.toPositiveLinearMap_apply,
            PositiveLinearMap.coe_toLinearMap] at hbu
          rw [hbu]
      _ = ∑ k : κ, u k * ι (∑ j : κ, E (star (u k) * ι b * u j) * F (star (u j))) := by
          simp_rw [Finset.sum_mul, mul_assoc, ← map_mul ι]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum, ← map_sum ι]
      _ = ∑ k : κ, u k * ι (F (star (u k) * ι b)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hF_sum (star (u k) * ι b)]
      _ = z * ι b := by
          simp only [z, Finset.sum_mul, F.map_mul_right, map_mul ι, mul_assoc]
  obtain ⟨c, hc⟩ := hcent z hz_comm
  have hc1 : c = 1 := by
    calc c = E (ι c) := (E.map_inclusion c).symm
      _ = E (1 * z) := by rw [one_mul, hc]
      _ = F 1 := (hF_eq 1).symm
      _ = 1 := map_one F
  have hz1 : z = 1 := by rw [← hc, hc1, map_one ι]
  ext x
  rw [hF_eq x, hz1, mul_one]

/-! ### Equivalence between faithfulness and finite right quasi-basis -/

/-- Any $C^*$-conditional expectation admitting a finite right Pimsner–Popa quasi-basis is
faithful. -/
theorem isFaithful_of_isRightQuasiBasis {A B : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [_root_.CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : B →⋆ₐ[ℂ] A} (E : TauCeti.CStarConditionalExpectation ι)
    {κ : Type*} [Fintype κ] {u : κ → A}
    (hu : _root_.StarSubalgebra.IsRightQuasiBasis (ι.toLinearMap.comp E.toLinearMap) u) :
    E.IsFaithful := by
  intro x hx
  have hterm (j : κ) : E (star (u j) * x) = 0 := by
    have hks : star (E (star (u j) * x)) * E (star (u j) * x) ≤
        E (star (star (u j) * x) * (star (u j) * x)) :=
      CompletelyPositiveMapClass.star_map_mul_map_le_of_map_one E (map_one E) (star (u j) * x)
    have hconj : star (star (u j) * x) * (star (u j) * x) ≤
        ‖u j * star (u j)‖ • (star x * x) := by
      simpa only [star_mul, star_star, mul_assoc] using
        _root_.CStarAlgebra.star_left_conjugate_le_norm_smul x (u j * star (u j))
    have hmono : E (star (star (u j) * x) * (star (u j) * x)) ≤ 0 := by
      calc E (star (star (u j) * x) * (star (u j) * x))
          ≤ E (‖u j * star (u j)‖ • (star x * x)) := OrderHomClass.mono E hconj
        _ = ‖u j * star (u j)‖ • E (star x * x) := by
            rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
        _ = 0 := by rw [hx, smul_zero]
    have hle : star (E (star (u j) * x)) * E (star (u j) * x) ≤ 0 := hks.trans hmono
    have heq : star (E (star (u j) * x)) * E (star (u j) * x) = 0 :=
      le_antisymm hle (star_mul_self_nonneg _)
    exact IsProperStar.eq_zero_of_star_mul_self_eq_zero heq
  have hx_exp := hu x
  simp only [LinearMap.comp_apply,
    TauCeti.CStarConditionalExpectation.toPositiveLinearMap_apply,
    PositiveLinearMap.coe_toLinearMap,
    hterm, map_zero, mul_zero, Finset.sum_const_zero] at hx_exp
  exact hx_exp.symm

private lemma exists_cornerOrthonormalBasis {A B : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [_root_.CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : B →⋆ₐ[ℂ] A} (E : TauCeti.CStarConditionalExpectation ι) (hE : E.IsFaithful)
    (e : B) (he_star : star e = e)
    (c : B →ₗ[ℂ] ℂ) (hc_star : ∀ b : B, c (star b) = star (c b))
    (hc_nonneg : ∀ b : B, 0 ≤ b → 0 ≤ c b)
    (hc_corner : ∀ b : B, e * b = b → b * e = b → b = c b • e) :
    ∃ (d : ℕ) (w : Fin d → A),
      (∀ s : Fin d, w s * ι e = w s) ∧
      ∀ y : A, y * ι e = y → ∑ s : Fin d, w s * ι (E (star (w s) * y)) = y := by
  let V : Submodule ℂ A :=
    { carrier := {x : A | x * ι e = x}
      add_mem' := fun hx hy ↦ by rw [Set.mem_ofPred_eq, add_mul, hx, hy]
      zero_mem' := zero_mul (ι e)
      smul_mem' := fun r x hx ↦ by rw [Set.mem_ofPred_eq, smul_mul_assoc, hx] }
  have he_corner (x y : V) : E (star (x : A) * y) = c (E (star (x : A) * y)) • e := by
    refine hc_corner _ ?_ ?_
    · calc e * E (star (x : A) * y)
          = E (ι e * (star (x : A) * y)) := (E.map_mul_left e _).symm
        _ = E (star ((x : A) * ι e) * y) := by
            rw [star_mul, ← map_star ι, he_star, mul_assoc]
        _ = E (star (x : A) * y) := by rw [x.2]
    · calc E (star (x : A) * y) * e
          = E (star (x : A) * y * ι e) := (E.map_mul_right _ e).symm
        _ = E (star (x : A) * ((y : A) * ι e)) := by rw [mul_assoc]
        _ = E (star (x : A) * y) := by rw [y.2]
  let core : InnerProductSpace.Core ℂ (GNSVec V) :=
    { inner := fun x y ↦ c (E (star (x.val : A) * y.val))
      conj_inner_symm := fun x y ↦ by
        rw [← RCLike.star_def, ← hc_star, ← map_star E, star_mul, star_star]
      add_left := fun x y z ↦ by
        simp [star_add, add_mul, map_add]
      smul_left := fun x y α ↦ by
        rw [gnsVec_val_smul, SetLike.val_smul, star_smul, smul_mul_assoc, map_smul, map_smul,
          smul_eq_mul]
        rfl
      re_inner_nonneg := fun x ↦ by
        have hpos : 0 ≤ c (E (star (x.val : A) * x.val)) :=
          hc_nonneg _ (map_nonneg E (star_mul_self_nonneg (x.val : A)))
        exact (Complex.le_def.mp hpos).1
      definite := fun x hx ↦ by
        have hE0 : E (star (x.val : A) * x.val) = 0 := by
          rw [he_corner x.val x.val, hx, zero_smul]
        exact gnsVec_val_injective V (Subtype.ext (hE (x.val : A) hE0)) }
  let instNACG : NormedAddCommGroup (GNSVec V) := core.toNormedAddCommGroup
  let instIPS : InnerProductSpace ℂ (GNSVec V) := InnerProductSpace.ofCore core.toCore
  have hfin_V : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le (le_top : V ≤ ⊤)
  have hfin : FiniteDimensional ℂ (GNSVec V) :=
    (gnsVecLinearEquiv V).symm.finiteDimensional
  let d := Module.finrank ℂ (GNSVec V)
  let b := stdOrthonormalBasis ℂ (GNSVec V)
  refine ⟨d, fun s ↦ ((b s).val : A), fun s ↦ (b s).val.2, fun y hy ↦ ?_⟩
  let y' : GNSVec V := ⟨⟨y, hy⟩⟩
  have hrepr : ∑ s : Fin d, ⟪b s, y'⟫_ℂ • b s = y' := b.sum_repr' y'
  let toA : GNSVec V →ₗ[ℂ] A :=
    { toFun := fun v ↦ (v.val : A)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hval : ∑ s : Fin d, ⟪b s, y'⟫_ℂ • ((b s).val : A) = y := by
    simpa [toA, map_sum, map_smul] using congrArg toA hrepr
  calc ∑ s : Fin d, ((b s).val : A) * ι (E (star ((b s).val : A) * y))
      = ∑ s : Fin d, ((b s).val : A) * ι (c (E (star ((b s).val : A) * y)) • e) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        nth_rw 1 [he_corner (b s).val y'.val]
    _ = ∑ s : Fin d, ⟪b s, y'⟫_ℂ • ((b s).val : A) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_smul ι, mul_smul_comm, (b s).val.2]
        rfl
    _ = y := hval

/-- **Finite-dimensional characterization of faithfulness via right quasi-bases**: every faithful
$C^*$-conditional expectation on a finite-dimensional unital $C^*$-algebra admits a finite right
Pimsner–Popa quasi-basis. -/
theorem exists_isRightQuasiBasis_of_isFaithful {A B : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [_root_.CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : B →⋆ₐ[ℂ] A} (E : TauCeti.CStarConditionalExpectation ι) (hE : E.IsFaithful) :
    ∃ (κ : Type) (_ : Fintype κ) (u : κ → A),
      _root_.StarSubalgebra.IsRightQuasiBasis (ι.toLinearMap.comp E.toLinearMap) u := by
  classical
  have hfinB : FiniteDimensional ℂ B :=
    FiniteDimensional.of_injective ι.toLinearMap E.inclusion_injective
  obtain ⟨l, n, hn, ⟨π⟩⟩ := PaperLib.CStarAlgebra.exists_starAlgEquiv_pi_matrix_complex B
  let z₀ (r : Fin l) : Fin (n r) := ⟨0, hn r⟩
  let f (r : Fin l) (a b : Fin (n r)) : B :=
    π.symm (Pi.single r (_root_.Matrix.single a b (1 : ℂ)))
  have hf_mul (r : Fin l) (a b c d : Fin (n r)) :
      f r a b * f r c d = if b = c then f r a d else 0 := by
    refine EquivLike.injective π (funext fun τ ↦ ?_)
    rw [map_mul π, Pi.mul_apply]
    by_cases hτ : τ = r
    · subst hτ
      simp only [f, π.apply_symm_apply, Pi.single_eq_same]
      by_cases hbc : b = c
      · subst hbc
        simp
      · simp [hbc, _root_.Matrix.single_mul_single_of_ne _ _ _ _ hbc]
    · by_cases hbc : b = c <;> simp [f, Pi.single_eq_of_ne hτ, hbc]
  have hf_star (r : Fin l) (a b : Fin (n r)) : star (f r a b) = f r b a := by
    refine EquivLike.injective π (funext fun τ ↦ ?_)
    rw [map_star π, Pi.star_apply]
    by_cases hτ : τ = r
    · subst hτ
      ext i j
      simp [f, _root_.Matrix.single_apply, and_comm]
    · simp [f, Pi.single_eq_of_ne hτ]
  have hf_sum : ∑ r : Fin l, ∑ a : Fin (n r), f r a a = 1 := by
    refine EquivLike.injective π (funext fun τ ↦ ?_)
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single τ, map_one, Pi.one_apply]
    · rw [map_sum, Finset.sum_apply]
      ext i j
      simp only [_root_.Matrix.sum_apply, f, _root_.Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij]
      · intro a _ hai
        simp [hai]
      · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
    · intro r _ hr
      rw [map_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun a _ ↦ by
        simp [f, Pi.single_eq_of_ne (Ne.symm hr)]
    · exact fun hτ ↦ (hτ (Finset.mem_univ τ)).elim
  have hcorner_block : ∀ (r : Fin l),
      ∃ (d : ℕ) (w : Fin d → A),
        (∀ s : Fin d, w s * ι (f r (z₀ r) (z₀ r)) = w s) ∧
        ∀ y : A, y * ι (f r (z₀ r) (z₀ r)) = y →
          ∑ s : Fin d, w s * ι (E (star (w s) * y)) = y := by
    intro r
    let e := f r (z₀ r) (z₀ r)
    let c : B →ₗ[ℂ] ℂ :=
      { toFun := fun b ↦ π b r (z₀ r) (z₀ r)
        map_add' := fun x y ↦ by simp [map_add]
        map_smul' := fun r' b ↦ by simp [map_smul] }
    refine exists_cornerOrthonormalBasis E hE e (hf_star r (z₀ r) (z₀ r)) c
      (fun b ↦ by simp [c, map_star π]) (fun b hb ↦ ?_) (fun b h1 h2 ↦ ?_)
    · obtain ⟨s, hs⟩ := _root_.CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb
      have hpsd : (π b r).PosSemidef := by
        rw [hs, map_mul π, map_star π, Pi.mul_apply, Pi.star_apply,
          _root_.Matrix.star_eq_conjTranspose]
        exact _root_.Matrix.posSemidef_conjTranspose_mul_self (π s r)
      exact hpsd.diag_nonneg
    · refine EquivLike.injective π (funext fun τ ↦ ?_)
      have hmul_b : π (e * b * e) τ = π b τ := by rw [h1, h2]
      by_cases hτ : τ = r
      · subst hτ
        ext i j
        have hij := congrFun (congrFun hmul_b i) j
        simp only [e, f, map_mul π, Pi.mul_apply, π.apply_symm_apply, Pi.single_eq_same,
          _root_.Matrix.mul_apply, _root_.Matrix.single_apply, map_smul, Pi.smul_apply,
          _root_.Matrix.smul_apply, smul_eq_mul, c] at hij ⊢
        rw [Finset.sum_eq_single (z₀ τ), Finset.sum_eq_single (z₀ τ)] at hij
        · by_cases hi : i = z₀ τ <;> by_cases hj : j = z₀ τ
          · subst hi; subst hj; simp
          · simp [Ne.symm hj] at hij; simp [← hij, Ne.symm hj]
          · subst hj; simp [Ne.symm hi] at hij; simp [← hij, Ne.symm hi]
          · simp [Ne.symm hj] at hij; simp [← hij, Ne.symm hi]
        · intro k _ hk
          by_cases hj : k = z₀ τ <;> simp_all [Ne.symm hk]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
        · intro k _ hk
          simp [Ne.symm hk]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      · have hzero := hmul_b
        simp only [e, f, map_mul π, Pi.mul_apply, π.apply_symm_apply,
          Pi.single_eq_of_ne hτ, zero_mul] at hzero
        simp [← hzero, e, f, Pi.single_eq_of_ne hτ]
  choose d w hw_proj hw_expand using hcorner_block
  refine ⟨(r : Fin l) × Fin (d r), inferInstance, fun p ↦ w p.1 p.2, fun x ↦ ?_⟩
  have hkill : ∀ (r' r : Fin l) (a : Fin (n r)) (s : Fin (d r')),
      r' ≠ r → (w r' s * ι (E (star (w r' s) * x))) * ι (f r a a) = 0 := by
    intro r' r a s hne
    have hstar_w : star (w r' s) = ι (f r' (z₀ r') (z₀ r')) * star (w r' s) := by
      calc star (w r' s) = star (w r' s * ι (f r' (z₀ r') (z₀ r'))) := by rw [hw_proj r' s]
        _ = ι (f r' (z₀ r') (z₀ r')) * star (w r' s) := by
            rw [star_mul, ← map_star ι, hf_star]
    have hprod_zero : f r' (z₀ r') (z₀ r') * E (star (w r' s) * x) * f r a a = 0 := by
      refine EquivLike.injective π (funext fun τ ↦ ?_)
      rw [map_mul π, map_mul π, Pi.mul_apply, Pi.mul_apply, map_zero π, Pi.zero_apply]
      by_cases hτ : τ = r'
      · subst hτ
        simp [f, Pi.single_eq_of_ne hne]
      · simp [f, Pi.single_eq_of_ne hτ]
    calc (w r' s * ι (E (star (w r' s) * x))) * ι (f r a a)
        = w r' s * ι (E (ι (f r' (z₀ r') (z₀ r')) * (star (w r' s) * x)) * f r a a) := by
          conv_lhs => rw [hstar_w]
          rw [mul_assoc (w r' s), ← map_mul ι, mul_assoc (ι _)]
      _ = w r' s * ι (f r' (z₀ r') (z₀ r') * E (star (w r' s) * x) * f r a a) := by
          rw [E.map_mul_left]
      _ = 0 := by rw [hprod_zero, map_zero ι, mul_zero]
  have hpiece (r : Fin l) (a : Fin (n r)) :
      (∑ p : (r' : Fin l) × Fin (d r'), w p.1 p.2 *
        ι (E (star (w p.1 p.2) * x))) * ι (f r a a) = x * ι (f r a a) := by
    rw [Fintype.sum_sigma, Finset.sum_mul, Finset.sum_eq_single r]
    · have hy : (x * ι (f r a (z₀ r))) * ι (f r (z₀ r) (z₀ r)) = x * ι (f r a (z₀ r)) := by
        rw [mul_assoc, ← map_mul ι, hf_mul]
        simp
      have hexp := congrArg (· * ι (f r (z₀ r) a)) (hw_expand r (x * ι (f r a (z₀ r))) hy)
      simp only [Finset.sum_mul, mul_assoc, ← map_mul ι, hf_mul] at hexp
      simp only [ite_true] at hexp
      rw [Finset.sum_mul]
      refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans hexp
      dsimp only
      calc w r s * ι (E (star (w r s) * x)) * ι (f r a a)
          = w r s * ι (E (star (w r s) * x)) * ι (f r a (z₀ r) * f r (z₀ r) a) := by
            rw [hf_mul]
            simp
        _ = w r s * ι (E (star (w r s) * (x * ι (f r a (z₀ r)))) * f r (z₀ r) a) := by
            rw [map_mul ι, mul_assoc (w r s), ← mul_assoc (ι (E (star (w r s) * x))),
              ← map_mul ι (E (star (w r s) * x)), ← E.map_mul_right, mul_assoc (star (w r s)),
              ← map_mul ι]
    · intro r' _ hr'
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun s _ ↦ hkill r' r a s hr'
    · exact fun hr ↦ (hr (Finset.mem_univ r)).elim
  calc ∑ p : (r : Fin l) × Fin (d r),
        w p.1 p.2 * (ι.toLinearMap.comp E.toLinearMap) (star (w p.1 p.2) * x)
      = (∑ p : (r : Fin l) × Fin (d r),
          w p.1 p.2 * ι (E (star (w p.1 p.2) * x))) *
          ι (∑ r : Fin l, ∑ a : Fin (n r), f r a a) := by
        rw [hf_sum, map_one ι, mul_one]
        rfl
    _ = ∑ r : Fin l, ∑ a : Fin (n r), x * ι (f r a a) := by
        simp_rw [map_sum ι, Finset.mul_sum, hpiece]
    _ = x := by
        simp_rw [← Finset.mul_sum, ← map_sum ι, hf_sum, map_one ι, mul_one]

/-- In finite dimension, a $C^*$-conditional expectation is faithful if and only if it admits a
finite right Pimsner–Popa quasi-basis. -/
theorem isFaithful_iff_exists_isRightQuasiBasis {A B : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [_root_.CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : B →⋆ₐ[ℂ] A} (E : TauCeti.CStarConditionalExpectation ι) :
    E.IsFaithful ↔ ∃ (κ : Type) (_ : Fintype κ) (u : κ → A),
      _root_.StarSubalgebra.IsRightQuasiBasis (ι.toLinearMap.comp E.toLinearMap) u :=
  ⟨fun hE ↦ exists_isRightQuasiBasis_of_isFaithful E hE,
   fun ⟨_, _, _, hu⟩ ↦ isFaithful_of_isRightQuasiBasis E hu⟩

end CStarConditionalExpectation

/-! ### Concrete positive and negative witnesses on M₂(ℂ) -/

namespace Matrix

/-- Normalized scalar conditional expectation $X \mapsto n^{-1} \mathrm{tr}(X) I_n$ on
$M_n(\mathbb{C})$ bundled as a `TauCeti.CStarConditionalExpectation` onto the scalar subalgebra
`⊥`. -/
@[expose] noncomputable def botScalarConditionalExpectation (n : ℕ) [NeZero n] :
    TauCeti.CStarConditionalExpectation
      (⊥ : _root_.StarSubalgebra ℂ (_root_.Matrix (Fin n) (Fin n) ℂ)).subtype :=
  let φ : _root_.Matrix (Fin n) (Fin n) ℂ →ₚ[ℂ]
      (⊥ : _root_.StarSubalgebra ℂ (_root_.Matrix (Fin n) (Fin n) ℂ)) :=
    PositiveLinearMap.mk₀
      { toFun := fun X ↦ ⟨_root_.Matrix.scalarExpectation n X,
          _root_.StarSubalgebra.mem_bot.mpr ⟨_root_.Matrix.normalizedTrace n X, by
            simp [_root_.Matrix.scalarExpectation_apply, Algebra.algebraMap_eq_smul_one]⟩⟩
        map_add' := fun X Y ↦ Subtype.ext (map_add (_root_.Matrix.scalarExpectation n) X Y)
        map_smul' := fun c X ↦ Subtype.ext (map_smul (_root_.Matrix.scalarExpectation n) c X) }
      fun X hX ↦ by
        change (0 : _root_.Matrix (Fin n) (Fin n) ℂ) ≤ _root_.Matrix.scalarExpectation n X
        rw [_root_.Matrix.scalarExpectation_apply]
        have hnonneg : 0 ≤ _root_.Matrix.normalizedTrace n X :=
          (_root_.Matrix.normalizedTrace n).map_nonneg hX
        have hle := Complex.le_def.mp hnonneg
        have hreal : _root_.Matrix.normalizedTrace n X =
            ((_root_.Matrix.normalizedTrace n X).re : ℂ) :=
          Complex.ext rfl hle.2.symm
        rw [hreal, Complex.coe_smul]
        exact smul_nonneg hle.1 zero_le_one
  { toPositiveLinearMap := φ
    map_one' := Subtype.ext (_root_.Matrix.isConditionalExpectation_bot_scalarExpectation n).map_one
    map_mul_left' := fun b X ↦
      Subtype.ext
        ((_root_.Matrix.isConditionalExpectation_bot_scalarExpectation n).map_mul_left b.2 X)
    map_mul_right' := fun X b ↦
      Subtype.ext
        ((_root_.Matrix.isConditionalExpectation_bot_scalarExpectation n).map_mul_right X b.2) }

/-- Coercion of `PaperLib.Matrix.botScalarConditionalExpectation n X` equals
`Matrix.scalarExpectation n X`. -/
@[simp, grind =]
lemma coe_botScalarConditionalExpectation_apply (n : ℕ) [NeZero n]
    (X : _root_.Matrix (Fin n) (Fin n) ℂ) :
    (botScalarConditionalExpectation n X : _root_.Matrix (Fin n) (Fin n) ℂ) =
      _root_.Matrix.scalarExpectation n X := rfl

/-- `botScalarConditionalExpectation n` preserves `Matrix.normalizedTrace n`. -/
theorem isTracePreserving_botScalarConditionalExpectation (n : ℕ) [NeZero n] :
    (botScalarConditionalExpectation n).IsTracePreserving (_root_.Matrix.normalizedTrace n) := by
  intro X
  change _root_.Matrix.normalizedTrace n
      (botScalarConditionalExpectation n X : _root_.Matrix (Fin n) (Fin n) ℂ) =
    _root_.Matrix.normalizedTrace n X
  rw [coe_botScalarConditionalExpectation_apply, _root_.Matrix.scalarExpectation_apply]
  simp only [map_smul, smul_eq_mul, (_root_.Matrix.isTracialState_normalizedTrace n).map_one,
    mul_one]

/-- `botScalarConditionalExpectation n` is faithful for every $n \ge 1$. -/
theorem isFaithful_botScalarConditionalExpectation (n : ℕ) [NeZero n] :
    (botScalarConditionalExpectation n).IsFaithful :=
  PaperLib.CStarConditionalExpectation.IsTracePreserving.isFaithful
    (isTracePreserving_botScalarConditionalExpectation n)
    (_root_.Matrix.isFaithful_normalizedTrace n)

/-- `Matrix.scaledMatrixUnit n` is a finite right quasi-basis for
`botScalarConditionalExpectation n`. -/
theorem isRightQuasiBasis_botScalarConditionalExpectation (n : ℕ) [NeZero n] :
    _root_.StarSubalgebra.IsRightQuasiBasis
      ((⊥ : _root_.StarSubalgebra ℂ
        (_root_.Matrix (Fin n) (Fin n) ℂ)).subtype.toLinearMap.comp
        (botScalarConditionalExpectation n).toLinearMap)
      (_root_.Matrix.scaledMatrixUnit n) := by
  intro X
  simpa [coe_botScalarConditionalExpectation_apply] using
    _root_.Matrix.isRightQuasiBasis_scaledMatrixUnit n X

/-- The non-faithful corner expectation $X \mapsto X_{0,0} I_2$ onto `⊥` inside $M_2(\mathbb{C})$.
-/
@[expose] noncomputable def botDiagZeroConditionalExpectation :
    TauCeti.CStarConditionalExpectation
      (⊥ : _root_.StarSubalgebra ℂ (_root_.Matrix (Fin 2) (Fin 2) ℂ)).subtype :=
  let f : _root_.Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ]
      (⊥ : _root_.StarSubalgebra ℂ (_root_.Matrix (Fin 2) (Fin 2) ℂ)) :=
    { toFun := fun X ↦ ⟨X 0 0 • (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ),
        _root_.StarSubalgebra.mem_bot.mpr ⟨X 0 0, Algebra.algebraMap_eq_smul_one _⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (add_smul _ _ _)
      map_smul' := fun c X ↦ Subtype.ext (by
        change (c * X 0 0) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ) = c • (X 0 0 • 1)
        rw [smul_smul]) }
  let φ : _root_.Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ]
      (⊥ : _root_.StarSubalgebra ℂ (_root_.Matrix (Fin 2) (Fin 2) ℂ)) :=
    PositiveLinearMap.mk₀ f fun X hX ↦ by
      change (0 : _root_.Matrix (Fin 2) (Fin 2) ℂ) ≤
        X 0 0 • (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ)
      have hnonneg : 0 ≤ _root_.Matrix.diagZeroPositiveLinearMap X :=
        _root_.Matrix.diagZeroPositiveLinearMap.map_nonneg hX
      have hle := Complex.le_def.mp hnonneg
      have hreal : X 0 0 = ((X 0 0).re : ℂ) := Complex.ext rfl hle.2.symm
      rw [hreal, Complex.coe_smul]
      exact smul_nonneg hle.1 zero_le_one
  { toPositiveLinearMap := φ
    map_one' := Subtype.ext (by
      change (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ) 0 0 •
        (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ) = 1
      simp)
    map_mul_left' := fun b X ↦ by
      rcases _root_.StarSubalgebra.mem_bot.mp b.2 with ⟨c, hc⟩
      apply Subtype.ext
      change ((b : _root_.Matrix (Fin 2) (Fin 2) ℂ) * X) 0 0 • 1 =
        (b : _root_.Matrix (Fin 2) (Fin 2) ℂ) * (X 0 0 • 1)
      rw [← hc, Algebra.algebraMap_eq_smul_one]
      simp [smul_smul, mul_comm]
    map_mul_right' := fun X b ↦ by
      rcases _root_.StarSubalgebra.mem_bot.mp b.2 with ⟨c, hc⟩
      apply Subtype.ext
      change (X * (b : _root_.Matrix (Fin 2) (Fin 2) ℂ)) 0 0 • 1 =
        (X 0 0 • 1) * (b : _root_.Matrix (Fin 2) (Fin 2) ℂ)
      rw [← hc, Algebra.algebraMap_eq_smul_one]
      simp [smul_smul] }

/-- Coercion of `PaperLib.Matrix.botDiagZeroConditionalExpectation X` equals `X 0 0 • 1`. -/
@[simp, grind =]
lemma coe_botDiagZeroConditionalExpectation_apply (X : _root_.Matrix (Fin 2) (Fin 2) ℂ) :
    (botDiagZeroConditionalExpectation X : _root_.Matrix (Fin 2) (Fin 2) ℂ) =
      X 0 0 • (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ) := rfl

/-- `botDiagZeroConditionalExpectation` is not faithful on $M_2(\mathbb{C})$. -/
theorem not_isFaithful_botDiagZeroConditionalExpectation :
    ¬ botDiagZeroConditionalExpectation.IsFaithful := by
  intro hf
  have hzero : botDiagZeroConditionalExpectation
      (star (_root_.Matrix.single 1 1 (1 : ℂ)) * _root_.Matrix.single 1 1 (1 : ℂ)) = 0 := by
    apply Subtype.ext
    simp [_root_.Matrix.star_eq_conjTranspose, _root_.Matrix.conjTranspose_single,
      _root_.Matrix.single_mul_single_same]
  have heq := congrFun (congrFun (hf _ hzero) 1) 1
  simp at heq

/-- `botDiagZeroConditionalExpectation` admits no finite right Pimsner–Popa quasi-basis. -/
theorem not_exists_isRightQuasiBasis_botDiagZeroConditionalExpectation :
    ¬ ∃ (κ : Type) (_ : Fintype κ) (u : κ → _root_.Matrix (Fin 2) (Fin 2) ℂ),
      _root_.StarSubalgebra.IsRightQuasiBasis
        ((⊥ : _root_.StarSubalgebra ℂ
          (_root_.Matrix (Fin 2) (Fin 2) ℂ)).subtype.toLinearMap.comp
          botDiagZeroConditionalExpectation.toLinearMap) u := by
  rintro ⟨κ, _, u, hu⟩
  exact not_isFaithful_botDiagZeroConditionalExpectation
    (PaperLib.CStarConditionalExpectation.isFaithful_of_isRightQuasiBasis
      botDiagZeroConditionalExpectation hu)

/-- Concrete positive and negative witnesses on $M_2(\mathbb{C})$:
`botScalarConditionalExpectation 2` is faithful and admits the finite right quasi-basis
`scaledMatrixUnit 2`, whereas `botDiagZeroConditionalExpectation` is a distinct conditional
expectation onto `⊥` that is neither faithful nor admits a finite right quasi-basis. -/
private theorem bot_conditionalExpectation_witnesses :
    (botScalarConditionalExpectation 2).IsFaithful ∧
      _root_.StarSubalgebra.IsRightQuasiBasis
        ((⊥ : _root_.StarSubalgebra ℂ
          (_root_.Matrix (Fin 2) (Fin 2) ℂ)).subtype.toLinearMap.comp
          (botScalarConditionalExpectation 2).toLinearMap)
        (_root_.Matrix.scaledMatrixUnit 2) ∧
      ¬ botDiagZeroConditionalExpectation.IsFaithful ∧
      ¬ (∃ (κ : Type) (_ : Fintype κ) (u : κ → _root_.Matrix (Fin 2) (Fin 2) ℂ),
          _root_.StarSubalgebra.IsRightQuasiBasis
            ((⊥ : _root_.StarSubalgebra ℂ
              (_root_.Matrix (Fin 2) (Fin 2) ℂ)).subtype.toLinearMap.comp
              botDiagZeroConditionalExpectation.toLinearMap) u) ∧
      botScalarConditionalExpectation 2 ≠ botDiagZeroConditionalExpectation := by
  refine ⟨isFaithful_botScalarConditionalExpectation 2,
    isRightQuasiBasis_botScalarConditionalExpectation 2,
    not_isFaithful_botDiagZeroConditionalExpectation,
    not_exists_isRightQuasiBasis_botDiagZeroConditionalExpectation, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun (congrArg Subtype.val
    (DFunLike.congr_fun h (_root_.Matrix.single 1 1 1))) 0) 0
  simp [_root_.Matrix.trace] at h00

end Matrix

end PaperLib
