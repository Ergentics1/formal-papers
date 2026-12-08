module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.Jacobson.Ring
public import TauCeti.NumberTheory.Height.Twisted.Basic
public import TauCeti.NumberTheory.UnitEquation.Nondegenerate

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.NumberTheory.NumberField.Global.Places.Height

/-!
# Specialization, Heights, and Ball Covering for Unit Equations

Under standard Lean axioms, reduction infrastructure for the Evertse–Schlickewei–Schmidt
quantitative unit equation theorem:

1. Zariski specialization from an arbitrary characteristic-zero field `F` to a number field `K`
   preserving nondegenerate solutions and multiplicative division-group rank.
2. Volume-packing `δ`-ball cover on finite-dimensional real spaces with arbitrary norms, applied
   together with absolute logarithmic heights (`absLogH`, `symLogH`, `affLogH`, `affMulH`) to the
   log-place embedding of a rank-`≤ r` subgroup of `(Fin n → Kˣ)`.
-/

@[expose] public section

open Finset MeasureTheory Module NumberField Real TauCeti.GlobalNumberFields
open scoped NumberField Pointwise

namespace TauCeti

/-! ### Zariski Specialization to a Number Field -/

section Specialization

/-- Given a finite set `T` of nondegenerate solutions to `∑ i, a i * x i = 1` inside a
division-group of rank at most `r` over a characteristic-zero field `F`, there exists a number
field `K` (in the same universe as `F`) carrying an equinumerous finite set `T'` of nondegenerate
solutions inside a division-group of rank at most `r`. -/
theorem exists_numberField_specialization.{u} {F : Type u} [Field F] [CharZero F] {n r : ℕ}
    {S : Finset (Fin n → Fˣ)} (hS : S.card ≤ r) (a : Fin n → F)
    {T : Finset (Fin n → Fˣ)}
    (hTrank : ∀ x ∈ T, ∃ k : ℕ, 0 < k ∧ x ^ k ∈ Subgroup.closure (S : Set (Fin n → Fˣ)))
    (hTsol : ∀ x ∈ T, IsNondegenerateSolution a (fun i ↦ (x i : F))) :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K)
      (S' : Finset (Fin n → Kˣ)) (a' : Fin n → K) (T' : Finset (Fin n → Kˣ)),
      S'.card ≤ r ∧ T'.card = T.card ∧
      (∀ x ∈ T', ∃ k : ℕ, 0 < k ∧ x ^ k ∈ Subgroup.closure (S' : Set (Fin n → Kˣ))) ∧
      (∀ x ∈ T', IsNondegenerateSolution a' (fun i ↦ (x i : K))) := by
  classical
  let Ua : Finset F := Finset.univ.image a
  let US : Finset F :=
    S.biUnion fun s ↦ Finset.univ.image (fun i ↦ (s i : F)) ∪
      Finset.univ.image (fun i ↦ ((s i)⁻¹ : F))
  let UT : Finset F :=
    T.biUnion fun x ↦ Finset.univ.image (fun i ↦ (x i : F)) ∪
      Finset.univ.image (fun i ↦ ((x i)⁻¹ : F))
  let Usub : Finset F :=
    T.biUnion fun x ↦ Finset.univ.image fun I : Finset (Fin n) ↦ (∑ i ∈ I, a i * (x i : F))⁻¹
  let Udiff : Finset F :=
    T.biUnion fun x ↦ T.biUnion fun y ↦
      Finset.univ.image fun i : Fin n ↦ ((x i : F) - (y i : F))⁻¹
  let U : Finset F := Ua ∪ US ∪ UT ∪ Usub ∪ Udiff
  let R : Subalgebra ℚ F := Algebra.adjoin ℚ (U : Set F)
  have hmemU : ∀ z ∈ U, z ∈ R := fun z hz ↦ Algebra.subset_adjoin hz
  have haR : ∀ i : Fin n, a i ∈ R := fun i ↦ hmemU _ <| by
    simp only [U, Ua, mem_union, mem_image, mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hSR : ∀ s ∈ S, ∀ i : Fin n, (s i : F) ∈ R ∧ ((s i)⁻¹ : F) ∈ R := by
    intro s hs i
    constructor
    · exact hmemU _ (by
        simp only [U, US, mem_union, mem_biUnion, mem_image, mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, Or.inl ⟨i, rfl⟩⟩))))
    · exact hmemU _ (by
        simp only [U, US, mem_union, mem_biUnion, mem_image, mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, Or.inr ⟨i, rfl⟩⟩))))
  have hTR : ∀ x ∈ T, ∀ i : Fin n, (x i : F) ∈ R ∧ ((x i)⁻¹ : F) ∈ R := by
    intro x hx i
    constructor
    · exact hmemU _ (by
        simp only [U, UT, mem_union, mem_biUnion, mem_image, mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inr ⟨x, hx, Or.inl ⟨i, rfl⟩⟩)))
    · exact hmemU _ (by
        simp only [U, UT, mem_union, mem_biUnion, mem_image, mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inr ⟨x, hx, Or.inr ⟨i, rfl⟩⟩)))
  have hsubR : ∀ x ∈ T, ∀ I : Finset (Fin n), (∑ i ∈ I, a i * (x i : F))⁻¹ ∈ R := by
    intro x hx I
    exact hmemU _ (by
      simp only [U, Usub, mem_union, mem_biUnion, mem_image, mem_univ, true_and]
      exact Or.inl (Or.inr ⟨x, hx, I, rfl⟩))
  have hdiffR : ∀ x ∈ T, ∀ y ∈ T, ∀ i : Fin n, ((x i : F) - (y i : F))⁻¹ ∈ R := by
    intro x hx y hy i
    exact hmemU _ (by
      simp only [U, Udiff, mem_union, mem_biUnion, mem_image, mem_univ, true_and]
      exact Or.inr ⟨x, hx, y, hy, i, rfl⟩)
  have hftR : Algebra.FiniteType ℚ R := Algebra.FiniteType.adjoin_of_finite U.finite_toSet
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
  have hftK : Algebra.FiniteType ℚ (R ⧸ 𝔪) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ 𝔪) Ideal.Quotient.mk_surjective
  let instFieldK : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have hfinK_quot : @Module.Finite ℚ (R ⧸ 𝔪) _ _ (Ideal.Quotient.algebra ℚ (I := 𝔪)).toModule :=
    @finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ 𝔪) _ instFieldK
      (Ideal.Quotient.algebra ℚ) _ hftK
  have hcharK : @CharZero (R ⧸ 𝔪) instFieldK.toAddMonoidWithOne := by
    let f : ℚ →+* (R ⧸ 𝔪) := (Ideal.Quotient.mkₐ ℚ 𝔪).toRingHom.comp (algebraMap ℚ R)
    have hinj : Function.Injective f :=
      @RingHom.injective ℚ (R ⧸ 𝔪) _ _ _ instFieldK.toNontrivial f
    refine @charZero_of_inj_zero (R ⧸ 𝔪) instFieldK.toAddGroupWithOne fun m hm ↦ ?_
    have hq : f (m : ℚ) = 0 := by simpa [map_natCast] using hm
    exact Nat.cast_eq_zero.mp (hinj (by simpa [map_zero] using hq))
  have halg_eq : Ideal.Quotient.algebra ℚ (I := 𝔪) =
      @DivisionRing.toRatAlgebra (R ⧸ 𝔪) instFieldK.toDivisionRing hcharK :=
    Subsingleton.elim _ _
  have hfinK : @Module.Finite ℚ (R ⧸ 𝔪) _ _
      (@DivisionRing.toRatAlgebra (R ⧸ 𝔪) instFieldK.toDivisionRing hcharK).toModule := by
    rw [← halg_eq]
    exact hfinK_quot
  let K := R ⧸ 𝔪
  let _ : Field K := instFieldK
  let _ : NumberField K := @NumberField.mk K instFieldK hcharK hfinK
  let φ : R →+* K := Ideal.Quotient.mk 𝔪
  let liftUnit : ∀ (u : Fˣ), (u : F) ∈ R → (u : F)⁻¹ ∈ R → Rˣ := fun u hu hinv ↦
    { val := ⟨(u : F), hu⟩
      inv := ⟨(u : F)⁻¹, hinv⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ u.ne_zero)
      inv_val := Subtype.ext (inv_mul_cancel₀ u.ne_zero) }
  let toR : (Fin n → Fˣ) → (Fin n → Rˣ) := fun x i ↦
    if hx : (x i : F) ∈ R ∧ ((x i : F)⁻¹) ∈ R then liftUnit (x i) hx.1 hx.2 else 1
  have htoR_coe : ∀ {x : Fin n → Fˣ}, (∀ i, (x i : F) ∈ R ∧ ((x i : F)⁻¹) ∈ R) →
      ∀ i, (((toR x i : Rˣ) : R) : F) = (x i : F) := by
    intro x hx i
    simp [toR, hx i, liftUnit]
  let lift : (Fin n → Fˣ) → (Fin n → Kˣ) := fun x i ↦ Units.map φ.toMonoidHom (toR x i)
  let S' : Finset (Fin n → Kˣ) := S.image lift
  let T' : Finset (Fin n → Kˣ) := T.image lift
  let a' : Fin n → K := fun i ↦ φ ⟨a i, haR i⟩
  have hlift_val : ∀ {x : Fin n → Fˣ} (hx : ∀ i, (x i : F) ∈ R ∧ ((x i)⁻¹ : F) ∈ R) (i : Fin n),
      (lift x i : K) = φ ⟨(x i : F), (hx i).1⟩ := by
    intro x hx i
    change φ ((toR x i : Rˣ) : R) = _
    congr 1
    exact Subtype.ext (htoR_coe hx i)
  have hcardS' : S'.card ≤ r := Finset.card_image_le.trans hS
  have hinjT : Set.InjOn lift (T : Set (Fin n → Fˣ)) := by
    intro x hx y hy hxy
    by_contra hne
    have hex : ∃ i : Fin n, (x i : F) ≠ (y i : F) := by
      by_contra hall
      push Not at hall
      exact hne (funext fun i ↦ Units.ext (hall i))
    obtain ⟨i, hi⟩ := hex
    have hdiff_ne : (x i : F) - (y i : F) ≠ 0 := sub_ne_zero.mpr hi
    have hdiff_mem : (x i : F) - (y i : F) ∈ R :=
      R.sub_mem (hTR x hx i).1 (hTR y hy i).1
    have hmul : (⟨(x i : F) - (y i : F), hdiff_mem⟩ : R) *
        ⟨((x i : F) - (y i : F))⁻¹, hdiffR x hx y hy i⟩ = 1 :=
      Subtype.ext (mul_inv_cancel₀ hdiff_ne)
    have hφ1 : φ ⟨(x i : F) - (y i : F), hdiff_mem⟩ *
        φ ⟨((x i : F) - (y i : F))⁻¹, hdiffR x hx y hy i⟩ = 1 := by
      rw [← map_mul, hmul, map_one]
    have hφ0 : φ ⟨(x i : F) - (y i : F), hdiff_mem⟩ = 0 := by
      have heq : (lift x i : K) = (lift y i : K) :=
        congrArg (fun u : Kˣ ↦ (u : K)) (congrFun hxy i)
      rw [hlift_val (hTR x hx) i, hlift_val (hTR y hy) i] at heq
      have hsub : (⟨(x i : F) - (y i : F), hdiff_mem⟩ : R) =
          ⟨(x i : F), (hTR x hx i).1⟩ - ⟨(y i : F), (hTR y hy i).1⟩ := rfl
      rw [hsub, map_sub, heq, sub_self]
    rw [hφ0, zero_mul] at hφ1
    exact zero_ne_one hφ1
  have hcardT' : T'.card = T.card := Finset.card_image_of_injOn hinjT
  -- Monoid homomorphism `(Fin n → Rˣ) →* (Fin n → Fˣ)` is injective, allowing rank lift.
  let incl : (Fin n → Rˣ) →* (Fin n → Fˣ) :=
    MonoidHom.pi fun i ↦
      (Units.map R.val.toMonoidHom).comp (Pi.evalMonoidHom (fun _ : Fin n ↦ Rˣ) i)
  have hincl_inj : Function.Injective incl := by
    intro u v huv
    funext i
    apply Units.ext
    apply Subtype.ext
    have h := congrArg (fun w : Fˣ ↦ (w : F)) (congrFun huv i)
    exact h
  let projK : (Fin n → Rˣ) →* (Fin n → Kˣ) :=
    MonoidHom.pi fun i ↦ (Units.map φ.toMonoidHom).comp (Pi.evalMonoidHom (fun _ : Fin n ↦ Rˣ) i)
  have hT'rank : ∀ y ∈ T', ∃ k : ℕ, 0 < k ∧ y ^ k ∈ Subgroup.closure (S' : Set (Fin n → Kˣ)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k, hk, hxk⟩ := hTrank x hx
    refine ⟨k, hk, ?_⟩
    have hSR_incl : ∀ s ∈ S, incl (toR s) = s := by
      intro s hs
      funext i
      apply Units.ext
      exact htoR_coe (hSR s hs) i
    have hx_incl : incl (toR x) = x := by
      funext i
      apply Units.ext
      exact htoR_coe (hTR x hx) i
    have himgS : incl '' ((S.image toR : Finset (Fin n → Rˣ)) : Set (Fin n → Rˣ)) =
        (S : Set (Fin n → Fˣ)) := by
      ext z
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        rw [hSR_incl s hs]
        exact hs
      · intro hz
        exact ⟨toR z, ⟨z, hz, rfl⟩, hSR_incl z hz⟩
    have hmem_map : incl ((toR x) ^ k) ∈
        (Subgroup.closure ((S.image toR : Finset (Fin n → Rˣ)) : Set (Fin n → Rˣ))).map incl := by
      rw [MonoidHom.map_closure, himgS, map_pow, hx_incl]
      exact hxk
    obtain ⟨w, hw, hweq⟩ := hmem_map
    have hweq' : w = (toR x) ^ k := hincl_inj hweq
    rw [hweq'] at hw
    have hproj_mem : projK ((toR x) ^ k) ∈
        (Subgroup.closure ((S.image toR : Finset (Fin n → Rˣ)) : Set (Fin n → Rˣ))).map projK :=
      ⟨(toR x) ^ k, hw, rfl⟩
    rw [MonoidHom.map_closure, map_pow] at hproj_mem
    have hprojS : projK '' ((S.image toR : Finset (Fin n → Rˣ)) : Set (Fin n → Rˣ)) =
        (S' : Set (Fin n → Kˣ)) := by
      ext z
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, S']
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        exact ⟨s, hs, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨toR s, ⟨s, hs, rfl⟩, rfl⟩
    rw [hprojS] at hproj_mem
    exact hproj_mem
  have hT'sol : ∀ y ∈ T', IsNondegenerateSolution a' (fun i ↦ (y i : K)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hsolx := hTsol x hx
    rw [isNondegenerateSolution_iff]
    constructor
    · have hsumR : (∑ i : Fin n, (⟨a i, haR i⟩ : R) * ⟨(x i : F), (hTR x hx i).1⟩) = 1 := by
        apply Subtype.ext
        simpa using hsolx.sum_eq_one
      calc ∑ i : Fin n, a' i * (lift x i : K)
          = ∑ i : Fin n, φ ⟨a i, haR i⟩ * φ ⟨(x i : F), (hTR x hx i).1⟩ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hlift_val (hTR x hx) i]
        _ = φ (∑ i : Fin n, (⟨a i, haR i⟩ : R) * ⟨(x i : F), (hTR x hx i).1⟩) := by
              rw [map_sum]
              exact Finset.sum_congr rfl fun i _ ↦ (map_mul φ _ _).symm
        _ = 1 := by rw [hsumR, map_one]
    · intro I hI hzero
      have hne : ∑ i ∈ I, a i * (x i : F) ≠ 0 := hsolx.subsum_ne_zero hI
      let c : R := ∑ i ∈ I, (⟨a i, haR i⟩ : R) * ⟨(x i : F), (hTR x hx i).1⟩
      have hcval : (c : F) = ∑ i ∈ I, a i * (x i : F) := by simp [c]
      have hmul : c * ⟨(∑ i ∈ I, a i * (x i : F))⁻¹, hsubR x hx I⟩ = 1 := by
        apply Subtype.ext
        simp [hcval, mul_inv_cancel₀ hne]
      have hφc : φ c = 0 := by
        have : φ c = ∑ i ∈ I, a' i * (lift x i : K) := by
          simp only [c, map_sum, map_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hlift_val (hTR x hx) i]
        rw [this, hzero]
      have h1 : (1 : K) = 0 := by
        calc (1 : K) = φ 1 := (map_one φ).symm
          _ = φ (c * ⟨(∑ i ∈ I, a i * (x i : F))⁻¹, hsubR x hx I⟩) := by rw [hmul]
          _ = φ c * φ ⟨(∑ i ∈ I, a i * (x i : F))⁻¹, hsubR x hx I⟩ := map_mul _ _ _
          _ = 0 := by rw [hφc, zero_mul]
      exact one_ne_zero h1
  exact ⟨K, inferInstance, inferInstance, S', a', T', hcardS', hcardT', hT'rank, hT'sol⟩

end Specialization

/-! ### Volume-Packing `δ`-Ball Cover in `ℝ^d` -/

section VolumePacking

/-- Any positive-definite norm `N` on `Fin d → ℝ` is bounded above by a constant multiple of the
sup norm. -/
private lemma norm_fun_le_mul_pi_norm {d : ℕ} {N : (Fin d → ℝ) → ℝ}
    (h0 : N 0 = 0) (hsmul : ∀ (c : ℝ) (x : Fin d → ℝ), N (c • x) = |c| * N x)
    (hadd : ∀ x y, N (x + y) ≤ N x + N y) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : Fin d → ℝ, N x ≤ L * ‖x‖ := by
  refine ⟨∑ i : Fin d, N (Pi.single i 1), ?_, fun x ↦ ?_⟩
  · refine Finset.sum_nonneg fun i _ ↦ ?_
    have hnn : 0 ≤ N (Pi.single i 1) := by
      have h := hadd (Pi.single i 1) (-(Pi.single i 1))
      rw [add_neg_cancel, h0] at h
      have hneg : N (-(Pi.single i 1)) = N (Pi.single i 1) := by
        simpa using hsmul (-1) (Pi.single i 1)
      linarith
    exact hnn
  · have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hsum : ∀ s : Finset (Fin d),
        N (∑ i ∈ s, x i • Pi.single i (1 : ℝ)) ≤ ∑ i ∈ s, |x i| * N (Pi.single i 1) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [h0]
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        calc N (x a • Pi.single a 1 + ∑ i ∈ s, x i • Pi.single i 1)
            ≤ N (x a • Pi.single a 1) + N (∑ i ∈ s, x i • Pi.single i 1) := hadd _ _
          _ ≤ |x a| * N (Pi.single a 1) + ∑ i ∈ s, |x i| * N (Pi.single i 1) := by
              rw [hsmul]
              linarith
    calc N x = N (∑ i : Fin d, x i • Pi.single i 1) := by conv_lhs => rw [hx]
      _ ≤ ∑ i : Fin d, |x i| * N (Pi.single i 1) := hsum Finset.univ
      _ ≤ ∑ i : Fin d, ‖x‖ * N (Pi.single i 1) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ ?_
          · simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
          · have h := hadd (Pi.single i 1) (-(Pi.single i 1))
            rw [add_neg_cancel, h0] at h
            have hneg : N (-(Pi.single i 1)) = N (Pi.single i 1) := by
              simpa using hsmul (-1) (Pi.single i 1)
            linarith
      _ = (∑ i : Fin d, N (Pi.single i 1)) * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]

/-- Volume-packing covering lemma: for any positive-definite norm `N` on `Fin d → ℝ`, any
radius `R ≥ 0`, any `δ > 0`, and any finite subset `A ⊆ {x | N x ≤ R}`, there is a subset
`C ⊆ A` of cardinality at most `(1 + 2 * R / δ) ^ d` whose `δ`-balls in `N` cover `A`. -/
theorem exists_finset_ball_cover {d : ℕ} (N : (Fin d → ℝ) → ℝ)
    (h0 : N 0 = 0) (hpos : ∀ x, x ≠ 0 → 0 < N x)
    (hsmul : ∀ (c : ℝ) (x : Fin d → ℝ), N (c • x) = |c| * N x)
    (hadd : ∀ x y, N (x + y) ≤ N x + N y)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    (A : Finset (Fin d → ℝ)) (hA : ∀ x ∈ A, N x ≤ R) :
    ∃ C ⊆ A, (C.card : ℝ) ≤ (1 + 2 * R / δ) ^ d ∧
      ∀ x ∈ A, ∃ c ∈ C, N (x - c) ≤ δ := by
  classical
  have hneg : ∀ x, N (-x) = N x := fun x ↦ by simpa using hsmul (-1) x
  have hnn : ∀ x, 0 ≤ N x := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · exact h0.ge
    · exact (hpos x hx).le
  have hsymm : ∀ x y, N (x - y) = N (y - x) := fun x y ↦ by
    rw [← neg_sub, hneg]
  cases d with
  | zero =>
    by_cases hAne : A.Nonempty
    · obtain ⟨a, ha⟩ := hAne
      refine ⟨{a}, Finset.singleton_subset_iff.mpr ha, by simp, fun x _ ↦ ⟨a, by simp, ?_⟩⟩
      have hsub : x - a = 0 := Subsingleton.elim _ _
      rw [hsub, h0]
      exact hδ.le
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      subst hAne
      exact ⟨∅, Finset.Subset.refl _, by simp, fun x hx ↦ (Finset.notMem_empty x hx).elim⟩
  | succ m =>
    let d := m + 1
    -- Pick a maximal `δ`-separated subset `C ⊆ A`.
    let good : Finset (Finset (Fin d → ℝ)) :=
      A.powerset.filter fun C ↦ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → δ < N (x - y)
    have hgood_ne : good.Nonempty := ⟨∅, by simp [good]⟩
    obtain ⟨C, hCmem, hCmax⟩ := good.exists_max_image Finset.card hgood_ne
    have hCA : C ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hCmem).1
    have hCsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → δ < N (x - y) := (Finset.mem_filter.mp hCmem).2
    have hcover : ∀ x ∈ A, ∃ c ∈ C, N (x - c) ≤ δ := by
      intro x hxA
      by_cases hxC : x ∈ C
      · exact ⟨x, hxC, by simp [h0, hδ.le]⟩
      · by_contra hno
        push Not at hno
        have hins : insert x C ∈ good := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.insert_subset hxA hCA, fun u hu v hv huv ↦ ?_⟩
          rcases Finset.mem_insert.mp hu with rfl | huC <;>
          rcases Finset.mem_insert.mp hv with rfl | hvC
          · exact (huv rfl).elim
          · exact hno v hvC
          · rw [hsymm]; exact hno u huC
          · exact hCsep u huC v hvC huv
        have hle := hCmax (insert x C) hins
        rw [Finset.card_insert_of_notMem hxC] at hle
        omega
    -- Continuity and equivalence of `N` with the sup norm on `Fin d → ℝ`.
    obtain ⟨L, hL0, hL⟩ := norm_fun_le_mul_pi_norm h0 hsmul hadd
    have hN_lip : ∀ x y : Fin d → ℝ, |N x - N y| ≤ L * ‖x - y‖ := fun x y ↦ by
      rw [abs_le]
      constructor
      · have h1 := hadd x (y - x)
        rw [add_sub_cancel] at h1
        have h2 := hL (y - x)
        rw [norm_sub_rev] at h2
        linarith
      · have h1 := hadd y (x - y)
        rw [add_sub_cancel] at h1
        linarith [hL (x - y)]
    have hN_cont : Continuous N := by
      rw [Metric.continuous_iff]
      intro x ε hε
      refine ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
      rw [Real.dist_eq]
      calc |N y - N x| ≤ L * ‖y - x‖ := hN_lip y x
        _ = L * dist y x := by rw [dist_eq_norm]
        _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hy.le hL0
        _ < (L + 1) * (ε / (L + 1)) := by
            have : 0 < ε / (L + 1) := by positivity
            linarith
        _ = ε := mul_div_cancel₀ ε (by linarith)
    -- Lower bound on the unit sphere so the `N`-ball is bounded.
    let Ssph : Set (Fin d → ℝ) := Metric.sphere 0 1
    have hSsph_ne : Ssph.Nonempty := by
      refine ⟨Pi.single 0 1, ?_⟩
      simp [Ssph, Pi.norm_single]
    have hSsph_cpt : IsCompact Ssph := isCompact_sphere 0 1
    obtain ⟨u₀, hu₀S, hu₀min⟩ := hSsph_cpt.exists_isMinOn hSsph_ne hN_cont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := by
      intro h
      rw [h] at hu₀S
      simp [Ssph] at hu₀S
    have hm_pos : 0 < N u₀ := hpos u₀ hu₀_ne
    have hlower : ∀ x : Fin d → ℝ, N u₀ * ‖x‖ ≤ N x := by
      intro x
      rcases eq_or_ne x 0 with rfl | hx
      · simp [h0]
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hmem : (‖x‖⁻¹ • x) ∈ Ssph := by
          simp [Ssph, norm_smul, inv_mul_cancel₀ hnx.ne']
        have hmin : N u₀ ≤ N (‖x‖⁻¹ • x) := hu₀min hmem
        rw [hsmul, abs_of_pos (inv_pos.mpr hnx)] at hmin
        have hmul := mul_le_mul_of_nonneg_left hmin hnx.le
        rw [← mul_assoc, mul_inv_cancel₀ hnx.ne', one_mul] at hmul
        linarith
    -- Define the open ball `B = {u | N u < δ / 2}`.
    let B : Set (Fin d → ℝ) := {u | N u < δ / 2}
    have hB_open : IsOpen B := isOpen_lt hN_cont continuous_const
    have hB_meas : MeasurableSet B := hB_open.measurableSet
    have hB_zero : (0 : Fin d → ℝ) ∈ B := by simp [B, h0, hδ]
    have hB_pos : 0 < volume B := hB_open.measure_pos volume ⟨0, hB_zero⟩
    have hB_bdd : B ⊆ Metric.ball (0 : Fin d → ℝ) (δ / (2 * N u₀) + 1) := by
      intro u hu
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : N u₀ * ‖u‖ < δ / 2 := (hlower u).trans_lt hu
      have h2 : ‖u‖ < δ / (2 * N u₀) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      linarith
    have hB_ne_top : volume B ≠ ⊤ :=
      ne_of_lt ((measure_mono hB_bdd).trans_lt measure_ball_lt_top)
    -- Disjoint translates `c +ᵥ B` inside `(1 + 2 R / δ) • B`.
    have hdisj : Set.PairwiseDisjoint (C : Set (Fin d → ℝ)) (fun c ↦ c +ᵥ B) := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro z ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
      have hdiff : c₁ - c₂ = u₂ - u₁ := by
        simp only [vadd_eq_add] at hEq
        ext i
        have hi := congrFun hEq i
        simp only [Pi.add_apply] at hi
        simp only [Pi.sub_apply]
        linarith
      have hlt : N (c₁ - c₂) < δ := by
        rw [hdiff, sub_eq_add_neg]
        calc N (u₂ + -u₁) ≤ N u₂ + N (-u₁) := hadd _ _
          _ = N u₂ + N u₁ := by rw [hneg]
          _ < δ / 2 + δ / 2 := add_lt_add hu₂ hu₁
          _ = δ := add_halves δ
      exact (hCsep c₁ hc₁ c₂ hc₂ hne).not_ge hlt.le
    let ρ : ℝ := 1 + 2 * R / δ
    have hρ_pos : 0 < ρ := by positivity
    have hsub : (⋃ c ∈ C, c +ᵥ B) ⊆ ρ • B := by
      rintro z hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨c, hc, u, hu, rfl⟩ := hz
      refine ⟨ρ⁻¹ • (c + u), ?_, by simp [smul_smul, mul_inv_cancel₀ hρ_pos.ne']⟩
      change N (ρ⁻¹ • (c + u)) < δ / 2
      rw [hsmul, abs_of_pos (inv_pos.mpr hρ_pos)]
      have hcu : N (c + u) < R + δ / 2 :=
        (hadd c u).trans_lt (add_lt_add_of_le_of_lt (hA c (hCA hc)) hu)
      have hρ_eq : ρ * (δ / 2) = R + δ / 2 := by
        simp only [ρ]
        field_simp [hδ.ne']
        ring
      rw [inv_mul_lt_iff₀ hρ_pos, hρ_eq]
      exact hcu
    have hvol_union : volume (⋃ c ∈ C, c +ᵥ B) = (C.card : ENNReal) * volume B := by
      rw [measure_biUnion_finset hdisj (fun c _ ↦ hB_meas.const_vadd c)]
      simp [measure_vadd]
    have hvol_smul : volume (ρ • B) = ENNReal.ofReal (ρ ^ d) * volume B := by
      rw [Measure.addHaar_smul_of_nonneg volume hρ_pos.le B, Module.finrank_pi]
      simp [Fintype.card_fin]
    have hineq : (C.card : ENNReal) * volume B ≤ ENNReal.ofReal (ρ ^ d) * volume B := by
      rw [← hvol_union, ← hvol_smul]
      exact measure_mono hsub
    have hB_toReal_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hB_pos.ne' hB_ne_top
    have hineq_real : (C.card : ℝ) * (volume B).toReal ≤ (ρ ^ d) * (volume B).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_ne_top) hineq
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (pow_nonneg hρ_pos.le d)] at h
      exact h
    have hcard_real : (C.card : ℝ) ≤ ρ ^ d := le_of_mul_le_mul_right hineq_real hB_toReal_pos
    exact ⟨C, hCA, hcard_real, hcover⟩

end VolumePacking

/-! ### Absolute Logarithmic Heights and Rank-`r` Ball Cover -/

section HeightsAndCover

variable {K : Type*} [Field K] [NumberField K]

/-- Degree-normalized absolute logarithmic height of `z : K`. -/
noncomputable def absLogH (z : K) : ℝ :=
  Height.logHeight₁ z / (Module.finrank ℚ K : ℝ)

theorem absLogH_def (z : K) :
    absLogH z = Height.logHeight₁ z / (Module.finrank ℚ K : ℝ) := rfl

@[simp]
theorem absLogH_one : absLogH (1 : K) = 0 := by
  simp [absLogH_def]

theorem absLogH_inv (z : K) : absLogH z⁻¹ = absLogH z := by
  simp [absLogH_def, Height.logHeight₁_inv]

theorem log_normAbs_eq (v : Place K) (z : K) :
    Real.log (normAbs v z) = Real.log (normalizedAbsValue v z) / (Module.finrank ℚ K : ℝ) := by
  have hD : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hpow := congrArg Real.log (normAbs_pow_finrank v z)
  rw [Real.log_pow] at hpow
  rw [eq_div_iff hD, mul_comm, hpow]

theorem hasFiniteSupport_log_normAbs (z : K) :
    Function.HasFiniteSupport fun v : Place K ↦ Real.log (normAbs v z) := by
  refine (hasFiniteSupport_log_normalizedAbsValue z).subset fun v hv ↦ ?_
  simp only [Function.mem_support, ne_eq, log_normAbs_eq] at hv ⊢
  intro h
  exact hv (by simp [h])

theorem hasFiniteSupport_posLog_normAbs (z : K) :
    Function.HasFiniteSupport fun v : Place K ↦ max 0 (Real.log (normAbs v z)) :=
  (hasFiniteSupport_log_normAbs z).fun_comp (g := max 0) (max_self 0)

theorem finsum_log_normAbs (z : K) : ∑ᶠ v : Place K, Real.log (normAbs v z) = 0 := by
  simp_rw [log_normAbs_eq, div_eq_mul_inv]
  rw [← finsum_mul, finsum_log_normalizedAbsValue, zero_mul]

theorem absLogH_eq_finsum_posLog_normAbs (z : K) :
    absLogH z = ∑ᶠ v : Place K, max 0 (Real.log (normAbs v z)) := by
  have hD : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hterm (v : Place K) :
      max 0 (Real.log (normAbs v z)) =
        Real.posLog (normalizedAbsValue v z) * (Module.finrank ℚ K : ℝ)⁻¹ := by
    rw [log_normAbs_eq, Real.posLog_apply, div_eq_mul_inv,
      max_mul_of_nonneg _ _ (inv_nonneg.mpr hD.le), zero_mul]
  simp_rw [hterm]
  rw [← finsum_mul, ← logHeight₁_eq_finsum_posLog_normalizedAbsValue, absLogH_def,
    div_eq_mul_inv]

theorem absLogH_nonneg (z : K) : 0 ≤ absLogH z := by
  rw [absLogH_eq_finsum_posLog_normAbs]
  exact finsum_nonneg fun _ ↦ le_max_left _ _

theorem two_mul_absLogH_eq_finsum_abs_log_normAbs (z : K) :
    2 * absLogH z = ∑ᶠ v : Place K, |Real.log (normAbs v z)| := by
  have hD : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hterm (v : Place K) :
      |Real.log (normAbs v z)| =
        |Real.log (normalizedAbsValue v z)| * (Module.finrank ℚ K : ℝ)⁻¹ := by
    rw [log_normAbs_eq, div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hD)]
  simp_rw [hterm]
  rw [← finsum_mul, ← two_mul_logHeight₁_eq_finsum_abs_log_normalizedAbsValue,
    absLogH_def, div_eq_mul_inv]
  ring

theorem absLogH_mul_le (x y : K) : absLogH (x * y) ≤ absLogH x + absLogH y := by
  have hD : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  rw [absLogH_def, absLogH_def, absLogH_def, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hD.le

theorem absLogH_pow (x : K) (k : ℕ) : absLogH (x ^ k) = (k : ℝ) * absLogH x := by
  have hterm (v : Place K) :
      |Real.log (normAbs v (x ^ k))| = (k : ℝ) * |Real.log (normAbs v x)| := by
    rw [map_pow, Real.log_pow, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  have h2 : 2 * absLogH (x ^ k) = (k : ℝ) * (2 * absLogH x) := by
    rw [two_mul_absLogH_eq_finsum_abs_log_normAbs, two_mul_absLogH_eq_finsum_abs_log_normAbs]
    simp_rw [hterm]
    exact (mul_finsum _ _).symm
  linarith

theorem absLogH_zpow (x : K) (k : ℤ) : absLogH (x ^ k) = |(k : ℝ)| * absLogH x := by
  cases k with
  | ofNat m =>
    change absLogH (x ^ (m : ℤ)) = |((m : ℤ) : ℝ)| * absLogH x
    rw [zpow_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    exact absLogH_pow x m
  | negSucc m =>
    rw [zpow_negSucc, absLogH_inv, absLogH_pow]
    have hneg : ((Int.negSucc m : ℤ) : ℝ) = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hneg, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m + 1))]

/-- Coordinatewise symmetric absolute logarithmic height on `Fin n → Kˣ`. -/
noncomputable def symLogH {n : ℕ} (x : Fin n → Kˣ) : ℝ :=
  ∑ i : Fin n, absLogH (x i : K)

theorem symLogH_def {n : ℕ} (x : Fin n → Kˣ) :
    symLogH x = ∑ i : Fin n, absLogH (x i : K) := rfl

theorem symLogH_nonneg {n : ℕ} (x : Fin n → Kˣ) : 0 ≤ symLogH x :=
  Finset.sum_nonneg fun i _ ↦ absLogH_nonneg (x i : K)

@[simp]
theorem symLogH_one {n : ℕ} : symLogH (1 : Fin n → Kˣ) = 0 := by
  simp [symLogH_def]

theorem symLogH_inv {n : ℕ} (x : Fin n → Kˣ) : symLogH x⁻¹ = symLogH x := by
  simp only [symLogH_def, Pi.inv_apply, Units.val_inv_eq_inv_val]
  exact Finset.sum_congr rfl fun i _ ↦ absLogH_inv (x i : K)

theorem symLogH_mul_le {n : ℕ} (x y : Fin n → Kˣ) :
    symLogH (x * y) ≤ symLogH x + symLogH y := by
  simp only [symLogH_def, Pi.mul_apply, Units.val_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ absLogH_mul_le (x i : K) (y i : K)

theorem symLogH_pow {n : ℕ} (x : Fin n → Kˣ) (k : ℕ) :
    symLogH (x ^ k) = (k : ℝ) * symLogH x := by
  simp only [symLogH_def, Pi.pow_apply, Units.val_pow_eq_pow_val, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ absLogH_pow (x i : K) k

/-- Affine absolute logarithmic height `∑_v max(0, max_i log |y i|_v)` of a unit tuple. -/
noncomputable def affLogH {n : ℕ} (y : Fin n → Kˣ) : ℝ :=
  ∑ᶠ v : Place K, max 0 (⨆ i : Fin n, Real.log (normAbs v (y i : K)))

theorem affLogH_def {n : ℕ} (y : Fin n → Kˣ) :
    affLogH y = ∑ᶠ v : Place K, max 0 (⨆ i : Fin n, Real.log (normAbs v (y i : K))) := rfl

/-- Affine absolute multiplicative height `exp (affLogH y)` of a unit tuple. -/
noncomputable def affMulH {n : ℕ} (y : Fin n → Kˣ) : ℝ :=
  Real.exp (affLogH y)

theorem affMulH_def {n : ℕ} (y : Fin n → Kˣ) : affMulH y = Real.exp (affLogH y) := rfl

theorem hasFiniteSupport_max_iSup_log_normAbs {n : ℕ} (y : Fin n → Kˣ) :
    Function.HasFiniteSupport
      fun v : Place K ↦ max 0 (⨆ i : Fin n, Real.log (normAbs v (y i : K))) := by
  refine (Set.finite_iUnion fun i : Fin n ↦ hasFiniteSupport_log_normAbs (y i : K)).subset
    fun v hv ↦ ?_
  by_contra hnot
  simp only [Set.mem_iUnion, Function.mem_support, ne_eq, not_exists, not_not] at hnot
  have hzero : (⨆ i : Fin n, Real.log (normAbs v (y i : K))) = 0 := by
    simp only [hnot]
    by_cases hn : Nonempty (Fin n)
    · simp [ciSup_const]
    · simp
  exact hv (by simp [hzero])

theorem affLogH_nonneg {n : ℕ} (y : Fin n → Kˣ) : 0 ≤ affLogH y :=
  finsum_nonneg fun _ ↦ le_max_left _ _

theorem one_le_affMulH {n : ℕ} (y : Fin n → Kˣ) : 1 ≤ affMulH y :=
  Real.one_le_exp (affLogH_nonneg y)

theorem affMulH_pos {n : ℕ} (y : Fin n → Kˣ) : 0 < affMulH y :=
  Real.exp_pos _

theorem log_affMulH {n : ℕ} (y : Fin n → Kˣ) : Real.log (affMulH y) = affLogH y :=
  Real.log_exp _

theorem absLogH_le_affLogH {n : ℕ} (y : Fin n → Kˣ) (j : Fin n) :
    absLogH (y j : K) ≤ affLogH y := by
  rw [absLogH_eq_finsum_posLog_normAbs, affLogH_def]
  refine finsum_le_finsum (hasFiniteSupport_posLog_normAbs (y j : K))
    (hasFiniteSupport_max_iSup_log_normAbs y) fun v ↦ ?_
  exact max_le_max_left 0
    (le_ciSup (f := fun i : Fin n ↦ Real.log (normAbs v (y i : K)))
      (Set.finite_range _).bddAbove j)

theorem symLogH_le_mul_affLogH {n : ℕ} (y : Fin n → Kˣ) :
    symLogH y ≤ (n : ℝ) * affLogH y := by
  calc symLogH y = ∑ i : Fin n, absLogH (y i : K) := rfl
    _ ≤ ∑ _i : Fin n, affLogH y := Finset.sum_le_sum fun i _ ↦ absLogH_le_affLogH y i
    _ = (n : ℝ) * affLogH y := by simp

theorem affLogH_le_symLogH {n : ℕ} (y : Fin n → Kˣ) :
    affLogH y ≤ symLogH y := by
  classical
  let P : Finset (Place K) :=
    (hasFiniteSupport_max_iSup_log_normAbs y).toFinset ∪
      Finset.univ.biUnion fun i : Fin n ↦ (hasFiniteSupport_posLog_normAbs (y i : K)).toFinset
  rw [affLogH_def, symLogH_def]
  simp_rw [absLogH_eq_finsum_posLog_normAbs]
  rw [finsum_eq_sum_of_support_subset _ (s := P) (fun v hv ↦ Finset.mem_union_left _
    ((Set.Finite.mem_toFinset _).mpr hv))]
  have hsum_eq : (∑ i : Fin n, ∑ᶠ v : Place K, max 0 (Real.log (normAbs v (y i : K)))) =
      ∑ v ∈ P, ∑ i : Fin n, max 0 (Real.log (normAbs v (y i : K))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact finsum_eq_sum_of_support_subset _ (s := P) fun v hv ↦
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, (Set.Finite.mem_toFinset _).mpr hv⟩)
  rw [hsum_eq]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun i : Fin n ↦ Real.log (normAbs v (y i : K))
    have hsup : (⨆ i : Fin n, Real.log (normAbs v (y i : K))) =
        Real.log (normAbs v (y j : K)) :=
      le_antisymm (ciSup_le hj)
        (le_ciSup (f := fun i : Fin n ↦ Real.log (normAbs v (y i : K)))
          (Set.finite_range _).bddAbove j)
    rw [hsup]
    exact Finset.single_le_sum (f := fun i : Fin n ↦ max 0 (Real.log (normAbs v (y i : K))))
      (fun i _ ↦ le_max_left _ _) (Finset.mem_univ j)

/-- Log-place coordinate vector supported on a finite place set `P`. -/
noncomputable def logPlaceVec {n : ℕ} (P : Finset (Place K)) (x : Fin n → Kˣ) :
    Fin n × P → ℝ :=
  fun p ↦ Real.log (normAbs p.2.1 (x p.1 : K))

theorem logPlaceVec_def {n : ℕ} (P : Finset (Place K)) (x : Fin n → Kˣ) (p : Fin n × P) :
    logPlaceVec P x p = Real.log (normAbs p.2.1 (x p.1 : K)) := rfl

theorem logPlaceVec_mul {n : ℕ} (P : Finset (Place K)) (x y : Fin n → Kˣ) :
    logPlaceVec P (x * y) = logPlaceVec P x + logPlaceVec P y := by
  ext ⟨i, v, hv⟩
  simp only [logPlaceVec_def, Pi.mul_apply, Units.val_mul, map_mul, Pi.add_apply]
  exact Real.log_mul (normAbs_pos v (x i).ne_zero).ne' (normAbs_pos v (y i).ne_zero).ne'

theorem logPlaceVec_inv {n : ℕ} (P : Finset (Place K)) (x : Fin n → Kˣ) :
    logPlaceVec P x⁻¹ = -logPlaceVec P x := by
  ext ⟨i, v, hv⟩
  simp [logPlaceVec_def, map_inv₀, Real.log_inv]

theorem logPlaceVec_pow {n : ℕ} (P : Finset (Place K)) (x : Fin n → Kˣ) (k : ℕ) :
    logPlaceVec P (x ^ k) = (k : ℝ) • logPlaceVec P x := by
  ext ⟨i, v, hv⟩
  simp [logPlaceVec_def, map_pow, Real.log_pow]

/-- Every element in the division-group of `S` maps under `logPlaceVec P` into the real span of
`logPlaceVec P '' S`, and is supported inside `P` whenever `P` contains all places where `S` has
non-unit absolute value. -/
theorem logPlaceVec_mem_span_and_support {n : ℕ} {S : Finset (Fin n → Kˣ)}
    {P : Finset (Place K)}
    (hP : ∀ s ∈ S, ∀ i : Fin n, ∀ v : Place K, normAbs v (s i : K) ≠ 1 → v ∈ P)
    {x : Fin n → Kˣ} {k : ℕ} (hk : 0 < k)
    (hx : x ^ k ∈ Subgroup.closure (S : Set (Fin n → Kˣ))) :
    (∀ i : Fin n, ∀ v : Place K, normAbs v (x i : K) ≠ 1 → v ∈ P) ∧
      logPlaceVec P x ∈ Submodule.span ℝ (logPlaceVec P '' (S : Set (Fin n → Kˣ))) := by
  have hcl_supp : ∀ y ∈ Subgroup.closure (S : Set (Fin n → Kˣ)),
      ∀ i : Fin n, ∀ v : Place K, normAbs v (y i : K) ≠ 1 → v ∈ P := by
    intro y hy
    refine Subgroup.closure_induction (p := fun y _ ↦
        ∀ i : Fin n, ∀ v : Place K, normAbs v (y i : K) ≠ 1 → v ∈ P)
      (fun s hs ↦ hP s hs)
      (fun i v hv ↦ (hv (by simp)).elim)
      (fun a b _ _ ha hb i v hv ↦ ?_)
      (fun a _ ha i v hv ↦ ?_) hy
    · by_contra hvP
      have h1 : normAbs v (a i : K) = 1 := by_contra fun h ↦ hvP (ha i v h)
      have h2 : normAbs v (b i : K) = 1 := by_contra fun h ↦ hvP (hb i v h)
      exact hv (by simp [h1, h2])
    · exact ha i v fun h ↦ hv (by simp [h])
  have hcl_span : ∀ y ∈ Subgroup.closure (S : Set (Fin n → Kˣ)),
      logPlaceVec P y ∈ Submodule.span ℝ (logPlaceVec P '' (S : Set (Fin n → Kˣ))) := by
    intro y hy
    refine Subgroup.closure_induction (p := fun y _ ↦
        logPlaceVec P y ∈ Submodule.span ℝ (logPlaceVec P '' (S : Set (Fin n → Kˣ))))
      (fun s hs ↦ Submodule.subset_span ⟨s, hs, rfl⟩)
      (by
        have h0 : logPlaceVec P (1 : Fin n → Kˣ) = 0 := by ext ⟨i, v, hv⟩; simp [logPlaceVec_def]
        rw [h0]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb ↦ by rw [logPlaceVec_mul]; exact Submodule.add_mem _ ha hb)
      (fun a _ ha ↦ by rw [logPlaceVec_inv]; exact Submodule.neg_mem _ ha) hy
  constructor
  · intro i v hv
    refine hcl_supp (x ^ k) hx i v fun h1 ↦ hv ?_
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (normAbs_nonneg v (x i : K)) hk.ne').mp h1
  · have hxk := hcl_span (x ^ k) hx
    rw [logPlaceVec_pow] at hxk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hsmul := Submodule.smul_mem _ (k : ℝ)⁻¹ hxk
    rwa [smul_smul, inv_mul_cancel₀ hk_ne, one_smul] at hsmul

omit [NumberField K] in
/-- Given a finite set of vectors in a finite-dimensional real subspace `W` of `Fin n × P → ℝ`
bounded in `ℓ¹`-norm by `R`, cover them by at most `(1 + 2 * R / δ) ^ r` balls of radius `δ`. -/
theorem exists_finset_l1_cover_of_span {n r : ℕ} {P : Finset (Place K)}
    {Ggen : Finset (Fin n × P → ℝ)} (hG : Ggen.card ≤ r)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    {ι : Type*} (T : Finset ι) (f : ι → Fin n × P → ℝ)
    (hf_mem : ∀ x ∈ T, f x ∈ Submodule.span ℝ (Ggen : Set (Fin n × P → ℝ)))
    (hf_bdd : ∀ x ∈ T, ∑ p : Fin n × P, |f x p| ≤ R) :
    ∃ C ⊆ T, (C.card : ℝ) ≤ (1 + 2 * R / δ) ^ r ∧
      ∀ x ∈ T, ∃ c ∈ C, ∑ p : Fin n × P, |f x p - f c p| ≤ δ := by
  classical
  let W : Submodule ℝ (Fin n × P → ℝ) := Submodule.span ℝ (Ggen : Set (Fin n × P → ℝ))
  let d : ℕ := Module.finrank ℝ W
  have hd_le : d ≤ r := by
    have h1 : d ≤ (Ggen : Set (Fin n × P → ℝ)).toFinset.card :=
      finrank_span_le_card (R := ℝ) (Ggen : Set (Fin n × P → ℝ))
    have hto : (Ggen : Set (Fin n × P → ℝ)).toFinset = Ggen := by
      ext u
      simp
    rw [hto] at h1
    exact h1.trans hG
  let e : W ≃ₗ[ℝ] (Fin d → ℝ) := Module.finBasis ℝ W |>.equivFun
  let N : (Fin d → ℝ) → ℝ := fun u ↦ ∑ p : Fin n × P, |(e.symm u : Fin n × P → ℝ) p|
  have hN0 : N 0 = 0 := by simp [N]
  have hNpos : ∀ u, u ≠ 0 → 0 < N u := by
    intro u hu
    have hne : (e.symm u : Fin n × P → ℝ) ≠ 0 := by
      intro h0
      exact hu (e.symm.injective (Subtype.ext (by simpa using h0)))
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
    exact lt_of_lt_of_le (abs_pos.mpr hp)
      (Finset.single_le_sum (f := fun q : Fin n × P ↦ |(e.symm u : Fin n × P → ℝ) q|)
        (fun q _ ↦ abs_nonneg _) (Finset.mem_univ p))
  have hNsmul : ∀ (c : ℝ) (u : Fin d → ℝ), N (c • u) = |c| * N u := by
    intro c u
    simp only [N, map_smul, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
  have hNadd : ∀ u v, N (u + v) ≤ N u + N v := by
    intro u v
    simp only [N, map_add, Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ ↦ abs_add_le _ _
  let φ : ι → Fin d → ℝ := fun x ↦ if hx : x ∈ T then e ⟨f x, hf_mem x hx⟩ else 0
  let A : Finset (Fin d → ℝ) := T.image φ
  have hA : ∀ u ∈ A, N u ≤ R := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    have hEq : (e.symm (φ x) : Fin n × P → ℝ) = f x := by simp [φ, hx]
    simpa [N, hEq] using hf_bdd x hx
  obtain ⟨CA, hCA_sub, hCA_card, hCA_cov⟩ :=
    exists_finset_ball_cover N hN0 hNpos hNsmul hNadd hR hδ A hA
  have hpick : ∀ u ∈ CA, ∃ x ∈ T, φ x = u := fun u hu ↦ Finset.mem_image.mp (hCA_sub hu)
  by_cases hT : T.Nonempty
  · let C : Finset ι := CA.image fun u ↦ if hu : u ∈ CA then (hpick u hu).choose else hT.choose
    have hCT : C ⊆ T := by
      intro c hc
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
      simp only [hu, ↓reduceDIte]
      exact (hpick u hu).choose_spec.1
    have hCcard : (C.card : ℝ) ≤ (1 + 2 * R / δ) ^ r := by
      have h1 : (C.card : ℝ) ≤ (CA.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
      have hbase : 1 ≤ 1 + 2 * R / δ := by
        have : 0 ≤ 2 * R / δ := by positivity
        linarith
      exact h1.trans (hCA_card.trans (pow_le_pow_right₀ hbase hd_le))
    refine ⟨C, hCT, hCcard, fun x hx ↦ ?_⟩
    obtain ⟨u, huCA, hu_dist⟩ := hCA_cov (φ x) (Finset.mem_image_of_mem φ hx)
    let c := (hpick u huCA).choose
    have hcT : c ∈ T := (hpick u huCA).choose_spec.1
    have hcφ : φ c = u := (hpick u huCA).choose_spec.2
    have hcC : c ∈ C := Finset.mem_image.mpr ⟨u, huCA, by simp [c, huCA]⟩
    refine ⟨c, hcC, ?_⟩
    have hdiff : ∀ p, (e.symm (φ x - u) : Fin n × P → ℝ) p = f x p - f c p := by
      intro p
      have hsub : (e.symm (φ x - u) : Fin n × P → ℝ) = f x - f c := by
        rw [← hcφ, map_sub]
        simp [φ, hx, hcT]
      exact congrFun hsub p
    simpa only [N, hdiff] using hu_dist
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    subst hT
    have hbase : 0 ≤ (1 + 2 * R / δ) ^ r := by positivity
    exact ⟨∅, Finset.Subset.refl _, by simpa using hbase,
      fun x hx ↦ (Finset.notMem_empty x hx).elim⟩

/-- Rank-`r` `δ`-ball cover in `symLogH` for any finite subset of a division-group of rank at most
`r` inside `{x | symLogH x ≤ R}`. -/
theorem exists_ball_cover_rank_symLogH {n r : ℕ} {S : Finset (Fin n → Kˣ)} (hS : S.card ≤ r)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) {T : Finset (Fin n → Kˣ)}
    (hTrank : ∀ x ∈ T, ∃ k : ℕ, 0 < k ∧ x ^ k ∈ Subgroup.closure (S : Set (Fin n → Kˣ)))
    (hTbdd : ∀ x ∈ T, symLogH x ≤ R) :
    ∃ C ⊆ T, (C.card : ℝ) ≤ (1 + 2 * R / δ) ^ r ∧
      ∀ x ∈ T, ∃ c ∈ C, symLogH (x * c⁻¹) ≤ δ := by
  classical
  let P : Finset (Place K) :=
    S.biUnion fun s ↦ Finset.univ.biUnion fun i : Fin n ↦
      (hasFiniteMulSupport_normAbs (s i).ne_zero).toFinset
  have hP : ∀ s ∈ S, ∀ i : Fin n, ∀ v : Place K, normAbs v (s i : K) ≠ 1 → v ∈ P := by
    intro s hs i v hv
    simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨s, hs, i, ?_⟩
    exact (Set.Finite.mem_toFinset (hasFiniteMulSupport_normAbs (s i).ne_zero)).mpr hv
  have hsuppT : ∀ x ∈ T, ∀ i : Fin n, ∀ v : Place K, normAbs v (x i : K) ≠ 1 → v ∈ P := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := hTrank x hx
    exact (logPlaceVec_mem_span_and_support hP hk hxk).1
  have hsum_eq : ∀ y : Fin n → Kˣ,
      (∀ i : Fin n, ∀ v : Place K, normAbs v (y i : K) ≠ 1 → v ∈ P) →
      ∑ p : Fin n × P, |logPlaceVec P y p| = 2 * symLogH y := by
    intro y hy
    rw [Fintype.sum_prod_type, symLogH_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [two_mul_absLogH_eq_finsum_abs_log_normAbs,
      finsum_eq_sum_of_support_subset _ (s := P)]
    · simp_rw [logPlaceVec_def]
      exact Finset.sum_coe_sort P fun v ↦ |Real.log (normAbs v (y i : K))|
    · intro v hv
      simp only [Function.mem_support, ne_eq, abs_eq_zero] at hv
      exact hy i v fun h1 ↦ hv (by simp [h1])
  let Ggen : Finset (Fin n × P → ℝ) := S.image (logPlaceVec P)
  have hG : Ggen.card ≤ r := Finset.card_image_le.trans hS
  have hf_mem : ∀ x ∈ T, logPlaceVec P x ∈ Submodule.span ℝ (Ggen : Set (Fin n × P → ℝ)) := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := hTrank x hx
    have h := (logPlaceVec_mem_span_and_support hP hk hxk).2
    simpa [Ggen, Finset.coe_image] using h
  have hf_bdd : ∀ x ∈ T, ∑ p : Fin n × P, |logPlaceVec P x p| ≤ 2 * R := by
    intro x hx
    rw [hsum_eq x (hsuppT x hx)]
    linarith [hTbdd x hx]
  obtain ⟨C, hCT, hCcard, hCcov⟩ :=
    exists_finset_l1_cover_of_span hG (by positivity : 0 ≤ 2 * R) (by positivity : 0 < 2 * δ)
      T (logPlaceVec P) hf_mem hf_bdd
  have hrad : 1 + 2 * (2 * R) / (2 * δ) = 1 + 2 * R / δ := by field_simp [hδ.ne']
  rw [hrad] at hCcard
  refine ⟨C, hCT, hCcard, fun x hx ↦ ?_⟩
  obtain ⟨c, hcC, hdist⟩ := hCcov x hx
  refine ⟨c, hcC, ?_⟩
  have hsupp_xc : ∀ i : Fin n, ∀ v : Place K, normAbs v ((x * c⁻¹) i : K) ≠ 1 → v ∈ P := by
    intro i v hv
    by_contra hvP
    have h1 : normAbs v (x i : K) = 1 := by_contra fun h ↦ hvP (hsuppT x hx i v h)
    have h2 : normAbs v (c i : K) = 1 := by_contra fun h ↦ hvP (hsuppT c (hCT hcC) i v h)
    exact hv (by simp [h1, h2])
  have hsub : logPlaceVec P (x * c⁻¹) = logPlaceVec P x - logPlaceVec P c := by
    rw [logPlaceVec_mul, logPlaceVec_inv, sub_eq_add_neg]
  have h2 : 2 * symLogH (x * c⁻¹) ≤ 2 * δ := by
    rw [← hsum_eq (x * c⁻¹) hsupp_xc, hsub]
    exact hdist
  linarith

end HeightsAndCover

end TauCeti

