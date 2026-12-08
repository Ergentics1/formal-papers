module

public import PaperLib.Computability.EffectiveAlgebra.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Effective Multivariate Polynomial Rings over Finite Variable Sets

Canonical recursive `Primcodable` encoding of multivariate polynomial rings `MvPolynomial (Fin n) R`
by recursion on `n : ℕ`—transporting across `MvPolynomial.isEmptyRingEquiv R (Fin 0)` at `n = 0`
and iterating `Polynomial.instPrimcodable` across `MvPolynomial.finSuccEquiv R n` at `n + 1`—
together with primitive recursiveness of the structural equivalences and constructors `C` and `X`,
computable coefficient mapping, computable semiring, module, and ring structures, computable
multivariate evaluation `MvPolynomial.eval` / `eval₂` / `rename`, computable zero-testing and
computably enumerable (and finite-coefficient decidable) multivariate solvability, and concrete
witnesses over `ℤ` and `ZMod 2`.

## Main declarations

- Canonical recursive encoding & structural equivalences: `MvPolynomial.instPrimcodableFin`,
  `MvPolynomial.encode_fin_zero`, `MvPolynomial.encode_fin_succ`,
  `MvPolynomial.primrec_isEmptyRingEquiv`, `MvPolynomial.computable_isEmptyRingEquiv`,
  `MvPolynomial.primrec_isEmptyRingEquiv_symm`, `MvPolynomial.computable_isEmptyRingEquiv_symm`,
  `MvPolynomial.primrec_finSuccEquiv`, `MvPolynomial.computable_finSuccEquiv`,
  `MvPolynomial.primrec_finSuccEquiv_symm`, `MvPolynomial.computable_finSuccEquiv_symm`.
- Primitive recursive constructors & computable pushforward: `MvPolynomial.primrec_C_fin`,
  `MvPolynomial.computable_C_fin`, `MvPolynomial.primrec_X_fin`, `MvPolynomial.computable_X_fin`,
  `MvPolynomial.computable_map_fin`.
- Computable algebraic instances: `MvPolynomial.instIsComputableSemiringFin`,
  `MvPolynomial.instIsComputableSMulFin`, `MvPolynomial.instIsComputableModuleFin`,
  `MvPolynomial.instIsComputableRingFin`.
- Evaluation, solvability predicates, & witnesses: `MvPolynomial.computable₂_eval_fin`,
  `MvPolynomial.computable₂_eval₂_fin`, `MvPolynomial.computable_rename_fin`,
  `MvPolynomial.computablePred_eval_fin_eq_zero`, `MvPolynomial.rePred_exists_eval_fin_eq_zero`,
  `MvPolynomial.computablePred_exists_eval_fin_eq_zero_of_finite`,
  `MvPolynomial.exists_isSolvable_fin_two_int`,
  `MvPolynomial.exists_not_isSolvable_fin_one_zmod_two`.
-/

@[expose] public section

open Encodable

namespace MvPolynomial

/-! ### Canonical recursive `Primcodable` encoding on `MvPolynomial (Fin n) R` -/

section Encoding

/-- Canonical recursive `Primcodable` instance on `MvPolynomial (Fin n) R`: transported from `R`
across `isEmptyRingEquiv R (Fin 0)` at `n = 0`, and iterated from
`Polynomial (MvPolynomial (Fin n) R)` across `finSuccEquiv R n` at `n + 1`. -/
noncomputable instance instPrimcodableFin {R : Type*} [CommSemiring R] [Primcodable R] :
    ∀ n : ℕ, Primcodable (MvPolynomial (Fin n) R) :=
  Nat.rec
    (Primcodable.ofEquiv R (isEmptyRingEquiv R (Fin 0)).toEquiv)
    (fun n inst_n ↦
      @Primcodable.ofEquiv (Polynomial (MvPolynomial (Fin n) R)) (MvPolynomial (Fin (n + 1)) R)
        (@Polynomial.instPrimcodable _ _ inst_n) (finSuccEquiv R n).toEquiv)

/-- In zero variables, `encode P` equals `encode (isEmptyRingEquiv R (Fin 0) P)`. -/
@[grind =] theorem encode_fin_zero {R : Type*} [CommSemiring R] [Primcodable R]
    (P : MvPolynomial (Fin 0) R) : encode P = encode (isEmptyRingEquiv R (Fin 0) P) := by rfl

/-- In `n + 1` variables, `encode P` equals `encode (finSuccEquiv R n P)`. -/
@[grind =] theorem encode_fin_succ {R : Type*} [CommSemiring R] [Primcodable R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) : encode P = encode (finSuccEquiv R n P) := by rfl

/-- The constant-polynomial equivalence `isEmptyRingEquiv R (Fin 0)` is primitive recursive. -/
theorem primrec_isEmptyRingEquiv {R : Type*} [CommSemiring R] [Primcodable R] :
    Primrec (isEmptyRingEquiv R (Fin 0)) :=
  (Primrec.of_equiv (e := (isEmptyRingEquiv R (Fin 0)).toEquiv)).of_eq fun _ ↦ rfl

/-- The constant-polynomial equivalence `isEmptyRingEquiv R (Fin 0)` is computable. -/
theorem computable_isEmptyRingEquiv {R : Type*} [CommSemiring R] [Primcodable R] :
    Computable (isEmptyRingEquiv R (Fin 0)) :=
  primrec_isEmptyRingEquiv.to_comp

/-- The inverse equivalence `(isEmptyRingEquiv R (Fin 0)).symm` is primitive recursive. -/
theorem primrec_isEmptyRingEquiv_symm {R : Type*} [CommSemiring R] [Primcodable R] :
    Primrec (isEmptyRingEquiv R (Fin 0)).symm :=
  (Primrec.of_equiv_symm (e := (isEmptyRingEquiv R (Fin 0)).toEquiv)).of_eq fun _ ↦ rfl

/-- The inverse equivalence `(isEmptyRingEquiv R (Fin 0)).symm` is computable. -/
theorem computable_isEmptyRingEquiv_symm {R : Type*} [CommSemiring R] [Primcodable R] :
    Computable (isEmptyRingEquiv R (Fin 0)).symm :=
  primrec_isEmptyRingEquiv_symm.to_comp

/-- The recursive splitting isomorphism `finSuccEquiv R n` is primitive recursive. -/
theorem primrec_finSuccEquiv {R : Type*} [CommSemiring R] [Primcodable R] (n : ℕ) :
    Primrec (finSuccEquiv R n) :=
  (Primrec.of_equiv (e := (finSuccEquiv R n).toEquiv)).of_eq fun _ ↦ rfl

/-- The recursive splitting isomorphism `finSuccEquiv R n` is computable. -/
theorem computable_finSuccEquiv {R : Type*} [CommSemiring R] [Primcodable R] (n : ℕ) :
    Computable (finSuccEquiv R n) :=
  (primrec_finSuccEquiv n).to_comp

/-- The inverse recursive splitting isomorphism `(finSuccEquiv R n).symm` is primitive recursive. -/
theorem primrec_finSuccEquiv_symm {R : Type*} [CommSemiring R] [Primcodable R] (n : ℕ) :
    Primrec (finSuccEquiv R n).symm :=
  (Primrec.of_equiv_symm (e := (finSuccEquiv R n).toEquiv)).of_eq fun _ ↦ rfl

/-- The inverse recursive splitting isomorphism `(finSuccEquiv R n).symm` is computable. -/
theorem computable_finSuccEquiv_symm {R : Type*} [CommSemiring R] [Primcodable R] (n : ℕ) :
    Computable (finSuccEquiv R n).symm :=
  (primrec_finSuccEquiv_symm n).to_comp

end Encoding

/-! ### Primitive recursive constructors and computable coefficient maps -/

section ConstructorsAndMaps

private lemma finSuccEquiv_symm_C_C {R : Type*} [CommSemiring R] (n : ℕ) (r : R) :
    (finSuccEquiv R n).symm (Polynomial.C (C r)) = C r :=
  DFunLike.congr_fun (finSuccEquiv_comp_C_eq_C (R := R) n) r

/-- Constant polynomial embedding `MvPolynomial.C : R → MvPolynomial (Fin n) R` is primitive
recursive. -/
theorem primrec_C_fin {R : Type*} [CommSemiring R] [Primcodable R] (n : ℕ) :
    Primrec (MvPolynomial.C : R → MvPolynomial (Fin n) R) := by
  induction n with
  | zero =>
    exact primrec_isEmptyRingEquiv_symm.of_eq fun r ↦ isEmptyRingEquiv_symm_apply R (Fin 0) r
  | succ n ih =>
    exact ((primrec_finSuccEquiv_symm n).comp (Polynomial.primrec_C.comp ih)).of_eq fun r ↦
      finSuccEquiv_symm_C_C n r

/-- Constant polynomial embedding `MvPolynomial.C : R → MvPolynomial (Fin n) R` is computable. -/
theorem computable_C_fin {R : Type*} [CommSemiring R] [Primcodable R] (n : ℕ) :
    Computable (MvPolynomial.C : R → MvPolynomial (Fin n) R) :=
  (primrec_C_fin n).to_comp

/-- Variable inclusion `MvPolynomial.X : Fin n → MvPolynomial (Fin n) R` is primitive recursive. -/
theorem primrec_X_fin {R : Type*} [CommSemiring R] [Primcodable R] (n : ℕ) :
    Primrec (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) :=
  Primrec.dom_finite _

/-- Variable inclusion `MvPolynomial.X : Fin n → MvPolynomial (Fin n) R` is computable. -/
theorem computable_X_fin {R : Type*} [CommSemiring R] [Primcodable R] (n : ℕ) :
    Computable (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) :=
  (primrec_X_fin n).to_comp

private lemma isEmptyRingEquiv_symm_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (P : MvPolynomial (Fin 0) R) :
    (isEmptyRingEquiv S (Fin 0)).symm (φ (isEmptyRingEquiv R (Fin 0) P)) =
      MvPolynomial.map φ P := by
  have h :
      ((isEmptyRingEquiv S (Fin 0)).symm.toRingHom.comp
        (φ.comp (isEmptyRingEquiv R (Fin 0)).toRingHom)) = MvPolynomial.map φ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; exact Fin.elim0 i
  exact DFunLike.congr_fun h P

private lemma finSuccEquiv_symm_map_finSuccEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (n : ℕ) (φ : R →+* S) (P : MvPolynomial (Fin (n + 1)) R) :
    (finSuccEquiv S n).symm
      (Polynomial.map (MvPolynomial.map φ : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) S)
        (finSuccEquiv R n P)) = MvPolynomial.map φ P := by
  have h :
      ((finSuccEquiv S n).symm.toRingEquiv.toRingHom.comp
        ((Polynomial.mapRingHom
          (MvPolynomial.map φ : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) S)).comp
          (finSuccEquiv R n).toRingEquiv.toRingHom)) = MvPolynomial.map φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hC : finSuccEquiv R n (C r) = Polynomial.C (C r) := by
        simp [finSuccEquiv_apply]
      simp [hC, finSuccEquiv_symm_C_C]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change (finSuccEquiv S n).symm
            (Polynomial.map (MvPolynomial.map φ) (finSuccEquiv R n (X 0))) = map φ (X 0)
        rw [finSuccEquiv_X_zero, Polynomial.map_X, map_X,
          ← finSuccEquiv_X_zero (R := S) (n := n), AlgEquiv.symm_apply_apply]
      · change (finSuccEquiv S n).symm
            (Polynomial.map (MvPolynomial.map φ) (finSuccEquiv R n (X j.succ))) = map φ (X j.succ)
        rw [finSuccEquiv_X_succ, Polynomial.map_C]
        simp only [map_X]
        rw [← finSuccEquiv_X_succ (R := S) (n := n), AlgEquiv.symm_apply_apply]
  exact DFunLike.congr_fun h P

/-- Mapping coefficients along any computable semiring homomorphism `φ : R →+* S` induces a
computable ring homomorphism
`MvPolynomial.map φ : MvPolynomial (Fin n) R → MvPolynomial (Fin n) S`. -/
theorem computable_map_fin {R S : Type*} [CommSemiring R] [Primcodable R]
    [CommSemiring S] [Primcodable S] (n : ℕ) {φ : R →+* S} (hφ : Computable φ) :
    Computable (MvPolynomial.map φ : MvPolynomial (Fin n) R → MvPolynomial (Fin n) S) := by
  induction n with
  | zero =>
    exact (computable_isEmptyRingEquiv_symm.comp
      (hφ.comp computable_isEmptyRingEquiv)).of_eq (isEmptyRingEquiv_symm_map φ)
  | succ n ih =>
    exact ((computable_finSuccEquiv_symm n).comp
      ((Polynomial.computable_map ih).comp (computable_finSuccEquiv n))).of_eq
      (finSuccEquiv_symm_map_finSuccEquiv n φ)

end ConstructorsAndMaps

/-! ### Computable semiring, module, and ring structures -/

section ComputableSemiring

/-- `MvPolynomial (Fin n) R` is a computable semiring over any computable commutative semiring
`R`. -/
noncomputable instance instIsComputableSemiringFin {R : Type*} [CommSemiring R] [Primcodable R]
    [IsComputableSemiring R] : ∀ n : ℕ, IsComputableSemiring (MvPolynomial (Fin n) R) :=
  Nat.rec
    (RingEquiv.isComputableSemiring (isEmptyRingEquiv R (Fin 0)).symm
      computable_isEmptyRingEquiv_symm)
    (fun n inst_n ↦
      @RingEquiv.isComputableSemiring _ _
        (@Polynomial.instPrimcodable _ _ (instPrimcodableFin n))
        (instPrimcodableFin (n + 1)) _ _
        (@Polynomial.instIsComputableSemiring _ _ (instPrimcodableFin n) inst_n)
        (finSuccEquiv R n).toRingEquiv.symm
        ((computable_finSuccEquiv_symm n).of_eq fun _ ↦ rfl))

/-- Scalar multiplication `R → MvPolynomial (Fin n) R → MvPolynomial (Fin n) R` is computable over
any computable commutative semiring `R`. -/
instance instIsComputableSMulFin {R : Type*} [CommSemiring R] [Primcodable R]
    [IsComputableSemiring R] (n : ℕ) : IsComputableSMul R (MvPolynomial (Fin n) R) where
  computable_smul := Computable₂.mk <|
    (((computable_C_fin n).comp (Computable.fst (α := R) (β := MvPolynomial (Fin n) R))).mul
      Computable.snd).of_eq fun p ↦ (smul_eq_C_mul p.2 p.1).symm

/-- `MvPolynomial (Fin n) R` is a computable left `R`-module over any computable commutative
semiring `R`. -/
instance instIsComputableModuleFin {R : Type*} [CommSemiring R] [Primcodable R]
    [IsComputableSemiring R] (n : ℕ) : IsComputableModule R (MvPolynomial (Fin n) R) :=
  isComputableModule_iff.mpr ⟨inferInstance, inferInstance, inferInstance⟩

end ComputableSemiring

section ComputableRing

/-- `MvPolynomial (Fin n) R` is a computable ring over any computable commutative ring `R`. -/
noncomputable instance instIsComputableRingFin {R : Type*} [CommRing R] [Primcodable R]
    [IsComputableRing R] : ∀ n : ℕ, IsComputableRing (MvPolynomial (Fin n) R) :=
  Nat.rec
    (RingEquiv.isComputableRing (isEmptyRingEquiv R (Fin 0)).symm
      computable_isEmptyRingEquiv_symm)
    (fun n inst_n ↦
      @RingEquiv.isComputableRing _ _
        (@Polynomial.instPrimcodable _ _ (instPrimcodableFin n))
        (instPrimcodableFin (n + 1)) _ _
        (@Polynomial.instIsComputableRing _ _ (instPrimcodableFin n) inst_n)
        (finSuccEquiv R n).toRingEquiv.symm
        ((computable_finSuccEquiv_symm n).of_eq fun _ ↦ rfl))

end ComputableRing

/-! ### Computable evaluation, solvability predicates, and concrete witnesses -/

section EvaluationAndSolvability

private lemma eval_fin_zero {R : Type*} [CommSemiring R] (x : Fin 0 → R)
    (P : MvPolynomial (Fin 0) R) : eval x P = isEmptyRingEquiv R (Fin 0) P := by
  have h : (eval x : MvPolynomial (Fin 0) R →+* R) = (isEmptyRingEquiv R (Fin 0)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; exact Fin.elim0 i
  exact DFunLike.congr_fun h P

private lemma eval_fin_succ {R : Type*} [CommSemiring R] {n : ℕ} (x : Fin (n + 1) → R)
    (P : MvPolynomial (Fin (n + 1)) R) :
    eval x P = eval (x ∘ Fin.succ) (Polynomial.eval (C (x 0)) (finSuccEquiv R n P)) := by
  have h :
      (eval x : MvPolynomial (Fin (n + 1)) R →+* R) =
        (eval (x ∘ Fin.succ) : MvPolynomial (Fin n) R →+* R).comp
          ((Polynomial.evalRingHom (C (x 0))).comp (finSuccEquiv R n).toRingEquiv.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hC : finSuccEquiv R n (C r) = Polynomial.C (C r) := by
        simp [finSuccEquiv_apply]
      simp [hC]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  exact DFunLike.congr_fun h P

/-- Multivariate polynomial evaluation
`fun x P ↦ MvPolynomial.eval x P : (Fin n → R) → MvPolynomial (Fin n) R → R`
is computable over any computable commutative semiring `R`. -/
theorem computable₂_eval_fin {R : Type*} [CommSemiring R] [Primcodable R]
    [IsComputableSemiring R] (n : ℕ) :
    Computable₂ (fun (x : Fin n → R) (P : MvPolynomial (Fin n) R) ↦ eval x P) := by
  induction n with
  | zero =>
    exact Computable₂.mk <| (computable_isEmptyRingEquiv.comp Computable.snd).of_eq fun ⟨x, P⟩ ↦
      (eval_fin_zero x P).symm
  | succ n ih =>
    have hx0 :
        Computable fun p : (Fin (n + 1) → R) × MvPolynomial (Fin (n + 1)) R ↦ C (p.1 0) :=
      (computable_C_fin n).comp
        (Primrec.fin_app.to_comp.comp Computable.fst (Computable.const (0 : Fin (n + 1))))
    have hfin :
        Computable fun p : (Fin (n + 1) → R) × MvPolynomial (Fin (n + 1)) R ↦
          finSuccEquiv R n p.2 :=
      (computable_finSuccEquiv n).comp Computable.snd
    have hpoly :
        Computable fun p : (Fin (n + 1) → R) × MvPolynomial (Fin (n + 1)) R ↦
          Polynomial.eval (C (p.1 0)) (finSuccEquiv R n p.2) :=
      Polynomial.computable₂_eval.comp hx0 hfin
    have hsucc : Computable fun x : Fin (n + 1) → R ↦ x ∘ Fin.succ :=
      (Primrec.fin_curry (f := fun (x : Fin (n + 1) → R) (i : Fin n) ↦ x i.succ)).mpr
        (Primrec.fin_app.comp Primrec.fst (Primrec.fin_succ.comp Primrec.snd)) |>.to_comp
    exact Computable₂.mk <| (ih.comp (hsucc.comp Computable.fst) hpoly).of_eq fun ⟨x, P⟩ ↦
      (eval_fin_succ x P).symm

/-- Generalized multivariate evaluation `fun x P ↦ MvPolynomial.eval₂ φ x P` is computable along
any computable semiring homomorphism `φ : R →+* S` into a computable commutative semiring `S`. -/
theorem computable₂_eval₂_fin {R S : Type*} [CommSemiring R] [Primcodable R]
    [CommSemiring S] [Primcodable S] [IsComputableSemiring S] (n : ℕ)
    {φ : R →+* S} (hφ : Computable φ) :
    Computable₂ (fun (x : Fin n → S) (P : MvPolynomial (Fin n) R) ↦ eval₂ φ x P) :=
  Computable₂.mk <|
    ((computable₂_eval_fin n).comp Computable.fst
      ((computable_map_fin n hφ).comp Computable.snd)).of_eq fun ⟨x, P⟩ ↦
      eval_map φ x P

/-- Variable renaming `MvPolynomial.rename f : MvPolynomial (Fin m) R → MvPolynomial (Fin n) R`
along any index map `f : Fin m → Fin n` is computable over any computable commutative semiring
`R`. -/
theorem computable_rename_fin {R : Type*} [CommSemiring R] [Primcodable R]
    [IsComputableSemiring R] {m n : ℕ} (f : Fin m → Fin n) :
    Computable (MvPolynomial.rename f : MvPolynomial (Fin m) R → MvPolynomial (Fin n) R) :=
  ((computable₂_eval₂_fin m (computable_C_fin n)).comp
    (Computable.const (MvPolynomial.X ∘ f)) Computable.id).of_eq fun P ↦ by
      simp [rename_eq_aeval, aeval_def, MvPolynomial.algebraMap_eq]

/-- Vanishing `MvPolynomial.eval x P = 0` is a computable predicate on
`(Fin n → R) × MvPolynomial (Fin n) R` over any computable commutative semiring `R`. -/
theorem computablePred_eval_fin_eq_zero {R : Type*} [CommSemiring R] [Primcodable R]
    [IsComputableSemiring R] (n : ℕ) :
    ComputablePred fun p : (Fin n → R) × MvPolynomial (Fin n) R ↦ eval p.1 p.2 = 0 :=
  (computable₂_eval_fin n).computablePred_eq (Computable.const 0)

/-- Existence of a solution `∃ x : Fin n → R, eval x P = 0` is a computably enumerable predicate
on `MvPolynomial (Fin n) R` over any computable commutative semiring `R`. -/
theorem rePred_exists_eval_fin_eq_zero {R : Type*} [CommSemiring R] [Primcodable R]
    [IsComputableSemiring R] (n : ℕ) :
    REPred fun P : MvPolynomial (Fin n) R ↦ ∃ x : Fin n → R, eval x P = 0 :=
  PaperLib.REPred.exists_primcodable
    (((computable₂_eval_fin n).comp Computable.snd Computable.fst).computablePred_eq
      (Computable.const 0)).to_re

/-- Over any finite computable commutative semiring `R`, solvability
`∃ x : Fin n → R, eval x P = 0` is a computable predicate on `MvPolynomial (Fin n) R`. -/
theorem computablePred_exists_eval_fin_eq_zero_of_finite {R : Type*} [CommSemiring R]
    [Primcodable R] [IsComputableSemiring R] [Finite R] (n : ℕ) :
    ComputablePred fun P : MvPolynomial (Fin n) R ↦ ∃ x : Fin n → R, eval x P = 0 := by
  classical
  let _ : Fintype (Fin n → R) := Fintype.ofFinite (Fin n → R)
  exact (PaperLib.ComputablePred.exists_mem_list (Computable.const Finset.univ.toList)
    (((computable₂_eval_fin n).comp Computable.snd Computable.fst).computablePred_eq
      (Computable.const 0))).of_eq fun _ ↦ by simp

/-- Positive witness: `X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) ℤ` is nonzero and has a zero in
`Fin 2 → ℤ`. -/
theorem exists_isSolvable_fin_two_int :
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ ∃ x : Fin 2 → ℤ, eval x P = 0 := by
  refine ⟨X 0 ^ 2 - X 1, ?_, ![2, 4], ?_⟩
  · intro h
    have hev := congrArg (eval ![1, 0]) h
    norm_num at hev
  · norm_num

/-- Negative witness: `X 0 ^ 2 + X 0 + 1 : MvPolynomial (Fin 1) (ZMod 2)` has no zero in
`Fin 1 → ZMod 2`. -/
theorem exists_not_isSolvable_fin_one_zmod_two :
    ∃ P : MvPolynomial (Fin 1) (ZMod 2), ¬ ∃ x : Fin 1 → ZMod 2, eval x P = 0 := by
  refine ⟨X 0 ^ 2 + X 0 + 1, ?_⟩
  rintro ⟨x, hx⟩
  simp only [map_add, map_pow, eval_X, map_one] at hx
  have hx0 : x 0 = 0 ∨ x 0 = 1 := by
    have hlt : (x 0).val < 2 := ZMod.val_lt (x 0)
    have h01 : (x 0).val = 0 ∨ (x 0).val = 1 := by omega
    rcases h01 with h | h
    · left; rw [← ZMod.natCast_zmod_val (x 0), h]; rfl
    · right; rw [← ZMod.natCast_zmod_val (x 0), h]; rfl
  rcases hx0 with h | h <;> (rw [h] at hx; revert hx; decide)

end EvaluationAndSolvability

end MvPolynomial

end
