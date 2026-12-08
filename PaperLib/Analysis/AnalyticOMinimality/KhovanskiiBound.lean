/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Connected.Basic
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Exponential Polynomial Calculus and Base Case of Khovanskii's Bound

Develops the smooth calculus of real exponential polynomials (`Real.evalExpPoly`, formal partial
derivatives `Real.partialExpPoly`, Jacobian matrices `Real.expJacobian`) and establishes the
`r = 0` polynomial base case of Khovanskii's uniform finiteness bound on nonsingular zeros via
cylindrical algebraic decomposition (`Real.exists_khovanskii_bound_zero`).

The inductive `r ≤ n` nonsingular fewnomial bound (`Real.exists_khovanskii_nonsingular_bound`)
and the uniform connected-component bound for regular exponential-polynomial 1-manifolds
(`Real.exists_khovanskii_component_bound`) are established in
`PaperLib.Analysis.AnalyticOMinimality.KhovanskiiInduction`.

## Main declarations

* `Real.evalExpPoly`: evaluation of a polynomial in `(x₀, …, xₙ₋₁, exp x₀, …, exp xᵣ₋₁)`.
* `Real.partialExpPoly`: formal partial derivative preserving exponential polynomials.
* `Real.expJacobian`: Jacobian matrix of a system of exponential polynomials.
* `Real.contDiff_evalExpPoly`, `Real.hasFDerivAt_evalExpPoly`, `Real.hasFDerivAt_evalExpPoly_pi`:
  smoothness and Fréchet differentiability of exponential polynomials and systems.
* `Real.exists_khovanskii_bound_zero`: base case `r = 0` uniform bound `K(n, d)` on the number of
  nonsingular zeros of an `n × n` polynomial system of total degree at most `d`.
-/

@[expose] public section

namespace Real

open Filter Metric MvPolynomial Set Topology
open scoped ContDiff Matrix

/-! ### Section 1: Exponential Polynomials and Formal Partial Derivatives -/

/-- Evaluation of an exponential polynomial `P ∈ ℝ[X₀, …, Xₙ₋₁, E₀, …, Eᵣ₋₁]` at `x : Fin n → ℝ`,
sending `Sum.inl i ↦ x i` and `Sum.inr j ↦ Real.exp (x ⟨j.1, lt_of_lt_of_le j.2 hr⟩)`. -/
noncomputable def evalExpPoly {n r : ℕ} (hr : r ≤ n)
    (P : MvPolynomial (Fin n ⊕ Fin r) ℝ) (x : Fin n → ℝ) : ℝ :=
  MvPolynomial.eval (Sum.elim x (fun j : Fin r ↦ Real.exp (x ⟨j.1, lt_of_lt_of_le j.2 hr⟩))) P

/-- Defining equation of `Real.evalExpPoly`. -/
lemma evalExpPoly_def {n r : ℕ} (hr : r ≤ n)
    (P : MvPolynomial (Fin n ⊕ Fin r) ℝ) (x : Fin n → ℝ) :
    evalExpPoly hr P x =
      MvPolynomial.eval
        (Sum.elim x (fun j : Fin r ↦ Real.exp (x ⟨j.1, lt_of_lt_of_le j.2 hr⟩))) P :=
  rfl

/-- Formal partial derivative of an exponential polynomial with respect to coordinate `j : Fin n`,
incorporating `∂(exp xⱼ)/∂xⱼ = exp xⱼ` whenever `j.1 < r`. -/
noncomputable def partialExpPoly {n r : ℕ} (j : Fin n)
    (P : MvPolynomial (Fin n ⊕ Fin r) ℝ) : MvPolynomial (Fin n ⊕ Fin r) ℝ :=
  MvPolynomial.pderiv (Sum.inl j) P +
    if hj : j.1 < r then
      MvPolynomial.X (Sum.inr ⟨j.1, hj⟩) * MvPolynomial.pderiv (Sum.inr ⟨j.1, hj⟩) P
    else 0

/-- Defining equation of `Real.partialExpPoly`. -/
lemma partialExpPoly_def {n r : ℕ} (j : Fin n) (P : MvPolynomial (Fin n ⊕ Fin r) ℝ) :
    partialExpPoly j P =
      MvPolynomial.pderiv (Sum.inl j) P +
        if hj : j.1 < r then
          MvPolynomial.X (Sum.inr ⟨j.1, hj⟩) * MvPolynomial.pderiv (Sum.inr ⟨j.1, hj⟩) P
        else 0 :=
  rfl

/-- Jacobian matrix of an `m`-tuple of exponential polynomials in `n` variables. -/
noncomputable def expJacobian {m n r : ℕ} (hr : r ≤ n)
    (P : Fin m → MvPolynomial (Fin n ⊕ Fin r) ℝ) (x : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ evalExpPoly hr (partialExpPoly j (P i)) x

/-- Defining equation of `Real.expJacobian`. -/
lemma expJacobian_def {m n r : ℕ} (hr : r ≤ n)
    (P : Fin m → MvPolynomial (Fin n ⊕ Fin r) ℝ) (x : Fin n → ℝ) :
    expJacobian hr P x = Matrix.of fun i j ↦ evalExpPoly hr (partialExpPoly j (P i)) x :=
  rfl

@[simp]
lemma evalExpPoly_C {n r : ℕ} (hr : r ≤ n) (c : ℝ) (x : Fin n → ℝ) :
    evalExpPoly hr (MvPolynomial.C c) x = c := by
  simp [evalExpPoly_def]

@[simp]
lemma evalExpPoly_X_inl {n r : ℕ} (hr : r ≤ n) (i : Fin n) (x : Fin n → ℝ) :
    evalExpPoly hr (MvPolynomial.X (Sum.inl i)) x = x i := by
  simp [evalExpPoly_def]

@[simp]
lemma evalExpPoly_X_inr {n r : ℕ} (hr : r ≤ n) (j : Fin r) (x : Fin n → ℝ) :
    evalExpPoly hr (MvPolynomial.X (Sum.inr j)) x = Real.exp (x ⟨j.1, lt_of_lt_of_le j.2 hr⟩) := by
  simp [evalExpPoly_def]

@[simp]
lemma evalExpPoly_add {n r : ℕ} (hr : r ≤ n) (P Q : MvPolynomial (Fin n ⊕ Fin r) ℝ)
    (x : Fin n → ℝ) :
    evalExpPoly hr (P + Q) x = evalExpPoly hr P x + evalExpPoly hr Q x := by
  simp [evalExpPoly_def]

@[simp]
lemma evalExpPoly_sub {n r : ℕ} (hr : r ≤ n) (P Q : MvPolynomial (Fin n ⊕ Fin r) ℝ)
    (x : Fin n → ℝ) :
    evalExpPoly hr (P - Q) x = evalExpPoly hr P x - evalExpPoly hr Q x := by
  simp [evalExpPoly_def]

@[simp]
lemma evalExpPoly_mul {n r : ℕ} (hr : r ≤ n) (P Q : MvPolynomial (Fin n ⊕ Fin r) ℝ)
    (x : Fin n → ℝ) :
    evalExpPoly hr (P * Q) x = evalExpPoly hr P x * evalExpPoly hr Q x := by
  simp [evalExpPoly_def]

@[simp]
lemma evalExpPoly_neg {n r : ℕ} (hr : r ≤ n) (P : MvPolynomial (Fin n ⊕ Fin r) ℝ)
    (x : Fin n → ℝ) :
    evalExpPoly hr (-P) x = -evalExpPoly hr P x := by
  simp [evalExpPoly_def]

lemma partialExpPoly_add {n r : ℕ} (j : Fin n) (P Q : MvPolynomial (Fin n ⊕ Fin r) ℝ) :
    partialExpPoly j (P + Q) = partialExpPoly j P + partialExpPoly j Q := by
  simp only [partialExpPoly_def, map_add]
  split_ifs <;> ring

lemma partialExpPoly_mul {n r : ℕ} (j : Fin n) (P Q : MvPolynomial (Fin n ⊕ Fin r) ℝ) :
    partialExpPoly j (P * Q) = P * partialExpPoly j Q + Q * partialExpPoly j P := by
  simp only [partialExpPoly_def, Derivation.leibniz, smul_eq_mul]
  split_ifs <;> ring

private lemma totalDegree_pderiv_le {σ : Type*} (v : σ) (P : MvPolynomial σ ℝ) :
    (MvPolynomial.pderiv v P).totalDegree ≤ P.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : (MvPolynomial.pderiv v P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  rw [MvPolynomial.coeff_pderiv] at hne
  have hmem : m + Finsupp.single v 1 ∈ P.support :=
    MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hne)
  have h1 : m.sum (fun _ e ↦ e) ≤ (m + Finsupp.single v 1).sum (fun _ e ↦ e) := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl]
    omega
  exact h1.trans (Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem)

/-- The formal partial derivative increases total degree by at most `1`. -/
theorem totalDegree_partialExpPoly_le {n r : ℕ} (j : Fin n)
    (P : MvPolynomial (Fin n ⊕ Fin r) ℝ) :
    (partialExpPoly j P).totalDegree ≤ P.totalDegree + 1 := by
  rw [partialExpPoly_def]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_pderiv_le _ P).trans (Nat.le_succ _)
  · split_ifs with hj
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X]
      linarith [totalDegree_pderiv_le (Sum.inr ⟨j.1, hj⟩) P]
    · simp

/-- Every exponential polynomial defines a `C^∞` function on `Fin n → ℝ`. -/
theorem contDiff_evalExpPoly {n r : ℕ} (hr : r ≤ n)
    (P : MvPolynomial (Fin n ⊕ Fin r) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (evalExpPoly hr P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have heq : evalExpPoly hr (MvPolynomial.C c) = fun _ : Fin n → ℝ ↦ c :=
      funext (evalExpPoly_C hr c)
    rw [heq]
    exact contDiff_const
  | add P Q hP hQ =>
    have heq : evalExpPoly hr (P + Q) = fun x ↦ evalExpPoly hr P x + evalExpPoly hr Q x :=
      funext (evalExpPoly_add hr P Q)
    rw [heq]
    exact hP.add hQ
  | mul_X P v hP =>
    have heq : evalExpPoly hr (P * MvPolynomial.X v) =
        fun x ↦ evalExpPoly hr P x * evalExpPoly hr (MvPolynomial.X v) x :=
      funext (evalExpPoly_mul hr P (MvPolynomial.X v))
    rw [heq]
    refine hP.mul ?_
    cases v with
    | inl i =>
      have : evalExpPoly hr (MvPolynomial.X (Sum.inl i)) = fun x : Fin n → ℝ ↦ x i :=
        funext (evalExpPoly_X_inl hr i)
      rw [this]
      exact contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i
    | inr j =>
      have : evalExpPoly hr (MvPolynomial.X (Sum.inr j)) =
          fun x : Fin n → ℝ ↦ Real.exp (x ⟨j.1, lt_of_lt_of_le j.2 hr⟩) :=
        funext (evalExpPoly_X_inr hr j)
      rw [this]
      exact Real.contDiff_exp.comp
        (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) (⟨j.1, lt_of_lt_of_le j.2 hr⟩ : Fin n))

/-- The Fréchet derivative of `evalExpPoly hr P` at `x` is given by `partialExpPoly`. -/
theorem hasFDerivAt_evalExpPoly {n r : ℕ} (hr : r ≤ n)
    (P : MvPolynomial (Fin n ⊕ Fin r) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (evalExpPoly hr P)
      (∑ j : Fin n, evalExpPoly hr (partialExpPoly j P) x •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h0 : (∑ j : Fin n, evalExpPoly hr (partialExpPoly j (MvPolynomial.C c)) x •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hp : partialExpPoly j (MvPolynomial.C c : MvPolynomial (Fin n ⊕ Fin r) ℝ) = 0 := by
        simp [partialExpPoly_def]
      simp [hp, evalExpPoly_def]
    rw [h0]
    have heq : evalExpPoly hr (MvPolynomial.C c) = fun _ ↦ c := funext (evalExpPoly_C hr c)
    rw [heq]
    exact hasFDerivAt_const c x
  | add P Q hP hQ =>
    have heq : evalExpPoly hr (P + Q) = fun y ↦ evalExpPoly hr P y + evalExpPoly hr Q y :=
      funext (evalExpPoly_add hr P Q)
    rw [heq]
    convert hP.add hQ using 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialExpPoly_add, evalExpPoly_add, add_smul]
  | mul_X P v hP =>
    have heq : evalExpPoly hr (P * MvPolynomial.X v) =
        fun y ↦ evalExpPoly hr P y * evalExpPoly hr (MvPolynomial.X v) y :=
      funext (evalExpPoly_mul hr P (MvPolynomial.X v))
    rw [heq]
    have hX : HasFDerivAt (evalExpPoly hr (MvPolynomial.X v))
        (∑ j : Fin n, evalExpPoly hr (partialExpPoly j (MvPolynomial.X v)) x •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x := by
      cases v with
      | inl i =>
        have hfun : evalExpPoly hr (MvPolynomial.X (Sum.inl i)) = fun y : Fin n → ℝ ↦ y i :=
          funext (evalExpPoly_X_inl hr i)
        rw [hfun]
        have hsum : (∑ j : Fin n, evalExpPoly hr (partialExpPoly j (MvPolynomial.X (Sum.inl i))) x •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) =
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := by
          rw [Finset.sum_eq_single i]
          · have : partialExpPoly i
                (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r) ℝ) = 1 := by
              simp [partialExpPoly_def, MvPolynomial.pderiv_X]
            simp [this, evalExpPoly_def]
          · intro j _ hji
            have : partialExpPoly j
                (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r) ℝ) = 0 := by
              simp [partialExpPoly_def, MvPolynomial.pderiv_X, hji]
            simp [this, evalExpPoly_def]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hsum]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
      | inr k =>
        let ik : Fin n := ⟨k.1, lt_of_lt_of_le k.2 hr⟩
        have hfun : evalExpPoly hr (MvPolynomial.X (Sum.inr k)) =
            fun y : Fin n → ℝ ↦ Real.exp (y ik) :=
          funext (evalExpPoly_X_inr hr k)
        rw [hfun]
        have hsum : (∑ j : Fin n, evalExpPoly hr (partialExpPoly j (MvPolynomial.X (Sum.inr k))) x •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) =
            Real.exp (x ik) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ik := by
          rw [Finset.sum_eq_single ik]
          · have hk : ik.1 < r := k.2
            have heqk : (⟨ik.1, hk⟩ : Fin r) = k := Fin.ext rfl
            have : partialExpPoly ik
                (MvPolynomial.X (Sum.inr k) : MvPolynomial (Fin n ⊕ Fin r) ℝ) =
                MvPolynomial.X (Sum.inr k) := by
              simp [partialExpPoly_def, MvPolynomial.pderiv_X, hk, heqk]
            simp [this, evalExpPoly_X_inr, ik]
          · intro j _ hjik
            have : partialExpPoly j
                (MvPolynomial.X (Sum.inr k) : MvPolynomial (Fin n ⊕ Fin r) ℝ) = 0 := by
              simp only [partialExpPoly_def, MvPolynomial.pderiv_X]
              rw [Pi.single_eq_of_ne (by simp), zero_add]
              split_ifs with hj
              · have hne : (⟨j.1, hj⟩ : Fin r) ≠ k := fun h ↦
                  hjik (Fin.ext (by simpa [ik] using congrArg Fin.val h))
                rw [Pi.single_eq_of_ne (fun h ↦ hne (Sum.inr.inj h).symm), mul_zero]
              · rfl
            simp [this, evalExpPoly_def]
          · intro hi; exact absurd (Finset.mem_univ ik) hi
        rw [hsum]
        have hcomp : HasFDerivAt
            (Real.exp ∘ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ik)
            ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp (x ik))).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ik)) x :=
          (Real.hasDerivAt_exp (x ik)).hasFDerivAt.comp x
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ik).hasFDerivAt
        have hL : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp (x ik))).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ik) =
            Real.exp (x ik) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ik := by
          ext v
          simp [mul_comm]
        rw [← hL]
        exact hcomp
    convert hP.mul hX using 1
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialExpPoly_mul, evalExpPoly_add, evalExpPoly_mul, evalExpPoly_mul,
      smul_smul, smul_smul, ← add_smul, add_comm]

/-- Applying the Fréchet derivative of `fun x i ↦ evalExpPoly hr (P i) x` to `v` equals
matrix-vector multiplication by `expJacobian hr P x`. -/
theorem hasFDerivAt_evalExpPoly_pi {m n r : ℕ} (hr : r ≤ n)
    (P : Fin m → MvPolynomial (Fin n ⊕ Fin r) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y i ↦ evalExpPoly hr (P i) y)
      ((expJacobian hr P x).mulVecLin.toContinuousLinearMap) x := by
  have hpi : (expJacobian hr P x).mulVecLin.toContinuousLinearMap =
      ContinuousLinearMap.pi fun i ↦
        ∑ j : Fin n, evalExpPoly hr (partialExpPoly j (P i)) x •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j := by
    ext v i
    simp [expJacobian_def, Matrix.mulVec, dotProduct, mul_comm]
  rw [hpi, hasFDerivAt_pi]
  intro i
  exact hasFDerivAt_evalExpPoly hr (P i) x

/-! ### Section 2: Base Case `r = 0` via Cylindrical Algebraic Decomposition -/

/-- Auxiliary helper for `isPreconnected_cad_fiber` with explicit dimension `N = n + k`. -/
private theorem isPreconnected_cad_fiber_aux :
    ∀ (n k N : ℕ) (hN : N = n + k) (𝒞 : Set (Set (Fin N → ℝ))), TauCeti.IsCAD N 𝒞 →
      ∀ E ∈ 𝒞, ∀ c : Fin k → ℝ,
        IsPreconnected {x : Fin n → ℝ | (Fin.append x c ∘ Fin.cast hN) ∈ E}
  | 0, k, N, hN, _, _, E, _, c =>
    Set.Subsingleton.isPreconnected fun x _ y _ ↦ Subsingleton.elim x y
  | n + 1, k, N, hN, 𝒞, h𝒞, E, hE, c => by
    classical
    have hN' : N = (n + k) + 1 := by omega
    subst hN'
    cases h𝒞 with
    | @succ m 𝒟 l θ h𝒟 hθ =>
      obtain ⟨C, hC, hEC⟩ := Set.mem_iUnion₂.1 hE
      have hCconn : IsPreconnected {x : Fin n → ℝ | (Fin.append x c ∘ Fin.cast rfl) ∈ C} :=
        isPreconnected_cad_fiber_aux n k (n + k) rfl 𝒟 h𝒟 C hC c
      let B : Set (Fin n → ℝ) := {x : Fin n → ℝ | Fin.append x c ∈ C}
      have hBconn : IsPreconnected B := by simpa [B] using hCconn
      let F : Set (Fin (n + 1) → ℝ) :=
        {y : Fin (n + 1) → ℝ | (Fin.append y c ∘ Fin.cast hN) ∈ E}
      change IsPreconnected F
      have happend (y : Fin (n + 1) → ℝ) :
          (Fin.append y c ∘ Fin.cast hN) = Fin.cons (y 0) (Fin.append (Fin.tail y) c) := by
        ext idx
        refine Fin.cases ?_ (fun r ↦ ?_) idx
        · simp only [Function.comp_apply, Fin.cons_zero, Fin.append, Fin.addCases]
          simp only [Fin.val_cast, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
          rfl
        · by_cases hr : r.1 < n
          · have hr1 : r.1 + 1 < n + 1 := by omega
            simp only [Function.comp_apply, Fin.cons_succ, Fin.append, Fin.addCases,
              Fin.val_cast, Fin.val_succ, hr, hr1, ↓reduceDIte, Fin.tail]
            congr 1
          · have hr1 : ¬ (r.1 + 1 < n + 1) := by omega
            simp only [Function.comp_apply, Fin.cons_succ, Fin.append, Fin.addCases,
              Fin.val_cast, Fin.val_succ, hr, hr1, ↓reduceDIte]
            simp only [eqRec_eq_cast, cast_eq]
            exact congrArg c (Fin.ext (by
              simp only [Fin.val_subNat, Fin.val_cast, Fin.val_succ]
              omega))
      have hcont_app : Continuous (fun x : Fin n → ℝ ↦ Fin.append x c) :=
        continuous_pi fun a ↦ by
          by_cases ha : a.1 < n
          · have heq : (fun x : Fin n → ℝ ↦ Fin.append x c a) =
                fun x ↦ x (a.castLT ha) := by
              ext x
              simp [Fin.append, Fin.addCases, ha]
            rw [heq]
            exact continuous_apply (a.castLT ha)
          · have heq : (fun x : Fin n → ℝ ↦ Fin.append x c a) =
                fun _ ↦ c (Fin.subNat n (a.cast (Nat.add_comm n k)) (by simpa using ha)) := by
              ext x
              simp [Fin.append, Fin.addCases, ha]
            rw [heq]
            exact continuous_const
      rcases TauCeti.mem_stackCells.1 hEC with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · -- Section cell: continuous image of `B` under `x ↦ Fin.cons (θ C i (append x c)) x`.
        let s : (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun x ↦
          if hx : x ∈ B then Fin.cons (θ C i ⟨Fin.append x c, hx⟩) x else 0
        have hs_cont : ContinuousOn s B := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hval : Continuous (Subtype.val : B → Fin n → ℝ) := continuous_subtype_val
          refine continuous_pi fun idx ↦ Fin.cases ?_ (fun r ↦ ?_) idx
          · convert ((hθ C hC).continuous i).comp
                (Continuous.subtype_mk (hcont_app.comp hval) (fun x : B ↦ x.2)) using 1
            ext ⟨x, hx⟩
            simp [s, hx]
          · convert (continuous_apply r).comp hval using 1
            ext ⟨x, hx⟩
            simp [s, hx]
        have hF_eq : F = s '' B := by
          ext y
          simp only [F, Set.mem_ofPred_eq, happend]
          rw [TauCeti.mem_image_cylinder]
          simp only [TauCeti.mem_sectionSet, Fin.tail_cons, Fin.cons_zero, Set.mem_image]
          constructor
          · rintro ⟨hyC, hyθ⟩
            refine ⟨Fin.tail y, hyC, ?_⟩
            have hsy : s (Fin.tail y) =
                Fin.cons (θ C i ⟨Fin.append (Fin.tail y) c, hyC⟩) (Fin.tail y) :=
              dite_eq_left hyC
            rw [hsy]
            ext idx
            refine Fin.cases ?_ (fun r ↦ by simp [Fin.tail]) idx
            simp [hyθ]
          · rintro ⟨x, hxB, rfl⟩
            have hsx : s x = Fin.cons (θ C i ⟨Fin.append x c, hxB⟩) x := dite_eq_left hxB
            rw [hsx]
            simp only [Fin.tail_cons, Fin.cons_zero]
            exact ⟨hxB, by simp⟩
        rw [hF_eq]
        exact hBconn.image s hs_cont
      · -- Sector cell: union of vertical open intervals meeting a continuous section over `B`.
        by_cases hB : B.Nonempty
        · obtain ⟨g, hg, hgj⟩ :=
            TauCeti.exists_continuous_forall_mem_sectorSet
              (hθ C hC).continuous (hθ C hC).strictMono j
          let s : (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun x ↦
            if hx : x ∈ B then Fin.cons (g ⟨Fin.append x c, hx⟩) x else 0
          have hs_cont : ContinuousOn s B := by
            rw [continuousOn_iff_continuous_domRestrict]
            have hval : Continuous (Subtype.val : B → Fin n → ℝ) := continuous_subtype_val
            refine continuous_pi fun idx ↦ Fin.cases ?_ (fun r ↦ ?_) idx
            · convert hg.comp
                (Continuous.subtype_mk (hcont_app.comp hval) (fun x : B ↦ x.2)) using 1
              ext ⟨x, hx⟩
              simp [s, hx]
            · convert (continuous_apply r).comp hval using 1
              ext ⟨x, hx⟩
              simp [s, hx]
          have hSconn : IsPreconnected (s '' B) := hBconn.image s hs_cont
          have hVconn (x : Fin n → ℝ) (hx : x ∈ B) :
              IsPreconnected {y : Fin (n + 1) → ℝ |
                Fin.tail y = x ∧ (⟨Fin.append x c, hx⟩, y 0) ∈ TauCeti.sectorSet (θ C) j} := by
            have hIeq : {t : ℝ | (⟨Fin.append x c, hx⟩, t) ∈ TauCeti.sectorSet (θ C) j} =
                {t : ℝ | Fin.cons t (Fin.append x c) ∈
                  TauCeti.cylinder C '' TauCeti.sectorSet (θ C) j} := by
              ext t
              simp only [Set.mem_ofPred_eq]
              rw [TauCeti.mem_image_cylinder]
              simp only [Fin.tail_cons, Fin.cons_zero]
              exact ⟨fun h ↦ ⟨hx, h⟩, fun ⟨_, h⟩ ↦ h⟩
            have hIord : ({t : ℝ |
                (⟨Fin.append x c, hx⟩, t) ∈ TauCeti.sectorSet (θ C) j}).OrdConnected := by
              rw [hIeq]
              exact TauCeti.ordConnected_setOf_cons_mem_of_mem_stackCells hEC (Fin.append x c)
            have hcont_cons : Continuous (fun t : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) t x) := by
              refine continuous_pi fun idx ↦ ?_
              refine Fin.cases ?_ (fun r ↦ ?_) idx
              · simp only [Fin.cons_zero]
                exact continuous_id
              · simpa using (continuous_const : Continuous fun _ : ℝ ↦ x r)
            have hEq : {y : Fin (n + 1) → ℝ |
                Fin.tail y = x ∧ (⟨Fin.append x c, hx⟩, y 0) ∈ TauCeti.sectorSet (θ C) j} =
                (fun t ↦ Fin.cons t x) ''
                  {t : ℝ | (⟨Fin.append x c, hx⟩, t) ∈ TauCeti.sectorSet (θ C) j} := by
              ext y
              simp only [Set.mem_ofPred_eq, Set.mem_image]
              constructor
              · rintro ⟨rfl, ht⟩
                exact ⟨y 0, ht, Fin.cons_self_tail y⟩
              · rintro ⟨t, ht, rfl⟩
                exact ⟨by simp, by simpa using ht⟩
            rw [hEq]
            exact hIord.isPreconnected.image _ hcont_cons.continuousOn
          have hF_eq : F = ⋃ x : B, (s '' B ∪ {y : Fin (n + 1) → ℝ |
              Fin.tail y = x.1 ∧
                (⟨Fin.append x.1 c, x.2⟩, y 0) ∈ TauCeti.sectorSet (θ C) j}) := by
            ext y
            simp only [F, Set.mem_ofPred_eq, happend]
            rw [TauCeti.mem_image_cylinder]
            simp only [Fin.tail_cons, Fin.cons_zero, Set.mem_iUnion, Set.mem_union]
            constructor
            · rintro ⟨hyC, hysec⟩
              exact ⟨⟨Fin.tail y, hyC⟩, Or.inr ⟨rfl, hysec⟩⟩
            · rintro ⟨x, (⟨x', hx'B, rfl⟩ | ⟨hxy, hysec⟩)⟩
              · have hsx' : s x' = Fin.cons (g ⟨Fin.append x' c, hx'B⟩) x' := dite_eq_left hx'B
                rw [hsx']
                simp only [Fin.tail_cons, Fin.cons_zero]
                exact ⟨hx'B, hgj ⟨Fin.append x' c, hx'B⟩⟩
              · rw [hxy]
                exact ⟨x.2, hysec⟩
          rw [hF_eq]
          obtain ⟨x₀, hx₀⟩ := hB
          refine isPreconnected_iUnion
            (⟨s x₀, Set.mem_iInter.2 fun _ ↦ Or.inl ⟨x₀, hx₀, rfl⟩⟩) fun x ↦ ?_
          refine hSconn.union (s x.1) ⟨x.1, x.2, rfl⟩ ?_ (hVconn x.1 x.2)
          have hsx : s x.1 = Fin.cons (g ⟨Fin.append x.1 c, x.2⟩) x.1 := dite_eq_left x.2
          rw [hsx]
          simp only [Set.mem_ofPred_eq, Fin.tail_cons, Fin.cons_zero]
          exact ⟨by simp, hgj ⟨Fin.append x.1 c, x.2⟩⟩
        · have hFempty : F = ∅ := by
            ext y
            simp only [F, Set.mem_ofPred_eq, happend, Set.mem_empty_iff_false, iff_false]
            rw [TauCeti.mem_image_cylinder]
            rintro ⟨hyC, _⟩
            exact hB ⟨Fin.tail y, hyC⟩
          rw [hFempty]
          exact isPreconnected_empty

/-- Every fiber of a CAD cell of `ℝ ^ (n + k)` over a fixed tail `c : Fin k → ℝ` is preconnected. -/
private theorem isPreconnected_cad_fiber (n k : ℕ) (𝒞 : Set (Set (Fin (n + k) → ℝ)))
    (h𝒞 : TauCeti.IsCAD (n + k) 𝒞) (E : Set (Fin (n + k) → ℝ)) (hE : E ∈ 𝒞)
    (c : Fin k → ℝ) :
    IsPreconnected {x : Fin n → ℝ | Fin.append x c ∈ E} := by
  simpa using isPreconnected_cad_fiber_aux n k (n + k) rfl 𝒞 h𝒞 E hE c

/-- A nonsingular zero of a `C^∞` map `f : (Fin n → ℝ) → (Fin n → ℝ)` is isolated in `f ⁻¹' {0}`. -/
private lemma isDiscrete_nonsingular_zeros {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hJ : ∀ x, HasFDerivAt f ((J x).mulVecLin.toContinuousLinearMap) x) :
    IsDiscrete {x : Fin n → ℝ | f x = 0 ∧ (J x).det ≠ 0} := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro a ⟨hfa, hdet⟩
  have hunit : IsUnit (J a).det := isUnit_iff_ne_zero.2 hdet
  let linEquiv : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofLinearMap (J a).mulVecLin (J a)⁻¹.mulVecLin
      (LinearMap.ext fun v ↦ by
        simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit])
      (LinearMap.ext fun v ↦ by
        simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit])
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := linEquiv.toContinuousLinearEquiv
  have he_eq : (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = (J a).mulVecLin.toContinuousLinearMap := by
    ext v i
    rfl
  have hfe : HasStrictFDerivAt f (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) a := by
    rw [he_eq]
    exact hf.contDiffAt.hasStrictFDerivAt (hJ a) (by simp)
  let φ := hfe.toOpenPartialHomeomorph f
  refine ⟨φ.source, φ.open_source, Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.2 ⟨hfe.mem_toOpenPartialHomeomorph_source, hfa, hdet⟩)⟩
  rintro x ⟨hxU, hfx, _⟩
  have heq : φ x = φ a := by
    change f x = f a
    rw [hfx, hfa]
  exact Set.mem_singleton_iff.2 (φ.injOn hxU hfe.mem_toOpenPartialHomeomorph_source heq)

/-- Base case `r = 0` of Khovanskii's uniform finiteness theorem: the number of nonsingular zeros
of an `n × n` polynomial system of total degree at most `d` is uniformly bounded. -/
theorem exists_khovanskii_bound_zero (n d : ℕ) :
    ∃ K : ℕ, ∀ P : Fin n → MvPolynomial (Fin n) ℝ,
      (∀ i, (P i).totalDegree ≤ d) →
      ({x : Fin n → ℝ | (∀ i, MvPolynomial.eval x (P i) = 0) ∧
        (Matrix.of fun i j ↦
          MvPolynomial.eval x (MvPolynomial.pderiv j (P i))).det ≠ 0}).Finite ∧
      ({x : Fin n → ℝ | (∀ i, MvPolynomial.eval x (P i) = 0) ∧
        (Matrix.of fun i j ↦
          MvPolynomial.eval x (MvPolynomial.pderiv j (P i))).det ≠ 0}).ncard ≤ K := by
  classical
  -- Index all monomials in `n` variables of total degree at most `d`.
  let Mon : Finset (Fin n →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).image
      (fun e : Fin n → ℕ ↦ Finsupp.equivFunOnFinite.symm e)
  have hmem_Mon : ∀ (P : MvPolynomial (Fin n) ℝ), P.totalDegree ≤ d →
      ∀ m ∈ P.support, m ∈ Mon := by
    intro P hPd m hm
    refine Finset.mem_image.2 ⟨fun j ↦ m j, Fintype.mem_piFinset.2 fun j ↦ ?_, ?_⟩
    · rw [Finset.mem_range]
      have h1 : m j ≤ m.sum (fun _ e ↦ e) := by
        by_cases hmj : m j = 0
        · omega
        · exact Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.2 hmj)
      have h2 : m.sum (fun _ e ↦ e) ≤ P.totalDegree :=
        Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
      omega
    · ext j; simp
  let ι := Fin n × Mon
  let k : ℕ := Fintype.card ι
  let eι : ι ≃ Fin k := Fintype.equivFin ι
  -- Universal polynomial system `U i` in `n + k` variables `(x₀..xₙ₋₁, c₀..cₖ₋₁)`.
  let U : Fin n → MvPolynomial (Fin (n + k)) ℝ := fun i ↦
    ∑ m : Mon,
      MvPolynomial.X (Fin.natAdd n (eι (i, m))) *
        ∏ j : Fin n, MvPolynomial.X (Fin.castAdd k j) ^ (m.1 j)
  let detU : MvPolynomial (Fin (n + k)) ℝ :=
    (Matrix.of fun i j : Fin n ↦ MvPolynomial.pderiv (Fin.castAdd k j) (U i)).det
  -- Universal semialgebraic set of nonsingular zeros.
  let S : Set (Fin (n + k) → ℝ) :=
    (⋂ i : Fin n, {z : Fin (n + k) → ℝ | MvPolynomial.eval z (U i) = 0}) ∩
      {z : Fin (n + k) → ℝ | MvPolynomial.eval z detU ≠ 0}
  have hS : TauCeti.IsSemialgebraic S := by
    refine (TauCeti.IsSemialgebraic.iInter fun i ↦ ?_).inter ?_
    · simpa using TauCeti.isSemialgebraic_eval_eq (U i) (0 : MvPolynomial (Fin (n + k)) ℝ)
    · have hne : {z : Fin (n + k) → ℝ | MvPolynomial.eval z detU ≠ 0} =
          ({z : Fin (n + k) → ℝ | MvPolynomial.eval z detU = 0})ᶜ := by ext z; simp
      rw [hne]
      have hzero : TauCeti.IsSemialgebraic
          {z : Fin (n + k) → ℝ | MvPolynomial.eval z detU = 0} := by
        simpa using TauCeti.isSemialgebraic_eval_eq detU (0 : MvPolynomial (Fin (n + k)) ℝ)
      exact hzero.compl
  obtain ⟨𝒞, h𝒞, hsep⟩ := hS.exists_isCAD_subset_or_disjoint
  refine ⟨𝒞.ncard, fun P hPd ↦ ?_⟩
  let c : Fin k → ℝ := fun idx ↦
    let p := eι.symm idx
    (P p.1).coeff p.2.1
  have hU_eval (i : Fin n) (x : Fin n → ℝ) :
      MvPolynomial.eval (Fin.append x c) (U i) = MvPolynomial.eval x (P i) := by
    simp only [U, map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_X,
      Fin.append_right, Fin.append_left]
    rw [MvPolynomial.eval_eq']
    have hsub : (P i).support ⊆ Mon := fun m hm ↦ hmem_Mon (P i) (hPd i) m hm
    have hsum_eq : ∑ d ∈ (P i).support, (P i).coeff d * ∏ j : Fin n, x j ^ d j =
        ∑ m ∈ Mon, (P i).coeff m * ∏ j : Fin n, x j ^ m j :=
      Finset.sum_subset hsub fun m _ hm ↦ by
        rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]
    rw [hsum_eq, ← Finset.sum_coe_sort Mon]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [c]
  have hpderiv_eval (i j : Fin n) (x : Fin n → ℝ) :
      MvPolynomial.eval (Fin.append x c) (MvPolynomial.pderiv (Fin.castAdd k j) (U i)) =
        MvPolynomial.eval x (MvPolynomial.pderiv j (P i)) := by
    have hcoeff : ∀ m : Mon,
        MvPolynomial.pderiv (Fin.castAdd k j)
          (MvPolynomial.X (Fin.natAdd n (eι (i, m))) *
            ∏ l : Fin n, MvPolynomial.X (Fin.castAdd k l) ^ (m.1 l)) =
        MvPolynomial.X (Fin.natAdd n (eι (i, m))) *
          MvPolynomial.rename (Fin.castAdd k)
            (MvPolynomial.pderiv j
              (∏ l : Fin n, (MvPolynomial.X l : MvPolynomial (Fin n) ℝ) ^ (m.1 l))) := by
      intro m
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      have hne : Fin.natAdd n (eι (i, m)) ≠ Fin.castAdd k j := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      rw [Pi.single_eq_of_ne hne, smul_zero, add_zero, smul_eq_mul]
      congr 1
      have hren : ∏ l : Fin n, MvPolynomial.X (Fin.castAdd k l) ^ (m.1 l) =
          MvPolynomial.rename (Fin.castAdd k)
            (∏ l : Fin n, (MvPolynomial.X l : MvPolynomial (Fin n) ℝ) ^ (m.1 l)) := by
        simp [map_prod]
      rw [hren, MvPolynomial.pderiv_rename (Fin.castAdd_injective n k)]
    simp only [U, map_sum, hcoeff, map_mul, MvPolynomial.eval_X, Fin.append_right,
      MvPolynomial.eval_rename]
    have hcomp : (Fin.append x c ∘ Fin.castAdd k) = x := by
      ext l; simp [Fin.append_left]
    rw [hcomp]
    have hP_eq : P i = ∑ m ∈ Mon, MvPolynomial.C ((P i).coeff m) *
        ∏ l : Fin n, MvPolynomial.X l ^ (m l) := by
      conv_lhs => rw [MvPolynomial.as_sum (P i)]
      rw [← Finset.sum_subset (fun m hm ↦ hmem_Mon (P i) (hPd i) m hm)
        (fun m _ hm ↦ by simp [MvPolynomial.notMem_support_iff.1 hm])]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [MvPolynomial.monomial_eq]
      congr 1
      exact Finsupp.prod_fintype m (fun l e ↦ (MvPolynomial.X l : MvPolynomial (Fin n) ℝ) ^ e)
        (fun _ ↦ pow_zero _)
    conv_rhs => rw [hP_eq]
    rw [map_sum, map_sum, ← Finset.sum_coe_sort Mon]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [c, Derivation.leibniz]
  have hdet_eval (x : Fin n → ℝ) :
      MvPolynomial.eval (Fin.append x c) detU =
        (Matrix.of fun i j ↦ MvPolynomial.eval x (MvPolynomial.pderiv j (P i))).det := by
    simp only [detU, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext i j
    simp [hpderiv_eval]
  let Z : Set (Fin n → ℝ) := {x : Fin n → ℝ | (∀ i, MvPolynomial.eval x (P i) = 0) ∧
    (Matrix.of fun i j ↦ MvPolynomial.eval x (MvPolynomial.pderiv j (P i))).det ≠ 0}
  have hZ_eq : Z = {x : Fin n → ℝ | Fin.append x c ∈ S} := by
    ext x
    simp [Z, S, hU_eval, hdet_eval]
  -- `Z` is discrete by the inverse function theorem.
  have hZ_disc : IsDiscrete Z := by
    let Q : Fin n → MvPolynomial (Fin n ⊕ Fin 0) ℝ :=
      fun i ↦ MvPolynomial.rename Sum.inl (P i)
    have hQ_eval (i : Fin n) (x : Fin n → ℝ) :
        evalExpPoly (Nat.zero_le n) (Q i) x = MvPolynomial.eval x (P i) := by
      simp [evalExpPoly_def, Q, MvPolynomial.eval_rename]
    have hQ_jac (x : Fin n → ℝ) :
        expJacobian (Nat.zero_le n) Q x =
          Matrix.of fun i j ↦ MvPolynomial.eval x (MvPolynomial.pderiv j (P i)) := by
      ext i j
      simp [expJacobian_def, partialExpPoly_def, Q, evalExpPoly_def,
        MvPolynomial.pderiv_rename Sum.inl_injective, MvPolynomial.eval_rename]
    have hcont : ContDiff ℝ (⊤ : ℕ∞) (fun x i ↦ MvPolynomial.eval x (P i)) := by
      refine contDiff_pi.2 fun i ↦ ?_
      have heq : (fun x ↦ MvPolynomial.eval x (P i)) = evalExpPoly (Nat.zero_le n) (Q i) :=
        funext fun x ↦ (hQ_eval i x).symm
      rw [heq]
      exact contDiff_evalExpPoly (Nat.zero_le n) (Q i)
    have hfderiv (x : Fin n → ℝ) :
        HasFDerivAt (fun y i ↦ MvPolynomial.eval y (P i))
          ((Matrix.of fun i j ↦
            MvPolynomial.eval x (MvPolynomial.pderiv j (P i))).mulVecLin.toContinuousLinearMap)
          x := by
      have heq : (fun y i ↦ MvPolynomial.eval y (P i)) =
          (fun y i ↦ evalExpPoly (Nat.zero_le n) (Q i) y) :=
        funext fun y ↦ funext fun i ↦ (hQ_eval i y).symm
      rw [heq, ← hQ_jac x]
      exact hasFDerivAt_evalExpPoly_pi (Nat.zero_le n) Q x
    have hZ_eq' : Z = {x : Fin n → ℝ | (fun y i ↦ MvPolynomial.eval y (P i)) x = 0 ∧
        (Matrix.of fun i j ↦ MvPolynomial.eval x (MvPolynomial.pderiv j (P i))).det ≠ 0} := by
      ext x
      simp [Z, funext_iff]
    rw [hZ_eq']
    exact isDiscrete_nonsingular_zeros hcont hfderiv
  -- Each CAD cell `E ∈ 𝒞` contained in `S` has a preconnected fiber inside the discrete set `Z`,
  -- hence at most one point.
  let 𝒞_sub : Set (Set (Fin (n + k) → ℝ)) := {E ∈ 𝒞 | E ⊆ S}
  have h𝒞_fin : 𝒞.Finite := h𝒞.finite
  have h𝒞sub_fin : 𝒞_sub.Finite := h𝒞_fin.subset (sep_subset _ _)
  have hZ_cover : Z = ⋃ E ∈ 𝒞_sub, {x : Fin n → ℝ | Fin.append x c ∈ E} := by
    rw [hZ_eq, ← h𝒞.sUnion_sep_subset hsep]
    ext x
    simp [𝒞_sub]
  have hfiber_sub (E : Set (Fin (n + k) → ℝ)) (hE : E ∈ 𝒞_sub) :
      {x : Fin n → ℝ | Fin.append x c ∈ E}.Subsingleton := by
    let F : Set (Fin n → ℝ) := {x : Fin n → ℝ | Fin.append x c ∈ E}
    have hpre : IsPreconnected F := isPreconnected_cad_fiber n k 𝒞 h𝒞 E hE.1 c
    have hsub : F ⊆ Z := by
      rw [hZ_eq]
      exact fun x hx ↦ hE.2 hx
    intro x hx y hy
    by_contra hxy
    have hdisc_sub : IsDiscrete F := hZ_disc.mono hsub
    have hspec_all := isDiscrete_iff_forall_mem_exists_isOpen.1 hdisc_sub
    obtain ⟨U, hUopen, hUx⟩ := hspec_all x hx
    let W (z : F) : Set (Fin n → ℝ) := Classical.choose (hspec_all z.1 z.2)
    have hWopen (z : F) : IsOpen (W z) := (Classical.choose_spec (hspec_all z.1 z.2)).1
    have hWint (z : F) : W z ∩ F = {z.1} := (Classical.choose_spec (hspec_all z.1 z.2)).2
    let V : Set (Fin n → ℝ) := ⋃ (z : F) (_ : z.1 ≠ x), W z
    have hVopen : IsOpen V := isOpen_iUnion fun z ↦ isOpen_iUnion fun _ ↦ hWopen z
    have hUV_cover : F ⊆ U ∪ V := by
      intro z hz
      by_cases hzx : z = x
      · left
        have hmem : z ∈ U ∩ F := by rw [hUx, hzx]; exact Set.mem_singleton x
        exact hmem.1
      · right
        refine Set.mem_iUnion.2 ⟨⟨z, hz⟩, Set.mem_iUnion.2 ⟨hzx, ?_⟩⟩
        have hmem : z ∈ W ⟨z, hz⟩ ∩ F := by rw [hWint ⟨z, hz⟩]; exact Set.mem_singleton z
        exact hmem.1
    have hneU : (F ∩ U).Nonempty := by
      refine ⟨x, hx, ?_⟩
      have hmem : x ∈ U ∩ F := by rw [hUx]; exact Set.mem_singleton x
      exact hmem.1
    have hneV : (F ∩ V).Nonempty := by
      refine ⟨y, hy, Set.mem_iUnion.2 ⟨⟨y, hy⟩, Set.mem_iUnion.2 ⟨Ne.symm hxy, ?_⟩⟩⟩
      have hmem : y ∈ W ⟨y, hy⟩ ∩ F := by rw [hWint ⟨y, hy⟩]; exact Set.mem_singleton y
      exact hmem.1
    obtain ⟨w, hwF, hwU, hwV⟩ := hpre U V hUopen hVopen hUV_cover hneU hneV
    have hwx : w = x := by
      have : w ∈ ({x} : Set (Fin n → ℝ)) := hUx ▸ ⟨hwU, hwF⟩
      exact Set.mem_singleton_iff.1 this
    obtain ⟨z, hwVz⟩ := Set.mem_iUnion.1 hwV
    obtain ⟨hzx, hwW⟩ := Set.mem_iUnion.1 hwVz
    have hwz : w = z.1 := by
      have : w ∈ ({z.1} : Set (Fin n → ℝ)) := hWint z ▸ ⟨hwW, hwF⟩
      exact Set.mem_singleton_iff.1 this
    exact hzx (hwz.symm.trans hwx)
  have hZ_fin : Z.Finite := by
    rw [hZ_cover]
    exact h𝒞sub_fin.biUnion fun E hE ↦ (hfiber_sub E hE).finite
  refine ⟨hZ_fin, ?_⟩
  -- Bound `Z.ncard` by `𝒞_sub.ncard ≤ 𝒞.ncard`.
  have hle1 : Z.ncard ≤ 𝒞_sub.ncard := by
    have hcard : ∀ (s : Finset (Set (Fin (n + k) → ℝ))),
        (∀ E ∈ s, {x : Fin n → ℝ | Fin.append x c ∈ E}.Subsingleton) →
        (⋃ E ∈ s, {x : Fin n → ℝ | Fin.append x c ∈ E}).ncard ≤ s.card := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
        calc ({x : Fin n → ℝ | Fin.append x c ∈ a} ∪
              ⋃ E ∈ s, {x : Fin n → ℝ | Fin.append x c ∈ E}).ncard
            ≤ {x : Fin n → ℝ | Fin.append x c ∈ a}.ncard +
              (⋃ E ∈ s, {x : Fin n → ℝ | Fin.append x c ∈ E}).ncard :=
              Set.ncard_union_le _ _
          _ ≤ 1 + s.card := by
              have ha1 : {x : Fin n → ℝ | Fin.append x c ∈ a}.ncard ≤ 1 := by
                rcases (hs a (Finset.mem_insert_self a s)).eq_empty_or_singleton with h | ⟨x, h⟩
                · simp [h]
                · simp [h]
              exact Nat.add_le_add ha1 (ih fun E hE ↦ hs E (Finset.mem_insert_of_mem hE))
          _ = s.card + 1 := Nat.add_comm 1 s.card
    rw [hZ_cover, ← h𝒞sub_fin.coe_toFinset, Set.ncard_coe_finset]
    simpa only [Finset.mem_coe] using
      hcard h𝒞sub_fin.toFinset (fun E hE ↦ hfiber_sub E (h𝒞sub_fin.mem_toFinset.1 hE))
  exact hle1.trans (Set.ncard_le_ncard (sep_subset _ _) h𝒞_fin)

end Real

