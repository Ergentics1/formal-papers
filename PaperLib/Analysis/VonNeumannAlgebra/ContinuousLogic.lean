module

public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann

import PaperLib.Analysis.OperatorAlgebraClassification.StandardHypertrace

/-!
# Continuous First-Order Logic of Tracial von Neumann Algebras and Property Gamma

This module formalizes the continuous first-order logic of concrete tracial von Neumann algebras
(Farah–Hart–Sherman 2014), Murray–von Neumann Property $\Gamma$ together with the
Farah–Hart–Sherman Property $\Gamma$ sentences (and their vanishing under Property $\Gamma$),
and concrete `[Nontrivial]` positive and negative witnesses on $\mathbb{C}^2$.

## Main declarations

* **Tracial $L^2$-norm**: `VonNeumannAlgebra.tracialL2Norm`, `VonNeumannAlgebra.tracialL2Norm_def`,
  `VonNeumannAlgebra.tracialL2Norm_nonneg`, `VonNeumannAlgebra.tracialL2Norm_sq`,
  `VonNeumannAlgebra.tracialL2Norm_add_le`, `VonNeumannAlgebra.tracialL2Norm_mul_left_le`,
  `VonNeumannAlgebra.tracialL2Norm_mul_right_le`, `VonNeumannAlgebra.tracialL2Norm_le_norm`,
  `VonNeumannAlgebra.norm_apply_le_tracialL2Norm`,
  `VonNeumannAlgebra.tracialL2Norm_groupTrace_eq_norm_apply_delta`.
* **Continuous first-order logic**: `VonNeumannAlgebra.TracialTerm`,
  `VonNeumannAlgebra.TracialTerm.eval`, `VonNeumannAlgebra.TracialFormula`,
  `VonNeumannAlgebra.TracialFormula.eval`, `VonNeumannAlgebra.TracialFormula.exists_uniform_bound`,
  `VonNeumannAlgebra.TracialFormula.bddAbove_eval_ball`,
  `VonNeumannAlgebra.TracialFormula.bddBelow_eval_ball`, `VonNeumannAlgebra.TracialSentence`,
  `VonNeumannAlgebra.TracialSentence.eval`, `VonNeumannAlgebra.TracialElemEquiv`,
  `VonNeumannAlgebra.TracialElemEquiv.of_starAlgEquiv`.
* **Property $\Gamma$ and Farah–Hart–Sherman sentences**: `VonNeumannAlgebra.HasPropertyGamma`,
  `VonNeumannAlgebra.HasPropertyGamma.of_starAlgEquiv`, `VonNeumannAlgebra.propertyGammaBody`,
  `VonNeumannAlgebra.propertyGammaSentence`,
  `VonNeumannAlgebra.HasPropertyGamma.propertyGammaSentence_eval_eq_zero`.
* **Concrete `[Nontrivial]` witnesses**: `VonNeumannAlgebra.diagTrace`,
  `VonNeumannAlgebra.isTracialState_diagTrace`,
  `VonNeumannAlgebra.hasPropertyGamma_diagVonNeumannAlgebra`, `VonNeumannAlgebra.topFinTwoTrace`,
  `VonNeumannAlgebra.isTracialState_topFinTwoTrace`,
  `VonNeumannAlgebra.not_hasPropertyGamma_top_fin_two`,
  `VonNeumannAlgebra.not_tracialElemEquiv_diag_top_fin_two`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace NNReal Topology
open Filter TauCeti

namespace VonNeumannAlgebra

/-! ### Section 1: Tracial $L^2$-Norm -/

section TracialL2Norm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- The tracial $L^2$-seminorm $\|x\|_{2,\tau} = \sqrt{\mathrm{Re}\,\tau(x^* x)}$ induced by a
positive linear functional $\tau : M \to_{\mathrm{p}} \mathbb{C}$. -/
noncomputable def tracialL2Norm (τ : M →ₚ[ℂ] ℂ) (x : M) : ℝ :=
  Real.sqrt (τ (star x * x)).re

/-- Definitional unfolding of `VonNeumannAlgebra.tracialL2Norm`. -/
lemma tracialL2Norm_def (τ : M →ₚ[ℂ] ℂ) (x : M) :
    tracialL2Norm τ x = Real.sqrt (τ (star x * x)).re := rfl

private lemma tracialL2Norm_eq_norm_toGNS (τ : M →ₚ[ℂ] ℂ) (x : M) :
    tracialL2Norm τ x = ‖τ.toGNS x‖ := by
  rw [tracialL2Norm_def, ← norm_toGNS_sq_eq_re, Real.sqrt_sq (norm_nonneg _)]

/-- Nonnegativity of `tracialL2Norm`. -/
@[simp] lemma tracialL2Norm_nonneg (τ : M →ₚ[ℂ] ℂ) (x : M) : 0 ≤ tracialL2Norm τ x :=
  Real.sqrt_nonneg _

/-- Squared tracial $L^2$-norm formula $\|x\|_{2,\tau}^2 = \mathrm{Re}\,\tau(x^* x)$. -/
lemma tracialL2Norm_sq (τ : M →ₚ[ℂ] ℂ) (x : M) :
    tracialL2Norm τ x ^ 2 = (τ (star x * x)).re := by
  rw [tracialL2Norm_eq_norm_toGNS, norm_toGNS_sq_eq_re]

/-- The tracial $L^2$-seminorm vanishes at $0$. -/
@[simp] lemma tracialL2Norm_zero (τ : M →ₚ[ℂ] ℂ) : tracialL2Norm τ 0 = 0 := by
  simp [tracialL2Norm_def]

/-- For a state (`τ 1 = 1`), the identity element has tracial $L^2$-norm $1$. -/
@[simp] lemma tracialL2Norm_one {τ : M →ₚ[ℂ] ℂ} (hτ1 : τ 1 = 1) : tracialL2Norm τ 1 = 1 := by
  simp [tracialL2Norm_def, hτ1]

/-- Invariance of `tracialL2Norm` under negation. -/
@[simp] lemma tracialL2Norm_neg (τ : M →ₚ[ℂ] ℂ) (x : M) :
    tracialL2Norm τ (-x) = tracialL2Norm τ x := by
  simp [tracialL2Norm_def]

/-- Scaling homogeneity of `tracialL2Norm`. -/
@[simp] lemma tracialL2Norm_smul (τ : M →ₚ[ℂ] ℂ) (c : ℂ) (x : M) :
    tracialL2Norm τ (c • x) = ‖c‖ * tracialL2Norm τ x := by
  rw [tracialL2Norm_eq_norm_toGNS, tracialL2Norm_eq_norm_toGNS, map_smul, norm_smul]

/-- For a tracial state `τ`, `tracialL2Norm` is invariant under `star`. -/
lemma tracialL2Norm_star {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (x : M) :
    tracialL2Norm τ (star x) = tracialL2Norm τ x := by
  rw [tracialL2Norm_def, tracialL2Norm_def, star_star, hτ.map_mul_comm x (star x)]

/-- Triangle inequality for `tracialL2Norm`. -/
theorem tracialL2Norm_add_le (τ : M →ₚ[ℂ] ℂ) (x y : M) :
    tracialL2Norm τ (x + y) ≤ tracialL2Norm τ x + tracialL2Norm τ y := by
  simp only [tracialL2Norm_eq_norm_toGNS, map_add]; exact norm_add_le _ _

/-- Symmetry of `tracialL2Norm (x - y)`. -/
lemma tracialL2Norm_sub_comm (τ : M →ₚ[ℂ] ℂ) (x y : M) :
    tracialL2Norm τ (x - y) = tracialL2Norm τ (y - x) := by
  rw [← neg_sub y x, tracialL2Norm_neg]

/-- Left multiplication bound $\|x y\|_{2,\tau} \le \|x\| \|y\|_{2,\tau}$. -/
theorem tracialL2Norm_mul_left_le (τ : M →ₚ[ℂ] ℂ) (x y : M) :
    tracialL2Norm τ (x * y) ≤ ‖x‖ * tracialL2Norm τ y := by
  simp only [tracialL2Norm_eq_norm_toGNS]; exact norm_toGNS_mul_le_left τ x y

/-- Right multiplication bound $\|x y\|_{2,\tau} \le \|x\|_{2,\tau} \|y\|$ for a tracial state. -/
theorem tracialL2Norm_mul_right_le {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (x y : M) :
    tracialL2Norm τ (x * y) ≤ tracialL2Norm τ x * ‖y‖ := by
  simp only [tracialL2Norm_eq_norm_toGNS]; exact norm_toGNS_mul_le_right hτ x y

/-- For any state `τ` (`τ 1 = 1`), the tracial $L^2$-norm is bounded by the operator norm. -/
theorem tracialL2Norm_le_norm {τ : M →ₚ[ℂ] ℂ} (hτ1 : τ 1 = 1) (x : M) :
    tracialL2Norm τ x ≤ ‖x‖ := by
  rw [tracialL2Norm_eq_norm_toGNS]; exact norm_toGNS_le hτ1 x

/-- Cauchy–Schwarz bound $|\tau(x)| \le \|x\|_{2,\tau}$ for any state `τ` (`τ 1 = 1`). -/
theorem norm_apply_le_tracialL2Norm {τ : M →ₚ[ℂ] ℂ} (hτ1 : τ 1 = 1) (x : M) :
    ‖τ x‖ ≤ tracialL2Norm τ x := by
  have h1 : τ x = ⟪τ.toGNS (1 : M), τ.toGNS x⟫_ℂ := by rw [inner_toGNS, star_one, one_mul]
  rw [h1, tracialL2Norm_eq_norm_toGNS]
  calc ‖⟪τ.toGNS (1 : M), τ.toGNS x⟫_ℂ‖
      ≤ ‖τ.toGNS (1 : M)‖ * ‖τ.toGNS x‖ := norm_inner_le_norm _ _
    _ = ‖τ.toGNS x‖ := by rw [← tracialL2Norm_eq_norm_toGNS, tracialL2Norm_one hτ1, one_mul]

/-- On the group von Neumann algebra $L(G)$, the tracial $L^2$-norm agrees with
$\|x \delta_1\|_{\ell^2(G)}$. -/
theorem tracialL2Norm_groupTrace_eq_norm_apply_delta {G : Type*} [Group G]
    (x : groupVonNeumannAlgebra G) :
    tracialL2Norm (groupTrace G) x = ‖x.1 (groupDelta (1 : G))‖ := by
  rw [tracialL2Norm_def, groupTrace_apply]
  have h1 : ⟪groupDelta (1 : G), (star x * x).1 (groupDelta (1 : G))⟫_ℂ =
      ⟪x.1 (groupDelta (1 : G)), x.1 (groupDelta (1 : G))⟫_ℂ := by
    change ⟪groupDelta (1 : G), (star x.1 * x.1) (groupDelta (1 : G))⟫_ℂ = _
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hre : (⟪x.1 (groupDelta (1 : G)), x.1 (groupDelta (1 : G))⟫_ℂ).re =
      ‖x.1 (groupDelta (1 : G))‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) (x.1 (groupDelta (1 : G))))
  rw [h1, hre, Real.sqrt_sq (norm_nonneg _)]

end TracialL2Norm

/-! ### Section 2: Continuous First-Order Logic of Tracial von Neumann Algebras -/

section ContinuousLogic

/-- Inductive syntax of $n$-ary $*$-algebra terms in the continuous language of tracial von
Neumann algebras. -/
inductive TracialTerm (n : ℕ) : Type
  | var (i : Fin n) | zero | one | add (t₁ t₂ : TracialTerm n) | sub (t₁ t₂ : TracialTerm n)
  | mul (t₁ t₂ : TracialTerm n) | star (t : TracialTerm n) | smul (c : ℂ) (t : TracialTerm n)

namespace TracialTerm

/-- Evaluation of an $n$-ary $*$-algebra term at a tuple `v : Fin n → A`. -/
def eval {A : Type*} [Ring A] [Star A] [SMul ℂ A] {n : ℕ} (v : Fin n → A) : TracialTerm n → A
  | var i => v i | zero => 0 | one => 1 | add t₁ t₂ => eval v t₁ + eval v t₂
  | sub t₁ t₂ => eval v t₁ - eval v t₂ | mul t₁ t₂ => eval v t₁ * eval v t₂
  | star t => Star.star (eval v t) | smul c t => c • eval v t

@[simp] lemma eval_var {A : Type*} [Ring A] [Star A] [SMul ℂ A] {n : ℕ} (v : Fin n → A)
    (i : Fin n) : (var i).eval v = v i := rfl

@[simp] lemma eval_zero {A : Type*} [Ring A] [Star A] [SMul ℂ A] {n : ℕ} (v : Fin n → A) :
    (zero : TracialTerm n).eval v = 0 := rfl

@[simp] lemma eval_one {A : Type*} [Ring A] [Star A] [SMul ℂ A] {n : ℕ} (v : Fin n → A) :
    (one : TracialTerm n).eval v = 1 := rfl

@[simp] lemma eval_add {A : Type*} [Ring A] [Star A] [SMul ℂ A] {n : ℕ} (v : Fin n → A)
    (t₁ t₂ : TracialTerm n) : (add t₁ t₂).eval v = t₁.eval v + t₂.eval v := rfl

@[simp] lemma eval_sub {A : Type*} [Ring A] [Star A] [SMul ℂ A] {n : ℕ} (v : Fin n → A)
    (t₁ t₂ : TracialTerm n) : (sub t₁ t₂).eval v = t₁.eval v - t₂.eval v := rfl

@[simp] lemma eval_mul {A : Type*} [Ring A] [Star A] [SMul ℂ A] {n : ℕ} (v : Fin n → A)
    (t₁ t₂ : TracialTerm n) : (mul t₁ t₂).eval v = t₁.eval v * t₂.eval v := rfl

@[simp] lemma eval_star {A : Type*} [Ring A] [Star A] [SMul ℂ A] {n : ℕ} (v : Fin n → A)
    (t : TracialTerm n) : (star t).eval v = Star.star (t.eval v) := rfl

@[simp] lemma eval_smul {A : Type*} [Ring A] [Star A] [SMul ℂ A] {n : ℕ} (v : Fin n → A)
    (c : ℂ) (t : TracialTerm n) : (smul c t).eval v = c • t.eval v := rfl

/-- Unital $*$-algebra homomorphisms commute with term evaluation. -/
lemma eval_map {A B : Type*} [Ring A] [Star A] [Algebra ℂ A]
    [Ring B] [Star B] [Algebra ℂ B] (φ : A →⋆ₐ[ℂ] B) {n : ℕ}
    (v : Fin n → A) (t : TracialTerm n) : t.eval (φ ∘ v) = φ (t.eval v) := by
  induction t with
  | var _ => rfl | zero => exact (map_zero φ).symm | one => exact (map_one φ).symm
  | add _ _ ih₁ ih₂ => simp only [eval_add, ih₁, ih₂, map_add]
  | sub _ _ ih₁ ih₂ => simp only [eval_sub, ih₁, ih₂, map_sub]
  | mul _ _ ih₁ ih₂ => simp only [eval_mul, ih₁, ih₂, map_mul]
  | star _ ih => simp only [eval_star, ih, map_star]
  | smul _ _ ih => simp only [eval_smul, ih, map_smul]

/-- Uniform operator-norm bound on `t.eval v` depending only on the term and coordinate bounds. -/
lemma exists_norm_bound : ∀ {n : ℕ} (t : TracialTerm n) (R : Fin n → ℝ≥0),
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {A : Type*} [CStarAlgebra A] (v : Fin n → A),
      (∀ i, ‖v i‖ ≤ R i) → ‖t.eval v‖ ≤ B
  | _, var i, R => ⟨R i, (R i).coe_nonneg, fun _ hv ↦ hv i⟩
  | _, zero, _ => ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  | _, one, _ => ⟨1, zero_le_one, fun {A} _ _ ↦ by
      by_cases hA : Nontrivial A
      · simp
      · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA
        simp [Subsingleton.elim (1 : A) 0]⟩
  | _, add t₁ t₂, R => by
      obtain ⟨B₁, hB₁, h₁⟩ := exists_norm_bound t₁ R
      obtain ⟨B₂, hB₂, h₂⟩ := exists_norm_bound t₂ R
      exact ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun v hv ↦
        (norm_add_le _ _).trans (add_le_add (h₁ v hv) (h₂ v hv))⟩
  | _, sub t₁ t₂, R => by
      obtain ⟨B₁, hB₁, h₁⟩ := exists_norm_bound t₁ R
      obtain ⟨B₂, hB₂, h₂⟩ := exists_norm_bound t₂ R
      exact ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun v hv ↦
        (norm_sub_le _ _).trans (add_le_add (h₁ v hv) (h₂ v hv))⟩
  | _, mul t₁ t₂, R => by
      obtain ⟨B₁, hB₁, h₁⟩ := exists_norm_bound t₁ R
      obtain ⟨B₂, hB₂, h₂⟩ := exists_norm_bound t₂ R
      exact ⟨B₁ * B₂, mul_nonneg hB₁ hB₂, fun v hv ↦
        (norm_mul_le _ _).trans (mul_le_mul (h₁ v hv) (h₂ v hv) (norm_nonneg _) hB₁)⟩
  | _, star t, R => by
      obtain ⟨B, hB, h⟩ := exists_norm_bound t R; exact ⟨B, hB, fun v hv ↦ by simpa using h v hv⟩
  | _, smul c t, R => by
      obtain ⟨B, hB, h⟩ := exists_norm_bound t R
      exact ⟨‖c‖ * B, mul_nonneg (norm_nonneg c) hB, fun v hv ↦ by
        rw [eval_smul, norm_smul]; exact mul_le_mul_of_nonneg_left (h v hv) (norm_nonneg c)⟩

end TracialTerm

/-- Inductive syntax of $n$-ary continuous first-order formulas for tracial von Neumann algebras
(Farah–Hart–Sherman). -/
inductive TracialFormula : ℕ → Type
  | dist₂ {n : ℕ} (t₁ t₂ : TracialTerm n) : TracialFormula n
  | reTrace {n : ℕ} (t : TracialTerm n) : TracialFormula n
  | imTrace {n : ℕ} (t : TracialTerm n) : TracialFormula n
  | connective {n k : ℕ} (u : (Fin k → ℝ) → ℝ) (hu : Continuous u)
      (φs : Fin k → TracialFormula n) : TracialFormula n
  | supBall {n : ℕ} (r : ℝ≥0) (φ : TracialFormula (n + 1)) : TracialFormula n
  | infBall {n : ℕ} (r : ℝ≥0) (φ : TracialFormula (n + 1)) : TracialFormula n

namespace TracialFormula

/-- Real-valued semantics of continuous tracial formulas on `(M, τ)`. -/
noncomputable def eval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {n : ℕ} (φ : TracialFormula n) (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
    (v : Fin n → M) : ℝ :=
  match φ with
  | dist₂ t₁ t₂ => tracialL2Norm τ (t₁.eval v - t₂.eval v)
  | reTrace t => (τ (t.eval v)).re
  | imTrace t => (τ (t.eval v)).im
  | connective u _ φs => u (fun j ↦ (φs j).eval M τ v)
  | supBall r φ => sSup ((fun x : M ↦ φ.eval M τ (Fin.snoc v x)) '' {x : M | ‖x‖ ≤ r})
  | infBall r φ => sInf ((fun x : M ↦ φ.eval M τ (Fin.snoc v x)) '' {x : M | ‖x‖ ≤ r})

@[simp] lemma eval_dist₂ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (t₁ t₂ : TracialTerm n) (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
    (v : Fin n → M) : (dist₂ t₁ t₂).eval M τ v = tracialL2Norm τ (t₁.eval v - t₂.eval v) := rfl

@[simp] lemma eval_reTrace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (t : TracialTerm n) (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
    (v : Fin n → M) : (reTrace t).eval M τ v = (τ (t.eval v)).re := rfl

@[simp] lemma eval_imTrace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (t : TracialTerm n) (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
    (v : Fin n → M) : (imTrace t).eval M τ v = (τ (t.eval v)).im := rfl

@[simp] lemma eval_connective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n k : ℕ} (u : (Fin k → ℝ) → ℝ) (hu : Continuous u)
    (φs : Fin k → TracialFormula n) (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) (v : Fin n → M) :
    (connective u hu φs).eval M τ v = u (fun j ↦ (φs j).eval M τ v) := rfl

@[simp] lemma eval_supBall {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (r : ℝ≥0) (φ : TracialFormula (n + 1)) (M : VonNeumannAlgebra H)
    (τ : M →ₚ[ℂ] ℂ) (v : Fin n → M) :
    (supBall r φ).eval M τ v =
      sSup ((fun x : M ↦ φ.eval M τ (Fin.snoc v x)) '' {x : M | ‖x‖ ≤ r}) := rfl

@[simp] lemma eval_infBall {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (r : ℝ≥0) (φ : TracialFormula (n + 1)) (M : VonNeumannAlgebra H)
    (τ : M →ₚ[ℂ] ℂ) (v : Fin n → M) :
    (infBall r φ).eval M τ v =
      sInf ((fun x : M ↦ φ.eval M τ (Fin.snoc v x)) '' {x : M | ‖x‖ ≤ r}) := rfl

/-- Every operator-norm ball image `{φ.eval M τ (Fin.snoc v x) | ‖x‖ ≤ r}` is nonempty. -/
lemma nonempty_eval_ball {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (φ : TracialFormula (n + 1)) (M : VonNeumannAlgebra H)
    (τ : M →ₚ[ℂ] ℂ) (r : ℝ≥0) (v : Fin n → M) :
    ((fun x : M ↦ φ.eval M τ (Fin.snoc v x)) '' {x : M | ‖x‖ ≤ r}).Nonempty :=
  ⟨φ.eval M τ (Fin.snoc v 0), 0, by simp, rfl⟩

private lemma snoc_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {n : ℕ} {R : Fin n → ℝ≥0} {r : ℝ≥0}
    {v : Fin n → M} {x : M} (hv : ∀ i, ‖v i‖ ≤ R i) (hx : ‖x‖ ≤ r) :
    ∀ i : Fin (n + 1),
      ‖Fin.snoc (α := fun _ ↦ M) v x i‖ ≤ (Fin.snoc (α := fun _ ↦ ℝ≥0) R r i : ℝ) := by
  intro i
  induction i using Fin.lastCases with
  | last => simpa using hx
  | cast j => simpa using hv j

/-- Uniform bound on `φ.eval M τ v` over all concrete tracial von Neumann algebras `(M, τ)`
satisfying `τ 1 = 1` and all tuples `v` inside the product of operator-norm balls of radii `R`. -/
theorem exists_uniform_bound : ∀ {n : ℕ} (φ : TracialFormula n) (R : Fin n → ℝ≥0),
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ), τ 1 = 1 → ∀ v : Fin n → M,
        (∀ i, ‖v i‖ ≤ R i) → |φ.eval M τ v| ≤ B
  | _, dist₂ t₁ t₂, R => by
      obtain ⟨B₁, hB₁, h₁⟩ := t₁.exists_norm_bound R
      obtain ⟨B₂, hB₂, h₂⟩ := t₂.exists_norm_bound R
      refine ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun M τ hτ1 v hv ↦ ?_⟩
      rw [eval_dist₂, abs_of_nonneg (tracialL2Norm_nonneg τ _)]
      exact (tracialL2Norm_le_norm hτ1 _).trans <|
        (norm_sub_le _ _).trans (add_le_add (h₁ v hv) (h₂ v hv))
  | _, reTrace t, R => by
      obtain ⟨B, hB, h⟩ := t.exists_norm_bound R
      exact ⟨B, hB, fun M τ hτ1 v hv ↦ (Complex.abs_re_le_norm _).trans <|
        (norm_apply_le_tracialL2Norm hτ1 _).trans <| (tracialL2Norm_le_norm hτ1 _).trans (h v hv)⟩
  | _, imTrace t, R => by
      obtain ⟨B, hB, h⟩ := t.exists_norm_bound R
      exact ⟨B, hB, fun M τ hτ1 v hv ↦ (Complex.abs_im_le_norm _).trans <|
        (norm_apply_le_tracialL2Norm hτ1 _).trans <| (tracialL2Norm_le_norm hτ1 _).trans (h v hv)⟩
  | _, connective (k := k) u hu φs, R => by
      choose Bs _ hBs using fun j : Fin k ↦ exists_uniform_bound (φs j) R
      let Bmax : ℝ := Finset.univ.fold max 0 Bs
      have hle_Bmax : ∀ j : Fin k, Bs j ≤ Bmax := fun j ↦ by
        have hfold : ∀ (s : Finset (Fin k)), j ∈ s → Bs j ≤ s.fold max 0 Bs := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
              intro hj; rw [Finset.fold_insert ha]
              exact (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ le_max_left _ _)
                fun hj' ↦ le_max_of_le_right (ih hj')
        exact hfold Finset.univ (Finset.mem_univ j)
      let K : Set (Fin k → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-Bmax) Bmax
      obtain ⟨C, hC⟩ :=
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image hu).isBounded.subset_closedBall 0
      refine ⟨max C 0, le_max_right _ _, fun M τ hτ1 v hv ↦ ?_⟩
      have hball : u (fun j ↦ (φs j).eval M τ v) ∈ Metric.closedBall (0 : ℝ) C :=
        hC ⟨_, fun j _ ↦ abs_le.mp ((hBs j M τ hτ1 v hv).trans (hle_Bmax j)), rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
      exact hball.trans (le_max_left _ _)
  | _, supBall r φ, R => by
      obtain ⟨B, hB, h⟩ := exists_uniform_bound φ (Fin.snoc R r)
      refine ⟨B, hB, fun M τ hτ1 v hv ↦ ?_⟩
      let S := (fun x : M ↦ φ.eval M τ (Fin.snoc v x)) '' {x : M | ‖x‖ ≤ r}
      have hSne : S.Nonempty := nonempty_eval_ball φ M τ r v
      have hS_bound : ∀ y ∈ S, -B ≤ y ∧ y ≤ B := by
        rintro _ ⟨x, hx, rfl⟩; exact abs_le.mp (h M τ hτ1 (Fin.snoc v x) (snoc_norm_le hv hx))
      rw [eval_supBall, abs_le]; obtain ⟨y₀, hy₀⟩ := hSne
      exact ⟨(hS_bound y₀ hy₀).1.trans (le_csSup ⟨B, fun y hy ↦ (hS_bound y hy).2⟩ hy₀),
        csSup_le ⟨y₀, hy₀⟩ fun y hy ↦ (hS_bound y hy).2⟩
  | _, infBall r φ, R => by
      obtain ⟨B, hB, h⟩ := exists_uniform_bound φ (Fin.snoc R r)
      refine ⟨B, hB, fun M τ hτ1 v hv ↦ ?_⟩
      let S := (fun x : M ↦ φ.eval M τ (Fin.snoc v x)) '' {x : M | ‖x‖ ≤ r}
      have hSne : S.Nonempty := nonempty_eval_ball φ M τ r v
      have hS_bound : ∀ y ∈ S, -B ≤ y ∧ y ≤ B := by
        rintro _ ⟨x, hx, rfl⟩; exact abs_le.mp (h M τ hτ1 (Fin.snoc v x) (snoc_norm_le hv hx))
      rw [eval_infBall, abs_le]; obtain ⟨y₀, hy₀⟩ := hSne
      exact ⟨le_csInf ⟨y₀, hy₀⟩ fun y hy ↦ (hS_bound y hy).1,
        (csInf_le ⟨-B, fun y hy ↦ (hS_bound y hy).1⟩ hy₀).trans (hS_bound y₀ hy₀).2⟩

/-- Boundedness above of the ball-quantification image for `TracialFormula.eval`. -/
theorem bddAbove_eval_ball {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (φ : TracialFormula (n + 1)) (M : VonNeumannAlgebra H)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (r : ℝ≥0) (v : Fin n → M) :
    BddAbove ((fun x : M ↦ φ.eval M τ (Fin.snoc v x)) '' {x : M | ‖x‖ ≤ r}) := by
  obtain ⟨B, _, hB⟩ := φ.exists_uniform_bound (Fin.snoc (fun i ↦ ⟨‖v i‖, norm_nonneg _⟩) r)
  exact ⟨B, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hB M τ hτ.map_one (Fin.snoc v x)
    (snoc_norm_le (fun _ ↦ le_rfl) hx))).2⟩

/-- Boundedness below of the ball-quantification image for `TracialFormula.eval`. -/
theorem bddBelow_eval_ball {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (φ : TracialFormula (n + 1)) (M : VonNeumannAlgebra H)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (r : ℝ≥0) (v : Fin n → M) :
    BddBelow ((fun x : M ↦ φ.eval M τ (Fin.snoc v x)) '' {x : M | ‖x‖ ≤ r}) := by
  obtain ⟨B, _, hB⟩ := φ.exists_uniform_bound (Fin.snoc (fun i ↦ ⟨‖v i‖, norm_nonneg _⟩) r)
  exact ⟨-B, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hB M τ hτ.map_one (Fin.snoc v x)
    (snoc_norm_le (fun _ ↦ le_rfl) hx))).1⟩

/-- For any tracial state `τ` and any `x` in the closed ball of radius `r`, the evaluation of
`φ` at `Fin.snoc v x` is bounded above by `(supBall r φ).eval M τ v`. -/
lemma le_supBall_eval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {n : ℕ} {φ : TracialFormula (n + 1)} {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) {r : ℝ≥0} {v : Fin n → M} {x : M} (hx : ‖x‖ ≤ r) :
    φ.eval M τ (Fin.snoc v x) ≤ (supBall r φ).eval M τ v :=
  le_csSup (φ.bddAbove_eval_ball M hτ r v) ⟨x, hx, rfl⟩

/-- If `c` bounds `φ.eval M τ (Fin.snoc v x)` for all `x : M` with `‖x‖ ≤ r`, then
`(supBall r φ).eval M τ v ≤ c`. -/
lemma supBall_eval_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {n : ℕ} {φ : TracialFormula (n + 1)} {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ)
    {r : ℝ≥0} {v : Fin n → M} {c : ℝ}
    (hc : ∀ x : M, ‖x‖ ≤ r → φ.eval M τ (Fin.snoc v x) ≤ c) :
    (supBall r φ).eval M τ v ≤ c :=
  csSup_le (nonempty_eval_ball φ M τ r v) (by rintro _ ⟨x, hx, rfl⟩; exact hc x hx)

/-- For any tracial state `τ` and any `x` in the closed ball of radius `r`,
`(infBall r φ).eval M τ v` is bounded above by `φ.eval M τ (Fin.snoc v x)`. -/
lemma infBall_eval_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {n : ℕ} {φ : TracialFormula (n + 1)} {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) {r : ℝ≥0} {v : Fin n → M} {x : M} (hx : ‖x‖ ≤ r) :
    (infBall r φ).eval M τ v ≤ φ.eval M τ (Fin.snoc v x) :=
  csInf_le (φ.bddBelow_eval_ball M hτ r v) ⟨x, hx, rfl⟩

/-- If `c` is a lower bound for `φ.eval M τ (Fin.snoc v x)` over all `x : M` with `‖x‖ ≤ r`,
then `c ≤ (infBall r φ).eval M τ v`. -/
lemma le_infBall_eval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {n : ℕ} {φ : TracialFormula (n + 1)} {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ)
    {r : ℝ≥0} {v : Fin n → M} {c : ℝ}
    (hc : ∀ x : M, ‖x‖ ≤ r → c ≤ φ.eval M τ (Fin.snoc v x)) :
    c ≤ (infBall r φ).eval M τ v :=
  le_csInf (nonempty_eval_ball φ M τ r v) (by rintro _ ⟨x, hx, rfl⟩; exact hc x hx)

private lemma eval_ball_image_congr {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {τ₁ : M₁ →ₚ[ℂ] ℂ} {M₂ : VonNeumannAlgebra H₂} {τ₂ : M₂ →ₚ[ℂ] ℂ}
    (e : M₁ ≃⋆ₐ[ℂ] M₂) {n : ℕ} (φ : TracialFormula (n + 1)) (r : ℝ≥0) (v : Fin n → M₁)
    (ih : ∀ w : Fin (n + 1) → M₁, φ.eval M₂ τ₂ (e ∘ w) = φ.eval M₁ τ₁ w) :
    ((fun y : M₂ ↦ φ.eval M₂ τ₂ (Fin.snoc (e ∘ v) y)) '' {y : M₂ | ‖y‖ ≤ r}) =
      ((fun x : M₁ ↦ φ.eval M₁ τ₁ (Fin.snoc v x)) '' {x : M₁ | ‖x‖ ≤ r}) := by
  ext a; constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨e.symm y,
      (NonUnitalStarAlgHom.norm_apply_le e.symm.toNonUnitalStarAlgHom y).trans hy, ?_⟩
    dsimp only; rw [← ih (Fin.snoc v (e.symm y))]
    congr 1; ext i; induction i using Fin.lastCases with | last => simp | cast j => simp
  · rintro ⟨x, hx, rfl⟩
    refine ⟨e x, (NonUnitalStarAlgHom.norm_apply_le e.toNonUnitalStarAlgHom x).trans hx, ?_⟩
    dsimp only; rw [← ih (Fin.snoc v x)]
    congr 1; ext i; induction i using Fin.lastCases with | last => simp | cast j => simp

/-- Trace-preserving unital $*$-algebra isomorphisms preserve the evaluation of every continuous
tracial formula. -/
theorem eval_congr_starAlgEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {τ₁ : M₁ →ₚ[ℂ] ℂ} {M₂ : VonNeumannAlgebra H₂} {τ₂ : M₂ →ₚ[ℂ] ℂ}
    (e : M₁ ≃⋆ₐ[ℂ] M₂) (he : ∀ x : M₁, τ₂ (e x) = τ₁ x) :
    ∀ {n : ℕ} (φ : TracialFormula n) (v : Fin n → M₁), φ.eval M₂ τ₂ (e ∘ v) = φ.eval M₁ τ₁ v
  | _, dist₂ t₁ t₂, v => by
      simp only [eval_dist₂, tracialL2Norm_def,
        show (e : M₁ → M₂) ∘ v = e.toStarAlgHom ∘ v from rfl, TracialTerm.eval_map e.toStarAlgHom]
      rw [← map_sub e.toStarAlgHom, ← map_star e.toStarAlgHom, ← map_mul e.toStarAlgHom]
      exact congrArg (fun z : ℂ ↦ Real.sqrt z.re) (he _)
  | _, reTrace t, v => by
      simp only [eval_reTrace, show (e : M₁ → M₂) ∘ v = e.toStarAlgHom ∘ v from rfl,
        TracialTerm.eval_map e.toStarAlgHom]; exact congrArg Complex.re (he _)
  | _, imTrace t, v => by
      simp only [eval_imTrace, show (e : M₁ → M₂) ∘ v = e.toStarAlgHom ∘ v from rfl,
        TracialTerm.eval_map e.toStarAlgHom]; exact congrArg Complex.im (he _)
  | _, connective u _ φs, v => by
      simp only [eval_connective]; congr 1; funext j; exact eval_congr_starAlgEquiv e he (φs j) v
  | _, supBall r φ, v => by
      simp only [eval_supBall, eval_ball_image_congr e φ r v (eval_congr_starAlgEquiv e he φ)]
  | _, infBall r φ, v => by
      simp only [eval_infBall, eval_ball_image_congr e φ r v (eval_congr_starAlgEquiv e he φ)]

end TracialFormula

/-- A continuous sentence in the language of tracial von Neumann algebras is a closed
(`0`-ary) `TracialFormula`. -/
abbrev TracialSentence : Type := TracialFormula 0

/-- Evaluation of a continuous tracial sentence on `(M, τ)`. -/
noncomputable def TracialSentence.eval
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : TracialSentence) (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) : ℝ :=
  TracialFormula.eval σ M τ Fin.elim0

/-- Definitional unfolding of `TracialSentence.eval`. -/
lemma tracialSentence_eval_def
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : TracialSentence) (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) :
    σ.eval M τ = TracialFormula.eval σ M τ Fin.elim0 := rfl

/-- Elementary equivalence of tracial von Neumann algebras $(M_1, \tau_1) \equiv (M_2, \tau_2)$
in continuous first-order logic: all continuous tracial sentences evaluate identically. -/
def TracialElemEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (M₁ : VonNeumannAlgebra H₁) (τ₁ : M₁ →ₚ[ℂ] ℂ)
    (M₂ : VonNeumannAlgebra H₂) (τ₂ : M₂ →ₚ[ℂ] ℂ) : Prop :=
  ∀ σ : TracialSentence, σ.eval M₁ τ₁ = σ.eval M₂ τ₂

/-- Definitional unfolding of `VonNeumannAlgebra.TracialElemEquiv`. -/
lemma tracialElemEquiv_def {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (M₁ : VonNeumannAlgebra H₁) (τ₁ : M₁ →ₚ[ℂ] ℂ) (M₂ : VonNeumannAlgebra H₂) (τ₂ : M₂ →ₚ[ℂ] ℂ) :
    TracialElemEquiv M₁ τ₁ M₂ τ₂ = (∀ σ : TracialSentence, σ.eval M₁ τ₁ = σ.eval M₂ τ₂) := rfl

/-- Defining equivalence for `VonNeumannAlgebra.TracialElemEquiv`. -/
lemma tracialElemEquiv_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {τ₁ : M₁ →ₚ[ℂ] ℂ} {M₂ : VonNeumannAlgebra H₂} {τ₂ : M₂ →ₚ[ℂ] ℂ} :
    TracialElemEquiv M₁ τ₁ M₂ τ₂ ↔ ∀ σ : TracialSentence, σ.eval M₁ τ₁ = σ.eval M₂ τ₂ := Iff.rfl

namespace TracialElemEquiv

/-- Reflexivity of `TracialElemEquiv`. -/
lemma refl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) : TracialElemEquiv M τ M τ := fun _ ↦ rfl

/-- Symmetry of `TracialElemEquiv`. -/
lemma symm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {τ₁ : M₁ →ₚ[ℂ] ℂ} {M₂ : VonNeumannAlgebra H₂} {τ₂ : M₂ →ₚ[ℂ] ℂ}
    (h : TracialElemEquiv M₁ τ₁ M₂ τ₂) : TracialElemEquiv M₂ τ₂ M₁ τ₁ := fun σ ↦ (h σ).symm

/-- Transitivity of `TracialElemEquiv`. -/
lemma trans {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    {M₁ : VonNeumannAlgebra H₁} {τ₁ : M₁ →ₚ[ℂ] ℂ} {M₂ : VonNeumannAlgebra H₂} {τ₂ : M₂ →ₚ[ℂ] ℂ}
    {M₃ : VonNeumannAlgebra H₃} {τ₃ : M₃ →ₚ[ℂ] ℂ}
    (h₁₂ : TracialElemEquiv M₁ τ₁ M₂ τ₂) (h₂₃ : TracialElemEquiv M₂ τ₂ M₃ τ₃) :
    TracialElemEquiv M₁ τ₁ M₃ τ₃ := fun σ ↦ (h₁₂ σ).trans (h₂₃ σ)

/-- Trace-preserving unital $*$-algebra isomorphisms induce continuous elementary equivalence. -/
theorem of_starAlgEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {τ₁ : M₁ →ₚ[ℂ] ℂ} {M₂ : VonNeumannAlgebra H₂} {τ₂ : M₂ →ₚ[ℂ] ℂ}
    (e : M₁ ≃⋆ₐ[ℂ] M₂) (he : ∀ x : M₁, τ₂ (e x) = τ₁ x) :
    TracialElemEquiv M₁ τ₁ M₂ τ₂ := fun σ ↦ by
  have hcomp : (e ∘ Fin.elim0 : Fin 0 → M₂) = Fin.elim0 := funext fun i ↦ i.elim0
  rw [tracialSentence_eval_def, tracialSentence_eval_def,
    ← TracialFormula.eval_congr_starAlgEquiv e he σ Fin.elim0, hcomp]

end TracialElemEquiv

end ContinuousLogic

/-! ### Section 3: Property Gamma and Farah–Hart–Sherman Sentences -/

section PropertyGamma

/-- A von Neumann algebra `M` equipped with a positive linear functional `τ : M →ₚ[ℂ] ℂ`
satisfies Murray–von Neumann **Property $\Gamma$** if for every finite subset `F ⊆ M` and `ε > 0`,
there exists a unitary `u ∈ M` with `τ u = 0` that `ε`-almost commutes with `F` in
`tracialL2Norm τ`. -/
def HasPropertyGamma {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) : Prop :=
  ∀ (F : Finset M) (ε : ℝ), 0 < ε →
    ∃ u : M, star u * u = 1 ∧ u * star u = 1 ∧ τ u = 0 ∧
      ∀ x ∈ F, tracialL2Norm τ (u * x - x * u) < ε

/-- Definitional unfolding of `VonNeumannAlgebra.HasPropertyGamma`. -/
lemma hasPropertyGamma_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) :
    HasPropertyGamma M τ =
      (∀ (F : Finset M) (ε : ℝ), 0 < ε →
        ∃ u : M, star u * u = 1 ∧ u * star u = 1 ∧ τ u = 0 ∧
          ∀ x ∈ F, tracialL2Norm τ (u * x - x * u) < ε) := rfl

/-- Defining equivalence for `VonNeumannAlgebra.HasPropertyGamma`. -/
lemma hasPropertyGamma_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} :
    HasPropertyGamma M τ ↔
      ∀ (F : Finset M) (ε : ℝ), 0 < ε →
        ∃ u : M, star u * u = 1 ∧ u * star u = 1 ∧ τ u = 0 ∧
          ∀ x ∈ F, tracialL2Norm τ (u * x - x * u) < ε := Iff.rfl

/-- Property $\Gamma$ is invariant under trace-preserving unital $*$-algebra isomorphisms. -/
theorem HasPropertyGamma.of_starAlgEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {τ₁ : M₁ →ₚ[ℂ] ℂ} {M₂ : VonNeumannAlgebra H₂} {τ₂ : M₂ →ₚ[ℂ] ℂ}
    (e : M₁ ≃⋆ₐ[ℂ] M₂) (he : ∀ x : M₁, τ₂ (e x) = τ₁ x)
    (hγ : HasPropertyGamma M₁ τ₁) : HasPropertyGamma M₂ τ₂ := by
  intro F ε hε; classical
  obtain ⟨u, hu1, hu2, hτu, hcomm⟩ := hγ (F.image e.symm) ε hε
  let φ := e.toStarAlgHom
  refine ⟨φ u, by rw [← map_star φ, ← map_mul φ, hu1, map_one φ],
    by rw [← map_star φ, ← map_mul φ, hu2, map_one φ],
    by change τ₂ (e u) = 0; rw [he, hτu], fun y hy ↦ ?_⟩
  have heq : φ u * y - y * φ u = φ (u * e.symm y - e.symm y * u) := by
    rw [map_sub φ, map_mul φ, map_mul φ]
    change φ u * y - y * φ u = φ u * e (e.symm y) - e (e.symm y) * φ u
    rw [e.apply_symm_apply]
  have h1 : tracialL2Norm τ₂ (φ u * y - y * φ u) =
      tracialL2Norm τ₁ (u * e.symm y - e.symm y * u) := by
    rw [heq, tracialL2Norm_def, tracialL2Norm_def, ← map_star φ, ← map_mul φ]
    exact congrArg (fun z : ℂ ↦ Real.sqrt z.re) (he _)
  rw [h1]; exact hcomm (e.symm y) (Finset.mem_image_of_mem _ hy)

/-- Iterated supremum over $k$ unit-ball variables producing a closed sentence. -/
def supBallN : (k : ℕ) → TracialFormula k → TracialFormula 0
  | 0, φ => φ
  | k + 1, φ => supBallN k (TracialFormula.supBall 1 φ)

/-- Base case of `supBallN` at `0` variables. -/
@[simp] lemma supBallN_zero (φ : TracialFormula 0) : supBallN 0 φ = φ := rfl

/-- Recursive step of `supBallN` peeling off an outer unit-ball supremum quantifier. -/
@[simp] lemma supBallN_succ (k : ℕ) (φ : TracialFormula (k + 1)) :
    supBallN (k + 1) φ = supBallN k (TracialFormula.supBall 1 φ) := rfl

/-- If `c` bounds `φ.eval M τ w` for all `k`-tuples `w` in the closed unit ball (`‖w j‖ ≤ 1`),
then `(supBallN k φ).eval M τ Fin.elim0 ≤ c`. -/
lemma supBallN_eval_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : ∀ (k : ℕ) (φ : TracialFormula k)
    (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) (c : ℝ),
    (∀ w : Fin k → M, (∀ j : Fin k, ‖w j‖ ≤ 1) → φ.eval M τ w ≤ c) →
    (supBallN k φ).eval M τ Fin.elim0 ≤ c
  | 0, _, _, _, _, hc => hc Fin.elim0 fun j ↦ j.elim0
  | k + 1, φ, M, τ, c, hc =>
      supBallN_eval_le k (.supBall 1 φ) M τ c fun w' hw' ↦
        TracialFormula.supBall_eval_le τ fun x hx ↦ hc (Fin.snoc w' x) fun j ↦ by
          induction j using Fin.lastCases with
          | last => simpa using hx
          | cast j₀ => simpa using hw' j₀

/-- For any tracial state `τ` and any `k`-tuple `w` in the closed unit ball (`‖w j‖ ≤ 1`),
`φ.eval M τ w ≤ (supBallN k φ).eval M τ Fin.elim0`. -/
lemma le_supBallN_eval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : ∀ (k : ℕ) (φ : TracialFormula k)
    (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ), τ.IsTracialState →
    ∀ w : Fin k → M, (∀ j : Fin k, ‖w j‖ ≤ 1) →
    φ.eval M τ w ≤ (supBallN k φ).eval M τ Fin.elim0
  | 0, _, _, _, _, w, _ => by rw [show w = Fin.elim0 from funext fun i ↦ i.elim0]; rfl
  | k + 1, φ, M, τ, hτ, w, hw => by
      let w' : Fin k → M := fun i ↦ w i.castSucc
      have hw_eq : w = Fin.snoc w' (w (Fin.last k)) := by
        ext i; induction i using Fin.lastCases with | last => simp | cast j => simp [w']
      exact (hw_eq ▸ TracialFormula.le_supBall_eval hτ (by simpa using hw (Fin.last k))).trans
        (le_supBallN_eval k (.supBall 1 φ) M τ hτ w' fun j ↦ hw j.castSucc)

/-- Finite maximum connective `x ↦ max (0, x_0, ..., x_{m-1})`. -/
def maxFin (m : ℕ) (x : Fin m → ℝ) : ℝ := Finset.univ.fold max 0 x

/-- Definitional unfolding of `VonNeumannAlgebra.maxFin`. -/
lemma maxFin_def (m : ℕ) (x : Fin m → ℝ) : maxFin m x = Finset.univ.fold max 0 x := rfl

/-- On an empty tuple (`0` coordinates), `maxFin 0 x` equals `0`. -/
@[simp] theorem maxFin_zero (x : Fin 0 → ℝ) : maxFin 0 x = 0 := by
  simp [maxFin_def]

/-- Continuity of the finite maximum connective `maxFin m : (Fin m → ℝ) → ℝ`. -/
lemma continuous_maxFin (m : ℕ) : Continuous (maxFin m) := by
  have h : ∀ s : Finset (Fin m), Continuous (fun x : Fin m → ℝ ↦ s.fold max 0 x) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih => simp_rw [Finset.fold_insert ha]; exact (continuous_apply a).max ih
  exact h Finset.univ

private lemma maxFin_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ maxFin m x := by
  have h : ∀ s : Finset (Fin m), 0 ≤ s.fold max 0 x := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
  exact h Finset.univ

private lemma le_maxFin {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : x i ≤ maxFin m x := by
  have h : ∀ s : Finset (Fin m), i ∈ s → x i ≤ s.fold max 0 x := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        intro hi; rw [Finset.fold_insert ha]
        exact (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ le_max_left _ _)
          fun hi' ↦ le_max_of_le_right (ih hi')
  exact h Finset.univ (Finset.mem_univ i)

private lemma maxFin_le {m : ℕ} (x : Fin m → ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ i, x i ≤ c) :
    maxFin m x ≤ c := by
  have h : ∀ s : Finset (Fin m), (∀ i ∈ s, x i ≤ c) → s.fold max 0 x ≤ c := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simpa using hc0
    | @insert a s ha ih =>
        intro h'; rw [Finset.fold_insert ha]
        exact max_le (h' a (Finset.mem_insert_self a s))
          (ih fun i hi ↦ h' i (Finset.mem_insert_of_mem hi))
  exact h Finset.univ fun i _ ↦ hc i

/-- Quantifier-free body of the $k$-th Farah–Hart–Sherman Property $\Gamma$ sentence, measuring
unitarity of $u$, vanishing of $\tau(u)$, and $L^2$-commutation of $u$ with $x_0, \dots, x_{k-1}$.
-/
def propertyGammaBody (k : ℕ) : TracialFormula (k + 1) :=
  let uVar : TracialTerm (k + 1) := .var (Fin.last k)
  let xVar : Fin k → TracialTerm (k + 1) := fun i ↦ .var i.castSucc
  let fBase : Fin 4 → TracialFormula (k + 1) :=
    ![.dist₂ (.mul (.star uVar) uVar) .one, .dist₂ (.mul uVar (.star uVar)) .one,
      .connective (fun a ↦ |a 0|) (continuous_abs.comp (continuous_apply 0)) ![.reTrace uVar],
      .connective (fun a ↦ |a 0|) (continuous_abs.comp (continuous_apply 0)) ![.imTrace uVar]]
  let fComm : Fin k → TracialFormula (k + 1) :=
    fun i ↦ .dist₂ (.mul uVar (xVar i)) (.mul (xVar i) uVar)
  .connective (maxFin (4 + k)) (continuous_maxFin (4 + k)) (Fin.append fBase fComm)

/-- Definitional unfolding of `VonNeumannAlgebra.propertyGammaBody`. -/
lemma propertyGammaBody_def (k : ℕ) :
    propertyGammaBody k =
      let uVar : TracialTerm (k + 1) := .var (Fin.last k)
      let xVar : Fin k → TracialTerm (k + 1) := fun i ↦ .var i.castSucc
      let fBase : Fin 4 → TracialFormula (k + 1) :=
        ![.dist₂ (.mul (.star uVar) uVar) .one, .dist₂ (.mul uVar (.star uVar)) .one,
          .connective (fun a ↦ |a 0|) (continuous_abs.comp (continuous_apply 0)) ![.reTrace uVar],
          .connective (fun a ↦ |a 0|) (continuous_abs.comp (continuous_apply 0)) ![.imTrace uVar]]
      let fComm : Fin k → TracialFormula (k + 1) :=
        fun i ↦ .dist₂ (.mul uVar (xVar i)) (.mul (xVar i) uVar)
      .connective (maxFin (4 + k)) (continuous_maxFin (4 + k)) (Fin.append fBase fComm) := rfl

/-- Nonnegativity of `propertyGammaBody k` under any evaluation `(M, τ, w)`. -/
lemma propertyGammaBody_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (k : ℕ) (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
    (w : Fin (k + 1) → M) : 0 ≤ (propertyGammaBody k).eval M τ w :=
  maxFin_nonneg _

/-- Upper bound criterion for `(propertyGammaBody k).eval M τ (Fin.snoc x u)`: if `c ≥ 0`
bounds the unitarity errors, trace real/imaginary parts, and `L^2`-commutators with `x`, then
`(propertyGammaBody k).eval M τ (Fin.snoc x u) ≤ c`. -/
lemma propertyGammaBody_eval_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {k : ℕ} {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    {x : Fin k → M} {u : M} {c : ℝ} (hc0 : 0 ≤ c)
    (h1 : tracialL2Norm τ (star u * u - 1) ≤ c) (h2 : tracialL2Norm τ (u * star u - 1) ≤ c)
    (h3 : |(τ u).re| ≤ c) (h4 : |(τ u).im| ≤ c)
    (h5 : ∀ i : Fin k, tracialL2Norm τ (u * x i - x i * u) ≤ c) :
    (propertyGammaBody k).eval M τ (Fin.snoc x u) ≤ c := by
  unfold propertyGammaBody; rw [TracialFormula.eval_connective]
  refine maxFin_le _ hc0 fun j ↦ ?_
  induction j using Fin.addCases with
  | left i => fin_cases i <;> simpa using ‹_›
  | right i => simpa using h5 i

/-- Componentwise strict upper bounds extracted from
`(propertyGammaBody k).eval M τ (Fin.snoc x u) < c`. -/
lemma lt_of_propertyGammaBody_eval_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ} {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} {x : Fin k → M} {u : M} {c : ℝ}
    (h : (propertyGammaBody k).eval M τ (Fin.snoc x u) < c) :
    tracialL2Norm τ (star u * u - 1) < c ∧ tracialL2Norm τ (u * star u - 1) < c ∧
    |(τ u).re| < c ∧ |(τ u).im| < c ∧
    ∀ i : Fin k, tracialL2Norm τ (u * x i - x i * u) < c := by
  unfold propertyGammaBody at h; rw [TracialFormula.eval_connective] at h
  exact ⟨by simpa using (le_maxFin _ (Fin.castAdd k 0)).trans_lt h,
    by simpa using (le_maxFin _ (Fin.castAdd k 1)).trans_lt h,
    by simpa using (le_maxFin _ (Fin.castAdd k 2)).trans_lt h,
    by simpa using (le_maxFin _ (Fin.castAdd k 3)).trans_lt h,
    fun i ↦ by simpa using (le_maxFin _ (Fin.natAdd 4 i)).trans_lt h⟩

/-- The $k$-th Farah–Hart–Sherman continuous sentence axiomatizing Property $\Gamma$. -/
def propertyGammaSentence (k : ℕ) : TracialSentence :=
  supBallN k (.infBall 1 (propertyGammaBody k))

/-- Definitional unfolding of `VonNeumannAlgebra.propertyGammaSentence`. -/
lemma propertyGammaSentence_def (k : ℕ) :
    propertyGammaSentence k = supBallN k (.infBall 1 (propertyGammaBody k)) := rfl

/-- If `(M, τ)` is a tracial von Neumann algebra with Property $\Gamma$, then every
`propertyGammaSentence k` evaluates to `0` on `(M, τ)`. -/
theorem HasPropertyGamma.propertyGammaSentence_eval_eq_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hγ : HasPropertyGamma M τ) (k : ℕ) :
    (propertyGammaSentence k).eval M τ = 0 := by
  classical
  have hge0 : 0 ≤ (propertyGammaSentence k).eval M τ :=
    (TracialFormula.le_infBall_eval τ fun _ _ ↦ propertyGammaBody_nonneg k M τ _).trans
      (le_supBallN_eval k (.infBall 1 (propertyGammaBody k)) M τ hτ (fun _ ↦ 0) (fun _ ↦ by simp))
  have hle0 : (propertyGammaSentence k).eval M τ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add, propertyGammaSentence, tracialSentence_eval_def]
    refine supBallN_eval_le k (.infBall 1 (propertyGammaBody k)) M τ ε fun x _ ↦ ?_
    obtain ⟨u, hu1, hu2, hτu, hcomm⟩ := hγ (Finset.univ.image x) ε hε
    have hu_norm : ‖u‖ ≤ (1 : ℝ≥0) := by
      by_cases hH : Nontrivial H
      · have hsq : ‖u‖ ^ 2 = 1 := by rw [sq, ← CStarRing.norm_star_mul_self, hu1, norm_one]
        simpa using (show ‖u‖ ≤ 1 by nlinarith [norm_nonneg u])
      · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
        simp [Subsingleton.elim u 0]
    exact (TracialFormula.infBall_eval_le hτ hu_norm).trans <|
      propertyGammaBody_eval_le hε.le (by simp [hu1, hε.le]) (by simp [hu2, hε.le])
        (by simp [hτu, hε.le]) (by simp [hτu, hε.le])
        (fun i ↦ (hcomm (x i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).le)
  exact le_antisymm hle0 hge0

end PropertyGamma

/-! ### Section 4: Concrete `[Nontrivial]` Witnesses on $\mathbb{C}^2$ -/

section ConcreteWitnesses

private noncomputable def eFin2 (i : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single i (1 : ℂ)

private lemma eFin2_inner (i j : Fin 2) : ⟪eFin2 i, eFin2 j⟫_ℂ = if i = j then 1 else 0 := by
  dsimp only [eFin2]; rw [EuclideanSpace.inner_single_right, PiLp.single_apply]
  by_cases hij : i = j <;> simp [hij, Ne.symm]

private lemma eFin2_expand (v : EuclideanSpace ℂ (Fin 2)) :
    v = v.ofLp 0 • eFin2 0 + v.ofLp 1 • eFin2 1 := by
  ext k; fin_cases k <;> simp [eFin2]

/-- The normalized trace $\tau_{\mathrm{diag}}(\mathrm{diag}(a, b)) = \frac{1}{2}(a + b)$ on
`diagVonNeumannAlgebra`. -/
noncomputable def diagTrace : diagVonNeumannAlgebra →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun T ↦ (2⁻¹ : ℂ) *
        (⟪EuclideanSpace.single 0 (1 : ℂ), T.1 (EuclideanSpace.single 0 (1 : ℂ))⟫_ℂ +
          ⟪EuclideanSpace.single 1 (1 : ℂ), T.1 (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ)
      map_add' := fun T S ↦ by
        change (2⁻¹ : ℂ) *
          (⟪EuclideanSpace.single 0 (1 : ℂ), (T.1 + S.1) (EuclideanSpace.single 0 (1 : ℂ))⟫_ℂ +
            ⟪EuclideanSpace.single 1 (1 : ℂ), (T.1 + S.1) (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ) = _
        simp only [add_apply, inner_add_right]; ring
      map_smul' := fun c T ↦ by
        change (2⁻¹ : ℂ) *
          (⟪EuclideanSpace.single 0 (1 : ℂ), (c • T.1) (EuclideanSpace.single 0 (1 : ℂ))⟫_ℂ +
            ⟪EuclideanSpace.single 1 (1 : ℂ), (c • T.1) (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ) = _
        simp only [smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
    fun T hT ↦ by
      have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr hT)
      have hhalf : (0 : ℂ) ≤ (2⁻¹ : ℂ) := by simp
      exact mul_nonneg hhalf
        (add_nonneg (hpos.inner_nonneg_right (EuclideanSpace.single 0 (1 : ℂ)))
          (hpos.inner_nonneg_right (EuclideanSpace.single 1 (1 : ℂ))))

@[simp] lemma diagTrace_apply (T : diagVonNeumannAlgebra) :
    diagTrace T = (2⁻¹ : ℂ) *
      (⟪EuclideanSpace.single 0 (1 : ℂ), T.1 (EuclideanSpace.single 0 (1 : ℂ))⟫_ℂ +
        ⟪EuclideanSpace.single 1 (1 : ℂ), T.1 (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ) := rfl

/-- `diagTrace` is a tracial state on `diagVonNeumannAlgebra`. -/
theorem isTracialState_diagTrace : diagTrace.IsTracialState := by
  rw [PositiveLinearMap.isTracialState_iff]
  refine ⟨?_, fun x y ↦ ?_⟩
  · change (2⁻¹ : ℂ) * (⟪eFin2 0, eFin2 0⟫_ℂ + ⟪eFin2 1, eFin2 1⟫_ℂ) = 1
    simp only [eFin2_inner]; norm_num
  · rw [show x * y = y * x from Subtype.ext (mul_comm_of_mem_diagVonNeumannAlgebra x.2 y.2)]

/-- `(diagVonNeumannAlgebra, diagTrace)` has Property $\Gamma$ (witnessed by
$\mathrm{diag}(1, -1)$), so every `propertyGammaSentence k` evaluates to `0` on it. -/
theorem hasPropertyGamma_diagVonNeumannAlgebra :
    HasPropertyGamma diagVonNeumannAlgebra diagTrace ∧
      ∀ k : ℕ, (propertyGammaSentence k).eval diagVonNeumannAlgebra diagTrace = 0 := by
  let u : diagVonNeumannAlgebra := ⟨diagTwoStarAlgHom ![1, -1], ⟨![1, -1], rfl⟩⟩
  have hu_sq : u * u = 1 := Subtype.ext <| by
    change diagTwoStarAlgHom ![1, -1] * diagTwoStarAlgHom ![1, -1] = 1
    rw [← map_mul,
      show (![1, -1] : Fin 2 → ℂ) * ![1, -1] = 1 by ext i; fin_cases i <;> simp, map_one]
  have hu_star : star u = u := Subtype.ext <| by
    change star (diagTwoStarAlgHom ![1, -1]) = diagTwoStarAlgHom ![1, -1]
    rw [← map_star, show star (![1, -1] : Fin 2 → ℂ) = ![1, -1] by ext i; fin_cases i <;> simp]
  have hτu : diagTrace u = 0 := by
    change (2⁻¹ : ℂ) * (⟪eFin2 0, diagTwoStarAlgHom ![1, -1] (eFin2 0)⟫_ℂ +
      ⟪eFin2 1, diagTwoStarAlgHom ![1, -1] (eFin2 1)⟫_ℂ) = 0
    have h0 : diagTwoStarAlgHom ![1, -1] (eFin2 0) = eFin2 0 := by
      ext i; fin_cases i <;> simp [eFin2]
    have h1 : diagTwoStarAlgHom ![1, -1] (eFin2 1) = -eFin2 1 := by
      ext i; fin_cases i <;> simp [eFin2]
    rw [h0, h1, inner_neg_right, eFin2_inner, eFin2_inner]; norm_num
  have hγ : HasPropertyGamma diagVonNeumannAlgebra diagTrace := fun F ε hε ↦
    ⟨u, by rw [hu_star, hu_sq], by rw [hu_star, hu_sq], hτu, fun x _ ↦ by
      rw [show u * x = x * u from Subtype.ext (mul_comm_of_mem_diagVonNeumannAlgebra u.2 x.2),
        sub_self, tracialL2Norm_zero]; exact hε⟩
  exact ⟨hγ, hγ.propertyGammaSentence_eval_eq_zero isTracialState_diagTrace⟩

/-- The normalized matrix trace $\tau_2(A) = \frac{1}{2}\mathrm{tr}(A)$ on
$\mathcal{B}(\mathbb{C}^2) = \top$. -/
noncomputable def topFinTwoTrace : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun T ↦ (2⁻¹ : ℂ) *
        (⟪EuclideanSpace.single 0 (1 : ℂ), T.1 (EuclideanSpace.single 0 (1 : ℂ))⟫_ℂ +
          ⟪EuclideanSpace.single 1 (1 : ℂ), T.1 (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ)
      map_add' := fun T S ↦ by
        change (2⁻¹ : ℂ) *
          (⟪EuclideanSpace.single 0 (1 : ℂ), (T.1 + S.1) (EuclideanSpace.single 0 (1 : ℂ))⟫_ℂ +
            ⟪EuclideanSpace.single 1 (1 : ℂ), (T.1 + S.1) (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ) = _
        simp only [add_apply, inner_add_right]; ring
      map_smul' := fun c T ↦ by
        change (2⁻¹ : ℂ) *
          (⟪EuclideanSpace.single 0 (1 : ℂ), (c • T.1) (EuclideanSpace.single 0 (1 : ℂ))⟫_ℂ +
            ⟪EuclideanSpace.single 1 (1 : ℂ), (c • T.1) (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ) = _
        simp only [smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
    fun T hT ↦ by
      have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr hT)
      have hhalf : (0 : ℂ) ≤ (2⁻¹ : ℂ) := by simp
      exact mul_nonneg hhalf
        (add_nonneg (hpos.inner_nonneg_right (EuclideanSpace.single 0 (1 : ℂ)))
          (hpos.inner_nonneg_right (EuclideanSpace.single 1 (1 : ℂ))))

@[simp] lemma topFinTwoTrace_apply (T : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) :
    topFinTwoTrace T = (2⁻¹ : ℂ) *
      (⟪EuclideanSpace.single 0 (1 : ℂ), T.1 (EuclideanSpace.single 0 (1 : ℂ))⟫_ℂ +
        ⟪EuclideanSpace.single 1 (1 : ℂ), T.1 (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ) := rfl

/-- `topFinTwoTrace` is a tracial state on `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`. -/
theorem isTracialState_topFinTwoTrace : topFinTwoTrace.IsTracialState := by
  rw [PositiveLinearMap.isTracialState_iff]
  refine ⟨?_, fun x y ↦ ?_⟩
  · change (2⁻¹ : ℂ) * (⟪eFin2 0, eFin2 0⟫_ℂ + ⟪eFin2 1, eFin2 1⟫_ℂ) = 1
    simp only [eFin2_inner]; norm_num
  · have hcomp : ∀ (A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (i : Fin 2),
        ⟪eFin2 i, (A * B) (eFin2 i)⟫_ℂ =
          ⟪eFin2 i, A (eFin2 0)⟫_ℂ * ⟪eFin2 0, B (eFin2 i)⟫_ℂ +
          ⟪eFin2 i, A (eFin2 1)⟫_ℂ * ⟪eFin2 1, B (eFin2 i)⟫_ℂ := fun A B i ↦ by
      rw [mul_apply_eq_comp]
      conv_lhs => rw [eFin2_expand (B (eFin2 i))]
      simp only [map_add, map_smul, inner_add_right, inner_smul_right]
      have hcoord : ∀ j : Fin 2, (B (eFin2 i)).ofLp j = ⟪eFin2 j, B (eFin2 i)⟫_ℂ := fun j ↦ by
        dsimp only [eFin2]; rw [EuclideanSpace.inner_single_left]; simp
      rw [hcoord 0, hcoord 1]; ring
    change (2⁻¹ : ℂ) * (⟪eFin2 0, (x.1 * y.1) (eFin2 0)⟫_ℂ + ⟪eFin2 1, (x.1 * y.1) (eFin2 1)⟫_ℂ) =
      (2⁻¹ : ℂ) * (⟪eFin2 0, (y.1 * x.1) (eFin2 0)⟫_ℂ + ⟪eFin2 1, (y.1 * x.1) (eFin2 1)⟫_ℂ)
    rw [hcomp x.1 y.1 0, hcomp x.1 y.1 1, hcomp y.1 x.1 0, hcomp y.1 x.1 1]; ring

private lemma tracialL2Norm_topFinTwoTrace_sq
    (A : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) :
    tracialL2Norm topFinTwoTrace A ^ 2 =
      2⁻¹ * (‖⟪eFin2 0, A.1 (eFin2 0)⟫_ℂ‖ ^ 2 + ‖⟪eFin2 0, A.1 (eFin2 1)⟫_ℂ‖ ^ 2 +
        ‖⟪eFin2 1, A.1 (eFin2 0)⟫_ℂ‖ ^ 2 + ‖⟪eFin2 1, A.1 (eFin2 1)⟫_ℂ‖ ^ 2) := by
  rw [tracialL2Norm_sq]
  change ((2⁻¹ : ℂ) * (⟪eFin2 0, (star A.1 * A.1) (eFin2 0)⟫_ℂ +
      ⟪eFin2 1, (star A.1 * A.1) (eFin2 1)⟫_ℂ)).re = _
  have hcol : ∀ j : Fin 2, (⟪eFin2 j, (star A.1 * A.1) (eFin2 j)⟫_ℂ).re =
      ‖⟪eFin2 0, A.1 (eFin2 j)⟫_ℂ‖ ^ 2 + ‖⟪eFin2 1, A.1 (eFin2 j)⟫_ℂ‖ ^ 2 := fun j ↦ by
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    have hre : (⟪A.1 (eFin2 j), A.1 (eFin2 j)⟫_ℂ).re = ‖A.1 (eFin2 j)‖ ^ 2 := by
      simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (A.1 (eFin2 j))
    rw [hre, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hcoord : ∀ i : Fin 2, ‖(A.1 (eFin2 j)).ofLp i‖ ^ 2 = ‖⟪eFin2 i, A.1 (eFin2 j)⟫_ℂ‖ ^ 2 :=
      fun i ↦ by
        congr 1; congr 1
        exact (by dsimp only [eFin2]; rw [EuclideanSpace.inner_single_left]; simp :
          ⟪eFin2 i, A.1 (eFin2 j)⟫_ℂ = (A.1 (eFin2 j)).ofLp i).symm
    rw [hcoord 0, hcoord 1]
  rw [show ((2⁻¹ : ℂ) * (⟪eFin2 0, (star A.1 * A.1) (eFin2 0)⟫_ℂ +
      ⟪eFin2 1, (star A.1 * A.1) (eFin2 1)⟫_ℂ)).re =
    2⁻¹ * ((⟪eFin2 0, (star A.1 * A.1) (eFin2 0)⟫_ℂ).re +
      (⟪eFin2 1, (star A.1 * A.1) (eFin2 1)⟫_ℂ).re) by simp [Complex.mul_re],
    hcol 0, hcol 1]; ring

/-- On $\mathbb{C}^2$, the full matrix algebra $(\mathcal{B}(\mathbb{C}^2), \tau_2)$ satisfies
`(propertyGammaSentence 4).eval ⊤ topFinTwoTrace ≥ 1 / 10` and therefore does NOT have
Property $\Gamma$. -/
theorem not_hasPropertyGamma_top_fin_two :
    (1 / 10 : ℝ) ≤ (propertyGammaSentence 4).eval
        (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) topFinTwoTrace ∧
      ¬ HasPropertyGamma (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) topFinTwoTrace := by
  let E : Fin 2 → Fin 2 → (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) := fun i j ↦
    ⟨InnerProductSpace.rankOne ℂ (eFin2 i) (eFin2 j), mem_top⟩
  have hE_apply : ∀ i j k : Fin 2, (E i j).1 (eFin2 k) = if j = k then eFin2 i else 0 :=
    fun i j k ↦ by
      change InnerProductSpace.rankOne ℂ (eFin2 i) (eFin2 j) (eFin2 k) = _
      rw [InnerProductSpace.rankOne_apply, eFin2_inner]; split_ifs <;> simp
  have hnorm_e : ∀ k : Fin 2, ‖eFin2 k‖ = 1 := fun k ↦ by
    have hsq : ‖eFin2 k‖ ^ 2 = 1 := by
      have h := inner_self_eq_norm_sq (𝕜 := ℂ) (eFin2 k)
      rw [eFin2_inner] at h; simp only [↓reduceIte, RCLike.one_re] at h; exact h.symm
    nlinarith [norm_nonneg (eFin2 k)]
  have hE_norm : ∀ i j : Fin 2, ‖E i j‖ ≤ (1 : ℝ≥0) := fun i j ↦ by
    change ‖InnerProductSpace.rankOne ℂ (eFin2 i) (eFin2 j)‖ ≤ (1 : ℝ)
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, InnerProductSpace.rankOne_apply, norm_smul, hnorm_e i, mul_one]
    exact (norm_inner_le_norm _ _).trans (by rw [hnorm_e j, one_mul])
  let xVec : Fin 4 → (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
    ![E 0 0, E 0 1, E 1 0, E 1 1]
  have hge : (1 / 10 : ℝ) ≤ (propertyGammaSentence 4).eval
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) topFinTwoTrace := by
    refine le_trans ?_ (le_supBallN_eval 4 (.infBall 1 (propertyGammaBody 4))
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) topFinTwoTrace
      isTracialState_topFinTwoTrace xVec fun i ↦ by fin_cases i <;> exact hE_norm _ _)
    refine TracialFormula.le_infBall_eval topFinTwoTrace fun u hu ↦ ?_
    by_contra hlt; push Not at hlt
    obtain ⟨hu_unit, _, hu_re, hu_im, hu_comm⟩ := lt_of_propertyGammaBody_eval_lt hlt
    let u₀₀ := ⟪eFin2 0, u.1 (eFin2 0)⟫_ℂ; let u₀₁ := ⟪eFin2 0, u.1 (eFin2 1)⟫_ℂ
    let u₁₀ := ⟪eFin2 1, u.1 (eFin2 0)⟫_ℂ; let u₁₁ := ⟪eFin2 1, u.1 (eFin2 1)⟫_ℂ
    have h_off : ‖u₁₀‖ ^ 2 + ‖u₀₁‖ ^ 2 < 2 * (1 / 10 : ℝ) ^ 2 := by
      have hsq : tracialL2Norm topFinTwoTrace (u * xVec 0 - xVec 0 * u) ^ 2 < (1 / 10 : ℝ) ^ 2 := by
        nlinarith [hu_comm 0, tracialL2Norm_nonneg topFinTwoTrace (u * xVec 0 - xVec 0 * u)]
      rw [tracialL2Norm_topFinTwoTrace_sq] at hsq
      have h00 : ⟪eFin2 0, (u * xVec 0 - xVec 0 * u).1 (eFin2 0)⟫_ℂ = 0 := by
        change ⟪eFin2 0, u.1 ((E 0 0).1 (eFin2 0)) - (E 0 0).1 (u.1 (eFin2 0))⟫_ℂ = 0
        rw [hE_apply 0 0 0]; simp only [↓reduceIte, inner_sub_right]
        change u₀₀ -
          ⟪eFin2 0, InnerProductSpace.rankOne ℂ (eFin2 0) (eFin2 0) (u.1 (eFin2 0))⟫_ℂ = 0
        rw [InnerProductSpace.rankOne_apply, inner_smul_right, eFin2_inner]; simp [u₀₀]
      have h01 : ⟪eFin2 0, (u * xVec 0 - xVec 0 * u).1 (eFin2 1)⟫_ℂ = -u₀₁ := by
        change ⟪eFin2 0, u.1 ((E 0 0).1 (eFin2 1)) - (E 0 0).1 (u.1 (eFin2 1))⟫_ℂ = -u₀₁
        rw [hE_apply 0 0 1]
        simp only [zero_ne_one, ↓reduceIte, map_zero, zero_sub, inner_neg_right]
        change -⟪eFin2 0, InnerProductSpace.rankOne ℂ (eFin2 0) (eFin2 0) (u.1 (eFin2 1))⟫_ℂ = -u₀₁
        rw [InnerProductSpace.rankOne_apply, inner_smul_right, eFin2_inner]; simp [u₀₁]
      have h10 : ⟪eFin2 1, (u * xVec 0 - xVec 0 * u).1 (eFin2 0)⟫_ℂ = u₁₀ := by
        change ⟪eFin2 1, u.1 ((E 0 0).1 (eFin2 0)) - (E 0 0).1 (u.1 (eFin2 0))⟫_ℂ = u₁₀
        rw [hE_apply 0 0 0]; simp only [↓reduceIte, inner_sub_right]
        change u₁₀ -
          ⟪eFin2 1, InnerProductSpace.rankOne ℂ (eFin2 0) (eFin2 0) (u.1 (eFin2 0))⟫_ℂ = u₁₀
        rw [InnerProductSpace.rankOne_apply, inner_smul_right, eFin2_inner]; simp [u₁₀]
      rw [h00, h01, h10, norm_zero, norm_neg] at hsq
      nlinarith [sq_nonneg ‖⟪eFin2 1, (u * xVec 0 - xVec 0 * u).1 (eFin2 1)⟫_ℂ‖]
    have h_diag : ‖u₀₀ - u₁₁‖ ^ 2 < 2 * (1 / 10 : ℝ) ^ 2 := by
      have hsq : tracialL2Norm topFinTwoTrace (u * xVec 1 - xVec 1 * u) ^ 2 < (1 / 10 : ℝ) ^ 2 := by
        nlinarith [hu_comm 1, tracialL2Norm_nonneg topFinTwoTrace (u * xVec 1 - xVec 1 * u)]
      rw [tracialL2Norm_topFinTwoTrace_sq] at hsq
      have h01 : ⟪eFin2 0, (u * xVec 1 - xVec 1 * u).1 (eFin2 1)⟫_ℂ = u₀₀ - u₁₁ := by
        change ⟪eFin2 0, u.1 ((E 0 1).1 (eFin2 1)) - (E 0 1).1 (u.1 (eFin2 1))⟫_ℂ = u₀₀ - u₁₁
        rw [hE_apply 0 1 1]; simp only [↓reduceIte, inner_sub_right]
        change u₀₀ -
          ⟪eFin2 0, InnerProductSpace.rankOne ℂ (eFin2 0) (eFin2 1) (u.1 (eFin2 1))⟫_ℂ = u₀₀ - u₁₁
        rw [InnerProductSpace.rankOne_apply, inner_smul_right, eFin2_inner]; simp [u₁₁]
      rw [h01] at hsq
      nlinarith [sq_nonneg ‖⟪eFin2 0, (u * xVec 1 - xVec 1 * u).1 (eFin2 0)⟫_ℂ‖,
        sq_nonneg ‖⟪eFin2 1, (u * xVec 1 - xVec 1 * u).1 (eFin2 0)⟫_ℂ‖,
        sq_nonneg ‖⟪eFin2 1, (u * xVec 1 - xVec 1 * u).1 (eFin2 1)⟫_ℂ‖]
    have h_sum : ‖u₀₀ + u₁₁‖ < 4 * (1 / 10 : ℝ) := by
      have hnorm_tr : ‖topFinTwoTrace u‖ < 2 * (1 / 10 : ℝ) :=
        (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)
      rw [show topFinTwoTrace u = (2⁻¹ : ℂ) * (u₀₀ + u₁₁) from rfl, norm_mul,
        show ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) by norm_num] at hnorm_tr
      linarith
    have hu_sq_lt : tracialL2Norm topFinTwoTrace u ^ 2 < 1 / 2 := by
      have hdiff_lt : ‖u₀₀ - u₁₁‖ < 2 / 10 := by nlinarith [norm_nonneg (u₀₀ - u₁₁)]
      have h00_lt : ‖u₀₀‖ < 3 / 10 := by
        have h2 : 2 * ‖u₀₀‖ ≤ ‖u₀₀ + u₁₁‖ + ‖u₀₀ - u₁₁‖ := by
          calc 2 * ‖u₀₀‖ = ‖(2 : ℂ) • u₀₀‖ := by rw [norm_smul]; norm_num
            _ = ‖(u₀₀ + u₁₁) + (u₀₀ - u₁₁)‖ := by ring_nf
            _ ≤ ‖u₀₀ + u₁₁‖ + ‖u₀₀ - u₁₁‖ := norm_add_le _ _
        linarith
      have h11_lt : ‖u₁₁‖ < 3 / 10 := by
        have h2 : 2 * ‖u₁₁‖ ≤ ‖u₀₀ + u₁₁‖ + ‖u₀₀ - u₁₁‖ := by
          calc 2 * ‖u₁₁‖ = ‖(2 : ℂ) • u₁₁‖ := by rw [norm_smul]; norm_num
            _ = ‖(u₀₀ + u₁₁) - (u₀₀ - u₁₁)‖ := by ring_nf
            _ ≤ ‖u₀₀ + u₁₁‖ + ‖u₀₀ - u₁₁‖ := norm_sub_le _ _
        linarith
      rw [tracialL2Norm_topFinTwoTrace_sq]
      change 2⁻¹ * (‖u₀₀‖ ^ 2 + ‖u₀₁‖ ^ 2 + ‖u₁₀‖ ^ 2 + ‖u₁₁‖ ^ 2) < 1 / 2
      have h00_sq : ‖u₀₀‖ ^ 2 < (3 / 10 : ℝ) ^ 2 := by nlinarith [norm_nonneg u₀₀]
      have h11_sq : ‖u₁₁‖ ^ 2 < (3 / 10 : ℝ) ^ 2 := by nlinarith [norm_nonneg u₁₁]
      linarith
    have hu_sq_gt : 9 / 10 < tracialL2Norm topFinTwoTrace u ^ 2 := by
      have hre : |(topFinTwoTrace (star u * u - 1)).re| < 1 / 10 :=
        (Complex.abs_re_le_norm _).trans_lt
          ((norm_apply_le_tracialL2Norm isTracialState_topFinTwoTrace.map_one _).trans_lt hu_unit)
      have htau :
          (topFinTwoTrace (star u * u - 1)).re = tracialL2Norm topFinTwoTrace u ^ 2 - 1 := by
        rw [map_sub, isTracialState_topFinTwoTrace.map_one, Complex.sub_re, Complex.one_re,
          tracialL2Norm_sq]
      rw [htau] at hre; linarith [(abs_lt.mp hre).1]
    linarith
  exact ⟨hge, fun hγ ↦ by
    have h0 := hγ.propertyGammaSentence_eval_eq_zero isTracialState_topFinTwoTrace 4; linarith⟩

/-- `(diagVonNeumannAlgebra, diagTrace)` and `(⊤, topFinTwoTrace)` on `EuclideanSpace ℂ (Fin 2)`
are not tracially elementarily equivalent in continuous first-order logic. -/
theorem not_tracialElemEquiv_diag_top_fin_two :
    ¬ TracialElemEquiv diagVonNeumannAlgebra diagTrace
        (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) topFinTwoTrace := fun h ↦ by
  have h0 := hasPropertyGamma_diagVonNeumannAlgebra.2 4
  have h1 := not_hasPropertyGamma_top_fin_two.1
  rw [h (propertyGammaSentence 4)] at h0; linarith

end ConcreteWitnesses

end VonNeumannAlgebra
