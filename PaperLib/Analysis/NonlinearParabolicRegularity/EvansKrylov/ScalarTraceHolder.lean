module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.HolderOscillation
import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.InitialGluing
import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.KrylovSafonov
import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicJet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Scalar-Trace Structure and Time-Derivative Parabolic Hölder Estimate

Under standard Lean axioms, foundational infrastructure for concavity-free Tian–Wang parabolic
regularity of
scalar-trace fully nonlinear uniformly parabolic equations
`∂_t u = Φ(x, t, u, ∇ u, ∑_{i, j} a_{ij}(x, ∇ u) D²_{ij} u)`:

1. `HasScalarTraceStructureOn` (and `HasScalarTraceStructure`): structural predicate requiring
   smooth symmetric `a(x, p)` and smooth `Φ(x, t, z, p, s)` on an open neighborhood `Ω_Φ` of
   the scalar-trace image of `Ω_jet`, with closure under shrinking, constant shifts, and Seeley
   spacetime forcing shifts, plus nontrivial `Fin 2` positive and negative witnesses.
2. `scalarTrace_timeDeriv_holder`: Krylov–Safonov interior `C^{0,β₁}` estimate for `∂_t u` via
   `parabolic_weak_harnack`.

## Main declarations

* `TauCeti.PDE.HasScalarTraceStructureOn`, `TauCeti.PDE.HasScalarTraceStructure`,
  `TauCeti.PDE.hasScalarTraceStructureOn_def`, `TauCeti.PDE.hasScalarTraceStructureOn_iff`,
  `TauCeti.PDE.hasScalarTraceStructureOn_empty`, `TauCeti.PDE.hasScalarTraceStructure_iff`,
  `TauCeti.PDE.HasScalarTraceStructureOn.mono`,
  `TauCeti.PDE.HasScalarTraceStructureOn.sub_const`,
  `TauCeti.PDE.HasScalarTraceStructureOn.add_spacetime`.
* `TauCeti.PDE.hasScalarTraceStructure_sin_trace_fin2`,
  `TauCeti.PDE.not_hasScalarTraceStructure_diag_sq_fin2`.
* `TauCeti.PDE.scalarTrace_timeDeriv_holder`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix _root_.MeasureTheory Metric Set Topology
open PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open scoped ContDiff Matrix.Norms.Elementwise RealInnerProductSpace

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev Jet5 (n : ℕ) := Euc n × ℝ × ℝ × Euc n × Mat n

variable {n : ℕ}

private lemma natCast_le_infty_sth (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by simp

/-! ### Section 1: Scalar-trace structure predicate, closure rules, and `Fin 2` witnesses -/
section Predicate

/-- Structural predicate expressing that `F(x, t, z, p, R)` factors through a smooth scalar
trace `∑ i, ∑ j, a x p i j * R i j` with globally smooth symmetric `a(x, p)` and `Φ` smooth on an
open neighborhood `Ω_Φ` of the scalar-trace image of `Ω_jet`. -/
def HasScalarTraceStructureOn
    (Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop :=
  ∃ (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Ω_Φ : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) × ℝ)),
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2) ∧
    (∀ x p, (a x p).IsSymm) ∧ IsOpen Ω_Φ ∧
    ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
      Φ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_Φ ∧
    (∀ q ∈ Ω_jet,
      (q.1, q.2.1, q.2.2.1, q.2.2.2.1, ∑ i, ∑ j, a q.1 q.2.2.2.1 i j * q.2.2.2.2 i j) ∈ Ω_Φ) ∧
    ∀ q ∈ Ω_jet,
      F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 =
        Φ q.1 q.2.1 q.2.2.1 q.2.2.2.1 (∑ i, ∑ j, a q.1 q.2.2.2.1 i j * q.2.2.2.2 i j)

/-- Definitional unfolding of `HasScalarTraceStructureOn`. -/
theorem hasScalarTraceStructureOn_def
    (Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ) :
    HasScalarTraceStructureOn Ω_jet F =
      (∃ (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
        (Ω_Φ : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) × ℝ)),
        ContDiff ℝ ∞
          (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2) ∧
        (∀ x p, (a x p).IsSymm) ∧ IsOpen Ω_Φ ∧
        ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
          Φ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_Φ ∧
        (∀ q ∈ Ω_jet, (q.1, q.2.1, q.2.2.1, q.2.2.2.1,
          ∑ i, ∑ j, a q.1 q.2.2.2.1 i j * q.2.2.2.2 i j) ∈ Ω_Φ) ∧
        ∀ q ∈ Ω_jet, F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 =
          Φ q.1 q.2.1 q.2.2.1 q.2.2.2.1 (∑ i, ∑ j, a q.1 q.2.2.2.1 i j * q.2.2.2.2 i j)) := by
  rw [HasScalarTraceStructureOn]

/-- Equivalence characterization of `HasScalarTraceStructureOn`. -/
@[grind =]
theorem hasScalarTraceStructureOn_iff
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ} :
    HasScalarTraceStructureOn Ω_jet F ↔
      ∃ (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
        (Ω_Φ : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) × ℝ)),
        ContDiff ℝ ∞
          (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2) ∧
        (∀ x p, (a x p).IsSymm) ∧ IsOpen Ω_Φ ∧
        ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
          Φ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_Φ ∧
        (∀ q ∈ Ω_jet, (q.1, q.2.1, q.2.2.1, q.2.2.2.1,
          ∑ i, ∑ j, a q.1 q.2.2.2.1 i j * q.2.2.2.2 i j) ∈ Ω_Φ) ∧
        ∀ q ∈ Ω_jet, F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 =
          Φ q.1 q.2.1 q.2.2.1 q.2.2.2.1 (∑ i, ∑ j, a q.1 q.2.2.2.1 i j * q.2.2.2.2 i j) := by
  rw [hasScalarTraceStructureOn_def]

/-- Every operator vacuously satisfies `HasScalarTraceStructureOn` on the empty 2-jet set `∅`. -/
@[simp] theorem hasScalarTraceStructureOn_empty
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ) :
    HasScalarTraceStructureOn (∅ : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
      EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ)) F :=
  ⟨0, 0, univ, contDiff_const, fun _ _ ↦ Matrix.isSymm_zero, isOpen_univ, contDiffOn_const,
    fun _ hq ↦ hq.elim, fun _ hq ↦ hq.elim⟩

/-- Global scalar-trace structure predicate on `Set.univ`. -/
def HasScalarTraceStructure
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop :=
  HasScalarTraceStructureOn Set.univ F

/-- Equivalence characterization of `HasScalarTraceStructure`. -/
@[simp, grind =]
theorem hasScalarTraceStructure_iff
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ} :
    HasScalarTraceStructure F ↔ HasScalarTraceStructureOn Set.univ F := by
  rw [HasScalarTraceStructure]

/-- Monotonicity of `HasScalarTraceStructureOn` under shrinking `Ω_jet`. -/
theorem HasScalarTraceStructureOn.mono
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ} (hsub : Ω₁ ⊆ Ω₂)
    (hF : HasScalarTraceStructureOn Ω₂ F) : HasScalarTraceStructureOn Ω₁ F := by
  rcases hF with ⟨a, Φ, Ω_Φ, ha_sm, ha_symm, hΩ_Φ, hΦ_sm, hmem, heq⟩
  exact ⟨a, Φ, Ω_Φ, ha_sm, ha_symm, hΩ_Φ, hΦ_sm, fun q hq ↦ hmem q (hsub hq),
    fun q hq ↦ heq q (hsub hq)⟩

/-- Shifting `F` by a real constant preserves `HasScalarTraceStructureOn`. -/
theorem HasScalarTraceStructureOn.sub_const
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ} (c : ℝ)
    (hF : HasScalarTraceStructureOn Ω_jet F) :
    HasScalarTraceStructureOn Ω_jet (fun x t z p R ↦ F x t z p R - c) := by
  rcases hF with ⟨a, Φ, Ω_Φ, ha_sm, ha_symm, hΩ_Φ, hΦ_sm, hmem, heq⟩
  exact ⟨a, fun x t z p s ↦ Φ x t z p s - c, Ω_Φ, ha_sm, ha_symm, hΩ_Φ,
    hΦ_sm.sub contDiffOn_const, hmem, fun q hq ↦ by simp [heq q hq]⟩

private lemma sum_mul_symPart_eq {A R : Mat n} (hA : A.IsSymm) :
    ∑ i : Fin n, ∑ j : Fin n, A i j * ((2⁻¹ : ℝ) • (R + Rᵀ)) i j =
      ∑ i : Fin n, ∑ j : Fin n, A i j * R i j := by
  have h1 : ∀ M : Mat n, ∑ i, ∑ j, A i j * M i j = ∑ i, ∑ j, M i j * A i j := fun M ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hs : (2⁻¹ : ℝ) • (R + Rᵀ) = symPart R := (symPart_def R).symm
  rw [hs, h1 (symPart R), sum_symPart_mul_of_isSymm R A hA, ← h1 R]

/-- Closure of `HasScalarTraceStructureOn` under Hessian symmetrization and Seeley's additive
smooth spacetime forcing `(x, t, z, p, R) ↦ F x t z p ((2⁻¹ : ℝ) • (R + Rᵀ)) + r x t`. -/
theorem HasScalarTraceStructureOn.add_spacetime
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : HasScalarTraceStructureOn Ω_jet F)
    {V' : Set (EuclideanSpace ℝ (Fin n))} (hV' : IsOpen V') {t_lo : ℝ}
    {r : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hr : ContDiffOn ℝ ∞ (uncurry r) (V' ×ˢ Ioi t_lo)) :
    HasScalarTraceStructureOn
      {q | (q.1, q.2.1, q.2.2.1, q.2.2.2.1, (2⁻¹ : ℝ) • (q.2.2.2.2 + q.2.2.2.2ᵀ)) ∈ Ω_jet ∧
        q.1 ∈ V' ∧ t_lo < q.2.1}
      (fun x t z p R ↦ F x t z p ((2⁻¹ : ℝ) • (R + Rᵀ)) + r x t) := by
  rcases hF with ⟨a, Φ, Ω_Φ, ha_sm, ha_symm, hΩ_Φ, hΦ_sm, hmem, heq⟩
  refine ⟨a, fun x t z p s ↦ Φ x t z p s + r x t, Ω_Φ ∩ {w | w.1 ∈ V' ∧ t_lo < w.2.1},
    ha_sm, ha_symm, hΩ_Φ.inter
      ((hV'.preimage continuous_fst).inter (isOpen_lt continuous_const continuous_snd.fst)),
    (hΦ_sm.mono inter_subset_left).add
      (hr.comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn fun _ hw ↦ hw.2), ?_, ?_⟩
  · rintro ⟨x, t, z, p, R⟩ ⟨hΩ, hx, ht⟩
    have hm := hmem _ hΩ; dsimp only at hm ⊢
    rw [sum_mul_symPart_eq (ha_symm x p)] at hm; exact ⟨hm, hx, ht⟩
  · rintro ⟨x, t, z, p, R⟩ ⟨hΩ, _, _⟩
    have h1 := heq _ hΩ; dsimp only at h1 ⊢; rw [h1, sum_mul_symPart_eq (ha_symm x p)]

/-- Positive `[Nontrivial]` witness (`Fin 2`): `F(x, t, z, p, R) = Real.sin (R 0 0 + R 1 1)`
satisfies `HasScalarTraceStructure` while failing both Hessian concavity and Hessian convexity on
`ℝ²`. -/
theorem hasScalarTraceStructure_sin_trace_fin2 :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) →
        Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun _ _ _ _ R ↦ Real.sin (R 0 0 + R 1 1)
    HasScalarTraceStructure F ∧
      (∃ R₁ R₂ : Matrix (Fin 2) (Fin 2) ℝ, R₁.IsSymm ∧ R₂.IsSymm ∧
        F 0 0 0 0 ((1 - (1 / 2 : ℝ)) • R₁ + (1 / 2 : ℝ) • R₂) <
          (1 - (1 / 2 : ℝ)) * F 0 0 0 0 R₁ + (1 / 2 : ℝ) * F 0 0 0 0 R₂) ∧
      (∃ R₁ R₂ : Matrix (Fin 2) (Fin 2) ℝ, R₁.IsSymm ∧ R₂.IsSymm ∧
        (1 - (1 / 2 : ℝ)) * F 0 0 0 0 R₁ + (1 / 2 : ℝ) * F 0 0 0 0 R₂ <
          F 0 0 0 0 ((1 - (1 / 2 : ℝ)) • R₁ + (1 / 2 : ℝ) • R₂)) := by
  intro F
  have hsin2pi : Real.sin (2 * Real.pi) = 0 := by simp
  refine ⟨⟨fun _ _ ↦ (1 : Mat 2), fun _ _ _ _ s ↦ Real.sin s, univ, contDiff_const,
    fun _ _ ↦ Matrix.isSymm_one, isOpen_univ,
    (Real.contDiff_sin.comp contDiff_snd.snd.snd.snd).contDiffOn, fun _ _ ↦ mem_univ _,
    fun q _ ↦ by simp [F, Fin.sum_univ_two]⟩, ?_, ?_⟩
  · refine ⟨Real.pi • Matrix.single 0 0 (1 : ℝ), (2 * Real.pi) • Matrix.single 0 0 (1 : ℝ),
      by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp, ?_⟩
    simp only [F, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      and_self, ↓reduceIte, zero_ne_one, mul_one, mul_zero, add_zero, Real.sin_pi, hsin2pi]
    have h3pi2 : Real.sin (3 * Real.pi / 2) = -1 := by
      have heq : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [heq, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [show (1 - (1 / 2 : ℝ)) * Real.pi + (1 / 2 : ℝ) * (2 * Real.pi) = 3 * Real.pi / 2 by ring,
      h3pi2]
    norm_num
  · refine ⟨0, Real.pi • Matrix.single 0 0 (1 : ℝ), Matrix.isSymm_zero,
      by ext i j; fin_cases i <;> fin_cases j <;> simp, ?_⟩
    simp only [F, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      Matrix.single_apply, and_self, ↓reduceIte, zero_ne_one, mul_one, mul_zero,
      add_zero, zero_add, Real.sin_zero, Real.sin_pi]
    rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num

/-- Negative `[Nontrivial]` witness (`Fin 2`): `F(x, t, z, p, R) = (R 0 0) ^ 2 + (R 1 1) ^ 2`
does not satisfy `HasScalarTraceStructure`. -/
theorem not_hasScalarTraceStructure_diag_sq_fin2 :
    ¬ HasScalarTraceStructure (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ _ : ℝ)
      (_ : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ) ↦
      (R 0 0) ^ 2 + (R 1 1) ^ 2) := by
  rintro ⟨a, Φ, Ω_Φ, -, -, hΩ_Φ, hΦ_sm, hmem, heq⟩
  let A : Mat 2 := a 0 0; let g : ℝ → ℝ := Φ 0 0 0 0
  have hev_g : ∀ R : Mat 2, (R 0 0) ^ 2 + (R 1 1) ^ 2 =
      g (∑ i : Fin 2, ∑ j : Fin 2, A i j * R i j) := fun R ↦ heq (0, 0, 0, 0, R) (mem_univ _)
  have hderiv : ∀ (R : Mat 2) (i j : Fin 2),
      matrixPartialDeriv (fun M : Mat 2 ↦ (M 0 0) ^ 2 + (M 1 1) ^ 2) R i j =
        deriv g (∑ k : Fin 2, ∑ l : Fin 2, A k l * R k l) * A i j := fun R i j ↦ by
    let tr0 : ℝ := ∑ k : Fin 2, ∑ l : Fin 2, A k l * R k l
    have htr : ∀ s : ℝ,
        ∑ k : Fin 2, ∑ l : Fin 2, A k l * (R + s • Matrix.single i j (1 : ℝ)) k l =
          tr0 + s * A i j := fun s ↦ by
      simp only [tr0, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.single_apply]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    have hg_diff : DifferentiableAt ℝ g tr0 := by
      have hw := hmem (0, 0, 0, 0, R) (mem_univ _)
      let Φ_flat : Euc 2 × ℝ × ℝ × Euc 2 × ℝ → ℝ :=
        fun w ↦ Φ w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
      have hΦ_diff : DifferentiableAt ℝ Φ_flat (0, 0, 0, 0, tr0) :=
        ((hΦ_sm _ hw).contDiffAt (hΩ_Φ.mem_nhds hw)).differentiableAt (by simp)
      let path : ℝ → Euc 2 × ℝ × ℝ × Euc 2 × ℝ :=
        fun s ↦ ((0 : Euc 2), (0 : ℝ), (0 : ℝ), (0 : Euc 2), s)
      have hpath : DifferentiableAt ℝ path tr0 :=
        (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
          ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
            differentiableAt_id)))
      change DifferentiableAt ℝ (Φ_flat ∘ path) tr0
      exact hΦ_diff.comp tr0 hpath
    have hline : HasDerivAt (fun s : ℝ ↦ tr0 + s * A i j) (A i j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (A i j)).const_add tr0
    have hg_hd : HasDerivAt g (deriv g tr0) (tr0 + (0 : ℝ) * A i j) := by
      simpa only [zero_mul, add_zero] using hg_diff.hasDerivAt
    have hcomp := hg_hd.comp (0 : ℝ) hline
    have hd_eq : deriv (fun s : ℝ ↦ g (tr0 + s * A i j)) 0 = deriv g tr0 * A i j := hcomp.deriv
    rw [matrixPartialDeriv_apply]
    simpa only [hev_g, htr] using hd_eq
  have h1_00 : matrixPartialDeriv (fun M : Mat 2 ↦ (M 0 0) ^ 2 + (M 1 1) ^ 2)
      (Matrix.single 0 0 (1 : ℝ)) 0 0 = 2 := by
    rw [matrixPartialDeriv_apply]
    have hfun : (fun s : ℝ ↦
        ((Matrix.single 0 0 (1 : ℝ) + s • Matrix.single 0 0 (1 : ℝ)) : Mat 2) 0 0 ^ 2 +
        ((Matrix.single 0 0 (1 : ℝ) + s • Matrix.single 0 0 (1 : ℝ)) : Mat 2) 1 1 ^ 2) =
        fun s ↦ (1 + s) ^ 2 := funext fun s ↦ by simp
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) ((2 : ℕ) * (1 + (0 : ℝ)) ^ (2 - 1) * 1) 0 :=
      hd.pow 2
    simpa using h2.deriv
  have h1_11 : matrixPartialDeriv (fun M : Mat 2 ↦ (M 0 0) ^ 2 + (M 1 1) ^ 2)
      (Matrix.single 0 0 (1 : ℝ)) 1 1 = 0 := by
    rw [matrixPartialDeriv_apply]
    have hfun : (fun s : ℝ ↦
        ((Matrix.single 0 0 (1 : ℝ) + s • Matrix.single 1 1 (1 : ℝ)) : Mat 2) 0 0 ^ 2 +
        ((Matrix.single 0 0 (1 : ℝ) + s • Matrix.single 1 1 (1 : ℝ)) : Mat 2) 1 1 ^ 2) =
        fun s ↦ 1 + s ^ 2 := funext fun s ↦ by simp
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ s) 1 0 := hasDerivAt_id (0 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) 0 := hd.pow 2
    simp [h2.const_add 1 |>.deriv]
  have h2_11 : matrixPartialDeriv (fun M : Mat 2 ↦ (M 0 0) ^ 2 + (M 1 1) ^ 2)
      (Matrix.single 1 1 (1 : ℝ)) 1 1 = 2 := by
    rw [matrixPartialDeriv_apply]
    have hfun : (fun s : ℝ ↦
        ((Matrix.single 1 1 (1 : ℝ) + s • Matrix.single 1 1 (1 : ℝ)) : Mat 2) 0 0 ^ 2 +
        ((Matrix.single 1 1 (1 : ℝ) + s • Matrix.single 1 1 (1 : ℝ)) : Mat 2) 1 1 ^ 2) =
        fun s ↦ (1 + s) ^ 2 := funext fun s ↦ by simp
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) ((2 : ℕ) * (1 + (0 : ℝ)) ^ (2 - 1) * 1) 0 :=
      hd.pow 2
    simpa using h2.deriv
  rw [hderiv (Matrix.single 0 0 (1 : ℝ)) 0 0] at h1_00
  rw [hderiv (Matrix.single 0 0 (1 : ℝ)) 1 1] at h1_11
  rw [hderiv (Matrix.single 1 1 (1 : ℝ)) 1 1] at h2_11
  have hc_ne : deriv g (∑ k : Fin 2, ∑ l : Fin 2, A k l * Matrix.single 0 0 (1 : ℝ) k l) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1_00; norm_num at h1_00
  have hA11 : A 1 1 = 0 := (mul_eq_zero.mp h1_11).resolve_left hc_ne
  rw [hA11, mul_zero] at h2_11; norm_num at h2_11

end Predicate

/-! ### Section 2: Krylov–Safonov interior `C^{0,β₁}` estimate for `∂_t u` -/
section TimeDerivHolder

private lemma deriv_fun_neg_apply' (g : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ -g s) t = -deriv g t := congr_fun (deriv.neg' (f := g)) t

private lemma time_deriv_supersol_neg
    {Ω_jet : Set (Jet5 n)} {F : Euc n → ℝ → ℝ → Euc n → Mat n → ℝ} {u : Euc n → ℝ → ℝ}
    {x : Euc n} {t a b M₀ L_F M₂ : ℝ} (hab : a < b) (ht : t ∈ Icc a b) (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : Jet5 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hu : ContDiffAt ℝ ∞ (uncurry u) (x, t))
    (hjet : (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet)
    (hpde : ∀ s ∈ Icc a b, deriv (u x) s =
      F x s (u x s) (gradient (fun y ↦ u y s) x) (hessianMatrix (fun y ↦ u y s) x))
    (hLt : |fderiv ℝ (fun p : Jet5 n ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) (0, 1, 0, 0, 0)| ≤
      L_F)
    (hLz : |fderiv ℝ (fun p : Jet5 n ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) (0, 0, 1, 0, 0)| ≤
      L_F)
    (hdt_bd : |deriv (u x) t| ≤ M₂) :
    let F_flat : Jet5 n → ℝ := fun q ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2;
    let q := (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x);
    let b_vec : Euc n := ∑ i : Fin n,
      (fderiv ℝ F_flat q (0, 0, 0, EuclideanSpace.single i (1 : ℝ), 0)) •
        EuclideanSpace.single i (1 : ℝ);
    let v : Euc n → ℝ → ℝ := fun y s ↦ M₀ - deriv (u y) s;
    -(L_F * (1 + M₂)) ≤ deriv (v x) t -
      (∑ i : Fin n, ∑ j : Fin n,
        matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x) i j * hessianMatrix (fun y ↦ v y t) x i j) -
      ⟪b_vec, gradient (fun y ↦ v y t) x⟫ := by
  intro F_flat q b_vec v
  let Φ : Jet5 n → Jet5 n := fun w ↦ (w.1, w.2.1, -w.2.2.1, -w.2.2.2.1, -w.2.2.2.2)
  have hΦ_sm : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk (contDiff_snd.fst.prodMk
    (contDiff_snd.snd.fst.neg.prodMk (contDiff_snd.snd.snd.fst.neg.prodMk
      contDiff_snd.snd.snd.snd.neg)))
  let F_neg : Euc n → ℝ → ℝ → Euc n → Mat n → ℝ := fun x' t' z' p' R' ↦ -F x' t' (-z') (-p') (-R')
  let F_neg_flat : Jet5 n → ℝ := fun w ↦ F_neg w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
  let u_neg : Euc n → ℝ → ℝ := fun y s ↦ -u y s
  have hgrad_neg : ∀ y s, gradient (fun w ↦ u_neg w s) y = -gradient (fun w ↦ u w s) y :=
    fun _ _ ↦ TauCeti.gradient_neg
  have hhess_neg : ∀ y s, hessianMatrix (fun w ↦ u_neg w s) y = -hessianMatrix (fun w ↦ u w s) y :=
    fun _ _ ↦ hessianMatrix_neg _ _
  have hderiv_neg : ∀ y s, deriv (u_neg y) s = -deriv (u y) s := fun y s ↦
    congr_fun (deriv.neg' (f := u y)) s
  have hq_neg : (x, t, u_neg x t, gradient (fun y ↦ u_neg y t) x,
      hessianMatrix (fun y ↦ u_neg y t) x) ∈ Φ ⁻¹' Ω_jet := by
    simpa [Φ, u_neg, hgrad_neg, hhess_neg] using hjet
  let q_neg : Jet5 n :=
    (x, t, u_neg x t, gradient (fun y ↦ u_neg y t) x, hessianMatrix (fun y ↦ u_neg y t) x)
  have hΦ_q_neg : Φ q_neg = q := by simp [Φ, q_neg, u_neg, hgrad_neg, hhess_neg, q]
  let LΦ : Jet5 n →L[ℝ] Jet5 n := (ContinuousLinearMap.id ℝ (Euc n)).prodMap
    ((ContinuousLinearMap.id ℝ ℝ).prodMap ((-(ContinuousLinearMap.id ℝ ℝ)).prodMap
      ((-(ContinuousLinearMap.id ℝ (Euc n))).prodMap (-(ContinuousLinearMap.id ℝ (Mat n))))))
  have hLΦ_apply : ∀ w : Jet5 n, LΦ w = Φ w := fun w ↦ by ext <;> simp [LΦ, Φ]
  have hF_flat_diff : DifferentiableAt ℝ F_flat q :=
    ((hF_sm q hjet).contDiffAt (hΩ.mem_nhds hjet)).differentiableAt (by simp)
  have hF_neg_fd : ∀ d : Jet5 n,
      fderiv ℝ F_neg_flat q_neg d = -fderiv ℝ F_flat q (Φ d) := fun d ↦ by
    have hcomp : F_neg_flat = fun w ↦ (-F_flat) (LΦ w) := funext fun w ↦ by
      simp [F_neg_flat, F_neg, F_flat, Φ, hLΦ_apply]
    have hF_at : HasFDerivAt F_flat (fderiv ℝ F_flat q) (LΦ q_neg) := by
      simpa [hLΦ_apply, hΦ_q_neg] using hF_flat_diff.hasFDerivAt
    have hd := (hF_at.comp q_neg LΦ.hasFDerivAt).neg
    have hf : fderiv ℝ F_neg_flat q_neg = -fderiv ℝ F_flat q ∘SL LΦ := by
      rw [hcomp]
      exact hd.fderiv
    simp [hf, hLΦ_apply]
  have hF_neg_sm : ContDiffOn ℝ ∞ F_neg_flat (Φ ⁻¹' Ω_jet) := by
    have heq : F_neg_flat = fun w ↦ -F_flat (Φ w) := funext fun w ↦ by
      dsimp only [F_neg_flat, F_neg, F_flat, Φ]
    rw [heq]
    exact (hF_sm.comp hΦ_sm.contDiffOn (mapsTo_preimage Φ Ω_jet)).neg
  have hu_neg_cd : ContDiffAt ℝ ∞ (uncurry u_neg) (x, t) := by
    change ContDiffAt ℝ ∞ (fun w : Euc n × ℝ ↦ -uncurry u w) (x, t)
    exact hu.neg
  have hsup := time_deriv_supersol_pde (M₀ := M₀) hab ht (hΩ.preimage hΦ_sm.continuous)
    hF_neg_sm hu_neg_cd hq_neg
    (fun s hs ↦ by
      dsimp only [F_neg, u_neg]
      rw [hderiv_neg, hgrad_neg, hhess_neg, neg_neg, neg_neg, neg_neg, hpde s hs])
    (by
      change |fderiv ℝ F_neg_flat q_neg (0, 1, 0, 0, 0)| ≤ L_F
      rw [hF_neg_fd, show Φ (0, 1, 0, 0, 0) = ((0, 1, 0, 0, 0) : Jet5 n) by simp [Φ], abs_neg]
      exact hLt)
    (by
      change |fderiv ℝ F_neg_flat q_neg (0, 0, 1, 0, 0)| ≤ L_F
      have h0 : Φ ((0, 0, 1, 0, 0) : Jet5 n) = -((0, 0, 1, 0, 0) : Jet5 n) := by
        simp [Φ, neg_zero]
      rw [hF_neg_fd, h0, map_neg, neg_neg]
      exact hLz)
    (by simpa [hderiv_neg] using hdt_bd)
  dsimp only at hsup
  have hv_eq : (fun y s ↦ M₀ + deriv (u_neg y) s) = v := by
    ext y s; simp [v, hderiv_neg, sub_eq_add_neg]
  have hmp_eq : matrixPartialDeriv (F_neg x t (u_neg x t) (gradient (fun y ↦ u_neg y t) x))
      (hessianMatrix (fun y ↦ u_neg y t) x) =
      matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
        (hessianMatrix (fun y ↦ u y t) x) := by
    rw [hgrad_neg, hhess_neg]; dsimp only [F_neg, u_neg]; simp only [neg_neg]
    ext i j; rw [matrixPartialDeriv_apply, matrixPartialDeriv_apply]
    let g_loc : ℝ → ℝ := fun s ↦ F x t (u x t) (gradient (fun y ↦ u y t) x)
      (hessianMatrix (fun y ↦ u y t) x + s • Matrix.single i j (1 : ℝ))
    have hfun : (fun s : ℝ ↦ -F x t (u x t) (gradient (fun y ↦ u y t) x)
        (-(-hessianMatrix (fun y ↦ u y t) x + s • Matrix.single i j (1 : ℝ)))) =
        fun s ↦ -g_loc (-s) := funext fun s ↦ by
      dsimp only [g_loc]; congr 2; ext a b; simp; ring
    rw [hfun, deriv_fun_neg_apply']
    have hcomp := deriv_comp_neg (f := g_loc) 0
    rw [neg_zero] at hcomp
    rw [hcomp, neg_neg]
  have hb_eq : (∑ i : Fin n,
      (fderiv ℝ F_neg_flat q_neg (0, 0, 0, EuclideanSpace.single i (1 : ℝ), 0)) •
        EuclideanSpace.single i (1 : ℝ)) = b_vec := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h0 : Φ ((0, 0, 0, EuclideanSpace.single i (1 : ℝ), 0) : Jet5 n) =
        -((0, 0, 0, EuclideanSpace.single i (1 : ℝ), 0) : Jet5 n) := by
      simp [Φ, neg_zero]
    rw [hF_neg_fd, h0, map_neg, neg_neg]
  have hsup' : -(L_F * (1 + M₂)) ≤ deriv (v x) t -
      (∑ i : Fin n, ∑ j : Fin n,
        matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x) i j * hessianMatrix (fun y ↦ v y t) x i j) -
      ⟪b_vec, gradient (fun y ↦ v y t) x⟫ := by
    have h1 := hsup
    rw [hmp_eq] at h1
    have h2 : (fun s ↦ M₀ + deriv (u_neg x) s) = v x := by
      ext s; exact congr_fun (congr_fun hv_eq x) s
    have h3 : (fun y ↦ M₀ + deriv (u_neg y) t) = fun y ↦ v y t := by
      ext y; exact congr_fun (congr_fun hv_eq y) t
    rw [h2, h3] at h1
    change -(L_F * (1 + M₂)) ≤ deriv (v x) t -
      (∑ i : Fin n, ∑ j : Fin n,
        matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x) i j * hessianMatrix (fun y ↦ v y t) x i j) -
      ⟪(∑ i : Fin n,
        (fderiv ℝ F_neg_flat q_neg (0, 0, 0, EuclideanSpace.single i (1 : ℝ), 0)) •
          EuclideanSpace.single i (1 : ℝ)), gradient (fun y ↦ v y t) x⟫ at h1
    rwa [hb_eq] at h1
  exact hsup'

private lemma rpow_add_le_add_rpow_of_le_one {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [Real.zero_rpow hp0.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [Real.zero_rpow hp0.ne']
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  have h1 : (a / (a + b)) ^ (1 : ℝ) ≤ (a / (a + b)) ^ p := Real.rpow_le_rpow_of_exponent_ge
    (div_pos ha_pos hab) (div_le_one_of_le₀ (by linarith) hab.le) hp1
  have h2 : (b / (a + b)) ^ (1 : ℝ) ≤ (b / (a + b)) ^ p := Real.rpow_le_rpow_of_exponent_ge
    (div_pos hb_pos hab) (div_le_one_of_le₀ (by linarith) hab.le) hp1
  rw [Real.rpow_one, Real.div_rpow ha hab.le p] at h1
  rw [Real.rpow_one, Real.div_rpow hb hab.le p] at h2
  have hsum : 1 ≤ a ^ p / (a + b) ^ p + b ^ p / (a + b) ^ p := by
    have heq : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
    linarith
  rwa [← add_div, one_le_div (Real.rpow_pos_of_pos hab p)] at hsum

private lemma add_rpow_le_two_rpow_local {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ q ≤ (2 * max a b) ^ q := Real.rpow_le_rpow (by linarith) hm hq.le
    _ = (2 : ℝ) ^ q * (max a b) ^ q := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
    _ ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := mul_le_mul_of_nonneg_left (by
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha q]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb q]) (by positivity)

private lemma scalar_sSup_osc_holder
    {U K : Set (Euc n)} {w : Euc n × ℝ → ℝ}
    {Lam₀ M₂ ε d_x r₀ c_rad θ_s η C_E β₁ L_w t₀ T : ℝ}
    (hn : 0 < n) (hLam_pos : 0 < Lam₀) (hM₂ : 0 ≤ M₂) (hε : 0 < ε) (hKne : K.Nonempty)
    (hdx_pos : 0 < d_x) (hdx_sub : ∀ x ∈ K, closedBall x (2 * d_x) ⊆ U)
    (hr₀_le1 : r₀ ≤ 1)
    (hc_pos : 0 < c_rad) (hc_r0 : c_rad ≤ r₀)
    (hc_dx : c_rad ≤ d_x / (40 * √(n : ℝ)))
    (hc_t : c_rad ≤ √(ε / (128 * parabolicTimeScale n Lam₀)))
    (hθs_pos : 0 < θ_s) (hη_pos : 0 < η) (hη_lt1 : η < 1) (hCE_nn : 0 ≤ C_E)
    (hβ₁_pos : 0 < β₁) (hβ₁_lt1 : β₁ < 1) (hβ_η : η * (2 / θ_s) ^ β₁ ≤ (1 + η) / 2)
    (hT : t₀ + ε ≤ T)
    (hw_cd : ∀ z ∈ {x : Euc n | ∃ y ∈ K, dist x y ≤ d_x} ×ˢ Icc (t₀ + ε / 2) T,
      ContDiffAt ℝ ∞ w z)
    (hw_abs : ∀ z ∈ U ×ˢ Ioc t₀ T, |w z| ≤ M₂)
    (hLw_nn : 0 ≤ L_w)
    (hLw_lip : ∀ z₁ ∈ {x : Euc n | ∃ y ∈ K, dist x y ≤ d_x} ×ˢ Icc (t₀ + ε / 2) T,
      ∀ z₂ ∈ {x : Euc n | ∃ y ∈ K, dist x y ≤ d_x} ×ˢ Icc (t₀ + ε / 2) T,
      |w z₁ - w z₂| ≤ L_w * ‖z₁ - z₂‖)
    (hosc_con : ∀ {x_c : Euc n} {t_c r : ℝ}, 0 < r → r ≤ r₀ →
      parabolicCylinder n Lam₀ x_c t_c (2 * r) ⊆ U ×ˢ Ioc t₀ T →
      parabolicOscillation w (parabolicCylinder n Lam₀ x_c t_c (θ_s * r)) ≤
        η * parabolicOscillation w (parabolicCylinder n Lam₀ x_c t_c (2 * r)) + C_E * r ^ 2) :
    let h₀ := parabolicTimeScale n Lam₀
    let c_cyl := max (1 : ℝ) (1 / √(8 * h₀))
    let C_abs := max ((2 / (θ_s * c_rad)) ^ β₁ * (2 * M₂)) (C_E / θ_s ^ β₁)
    let C_A := (2 / (1 - η)) * C_abs
    let H_t := max (C_A * (2 * c_cyl) ^ β₁) (2 * M₂ / (c_rad / (2 * c_cyl)) ^ β₁)
    ∀ z₁ ∈ {x : Euc n | ∃ y ∈ K, dist x y ≤ d_x / 2} ×ˢ Icc (t₀ + 3 * ε / 4) T,
    ∀ z₂ ∈ {x : Euc n | ∃ y ∈ K, dist x y ≤ d_x / 2} ×ˢ Icc (t₀ + 3 * ε / 4) T,
      |w z₁ - w z₂| ≤ H_t * parabolicDist z₁ z₂ ^ β₁ := by
  intro h₀ c_cyl C_abs C_A H_t
  have hsqn_ge1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
  have hh₀_pos : 0 < h₀ := parabolicTimeScale_pos hn hLam_pos
  have hc_cyl_ge1 : 1 ≤ c_cyl := le_max_left _ _
  have hc_cyl_pos : 0 < c_cyl := by linarith
  have hC_abs_nn : 0 ≤ C_abs := le_trans (by positivity) (le_max_right _ _)
  have hC_A_nn : 0 ≤ C_A := mul_nonneg (div_nonneg (by norm_num) (by linarith)) hC_abs_nn
  let S : ℝ → Set (Euc n × ℝ) := fun σ ↦
    {x : Euc n | ∃ y ∈ K, dist x y ≤ (1 - σ) * d_x} ×ˢ Icc (t₀ + (1 + σ) * (ε / 2)) T
  have hS0_eq : S 0 = {x : Euc n | ∃ y ∈ K, dist x y ≤ d_x} ×ˢ Icc (t₀ + ε / 2) T := by
    simp [S]
  have hS0_sub : S 0 ⊆ U ×ˢ Ioc t₀ T := by
    rintro ⟨x, t⟩ ⟨⟨y, hyK, hxy⟩, ht1, ht2⟩
    refine ⟨hdx_sub y hyK (by rw [mem_closedBall]; linarith), by linarith, ht2⟩
  have hS_anti : ∀ {σ₁ σ₂ : ℝ}, σ₁ ≤ σ₂ → S σ₂ ⊆ S σ₁ := by
    rintro σ₁ σ₂ hle ⟨x, t⟩ ⟨⟨y, hyK, hxy⟩, ht1, ht2⟩
    have h1 : (1 - σ₂) * d_x ≤ (1 - σ₁) * d_x := mul_le_mul_of_nonneg_right (by linarith) hdx_pos.le
    have h2 : (1 + σ₁) * (ε / 2) ≤ (1 + σ₂) * (ε / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (half_pos hε).le
    exact ⟨⟨y, hyK, hxy.trans h1⟩, by linarith, ht2⟩
  have hcyl_sub : ∀ {σ : ℝ} {z : Euc n × ℝ} {ρ : ℝ}, σ ∈ Ioc (0 : ℝ) 1 → z ∈ S σ →
      ρ ∈ Ioc (0 : ℝ) (c_rad * σ) → parabolicCylinder n Lam₀ z.1 z.2 ρ ⊆ S (σ / 2) := by
    intro σ z ρ hσ hz hρ w' hw'
    rw [parabolicCylinder_eq] at hw'; rcases hz with ⟨⟨y, hyK, hzy⟩, _, hzt2⟩
    have hsp : 10 * √(n : ℝ) * ρ ≤ (σ / 2) * d_x := by
      have h1 : c_rad * (40 * √(n : ℝ)) ≤ d_x :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 40 * √(n : ℝ))).mp hc_dx
      have h2 : 40 * √(n : ℝ) * ρ ≤ 40 * √(n : ℝ) * (c_rad * σ) :=
        mul_le_mul_of_nonneg_left hρ.2 (by positivity)
      have h3 : (40 * √(n : ℝ) * c_rad) * σ ≤ d_x * σ :=
        mul_le_mul_of_nonneg_right (by linarith) hσ.1.le
      have h4 : 0 ≤ σ * d_x := mul_nonneg hσ.1.le hdx_pos.le
      linarith [mul_comm d_x σ]
    have htm : 8 * h₀ * ρ ^ 2 ≤ (σ / 2) * (ε / 2) := by
      have hcr2 : c_rad ^ 2 ≤ ε / (128 * h₀) := calc
        c_rad ^ 2 ≤ (√(ε / (128 * h₀))) ^ 2 := sq_le_sq' (by linarith [hc_pos]) hc_t
        _ = ε / (128 * h₀) := Real.sq_sqrt (by positivity)
      have hρ2 : ρ ^ 2 ≤ c_rad ^ 2 * σ := calc
        ρ ^ 2 ≤ (c_rad * σ) ^ 2 := sq_le_sq' (by linarith [hρ.1, hρ.2]) hρ.2
        _ = c_rad ^ 2 * (σ * σ) := by ring
        _ ≤ c_rad ^ 2 * σ := mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right hσ.1.le hσ.2) (sq_nonneg c_rad)
      have h8 : 8 * h₀ * c_rad ^ 2 ≤ ε / 16 := by
        have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * h₀)).mp hcr2; linarith
      have h9 := mul_le_mul_of_nonneg_left hρ2 (by positivity : (0 : ℝ) ≤ 8 * h₀)
      have h10 := mul_le_mul_of_nonneg_right h8 hσ.1.le
      have h11 : 0 ≤ σ * ε := mul_nonneg hσ.1.le hε.le
      linarith [mul_comm ε σ]
    refine ⟨⟨y, hyK, by have hw1 := mem_closedBall.mp hw'.1; linarith [dist_triangle w'.1 z.1 y]⟩,
      by change t₀ + (1 + σ / 2) * (ε / 2) ≤ w'.2; linarith [hw'.2.1], hw'.2.2.trans hzt2⟩
  have hQ_ne : ∀ z : Euc n × ℝ, ∀ {ρ : ℝ}, 0 < ρ →
      (parabolicCylinder n Lam₀ z.1 z.2 ρ).Nonempty := fun z {ρ} hρ ↦ ⟨z, by
    rw [parabolicCylinder_eq]
    have h0 : 0 ≤ 8 * h₀ * ρ ^ 2 := by positivity
    exact ⟨mem_closedBall_self (by positivity), by dsimp only [h₀] at h0; linarith, le_rfl⟩⟩
  have hQ_bdd : ∀ {z : Euc n × ℝ} {ρ : ℝ}, parabolicCylinder n Lam₀ z.1 z.2 ρ ⊆ S 0 →
      BddAbove (w '' parabolicCylinder n Lam₀ z.1 z.2 ρ) ∧
      BddBelow (w '' parabolicCylinder n Lam₀ z.1 z.2 ρ) := fun {z ρ} hsub ↦ by
    have hQ_cpt : IsCompact (parabolicCylinder n Lam₀ z.1 z.2 ρ) := by
      rw [parabolicCylinder_eq]; exact (isCompact_closedBall _ _).prod isCompact_Icc
    have hcont : ContinuousOn w (parabolicCylinder n Lam₀ z.1 z.2 ρ) := fun y hy ↦
      (hw_cd y (hS0_eq ▸ hsub hy)).continuousAt.continuousWithinAt
    exact ⟨(hQ_cpt.image_of_continuousOn hcont).bddAbove,
      (hQ_cpt.image_of_continuousOn hcont).bddBelow⟩
  let Ω : Euc n × ℝ → ℝ → ℝ := fun z ρ ↦ parabolicOscillation w (parabolicCylinder n Lam₀ z.1 z.2 ρ)
  let 𝒜 : Set ℝ := {v | ∃ (σ : ℝ) (z : Euc n × ℝ) (ρ : ℝ),
    σ ∈ Ioc (0 : ℝ) 1 ∧ z ∈ S σ ∧ ρ ∈ Ioc (0 : ℝ) (c_rad * σ) ∧ v = σ ^ β₁ * Ω z ρ / ρ ^ β₁}
  have h𝒜_ne : 𝒜.Nonempty := by
    rcases hKne with ⟨x₀, hx₀⟩
    exact ⟨1 ^ β₁ * Ω (x₀, T) c_rad / c_rad ^ β₁, 1, (x₀, T), c_rad,
      ⟨zero_lt_one, le_rfl⟩, ⟨⟨x₀, hx₀, by simp⟩, by linarith, le_rfl⟩, ⟨hc_pos, by linarith⟩, rfl⟩
  have h𝒜_bdd : BddAbove 𝒜 := by
    let C_lip : ℝ := L_w * max (20 * √(n : ℝ)) (8 * h₀)
    refine ⟨C_lip, ?_⟩
    rintro v ⟨σ, z, ρ, hσ, hz, hρ, rfl⟩
    have hsub0 : parabolicCylinder n Lam₀ z.1 z.2 ρ ⊆ S 0 :=
      (hcyl_sub hσ hz hρ).trans (hS_anti (by linarith [hσ.1] : (0 : ℝ) ≤ σ / 2))
    have hρ_le1 : ρ ≤ 1 := hρ.2.trans ((mul_le_of_le_one_right hc_pos.le hσ.2).trans
      (hc_r0.trans hr₀_le1))
    have hΩ_lip : Ω z ρ ≤ C_lip * ρ := by
      refine parabolicOscillation_le_of_forall_abs_sub_le (hQ_ne z hρ.1) fun w₁ hw₁ w₂ hw₂ ↦ ?_
      have hnorm : ‖w₁ - w₂‖ ≤ max (20 * √(n : ℝ)) (8 * h₀) * ρ := by
        rw [parabolicCylinder_eq] at hw₁ hw₂; rw [Prod.norm_def]
        refine max_le ?_ ?_
        · have h1 : dist w₁.1 z.1 ≤ 10 * √(n : ℝ) * ρ := mem_closedBall.mp hw₁.1
          have h2 : dist w₂.1 z.1 ≤ 10 * √(n : ℝ) * ρ := mem_closedBall.mp hw₂.1
          have h3 : ‖w₁.1 - w₂.1‖ ≤ 20 * √(n : ℝ) * ρ := by
            rw [← dist_eq_norm]; linarith [dist_triangle_right w₁.1 w₂.1 z.1]
          exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ.1.le)
        · rw [Real.norm_eq_abs]
          have h3 : |w₁.2 - w₂.2| ≤ 8 * h₀ * ρ ^ 2 :=
            abs_le.mpr ⟨by linarith [hw₁.2.1, hw₂.2.2], by linarith [hw₁.2.2, hw₂.2.1]⟩
          have hρ2 : ρ ^ 2 ≤ ρ := by rw [sq]; exact mul_le_of_le_one_right hρ.1.le hρ_le1
          exact (h3.trans (mul_le_mul_of_nonneg_left hρ2 (by positivity))).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hρ.1.le)
      calc |w w₁ - w w₂|
          ≤ L_w * ‖w₁ - w₂‖ := hLw_lip w₁ (hS0_eq ▸ hsub0 hw₁) w₂ (hS0_eq ▸ hsub0 hw₂)
        _ ≤ L_w * (max (20 * √(n : ℝ)) (8 * h₀) * ρ) := mul_le_mul_of_nonneg_left hnorm hLw_nn
        _ = C_lip * ρ := by dsimp only [C_lip]; ring
    have hΩ_nn := parabolicOscillation_nonneg (hQ_ne z hρ.1) (hQ_bdd hsub0).1 (hQ_bdd hsub0).2
    have hρβ_pos : 0 < ρ ^ β₁ := Real.rpow_pos_of_pos hρ.1 β₁
    calc σ ^ β₁ * Ω z ρ / ρ ^ β₁
        ≤ 1 * (C_lip * ρ) / ρ ^ β₁ := div_le_div_of_nonneg_right
            (mul_le_mul (Real.rpow_le_one hσ.1.le hσ.2 hβ₁_pos.le) hΩ_lip hΩ_nn zero_le_one)
            hρβ_pos.le
      _ = C_lip * ρ ^ (1 - β₁) := by rw [Real.rpow_sub hρ.1, Real.rpow_one]; ring
      _ ≤ C_lip * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one hρ.1.le hρ_le1 (by linarith))
          (mul_nonneg hLw_nn (le_trans (by positivity) (le_max_left _ _)))
      _ = C_lip := mul_one C_lip
  let A_β : ℝ := sSup 𝒜
  have hA_nn : 0 ≤ A_β := by
    rcases h𝒜_ne with ⟨_, σ, z, ρ, hσ, hz, hρ, rfl⟩
    have hsub0 : parabolicCylinder n Lam₀ z.1 z.2 ρ ⊆ S 0 :=
      (hcyl_sub hσ hz hρ).trans (hS_anti (by linarith [hσ.1] : (0 : ℝ) ≤ σ / 2))
    exact (div_nonneg (mul_nonneg (Real.rpow_nonneg hσ.1.le β₁)
      (parabolicOscillation_nonneg (hQ_ne z hρ.1) (hQ_bdd hsub0).1 (hQ_bdd hsub0).2))
      (Real.rpow_nonneg hρ.1.le β₁)).trans (le_csSup h𝒜_bdd ⟨σ, z, ρ, hσ, hz, hρ, rfl⟩)
  have hA_mem_le : ∀ {σ : ℝ} {z : Euc n × ℝ} {ρ : ℝ},
      σ ∈ Ioc (0 : ℝ) 1 → z ∈ S σ → ρ ∈ Ioc (0 : ℝ) (c_rad * σ) → Ω z ρ ≤ A_β * (ρ / σ) ^ β₁ := by
    intro σ z ρ hσ hz hρ
    have hle : σ ^ β₁ * Ω z ρ / ρ ^ β₁ ≤ A_β := le_csSup h𝒜_bdd ⟨σ, z, ρ, hσ, hz, hρ, rfl⟩
    have h1 : σ ^ β₁ * Ω z ρ ≤ A_β * ρ ^ β₁ :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hρ.1 β₁)).mp hle
    have h2 : Ω z ρ ≤ A_β * (ρ ^ β₁ / σ ^ β₁) := by
      rw [mul_div_assoc']
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hσ.1 β₁)).mpr ((mul_comm _ _).trans_le h1)
    rwa [← Real.div_rpow hρ.1.le hσ.1.le β₁] at h2
  have hA_absorb : A_β ≤ ((1 + η) / 2) * A_β + C_abs := by
    refine csSup_le h𝒜_ne ?_
    rintro v ⟨σ, z, ρ, hσ, hz, hρ, rfl⟩
    have hσ_pos : 0 < σ := hσ.1
    have hρ_pos : 0 < ρ := hρ.1
    have hsub0 : parabolicCylinder n Lam₀ z.1 z.2 ρ ⊆ S 0 :=
      (hcyl_sub hσ hz hρ).trans (hS_anti (by linarith [hσ.1] : (0 : ℝ) ≤ σ / 2))
    by_cases hcase : ρ ≤ (θ_s / 2) * c_rad * σ
    · let r : ℝ := ρ / θ_s
      have hr_pos : 0 < r := div_pos hρ_pos hθs_pos
      have hθr : θ_s * r = ρ := mul_div_cancel₀ ρ hθs_pos.ne'
      have h2r_mem : 2 * r ∈ Ioc (0 : ℝ) (c_rad * σ) := by
        refine ⟨by linarith, le_of_mul_le_mul_left ?_ hθs_pos⟩
        calc θ_s * (2 * r) = 2 * (θ_s * r) := by ring
          _ = 2 * ρ := by rw [hθr]
          _ ≤ 2 * ((θ_s / 2) * c_rad * σ) := mul_le_mul_of_nonneg_left hcase (by norm_num)
          _ = θ_s * (c_rad * σ) := by ring
      have hr_le_r0 : r ≤ r₀ := by
        have h1 : 2 * r ≤ c_rad * σ := h2r_mem.2
        have h2 : c_rad * σ ≤ r₀ := (mul_le_of_le_one_right hc_pos.le hσ.2).trans hc_r0
        linarith
      have hcon := hosc_con hr_pos hr_le_r0 ((hcyl_sub hσ hz h2r_mem).trans
        ((hS_anti (by linarith [hσ.1] : (0 : ℝ) ≤ σ / 2)).trans hS0_sub))
      rw [show σ ^ β₁ * Ω z ρ / ρ ^ β₁ = (σ / (θ_s * r)) ^ β₁ * Ω z ρ by
        rw [hθr, Real.div_rpow hσ_pos.le hρ_pos.le β₁]; ring]
      have hfac_pos : 0 < (σ / (θ_s * r)) ^ β₁ := Real.rpow_pos_of_pos (by positivity) β₁
      have ht1 : (σ / (θ_s * r)) ^ β₁ * (η * Ω z (2 * r)) ≤ ((1 + η) / 2) * A_β := by
        have hmul_rp : (σ / (θ_s * r)) ^ β₁ * (2 * r / σ) ^ β₁ = (2 / θ_s) ^ β₁ := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; field_simp [hσ_pos.ne', hr_pos.ne', hθs_pos.ne']
        calc (σ / (θ_s * r)) ^ β₁ * (η * Ω z (2 * r))
            ≤ (σ / (θ_s * r)) ^ β₁ * (η * (A_β * (2 * r / σ) ^ β₁)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA_mem_le hσ hz h2r_mem)
                hη_pos.le) hfac_pos.le
          _ = η * ((σ / (θ_s * r)) ^ β₁ * (2 * r / σ) ^ β₁) * A_β := by ring
          _ = η * (2 / θ_s) ^ β₁ * A_β := by rw [hmul_rp]
          _ ≤ ((1 + η) / 2) * A_β := mul_le_mul_of_nonneg_right hβ_η hA_nn
      have ht2 : (σ / (θ_s * r)) ^ β₁ * (C_E * r ^ 2) ≤ C_abs := by
        have hr_le1 : r ≤ 1 := hr_le_r0.trans hr₀_le1
        have hprod : (σ / (θ_s * r)) ^ β₁ * r ^ 2 ≤ 1 / θ_s ^ β₁ := by
          have hden : 0 < θ_s * r := mul_pos hθs_pos hr_pos
          rw [Real.div_rpow hσ_pos.le hden.le β₁, Real.mul_rpow hθs_pos.le hr_pos.le]
          have hrr : r ^ 2 / r ^ β₁ = r ^ (2 - β₁) := by
            rw [← Real.rpow_two r, Real.rpow_sub hr_pos]
          rw [show σ ^ β₁ / (θ_s ^ β₁ * r ^ β₁) * r ^ 2 = (σ ^ β₁ * (r ^ 2 / r ^ β₁)) / θ_s ^ β₁
            by ring, hrr]
          exact div_le_div_of_nonneg_right ((mul_le_mul (Real.rpow_le_one hσ_pos.le hσ.2 hβ₁_pos.le)
            (Real.rpow_le_one hr_pos.le hr_le1 (by linarith))
            (Real.rpow_nonneg hr_pos.le _) zero_le_one).trans_eq (mul_one 1))
            (Real.rpow_nonneg hθs_pos.le β₁)
        calc (σ / (θ_s * r)) ^ β₁ * (C_E * r ^ 2)
            = C_E * ((σ / (θ_s * r)) ^ β₁ * r ^ 2) := by ring
          _ ≤ C_E * (1 / θ_s ^ β₁) := mul_le_mul_of_nonneg_left hprod hCE_nn
          _ = C_E / θ_s ^ β₁ := by ring
          _ ≤ C_abs := le_max_right _ _
      have hcon' : Ω z ρ ≤ η * Ω z (2 * r) + C_E * r ^ 2 := by
        simpa only [Ω, hθr] using hcon
      calc (σ / (θ_s * r)) ^ β₁ * Ω z ρ
          ≤ (σ / (θ_s * r)) ^ β₁ * (η * Ω z (2 * r) + C_E * r ^ 2) :=
            mul_le_mul_of_nonneg_left hcon' hfac_pos.le
        _ = (σ / (θ_s * r)) ^ β₁ * (η * Ω z (2 * r)) + (σ / (θ_s * r)) ^ β₁ * (C_E * r ^ 2) := by
            ring
        _ ≤ ((1 + η) / 2) * A_β + C_abs := add_le_add ht1 ht2
    · push Not at hcase
      have hratio : σ / ρ ≤ 2 / (θ_s * c_rad) := by
        rw [div_le_div_iff₀ hρ_pos (by positivity)]; linarith
      have hΩ_bd : Ω z ρ ≤ 2 * M₂ :=
        parabolicOscillation_le_of_forall_abs_sub_le (hQ_ne z hρ_pos) fun w₁ hw₁ w₂ hw₂ ↦ by
          have h1 := hw_abs w₁ (hS0_sub (hsub0 hw₁))
          have h2 := hw_abs w₂ (hS0_sub (hsub0 hw₂))
          linarith [abs_sub (w w₁) (w w₂)]
      rw [show σ ^ β₁ * Ω z ρ / ρ ^ β₁ = (σ / ρ) ^ β₁ * Ω z ρ by
        rw [Real.div_rpow hσ_pos.le hρ_pos.le β₁]; ring]
      have hbd := mul_le_mul (Real.rpow_le_rpow (by positivity) hratio hβ₁_pos.le) hΩ_bd
        (parabolicOscillation_nonneg (hQ_ne z hρ_pos) (hQ_bdd hsub0).1 (hQ_bdd hsub0).2)
        (Real.rpow_nonneg (by positivity) β₁)
      have hterm : 0 ≤ ((1 + η) / 2) * A_β := mul_nonneg (by linarith) hA_nn
      calc (σ / ρ) ^ β₁ * Ω z ρ ≤ (2 / (θ_s * c_rad)) ^ β₁ * (2 * M₂) := hbd
        _ ≤ C_abs := le_max_left _ _
        _ ≤ ((1 + η) / 2) * A_β + C_abs := le_add_of_nonneg_left hterm
  have hA_le : A_β ≤ C_A := by
    have h1m : 0 < 1 - η := by linarith
    have h2 : A_β * (1 - η) ≤ 2 * C_abs := by linarith
    exact ((le_div_iff₀ h1m).mpr h2).trans_eq (by dsimp only [C_A]; ring)
  have hord : ∀ z₁ ∈ S (1 / 2), ∀ z₂ ∈ S (1 / 2), z₁.2 ≤ z₂.2 →
      |w z₁ - w z₂| ≤ H_t * parabolicDist z₁ z₂ ^ β₁ := by
    intro z₁ hz₁ z₂ hz₂ ht12
    by_cases heq : z₁ = z₂
    · subst heq; simp only [sub_self, abs_zero, parabolicDist_self]
      exact mul_nonneg (le_trans (by positivity) (le_max_left _ _)) (Real.rpow_nonneg le_rfl β₁)
    let d : ℝ := parabolicDist z₁ z₂
    have hd_pos : 0 < d := by
      dsimp only [d]; rw [parabolicDist_def]; by_contra hle; push Not at hle
      have h1 : ‖z₁.1 - z₂.1‖ = 0 := by
        linarith [norm_nonneg (z₁.1 - z₂.1), Real.sqrt_nonneg |z₁.2 - z₂.2|]
      have h2 : √|z₁.2 - z₂.2| = 0 := by
        linarith [norm_nonneg (z₁.1 - z₂.1), Real.sqrt_nonneg |z₁.2 - z₂.2|]
      exact heq (Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp h1))
        (sub_eq_zero.mp (abs_eq_zero.mp ((Real.sqrt_eq_zero (abs_nonneg _)).mp h2))))
    let ρ : ℝ := c_cyl * d
    have hρ_pos : 0 < ρ := mul_pos hc_cyl_pos hd_pos
    by_cases hρ_sm : ρ ≤ c_rad * (1 / 2)
    · have hhalf : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hQ_sub0 : parabolicCylinder n Lam₀ z₂.1 z₂.2 ρ ⊆ S 0 :=
        (hcyl_sub hhalf hz₂ ⟨hρ_pos, hρ_sm⟩).trans (hS_anti (by norm_num))
      have hz₂_in : z₂ ∈ parabolicCylinder n Lam₀ z₂.1 z₂.2 ρ := by
        rw [parabolicCylinder_eq]; have : 0 ≤ 8 * h₀ * ρ ^ 2 := by positivity
        exact ⟨mem_closedBall_self (by positivity), by dsimp only [h₀] at this; linarith, le_rfl⟩
      have hz₁_in : z₁ ∈ parabolicCylinder n Lam₀ z₂.1 z₂.2 ρ := by
        rw [parabolicCylinder_eq]; refine ⟨?_, ?_, ht12⟩
        · rw [mem_closedBall, dist_eq_norm]
          have h1 : ‖z₁.1 - z₂.1‖ ≤ d := by
            dsimp only [d]; rw [parabolicDist_def]; linarith [Real.sqrt_nonneg |z₁.2 - z₂.2|]
          exact h1.trans ((le_mul_of_one_le_left hd_pos.le hc_cyl_ge1).trans
            (le_mul_of_one_le_left hρ_pos.le (by linarith [hsqn_ge1])))
        · have h1 : √|z₁.2 - z₂.2| ≤ d := by
            dsimp only [d]; rw [parabolicDist_def]; linarith [norm_nonneg (z₁.1 - z₂.1)]
          have h2 : |z₁.2 - z₂.2| ≤ d ^ 2 := by
            calc |z₁.2 - z₂.2| = (√|z₁.2 - z₂.2|) ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
              _ ≤ d ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg |z₁.2 - z₂.2|]) h1
          have h3 : 1 ≤ 8 * h₀ * c_cyl ^ 2 := by
            have hinv_nn : 0 ≤ 1 / √(8 * h₀) := by positivity
            have hsq := sq_le_sq' (by linarith [hc_cyl_pos, hinv_nn])
              (le_max_right (1 : ℝ) (1 / √(8 * h₀)))
            rw [div_pow, one_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)] at hsq
            linarith [mul_comm (c_cyl ^ 2) (8 * h₀)]
          have h4 : z₂.2 - z₁.2 = |z₁.2 - z₂.2| := by
            rw [abs_of_nonpos (sub_nonpos.mpr ht12)]; ring
          have h5 : d ^ 2 ≤ 8 * h₀ * ρ ^ 2 := by
            rw [show 8 * h₀ * ρ ^ 2 = (8 * h₀ * c_cyl ^ 2) * d ^ 2 by dsimp only [ρ]; ring]
            exact le_mul_of_one_le_left (sq_nonneg d) h3
          dsimp only [h₀] at h5; linarith
      have hosc1 := abs_sub_le_parabolicOscillation
        (hQ_bdd hQ_sub0).1 (hQ_bdd hQ_sub0).2 hz₁_in hz₂_in
      have hosc2 : Ω z₂ ρ ≤ C_A * (2 * c_cyl) ^ β₁ * d ^ β₁ := by
        have h1 := (hA_mem_le hhalf hz₂ ⟨hρ_pos, hρ_sm⟩).trans
          (mul_le_mul_of_nonneg_right hA_le
            (Real.rpow_nonneg (div_nonneg hρ_pos.le (by norm_num)) β₁))
        rw [show ρ / (1 / 2 : ℝ) = (2 * c_cyl) * d by dsimp only [ρ]; ring,
          Real.mul_rpow (by positivity) hd_pos.le, ← mul_assoc] at h1
        exact h1
      exact (hosc1.trans hosc2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd_pos.le β₁))
    · push Not at hρ_sm
      have hd_gt : c_rad / (2 * c_cyl) ≤ d := by
        rw [div_le_iff₀ (by positivity)]; dsimp only [ρ] at hρ_sm; linarith
      have h1 := hw_abs z₁ (hS0_sub (hS_anti (by norm_num) hz₁))
      have h2 := hw_abs z₂ (hS0_sub (hS_anti (by norm_num) hz₂))
      have hpos_den : 0 < (c_rad / (2 * c_cyl)) ^ β₁ := Real.rpow_pos_of_pos (by positivity) β₁
      calc |w z₁ - w z₂| ≤ 2 * M₂ := (abs_sub _ _).trans (by linarith)
        _ = (2 * M₂ / (c_rad / (2 * c_cyl)) ^ β₁) * (c_rad / (2 * c_cyl)) ^ β₁ := by
          field_simp [hpos_den.ne']
        _ ≤ H_t * d ^ β₁ := mul_le_mul (le_max_right _ _)
          (Real.rpow_le_rpow (by positivity) hd_gt hβ₁_pos.le) hpos_den.le
          (le_trans (by positivity) (le_max_left _ _))
  intro z₁ hz₁ z₂ hz₂
  have hz₁' : z₁ ∈ S (1 / 2) := ⟨by
    rcases hz₁.1 with ⟨y, hy, hxy⟩; refine ⟨y, hy, by linarith⟩, by linarith [hz₁.2.1], hz₁.2.2⟩
  have hz₂' : z₂ ∈ S (1 / 2) := ⟨by
    rcases hz₂.1 with ⟨y, hy, hxy⟩; refine ⟨y, hy, by linarith⟩, by linarith [hz₂.2.1], hz₂.2.2⟩
  rcases le_total z₁.2 z₂.2 with h12 | h21
  · exact hord z₁ hz₁' z₂ hz₂' h12
  · rw [abs_sub_comm, parabolicDist_comm]; exact hord z₂ hz₂' z₁ hz₁' h21

/-- Interior parabolic `C^{0,β₁}` estimate for the time derivative `∂_t u` via
`parabolic_weak_harnack`, without Hessian concavity assumptions. -/
theorem scalarTrace_timeDeriv_holder
    {U K : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ} {lam₀ Lam₀ M₂ ε : ℝ}
    (hn : 0 < n) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΩ : IsOpen Ω_jet) (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
      EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
      F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) (hε : 0 < ε) :
    ∃ d_x β₁ H_t : ℝ, 0 < d_x ∧ (∀ x ∈ K, closedBall x (2 * d_x) ⊆ U) ∧
      0 < β₁ ∧ β₁ ≤ 1 / 2 ∧ 0 ≤ H_t ∧
      ∀ t₀ T u, t₀ + ε ≤ T →
        (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U, ∀ t ∈ Ioc t₀ T,
          (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
        (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, deriv (u x) t =
          F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
        (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
            (hessianMatrix (fun y ↦ u y t) x))) →
        (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
          |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
        ∀ z₁ ∈ {x : EuclideanSpace ℝ (Fin n) | ∃ y ∈ K, dist x y ≤ d_x / 2} ×ˢ
          Icc (t₀ + 3 * ε / 4) T,
        ∀ z₂ ∈ {x : EuclideanSpace ℝ (Fin n) | ∃ y ∈ K, dist x y ≤ d_x / 2} ×ˢ
          Icc (t₀ + 3 * ε / 4) T,
          |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤ H_t * parabolicDist z₁ z₂ ^ β₁ := by
  by_cases hKne : K.Nonempty
  · have hrad : ∀ y : K, ∃ r : ℝ, 0 < r ∧ closedBall y.1 (3 * r) ⊆ U := fun y ↦ by
      obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU y.1 (hKU y.2)
      refine ⟨R / 4, by linarith, fun w hw ↦ hR_sub ?_⟩
      rw [mem_ball]; exact lt_of_le_of_lt (mem_closedBall.mp hw) (by linarith)
    choose ρ_sp hρ_pos hρ_sub using hrad
    obtain ⟨S_cov, hS_cov⟩ := hK.elim_finite_subcover (fun y : K ↦ ball y.1 (ρ_sp y))
      (fun _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hρ_pos ⟨x, hx⟩)⟩
    have hS_ne : S_cov.Nonempty := by
      rcases hKne with ⟨x₀, hx₀⟩; obtain ⟨y, hyS, _⟩ := mem_iUnion₂.mp (hS_cov hx₀); exact ⟨y, hyS⟩
    let d_x : ℝ := S_cov.inf' hS_ne ρ_sp
    have hdx_pos : 0 < d_x := (Finset.lt_inf'_iff hS_ne).mpr fun y _ ↦ hρ_pos y
    have hdx_sub : ∀ x ∈ K, closedBall x (2 * d_x) ⊆ U := fun x hx w hw ↦ by
      obtain ⟨y, hyS, hxy⟩ := mem_iUnion₂.mp (hS_cov hx)
      have hdx_le : d_x ≤ ρ_sp y := Finset.inf'_le ρ_sp hyS
      refine hρ_sub y (mem_closedBall.mpr ?_)
      have h1 : dist w x ≤ 2 * d_x := mem_closedBall.mp hw
      have h2 : dist x y < ρ_sp y := mem_ball.mp hxy
      linarith [dist_triangle w x y]
    let K_p := parabolicJetSubset K_jet F lam₀ Lam₀
    have hKp_cpt : IsCompact K_p := isCompact_parabolicJetSubset hΩ hK_jet hK_sub hF_sm
    have hKp_sub : K_p ⊆ Ω_jet := (parabolicJetSubset_subset K_jet F lam₀ Lam₀).trans hK_sub
    obtain ⟨_, L_F, _, _, hLF_nn, _, hthick⟩ :=
      exists_jet_thickening_constants hΩ hKp_cpt hKp_sub hF_sm
    obtain ⟨p₀, C_wh, hp₀_pos, hp₀_half, hC_wh_pos, hwh⟩ :=
      parabolic_weak_harnack (n := n) hn hlam hLam
    have hp₀_le1 : p₀ ≤ 1 := hp₀_half.trans (by norm_num)
    have hLam_pos : 0 < Lam₀ := hlam.trans_le hLam
    let h₀ : ℝ := parabolicTimeScale n Lam₀
    have hh₀_pos : 0 < h₀ := parabolicTimeScale_pos hn hLam_pos
    let θ_s : ℝ := parabolicShrinkFactor n
    have hθs_pos : 0 < θ_s := parabolicShrinkFactor_pos hn
    have hθs_lt1 : θ_s < 1 := parabolicShrinkFactor_lt_one hn
    let r₀ : ℝ := min 1 (parabolicMaxDrift lam₀ / (8 * √(n : ℝ) * (L_F + 1)))
    have hr₀_pos : 0 < r₀ :=
      lt_min zero_lt_one (div_pos (parabolicMaxDrift_pos hlam) (by positivity))
    let c_rad : ℝ := min r₀ (min (d_x / (40 * √(n : ℝ))) (√(ε / (128 * h₀))))
    have hc_pos : 0 < c_rad := lt_min hr₀_pos
      (lt_min (div_pos hdx_pos (by positivity)) (Real.sqrt_pos.mpr (div_pos hε (by positivity))))
    have hc_r0 : c_rad ≤ r₀ := min_le_left _ _
    have hc_dx : c_rad ≤ d_x / (40 * √(n : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
    have hc_t : c_rad ≤ √(ε / (128 * h₀)) := (min_le_right _ _).trans (min_le_right _ _)
    let K₁ : ℝ := max 2 ((2 : ℝ) ^ p₀⁻¹ * C_wh)
    have hK₁_ge2 : 2 ≤ K₁ := le_max_left _ _
    have hK₁_pos : 0 < K₁ := by linarith
    let η : ℝ := (K₁ - 1) / K₁
    have hη_pos : 0 < η := div_pos (by linarith) hK₁_pos
    have hη_lt1 : η < 1 := (div_lt_one hK₁_pos).mpr (by linarith)
    let F₀ : ℝ := L_F * (1 + M₂)
    have hF₀_nn : 0 ≤ F₀ := mul_nonneg hLF_nn (by linarith)
    let C_E : ℝ := 2 * F₀
    have hCE_nn : 0 ≤ C_E := mul_nonneg (by norm_num) hF₀_nn
    have hlog_den : 0 < Real.log (2 / θ_s) := Real.log_pos ((one_lt_div hθs_pos).mpr (by linarith))
    have hlog_num : 0 < Real.log ((1 + η) / (2 * η)) :=
      Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
    let β₁ : ℝ := min (1 / 2) (Real.log ((1 + η) / (2 * η)) / Real.log (2 / θ_s))
    have hβ₁_pos : 0 < β₁ := lt_min (by norm_num) (div_pos hlog_num hlog_den)
    have hβ₁_half : β₁ ≤ 1 / 2 := min_le_left _ _
    have hβ₁_lt1 : β₁ < 1 := hβ₁_half.trans_lt (by norm_num)
    have hβ_η : η * (2 / θ_s) ^ β₁ ≤ (1 + η) / 2 := by
      have hmul : Real.log (2 / θ_s) * β₁ ≤ Real.log ((1 + η) / (2 * η)) := by
        have h := (le_div_iff₀ hlog_den).mp
          (min_le_right (1 / 2 : ℝ) (Real.log ((1 + η) / (2 * η)) / Real.log (2 / θ_s)))
        linarith
      have hrpow : (2 / θ_s) ^ β₁ ≤ (1 + η) / (2 * η) := by
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 / θ_s)]
        calc Real.exp (Real.log (2 / θ_s) * β₁) ≤ Real.exp (Real.log ((1 + η) / (2 * η))) :=
              Real.exp_le_exp.mpr hmul
          _ = (1 + η) / (2 * η) := Real.exp_log (by positivity)
      calc η * (2 / θ_s) ^ β₁ ≤ η * ((1 + η) / (2 * η)) := mul_le_mul_of_nonneg_left hrpow hη_pos.le
        _ = (1 + η) / 2 := by field_simp [hη_pos.ne']
    let C_abs : ℝ := max ((2 / (θ_s * c_rad)) ^ β₁ * (2 * M₂)) (C_E / θ_s ^ β₁)
    let C_A : ℝ := (2 / (1 - η)) * C_abs
    let c_cyl : ℝ := max 1 (1 / √(8 * h₀))
    let H_t : ℝ := max (C_A * (2 * c_cyl) ^ β₁) (2 * M₂ / (c_rad / (2 * c_cyl)) ^ β₁)
    refine ⟨d_x, β₁, H_t, hdx_pos, hdx_sub, hβ₁_pos, hβ₁_half,
      le_trans (by positivity) (le_max_left _ _), ?_⟩
    intro t₀ T u hT hu_sm hu_jet hu_pde hu_par hu_bd
    let S₀ : Set (Euc n × ℝ) := {x : Euc n | ∃ y ∈ K, dist x y ≤ d_x} ×ˢ Icc (t₀ + ε / 2) T
    have hS₀_cpt : IsCompact S₀ := by
      have heq : {x : Euc n | ∃ y ∈ K, dist x y ≤ d_x} =
          (fun p : Euc n × Euc n ↦ p.1 + p.2) '' (K ×ˢ closedBall (0 : Euc n) d_x) := by
        ext x; constructor
        · rintro ⟨y, hy, hxy⟩; refine ⟨(y, x - y), ⟨hy, ?_⟩, add_sub_cancel y x⟩
          simpa [mem_closedBall, dist_zero_right, ← dist_eq_norm] using hxy
        · rintro ⟨⟨y, v⟩, ⟨hy, hv⟩, rfl⟩
          exact ⟨y, hy, by simpa [mem_closedBall, dist_eq_norm] using hv⟩
      dsimp only [S₀]; rw [heq]
      exact ((hK.prod (isCompact_closedBall 0 d_x)).image
        (continuous_fst.add continuous_snd)).prod isCompact_Icc
    have hS₀_sub : S₀ ⊆ U ×ˢ Ioc t₀ T := by
      rintro ⟨x, t⟩ ⟨⟨y, hyK, hxy⟩, ht1, ht2⟩
      refine ⟨hdx_sub y hyK (by rw [mem_closedBall]; linarith), by linarith, ht2⟩
    let w : Euc n × ℝ → ℝ := fun z ↦ deriv (u z.1) z.2
    have hw_cd : ∀ z ∈ S₀, ContDiffAt ℝ ∞ w z := fun z hz ↦
      contDiffAt_deriv_slice (hu_sm z (hS₀_sub hz))
    have hw_abs : ∀ z ∈ U ×ˢ Ioc t₀ T, |w z| ≤ M₂ := fun z hz ↦ by
      have hb := hu_bd z.1 hz.1 z.2 hz.2
      have h4 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 i j| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [abs_nonneg (u z.1 z.2), norm_nonneg (gradient (fun y ↦ u y z.2) z.1)]
    obtain ⟨_, L_w, _, hLw_nn, _, hLw_lip⟩ := exists_bound_and_lipschitz_on_compact hS₀_cpt
      (fun z hz ↦ (hw_cd z hz).of_le (natCast_le_infty_sth 1))
    have hQ_ne : ∀ z : Euc n × ℝ, ∀ {ρ : ℝ}, 0 < ρ →
        (parabolicCylinder n Lam₀ z.1 z.2 ρ).Nonempty := fun z {ρ} hρ ↦ ⟨z, by
      rw [parabolicCylinder_eq]
      have h0 : 0 ≤ 8 * h₀ * ρ ^ 2 := by positivity
      exact ⟨mem_closedBall_self (by positivity), by dsimp only [h₀] at h0; linarith, le_rfl⟩⟩
    have hosc_con : ∀ {x_c : Euc n} {t_c r : ℝ}, 0 < r → r ≤ r₀ →
        parabolicCylinder n Lam₀ x_c t_c (2 * r) ⊆ U ×ˢ Ioc t₀ T →
        parabolicOscillation w (parabolicCylinder n Lam₀ x_c t_c (θ_s * r)) ≤
          η * parabolicOscillation w (parabolicCylinder n Lam₀ x_c t_c (2 * r)) + C_E * r ^ 2 := by
      intro x_c t_c r hr hr_le hQ2_U
      let Q2 := parabolicCylinder n Lam₀ x_c t_c (2 * r)
      let Q1 := parabolicCylinder n Lam₀ x_c t_c r
      let Qbot := parabolicBottomCylinder n Lam₀ x_c t_c r
      let Qs := parabolicCylinder n Lam₀ x_c t_c (θ_s * r)
      have hQ1_sub_Q2 : Q1 ⊆ Q2 := by
        rintro ⟨x, t⟩ hx; dsimp only [Q1, Q2] at hx ⊢; rw [parabolicCylinder_eq] at hx ⊢
        have h0 : 0 ≤ 8 * parabolicTimeScale n Lam₀ * r ^ 2 := by positivity
        have h2 : 8 * parabolicTimeScale n Lam₀ * (2 * r) ^ 2 =
            4 * (8 * parabolicTimeScale n Lam₀ * r ^ 2) := by ring
        have ht1 : t_c - 8 * parabolicTimeScale n Lam₀ * r ^ 2 ≤ t := hx.2.1
        have hsp : dist x x_c ≤ 10 * √(n : ℝ) * (2 * r) :=
          (mem_closedBall.mp hx.1).trans (by nlinarith [show 0 ≤ 10 * √(n : ℝ) * r by positivity])
        exact ⟨hsp, by change t_c - 8 * parabolicTimeScale n Lam₀ * (2 * r) ^ 2 ≤ t; linarith,
          hx.2.2⟩
      have hQs_sub_Qtop := parabolicCylinder_shrink_subset_top hn hLam_pos x_c (t_c := t_c) hr
      have hQs_sub_Q2 : Qs ⊆ Q2 :=
        hQs_sub_Qtop.trans ((parabolicTopCylinder_subset hn hLam_pos x_c hr).trans hQ1_sub_Q2)
      have hQbot_sub_Q1 : Qbot ⊆ Q1 := parabolicBottomCylinder_subset hn hLam_pos x_c hr
      have hQ2_cpt : IsCompact Q2 := by
        dsimp only [Q2]; rw [parabolicCylinder_eq]
        exact (isCompact_closedBall _ _).prod isCompact_Icc
      have hQs_cpt : IsCompact Qs := by
        dsimp only [Qs]; rw [parabolicCylinder_eq]
        exact (isCompact_closedBall _ _).prod isCompact_Icc
      have hw_cont2 : ContinuousOn w Q2 := fun z hz ↦
        (contDiffAt_deriv_slice (hu_sm z (hQ2_U hz))).continuousAt.continuousWithinAt
      have hQs_ne : Qs.Nonempty := hQ_ne (x_c, t_c) (mul_pos hθs_pos hr)
      let M := sSup (w '' Q2); let m := sInf (w '' Q2)
      let M' := sSup (w '' Qs); let m' := sInf (w '' Qs)
      have hbd2 : BddAbove (w '' Q2) ∧ BddBelow (w '' Q2) :=
        ⟨(hQ2_cpt.image_of_continuousOn hw_cont2).bddAbove,
         (hQ2_cpt.image_of_continuousOn hw_cont2).bddBelow⟩
      have hbds : BddAbove (w '' Qs) ∧ BddBelow (w '' Qs) :=
        ⟨(hQs_cpt.image_of_continuousOn (hw_cont2.mono hQs_sub_Q2)).bddAbove,
         (hQs_cpt.image_of_continuousOn (hw_cont2.mono hQs_sub_Q2)).bddBelow⟩
      obtain ⟨z_max, hz_max_mem, hz_max_eq⟩ :=
        hQs_cpt.exists_isMaxOn hQs_ne (hw_cont2.mono hQs_sub_Q2)
      obtain ⟨z_min, hz_min_mem, hz_min_eq⟩ :=
        hQs_cpt.exists_isMinOn hQs_ne (hw_cont2.mono hQs_sub_Q2)
      have hM'_eq : w z_max = M' := le_antisymm (le_csSup hbds.1 (mem_image_of_mem w hz_max_mem))
        (csSup_le (hQs_ne.image w) fun y hy ↦ by rcases hy with ⟨z, hz, rfl⟩; exact hz_max_eq hz)
      have hm'_eq : w z_min = m' := le_antisymm
        (le_csInf (hQs_ne.image w) fun y hy ↦ by rcases hy with ⟨z, hz, rfl⟩; exact hz_min_eq hz)
        (csInf_le hbds.2 (mem_image_of_mem w hz_min_mem))
      have hm_le_W : ∀ z ∈ Q2, m ≤ w z := fun z hz ↦ csInf_le hbd2.2 (mem_image_of_mem w hz)
      have hW_le_M : ∀ z ∈ Q2, w z ≤ M := fun z hz ↦ le_csSup hbd2.1 (mem_image_of_mem w hz)
      let F_flat : Jet5 n → ℝ := fun q ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
      let a_t : Euc n → ℝ → Mat n := fun y s ↦
        matrixPartialDeriv (F y s (u y s) (gradient (fun z' ↦ u z' s) y))
          (hessianMatrix (fun z' ↦ u z' s) y)
      let b_t : Euc n → ℝ → Euc n := fun y s ↦ ∑ i : Fin n,
        (fderiv ℝ F_flat (y, s, u y s, gradient (fun z' ↦ u z' s) y,
          hessianMatrix (fun z' ↦ u z' s) y) (0, 0, 0, EuclideanSpace.single i (1 : ℝ), 0)) •
          EuclideanSpace.single i (1 : ℝ)
      have hjet_Kp : ∀ z ∈ Q1,
          (z.1, z.2, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1,
            hessianMatrix (fun y ↦ u y z.2) z.1) ∈ K_p := fun z hz ↦
        mem_parabolicJetSubset.mpr
          ⟨hu_jet z.1 (hQ2_U (hQ1_sub_Q2 hz)).1 z.2 (hQ2_U (hQ1_sub_Q2 hz)).2,
           hessianMatrix_isSymm (((hu_sm z (hQ2_U (hQ1_sub_Q2 hz))).comp z.1
             (contDiffAt_id.prodMk contDiffAt_const)).of_le (natCast_le_infty_sth 2)),
           hu_par z.1 (hQ2_U (hQ1_sub_Q2 hz)).1 z.2 (hQ2_U (hQ1_sub_Q2 hz)).2⟩
      have ha_symm : ∀ z ∈ Q1, (a_t z.1 z.2).IsSymm := fun z hz ↦
        (isUniformlyParabolicMatrix_iff.mp (hu_par z.1 (hQ2_U (hQ1_sub_Q2 hz)).1 z.2
          (hQ2_U (hQ1_sub_Q2 hz)).2)).2.2.1
      have ha_low : ∀ z ∈ Q1, ∀ ξ : Euc n,
          lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a_t z.1 z.2 i j * ξ i * ξ j :=
        fun z hz ξ ↦ ((isUniformlyParabolicMatrix_iff.mp (hu_par z.1 (hQ2_U (hQ1_sub_Q2 hz)).1 z.2
          (hQ2_U (hQ1_sub_Q2 hz)).2)).2.2.2 ξ).1
      have ha_hi : ∀ z ∈ Q1, ∀ ξ : Euc n,
          ∑ i, ∑ j, a_t z.1 z.2 i j * ξ i * ξ j ≤ Lam₀ * ‖ξ‖ ^ 2 :=
        fun z hz ξ ↦ ((isUniformlyParabolicMatrix_iff.mp (hu_par z.1 (hQ2_U (hQ1_sub_Q2 hz)).1 z.2
          (hQ2_U (hQ1_sub_Q2 hz)).2)).2.2.2 ξ).2
      have hb_bd : ∀ z ∈ Q1, r * ‖b_t z.1 z.2‖ ≤ parabolicMaxDrift lam₀ / (8 * √(n : ℝ)) := by
        intro z hz; have hth : ‖b_t z.1 z.2‖ ≤ L_F := (hthick _ (hjet_Kp z hz)).2.2.2
        have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * √(n : ℝ) * (L_F + 1))).mp
          (hr_le.trans (min_le_right _ _))
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * √(n : ℝ))]
        have hstep : r * ‖b_t z.1 z.2‖ ≤ r * (L_F + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hr.le
        have hstep2 : (r * ‖b_t z.1 z.2‖) * (8 * √(n : ℝ)) ≤ (r * (L_F + 1)) * (8 * √(n : ℝ)) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
        linarith
      let v₁ : Euc n → ℝ → ℝ := fun y s ↦ M - w (y, s)
      let v₂ : Euc n → ℝ → ℝ := fun y s ↦ w (y, s) - m
      have hv1_cd : ∀ z ∈ Q1, ContDiffAt ℝ 2 (uncurry v₁) z := fun z hz ↦
        (contDiffAt_const.sub (contDiffAt_deriv_slice (hu_sm z (hQ2_U (hQ1_sub_Q2 hz))))).of_le
          (natCast_le_infty_sth 2)
      have hv2_cd : ∀ z ∈ Q1, ContDiffAt ℝ 2 (uncurry v₂) z := fun z hz ↦
        ((contDiffAt_deriv_slice (hu_sm z (hQ2_U (hQ1_sub_Q2 hz)))).sub contDiffAt_const).of_le
          (natCast_le_infty_sth 2)
      have hv1_sup : ∀ z ∈ Q1, -(L_F * (1 + M₂)) ≤ deriv (v₁ z.1) z.2 -
          (∑ i : Fin n, ∑ j : Fin n, a_t z.1 z.2 i j * hessianMatrix (fun y ↦ v₁ y z.2) z.1 i j) -
          ⟪b_t z.1 z.2, gradient (fun y ↦ v₁ y z.2) z.1⟫ := fun z hz ↦ by
        have hz2' : z.1 ∈ closedBall x_c (10 * √(n : ℝ) * r) ∧
            z.2 ∈ Icc (t_c - 8 * parabolicTimeScale n Lam₀ * r ^ 2) t_c := by
          dsimp only [Q1] at hz; rwa [parabolicCylinder_eq] at hz
        have hlt_ab : t_c - 8 * parabolicTimeScale n Lam₀ * r ^ 2 < t_c := by
          have hpos : 0 < 8 * parabolicTimeScale n Lam₀ * r ^ 2 := by positivity
          linarith
        have hth := hthick _ (hjet_Kp z hz)
        have hpde_line : ∀ s ∈ Icc (t_c - 8 * parabolicTimeScale n Lam₀ * r ^ 2) t_c,
            deriv (u z.1) s = F z.1 s (u z.1 s) (gradient (fun y ↦ u y s) z.1)
              (hessianMatrix (fun y ↦ u y s) z.1) := fun s hs ↦ by
          have hm : (z.1, s) ∈ Q2 :=
            hQ1_sub_Q2 (by dsimp only [Q1]; rw [parabolicCylinder_eq]; exact ⟨hz2'.1, hs⟩)
          exact hu_pde z.1 (hQ2_U hm).1 s (hQ2_U hm).2
        exact time_deriv_supersol_neg (M₀ := M) hlt_ab hz2'.2 hΩ hF_sm
          (hu_sm z (hQ2_U (hQ1_sub_Q2 hz)))
          (hK_sub (hu_jet z.1 (hQ2_U (hQ1_sub_Q2 hz)).1 z.2 (hQ2_U (hQ1_sub_Q2 hz)).2))
          hpde_line hth.2.1 hth.2.2.1 (hw_abs z (hQ2_U (hQ1_sub_Q2 hz)))
      have hv2_sup : ∀ z ∈ Q1, -(L_F * (1 + M₂)) ≤ deriv (v₂ z.1) z.2 -
          (∑ i : Fin n, ∑ j : Fin n, a_t z.1 z.2 i j * hessianMatrix (fun y ↦ v₂ y z.2) z.1 i j) -
          ⟪b_t z.1 z.2, gradient (fun y ↦ v₂ y z.2) z.1⟫ := fun z hz ↦ by
        have hz2' : z.1 ∈ closedBall x_c (10 * √(n : ℝ) * r) ∧
            z.2 ∈ Icc (t_c - 8 * parabolicTimeScale n Lam₀ * r ^ 2) t_c := by
          dsimp only [Q1] at hz; rwa [parabolicCylinder_eq] at hz
        have hlt_ab : t_c - 8 * parabolicTimeScale n Lam₀ * r ^ 2 < t_c := by
          have hpos : 0 < 8 * parabolicTimeScale n Lam₀ * r ^ 2 := by positivity
          linarith
        have hth := hthick _ (hjet_Kp z hz)
        have hpde_line : ∀ s ∈ Icc (t_c - 8 * parabolicTimeScale n Lam₀ * r ^ 2) t_c,
            deriv (u z.1) s = F z.1 s (u z.1 s) (gradient (fun y ↦ u y s) z.1)
              (hessianMatrix (fun y ↦ u y s) z.1) := fun s hs ↦ by
          have hm : (z.1, s) ∈ Q2 :=
            hQ1_sub_Q2 (by dsimp only [Q1]; rw [parabolicCylinder_eq]; exact ⟨hz2'.1, hs⟩)
          exact hu_pde z.1 (hQ2_U hm).1 s (hQ2_U hm).2
        have hsup := time_deriv_supersol_pde (M₀ := -m) hlt_ab hz2'.2 hΩ hF_sm
          (hu_sm z (hQ2_U (hQ1_sub_Q2 hz)))
          (hK_sub (hu_jet z.1 (hQ2_U (hQ1_sub_Q2 hz)).1 z.2 (hQ2_U (hQ1_sub_Q2 hz)).2))
          hpde_line hth.2.1 hth.2.2.1 (hw_abs z (hQ2_U (hQ1_sub_Q2 hz)))
        have hv2_eq : (fun y s ↦ -m + deriv (u y) s) = v₂ :=
          funext fun y ↦ funext fun s ↦ by dsimp [v₂, w]; ring
        rwa [hv2_eq] at hsup
      have hv1_wh := hwh (u := v₁) (a := a_t) (b := b_t) (x_c := x_c) (t_c := t_c) (r := r)
        (F₀ := F₀) hr hF₀_nn hv1_cd (fun z hz ↦ sub_nonneg.mpr (hW_le_M z (hQ1_sub_Q2 hz)))
        ha_symm ha_low ha_hi hb_bd hv1_sup (hQs_sub_Qtop hz_max_mem)
      have hv2_wh := hwh (u := v₂) (a := a_t) (b := b_t) (x_c := x_c) (t_c := t_c) (r := r)
        (F₀ := F₀) hr hF₀_nn hv2_cd (fun z hz ↦ sub_nonneg.mpr (hm_le_W z (hQ1_sub_Q2 hz)))
        ha_symm ha_low ha_hi hb_bd hv2_sup (hQs_sub_Qtop hz_min_mem)
      have hv1_top : v₁ z_max.1 z_max.2 = M - M' := by dsimp only [v₁]; rw [hM'_eq]
      have hv2_top : v₂ z_min.1 z_min.2 = m' - m := by dsimp only [v₂]; rw [hm'_eq]
      rw [hv1_top] at hv1_wh; rw [hv2_top] at hv2_wh
      have hMm_nn : 0 ≤ M - m := by
        linarith [hm_le_W _ (hQs_sub_Q2 hz_max_mem), hW_le_M _ (hQs_sub_Q2 hz_max_mem)]
      have hQbot_ne0 : volume Qbot ≠ 0 := by
        dsimp only [Qbot]; rw [volume_parabolicBottomCylinder n Lam₀ x_c hr]
        exact (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hr (n + 2)) hh₀_pos)).ne'
      have hQbot_top : volume Qbot ≠ ⊤ := by
        dsimp only [Qbot]; rw [volume_parabolicBottomCylinder n Lam₀ x_c hr]
        exact ENNReal.ofReal_ne_top
      have hQbot_m : MeasurableSet Qbot := measurableSet_parabolicBottomCylinder n Lam₀ x_c hr
      have hint1 : IntegrableOn (fun z : Euc n × ℝ ↦ (v₁ z.1 z.2) ^ p₀) Qbot :=
        integrableOn_rpow_parabolicBottomCylinder hn hLam_pos hr hp₀_pos hv1_cd
      have hint2 : IntegrableOn (fun z : Euc n × ℝ ↦ (v₂ z.1 z.2) ^ p₀) Qbot :=
        integrableOn_rpow_parabolicBottomCylinder hn hLam_pos hr hp₀_pos hv2_cd
      have havg_ineq : (M - m) ^ p₀ ≤
          (⨍ z in Qbot, (v₁ z.1 z.2) ^ p₀) + (⨍ z in Qbot, (v₂ z.1 z.2) ^ p₀) := by
        have h1 : ⨍ _z in Qbot, (M - m) ^ p₀ ≤
            ⨍ z in Qbot, ((v₁ z.1 z.2) ^ p₀ + (v₂ z.1 z.2) ^ p₀) := by
          rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_on (integrableOn_const (hs := hQbot_top))
              (hint1.add hint2) hQbot_m fun z hz ↦ ?_) (inv_nonneg.mpr ENNReal.toReal_nonneg)
          have heq : M - m = v₁ z.1 z.2 + v₂ z.1 z.2 := by dsimp only [v₁, v₂]; ring
          rw [heq]
          exact rpow_add_le_add_rpow_of_le_one
            (sub_nonneg.mpr (hW_le_M z (hQ1_sub_Q2 (hQbot_sub_Q1 hz))))
            (sub_nonneg.mpr (hm_le_W z (hQ1_sub_Q2 (hQbot_sub_Q1 hz)))) hp₀_pos hp₀_le1
        rw [setAverage_const hQbot_ne0 hQbot_top, setAverage_fun_add hint1 hint2] at h1
        exact h1
      have havg1_nn : 0 ≤ ⨍ z in Qbot, (v₁ z.1 z.2) ^ p₀ := by
        rw [setAverage_eq, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
          (setIntegral_nonneg hQbot_m fun z hz ↦
            Real.rpow_nonneg (sub_nonneg.mpr (hW_le_M z (hQ1_sub_Q2 (hQbot_sub_Q1 hz)))) p₀)
      have havg2_nn : 0 ≤ ⨍ z in Qbot, (v₂ z.1 z.2) ^ p₀ := by
        rw [setAverage_eq, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
          (setIntegral_nonneg hQbot_m fun z hz ↦
            Real.rpow_nonneg (sub_nonneg.mpr (hm_le_W z (hQ1_sub_Q2 (hQbot_sub_Q1 hz)))) p₀)
      have hMm_le : M - m ≤ (2 : ℝ) ^ p₀⁻¹ *
          ((⨍ z in Qbot, (v₁ z.1 z.2) ^ p₀) ^ p₀⁻¹ + (⨍ z in Qbot, (v₂ z.1 z.2) ^ p₀) ^ p₀⁻¹) := by
        calc M - m = ((M - m) ^ p₀) ^ p₀⁻¹ := (Real.rpow_rpow_inv hMm_nn hp₀_pos.ne').symm
          _ ≤ ((⨍ z in Qbot, (v₁ z.1 z.2) ^ p₀) + (⨍ z in Qbot, (v₂ z.1 z.2) ^ p₀)) ^ p₀⁻¹ :=
            Real.rpow_le_rpow (Real.rpow_nonneg hMm_nn p₀) havg_ineq (inv_pos.mpr hp₀_pos).le
          _ ≤ _ := add_rpow_le_two_rpow_local havg1_nn havg2_nn (inv_pos.mpr hp₀_pos)
      have hsum_nn : 0 ≤ (M - M') + (m' - m) + 2 * r ^ 2 * F₀ := by
        have h1 : 0 ≤ M - M' := sub_nonneg.mpr
          (by rw [← hM'_eq]; exact hW_le_M _ (hQs_sub_Q2 hz_max_mem))
        have h2 : 0 ≤ m' - m := sub_nonneg.mpr
          (by rw [← hm'_eq]; exact hm_le_W _ (hQs_sub_Q2 hz_min_mem))
        have h3 : 0 ≤ 2 * r ^ 2 * F₀ := by positivity
        linarith
      have hMm_K1 : M - m ≤ K₁ * ((M - M') + (m' - m) + 2 * r ^ 2 * F₀) := calc
        M - m ≤ (2 : ℝ) ^ p₀⁻¹ * (C_wh * (M - M' + r ^ 2 * F₀) + C_wh * (m' - m + r ^ 2 * F₀)) :=
          hMm_le.trans (mul_le_mul_of_nonneg_left (add_le_add hv1_wh hv2_wh) (by positivity))
        _ = ((2 : ℝ) ^ p₀⁻¹ * C_wh) * ((M - M') + (m' - m) + 2 * r ^ 2 * F₀) := by ring
        _ ≤ K₁ * ((M - M') + (m' - m) + 2 * r ^ 2 * F₀) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hsum_nn
      have hosc_eq2 : (M - M') + (m' - m) = (M - m) - (M' - m') := by ring
      rw [hosc_eq2] at hMm_K1
      rw [parabolicOscillation_def, parabolicOscillation_def]
      change M' - m' ≤ η * (M - m) + C_E * r ^ 2
      have hrearr : K₁ * (M' - m') ≤ (K₁ - 1) * (M - m) + K₁ * (C_E * r ^ 2) := by
        dsimp only [C_E]; linarith
      calc M' - m' = (K₁ * (M' - m')) / K₁ := by field_simp [hK₁_pos.ne']
        _ ≤ ((K₁ - 1) * (M - m) + K₁ * (C_E * r ^ 2)) / K₁ :=
          div_le_div_of_nonneg_right hrearr hK₁_pos.le
        _ = η * (M - m) + C_E * r ^ 2 := by dsimp only [η]; field_simp [hK₁_pos.ne']
    exact scalar_sSup_osc_holder hn hLam_pos hM₂ hε hKne hdx_pos hdx_sub (min_le_left _ _)
      hc_pos hc_r0 hc_dx hc_t hθs_pos hη_pos hη_lt1 hCE_nn hβ₁_pos hβ₁_lt1 hβ_η hT hw_cd hw_abs
      hLw_nn hLw_lip hosc_con
  · rw [not_nonempty_iff_eq_empty] at hKne; subst hKne
    refine ⟨1, 1 / 2, 0, one_pos, by simp, by norm_num, le_rfl, le_rfl, ?_⟩
    rintro t₀ T u - - - - - - z₁ ⟨⟨y, hy, -⟩, -⟩; exact hy.elim

end TimeDerivHolder

/-- For a scalar-trace operator `F(x, t, z, p, R) = Φ(x, t, z, p, ∑_{i, j} a_{ij}(x, p) R_{ij})`
on `Ω_jet`, its Hessian partial derivative matrix equals `∂_s Φ(...) • a(x, p)`. -/
theorem matrixPartialDeriv_of_scalarTrace
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Ω_Φ : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) × ℝ)}
    (hΩ : IsOpen Ω_jet) (hΩ_Φ : IsOpen Ω_Φ)
    (hΦ_sm : ContDiffOn ℝ ∞ (fun w : _ × _ × _ × _ × _ ↦
      Φ w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) Ω_Φ)
    (hmem : ∀ q ∈ Ω_jet,
      (q.1, q.2.1, q.2.2.1, q.2.2.2.1, ∑ i, ∑ j, a q.1 q.2.2.2.1 i j * q.2.2.2.2 i j) ∈ Ω_Φ)
    (heq : ∀ q ∈ Ω_jet, F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 =
      Φ q.1 q.2.1 q.2.2.1 q.2.2.2.1 (∑ i, ∑ j, a q.1 q.2.2.2.1 i j * q.2.2.2.2 i j))
    {q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ}
    (hq : q ∈ Ω_jet) :
    matrixPartialDeriv (F q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2 =
      deriv (Φ q.1 q.2.1 q.2.2.1 q.2.2.2.1) (∑ i, ∑ j, a q.1 q.2.2.2.1 i j * q.2.2.2.2 i j) •
        a q.1 q.2.2.2.1 := by
  ext i j
  rw [matrixPartialDeriv_apply, Matrix.smul_apply, smul_eq_mul]
  let g_lin : ℝ → Mat n := fun s ↦ q.2.2.2.2 + s • Matrix.single i j (1 : ℝ)
  let tr_fn : Mat n → ℝ := fun R ↦ ∑ a' : Fin n, ∑ b' : Fin n, a q.1 q.2.2.2.1 a' b' * R a' b'
  have htr_lin : ∀ s : ℝ,
      tr_fn (g_lin s) = tr_fn q.2.2.2.2 + s * a q.1 q.2.2.2.1 i j := fun s ↦ by
    dsimp only [tr_fn, g_lin]
    have hsum : ∑ a' : Fin n, ∑ b' : Fin n, a q.1 q.2.2.2.1 a' b' *
        (q.2.2.2.2 a' b' + s * (Matrix.single i j (1 : ℝ)) a' b') =
        (∑ a' : Fin n, ∑ b' : Fin n, a q.1 q.2.2.2.1 a' b' * q.2.2.2.2 a' b') +
        s * (∑ a' : Fin n, ∑ b' : Fin n,
          a q.1 q.2.2.2.1 a' b' * (Matrix.single i j (1 : ℝ)) a' b') := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ by ring
    have hsingle : ∑ a' : Fin n, ∑ b' : Fin n,
        a q.1 q.2.2.2.1 a' b' * (Matrix.single i j (1 : ℝ)) a' b' = a q.1 q.2.2.2.1 i j := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b' _ hb'; simp [hb'.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ ↦ ?_; simp [ha'.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hsingle] using hsum
  have hφ_ev : (fun s : ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 (g_lin s)) =ᶠ[𝓝 0]
      (fun s : ℝ ↦ Φ q.1 q.2.1 q.2.2.1 q.2.2.2.1 (tr_fn q.2.2.2.2 + s * a q.1 q.2.2.2.1 i j)) := by
    have hcont : Continuous (fun s : ℝ ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2.1, g_lin s)) := by fun_prop
    have h0 : (q.1, q.2.1, q.2.2.1, q.2.2.2.1, g_lin 0) ∈ Ω_jet := by simpa [g_lin] using hq
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hΩ.mem_nhds h0)] with s hs
    rw [heq _ hs]; dsimp only; rw [← htr_lin s]
  let Φ_flat : Euc n × ℝ × ℝ × Euc n × ℝ → ℝ := fun w ↦ Φ w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
  have h1 : DifferentiableAt ℝ Φ_flat (q.1, q.2.1, q.2.2.1, q.2.2.2.1, tr_fn q.2.2.2.2) :=
    ((hΦ_sm _ (hmem q hq)).contDiffAt (hΩ_Φ.mem_nhds (hmem q hq))).differentiableAt (by simp)
  have hpath : HasDerivAt (fun r : ℝ ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2.1, r))
      ((0 : Euc n), (0 : ℝ), (0 : ℝ), (0 : Euc n), (1 : ℝ)) (tr_fn q.2.2.2.2) :=
    (hasDerivAt_const _ q.1).prodMk ((hasDerivAt_const _ q.2.1).prodMk
      ((hasDerivAt_const _ q.2.2.1).prodMk
        ((hasDerivAt_const _ q.2.2.2.1).prodMk (hasDerivAt_id _))))
  have hΦ_hd0 : HasDerivAt (Φ q.1 q.2.1 q.2.2.1 q.2.2.2.1)
      (fderiv ℝ Φ_flat (q.1, q.2.1, q.2.2.1, q.2.2.2.1, tr_fn q.2.2.2.2) (0, 0, 0, 0, 1))
      (tr_fn q.2.2.2.2) := by
    simpa only [Function.comp_def, Φ_flat] using
      h1.hasFDerivAt.comp_hasDerivAt (tr_fn q.2.2.2.2) hpath
  have hinner : HasDerivAt (fun s : ℝ ↦ tr_fn q.2.2.2.2 + s * a q.1 q.2.2.2.1 i j)
      (a q.1 q.2.2.2.1 i j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a q.1 q.2.2.2.1 i j)).const_add
      (tr_fn q.2.2.2.2)
  have hg_hd : HasDerivAt (Φ q.1 q.2.1 q.2.2.1 q.2.2.2.1)
      (deriv (Φ q.1 q.2.1 q.2.2.1 q.2.2.2.1) (tr_fn q.2.2.2.2))
      (tr_fn q.2.2.2.2 + (0 : ℝ) * a q.1 q.2.2.2.1 i j) := by
    rw [zero_mul, add_zero, hΦ_hd0.deriv]
    exact hΦ_hd0
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ Φ q.1 q.2.1 q.2.2.1 q.2.2.2.1 (tr_fn q.2.2.2.2 + s * a q.1 q.2.2.2.1 i j))
      (deriv (Φ q.1 q.2.1 q.2.2.1 q.2.2.2.1) (tr_fn q.2.2.2.2) * a q.1 q.2.2.2.1 i j) 0 :=
    hg_hd.comp (0 : ℝ) hinner
  rw [hφ_ev.deriv_eq, hcomp.deriv]

/-- Uniform parabolicity descends from `φ • A` to `A` when `0 < c ≤ φ ≤ M_Φ`. -/
theorem isUniformlyParabolicMatrix_of_smul
    {lam₀ Lam₀ c M_Φ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀)
    (hc : 0 < c) (hM : c ≤ M_Φ) {φ : ℝ} (hφ_lo : c ≤ φ) (hφ_hi : φ ≤ M_Φ)
    (hA : IsUniformlyParabolicMatrix lam₀ Lam₀ (φ • A)) :
    IsUniformlyParabolicMatrix (lam₀ / M_Φ) (Lam₀ / c) A := by
  have hφ_pos : 0 < φ := hc.trans_le hφ_lo
  have hM_pos : 0 < M_Φ := hc.trans_le hM
  have hLam_pos : 0 < Lam₀ := hlam.trans_le hLam
  obtain ⟨_, _, hsym, hquad⟩ := isUniformlyParabolicMatrix_iff.mp hA
  refine isUniformlyParabolicMatrix_iff.mpr ⟨div_pos hlam hM_pos,
    div_le_div₀ hLam_pos.le hLam hc hM, ?_, fun ξ ↦ ?_⟩
  · ext i j
    have h := congr_fun (congr_fun hsym i) j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at h
    exact mul_left_cancel₀ hφ_pos.ne' h
  · have hq := hquad ξ
    have hsum : ∑ i, ∑ j, (φ • A) i j * ξ i * ξ j = φ * ∑ i, ∑ j, A i j * ξ i * ξ j := by
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum] at hq
    have hnn : 0 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j := by
      have h0 : 0 ≤ φ * ∑ i, ∑ j, A i j * ξ i * ξ j :=
        (mul_nonneg hlam.le (sq_nonneg _)).trans hq.1
      exact nonneg_of_mul_nonneg_right h0 hφ_pos
    constructor
    · rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
      exact hq.1.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hφ_hi hnn))
    · rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      exact ((mul_le_mul_of_nonneg_left hφ_lo hnn).trans_eq (mul_comm _ _)).trans hq.2

end TauCeti.PDE
end
