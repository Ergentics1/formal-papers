module


public import PaperLib.Analysis.Spectral.VariationalInertia
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic-Form Perturbation Theory for Courant–Fischer Eigenvalues

Algebraic, geometric, and topological stability of Courant–Fischer min-max variational eigenvalues
(`LinearMap.BilinForm.courantFischer`) for pairs of real bilinear forms `(a, b)`: Rayleigh quotient
scaling and shifting, subspace Rayleigh supremum comparison under two-sided form bounds,
variational upper and lower bounds, exact diagonal-basis supremum evaluation, injective linear
pullback invariance, dense-submodule invariance for continuous bilinear forms, two-sided
quadratic-form perturbation continuity over arbitrary filters, and concrete `Fin 2 → ℝ` witnesses
and sharpness counterexamples.

## Main declarations

* Definiteness & Rayleigh algebra: `IsPosDefOn.smul`, `IsNonnegOn.smul`,
  `rayleighQuotient_smul_left`, `rayleighQuotient_smul_right`, `rayleighQuotient_smul_both`,
  `rayleighQuotient_add_smul`, `subspaceRayleighSup_le_of_forall_le`,
  `le_subspaceRayleighSup_of_mem`, `subspaceRayleighSup_smul_both`, `subspaceRayleighSup_add_smul`,
  `subspaceRayleighSup_le_of_form_bounds`.
* Variational bounds, diagonal subspaces, scaling, shift, and pullback invariance:
  `bddBelow_courantFischerSet_of_nonneg`, `courantFischer_nonneg`, `courantFischer_le_of_subspace`,
  `le_courantFischer_of_forall_ker_le`, `le_courantFischer_of_forall_ortho_le`,
  `subspaceRayleighSup_span_of_diag`, `courantFischer_le_of_diag`, `courantFischer_smul_both`,
  `courantFischer_add_smul`, `courantFischer_comp_of_injective`, `courantFischer_comp_linearEquiv`.
* Density invariance: `courantFischer_eq_of_dense_submodule`.
* Two-sided comparison and perturbation continuity: `courantFischer_le_of_form_bounds`,
  `tendsto_courantFischer_of_relative_form_bounds`,
  `tendsto_courantFischer_of_coercive_form_bounds`.
* Concrete witnesses & sharpness: `diagBilinForm`, `witness_courantFischer_smul_both`,
  `witness_courantFischer_add_smul`, `witness_subspaceRayleighSup_span_of_diag`,
  `witness_tendsto_courantFischer`, `sharpness_subspaceRayleighSet_not_bddAbove_not_posDef`,
  `sharpness_courantFischer_nonneg_not_posDef`, `sharpness_tendsto_courantFischer_nonuniform`.
-/

@[expose] public section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

/-! ### Rayleigh Quotient Algebra and Subspace Supremum Bounds -/

section RayleighAlgebra

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

lemma IsPosDefOn.smul {b : BilinForm ℝ X} {V : Submodule ℝ X} (hb : b.IsPosDefOn V)
    {c : ℝ} (hc : 0 < c) : (c • b).IsPosDefOn V := fun u hu hne ↦ by
  simpa using mul_pos hc (hb u hu hne)

lemma IsNonnegOn.smul {a : BilinForm ℝ X} {V : Submodule ℝ X} (ha : a.IsNonnegOn V)
    {c : ℝ} (hc : 0 ≤ c) : (c • a).IsNonnegOn V := fun u hu ↦ by
  simpa using mul_nonneg hc (ha u hu)

/-- Scaling the numerator bilinear form scales the Rayleigh quotient by the same factor. -/
lemma rayleighQuotient_smul_left (a b : BilinForm ℝ X) (c : ℝ) (u : X) :
    (c • a).rayleighQuotient b u = c * a.rayleighQuotient b u := by
  simp only [rayleighQuotient_def, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc]

/-- Scaling the denominator bilinear form divides the Rayleigh quotient by the same factor. -/
lemma rayleighQuotient_smul_right (a b : BilinForm ℝ X) (c : ℝ) (u : X) :
    a.rayleighQuotient (c • b) u = a.rayleighQuotient b u / c := by
  simp only [rayleighQuotient_def, LinearMap.smul_apply, smul_eq_mul, div_mul_eq_div_div_swap]

/-- Scaling both forms `(a, b)` by `(c₁, c₂)` multiplies the Rayleigh quotient by `c₁ / c₂`. -/
lemma rayleighQuotient_smul_both (a b : BilinForm ℝ X) (c₁ c₂ : ℝ) (u : X) :
    (c₁ • a).rayleighQuotient (c₂ • b) u = (c₁ / c₂) * a.rayleighQuotient b u := by
  simp only [rayleighQuotient_def, LinearMap.smul_apply, smul_eq_mul, mul_div_mul_comm]

/-- Adding a scalar multiple `s • b` to `a` shifts the Rayleigh quotient by `s` whenever
`b u u ≠ 0`. -/
lemma rayleighQuotient_add_smul (a b : BilinForm ℝ X) (s : ℝ) {u : X} (hb : b u u ≠ 0) :
    (a + s • b).rayleighQuotient b u = a.rayleighQuotient b u + s := by
  simp only [rayleighQuotient_def, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    add_div, mul_div_cancel_right₀ s hb]

variable {a b a₁ a₂ b₁ b₂ : BilinForm ℝ X} {W : Submodule ℝ X}

private lemma nonempty_subspaceRayleighSet_of_finrank_pos (a b : BilinForm ℝ X)
    (hpos : 0 < Module.finrank ℝ W) : (a.subspaceRayleighSet b W).Nonempty := by
  obtain ⟨u, huW, hune⟩ := exists_ne_zero_of_finrank_pos hpos
  exact ⟨a.rayleighQuotient b u, u, ⟨huW, hune⟩, rfl⟩

/-- Upper bound for the subspace Rayleigh supremum from pointwise Rayleigh bounds on nonzero
vectors of a positive-finrank submodule `W`. -/
lemma subspaceRayleighSup_le_of_forall_le (hpos : 0 < Module.finrank ℝ W) {μ : ℝ}
    (h : ∀ u ∈ W, u ≠ 0 → a.rayleighQuotient b u ≤ μ) :
    a.subspaceRayleighSup b W ≤ μ :=
  csSup_le (nonempty_subspaceRayleighSet_of_finrank_pos a b hpos)
    (by rintro _ ⟨u, ⟨huW, hune⟩, rfl⟩; exact h u huW hune)

/-- Lower bound for the subspace Rayleigh supremum from a single nonzero vector in a
finite-dimensional submodule `W` on which `b` is strictly positive definite. -/
lemma le_subspaceRayleighSup_of_mem [Module.Finite ℝ W] (hb : b.IsPosDefOn W)
    {u : X} (hu : u ∈ W) (hune : u ≠ 0) :
    a.rayleighQuotient b u ≤ a.subspaceRayleighSup b W :=
  le_csSup (bddAbove_subspaceRayleighSet_of_finite hb) ⟨u, ⟨hu, hune⟩, rfl⟩

/-- Simultaneous positive scaling of both bilinear forms scales the subspace Rayleigh supremum
by `c₁ / c₂`. -/
lemma subspaceRayleighSup_smul_both [Module.Finite ℝ W] (hb : b.IsPosDefOn W)
    (hpos : 0 < Module.finrank ℝ W) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (c₁ • a).subspaceRayleighSup (c₂ • b) W = (c₁ / c₂) * a.subspaceRayleighSup b W := by
  have hc : 0 < c₁ / c₂ := div_pos hc₁ hc₂
  refine le_antisymm ?_ ?_
  · refine subspaceRayleighSup_le_of_forall_le hpos fun u hu hune ↦ ?_
    rw [rayleighQuotient_smul_both]
    exact mul_le_mul_of_nonneg_left (le_subspaceRayleighSup_of_mem hb hu hune) hc.le
  · rw [← le_div_iff₀' hc]
    refine subspaceRayleighSup_le_of_forall_le hpos fun u hu hune ↦ ?_
    rw [le_div_iff₀' hc, ← rayleighQuotient_smul_both]
    exact le_subspaceRayleighSup_of_mem (hb.smul hc₂) hu hune

/-- Shifting `a` by `s • b` shifts the subspace Rayleigh supremum by `s` for any `s : ℝ`. -/
lemma subspaceRayleighSup_add_smul [Module.Finite ℝ W] (hb : b.IsPosDefOn W)
    (hpos : 0 < Module.finrank ℝ W) (s : ℝ) :
    (a + s • b).subspaceRayleighSup b W = a.subspaceRayleighSup b W + s := by
  refine le_antisymm ?_ ?_
  · refine subspaceRayleighSup_le_of_forall_le hpos fun u hu hune ↦ ?_
    rw [rayleighQuotient_add_smul a b s (ne_of_gt (hb u hu hune))]
    linarith [le_subspaceRayleighSup_of_mem (a := a) hb hu hune]
  · have hle : a.subspaceRayleighSup b W ≤ (a + s • b).subspaceRayleighSup b W - s := by
      refine subspaceRayleighSup_le_of_forall_le hpos fun u hu hune ↦ ?_
      have hu_le := le_subspaceRayleighSup_of_mem (a := a + s • b) hb hu hune
      rw [rayleighQuotient_add_smul a b s (ne_of_gt (hb u hu hune))] at hu_le
      linarith
    linarith

/-- Two-sided quadratic-form comparison for subspace Rayleigh suprema: if `0 ≤ a₁ u u ≤ c₁ * a₂ u u`
and `c₂ * b₂ u u ≤ b₁ u u` on `W` with `b₂` strictly positive definite on `W`, `0 ≤ c₁`, and
`0 < c₂`, then `a₁.subspaceRayleighSup b₁ W ≤ (c₁ / c₂) * a₂.subspaceRayleighSup b₂ W`. -/
theorem subspaceRayleighSup_le_of_form_bounds [Module.Finite ℝ W]
    (hb₂ : b₂.IsPosDefOn W) (hpos : 0 < Module.finrank ℝ W)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂)
    (ha₁ : ∀ u ∈ W, 0 ≤ a₁ u u) (ha_le : ∀ u ∈ W, a₁ u u ≤ c₁ * a₂ u u)
    (hb_le : ∀ u ∈ W, c₂ * b₂ u u ≤ b₁ u u) :
    a₁.subspaceRayleighSup b₁ W ≤ (c₁ / c₂) * a₂.subspaceRayleighSup b₂ W := by
  refine subspaceRayleighSup_le_of_forall_le hpos fun u hu hune ↦ ?_
  have hb₂_pos : 0 < b₂ u u := hb₂ u hu hune
  calc a₁.rayleighQuotient b₁ u = a₁ u u / b₁ u u := rfl
    _ ≤ a₁ u u / (c₂ * b₂ u u) :=
        div_le_div_of_nonneg_left (ha₁ u hu) (mul_pos hc₂ hb₂_pos) (hb_le u hu)
    _ ≤ (c₁ * a₂ u u) / (c₂ * b₂ u u) :=
        div_le_div_of_nonneg_right (ha_le u hu) (mul_pos hc₂ hb₂_pos).le
    _ = (c₁ / c₂) * a₂.rayleighQuotient b₂ u := by rw [rayleighQuotient_def, mul_div_mul_comm]
    _ ≤ (c₁ / c₂) * a₂.subspaceRayleighSup b₂ W :=
        mul_le_mul_of_nonneg_left (le_subspaceRayleighSup_of_mem hb₂ hu hune)
          (div_nonneg hc₁ hc₂.le)

end RayleighAlgebra

/-! ### Variational Bounds, Diagonal Subspaces, Scaling, Shift, and Equivalence Invariance -/

section VariationalBoundsAndInvariance

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
variable {a b : BilinForm ℝ X} {V W : Submodule ℝ X}

private lemma courantFischerSet_nonempty_of_nonempty {a₁ b₁ a₂ b₂ : BilinForm ℝ X} {k : ℕ}
    (hne : (a₁.courantFischerSet b₁ V k).Nonempty) :
    (a₂.courantFischerSet b₂ V k).Nonempty := by
  obtain ⟨_, W, ⟨hWV, hFin, hDim⟩, rfl⟩ := hne
  exact ⟨a₂.subspaceRayleighSup b₂ W, W, ⟨hWV, hFin, hDim⟩, rfl⟩

private lemma nonneg_of_mem_courantFischerSet (ha : a.IsNonnegOn V) (hb : b.IsPosDefOn V) {k : ℕ}
    {r : ℝ} (hr : r ∈ a.courantFischerSet b V k) : 0 ≤ r := by
  obtain ⟨W, ⟨hWV, hFin, hDim⟩, rfl⟩ := hr
  obtain ⟨u, huW, hune⟩ := exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  exact le_trans (div_nonneg (ha u (hWV huW)) (hb u (hWV huW) hune).le)
    (le_subspaceRayleighSup_of_mem (hb.mono hWV) huW hune)

/-- When `a` is nonnegative and `b` is strictly positive definite on `V`, the `k`-th
Courant–Fischer set is bounded below by `0`. -/
lemma bddBelow_courantFischerSet_of_nonneg (ha : a.IsNonnegOn V) (hb : b.IsPosDefOn V) (k : ℕ) :
    BddBelow (a.courantFischerSet b V k) :=
  ⟨0, fun _ hr ↦ nonneg_of_mem_courantFischerSet ha hb hr⟩

/-- Nonnegativity of Courant–Fischer eigenvalues for a nonnegative numerator form `a` and strictly
positive definite denominator form `b` on `V`. -/
lemma courantFischer_nonneg (ha : a.IsNonnegOn V) (hb : b.IsPosDefOn V) (k : ℕ) :
    0 ≤ a.courantFischer b V k :=
  Real.sInf_nonneg fun _ hr ↦ nonneg_of_mem_courantFischerSet ha hb hr

/-- Test-subspace upper bound for the `k`-th Courant–Fischer eigenvalue. -/
lemma courantFischer_le_of_subspace {k : ℕ} {μ : ℝ} (hWV : W ≤ V) [Module.Finite ℝ W]
    (hDim : Module.finrank ℝ W = k + 1) (hb : b.IsPosDefOn V)
    (hbdd : BddBelow (a.courantFischerSet b V k)) (hW : ∀ u ∈ W, a u u ≤ μ * b u u) :
    a.courantFischer b V k ≤ μ :=
  le_trans (csInf_le hbdd ⟨W, ⟨hWV, ‹_›, hDim⟩, rfl⟩) <|
    subspaceRayleighSup_le_of_forall_le (by omega) fun u hu hune ↦
      (rayleighQuotient_le_iff (hb u (hWV hu) hune)).mpr (hW u hu)

private lemma exists_nonzero_ker_of_lt_finrank {W : Submodule ℝ X} {m : ℕ}
    (hm : m < Module.finrank ℝ W) (φ : Fin m → X →ₗ[ℝ] ℝ) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ i : Fin m, φ i v = 0 := by
  let Φ : W →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i ↦ (φ i).domRestrict W
  have hNotInj : ¬ Function.Injective Φ := fun hInj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hInj
    rw [Module.finrank_pi, Fintype.card_fin] at hle; omega
  rw [← _root_.LinearMap.ker_eq_bot] at hNotInj
  obtain ⟨w, hwKer, hwne⟩ := (Submodule.ne_bot_iff _).mp hNotInj
  have hΦ : Φ w = 0 := _root_.LinearMap.mem_ker.mp hwKer
  exact ⟨w.1, w.2, fun h ↦ hwne (Subtype.ext h), fun i ↦ _root_.congr_fun hΦ i⟩

/-- Codimension-`k` linear-constraint lower bound for the `k`-th Courant–Fischer eigenvalue: if `μ`
bounds the Rayleigh quotient from below on the common kernel of `k` linear functionals in `V`, then
`μ ≤ a.courantFischer b V k`. -/
theorem le_courantFischer_of_forall_ker_le {k : ℕ} {μ : ℝ} (hb : b.IsPosDefOn V)
    (hne : (a.courantFischerSet b V k).Nonempty) (φ : Fin k → X →ₗ[ℝ] ℝ)
    (hker : ∀ v ∈ V, (∀ i : Fin k, φ i v = 0) → μ * b v v ≤ a v v) :
    μ ≤ a.courantFischer b V k := by
  refine le_csInf hne ?_
  rintro _ ⟨W, ⟨hWV, hFin, hDim⟩, rfl⟩
  obtain ⟨v, hvW, hvne, hvker⟩ :=
    exists_nonzero_ker_of_lt_finrank (by omega : k < Module.finrank ℝ W) φ
  exact le_trans ((le_rayleighQuotient_iff (hb v (hWV hvW) hvne)).mpr (hker v (hWV hvW) hvker))
    (le_subspaceRayleighSup_of_mem (hb.mono hWV) hvW hvne)

/-- Orthogonal-complement lower bound for the `k`-th Courant–Fischer eigenvalue with respect to `k`
vectors `e : Fin k → X`. -/
theorem le_courantFischer_of_forall_ortho_le {k : ℕ} {μ : ℝ} (hb : b.IsPosDefOn V)
    (hne : (a.courantFischerSet b V k).Nonempty) (e : Fin k → X)
    (hortho : ∀ v ∈ V, (∀ i : Fin k, b (e i) v = 0) → μ * b v v ≤ a v v) :
    μ ≤ a.courantFischer b V k :=
  le_courantFischer_of_forall_ker_le hb hne (fun i ↦ b (e i)) hortho

private lemma apply_sum_smul_of_diag {n : ℕ} (q : BilinForm ℝ X) {e : Fin n → X}
    (hdiag : ∀ i j, i ≠ j → q (e i) (e j) = 0) (c : Fin n → ℝ) :
    q (∑ i, c i • e i) (∑ i, c i • e i) = ∑ i, (c i) ^ 2 * q (e i) (e i) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hji; rw [hdiag j i hji, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma linearIndependent_of_diag {n : ℕ} (b : BilinForm ℝ X) {e : Fin n → X}
    (hdiag : ∀ i j, i ≠ j → b (e i) (e j) = 0) (hbpos : ∀ i, 0 < b (e i) (e i)) :
    LinearIndependent ℝ e := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hsum : ∑ j, (c j) ^ 2 * b (e j) (e j) = 0 := by
    rw [← apply_sum_smul_of_diag b hdiag c, hc, map_zero]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (sq_nonneg (c j)) (hbpos j).le).mp hsum i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_right (ne_of_gt (hbpos i)))

private lemma isPosDefOn_span_of_diag {n : ℕ} (b : BilinForm ℝ X) {e : Fin n → X}
    (hdiag : ∀ i j, i ≠ j → b (e i) (e j) = 0) (hbpos : ∀ i, 0 < b (e i) (e i)) :
    b.IsPosDefOn (Submodule.span ℝ (Set.range e)) := by
  intro u hu hune
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  have hcne : ∃ i, c i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hune (Finset.sum_eq_zero fun i _ ↦ by rw [hall i, zero_smul])
  obtain ⟨j, hj⟩ := hcne
  rw [apply_sum_smul_of_diag b hdiag c]
  exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero hj) (hbpos j))
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (sq_nonneg (c i)) (hbpos i).le) (Finset.mem_univ j))

/-- Exact Rayleigh supremum on the span of a jointly `(a, b)`-diagonal basis `e : Fin (k + 1) → X`:
it equals the maximum of the individual Rayleigh quotients `a.rayleighQuotient b (e i)`. -/
theorem subspaceRayleighSup_span_of_diag {k : ℕ} (e : Fin (k + 1) → X)
    (hdiag_b : ∀ i j, i ≠ j → b (e i) (e j) = 0)
    (hdiag_a : ∀ i j, i ≠ j → a (e i) (e j) = 0)
    (hbpos : ∀ i, 0 < b (e i) (e i)) :
    a.subspaceRayleighSup b (Submodule.span ℝ (Set.range e)) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a.rayleighQuotient b (e i)) := by
  set W := Submodule.span ℝ (Set.range e)
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a.rayleighQuotient b (e i))
  have hli : LinearIndependent ℝ e := linearIndependent_of_diag b hdiag_b hbpos
  have hFin : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range e)
  have hDim : Module.finrank ℝ W = k + 1 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hbW : b.IsPosDefOn W := isPosDefOn_span_of_diag b hdiag_b hbpos
  refine le_antisymm ?_ ?_
  · refine subspaceRayleighSup_le_of_forall_le (by omega) fun u hu hune ↦ ?_
    rw [rayleighQuotient_le_iff (hbW u hu hune)]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
    rw [apply_sum_smul_of_diag a hdiag_a c, apply_sum_smul_of_diag b hdiag_b c, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : a (e i) (e i) ≤ M * b (e i) (e i) :=
      (rayleighQuotient_le_iff (hbpos i)).mp
        (Finset.le_sup' (fun j ↦ a.rayleighQuotient b (e j)) (Finset.mem_univ i))
    linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg (c i))]
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      le_subspaceRayleighSup_of_mem hbW (Submodule.subset_span ⟨i, rfl⟩) fun h ↦ by
        have h0 := hbpos i; rw [h, map_zero] at h0; exact lt_irrefl 0 h0

/-- Diagonal-subspace upper bound for the `k`-th Courant–Fischer eigenvalue from `k + 1` nonzero
vectors in `V` that mutually diagonalize both `a` and `b`. -/
theorem courantFischer_le_of_diag {k : ℕ} (e : Fin (k + 1) → X)
    (heV : ∀ i, e i ∈ V) (hene : ∀ i, e i ≠ 0) (hb : b.IsPosDefOn V)
    (hdiag_b : ∀ i j, i ≠ j → b (e i) (e j) = 0)
    (hdiag_a : ∀ i j, i ≠ j → a (e i) (e j) = 0)
    (hbdd : BddBelow (a.courantFischerSet b V k)) :
    a.courantFischer b V k ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a.rayleighQuotient b (e i)) := by
  have hbpos : ∀ i, 0 < b (e i) (e i) := fun i ↦ hb (e i) (heV i) (hene i)
  rw [← subspaceRayleighSup_span_of_diag e hdiag_b hdiag_a hbpos]
  exact csInf_le hbdd ⟨Submodule.span ℝ (Set.range e),
    ⟨Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact heV i),
      Module.Finite.span_of_finite ℝ (Set.finite_range e),
      by rw [finrank_span_eq_card (linearIndependent_of_diag b hdiag_b hbpos), Fintype.card_fin]⟩,
    rfl⟩

/-- Simultaneous positive scaling of both forms `(a, b)` scales the `k`-th Courant–Fischer
eigenvalue by `c₁ / c₂`. -/
theorem courantFischer_smul_both {k : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (ha : a.IsNonnegOn V) (hb : b.IsPosDefOn V)
    (hne : (a.courantFischerSet b V k).Nonempty) :
    (c₁ • a).courantFischer (c₂ • b) V k = (c₁ / c₂) * a.courantFischer b V k := by
  have hc : 0 < c₁ / c₂ := div_pos hc₁ hc₂
  have hbdd := bddBelow_courantFischerSet_of_nonneg ha hb k
  have hbdd' := bddBelow_courantFischerSet_of_nonneg (ha.smul hc₁.le) (hb.smul hc₂) k
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hc]
    refine le_csInf hne ?_; rintro _ ⟨W, ⟨hWV, hFin, hDim⟩, rfl⟩
    rw [div_le_iff₀' hc, ← subspaceRayleighSup_smul_both (hb.mono hWV) (by omega) hc₁ hc₂]
    exact csInf_le hbdd' ⟨W, ⟨hWV, hFin, hDim⟩, rfl⟩
  · refine le_csInf (courantFischerSet_nonempty_of_nonempty hne) ?_
    rintro _ ⟨W, ⟨hWV, hFin, hDim⟩, rfl⟩
    rw [subspaceRayleighSup_smul_both (hb.mono hWV) (by omega) hc₁ hc₂]
    exact mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨W, ⟨hWV, hFin, hDim⟩, rfl⟩) hc.le

/-- Adding any real scalar multiple `s • b` to `a` shifts the `k`-th Courant–Fischer eigenvalue
by `s`. -/
theorem courantFischer_add_smul {k : ℕ} (s : ℝ) (hb : b.IsPosDefOn V)
    (hne : (a.courantFischerSet b V k).Nonempty)
    (hbdd : BddBelow (a.courantFischerSet b V k)) :
    (a + s • b).courantFischer b V k = a.courantFischer b V k + s := by
  have hbdd' : BddBelow ((a + s • b).courantFischerSet b V k) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨m + s, ?_⟩; rintro _ ⟨W, ⟨hWV, hFin, hDim⟩, rfl⟩
    rw [subspaceRayleighSup_add_smul (hb.mono hWV) (by omega) s]
    exact add_le_add (hm ⟨W, ⟨hWV, hFin, hDim⟩, rfl⟩) le_rfl
  refine le_antisymm ?_ ?_
  · have hle : (a + s • b).courantFischer b V k - s ≤ a.courantFischer b V k := by
      refine le_csInf hne ?_; rintro _ ⟨W, ⟨hWV, hFin, hDim⟩, rfl⟩
      have h1 : (a + s • b).courantFischer b V k ≤ (a + s • b).subspaceRayleighSup b W :=
        csInf_le hbdd' ⟨W, ⟨hWV, hFin, hDim⟩, rfl⟩
      rw [subspaceRayleighSup_add_smul (hb.mono hWV) (by omega) s] at h1; linarith
    linarith
  · refine le_csInf (courantFischerSet_nonempty_of_nonempty hne) ?_
    rintro _ ⟨W, ⟨hWV, hFin, hDim⟩, rfl⟩
    rw [subspaceRayleighSup_add_smul (hb.mono hWV) (by omega) s]
    exact add_le_add (csInf_le hbdd ⟨W, ⟨hWV, hFin, hDim⟩, rfl⟩) le_rfl

end VariationalBoundsAndInvariance

section PullbackInvariance

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

private lemma subspaceRayleighSet_comp_of_injective (a b : BilinForm ℝ Y) {f : X →ₗ[ℝ] Y}
    (hf : Function.Injective f) (W : Submodule ℝ X) :
    (a.comp f f).subspaceRayleighSet (b.comp f f) W = a.subspaceRayleighSet b (W.map f) := by
  ext r
  simp only [mem_subspaceRayleighSet_iff, Submodule.mem_map, rayleighQuotient_def, comp_apply]
  exact ⟨fun ⟨u, huW, hune, hr⟩ ↦
      ⟨f u, ⟨u, huW, rfl⟩, fun h ↦ hune (hf (by simpa using h)), hr⟩,
    fun ⟨_, ⟨u, huW, rfl⟩, hfne, hr⟩ ↦ ⟨u, huW, fun h ↦ hfne (by simp [h]), hr⟩⟩

/-- Pulling back `(a, b)` along an injective linear map `f : X →ₗ[ℝ] Y` preserves the `k`-th
Courant–Fischer eigenvalue on `V` versus its image `V.map f`. -/
theorem courantFischer_comp_of_injective (a b : BilinForm ℝ Y) {f : X →ₗ[ℝ] Y}
    (hf : Function.Injective f) (V : Submodule ℝ X) (k : ℕ) :
    (a.comp f f).courantFischer (b.comp f f) V k = a.courantFischer b (V.map f) k := by
  have hset : (a.comp f f).courantFischerSet (b.comp f f) V k =
      a.courantFischerSet b (V.map f) k := by
    ext r; simp only [mem_courantFischerSet_iff]; constructor
    · rintro ⟨W, hWV, hFin, hDim, rfl⟩
      let eW : W ≃ₗ[ℝ] W.map f := Submodule.equivMapOfInjective f hf W
      refine ⟨W.map f, Submodule.map_mono hWV, Module.Finite.equiv eW,
        by rw [← eW.finrank_eq, hDim],
        by simp only [subspaceRayleighSup_def, subspaceRayleighSet_comp_of_injective a b hf W]⟩
    · rintro ⟨W', hW'V, hFin', hDim', rfl⟩
      let W : Submodule ℝ X := W'.comap f
      have hWV : W ≤ V := fun u hu ↦ by obtain ⟨x, hxV, hfx⟩ := hW'V hu; exact hf hfx ▸ hxV
      have hmap : W.map f = W' := Submodule.map_comap_eq_self fun y hy ↦ by
        obtain ⟨x, _, rfl⟩ := hW'V hy; exact ⟨x, rfl⟩
      let eW : W ≃ₗ[ℝ] W' :=
        (Submodule.equivMapOfInjective f hf W).trans (LinearEquiv.ofEq _ _ hmap)
      refine ⟨W, hWV, Module.Finite.equiv eW.symm, by rw [eW.finrank_eq, hDim'],
        by simp only [subspaceRayleighSup_def, subspaceRayleighSet_comp_of_injective a b hf W,
          hmap]⟩
  rw [courantFischer_def, courantFischer_def, hset]

/-- Linear-equivalence invariance of Courant–Fischer eigenvalues under congruence pullback. -/
theorem courantFischer_comp_linearEquiv (a b : BilinForm ℝ Y) (e : X ≃ₗ[ℝ] Y)
    (V : Submodule ℝ X) (k : ℕ) :
    (a.comp e.toLinearMap e.toLinearMap).courantFischer
      (b.comp e.toLinearMap e.toLinearMap) V k =
      a.courantFischer b (V.map e.toLinearMap) k :=
  courantFischer_comp_of_injective a b e.injective V k

end PullbackInvariance

/-! ### Density Invariance for Continuous Bilinear Forms -/

section DensityInvariance

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

private lemma continuous_bilin_eval_fin {n : ℕ} (q : BilinForm ℝ X) (w : Fin n → X) :
    Continuous (fun c : Fin n → ℝ ↦ q (∑ i, c i • w i) (∑ i, c i • w i)) := by
  have hexp : ∀ c : Fin n → ℝ,
      q (∑ i, c i • w i) (∑ i, c i • w i) =
        ∑ i : Fin n, ∑ j : Fin n, c i * (c j * q (w i) (w j)) := fun c ↦ by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]; fun_prop

private lemma abs_sub_continuous_bilin_diag (q : X →L[ℝ] X →L[ℝ] ℝ) (u v : X) :
    |q u u - q v v| ≤ ‖q‖ * ‖u - v‖ * (‖u‖ + ‖v‖) := by
  have hsplit : q u u - q v v = q (u - v) u + q v (u - v) := by
    simp only [map_sub, _root_.sub_apply]; ring
  calc |q u u - q v v| = ‖q (u - v) u + q v (u - v)‖ := by rw [hsplit, Real.norm_eq_abs]
    _ ≤ ‖q (u - v) u‖ + ‖q v (u - v)‖ := norm_add_le _ _
    _ ≤ ‖q‖ * ‖u - v‖ * ‖u‖ + ‖q‖ * ‖v‖ * ‖u - v‖ :=
        add_le_add (q.le_opNorm₂ (u - v) u) (q.le_opNorm₂ v (u - v))
    _ = ‖q‖ * ‖u - v‖ * (‖u‖ + ‖v‖) := by ring

private lemma sphere_bilin_diff_le {n : ℕ} (q : X →L[ℝ] X →L[ℝ] ℝ) {w v : Fin n → X}
    {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hdist : ∀ i, ‖v i - w i‖ ≤ η)
    {c : Fin n → ℝ} (hcS : c ∈ Metric.sphere (0 : Fin n → ℝ) 1) :
    |q (∑ i, c i • v i) (∑ i, c i • v i) - q (∑ i, c i • w i) (∑ i, c i • w i)| ≤
      ‖q‖ * (n : ℝ) * (2 * ((∑ i, ‖w i‖) + 1) + (n : ℝ)) * η := by
  set R_w : ℝ := (∑ i, ‖w i‖) + 1
  have hc_norm : ∀ i, ‖c i‖ ≤ 1 := fun i ↦
    (norm_le_pi_norm c i).trans_eq (by simpa [Metric.mem_sphere, dist_zero_right] using hcS)
  have hu_w : ‖∑ i, c i • w i‖ ≤ R_w :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun i ↦ ‖w i‖) fun i _ ↦ by
      rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hc_norm i)).trans (by linarith)
  have hdiff : ‖(∑ i, c i • v i) - (∑ i, c i • w i)‖ ≤ (n : ℝ) * η := by
    have hsub : (∑ i, c i • v i) - (∑ i, c i • w i) = ∑ i, c i • (v i - w i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    rw [hsub]
    exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ η) fun i _ ↦ by
      rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hc_norm i)).trans (hdist i)
      ).trans_eq (by simp)
  have htri : ‖∑ i, c i • v i‖ ≤ ‖∑ i, c i • w i‖ + ‖(∑ i, c i • v i) - (∑ i, c i • w i)‖ := by
    simpa [add_sub_cancel] using norm_add_le (∑ i, c i • w i) ((∑ i, c i • v i) - (∑ i, c i • w i))
  have hsum : ‖∑ i, c i • v i‖ + ‖∑ i, c i • w i‖ ≤ 2 * R_w + (n : ℝ) := by
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg n) hη1]
  calc |q (∑ i, c i • v i) (∑ i, c i • v i) - q (∑ i, c i • w i) (∑ i, c i • w i)|
      ≤ ‖q‖ * ‖(∑ i, c i • v i) - (∑ i, c i • w i)‖ * (‖∑ i, c i • v i‖ + ‖∑ i, c i • w i‖) :=
        abs_sub_continuous_bilin_diag q _ _
    _ ≤ ‖q‖ * ((n : ℝ) * η) * (2 * R_w + (n : ℝ)) := by gcongr
    _ = ‖q‖ * (n : ℝ) * (2 * R_w + (n : ℝ)) * η := by ring

private lemma rayleigh_sub_le_of_bounds {av aw bv bw m M_a Da Db ε : ℝ}
    (hm : 0 < m) (hMa : 0 ≤ M_a) (hDa : 0 ≤ Da) (hDb : 0 ≤ Db)
    (haw0 : 0 ≤ aw) (hawM : aw ≤ M_a) (hbw : m ≤ bw) (hbv : m / 2 ≤ bv)
    (ha_diff : av - aw ≤ Da) (hb_diff : bw - bv ≤ Db)
    (hbound : 2 * (Da * m + M_a * Db) ≤ ε * m ^ 2) : av / bv - aw / bw ≤ ε := by
  have hbw_pos : 0 < bw := lt_of_lt_of_le hm hbw
  have hbv_pos : 0 < bv := lt_of_lt_of_le (half_pos hm) hbv
  rw [show av / bv - aw / bw = (av - aw) / bv + aw * (bw - bv) / (bv * bw) by
    field_simp [hbv_pos.ne', hbw_pos.ne']; ring]
  have h1 : (av - aw) / bv ≤ Da / (m / 2) := (div_le_div_of_nonneg_right ha_diff hbv_pos.le).trans
    (div_le_div_of_nonneg_left hDa (half_pos hm) hbv)
  have h2 : aw * (bw - bv) / (bv * bw) ≤ M_a * Db / ((m / 2) * m) :=
    (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hb_diff haw0).trans
      (mul_le_mul_of_nonneg_right hawM hDb)) (mul_pos hbv_pos hbw_pos).le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hMa hDb) (mul_pos (half_pos hm) hm)
        (mul_le_mul hbv hbw hm.le hbv_pos.le))
  have hcomb : Da / (m / 2) + M_a * Db / ((m / 2) * m) = 2 * (Da * m + M_a * Db) / m ^ 2 := by
    field_simp [hm.ne']
  linarith [(div_le_iff₀ (sq_pos_of_pos hm)).mpr hbound]

private lemma exists_dense_subspace_rayleigh_approx {a b : X →L[ℝ] X →L[ℝ] ℝ}
    {V₀ V W : Submodule ℝ X} {k : ℕ}
    (hdense : ∀ x ∈ V, ∀ ε > 0, ∃ y ∈ V₀, ‖x - y‖ < ε)
    (hb : b.toBilinForm.IsPosDefOn V) (ha : a.toBilinForm.IsNonnegOn V)
    (hWV : W ≤ V) [Module.Finite ℝ W] (hDim : Module.finrank ℝ W = k + 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W₀ : Submodule ℝ X, W₀ ≤ V₀ ∧ Module.Finite ℝ W₀ ∧ Module.finrank ℝ W₀ = k + 1 ∧
      a.toBilinForm.subspaceRayleighSup b.toBilinForm W₀ ≤
        a.toBilinForm.subspaceRayleighSup b.toBilinForm W + ε := by
  set n := k + 1
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (by rw [Module.finrank_pi, Fintype.card_fin, hDim] :
      Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ W)
  let w : Fin n → X := fun i ↦ (e (Pi.single i 1)).1
  have hlin : ∀ c : Fin n → ℝ, ∑ i, c i • w i = (e c).1 := fun c ↦ by
    conv_rhs => rw [show c = ∑ i : Fin n, c i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul, w]
  let S : Set (Fin n → ℝ) := Metric.sphere 0 1
  have hS_ne : S.Nonempty := ⟨Pi.single (0 : Fin n) (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]⟩
  obtain ⟨c_min, hc_min_S, hmin⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hS_ne
    (continuous_bilin_eval_fin b.toBilinForm w).continuousOn
  set m : ℝ := b (∑ i, c_min i • w i) (∑ i, c_min i • w i)
  have hm_pos : 0 < m := by
    have hcne : c_min ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, h0, dist_self] at hc_min_S; norm_num at hc_min_S
    have hune : (e c_min).1 ≠ 0 := fun h ↦
      hcne (e.injective (by rw [map_zero]; exact Subtype.ext h))
    change 0 < b (∑ i, c_min i • w i) (∑ i, c_min i • w i)
    rw [hlin c_min]; exact hb (e c_min).1 (hWV (e c_min).2) hune
  obtain ⟨c_max, _, hmax⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMaxOn hS_ne
    (continuous_bilin_eval_fin a.toBilinForm w).continuousOn
  set M_a : ℝ := a (∑ i, c_max i • w i) (∑ i, c_max i • w i)
  have hMa_nonneg : 0 ≤ M_a := by
    change 0 ≤ a (∑ i, c_max i • w i) (∑ i, c_max i • w i)
    rw [hlin c_max]; exact ha (e c_max).1 (hWV (e c_max).2)
  set K_a : ℝ := ‖a‖ * (n : ℝ) * (2 * ((∑ i, ‖w i‖) + 1) + (n : ℝ))
  set K_b : ℝ := ‖b‖ * (n : ℝ) * (2 * ((∑ i, ‖w i‖) + 1) + (n : ℝ))
  have hKa_nonneg : 0 ≤ K_a := by positivity
  have hKb_nonneg : 0 ≤ K_b := by positivity
  set D : ℝ := 1 + 2 * K_b / m + 2 * (K_a * m + M_a * K_b) / (ε * m ^ 2)
  have hD_pos : 0 < D := by positivity
  set η : ℝ := 1 / D
  have hη_pos : 0 < η := one_div_pos.mpr hD_pos
  have hη_le_one : η ≤ 1 := (div_le_one hD_pos).mpr <| by
    linarith [show 0 ≤ 2 * K_b / m by positivity,
      show 0 ≤ 2 * (K_a * m + M_a * K_b) / (ε * m ^ 2) by positivity]
  have hKbη : K_b * η ≤ m / 2 := by
    have hmul : 2 * K_b ≤ D * m := (div_le_iff₀ hm_pos).mp <| by
      linarith [show 0 ≤ 2 * (K_a * m + M_a * K_b) / (ε * m ^ 2) by positivity]
    rw [show K_b * η = K_b / D by dsimp only [η]; ring,
      div_le_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hεη : 2 * (K_a * η * m + M_a * (K_b * η)) ≤ ε * m ^ 2 := by
    have hmul : 2 * (K_a * m + M_a * K_b) ≤ D * (ε * m ^ 2) :=
      (div_le_iff₀ (by positivity : 0 < ε * m ^ 2)).mp <| by
        linarith [show 0 ≤ 2 * K_b / m by positivity]
    rw [show 2 * (K_a * η * m + M_a * (K_b * η)) = 2 * (K_a * m + M_a * K_b) / D by
      dsimp only [η]; ring, div_le_iff₀ hD_pos]; linarith
  have hv_ex : ∀ i : Fin n, ∃ y ∈ V₀, ‖y - w i‖ < η := fun i ↦ by
    obtain ⟨y, hy, hdist⟩ := hdense (w i) (hWV (e (Pi.single i 1)).2) η hη_pos
    exact ⟨y, hy, by rwa [norm_sub_rev]⟩
  choose v hvV₀ hv_dist using hv_ex
  have hb_lower : ∀ c ∈ S, m / 2 ≤ b (∑ i, c i • v i) (∑ i, c i • v i) := fun c hcS ↦ by
    have hbm : m ≤ b (∑ i, c i • w i) (∑ i, c i • w i) := hmin hcS
    linarith [(abs_le.mp (sphere_bilin_diff_le b hη_pos.le hη_le_one
      (fun i ↦ (hv_dist i).le) hcS)).1]
  have hnorm_sphere : ∀ {c : Fin n → ℝ}, c ≠ 0 → ‖c‖⁻¹ • c ∈ S := fun {c} hcne ↦ by
    have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hcne
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hscale : ∀ (r : ℝ) (c : Fin n → ℝ), ∑ i, (r • c) i • v i = r • ∑ i, c i • v i :=
    fun r c ↦ by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_smul]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hnot
    have hcne : c ≠ 0 := fun h0 ↦ hnot fun i ↦ by rw [h0]; rfl
    have hpos := hb_lower _ (hnorm_sphere hcne)
    rw [hscale, hc, smul_zero, map_zero] at hpos; linarith
  refine ⟨Submodule.span ℝ (Set.range v),
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hvV₀ i),
    Module.Finite.span_of_finite ℝ (Set.finite_range v),
    by rw [finrank_span_eq_card hli, Fintype.card_fin],
    subspaceRayleighSup_le_of_forall_le
      (by rw [finrank_span_eq_card hli, Fintype.card_fin]; omega) fun u huW₀ hune ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huW₀
  have hcne : c ≠ 0 := fun h0 ↦ hune (by simp [h0])
  let c' : Fin n → ℝ := ‖c‖⁻¹ • c
  have hc'_S : c' ∈ S := hnorm_sphere hcne
  rw [← a.toBilinForm.rayleighQuotient_smul b.toBilinForm
    (inv_ne_zero (norm_pos_iff.mpr hcne).ne'), ← hscale]
  set u_w := ∑ i, c' i • w i
  have hu_w_mem : u_w ∈ W := by rw [show u_w = (e c').1 from hlin c']; exact (e c').2
  have hu_w_ne : u_w ≠ 0 := fun h ↦ by
    have hc'0 : c' = 0 := e.injective (by rw [map_zero]; exact Subtype.ext (by rwa [← hlin c']))
    rw [Metric.mem_sphere, hc'0, dist_self] at hc'_S; norm_num at hc'_S
  have hda := sphere_bilin_diff_le a hη_pos.le hη_le_one (fun i ↦ (hv_dist i).le) hc'_S
  have hdb := sphere_bilin_diff_le b hη_pos.le hη_le_one (fun i ↦ (hv_dist i).le) hc'_S
  have hray_diff : a.toBilinForm.rayleighQuotient b.toBilinForm (∑ i, c' i • v i) -
      a.toBilinForm.rayleighQuotient b.toBilinForm u_w ≤ ε :=
    rayleigh_sub_le_of_bounds hm_pos hMa_nonneg (mul_nonneg hKa_nonneg hη_pos.le)
      (mul_nonneg hKb_nonneg hη_pos.le) (ha u_w (hWV hu_w_mem)) (hmax hc'_S) (hmin hc'_S)
      (hb_lower c' hc'_S) (abs_le.mp hda).2
      (by simp only [ContinuousLinearMap.toBilinForm_apply]; linarith [(abs_le.mp hdb).1]) hεη
  linarith [le_subspaceRayleighSup_of_mem (a := a.toBilinForm) (hb.mono hWV) hu_w_mem hu_w_ne]

/-- Density invariance of Courant–Fischer eigenvalues: if `a, b : X →L[ℝ] X →L[ℝ] ℝ` are continuous
bilinear forms on a seminormed real vector space `X`, `V₀ ≤ V` is dense in `V`, `b` is strictly
positive definite on `V`, `a` is nonnegative on `V`, and `V` admits a `(k + 1)`-dimensional
subspace, then the `k`-th Courant–Fischer eigenvalues on `V` and on `V₀` coincide. -/
theorem courantFischer_eq_of_dense_submodule (a b : X →L[ℝ] X →L[ℝ] ℝ)
    {V₀ V : Submodule ℝ X} {k : ℕ} (hV₀V : V₀ ≤ V)
    (hdense : ∀ x ∈ V, ∀ ε > 0, ∃ y ∈ V₀, ‖x - y‖ < ε)
    (hb : b.toBilinForm.IsPosDefOn V) (ha : a.toBilinForm.IsNonnegOn V)
    (hne : (a.toBilinForm.courantFischerSet b.toBilinForm V k).Nonempty) :
    a.toBilinForm.courantFischer b.toBilinForm V k =
      a.toBilinForm.courantFischer b.toBilinForm V₀ k := by
  have hne₀ : (a.toBilinForm.courantFischerSet b.toBilinForm V₀ k).Nonempty := by
    obtain ⟨_, W, ⟨hWV, hFin, hDim⟩, rfl⟩ := hne
    obtain ⟨W₀, hW₀V₀, hFin₀, hDim₀, _⟩ :=
      exists_dense_subspace_rayleigh_approx hdense hb ha hWV hDim one_pos
    exact ⟨a.toBilinForm.subspaceRayleighSup b.toBilinForm W₀, W₀, ⟨hW₀V₀, hFin₀, hDim₀⟩, rfl⟩
  have hbdd₀ := bddBelow_courantFischerSet_of_nonneg (ha.mono hV₀V) (hb.mono hV₀V) k
  refine le_antisymm (courantFischer_le_of_le hV₀V hne₀
    (bddBelow_courantFischerSet_of_nonneg ha hb k)) <| le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hsub : a.toBilinForm.courantFischer b.toBilinForm V₀ k - ε ≤
      a.toBilinForm.courantFischer b.toBilinForm V k := by
    refine le_csInf hne ?_; rintro _ ⟨W, ⟨hWV, hFin, hDim⟩, rfl⟩
    obtain ⟨W₀, hW₀V₀, hFin₀, hDim₀, happrox⟩ :=
      exists_dense_subspace_rayleigh_approx hdense hb ha hWV hDim hε
    rw [courantFischer_def]; linarith [csInf_le hbdd₀ ⟨W₀, ⟨hW₀V₀, hFin₀, hDim₀⟩, rfl⟩]
  linarith

end DensityInvariance

/-! ### Two-Sided Quadratic-Form Comparison and Perturbation Continuity -/

section PerturbationContinuity

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Two-sided quadratic-form comparison for Courant–Fischer eigenvalues: if `0 ≤ c₁`, `0 < c₂`,
`a₁` is nonnegative on `V`, `b₁` and `b₂` are strictly positive definite on `V`,
`a₁ u u ≤ c₁ * a₂ u u` and `c₂ * b₂ u u ≤ b₁ u u` for all `u ∈ V`, and `V` admits a
`(k + 1)`-dimensional subspace, then
`a₁.courantFischer b₁ V k ≤ (c₁ / c₂) * a₂.courantFischer b₂ V k`. -/
theorem courantFischer_le_of_form_bounds {a₁ a₂ b₁ b₂ : BilinForm ℝ X} {V : Submodule ℝ X}
    {k : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂)
    (ha₁ : a₁.IsNonnegOn V) (hb₁ : b₁.IsPosDefOn V) (hb₂ : b₂.IsPosDefOn V)
    (hne₂ : (a₂.courantFischerSet b₂ V k).Nonempty)
    (ha_le : ∀ u ∈ V, a₁ u u ≤ c₁ * a₂ u u) (hb_le : ∀ u ∈ V, c₂ * b₂ u u ≤ b₁ u u) :
    a₁.courantFischer b₁ V k ≤ (c₁ / c₂) * a₂.courantFischer b₂ V k := by
  have hstep : ∀ {W : Submodule ℝ X}, W ≤ V → Module.Finite ℝ W → Module.finrank ℝ W = k + 1 →
      a₁.courantFischer b₁ V k ≤ (c₁ / c₂) * a₂.subspaceRayleighSup b₂ W := fun hWV hFin hDim ↦
    le_trans (csInf_le (bddBelow_courantFischerSet_of_nonneg ha₁ hb₁ k) ⟨_, ⟨hWV, hFin, hDim⟩, rfl⟩)
      (subspaceRayleighSup_le_of_form_bounds (hb₂.mono hWV) (by omega) hc₁ hc₂
        (fun u hu ↦ ha₁ u (hWV hu)) (fun u hu ↦ ha_le u (hWV hu)) (fun u hu ↦ hb_le u (hWV hu)))
  rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
  · obtain ⟨_, W, ⟨hWV, hFin, hDim⟩, rfl⟩ := hne₂
    simpa only [zero_div, zero_mul] using hstep hWV hFin hDim
  · have hc : 0 < c₁ / c₂ := div_pos hc₁_pos hc₂
    rw [← div_le_iff₀' hc]; refine le_csInf hne₂ ?_; rintro _ ⟨W, ⟨hWV, hFin, hDim⟩, rfl⟩
    rw [div_le_iff₀' hc]; exact hstep hWV hFin hDim

/-- Perturbation continuity of Courant–Fischer eigenvalues under vanishing relative quadratic-form
bounds along any filter `l`. -/
theorem tendsto_courantFischer_of_relative_form_bounds {ι : Type*} {l : Filter ι}
    {a b : ι → BilinForm ℝ X} {a₀ b₀ : BilinForm ℝ X} {V : Submodule ℝ X} {k : ℕ}
    {δ : ι → ℝ} (hδ : Filter.Tendsto δ l (nhds 0))
    (ha₀ : a₀.IsNonnegOn V) (hb₀ : b₀.IsPosDefOn V)
    (hne : (a₀.courantFischerSet b₀ V k).Nonempty)
    (hbound : ∀ᶠ i in l, ∀ u ∈ V,
      |a i u u - a₀ u u| ≤ δ i * a₀ u u ∧ |b i u u - b₀ u u| ≤ δ i * b₀ u u) :
    Filter.Tendsto (fun i ↦ (a i).courantFischer (b i) V k) l
      (nhds (a₀.courantFischer b₀ V k)) := by
  set lam₀ := a₀.courantFischer b₀ V k
  have hsmall : ∀ᶠ i in l, δ i ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
    hδ.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hle_ev : ∀ᶠ i in l,
      ((1 - δ i) / (1 + δ i)) * lam₀ ≤ (a i).courantFischer (b i) V k ∧
        (a i).courantFischer (b i) V k ≤ ((1 + δ i) / (1 - δ i)) * lam₀ := by
    filter_upwards [hsmall, hbound] with i hδi hbi
    have h1m : 0 < 1 - δ i := by linarith [hδi.2]
    have h1p : 0 < 1 + δ i := by linarith [hδi.1]
    have hai_nonneg : (a i).IsNonnegOn V := fun u hu ↦ by
      linarith [(abs_le.mp (hbi u hu).1).1, mul_nonneg h1m.le (ha₀ u hu)]
    have hbi_pos : (b i).IsPosDefOn V := fun u hu hune ↦ by
      linarith [(abs_le.mp (hbi u hu).2).1, mul_pos h1m (hb₀ u hu hune)]
    have hupper : (a i).courantFischer (b i) V k ≤ ((1 + δ i) / (1 - δ i)) * lam₀ :=
      courantFischer_le_of_form_bounds h1p.le h1m hai_nonneg hbi_pos hb₀ hne
        (fun u hu ↦ by linarith [(abs_le.mp (hbi u hu).1).2])
        (fun u hu ↦ by linarith [(abs_le.mp (hbi u hu).2).1])
    have hlower_raw : lam₀ ≤ ((1 - δ i)⁻¹ / (1 + δ i)⁻¹) * (a i).courantFischer (b i) V k :=
      courantFischer_le_of_form_bounds (inv_pos.mpr h1m).le (inv_pos.mpr h1p)
        ha₀ hb₀ hbi_pos (courantFischerSet_nonempty_of_nonempty hne)
        (fun u hu ↦ by
          rw [inv_mul_eq_div, le_div_iff₀' h1m]; linarith [(abs_le.mp (hbi u hu).1).1])
        (fun u hu ↦ by
          rw [inv_mul_eq_div, div_le_iff₀' h1p]; linarith [(abs_le.mp (hbi u hu).2).2])
    have hlower : ((1 - δ i) / (1 + δ i)) * lam₀ ≤ (a i).courantFischer (b i) V k := by
      have hmul := mul_le_mul_of_nonneg_left hlower_raw (div_pos h1m h1p).le
      have hcancel : (1 - δ i) / (1 + δ i) * ((1 - δ i)⁻¹ / (1 + δ i)⁻¹) = 1 := by
        field_simp [h1m.ne', h1p.ne']
      rwa [← mul_assoc, hcancel, one_mul] at hmul
    exact ⟨hlower, hupper⟩
  have hlim_lo : Filter.Tendsto (fun i ↦ ((1 - δ i) / (1 + δ i)) * lam₀) l (nhds lam₀) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hδ).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hδ) (by norm_num)).mul_const lam₀
  have hlim_hi : Filter.Tendsto (fun i ↦ ((1 + δ i) / (1 - δ i)) * lam₀) l (nhds lam₀) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hδ).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ) (by norm_num)).mul_const lam₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi
    (hle_ev.mono fun _ h ↦ h.1) (hle_ev.mono fun _ h ↦ h.2)

/-- Companion perturbation continuity theorem under coercive auxiliary quadratic bounds:
if `|a i u u - a₀ u u| ≤ δ i * q_a u` with `q_a u ≤ C_a * a₀ u u` and
`|b i u u - b₀ u u| ≤ δ i * q_b u` with `q_b u ≤ C_b * b₀ u u` for eventually nonnegative
`δ i → 0`, then `(a i).courantFischer (b i) V k → a₀.courantFischer b₀ V k`. -/
theorem tendsto_courantFischer_of_coercive_form_bounds {ι : Type*} {l : Filter ι}
    {a b : ι → BilinForm ℝ X} {a₀ b₀ : BilinForm ℝ X} {V : Submodule ℝ X} {k : ℕ}
    {δ : ι → ℝ} {q_a q_b : X → ℝ} {C_a C_b : ℝ}
    (hδ : Filter.Tendsto δ l (nhds 0)) (hδ_nonneg : ∀ᶠ i in l, 0 ≤ δ i)
    (ha₀ : a₀.IsNonnegOn V) (hb₀ : b₀.IsPosDefOn V)
    (hne : (a₀.courantFischerSet b₀ V k).Nonempty)
    (hqa : ∀ u ∈ V, q_a u ≤ C_a * a₀ u u) (hqb : ∀ u ∈ V, q_b u ≤ C_b * b₀ u u)
    (hbound : ∀ᶠ i in l, ∀ u ∈ V,
      |a i u u - a₀ u u| ≤ δ i * q_a u ∧ |b i u u - b₀ u u| ≤ δ i * q_b u) :
    Filter.Tendsto (fun i ↦ (a i).courantFischer (b i) V k) l
      (nhds (a₀.courantFischer b₀ V k)) := by
  set C := max C_a C_b
  refine tendsto_courantFischer_of_relative_form_bounds
    (δ := fun i ↦ C * δ i) (by simpa using hδ.const_mul C) ha₀ hb₀ hne ?_
  filter_upwards [hδ_nonneg, hbound] with i hδi hbi u hu
  exact ⟨(hbi u hu).1.trans (by
      have h1 := mul_le_mul_of_nonneg_left (hqa u hu) hδi
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_left C_a C_b) (ha₀ u hu)) hδi
      linarith),
    (hbi u hu).2.trans (by
      have h1 := mul_le_mul_of_nonneg_left (hqb u hu) hδi
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right C_a C_b) (hb₀.isNonnegOn u hu)) hδi
      linarith)⟩

end PerturbationContinuity

/-! ### Concrete Two-Dimensional Realizations and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Diagonal bilinear form `(x, y) ↦ d 0 * x 0 * y 0 + d 1 * x 1 * y 1` on `Fin 2 → ℝ`. -/
def diagBilinForm (d : Fin 2 → ℝ) : BilinForm ℝ (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y ↦ d 0 * x 0 * y 0 + d 1 * x 1 * y 1)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp, grind =]
lemma diagBilinForm_apply (d x y : Fin 2 → ℝ) :
    diagBilinForm d x y = d 0 * x 0 * y 0 + d 1 * x 1 * y 1 := rfl

private lemma pi_single_ne_zero_fin2 (i : Fin 2) : (Pi.single i (1 : ℝ) : Fin 2 → ℝ) ≠ 0 :=
  fun h ↦ by have := congrFun h i; simp at this

private lemma isPosDefOn_diag_one :
    (diagBilinForm ![1, 1]).IsPosDefOn (⊤ : Submodule ℝ (Fin 2 → ℝ)) := fun x _ hxne ↦ by
  simp only [diagBilinForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 ↦ hxne (funext fun i ↦ by fin_cases i <;> assumption)
    nlinarith [sq_pos_of_ne_zero h1]
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]

private lemma diag_one_four_nonneg :
    (diagBilinForm ![1, 4]).IsNonnegOn (⊤ : Submodule ℝ (Fin 2 → ℝ)) := fun u _ ↦ by
  simp only [diagBilinForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

private lemma diag_cf_nonempty_zero (a b : BilinForm ℝ (Fin 2 → ℝ)) :
    (a.courantFischerSet b ⊤ 0).Nonempty :=
  ⟨_, Submodule.span ℝ {Pi.single 0 (1 : ℝ)},
    ⟨le_top, inferInstance, finrank_span_singleton (pi_single_ne_zero_fin2 0)⟩, rfl⟩

private lemma diag_cf_lower {a b : BilinForm ℝ (Fin 2 → ℝ)} {k : ℕ} {μ : ℝ}
    (hb : b.IsPosDefOn ⊤) (φ : Fin k → (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
    (hker : ∀ v, (∀ i : Fin k, φ i v = 0) → μ * b v v ≤ a v v) :
    ∀ r ∈ a.courantFischerSet b ⊤ k, μ ≤ r := by
  rintro _ ⟨W, ⟨hWV, hFin, hDim⟩, rfl⟩
  obtain ⟨v, hvW, hvne, hvker⟩ :=
    exists_nonzero_ker_of_lt_finrank (by omega : k < Module.finrank ℝ W) φ
  exact le_trans ((le_rayleighQuotient_iff (hb v (hWV hvW) hvne)).mpr (hker v hvker))
    (le_subspaceRayleighSup_of_mem (hb.mono hWV) hvW hvne)

private lemma diag_courantFischer_zero {α β : ℝ} (hαβ : α ≤ β) :
    (diagBilinForm ![α, β]).courantFischer (diagBilinForm ![1, 1]) ⊤ 0 = α := by
  have hlow := diag_cf_lower (a := diagBilinForm ![α, β]) isPosDefOn_diag_one Fin.elim0 fun v _ ↦ by
    simp only [diagBilinForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact le_antisymm (le_trans (courantFischer_zero_le_rayleighQuotient Submodule.mem_top
    (pi_single_ne_zero_fin2 0) ⟨α, hlow⟩) (by simp [rayleighQuotient_def]))
    (le_csInf (diag_cf_nonempty_zero _ _) hlow)

private lemma diag_courantFischer_one {α β : ℝ} (hαβ : α ≤ β) :
    (diagBilinForm ![α, β]).courantFischer (diagBilinForm ![1, 1]) ⊤ 1 = β := by
  have hDimTop : Module.finrank ℝ (⊤ : Submodule ℝ (Fin 2 → ℝ)) = 2 := by
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hlow := diag_cf_lower (a := diagBilinForm ![α, β]) isPosDefOn_diag_one
    (fun _ : Fin 1 ↦ diagBilinForm ![1, 1] (Pi.single 0 (1 : ℝ))) fun v hv ↦ by
      have hv0 : v 0 = 0 := by simpa using hv 0
      simp only [diagBilinForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hv0,
        mul_zero, zero_add, one_mul]
      linarith [show β * (v 1 * v 1) = β * v 1 * v 1 by ring]
  exact le_antisymm (courantFischer_le_of_subspace le_rfl hDimTop isPosDefOn_diag_one ⟨β, hlow⟩
      fun u _ ↦ by
        simp only [diagBilinForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
    (le_csInf ⟨_, ⊤, ⟨le_rfl, inferInstance, hDimTop⟩, rfl⟩ hlow)

/-- Non-vacuity witness on `Fin 2 → ℝ` for exact scaling (`courantFischer_smul_both`). -/
theorem witness_courantFischer_smul_both :
    ((3 : ℝ) • diagBilinForm ![1, 4]).courantFischer ((2 : ℝ) • diagBilinForm ![1, 1]) ⊤ 0 =
      3 / 2 := by
  rw [courantFischer_smul_both (by norm_num) (by norm_num) diag_one_four_nonneg
    isPosDefOn_diag_one (diag_cf_nonempty_zero _ _),
    diag_courantFischer_zero (by norm_num : (1 : ℝ) ≤ 4), mul_one]

/-- Non-vacuity witness on `Fin 2 → ℝ` for exact shifting (`courantFischer_add_smul`) with a
negative shift. -/
theorem witness_courantFischer_add_smul :
    (diagBilinForm ![1, 4] + (-2 : ℝ) • diagBilinForm ![1, 1]).courantFischer
      (diagBilinForm ![1, 1]) ⊤ 0 = -1 := by
  rw [courantFischer_add_smul (-2) isPosDefOn_diag_one (diag_cf_nonempty_zero _ _)
    (bddBelow_courantFischerSet_of_nonneg diag_one_four_nonneg isPosDefOn_diag_one 0),
    diag_courantFischer_zero (by norm_num : (1 : ℝ) ≤ 4)]
  norm_num

/-- Non-vacuity witness on `Fin 2 → ℝ` for exact diagonal-basis supremum evaluation
(`subspaceRayleighSup_span_of_diag`). -/
theorem witness_subspaceRayleighSup_span_of_diag :
    (diagBilinForm ![1, 4]).subspaceRayleighSup (diagBilinForm ![1, 1])
      (Submodule.span ℝ (Set.range (fun i : Fin 2 ↦ Pi.single i (1 : ℝ)))) = 4 := by
  rw [subspaceRayleighSup_span_of_diag (fun i : Fin 2 ↦ Pi.single i (1 : ℝ))]
  · have hfin : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    simp only [hfin, rayleighQuotient_def, diagBilinForm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.single_apply]; norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> simp

/-- Non-vacuity witness on `Fin 2 → ℝ` for perturbation convergence
(`tendsto_courantFischer_of_relative_form_bounds`). -/
theorem witness_tendsto_courantFischer :
    Filter.Tendsto
      (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1)) • diagBilinForm ![1, 4]).courantFischer
        (diagBilinForm ![1, 1]) ⊤ 0)
      Filter.atTop (nhds 1) := by
  have ht : Filter.Tendsto
      (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1)) • diagBilinForm ![1, 4]).courantFischer
        (diagBilinForm ![1, 1]) ⊤ 0)
      Filter.atTop
      (nhds ((diagBilinForm ![1, 4]).courantFischer (diagBilinForm ![1, 1]) ⊤ 0)) :=
    tendsto_courantFischer_of_relative_form_bounds (δ := fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
      tendsto_one_div_add_atTop_nhds_zero_nat diag_one_four_nonneg isPosDefOn_diag_one
      (diag_cf_nonempty_zero _ _) <| Filter.Eventually.of_forall fun n u hu ↦
        ⟨by
          have hdiff : ((1 + 1 / ((n : ℝ) + 1)) • diagBilinForm ![1, 4]) u u -
              diagBilinForm ![1, 4] u u = 1 / ((n : ℝ) + 1) * diagBilinForm ![1, 4] u u := by
            simp only [LinearMap.smul_apply, smul_eq_mul]; ring
          rw [hdiff, abs_of_nonneg (mul_nonneg (by positivity) (diag_one_four_nonneg u hu))],
        by
          simp only [sub_self, abs_zero]
          exact mul_nonneg (by positivity) (isPosDefOn_diag_one.isNonnegOn u hu)⟩
  rwa [diag_courantFischer_zero (by norm_num : (1 : ℝ) ≤ 4)] at ht

/-- Sharpness witness on `Fin 2 → ℝ`: when `b` is only positive semidefinite (not strictly
positive definite on `⊤`), the Rayleigh quotient is unbounded above even on the strictly positive
denominator locus `{u | 0 < b u u}`, so `a.subspaceRayleighSet b ⊤` fails to be bounded above
(`bddAbove_subspaceRayleighSet_of_finite` fails without `b.IsPosDefOn`). -/
theorem sharpness_subspaceRayleighSet_not_bddAbove_not_posDef :
    ∃ a b : BilinForm ℝ (Fin 2 → ℝ),
      a.IsPosDefOn ⊤ ∧ b.IsNonnegOn ⊤ ∧ ¬ b.IsPosDefOn ⊤ ∧
        (∀ M : ℝ, ∃ u : Fin 2 → ℝ, 0 < b u u ∧ M < a.rayleighQuotient b u) ∧
        ¬ BddAbove (a.subspaceRayleighSet b ⊤) := by
  set a := diagBilinForm ![1, 1]
  set b := diagBilinForm ![1, 0]
  have hb_nonneg : b.IsNonnegOn ⊤ := fun u _ ↦ by
    simp only [b, diagBilinForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
      add_zero, one_mul]
    exact mul_self_nonneg (u 0)
  have hunbdd_pos : ∀ M : ℝ, ∃ u : Fin 2 → ℝ, 0 < b u u ∧ M < a.rayleighQuotient b u := fun M ↦ by
    refine ⟨![1, |M| + 1], ?_, ?_⟩
    · simp [b]
    · simp only [a, b, rayleighQuotient_def, diagBilinForm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, zero_mul, add_zero, div_one]
      nlinarith [le_abs_self M, abs_nonneg M]
  refine ⟨a, b, isPosDefOn_diag_one, hb_nonneg, fun hpos ↦ by
      have hlt := hpos (Pi.single 1 1) Submodule.mem_top (pi_single_ne_zero_fin2 1)
      simp [b] at hlt,
    hunbdd_pos, fun ⟨M, hM⟩ ↦ ?_⟩
  obtain ⟨u, hbpos, hlt⟩ := hunbdd_pos M
  have hune : u ≠ 0 := fun h0 ↦ by simp [h0] at hbpos
  exact not_lt_of_ge (hM ⟨u, ⟨Submodule.mem_top, hune⟩, rfl⟩) hlt

/-- Sharpness witness on `Fin 2 → ℝ`: when `b` is strictly negative definite (nowhere vanishing on
nonzero vectors, so every Rayleigh quotient is genuinely finite, yet `¬ b.IsPosDefOn ⊤`),
`a.IsPosDefOn ⊤` no longer implies `0 ≤ a.courantFischer b ⊤ 0` (`courantFischer_nonneg` fails
without `b.IsPosDefOn`). -/
theorem sharpness_courantFischer_nonneg_not_posDef :
    ∃ a b : BilinForm ℝ (Fin 2 → ℝ),
      a.IsPosDefOn ⊤ ∧ b.IsNegDefOn ⊤ ∧ ¬ b.IsPosDefOn ⊤ ∧
        a.courantFischer b ⊤ 0 < 0 := by
  set a := diagBilinForm ![1, 4]
  set b := diagBilinForm ![-1, -1]
  have ha_pos : a.IsPosDefOn ⊤ := fun x _ hxne ↦ by
    simp only [a, diagBilinForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 ↦ hxne (funext fun i ↦ by fin_cases i <;> assumption)
      nlinarith [sq_pos_of_ne_zero h1]
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
  have hb_neg : b.IsNegDefOn ⊤ := fun x _ hxne ↦ by
    have hpos := isPosDefOn_diag_one x Submodule.mem_top hxne
    simp only [b, diagBilinForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hpos ⊢
    linarith
  refine ⟨a, b, ha_pos, hb_neg, fun hpos ↦ by
      have hlt := hpos (Pi.single 0 1) Submodule.mem_top (pi_single_ne_zero_fin2 0)
      simp [b] at hlt; norm_num at hlt, ?_⟩
  have hbdd : BddBelow (a.courantFischerSet b ⊤ 0) := by
    refine ⟨-4, ?_⟩
    rintro _ ⟨W, ⟨_, _, hDim⟩, rfl⟩
    obtain ⟨u, huW, hune⟩ := exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
    have hWspan : Submodule.span ℝ {u} = W := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huW))
      (by rw [finrank_span_singleton hune, hDim])
    rw [← hWspan, subspaceRayleighSup_span_singleton a b hune, rayleighQuotient_def,
      le_div_iff_of_neg (hb_neg u Submodule.mem_top hune)]
    simp only [a, b, diagBilinForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hle : a.courantFischer b ⊤ 0 ≤ a.rayleighQuotient b (Pi.single 1 1) :=
    courantFischer_zero_le_rayleighQuotient Submodule.mem_top (pi_single_ne_zero_fin2 1) hbdd
  have hval : a.rayleighQuotient b (Pi.single 1 1) = -4 := by
    simp [a, b, rayleighQuotient_def]; norm_num
  linarith

/-- Sharpness witness on `Fin 2 → ℝ`: when the perturbation vanishes along one eigendirection but
fails to vanish uniformly across `V`, the Courant–Fischer eigenvalue fails to converge. -/
theorem sharpness_tendsto_courantFischer_nonuniform :
    ∃ (a : ℕ → BilinForm ℝ (Fin 2 → ℝ)) (a₀ b₀ : BilinForm ℝ (Fin 2 → ℝ)),
      a₀.IsNonnegOn ⊤ ∧ b₀.IsPosDefOn ⊤ ∧
        (∀ n, a n (Pi.single 0 1) (Pi.single 0 1) = a₀ (Pi.single 0 1) (Pi.single 0 1)) ∧
        ¬ Filter.Tendsto (fun n ↦ (a n).courantFischer b₀ ⊤ 1)
            Filter.atTop (nhds (a₀.courantFischer b₀ ⊤ 1)) := by
  refine ⟨fun n ↦ diagBilinForm ![1, 1 + 1 / ((n : ℝ) + 1)],
    diagBilinForm ![1, 4], diagBilinForm ![1, 1], diag_one_four_nonneg, isPosDefOn_diag_one,
    fun _ ↦ by simp, fun htend ↦ ?_⟩
  have hval : ∀ n : ℕ, (diagBilinForm ![1, 1 + 1 / ((n : ℝ) + 1)]).courantFischer
      (diagBilinForm ![1, 1]) ⊤ 1 = 1 + 1 / ((n : ℝ) + 1) := fun n ↦
    diag_courantFischer_one (by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity])
  simp_rw [hval, diag_courantFischer_one (by norm_num : (1 : ℝ) ≤ 4)] at htend
  have hlim1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have heq : (1 : ℝ) = 4 := tendsto_nhds_unique hlim1 htend
  norm_num at heq

end ConcreteWitnesses

end LinearMap.BilinForm

end
