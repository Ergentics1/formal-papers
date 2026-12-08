/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Dimension.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension

import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.PSeries

/-!
# Deficiency Subspaces and von Neumann's First Formula

This module develops the theory of von Neumann deficiency subspaces and deficiency indices for
densely defined closed symmetric partial linear maps on complex Hilbert spaces, culminating in
von Neumann's first formula decomposing the adjoint domain into a graph-orthogonal direct sum
`dom(T†) = dom(T) ⊕ K_+ ⊕ K_-` and the deficiency-index criterion for self-adjointness.

## Main declarations

* `LinearPMap.deficiencySubspace`, `LinearPMap.deficiencySubspace_def`,
  `LinearPMap.mem_deficiencySubspace_iff`, `LinearPMap.deficiencyPlus`,
  `LinearPMap.deficiencyPlus_def`, `LinearPMap.mem_deficiencyPlus_iff`,
  `LinearPMap.deficiencyMinus`, `LinearPMap.deficiencyMinus_def`,
  `LinearPMap.mem_deficiencyMinus_iff`, `LinearPMap.deficiencySubspace_le_adjoint_domain`,
  `LinearPMap.deficiencyPlus_le_adjoint_domain`, `LinearPMap.deficiencyMinus_le_adjoint_domain`,
  `LinearPMap.isClosed_deficiencySubspace`, `LinearPMap.isClosed_deficiencySubspace_of_ne_zero`,
  `LinearPMap.isClosed_deficiencyPlus`, `LinearPMap.isClosed_deficiencyMinus`,
  `LinearPMap.deficiencySubspace_eq_range_orthogonal`,
  `LinearPMap.deficiencyPlus_eq_range_orthogonal`, `LinearPMap.deficiencyMinus_eq_range_orthogonal`:
  deficiency subspaces `ker(T† - z I)`, closedness, and orthogonal-complement characterizations.
* `LinearPMap.IsFormalAdjoint.norm_sub_im_smul_sq`,
  `LinearPMap.IsFormalAdjoint.abs_im_mul_norm_le_norm_sub_smul`,
  `LinearPMap.IsFormalAdjoint.isClosed_range_sub_smul_of_im_ne_zero`:
  Pythagorean shift identity, lower bound, and closed range of `T - z I` for `z.im ≠ 0`.
* `LinearPMap.graphInner`, `LinearPMap.graphInner_def`,
  `LinearPMap.graphInner_eq_zero_of_mem_domain_mem_deficiencyPlus`,
  `LinearPMap.graphInner_eq_zero_of_mem_domain_mem_deficiencyMinus`,
  `LinearPMap.graphInner_eq_zero_of_mem_deficiencyPlus_mem_deficiencyMinus`:
  graph inner product on `T†.domain` and pairwise graph-orthogonality of `T.domain`, `K_+`, `K_-`.
* `LinearPMap.adjoint_domain_eq_sup_deficiency`,
  `LinearPMap.existsUnique_decomp_adjoint_domain`,
  `LinearPMap.adjoint_apply_of_decomp`:
  von Neumann's first formula (`dom(T†) = dom(T) ⊕ K_+ ⊕ K_-`) with unique decomposition and
  explicit adjoint action.
* `LinearPMap.deficiencyIndexPlus`, `LinearPMap.deficiencyIndexPlus_def`,
  `LinearPMap.deficiencyIndexMinus`, `LinearPMap.deficiencyIndexMinus_def`,
  `LinearPMap.deficiencyIndexPlus_lt_aleph0_iff`, `LinearPMap.deficiencyIndexMinus_lt_aleph0_iff`,
  `LinearPMap.deficiencyIndexPlus_eq_finrank`, `LinearPMap.deficiencyIndexMinus_eq_finrank`,
  `LinearPMap.deficiencyIndexPlus_eq_deficiencyIndexMinus_iff`,
  `LinearPMap.isSelfAdjoint_iff_deficiency_eq_bot`,
  `LinearPMap.isSelfAdjoint_iff_deficiencyIndex_eq_zero`:
  Hilbert-space cardinal deficiency indices, unitary-equivalence characterization, and the
  self-adjointness criterion.
* `LinearPMap.deficiencyPlus_zero`, `LinearPMap.deficiencyMinus_zero`,
  `LinearPMap.exists_selfAdjoint_deficiency_eq_bot_euclideanSpace`,
  `LinearPMap.exists_closedSymmetric_deficiencyIndex_two_l2`:
  nontrivial witnesses on `EuclideanSpace ℂ (Fin 2)` (deficiency `(0, 0)`) and on `ℓ²(ℕ)`
  (explicit densely defined closed symmetric operator with deficiency indices `(2, 2)`).

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis,
  Self-Adjointness*, Academic Press (1975), Section X.1.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapter 3
  (Theorem 3.7).
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Springer (1980), Chapter 8.
-/

@[expose] public section

noncomputable section

open Complex
open scoped InnerProductSpace LinearPMap ComplexConjugate

namespace LinearPMap

/-! ### Deficiency subspaces and orthogonal-complement characterization -/

section DeficiencySubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The deficiency subspace `K_z(T) = ker(T† - z I)` of a partial linear map `T` at `z : ℂ`,
consisting of all `u ∈ T†.domain` such that `T† u = z • u`. -/
def deficiencySubspace (T : H →ₗ.[ℂ] H) (z : ℂ) : Submodule ℂ H where
  carrier := {u : H | ∃ hu : u ∈ T†.domain, T† ⟨u, hu⟩ = z • u}
  zero_mem' := ⟨T†.domain.zero_mem, by
    change T† (0 : T†.domain) = z • (0 : H)
    rw [map_zero, smul_zero]⟩
  add_mem' := by
    rintro u v ⟨hu, hTu⟩ ⟨hv, hTv⟩
    refine ⟨T†.domain.add_mem hu hv, ?_⟩
    have hadd : (⟨u + v, T†.domain.add_mem hu hv⟩ : T†.domain) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
    rw [hadd, map_add, hTu, hTv, smul_add]
  smul_mem' := by
    rintro c u ⟨hu, hTu⟩
    refine ⟨T†.domain.smul_mem c hu, ?_⟩
    have hsmul : (⟨c • u, T†.domain.smul_mem c hu⟩ : T†.domain) = c • ⟨u, hu⟩ := rfl
    rw [hsmul, map_smul, hTu, smul_comm]

/-- Definitional carrier characterization of `LinearPMap.deficiencySubspace`. -/
theorem deficiencySubspace_def (T : H →ₗ.[ℂ] H) (z : ℂ) :
    (T.deficiencySubspace z : Set H) = {u : H | ∃ hu : u ∈ T†.domain, T† ⟨u, hu⟩ = z • u} := rfl

@[simp, grind =]
theorem mem_deficiencySubspace_iff (T : H →ₗ.[ℂ] H) (z : ℂ) (u : H) :
    u ∈ T.deficiencySubspace z ↔ ∃ hu : u ∈ T†.domain, T† ⟨u, hu⟩ = z • u := Iff.rfl

/-- The positive deficiency subspace `K_+(T) = ker(T† - i I)`. -/
def deficiencyPlus (T : H →ₗ.[ℂ] H) : Submodule ℂ H := T.deficiencySubspace I

/-- Definitional expansion of `LinearPMap.deficiencyPlus`. -/
theorem deficiencyPlus_def (T : H →ₗ.[ℂ] H) : T.deficiencyPlus = T.deficiencySubspace I := rfl

@[simp, grind =]
theorem mem_deficiencyPlus_iff (T : H →ₗ.[ℂ] H) (u : H) :
    u ∈ T.deficiencyPlus ↔ ∃ hu : u ∈ T†.domain, T† ⟨u, hu⟩ = I • u := Iff.rfl

/-- The negative deficiency subspace `K_-(T) = ker(T† + i I) = ker(T† - (-i) I)`. -/
def deficiencyMinus (T : H →ₗ.[ℂ] H) : Submodule ℂ H := T.deficiencySubspace (-I)

/-- Definitional expansion of `LinearPMap.deficiencyMinus`. -/
theorem deficiencyMinus_def (T : H →ₗ.[ℂ] H) :
    T.deficiencyMinus = T.deficiencySubspace (-I) := rfl

@[simp, grind =]
theorem mem_deficiencyMinus_iff (T : H →ₗ.[ℂ] H) (u : H) :
    u ∈ T.deficiencyMinus ↔ ∃ hu : u ∈ T†.domain, T† ⟨u, hu⟩ = (-I) • u := Iff.rfl

/-- Every deficiency subspace lies in the adjoint domain. -/
theorem deficiencySubspace_le_adjoint_domain (T : H →ₗ.[ℂ] H) (z : ℂ) :
    T.deficiencySubspace z ≤ T†.domain := fun _ ⟨hu, _⟩ ↦ hu

/-- The positive deficiency subspace lies in the adjoint domain. -/
theorem deficiencyPlus_le_adjoint_domain (T : H →ₗ.[ℂ] H) : T.deficiencyPlus ≤ T†.domain :=
  T.deficiencySubspace_le_adjoint_domain I

/-- The negative deficiency subspace lies in the adjoint domain. -/
theorem deficiencyMinus_le_adjoint_domain (T : H →ₗ.[ℂ] H) : T.deficiencyMinus ≤ T†.domain :=
  T.deficiencySubspace_le_adjoint_domain (-I)

/-- Every deficiency subspace of a densely defined operator is closed in `H`. -/
theorem isClosed_deficiencySubspace {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H)) (z : ℂ) :
    _root_.IsClosed (T.deficiencySubspace z : Set H) := by
  have hpre : (T.deficiencySubspace z : Set H) =
      (fun u : H ↦ (u, z • u)) ⁻¹' (T†.graph : Set (H × H)) := by
    ext u
    simp only [SetLike.mem_coe, mem_deficiencySubspace_iff, Set.mem_preimage, mem_graph_iff,
      Subtype.exists]
    exact ⟨fun ⟨hu, h⟩ ↦ ⟨u, hu, rfl, h⟩, fun ⟨v, hv, hvu, h⟩ ↦ by subst hvu; exact ⟨hv, h⟩⟩
  rw [hpre]
  exact (adjoint_isClosed hd).preimage (continuous_id.prodMk (continuous_const.smul continuous_id))

/-- The positive deficiency subspace of a densely defined operator is closed in `H`. -/
theorem isClosed_deficiencyPlus {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H)) :
    _root_.IsClosed (T.deficiencyPlus : Set H) := isClosed_deficiencySubspace hd I

/-- The negative deficiency subspace of a densely defined operator is closed in `H`. -/
theorem isClosed_deficiencyMinus {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H)) :
    _root_.IsClosed (T.deficiencyMinus : Set H) := isClosed_deficiencySubspace hd (-I)

/-- For any nonzero `z : ℂ`, `T.deficiencySubspace z` is closed in `H` unconditionally: when
`T.domain` is dense this follows from closedness of `T†`, and otherwise `T† = 0` forces
`T.deficiencySubspace z = ⊥`. -/
theorem isClosed_deficiencySubspace_of_ne_zero (T : H →ₗ.[ℂ] H) {z : ℂ} (hz : z ≠ 0) :
    _root_.IsClosed (T.deficiencySubspace z : Set H) := by
  by_cases hd : Dense (T.domain : Set H)
  · exact isClosed_deficiencySubspace hd z
  · have hbot : T.deficiencySubspace z = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      obtain ⟨hu_dom, hTu⟩ := (mem_deficiencySubspace_iff T z u).mp hu
      have h0 : T† ⟨u, hu_dom⟩ = 0 := by
        classical
        change (if hT : Dense (T.domain : Set H) then adjointAux hT else 0) ⟨u, hu_dom⟩ = 0
        simp [hd]
      rw [h0] at hTu
      exact (smul_eq_zero.mp hTu.symm).resolve_left hz
    rw [hbot]
    exact isClosed_singleton

instance completeSpace_deficiencyPlus (T : H →ₗ.[ℂ] H) : CompleteSpace T.deficiencyPlus :=
  (isClosed_deficiencySubspace_of_ne_zero T Complex.I_ne_zero).completeSpace_coe

instance completeSpace_deficiencyMinus (T : H →ₗ.[ℂ] H) : CompleteSpace T.deficiencyMinus :=
  (isClosed_deficiencySubspace_of_ne_zero T (neg_ne_zero.mpr Complex.I_ne_zero)).completeSpace_coe

/-- **Orthogonal-complement characterization of deficiency subspaces.** For a densely defined
operator `T` and any `z : ℂ`, `ker(T† - z I) = (ran(T - conj z I))⊥`, where the range of
`T - conj z I` equals `(T.smulSub (conj z)).range`. -/
theorem deficiencySubspace_eq_range_orthogonal {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (z : ℂ) : T.deficiencySubspace z = (T.smulSub (conj z)).rangeᗮ := by
  ext u
  rw [mem_deficiencySubspace_iff, Submodule.mem_orthogonal']
  constructor
  · rintro ⟨hu, hTu⟩ y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    rw [smulSub_apply, inner_sub_right, inner_smul_right, ← (adjoint_isFormalAdjoint hd) ⟨u, hu⟩ x,
      hTu, inner_smul_left, sub_self]
  · intro hortho
    have h0 : ∀ x : T.domain, ⟪u, conj z • (x : H) - T x⟫_ℂ = 0 := fun x ↦
      hortho _ (LinearMap.mem_range.mpr ⟨x, T.smulSub_apply (conj z) x⟩)
    obtain ⟨hu, hTu⟩ := exists_adjoint_apply_eq_of_inner_smul_sub_eq_zero hd h0
    exact ⟨hu, by simpa only [Complex.conj_conj] using hTu⟩

/-- The positive deficiency subspace equals `(ran(-i I - T))⊥ = (ran(T + i I))⊥`. -/
theorem deficiencyPlus_eq_range_orthogonal {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H)) :
    T.deficiencyPlus = (T.smulSub (-I)).rangeᗮ := by
  rw [deficiencyPlus_def, deficiencySubspace_eq_range_orthogonal hd I, Complex.conj_I]

/-- The negative deficiency subspace equals `(ran(i I - T))⊥ = (ran(T - i I))⊥`. -/
theorem deficiencyMinus_eq_range_orthogonal {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H)) :
    T.deficiencyMinus = (T.smulSub I).rangeᗮ := by
  rw [deficiencyMinus_def, deficiencySubspace_eq_range_orthogonal hd (-I), _root_.map_neg,
    Complex.conj_I, neg_neg]

end DeficiencySubspace

/-! ### Nonreal shift estimates, closed range, and graph-norm orthogonality -/

section ShiftAndGraphInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Pythagorean identity for complex shifts of a symmetric operator.** For a symmetric partial
linear map `T`, `‖T x - z • x‖² = ‖T x - z.re • x‖² + z.im² * ‖x‖²`. -/
theorem IsFormalAdjoint.norm_sub_im_smul_sq {T : H →ₗ.[ℂ] H} (hsym : T.IsFormalAdjoint T)
    (z : ℂ) (x : T.domain) :
    ‖T x - z • (x : H)‖ ^ 2 =
      ‖T x - (z.re : ℂ) • (x : H)‖ ^ 2 + z.im ^ 2 * ‖(x : H)‖ ^ 2 := by
  rw [norm_sub_rev (T x) (z • (x : H)), norm_sub_rev (T x) ((z.re : ℂ) • (x : H)),
    hsym.norm_smul_sub_sq z x, add_comm]
  rfl

/-- Lower bound for nonreal shifts: `|z.im| * ‖x‖ ≤ ‖T x - z • x‖` for symmetric `T`. -/
theorem IsFormalAdjoint.abs_im_mul_norm_le_norm_sub_smul {T : H →ₗ.[ℂ] H}
    (hsym : T.IsFormalAdjoint T) (z : ℂ) (x : T.domain) :
    |z.im| * ‖(x : H)‖ ≤ ‖T x - z • (x : H)‖ := by
  rw [norm_sub_rev]
  exact hsym.abs_im_mul_norm_le_norm_smul_sub z x

/-- For a closed symmetric operator `T` and any nonreal `z : ℂ`, the range of `T - z I` is closed
in `H`. -/
theorem IsFormalAdjoint.isClosed_range_sub_smul_of_im_ne_zero [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hsym : T.IsFormalAdjoint T) (hcl : T.IsClosed) {z : ℂ} (hz : z.im ≠ 0) :
    _root_.IsClosed (Set.range fun x : T.domain ↦ T x - z • (x : H)) := by
  have heq : Set.range (fun x : T.domain ↦ T x - z • (x : H)) =
      Set.range (fun x : T.domain ↦ z • (x : H) - T x) := by
    ext y
    constructor <;> rintro ⟨x, rfl⟩ <;> refine ⟨-x, ?_⟩ <;>
      simp only [map_neg, Submodule.coe_neg, smul_neg] <;> abel
  rw [heq]
  exact hsym.isClosed_range_smul_sub hcl hz

variable [CompleteSpace H]

/-- The graph inner product `⟪u, v⟫_T := ⟪u, v⟫ + ⟪T† u, T† v⟫` on the adjoint domain `T†.domain`.
-/
def graphInner (T : H →ₗ.[ℂ] H) (u v : T†.domain) : ℂ :=
  ⟪(u : H), (v : H)⟫_ℂ + ⟪T† u, T† v⟫_ℂ

/-- Definitional expansion of `LinearPMap.graphInner`. -/
theorem graphInner_def (T : H →ₗ.[ℂ] H) (u v : T†.domain) :
    T.graphInner u v = ⟪(u : H), (v : H)⟫_ℂ + ⟪T† u, T† v⟫_ℂ := rfl

@[simp]
theorem graphInner_self_eq_zero_iff (T : H →ₗ.[ℂ] H) (u : T†.domain) :
    T.graphInner u u = 0 ↔ u = 0 := by
  rw [graphInner_def]
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have h1 : (⟪(u : H), (u : H)⟫_ℂ).re = ‖(u : H)‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (u : H)
    have h2 : (⟪T† u, T† u⟫_ℂ).re = ‖T† u‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (T† u)
    rw [Complex.add_re, h1, h2, Complex.zero_re] at hre
    have hu0 : ‖(u : H)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(u : H)‖, sq_nonneg ‖T† u‖]
    exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hu0))
  · rintro rfl; simp

/-- Every element of `T.domain` is graph-orthogonal in `T†.domain` to `K_+(T)`. -/
theorem graphInner_eq_zero_of_mem_domain_mem_deficiencyPlus {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    {u v : T†.domain} (hu : (u : H) ∈ T.domain) (hv : (v : H) ∈ T.deficiencyPlus) :
    T.graphInner u v = 0 := by
  obtain ⟨_, hTv⟩ := (mem_deficiencyPlus_iff T _).mp hv
  have hTv' : T† v = I • (v : H) := hTv
  have hle := hsym.le_adjoint hd
  have hTu : T† u = T ⟨(u : H), hu⟩ := (hle.2 (x := ⟨(u : H), hu⟩) (y := u) rfl).symm
  have hadj : ⟪T ⟨(u : H), hu⟩, (v : H)⟫_ℂ = ⟪(u : H), T† v⟫_ℂ :=
    (adjoint_isFormalAdjoint hd).symm ⟨(u : H), hu⟩ v
  rw [graphInner_def, hTu, hTv', inner_smul_right, hadj, hTv', inner_smul_right]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Every element of `T.domain` is graph-orthogonal in `T†.domain` to `K_-(T)`. -/
theorem graphInner_eq_zero_of_mem_domain_mem_deficiencyMinus {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    {u v : T†.domain} (hu : (u : H) ∈ T.domain) (hv : (v : H) ∈ T.deficiencyMinus) :
    T.graphInner u v = 0 := by
  obtain ⟨_, hTv⟩ := (mem_deficiencyMinus_iff T _).mp hv
  have hTv' : T† v = (-I) • (v : H) := hTv
  have hle := hsym.le_adjoint hd
  have hTu : T† u = T ⟨(u : H), hu⟩ := (hle.2 (x := ⟨(u : H), hu⟩) (y := u) rfl).symm
  have hadj : ⟪T ⟨(u : H), hu⟩, (v : H)⟫_ℂ = ⟪(u : H), T† v⟫_ℂ :=
    (adjoint_isFormalAdjoint hd).symm ⟨(u : H), hu⟩ v
  rw [graphInner_def, hTu, hTv', inner_smul_right, hadj, hTv', inner_smul_right]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The deficiency subspaces `K_+(T)` and `K_-(T)` are mutually graph-orthogonal in `T†.domain`. -/
theorem graphInner_eq_zero_of_mem_deficiencyPlus_mem_deficiencyMinus {T : H →ₗ.[ℂ] H}
    {u v : T†.domain} (hu : (u : H) ∈ T.deficiencyPlus) (hv : (v : H) ∈ T.deficiencyMinus) :
    T.graphInner u v = 0 := by
  obtain ⟨_, hTu⟩ := (mem_deficiencyPlus_iff T _).mp hu
  obtain ⟨_, hTv⟩ := (mem_deficiencyMinus_iff T _).mp hv
  have hTu' : T† u = I • (u : H) := hTu
  have hTv' : T† v = (-I) • (v : H) := hTv
  rw [graphInner_def, hTu', hTv', inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

end ShiftAndGraphInner

/-! ### von Neumann's first formula and deficiency-index criterion -/

section VonNeumannFirst

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem exists_decomp_adjoint_domain {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hcl : T.IsClosed)
    (u : T†.domain) :
    ∃ (u₀ : T.domain) (uPlus : T.deficiencyPlus) (uMinus : T.deficiencyMinus),
      (u : H) = (u₀ : H) + (uPlus : H) + (uMinus : H) := by
  set R : Submodule ℂ H := (T.smulSub (-I)).range with hR
  have hR_closed : _root_.IsClosed (R : Set H) := by
    rw [hR, T.coe_range_smulSub (-I)]
    exact hsym.isClosed_range_smul_sub hcl (by simp)
  let _ : CompleteSpace R := hR_closed.completeSpace_coe
  let _ : R.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace R
  let w : H := T† u + I • (u : H)
  let p : H := R.starProjection w
  have hp_mem : p ∈ R := R.starProjection_apply_mem w
  have hq_mem : w - p ∈ Rᗮ := R.sub_starProjection_mem_orthogonal w
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hp_mem
  let u₀ : T.domain := -x
  have hu₀_eq : T u₀ + I • (u₀ : H) = p := by
    have hx' : (-I) • (x : H) - T x = p := by simpa only [smulSub_apply] using hx
    simp only [u₀, map_neg, Submodule.coe_neg, smul_neg]
    rw [← hx']; module
  have hwp_plus : w - p ∈ T.deficiencyPlus := by
    rwa [deficiencyPlus_eq_range_orthogonal hd]
  let c : ℂ := (2 * I)⁻¹
  have hc : 2 * I * c = 1 := mul_inv_cancel₀ (by simp [Complex.I_ne_zero])
  have huPlus_mem : c • (w - p) ∈ T.deficiencyPlus := T.deficiencyPlus.smul_mem c hwp_plus
  let uPlus : T.deficiencyPlus := ⟨c • (w - p), huPlus_mem⟩
  have huPlus_dom : (uPlus : H) ∈ T†.domain := T.deficiencyPlus_le_adjoint_domain uPlus.2
  have huPlus_act : T† ⟨(uPlus : H), huPlus_dom⟩ = I • (uPlus : H) := by
    obtain ⟨_, h⟩ := (mem_deficiencyPlus_iff T _).mp uPlus.2
    exact h
  have huPlus_shift : T† ⟨(uPlus : H), huPlus_dom⟩ + I • (uPlus : H) = w - p := by
    rw [huPlus_act]
    calc I • (uPlus : H) + I • (uPlus : H)
        = (2 * I) • (uPlus : H) := by rw [two_mul, add_smul]
      _ = (2 * I * c) • (w - p) := by simp only [uPlus, smul_smul]
      _ = w - p := by rw [hc, one_smul]
  have hu₀_dom : (u₀ : H) ∈ T†.domain := (hsym.le_adjoint hd).1 u₀.2
  have hu₀_act : T† ⟨(u₀ : H), hu₀_dom⟩ = T u₀ :=
    ((hsym.le_adjoint hd).2 (x := u₀) (y := ⟨(u₀ : H), hu₀_dom⟩) rfl).symm
  let uMinusDom : T†.domain := u - ⟨(u₀ : H), hu₀_dom⟩ - ⟨(uPlus : H), huPlus_dom⟩
  have huMinus_val : (uMinusDom : H) = (u : H) - (u₀ : H) - (uPlus : H) := rfl
  have huMinus_act : T† uMinusDom = (-I) • (uMinusDom : H) := by
    have hshift : T† uMinusDom + I • (uMinusDom : H) = 0 := by
      have hsub : T† uMinusDom = T† u - T u₀ - T† ⟨(uPlus : H), huPlus_dom⟩ := by
        simp only [uMinusDom, map_sub, hu₀_act]
      rw [hsub, huMinus_val, smul_sub, smul_sub]
      calc T† u - T u₀ - T† ⟨(uPlus : H), huPlus_dom⟩ +
              (I • (u : H) - I • (u₀ : H) - I • (uPlus : H))
          = (T† u + I • (u : H)) - (T u₀ + I • (u₀ : H)) -
              (T† ⟨(uPlus : H), huPlus_dom⟩ + I • (uPlus : H)) := by abel
        _ = w - p - (w - p) := by rw [hu₀_eq, huPlus_shift]
        _ = 0 := sub_self (w - p)
    have h1 := eq_neg_of_add_eq_zero_left hshift
    rw [h1, neg_smul]
  have huMinus_mem : (uMinusDom : H) ∈ T.deficiencyMinus :=
    (mem_deficiencyMinus_iff T _).mpr ⟨uMinusDom.2, huMinus_act⟩
  refine ⟨u₀, uPlus, ⟨(uMinusDom : H), huMinus_mem⟩, ?_⟩
  rw [huMinus_val]
  abel

private lemma graphInner_conj_symm {T : H →ₗ.[ℂ] H} (x y : T†.domain) :
    conj (T.graphInner x y) = T.graphInner y x := by
  rw [graphInner_def, graphInner_def, _root_.map_add, inner_conj_symm, inner_conj_symm]

private theorem decomp_eq_zero_of_sum_eq_zero {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    {u₀ : T.domain} {uPlus : T.deficiencyPlus} {uMinus : T.deficiencyMinus}
    (hsum : (u₀ : H) + (uPlus : H) + (uMinus : H) = 0) :
    u₀ = 0 ∧ uPlus = 0 ∧ uMinus = 0 := by
  let a : T†.domain := ⟨(u₀ : H), (hsym.le_adjoint hd).1 u₀.2⟩
  let b : T†.domain := ⟨(uPlus : H), T.deficiencyPlus_le_adjoint_domain uPlus.2⟩
  let c : T†.domain := ⟨(uMinus : H), T.deficiencyMinus_le_adjoint_domain uMinus.2⟩
  have habc : a + b + c = 0 := Subtype.ext hsum
  have hab : T.graphInner a b = 0 :=
    graphInner_eq_zero_of_mem_domain_mem_deficiencyPlus hd hsym u₀.2 uPlus.2
  have hac : T.graphInner a c = 0 :=
    graphInner_eq_zero_of_mem_domain_mem_deficiencyMinus hd hsym u₀.2 uMinus.2
  have hbc : T.graphInner b c = 0 :=
    graphInner_eq_zero_of_mem_deficiencyPlus_mem_deficiencyMinus uPlus.2 uMinus.2
  have hba : T.graphInner b a = 0 := by
    rw [← graphInner_conj_symm a b, hab, _root_.map_zero]
  have hca : T.graphInner c a = 0 := by
    rw [← graphInner_conj_symm a c, hac, _root_.map_zero]
  have hcb : T.graphInner c b = 0 := by
    rw [← graphInner_conj_symm b c, hbc, _root_.map_zero]
  have hgraph_add_right : ∀ x y z : T†.domain,
      T.graphInner x (y + z) = T.graphInner x y + T.graphInner x z := fun x y z ↦ by
    simp only [graphInner_def, Submodule.coe_add, map_add, inner_add_right]; ring
  have ha0 : T.graphInner a a = 0 := by
    have h := congrArg (T.graphInner a) habc
    rw [hgraph_add_right, hgraph_add_right, hab, hac, add_zero, add_zero] at h
    simpa only [graphInner_def, Submodule.coe_zero, map_zero, inner_zero_right, add_zero] using h
  have hb0 : T.graphInner b b = 0 := by
    have h := congrArg (T.graphInner b) habc
    rw [hgraph_add_right, hgraph_add_right, hba, hbc, zero_add, add_zero] at h
    simpa only [graphInner_def, Submodule.coe_zero, map_zero, inner_zero_right, add_zero] using h
  have hc0 : T.graphInner c c = 0 := by
    have h := congrArg (T.graphInner c) habc
    rw [hgraph_add_right, hgraph_add_right, hca, hcb, zero_add, zero_add] at h
    simpa only [graphInner_def, Submodule.coe_zero, map_zero, inner_zero_right, add_zero] using h
  have ha_eq : (u₀ : H) = 0 := congrArg Subtype.val ((T.graphInner_self_eq_zero_iff a).mp ha0)
  have hb_eq : (uPlus : H) = 0 := congrArg Subtype.val ((T.graphInner_self_eq_zero_iff b).mp hb0)
  have hc_eq : (uMinus : H) = 0 := congrArg Subtype.val ((T.graphInner_self_eq_zero_iff c).mp hc0)
  exact ⟨Subtype.ext ha_eq, Subtype.ext hb_eq, Subtype.ext hc_eq⟩

/-- **von Neumann's first formula (submodule form).** For a densely defined closed symmetric
operator `T` on a complex Hilbert space, `dom(T†) = dom(T) ⊔ K_+(T) ⊔ K_-(T)`. -/
theorem adjoint_domain_eq_sup_deficiency {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hcl : T.IsClosed) :
    T†.domain = T.domain ⊔ T.deficiencyPlus ⊔ T.deficiencyMinus := by
  refine le_antisymm (fun u hu ↦ ?_)
    (sup_le (sup_le (hsym.le_adjoint hd).1 T.deficiencyPlus_le_adjoint_domain)
      T.deficiencyMinus_le_adjoint_domain)
  obtain ⟨u₀, uPlus, uMinus, heq⟩ := exists_decomp_adjoint_domain hd hsym hcl ⟨u, hu⟩
  have heq' : u = (u₀ : H) + (uPlus : H) + (uMinus : H) := heq
  rw [heq']
  exact Submodule.add_mem_sup (Submodule.add_mem_sup u₀.2 uPlus.2) uMinus.2

/-- **von Neumann's first formula (unique decomposition).** Every vector `u ∈ T†.domain` of a
densely defined closed symmetric operator `T` decomposes uniquely as `u = u₀ + uPlus + uMinus` with
`u₀ ∈ T.domain`, `uPlus ∈ K_+(T)`, and `uMinus ∈ K_-(T)`. -/
theorem existsUnique_decomp_adjoint_domain {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hcl : T.IsClosed)
    (u : T†.domain) :
    ∃! p : T.domain × T.deficiencyPlus × T.deficiencyMinus,
      (u : H) = (p.1 : H) + (p.2.1 : H) + (p.2.2 : H) := by
  obtain ⟨u₀, uPlus, uMinus, heq⟩ := exists_decomp_adjoint_domain hd hsym hcl u
  refine ⟨⟨u₀, uPlus, uMinus⟩, heq, ?_⟩
  rintro ⟨v₀, vPlus, vMinus⟩ hv
  have hdiff : ((v₀ - u₀ : T.domain) : H) + ((vPlus - uPlus : T.deficiencyPlus) : H) +
      ((vMinus - uMinus : T.deficiencyMinus) : H) = 0 := by
    simp only [Submodule.coe_sub]
    calc (v₀ : H) - (u₀ : H) + ((vPlus : H) - (uPlus : H)) + ((vMinus : H) - (uMinus : H))
        = ((v₀ : H) + (vPlus : H) + (vMinus : H)) - ((u₀ : H) + (uPlus : H) + (uMinus : H)) := by
          abel
      _ = (u : H) - (u : H) := by rw [← hv, ← heq]
      _ = 0 := sub_self _
  obtain ⟨h0, h1, h2⟩ := decomp_eq_zero_of_sum_eq_zero hd hsym hdiff
  exact Prod.ext (sub_eq_zero.mp h0) (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))

/-- **Adjoint action in von Neumann's first formula.** If `u = u₀ + uPlus + uMinus` with
`u₀ ∈ T.domain`, `uPlus ∈ K_+(T)`, and `uMinus ∈ K_-(T)`, then
`T† u = T u₀ + i uPlus - i uMinus`. -/
theorem adjoint_apply_of_decomp {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    (u : T†.domain) (u₀ : T.domain) (uPlus : T.deficiencyPlus) (uMinus : T.deficiencyMinus)
    (heq : (u : H) = (u₀ : H) + (uPlus : H) + (uMinus : H)) :
    T† u = T u₀ + I • (uPlus : H) - I • (uMinus : H) := by
  let a : T†.domain := ⟨(u₀ : H), (hsym.le_adjoint hd).1 u₀.2⟩
  let b : T†.domain := ⟨(uPlus : H), T.deficiencyPlus_le_adjoint_domain uPlus.2⟩
  let c : T†.domain := ⟨(uMinus : H), T.deficiencyMinus_le_adjoint_domain uMinus.2⟩
  have hu : u = a + b + c := Subtype.ext heq
  have ha : T† a = T u₀ := ((hsym.le_adjoint hd).2 (x := u₀) (y := a) rfl).symm
  have hb : T† b = I • (uPlus : H) := by
    obtain ⟨_, h⟩ := (mem_deficiencyPlus_iff T _).mp uPlus.2
    exact h
  have hc : T† c = (-I) • (uMinus : H) := by
    obtain ⟨_, h⟩ := (mem_deficiencyMinus_iff T _).mp uMinus.2
    exact h
  rw [hu, map_add, map_add, ha, hb, hc, neg_smul, sub_eq_add_neg]

/-! ### Deficiency indices and the self-adjointness criterion -/

/-- The positive deficiency index `n_+(T) = dim_Hilb K_+(T)` as a cardinal, defined as the
Hilbert-space (orthonormal-basis) dimension of `K_+(T)`. -/
def deficiencyIndexPlus (T : H →ₗ.[ℂ] H) : Cardinal :=
  TauCeti.hilbertDim ℂ T.deficiencyPlus

/-- Definitional expansion of `LinearPMap.deficiencyIndexPlus`. -/
theorem deficiencyIndexPlus_def (T : H →ₗ.[ℂ] H) :
    T.deficiencyIndexPlus = TauCeti.hilbertDim ℂ T.deficiencyPlus := rfl

/-- The negative deficiency index `n_-(T) = dim_Hilb K_-(T)` as a cardinal, defined as the
Hilbert-space (orthonormal-basis) dimension of `K_-(T)`. -/
def deficiencyIndexMinus (T : H →ₗ.[ℂ] H) : Cardinal :=
  TauCeti.hilbertDim ℂ T.deficiencyMinus

/-- Definitional expansion of `LinearPMap.deficiencyIndexMinus`. -/
theorem deficiencyIndexMinus_def (T : H →ₗ.[ℂ] H) :
    T.deficiencyIndexMinus = TauCeti.hilbertDim ℂ T.deficiencyMinus := rfl

@[simp]
theorem deficiencyIndexPlus_eq_zero_iff (T : H →ₗ.[ℂ] H) :
    T.deficiencyIndexPlus = 0 ↔ T.deficiencyPlus = ⊥ :=
  Submodule.hilbertDim_eq_zero

@[simp]
theorem deficiencyIndexMinus_eq_zero_iff (T : H →ₗ.[ℂ] H) :
    T.deficiencyIndexMinus = 0 ↔ T.deficiencyMinus = ⊥ :=
  Submodule.hilbertDim_eq_zero

/-- The positive deficiency index is strictly less than `ℵ₀` iff `K_+(T)` is finite-dimensional. -/
theorem deficiencyIndexPlus_lt_aleph0_iff (T : H →ₗ.[ℂ] H) :
    T.deficiencyIndexPlus < Cardinal.aleph0 ↔ FiniteDimensional ℂ T.deficiencyPlus :=
  TauCeti.hilbertDim_lt_aleph0_iff

/-- The negative deficiency index is strictly less than `ℵ₀` iff `K_-(T)` is finite-dimensional. -/
theorem deficiencyIndexMinus_lt_aleph0_iff (T : H →ₗ.[ℂ] H) :
    T.deficiencyIndexMinus < Cardinal.aleph0 ↔ FiniteDimensional ℂ T.deficiencyMinus :=
  TauCeti.hilbertDim_lt_aleph0_iff

/-- When `K_+(T)` is finite-dimensional, `n_+(T) = Module.finrank ℂ K_+(T)`. -/
theorem deficiencyIndexPlus_eq_finrank (T : H →ₗ.[ℂ] H) [FiniteDimensional ℂ T.deficiencyPlus] :
    T.deficiencyIndexPlus = Module.finrank ℂ T.deficiencyPlus :=
  TauCeti.hilbertDim_eq_finrank

/-- When `K_-(T)` is finite-dimensional, `n_-(T) = Module.finrank ℂ K_-(T)`. -/
theorem deficiencyIndexMinus_eq_finrank (T : H →ₗ.[ℂ] H) [FiniteDimensional ℂ T.deficiencyMinus] :
    T.deficiencyIndexMinus = Module.finrank ℂ T.deficiencyMinus :=
  TauCeti.hilbertDim_eq_finrank

/-- **Unitary characterization of equal deficiency indices.** The positive and negative deficiency
indices agree if and only if the deficiency subspaces `K_+(T)` and `K_-(T)` are unitarily
isomorphic. -/
theorem deficiencyIndexPlus_eq_deficiencyIndexMinus_iff (T : H →ₗ.[ℂ] H) :
    T.deficiencyIndexPlus = T.deficiencyIndexMinus ↔
      Nonempty (T.deficiencyPlus ≃ₗᵢ[ℂ] T.deficiencyMinus) :=
  TauCeti.nonempty_linearIsometryEquiv_iff_hilbertDim_eq.symm

/-- **Deficiency-subspace criterion for self-adjointness.** A densely defined closed symmetric
operator `T` on a complex Hilbert space is self-adjoint if and only if both deficiency subspaces
vanish: `K_+(T) = ⊥ ∧ K_-(T) = ⊥`. -/
theorem isSelfAdjoint_iff_deficiency_eq_bot {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hcl : T.IsClosed) :
    IsSelfAdjoint T ↔ T.deficiencyPlus = ⊥ ∧ T.deficiencyMinus = ⊥ := by
  constructor
  · intro hT
    have heq : T† = T := isSelfAdjoint_def.mp hT
    have hle : T† ≤ T := le_of_eq heq
    constructor <;> rw [Submodule.eq_bot_iff] <;> intro u hu
    · obtain ⟨hu', hTu⟩ := (mem_deficiencyPlus_iff T _).mp hu
      have huT : u ∈ T.domain := hle.1 hu'
      have hTu' : T ⟨u, huT⟩ = I • u := by
        rw [← hle.2 (x := ⟨u, hu'⟩) (y := ⟨u, huT⟩) rfl, hTu]
      exact hsym.eq_zero_of_apply_eq_smul (by simp : Complex.I.im ≠ 0) hTu'
    · obtain ⟨hu', hTu⟩ := (mem_deficiencyMinus_iff T _).mp hu
      have huT : u ∈ T.domain := hle.1 hu'
      have hTu' : T ⟨u, huT⟩ = (-I) • u := by
        rw [← hle.2 (x := ⟨u, hu'⟩) (y := ⟨u, huT⟩) rfl, hTu]
      exact hsym.eq_zero_of_apply_eq_smul (by simp : (-Complex.I).im ≠ 0) hTu'
  · rintro ⟨hplus, hminus⟩
    have hdom : T†.domain = T.domain := by
      rw [adjoint_domain_eq_sup_deficiency hd hsym hcl, hplus, hminus, sup_bot_eq, sup_bot_eq]
    rw [isSelfAdjoint_def]
    exact (eq_of_le_of_domain_eq (hsym.le_adjoint hd) hdom.symm).symm

/-- **Deficiency-index criterion for self-adjointness.** A densely defined closed symmetric
operator `T` on a complex Hilbert space is self-adjoint if and only if `n_+(T) = 0 ∧ n_-(T) = 0`.
-/
theorem isSelfAdjoint_iff_deficiencyIndex_eq_zero {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hcl : T.IsClosed) :
    IsSelfAdjoint T ↔ T.deficiencyIndexPlus = 0 ∧ T.deficiencyIndexMinus = 0 := by
  rw [isSelfAdjoint_iff_deficiency_eq_bot hd hsym hcl, deficiencyIndexPlus_eq_zero_iff,
    deficiencyIndexMinus_eq_zero_iff]

end VonNeumannFirst

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- The zero operator on any complex Hilbert space has trivial positive deficiency subspace. -/
theorem deficiencyPlus_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : (0 : H →ₗ.[ℂ] H).deficiencyPlus = ⊥ :=
  ((isSelfAdjoint_iff_deficiency_eq_bot isSelfAdjoint_zero.dense_domain
    isSelfAdjoint_zero.isFormalAdjoint isSelfAdjoint_zero.isClosed).mp isSelfAdjoint_zero).1

/-- The zero operator on any complex Hilbert space has trivial negative deficiency subspace. -/
theorem deficiencyMinus_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : (0 : H →ₗ.[ℂ] H).deficiencyMinus = ⊥ :=
  ((isSelfAdjoint_iff_deficiency_eq_bot isSelfAdjoint_zero.dense_domain
    isSelfAdjoint_zero.isFormalAdjoint isSelfAdjoint_zero.isClosed).mp isSelfAdjoint_zero).2

/-- Positive witness on `EuclideanSpace ℂ (Fin 2)`: the zero operator is self-adjoint with
deficiency subspaces `⊥` and deficiency indices `(0, 0)`. -/
theorem exists_selfAdjoint_deficiency_eq_bot_euclideanSpace :
    ∃ T : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2),
      IsSelfAdjoint T ∧ T.deficiencyPlus = ⊥ ∧ T.deficiencyMinus = ⊥ ∧
        T.deficiencyIndexPlus = 0 ∧ T.deficiencyIndexMinus = 0 :=
  ⟨0, isSelfAdjoint_zero, deficiencyPlus_zero, deficiencyMinus_zero,
    (deficiencyIndexPlus_eq_zero_iff 0).mpr deficiencyPlus_zero,
    (deficiencyIndexMinus_eq_zero_iff 0).mpr deficiencyMinus_zero⟩

/-! #### Explicit `(2, 2)` closed symmetric operator on `ℓ²(ℕ)` -/

section L2Witness

private abbrev SeqHilbert : Type := lp (fun _ : ℕ ↦ ℂ) 2

private lemma summable_inv_nat_succ_sq : Summable (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ)) ^ 2) := by
  have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr h1).congr
    fun _ ↦ by simp

private def diagDom : Submodule ℂ SeqHilbert where
  carrier := {x : SeqHilbert | Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x n) 2}
  zero_mem' := by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (0 : SeqHilbert) n) 2
    simpa only [lp.coeFn_zero, Pi.zero_apply, mul_zero] using
      (zero_mem_ℓp' (E := fun _ : ℕ ↦ ℂ) (p := 2))
  add_mem' := fun {x y} hx hy ↦ by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (x + y) n) 2
    convert hx.add hy using 1; ext n; simp [mul_add]
  smul_mem' := fun c {x} hx ↦ by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (c • x) n) 2
    convert hx.const_smul c using 1
    ext n; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

private def diagOp : SeqHilbert →ₗ.[ℂ] SeqHilbert where
  domain := diagDom
  toFun :=
    { toFun := fun x ↦ ⟨fun n ↦ ((n + 1 : ℕ) : ℂ) * x.1 n, x.2⟩
      map_add' := fun x y ↦ lp.ext <| funext fun n ↦ by
        change ((n + 1 : ℕ) : ℂ) * (x.1 + y.1) n =
          ((n + 1 : ℕ) : ℂ) * x.1 n + ((n + 1 : ℕ) : ℂ) * y.1 n
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c x ↦ lp.ext <| funext fun n ↦ by
        change ((n + 1 : ℕ) : ℂ) * (c • x.1) n = c * (((n + 1 : ℕ) : ℂ) * x.1 n)
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }

private lemma diagOp_apply_coord (x : diagOp.domain) (n : ℕ) :
    diagOp x n = ((n + 1 : ℕ) : ℂ) * (x : SeqHilbert) n := rfl

private lemma diagOp_isFormalAdjoint : diagOp.IsFormalAdjoint diagOp := fun x y ↦ by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [diagOp_apply_coord, RCLike.inner_apply, map_mul, Complex.conj_natCast]; ring

private lemma diagOp_inv_exists (v : SeqHilbert) : ∃ x : diagOp.domain, diagOp x = v := by
  have hmem : Memℓp (fun n : ℕ ↦ (v n : ℂ) / ((n + 1 : ℕ) : ℂ)) 2 :=
    Memℓp.mono' (g := ⇑v) v.2 fun n ↦ by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  let x : SeqHilbert := ⟨fun n ↦ v n / ((n + 1 : ℕ) : ℂ), hmem⟩
  have hx_dom : x ∈ diagOp.domain := by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (v n / ((n + 1 : ℕ) : ℂ))) 2
    have hEq : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (v n / ((n + 1 : ℕ) : ℂ))) = ⇑v :=
      funext fun n ↦ mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    rw [hEq]; exact v.2
  exact ⟨⟨x, hx_dom⟩, lp.ext <| funext fun n ↦
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))⟩

private lemma diagOp_isSelfAdjoint : IsSelfAdjoint diagOp :=
  isSelfAdjoint_of_surjective_sub_smul diagOp_isFormalAdjoint (μ := 0) fun y ↦ by
    obtain ⟨x, hx⟩ := diagOp_inv_exists y
    exact ⟨x, by simpa only [RCLike.ofReal_zero, zero_smul, sub_zero] using hx⟩

private def w₀ : SeqHilbert :=
  ⟨fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℕ) : ℂ), by
    change Memℓp (fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℕ) : ℂ)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    exact summable_inv_nat_succ_sq.congr fun n ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_div, norm_one, Complex.norm_natCast]⟩

private def w₁ : SeqHilbert :=
  ⟨fun n : ℕ ↦ ((-1 : ℂ) ^ n) / ((n + 1 : ℕ) : ℂ), by
    change Memℓp (fun n : ℕ ↦ ((-1 : ℂ) ^ n) / ((n + 1 : ℕ) : ℂ)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    exact summable_inv_nat_succ_sq.congr fun n ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_div, norm_pow, norm_neg, norm_one,
        one_pow, Complex.norm_natCast]⟩

private lemma linComb_w_not_mem_diagDom {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) :
    a • w₀ + b • w₁ ∉ diagOp.domain := by
  intro hmem
  have htend : Filter.Tendsto (fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℂ) * (a • w₀ + b • w₁) n‖ ^ 2)
      Filter.atTop (nhds 0) :=
    (by simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp hmem :
      Summable _).tendsto_atTop_zero
  have heven : ∀ k : ℕ, ‖((2 * k + 1 : ℕ) : ℂ) * (a • w₀ + b • w₁) (2 * k)‖ ^ 2 =
      ‖a + b‖ ^ 2 := fun k ↦ by
    have hne : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h1 : (a • w₀ + b • w₁) (2 * k) =
        a * (1 / ((2 * k + 1 : ℕ) : ℂ)) + b * ((-1 : ℂ) ^ (2 * k) / ((2 * k + 1 : ℕ) : ℂ)) := rfl
    congr 1; congr 1; rw [h1, pow_mul, neg_one_sq, one_pow]; field_simp [hne]
  have hodd : ∀ k : ℕ, ‖((2 * k + 1 + 1 : ℕ) : ℂ) * (a • w₀ + b • w₁) (2 * k + 1)‖ ^ 2 =
      ‖a - b‖ ^ 2 := fun k ↦ by
    have hne : ((2 * k + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h1 : (a • w₀ + b • w₁) (2 * k + 1) =
        a * (1 / ((2 * k + 1 + 1 : ℕ) : ℂ)) +
          b * ((-1 : ℂ) ^ (2 * k + 1) / ((2 * k + 1 + 1 : ℕ) : ℂ)) := rfl
    congr 1; congr 1; rw [h1, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    field_simp [hne]; ring
  have hteven : Filter.Tendsto (fun _ : ℕ ↦ ‖a + b‖ ^ 2) Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
    simpa only [Function.comp_def, heven] using htend.comp hsub
  have htodd : Filter.Tendsto (fun _ : ℕ ↦ ‖a - b‖ ^ 2) Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
    simpa only [Function.comp_def, hodd] using htend.comp hsub
  have hab1 : a + b = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hteven))
  have hab2 : a - b = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds htodd))
  have ha0 : a = 0 :=
    (mul_eq_zero.mp (show (2 : ℂ) * a = 0 by linear_combination hab1 + hab2)).resolve_left
      (by norm_num)
  exact hab.elim (fun h ↦ h ha0) (fun h ↦ h (by linear_combination hab1 - ha0))

private def restrictedDom : Submodule ℂ SeqHilbert where
  carrier := {x : SeqHilbert | ∃ hx : x ∈ diagOp.domain,
    ⟪w₀, diagOp ⟨x, hx⟩⟫_ℂ = 0 ∧ ⟪w₁, diagOp ⟨x, hx⟩⟫_ℂ = 0}
  zero_mem' := ⟨diagOp.domain.zero_mem, by
    change ⟪w₀, diagOp (0 : diagOp.domain)⟫_ℂ = 0 ∧ ⟪w₁, diagOp (0 : diagOp.domain)⟫_ℂ = 0
    rw [map_zero, inner_zero_right, inner_zero_right]; exact ⟨rfl, rfl⟩⟩
  add_mem' := fun {x y} ⟨hx, hx0, hx1⟩ ⟨hy, hy0, hy1⟩ ↦
    ⟨diagOp.domain.add_mem hx hy,
      by change ⟪w₀, diagOp (⟨x, hx⟩ + ⟨y, hy⟩)⟫_ℂ = 0
         rw [map_add, inner_add_right, hx0, hy0, add_zero],
      by change ⟪w₁, diagOp (⟨x, hx⟩ + ⟨y, hy⟩)⟫_ℂ = 0
         rw [map_add, inner_add_right, hx1, hy1, add_zero]⟩
  smul_mem' := fun c {x} ⟨hx, hx0, hx1⟩ ↦
    ⟨diagOp.domain.smul_mem c hx,
      by change ⟪w₀, diagOp (c • ⟨x, hx⟩)⟫_ℂ = 0; rw [map_smul, inner_smul_right, hx0, mul_zero],
      by change ⟪w₁, diagOp (c • ⟨x, hx⟩)⟫_ℂ = 0; rw [map_smul, inner_smul_right, hx1, mul_zero]⟩

private def restrictedDiagOp : SeqHilbert →ₗ.[ℂ] SeqHilbert where
  domain := restrictedDom
  toFun :=
    { toFun := fun x ↦ diagOp ⟨(x : SeqHilbert), x.2.1⟩
      map_add' := fun x y ↦ by
        change diagOp (⟨(x : SeqHilbert), x.2.1⟩ + ⟨(y : SeqHilbert), y.2.1⟩) = _; rw [map_add]
      map_smul' := fun c x ↦ by
        change diagOp (c • ⟨(x : SeqHilbert), x.2.1⟩) = _; rw [map_smul, RingHom.id_apply] }

private lemma restrictedDiagOp_le : restrictedDiagOp ≤ diagOp :=
  ⟨fun _ hx ↦ hx.1, fun _ _ hxy ↦ congrArg diagOp (Subtype.ext hxy)⟩

private lemma restrictedDiagOp_isFormalAdjoint :
    restrictedDiagOp.IsFormalAdjoint restrictedDiagOp :=
  diagOp_isFormalAdjoint.mono restrictedDiagOp_le restrictedDiagOp_le

private lemma restrictedDiagOp_isClosed : restrictedDiagOp.IsClosed := by
  have hgraph : (restrictedDiagOp.graph : Set (SeqHilbert × SeqHilbert)) =
      (diagOp.graph : Set (SeqHilbert × SeqHilbert)) ∩
        ((fun p : SeqHilbert × SeqHilbert ↦ ⟪w₀, p.2⟫_ℂ) ⁻¹' {0}) ∩
        ((fun p : SeqHilbert × SeqHilbert ↦ ⟪w₁, p.2⟫_ℂ) ⁻¹' {0}) := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, mem_graph_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨u, hux, huy⟩ ↦ ⟨⟨⟨⟨(u : SeqHilbert), u.2.1⟩, hux, huy⟩, huy ▸ u.2.2.1⟩,
        huy ▸ u.2.2.2⟩,
      fun ⟨⟨⟨u, hux, huy⟩, h0⟩, h1⟩ ↦ ⟨⟨(u : SeqHilbert), u.2, huy.symm ▸ h0, huy.symm ▸ h1⟩,
        hux, huy⟩⟩
  rw [IsClosed, hgraph]
  refine (diagOp_isSelfAdjoint.isClosed.inter
    (isClosed_singleton.preimage (continuous_const.inner continuous_snd))).inter
    (isClosed_singleton.preimage (continuous_const.inner continuous_snd))

private lemma span_w_hasOrthogonalProjection :
    (Submodule.span ℂ ({w₀, w₁} : Set SeqHilbert)).HasOrthogonalProjection := by
  have _ : FiniteDimensional ℂ (Submodule.span ℂ ({w₀, w₁} : Set SeqHilbert)) :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  have hcl : _root_.IsClosed ((Submodule.span ℂ ({w₀, w₁} : Set SeqHilbert)) : Set SeqHilbert) :=
    Submodule.isClosed_of_finiteDimensional _
  let _ : CompleteSpace (Submodule.span ℂ ({w₀, w₁} : Set SeqHilbert)) := hcl.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

private lemma restrictedDiagOp_dense : Dense (restrictedDiagOp.domain : Set SeqHilbert) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨z, hz⟩ := diagOp_inv_exists y
  have hzw : (z : SeqHilbert) ∈ (Submodule.span ℂ ({w₀, w₁} : Set SeqHilbert))ᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    obtain ⟨x, hx⟩ := diagOp_inv_exists v
    have hv0 : ⟪w₀, diagOp x⟫_ℂ = 0 :=
      hx ▸ (Submodule.mem_orthogonal _ v).mp hv w₀ (Submodule.subset_span (by simp))
    have hv1 : ⟪w₁, diagOp x⟫_ℂ = 0 :=
      hx ▸ (Submodule.mem_orthogonal _ v).mp hv w₁ (Submodule.subset_span (by simp))
    have hyx : ⟪y, (x : SeqHilbert)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ y).mp hy (x : SeqHilbert) ⟨x.2, hv0, hv1⟩
    calc ⟪v, (z : SeqHilbert)⟫_ℂ = ⟪diagOp x, (z : SeqHilbert)⟫_ℂ := by rw [hx]
      _ = ⟪(x : SeqHilbert), diagOp z⟫_ℂ := diagOp_isFormalAdjoint x z
      _ = conj ⟪y, (x : SeqHilbert)⟫_ℂ := by rw [hz, ← inner_conj_symm]
      _ = 0 := by rw [hyx, _root_.map_zero]
  let _ := span_w_hasOrthogonalProjection
  rw [Submodule.orthogonal_orthogonal] at hzw
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hzw
  have ha0b0 : a = 0 ∧ b = 0 := by
    by_contra hne; push Not at hne
    exact linComb_w_not_mem_diagDom (by by_cases ha : a = 0; exacts [Or.inr (hne ha), Or.inl ha])
      (hab ▸ z.2)
  have hz0 : z = 0 := Subtype.ext (show (z : SeqHilbert) = 0 by
    rw [← hab, ha0b0.1, ha0b0.2, zero_smul, zero_smul, add_zero])
  rw [← hz, hz0, map_zero]

private lemma nat_succ_add_im_ne_zero (t : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.zero_re] at hre
  exact Nat.succ_ne_zero n (by exact_mod_cast hre)

private def defVec (t : ℝ) (w : SeqHilbert) : SeqHilbert :=
  ⟨fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * w n,
    Memℓp.mono' (g := ⇑w) w.2 fun n ↦ by
      rw [norm_mul, norm_div]
      have hre : (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I).re = ((n + 1 : ℕ) : ℝ) := by simp
      have hle : ‖((n + 1 : ℕ) : ℂ)‖ ≤ ‖((n + 1 : ℕ) : ℂ) - (t : ℂ) * I‖ := by
        rw [Complex.norm_natCast]
        exact (abs_of_nonneg (Nat.cast_nonneg _)).symm.trans_le
          (hre ▸ Complex.abs_re_le_norm _)
      have hpos : 0 < ‖((n + 1 : ℕ) : ℂ) - (t : ℂ) * I‖ :=
        lt_of_lt_of_le (by rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos n) hle
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right ((div_le_one hpos).mpr hle) (norm_nonneg _)⟩

private lemma defVec_apply (t : ℝ) (w : SeqHilbert) (n : ℕ) :
    defVec t w n = ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) * w n := rfl

private lemma defVec_add (t : ℝ) (u v : SeqHilbert) :
    defVec t (u + v) = defVec t u + defVec t v :=
  lp.ext <| funext fun n ↦ by simp only [defVec_apply, lp.coeFn_add, Pi.add_apply]; ring

private lemma defVec_smul (t : ℝ) (c : ℂ) (u : SeqHilbert) :
    defVec t (c • u) = c • defVec t u :=
  lp.ext <| funext fun n ↦ by
    simp only [defVec_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

private lemma defVec_injective (t : ℝ) : Function.Injective (defVec t) := fun u v huv ↦ by
  apply lp.ext; funext n
  have hn := congrArg (fun f : SeqHilbert ↦ f n) huv
  have hden : ((n + 1 : ℕ) : ℂ) - (t : ℂ) * I ≠ 0 := by
    have h := nat_succ_add_im_ne_zero (-t) n; push_cast at h; simpa [sub_eq_add_neg] using h
  exact mul_left_cancel₀ (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hden) hn

private lemma inner_defVec_smul_sub (t : ℝ) (w : SeqHilbert) (x : diagOp.domain) :
    ⟪defVec t w, conj ((t : ℂ) * I) • (x : SeqHilbert) - diagOp x⟫_ℂ = -⟪w, diagOp x⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have h1 : (conj ((t : ℂ) * I) • (x : SeqHilbert) - diagOp x) n =
      -(((n + 1 : ℕ) : ℂ) + (t : ℂ) * I) * (x : SeqHilbert) n := by
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      diagOp_apply_coord, _root_.map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have h2 : (starRingEnd ℂ) (defVec t w n) =
      ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) + (t : ℂ) * I) * (starRingEnd ℂ) (w n) := by
    have hconj_den : (starRingEnd ℂ) (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) =
        ((n + 1 : ℕ) : ℂ) + (t : ℂ) * I := by
      rw [_root_.map_sub, _root_.map_mul, Complex.conj_natCast, Complex.conj_ofReal,
        Complex.conj_I]; ring
    rw [defVec_apply, _root_.map_mul, _root_.map_div₀, Complex.conj_natCast, hconj_den]
  change (conj ((t : ℂ) * I) • (x : SeqHilbert) - diagOp x) n * (starRingEnd ℂ) (defVec t w n) =
    -(diagOp x n * (starRingEnd ℂ) (w n))
  rw [h1, h2, diagOp_apply_coord]
  have hne := nat_succ_add_im_ne_zero t n
  field_simp [hne]

private lemma defVec_eq_span_deficiency (t : ℝ) :
    restrictedDiagOp.deficiencySubspace ((t : ℂ) * I) =
      Submodule.span ℂ ({defVec t w₀, defVec t w₁} : Set SeqHilbert) := by
  ext u
  rw [deficiencySubspace_eq_range_orthogonal restrictedDiagOp_dense, Submodule.mem_orthogonal']
  constructor
  · intro hu
    have hw_mem : Memℓp (fun n : ℕ ↦ (1 - (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)) * u n) 2 :=
      Memℓp.mono' (g := fun n ↦ ((1 + |t| : ℝ) : ℂ) * u n)
        (u.2.const_smul ((1 + |t| : ℝ) : ℂ)) fun n ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity : 0 ≤ 1 + |t|)]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
          calc ‖(1 : ℂ) - (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)‖
              ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * I / ((n + 1 : ℕ) : ℂ)‖ := norm_sub_le _ _
            _ = 1 + |t| / ((n + 1 : ℕ) : ℝ) := by
                rw [norm_one, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  Complex.norm_I, mul_one, Complex.norm_natCast]
            _ ≤ 1 + |t| := add_le_add_right (div_le_self (abs_nonneg t) hge) 1
    let w : SeqHilbert := ⟨fun n ↦ (1 - (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)) * u n, hw_mem⟩
    have hdw : defVec t w = u := lp.ext <| funext fun n ↦ by
      change ((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) - (t : ℂ) * I) *
          ((1 - (t : ℂ) * I / ((n + 1 : ℕ) : ℂ)) * u n) = u n
      have hnum : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hdn : ((n + 1 : ℕ) : ℂ) - (t : ℂ) * I ≠ 0 := by
        have h := nat_succ_add_im_ne_zero (-t) n; push_cast at h; simpa [sub_eq_add_neg] using h
      field_simp [hnum, hdn]
    have hw_orth : w ∈ (Submodule.span ℂ ({w₀, w₁} : Set SeqHilbert))ᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      obtain ⟨x, hx⟩ := diagOp_inv_exists v
      have hx0 : ⟪w₀, diagOp x⟫_ℂ = 0 :=
        hx ▸ (Submodule.mem_orthogonal _ v).mp hv w₀ (Submodule.subset_span (by simp))
      have hx1 : ⟪w₁, diagOp x⟫_ℂ = 0 :=
        hx ▸ (Submodule.mem_orthogonal _ v).mp hv w₁ (Submodule.subset_span (by simp))
      let xr : restrictedDiagOp.domain := ⟨(x : SeqHilbert), x.2, hx0, hx1⟩
      have h0 : ⟪u, conj ((t : ℂ) * I) • (x : SeqHilbert) - diagOp x⟫_ℂ = 0 :=
        hu _ (LinearMap.mem_range.mpr ⟨xr, restrictedDiagOp.smulSub_apply (conj ((t : ℂ) * I)) xr⟩)
      rw [← hdw, inner_defVec_smul_sub t w x, neg_eq_zero] at h0
      rw [← hx, ← inner_conj_symm, h0, _root_.map_zero]
    let _ := span_w_hasOrthogonalProjection
    rw [Submodule.orthogonal_orthogonal] at hw_orth
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hw_orth
    exact Submodule.mem_span_pair.mpr
      ⟨a, b, by rw [← hdw, ← hab, defVec_add, defVec_smul, defVec_smul]⟩
  · intro hu y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hu
    rw [← hab, inner_add_left, inner_smul_left, inner_smul_left, smulSub_apply]
    have hx' : restrictedDiagOp x = diagOp ⟨(x : SeqHilbert), x.2.1⟩ := rfl
    rw [hx', inner_defVec_smul_sub t w₀ ⟨(x : SeqHilbert), x.2.1⟩,
      inner_defVec_smul_sub t w₁ ⟨(x : SeqHilbert), x.2.1⟩, x.2.2.1, x.2.2.2]
    simp

private lemma defVec_linearIndependent (t : ℝ) :
    LinearIndependent ℂ (![defVec t w₀, defVec t w₁] : Fin 2 → SeqHilbert) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : defVec t 0 = 0 := lp.ext <| funext fun _ ↦ by simp [defVec_apply]
  have hsum : g 0 • w₀ + g 1 • w₁ = 0 := defVec_injective t (by
    rw [h0, defVec_add, defVec_smul, defVec_smul]; simpa [Fin.sum_univ_two] using hg)
  have h01 : g 0 = 0 ∧ g 1 = 0 := by
    by_contra hne; push Not at hne
    exact linComb_w_not_mem_diagDom (by by_cases h : g 0 = 0; exacts [Or.inr (hne h), Or.inl h])
      (hsum ▸ diagOp.domain.zero_mem)
  intro i; fin_cases i
  · exact h01.1
  · exact h01.2

private lemma rank_deficiency_restrictedDiagOp (t : ℝ) :
    Module.rank ℂ (restrictedDiagOp.deficiencySubspace ((t : ℂ) * I)) = 2 := by
  rw [defVec_eq_span_deficiency t]
  have hrange : ({defVec t w₀, defVec t w₁} : Set SeqHilbert) =
      Set.range (![defVec t w₀, defVec t w₁] : Fin 2 → SeqHilbert) := by ext x; simp [or_comm]
  rw [hrange, rank_span (defVec_linearIndependent t),
    Cardinal.mk_range_eq _ (defVec_linearIndependent t).injective,
    Cardinal.mk_fintype, Fintype.card_fin]
  rfl

/-- Infinite-dimensional nontrivial witness on `ℓ²(ℕ)`: there exists a densely defined, closed,
symmetric, non-self-adjoint operator `T` on `ℓ²(ℕ)` with deficiency indices `(2, 2)`. -/
theorem exists_closedSymmetric_deficiencyIndex_two_l2 :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      Dense (T.domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      T.IsFormalAdjoint T ∧
      T.IsClosed ∧
      ¬ IsSelfAdjoint T ∧
      T.deficiencyIndexPlus = 2 ∧
      T.deficiencyIndexMinus = 2 := by
  have hplus : restrictedDiagOp.deficiencyIndexPlus = 2 := by
    have hr : Module.rank ℂ restrictedDiagOp.deficiencyPlus = 2 := by
      rw [deficiencyPlus_def, ← (by simp : ((1 : ℝ) : ℂ) * I = I)]
      exact rank_deficiency_restrictedDiagOp 1
    have _ : FiniteDimensional ℂ restrictedDiagOp.deficiencyPlus :=
      Module.rank_lt_aleph0_iff.mp (by rw [hr]; exact Cardinal.ofNat_lt_aleph0)
    rw [deficiencyIndexPlus_def, TauCeti.hilbertDim_eq_rank_of_finiteDimensional, hr]
  have hminus : restrictedDiagOp.deficiencyIndexMinus = 2 := by
    have hr : Module.rank ℂ restrictedDiagOp.deficiencyMinus = 2 := by
      rw [deficiencyMinus_def, ← (by simp : ((-1 : ℝ) : ℂ) * I = -I)]
      exact rank_deficiency_restrictedDiagOp (-1)
    have _ : FiniteDimensional ℂ restrictedDiagOp.deficiencyMinus :=
      Module.rank_lt_aleph0_iff.mp (by rw [hr]; exact Cardinal.ofNat_lt_aleph0)
    rw [deficiencyIndexMinus_def, TauCeti.hilbertDim_eq_rank_of_finiteDimensional, hr]
  have hnsa : ¬ IsSelfAdjoint restrictedDiagOp := by
    rw [isSelfAdjoint_iff_deficiencyIndex_eq_zero restrictedDiagOp_dense
      restrictedDiagOp_isFormalAdjoint restrictedDiagOp_isClosed, hplus]
    norm_num
  exact ⟨restrictedDiagOp, restrictedDiagOp_dense, restrictedDiagOp_isFormalAdjoint,
    restrictedDiagOp_isClosed, hnsa, hplus, hminus⟩

end L2Witness

end Witnesses

end LinearPMap

end
