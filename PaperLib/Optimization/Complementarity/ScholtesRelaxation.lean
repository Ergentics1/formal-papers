module

public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Positive-Linear Independence, MPECs, and Scholtes Global Relaxation

This module develops positive-linear independence, Mathematical Programs with Equilibrium
Constraints (MPECs), C-stationarity, MPEC-MFCQ, and the Scholtes global relaxation scheme under
standard Lean axioms:

1. **Positive-linear independence (`Complementarity.PositiveLinearIndependent`)**: Motzkin–Farkas
   primal-dual characterization `positiveLinearIndependent_iff_exists_pos_apply` on `StrongDual ℝ E`
   in arbitrary real seminormed spaces, Hilbert-space inner-product and gradient characterizations,
   and exact equivalence with `Optimization.NonlinearProgram.HasMFCQ` for inequality-only programs.
2. **MPECs, complementarity index sets, C-stationarity, and MPEC-MFCQ (`Complementarity.MPEC`)**:
   feasibility equivalences (minimum and dot-product formulations plus bridge to
   `Complementarity.IsNCPSolution`), the partition into `indexG`, `indexH`, and `indexGH`,
   Clarke stationarity (`MPEC.IsCStationary`), the tightened nonlinear program
   (`MPEC.tightenedNLP`), and MPEC-MFCQ (`MPEC.HasMPECMFCQ`) with linear-independence,
   tightened-NLP `HasMFCQ`, and gradient characterizations.
3. **Scholtes global relaxation (`MPEC.scholtesNLP`)**: embedding an MPEC as a family of
   inequality-constrained nonlinear programs parameterized by `t : ℝ`, with feasibility and
   product-constraint Fréchet derivative formulas.
4. **Affine MPEC convergence and local regularity (Scholtes; Hoheisel–Kanzow–Schwartz)**:
   closedness of finitely generated pointed cones (`isClosed_pointedCone_of_fg`), local persistence
   of `HasMFCQ` for `P.scholtesNLP t` under `P.HasMPECMFCQ`
   (`MPEC.exists_nhds_hasMFCQ_scholtesNLP_of_hasMPECMFCQ`), and C-stationarity of limit points of
   relaxed KKT sequences (`MPEC.isCStationary_of_tendsto_isKKTPoint_scholtesNLP`).
5. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: biactive affine MPEC satisfying MPEC-MFCQ,
   C-stationarity, and local relaxed MFCQ; failure of MPEC-MFCQ for opposing active constraints;
   biactive affine MPEC with positively linearly independent active derivatives yet failing
   MPEC-MFCQ; and a feasible biactive point satisfying MPEC-MFCQ while failing C-stationarity.
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace

namespace Complementarity

private lemma sum_subtype_eq_sum_of_support {M ι : Type*} [AddCommMonoid M] [Module ℝ M]
    [Fintype ι] (S : Set ι) [Fintype {i : ι // i ∈ S}] (c : ι → ℝ) (v : ι → M)
    (hsupp : ∀ i, i ∉ S → c i = 0) :
    (∑ i : {i : ι // i ∈ S}, c i.1 • v i.1) = ∑ i : ι, c i • v i := by
  classical
  rw [← Finset.sum_image (f := fun i ↦ c i • v i) (g := Subtype.val)
    (fun _ _ _ _ h ↦ Subtype.ext h)]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
    have hnot : i ∉ S := fun hS ↦ hi (Finset.mem_image.2 ⟨⟨i, hS⟩, Finset.mem_univ _, rfl⟩)
    rw [hsupp i hnot, zero_smul]

/-! ### 1. Positive-Linear Independence and Motzkin–Farkas Duality -/

section PositiveLinearIndependence

/-- A finite family of vectors `v : ι → E` is **positively linearly independent** if no nontrivial
nonnegative real linear combination vanishes. -/
def PositiveLinearIndependent {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    (v : ι → E) : Prop :=
  ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → (∑ i, c i • v i = 0) → ∀ i, c i = 0

/-- Definitional unfolding of `Complementarity.PositiveLinearIndependent`. -/
theorem positiveLinearIndependent_def {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    (v : ι → E) :
    PositiveLinearIndependent v =
      (∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → (∑ i, c i • v i = 0) → ∀ i, c i = 0) :=
  rfl

/-- Logical equivalence unfolding `Complementarity.PositiveLinearIndependent`. -/
@[simp, grind =]
theorem positiveLinearIndependent_iff {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    (v : ι → E) :
    PositiveLinearIndependent v ↔
      ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → (∑ i, c i • v i = 0) → ∀ i, c i = 0 :=
  Iff.rfl

/-- Failure of positive-linear independence is witnessed by nonnegative coefficients with at least
one strictly positive entry whose weighted sum vanishes. -/
theorem not_positiveLinearIndependent_iff {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    {v : ι → E} :
    ¬ PositiveLinearIndependent v ↔
      ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∃ i, 0 < c i) ∧ ∑ i, c i • v i = 0 := by
  rw [positiveLinearIndependent_iff]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, ⟨i, hi⟩, hsum⟩ hpli ↦ hi.ne' (hpli c hc hsum i)⟩
  push Not at h
  rcases h with ⟨c, hc, hsum, i, hi⟩
  exact ⟨c, hc, ⟨i, lt_of_le_of_ne (hc i) (Ne.symm hi)⟩, hsum⟩

/-- Precomposition with an injective index map preserves positive-linear independence. -/
theorem PositiveLinearIndependent.comp {E ι κ : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype ι] [Fintype κ] {v : ι → E} (hv : PositiveLinearIndependent v)
    (e : κ → ι) (he : Function.Injective e) :
    PositiveLinearIndependent (v ∘ e) := by
  classical
  intro c hc hsum k
  let c' : ι → ℝ := fun i ↦ if h : ∃ j : κ, e j = i then c h.choose else 0
  have hc'_apply : ∀ j : κ, c' (e j) = c j := fun j ↦ by
    have hex : ∃ j' : κ, e j' = e j := ⟨j, rfl⟩
    simp only [c', hex, dite_true]
    exact congr_arg c (he hex.choose_spec)
  have hc'_nn : ∀ i : ι, 0 ≤ c' i := fun i ↦ by
    dsimp only [c']; split_ifs with h
    · exact hc h.choose
    · exact le_rfl
  have hsum' : ∑ i : ι, c' i • v i = 0 := by
    have hsub : ∑ i : ι, c' i • v i = ∑ i ∈ Finset.univ.image e, c' i • v i := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      have hnot : ¬ ∃ j : κ, e j = i := fun ⟨j, hj⟩ ↦
        hi (Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩)
      simp only [c', hnot, dite_false, zero_smul]
    rw [hsub, Finset.sum_image fun _ _ _ _ h ↦ he h]
    simpa [hc'_apply, Function.comp_def] using hsum
  have h0 := hv c' hc'_nn hsum' (e k)
  rwa [hc'_apply] at h0

/-- Existence of a direction on which every functional `f i` is strictly positive implies
positive-linear independence of `f`. -/
theorem positiveLinearIndependent_of_exists_pos_apply {E ι : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] {f : ι → StrongDual ℝ E}
    (hd : ∃ d : E, ∀ i, 0 < f i d) : PositiveLinearIndependent f := by
  rcases hd with ⟨d, hd⟩
  intro c hc hsum i
  have heval : ∑ j : ι, c j * f j d = 0 := by
    simpa [FunLike.coe_sum, Finset.sum_apply] using congr_arg (fun L : StrongDual ℝ E ↦ L d) hsum
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    fun j _ ↦ mul_nonneg (hc j) (hd j).le).1 heval i (Finset.mem_univ i)
  exact (mul_eq_zero.1 hterm).resolve_right (hd i).ne'

/-- **Motzkin–Farkas equivalence on `StrongDual ℝ E`**: a finite family of continuous linear
functionals on any real seminormed space is positively linearly independent iff there exists a
direction `d : E` on which every functional is strictly positive. -/
theorem positiveLinearIndependent_iff_exists_pos_apply {E ι : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] (f : ι → StrongDual ℝ E) :
    PositiveLinearIndependent f ↔ ∃ d : E, ∀ i, 0 < f i d := by
  classical
  refine ⟨fun hf ↦ ?_, positiveLinearIndependent_of_exists_pos_apply⟩
  have hstep : ∀ k : ι, ∃ d : E, (∀ i, 0 ≤ f i d) ∧ 0 < f k d := fun k ↦ by
    by_contra hnone
    push Not at hnone
    obtain ⟨c, hc_nn, hcsum⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg f (-f k)
      fun d hd ↦ by simpa using hnone d hd
    let c' : ι → ℝ := fun i ↦ c i + if i = k then 1 else 0
    have hc'_nn : ∀ i, 0 ≤ c' i := fun i ↦ by dsimp only [c']; split_ifs <;> linarith [hc_nn i]
    have hsum' : ∑ i : ι, c' i • f i = 0 := by
      have hsplit : ∑ i : ι, c' i • f i =
          (∑ i : ι, c i • f i) + ∑ i : ι, (if i = k then (1 : ℝ) else 0) • f i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ add_smul _ _ _
      rw [hsplit, hcsum, Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp
    have hk0 := hf c' hc'_nn hsum' k
    simp only [c', ite_true] at hk0
    linarith [hc_nn k]
  choose d hd_nn hd_pos using hstep
  refine ⟨∑ k : ι, d k, fun i ↦ ?_⟩
  rw [map_sum]
  exact lt_of_lt_of_le (hd_pos i) (Finset.single_le_sum (fun k _ ↦ hd_nn k i) (Finset.mem_univ i))

/-- Inner-product Motzkin–Farkas characterization of positive-linear independence on a complete
real inner product space. -/
theorem positiveLinearIndependent_iff_exists_pos_inner {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] (v : ι → E) :
    PositiveLinearIndependent v ↔ ∃ d : E, ∀ i, 0 < ⟪v i, d⟫_ℝ := by
  have hiff : PositiveLinearIndependent v ↔
      PositiveLinearIndependent (fun i ↦ InnerProductSpace.toDual ℝ E (v i)) := by
    refine ⟨fun hv c hc hsum ↦ hv c hc ?_, fun hev c hc hsum ↦ hev c hc ?_⟩
    · apply (InnerProductSpace.toDual ℝ E).injective
      simpa [map_sum, map_smul, map_zero] using hsum
    · rw [← map_zero (InnerProductSpace.toDual ℝ E), ← hsum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hiff, positiveLinearIndependent_iff_exists_pos_apply]
  exact exists_congr fun d ↦ forall_congr' fun i ↦ by
    rw [InnerProductSpace.toDual_apply_apply]

/-- Gradient characterization of positive-linear independence for Fréchet derivatives on a
complete real inner product space. -/
theorem positiveLinearIndependent_iff_gradient {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
    (f : ι → E → ℝ) (x : E) :
    PositiveLinearIndependent (fun i ↦ fderiv ℝ (f i) x) ↔
      PositiveLinearIndependent (fun i ↦ ∇ (f i) x) := by
  rw [positiveLinearIndependent_iff_exists_pos_apply,
    positiveLinearIndependent_iff_exists_pos_inner]
  exact exists_congr fun d ↦ forall_congr' fun i ↦ by simp

/-- Subtype positive-linear independence characterization of `NonlinearProgram.HasMFCQ` for
inequality-only nonlinear programs. -/
theorem hasMFCQ_empty_iff_positiveLinearIndependent_subtype {E ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Optimization.NonlinearProgram E Empty ιIneq) (x : E)
    [Fintype {j : ιIneq // j ∈ P.activeSet x}] :
    P.HasMFCQ x ↔
      PositiveLinearIndependent
        (fun j : {j : ιIneq // j ∈ P.activeSet x} ↦ fderiv ℝ (P.ineqCon j.1) x) := by
  rw [P.hasMFCQ_iff, positiveLinearIndependent_iff_exists_pos_apply]
  exact ⟨fun ⟨_, d, _, hd⟩ ↦ ⟨d, fun j ↦ hd j.1 j.2⟩,
    fun ⟨d, hd⟩ ↦ ⟨linearIndependent_empty_type, d, fun i ↦ Empty.elim i, fun j hj ↦ hd ⟨j, hj⟩⟩⟩

/-- Multiplier-sum positive-linear independence characterization of `NonlinearProgram.HasMFCQ`
for inequality-only nonlinear programs. -/
theorem hasMFCQ_empty_iff_positiveLinearIndependent {E ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιIneq]
    (P : Optimization.NonlinearProgram E Empty ιIneq) (x : E) :
    P.HasMFCQ x ↔
      ∀ lam : ιIneq → ℝ, (∀ j, 0 ≤ lam j) → (∀ j, j ∉ P.activeSet x → lam j = 0) →
        (∑ j, lam j • fderiv ℝ (P.ineqCon j) x = 0) → ∀ j, lam j = 0 := by
  classical
  rw [hasMFCQ_empty_iff_positiveLinearIndependent_subtype, positiveLinearIndependent_iff]
  constructor
  · intro hpli lam hnn hsupp hsum j
    have hsumA : ∑ a : {j : ιIneq // j ∈ P.activeSet x},
        lam a.1 • fderiv ℝ (P.ineqCon a.1) x = 0 := by
      rw [sum_subtype_eq_sum_of_support _ lam (fun k ↦ fderiv ℝ (P.ineqCon k) x) hsupp]
      exact hsum
    have hzeroA := hpli (fun a ↦ lam a.1) (fun a ↦ hnn a.1) hsumA
    by_cases hj : j ∈ P.activeSet x
    · exact hzeroA ⟨j, hj⟩
    · exact hsupp j hj
  · intro hall c hc hsum a
    let lam : ιIneq → ℝ := fun j ↦ if h : j ∈ P.activeSet x then c ⟨j, h⟩ else 0
    have hnn : ∀ j, 0 ≤ lam j := fun j ↦ by
      dsimp only [lam]; split_ifs with h
      · exact hc ⟨j, h⟩
      · exact le_rfl
    have hsupp : ∀ j, j ∉ P.activeSet x → lam j = 0 := fun j hj ↦ by
      simp only [lam, hj, dite_false]
    have hsumI : ∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x = 0 := by
      rw [← sum_subtype_eq_sum_of_support _ lam (fun k ↦ fderiv ℝ (P.ineqCon k) x) hsupp]
      convert hsum using 2 with b
      dsimp only [lam]; split_ifs with h
      · rfl
      · exact absurd b.2 h
    have h0 := hall lam hnn hsupp hsumI a.1
    dsimp only [lam] at h0; split_ifs at h0 with h
    · exact h0
    · exact absurd a.2 h

/-- Every finitely generated pointed cone in a finite-dimensional real normed space is closed. -/
theorem isClosed_pointedCone_of_fg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {C : PointedCone ℝ V} (hC : C.FG) :
    IsClosed (C : Set V) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨f, hf_nn, hfx⟩ := hC.exists_cone_dual_nonneg_and_lt_zero hx
  have hmem : {y : V | f y < 0} ∈ 𝓝 x :=
    (isOpen_lt f.continuous_of_finiteDimensional continuous_const).mem_nhds hfx
  exact Filter.mem_of_superset hmem fun y hy hyC ↦ not_lt_of_ge (hf_nn y hyC) hy

end PositiveLinearIndependence

end Complementarity

namespace LinearIndependent

/-- Every linearly independent finite family over `ℝ` is positively linearly independent. -/
theorem positiveLinearIndependent {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {v : ι → E} (hv : LinearIndependent ℝ v) :
    Complementarity.PositiveLinearIndependent v :=
  fun c _ hsum ↦ Fintype.linearIndependent_iff.1 hv c hsum

end LinearIndependent

namespace Complementarity

/-! ### 2. Mathematical Programs with Equilibrium Constraints (MPEC) -/

/-- A mathematical program with equilibrium constraints (MPEC) over `E` with objective `obj` and
complementarity constraint pairs `0 ≤ compG i x ⊥ compH i x ≥ 0` (`i : ι`). -/
@[ext]
structure MPEC (E ι : Type*) where
  /-- Objective function to be minimized. -/
  obj : E → ℝ
  /-- First family of complementarity constraint functions (`0 ≤ compG i x`). -/
  compG : ι → E → ℝ
  /-- Second family of complementarity constraint functions (`0 ≤ compH i x`). -/
  compH : ι → E → ℝ

namespace MPEC

section Basic
variable {E ι : Type*}

/-- Feasibility predicate for an MPEC: for every `i`, `0 ≤ compG i x`, `0 ≤ compH i x`, and
`compG i x * compH i x = 0`. -/
def IsFeasible (P : MPEC E ι) (x : E) : Prop :=
  ∀ i, 0 ≤ P.compG i x ∧ 0 ≤ P.compH i x ∧ P.compG i x * P.compH i x = 0

/-- Definitional unfolding of `Complementarity.MPEC.IsFeasible`. -/
theorem isFeasible_def (P : MPEC E ι) (x : E) :
    P.IsFeasible x =
      (∀ i, 0 ≤ P.compG i x ∧ 0 ≤ P.compH i x ∧ P.compG i x * P.compH i x = 0) :=
  rfl

/-- Logical equivalence unfolding `Complementarity.MPEC.IsFeasible`. -/
@[simp, grind =]
theorem isFeasible_iff (P : MPEC E ι) (x : E) :
    P.IsFeasible x ↔
      ∀ i, 0 ≤ P.compG i x ∧ 0 ≤ P.compH i x ∧ P.compG i x * P.compH i x = 0 :=
  Iff.rfl

/-- The feasible set `{x | P.IsFeasible x}` of `P`. -/
def feasibleSet (P : MPEC E ι) : Set E := {x | P.IsFeasible x}

/-- Definitional unfolding of `Complementarity.MPEC.feasibleSet`. -/
theorem feasibleSet_def (P : MPEC E ι) : P.feasibleSet = {x | P.IsFeasible x} := rfl

/-- Membership characterization of `Complementarity.MPEC.feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff (P : MPEC E ι) {x : E} : x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- Minimum-function characterization of MPEC feasibility: `0 ≤ G_i, 0 ≤ H_i, G_i H_i = 0` iff
`min (G_i x) (H_i x) = 0` for all `i`. -/
theorem isFeasible_iff_min_eq_zero (P : MPEC E ι) (x : E) :
    P.IsFeasible x ↔ ∀ i, min (P.compG i x) (P.compH i x) = 0 := by
  refine forall_congr' fun i ↦ ⟨fun ⟨hG, hH, hmul⟩ ↦ ?_, fun hmin ↦ ?_⟩
  · rcases mul_eq_zero.1 hmul with hG0 | hH0
    · rw [hG0, min_eq_left hH]
    · rw [hH0, min_eq_right hG]
  · refine ⟨le_trans (le_of_eq hmin.symm) (min_le_left _ _),
      le_trans (le_of_eq hmin.symm) (min_le_right _ _), ?_⟩
    rcases min_choice (P.compG i x) (P.compH i x) with h | h
    · rw [← h, hmin, zero_mul]
    · rw [← h, hmin, mul_zero]

/-- Dot-product characterization of MPEC feasibility over a finite index type. -/
theorem isFeasible_iff_dotProduct [Fintype ι] (P : MPEC E ι) (x : E) :
    P.IsFeasible x ↔
      (∀ i, 0 ≤ P.compG i x) ∧ (∀ i, 0 ≤ P.compH i x) ∧
        (fun i ↦ P.compG i x) ⬝ᵥ (fun i ↦ P.compH i x) = 0 := by
  refine ⟨fun hx ↦ ⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2.1,
      Finset.sum_eq_zero fun i _ ↦ (hx i).2.2⟩,
    fun ⟨hG, hH, hdot⟩ i ↦ ⟨hG i, hH i,
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hG j) (hH j)).1
        hdot i (Finset.mem_univ i)⟩⟩

/-- Bridge to `Complementarity.IsNCPSolution`: when `compG i x = f x i` and `compH i x = x i`,
MPEC feasibility coincides with solving `NCP(f)`. -/
theorem isFeasible_iff_isNCPSolution (P : MPEC (ι → ℝ) ι) (f : (ι → ℝ) → (ι → ℝ))
    (hG : ∀ i x, P.compG i x = f x i) (hH : ∀ i x, P.compH i x = x i) (x : ι → ℝ) :
    P.IsFeasible x ↔ IsNCPSolution f x := by
  simp only [isFeasible_iff, isNCPSolution_iff, hG, hH]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).2.1, fun i ↦ (h i).1, fun i ↦ by rw [mul_comm]; exact (h i).2.2⟩,
    fun ⟨hx, hfx, hmul⟩ i ↦ ⟨hfx i, hx i, by rw [mul_comm]; exact hmul i⟩⟩

/-- Indices strictly active in `compG` at `x`: `compG i x = 0` and `0 < compH i x`. -/
def indexG (P : MPEC E ι) (x : E) : Set ι := {i | P.compG i x = 0 ∧ 0 < P.compH i x}

/-- Definitional unfolding of `Complementarity.MPEC.indexG`. -/
theorem indexG_def (P : MPEC E ι) (x : E) :
    P.indexG x = {i | P.compG i x = 0 ∧ 0 < P.compH i x} := rfl

/-- Membership characterization of `Complementarity.MPEC.indexG`. -/
@[simp, grind =] theorem mem_indexG_iff (P : MPEC E ι) {x : E} {i : ι} :
    i ∈ P.indexG x ↔ P.compG i x = 0 ∧ 0 < P.compH i x := Iff.rfl

/-- Indices strictly active in `compH` at `x`: `0 < compG i x` and `compH i x = 0`. -/
def indexH (P : MPEC E ι) (x : E) : Set ι := {i | 0 < P.compG i x ∧ P.compH i x = 0}

/-- Definitional unfolding of `Complementarity.MPEC.indexH`. -/
theorem indexH_def (P : MPEC E ι) (x : E) :
    P.indexH x = {i | 0 < P.compG i x ∧ P.compH i x = 0} := rfl

/-- Membership characterization of `Complementarity.MPEC.indexH`. -/
@[simp, grind =] theorem mem_indexH_iff (P : MPEC E ι) {x : E} {i : ι} :
    i ∈ P.indexH x ↔ 0 < P.compG i x ∧ P.compH i x = 0 := Iff.rfl

/-- Biactive (degenerate) indices at `x`: `compG i x = 0` and `compH i x = 0`. -/
def indexGH (P : MPEC E ι) (x : E) : Set ι := {i | P.compG i x = 0 ∧ P.compH i x = 0}

/-- Definitional unfolding of `Complementarity.MPEC.indexGH`. -/
theorem indexGH_def (P : MPEC E ι) (x : E) :
    P.indexGH x = {i | P.compG i x = 0 ∧ P.compH i x = 0} := rfl

/-- Membership characterization of `Complementarity.MPEC.indexGH`. -/
@[simp, grind =] theorem mem_indexGH_iff (P : MPEC E ι) {x : E} {i : ι} :
    i ∈ P.indexGH x ↔ P.compG i x = 0 ∧ P.compH i x = 0 := Iff.rfl

/-- `P.indexG x` and `P.indexH x` are disjoint. -/
theorem disjoint_indexG_indexH (P : MPEC E ι) (x : E) : Disjoint (P.indexG x) (P.indexH x) :=
  Set.disjoint_left.2 fun _ hG hH ↦ hH.1.ne' hG.1

/-- `P.indexG x` and `P.indexGH x` are disjoint. -/
theorem disjoint_indexG_indexGH (P : MPEC E ι) (x : E) : Disjoint (P.indexG x) (P.indexGH x) :=
  Set.disjoint_left.2 fun _ hG hGH ↦ hG.2.ne' hGH.2

/-- `P.indexH x` and `P.indexGH x` are disjoint. -/
theorem disjoint_indexH_indexGH (P : MPEC E ι) (x : E) : Disjoint (P.indexH x) (P.indexGH x) :=
  Set.disjoint_left.2 fun _ hH hGH ↦ hH.1.ne' hGH.1

/-- Trichotomy of complementarity indices at a feasible point `x`. -/
theorem mem_index_trichotomy {P : MPEC E ι} {x : E} (hx : P.IsFeasible x) (i : ι) :
    i ∈ P.indexG x ∨ i ∈ P.indexH x ∨ i ∈ P.indexGH x := by
  obtain ⟨hG, hH, hmul⟩ := hx i
  rcases hG.eq_or_lt with hG0 | hGpos
  · rcases hH.eq_or_lt with hH0 | hHpos
    · exact Or.inr (Or.inr ⟨hG0.symm, hH0.symm⟩)
    · exact Or.inl ⟨hG0.symm, hHpos⟩
  · exact Or.inr (Or.inl ⟨hGpos, (mul_eq_zero.1 hmul).resolve_left hGpos.ne'⟩)

/-- At a feasible point `x`, `indexG x`, `indexH x`, and `indexGH x` partition `Set.univ`. -/
theorem indexG_union_indexH_union_indexGH {P : MPEC E ι} {x : E} (hx : P.IsFeasible x) :
    P.indexG x ∪ P.indexH x ∪ P.indexGH x = Set.univ := by
  ext i; simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases mem_index_trichotomy hx i with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- At a feasible point `x`, `i ∈ indexG x ∪ indexGH x` iff `P.compG i x = 0`. -/
theorem mem_indexG_union_indexGH_iff {P : MPEC E ι} {x : E} (hx : P.IsFeasible x) {i : ι} :
    i ∈ P.indexG x ∪ P.indexGH x ↔ P.compG i x = 0 := by
  refine ⟨fun h ↦ h.elim And.left And.left, fun hG0 ↦ ?_⟩
  rcases (hx i).2.1.eq_or_lt with hH0 | hHpos
  · exact Or.inr ⟨hG0, hH0.symm⟩
  · exact Or.inl ⟨hG0, hHpos⟩

/-- At a feasible point `x`, `i ∈ indexH x ∪ indexGH x` iff `P.compH i x = 0`. -/
theorem mem_indexH_union_indexGH_iff {P : MPEC E ι} {x : E} (hx : P.IsFeasible x) {i : ι} :
    i ∈ P.indexH x ∪ P.indexGH x ↔ P.compH i x = 0 := by
  refine ⟨fun h ↦ h.elim And.right And.right, fun hH0 ↦ ?_⟩
  rcases (hx i).1.eq_or_lt with hG0 | hGpos
  · exact Or.inr ⟨hG0.symm, hH0⟩
  · exact Or.inl ⟨hGpos, hH0⟩

end Basic

section StationarityAndMPECMFCQ
variable {E ι : Type*}

/-- **Clarke stationarity (C-stationarity)** of an MPEC at `x`: `x` is feasible and there exist
multipliers `(γ, ν)` such that the MPEC Lagrangian Fréchet derivative vanishes, `γ` vanishes on
`indexH x`, `ν` vanishes on `indexG x`, and `0 ≤ γ i * ν i` on the biactive set `indexGH x`. -/
def IsCStationary [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (P : MPEC E ι) (x : E) : Prop :=
  P.IsFeasible x ∧
    ∃ (γ ν : ι → ℝ),
      fderiv ℝ P.obj x - (∑ i, γ i • fderiv ℝ (P.compG i) x) -
        (∑ i, ν i • fderiv ℝ (P.compH i) x) = 0 ∧
      (∀ i ∈ P.indexH x, γ i = 0) ∧
      (∀ i ∈ P.indexG x, ν i = 0) ∧
      (∀ i ∈ P.indexGH x, 0 ≤ γ i * ν i)

/-- Definitional unfolding of `Complementarity.MPEC.IsCStationary`. -/
theorem isCStationary_def [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (P : MPEC E ι) (x : E) :
    P.IsCStationary x =
      (P.IsFeasible x ∧
        ∃ (γ ν : ι → ℝ),
          fderiv ℝ P.obj x - (∑ i, γ i • fderiv ℝ (P.compG i) x) -
            (∑ i, ν i • fderiv ℝ (P.compH i) x) = 0 ∧
          (∀ i ∈ P.indexH x, γ i = 0) ∧
          (∀ i ∈ P.indexG x, ν i = 0) ∧
          (∀ i ∈ P.indexGH x, 0 ≤ γ i * ν i)) :=
  rfl

/-- Logical equivalence unfolding `Complementarity.MPEC.IsCStationary`. -/
@[simp, grind =]
theorem isCStationary_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (P : MPEC E ι) (x : E) :
    P.IsCStationary x ↔
      P.IsFeasible x ∧
        ∃ (γ ν : ι → ℝ),
          fderiv ℝ P.obj x - (∑ i, γ i • fderiv ℝ (P.compG i) x) -
            (∑ i, ν i • fderiv ℝ (P.compH i) x) = 0 ∧
          (∀ i ∈ P.indexH x, γ i = 0) ∧
          (∀ i ∈ P.indexG x, ν i = 0) ∧
          (∀ i ∈ P.indexGH x, 0 ≤ γ i * ν i) :=
  Iff.rfl

/-- Equivalent gradient formulation of `MPEC.IsCStationary` on a complete real inner product
space. -/
theorem isCStationary_iff_gradient [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Fintype ι] (P : MPEC E ι) (x : E) :
    P.IsCStationary x ↔
      P.IsFeasible x ∧
        ∃ (γ ν : ι → ℝ),
          ∇ P.obj x - (∑ i, γ i • ∇ (P.compG i) x) -
            (∑ i, ν i • ∇ (P.compH i) x) = 0 ∧
          (∀ i ∈ P.indexH x, γ i = 0) ∧
          (∀ i ∈ P.indexG x, ν i = 0) ∧
          (∀ i ∈ P.indexGH x, 0 ≤ γ i * ν i) := by
  rw [isCStationary_iff]
  refine and_congr_right fun _ ↦ exists_congr fun γ ↦ exists_congr fun ν ↦
    and_congr_left fun _ ↦ ?_
  have hmap : InnerProductSpace.toDual ℝ E
      (∇ P.obj x - (∑ i, γ i • ∇ (P.compG i) x) - (∑ i, ν i • ∇ (P.compH i) x)) =
      fderiv ℝ P.obj x - (∑ i, γ i • fderiv ℝ (P.compG i) x) -
        (∑ i, ν i • fderiv ℝ (P.compH i) x) := by simp [map_sub, map_sum, map_smul]
  rw [← hmap, map_eq_zero_iff _ (InnerProductSpace.toDual ℝ E).injective]

/-- The **tightened nonlinear program** `TNLP(x)` associated with `P : MPEC E ι` at `x`:
active complementarity constraints (`compG` on `indexG x ∪ indexGH x` and `compH` on
`indexH x ∪ indexGH x`) are treated as equalities, while the remaining nonnegativity constraints
(`compG` on `indexH x` and `compH` on `indexG x`) remain inequalities. -/
def tightenedNLP (P : MPEC E ι) (x : E) :
    Optimization.NonlinearProgram E
      ({i : ι // i ∈ P.indexG x ∪ P.indexGH x} ⊕ {i : ι // i ∈ P.indexH x ∪ P.indexGH x})
      ({i : ι // i ∈ P.indexH x} ⊕ {i : ι // i ∈ P.indexG x}) where
  obj := P.obj
  eqCon := Sum.elim (fun i ↦ P.compG i.1) (fun i ↦ P.compH i.1)
  ineqCon := Sum.elim (fun i ↦ P.compG i.1) (fun i ↦ P.compH i.1)

/-- Definitional unfolding of `Complementarity.MPEC.tightenedNLP`. -/
theorem tightenedNLP_def (P : MPEC E ι) (x : E) :
    P.tightenedNLP x =
      { obj := P.obj
        eqCon := Sum.elim (fun i ↦ P.compG i.1) (fun i ↦ P.compH i.1)
        ineqCon := Sum.elim (fun i ↦ P.compG i.1) (fun i ↦ P.compH i.1) } :=
  rfl

/-- **MPEC-MFCQ** at `x` (standard MFCQ of the tightened nonlinear program `P.tightenedNLP x`):
`x` is feasible and the Fréchet derivatives of the active complementarity constraints
(`compG` on `indexG x ∪ indexGH x` and `compH` on `indexH x ∪ indexGH x`), treated as equality
constraints, are linearly independent over `ℝ`. -/
def HasMPECMFCQ [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (P : MPEC E ι) (x : E) : Prop :=
  P.IsFeasible x ∧
    ∀ (δ β : ι → ℝ),
      (∀ i, i ∉ P.indexG x ∪ P.indexGH x → δ i = 0) →
      (∀ i, i ∉ P.indexH x ∪ P.indexGH x → β i = 0) →
      (∑ i, δ i • fderiv ℝ (P.compG i) x) + (∑ i, β i • fderiv ℝ (P.compH i) x) = 0 →
      (∀ i, δ i = 0) ∧ (∀ i, β i = 0)

/-- Definitional unfolding of `Complementarity.MPEC.HasMPECMFCQ`. -/
theorem hasMPECMFCQ_def [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (P : MPEC E ι) (x : E) :
    P.HasMPECMFCQ x =
      (P.IsFeasible x ∧
        ∀ (δ β : ι → ℝ),
          (∀ i, i ∉ P.indexG x ∪ P.indexGH x → δ i = 0) →
          (∀ i, i ∉ P.indexH x ∪ P.indexGH x → β i = 0) →
          (∑ i, δ i • fderiv ℝ (P.compG i) x) + (∑ i, β i • fderiv ℝ (P.compH i) x) = 0 →
          (∀ i, δ i = 0) ∧ (∀ i, β i = 0)) :=
  rfl

/-- Logical equivalence unfolding `Complementarity.MPEC.HasMPECMFCQ`. -/
@[simp, grind =]
theorem hasMPECMFCQ_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (P : MPEC E ι) (x : E) :
    P.HasMPECMFCQ x ↔
      P.IsFeasible x ∧
        ∀ (δ β : ι → ℝ),
          (∀ i, i ∉ P.indexG x ∪ P.indexGH x → δ i = 0) →
          (∀ i, i ∉ P.indexH x ∪ P.indexGH x → β i = 0) →
          (∑ i, δ i • fderiv ℝ (P.compG i) x) + (∑ i, β i • fderiv ℝ (P.compH i) x) = 0 →
          (∀ i, δ i = 0) ∧ (∀ i, β i = 0) :=
  Iff.rfl

/-- Subtype `LinearIndependent` characterization of `MPEC.HasMPECMFCQ`. -/
theorem hasMPECMFCQ_iff_linearIndependent
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] (P : MPEC E ι) (x : E) :
    P.HasMPECMFCQ x ↔
      P.IsFeasible x ∧
        LinearIndependent ℝ
          (Sum.elim
            (fun i : {i : ι // i ∈ P.indexG x ∪ P.indexGH x} ↦ fderiv ℝ (P.compG i.1) x)
            (fun i : {i : ι // i ∈ P.indexH x ∪ P.indexGH x} ↦ fderiv ℝ (P.compH i.1) x)) := by
  classical
  rw [hasMPECMFCQ_iff, Fintype.linearIndependent_iff]
  refine and_congr_right fun _ ↦ ⟨fun hall c hsum ↦ ?_, fun hli δ β hδs hβs hsum ↦ ?_⟩
  · let δ : ι → ℝ := fun i ↦ if h : i ∈ P.indexG x ∪ P.indexGH x then c (Sum.inl ⟨i, h⟩) else 0
    let β : ι → ℝ := fun i ↦ if h : i ∈ P.indexH x ∪ P.indexGH x then c (Sum.inr ⟨i, h⟩) else 0
    have hδs : ∀ i, i ∉ P.indexG x ∪ P.indexGH x → δ i = 0 := fun i hi ↦ by
      simp only [δ, hi, dite_false]
    have hβs : ∀ i, i ∉ P.indexH x ∪ P.indexGH x → β i = 0 := fun i hi ↦ by
      simp only [β, hi, dite_false]
    have hsum' : (∑ i, δ i • fderiv ℝ (P.compG i) x) +
        (∑ i, β i • fderiv ℝ (P.compH i) x) = 0 := by
      rw [← sum_subtype_eq_sum_of_support _ δ (fun k ↦ fderiv ℝ (P.compG k) x) hδs,
        ← sum_subtype_eq_sum_of_support _ β (fun k ↦ fderiv ℝ (P.compH k) x) hβs]
      rw [Fintype.sum_sum_type] at hsum
      convert hsum using 2
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [δ]; split_ifs with h
        · rfl
        · exact absurd a.2 h
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp only [β]; split_ifs with h
        · rfl
        · exact absurd b.2 h
    obtain ⟨hδ0, hβ0⟩ := hall δ β hδs hβs hsum'
    rintro (a | b)
    · have ha := hδ0 a.1; dsimp only [δ] at ha; split_ifs at ha with h
      · exact ha
      · exact absurd a.2 h
    · have hb := hβ0 b.1; dsimp only [β] at hb; split_ifs at hb with h
      · exact hb
      · exact absurd b.2 h
  · let c := Sum.elim (fun a : {i : ι // i ∈ P.indexG x ∪ P.indexGH x} ↦ δ a.1)
      (fun b : {i : ι // i ∈ P.indexH x ∪ P.indexGH x} ↦ β b.1)
    have hsum' : ∑ k, c k • Sum.elim
        (fun i : {i : ι // i ∈ P.indexG x ∪ P.indexGH x} ↦ fderiv ℝ (P.compG i.1) x)
        (fun i : {i : ι // i ∈ P.indexH x ∪ P.indexGH x} ↦ fderiv ℝ (P.compH i.1) x) k = 0 := by
      rw [Fintype.sum_sum_type]; simp only [c, Sum.elim_inl, Sum.elim_inr]
      rwa [sum_subtype_eq_sum_of_support _ δ (fun k ↦ fderiv ℝ (P.compG k) x) hδs,
        sum_subtype_eq_sum_of_support _ β (fun k ↦ fderiv ℝ (P.compH k) x) hβs]
    have hc0 := hli c hsum'
    exact ⟨fun i ↦ if hi : i ∈ P.indexG x ∪ P.indexGH x then hc0 (Sum.inl ⟨i, hi⟩) else hδs i hi,
      fun i ↦ if hi : i ∈ P.indexH x ∪ P.indexGH x then hc0 (Sum.inr ⟨i, hi⟩) else hβs i hi⟩

/-- Tightened-NLP characterization of `MPEC.HasMPECMFCQ`: `P.HasMPECMFCQ x` holds iff `x` is
feasible for `P` and `P.tightenedNLP x` satisfies standard `NonlinearProgram.HasMFCQ` at `x`. -/
theorem hasMPECMFCQ_iff_hasMFCQ_tightenedNLP
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] (P : MPEC E ι) (x : E) :
    P.HasMPECMFCQ x ↔ P.IsFeasible x ∧ (P.tightenedNLP x).HasMFCQ x := by
  rw [hasMPECMFCQ_iff_linearIndependent, Optimization.NonlinearProgram.hasMFCQ_iff]
  have heq : (fun i ↦ fderiv ℝ ((P.tightenedNLP x).eqCon i) x) =
      Sum.elim
        (fun i : {i : ι // i ∈ P.indexG x ∪ P.indexGH x} ↦ fderiv ℝ (P.compG i.1) x)
        (fun i : {i : ι // i ∈ P.indexH x ∪ P.indexGH x} ↦ fderiv ℝ (P.compH i.1) x) := by
    funext k; cases k <;> rfl
  rw [heq]
  refine and_congr_right fun _ ↦
    ⟨fun hli ↦ ⟨hli, 0, fun _ ↦ map_zero _, fun j hj ↦ ?_⟩, And.left⟩
  rcases j with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact absurd hj hi.1.ne'
  · exact absurd hj hi.2.ne'

/-- `MPEC.HasMPECMFCQ` implies positive-linear independence of the active complementarity
constraint Fréchet derivatives. -/
theorem HasMPECMFCQ.positiveLinearIndependent
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] {P : MPEC E ι} {x : E}
    [Fintype {i : ι // i ∈ P.indexG x ∪ P.indexGH x}]
    [Fintype {i : ι // i ∈ P.indexH x ∪ P.indexGH x}]
    (hmfcq : P.HasMPECMFCQ x) :
    PositiveLinearIndependent
      (Sum.elim
        (fun i : {i : ι // i ∈ P.indexG x ∪ P.indexGH x} ↦ fderiv ℝ (P.compG i.1) x)
        (fun i : {i : ι // i ∈ P.indexH x ∪ P.indexGH x} ↦ fderiv ℝ (P.compH i.1) x)) :=
  ((P.hasMPECMFCQ_iff_linearIndependent x).1 hmfcq).2.positiveLinearIndependent

/-- Equivalent gradient formulation of `MPEC.HasMPECMFCQ` on a complete real inner product space. -/
theorem hasMPECMFCQ_iff_gradient [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ι] (P : MPEC E ι) (x : E) :
    P.HasMPECMFCQ x ↔
      P.IsFeasible x ∧
        ∀ (δ β : ι → ℝ),
          (∀ i, i ∉ P.indexG x ∪ P.indexGH x → δ i = 0) →
          (∀ i, i ∉ P.indexH x ∪ P.indexGH x → β i = 0) →
          (∑ i, δ i • ∇ (P.compG i) x) + (∑ i, β i • ∇ (P.compH i) x) = 0 →
          (∀ i, δ i = 0) ∧ (∀ i, β i = 0) := by
  rw [hasMPECMFCQ_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun δ ↦ forall_congr' fun β ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_left ?_
  have hmap : InnerProductSpace.toDual ℝ E
      ((∑ i, δ i • ∇ (P.compG i) x) + (∑ i, β i • ∇ (P.compH i) x)) =
      (∑ i, δ i • fderiv ℝ (P.compG i) x) + (∑ i, β i • fderiv ℝ (P.compH i) x) := by
    simp [map_add, map_sum, map_smul]
  rw [← hmap, map_eq_zero_iff _ (InnerProductSpace.toDual ℝ E).injective]

end StationarityAndMPECMFCQ

/-! ### 3. Scholtes Global Relaxation NLP -/

section ScholtesNLP
variable {E ι : Type*}

/-- The **Scholtes global relaxation** nonlinear program associated with `P : MPEC E ι` at
relaxation parameter `t : ℝ`, replacing `G_i(x) H_i(x) = 0` by `t - G_i(x) H_i(x) ≥ 0`. -/
def scholtesNLP (P : MPEC E ι) (t : ℝ) : Optimization.NonlinearProgram E Empty (ι ⊕ ι ⊕ ι) where
  obj := P.obj
  eqCon := Empty.elim
  ineqCon := Sum.elim P.compG (Sum.elim P.compH (fun i x ↦ t - P.compG i x * P.compH i x))

/-- Definitional unfolding of `Complementarity.MPEC.scholtesNLP`. -/
theorem scholtesNLP_def (P : MPEC E ι) (t : ℝ) :
    P.scholtesNLP t =
      { obj := P.obj
        eqCon := Empty.elim
        ineqCon := Sum.elim P.compG
          (Sum.elim P.compH (fun i x ↦ t - P.compG i x * P.compH i x)) } := rfl

/-- Objective of `P.scholtesNLP t`. -/
@[simp, grind =] theorem scholtesNLP_obj (P : MPEC E ι) (t : ℝ) :
    (P.scholtesNLP t).obj = P.obj := rfl

/-- Equality constraints of `P.scholtesNLP t` (empty family). -/
@[simp, grind =] theorem scholtesNLP_eqCon (P : MPEC E ι) (t : ℝ) :
    (P.scholtesNLP t).eqCon = Empty.elim := rfl

/-- First block of inequality constraints of `P.scholtesNLP t` (`P.compG`). -/
@[simp, grind =] theorem scholtesNLP_ineqCon_inl (P : MPEC E ι) (t : ℝ) (i : ι) :
    (P.scholtesNLP t).ineqCon (Sum.inl i) = P.compG i := rfl

/-- Second block of inequality constraints of `P.scholtesNLP t` (`P.compH`). -/
@[simp, grind =] theorem scholtesNLP_ineqCon_inr_inl (P : MPEC E ι) (t : ℝ) (i : ι) :
    (P.scholtesNLP t).ineqCon (Sum.inr (Sum.inl i)) = P.compH i := rfl

/-- Third block of inequality constraints of `P.scholtesNLP t` (`t - compG * compH`). -/
@[simp, grind =] theorem scholtesNLP_ineqCon_inr_inr (P : MPEC E ι) (t : ℝ) (i : ι) :
    (P.scholtesNLP t).ineqCon (Sum.inr (Sum.inr i)) = fun x ↦ t - P.compG i x * P.compH i x := rfl

/-- Feasibility characterization of the Scholtes relaxation `P.scholtesNLP t`. -/
theorem isFeasible_scholtesNLP_iff (P : MPEC E ι) (t : ℝ) (x : E) :
    (P.scholtesNLP t).IsFeasible x ↔
      ∀ i, 0 ≤ P.compG i x ∧ 0 ≤ P.compH i x ∧ P.compG i x * P.compH i x ≤ t := by
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  refine ⟨fun ⟨_, hineq⟩ i ↦ ⟨hineq (Sum.inl i), hineq (Sum.inr (Sum.inl i)),
      sub_nonneg.1 (hineq (Sum.inr (Sum.inr i)))⟩,
    fun h ↦ ⟨fun i ↦ Empty.elim i, fun j ↦ ?_⟩⟩
  rcases j with i | i | i
  · exact (h i).1
  · exact (h i).2.1
  · exact sub_nonneg.2 (h i).2.2

/-- At `t = 0`, feasibility of the Scholtes relaxation coincides with MPEC feasibility. -/
theorem isFeasible_scholtesNLP_zero_iff (P : MPEC E ι) (x : E) :
    (P.scholtesNLP 0).IsFeasible x ↔ P.IsFeasible x := by
  rw [isFeasible_scholtesNLP_iff, isFeasible_iff]
  exact forall_congr' fun i ↦ and_congr_right fun hG ↦ and_congr_right fun hH ↦
    ⟨fun hle ↦ le_antisymm hle (mul_nonneg hG hH), fun heq ↦ heq.le⟩

/-- Fréchet derivative rule (`HasFDerivAt`) for the relaxed product constraint
`y ↦ t - P.compG i y * P.compH i y`. -/
theorem hasFDerivAt_scholtesNLP_prod [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ι) (t : ℝ) (i : ι) {x : E} {g' h' : StrongDual ℝ E}
    (hG : HasFDerivAt (P.compG i) g' x) (hH : HasFDerivAt (P.compH i) h' x) :
    HasFDerivAt (fun y ↦ t - P.compG i y * P.compH i y)
      (-(P.compH i x • g' + P.compG i x • h')) x := by
  have hmul : HasFDerivAt (fun y ↦ P.compG i y * P.compH i y)
      (P.compH i x • g' + P.compG i x • h') x := by
    simpa [add_comm] using hG.fun_mul hH
  simpa using (hasFDerivAt_const t x).fun_sub hmul

/-- Explicit `fderiv` formula for the relaxed product constraint
`y ↦ t - P.compG i y * P.compH i y`. -/
theorem fderiv_scholtesNLP_prod [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ι) (t : ℝ) (i : ι) {x : E}
    (hG : DifferentiableAt ℝ (P.compG i) x) (hH : DifferentiableAt ℝ (P.compH i) x) :
    fderiv ℝ (fun y ↦ t - P.compG i y * P.compH i y) x =
      -(P.compH i x • fderiv ℝ (P.compG i) x + P.compG i x • fderiv ℝ (P.compH i) x) :=
  (P.hasFDerivAt_scholtesNLP_prod t i hG.hasFDerivAt hH.hasFDerivAt).fderiv

end ScholtesNLP

/-! ### 4. Affine MPECs and Scholtes Global Relaxation Theorems -/

section AffineScholtes
variable {E ι : Type*}

/-- An MPEC is **affine** if its objective and all complementarity constraint functions are
continuous affine functionals (`x ↦ L x + a` with `L : StrongDual ℝ E`). -/
def IsAffine [SeminormedAddCommGroup E] [NormedSpace ℝ E] (P : MPEC E ι) : Prop :=
  (∃ (c : StrongDual ℝ E) (c₀ : ℝ), P.obj = fun x ↦ c x + c₀) ∧
  (∀ i, ∃ (p : StrongDual ℝ E) (a : ℝ), P.compG i = fun x ↦ p x + a) ∧
  (∀ i, ∃ (q : StrongDual ℝ E) (b : ℝ), P.compH i = fun x ↦ q x + b)

/-- Definitional unfolding of `Complementarity.MPEC.IsAffine`. -/
theorem isAffine_def [SeminormedAddCommGroup E] [NormedSpace ℝ E] (P : MPEC E ι) :
    P.IsAffine =
      ((∃ (c : StrongDual ℝ E) (c₀ : ℝ), P.obj = fun x ↦ c x + c₀) ∧
       (∀ i, ∃ (p : StrongDual ℝ E) (a : ℝ), P.compG i = fun x ↦ p x + a) ∧
       (∀ i, ∃ (q : StrongDual ℝ E) (b : ℝ), P.compH i = fun x ↦ q x + b)) := rfl

/-- Logical equivalence unfolding `Complementarity.MPEC.IsAffine`. -/
@[simp, grind =] theorem isAffine_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ι) :
    P.IsAffine ↔
      (∃ (c : StrongDual ℝ E) (c₀ : ℝ), P.obj = fun x ↦ c x + c₀) ∧
      (∀ i, ∃ (p : StrongDual ℝ E) (a : ℝ), P.compG i = fun x ↦ p x + a) ∧
      (∀ i, ∃ (q : StrongDual ℝ E) (b : ℝ), P.compH i = fun x ↦ q x + b) := Iff.rfl

private lemma hasFDerivAt_affine [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ E) (a : ℝ) (x : E) : HasFDerivAt (fun y ↦ L y + a) L x :=
  L.hasFDerivAt.add_const a

/-- The objective of an affine MPEC is Fréchet differentiable everywhere. -/
theorem IsAffine.differentiableAt_obj [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (x : E) : DifferentiableAt ℝ P.obj x :=
  let ⟨c, c₀, hc⟩ := hAff.1; hc ▸ (hasFDerivAt_affine c c₀ x).differentiableAt

/-- Each `compG i` of an affine MPEC is Fréchet differentiable everywhere. -/
theorem IsAffine.differentiableAt_compG [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (i : ι) (x : E) : DifferentiableAt ℝ (P.compG i) x :=
  let ⟨p, a, hp⟩ := hAff.2.1 i; hp ▸ (hasFDerivAt_affine p a x).differentiableAt

/-- Each `compH i` of an affine MPEC is Fréchet differentiable everywhere. -/
theorem IsAffine.differentiableAt_compH [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (i : ι) (x : E) : DifferentiableAt ℝ (P.compH i) x :=
  let ⟨q, b, hq⟩ := hAff.2.2 i; hq ▸ (hasFDerivAt_affine q b x).differentiableAt

/-- The objective of an affine MPEC is continuous. -/
theorem IsAffine.continuous_obj [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) : Continuous P.obj :=
  let ⟨c, _, hc⟩ := hAff.1; hc ▸ c.continuous.add continuous_const

/-- Each `compG i` of an affine MPEC is continuous. -/
theorem IsAffine.continuous_compG [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (i : ι) : Continuous (P.compG i) :=
  let ⟨p, _, hp⟩ := hAff.2.1 i; hp ▸ p.continuous.add continuous_const

/-- Each `compH i` of an affine MPEC is continuous. -/
theorem IsAffine.continuous_compH [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (i : ι) : Continuous (P.compH i) :=
  let ⟨q, _, hq⟩ := hAff.2.2 i; hq ▸ q.continuous.add continuous_const

/-- The Fréchet derivative of the objective of an affine MPEC is constant. -/
theorem IsAffine.fderiv_obj_const [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (x y : E) : fderiv ℝ P.obj x = fderiv ℝ P.obj y := by
  obtain ⟨c, c₀, hc⟩ := hAff.1
  rw [hc, (hasFDerivAt_affine c c₀ x).fderiv, (hasFDerivAt_affine c c₀ y).fderiv]

/-- The Fréchet derivative of `compG i` of an affine MPEC is constant. -/
theorem IsAffine.fderiv_compG_const [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (i : ι) (x y : E) :
    fderiv ℝ (P.compG i) x = fderiv ℝ (P.compG i) y := by
  obtain ⟨p, a, hp⟩ := hAff.2.1 i
  rw [hp, (hasFDerivAt_affine p a x).fderiv, (hasFDerivAt_affine p a y).fderiv]

/-- The Fréchet derivative of `compH i` of an affine MPEC is constant. -/
theorem IsAffine.fderiv_compH_const [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (i : ι) (x y : E) :
    fderiv ℝ (P.compH i) x = fderiv ℝ (P.compH i) y := by
  obtain ⟨q, b, hq⟩ := hAff.2.2 i
  rw [hq, (hasFDerivAt_affine q b x).fderiv, (hasFDerivAt_affine q b y).fderiv]

/-- Exact affine increment formula for `P.obj`. -/
theorem IsAffine.fderiv_obj_sub [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (x y z : E) :
    fderiv ℝ P.obj x (y - z) = P.obj y - P.obj z := by
  obtain ⟨c, c₀, hc⟩ := hAff.1; rw [hc, (hasFDerivAt_affine c c₀ x).fderiv, map_sub]; ring

/-- Exact affine increment formula for `P.compG i`. -/
theorem IsAffine.fderiv_compG_sub [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (i : ι) (x y z : E) :
    fderiv ℝ (P.compG i) x (y - z) = P.compG i y - P.compG i z := by
  obtain ⟨p, a, hp⟩ := hAff.2.1 i; rw [hp, (hasFDerivAt_affine p a x).fderiv, map_sub]; ring

/-- Exact affine increment formula for `P.compH i`. -/
theorem IsAffine.fderiv_compH_sub [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (i : ι) (x y z : E) :
    fderiv ℝ (P.compH i) x (y - z) = P.compH i y - P.compH i z := by
  obtain ⟨q, b, hq⟩ := hAff.2.2 i; rw [hq, (hasFDerivAt_affine q b x).fderiv, map_sub]; ring

private lemma eventually_two_thirds_nhds [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {P : MPEC E ι} (hAff : P.IsAffine) (v : E) :
    ∀ᶠ y in 𝓝 v,
      (∀ i, 0 < P.compG i v → (2 / 3 : ℝ) * P.compG i v < P.compG i y) ∧
      (∀ i, 0 < P.compH i v → (2 / 3 : ℝ) * P.compH i v < P.compH i y) := by
  have hNG : ∀ᶠ y in 𝓝 v, ∀ i, 0 < P.compG i v → (2 / 3 : ℝ) * P.compG i v < P.compG i y :=
    Filter.eventually_all.2 fun i ↦ if hpos : 0 < P.compG i v then
      ((hAff.continuous_compG i).continuousAt.eventually
        (Ioi_mem_nhds (by linarith : (2 / 3 : ℝ) * P.compG i v < P.compG i v))).mono fun _ hy _ ↦ hy
    else Eventually.of_forall fun _ h ↦ absurd h hpos
  have hNH : ∀ᶠ y in 𝓝 v, ∀ i, 0 < P.compH i v → (2 / 3 : ℝ) * P.compH i v < P.compH i y :=
    Filter.eventually_all.2 fun i ↦ if hpos : 0 < P.compH i v then
      ((hAff.continuous_compH i).continuousAt.eventually
        (Ioi_mem_nhds (by linarith : (2 / 3 : ℝ) * P.compH i v < P.compH i v))).mono fun _ hy _ ↦ hy
    else Eventually.of_forall fun _ h ↦ absurd h hpos
  exact hNG.and hNH

private lemma scholtes_pairing_ge_half {P : MPEC E ι} {v y : E} {t : ℝ} {i : ι}
    (hv : P.IsFeasible v) (ht : 0 < t)
    (hNG : 0 < P.compG i v → (2 / 3 : ℝ) * P.compG i v < P.compG i y)
    (hNH : 0 < P.compH i v → (2 / 3 : ℝ) * P.compH i v < P.compH i y)
    (hGy : 0 ≤ P.compG i y) (hHy : 0 ≤ P.compH i y)
    (hprod : P.compG i y * P.compH i y = t) :
    (1 / 2 : ℝ) * t ≤
      P.compH i y * (P.compG i y - P.compG i v) + P.compG i y * (P.compH i y - P.compH i v) := by
  have hGy_pos : 0 < P.compG i y := lt_of_le_of_ne hGy fun h0 ↦ by
    rw [← h0, zero_mul] at hprod; linarith
  have hHy_pos : 0 < P.compH i y := lt_of_le_of_ne hHy fun h0 ↦ by
    rw [← h0, mul_zero] at hprod; linarith
  rcases mem_index_trichotomy hv i with hG | hH | hGH
  · have := hNH hG.2; rw [hG.1, sub_zero]; nlinarith
  · have := hNG hH.1; rw [hH.2, sub_zero]; nlinarith
  · rw [hGH.1, hGH.2, sub_zero, sub_zero]; nlinarith

private lemma scholtes_eta_term_ge_half {P : MPEC E ι} {v y : E} {t η : ℝ} {i : ι}
    (hv : P.IsFeasible v) (ht : 0 < t)
    (hNG : 0 < P.compG i v → (2 / 3 : ℝ) * P.compG i v < P.compG i y)
    (hNH : 0 < P.compH i v → (2 / 3 : ℝ) * P.compH i v < P.compH i y)
    (hyFeas : (P.scholtesNLP t).IsFeasible y) (hη_nn : 0 ≤ η)
    (hη_act : t - P.compG i y * P.compH i y ≠ 0 → η = 0) :
    (1 / 2 : ℝ) * (η * t) ≤
      η * (P.compH i y * (P.compG i y - P.compG i v) +
        P.compG i y * (P.compH i y - P.compH i v)) := by
  rcases hη_nn.eq_or_lt with hη0 | hηpos
  · rw [← hη0]; simp
  · have hact : P.compG i y * P.compH i y = t :=
      (sub_eq_zero.1 <| by_contra fun hne ↦ hηpos.ne' (hη_act hne)).symm
    have hf := (P.isFeasible_scholtesNLP_iff t y).1 hyFeas i
    have hmul := mul_le_mul_of_nonneg_left
      (scholtes_pairing_ge_half hv ht hNG hNH hf.1 hf.2.1 hact) hηpos.le
    linarith

/-- **Local persistence of MFCQ for the Scholtes relaxation**: for an affine MPEC satisfying
MPEC-MFCQ at `v`, there exist a neighborhood `N ∈ 𝓝 v` and `tBar > 0` such that the Scholtes
relaxation `P.scholtesNLP t` satisfies `HasMFCQ` at every feasible point `y ∈ N` for every
`t ∈ (0, tBar)`. -/
theorem exists_nhds_hasMFCQ_scholtesNLP_of_hasMPECMFCQ
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {P : MPEC E ι} (hAff : P.IsAffine) {v : E} (hmfcq : P.HasMPECMFCQ v) :
    ∃ N ∈ 𝓝 v, ∃ tBar : ℝ, 0 < tBar ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) tBar, ∀ y ∈ N,
        (P.scholtesNLP t).IsFeasible y → (P.scholtesNLP t).HasMFCQ y := by
  let N : Set E :=
    {y | (∀ i, 0 < P.compG i v → (2 / 3 : ℝ) * P.compG i v < P.compG i y) ∧
         (∀ i, 0 < P.compH i v → (2 / 3 : ℝ) * P.compH i v < P.compH i y)}
  refine ⟨N, eventually_two_thirds_nhds hAff v, 1, one_pos, fun t ht y hyN hyFeas ↦ ?_⟩
  rw [hasMFCQ_empty_iff_positiveLinearIndependent]
  intro lam hlam_nn hlam_act hsum
  let lamG : ι → ℝ := fun i ↦ lam (Sum.inl i)
  let lamH : ι → ℝ := fun i ↦ lam (Sum.inr (Sum.inl i))
  let η : ι → ℝ := fun i ↦ lam (Sum.inr (Sum.inr i))
  have hsum_exp :
      (∑ i : ι, lamG i • fderiv ℝ (P.compG i) y) + (∑ i : ι, lamH i • fderiv ℝ (P.compH i) y) +
      (∑ i : ι, η i • (-(P.compH i y • fderiv ℝ (P.compG i) y +
        P.compG i y • fderiv ℝ (P.compH i) y))) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum
    simpa only [scholtesNLP_ineqCon_inl, scholtesNLP_ineqCon_inr_inl,
      scholtesNLP_ineqCon_inr_inr, P.fderiv_scholtesNLP_prod t _ (hAff.differentiableAt_compG _ y)
        (hAff.differentiableAt_compH _ y), add_assoc, lamG, lamH, η] using hsum
  have hlamG_supp : ∀ i, i ∉ P.indexG v ∪ P.indexGH v → lamG i = 0 := fun i hi ↦ by
    have hGpos : 0 < P.compG i v := lt_of_le_of_ne (hmfcq.1 i).1 fun h0 ↦
      hi ((P.mem_indexG_union_indexGH_iff hmfcq.1).2 h0.symm)
    exact hlam_act (Sum.inl i) (by simp [(lt_trans (by positivity) (hyN.1 i hGpos)).ne'])
  have hlamH_supp : ∀ i, i ∉ P.indexH v ∪ P.indexGH v → lamH i = 0 := fun i hi ↦ by
    have hHpos : 0 < P.compH i v := lt_of_le_of_ne (hmfcq.1 i).2.1 fun h0 ↦
      hi ((P.mem_indexH_union_indexGH_iff hmfcq.1).2 h0.symm)
    exact hlam_act (Sum.inr (Sum.inl i)) (by simp [(lt_trans (by positivity) (hyN.2 i hHpos)).ne'])
  have hlamG_diff : ∀ i, lamG i * (P.compG i y - P.compG i v) = 0 := fun i ↦ by
    by_cases hGy0 : P.compG i y = 0
    · rcases (hmfcq.1 i).1.eq_or_lt with h | hpos
      · rw [hGy0, ← h, sub_self, mul_zero]
      · linarith [hyN.1 i hpos]
    · rw [show lamG i = 0 from hlam_act (Sum.inl i) (by simp [hGy0]), zero_mul]
  have hlamH_diff : ∀ i, lamH i * (P.compH i y - P.compH i v) = 0 := fun i ↦ by
    by_cases hHy0 : P.compH i y = 0
    · rcases (hmfcq.1 i).2.1.eq_or_lt with h | hpos
      · rw [hHy0, ← h, sub_self, mul_zero]
      · linarith [hyN.2 i hpos]
    · rw [show lamH i = 0 from hlam_act (Sum.inr (Sum.inl i)) (by simp [hHy0]), zero_mul]
  have heval_sum :
      ∑ i : ι, η i * (P.compH i y * (P.compG i y - P.compG i v) +
        P.compG i y * (P.compH i y - P.compH i v)) = 0 := by
    have h0 := congr_arg (fun L : StrongDual ℝ E ↦ L (y - v)) hsum_exp
    simp only [add_apply, sum_apply, smul_apply, neg_apply, zero_apply, smul_eq_mul,
      hAff.fderiv_compG_sub, hAff.fderiv_compH_sub, hlamG_diff, hlamH_diff, Finset.sum_const_zero,
      zero_add, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h0
    exact h0
  have hη_sum_zero : ∑ i : ι, (1 / 2 : ℝ) * (η i * t) = 0 :=
    le_antisymm (by
      rw [← heval_sum]
      exact Finset.sum_le_sum fun i _ ↦ scholtes_eta_term_ge_half hmfcq.1 ht.1 (hyN.1 i) (hyN.2 i)
        hyFeas (hlam_nn (Sum.inr (Sum.inr i))) fun hne ↦ hlam_act (Sum.inr (Sum.inr i)) hne)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by norm_num)
        (mul_nonneg (hlam_nn (Sum.inr (Sum.inr i))) ht.1.le))
  have hη_zero : ∀ i : ι, η i = 0 := fun i ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (by norm_num) (mul_nonneg (hlam_nn (Sum.inr (Sum.inr k))) ht.1.le)).1
      hη_sum_zero i (Finset.mem_univ i)
    exact (mul_eq_zero.1 (by linarith : η i * t = 0)).resolve_right ht.1.ne'
  have hsum_v : (∑ i : ι, lamG i • fderiv ℝ (P.compG i) v) +
      (∑ i : ι, lamH i • fderiv ℝ (P.compH i) v) = 0 := by
    simp only [hη_zero, zero_smul, Finset.sum_const_zero, add_zero] at hsum_exp
    have hG_eq : ∑ i : ι, lamG i • fderiv ℝ (P.compG i) y =
        ∑ i : ι, lamG i • fderiv ℝ (P.compG i) v :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hAff.fderiv_compG_const i y v]
    have hH_eq : ∑ i : ι, lamH i • fderiv ℝ (P.compH i) y =
        ∑ i : ι, lamH i • fderiv ℝ (P.compH i) v :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hAff.fderiv_compH_const i y v]
    rwa [hG_eq, hH_eq] at hsum_exp
  obtain ⟨hG0, hH0⟩ := hmfcq.2 lamG lamH hlamG_supp hlamH_supp hsum_v
  rintro (i | i | i) <;> [exact hG0 i; exact hH0 i; exact hη_zero i]

/-- **Convergence of Scholtes global relaxation to C-stationary points (affine MPECs)**:
for an affine MPEC in a finite-dimensional real normed space, if `t k > 0` tends to `0` and
`vSeq k` is a sequence of KKT points of `P.scholtesNLP (t k)` converging to `v`, then `v` is
C-stationary for `P`. -/
theorem isCStationary_of_tendsto_isKKTPoint_scholtesNLP
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {P : MPEC E ι} (hAff : P.IsAffine) {v : E}
    {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_zero : Tendsto t atTop (𝓝 0))
    {vSeq : ℕ → E} (hv_tendsto : Tendsto vSeq atTop (𝓝 v))
    (hkkt : ∀ k, ∃ (μ : Empty → ℝ) (lam : (ι ⊕ ι ⊕ ι) → ℝ),
      (P.scholtesNLP (t k)).IsKKTPoint (vSeq k) μ lam) :
    P.IsCStationary v := by
  classical
  choose μSeq lamSeq hkktSeq using hkkt
  let lamG : ℕ → ι → ℝ := fun k i ↦ lamSeq k (Sum.inl i)
  let lamH : ℕ → ι → ℝ := fun k i ↦ lamSeq k (Sum.inr (Sum.inl i))
  let η : ℕ → ι → ℝ := fun k i ↦ lamSeq k (Sum.inr (Sum.inr i))
  have hv_feas : P.IsFeasible v := fun i ↦ by
    have hGk := (hAff.continuous_compG i).continuousAt.tendsto.comp hv_tendsto
    have hHk := (hAff.continuous_compH i).continuousAt.tendsto.comp hv_tendsto
    have hGv_nn : 0 ≤ P.compG i v := ge_of_tendsto' hGk fun k ↦
      ((P.isFeasible_scholtesNLP_iff (t k) (vSeq k)).1 (hkktSeq k).1 i).1
    have hHv_nn : 0 ≤ P.compH i v := ge_of_tendsto' hHk fun k ↦
      ((P.isFeasible_scholtesNLP_iff (t k) (vSeq k)).1 (hkktSeq k).1 i).2.1
    have hle : P.compG i v * P.compH i v ≤ 0 := le_of_tendsto_of_tendsto' (hGk.mul hHk) ht_zero
      fun k ↦ ((P.isFeasible_scholtesNLP_iff (t k) (vSeq k)).1 (hkktSeq k).1 i).2.2
    exact ⟨hGv_nn, hHv_nn, le_antisymm hle (mul_nonneg hGv_nn hHv_nn)⟩
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1
    (hv_tendsto.eventually (eventually_two_thirds_nhds hAff v))
  let c : StrongDual ℝ E := fderiv ℝ P.obj v
  let p : ι → StrongDual ℝ E := fun i ↦ fderiv ℝ (P.compG i) v
  let q : ι → StrongDual ℝ E := fun i ↦ fderiv ℝ (P.compH i) v
  have hstat_eq : ∀ k : ℕ,
      c = (∑ i : ι, (lamG k i - η k i * P.compH i (vSeq k)) • p i) +
          (∑ i : ι, (lamH k i - η k i * P.compG i (vSeq k)) • q i) := fun k ↦ by
    have hstat := (hkktSeq k).stationarity
    simp only [scholtesNLP_obj, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hstat
    have hc_eq := sub_eq_zero.1 hstat
    rw [hAff.fderiv_obj_const (vSeq k) v, Fintype.sum_sum_type, Fintype.sum_sum_type] at hc_eq
    simp only [scholtesNLP_ineqCon_inl, scholtesNLP_ineqCon_inr_inl, scholtesNLP_ineqCon_inr_inr,
      P.fderiv_scholtesNLP_prod (t k) _ (hAff.differentiableAt_compG _ (vSeq k))
        (hAff.differentiableAt_compH _ (vSeq k))] at hc_eq
    have hGc : ∀ i, fderiv ℝ (P.compG i) (vSeq k) = p i := fun i ↦ hAff.fderiv_compG_const i _ v
    have hHc : ∀ i, fderiv ℝ (P.compH i) (vSeq k) = q i := fun i ↦ hAff.fderiv_compH_const i _ v
    simp only [hGc, hHc, smul_neg, smul_add, smul_smul, Finset.sum_neg_distrib,
      Finset.sum_add_distrib] at hc_eq
    dsimp only [c]; rw [hc_eq]
    simp only [sub_smul, Finset.sum_sub_distrib, lamG, lamH, η]; abel
  have hηt_tendsto : ∀ i : ι, Tendsto (fun k ↦ η k i * t k) atTop (𝓝 0) := fun i ↦ by
    have hsub : Tendsto (fun k ↦ vSeq k - v) atTop (𝓝 0) := by
      simpa [sub_self] using hv_tendsto.sub (tendsto_const_nhds (x := v))
    have hc0 : Tendsto (fun k ↦ c (vSeq k - v)) atTop (𝓝 0) :=
      (c.continuous.continuousAt.tendsto.comp hsub).trans (by rw [map_zero])
    have hupper : Tendsto (fun k ↦ (-2 : ℝ) * c (vSeq k - v)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (-2 : ℝ))).mul hc0
    refine squeeze_zero' (Eventually.of_forall fun k ↦
        mul_nonneg ((hkktSeq k).2.1 (Sum.inr (Sum.inr i))) (ht_pos k).le)
      (Filter.eventually_atTop.2 ⟨K₀, fun k hk ↦ ?_⟩) hupper
    have hlamG_diff : ∀ j, lamG k j * (P.compG j (vSeq k) - P.compG j v) = 0 := fun j ↦ by
      by_cases hG0 : P.compG j (vSeq k) = 0
      · rcases (hv_feas j).1.eq_or_lt with h | hpos
        · rw [hG0, ← h, sub_self, mul_zero]
        · linarith [(hK₀ k hk).1 j hpos]
      · rw [show lamG k j = 0 from (hkktSeq k).lam_eq_zero_of_not_mem_activeSet (j := Sum.inl j)
          (by simp [hG0]), zero_mul]
    have hlamH_diff : ∀ j, lamH k j * (P.compH j (vSeq k) - P.compH j v) = 0 := fun j ↦ by
      by_cases hH0 : P.compH j (vSeq k) = 0
      · rcases (hv_feas j).2.1.eq_or_lt with h | hpos
        · rw [hH0, ← h, sub_self, mul_zero]
        · linarith [(hK₀ k hk).2 j hpos]
      · rw [show lamH k j = 0 from (hkktSeq k).lam_eq_zero_of_not_mem_activeSet
          (j := Sum.inr (Sum.inl j)) (by simp [hH0]), zero_mul]
    have hcv : c (vSeq k - v) =
        - ∑ j : ι, η k j * (P.compH j (vSeq k) * (P.compG j (vSeq k) - P.compG j v) +
          P.compG j (vSeq k) * (P.compH j (vSeq k) - P.compH j v)) := by
      have h0 := congr_arg (fun L : StrongDual ℝ E ↦ L (vSeq k - v)) (hstat_eq k)
      simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, p, q, hAff.fderiv_compG_sub,
        hAff.fderiv_compH_sub] at h0
      rw [h0, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by linear_combination hlamG_diff j + hlamH_diff j
    have hsingle : (1 / 2 : ℝ) * (η k i * t k) ≤ ∑ j : ι, (1 / 2 : ℝ) * (η k j * t k) :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (by norm_num)
        (mul_nonneg ((hkktSeq k).2.1 (Sum.inr (Sum.inr j))) (ht_pos k).le)) (Finset.mem_univ i)
    have hsum_le : ∑ j : ι, (1 / 2 : ℝ) * (η k j * t k) ≤ -c (vSeq k - v) := by
      rw [hcv, neg_neg]
      exact Finset.sum_le_sum fun j _ ↦ scholtes_eta_term_ge_half hv_feas (ht_pos k)
        ((hK₀ k hk).1 j) ((hK₀ k hk).2 j) (hkktSeq k).1 ((hkktSeq k).2.1 (Sum.inr (Sum.inr j)))
        fun hne ↦ (hkktSeq k).lam_eq_zero_of_not_mem_activeSet (j := Sum.inr (Sum.inr j)) hne
    linarith
  have hηG_tendsto : ∀ i ∈ P.indexG v, Tendsto (fun k ↦ η k i * P.compG i (vSeq k)) atTop (𝓝 0) :=
    fun i hi ↦ by
      have hdenom : 0 < (2 / 3 : ℝ) * P.compH i v := mul_pos (by norm_num) hi.2
      refine squeeze_zero'
        (Eventually.of_forall fun k ↦ mul_nonneg ((hkktSeq k).2.1 (Sum.inr (Sum.inr i)))
          ((P.isFeasible_scholtesNLP_iff (t k) (vSeq k)).1 (hkktSeq k).1 i).1)
        (Filter.eventually_atTop.2 ⟨K₀, fun k hk ↦ ?_⟩)
        (by simpa [zero_div] using (hηt_tendsto i).div_const ((2 / 3 : ℝ) * P.compH i v))
      rcases ((hkktSeq k).2.1 (Sum.inr (Sum.inr i))).eq_or_lt with hη0 | hηpos
      · rw [show η k i = 0 from hη0.symm]; simp
      · have hact : P.compG i (vSeq k) * P.compH i (vSeq k) = t k := (sub_eq_zero.1 <| by_contra
          fun hne ↦ hηpos.ne' ((hkktSeq k).lam_eq_zero_of_not_mem_activeSet
            (j := Sum.inr (Sum.inr i)) hne)).symm
        rw [le_div_iff₀ hdenom]
        calc η k i * P.compG i (vSeq k) * ((2 / 3 : ℝ) * P.compH i v)
            ≤ η k i * P.compG i (vSeq k) * P.compH i (vSeq k) :=
              mul_le_mul_of_nonneg_left ((hK₀ k hk).2 i hi.2).le (mul_nonneg hηpos.le
                ((P.isFeasible_scholtesNLP_iff (t k) (vSeq k)).1 (hkktSeq k).1 i).1)
          _ = η k i * t k := by rw [mul_assoc, hact]
  have hηH_tendsto : ∀ i ∈ P.indexH v, Tendsto (fun k ↦ η k i * P.compH i (vSeq k)) atTop (𝓝 0) :=
    fun i hi ↦ by
      have hdenom : 0 < (2 / 3 : ℝ) * P.compG i v := mul_pos (by norm_num) hi.1
      refine squeeze_zero'
        (Eventually.of_forall fun k ↦ mul_nonneg ((hkktSeq k).2.1 (Sum.inr (Sum.inr i)))
          ((P.isFeasible_scholtesNLP_iff (t k) (vSeq k)).1 (hkktSeq k).1 i).2.1)
        (Filter.eventually_atTop.2 ⟨K₀, fun k hk ↦ ?_⟩)
        (by simpa [zero_div] using (hηt_tendsto i).div_const ((2 / 3 : ℝ) * P.compG i v))
      rcases ((hkktSeq k).2.1 (Sum.inr (Sum.inr i))).eq_or_lt with hη0 | hηpos
      · rw [show η k i = 0 from hη0.symm]; simp
      · have hact : P.compG i (vSeq k) * P.compH i (vSeq k) = t k := (sub_eq_zero.1 <| by_contra
          fun hne ↦ hηpos.ne' ((hkktSeq k).lam_eq_zero_of_not_mem_activeSet
            (j := Sum.inr (Sum.inr i)) hne)).symm
        rw [le_div_iff₀ hdenom]
        calc η k i * P.compH i (vSeq k) * ((2 / 3 : ℝ) * P.compG i v)
            ≤ η k i * P.compH i (vSeq k) * P.compG i (vSeq k) :=
              mul_le_mul_of_nonneg_left ((hK₀ k hk).1 i hi.1).le (mul_nonneg hηpos.le
                ((P.isFeasible_scholtesNLP_iff (t k) (vSeq k)).1 (hkktSeq k).1 i).2.1)
          _ = η k i * t k := by rw [mul_assoc, mul_comm (P.compH i (vSeq k)), hact]
  let Sseq : ℕ → Finset ι := fun k ↦ Finset.univ.filter fun i ↦ i ∈ P.indexGH v ∧ 0 < η k i
  obtain ⟨S, hS_inf⟩ := Finite.exists_infinite_fiber (fun m : ℕ ↦ Sseq (m + K₀))
  obtain ⟨ψ, hψ_mono, hψ_eq⟩ := Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.2
    fun N ↦ let ⟨m, hm_mem, hm_gt⟩ := (Set.infinite_coe_iff.1 hS_inf).exists_gt N
      ⟨m, hm_gt.le, hm_mem⟩)
  let φ : ℕ → ℕ := fun m ↦ ψ m + K₀
  let g1 : ι → StrongDual ℝ E := fun i ↦
    if i ∈ P.indexG v then p i else if i ∈ P.indexH v then q i else if i ∈ S then -p i else p i
  let g2 : ι → StrongDual ℝ E := fun i ↦
    if i ∈ P.indexG v then -p i else if i ∈ P.indexH v then -q i else if i ∈ S then -q i else q i
  let gen : ι ⊕ ι → StrongDual ℝ E := Sum.elim g1 g2
  let K_S : PointedCone ℝ (StrongDual ℝ E) := PointedCone.hull ℝ (Set.range gen)
  let shift : ℕ → StrongDual ℝ E := fun k ↦
    c + (∑ i : ι, (if i ∈ P.indexG v then η k i * P.compG i (vSeq k) else 0) • q i) +
        (∑ i : ι, (if i ∈ P.indexH v then η k i * P.compH i (vSeq k) else 0) • p i)
  have hshift_mem : ∀ m : ℕ, shift (φ m) ∈ K_S := fun m ↦ by
    let k := φ m
    have hk : K₀ ≤ k := Nat.le_add_left K₀ (ψ m)
    have hSk : Sseq k = S := hψ_eq m
    have hshift_eq : shift k =
        ∑ i : ι, (((lamG k i - η k i * P.compH i (vSeq k)) • p i +
            (lamH k i - η k i * P.compG i (vSeq k)) • q i) +
          ((if i ∈ P.indexG v then η k i * P.compG i (vSeq k) else 0) • q i +
            (if i ∈ P.indexH v then η k i * P.compH i (vSeq k) else 0) • p i)) := by
      dsimp only [shift]; rw [hstat_eq k]; simp only [Finset.sum_add_distrib]; abel
    rw [hshift_eq]
    refine K_S.sum_mem fun i _ ↦ ?_
    let term : StrongDual ℝ E :=
      ((lamG k i - η k i * P.compH i (vSeq k)) • p i +
        (lamH k i - η k i * P.compG i (vSeq k)) • q i) +
      ((if i ∈ P.indexG v then η k i * P.compG i (vSeq k) else 0) • q i +
        (if i ∈ P.indexH v then η k i * P.compH i (vSeq k) else 0) • p i)
    change term ∈ K_S
    have hg1 : g1 i ∈ K_S := PointedCone.subset_hull ⟨Sum.inl i, rfl⟩
    have hg2 : g2 i ∈ K_S := PointedCone.subset_hull ⟨Sum.inr i, rfl⟩
    have hfk := (P.isFeasible_scholtesNLP_iff (t k) (vSeq k)).1 (hkktSeq k).1 i
    have hlamG_nn : 0 ≤ lamG k i := (hkktSeq k).2.1 (Sum.inl i)
    have hlamH_nn : 0 ≤ lamH k i := (hkktSeq k).2.1 (Sum.inr (Sum.inl i))
    have hη_nn : 0 ≤ η k i := (hkktSeq k).2.1 (Sum.inr (Sum.inr i))
    rcases mem_index_trichotomy hv_feas i with hG | hH | hGH
    · have hnotH : i ∉ P.indexH v := Set.disjoint_left.1 (P.disjoint_indexG_indexH v) hG
      have hlamH0 : lamH k i = 0 := (hkktSeq k).lam_eq_zero_of_not_mem_activeSet
        (j := Sum.inr (Sum.inl i))
        (by simp [(lt_trans (mul_pos (by norm_num) hG.2) ((hK₀ k hk).2 i hG.2)).ne'])
      have hterm : term = lamG k i • g1 i + (η k i * P.compH i (vSeq k)) • g2 i := by
        simp only [term, g1, g2, hG, hnotH, ite_true, ite_false, hlamH0, zero_sub, zero_smul,
          add_zero, sub_smul, smul_neg, neg_smul]; abel
      rw [hterm]
      exact K_S.add_mem (PointedCone.smul_mem K_S hlamG_nn hg1)
        (PointedCone.smul_mem K_S (mul_nonneg hη_nn hfk.2.1) hg2)
    · have hnotG : i ∉ P.indexG v := Set.disjoint_right.1 (P.disjoint_indexG_indexH v) hH
      have hlamG0 : lamG k i = 0 := (hkktSeq k).lam_eq_zero_of_not_mem_activeSet (j := Sum.inl i)
        (by simp [(lt_trans (mul_pos (by norm_num) hH.1) ((hK₀ k hk).1 i hH.1)).ne'])
      have hterm : term = lamH k i • g1 i + (η k i * P.compG i (vSeq k)) • g2 i := by
        simp only [term, g1, g2, hH, hnotG, ite_true, ite_false, hlamG0, zero_sub, zero_smul,
          zero_add, sub_smul, smul_neg, neg_smul]; abel
      rw [hterm]
      exact K_S.add_mem (PointedCone.smul_mem K_S hlamH_nn hg1)
        (PointedCone.smul_mem K_S (mul_nonneg hη_nn hfk.1) hg2)
    · have hnotG : i ∉ P.indexG v := Set.disjoint_right.1 (P.disjoint_indexG_indexGH v) hGH
      have hnotH : i ∉ P.indexH v := Set.disjoint_right.1 (P.disjoint_indexH_indexGH v) hGH
      by_cases hiS : i ∈ S
      · have hηpos : 0 < η k i := (Finset.mem_filter.1 (by rwa [hSk] : i ∈ Sseq k)).2.2
        have hact : P.compG i (vSeq k) * P.compH i (vSeq k) = t k := (sub_eq_zero.1 <| by_contra
          fun hne ↦ hηpos.ne' ((hkktSeq k).lam_eq_zero_of_not_mem_activeSet
            (j := Sum.inr (Sum.inr i)) hne)).symm
        have hGy_pos : 0 < P.compG i (vSeq k) := lt_of_le_of_ne hfk.1 fun h0 ↦ by
          rw [← h0, zero_mul] at hact; linarith [ht_pos k]
        have hHy_pos : 0 < P.compH i (vSeq k) := lt_of_le_of_ne hfk.2.1 fun h0 ↦ by
          rw [← h0, mul_zero] at hact; linarith [ht_pos k]
        have hlamG0 : lamG k i = 0 := (hkktSeq k).lam_eq_zero_of_not_mem_activeSet (j := Sum.inl i)
          (by simp [hGy_pos.ne'])
        have hlamH0 : lamH k i = 0 := (hkktSeq k).lam_eq_zero_of_not_mem_activeSet
          (j := Sum.inr (Sum.inl i)) (by simp [hHy_pos.ne'])
        have hterm : term = (η k i * P.compH i (vSeq k)) • g1 i +
            (η k i * P.compG i (vSeq k)) • g2 i := by
          simp only [term, g1, g2, hnotG, hnotH, hiS, ite_true, ite_false, hlamG0, hlamH0, zero_sub,
            zero_smul, add_zero, smul_neg, neg_smul]
        rw [hterm]
        exact K_S.add_mem (PointedCone.smul_mem K_S (mul_nonneg hη_nn hfk.2.1) hg1)
          (PointedCone.smul_mem K_S (mul_nonneg hη_nn hfk.1) hg2)
      · have hη0 : η k i = 0 := hη_nn.eq_or_lt.elim Eq.symm fun hpos ↦
          absurd (hSk ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, hGH, hpos⟩) hiS
        have hterm : term = lamG k i • g1 i + lamH k i • g2 i := by
          simp only [term, g1, g2, hnotG, hnotH, hiS, ite_false, hη0, zero_mul, sub_zero, zero_smul,
            add_zero]
        rw [hterm]
        exact K_S.add_mem (PointedCone.smul_mem K_S hlamG_nn hg1)
          (PointedCone.smul_mem K_S hlamH_nn hg2)
  have hshift_tendsto : Tendsto (fun m ↦ shift (φ m)) atTop (𝓝 c) := by
    have hsumG : Tendsto (fun k ↦
        ∑ i : ι, (if i ∈ P.indexG v then η k i * P.compG i (vSeq k) else 0) • q i)
        atTop (𝓝 0) := by
      have h0 : (0 : StrongDual ℝ E) = ∑ _i : ι, (0 : StrongDual ℝ E) := by simp
      rw [h0]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      by_cases hi : i ∈ P.indexG v
      · simpa only [hi, ite_true, zero_smul] using (hηG_tendsto i hi).smul_const (q i)
      · simp only [hi, ite_false, zero_smul]; exact tendsto_const_nhds
    have hsumH : Tendsto (fun k ↦
        ∑ i : ι, (if i ∈ P.indexH v then η k i * P.compH i (vSeq k) else 0) • p i)
        atTop (𝓝 0) := by
      have h0 : (0 : StrongDual ℝ E) = ∑ _i : ι, (0 : StrongDual ℝ E) := by simp
      rw [h0]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      by_cases hi : i ∈ P.indexH v
      · simpa only [hi, ite_true, zero_smul] using (hηH_tendsto i hi).smul_const (p i)
      · simp only [hi, ite_false, zero_smul]; exact tendsto_const_nhds
    exact (by simpa [shift] using (tendsto_const_nhds.add hsumG).add hsumH :
      Tendsto shift atTop (𝓝 c)).comp (hψ_mono.add_const K₀).tendsto_atTop
  have hc_mem : c ∈ K_S := (isClosed_pointedCone_of_fg
    (Submodule.fg_span (Set.finite_range gen))).mem_of_tendsto hshift_tendsto
    (Eventually.of_forall hshift_mem)
  obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).1 hc_mem
  let a : ι → ℝ := fun i ↦ (coeff (Sum.inl i) : ℝ)
  let b : ι → ℝ := fun i ↦ (coeff (Sum.inr i) : ℝ)
  have hc_comb : ∑ i : ι, (a i • g1 i + b i • g2 i) = c := by
    rw [Finset.sum_add_distrib]; rw [Fintype.sum_sum_type] at hcoeff
    simpa [a, b, gen, Nonneg.coe_smul] using hcoeff
  let γ : ι → ℝ := fun i ↦
    if i ∈ P.indexG v then a i - b i else if i ∈ P.indexH v then 0 else if i ∈ S then -a i else a i
  let ν : ι → ℝ := fun i ↦
    if i ∈ P.indexG v then 0 else if i ∈ P.indexH v then a i - b i else if i ∈ S then -b i else b i
  refine ⟨hv_feas, γ, ν, ?_, ?_, ?_, ?_⟩
  · have hsum_eq : (∑ i : ι, γ i • p i) + (∑ i : ι, ν i • q i) = c := by
      rw [← hc_comb, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hG : i ∈ P.indexG v
      · simp only [γ, ν, g1, g2, hG, ite_true, zero_smul, add_zero, smul_neg]
        rw [sub_smul, sub_eq_add_neg]
      · by_cases hH : i ∈ P.indexH v
        · simp only [γ, ν, g1, g2, hG, hH, ite_true, ite_false, zero_smul, zero_add, smul_neg]
          rw [sub_smul, sub_eq_add_neg]
        · by_cases hiS : i ∈ S <;>
            simp only [γ, ν, g1, g2, hG, hH, hiS, ite_true, ite_false, neg_smul, smul_neg]
    change c - (∑ i : ι, γ i • p i) - (∑ i : ι, ν i • q i) = 0
    rw [sub_sub, hsum_eq, sub_self]
  · intro i hi
    have hnotG : i ∉ P.indexG v := Set.disjoint_right.1 (P.disjoint_indexG_indexH v) hi
    simp only [γ, hnotG, hi, ite_false, ite_true]
  · intro i hi; simp only [ν, hi, ite_true]
  · intro i hi
    have hnotG : i ∉ P.indexG v := Set.disjoint_right.1 (P.disjoint_indexG_indexGH v) hi
    have hnotH : i ∉ P.indexH v := Set.disjoint_right.1 (P.disjoint_indexH_indexGH v) hi
    by_cases hiS : i ∈ S
    · simp only [γ, ν, hnotG, hnotH, hiS, ite_true, ite_false, neg_mul_neg]
      exact mul_nonneg (coeff (Sum.inl i)).2 (coeff (Sum.inr i)).2
    · simp only [γ, ν, hnotG, hnotH, hiS, ite_false]
      exact mul_nonneg (coeff (Sum.inl i)).2 (coeff (Sum.inr i)).2

end AffineScholtes

end MPEC

/-! ### 5. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : R2 := WithLp.toLp 2 ![1, 0]

private abbrev e1 : R2 := WithLp.toLp 2 ![0, 1]

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

private lemma fderiv_coord2 (i : Fin 2) (x : R2) : fderiv ℝ (fun y : R2 ↦ y i) x = proj2 i :=
  (proj2 i).hasFDerivAt.fderiv

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the biactive affine MPEC
`min x₀ + x₁` subject to `0 ≤ x₀ ⊥ x₁ ≥ 0` at `v = 0` is feasible, satisfies MPEC-MFCQ and
C-stationarity, and admits local MFCQ for its Scholtes relaxation `scholtesNLP t`. -/
theorem exists_affineMPEC_mpecMFCQ_cStationary_fin2 :
    ∃ (P : MPEC (EuclideanSpace ℝ (Fin 2)) (Fin 1)) (v : EuclideanSpace ℝ (Fin 2)),
      P.IsAffine ∧ P.IsFeasible v ∧ P.HasMPECMFCQ v ∧ P.IsCStationary v ∧
        ∃ N ∈ 𝓝 v, ∃ tBar : ℝ, 0 < tBar ∧
          ∀ t ∈ Set.Ioo (0 : ℝ) tBar, ∀ y ∈ N,
            (P.scholtesNLP t).IsFeasible y → (P.scholtesNLP t).HasMFCQ y := by
  let P : MPEC R2 (Fin 1) := ⟨fun x ↦ x 0 + x 1, fun _ x ↦ x 0, fun _ x ↦ x 1⟩
  have hAff : P.IsAffine :=
    ⟨⟨proj2 0 + proj2 1, 0, funext fun x ↦ by simp [P]⟩,
     fun _ ↦ ⟨proj2 0, 0, funext fun x ↦ by simp [P]⟩,
     fun _ ↦ ⟨proj2 1, 0, funext fun x ↦ by simp [P]⟩⟩
  have hfeas : P.IsFeasible 0 := fun _ ↦ by simp [P]
  have hfderiv_obj : fderiv ℝ P.obj 0 = proj2 0 + proj2 1 :=
    ((proj2 0).hasFDerivAt.add (proj2 1).hasFDerivAt).fderiv
  have hmfcq : P.HasMPECMFCQ 0 := by
    refine ⟨hfeas, fun δ β _ _ hsum ↦ ?_⟩
    have hsum' : δ 0 • proj2 0 + β 0 • proj2 1 = 0 := by simpa [P, fderiv_coord2] using hsum
    have hδ0 : δ 0 = 0 := by
      simpa [proj2_apply, e0] using congr_arg (fun L : StrongDual ℝ R2 ↦ L e0) hsum'
    have hβ0 : β 0 = 0 := by
      simpa [proj2_apply, e1] using congr_arg (fun L : StrongDual ℝ R2 ↦ L e1) hsum'
    exact ⟨fun i ↦ by fin_cases i; exact hδ0, fun i ↦ by fin_cases i; exact hβ0⟩
  have hcstat : P.IsCStationary 0 :=
    ⟨hfeas, fun _ ↦ 1, fun _ ↦ 1, by simp [P, hfderiv_obj, fderiv_coord2],
      fun i hi ↦ by simp [P] at hi, fun i hi ↦ by simp [P] at hi, fun _ _ ↦ by norm_num⟩
  exact ⟨P, 0, hAff, hfeas, hmfcq, hcstat,
    P.exists_nhds_hasMFCQ_scholtesNLP_of_hasMPECMFCQ hAff hmfcq⟩

/-- Negative MPEC-MFCQ witness on `EuclideanSpace ℝ (Fin 2)`: opposing active constraints
`G₀(x) = x₀`, `G₁(x) = -x₀` with `H₀(x) = H₁(x) = 1` at `v = 0` are affine and feasible, yet
violate MPEC-MFCQ. -/
theorem exists_affineMPEC_not_hasMPECMFCQ_fin2 :
    ∃ (P : MPEC (EuclideanSpace ℝ (Fin 2)) (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)),
      P.IsAffine ∧ P.IsFeasible v ∧ ¬ P.HasMPECMFCQ v := by
  let P : MPEC R2 (Fin 2) := ⟨fun x ↦ x 0, fun i x ↦ if i = 0 then x 0 else -x 0, fun _ _ ↦ 1⟩
  have hAff : P.IsAffine := by
    refine ⟨⟨proj2 0, 0, funext fun x ↦ by simp [P]⟩, fun i ↦ ?_,
      fun _ ↦ ⟨0, 1, funext fun _ ↦ by simp [P]⟩⟩
    fin_cases i
    · exact ⟨proj2 0, 0, funext fun x ↦ by simp [P]⟩
    · exact ⟨-proj2 0, 0, funext fun x ↦ by simp [P]⟩
  have hfeas : P.IsFeasible 0 := fun i ↦ by fin_cases i <;> simp [P]
  have hnot : ¬ P.HasMPECMFCQ 0 := fun hmfcq ↦ by
    have hG0 : fderiv ℝ (P.compG 0) 0 = proj2 0 := fderiv_coord2 0 0
    have hG1 : fderiv ℝ (P.compG 1) 0 = -proj2 0 := by
      have heq : P.compG 1 = fun y : R2 ↦ (-proj2 0) y := funext fun y ↦ by simp [P]
      rw [heq]; exact (-proj2 0).hasFDerivAt.fderiv
    have hsum : (∑ i : Fin 2, (1 : ℝ) • fderiv ℝ (P.compG i) 0) +
        (∑ i : Fin 2, (0 : ℝ) • fderiv ℝ (P.compH i) 0) = 0 := by
      simp [Fin.sum_univ_two, hG0, hG1]
    have hsuppG : ∀ i : Fin 2, i ∉ P.indexG 0 ∪ P.indexGH 0 → (1 : ℝ) = 0 := fun i hi ↦ by
      exfalso; apply hi; left; fin_cases i <;> simp [P]
    have h0 := (hmfcq.2 (fun _ ↦ 1) (fun _ ↦ 0) hsuppG (fun _ _ ↦ rfl) hsum).1 0
    norm_num at h0
  exact ⟨P, 0, hAff, hfeas, hnot⟩

/-- Sharpness witness separating MPEC-MFCQ from positive-linear independence on
`EuclideanSpace ℝ (Fin 2)`: the biactive affine MPEC with `G₀(x) = x₀` and `H₀(x) = x₀` at
`v = 0` is feasible and has positively linearly independent active complementarity derivatives,
yet violates MPEC-MFCQ because `DG₀(0) = DH₀(0)` are linearly dependent. -/
theorem exists_affineMPEC_posLinIndep_not_hasMPECMFCQ_fin2 :
    ∃ (P : MPEC (EuclideanSpace ℝ (Fin 2)) (Fin 1)) (v : EuclideanSpace ℝ (Fin 2)),
      P.IsAffine ∧ P.IsFeasible v ∧
        PositiveLinearIndependent
          (Sum.elim (fun i : Fin 1 ↦ fderiv ℝ (P.compG i) v)
            (fun i : Fin 1 ↦ fderiv ℝ (P.compH i) v)) ∧
        ¬ P.HasMPECMFCQ v := by
  let P : MPEC R2 (Fin 1) := ⟨fun x ↦ x 0, fun _ x ↦ x 0, fun _ x ↦ x 0⟩
  have hAff : P.IsAffine :=
    ⟨⟨proj2 0, 0, funext fun x ↦ by simp [P]⟩,
     fun _ ↦ ⟨proj2 0, 0, funext fun x ↦ by simp [P]⟩,
     fun _ ↦ ⟨proj2 0, 0, funext fun x ↦ by simp [P]⟩⟩
  have hfeas : P.IsFeasible 0 := fun _ ↦ by simp [P]
  have hpli : PositiveLinearIndependent
      (Sum.elim (fun i : Fin 1 ↦ fderiv ℝ (P.compG i) 0)
        (fun i : Fin 1 ↦ fderiv ℝ (P.compH i) 0)) := by
    refine positiveLinearIndependent_of_exists_pos_apply ⟨e0, fun k ↦ ?_⟩
    rcases k with i | i <;> simp [P, fderiv_coord2, e0]
  have hnot : ¬ P.HasMPECMFCQ 0 := fun hmfcq ↦ by
    have hsum : (∑ i : Fin 1, (1 : ℝ) • fderiv ℝ (P.compG i) 0) +
        (∑ i : Fin 1, (-1 : ℝ) • fderiv ℝ (P.compH i) 0) = 0 := by
      simp [P, fderiv_coord2]
    have hsuppG : ∀ i : Fin 1, i ∉ P.indexG 0 ∪ P.indexGH 0 → (1 : ℝ) = 0 := fun i hi ↦
      absurd (Or.inr ⟨by simp [P], by simp [P]⟩) hi
    have hsuppH : ∀ i : Fin 1, i ∉ P.indexH 0 ∪ P.indexGH 0 → (-1 : ℝ) = 0 := fun i hi ↦
      absurd (Or.inr ⟨by simp [P], by simp [P]⟩) hi
    have h0 := (hmfcq.2 (fun _ ↦ 1) (fun _ ↦ -1) hsuppG hsuppH hsum).1 0
    norm_num at h0
  exact ⟨P, 0, hAff, hfeas, hpli, hnot⟩

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: the affine MPEC `min x₀ - x₁` subject to
`0 ≤ x₀ ⊥ x₁ ≥ 0` at `v = 0` is feasible and satisfies MPEC-MFCQ, yet fails C-stationarity
because the unique multipliers `(γ₀, ν₀) = (1, -1)` satisfy `γ₀ * ν₀ = -1 < 0`. -/
theorem exists_affineMPEC_feasible_not_isCStationary_fin2 :
    ∃ (P : MPEC (EuclideanSpace ℝ (Fin 2)) (Fin 1)) (v : EuclideanSpace ℝ (Fin 2)),
      P.IsAffine ∧ P.IsFeasible v ∧ P.HasMPECMFCQ v ∧ ¬ P.IsCStationary v := by
  let P : MPEC R2 (Fin 1) := ⟨fun x ↦ x 0 - x 1, fun _ x ↦ x 0, fun _ x ↦ x 1⟩
  have hAff : P.IsAffine :=
    ⟨⟨proj2 0 - proj2 1, 0, funext fun x ↦ by simp [P]⟩,
     fun _ ↦ ⟨proj2 0, 0, funext fun x ↦ by simp [P]⟩,
     fun _ ↦ ⟨proj2 1, 0, funext fun x ↦ by simp [P]⟩⟩
  have hfeas : P.IsFeasible 0 := fun _ ↦ by simp [P]
  have hfderiv_obj : fderiv ℝ P.obj 0 = proj2 0 - proj2 1 :=
    ((proj2 0).hasFDerivAt.sub (proj2 1).hasFDerivAt).fderiv
  have hmfcq : P.HasMPECMFCQ 0 := by
    refine ⟨hfeas, fun δ β _ _ hsum ↦ ?_⟩
    have hsum' : δ 0 • proj2 0 + β 0 • proj2 1 = 0 := by simpa [P, fderiv_coord2] using hsum
    have hδ0 : δ 0 = 0 := by
      simpa [proj2_apply, e0] using congr_arg (fun L : StrongDual ℝ R2 ↦ L e0) hsum'
    have hβ0 : β 0 = 0 := by
      simpa [proj2_apply, e1] using congr_arg (fun L : StrongDual ℝ R2 ↦ L e1) hsum'
    exact ⟨fun i ↦ by fin_cases i; exact hδ0, fun i ↦ by fin_cases i; exact hβ0⟩
  have hnotC : ¬ P.IsCStationary 0 := by
    rintro ⟨_, γ, ν, hstat, -, -, hbi⟩
    have hstat' : (proj2 0 - proj2 1) - γ 0 • proj2 0 - ν 0 • proj2 1 = 0 := by
      simpa [P, hfderiv_obj, fderiv_coord2] using hstat
    have hγ : γ 0 = 1 := by
      have h0 := congr_arg (fun L : StrongDual ℝ R2 ↦ L e0) hstat'
      simp only [sub_apply, smul_apply, zero_apply, smul_eq_mul, proj2_apply, e0] at h0
      norm_num at h0; linarith
    have hν : ν 0 = -1 := by
      have h1 := congr_arg (fun L : StrongDual ℝ R2 ↦ L e1) hstat'
      simp only [sub_apply, smul_apply, zero_apply, smul_eq_mul, proj2_apply, e1] at h1
      norm_num at h1; linarith
    have hprod := hbi 0 (by simp [P])
    rw [hγ, hν] at hprod; norm_num at hprod
  exact ⟨P, 0, hAff, hfeas, hmfcq, hnotC⟩

end Witnesses

end Complementarity
