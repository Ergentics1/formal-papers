/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas

import PaperLib.Optimization.Convex.FenchelRockafellar
import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Convex Corners, Antiblockers, Entropy Splitting, and Support Splitting

Foundations of convex corners in $\mathbb{R}_+^V$, antiblocking polarity, support functions on the
nonnegative orthant, the Csiszár–Körner–Lovász–Marton–Simonyi entropy splitting theorem,
box-capped support function splitting via Fenchel–Rockafellar duality, and the greatest convex
minorant of a function on $\mathbb{R}_+^V$.

## Main declarations

* `PaperLib.Optimization.ConvexCorner.unitCube`,
  `PaperLib.Optimization.ConvexCorner.IsConvexCorner`,
  `PaperLib.Optimization.ConvexCorner.isConvexCorner_iff_nonempty_interior`,
  `PaperLib.Optimization.ConvexCorner.isConvexCorner_unitCube`,
  `PaperLib.Optimization.ConvexCorner.not_isConvexCorner_singleton_zero`: unit cube, convex
  corners, interior characterization, and non-vacuity witnesses.
* `PaperLib.Optimization.ConvexCorner.antiblocker`,
  `PaperLib.Optimization.ConvexCorner.mem_antiblocker_iff`,
  `PaperLib.Optimization.ConvexCorner.antiblocker_anti`,
  `PaperLib.Optimization.ConvexCorner.subset_antiblocker_antiblocker`,
  `PaperLib.Optimization.ConvexCorner.antiblocker_down_closed`,
  `PaperLib.Optimization.ConvexCorner.IsConvexCorner.isClosed_antiblocker`,
  `PaperLib.Optimization.ConvexCorner.IsConvexCorner.isCompact_antiblocker`,
  `PaperLib.Optimization.ConvexCorner.IsConvexCorner.isConvexCorner_antiblocker`: antiblockers and
  polarity closure.
* `PaperLib.Optimization.ConvexCorner.cornerSupportFun`,
  `PaperLib.Optimization.ConvexCorner.IsConvexCorner.exists_mem_cornerSupportFun_eq`,
  `PaperLib.Optimization.ConvexCorner.cornerSupportFun_le_iff`,
  `PaperLib.Optimization.ConvexCorner.IsConvexCorner.cornerSupportFun_max_zero`,
  `PaperLib.Optimization.ConvexCorner.IsConvexCorner.mem_antiblocker_iff_cornerSupportFun_le_one`:
  support functions.
* `PaperLib.Optimization.ConvexCorner.IsConvexCorner.exists_antiblocker_mul_eq`,
  `PaperLib.Optimization.ConvexCorner.IsConvexCorner.exists_pos_antiblocker_mul_eq`: entropy
  splitting theorem.
* `PaperLib.Optimization.ConvexCorner.IsConvexCorner.smul_inter_unitCube`,
  `PaperLib.Optimization.ConvexCorner.IsConvexCorner.cornerSupportFun_smul_inter_unitCube`, and
  `PaperLib.Optimization.ConvexCorner.IsConvexCorner.exists_cornerSupportFun_smul_inter_unitCube_eq`
  for box-capped support splitting.
* `PaperLib.Optimization.ConvexCorner.greatestConvexMinorant`,
  `PaperLib.Optimization.ConvexCorner.greatestConvexMinorant_le`,
  `PaperLib.Optimization.ConvexCorner.convexOn_greatestConvexMinorant`,
  `PaperLib.Optimization.ConvexCorner.le_greatestConvexMinorant_of_convexOn`,
  `PaperLib.Optimization.ConvexCorner.greatestConvexMinorant_eq_self`,
  `PaperLib.Optimization.ConvexCorner.greatestConvexMinorant_eq_sInf_sum_of_posHom`,
  `PaperLib.Optimization.ConvexCorner.le_greatestConvexMinorant_of_posHom_subadditive`: greatest
  convex minorant.

## References

* M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*,
  Springer-Verlag, Berlin (1993), DOI: `10.1007/978-3-642-78240-4`.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  DOI: `10.1515/9781400873173`.
* D. R. Fulkerson, *Blocking and anti-blocking pairs of polyhedra*, Mathematical Programming 1
  (1971), 168–194, DOI: `10.1007/bf01584085`.
* I. Csiszár, J. Körner, L. Lovász, K. Marton, G. Simonyi, *Entropy splitting for antiblocking
  corners and perfect graphs*, Combinatorica 10 (1990), 27–40, DOI: `10.1007/bf02122693`.
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Transactions on Information Theory 25
  (1979), 1–7, DOI: `10.1109/tit.1979.1055985`.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace PaperLib.Optimization.ConvexCorner

/-! ### Unit cube and convex corners -/

section UnitCubeAndCorner

/-- The unit cube $[0, 1]^V$ in $\mathbb{R}^V$. -/
@[expose] def unitCube (V : Type*) : Set (V → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)

/-- Defining formula of `unitCube`. -/
theorem unitCube_def (V : Type*) :
    unitCube V = Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := rfl

/-- Membership characterization of `unitCube V`. -/
@[grind =] theorem mem_unitCube_iff {V : Type*} {x : V → ℝ} :
    x ∈ unitCube V ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  simp [unitCube_def, Pi.le_def, forall_and]

/-- The unit cube $[0, 1]^V$ is compact. -/
theorem isCompact_unitCube (V : Type*) : IsCompact (unitCube V) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The unit cube $[0, 1]^V$ is convex over $\mathbb{R}$. -/
theorem convex_unitCube (V : Type*) : Convex ℝ (unitCube V) :=
  convex_pi fun _ _ ↦ convex_Icc 0 1

/-- A subset $C \subseteq \mathbb{R}^V$ is a *convex corner* if it is compact, convex, contained in
the nonnegative orthant $\mathbb{R}_+^V$, contains a strictly positive vector, and is
downward-closed in $\mathbb{R}_+^V$. -/
@[expose] def IsConvexCorner {V : Type*} (C : Set (V → ℝ)) : Prop :=
  IsCompact C ∧ Convex ℝ C ∧ (∀ x ∈ C, ∀ i, 0 ≤ x i) ∧ (∃ x ∈ C, ∀ i, 0 < x i) ∧
    (∀ x ∈ C, ∀ z : V → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ x i) → z ∈ C)

/-- Defining condition of `IsConvexCorner`. -/
theorem isConvexCorner_def {V : Type*} (C : Set (V → ℝ)) :
    IsConvexCorner C ↔
      IsCompact C ∧ Convex ℝ C ∧ (∀ x ∈ C, ∀ i, 0 ≤ x i) ∧ (∃ x ∈ C, ∀ i, 0 < x i) ∧
        (∀ x ∈ C, ∀ z : V → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ x i) → z ∈ C) := Iff.rfl

/-- A convex corner is compact. -/
theorem IsConvexCorner.isCompact {V : Type*} {C : Set (V → ℝ)} (hC : IsConvexCorner C) :
    IsCompact C := hC.1

/-- A convex corner is closed. -/
theorem IsConvexCorner.isClosed {V : Type*} {C : Set (V → ℝ)} (hC : IsConvexCorner C) :
    IsClosed C := hC.isCompact.isClosed

/-- A convex corner is convex over $\mathbb{R}$. -/
theorem IsConvexCorner.convex {V : Type*} {C : Set (V → ℝ)} (hC : IsConvexCorner C) :
    Convex ℝ C := hC.2.1

/-- Every vector in a convex corner has nonnegative coordinates. -/
theorem IsConvexCorner.nonneg {V : Type*} {C : Set (V → ℝ)} (hC : IsConvexCorner C) :
    ∀ x ∈ C, ∀ i, 0 ≤ x i := hC.2.2.1

/-- A convex corner contains a coordinatewise strictly positive vector. -/
theorem IsConvexCorner.exists_pos {V : Type*} {C : Set (V → ℝ)} (hC : IsConvexCorner C) :
    ∃ x ∈ C, ∀ i, 0 < x i := hC.2.2.2.1

/-- A convex corner is downward-closed in $\mathbb{R}_+^V$. -/
theorem IsConvexCorner.down_closed {V : Type*} {C : Set (V → ℝ)} (hC : IsConvexCorner C) :
    ∀ x ∈ C, ∀ z : V → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ x i) → z ∈ C := hC.2.2.2.2

/-- A convex corner is nonempty. -/
theorem IsConvexCorner.nonempty {V : Type*} {C : Set (V → ℝ)} (hC : IsConvexCorner C) :
    C.Nonempty := let ⟨x, hx, _⟩ := hC.exists_pos; ⟨x, hx⟩

/-- Every convex corner contains the origin `0`. -/
theorem IsConvexCorner.zero_mem {V : Type*} {C : Set (V → ℝ)} (hC : IsConvexCorner C) :
    (0 : V → ℝ) ∈ C :=
  let ⟨x, hx, hpos⟩ := hC.exists_pos; hC.down_closed x hx 0 fun i ↦ ⟨le_rfl, (hpos i).le⟩

/-- On a finite index type `V`, every convex corner has nonempty interior. -/
theorem IsConvexCorner.nonempty_interior {V : Type*} [Finite V] {C : Set (V → ℝ)}
    (hC : IsConvexCorner C) : (interior C).Nonempty := by
  obtain ⟨x, hx, hpos⟩ := hC.exists_pos
  exact ⟨fun i ↦ x i / 2, interior_maximal
    (fun z hz ↦ hC.down_closed x hx z fun i ↦ ⟨(hz i trivial).1.le, (hz i trivial).2.le⟩)
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
    fun i _ ↦ ⟨half_pos (hpos i), half_lt_self (hpos i)⟩⟩

/-- On a finite index type `V`, containing a strictly positive vector is equivalent to having
nonempty interior under the remaining convex-corner axioms. -/
theorem isConvexCorner_iff_nonempty_interior {V : Type*} [Finite V] {C : Set (V → ℝ)} :
    IsConvexCorner C ↔
      IsCompact C ∧ Convex ℝ C ∧ (∀ x ∈ C, ∀ i, 0 ≤ x i) ∧ (interior C).Nonempty ∧
        (∀ x ∈ C, ∀ z : V → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ x i) → z ∈ C) := by
  refine ⟨fun hC ↦ ⟨hC.isCompact, hC.convex, hC.nonneg, hC.nonempty_interior, hC.down_closed⟩,
    fun ⟨hcomp, hconv, hnonneg, ⟨x, hx_int⟩, hdown⟩ ↦
      ⟨hcomp, hconv, hnonneg, ⟨x, interior_subset hx_int, fun i ↦ ?_⟩, hdown⟩⟩
  classical
  have hcont : Continuous (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : x + (0 : ℝ) • Pi.single i (1 : ℝ) = x := by simp
  obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.mem_nhds_iff.1
    (hcont.continuousAt.preimage_mem_nhds (h0.symm ▸ mem_interior_iff_mem_nhds.1 hx_int))
  have hy_nonneg := hnonneg _ (hδ_mem (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos)) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hy_nonneg
  linarith

/-- Scaling a convex corner by a positive factor and intersecting with the unit cube yields a
convex corner. -/
theorem IsConvexCorner.smul_inter_unitCube {V : Type*} {C : Set (V → ℝ)} (hC : IsConvexCorner C)
    {k : ℝ} (hk : 0 < k) : IsConvexCorner ((k • C) ∩ unitCube V) := by
  have hk_ne : k ≠ 0 := hk.ne'
  refine ⟨(hC.isCompact.image (continuous_const_smul k)).inter_right
      (isCompact_unitCube V).isClosed,
    (hC.convex.smul k).inter (convex_unitCube V), fun _ hx i ↦ (mem_unitCube_iff.1 hx.2 i).1,
    ?_, fun x hx z hz ↦ ?_⟩
  · obtain ⟨x₀, hx₀, hpos⟩ := hC.exists_pos
    refine ⟨fun i ↦ min (k * x₀ i) 1, ⟨⟨fun i ↦ k⁻¹ * min (k * x₀ i) 1,
      hC.down_closed x₀ hx₀ _ fun i ↦
        ⟨mul_nonneg (inv_nonneg.2 hk.le) (le_min (mul_nonneg hk.le (hpos i).le) zero_le_one),
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.2 hk.le)).trans_eq
            (inv_mul_cancel_left₀ hk_ne (x₀ i))⟩,
      by ext i; simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hk_ne]⟩,
      mem_unitCube_iff.2 fun i ↦
        ⟨le_min (mul_nonneg hk.le (hpos i).le) zero_le_one, min_le_right _ _⟩⟩,
      fun i ↦ lt_min (mul_pos hk (hpos i)) zero_lt_one⟩
  · obtain ⟨⟨y, hy, rfl⟩, hx_cube⟩ := hx
    exact ⟨⟨k⁻¹ • z, hC.down_closed y hy (k⁻¹ • z) fun i ↦
      ⟨mul_nonneg (inv_nonneg.2 hk.le) (hz i).1,
        (mul_le_mul_of_nonneg_left (hz i).2 (inv_nonneg.2 hk.le)).trans_eq
          (inv_mul_cancel_left₀ hk_ne (y i))⟩,
      by ext i; simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hk_ne]⟩,
      mem_unitCube_iff.2 fun i ↦ ⟨(hz i).1, (hz i).2.trans (mem_unitCube_iff.1 hx_cube i).2⟩⟩

/-- Non-vacuity witness: the unit cube $[0, 1]^V$ is a convex corner. -/
theorem isConvexCorner_unitCube (V : Type*) : IsConvexCorner (unitCube V) :=
  ⟨isCompact_unitCube V, convex_unitCube V, fun _ hx i ↦ (mem_unitCube_iff.1 hx i).1,
    ⟨fun _ ↦ 1, mem_unitCube_iff.2 fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ zero_lt_one⟩,
    fun _ hx _ hz ↦ mem_unitCube_iff.2 fun i ↦
      ⟨(hz i).1, (hz i).2.trans (mem_unitCube_iff.1 hx i).2⟩⟩

/-- Non-tautology witness: on any nonempty index type `V`, the singleton `{0}` is not a convex
corner. -/
theorem not_isConvexCorner_singleton_zero {V : Type*} [Nonempty V] :
    ¬ IsConvexCorner ({(0 : V → ℝ)} : Set (V → ℝ)) := by
  rintro hC
  obtain ⟨x, hx, hpos⟩ := hC.exists_pos
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hlt := hpos i₀
  rw [Set.mem_singleton_iff.1 hx, Pi.zero_apply] at hlt
  exact lt_irrefl 0 hlt

end UnitCubeAndCorner

/-! ### Antiblockers -/

section Antiblocker

variable {V : Type*} [Fintype V]

/-- The *antiblocker* of a set $C \subseteq \mathbb{R}^V$, defined by
$C^\ast := \{y \in \mathbb{R}_+^V \mid \forall x \in C,\ \sum_i x_i y_i \le 1\}$. -/
@[expose] def antiblocker (C : Set (V → ℝ)) : Set (V → ℝ) :=
  {y : V → ℝ | (∀ i, 0 ≤ y i) ∧ ∀ x ∈ C, ∑ i, x i * y i ≤ 1}

/-- Defining formula of `antiblocker`. -/
theorem antiblocker_def (C : Set (V → ℝ)) :
    antiblocker C = {y : V → ℝ | (∀ i, 0 ≤ y i) ∧ ∀ x ∈ C, ∑ i, x i * y i ≤ 1} := rfl

/-- Membership characterization of `antiblocker C`. -/
@[grind =] theorem mem_antiblocker_iff {C : Set (V → ℝ)} {y : V → ℝ} :
    y ∈ antiblocker C ↔ (∀ i, 0 ≤ y i) ∧ ∀ x ∈ C, ∑ i, x i * y i ≤ 1 := Iff.rfl

/-- Antiblocking is order-reversing with respect to subset inclusion. -/
theorem antiblocker_anti {C D : Set (V → ℝ)} (h : C ⊆ D) :
    antiblocker D ⊆ antiblocker C := fun _ hy ↦ ⟨hy.1, fun x hx ↦ hy.2 x (h hx)⟩

/-- Every subset of $\mathbb{R}_+^V$ is contained in its double antiblocker. -/
theorem subset_antiblocker_antiblocker {C : Set (V → ℝ)} (hC : ∀ x ∈ C, ∀ i, 0 ≤ x i) :
    C ⊆ antiblocker (antiblocker C) := fun x hx ↦
  ⟨hC x hx, fun y hy ↦ by simpa only [mul_comm] using hy.2 x hx⟩

/-- The antiblocker of any subset of $\mathbb{R}_+^V$ is downward-closed in $\mathbb{R}_+^V$. -/
theorem antiblocker_down_closed {C : Set (V → ℝ)} (hC : ∀ x ∈ C, ∀ i, 0 ≤ x i)
    {y : V → ℝ} (hy : y ∈ antiblocker C) {z : V → ℝ} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ y i) :
    z ∈ antiblocker C :=
  ⟨fun i ↦ (hz i).1, fun x hx ↦
    (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hz i).2 (hC x hx i)).trans (hy.2 x hx)⟩

private lemma exists_coord_upper_bound {W : Type*} [Finite W] {C : Set (W → ℝ)} (hC : IsCompact C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ C, ∀ i, x i ≤ M := by
  let _ := Fintype.ofFinite W
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : W → ℝ)
  refine ⟨max R 1, le_max_right R 1, fun x hx i ↦ ?_⟩
  have hnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  exact ((le_abs_self (x i)).trans (norm_le_pi_norm x i)).trans (hnorm.trans (le_max_left R 1))

/-- The antiblocker of any subset is closed. -/
theorem isClosed_antiblocker (C : Set (V → ℝ)) : IsClosed (antiblocker C) := by
  rw [show antiblocker C =
      (⋂ i : V, {y : V → ℝ | 0 ≤ y i}) ∩ ⋂ x ∈ C, {y : V → ℝ | ∑ i, x i * y i ≤ 1} by
    ext y; simp [mem_antiblocker_iff]]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_biInter fun x _ ↦ isClosed_le
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)) continuous_const)

/-- The antiblocker of a convex corner is compact. -/
theorem IsConvexCorner.isCompact_antiblocker {C : Set (V → ℝ)} (hC : IsConvexCorner C) :
    IsCompact (antiblocker C) := by
  obtain ⟨x₀, hx₀, hpos⟩ := hC.exists_pos
  have hsub : antiblocker C ⊆ Set.pi Set.univ (fun i ↦ Set.Icc 0 (x₀ i)⁻¹) := fun y hy i _ ↦ by
    refine ⟨hy.1 i, ?_⟩
    have hle : x₀ i * y i ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hpos j).le (hy.1 j)) (Finset.mem_univ i)).trans
        (hy.2 x₀ hx₀)
    simpa [inv_mul_cancel_left₀ (hpos i).ne'] using
      mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (hpos i).le)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_antiblocker C) hsub

/-- The antiblocker of a convex corner is closed. -/
theorem IsConvexCorner.isClosed_antiblocker {C : Set (V → ℝ)} (hC : IsConvexCorner C) :
    IsClosed (antiblocker C) := hC.isCompact_antiblocker.isClosed

/-- The antiblocker of any subset is convex over $\mathbb{R}$. -/
theorem convex_antiblocker (C : Set (V → ℝ)) : Convex ℝ (antiblocker C) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hy₁.1 i)) (mul_nonneg hb (hy₂.1 i)), fun x hx ↦ ?_⟩
  have hsum : ∑ i, x i * (a * y₁ i + b * y₂ i) =
      a * ∑ i, x i * y₁ i + b * ∑ i, x i * y₂ i := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsum, hab] using
    add_le_add (mul_le_mul_of_nonneg_left (hy₁.2 x hx) ha)
      (mul_le_mul_of_nonneg_left (hy₂.2 x hx) hb)

/-- The antiblocker of a convex corner is again a convex corner. -/
theorem IsConvexCorner.isConvexCorner_antiblocker {C : Set (V → ℝ)} (hC : IsConvexCorner C) :
    IsConvexCorner (antiblocker C) := by
  obtain ⟨M, hM1, hM⟩ := exists_coord_upper_bound hC.isCompact
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  set N : ℝ := (Fintype.card V : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  refine ⟨hC.isCompact_antiblocker, convex_antiblocker C, fun _ hy ↦ hy.1, ?_,
    fun _ hy _ hz ↦ antiblocker_down_closed hC.nonneg hy hz⟩
  refine ⟨fun _ ↦ (M * N)⁻¹, ⟨fun _ ↦ inv_nonneg.2 (mul_pos hM_pos hN_pos).le, fun x hx ↦ ?_⟩,
    fun _ ↦ inv_pos.2 (mul_pos hM_pos hN_pos)⟩
  calc ∑ i : V, x i * (M * N)⁻¹
      ≤ ∑ _i : V, M * (M * N)⁻¹ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hM x hx i) (inv_nonneg.2 (mul_pos hM_pos hN_pos).le)
    _ = (Fintype.card V : ℝ) / N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hM_pos.ne']
    _ ≤ 1 := (div_le_one hN_pos).2 (by simp [N])

end Antiblocker

/-! ### Support functions of convex corners -/

section CornerSupportFun

variable {V : Type*} [Fintype V]

/-- The real-valued *support function* of a set $C \subseteq \mathbb{R}^V$ at $w \in \mathbb{R}^V$,
defined by $\sigma_C(w) := \sup_{x \in C} \sum_i w_i x_i$. -/
@[expose] noncomputable def cornerSupportFun (C : Set (V → ℝ)) (w : V → ℝ) : ℝ :=
  sSup ((fun x : V → ℝ ↦ ∑ i, w i * x i) '' C)

/-- Defining formula of `cornerSupportFun`. -/
theorem cornerSupportFun_def (C : Set (V → ℝ)) (w : V → ℝ) :
    cornerSupportFun C w = sSup ((fun x : V → ℝ ↦ ∑ i, w i * x i) '' C) := rfl

private lemma continuous_sum_mul (w : V → ℝ) :
    Continuous (fun x : V → ℝ ↦ ∑ i, w i * x i) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)

private lemma bddAbove_sum_mul_image {C : Set (V → ℝ)} (hC : IsCompact C) (w : V → ℝ) :
    BddAbove ((fun x : V → ℝ ↦ ∑ i, w i * x i) '' C) :=
  (hC.image (continuous_sum_mul w)).bddAbove

/-- The support function of a convex corner is attained at some point of the corner. -/
theorem IsConvexCorner.exists_mem_cornerSupportFun_eq {C : Set (V → ℝ)} (hC : IsConvexCorner C)
    (w : V → ℝ) : ∃ x ∈ C, ∑ i, w i * x i = cornerSupportFun C w := by
  obtain ⟨x, hx, hmax⟩ :=
    hC.isCompact.exists_isMaxOn hC.nonempty (continuous_sum_mul w).continuousOn
  exact ⟨x, hx, le_antisymm (le_csSup (bddAbove_sum_mul_image hC.isCompact w) ⟨x, hx, rfl⟩)
    (csSup_le (hC.nonempty.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy))⟩

/-- Every element of a convex corner bounds `cornerSupportFun` from below. -/
theorem le_cornerSupportFun {C : Set (V → ℝ)} (hC : IsConvexCorner C) {x : V → ℝ} (hx : x ∈ C)
    (w : V → ℝ) : ∑ i, w i * x i ≤ cornerSupportFun C w :=
  le_csSup (bddAbove_sum_mul_image hC.isCompact w) ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `cornerSupportFun` for a convex corner. -/
theorem cornerSupportFun_le_iff {C : Set (V → ℝ)} (hC : IsConvexCorner C) {w : V → ℝ} {r : ℝ} :
    cornerSupportFun C w ≤ r ↔ ∀ x ∈ C, ∑ i, w i * x i ≤ r := by
  rw [cornerSupportFun_def, csSup_le_iff (bddAbove_sum_mul_image hC.isCompact w)
    (hC.nonempty.image _)]
  exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h x hx⟩

/-- The support function of a convex corner is nonnegative everywhere. -/
theorem cornerSupportFun_nonneg {C : Set (V → ℝ)} (hC : IsConvexCorner C) (w : V → ℝ) :
    0 ≤ cornerSupportFun C w := by
  simpa using le_cornerSupportFun hC hC.zero_mem w

/-- Monotonicity of `cornerSupportFun` in the weight vector. -/
theorem cornerSupportFun_mono {C : Set (V → ℝ)} (hC : IsConvexCorner C) {w₁ w₂ : V → ℝ}
    (h : ∀ i, w₁ i ≤ w₂ i) : cornerSupportFun C w₁ ≤ cornerSupportFun C w₂ :=
  (cornerSupportFun_le_iff hC).2 fun x hx ↦
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h i) (hC.nonneg x hx i)).trans
      (le_cornerSupportFun hC hx w₂)

/-- The support function vanishes at the zero weight vector. -/
@[simp] theorem cornerSupportFun_zero (C : Set (V → ℝ)) : cornerSupportFun C 0 = 0 := by
  rw [cornerSupportFun_def]
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  · have himg : (fun x : V → ℝ ↦ ∑ i, (0 : V → ℝ) i * x i) '' C = {0} := by
      ext r
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Set.mem_image,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ let ⟨x, hx⟩ := hne; ⟨x, hx, hr.symm⟩⟩
    rw [himg, csSup_singleton]

/-- Positive homogeneity of `cornerSupportFun` in the weight vector. -/
theorem cornerSupportFun_smul {C : Set (V → ℝ)} (hC : IsConvexCorner C) {c : ℝ} (hc : 0 ≤ c)
    (w : V → ℝ) : cornerSupportFun C (c • w) = c * cornerSupportFun C w := by
  obtain ⟨x, hx, hx_eq⟩ := hC.exists_mem_cornerSupportFun_eq w
  have hmul : ∀ y : V → ℝ, ∑ i, (c • w) i * y i = c * ∑ i, w i * y i := fun y ↦ by
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  exact le_antisymm
    ((cornerSupportFun_le_iff hC).2 fun y hy ↦
      hmul y ▸ mul_le_mul_of_nonneg_left (le_cornerSupportFun hC hy w) hc)
    (by rw [← hx_eq, ← hmul]; exact le_cornerSupportFun hC hx (c • w))

/-- Subadditivity of `cornerSupportFun` in the weight vector. -/
theorem cornerSupportFun_add_le {C : Set (V → ℝ)} (hC : IsConvexCorner C) (w₁ w₂ : V → ℝ) :
    cornerSupportFun C (w₁ + w₂) ≤ cornerSupportFun C w₁ + cornerSupportFun C w₂ :=
  (cornerSupportFun_le_iff hC).2 fun x hx ↦ by
    rw [show ∑ i, (w₁ + w₂) i * x i = ∑ i, w₁ i * x i + ∑ i, w₂ i * x i by
      simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]]
    exact add_le_add (le_cornerSupportFun hC hx w₁) (le_cornerSupportFun hC hx w₂)

/-- Positive-part invariance of `cornerSupportFun` for a convex corner: replacing negative
weights with `0` does not change the support value. -/
theorem IsConvexCorner.cornerSupportFun_max_zero {C : Set (V → ℝ)} (hC : IsConvexCorner C)
    (w : V → ℝ) : cornerSupportFun C (fun i ↦ max (w i) 0) = cornerSupportFun C w := by
  classical
  refine le_antisymm ((cornerSupportFun_le_iff hC).2 fun x hx ↦ ?_)
    (cornerSupportFun_mono hC fun i ↦ le_max_left (w i) 0)
  let x' : V → ℝ := fun i ↦ if 0 ≤ w i then x i else 0
  have hx' : x' ∈ C := hC.down_closed x hx x' fun i ↦ by
    simp only [x']; split_ifs
    · exact ⟨hC.nonneg x hx i, le_rfl⟩
    · exact ⟨le_rfl, hC.nonneg x hx i⟩
  rw [show ∑ i, max (w i) 0 * x i = ∑ i, w i * x' i from Finset.sum_congr rfl fun i _ ↦ by
    simp only [x']; split_ifs with h
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h), zero_mul, mul_zero]]
  exact le_cornerSupportFun hC hx' w

/-- Characterization of antiblocker membership via `cornerSupportFun`. -/
theorem IsConvexCorner.mem_antiblocker_iff_cornerSupportFun_le_one {C : Set (V → ℝ)}
    (hC : IsConvexCorner C) {y : V → ℝ} :
    y ∈ antiblocker C ↔ (∀ i, 0 ≤ y i) ∧ cornerSupportFun C y ≤ 1 := by
  rw [mem_antiblocker_iff, cornerSupportFun_le_iff hC]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ by simp only [mul_comm]

end CornerSupportFun

/-! ### Entropy splitting theorem -/

section EntropySplitting

private lemma entropy_max_gt_eps {V : Type*} {S : Finset V} (hS_ne : S.Nonempty)
    {p x₀ xStar : V → ℝ} {M ε : ℝ} (hp : ∀ i, 0 ≤ p i) (hsum_S : ∑ i ∈ S, p i = 1)
    (hM1 : 1 ≤ M) (hMx : ∀ i, xStar i ≤ M) (hε_pos : 0 < ε) (hε_one : ε ≤ 1)
    (hε_exp : ε ≤ Real.exp (((∑ i ∈ S, p i * Real.log (x₀ i)) - Real.log M) /
      S.inf' hS_ne p - 1))
    (hpMin_pos : 0 < S.inf' hS_ne p) (hxStar_ge : ∀ i ∈ S, ε ≤ xStar i)
    (hxStar_max : ∑ i ∈ S, p i * Real.log (x₀ i) ≤ ∑ i ∈ S, p i * Real.log (xStar i)) :
    ∀ i ∈ S, ε < xStar i := by
  classical
  intro i₀ hi₀
  by_contra hle; push Not at hle
  set pMin := S.inf' hS_ne p
  set F₀ := ∑ i ∈ S, p i * Real.log (x₀ i)
  have hlog_ε_le : Real.log ε ≤ (F₀ - Real.log M) / pMin - 1 := by
    rw [← Real.log_exp ((F₀ - Real.log M) / pMin - 1)]
    exact Real.log_le_log hε_pos hε_exp
  have hF_le : ∑ i ∈ S, p i * Real.log (xStar i) ≤ p i₀ * Real.log ε + Real.log M := by
    rw [← Finset.add_sum_erase S (fun j ↦ p j * Real.log (xStar j)) hi₀]
    have h1 := mul_le_mul_of_nonneg_left
      (Real.log_le_log (hε_pos.trans_le (hxStar_ge i₀ hi₀)) hle) (hp i₀)
    have h2 : ∑ j ∈ S.erase i₀, p j * Real.log (xStar j) ≤
        (∑ j ∈ S.erase i₀, p j) * Real.log M := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
        (Real.log_le_log (hε_pos.trans_le (hxStar_ge j (Finset.mem_of_mem_erase hj))) (hMx j))
        (hp j)
    have h3 : (∑ j ∈ S.erase i₀, p j) * Real.log M ≤ Real.log M :=
      (mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i₀ S) fun j _ _ ↦ hp j)
        (Real.log_nonneg hM1)).trans_eq (by rw [hsum_S, one_mul])
    linarith
  have h4 := mul_le_mul_of_nonpos_right (Finset.inf'_le p hi₀) (Real.log_nonpos hε_pos.le hε_one)
  have h5 : pMin * Real.log ε ≤ F₀ - Real.log M - pMin :=
    (mul_le_mul_of_nonneg_left hlog_ε_le hpMin_pos.le).trans_eq
      (by rw [mul_sub, mul_div_cancel₀ _ hpMin_pos.ne', mul_one])
  linarith

private lemma entropy_first_order_le {V : Type*} {C : Set (V → ℝ)} (hC : IsConvexCorner C)
    {S : Finset V} (hS_ne : S.Nonempty) {p xStar z : V → ℝ} {ε : ℝ}
    (hsum_S : ∑ i ∈ S, p i = 1) (hε_pos : 0 < ε) (hxStar_C : xStar ∈ C) (hz : z ∈ C)
    (hxStar_gt : ∀ i ∈ S, ε < xStar i)
    (hmax : ∀ x ∈ C, (∀ i ∈ S, ε ≤ x i) →
      ∑ i ∈ S, p i * Real.log (x i) ≤ ∑ i ∈ S, p i * Real.log (xStar i)) :
    ∑ i ∈ S, z i * (p i / xStar i) ≤ 1 := by
  let xMin : ℝ := S.inf' hS_ne xStar
  have hxMin_gt : ε < xMin := (Finset.lt_inf'_iff hS_ne).2 hxStar_gt
  have hxMin_pos : 0 < xMin := hε_pos.trans hxMin_gt
  let δ : ℝ := (xMin - ε) / xMin
  have hδ_pos : 0 < δ := div_pos (sub_pos.2 hxMin_gt) hxMin_pos
  have hδ_lt_one : δ < 1 := (div_lt_one hxMin_pos).2 (by linarith)
  let g : ℝ → ℝ := fun t ↦ ∑ i ∈ S, p i * Real.log ((1 - t) * xStar i + t * z i)
  have hg_le : ∀ t ∈ Set.Ioo 0 δ, g t ≤ g 0 := fun t ⟨ht0, htδ⟩ ↦ by
    have hconv : (1 - t) • xStar + t • z ∈ C :=
      hC.convex hxStar_C hz (sub_nonneg.2 (htδ.le.trans hδ_lt_one.le)) ht0.le (sub_add_cancel 1 t)
    have hge : ∀ i ∈ S, ε ≤ ((1 - t) • xStar + t • z) i := fun i hi ↦ by
      have hxi_pos : 0 < xStar i := hε_pos.trans (hxStar_gt i hi)
      have h1t : ε / xStar i ≤ 1 - t := by
        have h1 := div_le_div_of_nonneg_left hε_pos.le hxMin_pos (Finset.inf'_le xStar hi)
        have h2 : 1 - δ = ε / xMin := by simp only [δ]; field_simp [hxMin_pos.ne']; ring
        linarith
      have hmul : ε ≤ (1 - t) * xStar i := by
        simpa [div_mul_cancel₀ _ hxi_pos.ne'] using mul_le_mul_of_nonneg_right h1t hxi_pos.le
      have htz : 0 ≤ t * z i := mul_nonneg ht0.le (hC.nonneg z hz i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    simpa [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hmax _ hconv hge
  let D : ℝ := ∑ i ∈ S, p i * ((z i - xStar i) / xStar i)
  have hderiv : HasDerivAt g D 0 := by
    have hterm : ∀ i ∈ S, HasDerivAt
        (fun t : ℝ ↦ p i * Real.log ((1 - t) * xStar i + t * z i))
        (p i * ((z i - xStar i) / xStar i)) 0 := fun i hi ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * xStar i + t * z i) (z i - xStar i) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * xStar i) (-xStar i) 0 := by
          simpa using
            ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const (xStar i)
        have h2 : HasDerivAt (fun t : ℝ ↦ t * z i) (z i) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (z i)
        convert h1.add h2 using 1; ring
      have hval : (1 - (0 : ℝ)) * xStar i + 0 * z i ≠ 0 := by
        simpa using (hε_pos.trans (hxStar_gt i hi)).ne'
      simpa using (hlin.log hval).const_mul (p i)
    exact HasDerivAt.fun_sum hterm
  have hD_nonpos : D ≤ 0 := by
    have hslope : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 D) := by
      have h := hasDerivWithinAt_iff_tendsto_slope.1 (hderiv.hasDerivWithinAt (s := Set.Ioi 0))
      rwa [Set.sdiff_singleton_eq_self (lt_irrefl (0 : ℝ))] at h
    refine le_of_tendsto hslope (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ_pos) fun t ht ↦ ?_)
    change slope g 0 t ≤ 0
    rw [slope_def_field, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hg_le t ht)) ht.1.le
  have hD_eq : D = (∑ i ∈ S, z i * (p i / xStar i)) - 1 := by
    rw [← hsum_S, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : xStar i ≠ 0 := (hε_pos.trans (hxStar_gt i hi)).ne'
    field_simp [hne]
  linarith

variable {V : Type*} [Fintype V]

/-- **Csiszár–Körner–Lovász–Marton–Simonyi entropy splitting theorem**: for every convex corner
$C \subseteq \mathbb{R}_+^V$ and every probability distribution $p$ on $V$, there exist
$x \in C$ and $y \in C^\ast$ such that $x_i y_i = p_i$ for all $i \in V$. -/
theorem IsConvexCorner.exists_antiblocker_mul_eq {C : Set (V → ℝ)} (hC : IsConvexCorner C)
    {p : V → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∃ x ∈ C, ∃ y ∈ antiblocker C, ∀ i, x i * y i = p i := by
  classical
  let S : Finset V := Finset.univ.filter (fun i ↦ 0 < p i)
  have hp_pos : ∀ i ∈ S, 0 < p i := fun i hi ↦ (Finset.mem_filter.1 hi).2
  have hp_zero : ∀ i ∉ S, p i = 0 := fun i hi ↦
    le_antisymm (not_lt.1 fun hlt ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩)) (hp i)
  have hsum_S : ∑ i ∈ S, p i = 1 := by
    rw [← hsum]; exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ hp_zero i hi
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at hsum_S; norm_num at hsum_S
  obtain ⟨x₀, hx₀, hx₀_pos⟩ := hC.exists_pos
  obtain ⟨M, hM1, hM⟩ := exists_coord_upper_bound hC.isCompact
  let F : (V → ℝ) → ℝ := fun x ↦ ∑ i ∈ S, p i * Real.log (x i)
  have hpMin_pos : 0 < S.inf' hS_ne p := (Finset.lt_inf'_iff hS_ne).2 hp_pos
  have hx₀Min_pos : 0 < S.inf' hS_ne x₀ := (Finset.lt_inf'_iff hS_ne).2 fun i _ ↦ hx₀_pos i
  let ε : ℝ := min (S.inf' hS_ne x₀ / 2)
    (min 1 (Real.exp ((F x₀ - Real.log M) / S.inf' hS_ne p - 1)))
  have hε_pos : 0 < ε := lt_min (half_pos hx₀Min_pos) (lt_min zero_lt_one (Real.exp_pos _))
  let K : Set (V → ℝ) := C ∩ ⋂ i ∈ S, {x : V → ℝ | ε ≤ x i}
  have hK_compact : IsCompact K := hC.isCompact.inter_right
    (isClosed_biInter fun i _ ↦ isClosed_le continuous_const (continuous_apply i))
  have hx₀_K : x₀ ∈ K := ⟨hx₀, Set.mem_iInter₂.2 fun i hi ↦
    ((min_le_left _ _).trans (half_lt_self hx₀Min_pos).le).trans (Finset.inf'_le x₀ hi)⟩
  have hF_cont : ContinuousOn F K := continuousOn_finsetSum S fun i hi ↦
    continuousOn_const.mul fun x hx ↦
      (ContinuousAt.comp (g := Real.log) (f := fun y : V → ℝ ↦ y i)
        (Real.continuousAt_log (hε_pos.trans_le (Set.mem_iInter₂.1 hx.2 i hi)).ne')
        (continuous_apply i).continuousAt).continuousWithinAt
  obtain ⟨xStar, hxStar_K, hxStar_max⟩ := hK_compact.exists_isMaxOn ⟨x₀, hx₀_K⟩ hF_cont
  have hxStar_gt : ∀ i ∈ S, ε < xStar i :=
    entropy_max_gt_eps hS_ne hp hsum_S hM1 (hM xStar hxStar_K.1) hε_pos
      ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
      hpMin_pos (fun i hi ↦ Set.mem_iInter₂.1 hxStar_K.2 i hi) (hxStar_max hx₀_K)
  let y : V → ℝ := fun i ↦ if i ∈ S then p i / xStar i else 0
  refine ⟨xStar, hxStar_K.1, y, ⟨fun i ↦ ?_, fun z hz ↦ ?_⟩, fun i ↦ ?_⟩
  · simp only [y]; split_ifs with hi
    · exact div_nonneg (hp i) (hε_pos.trans (hxStar_gt i hi)).le
    · exact le_rfl
  · rw [show ∑ i, z i * y i = ∑ i ∈ S, z i * (p i / xStar i) by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [y, hi]
      · intro i _ hi; simp [y, hi]]
    exact entropy_first_order_le hC hS_ne hsum_S hε_pos hxStar_K.1 hz hxStar_gt
      fun x hx hxge ↦ hxStar_max ⟨hx, Set.mem_iInter₂.2 hxge⟩
  · simp only [y]; split_ifs with hi
    · exact mul_div_cancel₀ (p i) (hε_pos.trans (hxStar_gt i hi)).ne'
    · rw [mul_zero, hp_zero i hi]

/-- Strictly positive form of the Csiszár–Körner–Lovász–Marton–Simonyi entropy splitting theorem:
when `p` is coordinatewise strictly positive, both witnesses `x ∈ C` and `y ∈ antiblocker C` are
coordinatewise strictly positive. -/
theorem IsConvexCorner.exists_pos_antiblocker_mul_eq {C : Set (V → ℝ)} (hC : IsConvexCorner C)
    {p : V → ℝ} (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) :
    ∃ x ∈ C, ∃ y ∈ antiblocker C, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧ ∀ i, x i * y i = p i := by
  obtain ⟨x, hx, y, hy, hmul⟩ := hC.exists_antiblocker_mul_eq (fun i ↦ (hp i).le) hsum
  refine ⟨x, hx, y, hy, fun i ↦ ?_, fun i ↦ ?_, hmul⟩
  · refine lt_of_le_of_ne (hC.nonneg x hx i) fun h0 ↦ ?_
    have := hmul i; rw [← h0, zero_mul] at this; linarith [hp i]
  · refine lt_of_le_of_ne (hy.1 i) fun h0 ↦ ?_
    have := hmul i; rw [← h0, mul_zero] at this; linarith [hp i]

end EntropySplitting

/-! ### Box-capped support function splitting -/

section BoxSupportSplitting

variable {V : Type*} [Fintype V]

private lemma cornerSupportFun_smul_inter_unitCube_le {C : Set (V → ℝ)} (hC : IsConvexCorner C)
    {k : ℝ} (hk : 0 < k) {w a : V → ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ w i) :
    cornerSupportFun ((k • C) ∩ unitCube V) w ≤ k * cornerSupportFun C a + ∑ i, (w i - a i) := by
  refine (cornerSupportFun_le_iff (hC.smul_inter_unitCube hk)).2 fun x hx ↦ ?_
  obtain ⟨⟨y, hy, rfl⟩, hx_cube⟩ := hx
  rw [show ∑ i, w i * (k • y) i = k * ∑ i, a i * y i + ∑ i, (w i - a i) * (k • y) i by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring]
  refine add_le_add (mul_le_mul_of_nonneg_left (le_cornerSupportFun hC hy a) hk.le)
    (Finset.sum_le_sum fun i _ ↦ ?_)
  simpa using mul_le_mul_of_nonneg_left (mem_unitCube_iff.1 hx_cube i).2 (sub_nonneg.2 (ha i).2)

private lemma convex_epigraph_charIndicator_sub_linear {S : Set (V → ℝ)} (hS : Convex ℝ S)
    (w : V → ℝ) :
    Convex ℝ {p : (V → ℝ) × ℝ |
      VariationalAnalysis.charIndicator S p.1 + ((-(∑ i, w i * p.1 i) : ℝ) : EReal) ≤
        (p.2 : EReal)} := by
  intro p hp q hq c₁ c₂ hc₁ hc₂ hc₁₂
  have hmem : ∀ u : (V → ℝ) × ℝ,
      VariationalAnalysis.charIndicator S u.1 + ((-(∑ i, w i * u.1 i) : ℝ) : EReal) ≤
        (u.2 : EReal) → u.1 ∈ S ∧ -(∑ i, w i * u.1 i) ≤ u.2 := fun u hu ↦ by
    have hu_mem : u.1 ∈ S := by
      by_contra hnot
      rw [VariationalAnalysis.charIndicator_of_notMem hnot,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hu
      exact EReal.coe_ne_top u.2 hu
    exact ⟨hu_mem, EReal.coe_le_coe_iff.1
      (by simpa [VariationalAnalysis.charIndicator_of_mem hu_mem] using hu)⟩
  obtain ⟨hp_mem, hp_le⟩ := hmem p hp
  obtain ⟨hq_mem, hq_le⟩ := hmem q hq
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, VariationalAnalysis.charIndicator_of_mem (hS hp_mem hq_mem hc₁ hc₂ hc₁₂),
    zero_add, EReal.coe_le_coe_iff]
  have hlin : -(∑ i, w i * (c₁ * p.1 i + c₂ * q.1 i)) =
      c₁ * (-(∑ i, w i * p.1 i)) + c₂ * (-(∑ i, w i * q.1 i)) := by
    simp only [mul_add, Finset.sum_add_distrib, neg_add, mul_neg, Finset.mul_sum]
    congr 1 <;> congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlin] using
    add_le_add (mul_le_mul_of_nonneg_left hp_le hc₁) (mul_le_mul_of_nonneg_left hq_le hc₂)

/-- **Box-capped support function splitting (attainment)**: for any convex corner $C$, scaling
factor $k > 0$, and nonnegative weight vector $w \in \mathbb{R}_+^V$, there exists
$0 \le a \le w$ achieving
$\sigma_{(k C) \cap [0,1]^V}(w) = k \sigma_C(a) + \sum_i (w_i - a_i)$. -/
theorem IsConvexCorner.exists_cornerSupportFun_smul_inter_unitCube_eq {C : Set (V → ℝ)}
    (hC : IsConvexCorner C) {k : ℝ} (hk : 0 < k) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∃ a : V → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ w i) ∧
      cornerSupportFun ((k • C) ∩ unitCube V) w =
        k * cornerSupportFun C a + ∑ i, (w i - a i) := by
  classical
  let f : (V → ℝ) → EReal :=
    fun x ↦ VariationalAnalysis.charIndicator (k • C) x + ((-(∑ i, w i * x i) : ℝ) : EReal)
  let g : (V → ℝ) → EReal := VariationalAnalysis.charIndicator (unitCube V)
  let A : (V → ℝ) →L[ℝ] (V → ℝ) := ContinuousLinearMap.id ℝ (V → ℝ)
  have hf_bot : ∀ x, f x ≠ ⊥ := fun x ↦
    EReal.add_ne_bot_iff.2 ⟨VariationalAnalysis.charIndicator_ne_bot _ _, EReal.coe_ne_bot _⟩
  have hg_bot : ∀ y, g y ≠ ⊥ := fun y ↦ VariationalAnalysis.charIndicator_ne_bot _ _
  have hq : TauCeti.HasFenchelQualification f g A := by
    rw [TauCeti.hasFenchelQualification_iff]
    refine ⟨hf_bot, hg_bot, ?_⟩
    obtain ⟨xPos, hxPos, hpos⟩ := hC.exists_pos
    let x₀ : V → ℝ := fun i ↦ min (k * xPos i) (1 / 2)
    have hx₀_kC : x₀ ∈ k • C := ⟨k⁻¹ • x₀, hC.down_closed xPos hxPos (k⁻¹ • x₀) fun i ↦
      ⟨mul_nonneg (inv_nonneg.2 hk.le) (le_min (mul_nonneg hk.le (hpos i).le) (by norm_num)),
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.2 hk.le)).trans_eq
          (inv_mul_cancel_left₀ hk.ne' (xPos i))⟩,
      by ext i; simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hk.ne']⟩
    refine ⟨x₀, Set.pi Set.univ (fun _ ↦ Set.Ioo (0 : ℝ) 1), 0,
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds fun i _ ↦
        ⟨lt_min (mul_pos hk (hpos i)) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
      by simp [f, VariationalAnalysis.charIndicator_of_mem hx₀_kC], fun y hy ↦ ?_⟩
    have hy_cube : y ∈ unitCube V :=
      mem_unitCube_iff.2 fun i ↦ ⟨(hy i trivial).1.le, (hy i trivial).2.le⟩
    simp [g, VariationalAnalysis.charIndicator_of_mem hy_cube]
  set SVal : ℝ := cornerSupportFun ((k • C) ∩ unitCube V) w
  have hprimal : TauCeti.fenchelPrimalVal f g A = ((-SVal : ℝ) : EReal) := by
    obtain ⟨xOpt, hxOpt, hxOpt_eq⟩ := (hC.smul_inter_unitCube hk).exists_mem_cornerSupportFun_eq w
    refine le_antisymm ((TauCeti.fenchelPrimalVal_le f g A xOpt).trans_eq (by
      simp [f, g, A, SVal, VariationalAnalysis.charIndicator_of_mem hxOpt.1,
        VariationalAnalysis.charIndicator_of_mem hxOpt.2, hxOpt_eq]))
      (TauCeti.le_fenchelPrimalVal_iff.2 fun x ↦ ?_)
    by_cases hx1 : x ∈ k • C
    · by_cases hx2 : x ∈ unitCube V
      · simp only [f, g, A, ContinuousLinearMap.id_apply,
          VariationalAnalysis.charIndicator_of_mem hx1,
          VariationalAnalysis.charIndicator_of_mem hx2, zero_add, add_zero, EReal.coe_le_coe_iff]
        linarith [le_cornerSupportFun (hC.smul_inter_unitCube hk) ⟨hx1, hx2⟩ w]
      · simp [g, A, VariationalAnalysis.charIndicator_of_notMem hx2,
          EReal.add_top_of_ne_bot (hf_bot x)]
    · simp [f, VariationalAnalysis.charIndicator_of_notMem hx1,
        EReal.top_add_of_ne_bot (hg_bot (A x))]
  obtain ⟨yStar, _, hdual⟩ := TauCeti.exists_fenchelDual_attainment
    (convex_epigraph_charIndicator_sub_linear (hC.convex.smul k) w)
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.2 (convex_unitCube V)) hq
    (hprimal.symm ▸ EReal.coe_ne_bot (-SVal))
  have hsum_conj :
      TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar.comp A) +
        TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar = (SVal : EReal) := by
    rw [hprimal] at hdual
    have hneg := congrArg Neg.neg hdual
    rw [neg_neg, ← EReal.coe_neg, neg_neg] at hneg; exact hneg.symm
  let b : V → ℝ := fun i ↦ yStar (Pi.single i (1 : ℝ))
  have hyStar_eq : ∀ x : V → ℝ, yStar x = ∑ i, b i * x i := fun x ↦ by
    conv_lhs => rw [show x = ∑ i : V, x i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hg_conj_ge : ((∑ i, max (b i) 0 : ℝ) : EReal) ≤
      TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar := by
    let xb : V → ℝ := fun i ↦ if 0 ≤ b i then 1 else 0
    have hxb : xb ∈ unitCube V := mem_unitCube_iff.2 fun i ↦ by
      simp only [xb]; split_ifs <;> norm_num
    have hval : yStar xb = ∑ i, max (b i) 0 := by
      rw [hyStar_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [xb]; split_ifs with h
        · rw [mul_one, max_eq_left h]
        · rw [mul_zero, max_eq_right (le_of_not_ge h)]
    simpa [g, VariationalAnalysis.charIndicator_of_mem hxb, hval] using
      TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing g xb yStar
  have hf_conj_ge : ((k * cornerSupportFun C (w - b) : ℝ) : EReal) ≤
      TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar.comp A) := by
    obtain ⟨yOpt, hyOpt, hyOpt_eq⟩ := hC.exists_mem_cornerSupportFun_eq (w - b)
    have hle := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f (k • yOpt)
      (-yStar.comp A)
    have hval : (-yStar.comp A) (k • yOpt) - (-(∑ i, w i * (k • yOpt) i)) =
        k * cornerSupportFun C (w - b) := by
      rw [← hyOpt_eq, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        hyStar_eq, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hf_val : f (k • yOpt) = ((-(∑ i, w i * (k • yOpt) i) : ℝ) : EReal) := by
      simp only [f, VariationalAnalysis.charIndicator_of_mem (Set.smul_mem_smul_set hyOpt),
        zero_add]
    rw [TauCeti.strongDualPairing_apply, hf_val, ← EReal.coe_sub, hval] at hle; exact hle
  have hreal_le : k * cornerSupportFun C (w - b) + ∑ i, max (b i) 0 ≤ SVal := by
    have hadd := add_le_add hf_conj_ge hg_conj_ge
    rwa [← EReal.coe_add, hsum_conj, EReal.coe_le_coe_iff] at hadd
  let a : V → ℝ := fun i ↦ min (w i) (max (w i - b i) 0)
  have ha_bounds : ∀ i, 0 ≤ a i ∧ a i ≤ w i := fun i ↦
    ⟨le_min (hw i) (le_max_right _ _), min_le_left _ _⟩
  have hsup_le : cornerSupportFun C a ≤ cornerSupportFun C (w - b) := by
    rw [← hC.cornerSupportFun_max_zero (w - b)]
    exact cornerSupportFun_mono hC fun i ↦ min_le_right _ _
  have hrem_le : ∀ i, w i - a i ≤ max (b i) 0 := fun i ↦ by
    simp only [a]
    rcases le_total (b i) 0 with hb0 | hb0
    · rw [min_eq_left ((by linarith : w i ≤ w i - b i).trans (le_max_left _ _)),
        sub_self, max_eq_right hb0]
    · rcases le_total (b i) (w i) with hbw | hwb
      · rw [max_eq_left (sub_nonneg.2 hbw), min_eq_right (by linarith), max_eq_left hb0]; linarith
      · rw [max_eq_right (sub_nonpos.2 hwb), min_eq_right (hw i), sub_zero, max_eq_left hb0]
        exact hwb
  exact ⟨a, ha_bounds, le_antisymm (cornerSupportFun_smul_inter_unitCube_le hC hk ha_bounds)
    ((add_le_add (mul_le_mul_of_nonneg_left hsup_le hk.le)
      (Finset.sum_le_sum fun i _ ↦ hrem_le i)).trans hreal_le)⟩

/-- **Box-capped support function splitting (infimum identity)**: for any convex corner $C$,
scaling factor $k > 0$, and nonnegative weight vector $w \in \mathbb{R}_+^V$,
$\sigma_{(k C) \cap [0,1]^V}(w) = \inf_{0 \le a \le w} (k \sigma_C(a) + \sum_i (w_i - a_i))$. -/
theorem IsConvexCorner.cornerSupportFun_smul_inter_unitCube {C : Set (V → ℝ)}
    (hC : IsConvexCorner C) {k : ℝ} (hk : 0 < k) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) :
    cornerSupportFun ((k • C) ∩ unitCube V) w =
      sInf {r : ℝ | ∃ a : V → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ w i) ∧
        r = k * cornerSupportFun C a + ∑ i, (w i - a i)} := by
  obtain ⟨a₀, ha₀, heq⟩ := hC.exists_cornerSupportFun_smul_inter_unitCube_eq hk hw
  have hle : ∀ r ∈ {r : ℝ | ∃ a : V → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ w i) ∧
      r = k * cornerSupportFun C a + ∑ i, (w i - a i)},
      cornerSupportFun ((k • C) ∩ unitCube V) w ≤ r := by
    rintro _ ⟨a, ha, rfl⟩; exact cornerSupportFun_smul_inter_unitCube_le hC hk ha
  exact le_antisymm (le_csInf ⟨_, a₀, ha₀, rfl⟩ hle) (csInf_le ⟨_, hle⟩ ⟨a₀, ha₀, heq⟩)

end BoxSupportSplitting

/-! ### Greatest convex minorant on $\mathbb{R}_+^V$ -/

section GreatestConvexMinorant

private lemma convex_nonneg_pi {V : Type*} : Convex ℝ {u : V → ℝ | ∀ i, 0 ≤ u i} :=
  fun _ hx _ hy _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- The *greatest convex minorant* (convex envelope) of $f : \mathbb{R}^V \to \mathbb{R}$ on
$\mathbb{R}_+^V$, defined at $w \in \mathbb{R}^V$ by
$\inf \{\sum_{j=1}^m \lambda_j f(u_j) \mid \lambda_j \ge 0,\ \sum_j \lambda_j = 1,\
u_j \in \mathbb{R}_+^V,\ \sum_j \lambda_j u_j = w\}$. -/
@[expose] noncomputable def greatestConvexMinorant {V : Type*} (f : (V → ℝ) → ℝ) (w : V → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (m : ℕ) (l : Fin m → ℝ) (u : Fin m → V → ℝ),
    (∀ j, 0 ≤ l j) ∧ (∑ j, l j = 1) ∧ (∀ j i, 0 ≤ u j i) ∧
      (∀ i, ∑ j, l j * u j i = w i) ∧ r = ∑ j, l j * f (u j)}

/-- Defining formula of `greatestConvexMinorant`. -/
theorem greatestConvexMinorant_def {V : Type*} (f : (V → ℝ) → ℝ) (w : V → ℝ) :
    greatestConvexMinorant f w =
      sInf {r : ℝ | ∃ (m : ℕ) (l : Fin m → ℝ) (u : Fin m → V → ℝ),
        (∀ j, 0 ≤ l j) ∧ (∑ j, l j = 1) ∧ (∀ j i, 0 ≤ u j i) ∧
          (∀ i, ∑ j, l j * u j i = w i) ∧ r = ∑ j, l j * f (u j)} := rfl

/-- Any valid convex combination in $\mathbb{R}_+^V$ representing `w` bounds
`greatestConvexMinorant f w` from above when the convex-combination values are bounded below. -/
theorem greatestConvexMinorant_le {V : Type*} {f : (V → ℝ) → ℝ} {w : V → ℝ}
    (hbdd : BddBelow {r : ℝ | ∃ (m : ℕ) (l : Fin m → ℝ) (u : Fin m → V → ℝ),
      (∀ j, 0 ≤ l j) ∧ (∑ j, l j = 1) ∧ (∀ j i, 0 ≤ u j i) ∧
        (∀ i, ∑ j, l j * u j i = w i) ∧ r = ∑ j, l j * f (u j)})
    {m : ℕ} (l : Fin m → ℝ) (u : Fin m → V → ℝ)
    (hl : ∀ j, 0 ≤ l j) (hl1 : ∑ j, l j = 1) (hu : ∀ j i, 0 ≤ u j i)
    (hsum : ∀ i, ∑ j, l j * u j i = w i) :
    greatestConvexMinorant f w ≤ ∑ j, l j * f (u j) :=
  csInf_le hbdd ⟨m, l, u, hl, hl1, hu, hsum, rfl⟩

/-- When `w` is nonnegative and convex-combination values are bounded below,
`greatestConvexMinorant f w ≤ f w`. -/
theorem greatestConvexMinorant_le_self {V : Type*} {f : (V → ℝ) → ℝ} {w : V → ℝ}
    (hbdd : BddBelow {r : ℝ | ∃ (m : ℕ) (l : Fin m → ℝ) (u : Fin m → V → ℝ),
      (∀ j, 0 ≤ l j) ∧ (∑ j, l j = 1) ∧ (∀ j i, 0 ≤ u j i) ∧
        (∀ i, ∑ j, l j * u j i = w i) ∧ r = ∑ j, l j * f (u j)})
    (hw : ∀ i, 0 ≤ w i) : greatestConvexMinorant f w ≤ f w := by
  simpa using greatestConvexMinorant_le hbdd (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ w)
    (fun _ ↦ zero_le_one) (by simp) (fun _ i ↦ hw i) (fun i ↦ by simp)

/-- If `f` is nonnegative on $\mathbb{R}_+^V$, then `greatestConvexMinorant f w` is nonnegative. -/
theorem greatestConvexMinorant_nonneg {V : Type*} {f : (V → ℝ) → ℝ}
    (hf : ∀ u : V → ℝ, (∀ i, 0 ≤ u i) → 0 ≤ f u) (w : V → ℝ) :
    0 ≤ greatestConvexMinorant f w :=
  Real.sInf_nonneg <| by
    rintro _ ⟨_, l, u, hl, _, hu, _, rfl⟩
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hl j) (hf (u j) (hu j))

private lemma convexOn_le_of_mem_gcmSet {V : Type*} {f g : (V → ℝ) → ℝ} {w : V → ℝ}
    (hgf : ∀ u : V → ℝ, (∀ i, 0 ≤ u i) → g u ≤ f u)
    (hg_conv : ConvexOn ℝ {u : V → ℝ | ∀ i, 0 ≤ u i} g)
    {r : ℝ} (hr : r ∈ {r : ℝ | ∃ (m : ℕ) (l : Fin m → ℝ) (u : Fin m → V → ℝ),
      (∀ j, 0 ≤ l j) ∧ (∑ j, l j = 1) ∧ (∀ j i, 0 ≤ u j i) ∧
        (∀ i, ∑ j, l j * u j i = w i) ∧ r = ∑ j, l j * f (u j)}) :
    g w ≤ r := by
  rcases hr with ⟨m, l, u, hl, hl1, hu, hsum, rfl⟩
  have hcomb : (∑ j : Fin m, l j • u j) = w := by
    ext i; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsum i
  have hjensen := hg_conv.map_sum_le (t := Finset.univ) (w := l) (p := u)
    (fun j _ ↦ hl j) hl1 (fun j _ ↦ hu j)
  rw [hcomb] at hjensen
  exact hjensen.trans <| Finset.sum_le_sum fun j _ ↦ by
    simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (hgf (u j) (hu j)) (hl j)

/-- Universality of `greatestConvexMinorant`: every convex minorant `g ≤ f` on $\mathbb{R}_+^V$
lies below `greatestConvexMinorant f` on $\mathbb{R}_+^V$. -/
theorem le_greatestConvexMinorant_of_convexOn {V : Type*} {f g : (V → ℝ) → ℝ} {w : V → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hgf : ∀ u : V → ℝ, (∀ i, 0 ≤ u i) → g u ≤ f u)
    (hg_conv : ConvexOn ℝ {u : V → ℝ | ∀ i, 0 ≤ u i} g) :
    g w ≤ greatestConvexMinorant f w :=
  le_csInf ⟨f w, 1, fun _ ↦ 1, fun _ ↦ w, fun _ ↦ zero_le_one, by simp, fun _ ↦ hw,
      fun _ ↦ by simp, by simp⟩
    fun _ hr ↦ convexOn_le_of_mem_gcmSet hgf hg_conv hr

/-- Under pointwise lower boundedness on $\mathbb{R}_+^V$, `greatestConvexMinorant f` is convex
on $\mathbb{R}_+^V$. -/
theorem convexOn_greatestConvexMinorant {V : Type*} {f : (V → ℝ) → ℝ}
    (hbdd : ∀ w : V → ℝ, (∀ i, 0 ≤ w i) →
      BddBelow {r : ℝ | ∃ (m : ℕ) (l : Fin m → ℝ) (u : Fin m → V → ℝ),
        (∀ j, 0 ≤ l j) ∧ (∑ j, l j = 1) ∧ (∀ j i, 0 ≤ u j i) ∧
          (∀ i, ∑ j, l j * u j i = w i) ∧ r = ∑ j, l j * f (u j)}) :
    ConvexOn ℝ {u : V → ℝ | ∀ i, 0 ≤ u i} (greatestConvexMinorant f) := by
  refine ⟨convex_nonneg_pi, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simp [hb1]
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simp [ha1]
  let w : V → ℝ := a • x + b • y
  have hw : ∀ i, 0 ≤ w i := convex_nonneg_pi hx hy ha hb hab
  have hpair : ∀ r₁ ∈ {r : ℝ | ∃ (m : ℕ) (l : Fin m → ℝ) (u : Fin m → V → ℝ),
      (∀ j, 0 ≤ l j) ∧ (∑ j, l j = 1) ∧ (∀ j i, 0 ≤ u j i) ∧
        (∀ i, ∑ j, l j * u j i = x i) ∧ r = ∑ j, l j * f (u j)},
      ∀ r₂ ∈ {r : ℝ | ∃ (m : ℕ) (l : Fin m → ℝ) (u : Fin m → V → ℝ),
        (∀ j, 0 ≤ l j) ∧ (∑ j, l j = 1) ∧ (∀ j i, 0 ≤ u j i) ∧
          (∀ i, ∑ j, l j * u j i = y i) ∧ r = ∑ j, l j * f (u j)},
      greatestConvexMinorant f w ≤ a * r₁ + b * r₂ := by
    rintro _ ⟨m₁, l₁, u₁, hl₁, hl₁1, hu₁, hsum₁, rfl⟩
    rintro _ ⟨m₂, l₂, u₂, hl₂, hl₂1, hu₂, hsum₂, rfl⟩
    let l : Fin (m₁ + m₂) → ℝ := Fin.addCases (fun j ↦ a * l₁ j) (fun k ↦ b * l₂ k)
    let u : Fin (m₁ + m₂) → V → ℝ := Fin.addCases u₁ u₂
    have hl : ∀ t, 0 ≤ l t :=
      Fin.addCases (fun j ↦ by simpa [l] using mul_nonneg ha (hl₁ j))
        (fun k ↦ by simpa [l] using mul_nonneg hb (hl₂ k))
    have hl1 : ∑ t, l t = 1 := by
      rw [Fin.sum_univ_add]
      simp only [l, Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, hl₁1, hl₂1,
        mul_one, hab]
    have hu : ∀ t i, 0 ≤ u t i :=
      Fin.addCases (fun j i ↦ by simpa [u] using hu₁ j i)
        (fun k i ↦ by simpa [u] using hu₂ k i)
    have hsum : ∀ i, ∑ t, l t * u t i = w i := fun i ↦ by
      rw [Fin.sum_univ_add]
      simp only [l, u, Fin.addCases_left, Fin.addCases_right, mul_assoc, ← Finset.mul_sum,
        hsum₁ i, hsum₂ i, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hval : ∑ t, l t * f (u t) = a * (∑ j, l₁ j * f (u₁ j)) + b * (∑ k, l₂ k * f (u₂ k)) := by
      rw [Fin.sum_univ_add]
      simp only [l, u, Fin.addCases_left, Fin.addCases_right, mul_assoc, ← Finset.mul_sum]
    exact hval ▸ greatestConvexMinorant_le (hbdd w hw) l u hl hl1 hu hsum
  have hstep1 : ∀ r₁ ∈ {r : ℝ | ∃ (m : ℕ) (l : Fin m → ℝ) (u : Fin m → V → ℝ),
      (∀ j, 0 ≤ l j) ∧ (∑ j, l j = 1) ∧ (∀ j i, 0 ≤ u j i) ∧
        (∀ i, ∑ j, l j * u j i = x i) ∧ r = ∑ j, l j * f (u j)},
      (greatestConvexMinorant f w - b * greatestConvexMinorant f y) / a ≤ r₁ := fun r₁ hr₁ ↦ by
    have hy_le : (greatestConvexMinorant f w - a * r₁) / b ≤ greatestConvexMinorant f y := by
      refine le_csInf ⟨f y, 1, fun _ ↦ 1, fun _ ↦ y, fun _ ↦ zero_le_one, by simp, fun _ ↦ hy,
        fun _ ↦ by simp, by simp⟩ fun r₂ hr₂ ↦ ?_
      rw [div_le_iff₀ hb_pos]
      linarith [hpair r₁ hr₁ r₂ hr₂]
    rw [div_le_iff₀ hb_pos] at hy_le
    rw [div_le_iff₀ ha_pos]
    linarith
  have hx_le : (greatestConvexMinorant f w - b * greatestConvexMinorant f y) / a ≤
      greatestConvexMinorant f x :=
    le_csInf ⟨f x, 1, fun _ ↦ 1, fun _ ↦ x, fun _ ↦ zero_le_one, by simp, fun _ ↦ hx,
      fun _ ↦ by simp, by simp⟩ hstep1
  rw [div_le_iff₀ ha_pos] at hx_le
  simpa [w, smul_eq_mul] using (by linarith :
    greatestConvexMinorant f w ≤ a * greatestConvexMinorant f x + b * greatestConvexMinorant f y)

/-- A function that is already convex on $\mathbb{R}_+^V$ equals its own greatest convex minorant
on $\mathbb{R}_+^V$. -/
theorem greatestConvexMinorant_eq_self {V : Type*} {f : (V → ℝ) → ℝ} {w : V → ℝ}
    (hf : ConvexOn ℝ {u : V → ℝ | ∀ i, 0 ≤ u i} f) (hw : ∀ i, 0 ≤ w i) :
    greatestConvexMinorant f w = f w :=
  le_antisymm
    (greatestConvexMinorant_le_self
      ⟨f w, fun _ hr ↦ convexOn_le_of_mem_gcmSet (fun _ _ ↦ le_rfl) hf hr⟩ hw)
    (le_greatestConvexMinorant_of_convexOn hw (fun _ _ ↦ le_rfl) hf)

/-- For a positively homogeneous function $f$ on $\mathbb{R}_+^V$, its greatest convex minorant
coincides with its subadditive hull
$\inf \{\sum_{j=1}^m f(u_j) \mid m \ge 1,\ u_j \ge 0,\ \sum_j u_j = w\}$. -/
theorem greatestConvexMinorant_eq_sInf_sum_of_posHom {V : Type*} {f : (V → ℝ) → ℝ}
    (hf_hom : ∀ (c : ℝ) (u : V → ℝ), 0 ≤ c → (∀ i, 0 ≤ u i) → f (c • u) = c * f u) (w : V → ℝ) :
    greatestConvexMinorant f w =
      sInf {r : ℝ | ∃ (m : ℕ) (_ : 0 < m) (u : Fin m → V → ℝ),
        (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = w i) ∧ r = ∑ j, f (u j)} := by
  rw [greatestConvexMinorant_def]
  congr 1
  ext r
  constructor
  · rintro ⟨m, l, u, hl, hl1, hu, hsum, rfl⟩
    have hm : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      subst hm0; simp at hl1
    refine ⟨m, hm, fun j ↦ l j • u j, fun j i ↦ mul_nonneg (hl j) (hu j i),
      fun i ↦ by simpa [Pi.smul_apply, smul_eq_mul] using hsum i,
      Finset.sum_congr rfl fun j _ ↦ (hf_hom (l j) (u j) (hl j) (hu j)).symm⟩
  · rintro ⟨m, hm, u, hu, hsum, rfl⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    refine ⟨m, fun _ ↦ (m : ℝ)⁻¹, fun j ↦ (m : ℝ) • u j, fun _ ↦ inv_nonneg.2 hm_pos.le,
      by simp [hm_pos.ne'], fun j i ↦ mul_nonneg hm_pos.le (hu j i), fun i ↦ ?_, ?_⟩
    · simpa [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hm_pos.ne'] using hsum i
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hf_hom (m : ℝ) (u j) hm_pos.le (hu j), inv_mul_cancel_left₀ hm_pos.ne']

/-- Every sublinear (positively homogeneous and subadditive) minorant `g ≤ f` on
$\mathbb{R}_+^V$ lies below `greatestConvexMinorant f` on $\mathbb{R}_+^V$. -/
theorem le_greatestConvexMinorant_of_posHom_subadditive {V : Type*} {f g : (V → ℝ) → ℝ}
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (hgf : ∀ u : V → ℝ, (∀ i, 0 ≤ u i) → g u ≤ f u)
    (hg_hom : ∀ (c : ℝ) (u : V → ℝ), 0 ≤ c → (∀ i, 0 ≤ u i) → g (c • u) = c * g u)
    (hg_sub : ∀ u v : V → ℝ, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → g (u + v) ≤ g u + g v) :
    g w ≤ greatestConvexMinorant f w := by
  refine le_greatestConvexMinorant_of_convexOn hw hgf ⟨convex_nonneg_pi, ?_⟩
  intro x hx y hy a b ha hb _
  calc g (a • x + b • y)
      ≤ g (a • x) + g (b • y) :=
        hg_sub (a • x) (b • y) (fun i ↦ mul_nonneg ha (hx i)) (fun i ↦ mul_nonneg hb (hy i))
    _ = a * g x + b * g y := by rw [hg_hom a x ha hx, hg_hom b y hb hy]

end GreatestConvexMinorant

end PaperLib.Optimization.ConvexCorner
