module

public import PaperLib.Algebra.VectorLattice.OrderCauchy
public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import PaperLib.Analysis.SequenceSpace.Basic
public import PaperLib.Analysis.SequenceSpace.Order
public import PaperLib.Topology.ContinuousMap.Cocompact.Order

import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Banach Lattice Structure on Convergent Sequences and Banach Limits

This module builds on the coordinatewise Banach-lattice and Kakutani abstract $M$-norm structure on
`SequenceSpace.ConvergentSeq ℝ` ($c(\mathbb{R})$) from `PaperLib.Analysis.SequenceSpace.Order` to
record its sublattice compatibility with $\ell^\infty(\mathbb{N}, \mathbb{R})$, establishes
lattice-homomorphism properties of the limit functional `cLimCLM ℝ` and the isometric inclusion
`c0ToConvergentSeqLI ℝ`, proves the failure of Dedekind $\sigma$-completeness (and of
order-continuous norm) on $c(\mathbb{R})$, and develops the unilateral left shift `lpShiftCLM` and
Banach limit functionals (`IsBanachLimit`, `exists_isBanachLimit`) on $\ell^\infty(\mathbb{N},
\mathbb{R})$.

## Main declarations

* **Banach sublattice compatibility on `ConvergentSeq ℝ`**:
  `SequenceSpace.MemConvergentSeq.sup`, `SequenceSpace.MemConvergentSeq.inf`,
  `SequenceSpace.MemConvergentSeq.abs`, `SequenceSpace.instSMulPosMonoConvergentSeq`,
  `SequenceSpace.ConvergentSeq.le_iff`, `SequenceSpace.ConvergentSeq.nonneg_iff`,
  `SequenceSpace.ConvergentSeq.coe_sup`, `SequenceSpace.ConvergentSeq.coe_inf`,
  `SequenceSpace.ConvergentSeq.coe_abs`, `SequenceSpace.ConvergentSeq.coe_posPart`,
  `SequenceSpace.ConvergentSeq.coe_negPart`.
* **Riesz-homomorphism properties and order-completeness obstructions on `ConvergentSeq ℝ`**:
  `SequenceSpace.cLimCLM_mono`, `SequenceSpace.cLimCLM_nonneg`, `SequenceSpace.cLimCLM_sup`,
  `SequenceSpace.cLimCLM_inf`, `SequenceSpace.cLimCLM_abs`,
  `SequenceSpace.c0ToConvergentSeqLI_le_iff`, `SequenceSpace.c0ToConvergentSeqLI_nonneg_iff`,
  `SequenceSpace.c0ToConvergentSeqLI_sup`, `SequenceSpace.c0ToConvergentSeqLI_inf`,
  `SequenceSpace.c0ToConvergentSeqLI_abs`,
  `SequenceSpace.not_exists_isLUB_evenIndicatorPrefix_convergentSeq`,
  `SequenceSpace.not_isDedekindSigmaComplete_convergentSeq`,
  `SequenceSpace.not_isDedekindComplete_convergentSeq`,
  `SequenceSpace.not_isMonotonicallyComplete_convergentSeq`,
  `SequenceSpace.not_hasOrderContinuousNorm_convergentSeq`.
* **Unilateral left shift and Banach limits on `lp (fun _ : ℕ ↦ ℝ) ∞`**:
  `SequenceSpace.lpShiftCLM`, `SequenceSpace.lpShiftCLM_def`, `SequenceSpace.lpShiftCLM_apply`,
  `SequenceSpace.lpShiftCLM_mono`, `SequenceSpace.lpShiftCLM_nonneg`,
  `SequenceSpace.lpShiftCLM_one`, `SequenceSpace.norm_lpShiftCLM_le_one`,
  `SequenceSpace.norm_lpShiftCLM`, `SequenceSpace.IsBanachLimit`,
  `SequenceSpace.isBanachLimit_iff`, `SequenceSpace.IsBanachLimit.mono`,
  `SequenceSpace.IsBanachLimit.abs_apply_le_apply_abs`,
  `SequenceSpace.IsBanachLimit.norm_eq_one`, `SequenceSpace.IsBanachLimit.apply_single`,
  `SequenceSpace.IsBanachLimit.apply_toLpInfty_eq_zero`,
  `SequenceSpace.IsBanachLimit.apply_convergentSeq`,
  `SequenceSpace.IsBanachLimit.apply_eq_of_tendsto`,
  `SequenceSpace.IsBanachLimit.le_apply_of_eventually_le`,
  `SequenceSpace.IsBanachLimit.apply_le_of_eventually_le`,
  `SequenceSpace.evenIndicatorLp`, `SequenceSpace.evenIndicatorLp_not_mem_convergentSeq`,
  `SequenceSpace.IsBanachLimit.apply_evenIndicatorLp`,
  `SequenceSpace.exists_isBanachLimit`, `SequenceSpace.not_isBanachLimit_evalCLM_zero`.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped ENNReal ZeroAtInfty

namespace SequenceSpace

/-! ### Section 1: Banach Sublattice Structure on `ConvergentSeq ℝ` (`c`) -/

section ConvergentSeqLattice

/-- Pointwise binary supremum preserves convergence in any topological `⊔`-semilattice with
continuous join. -/
theorem MemConvergentSeq.sup {α : Type*} [TopologicalSpace α] [SemilatticeSup α] [ContinuousSup α]
    {x y : ℕ → α} (hx : MemConvergentSeq x) (hy : MemConvergentSeq y) :
    MemConvergentSeq (x ⊔ y) := by
  obtain ⟨lx, hlx⟩ := (memConvergentSeq_def x).mp hx
  obtain ⟨ly, hly⟩ := (memConvergentSeq_def y).mp hy
  exact (memConvergentSeq_def (x ⊔ y)).mpr ⟨lx ⊔ ly, hlx.sup_nhds hly⟩

/-- Pointwise binary infimum preserves convergence in any topological `⊓`-semilattice with
continuous meet. -/
theorem MemConvergentSeq.inf {α : Type*} [TopologicalSpace α] [SemilatticeInf α] [ContinuousInf α]
    {x y : ℕ → α} (hx : MemConvergentSeq x) (hy : MemConvergentSeq y) :
    MemConvergentSeq (x ⊓ y) := by
  obtain ⟨lx, hlx⟩ := (memConvergentSeq_def x).mp hx
  obtain ⟨ly, hly⟩ := (memConvergentSeq_def y).mp hy
  exact (memConvergentSeq_def (x ⊓ y)).mpr ⟨lx ⊓ ly, hlx.inf_nhds hly⟩

/-- Pointwise lattice modulus preserves convergence in any topological lattice-ordered group. -/
theorem MemConvergentSeq.abs {α : Type*} [TopologicalSpace α] [AddGroup α] [IsTopologicalAddGroup α]
    [Lattice α] [TopologicalLattice α] {x : ℕ → α} (hx : MemConvergentSeq x) :
    MemConvergentSeq |x| := by
  obtain ⟨lx, hlx⟩ := (memConvergentSeq_def x).mp hx
  have hneg : MemConvergentSeq (-x) := (memConvergentSeq_def (-x)).mpr ⟨-lx, hlx.neg⟩
  change MemConvergentSeq (x ⊔ -x)
  exact hx.sup hneg

/-- Coordinatewise real scalar monotonicity on nonnegative vectors (`SMulPosMono`) on
`ConvergentSeq ℝ`. -/
instance instSMulPosMonoConvergentSeq : SMulPosMono ℝ (ConvergentSeq ℝ) :=
  SMulPosMono.lift Subtype.val .rfl (fun _ _ ↦ rfl) rfl

/-- Order comparison in `ConvergentSeq ℝ` holds if and only if it holds at every coordinate. -/
@[grind =]
theorem ConvergentSeq.le_iff {x y : ConvergentSeq ℝ} :
    x ≤ y ↔ ∀ n : ℕ, x.1 n ≤ y.1 n := Iff.rfl

/-- Nonnegativity in `ConvergentSeq ℝ` holds if and only if every coordinate is nonnegative. -/
@[grind =]
theorem ConvergentSeq.nonneg_iff {x : ConvergentSeq ℝ} :
    0 ≤ x ↔ ∀ n : ℕ, 0 ≤ x.1 n := Iff.rfl

/-- Coercion from `ConvergentSeq ℝ` to `lp (fun _ : ℕ ↦ ℝ) ∞` commutes with `⊔`. -/
@[simp, norm_cast, grind =]
theorem ConvergentSeq.coe_sup (x y : ConvergentSeq ℝ) :
    ((x ⊔ y : ConvergentSeq ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞) =
      (x : lp (fun _ : ℕ ↦ ℝ) ∞) ⊔ (y : lp (fun _ : ℕ ↦ ℝ) ∞) := rfl

/-- Coercion from `ConvergentSeq ℝ` to `lp (fun _ : ℕ ↦ ℝ) ∞` commutes with `⊓`. -/
@[simp, norm_cast, grind =]
theorem ConvergentSeq.coe_inf (x y : ConvergentSeq ℝ) :
    ((x ⊓ y : ConvergentSeq ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞) =
      (x : lp (fun _ : ℕ ↦ ℝ) ∞) ⊓ (y : lp (fun _ : ℕ ↦ ℝ) ∞) := rfl

/-- Coercion from `ConvergentSeq ℝ` to `lp (fun _ : ℕ ↦ ℝ) ∞` commutes with `|·|`. -/
@[simp, norm_cast, grind =]
theorem ConvergentSeq.coe_abs (x : ConvergentSeq ℝ) :
    (|x| : lp (fun _ : ℕ ↦ ℝ) ∞) = |(x : lp (fun _ : ℕ ↦ ℝ) ∞)| := rfl

/-- Coercion from `ConvergentSeq ℝ` to `lp (fun _ : ℕ ↦ ℝ) ∞` commutes with `(·)⁺`. -/
@[simp, norm_cast, grind =]
theorem ConvergentSeq.coe_posPart (x : ConvergentSeq ℝ) :
    (x⁺ : lp (fun _ : ℕ ↦ ℝ) ∞) = (x : lp (fun _ : ℕ ↦ ℝ) ∞)⁺ := rfl

/-- Coercion from `ConvergentSeq ℝ` to `lp (fun _ : ℕ ↦ ℝ) ∞` commutes with `(·)⁻`. -/
@[simp, norm_cast, grind =]
theorem ConvergentSeq.coe_negPart (x : ConvergentSeq ℝ) :
    (x⁻ : lp (fun _ : ℕ ↦ ℝ) ∞) = (x : lp (fun _ : ℕ ↦ ℝ) ∞)⁻ := rfl

/-! #### Riesz-Homomorphism Properties of `cLimCLM ℝ` and `c0ToConvergentSeqLI ℝ` -/

/-- The limit functional `cLimCLM ℝ` on `ConvergentSeq ℝ` is monotone. -/
theorem cLimCLM_mono : Monotone (cLimCLM ℝ) := fun x y hxy ↦
  le_of_tendsto_of_tendsto (tendsto_cLimCLM ℝ x) (tendsto_cLimCLM ℝ y)
    (Eventually.of_forall (ConvergentSeq.le_iff.mp hxy))

/-- The limit functional `cLimCLM ℝ` maps nonnegative convergent sequences to nonnegative reals. -/
theorem cLimCLM_nonneg {x : ConvergentSeq ℝ} (hx : 0 ≤ x) : 0 ≤ cLimCLM ℝ x := by
  simpa only [map_zero] using cLimCLM_mono hx

/-- `cLimCLM ℝ` preserves binary suprema (`Riesz homomorphism`). -/
@[simp, grind =]
theorem cLimCLM_sup (x y : ConvergentSeq ℝ) :
    cLimCLM ℝ (x ⊔ y) = cLimCLM ℝ x ⊔ cLimCLM ℝ y :=
  cLimCLM_eq_of_tendsto ℝ ((tendsto_cLimCLM ℝ x).sup_nhds (tendsto_cLimCLM ℝ y))

/-- `cLimCLM ℝ` preserves binary infima. -/
@[simp, grind =]
theorem cLimCLM_inf (x y : ConvergentSeq ℝ) :
    cLimCLM ℝ (x ⊓ y) = cLimCLM ℝ x ⊓ cLimCLM ℝ y :=
  cLimCLM_eq_of_tendsto ℝ ((tendsto_cLimCLM ℝ x).inf_nhds (tendsto_cLimCLM ℝ y))

/-- `cLimCLM ℝ` commutes with lattice modulus `|·|`. -/
@[simp, grind =]
theorem cLimCLM_abs (x : ConvergentSeq ℝ) :
    cLimCLM ℝ |x| = |cLimCLM ℝ x| :=
  cLimCLM_eq_of_tendsto ℝ (tendsto_cLimCLM ℝ x).abs

/-- The canonical isometric inclusion `c0ToConvergentSeqLI ℝ` is an order embedding. -/
@[grind =]
theorem c0ToConvergentSeqLI_le_iff {f g : C₀(ℕ, ℝ)} :
    c0ToConvergentSeqLI ℝ f ≤ c0ToConvergentSeqLI ℝ g ↔ f ≤ g := by
  simp [ZeroAtInftyContinuousMap.le_def]

/-- Nonnegativity equivalence for `c0ToConvergentSeqLI ℝ`. -/
@[grind =]
theorem c0ToConvergentSeqLI_nonneg_iff {f : C₀(ℕ, ℝ)} :
    0 ≤ c0ToConvergentSeqLI ℝ f ↔ 0 ≤ f := by
  simpa only [map_zero] using c0ToConvergentSeqLI_le_iff (f := 0) (g := f)

/-- `c0ToConvergentSeqLI ℝ` preserves binary suprema. -/
@[simp, grind =]
theorem c0ToConvergentSeqLI_sup (f g : C₀(ℕ, ℝ)) :
    c0ToConvergentSeqLI ℝ (f ⊔ g) = c0ToConvergentSeqLI ℝ f ⊔ c0ToConvergentSeqLI ℝ g := by
  ext n; simp

/-- `c0ToConvergentSeqLI ℝ` preserves binary infima. -/
@[simp, grind =]
theorem c0ToConvergentSeqLI_inf (f g : C₀(ℕ, ℝ)) :
    c0ToConvergentSeqLI ℝ (f ⊓ g) = c0ToConvergentSeqLI ℝ f ⊓ c0ToConvergentSeqLI ℝ g := by
  ext n; simp

/-- `c0ToConvergentSeqLI ℝ` commutes with lattice modulus `|·|`. -/
@[simp, grind =]
theorem c0ToConvergentSeqLI_abs (f : C₀(ℕ, ℝ)) :
    c0ToConvergentSeqLI ℝ |f| = |c0ToConvergentSeqLI ℝ f| := by
  ext n; simp

/-! #### Failure of Dedekind $\sigma$-Completeness and Order-Continuous Norm on `ConvergentSeq ℝ` -/

private theorem evenIndicatorPrefix_apply (n m : ℕ) :
    (∑ k ∈ Finset.range n, cSingle ℝ (2 * k) 1).1 m =
      if Even m ∧ m / 2 < n then 1 else 0 := by
  have hsum : ((∑ k ∈ Finset.range n, cSingle ℝ (2 * k) 1 : ConvergentSeq ℝ) :
      lp (fun _ : ℕ ↦ ℝ) ∞) =
      ∑ k ∈ Finset.range n, (cSingle ℝ (2 * k) 1 : lp (fun _ : ℕ ↦ ℝ) ∞) :=
    map_sum (ConvergentSeq ℝ).subtype _ _
  change ((∑ k ∈ Finset.range n, cSingle ℝ (2 * k) 1 : ConvergentSeq ℝ) :
      lp (fun _ : ℕ ↦ ℝ) ∞) m = _
  rw [hsum, lp.coeFn_sum, Finset.sum_apply]
  split_ifs with hm
  · obtain ⟨⟨j, rfl⟩, hj⟩ := hm
    have hj' : j < n := by omega
    rw [Finset.sum_eq_single j]
    · simp [show j + j = 2 * j by omega]
    · intro k _ hkj
      have hne : j + j ≠ 2 * k := by omega
      simp [cSingle_apply, hne]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hj') hmem
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : m ≠ 2 * k := by
      rintro rfl
      exact hm ⟨⟨k, by omega⟩, by have := Finset.mem_range.mp hk; omega⟩
    simp [cSingle_apply, hne]

/-- The bounded increasing sequence `n ↦ ∑ k ∈ Finset.range n, cSingle ℝ (2 * k) 1` in
`ConvergentSeq ℝ` admits no least upper bound in `ConvergentSeq ℝ`: any upper bound `u` must satisfy
`1 ≤ u (2 * j)` for all `j`, while minimality forces `u (2 * j + 1) ≤ 0` for all `j`, contradicting
convergence of `u`. -/
theorem not_exists_isLUB_evenIndicatorPrefix_convergentSeq :
    ¬ ∃ u : ConvergentSeq ℝ,
      IsLUB (Set.range fun n : ℕ ↦ ∑ k ∈ Finset.range n, cSingle ℝ (2 * k) 1) u := by
  rintro ⟨u, hu⟩
  let s : ℕ → ConvergentSeq ℝ := fun n ↦ ∑ k ∈ Finset.range n, cSingle ℝ (2 * k) 1
  have hu_even : ∀ j : ℕ, 1 ≤ u.1 (2 * j) := fun j ↦ by
    have hle : (s (j + 1)).1 (2 * j) ≤ u.1 (2 * j) :=
      ConvergentSeq.le_iff.mp (hu.1 ⟨j + 1, rfl⟩) (2 * j)
    have hsj : (s (j + 1)).1 (2 * j) = 1 := by
      rw [evenIndicatorPrefix_apply]
      split_ifs with h
      · rfl
      · exfalso; exact h ⟨⟨j, by omega⟩, by omega⟩
    linarith
  have hu_odd : ∀ j : ℕ, u.1 (2 * j + 1) ≤ 0 := fun j ↦ by
    let w : ConvergentSeq ℝ := u - cSingle ℝ (2 * j + 1) (u.1 (2 * j + 1))
    have hw_ub : w ∈ upperBounds (Set.range s) := by
      rintro _ ⟨n, rfl⟩
      refine ConvergentSeq.le_iff.mpr fun m ↦ ?_
      rcases eq_or_ne m (2 * j + 1) with rfl | hne
      · have hsn : (s n).1 (2 * j + 1) = 0 := by
          rw [evenIndicatorPrefix_apply]
          split_ifs with h
          · obtain ⟨⟨k, hk⟩, _⟩ := h; omega
          · rfl
        simp [w, hsn]
      · have hle : (s n).1 m ≤ u.1 m := ConvergentSeq.le_iff.mp (hu.1 ⟨n, rfl⟩) m
        simpa [w, cSingle_apply, hne] using hle
    have huw : u.1 (2 * j + 1) ≤ w.1 (2 * j + 1) :=
      ConvergentSeq.le_iff.mp (hu.2 hw_ub) (2 * j + 1)
    simpa [w] using huw
  have hlim_even : Tendsto (fun j : ℕ ↦ u.1 (2 * j)) atTop (𝓝 (cLimCLM ℝ u)) :=
    (tendsto_cLimCLM ℝ u).comp
      (StrictMono.tendsto_atTop fun a b hab ↦ by omega)
  have hlim_odd : Tendsto (fun j : ℕ ↦ u.1 (2 * j + 1)) atTop (𝓝 (cLimCLM ℝ u)) :=
    (tendsto_cLimCLM ℝ u).comp
      (StrictMono.tendsto_atTop fun a b hab ↦ by omega)
  linarith [ge_of_tendsto' hlim_even hu_even, le_of_tendsto' hlim_odd hu_odd]

/-- `ConvergentSeq ℝ` (`c`) is not Dedekind $\sigma$-complete. -/
theorem not_isDedekindSigmaComplete_convergentSeq :
    ¬ PaperLib.VectorLattice.IsDedekindSigmaComplete (ConvergentSeq ℝ) := fun h ↦ by
  let s : ℕ → ConvergentSeq ℝ := fun n ↦ ∑ k ∈ Finset.range n, cSingle ℝ (2 * k) 1
  have hbdd : BddAbove (Set.range s) := by
    refine ⟨cConstOne ℝ, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine ConvergentSeq.le_iff.mpr fun m ↦ ?_
    change (∑ k ∈ Finset.range n, cSingle ℝ (2 * k) 1).1 m ≤ (cConstOne ℝ).1 m
    rw [evenIndicatorPrefix_apply, cConstOne_apply]
    split_ifs <;> norm_num
  exact not_exists_isLUB_evenIndicatorPrefix_convergentSeq
    (PaperLib.VectorLattice.isDedekindSigmaComplete_iff_seq.mp h s hbdd)

/-- `ConvergentSeq ℝ` (`c`) is not Dedekind complete. -/
theorem not_isDedekindComplete_convergentSeq :
    ¬ PaperLib.VectorLattice.IsDedekindComplete (ConvergentSeq ℝ) := fun h ↦
  not_isDedekindSigmaComplete_convergentSeq h.toIsDedekindSigmaComplete

/-- `ConvergentSeq ℝ` (`c`) is not monotonically complete. -/
theorem not_isMonotonicallyComplete_convergentSeq :
    ¬ IsMonotonicallyComplete (ConvergentSeq ℝ) := fun hMC ↦ by
  let s : ℕ → ConvergentSeq ℝ := fun n ↦ ∑ k ∈ Finset.range n, cSingle ℝ (2 * k) 1
  have hs_mono : Monotone s := fun a b hab ↦ ConvergentSeq.le_iff.mpr fun m ↦ by
    change (∑ k ∈ Finset.range a, cSingle ℝ (2 * k) 1).1 m ≤
      (∑ k ∈ Finset.range b, cSingle ℝ (2 * k) 1).1 m
    rw [evenIndicatorPrefix_apply, evenIndicatorPrefix_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 ⟨h1.1, lt_of_lt_of_le h1.2 hab⟩
    · exact zero_le_one
    · exact le_rfl
  have hs_nonneg : ∀ n : ℕ, 0 ≤ s n := fun n ↦ ConvergentSeq.nonneg_iff.mpr fun m ↦ by
    change 0 ≤ (∑ k ∈ Finset.range n, cSingle ℝ (2 * k) 1).1 m
    rw [evenIndicatorPrefix_apply]
    split_ifs <;> norm_num
  have hs_bdd : Bornology.IsBounded (Set.range s) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    change ‖(s n).1‖ ≤ 1
    refine lp.norm_le_of_forall_le zero_le_one fun m ↦ ?_
    change ‖(∑ k ∈ Finset.range n, cSingle ℝ (2 * k) 1).1 m‖ ≤ 1
    rw [evenIndicatorPrefix_apply]
    split_ifs <;> simp
  exact not_exists_isLUB_evenIndicatorPrefix_convergentSeq
    ((isMonotonicallyComplete_iff_net.mp hMC) ℕ s hs_mono hs_nonneg hs_bdd)

/-- `ConvergentSeq ℝ` (`c`) does not have order-continuous norm. -/
theorem not_hasOrderContinuousNorm_convergentSeq :
    ¬ HasOrderContinuousNorm (ConvergentSeq ℝ) := fun hOC ↦ by
  have : HasOrderContinuousNorm (ConvergentSeq ℝ) := hOC
  let p : ℕ → ConvergentSeq ℝ := fun n ↦ ∑ k ∈ Finset.range n, cSingle ℝ k 1
  have hp_apply : ∀ n m : ℕ, (p n).1 m = if m < n then 1 else 0 := fun n m ↦ by
    have hsum : ((∑ k ∈ Finset.range n, cSingle ℝ k 1 : ConvergentSeq ℝ) :
        lp (fun _ : ℕ ↦ ℝ) ∞) =
        ∑ k ∈ Finset.range n, (cSingle ℝ k 1 : lp (fun _ : ℕ ↦ ℝ) ∞) :=
      map_sum (ConvergentSeq ℝ).subtype _ _
    change ((∑ k ∈ Finset.range n, cSingle ℝ k 1 : ConvergentSeq ℝ) :
        lp (fun _ : ℕ ↦ ℝ) ∞) m = _
    rw [hsum, lp.coeFn_sum, Finset.sum_apply]
    split_ifs with hmn
    · rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [cSingle_apply, Ne.symm hkm]
      · intro hm; exact absurd (Finset.mem_range.mpr hmn) hm
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : m ≠ k := by have := Finset.mem_range.mp hk; omega
      simp [cSingle_apply, hne]
  have hp_mono : Monotone p := fun a b hab ↦ ConvergentSeq.le_iff.mpr fun m ↦ by
    rw [hp_apply, hp_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact zero_le_one
    · exact le_rfl
  have hp_bdd : BddAbove (Set.range p) := by
    refine ⟨cConstOne ℝ, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine ConvergentSeq.le_iff.mpr fun m ↦ ?_
    rw [hp_apply, cConstOne_apply]
    split_ifs <;> norm_num
  obtain ⟨u, hu⟩ :=
    tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm hp_mono hp_bdd
  have hdiff : Tendsto (fun n ↦ ‖p (n + 1) - p n‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, norm_zero] using
      ((hu.comp (tendsto_add_atTop_nat 1)).sub hu).norm
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ ‖p (n + 1) - p n‖ := fun n ↦ by
    have hstep : p (n + 1) - p n = cSingle ℝ n 1 := by simp [p, Finset.sum_range_succ]
    rw [hstep, norm_cSingle]
    simp
  linarith [ge_of_tendsto' hdiff hge1]

end ConvergentSeqLattice

/-! ### Section 2: Unilateral Left Shift and Banach Limits on `lp (fun _ : ℕ ↦ ℝ) ∞` -/

section BanachLimit

/-- The unilateral left shift operator `S : ℓ^∞(ℕ, ℝ) →L[ℝ] ℓ^∞(ℕ, ℝ)` given by
`(lpShiftCLM x) n = x (n + 1)`. -/
noncomputable def lpShiftCLM :
    lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ :=
  LinearMap.mkContinuous
    { toFun x := ⟨fun n ↦ x (n + 1), memℓp_infty ⟨‖x‖, by
        rintro _ ⟨n, rfl⟩
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero x (n + 1)⟩⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1
    fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg x) fun n ↦
        lp.norm_apply_le_norm ENNReal.top_ne_zero x (n + 1)

/-- Definitional unfolding of `lpShiftCLM` as a sequence map. -/
theorem lpShiftCLM_def (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    ⇑(lpShiftCLM x) = fun n : ℕ ↦ x (n + 1) := rfl

/-- Coordinate evaluation of `lpShiftCLM`. -/
@[simp, grind =]
theorem lpShiftCLM_apply (x : lp (fun _ : ℕ ↦ ℝ) ∞) (n : ℕ) :
    lpShiftCLM x n = x (n + 1) := rfl

/-- `lpShiftCLM` is monotone with respect to the coordinatewise order on `ℓ^∞(ℕ, ℝ)`. -/
theorem lpShiftCLM_mono : Monotone lpShiftCLM := fun _ _ hxy ↦
  lp.le_def.mpr fun n ↦ lp.le_def.mp hxy (n + 1)

/-- `lpShiftCLM` preserves the nonnegative cone of `ℓ^∞(ℕ, ℝ)`. -/
theorem lpShiftCLM_nonneg {x : lp (fun _ : ℕ ↦ ℝ) ∞} (hx : 0 ≤ x) :
    0 ≤ lpShiftCLM x :=
  lp.nonneg_iff.mpr fun n ↦ lp.nonneg_iff.mp hx (n + 1)

/-- `lpShiftCLM` fixes the constant-one sequence `1`. -/
@[simp, grind =]
theorem lpShiftCLM_one : lpShiftCLM 1 = 1 := by
  ext n; simp

/-- `lpShiftCLM` is contractive (`‖lpShiftCLM‖ ≤ 1`). -/
theorem norm_lpShiftCLM_le_one : ‖lpShiftCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The operator norm of `lpShiftCLM` is equal to `1`. -/
@[simp]
theorem norm_lpShiftCLM : ‖lpShiftCLM‖ = 1 := by
  refine le_antisymm norm_lpShiftCLM_le_one ?_
  have h := lpShiftCLM.le_opNorm 1
  simpa only [lpShiftCLM_one, norm_one, mul_one] using h

private lemma lpShiftCLM_iterate_apply (m : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ∞) (n : ℕ) :
    (lpShiftCLM^[m] x) n = x (n + m) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih (lpShiftCLM x), lpShiftCLM_apply]
    congr 1

/-- A continuous linear functional `f` on `ℓ^∞(ℕ, ℝ)` is a *Banach limit* if it is positive on the
nonnegative cone, normalized on the constant-one sequence (`f 1 = 1`), and invariant under the
unilateral left shift `lpShiftCLM`. -/
structure IsBanachLimit (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) : Prop where
  /-- Positivity of `f` on coordinatewise nonnegative bounded sequences. -/
  map_nonneg : ∀ ⦃x : lp (fun _ : ℕ ↦ ℝ) ∞⦄, 0 ≤ x → 0 ≤ f x
  /-- Normalization `f 1 = 1` on the constant-one sequence. -/
  map_one : f 1 = 1
  /-- Shift invariance `f (lpShiftCLM x) = f x` for every `x ∈ ℓ^∞(ℕ, ℝ)`. -/
  map_shift : ∀ x : lp (fun _ : ℕ ↦ ℝ) ∞, f (lpShiftCLM x) = f x

/-- Defining equivalence for `IsBanachLimit`. -/
@[simp, grind =]
theorem isBanachLimit_iff {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} :
    IsBanachLimit f ↔
      (∀ ⦃x : lp (fun _ : ℕ ↦ ℝ) ∞⦄, 0 ≤ x → 0 ≤ f x) ∧
        f 1 = 1 ∧
        ∀ x : lp (fun _ : ℕ ↦ ℝ) ∞, f (lpShiftCLM x) = f x :=
  ⟨fun h ↦ ⟨h.map_nonneg, h.map_one, h.map_shift⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every Banach limit is monotone on `ℓ^∞(ℕ, ℝ)`. -/
theorem IsBanachLimit.mono {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (hf : IsBanachLimit f) :
    Monotone f := fun x y hxy ↦ by
  have hsub : 0 ≤ f (y - x) := hf.map_nonneg (sub_nonneg.mpr hxy)
  rwa [map_sub, sub_nonneg] at hsub

/-- Every Banach limit satisfies `|f x| ≤ f |x|` for all `x ∈ ℓ^∞(ℕ, ℝ)`. -/
theorem IsBanachLimit.abs_apply_le_apply_abs {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hf : IsBanachLimit f) (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    |f x| ≤ f |x| :=
  abs_le.mpr ⟨by simpa only [map_neg] using hf.mono (neg_le.mp (neg_le_abs x)),
    hf.mono (le_abs_self x)⟩

/-- Every Banach limit has dual operator norm equal to `1`. -/
theorem IsBanachLimit.norm_eq_one {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hf : IsBanachLimit f) : ‖f‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound f zero_le_one fun x ↦ ?_
    have habs_le : |x| ≤ ‖x‖ • (1 : lp (fun _ : ℕ ↦ ℝ) ∞) := lp.le_def.mpr fun n ↦ by
      simp only [lp.abs_apply, lp.coeFn_smul, lp.infty_coeFn_one, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, mul_one, ← Real.norm_eq_abs]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero x n
    calc ‖f x‖ = |f x| := Real.norm_eq_abs _
      _ ≤ f |x| := hf.abs_apply_le_apply_abs x
      _ ≤ f (‖x‖ • 1) := hf.mono habs_le
      _ = 1 * ‖x‖ := by simp [map_smul, hf.map_one, mul_comm]
  · have h := f.le_opNorm 1
    simpa only [hf.map_one, norm_one, mul_one] using h

private lemma IsBanachLimit.map_iterate_shift {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hf : IsBanachLimit f) (m : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    f (lpShiftCLM^[m] x) = f x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, ih (lpShiftCLM x), hf.map_shift]

/-- Every Banach limit vanishes on all finitely supported single-coordinate vectors
`lp.single ∞ k a`. -/
theorem IsBanachLimit.apply_single {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hf : IsBanachLimit f) (k : ℕ) (a : ℝ) :
    f (lp.single ∞ k a) = 0 := by
  have h1 : f (lp.single ∞ k (1 : ℝ)) = 0 := by
    let c : ℝ := f (lp.single ∞ k (1 : ℝ))
    have hc_nonneg : 0 ≤ c :=
      hf.map_nonneg ((lp.single_nonneg_iff (E := fun _ : ℕ ↦ ℝ)).mpr zero_le_one)
    have hshift_single : ∀ m : ℕ, f (lp.single ∞ (k + m) (1 : ℝ)) = c := fun m ↦ by
      have heq : lpShiftCLM^[m] (lp.single ∞ (k + m) (1 : ℝ)) = lp.single ∞ k (1 : ℝ) := by
        ext n
        rw [lpShiftCLM_iterate_apply]
        simp [lp.single_apply, Pi.single_apply]
      rw [← hf.map_iterate_shift m (lp.single ∞ (k + m) 1), heq]
    have hN_le : ∀ N : ℕ, (N : ℝ) * c ≤ 1 := fun N ↦ by
      let sN : lp (fun _ : ℕ ↦ ℝ) ∞ :=
        ∑ m ∈ Finset.range N, lp.single ∞ (k + m) (1 : ℝ)
      have hsN_le : sN ≤ 1 := lp.le_def.mpr fun n ↦ by
        change (∑ m ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) ∞ (k + m) 1) n ≤ 1
        rw [lp.coeFn_sum, Finset.sum_apply]
        by_cases hn : k ≤ n ∧ n - k < N
        · rw [Finset.sum_eq_single (n - k)]
          · simp [lp.single_apply, Nat.add_sub_of_le hn.1]
          · intro m _ hne
            have hnk : n ≠ k + m := by omega
            simp [lp.single_apply, hnk]
          · intro hmem
            exact absurd (Finset.mem_range.mpr hn.2) hmem
        · refine (Finset.sum_eq_zero fun m hm ↦ ?_).trans_le zero_le_one
          have hnk : n ≠ k + m := by
            rintro rfl
            exact hn ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩
          simp [lp.single_apply, hnk]
      have hfsN : f sN = (N : ℝ) * c := by
        simp [sN, map_sum, hshift_single]
      linarith [hf.mono hsN_le, hf.map_one]
    by_contra hc_ne
    have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc_ne)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
    have hgt : 1 < (N : ℝ) * c := (div_lt_iff₀ hc_pos).mp hN
    linarith [hN_le N]
  have hsmul : lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k a = a • lp.single ∞ k (1 : ℝ) := by
    ext n; simp [lp.single_apply, Pi.single_apply]
  rw [hsmul, map_smul, smul_eq_mul, h1, mul_zero]

/-- Every Banach limit vanishes on the image of `C₀(ℕ, ℝ)` (`c₀`) in `ℓ^∞(ℕ, ℝ)`. -/
theorem IsBanachLimit.apply_toLpInfty_eq_zero {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hf : IsBanachLimit f) (g : C₀(ℕ, ℝ)) :
    f (ZeroAtInftyContinuousMap.toLpInfty ℝ g) = 0 := by
  have h0 : Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
      g k • ZeroAtInftyContinuousMap.single k (1 : ℝ)) atTop (𝓝 g) :=
    (ZeroAtInftyContinuousMap.hasSum_smul_single_one g).tendsto_sum_nat
  have hcont : Continuous (fun h : C₀(ℕ, ℝ) ↦ f (ZeroAtInftyContinuousMap.toLpInfty ℝ h)) :=
    f.continuous.comp (ZeroAtInftyContinuousMap.toLpInfty ℝ).continuous
  have hlim := (hcont.tendsto g).comp h0
  have hsingle : ∀ k : ℕ,
      ZeroAtInftyContinuousMap.toLpInfty ℝ (ZeroAtInftyContinuousMap.single k (1 : ℝ)) =
        lp.single ∞ k (1 : ℝ) := fun k ↦ by
    ext n
    simp [lp.single_apply, Pi.single_apply]
  have hzero : Tendsto (fun n ↦ f (ZeroAtInftyContinuousMap.toLpInfty ℝ
      (∑ k ∈ Finset.range n, g k • ZeroAtInftyContinuousMap.single k (1 : ℝ))))
      atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    simp [map_sum, map_smul, hsingle, hf.apply_single]
  exact tendsto_nhds_unique hlim hzero

/-- Every Banach limit agrees with the classical limit functional `cLimCLM ℝ` on `ConvergentSeq ℝ`.
-/
theorem IsBanachLimit.apply_convergentSeq {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hf : IsBanachLimit f) (x : ConvergentSeq ℝ) :
    f x.1 = cLimCLM ℝ x := by
  have hx := congr_arg Subtype.val (eq_cLimCLM_smul_add_cToC0CLM ℝ x)
  have hone : (cConstOne ℝ).1 = (1 : lp (fun _ : ℕ ↦ ℝ) ∞) := by ext n; simp
  have hc0 : (c0ToConvergentSeqLI ℝ (cToC0CLM ℝ x)).1 =
      ZeroAtInftyContinuousMap.toLpInfty ℝ (cToC0CLM ℝ x) := by ext n; simp
  rw [Submodule.coe_add, Submodule.coe_smul, hone, hc0] at hx
  rw [hx, map_add, map_smul, smul_eq_mul, hf.map_one, mul_one,
    hf.apply_toLpInfty_eq_zero, add_zero]

/-- If `x ∈ ℓ^∞(ℕ, ℝ)` converges to `l`, then every Banach limit evaluates `x` to `l`. -/
theorem IsBanachLimit.apply_eq_of_tendsto {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hf : IsBanachLimit f) {x : lp (fun _ : ℕ ↦ ℝ) ∞} {l : ℝ}
    (hx : Tendsto (⇑x) atTop (𝓝 l)) :
    f x = l := by
  let x' : ConvergentSeq ℝ :=
    ⟨x, (mem_convergentSeq_iff ℝ x).mpr ((memConvergentSeq_def _).mpr ⟨l, hx⟩)⟩
  exact (hf.apply_convergentSeq x').trans (cLimCLM_eq_of_tendsto ℝ hx)

/-- Eventual lower bound preservation: if `a ≤ x n` for all sufficiently large `n`, then `a ≤ f x`
for every Banach limit `f`. -/
theorem IsBanachLimit.le_apply_of_eventually_le {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hf : IsBanachLimit f) {x : lp (fun _ : ℕ ↦ ℝ) ∞} {a : ℝ}
    (ha : ∀ᶠ n in atTop, a ≤ x n) :
    a ≤ f x := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  have hle : a • (1 : lp (fun _ : ℕ ↦ ℝ) ∞) ≤ lpShiftCLM^[N] x := lp.le_def.mpr fun n ↦ by
    rw [lpShiftCLM_iterate_apply]
    simpa using hN (n + N) (by omega)
  calc a = f (a • 1) := by simp [map_smul, hf.map_one]
    _ ≤ f (lpShiftCLM^[N] x) := hf.mono hle
    _ = f x := hf.map_iterate_shift N x

/-- Eventual upper bound preservation: if `x n ≤ b` for all sufficiently large `n`, then `f x ≤ b`
for every Banach limit `f`. -/
theorem IsBanachLimit.apply_le_of_eventually_le {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hf : IsBanachLimit f) {x : lp (fun _ : ℕ ↦ ℝ) ∞} {b : ℝ}
    (hb : ∀ᶠ n in atTop, x n ≤ b) :
    f x ≤ b := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  have hle : lpShiftCLM^[N] x ≤ b • (1 : lp (fun _ : ℕ ↦ ℝ) ∞) := lp.le_def.mpr fun n ↦ by
    rw [lpShiftCLM_iterate_apply]
    simpa using hN (n + N) (by omega)
  calc f x = f (lpShiftCLM^[N] x) := (hf.map_iterate_shift N x).symm
    _ ≤ f (b • 1) := hf.mono hle
    _ = b := by simp [map_smul, hf.map_one]

/-- The alternating indicator sequence `(1, 0, 1, 0, …)` in `ℓ^∞(ℕ, ℝ)`, equal to `1` at even
indices and `0` at odd indices. -/
noncomputable def evenIndicatorLp : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨fun n ↦ if Even n then 1 else 0, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs <;> simp⟩⟩

/-- Definitional unfolding of `evenIndicatorLp` as a sequence. -/
theorem evenIndicatorLp_def :
    ⇑evenIndicatorLp = fun n : ℕ ↦ if Even n then (1 : ℝ) else 0 := rfl

/-- Coordinate evaluation of `evenIndicatorLp`. -/
@[simp, grind =]
theorem evenIndicatorLp_apply (n : ℕ) :
    evenIndicatorLp n = if Even n then 1 else 0 := rfl

/-- The alternating indicator `evenIndicatorLp` does not belong to `ConvergentSeq ℝ`. -/
theorem evenIndicatorLp_not_mem_convergentSeq :
    evenIndicatorLp ∉ ConvergentSeq ℝ := by
  intro hmem
  obtain ⟨l, hl⟩ := (memConvergentSeq_def _).mp ((mem_convergentSeq_iff ℝ evenIndicatorLp).mp hmem)
  have heven : Tendsto (fun k : ℕ ↦ evenIndicatorLp (2 * k)) atTop (𝓝 l) :=
    hl.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega)
  have hodd : Tendsto (fun k : ℕ ↦ evenIndicatorLp (2 * k + 1)) atTop (𝓝 l) :=
    hl.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega)
  have hl1 : l = 1 := tendsto_nhds_unique heven
    (tendsto_const_nhds.congr fun k ↦ by simp [evenIndicatorLp_apply])
  have hl0 : l = 0 := tendsto_nhds_unique hodd
    (tendsto_const_nhds.congr fun k ↦ by
      have : ¬ Even (2 * k + 1) := by rintro ⟨m, hm⟩; omega
      simp [evenIndicatorLp_apply, this])
  linarith

/-- Every Banach limit evaluates the divergent sequence `evenIndicatorLp` to `1 / 2`. -/
theorem IsBanachLimit.apply_evenIndicatorLp {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hf : IsBanachLimit f) :
    f evenIndicatorLp = 1 / 2 := by
  have hsum : evenIndicatorLp + lpShiftCLM evenIndicatorLp = 1 := by
    ext n
    simp only [lp.coeFn_add, Pi.add_apply, lpShiftCLM_apply, evenIndicatorLp_apply,
      lp.infty_coeFn_one, Pi.one_apply]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : Even (k + k) := ⟨k, rfl⟩
      have h2 : ¬ Even (k + k + 1) := by rintro ⟨m, hm⟩; omega
      simp [h1, h2]
    · have h1 : ¬ Even (2 * k + 1) := by rintro ⟨m, hm⟩; omega
      have h2 : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
      simp [h1, h2]
  have hfsum := congr_arg f hsum
  rw [map_add, hf.map_shift, hf.map_one] at hfsum
  linarith

/-! ### Section 3: Unconditional Hahn–Banach Existence of a Banach Limit -/

private lemma le_norm_posPart_smul_one_add_shift_sub (c : ℝ) (y : lp (fun _ : ℕ ↦ ℝ) ∞) :
    c ≤ ‖(c • (1 : lp (fun _ : ℕ ↦ ℝ) ∞) + (lpShiftCLM y - y))⁺‖ := by
  let z : lp (fun _ : ℕ ↦ ℝ) ∞ := c • 1 + (lpShiftCLM y - y)
  change c ≤ ‖z⁺‖
  have hzk_le : ∀ k : ℕ, c + (y (k + 1) - y k) ≤ ‖z⁺‖ := fun k ↦ by
    have hzk : z k = c + (y (k + 1) - y k) := by
      change c * 1 + (lpShiftCLM y k - y k) = c + (y (k + 1) - y k)
      rw [mul_one, lpShiftCLM_apply]
    calc c + (y (k + 1) - y k) = z k := hzk.symm
      _ ≤ (z k)⁺ := le_max_left (z k) 0
      _ = z⁺ k := (lp.posPart_apply z k).symm
      _ ≤ ‖z⁺ k‖ := Real.le_norm_self _
      _ ≤ ‖z⁺‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero z⁺ k
  have hN_bound : ∀ N : ℕ, ((N : ℝ) + 1) * (c - ‖z⁺‖) ≤ 2 * ‖y‖ := fun N ↦ by
    have hsum_le : ∑ k ∈ Finset.range (N + 1), (c + (y (k + 1) - y k)) ≤
        ∑ _k ∈ Finset.range (N + 1), ‖z⁺‖ :=
      Finset.sum_le_sum fun k _ ↦ hzk_le k
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      Finset.sum_range_sub (fun k ↦ y k) (N + 1)] at hsum_le
    have hyN : -‖y‖ ≤ -y 0 := by
      have h0 : y 0 ≤ ‖y‖ :=
        (Real.le_norm_self (y 0)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero y 0)
      linarith
    have hyN1 : -‖y‖ ≤ y (N + 1) :=
      (neg_le_neg (lp.norm_apply_le_norm ENNReal.top_ne_zero y (N + 1))).trans
        (by rw [Real.norm_eq_abs]; exact neg_abs_le (y (N + 1)))
    linarith
  by_contra hlt
  have hpos : 0 < c - ‖z⁺‖ := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * ‖y‖) / (c - ‖z⁺‖))
  have hgt : 2 * ‖y‖ < (N : ℝ) * (c - ‖z⁺‖) := (div_lt_iff₀ hpos).mp hN
  have hgt' : 2 * ‖y‖ < ((N : ℝ) + 1) * (c - ‖z⁺‖) := by nlinarith
  linarith [hN_bound N]

/-- **Existence of Banach limits**: there exists a continuous linear functional
`f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)` satisfying `IsBanachLimit f`. -/
theorem exists_isBanachLimit :
    ∃ f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞), IsBanachLimit f := by
  let D : lp (fun _ : ℕ ↦ ℝ) ∞ →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ :=
    lpShiftCLM.toLinearMap - LinearMap.id
  have hD_apply : ∀ y : lp (fun _ : ℕ ↦ ℝ) ∞, D y = lpShiftCLM y - y := fun _ ↦ rfl
  have hdisj : Disjoint (ℝ ∙ (1 : lp (fun _ : ℕ ↦ ℝ) ∞)) (LinearMap.range D) := by
    rw [Submodule.disjoint_def]
    intro w hw1 hwD
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw1
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hwD
    have hc_le : c ≤ 0 := by
      have h0 : c • (1 : lp (fun _ : ℕ ↦ ℝ) ∞) + (lpShiftCLM (-y) - -y) = 0 := by
        rw [← hD_apply (-y), map_neg, hy, add_neg_cancel]
      have hb := le_norm_posPart_smul_one_add_shift_sub c (-y)
      simpa only [h0, posPart_zero, norm_zero] using hb
    have hnc_le : -c ≤ 0 := by
      have h0 : (-c) • (1 : lp (fun _ : ℕ ↦ ℝ) ∞) + (lpShiftCLM y - y) = 0 := by
        rw [← hD_apply y, hy, neg_smul, neg_add_cancel]
      have hb := le_norm_posPart_smul_one_add_shift_sub (-c) y
      simpa only [h0, posPart_zero, norm_zero] using hb
    have hc0 : c = 0 := by linarith
    simp [hc0]
  have hone_ne : (1 : lp (fun _ : ℕ ↦ ℝ) ∞) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  let f₁ : lp (fun _ : ℕ ↦ ℝ) ∞ →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton 1 1 hone_ne
  let f₂ : lp (fun _ : ℕ ↦ ℝ) ∞ →ₗ.[ℝ] ℝ := ⟨LinearMap.range D, 0⟩
  have hH := LinearPMap.sup_h_of_disjoint f₁ f₂ hdisj
  let φ : lp (fun _ : ℕ ↦ ℝ) ∞ →ₗ.[ℝ] ℝ := f₁.sup f₂ hH
  have hφ_le : ∀ z : φ.domain, φ z ≤ ‖(z : lp (fun _ : ℕ ↦ ℝ) ∞)⁺‖ := fun z ↦ by
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp z.2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hv
    have hval : φ z = c := by
      change (f₁.sup f₂ hH) z = c
      rw [LinearPMap.sup_apply hH ⟨c • 1, hu⟩ ⟨D y, hv⟩ z huv]
      have hf₁ : f₁ ⟨c • 1, hu⟩ = c := by
        change LinearPMap.mkSpanSingleton' (1 : lp (fun _ : ℕ ↦ ℝ) ∞) (1 : ℝ) _ ⟨c • 1, hu⟩ = c
        rw [LinearPMap.mkSpanSingleton'_apply]
        simp
      have hf₂ : f₂ ⟨D y, hv⟩ = 0 := rfl
      rw [hf₁, hf₂, add_zero]
    rw [hval, ← huv, hD_apply]
    exact le_norm_posPart_smul_one_add_shift_sub c y
  have hN_hom : ∀ c : ℝ, 0 < c → ∀ x : lp (fun _ : ℕ ↦ ℝ) ∞, ‖(c • x)⁺‖ = c * ‖x⁺‖ :=
    fun c hc x ↦ by
      have hpos_smul : (c • x)⁺ = c • x⁺ := by
        ext k
        change (c * x k)⁺ = c * (x k)⁺
        rw [posPart_def, posPart_def]
        simpa only [mul_zero] using (mul_max_of_nonneg (x k) 0 hc.le).symm
      rw [hpos_smul, norm_smul, Real.norm_of_nonneg hc.le]
  have hN_add : ∀ x y : lp (fun _ : ℕ ↦ ℝ) ∞, ‖(x + y)⁺‖ ≤ ‖x⁺‖ + ‖y⁺‖ := fun x y ↦ by
    have hle : (x + y)⁺ ≤ x⁺ + y⁺ := lp.le_def.mpr fun k ↦ by
      change (x k + y k)⁺ ≤ (x k)⁺ + (y k)⁺
      rw [posPart_def, posPart_def, posPart_def]
      exact sup_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    exact (norm_le_norm_of_nonneg_of_le (posPart_nonneg (x + y)) hle).trans (norm_add_le x⁺ y⁺)
  obtain ⟨L, hL_ext, hL_le⟩ :=
    exists_extension_of_le_sublinear φ (fun x : lp (fun _ : ℕ ↦ ℝ) ∞ ↦ ‖x⁺‖) hN_hom hN_add hφ_le
  have hnorm_posPart_le : ∀ x : lp (fun _ : ℕ ↦ ℝ) ∞, ‖x⁺‖ ≤ ‖x‖ := fun x ↦ by
    refine HasSolidNorm.solid (lp.le_def.mpr fun k ↦ ?_)
    rw [lp.abs_apply, lp.posPart_apply, lp.abs_apply, abs_of_nonneg (posPart_nonneg (x k)),
      posPart_def]
    exact sup_le (le_abs_self (x k)) (abs_nonneg (x k))
  have hL_bound : ∀ x : lp (fun _ : ℕ ↦ ℝ) ∞, ‖L x‖ ≤ 1 * ‖x‖ := fun x ↦ by
    rw [one_mul, Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_, (hL_le x).trans (hnorm_posPart_le x)⟩
    have hneg : -L x ≤ ‖x‖ := by
      calc -L x = L (-x) := (map_neg L x).symm
        _ ≤ ‖(-x)⁺‖ := hL_le (-x)
        _ ≤ ‖-x‖ := hnorm_posPart_le (-x)
        _ = ‖x‖ := norm_neg x
    linarith
  let f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) := L.mkContinuous 1 hL_bound
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx
    change 0 ≤ L x
    have hneg_posPart : (-x)⁺ = 0 := by
      ext k
      rw [lp.posPart_apply, lp.coeFn_neg, Pi.neg_apply, lp.coeFn_zero, Pi.zero_apply, posPart_def]
      exact max_eq_right (neg_nonpos.mpr (lp.nonneg_iff.mp hx k))
    have hle : L (-x) ≤ 0 := by
      simpa only [hneg_posPart, norm_zero] using hL_le (-x)
    rw [map_neg] at hle
    linarith
  · change L 1 = 1
    have h1_dom : (1 : lp (fun _ : ℕ ↦ ℝ) ∞) ∈ φ.domain :=
      Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1)
    rw [hL_ext ⟨1, h1_dom⟩,
      ← (f₁.left_le_sup f₂ hH).2 (x := ⟨1, Submodule.mem_span_singleton_self 1⟩) rfl]
    exact LinearPMap.mkSpanSingleton_apply ℝ ℝ hone_ne (1 : ℝ)
  · intro y
    change L (lpShiftCLM y) = L y
    have hDy_dom : D y ∈ φ.domain :=
      Submodule.mem_sup_right (LinearMap.mem_range_self D y)
    have hLDy : L (D y) = 0 := by
      rw [hL_ext ⟨D y, hDy_dom⟩,
        ← (f₁.right_le_sup f₂ hH).2 (x := ⟨D y, LinearMap.mem_range_self D y⟩) rfl]
      rfl
    rw [hD_apply, map_sub, sub_eq_zero] at hLDy
    exact hLDy

/-- Separation witness: coordinate evaluation at `0` on `ℓ^∞(ℕ, ℝ)` is positive and normalized
(`eval 0 1 = 1`, `‖eval 0‖ = 1`), yet is not a Banach limit because it fails shift invariance. -/
theorem not_isBanachLimit_evalCLM_zero :
    ¬ IsBanachLimit (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ∞ 0) := fun h ↦ by
  have h0 := h.apply_single 0 1
  have heval : (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ∞ 0) (lp.single ∞ 0 1) = 1 := by
    simp [lp.evalCLM]
  linarith

end BanachLimit

end SequenceSpace

end
