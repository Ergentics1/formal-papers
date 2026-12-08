module

public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Non-Stationary Douglas–Rachford Splitting for Maximally Monotone Operators

Stationary and non-stationary Douglas–Rachford splitting (DRS) iterations for finding zeros of
`opAdd A B` ($0 \in A(x) + B(x)$) on real Hilbert spaces:

1. **Operators and non-stationary updates**: stationary DRS operator `drsOp A B γ`, time-step
   shift map `nonstatDrsShift B γPrev γCurr`, non-stationary DRS step
   `nonstatDrsStep A B γPrev γCurr`, and recursive sequence `nonstatDrsSeq A B γ z₀`, together with
   the algebraic identity equating `nonstatDrsStep` to stationary `drsOp` at the shifted point
   `nonstatDrsShift`.
2. **Stationary DRS properties**: firm nonexpansiveness of `drsOp A B γ`, characterization of
   `Function.fixedPoints (drsOp A B γ)`, resolvent projection of fixed points into
   `zeroSet (opAdd A B)`, and nonemptiness equivalence between `Function.fixedPoints (drsOp A B γ)`
   and `zeroSet (opAdd A B)`.
3. **Resolvent step-size variation and shifted anchor contraction**: Lipschitz estimate
   $\|J_{\gamma' C}(w) - J_{\gamma C}(w)\| \le |\gamma' / \gamma - 1| \|w - J_{\gamma C}(w)\|$
   and one-step contraction of the shifted point toward the step-size-parametrized fixed point
   $x^* + \gamma v$.
4. **Weak and finite-dimensional convergence of non-stationary DRS**: under `γ k ∈ [γMin, γMax]`
   (`0 < γMin`) and `Summable (fun k ↦ |γ (k + 1) - γ k|)` with `(zeroSet (opAdd A B)).Nonempty`,
   `γ` converges to `γLim ∈ [γMin, γMax]`, `z k` converges weakly to a fixed point
   `zStar ∈ Function.fixedPoints (drsOp A B γLim)`, and the shadow iterate
   `resolvent B (γ k) (z k)` converges weakly to
   `xStar = resolvent B γLim zStar ∈ zeroSet (opAdd A B)`
   (with strong convergence in finite dimensions and stationary specialization).
5. **Non-vacuity and sharpness witnesses**: nontrivial non-stationary convergence in any nontrivial
   Hilbert space, failure of convergence when `zeroSet (opAdd A B) = ∅`, and a stationary witness
   where `z k` converges to a point outside `zeroSet (opAdd A B)` while the shadow sequence
   converges into `zeroSet (opAdd A B)`.

## Main declarations

Unless prefixed by a root namespace, declarations live in namespace `MonotoneOperator`:

- `drsOp`, `drsOp_def`, `drsOp_apply`, `nonstatDrsShift`, `nonstatDrsShift_def`,
  `nonstatDrsShift_apply`, `nonstatDrsShift_self`, `nonstatDrsStep`, `nonstatDrsStep_def`,
  `nonstatDrsStep_eq_drsOp_shift`, `nonstatDrsStep_self`, `nonstatDrsSeq`, `nonstatDrsSeq_def`,
  `nonstatDrsSeq_zero`, `nonstatDrsSeq_succ`.
- `IsMaximalMonotone.resolvent_nonstatDrsShift`, `IsMaximalMonotone.isFirmlyNonexpansive_drsOp`,
  `IsMaximalMonotone.mem_fixedPoints_drsOp_iff`,
  `IsMaximalMonotone.resolvent_mem_zeroSet_of_mem_fixedPoints_drsOp`,
  `IsMaximalMonotone.exists_mem_fixedPoints_drsOp_of_mem_zeroSet`,
  `IsMaximalMonotone.fixedPoints_drsOp_nonempty_iff`.
- `IsMaximalMonotone.norm_nonstatDrsShift_sub_sq_le`,
  `IsMaximalMonotone.norm_nonstatDrsStep_sub_sq_le`.
- `nonstationary_drs_tendsto_toWeakSpace`,
  `nonstationary_drs_existsUnique_tendsto_toWeakSpace`,
  `nonstationary_drs_tendsto_of_finiteDimensional`,
  `nonstationary_drs_seq_tendsto_of_finiteDimensional`,
  `stationary_drs_tendsto_toWeakSpace`.
- `exists_nontrivial_nonstationary_drs_witness`,
  `not_nonstationary_drs_tendsto_of_empty_zeroSet`,
  `exists_nonstationary_drs_limit_notMem_zeroSet`.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Stationary and Non-Stationary DRS Definitions -/

section DRSDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Stationary Douglas–Rachford splitting (DRS) operator with step size $\gamma$:
`drsOp A B γ z = J_{γ A}(2 J_{γ B}(z) - z) + z - J_{γ B}(z)`. -/
noncomputable def drsOp (A B : H → Set H) (γ : ℝ) (z : H) : H :=
  resolvent A γ ((2 : ℝ) • resolvent B γ z - z) + z - resolvent B γ z

/-- Definitional unfolding of `MonotoneOperator.drsOp`. -/
theorem drsOp_def (A B : H → Set H) (γ : ℝ) (z : H) :
    drsOp A B γ z = resolvent A γ ((2 : ℝ) • resolvent B γ z - z) + z - resolvent B γ z := rfl

/-- Evaluation formula for `MonotoneOperator.drsOp`. -/
@[simp, grind =]
theorem drsOp_apply (A B : H → Set H) (γ : ℝ) (z : H) :
    drsOp A B γ z = resolvent A γ ((2 : ℝ) • resolvent B γ z - z) + z - resolvent B γ z := rfl

/-- Auxiliary step-size-shifted point associated to changing the DRS step size from `γPrev` to
`γCurr`: `x + (γCurr / γPrev) • (z - x)` where `x = resolvent B γPrev z`. -/
noncomputable def nonstatDrsShift (B : H → Set H) (γPrev γCurr : ℝ) (z : H) : H :=
  let x := resolvent B γPrev z
  x + (γCurr / γPrev) • (z - x)

/-- Definitional unfolding of `MonotoneOperator.nonstatDrsShift`. -/
theorem nonstatDrsShift_def (B : H → Set H) (γPrev γCurr : ℝ) (z : H) :
    nonstatDrsShift B γPrev γCurr z =
      resolvent B γPrev z + (γCurr / γPrev) • (z - resolvent B γPrev z) := rfl

/-- Evaluation formula for `MonotoneOperator.nonstatDrsShift`. -/
@[simp, grind =]
theorem nonstatDrsShift_apply (B : H → Set H) (γPrev γCurr : ℝ) (z : H) :
    nonstatDrsShift B γPrev γCurr z =
      resolvent B γPrev z + (γCurr / γPrev) • (z - resolvent B γPrev z) := rfl

/-- When the step size stays constant (`γ ≠ 0`), `nonstatDrsShift` is the identity map. -/
theorem nonstatDrsShift_self (B : H → Set H) {γ : ℝ} (hγ : γ ≠ 0) (z : H) :
    nonstatDrsShift B γ γ z = z := by
  simp [div_self hγ]

/-- One step of the non-stationary Douglas–Rachford splitting iteration moving from step size
`γPrev` to `γCurr`:
`J_{γCurr A}(x + (γCurr / γPrev) • (x - z)) + (γCurr / γPrev) • (z - x)`,
where `x = J_{γPrev B}(z)`. -/
noncomputable def nonstatDrsStep (A B : H → Set H) (γPrev γCurr : ℝ) (z : H) : H :=
  let x := resolvent B γPrev z
  resolvent A γCurr (x + (γCurr / γPrev) • (x - z)) + (γCurr / γPrev) • (z - x)

/-- Definitional unfolding of `MonotoneOperator.nonstatDrsStep`. -/
theorem nonstatDrsStep_def (A B : H → Set H) (γPrev γCurr : ℝ) (z : H) :
    nonstatDrsStep A B γPrev γCurr z =
      resolvent A γCurr
          (resolvent B γPrev z + (γCurr / γPrev) • (resolvent B γPrev z - z)) +
        (γCurr / γPrev) • (z - resolvent B γPrev z) := rfl

/-- For equal nonzero step size `γ ≠ 0`, `nonstatDrsStep A B γ γ z` reduces to `drsOp A B γ z`. -/
@[simp]
theorem nonstatDrsStep_self (A B : H → Set H) {γ : ℝ} (hγ : γ ≠ 0) (z : H) :
    nonstatDrsStep A B γ γ z = drsOp A B γ z := by
  rw [nonstatDrsStep_def, drsOp_apply, div_self hγ, one_smul, one_smul]
  have harg : resolvent B γ z + (resolvent B γ z - z) = (2 : ℝ) • resolvent B γ z - z := by
    rw [two_smul]
    abel
  rw [harg, two_smul]
  abel

/-- Non-stationary Douglas–Rachford splitting sequence generated from initial point `z₀ : H`
and step-size schedule `γ : ℕ → ℝ`. -/
noncomputable def nonstatDrsSeq (A B : H → Set H) (γ : ℕ → ℝ) (z₀ : H) : ℕ → H
  | 0 => z₀
  | k + 1 => nonstatDrsStep A B (γ k) (γ (k + 1)) (nonstatDrsSeq A B γ z₀ k)

/-- Stepwise definitional equation for `MonotoneOperator.nonstatDrsSeq`. -/
theorem nonstatDrsSeq_def (A B : H → Set H) (γ : ℕ → ℝ) (z₀ : H) :
    ∀ k : ℕ, nonstatDrsSeq A B γ z₀ k =
      match k with
      | 0 => z₀
      | m + 1 => nonstatDrsStep A B (γ m) (γ (m + 1)) (nonstatDrsSeq A B γ z₀ m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial iterate of `MonotoneOperator.nonstatDrsSeq`. -/
@[simp, grind =]
theorem nonstatDrsSeq_zero (A B : H → Set H) (γ : ℕ → ℝ) (z₀ : H) :
    nonstatDrsSeq A B γ z₀ 0 = z₀ := rfl

/-- Recursive step of `MonotoneOperator.nonstatDrsSeq`. -/
@[simp, grind =]
theorem nonstatDrsSeq_succ (A B : H → Set H) (γ : ℕ → ℝ) (z₀ : H) (k : ℕ) :
    nonstatDrsSeq A B γ z₀ (k + 1) =
      nonstatDrsStep A B (γ k) (γ (k + 1)) (nonstatDrsSeq A B γ z₀ k) := rfl

end DRSDefs

/-! ### Stationary DRS, Firm Nonexpansiveness, and Shifted Equivalence -/

section StationaryDRS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Shifting from `γPrev` to `γCurr` preserves the `B`-resolvent:
`resolvent B γCurr (nonstatDrsShift B γPrev γCurr z) = resolvent B γPrev z`. -/
theorem IsMaximalMonotone.resolvent_nonstatDrsShift {B : H → Set H} (hB : IsMaximalMonotone B)
    {γPrev γCurr : ℝ} (hPrev : 0 < γPrev) (hCurr : 0 < γCurr) (z : H) :
    resolvent B γCurr (nonstatDrsShift B γPrev γCurr z) = resolvent B γPrev z := by
  symm
  rw [hB.eq_resolvent_iff_mem hCurr, nonstatDrsShift_apply, add_sub_cancel_left, smul_smul,
    show γCurr⁻¹ * (γCurr / γPrev) = γPrev⁻¹ by field_simp [hCurr.ne', hPrev.ne']]
  exact hB.sub_resolvent_mem hPrev z

/-- Every non-stationary DRS step equals the stationary DRS operator at `γCurr` evaluated at the
shifted point `nonstatDrsShift B γPrev γCurr z`. -/
theorem nonstatDrsStep_eq_drsOp_shift (A : H → Set H) {B : H → Set H} (hB : IsMaximalMonotone B)
    {γPrev γCurr : ℝ} (hPrev : 0 < γPrev) (hCurr : 0 < γCurr) (z : H) :
    nonstatDrsStep A B γPrev γCurr z = drsOp A B γCurr (nonstatDrsShift B γPrev γCurr z) := by
  rw [nonstatDrsStep_def, drsOp_apply, hB.resolvent_nonstatDrsShift hPrev hCurr z,
    nonstatDrsShift_apply]
  have harg : (2 : ℝ) • resolvent B γPrev z -
        (resolvent B γPrev z + (γCurr / γPrev) • (z - resolvent B γPrev z)) =
      resolvent B γPrev z + (γCurr / γPrev) • (resolvent B γPrev z - z) := by
    rw [two_smul, smul_sub, smul_sub]
    abel
  rw [harg]
  abel

/-- On a real Hilbert space, the stationary DRS operator `drsOp A B γ` ($\gamma > 0$) of two
maximally monotone operators `A` and `B` is firmly nonexpansive. -/
theorem IsMaximalMonotone.isFirmlyNonexpansive_drsOp {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) :
    IsFirmlyNonexpansive (drsOp A B γ) := by
  rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id]
  have hRA : LipschitzWith 1 (fun x ↦ (2 : ℝ) • resolvent A γ x - x) :=
    isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp
      (hA.isFirmlyNonexpansive_resolvent hγ)
  have hRB : LipschitzWith 1 (fun x ↦ (2 : ℝ) • resolvent B γ x - x) :=
    isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp
      (hB.isFirmlyNonexpansive_resolvent hγ)
  have heq : (fun z ↦ (2 : ℝ) • drsOp A B γ z - z) =
      (fun x ↦ (2 : ℝ) • resolvent A γ x - x) ∘ (fun x ↦ (2 : ℝ) • resolvent B γ x - x) := by
    funext z
    simp only [drsOp_apply, Function.comp_apply, smul_sub, smul_add]
    rw [two_smul, two_smul, two_smul]
    abel
  rw [heq]
  simpa only [mul_one] using hRA.comp hRB

/-- Characterization of fixed points of `drsOp A B γ`: `z` is a fixed point iff there exists a
witness `w` with `w ∈ B (J_{γ B}(z))`, `-w ∈ A (J_{γ B}(z))`, and `z = J_{γ B}(z) + γ • w`. -/
theorem IsMaximalMonotone.mem_fixedPoints_drsOp_iff {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) {z : H} :
    z ∈ Function.fixedPoints (drsOp A B γ) ↔
      ∃ w : H, w ∈ B (resolvent B γ z) ∧ -w ∈ A (resolvent B γ z) ∧
        z = resolvent B γ z + γ • w := by
  constructor
  · intro hz
    have hfix : drsOp A B γ z = z := Function.mem_fixedPoints_iff.mp hz
    set x := resolvent B γ z
    set w := γ⁻¹ • (z - x)
    have hresA : resolvent A γ ((2 : ℝ) • x - z) = x := by
      rw [drsOp_apply] at hfix
      change resolvent A γ ((2 : ℝ) • x - z) + z - x = z at hfix
      calc resolvent A γ ((2 : ℝ) • x - z)
          = (resolvent A γ ((2 : ℝ) • x - z) + z - x) - z + x := by abel
        _ = z - z + x := by rw [hfix]
        _ = x := by abel
    have hwB : w ∈ B x := hB.sub_resolvent_mem hγ z
    have hwA : -w ∈ A x := by
      have hmem := (hA.eq_resolvent_iff_mem hγ).mp hresA.symm
      have hdiff : ((2 : ℝ) • x - z) - x = -(z - x) := by rw [two_smul]; abel
      rwa [hdiff, smul_neg] at hmem
    refine ⟨w, hwB, hwA, ?_⟩
    rw [smul_inv_smul₀ hγ.ne', add_sub_cancel]
  · rintro ⟨w, hwB, hwA, hz⟩
    change drsOp A B γ z = z
    have h2x : (2 : ℝ) • resolvent B γ z - z = resolvent B γ z + γ • (-w) := by
      nth_rw 2 [hz]
      rw [two_smul, smul_neg]
      abel
    have hAx : resolvent A γ ((2 : ℝ) • resolvent B γ z - z) = resolvent B γ z := by
      symm
      exact (hA.eq_resolvent_iff hγ).mpr ⟨-w, hwA, h2x.symm⟩
    rw [drsOp_apply, hAx]
    abel

/-- Any fixed point `z` of `drsOp A B γ` ($\gamma > 0$) projects via `resolvent B γ` to a zero
of `opAdd A B`. -/
theorem IsMaximalMonotone.resolvent_mem_zeroSet_of_mem_fixedPoints_drsOp {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) {z : H}
    (hz : z ∈ Function.fixedPoints (drsOp A B γ)) :
    resolvent B γ z ∈ zeroSet (opAdd A B) := by
  obtain ⟨w, hwB, hwA, -⟩ := (hA.mem_fixedPoints_drsOp_iff hB hγ).mp hz
  exact ⟨-w, hwA, w, hwB, neg_add_cancel w⟩

/-- Given `x ∈ zeroSet (opAdd A B)` with `u ∈ A x`, `v ∈ B x`, `u + v = 0`, the point
`x + γ • v` is a fixed point of `drsOp A B γ` whose `B`-resolvent is `x`. -/
theorem IsMaximalMonotone.mem_fixedPoints_drsOp_add_smul {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ)
    {x v : H} (hvA : -v ∈ A x) (hvB : v ∈ B x) :
    x + γ • v ∈ Function.fixedPoints (drsOp A B γ) ∧ resolvent B γ (x + γ • v) = x := by
  have hresB : resolvent B γ (x + γ • v) = x := ((hB.eq_resolvent_iff hγ).mpr ⟨v, hvB, rfl⟩).symm
  refine ⟨(hA.mem_fixedPoints_drsOp_iff hB hγ).mpr ⟨v, ?_, ?_, ?_⟩, hresB⟩
  · rwa [hresB]
  · rwa [hresB]
  · rw [hresB]

/-- Every zero `x ∈ zeroSet (opAdd A B)` lifts to a fixed point
`z ∈ Function.fixedPoints (drsOp A B γ)` satisfying `resolvent B γ z = x`. -/
theorem IsMaximalMonotone.exists_mem_fixedPoints_drsOp_of_mem_zeroSet {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ)
    {x : H} (hx : x ∈ zeroSet (opAdd A B)) :
    ∃ z ∈ Function.fixedPoints (drsOp A B γ), resolvent B γ z = x := by
  obtain ⟨u, hu, v, hv, huv⟩ := hx
  have hu_eq : u = -v := eq_neg_of_add_eq_zero_left huv
  obtain ⟨hz, hres⟩ := hA.mem_fixedPoints_drsOp_add_smul hB hγ (hu_eq ▸ hu) hv
  exact ⟨x + γ • v, hz, hres⟩

/-- The fixed-point set of `drsOp A B γ` ($\gamma > 0$) is nonempty iff `zeroSet (opAdd A B)` is
nonempty. -/
theorem IsMaximalMonotone.fixedPoints_drsOp_nonempty_iff {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) :
    (Function.fixedPoints (drsOp A B γ)).Nonempty ↔ (zeroSet (opAdd A B)).Nonempty :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨resolvent B γ z, hA.resolvent_mem_zeroSet_of_mem_fixedPoints_drsOp hB hγ hz⟩,
    fun ⟨_, hx⟩ ↦ let ⟨z, hz, _⟩ := hA.exists_mem_fixedPoints_drsOp_of_mem_zeroSet hB hγ hx
      ⟨z, hz⟩⟩

end StationaryDRS

/-! ### Resolvent Step-Size Lipschitz Bound and Shifted Anchor Contraction -/

section ResolventVariationAndShift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Step-size variation estimate for resolvents of maximally monotone operators: for $\gamma > 0$
and $\gamma' > 0$,
`‖resolvent C γ' w - resolvent C γ w‖ ≤ |γ' / γ - 1| * ‖w - resolvent C γ w‖`. -/
private theorem IsMaximalMonotone.norm_resolvent_sub_resolvent_le_ratio {C : H → Set H}
    (hC : IsMaximalMonotone C) {γ γ' : ℝ} (hγ : 0 < γ) (hγ' : 0 < γ') (w : H) :
    ‖resolvent C γ' w - resolvent C γ w‖ ≤ |γ' / γ - 1| * ‖w - resolvent C γ w‖ := by
  set p := resolvent C γ w
  set p' := resolvent C γ' w
  have hp : γ⁻¹ • (w - p) ∈ C p := hC.sub_resolvent_mem hγ w
  have hp' : γ'⁻¹ • (w - p') ∈ C p' := hC.sub_resolvent_mem hγ' w
  have hmono := hC.isSetMonotone hp' hp
  have hmul := mul_nonneg hγ'.le hmono
  rw [← real_inner_smul_right, smul_sub, smul_inv_smul₀ hγ'.ne', smul_smul,
    show γ' * γ⁻¹ = γ' / γ by ring] at hmul
  have hid : (w - p') - (γ' / γ) • (w - p) = (p - p') + (1 - γ' / γ) • (w - p) := by
    rw [sub_smul, one_smul]
    abel
  rw [hid, inner_add_right, real_inner_smul_right, show ⟪p' - p, p - p'⟫_ℝ = -‖p' - p‖ ^ 2 by
    rw [show p - p' = -(p' - p) by abel, inner_neg_right, real_inner_self_eq_norm_sq]] at hmul
  have hsq : ‖p' - p‖ ^ 2 ≤ |γ' / γ - 1| * ‖w - p‖ * ‖p' - p‖ := by
    have hcs : (1 - γ' / γ) * ⟪p' - p, w - p⟫_ℝ ≤ |γ' / γ - 1| * (‖p' - p‖ * ‖w - p‖) :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_sub_comm 1 (γ' / γ)]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (p' - p)) with h0 | hpos
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right (by linarith [sq (‖p' - p‖)]) hpos

/-- One-step shifted anchor bound: for `v ∈ B xStar` and `0 < γPrev`, `0 < γCurr`,
`‖nonstatDrsShift B γPrev γCurr z - (xStar + γCurr • v)‖ ^ 2 ≤
  (max 1 (γCurr / γPrev)) ^ 2 * ‖z - (xStar + γPrev • v)‖ ^ 2`. -/
theorem IsMaximalMonotone.norm_nonstatDrsShift_sub_sq_le {B : H → Set H} (hB : IsMaximalMonotone B)
    {γPrev γCurr : ℝ} (hPrev : 0 < γPrev) (hCurr : 0 < γCurr) {xStar v : H} (hvB : v ∈ B xStar)
    (z : H) :
    ‖nonstatDrsShift B γPrev γCurr z - (xStar + γCurr • v)‖ ^ 2 ≤
      max 1 (γCurr / γPrev) ^ 2 * ‖z - (xStar + γPrev • v)‖ ^ 2 := by
  set x := resolvent B γPrev z
  set u := γPrev⁻¹ • (z - x)
  have huB : u ∈ B x := hB.sub_resolvent_mem hPrev z
  have hmono : 0 ≤ ⟪x - xStar, u - v⟫_ℝ := hB.isSetMonotone huB hvB
  have hz_eq : z - (xStar + γPrev • v) = (x - xStar) + γPrev • (u - v) := by
    dsimp only [u]
    rw [smul_sub, smul_inv_smul₀ hPrev.ne']
    abel
  have hshift_eq : nonstatDrsShift B γPrev γCurr z - (xStar + γCurr • v) =
      (x - xStar) + γCurr • (u - v) := by
    rw [nonstatDrsShift_apply]
    have hsmul : (γCurr / γPrev) • (z - x) = γCurr • u := by
      dsimp only [u]
      rw [smul_smul, div_eq_mul_inv]
    rw [hsmul, smul_sub]
    abel
  have hexp1 : ‖z - (xStar + γPrev • v)‖ ^ 2 =
      ‖x - xStar‖ ^ 2 + 2 * γPrev * ⟪x - xStar, u - v⟫_ℝ + γPrev ^ 2 * ‖u - v‖ ^ 2 := by
    rw [hz_eq, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hPrev.le, mul_pow]
    ring
  have hexp2 : ‖nonstatDrsShift B γPrev γCurr z - (xStar + γCurr • v)‖ ^ 2 =
      ‖x - xStar‖ ^ 2 + 2 * γCurr * ⟪x - xStar, u - v⟫_ℝ + γCurr ^ 2 * ‖u - v‖ ^ 2 := by
    rw [hshift_eq, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hCurr.le, mul_pow]
    ring
  rw [hexp1, hexp2]
  set M := max 1 (γCurr / γPrev)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMρ : γCurr / γPrev ≤ M := le_max_right _ _
  have hc1 : (1 : ℝ) ≤ M ^ 2 := by nlinarith
  have hc2 : γCurr ≤ M ^ 2 * γPrev := by
    have hM_mul : γCurr ≤ M * γPrev := (div_le_iff₀ hPrev).mp hMρ
    have hle : M * γPrev ≤ M * (M * γPrev) := by nlinarith
    nlinarith
  have hc3 : γCurr ^ 2 ≤ M ^ 2 * γPrev ^ 2 := by
    have h1 : γCurr / γPrev ≤ M := hMρ
    have h2 : (γCurr / γPrev) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hPrev)] at h2
    linarith
  have hterm1 : ‖x - xStar‖ ^ 2 ≤ M ^ 2 * ‖x - xStar‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hc1
  have hterm2 : 2 * γCurr * ⟪x - xStar, u - v⟫_ℝ ≤ M ^ 2 * (2 * γPrev * ⟪x - xStar, u - v⟫_ℝ) := by
    nlinarith [hmono]
  have hterm3 : γCurr ^ 2 * ‖u - v‖ ^ 2 ≤ M ^ 2 * (γPrev ^ 2 * ‖u - v‖ ^ 2) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc3 (sq_nonneg _)
  linarith

/-- One-step firm-nonexpansiveness + step-shift descent inequality for `nonstatDrsStep`. -/
theorem IsMaximalMonotone.norm_nonstatDrsStep_sub_sq_le {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γPrev γCurr : ℝ} (hPrev : 0 < γPrev)
    (hCurr : 0 < γCurr) {xStar v : H} (hvA : -v ∈ A xStar) (hvB : v ∈ B xStar) (z : H) :
    ‖nonstatDrsStep A B γPrev γCurr z - (xStar + γCurr • v)‖ ^ 2 +
        ‖nonstatDrsStep A B γPrev γCurr z - nonstatDrsShift B γPrev γCurr z‖ ^ 2 ≤
      max 1 (γCurr / γPrev) ^ 2 * ‖z - (xStar + γPrev • v)‖ ^ 2 := by
  have hz_fix : xStar + γCurr • v ∈ Function.fixedPoints (drsOp A B γCurr) :=
    (hA.mem_fixedPoints_drsOp_add_smul hB hCurr hvA hvB).1
  have hsqne := (hA.isFirmlyNonexpansive_drsOp hB hCurr).isStronglyQuasiNonexpansive_one
    (nonstatDrsShift B γPrev γCurr z) (xStar + γCurr • v) hz_fix
  rw [one_mul, norm_sub_rev (nonstatDrsShift B γPrev γCurr z),
    ← nonstatDrsStep_eq_drsOp_shift A hB hPrev hCurr z] at hsqne
  exact hsqne.trans (hB.norm_nonstatDrsShift_sub_sq_le hPrev hCurr hvB z)

end ResolventVariationAndShift

/-! ### Weak and Finite-Dimensional Convergence of Non-Stationary DRS -/

section NonstationaryDRSConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma tendsto_of_summable_abs_diff {γ : ℕ → ℝ} {γMin γMax : ℝ}
    (hγ_Icc : ∀ k, γ k ∈ Set.Icc γMin γMax)
    (hγ_var : Summable (fun k ↦ |γ (k + 1) - γ k|)) :
    ∃ γLim ∈ Set.Icc γMin γMax, Tendsto γ atTop (𝓝 γLim) := by
  have hsum : Summable (fun k ↦ γ (k + 1) - γ k) := hγ_var.of_norm
  have hlim_sum : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (γ (k + 1) - γ k)) atTop
      (𝓝 (∑' k, (γ (k + 1) - γ k))) := hsum.hasSum.tendsto_sum_nat
  have hlim : Tendsto γ atTop (𝓝 (γ 0 + ∑' k, (γ (k + 1) - γ k))) := by
    have hconst : Tendsto (fun n ↦ γ 0 + ∑ k ∈ Finset.range n, (γ (k + 1) - γ k)) atTop
        (𝓝 (γ 0 + ∑' k, (γ (k + 1) - γ k))) := tendsto_const_nhds.add hlim_sum
    refine hconst.congr fun n ↦ ?_
    rw [Finset.sum_range_sub (fun k ↦ γ k) n, add_sub_cancel]
  exact ⟨_, isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall hγ_Icc), hlim⟩

private lemma norm_sub_sq_tendsto_and_bounded {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {γ : ℕ → ℝ} {γMin γMax γLim : ℝ} (hγMin : 0 < γMin)
    (hγ_Icc : ∀ k, γ k ∈ Set.Icc γMin γMax)
    (hγ_var : Summable (fun k ↦ |γ (k + 1) - γ k|))
    (hγ_lim : Tendsto γ atTop (𝓝 γLim)) (hγLim : γLim ∈ Set.Icc γMin γMax)
    {z : ℕ → H} (hstep : ∀ k, z (k + 1) = nonstatDrsStep A B (γ k) (γ (k + 1)) (z k)) :
    (∀ zStar ∈ Function.fixedPoints (drsOp A B γLim),
      ∃ l ≥ 0, Tendsto (fun k ↦ ‖z k - zStar‖) atTop (𝓝 l)) ∧
    ((Function.fixedPoints (drsOp A B γLim)).Nonempty →
      Bornology.IsBounded (Set.range z) ∧
      Tendsto (fun k ↦ z (k + 1) - nonstatDrsShift B (γ k) (γ (k + 1)) (z k)) atTop (𝓝 0)) := by
  let δ : ℕ → ℝ := fun k ↦ |γ (k + 1) - γ k| / γMin
  let η : ℕ → ℝ := fun k ↦ 2 * δ k + δ k ^ 2
  have hδ_nn : ∀ k, 0 ≤ δ k := fun k ↦ div_nonneg (abs_nonneg _) hγMin.le
  have hδ_sum : Summable δ := hγ_var.div_const γMin
  have hη_nn : ∀ k, 0 ≤ η k := fun k ↦ by dsimp [η]; positivity
  have hη_sum : Summable η := by
    have hδ0 : Tendsto δ atTop (𝓝 0) := hδ_sum.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hδ0).2 1 zero_lt_one)
    have hδ_sq : Summable (fun k ↦ δ k ^ 2) := (summable_nat_add_iff N).mp <|
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun k ↦ by have h1 := (hN (k + N) (Nat.le_add_left N k)).le; nlinarith [hδ_nn (k + N)])
        ((summable_nat_add_iff N).mpr hδ_sum)
    exact (hδ_sum.mul_left 2).add hδ_sq
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ hγMin.trans_le (hγ_Icc k).1
  have hγLim_pos : 0 < γLim := hγMin.trans_le hγLim.1
  have hM_le : ∀ k, max 1 (γ (k + 1) / γ k) ^ 2 ≤ 1 + η k := fun k ↦ by
    have h1 : max 1 (γ (k + 1) / γ k) ≤ 1 + δ k := max_le (by linarith [hδ_nn k]) <| by
      rw [div_le_iff₀ (hγ_pos k)]
      have habs : γ (k + 1) - γ k ≤ |γ (k + 1) - γ k| := le_abs_self _
      have hdiv : |γ (k + 1) - γ k| / γ k ≤ δ k :=
        div_le_div_of_nonneg_left (abs_nonneg _) hγMin (hγ_Icc k).1
      have hdm : |γ (k + 1) - γ k| / γ k * γ k ≤ δ k * γ k :=
        mul_le_mul_of_nonneg_right hdiv (hγ_pos k).le
      rw [div_mul_cancel₀ _ (hγ_pos k).ne'] at hdm
      linarith
    have h2 : max 1 (γ (k + 1) / γ k) ^ 2 ≤ (1 + δ k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    linarith [show (1 + δ k) ^ 2 = 1 + η k by dsimp [η]; ring]
  have hanchor : ∀ zStar ∈ Function.fixedPoints (drsOp A B γLim),
      (∃ l ≥ 0, Tendsto (fun k ↦ ‖z k - zStar‖) atTop (𝓝 l)) ∧
      Bornology.IsBounded (Set.range z) ∧
      Tendsto (fun k ↦ z (k + 1) - nonstatDrsShift B (γ k) (γ (k + 1)) (z k)) atTop (𝓝 0) := by
    intro zStar hzStar
    set xStar := resolvent B γLim zStar
    obtain ⟨v, hvB, hvA, hzStar_eq⟩ := (hA.mem_fixedPoints_drsOp_iff hB hγLim_pos).mp hzStar
    let u : ℕ → ℝ := fun k ↦ ‖z k - (xStar + γ k • v)‖ ^ 2
    let b : ℕ → ℝ := fun k ↦ ‖z (k + 1) - nonstatDrsShift B (γ k) (γ (k + 1)) (z k)‖ ^ 2
    have hrec : ∀ k, u (k + 1) ≤ (1 + η k) * u k - b k + 0 := fun k ↦ by
      have hs := hA.norm_nonstatDrsStep_sub_sq_le hB (hγ_pos k) (hγ_pos (k + 1)) hvA hvB (z k)
      rw [← hstep k] at hs
      have hmu : max 1 (γ (k + 1) / γ k) ^ 2 * u k ≤ (1 + η k) * u k :=
        mul_le_mul_of_nonneg_right (hM_le k) (sq_nonneg _)
      dsimp only [u, b]
      linarith
    obtain ⟨hbu, -, hb0, ⟨L, hL0, hLu⟩⟩ := robbins_siegmund_deterministic (u := u) (α := η)
      (b := b) (ε := fun _ ↦ 0) (fun _ ↦ sq_nonneg _) hη_nn (fun _ ↦ sq_nonneg _)
      (fun _ ↦ le_rfl) hrec hη_sum summable_zero
    have hnorm_diff : Tendsto (fun k ↦ ‖z k - (xStar + γ k • v)‖) atTop (𝓝 (Real.sqrt L)) := by
      have hLu' : Tendsto (fun k ↦ ‖z k - (xStar + γ k • v)‖ ^ 2) atTop (𝓝 L) := hLu
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto L).comp hLu'
    have hshift0 : Tendsto (fun k ↦ (γ k - γLim) • v) atTop (𝓝 0) := by
      simpa only [sub_self, zero_smul] using (hγ_lim.sub_const γLim).smul_const v
    have hlim_zStar : Tendsto (fun k ↦ ‖z k - zStar‖) atTop (𝓝 (Real.sqrt L)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) (by
          simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hnorm_diff).add hshift0.norm))
      have hdiff_vec : (z k - zStar) - (z k - (xStar + γ k • v)) = (γ k - γLim) • v := by
        rw [hzStar_eq, sub_smul]
        abel
      have htri := abs_norm_sub_norm_le (z k - zStar) (z k - (xStar + γ k • v))
      rw [hdiff_vec] at htri
      have htri2 := abs_sub_le ‖z k - zStar‖ ‖z k - (xStar + γ k • v)‖ (Real.sqrt L)
      rw [Real.norm_eq_abs]
      linarith
    have hbdd_z : Bornology.IsBounded (Set.range z) := by
      obtain ⟨M, hM⟩ := hbu
      rw [isBounded_iff_forall_norm_le]
      refine ⟨Real.sqrt (max 0 M) + ‖xStar‖ + max |γMin| |γMax| * ‖v‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      have hk1 : ‖z k - (xStar + γ k • v)‖ ≤ Real.sqrt (max 0 M) :=
        Real.le_sqrt_of_sq_le ((hM (Set.mem_range_self k)).trans (le_max_right _ _))
      have hγk : |γ k| ≤ max |γMin| |γMax| := by
        rw [abs_of_pos (hγ_pos k)]
        exact (hγ_Icc k).2.trans ((le_abs_self γMax).trans (le_max_right _ _))
      have h1 := norm_add_le (z k - (xStar + γ k • v)) (xStar + γ k • v)
      have h2 := norm_add_le xStar (γ k • v)
      rw [sub_add_cancel] at h1
      rw [norm_smul, Real.norm_eq_abs] at h2
      have hmul : |γ k| * ‖v‖ ≤ max |γMin| |γMax| * ‖v‖ :=
        mul_le_mul_of_nonneg_right hγk (norm_nonneg v)
      linarith
    have hres0 : Tendsto (fun k ↦ z (k + 1) - nonstatDrsShift B (γ k) (γ (k + 1)) (z k))
        atTop (𝓝 0) := by
      have hb0' : Tendsto (fun k ↦ ‖z (k + 1) - nonstatDrsShift B (γ k) (γ (k + 1)) (z k)‖ ^ 2)
          atTop (𝓝 0) := hb0
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hb0'
    exact ⟨⟨Real.sqrt L, Real.sqrt_nonneg _, hlim_zStar⟩, hbdd_z, hres0⟩
  refine ⟨fun zStar hzStar ↦ (hanchor zStar hzStar).1, fun ⟨z₀, hz₀⟩ ↦ (hanchor z₀ hz₀).2⟩

private lemma tendsto_res_drsOp_zero {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {γ : ℕ → ℝ} {γMin γMax γLim : ℝ} (hγMin : 0 < γMin)
    (hγ_Icc : ∀ k, γ k ∈ Set.Icc γMin γMax) (hγ_lim : Tendsto γ atTop (𝓝 γLim))
    (hγLim : γLim ∈ Set.Icc γMin γMax) {z : ℕ → H}
    (hstep : ∀ k, z (k + 1) = nonstatDrsStep A B (γ k) (γ (k + 1)) (z k))
    (hbdd_z : Bornology.IsBounded (Set.range z))
    (hstep0 : Tendsto (fun k ↦ z (k + 1) - nonstatDrsShift B (γ k) (γ (k + 1)) (z k))
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ z k - drsOp A B γLim (z k)) atTop (𝓝 0) := by
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ hγMin.trans_le (hγ_Icc k).1
  have hγLim_pos : 0 < γLim := hγMin.trans_le hγLim.1
  have hγMax_nn : 0 ≤ γMax := hγMin.le.trans ((hγ_Icc 0).1.trans (hγ_Icc 0).2)
  obtain ⟨Cz, hCz⟩ := isBounded_iff_forall_norm_le.mp hbdd_z
  have hCz_nn : 0 ≤ Cz := (norm_nonneg (z 0)).trans (hCz (z 0) (Set.mem_range_self 0))
  have hB_lip : ∀ {r : ℝ}, 0 < r → LipschitzWith 1 (resolvent B r) :=
    fun hr ↦ (hB.isFirmlyNonexpansive_resolvent hr).lipschitzWith_one
  have hA_lip : LipschitzWith 1 (resolvent A γLim) :=
    (hA.isFirmlyNonexpansive_resolvent hγLim_pos).lipschitzWith_one
  let x₀ := resolvent B γLim 0
  have hx_bd : ∀ k, ‖resolvent B (γ k) (z k) - x₀‖ ≤
      Cz + |γ k / γLim - 1| * ‖x₀‖ := fun k ↦ by
    have h1 : ‖resolvent B (γ k) (z k) - resolvent B (γ k) 0‖ ≤ ‖z k‖ := by
      have hd := (hB_lip (hγ_pos k)).dist_le_mul (z k) 0
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm, sub_zero] using hd
    have h2 : ‖resolvent B (γ k) 0 - x₀‖ ≤ |γ k / γLim - 1| * ‖0 - x₀‖ :=
      hB.norm_resolvent_sub_resolvent_le_ratio hγLim_pos (hγ_pos k) 0
    rw [zero_sub, norm_neg] at h2
    calc ‖resolvent B (γ k) (z k) - x₀‖
        ≤ ‖resolvent B (γ k) (z k) - resolvent B (γ k) 0‖ + ‖resolvent B (γ k) 0 - x₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Cz + |γ k / γLim - 1| * ‖x₀‖ :=
          add_le_add (h1.trans (hCz (z k) (Set.mem_range_self k))) h2
  have hγ_ratio_bd : ∀ k, |γ k / γLim - 1| ≤ γMax / γMin + 1 := fun k ↦
    (abs_sub _ _).trans <| by
      rw [abs_of_pos (div_pos (hγ_pos k) hγLim_pos), abs_one]
      have hd1 : γ k / γLim ≤ γMax / γLim := div_le_div_of_nonneg_right (hγ_Icc k).2 hγLim_pos.le
      have hd2 : γMax / γLim ≤ γMax / γMin := div_le_div_of_nonneg_left hγMax_nn hγMin hγLim.1
      linarith
  let Bx : ℝ := Cz + (γMax / γMin + 1) * ‖x₀‖ + ‖x₀‖
  have hx_norm_bd : ∀ k, ‖resolvent B (γ k) (z k)‖ ≤ Bx := fun k ↦ by
    calc ‖resolvent B (γ k) (z k)‖
        ≤ ‖resolvent B (γ k) (z k) - x₀‖ + ‖x₀‖ := norm_le_norm_sub_add _ _
      _ ≤ Bx := by
          have := mul_le_mul_of_nonneg_right (hγ_ratio_bd k) (norm_nonneg x₀)
          linarith [hx_bd k]
  have hBx_nn : 0 ≤ Bx := (norm_nonneg _).trans (hx_norm_bd 0)
  have hshift_zero : Tendsto (fun k ↦ nonstatDrsShift B (γ k) (γ (k + 1)) (z k) - z k)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by
        have hdiff : Tendsto (fun k ↦ |γ (k + 1) / γ k - 1| * (Cz + Bx)) atTop (𝓝 0) := by
          have hq : Tendsto (fun k ↦ γ (k + 1) / γ k) atTop (𝓝 (γLim / γLim)) :=
            (hγ_lim.comp (tendsto_add_atTop_nat 1)).div hγ_lim hγLim_pos.ne'
          rw [div_self hγLim_pos.ne'] at hq
          simpa using ((hq.sub_const 1).abs).mul_const (Cz + Bx)
        exact hdiff)
    have hrew : nonstatDrsShift B (γ k) (γ (k + 1)) (z k) - z k =
        (γ (k + 1) / γ k - 1) • (z k - resolvent B (γ k) (z k)) := by
      rw [nonstatDrsShift_apply, sub_smul, one_smul]
      abel
    rw [hrew, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (norm_sub_le _ _).trans (add_le_add (hCz _ (mem_range_self k)) (hx_norm_bd k))
  have hx_lim_diff : Tendsto (fun k ↦ resolvent B (γ k) (z k) - resolvent B γLim (z k))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by
        have hq : Tendsto (fun k ↦ |γ k / γLim - 1| * (Cz + ‖x₀‖ + Cz)) atTop (𝓝 0) := by
          simpa [div_self hγLim_pos.ne'] using
            (((hγ_lim.div_const γLim).sub_const 1).abs).mul_const (Cz + ‖x₀‖ + Cz)
        exact hq)
    have hres := hB.norm_resolvent_sub_resolvent_le_ratio hγLim_pos (hγ_pos k) (z k)
    refine hres.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    have hzk0 : ‖resolvent B γLim (z k) - x₀‖ ≤ Cz := by
      have hd := (hB_lip hγLim_pos).dist_le_mul (z k) 0
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_zero_right] at hd
      exact hd.trans (hCz (z k) (mem_range_self k))
    calc ‖z k - resolvent B γLim (z k)‖ ≤ ‖z k‖ + ‖resolvent B γLim (z k)‖ := norm_sub_le _ _
      _ ≤ Cz + (‖resolvent B γLim (z k) - x₀‖ + ‖x₀‖) :=
          add_le_add (hCz _ (mem_range_self k)) (norm_le_norm_sub_add _ _)
      _ ≤ Cz + (‖x₀‖ + Cz) := by linarith
      _ = Cz + ‖x₀‖ + Cz := by ring
  let w : ℕ → H := fun k ↦ (2 : ℝ) • resolvent B (γ k) (z k) -
      nonstatDrsShift B (γ k) (γ (k + 1)) (z k)
  let wLim : ℕ → H := fun k ↦ (2 : ℝ) • resolvent B γLim (z k) - z k
  have hw_diff : Tendsto (fun k ↦ w k - wLim k) atTop (𝓝 0) := by
    have heq : ∀ k, w k - wLim k =
        (2 : ℝ) • (resolvent B (γ k) (z k) - resolvent B γLim (z k)) -
          (nonstatDrsShift B (γ k) (γ (k + 1)) (z k) - z k) := fun k ↦ by
      dsimp only [w, wLim]
      rw [smul_sub]
      abel
    simp_rw [heq]
    simpa using (hx_lim_diff.const_smul (2 : ℝ)).sub hshift_zero
  have hw_bd : ∃ Cw ≥ 0, ∀ k, ‖w k‖ ≤ Cw := by
    refine ⟨2 * Bx + (Cz + (γMax / γMin + 1) * (Cz + Bx)), by positivity, fun k ↦ ?_⟩
    have hsh : ‖nonstatDrsShift B (γ k) (γ (k + 1)) (z k)‖ ≤
        Cz + (γMax / γMin + 1) * (Cz + Bx) := by
      calc ‖nonstatDrsShift B (γ k) (γ (k + 1)) (z k)‖
          ≤ ‖nonstatDrsShift B (γ k) (γ (k + 1)) (z k) - z k‖ + ‖z k‖ :=
            norm_le_norm_sub_add _ _
        _ ≤ |γ (k + 1) / γ k - 1| * (Cz + Bx) + Cz := by
            have h1 := hCz (z k) (mem_range_self k)
            have hrew : nonstatDrsShift B (γ k) (γ (k + 1)) (z k) - z k =
                (γ (k + 1) / γ k - 1) • (z k - resolvent B (γ k) (z k)) := by
              rw [nonstatDrsShift_apply, sub_smul, one_smul]
              abel
            rw [hrew, norm_smul, Real.norm_eq_abs]
            have h2 := (norm_sub_le _ _).trans (add_le_add h1 (hx_norm_bd k))
            exact add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) h1
        _ ≤ (γMax / γMin + 1) * (Cz + Bx) + Cz := by
            gcongr
            exact (abs_sub _ _).trans <| by
              rw [abs_of_pos (div_pos (hγ_pos (k + 1)) (hγ_pos k)), abs_one]
              have hd1 : γ (k + 1) / γ k ≤ γMax / γ k :=
                div_le_div_of_nonneg_right (hγ_Icc (k + 1)).2 (hγ_pos k).le
              have hd2 : γMax / γ k ≤ γMax / γMin :=
                div_le_div_of_nonneg_left hγMax_nn hγMin (hγ_Icc k).1
              linarith
        _ = Cz + (γMax / γMin + 1) * (Cz + Bx) := by ring
    calc ‖w k‖ ≤ ‖(2 : ℝ) • resolvent B (γ k) (z k)‖ +
          ‖nonstatDrsShift B (γ k) (γ (k + 1)) (z k)‖ := norm_sub_le _ _
      _ = 2 * ‖resolvent B (γ k) (z k)‖ + ‖nonstatDrsShift B (γ k) (γ (k + 1)) (z k)‖ := by
          rw [norm_smul, Real.norm_ofNat]
      _ ≤ 2 * Bx + (Cz + (γMax / γMin + 1) * (Cz + Bx)) :=
          add_le_add (by linarith [hx_norm_bd k]) hsh
  obtain ⟨Cw, hCw_nn, hCw⟩ := hw_bd
  have hresA_diff : Tendsto (fun k ↦ resolvent A (γ (k + 1)) (w k) - resolvent A γLim (wLim k))
      atTop (𝓝 0) := by
    have hA_sub_lip : ∀ k,
        ‖resolvent A γLim (w k) - resolvent A γLim (wLim k)‖ ≤ ‖w k - wLim k‖ := fun k ↦ by
      simpa [dist_eq_norm] using hA_lip.dist_le_mul (w k) (wLim k)
    have hA_γ_diff : ∀ k, ‖resolvent A (γ (k + 1)) (w k) - resolvent A γLim (w k)‖ ≤
        |γ (k + 1) / γLim - 1| * (Cw + Cw + ‖resolvent A γLim 0‖) := fun k ↦ by
      refine (hA.norm_resolvent_sub_resolvent_le_ratio hγLim_pos (hγ_pos (k + 1)) (w k)).trans
        (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      have h0 : ‖resolvent A γLim (w k) - resolvent A γLim 0‖ ≤ Cw := by
        have hd := hA_lip.dist_le_mul (w k) 0
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_zero_right] at hd
        exact hd.trans (hCw k)
      calc ‖w k - resolvent A γLim (w k)‖ ≤ ‖w k‖ + ‖resolvent A γLim (w k)‖ := norm_sub_le _ _
        _ ≤ Cw + (‖resolvent A γLim (w k) - resolvent A γLim 0‖ + ‖resolvent A γLim 0‖) :=
            add_le_add (hCw k) (norm_le_norm_sub_add _ _)
        _ ≤ Cw + Cw + ‖resolvent A γLim 0‖ := by linarith
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_sub_le_norm_sub_add_norm_sub _ (resolvent A γLim (w k)) _).trans
        (add_le_add (hA_γ_diff k) (hA_sub_lip k)))
      (by
        have h1 : Tendsto (fun k ↦ |γ (k + 1) / γLim - 1| * (Cw + Cw + ‖resolvent A γLim 0‖))
            atTop (𝓝 0) := by
          simpa [div_self hγLim_pos.ne'] using
            ((((hγ_lim.comp (tendsto_add_atTop_nat 1)).div_const γLim).sub_const 1).abs).mul_const
              (Cw + Cw + ‖resolvent A γLim 0‖)
        simpa using h1.add (tendsto_zero_iff_norm_tendsto_zero.mp hw_diff))
  have hfinal_eq : ∀ k, z k - drsOp A B γLim (z k) =
      -(z (k + 1) - nonstatDrsShift B (γ k) (γ (k + 1)) (z k)) +
        (resolvent A (γ (k + 1)) (w k) - resolvent A γLim (wLim k)) -
        (resolvent B (γ k) (z k) - resolvent B γLim (z k)) := fun k ↦ by
    have hz_step : z (k + 1) - nonstatDrsShift B (γ k) (γ (k + 1)) (z k) =
        resolvent A (γ (k + 1)) (w k) - resolvent B (γ k) (z k) := by
      rw [hstep k, nonstatDrsStep_eq_drsOp_shift A hB (hγ_pos k) (hγ_pos (k + 1)) (z k),
        drsOp_apply, hB.resolvent_nonstatDrsShift (hγ_pos k) (hγ_pos (k + 1)) (z k)]
      change (resolvent A (γ (k + 1)) (w k) +
          nonstatDrsShift B (γ k) (γ (k + 1)) (z k) - resolvent B (γ k) (z k)) -
          nonstatDrsShift B (γ k) (γ (k + 1)) (z k) = _
      abel
    rw [hz_step, drsOp_apply]
    change z k - (resolvent A γLim (wLim k) + z k - resolvent B γLim (z k)) = _
    abel
  simp_rw [hfinal_eq]
  simpa using (hstep0.neg.add hresA_diff).sub hx_lim_diff

private lemma tendsto_shadow_toWeakSpace {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {γ : ℕ → ℝ} {γMin γMax γLim : ℝ} (hγMin : 0 < γMin)
    (hγ_Icc : ∀ k, γ k ∈ Set.Icc γMin γMax) (hγ_lim : Tendsto γ atTop (𝓝 γLim))
    (hγLim : γLim ∈ Set.Icc γMin γMax) {z : ℕ → H}
    (hstep : ∀ k, z (k + 1) = nonstatDrsStep A B (γ k) (γ (k + 1)) (z k))
    (hbdd_z : Bornology.IsBounded (Set.range z))
    (hstep0 : Tendsto (fun k ↦ z (k + 1) - nonstatDrsShift B (γ k) (γ (k + 1)) (z k))
      atTop (𝓝 0))
    {zStar : H} (hzStar_lim : Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop
      (𝓝 (toWeakSpace ℝ H zStar))) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (resolvent B (γ k) (z k))) atTop
      (𝓝 (toWeakSpace ℝ H (resolvent B γLim zStar))) := by
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ hγMin.trans_le (hγ_Icc k).1
  have hγLim_pos : 0 < γLim := hγMin.trans_le hγLim.1
  have hγMax_nn : 0 ≤ γMax := hγMin.le.trans ((hγ_Icc 0).1.trans (hγ_Icc 0).2)
  let x : ℕ → H := fun k ↦ resolvent B (γ k) (z k)
  let y : ℕ → H := fun k ↦ resolvent A (γ (k + 1))
    ((2 : ℝ) • x k - nonstatDrsShift B (γ k) (γ (k + 1)) (z k))
  let u : ℕ → H := fun k ↦ (γ k)⁻¹ • (z k - x k)
  let v : ℕ → H := fun k ↦ (γ (k + 1))⁻¹ •
    (((2 : ℝ) • x k - nonstatDrsShift B (γ k) (γ (k + 1)) (z k)) - y k)
  obtain ⟨Cz, hCz⟩ := isBounded_iff_forall_norm_le.mp hbdd_z
  have hB_lip : ∀ {r : ℝ}, 0 < r → LipschitzWith 1 (resolvent B r) :=
    fun hr ↦ (hB.isFirmlyNonexpansive_resolvent hr).lipschitzWith_one
  have hbdd_x : Bornology.IsBounded (Set.range x) := by
    rw [isBounded_iff_forall_norm_le]
    let x₀ := resolvent B γLim 0
    refine ⟨Cz + (γMax / γMin + 1) * ‖x₀‖ + ‖x₀‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h1 : ‖x k - resolvent B (γ k) 0‖ ≤ Cz := by
      have hd := (hB_lip (hγ_pos k)).dist_le_mul (z k) 0
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_zero_right] at hd
      exact hd.trans (hCz (z k) (mem_range_self k))
    have h2 : ‖resolvent B (γ k) 0 - x₀‖ ≤ |γ k / γLim - 1| * ‖x₀‖ := by
      simpa [x₀, zero_sub, norm_neg] using
        hB.norm_resolvent_sub_resolvent_le_ratio hγLim_pos (hγ_pos k) 0
    have h3 : |γ k / γLim - 1| ≤ γMax / γMin + 1 := (abs_sub _ _).trans <| by
      rw [abs_of_pos (div_pos (hγ_pos k) hγLim_pos), abs_one]
      have hd1 : γ k / γLim ≤ γMax / γLim := div_le_div_of_nonneg_right (hγ_Icc k).2 hγLim_pos.le
      have hd2 : γMax / γLim ≤ γMax / γMin := div_le_div_of_nonneg_left hγMax_nn hγMin hγLim.1
      linarith
    have h2' : ‖resolvent B (γ k) 0 - x₀‖ ≤ (γMax / γMin + 1) * ‖x₀‖ :=
      h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    have h4 : ‖x k - x₀‖ ≤ Cz + (γMax / γMin + 1) * ‖x₀‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2')
    linarith [norm_le_norm_sub_add (x k) x₀]
  obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp hbdd_x
  have hxy_eq : ∀ k, y k - x k = z (k + 1) - nonstatDrsShift B (γ k) (γ (k + 1)) (z k) := by
    intro k
    rw [hstep k, nonstatDrsStep_eq_drsOp_shift A hB (hγ_pos k) (hγ_pos (k + 1)) (z k),
      drsOp_apply, hB.resolvent_nonstatDrsShift (hγ_pos k) (hγ_pos (k + 1)) (z k)]
    have hrew : y k = resolvent A (γ (k + 1))
        ((2 : ℝ) • resolvent B (γ k) (z k) - nonstatDrsShift B (γ k) (γ (k + 1)) (z k)) := rfl
    rw [← hrew]
    change _ = y k + nonstatDrsShift B (γ k) (γ (k + 1)) (z k) - x k -
      nonstatDrsShift B (γ k) (γ (k + 1)) (z k)
    abel
  have huv_eq : ∀ k, v k + u k = (γ (k + 1))⁻¹ • (x k - y k) := fun k ↦ by
    have hshift_x : nonstatDrsShift B (γ k) (γ (k + 1)) (z k) - x k = γ (k + 1) • u k := by
      dsimp only [u, x]
      rw [nonstatDrsShift_apply, add_sub_cancel_left, smul_smul, div_eq_mul_inv]
    dsimp only [v]
    rw [show (2 : ℝ) • x k - nonstatDrsShift B (γ k) (γ (k + 1)) (z k) - y k =
        (x k - y k) - (nonstatDrsShift B (γ k) (γ (k + 1)) (z k) - x k) by
        rw [two_smul]; abel,
      hshift_x, smul_sub, inv_smul_smul₀ (hγ_pos (k + 1)).ne']
    abel
  have hvu_zero : Tendsto (fun k ↦ v k + u k) atTop (𝓝 0) := by
    simp_rw [huv_eq]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hstep0).const_mul γMin⁻¹)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hγ_pos (k + 1)).le),
      norm_sub_rev, hxy_eq k]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ hγMin (hγ_Icc (k + 1)).1) (norm_nonneg _)
  have hbdd_v : ∃ Cv ≥ 0, ∀ k, ‖v k‖ ≤ Cv := by
    have hbd_uv : Bornology.IsBounded (Set.range (fun k ↦ v k + u k)) :=
      hvu_zero.cauchySeq.isBounded_range
    obtain ⟨Cuv, hCuv⟩ := isBounded_iff_forall_norm_le.mp hbd_uv
    have hCuv_nn : 0 ≤ Cuv := (norm_nonneg _).trans (hCuv _ (mem_range_self 0))
    have hCz_nn : 0 ≤ Cz := (norm_nonneg _).trans (hCz _ (mem_range_self 0))
    have hCx_nn : 0 ≤ Cx := (norm_nonneg _).trans (hCx _ (mem_range_self 0))
    refine ⟨Cuv + γMin⁻¹ * (Cz + Cx), by positivity, fun k ↦ ?_⟩
    have hu_le : ‖u k‖ ≤ γMin⁻¹ * (Cz + Cx) := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hγ_pos k).le)]
      exact mul_le_mul (inv_anti₀ hγMin (hγ_Icc k).1)
        ((norm_sub_le _ _).trans (add_le_add (hCz _ (mem_range_self k))
          (hCx _ (mem_range_self k)))) (norm_nonneg _) (inv_nonneg.mpr hγMin.le)
    calc ‖v k‖ = ‖(v k + u k) - u k‖ := by abel_nf
      _ ≤ ‖v k + u k‖ + ‖u k‖ := norm_sub_le _ _
      _ ≤ Cuv + γMin⁻¹ * (Cz + Cx) := add_le_add (hCuv _ (mem_range_self k)) hu_le
  obtain ⟨Cv, hCv_nn, hCv⟩ := hbdd_v
  refine tendsto_toWeakSpace_of_isBounded_of_subseq_eq hbdd_x fun φ hφ xHat hxHat ↦ ?_
  set uHat := γLim⁻¹ • (zStar - xHat)
  have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (u (φ k))) atTop
      (𝓝 (toWeakSpace ℝ H uHat)) := by
    rw [tendsto_toWeakSpace_iff_forall_inner_tendsto]
    intro w
    have h1 : Tendsto (fun k ↦ (γ (φ k))⁻¹) atTop (𝓝 γLim⁻¹) :=
      (hγ_lim.comp hφ.tendsto_atTop).inv₀ hγLim_pos.ne'
    have h2 : Tendsto (fun k ↦ ⟪w, z (φ k) - x (φ k)⟫_ℝ) atTop (𝓝 ⟪w, zStar - xHat⟫_ℝ) := by
      simp_rw [inner_sub_right]
      exact (tendsto_inner_of_tendsto_toWeakSpace (hzStar_lim.comp hφ.tendsto_atTop) w).sub
        (tendsto_inner_of_tendsto_toWeakSpace hxHat w)
    simpa only [u, uHat, real_inner_smul_right] using h1.mul h2
  have hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (v (φ k))) atTop
      (𝓝 (toWeakSpace ℝ H (-uHat))) := by
    rw [tendsto_toWeakSpace_iff_forall_inner_tendsto]
    intro w
    have hvu_in : Tendsto (fun k ↦ ⟪w, v (φ k) + u (φ k)⟫_ℝ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, inner_zero_right] using
        (tendsto_const_nhds (x := w)).inner (hvu_zero.comp hφ.tendsto_atTop)
    have hu_in := tendsto_inner_of_tendsto_toWeakSpace hu_weak w
    have hsub : Tendsto (fun k ↦ ⟪w, v (φ k)⟫_ℝ) atTop (𝓝 (0 - ⟪w, uHat⟫_ℝ)) :=
      (hvu_in.sub hu_in).congr fun k ↦ by rw [inner_add_right]; ring
    simpa only [zero_sub, inner_neg_right] using hsub
  let P : Bool → H → Set H := fun b ↦ cond b A B
  have hP_max : IsMaximalMonotone (prodOp P) :=
    IsMaximalMonotone.prodOp fun b ↦ by cases b <;> assumption
  let xPair : PiLp 2 (fun _ : Bool ↦ H) := WithLp.toLp 2 (fun _ ↦ xHat)
  let uPair : PiLp 2 (fun _ : Bool ↦ H) := WithLp.toLp 2 (fun b ↦ cond b (-uHat) uHat)
  have hprod_mono : ∀ (p q : PiLp 2 (fun _ : Bool ↦ H)), q ∈ prodOp P p →
      0 ≤ ⟪xPair - p, uPair - q⟫_ℝ := by
    intro p q hq
    rw [mem_prodOp_iff] at hq
    set a := p true; set b := p false
    set gA : H := q true; set gB : H := q false
    have hqA : gA ∈ A a := hq true
    have hqB : gB ∈ B b := hq false
    have hin : ∀ k, 0 ≤ ⟪y (φ k) - a, v (φ k) - gA⟫_ℝ + ⟪x (φ k) - b, u (φ k) - gB⟫_ℝ :=
      fun k ↦ add_nonneg
        (hA.isSetMonotone (hA.sub_resolvent_mem (hγ_pos (φ k + 1)) _) hqA)
        (hB.isSetMonotone (hB.sub_resolvent_mem (hγ_pos (φ k)) _) hqB)
    have hdecomp : ∀ k, ⟪y (φ k) - a, v (φ k) - gA⟫_ℝ + ⟪x (φ k) - b, u (φ k) - gB⟫_ℝ =
        ⟪x (φ k), v (φ k) + u (φ k)⟫_ℝ + ⟪y (φ k) - x (φ k), v (φ k) - gA⟫_ℝ -
          ⟪a, v (φ k) - gA⟫_ℝ - ⟪b, u (φ k) - gB⟫_ℝ - ⟪gA + gB, x (φ k)⟫_ℝ := fun k ↦ by
      have h1 : ⟪y (φ k) - a, v (φ k) - gA⟫_ℝ = ⟪x (φ k), v (φ k)⟫_ℝ - ⟪x (φ k), gA⟫_ℝ +
          ⟪y (φ k) - x (φ k), v (φ k) - gA⟫_ℝ - ⟪a, v (φ k) - gA⟫_ℝ := by
        rw [show y (φ k) - a = x (φ k) + (y (φ k) - x (φ k)) - a by abel,
          inner_sub_left, inner_add_left, inner_sub_right (x (φ k))]
      have h2 : ⟪x (φ k) - b, u (φ k) - gB⟫_ℝ =
          ⟪x (φ k), u (φ k)⟫_ℝ - ⟪x (φ k), gB⟫_ℝ - ⟪b, u (φ k) - gB⟫_ℝ := by
        rw [inner_sub_left, inner_sub_right (x (φ k))]
      have h3 : ⟪x (φ k), v (φ k) + u (φ k)⟫_ℝ =
          ⟪x (φ k), v (φ k)⟫_ℝ + ⟪x (φ k), u (φ k)⟫_ℝ :=
        inner_add_right _ _ _
      have h4 : ⟪gA + gB, x (φ k)⟫_ℝ = ⟪x (φ k), gA⟫_ℝ + ⟪x (φ k), gB⟫_ℝ := by
        rw [inner_add_left, real_inner_comm gA, real_inner_comm gB]
      linarith
    have ht1 : Tendsto (fun k ↦ ⟪x (φ k), v (φ k) + u (φ k)⟫_ℝ) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k ↦ (abs_real_inner_le_norm _ _).trans <|
        mul_le_mul_of_nonneg_right (hCx (x (φ k)) (mem_range_self _)) (norm_nonneg _))
        (by simpa using ((tendsto_zero_iff_norm_tendsto_zero.mp hvu_zero).comp
          hφ.tendsto_atTop).const_mul Cx)
    have ht2 : Tendsto (fun k ↦ ⟪y (φ k) - x (φ k), v (φ k) - gA⟫_ℝ) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k ↦ (abs_real_inner_le_norm _ _).trans <|
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add (hCv (φ k)) le_rfl)) (norm_nonneg _))
        (by
          simp_rw [hxy_eq]
          simpa using ((tendsto_zero_iff_norm_tendsto_zero.mp hstep0).comp
            hφ.tendsto_atTop).mul_const (Cv + ‖gA‖))
    have ht3 : Tendsto (fun k ↦ ⟪a, v (φ k) - gA⟫_ℝ) atTop (𝓝 ⟪a, -uHat - gA⟫_ℝ) := by
      simp_rw [inner_sub_right]
      exact (tendsto_inner_of_tendsto_toWeakSpace hv_weak a).sub_const _
    have ht4 : Tendsto (fun k ↦ ⟪b, u (φ k) - gB⟫_ℝ) atTop (𝓝 ⟪b, uHat - gB⟫_ℝ) := by
      simp_rw [inner_sub_right]
      exact (tendsto_inner_of_tendsto_toWeakSpace hu_weak b).sub_const _
    have ht5 : Tendsto (fun k ↦ ⟪gA + gB, x (φ k)⟫_ℝ) atTop (𝓝 ⟪gA + gB, xHat⟫_ℝ) :=
      tendsto_inner_of_tendsto_toWeakSpace hxHat (gA + gB)
    have hlim_rhs : Tendsto (fun k ↦
        ⟪y (φ k) - a, v (φ k) - gA⟫_ℝ + ⟪x (φ k) - b, u (φ k) - gB⟫_ℝ) atTop
        (𝓝 ⟪xPair - p, uPair - q⟫_ℝ) := by
      simp_rw [hdecomp]
      have hsub_lim := (((ht1.add ht2).sub ht3).sub ht4).sub ht5
      refine hsub_lim.congr' (Eventually.of_forall fun _ ↦ rfl) |>.mono_right ?_
      have heq_lim : 0 + 0 - ⟪a, -uHat - gA⟫_ℝ - ⟪b, uHat - gB⟫_ℝ - ⟪gA + gB, xHat⟫_ℝ =
          ⟪xPair - p, uPair - q⟫_ℝ := by
        rw [PiLp.inner_apply, Fintype.sum_bool]
        change 0 + 0 - ⟪a, -uHat - gA⟫_ℝ - ⟪b, uHat - gB⟫_ℝ - ⟪gA + gB, xHat⟫_ℝ =
          ⟪xHat - p true, -uHat - q true⟫_ℝ + ⟪xHat - p false, uHat - q false⟫_ℝ
        simp only [a, b, gA, gB, inner_sub_left, inner_sub_right, inner_add_left, inner_neg_right,
          real_inner_comm gA xHat, real_inner_comm gB xHat]
        ring
      rw [heq_lim]
    exact ge_of_tendsto hlim_rhs (Eventually.of_forall hin)
  have hmem_pair := hP_max.mem_of_monotone (x := xPair) (u := uPair) hprod_mono
  rw [mem_prodOp_iff] at hmem_pair
  exact (hB.eq_resolvent_iff_mem hγLim_pos).mpr (hmem_pair false)

/-- **Weak convergence of non-stationary Douglas–Rachford splitting**: let `A, B : H → Set H` be
maximally monotone operators on a real Hilbert space with `(zeroSet (opAdd A B)).Nonempty`. If
`z : ℕ → H` satisfies `z (k + 1) = nonstatDrsStep A B (γ k) (γ (k + 1)) (z k)` with
`γ k ∈ [γMin, γMax]` (`0 < γMin`) and `Summable (fun k ↦ |γ (k + 1) - γ k|)`, then:
1. `γ` converges to some `γLim ∈ [γMin, γMax]`;
2. `z k` converges weakly to a fixed point `zStar ∈ Function.fixedPoints (drsOp A B γLim)`;
3. the shadow sequence `resolvent B (γ k) (z k)` converges weakly to
   `xStar = resolvent B γLim zStar ∈ zeroSet (opAdd A B)`. -/
theorem nonstationary_drs_tendsto_toWeakSpace {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hzer : (zeroSet (opAdd A B)).Nonempty)
    {γ : ℕ → ℝ} {γMin γMax : ℝ} (hγMin : 0 < γMin)
    (hγ_Icc : ∀ k, γ k ∈ Set.Icc γMin γMax)
    (hγ_var : Summable (fun k ↦ |γ (k + 1) - γ k|))
    {z : ℕ → H} (hstep : ∀ k, z (k + 1) = nonstatDrsStep A B (γ k) (γ (k + 1)) (z k)) :
    ∃ γLim ∈ Set.Icc γMin γMax, ∃ zStar xStar : H,
      Tendsto γ atTop (𝓝 γLim) ∧
      zStar ∈ Function.fixedPoints (drsOp A B γLim) ∧
      xStar = resolvent B γLim zStar ∧
      xStar ∈ zeroSet (opAdd A B) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H zStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (resolvent B (γ k) (z k))) atTop
        (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨γLim, hγLim, hγ_lim⟩ := tendsto_of_summable_abs_diff hγ_Icc hγ_var
  have hγLim_pos : 0 < γLim := hγMin.trans_le hγLim.1
  have hfix : (Function.fixedPoints (drsOp A B γLim)).Nonempty :=
    (hA.fixedPoints_drsOp_nonempty_iff hB hγLim_pos).mpr hzer
  obtain ⟨hdist, hbdd_step⟩ := norm_sub_sq_tendsto_and_bounded hA hB hγMin hγ_Icc hγ_var
    hγ_lim hγLim hstep
  obtain ⟨hbdd_z, hstep0⟩ := hbdd_step hfix
  have hres0 := tendsto_res_drsOp_zero hA hB hγMin hγ_Icc hγ_lim hγLim hstep hbdd_z hstep0
  have hdemi : IsWeaklyDemiclosedAtZero (drsOp A B γLim) :=
    (hA.isFirmlyNonexpansive_drsOp hB hγLim_pos).isWeaklyDemiclosedAtZero
  have hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ w : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (z (φ k))) atTop (𝓝 (toWeakSpace ℝ H w)) →
      w ∈ Function.fixedPoints (drsOp A B γLim) := fun φ hφ w hw ↦
    hdemi (fun k ↦ z (φ k)) w hw (hres0.comp hφ.tendsto_atTop)
  obtain ⟨zStar, φ₀, hφ₀, hlim₀⟩ := exists_subseq_tendsto_toWeakSpace_of_isBounded hbdd_z
  have hzStar_mem : zStar ∈ Function.fixedPoints (drsOp A B γLim) := hcluster φ₀ hφ₀ zStar hlim₀
  have huniq : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {w : H},
      Tendsto (fun k ↦ toWeakSpace ℝ H (z (φ k))) atTop (𝓝 (toWeakSpace ℝ H w)) →
      w = zStar := fun {φ} hφ {w} hlim_w ↦ by
    have hw_mem : w ∈ Function.fixedPoints (drsOp A B γLim) := hcluster φ hφ w hlim_w
    obtain ⟨l₁, -, hl₁⟩ := hdist w hw_mem
    obtain ⟨l₂, -, hl₂⟩ := hdist zStar hzStar_mem
    have hdiff : Tendsto (fun n ↦ ‖z n - w‖ ^ 2 - ‖z n - zStar‖ ^ 2) atTop
        (𝓝 (l₁ ^ 2 - l₂ ^ 2)) := (hl₁.pow 2).sub (hl₂.pow 2)
    have hid : ∀ u : H, ‖u - w‖ ^ 2 - ‖u - zStar‖ ^ 2 =
        ‖w‖ ^ 2 - ‖zStar‖ ^ 2 - 2 * ⟪w - zStar, u⟫_ℝ := fun u ↦ by
      rw [norm_sub_sq_real u w, norm_sub_sq_real u zStar]
      have hi : ⟪u, w⟫_ℝ - ⟪u, zStar⟫_ℝ = ⟪w - zStar, u⟫_ℝ := by
        rw [← inner_sub_right, real_inner_comm]
      linarith
    have hφ_in := tendsto_inner_of_tendsto_toWeakSpace hlim_w (w - zStar)
    have hφ₀_in := tendsto_inner_of_tendsto_toWeakSpace hlim₀ (w - zStar)
    have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖w‖ ^ 2 - ‖zStar‖ ^ 2 - 2 * ⟪w - zStar, w⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop)
        ((tendsto_const_nhds.sub (hφ_in.const_mul 2)).congr fun k ↦ (hid (z (φ k))).symm)
    have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖w‖ ^ 2 - ‖zStar‖ ^ 2 - 2 * ⟪w - zStar, zStar⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hφ₀.tendsto_atTop)
        ((tendsto_const_nhds.sub (hφ₀_in.const_mul 2)).congr fun k ↦ (hid (z (φ₀ k))).symm)
    have hzero : ⟪w - zStar, w - zStar⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  have hz_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H zStar)) :=
    tendsto_toWeakSpace_of_isBounded_of_subseq_eq hbdd_z fun φ hφ w hw ↦ huniq hφ hw
  have hx_weak := tendsto_shadow_toWeakSpace hA hB hγMin hγ_Icc hγ_lim hγLim hstep hbdd_z
    hstep0 hz_weak
  refine ⟨γLim, hγLim, zStar, resolvent B γLim zStar, hγ_lim, hzStar_mem, rfl,
    hA.resolvent_mem_zeroSet_of_mem_fixedPoints_drsOp hB hγLim_pos hzStar_mem,
    hz_weak, hx_weak⟩

/-- Unique-limit form for `nonstatDrsSeq A B γ z₀` on a real Hilbert space. -/
theorem nonstationary_drs_existsUnique_tendsto_toWeakSpace {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hzer : (zeroSet (opAdd A B)).Nonempty) {γ : ℕ → ℝ} {γMin γMax : ℝ} (hγMin : 0 < γMin)
    (hγ_Icc : ∀ k, γ k ∈ Set.Icc γMin γMax)
    (hγ_var : Summable (fun k ↦ |γ (k + 1) - γ k|)) (z₀ : H) :
    ∃ γLim ∈ Set.Icc γMin γMax, Tendsto γ atTop (𝓝 γLim) ∧
      ∃! zStar : H, zStar ∈ Function.fixedPoints (drsOp A B γLim) ∧
        resolvent B γLim zStar ∈ zeroSet (opAdd A B) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (nonstatDrsSeq A B γ z₀ k)) atTop
          (𝓝 (toWeakSpace ℝ H zStar)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (resolvent B (γ k) (nonstatDrsSeq A B γ z₀ k)))
          atTop (𝓝 (toWeakSpace ℝ H (resolvent B γLim zStar))) := by
  obtain ⟨γLim, hγLim, zStar, xStar, hγ_lim, hzStar, rfl, hxStar, hz_weak, hx_weak⟩ :=
    nonstationary_drs_tendsto_toWeakSpace hA hB hzer hγMin hγ_Icc hγ_var
      (z := nonstatDrsSeq A B γ z₀) (fun _ ↦ rfl)
  refine ⟨γLim, hγLim, hγ_lim, zStar, ⟨hzStar, hxStar, hz_weak, hx_weak⟩, ?_⟩
  rintro w ⟨-, -, hw_weak, -⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hw_weak hz_weak)

omit [CompleteSpace H] in
private lemma tendsto_strong_of_weak_finDim [FiniteDimensional ℝ H] {s : ℕ → H} {sLim : H}
    (hs : Tendsto (fun k ↦ toWeakSpace ℝ H (s k)) atTop (𝓝 (toWeakSpace ℝ H sLim))) :
    Tendsto s atTop (𝓝 sLim) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hs.isBounded_range_of_toWeakSpace
  exact TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (isCompact_closedBall (0 : H) C)
    (Eventually.of_forall fun k ↦ mem_closedBall_zero_iff.mpr (hC (s k) (mem_range_self k))) hs

/-- Finite-dimensional strong convergence of non-stationary Douglas–Rachford splitting. -/
theorem nonstationary_drs_tendsto_of_finiteDimensional [FiniteDimensional ℝ H]
    {A B : H → Set H} (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hzer : (zeroSet (opAdd A B)).Nonempty) {γ : ℕ → ℝ} {γMin γMax : ℝ} (hγMin : 0 < γMin)
    (hγ_Icc : ∀ k, γ k ∈ Set.Icc γMin γMax)
    (hγ_var : Summable (fun k ↦ |γ (k + 1) - γ k|))
    {z : ℕ → H} (hstep : ∀ k, z (k + 1) = nonstatDrsStep A B (γ k) (γ (k + 1)) (z k)) :
    ∃ γLim ∈ Set.Icc γMin γMax, ∃ zStar xStar : H,
      Tendsto γ atTop (𝓝 γLim) ∧
      zStar ∈ Function.fixedPoints (drsOp A B γLim) ∧
      xStar = resolvent B γLim zStar ∧
      xStar ∈ zeroSet (opAdd A B) ∧
      Tendsto z atTop (𝓝 zStar) ∧
      Tendsto (fun k ↦ resolvent B (γ k) (z k)) atTop (𝓝 xStar) := by
  obtain ⟨γLim, hγLim, zStar, xStar, hγ_lim, hzStar, hx_eq, hxStar, hz_weak, hx_weak⟩ :=
    nonstationary_drs_tendsto_toWeakSpace hA hB hzer hγMin hγ_Icc hγ_var hstep
  exact ⟨γLim, hγLim, zStar, xStar, hγ_lim, hzStar, hx_eq, hxStar,
    tendsto_strong_of_weak_finDim hz_weak, tendsto_strong_of_weak_finDim hx_weak⟩

/-- Finite-dimensional strong convergence of `nonstatDrsSeq A B γ z₀`. -/
theorem nonstationary_drs_seq_tendsto_of_finiteDimensional [FiniteDimensional ℝ H]
    {A B : H → Set H} (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hzer : (zeroSet (opAdd A B)).Nonempty) {γ : ℕ → ℝ} {γMin γMax : ℝ} (hγMin : 0 < γMin)
    (hγ_Icc : ∀ k, γ k ∈ Set.Icc γMin γMax)
    (hγ_var : Summable (fun k ↦ |γ (k + 1) - γ k|)) (z₀ : H) :
    ∃ γLim ∈ Set.Icc γMin γMax, ∃ zStar xStar : H,
      Tendsto γ atTop (𝓝 γLim) ∧
      zStar ∈ Function.fixedPoints (drsOp A B γLim) ∧
      xStar = resolvent B γLim zStar ∧
      xStar ∈ zeroSet (opAdd A B) ∧
      Tendsto (nonstatDrsSeq A B γ z₀) atTop (𝓝 zStar) ∧
      Tendsto (fun k ↦ resolvent B (γ k) (nonstatDrsSeq A B γ z₀ k)) atTop (𝓝 xStar) :=
  nonstationary_drs_tendsto_of_finiteDimensional hA hB hzer hγMin hγ_Icc hγ_var (fun _ ↦ rfl)

/-- Stationary Douglas–Rachford splitting specialization ($\gamma_k = \gamma_0 > 0$): weak
convergence of iterates to a unique fixed point
`zStar ∈ Function.fixedPoints (drsOp A B γ₀)` and weak convergence of the shadow sequence
`J_{γ₀ B}(z k)` to `J_{γ₀ B}(zStar) ∈ zeroSet (opAdd A B)`. -/
theorem stationary_drs_tendsto_toWeakSpace {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hzer : (zeroSet (opAdd A B)).Nonempty) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (z₀ : H) :
    ∃! zStar : H, zStar ∈ Function.fixedPoints (drsOp A B γ₀) ∧
      resolvent B γ₀ zStar ∈ zeroSet (opAdd A B) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H ((drsOp A B γ₀)^[k] z₀)) atTop
        (𝓝 (toWeakSpace ℝ H zStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (resolvent B γ₀ ((drsOp A B γ₀)^[k] z₀))) atTop
        (𝓝 (toWeakSpace ℝ H (resolvent B γ₀ zStar))) := by
  have hseq_eq : ∀ k : ℕ, nonstatDrsSeq A B (fun _ ↦ γ₀) z₀ k = (drsOp A B γ₀)^[k] z₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [nonstatDrsSeq_succ, ih, Function.iterate_succ_apply', nonstatDrsStep_self A B hγ₀.ne']
  obtain ⟨γLim, hγLim, zStar, xStar, hγ_lim, hzStar, hx_eq, hxStar, hz_weak, hx_weak⟩ :=
    nonstationary_drs_tendsto_toWeakSpace hA hB hzer hγ₀ (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      (by simp [summable_zero]) (fun k ↦ rfl) (z := nonstatDrsSeq A B (fun _ ↦ γ₀) z₀)
  have hγ_eq : γLim = γ₀ := tendsto_nhds_unique hγ_lim tendsto_const_nhds
  subst hγ_eq
  subst hx_eq
  have hz_weak' : Tendsto (fun k ↦ toWeakSpace ℝ H ((drsOp A B γLim)^[k] z₀)) atTop
      (𝓝 (toWeakSpace ℝ H zStar)) := hz_weak.congr fun k ↦ by rw [hseq_eq k]
  have hx_weak' : Tendsto (fun k ↦ toWeakSpace ℝ H (resolvent B γLim ((drsOp A B γLim)^[k] z₀)))
      atTop (𝓝 (toWeakSpace ℝ H (resolvent B γLim zStar))) :=
    hx_weak.congr fun k ↦ by rw [hseq_eq k]
  refine ⟨zStar, ⟨hzStar, hxStar, hz_weak', hx_weak'⟩, ?_⟩
  rintro w ⟨-, -, hw, -⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hw hz_weak')

end NonstationaryDRSConvergence

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Nontrivial non-stationary DRS execution on any nontrivial real Hilbert space: taking
$A = \mathrm{ofFun}(x \mapsto x - v)$, $B = \mathrm{ofFun}\ \mathrm{id}$ ($v \ne 0$), and
$\gamma_k = 1 + 2^{-(k+1)} \in [1, 2]$, the zero of $A + B$ is $\frac{1}{2} v \ne 0$, while the
non-stationary DRS sequence converges weakly to $z^* = v \ne 0$ and the shadow sequence converges
weakly to $x^* = \frac{1}{2} v$. -/
theorem exists_nontrivial_nonstationary_drs_witness (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (A B : H → Set H) (γ : ℕ → ℝ) (z₀ zStar xStar : H),
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
      (zeroSet (opAdd A B)).Nonempty ∧
      (∀ k, γ k ∈ Set.Icc (1 : ℝ) 2) ∧
      Summable (fun k ↦ |γ (k + 1) - γ k|) ∧
      zStar ≠ 0 ∧ xStar ≠ 0 ∧
      xStar ∈ zeroSet (opAdd A B) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (nonstatDrsSeq A B γ z₀ k)) atTop
        (𝓝 (toWeakSpace ℝ H zStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (resolvent B (γ k) (nonstatDrsSeq A B γ z₀ k))) atTop
        (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let A : H → Set H := ofFun (fun x ↦ x - v)
  let B : H → Set H := ofFun id
  let γ : ℕ → ℝ := fun k ↦ 1 + (1 / 2 : ℝ) ^ (k + 1)
  have hA : IsMaximalMonotone A := isMaximalMonotone_ofFun_of_continuous
    (fun x y ↦ by rw [show (x - v) - (y - v) = x - y by abel]; simp)
    (continuous_id.sub continuous_const)
  have hB : IsMaximalMonotone B := isMaximalMonotone_ofFun_id
  have hzer : (zeroSet (opAdd A B)).Nonempty := by
    refine ⟨(1 / 2 : ℝ) • v, (1 / 2 : ℝ) • v - v, rfl, (1 / 2 : ℝ) • v, rfl, ?_⟩
    rw [show ((1 / 2 : ℝ) • v - v) + (1 / 2 : ℝ) • v = ((1 / 2 + 1 / 2 : ℝ) - 1) • v by
      rw [sub_smul, add_smul, one_smul]; abel]
    norm_num
  have hγ_Icc : ∀ k, γ k ∈ Set.Icc (1 : ℝ) 2 := fun k ↦ by
    have hp0 : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := pow_nonneg (by norm_num) _
    have hp1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩
  have hγ_var : Summable (fun k ↦ |γ (k + 1) - γ k|) := by
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (fun a b h ↦ Nat.succ.inj h)
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hgeom
    have heq : γ (k + 1) - γ k = -((1 / 2 : ℝ) ^ (k + 2)) := by
      dsimp [γ]
      ring
    rw [heq, abs_neg, abs_of_nonneg (pow_nonneg (by norm_num) _), pow_succ]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
  obtain ⟨γLim, hγLim, zStar, xStar, hγ_lim, -, hx_eq, hxStar, hz_weak, hx_weak⟩ :=
    nonstationary_drs_tendsto_toWeakSpace hA hB hzer zero_lt_one hγ_Icc hγ_var
      (z := nonstatDrsSeq A B γ 0) (fun _ ↦ rfl)
  have hγ_pow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hγ_one : γLim = 1 :=
    tendsto_nhds_unique hγ_lim (by simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add hγ_pow)
  subst hγ_one
  have hx_val : xStar = (1 / 2 : ℝ) • v := by
    obtain ⟨u, huA, w, hwB, huw⟩ := hxStar
    rw [mem_ofFun_iff] at huA
    rw [mem_ofFun_iff, id_eq] at hwB
    rw [huA, hwB] at huw
    have h2 : (2 : ℝ) • xStar = v := by
      rw [two_smul]
      exact eq_of_sub_eq_zero (by rw [← huw]; abel)
    calc xStar = (1 / 2 : ℝ) • ((2 : ℝ) • xStar) := by rw [smul_smul]; norm_num
      _ = (1 / 2 : ℝ) • v := by rw [h2]
  have hz_val : zStar = v := by
    have hresB := hB.sub_resolvent_mem zero_lt_one zStar
    rw [← hx_eq, inv_one, one_smul, mem_ofFun_iff, id_eq] at hresB
    have h2 : zStar = (2 : ℝ) • xStar := by
      rw [two_smul]
      exact eq_of_sub_eq_zero (by
        have hsub : zStar - (xStar + xStar) = (zStar - xStar) - xStar := by abel
        rw [hsub, hresB, sub_self])
    rw [h2, hx_val, smul_smul]
    norm_num
  have hx_ne : xStar ≠ 0 := by rw [hx_val]; exact smul_ne_zero (by norm_num) hv
  have hz_ne : zStar ≠ 0 := by rw [hz_val]; exact hv
  exact ⟨A, B, γ, 0, zStar, xStar, hA, hB, hzer, hγ_Icc, hγ_var, hz_ne, hx_ne, hxStar,
    hz_weak, hx_weak⟩

/-- Sharpness of `(zeroSet (opAdd A B)).Nonempty`: on any nontrivial real Hilbert space, taking
constant operators $A = \mathrm{ofFun}(\cdot \mapsto v)$ ($v \ne 0$) and $B = \mathrm{ofFun}\ 0$
with $\gamma_k = 1$ yields `zeroSet (opAdd A B) = ∅` and an unbounded DRS sequence `k ↦ -(k • v)`
that fails to converge weakly. -/
theorem not_nonstationary_drs_tendsto_of_empty_zeroSet (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (A B : H → Set H) (z₀ : H),
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
      zeroSet (opAdd A B) = ∅ ∧
      ∀ zLim : H, ¬ Tendsto (fun k ↦ toWeakSpace ℝ H (nonstatDrsSeq A B (fun _ ↦ 1) z₀ k))
        atTop (𝓝 (toWeakSpace ℝ H zLim)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let A : H → Set H := ofFun (fun _ ↦ v)
  let B : H → Set H := ofFun (0 : H → H)
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by simp) continuous_const
  have hB : IsMaximalMonotone B := isMaximalMonotone_zero
  have hzer : zeroSet (opAdd A B) = ∅ := by
    ext x
    simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_empty_iff_false, iff_false]
    rintro ⟨u, hu, w, hw, h⟩
    rw [mem_ofFun_iff] at hu hw
    rw [hu, hw] at h
    exact hv (by simpa using h)
  have hresB : ∀ z : H, resolvent B 1 z = z := fun z ↦
    ((hB.eq_resolvent_iff zero_lt_one).mpr ⟨0, rfl, by simp⟩).symm
  have hresA : ∀ w : H, resolvent A 1 w = w - v := fun w ↦
    ((hA.eq_resolvent_iff zero_lt_one).mpr ⟨v, rfl, by simp⟩).symm
  have hseq : ∀ k : ℕ, nonstatDrsSeq A B (fun _ ↦ 1) 0 k = -((k : ℝ) • v) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [nonstatDrsSeq_succ, nonstatDrsStep_self A B one_ne_zero, ih, drsOp_apply,
        hresB, hresA, Nat.cast_succ, add_smul, one_smul]
      rw [two_smul]
      abel
  refine ⟨A, B, 0, hA, hB, hzer, fun zLim hlim ↦ ?_⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hlim.isBounded_range_of_toWeakSpace
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ‖v‖)
  have hle : ‖nonstatDrsSeq A B (fun _ ↦ 1) 0 N‖ ≤ C := hC _ (mem_range_self N)
  rw [hseq N, norm_neg, norm_smul, Real.norm_natCast] at hle
  have hlt : C < (N : ℝ) * ‖v‖ := (div_lt_iff₀ hv_pos).mp hN
  linarith

/-- Sharpness of weak limit placement: on $\mathbb{R}$, taking $A = N_{\{1\}}$ and
$B = \mathrm{ofFun}\ \mathrm{id}$ with $\gamma_k = 1$ and $z_0 = 0$, the DRS iterates satisfy
$z_k = 2 - 2^{1 - k} \to 2 \notin \mathrm{zer}(A + B)$, whereas the shadow sequence
$J_{\gamma_k B}(z_k) = z_k / 2$ converges to $1 \in \mathrm{zer}(A + B)$. -/
theorem exists_nonstationary_drs_limit_notMem_zeroSet :
    let A : ℝ → Set ℝ := VariationalAnalysis.convexNormalCone {1}
    let B : ℝ → Set ℝ := ofFun id
    let z := nonstatDrsSeq A B (fun _ ↦ 1) 0
    IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
    Tendsto z atTop (𝓝 2) ∧ (2 : ℝ) ∉ zeroSet (opAdd A B) ∧
    Tendsto (fun k ↦ resolvent B 1 (z k)) atTop (𝓝 1) ∧ (1 : ℝ) ∈ zeroSet (opAdd A B) := by
  intro A B z
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone (Set.singleton_nonempty (1 : ℝ)) isClosed_singleton
      (convex_singleton (1 : ℝ))
  have hB : IsMaximalMonotone B := isMaximalMonotone_ofFun_id
  have hresB : ∀ w : ℝ, resolvent B 1 w = w / 2 := fun w ↦
    ((hB.eq_resolvent_iff zero_lt_one).mpr ⟨w / 2, rfl, by ring⟩).symm
  have hresA : ∀ w : ℝ, resolvent A 1 w = 1 := fun w ↦ by
    rw [resolvent_convexNormalCone_eq_nearestPointProj (Set.singleton_nonempty (1 : ℝ))
      isClosed_singleton (convex_singleton (1 : ℝ)) zero_lt_one w]
    exact Set.mem_singleton_iff.mp <| Metric.nearestPointProj_mem_of_mem_unpSet (by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex (Set.singleton_nonempty (1 : ℝ))
        isClosed_singleton (convex_singleton (1 : ℝ))]
      trivial)
  have hz_formula : ∀ k : ℕ, z k = 2 - 2 * (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      dsimp only [z]
      rw [nonstatDrsSeq_succ, nonstatDrsStep_self A B one_ne_zero, drsOp_apply, hresA, hresB]
      dsimp only [z] at ih
      rw [ih, pow_succ]
      ring
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hz_lim : Tendsto z atTop (𝓝 2) := by
    have h1 : Tendsto (fun k : ℕ ↦ 2 - 2 * (1 / 2 : ℝ) ^ k) atTop (𝓝 (2 - 2 * 0)) :=
      tendsto_const_nhds.sub (hpow.const_mul 2)
    rw [mul_zero, sub_zero] at h1
    exact h1.congr fun k ↦ (hz_formula k).symm
  have hx_lim : Tendsto (fun k ↦ resolvent B 1 (z k)) atTop (𝓝 1) := by
    simp_rw [hresB]
    simpa using hz_lim.div_const 2
  have h2_not : (2 : ℝ) ∉ zeroSet (opAdd A B) := by
    rintro ⟨u, hu, -, -, -⟩
    have hmem : (2 : ℝ) ∈ ({1} : Set ℝ) := hu.1
    norm_num at hmem
  have h1_mem : (1 : ℝ) ∈ zeroSet (opAdd A B) := by
    refine ⟨-1, ⟨rfl, fun y hy ↦ ?_⟩, 1, rfl, by norm_num⟩
    rw [Set.mem_singleton_iff.mp hy, sub_self, inner_zero_right]
  exact ⟨hA, hB, hz_lim, h2_not, hx_lim, h1_mem⟩

end Witnesses

end MonotoneOperator
