module

public import PaperLib.Combinatorics.Discrepancy.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Self-Balancing Walk for Online Vector Balancing

This module formalizes the self-balancing walk algorithm for online Komlós vector balancing
and its potential-based martingale analysis (`[ALS21]` / `[LSS22]`):

1. **Clipping & step law (`Discrepancy.clipReal`, `Discrepancy.selfBalancingStepPMF`)**:
   symmetric clipping $z \mapsto \max(-c, \min(c, z))$ and the two-point sign law on `Bool`.
2. **Walk distribution (`Discrepancy.selfBalancingWalkPrefixPMF`,
   `Discrepancy.selfBalancingWalkBoolPMF`, `Discrepancy.selfBalancingWalkPMF`)**: inductive prefix
   `PMF` construction and hypercube support (`Discrepancy.selfBalancingWalk_ae_isSignVector`).
3. **Sparse real-RAM online algorithm & operation count (`Discrepancy.WalkState`,
   `Discrepancy.WalkInstr`, `Discrepancy.selfBalancingAlgoPrefixPMF`,
   `Discrepancy.selfBalancingWalkOps`)**: explicit sparse-RAM machine on nonzero coordinate lists,
   proved equivalent in distribution to `Discrepancy.selfBalancingWalkPrefixPMF` while maintaining
   $S_t$ in $6\,\mathrm{nnz}(w) + 4n$ instructions (`Discrepancy.selfBalancingAlgoPrefixPMF_eq`,
   `Discrepancy.selfBalancingWalkOps_le`).
4. **Two-point Hoeffding inequality (`Discrepancy.two_point_hoeffding_le`)**: sharp quadratic
   exponential moment bound $((1 - \delta)/2) e^u + ((1 + \delta)/2) e^{-u} \le
   \exp(-\delta u + u^2 / 2)$ for $|\delta| \le 1$.
5. **Stopped exponential supermartingale (`Discrepancy.stoppedExp`,
   `Discrepancy.sum_selfBalancingWalk_stoppedExp_le`)**: backward-updated test vector potential
   giving $\mathbb{E}[\exp(\lambda \langle S_n, \theta \rangle)\,\mathbf{1}_{G_n}] \le
   \exp(\lambda^2 c \|\theta\|_2^2 / 2)$ for $c \ge 1$, $\|w_t\|_2 \le 1$.
6. **High-probability online Komlós balancing (`Discrepancy.selfBalancingWalk_discrepancy_prob_ge`,
   `Discrepancy.selfBalancingWalk_matrix_prob_ge`,
   `Discrepancy.selfBalancingAlgo_discrepancy_ops_prob_ge`)**: with $c = 4\log(400n + 4)$, the
   walk achieves $\|\sum_t \varepsilon_t w_t\|_\infty \le 4\sqrt{\log(400m + 4)\log(400n + 4)}$
   with probability $\ge 99/100$ in $\le 6\,\mathrm{nnz}(w) + 4n$ ops, plus matrix
   specializations and a $\mathrm{Fin}\,2 \times \mathrm{Fin}\,4$ witness
   (`Discrepancy.selfBalancingWalkWitnessMatrix`).
-/

@[expose] public section

open scoped ENNReal NNReal Matrix

namespace Discrepancy

private lemma ite_eq_left' {α : Sort*} {P : Prop} {d : Decidable P} {a b : α} (h : P) :
    @ite α P d a b = a := by cases d with | isTrue _ => rfl | isFalse hn => exact absurd h hn

private lemma ite_eq_right' {α : Sort*} {P : Prop} {d : Decidable P} {a b : α} (h : ¬ P) :
    @ite α P d a b = b := by cases d with | isTrue hp => exact absurd hp h | isFalse _ => rfl

private lemma ite_zero_nonneg' {P : Prop} {d : Decidable P} {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ @ite ℝ P d x 0 := by cases d with | isTrue _ => exact hx | isFalse _ => exact le_rfl

/-! ### Section 1: Real Scalar Clipping -/

section ClipReal

/-- Clip a real number $z$ to the symmetric interval $[-c, c]$ via $\max(-c, \min(c, z))$. -/
def clipReal (z c : ℝ) : ℝ := max (-c) (min c z)

/-- Explicit definitional formula for `Discrepancy.clipReal`. -/
lemma clipReal_def (z c : ℝ) : clipReal z c = max (-c) (min c z) := rfl

/-- Pointwise evaluation formula for `Discrepancy.clipReal`. -/
@[simp, grind =] lemma clipReal_apply (z c : ℝ) : clipReal z c = max (-c) (min c z) := rfl

/-- When $0 \le c$, clipping $z$ to $[-c, c]$ produces a number of absolute value at most $c$. -/
lemma abs_clipReal_le {z c : ℝ} (hc : 0 ≤ c) : |clipReal z c| ≤ c :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hc) (min_le_left c z)⟩

/-- When $|z| \le c$, clipping $z$ to $[-c, c]$ returns $z$ unchanged. -/
lemma clipReal_eq_self {z c : ℝ} (hz : |z| ≤ c) : clipReal z c = z := by
  obtain ⟨hcz, hzc⟩ := abs_le.mp hz; rw [clipReal_apply, min_eq_right hzc, max_eq_right hcz]

/-- Clipping any real number $z$ to $[-1, 1]$ yields absolute value at most $1$. -/
lemma abs_clipReal_one_le (z : ℝ) : |clipReal z 1| ≤ 1 := abs_clipReal_le zero_le_one

lemma one_sub_clipReal_div_two_nonneg (z : ℝ) : 0 ≤ (1 - clipReal z 1) / 2 := by
  linarith [(abs_le.mp (abs_clipReal_one_le z)).2]

lemma one_sub_clipReal_div_two_le_one (z : ℝ) : (1 - clipReal z 1) / 2 ≤ 1 := by
  linarith [(abs_le.mp (abs_clipReal_one_le z)).1]

end ClipReal

/-! ### Section 2: Self-Balancing Walk Distribution and Operation Count -/

section WalkDistribution

/-- Nonnegative step probability $(1 - \mathrm{clipReal}(\delta, 1)) / 2 \in \mathbb{R}_{\ge 0}$. -/
noncomputable def stepProbNNReal (δ : ℝ) : ℝ≥0 :=
  ⟨(1 - clipReal δ 1) / 2, one_sub_clipReal_div_two_nonneg δ⟩

/-- Definitional formula for `Discrepancy.stepProbNNReal`. -/
lemma stepProbNNReal_def (δ : ℝ) :
    stepProbNNReal δ = ⟨(1 - clipReal δ 1) / 2, one_sub_clipReal_div_two_nonneg δ⟩ := rfl

/-- Real coercion of `Discrepancy.stepProbNNReal`. -/
@[simp, grind =] lemma coe_stepProbNNReal (δ : ℝ) :
    (stepProbNNReal δ : ℝ) = (1 - clipReal δ 1) / 2 := rfl

lemma stepProbNNReal_le_one (δ : ℝ) : stepProbNNReal δ ≤ 1 := one_sub_clipReal_div_two_le_one δ

lemma stepProbNNReal_sum (δ : ℝ) :
    ∑ b : Bool, cond b (stepProbNNReal δ : ℝ≥0∞) ((1 - stepProbNNReal δ : ℝ≥0) : ℝ≥0∞) = 1 := by
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
  rw [← ENNReal.coe_add, add_tsub_cancel_of_le (stepProbNNReal_le_one δ), ENNReal.coe_one]

/-- Two-point step distribution on `Bool` for bias parameter $\delta \in \mathbb{R}$, assigning
probability $(1 - \mathrm{clipReal}(\delta, 1)) / 2$ to `true` and
$(1 + \mathrm{clipReal}(\delta, 1)) / 2$ to `false`. -/
noncomputable def selfBalancingStepPMF (δ : ℝ) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ cond b (stepProbNNReal δ : ℝ≥0∞) ((1 - stepProbNNReal δ : ℝ≥0) : ℝ≥0∞))
    (stepProbNNReal_sum δ)

/-- Explicit definitional formula for `Discrepancy.selfBalancingStepPMF`. -/
lemma selfBalancingStepPMF_def (δ : ℝ) :
    selfBalancingStepPMF δ =
      PMF.ofFintype (fun b : Bool ↦
        cond b (stepProbNNReal δ : ℝ≥0∞) ((1 - stepProbNNReal δ : ℝ≥0) : ℝ≥0∞))
        (stepProbNNReal_sum δ) := rfl

/-- Pointwise evaluation formula for `Discrepancy.selfBalancingStepPMF`. -/
@[simp, grind =] lemma selfBalancingStepPMF_apply (δ : ℝ) (b : Bool) :
    selfBalancingStepPMF δ b =
      cond b (stepProbNNReal δ : ℝ≥0∞) ((1 - stepProbNNReal δ : ℝ≥0) : ℝ≥0∞) :=
  PMF.ofFintype_apply _ _

/-- Probability of sampling `true` under `Discrepancy.selfBalancingStepPMF`. -/
@[grind =] lemma toReal_selfBalancingStepPMF_true (δ : ℝ) :
    (selfBalancingStepPMF δ true).toReal = (1 - clipReal δ 1) / 2 := by simp

/-- Probability of sampling `false` under `Discrepancy.selfBalancingStepPMF`. -/
@[grind =] lemma toReal_selfBalancingStepPMF_false (δ : ℝ) :
    (selfBalancingStepPMF δ false).toReal = (1 + clipReal δ 1) / 2 := by
  simp only [selfBalancingStepPMF_apply, Bool.cond_false, ENNReal.coe_toReal,
    NNReal.coe_sub (stepProbNNReal_le_one δ), NNReal.coe_one, coe_stepProbNNReal]; ring

/-- Prefix Boolean distribution of the self-balancing walk after $t$ steps on
$w : \mathbb{N} \to \mathrm{Fin}\,m \to \mathbb{R}$ with threshold $c$. -/
noncomputable def selfBalancingWalkPrefixPMF (m : ℕ) (c : ℝ) (w : ℕ → Fin m → ℝ) :
    (t : ℕ) → PMF (Fin t → Bool)
  | 0 => PMF.pure Fin.elim0
  | t + 1 =>
    (selfBalancingWalkPrefixPMF m c w t).bind fun b ↦
      let S : Fin m → ℝ := fun i ↦ ∑ r : Fin t, signVecOfBool b r * w r.1 i
      let δ : ℝ := (∑ i : Fin m, S i * w t i) / c
      (selfBalancingStepPMF δ).map fun σ ↦ Fin.snoc b σ

/-- Base case $t = 0$ of `Discrepancy.selfBalancingWalkPrefixPMF`. -/
@[simp, grind =] lemma selfBalancingWalkPrefixPMF_zero (m : ℕ) (c : ℝ) (w : ℕ → Fin m → ℝ) :
    selfBalancingWalkPrefixPMF m c w 0 = PMF.pure Fin.elim0 := rfl

/-- Recursive step $t + 1$ of `Discrepancy.selfBalancingWalkPrefixPMF`. -/
lemma selfBalancingWalkPrefixPMF_succ (m : ℕ) (c : ℝ) (w : ℕ → Fin m → ℝ) (t : ℕ) :
    selfBalancingWalkPrefixPMF m c w (t + 1) =
      (selfBalancingWalkPrefixPMF m c w t).bind fun b ↦
        let S : Fin m → ℝ := fun i ↦ ∑ r : Fin t, signVecOfBool b r * w r.1 i
        let δ : ℝ := (∑ i : Fin m, S i * w t i) / c
        (selfBalancingStepPMF δ).map fun σ ↦ Fin.snoc b σ := rfl

private lemma fin_snoc_bool_eq_iff {t : ℕ} {b b₀ : Fin t → Bool} {σ σ₀ : Bool} :
    (Fin.snoc (α := fun _ ↦ Bool) b σ = Fin.snoc (α := fun _ ↦ Bool) b₀ σ₀) ↔
      (b = b₀ ∧ σ = σ₀) := by
  refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, ?_⟩, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩
  · simpa only [Fin.snoc_castSucc] using congr_fun h (Fin.castSucc i)
  · simpa only [Fin.snoc_last] using congr_fun h (Fin.last t)

/-- Pointwise mass formula for `Discrepancy.selfBalancingWalkPrefixPMF` at `Fin.snoc b σ`. -/
@[simp, grind =] lemma selfBalancingWalkPrefixPMF_snoc (m : ℕ) (c : ℝ) (w : ℕ → Fin m → ℝ)
    (t : ℕ) (b : Fin t → Bool) (σ : Bool) :
    selfBalancingWalkPrefixPMF m c w (t + 1) (Fin.snoc b σ) =
      selfBalancingWalkPrefixPMF m c w t b *
        selfBalancingStepPMF
          ((∑ i : Fin m, (∑ r : Fin t, signVecOfBool b r * w r.1 i) * w t i) / c) σ := by
  classical
  rw [selfBalancingWalkPrefixPMF_succ, PMF.bind_apply,
    tsum_eq_sum fun x h ↦ absurd (Finset.mem_univ x) h]
  refine (Finset.sum_eq_single b (fun b₀ _ hb₀ ↦ ?_)
    (fun hb ↦ absurd (Finset.mem_univ b) hb)).trans ?_
  · rw [PMF.map_apply, tsum_eq_sum fun x h ↦ absurd (Finset.mem_univ x) h]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ₀ _ ↦
      ite_eq_right' fun h ↦ hb₀ (fin_snoc_bool_eq_iff.mp h).1.symm)
  · dsimp only; congr 1
    rw [PMF.map_apply, tsum_eq_sum fun x h ↦ absurd (Finset.mem_univ x) h]
    exact (Finset.sum_eq_single σ (fun σ₀ _ hσ₀ ↦
      ite_eq_right' fun h ↦ hσ₀ (fin_snoc_bool_eq_iff.mp h).2.symm)
      (fun hσ ↦ absurd (Finset.mem_univ σ) hσ)).trans (by simp)

/-- Real-valued mass formula for `Discrepancy.selfBalancingWalkPrefixPMF` at `Fin.snoc b σ`. -/
lemma toReal_selfBalancingWalkPrefixPMF_snoc (m : ℕ) (c : ℝ) (w : ℕ → Fin m → ℝ)
    (t : ℕ) (b : Fin t → Bool) (σ : Bool) :
    (selfBalancingWalkPrefixPMF m c w (t + 1) (Fin.snoc b σ)).toReal =
      (selfBalancingWalkPrefixPMF m c w t b).toReal *
        (selfBalancingStepPMF
          ((∑ i : Fin m, (∑ r : Fin t, signVecOfBool b r * w r.1 i) * w t i) / c) σ).toReal := by
  rw [selfBalancingWalkPrefixPMF_snoc, ENNReal.toReal_mul]

/-- Zero-extension of a finite sequence $w : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$
to $\mathbb{N} \to \mathrm{Fin}\,m \to \mathbb{R}$. -/
def extendWalkSeq {m n : ℕ} (w : Fin n → Fin m → ℝ) (t : ℕ) : Fin m → ℝ :=
  if ht : t < n then w ⟨t, ht⟩ else 0

/-- Definitional formula for `Discrepancy.extendWalkSeq`. -/
lemma extendWalkSeq_def {m n : ℕ} (w : Fin n → Fin m → ℝ) (t : ℕ) :
    extendWalkSeq w t = if ht : t < n then w ⟨t, ht⟩ else 0 := rfl

@[simp, grind =] lemma extendWalkSeq_lt {m n : ℕ} (w : Fin n → Fin m → ℝ) {t : ℕ} (ht : t < n) :
    extendWalkSeq w t = w ⟨t, ht⟩ := dite_eq_left ht

@[simp, grind =] lemma extendWalkSeq_ge {m n : ℕ} (w : Fin n → Fin m → ℝ) {t : ℕ} (ht : n ≤ t) :
    extendWalkSeq w t = 0 := dite_eq_right (not_lt.mpr ht)

/-- Boolean sign-choice distribution of the self-balancing walk of horizon $n$ and dimension $m$
with threshold $c$ on $w : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$. -/
noncomputable def selfBalancingWalkBoolPMF (m n : ℕ) (c : ℝ)
    (w : Fin n → Fin m → ℝ) : PMF (Fin n → Bool) :=
  selfBalancingWalkPrefixPMF m c (extendWalkSeq w) n

/-- Definitional formula for `Discrepancy.selfBalancingWalkBoolPMF`. -/
lemma selfBalancingWalkBoolPMF_def (m n : ℕ) (c : ℝ) (w : Fin n → Fin m → ℝ) :
    selfBalancingWalkBoolPMF m n c w = selfBalancingWalkPrefixPMF m c (extendWalkSeq w) n := rfl

/-- Pointwise evaluation formula for `Discrepancy.selfBalancingWalkBoolPMF`. -/
@[simp, grind =] lemma selfBalancingWalkBoolPMF_apply (m n : ℕ) (c : ℝ)
    (w : Fin n → Fin m → ℝ) (b : Fin n → Bool) :
    selfBalancingWalkBoolPMF m n c w b = selfBalancingWalkPrefixPMF m c (extendWalkSeq w) n b := rfl

/-- Sign-vector distribution of the self-balancing walk of horizon $n$ and dimension $m$ with
threshold $c$ on $w : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$. -/
noncomputable def selfBalancingWalkPMF (m n : ℕ) (c : ℝ)
    (w : Fin n → Fin m → ℝ) : PMF (Fin n → ℝ) :=
  (selfBalancingWalkBoolPMF m n c w).map signVecOfBool

/-- Definitional formula for `Discrepancy.selfBalancingWalkPMF`. -/
lemma selfBalancingWalkPMF_def (m n : ℕ) (c : ℝ) (w : Fin n → Fin m → ℝ) :
    selfBalancingWalkPMF m n c w = (selfBalancingWalkBoolPMF m n c w).map signVecOfBool := rfl

/-- Pointwise evaluation formula for `Discrepancy.selfBalancingWalkPMF`. -/
@[simp, grind =] lemma selfBalancingWalkPMF_apply (m n : ℕ) (c : ℝ)
    (w : Fin n → Fin m → ℝ) (v : Fin n → ℝ) :
    selfBalancingWalkPMF m n c w v =
      ((selfBalancingWalkBoolPMF m n c w).map signVecOfBool) v := rfl

/-- Support characterization of `Discrepancy.selfBalancingWalkPMF`. -/
@[simp, grind =] lemma support_selfBalancingWalkPMF (m n : ℕ) (c : ℝ) (w : Fin n → Fin m → ℝ) :
    (selfBalancingWalkPMF m n c w).support =
      signVecOfBool '' (selfBalancingWalkBoolPMF m n c w).support := PMF.support_map _ _

/-- Every vector in the support of `Discrepancy.selfBalancingWalkPMF` is a hypercube sign vector
in $\{-1, 1\}^n$. -/
theorem selfBalancingWalk_ae_isSignVector (m n : ℕ) (c : ℝ) (w : Fin n → Fin m → ℝ) :
    ∀ v ∈ (selfBalancingWalkPMF m n c w).support, IsSignVector v := by
  intro v hv; rw [support_selfBalancingWalkPMF, Set.mem_image] at hv
  obtain ⟨b, _, rfl⟩ := hv; exact isSignVector_signVecOfBool b

/-- Machine state for the sparse online self-balancing walk: running signed sum `vec`,
scalar accumulator `acc`, and scalar scratch register `tmp`. -/
structure WalkState (m : ℕ) where
  /-- Current running signed sum vector $S_t \in \mathbb{R}^m$. -/
  vec : Fin m → ℝ
  /-- Scalar accumulator used for $\langle S_t, w_t \rangle$, $\delta_t$, and step probability. -/
  acc : ℝ
  /-- Scalar scratch register for coordinate reads and sparse updates. -/
  tmp : ℝ

/-- Elementary sparse real-RAM instructions for one step of the online self-balancing walk. -/
inductive WalkInstr (m : ℕ) where
  /-- Load `vec i` into `tmp`. -/
  | readVec (i : Fin m)
  /-- Store `tmp` into `vec i`. -/
  | writeVec (i : Fin m)
  /-- Multiply `tmp` by scalar `a`. -/
  | mulTmp (a : ℝ)
  /-- Add `tmp` into `acc`. -/
  | addAccTmp
  /-- Add scalar `a` to `tmp`. -/
  | addTmp (a : ℝ)
  /-- Subtract scalar `a` from `tmp`. -/
  | subTmp (a : ℝ)
  /-- Divide `acc` by scalar `a`. -/
  | divAcc (a : ℝ)
  /-- Clip `acc` symmetrically to `[-1, 1]` via `Discrepancy.clipReal`. -/
  | clipAccOne
  /-- Replace `acc` by `1 - acc`. -/
  | subFromOneAcc

/-- Execute a single primitive instruction `Discrepancy.WalkInstr` on `Discrepancy.WalkState`. -/
noncomputable def execWalkInstr {m : ℕ} (st : WalkState m) : WalkInstr m → WalkState m
  | .readVec i => { st with tmp := st.vec i }
  | .writeVec i => { st with vec := Function.update st.vec i st.tmp }
  | .mulTmp a => { st with tmp := st.tmp * a }
  | .addAccTmp => { st with acc := st.acc + st.tmp }
  | .addTmp a => { st with tmp := st.tmp + a }
  | .subTmp a => { st with tmp := st.tmp - a }
  | .divAcc a => { st with acc := st.acc / a }
  | .clipAccOne => { st with acc := clipReal st.acc 1 }
  | .subFromOneAcc => { st with acc := 1 - st.acc }

/-- Execute a finite sequence of instructions `prog` starting from machine state `st`. -/
noncomputable def execWalkProg {m : ℕ} (prog : List (WalkInstr m)) (st : WalkState m) :
    WalkState m :=
  prog.foldl execWalkInstr st

/-- Executing concatenated programs equals sequential execution. -/
lemma execWalkProg_append {m : ℕ} (p q : List (WalkInstr m)) (st : WalkState m) :
    execWalkProg (p ++ q) st = execWalkProg q (execWalkProg p st) :=
  List.foldl_append

/-- Canonical sparse list of nonzero coordinate-value pairs `(i, v i)` of `v : Fin m → ℝ`. -/
noncomputable def sparseEntries {m : ℕ} (v : Fin m → ℝ) : List (Fin m × ℝ) :=
  have := Classical.propDecidable
  ((List.finRange m).filter fun i ↦ decide (v i ≠ 0)).map fun i ↦ (i, v i)

private lemma list_sum_filter_map_eq {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ)
    (hf : ∀ a ∈ l, p a = false → f a = 0) : ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases hp : p a <;>
      simp [hp, ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx), hf a List.mem_cons_self]

/-- Length of `Discrepancy.sparseEntries v` equals the number of nonzero coordinates of `v`. -/
lemma sparseEntries_length {m : ℕ} (v : Fin m → ℝ) [DecidablePred fun i : Fin m ↦ v i ≠ 0] :
    (sparseEntries v).length = (Finset.univ.filter fun i : Fin m ↦ v i ≠ 0).card := by
  classical
  dsimp only [sparseEntries]
  rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  congr 1; ext i; simp [Finset.mem_filter]

private lemma sparseEntries_dot_sum {m : ℕ} (S v : Fin m → ℝ) :
    ((sparseEntries v).map fun p ↦ S p.1 * p.2).sum = ∑ i : Fin m, S i * v i := by
  classical
  dsimp only [sparseEntries]; rw [List.map_map]
  change (((List.finRange m).filter _).map fun i ↦ S i * v i).sum = _
  rw [list_sum_filter_map_eq _ _ (fun i ↦ S i * v i) (fun i _ hi ↦ by
    simp [show v i = 0 by simpa [decide_eq_false_iff_not] using hi]), ← Fin.sum_univ_def]

private lemma sparseEntries_update_sum {m : ℕ} (v : Fin m → ℝ) (σ : Bool) (i : Fin m) :
    ((sparseEntries v).map fun p ↦
      if p.1 = i then (if σ then (1 : ℝ) else -1) * p.2 else 0).sum =
      (if σ then (1 : ℝ) else -1) * v i := by
  classical
  dsimp only [sparseEntries]; rw [List.map_map]
  change (((List.finRange m).filter _).map fun j ↦
    if j = i then (if σ then (1 : ℝ) else -1) * v j else 0).sum = _
  rw [list_sum_filter_map_eq _ _ _ (fun j _ hj ↦ by
    simp [show v j = 0 by simpa [decide_eq_false_iff_not] using hj]), ← Fin.sum_univ_def]; simp

/-- Sparse inner-product program computing $\sum_{(i, a) \in \mathrm{entries}} S_i a$ in
$3\,|\mathrm{entries}|$ instructions. -/
def innerProdProg {m : ℕ} (entries : List (Fin m × ℝ)) : List (WalkInstr m) :=
  entries.flatMap fun p ↦ [.readVec p.1, .mulTmp p.2, .addAccTmp]

/-- Length of `Discrepancy.innerProdProg`. -/
lemma innerProdProg_length {m : ℕ} (entries : List (Fin m × ℝ)) :
    (innerProdProg entries).length = 3 * entries.length := by
  induction entries with
  | nil => rfl
  | cons p ps ih => simp only [innerProdProg, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢; omega

/-- Operational semantics of `Discrepancy.innerProdProg`: preserves `vec` and adds the sparse
inner product into `acc`. -/
lemma execWalkProg_innerProdProg {m : ℕ} (entries : List (Fin m × ℝ)) (st : WalkState m) :
    (execWalkProg (innerProdProg entries) st).vec = st.vec ∧
      (execWalkProg (innerProdProg entries) st).acc =
        st.acc + (entries.map fun p ↦ st.vec p.1 * p.2).sum := by
  induction entries generalizing st with
  | nil => simp [innerProdProg, execWalkProg]
  | cons p ps ih =>
    rw [innerProdProg, List.flatMap_cons, ← innerProdProg, execWalkProg_append]
    obtain ⟨hvec, hacc⟩ := ih ⟨st.vec, st.acc + st.vec p.1 * p.2, st.vec p.1 * p.2⟩
    exact ⟨hvec, by rw [show execWalkProg [.readVec p.1, .mulTmp p.2, .addAccTmp] st =
      ⟨st.vec, st.acc + st.vec p.1 * p.2, st.vec p.1 * p.2⟩ from rfl, hacc]; simp [add_assoc]⟩

/-- Scalar probability program transforming `acc` into
$(1 - \mathrm{clip}(\mathrm{acc} / c, 1)) / 2$ in $4$ instructions. -/
def stepProbProg (m : ℕ) (c : ℝ) : List (WalkInstr m) :=
  [.divAcc c, .clipAccOne, .subFromOneAcc, .divAcc 2]

/-- Length of `Discrepancy.stepProbProg`. -/
@[simp] lemma stepProbProg_length (m : ℕ) (c : ℝ) : (stepProbProg m c).length = 4 := rfl

/-- Operational semantics of `Discrepancy.stepProbProg`. -/
lemma execWalkProg_stepProbProg {m : ℕ} (c : ℝ) (st : WalkState m) :
    execWalkProg (stepProbProg m c) st =
      { st with acc := (1 - clipReal (st.acc / c) 1) / 2 } := rfl

/-- Sparse state-update program applying $S_i \leftarrow S_i \pm a$ along `entries` in
$3\,|\mathrm{entries}|$ instructions. -/
def updateVecProg {m : ℕ} (entries : List (Fin m × ℝ)) (σ : Bool) : List (WalkInstr m) :=
  entries.flatMap fun p ↦ [.readVec p.1, if σ then .addTmp p.2 else .subTmp p.2, .writeVec p.1]

/-- Length of `Discrepancy.updateVecProg`. -/
lemma updateVecProg_length {m : ℕ} (entries : List (Fin m × ℝ)) (σ : Bool) :
    (updateVecProg entries σ).length = 3 * entries.length := by
  induction entries with
  | nil => rfl
  | cons p ps ih => simp only [updateVecProg, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢; omega

/-- Operational semantics of `Discrepancy.updateVecProg` at every coordinate `i : Fin m`. -/
lemma execWalkProg_updateVecProg {m : ℕ} (entries : List (Fin m × ℝ)) (σ : Bool)
    (st : WalkState m) (i : Fin m) :
    (execWalkProg (updateVecProg entries σ) st).vec i =
      st.vec i + (entries.map fun p ↦
        if p.1 = i then (if σ then (1 : ℝ) else -1) * p.2 else 0).sum := by
  induction entries generalizing st with
  | nil => simp [updateVecProg, execWalkProg]
  | cons p ps ih =>
    rw [updateVecProg, List.flatMap_cons, ← updateVecProg, execWalkProg_append]
    let st₁ := execWalkProg [.readVec p.1, if σ then .addTmp p.2 else .subTmp p.2, .writeVec p.1] st
    have hvec : st₁.vec i =
        st.vec i + if p.1 = i then (if σ then (1 : ℝ) else -1) * p.2 else 0 := by
      cases σ <;> dsimp only [st₁, execWalkProg, execWalkInstr, List.foldl] <;>
        by_cases hi : i = p.1
      · subst hi; simp [sub_eq_add_neg]
      · simp [Function.update_of_ne hi, Ne.symm hi]
      · subst hi; simp
      · simp [Function.update_of_ne hi, Ne.symm hi]
    rw [ih st₁, hvec]; simp [add_assoc]

/-- Exact instruction count of one sparse online step on `entries`. -/
def selfBalancingStepOps {m : ℕ} (entries : List (Fin m × ℝ)) (c : ℝ) (σ : Bool) : ℕ :=
  (innerProdProg entries ++ stepProbProg m c).length + (updateVecProg entries σ).length

/-- One sparse online step executes exactly $6\,|\mathrm{entries}| + 4$ primitive instructions,
independently of `c` and `σ`. -/
lemma selfBalancingStepOps_eq {m : ℕ} (entries : List (Fin m × ℝ)) (c : ℝ) (σ : Bool) :
    selfBalancingStepOps entries c σ = 6 * entries.length + 4 := by
  simp only [selfBalancingStepOps, List.length_append, innerProdProg_length,
    stepProbProg_length, updateVecProg_length]; omega

/-- The probability accumulator computed by `innerProdProg entries ++ stepProbProg m c` lies in
$[0, 1]$. -/
lemma execWalkProg_pre_prob_mem {m : ℕ} (entries : List (Fin m × ℝ)) (c : ℝ) (S : Fin m → ℝ) :
    0 ≤ (execWalkProg (innerProdProg entries ++ stepProbProg m c) ⟨S, 0, 0⟩).acc ∧
      (execWalkProg (innerProdProg entries ++ stepProbProg m c) ⟨S, 0, 0⟩).acc ≤ 1 := by
  rw [execWalkProg_append, execWalkProg_stepProbProg]
  exact ⟨one_sub_clipReal_div_two_nonneg _, one_sub_clipReal_div_two_le_one _⟩

/-- One randomized step of the sparse online self-balancing walk machine on sparse vector
`entries`, threshold `c`, and running vector `S`. Executes `innerProdProg entries ++
stepProbProg m c` to compute the sampling probability `st₁.acc`, samples `σ : Bool`, executes
`updateVecProg entries σ`, and returns `(σ, S', stepOps)`. -/
noncomputable def selfBalancingAlgoStepPMF (m : ℕ) (c : ℝ)
    (entries : List (Fin m × ℝ)) (S : Fin m → ℝ) : PMF (Bool × (Fin m → ℝ) × ℕ) :=
  let preProg := innerProdProg entries ++ stepProbProg m c
  let st₁ := execWalkProg preProg ⟨S, 0, 0⟩
  let p : ℝ≥0 := ⟨st₁.acc, (execWalkProg_pre_prob_mem entries c S).1⟩
  let stepPMF : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ cond b (p : ℝ≥0∞) ((1 - p : ℝ≥0) : ℝ≥0∞))
    (by
      have hp : p ≤ 1 := (execWalkProg_pre_prob_mem entries c S).2
      simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
      rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one])
  stepPMF.map fun σ ↦
    let postProg := updateVecProg entries σ
    (σ, (execWalkProg postProg st₁).vec, preProg.length + postProg.length)

private lemma selfBalancingAlgoStepPMF_sparseEntries (m : ℕ) (c : ℝ) (v S : Fin m → ℝ) :
    selfBalancingAlgoStepPMF m c (sparseEntries v) S =
      (selfBalancingStepPMF ((∑ i : Fin m, S i * v i) / c)).map fun σ ↦
        (σ, fun i ↦ S i + (if σ then (1 : ℝ) else -1) * v i,
          selfBalancingStepOps (sparseEntries v) c σ) := by
  dsimp only [selfBalancingAlgoStepPMF]
  have hpre := execWalkProg_innerProdProg (sparseEntries v) ⟨S, 0, 0⟩
  let p : ℝ≥0 := ⟨(execWalkProg (innerProdProg (sparseEntries v) ++ stepProbProg m c)
    ⟨S, 0, 0⟩).acc, (execWalkProg_pre_prob_mem (sparseEntries v) c S).1⟩
  have hp_eq : p = stepProbNNReal ((∑ i : Fin m, S i * v i) / c) := Subtype.ext <| by
    dsimp only [p, stepProbNNReal]
    rw [execWalkProg_append, execWalkProg_stepProbProg]; dsimp only
    rw [hpre.2, zero_add, sparseEntries_dot_sum]
  have hstep : PMF.ofFintype (fun b : Bool ↦ cond b (p : ℝ≥0∞) ((1 - p : ℝ≥0) : ℝ≥0∞))
      (by
        have hp : p ≤ 1 := (execWalkProg_pre_prob_mem (sparseEntries v) c S).2
        simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
        rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one]) =
      selfBalancingStepPMF ((∑ i : Fin m, S i * v i) / c) := by
    ext b; simp [PMF.ofFintype_apply, selfBalancingStepPMF_apply, hp_eq]
  change PMF.map _ (PMF.ofFintype _ _) = _; rw [hstep]
  refine congrArg (fun f ↦ (selfBalancingStepPMF _).map f)
    (funext fun σ ↦ Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) rfl))
  dsimp only; rw [execWalkProg_updateVecProg, execWalkProg_append, execWalkProg_stepProbProg]
  dsimp only; rw [hpre.1, sparseEntries_update_sum]

/-- Inductive $t$-step execution of the sparse online self-balancing walk machine on
$w : \mathbb{N} \to \mathrm{Fin}\,m \to \mathbb{R}$, returning the joint `PMF` over
`(b, S, ops)`: the Boolean sign prefix, the maintained running partial sum $S_t$, and the
accumulated number of executed primitive instructions. -/
noncomputable def selfBalancingAlgoPrefixPMF (m : ℕ) (c : ℝ) (w : ℕ → Fin m → ℝ) :
    (t : ℕ) → PMF ((Fin t → Bool) × (Fin m → ℝ) × ℕ)
  | 0 => PMF.pure (Fin.elim0, 0, 0)
  | t + 1 =>
    (selfBalancingAlgoPrefixPMF m c w t).bind fun x ↦
      (selfBalancingAlgoStepPMF m c (sparseEntries (w t)) x.2.1).map fun y ↦
        (Fin.snoc x.1 y.1, y.2.1, x.2.2 + y.2.2)

/-- Accumulated primitive instruction count of the first $t$ steps of the sparse online
self-balancing walk on $w$ with threshold `c` and sign sequence `b`. -/
noncomputable def selfBalancingAlgoPrefixOps {m : ℕ} (c : ℝ) (w : ℕ → Fin m → ℝ)
    (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    selfBalancingAlgoPrefixOps c w b t + selfBalancingStepOps (sparseEntries (w t)) c (b t)

private lemma selfBalancingAlgoPrefixOps_eq_sparse {m : ℕ} (c : ℝ) (w : ℕ → Fin m → ℝ)
    (b : ℕ → Bool) : ∀ t : ℕ,
      selfBalancingAlgoPrefixOps c w b t = ∑ r : Fin t, (6 * (sparseEntries (w r.1)).length + 4)
  | 0 => by simp [selfBalancingAlgoPrefixOps]
  | t + 1 => by
    rw [selfBalancingAlgoPrefixOps, selfBalancingAlgoPrefixOps_eq_sparse c w b t,
      Fin.sum_univ_castSucc, selfBalancingStepOps_eq]; rfl

/-- Closed-form evaluation of `Discrepancy.selfBalancingAlgoPrefixOps` in terms of per-step
nonzeros, independently of `c` and `b`. -/
lemma selfBalancingAlgoPrefixOps_eq {m : ℕ} (c : ℝ) (w : ℕ → Fin m → ℝ) (b : ℕ → Bool) (t : ℕ)
    [∀ r : Fin t, DecidablePred fun i : Fin m ↦ w r.1 i ≠ 0] :
    selfBalancingAlgoPrefixOps c w b t =
      ∑ r : Fin t, (6 * (Finset.univ.filter fun i : Fin m ↦ w r.1 i ≠ 0).card + 4) := by
  rw [selfBalancingAlgoPrefixOps_eq_sparse]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [sparseEntries_length]

/-- Exact soundness and distribution equivalence of the sparse online machine: after $t$ steps,
`Discrepancy.selfBalancingAlgoPrefixPMF` is the pushforward of
`Discrepancy.selfBalancingWalkPrefixPMF` paired with the exact running sum $S_t$ and the exact
accumulated instruction count along the sampled trajectory. -/
theorem selfBalancingAlgoPrefixPMF_eq (m : ℕ) (c : ℝ) (w : ℕ → Fin m → ℝ) (t : ℕ) :
    selfBalancingAlgoPrefixPMF m c w t =
      (selfBalancingWalkPrefixPMF m c w t).map fun b ↦
        (b, fun i ↦ ∑ r : Fin t, signVecOfBool b r * w r.1 i,
          selfBalancingAlgoPrefixOps c w (fun k ↦ if hk : k < t then b ⟨k, hk⟩ else true) t) := by
  induction t with
  | zero =>
    ext x
    simp [selfBalancingAlgoPrefixPMF, selfBalancingWalkPrefixPMF_zero, PMF.map, PMF.pure_bind,
      selfBalancingAlgoPrefixOps]; rfl
  | succ t ih =>
    rw [selfBalancingAlgoPrefixPMF, ih, PMF.bind_map, selfBalancingWalkPrefixPMF_succ, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun b ↦ ?_); dsimp only [Function.comp_def]
    rw [selfBalancingAlgoStepPMF_sparseEntries, PMF.map_comp, PMF.map_comp]
    refine congrArg (fun f ↦ PMF.map f _) (funext fun σ ↦ ?_); dsimp only [Function.comp_def]
    refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) ?_)
    · dsimp only; rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
    · dsimp only
      rw [selfBalancingAlgoPrefixOps_eq_sparse, selfBalancingAlgoPrefixOps_eq_sparse,
        Fin.sum_univ_castSucc, selfBalancingStepOps_eq]; rfl

/-- Projecting `Discrepancy.selfBalancingAlgoPrefixPMF` onto its sampled sign sequence recovers
`Discrepancy.selfBalancingWalkPrefixPMF` identically. -/
theorem selfBalancingAlgoPrefixPMF_map_fst (m : ℕ) (c : ℝ) (w : ℕ → Fin m → ℝ) (t : ℕ) :
    (selfBalancingAlgoPrefixPMF m c w t).map Prod.fst = selfBalancingWalkPrefixPMF m c w t := by
  rw [selfBalancingAlgoPrefixPMF_eq, PMF.map_comp]; exact PMF.map_id _

/-- Mapping `Discrepancy.selfBalancingAlgoPrefixPMF` to $\{-1, 1\}^n \subseteq \mathbb{R}^n$
recovers `Discrepancy.selfBalancingWalkPMF` identically. -/
theorem selfBalancingAlgo_map_signVec {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ) :
    (selfBalancingAlgoPrefixPMF m c (extendWalkSeq w) n).map (fun x ↦ signVecOfBool x.1) =
      selfBalancingWalkPMF m n c w := by
  rw [selfBalancingAlgoPrefixPMF_eq, PMF.map_comp]; rfl

/-- Exact primitive instruction count executed by the sparse online self-balancing walk machine
on $w : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$. -/
noncomputable def selfBalancingWalkOps {m n : ℕ} (w : Fin n → Fin m → ℝ) : ℕ :=
  selfBalancingAlgoPrefixOps 0 (extendWalkSeq w) (fun _ ↦ true) n

/-- Every execution `(b, S, ops)` in the support of `Discrepancy.selfBalancingAlgoPrefixPMF`
maintains the exact running sum $S_n = \sum_{t=0}^{n-1} \varepsilon_t w_t$ and executes exactly
`Discrepancy.selfBalancingWalkOps w` primitive instructions. -/
theorem selfBalancingAlgo_support_spec {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ) :
    ∀ x ∈ (selfBalancingAlgoPrefixPMF m c (extendWalkSeq w) n).support,
      x.2.1 = (fun i ↦ ∑ t : Fin n, signVecOfBool x.1 t * w t i) ∧
        x.2.2 = selfBalancingWalkOps w := by
  intro x hx
  rw [selfBalancingAlgoPrefixPMF_eq, PMF.support_map, Set.mem_image] at hx
  obtain ⟨b, _, rfl⟩ := hx; dsimp only
  refine ⟨funext fun i ↦ Finset.sum_congr rfl fun t _ ↦ by rw [extendWalkSeq_lt w t.2], ?_⟩
  rw [selfBalancingWalkOps, selfBalancingAlgoPrefixOps_eq_sparse,
    selfBalancingAlgoPrefixOps_eq_sparse]

/-- Closed-form per-step nonzero formula for `Discrepancy.selfBalancingWalkOps`, proved from the
sparse online machine's instruction semantics. -/
lemma selfBalancingWalkOps_def {m n : ℕ} (w : Fin n → Fin m → ℝ)
    [∀ t : Fin n, DecidablePred fun i : Fin m ↦ w t i ≠ 0] :
    selfBalancingWalkOps w =
      ∑ t : Fin n, (6 * (Finset.univ.filter fun i : Fin m ↦ w t i ≠ 0).card + 4) := by
  rw [selfBalancingWalkOps, selfBalancingAlgoPrefixOps_eq_sparse]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [extendWalkSeq_lt w t.2, sparseEntries_length]

/-- Pointwise evaluation formula for `Discrepancy.selfBalancingWalkOps`. -/
@[simp, grind =] lemma selfBalancingWalkOps_apply {m n : ℕ} (w : Fin n → Fin m → ℝ)
    [∀ t : Fin n, DecidablePred fun i : Fin m ↦ w t i ≠ 0] :
    selfBalancingWalkOps w =
      ∑ t : Fin n, (6 * (Finset.univ.filter fun i : Fin m ↦ w t i ≠ 0).card + 4) :=
  selfBalancingWalkOps_def w

/-- Input-sparsity upper bound on `Discrepancy.selfBalancingWalkOps`: the sparse online
self-balancing walk executes at most $6\,\mathrm{nnz}(w) + 4n$ primitive instructions. -/
theorem selfBalancingWalkOps_le {m n : ℕ} (w : Fin n → Fin m → ℝ)
    [∀ t : Fin n, DecidablePred fun i : Fin m ↦ w t i ≠ 0] :
    selfBalancingWalkOps w ≤
      6 * (∑ t : Fin n, (Finset.univ.filter fun i : Fin m ↦ w t i ≠ 0).card) + 4 * n := by
  rw [selfBalancingWalkOps_def, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm n 4]

end WalkDistribution

/-! ### Section 3: Two-Point Hoeffding Inequality -/

section Hoeffding

/-- Two-point Hoeffding exponential moment bound: for every $\delta \in [-1, 1]$ and
$u \in \mathbb{R}$,
$\frac{1 - \delta}{2} e^u + \frac{1 + \delta}{2} e^{-u} \le \exp(-\delta u + u^2 / 2)$. -/
theorem two_point_hoeffding_le {δ : ℝ} (hδ : |δ| ≤ 1) (u : ℝ) :
    ((1 - δ) / 2) * Real.exp u + ((1 + δ) / 2) * Real.exp (-u) ≤
      Real.exp (-δ * u + u ^ 2 / 2) := by
  obtain ⟨hδ_ge, hδ_le⟩ := abs_le.mp hδ
  rcases eq_or_lt_of_le hδ_le with rfl | hδ_lt_one
  · simp only [sub_self, zero_div, zero_mul, zero_add, one_add_one_eq_two,
      div_self (two_ne_zero (α := ℝ)), one_mul, neg_mul]
    exact Real.exp_le_exp.mpr (by linarith [sq_nonneg u])
  rcases eq_or_lt_of_le hδ_ge with rfl | hneg_one_lt_δ
  · simp only [sub_neg_eq_add, one_add_one_eq_two, div_self (two_ne_zero (α := ℝ)), one_mul,
      add_neg_cancel, zero_div, zero_mul, add_zero, neg_neg]
    exact Real.exp_le_exp.mpr (by linarith [sq_nonneg u])
  let p : ℝ := (1 - δ) / 2; let q : ℝ := (1 + δ) / 2
  have hp : 0 < p := by dsimp only [p]; linarith
  have hq : 0 < q := by dsimp only [q]; linarith
  have hpq : p + q = 1 := by dsimp only [p, q]; ring
  have hqp : p - q = -δ := by dsimp only [p, q]; ring
  let g : ℝ → ℝ := fun x ↦ p * Real.exp x + q * Real.exp (-x)
  let dg : ℝ → ℝ := fun x ↦ p * Real.exp x - q * Real.exp (-x)
  have hg_pos : ∀ x : ℝ, 0 < g x := fun x ↦
    add_pos (mul_pos hp (Real.exp_pos x)) (mul_pos hq (Real.exp_pos (-x)))
  have hexp_neg : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := fun x ↦ by
    simpa [Function.comp_def, mul_neg_one] using
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  have hdg : ∀ x : ℝ, HasDerivAt g (dg x) x := fun x ↦ by
    simpa [g, dg, sub_eq_add_neg, mul_neg] using
      ((Real.hasDerivAt_exp x).const_mul p).fun_add ((hexp_neg x).const_mul q)
  have hddg : ∀ x : ℝ, HasDerivAt dg (g x) x := fun x ↦ by
    simpa [g, dg, sub_eq_add_neg, mul_neg] using
      ((Real.hasDerivAt_exp x).const_mul p).fun_sub ((hexp_neg x).const_mul q)
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - δ * x - Real.log (g x)
  let df : ℝ → ℝ := fun x ↦ x - δ - dg x / g x
  have hdf : ∀ x : ℝ, HasDerivAt f (df x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - δ * t) (x - δ) x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2).fun_sub ((hasDerivAt_id x).const_mul δ)
    exact h1.fun_sub ((hdg x).log (hg_pos x).ne')
  have hddf : ∀ x : ℝ, HasDerivAt df (1 - (g x * g x - dg x * dg x) / (g x) ^ 2) x := fun x ↦ by
    simpa [df] using ((hasDerivAt_id x).sub_const δ).fun_sub
      ((hddg x).div (hdg x) (hg_pos x).ne')
  have hdf_mono : Monotone df := monotone_of_deriv_nonneg (fun x ↦ (hddf x).differentiableAt)
    fun x ↦ by
      rw [(hddf x).deriv]
      have hsq : 1 - (g x * g x - dg x * dg x) / (g x) ^ 2 = (dg x) ^ 2 / (g x) ^ 2 := by
        field_simp [(hg_pos x).ne']; ring
      rw [hsq]; positivity
  have hf0 : f 0 = 0 := by simp [f, g, hpq]
  have hdf0 : df 0 = 0 := by simp [df, g, dg, hpq, hqp]
  have hf_nonneg : 0 ≤ f u := by
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope f df hu
        (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt) (fun t _ ↦ hdf t)
      have h1 : df c ≤ 0 := hdf0 ▸ hdf_mono hc_mem.2.le; rw [hc, hf0] at h1
      have hmul := mul_le_mul_of_nonneg_right h1 (sub_pos.mpr hu).le
      rw [zero_mul, div_mul_cancel₀ _ (sub_pos.mpr hu).ne'] at hmul; linarith
    · exact hf0.ge
    · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope f df hu
        (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt) (fun t _ ↦ hdf t)
      have h1 : 0 ≤ df c := hdf0 ▸ hdf_mono hc_mem.1.le; rw [hc, hf0] at h1
      have hmul := mul_le_mul_of_nonneg_right h1 (sub_pos.mpr hu).le
      rw [zero_mul, div_mul_cancel₀ _ (sub_pos.mpr hu).ne'] at hmul; linarith
  calc ((1 - δ) / 2) * Real.exp u + ((1 + δ) / 2) * Real.exp (-u) = g u := rfl
    _ = Real.exp (Real.log (g u)) := (Real.exp_log (hg_pos u)).symm
    _ ≤ Real.exp (-δ * u + u ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by dsimp only [f] at hf_nonneg; linarith)

end Hoeffding

/-! ### Section 4: Stopped Exponential Potential Supermartingale -/

section StoppedExponential

/-- Prefix step inner product $\langle S_t, w_t \rangle$ along Boolean history `b` at step $t$. -/
def stepInner {m n : ℕ} (w : Fin n → Fin m → ℝ) (b : Fin n → Bool) (t : Fin n) : ℝ :=
  ∑ i : Fin m, (∑ r : Fin t, signVecOfBool b ⟨r.1, Nat.lt_trans r.2 t.2⟩ *
    w ⟨r.1, Nat.lt_trans r.2 t.2⟩ i) * w t i

/-- Definitional formula for `Discrepancy.stepInner`. -/
lemma stepInner_def {m n : ℕ} (w : Fin n → Fin m → ℝ) (b : Fin n → Bool) (t : Fin n) :
    stepInner w b t = ∑ i : Fin m, (∑ r : Fin t, signVecOfBool b ⟨r.1, Nat.lt_trans r.2 t.2⟩ *
      w ⟨r.1, Nat.lt_trans r.2 t.2⟩ i) * w t i := rfl

/-- Pointwise evaluation formula for `Discrepancy.stepInner`. -/
@[simp, grind =] lemma stepInner_apply {m n : ℕ} (w : Fin n → Fin m → ℝ) (b : Fin n → Bool)
    (t : Fin n) : stepInner w b t = ∑ i : Fin m, (∑ r : Fin t,
      signVecOfBool b ⟨r.1, Nat.lt_trans r.2 t.2⟩ * w ⟨r.1, Nat.lt_trans r.2 t.2⟩ i) * w t i := rfl

/-- Predicate that all prefix step inner products of history `b` lie in `[-c, c]`. -/
def GoodWalkPred {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ) (b : Fin n → Bool) : Prop :=
  ∀ t : Fin n, |stepInner w b t| ≤ c

noncomputable instance instDecidableGoodWalkPred {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (b : Fin n → Bool) : Decidable (GoodWalkPred c w b) :=
  inferInstanceAs (Decidable (∀ t : Fin n, |stepInner w b t| ≤ c))

/-- Explicit definitional formula for `Discrepancy.GoodWalkPred`. -/
lemma goodWalkPred_def {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ) (b : Fin n → Bool) :
    GoodWalkPred c w b = ∀ t : Fin n, |stepInner w b t| ≤ c := rfl

/-- Characterization of `Discrepancy.GoodWalkPred`. -/
@[simp, grind =] lemma goodWalkPred_iff {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (b : Fin n → Bool) : GoodWalkPred c w b ↔ ∀ t : Fin n, |stepInner w b t| ≤ c := Iff.rfl

/-- Stopped exponential potential for test vector $\theta \in \mathbb{R}^m$, parameter
$\lambda \in \mathbb{R}$, threshold $c$, and input sequence $w : \mathrm{Fin}\,n \to
\mathrm{Fin}\,m \to \mathbb{R}$: equals $\exp(\lambda \langle S_n, \theta \rangle)$ on
histories $b$ whose prefix inner products $|\langle S_t, w_t \rangle| \le c$ hold for all
$t < n$, and $0$ otherwise. -/
noncomputable def stoppedExp {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) (b : Fin n → Bool) : ℝ :=
  @ite ℝ (GoodWalkPred c w b) (Classical.propDecidable _)
    (Real.exp (lam * ∑ i : Fin m, (∑ t : Fin n, signVecOfBool b t * w t i) * θ i)) 0

/-- Explicit definitional formula for `Discrepancy.stoppedExp`. -/
lemma stoppedExp_def {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) (b : Fin n → Bool) [Decidable (GoodWalkPred c w b)] :
    stoppedExp c w θ lam b = if GoodWalkPred c w b
      then Real.exp (lam * ∑ i : Fin m, (∑ t : Fin n, signVecOfBool b t * w t i) * θ i)
      else 0 := by dsimp only [stoppedExp]; congr 1

/-- Pointwise evaluation formula for `Discrepancy.stoppedExp`. -/
@[simp, grind =] lemma stoppedExp_apply {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) (b : Fin n → Bool) [Decidable (GoodWalkPred c w b)] :
    stoppedExp c w θ lam b = if GoodWalkPred c w b
      then Real.exp (lam * ∑ i : Fin m, (∑ t : Fin n, signVecOfBool b t * w t i) * θ i)
      else 0 := stoppedExp_def c w θ lam b

/-- `Discrepancy.stoppedExp` is everywhere nonnegative. -/
lemma stoppedExp_nonneg {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) (b : Fin n → Bool) : 0 ≤ stoppedExp c w θ lam b := by
  dsimp only [stoppedExp]; split_ifs <;> positivity

private lemma stoppedExp_eq_exp {m n : ℕ} {c : ℝ} {w : Fin n → Fin m → ℝ}
    (θ : Fin m → ℝ) (lam : ℝ) {b : Fin n → Bool} (hb : GoodWalkPred c w b) :
    stoppedExp c w θ lam b =
      Real.exp (lam * ∑ i : Fin m, (∑ t : Fin n, signVecOfBool b t * w t i) * θ i) :=
  ite_eq_left' hb

private lemma stoppedExp_eq_zero {m n : ℕ} {c : ℝ} {w : Fin n → Fin m → ℝ}
    (θ : Fin m → ℝ) (lam : ℝ) {b : Fin n → Bool} (hb : ¬ GoodWalkPred c w b) :
    stoppedExp c w θ lam b = 0 := ite_eq_right' hb

private noncomputable def walkBackVec (m n : ℕ) (c : ℝ) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) : ℕ → Fin m → ℝ
  | 0 => θ
  | d + 1 =>
    let v := walkBackVec m n c w θ d
    if ht : n - (d + 1) < n then
      let wt := w ⟨n - (d + 1), ht⟩
      fun i ↦ v i - ((∑ j : Fin m, wt j * v j) / c) * wt i
    else v

private lemma walkBackVec_zero (m n : ℕ) (c : ℝ) (w : Fin n → Fin m → ℝ) (θ : Fin m → ℝ) :
    walkBackVec m n c w θ 0 = θ := rfl

private lemma walkBackVec_step {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ) (θ : Fin m → ℝ)
    {t : ℕ} (ht : t < n) :
    walkBackVec m n c w θ (n - t) =
      let v := walkBackVec m n c w θ (n - (t + 1))
      fun i ↦ v i - ((∑ j : Fin m, w ⟨t, ht⟩ j * v j) / c) * w ⟨t, ht⟩ i := by
  have hsub : n - t = (n - (t + 1)) + 1 := by omega
  have hidx : n - ((n - (t + 1)) + 1) = t := by omega
  rw [hsub, walkBackVec]; dsimp only
  split_ifs with hlt
  · rw [show (⟨n - ((n - (t + 1)) + 1), hlt⟩ : Fin n) = ⟨t, ht⟩ from Fin.ext hidx]
  · rw [hidx] at hlt; exact absurd ht hlt

private lemma walkBackVec_sq_sum_le {m n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (w : Fin n → Fin m → ℝ) (θ : Fin m → ℝ) (lam : ℝ)
    {t : ℕ} (ht : t < n) (hw_t : ∑ i : Fin m, (w ⟨t, ht⟩ i) ^ 2 ≤ 1) :
    let u := walkBackVec m n c w θ (n - (t + 1))
    let u' := walkBackVec m n c w θ (n - t)
    let ip := ∑ i : Fin m, w ⟨t, ht⟩ i * u i
    (lam * ip) ^ 2 / 2 ≤
      (lam ^ 2 * c / 2) * (∑ i : Fin m, (u i) ^ 2) -
        (lam ^ 2 * c / 2) * (∑ i : Fin m, (u' i) ^ 2) := by
  intro u u' ip
  have hu' : ∀ i : Fin m, u' i = u i - (ip / c) * w ⟨t, ht⟩ i :=
    fun i ↦ congr_fun (walkBackVec_step c w θ ht) i
  have hexpand : ∑ i : Fin m, (u' i) ^ 2 = (∑ i : Fin m, (u i) ^ 2) - 2 * (ip / c) * ip +
      (ip / c) ^ 2 * (∑ i : Fin m, (w ⟨t, ht⟩ i) ^ 2) := by
    have hpt : ∀ i : Fin m, (u' i) ^ 2 = (u i) ^ 2 - (2 * (ip / c)) * (w ⟨t, ht⟩ i * u i) +
        (ip / c) ^ 2 * (w ⟨t, ht⟩ i) ^ 2 := fun i ↦ by rw [hu' i]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  have hle1 : ∑ i : Fin m, (u' i) ^ 2 ≤ (∑ i : Fin m, (u i) ^ 2) - 2 * (ip / c) * ip +
      (ip / c) ^ 2 := by linarith [mul_le_mul_of_nonneg_left hw_t (sq_nonneg (ip / c))]
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hdiv_sq : ip ^ 2 / c ^ 2 ≤ ip ^ 2 / c :=
    div_le_div_of_nonneg_left (sq_nonneg ip) hc_pos (by nlinarith)
  have hle2 : ip ^ 2 / c ≤ (∑ i : Fin m, (u i) ^ 2) - (∑ i : Fin m, (u' i) ^ 2) := by
    have hid : 2 * (ip / c) * ip - (ip / c) ^ 2 = 2 * (ip ^ 2 / c) - ip ^ 2 / c ^ 2 := by ring
    linarith
  have hmul2 := mul_le_mul_of_nonneg_left hle2 (by positivity : 0 ≤ lam ^ 2 * c / 2)
  have hsimp : (lam ^ 2 * c / 2) * (ip ^ 2 / c) = (lam * ip) ^ 2 / 2 := by field_simp [hc_pos.ne']
  linarith

private def walkPrefixSum {m : ℕ} (w : ℕ → Fin m → ℝ) {k : ℕ} (b : Fin k → Bool) (i : Fin m) : ℝ :=
  ∑ r : Fin k, signVecOfBool b r * w r.1 i

private lemma walkPrefixSum_snoc {m : ℕ} (w : ℕ → Fin m → ℝ) {t : ℕ}
    (b : Fin t → Bool) (σ : Bool) (i : Fin m) :
    walkPrefixSum w (Fin.snoc b σ) i =
      walkPrefixSum w b i + (if σ then (1 : ℝ) else -1) * w t i := by
  rw [walkPrefixSum, Fin.sum_univ_castSucc, walkPrefixSum]; simp [Fin.snoc_castSucc, Fin.snoc_last]

private def walkGoodPrefix {m : ℕ} (c : ℝ) (w : ℕ → Fin m → ℝ) :
    (k : ℕ) → (Fin k → Bool) → Prop
  | 0, _ => True
  | k + 1, b =>
    walkGoodPrefix c w k (fun r ↦ b (Fin.castSucc r)) ∧
      |∑ i : Fin m, walkPrefixSum w (fun r ↦ b (Fin.castSucc r)) i * w k i| ≤ c

private lemma walkGoodPrefix_snoc {m : ℕ} (c : ℝ) (w : ℕ → Fin m → ℝ) {t : ℕ}
    (b : Fin t → Bool) (σ : Bool) :
    walkGoodPrefix c w (t + 1) (Fin.snoc b σ) ↔
      walkGoodPrefix c w t b ∧ |∑ i : Fin m, walkPrefixSum w b i * w t i| ≤ c := by
  rw [walkGoodPrefix, show (fun r : Fin t ↦ Fin.snoc (α := fun _ ↦ Bool) b σ (Fin.castSucc r)) = b
    from funext fun r ↦ Fin.snoc_castSucc _ _ r]

private lemma walkGoodPrefix_iff_aux {m : ℕ} (c : ℝ) (w : ℕ → Fin m → ℝ) :
    ∀ (k : ℕ) (b : Fin k → Bool), walkGoodPrefix c w k b ↔
      ∀ s : Fin k, |∑ i : Fin m, (∑ r : Fin s,
        signVecOfBool b ⟨r.1, Nat.lt_trans r.2 s.2⟩ * w r.1 i) * w s.1 i| ≤ c
  | 0, _ => by simp [walkGoodPrefix]
  | k + 1, b => by
    rw [walkGoodPrefix, walkGoodPrefix_iff_aux c w k (fun r ↦ b (Fin.castSucc r)),
      Fin.forall_fin_succ']
    simp only [signVecOfBool_apply, walkPrefixSum, Fin.val_castSucc, Fin.val_last]; exact Iff.rfl

private lemma walkGoodPrefix_iff {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ) (b : Fin n → Bool) :
    walkGoodPrefix c (extendWalkSeq w) n b ↔ GoodWalkPred c w b := by
  rw [walkGoodPrefix_iff_aux]; refine forall_congr' fun t ↦ ?_
  have hsum : (∑ i : Fin m, (∑ r : Fin t, signVecOfBool b ⟨r.1, Nat.lt_trans r.2 t.2⟩ *
      extendWalkSeq w r.1 i) * extendWalkSeq w t.1 i) = stepInner w b t := by
    rw [extendWalkSeq_lt w t.2]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (· * _)
      (Finset.sum_congr rfl fun r _ ↦ by rw [extendWalkSeq_lt w (Nat.lt_trans r.2 t.2)])
  rw [hsum]

private noncomputable def walkPot {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) (k : ℕ) (b : Fin k → Bool) : ℝ :=
  @ite ℝ (walkGoodPrefix c (extendWalkSeq w) k b) (Classical.propDecidable _)
    (Real.exp (lam * (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i *
        walkBackVec m n c w θ (n - k) i) -
      (lam ^ 2 * c / 2) * (∑ i : Fin m, (walkBackVec m n c w θ (n - k) i) ^ 2))) 0

private lemma walkPot_zero_le {m n : ℕ} {c : ℝ} (hc : 1 ≤ c) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) (b : Fin 0 → Bool) : walkPot c w θ lam 0 b ≤ 1 := by
  rw [walkPot, walkGoodPrefix, ite_eq_left' trivial, Real.exp_le_one_iff]
  simp only [show ∀ i, walkPrefixSum (extendWalkSeq w) b i = 0 from fun i ↦ by simp [walkPrefixSum],
    zero_mul, Finset.sum_const_zero, mul_zero, zero_sub, neg_nonpos]
  exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg lam) (zero_le_one.trans hc)) zero_le_two)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma walkPot_snoc_eq {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) {t : ℕ} (ht : t < n) (b : Fin t → Bool) (σ : Bool)
    (hgp : walkGoodPrefix c (extendWalkSeq w) (t + 1) (Fin.snoc b σ)) :
    let u := walkBackVec m n c w θ (n - (t + 1))
    let ip := ∑ i : Fin m, w ⟨t, ht⟩ i * u i
    let base := lam * (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * u i) -
      (lam ^ 2 * c / 2) * (∑ i : Fin m, (u i) ^ 2)
    walkPot c w θ lam (t + 1) (Fin.snoc b σ) =
      Real.exp base * Real.exp ((if σ then (1 : ℝ) else -1) * (lam * ip)) := by
  intro u ip base
  rw [walkPot, ite_eq_left' hgp, ← Real.exp_add]; congr 1
  have hsum : (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) (Fin.snoc b σ) i * u i) =
      (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * u i) +
        (if σ then (1 : ℝ) else -1) * ip := by
    simp_rw [walkPrefixSum_snoc, extendWalkSeq_lt w ht, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]; rfl
  rw [hsum]; dsimp only [base, u, ip]; ring

private lemma walkPot_step_le {m n : ℕ} {c : ℝ} (hc : 1 ≤ c) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) {t : ℕ} (ht : t < n)
    (hw_t : ∑ i : Fin m, (w ⟨t, ht⟩ i) ^ 2 ≤ 1) (b : Fin t → Bool) :
    let δ : ℝ := (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * extendWalkSeq w t i) / c
    (selfBalancingStepPMF δ true).toReal * walkPot c w θ lam (t + 1) (Fin.snoc b true) +
      (selfBalancingStepPMF δ false).toReal * walkPot c w θ lam (t + 1) (Fin.snoc b false) ≤
        walkPot c w θ lam t b := by
  intro δ
  by_cases hgood : walkGoodPrefix c (extendWalkSeq w) t b ∧
      |∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * extendWalkSeq w t i| ≤ c
  · obtain ⟨hgp, hip_le⟩ := hgood
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
    have hδ_le : |δ| ≤ 1 := by
      rw [abs_div, abs_of_pos hc_pos]; exact div_le_one_of_le₀ hip_le hc_pos.le
    rw [toReal_selfBalancingStepPMF_true, toReal_selfBalancingStepPMF_false, clipReal_eq_self hδ_le]
    let u := walkBackVec m n c w θ (n - (t + 1)); let u' := walkBackVec m n c w θ (n - t)
    let wt := w ⟨t, ht⟩; let ip := ∑ i : Fin m, wt i * u i
    have hu'_pt : ∀ i : Fin m, u' i = u i - (ip / c) * wt i :=
      fun i ↦ congr_fun (walkBackVec_step c w θ ht) i
    rw [walkPot_snoc_eq c w θ lam ht b true ((walkGoodPrefix_snoc _ _ _ _).mpr ⟨hgp, hip_le⟩),
      walkPot_snoc_eq c w θ lam ht b false ((walkGoodPrefix_snoc _ _ _ _).mpr ⟨hgp, hip_le⟩),
      ite_eq_left' rfl, one_mul, ite_eq_right' Bool.false_ne_true, neg_mul, one_mul]
    set base : ℝ := lam * (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * u i) -
      (lam ^ 2 * c / 2) * (∑ i : Fin m, (u i) ^ 2)
    have hfactor : ((1 - δ) / 2) * (Real.exp base * Real.exp (lam * ip)) +
        ((1 + δ) / 2) * (Real.exp base * Real.exp (-(lam * ip))) =
        Real.exp base * (((1 - δ) / 2) * Real.exp (lam * ip) +
          ((1 + δ) / 2) * Real.exp (-(lam * ip))) := by ring
    change ((1 - δ) / 2) * (Real.exp base * Real.exp (lam * ip)) +
      ((1 + δ) / 2) * (Real.exp base * Real.exp (-(lam * ip))) ≤ _
    rw [hfactor]
    refine (mul_le_mul_of_nonneg_left (two_point_hoeffding_le hδ_le (lam * ip))
      (Real.exp_pos base).le).trans ?_
    rw [← Real.exp_add, walkPot, ite_eq_left' hgp]; refine Real.exp_le_exp.mpr ?_
    have hcross : lam * (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * u i) - δ * (lam * ip) =
        lam * (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * u' i) := by
      have hδ_ip : δ * (lam * ip) =
          lam * (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * ((ip / c) * wt i)) := by
        dsimp only [δ]; rw [extendWalkSeq_lt w ht]
        have hm : (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * ((ip / c) * wt i)) =
            (ip / c) * ∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * wt i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        rw [hm]; ring
      rw [hδ_ip, ← mul_sub]; congr 1; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hu'_pt i]; ring
    have hnorm := walkBackVec_sq_sum_le hc w θ lam ht hw_t
    dsimp only [base, u, u', ip] at hcross hnorm ⊢; linarith
  · have hnt : ¬ walkGoodPrefix c (extendWalkSeq w) (t + 1) (Fin.snoc b true) := by
      rwa [walkGoodPrefix_snoc]
    have hnf : ¬ walkGoodPrefix c (extendWalkSeq w) (t + 1) (Fin.snoc b false) := by
      rwa [walkGoodPrefix_snoc]
    rw [walkPot, walkPot, ite_eq_right' hnt, ite_eq_right' hnf, mul_zero, mul_zero, add_zero,
      walkPot]
    split_ifs <;> positivity

private def finSnocEquiv (t : ℕ) : (Fin t → Bool) × Bool ≃ (Fin (t + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun b := (fun i ↦ b (Fin.castSucc i), b (Fin.last t))
  left_inv p := by ext i <;> simp
  right_inv b := by ext i; induction i using Fin.lastCases with | cast j => simp | last => simp

private lemma sum_prefixPMF_succ_eq {m : ℕ} (c : ℝ) (w : ℕ → Fin m → ℝ) (t : ℕ)
    (f : (Fin (t + 1) → Bool) → ℝ) :
    ∑ b' : Fin (t + 1) → Bool, (selfBalancingWalkPrefixPMF m c w (t + 1) b').toReal * f b' =
      ∑ b : Fin t → Bool, (selfBalancingWalkPrefixPMF m c w t b).toReal *
        ((selfBalancingStepPMF
            ((∑ i : Fin m, (∑ r : Fin t, signVecOfBool b r * w r.1 i) * w t i) / c) true).toReal *
            f (Fin.snoc b true) +
          (selfBalancingStepPMF
            ((∑ i : Fin m, (∑ r : Fin t, signVecOfBool b r * w r.1 i) * w t i) / c) false).toReal *
            f (Fin.snoc b false)) := by
  rw [← Fintype.sum_equiv (finSnocEquiv t) (fun p ↦ (selfBalancingWalkPrefixPMF m c w (t + 1)
    (Fin.snoc p.1 p.2)).toReal * f (Fin.snoc p.1 p.2)) _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_bool, toReal_selfBalancingWalkPrefixPMF_snoc,
    toReal_selfBalancingWalkPrefixPMF_snoc]; ring

private lemma sum_prefixPMF_walkPot_le {m n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (w : Fin n → Fin m → ℝ) (hw : ∀ t : Fin n, ∑ i : Fin m, (w t i) ^ 2 ≤ 1)
    (θ : Fin m → ℝ) (lam : ℝ) : ∀ k : ℕ, k ≤ n →
      ∑ b : Fin k → Bool, (selfBalancingWalkPrefixPMF m c (extendWalkSeq w) k b).toReal *
        walkPot c w θ lam k b ≤ 1
  | 0, _ => by
    rw [Finset.sum_eq_single Fin.elim0 (fun b _ hb ↦ absurd (Subsingleton.elim b Fin.elim0) hb)
      (fun h ↦ absurd (Finset.mem_univ Fin.elim0) h)]
    simp only [selfBalancingWalkPrefixPMF_zero, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    exact walkPot_zero_le hc w θ lam Fin.elim0
  | k + 1, hk => by
    rw [sum_prefixPMF_succ_eq]
    exact (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
      (walkPot_step_le hc w θ lam hk (hw ⟨k, hk⟩) b) ENNReal.toReal_nonneg).trans
      (sum_prefixPMF_walkPot_le hc w hw θ lam k (Nat.le_of_lt hk))

/-- Stopped exponential potential supermartingale inequality (`[LSS22]`): for $c \ge 1$,
$\|w_t\|_2^2 \le 1$ for all $t < n$, any test vector $\theta \in \mathbb{R}^m$, and any
$\lambda \in \mathbb{R}$,
$\mathbb{E}[\mathrm{stoppedExp}(c, w, \theta, \lambda)] \le
\exp\bigl(\frac{\lambda^2 c}{2} \sum_{i=0}^{m-1} \theta_i^2\bigr)$. -/
theorem sum_selfBalancingWalk_stoppedExp_le {m n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (w : Fin n → Fin m → ℝ) (hw : ∀ t : Fin n, ∑ i : Fin m, (w t i) ^ 2 ≤ 1)
    (θ : Fin m → ℝ) (lam : ℝ) :
    ∑ b : Fin n → Bool, (selfBalancingWalkBoolPMF m n c w b).toReal * stoppedExp c w θ lam b ≤
      Real.exp (lam ^ 2 * c / 2 * ∑ i : Fin m, (θ i) ^ 2) := by
  have hmul := mul_le_mul_of_nonneg_right (sum_prefixPMF_walkPot_le hc w hw θ lam n le_rfl)
    (Real.exp_pos (lam ^ 2 * c / 2 * ∑ i : Fin m, (θ i) ^ 2)).le
  rw [one_mul, Finset.sum_mul] at hmul
  simp_rw [mul_assoc, ← selfBalancingWalkBoolPMF_apply] at hmul
  refine le_of_eq_of_le (Finset.sum_congr rfl fun b _ ↦ congrArg _ ?_) hmul
  rcases Classical.em (GoodWalkPred c w b) with hb | hb
  · rw [stoppedExp_eq_exp θ lam hb, walkPot, ite_eq_left' ((walkGoodPrefix_iff c w b).mpr hb),
      ← Real.exp_add]
    congr 1; simp only [Nat.sub_self, walkBackVec_zero]
    have hsum : (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * θ i) =
        ∑ i : Fin m, (∑ t : Fin n, signVecOfBool b t * w t i) * θ i :=
      Finset.sum_congr rfl fun i _ ↦ congrArg (· * _)
        (Finset.sum_congr rfl fun t _ ↦ by rw [extendWalkSeq_lt w t.2])
    rw [hsum]; ring
  · rw [stoppedExp_eq_zero θ lam hb, walkPot, ite_eq_right' (by rwa [walkGoodPrefix_iff c w b]),
      zero_mul]

/-- Unit-ball specialization of `Discrepancy.sum_selfBalancingWalk_stoppedExp_le` when
$\sum_{i=0}^{m-1} \theta_i^2 \le 1$. -/
theorem sum_selfBalancingWalk_stoppedExp_le_one {m n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (w : Fin n → Fin m → ℝ) (hw : ∀ t : Fin n, ∑ i : Fin m, (w t i) ^ 2 ≤ 1)
    {θ : Fin m → ℝ} (hθ : ∑ i : Fin m, (θ i) ^ 2 ≤ 1) (lam : ℝ) :
    ∑ b : Fin n → Bool, (selfBalancingWalkBoolPMF m n c w b).toReal * stoppedExp c w θ lam b ≤
      Real.exp (lam ^ 2 * c / 2) :=
  (sum_selfBalancingWalk_stoppedExp_le hc w hw θ lam).trans
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hθ))

end StoppedExponential

/-! ### Section 5: High-Probability Online Komlós Discrepancy Theorem -/

section MainTheorem

private lemma sum_prefixPMF_prefix_eq {m : ℕ} (c : ℝ) (w : ℕ → Fin m → ℝ) :
    ∀ (n : ℕ) (t : Fin n) (f : (Fin t.1 → Bool) → ℝ),
      ∑ b : Fin n → Bool, (selfBalancingWalkPrefixPMF m c w n b).toReal *
        f (fun r : Fin t.1 ↦ b ⟨r.1, Nat.lt_trans r.2 t.2⟩) =
      ∑ b₀ : Fin t.1 → Bool, (selfBalancingWalkPrefixPMF m c w t.1 b₀).toReal * f b₀
  | 0, t, _ => t.elim0
  | n + 1, t, f => by
    rw [sum_prefixPMF_succ_eq]
    rcases Fin.eq_castSucc_or_eq_last t with ⟨t', rfl⟩ | rfl
    · refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans (sum_prefixPMF_prefix_eq c w n t' f)
      have hb : ∀ σ, (fun r : Fin (Fin.castSucc t').1 ↦ Fin.snoc (α := fun _ ↦ Bool) b σ
          ⟨r.1, Nat.lt_trans r.2 (Fin.castSucc t').2⟩) =
          (fun r : Fin (Fin.castSucc t').1 ↦ b ⟨r.1, Nat.lt_trans r.2 t'.2⟩) := fun σ ↦
        funext fun r ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) σ b ⟨r.1, Nat.lt_trans r.2 t'.2⟩
      rw [hb true, hb false, toReal_selfBalancingStepPMF_true, toReal_selfBalancingStepPMF_false]
      dsimp only [Fin.val_castSucc]; ring
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hb : ∀ σ, (fun r : Fin (Fin.last n).1 ↦ Fin.snoc (α := fun _ ↦ Bool) b σ
          ⟨r.1, Nat.lt_trans r.2 (Fin.last n).2⟩) = b := fun σ ↦
        funext fun r ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) σ b r
      rw [hb true, hb false, toReal_selfBalancingStepPMF_true, toReal_selfBalancingStepPMF_false]
      dsimp only [Fin.val_last]; ring

private lemma prefixPMF_extendWalkSeq_eq {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ) (t : Fin n) :
    let wt : Fin t.1 → Fin m → ℝ := fun r ↦ w ⟨r.1, Nat.lt_trans r.2 t.2⟩
    ∀ k : ℕ, k ≤ t.1 →
      selfBalancingWalkPrefixPMF m c (extendWalkSeq w) k =
        selfBalancingWalkPrefixPMF m c (extendWalkSeq wt) k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [selfBalancingWalkPrefixPMF_succ, selfBalancingWalkPrefixPMF_succ,
      prefixPMF_extendWalkSeq_eq c w t k (Nat.le_of_lt hk)]
    congr 1 with b
    have hwk : extendWalkSeq w k = extendWalkSeq (fun r : Fin t.1 ↦ w ⟨r.1, Nat.lt_trans r.2 t.2⟩)
        k := by rw [extendWalkSeq_lt w (Nat.lt_trans hk t.2), extendWalkSeq_lt _ hk]
    have hwr : ∀ r : Fin k, extendWalkSeq w r.1 =
        extendWalkSeq (fun r' : Fin t.1 ↦ w ⟨r'.1, Nat.lt_trans r'.2 t.2⟩) r.1 := fun r ↦ by
      rw [extendWalkSeq_lt w (Nat.lt_trans (Nat.lt_trans r.2 hk) t.2),
        extendWalkSeq_lt _ (Nat.lt_trans r.2 hk)]
    simp_rw [hwk, hwr]

private lemma sum_boolPMF_prefix_eq {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (t : Fin n) (f : (Fin t.1 → Bool) → ℝ) :
    let wt : Fin t.1 → Fin m → ℝ := fun r ↦ w ⟨r.1, Nat.lt_trans r.2 t.2⟩
    ∑ b : Fin n → Bool, (selfBalancingWalkBoolPMF m n c w b).toReal *
      f (fun r : Fin t.1 ↦ b ⟨r.1, Nat.lt_trans r.2 t.2⟩) =
    ∑ b₀ : Fin t.1 → Bool, (selfBalancingWalkBoolPMF m t.1 c wt b₀).toReal * f b₀ := by
  intro wt
  rw [selfBalancingWalkBoolPMF_def, selfBalancingWalkBoolPMF_def,
    sum_prefixPMF_prefix_eq c (extendWalkSeq w) n t f, prefixPMF_extendWalkSeq_eq c w t t.1 le_rfl]

private lemma one_lt_log_four_hundred_mul_add_four (k : ℕ) : 1 < Real.log (400 * (k : ℝ) + 4) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_three])

private lemma exp_nat_mul_log {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp ((k : ℝ) * Real.log x) = x ^ k := by
  rw [← Real.log_pow, Real.exp_log (pow_pos hx k)]

private lemma sum_boolPMF_toReal_eq_one {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ) :
    ∑ b : Fin n → Bool, (selfBalancingWalkBoolPMF m n c w b).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun b _ ↦ PMF.apply_ne_top _ b,
    (tsum_eq_sum fun x h ↦ absurd (Finset.mem_univ x) h).symm.trans
      (selfBalancingWalkBoolPMF m n c w).tsum_coe, ENNReal.toReal_one]

private lemma toReal_toOuterMeasure_selfBalancingWalkPMF {m n : ℕ} (c : ℝ)
    (w : Fin n → Fin m → ℝ) (s : Set (Fin n → ℝ)) [DecidablePred (· ∈ s)] :
    ((selfBalancingWalkPMF m n c w).toOuterMeasure s).toReal =
      ∑ b : Fin n → Bool,
        if signVecOfBool b ∈ s then (selfBalancingWalkBoolPMF m n c w b).toReal else 0 := by
  classical
  rw [selfBalancingWalkPMF_def, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum fun b _ ↦
      ne_top_of_le_ne_top (PMF.apply_ne_top _ b) (Set.indicator_le_self _ _ b)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rcases Classical.em (signVecOfBool b ∈ s) with hb | hb
  · rw [Set.indicator_of_mem (show b ∈ signVecOfBool ⁻¹' s from hb), ite_eq_left' hb]
  · rw [Set.indicator_of_notMem (show b ∉ signVecOfBool ⁻¹' s from hb), ENNReal.toReal_zero,
      ite_eq_right' hb]

private lemma exp_le_stoppedExp_add_neg {m n : ℕ} {c : ℝ} {w : Fin n → Fin m → ℝ}
    {θ : Fin m → ℝ} {lam : ℝ} {b : Fin n → Bool} (hb : GoodWalkPred c w b)
    {M : ℝ} (hM : M ≤ |lam * ∑ i : Fin m, (∑ t : Fin n, signVecOfBool b t * w t i) * θ i|) :
    Real.exp M ≤ stoppedExp c w θ lam b + stoppedExp c w (-θ) lam b := by
  let s : ℝ := lam * ∑ i : Fin m, (∑ t : Fin n, signVecOfBool b t * w t i) * θ i
  rw [stoppedExp_eq_exp θ lam hb, stoppedExp_eq_exp (-θ) lam hb, show (lam * ∑ i : Fin m,
      (∑ t : Fin n, signVecOfBool b t * w t i) * (-θ) i) = -s by
    simp only [s, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]]
  rcases le_total 0 s with hs | hs
  · exact (Real.exp_le_exp.mpr (hM.trans_eq (abs_of_nonneg hs))).trans
      (le_add_of_nonneg_right (Real.exp_pos (-s)).le)
  · exact (Real.exp_le_exp.mpr (hM.trans_eq (abs_of_nonpos hs))).trans
      (le_add_of_nonneg_left (Real.exp_pos s).le)

private lemma prob_event_mul_exp_le {n : ℕ} (p : (Fin n → Bool) → ℝ)
    (hp : ∀ b, 0 ≤ p b) (P : (Fin n → Bool) → Prop) [DecidablePred P]
    {M : ℝ} (f g : (Fin n → Bool) → ℝ)
    (hfg : ∀ b, P b → Real.exp M ≤ f b + g b) (hnn : ∀ b, 0 ≤ f b ∧ 0 ≤ g b) :
    (∑ b : Fin n → Bool, if P b then p b else 0) * Real.exp M ≤
      (∑ b : Fin n → Bool, p b * f b) + (∑ b : Fin n → Bool, p b * g b) := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rcases Classical.em (P b) with hb | hb
  · rw [ite_eq_left' hb, ← mul_add]; exact mul_le_mul_of_nonneg_left (hfg b hb) (hp b)
  · rw [ite_eq_right' hb, zero_mul, ← mul_add]
    exact mul_nonneg (hp b) (add_nonneg (hnn b).1 (hnn b).2)

private lemma bad_prefix_prob_le {m n : ℕ} (w : Fin n → Fin m → ℝ)
    (hw : ∀ t : Fin n, ∑ i : Fin m, (w t i) ^ 2 ≤ 1) :
    let c := 4 * Real.log (400 * n + 4)
    ∑ b : Fin n → Bool,
      (if ¬ GoodWalkPred c w b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) ≤
      (1 / 200 : ℝ) := by
  classical
  intro c
  have hc_ge : 1 ≤ c := by dsimp only [c]; linarith [one_lt_log_four_hundred_mul_add_four n]
  let ExceedsAt : Fin n → (Fin n → Bool) → Prop := fun t b ↦
    (∀ s : Fin t, |stepInner w b ⟨s.1, Nat.lt_trans s.2 t.2⟩| ≤ c) ∧ c < |stepInner w b t|
  have hpoint : ∀ b : Fin n → Bool,
      (if ¬ GoodWalkPred c w b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) ≤
      ∑ t : Fin n, if ExceedsAt t b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0 := by
    intro b
    rcases Classical.em (GoodWalkPred c w b) with hb | hb
    · rw [ite_eq_right' (not_not.mpr hb)]
      exact Finset.sum_nonneg fun t _ ↦ ite_zero_nonneg' ENNReal.toReal_nonneg
    · dsimp only [GoodWalkPred] at hb; push Not at hb
      let S := Finset.univ.filter fun t : Fin n ↦ c < |stepInner w b t|
      have hS : S.Nonempty := let ⟨t, ht⟩ := hb; ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
      let t₀ := S.min' hS
      have ht₀ : ExceedsAt t₀ b := ⟨fun s ↦ by
          by_contra! hgt
          exact absurd (Fin.lt_def.mpr s.2) (not_lt.mpr (Finset.min'_le S _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))),
        (Finset.mem_filter.mp (Finset.min'_mem S hS)).2⟩
      rw [ite_eq_left' (show ¬ GoodWalkPred c w b from fun hg ↦ by
        obtain ⟨t, ht⟩ := hb; exact not_le_of_gt ht (hg t))]
      exact le_trans (ite_eq_left' ht₀).symm.le (Finset.single_le_sum
        (f := fun t ↦ if ExceedsAt t b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0)
        (fun _ _ ↦ ite_zero_nonneg' ENNReal.toReal_nonneg) (Finset.mem_univ t₀))
  refine (Finset.sum_le_sum fun b _ ↦ hpoint b).trans ?_; rw [Finset.sum_comm]
  have ht_bound : ∀ t : Fin n,
      (∑ b : Fin n → Bool,
        if ExceedsAt t b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) ≤
      2 / (400 * (n : ℝ) + 4) ^ 2 := by
    intro t
    let wt : Fin t.1 → Fin m → ℝ := fun r ↦ w ⟨r.1, Nat.lt_trans r.2 t.2⟩
    let P₀ : (Fin t.1 → Bool) → Prop := fun b₀ ↦
      GoodWalkPred c wt b₀ ∧
        c < |∑ i : Fin m, (∑ r : Fin t.1, signVecOfBool b₀ r * wt r i) * w t i|
    have hrewrite : (∑ b : Fin n → Bool,
        if ExceedsAt t b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) =
        ∑ b₀ : Fin t.1 → Bool,
          if P₀ b₀ then (selfBalancingWalkBoolPMF m t.1 c wt b₀).toReal else 0 := by
      have hmarg := sum_boolPMF_prefix_eq c w t (fun b₀ ↦ if P₀ b₀ then 1 else 0)
      dsimp only [wt] at hmarg
      rw [show (∑ b₀, if P₀ b₀ then (selfBalancingWalkBoolPMF m t.1 c wt b₀).toReal else 0) =
          ∑ b₀, (selfBalancingWalkBoolPMF m t.1 c wt b₀).toReal * if P₀ b₀ then 1 else 0 from
        Finset.sum_congr rfl fun b₀ _ ↦ by split_ifs <;> simp, ← hmarg]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have heq : ExceedsAt t b ↔ P₀ (fun r : Fin t.1 ↦ b ⟨r.1, Nat.lt_trans r.2 t.2⟩) := Iff.rfl
      split_ifs with h1 h2 h2 <;> simp_all
    have hexp_bound : (∑ b₀ : Fin t.1 → Bool,
        if P₀ b₀ then (selfBalancingWalkBoolPMF m t.1 c wt b₀).toReal else 0) * Real.exp c ≤
        2 * Real.exp (c / 2) := by
      refine (prob_event_mul_exp_le (fun b₀ ↦ (selfBalancingWalkBoolPMF m t.1 c wt b₀).toReal)
        (fun _ ↦ ENNReal.toReal_nonneg) P₀ (M := c)
        (stoppedExp c wt (w t) 1) (stoppedExp c wt (-w t) 1)
        (fun b₀ hb₀ ↦ exp_le_stoppedExp_add_neg hb₀.1 (by simpa [wt] using hb₀.2.le))
        (fun _ ↦ ⟨stoppedExp_nonneg _ _ _ _ _, stoppedExp_nonneg _ _ _ _ _⟩)).trans ?_
      have hwt : ∀ r : Fin t.1, ∑ i : Fin m, (wt r i) ^ 2 ≤ 1 := fun r ↦ hw _
      have h1 := sum_selfBalancingWalk_stoppedExp_le hc_ge wt hwt (w t) 1
      have h2 := sum_selfBalancingWalk_stoppedExp_le hc_ge wt hwt (-w t) 1
      simp only [Pi.neg_apply, neg_sq] at h2
      have hw1 : 1 ^ 2 * c / 2 * ∑ i : Fin m, (w t i) ^ 2 ≤ c / 2 := by
        simpa using mul_le_of_le_one_right (by positivity) (hw t)
      linarith [Real.exp_le_exp.mpr hw1]
    have h4n_pos : (0 : ℝ) < 400 * n + 4 := by positivity
    rw [← hrewrite, show Real.exp c = (400 * (n : ℝ) + 4) ^ 4 by
        rw [show c = ((4 : ℕ) : ℝ) * Real.log (400 * n + 4) by dsimp only [c]; norm_num,
          exp_nat_mul_log h4n_pos 4],
      show Real.exp (c / 2) = (400 * (n : ℝ) + 4) ^ 2 by
        rw [show c / 2 = ((2 : ℕ) : ℝ) * Real.log (400 * n + 4) by dsimp only [c]; ring,
          exp_nat_mul_log h4n_pos 2]] at hexp_bound
    have hdiv := (le_div_iff₀ (pow_pos h4n_pos 4)).mpr hexp_bound
    rwa [show (2 : ℝ) * (400 * (n : ℝ) + 4) ^ 2 / (400 * (n : ℝ) + 4) ^ 4 =
      2 / (400 * (n : ℝ) + 4) ^ 2 by field_simp [h4n_pos.ne']] at hdiv
  calc ∑ t : Fin n, ∑ b : Fin n → Bool,
        (if ExceedsAt t b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0)
      ≤ ∑ _t : Fin n, (2 / (400 * (n : ℝ) + 4) ^ 2) := Finset.sum_le_sum fun t _ ↦ ht_bound t
    _ = (n : ℝ) * (2 / (400 * (n : ℝ) + 4) ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 / 200 := by
      have h4n_pos : (0 : ℝ) < 400 * n + 4 := by positivity
      have hsq : 400 * (n : ℝ) + 4 ≤ (400 * (n : ℝ) + 4) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      rw [mul_div_assoc', div_le_div_iff₀ (pow_pos h4n_pos 2) (by norm_num)]; linarith

private lemma bad_coord_prob_le {m n : ℕ} (w : Fin n → Fin m → ℝ)
    (hw : ∀ t : Fin n, ∑ i : Fin m, (w t i) ^ 2 ≤ 1) :
    let c := 4 * Real.log (400 * n + 4)
    let B := 4 * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))
    ∑ b : Fin n → Bool,
      (if GoodWalkPred c w b ∧ ∃ i : Fin m, B < |∑ t : Fin n, signVecOfBool b t * w t i|
        then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) ≤
      (1 / 200 : ℝ) := by
  classical
  intro c B
  have hlog_n : 1 < Real.log (400 * n + 4) := one_lt_log_four_hundred_mul_add_four n
  have hlog_m : 1 < Real.log (400 * m + 4) := one_lt_log_four_hundred_mul_add_four m
  have hc_ge : 1 ≤ c := by dsimp only [c]; linarith
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge
  have hpoint : ∀ b : Fin n → Bool,
      (if GoodWalkPred c w b ∧ ∃ i : Fin m, B < |∑ t : Fin n, signVecOfBool b t * w t i|
        then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) ≤
      ∑ i : Fin m, if GoodWalkPred c w b ∧ B < |∑ t : Fin n, signVecOfBool b t * w t i|
        then (selfBalancingWalkBoolPMF m n c w b).toReal else 0 := fun b ↦ by
    rcases Classical.em
      (GoodWalkPred c w b ∧ ∃ i : Fin m, B < |∑ t : Fin n, signVecOfBool b t * w t i|) with hb | hb
    · obtain ⟨i₀, hi₀⟩ := hb.2; rw [ite_eq_left' hb]
      exact le_trans (ite_eq_left' ⟨hb.1, hi₀⟩).symm.le (Finset.single_le_sum
        (f := fun i ↦ if GoodWalkPred c w b ∧ B < |∑ t : Fin n, signVecOfBool b t * w t i|
          then (selfBalancingWalkBoolPMF m n c w b).toReal else 0)
        (fun _ _ ↦ ite_zero_nonneg' ENNReal.toReal_nonneg) (Finset.mem_univ i₀))
    · rw [ite_eq_right' hb]
      exact Finset.sum_nonneg fun _ _ ↦ ite_zero_nonneg' ENNReal.toReal_nonneg
  refine (Finset.sum_le_sum fun b _ ↦ hpoint b).trans ?_; rw [Finset.sum_comm]
  let lam : ℝ := √(2 * Real.log (400 * m + 4) / c)
  have hlam_nonneg : 0 ≤ lam := Real.sqrt_nonneg _
  have hi_bound : ∀ i : Fin m,
      (∑ b : Fin n → Bool, if GoodWalkPred c w b ∧ B < |∑ t : Fin n, signVecOfBool b t * w t i|
        then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) ≤ 2 / (400 * (m : ℝ) + 4) := by
    intro i
    let θ : Fin m → ℝ := Pi.single i 1
    have hθ_sq : ∑ j : Fin m, (θ j) ^ 2 = 1 := by
      rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [θ, hj])]; simp [θ]
    have hexp_bound : (∑ b : Fin n → Bool,
        if GoodWalkPred c w b ∧ B < |∑ t : Fin n, signVecOfBool b t * w t i|
        then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) * Real.exp (lam * B) ≤
        2 * Real.exp (lam ^ 2 * c / 2) := by
      refine (prob_event_mul_exp_le (fun b ↦ (selfBalancingWalkBoolPMF m n c w b).toReal)
        (fun _ ↦ ENNReal.toReal_nonneg)
        (fun b ↦ GoodWalkPred c w b ∧ B < |∑ t : Fin n, signVecOfBool b t * w t i|)
        (M := lam * B) (stoppedExp c w θ lam) (stoppedExp c w (-θ) lam)
        (fun b hb ↦ exp_le_stoppedExp_add_neg hb.1 (by
          rw [show (∑ j : Fin m, (∑ t : Fin n, signVecOfBool b t * w t j) * θ j) =
              ∑ t : Fin n, signVecOfBool b t * w t i by
            rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [θ, hj])]; simp [θ],
            abs_mul, abs_of_nonneg hlam_nonneg]
          exact mul_le_mul_of_nonneg_left hb.2.le hlam_nonneg))
        (fun _ ↦ ⟨stoppedExp_nonneg _ _ _ _ _, stoppedExp_nonneg _ _ _ _ _⟩)).trans ?_
      have h1 := sum_selfBalancingWalk_stoppedExp_le hc_ge w hw θ lam
      have h2 := sum_selfBalancingWalk_stoppedExp_le hc_ge w hw (-θ) lam
      simp only [Pi.neg_apply, neg_sq] at h2; rw [hθ_sq, mul_one] at h1 h2; linarith
    have h4m_pos : (0 : ℝ) < 400 * m + 4 := by positivity
    have hlam_sq : lam ^ 2 = 2 * Real.log (400 * m + 4) / c := Real.sq_sqrt (by positivity)
    have hrhs_eq : Real.exp (lam ^ 2 * c / 2) = 400 * (m : ℝ) + 4 := by
      rw [hlam_sq, show 2 * Real.log (400 * m + 4) / c * c / 2 = Real.log (400 * m + 4) by
        field_simp [hc_pos.ne'], Real.exp_log h4m_pos]
    have hsq_cmp : (2 * Real.log (400 * m + 4)) ^ 2 ≤ (lam * B) ^ 2 := by
      rw [mul_pow lam B 2, hlam_sq, show B ^ 2 =
          16 * (Real.log (400 * m + 4) * Real.log (400 * n + 4)) by
        dsimp only [B]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring]
      dsimp only [c]
      have hln_ne : Real.log (400 * (n : ℝ) + 4) ≠ 0 := (by linarith : (0 : ℝ) < Real.log _).ne'
      rw [show 2 * Real.log (400 * m + 4) / (4 * Real.log (400 * n + 4)) *
          (16 * (Real.log (400 * m + 4) * Real.log (400 * n + 4))) =
          8 * (Real.log (400 * m + 4)) ^ 2 by field_simp [hln_ne]; ring]
      nlinarith [sq_nonneg (Real.log (400 * (m : ℝ) + 4))]
    have hexp_lamB_ge : (400 * (m : ℝ) + 4) ^ 2 ≤ Real.exp (lam * B) := by
      rw [← exp_nat_mul_log h4m_pos 2]
      exact Real.exp_le_exp.mpr (by
        simpa using (abs_le_of_sq_le_sq' hsq_cmp (mul_nonneg hlam_nonneg (by positivity))).2)
    rw [hrhs_eq] at hexp_bound
    have hdiv := (le_div_iff₀ (pow_pos h4m_pos 2)).mpr
      ((mul_le_mul_of_nonneg_left hexp_lamB_ge
        (Finset.sum_nonneg fun _ _ ↦ ite_zero_nonneg' ENNReal.toReal_nonneg)).trans hexp_bound)
    rwa [show (2 : ℝ) * (400 * (m : ℝ) + 4) / (400 * (m : ℝ) + 4) ^ 2 =
      2 / (400 * (m : ℝ) + 4) by field_simp [h4m_pos.ne']] at hdiv
  calc ∑ i : Fin m, ∑ b : Fin n → Bool,
        (if GoodWalkPred c w b ∧ B < |∑ t : Fin n, signVecOfBool b t * w t i|
          then (selfBalancingWalkBoolPMF m n c w b).toReal else 0)
      ≤ ∑ _i : Fin m, (2 / (400 * (m : ℝ) + 4)) := Finset.sum_le_sum fun i _ ↦ hi_bound i
    _ = (m : ℝ) * (2 / (400 * (m : ℝ) + 4)) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 / 200 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity : (0 : ℝ) < 400 * m + 4) (by norm_num)]
      linarith

/-- Main Self-Balancing Walk Theorem (`[ALS21, Theorem 1.2]` / `[LSS22]`): for any sequence
$w : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$ of vectors in the Euclidean unit ball
($\sum_{i=0}^{m-1} w_{t,i}^2 \le 1$ for every $t < n$), running the self-balancing walk with
threshold $c = 4\log(400n + 4)$ produces a sign vector $\varepsilon \in \{-1, 1\}^n$ satisfying
$\bigl|\sum_{t=0}^{n-1} \varepsilon_t w_{t,i}\bigr| \le
4\sqrt{\log(400m + 4)\log(400n + 4)}$ for all $i < m$ with probability at least $99/100$. -/
theorem selfBalancingWalk_discrepancy_prob_ge {m n : ℕ} (w : Fin n → Fin m → ℝ)
    (hw : ∀ t : Fin n, ∑ i : Fin m, (w t i) ^ 2 ≤ 1) :
    (99 / 100 : ℝ) ≤
      ((selfBalancingWalkPMF m n (4 * Real.log (400 * n + 4)) w).toOuterMeasure
        {v : Fin n → ℝ | IsSignVector v ∧
          ∀ i : Fin m, |∑ t : Fin n, v t * w t i| ≤
            4 * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))}).toReal := by
  classical
  let c : ℝ := 4 * Real.log (400 * n + 4)
  let B : ℝ := 4 * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))
  let S : Set (Fin n → ℝ) := {v | IsSignVector v ∧ ∀ i : Fin m, |∑ t : Fin n, v t * w t i| ≤ B}
  rw [toReal_toOuterMeasure_selfBalancingWalkPMF]
  have hsum_le : (∑ b : Fin n → Bool, (selfBalancingWalkBoolPMF m n c w b).toReal) ≤
      ∑ b : Fin n → Bool,
        ((if signVecOfBool b ∈ S then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) +
        (if ¬ GoodWalkPred c w b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) +
        (if GoodWalkPred c w b ∧ ∃ i : Fin m, B < |∑ t : Fin n, signVecOfBool b t * w t i|
          then (selfBalancingWalkBoolPMF m n c w b).toReal else 0)) := by
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hp : 0 ≤ (selfBalancingWalkBoolPMF m n c w b).toReal := ENNReal.toReal_nonneg
    have h1 : 0 ≤ if signVecOfBool b ∈ S then (selfBalancingWalkBoolPMF m n c w b).toReal else 0 :=
      ite_zero_nonneg' hp
    have h2 : 0 ≤ if ¬ GoodWalkPred c w b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0 :=
      ite_zero_nonneg' hp
    have h3 : 0 ≤ if GoodWalkPred c w b ∧ ∃ i : Fin m, B < |∑ t : Fin n, signVecOfBool b t * w t i|
        then (selfBalancingWalkBoolPMF m n c w b).toReal else 0 := ite_zero_nonneg' hp
    rcases Classical.em (∀ i : Fin m, |∑ t : Fin n, signVecOfBool b t * w t i| ≤ B) with hd | hd
    · rw [ite_eq_left' (show signVecOfBool b ∈ S from ⟨isSignVector_signVecOfBool b, hd⟩)]; linarith
    · push Not at hd
      rcases Classical.em (GoodWalkPred c w b) with hg | hg
      · rw [ite_eq_left' (⟨hg, hd⟩ : GoodWalkPred c w b ∧ _)]; linarith
      · rw [ite_eq_left' hg]; linarith
  simp_rw [Finset.sum_add_distrib] at hsum_le; rw [sum_boolPMF_toReal_eq_one] at hsum_le
  have hbad1 := bad_prefix_prob_le w hw; have hbad2 := bad_coord_prob_le w hw
  dsimp only [c, B, S] at hsum_le hbad1 hbad2 ⊢; linarith

end MainTheorem

/-! ### Section 6: Matrix Specializations and Non-Vacuity Witness -/

section MatrixAndWitness

/-- Matrix specialization of `Discrepancy.selfBalancingWalk_discrepancy_prob_ge`: for any
matrix $A \in \mathbb{R}^{m \times n}$ whose columns each have Euclidean norm at most $1$
($\sum_{i=0}^{m-1} A_{i,t}^2 \le 1$ for all $t < n$), the self-balancing walk on $A^{\mathsf{T}}$
outputs $v \in \{-1, 1\}^n$ with $\|A v\|_\infty \le 4\sqrt{\log(400m + 4)\log(400n + 4)}$
with probability at least $99/100$. -/
theorem selfBalancingWalk_matrix_prob_ge {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ t : Fin n, ∑ i : Fin m, (A i t) ^ 2 ≤ 1) :
    (99 / 100 : ℝ) ≤
      ((selfBalancingWalkPMF m n (4 * Real.log (400 * n + 4)) Aᵀ).toOuterMeasure
        {v : Fin n → ℝ | IsSignVector v ∧
          ∀ i : Fin m, |(A *ᵥ v) i| ≤
            4 * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))}).toReal := by
  have hmain := selfBalancingWalk_discrepancy_prob_ge Aᵀ fun t ↦ by
    simpa only [Matrix.transpose_apply] using hA t
  convert hmain using 4; ext v
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [show (A *ᵥ v) i = ∑ t : Fin n, v t * Aᵀ t i by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [Matrix.transpose_apply, mul_comm]]

/-- Scaled column-$\ell_2$ matrix specialization (`[ALS21, Theorem 1.2]`): if $K > 0$ and every
column of $A \in \mathbb{R}^{m \times n}$ has Euclidean norm at most $K$
($\sum_{i=0}^{m-1} A_{i,t}^2 \le K^2$), running the self-balancing walk on $K^{-1} A^{\mathsf{T}}$
outputs $v \in \{-1, 1\}^n$ with $\|A v\|_\infty \le 4 K \sqrt{\log(400m + 4)\log(400n + 4)}$
with probability at least $99/100$. -/
theorem selfBalancingWalk_scaledMatrix_prob_ge {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {K : ℝ} (hK : 0 < K) (hA : ∀ t : Fin n, ∑ i : Fin m, (A i t) ^ 2 ≤ K ^ 2) :
    (99 / 100 : ℝ) ≤
      ((selfBalancingWalkPMF m n (4 * Real.log (400 * n + 4))
          (fun t i ↦ A i t / K)).toOuterMeasure
        {v : Fin n → ℝ | IsSignVector v ∧
          ∀ i : Fin m, |(A *ᵥ v) i| ≤
            4 * K * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))}).toReal := by
  let w : Fin n → Fin m → ℝ := fun t i ↦ A i t / K
  have hmain := selfBalancingWalk_discrepancy_prob_ge w fun t ↦ by
    have hdiv : ∑ i : Fin m, (w t i) ^ 2 = (∑ i : Fin m, (A i t) ^ 2) / K ^ 2 := by
      simp_rw [w, div_pow, ← Finset.sum_div]
    rw [hdiv]; exact (div_le_one (sq_pos_of_pos hK)).mpr (hA t)
  convert hmain using 4; ext v
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hmul : (A *ᵥ v) i = K * ∑ t : Fin n, v t * w t i := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [w]; field_simp [hK.ne']
  rw [hmul, abs_mul, abs_of_pos hK]
  exact ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hK,
    fun h ↦ (mul_le_mul_of_nonneg_left h hK.le).trans_eq (by ring)⟩

/-- Operation count bound for the sparse online walk on `Aᵀ` in terms of the column-wise
nonzero count of `A`. -/
theorem selfBalancingWalkOps_matrix_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    [inst : ∀ t : Fin n, DecidablePred fun i : Fin m ↦ A i t ≠ 0] :
    selfBalancingWalkOps Aᵀ ≤
      6 * (∑ t : Fin n, (Finset.univ.filter fun i : Fin m ↦ A i t ≠ 0).card) + 4 * n :=
  @selfBalancingWalkOps_le m n Aᵀ inst

/-- Joint high-probability discrepancy, online state-correctness, and operation-count guarantee
for the sparse real-RAM self-balancing walk machine `Discrepancy.selfBalancingAlgoPrefixPMF`:
with threshold $c = 4\log(400n + 4)$ on unit-ball vectors $w_t$, the machine outputs `(b, S, ops)`
satisfying $S = \sum_t \varepsilon_t w_t$, $\|S\|_\infty \le 4\sqrt{\log(400m + 4)\log(400n + 4)}$,
and $\mathrm{ops} \le 6\,\mathrm{nnz}(w) + 4n$ with probability at least $99/100$. -/
theorem selfBalancingAlgo_discrepancy_ops_prob_ge {m n : ℕ} (w : Fin n → Fin m → ℝ)
    (hw : ∀ t : Fin n, ∑ i : Fin m, (w t i) ^ 2 ≤ 1)
    [∀ t : Fin n, DecidablePred fun i : Fin m ↦ w t i ≠ 0] :
    (99 / 100 : ℝ) ≤
      ((selfBalancingAlgoPrefixPMF m (4 * Real.log (400 * n + 4))
          (extendWalkSeq w) n).toOuterMeasure
        {x : (Fin n → Bool) × (Fin m → ℝ) × ℕ |
          IsSignVector (signVecOfBool x.1) ∧
          x.2.1 = (fun i ↦ ∑ t : Fin n, signVecOfBool x.1 t * w t i) ∧
          (∀ i : Fin m, |x.2.1 i| ≤
            4 * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))) ∧
          x.2.2 ≤ 6 * (∑ t : Fin n, (Finset.univ.filter fun i : Fin m ↦ w t i ≠ 0).card) +
            4 * n}).toReal := by
  let c : ℝ := 4 * Real.log (400 * n + 4)
  have hmain := selfBalancingWalk_discrepancy_prob_ge w hw
  convert hmain using 2
  rw [selfBalancingAlgoPrefixPMF_eq, selfBalancingWalkPMF_def, selfBalancingWalkBoolPMF_def,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  congr 1; ext b
  have hS : (fun i ↦ ∑ r : Fin n, signVecOfBool b r * extendWalkSeq w r.1 i) =
      fun i ↦ ∑ t : Fin n, signVecOfBool b t * w t i :=
    funext fun i ↦ Finset.sum_congr rfl fun t _ ↦ by rw [extendWalkSeq_lt w t.2]
  have hops : selfBalancingAlgoPrefixOps c (extendWalkSeq w)
      (fun k ↦ if hk : k < n then b ⟨k, hk⟩ else true) n ≤
      6 * (∑ t : Fin n, (Finset.univ.filter fun i : Fin m ↦ w t i ≠ 0).card) + 4 * n := by
    rw [show selfBalancingAlgoPrefixOps c (extendWalkSeq w)
        (fun k ↦ if hk : k < n then b ⟨k, hk⟩ else true) n = selfBalancingWalkOps w by
      rw [selfBalancingWalkOps, selfBalancingAlgoPrefixOps_eq_sparse,
        selfBalancingAlgoPrefixOps_eq_sparse]]
    exact selfBalancingWalkOps_le w
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hS]
  exact ⟨fun ⟨h1, _, h3, _⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, trivial, h3, hops⟩⟩

/-- Concrete non-vacuity witness matrix on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,4$ with columns
$(3/5, 4/5)^{\mathsf{T}}$, $(4/5, -3/5)^{\mathsf{T}}$, $(-3/5, 4/5)^{\mathsf{T}}$, and
$(-4/5, -3/5)^{\mathsf{T}}$, each having Euclidean norm $1$ and $\ell_1$ norm $7/5 > 1$. -/
noncomputable def selfBalancingWalkWitnessMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  !![3 / 5, 4 / 5, -3 / 5, -4 / 5; 4 / 5, -3 / 5, 4 / 5, -3 / 5]

/-- Explicit definitional formula for `Discrepancy.selfBalancingWalkWitnessMatrix`. -/
lemma selfBalancingWalkWitnessMatrix_def :
    selfBalancingWalkWitnessMatrix =
      !![(3 / 5 : ℝ), 4 / 5, -3 / 5, -4 / 5; 4 / 5, -3 / 5, 4 / 5, -3 / 5] := rfl

/-- Pointwise evaluation formula for `Discrepancy.selfBalancingWalkWitnessMatrix`. -/
@[simp, grind =] lemma selfBalancingWalkWitnessMatrix_apply (i : Fin 2) (t : Fin 4) :
    selfBalancingWalkWitnessMatrix i t =
      (!![(3 / 5 : ℝ), 4 / 5, -3 / 5, -4 / 5; 4 / 5, -3 / 5, 4 / 5, -3 / 5]) i t := rfl

/-- The witness matrix `Discrepancy.selfBalancingWalkWitnessMatrix` is nonzero. -/
lemma selfBalancingWalkWitnessMatrix_ne_zero : selfBalancingWalkWitnessMatrix ≠ 0 := fun h ↦ by
  have h00 : selfBalancingWalkWitnessMatrix 0 0 = 0 := congr_fun (congr_fun h 0) 0; norm_num at h00

/-- Every column of `Discrepancy.selfBalancingWalkWitnessMatrix` has Euclidean norm squared at most
$1$. -/
lemma selfBalancingWalkWitnessMatrix_col_sq_le_one (t : Fin 4) :
    ∑ i : Fin 2, (selfBalancingWalkWitnessMatrix i t) ^ 2 ≤ 1 := by
  fin_cases t <;> norm_num [Fin.sum_univ_two]

/-- Non-vacuity instantiation of `Discrepancy.selfBalancingWalk_matrix_prob_ge` on
$\mathrm{Fin}\,2 \times \mathrm{Fin}\,4$. -/
theorem selfBalancingWalkWitnessMatrix_prob_ge :
    (99 / 100 : ℝ) ≤
      ((selfBalancingWalkPMF 2 4 (4 * Real.log (400 * 4 + 4))
          selfBalancingWalkWitnessMatrixᵀ).toOuterMeasure
        {v : Fin 4 → ℝ | IsSignVector v ∧
          ∀ i : Fin 2, |(selfBalancingWalkWitnessMatrix *ᵥ v) i| ≤
            4 * √(Real.log (400 * 2 + 4) * Real.log (400 * 4 + 4))}).toReal := by
  simpa using selfBalancingWalk_matrix_prob_ge selfBalancingWalkWitnessMatrix
    selfBalancingWalkWitnessMatrix_col_sq_le_one

end MatrixAndWitness

end Discrepancy
