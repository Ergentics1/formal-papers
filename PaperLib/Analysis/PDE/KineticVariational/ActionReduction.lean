module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbundled Jump-Sequence Action Calculus and Dynamic Programming on Normed Phase Space

Unbundled velocity-jump sequence calculus (`PDE.segDurSeq`, `PDE.endPosSeq`,
`PDE.strictJumpAction`, `PDE.rawJumpAction`, `PDE.seqHopfLax`), monotone partition compression
(`PDE.exists_collapse_monotone_seq`), velocity-minimum obstacle identities
(`PDE.seqHopfLax_le_add_norm_sq_div_two`, `PDE.ciInf_seqHopfLax_eq_zero_vel`), and the dynamic
programming principle (`PDE.seqHopfLax_dpp`) on arbitrary real normed spaces.

The finite-dimensional three-stage compact action reduction and simplex representation of
`PDE.seqHopfLax` are formalized in the companion module
`PaperLib.Analysis.PDE.KineticVariational.ThreeStageReduction`.
-/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace PDE

universe u

private lemma fin_sum_sub_telescoping {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (f k.succ - f k.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [← Fin.castSucc_succ]
    rw [ih (fun k ↦ f k.castSucc)]
    simp

private lemma fin_sum_split_at {n m N : ℕ} (h : n + m = N) (g : Fin N → ℝ) :
    ∑ k : Fin N, g k = (∑ i : Fin n, g ⟨i, by omega⟩) + ∑ j : Fin m, g ⟨n + j, by omega⟩ := by
  rw [← (finCongr h).sum_comp, Fin.sum_univ_add]
  rfl

private lemma fin_sum_split_vec {E : Type u} [AddCommMonoid E] {n m N : ℕ} (h : n + m = N)
    (g : Fin N → E) :
    ∑ k : Fin N, g k = (∑ i : Fin n, g ⟨i, by omega⟩) + ∑ j : Fin m, g ⟨n + j, by omega⟩ := by
  rw [← (finCongr h).sum_comp, Fin.sum_univ_add]
  rfl

private lemma strictMono_fin1_const (c : ℝ) : StrictMono (fun _ : Fin 1 ↦ c) := by
  intro i j hij
  rw [Fin.eq_zero i, Fin.eq_zero j] at hij
  exact absurd hij (lt_irrefl _)

/-- Segment duration `t_{k+1} - t_k` (with `t_{n+1} = T`) of a partition `t : Fin (n + 1) → ℝ`. -/
def segDurSeq (T : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  Fin.lastCases T (fun i : Fin n ↦ t i.succ) k - t k

/-- Definitional unfolding of `PDE.segDurSeq`. -/
theorem segDurSeq_def (T : ℝ) (n : ℕ) :
    segDurSeq T (n := n) =
      fun t k ↦ Fin.lastCases T (fun i : Fin n ↦ t i.succ) k - t k := by
  rfl

/-- Interior segment duration `segDurSeq T t k.castSucc = t k.succ - t k.castSucc`. -/
@[simp]
theorem segDurSeq_castSucc (T : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) (k : Fin n) :
    segDurSeq T t k.castSucc = t k.succ - t k.castSucc := by
  simp [segDurSeq]

/-- Terminal segment duration `segDurSeq T t (Fin.last n) = T - t (Fin.last n)`. -/
@[simp]
theorem segDurSeq_last (T : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) :
    segDurSeq T t (Fin.last n) = T - t (Fin.last n) := by
  simp [segDurSeq]

/-- Nonnegativity of `segDurSeq` for a monotone partition bounded above by `T`. -/
theorem segDurSeq_nonneg {T : ℝ} {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t)
    (hlast : t (Fin.last n) ≤ T) (k : Fin (n + 1)) :
    0 ≤ segDurSeq T t k := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [segDurSeq_last]
    exact sub_nonneg.mpr hlast
  · rw [segDurSeq_castSucc]
    exact sub_nonneg.mpr (ht (Fin.castSucc_le_succ i))

/-- Sum of segment durations of a partition starting at `0` equals `T`. -/
theorem sum_segDurSeq {T : ℝ} {n : ℕ} {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0) :
    ∑ k : Fin (n + 1), segDurSeq T t k = T := by
  rw [Fin.sum_univ_castSucc, segDurSeq_last]
  simp_rw [segDurSeq_castSucc]
  rw [fin_sum_sub_telescoping t, ht0]
  ring

/-- Terminal spatial position `y + ∑ k, segDurSeq T t k • w k` of a velocity sequence. -/
def endPosSeq {E : Type u} [AddCommGroup E] [Module ℝ E] (T : ℝ) (y : E) {n : ℕ}
    (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E) : E :=
  y + ∑ k : Fin (n + 1), segDurSeq T t k • w k

/-- Definitional unfolding of `PDE.endPosSeq`. -/
theorem endPosSeq_def {E : Type u} [AddCommGroup E] [Module ℝ E] (T : ℝ) (n : ℕ) :
    endPosSeq (E := E) T (n := n) =
      fun y t w ↦ y + ∑ k : Fin (n + 1), segDurSeq T t k • w k := by
  rfl

/-- Pointwise evaluation of `PDE.endPosSeq`. -/
@[simp]
theorem endPosSeq_apply {E : Type u} [AddCommGroup E] [Module ℝ E] (T : ℝ) (y : E) {n : ℕ}
    (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E) :
    endPosSeq T y t w = y + ∑ k : Fin (n + 1), segDurSeq T t k • w k :=
  rfl

/-- Kinetic action functional on an unbundled jump sequence `(t, w)`. -/
def strictJumpAction {E : Type u} [NormedAddCommGroup E] (T : ℝ) {n : ℕ}
    (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E) : ℝ :=
  1 / 2 * (∑ k : Fin n, ‖w k.succ‖ ^ 2) +
    ∑ k : Fin (n + 1), (if ‖w k‖ ≠ 0 then 1 else 0) * segDurSeq T t k

/-- Definitional unfolding of `PDE.strictJumpAction`. -/
theorem strictJumpAction_def {E : Type u} [NormedAddCommGroup E] (T : ℝ) (n : ℕ) :
    strictJumpAction (E := E) T (n := n) = fun t w ↦
      1 / 2 * (∑ k : Fin n, ‖w k.succ‖ ^ 2) +
        ∑ k : Fin (n + 1), (if ‖w k‖ ≠ 0 then 1 else 0) * segDurSeq T t k := by
  rfl

/-- Pointwise evaluation of `PDE.strictJumpAction`. -/
@[simp]
theorem strictJumpAction_apply {E : Type u} [NormedAddCommGroup E] (T : ℝ) {n : ℕ}
    (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E) :
    strictJumpAction T t w =
      1 / 2 * (∑ k : Fin n, ‖w k.succ‖ ^ 2) +
        ∑ k : Fin (n + 1), (if ‖w k‖ ≠ 0 then 1 else 0) * segDurSeq T t k :=
  rfl

/-- Nonnegativity of `strictJumpAction` on a monotone partition bounded by `T`. -/
theorem strictJumpAction_nonneg {E : Type u} [NormedAddCommGroup E] {T : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} (ht : Monotone t) (hlast : t (Fin.last n) ≤ T)
    (w : Fin (n + 1) → E) :
    0 ≤ strictJumpAction T t w := by
  rw [strictJumpAction]
  refine add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (segDurSeq_nonneg ht hlast k))
  split_ifs
  · norm_num
  · norm_num

/-- Relaxed action of a monotone partition allowing equal consecutive velocities. -/
def rawJumpAction {E : Type u} [NormedAddCommGroup E] (T : ℝ) {n : ℕ}
    (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E) : ℝ :=
  by
    classical
    exact 1 / 2 * (∑ k : Fin n, if w k.castSucc ≠ w k.succ then ‖w k.succ‖ ^ 2 else 0) +
      ∑ k : Fin (n + 1), (if ‖w k‖ ≠ 0 then 1 else 0) * segDurSeq T t k

/-- Definitional unfolding of `PDE.rawJumpAction`. -/
theorem rawJumpAction_def {E : Type u} [NormedAddCommGroup E] (T : ℝ) (n : ℕ) :
    rawJumpAction (E := E) T (n := n) = fun t w ↦ by
      classical
      exact 1 / 2 * (∑ k : Fin n, if w k.castSucc ≠ w k.succ then ‖w k.succ‖ ^ 2 else 0) +
        ∑ k : Fin (n + 1), (if ‖w k‖ ≠ 0 then 1 else 0) * segDurSeq T t k := by
  rfl

/-- Pointwise evaluation of `PDE.rawJumpAction`. -/
theorem rawJumpAction_apply {E : Type u} [NormedAddCommGroup E] (T : ℝ) {n : ℕ}
    (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E) :
    rawJumpAction T t w =
      (by
        classical
        exact 1 / 2 * (∑ k : Fin n, if w k.castSucc ≠ w k.succ then ‖w k.succ‖ ^ 2 else 0) +
          ∑ k : Fin (n + 1), (if ‖w k‖ ≠ 0 then 1 else 0) * segDurSeq T t k) :=
  rfl

/-- Unbundled kinetic Hopf–Lax value minimizing initial datum plus `strictJumpAction` over all
strictly increasing partitions with distinct consecutive velocities. -/
def seqHopfLax {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ_in : E → E → ℝ) (T : ℝ) (x v : E) : ℝ :=
  if 0 ≤ T then
    sInf { c : ℝ | ∃ (y : E) (n : ℕ) (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E),
      t 0 = 0 ∧ StrictMono t ∧ t (Fin.last n) ≤ T ∧
      (∀ k : Fin n, w k.castSucc ≠ w k.succ) ∧
      endPosSeq T y t w = x ∧ w (Fin.last n) = v ∧
      c = φ_in y (w 0) + strictJumpAction T t w }
  else
    φ_in x v

/-- Definitional unfolding of `PDE.seqHopfLax`. -/
theorem seqHopfLax_def {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ_in : E → E → ℝ) :
    seqHopfLax φ_in = fun T x v ↦
      if 0 ≤ T then
        sInf { c : ℝ | ∃ (y : E) (n : ℕ) (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E),
          t 0 = 0 ∧ StrictMono t ∧ t (Fin.last n) ≤ T ∧
          (∀ k : Fin n, w k.castSucc ≠ w k.succ) ∧
          endPosSeq T y t w = x ∧ w (Fin.last n) = v ∧
          c = φ_in y (w 0) + strictJumpAction T t w }
      else
        φ_in x v := by
  rfl

/-- Pointwise evaluation of `PDE.seqHopfLax`. -/
theorem seqHopfLax_apply {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ_in : E → E → ℝ) (T : ℝ) (x v : E) :
    seqHopfLax φ_in T x v =
      if 0 ≤ T then
        sInf { c : ℝ | ∃ (y : E) (n : ℕ) (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E),
          t 0 = 0 ∧ StrictMono t ∧ t (Fin.last n) ≤ T ∧
          (∀ k : Fin n, w k.castSucc ≠ w k.succ) ∧
          endPosSeq T y t w = x ∧ w (Fin.last n) = v ∧
          c = φ_in y (w 0) + strictJumpAction T t w }
      else
        φ_in x v :=
  rfl

private lemma ite_jump_norm_tri {E : Type u} [NormedAddCommGroup E] [DecidableEq E]
    (prev u z : E) :
    (if prev ≠ z then ‖z‖ ^ 2 / 2 else 0) ≤
      (if prev ≠ u then ‖u‖ ^ 2 / 2 else 0) + (if u ≠ z then ‖z‖ ^ 2 / 2 else 0) := by
  have ha : 0 ≤ (if prev ≠ u then ‖u‖ ^ 2 / 2 else (0 : ℝ)) := by
    split_ifs
    · positivity
    · exact le_rfl
  have hb : 0 ≤ (if u ≠ z then ‖z‖ ^ 2 / 2 else (0 : ℝ)) := by
    split_ifs
    · positivity
    · exact le_rfl
  by_cases h1 : prev = z
  · subst h1
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    linarith
  · by_cases h2 : u = z
    · subst h2
      simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte, not_true_eq_false, add_zero, le_rfl]
    · simp only [h1, h2, ne_eq, not_false_eq_true, ↓reduceIte]
      linarith

private lemma zero_jumps_seq_props {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {n : ℕ} (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E)
    (ht0 : t 0 = 0) (hN : n = 0) (y : E) :
    w 0 = w (Fin.last n) ∧
      endPosSeq T y t w = y + T • w (Fin.last n) ∧
      strictJumpAction T t w = (if ‖w (Fin.last n)‖ ≠ 0 then 1 else 0) * T := by
  subst hN
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  refine ⟨rfl, ?_, ?_⟩
  · rw [endPosSeq, Fin.sum_univ_one, h0, segDurSeq_last, ← h0, ht0, sub_zero]
  · rw [strictJumpAction, Finset.sum_eq_zero (fun k _ ↦ Fin.elim0 k), mul_zero, zero_add,
      Fin.sum_univ_one, h0, segDurSeq_last, ← h0, ht0, sub_zero]

private lemma numJumps_zero_of_nonpos_seq {T : ℝ} (hT : T ≤ 0) {n : ℕ}
    {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0) (hmono : StrictMono t) (hlast : t (Fin.last n) ≤ T) :
    n = 0 := by
  by_contra hne
  have hpos : (0 : Fin (n + 1)) < Fin.last n :=
    Fin.pos_iff_ne_zero.mpr (by simp [Fin.ext_iff, hne])
  have hlt : t 0 < t (Fin.last n) := hmono hpos
  linarith

/-- At `T = 0`, `seqHopfLax φ_in 0 x v = φ_in x v`. -/
theorem seqHopfLax_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ_in : E → E → ℝ) (x v : E) :
    seqHopfLax φ_in 0 x v = φ_in x v := by
  rw [seqHopfLax, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  suffices hset :
      { c : ℝ | ∃ (y : E) (n : ℕ) (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E),
        t 0 = 0 ∧ StrictMono t ∧ t (Fin.last n) ≤ 0 ∧
        (∀ k : Fin n, w k.castSucc ≠ w k.succ) ∧
        endPosSeq 0 y t w = x ∧ w (Fin.last n) = v ∧
        c = φ_in y (w 0) + strictJumpAction 0 t w } = {φ_in x v} by
    rw [hset, csInf_singleton]
  ext c
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, n, t, w, ht0, hmono, hlast, _, hx, hv, rfl⟩
    have hn : n = 0 := numJumps_zero_of_nonpos_seq le_rfl ht0 hmono hlast
    obtain ⟨hw0, hend, hact⟩ := zero_jumps_seq_props (T := 0) t w ht0 hn y
    rw [zero_smul, add_zero] at hend
    have hy : y = x := hend.symm.trans hx
    rw [hy, hw0, hv, hact, mul_zero, add_zero]
  · rintro rfl
    refine ⟨x, 0, fun _ ↦ 0, fun _ ↦ v, rfl, strictMono_fin1_const 0, le_rfl,
      fun k ↦ Fin.elim0 k, ?_, rfl, ?_⟩
    · rw [endPosSeq, Fin.sum_univ_one]
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0, segDurSeq_last, sub_self, zero_smul, add_zero]
    · rw [strictJumpAction, Finset.sum_eq_zero (fun k _ ↦ Fin.elim0 k), Fin.sum_univ_one]
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0, segDurSeq_last, sub_self]
      ring

private lemma norm_vel_sq_le_energy {E : Type u} [NormedAddCommGroup E] {n : ℕ}
    (w : Fin (n + 1) → E) (k : Fin (n + 1)) :
    ‖w k‖ ^ 2 ≤ ‖w 0‖ ^ 2 + ∑ j : Fin n, ‖w j.succ‖ ^ 2 := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · linarith [Finset.sum_nonneg (s := Finset.univ) fun (i : Fin n) _ ↦ sq_nonneg ‖w i.succ‖]
  · have hle := Finset.single_le_sum (fun (i : Fin n) _ ↦ sq_nonneg ‖w i.succ‖) (Finset.mem_univ j)
    linarith [sq_nonneg ‖w 0‖]

private lemma seq_energy_lower_bound {E : Type u} [NormedAddCommGroup E]
    {φ_in : E → E → ℝ} {M T : ℝ}
    (hφ : ∀ x v : E, |φ_in x v - ‖v‖ ^ 2 / 2| ≤ M)
    {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t) (hlast : t (Fin.last n) ≤ T)
    (y : E) (w : Fin (n + 1) → E) :
    -M + (‖w 0‖ ^ 2 + ∑ j : Fin n, ‖w j.succ‖ ^ 2) / 2 ≤
      φ_in y (w 0) + strictJumpAction T t w := by
  have h0 := (abs_le.mp (hφ y (w 0))).1
  have hrun : 0 ≤ ∑ k : Fin (n + 1), (if ‖w k‖ ≠ 0 then (1 : ℝ) else 0) * segDurSeq T t k := by
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (segDurSeq_nonneg ht hlast k)
    split_ifs
    · norm_num
    · norm_num
  rw [strictJumpAction]
  linarith

/-- Coercivity bound on every segment velocity of an unbundled jump sequence. -/
theorem norm_vel_le_of_strictJumpAction_le {E : Type u} [NormedAddCommGroup E]
    {φ_in : E → E → ℝ} {M T : ℝ} {v : E}
    (hφ : ∀ x z : E, |φ_in x z - ‖z‖ ^ 2 / 2| ≤ M)
    {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t) (hlast : t (Fin.last n) ≤ T)
    {y : E} {w : Fin (n + 1) → E}
    (hbound : φ_in y (w 0) + strictJumpAction T t w ≤ M + ‖v‖ ^ 2 / 2 + 1)
    (k : Fin (n + 1)) :
    ‖w k‖ ≤ Real.sqrt (4 * M + ‖v‖ ^ 2 + 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (w k))]
  exact Real.sqrt_le_sqrt
    (by linarith [seq_energy_lower_bound hφ ht hlast y w, norm_vel_sq_le_energy w k])

/-- Admissible cost set for `seqHopfLax` is nonempty for `0 ≤ T`. -/
theorem seqHopfLax_set_nonempty {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (φ_in : E → E → ℝ) (x v : E) :
    { c : ℝ | ∃ (y : E) (n : ℕ) (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E),
      t 0 = 0 ∧ StrictMono t ∧ t (Fin.last n) ≤ T ∧
      (∀ k : Fin n, w k.castSucc ≠ w k.succ) ∧
      endPosSeq T y t w = x ∧ w (Fin.last n) = v ∧
      c = φ_in y (w 0) + strictJumpAction T t w }.Nonempty := by
  refine ⟨_, x - T • v, 0, fun _ ↦ 0, fun _ ↦ v, rfl, strictMono_fin1_const 0, hT,
    fun k ↦ Fin.elim0 k, ?_, rfl, rfl⟩
  rw [endPosSeq, Fin.sum_univ_one]
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  rw [h0, segDurSeq_last, sub_zero, sub_add_cancel]

/-- Admissible cost set for `seqHopfLax` is bounded below under quadratic initial bounds. -/
theorem seqHopfLax_set_bddBelow {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} {M : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (T : ℝ) (x v : E) :
    BddBelow { c : ℝ | ∃ (y : E) (n : ℕ) (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E),
      t 0 = 0 ∧ StrictMono t ∧ t (Fin.last n) ≤ T ∧
      (∀ k : Fin n, w k.castSucc ≠ w k.succ) ∧
      endPosSeq T y t w = x ∧ w (Fin.last n) = v ∧
      c = φ_in y (w 0) + strictJumpAction T t w } := by
  refine ⟨-M + ‖v‖ ^ 2 / 2, ?_⟩
  rintro _ ⟨y, n, t, w, _, hmono, hlast, _, _, hv, rfl⟩
  have he := seq_energy_lower_bound hφ hmono.monotone hlast y w
  have hk := norm_vel_sq_le_energy w (Fin.last n)
  rw [hv] at hk
  linarith

/-- Upper bound on `seqHopfLax` from any valid strict jump sequence. -/
theorem seqHopfLax_le_of_seq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} {M T : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    {y x v : E} {n : ℕ} {t : Fin (n + 1) → ℝ} {w : Fin (n + 1) → E}
    (ht0 : t 0 = 0) (hmono : StrictMono t) (hlast : t (Fin.last n) ≤ T)
    (hw : ∀ k : Fin n, w k.castSucc ≠ w k.succ)
    (hx : endPosSeq T y t w = x) (hv : w (Fin.last n) = v) :
    seqHopfLax φ_in T x v ≤ φ_in y (w 0) + strictJumpAction T t w := by
  have hT : 0 ≤ T := by
    have h0 : t 0 ≤ t (Fin.last n) := hmono.monotone (Fin.zero_le _)
    linarith
  rw [seqHopfLax, ite_eq_left_iff.mpr fun h ↦ absurd hT h]
  exact csInf_le (seqHopfLax_set_bddBelow hφ T x v) ⟨y, n, t, w, ht0, hmono, hlast, hw, hx, hv, rfl⟩

/-- Uniform quadratic perturbation bound for `seqHopfLax`. -/
theorem abs_seqHopfLax_sub_norm_sq_div_two_le {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ_in : E → E → ℝ} {M : ℝ}
    (hbdd : ∀ y w : E, |φ_in y w - ‖w‖ ^ 2 / 2| ≤ M) (T : ℝ) (x v : E) :
    |seqHopfLax φ_in T x v - ‖v‖ ^ 2 / 2| ≤ M := by
  by_cases hT : 0 ≤ T
  · have hlo : ‖v‖ ^ 2 / 2 - M ≤ seqHopfLax φ_in T x v := by
      rw [seqHopfLax, ite_eq_left_iff.mpr fun h ↦ absurd hT h]
      refine le_csInf (seqHopfLax_set_nonempty hT φ_in x v) ?_
      rintro _ ⟨y, n, t, w, _, hmono, hlast, _, _, hv, rfl⟩
      have he := seq_energy_lower_bound hbdd hmono.monotone hlast y w
      have hk := norm_vel_sq_le_energy w (Fin.last n)
      rw [hv] at hk
      linarith
    have hhi : seqHopfLax φ_in T x v ≤ ‖v‖ ^ 2 / 2 + M := by
      rcases eq_or_lt_of_le hT with rfl | hTpos
      · rw [seqHopfLax_zero]
        linarith [(abs_le.mp (hbdd x v)).2]
      · by_cases hv : v = 0
        · subst hv
          have hend0 : endPosSeq T x (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ (0 : E)) = x := by
            rw [endPosSeq, Fin.sum_univ_one]
            simp [segDurSeq]
          have hle := seqHopfLax_le_of_seq hbdd (y := x) (x := x) (v := 0) (n := 0)
            (t := fun _ ↦ 0) (w := fun _ ↦ 0) rfl (strictMono_fin1_const 0) hT
            (fun k ↦ Fin.elim0 k) hend0 rfl
          rw [strictJumpAction, Finset.sum_eq_zero (fun k _ ↦ Fin.elim0 k), Fin.sum_univ_one] at hle
          simp only [norm_zero, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, mul_zero,
            add_zero] at hle
          have h0 := (abs_le.mp (hbdd x 0)).2
          rw [norm_zero] at h0 ⊢
          linarith
        · let t1 : Fin 2 → ℝ := ![0, T]
          let w1 : Fin 2 → E := ![0, v]
          have hmono1 : StrictMono t1 := by
            intro i j hij
            fin_cases i
            · fin_cases j
              · exact absurd hij (lt_irrefl _)
              · exact hTpos
            · fin_cases j
              · exact absurd hij (not_lt.mpr (Fin.zero_le _))
              · exact absurd hij (lt_irrefl _)
          have hw1 : ∀ k : Fin 1, w1 k.castSucc ≠ w1 k.succ := by
            intro k
            fin_cases k
            exact Ne.symm hv
          have hend1 : endPosSeq T x t1 w1 = x := by
            rw [endPosSeq, Fin.sum_univ_two]
            have hl : (1 : Fin 2) = Fin.last 1 := rfl
            rw [hl, segDurSeq_last]
            simp [t1, w1, Fin.last]
          have hle := seqHopfLax_le_of_seq (T := T) hbdd (y := x) (x := x) (v := v) (n := 1)
            (t := t1) (w := w1) rfl hmono1 le_rfl hw1 hend1 rfl
          have hact1 : strictJumpAction T t1 w1 = ‖v‖ ^ 2 / 2 := by
            have hl : (1 : Fin 2) = Fin.last 1 := rfl
            have ht1_l : t1 (Fin.last 1) = T := rfl
            have hw1_0 : w1 0 = 0 := rfl
            have hw1_1 : w1 (Fin.succ 0) = v := rfl
            rw [strictJumpAction, Fin.sum_univ_one, Fin.sum_univ_two, hl, segDurSeq_last,
              ht1_l, sub_self, mul_zero, add_zero, hw1_0, hw1_1, norm_zero]
            simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, add_zero]
            ring
          have h0 := (abs_le.mp (hbdd x 0)).2
          rw [norm_zero] at h0
          change seqHopfLax φ_in T x v ≤ φ_in x 0 + strictJumpAction T t1 w1 at hle
          linarith
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · rw [seqHopfLax, ite_eq_right_iff.mpr fun h ↦ absurd h hT]
    exact hbdd x v

private lemma exists_cons_strict_seq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (d : ℝ) (u : E) (hd : 0 ≤ d) {T' T : ℝ} (hsum : d + T' = T)
    (y : E) {n : ℕ} (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E)
    (ht0 : t 0 = 0) (hmono : StrictMono t) (hlast : t (Fin.last n) ≤ T')
    (hw : ∀ k : Fin n, w k.castSucc ≠ w k.succ) :
    ∃ (m : ℕ) (t' : Fin (m + 1) → ℝ) (w' : Fin (m + 1) → E),
      t' 0 = 0 ∧ StrictMono t' ∧ t' (Fin.last m) ≤ T ∧
      (∀ k : Fin m, w' k.castSucc ≠ w' k.succ) ∧
      endPosSeq T y t' w' = endPosSeq T' y t w + d • u ∧
      w' (Fin.last m) = w (Fin.last n) ∧
      (0 < d → w' 0 = u) ∧
      ∀ prev : E,
        (if prev ≠ w' 0 then ‖w' 0‖ ^ 2 / 2 else 0) + strictJumpAction T t' w' ≤
          (if prev ≠ u then ‖u‖ ^ 2 / 2 else 0) +
            (if ‖u‖ ≠ 0 then 1 else 0) * d +
            (if u ≠ w 0 then ‖w 0‖ ^ 2 / 2 else 0) +
            strictJumpAction T' t w := by
  by_cases hd0 : d = 0
  · have hTT : T = T' := by linarith
    subst hTT
    refine ⟨n, t, w, ht0, hmono, hlast, hw, ?_, rfl, fun hpos ↦ absurd hpos (by linarith), ?_⟩
    · rw [hd0, zero_smul, add_zero]
    · intro prev
      rw [hd0, mul_zero, add_zero]
      linarith [ite_jump_norm_tri prev u (w 0)]
  · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    have hT'_nn : 0 ≤ T' := by
      have h0 : t 0 ≤ t (Fin.last n) := hmono.monotone (Fin.zero_le _)
      linarith
    by_cases huw : u = w 0
    · let t' : Fin (n + 1) → ℝ := fun k ↦ if k.val = 0 then 0 else d + t k
      have ht'0 : t' 0 = 0 := by simp [t']
      have hmono' : StrictMono t' := by
        intro a b hab
        dsimp only [t']
        split_ifs with ha hb hb
        · exact absurd (Fin.ext (by omega)) hab.ne
        · have h0b : 0 ≤ t b := ht0 ▸ hmono.monotone (Fin.zero_le b)
          linarith
        · omega
        · linarith [hmono hab]
      have hlast' : t' (Fin.last n) ≤ T := by
        dsimp only [t']
        split_ifs
        · linarith
        · linarith
      have hseg0 : segDurSeq T t' 0 = d + segDurSeq T' t 0 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have hl : (0 : Fin 1) = Fin.last 0 := rfl
          have ht'0_l : t' (Fin.last 0) = 0 := rfl
          have ht0_l : t (Fin.last 0) = 0 := ht0
          rw [hl, segDurSeq_last, segDurSeq_last, ht'0_l, ht0_l]
          linarith
        · have hc : (0 : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc := rfl
          have hs1 : t' (⟨0, hn⟩ : Fin n).succ = d + t (⟨0, hn⟩ : Fin n).succ := rfl
          rw [hc, segDurSeq_castSucc, segDurSeq_castSucc, ← hc, ht'0, ht0, hs1]
          ring
      have hsegs : ∀ k : Fin n, segDurSeq T t' k.succ = segDurSeq T' t k.succ := by
        intro k
        rcases Fin.eq_castSucc_or_eq_last k.succ with ⟨i, hi⟩ | hl
        · rw [hi, segDurSeq_castSucc, segDurSeq_castSucc]
          have hne_cs : i.castSucc.val ≠ 0 := by
            have hv_eq : i.castSucc.val = k.val + 1 := by
              simpa using congrArg Fin.val hi.symm
            omega
          simp only [t', Fin.val_succ, Nat.succ_ne_zero, hne_cs, ↓reduceIte]
          ring
        · rw [hl, segDurSeq_last, segDurSeq_last]
          have hne_l : (Fin.last n).val ≠ 0 := by
            have hv_eq : (Fin.last n).val = k.val + 1 := by
              simpa using congrArg Fin.val hl.symm
            omega
          simp only [t', hne_l, ↓reduceIte]
          linarith
      have hpos_eq : endPosSeq T y t' w = endPosSeq T' y t w + d • u := by
        rw [endPosSeq, endPosSeq, Fin.sum_univ_succ, Fin.sum_univ_succ, hseg0]
        simp_rw [hsegs]
        rw [add_smul, ← huw]
        abel
      have hrun_eq :
          ∑ k : Fin (n + 1), (if ‖w k‖ ≠ 0 then (1 : ℝ) else 0) * segDurSeq T t' k =
            (if ‖u‖ ≠ 0 then 1 else 0) * d +
              ∑ k : Fin (n + 1), (if ‖w k‖ ≠ 0 then 1 else 0) * segDurSeq T' t k := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hseg0]
        simp_rw [hsegs]
        rw [← huw]
        ring
      refine ⟨n, t', w, ht'0, hmono', hlast', hw, hpos_eq, rfl, fun _ ↦ huw.symm, ?_⟩
      intro prev
      rw [strictJumpAction, strictJumpAction, hrun_eq, huw]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      linarith
    · let t' : Fin (n + 2) → ℝ := Fin.cons 0 (fun k ↦ d + t k)
      let w' : Fin (n + 2) → E := Fin.cons u w
      have ht'0 : t' 0 = 0 := by simp [t']
      have hmono' : StrictMono t' := by
        intro a b hab
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => exact absurd hab (lt_irrefl _)
          | succ b' =>
            simp only [t', Fin.cons_zero, Fin.cons_succ]
            have h0b : 0 ≤ t b' := ht0 ▸ hmono.monotone (Fin.zero_le b')
            linarith
        | succ a' =>
          cases b using Fin.cases with
          | zero => exact absurd hab (not_lt.mpr (Fin.zero_le _))
          | succ b' =>
            simp only [t', Fin.cons_succ]
            linarith [hmono (Fin.succ_lt_succ_iff.mp hab)]
      have hlast' : t' (Fin.last (n + 1)) ≤ T := by
        have hl : Fin.last (n + 1) = (Fin.last n).succ := rfl
        rw [hl]
        simp only [t', Fin.cons_succ]
        linarith
      have hw' : ∀ k : Fin (n + 1), w' k.castSucc ≠ w' k.succ := by
        intro k
        cases k using Fin.cases with
        | zero =>
          simp only [w', Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one]
          exact huw
        | succ j =>
          simp only [w', Fin.castSucc_succ, Fin.cons_succ]
          exact hw j
      have hseg0 : segDurSeq T t' 0 = d := by
        have hc : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
        rw [hc, segDurSeq_castSucc]
        simp [t', ht0]
      have hsegs : ∀ k : Fin (n + 1), segDurSeq T t' k.succ = segDurSeq T' t k := by
        intro k
        rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
        · have h1 : t' i.succ.succ = d + t i.succ := rfl
          have h2 : t' i.castSucc.succ = d + t i.castSucc := rfl
          rw [← Fin.castSucc_succ, segDurSeq_castSucc, segDurSeq_castSucc, Fin.castSucc_succ,
            h1, h2]
          ring
        · have hl : (Fin.last n).succ = Fin.last (n + 1) := rfl
          rw [hl, segDurSeq_last, segDurSeq_last]
          simp only [t', ← hl, Fin.cons_succ]
          linarith
      have hpos_eq : endPosSeq T y t' w' = endPosSeq T' y t w + d • u := by
        rw [endPosSeq, endPosSeq, Fin.sum_univ_succ, hseg0]
        simp_rw [hsegs]
        simp only [w', Fin.cons_zero, Fin.cons_succ]
        abel
      have hrun_eq :
          ∑ k : Fin (n + 2), (if ‖w' k‖ ≠ 0 then (1 : ℝ) else 0) * segDurSeq T t' k =
            (if ‖u‖ ≠ 0 then 1 else 0) * d +
              ∑ k : Fin (n + 1), (if ‖w k‖ ≠ 0 then 1 else 0) * segDurSeq T' t k := by
        rw [Fin.sum_univ_succ, hseg0]
        simp_rw [hsegs]
        simp only [w', Fin.cons_zero, Fin.cons_succ]
      have hsq_eq :
          ∑ k : Fin (n + 1), ‖w' k.succ‖ ^ 2 = ‖w 0‖ ^ 2 + ∑ k : Fin n, ‖w k.succ‖ ^ 2 := by
        rw [Fin.sum_univ_succ]
        simp only [w', Fin.cons_succ]
      have hend_vel : w' (Fin.last (n + 1)) = w (Fin.last n) := by
        have hl : Fin.last (n + 1) = (Fin.last n).succ := rfl
        rw [hl]
        simp [w']
      refine ⟨n + 1, t', w', ht'0, hmono', hlast', hw', hpos_eq, hend_vel, fun _ ↦ rfl, ?_⟩
      intro prev
      rw [strictJumpAction, strictJumpAction, hsq_eq, hrun_eq]
      change (if prev ≠ u then ‖u‖ ^ 2 / 2 else 0) + _ ≤ _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd huw h]
      linarith

private lemma exists_prepend_strict_seq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (y : E) (m : ℕ) :
    ∀ {T' U : ℝ} (d : Fin (m + 1) → ℝ) (vseq : Fin (m + 1) → E),
      (∀ k, 0 ≤ d k) → (∑ k, d k + T' = U) →
      ∀ {n₂ : ℕ} (t₂ : Fin (n₂ + 1) → ℝ) (w₂ : Fin (n₂ + 1) → E),
        t₂ 0 = 0 → StrictMono t₂ → t₂ (Fin.last n₂) ≤ T' →
        (∀ k : Fin n₂, w₂ k.castSucc ≠ w₂ k.succ) →
        ∃ (n : ℕ) (t' : Fin (n + 1) → ℝ) (w' : Fin (n + 1) → E),
          t' 0 = 0 ∧ StrictMono t' ∧ t' (Fin.last n) ≤ U ∧
          (∀ k : Fin n, w' k.castSucc ≠ w' k.succ) ∧
          endPosSeq U y t' w' =
            y + (∑ k : Fin (n₂ + 1), segDurSeq T' t₂ k • w₂ k) + ∑ k, d k • vseq k ∧
          w' (Fin.last n) = w₂ (Fin.last n₂) ∧
          (0 < d 0 → w' 0 = vseq 0) ∧
          ∀ prev : E,
            (if prev ≠ w' 0 then ‖w' 0‖ ^ 2 / 2 else 0) + strictJumpAction U t' w' ≤
              (if prev ≠ vseq 0 then ‖vseq 0‖ ^ 2 / 2 else 0) +
                1 / 2 * (∑ k : Fin m,
                  if vseq k.castSucc ≠ vseq k.succ then ‖vseq k.succ‖ ^ 2 else 0) +
                (∑ k, (if ‖vseq k‖ ≠ 0 then (1 : ℝ) else 0) * d k) +
                (if vseq (Fin.last m) ≠ w₂ 0 then ‖w₂ 0‖ ^ 2 / 2 else 0) +
                strictJumpAction T' t₂ w₂ := by
  induction m with
  | zero =>
    intro T' U d vseq hd hsum n₂ t₂ w₂ ht0 hmono hlast hw
    have hsum0 : d 0 + T' = U := by
      rw [Fin.sum_univ_one] at hsum
      exact hsum
    obtain ⟨n, t', w', ht'0, hmono', hlast', hw', hpos, hend, hinit, hact⟩ :=
      exists_cons_strict_seq (d 0) (vseq 0) (hd 0) hsum0 y t₂ w₂ ht0 hmono hlast hw
    refine ⟨n, t', w', ht'0, hmono', hlast', hw', ?_, hend, hinit, ?_⟩
    · rw [hpos, endPosSeq, Fin.sum_univ_one]
    · intro prev
      have h := hact prev
      rw [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, Fin.last_zero]
      linarith
  | succ m ih =>
    intro T' U d vseq hd hsum n₂ t₂ w₂ ht0 hmono hlast hw
    let U' : ℝ := (∑ k : Fin (m + 1), d k.succ) + T'
    obtain ⟨n₁, t₁, w₁, ht₁0, hmono₁, hlast₁, hw₁, hpos₁, hend₁, _, hact₁⟩ :=
      ih (fun k ↦ d k.succ) (fun k ↦ vseq k.succ)
        (fun k ↦ hd k.succ) rfl t₂ w₂ ht0 hmono hlast hw
    have hsum_top : d 0 + U' = U := by
      rw [Fin.sum_univ_succ] at hsum
      dsimp only [U']
      linarith
    obtain ⟨n, t', w', ht'0, hmono', hlast', hw', hpos, hend, hinit, hact⟩ :=
      exists_cons_strict_seq (d 0) (vseq 0) (hd 0) hsum_top y t₁ w₁ ht₁0 hmono₁ hlast₁ hw₁
    refine ⟨n, t', w', ht'0, hmono', hlast', hw', ?_, hend.trans hend₁, hinit, ?_⟩
    · have hd_sum :
          ∑ k : Fin (m + 2), d k • vseq k =
            d 0 • vseq 0 + ∑ k : Fin (m + 1), d k.succ • vseq k.succ :=
        Fin.sum_univ_succ _
      rw [hpos, hpos₁, hd_sum]
      abel
    · intro prev
      have h1 := hact prev
      have h2 := hact₁ (vseq 0)
      have hjmp :
          1 / 2 * (∑ k : Fin (m + 1),
              if vseq k.castSucc ≠ vseq k.succ then ‖vseq k.succ‖ ^ 2 else 0) =
            (if vseq 0 ≠ vseq (Fin.succ 0) then ‖vseq (Fin.succ 0)‖ ^ 2 / 2 else 0) +
              1 / 2 * ∑ k : Fin m,
                if vseq k.castSucc.succ ≠ vseq k.succ.succ then ‖vseq k.succ.succ‖ ^ 2 else 0 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.castSucc_zero, Fin.castSucc_succ]
        by_cases hv0 : vseq 0 = vseq (Fin.succ 0)
        · simp only [hv0, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        · simp only [hv0, ne_eq, not_false_eq_true, ↓reduceIte]
          ring
      have hrun :
          ∑ k : Fin (m + 2), (if ‖vseq k‖ ≠ 0 then (1 : ℝ) else 0) * d k =
            (if ‖vseq 0‖ ≠ 0 then 1 else 0) * d 0 +
              ∑ k : Fin (m + 1), (if ‖vseq k.succ‖ ≠ 0 then 1 else 0) * d k.succ := by
        rw [Fin.sum_univ_succ]
      rw [hjmp, hrun, ← Fin.succ_last]
      linarith

/-- Collapsing any monotone partition `0 = t 0 ≤ … ≤ t m ≤ T` yields a valid strict jump sequence
preserving `endPosSeq` and terminal velocity with `strictJumpAction ≤ rawJumpAction`. -/
theorem exists_collapse_monotone_seq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (y : E) {m : ℕ} (t : Fin (m + 1) → ℝ) (w : Fin (m + 1) → E)
    (ht0 : t 0 = 0) (hmono : Monotone t) (hlast : t (Fin.last m) ≤ T) :
    ∃ (n : ℕ) (t' : Fin (n + 1) → ℝ) (w' : Fin (n + 1) → E),
      t' 0 = 0 ∧ StrictMono t' ∧ t' (Fin.last n) ≤ T ∧
      (∀ k : Fin n, w' k.castSucc ≠ w' k.succ) ∧
      endPosSeq T y t' w' = endPosSeq T y t w ∧
      w' (Fin.last n) = w (Fin.last m) ∧
      (0 < segDurSeq T t 0 → w' 0 = w 0) ∧
      strictJumpAction T t' w' ≤ rawJumpAction T t w := by
  classical
  have hsum : (∑ k : Fin (m + 1), segDurSeq T t k) + 0 = T := by
    rw [sum_segDurSeq ht0, add_zero]
  obtain ⟨n, t', w', ht'0, hmono', hlast', hw', hpos, hend, hinit, hact⟩ :=
    exists_prepend_strict_seq y m (segDurSeq T t) w (segDurSeq_nonneg hmono hlast) hsum
      (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ w (Fin.last m)) rfl (strictMono_fin1_const 0) le_rfl
      (fun k ↦ Fin.elim0 k)
  refine ⟨n, t', w', ht'0, hmono', hlast', hw', ?_, hend, hinit, ?_⟩
  · rw [hpos, Fin.sum_univ_one]
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0, segDurSeq_last, sub_self, zero_smul, add_zero, endPosSeq]
  · have h := hact (w 0)
    have hact0 : strictJumpAction 0 (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ w (Fin.last m)) = 0 := by
      rw [strictJumpAction, Finset.sum_eq_zero (fun k _ ↦ Fin.elim0 k), Fin.sum_univ_one]
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0, segDurSeq_last, sub_self, mul_zero, mul_zero, add_zero]
    rw [hact0] at h
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, add_zero] at h
    have hnn : 0 ≤ (if w 0 ≠ w' 0 then ‖w' 0‖ ^ 2 / 2 else 0) := by
      split_ifs
      · positivity
      · exact le_rfl
    have hraw : rawJumpAction T t w =
        1 / 2 * (∑ k : Fin m, if w k.castSucc ≠ w k.succ then ‖w k.succ‖ ^ 2 else 0) +
          ∑ k : Fin (m + 1), (if ‖w k‖ ≠ 0 then 1 else 0) * segDurSeq T t k := by
      rw [rawJumpAction]
    rw [hraw]
    linarith

/-- Instantaneous velocity-jump obstacle inequality at any positive horizon `0 < T`. -/
theorem seqHopfLax_le_add_norm_sq_div_two {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} {M T : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (hT : 0 < T) (x v z : E) :
    seqHopfLax φ_in T x v ≤ seqHopfLax φ_in T x z + ‖v‖ ^ 2 / 2 := by
  classical
  rw [← sub_le_iff_le_add]
  conv_rhs => rw [seqHopfLax, ite_eq_left_iff.mpr fun h ↦ absurd hT.le h]
  refine le_csInf (seqHopfLax_set_nonempty hT.le φ_in x z) ?_
  rintro _ ⟨y, n, t, w, ht0, hmono, hlast, hw, hx, _, rfl⟩
  rw [sub_le_iff_le_add]
  let t_ext : Fin (n + 2) → ℝ := Fin.snoc t T
  let w_ext : Fin (n + 2) → E := Fin.snoc w v
  have ht_ext0 : t_ext 0 = 0 := by
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [h0]
    simp [t_ext, ht0]
  have hmono_ext : Monotone t_ext := by
    intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · simp only [t_ext, Fin.snoc_castSucc]
        exact hmono.monotone (Fin.castSucc_le_castSucc_iff.mp hij)
      · simp only [t_ext, Fin.snoc_castSucc, Fin.snoc_last]
        exact (hmono.monotone (Fin.le_last i')).trans hlast
    · have hj : j = Fin.last (n + 1) := le_antisymm (Fin.le_last j) hij
      rw [hj]
  have hlast_ext : t_ext (Fin.last (n + 1)) ≤ T := by
    simp [t_ext]
  have hseg_cast : ∀ k : Fin (n + 1), segDurSeq T t_ext k.castSucc = segDurSeq T t k := by
    intro k
    rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
    · rw [segDurSeq_castSucc, segDurSeq_castSucc]
      simp [t_ext, ← Fin.castSucc_succ]
    · rw [segDurSeq_castSucc, segDurSeq_last, Fin.succ_last]
      simp [t_ext]
  have hseg_last : segDurSeq T t_ext (Fin.last (n + 1)) = 0 := by
    rw [segDurSeq_last]
    simp [t_ext]
  have hdur0_pos : 0 < segDurSeq T t_ext 0 := by
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [h0, hseg_cast 0]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hl : (0 : Fin 1) = Fin.last 0 := rfl
      rw [hl, segDurSeq_last, ← hl, ht0, sub_zero]
      exact hT
    · have hc : (0 : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc := rfl
      rw [hc, segDurSeq_castSucc, ← hc, ht0, sub_zero]
      exact ht0 ▸ hmono (Fin.succ_pos ⟨0, hn⟩)
  obtain ⟨m, t', w', ht'0, hmono', hlast', hw', hpos', hend', hinit', hact'⟩ :=
    exists_collapse_monotone_seq y t_ext w_ext ht_ext0 hmono_ext hlast_ext
  have hend_pos : endPosSeq T y t' w' = x := by
    rw [hpos', endPosSeq, Fin.sum_univ_castSucc, hseg_last, zero_smul, add_zero]
    have hsum_eq :
        ∑ i : Fin (n + 1), segDurSeq T t_ext i.castSucc • w_ext i.castSucc =
          ∑ i : Fin (n + 1), segDurSeq T t i • w i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hseg_cast]
      simp [w_ext]
    rw [hsum_eq, ← endPosSeq, hx]
  have hend_vel : w' (Fin.last m) = v := by
    rw [hend']
    simp [w_ext]
  have hinit_vel : w' 0 = w 0 := by
    rw [hinit' hdur0_pos]
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [h0]
    simp [w_ext]
  have hraw_le : rawJumpAction T t_ext w_ext ≤ strictJumpAction T t w + ‖v‖ ^ 2 / 2 := by
    rw [rawJumpAction, strictJumpAction]
    have hj_split :
        ∑ k : Fin (n + 1),
          (if w_ext k.castSucc ≠ w_ext k.succ then ‖w_ext k.succ‖ ^ 2 else 0) =
          (∑ i : Fin n,
            if w_ext i.castSucc.castSucc ≠ w_ext i.castSucc.succ then
              ‖w_ext i.castSucc.succ‖ ^ 2 else 0) +
          (if w_ext (Fin.last n).castSucc ≠ w_ext (Fin.last n).succ then
            ‖w_ext (Fin.last n).succ‖ ^ 2 else 0) :=
      Fin.sum_univ_castSucc _
    have hr_split :
        ∑ k : Fin (n + 2),
          (if ‖w_ext k‖ ≠ 0 then (1 : ℝ) else 0) * segDurSeq T t_ext k =
          (∑ i : Fin (n + 1),
            (if ‖w_ext i.castSucc‖ ≠ 0 then (1 : ℝ) else 0) * segDurSeq T t_ext i.castSucc) +
          (if ‖w_ext (Fin.last (n + 1))‖ ≠ 0 then (1 : ℝ) else 0) *
            segDurSeq T t_ext (Fin.last (n + 1)) :=
      Fin.sum_univ_castSucc _
    rw [hj_split, hr_split, hseg_last, mul_zero, add_zero]
    have h1 :
        ∑ i : Fin n,
          (if w_ext i.castSucc.castSucc ≠ w_ext i.castSucc.succ then
            ‖w_ext i.castSucc.succ‖ ^ 2 else 0) =
          ∑ i : Fin n, ‖w i.succ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc1 : w_ext i.castSucc.castSucc = w i.castSucc := by simp [w_ext]
      have hc2 : w_ext i.castSucc.succ = w i.succ := by
        simp [w_ext, ← Fin.castSucc_succ]
      rw [hc1, hc2, ite_eq_left_iff.mpr fun h ↦ absurd (hw i) h]
    have h2 :
        (if w_ext (Fin.last n).castSucc ≠ w_ext (Fin.last n).succ then
          ‖w_ext (Fin.last n).succ‖ ^ 2 else 0) ≤ ‖v‖ ^ 2 := by
      have hs : (Fin.last n).succ = Fin.last (n + 1) := rfl
      rw [hs]
      simp only [w_ext, Fin.snoc_last]
      split_ifs
      · exact le_rfl
      · positivity
    have h3 :
        ∑ i : Fin (n + 1), (if ‖w_ext i.castSucc‖ ≠ 0 then (1 : ℝ) else 0) *
            segDurSeq T t_ext i.castSucc =
          ∑ i : Fin (n + 1), (if ‖w i‖ ≠ 0 then 1 else 0) * segDurSeq T t i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hseg_cast]
      simp [w_ext]
    rw [h1, h3]
    linarith
  have hle := seqHopfLax_le_of_seq hφ ht'0 hmono' hlast' hw' hend_pos hend_vel
  rw [hinit_vel] at hle
  linarith

/-- Zero velocity minimizes `w ↦ seqHopfLax φ_in T x w` for every `0 < T`. -/
theorem seqHopfLax_zero_vel_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} {M T : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (hT : 0 < T) (x z : E) :
    seqHopfLax φ_in T x 0 ≤ seqHopfLax φ_in T x z := by
  simpa using seqHopfLax_le_add_norm_sq_div_two hφ hT x 0 z

/-- For `0 < T`, `⨅ z, seqHopfLax φ_in T x z` equals `seqHopfLax φ_in T x 0`. -/
theorem ciInf_seqHopfLax_eq_zero_vel {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} {M T : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (hT : 0 < T) (x : E) :
    (⨅ z : E, seqHopfLax φ_in T x z) = seqHopfLax φ_in T x 0 := by
  have hbdd : BddBelow (Set.range fun z : E ↦ seqHopfLax φ_in T x z) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hb := (abs_le.mp (abs_seqHopfLax_sub_norm_sq_div_two_le hφ T x z)).1
    linarith [sq_nonneg ‖z‖]
  exact le_antisymm (ciInf_le hbdd 0) (le_ciInf fun z ↦ seqHopfLax_zero_vel_le hφ hT x z)

private lemma exists_split_strict_seq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (y : E) {n : ℕ}
    (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E)
    (ht0 : t 0 = 0) (hmono : StrictMono t) (hlast : t (Fin.last n) ≤ s + h)
    (hw : ∀ k : Fin n, w k.castSucc ≠ w k.succ) :
    ∃ (n₁ n₂ : ℕ) (t₁ : Fin (n₁ + 1) → ℝ) (w₁ : Fin (n₁ + 1) → E)
      (t₂ : Fin (n₂ + 1) → ℝ) (w₂ : Fin (n₂ + 1) → E),
      t₁ 0 = 0 ∧ StrictMono t₁ ∧ t₁ (Fin.last n₁) ≤ s ∧
      (∀ k : Fin n₁, w₁ k.castSucc ≠ w₁ k.succ) ∧
      t₂ 0 = 0 ∧ StrictMono t₂ ∧ t₂ (Fin.last n₂) ≤ h ∧
      (∀ k : Fin n₂, w₂ k.castSucc ≠ w₂ k.succ) ∧
      w₁ 0 = w 0 ∧ w₁ (Fin.last n₁) = w₂ 0 ∧ w₂ (Fin.last n₂) = w (Fin.last n) ∧
      endPosSeq h (endPosSeq s y t₁ w₁) t₂ w₂ = endPosSeq (s + h) y t w ∧
      strictJumpAction s t₁ w₁ + strictJumpAction h t₂ w₂ ≤ strictJumpAction (s + h) t w := by
  classical
  let S := Finset.univ.filter fun k : Fin (n + 1) ↦ t k ≤ s
  have h0S : (0 : Fin (n + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0 ▸ hs.le⟩
  obtain ⟨k₀, hk₀_def⟩ : ∃ k₀ : Fin (n + 1), k₀ = S.max' ⟨0, h0S⟩ := ⟨_, rfl⟩
  have hk₀_le : t k₀ ≤ s := hk₀_def ▸ (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
  have hgt_s : ∀ j, k₀ < j → s < t j := fun j hj ↦ not_le.mp fun hle ↦
    (not_le_of_gt hj) (hk₀_def ▸ S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
  obtain ⟨n₁, hn₁_def⟩ : ∃ n₁ : ℕ, n₁ = k₀.val := ⟨_, rfl⟩
  have hn₁_le_n : n₁ ≤ n := hn₁_def ▸ Nat.lt_succ_iff.mp k₀.isLt
  obtain ⟨n₂, hn₂_def⟩ : ∃ n₂ : ℕ, n₂ = n - n₁ := ⟨_, rfl⟩
  have hnm : n₁ + n₂ = n := hn₂_def ▸ Nat.add_sub_of_le hn₁_le_n
  let t₁ : Fin (n₁ + 1) → ℝ := fun i ↦ t ⟨i.val, by omega⟩
  let w₁ : Fin (n₁ + 1) → E := fun i ↦ w ⟨i.val, by omega⟩
  let t₂ : Fin (n₂ + 1) → ℝ := fun j ↦ if j.val = 0 then 0 else t ⟨n₁ + j.val, by omega⟩ - s
  let w₂ : Fin (n₂ + 1) → E := fun j ↦ w ⟨n₁ + j.val, by omega⟩
  have ht₁0 : t₁ 0 = 0 := ht0
  have hmono₁ : StrictMono t₁ := fun _ _ hab ↦ hmono (Fin.lt_def.mpr hab)
  have hk₀_idx : (⟨n₁, by omega⟩ : Fin (n + 1)) = k₀ := Fin.ext hn₁_def
  have hlast₁ : t₁ (Fin.last n₁) ≤ s := by
    dsimp only [t₁, Fin.val_last]
    rw [hk₀_idx]
    exact hk₀_le
  have hw₁ : ∀ k : Fin n₁, w₁ k.castSucc ≠ w₁ k.succ := fun k ↦ hw ⟨k.val, by omega⟩
  have ht₂0 : t₂ 0 = 0 := by simp [t₂]
  have hmono₂ : StrictMono t₂ := by
    intro a b hab
    dsimp only [t₂]
    split_ifs with ha hb hb
    · exact absurd (Fin.ext (by omega)) hab.ne
    · have hklt : k₀ < ⟨n₁ + b.val, by omega⟩ := by
        rw [Fin.lt_def]
        dsimp only
        omega
      exact sub_pos.mpr (hgt_s _ hklt)
    · omega
    · have hab' : (⟨n₁ + a.val, by omega⟩ : Fin (n + 1)) < ⟨n₁ + b.val, by omega⟩ := by
        rw [Fin.lt_def]
        have hlt : a.val < b.val := hab
        dsimp only
        omega
      exact sub_lt_sub_right (hmono hab') s
  have hlast₂ : t₂ (Fin.last n₂) ≤ h := by
    dsimp only [t₂]
    split_ifs
    · exact hh.le
    · have hl_eq : (⟨n₁ + (Fin.last n₂).val, by omega⟩ : Fin (n + 1)) = Fin.last n :=
        Fin.ext (by simp [hnm])
      rw [hl_eq]
      linarith
  have hw₂ : ∀ j : Fin n₂, w₂ j.castSucc ≠ w₂ j.succ := fun j ↦ hw ⟨n₁ + j.val, by omega⟩
  have hs1 : ∀ i : Fin n₁, segDurSeq s t₁ i.castSucc = segDurSeq (s + h) t ⟨i.val, by omega⟩ := by
    intro i
    have hcs : (⟨i.val, by omega⟩ : Fin (n + 1)) = (⟨i.val, by omega⟩ : Fin n).castSucc := rfl
    rw [segDurSeq_castSucc, hcs, segDurSeq_castSucc]
    rfl
  have hsm : segDurSeq s t₁ (Fin.last n₁) + segDurSeq h t₂ 0 = segDurSeq (s + h) t k₀ := by
    rw [segDurSeq_last]
    have hk₀_eq : t₁ (Fin.last n₁) = t k₀ := congrArg t hk₀_idx
    rw [hk₀_eq]
    rcases Nat.eq_zero_or_pos n₂ with hn₂0 | hn₂_pos
    · have hl0 : (0 : Fin (n₂ + 1)) = Fin.last n₂ := Fin.ext (by simp [hn₂0])
      have hk₀_last : k₀ = Fin.last n := by
        ext
        dsimp only [Fin.val_last]
        omega
      rw [hl0, segDurSeq_last, ← hl0, ht₂0, hk₀_last, segDurSeq_last]
      ring
    · have hc0 : (0 : Fin (n₂ + 1)) = (⟨0, hn₂_pos⟩ : Fin n₂).castSucc := rfl
      have hk₀_lt : k₀.val < n := by omega
      have hk₀_cs : k₀ = (⟨k₀.val, hk₀_lt⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hc0, segDurSeq_castSucc, hk₀_cs, segDurSeq_castSucc]
      simp only [t₂, Fin.val_succ, zero_add, one_ne_zero, ↓reduceIte, ← hc0, ht₂0, sub_zero]
      have hidx : (⟨n₁ + 1, by omega⟩ : Fin (n + 1)) = (⟨k₀.val, hk₀_lt⟩ : Fin n).succ := by
        ext
        dsimp only [Fin.val_succ]
        omega
      rw [hidx]
      ring
  have hs2 : ∀ j : Fin n₂,
      segDurSeq h t₂ j.succ = segDurSeq (s + h) t ⟨n₁ + (j.val + 1), by omega⟩ := by
    have ht₂_ne : ∀ k : Fin (n₂ + 1), k.val ≠ 0 → t₂ k = t ⟨n₁ + k.val, by omega⟩ - s :=
      fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
    intro j
    rcases Fin.eq_castSucc_or_eq_last j.succ with ⟨r, hr⟩ | hl
    · have hr_val : r.val = j.val + 1 := by simpa using congrArg Fin.val hr.symm
      have hlt_n : n₁ + (j.val + 1) < n := by
        have hr_lt : r.val < n₂ := r.isLt
        omega
      have hcs : (⟨n₁ + (j.val + 1), by omega⟩ : Fin (n + 1)) =
          (⟨n₁ + (j.val + 1), hlt_n⟩ : Fin n).castSucc := rfl
      have hne0 : r.castSucc.val ≠ 0 := by
        dsimp only [Fin.val_castSucc]
        omega
      have hi1 : (⟨n₁ + r.succ.val, by omega⟩ : Fin (n + 1)) =
          (⟨n₁ + (j.val + 1), hlt_n⟩ : Fin n).succ := by
        ext
        dsimp only [Fin.val_succ]
        omega
      have hi0 : (⟨n₁ + r.castSucc.val, by omega⟩ : Fin (n + 1)) =
          (⟨n₁ + (j.val + 1), hlt_n⟩ : Fin n).castSucc := by
        ext
        dsimp only [Fin.val_castSucc]
        omega
      rw [hr, segDurSeq_castSucc, hcs, segDurSeq_castSucc,
        ht₂_ne r.succ (Nat.succ_ne_zero _), ht₂_ne r.castSucc hne0, hi1, hi0]
      ring
    · have hj_eq : j.val + 1 = n₂ := by simpa using congrArg Fin.val hl
      have hl_n : (⟨n₁ + (j.val + 1), by omega⟩ : Fin (n + 1)) = Fin.last n := by
        ext
        dsimp only [Fin.val_last]
        omega
      have hl_l : (⟨n₁ + (Fin.last n₂).val, by omega⟩ : Fin (n + 1)) = Fin.last n := by
        ext
        dsimp only [Fin.val_last]
        omega
      have hne_l : (Fin.last n₂).val ≠ 0 := by
        dsimp only [Fin.val_last]
        omega
      rw [hl, segDurSeq_last, hl_n, segDurSeq_last, ht₂_ne (Fin.last n₂) hne_l, hl_l]
      ring
  have hsplit_vec :
      (∑ i : Fin (n₁ + 1), segDurSeq s t₁ i • w₁ i) +
        (∑ j : Fin (n₂ + 1), segDurSeq h t₂ j • w₂ j) =
        ∑ k : Fin (n + 1), segDurSeq (s + h) t k • w k := by
    rw [fin_sum_split_vec (by omega : n₁ + (n₂ + 1) = n + 1), Fin.sum_univ_castSucc,
      Fin.sum_univ_succ (n := n₂), Fin.sum_univ_succ (n := n₂)]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    have H1 :
        ∑ i : Fin n₁, segDurSeq s t₁ i.castSucc • w₁ i.castSucc =
          ∑ i : Fin n₁, segDurSeq (s + h) t ⟨i.val, by omega⟩ • w ⟨i.val, by omega⟩ :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hs1]
        rfl
    have H2 :
        ∑ j : Fin n₂, segDurSeq h t₂ j.succ • w₂ j.succ =
          ∑ j : Fin n₂,
            segDurSeq (s + h) t ⟨n₁ + (j.val + 1), by omega⟩ • w ⟨n₁ + (j.val + 1), by omega⟩ :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [hs2]
        rfl
    have hv_k0_1 : w₁ (Fin.last n₁) = w k₀ := congrArg w hk₀_idx
    have hv_k0_2 : w₂ 0 = w k₀ := congrArg w (Fin.ext (by simp [hn₁_def]))
    rw [H1, H2, hv_k0_1, hv_k0_2, hk₀_idx, ← hsm, add_smul]
    abel
  have hsplit_real : ∀ f : E → ℝ,
      (∑ i : Fin (n₁ + 1), f (w₁ i) * segDurSeq s t₁ i) +
        (∑ j : Fin (n₂ + 1), f (w₂ j) * segDurSeq h t₂ j) =
        ∑ k : Fin (n + 1), f (w k) * segDurSeq (s + h) t k := by
    intro f
    rw [fin_sum_split_at (by omega : n₁ + (n₂ + 1) = n + 1), Fin.sum_univ_castSucc,
      Fin.sum_univ_succ (n := n₂), Fin.sum_univ_succ (n := n₂)]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    have H1 :
        ∑ i : Fin n₁, f (w₁ i.castSucc) * segDurSeq s t₁ i.castSucc =
          ∑ i : Fin n₁, f (w ⟨i.val, by omega⟩) * segDurSeq (s + h) t ⟨i.val, by omega⟩ :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hs1]
        rfl
    have H2 :
        ∑ j : Fin n₂, f (w₂ j.succ) * segDurSeq h t₂ j.succ =
          ∑ j : Fin n₂,
            f (w ⟨n₁ + (j.val + 1), by omega⟩) *
              segDurSeq (s + h) t ⟨n₁ + (j.val + 1), by omega⟩ :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [hs2]
        rfl
    have hv_k0_1 : w₁ (Fin.last n₁) = w k₀ := congrArg w hk₀_idx
    have hv_k0_2 : w₂ 0 = w k₀ := congrArg w (Fin.ext (by simp [hn₁_def]))
    rw [H1, H2, hv_k0_1, hv_k0_2, hk₀_idx]
    linarith [congrArg (f (w k₀) * ·) hsm]
  have hsq :
      (∑ i : Fin n₁, ‖w₁ i.succ‖ ^ 2) + ∑ j : Fin n₂, ‖w₂ j.succ‖ ^ 2 =
        ∑ k : Fin n, ‖w k.succ‖ ^ 2 := by
    rw [fin_sum_split_at hnm (fun k ↦ ‖w k.succ‖ ^ 2)]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ ↦ ?_)
    dsimp only [w₂]
    congr 2
  refine ⟨n₁, n₂, t₁, w₁, t₂, w₂, ht₁0, hmono₁, hlast₁, hw₁, ht₂0, hmono₂, hlast₂, hw₂,
    rfl, (congrArg w hk₀_idx).trans (congrArg w (Fin.ext (by simp [hn₁_def]))).symm,
    congrArg w (Fin.ext (by simp [hnm])), ?_, ?_⟩
  · rw [endPosSeq, endPosSeq, endPosSeq, add_assoc, hsplit_vec]
  · rw [strictJumpAction, strictJumpAction, strictJumpAction]
    linarith [hsq, hsplit_real (fun u ↦ if ‖u‖ ≠ 0 then 1 else 0)]

private lemma exists_concat_strict_seq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s h : ℝ} (hs : 0 < s)
    (y₁ : E) {n₁ : ℕ} (t₁ : Fin (n₁ + 1) → ℝ) (w₁ : Fin (n₁ + 1) → E)
    (ht₁0 : t₁ 0 = 0) (hmono₁ : StrictMono t₁) (hlast₁ : t₁ (Fin.last n₁) ≤ s)
    (hw₁ : ∀ k : Fin n₁, w₁ k.castSucc ≠ w₁ k.succ)
    (y₂ : E) {n₂ : ℕ} (t₂ : Fin (n₂ + 1) → ℝ) (w₂ : Fin (n₂ + 1) → E)
    (ht₂0 : t₂ 0 = 0) (hmono₂ : StrictMono t₂) (hlast₂ : t₂ (Fin.last n₂) ≤ h)
    (hw₂ : ∀ k : Fin n₂, w₂ k.castSucc ≠ w₂ k.succ)
    (hpos : endPosSeq s y₁ t₁ w₁ = y₂) (hvel : w₁ (Fin.last n₁) = w₂ 0) :
    ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E),
      t 0 = 0 ∧ StrictMono t ∧ t (Fin.last n) ≤ s + h ∧
      (∀ k : Fin n, w k.castSucc ≠ w k.succ) ∧
      w 0 = w₁ 0 ∧ w (Fin.last n) = w₂ (Fin.last n₂) ∧
      endPosSeq (s + h) y₁ t w = endPosSeq h y₂ t₂ w₂ ∧
      strictJumpAction (s + h) t w ≤ strictJumpAction s t₁ w₁ + strictJumpAction h t₂ w₂ := by
  classical
  have hsum : (∑ k : Fin (n₁ + 1), segDurSeq s t₁ k) + h = s + h := by
    rw [sum_segDurSeq ht₁0]
  obtain ⟨n, t, w, ht0, hmono, hlast, hw, hend_pos, hend_vel, hinit_vel, hact⟩ :=
    exists_prepend_strict_seq y₁ n₁ (segDurSeq s t₁) w₁
      (segDurSeq_nonneg hmono₁.monotone hlast₁) hsum t₂ w₂ ht₂0 hmono₂ hlast₂ hw₂
  have hs0 : 0 < segDurSeq s t₁ 0 := by
    rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
    · have hl : (0 : Fin 1) = Fin.last 0 := rfl
      rw [hl, segDurSeq_last, ← hl, ht₁0, sub_zero]
      exact hs
    · have hc : (0 : Fin (n₁ + 1)) = (⟨0, hn₁⟩ : Fin n₁).castSucc := rfl
      rw [hc, segDurSeq_castSucc, ← hc, ht₁0, sub_zero]
      exact ht₁0 ▸ hmono₁ (Fin.succ_pos ⟨0, hn₁⟩)
  refine ⟨n, t, w, ht0, hmono, hlast, hw, hinit_vel hs0, hend_vel, ?_, ?_⟩
  · rw [hend_pos, ← hpos, endPosSeq, endPosSeq]
    abel
  · have ha := hact (w₁ 0)
    have hj :
        ∑ k : Fin n₁,
          (if w₁ k.castSucc ≠ w₁ k.succ then ‖w₁ k.succ‖ ^ 2 else 0) =
          ∑ k : Fin n₁, ‖w₁ k.succ‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ ite_eq_left_iff.mpr fun hc ↦ absurd (hw₁ k) hc
    have hnn : 0 ≤ (if w₁ 0 ≠ w 0 then ‖w 0‖ ^ 2 / 2 else 0) := by
      split_ifs
      · positivity
      · exact le_rfl
    rw [hvel] at ha
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, add_zero] at ha
    rw [hj, ← strictJumpAction] at ha
    linarith

/-- Dynamic programming principle for `seqHopfLax` on any normed vector space `E`. -/
theorem seqHopfLax_dpp {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} {M : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (x v : E) :
    seqHopfLax φ_in (s + h) x v = seqHopfLax (seqHopfLax φ_in s) h x v := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [zero_add, show seqHopfLax φ_in 0 = φ_in from funext₂ (seqHopfLax_zero φ_in)]
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · rw [add_zero, seqHopfLax_zero]
  have hφs : ∀ z w : E, |seqHopfLax φ_in s z w - ‖w‖ ^ 2 / 2| ≤ M :=
    fun z w ↦ abs_seqHopfLax_sub_norm_sq_div_two_le hφ s z w
  refine le_antisymm ?_ ?_
  · conv_rhs => rw [seqHopfLax, ite_eq_left_iff.mpr fun hn ↦ absurd hh hn]
    refine le_csInf (seqHopfLax_set_nonempty hh _ x v) ?_
    rintro _ ⟨y₂, n₂, t₂, w₂, ht₂0, hmono₂, hlast₂, hw₂, hx₂, hv₂, rfl⟩
    have hle₁ :
        seqHopfLax φ_in (s + h) x v - strictJumpAction h t₂ w₂ ≤
          seqHopfLax φ_in s y₂ (w₂ 0) := by
      conv_rhs => rw [seqHopfLax, ite_eq_left_iff.mpr fun hn ↦ absurd hs hn]
      refine le_csInf (seqHopfLax_set_nonempty hs φ_in y₂ (w₂ 0)) ?_
      rintro _ ⟨y₁, n₁, t₁, w₁, ht₁0, hmono₁, hlast₁, hw₁, hx₁, hv₁, rfl⟩
      obtain ⟨n, t, w, ht0, hmono, hlast, hw, h_iv, h_ev, h_end, h_act⟩ :=
        exists_concat_strict_seq hs_pos y₁ t₁ w₁ ht₁0 hmono₁ hlast₁ hw₁
          y₂ t₂ w₂ ht₂0 hmono₂ hlast₂ hw₂ hx₁ hv₁
      have hp := seqHopfLax_le_of_seq hφ ht0 hmono hlast hw (h_end.trans hx₂) (h_ev.trans hv₂)
      rw [h_iv] at hp
      linarith
    linarith
  · conv_rhs => rw [seqHopfLax, ite_eq_left_iff.mpr fun hn ↦ absurd (add_nonneg hs hh) hn]
    refine le_csInf (seqHopfLax_set_nonempty (add_nonneg hs hh) φ_in x v) ?_
    rintro _ ⟨y, n, t, w, ht0, hmono, hlast, hw, hx, hv, rfl⟩
    obtain ⟨n₁, n₂, t₁, w₁, t₂, w₂, ht₁0, hmono₁, hlast₁, hw₁, ht₂0, hmono₂, hlast₂, hw₂,
      h_iv, h_mv, h_ev, h_end, h_act⟩ :=
      exists_split_strict_seq hs_pos hh_pos y t w ht0 hmono hlast hw
    have h1 := seqHopfLax_le_of_seq (y := y) (x := endPosSeq s y t₁ w₁) hφ
      ht₁0 hmono₁ hlast₁ hw₁ rfl h_mv
    have h2 := seqHopfLax_le_of_seq (y := endPosSeq s y t₁ w₁) (x := x) hφs
      ht₂0 hmono₂ hlast₂ hw₂ (h_end.trans hx) (h_ev.trans hv)
    rw [h_iv] at h1
    linarith

/-- One-step free-transport dynamic programming inequality for `seqHopfLax`. -/
theorem seqHopfLax_le_free_step {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} {M : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (x v : E) :
    seqHopfLax φ_in (s + h) x v ≤
      seqHopfLax φ_in s (x - h • v) v + (if ‖v‖ ≠ 0 then 1 else 0) * h := by
  rw [seqHopfLax_dpp hφ hs hh x v]
  have hφs : ∀ z w : E, |seqHopfLax φ_in s z w - ‖w‖ ^ 2 / 2| ≤ M :=
    fun z w ↦ abs_seqHopfLax_sub_norm_sq_div_two_le hφ s z w
  have hend : endPosSeq h (x - h • v) (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ v) = x := by
    rw [endPosSeq, Fin.sum_univ_one]
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0, segDurSeq_last, sub_zero, sub_add_cancel]
  have hle := seqHopfLax_le_of_seq (T := h) hφs (y := x - h • v) (x := x) (v := v) (n := 0)
    (t := fun _ ↦ 0) (w := fun _ ↦ v) rfl (strictMono_fin1_const 0) hh
    (fun k ↦ Fin.elim0 k) hend rfl
  have hact :
      strictJumpAction h (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ v) =
        (if ‖v‖ ≠ 0 then 1 else 0) * h := by
    rw [strictJumpAction, Finset.sum_eq_zero (fun k _ ↦ Fin.elim0 k), Fin.sum_univ_one]
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0, segDurSeq_last, sub_zero]
    ring
  rw [hact] at hle
  exact hle

/-- Antitonicity in time of `t ↦ seqHopfLax φ_in t x 0` on `[0, ∞)`. -/
theorem seqHopfLax_zero_vel_antitone {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} {M : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : E) :
    seqHopfLax φ_in t x 0 ≤ seqHopfLax φ_in s x 0 := by
  have heq : t = s + (t - s) := by ring
  rw [heq]
  have hstep := seqHopfLax_le_free_step hφ hs (sub_nonneg.mpr hst) x 0
  simpa using hstep

end PDE

end

end


