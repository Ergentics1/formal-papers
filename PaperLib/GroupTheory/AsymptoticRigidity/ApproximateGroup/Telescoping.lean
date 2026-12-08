module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.StepBound
public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.PowerComm
public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.HallCollect

/-!
# Progression Algebra and Finite-to-Lie Rescaling Bounds

This module supplies the progression algebra and finite-to-Lie rescaling lower bounds needed for
the Breuillard–Green–Tao progressive basis and normal-form construction (`ProgressiveBasis.lean`
and `NormalForm.lean`):

* Progression calculus and Hall injectivity reduction (`mul_mem_noncommProgression_add`,
  `pow_mem_noncommProgression_mul`, `list_prod_mem_noncommProgression_mul`,
  `noncommProgression_finCons_subset`, `Nilprogression.isUpperTriangular_of_raw`,
  `Nilprogression.isUpperTriangular_tail`, `exists_evalOrderedBox_eq_one_of_eq`).
* Finite-to-Lie rescaling lower bounds and direction extraction
  (`FiniteGleasonFrame.gleasonNorm_projL_le_of_eventually_le`,
  `FiniteGleasonFrame.norm_oneParam_le`, `exists_coord_bound_of_linearIndependent`,
  `FiniteGleasonFrame.exists_infinitesimal_dir_outside`).
-/

@[expose] public section

open Filter Topology Set Subgroup
open scoped Pointwise BigOperators commutatorElement

namespace Group

/-! ### Section 1: Noncommutative Progression Algebra and Hall Injectivity Reduction -/

section ProgressionAlgebra

variable {G : Type*} [Group G]

theorem noncommProgression_mono_scale {r : ℕ} (u : Fin r → G) {N₁ N₂ : Fin r → ℝ}
    (h : ∀ i : Fin r, N₁ i ≤ N₂ i) :
    noncommProgression u N₁ ⊆ noncommProgression u N₂ := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, fun i ↦ le_trans (hw i) (Int.floor_mono (h i)), rfl⟩

theorem mul_mem_noncommProgression_add {r : ℕ} {u : Fin r → G} {N₁ N₂ : Fin r → ℝ}
    {g₁ g₂ : G} (h₁ : g₁ ∈ noncommProgression u N₁)
    (h₂ : g₂ ∈ noncommProgression u N₂) :
    g₁ * g₂ ∈ noncommProgression u (fun i ↦ N₁ i + N₂ i) := by
  rcases h₁ with ⟨w₁, hw₁, rfl⟩
  rcases h₂ with ⟨w₂, hw₂, rfl⟩
  refine ⟨w₁ ++ w₂, fun i ↦ ?_, evalSignedWord_append u w₁ w₂⟩
  rw [List.countP_append, Nat.cast_add]
  refine (add_le_add (hw₁ i) (hw₂ i)).trans ?_
  rw [Int.le_floor, Int.cast_add]
  exact add_le_add (Int.floor_le (N₁ i)) (Int.floor_le (N₂ i))

theorem pow_mem_noncommProgression_mul {r : ℕ} {u : Fin r → G} {N : Fin r → ℝ}
    {g : G} (hg : g ∈ noncommProgression u N) (k : ℕ) :
    g ^ k ∈ noncommProgression u (fun i ↦ (k : ℝ) * N i) := by
  induction k with
  | zero =>
    simpa using one_mem_noncommProgression u (N := fun _ ↦ (0 : ℝ)) (fun _ ↦ le_rfl)
  | succ k ih =>
    rw [pow_succ]
    have hmul := mul_mem_noncommProgression_add ih hg
    refine noncommProgression_mono_scale u (fun i ↦ ?_) hmul
    rw [Nat.cast_succ, add_mul, one_mul]

theorem list_prod_mem_noncommProgression_mul {r : ℕ} {u : Fin r → G} {N : Fin r → ℝ}
    {L : List G} (hL : ∀ x ∈ L, x ∈ noncommProgression u N) :
    L.prod ∈ noncommProgression u (fun i ↦ (L.length : ℝ) * N i) := by
  induction L with
  | nil =>
    simpa using one_mem_noncommProgression u (N := fun _ ↦ (0 : ℝ)) (fun _ ↦ le_rfl)
  | cons hd tl ih =>
    rw [List.prod_cons, List.length_cons]
    have hhd : hd ∈ noncommProgression u N := hL hd (List.mem_cons_self ..)
    have htl := ih fun x hx ↦ hL x (List.mem_cons_of_mem hd hx)
    have hmul := mul_mem_noncommProgression_add hhd htl
    refine noncommProgression_mono_scale u (fun i ↦ ?_) hmul
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]

theorem noncommProgression_finCons_subset {k : ℕ} (u₀ : G) (u : Fin k → G)
    {N : Fin k → ℝ} {N' : Fin (k + 1) → ℝ}
    (h0 : 0 ≤ N' 0) (hsucc : ∀ i : Fin k, N i ≤ N' i.succ) :
    noncommProgression u N ⊆ noncommProgression (Fin.cons u₀ u) N' := by
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨w.map fun p ↦ (p.1.succ, p.2), fun j ↦ ?_, ?_⟩
  · refine Fin.cases ?_ (fun i ↦ ?_) j
    · have hcnt :
          ((w.map fun p ↦ (p.1.succ, p.2)).countP fun p ↦ p.1 == (0 : Fin (k + 1))) = 0 := by
        rw [List.countP_map, List.countP_eq_zero]
        intro p _
        simp [Fin.succ_ne_zero]
      rw [hcnt, Nat.cast_zero]
      exact Int.floor_nonneg.mpr h0
    · have hcnt : ((w.map fun p ↦ (p.1.succ, p.2)).countP fun p ↦ p.1 == i.succ) =
          w.countP (fun p ↦ p.1 == i) := by
        rw [List.countP_map]
        refine List.countP_congr fun p _ ↦ ?_
        simp only [Function.comp_apply, beq_iff_eq, Fin.succ_inj]
      rw [hcnt]
      exact le_trans (hw i) (Int.floor_mono (hsucc i))
  · simp [evalSignedWord_def, List.map_map, Function.comp_def]

theorem noncommProgression_tailGen_subset {r : ℕ} (u : Fin r → G) (j : Fin r)
    {N : Fin r → ℝ} {N_tail : Fin (r - (j.1 + 1)) → ℝ}
    (hN : ∀ i : Fin r, 0 ≤ N i) (ht : ∀ m, N_tail m ≤ N (tailIdx j m)) :
    noncommProgression (tailGen u j) N_tail ⊆ noncommProgression u N := by
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨w.map fun p ↦ (tailIdx j p.1, p.2), fun i ↦ ?_, ?_⟩
  · by_cases hi : j.1 < i.1
    · let m : Fin (r - (j.1 + 1)) := ⟨i.1 - (j.1 + 1), by omega⟩
      have hmi : tailIdx j m = i := by ext; simp [m, val_tailIdx]; omega
      have hcnt : ((w.map fun p ↦ (tailIdx j p.1, p.2)).countP fun p ↦ p.1 == i) =
          w.countP (fun p ↦ p.1 == m) := by
        rw [List.countP_map]
        refine List.countP_congr fun p _ ↦ ?_
        simp only [Function.comp_apply, beq_iff_eq, Fin.ext_iff, val_tailIdx, m]
        omega
      rw [hcnt, ← hmi]
      exact le_trans (hw m) (Int.floor_mono (ht m))
    · have hcnt : ((w.map fun p ↦ (tailIdx j p.1, p.2)).countP fun p ↦ p.1 == i) = 0 := by
        rw [List.countP_map, List.countP_eq_zero]
        intro p _
        simp only [Function.comp_apply, beq_iff_eq, Fin.ext_iff, val_tailIdx]
        omega
      rw [hcnt, Nat.cast_zero]
      exact Int.floor_nonneg.mpr (hN i)
  · simp [evalSignedWord_def, List.map_map, Function.comp_def]

theorem evalOrderedBox_mem_noncommProgression_of_abs_le {r : ℕ} (u : Fin r → G)
    {N : Fin r → ℝ} {m : Fin r → ℤ} (hm : ∀ i : Fin r, |(m i : ℝ)| ≤ N i) :
    evalOrderedBox u m ∈ noncommProgression u N := by
  have hN : ∀ i : Fin r, 0 ≤ N i := fun i ↦ le_trans (abs_nonneg _) (hm i)
  refine mapsTo_evalOrderedBox u le_rfl hN ?_
  intro i
  simpa only [div_one] using abs_le.mp (hm i)

theorem gleasonNorm_evalSignedWord_le {B : Set G} (hBinv : B⁻¹ = B) {r : ℕ}
    (u : Fin r → G) (w : List (Fin r × Bool)) :
    gleasonNorm B (evalSignedWord u w) ≤
      ∑ i : Fin r, ((w.countP fun p ↦ p.1 == i : ℕ) : ℝ) * gleasonNorm B (u i) := by
  induction w with
  | nil => simp [gleasonNorm_one]
  | cons hd tl ih =>
    rw [evalSignedWord_cons]
    have hhd : gleasonNorm B (signedGen (u hd.1) hd.2) = gleasonNorm B (u hd.1) := by
      cases hd.2
      · exact gleasonNorm_inv hBinv (u hd.1)
      · rfl
    have htri := gleasonNorm_mul_le B (signedGen (u hd.1) hd.2) (evalSignedWord u tl)
    have hsum : (∑ i : Fin r, (((hd :: tl).countP fun p ↦ p.1 == i : ℕ) : ℝ) *
          gleasonNorm B (u i)) =
        gleasonNorm B (u hd.1) +
          ∑ i : Fin r, ((tl.countP fun p ↦ p.1 == i : ℕ) : ℝ) * gleasonNorm B (u i) := by
      have hterm : ∀ i : Fin r,
          (((hd :: tl).countP fun p ↦ p.1 == i : ℕ) : ℝ) * gleasonNorm B (u i) =
            (if hd.1 = i then gleasonNorm B (u i) else 0) +
              ((tl.countP fun p ↦ p.1 == i : ℕ) : ℝ) * gleasonNorm B (u i) := fun i ↦ by
        rw [List.countP_cons]
        by_cases heq : hd.1 = i
        · simp [heq, add_mul, add_comm]
        · have hbeq : (hd.1 == i) = false := beq_eq_false_iff_ne.mpr heq
          simp [heq, hbeq]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    rw [hsum, ← hhd]
    linarith

theorem gleasonNorm_le_of_mem_noncommProgression {B : Set G} (hBinv : B⁻¹ = B) {r : ℕ}
    {u : Fin r → G} {N : Fin r → ℝ} {g : G} (hg : g ∈ noncommProgression u N) :
    gleasonNorm B g ≤ ∑ i : Fin r, N i * gleasonNorm B (u i) := by
  rcases hg with ⟨w, hw, rfl⟩
  refine (gleasonNorm_evalSignedWord_le hBinv u w).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hle : ((w.countP fun p ↦ p.1 == i : ℕ) : ℝ) ≤ N i :=
    le_trans (by exact_mod_cast hw i) (Int.floor_le (N i))
  exact mul_le_mul_of_nonneg_right hle (gleasonNorm_nonneg B _)

theorem quotGleasonNorm_le_of_mem_noncommProgression {B : Set G} (hBinv : B⁻¹ = B)
    {ρ : ℝ} [(gleasonCoreIn B hBinv ρ).Normal] {r : ℕ}
    {u : Fin r → gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ} {N : Fin r → ℝ}
    {q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ}
    (hq : q ∈ noncommProgression u N) :
    quotGleasonNorm B hBinv ρ q ≤ ∑ i : Fin r, N i * quotGleasonNorm B hBinv ρ (u i) := by
  rcases hq with ⟨w, hw, rfl⟩
  have heval : ∀ v : List (Fin r × Bool),
      quotGleasonNorm B hBinv ρ (evalSignedWord u v) ≤
        ∑ i : Fin r, ((v.countP fun p ↦ p.1 == i : ℕ) : ℝ) *
          quotGleasonNorm B hBinv ρ (u i) := fun v ↦ by
    induction v with
    | nil => simp [quotGleasonNorm_one]
    | cons hd tl ih =>
      rw [evalSignedWord_cons]
      have hhd : quotGleasonNorm B hBinv ρ (signedGen (u hd.1) hd.2) =
          quotGleasonNorm B hBinv ρ (u hd.1) := by
        cases hd.2
        · exact quotGleasonNorm_inv (u hd.1)
        · rfl
      have htri := quotGleasonNorm_mul_le (B := B) (hBinv := hBinv) (ρ := ρ)
        (signedGen (u hd.1) hd.2) (evalSignedWord u tl)
      have hsum : (∑ i : Fin r, (((hd :: tl).countP fun p ↦ p.1 == i : ℕ) : ℝ) *
            quotGleasonNorm B hBinv ρ (u i)) =
          quotGleasonNorm B hBinv ρ (u hd.1) +
            ∑ i : Fin r, ((tl.countP fun p ↦ p.1 == i : ℕ) : ℝ) *
              quotGleasonNorm B hBinv ρ (u i) := by
        have hterm : ∀ i : Fin r,
            (((hd :: tl).countP fun p ↦ p.1 == i : ℕ) : ℝ) *
              quotGleasonNorm B hBinv ρ (u i) =
              (if hd.1 = i then quotGleasonNorm B hBinv ρ (u i) else 0) +
                ((tl.countP fun p ↦ p.1 == i : ℕ) : ℝ) *
                  quotGleasonNorm B hBinv ρ (u i) := fun i ↦ by
          rw [List.countP_cons]
          by_cases heq : hd.1 = i
          · simp [heq, add_mul, add_comm]
          · have hbeq : (hd.1 == i) = false := beq_eq_false_iff_ne.mpr heq
            simp [heq, hbeq]
        simp_rw [hterm, Finset.sum_add_distrib]
        simp
      rw [hsum, ← hhd]
      linarith
  refine (heval w).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hle : ((w.countP fun p ↦ p.1 == i : ℕ) : ℝ) ≤ N i :=
    le_trans (by exact_mod_cast hw i) (Int.floor_le (N i))
  exact mul_le_mul_of_nonneg_right hle (quotGleasonNorm_nonneg _)

theorem hallCollectStep_mono_rank_const {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) (k : ℕ) :
    hallCollectStep r₁ C₁ k ≤ hallCollectStep r₂ C₂ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [hallCollectStep_succ]
    have hnn₁ : 0 ≤ hallCollectStep r₁ C₁ k :=
      le_trans zero_le_one (one_le_hallCollectStep r₁ hC₁ k)
    have harg : hallCollectStep r₁ C₁ k * (r₁ : ℝ) * C₁ ≤
        hallCollectStep r₂ C₂ k * (r₂ : ℝ) * C₂ := by
      have h1 :
          hallCollectStep r₁ C₁ k * (r₁ : ℝ) ≤ hallCollectStep r₂ C₂ k * (r₂ : ℝ) :=
        mul_le_mul ih (by exact_mod_cast hr) (Nat.cast_nonneg r₁)
          (le_trans zero_le_one (one_le_hallCollectStep r₂ (le_trans hC₁ hC) k))
      exact mul_le_mul h1 hC hC₁ (mul_nonneg (le_trans hnn₁ ih) (Nat.cast_nonneg r₂))
    exact mul_le_mul ih (Real.exp_le_exp.mpr harg) (le_of_lt (Real.exp_pos _))
      (le_trans hnn₁ ih)

theorem hallCollectBound_mono_rank_const {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) :
    hallCollectBound r₁ C₁ ≤ hallCollectBound r₂ C₂ :=
  (hallCollectStep_mono_rank_const hr hC₁ hC r₁).trans
    (hallCollectStep_mono r₂ (le_trans hC₁ hC) hr)

/-- Raw commutator upper-triangularity with respect to positive weights `w : Fin r → ℝ` upgrades
to `Nilprogression.IsUpperTriangular (C₀ * α)` at every scale `α / w i`. -/
theorem Nilprogression.isUpperTriangular_of_raw {r : ℕ} (u : Fin r → G) (w : Fin r → ℝ)
    (hw : ∀ i : Fin r, 0 < w i) {C₀ α : ℝ} (hα : 0 < α)
    (hraw : ∀ i j : Fin r, i < j → ∀ b₁ b₂ : Bool,
      ⁅signedGen (u i) b₁, signedGen (u j) b₂⁆ ∈
        noncommProgression (tailGen u j)
          (fun m ↦ C₀ * w i * w j / w (tailIdx j m))) :
    (Nilprogression.mk u (fun i ↦ α / w i)).IsUpperTriangular (C₀ * α) := by
  intro i j hij b₁ b₂
  have hmem := hraw i j hij b₁ b₂
  have hscale_eq :
      tailScale (fun l ↦ α / w l) (C₀ * α) i j =
        fun m ↦ C₀ * w i * w j / w (tailIdx j m) := by
    funext m
    simp only [tailScale_apply]
    have hwi : w i ≠ 0 := ne_of_gt (hw i)
    have hwj : w j ≠ 0 := ne_of_gt (hw j)
    have hwm : w (tailIdx j m) ≠ 0 := ne_of_gt (hw (tailIdx j m))
    have hα0 : α ≠ 0 := ne_of_gt hα
    field_simp
  rwa [hscale_eq]

/-- Restricting an upper-triangular nilprogression to its tail beyond index `k` preserves
`IsUpperTriangular C`. -/
theorem Nilprogression.isUpperTriangular_tail {r : ℕ} (P₀ : Nilprogression G r) {C : ℝ}
    (hut : P₀.IsUpperTriangular C) (k : Fin r) :
    (Nilprogression.mk (tailGen P₀.gen k)
      (fun m ↦ P₀.scale (tailIdx k m))).IsUpperTriangular C := by
  intro a b hab b₁ b₂
  have hlt : tailIdx k a < tailIdx k b := by
    change (tailIdx k a).1 < (tailIdx k b).1
    simp only [val_tailIdx]
    exact Nat.add_lt_add_left hab _
  obtain ⟨w, hw_cnt, hw_eval⟩ := hut (tailIdx k a) (tailIdx k b) hlt b₁ b₂
  have heq_len : r - (k.1 + 1) - (b.1 + 1) = r - ((tailIdx k b).1 + 1) := by
    simp only [val_tailIdx]; omega
  let e : Fin (r - ((tailIdx k b).1 + 1)) ≃ Fin (r - (k.1 + 1) - (b.1 + 1)) :=
    finCongr heq_len.symm
  refine ⟨w.map fun p ↦ (e p.1, p.2), fun m ↦ ?_, ?_⟩
  · have hcnt : ((w.map fun p ↦ (e p.1, p.2)).countP fun p ↦ p.1 == m) =
        w.countP (fun p ↦ p.1 == e.symm m) := by
      rw [List.countP_map]
      refine List.countP_congr fun p _ ↦ ?_
      simp only [Function.comp_apply, beq_iff_eq]
      exact ⟨fun h ↦ by rw [← h, Equiv.symm_apply_apply],
        fun h ↦ by rw [h, Equiv.apply_symm_apply]⟩
    rw [hcnt]
    have hidx : tailIdx (tailIdx k b) (e.symm m) = tailIdx k (tailIdx b m) := by
      apply Fin.ext
      simp only [val_tailIdx]
      change k.1 + 1 + b.1 + 1 + m.1 = k.1 + 1 + (b.1 + 1 + m.1)
      omega
    have hsc : tailScale P₀.scale C (tailIdx k a) (tailIdx k b) (e.symm m) =
        tailScale (fun l ↦ P₀.scale (tailIdx k l)) C a b m := by
      simp only [tailScale_apply, hidx]
    rw [← hsc]
    exact hw_cnt (e.symm m)
  · simp only [tailGen_apply]
    rw [← hw_eval]
    simp only [evalSignedWord_def, List.map_map, Function.comp_def]
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    have hidx : tailIdx k (tailIdx b (e p.1)) = tailIdx (tailIdx k b) p.1 := by
      apply Fin.ext
      simp only [val_tailIdx]
      change k.1 + 1 + (b.1 + 1 + p.1.1) = k.1 + 1 + b.1 + 1 + p.1.1
      omega
    simp only [tailGen_apply]
    rw [hidx]

private lemma evalOrderedBox_split_at {r : ℕ} (u : Fin r → G) (m : Fin r → ℤ) (k : Fin r) :
    evalOrderedBox u m =
      (List.ofFn fun i : Fin k.1 ↦ u ⟨i.1, by omega⟩ ^ m ⟨i.1, by omega⟩).prod *
        u k ^ m k *
        evalOrderedBox (tailGen u k) (fun j ↦ m (tailIdx k j)) := by
  let f : Fin r → G := fun i ↦ u i ^ m i
  have h1 : List.ofFn f =
      (List.ofFn fun i : Fin k.1 ↦ f ⟨i.1, by omega⟩) ++
        f k :: List.ofFn fun j : Fin (r - (k.1 + 1)) ↦ f (tailIdx k j) := by
    refine List.ext_getElem ?_ fun n h₁ h₂ ↦ ?_
    · simp only [List.length_ofFn, List.length_append, List.length_cons]
      omega
    · rw [List.getElem_ofFn]
      by_cases hlt : n < k.1
      · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
      · rw [List.getElem_append_right (by simpa using le_of_not_gt hlt)]
        simp only [List.length_ofFn]
        by_cases heq : n = k.1
        · subst heq
          simp only [Nat.sub_self, List.getElem_cons_zero]
        · have hgt : k.1 < n := by omega
          have hpos : n - k.1 = (n - (k.1 + 1)) + 1 := by omega
          simp only [hpos, List.getElem_cons_succ, List.getElem_ofFn]
          congr 1; ext; simp [val_tailIdx]; omega
  rw [evalOrderedBox_def, h1, List.prod_append, List.prod_cons, ← mul_assoc, evalOrderedBox_def]
  rfl

/-- Prefix cancellation + Hall collecting: if `evalOrderedBox P₀.gen` collides on
`orderedBox r P₀.scale 2` for an upper-triangular `P₀`, then there is a nonzero `e : Fin r → ℤ`
with `evalOrderedBox P₀.gen e = 1` and
`|(e i : ℝ)| ≤ hallCollectBound r C * P₀.scale i`. -/
theorem exists_evalOrderedBox_eq_one_of_eq {r : ℕ} (P₀ : Nilprogression G r) {C : ℝ}
    (hC : 0 ≤ C) (hscale : ∀ i : Fin r, 0 < P₀.scale i) (hut : P₀.IsUpperTriangular C)
    {m₁ m₂ : Fin r → ℤ} (hm₁ : m₁ ∈ orderedBox r P₀.scale 2)
    (hm₂ : m₂ ∈ orderedBox r P₀.scale 2) (hne : m₁ ≠ m₂)
    (heq : evalOrderedBox P₀.gen m₁ = evalOrderedBox P₀.gen m₂) :
    ∃ e : Fin r → ℤ, e ≠ 0 ∧ evalOrderedBox P₀.gen e = 1 ∧
      ∀ i : Fin r, |(e i : ℝ)| ≤ hallCollectBound r C * P₀.scale i := by
  classical
  let Sdiff : Finset (Fin r) := Finset.univ.filter fun i ↦ m₁ i ≠ m₂ i
  have hSne : Sdiff.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne; funext i
    by_contra hi
    have : i ∈ Sdiff := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hemp] at this; exact Finset.notMem_empty i this
  let k : Fin r := Sdiff.min' hSne
  have hk_ne : m₁ k ≠ m₂ k := (Finset.mem_filter.mp (Finset.min'_mem Sdiff hSne)).2
  have hk_min : ∀ i : Fin r, i.1 < k.1 → m₁ i = m₂ i := fun i hi ↦ by
    by_contra hne_i
    have hmem : i ∈ Sdiff := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩
    have hle : k ≤ i := Finset.min'_le Sdiff i hmem
    exact not_lt_of_ge hle hi
  rw [evalOrderedBox_split_at P₀.gen m₁ k, evalOrderedBox_split_at P₀.gen m₂ k] at heq
  have hpref :
      (List.ofFn fun i : Fin k.1 ↦ P₀.gen ⟨i.1, by omega⟩ ^ m₁ ⟨i.1, by omega⟩).prod =
        (List.ofFn fun i : Fin k.1 ↦ P₀.gen ⟨i.1, by omega⟩ ^ m₂ ⟨i.1, by omega⟩).prod := by
    congr 1; apply congrArg List.ofFn; funext i
    rw [hk_min ⟨i.1, by omega⟩ i.2]
  rw [hpref, mul_assoc, mul_assoc] at heq
  have heq' := mul_left_cancel heq
  set t₁ : G := evalOrderedBox (tailGen P₀.gen k) (fun j ↦ m₁ (tailIdx k j))
  set t₂ : G := evalOrderedBox (tailGen P₀.gen k) (fun j ↦ m₂ (tailIdx k j))
  have hrel : P₀.gen k ^ (m₁ k - m₂ k) * (t₁ * t₂⁻¹) = 1 := by
    have h1 : (P₀.gen k ^ m₂ k)⁻¹ * (P₀.gen k ^ m₁ k * t₁) * t₂⁻¹ =
        (P₀.gen k ^ m₂ k)⁻¹ * (P₀.gen k ^ m₂ k * t₂) * t₂⁻¹ := by rw [heq']
    have h2 : (P₀.gen k ^ m₂ k)⁻¹ * (P₀.gen k ^ m₁ k * t₁) * t₂⁻¹ =
        P₀.gen k ^ (m₁ k - m₂ k) * (t₁ * t₂⁻¹) := by
      rw [sub_eq_neg_add, zpow_add, zpow_neg]; group
    have h3 : (P₀.gen k ^ m₂ k)⁻¹ * (P₀.gen k ^ m₂ k * t₂) * t₂⁻¹ = 1 := by group
    rw [← h2, h1, h3]
  have ht₁_mem : t₁ ∈ noncommProgression (tailGen P₀.gen k)
      (fun j ↦ P₀.scale (tailIdx k j) / 2) :=
    evalOrderedBox_mem_noncommProgression_of_abs_le _ fun j ↦ abs_le.mpr (hm₁ (tailIdx k j))
  have ht₂_mem : t₂⁻¹ ∈ noncommProgression (tailGen P₀.gen k)
      (fun j ↦ P₀.scale (tailIdx k j) / 2) := by
    rw [← inv_noncommProgression]
    exact Set.inv_mem_inv.mpr
      (evalOrderedBox_mem_noncommProgression_of_abs_le _ fun j ↦ abs_le.mpr (hm₂ (tailIdx k j)))
  let Ptail : Nilprogression G (r - (k.1 + 1)) :=
    ⟨tailGen P₀.gen k, fun j ↦ P₀.scale (tailIdx k j)⟩
  have hprod_mem : t₁ * t₂⁻¹ ∈ Ptail.progression := by
    refine noncommProgression_mono_scale (tailGen P₀.gen k) (fun j ↦ ?_)
      (mul_mem_noncommProgression_add ht₁_mem ht₂_mem)
    linarith
  obtain ⟨c, hc_eval, hc_bd⟩ := Ptail.exists_evalOrderedBox_of_isUpperTriangular hC
    (fun j ↦ hscale (tailIdx k j)) (P₀.isUpperTriangular_tail hut k) hprod_mem
  let e : Fin r → ℤ := fun i ↦
    if hlt : i.1 < k.1 then 0
    else if heqi : i = k then m₁ k - m₂ k
    else c ⟨i.1 - (k.1 + 1), by omega⟩
  have hek : e k = m₁ k - m₂ k := by simp [e]
  have he_ne : e ≠ 0 := fun h0 ↦ hk_ne (sub_eq_zero.mp (by simpa [hek] using congrFun h0 k))
  have hB1 : 1 ≤ hallCollectBound r C := one_le_hallCollectBound r hC
  refine ⟨e, he_ne, ?_, fun i ↦ ?_⟩
  · rw [evalOrderedBox_split_at P₀.gen e k]
    have hp1 :
        (List.ofFn fun i : Fin k.1 ↦ P₀.gen ⟨i.1, by omega⟩ ^ e ⟨i.1, by omega⟩).prod = 1 := by
      have hfn :
          (fun i : Fin k.1 ↦ P₀.gen ⟨i.1, by omega⟩ ^ e ⟨i.1, by omega⟩) = fun _ ↦ 1 := by
        funext i
        have hi0 : e ⟨i.1, by omega⟩ = 0 := by
          dsimp only [e]; split_ifs with h; · rfl
          all_goals exact absurd i.2 h
        rw [hi0, zpow_zero]
      rw [hfn, List.ofFn_const, List.prod_replicate, one_pow]
    have htail_e : (fun j : Fin (r - (k.1 + 1)) ↦ e (tailIdx k j)) = c := by
      funext j
      have hnotlt : ¬ (tailIdx k j).1 < k.1 := by simp only [val_tailIdx]; omega
      have hne_k : tailIdx k j ≠ k := by
        intro h; have := congrArg Fin.val h; simp only [val_tailIdx] at this; omega
      simp only [e, hnotlt, ↓reduceDIte, hne_k]
      congr 1; ext; simp [val_tailIdx]
    rw [hp1, one_mul, hek, htail_e, hc_eval, hrel]
  · dsimp only [e]
    split_ifs with hlt heqi
    · simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg (le_trans zero_le_one hB1) (le_of_lt (hscale i))
    · subst heqi
      have hm1k := abs_le.mpr (hm₁ k)
      have hm2k := abs_le.mpr (hm₂ k)
      have habs : |((m₁ k - m₂ k : ℤ) : ℝ)| ≤ P₀.scale k := by
        rw [Int.cast_sub]
        have := abs_sub ((m₁ k : ℝ)) ((m₂ k : ℝ))
        linarith
      exact habs.trans (le_mul_of_one_le_left (le_of_lt (hscale k)) hB1)
    · have hgt : k.1 < i.1 := by
        have hne' : i.1 ≠ k.1 := fun h ↦ heqi (Fin.ext h)
        omega
      let j : Fin (r - (k.1 + 1)) := ⟨i.1 - (k.1 + 1), by omega⟩
      have hji : tailIdx k j = i := by ext; simp [j, val_tailIdx]; omega
      have hcj := hc_bd j
      dsimp only [Ptail] at hcj
      rw [hji] at hcj
      have hmono := hallCollectBound_mono_rank_const (by omega : r - (k.1 + 1) ≤ r) hC le_rfl
      exact hcj.trans (mul_le_mul_of_nonneg_right hmono (le_of_lt (hscale i)))

end ProgressionAlgebra

/-! ### Section 2: Finite-to-Lie Rescaling Lower Bounds and Direction Extraction -/

section RescalingHelpers

variable {seq : ApproxSeq} {M : LieQuotient seq} {S : LieSandwich M}

/-- Ultrafilter finite pigeonhole: a sequence eventually in a `Finset` is eventually constant. -/
theorem exists_mem_finset_eventually_eq_ultra {α : Type*} (s : Finset α) (f : ℕ → α)
    (hf : ∀ᶠ n in (ultraFilter : Filter ℕ), f n ∈ s) :
    ∃ a ∈ s, ∀ᶠ n in (ultraFilter : Filter ℕ), f n = a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    have : ∀ᶠ n in (ultraFilter : Filter ℕ), False :=
      hf.mono fun n hn ↦ Finset.notMem_empty _ hn
    exact this.exists.choose_spec
  | insert a t ha ih =>
    have hor : ∀ᶠ n in (ultraFilter : Filter ℕ), f n = a ∨ f n ∈ t :=
      hf.mono fun n hn ↦ Finset.mem_insert.mp hn
    rcases Ultrafilter.eventually_or.mp hor with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨b, hbt, hfb⟩ := ih h2
      exact ⟨b, Finset.mem_insert_of_mem hbt, hfb⟩

theorem rescale_prod_bounds_ultra (F : FiniteGleasonFrame S) {u : ∀ n, seq.G n}
    (hpos : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (u n))
    (hlim : Tendsto (fun n ↦ gleasonNorm (S.B n) (u n)) (ultraFilter : Filter ℕ) (𝓝 0)) :
    ∀ᶠ n in (ultraFilter : Filter ℕ),
      F.δ / 4 ≤ ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ) *
          gleasonNorm (S.B n) (u n) ∧
      ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ) *
          gleasonNorm (S.B n) (u n) ≤ F.δ / 2 := by
  have hsmall := ((Metric.tendsto_nhds.mp hlim) (F.δ / 4) (by linarith [F.δ_pos])).mono
    fun n hn ↦ by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
  refine (hpos.and hsmall).mono fun n ⟨hpn, hsm⟩ ↦ ?_
  have hle : ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ) ≤
      (F.δ / 2) / gleasonNorm (S.B n) (u n) :=
    Nat.floor_le (div_nonneg (by linarith [F.δ_pos]) (le_of_lt hpn))
  have hgt : (F.δ / 2) / gleasonNorm (S.B n) (u n) <
      ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hmul1 := (mul_le_mul_of_nonneg_right hle (le_of_lt hpn)).trans_eq
    (div_mul_cancel₀ _ (ne_of_gt hpn))
  have hmul2 := mul_lt_mul_of_pos_right hgt hpn
  rw [div_mul_cancel₀ _ (ne_of_gt hpn)] at hmul2
  exact ⟨by linarith, hmul1⟩

theorem tendsto_rescale_prod_ultra (F : FiniteGleasonFrame S) {u : ∀ n, seq.G n}
    (hpos : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (u n))
    (hlim : Tendsto (fun n ↦ gleasonNorm (S.B n) (u n)) (ultraFilter : Filter ℕ) (𝓝 0)) :
    Tendsto
      (fun n ↦ ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ) *
        gleasonNorm (S.B n) (u n))
      (ultraFilter : Filter ℕ) (𝓝 (F.δ / 2)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hsmall := ((Metric.tendsto_nhds.mp hlim) ε hε).mono fun n hn ↦ by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
  refine (hpos.and hsmall).mono fun n ⟨hpn, hsm⟩ ↦ ?_
  have hle : ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ) *
      gleasonNorm (S.B n) (u n) ≤ F.δ / 2 :=
    (mul_le_mul_of_nonneg_right
      (Nat.floor_le (div_nonneg (by linarith [F.δ_pos]) (le_of_lt hpn)))
      (le_of_lt hpn)).trans_eq (div_mul_cancel₀ _ (ne_of_gt hpn))
  have hgt : F.δ / 2 < (((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ) + 1) *
      gleasonNorm (S.B n) (u n) := by
    have h1 := mul_lt_mul_of_pos_right
      (Nat.lt_floor_add_one ((F.δ / 2) / gleasonNorm (S.B n) (u n))) hpn
    rwa [div_mul_cancel₀ _ (ne_of_gt hpn)] at h1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem tendsto_natFloor_mul_div_ultra {Mseq : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (hM_top : Tendsto (fun n ↦ (Mseq n : ℝ)) (ultraFilter : Filter ℕ) atTop) :
    Tendsto (fun n ↦ ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) / (Mseq n : ℝ))
      (ultraFilter : Filter ℕ) (𝓝 t) ∧
    ∀ᶠ n in (ultraFilter : Filter ℕ),
      t * (Mseq n : ℝ) / 2 ≤ ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) ∧
      ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) ≤ t * (Mseq n : ℝ) := by
  have hM_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mseq n : ℝ) :=
    (tendsto_atTop.mp hM_top 1).mono fun _ h ↦ by linarith
  constructor
  · refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
    have hbig := tendsto_atTop.mp hM_top (2 / η)
    refine (hM_pos.and hbig).mono fun n ⟨hMp, hMb⟩ ↦ ?_
    rw [Real.dist_eq, abs_lt]
    have h1 : ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) ≤ t * (Mseq n : ℝ) :=
      Nat.floor_le (mul_nonneg (le_of_lt ht) (Nat.cast_nonneg _))
    have h2 : t * (Mseq n : ℝ) - 1 < ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) := by
      linarith [Nat.lt_floor_add_one (t * (Mseq n : ℝ))]
    have h3 : ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) / (Mseq n : ℝ) ≤ t :=
      (div_le_iff₀ hMp).mpr h1
    have h4 : t - 1 / (Mseq n : ℝ) <
        ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) / (Mseq n : ℝ) := by
      rw [lt_div_iff₀ hMp]
      have : (t - 1 / (Mseq n : ℝ)) * (Mseq n : ℝ) = t * (Mseq n : ℝ) - 1 := by
        field_simp [ne_of_gt hMp]
      linarith
    have h5 : 1 / (Mseq n : ℝ) < η := by
      rw [div_lt_iff₀ hMp]
      have : 2 ≤ η * (Mseq n : ℝ) := by have := (div_le_iff₀ hη).mp hMb; linarith
      linarith
    constructor <;> linarith
  · refine (tendsto_atTop.mp hM_top (2 / t)).mono fun n hMb ↦ ?_
    have h1 : ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) ≤ t * (Mseq n : ℝ) :=
      Nat.floor_le (mul_nonneg (le_of_lt ht) (Nat.cast_nonneg _))
    have h2 : t * (Mseq n : ℝ) - 1 < ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) := by
      linarith [Nat.lt_floor_add_one (t * (Mseq n : ℝ))]
    have h3 : 2 ≤ t * (Mseq n : ℝ) := by have := (div_le_iff₀ ht).mp hMb; linarith
    exact ⟨by linarith, h1⟩

private lemma ultraGroup_mk_pow_t {x : ∀ n, seq.G n} {g : M.liftSubgroup}
    (hxg : UltraGroup.mk x = g.1.1) (j : ℕ) :
    UltraGroup.mk (fun n ↦ x n ^ j) = (g ^ j).1.1 := by
  induction j with
  | zero => exact Quotient.sound (Filter.Eventually.of_forall fun _ ↦ pow_zero _)
  | succ m ih =>
    have h1 : (g ^ (m + 1)).1.1 = (g ^ m).1.1 * g.1.1 := by simp [pow_succ]
    rw [h1, ← ih, ← hxg]
    exact Quotient.sound (Filter.Eventually.of_forall fun _ ↦ pow_succ _ m)

/-- **Ultralimit Upper Bound on the Limit Gleason Norm**: if `xy n` lifts to `g : M.liftSubgroup`
and satisfies `gleasonNorm (S.B n) (xy n) ≤ α` a.e., then
`gleasonNorm M.D.U₀ (M.projL g) ≤ (2 / F.δ) * α`. -/
theorem FiniteGleasonFrame.gleasonNorm_projL_le_of_eventually_le (F : FiniteGleasonFrame S)
    {g : M.liftSubgroup} {xy : ∀ n, seq.G n} (hxy : UltraGroup.mk xy = g.1.1)
    {α : ℝ} (hα : 0 ≤ α)
    (hle : ∀ᶠ n in (ultraFilter : Filter ℕ), gleasonNorm (S.B n) (xy n) ≤ α) :
    gleasonNorm M.D.U₀ (M.projL g) ≤ (2 / F.δ) * α := by
  by_cases hα0 : α = 0
  · subst hα0
    have hlim :
        Tendsto (fun n ↦ gleasonNorm (S.B n) (xy n)) (ultraFilter : Filter ℕ) (𝓝 0) := by
      refine tendsto_const_nhds.congr' (hle.mono fun n hn ↦ ?_)
      exact (le_antisymm hn (gleasonNorm_nonneg _ _)).symm
    obtain ⟨g', hg'eq, hg'1⟩ := F.tendsto_gleasonNorm_zero_iff_projL_eq_one.mp hlim
    have heq : g = g' := Subtype.ext (Subtype.ext (hxy.symm.trans hg'eq))
    rw [heq, hg'1, gleasonNorm_one, mul_zero]
  · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    by_cases hbig : F.δ / 2 ≤ α
    · have h1 : 1 ≤ (2 / F.δ) * α := by
        have hmul := mul_le_mul_of_nonneg_left hbig
          (by have := F.δ_pos; positivity : 0 ≤ 2 / F.δ)
        have hsimp : (2 / F.δ) * (F.δ / 2) = 1 := by field_simp [ne_of_gt F.δ_pos]
        linarith
      exact ((gleasonNorm_le_escapeNorm M.D.U₀ _).trans
        (escapeNorm_le_one M.D.one_mem _)).trans h1
    · push Not at hbig
      let m : ℕ := ⌊F.δ / (2 * α)⌋₊
      have hpow : ∀ j : ℕ, j < m + 1 → (M.projL g) ^ j ∈ M.D.U₀ := fun j hj ↦ by
        have hmemB : (g ^ j).1.1 ∈ ultraSet S.B := by
          rw [← ultraGroup_mk_pow_t hxy j]
          refine (F.escape_sum.and hle).mono fun n ⟨hδn, hlen⟩ ↦ ?_
          refine mem_of_gleasonNorm_lt hδn ((gleasonNorm_pow_le (S.B n) (xy n) j).trans_lt ?_)
          have hj_le : (j : ℝ) ≤ F.δ / (2 * α) :=
            (by exact_mod_cast Nat.lt_succ_iff.mp hj : (j : ℝ) ≤ (m : ℝ)).trans
              (Nat.floor_le (by have := F.δ_pos; positivity))
          calc (j : ℝ) * gleasonNorm (S.B n) (xy n)
              ≤ (j : ℝ) * α := mul_le_mul_of_nonneg_left hlen (Nat.cast_nonneg j)
            _ ≤ (F.δ / (2 * α)) * α := mul_le_mul_of_nonneg_right hj_le (le_of_lt hα_pos)
            _ = F.δ / 2 := by field_simp [ne_of_gt hα_pos]
            _ < F.δ := by linarith [F.δ_pos]
        obtain ⟨hbd', hG₀', hUout⟩ := S.mem_Uout_of_mem_ultraSet_B (g ^ j).1.1 hmemB
        have hsub : (⟨⟨(g ^ j).1.1, hbd'⟩, hG₀'⟩ : M.liftSubgroup) = g ^ j :=
          Subtype.ext (Subtype.ext rfl)
        rw [hsub, map_pow] at hUout
        have h1 : S.Uout ⊆ M.D.U₀ := by
          simpa using S.Uout_pow_subset_U₀ (by decide : 1 ≤ 8)
        exact h1 hUout
      have hesc : gleasonNorm M.D.U₀ (M.projL g) ≤ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) :=
        (gleasonNorm_le_escapeNorm M.D.U₀ _).trans
          (escapeNorm_le_inv_of_forall_lt (Nat.succ_pos m) hpow)
      have hm_gt : F.δ / (2 * α) < ((m + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (F.δ / (2 * α))
      have hinv : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (2 / F.δ) * α := by
        have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ hmpos]
        have hmul := mul_lt_mul_of_pos_left hm_gt
          (by have := F.δ_pos; positivity : 0 < (2 / F.δ) * α)
        have hsimp : (2 / F.δ) * α * (F.δ / (2 * α)) = 1 := by
          field_simp [ne_of_gt F.δ_pos, ne_of_gt hα_pos]
        linarith
      exact hesc.trans hinv

/-- **Uniform Norm Bound for Rescaled One-Parameter Directions**: any Lie direction `X` obtained
by rescaling `u` at step `M_u n = ⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊` satisfies
`‖X‖ ≤ 2 / M.D.δ`. -/
theorem FiniteGleasonFrame.norm_oneParam_le (F : FiniteGleasonFrame S)
    {u : ∀ n, seq.G n} {X : LieSpace M.D}
    (hpos : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (u n))
    (hX : ∀ t : ℝ, ∃ g : M.liftSubgroup,
      UltraGroup.mk (fun n ↦
        u n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ)⌋) = g.1.1 ∧
      M.projL g = LieSpace.exp (t • X)) :
    ‖X‖ ≤ 2 / M.D.δ := by
  let t : ℝ := M.D.δ / (2 * (‖X‖ + 1))
  have ht_pos : 0 < t := div_pos M.D.δ_pos (by have := norm_nonneg X; linarith)
  have htX : ‖t • X‖ ≤ M.D.δ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    dsimp only [t]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by have := norm_nonneg X; linarith) (by norm_num)]
    nlinarith [M.D.δ_pos, norm_nonneg X]
  obtain ⟨g, hgeq, hgexp⟩ := hX t
  have hle : ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n)
        (u n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ)⌋) ≤
        t * (F.δ / 2) := by
    refine (S.B_props.and hpos).mono fun n ⟨⟨_, _, hBinv⟩, hpn⟩ ↦ ?_
    set Mu : ℕ := ⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊
    have hnn : 0 ≤ t * (Mu : ℝ) := mul_nonneg (le_of_lt ht_pos) (Nat.cast_nonneg Mu)
    have hfl_nn : 0 ≤ ⌊t * (Mu : ℝ)⌋ := Int.floor_nonneg.mpr hnn
    have habs : |(⌊t * (Mu : ℝ)⌋ : ℝ)| ≤ t * (Mu : ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast hfl_nn)]
      exact Int.floor_le _
    have hMu_prod : (Mu : ℝ) * gleasonNorm (S.B n) (u n) ≤ F.δ / 2 :=
      (mul_le_mul_of_nonneg_right
        (Nat.floor_le (div_nonneg (by linarith [F.δ_pos]) (le_of_lt hpn)))
        (le_of_lt hpn)).trans_eq (div_mul_cancel₀ _ (ne_of_gt hpn))
    calc gleasonNorm (S.B n) (u n ^ ⌊t * (Mu : ℝ)⌋)
        ≤ |(⌊t * (Mu : ℝ)⌋ : ℝ)| * gleasonNorm (S.B n) (u n) :=
          gleasonNorm_zpow_le hBinv _ _
      _ ≤ (t * (Mu : ℝ)) * gleasonNorm (S.B n) (u n) :=
          mul_le_mul_of_nonneg_right habs (le_of_lt hpn)
      _ = t * ((Mu : ℝ) * gleasonNorm (S.B n) (u n)) := by ring
      _ ≤ t * (F.δ / 2) := mul_le_mul_of_nonneg_left hMu_prod (le_of_lt ht_pos)
  have hup := F.gleasonNorm_projL_le_of_eventually_le hgeq
    (mul_nonneg (le_of_lt ht_pos) (by linarith [F.δ_pos])) hle
  rw [hgexp] at hup
  have hlo := LieSpace.gleasonNorm_exp_ge htX
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at hlo
  have hsimp : (2 / F.δ) * (t * (F.δ / 2)) = t := by field_simp [ne_of_gt F.δ_pos]
  rw [hsimp] at hup
  have h1 : (M.D.δ / 2) * (t * ‖X‖) ≤ t := hlo.trans hup
  have h2 : (M.D.δ / 2) * ‖X‖ ≤ 1 := by
    have : t * ((M.D.δ / 2) * ‖X‖) ≤ t * 1 := by linarith
    exact le_of_mul_le_mul_left this ht_pos
  rw [le_div_iff₀ M.D.δ_pos]
  linarith

/-- Quantitative coordinate bound for a linearly independent tuple in a real normed space. -/
theorem exists_coord_bound_of_linearIndependent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {X : Fin k → E} (hli : LinearIndependent ℝ X) :
    ∃ C : ℝ, 0 < C ∧
      ∀ a : Fin k → ℝ, ∀ i : Fin k, |a i| ≤ C * ‖∑ j : Fin k, a j • X j‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, one_pos, fun _ i ↦ Fin.elim0 i⟩
  · let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let S : Set (Fin k → ℝ) := Metric.sphere 0 1
    have hSc : IsCompact S := isCompact_sphere 0 1
    have hSne : S.Nonempty := ⟨fun _ ↦ 1, by
      rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
      have hsup : Finset.univ.sup (fun _ : Fin k ↦ (1 : NNReal)) = (1 : NNReal) := by
        refine le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) ?_
        have h0 : (⟨0, hk⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
        exact Finset.le_sup (f := fun _ : Fin k ↦ (1 : NNReal)) h0
      simp [hsup]⟩
    let g : (Fin k → ℝ) → ℝ := fun a ↦ ‖∑ j : Fin k, a j • X j‖
    have hg_cont : Continuous g := by fun_prop
    obtain ⟨a₀, ha₀S, ha₀_min⟩ := hSc.exists_isMinOn hSne hg_cont.continuousOn
    have ha₀_norm : ‖a₀‖ = 1 := by
      simpa [S, Metric.mem_sphere, dist_zero_right] using ha₀S
    have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at ha₀_norm; norm_num at ha₀_norm
    have hga₀_pos : 0 < g a₀ := by
      refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ ha₀_ne ?_)
      have hsum0 : ∑ j : Fin k, a₀ j • X j = 0 := norm_eq_zero.mp h0
      funext i
      exact Fintype.linearIndependent_iff.mp hli a₀ hsum0 i
    refine ⟨1 / g a₀, one_div_pos.mpr hga₀_pos, fun a i ↦ ?_⟩
    by_cases ha0 : a = 0
    · simp [ha0]
    · have han_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      let b : Fin k → ℝ := ‖a‖⁻¹ • a
      have hbS : b ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos han_pos, inv_mul_cancel₀ (ne_of_gt han_pos)]
      have hgb : g a₀ ≤ g b := ha₀_min hbS
      have hgb_eq : g b = ‖a‖⁻¹ * g a := by
        dsimp only [g, b]
        have hsm :
            (∑ j : Fin k, (‖a‖⁻¹ • a) j • X j) = ‖a‖⁻¹ • ∑ j : Fin k, a j • X j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [smul_smul]
        rw [hsm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos han_pos]
      rw [hgb_eq] at hgb
      have h1 : ‖a‖ * g a₀ ≤ g a := by
        have := mul_le_mul_of_nonneg_left hgb (le_of_lt han_pos)
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt han_pos), one_mul] at this
      have h2 : ‖a‖ ≤ (1 / g a₀) * g a := by
        rw [one_div_mul_eq_div, le_div_iff₀ hga₀_pos]; exact h1
      have h3 : |a i| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm a i
      exact h3.trans h2

/-- **Infinitesimal Direction Outside a Proper Subspace**: for any proper subspace
`V : Submodule ℝ (LieSpace M.D)`, there exists a sequence `g : ∀ n, seq.G n` with
`0 < gleasonNorm (S.B n) (g n) → 0` whose rescaled Lie direction `X` lies outside `V`. -/
theorem FiniteGleasonFrame.exists_infinitesimal_dir_outside (F : FiniteGleasonFrame S)
    {V : Submodule ℝ (LieSpace M.D)} (hV : V ≠ ⊤) :
    ∃ (g : ∀ n, seq.G n) (X : LieSpace M.D),
      (∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (g n)) ∧
      Tendsto (fun n ↦ gleasonNorm (S.B n) (g n)) (ultraFilter : Filter ℕ) (𝓝 0) ∧
      X ∉ V ∧
      ∀ t : ℝ, ∃ h : M.liftSubgroup,
        UltraGroup.mk (fun n ↦
          g n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (g n)⌋₊ : ℕ) : ℝ)⌋) =
          h.1.1 ∧
        M.projL h = LieSpace.exp (t • X) := by
  classical
  have hY_ex : ∃ Y : LieSpace M.D, Y ∉ V := by
    by_contra hall
    push Not at hall
    exact hV (eq_top_iff.mpr fun Y _ ↦ hall Y)
  obtain ⟨Y, hYV⟩ := hY_ex
  have hY_ne : Y ≠ 0 := fun h0 ↦ hYV (h0 ▸ V.zero_mem)
  have hYn_pos : 0 < ‖Y‖ := norm_pos_iff.mpr hY_ne
  obtain ⟨r₁, log, hr₁_pos, -, -, -, -, -, hlog_exp, -, -, -⟩ :=
    LieSpace.exists_exp_localHomeomorph M.D
  obtain ⟨rIn, hrIn_pos, hgle_exp⟩ := S.exists_gleasonNorm_le_of_projL_eq_exp
  let t₀ : ℝ := min (M.D.δ / (2 * ‖Y‖))
    (min (r₁ / ‖Y‖) ((r₁ * F.δ * rIn * M.D.δ) / (16 * ‖Y‖)))
  have ht₀_pos : 0 < t₀ := lt_min
    (div_pos M.D.δ_pos (by positivity))
    (lt_min (div_pos hr₁_pos hYn_pos)
      (div_pos (by have := F.δ_pos; have := M.D.δ_pos; positivity) (by positivity)))
  have ht₀_δ : t₀ * ‖Y‖ ≤ M.D.δ / 2 := by
    have h1 : t₀ ≤ M.D.δ / (2 * ‖Y‖) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hYn_pos)
    have hsimp : M.D.δ / (2 * ‖Y‖) * ‖Y‖ = M.D.δ / 2 := by field_simp [ne_of_gt hYn_pos]
    linarith
  have ht₀_r₁ : t₀ * ‖Y‖ ≤ r₁ := by
    have h1 : t₀ ≤ r₁ / ‖Y‖ := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hYn_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hYn_pos)] at h2
  have ht₀_lam : (16 * t₀ * ‖Y‖) / (F.δ * rIn * M.D.δ) ≤ r₁ := by
    have h1 : t₀ ≤ (r₁ * F.δ * rIn * M.D.δ) / (16 * ‖Y‖) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hden : 0 < F.δ * rIn * M.D.δ := mul_pos (mul_pos F.δ_pos hrIn_pos) M.D.δ_pos
    rw [div_le_iff₀ hden]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 16 * ‖Y‖)
    rw [div_mul_cancel₀ _ (by positivity)] at h2
    linarith
  let z₀ : M.liftSubgroup := (M.projL_surjective (LieSpace.exp (t₀ • Y))).choose
  have hz₀_proj : M.projL z₀ = LieSpace.exp (t₀ • Y) :=
    (M.projL_surjective (LieSpace.exp (t₀ • Y))).choose_spec
  let w₀ : ∀ n, seq.G n := (UltraGroup.mk_surjective z₀.1.1).choose
  have hw₀_eq : UltraGroup.mk w₀ = z₀.1.1 := (UltraGroup.mk_surjective z₀.1.1).choose_spec
  let z_seq : ℕ → M.liftSubgroup := fun m ↦
    (M.projL_surjective (LieSpace.exp ((t₀ / ((m + 1 : ℕ) : ℝ)) • Y))).choose
  have hz_proj : ∀ m, M.projL (z_seq m) = LieSpace.exp ((t₀ / ((m + 1 : ℕ) : ℝ)) • Y) :=
    fun m ↦ (M.projL_surjective _).choose_spec
  let x_seq : ℕ → ∀ n, seq.G n := fun m ↦ (UltraGroup.mk_surjective (z_seq m).1.1).choose
  have hx_eq : ∀ m, UltraGroup.mk (x_seq m) = (z_seq m).1.1 :=
    fun m ↦ (UltraGroup.mk_surjective (z_seq m).1.1).choose_spec
  let c₁ : ℝ := (F.δ * M.D.δ * t₀ * ‖Y‖) / 8
  let c₂ : ℝ := (2 * t₀ * ‖Y‖) / rIn
  have hc₁_pos : 0 < c₁ := by have := F.δ_pos; have := M.D.δ_pos; positivity
  have hc₂_pos : 0 < c₂ := by positivity
  let P : ℕ → ℕ → Prop := fun m n ↦
    c₁ / ((m + 1 : ℕ) : ℝ) < gleasonNorm (S.B n) (x_seq m n) ∧
    gleasonNorm (S.B n) (x_seq m n) ≤ c₂ / ((m + 1 : ℕ) : ℝ) ∧
    gleasonNorm (S.B n) (x_seq m n ^ (m + 1) * (w₀ n)⁻¹) < 1 / ((m + 1 : ℕ) : ℝ)
  have hP : ∀ m : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ), P m n := fun m ↦ by
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlo : ∀ᶠ n in (ultraFilter : Filter ℕ),
        c₁ / ((m + 1 : ℕ) : ℝ) < gleasonNorm (S.B n) (x_seq m n) := by
      by_contra hnot
      have hle : ∀ᶠ n in (ultraFilter : Filter ℕ),
          gleasonNorm (S.B n) (x_seq m n) ≤ c₁ / ((m + 1 : ℕ) : ℝ) :=
        (Ultrafilter.eventually_not.mpr hnot).mono fun _ h ↦ not_lt.mp h
      have hup := F.gleasonNorm_projL_le_of_eventually_le (hx_eq m)
        (div_nonneg (le_of_lt hc₁_pos) (le_of_lt hm_pos)) hle
      rw [hz_proj m] at hup
      have hnorm : ‖(t₀ / ((m + 1 : ℕ) : ℝ)) • Y‖ ≤ M.D.δ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht₀_pos hm_pos)]
        have h1 : t₀ / ((m + 1 : ℕ) : ℝ) ≤ t₀ := div_le_self (le_of_lt ht₀_pos)
          (by exact_mod_cast Nat.succ_pos m)
        exact (mul_le_mul_of_nonneg_right h1 (le_of_lt hYn_pos)).trans ht₀_δ
      have hge := LieSpace.gleasonNorm_exp_ge hnorm
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht₀_pos hm_pos)] at hge
      have hsimp : (2 / F.δ) * (c₁ / ((m + 1 : ℕ) : ℝ)) =
          (M.D.δ / 4) * (t₀ / ((m + 1 : ℕ) : ℝ) * ‖Y‖) := by
        dsimp only [c₁]; field_simp [ne_of_gt F.δ_pos, ne_of_gt hm_pos]; ring
      rw [hsimp] at hup
      have hpos_term : 0 < M.D.δ * (t₀ / ((m + 1 : ℕ) : ℝ) * ‖Y‖) :=
        mul_pos M.D.δ_pos (mul_pos (div_pos ht₀_pos hm_pos) hYn_pos)
      linarith
    have hhi : ∀ᶠ n in (ultraFilter : Filter ℕ),
        gleasonNorm (S.B n) (x_seq m n) ≤ c₂ / ((m + 1 : ℕ) : ℝ) := by
      have hR_pos : 0 < (2 * t₀ * ‖Y‖) / ((m + 1 : ℕ) : ℝ) := by positivity
      have hnorm_lt :
          ‖(t₀ / ((m + 1 : ℕ) : ℝ)) • Y‖ < (2 * t₀ * ‖Y‖) / ((m + 1 : ℕ) : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht₀_pos hm_pos),
          div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hm_pos]
        have : 0 < t₀ * ‖Y‖ := mul_pos ht₀_pos hYn_pos
        linarith
      have hgle := hgle_exp (z_seq m) (x_seq m) (hx_eq m) _ (hz_proj m) _ hR_pos hnorm_lt
      refine hgle.mono fun n hn ↦ ?_
      have heq :
          (2 * t₀ * ‖Y‖) / ((m + 1 : ℕ) : ℝ) / rIn = c₂ / ((m + 1 : ℕ) : ℝ) := by
        dsimp only [c₂]; ring
      rwa [heq] at hn
    have hpow : ∀ᶠ n in (ultraFilter : Filter ℕ),
        gleasonNorm (S.B n) (x_seq m n ^ (m + 1) * (w₀ n)⁻¹) < 1 / ((m + 1 : ℕ) : ℝ) := by
      have hmk : UltraGroup.mk (fun n ↦ x_seq m n ^ (m + 1) * (w₀ n)⁻¹) =
          (z_seq m ^ (m + 1) * z₀⁻¹).1.1 := by
        have h1 :
            (z_seq m ^ (m + 1) * z₀⁻¹).1.1 = (z_seq m ^ (m + 1)).1.1 * (z₀.1.1)⁻¹ := rfl
        rw [h1, ← ultraGroup_mk_pow_t (hx_eq m) (m + 1), ← hw₀_eq]
        rfl
      have hproj1 : M.projL (z_seq m ^ (m + 1) * z₀⁻¹) = 1 := by
        rw [map_mul, map_pow, map_inv, hz_proj m, hz₀_proj, ← LieSpace.exp_nsmul_pow, smul_smul,
          mul_div_cancel₀ _ (ne_of_gt hm_pos), mul_inv_cancel]
      have hlim0 := F.tendsto_gleasonNorm_zero_iff_projL_eq_one.mpr ⟨_, hmk, hproj1⟩
      exact ((Metric.tendsto_nhds.mp hlim0) (1 / ((m + 1 : ℕ) : ℝ))
        (one_div_pos.mpr hm_pos)).mono
        fun n hn ↦ by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
    exact (hlo.and (hhi.and hpow)).mono fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩
  obtain ⟨d, hd_top, hd_P⟩ := exists_ultraFilter_diag hP
  let g : ∀ n, seq.G n := fun n ↦ x_seq (d n) n
  have hg_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (g n) :=
    hd_P.mono fun n hn ↦ lt_trans (div_pos hc₁_pos (by positivity)) hn.1
  have hg_lim :
      Tendsto (fun n ↦ gleasonNorm (S.B n) (g n)) (ultraFilter : Filter ℕ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (c₂ / ε)
    refine ((hd_top k).and hd_P).mono fun n ⟨hkd, hn⟩ ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)]
    have hkdR : (k : ℝ) < ((d n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hkd
    have hdiv : c₂ / ((d n + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((d n + 1 : ℕ) : ℝ))]
      have h1 : c₂ < ε * (k : ℝ) := by have := (div_lt_iff₀ hε).mp hk; linarith
      nlinarith
    exact lt_of_le_of_lt hn.2.1 hdiv
  obtain ⟨X, -, hMg_top, hX⟩ := F.exists_oneParam_of_gleasonNorm_tendsto_zero hg_pos hg_lim
  have hX_norm : ‖X‖ ≤ 2 / M.D.δ := F.norm_oneParam_le hg_pos hX
  let Mg : ℕ → ℕ := fun n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (g n)⌋₊
  have hMg_prod := rescale_prod_bounds_ultra F hg_pos hg_lim
  have hMg_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mg n : ℝ) :=
    (tendsto_atTop.mp hMg_top 1).mono fun _ h ↦ by linarith
  let lam_lo : ℝ := c₁ / (F.δ / 2)
  let lam_hi : ℝ := c₂ / (F.δ / 4)
  have hlam_lo_pos : 0 < lam_lo := div_pos hc₁_pos (by linarith [F.δ_pos])
  have hratio_mem : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ((d n + 1 : ℕ) : ℝ) / (Mg n : ℝ) ∈ Set.Icc lam_lo lam_hi := by
    refine (hd_P.and (hMg_prod.and (hMg_pos.and hg_pos))).mono
      fun n ⟨⟨hlo, hhi, _⟩, ⟨hM_lo, hM_hi⟩, hMp, hgp⟩ ↦ ?_
    have hdpos : (0 : ℝ) < ((d n + 1 : ℕ) : ℝ) := by positivity
    have hc1_le : c₁ < ((d n + 1 : ℕ) : ℝ) * gleasonNorm (S.B n) (g n) := by
      have := (div_lt_iff₀ hdpos).mp hlo; linarith
    have hc2_ge : ((d n + 1 : ℕ) : ℝ) * gleasonNorm (S.B n) (g n) ≤ c₂ := by
      have := (le_div_iff₀ hdpos).mp hhi; linarith
    constructor
    · dsimp only [lam_lo]
      rw [div_le_div_iff₀ (by linarith [F.δ_pos]) hMp]
      have h1 : c₁ * ((Mg n : ℝ) * gleasonNorm (S.B n) (g n)) ≤
          ((d n + 1 : ℕ) : ℝ) * (F.δ / 2) * gleasonNorm (S.B n) (g n) := by
        nlinarith [F.δ_pos]
      exact le_of_mul_le_mul_right (by linarith) hgp
    · dsimp only [lam_hi]
      rw [div_le_div_iff₀ hMp (by linarith [F.δ_pos])]
      have h1 : ((d n + 1 : ℕ) : ℝ) * (F.δ / 4) * gleasonNorm (S.B n) (g n) ≤
          c₂ * ((Mg n : ℝ) * gleasonNorm (S.B n) (g n)) := by
        nlinarith [F.δ_pos]
      exact le_of_mul_le_mul_right (by linarith) hgp
  obtain ⟨lam, hlam_Icc, hlam_lim⟩ :=
    exists_tendsto_ultraFilter_of_isCompact isCompact_Icc hratio_mem
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam_lo_pos hlam_Icc.1
  have hlam_norm : ‖lam • X‖ ≤ r₁ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
    calc lam * ‖X‖ ≤ lam_hi * (2 / M.D.δ) :=
          mul_le_mul hlam_Icc.2 hX_norm (norm_nonneg X) (le_trans (le_of_lt hlam_pos) hlam_Icc.2)
      _ = (16 * t₀ * ‖Y‖) / (F.δ * rIn * M.D.δ) := by
          dsimp only [lam_hi, c₂]
          field_simp [ne_of_gt F.δ_pos, ne_of_gt hrIn_pos, ne_of_gt M.D.δ_pos]
          ring
      _ ≤ r₁ := ht₀_lam
  have hratio_int : Tendsto (fun n ↦ ((((d n + 1 : ℕ) : ℤ) : ℝ)) / (Mg n : ℝ))
      (ultraFilter : Filter ℕ) (𝓝 lam) := by
    simpa only [Int.cast_natCast] using hlam_lim
  obtain ⟨h₁, hh₁_eq, hh₁_proj⟩ :=
    F.projL_zpow_of_tendsto_ratio hg_pos hMg_top (hX lam) hratio_int
  have hdiff_lim : Tendsto (fun n ↦ gleasonNorm (S.B n) (g n ^ (d n + 1) * (w₀ n)⁻¹))
      (ultraFilter : Filter ℕ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    refine ((hd_top k).and hd_P).mono fun n ⟨hkd, hn⟩ ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)]
    have hkdR : (k : ℝ) < ((d n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hkd
    have hdiv : 1 / ((d n + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((d n + 1 : ℕ) : ℝ))]
      have h1 : 1 < ε * (k : ℝ) := by have := (div_lt_iff₀ hε).mp hk; linarith
      nlinarith
    exact lt_trans hn.2.2 hdiv
  obtain ⟨h₂, hh₂_eq, hh₂_proj⟩ :=
    F.tendsto_gleasonNorm_zero_iff_projL_eq_one.mp hdiff_lim
  have hh_rel : h₁ * z₀⁻¹ = h₂ := by
    apply Subtype.ext; apply Subtype.ext
    change h₁.1.1 * (z₀.1.1)⁻¹ = h₂.1.1
    rw [← hh₁_eq, ← hw₀_eq, ← hh₂_eq]
    refine Quotient.sound (Filter.Eventually.of_forall fun n ↦ ?_)
    change g n ^ ((d n + 1 : ℕ) : ℤ) * (w₀ n)⁻¹ = g n ^ (d n + 1) * (w₀ n)⁻¹
    rw [zpow_natCast]
  have hexp_eq : LieSpace.exp (lam • X) = LieSpace.exp (t₀ • Y) := by
    have h1 : M.projL h₁ * (M.projL z₀)⁻¹ = 1 := by
      rw [← map_inv, ← map_mul, hh_rel, hh₂_proj]
    rw [hh₁_proj, hz₀_proj] at h1
    exact eq_of_mul_inv_eq_one h1
  have hvec_eq : lam • X = t₀ • Y := by
    have h1 : lam • X ∈ Metric.closedBall (0 : LieSpace M.D) r₁ := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    have h2 : t₀ • Y ∈ Metric.closedBall (0 : LieSpace M.D) r₁ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht₀_pos]
      exact ht₀_r₁
    have := congrArg log hexp_eq
    rwa [hlog_exp _ h1, hlog_exp _ h2] at this
  have hXV : X ∉ V := fun hXmem ↦ by
    have htY : t₀ • Y ∈ V := hvec_eq ▸ V.smul_mem lam hXmem
    have hYmem : Y ∈ V := by
      have : t₀⁻¹ • (t₀ • Y) = Y := by
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ht₀_pos), one_smul]
      rw [← this]
      exact V.smul_mem t₀⁻¹ htY
    exact hYV hYmem
  exact ⟨g, X, hg_pos, hg_lim, hXV, hX⟩

end RescalingHelpers

end Group
