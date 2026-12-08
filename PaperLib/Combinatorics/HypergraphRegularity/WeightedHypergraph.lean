module

public import PaperLib.Combinatorics.HypergraphRegularity.Container

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Weighted Uniform Hypergraphs

Weighted `r`-uniform hypergraphs, double-counting, subtype pullback, indicator bridge,
and the `r = 1` base case (`exists_weightedContainer_one`).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

variable {V : Type*}

/-- Total weight of `w`. -/
def totalWeight [Fintype V] (w : Finset V → ℕ) : ℕ :=
  ∑ e : Finset V, w e

/-- Unfolding of `totalWeight`. -/
lemma totalWeight_def [Fintype V] (w : Finset V → ℕ) :
    totalWeight w = ∑ e : Finset V, w e := by rfl

/-- `totalWeight` of zero. -/
@[simp] lemma totalWeight_zero [Fintype V] :
    totalWeight (fun _ : Finset V ↦ 0) = 0 := by simp [totalWeight]

/-- `r`-uniformity of `w`. -/
def IsUniformWeight (r : ℕ) (w : Finset V → ℕ) : Prop :=
  ∀ e : Finset V, 0 < w e → #e = r

/-- `IsUniformWeight` equivalence. -/
lemma isUniformWeight_iff {r : ℕ} {w : Finset V → ℕ} :
    IsUniformWeight r w ↔ ∀ e : Finset V, 0 < w e → #e = r := Iff.rfl

/-- Edge size of `IsUniformWeight`. -/
lemma IsUniformWeight.card_eq {r : ℕ} {w : Finset V → ℕ}
    (hw : IsUniformWeight r w) {e : Finset V} (he : 0 < w e) : #e = r := hw e he

/-- `IsUniformWeight` of zero. -/
@[simp] lemma isUniformWeight_zero (r : ℕ) :
    IsUniformWeight r (fun _ : Finset V ↦ 0) := by simp [IsUniformWeight]

/-- Strong independence in `w`. -/
def IsWeightIndep (w : Finset V → ℕ) (I : Finset V) : Prop :=
  ∀ e : Finset V, 0 < w e → ¬ e ⊆ I

/-- Unfolding of `IsWeightIndep`. -/
lemma isWeightIndep_def (w : Finset V → ℕ) (I : Finset V) :
    IsWeightIndep w I = (∀ e : Finset V, 0 < w e → ¬ e ⊆ I) := by rfl

/-- `IsWeightIndep` equivalence. -/
lemma isWeightIndep_iff {w : Finset V → ℕ} {I : Finset V} :
    IsWeightIndep w I ↔ ∀ e : Finset V, 0 < w e → ¬ e ⊆ I := Iff.rfl

/-- Edge exclusion of `IsWeightIndep`. -/
lemma IsWeightIndep.not_subset {w : Finset V → ℕ} {I : Finset V}
    (hI : IsWeightIndep w I) {e : Finset V} (he : 0 < w e) : ¬ e ⊆ I := hI e he

/-- `IsWeightIndep` of zero. -/
@[simp] lemma isWeightIndep_zero (I : Finset V) :
    IsWeightIndep (fun _ : Finset V ↦ 0) I := by simp [IsWeightIndep]

/-- Restriction of `w` to `U`. -/
def restrictWeight [DecidableEq V] (w : Finset V → ℕ) (U : Finset V) : Finset V → ℕ :=
  fun e ↦ if e ⊆ U then w e else 0

/-- Evaluation of `restrictWeight`. -/
@[simp] lemma restrictWeight_apply [DecidableEq V] (w : Finset V → ℕ) (U e : Finset V) :
    restrictWeight w U e = if e ⊆ U then w e else 0 := by rfl

/-- Indicator weight of `H`. -/
def indicatorWeight [DecidableEq V] {r : ℕ} (H : UniformHypergraph r V) : Finset V → ℕ :=
  fun e ↦ if e ∈ H.edges then 1 else 0

/-- Evaluation of `indicatorWeight`. -/
@[simp] lemma indicatorWeight_apply [DecidableEq V] {r : ℕ}
    (H : UniformHypergraph r V) (e : Finset V) :
    indicatorWeight H e = if e ∈ H.edges then 1 else 0 := by rfl

/-- Pullback of `w` to `U`. -/
def pullbackWeight (w : Finset V → ℕ) (U : Finset V) : Finset {v : V // v ∈ U} → ℕ :=
  fun e ↦ w (e.map ⟨Subtype.val, Subtype.val_injective⟩)

/-- Evaluation of `pullbackWeight`. -/
@[simp] lemma pullbackWeight_apply (w : Finset V → ℕ) (U : Finset V)
    (e : Finset {v : V // v ∈ U}) :
    pullbackWeight w U e = w (e.map ⟨Subtype.val, Subtype.val_injective⟩) := by rfl

/-- Monotonicity of `totalWeight`. -/
lemma totalWeight_le_of_le [Fintype V] {w₁ w₂ : Finset V → ℕ}
    (hle : ∀ e, w₁ e ≤ w₂ e) : totalWeight w₁ ≤ totalWeight w₂ :=
  sum_le_sum fun e _ ↦ hle e

/-- Positive `totalWeight` implies `0 < Fintype.card V`. -/
lemma card_pos_of_totalWeight_pos [Fintype V] {r : ℕ} {w : Finset V → ℕ}
    (hr : 1 ≤ r) (hunif : IsUniformWeight r w) (hw : 0 < totalWeight w) :
    0 < Fintype.card V := by
  obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero hw.ne'
  obtain ⟨v, _⟩ := card_pos.mp (by rw [hunif e (Nat.pos_of_ne_zero he)]; omega : 0 < #e)
  exact Fintype.card_pos_iff.mpr ⟨v⟩

/-- `pullbackWeight` preserves `IsUniformWeight`. -/
lemma isUniformWeight_pullbackWeight {r : ℕ} {w : Finset V → ℕ}
    (hunif : IsUniformWeight r w) (U : Finset V) :
    IsUniformWeight r (pullbackWeight w U) :=
  fun _ he ↦ by simpa using hunif _ he

/-- `pullbackWeight` preserves `IsWeightIndep`. -/
lemma isWeightIndep_pullbackWeight [DecidableEq V] {w : Finset V → ℕ}
    {I U : Finset V} (hI : IsWeightIndep w I) :
    IsWeightIndep (pullbackWeight w U) (I.subtype (· ∈ U)) :=
  fun _ he hs ↦ hI _ he fun _ hv ↦
    let ⟨_, hu, h⟩ := mem_map.mp hv; h ▸ mem_subtype.mp (hs hu)

/-- `indicatorWeight` is `r`-uniform. -/
lemma isUniformWeight_indicatorWeight [DecidableEq V] {r : ℕ}
    (H : UniformHypergraph r V) : IsUniformWeight r (indicatorWeight H) := by
  intro e he; simp only [indicatorWeight] at he; split_ifs at he with h
  exacts [H.edge_card e h, by omega]

/-- `IsWeightIndep` of `indicatorWeight`. -/
@[simp] lemma isWeightIndep_indicatorWeight_iff [DecidableEq V] {r : ℕ}
    (H : UniformHypergraph r V) (I : Finset V) :
    IsWeightIndep (indicatorWeight H) I ↔ H.IsWeakIndep I := by
  rw [isWeightIndep_def, isWeakIndep_iff]
  refine ⟨fun h e he ↦ h e (by simp [he]), fun h e he ↦ ?_⟩
  simp only [indicatorWeight] at he; split_ifs at he with hm
  exacts [h e hm, by omega]

section FintypeDec

variable [Fintype V] [DecidableEq V]

/-- Codegree of `T` in `w`. -/
def weightCodegree (w : Finset V → ℕ) (T : Finset V) : ℕ :=
  ∑ e ∈ (univ : Finset (Finset V)).filter (T ⊆ ·), w e

/-- Unfolding of `weightCodegree`. -/
lemma weightCodegree_def (w : Finset V → ℕ) (T : Finset V) :
    weightCodegree w T = ∑ e ∈ (univ : Finset (Finset V)).filter (T ⊆ ·), w e := by rfl

/-- `weightCodegree` of zero. -/
@[simp] lemma weightCodegree_zero (T : Finset V) :
    weightCodegree (fun _ : Finset V ↦ 0) T = 0 := by simp [weightCodegree]

/-- `(K, τ)`-codegree bound for `w`. -/
def IsWeightBounded (r : ℕ) (w : Finset V → ℕ) (K τ : ℝ) : Prop :=
  IsUniformWeight r w ∧
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ T : Finset V, #T = ℓ →
      (weightCodegree w T : ℝ) * (Fintype.card V : ℝ) ≤
        K * τ ^ (ℓ - 1) * (totalWeight w : ℝ)

/-- `IsWeightBounded` equivalence. -/
lemma isWeightBounded_iff {r : ℕ} {w : Finset V → ℕ} {K τ : ℝ} :
    IsWeightBounded r w K τ ↔
      IsUniformWeight r w ∧
        ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ T : Finset V, #T = ℓ →
          (weightCodegree w T : ℝ) * (Fintype.card V : ℝ) ≤
            K * τ ^ (ℓ - 1) * (totalWeight w : ℝ) := Iff.rfl

/-- `IsUniformWeight` from `IsWeightBounded`. -/
lemma IsWeightBounded.isUniformWeight {r : ℕ}
    {w : Finset V → ℕ} {K τ : ℝ} (hbdd : IsWeightBounded r w K τ) :
    IsUniformWeight r w := hbdd.1

/-- Codegree bound from `IsWeightBounded`. -/
lemma IsWeightBounded.codegree_le {r : ℕ}
    {w : Finset V → ℕ} {K τ : ℝ} (hbdd : IsWeightBounded r w K τ)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓr : ℓ ≤ r) {T : Finset V} (hT : #T = ℓ) :
    (weightCodegree w T : ℝ) * (Fintype.card V : ℝ) ≤
      K * τ ^ (ℓ - 1) * (totalWeight w : ℝ) := hbdd.2 ℓ hℓ1 hℓr T hT

/-- Monotonicity of `weightCodegree`. -/
lemma weightCodegree_le_of_le {w₁ w₂ : Finset V → ℕ}
    (hle : ∀ e, w₁ e ≤ w₂ e) (T : Finset V) :
    weightCodegree w₁ T ≤ weightCodegree w₂ T :=
  sum_le_sum fun e _ ↦ hle e

/-- Edge weight bound via `weightCodegree`. -/
lemma le_weightCodegree_of_subset (w : Finset V → ℕ)
    {T e : Finset V} (hTe : T ⊆ e) : w e ≤ weightCodegree w T :=
  single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) (mem_filter.mpr ⟨mem_univ e, hTe⟩)

/-- Double counting of `j`-subset `weightCodegree`. -/
lemma sum_weightCodegree_powersetCard {r j : ℕ}
    {w : Finset V → ℕ} (hunif : IsUniformWeight r w) :
    ∑ T ∈ (univ : Finset V).powersetCard j, weightCodegree w T =
      r.choose j * totalWeight w := by
  simp_rw [weightCodegree, sum_filter]
  rw [sum_comm, totalWeight, mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases h : w e = 0
  · simp [h]
  · rw [← sum_filter, sum_const, smul_eq_mul,
      ← hunif e (Nat.pos_of_ne_zero h), ← card_powersetCard]
    congr 2; ext T; simp [and_comm]

/-- Sum of vertex `weightCodegree`. -/
lemma sum_weightCodegree_singleton {r : ℕ}
    {w : Finset V → ℕ} (hunif : IsUniformWeight r w) :
    ∑ v : V, weightCodegree w {v} = r * totalWeight w := by
  rw [← Nat.choose_one_right r, ← sum_weightCodegree_powersetCard hunif]
  exact sum_bij (fun v _ ↦ {v}) (fun v _ ↦ by simp) (fun _ _ _ _ h ↦ singleton_injective h)
    (fun T hT ↦
      let ⟨v, hv⟩ := card_eq_one.mp (mem_powersetCard.mp hT).2; ⟨v, mem_univ _, hv.symm⟩)
    (fun _ _ ↦ rfl)

/-- Weight lost by `restrictWeight`. -/
lemma totalWeight_sub_restrictWeight_le (w : Finset V → ℕ) (U : Finset V) :
    totalWeight w - totalWeight (restrictWeight w U) ≤
      ∑ v ∈ univ \ U, weightCodegree w {v} := by
  rw [show totalWeight w - totalWeight (restrictWeight w U) =
      ∑ e : Finset V, if ¬ e ⊆ U then w e else 0 from Nat.sub_eq_of_eq_add <| by
    rw [totalWeight, totalWeight, ← sum_add_distrib]
    exact sum_congr rfl fun e _ ↦ by simp only [restrictWeight]; split_ifs <;> omega]
  simp_rw [weightCodegree, sum_filter, singleton_subset_iff]
  rw [sum_comm]
  refine sum_le_sum fun e _ ↦ ?_
  by_cases h : e ⊆ U
  · simp [h]
  · obtain ⟨v, hv, hU⟩ := not_subset.mp h
    simpa [h, hv] using single_le_sum (f := fun u ↦ if u ∈ e then w e else 0)
      (fun _ _ ↦ Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ v, hU⟩)

/-- Lower bound `1 / max 1 K ≤ τ * Fintype.card V`. -/
lemma inv_max_le_tau_mul_card {r : ℕ}
    {w : Finset V → ℕ} {K τ : ℝ} (hr : 2 ≤ r) (hK : 0 < K) (hτ : 0 < τ)
    (hw : 0 < totalWeight w) (hbdd : IsWeightBounded r w K τ) :
    1 / max 1 K ≤ τ * (Fintype.card V : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card V :=
    Nat.cast_pos.mpr (card_pos_of_totalWeight_pos (by omega) hbdd.1 hw)
  have hE : (0 : ℝ) < totalWeight w := Nat.cast_pos.mpr hw
  have hch : ((Fintype.card V).choose r : ℝ) ≤ (Fintype.card V : ℝ) ^ r := by
    exact_mod_cast ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)).trans_eq
      (Nat.descFactorial_eq_factorial_mul_choose _ _).symm).trans (Nat.descFactorial_le_pow _ _)
  have h1 : 1 ≤ K * (τ * Fintype.card V) ^ (r - 1) := by
    refine le_of_mul_le_mul_right (a := (totalWeight w : ℝ) * Fintype.card V) ?_ (by positivity)
    calc 1 * ((totalWeight w : ℝ) * Fintype.card V)
        = ∑ e ∈ (univ : Finset V).powersetCard r, (w e : ℝ) * Fintype.card V := by
          rw [one_mul, totalWeight, Nat.cast_sum, sum_mul]
          refine (sum_subset (subset_univ _) fun e _ he ↦ ?_).symm
          simp [Nat.eq_zero_of_not_pos fun h ↦
            he (mem_powersetCard.mpr ⟨subset_univ _, hbdd.1 e h⟩)]
      _ ≤ ∑ _e ∈ (univ : Finset V).powersetCard r, K * τ ^ (r - 1) * totalWeight w :=
          sum_le_sum fun e he ↦ (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (le_weightCodegree_of_subset w Subset.rfl)) hN.le).trans
            (hbdd.2 r (by omega) le_rfl e (mem_powersetCard.mp he).2)
      _ = ((Fintype.card V).choose r : ℝ) * (K * τ ^ (r - 1) * totalWeight w) := by
          rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ) ^ r * (K * τ ^ (r - 1) * totalWeight w) := by gcongr
      _ = K * (τ * Fintype.card V) ^ (r - 1) * ((totalWeight w : ℝ) * Fintype.card V) := by
          rw [show (Fintype.card V : ℝ) ^ r = (Fintype.card V : ℝ) ^ (r - 1) * Fintype.card V by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)], mul_pow]; ring
  by_cases hge : 1 ≤ τ * Fintype.card V
  · exact ((div_le_one (by positivity)).mpr (le_max_left 1 K)).trans hge
  · have hpow : (τ * Fintype.card V) ^ (r - 1) ≤ τ * Fintype.card V := by
      simpa only [pow_one] using pow_le_pow_of_le_one (by positivity) (le_of_not_ge hge)
        (by omega : 1 ≤ r - 1)
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact h1.trans (mul_le_mul (le_max_right 1 K) hpow (by positivity) (by positivity))

/-- Lower bound `Fintype.card V ≤ K * τ ^ j * totalWeight w`. -/
lemma card_le_K_mul_tau_pow_totalWeight {r j : ℕ}
    {w : Finset V → ℕ} {K τ : ℝ} (hj1 : 1 ≤ j) (hjr : j ≤ r - 1) (hw : 0 < totalWeight w)
    (hbdd : IsWeightBounded r w K τ) :
    (Fintype.card V : ℝ) ≤ K * τ ^ j * (totalWeight w : ℝ) := by
  obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero hw.ne'
  obtain ⟨T, hTe, hT⟩ := exists_subset_card_eq
    (by rw [hbdd.1 e (Nat.pos_of_ne_zero he)]; omega : j + 1 ≤ #e)
  have h1 : (1 : ℝ) ≤ weightCodegree w T := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.pos_of_ne_zero he)).trans
      (le_weightCodegree_of_subset w hTe)
  have hbd := hbdd.2 (j + 1) (by omega) (by omega) T hT
  simp only [Nat.add_sub_cancel] at hbd
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

/-- `totalWeight` of restricted `pullbackWeight`. -/
lemma totalWeight_restrictWeight_pullbackWeight (w : Finset V → ℕ) (U : Finset V)
    (C : Finset {v : V // v ∈ U}) :
    totalWeight (restrictWeight (pullbackWeight w U) C) =
      totalWeight (restrictWeight w (C.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  simp only [totalWeight, restrictWeight, ← sum_filter]
  refine sum_bij (fun e _ ↦ e.map ⟨Subtype.val, Subtype.val_injective⟩)
    (fun e he ↦ mem_filter.mpr ⟨mem_univ _, map_subset_map.mpr (mem_filter.mp he).2⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective _ h) (fun e he ↦ ?_) (fun _ _ ↦ rfl)
  refine ⟨e.subtype (· ∈ U), mem_filter.mpr ⟨mem_univ _, fun u hu ↦ ?_⟩, ?_⟩
  · obtain ⟨_, hw', h⟩ := mem_map.mp ((mem_filter.mp he).2 (mem_subtype.mp hu))
    exact Subtype.ext h ▸ hw'
  · ext v; simp only [mem_map, mem_subtype, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hu, fun hv ↦
      let ⟨⟨_, hu⟩, _, h⟩ := mem_map.mp ((mem_filter.mp he).2 hv)
      ⟨⟨v, h ▸ hu⟩, hv, rfl⟩⟩

/-- `totalWeight` of `pullbackWeight`. -/
lemma totalWeight_pullbackWeight (w : Finset V → ℕ) (U : Finset V) :
    totalWeight (pullbackWeight w U) = totalWeight (restrictWeight w U) := by
  simpa only [show restrictWeight (pullbackWeight w U) univ = pullbackWeight w U by
      ext e; simp only [restrictWeight, subset_univ, ↓reduceIte],
    show (univ : Finset {v : V // v ∈ U}).map ⟨Subtype.val, Subtype.val_injective⟩ = U by
      ext v; simp] using totalWeight_restrictWeight_pullbackWeight w U univ

/-- `weightCodegree` bound for `pullbackWeight`. -/
lemma weightCodegree_pullbackWeight_le (w : Finset V → ℕ) (U : Finset V)
    (T : Finset {v : V // v ∈ U}) :
    weightCodegree (pullbackWeight w U) T ≤
      weightCodegree w (T.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [weightCodegree, weightCodegree]
  simp_rw [pullbackWeight]
  rw [← sum_image (g := map ⟨Subtype.val, Subtype.val_injective⟩)
    fun _ _ _ _ h ↦ Finset.map_injective _ h]
  refine sum_le_sum_of_subset fun e he ↦ ?_
  obtain ⟨e', he', rfl⟩ := mem_image.mp he
  exact mem_filter.mpr ⟨mem_univ _, map_subset_map.mpr (mem_filter.mp he').2⟩

/-- `IsWeightBounded` for `pullbackWeight`. -/
lemma isWeightBounded_pullbackWeight {r : ℕ}
    {w : Finset V → ℕ} {K τ ε : ℝ} (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hε : 0 < ε)
    (hbdd : IsWeightBounded r w K τ) (U : Finset V)
    (hdense : ε * (totalWeight w : ℝ) ≤ (totalWeight (restrictWeight w U) : ℝ)) :
    IsWeightBounded r (pullbackWeight w U) (K / ε) τ := by
  refine ⟨isUniformWeight_pullbackWeight hbdd.1 U, fun ℓ hℓ1 hℓr T hT ↦ ?_⟩
  let T' := T.map ⟨Subtype.val, Subtype.val_injective⟩
  calc (weightCodegree (pullbackWeight w U) T : ℝ) * Fintype.card {v : V // v ∈ U}
      ≤ (weightCodegree w T' : ℝ) * Fintype.card V := by
        gcongr
        · exact_mod_cast weightCodegree_pullbackWeight_le w U T
        · rw [Fintype.card_coe]; exact_mod_cast card_le_univ U
    _ ≤ K * τ ^ (ℓ - 1) * totalWeight w := hbdd.2 ℓ hℓ1 hℓr _ (by simpa [T'] using hT)
    _ ≤ K * τ ^ (ℓ - 1) * (totalWeight (pullbackWeight w U) / ε) := by
        gcongr; rw [totalWeight_pullbackWeight, le_div_iff₀ hε]; linarith
    _ = K / ε * τ ^ (ℓ - 1) * totalWeight (pullbackWeight w U) := by ring

/-- `totalWeight` of `indicatorWeight`. -/
@[simp] lemma totalWeight_indicatorWeight {r : ℕ} (H : UniformHypergraph r V) :
    totalWeight (indicatorWeight H) = #H.edges := by
  simp [totalWeight, indicatorWeight]

/-- `weightCodegree` of `indicatorWeight`. -/
@[simp] lemma weightCodegree_indicatorWeight {r : ℕ}
    (H : UniformHypergraph r V) (T : Finset V) :
    weightCodegree (indicatorWeight H) T = H.codegree T := by
  simp only [weightCodegree, codegree_def, indicatorWeight, sum_boole, Nat.cast_id]
  congr 1; ext e; simp [and_comm]

/-- `IsWeightBounded` for `indicatorWeight`. -/
lemma isWeightBounded_indicatorWeight {r : ℕ}
    {H : UniformHypergraph r V} {K τ : ℝ} (hH : H.IsCodegreeBounded K τ) :
    IsWeightBounded r (indicatorWeight H) K τ :=
  ⟨isUniformWeight_indicatorWeight H, fun ℓ h1 hr T hT ↦ by
    simpa using (isCodegreeBounded_iff.mp hH) ℓ h1 hr T hT⟩

/-- `totalWeight` of restricted `indicatorWeight`. -/
@[simp] lemma totalWeight_restrictWeight_indicatorWeight {r : ℕ}
    (H : UniformHypergraph r V) (C : Finset V) :
    totalWeight (restrictWeight (indicatorWeight H) C) = #(H.induce C).edges := by
  rw [totalWeight, edges_induce]
  simp only [restrictWeight, indicatorWeight, ← ite_and, sum_boole, Nat.cast_id]
  congr 1; ext e; simp [and_comm]

/-- Base case `r = 1` weighted container theorem. -/
theorem exists_weightedContainer_one (w : Finset V → ℕ) (hunif : IsUniformWeight 1 w) :
    ∃ g : (Fin 0 → Finset V) → Finset V,
      ∀ I : Finset V, IsWeightIndep w I →
        I ⊆ g Fin.elim0 ∧ totalWeight (restrictWeight w (g Fin.elim0)) = 0 := by
  refine ⟨fun _ ↦ univ.filter fun v ↦ w {v} = 0, fun I hI ↦ ⟨fun v hv ↦ ?_, ?_⟩⟩
  · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra h; exact hI {v} (Nat.pos_of_ne_zero h) (singleton_subset_iff.mpr hv)
  · refine sum_eq_zero fun e _ ↦ ?_
    simp only [restrictWeight]; split_ifs with h
    · by_contra hne
      obtain ⟨v, rfl⟩ := card_eq_one.mp (hunif e (Nat.pos_of_ne_zero hne))
      exact hne (mem_filter.mp (h (mem_singleton_self v))).2
    · rfl

end FintypeDec

end TauCeti.UniformHypergraph
