module

public import PaperLib.Probability.RandomMatrixUniversality.IsotropicExpansion
import Mathlib.Probability.Independence.Integration

/-!
# Odd-Degree Power Counting and Isotropic Good-Event Infrastructure

Universal odd-degree single-block power-counting theorem for independent centered variables,
together with the `IndepOf (upperTouchSet i)` isotropic good event `isoGoodSet`, the main term
`isoMainTerm`, the denominator lower bound `norm_isoDiagDenom_ge_im`, and associated measurability
and coordinate-independence lemmas.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 2: Universal odd-degree single-block power-counting theorem -/

section OddPowerCounting

/-- Optional complex conjugation: `isoMaybeConj false x = x`, `isoMaybeConj true x = star x`. -/
@[expose] def isoMaybeConj (b : Bool) (x : ℂ) : ℂ := if b then star x else x

@[simp] theorem isoMaybeConj_false (x : ℂ) : isoMaybeConj false x = x := rfl

@[simp] theorem isoMaybeConj_true (x : ℂ) : isoMaybeConj true x = star x := rfl

theorem norm_isoMaybeConj (b : Bool) (x : ℂ) : ‖isoMaybeConj b x‖ = ‖x‖ := by
  cases b <;> simp

theorem measurable_isoMaybeConj (b : Bool) : Measurable (isoMaybeConj b) := by
  cases b
  · exact measurable_id
  · exact Complex.continuous_conj.measurable

theorem integral_isoMaybeConj_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℂ} (hmean : ∫ ω, X ω ∂P = 0) (b : Bool) :
    ∫ ω, isoMaybeConj b (X ω) ∂P = 0 := by
  cases b
  · simpa using hmean
  · change ∫ ω, starRingEnd ℂ (X ω) ∂P = 0
    rw [integral_conj, hmean, map_zero]

private def isoCanon {ι : Type*} [DecidableEq ι] {n : ℕ} (f : Fin n → ι) (t : Fin n) : Fin n :=
  (Finset.univ.filter fun s : Fin n ↦ f s = f t).min'
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

private lemma isoCanon_apply_eq {ι : Type*} [DecidableEq ι] {n : ℕ} (f : Fin n → ι) (t : Fin n) :
    f (isoCanon f t) = f t :=
  (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter fun s : Fin n ↦ f s = f t) _)).2

private lemma isoCanon_eq_iff {ι : Type*} [DecidableEq ι] {n : ℕ} (f : Fin n → ι) (s t : Fin n) :
    isoCanon f s = isoCanon f t ↔ f s = f t := by
  constructor
  · intro h; rw [← isoCanon_apply_eq f s, ← isoCanon_apply_eq f t, h]
  · intro h; dsimp [isoCanon]; congr 1; ext r; simp [h]

private lemma integrable_finset_prod_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℂ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (S : Finset ι) (g : ι → ℂ → ℂ) (hg : ∀ i ∈ S, Measurable (g i))
    (hint : ∀ i ∈ S, Integrable (fun ω ↦ g i (X i ω)) P) :
    Integrable (fun ω ↦ ∏ i ∈ S, g i (X i ω)) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hprod_eq : (fun ω ↦ ∏ i ∈ insert a s, g i (X i ω)) =
          fun ω ↦ g a (X a ω) * ∏ i ∈ s, g i (X i ω) :=
        funext fun ω ↦ Finset.prod_insert ha
      rw [hprod_eq]
      have hdisj : Disjoint ({a} : Finset ι) s := Finset.disjoint_singleton_left.mpr ha
      have hind_sub := hindep.indepFun_finset ({a} : Finset ι) s hdisj hmeas
      let φ₁ : (({a} : Finset ι) → ℂ) → ℂ := fun u ↦ g a (u ⟨a, Finset.mem_singleton_self a⟩)
      let φ₂ : (s → ℂ) → ℂ := fun u ↦ ∏ i : s, g i.1 (u i)
      have hφ₁ : Measurable φ₁ :=
        (hg a (Finset.mem_insert_self a s)).comp (measurable_pi_apply _)
      have hφ₂ : Measurable φ₂ :=
        Finset.measurable_prod _ fun i _ ↦
          (hg i.1 (Finset.mem_insert_of_mem i.2)).comp (measurable_pi_apply _)
      have hind_mul : IndepFun (fun ω ↦ g a (X a ω)) (fun ω ↦ ∏ i ∈ s, g i (X i ω)) P := by
        have h := hind_sub.comp hφ₁ hφ₂
        have heq₁ : φ₁ ∘ (fun ω (i : ({a} : Finset ι)) ↦ X i.1 ω) = fun ω ↦ g a (X a ω) := rfl
        have heq₂ : φ₂ ∘ (fun ω (i : s) ↦ X i.1 ω) = fun ω ↦ ∏ i ∈ s, g i (X i ω) :=
          funext fun ω ↦ Finset.prod_coe_sort s fun i ↦ g i (X i ω)
        rwa [heq₁, heq₂] at h
      exact hind_mul.integrable_mul (hint a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)))

private lemma integrable_prod_isoMaybeConj {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : ι → Ω → ℂ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hint : ∀ i, ∀ q, q ≤ n → Integrable (fun ω ↦ ‖X i ω‖ ^ q) P)
    (sgn : Fin n → Bool) (f : Fin n → ι) :
    Integrable (fun ω ↦ ∏ t : Fin n, isoMaybeConj (sgn t) (X (f t) ω)) P := by
  classical
  let S : Finset ι := Finset.univ.image f
  let F : ι → Finset (Fin n) := fun i ↦ Finset.univ.filter fun t : Fin n ↦ f t = i
  have hprod_eq (ω : Ω) :
      ∏ t : Fin n, isoMaybeConj (sgn t) (X (f t) ω) =
        ∏ i ∈ S, ∏ t ∈ F i, isoMaybeConj (sgn t) (X i ω) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := S)
      (fun t _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ t))]
    exact Finset.prod_congr rfl fun i _ ↦
      Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
  simp_rw [hprod_eq]
  refine integrable_finset_prod_of_iIndepFun hindep hmeas S
    (fun i x ↦ ∏ t ∈ F i, isoMaybeConj (sgn t) x)
    (fun i _ ↦ Finset.measurable_prod _ fun t _ ↦ measurable_isoMaybeConj (sgn t))
    fun i _ ↦ ?_
  have hle : (F i).card ≤ n := by
    have := Finset.card_le_univ (F i); simpa using this
  have hmeas_i : Measurable (fun ω ↦ ∏ t ∈ F i, isoMaybeConj (sgn t) (X i ω)) :=
    Finset.measurable_prod _ fun t _ ↦ (measurable_isoMaybeConj (sgn t)).comp (hmeas i)
  refine (hint i (F i).card hle).mono' hmeas_i.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [norm_prod]
  simp [norm_isoMaybeConj]

private lemma norm_integral_prod_isoMaybeConj_le {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} {n : ℕ} {X : ι → Ω → ℂ} {M : ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hmom : ∀ i, ∀ q, 2 ≤ q → q ≤ n → ∫ ω, ‖X i ω‖ ^ q ∂P ≤ M ^ q)
    (sgn : Fin n → Bool) (f : Fin n → ι) :
    ‖∫ ω, ∏ t : Fin n, isoMaybeConj (sgn t) (X (f t) ω) ∂P‖ ≤
      if ∀ t : Fin n, 2 ≤ (Finset.univ.filter fun s : Fin n ↦ isoCanon f s = isoCanon f t).card
      then M ^ n else 0 := by
  let S : Finset ι := Finset.univ.image f
  let F : ι → Finset (Fin n) := fun i ↦ Finset.univ.filter fun t : Fin n ↦ f t = i
  have hprod_eq (ω : Ω) :
      ∏ t : Fin n, isoMaybeConj (sgn t) (X (f t) ω) =
        ∏ i ∈ S, ∏ t ∈ F i, isoMaybeConj (sgn t) (X i ω) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := S)
      (fun t _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ t))]
    exact Finset.prod_congr rfl fun i _ ↦
      Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
  simp_rw [hprod_eq]
  rw [integral_finset_prod_of_iIndepFun hindep hmeas S
    (fun i x ↦ ∏ t ∈ F i, isoMaybeConj (sgn t) x)
    (fun i _ ↦ Finset.measurable_prod _ fun t _ ↦ measurable_isoMaybeConj (sgn t))]
  have hcard_eq (t : Fin n) :
      (Finset.univ.filter fun s : Fin n ↦ isoCanon f s = isoCanon f t).card = (F (f t)).card := by
    congr 1; ext s; simp [F, isoCanon_eq_iff]
  split_ifs with hgood
  · rw [norm_prod]
    have hsum_cards : ∑ i ∈ S, (F i).card = n := by
      have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := S)
        (fun t _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ t))
      simpa [F] using h.symm
    calc ∏ i ∈ S, ‖∫ ω, ∏ t ∈ F i, isoMaybeConj (sgn t) (X i ω) ∂P‖
        ≤ ∏ i ∈ S, M ^ (F i).card := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
          have hge2 : 2 ≤ (F (f t)).card := by rw [← hcard_eq t]; exact hgood t
          have hle_n : (F (f t)).card ≤ n := by
            have := Finset.card_le_univ (F (f t)); simpa using this
          calc ‖∫ ω, ∏ s ∈ F (f t), isoMaybeConj (sgn s) (X (f t) ω) ∂P‖
              ≤ ∫ ω, ‖∏ s ∈ F (f t), isoMaybeConj (sgn s) (X (f t) ω)‖ ∂P :=
                norm_integral_le_integral_norm _
            _ = ∫ ω, ‖X (f t) ω‖ ^ (F (f t)).card ∂P :=
                integral_congr_ae (Eventually.of_forall fun ω ↦ by
                  dsimp only; rw [norm_prod]; simp [norm_isoMaybeConj])
            _ ≤ M ^ (F (f t)).card := hmom (f t) (F (f t)).card hge2 hle_n
      _ = M ^ (∑ i ∈ S, (F i).card) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = M ^ n := by rw [hsum_cards]
  · push Not at hgood
    obtain ⟨t₀, ht₀⟩ := hgood
    rw [hcard_eq t₀] at ht₀
    have hcard1 : (F (f t₀)).card = 1 := by
      have hpos : 0 < (F (f t₀)).card :=
        Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      omega
    obtain ⟨t₁, ht₁⟩ := Finset.card_eq_one.mp hcard1
    have hzero : ∫ ω, ∏ t ∈ F (f t₀), isoMaybeConj (sgn t) (X (f t₀) ω) ∂P = 0 := by
      simp_rw [ht₁, Finset.prod_singleton]
      exact integral_isoMaybeConj_eq_zero (hmean (f t₀)) (sgn t₁)
    rw [Finset.prod_eq_zero (Finset.mem_image_of_mem f (Finset.mem_univ t₀)) hzero, norm_zero]

private lemma sum_isoCanon_fiber_le {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (φ : Fin n → Fin n) (F : (Fin n → ι) → ℝ)
    (G : ((Finset.univ.image φ) → ι) → ℝ) (hG_nn : ∀ g, 0 ≤ G g)
    (hFG : ∀ f : Fin n → ι, isoCanon f = φ → F f = G (fun r ↦ f r.1)) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin n → ι ↦ isoCanon f = φ), F f ≤
      ∑ g : (Finset.univ.image φ) → ι, G g := by
  let Sφ := Finset.univ.filter (fun f : Fin n → ι ↦ isoCanon f = φ)
  let restrict : (Fin n → ι) → ((Finset.univ.image φ) → ι) := fun f r ↦ f r.1
  have hinj : Set.InjOn restrict Sφ := by
    intro f₁ hf₁ f₂ hf₂ hEq
    have hc₁ : isoCanon f₁ = φ := (Finset.mem_filter.mp hf₁).2
    have hc₂ : isoCanon f₂ = φ := (Finset.mem_filter.mp hf₂).2
    funext t
    have hmem : φ t ∈ Finset.univ.image φ := Finset.mem_image_of_mem φ (Finset.mem_univ t)
    have hval : f₁ (φ t) = f₂ (φ t) := congrFun hEq ⟨φ t, hmem⟩
    rw [← isoCanon_apply_eq f₁ t, ← isoCanon_apply_eq f₂ t, hc₁, hc₂, hval]
  calc ∑ f ∈ Sφ, F f
      = ∑ f ∈ Sφ, G (restrict f) :=
        Finset.sum_congr rfl fun f hf ↦ hFG f (Finset.mem_filter.mp hf).2
    _ = ∑ g ∈ Sφ.image restrict, G g := (Finset.sum_image hinj).symm
    _ ≤ ∑ g : (Finset.univ.image φ) → ι, G g := Finset.sum_le_univ_sum_of_nonneg hG_nn

private lemma sum_prod_norm_block_le {N : ℕ} {α : Type*}
    (L : Finset α) (w : α → Fin N → ℂ) {C_w Φ : ℝ}
    (hCw : 1 ≤ C_w) (hΦ : 0 ≤ Φ)
    (hw_inf : ∀ j x, ‖w j x‖ ≤ C_w)
    (hw_l2 : ∀ j, ∑ x : Fin N, ‖w j x‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2) :
    ∑ x : Fin N, ∏ j ∈ L, ‖w j x‖ ≤ C_w ^ L.card * (N : ℝ) * Φ ^ (min L.card 2) := by
  classical
  have hCw_pos : 0 ≤ C_w := by linarith
  by_cases h0 : L.card = 0
  · rw [Finset.card_eq_zero.mp h0]
    simp
  · by_cases h1 : L.card = 1
    · obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp h1
      simp only [Finset.prod_singleton, Finset.card_singleton, pow_one,
        show min 1 2 = 1 by decide]
      have hcs : (∑ x : Fin N, ‖w j₀ x‖) ^ 2 ≤ (N : ℝ) * ∑ x : Fin N, ‖w j₀ x‖ ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N ↦ (1 : ℝ))
          (fun x ↦ ‖w j₀ x‖)
        simpa using h
      have hsq : (∑ x : Fin N, ‖w j₀ x‖) ^ 2 ≤ ((N : ℝ) * Φ) ^ 2 := by
        calc (∑ x : Fin N, ‖w j₀ x‖) ^ 2
            ≤ (N : ℝ) * ∑ x : Fin N, ‖w j₀ x‖ ^ 2 := hcs
          _ ≤ (N : ℝ) * ((N : ℝ) * Φ ^ 2) :=
              mul_le_mul_of_nonneg_left (hw_l2 j₀) (Nat.cast_nonneg N)
          _ = ((N : ℝ) * Φ) ^ 2 := by ring
      have hle : ∑ x : Fin N, ‖w j₀ x‖ ≤ (N : ℝ) * Φ := by
        have hnn1 : 0 ≤ ∑ x : Fin N, ‖w j₀ x‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hnn2 : 0 ≤ (N : ℝ) * Φ := mul_nonneg (Nat.cast_nonneg N) hΦ
        nlinarith [sq_nonneg ((∑ x : Fin N, ‖w j₀ x‖) - (N : ℝ) * Φ)]
      calc ∑ x : Fin N, ‖w j₀ x‖ ≤ 1 * ((N : ℝ) * Φ) := by linarith
        _ ≤ C_w * ((N : ℝ) * Φ) := mul_le_mul_of_nonneg_right hCw (by positivity)
        _ = C_w * (N : ℝ) * Φ := by ring
    · have hge2 : 2 ≤ L.card := by omega
      have hmin : min L.card 2 = 2 := Nat.min_eq_right hge2
      rw [hmin]
      obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
      have hcard_er : 0 < (L.erase j₁).card := by
        rw [Finset.card_erase_of_mem hj₁]; omega
      obtain ⟨j₂, hj₂⟩ := Finset.card_pos.mp hcard_er
      let L' := (L.erase j₁).erase j₂
      have hL'_card : L'.card = L.card - 2 := by
        dsimp only [L']
        rw [Finset.card_erase_of_mem hj₂, Finset.card_erase_of_mem hj₁]
        omega
      have hpt (x : Fin N) :
          ∏ j ∈ L, ‖w j x‖ ≤ C_w ^ (L.card - 2) * (‖w j₁ x‖ * ‖w j₂ x‖) := by
        rw [← Finset.mul_prod_erase L _ hj₁, ← Finset.mul_prod_erase (L.erase j₁) _ hj₂]
        have hrest : ∏ j ∈ L', ‖w j x‖ ≤ C_w ^ (L.card - 2) := by
          calc ∏ j ∈ L', ‖w j x‖ ≤ ∏ _j ∈ L', C_w :=
                Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ hw_inf j x
            _ = C_w ^ L'.card := by rw [Finset.prod_const]
            _ = C_w ^ (L.card - 2) := by rw [hL'_card]
        calc ‖w j₁ x‖ * (‖w j₂ x‖ * ∏ j ∈ L', ‖w j x‖)
            = (∏ j ∈ L', ‖w j x‖) * (‖w j₁ x‖ * ‖w j₂ x‖) := by ring
          _ ≤ C_w ^ (L.card - 2) * (‖w j₁ x‖ * ‖w j₂ x‖) :=
              mul_le_mul_of_nonneg_right hrest (by positivity)
      have hcs : ∑ x : Fin N, ‖w j₁ x‖ * ‖w j₂ x‖ ≤ (N : ℝ) * Φ ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x : Fin N ↦ ‖w j₁ x‖)
          (fun x ↦ ‖w j₂ x‖)
        have hsq : (∑ x : Fin N, ‖w j₁ x‖ * ‖w j₂ x‖) ^ 2 ≤ ((N : ℝ) * Φ ^ 2) ^ 2 := by
          calc (∑ x : Fin N, ‖w j₁ x‖ * ‖w j₂ x‖) ^ 2
              ≤ (∑ x : Fin N, ‖w j₁ x‖ ^ 2) * (∑ x : Fin N, ‖w j₂ x‖ ^ 2) := h
            _ ≤ ((N : ℝ) * Φ ^ 2) * ((N : ℝ) * Φ ^ 2) :=
                mul_le_mul (hw_l2 j₁) (hw_l2 j₂)
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
            _ = ((N : ℝ) * Φ ^ 2) ^ 2 := by ring
        have hnn1 : 0 ≤ ∑ x : Fin N, ‖w j₁ x‖ * ‖w j₂ x‖ :=
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have hnn2 : 0 ≤ (N : ℝ) * Φ ^ 2 := by positivity
        nlinarith [sq_nonneg ((∑ x : Fin N, ‖w j₁ x‖ * ‖w j₂ x‖) - (N : ℝ) * Φ ^ 2)]
      have hCpow : C_w ^ (L.card - 2) ≤ C_w ^ L.card :=
        pow_le_pow_right₀ hCw (Nat.sub_le _ _)
      calc ∑ x : Fin N, ∏ j ∈ L, ‖w j x‖
          ≤ ∑ x : Fin N, C_w ^ (L.card - 2) * (‖w j₁ x‖ * ‖w j₂ x‖) :=
            Finset.sum_le_sum fun x _ ↦ hpt x
        _ = C_w ^ (L.card - 2) * ∑ x : Fin N, ‖w j₁ x‖ * ‖w j₂ x‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ C_w ^ L.card * ((N : ℝ) * Φ ^ 2) :=
            mul_le_mul hCpow hcs (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = C_w ^ L.card * (N : ℝ) * Φ ^ 2 := by ring

private def packQuadLinEquiv (N r L : ℕ) :
    ((Fin r → Fin N × Fin N) × (Fin L → Fin N)) ≃ (Fin (2 * r + L) → Fin N) where
  toFun fg t :=
    if h : t.1 < 2 * r then
      if t.1 % 2 = 0 then (fg.1 ⟨t.1 / 2, by omega⟩).1 else (fg.1 ⟨t.1 / 2, by omega⟩).2
    else fg.2 ⟨t.1 - 2 * r, by omega⟩
  invFun f :=
    (fun s ↦ (f ⟨2 * s.1, by omega⟩, f ⟨2 * s.1 + 1, by omega⟩),
     fun j ↦ f ⟨2 * r + j.1, by omega⟩)
  left_inv := by
    rintro ⟨f₁, f₂⟩
    refine Prod.ext (funext fun s ↦ Prod.ext ?_ ?_) (funext fun j ↦ ?_)
    · have h1 : 2 * s.1 < 2 * r := by omega
      have h2 : (2 * s.1) % 2 = 0 := by omega
      have h3 : (2 * s.1) / 2 = s.1 := by omega
      simp [h1, h2, h3]
    · have h1 : 2 * s.1 + 1 < 2 * r := by omega
      have h3 : (2 * s.1 + 1) / 2 = s.1 := by omega
      simp [h1, h3]
    · have h1 : ¬ (2 * r + j.1 < 2 * r) := by omega
      have h2 : 2 * r + j.1 - 2 * r = j.1 := by omega
      simp [h1, h2]
  right_inv := by
    intro f
    funext t
    by_cases h : t.1 < 2 * r
    · by_cases hev : t.1 % 2 = 0
      · have heq : (⟨2 * (t.1 / 2), by omega⟩ : Fin (2 * r + L)) = t := Fin.ext (by dsimp; omega)
        simp [h, hev, heq]
      · have heq : (⟨2 * (t.1 / 2) + 1, by omega⟩ : Fin (2 * r + L)) = t :=
          Fin.ext (by dsimp; omega)
        simp [h, hev, heq]
    · have heq : (⟨2 * r + (t.1 - 2 * r), by omega⟩ : Fin (2 * r + L)) = t :=
        Fin.ext (by dsimp; omega)
      simp [h, heq]

private lemma quad_prod_mul_lin_prod_eq_sum {N r k : ℕ}
    (x : Fin N → ℂ)
    (B : Fin r → Fin N → Fin N → ℂ) (w : Fin (2 * k + 1) → Fin N → ℂ)
    (sgn : Fin (2 * k + 1) → Bool) :
    (∏ s : Fin r, ∑ a : Fin N, ∑ b : Fin N, B s a b * (x a * star (x b))) *
      (∏ j : Fin (2 * k + 1), ∑ m : Fin N, w j m * isoMaybeConj (sgn j) (x m)) =
    ∑ f : Fin (2 * r + (2 * k + 1)) → Fin N,
      ((∏ s : Fin r, B s (f ⟨2 * s.1, by omega⟩) (f ⟨2 * s.1 + 1, by omega⟩)) *
       (∏ j : Fin (2 * k + 1), w j (f ⟨2 * r + j.1, by omega⟩))) *
      ∏ t : Fin (2 * r + (2 * k + 1)),
        isoMaybeConj (if h : t.1 < 2 * r then decide (t.1 % 2 = 1)
          else sgn ⟨t.1 - 2 * r, by omega⟩) (x (f t)) := by
  let L : ℕ := 2 * k + 1
  let n : ℕ := 2 * r + L
  let sgnAll : Fin n → Bool := fun t ↦
    if h : t.1 < 2 * r then decide (t.1 % 2 = 1) else sgn ⟨t.1 - 2 * r, by omega⟩
  let coeffB (f : Fin n → Fin N) : ℂ :=
    ∏ s : Fin r, B s (f ⟨2 * s.1, by omega⟩) (f ⟨2 * s.1 + 1, by omega⟩)
  let coeffW (f : Fin n → Fin N) : ℂ :=
    ∏ j : Fin L, w j (f ⟨2 * r + j.1, by omega⟩)
  change (∏ s : Fin r, ∑ a : Fin N, ∑ b : Fin N, B s a b * (x a * star (x b))) *
      (∏ j : Fin L, ∑ m : Fin N, w j m * isoMaybeConj (sgn j) (x m)) =
    ∑ f : Fin n → Fin N,
      (coeffB f * coeffW f) * ∏ t : Fin n, isoMaybeConj (sgnAll t) (x (f t))
  have hQ : (∏ s : Fin r, ∑ a : Fin N, ∑ b : Fin N, B s a b * (x a * star (x b))) =
      ∑ f₁ : Fin r → Fin N × Fin N,
        (∏ s : Fin r, B s (f₁ s).1 (f₁ s).2) *
        (∏ s : Fin r, x (f₁ s).1 * star (x (f₁ s).2)) := by
    have hpair (s : Fin r) :
        (∑ a : Fin N, ∑ b : Fin N, B s a b * (x a * star (x b))) =
        ∑ p : Fin N × Fin N, B s p.1 p.2 * (x p.1 * star (x p.2)) :=
      (Fintype.sum_prod_type
        (fun p : Fin N × Fin N ↦ B s p.1 p.2 * (x p.1 * star (x p.2)))).symm
    simp_rw [hpair, Fintype.prod_sum, Finset.prod_mul_distrib]
  have hL : (∏ j : Fin L, ∑ m : Fin N, w j m * isoMaybeConj (sgn j) (x m)) =
      ∑ f₂ : Fin L → Fin N,
        (∏ j : Fin L, w j (f₂ j)) * (∏ j : Fin L, isoMaybeConj (sgn j) (x (f₂ j))) := by
    simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [hQ, hL, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun p : (Fin r → Fin N × Fin N) × (Fin L → Fin N) ↦
    ((∏ s : Fin r, B s (p.1 s).1 (p.1 s).2) * (∏ s : Fin r, x (p.1 s).1 * star (x (p.1 s).2))) *
    ((∏ j : Fin L, w j (p.2 j)) * (∏ j : Fin L, isoMaybeConj (sgn j) (x (p.2 j)))))]
  refine Fintype.sum_equiv (packQuadLinEquiv N r L) _ _ fun ⟨f₁, f₂⟩ ↦ ?_
  set f : Fin n → Fin N := packQuadLinEquiv N r L (f₁, f₂)
  have hf1 (s : Fin r) : f ⟨2 * s.1, by omega⟩ = (f₁ s).1 := by
    have h1 : 2 * s.1 < 2 * r := by omega
    have h2 : (2 * s.1) % 2 = 0 := by omega
    have h3 : (2 * s.1) / 2 = s.1 := by omega
    simp [f, packQuadLinEquiv, h1, h2, h3]
  have hf2 (s : Fin r) : f ⟨2 * s.1 + 1, by omega⟩ = (f₁ s).2 := by
    have h1 : 2 * s.1 + 1 < 2 * r := by omega
    have h3 : (2 * s.1 + 1) / 2 = s.1 := by omega
    simp [f, packQuadLinEquiv, h1, h3]
  have hf3 (j : Fin L) : f ⟨2 * r + j.1, by omega⟩ = f₂ j := by
    have h1 : ¬ (2 * r + j.1 < 2 * r) := by omega
    have h2 : 2 * r + j.1 - 2 * r = j.1 := by omega
    simp [f, packQuadLinEquiv, h1, h2]
  have hB_eq : coeffB f = ∏ s : Fin r, B s (f₁ s).1 (f₁ s).2 :=
    Finset.prod_congr rfl fun s _ ↦ by rw [hf1 s, hf2 s]
  have hW_eq : coeffW f = ∏ j : Fin L, w j (f₂ j) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [hf3 j]
  have hX_eq : (∏ t : Fin n, isoMaybeConj (sgnAll t) (x (f t))) =
      (∏ s : Fin r, x (f₁ s).1 * star (x (f₁ s).2)) *
      (∏ j : Fin L, isoMaybeConj (sgn j) (x (f₂ j))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin n ↦ t.1 < 2 * r)]
    congr 1
    · have hsplit : (Finset.univ.filter fun t : Fin n ↦ t.1 < 2 * r) =
          (Finset.univ.filter fun t : Fin n ↦ t.1 < 2 * r ∧ t.1 % 2 = 0) ∪
          (Finset.univ.filter fun t : Fin n ↦ t.1 < 2 * r ∧ t.1 % 2 ≠ 0) := by
        ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hdisj : Disjoint
          (Finset.univ.filter fun t : Fin n ↦ t.1 < 2 * r ∧ t.1 % 2 = 0)
          (Finset.univ.filter fun t : Fin n ↦ t.1 < 2 * r ∧ t.1 % 2 ≠ 0) :=
        Finset.disjoint_filter.mpr fun t _ h₁ h₂ ↦ h₂.2 h₁.2
      rw [hsplit, Finset.prod_union hdisj, Finset.prod_mul_distrib]
      congr 1
      · refine Finset.prod_bij (fun (t : Fin n) ht ↦ (⟨t.1 / 2, by
            have := (Finset.mem_filter.mp ht).2.1; omega⟩ : Fin r))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb h ↦ by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hval : a.1 / 2 = b.1 / 2 := congr_arg Fin.val h
            exact Fin.ext (by omega))
          (fun s _ ↦ ⟨⟨2 * s.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          fun t ht ↦ by
            have ht' := (Finset.mem_filter.mp ht).2
            have hne : t.1 % 2 ≠ 1 := by omega
            have h2 : (⟨2 * (t.1 / 2), by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
            have hft : f t = (f₁ ⟨t.1 / 2, by omega⟩).1 := by
              have h := hf1 ⟨t.1 / 2, by omega⟩; rwa [h2] at h
            simp [sgnAll, ht'.1, hne, isoMaybeConj, hft]
      · refine Finset.prod_bij (fun (t : Fin n) ht ↦ (⟨t.1 / 2, by
            have := (Finset.mem_filter.mp ht).2.1; omega⟩ : Fin r))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb h ↦ by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hval : a.1 / 2 = b.1 / 2 := congr_arg Fin.val h
            exact Fin.ext (by omega))
          (fun s _ ↦ ⟨⟨2 * s.1 + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          fun t ht ↦ by
            have ht' := (Finset.mem_filter.mp ht).2
            have h1 : t.1 % 2 = 1 := by omega
            have h2 : (⟨2 * (t.1 / 2) + 1, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
            have hft : f t = (f₁ ⟨t.1 / 2, by omega⟩).2 := by
              have h := hf2 ⟨t.1 / 2, by omega⟩; rwa [h2] at h
            simp [sgnAll, ht'.1, h1, isoMaybeConj, hft]
    · refine Finset.prod_bij (fun (t : Fin n) ht ↦ (⟨t.1 - 2 * r, by
          have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin L))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb h ↦ by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hval : a.1 - 2 * r = b.1 - 2 * r := congr_arg Fin.val h
          exact Fin.ext (by omega))
        (fun j _ ↦ ⟨⟨2 * r + j.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        fun t ht ↦ by
          have ht' : ¬ t.1 < 2 * r := (Finset.mem_filter.mp ht).2
          have h2 : (⟨2 * r + (t.1 - 2 * r), by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
          have hft : f t = f₂ ⟨t.1 - 2 * r, by omega⟩ := by
            have h := hf3 ⟨t.1 - 2 * r, by omega⟩; rwa [h2] at h
          simp [sgnAll, ht', hft]
  rw [hB_eq, hW_eq, hX_eq]; ring

theorem integrable_quad_prod_mul_lin_prod {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (r k : ℕ)
    {X : Fin N → Ω → ℂ} (hindep : iIndepFun X μ) (hmeas : ∀ x, Measurable (X x))
    (hint : ∀ x q, q ≤ 2 * r + (2 * k + 1) → Integrable (fun ω ↦ ‖X x ω‖ ^ q) μ)
    (B : Fin r → Fin N → Fin N → ℂ) (w : Fin (2 * k + 1) → Fin N → ℂ)
    (sgn : Fin (2 * k + 1) → Bool) :
    Integrable (fun ω ↦
      (∏ s : Fin r, ∑ a : Fin N, ∑ b : Fin N, B s a b * (X a ω * star (X b ω))) *
      (∏ j : Fin (2 * k + 1), ∑ x : Fin N, w j x * isoMaybeConj (sgn j) (X x ω))) μ := by
  simp_rw [fun ω ↦ quad_prod_mul_lin_prod_eq_sum (fun m ↦ X m ω) B w sgn]
  exact integrable_finsetSum Finset.univ fun f _ ↦
    (integrable_prod_isoMaybeConj hindep hmeas hint _ f).const_mul _

/-- **Universal odd-degree single-block power-counting theorem**:
for mutually independent centered variables `X_0, ..., X_{N-1}` with `E[‖X_m‖^q] ≤ (K / √N)^q`,
`r` quadratic forms with entrywise bound `C_B`, and `2k + 1` (odd!) linear forms with `ℓ^∞` bound
`C_w ≥ 1` and `ℓ^2` bound `√N Φ` (`N^{-1/2} ≤ Φ ≤ 1`),
`‖E[(∏_s ∑_{a,b} B_{s,a,b} X_a X̄_b) * (∏_j ∑_m w_{j,m} X_m^{♯})]‖ ≤ C * N^{-1/2} * Φ^{k+1}`. -/
theorem norm_integral_quad_prod_mul_lin_prod_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N)
    (r k : ℕ) {X : Fin N → Ω → ℂ} {K C_B C_w Φ : ℝ}
    (hindep : iIndepFun X μ) (hmeas : ∀ m, Measurable (X m))
    (hmean : ∀ m, ∫ ω, X m ω ∂μ = 0)
    (hK : 0 ≤ K) (hCB : 0 ≤ C_B) (hCw : 1 ≤ C_w)
    (hΦ_lo : (Real.sqrt N)⁻¹ ≤ Φ) (hΦ_hi : Φ ≤ 1)
    (hint : ∀ m, ∀ q, q ≤ 2 * r + (2 * k + 1) → Integrable (fun ω ↦ ‖X m ω‖ ^ q) μ)
    (hmom : ∀ m, ∀ q, 2 ≤ q → q ≤ 2 * r + (2 * k + 1) →
      ∫ ω, ‖X m ω‖ ^ q ∂μ ≤ (K / Real.sqrt N) ^ q)
    (B : Fin r → Fin N → Fin N → ℂ) (hB : ∀ s a b, ‖B s a b‖ ≤ C_B)
    (w : Fin (2 * k + 1) → Fin N → ℂ) (sgn : Fin (2 * k + 1) → Bool)
    (hw_inf : ∀ j x, ‖w j x‖ ≤ C_w)
    (hw_l2 : ∀ j, ∑ x : Fin N, ‖w j x‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2) :
    ‖∫ ω, (∏ s : Fin r, ∑ a : Fin N, ∑ b : Fin N, B s a b * (X a ω * star (X b ω))) *
          (∏ j : Fin (2 * k + 1), ∑ m : Fin N, w j m * isoMaybeConj (sgn j) (X m ω)) ∂μ‖ ≤
      ((2 * r + (2 * k + 1) : ℝ) ^ (2 * r + (2 * k + 1))) *
        C_B ^ r * C_w ^ (2 * k + 1) * K ^ (2 * r + (2 * k + 1)) *
        (Real.sqrt N)⁻¹ * Φ ^ (k + 1) := by
  let L : ℕ := 2 * k + 1
  let n : ℕ := 2 * r + L
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hΦ_nn : 0 ≤ Φ := (inv_nonneg.mpr hsqrtN_pos.le).trans hΦ_lo
  let sgnAll : Fin n → Bool := fun t ↦
    if h : t.1 < 2 * r then decide (t.1 % 2 = 1) else sgn ⟨t.1 - 2 * r, by omega⟩
  let coeffB (f : Fin n → Fin N) : ℂ :=
    ∏ s : Fin r, B s (f ⟨2 * s.1, by omega⟩) (f ⟨2 * s.1 + 1, by omega⟩)
  let coeffW (f : Fin n → Fin N) : ℂ :=
    ∏ j : Fin L, w j (f ⟨2 * r + j.1, by omega⟩)
  have hexpand (ω : Ω) :
      (∏ s : Fin r, ∑ a : Fin N, ∑ b : Fin N, B s a b * (X a ω * star (X b ω))) *
        (∏ j : Fin (2 * k + 1), ∑ m : Fin N, w j m * isoMaybeConj (sgn j) (X m ω)) =
      ∑ f : Fin n → Fin N,
        (coeffB f * coeffW f) * ∏ t : Fin n, isoMaybeConj (sgnAll t) (X (f t) ω) :=
    quad_prod_mul_lin_prod_eq_sum (fun m ↦ X m ω) B w sgn
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun f _ ↦
    (integrable_prod_isoMaybeConj hindep hmeas hint sgnAll f).const_mul _]
  simp_rw [integral_const_mul]
  have hnorm_sum :
      ‖∑ f : Fin n → Fin N,
          (coeffB f * coeffW f) * ∫ ω, ∏ t : Fin n, isoMaybeConj (sgnAll t) (X (f t) ω) ∂μ‖ ≤
      ∑ φ : Fin n → Fin n,
        if ∀ t : Fin n, 2 ≤ (Finset.univ.filter fun s : Fin n ↦ φ s = φ t).card then
          C_B ^ r * (K / Real.sqrt N) ^ n *
            ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin N ↦ isoCanon f = φ), ‖coeffW f‖
        else 0 := by
    calc ‖∑ f : Fin n → Fin N,
            (coeffB f * coeffW f) * ∫ ω, ∏ t : Fin n, isoMaybeConj (sgnAll t) (X (f t) ω) ∂μ‖
        ≤ ∑ f : Fin n → Fin N,
            ‖(coeffB f * coeffW f) * ∫ ω, ∏ t : Fin n, isoMaybeConj (sgnAll t) (X (f t) ω) ∂μ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ f : Fin n → Fin N,
            if ∀ t : Fin n,
                2 ≤ (Finset.univ.filter fun s : Fin n ↦ isoCanon f s = isoCanon f t).card
            then C_B ^ r * (K / Real.sqrt N) ^ n * ‖coeffW f‖ else 0 := by
          refine Finset.sum_le_sum fun f _ ↦ ?_
          rw [norm_mul, norm_mul]
          have hBf : ‖coeffB f‖ ≤ C_B ^ r := by
            rw [norm_prod]
            calc ∏ s : Fin r, ‖B s (f ⟨2 * s.1, by omega⟩) (f ⟨2 * s.1 + 1, by omega⟩)‖
                ≤ ∏ _s : Fin r, C_B :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦ hB s _ _
              _ = C_B ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hIf := norm_integral_prod_isoMaybeConj_le hindep hmeas hmean hmom sgnAll f
          split_ifs with hgood
          · rw [ite_eq_left hgood] at hIf
            calc ‖coeffB f‖ * ‖coeffW f‖ *
                  ‖∫ ω, ∏ t : Fin n, isoMaybeConj (sgnAll t) (X (f t) ω) ∂μ‖
                ≤ (C_B ^ r * ‖coeffW f‖) * (K / Real.sqrt N) ^ n :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hBf (norm_nonneg _)) hIf
                    (norm_nonneg _) (by positivity)
              _ = C_B ^ r * (K / Real.sqrt N) ^ n * ‖coeffW f‖ := by ring
          · rw [ite_eq_right hgood] at hIf
            have h0 : ‖∫ ω, ∏ t : Fin n, isoMaybeConj (sgnAll t) (X (f t) ω) ∂μ‖ = 0 :=
              le_antisymm hIf (norm_nonneg _)
            rw [h0, mul_zero]
      _ = ∑ φ : Fin n → Fin n,
            ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin N ↦ isoCanon f = φ),
              if ∀ t : Fin n,
                  2 ≤ (Finset.univ.filter fun s : Fin n ↦ isoCanon f s = isoCanon f t).card
              then C_B ^ r * (K / Real.sqrt N) ^ n * ‖coeffW f‖ else 0 := by
          rw [Finset.sum_fiberwise_of_maps_to (g := isoCanon) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)]
      _ = ∑ φ : Fin n → Fin n,
            if ∀ t : Fin n, 2 ≤ (Finset.univ.filter fun s : Fin n ↦ φ s = φ t).card then
              C_B ^ r * (K / Real.sqrt N) ^ n *
                ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin N ↦ isoCanon f = φ), ‖coeffW f‖
            else 0 := by
          refine Finset.sum_congr rfl fun φ _ ↦ ?_
          split_ifs with hgood
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun f hf ↦ ?_
            have hcf : isoCanon f = φ := (Finset.mem_filter.mp hf).2
            rw [hcf, ite_eq_left hgood]
          · refine Finset.sum_eq_zero fun f hf ↦ ?_
            have hcf : isoCanon f = φ := (Finset.mem_filter.mp hf).2
            rw [hcf, ite_eq_right hgood]
  -- Bound each valid partition `φ`
  have hphi_bound (φ : Fin n → Fin n)
      (hgood : ∀ t : Fin n, 2 ≤ (Finset.univ.filter fun s : Fin n ↦ φ s = φ t).card) :
      C_B ^ r * (K / Real.sqrt N) ^ n *
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin N ↦ isoCanon f = φ), ‖coeffW f‖ ≤
        C_B ^ r * C_w ^ L * K ^ n * (Real.sqrt N)⁻¹ * Φ ^ (k + 1) := by
    let R : Finset (Fin n) := Finset.univ.image φ
    let Bblk (ν : R) : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ φ t = ν.1
    let Lblk (ν : R) : Finset (Fin L) := Finset.univ.filter fun j : Fin L ↦
      φ ⟨2 * r + j.1, by omega⟩ = ν.1
    have hfiber_le :
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin N ↦ isoCanon f = φ), ‖coeffW f‖ ≤
        ∏ ν : R, ∑ x : Fin N, ∏ j ∈ Lblk ν, ‖w j x‖ := by
      have hstep1 := sum_isoCanon_fiber_le φ (fun f ↦ ‖coeffW f‖)
        (fun g : R → Fin N ↦ ∏ j : Fin L,
          ‖w j (g ⟨φ ⟨2 * r + j.1, by omega⟩, Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩)‖)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        fun f hcf ↦ by
          dsimp only [coeffW]
          rw [norm_prod]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          congr 2
          rw [← hcf]
          exact (isoCanon_apply_eq f ⟨2 * r + j.1, by omega⟩).symm
      refine hstep1.trans_eq ?_
      have hreorg (g : R → Fin N) :
          (∏ j : Fin L,
            ‖w j (g ⟨φ ⟨2 * r + j.1, by omega⟩, Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩)‖) =
          ∏ ν : R, ∏ j ∈ Lblk ν, ‖w j (g ν)‖ := by
        rw [← Finset.prod_fiberwise_of_maps_to
          (g := fun j : Fin L ↦ (⟨φ ⟨2 * r + j.1, by omega⟩,
            Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩ : R))
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun ν _ ↦ ?_
        have hfilt : (Finset.univ.filter fun j : Fin L ↦
            (⟨φ ⟨2 * r + j.1, by omega⟩, Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩ : R) = ν) =
            Lblk ν := by
          ext j; simp [Lblk, Subtype.ext_iff]
        rw [hfilt]
        exact Finset.prod_congr rfl fun j hj ↦ by
          have heq : (⟨φ ⟨2 * r + j.1, by omega⟩,
              Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩ : R) = ν :=
            Subtype.ext (Finset.mem_filter.mp hj).2
          rw [heq]
      simp_rw [hreorg]
      exact (Fintype.prod_sum fun (ν : R) (x : Fin N) ↦ ∏ j ∈ Lblk ν, ‖w j x‖).symm
    have hsum_L : ∑ ν : R, (Lblk ν).card = L := by
      have h := Finset.card_eq_sum_card_fiberwise
        (f := fun j : Fin L ↦ (⟨φ ⟨2 * r + j.1, by omega⟩,
          Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩ : R))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      have h2 : ∑ ν : R, (Finset.univ.filter fun j : Fin L ↦
          (⟨φ ⟨2 * r + j.1, by omega⟩,
            Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩ : R) = ν).card =
          ∑ ν : R, (Lblk ν).card :=
        Finset.sum_congr rfl fun ν _ ↦ by
          congr 1; ext j; simp [Lblk, Subtype.ext_iff]
      rw [← h2, ← h, Finset.card_univ, Fintype.card_fin]
    have hprod_blk :
        ∏ ν : R, ∑ x : Fin N, ∏ j ∈ Lblk ν, ‖w j x‖ ≤
        C_w ^ L * (N : ℝ) ^ R.card * Φ ^ (∑ ν : R, min (Lblk ν).card 2) := by
      calc ∏ ν : R, ∑ x : Fin N, ∏ j ∈ Lblk ν, ‖w j x‖
          ≤ ∏ ν : R, (C_w ^ (Lblk ν).card * (N : ℝ) * Φ ^ (min (Lblk ν).card 2)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              fun ν _ ↦ sum_prod_norm_block_le (Lblk ν) w hCw hΦ_nn hw_inf hw_l2
        _ = (∏ ν : R, C_w ^ (Lblk ν).card) * (∏ _ν : R, (N : ℝ)) *
              (∏ ν : R, Φ ^ (min (Lblk ν).card 2)) := by
            simp_rw [Finset.prod_mul_distrib]
        _ = C_w ^ L * (N : ℝ) ^ R.card * Φ ^ (∑ ν : R, min (Lblk ν).card 2) := by
            rw [Finset.prod_pow_eq_pow_sum, hsum_L, Finset.prod_const, Finset.card_univ,
              Fintype.card_coe, Finset.prod_pow_eq_pow_sum]
    -- Combinatorial exponent accounting: `2 * R.card < n` and `(n - 2 * R.card - 1) + E_Φ ≥ k + 1`
    have hB_ge2 (ν : R) : 2 ≤ (Bblk ν).card := by
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp ν.2
      have heq : Bblk ν = Finset.univ.filter fun s : Fin n ↦ φ s = φ t := by
        ext s; simp [Bblk, ht]
      rw [heq]; exact hgood t
    have hL_le_B (ν : R) : (Lblk ν).card ≤ (Bblk ν).card := by
      refine Finset.card_le_card_of_injOn (fun j : Fin L ↦ (⟨2 * r + j.1, by omega⟩ : Fin n))
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        fun a _ b _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
    have hsum_B : ∑ ν : R, (Bblk ν).card = n := by
      have h := Finset.card_eq_sum_card_fiberwise
        (f := fun t : Fin n ↦ (⟨φ t, Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩ : R))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      have h2 : ∑ ν : R, (Finset.univ.filter fun t : Fin n ↦
          (⟨φ t, Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩ : R) = ν).card =
          ∑ ν : R, (Bblk ν).card :=
        Finset.sum_congr rfl fun ν _ ↦ by
          congr 1; ext t; simp [Bblk, Subtype.ext_iff]
      rw [← h2, ← h, Finset.card_univ, Fintype.card_fin]
    have h2d_le : 2 * R.card ≤ n := by
      calc 2 * R.card = ∑ _ν : R, 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
        _ ≤ ∑ ν : R, (Bblk ν).card := Finset.sum_le_sum fun ν _ ↦ hB_ge2 ν
        _ = n := hsum_B
    have hΔ_pos : 1 ≤ n - 2 * R.card := by omega
    let E_Φ : ℕ := ∑ ν : R, min (Lblk ν).card 2
    have hexp_ge : k + 1 ≤ (n - 2 * R.card - 1) + E_Φ := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hL1 : ∑ ν : R, (Lblk ν).card = 1 := by simpa [L] using hsum_L
        have hex : ∃ ν : R, 1 ≤ (Lblk ν).card := by
          by_contra hall
          push Not at hall
          have h0 : ∑ ν : R, (Lblk ν).card = 0 :=
            Finset.sum_eq_zero fun ν _ ↦ Nat.lt_one_iff.mp (hall ν)
          omega
        obtain ⟨ν₀, hν₀⟩ := hex
        have hE1 : 1 ≤ E_Φ := by
          have h1 : 1 ≤ min (Lblk ν₀).card 2 := le_min hν₀ (by norm_num)
          exact h1.trans (Finset.single_le_sum (f := fun ν : R ↦ min (Lblk ν).card 2)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ν₀))
        omega
      · have hsum_Δ : n - 2 * R.card = ∑ ν : R, ((Bblk ν).card - 2) := by
          have h1 : ∑ ν : R, ((Bblk ν).card - 2) + 2 * R.card = ∑ ν : R, (Bblk ν).card := by
            have h2 : ∑ ν : R, ((Bblk ν).card - 2 + 2) = ∑ ν : R, (Bblk ν).card :=
              Finset.sum_congr rfl fun ν _ ↦ Nat.sub_add_cancel (hB_ge2 ν)
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
              smul_eq_mul, mul_comm] at h2
            exact h2
          omega
        have hcomb : L ≤ (n - 2 * R.card) + E_Φ := by
          rw [← hsum_L, hsum_Δ]
          dsimp only [E_Φ]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun ν _ ↦ ?_
          have hB2 := hB_ge2 ν
          have hLB := hL_le_B ν
          omega
        omega
    -- Combine powers of `√N` and `Φ`
    have hNpow : ((Real.sqrt N)⁻¹) ^ n * (N : ℝ) ^ R.card =
        (Real.sqrt N)⁻¹ * ((Real.sqrt N)⁻¹) ^ (n - 2 * R.card - 1) := by
      have hpow : Real.sqrt N ^ n =
          Real.sqrt N * Real.sqrt N ^ (n - 2 * R.card - 1) * Real.sqrt N ^ (2 * R.card) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      calc ((Real.sqrt N)⁻¹) ^ n * (N : ℝ) ^ R.card
          = ((Real.sqrt N)⁻¹) ^ n * (Real.sqrt N ^ 2) ^ R.card := by
              rw [Real.sq_sqrt hN_pos.le]
        _ = (Real.sqrt N ^ n)⁻¹ * Real.sqrt N ^ (2 * R.card) := by
              rw [← pow_mul, inv_pow]
        _ = (Real.sqrt N * Real.sqrt N ^ (n - 2 * R.card - 1) * Real.sqrt N ^ (2 * R.card))⁻¹ *
              Real.sqrt N ^ (2 * R.card) := by rw [hpow]
        _ = (Real.sqrt N)⁻¹ * ((Real.sqrt N)⁻¹) ^ (n - 2 * R.card - 1) := by
              rw [inv_pow]
              have hne1 : Real.sqrt N ≠ 0 := hsqrtN_pos.ne'
              have hne2 : Real.sqrt N ^ (n - 2 * R.card - 1) ≠ 0 := by positivity
              have hne3 : Real.sqrt N ^ (2 * R.card) ≠ 0 := by positivity
              field_simp [hne1, hne2, hne3]
    have hΦpow : ((Real.sqrt N)⁻¹) ^ (n - 2 * R.card - 1) * Φ ^ E_Φ ≤ Φ ^ (k + 1) := by
      calc ((Real.sqrt N)⁻¹) ^ (n - 2 * R.card - 1) * Φ ^ E_Φ
          ≤ Φ ^ (n - 2 * R.card - 1) * Φ ^ E_Φ :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hΦ_lo _) (by positivity)
        _ = Φ ^ ((n - 2 * R.card - 1) + E_Φ) := (pow_add _ _ _).symm
        _ ≤ Φ ^ (k + 1) := pow_le_pow_of_le_one hΦ_nn hΦ_hi hexp_ge
    calc C_B ^ r * (K / Real.sqrt N) ^ n *
          ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin N ↦ isoCanon f = φ), ‖coeffW f‖
        ≤ C_B ^ r * (K / Real.sqrt N) ^ n * (C_w ^ L * (N : ℝ) ^ R.card * Φ ^ E_Φ) :=
          mul_le_mul_of_nonneg_left (hfiber_le.trans hprod_blk) (by positivity)
      _ = C_B ^ r * C_w ^ L * K ^ n * (((Real.sqrt N)⁻¹) ^ n * (N : ℝ) ^ R.card) * Φ ^ E_Φ := by
          rw [div_eq_mul_inv, mul_pow]; ring
      _ = C_B ^ r * C_w ^ L * K ^ n * (Real.sqrt N)⁻¹ *
            (((Real.sqrt N)⁻¹) ^ (n - 2 * R.card - 1) * Φ ^ E_Φ) := by
          rw [hNpow]; ring
      _ ≤ C_B ^ r * C_w ^ L * K ^ n * (Real.sqrt N)⁻¹ * Φ ^ (k + 1) :=
          mul_le_mul_of_nonneg_left hΦpow (by positivity)
  calc ‖∑ f : Fin n → Fin N,
          (coeffB f * coeffW f) * ∫ ω, ∏ t : Fin n, isoMaybeConj (sgnAll t) (X (f t) ω) ∂μ‖
      ≤ ∑ φ : Fin n → Fin n,
          if ∀ t : Fin n, 2 ≤ (Finset.univ.filter fun s : Fin n ↦ φ s = φ t).card then
            C_B ^ r * (K / Real.sqrt N) ^ n *
              ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin N ↦ isoCanon f = φ), ‖coeffW f‖
          else 0 := hnorm_sum
    _ ≤ ∑ _φ : Fin n → Fin n,
          C_B ^ r * C_w ^ L * K ^ n * (Real.sqrt N)⁻¹ * Φ ^ (k + 1) := by
        refine Finset.sum_le_sum fun φ _ ↦ ?_
        split_ifs with hgood
        · exact hphi_bound φ hgood
        · positivity
    _ = ((n : ℝ) ^ n) * C_B ^ r * C_w ^ L * K ^ n * (Real.sqrt N)⁻¹ * Φ ^ (k + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]; ring
    _ = ((2 * r + (2 * k + 1) : ℝ) ^ (2 * r + (2 * k + 1))) *
          C_B ^ r * C_w ^ (2 * k + 1) * K ^ (2 * r + (2 * k + 1)) *
          (Real.sqrt N)⁻¹ * Φ ^ (k + 1) := by
        dsimp only [n, L]; push_cast; rfl

end OddPowerCounting

/-! ### Section 3: The isotropic good event `isoGoodSet`, measurability, and `IndepOf` lemmas -/

section ConditionalIsotropicPartialExp

variable {N : ℕ}

/-- The `IndepOf (upperTouchSet i)` isotropic good event on upper-triangular coordinates. -/
@[expose] def isoGoodSet {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (z : ℂ) (v : Fin N → ℂ) (Φ : ℝ) (i : Fin N) : Set (IsoUIdx N → ℂ) :=
  {u | (∀ k : Fin N, ‖isoVec (upperMatrix u) z v i k‖ ≤ 5 ∧
          ‖isoRowVec (upperMatrix u) z v i k‖ ≤ 5) ∧
       (∑ k : Fin N, ‖isoVec (upperMatrix u) z v i k‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2 ∧
        ∑ k : Fin N, ‖isoRowVec (upperMatrix u) z v i k‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2) ∧
       (∀ a b : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z a b‖ ≤ 3) ∧
       (∀ c : Fin N,
          ∑ b : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z c b‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2 ∧
          ∑ a : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z a c‖ ^ 2 ≤
            (N : ℝ) * Φ ^ 2) ∧
       (1 / 2 : ℝ) ≤ ‖isoDiagDenom H P (upperMatrix u) z i‖}

theorem isoGoodSet_def {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (z : ℂ) (v : Fin N → ℂ) (Φ : ℝ) (i : Fin N) :
    isoGoodSet H P z v Φ i =
      {u | (∀ k : Fin N, ‖isoVec (upperMatrix u) z v i k‖ ≤ 5 ∧
              ‖isoRowVec (upperMatrix u) z v i k‖ ≤ 5) ∧
           (∑ k : Fin N, ‖isoVec (upperMatrix u) z v i k‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2 ∧
            ∑ k : Fin N, ‖isoRowVec (upperMatrix u) z v i k‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2) ∧
           (∀ a b : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z a b‖ ≤ 3) ∧
           (∀ c : Fin N,
              ∑ b : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z c b‖ ^ 2 ≤
                (N : ℝ) * Φ ^ 2 ∧
              ∑ a : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z a c‖ ^ 2 ≤
                (N : ℝ) * Φ ^ 2) ∧
           (1 / 2 : ℝ) ≤ ‖isoDiagDenom H P (upperMatrix u) z i‖} := rfl

/-- Geometric-series main term `S_{i,M}^{a+1} (S̄_{i,M})^b W_i T_i^a T̄_i^b` appearing in the
`c = 0` isotropic moment expansion. -/
@[expose] def isoMainTerm {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ)
    (M a b : ℕ) (i : Fin N) : ℂ :=
  isoDiagApprox H P A z M i ^ (a + 1) *
    star (isoDiagApprox H P A z M i) ^ b *
    isoLin A z v i *
    isoT A z v i ^ a *
    star (isoT A z v i) ^ b

theorem isoMainTerm_def {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (v : Fin N → ℂ)
    (M a b : ℕ) (i : Fin N) :
    isoMainTerm H P A z v M a b i =
      isoDiagApprox H P A z M i ^ (a + 1) *
        star (isoDiagApprox H P A z M i) ^ b *
        isoLin A z v i *
        isoT A z v i ^ a *
        star (isoT A z v i) ^ b := rfl

/-- Unconditional lower bound `z.im ≤ ‖isoDiagDenom H P A z i‖` for Hermitian `A` and `0 < z.im`. -/
theorem norm_isoDiagDenom_ge_im {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) (i : Fin N) :
    z.im ≤ ‖isoDiagDenom H P A z i‖ := by
  have him_diag (k : Fin N) : 0 ≤ (minorResolvent A (insert i ∅) z k k).im := by
    have hq : isoQuadMinor A (insert i ∅) z (Pi.single k (1 : ℂ)) =
        minorResolvent A (insert i ∅) z k k := by
      rw [isoQuadMinor_def]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [Pi.single_eq_of_ne hbk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro a _ hak
        exact Finset.sum_eq_zero fun b _ ↦ by simp [Pi.single_eq_of_ne hak]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [← hq]
    exact im_isoQuadMinor_nonneg hA (insert i ∅) hz (Pi.single k (1 : ℂ))
  have him_D : (isoDiagDenom H P A z i).im ≤ -z.im := by
    rw [isoDiagDenom_def, Complex.sub_im, Complex.neg_im, Complex.im_sum]
    have hsum_nn : 0 ≤ ∑ k : Fin N,
        ((wignerEntryVar H P i k : ℂ) * minorResolvent A (insert i ∅) z k k).im :=
      Finset.sum_nonneg fun k _ ↦ by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_nonneg (wignerEntryVar_nonneg H P i k) (him_diag k)
    linarith
  calc z.im ≤ |(isoDiagDenom H P A z i).im| := by rw [abs_of_neg (by linarith)]; linarith
    _ ≤ ‖isoDiagDenom H P A z i‖ := Complex.abs_im_le_norm _

theorem measurable_isoVec_upperMatrix (z : ℂ) (v : Fin N → ℂ) (i k : Fin N) :
    Measurable fun u : IsoUIdx N → ℂ ↦ isoVec (upperMatrix u) z v i k := by
  simp_rw [isoVec_def]
  exact Finset.measurable_sum _ fun j _ ↦
    (measurable_minorResolvent_upperMatrix (insert i ∅) z k j).mul measurable_const

theorem measurable_isoRowVec_upperMatrix (z : ℂ) (v : Fin N → ℂ) (i k : Fin N) :
    Measurable fun u : IsoUIdx N → ℂ ↦ isoRowVec (upperMatrix u) z v i k := by
  simp_rw [isoRowVec_def]
  exact Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_minorResolvent_upperMatrix (insert i ∅) z j k)

theorem measurable_isoDiagDenom_upperMatrix {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (z : ℂ) (i : Fin N) :
    Measurable fun u : IsoUIdx N → ℂ ↦ isoDiagDenom H P (upperMatrix u) z i := by
  simp_rw [isoDiagDenom_def]
  exact measurable_const.sub (Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul (measurable_minorResolvent_upperMatrix (insert i ∅) z k k))

theorem measurable_isoLin_upperMatrix (z : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    Measurable fun u : IsoUIdx N → ℂ ↦ isoLin (upperMatrix u) z v i := by
  simp_rw [isoLin_def]
  exact Finset.measurable_sum _ fun k _ ↦
    (measurable_upperMatrix_apply i k).mul (measurable_isoVec_upperMatrix z v i k)

theorem measurable_isoRowLin_upperMatrix (z : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    Measurable fun u : IsoUIdx N → ℂ ↦ isoRowLin (upperMatrix u) z v i := by
  simp_rw [isoRowLin_def]
  exact Finset.measurable_sum _ fun k _ ↦
    (measurable_isoRowVec_upperMatrix z v i k).mul (measurable_upperMatrix_apply k i)

theorem measurable_isoT_upperMatrix (z : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    Measurable fun u : IsoUIdx N → ℂ ↦ isoT (upperMatrix u) z v i := by
  simp_rw [isoT_def]
  refine ((measurable_isoRowLin_upperMatrix z v i).mul
    (measurable_isoLin_upperMatrix z v i)).sub ?_
  refine Finset.measurable_sum _ fun c _ ↦ ?_
  refine (measurable_const.mul (Finset.measurable_sum _ fun b _ ↦
    (measurable_minorResolvent_upperMatrix (insert i ∅) z c b).mul
      (measurable_upperMatrix_apply b i))).mul ?_
  exact Finset.measurable_sum _ fun a _ ↦
    (measurable_upperMatrix_apply i a).mul
      (measurable_minorResolvent_upperMatrix (insert i ∅) z a c)

theorem measurable_isoQuadRow_upperMatrix {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (z : ℂ) (i : Fin N) :
    Measurable fun u : IsoUIdx N → ℂ ↦ isoQuadRow H P (upperMatrix u) z i := by
  simp_rw [isoQuadRow_def]
  refine (Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦ ?_).neg
  exact (measurable_minorResolvent_upperMatrix (insert i ∅) z a b).mul
    (((measurable_upperMatrix_apply i a).mul (measurable_upperMatrix_apply b i)).sub
      measurable_const)

theorem measurable_isoSchurRem_upperMatrix {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (z : ℂ) (i : Fin N) :
    Measurable fun u : IsoUIdx N → ℂ ↦ isoSchurRem H P (upperMatrix u) z i :=
  (measurable_upperMatrix_apply i i).add (measurable_isoQuadRow_upperMatrix H P z i)

theorem measurable_isoDiagApprox_upperMatrix {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (z : ℂ) (M : ℕ) (i : Fin N) :
    Measurable fun u : IsoUIdx N → ℂ ↦ isoDiagApprox H P (upperMatrix u) z M i := by
  simp_rw [isoDiagApprox_def]
  refine Finset.measurable_sum _ fun m _ ↦ ?_
  have hD := (measurable_isoDiagDenom_upperMatrix H P z i).inv
  exact hD.mul ((hD.neg.mul (measurable_isoSchurRem_upperMatrix H P z i)).pow_const m)

theorem measurable_isoMainTerm_upperMatrix {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (z : ℂ) (v : Fin N → ℂ)
    (M a b : ℕ) (i : Fin N) :
    Measurable fun u : IsoUIdx N → ℂ ↦ isoMainTerm H P (upperMatrix u) z v M a b i := by
  unfold isoMainTerm
  have hS := measurable_isoDiagApprox_upperMatrix H P z M i
  have hT := measurable_isoT_upperMatrix z v i
  exact ((((hS.pow_const (a + 1)).mul
    ((Complex.continuous_conj.measurable.comp hS).pow_const b)).mul
    (measurable_isoLin_upperMatrix z v i)).mul (hT.pow_const a)).mul
    ((Complex.continuous_conj.measurable.comp hT).pow_const b)

theorem measurable_isoOffDiag_upperMatrix (T : Finset (Fin N)) (z : ℂ) (v : Fin N → ℂ) :
    Measurable fun u : IsoUIdx N → ℂ ↦ isoOffDiag (upperMatrix u) T z v := by
  simp_rw [isoOffDiag_def]
  refine Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦ ?_
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte]; exact measurable_const
  · simp only [ite_eq_right hab]
    exact (measurable_const.mul (measurable_minorResolvent_upperMatrix T z a b)).mul
      measurable_const

theorem measurableSet_isoGoodSet {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (z : ℂ) (v : Fin N → ℂ) (Φ : ℝ) (i : Fin N) :
    MeasurableSet (isoGoodSet H P z v Φ i) := by
  have h1 : MeasurableSet {u : IsoUIdx N → ℂ |
      ∀ k : Fin N, ‖isoVec (upperMatrix u) z v i k‖ ≤ 5 ∧
        ‖isoRowVec (upperMatrix u) z v i k‖ ≤ 5} := by
    have : {u : IsoUIdx N → ℂ | ∀ k : Fin N, ‖isoVec (upperMatrix u) z v i k‖ ≤ 5 ∧
        ‖isoRowVec (upperMatrix u) z v i k‖ ≤ 5} =
        ⋂ k : Fin N, ({u | ‖isoVec (upperMatrix u) z v i k‖ ≤ 5} ∩
          {u | ‖isoRowVec (upperMatrix u) z v i k‖ ≤ 5}) := by ext u; simp
    rw [this]
    exact MeasurableSet.iInter fun k ↦
      (measurableSet_le (measurable_isoVec_upperMatrix z v i k).norm measurable_const).inter
        (measurableSet_le (measurable_isoRowVec_upperMatrix z v i k).norm measurable_const)
  have h2 : MeasurableSet {u : IsoUIdx N → ℂ |
      ∑ k : Fin N, ‖isoVec (upperMatrix u) z v i k‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2 ∧
      ∑ k : Fin N, ‖isoRowVec (upperMatrix u) z v i k‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2} :=
    (measurableSet_le (Finset.measurable_sum _ fun k _ ↦
        (measurable_isoVec_upperMatrix z v i k).norm.pow_const 2) measurable_const).inter
      (measurableSet_le (Finset.measurable_sum _ fun k _ ↦
        (measurable_isoRowVec_upperMatrix z v i k).norm.pow_const 2) measurable_const)
  have h3 : MeasurableSet {u : IsoUIdx N → ℂ |
      ∀ a b : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z a b‖ ≤ 3} := by
    have : {u : IsoUIdx N → ℂ |
        ∀ a b : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z a b‖ ≤ 3} =
        ⋂ a : Fin N, ⋂ b : Fin N,
          {u | ‖minorResolvent (upperMatrix u) (insert i ∅) z a b‖ ≤ 3} := by ext u; simp
    rw [this]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      measurableSet_le (measurable_minorResolvent_upperMatrix (insert i ∅) z a b).norm
        measurable_const
  have h4 : MeasurableSet {u : IsoUIdx N → ℂ |
      ∀ c : Fin N,
        ∑ b : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z c b‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2 ∧
        ∑ a : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z a c‖ ^ 2 ≤
          (N : ℝ) * Φ ^ 2} := by
    have : {u : IsoUIdx N → ℂ | ∀ c : Fin N,
        ∑ b : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z c b‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2 ∧
        ∑ a : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z a c‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2} =
        ⋂ c : Fin N,
          ({u | ∑ b : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z c b‖ ^ 2 ≤
              (N : ℝ) * Φ ^ 2} ∩
           {u | ∑ a : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z a c‖ ^ 2 ≤
              (N : ℝ) * Φ ^ 2}) := by ext u; simp
    rw [this]
    exact MeasurableSet.iInter fun c ↦
      (measurableSet_le (Finset.measurable_sum _ fun b _ ↦
          (measurable_minorResolvent_upperMatrix (insert i ∅) z c b).norm.pow_const 2)
          measurable_const).inter
        (measurableSet_le (Finset.measurable_sum _ fun a _ ↦
          (measurable_minorResolvent_upperMatrix (insert i ∅) z a c).norm.pow_const 2)
          measurable_const)
  have h5 : MeasurableSet {u : IsoUIdx N → ℂ |
      (1 / 2 : ℝ) ≤ ‖isoDiagDenom H P (upperMatrix u) z i‖} :=
    measurableSet_le measurable_const (measurable_isoDiagDenom_upperMatrix H P z i).norm
  have heq : isoGoodSet H P z v Φ i =
      {u | ∀ k : Fin N, ‖isoVec (upperMatrix u) z v i k‖ ≤ 5 ∧
        ‖isoRowVec (upperMatrix u) z v i k‖ ≤ 5} ∩
      ({u | ∑ k : Fin N, ‖isoVec (upperMatrix u) z v i k‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2 ∧
        ∑ k : Fin N, ‖isoRowVec (upperMatrix u) z v i k‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2} ∩
      ({u | ∀ a b : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z a b‖ ≤ 3} ∩
      ({u | ∀ c : Fin N,
        ∑ b : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z c b‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2 ∧
        ∑ a : Fin N, ‖minorResolvent (upperMatrix u) (insert i ∅) z a c‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2} ∩
      {u | (1 / 2 : ℝ) ≤ ‖isoDiagDenom H P (upperMatrix u) z i‖}))) := by
    ext u; simp [isoGoodSet]
  rw [heq]
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

theorem indepOf_isoVec (z : ℂ) (v : Fin N → ℂ) (i k : Fin N) :
    IndepOf (upperTouchSet i) (fun u : IsoUIdx N → ℂ ↦ isoVec (upperMatrix u) z v i k) :=
  IndepOf.finset_sum fun j _ ↦
    (indepOf_minorResolvent_of_mem (Finset.mem_insert_self i ∅) z k j).mul
      (indepOf_const _ (v j))

theorem indepOf_isoRowVec (z : ℂ) (v : Fin N → ℂ) (i k : Fin N) :
    IndepOf (upperTouchSet i) (fun u : IsoUIdx N → ℂ ↦ isoRowVec (upperMatrix u) z v i k) :=
  IndepOf.finset_sum fun j _ ↦
    (indepOf_const _ (star (v j))).mul
      (indepOf_minorResolvent_of_mem (Finset.mem_insert_self i ∅) z j k)

theorem indepOf_isoDiagDenom {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (z : ℂ) (i : Fin N) :
    IndepOf (upperTouchSet i) (fun u : IsoUIdx N → ℂ ↦ isoDiagDenom H P (upperMatrix u) z i) :=
  (indepOf_const _ (-z)).sub
    (IndepOf.finset_sum fun k _ ↦
      (indepOf_const _ (wignerEntryVar H P i k : ℂ)).mul
        (indepOf_minorResolvent_of_mem (Finset.mem_insert_self i ∅) z k k))

theorem indepOf_isoOffDiag_insert (z : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    IndepOf (upperTouchSet i)
      (fun u : IsoUIdx N → ℂ ↦ isoOffDiag (upperMatrix u) (insert i ∅) z v) :=
  IndepOf.finset_sum fun a _ ↦ IndepOf.finset_sum fun b _ ↦ by
    by_cases hab : a = b
    · intro _ _; simp [hab]
    · intro u w
      simp only [ite_eq_right hab]
      exact congrArg (fun x ↦ star (v a) * x * v b)
        (indepOf_minorResolvent_of_mem (Finset.mem_insert_self i ∅) z a b u w)

theorem replaceSet_mem_isoGoodSet_iff {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (z : ℂ) (v : Fin N → ℂ) (Φ : ℝ) (i : Fin N)
    (u : IsoUIdx N → ℂ) (w : {p // p ∈ upperTouchSet i} → ℂ) :
    replaceSet (upperTouchSet i) u w ∈ isoGoodSet H P z v Φ i ↔
      u ∈ isoGoodSet H P z v Φ i := by
  simp only [isoGoodSet, Set.mem_ofPred_eq]
  have hV (k : Fin N) := indepOf_isoVec z v i k u w
  have hRV (k : Fin N) := indepOf_isoRowVec z v i k u w
  have hG (a b : Fin N) := indepOf_minorResolvent_of_mem (Finset.mem_insert_self i ∅) z a b u w
  have hD := indepOf_isoDiagDenom H P z i u w
  simp only [hV, hRV, hG, hD]


end ConditionalIsotropicPartialExp

end ProbabilityTheory
