module

public import PaperLib.Analysis.OperatorAlgebraClassification.UnitaryK1
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Strong Asymptotic Unitary Equivalence and Homotopy Path Upgrading

This module develops $C^*$-algebraic homotopy-to-unitary-path machinery used in the
Kirchberg--Phillips UCT-free homotopy classification theorem:
1. Unitary conjugation (`CStarAlgebra.unitaryConj`, `CStarAlgebra.conjStarAlgHom`) and norm
   invariance lemmas.
2. Strong asymptotic unitary equivalence (`CStarAlgebra.StrongAsympUnitaryEquiv`) and its
   implication to `CStarAlgebra.HomotopicStarAlgHom`
   (`CStarAlgebra.StrongAsympUnitaryEquiv.homotopicStarAlgHom`).
3. Path gluing (`CStarAlgebra.concatUnitaryPaths`) and the iterative reduction from the basic
   homotopy-to-unitary-path property (`CStarAlgebra.HasBasicHomotopyPath`) to strong asymptotic
   unitary equivalence of any two homotopic unital $*$-homomorphisms out of a separable unital
   $C^*$-algebra (`CStarAlgebra.strongAsympUnitaryEquiv_of_hasBasicHomotopyPath`).
-/

@[expose] public section
noncomputable section

open Filter Topology TopologicalSpace
open scoped CStarAlgebra unitInterval

namespace CStarAlgebra

section UnitaryConj

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Inner automorphism `a ↦ u * a * star u` induced by a unitary `u ∈ unitary B`. -/
def unitaryConj (u : unitary B) : B ≃⋆ₐ[ℂ] B where
  toFun b := (u : B) * b * star (u : B)
  invFun b := star (u : B) * b * (u : B)
  left_inv b := by
    have h1 : star (u : B) * (u : B) = 1 := u.2.1
    calc star (u : B) * ((u : B) * b * star (u : B)) * (u : B)
        = (star (u : B) * (u : B)) * b * (star (u : B) * (u : B)) := by noncomm_ring
      _ = b := by rw [h1, one_mul, mul_one]
  right_inv b := by
    have h2 : (u : B) * star (u : B) = 1 := u.2.2
    calc (u : B) * (star (u : B) * b * (u : B)) * star (u : B)
        = ((u : B) * star (u : B)) * b * ((u : B) * star (u : B)) := by noncomm_ring
      _ = b := by rw [h2, one_mul, mul_one]
  map_mul' x y := by
    have h1 : star (u : B) * (u : B) = 1 := u.2.1
    calc (u : B) * (x * y) * star (u : B)
        = (u : B) * x * 1 * y * star (u : B) := by noncomm_ring
      _ = (u : B) * x * (star (u : B) * (u : B)) * y * star (u : B) := by rw [h1]
      _ = ((u : B) * x * star (u : B)) * ((u : B) * y * star (u : B)) := by noncomm_ring
  map_add' x y := by noncomm_ring
  map_smul' c x := by simp
  map_star' x := by simp [star_mul, mul_assoc]

@[simp, grind =] lemma unitaryConj_apply (u : unitary B) (b : B) :
    unitaryConj u b = (u : B) * b * star (u : B) := rfl

@[simp, grind =] lemma unitaryConj_symm_apply (u : unitary B) (b : B) :
    (unitaryConj u).symm b = star (u : B) * b * (u : B) := rfl

@[grind =] lemma unitaryConj_one (b : B) : unitaryConj (1 : unitary B) b = b := by
  simp [unitaryConj_apply]

lemma unitaryConj_mul (u v : unitary B) (b : B) :
    unitaryConj (u * v) b = unitaryConj u (unitaryConj v b) := by
  simp [unitaryConj_apply, star_mul, mul_assoc]

lemma norm_unitaryConj (u : unitary B) (b : B) : ‖(u : B) * b * star (u : B)‖ = ‖b‖ :=
  (StarAlgEquiv.isometry (unitaryConj u)).norm_map_of_map_zero (map_zero _) b

lemma norm_unitary_conj_sub (u : unitary B) (x y : B) :
    ‖(u : B) * x * star (u : B) - y‖ = ‖x - star (u : B) * y * (u : B)‖ := by
  have h : (u : B) * (x - star (u : B) * y * (u : B)) * star (u : B) =
      (u : B) * x * star (u : B) - y := by
    have h2 : (u : B) * star (u : B) = 1 := u.2.2
    calc (u : B) * (x - star (u : B) * y * (u : B)) * star (u : B)
        = (u : B) * x * star (u : B) -
            ((u : B) * star (u : B)) * y * ((u : B) * star (u : B)) := by noncomm_ring
      _ = (u : B) * x * star (u : B) - y := by rw [h2, one_mul, mul_one]
  rw [← h, norm_unitaryConj]

lemma norm_unitary_mul_left (u : unitary B) (x : B) : ‖(u : B) * x‖ = ‖x‖ := by
  have hle1 : ‖(u : B) * x‖ ≤ ‖x‖ := by
    have hu : ‖(u : B)‖ ≤ 1 := by
      rcases subsingleton_or_nontrivial B with _ | _
      · simp [Subsingleton.elim (u : B) 0]
      · exact (CStarRing.norm_coe_unitary u).le
    calc ‖(u : B) * x‖ ≤ ‖(u : B)‖ * ‖x‖ := norm_mul_le _ _
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  have hle2 : ‖x‖ ≤ ‖(u : B) * x‖ := by
    have hsu : ‖star (u : B)‖ ≤ 1 := by
      rw [norm_star]
      rcases subsingleton_or_nontrivial B with _ | _
      · simp [Subsingleton.elim (u : B) 0]
      · exact (CStarRing.norm_coe_unitary u).le
    calc ‖x‖ = ‖star (u : B) * ((u : B) * x)‖ := by rw [← mul_assoc, u.2.1, one_mul]
      _ ≤ ‖star (u : B)‖ * ‖(u : B) * x‖ := norm_mul_le _ _
      _ ≤ 1 * ‖(u : B) * x‖ := mul_le_mul_of_nonneg_right hsu (norm_nonneg _)
      _ = ‖(u : B) * x‖ := one_mul _
  exact le_antisymm hle1 hle2

private lemma norm_unitary_mul_right (u : unitary B) (x : B) : ‖x * (u : B)‖ = ‖x‖ := by
  rw [← norm_star, star_mul, ← Unitary.coe_star, norm_unitary_mul_left (star u), norm_star]

lemma norm_unitary_conj_comm (u : unitary B) (x y : B) :
    ‖(u : B) * x * star (u : B) - y‖ = ‖(u : B) * x - y * (u : B)‖ := by
  have h : ((u : B) * x * star (u : B) - y) * (u : B) = (u : B) * x - y * (u : B) := by
    calc ((u : B) * x * star (u : B) - y) * (u : B)
        = (u : B) * x * (star (u : B) * (u : B)) - y * (u : B) := by noncomm_ring
      _ = (u : B) * x - y * (u : B) := by rw [u.2.1, mul_one]
  rw [← h, norm_unitary_mul_right]

/-- Conjugating a unital $*$-homomorphism by a unitary `u ∈ unitary B`. -/
def conjStarAlgHom (u : unitary B) (φ : A →⋆ₐ[ℂ] B) : A →⋆ₐ[ℂ] B :=
  (unitaryConj u).toStarAlgHom.comp φ

@[simp, grind =] lemma conjStarAlgHom_apply (u : unitary B) (φ : A →⋆ₐ[ℂ] B) (a : A) :
    conjStarAlgHom u φ a = (u : B) * φ a * star (u : B) := rfl

end UnitaryConj

section StrongAsymp

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Two unital $*$-homomorphisms `φ, ψ : A →⋆ₐ[ℂ] B` are *strongly asymptotically unitarily
equivalent* if there is a continuous path `u : ℝ → unitary B` with `u 0 = 1` such that
`u t * φ a * star (u t) → ψ a` as `t → +∞` for every `a : A`. -/
def StrongAsympUnitaryEquiv (φ ψ : A →⋆ₐ[ℂ] B) : Prop :=
  ∃ u : ℝ → unitary B, Continuous u ∧ u 0 = 1 ∧
    ∀ a : A, Tendsto (fun t : ℝ ↦ (u t : B) * φ a * star (u t : B)) atTop (𝓝 (ψ a))

/-- Strong asymptotic unitary equivalence implies pointwise norm-continuous homotopy. -/
theorem StrongAsympUnitaryEquiv.homotopicStarAlgHom {φ ψ : A →⋆ₐ[ℂ] B}
    (h : StrongAsympUnitaryEquiv φ ψ) : HomotopicStarAlgHom φ ψ := by
  rcases h with ⟨u, hu_cont, hu0, hlim⟩
  let H : I → (A →⋆ₐ[ℂ] B) := fun t ↦
    if ht : (t : ℝ) < 1 then conjStarAlgHom (u ((t : ℝ) / (1 - (t : ℝ)))) φ else ψ
  refine ⟨H, fun a ↦ ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : (t : ℝ) < 1
    · have hopen : {s : I | (s : ℝ) < 1} ∈ 𝓝 t :=
        (isOpen_lt continuous_subtype_val continuous_const).mem_nhds ht
      have heq : (fun s : I ↦ H s a) =ᶠ[𝓝 t]
          (fun s : I ↦ (u ((s : ℝ) / (1 - (s : ℝ))) : B) * φ a *
            star (u ((s : ℝ) / (1 - (s : ℝ))) : B)) := by
        filter_upwards [hopen] with s hs
        have hs' : (s : ℝ) < 1 := hs
        simp only [H, dite_eq_left hs', conjStarAlgHom_apply]
      refine ContinuousAt.congr ?_ heq.symm
      have hden : (1 : ℝ) - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
      have hdiv : ContinuousAt (fun s : I ↦ (s : ℝ) / (1 - (s : ℝ))) t :=
        continuous_subtype_val.continuousAt.div
          (continuous_const.sub continuous_subtype_val).continuousAt hden
      have huc : ContinuousAt (fun s : I ↦ (u ((s : ℝ) / (1 - (s : ℝ))) : B)) t :=
        continuous_subtype_val.continuousAt.comp ((hu_cont.continuousAt).comp hdiv)
      exact (huc.mul continuousAt_const).mul (continuous_star.continuousAt.comp huc)
    · have ht1 : (t : ℝ) = 1 := le_antisymm t.2.2 (le_of_not_gt ht)
      have hHt : H t a = ψ a := by simp only [H, dite_eq_right ht]
      rw [ContinuousAt, hHt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hlim a) ε hε
      let M' : ℝ := max M 1
      have hM'pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      let δ : ℝ := 1 / (M' + 1)
      have hnhds : {s : I | 1 - δ < (s : ℝ)} ∈ 𝓝 t := by
        refine (isOpen_lt continuous_const continuous_subtype_val).mem_nhds ?_
        change 1 - δ < (t : ℝ)
        have hδpos : 0 < δ := by positivity
        rw [ht1]; linarith
      filter_upwards [hnhds] with s hs
      by_cases hs1 : (s : ℝ) < 1
      · simp only [H, dite_eq_left hs1, conjStarAlgHom_apply]
        have hpos : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
        have hlt : 1 - (s : ℝ) < δ := by
          change 1 - δ < (s : ℝ) at hs; linarith
        have hge : M ≤ (s : ℝ) / (1 - (s : ℝ)) := by
          rw [le_div_iff₀ hpos]
          have hM' : M' * (1 - (s : ℝ)) < M' * δ :=
            mul_lt_mul_of_pos_left hlt hM'pos
          have hcalc : M' * δ = 1 - δ := by
            dsimp [δ]; field_simp; ring
          have hle1 : M * (1 - (s : ℝ)) ≤ M' * (1 - (s : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left M 1) hpos.le
          change 1 - δ < (s : ℝ) at hs
          linarith
        exact hM _ hge
      · simp only [H, dite_eq_right hs1, dist_self, hε]
  · ext a
    simp [H, hu0]
  · ext a
    simp [H]

end StrongAsymp

/-- The basic homotopy-to-unitary-path property for a pair of unital $C^*$-algebras `(A, B)`:
every homotopy `H : I → (A →⋆ₐ[ℂ] B)` can be tracked uniformly on any finite subset `F ⊆ A`
within `ε` by a continuous unitary path starting at `1`. -/
def HasBasicHomotopyPath (A B : Type*) [CStarAlgebra A] [CStarAlgebra B] : Prop :=
  ∀ (H : I → (A →⋆ₐ[ℂ] B)), (∀ a : A, Continuous fun t ↦ H t a) →
    ∀ (F : Finset A) {ε : ℝ}, 0 < ε →
      ∃ u : I → unitary B, Continuous u ∧ u 0 = 1 ∧
        ∀ t : I, ∀ a ∈ F, ‖(u t : B) * H 0 a * star (u t : B) - H t a‖ < ε

section PathGluing

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Helper: clamping a real number `t` into `unitInterval`. -/
def clampUnit (t : ℝ) : I :=
  ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

lemma continuous_clampUnit : Continuous clampUnit :=
  Continuous.subtype_mk
    (continuous_const.max (continuous_const.min continuous_id)) _

lemma clampUnit_of_le_zero {t : ℝ} (ht : t ≤ 0) : clampUnit t = 0 := by
  ext; simp [clampUnit, min_eq_right (ht.trans zero_le_one), max_eq_left ht]

lemma clampUnit_of_one_le {t : ℝ} (ht : 1 ≤ t) : clampUnit t = 1 := by
  ext; simp [clampUnit, min_eq_left ht]

lemma clampUnit_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (clampUnit t : ℝ) = t := by
  simp [clampUnit, min_eq_right h1, h0]

/-- Glue a sequence of unitary paths `w : ℕ → (I → unitary B)` with `w n 0 = 1` into a single
continuous path `W : ℝ → unitary B` with `W 0 = 1` such that on `[n, n + 1]`,
`W t = w n (t - n) * W n`. -/
def glueUnitarySeq (w : ℕ → I → unitary B) : ℕ → unitary B
  | 0 => 1
  | n + 1 => w n 1 * glueUnitarySeq w n

@[simp] lemma glueUnitarySeq_zero (w : ℕ → I → unitary B) :
    glueUnitarySeq w 0 = 1 := rfl

@[simp] lemma glueUnitarySeq_succ (w : ℕ → I → unitary B) (n : ℕ) :
    glueUnitarySeq w (n + 1) = w n 1 * glueUnitarySeq w n := rfl

/-- Continuous path on `ℝ` built by concatenating `w n` on `[n, n + 1]`. -/
def concatUnitaryPaths (w : ℕ → I → unitary B) (t : ℝ) : unitary B :=
  if t ≤ 0 then 1
  else
    let n : ℕ := Nat.floor t
    w n (clampUnit (t - (n : ℝ))) * glueUnitarySeq w n

lemma concatUnitaryPaths_zero (w : ℕ → I → unitary B) :
    concatUnitaryPaths w 0 = 1 := by
  simp [concatUnitaryPaths]

lemma concatUnitaryPaths_nat (w : ℕ → I → unitary B) (hw0 : ∀ n, w n 0 = 1) (n : ℕ) :
    concatUnitaryPaths w (n : ℝ) = glueUnitarySeq w n := by
  rcases n with _ | n
  · simp [concatUnitaryPaths, glueUnitarySeq]
  · have hpos : ¬ (((n + 1 : ℕ) : ℝ) ≤ 0) := by
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      linarith
    simp only [concatUnitaryPaths, hpos, ↓reduceIte, Nat.floor_natCast, sub_self]
    rw [clampUnit_of_le_zero le_rfl, hw0, one_mul]

lemma concatUnitaryPaths_eq_on (w : ℕ → I → unitary B) (hw0 : ∀ n, w n 0 = 1) (n : ℕ)
    {t : ℝ} (h1 : (n : ℝ) ≤ t) (h2 : t ≤ (n : ℝ) + 1) :
    concatUnitaryPaths w t = w n (clampUnit (t - (n : ℝ))) * glueUnitarySeq w n := by
  by_cases ht0 : t ≤ 0
  · have hn0 : n = 0 := by
      have : (n : ℝ) ≤ 0 := h1.trans ht0
      exact_mod_cast le_antisymm this (Nat.cast_nonneg n)
    subst hn0
    have ht : t = 0 := le_antisymm ht0 (by simpa using h1)
    subst ht
    simp [concatUnitaryPaths, clampUnit_of_le_zero le_rfl, hw0, glueUnitarySeq]
  · by_cases hlt : t < (n : ℝ) + 1
    · have hfl : Nat.floor t = n := (Nat.floor_eq_iff (le_of_not_ge ht0)).mpr ⟨h1, hlt⟩
      simp [concatUnitaryPaths, ht0, hfl]
    · have heq : t = ((n + 1 : ℕ) : ℝ) := by
        push_cast; exact le_antisymm h2 (le_of_not_gt hlt)
      rw [heq, concatUnitaryPaths_nat w hw0 (n + 1)]
      have hsub : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hsub, clampUnit_of_one_le le_rfl, glueUnitarySeq]

lemma continuous_concatUnitaryPaths (w : ℕ → I → unitary B)
    (hw_cont : ∀ n, Continuous (w n)) (hw0 : ∀ n, w n 0 = 1) :
    Continuous (concatUnitaryPaths w) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht0 : t < 0
  · have hmem : {s : ℝ | s ≤ 0} ∈ 𝓝 t :=
      Filter.mem_of_superset ((isOpen_gt' (0 : ℝ)).mem_nhds ht0) (fun _ hs ↦ le_of_lt hs)
    refine (continuousAt_const (y := (1 : unitary B))).congr ?_
    filter_upwards [hmem] with s hs
    simp [concatUnitaryPaths, hs]
  · have ht_nn : 0 ≤ t := le_of_not_gt ht0
    let n : ℕ := Nat.floor t
    by_cases hgt : (n : ℝ) < t
    · have hlt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
      have hnhds : Set.Ioo (n : ℝ) ((n : ℝ) + 1) ∈ 𝓝 t := Ioo_mem_nhds hgt hlt
      have heq : concatUnitaryPaths w =ᶠ[𝓝 t]
          fun s ↦ w n (clampUnit (s - (n : ℝ))) * glueUnitarySeq w n := by
        filter_upwards [hnhds] with s hs
        exact concatUnitaryPaths_eq_on w hw0 n hs.1.le hs.2.le
      refine ContinuousAt.congr ?_ heq.symm
      exact (((hw_cont n).comp (continuous_clampUnit.comp (continuous_id.sub continuous_const))).mul
        continuous_const).continuousAt
    · have htn : t = (n : ℝ) := le_antisymm (le_of_not_gt hgt) (Nat.floor_le ht_nn)
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · rcases n with _ | m
        · have hnhds : Set.Iic t ∈ 𝓝[≤] t := self_mem_nhdsWithin
          refine (continuousWithinAt_const (b := (1 : unitary B))).congr_of_eventuallyEq ?_
            (by rw [htn]; simp [concatUnitaryPaths])
          filter_upwards [hnhds] with s hs
          have hs0 : s ≤ 0 := by rw [htn] at hs; simpa using hs
          simp [concatUnitaryPaths, hs0]
        · have hlt_m : (m : ℝ) < t := by rw [htn]; push_cast; linarith
          have hnhds : Set.Icc (m : ℝ) t ∈ 𝓝[≤] t :=
            Filter.mem_of_superset
              (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hlt_m)) self_mem_nhdsWithin)
              (fun s ⟨h1, h2⟩ ↦ ⟨le_of_lt h1, h2⟩)
          have hc : ContinuousWithinAt
              (fun s ↦ w m (clampUnit (s - (m : ℝ))) * glueUnitarySeq w m) (Set.Iic t) t :=
            (((hw_cont m).comp (continuous_clampUnit.comp (continuous_id.sub continuous_const))).mul
              continuous_const).continuousWithinAt
          refine hc.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [hnhds] with s hs
            exact concatUnitaryPaths_eq_on w hw0 m hs.1 (hs.2.trans (by rw [htn]; push_cast; rfl))
          · exact concatUnitaryPaths_eq_on w hw0 m hlt_m.le (by rw [htn]; push_cast; rfl)
      · have hgt_n : t < (n : ℝ) + 1 := by rw [htn]; linarith
        have hnhds : Set.Icc t ((n : ℝ) + 1) ∈ 𝓝[≥] t :=
          Filter.mem_of_superset
            (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hgt_n)))
            (fun s ⟨h1, h2⟩ ↦ ⟨h1, le_of_lt h2⟩)
        have hc : ContinuousWithinAt
            (fun s ↦ w n (clampUnit (s - (n : ℝ))) * glueUnitarySeq w n) (Set.Ici t) t :=
          (((hw_cont n).comp (continuous_clampUnit.comp (continuous_id.sub continuous_const))).mul
            continuous_const).continuousWithinAt
        refine hc.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hnhds] with s hs
          exact concatUnitaryPaths_eq_on w hw0 n (by rw [← htn]; exact hs.1) hs.2
        · exact concatUnitaryPaths_eq_on w hw0 n (by rw [htn]) hgt_n.le

/-- Iterative upgrade: for separable `A`, `HasBasicHomotopyPath A B` implies that every two
homotopic unital $*$-homomorphisms `φ, ψ : A →⋆ₐ[ℂ] B` are strongly asymptotically unitarily
equivalent. -/
theorem strongAsympUnitaryEquiv_of_hasBasicHomotopyPath [SeparableSpace A]
    (hbasic : HasBasicHomotopyPath A B) {φ ψ : A →⋆ₐ[ℂ] B}
    (h : HomotopicStarAlgHom φ ψ) : StrongAsympUnitaryEquiv φ ψ := by
  classical
  rcases h with ⟨H₀, hH₀_cont, hH₀0, hH₀1⟩
  rcases isEmpty_or_nonempty A with hempty | hne
  · exact ⟨fun _ ↦ 1, continuous_const, rfl, fun a ↦ (hempty.false a).elim⟩
  obtain ⟨seq, hseq_dense⟩ := TopologicalSpace.exists_dense_seq A
  let F : ℕ → Finset A := fun n ↦ (Finset.range (n + 1)).image seq
  have mkStep : ∀ (n : ℕ) (H : I → (A →⋆ₐ[ℂ] B)), (∀ a, Continuous fun t ↦ H t a) →
      { u : I → unitary B // Continuous u ∧ u 0 = 1 ∧
        ∀ t : I, ∀ a ∈ F n,
          ‖(u t : B) * H 0 a * star (u t : B) - H t a‖ < (1 / 2 : ℝ) ^ (n + 1) } :=
    fun n H hHc ↦
      let hex := hbasic H hHc (F n) (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1))
      ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let nextH : (I → (A →⋆ₐ[ℂ] B)) → (I → unitary B) → (I → (A →⋆ₐ[ℂ] B)) :=
    fun H u t ↦ conjStarAlgHom (u 1 * star (u t)) (H t)
  have hnextH_cont : ∀ (H : I → (A →⋆ₐ[ℂ] B)) (u : I → unitary B),
      (∀ a, Continuous fun t ↦ H t a) → Continuous u →
      ∀ a, Continuous fun t ↦ nextH H u t a := by
    intro H u hHc huc a
    have hv : Continuous fun t : I ↦ ((u 1 * star (u t) : unitary B) : B) :=
      continuous_subtype_val.comp (continuous_const.mul (continuous_star.comp huc))
    exact (hv.mul (hHc a)).mul (continuous_star.comp hv)
  let build : ℕ → { H : I → (A →⋆ₐ[ℂ] B) // ∀ a, Continuous fun t ↦ H t a } :=
    Nat.rec ⟨H₀, hH₀_cont⟩ fun n prev ↦
      let u := (mkStep n prev.1 prev.2).1
      let hu_cont := (mkStep n prev.1 prev.2).2.1
      ⟨nextH prev.1 u, hnextH_cont prev.1 u prev.2 hu_cont⟩
  let u : ℕ → I → unitary B := fun n ↦ (mkStep n (build n).1 (build n).2).1
  have hu_cont : ∀ n, Continuous (u n) := fun n ↦ (mkStep n (build n).1 (build n).2).2.1
  have hu0 : ∀ n, u n 0 = 1 := fun n ↦ (mkStep n (build n).1 (build n).2).2.2.1
  have hu_est : ∀ n (t : I), ∀ a ∈ F n,
      ‖(u n t : B) * (build n).1 0 a * star (u n t : B) - (build n).1 t a‖ <
        (1 / 2 : ℝ) ^ (n + 1) :=
    fun n ↦ (mkStep n (build n).1 (build n).2).2.2.2
  have hbuild_one : ∀ n, (build n).1 1 = ψ := by
    intro n
    induction n with
    | zero => exact hH₀1
    | succ n ih =>
      ext a
      change ((u n 1 * star (u n 1) : unitary B) : B) * (build n).1 1 a *
        star ((u n 1 * star (u n 1) : unitary B) : B) = ψ a
      have h1 : u n 1 * star (u n 1) = 1 := Subtype.ext (u n 1).2.2
      rw [h1, ih]
      simp
  have hbuild_zero : ∀ n, (build n).1 0 = conjStarAlgHom (glueUnitarySeq u n) φ := by
    intro n
    induction n with
    | zero =>
      ext a; change H₀ 0 a = _; rw [hH₀0]; simp [glueUnitarySeq]
    | succ n ih =>
      ext a
      change ((u n 1 * star (u n 0) : unitary B) : B) * (build n).1 0 a *
        star ((u n 1 * star (u n 0) : unitary B) : B) =
        (glueUnitarySeq u (n + 1) : B) * φ a * star (glueUnitarySeq u (n + 1) : B)
      rw [hu0 n, star_one, mul_one, ih]
      simp [glueUnitarySeq, star_mul, mul_assoc]
  let W : ℝ → unitary B := concatUnitaryPaths u
  refine ⟨W, continuous_concatUnitaryPaths u hu_cont hu0, concatUnitaryPaths_zero u, ?_⟩
  -- First prove convergence on each element `seq k`
  have hlim_seq : ∀ k : ℕ,
      Tendsto (fun t : ℝ ↦ (W t : B) * φ (seq k) * star (W t : B)) atTop (𝓝 (ψ (seq k))) := by
    intro k
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨(max k N + 1 : ℕ), fun t ht ↦ ?_⟩
    have ht_nn : 0 ≤ t := le_trans (Nat.cast_nonneg _) ht
    let n : ℕ := Nat.floor t
    have hn_ge : max k N + 1 ≤ n := (Nat.le_floor_iff ht_nn).mpr ht
    have hn_pos : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn_ge
    let m : ℕ := n - 1
    have hnm : m + 1 = n := Nat.sub_add_cancel hn_pos
    have hm_ge_k : k ≤ m := le_trans (le_max_left k N) (by omega)
    have hm_ge_N : N ≤ m := le_trans (le_max_right k N) (by omega)
    have hseq_mem_m : seq k ∈ F m :=
      Finset.mem_image_of_mem seq (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_ge_k))
    have hseq_mem_m1 : seq k ∈ F (m + 1) :=
      Finset.mem_image_of_mem seq
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_succ_of_le hm_ge_k)))
    let s : I := clampUnit (t - ((m + 1 : ℕ) : ℝ))
    have hWt : W t = u (m + 1) s * glueUnitarySeq u (m + 1) :=
      concatUnitaryPaths_eq_on u hu0 (m + 1)
        (by rw [hnm]; exact Nat.floor_le ht_nn)
        (by rw [hnm]; exact (Nat.lt_floor_add_one t).le)
    have hLHS : (W t : B) * φ (seq k) * star (W t : B) =
        (u (m + 1) s : B) * (build (m + 1)).1 0 (seq k) * star (u (m + 1) s : B) := by
      rw [hWt, hbuild_zero (m + 1)]
      simp [star_mul, mul_assoc]
    have h1 : ‖(W t : B) * φ (seq k) * star (W t : B) - (build (m + 1)).1 s (seq k)‖ <
        (1 / 2 : ℝ) ^ (m + 2) := by
      rw [hLHS]; exact hu_est (m + 1) s (seq k) hseq_mem_m1
    have h2a : ‖(build (m + 1)).1 s (seq k) -
        (u m 1 : B) * (build m).1 0 (seq k) * star (u m 1 : B)‖ < (1 / 2 : ℝ) ^ (m + 1) := by
      change ‖((u m 1 * star (u m s) : unitary B) : B) * (build m).1 s (seq k) *
        star ((u m 1 * star (u m s) : unitary B) : B) -
        (u m 1 : B) * (build m).1 0 (seq k) * star (u m 1 : B)‖ < (1 / 2 : ℝ) ^ (m + 1)
      have hrew : ((u m 1 * star (u m s) : unitary B) : B) * (build m).1 s (seq k) *
          star ((u m 1 * star (u m s) : unitary B) : B) -
          (u m 1 : B) * (build m).1 0 (seq k) * star (u m 1 : B) =
          ((u m 1 * star (u m s) : unitary B) : B) *
            ((build m).1 s (seq k) - (u m s : B) * (build m).1 0 (seq k) * star (u m s : B)) *
            star ((u m 1 * star (u m s) : unitary B) : B) := by
        have hs1 : star (u m s : B) * (u m s : B) = 1 := (u m s).2.1
        simp only [Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star]
        calc (u m 1 : B) * star (u m s : B) * (build m).1 s (seq k) *
                ((u m s : B) * star (u m 1 : B)) -
              (u m 1 : B) * (build m).1 0 (seq k) * star (u m 1 : B)
            = (u m 1 : B) * star (u m s : B) * (build m).1 s (seq k) * (u m s : B) *
                star (u m 1 : B) -
              (u m 1 : B) * (star (u m s : B) * (u m s : B)) * (build m).1 0 (seq k) *
                (star (u m s : B) * (u m s : B)) * star (u m 1 : B) := by
                rw [hs1]; noncomm_ring
          _ = (u m 1 : B) * star (u m s : B) *
              ((build m).1 s (seq k) - (u m s : B) * (build m).1 0 (seq k) * star (u m s : B)) *
              ((u m s : B) * star (u m 1 : B)) := by noncomm_ring
      rw [hrew, norm_unitaryConj, norm_sub_rev]
      exact hu_est m s (seq k) hseq_mem_m
    have h2b : ‖(u m 1 : B) * (build m).1 0 (seq k) * star (u m 1 : B) - ψ (seq k)‖ <
        (1 / 2 : ℝ) ^ (m + 1) := by
      rw [← hbuild_one m]; exact hu_est m 1 (seq k) hseq_mem_m
    have hpow_le : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_ge_N
    have htot : dist ((W t : B) * φ (seq k) * star (W t : B)) (ψ (seq k)) < ε := by
      rw [dist_eq_norm]
      have htri : ‖(W t : B) * φ (seq k) * star (W t : B) - ψ (seq k)‖ ≤
          ‖(W t : B) * φ (seq k) * star (W t : B) - (build (m + 1)).1 s (seq k)‖ +
          ‖(build (m + 1)).1 s (seq k) - (u m 1 : B) * (build m).1 0 (seq k) * star (u m 1 : B)‖ +
          ‖(u m 1 : B) * (build m).1 0 (seq k) * star (u m 1 : B) - ψ (seq k)‖ := by
        calc ‖(W t : B) * φ (seq k) * star (W t : B) - ψ (seq k)‖
            = ‖((W t : B) * φ (seq k) * star (W t : B) - (build (m + 1)).1 s (seq k)) +
                (((build (m + 1)).1 s (seq k) -
                    (u m 1 : B) * (build m).1 0 (seq k) * star (u m 1 : B)) +
                  ((u m 1 : B) * (build m).1 0 (seq k) * star (u m 1 : B) - ψ (seq k)))‖ := by
                abel_nf
          _ ≤ ‖(W t : B) * φ (seq k) * star (W t : B) - (build (m + 1)).1 s (seq k)‖ +
              ‖((build (m + 1)).1 s (seq k) -
                  (u m 1 : B) * (build m).1 0 (seq k) * star (u m 1 : B)) +
                ((u m 1 : B) * (build m).1 0 (seq k) * star (u m 1 : B) - ψ (seq k))‖ :=
              norm_add_le _ _
          _ ≤ _ := by
              have hna := norm_add_le
                ((build (m + 1)).1 s (seq k) -
                  (u m 1 : B) * (build m).1 0 (seq k) * star (u m 1 : B))
                ((u m 1 : B) * (build m).1 0 (seq k) * star (u m 1 : B) - ψ (seq k))
              linarith
      have hpow_calc : (1 / 2 : ℝ) ^ (m + 2) + (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) ≤
          2 * (1 / 2 : ℝ) ^ m := by
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
        ring_nf; linarith
      linarith
    exact htot
  -- Extend convergence from the dense sequence to all `a : A` by 1-Lipschitzness
  intro a
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy_dist, hy_mem⟩ := Metric.dense_iff.mp hseq_dense a (ε / 3) (by linarith)
  rcases hy_mem with ⟨k, rfl⟩
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hlim_seq k) (ε / 3) (by linarith)
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖(W t : B) * φ a * star (W t : B) - (W t : B) * φ (seq k) * star (W t : B)‖ ≤
      ‖a - seq k‖ := by
    have heq : (W t : B) * φ a * star (W t : B) - (W t : B) * φ (seq k) * star (W t : B) =
        (W t : B) * φ (a - seq k) * star (W t : B) := by
      rw [map_sub]; noncomm_ring
    rw [heq, norm_unitaryConj]
    exact NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom (a - seq k)
  have h2 : ‖(W t : B) * φ (seq k) * star (W t : B) - ψ (seq k)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hT t ht
  have h3 : ‖ψ (seq k) - ψ a‖ ≤ ‖a - seq k‖ := by
    rw [norm_sub_rev, ← map_sub]
    exact NonUnitalStarAlgHom.norm_apply_le ψ.toNonUnitalStarAlgHom (a - seq k)
  have hdist : ‖a - seq k‖ < ε / 3 := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy_dist
  have htri : ‖(W t : B) * φ a * star (W t : B) - ψ a‖ ≤
      ‖(W t : B) * φ a * star (W t : B) - (W t : B) * φ (seq k) * star (W t : B)‖ +
      ‖(W t : B) * φ (seq k) * star (W t : B) - ψ (seq k)‖ + ‖ψ (seq k) - ψ a‖ := by
    calc ‖(W t : B) * φ a * star (W t : B) - ψ a‖
        = ‖((W t : B) * φ a * star (W t : B) - (W t : B) * φ (seq k) * star (W t : B)) +
            (((W t : B) * φ (seq k) * star (W t : B) - ψ (seq k)) + (ψ (seq k) - ψ a))‖ := by
          abel_nf
      _ ≤ ‖(W t : B) * φ a * star (W t : B) - (W t : B) * φ (seq k) * star (W t : B)‖ +
          ‖((W t : B) * φ (seq k) * star (W t : B) - ψ (seq k)) + (ψ (seq k) - ψ a)‖ :=
          norm_add_le _ _
      _ ≤ _ := by
          have hna := norm_add_le
            ((W t : B) * φ (seq k) * star (W t : B) - ψ (seq k)) (ψ (seq k) - ψ a)
          linarith
  linarith

end PathGluing

end CStarAlgebra
