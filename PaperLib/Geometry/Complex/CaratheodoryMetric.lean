module

public import PaperLib.Geometry.BoundedSymmetricDomain.UnitBall
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

import PaperLib.Analysis.SeveralComplexVariablesDbar.RangeNormalFamily
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Carathéodory Pseudo-Distance, Infinitesimal Reiffen Metric, and Extremal Existence

Invariant Carathéodory geometry on complex domains and complex manifolds built on
`TauCeti.pseudoHyperbolicExpr`, `Complex.unitBallMobius`, and multivariable Montel compactness
(`Complex.exists_subseq_tendstoUniformlyOn_of_bounded_holomorphic`).

## Main declarations

* `Complex.unitBallMobius_complex_eq`, `Complex.eqOn_mul_of_norm_eq_of_mapsTo_unitDisc`.
* `Complex.caratheodoryDistOn`, `Complex.caratheodoryDistOn_eq_sSup_zero`,
  `Complex.caratheodoryDistOn_of_isBiholomorphicOn`, `Complex.caratheodoryDistOn_unitDisc`.
* `Complex.caratheodoryReiffenOn`, `Complex.caratheodoryReiffenOn_unitBall`,
  `Complex.sqrt_bergman_unitBall_eq`, `Complex.innerCaratheodoryDistOn`,
  `Complex.caratheodoryDistOn_le_innerCaratheodoryDistOn`,
  `Complex.exists_caratheodory_extremal_open`.
* `TauCeti.caratheodoryDist`, `TauCeti.caratheodoryReiffen`, `TauCeti.innerCaratheodoryDist`,
  `TauCeti.caratheodoryDist_le_innerCaratheodoryDist`,
  `TauCeti.exists_caratheodory_extremal_of_normalFamily`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold

section AbstractSupHelpers
private lemma hasDerivAt_unitDiscMoebiusFormula_self {a : ℂ} (ha : ‖a‖ < 1) :
    HasDerivAt (fun w ↦ (w - a) / (1 - starRingEnd ℂ a * w)) (1 / (1 - starRingEnd ℂ a * a)) a := by
  have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le ha
  have h := TauCeti.hasDerivAt_unitDiscMoebiusFormula a a hden
  rwa [show (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * a) ^ 2 =
    1 / (1 - starRingEnd ℂ a * a) by rw [sq, ← div_div, div_self hden]] at h

private lemma sSup_pseudoHyperbolic_bddAbove {X : Type*} {P Q : (X → ℂ) → Prop} {x y : X}
    (hball : ∀ f, Q f → f x ∈ Metric.ball (0 : ℂ) 1 ∧ f y ∈ Metric.ball (0 : ℂ) 1) :
    BddAbove {r : ℝ | ∃ f : X → ℂ, P f ∧ Q f ∧ r = TauCeti.pseudoHyperbolicExpr (f x) (f y)} :=
  ⟨1, by rintro _ ⟨f, -, hQ, rfl⟩; exact
    (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hball f hQ).1 (hball f hQ).2).le⟩

private lemma sSup_pseudoHyperbolic_le {X : Type*} {P Q : (X → ℂ) → Prop}
    (h0 : P (fun _ ↦ 0) ∧ Q (fun _ ↦ 0)) {x y : X} {B : ℝ}
    (hB : ∀ f, P f → Q f → TauCeti.pseudoHyperbolicExpr (f x) (f y) ≤ B) :
    sSup {r : ℝ | ∃ f : X → ℂ, P f ∧ Q f ∧ r = TauCeti.pseudoHyperbolicExpr (f x) (f y)} ≤ B := by
  refine csSup_le ⟨0, fun _ ↦ 0, h0.1, h0.2, by simp⟩ ?_
  rintro _ ⟨f, hP, hQ, rfl⟩; exact hB f hP hQ

private lemma sSup_pseudoHyperbolic_self {X : Type*} {P Q : (X → ℂ) → Prop}
    (h0 : P (fun _ ↦ 0) ∧ Q (fun _ ↦ 0)) (x : X) :
    sSup {r : ℝ | ∃ f : X → ℂ, P f ∧ Q f ∧ r = TauCeti.pseudoHyperbolicExpr (f x) (f x)} = 0 :=
  le_antisymm (sSup_pseudoHyperbolic_le h0 fun _ _ _ ↦ by simp)
    (le_csSup ⟨0, by rintro _ ⟨_, -, -, rfl⟩; simp⟩ ⟨fun _ ↦ 0, h0.1, h0.2, by simp⟩)

private lemma sSup_pseudoHyperbolic_triangle {X : Type*} {P Q : (X → ℂ) → Prop}
    (h0 : P (fun _ ↦ 0) ∧ Q (fun _ ↦ 0)) {x y z : X}
    (hx : ∀ f, Q f → f x ∈ Metric.ball (0 : ℂ) 1) (hy : ∀ f, Q f → f y ∈ Metric.ball (0 : ℂ) 1)
    (hz : ∀ f, Q f → f z ∈ Metric.ball (0 : ℂ) 1) :
    sSup {r : ℝ | ∃ f : X → ℂ, P f ∧ Q f ∧ r = TauCeti.pseudoHyperbolicExpr (f x) (f z)} ≤
      sSup {r : ℝ | ∃ f : X → ℂ, P f ∧ Q f ∧ r = TauCeti.pseudoHyperbolicExpr (f x) (f y)} +
      sSup {r : ℝ | ∃ f : X → ℂ, P f ∧ Q f ∧ r = TauCeti.pseudoHyperbolicExpr (f y) (f z)} :=
  sSup_pseudoHyperbolic_le h0 fun f hP hQ ↦
    (TauCeti.pseudoHyperbolicExpr_triangle (mem_ball_zero_iff.mp (hx f hQ))
      (mem_ball_zero_iff.mp (hz f hQ)) (mem_ball_zero_iff.mp (hy f hQ))).trans
      (add_le_add (le_csSup (sSup_pseudoHyperbolic_bddAbove fun g hQg ↦ ⟨hx g hQg, hy g hQg⟩)
        ⟨f, hP, hQ, rfl⟩)
        (le_csSup (sSup_pseudoHyperbolic_bddAbove fun g hQg ↦ ⟨hy g hQg, hz g hQg⟩)
          ⟨f, hP, hQ, rfl⟩))

private lemma sSup_clm_smul {X V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℂ V]
    {P Q : (X → ℂ) → Prop} (h0 : P (fun _ ↦ 0) ∧ Q (fun _ ↦ 0)) {p : X}
    {D : (X → ℂ) → V →L[ℂ] ℂ} (hD0 : D (fun _ ↦ 0) = 0)
    (hbdd : ∀ w : V, BddAbove {r : ℝ | ∃ f : X → ℂ, P f ∧ Q f ∧ f p = 0 ∧ r = ‖D f w‖})
    (c : ℂ) (v : V) :
    sSup {r : ℝ | ∃ f : X → ℂ, P f ∧ Q f ∧ f p = 0 ∧ r = ‖D f (c • v)‖} =
      ‖c‖ * sSup {r : ℝ | ∃ f : X → ℂ, P f ∧ Q f ∧ f p = 0 ∧ r = ‖D f v‖} := by
  have hle (w : V) {B : ℝ} (hB : ∀ f, P f → Q f → f p = 0 → ‖D f w‖ ≤ B) :
      sSup {r : ℝ | ∃ f : X → ℂ, P f ∧ Q f ∧ f p = 0 ∧ r = ‖D f w‖} ≤ B := by
    refine csSup_le ⟨0, fun _ ↦ 0, h0.1, h0.2, rfl, by simp [hD0]⟩ ?_
    rintro _ ⟨f, hP, hQ, hfp, rfl⟩; exact hB f hP hQ hfp
  by_cases hc : c = 0
  · subst hc; simp only [zero_smul, norm_zero, zero_mul]
    exact le_antisymm (hle 0 fun _ _ _ _ ↦ by simp)
      (le_csSup (hbdd 0) ⟨fun _ ↦ 0, h0.1, h0.2, rfl, by simp⟩)
  · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine le_antisymm (hle (c • v) fun f hP hQ hfp ↦ ?_) ((le_div_iff₀' hcn).mp
      (hle v fun f hP hQ hfp ↦ ?_))
    · rw [(D f).map_smul c v, norm_smul]
      exact mul_le_mul_of_nonneg_left (le_csSup (hbdd v) ⟨f, hP, hQ, hfp, rfl⟩) (norm_nonneg c)
    · rw [le_div_iff₀' hcn, ← norm_smul, ← (D f).map_smul c v]
      exact le_csSup (hbdd (c • v)) ⟨f, hP, hQ, hfp, rfl⟩

private lemma sSup_clm_add_le {X V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℂ V]
    {P Q : (X → ℂ) → Prop} (h0 : P (fun _ ↦ 0) ∧ Q (fun _ ↦ 0)) {p : X}
    {D : (X → ℂ) → V →L[ℂ] ℂ} (hD0 : D (fun _ ↦ 0) = 0)
    (hbdd : ∀ w : V, BddAbove {r : ℝ | ∃ f : X → ℂ, P f ∧ Q f ∧ f p = 0 ∧ r = ‖D f w‖}) (v w : V) :
    sSup {r : ℝ | ∃ f : X → ℂ, P f ∧ Q f ∧ f p = 0 ∧ r = ‖D f (v + w)‖} ≤
      sSup {r : ℝ | ∃ f : X → ℂ, P f ∧ Q f ∧ f p = 0 ∧ r = ‖D f v‖} +
      sSup {r : ℝ | ∃ f : X → ℂ, P f ∧ Q f ∧ f p = 0 ∧ r = ‖D f w‖} := by
  refine csSup_le ⟨0, fun _ ↦ 0, h0.1, h0.2, rfl, by simp [hD0]⟩ ?_
  rintro _ ⟨f, hP, hQ, hfp, rfl⟩; rw [(D f).map_add v w]
  exact (norm_add_le _ _).trans (add_le_add (le_csSup (hbdd v) ⟨f, hP, hQ, hfp, rfl⟩)
    (le_csSup (hbdd w) ⟨f, hP, hQ, hfp, rfl⟩))

private lemma extremal_seq_of_sSup {X : Type*} {P : (X → ℂ) → Prop} (hP0 : P (fun _ ↦ 0))
    {x y : X} {c : ℝ} (hc : sSup {r : ℝ | ∃ f : X → ℂ, P f ∧ f y = 0 ∧ r = ‖f x‖} = c) :
    ∃ h : ℕ → X → ℂ, (∀ n : ℕ, P (h n)) ∧ (∀ n : ℕ, h n y = 0) ∧
      ∀ n : ℕ, c - 1 / ((n : ℝ) + 1) < ‖h n x‖ := by
  have hne : {r : ℝ | ∃ f : X → ℂ, P f ∧ f y = 0 ∧ r = ‖f x‖}.Nonempty :=
    ⟨0, fun _ ↦ 0, hP0, rfl, by simp⟩
  have hseq (n : ℕ) : ∃ f : X → ℂ, P f ∧ f y = 0 ∧ c - 1 / ((n : ℝ) + 1) < ‖f x‖ := by
    have hlt : c - 1 / ((n : ℝ) + 1) < sSup {r : ℝ | ∃ f : X → ℂ, P f ∧ f y = 0 ∧ r = ‖f x‖} := by
      rw [hc]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨f, hf, hfy, rfl⟩, hrl⟩ := exists_lt_of_lt_csSup hne hlt; exact ⟨f, hf, hfy, hrl⟩
  choose h hh1 hh2 hh3 using hseq; exact ⟨h, hh1, hh2, hh3⟩

private lemma tendsto_sub_inv_strictMono {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (c : ℝ) :
    Tendsto (fun k : ℕ ↦ c - 1 / ((ψ k : ℝ) + 1)) atTop (𝓝 c) := by
  have htop : Tendsto (fun k : ℕ ↦ (ψ k : ℝ) + 1) atTop atTop := tendsto_atTop_mono
    (fun k : ℕ ↦ (by exact_mod_cast Nat.add_le_add_right (hψ.id_le k) 1 : (k : ℝ) + 1 ≤ _))
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using (tendsto_const_nhds (x := c)).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop htop)
end AbstractSupHelpers

namespace Complex
section UnitDiscBridge
private lemma inner_complex_eq (x y : ℂ) : inner ℂ x y = starRingEnd ℂ x * y := by
  calc inner ℂ x y = inner ℂ (x • (1 : ℂ)) (y • (1 : ℂ)) := by simp
    _ = starRingEnd ℂ x * (y * inner ℂ (1 : ℂ) (1 : ℂ)) := by rw [inner_smul_left, inner_smul_right]
    _ = starRingEnd ℂ x * y := by rw [inner_self_eq_norm_sq_to_K, norm_one]; simp

/-- On `ℂ`, `Complex.unitBallMobius` equals `-((z - a) / (1 - conj a * z))`. -/
theorem unitBallMobius_complex_eq (a z : ℂ) :
    unitBallMobius a z = -((z - a) / (1 - starRingEnd ℂ a * z)) := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [unitBallMobius_of_ne_zero ha]
    have hconj : starRingEnd ℂ a ≠ 0 := by simpa using ha
    have hproj : (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a = z := by
      rw [inner_complex_eq, smul_eq_mul, ← Complex.conj_mul']; field_simp [ha, hconj]
    rw [hproj, sub_self, smul_zero, sub_zero, inner_complex_eq, smul_eq_mul]; ring

/-- Bridge identifying `Complex.unitBallMobius` on `UnitDisc` with `-TauCeti.unitDiscMoebius`. -/
theorem unitBallMobius_complex_eq_neg_unitDiscMoebius (a z : Complex.UnitDisc) :
    unitBallMobius (a : ℂ) (z : ℂ) = -(TauCeti.unitDiscMoebius a z : ℂ) := by
  rw [unitBallMobius_complex_eq, TauCeti.coe_unitDiscMoebius]

@[simp] theorem norm_unitBallMobius_complex (a z : ℂ) :
    ‖unitBallMobius a z‖ = TauCeti.pseudoHyperbolicExpr z a := by
  rw [unitBallMobius_complex_eq, norm_neg, TauCeti.pseudoHyperbolicExpr_def]

/-- Ahlfors identity for `TauCeti.pseudoHyperbolicExpr` via `one_sub_norm_unitBallMobius_sq`. -/
theorem one_sub_pseudoHyperbolicExpr_sq_of_mem_ball {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - TauCeti.pseudoHyperbolicExpr z a ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
  rw [← norm_unitBallMobius_complex, one_sub_norm_unitBallMobius_sq ha hz, inner_complex_eq]

/-- Möbius invariance of `TauCeti.pseudoHyperbolicExpr` under `Complex.unitBallMobius`. -/
theorem pseudoHyperbolicExpr_unitBallMobius {a z w : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.pseudoHyperbolicExpr (unitBallMobius a z) (unitBallMobius a w) =
      TauCeti.pseudoHyperbolicExpr z w :=
  le_antisymm (TauCeti.pseudoHyperbolicExpr_map_le (differentiableOn_unitBallMobius ha)
    (mapsTo_unitBallMobius ha) hz hw) (by
      simpa [unitBallMobius_unitBallMobius ha hz, unitBallMobius_unitBallMobius ha hw] using
        TauCeti.pseudoHyperbolicExpr_map_le (differentiableOn_unitBallMobius ha)
          (mapsTo_unitBallMobius ha) (mapsTo_unitBallMobius ha hz) (mapsTo_unitBallMobius ha hw))

/-- **Schwarz rotation rigidity on the unit disc**: a holomorphic self-map `f` of
`Metric.ball (0 : ℂ) 1` with `f 0 = 0` preserving `‖z₀‖` at `z₀ ≠ 0` is a unimodular rotation. -/
theorem eqOn_mul_of_norm_eq_of_mapsTo_unitDisc {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hmaps : MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) (hz₀_ne : z₀ ≠ 0) (heq : ‖f z₀‖ = ‖z₀‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ Set.EqOn f (fun z ↦ c * z) (Metric.ball (0 : ℂ) 1) := by
  have hmaps_cl : MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.closedBall (f 0) 1) := by
    rw [hf0]; exact fun z hz ↦ ball_subset_closedBall (hmaps hz)
  have hd : ‖dslope f 0 z₀‖ = 1 / 1 := by
    rw [dslope_of_ne _ hz₀_ne, slope_def_field, hf0, sub_zero, sub_zero, norm_div, heq,
      div_self (norm_ne_zero_iff.mpr hz₀_ne), div_one]
  have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hf hmaps_cl hz₀ hd
  exact ⟨dslope f 0 z₀, by simpa using hd, fun z hz ↦ by simpa [hf0, mul_comm] using haff hz⟩

/-- Converse of Schwarz rotation rigidity for unimodular rotations on `Metric.ball (0 : ℂ) 1`. -/
theorem mapsTo_unitDisc_const_mul {c : ℂ} (hc : ‖c‖ = 1) :
    DifferentiableOn ℂ (fun z : ℂ ↦ c * z) (Metric.ball (0 : ℂ) 1) ∧
      MapsTo (fun z : ℂ ↦ c * z) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
      c * (0 : ℂ) = 0 ∧ ∀ z : ℂ, ‖c * z‖ = ‖z‖ :=
  ⟨(differentiable_const c |>.mul differentiable_id).differentiableOn,
    fun _ hz ↦ by rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_mul, hc, one_mul],
    mul_zero c, fun z ↦ by rw [norm_mul, hc, one_mul]⟩
end UnitDiscBridge

section CaratheodoryDistOn
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
/-- Carathéodory (Möbius) pseudo-distance `c_U(x, y)` on `U ⊆ E`. -/
noncomputable def caratheodoryDistOn (U : Set E) (x y : E) : ℝ :=
  sSup {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f U ∧
    MapsTo f U (Metric.ball (0 : ℂ) 1) ∧ r = TauCeti.pseudoHyperbolicExpr (f x) (f y)}

lemma caratheodoryDistOn_def (U : Set E) (x y : E) :
    caratheodoryDistOn U x y = sSup {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f U ∧
      MapsTo f U (Metric.ball (0 : ℂ) 1) ∧ r = TauCeti.pseudoHyperbolicExpr (f x) (f y)} := rfl

/-- Lower bound for `Complex.caratheodoryDistOn` from an admissible holomorphic map. -/
theorem le_caratheodoryDistOn {U : Set E} {x y : E} (hx : x ∈ U) (hy : y ∈ U) {f : E → ℂ}
    (hf : DifferentiableOn ℂ f U) (hmaps : MapsTo f U (Metric.ball (0 : ℂ) 1)) :
    TauCeti.pseudoHyperbolicExpr (f x) (f y) ≤ caratheodoryDistOn U x y :=
  le_csSup (sSup_pseudoHyperbolic_bddAbove fun _ hm ↦ ⟨hm hx, hm hy⟩) ⟨f, hf, hmaps, rfl⟩

/-- Upper-bound characterization of `Complex.caratheodoryDistOn`. -/
theorem caratheodoryDistOn_le {U : Set E} {x y : E} {M : ℝ}
    (hM : ∀ f : E → ℂ, DifferentiableOn ℂ f U → MapsTo f U (Metric.ball (0 : ℂ) 1) →
      TauCeti.pseudoHyperbolicExpr (f x) (f y) ≤ M) : caratheodoryDistOn U x y ≤ M :=
  sSup_pseudoHyperbolic_le ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one⟩ hM

/-- Nonnegativity of `Complex.caratheodoryDistOn` for points in `U`. -/
theorem caratheodoryDistOn_nonneg {U : Set E} {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    0 ≤ caratheodoryDistOn U x y := by
  simpa using le_caratheodoryDistOn hx hy (differentiableOn_const 0)
    (fun _ _ ↦ mem_ball_self zero_lt_one)

/-- `Complex.caratheodoryDistOn U x y ≤ 1` for all `x, y ∈ U`. -/
theorem caratheodoryDistOn_le_one {U : Set E} {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    caratheodoryDistOn U x y ≤ 1 :=
  caratheodoryDistOn_le fun _ _ hm ↦
    (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hm hx) (hm hy)).le

@[simp] theorem caratheodoryDistOn_self (U : Set E) (x : E) : caratheodoryDistOn U x x = 0 :=
  sSup_pseudoHyperbolic_self ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one⟩ x

/-- Symmetry of `Complex.caratheodoryDistOn`. -/
theorem caratheodoryDistOn_comm (U : Set E) (x y : E) :
    caratheodoryDistOn U x y = caratheodoryDistOn U y x := by
  rw [caratheodoryDistOn_def, caratheodoryDistOn_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq, TauCeti.pseudoHyperbolicExpr_comm]

/-- Normalized characterization of `Complex.caratheodoryDistOn` via maps with `f y = 0`. -/
theorem caratheodoryDistOn_eq_sSup_zero {U : Set E} (x : E) {y : E} (hy : y ∈ U) :
    caratheodoryDistOn U x y = sSup {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f U ∧
      MapsTo f U (Metric.ball (0 : ℂ) 1) ∧ f y = 0 ∧ r = ‖f x‖} := by
  rw [caratheodoryDistOn_def]; congr 1; ext r
  refine ⟨?_, fun ⟨f, hf, hm, hfy, hr⟩ ↦ ⟨f, hf, hm, by simpa [hfy] using hr⟩⟩
  rintro ⟨f, hf, hmaps, rfl⟩
  have hfy : ‖f y‖ < 1 := mem_ball_zero_iff.mp (hmaps hy)
  let M : ℂ → ℂ := fun w ↦ (w - f y) / (1 - starRingEnd ℂ (f y) * w)
  exact ⟨M ∘ f, (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hfy).comp hf hmaps,
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hfy).comp hmaps,
    by simp [M], by simp [M, TauCeti.pseudoHyperbolicExpr_def]⟩

/-- Triangle inequality for `Complex.caratheodoryDistOn`. -/
theorem caratheodoryDistOn_triangle {U : Set E} {x y z : E} (hx : x ∈ U) (hy : y ∈ U)
    (hz : z ∈ U) : caratheodoryDistOn U x z ≤ caratheodoryDistOn U x y + caratheodoryDistOn U y z :=
  sSup_pseudoHyperbolic_triangle ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one⟩
    (fun _ hm ↦ hm hx) (fun _ hm ↦ hm hy) (fun _ hm ↦ hm hz)

/-- **Holomorphic distance-decreasing property** of `Complex.caratheodoryDistOn`. -/
theorem caratheodoryDistOn_map_le {U : Set E} {V : Set F} {Φ : E → F}
    (hΦ : DifferentiableOn ℂ Φ U) (hmaps : MapsTo Φ U V) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    caratheodoryDistOn V (Φ x) (Φ y) ≤ caratheodoryDistOn U x y :=
  caratheodoryDistOn_le fun _ hf hfmaps ↦
    le_caratheodoryDistOn hx hy (hf.comp hΦ hmaps) (hfmaps.comp hmaps)

/-- Monotonicity under domain inclusion. -/
theorem caratheodoryDistOn_mono {U V : Set E} (hUV : U ⊆ V) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    caratheodoryDistOn V x y ≤ caratheodoryDistOn U x y :=
  caratheodoryDistOn_map_le differentiableOn_id hUV hx hy

/-- **Biholomorphic invariance** of `Complex.caratheodoryDistOn`. -/
theorem caratheodoryDistOn_of_isBiholomorphicOn {U : Set E} {V : Set F} {Φ : E → F}
    (hΦ : IsBiholomorphicOn Φ U V) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    caratheodoryDistOn V (Φ x) (Φ y) = caratheodoryDistOn U x y := by
  rw [isBiholomorphicOn_def] at hΦ; rcases hΦ with ⟨hΦd, hΦbij, Ψ, hΨd, hleft, -⟩
  have hΨm : MapsTo Ψ V U := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hΦbij.surjOn hw; exact (hleft hz).symm ▸ hz
  refine le_antisymm (caratheodoryDistOn_map_le hΦd hΦbij.mapsTo hx hy) ?_
  have h := caratheodoryDistOn_map_le hΨd hΨm (hΦbij.mapsTo hx) (hΦbij.mapsTo hy)
  rwa [hleft hx, hleft hy] at h

/-- On `Metric.ball (0 : ℂ) 1`, `caratheodoryDistOn` equals `TauCeti.pseudoHyperbolicExpr`. -/
theorem caratheodoryDistOn_unitDisc {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    caratheodoryDistOn (Metric.ball (0 : ℂ) 1) z w = TauCeti.pseudoHyperbolicExpr z w :=
  le_antisymm (caratheodoryDistOn_le fun _ hf hmaps ↦ TauCeti.pseudoHyperbolicExpr_map_le hf hmaps
    hz hw) (le_caratheodoryDistOn hz hw differentiableOn_id (mapsTo_id _))

/-- Separation and strict `< 1` bound for `caratheodoryDistOn` on `Metric.ball (0 : ℂ) 1`. -/
theorem caratheodoryDistOn_unitDisc_eq_zero_iff {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (caratheodoryDistOn (Metric.ball (0 : ℂ) 1) z w = 0 ↔ z = w) ∧
      caratheodoryDistOn (Metric.ball (0 : ℂ) 1) z w < 1 := by
  rw [caratheodoryDistOn_unitDisc hz hw]
  exact ⟨TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball hz hw,
    TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hz hw⟩

private lemma exists_unitBall_linear_norm_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (z : H) :
    ∃ L : H →L[ℂ] ℂ, MapsTo L (Metric.ball (0 : H) 1) (Metric.ball (0 : ℂ) 1) ∧ ‖L z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · subst hz; exact ⟨0, fun _ _ ↦ mem_ball_self zero_lt_one, by simp⟩
  · let u : H := ((‖z‖ : ℂ)⁻¹) • z
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg (norm_nonneg z),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    refine ⟨innerSL ℂ u, fun w hw ↦ ?_, ?_⟩
    · rw [mem_ball_zero_iff] at hw ⊢; exact (norm_inner_le_norm u w).trans_lt (by rwa [hu, one_mul])
    · have hnz : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hval : innerSL ℂ u z = (‖z‖ : ℂ) := by
        change inner ℂ (((‖z‖ : ℂ)⁻¹) • z) z = (‖z‖ : ℂ)
        rw [inner_smul_left, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          map_inv₀, Complex.conj_ofReal, sq, inv_mul_cancel_left₀ hnz]
      rw [hval, norm_real, Real.norm_of_nonneg (norm_nonneg z)]

/-- On `Metric.ball (0 : H) 1` in any complex inner product space, `c(z, 0) = ‖z‖`. -/
theorem caratheodoryDistOn_unitBall_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {z : H} (hz : z ∈ Metric.ball (0 : H) 1) :
    caratheodoryDistOn (Metric.ball (0 : H) 1) z 0 = ‖z‖ := by
  rw [caratheodoryDistOn_eq_sSup_zero z (mem_ball_self zero_lt_one)]
  have hupp : ∀ r ∈ {r : ℝ | ∃ f : H → ℂ, DifferentiableOn ℂ f (Metric.ball (0 : H) 1) ∧
      MapsTo f (Metric.ball (0 : H) 1) (Metric.ball (0 : ℂ) 1) ∧ f 0 = 0 ∧ r = ‖f z‖},
      r ≤ ‖z‖ := by
    rintro _ ⟨f, hf, hmaps, hf0, rfl⟩
    exact Complex.norm_le_norm_of_mapsTo_ball hf (fun w hw ↦ ball_subset_closedBall (hmaps hw))
      hf0 (mem_ball_zero_iff.mp hz)
  obtain ⟨L, hLm, hLz⟩ := exists_unitBall_linear_norm_eq z
  exact le_antisymm (csSup_le ⟨0, fun _ ↦ 0, differentiableOn_const 0,
    fun _ _ ↦ mem_ball_self zero_lt_one, rfl, by simp⟩ hupp)
    (le_csSup ⟨‖z‖, hupp⟩ ⟨L, L.differentiable.differentiableOn, hLm, map_zero L, hLz.symm⟩)

/-- Positive `[Nontrivial]` witness on `Metric.ball (0 : ℂ) 1`: `c(1/2, 0) = 1/2 > 0`. -/
theorem caratheodoryDistOn_unitDisc_half_zero :
    caratheodoryDistOn (Metric.ball (0 : ℂ) 1) (1 / 2 : ℂ) 0 = 1 / 2 ∧
      0 < caratheodoryDistOn (Metric.ball (0 : ℂ) 1) (1 / 2 : ℂ) 0 := by
  have hval : caratheodoryDistOn (Metric.ball (0 : ℂ) 1) (1 / 2 : ℂ) 0 = 1 / 2 := by
    rw [caratheodoryDistOn_unitDisc (by rw [mem_ball_zero_iff]; norm_num)
      (mem_ball_self zero_lt_one), TauCeti.pseudoHyperbolicExpr_zero_right]; norm_num
  exact ⟨hval, by linarith⟩

/-- Negative `[Nontrivial]` witness on `ℂ` (Liouville): `caratheodoryDistOn Set.univ z w = 0`. -/
theorem caratheodoryDistOn_univ_complex (z w : ℂ) :
    caratheodoryDistOn (Set.univ : Set ℂ) z w = 0 :=
  le_antisymm (caratheodoryDistOn_le fun f hf hmaps ↦ by
    rw [(differentiableOn_univ.mp hf).apply_eq_apply_of_bounded
      (isBounded_ball.subset (Set.range_subset_iff.mpr fun ζ ↦ hmaps (mem_univ ζ))) z w,
      TauCeti.pseudoHyperbolicExpr_self]) (caratheodoryDistOn_nonneg (mem_univ z) (mem_univ w))
end CaratheodoryDistOn

section CaratheodoryReiffenOn
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
/-- Carathéodory–Reiffen infinitesimal pseudo-metric `γ_U(p; v)` on `U ⊆ E`. -/
noncomputable def caratheodoryReiffenOn (U : Set E) (p v : E) : ℝ :=
  sSup {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f U ∧
    MapsTo f U (Metric.ball (0 : ℂ) 1) ∧ f p = 0 ∧ r = ‖fderiv ℂ f p v‖}

lemma caratheodoryReiffenOn_def (U : Set E) (p v : E) :
    caratheodoryReiffenOn U p v = sSup {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f U ∧
      MapsTo f U (Metric.ball (0 : ℂ) 1) ∧ f p = 0 ∧ r = ‖fderiv ℂ f p v‖} := rfl

private lemma caratheodoryReiffenOn_set_bddAbove {U : Set E} (hU : IsOpen U) {p : E}
    (hp : p ∈ U) (v : E) : BddAbove {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f U ∧
      MapsTo f U (Metric.ball (0 : ℂ) 1) ∧ f p = 0 ∧ r = ‖fderiv ℂ f p v‖} := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU p hp
  refine ⟨‖v‖ / ρ, ?_⟩; rintro _ ⟨f, hf, hmaps, hfp, rfl⟩
  have hcl : MapsTo f (Metric.ball p ρ) (Metric.closedBall (f p) 1) := by
    rw [hfp]; exact fun z hz ↦ ball_subset_closedBall (hmaps (hball hz))
  exact (ContinuousLinearMap.le_opNorm _ v).trans ((mul_le_mul_of_nonneg_right
    (Complex.norm_fderiv_le_div_of_mapsTo_ball (hf.mono hball) hcl hρ) (norm_nonneg v)).trans_eq
    (by ring))

/-- Lower bound for `Complex.caratheodoryReiffenOn` from a normalized holomorphic map. -/
theorem le_caratheodoryReiffenOn {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U) (v : E)
    {f : E → ℂ} (hf : DifferentiableOn ℂ f U) (hmaps : MapsTo f U (Metric.ball (0 : ℂ) 1))
    (hfp : f p = 0) : ‖fderiv ℂ f p v‖ ≤ caratheodoryReiffenOn U p v :=
  le_csSup (caratheodoryReiffenOn_set_bddAbove hU hp v) ⟨f, hf, hmaps, hfp, rfl⟩

/-- Upper-bound characterization of `Complex.caratheodoryReiffenOn`. -/
theorem caratheodoryReiffenOn_le {U : Set E} {p v : E} {M : ℝ}
    (hM : ∀ f : E → ℂ, DifferentiableOn ℂ f U → MapsTo f U (Metric.ball (0 : ℂ) 1) →
      f p = 0 → ‖fderiv ℂ f p v‖ ≤ M) : caratheodoryReiffenOn U p v ≤ M := by
  refine csSup_le ⟨0, fun _ ↦ 0, differentiableOn_const 0,
    fun _ _ ↦ mem_ball_self zero_lt_one, rfl, by simp⟩ ?_
  rintro _ ⟨f, hf, hm, hfp, rfl⟩; exact hM f hf hm hfp

/-- Nonnegativity of `Complex.caratheodoryReiffenOn` on an open set `U`. -/
theorem caratheodoryReiffenOn_nonneg {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U) (v : E) :
    0 ≤ caratheodoryReiffenOn U p v := by
  simpa using le_caratheodoryReiffenOn hU hp v (differentiableOn_const 0)
    (fun _ _ ↦ mem_ball_self zero_lt_one) rfl

@[simp] theorem caratheodoryReiffenOn_zero_vec (U : Set E) (p : E) :
    caratheodoryReiffenOn U p 0 = 0 :=
  le_antisymm (caratheodoryReiffenOn_le fun _ _ _ _ ↦ by simp)
    (le_csSup ⟨0, by rintro _ ⟨_, -, -, -, rfl⟩; simp⟩
      ⟨fun _ ↦ 0, differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one, rfl, by simp⟩)

/-- Complex homogeneity `γ_U(p; c • v) = ‖c‖ * γ_U(p; v)` of `Complex.caratheodoryReiffenOn`. -/
theorem caratheodoryReiffenOn_smul {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U)
    (c : ℂ) (v : E) : caratheodoryReiffenOn U p (c • v) = ‖c‖ * caratheodoryReiffenOn U p v :=
  sSup_clm_smul (D := fun f ↦ fderiv ℂ f p)
    ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one⟩
    (fderiv_const_apply (0 : ℂ)) (caratheodoryReiffenOn_set_bddAbove hU hp) c v

/-- Subadditivity of `Complex.caratheodoryReiffenOn` in the tangent vector. -/
theorem caratheodoryReiffenOn_add_le {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U) (v w : E) :
    caratheodoryReiffenOn U p (v + w) ≤ caratheodoryReiffenOn U p v + caratheodoryReiffenOn U p w :=
  sSup_clm_add_le (D := fun f ↦ fderiv ℂ f p)
    ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one⟩
    (fderiv_const_apply (0 : ℂ)) (caratheodoryReiffenOn_set_bddAbove hU hp) v w

/-- **Holomorphic contraction** of `Complex.caratheodoryReiffenOn`. -/
theorem caratheodoryReiffenOn_map_le {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    {Φ : E → F} (hΦ : DifferentiableOn ℂ Φ U) (hmaps : MapsTo Φ U V) {p : E} (hp : p ∈ U) (v : E) :
    caratheodoryReiffenOn V (Φ p) (fderiv ℂ Φ p v) ≤ caratheodoryReiffenOn U p v := by
  refine caratheodoryReiffenOn_le fun f hf hfmaps hfp ↦ ?_
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp p (hf.differentiableAt (hV.mem_nhds
    (hmaps hp))) (hΦ.differentiableAt (hU.mem_nhds hp))]
  exact le_caratheodoryReiffenOn hU hp v (hf.comp hΦ hmaps) (hfmaps.comp hmaps) hfp

/-- **Biholomorphic invariance** of `Complex.caratheodoryReiffenOn`. -/
theorem caratheodoryReiffenOn_of_isBiholomorphicOn {U : Set E} {V : Set F} (hU : IsOpen U)
    (hV : IsOpen V) {Φ : E → F} (hΦ : IsBiholomorphicOn Φ U V) {p : E} (hp : p ∈ U) (v : E) :
    caratheodoryReiffenOn V (Φ p) (fderiv ℂ Φ p v) = caratheodoryReiffenOn U p v := by
  rw [isBiholomorphicOn_def] at hΦ; rcases hΦ with ⟨hΦd, hΦbij, Ψ, hΨd, hleft, -⟩
  have hΨm : MapsTo Ψ V U := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hΦbij.surjOn hw; exact (hleft hz).symm ▸ hz
  refine le_antisymm (caratheodoryReiffenOn_map_le hU hV hΦd hΦbij.mapsTo hp v) ?_
  have hev : Ψ ∘ Φ =ᶠ[𝓝 p] id := Filter.eventuallyEq_of_mem (hU.mem_nhds hp) fun z hz ↦ hleft hz
  have hinv : fderiv ℂ Ψ (Φ p) (fderiv ℂ Φ p v) = v := DFunLike.congr_fun
    ((fderiv_comp p (hΨd.differentiableAt (hV.mem_nhds (hΦbij.mapsTo hp)))
      (hΦd.differentiableAt (hU.mem_nhds hp))).symm.trans (hev.fderiv_eq.trans fderiv_id)) v
  have h := caratheodoryReiffenOn_map_le hV hU hΨd hΨm (hΦbij.mapsTo hp) (fderiv ℂ Φ p v)
  rwa [hleft hp, hinv] at h

/-- **Unnormalized Schwarz–Pick comparison**: `‖fderiv ℂ f p v‖ / (1 - ‖f p‖ ^ 2) ≤ γ_U(p; v)`. -/
theorem norm_fderiv_div_one_sub_norm_sq_le_caratheodoryReiffenOn {U : Set E} (hU : IsOpen U)
    {p : E} (hp : p ∈ U) (v : E) {f : E → ℂ} (hf : DifferentiableOn ℂ f U)
    (hmaps : MapsTo f U (Metric.ball (0 : ℂ) 1)) :
    ‖fderiv ℂ f p v‖ / (1 - ‖f p‖ ^ 2) ≤ caratheodoryReiffenOn U p v := by
  have hfp_lt : ‖f p‖ < 1 := mem_ball_zero_iff.mp (hmaps hp)
  let M : ℂ → ℂ := fun w ↦ (w - f p) / (1 - starRingEnd ℂ (f p) * w)
  have hM_deriv := hasDerivAt_unitDiscMoebiusFormula_self hfp_lt
  have hnorm : ‖fderiv ℂ (M ∘ f) p v‖ = ‖fderiv ℂ f p v‖ / (1 - ‖f p‖ ^ 2) := by
    rw [fderiv_comp p hM_deriv.differentiableAt (hf.differentiableAt (hU.mem_nhds hp)),
      ContinuousLinearMap.comp_apply, hM_deriv.hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm, norm_mul, norm_div,
      norm_one, TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hfp_lt.le, one_div_mul_eq_div]
  rw [← hnorm]
  exact le_caratheodoryReiffenOn hU hp v
    ((TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hfp_lt).comp hf hmaps)
    ((TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hfp_lt).comp hmaps) (by simp [M])

private lemma norm_fderiv_le_caratheodoryReiffenOn {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U)
    (v : E) {f : E → ℂ} (hf : DifferentiableOn ℂ f U)
    (hmaps : MapsTo f U (Metric.ball (0 : ℂ) 1)) : ‖fderiv ℂ f p v‖ ≤ caratheodoryReiffenOn U p v :=
  have hfp_lt : ‖f p‖ < 1 := mem_ball_zero_iff.mp (hmaps hp)
  (le_div_iff₀ (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hfp_lt) |>.mpr
    (mul_le_of_le_one_right (norm_nonneg _) (by nlinarith [norm_nonneg (f p)]))).trans
    (norm_fderiv_div_one_sub_norm_sq_le_caratheodoryReiffenOn hU hp v hf hmaps)
end CaratheodoryReiffenOn

section UnitBallBergman
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Explicit real-part Bergman/Poincaré quadratic form of `Complex.unitBallPotential`. -/
theorem re_leviForm_unitBallPotential_eq {p : H} (hp : p ∈ Metric.ball (0 : H) 1) (v : H) :
    (TauCeti.leviForm unitBallPotential p v v).re =
      ‖v‖ ^ 2 / (1 - ‖p‖ ^ 2) + ‖inner ℂ p v‖ ^ 2 / (1 - ‖p‖ ^ 2) ^ 2 := by
  have hprod : inner ℂ v p * inner ℂ p v = ((‖inner ℂ p v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm v p, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [leviForm_unitBallPotential hp v v, inner_self_eq_norm_sq_to_K, hprod]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← ofReal_inv, ← ofReal_mul, ← ofReal_add,
    ofReal_re, ← ofReal_pow, inv_mul_eq_div]

/-- The square-root Levi form of `Complex.unitBallPotential` at the origin equals the norm. -/
theorem sqrt_re_leviForm_unitBallPotential_zero (v : H) :
    Real.sqrt (TauCeti.leviForm unitBallPotential (0 : H) v v).re = ‖v‖ := by
  rw [leviForm_unitBallPotential_zero, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow, ofReal_re]
  exact Real.sqrt_sq (norm_nonneg v)

/-- Möbius invariance of the Bergman/Poincaré norm on `Metric.ball (0 : H) 1`. -/
theorem sqrt_re_leviForm_unitBallPotential_unitBallMobius {a p : H}
    (ha : a ∈ Metric.ball (0 : H) 1) (hp : p ∈ Metric.ball (0 : H) 1) (v : H) :
    Real.sqrt (TauCeti.leviForm unitBallPotential (unitBallMobius a p)
        (fderiv ℂ (unitBallMobius a) p v) (fderiv ℂ (unitBallMobius a) p v)).re =
      Real.sqrt (TauCeti.leviForm unitBallPotential p v v).re := by
  rw [leviForm_unitBallPotential_unitBallMobius ha hp v v]

/-- At the origin of `Metric.ball (0 : H) 1`, the Carathéodory–Reiffen metric equals `‖v‖`. -/
theorem caratheodoryReiffenOn_unitBall_zero (v : H) :
    caratheodoryReiffenOn (Metric.ball (0 : H) 1) 0 v = ‖v‖ := by
  refine le_antisymm (caratheodoryReiffenOn_le fun f hf hmaps hf0 ↦ ?_) ?_
  · have hcl : MapsTo f (Metric.ball (0 : H) 1) (Metric.closedBall (f 0) 1) := by
      rw [hf0]; exact fun z hz ↦ ball_subset_closedBall (hmaps hz)
    exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_of_le_one_left (norm_nonneg v)
      (Complex.norm_fderiv_le_one_of_mapsTo_ball hf hcl zero_lt_one))
  · obtain ⟨L, hLm, hLv⟩ := exists_unitBall_linear_norm_eq v
    simpa [L.fderiv, hLv] using le_caratheodoryReiffenOn isOpen_ball (mem_ball_self zero_lt_one) v
      L.differentiable.differentiableOn hLm (map_zero L)

/-- **Carathéodory–Reiffen metric of the complex Hilbert unit ball**: on `Metric.ball (0 : H) 1`,
`caratheodoryReiffenOn` equals `Real.sqrt (TauCeti.leviForm Complex.unitBallPotential p v v).re`. -/
theorem caratheodoryReiffenOn_unitBall {p : H} (hp : p ∈ Metric.ball (0 : H) 1) (v : H) :
    caratheodoryReiffenOn (Metric.ball (0 : H) 1) p v =
      Real.sqrt (TauCeti.leviForm unitBallPotential p v v).re := by
  rw [← caratheodoryReiffenOn_of_isBiholomorphicOn isOpen_ball isOpen_ball
    (isBiholomorphicOn_unitBallMobius hp) hp v, unitBallMobius_self,
    caratheodoryReiffenOn_unitBall_zero, ← sqrt_re_leviForm_unitBallPotential_zero,
    ← unitBallMobius_self p, sqrt_re_leviForm_unitBallPotential_unitBallMobius hp hp v]

/-- Explicit coordinate formula for `caratheodoryReiffenOn` on the Euclidean unit ball. -/
theorem caratheodoryReiffenOn_euclideanUnitBall (n : ℕ) {p : EuclideanSpace ℂ (Fin n)}
    (hp : p ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) (v : EuclideanSpace ℂ (Fin n)) :
    caratheodoryReiffenOn (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) p v =
      Real.sqrt (‖v‖ ^ 2 / (1 - ‖p‖ ^ 2) + ‖inner ℂ p v‖ ^ 2 / (1 - ‖p‖ ^ 2) ^ 2) := by
  rw [caratheodoryReiffenOn_unitBall hp v, re_leviForm_unitBallPotential_eq hp v]

/-- Dimensional Bergman factor `√(n + 1)` on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`. -/
theorem sqrt_bergman_unitBall_eq (n : ℕ) {p : EuclideanSpace ℂ (Fin n)}
    (hp : p ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) (v : EuclideanSpace ℂ (Fin n)) :
    Real.sqrt (((n : ℝ) + 1) * (TauCeti.leviForm unitBallPotential p v v).re) =
      Real.sqrt ((n : ℝ) + 1) *
        caratheodoryReiffenOn (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) p v := by
  rw [caratheodoryReiffenOn_unitBall hp v, Real.sqrt_mul (by positivity)]
end UnitBallBergman

section InnerCaratheodoryOn
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
/-- Carathéodory–Reiffen length of a curve `σ : ℝ → E` over `[0, 1]` in `U ⊆ E`. -/
noncomputable def caratheodoryCurveLengthOn (U : Set E) (σ : ℝ → E) : ℝ :=
  ∫ t in (0 : ℝ)..(1 : ℝ), caratheodoryReiffenOn U (σ t) (deriv σ t)

lemma caratheodoryCurveLengthOn_def (U : Set E) (σ : ℝ → E) :
    caratheodoryCurveLengthOn U σ =
      ∫ t in (0 : ℝ)..(1 : ℝ), caratheodoryReiffenOn U (σ t) (deriv σ t) := rfl

/-- Nonnegativity of `Complex.caratheodoryCurveLengthOn` for curves staying in an open set `U`. -/
theorem caratheodoryCurveLengthOn_nonneg {U : Set E} (hU : IsOpen U) {σ : ℝ → E}
    (hσ_maps : MapsTo σ (Set.Icc 0 1) U) : 0 ≤ caratheodoryCurveLengthOn U σ :=
  intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
    caratheodoryReiffenOn_nonneg hU (hσ_maps ht) (deriv σ t)

/-- Inner Carathéodory pseudo-distance `c_U^i(x, y)` on `U ⊆ E`. -/
noncomputable def innerCaratheodoryDistOn (U : Set E) (x y : E) : ℝ :=
  sInf {L : ℝ | ∃ σ : ℝ → E, ContinuousOn σ (Set.Icc 0 1) ∧ DifferentiableOn ℝ σ (Set.Ioo 0 1) ∧
    MapsTo σ (Set.Icc 0 1) U ∧ σ 0 = x ∧ σ 1 = y ∧
    IntervalIntegrable (fun t ↦ caratheodoryReiffenOn U (σ t) (deriv σ t)) volume 0 1 ∧
    L = caratheodoryCurveLengthOn U σ}

lemma innerCaratheodoryDistOn_def (U : Set E) (x y : E) :
    innerCaratheodoryDistOn U x y = sInf {L : ℝ | ∃ σ : ℝ → E, ContinuousOn σ (Set.Icc 0 1) ∧
      DifferentiableOn ℝ σ (Set.Ioo 0 1) ∧ MapsTo σ (Set.Icc 0 1) U ∧ σ 0 = x ∧ σ 1 = y ∧
      IntervalIntegrable (fun t ↦ caratheodoryReiffenOn U (σ t) (deriv σ t)) volume 0 1 ∧
      L = caratheodoryCurveLengthOn U σ} := rfl

/-- Along an admissible curve `σ` in an open set `U`, `c_U(x, y)` is bounded by its length. -/
theorem caratheodoryDistOn_le_caratheodoryCurveLengthOn {U : Set E} (hU : IsOpen U) {x y : E}
    {σ : ℝ → E} (hσ_cont : ContinuousOn σ (Set.Icc 0 1))
    (hσ_diff : DifferentiableOn ℝ σ (Set.Ioo 0 1)) (hσ_maps : MapsTo σ (Set.Icc 0 1) U)
    (hσ0 : σ 0 = x) (hσ1 : σ 1 = y)
    (hInt : IntervalIntegrable (fun t ↦ caratheodoryReiffenOn U (σ t) (deriv σ t)) volume 0 1) :
    caratheodoryDistOn U x y ≤ caratheodoryCurveLengthOn U σ := by
  rw [caratheodoryDistOn_eq_sSup_zero x (hσ1 ▸ hσ_maps ⟨zero_le_one, le_rfl⟩)]
  refine csSup_le ⟨0, fun _ ↦ 0, differentiableOn_const 0,
    fun _ _ ↦ mem_ball_self zero_lt_one, rfl, by simp⟩ ?_
  rintro _ ⟨f, hf, hmaps, hfy, rfl⟩
  have hbound : ∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 1 →
      ‖deriv (f ∘ σ) t‖ ≤ caratheodoryReiffenOn U (σ t) (deriv σ t) :=
    ae_of_all _ fun t ht ↦ by
      have hf_at := hf.differentiableAt (hU.mem_nhds (hσ_maps (Ioo_subset_Icc_self ht)))
      have hcomp_d : HasDerivAt (f ∘ σ) (fderiv ℂ f (σ t) (deriv σ t)) t := by
        simpa using (hf_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
          (hσ_diff.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
      rw [hcomp_d.deriv]
      exact norm_fderiv_le_caratheodoryReiffenOn hU (hσ_maps (Ioo_subset_Icc_self ht))
        (deriv σ t) hf hmaps
  simpa [Function.comp_apply, hσ0, hσ1, hfy, caratheodoryCurveLengthOn_def] using
    norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one (hf.continuousOn.comp hσ_cont hσ_maps)
      ((hf.restrictScalars ℝ).comp hσ_diff (hσ_maps.mono_left Ioo_subset_Icc_self)) hbound hInt

/-- **Carathéodory vs inner Carathéodory inequality**: whenever `x, y ∈ U` (open) are joined by
an admissible curve in `U`, `0 ≤ c_U(x, y) ≤ c_U^i(x, y)`. -/
theorem caratheodoryDistOn_le_innerCaratheodoryDistOn {U : Set E} (hU : IsOpen U) {x y : E}
    (hx : x ∈ U) (hy : y ∈ U)
    (hjoin : ∃ σ : ℝ → E, ContinuousOn σ (Set.Icc 0 1) ∧ DifferentiableOn ℝ σ (Set.Ioo 0 1) ∧
      MapsTo σ (Set.Icc 0 1) U ∧ σ 0 = x ∧ σ 1 = y ∧
      IntervalIntegrable (fun t ↦ caratheodoryReiffenOn U (σ t) (deriv σ t)) volume 0 1) :
    0 ≤ caratheodoryDistOn U x y ∧ caratheodoryDistOn U x y ≤ innerCaratheodoryDistOn U x y := by
  obtain ⟨σ₀, h1, h2, h3, h4, h5, h6⟩ := hjoin
  refine ⟨caratheodoryDistOn_nonneg hx hy,
    le_csInf ⟨caratheodoryCurveLengthOn U σ₀, σ₀, h1, h2, h3, h4, h5, h6, rfl⟩ ?_⟩
  rintro _ ⟨σ, hc, hd, hm, h0, h1', hi, rfl⟩
  exact caratheodoryDistOn_le_caratheodoryCurveLengthOn hU hc hd hm h0 h1' hi
end InnerCaratheodoryOn

section MontelExtremal
private lemma exists_open_exhaustion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) :
    ∃ D : ℕ → Set E, (∀ k, IsOpen (D k)) ∧ (∀ k, IsCompact (closure (D k))) ∧
      (∀ k, closure (D k) ⊆ U) ∧ (⋃ k, D k) = U := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  by_cases hUc : Uᶜ.Nonempty
  · let D : ℕ → Set E := fun k ↦
      U ∩ {z : E | ‖z‖ < (k : ℝ) + 1} ∩ {z : E | ((k : ℝ) + 1)⁻¹ < Metric.infDist z Uᶜ}
    refine ⟨D, fun k ↦ (hU.inter (isOpen_lt continuous_norm continuous_const)).inter
      (isOpen_lt continuous_const (Metric.continuous_infDist_pt Uᶜ)),
      fun k ↦ (isBounded_ball (x := (0 : E)) (r := (k : ℝ) + 1) |>.subset
        fun _ (hz : _ ∈ D k) ↦ mem_ball_zero_iff.mpr hz.1.2).isCompact_closure,
      fun k z hz ↦ ?_, ?_⟩
    · have hsub : closure (D k) ⊆ {z : E | ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist z Uᶜ} :=
        closure_minimal (fun _ hw ↦ (show ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist _ Uᶜ from
          LT.lt.le hw.2)) (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ))
      exact not_not.mp ((hU.isClosed_compl.notMem_iff_infDist_pos hUc).mpr
        (lt_of_lt_of_le (by positivity) (hsub hz)))
    · ext z; simp only [mem_iUnion, D, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨_, ⟨hzU, _⟩, _⟩ ↦ hzU, fun hzU ↦ ?_⟩
      have hpos := (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp (not_not.mpr hzU)
      obtain ⟨k₁, hk₁⟩ := exists_nat_gt ‖z‖
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt (Metric.infDist z Uᶜ)⁻¹
      let k := max k₁ k₂
      have hk2 : (Metric.infDist z Uᶜ)⁻¹ < (k : ℝ) + 1 :=
        hk₂.trans_le (by exact_mod_cast (le_max_right k₁ k₂).trans (Nat.le_succ k))
      exact ⟨k, ⟨hzU, hk₁.trans_le (by exact_mod_cast (le_max_left k₁ k₂).trans (Nat.le_succ k))⟩,
        (inv_lt_comm₀ hpos (by positivity)).mp hk2⟩
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc; subst hUc
    refine ⟨fun k ↦ Metric.ball (0 : E) ((k : ℝ) + 1), fun _ ↦ isOpen_ball,
      fun _ ↦ isBounded_ball.isCompact_closure, fun _ ↦ subset_univ _, ?_⟩
    ext z; simp only [mem_iUnion, mem_ball_zero_iff, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖; exact ⟨k, hk.trans (by linarith)⟩

/-- **Montel existence of a normalized Carathéodory-extremal holomorphic map**: on any connected
open domain `U` in a finite-dimensional complex normed space `E`, for every `x, y ∈ U`, there
exists a holomorphic map `f : U → Metric.ball (0 : ℂ) 1` with `f y = 0` and
`‖f x‖ = caratheodoryDistOn U x y`. -/
theorem exists_caratheodory_extremal_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ f : E → ℂ, DifferentiableOn ℂ f U ∧ MapsTo f U (Metric.ball (0 : ℂ) 1) ∧
      f y = 0 ∧ ‖f x‖ = caratheodoryDistOn U x y := by
  obtain ⟨h, hh_prop, hh_y, hh_norm⟩ := extremal_seq_of_sSup
    (P := fun f ↦ DifferentiableOn ℂ f U ∧ MapsTo f U (Metric.ball (0 : ℂ) 1))
    ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one⟩
    (by simpa [and_assoc] using (caratheodoryDistOn_eq_sSup_zero x hy).symm)
  obtain ⟨D, hD_open, hD_cpt, hD_sub, hD_union⟩ := exists_open_exhaustion hU_open
  have hstep (j : ℕ) (α : ℕ → ℕ) :=
    exists_subseq_tendstoUniformlyOn_of_bounded_holomorphic (hD_open j) hU_open (hD_cpt j)
      (hD_sub j) (fun r ↦ (hh_prop (α r)).1)
      (fun r z hz ↦ (mem_ball_zero_iff.mp ((hh_prop (α r)).2 hz)).le)
  let stepθ (j : ℕ) (α : ℕ → ℕ) := Classical.choose (hstep j α)
  have hspec (j : ℕ) (α : ℕ → ℕ) := Classical.choose_spec (Classical.choose_spec (hstep j α))
  let seq : ℕ → { α : ℕ → ℕ // StrictMono α } := Nat.rec ⟨stepθ 0 id, (hspec 0 id).1⟩
    fun j prev ↦ ⟨prev.1 ∘ stepθ (j + 1) prev.1, prev.2.comp (hspec (j + 1) prev.1).1⟩
  let g : ℕ → E → ℂ := fun j ↦ Nat.casesOn j (Classical.choose (Classical.choose_spec (hstep 0 id)))
    fun m ↦ Classical.choose (Classical.choose_spec (hstep (m + 1) (seq m).1))
  have hg_holo (j : ℕ) : DifferentiableOn ℂ (g j) (D j) := by cases j <;> exact (hspec _ _).2.1
  have hg_unif (j : ℕ) : TendstoUniformlyOn (fun r ↦ h ((seq j).1 r)) (g j) atTop (D j) := by
    cases j <;> exact (hspec _ _).2.2
  have hφ_subseq (j m : ℕ) (hjm : j ≤ m) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (seq m).1 = (seq j).1 ∘ ψ := by
    induction hjm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨ψ₁, hψ₁, h1⟩ := ih
      exact ⟨ψ₁ ∘ stepθ (m + 1) (seq m).1, hψ₁.comp (hspec (m + 1) (seq m).1).1,
        by change (seq m).1 ∘ stepθ (m + 1) (seq m).1 = _; rw [h1]; rfl⟩
  let δ : ℕ → ℕ := fun k ↦ (seq k).1 k
  have hδ_strict : StrictMono δ := fun a b hab ↦
    let ⟨ψ, hψ, heq⟩ := hφ_subseq a b hab.le
    ((seq a).2 hab).trans_le (((seq a).2.monotone (hψ.id_le b)).trans_eq (congrFun heq b).symm)
  have hδ_tendsto (j : ℕ) (z : E) (hz : z ∈ D j) :
      Tendsto (fun k ↦ h (δ k) z) atTop (𝓝 (g j z)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((hg_unif j).tendsto_at hz) ε hε
    refine ⟨max j N, fun k hk ↦ ?_⟩
    obtain ⟨ψ, hψ, heq⟩ := hφ_subseq j k (le_of_max_le_left hk)
    exact (congrArg (fun n ↦ dist (h n z) (g j z)) (congrFun heq k)).trans_lt
      (hN (ψ k) ((le_of_max_le_right hk).trans (hψ.id_le k)))
  let f : E → ℂ := fun z ↦ limUnder atTop (fun k ↦ h (δ k) z)
  have hf_eq (j : ℕ) : Set.EqOn f (g j) (D j) := fun z hz ↦ (hδ_tendsto j z hz).limUnder_eq
  have hf_tendsto (z : E) (hz : z ∈ U) : Tendsto (fun k ↦ h (δ k) z) atTop (𝓝 (f z)) := by
    obtain ⟨j, hzj⟩ := mem_iUnion.mp (hD_union ▸ hz); simpa [hf_eq j hzj] using hδ_tendsto j z hzj
  have hf_holo : DifferentiableOn ℂ f U := fun z hz ↦ by
    obtain ⟨j, hzj⟩ := mem_iUnion.mp (hD_union ▸ hz)
    exact (((hg_holo j).differentiableAt ((hD_open j).mem_nhds hzj)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((hD_open j).mem_nhds hzj) fun w hw ↦ hf_eq j hw)
      ).differentiableWithinAt
  have hf_y : f y = 0 := by
    have hlim := hf_tendsto y hy; simp_rw [hh_y] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hf_le_one (z : E) (hz : z ∈ U) : ‖f z‖ ≤ 1 := le_of_tendsto (hf_tendsto z hz).norm
    (Eventually.of_forall fun k ↦ (mem_ball_zero_iff.mp ((hh_prop (δ k)).2 hz)).le)
  have hf_maps : MapsTo f U (Metric.ball (0 : ℂ) 1) := fun z₀ hz₀ ↦ by
    rw [mem_ball_zero_iff]; by_contra hge; push Not at hge
    have heq1 : ‖f z₀‖ = 1 := le_antisymm (hf_le_one z₀ hz₀) hge
    have hy0 := (Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hU_conn hU_open hf_holo hz₀
      (fun z hz ↦ (hf_le_one z hz).trans_eq heq1.symm)) hy
    have : (0 : ℝ) = 1 := by rw [hf_y] at hy0; simpa [heq1] using congrArg norm hy0
    norm_num at this
  exact ⟨f, hf_holo, hf_maps, hf_y, le_antisymm
    (by simpa [hf_y] using le_caratheodoryDistOn hx hy hf_holo hf_maps)
    (le_of_tendsto_of_tendsto (tendsto_sub_inv_strictMono hδ_strict _) (hf_tendsto x hx).norm
      (Eventually.of_forall fun k ↦ (hh_norm (δ k)).le))⟩
end MontelExtremal
end Complex

namespace TauCeti
section ManifoldCaratheodoryDist
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
/-- Carathéodory (Möbius) pseudo-distance `c_M(x, y)` on a complex manifold `M` modelled on `E`. -/
noncomputable def caratheodoryDist (x y : M) : ℝ :=
  sSup {r : ℝ | ∃ f : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f ∧
    (∀ z : M, f z ∈ Metric.ball (0 : ℂ) 1) ∧ r = pseudoHyperbolicExpr (f x) (f y)}

lemma caratheodoryDist_def (x y : M) :
    caratheodoryDist E M x y = sSup {r : ℝ | ∃ f : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f ∧
      (∀ z : M, f z ∈ Metric.ball (0 : ℂ) 1) ∧ r = pseudoHyperbolicExpr (f x) (f y)} := rfl
variable {E M}
/-- Lower bound for `TauCeti.caratheodoryDist` from a global holomorphic map into the unit disc. -/
theorem le_caratheodoryDist (x y : M) {f : M → ℂ} (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f)
    (hmaps : ∀ z : M, f z ∈ Metric.ball (0 : ℂ) 1) :
    pseudoHyperbolicExpr (f x) (f y) ≤ caratheodoryDist E M x y :=
  le_csSup (sSup_pseudoHyperbolic_bddAbove fun _ hm ↦ ⟨hm x, hm y⟩) ⟨f, hf, hmaps, rfl⟩

/-- Upper-bound characterization of `TauCeti.caratheodoryDist`. -/
theorem caratheodoryDist_le (x y : M) {B : ℝ}
    (hB : ∀ f : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f →
      (∀ z : M, f z ∈ Metric.ball (0 : ℂ) 1) → pseudoHyperbolicExpr (f x) (f y) ≤ B) :
    caratheodoryDist E M x y ≤ B :=
  sSup_pseudoHyperbolic_le ⟨mdifferentiable_const, fun _ ↦ mem_ball_self zero_lt_one⟩ hB

/-- Nonnegativity of `TauCeti.caratheodoryDist`. -/
theorem caratheodoryDist_nonneg (x y : M) : 0 ≤ caratheodoryDist E M x y := by
  simpa using le_caratheodoryDist x y mdifferentiable_const fun _ ↦ mem_ball_self zero_lt_one

/-- `TauCeti.caratheodoryDist E M x y ≤ 1`. -/
theorem caratheodoryDist_le_one (x y : M) : caratheodoryDist E M x y ≤ 1 :=
  caratheodoryDist_le x y fun _ _ hm ↦ (pseudoHyperbolicExpr_lt_one_of_mem_ball (hm x) (hm y)).le

@[simp] theorem caratheodoryDist_self (x : M) : caratheodoryDist E M x x = 0 :=
  sSup_pseudoHyperbolic_self ⟨mdifferentiable_const, fun _ ↦ mem_ball_self zero_lt_one⟩ x

/-- Symmetry of `TauCeti.caratheodoryDist`. -/
theorem caratheodoryDist_comm (x y : M) :
    caratheodoryDist E M x y = caratheodoryDist E M y x := by
  rw [caratheodoryDist_def, caratheodoryDist_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq, pseudoHyperbolicExpr_comm]

/-- Triangle inequality for `TauCeti.caratheodoryDist`. -/
theorem caratheodoryDist_triangle (x y z : M) :
    caratheodoryDist E M x z ≤ caratheodoryDist E M x y + caratheodoryDist E M y z :=
  sSup_pseudoHyperbolic_triangle ⟨mdifferentiable_const, fun _ ↦ mem_ball_self zero_lt_one⟩
    (fun _ hm ↦ hm x) (fun _ hm ↦ hm y) (fun _ hm ↦ hm z)

/-- Normalized characterization of `TauCeti.caratheodoryDist` via maps with `f y = 0`. -/
theorem caratheodoryDist_eq_sSup_zero (x y : M) :
    caratheodoryDist E M x y = sSup {r : ℝ | ∃ f : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f ∧
      (∀ z : M, f z ∈ Metric.ball (0 : ℂ) 1) ∧ f y = 0 ∧ r = ‖f x‖} := by
  rw [caratheodoryDist_def]; congr 1; ext r
  refine ⟨?_, fun ⟨f, hf, hm, hfy, hr⟩ ↦ ⟨f, hf, hm, by simpa [hfy] using hr⟩⟩
  rintro ⟨f, hf, hmaps, rfl⟩
  have hfy : ‖f y‖ < 1 := mem_ball_zero_iff.mp (hmaps y)
  let Mφ : ℂ → ℂ := fun w ↦ (w - f y) / (1 - starRingEnd ℂ (f y) * w)
  have hMφ_d : ∀ z : M, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Mφ (f z) := fun z ↦
    ((differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hfy).differentiableAt
      (isOpen_ball.mem_nhds (hmaps z))).mdifferentiableAt
  exact ⟨Mφ ∘ f, fun z ↦ (hMφ_d z).comp z (hf z),
    fun z ↦ mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hfy (hmaps z),
    by simp [Mφ], by simp [Mφ, pseudoHyperbolicExpr_def]⟩
end ManifoldCaratheodoryDist

section ManifoldCaratheodoryReiffen
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
/-- Carathéodory–Reiffen infinitesimal pseudo-metric `γ_M(p; v)` on a complex manifold `M`. -/
noncomputable def caratheodoryReiffen (p : M) (v : TangentSpace 𝓘(ℂ, E) p) : ℝ :=
  sSup {r : ℝ | ∃ f : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f ∧
    (∀ z : M, f z ∈ Metric.ball (0 : ℂ) 1) ∧ f p = 0 ∧ r = ‖mvfderiv 𝓘(ℂ, E) f p v‖}

lemma caratheodoryReiffen_def (p : M) (v : TangentSpace 𝓘(ℂ, E) p) :
    caratheodoryReiffen E M p v = sSup {r : ℝ | ∃ f : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f ∧
      (∀ z : M, f z ∈ Metric.ball (0 : ℂ) 1) ∧ f p = 0 ∧ r = ‖mvfderiv 𝓘(ℂ, E) f p v‖} := rfl

private lemma chart_comp_differentiableOn [IsManifold 𝓘(ℂ, E) 1 M] (p : M) {f : M → ℂ}
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f) :
    DifferentiableOn ℂ (f ∘ (chartAt E p).symm) (chartAt E p).target := fun w hw ↦ by
  have hsymm : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm w :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := p)).mdifferentiableOn
      one_ne_zero).mdifferentiableAt ((chartAt E p).open_target.mem_nhds hw)
  exact (mdifferentiableAt_iff_differentiableAt.mp
    ((hf ((chartAt E p).symm w)).comp w hsymm)).differentiableWithinAt

private lemma caratheodoryReiffen_set_bddAbove [IsManifold 𝓘(ℂ, E) 1 M]
    (p : M) (v : TangentSpace 𝓘(ℂ, E) p) : BddAbove {r : ℝ | ∃ f : M → ℂ,
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f ∧ (∀ z : M, f z ∈ Metric.ball (0 : ℂ) 1) ∧
      f p = 0 ∧ r = ‖mvfderiv 𝓘(ℂ, E) f p v‖} := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (chartAt E p).open_target (chartAt E p p)
    ((chartAt E p).map_source (mem_chart_source E p))
  let u : E := tangentSpaceCastModel 𝓘(ℂ, E) p v
  refine ⟨‖u‖ / ρ, ?_⟩; rintro _ ⟨f, hf, hmaps, hfp, rfl⟩
  have hg_maps : MapsTo (f ∘ (chartAt E p).symm) (Metric.ball (chartAt E p p) ρ)
      (Metric.closedBall ((f ∘ (chartAt E p).symm) (chartAt E p p)) 1) := fun _ _ ↦ by
    have h0 : (f ∘ (chartAt E p).symm) (chartAt E p p) = 0 := by simp [Function.comp_apply, hfp]
    rw [h0]; exact ball_subset_closedBall (hmaps _)
  have hfd := Complex.norm_fderiv_le_div_of_mapsTo_ball
    ((chart_comp_differentiableOn E M p hf).mono hball) hg_maps hρ
  have hmv : mvfderiv 𝓘(ℂ, E) f p v = fderiv ℂ (f ∘ (chartAt E p).symm) (chartAt E p p) u := by
    simpa [mvfderiv, NormedSpace.fromTangentSpace, writtenInExtChartAt, u] using
      (hf p).tangentSpaceCastModel_mfderiv_apply v
  rw [hmv]
  calc ‖fderiv ℂ (f ∘ (chartAt E p).symm) (chartAt E p p) u‖
      ≤ ‖fderiv ℂ (f ∘ (chartAt E p).symm) (chartAt E p p)‖ * ‖u‖ :=
        ContinuousLinearMap.le_opNorm _ u
    _ ≤ (1 / ρ) * ‖u‖ := mul_le_mul_of_nonneg_right hfd (norm_nonneg u)
    _ = ‖u‖ / ρ := by ring
variable {E M}
/-- Lower bound for `TauCeti.caratheodoryReiffen` from any normalized holomorphic map. -/
theorem le_caratheodoryReiffen [IsManifold 𝓘(ℂ, E) 1 M] (p : M) (v : TangentSpace 𝓘(ℂ, E) p)
    {f : M → ℂ} (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f)
    (hmaps : ∀ z : M, f z ∈ Metric.ball (0 : ℂ) 1) (hfp : f p = 0) :
    ‖mvfderiv 𝓘(ℂ, E) f p v‖ ≤ caratheodoryReiffen E M p v :=
  le_csSup (caratheodoryReiffen_set_bddAbove E M p v) ⟨f, hf, hmaps, hfp, rfl⟩

/-- Upper-bound characterization of `TauCeti.caratheodoryReiffen`. -/
theorem caratheodoryReiffen_le (p : M) (v : TangentSpace 𝓘(ℂ, E) p) {B : ℝ}
    (hB : ∀ f : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f →
      (∀ z : M, f z ∈ Metric.ball (0 : ℂ) 1) → f p = 0 → ‖mvfderiv 𝓘(ℂ, E) f p v‖ ≤ B) :
    caratheodoryReiffen E M p v ≤ B := by
  refine csSup_le ⟨0, fun _ ↦ 0, mdifferentiable_const,
    fun _ ↦ mem_ball_self zero_lt_one, rfl, by simp [mvfderiv_const]⟩ ?_
  rintro _ ⟨f, hf, hm, hfp, rfl⟩; exact hB f hf hm hfp

/-- Nonnegativity of `TauCeti.caratheodoryReiffen`. -/
theorem caratheodoryReiffen_nonneg [IsManifold 𝓘(ℂ, E) 1 M] (p : M) (v : TangentSpace 𝓘(ℂ, E) p) :
    0 ≤ caratheodoryReiffen E M p v := by
  simpa [mvfderiv_const] using le_caratheodoryReiffen p v mdifferentiable_const
    (fun _ ↦ mem_ball_self zero_lt_one) rfl

@[simp] theorem caratheodoryReiffen_zero_vec [IsManifold 𝓘(ℂ, E) 1 M] (p : M) :
    caratheodoryReiffen E M p 0 = 0 :=
  le_antisymm (caratheodoryReiffen_le p 0 fun _ _ _ _ ↦ by simp) (caratheodoryReiffen_nonneg p 0)

/-- Complex homogeneity of `TauCeti.caratheodoryReiffen`. -/
theorem caratheodoryReiffen_smul [IsManifold 𝓘(ℂ, E) 1 M] (p : M) (c : ℂ)
    (v : TangentSpace 𝓘(ℂ, E) p) :
    caratheodoryReiffen E M p (c • v) = ‖c‖ * caratheodoryReiffen E M p v :=
  sSup_clm_smul ⟨mdifferentiable_const, fun _ ↦ mem_ball_self zero_lt_one⟩ (mvfderiv_const 0)
    (caratheodoryReiffen_set_bddAbove E M p) c v

/-- Subadditivity of `TauCeti.caratheodoryReiffen` in the tangent vector. -/
theorem caratheodoryReiffen_add_le [IsManifold 𝓘(ℂ, E) 1 M] (p : M)
    (v w : TangentSpace 𝓘(ℂ, E) p) :
    caratheodoryReiffen E M p (v + w) ≤
      caratheodoryReiffen E M p v + caratheodoryReiffen E M p w :=
  sSup_clm_add_le ⟨mdifferentiable_const, fun _ ↦ mem_ball_self zero_lt_one⟩ (mvfderiv_const 0)
    (caratheodoryReiffen_set_bddAbove E M p) v w

private lemma norm_mvfderiv_le_caratheodoryReiffen [IsManifold 𝓘(ℂ, E) 1 M] (p : M)
    (v : TangentSpace 𝓘(ℂ, E) p) {f : M → ℂ} (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f)
    (hmaps : ∀ z : M, f z ∈ Metric.ball (0 : ℂ) 1) :
    ‖mvfderiv 𝓘(ℂ, E) f p v‖ ≤ caratheodoryReiffen E M p v := by
  have hfp_lt : ‖f p‖ < 1 := mem_ball_zero_iff.mp (hmaps p)
  let Mφ : ℂ → ℂ := fun w ↦ (w - f p) / (1 - starRingEnd ℂ (f p) * w)
  have hMφ_deriv := hasDerivAt_unitDiscMoebiusFormula_self hfp_lt
  have hMφ_md : ∀ z : M, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Mφ (f z) := fun z ↦
    ((differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hfp_lt).differentiableAt
      (isOpen_ball.mem_nhds (hmaps z))).mdifferentiableAt
  have hchain : mvfderiv 𝓘(ℂ, E) (Mφ ∘ f) p v =
      (1 / (1 - starRingEnd ℂ (f p) * f p)) * mvfderiv 𝓘(ℂ, E) f p v := by
    rw [mvfderiv_comp_apply p (hMφ_md p) (hf p) v, mvfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply, hMφ_deriv.hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]; rfl
  have hnorm : ‖mvfderiv 𝓘(ℂ, E) (Mφ ∘ f) p v‖ = ‖mvfderiv 𝓘(ℂ, E) f p v‖ / (1 - ‖f p‖ ^ 2) := by
    rw [hchain, norm_mul, norm_div, norm_one,
      norm_one_sub_conj_mul_self_of_norm_le_one hfp_lt.le, one_div_mul_eq_div]
  exact (le_div_iff₀ (one_sub_sq_norm_pos_of_norm_lt_one hfp_lt) |>.mpr
    (mul_le_of_le_one_right (norm_nonneg _) (by nlinarith [norm_nonneg (f p)]))).trans
    (hnorm.symm.trans_le (le_caratheodoryReiffen p v (fun z ↦ (hMφ_md z).comp z (hf z))
      (fun z ↦ mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hfp_lt (hmaps z)) (by simp [Mφ])))
variable (E M)
/-- Complex tangent velocity vector of a real curve `σ : ℝ → M` at time `t : ℝ`. -/
noncomputable def complexCurveVelocity (σ : ℝ → M) (t : ℝ) : TangentSpace 𝓘(ℂ, E) (σ t) :=
  RestrictScalars.addEquiv ℝ ℂ _
    ((tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) (σ t)).symm
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) σ t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)))

/-- Carathéodory–Reiffen length of a curve `σ : ℝ → M` over `[0, 1]` on a complex manifold `M`. -/
noncomputable def caratheodoryCurveLength (σ : ℝ → M) : ℝ :=
  ∫ t in (0 : ℝ)..(1 : ℝ), caratheodoryReiffen E M (σ t) (complexCurveVelocity E M σ t)

lemma caratheodoryCurveLength_def (σ : ℝ → M) :
    caratheodoryCurveLength E M σ =
      ∫ t in (0 : ℝ)..(1 : ℝ), caratheodoryReiffen E M (σ t) (complexCurveVelocity E M σ t) := rfl

/-- Inner Carathéodory pseudo-distance `c_M^i(x, y)` on a complex manifold `M`. -/
noncomputable def innerCaratheodoryDist (x y : M) : ℝ :=
  sInf {L : ℝ | ∃ σ : ℝ → M, ContinuousOn σ (Set.Icc 0 1) ∧
    MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) σ (Set.Ioo 0 1) ∧ σ 0 = x ∧ σ 1 = y ∧
    IntervalIntegrable (fun t ↦ caratheodoryReiffen E M (σ t) (complexCurveVelocity E M σ t))
      volume 0 1 ∧ L = caratheodoryCurveLength E M σ}

lemma innerCaratheodoryDist_def (x y : M) :
    innerCaratheodoryDist E M x y = sInf {L : ℝ | ∃ σ : ℝ → M, ContinuousOn σ (Set.Icc 0 1) ∧
      MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) σ (Set.Ioo 0 1) ∧ σ 0 = x ∧ σ 1 = y ∧
      IntervalIntegrable (fun t ↦ caratheodoryReiffen E M (σ t) (complexCurveVelocity E M σ t))
        volume 0 1 ∧ L = caratheodoryCurveLength E M σ} := rfl
variable {E M}
/-- **Manifold Carathéodory vs inner Carathéodory inequality**: whenever `x, y : M` are joined by
an admissible curve on a complex manifold `M`, `0 ≤ c_M(x, y) ≤ c_M^i(x, y)`. -/
theorem caratheodoryDist_le_innerCaratheodoryDist [IsManifold 𝓘(ℂ, E) 1 M] (x y : M)
    (hjoin : ∃ σ : ℝ → M, ContinuousOn σ (Set.Icc 0 1) ∧
      MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) σ (Set.Ioo 0 1) ∧ σ 0 = x ∧ σ 1 = y ∧
      IntervalIntegrable (fun t ↦ caratheodoryReiffen E M (σ t) (complexCurveVelocity E M σ t))
        volume 0 1) :
    0 ≤ caratheodoryDist E M x y ∧ caratheodoryDist E M x y ≤ innerCaratheodoryDist E M x y := by
  obtain ⟨σ₀, h1, h2, h3, h4, h5⟩ := hjoin
  refine ⟨caratheodoryDist_nonneg x y,
    le_csInf ⟨caratheodoryCurveLength E M σ₀, σ₀, h1, h2, h3, h4, h5, rfl⟩ ?_⟩
  rintro _ ⟨σ, hσ_cont, hσ_diff, hσ0, hσ1, hInt, rfl⟩
  rw [caratheodoryDist_eq_sSup_zero x y]
  refine csSup_le ⟨0, fun _ ↦ 0, mdifferentiable_const,
    fun _ ↦ mem_ball_self zero_lt_one, rfl, by simp⟩ ?_
  rintro _ ⟨f, hf, hmaps, hfy, rfl⟩
  have hfd : DifferentiableOn ℝ (f ∘ σ) (Set.Ioo 0 1) := fun t ht ↦
    (mdifferentiableAt_iff_differentiableAt.mp (((hf (σ t)).restrictScalars ℝ).comp t
      (hσ_diff.mdifferentiableAt (isOpen_Ioo.mem_nhds ht)))).differentiableWithinAt
  have hbound : ∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 1 →
      ‖deriv (f ∘ σ) t‖ ≤ caratheodoryReiffen E M (σ t) (complexCurveVelocity E M σ t) :=
    ae_of_all _ fun t ht ↦ by
      let u := (tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) (σ t)).symm
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) σ t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))
      have hr := ((hf (σ t)).mvfderiv_restrictScalarsSelf_apply ℝ u).symm
      rw [LinearEquiv.apply_symm_apply] at hr
      have hderiv : deriv (f ∘ σ) t = mvfderiv 𝓘(ℂ, E) f (σ t) (complexCurveVelocity E M σ t) := by
        change deriv (f ∘ σ) t = mvfderiv 𝓘(ℂ, E) f (σ t) (RestrictScalars.addEquiv ℝ ℂ _ u)
        rw [hr, ← mvfderiv_comp_apply t ((hf (σ t)).restrictScalars ℝ)
          (hσ_diff.mdifferentiableAt (isOpen_Ioo.mem_nhds ht)), mvfderiv_eq_fderiv,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv]
      rw [hderiv]
      exact norm_mvfderiv_le_caratheodoryReiffen (σ t) (complexCurveVelocity E M σ t) hf hmaps
  simpa [Function.comp_apply, hσ0, hσ1, hfy, caratheodoryCurveLength_def] using
    norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one
      (hf.continuous.comp_continuousOn hσ_cont) hfd hbound hInt

/-- **Manifold Carathéodory extremal existence**: on a connected complex manifold `M` with
normal-family sequential compactness for holomorphic maps into `Metric.ball (0 : ℂ) 1`, for every
`x, y : M` there exists a holomorphic map `f : M → Metric.ball (0 : ℂ) 1` with `f y = 0` and
`‖f x‖ = caratheodoryDist E M x y`. -/
theorem exists_caratheodory_extremal_of_normalFamily [ConnectedSpace M] [IsManifold 𝓘(ℂ, E) 1 M]
    (hNF : ∀ h : ℕ → M → ℂ, (∀ n, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (h n)) →
      (∀ n z, h n z ∈ Metric.ball (0 : ℂ) 1) →
      ∃ (ψ : ℕ → ℕ) (f : M → ℂ), StrictMono ψ ∧ MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f ∧
        ∀ z : M, Tendsto (fun k ↦ h (ψ k) z) atTop (𝓝 (f z))) (x y : M) :
    ∃ f : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f ∧ (∀ z : M, f z ∈ Metric.ball (0 : ℂ) 1) ∧
      f y = 0 ∧ ‖f x‖ = caratheodoryDist E M x y := by
  obtain ⟨h, hh_prop, hh_y, hh_norm⟩ := extremal_seq_of_sSup
    (P := fun f ↦ MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f ∧ ∀ z : M, f z ∈ Metric.ball (0 : ℂ) 1)
    ⟨mdifferentiable_const, fun _ ↦ mem_ball_self zero_lt_one⟩
    (by simpa [and_assoc] using (caratheodoryDist_eq_sSup_zero x y).symm)
  obtain ⟨ψ, f, hψ, hf_holo, hf_lim⟩ := hNF h (fun n ↦ (hh_prop n).1) (fun n ↦ (hh_prop n).2)
  have hf_y : f y = 0 := by
    have hlim := hf_lim y; simp_rw [hh_y] at hlim; exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hf_le_one (z : M) : ‖f z‖ ≤ 1 := le_of_tendsto (hf_lim z).norm
    (Eventually.of_forall fun k ↦ (mem_ball_zero_iff.mp ((hh_prop (ψ k)).2 z)).le)
  have hf_maps : ∀ z : M, f z ∈ Metric.ball (0 : ℂ) 1 := fun z₀ ↦ by
    rw [mem_ball_zero_iff]; by_contra hge; push Not at hge
    have heq1 : ‖f z₀‖ = 1 := le_antisymm (hf_le_one z₀) hge
    let S : Set M := {z : M | f z = f z₀}
    have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun z hz ↦ by
      have hcd := chart_comp_differentiableOn E M z hf_holo
      have hloc : IsLocalMax (norm ∘ (f ∘ (chartAt E z).symm)) (chartAt E z z) :=
        Eventually.of_forall fun w ↦ by
          change ‖f ((chartAt E z).symm w)‖ ≤ ‖f ((chartAt E z).symm (chartAt E z z))‖
          rw [(chartAt E z).left_inv (mem_chart_source E z), hz, heq1]; exact hf_le_one _
      have hev_c := Complex.eventually_eq_of_isLocalMax_norm (Filter.eventually_of_mem
        ((chartAt E z).open_target.mem_nhds ((chartAt E z).map_source (mem_chart_source E z)))
        fun w hw ↦ hcd.differentiableAt ((chartAt E z).open_target.mem_nhds hw)) hloc
      refine Filter.mem_of_superset (Filter.inter_mem
        ((chartAt E z).open_source.mem_nhds (mem_chart_source E z))
        (((chartAt E z).continuousAt (mem_chart_source E z)).tendsto.eventually hev_c))
        fun u ⟨hu_s, hu_eq⟩ ↦ ?_
      have hu_eq' : f ((chartAt E z).symm (chartAt E z u)) =
          f ((chartAt E z).symm (chartAt E z z)) := hu_eq
      rw [(chartAt E z).left_inv hu_s, (chartAt E z).left_inv (mem_chart_source E z)] at hu_eq'
      exact hu_eq'.trans hz
    have hS_univ : S = Set.univ :=
      (isClopen_iff.mp ⟨isClosed_eq hf_holo.continuous continuous_const, hS_open⟩).resolve_left
        (Set.Nonempty.ne_empty ⟨z₀, rfl⟩)
    have hy_mem : f y = f z₀ := show y ∈ S from hS_univ ▸ mem_univ y
    have : (0 : ℝ) = 1 := by rw [hf_y] at hy_mem; simpa [heq1] using congrArg norm hy_mem
    norm_num at this
  exact ⟨f, hf_holo, hf_maps, hf_y, le_antisymm
    (by simpa [hf_y] using le_caratheodoryDist x y hf_holo hf_maps)
    (le_of_tendsto_of_tendsto (tendsto_sub_inv_strictMono hψ _) (hf_lim x).norm
      (Eventually.of_forall fun k ↦ (hh_norm (ψ k)).le))⟩
end ManifoldCaratheodoryReiffen

section ManifoldFunctoriality
variable {E₁ E₂ M₁ M₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [TopologicalSpace M₁] [ChartedSpace E₁ M₁]
  [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
/-- **Holomorphic distance-decreasing property** of `TauCeti.caratheodoryDist`. -/
theorem caratheodoryDist_map_le {Φ : M₁ → M₂} (hΦ : MDifferentiable 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) Φ)
    (x y : M₁) : caratheodoryDist E₂ M₂ (Φ x) (Φ y) ≤ caratheodoryDist E₁ M₁ x y :=
  caratheodoryDist_le (Φ x) (Φ y) fun _ hf hmaps ↦
    le_caratheodoryDist x y (hf.comp hΦ) fun z ↦ hmaps (Φ z)

/-- **Biholomorphism invariance** of `TauCeti.caratheodoryDist`. -/
theorem caratheodoryDist_of_diffeomorph (Φ : M₁ ≃ₘ^∞⟮𝓘(ℂ, E₁), 𝓘(ℂ, E₂)⟯ M₂) (x y : M₁) :
    caratheodoryDist E₂ M₂ (Φ x) (Φ y) = caratheodoryDist E₁ M₁ x y := by
  refine le_antisymm (caratheodoryDist_map_le (Φ.mdifferentiable (by simp)) x y) ?_
  simpa using caratheodoryDist_map_le (Φ.symm.mdifferentiable (by simp)) (Φ x) (Φ y)

/-- **Holomorphic contraction** of `TauCeti.caratheodoryReiffen` between complex manifolds. -/
theorem caratheodoryReiffen_map_le [IsManifold 𝓘(ℂ, E₁) 1 M₁] {Φ : M₁ → M₂}
    (hΦ : MDifferentiable 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) Φ) (p : M₁) (v : TangentSpace 𝓘(ℂ, E₁) p) :
    caratheodoryReiffen E₂ M₂ (Φ p) (mfderiv 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) Φ p v) ≤
      caratheodoryReiffen E₁ M₁ p v := by
  refine caratheodoryReiffen_le (Φ p) (mfderiv 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) Φ p v) fun f hf hmaps hfp ↦ ?_
  rw [← mvfderiv_comp_apply p (hf (Φ p)) (hΦ p) v]
  exact le_caratheodoryReiffen p v (hf.comp hΦ) (fun z ↦ hmaps (Φ z)) hfp

/-- **Biholomorphism invariance** of `TauCeti.caratheodoryReiffen`. -/
theorem caratheodoryReiffen_of_diffeomorph [IsManifold 𝓘(ℂ, E₁) 1 M₁] [IsManifold 𝓘(ℂ, E₂) 1 M₂]
    (Φ : M₁ ≃ₘ^∞⟮𝓘(ℂ, E₁), 𝓘(ℂ, E₂)⟯ M₂) (p : M₁) (v : TangentSpace 𝓘(ℂ, E₁) p) :
    caratheodoryReiffen E₂ M₂ (Φ p) (mfderiv 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) Φ p v) =
      caratheodoryReiffen E₁ M₁ p v := by
  refine le_antisymm (caratheodoryReiffen_map_le (Φ.mdifferentiable (by simp)) p v)
    (caratheodoryReiffen_le p v fun f hf hmaps hfp ↦ ?_)
  have hΦ_md : MDifferentiable 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) Φ := Φ.mdifferentiable (by simp)
  have hΨ_md : MDifferentiable 𝓘(ℂ, E₂) 𝓘(ℂ, E₁) Φ.symm := Φ.symm.mdifferentiable (by simp)
  have hc := mvfderiv_comp_apply p ((hf.comp hΨ_md) (Φ p)) (hΦ_md p) v
  rw [show (f ∘ Φ.symm) ∘ Φ = f from funext fun z ↦ congrArg f (Φ.symm_apply_apply z)] at hc
  rw [hc]
  exact le_caratheodoryReiffen (Φ p) _ (hf.comp hΨ_md) (fun w ↦ hmaps (Φ.symm w))
    (by simp [Function.comp_apply, hfp])
end ManifoldFunctoriality
end TauCeti
