module

public import PaperLib.Probability.Copula.Measure
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Quadratic Wasserstein Geometry of Bivariate Copulas and Monotone Dependence

This module equips bivariate copulas `C : ProbabilityTheory.Copula` with the canonical Euclidean
quadratic Wasserstein distance via `TauCeti.wassersteinEDist 2` on `WithLp 2 (ℝ × ℝ)`, establishes
its metric axioms, coupling-infimum and random-variable representations, optimal coupling
attainment, reflection and transpose symmetries, the exact value `W₂²(M, W) = 1 / 3`, and the
Sklar-copula characterizations of independence, comonotonicity, and countermonotonicity.

## Main declarations

* `ProbabilityTheory.Copula.lpMeasure`, `ProbabilityTheory.Copula.memLp_id_lpMeasure`,
  `ProbabilityTheory.Copula.wasserstein2EDist`, `ProbabilityTheory.Copula.wasserstein2Dist`,
  `ProbabilityTheory.Copula.wasserstein2Sq`: canonical `WithLp 2 (ℝ × ℝ)` copula measure and
  Euclidean quadratic Wasserstein distances with finiteness, metric axioms, and separation.
* `ProbabilityTheory.Copula.wasserstein2Sq_le_integral_of_isCoupling`,
  `ProbabilityTheory.Copula.wasserstein2Sq_le_integral_rv`,
  `ProbabilityTheory.Copula.exists_optimal_coupling`,
  `ProbabilityTheory.Copula.wasserstein2Sq_eq_sInf_coupling`: coupling bounds, attainment of an
  optimal coupling, and exact infimum characterization.
* `ProbabilityTheory.Copula.reflectSnd`, `ProbabilityTheory.Copula.measure_reflectSnd`,
  `ProbabilityTheory.Copula.measure_swap`, `ProbabilityTheory.Copula.wasserstein2Sq_reflectSnd`,
  `ProbabilityTheory.Copula.wasserstein2Sq_swap`,
  `ProbabilityTheory.Copula.wasserstein2Sq_frechetLower_indep`,
  `ProbabilityTheory.Copula.wasserstein2Sq_frechetUpper_frechetLower`: vertical reflection,
  coordinate swap, Wasserstein isometries, and the exact squared distance `W₂²(M, W) = 1 / 3`.
* `ProbabilityTheory.IsComonotoneLaw`, `ProbabilityTheory.IsCountermonotoneLaw`,
  `ProbabilityTheory.IsComonotone`, `ProbabilityTheory.IsCountermonotone`,
  `ProbabilityTheory.nullSingletonClass_of_continuous_cdf`,
  `ProbabilityTheory.continuous_cdf_iff_forall_singleton_zero`,
  `ProbabilityTheory.indepFun_iff_sklarCopula_eq_indep`,
  `ProbabilityTheory.isComonotone_iff_sklarCopula_eq_frechetUpper`,
  `ProbabilityTheory.isCountermonotone_iff_sklarCopula_eq_frechetLower`,
  `ProbabilityTheory.isComonotone_iff_ae_cdf_eq`,
  `ProbabilityTheory.isCountermonotone_iff_ae_cdf_add_eq_one`: comonotone and countermonotone
  dependence, atomless-marginal bridges, and characterizations via Sklar's copula and marginal CDF
  transforms.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Euclidean `L²` Copula Measure and Quadratic Wasserstein Distance -/

namespace Copula

private lemma edist_toLp_sq_eq (p q : ℝ × ℝ) :
    edist (WithLp.toLp 2 p) (WithLp.toLp 2 q) ^ (2 : ℝ) =
      ENNReal.ofReal ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  have hnorm : ‖WithLp.toLp 2 p - WithLp.toLp 2 q‖ ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  rw [edist_dist, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two, hnorm]

private lemma edist_lp_sq_eq (w₁ w₂ : WithLp 2 (ℝ × ℝ)) :
    edist w₁ w₂ ^ (2 : ℝ) = ENNReal.ofReal ((w₁.fst - w₂.fst) ^ 2 + (w₁.snd - w₂.snd) ^ 2) := by
  simpa [WithLp.ofLp_fst, WithLp.ofLp_snd] using
    edist_toLp_sq_eq (WithLp.ofLp w₁) (WithLp.ofLp w₂)

private lemma sq_sub_add_sq_sub_le_two {p q : ℝ × ℝ}
    (hp : p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)
    (hq : q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 ∈ Set.Icc (0 : ℝ) 1) :
    (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 2 := by
  have h1 : (p.1 - q.1) ^ 2 ≤ 1 := by nlinarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
  have h2 : (p.2 - q.2) ^ 2 ≤ 1 := by nlinarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
  linarith

private lemma edist_toLp_le_sqrt_two {p q : ℝ × ℝ}
    (hp : p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)
    (hq : q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 ∈ Set.Icc (0 : ℝ) 1) :
    edist (WithLp.toLp 2 p) (WithLp.toLp 2 q) ≤ ENNReal.ofReal (Real.sqrt 2) := by
  refine (ENNReal.rpow_le_rpow_iff zero_lt_two).mp ?_
  rw [edist_toLp_sq_eq, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) zero_le_two,
    Real.rpow_two, Real.sq_sqrt zero_le_two]
  exact ENNReal.ofReal_le_ofReal (sq_sub_add_sq_sub_le_two hp hq)

/-- The canonical bivariate copula measure `C.measure` pushed forward onto `WithLp 2 (ℝ × ℝ)` so
that the ground distance is the Euclidean `ℓ²` metric. -/
def lpMeasure (C : Copula) : Measure (WithLp 2 (ℝ × ℝ)) := C.measure.map (WithLp.toLp 2)

theorem lpMeasure_def (C : Copula) : C.lpMeasure = C.measure.map (WithLp.toLp 2) := (rfl)

/-- Every Euclidean copula measure `C.lpMeasure` is a probability measure. -/
instance instIsProbabilityMeasureLpMeasure (C : Copula) : IsProbabilityMeasure C.lpMeasure := by
  rw [lpMeasure_def]; infer_instance

/-- Pulling `C.lpMeasure` back along `WithLp.ofLp` recovers `C.measure`. -/
@[simp]
theorem map_ofLp_lpMeasure (C : Copula) : C.lpMeasure.map WithLp.ofLp = C.measure := by
  rw [lpMeasure_def, Measure.map_map (WithLp.measurable_ofLp 2 (ℝ × ℝ))
    (WithLp.measurable_toLp 2 (ℝ × ℝ))]
  simp [Function.comp_def]

/-- The map `Copula.lpMeasure : Copula → Measure (WithLp 2 (ℝ × ℝ))` is injective. -/
theorem lpMeasure_injective : Function.Injective Copula.lpMeasure := fun C₁ C₂ h ↦
  Copula.measure_injective (by rw [← C₁.map_ofLp_lpMeasure, ← C₂.map_ofLp_lpMeasure, h])

/-- Almost every point under `C.lpMeasure` has both coordinates in `[0, 1]`. -/
theorem ae_mem_Icc_lpMeasure (C : Copula) :
    ∀ᵐ w ∂C.lpMeasure, w.fst ∈ Set.Icc (0 : ℝ) 1 ∧ w.snd ∈ Set.Icc (0 : ℝ) 1 := by
  rw [lpMeasure_def]
  have hmeas : MeasurableSet {w : WithLp 2 (ℝ × ℝ) |
      w.fst ∈ Set.Icc (0 : ℝ) 1 ∧ w.snd ∈ Set.Icc (0 : ℝ) 1} :=
    ((measurable_fst.comp (WithLp.measurable_ofLp 2 (ℝ × ℝ))) measurableSet_Icc).inter
      ((measurable_snd.comp (WithLp.measurable_ofLp 2 (ℝ × ℝ))) measurableSet_Icc)
  exact (ae_map_iff (WithLp.measurable_toLp 2 (ℝ × ℝ)).aemeasurable hmeas).mpr C.ae_mem_Icc_measure

/-- Every copula measure `C.lpMeasure` has finite `p`-th moment for every exponent `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_lpMeasure (C : Copula) (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p C.lpMeasure := by
  refine TauCeti.hasFiniteMoment_def.mpr ⟨WithLp.toLp 2 (0, 0),
    MemLp.of_eNorm_bound (C := ENNReal.ofReal (Real.sqrt 2))
      measurable_edist_right.aestronglyMeasurable ENNReal.ofReal_ne_top ?_⟩
  filter_upwards [C.ae_mem_Icc_lpMeasure] with w hw
  simpa only [eNorm_eq_self] using
    edist_toLp_le_sqrt_two (p := (0, 0)) (q := WithLp.ofLp w)
      ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩ hw

/-- The identity map on `WithLp 2 (ℝ × ℝ)` belongs to `L²(C.lpMeasure)`. -/
theorem memLp_id_lpMeasure (C : Copula) : MemLp id 2 C.lpMeasure :=
  (C.hasFiniteMoment_lpMeasure 2).memLp_id

/-- The extended Euclidean **quadratic Wasserstein distance** `W₂(C, D)` between two bivariate
copulas `C` and `D`, defined via `TauCeti.wassersteinEDist 2` on `WithLp 2 (ℝ × ℝ)`. -/
def wasserstein2EDist (C D : Copula) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist 2 C.lpMeasure D.lpMeasure

/-- The real-valued Euclidean **quadratic Wasserstein distance** `W₂(C, D)` between two bivariate
copulas `C` and `D`. -/
def wasserstein2Dist (C D : Copula) : ℝ := (C.wasserstein2EDist D).toReal

/-- The **squared Euclidean quadratic Wasserstein distance** `W₂²(C, D)` between two bivariate
copulas `C` and `D`. -/
def wasserstein2Sq (C D : Copula) : ℝ := C.wasserstein2Dist D ^ 2

section MetricAPI

variable (C D E : Copula)

theorem wasserstein2EDist_def :
    C.wasserstein2EDist D = TauCeti.wassersteinEDist 2 C.lpMeasure D.lpMeasure := (rfl)

theorem wasserstein2Dist_def : C.wasserstein2Dist D = (C.wasserstein2EDist D).toReal := (rfl)

theorem wasserstein2Sq_def : C.wasserstein2Sq D = C.wasserstein2Dist D ^ 2 := (rfl)

/-- The extended quadratic Wasserstein distance between any two bivariate copulas is at most
`√2`. -/
theorem wasserstein2EDist_le_sqrt_two :
    C.wasserstein2EDist D ≤ ENNReal.ofReal (Real.sqrt 2) := by
  rw [wasserstein2EDist_def]
  have hprod := TauCeti.isCoupling_prod C.lpMeasure D.lpMeasure
  refine (TauCeti.wassersteinEDist_le hprod 2).trans ?_
  have hae : ∀ᵐ z ∂(C.lpMeasure.prod D.lpMeasure),
      ‖edist z.1 z.2‖ₑ ≤ ‖ENNReal.ofReal (Real.sqrt 2)‖ₑ := by
    filter_upwards [hprod.measurePreserving_fst.quasiMeasurePreserving.ae C.ae_mem_Icc_lpMeasure,
      hprod.measurePreserving_snd.quasiMeasurePreserving.ae D.ae_mem_Icc_lpMeasure] with z hz1 hz2
    simpa only [eNorm_eq_self] using
      edist_toLp_le_sqrt_two (p := WithLp.ofLp z.1) (q := WithLp.ofLp z.2) hz1 hz2
  calc eLpNorm (fun z : WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ) ↦ edist z.1 z.2) 2
        (C.lpMeasure.prod D.lpMeasure)
      ≤ eLpNorm (fun _ : WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ) ↦ ENNReal.ofReal (Real.sqrt 2)) 2
          (C.lpMeasure.prod D.lpMeasure) :=
        eLpNorm_mono_eNorm_ae measurable_edist.aestronglyMeasurable hae
    _ = ENNReal.ofReal (Real.sqrt 2) := by
        rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _)]; simp

/-- The extended quadratic Wasserstein distance between any two bivariate copulas is finite. -/
theorem wasserstein2EDist_ne_top : C.wasserstein2EDist D ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (C.wasserstein2EDist_le_sqrt_two D)

theorem wasserstein2Dist_nonneg : 0 ≤ C.wasserstein2Dist D := ENNReal.toReal_nonneg

theorem wasserstein2Sq_nonneg : 0 ≤ C.wasserstein2Sq D := sq_nonneg _

/-- Upper bound `W₂(C, D) ≤ √2` for any two bivariate copulas. -/
theorem wasserstein2Dist_le_sqrt_two : C.wasserstein2Dist D ≤ Real.sqrt 2 := by
  rw [wasserstein2Dist_def, ← ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (C.wasserstein2EDist_le_sqrt_two D)

/-- Upper bound `W₂²(C, D) ≤ 2` for any two bivariate copulas. -/
theorem wasserstein2Sq_le_two : C.wasserstein2Sq D ≤ 2 := by
  rw [wasserstein2Sq_def, ← Real.sq_sqrt zero_le_two]
  exact pow_le_pow_left₀ (C.wasserstein2Dist_nonneg D) (C.wasserstein2Dist_le_sqrt_two D) 2

/-- Relation `W₂(C, D) = √(W₂²(C, D))`. -/
theorem wasserstein2Dist_eq_sqrt_wasserstein2Sq :
    C.wasserstein2Dist D = Real.sqrt (C.wasserstein2Sq D) := by
  rw [wasserstein2Sq_def, Real.sqrt_sq (C.wasserstein2Dist_nonneg D)]

theorem ofReal_wasserstein2Dist : ENNReal.ofReal (C.wasserstein2Dist D) = C.wasserstein2EDist D :=
  ENNReal.ofReal_toReal (C.wasserstein2EDist_ne_top D)

theorem ofReal_wasserstein2Sq :
    ENNReal.ofReal (C.wasserstein2Sq D) = C.wasserstein2EDist D ^ (2 : ℝ) := by
  rw [wasserstein2Sq_def, ← Real.rpow_two,
    ← ENNReal.ofReal_rpow_of_nonneg (C.wasserstein2Dist_nonneg D) zero_le_two,
    C.ofReal_wasserstein2Dist D]

@[simp] theorem wasserstein2EDist_self : C.wasserstein2EDist C = 0 :=
  TauCeti.wassersteinEDist_self 2 C.lpMeasure

@[simp] theorem wasserstein2Dist_self : C.wasserstein2Dist C = 0 := by
  rw [wasserstein2Dist_def, wasserstein2EDist_self, ENNReal.toReal_zero]

@[simp] theorem wasserstein2Sq_self : C.wasserstein2Sq C = 0 := by
  rw [wasserstein2Sq_def, wasserstein2Dist_self, zero_pow two_ne_zero]

/-- Symmetry of `Copula.wasserstein2EDist`. -/
theorem wasserstein2EDist_comm : C.wasserstein2EDist D = D.wasserstein2EDist C :=
  TauCeti.wassersteinEDist_comm measurable_edist 2 C.lpMeasure D.lpMeasure

/-- Symmetry of `Copula.wasserstein2Dist`. -/
theorem wasserstein2Dist_comm : C.wasserstein2Dist D = D.wasserstein2Dist C := by
  rw [wasserstein2Dist_def, wasserstein2Dist_def, wasserstein2EDist_comm]

/-- Symmetry of `Copula.wasserstein2Sq`. -/
theorem wasserstein2Sq_comm : C.wasserstein2Sq D = D.wasserstein2Sq C := by
  rw [wasserstein2Sq_def, wasserstein2Sq_def, wasserstein2Dist_comm]

/-- Triangle inequality for `Copula.wasserstein2EDist`. -/
theorem wasserstein2EDist_triangle :
    C.wasserstein2EDist E ≤ C.wasserstein2EDist D + D.wasserstein2EDist E :=
  TauCeti.wassersteinEDist_triangle measurable_edist (by norm_num)
    C.lpMeasure D.lpMeasure E.lpMeasure

/-- Triangle inequality for `Copula.wasserstein2Dist`. -/
theorem wasserstein2Dist_triangle :
    C.wasserstein2Dist E ≤ C.wasserstein2Dist D + D.wasserstein2Dist E := by
  rw [wasserstein2Dist_def, wasserstein2Dist_def, wasserstein2Dist_def,
    ← ENNReal.toReal_add (C.wasserstein2EDist_ne_top D) (D.wasserstein2EDist_ne_top E)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨C.wasserstein2EDist_ne_top D, D.wasserstein2EDist_ne_top E⟩)
    (C.wasserstein2EDist_triangle D E)

/-- Separation of copulas by `Copula.wasserstein2EDist`: `W₂_edist(C, D) = 0 ↔ C = D`. -/
theorem wasserstein2EDist_eq_zero_iff : C.wasserstein2EDist D = 0 ↔ C = D := by
  rw [wasserstein2EDist_def,
    TauCeti.wassersteinEDist_eq_zero_iff two_ne_zero ENNReal.ofNat_ne_top C.lpMeasure D.lpMeasure,
    lpMeasure_injective.eq_iff]

/-- Separation of copulas by `Copula.wasserstein2Dist`: `W₂(C, D) = 0 ↔ C = D`. -/
theorem wasserstein2Dist_eq_zero_iff : C.wasserstein2Dist D = 0 ↔ C = D := by
  rw [wasserstein2Dist_def, ENNReal.toReal_eq_zero_iff, or_iff_left (C.wasserstein2EDist_ne_top D),
    C.wasserstein2EDist_eq_zero_iff D]

/-- Separation of copulas by `Copula.wasserstein2Sq`: `W₂²(C, D) = 0 ↔ C = D`. -/
theorem wasserstein2Sq_eq_zero_iff : C.wasserstein2Sq D = 0 ↔ C = D := by
  rw [wasserstein2Sq_def, sq_eq_zero_iff, C.wasserstein2Dist_eq_zero_iff D]

end MetricAPI

/-! ### 2. Coupling Infimum, Random-Variable Bound, and Optimal Couplings -/

private lemma integrable_sq_cost_of_isCoupling {C D : Copula}
    {π : Measure ((ℝ × ℝ) × (ℝ × ℝ))} (hπ : TauCeti.IsCoupling π C.measure D.measure) :
    Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z.1.1 - z.2.1) ^ 2 + (z.1.2 - z.2.2) ^ 2) π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  refine Integrable.of_bound (by fun_prop) 2 ?_
  filter_upwards [hπ.measurePreserving_fst.quasiMeasurePreserving.ae C.ae_mem_Icc_measure,
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae D.ae_mem_Icc_measure] with z hz1 hz2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact sq_sub_add_sq_sub_le_two hz1 hz2

private lemma lintegral_toLp_sq_eq_ofReal_integral {C D : Copula}
    {π : Measure ((ℝ × ℝ) × (ℝ × ℝ))} (hπ : TauCeti.IsCoupling π C.measure D.measure) :
    ∫⁻ z, edist (WithLp.toLp 2 z.1) (WithLp.toLp 2 z.2) ^ (2 : ℝ) ∂π =
      ENNReal.ofReal (∫ z, ((z.1.1 - z.2.1) ^ 2 + (z.1.2 - z.2.2) ^ 2) ∂π) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_sq_cost_of_isCoupling hπ)
    (.of_forall fun _ ↦ by positivity)]
  exact lintegral_congr fun z ↦ edist_toLp_sq_eq z.1 z.2

/-- **Coupling upper bound**: for any coupling `π` of `C.measure` and `D.measure`, `W₂²(C, D)` is at
most the expected squared Euclidean distance under `π`. -/
theorem wasserstein2Sq_le_integral_of_isCoupling {C D : Copula}
    {π : Measure ((ℝ × ℝ) × (ℝ × ℝ))} (hπ : TauCeti.IsCoupling π C.measure D.measure) :
    C.wasserstein2Sq D ≤ ∫ z, ((z.1.1 - z.2.1) ^ 2 + (z.1.2 - z.2.2) ^ 2) ∂π := by
  have htoLp : Measurable (WithLp.toLp (p := 2) (V := ℝ × ℝ)) := WithLp.measurable_toLp 2 (ℝ × ℝ)
  have hcost : Measurable (fun z : WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ) ↦ edist z.1 z.2 ^ (2 : ℝ)) :=
    ENNReal.continuous_rpow_const.measurable.comp measurable_edist
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral (X := WithLp 2 (ℝ × ℝ)) (p := 2)
    measurable_edist two_ne_zero ENNReal.ofNat_ne_top (hπ.map htoLp htoLp)
  have hp2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [hp2, ← C.lpMeasure_def, ← D.lpMeasure_def, ← C.wasserstein2EDist_def D,
    ← C.ofReal_wasserstein2Sq D, lintegral_map hcost (htoLp.prodMap htoLp)] at hle
  simp only [Prod.map_fst, Prod.map_snd] at hle
  rw [lintegral_toLp_sq_eq_ofReal_integral hπ] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ by positivity)).mp hle

/-- **Random-variable upper bound**: for any probability space `(Ω, μ)` and measurable
`(U₁, V₁), (U₂, V₂)` with joint laws `C.measure` and `D.measure`,
`W₂²(C, D) ≤ ∫ ω, ((U₁ ω - U₂ ω)² + (V₁ ω - V₂ ω)²) ∂μ`. -/
theorem wasserstein2Sq_le_integral_rv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {C D : Copula} {U₁ V₁ U₂ V₂ : Ω → ℝ}
    (hU₁ : Measurable U₁) (hV₁ : Measurable V₁) (hU₂ : Measurable U₂) (hV₂ : Measurable V₂)
    (h₁ : μ.map (fun ω ↦ (U₁ ω, V₁ ω)) = C.measure)
    (h₂ : μ.map (fun ω ↦ (U₂ ω, V₂ ω)) = D.measure) :
    C.wasserstein2Sq D ≤ ∫ ω, ((U₁ ω - U₂ ω) ^ 2 + (V₁ ω - V₂ ω) ^ 2) ∂μ := by
  let Φ : Ω → (ℝ × ℝ) × (ℝ × ℝ) := fun ω ↦ ((U₁ ω, V₁ ω), (U₂ ω, V₂ ω))
  have hΦ : Measurable Φ := (hU₁.prodMk hV₁).prodMk (hU₂.prodMk hV₂)
  have hπ : TauCeti.IsCoupling (μ.map Φ) C.measure D.measure :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hΦ]; exact h₁,
     by rw [Measure.snd, Measure.map_map measurable_snd hΦ]; exact h₂⟩
  have hle := wasserstein2Sq_le_integral_of_isCoupling hπ
  rwa [integral_map hΦ.aemeasurable (by fun_prop)] at hle

/-- **Existence of an optimal coupling**: for any two bivariate copulas `C` and `D`, there exists a
coupling `π` of `C.measure` and `D.measure` attaining `W₂²(C, D)`. -/
theorem exists_optimal_coupling (C D : Copula) :
    ∃ π : Measure ((ℝ × ℝ) × (ℝ × ℝ)), TauCeti.IsCoupling π C.measure D.measure ∧
      C.wasserstein2Sq D = ∫ z, ((z.1.1 - z.2.1) ^ 2 + (z.1.2 - z.2.2) ^ 2) ∂π := by
  obtain ⟨π', hπ', hval⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (X := WithLp 2 (ℝ × ℝ)) two_ne_zero ENNReal.ofNat_ne_top C.lpMeasure D.lpMeasure
    ⟨C.lpMeasure.prod D.lpMeasure, TauCeti.isCoupling_prod C.lpMeasure D.lpMeasure⟩
  have hofLp : Measurable (WithLp.ofLp (p := 2) (V := ℝ × ℝ)) := WithLp.measurable_ofLp 2 (ℝ × ℝ)
  let π : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := π'.map (Prod.map WithLp.ofLp WithLp.ofLp)
  have hπ : TauCeti.IsCoupling π C.measure D.measure := by
    simpa only [Copula.map_ofLp_lpMeasure] using hπ'.map hofLp hofLp
  refine ⟨π, hπ, ?_⟩
  have hcost : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
      edist (WithLp.toLp 2 z.1) (WithLp.toLp 2 z.2) ^ (2 : ℝ)) :=
    ENNReal.continuous_rpow_const.measurable.comp
      (measurable_edist.comp ((WithLp.measurable_toLp 2 _).prodMap (WithLp.measurable_toLp 2 _)))
  have hlint : ∫⁻ z, edist (WithLp.toLp 2 z.1) (WithLp.toLp 2 z.2) ^ (2 : ℝ) ∂π =
      C.wasserstein2EDist D ^ (2 : ℝ) := by
    rw [lintegral_map hcost (hofLp.prodMap hofLp)]
    have hp2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    change ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂π' = _
    rw [← hp2, ← TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) two_ne_zero ENNReal.ofNat_ne_top
      measurable_edist.aemeasurable, hval, hp2, C.wasserstein2EDist_def D]
  rw [lintegral_toLp_sq_eq_ofReal_integral hπ, ← C.ofReal_wasserstein2Sq D] at hlint
  exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ by positivity)
    (C.wasserstein2Sq_nonneg D)).mp hlint).symm

/-- **Exact coupling-infimum characterization**: `W₂²(C, D)` equals the infimum of the quadratic
Euclidean transport cost over all couplings of `C.measure` and `D.measure`. -/
theorem wasserstein2Sq_eq_sInf_coupling (C D : Copula) :
    C.wasserstein2Sq D =
      sInf {c : ℝ | ∃ π : Measure ((ℝ × ℝ) × (ℝ × ℝ)),
        TauCeti.IsCoupling π C.measure D.measure ∧
        c = ∫ z, ((z.1.1 - z.2.1) ^ 2 + (z.1.2 - z.2.2) ^ 2) ∂π} := by
  obtain ⟨π₀, hπ₀, hopt⟩ := C.exists_optimal_coupling D
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨C.wasserstein2Sq D, π₀, hπ₀, hopt⟩ ?_
    rintro c ⟨π, hπ, rfl⟩; exact wasserstein2Sq_le_integral_of_isCoupling hπ
  · exact csInf_le ⟨C.wasserstein2Sq D, fun c ⟨π, hπ, hc⟩ ↦ hc ▸
      wasserstein2Sq_le_integral_of_isCoupling hπ⟩ ⟨π₀, hπ₀, hopt⟩

/-! ### 3. Vertical Reflection, Coordinate Swap, Symmetries, and `W₂²(M, W) = 1 / 3` -/

/-- The **vertical reflection** `C.reflectSnd` of a bivariate copula `C`, defined by
`(u, v) ↦ u - C(u, 1 - v)`, corresponding to replacing `(U, V)` by `(U, 1 - V)`. -/
def reflectSnd (C : Copula) : Copula where
  toFun u v := (u : ℝ) - C u (unitInterval.symm v)
  zero_right' u := by simp
  zero_left' v := by simp
  one_right' u := by simp
  one_left' v := by simp [unitInterval.coe_symm_eq]
  rectVol_nonneg' _ _ _ _ hu hv := by
    have h := C.rectVol_nonneg hu (unitInterval.symm_le_symm.mpr hv)
    rw [rectVol_def] at h; linarith

@[simp, grind =]
theorem reflectSnd_apply (C : Copula) (u v : unitInterval) :
    C.reflectSnd u v = (u : ℝ) - C u (unitInterval.symm v) := by
  rw [← Copula.toFun_eq_coe]; rfl

@[simp] theorem reflectSnd_reflectSnd (C : Copula) : C.reflectSnd.reflectSnd = C := by
  ext u v; simp only [reflectSnd_apply, unitInterval.symm_symm]; ring

@[simp] theorem reflectSnd_indep : Copula.indep.reflectSnd = Copula.indep := by
  ext u v; simp only [reflectSnd_apply, indep_apply, unitInterval.coe_symm_eq]; ring

@[simp] theorem reflectSnd_frechetUpper : Copula.frechetUpper.reflectSnd = Copula.frechetLower := by
  ext u v
  simp only [reflectSnd_apply, frechetUpper_apply, frechetLower_apply, unitInterval.coe_symm_eq]
  rcases le_total (u : ℝ) (1 - v) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

@[simp] theorem reflectSnd_frechetLower : Copula.frechetLower.reflectSnd = Copula.frechetUpper := by
  rw [← reflectSnd_frechetUpper, reflectSnd_reflectSnd]

private lemma projIcc_one_sub (y : ℝ) :
    Set.projIcc (0 : ℝ) 1 zero_le_one (1 - y) =
      unitInterval.symm (Set.projIcc (0 : ℝ) 1 zero_le_one y) := by
  ext; simp only [unitInterval.coe_symm_eq, Set.coe_projIcc]
  rcases le_total y 0 with hy0 | hy0 <;> rcases le_total y 1 with hy1 | hy1 <;> grind

/-- The canonical measure of `C.reflectSnd` is the pushforward of `C.measure` under
`(u, v) ↦ (u, 1 - v)`. -/
theorem measure_reflectSnd (C : Copula) :
    C.reflectSnd.measure = C.measure.map fun p : ℝ × ℝ ↦ (p.1, 1 - p.2) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2)) :=
    measurable_fst.prodMk (measurable_const.sub measurable_snd)
  symm; rw [eq_measure_iff_jointCdf]; intro x y
  rw [jointCdf_def, map_measureReal_apply hmeas (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2)) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) =
      Set.Iic x ×ˢ Set.Ici (1 - y) := by
    ext ⟨u, v⟩; simp only [mem_preimage, mem_prod, mem_Iic, mem_Ici]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
  have hsing : ∀ᵐ p ∂C.measure, p.2 ≠ 1 - y := by
    rw [ae_iff]; simp only [not_not]
    change C.measure (Prod.snd ⁻¹' {1 - y}) = 0
    rw [← Measure.snd_apply (measurableSet_singleton _), C.snd_measure]
    exact measure_singleton (1 - y)
  have hae : (Set.Iic x ×ˢ Set.Ici (1 - y) : Set (ℝ × ℝ)) =ᵐ[C.measure]
      Set.Iic x ×ˢ Set.Ioi (1 - y) := by
    filter_upwards [hsing] with p hp
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hp.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩⟩
  have hunion := measureReal_union (μ := C.measure)
    (s₁ := Set.Iic x ×ˢ Set.Iic (1 - y)) (s₂ := Set.Iic x ×ˢ Set.Ioi (1 - y))
    (disjoint_left.mpr fun _ h1 h2 ↦ h2.2.not_ge h1.2) (measurableSet_Iic.prod measurableSet_Ioi)
  rw [← Set.prod_union, Iic_union_Ioi] at hunion
  have hfst : C.measure.real (Set.Iic x ×ˢ (Set.univ : Set ℝ)) =
      (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) := by
    rw [Set.prod_univ, ← map_measureReal_apply measurable_fst measurableSet_Iic,
      ← Measure.fst, C.fst_measure, measureReal_Iic_unitUniformMeasure, Set.coe_projIcc, min_comm]
  rw [hpre, measureReal_congr hae]
  have hle : C.measure.real (Set.Iic x ×ˢ Set.Ioi (1 - y)) =
      (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) - C.cdf x (1 - y) := by
    rw [← C.jointCdf_measure x (1 - y), jointCdf_def]; linarith
  rw [hle, Copula.cdf_def C.reflectSnd, reflectSnd_apply, Copula.cdf_def C, projIcc_one_sub]

/-- The canonical measure of `C.swap` is the pushforward of `C.measure` under `Prod.swap`. -/
theorem measure_swap (C : Copula) : C.swap.measure = C.measure.map Prod.swap := by
  symm; rw [eq_measure_iff_jointCdf]; intro x y
  rw [jointCdf_def,
    map_measureReal_apply measurable_swap (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : Prod.swap ⁻¹' (Set.Iic x ×ˢ Set.Iic y) = Set.Iic y ×ˢ Set.Iic x := by
    ext ⟨u, v⟩; simp [and_comm]
  rw [hpre, ← jointCdf_def, C.jointCdf_measure, Copula.cdf_def, Copula.cdf_def, swap_apply]

private lemma wasserstein2EDist_map_involutive {F : Copula → Copula} {T : ℝ × ℝ → ℝ × ℝ}
    (hT_meas : Measurable T) (hT_inv : Function.Involutive T)
    (hT_iso : ∀ p q : ℝ × ℝ,
      ((T p).1 - (T q).1) ^ 2 + ((T p).2 - (T q).2) ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)
    (hF_meas : ∀ C : Copula, (F C).measure = C.measure.map T) (C D : Copula) :
    (F C).wasserstein2EDist (F D) = C.wasserstein2EDist D := by
  let TLp : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) := fun w ↦ WithLp.toLp 2 (T (WithLp.ofLp w))
  have hTLp_meas : Measurable TLp :=
    (WithLp.measurable_toLp 2 (ℝ × ℝ)).comp (hT_meas.comp (WithLp.measurable_ofLp 2 (ℝ × ℝ)))
  have hTLp_inv : Function.Involutive TLp := fun w ↦ by
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective; simpa [TLp] using hT_inv (WithLp.ofLp w)
  have hEmb : MeasurableEmbedding TLp :=
    (MeasurableEquiv.mk hTLp_inv.toPerm hTLp_meas hTLp_meas).measurableEmbedding
  have hIso : Isometry TLp := fun w₁ w₂ ↦ by
    refine (ENNReal.rpow_left_injective (show (2 : ℝ) ≠ 0 by norm_num)) ?_
    dsimp only; rw [edist_lp_sq_eq, edist_lp_sq_eq]
    simpa only [TLp, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_fst, WithLp.ofLp_snd] using
      congrArg ENNReal.ofReal (hT_iso (WithLp.ofLp w₁) (WithLp.ofLp w₂))
  have hlp (E : Copula) : (F E).lpMeasure = E.lpMeasure.map TLp := by
    rw [lpMeasure_def, hF_meas E, lpMeasure_def,
      Measure.map_map (WithLp.measurable_toLp 2 (ℝ × ℝ)) hT_meas,
      Measure.map_map hTLp_meas (WithLp.measurable_toLp 2 (ℝ × ℝ))]; rfl
  rw [wasserstein2EDist_def, wasserstein2EDist_def, hlp C, hlp D]
  exact TauCeti.wassersteinEDist_map_eq hEmb hIso C.lpMeasure D.lpMeasure

/-- Vertical reflection is an isometry for `Copula.wasserstein2EDist`. -/
@[simp]
theorem wasserstein2EDist_reflectSnd (C D : Copula) :
    C.reflectSnd.wasserstein2EDist D.reflectSnd = C.wasserstein2EDist D :=
  wasserstein2EDist_map_involutive (T := fun p : ℝ × ℝ ↦ (p.1, 1 - p.2))
    (measurable_fst.prodMk (measurable_const.sub measurable_snd))
    (fun p ↦ by ext <;> simp) (fun _ _ ↦ by ring) measure_reflectSnd C D

@[simp] theorem wasserstein2Dist_reflectSnd (C D : Copula) :
    C.reflectSnd.wasserstein2Dist D.reflectSnd = C.wasserstein2Dist D := by
  rw [wasserstein2Dist_def, wasserstein2Dist_def, wasserstein2EDist_reflectSnd]

@[simp] theorem wasserstein2Sq_reflectSnd (C D : Copula) :
    C.reflectSnd.wasserstein2Sq D.reflectSnd = C.wasserstein2Sq D := by
  rw [wasserstein2Sq_def, wasserstein2Sq_def, wasserstein2Dist_reflectSnd]

/-- Coordinate transposition is an isometry for `Copula.wasserstein2EDist`. -/
@[simp]
theorem wasserstein2EDist_swap (C D : Copula) :
    C.swap.wasserstein2EDist D.swap = C.wasserstein2EDist D :=
  wasserstein2EDist_map_involutive (T := Prod.swap) measurable_swap Prod.swap_swap
    (fun _ _ ↦ by simp [add_comm]) measure_swap C D

@[simp] theorem wasserstein2Dist_swap (C D : Copula) :
    C.swap.wasserstein2Dist D.swap = C.wasserstein2Dist D := by
  rw [wasserstein2Dist_def, wasserstein2Dist_def, wasserstein2EDist_swap]

@[simp] theorem wasserstein2Sq_swap (C D : Copula) :
    C.swap.wasserstein2Sq D.swap = C.wasserstein2Sq D := by
  rw [wasserstein2Sq_def, wasserstein2Sq_def, wasserstein2Dist_swap]

/-- The lower and upper Fréchet–Hoeffding copulas lie at equal quadratic Wasserstein distance from
the independence copula. -/
theorem wasserstein2Sq_frechetLower_indep :
    Copula.frechetLower.wasserstein2Sq Copula.indep =
      Copula.frechetUpper.wasserstein2Sq Copula.indep := by
  calc Copula.frechetLower.wasserstein2Sq Copula.indep
      = Copula.frechetUpper.reflectSnd.wasserstein2Sq Copula.indep.reflectSnd := by
        rw [reflectSnd_frechetUpper, reflectSnd_indep]
    _ = Copula.frechetUpper.wasserstein2Sq Copula.indep := wasserstein2Sq_reflectSnd _ _

private lemma integral_two_sq_sub_two_unitUniform :
    ∫ u : ℝ, (2 * u ^ 2 - 2 * u) ∂unitUniformMeasure = -1 / 3 := by
  rw [integral_unitUniformMeasure,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id]
  norm_num

/-- **Exact quadratic Wasserstein distance between `M` and `W`**:
`W₂²(frechetUpper, frechetLower) = 1 / 3`. Every coupling of `M` and `W` has identical quadratic
cost `1 / 3` because the cross term cancels along the diagonal and anti-diagonal. -/
theorem wasserstein2Sq_frechetUpper_frechetLower :
    Copula.frechetUpper.wasserstein2Sq Copula.frechetLower = 1 / 3 := by
  obtain ⟨π, hπ, hopt⟩ := Copula.frechetUpper.exists_optimal_coupling Copula.frechetLower
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have haeM : ∀ᵐ p ∂Copula.frechetUpper.measure, p.2 = p.1 := by
    rw [measure_frechetUpper]
    exact (ae_map_iff (measurable_id.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_snd measurable_fst)).mpr (.of_forall fun _ ↦ rfl)
  have haeW : ∀ᵐ q ∂Copula.frechetLower.measure, q.2 = 1 - q.1 := by
    rw [measure_frechetLower]
    exact (ae_map_iff (measurable_id.prodMk (measurable_const.sub measurable_id)).aemeasurable
      (measurableSet_eq_fun measurable_snd (measurable_const.sub measurable_fst))).mpr
      (.of_forall fun _ ↦ rfl)
  have hae_cost : (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z.1.1 - z.2.1) ^ 2 + (z.1.2 - z.2.2) ^ 2) =ᵐ[π]
      fun z ↦ ((2 * z.1.1 ^ 2 - 2 * z.1.1) + (2 * z.2.1 ^ 2 - 2 * z.2.1)) + 1 := by
    filter_upwards [hπ.measurePreserving_fst.quasiMeasurePreserving.ae haeM,
      hπ.measurePreserving_snd.quasiMeasurePreserving.ae haeW] with z hM hW
    rw [hM, hW]; ring
  have hint_coord {g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hg : Measurable g)
      (hmap : π.map g = unitUniformMeasure) :
      Integrable (fun z ↦ 2 * g z ^ 2 - 2 * g z) π ∧
        ∫ z, (2 * g z ^ 2 - 2 * g z) ∂π = -1 / 3 := by
    have hae_g : ∀ᵐ z ∂π, g z ∈ Set.Icc (0 : ℝ) 1 :=
      (ae_map_iff hg.aemeasurable measurableSet_Icc).mp (hmap ▸ ae_mem_Icc_unitUniformMeasure)
    refine ⟨Integrable.of_bound (by fun_prop) 4 ?_, ?_⟩
    · filter_upwards [hae_g] with z hz
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
    · have hm := integral_map (μ := π) hg.aemeasurable
        (f := fun u : ℝ ↦ 2 * u ^ 2 - 2 * u) (by fun_prop)
      rw [hmap] at hm; exact hm.symm.trans integral_two_sq_sub_two_unitUniform
  have hfst_law : π.map (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1.1) = unitUniformMeasure := by
    change π.map (Prod.fst ∘ Prod.fst) = unitUniformMeasure
    rw [← Measure.map_map measurable_fst measurable_fst,
      show π.map Prod.fst = π.fst from rfl, hπ.fst_eq]; exact Copula.fst_measure _
  have hsnd_law : π.map (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.1) = unitUniformMeasure := by
    change π.map (Prod.fst ∘ Prod.snd) = unitUniformMeasure
    rw [← Measure.map_map measurable_fst measurable_snd,
      show π.map Prod.snd = π.snd from rfl, hπ.snd_eq]; exact Copula.fst_measure _
  obtain ⟨hint1, hI1⟩ := hint_coord (g := fun z ↦ z.1.1) (by fun_prop) hfst_law
  obtain ⟨hint2, hI2⟩ := hint_coord (g := fun z ↦ z.2.1) (by fun_prop) hsnd_law
  have hint12 : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (2 * z.1.1 ^ 2 - 2 * z.1.1) + (2 * z.2.1 ^ 2 - 2 * z.2.1)) π := hint1.add hint2
  rw [hopt, integral_congr_ae hae_cost, integral_add hint12 (integrable_const (1 : ℝ)),
    integral_add hint1 hint2, hI1, hI2, integral_const, probReal_univ, smul_eq_mul]
  norm_num

/-- Non-vacuity witness: `W₂²(frechetUpper, frechetLower) > 0`. -/
theorem wasserstein2Sq_frechetUpper_frechetLower_pos :
    0 < Copula.frechetUpper.wasserstein2Sq Copula.frechetLower := by
  rw [wasserstein2Sq_frechetUpper_frechetLower]; norm_num

end Copula

/-! ### 4. Comonotonicity, Countermonotonicity, and Sklar Copula Characterizations -/

/-- A probability law `π` on `ℝ × ℝ` is **comonotone** if it is the pushforward of a real
probability measure `η` along a pair `(f, g)` of monotone nondecreasing functions `ℝ → ℝ`. -/
def IsComonotoneLaw (π : Measure (ℝ × ℝ)) : Prop :=
  ∃ (η : Measure ℝ) (_ : IsProbabilityMeasure η) (f g : ℝ → ℝ),
    Monotone f ∧ Monotone g ∧ π = η.map fun z ↦ (f z, g z)

theorem isComonotoneLaw_def {π : Measure (ℝ × ℝ)} :
    IsComonotoneLaw π ↔ ∃ (η : Measure ℝ) (_ : IsProbabilityMeasure η) (f g : ℝ → ℝ),
      Monotone f ∧ Monotone g ∧ π = η.map fun z ↦ (f z, g z) := Iff.rfl

@[simp, grind =]
theorem isComonotoneLaw_iff {π : Measure (ℝ × ℝ)} :
    IsComonotoneLaw π ↔ ∃ η : Measure ℝ, IsProbabilityMeasure η ∧
      ∃ f g : ℝ → ℝ, Monotone f ∧ Monotone g ∧ π = η.map fun z ↦ (f z, g z) := by
  simp only [isComonotoneLaw_def, exists_prop]

/-- A probability law `π` on `ℝ × ℝ` is **countermonotone** if it is the pushforward of a real
probability measure `η` along a pair `(f, g)` where `f` is nondecreasing and `g` is
nonincreasing. -/
def IsCountermonotoneLaw (π : Measure (ℝ × ℝ)) : Prop :=
  ∃ (η : Measure ℝ) (_ : IsProbabilityMeasure η) (f g : ℝ → ℝ),
    Monotone f ∧ Antitone g ∧ π = η.map fun z ↦ (f z, g z)

theorem isCountermonotoneLaw_def {π : Measure (ℝ × ℝ)} :
    IsCountermonotoneLaw π ↔ ∃ (η : Measure ℝ) (_ : IsProbabilityMeasure η) (f g : ℝ → ℝ),
      Monotone f ∧ Antitone g ∧ π = η.map fun z ↦ (f z, g z) := Iff.rfl

@[simp, grind =]
theorem isCountermonotoneLaw_iff {π : Measure (ℝ × ℝ)} :
    IsCountermonotoneLaw π ↔ ∃ η : Measure ℝ, IsProbabilityMeasure η ∧
      ∃ f g : ℝ → ℝ, Monotone f ∧ Antitone g ∧ π = η.map fun z ↦ (f z, g z) := by
  simp only [isCountermonotoneLaw_def, exists_prop]

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

/-- Two real random variables `X, Y : Ω → ℝ` under `μ` are **comonotone** if their joint law
`μ.map (fun ω ↦ (X ω, Y ω))` is comonotone (`IsComonotoneLaw`). -/
def IsComonotone (μ : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  IsComonotoneLaw (μ.map fun ω ↦ (X ω, Y ω))

theorem isComonotone_def :
    IsComonotone μ X Y ↔ IsComonotoneLaw (μ.map fun ω ↦ (X ω, Y ω)) := Iff.rfl

@[simp, grind =]
theorem isComonotone_iff :
    IsComonotone μ X Y ↔ ∃ η : Measure ℝ, IsProbabilityMeasure η ∧
      ∃ f g : ℝ → ℝ, Monotone f ∧ Monotone g ∧
        μ.map (fun ω ↦ (X ω, Y ω)) = η.map fun z ↦ (f z, g z) :=
  isComonotoneLaw_iff

/-- Two real random variables `X, Y : Ω → ℝ` under `μ` are **countermonotone** if their joint law
`μ.map (fun ω ↦ (X ω, Y ω))` is countermonotone (`IsCountermonotoneLaw`). -/
def IsCountermonotone (μ : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  IsCountermonotoneLaw (μ.map fun ω ↦ (X ω, Y ω))

theorem isCountermonotone_def :
    IsCountermonotone μ X Y ↔ IsCountermonotoneLaw (μ.map fun ω ↦ (X ω, Y ω)) := Iff.rfl

@[simp, grind =]
theorem isCountermonotone_iff :
    IsCountermonotone μ X Y ↔ ∃ η : Measure ℝ, IsProbabilityMeasure η ∧
      ∃ f g : ℝ → ℝ, Monotone f ∧ Antitone g ∧
        μ.map (fun ω ↦ (X ω, Y ω)) = η.map fun z ↦ (f z, g z) :=
  isCountermonotoneLaw_iff

/-- Any realization `(X, Y) =ᵈ (f(Z), g(Z))` on an arbitrary probability space `(Ω', ν)` with
measurable `Z` and nondecreasing `f, g` implies `IsComonotone μ X Y`. -/
theorem isComonotone_of_law_eq {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {Z : Ω' → ℝ} (hZ : Measurable Z) {f g : ℝ → ℝ}
    (hf : Monotone f) (hg : Monotone g)
    (heq : μ.map (fun ω ↦ (X ω, Y ω)) = ν.map fun ω' ↦ (f (Z ω'), g (Z ω'))) :
    IsComonotone μ X Y := by
  refine ⟨ν.map Z, inferInstance, f, g, hf, hg, ?_⟩
  rw [Measure.map_map (hf.measurable.prodMk hg.measurable) hZ]; exact heq

/-- Any realization `(X, Y) =ᵈ (f(Z), g(Z))` on an arbitrary probability space `(Ω', ν)` with
measurable `Z`, nondecreasing `f`, and nonincreasing `g` implies `IsCountermonotone μ X Y`. -/
theorem isCountermonotone_of_law_eq {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {Z : Ω' → ℝ} (hZ : Measurable Z) {f g : ℝ → ℝ}
    (hf : Monotone f) (hg : Antitone g)
    (heq : μ.map (fun ω ↦ (X ω, Y ω)) = ν.map fun ω' ↦ (f (Z ω'), g (Z ω'))) :
    IsCountermonotone μ X Y := by
  refine ⟨ν.map Z, inferInstance, f, g, hf, hg, ?_⟩
  rw [Measure.map_map (hf.measurable.prodMk hg.measurable) hZ]; exact heq

/-- Equivalence of `IsComonotone` with the existence of a probability space `(Ω', ν)`, a measurable
real random variable `Z`, and nondecreasing functions `f, g` with `(X, Y) =ᵈ (f(Z), g(Z))`. -/
theorem isComonotone_iff_exists_rv :
    IsComonotone μ X Y ↔
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (ν : Measure Ω') (_ : IsProbabilityMeasure ν)
        (Z : Ω' → ℝ) (f g : ℝ → ℝ), Measurable Z ∧ Monotone f ∧ Monotone g ∧
        μ.map (fun ω ↦ (X ω, Y ω)) = ν.map fun ω' ↦ (f (Z ω'), g (Z ω')) :=
  ⟨fun ⟨η, hη, f, g, hf, hg, heq⟩ ↦ ⟨ℝ, inferInstance, η, hη, id, f, g, measurable_id, hf, hg, heq⟩,
   fun ⟨_, _, _, _, _, _, _, hZ, hf, hg, heq⟩ ↦ isComonotone_of_law_eq hZ hf hg heq⟩

/-- Equivalence of `IsCountermonotone` with the existence of a probability space `(Ω', ν)`, a
measurable real random variable `Z`, a nondecreasing `f`, and a nonincreasing `g` with
`(X, Y) =ᵈ (f(Z), g(Z))`. -/
theorem isCountermonotone_iff_exists_rv :
    IsCountermonotone μ X Y ↔
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (ν : Measure Ω') (_ : IsProbabilityMeasure ν)
        (Z : Ω' → ℝ) (f g : ℝ → ℝ), Measurable Z ∧ Monotone f ∧ Antitone g ∧
        μ.map (fun ω ↦ (X ω, Y ω)) = ν.map fun ω' ↦ (f (Z ω'), g (Z ω')) :=
  ⟨fun ⟨η, hη, f, g, hf, hg, heq⟩ ↦ ⟨ℝ, inferInstance, η, hη, id, f, g, measurable_id, hf, hg, heq⟩,
   fun ⟨_, _, _, _, _, _, _, hZ, hf, hg, heq⟩ ↦ isCountermonotone_of_law_eq hZ hf hg heq⟩

private lemma fst_map_prodMk_eq (hX : Measurable X) (hY : Measurable Y) :
    (μ.map fun ω ↦ (X ω, Y ω)).fst = μ.map X := by
  rw [Measure.fst, Measure.map_map measurable_fst (hX.prodMk hY)]; rfl

private lemma snd_map_prodMk_eq (hX : Measurable X) (hY : Measurable Y) :
    (μ.map fun ω ↦ (X ω, Y ω)).snd = μ.map Y := by
  rw [Measure.snd, Measure.map_map measurable_snd (hX.prodMk hY)]; rfl

private lemma nullSingletonClass_fst_map_prodMk (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (μ.map X)] :
    NullSingletonClass (μ.map fun ω ↦ (X ω, Y ω)).fst := by
  rw [fst_map_prodMk_eq hX hY]; infer_instance

private lemma nullSingletonClass_snd_map_prodMk (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (μ.map Y)] :
    NullSingletonClass (μ.map fun ω ↦ (X ω, Y ω)).snd := by
  rw [snd_map_prodMk_eq hX hY]; infer_instance

end RandomVariables

/-- A probability measure on `ℝ` with a continuous CDF has null singletons
(`NullSingletonClass`). -/
theorem nullSingletonClass_of_continuous_cdf {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : Continuous (cdf ν)) : NullSingletonClass ν :=
  ⟨fun x ↦ (Measure.continuousAt_cdf_iff ν x).mp h.continuousAt⟩

/-- Continuity of the CDF of a real probability measure is equivalent to every singleton having
measure zero. -/
theorem continuous_cdf_iff_forall_singleton_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Continuous (cdf ν) ↔ ∀ x : ℝ, ν {x} = 0 := by
  rw [continuous_iff_continuousAt]
  exact forall_congr' fun x ↦ Measure.continuousAt_cdf_iff ν x

private def logistic (z : ℝ) : ℝ := (1 + Real.exp (-z))⁻¹

private def logitLaw : Measure ℝ :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).map fun t : ℝ ↦ Real.log (t / (1 - t))

private lemma isProbabilityMeasure_logitLaw : IsProbabilityMeasure logitLaw := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  rw [logitLaw]; infer_instance

private lemma logistic_mem_Ioo (z : ℝ) : logistic z ∈ Set.Ioo (0 : ℝ) 1 := by
  have hexp : 0 < Real.exp (-z) := Real.exp_pos (-z)
  refine ⟨inv_pos.mpr (by linarith), ?_⟩
  rw [logistic, inv_lt_one_iff₀]; right; linarith

private lemma monotone_logistic : Monotone logistic := fun _ z₂ h12 ↦
  inv_anti₀ (by linarith [Real.exp_pos (-z₂)])
    (add_le_add_right (Real.exp_le_exp.mpr (neg_le_neg h12)) 1)

private lemma map_logistic_logitLaw :
    logitLaw.map logistic = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [logitLaw, Measure.map_map monotone_logistic.measurable (by fun_prop)]
  have hae : (logistic ∘ fun t : ℝ ↦ Real.log (t / (1 - t))) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)] id := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hpos : 0 < t / (1 - t) := div_pos ht.1 (sub_pos.mpr ht.2)
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    simp only [Function.comp_apply, id_eq, logistic, Real.exp_neg, Real.exp_log hpos]
    field_simp; ring
  rw [Measure.map_congr hae, Measure.map_id]

private lemma jointCdf_marginals_map_prodMk (η : Measure ℝ) [IsProbabilityMeasure η] {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (x y : ℝ) :
    jointCdf (η.map fun z ↦ (f z, g z)) x y = η.real ({z | f z ≤ x} ∩ {z | g z ≤ y}) ∧
      cdf (η.map fun z ↦ (f z, g z)).fst x = η.real {z | f z ≤ x} ∧
      cdf (η.map fun z ↦ (f z, g z)).snd y = η.real {z | g z ≤ y} :=
  ⟨by rw [jointCdf_def, map_measureReal_apply (hf.prodMk hg)
        (measurableSet_Iic.prod measurableSet_Iic)]; rfl,
   by rw [fst_map_prodMk_eq hf hg, cdf_eq_real, map_measureReal_apply hf measurableSet_Iic]; rfl,
   by rw [snd_map_prodMk_eq hf hg, cdf_eq_real, map_measureReal_apply hg measurableSet_Iic]; rfl⟩

/-- Every comonotone bivariate law satisfies the Fréchet–Hoeffding upper-bound CDF identity
`jointCdf π x y = min (cdf π.fst x) (cdf π.snd y)`. -/
theorem IsComonotoneLaw.jointCdf_eq {π : Measure (ℝ × ℝ)} (h : IsComonotoneLaw π) (x y : ℝ) :
    jointCdf π x y = min (cdf π.fst x) (cdf π.snd y) := by
  rcases h with ⟨η, _, f, g, hf, hg, rfl⟩
  obtain ⟨hjoint, hcdfA, hcdfB⟩ := jointCdf_marginals_map_prodMk η hf.measurable hg.measurable x y
  let A : Set ℝ := {z | f z ≤ x}
  let B : Set ℝ := {z | g z ≤ y}
  have hnest : A ⊆ B ∨ B ⊆ A := by
    by_contra hnot
    rw [not_or, Set.not_subset, Set.not_subset] at hnot
    obtain ⟨⟨a, haA, haB⟩, ⟨b, hbB, hbA⟩⟩ := hnot
    rcases le_total a b with hab | hba
    · exact haB ((hg hab).trans hbB)
    · exact hbA ((hf hba).trans haA)
  rw [hjoint, hcdfA, hcdfB]
  rcases hnest with hAB | hBA
  · rw [Set.inter_eq_left.mpr hAB, min_eq_left (measureReal_mono hAB)]
  · rw [Set.inter_eq_right.mpr hBA, min_eq_right (measureReal_mono hBA)]

/-- Every countermonotone bivariate law satisfies the Fréchet–Hoeffding lower-bound CDF identity
`jointCdf π x y = max (cdf π.fst x + cdf π.snd y - 1) 0`. -/
theorem IsCountermonotoneLaw.jointCdf_eq {π : Measure (ℝ × ℝ)} (h : IsCountermonotoneLaw π)
    (x y : ℝ) : jointCdf π x y = max (cdf π.fst x + cdf π.snd y - 1) 0 := by
  rcases h with ⟨η, _, f, g, hf, hg, rfl⟩
  obtain ⟨hjoint, hcdfA, hcdfB⟩ := jointCdf_marginals_map_prodMk η hf.measurable hg.measurable x y
  let A : Set ℝ := {z | f z ≤ x}
  let B : Set ℝ := {z | g z ≤ y}
  have hB_meas : MeasurableSet B := measurableSet_le hg.measurable measurable_const
  have hcases : A ∪ B = Set.univ ∨ A ∩ B = ∅ := by
    by_cases huniv : A ∪ B = Set.univ
    · exact Or.inl huniv
    · right
      obtain ⟨z₀, hz₀⟩ := Set.nonempty_compl.mpr huniv
      rw [mem_compl_iff, mem_union, not_or] at hz₀
      refine Set.eq_empty_of_forall_notMem fun z ⟨hzA, hzB⟩ ↦ ?_
      rcases le_total z z₀ with hle | hge
      · exact hz₀.2 ((hg hle).trans hzB)
      · exact hz₀.1 ((hf hge).trans hzA)
  rw [hjoint, hcdfA, hcdfB]
  rcases hcases with huniv | hemp
  · have hu := measureReal_union_add_inter (μ := η) (s := A) hB_meas
    rw [huniv, probReal_univ] at hu
    have hnonneg : 0 ≤ η.real (A ∩ B) := measureReal_nonneg
    rw [max_eq_left (by linarith)]; linarith
  · have hu := measureReal_union (μ := η) (Set.disjoint_iff_inter_eq_empty.mpr hemp) hB_meas
    have hle1 : η.real (A ∪ B) ≤ 1 := measureReal_le_one
    rw [hemp, measureReal_empty, max_eq_right (by linarith)]

/-- Every monotone quantile coupling `μ.quantileCoupling ν` is a comonotone law. -/
theorem isComonotoneLaw_quantileCoupling (μ ν : Measure ℝ) :
    IsComonotoneLaw (μ.quantileCoupling ν) := by
  refine ⟨logitLaw, isProbabilityMeasure_logitLaw,
    fun z ↦ μ.quantile (logistic z), fun z ↦ ν.quantile (logistic z),
    fun a b hab ↦ μ.monotoneOn_quantile (logistic_mem_Ioo a) (logistic_mem_Ioo b)
      (monotone_logistic hab),
    fun a b hab ↦ ν.monotoneOn_quantile (logistic_mem_Ioo a) (logistic_mem_Ioo b)
      (monotone_logistic hab), ?_⟩
  rw [Measure.quantileCoupling_def, ← map_logistic_logitLaw,
    Measure.map_map (by fun_prop) monotone_logistic.measurable]; rfl

/-- Every antithetic quantile coupling `μ.antitheticCoupling ν` is a countermonotone law. -/
theorem isCountermonotoneLaw_antitheticCoupling (μ ν : Measure ℝ) :
    IsCountermonotoneLaw (μ.antitheticCoupling ν) := by
  have h1sub : ∀ z : ℝ, 1 - logistic z ∈ Set.Ioo (0 : ℝ) 1 := fun z ↦
    ⟨sub_pos.mpr (logistic_mem_Ioo z).2, sub_lt_self 1 (logistic_mem_Ioo z).1⟩
  refine ⟨logitLaw, isProbabilityMeasure_logitLaw,
    fun z ↦ μ.quantile (logistic z), fun z ↦ ν.quantile (1 - logistic z),
    fun a b hab ↦ μ.monotoneOn_quantile (logistic_mem_Ioo a) (logistic_mem_Ioo b)
      (monotone_logistic hab),
    fun a b hab ↦ ν.monotoneOn_quantile (h1sub b) (h1sub a)
      (sub_le_sub_left (monotone_logistic hab) 1), ?_⟩
  rw [Measure.antitheticCoupling_def, ← map_logistic_logitLaw,
    Measure.map_map (by fun_prop) monotone_logistic.measurable]; rfl

section AtomlessLaws

variable (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
  [NullSingletonClass π.fst] [NullSingletonClass π.snd]

/-- A probability law `π` on `ℝ × ℝ` with atomless marginals is a product law iff its Sklar copula
is `Copula.indep`. -/
theorem eq_prod_fst_snd_iff_sklarCopula_eq_indep :
    π = π.fst.prod π.snd ↔ sklarCopula π = Copula.indep := by
  refine ⟨fun h ↦ (eq_sklarCopula_of_jointCdf_eq π fun x y ↦ ?_).symm,
    fun h ↦ eq_of_jointCdf_eq fun x y ↦ ?_⟩
  · rw [Copula.indep_apply, coe_cdfUnit, coe_cdfUnit, ← jointCdf_prod, ← h]
  · rw [jointCdf_eq_sklarCopula π x y, h, Copula.indep_apply, coe_cdfUnit, coe_cdfUnit,
      jointCdf_prod]

private lemma eq_quantileCoupling_of_sklarCopula_eq_frechetUpper
    (h : sklarCopula π = Copula.frechetUpper) : π = π.fst.quantileCoupling π.snd :=
  eq_of_jointCdf_eq fun x y ↦ by
    rw [jointCdf_eq_sklarCopula π x y, h, Copula.frechetUpper_apply, coe_cdfUnit, coe_cdfUnit,
      jointCdf_quantileCoupling]

private lemma eq_antitheticCoupling_of_sklarCopula_eq_frechetLower
    (h : sklarCopula π = Copula.frechetLower) : π = π.fst.antitheticCoupling π.snd :=
  eq_of_jointCdf_eq fun x y ↦ by
    rw [jointCdf_eq_sklarCopula π x y, h, Copula.frechetLower_apply, coe_cdfUnit, coe_cdfUnit,
      jointCdf_antitheticCoupling]

/-- A probability law `π` on `ℝ × ℝ` with atomless marginals is comonotone iff its Sklar copula
is `Copula.frechetUpper`. -/
theorem isComonotoneLaw_iff_sklarCopula_eq_frechetUpper :
    IsComonotoneLaw π ↔ sklarCopula π = Copula.frechetUpper :=
  ⟨fun h ↦ (eq_sklarCopula_of_jointCdf_eq π fun x y ↦ by
      rw [h.jointCdf_eq x y, Copula.frechetUpper_apply, coe_cdfUnit, coe_cdfUnit]).symm,
   fun h ↦ eq_quantileCoupling_of_sklarCopula_eq_frechetUpper π h ▸
      isComonotoneLaw_quantileCoupling π.fst π.snd⟩

/-- A probability law `π` on `ℝ × ℝ` with atomless marginals is countermonotone iff its Sklar
copula is `Copula.frechetLower`. -/
theorem isCountermonotoneLaw_iff_sklarCopula_eq_frechetLower :
    IsCountermonotoneLaw π ↔ sklarCopula π = Copula.frechetLower :=
  ⟨fun h ↦ (eq_sklarCopula_of_jointCdf_eq π fun x y ↦ by
      rw [h.jointCdf_eq x y, Copula.frechetLower_apply, coe_cdfUnit, coe_cdfUnit]).symm,
   fun h ↦ eq_antitheticCoupling_of_sklarCopula_eq_frechetLower π h ▸
      isCountermonotoneLaw_antitheticCoupling π.fst π.snd⟩

private lemma measureReal_cdf_le_unit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (u : unitInterval) :
    ν.real {x : ℝ | cdf ν x ≤ (u : ℝ)} = u := by
  change ν.real (cdf ν ⁻¹' Set.Iic (u : ℝ)) = u
  rw [← map_measureReal_apply (monotone_cdf ν).measurable measurableSet_Iic,
    Measure.cdf_map_eq_volume_restrict, ← unitUniformMeasure_def,
    measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨unitInterval.nonneg u, unitInterval.le_one u⟩]

private lemma coe_min_unitInterval (u v : unitInterval) :
    ((min u v : unitInterval) : ℝ) = min (u : ℝ) (v : ℝ) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left (Subtype.coe_le_coe.mpr h)]
  · rw [min_eq_right h, min_eq_right (Subtype.coe_le_coe.mpr h)]

/-- A probability law `π` on `ℝ × ℝ` with atomless marginals is comonotone iff
`cdf π.fst z.1 = cdf π.snd z.2` for `π`-almost every `z`. -/
theorem isComonotoneLaw_iff_ae_cdf_eq :
    IsComonotoneLaw π ↔ ∀ᵐ z ∂π, cdf π.fst z.1 = cdf π.snd z.2 := by
  rw [isComonotoneLaw_iff_sklarCopula_eq_frechetUpper]
  constructor
  · intro h
    have hmeas : MeasurableSet {z : ℝ × ℝ | cdf π.fst z.1 = cdf π.snd z.2} :=
      measurableSet_eq_fun ((monotone_cdf π.fst).measurable.comp measurable_fst)
        ((monotone_cdf π.snd).measurable.comp measurable_snd)
    have hq : ∀ᵐ z ∂(π.fst.quantileCoupling π.snd), cdf π.fst z.1 = cdf π.snd z.2 := by
      rw [Measure.quantileCoupling_def]
      refine (ae_map_iff ((Measure.measurable_quantile _).prodMk
        (Measure.measurable_quantile _)).aemeasurable hmeas).mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [π.fst.cdf_quantile_of_noAtoms ht.1 ht.2, π.snd.cdf_quantile_of_noAtoms ht.1 ht.2]
    rwa [← eq_quantileCoupling_of_sklarCopula_eq_frechetUpper π h] at hq
  · intro hae
    ext u v; rw [sklarCopula_apply, Copula.frechetUpper_apply]
    have hset : ({z : ℝ × ℝ | cdf π.fst z.1 ≤ (u : ℝ) ∧ cdf π.snd z.2 ≤ (v : ℝ)} : Set (ℝ × ℝ))
        =ᵐ[π] {z : ℝ × ℝ | cdf π.fst z.1 ≤ ((min u v : unitInterval) : ℝ)} := by
      filter_upwards [hae] with z hz
      simp only [← hz, coe_min_unitInterval, le_min_iff]
    rw [measureReal_congr hset]
    change π.real (Prod.fst ⁻¹' {x : ℝ | cdf π.fst x ≤ ((min u v : unitInterval) : ℝ)}) = _
    rw [← map_measureReal_apply measurable_fst
      (measurableSet_le (monotone_cdf π.fst).measurable measurable_const),
      ← Measure.fst, measureReal_cdf_le_unit π.fst (min u v), coe_min_unitInterval]

/-- A probability law `π` on `ℝ × ℝ` with atomless marginals is countermonotone iff
`cdf π.fst z.1 + cdf π.snd z.2 = 1` for `π`-almost every `z`. -/
theorem isCountermonotoneLaw_iff_ae_cdf_add_eq_one :
    IsCountermonotoneLaw π ↔ ∀ᵐ z ∂π, cdf π.fst z.1 + cdf π.snd z.2 = 1 := by
  rw [isCountermonotoneLaw_iff_sklarCopula_eq_frechetLower]
  constructor
  · intro h
    have hmeas : MeasurableSet {z : ℝ × ℝ | cdf π.fst z.1 + cdf π.snd z.2 = 1} :=
      measurableSet_eq_fun (((monotone_cdf π.fst).measurable.comp measurable_fst).add
        ((monotone_cdf π.snd).measurable.comp measurable_snd)) measurable_const
    have hq : ∀ᵐ z ∂(π.fst.antitheticCoupling π.snd), cdf π.fst z.1 + cdf π.snd z.2 = 1 := by
      rw [Measure.antitheticCoupling_def]
      refine (ae_map_iff ((Measure.measurable_quantile _).prodMk
        ((Measure.measurable_quantile _).comp (measurable_const.sub measurable_id))).aemeasurable
        hmeas).mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      change cdf π.fst (π.fst.quantile t) + cdf π.snd (π.snd.quantile (1 - t)) = 1
      rw [π.fst.cdf_quantile_of_noAtoms ht.1 ht.2,
        π.snd.cdf_quantile_of_noAtoms (sub_pos.mpr ht.2) (sub_lt_self 1 ht.1)]; ring
    rwa [← eq_antitheticCoupling_of_sklarCopula_eq_frechetLower π h] at hq
  · intro hae
    ext u v; rw [sklarCopula_apply, Copula.frechetLower_apply]
    have hset : ({z : ℝ × ℝ | cdf π.fst z.1 ≤ (u : ℝ) ∧ cdf π.snd z.2 ≤ (v : ℝ)} : Set (ℝ × ℝ))
        =ᵐ[π] {z : ℝ × ℝ | cdf π.fst z.1 ∈ Set.Icc (1 - (v : ℝ)) (u : ℝ)} := by
      filter_upwards [hae] with z hz
      simp only [mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩⟩
    rw [measureReal_congr hset]
    change π.real (Prod.fst ⁻¹' (cdf π.fst ⁻¹' Set.Icc (1 - (v : ℝ)) (u : ℝ))) = _
    rw [← map_measureReal_apply measurable_fst
      (measurableSet_Icc.preimage (monotone_cdf _).measurable),
      ← Measure.fst, ← map_measureReal_apply (monotone_cdf π.fst).measurable measurableSet_Icc,
      Measure.cdf_map_eq_volume_restrict, measureReal_def,
      Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc (unitInterval.one_sub_nonneg v)
        (unitInterval.le_one u)), Real.volume_Icc,
      show (u : ℝ) - (1 - (v : ℝ)) = (u : ℝ) + v - 1 by ring]
    rcases le_total 0 ((u : ℝ) + v - 1) with h0 | h0
    · rw [ENNReal.toReal_ofReal h0, max_eq_left h0]
    · rw [ENNReal.ofReal_eq_zero.mpr h0, ENNReal.toReal_zero, max_eq_right h0]

end AtomlessLaws

section AtomlessRandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}

/-- **Sklar characterization of independence**: two measurable real random variables `X` and `Y`
with atomless marginals are independent iff the Sklar copula of their joint law is
`Copula.indep`. -/
theorem indepFun_iff_sklarCopula_eq_indep (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (μ.map fun ω ↦ (X ω, Y ω)).fst]
    [NullSingletonClass (μ.map fun ω ↦ (X ω, Y ω)).snd] :
    IndepFun X Y μ ↔ sklarCopula (μ.map fun ω ↦ (X ω, Y ω)) = Copula.indep := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    ← fst_map_prodMk_eq hX hY, ← snd_map_prodMk_eq hX hY]
  exact eq_prod_fst_snd_iff_sklarCopula_eq_indep (μ.map fun ω ↦ (X ω, Y ω))

/-- **Sklar characterization of comonotonicity**: two real random variables `X` and `Y` with
atomless marginals are comonotone iff the Sklar copula of their joint law is
`Copula.frechetUpper`. -/
theorem isComonotone_iff_sklarCopula_eq_frechetUpper
    [NullSingletonClass (μ.map fun ω ↦ (X ω, Y ω)).fst]
    [NullSingletonClass (μ.map fun ω ↦ (X ω, Y ω)).snd] :
    IsComonotone μ X Y ↔ sklarCopula (μ.map fun ω ↦ (X ω, Y ω)) = Copula.frechetUpper :=
  isComonotoneLaw_iff_sklarCopula_eq_frechetUpper (μ.map fun ω ↦ (X ω, Y ω))

/-- **Sklar characterization of countermonotonicity**: two real random variables `X` and `Y` with
atomless marginals are countermonotone iff the Sklar copula of their joint law is
`Copula.frechetLower`. -/
theorem isCountermonotone_iff_sklarCopula_eq_frechetLower
    [NullSingletonClass (μ.map fun ω ↦ (X ω, Y ω)).fst]
    [NullSingletonClass (μ.map fun ω ↦ (X ω, Y ω)).snd] :
    IsCountermonotone μ X Y ↔ sklarCopula (μ.map fun ω ↦ (X ω, Y ω)) = Copula.frechetLower :=
  isCountermonotoneLaw_iff_sklarCopula_eq_frechetLower (μ.map fun ω ↦ (X ω, Y ω))

/-- Two measurable real random variables `X` and `Y` with atomless marginals are comonotone iff
their marginal CDF transforms agree almost surely: `cdf (μ.map X) ∘ X =ᵐ[μ] cdf (μ.map Y) ∘ Y`. -/
theorem isComonotone_iff_ae_cdf_eq (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] :
    IsComonotone μ X Y ↔ (cdf (μ.map X) ∘ X =ᵐ[μ] cdf (μ.map Y) ∘ Y) := by
  let _ : NullSingletonClass (μ.map fun ω ↦ (X ω, Y ω)).fst :=
    nullSingletonClass_fst_map_prodMk hX hY
  let _ : NullSingletonClass (μ.map fun ω ↦ (X ω, Y ω)).snd :=
    nullSingletonClass_snd_map_prodMk hX hY
  rw [isComonotone_def, isComonotoneLaw_iff_ae_cdf_eq (μ.map fun ω ↦ (X ω, Y ω)),
    fst_map_prodMk_eq hX hY, snd_map_prodMk_eq hX hY]
  exact ae_map_iff (hX.prodMk hY).aemeasurable
    (measurableSet_eq_fun ((monotone_cdf _).measurable.comp measurable_fst)
      ((monotone_cdf _).measurable.comp measurable_snd))

/-- Two measurable real random variables `X` and `Y` with atomless marginals are countermonotone
iff their marginal CDF transforms sum to `1` almost surely. -/
theorem isCountermonotone_iff_ae_cdf_add_eq_one (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] :
    IsCountermonotone μ X Y ↔ ∀ᵐ ω ∂μ, cdf (μ.map X) (X ω) + cdf (μ.map Y) (Y ω) = 1 := by
  let _ : NullSingletonClass (μ.map fun ω ↦ (X ω, Y ω)).fst :=
    nullSingletonClass_fst_map_prodMk hX hY
  let _ : NullSingletonClass (μ.map fun ω ↦ (X ω, Y ω)).snd :=
    nullSingletonClass_snd_map_prodMk hX hY
  rw [isCountermonotone_def,
    isCountermonotoneLaw_iff_ae_cdf_add_eq_one (μ.map fun ω ↦ (X ω, Y ω)),
    fst_map_prodMk_eq hX hY, snd_map_prodMk_eq hX hY]
  exact ae_map_iff (hX.prodMk hY).aemeasurable
    (measurableSet_eq_fun (((monotone_cdf _).measurable.comp measurable_fst).add
      ((monotone_cdf _).measurable.comp measurable_snd)) measurable_const)

end AtomlessRandomVariables

/-! ### 5. Non-Vacuity and Negative Witnesses -/

/-- Non-vacuity witness: `Copula.frechetUpper.measure` is a comonotone law. -/
theorem isComonotoneLaw_frechetUpper_measure : IsComonotoneLaw Copula.frechetUpper.measure :=
  (isComonotoneLaw_iff_sklarCopula_eq_frechetUpper Copula.frechetUpper.measure).mpr
    Copula.frechetUpper.sklarCopula_measure

/-- Non-tautology witness: `Copula.frechetLower.measure` is not a comonotone law. -/
theorem not_isComonotoneLaw_frechetLower_measure :
    ¬ IsComonotoneLaw Copula.frechetLower.measure := by
  rw [isComonotoneLaw_iff_sklarCopula_eq_frechetUpper, Copula.frechetLower.sklarCopula_measure]
  exact (Copula.frechetLower_lt_indep.trans Copula.indep_lt_frechetUpper).ne

/-- Non-vacuity witness: `Copula.frechetLower.measure` is a countermonotone law. -/
theorem isCountermonotoneLaw_frechetLower_measure :
    IsCountermonotoneLaw Copula.frechetLower.measure :=
  (isCountermonotoneLaw_iff_sklarCopula_eq_frechetLower Copula.frechetLower.measure).mpr
    Copula.frechetLower.sklarCopula_measure

/-- Non-tautology witness: `Copula.frechetUpper.measure` is not a countermonotone law. -/
theorem not_isCountermonotoneLaw_frechetUpper_measure :
    ¬ IsCountermonotoneLaw Copula.frechetUpper.measure := by
  rw [isCountermonotoneLaw_iff_sklarCopula_eq_frechetLower, Copula.frechetUpper.sklarCopula_measure]
  exact (Copula.frechetLower_lt_indep.trans Copula.indep_lt_frechetUpper).ne'

/-- Non-vacuity witness: there exist measurable comonotone random variables on
`(ℝ, unitUniformMeasure)`. -/
theorem exists_isComonotone :
    ∃ X Y : ℝ → ℝ, Measurable X ∧ Measurable Y ∧ IsComonotone unitUniformMeasure X Y := by
  refine ⟨id, id, measurable_id, measurable_id, ?_⟩
  change IsComonotoneLaw (unitUniformMeasure.map fun u : ℝ ↦ (u, u))
  rw [← Copula.measure_frechetUpper]; exact isComonotoneLaw_frechetUpper_measure

/-- Non-tautology witness: there exist measurable non-comonotone random variables on
`(ℝ, unitUniformMeasure)`. -/
theorem exists_not_isComonotone :
    ∃ X Y : ℝ → ℝ, Measurable X ∧ Measurable Y ∧ ¬ IsComonotone unitUniformMeasure X Y := by
  refine ⟨id, fun u ↦ 1 - u, measurable_id, measurable_const.sub measurable_id, ?_⟩
  change ¬ IsComonotoneLaw (unitUniformMeasure.map fun u : ℝ ↦ (u, 1 - u))
  rw [← Copula.measure_frechetLower]; exact not_isComonotoneLaw_frechetLower_measure

/-- Non-vacuity witness: there exist measurable countermonotone random variables on
`(ℝ, unitUniformMeasure)`. -/
theorem exists_isCountermonotone :
    ∃ X Y : ℝ → ℝ, Measurable X ∧ Measurable Y ∧ IsCountermonotone unitUniformMeasure X Y := by
  refine ⟨id, fun u ↦ 1 - u, measurable_id, measurable_const.sub measurable_id, ?_⟩
  change IsCountermonotoneLaw (unitUniformMeasure.map fun u : ℝ ↦ (u, 1 - u))
  rw [← Copula.measure_frechetLower]; exact isCountermonotoneLaw_frechetLower_measure

/-- Non-tautology witness: there exist measurable non-countermonotone random variables on
`(ℝ, unitUniformMeasure)`. -/
theorem exists_not_isCountermonotone :
    ∃ X Y : ℝ → ℝ, Measurable X ∧ Measurable Y ∧ ¬ IsCountermonotone unitUniformMeasure X Y := by
  refine ⟨id, id, measurable_id, measurable_id, ?_⟩
  change ¬ IsCountermonotoneLaw (unitUniformMeasure.map fun u : ℝ ↦ (u, u))
  rw [← Copula.measure_frechetUpper]; exact not_isCountermonotoneLaw_frechetUpper_measure

end ProbabilityTheory
