module

public import PaperLib.Probability.LargeDeviations.SequentialSpeed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Support-Function Legendre Duality and the Finite-Dimensional Gärtner–Ellis Upper Bound

Real-valued (`supportFunction`) and extended-real (`esupportFunction`) support functions and
convex-indicator Legendre–Fenchel duality on real inner product spaces, paired with
finite-dimensional Gärtner–Ellis compact- and closed-set upper bounds, exponential tightness from
signed coordinate-axis cumulant bounds, super-exponential concentration outside metric neighborhoods
of compact convex sets, and Dirac/sharpness witnesses under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.supportFunction`, `supportFunction_closure`, `supportFunction_convexHull`,
  `exists_mem_supportFunction_eq`, `supportFunction_smul_nonneg`, `convexOn_supportFunction`,
  `continuous_supportFunction`, `fenchelConjugate_supportFunction_eq_zero`,
  `fenchelConjugate_supportFunction_eq_top`, `fenchelConjugate_supportFunction_eq_ite`.
- `ProbabilityTheory.esupportFunction`, `esupportFunction_eq_coe_supportFunction`,
  `esupportFunction_closure`, `esupportFunction_convexHull`,
  `fenchelConjugate_esupportFunction_eq_zero`, `fenchelConjugate_esupportFunction_eq_top`,
  `fenchelConjugate_esupportFunction_eq_ite`.
- `ProbabilityTheory.gartnerEllisUpperRate`, `lowerSemicontinuous_gartnerEllisUpperRate`,
  `gartnerEllis_limsup_isCompact_le`, `isExponentiallyTight_of_limsup_log_lintegral_axes_lt_top`,
  `isExponentiallyTight_of_tendsto_log_mgf_axes`, `isExponentiallyTight_of_tendsto_log_mgf`,
  `gartnerEllis_limsup_isClosed_le`, `tendsto_inv_mul_log_measure_compl_thickening_atBot`,
  `eventually_measure_lt_infDist_le_exp`, `tendsto_inv_mul_log_dirac_compl_thickening_atBot`.

-,
  `\label{sec:gartner-ellis-upper-bound}` (A. Dembo and O. Zeitouni, *Large Deviations Techniques
  and Applications*, 2nd ed., Springer, 1998, Section 2.3):
  - `\label{def:ge-support-function}`: `supportFunction`, `supportFunction_def`,
    `supportFunction_apply`, `supportFunction_empty`, `supportFunction_singleton`,
    `supportFunction_zero`, `esupportFunction`, `esupportFunction_def`, `esupportFunction_apply`,
    `esupportFunction_empty`, `esupportFunction_singleton`, `esupportFunction_zero`,
    `esupportFunction_eq_coe_supportFunction`.
  - `\label{prop:ge-support-properties}`: `le_supportFunction_of_bddAbove`, `le_supportFunction`,
    `supportFunction_le`, `supportFunction_le_iff`, `supportFunction_mono`,
    `supportFunction_closure`, `supportFunction_convexHull`, `exists_mem_supportFunction_eq`,
    `supportFunction_smul_nonneg`, `supportFunction_add_le`, `convexOn_supportFunction`,
    `continuous_supportFunction`, `continuous_supportFunction_of_isCompact`,
    `le_esupportFunction`, `esupportFunction_le`, `esupportFunction_le_iff`,
    `esupportFunction_mono`, `esupportFunction_closure`, `esupportFunction_convexHull`.
  - `\label{thm:ge-fenchel-support}`: `fenchelConjugate_supportFunction_eq_zero`,
    `fenchelConjugate_supportFunction_eq_zero_of_mem`, `fenchelConjugate_supportFunction_eq_top`,
    `fenchelConjugate_supportFunction_eq_ite`, `fenchelConjugate_esupportFunction_eq_zero`,
    `fenchelConjugate_esupportFunction_eq_zero_of_mem`,
    `fenchelConjugate_esupportFunction_eq_top`, `fenchelConjugate_esupportFunction_eq_ite`.
  - `\label{def:ge-rate-function}`: `gartnerEllisUpperRate`, `gartnerEllisUpperRate_def`,
    `gartnerEllisUpperRate_apply`, `lowerSemicontinuous_gartnerEllisUpperRate`,
    `coe_gartnerEllisUpperRate_of_nonpos`, `gartnerEllisUpperRate_supportFunction_eq_ite`,
    `gartnerEllisUpperRate_esupportFunction_eq_ite`,
    `tendsto_ereal_inv_mul_log_lintegral_of_tendsto_log_integral`.
  - `\label{thm:ge-compact-upper}`: `gartnerEllis_limsup_isCompact_le_of_limsup_le`,
    `gartnerEllis_limsup_isCompact_le_of_forall_le`, `gartnerEllis_limsup_isCompact_le`,
    `gartnerEllis_limsup_isCompact_le_gartnerEllisUpperRate`.
  - `\label{thm:ge-exp-tight-closed-upper}`:
    `isExponentiallyTight_of_limsup_log_lintegral_axes_lt_top`,
    `isExponentiallyTight_of_limsup_log_lintegral_le`,
    `isExponentiallyTight_of_tendsto_log_mgf_axes`,
    `isExponentiallyTight_of_tendsto_log_mgf`, `gartnerEllis_limsup_isClosed_le`,
    `gartnerEllis_limsup_isClosed_le_gartnerEllisUpperRate`.
  - `\label{cor:ge-support-tail}`: `tendsto_inv_mul_log_measure_compl_thickening_atBot`,
    `tendsto_inv_mul_log_measure_lt_infDist_atBot`, `eventually_measure_le_infDist_le_exp`,
    `eventually_measure_lt_infDist_le_exp`.
  - `\label{prop:ge-witnesses-sharpness}`: `tendsto_inv_mul_log_dirac_compl_thickening_atBot`,
    `fenchelConjugate_supportFunction_pair_zero`, `fenchelConjugate_supportFunction_Ioo_one`,
    `esupportFunction_Ici_zero`, `fenchelConjugate_esupportFunction_Ici_zero`.
-/

public section
noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### Support function on a real inner product space -/

section SupportFunction

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real-valued support function `h_K(θ) = sSup ((fun η ↦ ⟪θ, η⟫_ℝ) '' K)` of a set `K` in `E`.
On nonempty bounded sets `K`, this agrees with the extended-real support function
`esupportFunction K θ`; on empty or unbounded-above images `Real.sSup` returns `0`. -/
def supportFunction (K : Set E) (θ : E) : ℝ := sSup ((fun η ↦ ⟪θ, η⟫_ℝ) '' K)

/-- Function-level definitional expansion of `supportFunction`. -/
theorem supportFunction_def (K : Set E) :
    supportFunction K = fun θ ↦ sSup ((fun η ↦ ⟪θ, η⟫_ℝ) '' K) := (rfl)

/-- Pointwise evaluation of `supportFunction`. -/
theorem supportFunction_apply (K : Set E) (θ : E) :
    supportFunction K θ = sSup ((fun η ↦ ⟪θ, η⟫_ℝ) '' K) := (rfl)

@[simp, grind =] theorem supportFunction_empty (θ : E) : supportFunction (∅ : Set E) θ = 0 := by
  simp [supportFunction_apply]

@[simp, grind =] theorem supportFunction_singleton (x₀ θ : E) :
    supportFunction ({x₀} : Set E) θ = ⟪θ, x₀⟫_ℝ := by simp [supportFunction_apply]

@[simp, grind =] theorem supportFunction_zero (K : Set E) : supportFunction K 0 = 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hK <;> simp [supportFunction_apply, *]

private lemma bddAbove_image_inner_of_isBounded {K : Set E} (hK : Bornology.IsBounded K)
    (θ : E) : BddAbove ((fun η ↦ ⟪θ, η⟫_ℝ) '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine ⟨‖θ‖ * max R 0, ?_⟩; rintro _ ⟨η, hη, rfl⟩
  exact (le_abs_self _).trans <| (abs_real_inner_le_norm θ η).trans <|
    mul_le_mul_of_nonneg_left ((hR η hη).trans (le_max_left R 0)) (norm_nonneg θ)

/-- Upper-bound inequality `⟪θ, η⟫_ℝ ≤ supportFunction K θ` when directional heights are bounded. -/
theorem le_supportFunction_of_bddAbove {K : Set E} {θ η : E}
    (hbdd : BddAbove ((fun y ↦ ⟪θ, y⟫_ℝ) '' K)) (hη : η ∈ K) : ⟪θ, η⟫_ℝ ≤ supportFunction K θ :=
  le_csSup hbdd (mem_image_of_mem _ hη)

/-- On a metrically bounded set `K`, every `η ∈ K` satisfies `⟪θ, η⟫_ℝ ≤ supportFunction K θ`. -/
theorem le_supportFunction {K : Set E} {θ η : E} (hK : Bornology.IsBounded K) (hη : η ∈ K) :
    ⟪θ, η⟫_ℝ ≤ supportFunction K θ :=
  le_supportFunction_of_bddAbove (bddAbove_image_inner_of_isBounded hK θ) hη

/-- Least-upper-bound property of `supportFunction` on a nonempty set `K`. -/
theorem supportFunction_le {K : Set E} {θ : E} {c : ℝ} (hKne : K.Nonempty)
    (hc : ∀ η ∈ K, ⟪θ, η⟫_ℝ ≤ c) : supportFunction K θ ≤ c :=
  csSup_le (hKne.image _) fun _ ⟨η, hη, h⟩ ↦ h ▸ hc η hη

/-- Characterization of upper bounds `supportFunction K θ ≤ c` for nonempty bounded `K`. -/
theorem supportFunction_le_iff {K : Set E} {θ : E} {c : ℝ} (hKne : K.Nonempty)
    (hK : Bornology.IsBounded K) : supportFunction K θ ≤ c ↔ ∀ η ∈ K, ⟪θ, η⟫_ℝ ≤ c :=
  ⟨fun h _ hη ↦ (le_supportFunction hK hη).trans h, supportFunction_le hKne⟩

/-- Set monotonicity of `supportFunction` from a nonempty subset to a bounded superset. -/
theorem supportFunction_mono {K₁ K₂ : Set E} (hsub : K₁ ⊆ K₂) (hK₁ : K₁.Nonempty)
    (hK₂ : Bornology.IsBounded K₂) (θ : E) : supportFunction K₁ θ ≤ supportFunction K₂ θ :=
  supportFunction_le hK₁ fun _ hη ↦ le_supportFunction hK₂ (hsub hη)

/-- Taking the topological closure of a nonempty bounded set preserves `supportFunction`. -/
theorem supportFunction_closure {K : Set E} (hKne : K.Nonempty) (hK : Bornology.IsBounded K)
    (θ : E) : supportFunction (closure K) θ = supportFunction K θ := by
  refine le_antisymm ?_ (supportFunction_mono subset_closure hKne hK.closure θ)
  have hcl : closure K ⊆ {η : E | ⟪θ, η⟫_ℝ ≤ supportFunction K θ} :=
    closure_minimal (fun _ hη ↦ le_supportFunction hK hη)
      (isClosed_le (by fun_prop) continuous_const)
  exact supportFunction_le hKne.closure fun η hη ↦ hcl hη

/-- Taking the real convex hull of a nonempty bounded set preserves `supportFunction`. -/
theorem supportFunction_convexHull {K : Set E} (hKne : K.Nonempty) (hK : Bornology.IsBounded K)
    (θ : E) : supportFunction (convexHull ℝ K) θ = supportFunction K θ := by
  have hconv : convexHull ℝ K ⊆ {η : E | ⟪θ, η⟫_ℝ ≤ supportFunction K θ} :=
    convexHull_min (fun _ hη ↦ le_supportFunction hK hη)
      (convex_halfSpace_le (innerSL ℝ θ).isLinear _)
  refine le_antisymm (supportFunction_le hKne.convexHull fun η hη ↦ hconv hη) ?_
  exact supportFunction_le hKne fun η hη ↦ le_supportFunction_of_bddAbove
    ⟨supportFunction K θ, fun _ ⟨y, hy, h⟩ ↦ h ▸ hconv hy⟩ (subset_convexHull ℝ K hη)

/-- On a nonempty compact set `K`, `supportFunction K θ` is attained at some point `η ∈ K`. -/
theorem exists_mem_supportFunction_eq {K : Set E} (hKne : K.Nonempty) (hK : IsCompact K)
    (θ : E) : ∃ η ∈ K, ⟪θ, η⟫_ℝ = supportFunction K θ := by
  obtain ⟨η, hη, hmax⟩ := hK.exists_isMaxOn hKne
    (by fun_prop : Continuous fun y : E ↦ ⟪θ, y⟫_ℝ).continuousOn
  exact ⟨η, hη, le_antisymm (le_supportFunction hK.isBounded hη)
    (supportFunction_le hKne fun y hy ↦ hmax hy)⟩

/-- Nonnegative homogeneity: for `0 ≤ c`, `supportFunction K (c • θ) = c * supportFunction K θ`. -/
theorem supportFunction_smul_nonneg (K : Set E) (θ : E) {c : ℝ} (hc : 0 ≤ c) :
    supportFunction K (c • θ) = c * supportFunction K θ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos; · simp
  rcases K.eq_empty_or_nonempty with rfl | hKne; · simp
  let S : Set ℝ := (fun η ↦ ⟪θ, η⟫_ℝ) '' K
  have himg : ((fun η ↦ ⟪c • θ, η⟫_ℝ) '' K) = (fun r : ℝ ↦ c * r) '' S := by
    ext x; simp only [S, mem_image, real_inner_smul_left]
    exact ⟨fun ⟨η, hη, hx⟩ ↦ ⟨⟪θ, η⟫_ℝ, ⟨η, hη, rfl⟩, hx⟩,
      fun ⟨_, ⟨η, hη, rfl⟩, hx⟩ ↦ ⟨η, hη, hx⟩⟩
  rw [supportFunction_apply, supportFunction_apply, himg]
  change sSup ((fun r : ℝ ↦ c * r) '' S) = c * sSup S
  by_cases hS : BddAbove S
  · have hSc : BddAbove ((fun r : ℝ ↦ c * r) '' S) :=
      ⟨c * sSup S, fun _ ⟨r, hr, h⟩ ↦ h ▸ mul_le_mul_of_nonneg_left (le_csSup hS hr) hc_pos.le⟩
    refine le_antisymm (csSup_le ((hKne.image _).image _) fun _ ⟨r, hr, h⟩ ↦
      h ▸ mul_le_mul_of_nonneg_left (le_csSup hS hr) hc_pos.le) ?_
    exact (le_inv_mul_iff₀ hc_pos).mp (csSup_le (hKne.image _) fun r hr ↦
      (le_inv_mul_iff₀ hc_pos).mpr (le_csSup hSc (mem_image_of_mem _ hr)))
  · have hSc : ¬ BddAbove ((fun r : ℝ ↦ c * r) '' S) := fun ⟨b, hb⟩ ↦
      hS ⟨c⁻¹ * b, fun r hr ↦ (le_inv_mul_iff₀ hc_pos).mpr (hb (mem_image_of_mem _ hr))⟩
    rw [Real.sSup_of_not_bddAbove hS, Real.sSup_of_not_bddAbove hSc, mul_zero]

/-- Subadditivity of `supportFunction K` when `K` is bounded. -/
theorem supportFunction_add_le {K : Set E} (hK : Bornology.IsBounded K) (θ₁ θ₂ : E) :
    supportFunction K (θ₁ + θ₂) ≤ supportFunction K θ₁ + supportFunction K θ₂ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne; · simp
  exact supportFunction_le hKne fun η hη ↦ (inner_add_left θ₁ θ₂ η).trans_le
    (add_le_add (le_supportFunction hK hη) (le_supportFunction hK hη))

/-- For any bounded set `K`, `supportFunction K` is convex on `E`. -/
theorem convexOn_supportFunction {K : Set E} (hK : Bornology.IsBounded K) :
    ConvexOn ℝ univ (supportFunction K) :=
  ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb _ ↦ (supportFunction_add_le hK (a • θ₁) (b • θ₂)).trans_eq
    (by simp [supportFunction_smul_nonneg K θ₁ ha, supportFunction_smul_nonneg K θ₂ hb])⟩

/-- For any bounded set `K`, `supportFunction K` is continuous on `E`. -/
theorem continuous_supportFunction {K : Set E} (hK : Bornology.IsBounded K) :
    Continuous (supportFunction K) := by
  obtain ⟨R₀, hR₀⟩ := hK.exists_norm_le; set R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hbd (θ : E) : supportFunction K θ ≤ R * ‖θ‖ := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp only [supportFunction_empty]; positivity
    · refine supportFunction_le hKne fun η hη ↦ ?_
      exact (le_abs_self _).trans <| (abs_real_inner_le_norm θ η).trans <| (mul_comm ‖θ‖ ‖η‖) ▸
        mul_le_mul_of_nonneg_right ((hR₀ η hη).trans (le_max_left R₀ 0)) (norm_nonneg θ)
  have hstep (u v : E) : supportFunction K u - supportFunction K v ≤ (R + 1) * dist u v := by
    have hsub := supportFunction_add_le hK v (u - v); have hb := hbd (u - v)
    rw [add_sub_cancel] at hsub; rw [← dist_eq_norm] at hb
    linarith [dist_nonneg (x := u) (y := v)]
  refine Metric.continuous_iff.mpr fun θ₁ ε hε ↦ ⟨ε / (R + 1), div_pos hε (by positivity), ?_⟩
  intro θ₂ hdist
  have hmul : (R + 1) * dist θ₂ θ₁ < ε :=
    (lt_div_iff₀' (by positivity : (0 : ℝ) < R + 1)).mp hdist
  have h2 := dist_comm θ₁ θ₂ ▸ hstep θ₁ θ₂
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hstep θ₂ θ₁], by linarith [hstep θ₂ θ₁]⟩

/-- Continuity of `supportFunction K` for any compact set `K`. -/
theorem continuous_supportFunction_of_isCompact {K : Set E} (hK : IsCompact K) :
    Continuous (supportFunction K) := continuous_supportFunction hK.isBounded

/-- On `closure (convexHull ℝ K)` for bounded `K`, the Fenchel conjugate of `supportFunction K`
equals `0`. -/
theorem fenchelConjugate_supportFunction_eq_zero {K : Set E} (hK : Bornology.IsBounded K)
    {η : E} (hη : η ∈ closure (convexHull ℝ K)) :
    TauCeti.fenchelConjugate (innerₗ E) (fun θ ↦ (supportFunction K θ : EReal)) η = 0 := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun θ ↦ ?_) ?_
  · have hcl : closure (convexHull ℝ K) ⊆ {y : E | ⟪θ, y⟫_ℝ ≤ supportFunction K θ} :=
      closure_minimal (convexHull_min (fun _ hy ↦ le_supportFunction hK hy)
        (convex_halfSpace_le (innerSL ℝ θ).isLinear _)) (isClosed_le (by fun_prop) continuous_const)
    rw [innerₗ_apply_apply, ← EReal.coe_sub]
    exact EReal.coe_nonpos.mpr (sub_nonpos.mpr (hcl hη))
  · simpa using
      TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun θ ↦ (supportFunction K θ : EReal)) 0 η

/-- For bounded `K` and `η ∈ K`, the Fenchel conjugate of `supportFunction K` at `η` equals `0`. -/
theorem fenchelConjugate_supportFunction_eq_zero_of_mem {K : Set E} (hK : Bornology.IsBounded K)
    {η : E} (hη : η ∈ K) :
    TauCeti.fenchelConjugate (innerₗ E) (fun θ ↦ (supportFunction K θ : EReal)) η = 0 :=
  fenchelConjugate_supportFunction_eq_zero hK (subset_closure (subset_convexHull ℝ K hη))

/-- The extended-real support function `h_K(θ) = ⨆ η ∈ K, (⟪θ, η⟫_ℝ : EReal)` of an arbitrary
(possibly unbounded or empty) set `K` in `E`. -/
def esupportFunction (K : Set E) (θ : E) : EReal :=
  ⨆ η ∈ K, (⟪θ, η⟫_ℝ : EReal)

/-- Function-level definitional expansion of `esupportFunction`. -/
theorem esupportFunction_def (K : Set E) :
    esupportFunction K = fun θ ↦ ⨆ η ∈ K, (⟪θ, η⟫_ℝ : EReal) := (rfl)

/-- Pointwise evaluation of `esupportFunction`. -/
theorem esupportFunction_apply (K : Set E) (θ : E) :
    esupportFunction K θ = ⨆ η ∈ K, (⟪θ, η⟫_ℝ : EReal) := (rfl)

@[simp, grind =] theorem esupportFunction_empty (θ : E) :
    esupportFunction (∅ : Set E) θ = ⊥ := by
  simp [esupportFunction_apply]

@[simp, grind =] theorem esupportFunction_singleton (x₀ θ : E) :
    esupportFunction ({x₀} : Set E) θ = (⟪θ, x₀⟫_ℝ : EReal) := by
  simp [esupportFunction_apply]

/-- For any nonempty set `K`, `esupportFunction K 0 = 0`. -/
theorem esupportFunction_zero {K : Set E} (hKne : K.Nonempty) : esupportFunction K 0 = 0 := by
  obtain ⟨η₀, hη₀⟩ := hKne
  refine le_antisymm (iSup₂_le fun _ _ ↦ by simp) ?_
  rw [esupportFunction_apply]
  exact (by simp : (0 : EReal) = (⟪(0 : E), η₀⟫_ℝ : EReal)).trans_le
    (le_iSup₂ (f := fun η (_ : η ∈ K) ↦ (⟪(0 : E), η⟫_ℝ : EReal)) η₀ hη₀)

/-- Unconditional upper-bound inequality `(⟪θ, η⟫_ℝ : EReal) ≤ esupportFunction K θ` for `η ∈ K`. -/
theorem le_esupportFunction {K : Set E} {θ η : E} (hη : η ∈ K) :
    (⟪θ, η⟫_ℝ : EReal) ≤ esupportFunction K θ :=
  le_iSup₂ (f := fun y (_ : y ∈ K) ↦ (⟪θ, y⟫_ℝ : EReal)) η hη

/-- Least-upper-bound property of `esupportFunction` on an arbitrary set `K`. -/
theorem esupportFunction_le {K : Set E} {θ : E} {c : EReal}
    (hc : ∀ η ∈ K, (⟪θ, η⟫_ℝ : EReal) ≤ c) : esupportFunction K θ ≤ c :=
  iSup₂_le hc

/-- Characterization of upper bounds `esupportFunction K θ ≤ c` for arbitrary `K`. -/
theorem esupportFunction_le_iff {K : Set E} {θ : E} {c : EReal} :
    esupportFunction K θ ≤ c ↔ ∀ η ∈ K, (⟪θ, η⟫_ℝ : EReal) ≤ c :=
  ⟨fun h _ hη ↦ (le_esupportFunction hη).trans h, esupportFunction_le⟩

/-- Unconditional set monotonicity of `esupportFunction`. -/
theorem esupportFunction_mono {K₁ K₂ : Set E} (hsub : K₁ ⊆ K₂) (θ : E) :
    esupportFunction K₁ θ ≤ esupportFunction K₂ θ :=
  esupportFunction_le fun _ hη ↦ le_esupportFunction (hsub hη)

/-- On any nonempty bounded set `K`, `esupportFunction K θ` agrees with
`(supportFunction K θ : EReal)`. -/
theorem esupportFunction_eq_coe_supportFunction {K : Set E} (hKne : K.Nonempty)
    (hK : Bornology.IsBounded K) (θ : E) :
    esupportFunction K θ = (supportFunction K θ : EReal) := by
  refine le_antisymm
    (esupportFunction_le fun _ hη ↦ EReal.coe_le_coe_iff.mpr (le_supportFunction hK hη)) ?_
  cases h : esupportFunction K θ with
  | top => exact le_top
  | bot =>
    obtain ⟨η₀, hη₀⟩ := hKne
    have hle := h ▸ le_esupportFunction (θ := θ) hη₀
    exact absurd (le_bot_iff.mp hle) (EReal.coe_ne_bot _)
  | coe r =>
    refine EReal.coe_le_coe_iff.mpr (supportFunction_le hKne fun η hη ↦ ?_)
    exact EReal.coe_le_coe_iff.mp (h ▸ le_esupportFunction (θ := θ) hη)

/-- Taking the topological closure of an arbitrary set preserves `esupportFunction`. -/
theorem esupportFunction_closure (K : Set E) (θ : E) :
    esupportFunction (closure K) θ = esupportFunction K θ := by
  refine le_antisymm ?_ (esupportFunction_mono subset_closure θ)
  cases h : esupportFunction K θ with
  | top => exact le_top
  | bot =>
    have hK : K = ∅ := eq_empty_iff_forall_notMem.mpr fun η hη ↦
      EReal.coe_ne_bot _ (le_bot_iff.mp (h ▸ le_esupportFunction (θ := θ) hη))
    simp [hK]
  | coe r =>
    have hcl : closure K ⊆ {y : E | ⟪θ, y⟫_ℝ ≤ r} :=
      closure_minimal (fun _ hy ↦ EReal.coe_le_coe_iff.mp (h ▸ le_esupportFunction hy))
        (isClosed_le (by fun_prop) continuous_const)
    exact esupportFunction_le fun _ hy ↦ EReal.coe_le_coe_iff.mpr (hcl hy)

/-- Taking the real convex hull of an arbitrary set preserves `esupportFunction`. -/
theorem esupportFunction_convexHull (K : Set E) (θ : E) :
    esupportFunction (convexHull ℝ K) θ = esupportFunction K θ := by
  refine le_antisymm ?_ (esupportFunction_mono (subset_convexHull ℝ K) θ)
  cases h : esupportFunction K θ with
  | top => exact le_top
  | bot =>
    have hK : K = ∅ := eq_empty_iff_forall_notMem.mpr fun η hη ↦
      EReal.coe_ne_bot _ (le_bot_iff.mp (h ▸ le_esupportFunction (θ := θ) hη))
    simp [hK]
  | coe r =>
    have hconv : convexHull ℝ K ⊆ {y : E | ⟪θ, y⟫_ℝ ≤ r} :=
      convexHull_min (fun _ hy ↦ EReal.coe_le_coe_iff.mp (h ▸ le_esupportFunction hy))
        (convex_halfSpace_le (innerSL ℝ θ).isLinear _)
    exact esupportFunction_le fun _ hy ↦ EReal.coe_le_coe_iff.mpr (hconv hy)

/-- On `closure (convexHull ℝ K)` for any (possibly unbounded) set `K`, the Fenchel conjugate of
`esupportFunction K` equals `0`. -/
theorem fenchelConjugate_esupportFunction_eq_zero {K : Set E} {η : E}
    (hη : η ∈ closure (convexHull ℝ K)) :
    TauCeti.fenchelConjugate (innerₗ E) (esupportFunction K) η = 0 := by
  have hKne : K.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hη
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun θ ↦ ?_) ?_
  · rw [innerₗ_apply_apply]
    have hle : (⟪θ, η⟫_ℝ : EReal) ≤ esupportFunction K θ := by
      rw [← esupportFunction_convexHull K θ, ← esupportFunction_closure (convexHull ℝ K) θ]
      exact le_esupportFunction hη
    cases h : esupportFunction K θ with
    | top => rw [EReal.sub_top]; exact bot_le
    | bot =>
      rw [h] at hle
      exact absurd (le_bot_iff.mp hle) (EReal.coe_ne_bot _)
    | coe r =>
      rw [h, EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_sub]
      exact EReal.coe_nonpos.mpr (sub_nonpos.mpr hle)
  · simpa [esupportFunction_zero hKne] using
      TauCeti.sub_le_fenchelConjugate (innerₗ E) (esupportFunction K) 0 η

/-- For any (possibly unbounded) set `K` and `η ∈ K`, the Fenchel conjugate of `esupportFunction K`
at `η` equals `0`. -/
theorem fenchelConjugate_esupportFunction_eq_zero_of_mem {K : Set E} {η : E} (hη : η ∈ K) :
    TauCeti.fenchelConjugate (innerₗ E) (esupportFunction K) η = 0 :=
  fenchelConjugate_esupportFunction_eq_zero (subset_closure (subset_convexHull ℝ K hη))

end SupportFunction

section HilbertSupportDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a complete real inner product space, for nonempty closed convex `K` and `η ∉ K`, the Fenchel
conjugate of `supportFunction K` at `η` equals `⊤`. -/
theorem fenchelConjugate_supportFunction_eq_top {K : Set E} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) {η : E} (hη : η ∉ K) :
    TauCeti.fenchelConjugate (innerₗ E) (fun θ ↦ (supportFunction K θ : EReal)) η = ⊤ := by
  obtain ⟨ℓ, c, hℓη, hℓK⟩ := geometric_hahn_banach_point_closed hKconv hKcl hη
  set w : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have hw (v : E) : ⟪w, v⟫_ℝ = ℓ v := InnerProductSpace.toDual_symm_apply
  have hgap : 0 < c - ℓ η := sub_pos.mpr hℓη
  refine (EReal.eq_top_iff_forall_lt _).mpr fun r ↦ ?_
  let t : ℝ := (max r 0 + 1) / (c - ℓ η)
  have ht_pos : 0 < t := div_pos (by positivity) hgap
  have hsupp_le : supportFunction K ((-t) • w) ≤ -(t * c) := supportFunction_le hKne fun y hy ↦ by
    rw [real_inner_smul_left, hw, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hℓK y hy).le ht_pos.le)
  have hval : r < ⟪(-t) • w, η⟫_ℝ - supportFunction K ((-t) • w) := by
    have h1 : t * (c - ℓ η) = max r 0 + 1 := div_mul_cancel₀ _ hgap.ne'
    rw [real_inner_smul_left, hw, neg_mul]; linarith [le_max_left r 0, hsupp_le]
  refine (EReal.coe_lt_coe_iff.mpr hval).trans_le ?_
  rw [EReal.coe_sub, ← innerₗ_apply_apply]
  exact TauCeti.sub_le_fenchelConjugate (innerₗ E)
    (fun θ ↦ (supportFunction K θ : EReal)) ((-t) • w) η

/-- Convex-indicator representation of the Fenchel conjugate of `supportFunction K` on a complete
real inner product space for nonempty compact convex `K`. -/
theorem fenchelConjugate_supportFunction_eq_ite {K : Set E} [DecidablePred (· ∈ K)]
    (hKne : K.Nonempty) (hKcpt : IsCompact K) (hKconv : Convex ℝ K) (η : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun θ ↦ (supportFunction K θ : EReal)) η =
      if η ∈ K then 0 else ⊤ := by
  split_ifs with hη
  · exact fenchelConjugate_supportFunction_eq_zero_of_mem hKcpt.isBounded hη
  · exact fenchelConjugate_supportFunction_eq_top hKne hKcpt.isClosed hKconv hη

/-- On a complete real inner product space, for any closed convex (possibly empty or unbounded) set
`K` and `η ∉ K`, the Fenchel conjugate of `esupportFunction K` at `η` equals `⊤`. -/
theorem fenchelConjugate_esupportFunction_eq_top {K : Set E}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) {η : E} (hη : η ∉ K) :
    TauCeti.fenchelConjugate (innerₗ E) (esupportFunction K) η = ⊤ := by
  obtain ⟨ℓ, c, hℓη, hℓK⟩ := geometric_hahn_banach_point_closed hKconv hKcl hη
  set w : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have hw (v : E) : ⟪w, v⟫_ℝ = ℓ v := InnerProductSpace.toDual_symm_apply
  have hgap : 0 < c - ℓ η := sub_pos.mpr hℓη
  refine (EReal.eq_top_iff_forall_lt _).mpr fun r ↦ ?_
  let t : ℝ := (max r 0 + 1) / (c - ℓ η)
  have ht_pos : 0 < t := div_pos (by positivity) hgap
  have hsupp_le : esupportFunction K ((-t) • w) ≤ ((-(t * c) : ℝ) : EReal) :=
    esupportFunction_le fun y hy ↦ by
      rw [EReal.coe_le_coe_iff, real_inner_smul_left, hw, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (hℓK y hy).le ht_pos.le)
  have hval : r < ⟪(-t) • w, η⟫_ℝ - -(t * c) := by
    have h1 : t * (c - ℓ η) = max r 0 + 1 := div_mul_cancel₀ _ hgap.ne'
    rw [real_inner_smul_left, hw, neg_mul]; linarith [le_max_left r 0]
  have hsub_le : ((⟪(-t) • w, η⟫_ℝ - -(t * c) : ℝ) : EReal) ≤
      (⟪(-t) • w, η⟫_ℝ : EReal) - esupportFunction K ((-t) • w) := by
    cases h : esupportFunction K ((-t) • w) with
    | bot => rw [EReal.sub_bot (EReal.coe_ne_bot _)]; exact le_top
    | top =>
      rw [h] at hsupp_le
      exact absurd (top_le_iff.mp hsupp_le) (EReal.coe_ne_top _)
    | coe u =>
      rw [h, EReal.coe_le_coe_iff] at hsupp_le
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  refine (EReal.coe_lt_coe_iff.mpr hval).trans_le (hsub_le.trans ?_)
  rw [← innerₗ_apply_apply]
  exact TauCeti.sub_le_fenchelConjugate (innerₗ E) (esupportFunction K) ((-t) • w) η

/-- Full convex-indicator Fenchel duality for `esupportFunction K` on a complete real inner product
space: holds for every closed convex set `K` without nonemptiness or boundedness assumptions. -/
theorem fenchelConjugate_esupportFunction_eq_ite {K : Set E} [DecidablePred (· ∈ K)]
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (η : E) :
    TauCeti.fenchelConjugate (innerₗ E) (esupportFunction K) η =
      if η ∈ K then 0 else ⊤ := by
  split_ifs with hη
  · exact fenchelConjugate_esupportFunction_eq_zero_of_mem hη
  · exact fenchelConjugate_esupportFunction_eq_top hKcl hKconv hη

end HilbertSupportDuality

/-! ### Gärtner–Ellis rate function and compact-set upper bound -/

section GartnerEllisGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gärtner–Ellis rate functional `(fenchelConjugate (innerₗ E) Λ x).toENNReal`. -/
def gartnerEllisUpperRate (Λ : E → EReal) (x : E) : ℝ≥0∞ :=
  (TauCeti.fenchelConjugate (innerₗ E) Λ x).toENNReal

/-- Function-level definitional expansion of `gartnerEllisUpperRate`. -/
theorem gartnerEllisUpperRate_def (Λ : E → EReal) :
    gartnerEllisUpperRate Λ = fun x ↦ (TauCeti.fenchelConjugate (innerₗ E) Λ x).toENNReal := (rfl)

/-- Pointwise evaluation of `gartnerEllisUpperRate`. -/
theorem gartnerEllisUpperRate_apply (Λ : E → EReal) (x : E) :
    gartnerEllisUpperRate Λ x = (TauCeti.fenchelConjugate (innerₗ E) Λ x).toENNReal := (rfl)

/-- `gartnerEllisUpperRate Λ` is unconditionally lower semicontinuous on `E`. -/
theorem lowerSemicontinuous_gartnerEllisUpperRate (Λ : E → EReal) :
    LowerSemicontinuous (gartnerEllisUpperRate Λ) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro α
  rcases eq_top_or_lt_top α with rfl | hα; · simp
  lift α to ℝ≥0 using hα.ne_top
  have hpre : gartnerEllisUpperRate Λ ⁻¹' Iic (α : ℝ≥0∞) =
      TauCeti.fenchelConjugate (innerₗ E) Λ ⁻¹' Iic ((α : ℝ) : EReal) := by
    ext x; simp only [mem_preimage, mem_Iic, gartnerEllisUpperRate_apply]
    generalize TauCeti.fenchelConjugate (innerₗ E) Λ x = z
    cases z with
    | bot | top => simp
    | coe r =>
      simp only [ne_eq, EReal.coe_ne_top, not_false_eq_true, EReal.toENNReal_of_ne_top,
        EReal.toReal_coe, ENNReal.ofReal_le_coe, EReal.coe_le_coe_iff]
  exact hpre ▸ (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ Λ).isClosed_preimage _

/-- Whenever `Λ 0 ≤ 0`, coercing `gartnerEllisUpperRate Λ x` to `EReal` recovers
`TauCeti.fenchelConjugate (innerₗ E) Λ x`. -/
theorem coe_gartnerEllisUpperRate_of_nonpos {Λ : E → EReal} (hΛ0 : Λ 0 ≤ 0) (x : E) :
    (gartnerEllisUpperRate Λ x : EReal) = TauCeti.fenchelConjugate (innerₗ E) Λ x := by
  have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ E) Λ 0 x
  have hsub : (0 : EReal) ≤ (innerₗ E 0 x : EReal) - Λ 0 := by
    simp only [map_zero, LinearMap.zero_apply, EReal.coe_zero]; cases h : Λ 0 <;> simp_all
  exact EReal.coe_toENNReal (hsub.trans h0)

private lemma coe_sInf_gartnerEllisUpperRate_image {Λ : E → EReal} (hΛ0 : Λ 0 ≤ 0) (S : Set E) :
    ((sInf (gartnerEllisUpperRate Λ '' S) : ℝ≥0∞) : EReal) =
      sInf ((TauCeti.fenchelConjugate (innerₗ E) Λ) '' S) := by
  rw [sInf_image, sInf_image, EReal.coe_ennreal_iInf]
  exact iInf_congr fun x ↦ by
    by_cases hx : x ∈ S <;> simp [hx, coe_gartnerEllisUpperRate_of_nonpos hΛ0 x]

/-- For nonempty compact convex `K` in a complete real inner product space,
`gartnerEllisUpperRate` of `supportFunction K` is `0` on `K` and `∞` off `K`. -/
theorem gartnerEllisUpperRate_supportFunction_eq_ite [CompleteSpace E] {K : Set E}
    [DecidablePred (· ∈ K)] (hKne : K.Nonempty) (hKcpt : IsCompact K) (hKconv : Convex ℝ K)
    (η : E) : gartnerEllisUpperRate (fun θ ↦ (supportFunction K θ : EReal)) η =
      if η ∈ K then 0 else ∞ := by
  rw [gartnerEllisUpperRate_apply, fenchelConjugate_supportFunction_eq_ite hKne hKcpt hKconv η]
  split_ifs <;> simp

/-- For any closed convex (possibly empty or unbounded) `K` in a complete real inner product space,
`gartnerEllisUpperRate` of `esupportFunction K` is `0` on `K` and `∞` off `K`. -/
theorem gartnerEllisUpperRate_esupportFunction_eq_ite [CompleteSpace E] {K : Set E}
    [DecidablePred (· ∈ K)] (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    (η : E) : gartnerEllisUpperRate (esupportFunction K) η =
      if η ∈ K then 0 else ∞ := by
  rw [gartnerEllisUpperRate_apply, fenchelConjugate_esupportFunction_eq_ite hKcl hKconv η]
  split_ifs <;> simp

private lemma ereal_inv_mul_log_halfspace_le [MeasurableSpace E] [OpensMeasurableSpace E]
    (ν : Measure E) {t : ℝ} (ht : 0 < t) (θ : E) (c : ℝ) :
    ((t⁻¹ : ℝ) : EReal) * ENNReal.log (ν {η : E | c ≤ ⟪θ, η⟫_ℝ}) ≤
      ((-c : ℝ) : EReal) + ((t⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ η, ENNReal.ofReal (Real.exp (t * ⟪θ, η⟫_ℝ)) ∂ν) := by
  let A : Set E := {η : E | c ≤ ⟪θ, η⟫_ℝ}
  have hA : MeasurableSet A := (isClosed_le continuous_const (by fun_prop)).measurableSet
  let L : ℝ≥0∞ := ∫⁻ η, ENNReal.ofReal (Real.exp (t * ⟪θ, η⟫_ℝ)) ∂ν
  have hmarkov : ENNReal.ofReal (Real.exp (t * c)) * ν A ≤ L :=
    (setLIntegral_const A _).symm.trans_le <| (setLIntegral_mono' hA fun η hη ↦
      ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hη ht.le))).trans
        (setLIntegral_le_lintegral A _)
  have hmul_inv : ENNReal.ofReal (Real.exp (-(t * c))) * ENNReal.ofReal (Real.exp (t * c)) = 1 := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, neg_add_cancel, exp_zero,
      ENNReal.ofReal_one]
  have hνA : ν A ≤ ENNReal.ofReal (Real.exp (-(t * c))) * L := by
    have h1 : ν A = ENNReal.ofReal (Real.exp (-(t * c))) *
        (ENNReal.ofReal (Real.exp (t * c)) * ν A) := by rw [← mul_assoc, hmul_inv, one_mul]
    exact h1.trans_le (by gcongr)
  have ht_nn : (0 : EReal) ≤ ((t⁻¹ : ℝ) : EReal) := EReal.coe_nonneg.mpr (inv_pos.mpr ht).le
  refine (mul_le_mul_of_nonneg_left (ENNReal.log_monotone hνA) ht_nn).trans_eq ?_
  rw [ENNReal.log_mul_add, EReal.left_distrib_of_nonneg_of_ne_top ht_nn (EReal.coe_ne_top _),
    ENNReal.log_ofReal_of_pos (exp_pos _), log_exp, ← EReal.coe_mul]
  congr 2; field_simp [ht.ne']

private lemma limsup_halfspace_le_of_limsup_le [MeasurableSpace E] [OpensMeasurableSpace E]
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {μ : ℕ → Measure E} {θ : E} {b : EReal}
    (hb : limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ η, ENNReal.ofReal (Real.exp (s n * ⟪θ, η⟫_ℝ)) ∂(μ n))) atTop ≤ b) (c : ℝ) :
    limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n {η : E | c ≤ ⟪θ, η⟫_ℝ})) atTop ≤
      ((-c : ℝ) : EReal) + b := by
  let u : ℕ → EReal := fun _ ↦ ((-c : ℝ) : EReal)
  let v : ℕ → EReal := fun n ↦ (((s n)⁻¹ : ℝ) : EReal) *
    ENNReal.log (∫⁻ η, ENNReal.ofReal (Real.exp (s n * ⟪θ, η⟫_ℝ)) ∂(μ n))
  have hev : ∀ᶠ n in atTop,
      (((s n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n {η : E | c ≤ ⟪θ, η⟫_ℝ}) ≤ (u + v) n :=
    (hs.eventually_gt_atTop 0).mono fun n hn ↦ ereal_inv_mul_log_halfspace_le (μ n) hn θ c
  refine (limsup_le_limsup hev).trans
    ((EReal.limsup_add_le (.inl (by simp [u])) (.inl (by simp [u]))).trans ?_)
  simp only [u, limsup_const]; exact add_le_add le_rfl hb

private lemma limsup_open_halfspace_le_of_limsup_le [MeasurableSpace E] [OpensMeasurableSpace E]
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {μ : ℕ → Measure E} {θ : E} {b : EReal}
    (hb : limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ η, ENNReal.ofReal (Real.exp (s n * ⟪θ, η⟫_ℝ)) ∂(μ n))) atTop ≤ b) (c : ℝ) :
    limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n {η : E | c < ⟪θ, η⟫_ℝ})) atTop ≤
      ((-c : ℝ) : EReal) + b :=
  (limsup_le_limsup ((hs.eventually_gt_atTop 0).mono fun _ hn ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (measure_mono fun _ hy ↦ le_of_lt (by simpa using hy)))
      (EReal.coe_nonneg.mpr (inv_pos.mpr hn).le))).trans (limsup_halfspace_le_of_limsup_le hs hb c)

private lemma limsup_inv_mul_log_eq_invSpeed {X : Type*} [MeasurableSpace X]
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (μ : ℕ → Measure X) (S : Set X) :
    limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n S)) atTop =
      limsup (fun n ↦ ((invSpeed s n : ℝ) : EReal) * ENNReal.log (μ n S)) atTop :=
  limsup_congr ((hs.eventually_gt_atTop 0).mono fun _ hn ↦ (invSpeed_mul_log_eq_of_pos hn _).symm)

private lemma limsup_inv_mul_log_le_zero {X : Type*} [MeasurableSpace X]
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {μ : ℕ → Measure X} (hμ : ∀ n, μ n univ ≤ 1)
    (S : Set X) : limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n S)) atTop ≤ 0 :=
  limsup_le_of_le (by isBoundedDefault) ((hs.eventually_gt_atTop 0).mono fun n hn ↦
    mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (inv_pos.mpr hn).le)
      (ENNReal.log_le_zero_iff.mpr ((measure_mono (subset_univ S)).trans (hμ n))))

/-- Bridge from the real Bochner-integral logarithmic MGF limit to the extended `lintegral`
formulation when `exp (s n * ⟪θ, ·⟫_ℝ)` is eventually `(μ n)`-integrable. -/
theorem tendsto_ereal_inv_mul_log_lintegral_of_tendsto_log_integral [MeasurableSpace E]
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {μ : ℕ → Measure E} [∀ n, NeZero (μ n)] {θ : E}
    {l : ℝ} (hint : ∀ᶠ n in atTop, Integrable (fun η ↦ Real.exp (s n * ⟪θ, η⟫_ℝ)) (μ n))
    (hΛ : Tendsto (fun n ↦ (s n)⁻¹ * Real.log (∫ η, Real.exp (s n * ⟪θ, η⟫_ℝ) ∂(μ n)))
      atTop (𝓝 l)) :
    Tendsto (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ η, ENNReal.ofReal (Real.exp (s n * ⟪θ, η⟫_ℝ)) ∂(μ n)))
        atTop (𝓝 (l : EReal)) := by
  refine (EReal.tendsto_coe.mpr hΛ).congr' ?_
  filter_upwards [hint, hs.eventually_gt_atTop 0] with n hn_int _
  rw [← ofReal_integral_eq_lintegral_ofReal hn_int (ae_of_all _ fun _ ↦ (exp_pos _).le),
    ENNReal.log_ofReal_of_pos (integral_exp_pos hn_int), EReal.coe_mul]

/-- **Extended Gärtner–Ellis compact-set upper bound** on a real inner product space `E`. -/
theorem gartnerEllis_limsup_isCompact_le_of_limsup_le [MeasurableSpace E] [OpensMeasurableSpace E]
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {μ : ℕ → Measure E} (hμ : ∀ n, μ n univ ≤ 1)
    {Λ : E → EReal} (hΛ : ∀ θ : E, limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ η, ENNReal.ofReal (Real.exp (s n * ⟪θ, η⟫_ℝ)) ∂(μ n))) atTop ≤ Λ θ)
    {K : Set E} (hK : IsCompact K) :
    limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n K)) atTop ≤
      -(sInf ((TauCeti.fenchelConjugate (innerₗ E) Λ) '' K)) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · have hEq : (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n ∅)) =ᶠ[atTop]
        fun _ ↦ (⊥ : EReal) := (hs.eventually_gt_atTop 0).mono fun n hn ↦ by
      simp only [measure_empty, ENNReal.log_zero]
      exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hn))
    rw [limsup_congr hEq, limsup_const_bot]; exact bot_le
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  rcases le_or_gt 0 z with hz0 | hzneg
  · exact (limsup_inv_mul_log_le_zero hs hμ K).trans (EReal.coe_nonneg.mpr hz0)
  · let α : ℝ := -z
    have hlt_inf : (α : EReal) < sInf ((TauCeti.fenchelConjugate (innerₗ E) Λ) '' K) :=
      EReal.neg_lt_neg_iff.mp (by simpa [α, EReal.coe_neg] using hz)
    have hcover : ∀ x : K, ∃ U : Set E, IsOpen U ∧ (x : E) ∈ U ∧
        limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n U)) atTop ≤ (z : EReal) := by
      intro ⟨x, hx⟩
      obtain ⟨θ, hθ⟩ := lt_iSup_iff.mp (TauCeti.fenchelConjugate_apply (innerₗ E) Λ x ▸
        hlt_inf.trans_le (sInf_le (mem_image_of_mem _ hx)))
      rw [innerₗ_apply_apply] at hθ
      cases hΛθ : Λ θ with
      | top => rw [hΛθ, EReal.sub_top] at hθ; exact absurd hθ not_lt_bot
      | bot =>
        refine ⟨{y | ⟪θ, x⟫_ℝ - 1 < ⟪θ, y⟫_ℝ}, isOpen_lt continuous_const (by fun_prop),
          by simp, ?_⟩
        have hb := limsup_open_halfspace_le_of_limsup_le hs (hΛθ ▸ hΛ θ) (⟪θ, x⟫_ℝ - 1)
        rw [EReal.add_bot] at hb; exact hb.trans bot_le
      | coe r =>
        rw [hΛθ, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hθ
        refine ⟨{y | α + r < ⟪θ, y⟫_ℝ}, isOpen_lt continuous_const (by fun_prop),
          by change α + r < ⟪θ, x⟫_ℝ; linarith, ?_⟩
        refine (limsup_open_halfspace_le_of_limsup_le hs (hΛθ ▸ hΛ θ) (α + r)).trans_eq ?_
        rw [← EReal.coe_add]; congr 1; dsimp only [α]; ring
    classical
    choose U hU_open hxU hU_lim using hcover
    obtain ⟨F, hF_cover⟩ := hK.elim_finite_subcover U hU_open
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
    rw [limsup_inv_mul_log_eq_invSpeed hs μ K]
    have hmono_K := (limsup_le_limsup (Filter.Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hF_cover))
        (EReal.coe_nonneg.mpr (invSpeed s n).2))).trans_eq
          (limsup_mul_log_measure_biUnion_finset (tendsto_invSpeed_zero hs)
            (eventually_invSpeed_pos hs) μ F U)
    exact hmono_K.trans (Finset.sup_le fun i _ ↦
      (limsup_inv_mul_log_eq_invSpeed hs μ (U i)).symm.trans_le (hU_lim i))

/-- Threshold formulation of the Gärtner–Ellis compact-set upper bound. -/
theorem gartnerEllis_limsup_isCompact_le_of_forall_le [MeasurableSpace E] [OpensMeasurableSpace E]
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {μ : ℕ → Measure E} (hμ : ∀ n, μ n univ ≤ 1)
    {Λ : E → EReal} (hΛ : ∀ θ : E, limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ η, ENNReal.ofReal (Real.exp (s n * ⟪θ, η⟫_ℝ)) ∂(μ n))) atTop ≤ Λ θ)
    {K : Set E} (hK : IsCompact K) {c : ℝ}
    (hc : ∀ x ∈ K, (c : EReal) ≤ TauCeti.fenchelConjugate (innerₗ E) Λ x) :
    limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n K)) atTop ≤ -(c : EReal) :=
  (gartnerEllis_limsup_isCompact_le_of_limsup_le hs hμ hΛ hK).trans
    (EReal.neg_le_neg_iff.mpr (le_sInf fun _ ⟨x, hx, h⟩ ↦ h ▸ hc x hx))

end GartnerEllisGeneral

/-! ### Finite-dimensional Gärtner–Ellis upper bound, exponential tightness, and tail decay -/

section GartnerEllisEuclidean

variable {d : ℕ} {s : ℕ → ℝ} {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))}

private lemma norm_le_sum_abs_coords (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ∑ i : Fin d, |x i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  simpa [Real.norm_eq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i : Fin d ↦ |x i|) fun _ _ ↦ abs_nonneg _

private lemma apply_zero_eq_zero_of_tendsto_log_mgf [∀ n, IsProbabilityMeasure (μ n)]
    {Λ : EuclideanSpace ℝ (Fin d) → ℝ} (hΛ0 : Tendsto (fun n ↦ (s n)⁻¹ *
      Real.log (∫ η, Real.exp (s n * ⟪(0 : EuclideanSpace ℝ (Fin d)), η⟫_ℝ) ∂(μ n)))
        atTop (𝓝 (Λ 0))) : Λ 0 = 0 := by
  have hzero : (fun n ↦ (s n)⁻¹ *
      Real.log (∫ η, Real.exp (s n * ⟪(0 : EuclideanSpace ℝ (Fin d)), η⟫_ℝ) ∂(μ n))) =
        fun _ ↦ 0 := by ext n; simp
  exact tendsto_nhds_unique (hzero ▸ hΛ0) tendsto_const_nhds

/-- **Finite-dimensional Gärtner–Ellis compact-set upper bound** on `EuclideanSpace ℝ (Fin d)`
in `TauCeti.fenchelConjugate` form. -/
theorem gartnerEllis_limsup_isCompact_le [∀ n, IsProbabilityMeasure (μ n)]
    (hs : Tendsto s atTop atTop) {Λ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : ∀ θ, ∀ᶠ n in atTop, Integrable (fun η ↦ Real.exp (s n * ⟪θ, η⟫_ℝ)) (μ n))
    (hΛ : ∀ θ, Tendsto (fun n ↦ (s n)⁻¹ * Real.log (∫ η, Real.exp (s n * ⟪θ, η⟫_ℝ) ∂(μ n)))
      atTop (𝓝 (Λ θ))) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n K)) atTop ≤
      -(sInf ((TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun θ ↦ (Λ θ : EReal))) '' K)) :=
  gartnerEllis_limsup_isCompact_le_of_limsup_le hs (fun _ ↦ by simp) (fun θ ↦
    (tendsto_ereal_inv_mul_log_lintegral_of_tendsto_log_integral hs
      (hint θ) (hΛ θ)).limsup_eq.le) hK

/-- **Finite-dimensional Gärtner–Ellis compact-set upper bound** in `gartnerEllisUpperRate` form. -/
theorem gartnerEllis_limsup_isCompact_le_gartnerEllisUpperRate [∀ n, IsProbabilityMeasure (μ n)]
    (hs : Tendsto s atTop atTop) {Λ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : ∀ θ, ∀ᶠ n in atTop, Integrable (fun η ↦ Real.exp (s n * ⟪θ, η⟫_ℝ)) (μ n))
    (hΛ : ∀ θ, Tendsto (fun n ↦ (s n)⁻¹ * Real.log (∫ η, Real.exp (s n * ⟪θ, η⟫_ℝ) ∂(μ n)))
      atTop (𝓝 (Λ θ))) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n K)) atTop ≤
      -(↑(sInf (gartnerEllisUpperRate (fun θ ↦ (Λ θ : EReal)) '' K)) : EReal) := by
  have hΛ0 : ((Λ 0 : ℝ) : EReal) ≤ 0 := by simp [apply_zero_eq_zero_of_tendsto_log_mgf (hΛ 0)]
  rw [coe_sInf_gartnerEllisUpperRate_image hΛ0 K]
  exact gartnerEllis_limsup_isCompact_le hs hint hΛ hK

/-- Exponential tightness on `EuclideanSpace ℝ (Fin d)` from finite asymptotic upper bounds on the
scaled logarithmic `lintegral` cumulant functional along the signed coordinate basis vectors
`± EuclideanSpace.single i 1`. -/
theorem isExponentiallyTight_of_limsup_log_lintegral_axes_lt_top (hs : Tendsto s atTop atTop)
    (hPos : ∀ i : Fin d, limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ η, ENNReal.ofReal
        (Real.exp (s n * ⟪EuclideanSpace.single i (1 : ℝ), η⟫_ℝ)) ∂(μ n))) atTop < ⊤)
    (hNeg : ∀ i : Fin d, limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ η, ENNReal.ofReal
        (Real.exp (s n * ⟪-(EuclideanSpace.single i (1 : ℝ)), η⟫_ℝ)) ∂(μ n))) atTop < ⊤) :
    IsExponentiallyTight atTop (invSpeed s) μ := by
  have hle_toReal {x : EReal} (hx : x < ⊤) : x ≤ (x.toReal : EReal) := by
    cases x with
    | bot => exact bot_le
    | top => exact absurd hx (lt_irrefl _)
    | coe r => simp
  rw [isExponentiallyTight_def]; intro M
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let cPos : Fin d → ℝ := fun i ↦ (limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) *
    ENNReal.log (∫⁻ η, ENNReal.ofReal (Real.exp (s n * ⟪e i, η⟫_ℝ)) ∂(μ n))) atTop).toReal
  let cNeg : Fin d → ℝ := fun i ↦ (limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) *
    ENNReal.log (∫⁻ η, ENNReal.ofReal (Real.exp (s n * ⟪-e i, η⟫_ℝ)) ∂(μ n))) atTop).toReal
  let f : Fin d → ℝ := fun i ↦ |cPos i| + |cNeg i|
  have hf_nn : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ f i := fun _ _ ↦ by dsimp [f]; positivity
  let C : ℝ := ∑ i : Fin d, f i
  let L : ℝ := (M : ℝ) + 1 + C
  let R : ℝ := (d : ℝ) * L
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, ?_⟩
  let A : Fin d ⊕ Fin d → Set (EuclideanSpace ℝ (Fin d))
    | Sum.inl i => {y | L ≤ ⟪e i, y⟫_ℝ}
    | Sum.inr i => {y | L ≤ ⟪-e i, y⟫_ℝ}
  have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ ⊆
      ⋃ k ∈ (Finset.univ : Finset (Fin d ⊕ Fin d)), A k := fun y hy ↦ by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
    obtain ⟨i, hi⟩ : ∃ i : Fin d, L < |y i| := by
      by_contra hall; push Not at hall
      exact hy.not_ge ((norm_le_sum_abs_coords y).trans
        ((Finset.sum_le_sum fun i _ ↦ hall i).trans_eq (by simp [R])))
    rcases le_total 0 (y i) with hyi | hyi
    · refine mem_biUnion (Finset.mem_univ (Sum.inl i)) ?_
      simp only [A, e, mem_ofPred_eq, EuclideanSpace.inner_single_left, map_one, one_mul]
      rw [abs_of_nonneg hyi] at hi; exact hi.le
    · refine mem_biUnion (Finset.mem_univ (Sum.inr i)) ?_
      simp only [A, e, mem_ofPred_eq, inner_neg_left, EuclideanSpace.inner_single_left,
        map_one, one_mul]
      rw [abs_of_nonpos hyi] at hi; exact hi.le
  have hmono := (limsup_le_limsup (Filter.Eventually.of_forall fun n ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
      (EReal.coe_nonneg.mpr (invSpeed s n).2))).trans_eq
        (limsup_mul_log_measure_biUnion_finset (tendsto_invSpeed_zero hs)
          (eventually_invSpeed_pos hs) μ Finset.univ A)
  refine lt_of_le_of_lt (hmono.trans ?_) (by
    rw [← EReal.coe_neg]; exact EReal.coe_lt_coe_iff.mpr (by linarith) :
      ((-((M : ℝ) + 1) : ℝ) : EReal) < -((M : ℝ) : EReal))
  refine Finset.sup_le fun k _ ↦ ?_
  rw [← limsup_inv_mul_log_eq_invSpeed hs μ (A k)]
  cases k with
  | inl i =>
    have hCi : cPos i ≤ C := (le_abs_self _).trans <|
      (le_add_of_nonneg_right (abs_nonneg _)).trans (Finset.single_le_sum hf_nn (Finset.mem_univ i))
    refine (limsup_halfspace_le_of_limsup_le hs (hle_toReal (hPos i)) L).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; dsimp only [L]; linarith
  | inr i =>
    have hCi : cNeg i ≤ C := (le_abs_self _).trans <|
      (le_add_of_nonneg_left (abs_nonneg _)).trans (Finset.single_le_sum hf_nn (Finset.mem_univ i))
    refine (limsup_halfspace_le_of_limsup_le hs (hle_toReal (hNeg i)) L).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; dsimp only [L]; linarith

/-- Exponential tightness on `EuclideanSpace ℝ (Fin d)` from a finite asymptotic upper bound on the
scaled logarithmic `lintegral` cumulant functional everywhere on `EuclideanSpace ℝ (Fin d)`
(specializing `isExponentiallyTight_of_limsup_log_lintegral_axes_lt_top`). -/
theorem isExponentiallyTight_of_limsup_log_lintegral_le (hs : Tendsto s atTop atTop)
    {Λ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΛ : ∀ θ, limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ η, ENNReal.ofReal (Real.exp (s n * ⟪θ, η⟫_ℝ)) ∂(μ n))) atTop ≤
        (Λ θ : EReal)) : IsExponentiallyTight atTop (invSpeed s) μ :=
  isExponentiallyTight_of_limsup_log_lintegral_axes_lt_top hs
    (fun i ↦ (hΛ (EuclideanSpace.single i (1 : ℝ))).trans_lt (EReal.coe_lt_top _))
    (fun i ↦ (hΛ (-(EuclideanSpace.single i (1 : ℝ)))).trans_lt (EReal.coe_lt_top _))

/-- **Exponential tightness from finite limiting logarithmic MGFs along signed coordinate axes**
on `EuclideanSpace ℝ (Fin d)`. -/
theorem isExponentiallyTight_of_tendsto_log_mgf_axes [∀ n, IsProbabilityMeasure (μ n)]
    (hs : Tendsto s atTop atTop) {cPos cNeg : Fin d → ℝ}
    (hintPos : ∀ i : Fin d, ∀ᶠ n in atTop,
      Integrable (fun η ↦ Real.exp (s n * ⟪EuclideanSpace.single i (1 : ℝ), η⟫_ℝ)) (μ n))
    (hintNeg : ∀ i : Fin d, ∀ᶠ n in atTop,
      Integrable (fun η ↦ Real.exp (s n * ⟪-(EuclideanSpace.single i (1 : ℝ)), η⟫_ℝ)) (μ n))
    (hPos : ∀ i : Fin d, Tendsto (fun n ↦ (s n)⁻¹ * Real.log
      (∫ η, Real.exp (s n * ⟪EuclideanSpace.single i (1 : ℝ), η⟫_ℝ) ∂(μ n)))
        atTop (𝓝 (cPos i)))
    (hNeg : ∀ i : Fin d, Tendsto (fun n ↦ (s n)⁻¹ * Real.log
      (∫ η, Real.exp (s n * ⟪-(EuclideanSpace.single i (1 : ℝ)), η⟫_ℝ) ∂(μ n)))
        atTop (𝓝 (cNeg i))) :
    IsExponentiallyTight atTop (invSpeed s) μ :=
  isExponentiallyTight_of_limsup_log_lintegral_axes_lt_top hs
    (fun i ↦ (tendsto_ereal_inv_mul_log_lintegral_of_tendsto_log_integral hs
      (hintPos i) (hPos i)).limsup_eq.le.trans_lt (EReal.coe_lt_top _))
    (fun i ↦ (tendsto_ereal_inv_mul_log_lintegral_of_tendsto_log_integral hs
      (hintNeg i) (hNeg i)).limsup_eq.le.trans_lt (EReal.coe_lt_top _))

/-- **Exponential tightness from a finite limiting logarithmic MGF everywhere** on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isExponentiallyTight_of_tendsto_log_mgf [∀ n, IsProbabilityMeasure (μ n)]
    (hs : Tendsto s atTop atTop) {Λ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : ∀ θ, ∀ᶠ n in atTop, Integrable (fun η ↦ Real.exp (s n * ⟪θ, η⟫_ℝ)) (μ n))
    (hΛ : ∀ θ, Tendsto (fun n ↦ (s n)⁻¹ * Real.log (∫ η, Real.exp (s n * ⟪θ, η⟫_ℝ) ∂(μ n)))
      atTop (𝓝 (Λ θ))) : IsExponentiallyTight atTop (invSpeed s) μ :=
  isExponentiallyTight_of_tendsto_log_mgf_axes hs
    (fun i ↦ hint (EuclideanSpace.single i (1 : ℝ)))
    (fun i ↦ hint (-(EuclideanSpace.single i (1 : ℝ))))
    (fun i ↦ hΛ (EuclideanSpace.single i (1 : ℝ)))
    (fun i ↦ hΛ (-(EuclideanSpace.single i (1 : ℝ))))

/-- **Finite-dimensional Gärtner–Ellis closed-set upper bound** on `EuclideanSpace ℝ (Fin d)`. -/
theorem gartnerEllis_limsup_isClosed_le [∀ n, IsProbabilityMeasure (μ n)]
    (hs : Tendsto s atTop atTop) {Λ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : ∀ θ, ∀ᶠ n in atTop, Integrable (fun η ↦ Real.exp (s n * ⟪θ, η⟫_ℝ)) (μ n))
    (hΛ : ∀ θ, Tendsto (fun n ↦ (s n)⁻¹ * Real.log (∫ η, Real.exp (s n * ⟪θ, η⟫_ℝ) ∂(μ n)))
      atTop (𝓝 (Λ θ))) {F : Set (EuclideanSpace ℝ (Fin d))} (hF : IsClosed F) :
    limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n F)) atTop ≤
      -(sInf ((TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun θ ↦ (Λ θ : EReal))) '' F)) := by
  let I := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun θ ↦ (Λ θ : EReal))
  have ht :=
    (isExponentiallyTight_def _ _ _).mp (isExponentiallyTight_of_tendsto_log_mgf hs hint hΛ)
  have hM (M : ℝ≥0) : limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n F)) atTop ≤
      max (-(sInf (I '' F))) (-((M : ℝ) : EReal)) := by
    obtain ⟨C, hCcpt, hCc⟩ := ht M
    have hsub : F ⊆ (F ∩ C) ∪ Cᶜ := fun x hx ↦ (em (x ∈ C)).imp (fun hxC ↦ ⟨hx, hxC⟩) id
    rw [limsup_inv_mul_log_eq_invSpeed hs μ F]
    have hunion := ((limsup_le_limsup (Filter.Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
        (EReal.coe_nonneg.mpr (invSpeed s n).2))).trans_eq
          (limsup_mul_log_measure_union (tendsto_invSpeed_zero hs) μ _ _))
    rw [← limsup_inv_mul_log_eq_invSpeed hs μ (F ∩ C)] at hunion
    have hub_inter := gartnerEllis_limsup_isCompact_le hs hint hΛ (hCcpt.inter_left hF)
    have hinf : sInf (I '' F) ≤ sInf (I '' (F ∩ C)) := sInf_le_sInf (image_mono inter_subset_left)
    exact hunion.trans ((max_le_max hub_inter hCc.le).trans
      (max_le_max (EReal.neg_le_neg_iff.mpr hinf) le_rfl))
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  rcases le_or_gt 0 z with hz0 | hzneg
  · exact (limsup_inv_mul_log_le_zero hs (fun _ ↦ by simp) F).trans (EReal.coe_nonneg.mpr hz0)
  · let M : ℝ≥0 := ⟨-z, by linarith⟩
    have hMz : -((M : ℝ) : EReal) ≤ (z : EReal) := by
      rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; change -(-z) ≤ z; linarith
    exact (hM M).trans (max_le hz.le hMz)

/-- **Finite-dimensional Gärtner–Ellis closed-set upper bound** in `gartnerEllisUpperRate` form. -/
theorem gartnerEllis_limsup_isClosed_le_gartnerEllisUpperRate [∀ n, IsProbabilityMeasure (μ n)]
    (hs : Tendsto s atTop atTop) {Λ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : ∀ θ, ∀ᶠ n in atTop, Integrable (fun η ↦ Real.exp (s n * ⟪θ, η⟫_ℝ)) (μ n))
    (hΛ : ∀ θ, Tendsto (fun n ↦ (s n)⁻¹ * Real.log (∫ η, Real.exp (s n * ⟪θ, η⟫_ℝ) ∂(μ n)))
      atTop (𝓝 (Λ θ))) {F : Set (EuclideanSpace ℝ (Fin d))} (hF : IsClosed F) :
    limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n F)) atTop ≤
      -(↑(sInf (gartnerEllisUpperRate (fun θ ↦ (Λ θ : EReal)) '' F)) : EReal) := by
  have hΛ0 : ((Λ 0 : ℝ) : EReal) ≤ 0 := by simp [apply_zero_eq_zero_of_tendsto_log_mgf (hΛ 0)]
  rw [coe_sInf_gartnerEllisUpperRate_image hΛ0 F]
  exact gartnerEllis_limsup_isClosed_le hs hint hΛ hF

/-- **Super-exponential tail decay away from a nonempty compact convex set** (`δ ≤ infDist η K`). -/
theorem tendsto_inv_mul_log_measure_compl_thickening_atBot [∀ n, IsProbabilityMeasure (μ n)]
    (hs : Tendsto s atTop atTop) {K : Set (EuclideanSpace ℝ (Fin d))} (hKne : K.Nonempty)
    (hKcpt : IsCompact K) (hKconv : Convex ℝ K)
    (hint : ∀ θ, ∀ᶠ n in atTop, Integrable (fun η ↦ Real.exp (s n * ⟪θ, η⟫_ℝ)) (μ n))
    (hΛ : ∀ θ, Tendsto (fun n ↦ (s n)⁻¹ * Real.log (∫ η, Real.exp (s n * ⟪θ, η⟫_ℝ) ∂(μ n)))
      atTop (𝓝 (supportFunction K θ))) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) *
      ENNReal.log (μ n {η | δ ≤ Metric.infDist η K})) atTop (𝓝 ⊥) := by
  let F : Set (EuclideanSpace ℝ (Fin d)) := {η | δ ≤ Metric.infDist η K}
  have hF_closed : IsClosed F := isClosed_le continuous_const (Metric.continuous_infDist_pt K)
  have htop : sInf ((TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun θ ↦ (supportFunction K θ : EReal))) '' F) = ⊤ := by
    refine eq_top_iff.mpr (le_sInf fun _ ⟨η, hη, h⟩ ↦ h ▸ ?_)
    have hηK : η ∉ K := fun hmem ↦ by
      have h0 : Metric.infDist η K = 0 := Metric.infDist_zero_of_mem hmem
      have hle : δ ≤ Metric.infDist η K := hη; linarith
    exact (fenchelConjugate_supportFunction_eq_top hKne hKcpt.isClosed hKconv hηK).ge
  have hlim_bot : limsup (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n F)) atTop = ⊥ :=
    le_bot_iff.mp (by simpa [htop] using gartnerEllis_limsup_isClosed_le hs hint hΛ hF_closed)
  exact tendsto_order.mpr ⟨fun _ hb ↦ absurd hb not_lt_bot,
    fun _ hb ↦ eventually_lt_of_limsup_lt (hlim_bot ▸ hb)⟩

/-- Strict-inequality thickening variant (`{η | δ < Metric.infDist η K}`). -/
theorem tendsto_inv_mul_log_measure_lt_infDist_atBot [∀ n, IsProbabilityMeasure (μ n)]
    (hs : Tendsto s atTop atTop) {K : Set (EuclideanSpace ℝ (Fin d))} (hKne : K.Nonempty)
    (hKcpt : IsCompact K) (hKconv : Convex ℝ K)
    (hint : ∀ θ, ∀ᶠ n in atTop, Integrable (fun η ↦ Real.exp (s n * ⟪θ, η⟫_ℝ)) (μ n))
    (hΛ : ∀ θ, Tendsto (fun n ↦ (s n)⁻¹ * Real.log (∫ η, Real.exp (s n * ⟪θ, η⟫_ℝ) ∂(μ n)))
      atTop (𝓝 (supportFunction K θ))) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (((s n)⁻¹ : ℝ) : EReal) *
      ENNReal.log (μ n {η | δ < Metric.infDist η K})) atTop (𝓝 ⊥) := by
  have hle := tendsto_inv_mul_log_measure_compl_thickening_atBot hs hKne hKcpt hKconv hint hΛ hδ
  have hsub : {η : EuclideanSpace ℝ (Fin d) | δ < Metric.infDist η K} ⊆
      {η | δ ≤ Metric.infDist η K} := fun _ h ↦ le_of_lt (by simpa using h)
  refine tendsto_order.mpr ⟨fun _ hb ↦ absurd hb not_lt_bot, fun b hb ↦ ?_⟩
  filter_upwards [(tendsto_order.mp hle).2 b hb, hs.eventually_gt_atTop 0] with n hn hs_pos
  exact (mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
    (EReal.coe_nonneg.mpr (inv_pos.mpr hs_pos).le)).trans_lt hn

/-- Quantitative super-exponential bound on `{η | δ ≤ Metric.infDist η K}`. -/
theorem eventually_measure_le_infDist_le_exp [∀ n, IsProbabilityMeasure (μ n)]
    (hs : Tendsto s atTop atTop) {K : Set (EuclideanSpace ℝ (Fin d))} (hKne : K.Nonempty)
    (hKcpt : IsCompact K) (hKconv : Convex ℝ K)
    (hint : ∀ θ, ∀ᶠ n in atTop, Integrable (fun η ↦ Real.exp (s n * ⟪θ, η⟫_ℝ)) (μ n))
    (hΛ : ∀ θ, Tendsto (fun n ↦ (s n)⁻¹ * Real.log (∫ η, Real.exp (s n * ⟪θ, η⟫_ℝ) ∂(μ n)))
      atTop (𝓝 (supportFunction K θ))) {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∀ᶠ n in atTop, μ n {η | δ ≤ Metric.infDist η K} ≤ ENNReal.ofReal (Real.exp (s n * M)) := by
  have hbot := tendsto_inv_mul_log_measure_compl_thickening_atBot hs hKne hKcpt hKconv hint hΛ hδ
  filter_upwards [(tendsto_order.mp hbot).2 (M : EReal) (EReal.bot_lt_coe M),
    hs.eventually_gt_atTop 0] with n hn hs_pos
  set p := μ n {η | δ ≤ Metric.infDist η K}
  by_cases hp0 : p = 0; · simp [hp0]
  have hp_top : p ≠ ∞ := measure_ne_top (μ n) _
  rw [ENNReal.log_pos_real hp0 hp_top, ← EReal.coe_mul, EReal.coe_lt_coe_iff,
    inv_mul_lt_iff₀ hs_pos] at hn
  have htoReal : p.toReal ≤ Real.exp (s n * M) :=
    ((Real.log_lt_iff_lt_exp (ENNReal.toReal_pos hp0 hp_top)).mp hn).le
  simpa only [ENNReal.ofReal_toReal hp_top] using ENNReal.ofReal_le_ofReal htoReal

/-- Quantitative super-exponential bound on `{η | δ < Metric.infDist η K}`. -/
theorem eventually_measure_lt_infDist_le_exp [∀ n, IsProbabilityMeasure (μ n)]
    (hs : Tendsto s atTop atTop) {K : Set (EuclideanSpace ℝ (Fin d))} (hKne : K.Nonempty)
    (hKcpt : IsCompact K) (hKconv : Convex ℝ K)
    (hint : ∀ θ, ∀ᶠ n in atTop, Integrable (fun η ↦ Real.exp (s n * ⟪θ, η⟫_ℝ)) (μ n))
    (hΛ : ∀ θ, Tendsto (fun n ↦ (s n)⁻¹ * Real.log (∫ η, Real.exp (s n * ⟪θ, η⟫_ℝ) ∂(μ n)))
      atTop (𝓝 (supportFunction K θ))) {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∀ᶠ n in atTop, μ n {η | δ < Metric.infDist η K} ≤ ENNReal.ofReal (Real.exp (s n * M)) :=
  have hsub : {η : EuclideanSpace ℝ (Fin d) | δ < Metric.infDist η K} ⊆
      {η | δ ≤ Metric.infDist η K} := fun _ h ↦ le_of_lt (by simpa using h)
  (eventually_measure_le_infDist_le_exp hs hKne hKcpt hKconv hint hΛ hδ M).mono fun _ hn ↦
    (measure_mono hsub).trans hn

end GartnerEllisEuclidean

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: constant Dirac sequence `μ n = Measure.dirac x₀` on
`EuclideanSpace ℝ (Fin d)` at speed `n + 1` with `K = {x₀}`. -/
theorem tendsto_inv_mul_log_dirac_compl_thickening_atBot {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) *
      ENNReal.log (Measure.dirac x₀ {η | δ ≤ Metric.infDist η {x₀}})) atTop (𝓝 ⊥) := by
  have hs : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine tendsto_inv_mul_log_measure_compl_thickening_atBot hs (singleton_nonempty x₀)
    isCompact_singleton (convex_singleton x₀) ?_ ?_ hδ
  · exact fun θ ↦ Filter.Eventually.of_forall fun n ↦
      integrable_dirac (a := x₀) (f := fun η ↦ Real.exp (((n : ℝ) + 1) * ⟪θ, η⟫_ℝ)) (by simp)
  · intro θ
    have hconst : (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ *
        Real.log (∫ η, Real.exp (((n : ℝ) + 1) * ⟪θ, η⟫_ℝ) ∂Measure.dirac x₀)) =
          fun _ ↦ supportFunction ({x₀} : Set (EuclideanSpace ℝ (Fin d))) θ := by
      ext n; have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [integral_dirac, log_exp, supportFunction_singleton]; field_simp [hn]
    exact hconst ▸ tendsto_const_nhds

/-- Convexity sharpness in `fenchelConjugate_supportFunction_eq_top` on `{-x₀, x₀}` (`x₀ ≠ 0`). -/
theorem fenchelConjugate_supportFunction_pair_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x₀ : E} (hx₀ : x₀ ≠ 0) :
    IsCompact ({-x₀, x₀} : Set E) ∧ (0 : E) ∉ ({-x₀, x₀} : Set E) ∧
      TauCeti.fenchelConjugate (innerₗ E)
        (fun θ ↦ (supportFunction ({-x₀, x₀} : Set E) θ : EReal)) 0 = 0 := by
  have hmem_conv : (0 : E) ∈ convexHull ℝ ({-x₀, x₀} : Set E) := by
    have hcomb : (2⁻¹ : ℝ) • (-x₀) + (2⁻¹ : ℝ) • x₀ = 0 := by module
    exact hcomb ▸ convex_convexHull ℝ ({-x₀, x₀} : Set E)
      (subset_convexHull ℝ _ (mem_insert _ _))
      (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_singleton _)))
      (by positivity) (by positivity) (by norm_num)
  have hcpt : IsCompact ({-x₀, x₀} : Set E) := isCompact_singleton.insert (-x₀)
  refine ⟨hcpt, ?_,
    fenchelConjugate_supportFunction_eq_zero hcpt.isBounded (subset_closure hmem_conv)⟩
  simp only [mem_insert_iff, mem_singleton_iff, zero_eq_neg]; exact not_or.mpr ⟨hx₀, hx₀.symm⟩

/-- Closedness sharpness in `fenchelConjugate_supportFunction_eq_top` on `Ioo (-1 : ℝ) 1`. -/
theorem fenchelConjugate_supportFunction_Ioo_one :
    Bornology.IsBounded (Ioo (-1 : ℝ) 1) ∧ Convex ℝ (Ioo (-1 : ℝ) 1) ∧
      (1 : ℝ) ∉ Ioo (-1 : ℝ) 1 ∧
      TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun θ ↦ (supportFunction (Ioo (-1 : ℝ) 1) θ : EReal)) 1 = 0 := by
  have hcl : (1 : ℝ) ∈ closure (convexHull ℝ (Ioo (-1 : ℝ) 1)) := by
    rw [(convex_Ioo (-1 : ℝ) 1).convexHull_eq, closure_Ioo (by norm_num)]
    exact ⟨by norm_num, le_rfl⟩
  exact ⟨Metric.isBounded_Ioo (-1 : ℝ) 1, convex_Ioo (-1 : ℝ) 1, by simp,
    fenchelConjugate_supportFunction_eq_zero (Metric.isBounded_Ioo (-1 : ℝ) 1) hcl⟩

/-- Extended support function of the unbounded closed convex ray `Ici (0 : ℝ)`: equals `0` for
`θ ≤ 0` and `⊤` for `0 < θ` (showing that boundedness is needed to keep the support function
finite-valued everywhere). -/
theorem esupportFunction_Ici_zero (θ : ℝ) :
    esupportFunction (Ici (0 : ℝ)) θ = if θ ≤ 0 then 0 else ⊤ := by
  split_ifs with hθ
  · refine le_antisymm (esupportFunction_le fun η hη ↦ ?_) ?_
    · rw [← EReal.coe_zero, EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial]
      exact mul_nonpos_of_nonneg_of_nonpos hη hθ
    · simpa using le_esupportFunction (K := Ici (0 : ℝ)) (θ := θ) (η := 0) le_rfl
  · push Not at hθ
    refine (EReal.eq_top_iff_forall_lt _).mpr fun r ↦ ?_
    let η : ℝ := (max r 0 + 1) / θ
    have hη : η ∈ Ici (0 : ℝ) := div_nonneg (by positivity) hθ.le
    have hval : r < ⟪θ, η⟫_ℝ := by
      simp only [RCLike.inner_apply, conj_trivial, η]
      rw [div_mul_cancel₀ _ hθ.ne']
      linarith [le_max_left r 0]
    exact (EReal.coe_lt_coe_iff.mpr hval).trans_le (le_esupportFunction hη)

/-- Exact convex-indicator Fenchel duality on the unbounded closed convex ray `Ici (0 : ℝ)`:
the Fenchel conjugate of `esupportFunction (Ici (0 : ℝ))` is `0` on `[0, ∞)` (in particular `0`
at `1`) and `⊤` on `(-∞, 0)`. -/
theorem fenchelConjugate_esupportFunction_Ici_zero (η : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (esupportFunction (Ici (0 : ℝ))) η =
      if 0 ≤ η then 0 else ⊤ := by
  simpa only [mem_Ici] using
    fenchelConjugate_esupportFunction_eq_ite isClosed_Ici (convex_Ici 0) η

end Witnesses

end ProbabilityTheory
end
end
