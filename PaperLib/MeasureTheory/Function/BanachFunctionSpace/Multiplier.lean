module

public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.Basic
public import Mathlib.Algebra.Order.Module.PositiveLinearMap

import Mathlib.MeasureTheory.Function.Holder

/-!
# Pointwise Multiplication Operators and Multiplier Spaces of Köthe Function Spaces

Over a measure space $(\Omega, \Sigma, \mu)$, this module develops:
1. **Automatic continuity on Banach lattices**: every positive linear operator `T : X →ₚ[ℝ] Y` from
   a real Banach lattice `X` into a normed solid lattice `Y` is automatically bounded
   (`PositiveLinearMap.exists_norm_apply_le_of_banachLattice`) and bundles into `X →L[ℝ] Y`
   (`PositiveLinearMap.toContinuousLinearMapOfBanachLattice`).
2. **Multiplier space `MultiplierSpace μ X Y`**: algebraic, lattice, and operator-seminorm
   structure; automatic continuity (`MultiplierSpace.mulOp`) with `‖(|h|).mulOp‖ = ‖h.mulOp‖`;
   injectivity, Riesz–Fischer completeness, Köthe function space structure, range-inclusion Banach
   function space characterization, and isometric Fatou inheritance when `X` is a Banach function
   space.
3. **Maligranda–Persson multiplier theorems**: linear isometries
   `MultiplierSpace μ X X ≃ₗᵢ[ℝ] Lp ℝ ∞ μ` (`MultiplierSpace.equivLpTop`) and
   `MultiplierSpace μ (Lp ℝ p μ) (Lp ℝ q μ) ≃ₗᵢ[ℝ] Lp ℝ r μ` (`MultiplierSpace.lpEquivLp`) for
   `1 ≤ q ≤ p < ∞` with `q⁻¹ = p⁻¹ + r⁻¹` on finite measure spaces, plus atomless triviality
   (`MultiplierSpace.eq_zero_of_forall_exists_meas_lt`, `MultiplierSpace.subsingleton_lp_Icc_of_lt`)
   for `1 ≤ p < q ≤ ∞`.

## Main declarations

- `PositiveLinearMap`: `abs_apply_le_apply_abs_of_lattice`,
  `exists_norm_apply_le_of_banachLattice`, `toContinuousLinearMapOfBanachLattice`.
- `MultiplierSpace`: `ofAbsLe`, `mulLinearMap`, `mulOp`, `mulOpLM`, `mulOpLI`, `mulOp_injective`,
  `instCompleteSpace`, `instKoetheFunctionSpace`, `isBanachFunctionSpace_iff_range_subset`,
  `inclusionCLM`, `instHasIsometricFatouProperty`, `equivLpTop`, `lpEquivLp`,
  `eq_zero_of_forall_exists_meas_lt`, `subsingleton_of_forall_exists_meas_lt`,
  `subsingleton_lp_Icc_of_lt`, `nontrivial_and_subsingleton_lp_Icc`.
-/

public noncomputable section

open Filter Set
open scoped ENNReal NNReal Topology

/-! ### Automatic Continuity of Positive Linear Operators on Banach Lattices -/

namespace PositiveLinearMap

section OrderedLattice
variable {X Y : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
  [AddCommGroup Y] [Lattice Y] [Module ℝ Y]

/-- Every positive linear map between Riesz spaces satisfies `|T x| ≤ T |x|`. -/
theorem abs_apply_le_apply_abs_of_lattice (T : X →ₚ[ℝ] Y) (x : X) : |T x| ≤ T |x| :=
  sup_le (OrderHomClass.mono T (le_abs_self x))
    ((map_neg T x).symm.trans_le (OrderHomClass.mono T (neg_le_abs x)))
end OrderedLattice

section BanachLattice
variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y] [IsOrderedAddMonoid Y] [HasSolidNorm Y]

/-- **Automatic boundedness of positive linear operators on Banach lattices**: every positive linear
map `T : X →ₚ[ℝ] Y` from a real Banach lattice `X` into a normed solid lattice `Y` satisfies
`‖T x‖ ≤ C * ‖x‖` for some `C ≥ 0` and all `x : X`. -/
theorem exists_norm_apply_le_of_banachLattice (T : X →ₚ[ℝ] Y) :
    ∃ C ≥ 0, ∀ x : X, ‖T x‖ ≤ C * ‖x‖ := by
  by_contra h_unbdd; push Not at h_unbdd
  have hex : ∀ k : ℕ, ∃ u : X, 0 ≤ u ∧ ‖u‖ = 1 ∧ (k : ℝ) * (2 : ℝ) ^ k < ‖T u‖ := fun k ↦ by
    obtain ⟨w, hw⟩ := h_unbdd ((k : ℝ) * (2 : ℝ) ^ k) (by positivity)
    have hw_pos : 0 < ‖w‖ := by
      by_contra hw0
      simp [norm_eq_zero.mp (le_antisymm (not_lt.mp hw0) (norm_nonneg w))] at hw
    refine ⟨‖w‖⁻¹ • |w|, smul_nonneg (inv_nonneg.mpr hw_pos.le) (abs_nonneg w), ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), norm_abs_eq_norm,
        inv_mul_cancel₀ hw_pos.ne']
    · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
        lt_inv_mul_iff₀' hw_pos]
      exact hw.trans_le
        (HasSolidNorm.solid ((abs_apply_le_apply_abs_of_lattice T w).trans (le_abs_self _)))
  choose u hu_nn hu_norm hu_gt using hex
  let g : ℕ → X := fun k ↦ ((2 : ℝ)⁻¹ ^ k) • u k
  have hg_sum : Summable g := .of_norm <| summable_geometric_two.congr fun k ↦ by
    rw [one_div, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hu_norm k, mul_one]
  let S : X := ∑' k, g k
  have hle_S : ∀ m : ℕ, g m ≤ S := fun m ↦ by
    have htend := hg_sum.hasSum.tendsto_sum_nat.sub (tendsto_const_nhds (x := g m))
    have hev : ∀ᶠ N in atTop, 0 ≤ (∑ k ∈ Finset.range N, g k) - g m := by
      filter_upwards [eventually_gt_atTop m] with N hmN
      exact sub_nonneg.mpr (Finset.single_le_sum
        (fun k _ ↦ smul_nonneg (by positivity) (hu_nn k)) (Finset.mem_range.mpr hmN))
    exact sub_nonneg.mp
      ((MeasureTheory.KoetheFunctionSpace.isClosed_nonneg (X := X)).mem_of_tendsto htend hev)
  let m : ℕ := ⌊‖T S‖⌋₊ + 1
  have hm_le : ‖T (g m)‖ ≤ ‖T S‖ := HasSolidNorm.solid
    ((abs_of_nonneg (T.map_nonneg (smul_nonneg (by positivity) (hu_nn m)))).trans_le
      ((OrderHomClass.mono T (hle_S m)).trans (le_abs_self (T S))))
  have hm_gt : (m : ℝ) < ‖T (g m)‖ := by
    dsimp only [g]; rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (m : ℝ) = (2 : ℝ)⁻¹ ^ m * ((m : ℝ) * (2 : ℝ) ^ m) := by
          rw [mul_left_comm, inv_pow, inv_mul_cancel₀ (by positivity), mul_one]
      _ < (2 : ℝ)⁻¹ ^ m * ‖T (u m)‖ := mul_lt_mul_of_pos_left (hu_gt m) (by positivity)
  have hm_cast : (m : ℝ) = (⌊‖T S‖⌋₊ : ℝ) + 1 := by dsimp only [m]; push_cast; rfl
  linarith [Nat.lt_floor_add_one ‖T S‖, hm_gt, hm_le, hm_cast]

/-- Bundle a positive linear map from a real Banach lattice into a normed solid lattice as a
continuous linear map. -/
@[expose] def toContinuousLinearMapOfBanachLattice (T : X →ₚ[ℝ] Y) : X →L[ℝ] Y :=
  T.toLinearMap.mkContinuous (exists_norm_apply_le_of_banachLattice T).choose
    (exists_norm_apply_le_of_banachLattice T).choose_spec.2

/-- Defining identity for `PositiveLinearMap.toContinuousLinearMapOfBanachLattice`. -/
theorem toContinuousLinearMapOfBanachLattice_def (T : X →ₚ[ℝ] Y) :
    T.toContinuousLinearMapOfBanachLattice =
      T.toLinearMap.mkContinuous (exists_norm_apply_le_of_banachLattice T).choose
        (exists_norm_apply_le_of_banachLattice T).choose_spec.2 := rfl

@[simp, grind =] theorem toContinuousLinearMapOfBanachLattice_apply (T : X →ₚ[ℝ] Y) (x : X) :
    T.toContinuousLinearMapOfBanachLattice x = T x := rfl

@[simp, grind =] theorem toLinearMap_toContinuousLinearMapOfBanachLattice (T : X →ₚ[ℝ] Y) :
    (T.toContinuousLinearMapOfBanachLattice : X →ₗ[ℝ] Y) = T.toLinearMap := rfl
end BanachLattice

end PositiveLinearMap

namespace MeasureTheory

section AEEqFunHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma measurable_abs_coeFn (v : Ω →ₘ[μ] ℝ) : Measurable fun ω ↦ |v ω| :=
  continuous_abs.measurable.comp v.measurable

private lemma aeEqFun_mul_add (a b c : Ω →ₘ[μ] ℝ) : a * (b + c) = a * b + a * c :=
  AEEqFun.toGerm_injective (by simp [mul_add])

private lemma aeEqFun_add_mul (a b c : Ω →ₘ[μ] ℝ) : (a + b) * c = a * c + b * c :=
  AEEqFun.toGerm_injective (by simp [add_mul])

private lemma aeEqFun_mul_smul (r : ℝ) (a b : Ω →ₘ[μ] ℝ) : a * (r • b) = r • (a * b) := by
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_mul a (r • b), AEEqFun.coeFn_smul r b,
    AEEqFun.coeFn_smul r (a * b), AEEqFun.coeFn_mul a b] with ω h1 h2 h3 h4
  simp [h1, h2, h3, h4, mul_left_comm]

private lemma aeEqFun_smul_mul (r : ℝ) (a b : Ω →ₘ[μ] ℝ) : (r • a) * b = r • (a * b) := by
  rw [mul_comm, aeEqFun_mul_smul, mul_comm]

private lemma aeEqFun_zero_mul (a : Ω →ₘ[μ] ℝ) : (0 : Ω →ₘ[μ] ℝ) * a = 0 := by
  simpa using aeEqFun_smul_mul (0 : ℝ) a a

private lemma aeEqFun_neg_mul (a b : Ω →ₘ[μ] ℝ) : (-a) * b = -(a * b) := by
  simpa using aeEqFun_smul_mul (-1 : ℝ) a b

private lemma aeEqFun_mul_sub (a b c : Ω →ₘ[μ] ℝ) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, aeEqFun_mul_add, mul_comm a (-c), aeEqFun_neg_mul, mul_comm c a,
    ← sub_eq_add_neg]

private lemma aeEqFun_sub_mul (a b c : Ω →ₘ[μ] ℝ) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, aeEqFun_add_mul, aeEqFun_neg_mul, ← sub_eq_add_neg]

private lemma aeEqFun_abs_mul (a b : Ω →ₘ[μ] ℝ) : |a * b| = |a| * |b| := by
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_abs (a * b), AEEqFun.coeFn_mul a b, AEEqFun.coeFn_mul |a| |b|,
    AEEqFun.coeFn_abs a, AEEqFun.coeFn_abs b] with ω h1 h2 h3 h4 h5
  simp [h1, h2, h3, h4, h5, abs_mul]

private lemma aeEqFun_abs_abs (a : Ω →ₘ[μ] ℝ) : |(|a|)| = |a| := by
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_abs |a|, AEEqFun.coeFn_abs a] with ω h1 h2; rw [h1, h2, abs_abs]

private lemma aeEqFun_const_one_mul (a : Ω →ₘ[μ] ℝ) : AEEqFun.const Ω (1 : ℝ) * a = a := by
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_mul (AEEqFun.const Ω (1 : ℝ)) a, AEEqFun.coeFn_const Ω (1 : ℝ)]
    with ω h1 h2; simp [h1, h2]

private lemma aeEqFun_mul_const_one (a : Ω →ₘ[μ] ℝ) : a * AEEqFun.const Ω (1 : ℝ) = a := by
  rw [mul_comm, aeEqFun_const_one_mul]

private lemma aeEqFun_add_le_add_right {a b : Ω →ₘ[μ] ℝ} (h : a ≤ b) (c : Ω →ₘ[μ] ℝ) :
    a + c ≤ b + c := by
  rw [← AEEqFun.coeFn_le] at h ⊢
  filter_upwards [h, AEEqFun.coeFn_add a c, AEEqFun.coeFn_add b c] with ω hω h1 h2
  rw [h1, h2, Pi.add_apply, Pi.add_apply]; exact add_le_add_left hω (c ω)

private lemma aeEqFun_mul_nonneg {a b : Ω →ₘ[μ] ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rw [← AEEqFun.coeFn_le] at ha hb ⊢
  filter_upwards [ha, hb, (AEEqFun.coeFn_zero : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0),
    AEEqFun.coeFn_mul a b] with ω haω hbω h0ω hmω
  rw [h0ω] at haω hbω ⊢; rw [hmω, Pi.mul_apply]; exact mul_nonneg haω hbω

private lemma aeEqFun_abs_le_abs_iff {a b : Ω →ₘ[μ] ℝ} : |a| ≤ |b| ↔ ∀ᵐ ω ∂μ, |a ω| ≤ |b ω| := by
  rw [← AEEqFun.coeFn_le]
  exact ⟨fun h ↦ by filter_upwards [h, AEEqFun.coeFn_abs a, AEEqFun.coeFn_abs b] with ω hω ha hb
                    rwa [ha, hb] at hω,
         fun h ↦ by filter_upwards [h, AEEqFun.coeFn_abs a, AEEqFun.coeFn_abs b] with ω hω ha hb
                    rwa [ha, hb]⟩

private lemma aeEqFun_mul_abs_le_mul_abs {a₁ a₂ : Ω →ₘ[μ] ℝ} (h : |a₁| ≤ |a₂|)
    (b : Ω →ₘ[μ] ℝ) : |a₁ * b| ≤ |a₂ * b| := by
  rw [aeEqFun_abs_le_abs_iff] at h ⊢
  filter_upwards [h, AEEqFun.coeFn_mul a₁ b, AEEqFun.coeFn_mul a₂ b] with ω hω h1 h2
  rw [h1, h2, Pi.mul_apply, Pi.mul_apply, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)

private lemma eLpNorm_top_le_of_ae_abs_le {v : Ω →ₘ[μ] ℝ} {C : ℝ}
    (h : ∀ᵐ ω ∂μ, |v ω| ≤ C) : eLpNorm v ∞ μ ≤ ENNReal.ofReal C := by
  rw [eLpNorm_exponent_top v.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (h.mono fun _ hω ↦ by rwa [Real.norm_eq_abs])
end AEEqFunHelpers

/-! ### Multiplier Space `MultiplierSpace μ X Y` -/

/-- The *multiplier space* `ℳ(X(μ), Y(μ))` between two Köthe function spaces `X` and `Y` over
`(Ω, μ)`, consisting of classes `h ∈ L⁰(μ)` (`Ω →ₘ[μ] ℝ`) such that `h * toAEEqFun f` lies in
`range (toAEEqFun (X := Y))` for every `f : X`. -/
@[ext]
structure MultiplierSpace {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [KoetheFunctionSpace μ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    [KoetheFunctionSpace μ Y] where
  /-- Underlying `μ`-almost-everywhere equivalence class in `L⁰(μ)` (`Ω →ₘ[μ] ℝ`). -/
  val : Ω →ₘ[μ] ℝ
  /-- Pointwise multiplication by `val` maps `toAEEqFun f` into `range (toAEEqFun (X := Y))`. -/
  exists_toAEEqFun_eq_mul : ∀ f : X, ∃ g : Y,
    KoetheFunctionSpace.toAEEqFun (μ := μ) g = val * KoetheFunctionSpace.toAEEqFun (μ := μ) f

namespace MultiplierSpace

section KoethePair
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [KoetheFunctionSpace μ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [KoetheFunctionSpace μ Y]

/-- `MultiplierSpace.val` is injective. -/
theorem val_injective : Function.Injective (val : MultiplierSpace μ X Y → (Ω →ₘ[μ] ℝ)) :=
  fun _ _ ↦ MultiplierSpace.ext

/-- Any `v ∈ L⁰(μ)` dominated in absolute value by `h.val` belongs to `MultiplierSpace μ X Y`. -/
def ofAbsLe {v : Ω →ₘ[μ] ℝ} {h : MultiplierSpace μ X Y} (hle : |v| ≤ |h.val|) :
    MultiplierSpace μ X Y where
  val := v
  exists_toAEEqFun_eq_mul f :=
    let ⟨g, hg⟩ := h.exists_toAEEqFun_eq_mul f
    KoetheFunctionSpace.exists_of_abs_le _ g (hg.symm ▸ aeEqFun_mul_abs_le_mul_abs hle _)

/-- Defining identity for `MultiplierSpace.ofAbsLe`. -/
theorem ofAbsLe_def {v : Ω →ₘ[μ] ℝ} {h : MultiplierSpace μ X Y} (hle : |v| ≤ |h.val|) :
    (ofAbsLe hle).val = v := by rfl

@[simp, grind =] theorem val_ofAbsLe {v : Ω →ₘ[μ] ℝ} {h : MultiplierSpace μ X Y}
    (hle : |v| ≤ |h.val|) : (ofAbsLe hle).val = v := by rfl

/-- Zero multiplier in `MultiplierSpace μ X Y`. -/
instance instZero : Zero (MultiplierSpace μ X Y) :=
  ⟨⟨0, fun _ ↦ ⟨0, by rw [map_zero, aeEqFun_zero_mul]⟩⟩⟩

@[simp, grind =] theorem val_zero : (0 : MultiplierSpace μ X Y).val = 0 := rfl

/-- Pointwise addition on `MultiplierSpace μ X Y`. -/
instance instAdd : Add (MultiplierSpace μ X Y) where
  add h₁ h₂ := ⟨h₁.val + h₂.val, fun f ↦
    let ⟨g₁, hg₁⟩ := h₁.exists_toAEEqFun_eq_mul f
    let ⟨g₂, hg₂⟩ := h₂.exists_toAEEqFun_eq_mul f
    ⟨g₁ + g₂, by rw [map_add, hg₁, hg₂, aeEqFun_add_mul]⟩⟩

@[simp, grind =] theorem val_add (h₁ h₂ : MultiplierSpace μ X Y) :
    (h₁ + h₂).val = h₁.val + h₂.val := rfl

/-- Pointwise negation on `MultiplierSpace μ X Y`. -/
instance instNeg : Neg (MultiplierSpace μ X Y) where
  neg h := ⟨-h.val, fun f ↦
    let ⟨g, hg⟩ := h.exists_toAEEqFun_eq_mul f
    ⟨-g, by rw [map_neg, hg, aeEqFun_neg_mul]⟩⟩

@[simp, grind =] theorem val_neg (h : MultiplierSpace μ X Y) : (-h).val = -h.val := rfl

/-- Pointwise subtraction on `MultiplierSpace μ X Y`. -/
instance instSub : Sub (MultiplierSpace μ X Y) where
  sub h₁ h₂ := ⟨h₁.val - h₂.val, fun f ↦
    let ⟨g₁, hg₁⟩ := h₁.exists_toAEEqFun_eq_mul f
    let ⟨g₂, hg₂⟩ := h₂.exists_toAEEqFun_eq_mul f
    ⟨g₁ - g₂, by rw [map_sub, hg₁, hg₂, aeEqFun_sub_mul]⟩⟩

@[simp, grind =] theorem val_sub (h₁ h₂ : MultiplierSpace μ X Y) :
    (h₁ - h₂).val = h₁.val - h₂.val := rfl

/-- Scalar multiplication on `MultiplierSpace μ X Y`. -/
instance instSMul {R : Type*} [Semiring R] [Module R ℝ] [ContinuousConstSMul R ℝ]
    [Module R Y] [IsScalarTower R ℝ Y] [IsScalarTower R ℝ (Ω →ₘ[μ] ℝ)] :
    SMul R (MultiplierSpace μ X Y) where
  smul c h := ⟨c • h.val, fun f ↦
    let ⟨g, hg⟩ := h.exists_toAEEqFun_eq_mul f
    ⟨c • g, by
      rw [← smul_one_smul ℝ c g, map_smul, hg, ← smul_one_smul ℝ c h.val, aeEqFun_smul_mul,
        smul_one_smul]⟩⟩

@[simp, grind =] theorem val_smul {R : Type*} [Semiring R] [Module R ℝ] [ContinuousConstSMul R ℝ]
    [Module R Y] [IsScalarTower R ℝ Y] [IsScalarTower R ℝ (Ω →ₘ[μ] ℝ)]
    (c : R) (h : MultiplierSpace μ X Y) : (c • h).val = c • h.val := rfl

/-- Additive commutative group structure on `MultiplierSpace μ X Y`. -/
instance instAddCommGroup : AddCommGroup (MultiplierSpace μ X Y) :=
  val_injective.addCommGroup val val_zero val_add val_neg val_sub
    (fun h n ↦ val_smul n h) (fun h z ↦ val_smul z h)

/-- Real vector space structure on `MultiplierSpace μ X Y`. -/
instance instModule : Module ℝ (MultiplierSpace μ X Y) :=
  val_injective.module ℝ { toFun := val, map_zero' := val_zero, map_add' := val_add }
    (fun c h ↦ val_smul c h)

/-- Canonical linear embedding `val` of `MultiplierSpace μ X Y` into `L⁰(μ)`. -/
@[expose] def valLM : MultiplierSpace μ X Y →ₗ[ℝ] (Ω →ₘ[μ] ℝ) where
  toFun := val
  map_add' := val_add
  map_smul' c h := val_smul c h

@[simp, grind =] theorem valLM_apply (h : MultiplierSpace μ X Y) : valLM h = h.val := rfl

/-- `μ`-almost-everywhere order on `MultiplierSpace μ X Y`. -/
instance instLE : LE (MultiplierSpace μ X Y) := ⟨fun h₁ h₂ ↦ h₁.val ≤ h₂.val⟩

/-- Strict `μ`-almost-everywhere order on `MultiplierSpace μ X Y`. -/
instance instLT : LT (MultiplierSpace μ X Y) := ⟨fun h₁ h₂ ↦ h₁.val < h₂.val⟩

/-- Defining equivalence for the order on `MultiplierSpace μ X Y`. -/
theorem le_def {h₁ h₂ : MultiplierSpace μ X Y} : (h₁ ≤ h₂) = (h₁.val ≤ h₂.val) := rfl

@[simp, grind =] theorem val_le_val {h₁ h₂ : MultiplierSpace μ X Y} :
    h₁.val ≤ h₂.val ↔ h₁ ≤ h₂ := Iff.rfl

private lemma abs_sup_le_add (a b : Ω →ₘ[μ] ℝ) : |a ⊔ b| ≤ |(|a| + |b|)| := by
  rw [aeEqFun_abs_le_abs_iff]
  filter_upwards [AEEqFun.coeFn_sup a b, AEEqFun.coeFn_add |a| |b|, AEEqFun.coeFn_abs a,
    AEEqFun.coeFn_abs b] with ω hs ha habs₁ habs₂
  rw [hs, ha, Pi.add_apply, habs₁, habs₂]
  have h1 : -(|a ω| + |b ω|) ≤ a ω ⊔ b ω :=
    (neg_le.mpr ((neg_le_abs (a ω)).trans (le_add_of_nonneg_right (abs_nonneg _)))).trans
      le_sup_left
  have h2 : a ω ⊔ b ω ≤ |a ω| + |b ω| :=
    sup_le ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  exact (abs_le.mpr ⟨h1, h2⟩).trans (le_abs_self _)

private lemma exists_mul_sup (h₁ h₂ : MultiplierSpace μ X Y) (f : X) :
    ∃ g : Y, KoetheFunctionSpace.toAEEqFun (μ := μ) g =
      (h₁.val ⊔ h₂.val) * KoetheFunctionSpace.toAEEqFun (μ := μ) f := by
  let hsum : MultiplierSpace μ X Y :=
    ofAbsLe (aeEqFun_abs_abs h₁.val).le + ofAbsLe (aeEqFun_abs_abs h₂.val).le
  have hdom : |h₁.val ⊔ h₂.val| ≤ |hsum.val| := by
    simpa only [hsum, val_add, val_ofAbsLe] using abs_sup_le_add h₁.val h₂.val
  exact (ofAbsLe hdom).exists_toAEEqFun_eq_mul f

/-- Binary supremum on `MultiplierSpace μ X Y`. -/
instance instMax : Max (MultiplierSpace μ X Y) where
  max h₁ h₂ := ⟨h₁.val ⊔ h₂.val, by exact exists_mul_sup h₁ h₂⟩

@[simp, grind =] theorem val_sup (h₁ h₂ : MultiplierSpace μ X Y) :
    (h₁ ⊔ h₂).val = h₁.val ⊔ h₂.val := rfl

private lemma exists_mul_inf (h₁ h₂ : MultiplierSpace μ X Y) (f : X) :
    ∃ g : Y, KoetheFunctionSpace.toAEEqFun (μ := μ) g =
      (h₁.val ⊓ h₂.val) * KoetheFunctionSpace.toAEEqFun (μ := μ) f := by
  have heq : h₁.val ⊓ h₂.val = (-((-h₁) ⊔ (-h₂))).val := by
    rw [val_neg, val_sup, val_neg, val_neg]; apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_inf h₁.val h₂.val, AEEqFun.coeFn_neg ((-h₁.val) ⊔ (-h₂.val)),
      AEEqFun.coeFn_sup (-h₁.val) (-h₂.val), AEEqFun.coeFn_neg h₁.val, AEEqFun.coeFn_neg h₂.val]
      with ω h1 h2 h3 h4 h5
    rw [h1, h2, Pi.neg_apply, h3, h4, h5, Pi.neg_apply, Pi.neg_apply, neg_sup, neg_neg, neg_neg]
  rw [heq]; exact (-((-h₁) ⊔ (-h₂))).exists_toAEEqFun_eq_mul f

/-- Binary infimum on `MultiplierSpace μ X Y`. -/
instance instMin : Min (MultiplierSpace μ X Y) where
  min h₁ h₂ := ⟨h₁.val ⊓ h₂.val, by exact exists_mul_inf h₁ h₂⟩

@[simp, grind =] theorem val_inf (h₁ h₂ : MultiplierSpace μ X Y) :
    (h₁ ⊓ h₂).val = h₁.val ⊓ h₂.val := rfl

/-- Lattice structure on `MultiplierSpace μ X Y`. -/
instance instLattice : Lattice (MultiplierSpace μ X Y) :=
  val_injective.lattice val (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) val_sup val_inf

@[simp, grind =] theorem val_abs (h : MultiplierSpace μ X Y) : |h|.val = |h.val| := by
  change (h ⊔ -h).val = h.val ⊔ -h.val; rw [val_sup, val_neg]

/-- `MultiplierSpace μ X Y` is an ordered additive commutative group. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (MultiplierSpace μ X Y) where
  add_le_add_left _ _ hle g := aeEqFun_add_le_add_right hle g.val

/-- Nonnegative real scalar multiplication is monotone on `MultiplierSpace μ X Y`. -/
instance instPosSMulMono : PosSMulMono ℝ (MultiplierSpace μ X Y) where
  smul_le_smul_of_nonneg_left c hc h₁ h₂ hle := by
    rw [← val_le_val, val_smul, val_smul, ← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_smul c h₁.val, AEEqFun.coeFn_smul c h₂.val,
      AEEqFun.coeFn_le.mpr hle] with ω h1 h2 hω
    rw [h1, h2]; exact smul_le_smul_of_nonneg_left hω hc

/-! #### Linear and Continuous Multiplication Operators -/

/-- The unbundled linear multiplication operator `M_h : X →ₗ[ℝ] Y` associated to
`h : MultiplierSpace μ X Y`, characterized by `toAEEqFun (h.mulLinearMap f) = h.val * toAEEqFun f`.
-/
def mulLinearMap (h : MultiplierSpace μ X Y) : X →ₗ[ℝ] Y where
  toFun f := (h.exists_toAEEqFun_eq_mul f).choose
  map_add' f₁ f₂ := KoetheFunctionSpace.ext (μ := μ) <| by
    rw [(h.exists_toAEEqFun_eq_mul (f₁ + f₂)).choose_spec, map_add, map_add,
      (h.exists_toAEEqFun_eq_mul f₁).choose_spec, (h.exists_toAEEqFun_eq_mul f₂).choose_spec,
      aeEqFun_mul_add]
  map_smul' c f := KoetheFunctionSpace.ext (μ := μ) <| by
    rw [(h.exists_toAEEqFun_eq_mul (c • f)).choose_spec, RingHom.id_apply, map_smul, map_smul,
      (h.exists_toAEEqFun_eq_mul f).choose_spec, aeEqFun_mul_smul]

/-- Defining `L⁰(μ)` characterization of `MultiplierSpace.mulLinearMap`. -/
theorem toAEEqFun_mulLinearMap_apply (h : MultiplierSpace μ X Y) (f : X) :
    KoetheFunctionSpace.toAEEqFun (μ := μ) (h.mulLinearMap f) =
      h.val * KoetheFunctionSpace.toAEEqFun (μ := μ) f :=
  (h.exists_toAEEqFun_eq_mul f).choose_spec

/-- For `0 ≤ h` in `MultiplierSpace μ X Y`, `h.mulLinearMap` bundled as `X →ₚ[ℝ] Y`. -/
def posMulLinearMap {h : MultiplierSpace μ X Y} (hh : 0 ≤ h) : X →ₚ[ℝ] Y :=
  PositiveLinearMap.mk₀ h.mulLinearMap fun f hf ↦ by
    rw [KoetheFunctionSpace.nonneg_iff_toAEEqFun_nonneg (μ := μ), toAEEqFun_mulLinearMap_apply]
    exact aeEqFun_mul_nonneg hh ((KoetheFunctionSpace.nonneg_iff_toAEEqFun_nonneg (μ := μ)).mp hf)

@[simp, grind =] theorem posMulLinearMap_apply {h : MultiplierSpace μ X Y} (hh : 0 ≤ h) (f : X) :
    posMulLinearMap hh f = h.mulLinearMap f := by rfl

private lemma exists_norm_mulLinearMap_le (h : MultiplierSpace μ X Y) :
    ∃ C ≥ 0, ∀ f : X, ‖h.mulLinearMap f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC_nn, hC⟩ :=
    PositiveLinearMap.exists_norm_apply_le_of_banachLattice (posMulLinearMap (abs_nonneg h))
  refine ⟨C, hC_nn, fun f ↦ ?_⟩
  have heq : ‖h.mulLinearMap f‖ = ‖(|h|).mulLinearMap f‖ :=
    KoetheFunctionSpace.norm_eq_norm_of_abs_toAEEqFun_eq (μ := μ) <| by
      rw [toAEEqFun_mulLinearMap_apply, toAEEqFun_mulLinearMap_apply, val_abs, aeEqFun_abs_mul,
        aeEqFun_abs_mul, aeEqFun_abs_abs]
  exact heq.trans_le (hC f)

/-- **Automatic continuity of multiplication operators**: for every `h : MultiplierSpace μ X Y`,
the multiplication map `M_h : X → Y` is a continuous linear operator `X →L[ℝ] Y`. -/
def mulOp (h : MultiplierSpace μ X Y) : X →L[ℝ] Y :=
  h.mulLinearMap.mkContinuous (exists_norm_mulLinearMap_le h).choose
    (exists_norm_mulLinearMap_le h).choose_spec.2

@[simp, grind =] theorem coe_mulOp_toLinearMap (h : MultiplierSpace μ X Y) :
    (h.mulOp : X →ₗ[ℝ] Y) = h.mulLinearMap := by rfl

@[simp, grind =] theorem mulLinearMap_apply (h : MultiplierSpace μ X Y) (f : X) :
    h.mulLinearMap f = h.mulOp f := by rfl

/-- The `L⁰(μ)` class of `h.mulOp f` equals `h.val * toAEEqFun f`. -/
@[simp, grind =] theorem toAEEqFun_mulOp_apply (h : MultiplierSpace μ X Y) (f : X) :
    KoetheFunctionSpace.toAEEqFun (μ := μ) (h.mulOp f) =
      h.val * KoetheFunctionSpace.toAEEqFun (μ := μ) f :=
  toAEEqFun_mulLinearMap_apply h f

/-- Pointwise `μ`-a.e. representative formula for `h.mulOp f`. -/
theorem coeFn_toAEEqFun_mulOp_apply (h : MultiplierSpace μ X Y) (f : X) :
    (KoetheFunctionSpace.toAEEqFun (μ := μ) (h.mulOp f) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω :=
  toAEEqFun_mulOp_apply h f ▸ AEEqFun.coeFn_mul h.val (KoetheFunctionSpace.toAEEqFun (μ := μ) f)

/-- Lattice absolute value commutes with `mulOp` via `|h.mulOp f| = (|h|).mulOp |f|`. -/
@[simp, grind =] theorem abs_mulOp_apply (h : MultiplierSpace μ X Y) (f : X) :
    |h.mulOp f| = (|h|).mulOp |f| :=
  KoetheFunctionSpace.ext (μ := μ) <| by
    rw [KoetheFunctionSpace.toAEEqFun_abs, toAEEqFun_mulOp_apply, toAEEqFun_mulOp_apply, val_abs,
      KoetheFunctionSpace.toAEEqFun_abs, aeEqFun_abs_mul]

/-- For `0 ≤ h`, `h.mulOp` commutes with lattice absolute values: `h.mulOp |f| = |h.mulOp f|`. -/
theorem mulOp_abs_of_nonneg {h : MultiplierSpace μ X Y} (hh : 0 ≤ h) (f : X) :
    h.mulOp |f| = |h.mulOp f| := by symm; rw [abs_mulOp_apply, abs_of_nonneg hh]

/-- Pointwise norm invariance under taking `|f|`: `‖h.mulOp |f|‖ = ‖h.mulOp f‖`. -/
theorem norm_mulOp_abs (h : MultiplierSpace μ X Y) (f : X) : ‖h.mulOp |f|‖ = ‖h.mulOp f‖ :=
  KoetheFunctionSpace.norm_eq_norm_of_abs_toAEEqFun_eq (μ := μ) <| by
    rw [toAEEqFun_mulOp_apply, toAEEqFun_mulOp_apply, KoetheFunctionSpace.toAEEqFun_abs,
      aeEqFun_abs_mul, aeEqFun_abs_mul, aeEqFun_abs_abs]

/-- Pointwise norm invariance under taking `|h|`: `‖(|h|).mulOp f‖ = ‖h.mulOp f‖`. -/
theorem norm_abs_mulOp_apply (h : MultiplierSpace μ X Y) (f : X) :
    ‖(|h|).mulOp f‖ = ‖h.mulOp f‖ :=
  KoetheFunctionSpace.norm_eq_norm_of_abs_toAEEqFun_eq (μ := μ) <| by
    rw [toAEEqFun_mulOp_apply, toAEEqFun_mulOp_apply, val_abs, aeEqFun_abs_mul, aeEqFun_abs_mul,
      aeEqFun_abs_abs]

/-- The operator norm of `(|h|).mulOp` equals the operator norm of `h.mulOp`. -/
@[simp, grind =] theorem norm_abs_mulOp (h : MultiplierSpace μ X Y) : ‖(|h|).mulOp‖ = ‖h.mulOp‖ :=
  le_antisymm
    ((|h|).mulOp.opNorm_le_bound (norm_nonneg _) fun f ↦
      (norm_abs_mulOp_apply h f).trans_le (h.mulOp.le_opNorm f))
    (h.mulOp.opNorm_le_bound (norm_nonneg _) fun f ↦
      (norm_abs_mulOp_apply h f).symm.trans_le ((|h|).mulOp.le_opNorm f))

@[simp, grind =] theorem mulOp_zero : (0 : MultiplierSpace μ X Y).mulOp = 0 := by
  ext; exact KoetheFunctionSpace.ext (μ := μ) (by simp [aeEqFun_zero_mul])

@[simp, grind =] theorem mulOp_add (h₁ h₂ : MultiplierSpace μ X Y) :
    (h₁ + h₂).mulOp = h₁.mulOp + h₂.mulOp := by
  ext; exact KoetheFunctionSpace.ext (μ := μ) (by simp [aeEqFun_add_mul])

@[simp, grind =] theorem mulOp_neg (h : MultiplierSpace μ X Y) : (-h).mulOp = -h.mulOp := by
  ext; exact KoetheFunctionSpace.ext (μ := μ) (by simp [aeEqFun_neg_mul])

@[simp, grind =] theorem mulOp_sub (h₁ h₂ : MultiplierSpace μ X Y) :
    (h₁ - h₂).mulOp = h₁.mulOp - h₂.mulOp := by
  ext; exact KoetheFunctionSpace.ext (μ := μ) (by simp [aeEqFun_sub_mul])

@[simp, grind =] theorem mulOp_smul (c : ℝ) (h : MultiplierSpace μ X Y) :
    (c • h).mulOp = c • h.mulOp := by
  ext; exact KoetheFunctionSpace.ext (μ := μ) (by simp [aeEqFun_smul_mul])

/-- Linear map bundling `h ↦ h.mulOp` from `MultiplierSpace μ X Y` into `X →L[ℝ] Y`. -/
@[expose] def mulOpLM : MultiplierSpace μ X Y →ₗ[ℝ] (X →L[ℝ] Y) where
  toFun := mulOp
  map_add' := mulOp_add
  map_smul' c h := by simp [mulOp_smul]

/-- Defining identity for `MultiplierSpace.mulOpLM`. -/
theorem mulOpLM_def : (mulOpLM : MultiplierSpace μ X Y →ₗ[ℝ] (X →L[ℝ] Y)).toFun = mulOp := rfl

@[simp, grind =] theorem mulOpLM_apply (h : MultiplierSpace μ X Y) : mulOpLM h = h.mulOp := rfl

/-- Operator-seminorm structure on `MultiplierSpace μ X Y` with `‖h‖ = ‖h.mulOp‖`. -/
instance instSeminormedAddCommGroup : SeminormedAddCommGroup (MultiplierSpace μ X Y) :=
  SeminormedAddCommGroup.induced (MultiplierSpace μ X Y) (X →L[ℝ] Y) mulOpLM

/-- Untagged defining equation for the operator norm on `MultiplierSpace μ X Y`. -/
theorem norm_def (h : MultiplierSpace μ X Y) : ‖h‖ = ‖h.mulOp‖ := rfl

/-- Real normed space structure on `MultiplierSpace μ X Y`. -/
instance instNormedSpace : NormedSpace ℝ (MultiplierSpace μ X Y) :=
  NormedSpace.induced ℝ (MultiplierSpace μ X Y) (X →L[ℝ] Y) mulOpLM

/-- Linear isometry `h ↦ h.mulOp` from `MultiplierSpace μ X Y` into `X →L[ℝ] Y`. -/
@[expose] def mulOpLI : MultiplierSpace μ X Y →ₗᵢ[ℝ] (X →L[ℝ] Y) where
  toLinearMap := mulOpLM
  norm_map' _ := rfl

@[simp, grind =] theorem mulOpLI_apply (h : MultiplierSpace μ X Y) : mulOpLI h = h.mulOp := rfl

/-- Pointwise operator bound `‖h.mulOp f‖ ≤ ‖h‖ * ‖f‖`. -/
theorem norm_mulOp_apply_le (h : MultiplierSpace μ X Y) (f : X) : ‖h.mulOp f‖ ≤ ‖h‖ * ‖f‖ :=
  h.mulOp.le_opNorm f

/-- Criterion `‖h‖ ≤ C` from `0 ≤ C` and `∀ f, ‖h.mulOp f‖ ≤ C * ‖f‖`. -/
theorem norm_le_of_forall_norm_mulOp_le {h : MultiplierSpace μ X Y} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ f : X, ‖h.mulOp f‖ ≤ C * ‖f‖) : ‖h‖ ≤ C :=
  h.mulOp.opNorm_le_bound hC hb

/-- Solidity of the operator seminorm: `|h₁| ≤ |h₂|` implies `‖h₁‖ ≤ ‖h₂‖`. -/
theorem norm_le_norm_of_abs_le {h₁ h₂ : MultiplierSpace μ X Y} (hle : |h₁| ≤ |h₂|) :
    ‖h₁‖ ≤ ‖h₂‖ := by
  have hle_val : |h₁.val| ≤ |h₂.val| := by rw [← val_abs, ← val_abs]; exact hle
  exact norm_le_of_forall_norm_mulOp_le (norm_nonneg h₂) fun f ↦
    (KoetheFunctionSpace.norm_le_norm_of_abs_toAEEqFun_le (μ := μ) <| by
      rw [toAEEqFun_mulOp_apply, toAEEqFun_mulOp_apply]
      exact aeEqFun_mul_abs_le_mul_abs hle_val _).trans (norm_mulOp_apply_le h₂ f)

/-- Norm contraction for `ofAbsLe`: `‖ofAbsLe hle‖ ≤ ‖h‖`. -/
theorem norm_ofAbsLe_le {v : Ω →ₘ[μ] ℝ} {h : MultiplierSpace μ X Y} (hle : |v| ≤ |h.val|) :
    ‖ofAbsLe hle‖ ≤ ‖h‖ :=
  norm_le_norm_of_abs_le (by rw [← val_le_val, val_abs, val_abs, val_ofAbsLe]; exact hle)
end KoethePair

/-! ### Completeness, Köthe Structure, Inclusion, and Fatou Inheritance -/

section BanachDomain
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [KoetheFunctionSpace μ Y]

/-- Evaluating `h.mulOp` at `KoetheFunctionSpace.constOne μ X` recovers `h.val` in `L⁰(μ)`. -/
@[grind =] theorem toAEEqFun_mulOp_constOne (h : MultiplierSpace μ X Y) :
    KoetheFunctionSpace.toAEEqFun (μ := μ)
      (h.mulOp (KoetheFunctionSpace.constOne μ X)) = h.val := by
  rw [toAEEqFun_mulOp_apply, KoetheFunctionSpace.toAEEqFun_constOne, aeEqFun_mul_const_one]

/-- When `X` is a Banach function space, `h ↦ h.mulOp` is injective on `MultiplierSpace μ X Y`. -/
theorem mulOp_injective : Function.Injective (mulOp : MultiplierSpace μ X Y → (X →L[ℝ] Y)) :=
  fun h₁ h₂ heq ↦ MultiplierSpace.ext <| by
    rw [← toAEEqFun_mulOp_constOne h₁, ← toAEEqFun_mulOp_constOne h₂, heq]

/-- Operator-normed additive commutative group structure on `MultiplierSpace μ X Y`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (MultiplierSpace μ X Y) :=
  NormedAddCommGroup.ofSeparation fun _ hh ↦
    mulOp_injective ((norm_eq_zero.mp hh).trans mulOp_zero.symm)

/-- Solid norm instance on `MultiplierSpace μ X Y` when `X` is a Banach function space. -/
instance instHasSolidNorm : HasSolidNorm (MultiplierSpace μ X Y) where
  solid _ _ := norm_le_norm_of_abs_le

/-- **Completeness of the multiplier space**: when `X` is a Banach function space over `(Ω, μ)`,
`MultiplierSpace μ X Y` is complete in the operator norm. -/
instance instCompleteSpace : CompleteSpace (MultiplierSpace μ X Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_op : CauchySeq (fun n ↦ (u n).mulOp) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    simpa only [dist_eq_norm, ← mulOp_sub, ← norm_def] using hu
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hu_op
  let u₁ : X := KoetheFunctionSpace.constOne μ X
  let v : Ω →ₘ[μ] ℝ := KoetheFunctionSpace.toAEEqFun (μ := μ) (T u₁)
  have hu₁_tendsto : Tendsto (fun n ↦ (u n).mulOp u₁) atTop (nhds (T u₁)) :=
    ((ContinuousLinearMap.apply ℝ Y u₁).continuous.tendsto T).comp hT
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    KoetheFunctionSpace.exists_subseq_ae_tendsto_of_tendsto (μ := μ) hu₁_tendsto
  have hv_ae : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ (u (φ k)).val ω) atTop (nhds (v ω)) := by
    dsimp only [u₁, v] at hφ_ae ⊢; simp_rw [toAEEqFun_mulOp_constOne] at hφ_ae; exact hφ_ae
  have hTf_eq : ∀ f : X, KoetheFunctionSpace.toAEEqFun (μ := μ) (T f) =
      v * KoetheFunctionSpace.toAEEqFun (μ := μ) f := fun f ↦ by
    have hf_tendsto : Tendsto (fun k ↦ (u (φ k)).mulOp f) atTop (nhds (T f)) :=
      (((ContinuousLinearMap.apply ℝ Y f).continuous.tendsto T).comp hT).comp hφ_mono.tendsto_atTop
    obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
      KoetheFunctionSpace.exists_subseq_ae_tendsto_of_tendsto (μ := μ) hf_tendsto
    apply AEEqFun.ext
    filter_upwards [hψ_ae, hv_ae,
      ae_all_iff.mpr fun j ↦ coeFn_toAEEqFun_mulOp_apply (u (φ (ψ j))) f,
      AEEqFun.coeFn_mul v (KoetheFunctionSpace.toAEEqFun (μ := μ) f)]
      with ω hlim₁ hlim_v hmul_j hmul_v
    refine tendsto_nhds_unique hlim₁ ?_
    rw [hmul_v, Pi.mul_apply]
    exact ((hlim_v.comp hψ_mono.tendsto_atTop).mul_const _).congr fun j ↦ (hmul_j j).symm
  let h₀ : MultiplierSpace μ X Y := ⟨v, fun f ↦ ⟨T f, hTf_eq f⟩⟩
  have hh₀_op : h₀.mulOp = T := by
    ext f; exact KoetheFunctionSpace.ext (μ := μ) (by rw [toAEEqFun_mulOp_apply, hTf_eq f])
  exact ⟨h₀, tendsto_iff_norm_sub_tendsto_zero.mpr <| by
    simpa only [norm_def, mulOp_sub, hh₀_op] using tendsto_iff_norm_sub_tendsto_zero.mp hT⟩

/-- When `X` is a Banach function space over `(Ω, μ)`, `MultiplierSpace μ X Y` is a Köthe function
space over `(Ω, μ)`. -/
instance instKoetheFunctionSpace : KoetheFunctionSpace μ (MultiplierSpace μ X Y) where
  toAEEqFun := valLM
  toAEEqFun_injective := val_injective
  le_iff_toAEEqFun_le _ _ := Iff.rfl
  exists_of_abs_le _ _ hle := ⟨ofAbsLe hle, val_ofAbsLe hle⟩

/-- `KoetheFunctionSpace.toAEEqFun` on `MultiplierSpace μ X Y` is `MultiplierSpace.val`. -/
@[simp, grind =] theorem toAEEqFun_eq_val (h : MultiplierSpace μ X Y) :
    KoetheFunctionSpace.toAEEqFun (μ := μ) h = h.val := rfl

/-- **Banach function space criterion for `MultiplierSpace μ X Y`**: when `X` is a Banach function
space, `MultiplierSpace μ X Y` is a Banach function space over `(Ω, μ)` if and only if
`range (toAEEqFun (X := X)) ⊆ range (toAEEqFun (X := Y))`. -/
theorem isBanachFunctionSpace_iff_range_subset :
    IsBanachFunctionSpace μ (MultiplierSpace μ X Y) ↔
      Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := X)) ⊆
        Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := Y)) := by
  rw [isBanachFunctionSpace_iff]; constructor
  · rintro ⟨u, hu⟩ _ ⟨f, rfl⟩
    rw [toAEEqFun_eq_val] at hu
    exact ⟨u.mulOp f, by rw [toAEEqFun_mulOp_apply, hu, aeEqFun_const_one_mul]⟩
  · refine fun hsub ↦ ⟨⟨AEEqFun.const Ω (1 : ℝ), fun f ↦ ?_⟩, rfl⟩
    obtain ⟨g, hg⟩ := hsub (Set.mem_range_self f)
    exact ⟨g, by rw [hg, aeEqFun_const_one_mul]⟩

variable (μ X Y) in
/-- Continuous linear inclusion operator `X →L[ℝ] Y` induced by `1 ∈ MultiplierSpace μ X Y` when
`MultiplierSpace μ X Y` is a Banach function space. -/
@[expose] def inclusionCLM [IsBanachFunctionSpace μ (MultiplierSpace μ X Y)] : X →L[ℝ] Y :=
  (KoetheFunctionSpace.constOne μ (MultiplierSpace μ X Y)).mulOp

/-- Defining identity for `MultiplierSpace.inclusionCLM`. -/
theorem inclusionCLM_def [IsBanachFunctionSpace μ (MultiplierSpace μ X Y)] :
    inclusionCLM μ X Y = (KoetheFunctionSpace.constOne μ (MultiplierSpace μ X Y)).mulOp := rfl

/-- `inclusionCLM μ X Y` preserves `L⁰(μ)` classes (`toAEEqFun (inclusionCLM f) = toAEEqFun f`). -/
@[simp, grind =]
theorem toAEEqFun_inclusionCLM_apply [IsBanachFunctionSpace μ (MultiplierSpace μ X Y)] (f : X) :
    KoetheFunctionSpace.toAEEqFun (μ := μ) (inclusionCLM μ X Y f) =
      KoetheFunctionSpace.toAEEqFun (μ := μ) f := by
  have h1 : (KoetheFunctionSpace.constOne μ (MultiplierSpace μ X Y)).val =
      AEEqFun.const Ω (1 : ℝ) := by
    simpa only [toAEEqFun_eq_val] using
      KoetheFunctionSpace.toAEEqFun_constOne (μ := μ) (X := MultiplierSpace μ X Y)
  rw [inclusionCLM_def, toAEEqFun_mulOp_apply, h1, aeEqFun_const_one_mul]

/-- Injectivity of the continuous inclusion `inclusionCLM μ X Y : X →L[ℝ] Y`. -/
theorem inclusionCLM_injective [IsBanachFunctionSpace μ (MultiplierSpace μ X Y)] :
    Function.Injective (inclusionCLM μ X Y) :=
  fun f₁ f₂ h ↦ KoetheFunctionSpace.ext (μ := μ) <| by
    rw [← toAEEqFun_inclusionCLM_apply (X := X) (Y := Y) f₁,
      ← toAEEqFun_inclusionCLM_apply (X := X) (Y := Y) f₂, h]

/-- Operator norm of `inclusionCLM μ X Y` equals `‖constOne μ (MultiplierSpace μ X Y)‖`. -/
theorem norm_inclusionCLM [IsBanachFunctionSpace μ (MultiplierSpace μ X Y)] :
    ‖inclusionCLM μ X Y‖ = ‖KoetheFunctionSpace.constOne μ (MultiplierSpace μ X Y)‖ := rfl

/-- **Isometric Fatou inheritance**: if `X` is a Banach function space and `Y` has the isometric
Fatou property over `(Ω, μ)`, then `MultiplierSpace μ X Y` has the isometric Fatou property. -/
instance instHasIsometricFatouProperty [HasIsometricFatouProperty μ Y] :
    HasIsometricFatouProperty μ (MultiplierSpace μ X Y) where
  exists_toAEEqFun_eq_and_norm_le_of_monotone {h g} hh_mono hbdd hae := by
    obtain ⟨M, hM⟩ := hbdd
    have h_nonneg_apply : ∀ {f : X}, 0 ≤ f →
        ∃ y : Y, KoetheFunctionSpace.toAEEqFun (μ := μ) y =
          g * KoetheFunctionSpace.toAEEqFun (μ := μ) f ∧
          ∀ B : ℝ, (∀ n, ‖(h n).mulOp f‖ ≤ B) → ‖y‖ ≤ B := fun {f} hf ↦ by
      have hmono_f : Monotone fun n ↦ (h n).mulOp f := fun m n hmn ↦ by
        have hsub_nn : (0 : MultiplierSpace μ X Y) ≤ h n - h m := sub_nonneg.mpr (hh_mono hmn)
        change (h m).mulOp f ≤ (h n).mulOp f
        rw [← sub_nonneg, ← sub_apply, ← mulOp_sub,
          KoetheFunctionSpace.nonneg_iff_toAEEqFun_nonneg (μ := μ), toAEEqFun_mulOp_apply]
        exact aeEqFun_mul_nonneg hsub_nn
          ((KoetheFunctionSpace.nonneg_iff_toAEEqFun_nonneg (μ := μ)).mp hf)
      have hbdd_f : BddAbove (Set.range fun n ↦ ‖(h n).mulOp f‖) :=
        ⟨M * ‖f‖, Set.forall_mem_range.mpr fun n ↦ (norm_mulOp_apply_le (h n) f).trans
          (mul_le_mul_of_nonneg_right (hM (Set.mem_range_self n)) (norm_nonneg f))⟩
      have hae_f : ∀ᵐ ω ∂μ, Tendsto
          (fun n ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) ((h n).mulOp f) ω)
          atTop (nhds ((g * KoetheFunctionSpace.toAEEqFun (μ := μ) f) ω)) := by
        filter_upwards [hae, ae_all_iff.mpr fun n ↦ coeFn_toAEEqFun_mulOp_apply (h n) f,
          AEEqFun.coeFn_mul g (KoetheFunctionSpace.toAEEqFun (μ := μ) f)]
          with ω hlim hmul_n hmul_g
        rw [hmul_g, Pi.mul_apply]
        exact (hlim.mul_const _).congr fun n ↦ (hmul_n n).symm
      exact HasIsometricFatouProperty.exists_toAEEqFun_eq_and_norm_le_of_monotone
        hmono_f hbdd_f hae_f
    let hlim : MultiplierSpace μ X Y := ⟨g, fun f ↦
      let ⟨y₁, hy₁, _⟩ := h_nonneg_apply (posPart_nonneg f)
      let ⟨y₂, hy₂, _⟩ := h_nonneg_apply (negPart_nonneg f)
      ⟨y₁ - y₂, by rw [map_sub, hy₁, hy₂, ← aeEqFun_mul_sub, ← map_sub, posPart_sub_negPart]⟩⟩
    refine ⟨hlim, rfl, fun C hC ↦ norm_le_of_forall_norm_mulOp_le
      ((norm_nonneg (h 0)).trans (hC 0)) fun f ↦ ?_⟩
    obtain ⟨y, hy_eq, hy_le⟩ := h_nonneg_apply (abs_nonneg f)
    have hy_mul : hlim.mulOp |f| = y :=
      KoetheFunctionSpace.ext (μ := μ) (by rw [toAEEqFun_mulOp_apply, hy_eq])
    calc ‖hlim.mulOp f‖ = ‖y‖ := (norm_mulOp_abs hlim f).symm.trans (by rw [hy_mul])
      _ ≤ C * ‖|f|‖ := hy_le (C * ‖|f|‖) fun n ↦ (norm_mulOp_apply_le (h n) |f|).trans
          (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg |f|))
      _ = C * ‖f‖ := by rw [norm_abs_eq_norm]
end BanachDomain

/-! ### Maligranda–Persson Multiplier Theorems -/

section EndomorphismKoethe
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [KoetheFunctionSpace μ X]

private lemma lpTop_mul_abs_le (g : Lp ℝ ∞ μ) (f : X) :
    |(g : Ω →ₘ[μ] ℝ) * KoetheFunctionSpace.toAEEqFun (μ := μ) f| ≤
      |KoetheFunctionSpace.toAEEqFun (μ := μ) (‖g‖ • f)| := by
  rw [map_smul, aeEqFun_abs_le_abs_iff]
  have htop : eLpNorm g ∞ μ = eLpNormEssSup g μ := eLpNorm_exponent_top (Lp.aestronglyMeasurable g)
  filter_upwards [eNorm_ae_le_eLpNormEssSup g μ,
    AEEqFun.coeFn_mul (g : Ω →ₘ[μ] ℝ) (KoetheFunctionSpace.toAEEqFun (μ := μ) f),
    AEEqFun.coeFn_smul ‖g‖ (KoetheFunctionSpace.toAEEqFun (μ := μ) f)] with ω hω hmul hsmul
  have hgω : |g ω| ≤ ‖g‖ := by
    simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), Lp.norm_def, htop]
      using ENNReal.toReal_mono (htop ▸ Lp.eLpNorm_ne_top g) hω
  rw [hmul, hsmul, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul,
    abs_of_nonneg (norm_nonneg g)]
  exact mul_le_mul_of_nonneg_right hgω (abs_nonneg _)

/-- Embedding of `Lp ℝ ∞ μ` into `MultiplierSpace μ X X` for any Köthe function space `X`. -/
def ofLpTopEndo (g : Lp ℝ ∞ μ) : MultiplierSpace μ X X where
  val := (g : Ω →ₘ[μ] ℝ)
  exists_toAEEqFun_eq_mul f :=
    KoetheFunctionSpace.exists_of_abs_le _ (‖g‖ • f) (lpTop_mul_abs_le g f)

@[simp, grind =] theorem val_ofLpTopEndo (g : Lp ℝ ∞ μ) :
    (ofLpTopEndo g : MultiplierSpace μ X X).val = g := by rfl

private lemma norm_ofLpTopEndo_le (g : Lp ℝ ∞ μ) :
    ‖(ofLpTopEndo g : MultiplierSpace μ X X)‖ ≤ ‖g‖ :=
  norm_le_of_forall_norm_mulOp_le (norm_nonneg g) fun f ↦
    (KoetheFunctionSpace.norm_le_norm_of_abs_toAEEqFun_le (μ := μ) (y := ‖g‖ • f)
      (by rw [toAEEqFun_mulOp_apply, val_ofLpTopEndo]; exact lpTop_mul_abs_le g f)).trans_eq
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg g)])
end EndomorphismKoethe

section EndomorphismBanach
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X]

private lemma ae_abs_le_norm_of_endo (h : MultiplierSpace μ X X) : ∀ᵐ ω ∂μ, |h.val ω| ≤ ‖h‖ := by
  have hk : ∀ k : ℕ, ∀ᵐ ω ∂μ, |h.val ω| < ‖h‖ + 1 / ((k : ℝ) + 1) := fun k ↦ by
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hnn : 0 ≤ ‖h‖ + ε := add_nonneg (norm_nonneg h) hε.le
    let A : Set Ω := {ω : Ω | ‖h‖ + ε ≤ |h.val ω|}
    have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_abs_coeFn h.val)
    let u : X := KoetheFunctionSpace.indicatorConst μ X hA 1
    have hdom : |KoetheFunctionSpace.toAEEqFun (μ := μ) ((‖h‖ + ε) • u)| ≤
        |KoetheFunctionSpace.toAEEqFun (μ := μ) ((|h|).mulOp u)| := by
      rw [map_smul, toAEEqFun_mulOp_apply, val_abs, aeEqFun_abs_le_abs_iff]
      filter_upwards [KoetheFunctionSpace.coeFn_toAEEqFun_indicatorConst (μ := μ) (X := X) hA 1,
        AEEqFun.coeFn_smul (‖h‖ + ε) (KoetheFunctionSpace.toAEEqFun (μ := μ) u),
        AEEqFun.coeFn_mul |h.val| (KoetheFunctionSpace.toAEEqFun (μ := μ) u),
        AEEqFun.coeFn_abs h.val] with ω huω hsmul hmul habs
      rw [hsmul, hmul, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, huω, habs]
      by_cases hωA : ω ∈ A
      · have hle : ‖h‖ + ε ≤ |h.val ω| := hωA
        simp only [Set.indicator_of_mem hωA, mul_one, abs_of_nonneg hnn, abs_abs]; exact hle
      · simp [Set.indicator_of_notMem hωA]
    have hu_norm_le : (‖h‖ + ε) * ‖u‖ ≤ ‖h‖ * ‖u‖ := calc
      (‖h‖ + ε) * ‖u‖ = ‖(‖h‖ + ε) • u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ ≤ ‖(|h|).mulOp u‖ := KoetheFunctionSpace.norm_le_norm_of_abs_toAEEqFun_le (μ := μ) hdom
      _ ≤ ‖(|h|).mulOp‖ * ‖u‖ := (|h|).mulOp.le_opNorm u
      _ = ‖h‖ * ‖u‖ := by rw [norm_abs_mulOp, ← norm_def]
    have hu_zero : u = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u])
    have hμA : μ A = 0 :=
      (KoetheFunctionSpace.indicatorConst_eq_zero_iff (μ := μ) (X := X) hA one_ne_zero).mp hu_zero
    rw [ae_iff]; simpa only [A, not_lt] using hμA
  filter_upwards [ae_all_iff.mpr hk] with ω hω
  have htend := (tendsto_const_nhds (x := ‖h‖)).add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Eventually.of_forall fun k ↦ (hω k).le)

variable (μ X) in
/-- **Maligranda–Persson endomorphism multiplier theorem**: for any Banach function space `X` over
an arbitrary measure space `(Ω, μ)`, the multiplier space `MultiplierSpace μ X X` is linearly
isometric to `Lp ℝ ∞ μ`. -/
def equivLpTop : MultiplierSpace μ X X ≃ₗᵢ[ℝ] Lp ℝ ∞ μ where
  toFun h := ⟨h.val, Lp.mem_Lp_iff_eLpNorm_lt_top.mpr <|
    (eLpNorm_top_le_of_ae_abs_le (ae_abs_le_norm_of_endo h)).trans_lt ENNReal.ofReal_lt_top⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := ofLpTopEndo
  left_inv _ := MultiplierSpace.ext rfl
  right_inv _ := Subtype.ext rfl
  norm_map' h := by
    let g : Lp ℝ ∞ μ := ⟨h.val, Lp.mem_Lp_iff_eLpNorm_lt_top.mpr <|
      (eLpNorm_top_le_of_ae_abs_le (ae_abs_le_norm_of_endo h)).trans_lt ENNReal.ofReal_lt_top⟩
    exact le_antisymm (Lp.norm_def g ▸ (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (eLpNorm_top_le_of_ae_abs_le (ae_abs_le_norm_of_endo h))).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg h)))
      ((congrArg norm (MultiplierSpace.ext (by rfl : (ofLpTopEndo g).val = h.val))).symm.trans_le
        (norm_ofLpTopEndo_le g))

/-- The `L⁰(μ)` class of `equivLpTop μ X h` equals `h.val`. -/
@[simp, grind =] theorem coe_equivLpTop (h : MultiplierSpace μ X X) :
    (equivLpTop μ X h : Ω →ₘ[μ] ℝ) = h.val := by rfl

/-- The `L⁰(μ)` class of `(equivLpTop μ X).symm g` equals `(g : Ω →ₘ[μ] ℝ)`. -/
@[simp, grind =] theorem val_equivLpTop_symm (g : Lp ℝ ∞ μ) :
    ((equivLpTop μ X).symm g).val = (g : Ω →ₘ[μ] ℝ) := by rfl
end EndomorphismBanach

section LebesgueHolder
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q r : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Embedding of `Lp ℝ r μ` into `MultiplierSpace μ (Lp ℝ p μ) (Lp ℝ q μ)` via generalized Hölder's
inequality when `q⁻¹ = p⁻¹ + r⁻¹`. -/
def ofLpHolder (hqr : q⁻¹ = p⁻¹ + r⁻¹) (g : Lp ℝ r μ) :
    MultiplierSpace μ (Lp ℝ p μ) (Lp ℝ q μ) :=
  let _ : ENNReal.HolderTriple r p q := ⟨add_comm p⁻¹ r⁻¹ ▸ hqr.symm⟩
  { val := (g : Ω →ₘ[μ] ℝ)
    exists_toAEEqFun_eq_mul := fun f ↦ ⟨(g • f : Lp ℝ q μ), by
      apply AEEqFun.ext
      filter_upwards [Lp.coeFn_lpSMul (r := q) g f,
        AEEqFun.coeFn_mul (g : Ω →ₘ[μ] ℝ) (f : Ω →ₘ[μ] ℝ)] with ω h1 h2
      rw [KoetheFunctionSpace.toAEEqFun_lp, KoetheFunctionSpace.toAEEqFun_lp, h1, h2]; rfl⟩ }

@[simp, grind =] theorem val_ofLpHolder (hqr : q⁻¹ = p⁻¹ + r⁻¹) (g : Lp ℝ r μ) :
    (ofLpHolder hqr g).val = (g : Ω →ₘ[μ] ℝ) := by rfl

private lemma norm_ofLpHolder_le [Fact (1 ≤ r)] (hqr : q⁻¹ = p⁻¹ + r⁻¹) (g : Lp ℝ r μ) :
    ‖ofLpHolder hqr g‖ ≤ ‖g‖ := by
  let _ : ENNReal.HolderTriple r p q := ⟨add_comm p⁻¹ r⁻¹ ▸ hqr.symm⟩
  refine norm_le_of_forall_norm_mulOp_le (norm_nonneg g) fun f ↦ ?_
  have heq : (ofLpHolder hqr g).mulOp f = (g • f : Lp ℝ q μ) := KoetheFunctionSpace.ext (μ := μ) <|
    AEEqFun.ext <| by
      rw [toAEEqFun_mulOp_apply, val_ofLpHolder, KoetheFunctionSpace.toAEEqFun_lp,
        KoetheFunctionSpace.toAEEqFun_lp]
      filter_upwards [AEEqFun.coeFn_mul (g : Ω →ₘ[μ] ℝ) (f : Ω →ₘ[μ] ℝ),
        Lp.coeFn_lpSMul (r := q) g f] with ω h1 h2 using h1.trans h2.symm
  rw [heq]; exact Lp.norm_smul_le g f
end LebesgueHolder

section LebesgueFiniteMeasure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

private lemma eLpNorm_le_of_lp_multiplier (hp : p ≠ ∞) (hq_le_p : q ≤ p) (hqr : q⁻¹ = p⁻¹ + r⁻¹)
    (h : MultiplierSpace μ (Lp ℝ p μ) (Lp ℝ q μ)) :
    eLpNorm h.val r μ ≤ ENNReal.ofReal ‖h‖ := by
  by_cases hr_top : r = ∞
  · subst hr_top
    have hqp : q = p := inv_inj.mp (by simpa using hqr)
    subst hqp; exact eLpNorm_top_le_of_ae_abs_le (ae_abs_le_norm_of_endo h)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
    have hq_top : q ≠ ∞ := (hq_le_p.trans_lt hp.lt_top).ne
    have hp'_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hq'_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hr'_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
    have hinv_real : (q.toReal)⁻¹ = (p.toReal)⁻¹ + (r.toReal)⁻¹ := by
      have h1 := congrArg ENNReal.toReal hqr
      rwa [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0)
        (ENNReal.inv_ne_top.mpr hr0), ENNReal.toReal_inv, ENNReal.toReal_inv] at h1
    have hexp_q : (1 + r.toReal / p.toReal) * q.toReal = r.toReal := by
      have h1 : 1 / q.toReal = 1 / p.toReal + 1 / r.toReal := by
        simpa only [one_div] using hinv_real
      have h2 := congrArg (fun x ↦ x * (q.toReal * r.toReal)) h1
      field_simp at h2 ⊢; linarith
    let hN : ℕ → Ω → ℝ := fun N ω ↦ min |h.val ω| (N : ℝ)
    have hhN_nn : ∀ N ω, 0 ≤ hN N ω := fun N ω ↦ le_min (abs_nonneg _) (Nat.cast_nonneg N)
    have hhN_meas : ∀ N, Measurable (hN N) := fun N ↦
      (measurable_abs_coeFn h.val).min measurable_const
    let I : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ ω, ENNReal.ofReal ((hN N ω) ^ r.toReal) ∂μ
    have heLp_pow : ∀ (N : ℕ) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hst : s ≠ ∞) {β : ℝ}
        (hβ : β * s.toReal = r.toReal),
        eLpNorm (fun ω ↦ (hN N ω) ^ β) s μ = I N ^ (1 / s.toReal) :=
      fun N {s} hs0 hst {β} hβ ↦ by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 hst
          ((hhN_meas N).pow_const β).aestronglyMeasurable]
        congr 1; refine lintegral_congr fun ω ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (hhN_nn N ω) _),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hhN_nn N ω) _)
            (ENNReal.toReal_pos hs0 hst).le, ← Real.rpow_mul (hhN_nn N ω), hβ]
    have hI_bound : ∀ N : ℕ, I N ≤ ENNReal.ofReal ‖h‖ ^ r.toReal := fun N ↦ by
      have hI_lt : I N < ∞ := (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (hhN_nn N ω) (min_le_right _ _) hr'_pos.le)).trans_lt <| by
          rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
      by_cases hI0 : I N = 0
      · simp [hI0]
      let f_fn : Ω → ℝ := fun ω ↦ (hN N ω) ^ (r.toReal / p.toReal)
      have hf_mem : MemLp f_fn p μ := MemLp.of_bound ((hhN_meas N).pow_const _).aestronglyMeasurable
        ((N : ℝ) ^ (r.toReal / p.toReal)) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hhN_nn N ω) _)]
          exact Real.rpow_le_rpow (hhN_nn N ω) (min_le_right _ _) (by positivity))
      let fN : Lp ℝ p μ := hf_mem.toLp f_fn
      have heLp_fN : eLpNorm fN p μ = I N ^ (1 / p.toReal) :=
        (eLpNorm_congr_ae hf_mem.coeFn_toLp).trans
          (heLp_pow N hp0 hp (div_mul_cancel₀ _ hp'_pos.ne'))
      let g_fn : Ω → ℝ := fun ω ↦ (hN N ω) ^ (1 + r.toReal / p.toReal)
      have hg_le_mulOp : ∀ᵐ ω ∂μ, ‖g_fn ω‖ ≤ ‖(h.mulOp fN : Ω → ℝ) ω‖ := by
        filter_upwards [coeFn_toAEEqFun_mulOp_apply h fN, hf_mem.coeFn_toLp] with ω hmul hfω
        rw [KoetheFunctionSpace.toAEEqFun_lp, KoetheFunctionSpace.toAEEqFun_lp] at hmul
        rw [hmul, hfω, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (hhN_nn N ω) _),
          abs_of_nonneg (Real.rpow_nonneg (hhN_nn N ω) _),
          Real.rpow_add' (hhN_nn N ω) (by positivity), Real.rpow_one]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hhN_nn N ω) _)
      have hineq : I N ^ (1 / r.toReal) * I N ^ (1 / p.toReal) ≤
          ENNReal.ofReal ‖h‖ * I N ^ (1 / p.toReal) := by
        have h1 : 1 / q.toReal = 1 / r.toReal + 1 / p.toReal := by
          rw [add_comm]; simpa only [one_div] using hinv_real
        calc I N ^ (1 / r.toReal) * I N ^ (1 / p.toReal)
            = I N ^ (1 / q.toReal) := by rw [h1, ENNReal.rpow_add _ _ hI0 hI_lt.ne]
          _ = eLpNorm g_fn q μ := (heLp_pow N hq0 hq_top hexp_q).symm
          _ ≤ eLpNorm (h.mulOp fN) q μ :=
              eLpNorm_mono_ae ((hhN_meas N).pow_const _).aestronglyMeasurable hg_le_mulOp
          _ ≤ ENNReal.ofReal (‖h‖ * ‖fN‖) :=
              (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (h.mulOp fN))).symm.trans_le
                (ENNReal.ofReal_le_ofReal (norm_mulOp_apply_le h fN))
          _ = ENNReal.ofReal ‖h‖ * I N ^ (1 / p.toReal) := by
              rw [ENNReal.ofReal_mul (norm_nonneg h), Lp.norm_def,
                ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top fN), heLp_fN]
      have hIr_le : I N ^ (1 / r.toReal) ≤ ENNReal.ofReal ‖h‖ :=
        (ENNReal.mul_le_mul_iff_left
          (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hI_lt.ne).ne'
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hI_lt.ne)).mp hineq
      calc I N = (I N ^ (1 / r.toReal)) ^ r.toReal := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hr'_pos.ne', ENNReal.rpow_one]
        _ ≤ ENNReal.ofReal ‖h‖ ^ r.toReal := ENNReal.rpow_le_rpow hIr_le hr'_pos.le
    have hmono : Monotone (fun N ω ↦ ENNReal.ofReal ((hN N ω) ^ r.toReal)) := fun M N hMN ω ↦
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hhN_nn M ω)
        (min_le_min_left _ (Nat.cast_le.mpr hMN)) hr'_pos.le)
    have hsup_eq :
        ∀ ω, (⨆ N : ℕ, ENNReal.ofReal ((hN N ω) ^ r.toReal)) = ‖h.val ω‖ₑ ^ r.toReal := fun ω ↦ by
      refine le_antisymm (iSup_le fun N ↦ ?_) ?_
      · rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr'_pos.le]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (hhN_nn N ω) (min_le_left _ _) hr'_pos.le)
      · refine le_trans ?_
          (le_iSup (fun N : ℕ ↦ ENNReal.ofReal ((hN N ω) ^ r.toReal)) ⌈|h.val ω|⌉₊)
        rw [show hN ⌈|h.val ω|⌉₊ ω = |h.val ω| from min_eq_left (Nat.le_ceil _),
          Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr'_pos.le]
    have hlint : ∫⁻ ω, ‖h.val ω‖ₑ ^ r.toReal ∂μ ≤ ENNReal.ofReal ‖h‖ ^ r.toReal := by
      simp_rw [← hsup_eq]
      rw [lintegral_iSup (fun N ↦ ((hhN_meas N).pow_const _).ennreal_ofReal) hmono]
      exact iSup_le hI_bound
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top h.val.aestronglyMeasurable]
    exact (ENNReal.rpow_le_rpow hlint (by positivity)).trans_eq <| by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hr'_pos.ne', ENNReal.rpow_one]

/-- **Maligranda–Persson Lebesgue multiplier theorem**: over a finite measure space `(Ω, μ)`, for
`1 ≤ q ≤ p < ∞` and `1 ≤ r ≤ ∞` satisfying `q⁻¹ = p⁻¹ + r⁻¹`, the multiplier space
`MultiplierSpace μ (Lp ℝ p μ) (Lp ℝ q μ)` is linearly isometric to `Lp ℝ r μ`. -/
def lpEquivLp (hp : p ≠ ∞) (hq_le_p : q ≤ p) (hqr : q⁻¹ = p⁻¹ + r⁻¹) :
    MultiplierSpace μ (Lp ℝ p μ) (Lp ℝ q μ) ≃ₗᵢ[ℝ] Lp ℝ r μ where
  toFun h := ⟨h.val, Lp.mem_Lp_iff_eLpNorm_lt_top.mpr <|
    (eLpNorm_le_of_lp_multiplier hp hq_le_p hqr h).trans_lt ENNReal.ofReal_lt_top⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := ofLpHolder hqr
  left_inv _ := MultiplierSpace.ext rfl
  right_inv _ := Subtype.ext rfl
  norm_map' h := by
    let g : Lp ℝ r μ := ⟨h.val, Lp.mem_Lp_iff_eLpNorm_lt_top.mpr <|
      (eLpNorm_le_of_lp_multiplier hp hq_le_p hqr h).trans_lt ENNReal.ofReal_lt_top⟩
    exact le_antisymm (Lp.norm_def g ▸ (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (eLpNorm_le_of_lp_multiplier hp hq_le_p hqr h)).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg h)))
      ((congrArg norm (MultiplierSpace.ext (by rfl : (ofLpHolder hqr g).val = h.val))).symm.trans_le
        (norm_ofLpHolder_le hqr g))

/-- The `L⁰(μ)` class of `lpEquivLp hp hq_le_p hqr h` equals `h.val`. -/
@[simp, grind =] theorem coe_lpEquivLp (hp : p ≠ ∞) (hq_le_p : q ≤ p) (hqr : q⁻¹ = p⁻¹ + r⁻¹)
    (h : MultiplierSpace μ (Lp ℝ p μ) (Lp ℝ q μ)) :
    (lpEquivLp hp hq_le_p hqr h : Ω →ₘ[μ] ℝ) = h.val := by rfl

/-- The `L⁰(μ)` class of `(lpEquivLp hp hq_le_p hqr).symm g` equals `(g : Ω →ₘ[μ] ℝ)`. -/
@[simp, grind =] theorem val_lpEquivLp_symm (hp : p ≠ ∞) (hq_le_p : q ≤ p) (hqr : q⁻¹ = p⁻¹ + r⁻¹)
    (g : Lp ℝ r μ) : ((lpEquivLp hp hq_le_p hqr).symm g).val = (g : Ω →ₘ[μ] ℝ) := by rfl
end LebesgueFiniteMeasure

/-! #### Atomless Triviality for `1 ≤ p < q ≤ ∞` -/

section AtomlessMultipliers
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Atomless triviality of `MultiplierSpace μ (Lp ℝ p μ) (Lp ℝ q μ)` for `p < q`**: if every
measurable set of positive measure admits measurable subsets of arbitrarily small positive measure,
then every multiplier from `Lp ℝ p μ` to `Lp ℝ q μ` vanishes. -/
theorem eq_zero_of_forall_exists_meas_lt (hpq : p < q)
    (hμ : ∀ A : Set Ω, MeasurableSet A → 0 < μ A → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ B, MeasurableSet B ∧ B ⊆ A ∧ 0 < μ B ∧ μ B < ε)
    (h : MultiplierSpace μ (Lp ℝ p μ) (Lp ℝ q μ)) : h = 0 := by
  by_contra hh0
  have hval0 : ¬ ∀ᵐ ω ∂μ, h.val ω = 0 := fun hae ↦ hh0 <| MultiplierSpace.ext <| AEEqFun.ext <| by
    rw [val_zero]
    filter_upwards [hae, (AEEqFun.coeFn_zero : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0)] with ω h1 h2
    exact h1.trans h2.symm
  have hmeas_ne : μ {ω : Ω | h.val ω ≠ 0} ≠ 0 := by rwa [ae_iff] at hval0
  have hunion : {ω : Ω | h.val ω ≠ 0} =
      ⋃ k : ℕ, {ω : Ω | 1 / ((k : ℝ) + 1) ≤ |h.val ω|} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; constructor
    · intro hne; obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr hne); exact ⟨k, hk.le⟩
    · rintro ⟨k, hk⟩ h0
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      simp [h0] at hk; linarith
  have hex_k : ∃ k : ℕ, 0 < μ {ω : Ω | 1 / ((k : ℝ) + 1) ≤ |h.val ω|} := by
    by_contra hall; push Not at hall
    exact hmeas_ne (hunion ▸ measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp (hall k))
  obtain ⟨k, hk_pos⟩ := hex_k
  let ε₀ : ℝ := 1 / ((k : ℝ) + 1)
  have hε₀ : 0 < ε₀ := by positivity
  let A : Set Ω := {ω : Ω | ε₀ ≤ |h.val ω|}
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_abs_coeFn h.val)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_top : p ≠ ∞ := hpq.ne_top
  let α : ℝ := if q = ∞ then 1 / p.toReal else 1 / p.toReal - 1 / q.toReal
  have hα_pos : 0 < α := by
    dsimp only [α]; split_ifs with hq_top
    · have := ENNReal.toReal_pos hp0 hp_top; positivity
    · exact sub_pos.mpr (one_div_lt_one_div_of_lt (ENNReal.toReal_pos hp0 hp_top)
        ((ENNReal.toReal_lt_toReal hp_top hq_top).mpr hpq))
  have hC1_pos : 0 < ‖h‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg h) zero_lt_one
  let δ : ℝ := (ε₀ / (‖h‖ + 1)) ^ (1 / α)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε₀ hC1_pos) _
  obtain ⟨B, hB, hBA, hμB_pos, hμB_lt⟩ :=
    hμ A hA hk_pos (min 1 (ENNReal.ofReal δ)) (lt_min zero_lt_one (ENNReal.ofReal_pos.mpr hδ_pos))
  have hμB_top : μ B < ∞ := (hμB_lt.le.trans (min_le_left _ _)).trans_lt ENNReal.one_lt_top
  have hμB_real_pos : 0 < μ.real B := ENNReal.toReal_pos hμB_pos.ne' hμB_top.ne
  have hμB_real_lt : μ.real B < δ :=
    ((ENNReal.toReal_lt_toReal hμB_top.ne ENNReal.ofReal_ne_top).mpr
      (hμB_lt.trans_le (min_le_right _ _))).trans_eq (ENNReal.toReal_ofReal hδ_pos.le)
  let uB : Lp ℝ p μ := indicatorConstLp p hB hμB_top.ne (1 : ℝ)
  let vB : Lp ℝ q μ := indicatorConstLp q hB hμB_top.ne ε₀
  have hvB_le : ‖vB‖ ≤ ‖h‖ * ‖uB‖ := by
    refine (KoetheFunctionSpace.norm_le_norm_of_abs_toAEEqFun_le (μ := μ) ?_).trans
      (norm_mulOp_apply_le h uB)
    rw [toAEEqFun_mulOp_apply, KoetheFunctionSpace.toAEEqFun_lp, KoetheFunctionSpace.toAEEqFun_lp,
      aeEqFun_abs_le_abs_iff]
    filter_upwards [indicatorConstLp_coeFn (p := q) (hs := hB) (hμs := hμB_top.ne) (c := ε₀),
      indicatorConstLp_coeFn (p := p) (hs := hB) (hμs := hμB_top.ne) (c := (1 : ℝ)),
      AEEqFun.coeFn_mul h.val (uB : Ω →ₘ[μ] ℝ)] with ω hvω huω hmul
    rw [hvω, hmul, Pi.mul_apply, huω]
    by_cases hωB : ω ∈ B
    · have hωA : ε₀ ≤ |h.val ω| := hBA hωB
      simp [Set.indicator_of_mem hωB, abs_of_pos hε₀, hωA]
    · simp [Set.indicator_of_notMem hωB]
  have huB_norm : ‖uB‖ = μ.real B ^ (1 / p.toReal) := by simp [uB, norm_indicatorConstLp hp0 hp_top]
  have hstep : ε₀ ≤ ‖h‖ * μ.real B ^ α := by
    dsimp only [α]; split_ifs with hq_top
    · subst hq_top
      have hvB_norm : ‖vB‖ = ε₀ := by
        simp [vB, norm_indicatorConstLp_top hμB_pos.ne', abs_of_pos hε₀]
      rwa [hvB_norm, huB_norm] at hvB_le
    · have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
      have hvB_norm : ‖vB‖ = ε₀ * μ.real B ^ (1 / q.toReal) := by
        simp [vB, norm_indicatorConstLp hq0 hq_top, abs_of_pos hε₀]
      have hrpow_split : μ.real B ^ (1 / p.toReal) =
          μ.real B ^ (1 / p.toReal - 1 / q.toReal) * μ.real B ^ (1 / q.toReal) := by
        rw [← Real.rpow_add hμB_real_pos, sub_add_cancel]
      rw [hvB_norm, huB_norm, hrpow_split, ← mul_assoc] at hvB_le
      exact le_of_mul_le_mul_right hvB_le (Real.rpow_pos_of_pos hμB_real_pos _)
  have hlt_strict : ‖h‖ * μ.real B ^ α < ε₀ := calc
    ‖h‖ * μ.real B ^ α ≤ (‖h‖ + 1) * μ.real B ^ α :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hμB_real_pos.le _)
    _ < (‖h‖ + 1) * δ ^ α :=
      mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hμB_real_pos.le hμB_real_lt hα_pos) hC1_pos
    _ = ε₀ := by
      dsimp only [δ]
      rw [← Real.rpow_mul (div_pos hε₀ hC1_pos).le, one_div_mul_cancel hα_pos.ne', Real.rpow_one,
        mul_div_cancel₀ _ hC1_pos.ne']
  exact hlt_strict.not_ge hstep

/-- Subsingleton form of atomless multiplier triviality for `1 ≤ p < q ≤ ∞`. -/
theorem subsingleton_of_forall_exists_meas_lt (hpq : p < q)
    (hμ : ∀ A : Set Ω, MeasurableSet A → 0 < μ A → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ B, MeasurableSet B ∧ B ⊆ A ∧ 0 < μ B ∧ μ B < ε) :
    Subsingleton (MultiplierSpace μ (Lp ℝ p μ) (Lp ℝ q μ)) :=
  Subsingleton.intro fun h₁ h₂ ↦
    sub_eq_zero.mp (eq_zero_of_forall_exists_meas_lt hpq hμ (h₁ - h₂))
end AtomlessMultipliers

section UnitIntervalLebesgue

private lemma exists_meas_lt_Icc (A : Set ℝ) (hA : MeasurableSet A)
    (hμA : 0 < ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) A) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ B, MeasurableSet B ∧ B ⊆ A ∧
      0 < ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) B ∧
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) B < ε := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have hfin : Fact ((volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) < ∞) := ⟨measure_Icc_lt_top⟩
  let φ : ℝ → ℝ := fun t ↦ μ₀.real (A ∩ Set.Icc 0 t)
  have hφ0 : φ 0 = 0 := by
    have hsub : A ∩ Set.Icc (0 : ℝ) 0 ⊆ {0} := fun x hx ↦
      Set.mem_singleton_iff.mpr (le_antisymm hx.2.2 hx.2.1)
    have h0 : μ₀ (A ∩ Set.Icc 0 0) = 0 := measure_mono_null hsub
      (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) bot_le)
    dsimp only [φ]; rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hφ1 : φ 1 = μ₀.real A := by
    dsimp only [φ, μ₀]
    rw [measureReal_def, measureReal_def, Measure.restrict_apply (hA.inter measurableSet_Icc),
      Measure.restrict_apply hA, Set.inter_assoc, Set.inter_self]
  have hφ_lip : LipschitzOnWith 1 φ (Set.Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s _ t _ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    have hstep : ∀ u v : ℝ, u ≤ v → |φ v - φ u| ≤ v - u := fun u v huv ↦ by
      have hsub_uv : A ∩ Set.Icc 0 u ⊆ A ∩ Set.Icc 0 v :=
        Set.inter_subset_inter_right A (Set.Icc_subset_Icc_right huv)
      have hdiff_sub : (A ∩ Set.Icc 0 v) \ (A ∩ Set.Icc 0 u) ⊆ Set.Ioc u v := fun x hx ↦
        ⟨not_le.mp fun hxu ↦ hx.2 ⟨hx.1.1, hx.1.2.1, hxu⟩, hx.1.2.2⟩
      rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hsub_uv (measure_lt_top μ₀ _).ne))]
      have hunion_set :
          (A ∩ Set.Icc 0 u) ∪ ((A ∩ Set.Icc 0 v) \ (A ∩ Set.Icc 0 u)) = A ∩ Set.Icc 0 v := by
        ext x; have := @hsub_uv x; change x ∈ _ ∨ (x ∈ _ ∧ x ∉ _) ↔ x ∈ _; tauto
      have hunion_eq : φ v = φ u + μ₀.real ((A ∩ Set.Icc 0 v) \ (A ∩ Set.Icc 0 u)) := calc
        φ v = μ₀.real ((A ∩ Set.Icc 0 u) ∪ ((A ∩ Set.Icc 0 v) \ (A ∩ Set.Icc 0 u))) := by
          dsimp only [φ]; rw [hunion_set]
        _ = φ u + μ₀.real ((A ∩ Set.Icc 0 v) \ (A ∩ Set.Icc 0 u)) :=
          measureReal_union disjoint_sdiff_self_right
            ((hA.inter measurableSet_Icc).diff (hA.inter measurableSet_Icc))
            (measure_lt_top μ₀ _).ne (measure_lt_top μ₀ _).ne
      rw [show φ v - φ u = μ₀.real ((A ∩ Set.Icc 0 v) \ (A ∩ Set.Icc 0 u)) by linarith]
      calc μ₀.real ((A ∩ Set.Icc 0 v) \ (A ∩ Set.Icc 0 u))
          ≤ (volume : Measure ℝ).real (Set.Ioc u v) :=
            (measureReal_mono hdiff_sub (measure_lt_top μ₀ _).ne).trans
              (ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
                (Measure.restrict_apply_le _ _))
        _ = v - u := by
            rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]; exact hstep s t hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]; exact hstep t s hts
  let m : ℝ≥0∞ := min (μ₀ A) ε
  have hm_pos : 0 < m := lt_min hμA hε
  have hm_top : m < ∞ := (min_le_left _ _).trans_lt (measure_lt_top μ₀ A)
  let y : ℝ := m.toReal / 2
  have hy_pos : 0 < y := half_pos (ENNReal.toReal_pos hm_pos.ne' hm_top.ne)
  have hy_mem : y ∈ Set.Icc (φ 0) (φ 1) := by
    rw [hφ0, hφ1]
    exact ⟨hy_pos.le, (half_le_self ENNReal.toReal_nonneg).trans
      (ENNReal.toReal_mono (measure_lt_top μ₀ A).ne (min_le_left _ _))⟩
  obtain ⟨t, _, hφt⟩ := intermediate_value_Icc (zero_le_one' ℝ) hφ_lip.continuousOn hy_mem
  refine ⟨A ∩ Set.Icc 0 t, hA.inter measurableSet_Icc, Set.inter_subset_left, ?_, ?_⟩
  · refine pos_iff_ne_zero.mpr fun h0 ↦ hy_pos.ne' ?_
    have hBt_real : (μ₀ (A ∩ Set.Icc 0 t)).toReal = y := hφt
    rw [← hBt_real, h0, ENNReal.toReal_zero]
  · have hBt_eq : μ₀ (A ∩ Set.Icc 0 t) = ENNReal.ofReal y := by
      rw [← ENNReal.ofReal_toReal (measure_lt_top μ₀ (A ∩ Set.Icc 0 t)).ne]
      exact congrArg ENNReal.ofReal hφt
    have hlt_m : ENNReal.ofReal y < m := by
      rw [← ENNReal.ofReal_toReal hm_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hm_pos.ne' hm_top.ne)).mpr
        (half_lt_self (ENNReal.toReal_pos hm_pos.ne' hm_top.ne))
    exact (hBt_eq ▸ hlt_m).trans_le (min_le_right _ _)

/-- **Triviality of `MultiplierSpace` from `Lp ℝ p [0, 1]` to `Lp ℝ q [0, 1]` for `1 ≤ p < q ≤ ∞`**:
no nonzero pointwise multiplier maps `L^p([0, 1])` into `L^q([0, 1])` when `p < q`. -/
theorem subsingleton_lp_Icc_of_lt {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p < q) :
    Subsingleton (MultiplierSpace ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Lp ℝ p ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
      (Lp ℝ q ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) :=
  subsingleton_of_forall_exists_meas_lt hpq exists_meas_lt_Icc

/-- Concrete benchmark contrast on `([0, 1], dx)`: `MultiplierSpace` from `L²([0, 1])` to
`L¹([0, 1])` is a nontrivial Banach function space with the isometric Fatou property, whereas
`MultiplierSpace` from `L¹([0, 1])` to `L²([0, 1])` is trivial. -/
theorem nontrivial_and_subsingleton_lp_Icc :
    Nontrivial (MultiplierSpace ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
        (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
      IsBanachFunctionSpace ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (MultiplierSpace ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
          (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
          (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
      HasIsometricFatouProperty ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (MultiplierSpace ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
          (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
          (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
      Subsingleton (MultiplierSpace ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
        (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have hfin : Fact ((volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) < ∞) := ⟨measure_Icc_lt_top⟩
  have hqr : (1 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
    (ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1).symm
  let e := lpEquivLp (μ := μ₀) (p := 2) (q := 1) (r := 2) (by norm_num) (by norm_num) hqr
  have _ : Nontrivial (Lp ℝ 2 μ₀) := nontrivial_and_isBanachFunctionSpace_lp_two_Icc.1
  have hbfs : IsBanachFunctionSpace μ₀ (MultiplierSpace μ₀ (Lp ℝ 2 μ₀) (Lp ℝ 1 μ₀)) :=
    ⟨⟨e.symm (KoetheFunctionSpace.constOne μ₀ (Lp ℝ 2 μ₀)), by
      rw [toAEEqFun_eq_val, val_lpEquivLp_symm]
      exact KoetheFunctionSpace.toAEEqFun_constOne (μ := μ₀) (X := Lp ℝ 2 μ₀)⟩⟩
  exact ⟨e.toEquiv.nontrivial, hbfs, inferInstance, subsingleton_lp_Icc_of_lt (by norm_num)⟩
end UnitIntervalLebesgue

end MultiplierSpace

end MeasureTheory
