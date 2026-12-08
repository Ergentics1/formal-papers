module

public import PaperLib.Topology.MetricSpace.AssouadDimension
public import PaperLib.Topology.MetricSpace.UniformPorosity
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Carnot Dilations, the Korányi–Cygan Gauge, Vertical Unrectifiability, and Assouad Dimension 4

This module develops the metric geometry of the Korányi–Cygan homogeneous gauge on
`TauCeti.HeisenbergGroup ℝ` alongside parabolic Carnot dilations over commutative rings,
unrectifiability of the vertical center, and exact Assouad dimensions distinguishing Korányi
Heisenberg space from Euclidean spaces up to bi-Lipschitz maps.

## Main declarations

- `TauCeti.HeisenbergGroup.dilation`, `TauCeti.HeisenbergGroup.dilationMulAut`,
  `TauCeti.HeisenbergGroup.dilationMulAutHom`: Carnot dilation endomorphisms and unit automorphisms.
- `TauCeti.HeisenbergGroup.balancedZ`, `TauCeti.HeisenbergGroup.balancedZ_mul`: balanced vertical
  coordinate `z - x * y / 2` and its symplectic multiplication law.
- `TauCeti.HeisenbergGroup.koranyiNorm`, `TauCeti.HeisenbergGroup.koranyiNorm_eq_rpow`,
  `TauCeti.HeisenbergGroup.koranyiNorm_mul_le`: Korányi–Cygan homogeneous norm and Cygan's exact
  triangle inequality.
- `TauCeti.HeisenbergGroup.WithKoranyiMetric`, `TauCeti.HeisenbergGroup.toKoranyi`,
  `TauCeti.HeisenbergGroup.ofKoranyi`, `TauCeti.HeisenbergGroup.isometry_mul_left`,
  `TauCeti.HeisenbergGroup.dist_dilation`,
  `TauCeti.HeisenbergGroup.WithKoranyiMetric.homeomorphProd`: Korányi metric space on
  `HeisenbergGroup ℝ`, left-translation isometries, Carnot scaling, homeomorphism with
  `ℝ × ℝ × ℝ`, and completeness.
- `TauCeti.HeisenbergGroup.dist_zAxis`,
  `TauCeti.HeisenbergGroup.eVariationOn_eq_top_of_mapsTo_zAxis`: square-root vertical metric and
  infinite total variation of nonconstant continuous vertical curves.
- `TauCeti.HeisenbergGroup.assouadDim_univ_withKoranyiMetric`,
  `TauCeti.HeisenbergGroup.isDoubling_withKoranyiMetric`,
  `TauCeti.HeisenbergGroup.not_exists_biLipschitzWith_withKoranyiMetric_euclideanSpace`: Assouad
  dimension `4`, metric doubling, and bi-Lipschitz non-embeddability into `ℝ^d` (`d ≤ 3`).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

/-! ### Multi-Scale Packing Lower Bound for Assouad Dimension -/

namespace Metric

private lemma one_le_abs_sub_natCast_of_ne {a b : ℕ} (hab : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    rw [abs_of_nonneg (by linarith)]; linarith

private lemma natCast_le_assouadDim_univ_of_packing {X : Type*} [PseudoMetricSpace X]
    {d : ℕ} {x₀ : X} {α : ℝ≥0} (hα : 1 ≤ α)
    (hpack : ∀ N : ℕ, 1 ≤ N →
      ∃ (ι : Type) (_ : Fintype ι) (g : ι → X),
        Fintype.card ι = N ^ d ∧ Function.Injective g ∧
        range g ⊆ closedBall x₀ (α * N) ∧
        ∀ i j, i ≠ j → (2 : ℝ) ≤ dist (g i) (g j)) :
    (d : ℝ≥0∞) ≤ assouadDim (univ : Set X) := by
  rcases Nat.eq_zero_or_pos d with rfl | _
  · simp
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  by_contra! hs_lt
  have hsd : (s : ℝ) < d := by exact_mod_cast hs_lt
  have htend : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ ((d : ℝ) - (s : ℝ)))) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hsd)).comp tendsto_natCast_atTop_atTop
  let κ : ℝ≥0 := (4 / 3 : ℝ≥0) * α
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (htend.eventually_gt_atTop ((C : ℝ) * (κ : ℝ) ^ (s : ℝ)))
  let N : ℕ := max M 1
  have hN1 : 1 ≤ N := le_max_right M 1; have hN_pos : (0 : ℝ) < N := by positivity
  let r : ℝ≥0 := 3 / 4; let R : ℝ≥0 := α * N
  have hr_pos : 0 < r := by norm_num [r]
  have hrR : r ≤ R := by
    rw [← NNReal.coe_le_coe]; dsimp [r, R]; push_cast
    nlinarith [(by exact_mod_cast hα : (1 : ℝ) ≤ α), (by exact_mod_cast hN1 : (1 : ℝ) ≤ N)]
  obtain ⟨ι, _, g, hcard, hg_inj, hsub, hsep_dist⟩ := hpack N hN1
  have hG_sub : range g ⊆ univ ∩ closedBall x₀ R := subset_inter (subset_univ _) hsub
  have hG_sep : IsSeparated (2 * r) (range g) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have h2r_lt : (((2 * r : ℝ≥0) : ℝ)) < dist (g i) (g j) := by
      rw [show (((2 * r : ℝ≥0) : ℝ)) = 3 / 2 by dsimp [r]; norm_num]
      linarith [hsep_dist i j fun h ↦ hne (congrArg g h)]
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr h2r_lt |>.trans_eq' (by simp)
  have hG_card : (range g).encard = (N ^ d : ℕ) := by
    rw [show range g = g '' (Finset.univ : Finset ι) by simp, hg_inj.injOn.encard_image,
      Set.encard_coe_eq_coe_finsetCard, Finset.card_univ, hcard]
  have hext_ge : ((N ^ d : ℕ) : ℕ∞) ≤ externalCoveringNumber r (univ ∩ closedBall x₀ R) :=
    hG_card.symm.trans_le ((hG_sep.encard_le_packingNumber hG_sub).trans
      (packingNumber_two_mul_le_externalCoveringNumber r _))
  have hcomb : (((N ^ d : ℕ) : ℕ∞) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ)) :=
    (ENat.toENNReal_mono hext_ge).trans (hC (mem_univ x₀) hr_pos hrR)
  rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcomb
  rw [show (R / r : ℝ≥0) = κ * N by dsimp [R, r, κ]; ext; push_cast; ring, NNReal.mul_rpow] at hcomb
  push_cast at hcomb
  have hmul_gt := mul_lt_mul_of_pos_right (hM N (le_max_left M 1))
    (Real.rpow_pos_of_pos hN_pos (s : ℝ))
  rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_natCast] at hmul_gt
  linarith

end Metric

namespace TauCeti.HeisenbergGroup

/-! ### Heisenberg Carnot Dilations over a Commutative Ring -/

section Dilation

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, the anisotropic **Heisenberg Carnot dilation** `δ_r` by `r : R`
is the group endomorphism `⟨x, y, z⟩ ↦ ⟨r * x, r * y, r ^ 2 * z⟩`. -/
def dilation (r : R) : HeisenbergGroup R →* HeisenbergGroup R where
  toFun p := ⟨r * p.x, r * p.y, r ^ 2 * p.z⟩
  map_one' := by ext <;> simp
  map_mul' p q := by ext <;> simp only [mul_x, mul_y, mul_z] <;> ring

/-- Definitional coordinate expansion of `HeisenbergGroup.dilation`. -/
theorem dilation_def (r : R) (p : HeisenbergGroup R) :
    dilation r p = ⟨r * p.x, r * p.y, r ^ 2 * p.z⟩ := rfl

/-- First horizontal coordinate of `HeisenbergGroup.dilation r p`. -/
@[simp, grind =] theorem dilation_x (r : R) (p : HeisenbergGroup R) :
    (dilation r p).x = r * p.x := rfl

/-- Second horizontal coordinate of `HeisenbergGroup.dilation r p`. -/
@[simp, grind =] theorem dilation_y (r : R) (p : HeisenbergGroup R) :
    (dilation r p).y = r * p.y := rfl

/-- Vertical coordinate of `HeisenbergGroup.dilation r p`. -/
@[simp, grind =] theorem dilation_z (r : R) (p : HeisenbergGroup R) :
    (dilation r p).z = r ^ 2 * p.z := rfl

/-- Dilation by `1 : R` is the identity endomorphism of `HeisenbergGroup R`. -/
@[simp] theorem dilation_one :
    dilation (1 : R) = MonoidHom.id (HeisenbergGroup R) := by ext <;> simp

/-- Carnot dilations compose multiplicatively: `dilation (r * s) = (dilation r).comp (dilation s)`.
-/
theorem dilation_mul (r s : R) : dilation (r * s) = (dilation r).comp (dilation s) := by
  ext <;> simp only [MonoidHom.comp_apply, dilation_x, dilation_y, dilation_z] <;> ring

/-- Iterated Carnot dilation `dilation r (dilation s p) = dilation (r * s) p`. -/
@[simp] theorem dilation_dilation (r s : R) (p : HeisenbergGroup R) :
    dilation r (dilation s p) = dilation (r * s) p := by rw [dilation_mul, MonoidHom.comp_apply]

/-- Dilation by `0 : R` collapses every element of `HeisenbergGroup R` to `1`. -/
@[simp] theorem dilation_zero (p : HeisenbergGroup R) : dilation (0 : R) p = 1 := by ext <;> simp

/-- For `r : Rˣ`, the Carnot dilation `δ_r` is a group automorphism with inverse `δ_{r⁻¹}`. -/
def dilationMulAut (r : Rˣ) : MulAut (HeisenbergGroup R) where
  toFun := dilation (r : R)
  invFun := dilation (↑r⁻¹ : R)
  left_inv p := by simp [dilation_dilation]
  right_inv p := by simp [dilation_dilation]
  map_mul' := (dilation (r : R)).map_mul

/-- Evaluation of the Carnot dilation automorphism `dilationMulAut r`. -/
@[simp, grind =] theorem dilationMulAut_apply (r : Rˣ) (p : HeisenbergGroup R) :
    dilationMulAut r p = dilation (r : R) p := rfl

/-- Inverse of `dilationMulAut r` is `dilationMulAut r⁻¹`. -/
@[simp] theorem dilationMulAut_symm (r : Rˣ) :
    (dilationMulAut r).symm = dilationMulAut r⁻¹ := rfl

/-- Group homomorphism `Rˣ →* MulAut (HeisenbergGroup R)` induced by Carnot dilations. -/
def dilationMulAutHom : Rˣ →* MulAut (HeisenbergGroup R) where
  toFun := dilationMulAut
  map_one' := by ext p <;> simp
  map_mul' r s := by ext p <;> simp [mul_pow]

/-- Evaluation of `dilationMulAutHom` on a unit `r : Rˣ`. -/
@[simp, grind =] theorem dilationMulAutHom_apply (r : Rˣ) :
    dilationMulAutHom r = dilationMulAut r := rfl

end Dilation

/-! ### Balanced Vertical Coordinate and Korányi–Cygan Homogeneous Norm -/

section KoranyiNorm

/-- The **balanced vertical coordinate** `ζ(x, y, z) = z - x * y / 2` on `HeisenbergGroup ℝ`. -/
noncomputable def balancedZ (p : HeisenbergGroup ℝ) : ℝ := p.z - p.x * p.y / 2

/-- Definitional formula for `HeisenbergGroup.balancedZ`. -/
theorem balancedZ_def (p : HeisenbergGroup ℝ) : balancedZ p = p.z - p.x * p.y / 2 := rfl

/-- The balanced vertical coordinate vanishes at the identity `1`. -/
@[simp, grind =] theorem balancedZ_one :
    balancedZ (1 : HeisenbergGroup ℝ) = 0 := by simp [balancedZ]

/-- The balanced vertical coordinate is odd under group inversion. -/
@[simp, grind =] theorem balancedZ_inv (p : HeisenbergGroup ℝ) :
    balancedZ p⁻¹ = -balancedZ p := by simp only [balancedZ, inv_x, inv_y, inv_z]; ring

/-- The balanced vertical coordinate is homogeneous of degree `2` under Carnot dilations. -/
@[simp, grind =] theorem balancedZ_dilation (r : ℝ) (p : HeisenbergGroup ℝ) :
    balancedZ (dilation r p) = r ^ 2 * balancedZ p := by
  simp only [balancedZ, dilation_x, dilation_y, dilation_z]; ring

/-- In balanced coordinates, Heisenberg multiplication adds the symplectic cross-term
`(p.x * q.y - p.y * q.x) / 2`. -/
theorem balancedZ_mul (p q : HeisenbergGroup ℝ) :
    balancedZ (p * q) = balancedZ p + balancedZ q + (p.x * q.y - p.y * q.x) / 2 := by
  simp only [balancedZ, mul_x, mul_y, mul_z]; ring

/-- The **Korányi–Cygan homogeneous norm** `√(√((p.x ^ 2 + p.y ^ 2) ^ 2 + 16 * balancedZ p ^ 2))`
on `HeisenbergGroup ℝ`. -/
noncomputable def koranyiNorm (p : HeisenbergGroup ℝ) : ℝ :=
  √(√((p.x ^ 2 + p.y ^ 2) ^ 2 + 16 * balancedZ p ^ 2))

/-- Definitional formula for `HeisenbergGroup.koranyiNorm`. -/
theorem koranyiNorm_def (p : HeisenbergGroup ℝ) :
    koranyiNorm p = √(√((p.x ^ 2 + p.y ^ 2) ^ 2 + 16 * balancedZ p ^ 2)) := rfl

/-- Quarter-power formula `koranyiNorm p = ((p.x ^ 2 + p.y ^ 2) ^ 2 + 16 * balancedZ p ^ 2)
^ (1 / 4 : ℝ)`. -/
theorem koranyiNorm_eq_rpow (p : HeisenbergGroup ℝ) :
    koranyiNorm p = ((p.x ^ 2 + p.y ^ 2) ^ 2 + 16 * balancedZ p ^ 2) ^ (1 / 4 : ℝ) := by
  have h0 : 0 ≤ (p.x ^ 2 + p.y ^ 2) ^ 2 + 16 * balancedZ p ^ 2 := by positivity
  rw [koranyiNorm, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h0]; norm_num

/-- Nonnegativity of the Korányi–Cygan homogeneous norm. -/
theorem koranyiNorm_nonneg (p : HeisenbergGroup ℝ) : 0 ≤ koranyiNorm p := Real.sqrt_nonneg _

/-- The Korányi–Cygan norm of the identity `1` is `0`. -/
@[simp, grind =] theorem koranyiNorm_one : koranyiNorm 1 = 0 := by simp [koranyiNorm]

/-- Definiteness of `koranyiNorm`: `koranyiNorm p = 0 ↔ p = 1`. -/
@[simp, grind =]
theorem koranyiNorm_eq_zero_iff {p : HeisenbergGroup ℝ} : koranyiNorm p = 0 ↔ p = 1 := by
  refine ⟨fun h ↦ ?_, fun hp ↦ hp ▸ koranyiNorm_one⟩
  have h2 := (Real.sqrt_eq_zero (by positivity)).mp ((Real.sqrt_eq_zero (Real.sqrt_nonneg _)).mp h)
  have hxy0 : p.x ^ 2 + p.y ^ 2 = 0 := by nlinarith [sq_nonneg (balancedZ p)]
  have hx : p.x = 0 := by nlinarith [sq_nonneg p.x, sq_nonneg p.y]
  have hy : p.y = 0 := by nlinarith [sq_nonneg p.x, sq_nonneg p.y]
  have hbz : balancedZ p = 0 := by nlinarith [sq_nonneg (p.x ^ 2 + p.y ^ 2)]
  have hz : p.z = 0 := by simpa [balancedZ, hx, hy] using hbz
  ext <;> simp [hx, hy, hz]

/-- Inversion symmetry `koranyiNorm p⁻¹ = koranyiNorm p`. -/
@[simp, grind =] theorem koranyiNorm_inv (p : HeisenbergGroup ℝ) :
    koranyiNorm p⁻¹ = koranyiNorm p := by simp [koranyiNorm]

/-- Degree-one homogeneity `koranyiNorm (dilation r p) = |r| * koranyiNorm p`. -/
theorem koranyiNorm_dilation (r : ℝ) (p : HeisenbergGroup ℝ) :
    koranyiNorm (dilation r p) = |r| * koranyiNorm p := by
  have h1 : ((r * p.x) ^ 2 + (r * p.y) ^ 2) ^ 2 + 16 * (r ^ 2 * balancedZ p) ^ 2 =
      r ^ 4 * ((p.x ^ 2 + p.y ^ 2) ^ 2 + 16 * balancedZ p ^ 2) := by ring
  have hr4 : √(r ^ 4) = r ^ 2 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg r)]
  rw [koranyiNorm, dilation_x, dilation_y, balancedZ_dilation, h1,
    Real.sqrt_mul (by positivity), hr4, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs,
    koranyiNorm]

/-- Horizontal quadratic bound `p.x ^ 2 + p.y ^ 2 ≤ koranyiNorm p ^ 2`. -/
theorem sq_add_sq_le_sq_koranyiNorm (p : HeisenbergGroup ℝ) :
    p.x ^ 2 + p.y ^ 2 ≤ koranyiNorm p ^ 2 := by
  rw [koranyiNorm, Real.sq_sqrt (Real.sqrt_nonneg _)]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (balancedZ p)])

/-- First horizontal coordinate bound `|p.x| ≤ koranyiNorm p`. -/
theorem abs_x_le_koranyiNorm (p : HeisenbergGroup ℝ) : |p.x| ≤ koranyiNorm p :=
  le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_add_sq_le_sq_koranyiNorm p, sq_nonneg p.y])
    (koranyiNorm_nonneg p)

/-- Second horizontal coordinate bound `|p.y| ≤ koranyiNorm p`. -/
theorem abs_y_le_koranyiNorm (p : HeisenbergGroup ℝ) : |p.y| ≤ koranyiNorm p :=
  le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_add_sq_le_sq_koranyiNorm p, sq_nonneg p.x])
    (koranyiNorm_nonneg p)

/-- Balanced vertical coordinate bound `4 * |balancedZ p| ≤ koranyiNorm p ^ 2`. -/
theorem four_mul_abs_balancedZ_le_sq_koranyiNorm (p : HeisenbergGroup ℝ) :
    4 * |balancedZ p| ≤ koranyiNorm p ^ 2 := by
  rw [koranyiNorm, Real.sq_sqrt (Real.sqrt_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  have h : (4 * |balancedZ p|) ^ 2 = 16 * balancedZ p ^ 2 := by
    rw [mul_pow, sq_abs]; norm_num
  linarith [sq_nonneg (p.x ^ 2 + p.y ^ 2)]

/-- Vertical evaluation `koranyiNorm ⟨0, 0, z⟩ = 2 * √|z|`. -/
theorem koranyiNorm_mk_zero_zero (z : ℝ) : koranyiNorm ⟨0, 0, z⟩ = 2 * √|z| := by
  have h16 : (0 ^ 2 + 0 ^ 2) ^ 2 + 16 * (balancedZ ⟨0, 0, z⟩) ^ 2 = (4 * |z|) ^ 2 := by
    simp only [balancedZ, mul_zero, zero_div, sub_zero]
    rw [mul_pow, sq_abs]; ring
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [koranyiNorm, h16, Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num), hsqrt4]

/-- **Cygan's exact triangle inequality**: `koranyiNorm (p * q) ≤ koranyiNorm p + koranyiNorm q`. -/
theorem koranyiNorm_mul_le (p q : HeisenbergGroup ℝ) :
    koranyiNorm (p * q) ≤ koranyiNorm p + koranyiNorm q := by
  let Z : HeisenbergGroup ℝ → ℂ := fun a ↦ ⟨a.x, a.y⟩
  let W : HeisenbergGroup ℝ → ℂ := fun a ↦ ⟨a.x ^ 2 + a.y ^ 2, 4 * balancedZ a⟩
  have hW_norm : ∀ a, ‖W a‖ = koranyiNorm a ^ 2 := fun a ↦ by
    rw [Complex.norm_eq_sqrt_sq_add_sq, koranyiNorm, Real.sq_sqrt (Real.sqrt_nonneg _)]
    dsimp [W]; congr 1; ring
  have hZ_le : ∀ a, ‖Z a‖ ≤ koranyiNorm a := fun a ↦ by
    rw [Complex.norm_eq_sqrt_sq_add_sq, koranyiNorm]; dsimp [Z]
    exact Real.sqrt_le_sqrt (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (balancedZ a)]))
  have hW_mul : W (p * q) = W p + W q + 2 * star (Z p) * Z q := by
    apply Complex.ext <;> dsimp [Z, W] <;>
      simp only [balancedZ_mul, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.conj_re, Complex.conj_im] <;> ring
  have hsq : koranyiNorm (p * q) ^ 2 ≤ (koranyiNorm p + koranyiNorm q) ^ 2 := by
    have htri := (norm_add_le (W p + W q) (2 * star (Z p) * Z q)).trans
      (add_le_add_left (norm_add_le (W p) (W q)) _)
    rw [← hW_mul, hW_norm (p * q), hW_norm p, hW_norm q, norm_mul, norm_mul, norm_star,
      show ‖(2 : ℂ)‖ = 2 by norm_num] at htri
    have hmul : ‖Z p‖ * ‖Z q‖ ≤ koranyiNorm p * koranyiNorm q :=
      mul_le_mul (hZ_le p) (hZ_le q) (norm_nonneg _) (koranyiNorm_nonneg p)
    linarith
  exact le_of_sq_le_sq hsq (add_nonneg (koranyiNorm_nonneg p) (koranyiNorm_nonneg q))

end KoranyiNorm

/-! ### The Korányi Metric Space `WithKoranyiMetric` -/

section WithKoranyiMetric

/-- Type copy of `HeisenbergGroup ℝ` equipped with the left-invariant Korányi–Cygan metric
`dist p q = koranyiNorm ((ofKoranyi p)⁻¹ * ofKoranyi q)`. -/
def WithKoranyiMetric : Type := HeisenbergGroup ℝ

/-- Canonical equivalence from `HeisenbergGroup ℝ` to `WithKoranyiMetric`. -/
def toKoranyi : HeisenbergGroup ℝ ≃ WithKoranyiMetric := Equiv.refl _

/-- Canonical equivalence from `WithKoranyiMetric` to `HeisenbergGroup ℝ`. -/
def ofKoranyi : WithKoranyiMetric ≃ HeisenbergGroup ℝ := Equiv.refl _

/-- Inverse of `HeisenbergGroup.toKoranyi` is `ofKoranyi`. -/
@[simp] theorem toKoranyi_symm : toKoranyi.symm = ofKoranyi := rfl

/-- Inverse of `HeisenbergGroup.ofKoranyi` is `toKoranyi`. -/
@[simp] theorem ofKoranyi_symm : ofKoranyi.symm = toKoranyi := rfl

/-- Left-inverse simplification for `ofKoranyi` and `toKoranyi`. -/
@[simp, grind =] theorem ofKoranyi_toKoranyi (p : HeisenbergGroup ℝ) :
    ofKoranyi (toKoranyi p) = p := rfl

/-- Right-inverse simplification for `toKoranyi` and `ofKoranyi`. -/
@[simp, grind =] theorem toKoranyi_ofKoranyi (p : WithKoranyiMetric) :
    toKoranyi (ofKoranyi p) = p := rfl

/-- `WithKoranyiMetric` inherits the group structure of `HeisenbergGroup ℝ`. -/
instance instGroupWithKoranyiMetric : Group WithKoranyiMetric :=
  inferInstanceAs (Group (HeisenbergGroup ℝ))

/-- `WithKoranyiMetric` is nontrivial (`1 ≠ toKoranyi ⟨1, 0, 0⟩`). -/
instance instNontrivialWithKoranyiMetric : Nontrivial WithKoranyiMetric :=
  ⟨toKoranyi 1, toKoranyi ⟨1, 0, 0⟩, fun h ↦ by
    have hx := congrArg HeisenbergGroup.x (toKoranyi.injective h); norm_num at hx⟩

/-- `toKoranyi` preserves the identity element. -/
@[simp] theorem toKoranyi_one : toKoranyi 1 = 1 := rfl

/-- `ofKoranyi` preserves the identity element. -/
@[simp] theorem ofKoranyi_one : ofKoranyi 1 = 1 := rfl

/-- `toKoranyi` preserves group multiplication. -/
@[simp] theorem toKoranyi_mul (p q : HeisenbergGroup ℝ) :
    toKoranyi (p * q) = toKoranyi p * toKoranyi q := rfl

/-- `ofKoranyi` preserves group multiplication. -/
@[simp] theorem ofKoranyi_mul (p q : WithKoranyiMetric) :
    ofKoranyi (p * q) = ofKoranyi p * ofKoranyi q := rfl

/-- `toKoranyi` preserves group inversion. -/
@[simp] theorem toKoranyi_inv (p : HeisenbergGroup ℝ) : toKoranyi p⁻¹ = (toKoranyi p)⁻¹ := rfl

/-- `ofKoranyi` preserves group inversion. -/
@[simp] theorem ofKoranyi_inv (p : WithKoranyiMetric) : ofKoranyi p⁻¹ = (ofKoranyi p)⁻¹ := rfl

/-- Left-invariant Korányi metric space structure on `WithKoranyiMetric`. -/
noncomputable instance instMetricSpaceWithKoranyiMetric : MetricSpace WithKoranyiMetric where
  dist p q := koranyiNorm ((ofKoranyi p)⁻¹ * ofKoranyi q)
  dist_self p := by simp
  dist_comm p q := by rw [← koranyiNorm_inv ((ofKoranyi p)⁻¹ * ofKoranyi q), mul_inv_rev, inv_inv]
  dist_triangle p q r := by
    have hmul :
        (ofKoranyi p)⁻¹ * ofKoranyi r =
          ((ofKoranyi p)⁻¹ * ofKoranyi q) * ((ofKoranyi q)⁻¹ * ofKoranyi r) := by group
    rw [hmul]; exact koranyiNorm_mul_le _ _
  eq_of_dist_eq_zero {p q} h :=
    ofKoranyi.injective (inv_mul_eq_one.mp (koranyiNorm_eq_zero_iff.mp h))

/-- Definitional formula for the Korányi distance on `WithKoranyiMetric`. -/
theorem dist_withKoranyiMetric_def (p q : WithKoranyiMetric) :
    dist p q = koranyiNorm ((ofKoranyi p)⁻¹ * ofKoranyi q) := rfl

/-- Distance between `toKoranyi p` and `toKoranyi q` in `WithKoranyiMetric`. -/
@[simp, grind =] theorem dist_toKoranyi (p q : HeisenbergGroup ℝ) :
    dist (toKoranyi p) (toKoranyi q) = koranyiNorm (p⁻¹ * q) := rfl

/-- Left multiplication by any `p : WithKoranyiMetric` is an isometry of `WithKoranyiMetric`. -/
theorem isometry_mul_left (p : WithKoranyiMetric) :
    Isometry (fun q : WithKoranyiMetric ↦ p * q) :=
  Isometry.of_dist_eq fun q₁ q₂ ↦ by simp [dist_withKoranyiMetric_def, mul_assoc]

/-- Carnot dilations scale Korányi distances by `|r|`. -/
theorem dist_dilation (r : ℝ) (p q : HeisenbergGroup ℝ) :
    dist (toKoranyi (dilation r p)) (toKoranyi (dilation r q)) =
      |r| * dist (toKoranyi p) (toKoranyi q) := by
  simp only [dist_toKoranyi, ← map_inv, ← map_mul, koranyiNorm_dilation]

private lemma lipschitzWith_x_ofKoranyi :
    LipschitzWith 1 (fun p : WithKoranyiMetric ↦ (ofKoranyi p).x) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    have hx : ((ofKoranyi q)⁻¹ * ofKoranyi p).x = (ofKoranyi p).x - (ofKoranyi q).x := by
      simp [sub_eq_add_neg, add_comm]
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← hx, dist_comm, dist_withKoranyiMetric_def]
    exact abs_x_le_koranyiNorm _

private lemma lipschitzWith_y_ofKoranyi :
    LipschitzWith 1 (fun p : WithKoranyiMetric ↦ (ofKoranyi p).y) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    have hy : ((ofKoranyi q)⁻¹ * ofKoranyi p).y = (ofKoranyi p).y - (ofKoranyi q).y := by
      simp [sub_eq_add_neg, add_comm]
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← hy, dist_comm, dist_withKoranyiMetric_def]
    exact abs_y_le_koranyiNorm _

private lemma abs_sub_z_le_dist (p q : WithKoranyiMetric) :
    |(ofKoranyi q).z - (ofKoranyi p).z| ≤
      (1 / 2 : ℝ) * dist p q ^ 2 + |(ofKoranyi p).x| * dist p q := by
  let u := (ofKoranyi p)⁻¹ * ofKoranyi q
  have huz : (ofKoranyi q).z - (ofKoranyi p).z =
      balancedZ u + u.x * u.y / 2 + (ofKoranyi p).x * u.y := by
    dsimp [u]; simp only [balancedZ, mul_x, mul_y, mul_z, inv_x, inv_y, inv_z]; ring
  have h1 : |balancedZ u| ≤ (1 / 4 : ℝ) * koranyiNorm u ^ 2 := by
    linarith [four_mul_abs_balancedZ_le_sq_koranyiNorm u]
  have h2 : |u.x * u.y / 2| ≤ (1 / 4 : ℝ) * koranyiNorm u ^ 2 := by
    have hxy : |u.x * u.y| ≤ (u.x ^ 2 + u.y ^ 2) / 2 := by
      rw [abs_mul]; linarith [sq_nonneg (|u.x| - |u.y|), sq_abs u.x, sq_abs u.y]
    rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]; linarith [sq_add_sq_le_sq_koranyiNorm u]
  have h3 : |(ofKoranyi p).x * u.y| ≤ |(ofKoranyi p).x| * koranyiNorm u := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_y_le_koranyiNorm u) (abs_nonneg _)
  have htri := (abs_add_le (balancedZ u + u.x * u.y / 2) ((ofKoranyi p).x * u.y)).trans
    (add_le_add_left (abs_add_le (balancedZ u) (u.x * u.y / 2)) _)
  rw [← huz] at htri
  simp only [u, dist_withKoranyiMetric_def] at h1 h2 h3 ⊢; linarith

private lemma abs_sub_z_le_mul_of_dist_lt_one {p q : WithKoranyiMetric} {A : ℝ}
    (hx : |(ofKoranyi p).x| ≤ A) (hd : dist q p < 1) :
    |(ofKoranyi q).z - (ofKoranyi p).z| ≤ dist q p * (1 + A) := by
  have hbound := abs_sub_z_le_dist p q
  rw [dist_comm p q] at hbound
  have hd_nn : 0 ≤ dist q p := dist_nonneg
  have hsq : dist q p ^ 2 ≤ dist q p := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hx hd_nn]

/-- Coordinate homeomorphism `WithKoranyiMetric ≃ₜ ℝ × ℝ × ℝ`. -/
noncomputable def WithKoranyiMetric.homeomorphProd : WithKoranyiMetric ≃ₜ ℝ × ℝ × ℝ where
  toFun p := ((ofKoranyi p).x, (ofKoranyi p).y, (ofKoranyi p).z)
  invFun a := toKoranyi ⟨a.1, a.2.1, a.2.2⟩
  left_inv p := by apply ofKoranyi.injective; ext <;> simp
  right_inv _ := rfl
  continuous_toFun := by
    have hz : Continuous (fun p : WithKoranyiMetric ↦ (ofKoranyi p).z) := by
      rw [Metric.continuous_iff]; intro p ε hε
      let M : ℝ := 1 + |(ofKoranyi p).x|
      have hM : 0 < M := by positivity
      refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun q hq ↦ ?_⟩
      rw [Real.dist_eq]
      exact (abs_sub_z_le_mul_of_dist_lt_one le_rfl
        (lt_of_lt_of_le hq (min_le_left _ _))).trans_lt
        ((lt_div_iff₀ hM).mp (lt_of_lt_of_le hq (min_le_right _ _)))
    exact lipschitzWith_x_ofKoranyi.continuous.prodMk
      (lipschitzWith_y_ofKoranyi.continuous.prodMk hz)
  continuous_invFun := by
    rw [Metric.continuous_iff]; intro a ε hε
    let f : (ℝ × ℝ × ℝ) → ℝ := fun b ↦
      koranyiNorm ((⟨a.1, a.2.1, a.2.2⟩ : HeisenbergGroup ℝ)⁻¹ * ⟨b.1, b.2.1, b.2.2⟩)
    have hf_cont : Continuous f := by
      dsimp only [f, koranyiNorm, balancedZ]
      simp only [mul_x, mul_y, mul_z, inv_x, inv_y, inv_z]; fun_prop
    have h_tend : Tendsto f (𝓝 a) (𝓝 0) := (by simp [f] : f a = 0) ▸ hf_cont.continuousAt
    rcases Metric.tendsto_nhds_nhds.mp h_tend ε hε with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun b hb ↦ ?_⟩
    have hfb := hball hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (koranyiNorm_nonneg _)] at hfb
    rwa [dist_comm, dist_toKoranyi]

/-- Forward evaluation of `WithKoranyiMetric.homeomorphProd`. -/
@[simp, grind =] theorem WithKoranyiMetric.homeomorphProd_apply (p : WithKoranyiMetric) :
    WithKoranyiMetric.homeomorphProd p = ((ofKoranyi p).x, (ofKoranyi p).y, (ofKoranyi p).z) := rfl

/-- Inverse evaluation of `WithKoranyiMetric.homeomorphProd`. -/
@[simp, grind =] theorem WithKoranyiMetric.homeomorphProd_symm_apply (a : ℝ × ℝ × ℝ) :
    WithKoranyiMetric.homeomorphProd.symm a = toKoranyi ⟨a.1, a.2.1, a.2.2⟩ := rfl

/-- `WithKoranyiMetric` is a complete metric space. -/
instance instCompleteSpaceWithKoranyiMetric : CompleteSpace WithKoranyiMetric := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hux := lipschitzWith_x_ofKoranyi.uniformContinuous.comp_cauchySeq hu
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hux
  obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete
    (lipschitzWith_y_ofKoranyi.uniformContinuous.comp_cauchySeq hu)
  have huz : CauchySeq (fun n ↦ (ofKoranyi (u n)).z) := by
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ n, |(ofKoranyi (u n)).x| ≤ B := by
      rcases Metric.cauchySeq_iff.mp hux 1 zero_lt_one with ⟨N, hN⟩
      let M₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun k ↦ |(ofKoranyi (u k)).x|
      refine ⟨M₀ + 1, fun n ↦ ?_⟩
      by_cases hn : n < N + 1
      · linarith [Finset.le_sup' (fun k ↦ |(ofKoranyi (u k)).x|) (Finset.mem_range.mpr hn)]
      · have hd : |(ofKoranyi (u n)).x - (ofKoranyi (u N)).x| < 1 := by
          simpa [Real.dist_eq] using hN n (by omega) N le_rfl
        have hMN := Finset.le_sup' (fun k ↦ |(ofKoranyi (u k)).x|)
          (Finset.mem_range.mpr (Nat.lt_succ_self N))
        linarith [abs_sub_abs_le_abs_sub (ofKoranyi (u n)).x (ofKoranyi (u N)).x]
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε
    let M : ℝ := 1 + max B 0
    have hM : 0 < M := by positivity
    rcases hu (min 1 (ε / M)) (lt_min zero_lt_one (div_pos hε hM)) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hd := hN m hm n hn
    exact (abs_sub_z_le_mul_of_dist_lt_one ((hB n).trans (le_max_left B 0))
      (lt_of_lt_of_le hd (min_le_left _ _))).trans_lt
      ((lt_div_iff₀ hM).mp (lt_of_lt_of_le hd (min_le_right _ _)))
  obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete huz
  have hprod : Tendsto (fun n ↦ WithKoranyiMetric.homeomorphProd (u n)) atTop (𝓝 (x₀, y₀, z₀)) :=
    hx₀.prodMk_nhds (hy₀.prodMk_nhds hz₀)
  refine ⟨WithKoranyiMetric.homeomorphProd.symm (x₀, y₀, z₀), ?_⟩
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
    (WithKoranyiMetric.homeomorphProd.symm.continuous.tendsto (x₀, y₀, z₀)).comp hprod

end WithKoranyiMetric

/-! ### Unrectifiability of the Vertical Center -/

section VerticalUnrectifiability

/-- Along the central `z`-axis, the Korányi distance is `2 * √|z₁ - z₂|`. -/
theorem dist_zAxis (z₁ z₂ : ℝ) :
    dist (toKoranyi ⟨0, 0, z₁⟩) (toKoranyi ⟨0, 0, z₂⟩) = 2 * √|z₁ - z₂| := by
  have hmul : (⟨0, 0, z₁⟩ : HeisenbergGroup ℝ)⁻¹ * ⟨0, 0, z₂⟩ = ⟨0, 0, z₂ - z₁⟩ := by
    ext <;> simp [sub_eq_add_neg, add_comm]
  rw [dist_toKoranyi, hmul, koranyiNorm_mk_zero_zero, abs_sub_comm]

/-- **Unrectifiability of the vertical center**: every continuous curve
`γ : ℝ → WithKoranyiMetric` mapping `[0, 1]` into `zAxis` with `γ 0 ≠ γ 1` has infinite Korányi
total variation `eVariationOn γ (Icc 0 1) = ⊤`. -/
theorem eVariationOn_eq_top_of_mapsTo_zAxis {γ : ℝ → WithKoranyiMetric}
    (hcont : ContinuousOn γ (Icc 0 1))
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, ofKoranyi (γ t) ∈ zAxis)
    (hne : γ 0 ≠ γ 1) :
    eVariationOn γ (Icc 0 1) = ⊤ := by
  let g : ℝ → ℝ := fun t ↦ (ofKoranyi (γ t)).z
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (continuous_snd.comp (continuous_snd.comp
      WithKoranyiMetric.homeomorphProd.continuous)).comp_continuousOn hcont
  have hγ_eq : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → γ t = toKoranyi ⟨0, 0, g t⟩ := fun ht ↦ by
    obtain ⟨hx0, hy0⟩ := mem_zAxis_iff.mp (hz _ ht)
    apply ofKoranyi.injective; ext <;> simp [g, hx0, hy0]
  have hg_ne : g 0 ≠ g 1 := fun heq ↦ hne <| by
    rw [hγ_eq ⟨le_rfl, zero_le_one⟩, hγ_eq ⟨zero_le_one, le_rfl⟩, heq]
  have hdyad : ∀ (k : ℕ) {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      ENNReal.ofReal (2 * (√2) ^ k * √|g b - g a|) ≤ eVariationOn γ (Icc a b) := by
    intro k
    induction k with
    | zero =>
      intro a b ha0 hab hb1
      have hed := eVariationOn.edist_le γ (s := Icc a b) ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
      rw [edist_dist, hγ_eq ⟨ha0.trans hab, hb1⟩, hγ_eq ⟨ha0, hab.trans hb1⟩, dist_zAxis] at hed
      simpa using hed
    | succ k ih =>
      intro a b ha0 hab hb1
      have hsub_cont := hg_cont.mono (Icc_subset_Icc ha0 hb1)
      have h_ivt : ∃ c ∈ Icc a b, g c = (g a + g b) / 2 := by
        rcases le_total (g a) (g b) with hle | hge
        · exact intermediate_value_Icc hab hsub_cont ⟨by linarith, by linarith⟩
        · exact intermediate_value_Icc' hab hsub_cont ⟨by linarith, by linarith⟩
      obtain ⟨c, ⟨hac, hcb⟩, hgc⟩ := h_ivt
      have h_split :
          eVariationOn γ (Icc a c) + eVariationOn γ (Icc c b) = eVariationOn γ (Icc a b) := by
        simpa only [inter_eq_right.mpr (Icc_subset_Icc_right hcb),
          inter_eq_right.mpr (Icc_subset_Icc_left hac), inter_self] using
          eVariationOn.Icc_add_Icc γ (s := Icc a b) hac hcb ⟨hac, hcb⟩
      have h1 := ih ha0 hac (hcb.trans hb1)
      have h2 := ih (ha0.trans hac) hcb hb1
      rw [hgc, show (g a + g b) / 2 - g a = (g b - g a) / 2 by ring,
        abs_div, abs_of_pos (zero_lt_two' ℝ)] at h1
      rw [hgc, show g b - (g a + g b) / 2 = (g b - g a) / 2 by ring,
        abs_div, abs_of_pos (zero_lt_two' ℝ)] at h2
      have halg : 2 * (√2) ^ k * √(|g b - g a| / 2) + 2 * (√2) ^ k * √(|g b - g a| / 2) =
          2 * (√2) ^ (k + 1) * √|g b - g a| := by
        rw [Real.sqrt_div (abs_nonneg _), pow_succ]
        have h2_ne : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        calc
          2 * (√2) ^ k * (√|g b - g a| / √2) + 2 * (√2) ^ k * (√|g b - g a| / √2)
            = 2 * (√2) ^ k * (√2 * √2 / √2) * √|g b - g a| := by
              rw [Real.mul_self_sqrt zero_le_two]; ring
          _ = 2 * ((√2) ^ k * √2) * √|g b - g a| := by field_simp [h2_ne]
      rw [← h_split, ← halg, ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add h1 h2
  by_contra h_ne_top
  let V : ℝ≥0 := (eVariationOn γ (Icc 0 1)).toNNReal
  have hV : eVariationOn γ (Icc 0 1) = V := (ENNReal.coe_toNNReal h_ne_top).symm
  have hΔ : 0 < √|g 1 - g 0| := Real.sqrt_pos.mpr (abs_sub_pos.mpr hg_ne.symm)
  have hsqrt2_gt : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((V : ℝ) / (2 * √|g 1 - g 0|)) hsqrt2_gt
  have hle := hdyad k le_rfl zero_le_one le_rfl
  rw [hV, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff V.coe_nonneg] at hle
  linarith [(div_lt_iff₀' (by positivity)).mp hk]

end VerticalUnrectifiability

/-! ### Exact Assouad Dimension 4, Metric Doubling, and Bi-Lipschitz Non-Embeddability -/

section AssouadDimension

private lemma floor_div_bounds_and_mem_Icc {u δ B : ℝ} (hδ : 0 < δ) (hu : |u| ≤ B) :
    (0 ≤ u - δ * (⌊u / δ⌋ : ℝ) ∧ u - δ * (⌊u / δ⌋ : ℝ) < δ) ∧
      ⌊u / δ⌋ ∈ Finset.Icc (- ((⌈B / δ⌉₊ + 1 : ℕ) : ℤ)) ((⌈B / δ⌉₊ + 1 : ℕ) : ℤ) := by
  have hfl_le : (⌊u / δ⌋ : ℝ) ≤ u / δ := Int.floor_le _
  have hlt_fl : u / δ < (⌊u / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨⟨by linarith [(le_div_iff₀ hδ).mp hfl_le], by linarith [(div_lt_iff₀ hδ).mp hlt_fl]⟩, ?_⟩
  rw [Finset.mem_Icc]
  have hlo : -(B / δ) - 1 ≤ (⌊u / δ⌋ : ℝ) := by
    have hdiv : -(B / δ) ≤ u / δ := by
      rw [neg_div']; exact div_le_div_of_nonneg_right (abs_le.mp hu).1 hδ.le
    linarith
  have hhi : (⌊u / δ⌋ : ℝ) ≤ B / δ :=
    hfl_le.trans (div_le_div_of_nonneg_right (abs_le.mp hu).2 hδ.le)
  have hceil : B / δ ≤ (⌈B / δ⌉₊ : ℝ) := Nat.le_ceil _
  exact ⟨by rw [← Int.cast_le (R := ℝ)]; push_cast; linarith,
    by rw [← Int.cast_le (R := ℝ)]; push_cast; linarith⟩

private lemma externalCoveringNumber_unit_closedBall_le {θ : ℝ≥0} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (Metric.externalCoveringNumber θ (Metric.closedBall (1 : WithKoranyiMetric) 1) : ℝ≥0∞) ≤
      ↑((460800 : ℝ≥0) * θ⁻¹ ^ (4 : ℝ)) := by
  classical
  have hθ_pos : (0 : ℝ) < θ := hθ0
  have hθ_le : (θ : ℝ) ≤ 1 := hθ1
  let η : ℝ := (θ : ℝ) / 4
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη2_pos : 0 < η ^ 2 := by positivity
  have hη_le : η ≤ 1 / 4 := by dsimp [η]; linarith
  let M₁ : ℕ := ⌈1 / η⌉₊ + 1; let M₂ : ℕ := ⌈3 / η ^ 2⌉₊ + 1
  let I₁ : Finset ℤ := Finset.Icc (- (M₁ : ℤ)) (M₁ : ℤ)
  let I₂ : Finset ℤ := Finset.Icc (- (M₂ : ℤ)) (M₂ : ℤ)
  let S : Finset WithKoranyiMetric := (I₁ ×ˢ (I₁ ×ˢ I₂)).image
    fun t ↦ toKoranyi ⟨η * (t.1 : ℝ), η * (t.2.1 : ℝ), η ^ 2 * (t.2.2 : ℝ)⟩
  have hcov : Metric.IsCover θ (Metric.closedBall (1 : WithKoranyiMetric) 1)
      (S : Set WithKoranyiMetric) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]; intro q₀ hq₀
    let q : HeisenbergGroup ℝ := ofKoranyi q₀
    have hq_norm : koranyiNorm q ≤ 1 := by
      have hd : dist q₀ 1 ≤ 1 := Metric.mem_closedBall.mp hq₀
      rwa [dist_comm, dist_withKoranyiMetric_def, ofKoranyi_one, inv_one, one_mul] at hd
    have hqx : |q.x| ≤ 1 := (abs_x_le_koranyiNorm q).trans hq_norm
    have hqy : |q.y| ≤ 1 := (abs_y_le_koranyiNorm q).trans hq_norm
    have hqz : |q.z| ≤ 1 := by
      have hq_sq : koranyiNorm q ^ 2 ≤ 1 := by nlinarith [koranyiNorm_nonneg q]
      have hqbz : |balancedZ q| ≤ 1 / 4 := by linarith [four_mul_abs_balancedZ_le_sq_koranyiNorm q]
      have hxy : |q.x * q.y / 2| ≤ 1 / 2 := by
        rw [abs_div, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
        nlinarith [abs_nonneg q.x, abs_nonneg q.y]
      have htri := abs_add_le (balancedZ q) (q.x * q.y / 2)
      rw [show balancedZ q + q.x * q.y / 2 = q.z by simp [balancedZ]] at htri; linarith
    obtain ⟨⟨hm_lo, hm_hi⟩, hm_mem⟩ := floor_div_bounds_and_mem_Icc hη_pos hqx
    obtain ⟨⟨hn_lo, hn_hi⟩, hn_mem⟩ := floor_div_bounds_and_mem_Icc hη_pos hqy
    let m : ℤ := ⌊q.x / η⌋; let n : ℤ := ⌊q.y / η⌋
    let w : ℝ := q.z - η * (m : ℝ) * (q.y - η * (n : ℝ))
    have hw_abs : |w| ≤ 3 := by
      have h_etam : |η * (m : ℝ)| ≤ 2 := by
        have htri := abs_sub_le (η * (m : ℝ)) q.x 0
        rw [sub_zero, sub_zero, abs_sub_comm, abs_of_nonneg hm_lo] at htri; linarith
      have h_ydiff : |q.y - η * (n : ℝ)| ≤ 1 / 4 := by rw [abs_of_nonneg hn_lo]; linarith
      have hprod : |η * (m : ℝ) * (q.y - η * (n : ℝ))| ≤ 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg (η * (m : ℝ)), abs_nonneg (q.y - η * (n : ℝ))]
      have htri := abs_sub_le q.z 0 (η * (m : ℝ) * (q.y - η * (n : ℝ)))
      rw [sub_zero, zero_sub, abs_neg] at htri; dsimp [w]; linarith
    obtain ⟨⟨hℓ_lo, hℓ_hi⟩, hℓ_mem⟩ := floor_div_bounds_and_mem_Icc hη2_pos hw_abs
    let ℓ : ℤ := ⌊w / η ^ 2⌋
    let γ : HeisenbergGroup ℝ := ⟨η * (m : ℝ), η * (n : ℝ), η ^ 2 * (ℓ : ℝ)⟩
    refine mem_iUnion₂.mpr ⟨toKoranyi γ, Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(m, n, ℓ), Finset.mem_product.mpr ⟨hm_mem, Finset.mem_product.mpr ⟨hn_mem, hℓ_mem⟩⟩, rfl⟩),
      ?_⟩
    rw [Metric.mem_closedBall, dist_comm]; change dist (toKoranyi γ) (toKoranyi q) ≤ θ
    rw [dist_toKoranyi]
    let u := γ⁻¹ * q
    have hux : u.x = q.x - η * (m : ℝ) := by simp [u, γ, sub_eq_add_neg, add_comm]
    have huy : u.y = q.y - η * (n : ℝ) := by simp [u, γ, sub_eq_add_neg, add_comm]
    have huz : u.z = w - η ^ 2 * (ℓ : ℝ) := by dsimp [u, γ, w]; ring
    have hubz_abs : |balancedZ u| ≤ (3 / 2 : ℝ) * η ^ 2 := by
      rw [balancedZ, abs_le]
      have hxy0 : 0 ≤ u.x * u.y := mul_nonneg (hux ▸ hm_lo) (huy ▸ hn_lo)
      exact ⟨by linarith [huz ▸ hℓ_lo, show u.x * u.y ≤ η ^ 2 by nlinarith [hux, huy]],
        by linarith [huz ▸ hℓ_hi.le]⟩
    have hubz_sq : balancedZ u ^ 2 ≤ (9 / 4 : ℝ) * η ^ 4 := by
      have hsq : |balancedZ u| ^ 2 ≤ ((3 / 2 : ℝ) * η ^ 2) ^ 2 := by gcongr
      rw [sq_abs] at hsq; linarith
    have hrad4 : (u.x ^ 2 + u.y ^ 2) ^ 2 + 16 * balancedZ u ^ 2 ≤ (3 * η) ^ 4 := by
      have hxy2 : (u.x ^ 2 + u.y ^ 2) ^ 2 ≤ 4 * η ^ 4 := by
        have : u.x ^ 2 + u.y ^ 2 ≤ 2 * η ^ 2 := by nlinarith [hux, huy]
        nlinarith [sq_nonneg u.x, sq_nonneg u.y]
      rw [show (3 * η) ^ 4 = 81 * η ^ 4 by ring]; linarith [pow_nonneg hη_pos.le 4]
    have hnorm_le : koranyiNorm u ≤ 3 * η :=
      Real.sqrt_le_iff.mpr ⟨by positivity, Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩⟩
    dsimp [η] at hnorm_le; linarith
  have hcard_S : S.card ≤ (2 * M₁ + 1) * ((2 * M₁ + 1) * (2 * M₂ + 1)) := by
    have hI₁ : I₁.card = 2 * M₁ + 1 := by dsimp [I₁]; rw [Int.card_Icc]; omega
    have hI₂ : I₂.card = 2 * M₂ + 1 := by dsimp [I₂]; rw [Int.card_Icc]; omega
    exact Finset.card_image_le.trans_eq (by simp [Finset.card_product, hI₁, hI₂])
  have h2M1_le : (2 * (M₁ : ℝ) + 1) ≤ 4 * (1 / η) := by
    have h1 : 4 ≤ 1 / η := by dsimp [η]; rw [one_div_div, le_div_iff₀ hθ_pos]; linarith
    have hlt : (⌈1 / η⌉₊ : ℝ) < 1 / η + 1 := Nat.ceil_lt_add_one (by positivity)
    have hM1 : (M₁ : ℝ) = (⌈1 / η⌉₊ : ℝ) + 1 := by dsimp [M₁]; push_cast; ring
    linarith
  have h2M2_le : (2 * (M₂ : ℝ) + 1) ≤ 3 * (3 / η ^ 2) := by
    have h1 : 16 ≤ 3 / η ^ 2 := by
      dsimp [η]; rw [div_pow, div_div_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
    have hlt : (⌈3 / η ^ 2⌉₊ : ℝ) < 3 / η ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hM2 : (M₂ : ℝ) = (⌈3 / η ^ 2⌉₊ : ℝ) + 1 := by dsimp [M₂]; push_cast; ring
    linarith
  have hcard_nnreal : (S.card : ℝ≥0) ≤ 460800 * θ⁻¹ ^ (4 : ℝ) := by
    rw [← NNReal.coe_le_coe]; push_cast
    have hSc : (S.card : ℝ) ≤
        (2 * (M₁ : ℝ) + 1) * ((2 * (M₁ : ℝ) + 1) * (2 * (M₂ : ℝ) + 1)) := by exact_mod_cast hcard_S
    have hmul1 :
        (2 * (M₁ : ℝ) + 1) * ((2 * (M₁ : ℝ) + 1) * (2 * (M₂ : ℝ) + 1)) ≤
          (4 * (1 / η)) * ((4 * (1 / η)) * (3 * (3 / η ^ 2))) := by gcongr
    have heq :
        (4 * (1 / η)) * ((4 * (1 / η)) * (3 * (3 / η ^ 2))) = 36864 * ((θ : ℝ)⁻¹) ^ 4 := by
      dsimp [η]; field_simp [hθ_pos.ne']; ring
    rw [show ((θ : ℝ)⁻¹) ^ (4 : ℝ) = ((θ : ℝ)⁻¹) ^ (4 : ℕ) by norm_cast]
    linarith [pow_nonneg (inv_nonneg.mpr hθ_pos.le) 4]
  have hext :
      Metric.externalCoveringNumber θ (Metric.closedBall (1 : WithKoranyiMetric) 1) ≤ S.card :=
    hcov.externalCoveringNumber_le_encard.trans_eq (Set.encard_coe_eq_coe_finsetCard S)
  exact (ENat.toENNReal_mono hext).trans (by simpa using ENNReal.coe_le_coe.mpr hcard_nnreal)

private lemma isAssouadHomogeneous_univ_withKoranyiMetric :
    Metric.IsAssouadHomogeneous 460800 4 (univ : Set WithKoranyiMetric) := by
  intro p _ r R hr hrR
  rw [univ_inter]
  have hR_pos : 0 < R := hr.trans_le hrR; have hR_real_pos : (0 : ℝ) < R := hR_pos
  let θ : ℝ≥0 := r / R
  let φ : WithKoranyiMetric → WithKoranyiMetric :=
    fun q ↦ p * toKoranyi (dilation (R : ℝ) (ofKoranyi q))
  have hφ_dist : ∀ q₁ q₂, dist (φ q₁) (φ q₂) = (R : ℝ) * dist q₁ q₂ := fun q₁ q₂ ↦ by
    dsimp [φ]
    rw [(isometry_mul_left p).dist_eq, dist_dilation, abs_of_pos hR_real_pos,
      toKoranyi_ofKoranyi, toKoranyi_ofKoranyi]
  have hcov_le :
      Metric.externalCoveringNumber r (Metric.closedBall p R) ≤
        Metric.externalCoveringNumber θ (Metric.closedBall (1 : WithKoranyiMetric) 1) := by
    refine le_iInf₂ fun D hD ↦ ?_
    have hcov_φ : Metric.IsCover r (Metric.closedBall p R) (φ '' D) := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall] at hD ⊢; intro z hz
      let q : WithKoranyiMetric := toKoranyi (dilation (R : ℝ)⁻¹ (ofKoranyi (p⁻¹ * z)))
      have hφq : φ q = z := by
        dsimp [φ, q]
        rw [dilation_dilation, mul_inv_cancel₀ hR_real_pos.ne', dilation_one, MonoidHom.id_apply]
        simp
      have hq_mem : q ∈ Metric.closedBall (1 : WithKoranyiMetric) 1 := by
        rw [Metric.mem_closedBall]
        have h1 : φ 1 = p := by simp [φ]
        have hdist_pz : dist z p ≤ R := Metric.mem_closedBall.mp hz
        have hdist_q1 : (R : ℝ) * dist q 1 = dist z p := by rw [← hφ_dist q 1, hφq, h1]
        nlinarith
      rcases mem_iUnion₂.mp (hD hq_mem) with ⟨y, hyD, hqy⟩
      refine mem_iUnion₂.mpr ⟨φ y, mem_image_of_mem φ hyD, ?_⟩
      rw [Metric.mem_closedBall] at hqy ⊢; rw [← hφq, hφ_dist]
      have hRr : (R : ℝ) * (θ : ℝ) = r := mul_div_cancel₀ _ hR_real_pos.ne'
      nlinarith
    exact hcov_φ.externalCoveringNumber_le_encard.trans (encard_image_le φ D)
  have h_unit := externalCoveringNumber_unit_closedBall_le (div_pos hr hR_pos)
    ((div_le_one hR_pos).mpr hrR)
  rw [show θ⁻¹ = R / r from inv_div r R] at h_unit
  exact (ENat.toENNReal_mono hcov_le).trans h_unit

private lemma four_le_sq_two_mul_sub_of_ne {a b : ℕ} (hab : a ≠ b) :
    (4 : ℝ) ≤ (2 * ((b : ℝ) - (a : ℝ))) ^ 2 := by
  have hdiff := Metric.one_le_abs_sub_natCast_of_ne hab.symm
  rw [show (2 * ((b : ℝ) - (a : ℝ))) ^ 2 = 4 * |(b : ℝ) - (a : ℝ)| ^ 2 by rw [sq_abs]; ring]
  nlinarith [abs_nonneg ((b : ℝ) - (a : ℝ))]

private lemma four_le_assouadDim_univ_withKoranyiMetric :
    (4 : ℝ≥0∞) ≤ Metric.assouadDim (univ : Set WithKoranyiMetric) := by
  refine Metric.natCast_le_assouadDim_univ_of_packing (x₀ := 1) (α := 4) (by norm_num) fun N _ ↦ ?_
  let Idx := Fin N × Fin N × Fin (N ^ 2)
  let pt : ℕ → ℕ → ℕ → HeisenbergGroup ℝ :=
    fun i j k ↦ ⟨2 * (i : ℝ), 2 * (j : ℝ), 2 * (k : ℝ) + 2 * (i : ℝ) * (j : ℝ)⟩
  let g : Idx → WithKoranyiMetric := fun t ↦ toKoranyi (pt t.1 t.2.1 t.2.2)
  refine ⟨Idx, inferInstance, g,
    by dsimp [Idx]; simp only [Fintype.card_prod, Fintype.card_fin]; ring, ?_, ?_, ?_⟩
  · rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ h
    rcases HeisenbergGroup.ext_iff.mp (toKoranyi.injective h) with ⟨hx, hy, hz⟩
    dsimp [pt] at hx hy hz
    have hi : ((i₁ : ℕ) : ℝ) = (i₂ : ℕ) := by linarith
    have hj : ((j₁ : ℕ) : ℝ) = (j₂ : ℕ) := by linarith
    have hk : ((k₁ : ℕ) : ℝ) = (k₂ : ℕ) := by rw [hi, hj] at hz; linarith
    exact Prod.ext (Fin.ext (Nat.cast_injective hi))
      (Prod.ext (Fin.ext (Nat.cast_injective hj)) (Fin.ext (Nat.cast_injective hk)))
  · rintro _ ⟨⟨i, j, k⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_comm, dist_withKoranyiMetric_def, ofKoranyi_one, inv_one,
      one_mul]
    dsimp [g, pt]
    have hi_le : ((i : ℕ) : ℝ) ≤ N := by exact_mod_cast i.isLt.le
    have hj_le : ((j : ℕ) : ℝ) ≤ N := by exact_mod_cast j.isLt.le
    have hk_le : ((k : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast k.isLt.le
    have hbz_eq : balancedZ (pt i j k) = 2 * ((k : ℕ) : ℝ) := by dsimp [pt, balancedZ]; ring
    rw [koranyiNorm, show balancedZ ⟨2 * (i : ℝ), 2 * (j : ℝ),
      2 * (k : ℝ) + 2 * (i : ℝ) * (j : ℝ)⟩ = 2 * (k : ℝ) from hbz_eq]; push_cast
    have hxy : (2 * ((i : ℕ) : ℝ)) ^ 2 + (2 * ((j : ℕ) : ℝ)) ^ 2 ≤ 8 * (N : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ), Nat.cast_nonneg (α := ℝ) (j : ℕ)]
    have hxy2 : ((2 * ((i : ℕ) : ℝ)) ^ 2 + (2 * ((j : ℕ) : ℝ)) ^ 2) ^ 2 ≤ 64 * (N : ℝ) ^ 4 := by
      nlinarith [sq_nonneg (2 * ((i : ℕ) : ℝ)), sq_nonneg (2 * ((j : ℕ) : ℝ))]
    have hkz2 : 16 * (2 * ((k : ℕ) : ℝ)) ^ 2 ≤ 64 * (N : ℝ) ^ 4 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, Real.sqrt_le_iff.mpr ⟨by positivity,
      by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) N) 4]⟩⟩
  · rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ hne_idx
    change 2 ≤ dist (toKoranyi (pt i₁ j₁ k₁)) (toKoranyi (pt i₂ j₂ k₂))
    rw [dist_toKoranyi]
    by_cases h_ij : i₁ = i₂ ∧ j₁ = j₂
    · rcases h_ij with ⟨rfl, rfl⟩
      have hk_diff := Metric.one_le_abs_sub_natCast_of_ne
        (Fin.val_ne_of_ne (fun hk : k₁ = k₂ ↦ hne_idx (by rw [hk]))).symm
      have hbz_u : balancedZ ((pt i₁ j₁ k₁)⁻¹ * pt i₁ j₁ k₂) = 2 * ((k₂ : ℝ) - (k₁ : ℝ)) := by
        dsimp [pt]; simp only [balancedZ, mul_x, mul_y, mul_z, inv_x, inv_y, inv_z]; ring
      have h8 : (8 : ℝ) ≤ 4 * |balancedZ ((pt i₁ j₁ k₁)⁻¹ * pt i₁ j₁ k₂)| := by
        rw [hbz_u, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
      exact le_of_sq_le_sq
        (by linarith [four_mul_abs_balancedZ_le_sq_koranyiNorm ((pt i₁ j₁ k₁)⁻¹ * pt i₁ j₁ k₂)])
        (koranyiNorm_nonneg _)
    · have hij_or : i₁ ≠ i₂ ∨ j₁ ≠ j₂ := by tauto
      let u := (pt i₁ j₁ k₁)⁻¹ * pt i₂ j₂ k₂
      have hxy_ge : (4 : ℝ) ≤ u.x ^ 2 + u.y ^ 2 := by
        have hux : u.x = 2 * ((i₂ : ℝ) - (i₁ : ℝ)) := by simp only [u, pt, mul_x, inv_x]; ring
        have huy : u.y = 2 * ((j₂ : ℝ) - (j₁ : ℝ)) := by simp only [u, pt, mul_y, inv_y]; ring
        rcases hij_or with hi_ne | hj_ne
        · linarith [hux ▸ four_le_sq_two_mul_sub_of_ne (Fin.val_ne_of_ne hi_ne), sq_nonneg u.y]
        · linarith [huy ▸ four_le_sq_two_mul_sub_of_ne (Fin.val_ne_of_ne hj_ne), sq_nonneg u.x]
      exact le_of_sq_le_sq
        ((by norm_num : (2 : ℝ) ^ 2 ≤ 4).trans (hxy_ge.trans (sq_add_sq_le_sq_koranyiNorm u)))
        (koranyiNorm_nonneg u)

/-- The Assouad dimension of `WithKoranyiMetric` equals its homogeneous dimension `4`. -/
theorem assouadDim_univ_withKoranyiMetric :
    Metric.assouadDim (univ : Set WithKoranyiMetric) = 4 := by
  refine le_antisymm ?_ four_le_assouadDim_univ_withKoranyiMetric
  simpa using Metric.assouadDim_le_of_isAssouadHomogeneous
    isAssouadHomogeneous_univ_withKoranyiMetric

/-- The Korányi Heisenberg metric space `WithKoranyiMetric` is metric doubling. -/
theorem isDoubling_withKoranyiMetric : Metric.IsDoubling WithKoranyiMetric := by
  rw [Metric.isDoubling_iff_assouadDim_univ_lt_top, assouadDim_univ_withKoranyiMetric]
  exact ENNReal.ofNat_lt_top

/-- Typeclass registration of `Metric.IsDoubling WithKoranyiMetric`. -/
instance instIsDoublingWithKoranyiMetric : Metric.IsDoubling WithKoranyiMetric :=
  isDoubling_withKoranyiMetric

/-- **Bi-Lipschitz non-embeddability of the Heisenberg group into `ℝ^d` (`d ≤ 3`)**: although
`WithKoranyiMetric` is homeomorphic to `ℝ × ℝ × ℝ`, there exists no bi-Lipschitz map from
`WithKoranyiMetric` into `EuclideanSpace ℝ (Fin d)` for any `d ≤ 3`. -/
theorem not_exists_biLipschitzWith_withKoranyiMetric_euclideanSpace {d : ℕ} (hd : d ≤ 3) :
    ¬ ∃ (K₁ K₂ : ℝ≥0) (f : WithKoranyiMetric → EuclideanSpace ℝ (Fin d)),
      BiLipschitzWith K₁ K₂ f := by
  rintro ⟨K₁, K₂, f, hf⟩
  have h4 : (4 : ℝ≥0∞) ≤ d := by
    rw [← assouadDim_univ_withKoranyiMetric, ← hf.assouadDim_range,
      ← Metric.assouadDim_univ_euclideanSpace d]
    exact Metric.assouadDim_mono (subset_univ _)
  have h4_nat : 4 ≤ d := by exact_mod_cast h4
  omega

end AssouadDimension

end TauCeti.HeisenbergGroup

end
