module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeLocalSchur

/-!
# Deterministic 3-Zone Step Bounds for the Edge Local Semicircle Law

This file establishes upper-half-plane Lipschitz estimates and the deterministic 3-zone step
bounds used in the continuity argument for the weak edge local semicircle law on ensembles
satisfying `EdgeEnsembleHyp`, combining the block Schur complement residual bounds from
`EdgeLocalSchur.lean` with Dobrushin stability.

## Main results

* `ProbabilityTheory.norm_resTrans_scReal_sub_le`: Lipschitz bound for the semicircle Stieltjes
  transform on the upper half-plane.
* `ProbabilityTheory.l2_opNorm_blockResolvent_sub_le_lipschitz`: Lipschitz bound for
  `blockResolvent B z` on the upper half-plane.
* `ProbabilityTheory.zone3_deterministic`: Zone 3 (`4000 * N ^ (5 / 6) ≤ z.re`) deterministic
  entrywise and weighted proximity bounds for `E.res g z - blockResolvent (E.blockTotal g) z`.
* `ProbabilityTheory.zone2_step_deterministic`: Zone 2 (`16 ≤ z.re`, `0 < z.im ≤ 2`)
  self-improving deterministic step for `z.re * ‖G i j - M i j‖`.
* `ProbabilityTheory.zone1_step_deterministic`: Zone 1 (`3 / 2 ≤ z.re ≤ 16`, `0 < z.im ≤ 2`)
  self-improving deterministic step yielding the quadratic self-consistent inequality for the
  averaged diagonal error `vbar` and an entrywise bound.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability Filter
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

/-! ### Section 1: Lipschitz Bounds and Zone 3 (Large Real Part) -/

/-- Exact Lipschitz bound `‖m_sc(z₁) - m_sc(z₂)‖ ≤ ‖z₁ - z₂‖ / z₁.im` for the semicircle
Stieltjes transform on the upper half-plane. -/
theorem norm_resTrans_scReal_sub_le {z₁ z₂ : ℂ} (h₁ : 0 < z₁.im)
    (h₂ : 0 < z₂.im) :
    ‖resolventTransform (semicircleReal 0 1) z₁ - resolventTransform (semicircleReal 0 1) z₂‖ ≤
      ‖z₁ - z₂‖ / z₁.im := by
  set m₁ := resolventTransform (semicircleReal 0 1) z₁
  set m₂ := resolventTransform (semicircleReal 0 1) z₂
  have hq₁ := semicircleResidual_at_resolventTransform (a := 0) (v := 1) h₁
  have hq₂ := semicircleResidual_at_resolventTransform (a := 0) (v := 1) h₂
  rw [semicircleResidual_def] at hq₁ hq₂
  simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hq₁ hq₂
  have hfac : (m₁ - m₂) * (m₁ + m₂ + z₁) = (z₂ - z₁) * m₂ := by linear_combination hq₁ - hq₂
  have hm₁_im : 0 < m₁.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) h₁
  have hm₂_im : 0 < m₂.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) h₂
  have hden : z₁.im ≤ ‖m₁ + m₂ + z₁‖ := by
    have him : z₁.im ≤ (m₁ + m₂ + z₁).im := by simp only [add_im]; linarith
    exact him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hm₂_le : ‖m₂‖ ≤ 1 := (edge_norm_resolventTransform_semicircleReal_lt_one h₂).le
  have hmul : z₁.im * ‖m₁ - m₂‖ ≤ ‖z₁ - z₂‖ := by
    calc z₁.im * ‖m₁ - m₂‖ ≤ ‖m₁ + m₂ + z₁‖ * ‖m₁ - m₂‖ :=
          mul_le_mul_of_nonneg_right hden (norm_nonneg _)
      _ = ‖(m₁ - m₂) * (m₁ + m₂ + z₁)‖ := by rw [norm_mul, mul_comm]
      _ = ‖(z₂ - z₁) * m₂‖ := by rw [hfac]
      _ = ‖z₁ - z₂‖ * ‖m₂‖ := by rw [norm_mul, norm_sub_rev]
      _ ≤ ‖z₁ - z₂‖ * 1 := mul_le_mul_of_nonneg_left hm₂_le (norm_nonneg _)
      _ = ‖z₁ - z₂‖ := mul_one _
  exact (le_div_iff₀ h₁).mpr (by linarith)

/-- Lipschitz bound for `blockResolvent B z` on the upper half-plane. -/
theorem l2_opNorm_blockResolvent_sub_le_lipschitz {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) {z₁ z₂ : ℂ} (h₁ : 0 < z₁.im) (h₂ : 0 < z₂.im) :
    ‖blockResolvent B z₁ - blockResolvent B z₂‖ ≤
      (1 + 1 / z₁.im) * ‖z₁ - z₂‖ / (z₁.im * z₂.im) := by
  set w₁ := z₁ + resolventTransform (semicircleReal 0 1) z₁
  set w₂ := z₂ + resolventTransform (semicircleReal 0 1) z₂
  have hw₁ : z₁.im ≤ w₁.im := by
    have hm := im_resolventTransform_pos (μ := semicircleReal 0 1)
      (IsProbabilityMeasure.ne_zero _) h₁
    simp only [w₁, add_im]; linarith
  have hw₂ : z₂.im ≤ w₂.im := by
    have hm := im_resolventTransform_pos (μ := semicircleReal 0 1)
      (IsProbabilityMeasure.ne_zero _) h₂
    simp only [w₂, add_im]; linarith
  have hw₁_pos : 0 < w₁.im := h₁.trans_le hw₁
  have hw₂_pos : 0 < w₂.im := h₂.trans_le hw₂
  have hlip := l2_opNorm_inv_sub_smul_one_sub_le hB hw₁_pos hw₂_pos
  have hw_diff : ‖w₁ - w₂‖ ≤ (1 + 1 / z₁.im) * ‖z₁ - z₂‖ := by
    have heq : w₁ - w₂ = (z₁ - z₂) +
        (resolventTransform (semicircleReal 0 1) z₁ -
          resolventTransform (semicircleReal 0 1) z₂) := by dsimp only [w₁, w₂]; ring
    rw [heq]
    have hm := norm_resTrans_scReal_sub_le h₁ h₂
    calc ‖(z₁ - z₂) + (resolventTransform (semicircleReal 0 1) z₁ -
            resolventTransform (semicircleReal 0 1) z₂)‖
        ≤ ‖z₁ - z₂‖ + ‖resolventTransform (semicircleReal 0 1) z₁ -
            resolventTransform (semicircleReal 0 1) z₂‖ := norm_add_le _ _
      _ ≤ ‖z₁ - z₂‖ + ‖z₁ - z₂‖ / z₁.im := add_le_add le_rfl hm
      _ = (1 + 1 / z₁.im) * ‖z₁ - z₂‖ := by ring
  rw [blockResolvent_def, blockResolvent_def]
  calc ‖(B - w₁ • 1)⁻¹ - (B - w₂ • 1)⁻¹‖ ≤ ‖w₁ - w₂‖ / (w₁.im * w₂.im) := hlip
    _ ≤ ((1 + 1 / z₁.im) * ‖z₁ - z₂‖) / (z₁.im * z₂.im) :=
        div_le_div₀ (by positivity) hw_diff (by positivity)
          (mul_le_mul hw₁ hw₂ h₂.le hw₁_pos.le)

/-- Operator norm bound `‖(A - z • 1)⁻¹‖ ≤ 2 / z.re` whenever `‖A‖ ≤ z.re / 2` and `0 < z.im`. -/
private lemma l2_opNorm_inv_sub_smul_one_le_two_div_re {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hre : 0 < z.re) (hz : 0 < z.im)
    (hAnorm : ‖A‖ ≤ z.re / 2) : ‖(A - z • 1)⁻¹‖ ≤ 2 / z.re := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz.ne'))
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (A - z • 1)⁻¹).opNorm_le_bound (by positivity)
    fun y ↦ ?_
  set x : EuclideanSpace ℂ n := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (A - z • 1)⁻¹ y
  have hxy : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (A - z • 1) x = y := by
    ext i
    have hmul : (A - z • 1) *ᵥ ((A - z • 1)⁻¹ *ᵥ y.ofLp) = y.ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rw [Matrix.ofLp_toEuclideanCLM]
    simpa only [x, Matrix.ofLp_toEuclideanCLM] using congrFun hmul i
  have hAx : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x‖ ≤ (z.re / 2) * ‖x‖ := by
    calc ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x‖
        ≤ ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A‖ * ‖x‖ :=
          (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm x
      _ = ‖A‖ * ‖x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ (z.re / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hAnorm (norm_nonneg _)
  have hdiff : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (A - z • 1) x =
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x - z • x := by
    ext i; simp [Matrix.ofLp_toEuclideanCLM]
  have hz_ge : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm z)
  have htri : ‖z • x‖ - ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x‖ ≤ ‖y‖ := by
    have h1 := norm_sub_norm_le (z • x) (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x)
    rw [norm_sub_rev, ← hdiff, hxy] at h1; exact h1
  rw [norm_smul] at htri
  have hmul_le : z.re * ‖x‖ ≤ 2 * ‖y‖ := by nlinarith [norm_nonneg x]
  calc ‖x‖ = (z.re * ‖x‖) / z.re := by field_simp [hre.ne']
    _ ≤ (2 * ‖y‖) / z.re := div_le_div_of_nonneg_right hmul_le hre.le
    _ = 2 / z.re * ‖y‖ := by ring

/-- Zone 3 deterministic bound: for `‖E.blockTotal g‖ ≤ 1 / 8`, `‖E.mat g‖ ≤ 4 * N ^ (5 / 6)`,
and `4000 * N ^ (5 / 6) ≤ z.re`, `0 < z.im`, we have `z.re * ‖G i j - M i j‖ ≤ 1 / 100` and
`‖G i j - M i j‖ ≤ N ^ (-5 / 6)`. -/
theorem zone3_deterministic {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hB_op : ‖E.blockTotal g‖ ≤ 1 / 8) (hH_op : ‖E.mat g‖ ≤ 4 * (N : ℝ) ^ ((5 : ℝ) / 6))
    {z : ℂ} (hre : 4000 * (N : ℝ) ^ ((5 : ℝ) / 6) ≤ z.re) (hz : 0 < z.im) :
    (∀ i j : Fin N, z.re * ‖E.res g z i j - blockResolvent (E.blockTotal g) z i j‖ ≤ 1 / 100) ∧
      (∀ i j : Fin N,
        ‖E.res g z i j - blockResolvent (E.blockTotal g) z i j‖ ≤ (N : ℝ) ^ (-(5 : ℝ) / 6)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((5 : ℝ) / 6) :=
    Real.one_le_rpow (by exact_mod_cast E.hN) (by norm_num)
  have hzre_pos : 0 < z.re := by linarith
  have hre32 : (3 / 2 : ℝ) ≤ z.re := by linarith
  have hG_op : ‖E.res g z‖ ≤ 2 / z.re := by
    rw [E.res_def]
    exact l2_opNorm_inv_sub_smul_one_le_two_div_re (E.isHermitian_mat g) hzre_pos hz (by linarith)
  have hM_op : ‖blockResolvent (E.blockTotal g) z‖ ≤ 3 / z.re :=
    l2_opNorm_blockResolvent_le_div_re (E.isHermitian_blockTotal g) hB_op hre32 hz
  set m := resolventTransform (semicircleReal 0 1) z
  have huG := (Matrix.isUnit_iff_isUnit_det _).mp
    ((E.isHermitian_mat g).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz.ne'))
  have huM := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_sub_blockResolvent_shift (E.isHermitian_blockTotal g) hz)
  have hres_id : E.res g z - blockResolvent (E.blockTotal g) z =
      -(E.res g z * ((E.mat g - E.blockTotal g + m • 1) *
        blockResolvent (E.blockTotal g) z)) := by
    have hmul : E.res g z * ((E.mat g - E.blockTotal g + m • 1) *
        blockResolvent (E.blockTotal g) z) = blockResolvent (E.blockTotal g) z - E.res g z := by
      have hdecomp : E.mat g - E.blockTotal g + m • 1 =
          (E.mat g - z • 1) - (E.blockTotal g - (z + m) • 1) := by
        ext a b; simp [add_smul]; ring
      rw [hdecomp, Matrix.sub_mul, Matrix.mul_sub, E.res_def, blockResolvent_def,
        ← Matrix.mul_assoc (E.mat g - z • 1)⁻¹ (E.mat g - z • 1),
        Matrix.nonsing_inv_mul _ huG, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ huM, Matrix.mul_one]
    rw [hmul, neg_sub]
  have h1_op : ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) 1).opNorm_le_bound zero_le_one
      fun x ↦ by rw [one_mul]; exact le_of_eq (congrArg norm (by ext a; simp))
  have hmid : ‖E.mat g - E.blockTotal g + m • 1‖ ≤ 6 * (N : ℝ) ^ ((5 : ℝ) / 6) := by
    have hm1 : ‖m‖ ≤ 1 := (edge_norm_resolventTransform_semicircleReal_lt_one hz).le
    calc ‖E.mat g - E.blockTotal g + m • 1‖
        ≤ ‖E.mat g - E.blockTotal g‖ + ‖m • (1 : Matrix (Fin N) (Fin N) ℂ)‖ := norm_add_le _ _
      _ ≤ (‖E.mat g‖ + ‖E.blockTotal g‖) + ‖m‖ * ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ := by
          rw [norm_smul]; exact add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (4 * (N : ℝ) ^ ((5 : ℝ) / 6) + 1 / 8) + 1 * 1 :=
          add_le_add (add_le_add hH_op hB_op)
            (mul_le_mul hm1 h1_op (norm_nonneg _) zero_le_one)
      _ ≤ 6 * (N : ℝ) ^ ((5 : ℝ) / 6) := by linarith
  have hdiff_op : ‖E.res g z - blockResolvent (E.blockTotal g) z‖ ≤
      36 * (N : ℝ) ^ ((5 : ℝ) / 6) / z.re ^ 2 := by
    rw [hres_id, norm_neg]
    calc ‖E.res g z * ((E.mat g - E.blockTotal g + m • 1) *
            blockResolvent (E.blockTotal g) z)‖
        ≤ ‖E.res g z‖ * ‖(E.mat g - E.blockTotal g + m • 1) *
            blockResolvent (E.blockTotal g) z‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖E.res g z‖ * (‖E.mat g - E.blockTotal g + m • 1‖ *
            ‖blockResolvent (E.blockTotal g) z‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (2 / z.re) * ((6 * (N : ℝ) ^ ((5 : ℝ) / 6)) * (3 / z.re)) :=
          mul_le_mul hG_op (mul_le_mul hmid hM_op (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = 36 * (N : ℝ) ^ ((5 : ℝ) / 6) / z.re ^ 2 := by ring
  constructor
  · intro i j
    have hpt : ‖E.res g z i j - blockResolvent (E.blockTotal g) z i j‖ ≤
        36 * (N : ℝ) ^ ((5 : ℝ) / 6) / z.re ^ 2 :=
      (Matrix.norm_apply_le_l2_opNorm _ i j).trans hdiff_op
    calc z.re * ‖E.res g z i j - blockResolvent (E.blockTotal g) z i j‖
        ≤ z.re * (36 * (N : ℝ) ^ ((5 : ℝ) / 6) / z.re ^ 2) :=
          mul_le_mul_of_nonneg_left hpt hzre_pos.le
      _ = 36 * (N : ℝ) ^ ((5 : ℝ) / 6) / z.re := by field_simp [hzre_pos.ne']
      _ ≤ 1 / 100 := by rw [div_le_iff₀ hzre_pos]; linarith
  · intro i j
    have hpt : ‖E.res g z i j - blockResolvent (E.blockTotal g) z i j‖ ≤
        36 * (N : ℝ) ^ ((5 : ℝ) / 6) / z.re ^ 2 :=
      (Matrix.norm_apply_le_l2_opNorm _ i j).trans hdiff_op
    have hinv : (N : ℝ) ^ (-(5 : ℝ) / 6) = ((N : ℝ) ^ ((5 : ℝ) / 6))⁻¹ := by
      rw [show (-(5 : ℝ) / 6) = -((5 : ℝ) / 6) by ring, Real.rpow_neg hNpos.le]
    refine hpt.trans ?_
    rw [hinv, div_le_iff₀ (sq_pos_of_pos hzre_pos), inv_mul_eq_div,
      le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ ((5 : ℝ) / 6))]
    have hzsq : (4000 * (N : ℝ) ^ ((5 : ℝ) / 6)) ^ 2 ≤ z.re ^ 2 :=
      pow_le_pow_left₀ (by positivity) hre 2
    nlinarith [sq_nonneg ((N : ℝ) ^ ((5 : ℝ) / 6))]

/-! ### Section 2: Zone 2 and Zone 1 Self-Improving Deterministic Steps -/

/-- Exact residual formula `GC - MC = - MC * ((GC⁻¹ - MC⁻¹) * GC)` on a component
`C = comp E.T i`. -/
private lemma block_res_sub_eq {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    {z : ℂ} (hz : 0 < z.im) (i : Fin N) :
    let C := comp E.T i
    let GC := (E.res g z).submatrix (Subtype.val : {x // x ∈ C} → Fin N)
      (Subtype.val : {x // x ∈ C} → Fin N)
    let MC := (blockResolvent (E.blockTotal g) z).submatrix
      (Subtype.val : {x // x ∈ C} → Fin N) (Subtype.val : {x // x ∈ C} → Fin N)
    GC - MC = -(MC * ((GC⁻¹ - MC⁻¹) * GC)) := by
  intro C GC MC
  have heq_rel := equivalence_twoStepAdj_of_goodGraph E.hT
  have hB_blk : ∀ x ∈ C, ∀ y ∉ C, E.blockTotal g x y = 0 := fun x hx y hy ↦
    E.blockTotal_eq_zero_of_not_twoStepAdj g fun hxy ↦ hy (by
      change x ∈ comp E.T i at hx; change y ∈ comp E.T i
      rw [comp_def, Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, heq_rel.trans hx.2 hxy⟩)
  have huMC : IsUnit MC := by
    have hMC_eq : MC = blockResolvent ((E.blockTotal g).submatrix
        (Subtype.val : {x // x ∈ C} → Fin N) Subtype.val) z :=
      blockResolvent_submatrix_eq (E.isHermitian_blockTotal g) C hB_blk hz
    rw [hMC_eq, blockResolvent_def]
    exact Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_sub_blockResolvent_shift
      ((E.isHermitian_blockTotal g).submatrix _) hz)
  have huGC : IsUnit GC := by
    dsimp only [GC]; rw [E.res_def]
    exact isUnit_submatrix_inv_sub_smul_one (E.isHermitian_mat g) hz.ne' C
  have hu1 := (Matrix.isUnit_iff_isUnit_det _).mp huMC
  have hu2 := (Matrix.isUnit_iff_isUnit_det _).mp huGC
  have hmul : MC * ((GC⁻¹ - MC⁻¹) * GC) = MC - GC := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hu2, Matrix.mul_one,
      ← Matrix.mul_assoc MC MC⁻¹, Matrix.mul_nonsing_inv _ hu1, Matrix.one_mul]
  rw [hmul, neg_sub]

/-- For every vertex `i ∉ blockVerts E.T`, `blockResolvent (E.blockTotal g) z i i = m_sc(z)`. -/
private lemma blockResolvent_diag_eq_of_notMem_blockVerts {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    {z : ℂ} (hz : 0 < z.im) {i : Fin N} (hi : i ∉ blockVerts E.T) :
    blockResolvent (E.blockTotal g) z i i = resolventTransform (semicircleReal 0 1) z := by
  have hrow0 : ∀ j : Fin N, E.blockTotal g i j = 0 := fun j ↦ by
    rw [E.blockTotal_def]; simp [E.b_eq_zero_of_notMem_blockVerts hi, hi]
  have hB_blk : ∀ x ∈ ({i} : Finset (Fin N)), ∀ y ∉ ({i} : Finset (Fin N)),
      E.blockTotal g x y = 0 := fun x hx y _ ↦ by
    rw [Finset.mem_singleton] at hx; subst hx; exact hrow0 y
  let f : {x // x ∈ ({i} : Finset (Fin N))} → Fin N := Subtype.val
  have hsub := blockResolvent_submatrix_eq (E.isHermitian_blockTotal g) {i} hB_blk hz
  have hzero : (E.blockTotal g).submatrix f f = 0 := by
    ext x y
    simp only [f, Matrix.submatrix_apply, Matrix.zero_apply, Finset.mem_singleton.mp x.2, hrow0]
  change (blockResolvent (E.blockTotal g) z).submatrix f f =
    blockResolvent ((E.blockTotal g).submatrix f f) z at hsub
  rw [hzero, blockResolvent_def (B := (0 : Matrix _ _ ℂ)), zero_sub] at hsub
  set m := resolventTransform (semicircleReal 0 1) z
  have hq := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at hq
  simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hq
  have hm_mul : (-(z + m)) * m = 1 := by linear_combination -hq
  set A : Matrix {x // x ∈ ({i} : Finset (Fin N))} {x // x ∈ ({i} : Finset (Fin N))} ℂ :=
    -(z + m) • (1 : Matrix {x // x ∈ ({i} : Finset (Fin N))} {x // x ∈ ({i} : Finset (Fin N))} ℂ)
  have hu : IsUnit A.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    simpa only [A, hzero, zero_sub, neg_smul] using
      isUnit_sub_blockResolvent_shift ((E.isHermitian_blockTotal g).submatrix f) hz
  have hinv_eq : A⁻¹ = m • 1 := by
    have hprod : A * (m • 1) = 1 := by
      dsimp only [A]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hm_mul, one_smul]
    calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * (A * (m • 1)) := by rw [hprod]
      _ = (A⁻¹ * A) * (m • 1) := (Matrix.mul_assoc _ _ _).symm
      _ = m • 1 := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hi_mem : i ∈ ({i} : Finset (Fin N)) := Finset.mem_singleton_self i
  have hentry := congrFun (congrFun hsub ⟨i, hi_mem⟩) ⟨i, hi_mem⟩
  rw [← neg_smul] at hentry
  change blockResolvent (E.blockTotal g) z i i = A⁻¹ ⟨i, hi_mem⟩ ⟨i, hi_mem⟩ at hentry
  rw [hinv_eq] at hentry
  simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hentry

/-- Zone 2 self-improving step (`16 ≤ z.re`, `0 < z.im ≤ 2`): if the weighted a priori bound
`z.re * ‖G i j - M i j‖ ≤ 1 / 50` holds, then `z.re * ‖G i j - M i j‖` improves to
`14 * ε_R + 24 * (τ_L + √(C_M * (4 / z.re) / (N ^ 2 * z.im)))`. -/
theorem zone2_step_deterministic {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hg_supp : g ∈ supportEvent E) (hg_row : g ∈ RowL2Bdd E)
    (hB_op : ‖E.blockTotal g‖ ≤ 1 / 8) (hc3N : c₃ / N ≤ 1 / 10)
    {z : ℂ} (hre : 16 ≤ z.re) (hz : 0 < z.im) (hz2 : z.im ≤ 2)
    {τ_L τ_Q τ_D : ℝ} (hL_nn : 0 ≤ τ_L) (hD_nn : 0 ≤ τ_D)
    (hg_ldi : g ∈ PointGoodLdi E z τ_L τ_Q τ_D)
    (hclose : ∀ a b : Fin N,
      z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ 1 / 50) :
    let ε_R : ℝ :=
      (C_M + Real.sqrt C_M) / N + 2 * (N : ℝ) ^ (-stage2DiagExp ε) +
      c₃ / N + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) *
        (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) +
      12 * c₂ / (N * z.re) + 360 * c₂ / (N * z.im) +
      8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re +
      τ_D + τ_Q +
      2 * Real.sqrt (2 * C_v + 1) * Real.sqrt (C_M * (4 / z.re) / (N * z.im)) +
      (C_M / N) * Real.sqrt ((4 / z.re) / (N * z.im))
    ∀ a b : Fin N,
      z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤
        14 * ε_R + 24 * (τ_L + Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im))) := by
  intro ε_R
  have hzre_pos : 0 < z.re := by linarith
  have hre32 : (3 / 2 : ℝ) ≤ z.re := by linarith
  have heq_rel := equivalence_twoStepAdj_of_goodGraph E.hT
  set M := blockResolvent (E.blockTotal g) z
  have hM_op : ‖M‖ ≤ 3 / z.re :=
    l2_opNorm_blockResolvent_le_div_re (E.isHermitian_blockTotal g) hB_op hre32 hz
  have hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    ⟨(⟨0, E.hN⟩, ⟨0, E.hN⟩), Finset.mem_univ _⟩
  let Λ : ℝ := Finset.univ.sup' hne fun p : Fin N × Fin N ↦ z.re * ‖E.res g z p.1 p.2 - M p.1 p.2‖
  have hΛ_le (a b : Fin N) : z.re * ‖E.res g z a b - M a b‖ ≤ Λ :=
    Finset.le_sup' (fun p : Fin N × Fin N ↦ z.re * ‖E.res g z p.1 p.2 - M p.1 p.2‖)
      (Finset.mem_univ (a, b))
  have hΛ_nn : 0 ≤ Λ := (mul_nonneg hzre_pos.le (norm_nonneg _)).trans
    (hΛ_le ⟨0, E.hN⟩ ⟨0, E.hN⟩)
  have hstep (a b : Fin N) :
      z.re * ‖E.res g z a b - M a b‖ ≤
        (1 / 2) * Λ + 7 * ε_R +
          12 * (τ_L + Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im))) := by
    let C := comp E.T a
    have haC : a ∈ C := by
      change a ∈ comp E.T a; rw [comp_def, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, heq_rel.refl a⟩
    obtain ⟨hGC_op, _, _⟩ := minorBdd_of_entrywise_close E hB_op hre32 hz hz2 hclose a
    obtain ⟨hschur, hoff⟩ :=
      block_schur_residual_le E hg_supp hg_row hB_op hre32 hz hz2 hD_nn hg_ldi hclose a
    have hεR_nn : 0 ≤ ε_R := (norm_nonneg _).trans (hschur ⟨a, haC⟩ ⟨a, haC⟩)
    by_cases hbC : b ∈ C
    · let GC := (E.res g z).submatrix (Subtype.val : {x // x ∈ C} → Fin N)
        (Subtype.val : {x // x ∈ C} → Fin N)
      let MC := M.submatrix (Subtype.val : {x // x ∈ C} → Fin N)
        (Subtype.val : {x // x ∈ C} → Fin N)
      have hres_blk : GC - MC = -(MC * ((GC⁻¹ - MC⁻¹) * GC)) := block_res_sub_eq E g hz a
      have hinv_pt (c d : {x // x ∈ C}) : ‖(GC⁻¹ - MC⁻¹) c d‖ ≤ (11 / 10) * (Λ / z.re) + ε_R := by
        have hs_sum : ∑ k : Fin N, E.s c.1 k ≤ 11 / 10 := by
          have h1 := E.hs_row c.1; linarith [(le_abs_self _).trans h1]
        have hdiag : ‖if c = d then ∑ k : Fin N, (E.s c.1 k : ℂ) * (E.res g z k k - M k k)
            else 0‖ ≤ (11 / 10) * (Λ / z.re) := by
          split_ifs
          · calc ‖∑ k : Fin N, (E.s c.1 k : ℂ) * (E.res g z k k - M k k)‖
                ≤ ∑ k : Fin N, E.s c.1 k * (Λ / z.re) :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
                    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (E.hs_nonneg _ _)]
                    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hzre_pos).mpr (by
                      linarith [hΛ_le k k])) (E.hs_nonneg _ _))
              _ = (∑ k : Fin N, E.s c.1 k) * (Λ / z.re) := (Finset.sum_mul _ _ _).symm
              _ ≤ (11 / 10) * (Λ / z.re) := mul_le_mul_of_nonneg_right hs_sum (by positivity)
          · rw [norm_zero]; positivity
        have htri := norm_sub_le ((GC⁻¹ - MC⁻¹) c d +
          (if c = d then ∑ k : Fin N, (E.s c.1 k : ℂ) * (E.res g z k k - M k k) else 0))
          (if c = d then ∑ k : Fin N, (E.s c.1 k : ℂ) * (E.res g z k k - M k k) else 0)
        rw [add_sub_cancel_right] at htri
        exact htri.trans ((add_le_add (hschur c d) hdiag).trans_eq (add_comm _ _))
      have hcardC : (Fintype.card {x // x ∈ C} : ℝ) ≤ 3 := by
        rw [Fintype.card_coe]; exact_mod_cast card_comp_le_three_of_goodGraph E.hT a
      have hMC_pt (c d : {x // x ∈ C}) : ‖MC c d‖ ≤ 3 / z.re :=
        (Matrix.norm_apply_le_l2_opNorm M c.1 d.1).trans hM_op
      have hGC_pt (c d : {x // x ∈ C}) : ‖GC c d‖ ≤ 4 / z.re :=
        (Matrix.norm_apply_le_l2_opNorm GC c d).trans hGC_op
      have hpt : ‖E.res g z a b - M a b‖ ≤
          9 * ((3 / z.re) * (((11 / 10) * (Λ / z.re) + ε_R) * (4 / z.re))) := by
        have heq := congrFun (congrFun hres_blk ⟨a, haC⟩) ⟨b, hbC⟩
        have hentry : E.res g z a b - M a b = - ∑ c : {x // x ∈ C}, ∑ d : {x // x ∈ C},
            MC ⟨a, haC⟩ c * ((GC⁻¹ - MC⁻¹) c d * GC d ⟨b, hbC⟩) := by
          simpa only [GC, MC, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.neg_apply,
            Matrix.mul_apply, Finset.mul_sum] using heq
        rw [hentry, norm_neg]
        have hε_nn : 0 ≤ (11 / 10) * (Λ / z.re) + ε_R := by positivity
        calc ‖∑ c : {x // x ∈ C}, ∑ d : {x // x ∈ C},
                MC ⟨a, haC⟩ c * ((GC⁻¹ - MC⁻¹) c d * GC d ⟨b, hbC⟩)‖
            ≤ ∑ c : {x // x ∈ C}, ∑ d : {x // x ∈ C},
                (3 / z.re) * (((11 / 10) * (Λ / z.re) + ε_R) * (4 / z.re)) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ by
                  rw [norm_mul, norm_mul]
                  exact mul_le_mul (hMC_pt _ c) (mul_le_mul (hinv_pt c d) (hGC_pt d _)
                    (norm_nonneg _) hε_nn) (by positivity) (by positivity)))
          _ = (Fintype.card {x // x ∈ C} : ℝ) ^ 2 *
                ((3 / z.re) * (((11 / 10) * (Λ / z.re) + ε_R) * (4 / z.re))) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 3 ^ 2 * ((3 / z.re) * (((11 / 10) * (Λ / z.re) + ε_R) * (4 / z.re))) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardC 2)
                (by positivity)
          _ = 9 * ((3 / z.re) * (((11 / 10) * (Λ / z.re) + ε_R) * (4 / z.re))) := by ring
      have hmul := mul_le_mul_of_nonneg_left hpt hzre_pos.le
      have hsimp : z.re * (9 * ((3 / z.re) * (((11 / 10) * (Λ / z.re) + ε_R) * (4 / z.re)))) =
          (1188 / 10) * Λ / z.re ^ 2 + 108 * ε_R / z.re := by
        field_simp [hzre_pos.ne']; ring
      have h1 : (1188 / 10) * Λ / z.re ^ 2 ≤ (1 / 2) * Λ := by
        have hsq : (256 : ℝ) ≤ z.re ^ 2 := by nlinarith
        rw [div_le_iff₀ (sq_pos_of_pos hzre_pos)]; nlinarith
      have h2 : 108 * ε_R / z.re ≤ 7 * ε_R := by
        rw [div_le_iff₀ hzre_pos]; nlinarith
      have hL0 : 0 ≤ τ_L + Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im)) :=
        add_nonneg hL_nn (Real.sqrt_nonneg _)
      rw [hsimp] at hmul; linarith
    · have hMab : M a b = 0 := blockResolvent_apply_eq_zero_of_not_rel heq_rel
        (E.isHermitian_blockTotal g) (fun x y hxy ↦ E.blockTotal_eq_zero_of_not_twoStepAdj g hxy)
        hz fun hab ↦ hbC (by
          change b ∈ comp E.T a; rw [comp_def, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hab⟩)
      have ho := hoff ⟨a, haC⟩ ⟨b, hbC⟩
      rw [hMab, sub_zero]
      have hmul := mul_le_mul_of_nonneg_left ho hzre_pos.le
      have hsimp : z.re * ((12 / z.re) *
          (τ_L + Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im)))) =
          12 * (τ_L + Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im))) := by
        field_simp [hzre_pos.ne']
      rw [hsimp] at hmul; linarith
  have hΛ_bound : Λ ≤ (1 / 2) * Λ + 7 * ε_R +
      12 * (τ_L + Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im))) :=
    Finset.sup'_le hne _ fun p _ ↦ hstep p.1 p.2
  intro a b
  exact (hΛ_le a b).trans (by linarith)

/-- First half of Zone 1 core: Dobrushin bound on centered diagonal fluctuations `w_k = v_k - vbar`
together with the sharpened averaged residual bound on `q = vbar - m^2 * vbar - m * vbar^2` and
the block-Schur expansion bound. -/
private lemma zone1_dobrushin_core {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hB_op : ‖E.blockTotal g‖ ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 8))
    (hc3N : c₃ / N ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 100))
    (hN_dob : 4 * (c₃ + min c₁ (1 / 2)) ≤ min c₁ (1 / 2) * N)
    {z : ℂ} (hz : 0 < z.im) {ε_R : ℝ} (hεR_nn : 0 ≤ ε_R)
    (hΛ_ap : ∀ a b : Fin N,
      ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ min c₁ (1 / 2) / 10000)
    (hschur_all : ∀ i : Fin N,
      let C := comp E.T i
      let GC := (E.res g z).submatrix (Subtype.val : {x // x ∈ C} → Fin N)
        (Subtype.val : {x // x ∈ C} → Fin N)
      let MC := (blockResolvent (E.blockTotal g) z).submatrix
        (Subtype.val : {x // x ∈ C} → Fin N) (Subtype.val : {x // x ∈ C} → Fin N)
      ∀ a b : {x // x ∈ C},
        ‖(GC⁻¹ - MC⁻¹) a b +
          (if a = b then ∑ k : Fin N, (E.s a.1 k : ℂ) *
            (E.res g z k k - blockResolvent (E.blockTotal g) z k k) else 0)‖ ≤ ε_R) :
    let c₀ := min c₁ (1 / 2)
    let M := blockResolvent (E.blockTotal g) z
    let m := resolventTransform (semicircleReal 0 1) z
    let v (k : Fin N) : ℂ := E.res g z k k - M k k
    let vbar : ℂ := (N : ℂ)⁻¹ * ∑ k : Fin N, v k
    ∃ U : ℝ, 0 ≤ U ∧ (∀ k : Fin N, ‖v k - vbar‖ ≤ U) ∧
      U ≤ (1 / 10000) * ‖vbar‖ + (768 / c₀) * ε_R ∧
      ‖vbar - m ^ 2 * vbar - m * vbar ^ 2‖ ≤
        (3 * c₃ / N) + 3 * (‖vbar‖ + U) * U + 24 * ε_R +
          56 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) ∧
      ∀ i : Fin N, let C := comp E.T i
        ∀ a b : {x // x ∈ C},
          ‖(E.res g z a.1 b.1 - M a.1 b.1) -
            ∑ c : {x // x ∈ C}, M a.1 c.1 * (∑ k : Fin N, (E.s c.1 k : ℂ) * v k) *
              E.res g z c.1 b.1‖ ≤ 24 * ε_R := by
  intro c₀ M m v vbar
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hc₀_pos : 0 < c₀ := lt_min E.hc₁ (by norm_num)
  have hc₀_le : c₀ ≤ 1 / 2 := min_le_right _ _
  have hB_le8 : ‖E.blockTotal g‖ ≤ 1 / 8 := hB_op.trans (min_le_right _ _)
  have hB_lec : ‖E.blockTotal g‖ ≤ c₀ / 10 ^ 7 := hB_op.trans (min_le_left _ _)
  have hc3_lec : c₃ / N ≤ c₀ / 10 ^ 7 := hc3N.trans (min_le_left _ _)
  have hc3_le100 : c₃ / N ≤ 1 / 100 := hc3N.trans (min_le_right _ _)
  have heq_rel := equivalence_twoStepAdj_of_goodGraph E.hT
  set B_op := ‖E.blockTotal g‖
  have hm1 : ‖m‖ ≤ 1 := (edge_norm_resolventTransform_semicircleReal_lt_one hz).le
  have hM_sub_op : ‖M - m • 1‖ ≤ (4 / 3) * B_op :=
    l2_opNorm_blockResolvent_sub_le (E.isHermitian_blockTotal g) (by linarith) hz
  have hM_pt_sub (a b : Fin N) : ‖M a b - (if a = b then m else 0)‖ ≤ 2 * B_op := by
    have h1 := (Matrix.norm_apply_le_l2_opNorm (M - m • 1) a b).trans hM_sub_op
    have heq : (M - m • 1) a b = M a b - if a = b then m else 0 := by
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    rw [heq] at h1; linarith [norm_nonneg (E.blockTotal g)]
  have hM_pt (a b : Fin N) : ‖M a b‖ ≤ 4 / 3 := by
    have h1 := hM_pt_sub a b
    have h2 : ‖if a = b then m else 0‖ ≤ 1 := by split_ifs <;> simp [hm1]
    have htri := norm_add_le (M a b - if a = b then m else 0) (if a = b then m else 0)
    rw [sub_add_cancel] at htri; linarith
  have hG_pt (a b : Fin N) : ‖E.res g z a b‖ ≤ 2 := by
    have h1 := hΛ_ap a b
    have htri := norm_add_le (E.res g z a b - M a b) (M a b)
    rw [sub_add_cancel] at htri; linarith [hM_pt a b]
  let w (k : Fin N) : ℂ := v k - vbar
  have hneN : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, E.hN⟩, Finset.mem_univ _⟩
  let U : ℝ := Finset.univ.sup' hneN fun k : Fin N ↦ ‖w k‖
  have hU_le (k : Fin N) : ‖w k‖ ≤ U :=
    Finset.le_sup' (fun k : Fin N ↦ ‖w k‖) (Finset.mem_univ k)
  have hU_nn : 0 ≤ U := (norm_nonneg _).trans (hU_le ⟨0, E.hN⟩)
  have hv_le (k : Fin N) : ‖v k‖ ≤ ‖vbar‖ + U := by
    have h1 : v k = vbar + w k := by dsimp only [w]; ring
    rw [h1]; exact (norm_add_le _ _).trans (add_le_add le_rfl (hU_le k))
  have hvbar_ap : ‖vbar‖ ≤ c₀ / 10000 := by
    dsimp only [vbar]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, v k‖
        ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, (c₀ / 10000) := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hΛ_ap k k)) (by positivity)
      _ = c₀ / 10000 := by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']
  have hU_ap : U ≤ c₀ / 5000 := Finset.sup'_le hneN _ fun k _ ↦ by
    dsimp only [w]; exact (norm_sub_le _ _).trans (by linarith [hΛ_ap k k, hvbar_ap])
  have hsum_s_le (k : Fin N) : ∑ j : Fin N, E.s k j ≤ 2 := by
    have h1 := E.hs_row k; linarith [(le_abs_self _).trans h1]
  have hd_diff (a : Fin N) :
      ‖(∑ k : Fin N, (E.s a k : ℂ) * v k) - vbar‖ ≤ (c₃ / N) * ‖vbar‖ + 2 * U := by
    have heq : (∑ k : Fin N, (E.s a k : ℂ) * v k) - vbar =
        (((∑ k : Fin N, E.s a k) - 1 : ℝ) : ℂ) * vbar + ∑ k : Fin N, (E.s a k : ℂ) * w k := by
      have h1 : ∑ k : Fin N, (E.s a k : ℂ) * v k =
          (∑ k : Fin N, (E.s a k : ℂ)) * vbar + ∑ k : Fin N, (E.s a k : ℂ) * w k := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [w]; ring
      rw [h1]; push_cast; ring
    rw [heq]
    have h1 : ‖(((∑ k : Fin N, E.s a k) - 1 : ℝ) : ℂ) * vbar‖ ≤ (c₃ / N) * ‖vbar‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (E.hs_row a) (norm_nonneg _)
    have h2 : ‖∑ k : Fin N, (E.s a k : ℂ) * w k‖ ≤ 2 * U := by
      calc ‖∑ k : Fin N, (E.s a k : ℂ) * w k‖
          ≤ ∑ k : Fin N, E.s a k * U := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (E.hs_nonneg _ _)]
              exact mul_le_mul_of_nonneg_left (hU_le k) (E.hs_nonneg _ _))
        _ = (∑ k : Fin N, E.s a k) * U := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * U := mul_le_mul_of_nonneg_right (hsum_s_le a) hU_nn
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hd_norm (a : Fin N) : ‖∑ k : Fin N, (E.s a k : ℂ) * v k‖ ≤ 2 * (‖vbar‖ + U) := by
    calc ‖∑ k : Fin N, (E.s a k : ℂ) * v k‖
        ≤ ∑ k : Fin N, E.s a k * (‖vbar‖ + U) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (E.hs_nonneg _ _)]
            exact mul_le_mul_of_nonneg_left (hv_le k) (E.hs_nonneg _ _))
      _ = (∑ k : Fin N, E.s a k) * (‖vbar‖ + U) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (‖vbar‖ + U) := mul_le_mul_of_nonneg_right (hsum_s_le a) (by positivity)
  have hblk_exp (i : Fin N) :
      let C := comp E.T i
      ∀ a b : {x // x ∈ C},
        ‖(E.res g z a.1 b.1 - M a.1 b.1) -
          ∑ c : {x // x ∈ C}, M a.1 c.1 * (∑ k : Fin N, (E.s c.1 k : ℂ) * v k) *
            E.res g z c.1 b.1‖ ≤ 24 * ε_R := by
    intro C a b
    let GC := (E.res g z).submatrix (Subtype.val : {x // x ∈ C} → Fin N)
      (Subtype.val : {x // x ∈ C} → Fin N)
    let MC := M.submatrix (Subtype.val : {x // x ∈ C} → Fin N)
      (Subtype.val : {x // x ∈ C} → Fin N)
    have hschur := hschur_all i
    have hres_blk := congrFun (congrFun (block_res_sub_eq E g hz i) a) b
    have hcardC : (Fintype.card {x // x ∈ C} : ℝ) ≤ 3 := by
      rw [Fintype.card_coe]; exact_mod_cast card_comp_le_three_of_goodGraph E.hT i
    let RC (c d : {x // x ∈ C}) : ℂ :=
      (GC⁻¹ - MC⁻¹) c d + if c = d then ∑ k : Fin N, (E.s c.1 k : ℂ) * v k else 0
    have hdiff : (E.res g z a.1 b.1 - M a.1 b.1) -
        ∑ c : {x // x ∈ C}, M a.1 c.1 * (∑ k : Fin N, (E.s c.1 k : ℂ) * v k) * E.res g z c.1 b.1 =
        - ∑ c : {x // x ∈ C}, ∑ d : {x // x ∈ C}, M a.1 c.1 * RC c d * E.res g z d.1 b.1 := by
      have h1 : E.res g z a.1 b.1 - M a.1 b.1 =
          - ∑ c : {x // x ∈ C}, ∑ d : {x // x ∈ C},
              M a.1 c.1 * (GC⁻¹ - MC⁻¹) c d * E.res g z d.1 b.1 := by
        have h' := hres_blk
        simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.neg_apply,
          Matrix.mul_apply, Finset.mul_sum] at h'
        rw [h']; congr 1
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by
          rw [Matrix.sub_apply]; dsimp only [GC, MC, M]; ring
      have h2 : ∑ c : {x // x ∈ C}, ∑ d : {x // x ∈ C},
            M a.1 c.1 * (if c = d then ∑ k : Fin N, (E.s c.1 k : ℂ) * v k else 0) *
              E.res g z d.1 b.1 =
          ∑ c : {x // x ∈ C}, M a.1 c.1 * (∑ k : Fin N, (E.s c.1 k : ℂ) * v k) *
            E.res g z c.1 b.1 := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_eq_single c (fun d _ hdc ↦ by simp [hdc.symm])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
      rw [h1, ← h2]
      have hcomb : ∀ c d : {x // x ∈ C},
          M a.1 c.1 * RC c d * E.res g z d.1 b.1 =
          M a.1 c.1 * (GC⁻¹ - MC⁻¹) c d * E.res g z d.1 b.1 +
          M a.1 c.1 * (if c = d then ∑ k : Fin N, (E.s c.1 k : ℂ) * v k else 0) *
            E.res g z d.1 b.1 := fun c d ↦ by dsimp only [RC]; ring
      simp_rw [hcomb, Finset.sum_add_distrib]; ring
    rw [hdiff, norm_neg]
    calc ‖∑ c : {x // x ∈ C}, ∑ d : {x // x ∈ C}, M a.1 c.1 * RC c d * E.res g z d.1 b.1‖
        ≤ ∑ c : {x // x ∈ C}, ∑ d : {x // x ∈ C}, (4 / 3) * ε_R * 2 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ by
              rw [norm_mul, norm_mul]
              exact mul_le_mul (mul_le_mul (hM_pt a.1 c.1) (hschur c d) (norm_nonneg _)
                (by positivity)) (hG_pt d.1 b.1) (norm_nonneg _) (by positivity)))
      _ = (Fintype.card {x // x ∈ C} : ℝ) ^ 2 * ((4 / 3) * ε_R * 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 3 ^ 2 * ((4 / 3) * ε_R * 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardC 2) (by positivity)
      _ = 24 * ε_R := by ring
  let r' (i : Fin N) : ℂ :=
    v i - m ^ 2 * (∑ k : Fin N, (E.s i k : ℂ) * v k) - m * vbar ^ 2
  have hr'_core (i : Fin N) :
      let di := ∑ k : Fin N, (E.s i k : ℂ) * v k
      ‖m * (di * v i - vbar ^ 2)‖ ≤
        (2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U := by
    intro di
    have hc₃ := E.hc₃
    have hdecomp : di * v i - vbar ^ 2 = (di - vbar) * v i + vbar * w i := by
      dsimp only [w]; ring
    have hnorm1 : ‖di * v i - vbar ^ 2‖ ≤
        ((c₃ / N) * ‖vbar‖ + 2 * U) * (‖vbar‖ + U) + ‖vbar‖ * U := by
      rw [hdecomp]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul (hd_diff i) (hv_le i) (norm_nonneg _) (by positivity)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hU_le i) (norm_nonneg _)
    have hvu_le2 : ‖vbar‖ + U ≤ 2 := by linarith only [hvbar_ap, hU_ap, hc₀_le]
    calc ‖m * (di * v i - vbar ^ 2)‖ = ‖m‖ * ‖di * v i - vbar ^ 2‖ := norm_mul _ _
      _ ≤ 1 * ‖di * v i - vbar ^ 2‖ := mul_le_mul_of_nonneg_right hm1 (norm_nonneg _)
      _ = ‖di * v i - vbar ^ 2‖ := one_mul _
      _ ≤ ((c₃ / N) * ‖vbar‖ + 2 * U) * (‖vbar‖ + U) + ‖vbar‖ * U := hnorm1
      _ ≤ (2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U := by
          have hvu : (c₃ / N) * ‖vbar‖ * (‖vbar‖ + U) ≤ (2 * c₃ / N) * ‖vbar‖ := by
            have h2c : (2 * c₃ / N) * ‖vbar‖ = 2 * ((c₃ / N) * ‖vbar‖) := by ring
            have hc3v : 0 ≤ (c₃ / N) * ‖vbar‖ :=
              mul_nonneg (div_nonneg hc₃ hNpos.le) (norm_nonneg _)
            rw [h2c]; nlinarith only [hvu_le2, hc3v]
          nlinarith only [hvu, norm_nonneg vbar, hU_nn]
  have hr'_all (i : Fin N) :
      ‖r' i‖ ≤ 28 * B_op * (‖vbar‖ + U) + (2 * c₃ / N) * ‖vbar‖ +
        3 * (‖vbar‖ + U) * U + 24 * ε_R := by
    let C := comp E.T i
    have hiC : i ∈ C := by
      change i ∈ comp E.T i; rw [comp_def, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, heq_rel.refl i⟩
    set di := ∑ k : Fin N, (E.s i k : ℂ) * v k
    have h1 := hblk_exp i ⟨i, hiC⟩ ⟨i, hiC⟩
    have hsplit_sum : ∑ c : {x // x ∈ C}, M i c.1 * (∑ k : Fin N, (E.s c.1 k : ℂ) * v k) *
          E.res g z c.1 i =
        M i i * di * E.res g z i i +
        ∑ c ∈ Finset.univ.erase (⟨i, hiC⟩ : {x // x ∈ C}),
          M i c.1 * (∑ k : Fin N, (E.s c.1 k : ℂ) * v k) * E.res g z c.1 i := by
      dsimp only [di]
      exact (Finset.add_sum_erase Finset.univ
        (fun c : {x // x ∈ C} ↦ M i c.1 * (∑ k : Fin N, (E.s c.1 k : ℂ) * v k) * E.res g z c.1 i)
        (Finset.mem_univ ⟨i, hiC⟩)).symm
    have hoff_sum : ‖∑ c ∈ Finset.univ.erase (⟨i, hiC⟩ : {x // x ∈ C}),
        M i c.1 * (∑ k : Fin N, (E.s c.1 k : ℂ) * v k) * E.res g z c.1 i‖ ≤
        16 * B_op * (‖vbar‖ + U) := by
      have hcard_er : ((Finset.univ.erase (⟨i, hiC⟩ : {x // x ∈ C})).card : ℝ) ≤ 2 := by
        have h1 : (Finset.univ.erase (⟨i, hiC⟩ : {x // x ∈ C})).card = C.card - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]
        have h2 : C.card ≤ 3 := card_comp_le_three_of_goodGraph E.hT i
        rw [h1]; exact_mod_cast (show C.card - 1 ≤ 2 by omega)
      calc ‖∑ c ∈ Finset.univ.erase (⟨i, hiC⟩ : {x // x ∈ C}),
              M i c.1 * (∑ k : Fin N, (E.s c.1 k : ℂ) * v k) * E.res g z c.1 i‖
          ≤ ∑ _c ∈ Finset.univ.erase (⟨i, hiC⟩ : {x // x ∈ C}),
              (2 * B_op) * (2 * (‖vbar‖ + U)) * 2 :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc ↦ by
              have hne : i ≠ c.1 := fun heq ↦ (Finset.ne_of_mem_erase hc) (Subtype.ext heq.symm)
              have hMic : ‖M i c.1‖ ≤ 2 * B_op := by simpa [hne] using hM_pt_sub i c.1
              rw [norm_mul, norm_mul]
              exact mul_le_mul (mul_le_mul hMic (hd_norm c.1) (norm_nonneg _) (by positivity))
                (hG_pt c.1 i) (norm_nonneg _) (by positivity))
        _ = ((Finset.univ.erase (⟨i, hiC⟩ : {x // x ∈ C})).card : ℝ) *
              ((2 * B_op) * (2 * (‖vbar‖ + U)) * 2) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * ((2 * B_op) * (2 * (‖vbar‖ + U)) * 2) :=
            mul_le_mul_of_nonneg_right hcard_er (by positivity)
        _ = 16 * B_op * (‖vbar‖ + U) := by ring
    have hdiag_diff : ‖M i i * di * E.res g z i i - m ^ 2 * di - m * vbar ^ 2‖ ≤
        12 * B_op * (‖vbar‖ + U) + (2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U := by
      have hid : M i i * di * E.res g z i i - m ^ 2 * di - m * vbar ^ 2 =
          (M i i - m) * di * E.res g z i i + m * di * (M i i - m) + m * (di * v i - vbar ^ 2) := by
        have hG : E.res g z i i = M i i + v i := by dsimp only [v]; ring
        rw [hG]; ring
      rw [hid]
      have hMii : ‖M i i - m‖ ≤ 2 * B_op := by simpa using hM_pt_sub i i
      have hterm1 : ‖(M i i - m) * di * E.res g z i i‖ ≤ 8 * B_op * (‖vbar‖ + U) := by
        rw [norm_mul, norm_mul]
        calc ‖M i i - m‖ * ‖di‖ * ‖E.res g z i i‖
            ≤ (2 * B_op) * (2 * (‖vbar‖ + U)) * 2 :=
              mul_le_mul (mul_le_mul hMii (hd_norm i) (norm_nonneg _) (by positivity)) (hG_pt i i)
                (norm_nonneg _) (by positivity)
          _ = 8 * B_op * (‖vbar‖ + U) := by ring
      have hterm2 : ‖m * di * (M i i - m)‖ ≤ 4 * B_op * (‖vbar‖ + U) := by
        rw [norm_mul, norm_mul]
        calc ‖m‖ * ‖di‖ * ‖M i i - m‖
            ≤ 1 * (2 * (‖vbar‖ + U)) * (2 * B_op) :=
              mul_le_mul (mul_le_mul hm1 (hd_norm i) (norm_nonneg _) zero_le_one) hMii
                (norm_nonneg _) (by positivity)
          _ = 4 * B_op * (‖vbar‖ + U) := by ring
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add hterm1 hterm2)) (hr'_core i))).trans (by linarith)
    have hrew : r' i = (v i - ∑ c : {x // x ∈ C}, M i c.1 * (∑ k : Fin N, (E.s c.1 k : ℂ) * v k) *
          E.res g z c.1 i) +
        (M i i * di * E.res g z i i - m ^ 2 * di - m * vbar ^ 2) +
        ∑ c ∈ Finset.univ.erase (⟨i, hiC⟩ : {x // x ∈ C}),
          M i c.1 * (∑ k : Fin N, (E.s c.1 k : ℂ) * v k) * E.res g z c.1 i := by
      dsimp only [r']; rw [hsplit_sum]; ring
    rw [hrew]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h1 hdiag_diff)) hoff_sum)).trans (by linarith)
  have hr'_good {i : Fin N} (hi : i ∉ blockVerts E.T) :
      ‖r' i‖ ≤ (2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U + 24 * ε_R := by
    let C := comp E.T i
    have hcomp : C = {i} := comp_eq_singleton_of_notMem_blockVerts hi
    have hiC : i ∈ C := by rw [hcomp]; exact Finset.mem_singleton_self i
    have hMii : M i i = m := blockResolvent_diag_eq_of_notMem_blockVerts E g hz hi
    have h1 := hblk_exp i ⟨i, hiC⟩ ⟨i, hiC⟩
    have hsum1 : ∑ c : {x // x ∈ C}, M i c.1 * (∑ k : Fin N, (E.s c.1 k : ℂ) * v k) *
          E.res g z c.1 i =
        m * (∑ k : Fin N, (E.s i k : ℂ) * v k) * (m + v i) := by
      rw [Finset.sum_eq_single (⟨i, hiC⟩ : {x // x ∈ C})
        (fun c _ hc ↦ (hc (Subtype.ext (Finset.mem_singleton.mp (hcomp ▸ c.2)))).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim), hMii]
      have hG : E.res g z i i = m + v i := by dsimp only [v]; rw [hMii]; ring
      rw [hG]
    rw [hsum1] at h1
    have hrew : r' i = (v i - m * (∑ k : Fin N, (E.s i k : ℂ) * v k) * (m + v i)) +
        m * ((∑ k : Fin N, (E.s i k : ℂ) * v k) * v i - vbar ^ 2) := by
      dsimp only [r']; ring
    rw [hrew]
    exact ((norm_add_le _ _).trans (add_le_add h1 (hr'_core i))).trans (by linarith)
  let q : ℂ := vbar - m ^ 2 * vbar - m * vbar ^ 2
  have hq_eq : q = (N : ℂ)⁻¹ * ∑ i : Fin N, r' i +
      m ^ 2 * ((N : ℂ)⁻¹ * ∑ j : Fin N, (((∑ i : Fin N, E.s i j) - 1 : ℝ) : ℂ) * v j) := by
    have hsum_r : ∑ i : Fin N, r' i =
        (∑ i : Fin N, v i) - m ^ 2 * (∑ i : Fin N, ∑ k : Fin N, (E.s i k : ℂ) * v k) -
          (N : ℂ) * (m * vbar ^ 2) := by
      simp only [r', Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    have hswap : ∑ i : Fin N, ∑ k : Fin N, (E.s i k : ℂ) * v k =
        (∑ j : Fin N, v j) + ∑ j : Fin N, (((∑ i : Fin N, E.s i j) - 1 : ℝ) : ℂ) * v j := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, ← Complex.ofReal_sum]; push_cast; ring
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr E.hN.ne'
    have hv_sum : (N : ℂ) * vbar = ∑ i : Fin N, v i := by
      dsimp only [vbar, v]; field_simp [hNne]
    dsimp only [q]; rw [hsum_r, hswap, ← hv_sum]; field_simp [hNne]; ring
  have hcol_err :
      ‖m ^ 2 * ((N : ℂ)⁻¹ * ∑ j : Fin N, (((∑ i : Fin N, E.s i j) - 1 : ℝ) : ℂ) * v j)‖ ≤
      (c₃ / N) * (‖vbar‖ + U) := by
    have hc₃ := E.hc₃
    have hcol (j : Fin N) : |∑ i : Fin N, E.s i j - 1| ≤ c₃ / N := by
      simpa only [E.hs_symm] using E.hs_row j
    rw [norm_mul, norm_pow, norm_mul, norm_inv, Complex.norm_natCast]
    calc ‖m‖ ^ 2 * ((N : ℝ)⁻¹ * ‖∑ j : Fin N, (((∑ i : Fin N, E.s i j) - 1 : ℝ) : ℂ) * v j‖)
        ≤ 1 ^ 2 * ((N : ℝ)⁻¹ * ∑ _j : Fin N, ((c₃ / N) * (‖vbar‖ + U))) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hm1 2) (mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (hcol j) (hv_le j) (norm_nonneg _) (by positivity)))
            (by positivity)) (by positivity) (by norm_num)
      _ = (c₃ / N) * (‖vbar‖ + U) := by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']
  let R_all : ℝ :=
    28 * B_op * (‖vbar‖ + U) + (2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U + 24 * ε_R
  have hq_all : ‖q‖ ≤ R_all + (c₃ / N) * (‖vbar‖ + U) := by
    rw [hq_eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ hcol_err)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, r' i‖
        ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, R_all := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hr'_all i)) (by positivity)
      _ = R_all := by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']
  have hw_avg : (N : ℂ)⁻¹ * ∑ j : Fin N, w j = 0 := by
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr E.hN.ne'
    have hv_sum : (N : ℂ) * vbar = ∑ i : Fin N, v i := by
      dsimp only [vbar, v]; field_simp [hNne]
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hv_sum, sub_self, mul_zero]
  have hw_res (k : Fin N) :
      ‖w k - m ^ 2 * ∑ j : Fin N, (E.s k j : ℂ) * w j‖ ≤
        2 * R_all + (c₃ / N) * (‖vbar‖ + U) + (c₃ / N) * ‖vbar‖ := by
    have hid : w k - m ^ 2 * ∑ j : Fin N, (E.s k j : ℂ) * w j =
        r' k - q + m ^ 2 * (((∑ j : Fin N, E.s k j) - 1 : ℝ) : ℂ) * vbar := by
      have h1 : ∑ j : Fin N, (E.s k j : ℂ) * w j =
          (∑ j : Fin N, (E.s k j : ℂ) * v j) - (∑ j : Fin N, (E.s k j : ℂ)) * vbar := by
        simp only [w, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      dsimp only [r', q, w]; rw [h1, ← Complex.ofReal_sum]; push_cast; ring
    rw [hid]
    have hrow_vbar :
        ‖m ^ 2 * (((∑ j : Fin N, E.s k j) - 1 : ℝ) : ℂ) * vbar‖ ≤ (c₃ / N) * ‖vbar‖ := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc ‖m‖ ^ 2 * |∑ j : Fin N, E.s k j - 1| * ‖vbar‖
          ≤ 1 ^ 2 * (c₃ / N) * ‖vbar‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hm1 2) (E.hs_row k) (abs_nonneg _)
              (by norm_num)) (norm_nonneg _)
        _ = (c₃ / N) * ‖vbar‖ := by ring
    exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hr'_all k) hq_all)) hrow_vbar)).trans (by linarith)
  have hU_dob : U ≤ (8 / c₀) * (2 * R_all + (c₃ / N) * (‖vbar‖ + U) + (c₃ / N) * ‖vbar‖) :=
    Finset.sup'_le hneN _ fun k _ ↦ by
      have h1 := dobrushin_inf_sub_avg_le E hN_dob hm1 hw_res k
      rw [hw_avg, sub_zero, norm_zero, mul_zero, add_zero] at h1; exact h1
  have hU_le_tight : U ≤ (1 / 10000) * ‖vbar‖ + (768 / c₀) * ε_R := by
    have hvu_ap : ‖vbar‖ + U ≤ 3 * c₀ / 10000 := by linarith only [hvbar_ap, hU_ap]
    have hc3_nn : 0 ≤ c₃ / N := div_nonneg E.hc₃ hNpos.le
    have hB_nn : 0 ≤ B_op := norm_nonneg _
    have hcoeff_v : (8 / c₀) * (56 * B_op + 6 * (c₃ / N)) ≤ 1 / 20000 := by
      have h1 : 56 * B_op + 6 * (c₃ / N) ≤ 62 * (c₀ / 10 ^ 7) := by linarith only [hB_lec, hc3_lec]
      calc (8 / c₀) * (56 * B_op + 6 * (c₃ / N))
          ≤ (8 / c₀) * (62 * (c₀ / 10 ^ 7)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 496 / 10 ^ 7 := by field_simp [hc₀_pos.ne']; ring
        _ ≤ 1 / 20000 := by norm_num
    have hcoeff_U : (8 / c₀) * (56 * B_op + (c₃ / N) + 6 * (‖vbar‖ + U)) ≤ 1 / 2 := by
      have h1 : 56 * B_op + (c₃ / N) + 6 * (‖vbar‖ + U) ≤
          57 * (c₀ / 10 ^ 7) + 18 * (c₀ / 10000) := by linarith only [hB_lec, hc3_lec, hvu_ap]
      calc (8 / c₀) * (56 * B_op + (c₃ / N) + 6 * (‖vbar‖ + U))
          ≤ (8 / c₀) * (57 * (c₀ / 10 ^ 7) + 18 * (c₀ / 10000)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 456 / 10 ^ 7 + 144 / 10000 := by field_simp [hc₀_pos.ne']; ring
        _ ≤ 1 / 2 := by norm_num
    have hexp : (8 / c₀) * (2 * R_all + (c₃ / N) * (‖vbar‖ + U) + (c₃ / N) * ‖vbar‖) =
        ((8 / c₀) * (56 * B_op + 6 * (c₃ / N))) * ‖vbar‖ +
        ((8 / c₀) * (56 * B_op + (c₃ / N) + 6 * (‖vbar‖ + U))) * U + (384 / c₀) * ε_R := by
      dsimp only [R_all]; ring
    have h1 := mul_le_mul_of_nonneg_right hcoeff_v (norm_nonneg vbar)
    have h2 := mul_le_mul_of_nonneg_right hcoeff_U hU_nn
    have h384 : 2 * ((384 / c₀) * ε_R) = (768 / c₀) * ε_R := by ring
    rw [hexp] at hU_dob; linarith only [hU_dob, h1, h2, h384]
  have hq_sharp : ‖q‖ ≤ (3 * c₃ / N) + 3 * (‖vbar‖ + U) * U + 24 * ε_R +
      56 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) := by
    rw [hq_eq]
    have hsum_split : ∑ i : Fin N, ‖r' i‖ ≤
        (N : ℝ) * ((2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U + 24 * ε_R) +
        ((blockVerts E.T).card : ℝ) * 4 := by
      have hpt (i : Fin N) : ‖r' i‖ ≤
          ((2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U + 24 * ε_R) +
          if i ∈ blockVerts E.T then (4 : ℝ) else 0 := by
        split_ifs with hi
        · have hvu_le1 : ‖vbar‖ + U ≤ 1 := by linarith only [hvbar_ap, hU_ap, hc₀_le]
          have h28 : 28 * B_op * (‖vbar‖ + U) ≤ 4 := by
            have := mul_le_mul_of_nonneg_left hvu_le1 (show 0 ≤ 28 * B_op by positivity)
            linarith only [this, hB_le8]
          linarith only [hr'_all i, h28]
        · rw [add_zero]; exact hr'_good hi
      calc ∑ i : Fin N, ‖r' i‖
          ≤ ∑ i : Fin N, (((2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U + 24 * ε_R) +
              if i ∈ blockVerts E.T then (4 : ℝ) else 0) := Finset.sum_le_sum fun i _ ↦ hpt i
        _ = (N : ℝ) * ((2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U + 24 * ε_R) +
            ((blockVerts E.T).card : ℝ) * 4 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hbv : ((blockVerts E.T).card : ℝ) * 4 / (N : ℝ) ≤
        56 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) := by
      have hcard := card_blockVerts_le E.hN E.hε E.hT
      calc ((blockVerts E.T).card : ℝ) * 4 / (N : ℝ)
          ≤ (14 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8)) * 4 / (N : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by norm_num)) hNpos.le
        _ = 56 * ((N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) / (N : ℝ)) := by ring
        _ = 56 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNpos]
            congr 2; ring
    have havg_r : (N : ℝ)⁻¹ * ‖∑ i : Fin N, r' i‖ ≤
        (2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U + 24 * ε_R +
          56 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) := by
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, r' i‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖r' i‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ((2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U + 24 * ε_R) +
              ((blockVerts E.T).card : ℝ) * 4) :=
            mul_le_mul_of_nonneg_left hsum_split (by positivity)
        _ = ((2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U + 24 * ε_R) +
              ((blockVerts E.T).card : ℝ) * 4 / (N : ℝ) := by
            field_simp [hNpos.ne']
        _ ≤ _ := add_le_add le_rfl hbv
    have h1 : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, r' i‖ = (N : ℝ)⁻¹ * ‖∑ i : Fin N, r' i‖ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hvu_le1 : ‖vbar‖ + U ≤ 1 := by linarith only [hvbar_ap, hU_ap, hc₀_le]
    have hvbar_le1 : ‖vbar‖ ≤ 1 := by linarith only [hvbar_ap, hc₀_le]
    have hc3_nn : 0 ≤ c₃ / N := div_nonneg E.hc₃ hNpos.le
    have h2c : (2 * c₃ / N) * ‖vbar‖ ≤ 2 * (c₃ / N) := by
      rw [show (2 * c₃ / N) * ‖vbar‖ = (2 * (c₃ / N)) * ‖vbar‖ by ring]
      exact (mul_le_mul_of_nonneg_left hvbar_le1 (by positivity)).trans_eq (mul_one _)
    have h1c : (c₃ / N) * (‖vbar‖ + U) ≤ c₃ / N :=
      (mul_le_mul_of_nonneg_left hvu_le1 hc3_nn).trans_eq (mul_one _)
    have h3c : 2 * (c₃ / N) + (c₃ / N) = 3 * c₃ / N := by ring
    exact (norm_add_le _ _).trans (by rw [h1]; linarith only [havg_r, hcol_err, h2c, h1c, h3c])
  exact ⟨U, hU_nn, hU_le, hU_le_tight, hq_sharp, hblk_exp⟩

/-- Second half of Zone 1 core: turns the Dobrushin + averaged residual bounds from
`zone1_dobrushin_core` into the quadratic inequality for `vbar` and the entrywise bound. -/
private lemma zone1_step_core {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hB_op : ‖E.blockTotal g‖ ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 8))
    (hc3N : c₃ / N ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 100))
    (hN_dob : 4 * (c₃ + min c₁ (1 / 2)) ≤ min c₁ (1 / 2) * N)
    {z : ℂ} (hre : 3 / 2 ≤ z.re) (hre16 : z.re ≤ 16) (hz : 0 < z.im) (hz2 : z.im ≤ 2)
    {ε_R ε_O : ℝ} (hεR_nn : 0 ≤ ε_R) (hεR_le1 : ε_R ≤ 1) (hεO_nn : 0 ≤ ε_O)
    (hΛ_ap : ∀ a b : Fin N,
      ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ min c₁ (1 / 2) / 10000)
    (hschur_all : ∀ i : Fin N,
      let C := comp E.T i
      let GC := (E.res g z).submatrix (Subtype.val : {x // x ∈ C} → Fin N)
        (Subtype.val : {x // x ∈ C} → Fin N)
      let MC := (blockResolvent (E.blockTotal g) z).submatrix
        (Subtype.val : {x // x ∈ C} → Fin N) (Subtype.val : {x // x ∈ C} → Fin N)
      (∀ a b : {x // x ∈ C},
        ‖(GC⁻¹ - MC⁻¹) a b +
          (if a = b then ∑ k : Fin N, (E.s a.1 k : ℂ) *
            (E.res g z k k - blockResolvent (E.blockTotal g) z k k) else 0)‖ ≤ ε_R) ∧
      (∀ (a : {x // x ∈ C}) (j : {j // j ∉ C}), ‖E.res g z a.1 j.1‖ ≤ ε_O)) :
    let c₀ := min c₁ (1 / 2)
    let M := blockResolvent (E.blockTotal g) z
    let vbar : ℂ := (N : ℂ)⁻¹ * ∑ k : Fin N, (E.res g z k k - M k k)
    let B_err : ℝ :=
      19 * ((24 + 2500 * (3 * 768 / c₀) ^ 2 + 6 * (768 / c₀) ^ 2) * ε_R +
        3 * c₃ / N + 56 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8))
    ‖vbar * (vbar + semicircleStabilityDenom 0 1 z)‖ ≤ (1 / 100) * ‖vbar‖ ^ 2 + B_err ∧
      ∀ a b : Fin N, ‖E.res g z a b - M a b‖ ≤ 2 * ‖vbar‖ + (768 / c₀ + 24) * ε_R + ε_O := by
  intro c₀ M vbar B_err
  have hzre_pos : 0 < z.re := by linarith
  have hc₀_pos : 0 < c₀ := lt_min E.hc₁ (by norm_num)
  have hc₀_le : c₀ ≤ 1 / 2 := min_le_right _ _
  have hB_le8 : ‖E.blockTotal g‖ ≤ 1 / 8 := hB_op.trans (min_le_right _ _)
  have hB_lec : ‖E.blockTotal g‖ ≤ c₀ / 10 ^ 7 := hB_op.trans (min_le_left _ _)
  have hc3_le100 : c₃ / N ≤ 1 / 100 := hc3N.trans (min_le_right _ _)
  have heq_rel := equivalence_twoStepAdj_of_goodGraph E.hT
  set B_op := ‖E.blockTotal g‖
  set m := resolventTransform (semicircleReal 0 1) z
  have hm1 : ‖m‖ ≤ 1 := (edge_norm_resolventTransform_semicircleReal_lt_one hz).le
  obtain ⟨U, hU_nn, hU_le, hU_le_tight, hq_sharp, hblk_exp⟩ :=
    zone1_dobrushin_core E hB_op hc3N hN_dob hz hεR_nn hΛ_ap fun i ↦ (hschur_all i).1
  let v (k : Fin N) : ℂ := E.res g z k k - M k k
  have hv_le (k : Fin N) : ‖v k‖ ≤ ‖vbar‖ + U := by
    have h1 : v k = vbar + (v k - vbar) := by ring
    rw [h1]; exact (norm_add_le _ _).trans (add_le_add le_rfl (hU_le k))
  have hM_sub_op : ‖M - m • 1‖ ≤ (4 / 3) * B_op :=
    l2_opNorm_blockResolvent_sub_le (E.isHermitian_blockTotal g) (by linarith) hz
  have hM_pt_sub (a b : Fin N) : ‖M a b - (if a = b then m else 0)‖ ≤ 2 * B_op := by
    have h1 := (Matrix.norm_apply_le_l2_opNorm (M - m • 1) a b).trans hM_sub_op
    have heq : (M - m • 1) a b = M a b - if a = b then m else 0 := by
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    rw [heq] at h1; linarith [norm_nonneg (E.blockTotal g)]
  have hM_pt (a b : Fin N) : ‖M a b‖ ≤ 4 / 3 := by
    have h1 := hM_pt_sub a b
    have h2 : ‖if a = b then m else 0‖ ≤ 1 := by split_ifs <;> simp [hm1]
    have htri := norm_add_le (M a b - if a = b then m else 0) (if a = b then m else 0)
    rw [sub_add_cancel] at htri; linarith
  have hG_pt (a b : Fin N) : ‖E.res g z a b‖ ≤ 2 := by
    have htri := norm_add_le (E.res g z a b - M a b) (M a b)
    rw [sub_add_cancel] at htri; linarith [hΛ_ap a b, hM_pt a b]
  have hd_norm (a : Fin N) : ‖∑ k : Fin N, (E.s a k : ℂ) * v k‖ ≤ 2 * (‖vbar‖ + U) := by
    have hsum_s : ∑ j : Fin N, E.s a j ≤ 2 := by linarith [(le_abs_self _).trans (E.hs_row a)]
    calc ‖∑ k : Fin N, (E.s a k : ℂ) * v k‖
        ≤ ∑ k : Fin N, E.s a k * (‖vbar‖ + U) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (E.hs_nonneg _ _)]
            exact mul_le_mul_of_nonneg_left (hv_le k) (E.hs_nonneg _ _))
      _ = (∑ k : Fin N, E.s a k) * (‖vbar‖ + U) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (‖vbar‖ + U) := mul_le_mul_of_nonneg_right hsum_s (by positivity)
  have hquad :
      ‖vbar * (vbar + semicircleStabilityDenom 0 1 z)‖ ≤ (1 / 100) * ‖vbar‖ ^ 2 + B_err := by
    set q : ℂ := vbar - m ^ 2 * vbar - m * vbar ^ 2
    have hq_sc := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at hq_sc
    simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hq_sc
    have hq_fac : q = -m * (vbar * (vbar + semicircleStabilityDenom 0 1 z)) := by
      rw [semicircleStabilityDenom_def]
      simp only [NNReal.coe_one, ofReal_one, mul_one, ofReal_zero, sub_zero]
      dsimp only [q]; linear_combination vbar * hq_sc
    have hm_low : (1 : ℝ) ≤ 19 * ‖m‖ := by
      have hmz : m * (m + z) = -1 := by linear_combination hq_sc
      have hz_le : ‖z‖ ≤ z.re + z.im := by
        have h1 := Complex.norm_le_abs_re_add_abs_im z
        rwa [abs_of_pos hzre_pos, abs_of_pos hz] at h1
      have hmz_le : ‖m + z‖ ≤ 19 :=
        (norm_add_le _ _).trans (by linarith only [hm1, hz_le, hre16, hz2])
      have h1 : (1 : ℝ) = ‖m * (m + z)‖ := by rw [hmz, norm_neg, norm_one]
      rw [norm_mul] at h1; nlinarith only [h1, hmz_le, norm_nonneg m]
    have hmul_q : ‖vbar * (vbar + semicircleStabilityDenom 0 1 z)‖ ≤ 19 * ‖q‖ := by
      have h1 : ‖q‖ = ‖m‖ * ‖vbar * (vbar + semicircleStabilityDenom 0 1 z)‖ := by
        rw [hq_fac, norm_mul, norm_neg]
      nlinarith only [h1, hm_low, norm_nonneg (vbar * (vbar + semicircleStabilityDenom 0 1 z))]
    have hU_sq : 3 * (‖vbar‖ + U) * U ≤
        (5 / 10000) * ‖vbar‖ ^ 2 + (2500 * (3 * 768 / c₀) ^ 2 + 6 * (768 / c₀) ^ 2) * ε_R := by
      set α := (768 / c₀) * ε_R
      have hα_nn : 0 ≤ α := by positivity
      have h1 : 3 * ‖vbar‖ * U ≤ (3 / 10000) * ‖vbar‖ ^ 2 + 3 * ‖vbar‖ * α := by
        nlinarith only [hU_le_tight, norm_nonneg vbar]
      have h_amgm : 3 * ‖vbar‖ * α ≤ (1 / 10000) * ‖vbar‖ ^ 2 + 2500 * (3 * α) ^ 2 := by
        nlinarith only [sq_nonneg (‖vbar‖ / 100 - 150 * α)]
      have h2 : 3 * U ^ 2 ≤ 6 * ((1 / 10000) * ‖vbar‖) ^ 2 + 6 * α ^ 2 := by
        have hsq : U ^ 2 ≤ ((1 / 10000) * ‖vbar‖ + α) ^ 2 :=
          pow_le_pow_left₀ hU_nn hU_le_tight 2
        nlinarith only [hsq, sq_nonneg ((1 / 10000) * ‖vbar‖ - α)]
      have hε2 : ε_R ^ 2 ≤ ε_R := by nlinarith only [hεR_nn, hεR_le1]
      have hα2 : 2500 * (3 * α) ^ 2 + 6 * α ^ 2 ≤
          (2500 * (3 * 768 / c₀) ^ 2 + 6 * (768 / c₀) ^ 2) * ε_R := by
        have heq : 2500 * (3 * α) ^ 2 + 6 * α ^ 2 =
            (2500 * (3 * 768 / c₀) ^ 2 + 6 * (768 / c₀) ^ 2) * ε_R ^ 2 := by
          dsimp only [α]; ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hε2 (by positivity)
      nlinarith only [h1, h_amgm, h2, hα2, sq_nonneg ‖vbar‖]
    refine hmul_q.trans ?_
    dsimp only [B_err]; linarith only [hq_sharp, hU_sq, sq_nonneg ‖vbar‖]
  refine ⟨hquad, fun a b ↦ ?_⟩
  let C := comp E.T a
  have haC : a ∈ C := by
    change a ∈ comp E.T a; rw [comp_def, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, heq_rel.refl a⟩
  by_cases hab : a = b
  · subst hab
    have h768 : (768 / c₀ + 24) * ε_R = (768 / c₀) * ε_R + 24 * ε_R := by ring
    calc ‖E.res g z a a - M a a‖ = ‖v a‖ := rfl
      _ ≤ ‖vbar‖ + U := hv_le a
      _ ≤ 2 * ‖vbar‖ + (768 / c₀ + 24) * ε_R + ε_O := by
          linarith only [norm_nonneg vbar, hU_le_tight, hεR_nn, hεO_nn, h768]
  · by_cases hbC : b ∈ C
    · have h1 := hblk_exp a ⟨a, haC⟩ ⟨b, hbC⟩
      have hsum_le : ‖∑ c : {x // x ∈ C}, M a c.1 * (∑ k : Fin N, (E.s c.1 k : ℂ) * v k) *
          E.res g z c.1 b‖ ≤ (‖vbar‖ + U) / 2 := by
        have hterm (c : {x // x ∈ C}) :
            ‖M a c.1 * (∑ k : Fin N, (E.s c.1 k : ℂ) * v k) * E.res g z c.1 b‖ ≤
              (‖vbar‖ + U) / 6 := by
          rw [norm_mul, norm_mul]
          by_cases hca : a = c.1
          · rw [← hca]
            have hGab : ‖E.res g z a b‖ ≤ 2 * B_op + c₀ / 10000 := by
              have hMab : ‖M a b‖ ≤ 2 * B_op := by simpa [hab] using hM_pt_sub a b
              have htri := norm_add_le (E.res g z a b - M a b) (M a b)
              rw [sub_add_cancel] at htri; linarith only [htri, hMab, hΛ_ap a b]
            have hfac : (4 / 3 : ℝ) * 2 * (2 * B_op + c₀ / 10000) ≤ 1 / 6 := by
              linarith only [hB_lec, hc₀_le]
            calc ‖M a a‖ * ‖∑ k : Fin N, (E.s a k : ℂ) * v k‖ * ‖E.res g z a b‖
                ≤ (4 / 3) * (2 * (‖vbar‖ + U)) * (2 * B_op + c₀ / 10000) :=
                  mul_le_mul (mul_le_mul (hM_pt a a) (hd_norm a) (norm_nonneg _) (by positivity))
                    hGab (norm_nonneg _) (by positivity)
              _ = ((4 / 3) * 2 * (2 * B_op + c₀ / 10000)) * (‖vbar‖ + U) := by ring
              _ ≤ (1 / 6) * (‖vbar‖ + U) := mul_le_mul_of_nonneg_right hfac (by positivity)
              _ = (‖vbar‖ + U) / 6 := by ring
          · have hMac : ‖M a c.1‖ ≤ 2 * B_op := by simpa [hca] using hM_pt_sub a c.1
            have hfac : 2 * B_op * 2 * 2 ≤ 1 / 6 := by linarith only [hB_lec, hc₀_le]
            calc ‖M a c.1‖ * ‖∑ k : Fin N, (E.s c.1 k : ℂ) * v k‖ * ‖E.res g z c.1 b‖
                ≤ (2 * B_op) * (2 * (‖vbar‖ + U)) * 2 :=
                  mul_le_mul (mul_le_mul hMac (hd_norm c.1) (norm_nonneg _) (by positivity))
                    (hG_pt c.1 b) (norm_nonneg _) (by positivity)
              _ = (2 * B_op * 2 * 2) * (‖vbar‖ + U) := by ring
              _ ≤ (1 / 6) * (‖vbar‖ + U) := mul_le_mul_of_nonneg_right hfac (by positivity)
              _ = (‖vbar‖ + U) / 6 := by ring
        have hcardC : (Fintype.card {x // x ∈ C} : ℝ) ≤ 3 := by
          rw [Fintype.card_coe]; exact_mod_cast card_comp_le_three_of_goodGraph E.hT a
        calc ‖∑ c : {x // x ∈ C}, M a c.1 * (∑ k : Fin N, (E.s c.1 k : ℂ) * v k) * E.res g z c.1 b‖
            ≤ ∑ _c : {x // x ∈ C}, ((‖vbar‖ + U) / 6) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ hterm c)
          _ = (Fintype.card {x // x ∈ C} : ℝ) * ((‖vbar‖ + U) / 6) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 3 * ((‖vbar‖ + U) / 6) := mul_le_mul_of_nonneg_right hcardC (by positivity)
          _ = (‖vbar‖ + U) / 2 := by ring
      have htri := norm_add_le ((E.res g z a b - M a b) -
          ∑ c : {x // x ∈ C}, M a c.1 * (∑ k : Fin N, (E.s c.1 k : ℂ) * v k) * E.res g z c.1 b)
          (∑ c : {x // x ∈ C}, M a c.1 * (∑ k : Fin N, (E.s c.1 k : ℂ) * v k) * E.res g z c.1 b)
      rw [sub_add_cancel] at htri
      have h768 : (768 / c₀ + 24) * ε_R = (768 / c₀) * ε_R + 24 * ε_R := by ring
      linarith only [norm_nonneg vbar, hU_le_tight, htri, h1, hsum_le, hεR_nn, hεO_nn, h768,
        show (0 : ℝ) ≤ (768 / c₀) * ε_R by positivity]
    · have hoff := (hschur_all a).2
      have hMab : M a b = 0 := blockResolvent_apply_eq_zero_of_not_rel heq_rel
        (E.isHermitian_blockTotal g) (fun x y hxy ↦ E.blockTotal_eq_zero_of_not_twoStepAdj g hxy)
        hz fun h ↦ hbC (by
          change b ∈ comp E.T a; rw [comp_def, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩)
      rw [hMab, sub_zero]
      exact (hoff ⟨a, haC⟩ ⟨b, hbC⟩).trans (by
        have hpos : 0 ≤ 2 * ‖vbar‖ + (768 / c₀ + 24) * ε_R := by positivity
        linarith only [hpos])

/-- Zone 1 self-improving step (`3 / 2 ≤ z.re ≤ 16`, `0 < z.im ≤ 2`): via Dobrushin stability on
the centered diagonal fluctuations `w_k = (G_{kk} - M_{kk}) - vbar`, establishes the quadratic
self-consistent inequality for `vbar` and entrywise bound in terms of `‖vbar‖`, `ε_R`, `ε_O`. -/
theorem zone1_step_deterministic {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hg_supp : g ∈ supportEvent E) (hg_row : g ∈ RowL2Bdd E)
    (hB_op : ‖E.blockTotal g‖ ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 8))
    (hc3N : c₃ / N ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 100))
    (hN_dob : 4 * (c₃ + min c₁ (1 / 2)) ≤ min c₁ (1 / 2) * N)
    {z : ℂ} (hre : 3 / 2 ≤ z.re) (hre16 : z.re ≤ 16) (hz : 0 < z.im) (hz2 : z.im ≤ 2)
    {τ_L τ_Q τ_D : ℝ} (hL_nn : 0 ≤ τ_L) (hD_nn : 0 ≤ τ_D)
    (hg_ldi : g ∈ PointGoodLdi E z τ_L τ_Q τ_D)
    (hclose : ∀ a b : Fin N,
      z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ 1 / 50)
    (hΛ_ap : ∀ a b : Fin N,
      ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ min c₁ (1 / 2) / 10000)
    (hεR_le1 :
      (C_M + Real.sqrt C_M) / N + 2 * (N : ℝ) ^ (-stage2DiagExp ε) +
      c₃ / N + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) *
        (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) +
      12 * c₂ / (N * z.re) + 360 * c₂ / (N * z.im) +
      8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re +
      τ_D + τ_Q +
      2 * Real.sqrt (2 * C_v + 1) * Real.sqrt (C_M * (4 / z.re) / (N * z.im)) +
      (C_M / N) * Real.sqrt ((4 / z.re) / (N * z.im)) ≤ 1) :
    let c₀ := min c₁ (1 / 2)
    let M := blockResolvent (E.blockTotal g) z
    let vbar : ℂ := (N : ℂ)⁻¹ * ∑ k : Fin N, (E.res g z k k - M k k)
    let ε_R : ℝ :=
      (C_M + Real.sqrt C_M) / N + 2 * (N : ℝ) ^ (-stage2DiagExp ε) +
      c₃ / N + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) *
        (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) +
      12 * c₂ / (N * z.re) + 360 * c₂ / (N * z.im) +
      8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re +
      τ_D + τ_Q +
      2 * Real.sqrt (2 * C_v + 1) * Real.sqrt (C_M * (4 / z.re) / (N * z.im)) +
      (C_M / N) * Real.sqrt ((4 / z.re) / (N * z.im))
    let ε_O : ℝ :=
      (12 / z.re) * (τ_L + Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im)))
    let B_err : ℝ :=
      19 * ((24 + 2500 * (3 * 768 / c₀) ^ 2 + 6 * (768 / c₀) ^ 2) * ε_R +
        3 * c₃ / N + 56 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8))
    ‖vbar * (vbar + semicircleStabilityDenom 0 1 z)‖ ≤ (1 / 100) * ‖vbar‖ ^ 2 + B_err ∧
      ∀ a b : Fin N, ‖E.res g z a b - M a b‖ ≤ 2 * ‖vbar‖ + (768 / c₀ + 24) * ε_R + ε_O := by
  have hB_le8 : ‖E.blockTotal g‖ ≤ 1 / 8 := hB_op.trans (min_le_right _ _)
  have hschur_all := fun i : Fin N ↦
    block_schur_residual_le E hg_supp hg_row hB_le8 hre hz hz2 hD_nn hg_ldi hclose i
  have h0_mem : (⟨0, E.hN⟩ : Fin N) ∈ comp E.T ⟨0, E.hN⟩ := by
    rw [comp_def, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (equivalence_twoStepAdj_of_goodGraph E.hT).refl _⟩
  have hεR_nn := (norm_nonneg _).trans
    ((hschur_all ⟨0, E.hN⟩).1 ⟨⟨0, E.hN⟩, h0_mem⟩ ⟨⟨0, E.hN⟩, h0_mem⟩)
  have hεO_nn : 0 ≤ (12 / z.re) * (τ_L + Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im))) :=
    mul_nonneg (by positivity) (add_nonneg hL_nn (Real.sqrt_nonneg _))
  exact zone1_step_core E hB_op hc3N hN_dob hre hre16 hz hz2 hεR_nn hεR_le1 hεO_nn hΛ_ap hschur_all

end

end ProbabilityTheory
