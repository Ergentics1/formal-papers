module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Circular Convolutions, Swish Activation, Layer Normalization, and Channel Attention

This module develops smooth discrete-sequence neural-network operators acting on real sequence
tensors `Matrix (Fin T) (Fin C) ℝ` equipped with the Frobenius inner product and norm
(`open scoped Matrix.Norms.Frobenius`):

1. **Shape isometries, circular padding, and strided 1D circular convolution**:
   Frobenius identification `matrixFrobeniusEquiv`, channel-major reshape isometry
   `reshapeChannels`, row-major flattening isometry `flattenSeq`, asymmetric padding widths
   `leftPadWidth` / `rightPadWidth`, strided output length `convOutLen`, modular wrap-around
   index `circularIndex`, circular padding `circularPad`, cyclic angular shift `circShiftSeq`,
   kernel structure `ConvKernel`, raw strided convolution `conv1DRaw`, activated circular
   convolution `circularConv1D`, and `1 × 1` bottleneck specialization `pointwiseConv1D`,
   together with index validity, periodic repetition, linearity, `C^k` smoothness, and
   stride-`1` cyclic shift equivariance.
2. **Swish / SiLU activation**:
   `swish z = z * Real.sigmoid z`, algebraic symmetry `swish z - swish (-z) = z`, sign and
   magnitude bounds, derivative formula and `C^k` smoothness, sharp global lower bound
   `-Real.exp (-1) ≤ swish z` (and `-1 / 2 ≤ swish z`), strict monotonicity on `[0, ∞)` paired
   with non-monotonicity `swish (-2) < swish (-4)`, and asymptotic limits at `-∞` and `+∞`.
3. **Layer normalization, global average pooling, Squeeze-and-Excitation channel attention, and
   norm clipping**:
   `seqSampleMean`, `seqSampleVar`, `layerNormVec`, `layerNormSeq`, `globalAvgPool`,
   `ChannelAttentionBlock`, `attentionMix`, `attentionNorm`, `attentionPool`,
   `channelAttentionWeights`, `applyAttention`, and `clipNorm`, together with `C^k` smoothness
   (`ε > 0`), shift-invariance of layer normalization under constant offsets, zero-mean and strict
   Euclidean energy bound `‖layerNormVec ε 1 0 x‖ ^ 2 < d`, shift equivariance/invariance of
   channel attention, and norm-clipping contraction bounds.
4. **Concrete finite witnesses**:
   non-vacuity and sharpness witnesses `exists_circularConv1D_shift_witness_fin4x2`,
   `swish_neg_two_lt_swish_neg_four`, and `clipNorm_real_witness`.

## Main declarations

- **Shape isometries and circular convolution**:
  `NeuralNetwork.matrixFrobeniusEquiv`, `NeuralNetwork.reshapeChannels`,
  `NeuralNetwork.flattenSeq`, `NeuralNetwork.leftPadWidth`, `NeuralNetwork.rightPadWidth`,
  `NeuralNetwork.convOutLen`, `NeuralNetwork.convOutLen_pos`, `NeuralNetwork.convWindow_lt`,
  `NeuralNetwork.leftPadWidth_add_rightPadWidth`, `NeuralNetwork.circularIndex`,
  `NeuralNetwork.circularPad`, `NeuralNetwork.circularPad_one`,
  `NeuralNetwork.circularPad_periodic`, `NeuralNetwork.circularPad_linear`,
  `NeuralNetwork.continuous_circularPad`, `NeuralNetwork.contDiff_circularPad`,
  `NeuralNetwork.circShiftEquiv`, `NeuralNetwork.circShiftSeq`, `NeuralNetwork.ConvKernel`,
  `NeuralNetwork.conv1DRaw`, `NeuralNetwork.contDiff_conv1DRaw`,
  `NeuralNetwork.circularConv1D`, `NeuralNetwork.contDiff_circularConv1D`,
  `NeuralNetwork.pointwiseConv1D`, `NeuralNetwork.contDiff_pointwiseConv1D`,
  `NeuralNetwork.circularConv1D_one_one_eq_pointwiseConv1D`,
  `NeuralNetwork.circularConv1D_circShiftSeq`.
- **Swish activation**:
  `NeuralNetwork.swish`, `NeuralNetwork.swish_zero`, `NeuralNetwork.swish_sub_swish_neg`,
  `NeuralNetwork.abs_swish_le`, `NeuralNetwork.swish_pos_iff`, `NeuralNetwork.swish_neg_iff`,
  `NeuralNetwork.hasDerivAt_swish`, `NeuralNetwork.contDiff_swish`,
  `NeuralNetwork.neg_exp_neg_one_le_swish`, `NeuralNetwork.neg_half_le_swish`,
  `NeuralNetwork.strictMonoOn_swish_nonneg`, `NeuralNetwork.swish_neg_two_lt_swish_neg_four`,
  `NeuralNetwork.tendsto_swish_atBot`, `NeuralNetwork.tendsto_swish_sub_atTop`.
- **LayerNorm, GAP, SE channel attention, and norm clipping**:
  `NeuralNetwork.seqSampleMean`, `NeuralNetwork.seqSampleVar`, `NeuralNetwork.layerNormVec`,
  `NeuralNetwork.contDiff_layerNormVec`, `NeuralNetwork.layerNormVec_add_const`,
  `NeuralNetwork.sum_layerNormVec_standard`, `NeuralNetwork.norm_sq_layerNormVec_standard_lt`,
  `NeuralNetwork.layerNormSeq`, `NeuralNetwork.contDiff_layerNormSeq`,
  `NeuralNetwork.layerNormSeq_circShiftSeq`, `NeuralNetwork.globalAvgPool`,
  `NeuralNetwork.globalAvgPool_circShiftSeq`, `NeuralNetwork.ChannelAttentionBlock`,
  `NeuralNetwork.attentionMix`, `NeuralNetwork.attentionNorm`, `NeuralNetwork.attentionPool`,
  `NeuralNetwork.channelAttentionWeights`, `NeuralNetwork.applyAttention`,
  `NeuralNetwork.channelAttentionWeights_pos`, `NeuralNetwork.channelAttentionWeights_lt_one`,
  `NeuralNetwork.channelAttentionWeights_circShiftSeq`, `NeuralNetwork.contDiff_applyAttention`,
  `NeuralNetwork.applyAttention_circShiftSeq`, `NeuralNetwork.clipNorm`,
  `NeuralNetwork.norm_clipNorm_le`, `NeuralNetwork.clipNorm_eq_self`.
- **Concrete witnesses**:
  `NeuralNetwork.exists_circularConv1D_shift_witness_fin4x2`,
  `NeuralNetwork.clipNorm_real_witness`.
-/

@[expose] public section

namespace NeuralNetwork

open scoped Matrix.Norms.Frobenius

/-! ### Shape Isometries, Circular Padding, and Strided Circular Convolution -/

section ShapeIsometries

/-- Linear isometric equivalence identifying `Matrix (Fin T) (Fin C) ℝ` (with the Frobenius
inner product and norm) with `EuclideanSpace ℝ (Fin T × Fin C)`. -/
noncomputable def matrixFrobeniusEquiv (T C : ℕ) :
    Matrix (Fin T) (Fin C) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin T × Fin C) where
  toFun X := WithLp.toLp 2 (fun p : Fin T × Fin C ↦ X p.1 p.2)
  invFun v := Matrix.of fun i j ↦ v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' X := by
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]
    rw [Fintype.sum_prod_type]
    rfl

lemma matrixFrobeniusEquiv_def (T C : ℕ) (X : Matrix (Fin T) (Fin C) ℝ) :
    matrixFrobeniusEquiv T C X = WithLp.toLp 2 (fun p : Fin T × Fin C ↦ X p.1 p.2) := rfl

@[simp, grind =]
lemma matrixFrobeniusEquiv_apply (T C : ℕ) (X : Matrix (Fin T) (Fin C) ℝ) (p : Fin T × Fin C) :
    matrixFrobeniusEquiv T C X p = X p.1 p.2 := rfl

@[simp, grind =]
lemma matrixFrobeniusEquiv_symm_apply (T C : ℕ) (v : EuclideanSpace ℝ (Fin T × Fin C))
    (i : Fin T) (j : Fin C) :
    (matrixFrobeniusEquiv T C).symm v i j = v (i, j) := rfl

private theorem contDiff_matrix_apply {T C : ℕ} {k : WithTop ℕ∞} (i : Fin T) (j : Fin C) :
    ContDiff ℝ k (fun X : Matrix (Fin T) (Fin C) ℝ ↦ X i j) := by
  have hfun : (fun X : Matrix (Fin T) (Fin C) ℝ ↦ X i j) =
      (fun v : EuclideanSpace ℝ (Fin T × Fin C) ↦ v (i, j)) ∘
        (matrixFrobeniusEquiv T C).toContinuousLinearEquiv := rfl
  rw [hfun]
  exact (contDiff_piLp_apply 2 (i := (i, j))).comp
    (matrixFrobeniusEquiv T C).toContinuousLinearEquiv.contDiff

private theorem contDiff_matrix {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T C : ℕ} {k : WithTop ℕ∞} {f : H → Matrix (Fin T) (Fin C) ℝ}
    (hf : ∀ i j, ContDiff ℝ k fun x ↦ f x i j) :
    ContDiff ℝ k f := by
  have hfun : f = (matrixFrobeniusEquiv T C).symm.toContinuousLinearEquiv ∘
      (fun x ↦ WithLp.toLp 2 (fun p : Fin T × Fin C ↦ f x p.1 p.2)) := by
    ext x i j
    simp
  rw [hfun]
  exact (matrixFrobeniusEquiv T C).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_piLp' 2 fun p ↦ hf p.1 p.2)

/-- Channel-major reshape linear isometry
`EuclideanSpace ℝ (Fin (C * T)) ≃ₗᵢ[ℝ] Matrix (Fin T) (Fin C) ℝ`,
reindexing `(c, i) ↦ finProdFinEquiv (c, i)` (with value `c * T + i`) to `(i, c)`. -/
noncomputable def reshapeChannels (C T : ℕ) :
    EuclideanSpace ℝ (Fin (C * T)) ≃ₗᵢ[ℝ] Matrix (Fin T) (Fin C) ℝ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      ((Equiv.prodComm (Fin T) (Fin C)).trans finProdFinEquiv).symm).trans
    (matrixFrobeniusEquiv T C).symm

@[simp, grind =]
lemma reshapeChannels_apply (C T : ℕ) (x : EuclideanSpace ℝ (Fin (C * T)))
    (i : Fin T) (c : Fin C) :
    reshapeChannels C T x i c = x (finProdFinEquiv (c, i)) := by
  simp [reshapeChannels, Equiv.piCongrLeft']

@[simp, grind =]
lemma reshapeChannels_symm_apply (C T : ℕ) (X : Matrix (Fin T) (Fin C) ℝ)
    (k : Fin (C * T)) :
    (reshapeChannels C T).symm X k =
      X (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 := by
  simp [reshapeChannels, Equiv.piCongrLeft']

lemma reshapeChannels_apply_val (C T : ℕ) (x : EuclideanSpace ℝ (Fin (C * T)))
    (i : Fin T) (c : Fin C) (h : c.1 * T + i.1 < C * T) :
    reshapeChannels C T x i c = x ⟨c.1 * T + i.1, h⟩ := by
  rw [reshapeChannels_apply]
  exact congrArg (fun k ↦ x k)
    (Fin.ext (by simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]))

/-- Row-major flattening linear isometry
`Matrix (Fin T) (Fin C) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (T * C))`,
mapping `(i, c)` to `finProdFinEquiv (i, c)` (with value `i * C + c`). -/
noncomputable def flattenSeq (T C : ℕ) :
    Matrix (Fin T) (Fin C) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (T * C)) :=
  (matrixFrobeniusEquiv T C).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv)

@[simp, grind =]
lemma flattenSeq_apply (T C : ℕ) (X : Matrix (Fin T) (Fin C) ℝ) (k : Fin (T * C)) :
    flattenSeq T C X k =
      X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp [flattenSeq, Equiv.piCongrLeft']

@[grind =]
lemma flattenSeq_apply_finProdFinEquiv (T C : ℕ) (X : Matrix (Fin T) (Fin C) ℝ)
    (i : Fin T) (c : Fin C) :
    flattenSeq T C X (finProdFinEquiv (i, c)) = X i c := by
  simp

@[simp, grind =]
lemma flattenSeq_symm_apply (T C : ℕ) (v : EuclideanSpace ℝ (Fin (T * C)))
    (i : Fin T) (c : Fin C) :
    (flattenSeq T C).symm v i c = v (finProdFinEquiv (i, c)) := by
  simp [flattenSeq, Equiv.piCongrLeft']

end ShapeIsometries

section PaddingAndConv

/-- Asymmetric left circular padding width `⌊(K - 1) / 2⌋`. -/
def leftPadWidth (K : ℕ) : ℕ := (K - 1) / 2

lemma leftPadWidth_def (K : ℕ) : leftPadWidth K = (K - 1) / 2 := rfl

@[simp, grind =]
lemma leftPadWidth_one : leftPadWidth 1 = 0 := rfl

/-- Asymmetric right circular padding width `(K - 1) - leftPadWidth K`. -/
def rightPadWidth (K : ℕ) : ℕ := (K - 1) - leftPadWidth K

lemma rightPadWidth_def (K : ℕ) : rightPadWidth K = (K - 1) - leftPadWidth K := rfl

@[simp, grind =]
lemma rightPadWidth_one : rightPadWidth 1 = 0 := rfl

/-- Total padding identity: for `K > 0`, `leftPadWidth K + T + rightPadWidth K = T + K - 1`. -/
theorem leftPadWidth_add_rightPadWidth {K : ℕ} (hK : 0 < K) (T : ℕ) :
    leftPadWidth K + T + rightPadWidth K = T + K - 1 := by
  have hle : leftPadWidth K ≤ K - 1 := Nat.div_le_self _ 2
  rw [rightPadWidth_def]
  omega

/-- Output sequence length `⌈T / S⌉ = ⌊(T + S - 1) / S⌋` for strided 1D convolution. -/
def convOutLen (T S : ℕ) : ℕ := (T + S - 1) / S

lemma convOutLen_def (T S : ℕ) : convOutLen T S = (T + S - 1) / S := rfl

@[simp, grind =]
lemma convOutLen_one (T : ℕ) : convOutLen T 1 = T := by
  simp [convOutLen]

/-- For `T > 0` and `S > 0`, the strided output length `convOutLen T S` is strictly positive. -/
theorem convOutLen_pos {T S : ℕ} (hT : 0 < T) (hS : 0 < S) : 0 < convOutLen T S := by
  rw [convOutLen_def]
  exact Nat.div_pos (by omega) hS

/-- Sliding-window index validity: for `T, K, S > 0`, `i < convOutLen T S`, and `k < K`,
the padded sequence index `i * S + k` is strictly less than `T + K - 1`. -/
theorem convWindow_lt {T K S : ℕ} (hT : 0 < T) (hK : 0 < K) (hS : 0 < S)
    (i : Fin (convOutLen T S)) (k : Fin K) :
    i.1 * S + k.1 < T + K - 1 := by
  have hi : i.1 + 1 ≤ (T + S - 1) / S := i.2
  have hmul : (i.1 + 1) * S ≤ T + S - 1 := (Nat.le_div_iff_mul_le hS).mp hi
  have hS1 : (i.1 + 1) * S = i.1 * S + S := Nat.succ_mul i.1 S
  have hk : k.1 ≤ K - 1 := Nat.le_pred_of_lt k.2
  omega

/-- Modular wrap-around index `m mod T` in `Fin T` for `T > 0`. -/
def circularIndex {T : ℕ} (hT : 0 < T) (m : ℤ) : Fin T :=
  ⟨(m % (T : ℤ)).toNat, by
    have hpos : (0 : ℤ) < (T : ℤ) := Int.natCast_pos.mpr hT
    have hnonneg : 0 ≤ m % (T : ℤ) := Int.emod_nonneg m hpos.ne'
    have hlt : m % (T : ℤ) < (T : ℤ) := Int.emod_lt_of_pos m hpos
    omega⟩

@[simp]
lemma intCast_circularIndex {T : ℕ} (hT : 0 < T) (m : ℤ) :
    ((circularIndex hT m : ℕ) : ℤ) = m % (T : ℤ) := by
  have hpos : (0 : ℤ) < (T : ℤ) := Int.natCast_pos.mpr hT
  exact Int.toNat_of_nonneg (Int.emod_nonneg m hpos.ne')

lemma circularIndex_eq_iff {T : ℕ} (hT : 0 < T) (m n : ℤ) :
    circularIndex hT m = circularIndex hT n ↔ m % (T : ℤ) = n % (T : ℤ) := by
  simp only [Fin.ext_iff, ← Int.ofNat_inj, intCast_circularIndex]

@[simp]
lemma circularIndex_natCast {T : ℕ} (hT : 0 < T) (j : Fin T) :
    circularIndex hT (j : ℤ) = j := by
  ext
  rw [← Int.ofNat_inj, intCast_circularIndex]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg j.1) (Int.ofNat_lt.mpr j.2)

lemma circularIndex_add_nat {T : ℕ} (hT : 0 < T) (m : ℤ) :
    circularIndex hT (m + (T : ℤ)) = circularIndex hT m := by
  rw [circularIndex_eq_iff, Int.add_emod_right]

lemma circularIndex_emod_sub {T : ℕ} (hT : 0 < T) (m n : ℤ) :
    circularIndex hT (m % (T : ℤ) - n) = circularIndex hT (m - n) := by
  rw [circularIndex_eq_iff, Int.emod_sub_emod]

lemma circularIndex_emod_add {T : ℕ} (hT : 0 < T) (m n : ℤ) :
    circularIndex hT (m % (T : ℤ) + n) = circularIndex hT (m + n) := by
  rw [circularIndex_eq_iff, Int.emod_add_emod]

/-- Circular padding operator `Matrix (Fin T) (Fin C) ℝ → Matrix (Fin (T + K - 1)) (Fin C) ℝ`
for `T > 0`, wrapping entry `(j, c)` to `(j - leftPadWidth K) mod T`. -/
def circularPad {T C : ℕ} (K : ℕ) (hT : 0 < T) (X : Matrix (Fin T) (Fin C) ℝ) :
    Matrix (Fin (T + K - 1)) (Fin C) ℝ :=
  Matrix.of fun (j : Fin (T + K - 1)) (c : Fin C) ↦
    X (circularIndex hT ((j.1 : ℤ) - (leftPadWidth K : ℤ))) c

lemma circularPad_def {T C : ℕ} (K : ℕ) (hT : 0 < T) (X : Matrix (Fin T) (Fin C) ℝ) :
    circularPad K hT X =
      Matrix.of fun (j : Fin (T + K - 1)) (c : Fin C) ↦
        X (circularIndex hT ((j.1 : ℤ) - (leftPadWidth K : ℤ))) c := rfl

@[simp, grind =]
lemma circularPad_apply {T C : ℕ} (K : ℕ) (hT : 0 < T) (X : Matrix (Fin T) (Fin C) ℝ)
    (j : Fin (T + K - 1)) (c : Fin C) :
    circularPad K hT X j c = X (circularIndex hT ((j.1 : ℤ) - (leftPadWidth K : ℤ))) c := rfl

/-- For kernel width `K = 1` and `T > 0`, circular padding is the identity on
`Matrix (Fin T) (Fin C) ℝ`. -/
@[simp, grind =]
theorem circularPad_one {T C : ℕ} (hT : 0 < T) (X : Matrix (Fin T) (Fin C) ℝ) :
    circularPad 1 hT X = X := by
  ext j c
  simp [circularPad_apply]

/-- Periodic repetition of circular padding: for `j + T < T + K - 1`,
`circularPad K hT X ⟨j + T, _⟩ c = circularPad K hT X ⟨j, _⟩ c`. -/
theorem circularPad_periodic {T K C : ℕ} (hT : 0 < T) (X : Matrix (Fin T) (Fin C) ℝ)
    {j : ℕ} (hj : j + T < T + K - 1) (c : Fin C) :
    circularPad K hT X ⟨j + T, hj⟩ c =
      circularPad K hT X ⟨j, Nat.lt_of_le_of_lt (Nat.le_add_right j T) hj⟩ c := by
  simp only [circularPad_apply]
  congr 1
  have hsub : ((j + T : ℕ) : ℤ) - (leftPadWidth K : ℤ) =
      ((j : ℤ) - (leftPadWidth K : ℤ)) + (T : ℤ) := by
    push_cast
    ring
  rw [hsub, circularIndex_add_nat]

/-- Circular padding is `ℝ`-linear on `Matrix (Fin T) (Fin C) ℝ`. -/
theorem circularPad_linear {T C : ℕ} (K : ℕ) (hT : 0 < T) :
    IsLinearMap ℝ (circularPad (T := T) (C := C) K hT) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Circular padding is `C^k` smooth for every regularity order `k : WithTop ℕ∞`. -/
theorem contDiff_circularPad {T C : ℕ} (K : ℕ) (hT : 0 < T) {k : WithTop ℕ∞} :
    ContDiff ℝ k (circularPad (T := T) (C := C) K hT) :=
  contDiff_matrix fun _ c ↦ contDiff_matrix_apply _ c

/-- Circular padding is continuous on `Matrix (Fin T) (Fin C) ℝ`. -/
theorem continuous_circularPad {T C : ℕ} (K : ℕ) (hT : 0 < T) :
    Continuous (circularPad (T := T) (C := C) K hT) :=
  (contDiff_circularPad (k := 0) K hT).continuous

/-- Cyclic shift bijection `i ↦ (i - δ) mod T` on `Fin T`. -/
def circShiftEquiv (T δ : ℕ) : Fin T ≃ Fin T where
  toFun i := circularIndex i.pos ((i : ℤ) - (δ : ℤ))
  invFun i := circularIndex i.pos ((i : ℤ) + (δ : ℤ))
  left_inv i := by
    ext
    rw [← Int.ofNat_inj, intCast_circularIndex, intCast_circularIndex, Int.emod_add_emod]
    have hmod : ((i : ℤ) - (δ : ℤ) + (δ : ℤ)) % (T : ℤ) = (i : ℤ) := by
      rw [sub_add_cancel]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg i.1) (Int.ofNat_lt.mpr i.2)
    exact hmod
  right_inv i := by
    ext
    rw [← Int.ofNat_inj, intCast_circularIndex, intCast_circularIndex, Int.emod_sub_emod]
    have hmod : ((i : ℤ) + (δ : ℤ) - (δ : ℤ)) % (T : ℤ) = (i : ℤ) := by
      rw [add_sub_cancel_right]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg i.1) (Int.ofNat_lt.mpr i.2)
    exact hmod

@[simp, grind =]
lemma circShiftEquiv_apply {T δ : ℕ} (i : Fin T) :
    circShiftEquiv T δ i = circularIndex i.pos ((i : ℤ) - (δ : ℤ)) := rfl

@[simp, grind =]
lemma circShiftEquiv_symm_apply {T δ : ℕ} (i : Fin T) :
    (circShiftEquiv T δ).symm i = circularIndex i.pos ((i : ℤ) + (δ : ℤ)) := rfl

/-- Cyclic angular shift operator `(circShiftSeq T C δ X) i c = X ((i - δ) mod T) c` as a
linear isometric equivalence on `Matrix (Fin T) (Fin C) ℝ`. -/
noncomputable def circShiftSeq (T C δ : ℕ) :
    Matrix (Fin T) (Fin C) ℝ ≃ₗᵢ[ℝ] Matrix (Fin T) (Fin C) ℝ :=
  (matrixFrobeniusEquiv T C).trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        ((circShiftEquiv T δ).symm.prodCongr (Equiv.refl (Fin C)))).trans
      (matrixFrobeniusEquiv T C).symm)

@[simp, grind =]
lemma circShiftSeq_apply (T C δ : ℕ) (X : Matrix (Fin T) (Fin C) ℝ) (i : Fin T) (c : Fin C) :
    circShiftSeq T C δ X i c = X (circShiftEquiv T δ i) c := by
  simp [circShiftSeq, Equiv.piCongrLeft']

@[simp, grind =]
lemma circShiftSeq_symm_apply (T C δ : ℕ) (X : Matrix (Fin T) (Fin C) ℝ)
    (i : Fin T) (c : Fin C) :
    (circShiftSeq T C δ).symm X i c = X ((circShiftEquiv T δ).symm i) c := by
  simp [circShiftSeq, Equiv.piCongrLeft']

@[simp, grind =]
lemma circShiftSeq_zero (T C : ℕ) (X : Matrix (Fin T) (Fin C) ℝ) :
    circShiftSeq T C 0 X = X := by
  ext i c
  simp

/-- A 1D convolutional kernel storing weights `W ∈ ℝ^{outChannels × kernelSize × inChannels}`
and bias `b ∈ ℝ^{outChannels}`. -/
@[ext]
structure ConvKernel (outChannels kernelSize inChannels : ℕ) where
  /-- Filter weights `W n k c` indexed by `(outChannel, kernelOffset, inChannel)`. -/
  weight : Fin outChannels → Fin kernelSize → Fin inChannels → ℝ
  /-- Per-filter bias vector `b n`. -/
  bias : Fin outChannels → ℝ

/-- Strided 1D linear convolution operator mapping a circularly padded sequence
`Xpad ∈ ℝ^{(T + K - 1) × C}` to `ℝ^{T_out × N_f}` (`T_out = convOutLen T S`). -/
def conv1DRaw {K C N_f : ℕ} (T S : ℕ) (hT : 0 < T) (hK : 0 < K) (hS : 0 < S)
    (W : ConvKernel N_f K C) (Xpad : Matrix (Fin (T + K - 1)) (Fin C) ℝ) :
    Matrix (Fin (convOutLen T S)) (Fin N_f) ℝ :=
  Matrix.of fun i n ↦
    (∑ k : Fin K, ∑ c : Fin C,
      W.weight n k c * Xpad ⟨i.1 * S + k.1, convWindow_lt hT hK hS i k⟩ c) + W.bias n

lemma conv1DRaw_def {K C N_f : ℕ} (T S : ℕ) (hT : 0 < T) (hK : 0 < K) (hS : 0 < S)
    (W : ConvKernel N_f K C) (Xpad : Matrix (Fin (T + K - 1)) (Fin C) ℝ) :
    conv1DRaw T S hT hK hS W Xpad = Matrix.of fun i n ↦
      (∑ k : Fin K, ∑ c : Fin C,
        W.weight n k c * Xpad ⟨i.1 * S + k.1, convWindow_lt hT hK hS i k⟩ c) +
      W.bias n := rfl

@[simp, grind =]
lemma conv1DRaw_apply {K C N_f : ℕ} (T S : ℕ) (hT : 0 < T) (hK : 0 < K) (hS : 0 < S)
    (W : ConvKernel N_f K C) (Xpad : Matrix (Fin (T + K - 1)) (Fin C) ℝ)
    (i : Fin (convOutLen T S)) (n : Fin N_f) :
    conv1DRaw T S hT hK hS W Xpad i n =
      (∑ k : Fin K, ∑ c : Fin C,
        W.weight n k c * Xpad ⟨i.1 * S + k.1, convWindow_lt hT hK hS i k⟩ c) + W.bias n := rfl

/-- Raw strided 1D convolution `conv1DRaw` is `C^k` smooth for every order `k`. -/
theorem contDiff_conv1DRaw {K C N_f : ℕ} (T S : ℕ) (hT : 0 < T) (hK : 0 < K) (hS : 0 < S)
    (W : ConvKernel N_f K C) {k : WithTop ℕ∞} :
    ContDiff ℝ k (conv1DRaw T S hT hK hS W) := by
  refine contDiff_matrix fun i n ↦ ?_
  change ContDiff ℝ k fun Xpad : Matrix (Fin (T + K - 1)) (Fin C) ℝ ↦
    (∑ j : Fin K, ∑ c : Fin C,
      W.weight n j c * Xpad ⟨i.1 * S + j.1, convWindow_lt hT hK hS i j⟩ c) + W.bias n
  exact (ContDiff.sum fun j _ ↦ ContDiff.sum fun c _ ↦
    contDiff_const.mul (contDiff_matrix_apply _ c)).add contDiff_const

/-- Activated strided 1D circular convolution `X ↦ φ (conv1DRaw (circularPad X))`. -/
def circularConv1D {T K C N_f : ℕ} (S : ℕ) (hT : 0 < T) (hK : 0 < K) (hS : 0 < S)
    (W : ConvKernel N_f K C) (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin C) ℝ) :
    Matrix (Fin (convOutLen T S)) (Fin N_f) ℝ :=
  Matrix.of fun i n ↦ φ (conv1DRaw T S hT hK hS W (circularPad K hT X) i n)

lemma circularConv1D_def {T K C N_f : ℕ} (S : ℕ) (hT : 0 < T) (hK : 0 < K) (hS : 0 < S)
    (W : ConvKernel N_f K C) (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin C) ℝ) :
    circularConv1D S hT hK hS W φ X =
      Matrix.of fun i n ↦ φ (conv1DRaw T S hT hK hS W (circularPad K hT X) i n) := rfl

@[simp, grind =]
lemma circularConv1D_apply {T K C N_f : ℕ} (S : ℕ) (hT : 0 < T) (hK : 0 < K) (hS : 0 < S)
    (W : ConvKernel N_f K C) (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin C) ℝ)
    (i : Fin (convOutLen T S)) (n : Fin N_f) :
    circularConv1D S hT hK hS W φ X i n =
      φ (conv1DRaw T S hT hK hS W (circularPad K hT X) i n) := rfl

/-- If `φ : ℝ → ℝ` is `ContDiff ℝ k`, then `circularConv1D S hT hK hS W φ` is `ContDiff ℝ k`. -/
theorem contDiff_circularConv1D {T K C N_f : ℕ} (S : ℕ) (hT : 0 < T) (hK : 0 < K) (hS : 0 < S)
    (W : ConvKernel N_f K C) {k : WithTop ℕ∞} {φ : ℝ → ℝ} (hφ : ContDiff ℝ k φ) :
    ContDiff ℝ k (circularConv1D (T := T) S hT hK hS W φ) := by
  refine contDiff_matrix fun i n ↦ ?_
  change ContDiff ℝ k fun X : Matrix (Fin T) (Fin C) ℝ ↦
    φ ((conv1DRaw T S hT hK hS W (circularPad K hT X)) i n)
  exact hφ.comp ((contDiff_matrix_apply i n).comp
    ((contDiff_conv1DRaw T S hT hK hS W).comp (contDiff_circularPad K hT)))

/-- Pointwise `1 × 1` bottleneck convolution `X ↦ φ (W * X_i + b)` across sequence positions. -/
def pointwiseConv1D {T C N_f : ℕ} (W : Matrix (Fin N_f) (Fin C) ℝ) (b : Fin N_f → ℝ)
    (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin C) ℝ) : Matrix (Fin T) (Fin N_f) ℝ :=
  Matrix.of fun i n ↦ φ ((∑ c : Fin C, W n c * X i c) + b n)

lemma pointwiseConv1D_def {T C N_f : ℕ} (W : Matrix (Fin N_f) (Fin C) ℝ) (b : Fin N_f → ℝ)
    (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin C) ℝ) :
    pointwiseConv1D W b φ X =
      Matrix.of fun i n ↦ φ ((∑ c : Fin C, W n c * X i c) + b n) := rfl

@[simp, grind =]
lemma pointwiseConv1D_apply {T C N_f : ℕ} (W : Matrix (Fin N_f) (Fin C) ℝ) (b : Fin N_f → ℝ)
    (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin C) ℝ) (i : Fin T) (n : Fin N_f) :
    pointwiseConv1D W b φ X i n = φ ((∑ c : Fin C, W n c * X i c) + b n) := rfl

/-- If `φ : ℝ → ℝ` is `ContDiff ℝ k`, then `pointwiseConv1D W b φ` is `ContDiff ℝ k`. -/
theorem contDiff_pointwiseConv1D {T C N_f : ℕ} (W : Matrix (Fin N_f) (Fin C) ℝ)
    (b : Fin N_f → ℝ) {k : WithTop ℕ∞} {φ : ℝ → ℝ} (hφ : ContDiff ℝ k φ) :
    ContDiff ℝ k (pointwiseConv1D (T := T) W b φ) := by
  refine contDiff_matrix fun i n ↦ ?_
  change ContDiff ℝ k fun X : Matrix (Fin T) (Fin C) ℝ ↦
    φ ((∑ c : Fin C, W n c * X i c) + b n)
  exact hφ.comp ((ContDiff.sum fun c _ ↦
    contDiff_const.mul (contDiff_matrix_apply i c)).add contDiff_const)

/-- For `K = 1` and `S = 1`, `circularConv1D` coincides identically with `pointwiseConv1D`. -/
theorem circularConv1D_one_one_eq_pointwiseConv1D {T C N_f : ℕ} (hT : 0 < T)
    (W : ConvKernel N_f 1 C) (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin C) ℝ)
    (i : Fin T) (n : Fin N_f) :
    circularConv1D 1 hT Nat.one_pos Nat.one_pos W φ X
        (i.cast (convOutLen_one T).symm) n =
      pointwiseConv1D (Matrix.of fun m c ↦ W.weight m 0 c) W.bias φ X i n := by
  simp only [circularConv1D_apply, conv1DRaw_apply, circularPad_one, Fin.sum_univ_one,
    Fin.val_zero, mul_one, add_zero, Fin.val_cast, Fin.eta, pointwiseConv1D_apply,
    Matrix.of_apply]

/-- Stride-`1` circular convolution commutes with cyclic angular shifts for any activation
`φ : ℝ → ℝ`. -/
theorem circularConv1D_circShiftSeq {T K C N_f : ℕ} (hT : 0 < T) (hK : 0 < K)
    (W : ConvKernel N_f K C) (φ : ℝ → ℝ) (δ : ℕ) (X : Matrix (Fin T) (Fin C) ℝ) :
    circularConv1D 1 hT hK Nat.one_pos W φ (circShiftSeq T C δ X) =
      circShiftSeq (convOutLen T 1) N_f δ (circularConv1D 1 hT hK Nat.one_pos W φ X) := by
  ext i n
  simp only [circularConv1D_apply, conv1DRaw_apply, circularPad_apply, circShiftSeq_apply,
    circShiftEquiv_apply, mul_one]
  congr 1
  have hsum : (∑ k : Fin K, ∑ c : Fin C,
      W.weight n k c * X (circularIndex
        (circularIndex hT ((i.1 + k.1 : ℕ) - (leftPadWidth K : ℤ))).pos
        ((circularIndex hT ((i.1 + k.1 : ℕ) - (leftPadWidth K : ℤ)) : ℤ) - (δ : ℤ))) c) =
      ∑ k : Fin K, ∑ c : Fin C, W.weight n k c *
        X (circularIndex hT
          (((circularIndex i.pos ((i : ℤ) - (δ : ℤ)) : ℕ) + k.1 : ℕ) -
            (leftPadWidth K : ℤ))) c := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    congr 2
    ext
    rw [← Int.ofNat_inj, intCast_circularIndex, intCast_circularIndex, intCast_circularIndex]
    have hcard : ((convOutLen T 1 : ℕ) : ℤ) = (T : ℤ) := by rw [convOutLen_one]
    have h1 : (((circularIndex i.pos ((i : ℤ) - (δ : ℤ)) : ℕ) + k.1 : ℕ) : ℤ) -
        (leftPadWidth K : ℤ) =
        (((i : ℤ) - (δ : ℤ)) % (T : ℤ)) + (k.1 : ℤ) - (leftPadWidth K : ℤ) := by
      push_cast
      rw [intCast_circularIndex, hcard]
    rw [h1]
    have hleft : (((i : ℤ) + (k.1 : ℤ) - (leftPadWidth K : ℤ)) % (T : ℤ) - (δ : ℤ)) % (T : ℤ) =
        ((i : ℤ) + (k.1 : ℤ) - (leftPadWidth K : ℤ) - (δ : ℤ)) % (T : ℤ) :=
      Int.emod_sub_emod _ _ _
    have hright : (((i : ℤ) - (δ : ℤ)) % (T : ℤ) + (k.1 : ℤ) - (leftPadWidth K : ℤ)) % (T : ℤ) =
        ((i : ℤ) - (δ : ℤ) + (k.1 : ℤ) - (leftPadWidth K : ℤ)) % (T : ℤ) := by
      rw [add_sub_assoc, Int.emod_add_emod, ← add_sub_assoc]
    push_cast
    rw [hleft, hright]
    ring_nf
  rw [hsum]

end PaddingAndConv

/-! ### The Swish / SiLU Activation Function -/

section Swish

/-- The Swish / SiLU scalar activation function `swish z = z * Real.sigmoid z`. -/
noncomputable def swish (z : ℝ) : ℝ := z * Real.sigmoid z

lemma swish_def (z : ℝ) : swish z = z * Real.sigmoid z := rfl

@[simp, grind =]
lemma swish_zero : swish 0 = 0 := by
  simp [swish]

/-- Fundamental antisymmetry-sum identity: `swish z - swish (-z) = z`. -/
theorem swish_sub_swish_neg (z : ℝ) : swish z - swish (-z) = z := by
  simp only [swish_def, Real.sigmoid_neg]
  ring

/-- Magnitude bound `|swish z| ≤ |z|`. -/
theorem abs_swish_le (z : ℝ) : |swish z| ≤ |z| := by
  rw [swish_def, abs_mul, abs_of_nonneg (Real.sigmoid_nonneg z)]
  exact mul_le_of_le_one_right (abs_nonneg z) (Real.sigmoid_le_one z)

/-- Positivity characterization: `0 < swish z ↔ 0 < z`. -/
theorem swish_pos_iff (z : ℝ) : 0 < swish z ↔ 0 < z :=
  mul_pos_iff_of_pos_right (Real.sigmoid_pos z)

/-- Negativity characterization: `swish z < 0 ↔ z < 0`. -/
theorem swish_neg_iff (z : ℝ) : swish z < 0 ↔ z < 0 :=
  ⟨fun h ↦ lt_of_not_ge fun hz ↦ not_lt_of_ge (mul_nonneg hz (Real.sigmoid_nonneg z)) h,
   fun h ↦ mul_neg_of_neg_of_pos h (Real.sigmoid_pos z)⟩

/-- Explicit derivative of Swish: `swish' z = σ(z) + z * σ(z) * (1 - σ(z))`. -/
theorem hasDerivAt_swish (z : ℝ) :
    HasDerivAt swish (Real.sigmoid z + z * Real.sigmoid z * (1 - Real.sigmoid z)) z := by
  have h := (hasDerivAt_id' z).fun_mul (Real.hasDerivAt_sigmoid z)
  simpa [swish, one_mul, mul_assoc] using! h

/-- Swish is `C^k` smooth for every regularity order `k : WithTop ℕ∞` (including `C^∞`). -/
theorem contDiff_swish {k : WithTop ℕ∞} : ContDiff ℝ k swish :=
  contDiff_id.mul (contDiff_sigmoid.of_le le_top)

/-- Sharp global lower bound `-(Real.exp (-1)) ≤ swish z`. -/
theorem neg_exp_neg_one_le_swish (z : ℝ) : -(Real.exp (-1)) ≤ swish z := by
  by_cases hz : 0 ≤ z
  · have hsw : 0 ≤ swish z := mul_nonneg hz (Real.sigmoid_nonneg z)
    have hexp : -(Real.exp (-1)) ≤ 0 := neg_nonpos.mpr (Real.exp_pos (-1)).le
    exact hexp.trans hsw
  · push Not at hz
    set t : ℝ := -z
    have ht : 0 < t := neg_pos.mpr hz
    have hadd : t ≤ Real.exp (t - 1) := by
      have h := Real.add_one_le_exp (t - 1)
      linarith
    have hexp_split : Real.exp (t - 1) = Real.exp t * Real.exp (-1) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have hmul : t * Real.exp (-t) ≤ Real.exp (-1) := by
      rw [hexp_split] at hadd
      calc t * Real.exp (-t)
          ≤ (Real.exp t * Real.exp (-1)) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right hadd (Real.exp_pos (-t)).le
        _ = Real.exp (-1) * (Real.exp t * Real.exp (-t)) := by ring
        _ = Real.exp (-1) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hden : Real.exp t ≤ 1 + Real.exp t := le_add_of_nonneg_left zero_le_one
    have hinv : (1 + Real.exp t)⁻¹ ≤ (Real.exp t)⁻¹ :=
      inv_anti₀ (Real.exp_pos t) hden
    have hle : t * (1 + Real.exp t)⁻¹ ≤ Real.exp (-1) := by
      calc t * (1 + Real.exp t)⁻¹
          ≤ t * (Real.exp t)⁻¹ := mul_le_mul_of_nonneg_left hinv ht.le
        _ = t * Real.exp (-t) := by rw [← Real.exp_neg]
        _ ≤ Real.exp (-1) := hmul
    have hsw : swish z = -(t * (1 + Real.exp t)⁻¹) := by
      simp [swish, Real.sigmoid_def, t]
    rw [hsw]
    exact neg_le_neg hle

/-- Coarse rational lower bound `-(1 / 2) ≤ swish z`. -/
theorem neg_half_le_swish (z : ℝ) : -(1 / 2 : ℝ) ≤ swish z :=
  (neg_le_neg Real.exp_neg_one_lt_half.le).trans (neg_exp_neg_one_le_swish z)

/-- Swish is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_swish_nonneg : StrictMonoOn swish (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (contDiff_swish (k := 0)).continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_swish x).deriv]
  have hs0 : 0 < Real.sigmoid x := Real.sigmoid_pos x
  have hs1 : 0 < 1 - Real.sigmoid x := sub_pos.mpr (Real.sigmoid_lt_one x)
  have hnonneg : 0 ≤ x * Real.sigmoid x * (1 - Real.sigmoid x) :=
    mul_nonneg (mul_nonneg hx.le hs0.le) hs1.le
  linarith

/-- Non-monotonicity witness on `(-∞, 0)`: `swish (-2) < swish (-4)` despite `-4 < -2`. -/
theorem swish_neg_two_lt_swish_neg_four : swish (-2) < swish (-4) := by
  have he2 : (4 : ℝ) < Real.exp 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  have he4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
    rw [← Real.exp_add]
    norm_num
  have hcmp : (4 : ℝ) * (1 + Real.exp 2) < 2 * (1 + Real.exp 4) := by
    nlinarith
  have hpos2 : 0 < 1 + Real.exp 2 := by positivity
  have hpos4 : 0 < 1 + Real.exp 4 := by positivity
  have hdiv : (4 : ℝ) / (1 + Real.exp 4) < 2 / (1 + Real.exp 2) :=
    (div_lt_div_iff₀ hpos4 hpos2).mpr hcmp
  have hs2 : swish (-2) = -(2 / (1 + Real.exp 2)) := by
    simp [swish, Real.sigmoid_def, div_eq_mul_inv]
  have hs4 : swish (-4) = -(4 / (1 + Real.exp 4)) := by
    simp [swish, Real.sigmoid_def, div_eq_mul_inv]
  rw [hs2, hs4]
  exact neg_lt_neg hdiv

/-- Asymptotic decay at `-∞`: `swish z → 0` as `z → -∞`. -/
theorem tendsto_swish_atBot : Filter.Tendsto swish Filter.atBot (nhds 0) := by
  have hfun : swish = fun z : ℝ ↦ (z * Real.exp z) / (Real.exp z + 1) := by
    ext z
    rw [swish_def, Real.sigmoid_def, Real.exp_neg]
    have hexp : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
    have hden : 1 + (Real.exp z)⁻¹ ≠ 0 := by positivity
    field_simp
  rw [hfun]
  have hnum : Filter.Tendsto (fun z : ℝ ↦ z * Real.exp z) Filter.atBot (nhds 0) := by
    have htop := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      Filter.tendsto_neg_atBot_atTop
    have hneg : Filter.Tendsto (fun z : ℝ ↦ -((-z) ^ 1 * Real.exp (-(-z))))
        Filter.atBot (nhds (-0)) := htop.neg
    simpa [pow_one] using hneg
  have hden : Filter.Tendsto (fun z : ℝ ↦ Real.exp z + 1) Filter.atBot (nhds (0 + 1)) :=
    Real.tendsto_exp_atBot.add tendsto_const_nhds
  simpa [Pi.div_def] using hnum.div hden (by norm_num)

/-- Linear asymptote at `+∞`: `swish z - z → 0` as `z → +∞`. -/
theorem tendsto_swish_sub_atTop :
    Filter.Tendsto (fun z : ℝ ↦ swish z - z) Filter.atTop (nhds 0) := by
  have hfun : (fun z : ℝ ↦ swish z - z) = fun z ↦ swish (-z) := by
    ext z
    have hsub := swish_sub_swish_neg z
    calc swish z - z = swish z - (swish z - swish (-z)) := by rw [hsub]
      _ = swish (-z) := by ring
  rw [hfun]
  exact tendsto_swish_atBot.comp Filter.tendsto_neg_atTop_atBot

end Swish

/-! ### Layer Normalization, Global Average Pooling, Channel Attention, and Norm Clipping -/

section LayerNormAndAttention

/-- Sample mean `(∑ i, x i) / d` of a vector `x ∈ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def seqSampleMean {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin d, x i) / (d : ℝ)

lemma seqSampleMean_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    seqSampleMean x = (∑ i : Fin d, x i) / (d : ℝ) := rfl

lemma seqSampleMean_add_const {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    seqSampleMean (x + WithLp.toLp 2 (fun _ ↦ c)) = seqSampleMean x + c := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [seqSampleMean_def, PiLp.add_apply, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp

/-- Sample variance `(∑ i, (x i - seqSampleMean x) ^ 2) / d` of `x ∈ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def seqSampleVar {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin d, (x i - seqSampleMean x) ^ 2) / (d : ℝ)

lemma seqSampleVar_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    seqSampleVar x = (∑ i : Fin d, (x i - seqSampleMean x) ^ 2) / (d : ℝ) := rfl

lemma seqSampleVar_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ seqSampleVar x :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

lemma seqSampleVar_add_const {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    seqSampleVar (x + WithLp.toLp 2 (fun _ ↦ c)) = seqSampleVar x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [seqSampleVar_def]
  · simp only [seqSampleVar_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.add_apply, PiLp.toLp_apply, seqSampleMean_add_const hd]
    ring_nf

private theorem contDiff_seqSampleMean {d : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (seqSampleMean (d := d)) :=
  (ContDiff.sum fun i _ ↦ contDiff_piLp_apply 2 (i := i)).div_const (d : ℝ)

private theorem contDiff_seqSampleVar {d : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (seqSampleVar (d := d)) :=
  (ContDiff.sum fun i _ ↦
    ((contDiff_piLp_apply 2 (i := i)).sub contDiff_seqSampleMean).pow 2).div_const (d : ℝ)

/-- Affine layer normalization on `EuclideanSpace ℝ (Fin d)` with stability parameter `ε`,
scale `γ`, and shift `β`. -/
noncomputable def layerNormVec {d : ℕ} (ε : ℝ) (γ β : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    γ i * ((x i - seqSampleMean x) / Real.sqrt (seqSampleVar x + ε)) + β i

lemma layerNormVec_def {d : ℕ} (ε : ℝ) (γ β : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    layerNormVec ε γ β x = WithLp.toLp 2 fun i ↦
      γ i * ((x i - seqSampleMean x) / Real.sqrt (seqSampleVar x + ε)) + β i := rfl

@[simp, grind =]
lemma layerNormVec_apply {d : ℕ} (ε : ℝ) (γ β : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    layerNormVec ε γ β x i =
      γ i * ((x i - seqSampleMean x) / Real.sqrt (seqSampleVar x + ε)) + β i := rfl

/-- For `ε > 0`, `layerNormVec ε γ β` is `C^k` smooth on `EuclideanSpace ℝ (Fin d)` for every
order `k : WithTop ℕ∞`. -/
theorem contDiff_layerNormVec {d : ℕ} {ε : ℝ} (hε : 0 < ε) (γ β : Fin d → ℝ)
    {k : WithTop ℕ∞} : ContDiff ℝ k (layerNormVec ε γ β) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  have hpos : ∀ x : EuclideanSpace ℝ (Fin d), 0 < seqSampleVar x + ε :=
    fun x ↦ add_pos_of_nonneg_of_pos (seqSampleVar_nonneg x) hε
  have hdenom : ContDiff ℝ k fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (seqSampleVar x + ε) :=
    (contDiff_seqSampleVar.add contDiff_const).sqrt fun x ↦ (hpos x).ne'
  have hquot : ContDiff ℝ k fun x : EuclideanSpace ℝ (Fin d) ↦
      (x i - seqSampleMean x) / Real.sqrt (seqSampleVar x + ε) :=
    ((contDiff_piLp_apply 2).sub contDiff_seqSampleMean).div hdenom
      fun x ↦ (Real.sqrt_pos.mpr (hpos x)).ne'
  exact (contDiff_const.mul hquot).add contDiff_const

/-- `layerNormVec` is invariant under constant shifts `x ↦ x + c • 1`. -/
theorem layerNormVec_add_const {d : ℕ} (ε : ℝ) (γ β : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    layerNormVec ε γ β (x + WithLp.toLp 2 (fun _ ↦ c)) = layerNormVec ε γ β x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · ext i
    exact Fin.elim0 i
  · ext i
    simp only [layerNormVec_apply, PiLp.add_apply,
      seqSampleMean_add_const hd, seqSampleVar_add_const]
    ring_nf

/-- Standard layer normalization (`γ = 1`, `β = 0`) has zero coordinate sum. -/
theorem sum_layerNormVec_standard {d : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, layerNormVec ε 1 0 x i = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    simp only [layerNormVec_apply, Pi.one_apply, one_mul, Pi.zero_apply, add_zero]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, seqSampleMean_def]
    field_simp
    ring

/-- Standard layer normalization (`γ = 1`, `β = 0`) on `ℝ^d` (`d > 0`, `ε > 0`) satisfies the
strict Euclidean energy bound `‖layerNormVec ε 1 0 x‖ ^ 2 < d`. -/
theorem norm_sq_layerNormVec_standard_lt {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖layerNormVec ε 1 0 x‖ ^ 2 < (d : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hpos : 0 < seqSampleVar x + ε :=
    add_pos_of_nonneg_of_pos (seqSampleVar_nonneg x) hε
  have hsq : Real.sqrt (seqSampleVar x + ε) ^ 2 = seqSampleVar x + ε :=
    Real.sq_sqrt hpos.le
  simp only [layerNormVec_apply, Pi.one_apply, one_mul, Pi.zero_apply, add_zero, div_pow, hsq,
    ← Finset.sum_div]
  have hsum : ∑ i : Fin d, (x i - seqSampleMean x) ^ 2 = (d : ℝ) * seqSampleVar x := by
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [seqSampleVar_def, mul_div_cancel₀ _ hd0]
  rw [hsum, div_lt_iff₀ hpos]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  nlinarith

/-- Channel-wise layer normalization applying `layerNormVec ε γ β` independently to each
sequence step `i : Fin T`. -/
noncomputable def layerNormSeq {T C : ℕ} (ε : ℝ) (γ β : Fin C → ℝ)
    (X : Matrix (Fin T) (Fin C) ℝ) : Matrix (Fin T) (Fin C) ℝ :=
  Matrix.of fun i j ↦ layerNormVec ε γ β (WithLp.toLp 2 (X i)) j

lemma layerNormSeq_def {T C : ℕ} (ε : ℝ) (γ β : Fin C → ℝ)
    (X : Matrix (Fin T) (Fin C) ℝ) :
    layerNormSeq ε γ β X =
      Matrix.of fun i j ↦ layerNormVec ε γ β (WithLp.toLp 2 (X i)) j := rfl

@[simp, grind =]
lemma layerNormSeq_apply {T C : ℕ} (ε : ℝ) (γ β : Fin C → ℝ)
    (X : Matrix (Fin T) (Fin C) ℝ) (i : Fin T) (j : Fin C) :
    layerNormSeq ε γ β X i j = layerNormVec ε γ β (WithLp.toLp 2 (X i)) j := rfl

/-- For `ε > 0`, channel-wise layer normalization `layerNormSeq ε γ β` is `C^k` smooth on
`Matrix (Fin T) (Fin C) ℝ`. -/
theorem contDiff_layerNormSeq {T C : ℕ} {ε : ℝ} (hε : 0 < ε) (γ β : Fin C → ℝ)
    {k : WithTop ℕ∞} : ContDiff ℝ k (layerNormSeq (T := T) ε γ β) := by
  refine contDiff_matrix fun i j ↦ ?_
  have hrow : ContDiff ℝ k fun X : Matrix (Fin T) (Fin C) ℝ ↦
      WithLp.toLp 2 (X i) :=
    contDiff_piLp' 2 fun c ↦ contDiff_matrix_apply i c
  exact (contDiff_piLp_apply 2 (i := j)).comp ((contDiff_layerNormVec hε γ β).comp hrow)

private lemma circShiftSeq_row {T C : ℕ} (δ : ℕ) (X : Matrix (Fin T) (Fin C) ℝ) (i : Fin T) :
    (circShiftSeq T C δ X) i = X (circShiftEquiv T δ i) := by
  ext c
  simp

/-- Channel-wise layer normalization commutes with cyclic angular shifts `circShiftSeq`. -/
theorem layerNormSeq_circShiftSeq {T C : ℕ} (ε : ℝ) (γ β : Fin C → ℝ) (δ : ℕ)
    (X : Matrix (Fin T) (Fin C) ℝ) :
    layerNormSeq ε γ β (circShiftSeq T C δ X) = circShiftSeq T C δ (layerNormSeq ε γ β X) := by
  ext i j
  rw [layerNormSeq_apply, circShiftSeq_row, circShiftSeq_apply, layerNormSeq_apply]

/-- Global average pooling across sequence positions:
`globalAvgPool X c = (∑ i : Fin T, X i c) / T`. -/
noncomputable def globalAvgPool {T C : ℕ} (X : Matrix (Fin T) (Fin C) ℝ) : Fin C → ℝ :=
  fun c ↦ (∑ i : Fin T, X i c) / (T : ℝ)

lemma globalAvgPool_def {T C : ℕ} (X : Matrix (Fin T) (Fin C) ℝ) :
    globalAvgPool X = fun c ↦ (∑ i : Fin T, X i c) / (T : ℝ) := rfl

@[simp, grind =]
lemma globalAvgPool_apply {T C : ℕ} (X : Matrix (Fin T) (Fin C) ℝ) (c : Fin C) :
    globalAvgPool X c = (∑ i : Fin T, X i c) / (T : ℝ) := rfl

private theorem contDiff_globalAvgPool {T C : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (globalAvgPool (T := T) (C := C)) :=
  contDiff_pi.mpr fun c ↦
    (ContDiff.sum fun i _ ↦ contDiff_matrix_apply i c).div_const (T : ℝ)

/-- Global average pooling is invariant under cyclic angular shifts `circShiftSeq`. -/
theorem globalAvgPool_circShiftSeq {T C : ℕ} (δ : ℕ) (X : Matrix (Fin T) (Fin C) ℝ) :
    globalAvgPool (circShiftSeq T C δ X) = globalAvgPool X := by
  ext c
  simp only [globalAvgPool_apply, circShiftSeq_apply]
  congr 1
  exact Fintype.sum_equiv (circShiftEquiv T δ) _ _ fun _ ↦ rfl

/-- Squeeze-and-Excitation (SE) channel attention block with spatial mixing convolution,
channel-wise LayerNorm parameters, and two dense SE layers (`channels → hiddenChannels → channels`,
modeling reduction width `C_L / r`). -/
@[ext]
structure ChannelAttentionBlock (channels kernelSize hiddenChannels : ℕ) where
  /-- Spatial-mixing circular convolution kernel (`stride = 1`). -/
  mixKernel : ConvKernel channels kernelSize channels
  /-- Channel-wise LayerNorm scale parameter `γ`. -/
  normScale : Fin channels → ℝ
  /-- Channel-wise LayerNorm shift parameter `β`. -/
  normShift : Fin channels → ℝ
  /-- Squeeze affine layer `ℝ^{channels} → ℝ^{hiddenChannels}`. -/
  squeezeLayer : AffineLayer channels hiddenChannels
  /-- Excitation affine layer `ℝ^{hiddenChannels} → ℝ^{channels}`. -/
  exciteLayer : AffineLayer hiddenChannels channels

/-- Spatial mixing stage of a `ChannelAttentionBlock`: stride-`1` Swish circular convolution. -/
noncomputable def attentionMix {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (X : Matrix (Fin T) (Fin C) ℝ) :
    Matrix (Fin T) (Fin C) ℝ :=
  Matrix.of fun i c ↦
    circularConv1D 1 hT hK Nat.one_pos block.mixKernel swish X
      (i.cast (convOutLen_one T).symm) c

lemma attentionMix_def {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (X : Matrix (Fin T) (Fin C) ℝ) :
    attentionMix block hT hK X = Matrix.of fun i c ↦
      circularConv1D 1 hT hK Nat.one_pos block.mixKernel swish X
        (i.cast (convOutLen_one T).symm) c := rfl

@[simp, grind =]
lemma attentionMix_apply {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (X : Matrix (Fin T) (Fin C) ℝ) (i : Fin T) (c : Fin C) :
    attentionMix block hT hK X i c =
      circularConv1D 1 hT hK Nat.one_pos block.mixKernel swish X
        (i.cast (convOutLen_one T).symm) c := rfl

/-- Channel-wise LayerNorm stage `H^{(norm)}` of a `ChannelAttentionBlock`. -/
noncomputable def attentionNorm {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (ε : ℝ) (X : Matrix (Fin T) (Fin C) ℝ) :
    Matrix (Fin T) (Fin C) ℝ :=
  layerNormSeq ε block.normScale block.normShift (attentionMix block hT hK X)

lemma attentionNorm_def {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (ε : ℝ) (X : Matrix (Fin T) (Fin C) ℝ) :
    attentionNorm block hT hK ε X =
      layerNormSeq ε block.normScale block.normShift (attentionMix block hT hK X) := rfl

@[simp, grind =]
lemma attentionNorm_apply {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (ε : ℝ) (X : Matrix (Fin T) (Fin C) ℝ)
    (i : Fin T) (c : Fin C) :
    attentionNorm block hT hK ε X i c =
      layerNormSeq ε block.normScale block.normShift (attentionMix block hT hK X) i c := rfl

/-- Global average pooling stage `g = GAP_T (H^{(norm)})` of a `ChannelAttentionBlock`. -/
noncomputable def attentionPool {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (ε : ℝ) (X : Matrix (Fin T) (Fin C) ℝ) : Fin C → ℝ :=
  globalAvgPool (attentionNorm block hT hK ε X)

lemma attentionPool_def {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (ε : ℝ) (X : Matrix (Fin T) (Fin C) ℝ) :
    attentionPool block hT hK ε X =
      globalAvgPool (attentionNorm block hT hK ε X) := rfl

@[simp, grind =]
lemma attentionPool_apply {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (ε : ℝ) (X : Matrix (Fin T) (Fin C) ℝ) (c : Fin C) :
    attentionPool block hT hK ε X c =
      globalAvgPool (attentionNorm block hT hK ε X) c := rfl

/-- Channel attention weights `a = σ(W₂ M_swish(W₁ g + b₁) + b₂)` of a
`ChannelAttentionBlock`. -/
noncomputable def channelAttentionWeights {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (ε : ℝ) (X : Matrix (Fin T) (Fin C) ℝ) : Fin C → ℝ :=
  fun c ↦ Real.sigmoid
    (block.exciteLayer.eval
      (multidimAct swish (block.squeezeLayer.eval (attentionPool block hT hK ε X))) c)

lemma channelAttentionWeights_def {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (ε : ℝ) (X : Matrix (Fin T) (Fin C) ℝ) :
    channelAttentionWeights block hT hK ε X = fun c ↦ Real.sigmoid
      (block.exciteLayer.eval
        (multidimAct swish (block.squeezeLayer.eval (attentionPool block hT hK ε X))) c) := rfl

@[simp, grind =]
lemma channelAttentionWeights_apply {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (ε : ℝ) (X : Matrix (Fin T) (Fin C) ℝ) (c : Fin C) :
    channelAttentionWeights block hT hK ε X c = Real.sigmoid
      (block.exciteLayer.eval
        (multidimAct swish (block.squeezeLayer.eval (attentionPool block hT hK ε X))) c) := rfl

/-- Full SE channel-attention output `H^{(att)}_{i,c} = H^{(norm)}_{i,c} * a_c`. -/
noncomputable def applyAttention {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (ε : ℝ) (X : Matrix (Fin T) (Fin C) ℝ) :
    Matrix (Fin T) (Fin C) ℝ :=
  Matrix.of fun i c ↦
    attentionNorm block hT hK ε X i c * channelAttentionWeights block hT hK ε X c

lemma applyAttention_def {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (ε : ℝ) (X : Matrix (Fin T) (Fin C) ℝ) :
    applyAttention block hT hK ε X = Matrix.of fun i c ↦
      attentionNorm block hT hK ε X i c * channelAttentionWeights block hT hK ε X c := rfl

@[simp, grind =]
lemma applyAttention_apply {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (ε : ℝ) (X : Matrix (Fin T) (Fin C) ℝ)
    (i : Fin T) (c : Fin C) :
    applyAttention block hT hK ε X i c =
      attentionNorm block hT hK ε X i c * channelAttentionWeights block hT hK ε X c := rfl

/-- Every channel attention weight is strictly positive: `0 < a_c`. -/
theorem channelAttentionWeights_pos {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (ε : ℝ) (X : Matrix (Fin T) (Fin C) ℝ) (c : Fin C) :
    0 < channelAttentionWeights block hT hK ε X c :=
  Real.sigmoid_pos _

/-- Every channel attention weight is strictly less than `1`: `a_c < 1`. -/
theorem channelAttentionWeights_lt_one {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (ε : ℝ) (X : Matrix (Fin T) (Fin C) ℝ) (c : Fin C) :
    channelAttentionWeights block hT hK ε X c < 1 :=
  Real.sigmoid_lt_one _

private lemma attentionMix_circShiftSeq {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (δ : ℕ) (X : Matrix (Fin T) (Fin C) ℝ) :
    attentionMix block hT hK (circShiftSeq T C δ X) =
      circShiftSeq T C δ (attentionMix block hT hK X) := by
  ext i c
  simp only [attentionMix_apply, circShiftSeq_apply, circularConv1D_circShiftSeq hT hK]
  congr 1
  ext
  rw [← Int.ofNat_inj]
  simp only [Fin.val_cast, intCast_circularIndex, circShiftEquiv_apply, convOutLen_one]

private lemma attentionNorm_circShiftSeq {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (ε : ℝ) (δ : ℕ) (X : Matrix (Fin T) (Fin C) ℝ) :
    attentionNorm block hT hK ε (circShiftSeq T C δ X) =
      circShiftSeq T C δ (attentionNorm block hT hK ε X) := by
  rw [attentionNorm_def, attentionNorm_def, attentionMix_circShiftSeq, layerNormSeq_circShiftSeq]

/-- SE channel attention weights are strictly invariant under cyclic angular shifts. -/
theorem channelAttentionWeights_circShiftSeq {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (ε : ℝ) (δ : ℕ) (X : Matrix (Fin T) (Fin C) ℝ) :
    channelAttentionWeights block hT hK ε (circShiftSeq T C δ X) =
      channelAttentionWeights block hT hK ε X := by
  have hpool : attentionPool block hT hK ε (circShiftSeq T C δ X) =
      attentionPool block hT hK ε X := by
    rw [attentionPool_def, attentionPool_def, attentionNorm_circShiftSeq,
      globalAvgPool_circShiftSeq]
  ext c
  simp only [channelAttentionWeights_apply, hpool]

/-- For `ε > 0`, the full SE channel attention operator `applyAttention` is `C^k` smooth
for every regularity order `k : WithTop ℕ∞`. -/
theorem contDiff_applyAttention {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) {k : WithTop ℕ∞} :
    ContDiff ℝ k (applyAttention (T := T) block hT hK ε) := by
  have hmix : ContDiff ℝ k (attentionMix block hT hK) := by
    refine contDiff_matrix fun i c ↦ ?_
    change ContDiff ℝ k fun X : Matrix (Fin T) (Fin C) ℝ ↦
      circularConv1D 1 hT hK Nat.one_pos block.mixKernel swish X
        (i.cast (convOutLen_one T).symm) c
    exact (contDiff_matrix_apply (i.cast (convOutLen_one T).symm) c).comp
      (contDiff_circularConv1D 1 hT hK Nat.one_pos block.mixKernel contDiff_swish)
  have hnorm : ContDiff ℝ k (attentionNorm block hT hK ε) :=
    (contDiff_layerNormSeq hε block.normScale block.normShift).comp hmix
  have hpool : ContDiff ℝ k (attentionPool block hT hK ε) :=
    contDiff_globalAvgPool.comp hnorm
  have hweights : ContDiff ℝ k (channelAttentionWeights block hT hK ε) := by
    refine contDiff_pi.mpr fun c ↦ ?_
    change ContDiff ℝ k fun X : Matrix (Fin T) (Fin C) ℝ ↦
      Real.sigmoid (block.exciteLayer.eval
        (multidimAct swish (block.squeezeLayer.eval (attentionPool block hT hK ε X))) c)
    exact (contDiff_sigmoid.of_le le_top).comp
      ((contDiff_apply ℝ (fun _ : Fin C ↦ ℝ) c).comp
        (block.exciteLayer.contDiff_eval.comp
          ((contDiff_multidimAct contDiff_swish).comp
            (block.squeezeLayer.contDiff_eval.comp hpool))))
  refine contDiff_matrix fun i c ↦ ?_
  change ContDiff ℝ k fun X : Matrix (Fin T) (Fin C) ℝ ↦
    attentionNorm block hT hK ε X i c * channelAttentionWeights block hT hK ε X c
  exact ((contDiff_matrix_apply i c).comp hnorm).mul
    ((contDiff_apply ℝ (fun _ : Fin C ↦ ℝ) c).comp hweights)

/-- The full SE channel attention operator commutes with cyclic angular shifts `circShiftSeq`. -/
theorem applyAttention_circShiftSeq {T C K H : ℕ} (block : ChannelAttentionBlock C K H)
    (hT : 0 < T) (hK : 0 < K) (ε : ℝ) (δ : ℕ) (X : Matrix (Fin T) (Fin C) ℝ) :
    applyAttention block hT hK ε (circShiftSeq T C δ X) =
      circShiftSeq T C δ (applyAttention block hT hK ε X) := by
  ext i c
  simp only [applyAttention_apply, attentionNorm_circShiftSeq,
    channelAttentionWeights_circShiftSeq, circShiftSeq_apply]

/-- Norm-clipping operator on any real normed space `E`: rescales `g` to norm `γ` when
`γ < ‖g‖`, and leaves `g` unchanged when `‖g‖ ≤ γ`. -/
noncomputable def clipNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E) (γ : ℝ) : E :=
  if γ < ‖g‖ then (γ / ‖g‖) • g else g

lemma clipNorm_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E) (γ : ℝ) :
    clipNorm g γ = if γ < ‖g‖ then (γ / ‖g‖) • g else g := rfl

/-- When `‖g‖ ≤ γ`, norm clipping acts as the identity: `clipNorm g γ = g`. -/
theorem clipNorm_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E} {γ : ℝ} (h : ‖g‖ ≤ γ) : clipNorm g γ = g := by
  rw [clipNorm_def, ite_eq_right_iff]
  intro hlt
  exact absurd hlt (not_lt.mpr h)

/-- For any threshold `γ ≥ 0`, `‖clipNorm g γ‖ ≤ γ`. -/
theorem norm_clipNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E) {γ : ℝ} (hγ : 0 ≤ γ) : ‖clipNorm g γ‖ ≤ γ := by
  rw [clipNorm_def]
  split_ifs with hlt
  · have hgn : 0 < ‖g‖ := hγ.trans_lt hlt
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hγ hgn.le), div_mul_cancel₀ _ hgn.ne']
  · exact not_lt.mp hlt

end LayerNormAndAttention

/-! ### Concrete Finite Witnesses -/

section Witnesses

/-- Finite witness on `Matrix (Fin 4) (Fin 2) ℝ` with `K = 3`, `S = 1`, `N_f = 1`:
`leftPadWidth 3 = rightPadWidth 3 = 1`, and there exists a nonzero kernel and nonconstant
sequence whose Swish circular convolution commutes nontrivially with `circShiftSeq 4 2 1`. -/
theorem exists_circularConv1D_shift_witness_fin4x2 :
    leftPadWidth 3 = 1 ∧ rightPadWidth 3 = 1 ∧
      ∃ (W : ConvKernel 1 3 2) (X : Matrix (Fin 4) (Fin 2) ℝ),
        W.weight ≠ 0 ∧ (∃ i₁ i₂ : Fin 4, X i₁ ≠ X i₂) ∧
        circularConv1D 1 (Nat.succ_pos 3) (Nat.succ_pos 2) Nat.one_pos W swish
          (circShiftSeq 4 2 1 X) =
          circShiftSeq (convOutLen 4 1) 1 1
            (circularConv1D 1 (Nat.succ_pos 3) (Nat.succ_pos 2) Nat.one_pos W swish X) ∧
        circularConv1D 1 (Nat.succ_pos 3) (Nat.succ_pos 2) Nat.one_pos W swish
          (circShiftSeq 4 2 1 X) ≠
          circularConv1D 1 (Nat.succ_pos 3) (Nat.succ_pos 2) Nat.one_pos W swish X := by
  refine ⟨rfl, rfl, ?_⟩
  let W : ConvKernel 1 3 2 :=
    { weight := fun _ k c ↦ if k = 1 ∧ c = 0 then 1 else 0
      bias := 0 }
  let X : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun i c ↦ if i = 0 ∧ c = 0 then 1 else 0
  refine ⟨W, X, ?_, ?_, ?_, ?_⟩
  · intro hw
    have h0 : W.weight 0 1 0 = (0 : ℝ) := by
      have := congrFun (congrFun (congrFun hw 0) 1) 0
      simpa using this
    simp [W] at h0
  · refine ⟨0, 1, ?_⟩
    intro h01
    have h0 : X 0 0 = X 1 0 := congrFun h01 0
    simp [X] at h0
  · exact circularConv1D_circShiftSeq (Nat.succ_pos 3) (Nat.succ_pos 2) W swish 1 X
  · intro heq
    let i₀ : Fin (convOutLen 4 1) := ⟨0, convOutLen_pos (Nat.succ_pos 3) Nat.one_pos⟩
    have h0 := congrFun (congrFun heq i₀) 0
    have hlhs : circularConv1D 1 (Nat.succ_pos 3) (Nat.succ_pos 2) Nat.one_pos W swish
        (circShiftSeq 4 2 1 X) i₀ 0 = 0 := by
      have hi₀ : (i₀ : ℕ) = 0 := rfl
      simp [W, X, hi₀, leftPadWidth, circularIndex, Fin.sum_univ_three, Fin.sum_univ_two]
    have hrhs : circularConv1D 1 (Nat.succ_pos 3) (Nat.succ_pos 2) Nat.one_pos W swish
        X i₀ 0 = swish 1 := by
      have hi₀ : (i₀ : ℕ) = 0 := rfl
      simp [W, X, hi₀, leftPadWidth, circularIndex, Fin.sum_univ_three, Fin.sum_univ_two]
    rw [hlhs, hrhs] at h0
    have hpos : 0 < swish 1 := (swish_pos_iff 1).mpr one_pos
    linarith

/-- Concrete norm-clipping witness in `ℝ`: for `γ = 1`, `‖clipNorm 2 1‖ = 1 < ‖2‖`, while
`clipNorm (1 / 2) 1 = 1 / 2`. -/
theorem clipNorm_real_witness :
    ‖clipNorm (2 : ℝ) 1‖ = 1 ∧ ‖clipNorm (2 : ℝ) 1‖ < ‖(2 : ℝ)‖ ∧
      clipNorm (1 / 2 : ℝ) 1 = (1 / 2 : ℝ) := by
  have h2 : clipNorm (2 : ℝ) 1 = 1 := by
    rw [clipNorm_def]
    split_ifs with hlt
    · norm_num
    · norm_num at hlt
  have hhalf : clipNorm (1 / 2 : ℝ) 1 = 1 / 2 :=
    clipNorm_eq_self (by norm_num)
  rw [h2, hhalf]
  norm_num

end Witnesses

end NeuralNetwork
