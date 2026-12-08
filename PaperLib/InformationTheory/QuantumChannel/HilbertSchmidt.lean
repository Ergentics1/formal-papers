module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.Matrix.UnitaryProcrustes.FactorDistance
public import PaperLib.InformationTheory.QuantumChannel.MatrixChannel
public import PaperLib.LinearAlgebra.TraceNorm.DaySo

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Hilbert–Schmidt Geometry, Trace Norm, Hockey–Stick Divergence, and Trace Contraction

Finite-dimensional Hilbert–Schmidt geometry, spectral positive part `Matrix.posPart`, trace-norm
bridges to `Matrix.kyFanTraceNorm` (`DaySo`), closed-form qubit trace norm, Hockey–Stick divergence
`Matrix.hockeyStick` with data processing and pure-state extremality, and the trace-distance
contraction coefficient `InformationTheory.traceContractCoeff` for quantum channels.

## Main declarations

- **Positive part, trace norm & Hilbert–Schmidt geometry (`Matrix`)**: `Matrix.posPart`,
  `Matrix.posPart_def`, `Matrix.posPart_posSemidef`, `Matrix.posPart_isHermitian`,
  `Matrix.posPart_zero`, `Matrix.PosSemidef.posPart_eq`,
  `Matrix.IsHermitian.posPart_eq_zero_of_neg_posSemidef`,
  `Matrix.IsHermitian.posPart_sub_posPart_neg`, `Matrix.IsHermitian.posPart_add_posPart_neg`,
  `Matrix.IsHermitian.posPart_mul_posPart_neg`, `Matrix.IsHermitian.le_posPart`,
  `Matrix.posPart_smul_of_nonneg`, `Matrix.IsHermitian.traceNorm_eq_schattenNorm_one`,
  `Matrix.traceNorm_smul_real`, `Matrix.IsHermitian.traceNorm_eq_add_trace_posPart`,
  `Matrix.IsHermitian.traceNorm_eq_two_mul_trace_posPart`,
  `Matrix.traceNorm_fin_two_traceless_hermitian`,
  `Matrix.abs_re_trace_conjTranspose_mul_le_schattenNorm_two`,
  `Matrix.IsHermitian.traceNorm_le_sqrt_card_mul_schattenNorm_two`,
  `Matrix.IsHermitian.re_trace_mul_le_trace_posPart`,
  `Matrix.IsHermitian.re_trace_posPart_le_of_le_posSemidef`,
  `Matrix.IsHermitian.re_trace_posPart_le_of_le`, `Matrix.IsHermitian.re_trace_posPart_add_le`.
- **Hockey–Stick divergence & extremality (`Matrix`)**: `Matrix.hockeyStick`,
  `Matrix.hockeyStick_def`, `Matrix.hockeyStick_nonneg`, `Matrix.hockeyStick_self_of_one_le`,
  `Matrix.hockeyStick_le_of_le`, `Matrix.hockeyStick_le_trace_left`,
  `Matrix.hockeyStick_one_eq_half_traceNorm`, `Matrix.hockeyStick_le_half_traceNorm`,
  `Matrix.hockeyStick_map_le`, `Matrix.hockeyStick_le_mul_of_pure`,
  `Matrix.hockeyStick_le_mul_of_traceNorm_le`.
- **Trace-distance contraction coefficient (`InformationTheory`)**:
  `InformationTheory.traceContractCoeff`, `InformationTheory.traceContractCoeff_def`,
  `InformationTheory.traceContractCoeff_nonneg`, `InformationTheory.traceContractCoeff_le_one`,
  `InformationTheory.traceContractCoeff_le_of_bound`,
  `InformationTheory.le_traceContractCoeff_of_witness`,
  `InformationTheory.traceNorm_map_sub_le_traceContractCoeff`,
  `InformationTheory.hockeyStick_le_mul_of_traceContractCoeff`,
  `InformationTheory.traceContractCoeff_comp_le`,
  `InformationTheory.traceContractCoeff_eq_pure`,
  `InformationTheory.traceContractCoeff_id_fin_two`,
  `InformationTheory.traceContractCoeff_replacer_fin_two`,
  `InformationTheory.exists_traceContractCoeff_lt_one_fin_two`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Matrix

/-! ### Spectral Positive Part, Trace Norm, and Hilbert–Schmidt Geometry -/

section PosPartTraceNorm
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The positive spectral part $A_+ = \mathrm{cfc}(\max(\cdot, 0), A)$ of a complex matrix
$A \in M_n(\mathbb{C})$. Returns $0$ when $A$ is not Hermitian. -/
def posPart (A : Matrix n n ℂ) : Matrix n n ℂ := cfc (fun x : ℝ ↦ max x 0) A

/-- Definitional expansion of `Matrix.posPart`. -/
theorem posPart_def (A : Matrix n n ℂ) : posPart A = cfc (fun x : ℝ ↦ max x 0) A := by rfl

/-- The positive spectral part `posPart A` is always positive semidefinite. -/
theorem posPart_posSemidef (A : Matrix n n ℂ) : (posPart A).PosSemidef :=
  posSemidef_cfc_of_nonneg (A := A) fun t _ ↦ le_max_right t 0

/-- The positive spectral part `posPart A` is Hermitian. -/
theorem posPart_isHermitian (A : Matrix n n ℂ) : (posPart A).IsHermitian :=
  (posPart_posSemidef A).isHermitian

/-- The positive spectral part of the zero matrix is zero. -/
@[simp] theorem posPart_zero : posPart (0 : Matrix n n ℂ) = 0 := by
  simp [posPart_def, cfc_apply_zero]

/-- For a positive semidefinite matrix, `posPart A = A`. -/
theorem PosSemidef.posPart_eq {A : Matrix n n ℂ} (hA : A.PosSemidef) : posPart A = A := by
  rw [posPart_def, cfc_congr (a := A) fun t ht ↦ max_eq_left
    ((StarOrderedRing.nonneg_iff_spectrum_nonneg A hA.isHermitian.isSelfAdjoint).mp hA.nonneg t ht),
    cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]

/-- For a negative semidefinite Hermitian matrix, `posPart A = 0`. -/
theorem IsHermitian.posPart_eq_zero_of_neg_posSemidef {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hneg : (-A).PosSemidef) : posPart A = 0 := by
  rw [posPart_def]
  refine (cfc_congr (a := A) (g := fun _ : ℝ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
    (by simp [cfc_const_zero])
  have ht0 : -t ≥ 0 := by
    have hsp := (StarOrderedRing.nonneg_iff_spectrum_nonneg (-A)
      hA.neg.isSelfAdjoint).mp hneg.nonneg (-t)
    exact hsp (by rw [← spectrum.neg_eq]; exact Set.neg_mem_neg.mpr ht)
  exact max_eq_right (by linarith)

private lemma cfc_neg_arg (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f (-A) = cfc (fun x : ℝ ↦ f (-x)) A := by
  have hcomp := (cfc_comp_smul (-1 : ℝ) f A
    (A.finite_real_spectrum.image _ |>.continuousOn _) hA.isSelfAdjoint).symm
  simpa [neg_one_smul, neg_mul, one_mul] using hcomp

/-- Jordan decomposition of a Hermitian matrix: $A_+ - (-A)_+ = A$. -/
theorem IsHermitian.posPart_sub_posPart_neg {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    posPart A - posPart (-A) = A := by
  rw [posPart_def, posPart_def, cfc_neg_arg A hA,
    ← cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    cfc_congr (g := id) fun t _ ↦ by
      rcases le_total t 0 with ht | ht
      · simp [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht)]
      · simp [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]]
  exact cfc_id' ℝ A hA.isSelfAdjoint

/-- Modulus decomposition of a Hermitian matrix: $A_+ + (-A)_+ = \mathrm{cfc}(|\cdot|, A)$. -/
theorem IsHermitian.posPart_add_posPart_neg {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    posPart A + posPart (-A) = cfc (abs : ℝ → ℝ) A := by
  rw [posPart_def, posPart_def, cfc_neg_arg A hA,
    ← cfc_add A (fun x : ℝ ↦ max x 0) (fun x : ℝ ↦ max (-x) 0)
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr (g := (abs : ℝ → ℝ)) fun t _ ↦ ?_
  rcases le_total t 0 with ht | ht
  · simp [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), abs_of_nonpos ht]
  · simp [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), abs_of_nonneg ht]

/-- Orthogonality of the positive and negative parts: $A_+ (-A)_+ = 0$. -/
theorem IsHermitian.posPart_mul_posPart_neg {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    posPart A * posPart (-A) = 0 := by
  rw [posPart_def, posPart_def, cfc_neg_arg A hA,
    ← _root_.cfc_mul (fun x : ℝ ↦ max x 0) (fun x : ℝ ↦ max (-x) 0) A
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  refine (cfc_congr (g := fun _ : ℝ ↦ (0 : ℝ)) fun t _ ↦ ?_).trans (by simp [cfc_const_zero])
  rcases le_total t 0 with ht | ht
  · simp [max_eq_right ht]
  · simp [max_eq_right (neg_nonpos.mpr ht)]

/-- A Hermitian matrix is dominated in the Loewner order by its positive part: $A \le A_+$. -/
theorem IsHermitian.le_posPart {A : Matrix n n ℂ} (hA : A.IsHermitian) : A ≤ posPart A := by
  rw [Matrix.le_iff]
  have hsub : posPart A - posPart (-A) = A := hA.posPart_sub_posPart_neg
  have heq : posPart A - A = posPart (-A) := by
    calc posPart A - A = posPart A - (posPart A - posPart (-A)) := by rw [hsub]
      _ = posPart (-A) := by abel
  rw [heq]
  exact posPart_posSemidef (-A)

/-- Nonnegative real scaling of `Matrix.posPart`: $(c A)_+ = c A_+$ for $c \ge 0$. -/
theorem posPart_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (A : Matrix n n ℂ) :
    posPart (c • A) = c • posPart A := by
  by_cases hA : A.IsHermitian
  · rw [posPart_def, posPart_def,
      ← cfc_comp_smul c (fun x : ℝ ↦ max x 0) A
        (A.finite_real_spectrum.image _ |>.continuousOn _) hA.isSelfAdjoint,
      ← cfc_const_mul c (fun x : ℝ ↦ max x 0) A (A.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun t _ ↦ ?_
    simp only [smul_eq_mul]
    rcases le_total t 0 with ht | ht
    · simp [max_eq_right ht, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc ht)]
    · simp [max_eq_left ht, max_eq_left (mul_nonneg hc ht)]
  · rcases hc.eq_or_lt with rfl | hcpos
    · simp
    · have hcA : ¬ (c • A).IsHermitian := fun h ↦ hA (by
        have h1 := h.smul (IsSelfAdjoint.all c⁻¹)
        simpa [smul_smul, hcpos.ne'] using h1)
      have hA' : ¬ IsSelfAdjoint A := by rwa [← isHermitian_iff_isSelfAdjoint]
      have hcA' : ¬ IsSelfAdjoint (c • A) := by rwa [← isHermitian_iff_isSelfAdjoint]
      simp [posPart_def, cfc_apply_of_not_predicate _ hA', cfc_apply_of_not_predicate _ hcA']

/-- For a Hermitian matrix, `kyFanTraceNorm A` equals `Matrix.schattenNorm 1 A`. -/
theorem IsHermitian.traceNorm_eq_schattenNorm_one {A : Matrix n n ℂ} (_hA : A.IsHermitian) :
    kyFanTraceNorm A = schattenNorm 1 A := by
  rw [traceNorm_eq_sum_singularValues, schattenNorm_one]

omit [DecidableEq n] in
/-- Real scalar homogeneity of `Matrix.kyFanTraceNorm`:
`kyFanTraceNorm (c • A) = |c| * kyFanTraceNorm A`. -/
theorem traceNorm_smul_real (c : ℝ) (A : Matrix n n ℂ) :
    kyFanTraceNorm (c • A) = |c| * kyFanTraceNorm A := by
  have hsmul : c • A = (c : ℂ) • A := by ext i j; simp [Complex.real_smul]
  rw [hsmul, kyFanTraceNorm_smul, Complex.norm_real, Real.norm_eq_abs]

private lemma IsHermitian.traceNorm_eq_re_trace_cfc_abs {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    kyFanTraceNorm A = RCLike.re (cfc (abs : ℝ → ℝ) A).trace := by
  rw [hA.kyFanTraceNorm_eq_sum_abs_eigenvalues, hA.trace_cfc (abs : ℝ → ℝ), map_sum]
  simp only [RCLike.ofReal_re]

/-- For a Hermitian matrix, `kyFanTraceNorm A` splits into positive and negative part traces. -/
theorem IsHermitian.traceNorm_eq_add_trace_posPart {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    kyFanTraceNorm A = RCLike.re (posPart A).trace + RCLike.re (posPart (-A)).trace := by
  rw [hA.traceNorm_eq_re_trace_cfc_abs, ← hA.posPart_add_posPart_neg, trace_add, map_add]

/-- For a traceless Hermitian matrix, `kyFanTraceNorm A = 2 * RCLike.re (posPart A).trace`. -/
theorem IsHermitian.traceNorm_eq_two_mul_trace_posPart {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (htr : A.trace = 0) : kyFanTraceNorm A = 2 * RCLike.re (posPart A).trace := by
  have hsub : RCLike.re (posPart A).trace - RCLike.re (posPart (-A)).trace = 0 := by
    rw [← map_sub, ← trace_sub, hA.posPart_sub_posPart_neg, htr, map_zero]
  rw [hA.traceNorm_eq_add_trace_posPart]
  linarith

/-- **Hilbert–Schmidt Cauchy–Schwarz inequality**:
$|\mathrm{Re}\,\mathrm{Tr}(A^{\mathrm{H}} B)| \le \|A\|_2 \|B\|_2$. -/
theorem abs_re_trace_conjTranspose_mul_le_schattenNorm_two (A B : Matrix n n ℂ) :
    |RCLike.re (Aᴴ * B).trace| ≤ schattenNorm 2 A * schattenNorm 2 B := by
  open scoped Matrix.Norms.Frobenius in
  have hnorm (M : Matrix n n ℂ) : ‖M‖ = schattenNorm 2 M := by
    refine (sq_eq_sq₀ (norm_nonneg M) (schattenNorm_nonneg 2 M)).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), frobenius_inner_eq_trace_conjTranspose_mul,
      schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  open scoped Matrix.Norms.Frobenius in
  calc |RCLike.re (Aᴴ * B).trace|
      = |RCLike.re ⟪A, B⟫_ℂ| := by rw [frobenius_inner_eq_trace_conjTranspose_mul]
    _ ≤ ‖⟪A, B⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖A‖ * ‖B‖ := norm_inner_le_norm A B
    _ = schattenNorm 2 A * schattenNorm 2 B := by rw [hnorm A, hnorm B]

/-- For a Hermitian matrix, `kyFanTraceNorm A ≤ √(card n) * schattenNorm 2 A`. -/
theorem IsHermitian.traceNorm_le_sqrt_card_mul_schattenNorm_two {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : kyFanTraceNorm A ≤ √(Fintype.card n : ℝ) * schattenNorm 2 A := by
  have h1 := hA.kyFanTraceNorm_eq_sum_abs_eigenvalues
  have h2 : schattenNorm 2 A ^ 2 = ∑ i : n, hA.eigenvalues i ^ 2 := by
    rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hA.eq, ← sq,
      hA.trace_pow_eq_sum_eigenvalues_pow 2, map_sum]
    simp only [RCLike.re_to_complex]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [sq]
  have hcs : (∑ i : n, 1 * |hA.eigenvalues i|) ^ 2 ≤
      (∑ _i : n, (1 : ℝ) ^ 2) * ∑ i : n, |hA.eigenvalues i| ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  rw [← h1, ← h2] at hcs
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (schattenNorm_nonneg 2 A))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hcs

private noncomputable def posPartProj (A : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (Set.indicator (Set.Ioi (0 : ℝ)) 1) A

private lemma posPartProj_posSemidef (A : Matrix n n ℂ) : (posPartProj A).PosSemidef :=
  posSemidef_cfc_of_nonneg fun t _ ↦ by
    by_cases ht : 0 < t <;> simp [Set.indicator, ht]

private lemma posPartProj_le_one (A : Matrix n n ℂ) : posPartProj A ≤ 1 := by
  by_cases hA : A.IsHermitian
  · rw [Matrix.le_iff, ← cfc_const_one ℝ A hA.isSelfAdjoint, posPartProj,
      ← cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _)
        (A.finite_real_spectrum.continuousOn _), ← Matrix.nonneg_iff_posSemidef]
    refine cfc_nonneg fun t _ ↦ ?_
    by_cases ht : 0 < t <;> simp [Set.indicator, ht]
  · have hA' : ¬ IsSelfAdjoint A := by rwa [← isHermitian_iff_isSelfAdjoint]
    rw [posPartProj, cfc_apply_of_not_predicate _ hA']
    exact Matrix.le_iff.mpr (by simpa using PosSemidef.one)

private lemma IsHermitian.posPartProj_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    posPartProj A * A = posPart A := by
  rw [posPartProj, posPart_def, hA.cfc_mul]
  refine cfc_congr fun t _ ↦ ?_
  by_cases ht : 0 < t
  · simp [Set.indicator, ht, max_eq_left ht.le]
  · simp [Set.indicator, ht, max_eq_right (not_lt.mp ht)]

/-- Variational upper bound on `posPart`: for Hermitian $H$ and $0 \le Q \le 1$,
$\mathrm{Re}\,\mathrm{Tr}(Q H) \le \mathrm{Re}\,\mathrm{Tr}(H_+)$. -/
theorem IsHermitian.re_trace_mul_le_trace_posPart {H Q : Matrix n n ℂ} (hH : H.IsHermitian)
    (hQ0 : Q.PosSemidef) (hQ1 : Q ≤ 1) :
    RCLike.re (Q * H).trace ≤ RCLike.re (posPart H).trace := by
  have h1 : 0 ≤ RCLike.re (Q * posPart (-H)).trace :=
    PaperLib.Matrix.re_trace_mul_nonneg_of_posSemidef hQ0 (posPart_posSemidef (-H))
  have h2 : 0 ≤ RCLike.re ((1 - Q) * posPart H).trace :=
    PaperLib.Matrix.re_trace_mul_nonneg_of_posSemidef (Matrix.le_iff.mp hQ1) (posPart_posSemidef H)
  have hdecomp : RCLike.re (Q * H).trace =
      RCLike.re (Q * posPart H).trace - RCLike.re (Q * posPart (-H)).trace := by
    conv_lhs => rw [← hH.posPart_sub_posPart_neg]
    rw [mul_sub, trace_sub, map_sub]
  have h1Q : RCLike.re ((1 - Q) * posPart H).trace =
      RCLike.re (posPart H).trace - RCLike.re (Q * posPart H).trace := by
    rw [sub_mul, one_mul, trace_sub, map_sub]
  linarith

/-- If Hermitian $H$ is Loewner-dominated by positive semidefinite $W$, then
$\mathrm{Re}\,\mathrm{Tr}(H_+) \le \mathrm{Re}\,\mathrm{Tr}(W)$. -/
theorem IsHermitian.re_trace_posPart_le_of_le_posSemidef {H W : Matrix n n ℂ} (hH : H.IsHermitian)
    (hW : W.PosSemidef) (hHW : H ≤ W) :
    RCLike.re (posPart H).trace ≤ RCLike.re W.trace := by
  have h1 : 0 ≤ RCLike.re (posPartProj H * (W - H)).trace :=
    PaperLib.Matrix.re_trace_mul_nonneg_of_posSemidef (posPartProj_posSemidef H)
      (Matrix.le_iff.mp hHW)
  have h2 : 0 ≤ RCLike.re ((1 - posPartProj H) * W).trace :=
    PaperLib.Matrix.re_trace_mul_nonneg_of_posSemidef (Matrix.le_iff.mp (posPartProj_le_one H)) hW
  rw [mul_sub, trace_sub, map_sub, hH.posPartProj_mul] at h1
  rw [sub_mul, one_mul, trace_sub, map_sub] at h2
  linarith

/-- Loewner monotonicity of the trace of the positive part: for Hermitian $X \le Y$,
$\mathrm{Re}\,\mathrm{Tr}(X_+) \le \mathrm{Re}\,\mathrm{Tr}(Y_+)$. -/
theorem IsHermitian.re_trace_posPart_le_of_le {X Y : Matrix n n ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) (hXY : X ≤ Y) :
    RCLike.re (posPart X).trace ≤ RCLike.re (posPart Y).trace :=
  hX.re_trace_posPart_le_of_le_posSemidef (posPart_posSemidef Y) (hXY.trans hY.le_posPart)

/-- Subadditivity of the trace of the positive part on Hermitian matrices:
$\mathrm{Re}\,\mathrm{Tr}((X + Y)_+) \le \mathrm{Re}\,\mathrm{Tr}(X_+) +
\mathrm{Re}\,\mathrm{Tr}(Y_+)$. -/
theorem IsHermitian.re_trace_posPart_add_le {X Y : Matrix n n ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) :
    RCLike.re (posPart (X + Y)).trace ≤
      RCLike.re (posPart X).trace + RCLike.re (posPart Y).trace := by
  have hle : X + Y ≤ posPart X + posPart Y := add_le_add hX.le_posPart hY.le_posPart
  have h := (hX.add hY).re_trace_posPart_le_of_le_posSemidef
    ((posPart_posSemidef X).add (posPart_posSemidef Y)) hle
  rwa [trace_add, map_add] at h

end PosPartTraceNorm

section FinTwoTraceNorm

/-- Exact closed form for the trace norm of a traceless $2 \times 2$ Hermitian matrix:
$\left\|\begin{pmatrix} x & z \\ \bar z & -x \end{pmatrix}\right\|_1 = 2\sqrt{x^2 + |z|^2}$. -/
theorem traceNorm_fin_two_traceless_hermitian (x : ℝ) (z : ℂ) :
    kyFanTraceNorm !![(x : ℂ), z; star z, -(x : ℂ)] = 2 * √(x ^ 2 + ‖z‖ ^ 2) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(x : ℂ), z; star z, -(x : ℂ)]
  have hM : M.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hzz : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hzz' : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hzz]
  have hsq : M * M = ((x ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one, mul_zero,
        Fin.zero_eta, Fin.mk_one, Complex.ofReal_add, Complex.ofReal_pow, zero_ne_one,
        one_ne_zero]
    · rw [Complex.star_def, hzz]; push_cast; ring
    · ring
    · ring
    · rw [Complex.star_def, hzz']; push_cast; ring
  have hG : (Mᴴ * M).PosSemidef := posSemidef_conjTranspose_mul_self M
  have habs : CFC.abs M = (√(x ^ 2 + ‖z‖ ^ 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have halg : ((x ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (x ^ 2 + ‖z‖ ^ 2) := by
      ext i j; by_cases hij : i = j <;>
        simp [hij, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
    have halg2 : algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (√(x ^ 2 + ‖z‖ ^ 2)) =
        (√(x ^ 2 + ‖z‖ ^ 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; by_cases hij : i = j <;>
        simp [hij, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
    rw [CFC.abs, star_eq_conjTranspose, CFC.sqrt_eq_real_sqrt _ hG.nonneg, cfcₙ_eq_cfc,
      hM.eq, hsq, halg, cfc_algebraMap, halg2]
  rw [hM.traceNorm_eq_schattenNorm_one, schattenNorm_eq_re_trace_rpow 1 M,
    CFC.rpow_one (CFC.abs M) (posSemidef_abs M).nonneg, one_div_one, Real.rpow_one, habs,
    trace_smul, trace_one, Fintype.card_fin]
  simp [mul_comm]

end FinTwoTraceNorm

/-! ### Hockey–Stick Divergence, Data Processing, and Pure-State Extremality -/

section HockeyStick
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **quantum Hockey–Stick divergence**
$E_s(\rho \| \sigma) = \mathrm{Re}\,\mathrm{Tr}((\rho - s\sigma)_+)$
for $s \in \mathbb{R}$ and matrices $\rho, \sigma \in M_n(\mathbb{C})$. -/
def hockeyStick (s : ℝ) (ρ σ : Matrix n n ℂ) : ℝ :=
  RCLike.re (posPart (ρ - s • σ)).trace

/-- Definitional expansion of `Matrix.hockeyStick`. -/
theorem hockeyStick_def (s : ℝ) (ρ σ : Matrix n n ℂ) :
    hockeyStick s ρ σ = RCLike.re (posPart (ρ - s • σ)).trace := by rfl

/-- The Hockey–Stick divergence is always nonnegative. -/
theorem hockeyStick_nonneg (s : ℝ) (ρ σ : Matrix n n ℂ) : 0 ≤ hockeyStick s ρ σ := by
  rw [hockeyStick_def]
  simpa using (RCLike.le_iff_re_im.mp (posPart_posSemidef (ρ - s • σ)).trace_nonneg).1

/-- When $\sigma = 0$, the Hockey–Stick divergence reduces to $\mathrm{Re}\,\mathrm{Tr}(\rho_+)$. -/
@[simp] theorem hockeyStick_zero_right (s : ℝ) (ρ : Matrix n n ℂ) :
    hockeyStick s ρ 0 = RCLike.re (posPart ρ).trace := by
  simp [hockeyStick_def]

/-- For positive semidefinite $\rho$ and $s \ge 1$, $E_s(\rho \| \rho) = 0$. -/
theorem hockeyStick_self_of_one_le {s : ℝ} (hs : 1 ≤ s) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) : hockeyStick s ρ ρ = 0 := by
  rw [hockeyStick_def]
  have hneg : (-(ρ - s • ρ)).PosSemidef := by
    have heq : -(ρ - s • ρ) = (s - 1) • ρ := by module
    rw [heq]
    exact hρ.smul (sub_nonneg.mpr hs)
  have hH : (ρ - s • ρ).IsHermitian :=
    hρ.isHermitian.sub (hρ.isHermitian.smul (IsSelfAdjoint.all s))
  rw [hH.posPart_eq_zero_of_neg_posSemidef hneg]
  simp

/-- Antitonicity of `hockeyStick` in the threshold $s$ when $\sigma \ge 0$: for $s_1 \le s_2$ and
Hermitian $\rho$, $E_{s_2}(\rho \| \sigma) \le E_{s_1}(\rho \| \sigma)$. -/
theorem hockeyStick_le_of_le {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.PosSemidef) :
    hockeyStick s₂ ρ σ ≤ hockeyStick s₁ ρ σ := by
  rw [hockeyStick_def, hockeyStick_def]
  refine (hρ.sub (hσ.isHermitian.smul (IsSelfAdjoint.all s₂))).re_trace_posPart_le_of_le
    (hρ.sub (hσ.isHermitian.smul (IsSelfAdjoint.all s₁))) ?_
  rw [Matrix.le_iff]
  have heq : (ρ - s₁ • σ) - (ρ - s₂ • σ) = (s₂ - s₁) • σ := by module
  rw [heq]
  exact hσ.smul (sub_nonneg.mpr hs)

/-- For positive semidefinite $\rho, \sigma$ and $s \ge 0$,
$E_s(\rho \| \sigma) \le \mathrm{Re}\,\mathrm{Tr}(\rho)$. -/
theorem hockeyStick_le_trace_left {s : ℝ} (hs : 0 ≤ s) {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    hockeyStick s ρ σ ≤ RCLike.re ρ.trace := by
  have h1 := hockeyStick_le_of_le hs hρ.isHermitian hσ
  simpa [hockeyStick_def, hρ.posPart_eq] using h1

/-- At $s = 1$, for equal-trace Hermitian matrices,
$E_1(\rho \| \sigma) = \frac{1}{2}\|\rho - \sigma\|_1$. -/
theorem hockeyStick_one_eq_half_traceNorm {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) (htr : ρ.trace = σ.trace) :
    hockeyStick 1 ρ σ = (1 / 2 : ℝ) * kyFanTraceNorm (ρ - σ) := by
  have htr0 : (ρ - σ).trace = 0 := by rw [trace_sub, htr, sub_self]
  rw [hockeyStick_def, one_smul, (hρ.sub hσ).traceNorm_eq_two_mul_trace_posPart htr0]
  ring

/-- For equal-trace $\rho, \sigma$ with $\rho$ Hermitian, $\sigma \ge 0$, and $s \ge 1$,
$E_s(\rho \| \sigma) \le \frac{1}{2}\|\rho - \sigma\|_1$. -/
theorem hockeyStick_le_half_traceNorm {s : ℝ} (hs : 1 ≤ s) {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.PosSemidef) (htr : ρ.trace = σ.trace) :
    hockeyStick s ρ σ ≤ (1 / 2 : ℝ) * kyFanTraceNorm (ρ - σ) :=
  (hockeyStick_le_of_le hs hρ hσ).trans_eq (hockeyStick_one_eq_half_traceNorm hρ hσ.isHermitian htr)

/-- **Data processing inequality for the Hockey–Stick divergence**: for any quantum channel
$\mathcal{N} : M_m(\mathbb{C}) \to M_n(\mathbb{C})$, $s \in \mathbb{R}$, and Hermitian
$\rho, \sigma$, $E_s(\mathcal{N}(\rho) \| \mathcal{N}(\sigma)) \le E_s(\rho \| \sigma)$. -/
theorem hockeyStick_map_le {m : Type*} [Fintype m] [DecidableEq m]
    (N : InformationTheory.QuantumChannel m n) (s : ℝ) {ρ σ : Matrix m m ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    hockeyStick s (N ρ) (N σ) ≤ hockeyStick s ρ σ := by
  rw [hockeyStick_def, hockeyStick_def]
  have hX : (ρ - s • σ).IsHermitian := hρ.sub (hσ.smul (IsSelfAdjoint.all s))
  have hNX : (N ρ - s • N σ).IsHermitian :=
    (N.map_isHermitian hρ).sub ((N.map_isHermitian hσ).smul (IsSelfAdjoint.all s))
  have hle : N ρ - s • N σ ≤ N (posPart (ρ - s • σ)) := by
    rw [← N.map_smul_real, ← N.map_sub]
    exact N.map_le_map hX.le_posPart
  have h := hNX.re_trace_posPart_le_of_le_posSemidef (N.map_posSemidef (posPart_posSemidef _)) hle
  simpa only [N.map_trace] using h

omit [Fintype n] [DecidableEq n] in
private lemma isHermitian_finset_sum {ι : Type*} (S : Finset ι) (f : ι → Matrix n n ℂ)
    (hf : ∀ x ∈ S, (f x).IsHermitian) : (∑ x ∈ S, f x).IsHermitian := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x S)).add
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

private lemma re_trace_posPart_finset_sum_le {ι : Type*} (S : Finset ι) (f : ι → Matrix n n ℂ)
    (hf : ∀ x ∈ S, (f x).IsHermitian) :
    RCLike.re (posPart (∑ x ∈ S, f x)).trace ≤ ∑ x ∈ S, RCLike.re (posPart (f x)).trace := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have hsumH : (∑ y ∈ S, f y).IsHermitian :=
      isHermitian_finset_sum S f fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)
    exact ((hf x (Finset.mem_insert_self x S)).re_trace_posPart_add_le hsumH).trans
      (add_le_add (le_refl _) (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)))

private lemma hockeyStick_convexComb_pure_le {m : Type*} [Fintype m] [DecidableEq m]
    (N : InformationTheory.QuantumChannel m n) {s C : ℝ}
    (hpure : ∀ ψ φ : m → ℂ, star ψ ⬝ᵥ ψ = 1 → star φ ⬝ᵥ φ = 1 →
      hockeyStick s (N (vecMulVec ψ (star ψ))) (N (vecMulVec φ (star φ))) ≤ C)
    {ω₁ ω₂ : Matrix m m ℂ} (hω₁ : ω₁.IsDensityMatrix) (hω₂ : ω₂.IsDensityMatrix) :
    hockeyStick s (N ω₁) (N ω₂) ≤ C := by
  set a := hω₁.isHermitian.eigenvalues
  set b := hω₂.isHermitian.eigenvalues
  set U : Matrix m m ℂ := ↑hω₁.isHermitian.eigenvectorUnitary
  set V : Matrix m m ℂ := ↑hω₂.isHermitian.eigenvectorUnitary
  let ψ : m → m → ℂ := fun i k ↦ U k i
  let φ : m → m → ℂ := fun j k ↦ V k j
  have hψ (i : m) : star (ψ i) ⬝ᵥ ψ i = 1 := by
    have hu : (Uᴴ * U) i i = 1 := by
      have hU := Matrix.mem_unitaryGroup_iff'.mp hω₁.isHermitian.eigenvectorUnitary.2
      rw [star_eq_conjTranspose] at hU; rw [hU]; simp
    simpa [ψ, dotProduct, Matrix.mul_apply, conjTranspose_apply] using hu
  have hφ (j : m) : star (φ j) ⬝ᵥ φ j = 1 := by
    have hv : (Vᴴ * V) j j = 1 := by
      have hV := Matrix.mem_unitaryGroup_iff'.mp hω₂.isHermitian.eigenvectorUnitary.2
      rw [star_eq_conjTranspose] at hV; rw [hV]; simp
    simpa [φ, dotProduct, Matrix.mul_apply, conjTranspose_apply] using hv
  have hω₁_eq : ω₁ = ∑ i : m, a i • vecMulVec (ψ i) (star (ψ i)) := by
    ext r c; rw [hω₁.isHermitian.apply_eq_sum_eigenvalues r c, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ψ, U, a, vecMulVec_apply, Complex.real_smul, mul_assoc]
  have hω₂_eq : ω₂ = ∑ j : m, b j • vecMulVec (φ j) (star (φ j)) := by
    ext r c; rw [hω₂.isHermitian.apply_eq_sum_eigenvalues r c, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [φ, V, b, vecMulVec_apply, Complex.real_smul, mul_assoc]
  have ha_sum : ∑ i : m, a i = 1 := by
    simpa [hω₁.trace] using congrArg Complex.re hω₁.isHermitian.trace_eq_sum_eigenvalues.symm
  have hb_sum : ∑ j : m, b j = 1 := by
    simpa [hω₂.trace] using congrArg Complex.re hω₂.isHermitian.trace_eq_sum_eigenvalues.symm
  have hdiff_eq : N ω₁ - s • N ω₂ = ∑ i : m, ∑ j : m, (a i * b j) •
      (N (vecMulVec (ψ i) (star (ψ i))) - s • N (vecMulVec (φ j) (star (φ j)))) := by
    have h1 : N ω₁ = ∑ i : m, ∑ j : m, (a i * b j) • N (vecMulVec (ψ i) (star (ψ i))) := by
      conv_lhs => rw [hω₁_eq, ← N.toLinearMap_apply]
      rw [map_sum]
      simp_rw [N.toLinearMap_apply, N.map_smul_real]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs1 : ∑ j : m, (a i * b j) • N (vecMulVec (ψ i) (star (ψ i))) =
          (∑ j : m, a i * b j) • N (vecMulVec (ψ i) (star (ψ i))) := by
        rw [← Finset.sum_smul]
      rw [hs1, ← Finset.mul_sum, hb_sum, mul_one]
    have h2 : s • N ω₂ =
        ∑ i : m, ∑ j : m, (a i * b j) • (s • N (vecMulVec (φ j) (star (φ j)))) := by
      conv_lhs => rw [hω₂_eq, ← N.toLinearMap_apply]
      rw [map_sum]
      simp_rw [N.toLinearMap_apply, N.map_smul_real, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hs1 : ∑ i : m, (a i * b j) • (s • N (vecMulVec (φ j) (star (φ j)))) =
          (∑ i : m, a i * b j) • (s • N (vecMulVec (φ j) (star (φ j)))) := by
        rw [← Finset.sum_smul]
      rw [hs1, ← Finset.sum_mul, ha_sum, one_mul, smul_comm]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
  have hterm_herm (i j : m) :
      (N (vecMulVec (ψ i) (star (ψ i))) - s • N (vecMulVec (φ j) (star (φ j)))).IsHermitian :=
    (N.map_isHermitian (posSemidef_vecMulVec_self_star _).isHermitian).sub
      ((N.map_isHermitian (posSemidef_vecMulVec_self_star _).isHermitian).smul
        (IsSelfAdjoint.all s))
  rw [hockeyStick_def, hdiff_eq]
  have hle1 : RCLike.re (posPart (∑ i : m, ∑ j : m, (a i * b j) •
      (N (vecMulVec (ψ i) (star (ψ i))) - s • N (vecMulVec (φ j) (star (φ j)))))).trace ≤
      ∑ i : m, ∑ j : m, (a i * b j) *
        hockeyStick s (N (vecMulVec (ψ i) (star (ψ i)))) (N (vecMulVec (φ j) (star (φ j)))) := by
    refine (re_trace_posPart_finset_sum_le Finset.univ _ fun i _ ↦
      isHermitian_finset_sum Finset.univ _ fun j _ ↦
        (hterm_herm i j).smul (IsSelfAdjoint.all _)).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine (re_trace_posPart_finset_sum_le Finset.univ _ fun j _ ↦
      (hterm_herm i j).smul (IsSelfAdjoint.all _)).trans ?_
    refine Finset.sum_le_sum fun j _ ↦ le_of_eq ?_
    rw [posPart_smul_of_nonneg (mul_nonneg (hω₁.eigenvalues_nonneg i) (hω₂.eigenvalues_nonneg j)),
      trace_smul, RCLike.smul_re, hockeyStick_def]
  refine hle1.trans ?_
  calc ∑ i : m, ∑ j : m, (a i * b j) *
          hockeyStick s (N (vecMulVec (ψ i) (star (ψ i)))) (N (vecMulVec (φ j) (star (φ j))))
      ≤ ∑ i : m, ∑ j : m, (a i * b j) * C := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hpure (ψ i) (φ j) (hψ i) (hφ j))
            (mul_nonneg (hω₁.eigenvalues_nonneg i) (hω₂.eigenvalues_nonneg j))
    _ = C := by
        simp_rw [← Finset.sum_mul]
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hb_sum, mul_one],
          ha_sum, one_mul]

/-- **Pure-state extremality for Hockey–Stick contraction**: if $s \ge 1$ and $C \ge 0$ bounds
$E_s(\mathcal{N}(|\psi\rangle\langle\psi|) \| \mathcal{N}(|\varphi\rangle\langle\varphi|))$ on
all unit vectors $\psi, \varphi$, then $E_s(\mathcal{N}(\rho) \| \mathcal{N}(\sigma)) \le
C \, E_s(\rho \| \sigma)$ for all density matrices $\rho, \sigma$. -/
theorem hockeyStick_le_mul_of_pure {m : Type*} [Fintype m] [DecidableEq m]
    (N : InformationTheory.QuantumChannel m n) {s C : ℝ} (hs : 1 ≤ s)
    (hpure : ∀ ψ φ : m → ℂ, star ψ ⬝ᵥ ψ = 1 → star φ ⬝ᵥ φ = 1 →
      hockeyStick s (N (vecMulVec ψ (star ψ))) (N (vecMulVec φ (star φ))) ≤ C)
    {ρ σ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    hockeyStick s (N ρ) (N σ) ≤ C * hockeyStick s ρ σ := by
  set X : Matrix m m ℂ := ρ - s • σ
  have hX : X.IsHermitian := hρ.isHermitian.sub (hσ.isHermitian.smul (IsSelfAdjoint.all s))
  set a : ℝ := hockeyStick s ρ σ
  rcases (hockeyStick_nonneg s ρ σ).eq_or_lt with ha0 | hapos
  · change 0 = a at ha0
    rw [← ha0, mul_zero]
    have hpos0 : posPart X = 0 := by
      refine Matrix.kyFanTraceNorm_eq_zero_iff.mp ?_
      rw [(posPart_posSemidef X).traceNorm_eq_re_trace]
      exact ha0.symm
    have hX_le : X ≤ 0 := by
      rw [Matrix.le_iff, zero_sub, ← hX.posPart_sub_posPart_neg, hpos0, zero_sub, neg_neg]
      exact posPart_posSemidef (-X)
    have hNX_le : N ρ - s • N σ ≤ 0 := by
      simpa [X, N.map_sub, N.map_smul_real] using N.map_le_map hX_le
    have hNX_herm : (N ρ - s • N σ).IsHermitian :=
      (N.map_isHermitian hρ.isHermitian).sub
        ((N.map_isHermitian hσ.isHermitian).smul (IsSelfAdjoint.all s))
    have hneg : (-(N ρ - s • N σ)).PosSemidef := by
      simpa using Matrix.le_iff.mp hNX_le
    rw [hockeyStick_def, hNX_herm.posPart_eq_zero_of_neg_posSemidef hneg]
    simp
  · have ha_le : a ≤ 1 := by
      have h1 := hockeyStick_le_trace_left (zero_le_one.trans hs) hρ.posSemidef hσ.posSemidef
      simpa [a, hρ.re_trace] using h1
    set b : ℝ := RCLike.re (posPart (-X)).trace
    have hb_eq : b = a + (s - 1) := by
      have htrX : RCLike.re X.trace = 1 - s := by
        simp [X, trace_sub, trace_smul, hρ.trace, hσ.trace]
      have hsub : a - b = RCLike.re X.trace := by
        change hockeyStick s ρ σ - RCLike.re (posPart (-X)).trace = _
        rw [hockeyStick_def, ← map_sub, ← trace_sub, hX.posPart_sub_posPart_neg]
      linarith
    have hbpos : 0 < b := by linarith
    let ω₁ : Matrix m m ℂ := a⁻¹ • posPart X
    let ω₂ : Matrix m m ℂ := b⁻¹ • posPart (-X)
    have hω₁ : ω₁.IsDensityMatrix := by
      refine isDensityMatrix_iff.mpr ⟨(posPart_posSemidef X).smul (inv_pos.mpr hapos).le, ?_⟩
      have him : ((posPart X).trace).im = 0 :=
        (Complex.nonneg_iff.mp (posPart_posSemidef X).trace_nonneg).2.symm
      rw [trace_smul, Complex.real_smul, Complex.ext_iff]
      refine ⟨?_, by simp [him]⟩
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re]
      exact inv_mul_cancel₀ hapos.ne'
    have hω₂ : ω₂.IsDensityMatrix := by
      refine isDensityMatrix_iff.mpr ⟨(posPart_posSemidef (-X)).smul (inv_pos.mpr hbpos).le, ?_⟩
      have him : ((posPart (-X)).trace).im = 0 :=
        (Complex.nonneg_iff.mp (posPart_posSemidef (-X)).trace_nonneg).2.symm
      rw [trace_smul, Complex.real_smul, Complex.ext_iff]
      refine ⟨?_, by simp [him]⟩
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re]
      exact inv_mul_cancel₀ hbpos.ne'
    have hX_le : X ≤ a • (ω₁ - s • ω₂) := by
      rw [Matrix.le_iff]
      have hsub : posPart X - posPart (-X) = X := hX.posPart_sub_posPart_neg
      have heq : a • (ω₁ - s • ω₂) - X = ((1 - a) * (s - 1)) • ω₂ := by
        have hposX : a • ω₁ = posPart X := by
          rw [smul_smul, mul_inv_cancel₀ hapos.ne', one_smul]
        have hnegX : b • ω₂ = posPart (-X) := by
          rw [smul_smul, mul_inv_cancel₀ hbpos.ne', one_smul]
        rw [smul_sub, hposX, smul_smul]
        calc posPart X - (a * s) • ω₂ - X
            = posPart X - (a * s) • ω₂ - (posPart X - posPart (-X)) := by
              conv_lhs => rhs; rw [← hsub]
          _ = b • ω₂ - (a * s) • ω₂ := by rw [← hnegX]; abel
          _ = (b - a * s) • ω₂ := by module
          _ = ((1 - a) * (s - 1)) • ω₂ := by congr 1; linarith
      rw [heq]
      exact hω₂.posSemidef.smul (mul_nonneg (sub_nonneg.mpr ha_le) (sub_nonneg.mpr hs))
    have hNX_le : N ρ - s • N σ ≤ a • (N ω₁ - s • N ω₂) := by
      simpa [X, N.map_sub, N.map_smul_real] using N.map_le_map hX_le
    have hNX_herm : (N ρ - s • N σ).IsHermitian :=
      (N.map_isHermitian hρ.isHermitian).sub
        ((N.map_isHermitian hσ.isHermitian).smul (IsSelfAdjoint.all s))
    have hNω_herm : (a • (N ω₁ - s • N ω₂)).IsHermitian :=
      ((N.map_isHermitian hω₁.isHermitian).sub
        ((N.map_isHermitian hω₂.isHermitian).smul (IsSelfAdjoint.all s))).smul
          (IsSelfAdjoint.all a)
    calc hockeyStick s (N ρ) (N σ)
        ≤ RCLike.re (posPart (a • (N ω₁ - s • N ω₂))).trace :=
          hNX_herm.re_trace_posPart_le_of_le hNω_herm hNX_le
      _ = a * hockeyStick s (N ω₁) (N ω₂) := by
          rw [posPart_smul_of_nonneg hapos.le, trace_smul, RCLike.smul_re, hockeyStick_def]
          rfl
      _ ≤ a * C := mul_le_mul_of_nonneg_left
          (hockeyStick_convexComb_pure_le N hpure hω₁ hω₂) hapos.le
      _ = C * hockeyStick s ρ σ := mul_comm a C

/-- If a quantum channel $\mathcal{N}$ contracts the trace norm on all pairs of density matrices
by a factor $C$, then for every $s \ge 1$ and all density matrices $\rho, \sigma$,
$E_s(\mathcal{N}(\rho) \| \mathcal{N}(\sigma)) \le C \, E_s(\rho \| \sigma)$. -/
theorem hockeyStick_le_mul_of_traceNorm_le {m : Type*} [Fintype m] [DecidableEq m]
    (N : InformationTheory.QuantumChannel m n) {C : ℝ}
    (hN : ∀ ρ' σ' : Matrix m m ℂ, ρ'.IsDensityMatrix → σ'.IsDensityMatrix →
      kyFanTraceNorm (N (ρ' - σ')) ≤ C * kyFanTraceNorm (ρ' - σ'))
    {s : ℝ} (hs : 1 ≤ s) {ρ σ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    hockeyStick s (N ρ) (N σ) ≤ C * hockeyStick s ρ σ := by
  rcases le_or_gt 0 C with hC | hC
  · refine hockeyStick_le_mul_of_pure N hs (fun ψ φ hψ hφ ↦ ?_) hρ hσ
    have hPψ : (vecMulVec ψ (star ψ)).IsDensityMatrix :=
      (isPureState_vecMulVec hψ).isDensityMatrix
    have hPφ : (vecMulVec φ (star φ)).IsDensityMatrix :=
      (isPureState_vecMulVec hφ).isDensityMatrix
    calc hockeyStick s (N (vecMulVec ψ (star ψ))) (N (vecMulVec φ (star φ)))
        ≤ hockeyStick 1 (N (vecMulVec ψ (star ψ))) (N (vecMulVec φ (star φ))) :=
          hockeyStick_le_of_le hs (N.map_isHermitian hPψ.isHermitian)
            (N.map_posSemidef hPφ.posSemidef)
      _ = (1 / 2 : ℝ) * kyFanTraceNorm (N (vecMulVec ψ (star ψ) - vecMulVec φ (star φ))) := by
          rw [N.map_sub]
          exact hockeyStick_one_eq_half_traceNorm (N.map_isHermitian hPψ.isHermitian)
            (N.map_isHermitian hPφ.isHermitian)
            (by rw [N.map_trace, N.map_trace, hPψ.trace, hPφ.trace])
      _ ≤ (1 / 2 : ℝ) * (C * kyFanTraceNorm (vecMulVec ψ (star ψ) - vecMulVec φ (star φ))) := by
          gcongr; exact hN _ _ hPψ hPφ
      _ = C * hockeyStick 1 (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ)) := by
          rw [hockeyStick_one_eq_half_traceNorm hPψ.isHermitian hPφ.isHermitian
            (hPψ.trace.trans hPφ.trace.symm)]
          ring
      _ ≤ C * 1 := by
          gcongr
          exact (hockeyStick_le_trace_left zero_le_one hPψ.posSemidef hPφ.posSemidef).trans_eq
            hPψ.re_trace
      _ = C := mul_one C
  · have h0 : kyFanTraceNorm (ρ - σ) = 0 := by
      have h1 := hN ρ σ hρ hσ
      have hnn := kyFanTraceNorm_nonneg (N (ρ - σ))
      have htn := kyFanTraceNorm_nonneg (ρ - σ)
      nlinarith
    have heq : ρ = σ := sub_eq_zero.mp (Matrix.kyFanTraceNorm_eq_zero_iff.mp h0)
    subst heq
    rw [hockeyStick_self_of_one_le hs (N.map_posSemidef hρ.posSemidef),
      hockeyStick_self_of_one_le hs hρ.posSemidef, mul_zero]

end HockeyStick

end Matrix

/-! ### Trace-Distance Contraction Coefficient of Quantum Channels -/

namespace InformationTheory

section TraceContractCoeff
variable {m n k : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype k] [DecidableEq k]

/-- The **trace-distance contraction coefficient** of a quantum channel
$\mathcal{N} : M_m(\mathbb{C}) \to M_n(\mathbb{C})$, defined as the supremum of
$\|\mathcal{N}(\rho - \sigma)\|_1 / \|\rho - \sigma\|_1$ over all distinct density matrices
$\rho \ne \sigma$. -/
def traceContractCoeff (N : QuantumChannel m n) : ℝ :=
  sSup { r : ℝ | ∃ ρ σ : Matrix m m ℂ,
    ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ ≠ σ ∧
      r = Matrix.kyFanTraceNorm (N (ρ - σ)) / Matrix.kyFanTraceNorm (ρ - σ) }

/-- Definitional expansion of `InformationTheory.traceContractCoeff`. -/
theorem traceContractCoeff_def (N : QuantumChannel m n) :
    traceContractCoeff N = sSup { r : ℝ | ∃ ρ σ : Matrix m m ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ ≠ σ ∧
        r = Matrix.kyFanTraceNorm (N (ρ - σ)) / Matrix.kyFanTraceNorm (ρ - σ) } := by rfl

/-- Quantum channels do not increase the trace norm of differences of equal-trace Hermitian
matrices: $\|\mathcal{N}(\rho - \sigma)\|_1 \le \|\rho - \sigma\|_1$. -/
theorem QuantumChannel.traceNorm_map_sub_le (N : QuantumChannel m n) {ρ σ : Matrix m m ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (htr : ρ.trace = σ.trace) :
    Matrix.kyFanTraceNorm (N (ρ - σ)) ≤ Matrix.kyFanTraceNorm (ρ - σ) := by
  have h1 := Matrix.hockeyStick_map_le N 1 hρ hσ
  rw [Matrix.hockeyStick_one_eq_half_traceNorm (N.map_isHermitian hρ) (N.map_isHermitian hσ)
      (by rw [N.map_trace, N.map_trace, htr]),
    Matrix.hockeyStick_one_eq_half_traceNorm hρ hσ htr, ← N.map_sub] at h1
  linarith

private lemma bddAbove_traceContractSet (N : QuantumChannel m n) :
    BddAbove { r : ℝ | ∃ ρ σ : Matrix m m ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ ≠ σ ∧
        r = Matrix.kyFanTraceNorm (N (ρ - σ)) / Matrix.kyFanTraceNorm (ρ - σ) } := by
  refine ⟨1, ?_⟩
  rintro r ⟨ρ, σ, hρ, hσ, hne, rfl⟩
  have hpos : 0 < Matrix.kyFanTraceNorm (ρ - σ) :=
    lt_of_le_of_ne (Matrix.kyFanTraceNorm_nonneg _) (Ne.symm fun h0 ↦
      hne (sub_eq_zero.mp (Matrix.kyFanTraceNorm_eq_zero_iff.mp h0)))
  rw [div_le_one hpos]
  exact N.traceNorm_map_sub_le hρ.isHermitian hσ.isHermitian (hρ.trace.trans hσ.trace.symm)

/-- The trace-distance contraction coefficient is nonnegative. -/
theorem traceContractCoeff_nonneg (N : QuantumChannel m n) : 0 ≤ traceContractCoeff N := by
  rw [traceContractCoeff_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨ρ, σ, -, -, -, rfl⟩
  exact div_nonneg (Matrix.kyFanTraceNorm_nonneg _) (Matrix.kyFanTraceNorm_nonneg _)

/-- The trace-distance contraction coefficient is at most $1$. -/
theorem traceContractCoeff_le_one (N : QuantumChannel m n) : traceContractCoeff N ≤ 1 := by
  rw [traceContractCoeff_def]
  by_cases hne : ({ r : ℝ | ∃ ρ σ : Matrix m m ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ ≠ σ ∧
        r = Matrix.kyFanTraceNorm (N (ρ - σ)) / Matrix.kyFanTraceNorm (ρ - σ) }).Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨ρ, σ, hρ, hσ, hne', rfl⟩
    have hpos : 0 < Matrix.kyFanTraceNorm (ρ - σ) :=
      lt_of_le_of_ne (Matrix.kyFanTraceNorm_nonneg _) (Ne.symm fun h0 ↦
        hne' (sub_eq_zero.mp (Matrix.kyFanTraceNorm_eq_zero_iff.mp h0)))
    rw [div_le_one hpos]
    exact N.traceNorm_map_sub_le hρ.isHermitian hσ.isHermitian (hρ.trace.trans hσ.trace.symm)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact zero_le_one

/-- Lower bound on `traceContractCoeff N` from any pair of distinct density matrices. -/
theorem le_traceContractCoeff_of_witness (N : QuantumChannel m n) {ρ σ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hne : ρ ≠ σ) :
    Matrix.kyFanTraceNorm (N (ρ - σ)) / Matrix.kyFanTraceNorm (ρ - σ) ≤ traceContractCoeff N :=
  le_csSup (bddAbove_traceContractSet N) ⟨ρ, σ, hρ, hσ, hne, rfl⟩

/-- Upper bound criterion for `traceContractCoeff N`: if $C \ge 0$ and
$\|\mathcal{N}(\rho - \sigma)\|_1 \le C \|\rho - \sigma\|_1$ for all distinct density matrices,
then $\eta_{\mathrm{tr}}(\mathcal{N}) \le C$. -/
theorem traceContractCoeff_le_of_bound (N : QuantumChannel m n) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ ρ σ : Matrix m m ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix → ρ ≠ σ →
      Matrix.kyFanTraceNorm (N (ρ - σ)) ≤ C * Matrix.kyFanTraceNorm (ρ - σ)) :
    traceContractCoeff N ≤ C := by
  rw [traceContractCoeff_def]
  by_cases hne : ({ r : ℝ | ∃ ρ σ : Matrix m m ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ ≠ σ ∧
        r = Matrix.kyFanTraceNorm (N (ρ - σ)) / Matrix.kyFanTraceNorm (ρ - σ) }).Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨ρ, σ, hρ, hσ, hne', rfl⟩
    have hpos : 0 < Matrix.kyFanTraceNorm (ρ - σ) :=
      lt_of_le_of_ne (Matrix.kyFanTraceNorm_nonneg _) (Ne.symm fun h0 ↦
        hne' (sub_eq_zero.mp (Matrix.kyFanTraceNorm_eq_zero_iff.mp h0)))
    exact (div_le_iff₀ hpos).mpr (hbound ρ σ hρ hσ hne')
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hC

/-- Fundamental trace-distance contraction inequality: for all density matrices $\rho, \sigma$,
$\|\mathcal{N}(\rho - \sigma)\|_1 \le \eta_{\mathrm{tr}}(\mathcal{N}) \, \|\rho - \sigma\|_1$. -/
theorem traceNorm_map_sub_le_traceContractCoeff (N : QuantumChannel m n) {ρ σ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    Matrix.kyFanTraceNorm (N (ρ - σ)) ≤ traceContractCoeff N * Matrix.kyFanTraceNorm (ρ - σ) := by
  rcases eq_or_ne ρ σ with rfl | hne
  · simp
  · have hpos : 0 < Matrix.kyFanTraceNorm (ρ - σ) :=
      lt_of_le_of_ne (Matrix.kyFanTraceNorm_nonneg _) (Ne.symm fun h0 ↦
        hne (sub_eq_zero.mp (Matrix.kyFanTraceNorm_eq_zero_iff.mp h0)))
    exact (div_le_iff₀ hpos).mp (le_traceContractCoeff_of_witness N hρ hσ hne)

/-- **Hockey–Stick contraction under `traceContractCoeff`**: for every $s \ge 1$ and all density
matrices $\rho, \sigma$,
$E_s(\mathcal{N}(\rho) \| \mathcal{N}(\sigma)) \le \eta_{\mathrm{tr}}(\mathcal{N}) \,
E_s(\rho \| \sigma)$. -/
theorem hockeyStick_le_mul_of_traceContractCoeff (N : QuantumChannel m n) {s : ℝ} (hs : 1 ≤ s)
    {ρ σ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    Matrix.hockeyStick s (N ρ) (N σ) ≤ traceContractCoeff N * Matrix.hockeyStick s ρ σ :=
  Matrix.hockeyStick_le_mul_of_traceNorm_le N
    (fun _ _ hρ' hσ' ↦ traceNorm_map_sub_le_traceContractCoeff N hρ' hσ') hs hρ hσ

/-- Submultiplicativity of `traceContractCoeff` under channel composition. -/
theorem traceContractCoeff_comp_le (N : QuantumChannel n k) (M : QuantumChannel m n) :
    traceContractCoeff (N.comp M) ≤ traceContractCoeff N * traceContractCoeff M := by
  refine traceContractCoeff_le_of_bound (N.comp M)
    (mul_nonneg (traceContractCoeff_nonneg N) (traceContractCoeff_nonneg M))
    fun ρ σ hρ hσ _ ↦ ?_
  rw [QuantumChannel.comp_apply, M.map_sub]
  calc Matrix.kyFanTraceNorm (N (M ρ - M σ))
      ≤ traceContractCoeff N * Matrix.kyFanTraceNorm (M ρ - M σ) :=
        traceNorm_map_sub_le_traceContractCoeff N (M.map_isDensityMatrix hρ)
          (M.map_isDensityMatrix hσ)
    _ = traceContractCoeff N * Matrix.kyFanTraceNorm (M (ρ - σ)) := by rw [M.map_sub]
    _ ≤ traceContractCoeff N * (traceContractCoeff M * Matrix.kyFanTraceNorm (ρ - σ)) :=
        mul_le_mul_of_nonneg_left (traceNorm_map_sub_le_traceContractCoeff M hρ hσ)
          (traceContractCoeff_nonneg N)
    _ = (traceContractCoeff N * traceContractCoeff M) * Matrix.kyFanTraceNorm (ρ - σ) := by ring

/-- **Dobrushin–Ruskai pure-state formula for `traceContractCoeff`**:
$\eta_{\mathrm{tr}}(\mathcal{N}) = \sup_{\psi, \varphi} \frac{1}{2}
\|\mathcal{N}(|\psi\rangle\langle\psi| - |\varphi\rangle\langle\varphi|)\|_1$ over unit vectors
$\psi, \varphi \in \mathbb{C}^m$, provided `Fintype.card m ≥ 2` (equivalently `Nontrivial m`). -/
theorem traceContractCoeff_eq_pure [Nontrivial m] (N : QuantumChannel m n) :
    traceContractCoeff N = sSup { r : ℝ | ∃ ψ φ : m → ℂ,
      star ψ ⬝ᵥ ψ = 1 ∧ star φ ⬝ᵥ φ = 1 ∧
        r = (1 / 2 : ℝ) *
          Matrix.kyFanTraceNorm
            (N (Matrix.vecMulVec ψ (star ψ) - Matrix.vecMulVec φ (star φ))) } := by
  let S := { r : ℝ | ∃ ψ φ : m → ℂ,
    star ψ ⬝ᵥ ψ = 1 ∧ star φ ⬝ᵥ φ = 1 ∧
      r = (1 / 2 : ℝ) *
        Matrix.kyFanTraceNorm (N (Matrix.vecMulVec ψ (star ψ) - Matrix.vecMulVec φ (star φ))) }
  obtain ⟨i₀⟩ : Nonempty m := inferInstance
  let e₀ : m → ℂ := fun i ↦ if i = i₀ then 1 else 0
  have he₀ : star e₀ ⬝ᵥ e₀ = 1 := by simp [e₀, dotProduct]
  have hS_ne : S.Nonempty := ⟨0, e₀, e₀, he₀, he₀, by simp⟩
  have hle_pure : ∀ r ∈ S, r ≤ traceContractCoeff N := by
    rintro r ⟨ψ, φ, hψ, hφ, rfl⟩
    have hPψ := (Matrix.isPureState_vecMulVec hψ).isDensityMatrix
    have hPφ := (Matrix.isPureState_vecMulVec hφ).isDensityMatrix
    calc (1 / 2 : ℝ) *
            Matrix.kyFanTraceNorm (N (Matrix.vecMulVec ψ (star ψ) - Matrix.vecMulVec φ (star φ)))
        ≤ (1 / 2 : ℝ) * (traceContractCoeff N *
            Matrix.kyFanTraceNorm (Matrix.vecMulVec ψ (star ψ) - Matrix.vecMulVec φ (star φ))) := by
          gcongr; exact traceNorm_map_sub_le_traceContractCoeff N hPψ hPφ
      _ = traceContractCoeff N *
            Matrix.hockeyStick 1 (Matrix.vecMulVec ψ (star ψ)) (Matrix.vecMulVec φ (star φ)) := by
          rw [Matrix.hockeyStick_one_eq_half_traceNorm hPψ.isHermitian hPφ.isHermitian
            (hPψ.trace.trans hPφ.trace.symm)]
          ring
      _ ≤ traceContractCoeff N * 1 :=
          mul_le_mul_of_nonneg_left
            ((Matrix.hockeyStick_le_trace_left zero_le_one
              hPψ.posSemidef hPφ.posSemidef).trans_eq hPψ.re_trace)
            (traceContractCoeff_nonneg N)
      _ = traceContractCoeff N := mul_one _
  have hS_bdd : BddAbove S := ⟨traceContractCoeff N, hle_pure⟩
  have hsSup_nn : 0 ≤ sSup S :=
    Real.sSup_nonneg fun r ⟨_, _, _, _, hr⟩ ↦
      hr ▸ mul_nonneg (by norm_num) (Matrix.kyFanTraceNorm_nonneg _)
  refine le_antisymm ?_ (csSup_le hS_ne hle_pure)
  refine traceContractCoeff_le_of_bound N hsSup_nn fun ρ σ hρ hσ _ ↦ ?_
  have hhs := Matrix.hockeyStick_le_mul_of_pure N le_rfl (C := sSup S) (fun ψ φ hψ hφ ↦ by
    have hPψ := (Matrix.isPureState_vecMulVec hψ).isDensityMatrix
    have hPφ := (Matrix.isPureState_vecMulVec hφ).isDensityMatrix
    have hmem : (1 / 2 : ℝ) * Matrix.kyFanTraceNorm
        (N (Matrix.vecMulVec ψ (star ψ) - Matrix.vecMulVec φ (star φ))) ∈ S :=
      ⟨ψ, φ, hψ, hφ, rfl⟩
    rw [Matrix.hockeyStick_one_eq_half_traceNorm (N.map_isHermitian hPψ.isHermitian)
      (N.map_isHermitian hPφ.isHermitian)
      (by rw [N.map_trace, N.map_trace, hPψ.trace, hPφ.trace]), ← N.map_sub]
    exact le_csSup hS_bdd hmem) hρ hσ
  rw [Matrix.hockeyStick_one_eq_half_traceNorm (N.map_isHermitian hρ.isHermitian)
      (N.map_isHermitian hσ.isHermitian)
      (by rw [N.map_trace, N.map_trace, hρ.trace, hσ.trace]),
    Matrix.hockeyStick_one_eq_half_traceNorm hρ.isHermitian hσ.isHermitian
      (hρ.trace.trans hσ.trace.symm), ← N.map_sub] at hhs
  linarith

end TraceContractCoeff

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- The identity qubit channel has trace-distance contraction coefficient equal to $1$. -/
theorem traceContractCoeff_id_fin_two :
    traceContractCoeff (QuantumChannel.id (Fin 2)) = 1 := by
  refine le_antisymm (traceContractCoeff_le_one _) ?_
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let σ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
  have hρ : ρ.IsDensityMatrix := Matrix.isPureState_single_fin_two.isDensityMatrix
  have hσ : σ.IsDensityMatrix := by
    let φ : Fin 2 → ℂ := fun i ↦ if i = 1 then 1 else 0
    have hφ : star φ ⬝ᵥ φ = 1 := by simp [φ, dotProduct]
    have heq : σ = Matrix.vecMulVec φ (star φ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [σ, φ, Matrix.vecMulVec_apply]
    exact heq ▸ (Matrix.isPureState_vecMulVec hφ).isDensityMatrix
  have hne : ρ ≠ σ := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [ρ, σ] at h00
  have hdiff : ρ - σ = !![((1 : ℝ) : ℂ), 0; star (0 : ℂ), -((1 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, σ]
  have htn : Matrix.kyFanTraceNorm (ρ - σ) = 2 := by
    rw [hdiff, Matrix.traceNorm_fin_two_traceless_hermitian]; norm_num
  have hw := le_traceContractCoeff_of_witness (QuantumChannel.id (Fin 2)) hρ hσ hne
  simpa [htn] using hw

/-- Any replacer channel on `Fin 2` has trace-distance contraction coefficient equal to $0$. -/
theorem traceContractCoeff_replacer_fin_two {τ : Matrix (Fin 2) (Fin 2) ℂ}
    (hτ : τ.IsDensityMatrix) :
    traceContractCoeff (QuantumChannel.replacer (m := Fin 2) τ hτ) = 0 := by
  refine le_antisymm ?_ (traceContractCoeff_nonneg _)
  refine traceContractCoeff_le_of_bound _ le_rfl fun ρ σ hρ hσ _ ↦ ?_
  have htr : (ρ - σ).trace = 0 := by
    rw [Matrix.trace_sub, hρ.trace, hσ.trace, sub_self]
  rw [QuantumChannel.replacer_apply, htr, zero_smul, Matrix.kyFanTraceNorm_zero, zero_mul]

/-- Non-tautology witness on `Fin 2`: there exists a qubit quantum channel whose trace-distance
contraction coefficient is strictly less than $1$. -/
theorem exists_traceContractCoeff_lt_one_fin_two :
    ∃ N : QuantumChannel (Fin 2) (Fin 2), traceContractCoeff N < 1 :=
  ⟨QuantumChannel.replacer _ Matrix.isDensityMatrix_maxMixed_fin_two,
    by rw [traceContractCoeff_replacer_fin_two]; norm_num⟩

end Witnesses

end InformationTheory
