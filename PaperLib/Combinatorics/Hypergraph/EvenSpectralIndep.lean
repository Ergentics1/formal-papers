module

public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.Combinatorics.Hypergraph.Transversal
public import PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity
public import PaperLib.LinearAlgebra.StructuredTensor.Eigenvalue
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import TauCeti.Combinatorics.Hypergraph.Basic
/-!
# Real $H$-Eigenvalues, $t$-Independence Numbers, and Even-Uniform Hoffman Bounds

Develops Qi's real $H$-eigenvalue Rayleigh theory on `Hypermatrix r V ℝ`, bridges order-`2`
symmetric matrices and simple graphs to `Matrix.IsHermitian.eigenvalues₀` and
`SimpleGraph.indepNum`, defines $t$-independent sets and signed adjacency tensors on
`Hypergraph V`, and proves Hoffman-type bounds (with equality characterizations) for
even-uniform hypergraphs.
-/

@[expose] public section
open scoped Finset Matrix
/-! ### Section 1: Real $H$-eigenvalues, Rayleigh theory, and order-`2` matrix bridge -/

namespace Hypermatrix
section RealHEigenvalues
/-- The real `ℓ_r` unit sphere `{x : V → ℝ | ∑ i : V, x i ^ r = 1}`. -/
def lpUnitSphere (r : ℕ) (V : Type*) [Fintype V] : Set (V → ℝ) := {x | ∑ i : V, x i ^ r = 1}
lemma lpUnitSphere_def (r : ℕ) (V : Type*) [Fintype V] :
    lpUnitSphere r V = {x : V → ℝ | ∑ i : V, x i ^ r = 1} := rfl
variable {r : ℕ} {V : Type*} [Fintype V]

@[simp, grind =] theorem mem_lpUnitSphere_iff {x : V → ℝ} :
    x ∈ lpUnitSphere r V ↔ ∑ i : V, x i ^ r = 1 := Iff.rfl

/-- `lam : ℝ` is a real $H$-eigenvalue of `A : Hypermatrix r V ℝ` if `A` admits a real
eigenvector `x : V → ℝ` with eigenvalue `lam`. -/
def IsHEigenvalue (A : Hypermatrix r V ℝ) (lam : ℝ) : Prop := ∃ x : V → ℝ, A.IsEigenvector lam x
lemma isHEigenvalue_def (A : Hypermatrix r V ℝ) (lam : ℝ) :
    A.IsHEigenvalue lam ↔ ∃ x : V → ℝ, A.IsEigenvector lam x := Iff.rfl

@[simp, grind =] theorem isHEigenvalue_iff (A : Hypermatrix r V ℝ) (lam : ℝ) :
    A.IsHEigenvalue lam ↔ ∃ x : V → ℝ, A.IsEigenvector lam x := Iff.rfl

/-- Real $H$-eigenvalues coincide with real eigenvalues of `A : Hypermatrix r V ℝ`. -/
theorem isHEigenvalue_iff_isEigenvalue (A : Hypermatrix r V ℝ) (lam : ℝ) :
    A.IsHEigenvalue lam ↔ A.IsEigenvalue lam := by rw [isHEigenvalue_iff, isEigenvalue_iff]

/-- The set of all real $H$-eigenvalues of `A : Hypermatrix r V ℝ`. -/
def hEigenvalueSet (A : Hypermatrix r V ℝ) : Set ℝ := {lam | A.IsHEigenvalue lam}
lemma hEigenvalueSet_def (A : Hypermatrix r V ℝ) :
    A.hEigenvalueSet = {lam | A.IsHEigenvalue lam} := rfl

@[simp, grind =] theorem mem_hEigenvalueSet_iff (A : Hypermatrix r V ℝ) (lam : ℝ) :
    lam ∈ A.hEigenvalueSet ↔ A.IsHEigenvalue lam := Iff.rfl

/-- The infimum (minimum for even-order symmetric tensors) of the real $H$-eigenvalues of `A`. -/
noncomputable def minHEigenvalue (A : Hypermatrix r V ℝ) : ℝ := sInf A.hEigenvalueSet
lemma minHEigenvalue_def (A : Hypermatrix r V ℝ) : A.minHEigenvalue = sInf A.hEigenvalueSet := rfl

private def idxEquiv {r n : ℕ} (e : V ≃ Fin n) : (Fin r → Fin n) ≃ (Fin r → V) :=
  Equiv.piCongrRight fun _ ↦ e.symm

private def toCubic {r n : ℕ} (e : V ≃ Fin n) (A : Hypermatrix r V ℝ) : CubicTensor r n ℝ :=
  fun idx ↦ A (e.symm ∘ idx)

omit [Fintype V] in
private lemma isSymmetric_toCubic {r n : ℕ} (e : V ≃ Fin n) {A : Hypermatrix r V ℝ}
    (hA : A.IsSymmetric) : (toCubic e A).IsSymmetric :=
  (CubicTensor.isSymmetric_iff _).mpr fun π idx ↦ (isSymmetric_iff A).mp hA π (e.symm ∘ idx)
private lemma mem_lpUnitSphere_comp_symm_iff {r n : ℕ} (e : V ≃ Fin n) (x : V → ℝ) :
    (x ∘ e.symm) ∈ CubicTensor.lpUnitSphere r n ↔ x ∈ lpUnitSphere r V := by
  rw [CubicTensor.mem_lpUnitSphere_iff, mem_lpUnitSphere_iff]
  exact Eq.congr_left (Equiv.sum_comp e.symm fun i ↦ x i ^ r)
private lemma homogForm_toCubic {r n : ℕ} (e : V ≃ Fin n) (A : Hypermatrix r V ℝ) (x : V → ℝ) :
    (toCubic e A).homogForm (x ∘ e.symm) = A.eval x :=
  (by rw [CubicTensor.homogForm_def, eval_def]; exact
    Equiv.sum_comp (idxEquiv e) fun m ↦ A m * ∏ j : Fin r, x (m j))
private lemma vecContract_toCubic {r n : ℕ} (hr : 1 ≤ r) (e : V ≃ Fin n)
    (A : Hypermatrix r V ℝ) (x : V → ℝ) :
    (toCubic e A).vecContract (x ∘ e.symm) = (A.contract x) ∘ e.symm := by
  classical
  funext j
  rw [CubicTensor.vecContract_apply_of_pos hr, Function.comp_apply, contract_apply_of_pos hr]
  refine (Finset.sum_congr rfl fun idx _ ↦ by
    simp only [idxEquiv, Equiv.piCongrRight_apply, Pi.map_apply, e.symm.apply_eq_iff_eq,
      toCubic, Function.comp_apply]
    rfl).trans (Equiv.sum_comp (idxEquiv e) fun m ↦
    if m ⟨0, hr⟩ = e.symm j then A m * ∏ k ∈ Finset.univ.erase ⟨0, hr⟩, x (m k) else 0)
private lemma isHEigenpair_toCubic_iff {r n : ℕ} (hr : 1 ≤ r) (e : V ≃ Fin n)
    (A : Hypermatrix r V ℝ) (lam : ℝ) (x : V → ℝ) :
    (toCubic e A).IsHEigenpair lam (x ∘ e.symm) ↔ A.IsEigenvector lam x := by
  rw [CubicTensor.isHEigenpair_iff, isEigenvector_iff, vecContract_toCubic hr]; exact and_congr
    ⟨fun h h0 ↦ h (by funext j; simp [h0]),
     fun h h0 ↦ h (funext fun i ↦ by simpa using congrFun h0 (e i))⟩
    ⟨fun h ↦ funext fun i ↦ by simpa [powVec_apply] using congrFun h (e i),
     fun h ↦ funext fun j ↦ by simpa [powVec_apply] using congrFun h (e.symm j)⟩
private lemma hEigenvalueSet_toCubic {r n : ℕ} (hr : 1 ≤ r) (e : V ≃ Fin n)
    (A : Hypermatrix r V ℝ) : (toCubic e A).hEigenvalueSet = A.hEigenvalueSet := by
  ext lam; rw [CubicTensor.mem_hEigenvalueSet_iff, CubicTensor.isHEigenvalue_iff,
    mem_hEigenvalueSet_iff, isHEigenvalue_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y ∘ e, (isHEigenpair_toCubic_iff hr e A lam (y ∘ e)).mp
      (by simpa [Function.comp_assoc] using hy)⟩,
    fun ⟨x, hx⟩ ↦ ⟨x ∘ e.symm, (isHEigenpair_toCubic_iff hr e A lam x).mpr hx⟩⟩
private lemma minHEigenvalue_toCubic {r n : ℕ} (hr : 1 ≤ r) (e : V ≃ Fin n)
    (A : Hypermatrix r V ℝ) : (toCubic e A).minHEigenvalue = A.minHEigenvalue := by
  rw [CubicTensor.minHEigenvalue_def, minHEigenvalue_def, hEigenvalueSet_toCubic hr e A]

/-- Qi's existence theorem for a minimum real $H$-eigenpair of an even-order symmetric hypermatrix
on a nonempty finite vertex type `V`. -/
theorem exists_min_isEigenvector [Nonempty V] (hr_even : Even r) (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hA : A.IsSymmetric) :
    ∃ x ∈ lpUnitSphere r V, A.IsEigenvector (A.eval x) x ∧
      ∀ y ∈ lpUnitSphere r V, A.eval x ≤ A.eval y := by
  let e := Fintype.equivFin V
  obtain ⟨y, hy, hpair, hmin⟩ := CubicTensor.exists_min_isHEigenpair hr_even hr
    Fintype.card_pos (isSymmetric_toCubic e hA)
  let x : V → ℝ := y ∘ e
  have hxy : x ∘ e.symm = y := funext fun j ↦ by simp [x]
  have hval : (toCubic e A).homogForm y = A.eval x := by rw [← hxy, homogForm_toCubic]
  refine ⟨x, (mem_lpUnitSphere_comp_symm_iff e x).mp (hxy ▸ hy),
    (isHEigenpair_toCubic_iff (by omega) e A (A.eval x) x).mp (by simpa [hxy, hval] using hpair),
    fun z hz ↦ ?_⟩
  rw [← hval, ← homogForm_toCubic e A z]
  exact hmin (z ∘ e.symm) ((mem_lpUnitSphere_comp_symm_iff e z).mpr hz)

/-- The minimum $H$-eigenvalue of an even-order symmetric hypermatrix (`2 ≤ r`, `[Nonempty V]`)
is attained as a real $H$-eigenvalue of `A`. -/
theorem minHEigenvalue_mem_hEigenvalueSet [Nonempty V] (hr_even : Even r) (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hA : A.IsSymmetric) : A.minHEigenvalue ∈ A.hEigenvalueSet := by
  let e := Fintype.equivFin V
  rw [← minHEigenvalue_toCubic (by omega) e A, ← hEigenvalueSet_toCubic (by omega) e A]
  exact CubicTensor.minHEigenvalue_mem_hEigenvalueSet hr_even hr Fintype.card_pos
    (isSymmetric_toCubic e hA)

/-- Variational characterization: for even `2 ≤ r`, `[Nonempty V]`, and symmetric `A`,
`A.minHEigenvalue` equals the infimum of `A.eval` on `lpUnitSphere r V`. -/
theorem minHEigenvalue_eq_sInf_lpUnitSphere [Nonempty V] (hr_even : Even r) (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hA : A.IsSymmetric) :
    A.minHEigenvalue = sInf (A.eval '' lpUnitSphere r V) := by
  let e := Fintype.equivFin V; rw [← minHEigenvalue_toCubic (by omega) e A,
    CubicTensor.minHEigenvalue_eq_sInf_lpUnitSphere hr_even hr Fintype.card_pos
      (isSymmetric_toCubic e hA)]
  congr 1; ext t; simp only [Set.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y ∘ e, (mem_lpUnitSphere_comp_symm_iff e (y ∘ e)).mp
    (by simpa [Function.comp_assoc] using hy), by
      rw [← h, ← homogForm_toCubic e A (y ∘ e)]; simp [Function.comp_assoc]⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x ∘ e.symm, (mem_lpUnitSphere_comp_symm_iff e x).mpr hx,
      (homogForm_toCubic e A x).trans h⟩⟩

/-- **Rayleigh inequality** for even-order symmetric hypermatrices (`2 ≤ r`, `[Nonempty V]`):
`A.minHEigenvalue * ∑ i, x i ^ r ≤ A.eval x` for every `x : V → ℝ`. -/
theorem minHEigenvalue_mul_sum_pow_le [Nonempty V] (hr_even : Even r) (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hA : A.IsSymmetric) (x : V → ℝ) :
    A.minHEigenvalue * (∑ i : V, x i ^ r) ≤ A.eval x := by
  let e := Fintype.equivFin V
  rw [← minHEigenvalue_toCubic (by omega) e A, ← Equiv.sum_comp e.symm (fun i ↦ x i ^ r),
    ← homogForm_toCubic e A x]
  exact CubicTensor.minHEigenvalue_mul_sum_pow_le hr_even hr Fintype.card_pos
    (isSymmetric_toCubic e hA) (x ∘ e.symm)

/-- Positive-semidefinite shifted form of the Rayleigh inequality. -/
theorem eval_sub_minHEigenvalue_smul_unitTensor_nonneg [Nonempty V] [DecidableEq V]
    (hr_even : Even r) (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hA : A.IsSymmetric) (x : V → ℝ) :
    0 ≤ (A - A.minHEigenvalue • unitTensor r V).eval x := by
  rw [eval_sub, eval_smul_left, eval_unitTensor (by omega)]
  exact sub_nonneg.mpr (minHEigenvalue_mul_sum_pow_le hr_even hr hA x)

/-- **Rayleigh equality characterization**: for even `2 ≤ r`, `[Nonempty V]`, symmetric `A`, and
nonzero `x : V → ℝ`, `A.eval x = A.minHEigenvalue * ∑ i, x i ^ r` if and only if `x` is an
eigenvector of `A` with eigenvalue `A.minHEigenvalue`. -/
theorem eval_eq_minHEigenvalue_mul_sum_pow_iff [Nonempty V] (hr_even : Even r) (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hA : A.IsSymmetric) {x : V → ℝ} (hx : x ≠ 0) :
    A.eval x = A.minHEigenvalue * (∑ i : V, x i ^ r) ↔ A.IsEigenvector A.minHEigenvalue x := by
  refine ⟨fun heq ↦ ?_, fun heig ↦ heig.eval_eq (by omega)⟩
  have hr0 : 0 < r := by omega
  obtain ⟨i₀, hi₀⟩ : ∃ i : V, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  have hs_pos : 0 < ∑ i : V, x i ^ r := Finset.sum_pos' (fun j _ ↦ hr_even.pow_nonneg (x j))
    ⟨i₀, Finset.mem_univ i₀, hr_even.pow_pos hi₀⟩
  let c : ℝ := ((∑ i : V, x i ^ r) ^ ((r : ℝ)⁻¹))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.rpow_pos_of_pos hs_pos _)
  have hc_pow : c ^ r = (∑ i : V, x i ^ r)⁻¹ := by
    simp only [c, inv_pow]; congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr0.ne'), Real.rpow_one]
  let y : V → ℝ := c • x
  have hy_sph : y ∈ lpUnitSphere r V := by
    simp [y, mul_pow, ← Finset.mul_sum, hc_pow, inv_mul_cancel₀ hs_pos.ne']
  have hy_eval : A.eval y = A.minHEigenvalue := by
    rw [show y = c • x from rfl, eval_smul_right, heq, hc_pow, mul_left_comm,
      inv_mul_cancel₀ hs_pos.ne', mul_one]
  let e := Fintype.equivFin V
  have hmin_y' : IsMinOn (toCubic e A).homogForm
      (CubicTensor.lpUnitSphere r (Fintype.card V)) (y ∘ e.symm) := fun z hz ↦ by
    let z₀ : V → ℝ := z ∘ e
    have hz₀_sph : z₀ ∈ lpUnitSphere r V := by
      rw [← mem_lpUnitSphere_comp_symm_iff e z₀]; simpa [z₀, Function.comp_assoc] using hz
    change (toCubic e A).homogForm (y ∘ e.symm) ≤ (toCubic e A).homogForm z
    rw [homogForm_toCubic, hy_eval, show (toCubic e A).homogForm z = A.eval z₀ from by
      rw [← homogForm_toCubic e A z₀]; simp [z₀, Function.comp_assoc]]
    simpa [mem_lpUnitSphere_iff.mp hz₀_sph] using minHEigenvalue_mul_sum_pow_le hr_even hr hA z₀
  have hpair := CubicTensor.isHEigenpair_of_isMinOn_lpUnitSphere hr_even hr
    (isSymmetric_toCubic e hA) ((mem_lpUnitSphere_comp_symm_iff e y).mpr hy_sph) hmin_y'
  rw [homogForm_toCubic, hy_eval, isHEigenpair_toCubic_iff (by omega) e A] at hpair
  rw [show x = c⁻¹ • y from funext fun i ↦ by simp [y, hc_pos.ne']]
  exact hpair.smul (by omega) (inv_ne_zero hc_pos.ne')

/-- Shifted Rayleigh equality characterization. -/
theorem eval_sub_minHEigenvalue_smul_unitTensor_eq_zero_iff [Nonempty V] [DecidableEq V]
    (hr_even : Even r) (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hA : A.IsSymmetric)
    {x : V → ℝ} (hx : x ≠ 0) :
    (A - A.minHEigenvalue • unitTensor r V).eval x = 0 ↔ A.IsEigenvector A.minHEigenvalue x := by
  rw [eval_sub, eval_smul_left, eval_unitTensor (by omega), sub_eq_zero,
    eval_eq_minHEigenvalue_mul_sum_pow_iff hr_even hr hA hx]
end RealHEigenvalues
section OrderTwoMatrixBridge
variable {V : Type*} {R : Type*}

/-- `ofMatrix M` is symmetric as an order-`2` hypermatrix if and only if `M` is symmetric. -/
theorem isSymmetric_ofMatrix_iff (M : Matrix V V R) : (ofMatrix M).IsSymmetric ↔ M.IsSymm := by
  rw [isSymmetric_iff]; refine ⟨fun h ↦ ?_, fun h σ idx ↦ ?_⟩
  · ext i j; simpa [ofMatrix_apply, Matrix.transpose_apply] using
      h (Equiv.swap (0 : Fin 2) 1) ![i, j]
  · simp only [ofMatrix_apply, Function.comp_apply]; have h0 := (σ 0).isLt; have h1 := (σ 1).isLt
    have hne : (σ 0).val ≠ (σ 1).val := fun e ↦ absurd (σ.injective (Fin.ext e)) (by decide)
    rcases (by omega : (σ 0).val = 0 ∨ (σ 0).val = 1) with hv | hv
    · rw [show σ 0 = 0 from Fin.ext hv, show σ 1 = 1 from Fin.ext (by omega)]
    · rw [show σ 0 = 1 from Fin.ext hv, show σ 1 = 0 from Fin.ext (by omega)]
      exact Matrix.IsSymm.apply h (idx 0) (idx 1)

/-- Evaluating `ofMatrix M` on `x` equals the quadratic form `x ⬝ᵥ (M *ᵥ x)`. -/
@[simp] theorem eval_ofMatrix [Fintype V] [CommSemiring R] (M : Matrix V V R) (x : V → R) :
    eval (ofMatrix M) x = x ⬝ᵥ (M *ᵥ x) := by
  rw [eval_eq_sum_mul_contract (by decide), contract_ofMatrix, dotProduct]

/-- For a real symmetric matrix `M` on a nonempty finite vertex type `V`, the minimum
$H$-eigenvalue of `ofMatrix M` equals the least eigenvalue of `M`. -/
theorem minHEigenvalue_ofMatrix_eq [Fintype V] [DecidableEq V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) :
    (ofMatrix M).minHEigenvalue = (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
  let hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  let eCard := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let idxLast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  let j₀ : V := eCard idxLast; let lam₀ : ℝ := hH.eigenvalues₀ idxLast
  have hj₀_eig : hH.eigenvalues j₀ = lam₀ := congrArg hH.eigenvalues₀ (eCard.symm_apply_apply _)
  let v₀ : V → ℝ := ⇑(hH.eigenvectorBasis j₀)
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦
    hH.eigenvectorBasis.orthonormal.ne_zero j₀ (PiLp.ext fun k ↦ congrFun h0 k)
  have hv₀_mul : M *ᵥ v₀ = lam₀ • v₀ := by simpa [v₀, hj₀_eig] using hH.mulVec_eigenvectorBasis j₀
  have hmem : lam₀ ∈ (ofMatrix M).hEigenvalueSet :=
    ⟨v₀, hv₀_ne, by rw [contract_ofMatrix, hv₀_mul, show (2 : ℕ) - 1 = 1 from rfl, powVec_one_exp]⟩
  have hle_eig : ∀ μ ∈ (ofMatrix M).hEigenvalueSet, lam₀ ≤ μ := by
    rintro μ ⟨x, hx_ne, hx_eq⟩
    rw [contract_ofMatrix, show (2 : ℕ) - 1 = 1 from rfl, powVec_one_exp] at hx_eq
    let U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ); let y : V → ℝ := star U *ᵥ x
    have hUy : U *ᵥ y = x := by simp [y, U, Matrix.mulVec_mulVec]
    have hy_ne : y ≠ 0 := fun hy0 ↦ hx_ne (by simpa [hy0, Matrix.mulVec_zero] using hUy.symm)
    have hdiag : Matrix.diagonal hH.eigenvalues *ᵥ y = μ • y := by
      have hspec : star U * M * U = Matrix.diagonal hH.eigenvalues := by
        simpa [U, Unitary.conjStarAlgAut_apply] using hH.conjStarAlgAut_star_eigenvectorUnitary
      rw [← hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUy, hx_eq, Matrix.mulVec_smul]
    obtain ⟨i, hi⟩ : ∃ i : V, y i ≠ 0 := by by_contra h; push Not at h; exact hy_ne (funext h)
    have hi_eq := congrFun hdiag i
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi_eq
    rw [mul_right_cancel₀ hi hi_eq.symm]
    exact hH.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (eCard.symm i).isLt)
  exact le_antisymm (csInf_le ⟨lam₀, hle_eig⟩ hmem) (le_csInf ⟨lam₀, hmem⟩ hle_eig)
end OrderTwoMatrixBridge
end Hypermatrix
/-! ### Section 2: Hypergraph minimum $H$-eigenvalue, $t$-independence, and signed adjacency tensors
-/

namespace Hypergraph
section MinHEigenvalueAndGraphBridge
/-- The minimum real $H$-eigenvalue of the order-`r` adjacency tensor `H.adjTensor r`. -/
noncomputable def minHEigenvalue {V : Type*} [Fintype V] (r : ℕ) (H : Hypergraph V) : ℝ :=
  (H.adjTensor r).minHEigenvalue
lemma minHEigenvalue_def {V : Type*} [Fintype V] (r : ℕ) (H : Hypergraph V) :
    H.minHEigenvalue r = (H.adjTensor r).minHEigenvalue := rfl

/-- For a finite simple graph `G`, `(G.toUniformHypergraph.toHypergraph).adjTensor 2` equals
`Hypermatrix.ofMatrix (G.adjMatrix ℝ)`. -/
theorem adjTensor_toUniformHypergraph_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.toUniformHypergraph.toHypergraph).adjTensor 2 = Hypermatrix.ofMatrix (G.adjMatrix ℝ) := by
  funext idx; rw [adjTensor_apply, Hypermatrix.ofMatrix_apply, SimpleGraph.adjMatrix_apply]
  have hrange : Set.range idx = (({idx 0, idx 1} : Finset V) : Set V) := by
    ext v; simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.exists_fin_two, eq_comm]
  rw [hrange, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
    SimpleGraph.insert_mem_toUniformHypergraph_edges]; simp

/-- For a finite simple graph `G` on a nonempty vertex type `V`, the order-`2` minimum
$H$-eigenvalue of `(G.toUniformHypergraph).toHypergraph` equals the least adjacency eigenvalue of
`G`. -/
theorem minHEigenvalue_toUniformHypergraph_two {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.toUniformHypergraph.toHypergraph).minHEigenvalue 2 =
      (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
  rw [minHEigenvalue_def, adjTensor_toUniformHypergraph_two,
    Hypermatrix.minHEigenvalue_ofMatrix_eq (G.isSymm_adjMatrix (α := ℝ))]
end MinHEigenvalueAndGraphBridge
section TIndependence
variable {V : Type*}

/-- A subset `S : Set V` is a *$t$-independent set* of `H` if `S ⊆ V(H)` and every hyperedge
`e ∈ E(H)` intersects `S` in either `0` or `t` vertices. -/
def IsTIndepSet (H : Hypergraph V) (t : ℕ) (S : Set V) : Prop :=
  S ⊆ V(H) ∧ ∀ e ∈ E(H), (e ∩ S).ncard = 0 ∨ (e ∩ S).ncard = t
lemma isTIndepSet_def (H : Hypergraph V) (t : ℕ) (S : Set V) :
    H.IsTIndepSet t S ↔ S ⊆ V(H) ∧ ∀ e ∈ E(H), (e ∩ S).ncard = 0 ∨ (e ∩ S).ncard = t := Iff.rfl

@[simp, grind =] theorem isTIndepSet_iff (H : Hypergraph V) (t : ℕ) (S : Set V) :
    H.IsTIndepSet t S ↔ S ⊆ V(H) ∧ ∀ e ∈ E(H), (e ∩ S).ncard = 0 ∨ (e ∩ S).ncard = t := Iff.rfl

theorem empty_isTIndepSet (H : Hypergraph V) (t : ℕ) : H.IsTIndepSet t ∅ := by
  simp [isTIndepSet_iff]
theorem IsTIndepSet.subset_vertexSet {H : Hypergraph V} {t : ℕ} {S : Set V}
    (hS : H.IsTIndepSet t S) : S ⊆ V(H) := hS.1
theorem IsTIndepSet.ncard_inter_eq_zero_or {H : Hypergraph V} {t : ℕ} {S : Set V}
    (hS : H.IsTIndepSet t S) {e : Set V} (he : e ∈ E(H)) :
    (e ∩ S).ncard = 0 ∨ (e ∩ S).ncard = t := hS.2 e he

/-- The *$t$-independence number* `α_t(H)` of `H`. -/
noncomputable def tIndepNum (H : Hypergraph V) (t : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ S : Set V, H.IsTIndepSet t S ∧ S.ncard = c}
lemma tIndepNum_def (H : Hypergraph V) (t : ℕ) :
    H.tIndepNum t = sSup {c : ℕ | ∃ S : Set V, H.IsTIndepSet t S ∧ S.ncard = c} := rfl

/-- When `V(H)` is finite, `H.tIndepNum t ≤ H.order`. -/
theorem tIndepNum_le_order {H : Hypergraph V} (hV : V(H).Finite) (t : ℕ) :
    H.tIndepNum t ≤ H.order :=
  csSup_le ⟨0, ∅, empty_isTIndepSet H t, Set.ncard_empty V⟩ fun _ ⟨_, hS, hc⟩ ↦
    hc ▸ Set.ncard_le_ncard hS.subset_vertexSet hV

/-- When `V(H)` is finite, every `t`-independent set `S` satisfies `S.ncard ≤ H.tIndepNum t`. -/
theorem ncard_le_tIndepNum_of_isTIndepSet {H : Hypergraph V} (hV : V(H).Finite) {t : ℕ}
    {S : Set V} (hS : H.IsTIndepSet t S) : S.ncard ≤ H.tIndepNum t :=
  le_csSup ⟨H.order, fun _ ⟨_, hT, hc⟩ ↦ hc ▸ Set.ncard_le_ncard hT.subset_vertexSet hV⟩
    ⟨S, hS, rfl⟩

/-- When `V(H)` is finite, there exists a `t`-independent set attaining `H.tIndepNum t`. -/
theorem exists_isTIndepSet_ncard_eq_tIndepNum {H : Hypergraph V} (hV : V(H).Finite) (t : ℕ) :
    ∃ S : Set V, H.IsTIndepSet t S ∧ S.ncard = H.tIndepNum t :=
  Nat.sSup_mem (s := {c : ℕ | ∃ S : Set V, H.IsTIndepSet t S ∧ S.ncard = c})
    ⟨0, ∅, empty_isTIndepSet H t, Set.ncard_empty V⟩
    ⟨H.order, fun _ ⟨_, hT, hc⟩ ↦ hc ▸ Set.ncard_le_ncard hT.subset_vertexSet hV⟩

/-- Every `1`-independent set of a `k`-uniform hypergraph (`2 ≤ k`) is a strong independent set. -/
theorem IsTIndepSet.isStrongIndep {H : Hypergraph V} {k : ℕ} (_hk : 2 ≤ k) (hU : H.IsUniform k)
    {S : Set V} (hS : H.IsTIndepSet 1 S) : H.IsStrongIndep S := by
  rw [isStrongIndep_iff]; intro e he
  have : Finite (e ∩ S : Set V) := ((hU.finite_of_mem he).subset Set.inter_subset_left).to_subtype
  have hc := hS.ncard_inter_eq_zero_or he
  exact Set.ncard_le_one_iff_subsingleton.mp (by omega)

/-- For `2`-uniform hypergraphs, `1`-independent sets contained in `V(H)` coincide with strong
independent sets. -/
theorem isTIndepSet_one_iff_isStrongIndep_of_isUniform_two {H : Hypergraph V}
    (hU : H.IsUniform 2) {S : Set V} (hSV : S ⊆ V(H)) :
    H.IsTIndepSet 1 S ↔ H.IsStrongIndep S := by
  refine ⟨fun hS ↦ hS.isStrongIndep le_rfl hU, fun hS ↦ ⟨hSV, fun e he ↦ ?_⟩⟩
  have : Finite (e ∩ S : Set V) := ((hU.finite_of_mem he).subset Set.inter_subset_left).to_subtype
  have hle : (e ∩ S).ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr (hS e he)
  omega

/-- For a finite simple graph `G`, `1`-independent sets of `(G.toUniformHypergraph).toHypergraph`
are exactly the independent sets of `G`. -/
theorem isTIndepSet_toUniformHypergraph_one_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V} :
    (G.toUniformHypergraph.toHypergraph).IsTIndepSet 1 S ↔ G.IsIndepSet S := by
  rw [isTIndepSet_one_iff_isStrongIndep_of_isUniform_two
    G.toUniformHypergraph.isUniform_toHypergraph (by simp),
    (G.toUniformHypergraph.isUniform_toHypergraph).isStrongIndep_iff_isWeakIndep,
    isWeakIndep_iff, SimpleGraph.isIndepSet_iff]
  refine ⟨fun h u hu v hv huv hadj ↦ ?_, fun h s hs heS ↦ ?_⟩
  · have hmem : (({u, v} : Finset V) : Set V) ∈ E(G.toUniformHypergraph.toHypergraph) := by
      rw [TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet]
      exact SimpleGraph.insert_mem_toUniformHypergraph_edges.2 hadj
    exact h _ hmem fun x hx ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
  · rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at hs
    rcases hs with ⟨e, he, rfl⟩
    obtain ⟨u, v, -, rfl⟩ := Finset.card_eq_two.1 (G.toUniformHypergraph.edge_card e he)
    have hadj : G.Adj u v := SimpleGraph.insert_mem_toUniformHypergraph_edges.1 he
    exact h (heS (by simp)) (heS (by simp)) hadj.ne hadj

/-- For a finite simple graph `G`, `(G.toUniformHypergraph.toHypergraph).tIndepNum 1 = G.indepNum`.
-/
theorem tIndepNum_toUniformHypergraph_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.toUniformHypergraph.toHypergraph).tIndepNum 1 = G.indepNum := by
  classical
  have hV : V(G.toUniformHypergraph.toHypergraph).Finite := Set.toFinite _
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := exists_isTIndepSet_ncard_eq_tIndepNum hV 1
    let s : Finset V := (Set.toFinite S).toFinset
    have hs_indep : G.IsIndepSet (s : Set V) := by
      rw [Set.Finite.coe_toFinset]; exact (isTIndepSet_toUniformHypergraph_one_iff G).mp hS
    rw [← hcard, ← Set.Finite.coe_toFinset (Set.toFinite S), Set.ncard_coe_finset]
    exact hs_indep.card_le_indepNum
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    have hle := ncard_le_tIndepNum_of_isTIndepSet hV
      ((isTIndepSet_toUniformHypergraph_one_iff G).mpr hs.isIndepSet)
    rwa [Set.ncard_coe_finset, hs.card_eq] at hle
end TIndependence
section SignedAdjTensor
variable {V : Type*}

/-- A symmetric order-`k` real hypermatrix `A` is a *signed adjacency tensor* of `H` if
`|A m| = 1 / (k - 1)!` whenever `Set.range m ∈ E(H)` and `A m = 0` otherwise. -/
def IsSignedAdjTensor (k : ℕ) (H : Hypergraph V) (A : Hypermatrix k V ℝ) : Prop :=
  A.IsSymmetric ∧ ∀ m : Fin k → V,
    (Set.range m ∈ E(H) → |A m| = 1 / ((k - 1).factorial : ℝ)) ∧ (Set.range m ∉ E(H) → A m = 0)
lemma isSignedAdjTensor_def (k : ℕ) (H : Hypergraph V) (A : Hypermatrix k V ℝ) :
    H.IsSignedAdjTensor k A ↔ A.IsSymmetric ∧ ∀ m : Fin k → V,
      (Set.range m ∈ E(H) → |A m| = 1 / ((k - 1).factorial : ℝ)) ∧
        (Set.range m ∉ E(H) → A m = 0) := Iff.rfl

@[simp, grind =] theorem isSignedAdjTensor_iff (k : ℕ) (H : Hypergraph V)
    (A : Hypermatrix k V ℝ) :
    H.IsSignedAdjTensor k A ↔ A.IsSymmetric ∧ ∀ m : Fin k → V,
      (Set.range m ∈ E(H) → |A m| = 1 / ((k - 1).factorial : ℝ)) ∧
        (Set.range m ∉ E(H) → A m = 0) := Iff.rfl

/-- The set `𝒮(H)` of all order-`k` signed adjacency tensors of `H`. -/
def signedAdjTensors (k : ℕ) (H : Hypergraph V) : Set (Hypermatrix k V ℝ) :=
  {A | H.IsSignedAdjTensor k A}
lemma signedAdjTensors_def (k : ℕ) (H : Hypergraph V) :
    H.signedAdjTensors k = {A | H.IsSignedAdjTensor k A} := rfl

@[simp, grind =] theorem mem_signedAdjTensors_iff (k : ℕ) (H : Hypergraph V)
    (A : Hypermatrix k V ℝ) : A ∈ H.signedAdjTensors k ↔ H.IsSignedAdjTensor k A := Iff.rfl

/-- The Cooper–Dutle adjacency tensor `H.adjTensor k` is a signed adjacency tensor of `H`. -/
theorem isSignedAdjTensor_adjTensor (k : ℕ) (H : Hypergraph V) :
    H.IsSignedAdjTensor k (H.adjTensor k) := by
  classical
  refine ⟨H.isSymmetric_adjTensor k, fun m ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩⟩
  · simp [adjTensor_apply, hm]
  · simp [adjTensor_apply, hm]
theorem adjTensor_mem_signedAdjTensors (k : ℕ) (H : Hypergraph V) :
    H.adjTensor k ∈ H.signedAdjTensors k := H.isSignedAdjTensor_adjTensor k

/-- Exact entrywise absolute-value formula for any signed adjacency tensor `A` of `H`. -/
theorem IsSignedAdjTensor.abs_apply_eq {k : ℕ} {H : Hypergraph V} {A : Hypermatrix k V ℝ}
    (hA : H.IsSignedAdjTensor k A) (m : Fin k → V) :
    |A m| = by
      classical exact if Set.range m ∈ E(H) then 1 / ((k - 1).factorial : ℝ) else 0 := by
  classical split_ifs with hm
  · exact (hA.2 m).1 hm
  · rw [(hA.2 m).2 hm, abs_zero]
private lemma injective_of_range_eq_finset {k : ℕ} {s : Finset V} (hs : #s = k)
    {m : Fin k → V} (hm : Set.range m = (s : Set V)) : Function.Injective m := by
  let f : Fin k → s := fun j ↦ ⟨m j, Finset.mem_coe.mp (hm ▸ Set.mem_range_self j)⟩
  have hsurj : Function.Surjective f := fun ⟨v, hv⟩ ↦ by
    obtain ⟨j, hj⟩ := hm.symm ▸ Finset.mem_coe.mpr hv; exact ⟨j, Subtype.ext hj⟩
  exact fun _ _ h ↦ (((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, by simp [hs]⟩).1
    (Subtype.ext h))
private lemma card_tuples_range_eq [Fintype V] {k : ℕ} (t : Finset V) (ht : #t = k) :
    #(by classical exact Finset.univ.filter (fun m : Fin k → V ↦ Set.range m = (t : Set V))) =
      k.factorial := by
  classical
  have heq : (Finset.univ.filter (fun m : Fin k → V ↦ Set.range m = (t : Set V))).card =
      Fintype.card (Fin k ≃ t) := Finset.card_bij
    (fun m hm ↦ Equiv.ofBijective
      (fun j ↦ ⟨m j, Finset.mem_coe.mp ((Finset.mem_filter.mp hm).2 ▸ Set.mem_range_self j)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h ↦ injective_of_range_eq_finset ht (Finset.mem_filter.mp hm).2
          (congrArg Subtype.val h), by simp [ht]⟩))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ funext fun j ↦ congrArg Subtype.val (Equiv.congr_fun h j))
    (fun e _ ↦ ⟨fun j ↦ (e j : V), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      ext v; exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2,
        fun hv ↦ ⟨e.symm ⟨v, Finset.mem_coe.mp hv⟩, by simp⟩⟩⟩, by ext j; rfl⟩)
  rw [heq, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [ht])), Fintype.card_fin]
private lemma prod_comp_of_range_eq_finset {k : ℕ} {t : Finset V} (ht : #t = k)
    {m : Fin k → V} (hm : Set.range m = (t : Set V)) (x : V → ℝ) :
    ∏ j : Fin k, x (m j) = ∏ v ∈ t, x v :=
  Finset.prod_bij (fun j _ ↦ m j) (fun j _ ↦ Finset.mem_coe.mp (hm ▸ Set.mem_range_self j))
    (fun _ _ _ _ h ↦ injective_of_range_eq_finset ht hm h)
    (fun v hv ↦ by
      obtain ⟨j, hj⟩ := hm.symm ▸ Finset.mem_coe.mpr hv; exact ⟨j, Finset.mem_univ _, hj⟩)
    (fun _ _ ↦ rfl)
private lemma exists_mem_edgeFinset_of_size_pos [Fintype V] {H : Hypergraph V} (hm : 1 ≤ H.size) :
    ∃ e ∈ H.edgeFinset, True := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [H.card_edgeFinset]; exact hm); exact ⟨e, he, trivial⟩
private lemma nonempty_of_uniform_size_pos {k : ℕ} (hk : 1 ≤ k) {H : Hypergraph V}
    (hU : H.IsUniform k) (hm : 1 ≤ H.size) : Nonempty V := by
  obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by rw [← size_def]; omega : E(H).ncard ≠ 0)
  obtain ⟨v, _⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hU.ncard_eq he]; omega : e.ncard ≠ 0)
  exact ⟨v⟩
private lemma const_on_range_eq {k : ℕ} {A : Hypermatrix k V ℝ} (hA : A.IsSymmetric)
    {s : Finset V} (hs : #s = k) {m₁ m₂ : Fin k → V}
    (hm₁ : Set.range m₁ = (s : Set V)) (hm₂ : Set.range m₂ = (s : Set V)) : A m₁ = A m₂ := by
  let mkEquiv := fun (m : Fin k → V) (hm : Set.range m = (s : Set V)) ↦ Equiv.ofBijective
    (fun j ↦ ⟨m j, Finset.mem_coe.mp (hm ▸ Set.mem_range_self j)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ injective_of_range_eq_finset hs hm (congrArg Subtype.val h), by simp [hs]⟩)
  let f₁ := mkEquiv m₁ hm₁; let f₂ := mkEquiv m₂ hm₂
  rw [show m₂ = m₁ ∘ (f₂.trans f₁.symm) from funext fun j ↦
    (congrArg Subtype.val (f₁.apply_symm_apply (f₂ j))).symm]
  exact ((Hypermatrix.isSymmetric_iff A).mp hA (f₂.trans f₁.symm) m₁).symm
private lemma factorial_mul_inv_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) * (1 / ((k - 1).factorial : ℝ)) = (k : ℝ) := by
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hk
  have hne : ((k'.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k')
  rw [hk', Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; field_simp [hne]

/-- Every signed adjacency tensor `A` of a nonempty `k`-uniform hypergraph of even order `k ≥ 2`
satisfies `A.minHEigenvalue ≤ -1`. -/
theorem IsSignedAdjTensor.minHEigenvalue_le_neg_one [Fintype V] {k : ℕ} (hk_even : Even k)
    (hk : 2 ≤ k) {H : Hypergraph V} (hU : H.IsUniform k) (hm : 1 ≤ H.size)
    {A : Hypermatrix k V ℝ} (hA : H.IsSignedAdjTensor k A) : A.minHEigenvalue ≤ -1 := by
  classical
  have : Nonempty V := nonempty_of_uniform_size_pos (by omega) hU hm
  obtain ⟨e, he, -⟩ := exists_mem_edgeFinset_of_size_pos hm
  have hcard_e : #e = k := hU.card_eq_of_mem_edgeFinset he
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < #e)
  let eqv : Fin k ≃ e := (Fintype.equivFinOfCardEq (by simp [hcard_e])).symm
  let m₀ : Fin k → V := fun j ↦ (eqv j : V)
  have hm₀ : Set.range m₀ = (e : Set V) := by
    ext v; exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eqv j).2,
      fun hv ↦ ⟨eqv.symm ⟨v, Finset.mem_coe.mp hv⟩, by simp [m₀]⟩⟩
  have hc₀_abs : |A m₀| = 1 / ((k - 1).factorial : ℝ) :=
    (hA.2 m₀).1 (hm₀.symm ▸ mem_edgeFinset.mp he)
  let sgn : ℝ := if 0 ≤ A m₀ then -1 else 1
  let x : V → ℝ := fun v ↦ if v ∈ e then (if v = v₀ then sgn else 1) else 0
  have hsum_pow : ∑ v : V, x v ^ k = (k : ℝ) := by
    have hterm : ∀ v : V, x v ^ k = if v ∈ e then (1 : ℝ) else 0 := fun v ↦ by
      by_cases hve : v ∈ e
      · by_cases hvv₀ : v = v₀
        · subst hvv₀; rcases le_or_gt 0 (A m₀) with hge | hlt
          · simp [x, hve, sgn, hge, hk_even.neg_one_pow]
          · simp [x, hve, sgn, not_le.mpr hlt]
        · simp [x, hve, hvv₀]
      · simp [x, hve, zero_pow (by omega : k ≠ 0)]
    simp_rw [hterm]; simp [hcard_e]
  have hprod_e : ∏ v ∈ e, x v = sgn := by
    rw [← Finset.mul_prod_erase e x hv₀, Finset.prod_eq_one fun v hv ↦ by
      rcases Finset.mem_erase.mp hv with ⟨hne, hve⟩; simp [x, hve, hne]]
    simp [x, hv₀]
  have hprod_eq : A m₀ * sgn = -(1 / ((k - 1).factorial : ℝ)) := by
    rcases le_or_gt 0 (A m₀) with hge | hlt
    · rw [abs_of_nonneg hge] at hc₀_abs; simp [sgn, hc₀_abs]
    · rw [abs_of_neg hlt] at hc₀_abs; simp only [sgn, not_le.mpr hlt, ↓reduceIte, mul_one]; linarith
  have heval : A.eval x = -(k : ℝ) := by
    rw [Hypermatrix.eval_def]
    let T := Finset.univ.filter fun m : Fin k → V ↦ Set.range m = (e : Set V)
    have hzero : ∀ m ∈ Finset.univ, m ∉ T → A m * ∏ j : Fin k, x (m j) = 0 := fun m _ hmT ↦ by
      have hne_range : Set.range m ≠ (e : Set V) := by simpa [T] using hmT
      by_cases hsub : Set.range m ⊆ (e : Set V)
      · rw [(hA.2 m).2 fun hmE ↦ hne_range <| Set.eq_of_subset_of_ncard_le hsub
          (by rw [Set.ncard_coe_finset, hcard_e, hU.ncard_eq hmE]) (Finset.finite_toSet e),
          zero_mul]
      · rw [Set.not_subset] at hsub; obtain ⟨v, ⟨j₀, rfl⟩, hve⟩ := hsub
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [x, Finset.mem_coe.not.mp hve]),
          mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ T) hzero, Finset.sum_congr rfl fun m hmT ↦ by
        have hm_range : Set.range m = (e : Set V) := (Finset.mem_filter.mp hmT).2
        rw [const_on_range_eq hA.1 hcard_e hm_range hm₀,
          prod_comp_of_range_eq_finset hcard_e hm_range x, hprod_e, hprod_eq],
      Finset.sum_const, card_tuples_range_eq e hcard_e, nsmul_eq_mul, mul_neg,
      ← factorial_mul_inv_sub_one (by omega : 1 ≤ k)]
  have hle := A.minHEigenvalue_mul_sum_pow_le hk_even hk hA.1 x; rw [hsum_pow, heval] at hle
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega); nlinarith

/-- For any nonempty `k`-uniform hypergraph of even order `k ≥ 2`, `H.minHEigenvalue k ≤ -1`. -/
theorem minHEigenvalue_le_neg_one [Fintype V] {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k)
    {H : Hypergraph V} (hU : H.IsUniform k) (hm : 1 ≤ H.size) : H.minHEigenvalue k ≤ -1 :=
  (H.isSignedAdjTensor_adjTensor k).minHEigenvalue_le_neg_one hk_even hk hU hm

/-- For any nonempty `k`-uniform hypergraph of even order `k ≥ 2`, `H.minHEigenvalue k < 0`. -/
theorem minHEigenvalue_lt_zero [Fintype V] {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k)
    {H : Hypergraph V} (hU : H.IsUniform k) (hm : 1 ≤ H.size) : H.minHEigenvalue k < 0 :=
  lt_of_le_of_lt (H.minHEigenvalue_le_neg_one hk_even hk hU hm) (by norm_num)
end SignedAdjTensor
/-! ### Section 3: Hoffman-type bounds for even-uniform hypergraphs -/
section HoffmanBounds
section Helpers
variable {V : Type*}
private lemma card_filter_inter_eq_t_of_nonempty {H : Hypergraph V} {t : ℕ} {S : Set V}
    [DecidablePred (· ∈ S)] (hS : H.IsTIndepSet t S) {e : Finset V} (he : (e : Set V) ∈ E(H))
    (hne : ((e : Set V) ∩ S).Nonempty) : #(e.filter (· ∈ S)) = t := by
  have hnc := hS.ncard_inter_eq_zero_or he
  rw [show ((e : Set V) ∩ S) = ((e.filter (· ∈ S) : Finset V) : Set V) by ext v; simp,
    Set.ncard_coe_finset] at hnc
  rcases hnc with h0 | ht_eq
  · obtain ⟨v, hv1, hv2⟩ := hne
    have hmem : v ∈ e.filter (· ∈ S) := Finset.mem_filter.mpr ⟨hv1, hv2⟩
    rw [Finset.card_eq_zero.mp h0] at hmem; simp at hmem
  · exact ht_eq
private lemma prod_ite_eq_of_filter_card {s : Finset V} {S : Set V} [DecidablePred (· ∈ S)]
    {k₁ k₂ : ℕ} (hk₁ : #(s.filter (· ∈ S)) = k₁) (hk₂ : #s = k₁ + k₂) (c b : ℝ) :
    ∏ v ∈ s, (if v ∈ S then c else b) = c ^ k₁ * b ^ k₂ := by
  have hnot : #(s.filter (· ∉ S)) = k₂ := by
    have := Finset.card_filter_add_card_filter_not (s := s) (· ∈ S); omega
  rw [← Finset.prod_filter_mul_prod_filter_not s (· ∈ S)]
  have hc1 : ∀ v ∈ s.filter (· ∈ S), (if v ∈ S then c else b) = c := fun v hv ↦ by
    simp [(Finset.mem_filter.mp hv).2]
  have hc2 : ∀ v ∈ s.filter (· ∉ S), (if v ∈ S then c else b) = b := fun v hv ↦ by
    simp [(Finset.mem_filter.mp hv).2]
  rw [Finset.prod_congr rfl hc1, Finset.prod_const, hk₁, Finset.prod_congr rfl hc2,
    Finset.prod_const, hnot]
private lemma prod_erase_ite_eq [DecidableEq V] {k t : ℕ} {H : Hypergraph V} (ht : 1 ≤ t)
    (htk : t < k) (hU : H.IsUniform k) {S : Set V} [DecidablePred (· ∈ S)] {e : Finset V}
    (heE : (e : Set V) ∈ E(H)) {i : V} (hi_e : i ∈ e) (hinter : #(e.filter (· ∈ S)) = t)
    (c b : ℝ) :
    (i ∈ S → ∏ v ∈ e.erase i, (if v ∈ S then c else b) = c ^ (t - 1) * b ^ (k - t)) ∧
      (i ∉ S → ∏ v ∈ e.erase i, (if v ∈ S then c else b) = c ^ t * b ^ (k - 1 - t)) := by
  have he_card : #e = k := by have hnc := hU.ncard_eq heE; rwa [Set.ncard_coe_finset] at hnc
  have hcard_e' : #(e.erase i) = k - 1 := by rw [Finset.card_erase_of_mem hi_e, he_card]
  refine ⟨fun hiS ↦ ?_, fun hiS ↦ ?_⟩
  · have hfe : (e.erase i).filter (· ∈ S) = (e.filter (· ∈ S)).erase i := by
      ext v; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    exact prod_ite_eq_of_filter_card
      (by rw [hfe, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hi_e, hiS⟩), hinter])
      (by rw [hcard_e']; omega) c b
  · have hfe : (e.erase i).filter (· ∈ S) = e.filter (· ∈ S) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨h, hv⟩ ↦ ⟨h.2, hv⟩, fun ⟨hve, hv⟩ ↦ ⟨⟨fun hvi ↦ hiS (hvi ▸ hv), hve⟩, hv⟩⟩
    exact prod_ite_eq_of_filter_card (by rw [hfe, hinter]) (by rw [hcard_e']; omega) c b
private lemma hoffman_param_identities {k t : ℕ} (ht_pos : 0 < t) (ht_lt : t < k)
    {δ lam : ℝ} (hδ_nn : 0 ≤ δ) (hlam_lt : lam < 0) :
    let kR : ℝ := (k : ℝ); let tR : ℝ := (t : ℝ)
    let p : ℝ := kR / (kR - tR); let q : ℝ := tR / (kR - tR)
    let c : ℝ := (δ / (-lam)) ^ ((1 : ℝ) / (kR - tR))
    0 < -lam ∧ 0 < kR - tR ∧ 0 < (kR - tR) * δ ^ p + (kR * δ - tR * lam) * (-lam) ^ q ∧
      p = q + 1 ∧ c ^ t = δ ^ q / (-lam) ^ q ∧ c ^ k = δ ^ p / (-lam) ^ p ∧
      (-lam) ^ p = (-lam) ^ q * (-lam) ∧ δ ^ p = δ ^ q * δ ∧ (-lam) * c ^ k = δ * c ^ t ∧
      -tR * lam * (1 - c ^ k) + kR * δ * (1 + c ^ t) =
        ((kR - tR) * δ ^ p + (kR * δ - tR * lam) * (-lam) ^ q) / (-lam) ^ q := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkt_pos : (0 : ℝ) < (k : ℝ) - (t : ℝ) := by
    have : (t : ℝ) < (k : ℝ) := by exact_mod_cast ht_lt
    linarith
  have hneg_lam : 0 < -lam := by linarith
  let kR : ℝ := (k : ℝ); let tR : ℝ := (t : ℝ)
  let p : ℝ := kR / (kR - tR); let q : ℝ := tR / (kR - tR)
  let c : ℝ := (δ / (-lam)) ^ ((1 : ℝ) / (kR - tR))
  have hp_pos : 0 < p := div_pos hk_pos hkt_pos
  have hp_eq : p = q + 1 := by dsimp [p, q]; rw [← div_self hkt_pos.ne', ← add_div, add_sub_cancel]
  have hdenom_pos : 0 < (kR - tR) * δ ^ p + (kR * δ - tR * lam) * (-lam) ^ q := by
    have h1 : 0 ≤ (kR - tR) * δ ^ p := mul_nonneg hkt_pos.le (Real.rpow_nonneg hδ_nn p)
    have hneg_tlam : 0 < -(tR * lam) := by
      have htR : (0 : ℝ) < tR := Nat.cast_pos.mpr ht_pos; nlinarith
    have h2 : 0 < (kR * δ - tR * lam) * (-lam) ^ q :=
      mul_pos (by linarith [mul_nonneg hk_pos.le hδ_nn]) (Real.rpow_pos_of_pos hneg_lam q)
    linarith
  have hc_pow : ∀ m : ℕ, c ^ m = δ ^ ((m : ℝ) / (kR - tR)) / (-lam) ^ ((m : ℝ) / (kR - tR)) :=
    fun m ↦ by
      dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hδ_nn hneg_lam.le),
        one_div_mul_eq_div, Real.div_rpow hδ_nn hneg_lam.le]
  have hc_t : c ^ t = δ ^ q / (-lam) ^ q := hc_pow t
  have hc_k : c ^ k = δ ^ p / (-lam) ^ p := hc_pow k
  have hlam_p : (-lam) ^ p = (-lam) ^ q * (-lam) := by
    rw [hp_eq, Real.rpow_add hneg_lam, Real.rpow_one]
  have hδ_p : δ ^ p = δ ^ q * δ := by
    rcases eq_or_lt_of_le hδ_nn with hδ0 | hδpos
    · rw [← hδ0, Real.zero_rpow hp_pos.ne', mul_zero]
    · rw [hp_eq, Real.rpow_add hδpos, Real.rpow_one]
  have hq_ne : (-lam) ^ q ≠ 0 := (Real.rpow_pos_of_pos hneg_lam q).ne'
  have hkey_c : (-lam) * c ^ k = δ * c ^ t := by
    rw [hc_k, hc_t, hlam_p, hδ_p]; field_simp [hq_ne, hneg_lam.ne', hlam_lt.ne]
  have hcoeff_eq : -tR * lam * (1 - c ^ k) + kR * δ * (1 + c ^ t) =
      ((kR - tR) * δ ^ p + (kR * δ - tR * lam) * (-lam) ^ q) / (-lam) ^ q := by
    calc -tR * lam * (1 - c ^ k) + kR * δ * (1 + c ^ t)
        = -tR * lam - tR * ((-lam) * c ^ k) + kR * δ + kR * δ * c ^ t := by ring
      _ = (kR - tR) * (δ ^ p / (-lam) ^ q) + (kR * δ - tR * lam) := by rw [hkey_c, hc_t, hδ_p]; ring
      _ = ((kR - tR) * δ ^ p + (kR * δ - tR * lam) * (-lam) ^ q) / (-lam) ^ q := by
          field_simp [hq_ne]
  exact ⟨hneg_lam, hkt_pos, hdenom_pos, hp_eq, hc_t, hc_k, hlam_p, hδ_p, hkey_c, hcoeff_eq⟩
end Helpers
variable {V : Type*} [Fintype V]

private noncomputable def hitEdges (H : Hypergraph V) (S : Set V)
    [DecidablePred fun e : Finset V ↦ ((e : Set V) ∩ S).Nonempty] : Finset (Finset V) :=
  H.edgeFinset.filter fun e : Finset V ↦ ((e : Set V) ∩ S).Nonempty
private lemma sum_pow_ite_eq {k : ℕ} (S : Set V) [DecidablePred (· ∈ S)] (c b : ℝ) :
    ∑ i : V, (if i ∈ S then c else b) ^ k =
      (S.ncard : ℝ) * c ^ k + ((Fintype.card V : ℝ) - (S.ncard : ℝ)) * b ^ k := by
  classical
  let S_fin : Finset V := (Set.toFinite S).toFinset
  have hS_card : (#S_fin : ℝ) = (S.ncard : ℝ) := by
    simp [S_fin, Set.ncard_eq_toFinset_card S (Set.toFinite S)]
  rw [← Finset.sum_add_sum_compl S_fin]
  have hc1 : ∀ i ∈ S_fin, (if i ∈ S then c else b) ^ k = c ^ k := fun i hi ↦ by
    simp [(Set.Finite.mem_toFinset _).mp hi]
  have hc2 : ∀ i ∈ S_finᶜ, (if i ∈ S then c else b) ^ k = b ^ k := fun i hi ↦ by
    simp [show i ∉ S from fun h ↦ (Finset.mem_compl.mp hi) ((Set.Finite.mem_toFinset _).mpr h)]
  rw [Finset.sum_congr rfl hc1, Finset.sum_const, nsmul_eq_mul, hS_card, Finset.sum_congr rfl hc2,
    Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ S_fin),
    hS_card]
private lemma sum_hit_miss_const (H : Hypergraph V) (S : Set V)
    [DecidablePred fun e : Finset V ↦ ((e : Set V) ∩ S).Nonempty]
    (f : Finset V → ℝ) (a b : ℝ)
    (ha : ∀ e ∈ H.edgeFinset, ((e : Set V) ∩ S).Nonempty → f e = a)
    (hb : ∀ e ∈ H.edgeFinset, ¬ ((e : Set V) ∩ S).Nonempty → f e = b) :
    ∑ e ∈ H.edgeFinset, f e =
      a * (#(hitEdges H S) : ℝ) + b * ((H.size : ℝ) - (#(hitEdges H S) : ℝ)) := by
  rw [← Finset.sum_filter_add_sum_filter_not H.edgeFinset
    (fun e : Finset V ↦ ((e : Set V) ∩ S).Nonempty)]
  have h1 : ∑ e ∈ H.edgeFinset.filter (fun e : Finset V ↦ ((e : Set V) ∩ S).Nonempty), f e =
      a * (#(hitEdges H S) : ℝ) := by
    rw [Finset.sum_congr rfl fun e he ↦ ha e (Finset.mem_filter.mp he).1
      (Finset.mem_filter.mp he).2, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  have hadd := Finset.card_filter_add_card_filter_not (s := H.edgeFinset)
    (fun e : Finset V ↦ ((e : Set V) ∩ S).Nonempty)
  rw [H.card_edgeFinset] at hadd
  have hle : #(hitEdges H S) ≤ H.size := (Finset.card_filter_le _ _).trans_eq H.card_edgeFinset
  rw [h1, Finset.sum_congr rfl fun e he ↦ hb e (Finset.mem_filter.mp he).1
      (Finset.mem_filter.mp he).2, Finset.sum_const, nsmul_eq_mul, mul_comm _ b, ← Nat.cast_sub hle,
    show H.size - #(hitEdges H S) =
      #(H.edgeFinset.filter fun e : Finset V ↦ ¬ ((e : Set V) ∩ S).Nonempty) by
        change H.size - #(H.edgeFinset.filter _) = _; omega]
private lemma sum_degree_on_tIndepSet {t : ℕ} {H : Hypergraph V} {S : Set V}
    [DecidablePred fun e : Finset V ↦ ((e : Set V) ∩ S).Nonempty] (hS : H.IsTIndepSet t S) :
    ∑ i ∈ (Set.toFinite S).toFinset, H.degree i = t * #(hitEdges H S) := by
  classical
  let S_fin : Finset V := (Set.toFinite S).toFinset
  have hE : hitEdges H S = H.edgeFinset.filter fun e : Finset V ↦ ((e : Set V) ∩ S).Nonempty := rfl
  have hLHS : ∑ i ∈ S_fin, H.degree i =
      ∑ i ∈ S_fin, ∑ e ∈ H.edgeFinset, if i ∈ e then 1 else 0 := Finset.sum_congr rfl fun i _ ↦ by
    rw [← H.card_incEdgeFinset i, incEdgeFinset_def, Finset.card_filter]
  rw [hLHS, Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not H.edgeFinset
    (fun e : Finset V ↦ ((e : Set V) ∩ S).Nonempty), ← hE]
  have hzero : ∑ e ∈ H.edgeFinset.filter (fun e : Finset V ↦ ¬ ((e : Set V) ∩ S).Nonempty),
      ∑ i ∈ S_fin, (if i ∈ e then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun i hi ↦ by
      simp [show i ∉ e from fun hmem ↦
        (Finset.mem_filter.mp he).2 ⟨i, hmem, (Set.Finite.mem_toFinset _).mp hi⟩]
  have hhit : ∑ e ∈ hitEdges H S, ∑ i ∈ S_fin, (if i ∈ e then 1 else 0) =
      ∑ _e ∈ hitEdges H S, t := Finset.sum_congr rfl fun e he ↦ by
    rw [hE] at he; rcases Finset.mem_filter.mp he with ⟨heE, hne⟩
    have h2 : #(e.filter (· ∈ S)) = #(S_fin.filter (· ∈ e)) := by
      congr 1; ext i; simp [S_fin, and_comm]
    rw [(Finset.card_filter (· ∈ e) S_fin).symm, ← h2,
      card_filter_inter_eq_t_of_nonempty hS (mem_edgeFinset.mp heE) hne]
  rw [hzero, add_zero, hhit, Finset.sum_const, smul_eq_mul, mul_comm]
private lemma sum_tuples_edge_weighted {k : ℕ} {H : Hypergraph V} (hU : H.IsUniform k)
    (A : Hypermatrix k V ℝ) (hA0 : ∀ m : Fin k → V, Set.range m ∉ E(H) → A m = 0)
    (w : Finset V → ℝ) (hw : ∀ (e : Finset V), (e : Set V) ∈ E(H) → ∀ m : Fin k → V,
      Set.range m = (e : Set V) → A m = w e) (x : V → ℝ) :
    A.eval x = (k.factorial : ℝ) * ∑ e ∈ H.edgeFinset, w e * ∏ v ∈ e, x v := by
  classical
  rw [Hypermatrix.eval_def]
  have hterm : ∀ m : Fin k → V, A m * ∏ j : Fin k, x (m j) =
      ∑ e ∈ H.edgeFinset, if Set.range m = (e : Set V) then
        w e * ∏ j : Fin k, x (m j) else 0 := fun m ↦ by
    by_cases hmE : Set.range m ∈ E(H)
    · let e₀ : Finset V := (Set.toFinite (Set.range m)).toFinset
      have he₀_coe : (e₀ : Set V) = Set.range m := Set.Finite.coe_toFinset _
      have he₀E : (e₀ : Set V) ∈ E(H) := he₀_coe.symm ▸ hmE
      rw [Finset.sum_eq_single e₀ (fun e _ hne ↦ by
        simp [show Set.range m ≠ (e : Set V) from fun heq ↦
          hne (Finset.coe_injective (heq.symm.trans he₀_coe.symm))])
        (fun hnot ↦ absurd (mem_edgeFinset.mpr he₀E) hnot)]
      simp [he₀_coe, hw e₀ he₀E m he₀_coe.symm]
    · rw [hA0 m hmE, zero_mul]
      exact (Finset.sum_eq_zero fun e he ↦ by
        simp [show Set.range m ≠ (e : Set V) from fun heq ↦
          hmE (heq ▸ mem_edgeFinset.mp he)]).symm
  simp_rw [hterm]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e heE ↦ ?_
  have he_card : #e = k := hU.card_eq_of_mem_edgeFinset heE
  rw [← Finset.sum_filter, Finset.sum_congr rfl fun m hm ↦ by
      rw [prod_comp_of_range_eq_finset he_card (Finset.mem_filter.mp hm).2 x],
    Finset.sum_const, card_tuples_range_eq e he_card, nsmul_eq_mul]
private lemma hoffman_algebra_core {k t : ℕ} (ht_pos : 0 < t) (ht_lt : t < k)
    {H : Hypergraph V} (hV : V(H) = Set.univ) {A : Hypermatrix k V ℝ} {S : Set V}
    [DecidablePred fun e : Finset V ↦ ((e : Set V) ∩ S).Nonempty]
    (hS : H.IsTIndepSet t S) {lam : ℝ} (hlam_lt : lam < 0)
    (hray : ∀ x : V → ℝ, lam * (∑ i : V, x i ^ k) ≤ A.eval x)
    (heval_S : ∀ c : ℝ, 0 ≤ c → ∃ x : V → ℝ, (∑ i : V, x i ^ k = (S.ncard : ℝ) * c ^ k +
        ((Fintype.card V : ℝ) - (S.ncard : ℝ))) ∧
        A.eval x = (k : ℝ) * (-(c ^ t) * (#(hitEdges H S) : ℝ) +
          ((H.size : ℝ) - (#(hitEdges H S) : ℝ)))) :
    let n : ℝ := (Fintype.card V : ℝ); let m : ℝ := (H.size : ℝ)
    let δ : ℝ := (H.minDegree : ℝ); let α : ℝ := (S.ncard : ℝ)
    let kR : ℝ := (k : ℝ); let tR : ℝ := (t : ℝ)
    α ≤ (tR * (kR * m - n * lam) * (-lam) ^ (tR / (kR - tR))) /
      ((kR - tR) * δ ^ (kR / (kR - tR)) + (kR * δ - tR * lam) * (-lam) ^ (tR / (kR - tR))) := by
  classical
  have ht_pos_R : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hδ_nn : (0 : ℝ) ≤ (H.minDegree : ℝ) := Nat.cast_nonneg _
  set kR : ℝ := (k : ℝ); set tR : ℝ := (t : ℝ); set δ : ℝ := (H.minDegree : ℝ)
  set n : ℝ := (Fintype.card V : ℝ); set m : ℝ := (H.size : ℝ); set α : ℝ := (S.ncard : ℝ)
  set q : ℝ := tR / (kR - tR); set c : ℝ := (δ / (-lam)) ^ ((1 : ℝ) / (kR - tR))
  obtain ⟨hneg_lam, _, hdenom_pos, _, _, _, _, _, _, hcoeff_eq⟩ :=
    hoffman_param_identities ht_pos ht_lt (δ := δ) (lam := lam) hδ_nn hlam_lt
  obtain ⟨x, hx_pow, hx_eval⟩ := heval_S c (Real.rpow_nonneg (div_nonneg hδ_nn hneg_lam.le) _)
  have hray_x := hray x; rw [hx_pow, hx_eval] at hray_x
  let S_fin := (Set.toFinite S).toFinset
  have hdeg_sum : α * δ ≤ ∑ i ∈ S_fin, (H.degree i : ℝ) := by
    have hcard_S : (#S_fin : ℝ) = α := by
      simp [S_fin, α, Set.ncard_eq_toFinset_card S (Set.toFinite S)]
    calc α * δ = ∑ _i ∈ S_fin, δ := by rw [Finset.sum_const, nsmul_eq_mul, hcard_S]
      _ ≤ ∑ i ∈ S_fin, (H.degree i : ℝ) := Finset.sum_le_sum fun i _ ↦
          Nat.cast_le.mpr (H.minDegree_le_degree (hV.symm ▸ Set.mem_univ i))
  have hhit_eq : tR * (#(hitEdges H S) : ℝ) = ∑ i ∈ S_fin, (H.degree i : ℝ) := by
    simpa [tR, S_fin] using congrArg (Nat.cast (R := ℝ)) (sum_degree_on_tIndepSet hS).symm
  have hstep1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ ht_pos_R).mpr (by linarith) :
    α * δ / tR ≤ (#(hitEdges H S) : ℝ)) (by positivity : 0 ≤ kR * (c ^ t + 1))
  have hstep3 : ((-tR * lam * (1 - c ^ k) + kR * δ * (1 + c ^ t)) * α) ≤
      tR * (kR * m - n * lam) := by
    have hmul := mul_le_mul_of_nonneg_left (hstep1.trans (by linarith :
      kR * (c ^ t + 1) * (#(hitEdges H S) : ℝ) ≤ α * (lam * (1 - c ^ k)) + (kR * m - n * lam)))
      ht_pos_R.le
    have hi1 : tR * (kR * (c ^ t + 1) * (α * δ / tR)) = kR * δ * (1 + c ^ t) * α := by
      field_simp [ht_pos_R.ne']; ring
    linarith
  rw [hcoeff_eq] at hstep3
  have hq_pos_val : 0 < (-lam) ^ q := Real.rpow_pos_of_pos hneg_lam q
  have hmul_q := mul_le_mul_of_nonneg_right hstep3 hq_pos_val.le
  rw [div_mul_eq_mul_div, mul_right_comm, div_mul_cancel₀ _ hq_pos_val.ne'] at hmul_q
  rw [le_div_iff₀ hdenom_pos]; nlinarith
private lemma odd_t_eval_formula {k t : ℕ} (hk_even : Even k) (ht_odd : Odd t) (ht_lt : t < k)
    {H : Hypergraph V} (hU : H.IsUniform k) {S : Set V} [DecidablePred (· ∈ S)]
    [DecidablePred fun e : Finset V ↦ ((e : Set V) ∩ S).Nonempty]
    (hS : H.IsTIndepSet t S) (c : ℝ) :
    let x : V → ℝ := fun i ↦ if i ∈ S then c else -1
    (∑ i : V, x i ^ k = (S.ncard : ℝ) * c ^ k + ((Fintype.card V : ℝ) - (S.ncard : ℝ))) ∧
      (H.adjTensor k).eval x = (k : ℝ) * (-(c ^ t) * (#(hitEdges H S) : ℝ) +
        ((H.size : ℝ) - (#(hitEdges H S) : ℝ))) := by
  let x : V → ℝ := fun i ↦ if i ∈ S then c else -1
  refine ⟨by rw [sum_pow_ite_eq S c (-1), hk_even.neg_one_pow, mul_one], ?_⟩
  rw [H.eval_adjTensor (by omega : 1 ≤ k) hU x]; congr 1
  have hkt_odd : Odd (k - t) := by
    obtain ⟨a, ha⟩ := hk_even; obtain ⟨b, hb⟩ := ht_odd; exact ⟨a - b - 1, by omega⟩
  refine (sum_hit_miss_const H S (fun e ↦ ∏ v ∈ e, x v) (-(c ^ t)) 1 ?_ ?_).trans (by ring)
  · intro e heE hne; have he_card : #e = k := hU.card_eq_of_mem_edgeFinset heE
    rw [prod_ite_eq_of_filter_card (card_filter_inter_eq_t_of_nonempty hS (mem_edgeFinset.mp heE)
      hne) (by omega : #e = t + (k - t)) c (-1), hkt_odd.neg_one_pow, mul_neg_one]
  · intro e heE hnot; have he_card : #e = k := hU.card_eq_of_mem_edgeFinset heE
    have h0 : #(e.filter (· ∈ S)) = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
      fun v hv hS' ↦ hnot ⟨v, hv, hS'⟩)
    rw [prod_ite_eq_of_filter_card (k₂ := k) h0 (by omega) c (-1), pow_zero, one_mul,
      hk_even.neg_one_pow]

/-- **Even-uniform Hoffman bound**: For an even-uniform (`Even k`), nonempty (`1 ≤ H.size`),
spanning (`V(H) = Set.univ`) hypergraph `H` on a finite vertex type `V`, and any odd `t` with
`0 < t < k`, `H.tIndepNum t` satisfies the Hoffman-type spectral upper bound. -/
theorem tIndepNum_le_even_hoffman_bound {k t : ℕ} (hk_even : Even k) (ht_odd : Odd t)
    (ht_pos : 0 < t) (ht_lt : t < k) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform k) (hm : 1 ≤ H.size) :
    let n : ℝ := (Fintype.card V : ℝ); let m : ℝ := (H.size : ℝ)
    let δ : ℝ := (H.minDegree : ℝ); let lam : ℝ := H.minHEigenvalue k
    (H.tIndepNum t : ℝ) ≤ (t * (k * m - n * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) /
        (((k : ℝ) - t) * δ ^ ((k : ℝ) / ((k : ℝ) - t)) +
          (k * δ - t * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) := by
  classical
  have : Nonempty V := nonempty_of_uniform_size_pos (by omega) hU hm
  obtain ⟨S, hS, hS_card⟩ := exists_isTIndepSet_ncard_eq_tIndepNum (Set.toFinite V(H)) t
  simpa [← hS_card] using hoffman_algebra_core ht_pos ht_lt hV hS
    (H.minHEigenvalue_lt_zero hk_even (by omega) hU hm)
    (fun x ↦ (H.adjTensor k).minHEigenvalue_mul_sum_pow_le hk_even (by omega)
      (H.isSymmetric_adjTensor k) x)
    (fun c _ ↦ ⟨_, odd_t_eval_formula hk_even ht_odd ht_lt hU hS c⟩)
private lemma card_incEdgeFinset_hit_eq {H : Hypergraph V} (S : Set V)
    [DecidablePred fun e : Finset V ↦ ((e : Set V) ∩ S).Nonempty] (i : V) :
    #((H.incEdgeFinset i).filter fun e : Finset V ↦ ((e : Set V) ∩ S).Nonempty) =
      ({e ∈ H.incEdges i | (e ∩ S).Nonempty}).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  refine Finset.card_bij (fun s _ ↦ (s : Set V)) (fun s hs ↦ (Set.Finite.mem_toFinset _).mpr (by
      rcases Finset.mem_filter.mp hs with ⟨hs_inc, hs_hit⟩
      exact ⟨mem_incEdges_iff.mpr (mem_incEdgeFinset.mp hs_inc), hs_hit⟩))
    (fun _ _ _ _ h ↦ Finset.coe_injective h) fun e he ↦ ?_
  rcases (Set.Finite.mem_toFinset _).mp he with ⟨he_inc, he_hit⟩
  rcases mem_incEdges_iff.mp he_inc with ⟨heE, hi_e⟩
  exact ⟨(Set.toFinite e).toFinset, Finset.mem_filter.mpr
    ⟨mem_incEdgeFinset.mpr ⟨by simpa using heE, by simpa using hi_e⟩, by simpa using he_hit⟩,
    by simp⟩
private lemma contract_tIndep_notMem_iff {k t : ℕ} (hk_even : Even k) (ht_odd : Odd t)
    (ht_pos : 0 < t) (ht_lt : t < k) {H : Hypergraph V} (hU : H.IsUniform k)
    {S : Set V} [DecidablePred (· ∈ S)] (hS : H.IsTIndepSet t S) {δ lam c : ℝ}
    (hδ_pos : 0 < δ) (hlam_lt : lam < 0)
    (hc_eq : c = (δ / (-lam)) ^ ((1 : ℝ) / ((k : ℝ) - t))) (i : V) (hiS : i ∉ S) :
    Hypermatrix.contract (H.adjTensor k) (fun v ↦ if v ∈ S then c else -1) i =
        lam * (if i ∈ S then c else -1) ^ (k - 1) ↔
      (({e ∈ H.incEdges i | (e ∩ S).Nonempty}).ncard : ℝ) =
        ((-lam) ^ ((k : ℝ) / ((k : ℝ) - t)) +
          (H.degree i : ℝ) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) /
            (δ ^ ((t : ℝ) / ((k : ℝ) - t)) + (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) := by
  classical
  obtain ⟨hneg_lam, _, _, _, hc_t, _, hlam_p, _, _, _⟩ :=
    hoffman_param_identities ht_pos ht_lt (δ := δ) (lam := lam) hδ_pos.le hlam_lt
  subst hc_eq
  let c := (δ / (-lam)) ^ ((1 : ℝ) / ((k : ℝ) - t))
  let p : ℝ := (k : ℝ) / ((k : ℝ) - t); let q : ℝ := (t : ℝ) / ((k : ℝ) - t)
  let x : V → ℝ := fun v ↦ if v ∈ S then c else -1
  have hkt1_even : Even (k - 1 - t) := by
    obtain ⟨a, ha⟩ := hk_even; obtain ⟨b, hb⟩ := ht_odd; exact ⟨a - b - 1, by omega⟩
  have hk1_odd : Odd (k - 1) := by obtain ⟨a, ha⟩ := hk_even; exact ⟨a - 1, by omega⟩
  have hcontract : Hypermatrix.contract (H.adjTensor k) x i =
      (({e ∈ H.incEdges i | (e ∩ S).Nonempty}).ncard : ℝ) * (c ^ t + 1) - (H.degree i : ℝ) := by
    rw [H.contract_adjTensor_apply (by omega : 1 ≤ k) hU x i,
      ← Finset.sum_filter_add_sum_filter_not (H.incEdgeFinset i)
        (fun e : Finset V ↦ ((e : Set V) ∩ S).Nonempty)]
    let E_i_hit := (H.incEdgeFinset i).filter fun e : Finset V ↦ ((e : Set V) ∩ S).Nonempty
    have h1 : ∑ e ∈ E_i_hit, ∏ v ∈ e.erase i, x v = (#E_i_hit : ℝ) * c ^ t := by
      rw [Finset.sum_congr rfl fun e he ↦ by
        rcases Finset.mem_filter.mp he with ⟨he_inc, hne⟩
        rcases mem_incEdgeFinset.mp he_inc with ⟨heE, hi_e⟩
        simpa [x, hkt1_even.neg_one_pow] using (prod_erase_ite_eq ht_pos ht_lt hU heE hi_e
          (card_filter_inter_eq_t_of_nonempty hS heE hne) c (-1)).2 hiS,
        Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ e ∈ (H.incEdgeFinset i).filter (fun e : Finset V ↦ ¬ ((e : Set V) ∩ S).Nonempty),
        ∏ v ∈ e.erase i, x v = -((H.degree i : ℝ) - (#E_i_hit : ℝ)) := by
      have hterm : ∀ e ∈ (H.incEdgeFinset i).filter
          (fun e : Finset V ↦ ¬ ((e : Set V) ∩ S).Nonempty), ∏ v ∈ e.erase i, x v = -1 :=
        fun e he ↦ by
          rcases Finset.mem_filter.mp he with ⟨he_inc, hnot⟩
          rcases mem_incEdgeFinset.mp he_inc with ⟨heE, hi_e⟩
          have h0 : #((e.erase i).filter (· ∈ S)) = 0 := Finset.card_eq_zero.mpr
            (Finset.filter_eq_empty_iff.mpr fun v hv hS' ↦
              hnot ⟨v, (Finset.mem_erase.mp hv).2, hS'⟩)
          have hcard_e' : #(e.erase i) = k - 1 := by
            rw [Finset.card_erase_of_mem hi_e,
              hU.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr heE)]
          dsimp only [x]; rw [prod_ite_eq_of_filter_card (k₂ := k - 1) h0 (by omega) c (-1),
            pow_zero, one_mul, hk1_odd.neg_one_pow]
      have hadd := Finset.card_filter_add_card_filter_not (s := H.incEdgeFinset i)
        (fun e : Finset V ↦ ((e : Set V) ∩ S).Nonempty)
      rw [H.card_incEdgeFinset i] at hadd; change #E_i_hit + _ = H.degree i at hadd
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_neg_one,
        show #((H.incEdgeFinset i).filter fun e : Finset V ↦ ¬ ((e : Set V) ∩ S).Nonempty) =
          H.degree i - #E_i_hit by omega, Nat.cast_sub (by omega : #E_i_hit ≤ H.degree i)]
    rw [h1, h2, card_incEdgeFinset_hit_eq S i]; ring
  change Hypermatrix.contract (H.adjTensor k) x i = _ ↔ _
  rw [hcontract, show (if i ∈ S then (δ / (-lam)) ^ ((1 : ℝ) / ((k : ℝ) - t)) else -1) = -1 from
    by simp [hiS], hk1_odd.neg_one_pow, mul_neg_one]
  have hq_pos_val : 0 < (-lam) ^ q := Real.rpow_pos_of_pos hneg_lam q
  have hden_pos : 0 < δ ^ q + (-lam) ^ q := add_pos (Real.rpow_pos_of_pos hδ_pos q) hq_pos_val
  rw [show c ^ t + 1 = (δ ^ q + (-lam) ^ q) / (-lam) ^ q by
    rw [show c ^ t = δ ^ q / (-lam) ^ q from hc_t]; field_simp [hq_pos_val.ne']]
  change _ ↔ _ = ((-lam) ^ p + (H.degree i : ℝ) * (-lam) ^ q) / (δ ^ q + (-lam) ^ q)
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h2 := congrArg (· * (-lam) ^ q)
      (by linarith : (({e ∈ H.incEdges i | (e ∩ S).Nonempty}).ncard : ℝ) *
        ((δ ^ q + (-lam) ^ q) / (-lam) ^ q) = -lam + (H.degree i : ℝ))
    rw [mul_assoc, div_mul_cancel₀ _ hq_pos_val.ne', add_mul, mul_comm (-lam) _, ← hlam_p] at h2
    rw [eq_div_iff hden_pos.ne']; linarith
  · have h2 := (eq_div_iff hden_pos.ne').mp heq
    have h1 : (({e ∈ H.incEdges i | (e ∩ S).Nonempty}).ncard : ℝ) *
        ((δ ^ q + (-lam) ^ q) / (-lam) ^ q) = -lam + (H.degree i : ℝ) := by
      rw [mul_div_assoc', div_eq_iff hq_pos_val.ne', add_mul, mul_comm (-lam) _, ← hlam_p]; linarith
    linarith
private lemma tIndepNum_eq_even_hoffman_bound_iff_of_minDegree_zero {k t : ℕ} (hk_even : Even k)
    (ht_pos : 0 < t) (ht_lt : t < k) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform k) (hm : 1 ≤ H.size) (hδ0 : H.minDegree = 0) :
    let n : ℝ := (Fintype.card V : ℝ); let m : ℝ := (H.size : ℝ)
    let δ : ℝ := (H.minDegree : ℝ); let lam : ℝ := H.minHEigenvalue k
    (H.tIndepNum t : ℝ) = (t * (k * m - n * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) /
          (((k : ℝ) - t) * δ ^ ((k : ℝ) / ((k : ℝ) - t)) +
            (k * δ - t * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) ↔
      ∃ S : Set V, H.IsTIndepSet t S ∧ (∀ i ∈ S, H.degree i = H.minDegree) ∧ ∀ i ∉ S,
          (({e ∈ H.incEdges i | (e ∩ S).Nonempty}).ncard : ℝ) =
            ((-lam) ^ ((k : ℝ) / ((k : ℝ) - t)) +
              (H.degree i : ℝ) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) /
                (δ ^ ((t : ℝ) / ((k : ℝ) - t)) + (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) := by
  classical
  have : Nonempty V := nonempty_of_uniform_size_pos (by omega) hU hm
  have hlam_lt : H.minHEigenvalue k < 0 := H.minHEigenvalue_lt_zero hk_even (by omega) hU hm
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos_R : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  set lam : ℝ := H.minHEigenvalue k
  set n : ℝ := (Fintype.card V : ℝ); set m : ℝ := (H.size : ℝ); set δ : ℝ := (H.minDegree : ℝ)
  set kR : ℝ := (k : ℝ); set tR : ℝ := (t : ℝ)
  set p : ℝ := kR / (kR - tR); set q : ℝ := tR / (kR - tR)
  have hneg_lam : 0 < -lam := neg_pos.mpr hlam_lt
  have hkt_pos : 0 < kR - tR := sub_pos.mpr (Nat.cast_lt.mpr ht_lt)
  have hp_pos : 0 < p := div_pos hk_pos hkt_pos; have hq_pos : 0 < q := div_pos ht_pos_R hkt_pos
  have hδ_eq : δ = 0 := by simp [δ, hδ0]
  have hq_rpow : 0 < (-lam) ^ q := Real.rpow_pos_of_pos hneg_lam q
  refine iff_of_false (fun heq ↦ ?_) fun ⟨S, _, hSdeg, hSnot⟩ ↦ ?_
  · have hα_le : (H.tIndepNum t : ℝ) ≤ n := by
      have h := H.tIndepNum_le_order (Set.toFinite V(H)) t
      rw [order_def, hV, Set.ncard_univ, Nat.card_eq_fintype_card] at h; exact Nat.cast_le.mpr h
    have hdiv_gt : n < (tR * (kR * m - n * lam) * (-lam) ^ q) / ((-tR * lam) * (-lam) ^ q) := by
      rw [lt_div_iff₀ (mul_pos (by nlinarith) hq_rpow)]
      linarith [mul_pos (mul_pos ht_pos_R (mul_pos hk_pos (Nat.cast_pos.mpr hm))) hq_rpow]
    rw [hδ_eq, Real.zero_rpow hp_pos.ne', mul_zero, zero_add, mul_zero, zero_sub,
      show -(tR * lam) = -tR * lam from by ring] at heq; linarith
  · obtain ⟨e, he, -⟩ := exists_mem_edgeFinset_of_size_pos hm
    have he_card : #e = k := hU.card_eq_of_mem_edgeFinset he
    obtain ⟨i, hie⟩ := Finset.card_pos.mp (by omega : 0 < #e)
    have hi_deg := H.degree_pos_of_mem_edge (Set.toFinite V(H)) (mem_edgeFinset.mp he) hie
    have hi_not : i ∉ S := fun hiS ↦ by have := hSdeg i hiS; omega
    have hinc_empty : {e' ∈ H.incEdges i | (e' ∩ S).Nonempty} = ∅ := by
      ext e'; simp only [Set.mem_ofPred_eq, mem_incEdges_iff, Set.mem_empty_iff_false, iff_false,
        not_and]; rintro he' ⟨j, hj1, hj2⟩
      have := H.degree_pos_of_mem_edge (Set.toFinite V(H)) he'.1 hj1; have := hSdeg j hj2; omega
    have hhi := hSnot i hi_not
    rw [hinc_empty, Set.ncard_empty, Nat.cast_zero, hδ_eq, Real.zero_rpow hq_pos.ne', zero_add]
      at hhi
    linarith [div_pos (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hneg_lam p)
      (mul_nonneg (Nat.cast_nonneg (H.degree i)) hq_rpow.le)) hq_rpow]

/-- **Even-uniform Hoffman equality characterization**: Equality holds in the even-uniform
Hoffman bound if and only if there exists a `t`-independent set `S` whose vertices all have degree
`H.minDegree` and such that every vertex `i ∉ S` meets the prescribed number of hyperedges
intersecting `S`. When `H.minDegree = 0`, both sides of the equivalence are `False`. -/
theorem tIndepNum_eq_even_hoffman_bound_iff {k t : ℕ} (hk_even : Even k) (ht_odd : Odd t)
    (ht_pos : 0 < t) (ht_lt : t < k) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform k) (hm : 1 ≤ H.size) :
    let n : ℝ := (Fintype.card V : ℝ); let m : ℝ := (H.size : ℝ)
    let δ : ℝ := (H.minDegree : ℝ); let lam : ℝ := H.minHEigenvalue k
    (H.tIndepNum t : ℝ) = (t * (k * m - n * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) /
          (((k : ℝ) - t) * δ ^ ((k : ℝ) / ((k : ℝ) - t)) +
            (k * δ - t * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) ↔
      ∃ S : Set V, H.IsTIndepSet t S ∧ (∀ i ∈ S, H.degree i = H.minDegree) ∧ ∀ i ∉ S,
          (({e ∈ H.incEdges i | (e ∩ S).Nonempty}).ncard : ℝ) =
            ((-lam) ^ ((k : ℝ) / ((k : ℝ) - t)) +
              (H.degree i : ℝ) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) /
                (δ ^ ((t : ℝ) / ((k : ℝ) - t)) + (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) := by
  classical
  by_cases hδ0 : H.minDegree = 0
  · exact tIndepNum_eq_even_hoffman_bound_iff_of_minDegree_zero hk_even ht_pos ht_lt hV hU hm hδ0
  have : Nonempty V := nonempty_of_uniform_size_pos (by omega) hU hm
  have hk2 : 2 ≤ k := by omega
  have hlam_lt : H.minHEigenvalue k < 0 := H.minHEigenvalue_lt_zero hk_even hk2 hU hm
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos_R : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  set lam : ℝ := H.minHEigenvalue k
  set n : ℝ := (Fintype.card V : ℝ); set m : ℝ := (H.size : ℝ); set δ : ℝ := (H.minDegree : ℝ)
  set kR : ℝ := (k : ℝ); set tR : ℝ := (t : ℝ)
  set p : ℝ := kR / (kR - tR); set q : ℝ := tR / (kR - tR)
  set c : ℝ := (δ / (-lam)) ^ ((1 : ℝ) / (kR - tR))
  obtain ⟨hneg_lam, hkt_pos, hdenom_pos, _, _, _, _, _, _, hcoeff_eq⟩ :=
    hoffman_param_identities ht_pos ht_lt (δ := δ) (lam := lam) (Nat.cast_nonneg _) hlam_lt
  have hδ_pos : 0 < δ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hδ0)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hδ_pos hneg_lam) _
  have hct_pos : 0 < c ^ t + 1 := by linarith [pow_nonneg hc_pos.le t]
  have hkt_odd : Odd (k - t) := by
    obtain ⟨a, ha⟩ := hk_even; obtain ⟨b, hb⟩ := ht_odd; exact ⟨a - b - 1, by omega⟩
  have hq_ne : (-lam) ^ q ≠ 0 := (Real.rpow_pos_of_pos hneg_lam q).ne'
  have hdiff_ident : ∀ {S : Set V} (hS : H.IsTIndepSet t S),
      (S.ncard : ℝ) * (-tR * lam * (1 - c ^ k) + kR * δ * (1 + c ^ t)) +
        tR * ((H.adjTensor k).eval (fun v ↦ if v ∈ S then c else -1) -
          lam * ∑ i : V, (if i ∈ S then c else -1) ^ k) +
        kR * (c ^ t + 1) * (∑ i ∈ (Set.toFinite S).toFinset, (H.degree i : ℝ) -
          (S.ncard : ℝ) * δ) = tR * (kR * m - n * lam) := fun {S} hS ↦ by
    obtain ⟨hx_pow, hx_eval⟩ := odd_t_eval_formula hk_even ht_odd ht_lt hU hS c
    have hhit_eq : tR * (#(hitEdges H S) : ℝ) =
        ∑ i ∈ (Set.toFinite S).toFinset, (H.degree i : ℝ) := by
      simpa [tR] using congrArg (Nat.cast (R := ℝ)) (sum_degree_on_tIndepSet hS).symm
    rw [hx_pow, hx_eval, ← hhit_eq]; ring
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨S, hS, hS_card⟩ := exists_isTIndepSet_ncard_eq_tIndepNum (Set.toFinite V(H)) t
    let x : V → ℝ := fun v ↦ if v ∈ S then c else -1
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hv := congrFun h0 v₀; dsimp [x] at hv; split_ifs at hv <;> linarith [hc_pos]
    let S_fin := (Set.toFinite S).toFinset
    have hS_fin_card : (#S_fin : ℝ) = (S.ncard : ℝ) := by
      simp [S_fin, Set.ncard_eq_toFinset_card S (Set.toFinite S)]
    have hdeg_le : (S.ncard : ℝ) * δ ≤ ∑ i ∈ S_fin, (H.degree i : ℝ) := by
      calc (S.ncard : ℝ) * δ = ∑ _i ∈ S_fin, δ := by
            rw [Finset.sum_const, nsmul_eq_mul, hS_fin_card]
        _ ≤ ∑ i ∈ S_fin, (H.degree i : ℝ) := Finset.sum_le_sum fun i _ ↦
            Nat.cast_le.mpr (H.minDegree_le_degree (hV.symm ▸ Set.mem_univ i))
    have hray_x : 0 ≤ (H.adjTensor k).eval x - lam * ∑ i : V, x i ^ k :=
      sub_nonneg.mpr ((H.adjTensor k).minHEigenvalue_mul_sum_pow_le hk_even hk2
        (H.isSymmetric_adjTensor k) x)
    have heq_mul : (S.ncard : ℝ) * (-tR * lam * (1 - c ^ k) + kR * δ * (1 + c ^ t)) =
        tR * (kR * m - n * lam) := by
      have hmul_den : (S.ncard : ℝ) * ((kR - tR) * δ ^ p + (kR * δ - tR * lam) * (-lam) ^ q) =
          tR * (kR * m - n * lam) * (-lam) ^ q := by
        rw [hS_card, heq, div_mul_cancel₀ _ hdenom_pos.ne']
      rw [hcoeff_eq, ← mul_div_assoc, hmul_den, mul_div_cancel_right₀ _ hq_ne]
    have hzero_sum : tR * ((H.adjTensor k).eval x - lam * ∑ i : V, x i ^ k) +
        kR * (c ^ t + 1) * (∑ i ∈ S_fin, (H.degree i : ℝ) - (S.ncard : ℝ) * δ) = 0 := by
      linarith [hdiff_ident hS]
    have h1_nn := mul_nonneg ht_pos_R.le hray_x
    have h2_nn := mul_nonneg (mul_nonneg hk_pos.le hct_pos.le) (sub_nonneg.mpr hdeg_le)
    have hterm1_zero : (H.adjTensor k).eval x - lam * ∑ i : V, x i ^ k = 0 :=
      mul_left_cancel₀ ht_pos_R.ne' (by linarith)
    have hterm2_zero : ∑ i ∈ S_fin, (H.degree i : ℝ) - (S.ncard : ℝ) * δ = 0 :=
      mul_left_cancel₀ (mul_pos hk_pos hct_pos).ne' (by linarith)
    have hdeg_eq_min : ∀ i ∈ S, H.degree i = H.minDegree := fun i hi ↦ by
      have hsum_sub : ∑ j ∈ S_fin, ((H.degree j : ℝ) - δ) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hS_fin_card]; exact hterm2_zero
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr
        (Nat.cast_le.mpr (H.minDegree_le_degree (hV.symm ▸ Set.mem_univ j)))).mp hsum_sub
      exact Nat.cast_injective (R := ℝ)
        (by linarith [hall i ((Set.Finite.mem_toFinset _).mpr hi)])
    have heig : (H.adjTensor k).IsEigenvector lam x :=
      ((H.adjTensor k).eval_eq_minHEigenvalue_mul_sum_pow_iff hk_even hk2
        (H.isSymmetric_adjTensor k) hx_ne).mp (sub_eq_zero.mp hterm1_zero)
    refine ⟨S, hS, hdeg_eq_min, fun i hiS ↦ (contract_tIndep_notMem_iff hk_even ht_odd ht_pos
      ht_lt hU hS hδ_pos hlam_lt rfl i hiS).mp ?_⟩
    have hce := congrFun heig.2 i
    simp only [x, hiS, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hce
    simpa [c, kR, tR, hiS] using hce
  · rintro ⟨S, hS, hSdeg, hSnot⟩
    let x : V → ℝ := fun v ↦ if v ∈ S then c else -1
    have hcontract_eq : ∀ i : V,
        Hypermatrix.contract (H.adjTensor k) x i = lam * x i ^ (k - 1) := fun i ↦ by
      by_cases hiS : i ∈ S
      · rw [H.contract_adjTensor_apply (by omega : 1 ≤ k) hU x i,
          Finset.sum_congr rfl fun e he ↦ by
            rcases mem_incEdgeFinset.mp he with ⟨heE, hi_e⟩
            simpa [x, hkt_odd.neg_one_pow] using (prod_erase_ite_eq ht_pos ht_lt hU heE hi_e
              (card_filter_inter_eq_t_of_nonempty hS heE ⟨i, hi_e, hiS⟩) c (-1)).1 hiS,
          Finset.sum_const, H.card_incEdgeFinset i, hSdeg i hiS, nsmul_eq_mul]
        have hck_t : c ^ (k - t) = δ / (-lam) := by
          dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hδ_pos hneg_lam).le,
            Nat.cast_sub ht_lt.le, one_div_mul_cancel hkt_pos.ne', Real.rpow_one]
        rw [show x i = c from by simp [x, hiS],
          show c ^ (k - 1) = c ^ (k - t) * c ^ (t - 1) by
            rw [← pow_add, show (k - t) + (t - 1) = k - 1 by omega], hck_t]
        change δ * -(c ^ (t - 1)) = lam * (δ / -lam * c ^ (t - 1))
        field_simp [hneg_lam.ne', hlam_lt.ne]
      · exact (contract_tIndep_notMem_iff hk_even ht_odd ht_pos ht_lt hU hS hδ_pos hlam_lt rfl
          i hiS).mpr (hSnot i hiS)
    have heval_zero : (H.adjTensor k).eval x - lam * ∑ i : V, x i ^ k = 0 := by
      rw [Hypermatrix.eval_eq_sum_mul_contract (by omega : 1 ≤ k), Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [hcontract_eq i, mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k),
          sub_self]
    have hdeg_eq_sum : ∑ i ∈ (Set.toFinite S).toFinset, (H.degree i : ℝ) = (S.ncard : ℝ) * δ := by
      rw [Finset.sum_congr rfl fun i hi ↦ congrArg (Nat.cast (R := ℝ))
        (hSdeg i ((Set.Finite.mem_toFinset _).mp hi)), Finset.sum_const, nsmul_eq_mul]
      simp [δ, Set.ncard_eq_toFinset_card S (Set.toFinite S)]
    have hS_mul : (S.ncard : ℝ) * (-tR * lam * (1 - c ^ k) + kR * δ * (1 + c ^ t)) =
        tR * (kR * m - n * lam) := by
      have hid := hdiff_ident hS; rw [heval_zero, hdeg_eq_sum] at hid; linarith
    have hS_eq_bound : (S.ncard : ℝ) = (tR * (kR * m - n * lam) * (-lam) ^ q) /
        ((kR - tR) * δ ^ p + (kR * δ - tR * lam) * (-lam) ^ q) := by
      rw [hcoeff_eq] at hS_mul; rw [eq_div_iff hdenom_pos.ne']
      have hmul := congrArg (· * (-lam) ^ q) hS_mul
      rw [mul_assoc, div_mul_cancel₀ _ hq_ne] at hmul; linarith
    exact le_antisymm (H.tIndepNum_le_even_hoffman_bound hk_even ht_odd ht_pos ht_lt hV hU hm)
      (hS_eq_bound.symm.trans_le (by
        exact_mod_cast H.ncard_le_tIndepNum_of_isTIndepSet (Set.toFinite V(H)) hS))

/-- **Regular even–odd bipartite hypergraph realization**: For a `d`-regular (`1 ≤ d`),
`k`-uniform (`Even k`), spanning (`V(H) = Set.univ`) hypergraph `H` on a nonempty finite vertex type
`V` admitting a subset `V₁ : Set V` such that every hyperedge intersects `V₁` in `t` vertices
(`Odd t`, `0 < t < k`): `H.spectralRadius k = d`, `H.minHEigenvalue k = -d`, `V₁` satisfies all
equality conditions of `tIndepNum_eq_even_hoffman_bound_iff`, and `H.tIndepNum t = V₁.ncard`
attains the even-uniform Hoffman bound. -/
theorem even_odd_bipartite_regular_minHEigenvalue_and_equality [Nonempty V] {k t d : ℕ}
    (hk_even : Even k) (ht_odd : Odd t) (ht_pos : 0 < t) (ht_lt : t < k) (hd : 1 ≤ d)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k)
    (hreg : H.IsRegularOfDegree d) {V₁ : Set V}
    (hpart : ∀ e ∈ E(H), (e ∩ V₁).ncard = t) :
    let n : ℝ := (Fintype.card V : ℝ); let m : ℝ := (H.size : ℝ)
    let δ : ℝ := (H.minDegree : ℝ); let lam : ℝ := H.minHEigenvalue k
    H.spectralRadius k = (d : ℝ) ∧ H.minHEigenvalue k = -(d : ℝ) ∧ H.IsTIndepSet t V₁ ∧
      (∀ i ∈ V₁, H.degree i = H.minDegree) ∧
      (∀ i ∉ V₁, (({e ∈ H.incEdges i | (e ∩ V₁).Nonempty}).ncard : ℝ) =
        ((-lam) ^ ((k : ℝ) / ((k : ℝ) - t)) +
          (H.degree i : ℝ) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) /
            (δ ^ ((t : ℝ) / ((k : ℝ) - t)) + (-lam) ^ ((t : ℝ) / ((k : ℝ) - t)))) ∧
      (H.tIndepNum t : ℝ) = (V₁.ncard : ℝ) ∧
      (H.tIndepNum t : ℝ) = (t * (k * m - n * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) /
          (((k : ℝ) - t) * δ ^ ((k : ℝ) / ((k : ℝ) - t)) +
            (k * δ - t * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hdeg : ∀ i : V, H.degree i = d := (H.isRegularOfDegree_iff_of_vertexSet_eq_univ hV d).mp hreg
  have hminDeg : H.minDegree = d := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine le_antisymm ((H.minDegree_le_degree (hV.symm ▸ Set.mem_univ v₀)).trans_eq (hdeg v₀)) ?_
    rw [minDegree_def]; refine le_csInf ((Set.univ_nonempty.image H.degree).mono (by simp [hV])) ?_
    rintro _ ⟨i, _, rfl⟩; exact (hdeg i).ge
  have hm : 1 ≤ H.size := by
    have hsum := hU.sum_degree_eq_mul_size_univ
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    by_contra! h0; have hsz : H.size = 0 := by omega
    rw [hsz, mul_zero] at hsum
    have hpos : 0 < Fintype.card V * d := Nat.mul_pos Fintype.card_pos hd; omega
  have hspec : H.spectralRadius k = (d : ℝ) := hreg.spectralRadius_eq hk1 hV hU
  let x : V → ℝ := fun v ↦ if v ∈ V₁ then 1 else -1
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hv := congrFun h0 v₀; dsimp [x] at hv; split_ifs at hv <;> linarith
  have hkt_odd : Odd (k - t) := by
    obtain ⟨a, ha⟩ := hk_even; obtain ⟨b, hb⟩ := ht_odd; exact ⟨a - b - 1, by omega⟩
  have hkt1_even : Even (k - 1 - t) := by
    obtain ⟨a, ha⟩ := hk_even; obtain ⟨b, hb⟩ := ht_odd; exact ⟨a - b - 1, by omega⟩
  have hk1_odd : Odd (k - 1) := by obtain ⟨a, ha⟩ := hk_even; exact ⟨a - 1, by omega⟩
  have heig : (H.adjTensor k).IsEigenvector (-(d : ℝ)) x := by
    refine ⟨hx_ne, funext fun i ↦ ?_⟩
    rw [H.contract_adjTensor_apply hk1 hU x i, Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply]
    have hinter_of : ∀ {e : Finset V}, (e : Set V) ∈ E(H) → #(e.filter (· ∈ V₁)) = t :=
      fun {e} heE ↦ by
        have := hpart (e : Set V) heE
        rwa [show ((e : Set V) ∩ V₁) = ((e.filter (· ∈ V₁) : Finset V) : Set V) by ext v; simp,
          Set.ncard_coe_finset] at this
    by_cases hi : i ∈ V₁
    · rw [Finset.sum_congr rfl fun e he ↦ by
          rcases mem_incEdgeFinset.mp he with ⟨heE, hi_e⟩
          simpa [x, hkt_odd.neg_one_pow] using
            (prod_erase_ite_eq ht_pos ht_lt hU heE hi_e (hinter_of heE) 1 (-1)).1 hi,
        Finset.sum_const, H.card_incEdgeFinset i, hdeg i, nsmul_eq_mul]; simp [x, hi]
    · rw [Finset.sum_congr rfl fun e he ↦ by
          rcases mem_incEdgeFinset.mp he with ⟨heE, hi_e⟩
          simpa [x, hkt1_even.neg_one_pow] using
            (prod_erase_ite_eq ht_pos ht_lt hU heE hi_e (hinter_of heE) 1 (-1)).2 hi,
        Finset.sum_const, H.card_incEdgeFinset i, hdeg i, nsmul_eq_mul]
      simp [x, hi, hk1_odd.neg_one_pow]
  have hmin_eig : H.minHEigenvalue k = -(d : ℝ) := by
    refine le_antisymm ?_ ?_
    · rw [minHEigenvalue_def, Hypermatrix.minHEigenvalue_def]
      refine csInf_le ⟨-(H.spectralRadius k), fun μ hμ ↦ ?_⟩ ⟨x, heig⟩
      rw [spectralRadius_def]; exact neg_le_of_abs_le (Hypermatrix.abs_le_spectralRadius hk1
        (((H.adjTensor k).isHEigenvalue_iff_isEigenvalue μ).mp hμ))
    · have habs := Hypermatrix.abs_le_spectralRadius hk1
        (((H.adjTensor k).isHEigenvalue_iff_isEigenvalue _).mp
          ((H.adjTensor k).minHEigenvalue_mem_hEigenvalueSet hk_even hk2
            (H.isSymmetric_adjTensor k)))
      rw [← spectralRadius_def, hspec] at habs; exact neg_le_of_abs_le habs
  have hV₁_indep : H.IsTIndepSet t V₁ :=
    ⟨hV.symm ▸ Set.subset_univ _, fun e he ↦ Or.inr (hpart e he)⟩
  have hV₁_deg : ∀ i ∈ V₁, H.degree i = H.minDegree := fun i _ ↦ (hdeg i).trans hminDeg.symm
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hkt_pos : (0 : ℝ) < (k : ℝ) - (t : ℝ) := sub_pos.mpr (by exact_mod_cast ht_lt)
  have hpq : ((k : ℝ) / ((k : ℝ) - t)) = ((t : ℝ) / ((k : ℝ) - t)) + 1 := by
    rw [← div_self hkt_pos.ne', ← add_div, add_sub_cancel]
  have hpow_pos : (0 : ℝ) < (d : ℝ) ^ ((t : ℝ) / ((k : ℝ) - t)) := Real.rpow_pos_of_pos hd_pos _
  have hV₁_not : ∀ i ∉ V₁, (({e ∈ H.incEdges i | (e ∩ V₁).Nonempty}).ncard : ℝ) =
        ((-H.minHEigenvalue k) ^ ((k : ℝ) / ((k : ℝ) - t)) +
          (H.degree i : ℝ) * (-H.minHEigenvalue k) ^ ((t : ℝ) / ((k : ℝ) - t))) /
            ((H.minDegree : ℝ) ^ ((t : ℝ) / ((k : ℝ) - t)) +
              (-H.minHEigenvalue k) ^ ((t : ℝ) / ((k : ℝ) - t))) := fun i _ ↦ by
    have hinc_eq : {e ∈ H.incEdges i | (e ∩ V₁).Nonempty} = H.incEdges i := by
      ext e; simp only [Set.mem_ofPred_eq, mem_incEdges_iff, and_iff_left_iff_imp]; rintro ⟨heE, _⟩
      exact (Set.ncard_pos ((hU.finite_of_mem heE).inter_of_left V₁)).mp
        (by rw [hpart e heE]; exact ht_pos)
    rw [hinc_eq, ← degree_def, hdeg i, hminDeg, hmin_eig, neg_neg, hpq, Real.rpow_add hd_pos,
      Real.rpow_one]; field_simp [hpow_pos.ne']
  have hbound_eq := (H.tIndepNum_eq_even_hoffman_bound_iff hk_even ht_odd ht_pos ht_lt hV hU hm).mpr
    ⟨V₁, hV₁_indep, hV₁_deg, hV₁_not⟩
  have hV₁_card : (H.tIndepNum t : ℝ) = (V₁.ncard : ℝ) := by
    have hsum_V₁ : (V₁.ncard : ℝ) * (d : ℝ) = (t : ℝ) * (H.size : ℝ) := by
      have hhit := sum_degree_on_tIndepSet hV₁_indep
      have hE_eq : hitEdges H V₁ = H.edgeFinset := Finset.filter_eq_self.mpr fun e he ↦
        (Set.ncard_pos ((hU.finite_of_mem (mem_edgeFinset.mp he)).inter_of_left V₁)).mp
          (by rw [hpart (e : Set V) (mem_edgeFinset.mp he)]; exact ht_pos)
      rw [hE_eq, H.card_edgeFinset, Finset.sum_congr rfl fun i _ ↦ hdeg i, Finset.sum_const,
        smul_eq_mul] at hhit
      have hhit_R : ((#(Set.toFinite V₁).toFinset : ℝ) * (d : ℝ)) = (t : ℝ) * (H.size : ℝ) := by
        exact_mod_cast hhit
      simpa [Set.ncard_eq_toFinset_card V₁ (Set.toFinite V₁)] using hhit_R
    have hsum_all : (Fintype.card V : ℝ) * (d : ℝ) = (k : ℝ) * (H.size : ℝ) := by
      have h := hU.sum_degree_eq_mul_size_univ
      simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h; exact_mod_cast h
    rw [hbound_eq, hminDeg, hmin_eig, neg_neg, hpq, Real.rpow_add hd_pos, Real.rpow_one]
    have hden_ne : ((k : ℝ) - t) * ((d : ℝ) ^ ((t : ℝ) / ((k : ℝ) - t)) * (d : ℝ)) +
        ((k : ℝ) * (d : ℝ) - t * -(d : ℝ)) * (d : ℝ) ^ ((t : ℝ) / ((k : ℝ) - t)) ≠ 0 := by
      have : 0 < (2 * (k : ℝ) * (d : ℝ)) * (d : ℝ) ^ ((t : ℝ) / ((k : ℝ) - t)) := by positivity
      linarith
    refine Eq.symm ((eq_div_iff hden_ne).mpr ?_)
    set hpow_d : ℝ := (d : ℝ) ^ ((t : ℝ) / ((k : ℝ) - t))
    calc (V₁.ncard : ℝ) * (((k : ℝ) - t) * (hpow_d * (d : ℝ)) +
          ((k : ℝ) * (d : ℝ) - t * -(d : ℝ)) * hpow_d)
        = 2 * (k : ℝ) * ((V₁.ncard : ℝ) * (d : ℝ)) * hpow_d := by ring
      _ = 2 * (k : ℝ) * ((t : ℝ) * (H.size : ℝ)) * hpow_d := by rw [hsum_V₁]
      _ = (t : ℝ) * ((k : ℝ) * (H.size : ℝ) - (Fintype.card V : ℝ) * -(d : ℝ)) * hpow_d := by
          linear_combination -(t : ℝ) * hpow_d * hsum_all
  exact ⟨hspec, hmin_eig, hV₁_indep, hV₁_deg, hV₁_not, hV₁_card, hbound_eq⟩

/-- **Even-uniform Hoffman bound for strong independence (`t = 1`)**: Specialization of
`tIndepNum_le_even_hoffman_bound` to `H.tIndepNum 1` for even `2 ≤ k` and `1 ≤ H.size`. -/
theorem tIndepNum_one_le_even_hoffman_bound {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k) (hm : 1 ≤ H.size) :
    let n : ℝ := (Fintype.card V : ℝ); let m : ℝ := (H.size : ℝ)
    let δ : ℝ := (H.minDegree : ℝ); let lam : ℝ := H.minHEigenvalue k
    (H.tIndepNum 1 : ℝ) ≤ ((k * m - n * lam) * (-lam) ^ ((1 : ℝ) / ((k : ℝ) - 1))) /
        (((k : ℝ) - 1) * δ ^ ((k : ℝ) / ((k : ℝ) - 1)) +
          (k * δ - lam) * (-lam) ^ ((1 : ℝ) / ((k : ℝ) - 1))) := by
  simpa using H.tIndepNum_le_even_hoffman_bound hk_even odd_one Nat.one_pos (by omega) hV hU hm

/-- **Even-uniform Hoffman equality for strong independence (`t = 1`)**: Exact equality criterion
for `H.tIndepNum 1` in an even-uniform hypergraph (`2 ≤ k`, `1 ≤ H.size`). -/
theorem tIndepNum_one_eq_even_hoffman_bound_iff {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k) (hm : 1 ≤ H.size) :
    let n : ℝ := (Fintype.card V : ℝ); let m : ℝ := (H.size : ℝ)
    let δ : ℝ := (H.minDegree : ℝ); let lam : ℝ := H.minHEigenvalue k
    (H.tIndepNum 1 : ℝ) = ((k * m - n * lam) * (-lam) ^ ((1 : ℝ) / ((k : ℝ) - 1))) /
          (((k : ℝ) - 1) * δ ^ ((k : ℝ) / ((k : ℝ) - 1)) +
            (k * δ - lam) * (-lam) ^ ((1 : ℝ) / ((k : ℝ) - 1))) ↔
      ∃ S : Set V, H.IsTIndepSet 1 S ∧ (∀ i ∈ S, H.degree i = H.minDegree) ∧ ∀ i ∉ S,
          (({e ∈ H.incEdges i | (e ∩ S).Nonempty}).ncard : ℝ) =
            ((-lam) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (H.degree i : ℝ) * (-lam) ^ ((1 : ℝ) / ((k : ℝ) - 1))) /
                (δ ^ ((1 : ℝ) / ((k : ℝ) - 1)) + (-lam) ^ ((1 : ℝ) / ((k : ℝ) - 1))) := by
  simpa using H.tIndepNum_eq_even_hoffman_bound_iff hk_even odd_one Nat.one_pos (by omega) hV hU hm

/-- **Signed adjacency tensor Hoffman bound for even `t`**: For an even-uniform (`Even k`),
nonempty (`1 ≤ H.size`), spanning (`V(H) = Set.univ`) hypergraph `H` on `V`, and any even `t`
with `0 < t < k`, there exists a signed adjacency tensor `A ∈ H.signedAdjTensors k` with
`A.minHEigenvalue < 0` satisfying the Hoffman-type upper bound on `H.tIndepNum t`. -/
theorem exists_isSignedAdjTensor_tIndepNum_le {k t : ℕ} (hk_even : Even k) (ht_even : Even t)
    (ht_pos : 0 < t) (ht_lt : t < k) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform k) (hm : 1 ≤ H.size) :
    ∃ A ∈ H.signedAdjTensors k, A.minHEigenvalue < 0 ∧
      let n : ℝ := (Fintype.card V : ℝ); let m : ℝ := (H.size : ℝ)
      let δ : ℝ := (H.minDegree : ℝ); let lam : ℝ := A.minHEigenvalue
      (H.tIndepNum t : ℝ) ≤ (t * (k * m - n * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) /
          (((k : ℝ) - t) * δ ^ ((k : ℝ) / ((k : ℝ) - t)) +
            (k * δ - t * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) := by
  classical
  have : Nonempty V := nonempty_of_uniform_size_pos (by omega) hU hm
  obtain ⟨S, hS, hS_card⟩ := exists_isTIndepSet_ncard_eq_tIndepNum (Set.toFinite V(H)) t
  have hkt_even : Even (k - t) := by
    obtain ⟨a, ha⟩ := hk_even; obtain ⟨b, hb⟩ := ht_even; exact ⟨a - b, by omega⟩
  let w : Finset V → ℝ := fun e ↦ if ((e : Set V) ∩ S).Nonempty then
    -(1 / ((k - 1).factorial : ℝ)) else 1 / ((k - 1).factorial : ℝ)
  let A : Hypermatrix k V ℝ := fun m ↦ if Set.range m ∈ E(H) then
    if (Set.range m ∩ S).Nonempty then -(1 / ((k - 1).factorial : ℝ))
    else 1 / ((k - 1).factorial : ℝ) else 0
  have hA_symm : A.IsSymmetric := (Hypermatrix.isSymmetric_iff A).mpr fun σ m ↦ by
    simp only [A, show Set.range (m ∘ σ) = Set.range m by
      rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]]
  have hA_signed : H.IsSignedAdjTensor k A := ⟨hA_symm, fun m ↦ ⟨fun hmE ↦ by
    dsimp only [A]; simp only [hmE, ↓reduceIte]; split_ifs <;> simp,
    fun hmE ↦ by dsimp only [A]; simp only [hmE, ↓reduceIte]⟩⟩
  have hA_neg : A.minHEigenvalue < 0 :=
    lt_of_le_of_lt (hA_signed.minHEigenvalue_le_neg_one hk_even (by omega) hU hm) (by norm_num)
  have hA_eval_S : ∀ c : ℝ, 0 ≤ c → ∃ x : V → ℝ, (∑ i : V, x i ^ k = (S.ncard : ℝ) * c ^ k +
        ((Fintype.card V : ℝ) - (S.ncard : ℝ))) ∧
        A.eval x = (k : ℝ) * (-(c ^ t) * (#(hitEdges H S) : ℝ) +
          ((H.size : ℝ) - (#(hitEdges H S) : ℝ))) := fun c _ ↦ by
    let x : V → ℝ := fun i ↦ if i ∈ S then c else -1
    refine ⟨x, by rw [sum_pow_ite_eq S c (-1), hk_even.neg_one_pow, mul_one], ?_⟩
    rw [sum_tuples_edge_weighted hU A (fun m hmE ↦ by simp [A, hmE]) w
      (fun e heE m hm ↦ by simp [A, w, hm, heE]) x]
    have hfact := factorial_mul_inv_sub_one (by omega : 1 ≤ k)
    have hterm : ∀ e ∈ H.edgeFinset, (k.factorial : ℝ) * (w e * ∏ v ∈ e, x v) =
        (k : ℝ) * (if ((e : Set V) ∩ S).Nonempty then -(c ^ t) else 1) := fun e heE ↦ by
      have he_card : #e = k := hU.card_eq_of_mem_edgeFinset heE
      by_cases hhit : ((e : Set V) ∩ S).Nonempty
      · have hinter := card_filter_inter_eq_t_of_nonempty hS (mem_edgeFinset.mp heE) hhit
        have hprod : ∏ v ∈ e, x v = c ^ t := by
          dsimp only [x]
          rw [prod_ite_eq_of_filter_card hinter (by omega : #e = t + (k - t)) c (-1),
            hkt_even.neg_one_pow, mul_one]
        simp only [w, hhit, ↓reduceIte]; rw [hprod]
        calc (k.factorial : ℝ) * (-(1 / ((k - 1).factorial : ℝ)) * c ^ t)
            = -((k.factorial : ℝ) * (1 / ((k - 1).factorial : ℝ)) * c ^ t) := by ring
          _ = (k : ℝ) * -(c ^ t) := by rw [hfact]; ring
      · have h0 : #(e.filter (· ∈ S)) = 0 := Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun v hv hS' ↦ hhit ⟨v, hv, hS'⟩)
        have hprod : ∏ v ∈ e, x v = 1 := by
          dsimp only [x]
          rw [prod_ite_eq_of_filter_card (k₂ := k) h0 (by omega) c (-1), pow_zero, one_mul,
            hk_even.neg_one_pow]
        simp only [w, hhit, ↓reduceIte]; rw [hprod, mul_one, hfact, mul_one]
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
    exact (sum_hit_miss_const H S (fun e ↦ if ((e : Set V) ∩ S).Nonempty then -(c ^ t) else 1)
      (-(c ^ t)) 1 (fun _ _ h ↦ by simp only [h, ↓reduceIte])
      (fun _ _ h ↦ by simp only [h, ↓reduceIte])).trans (by ring)
  refine ⟨A, (H.mem_signedAdjTensors_iff k A).mpr hA_signed, hA_neg, ?_⟩
  simpa [← hS_card] using hoffman_algebra_core ht_pos ht_lt hV hS hA_neg
    (fun x ↦ A.minHEigenvalue_mul_sum_pow_le hk_even (by omega) hA_symm x) hA_eval_S
end HoffmanBounds
/-! ### Section 4: Concrete `Fin 4` non-vacuity and equality witnesses -/
section Witnesses
/-- The single `4`-edge uniform hypergraph on `Fin 4` with `V = Set.univ` and `E = {Set.univ}`. -/
def singleUnivFinFour : Hypergraph (Fin 4) where
  vertexSet := Set.univ; edgeSet := {Set.univ}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _
lemma singleUnivFinFour_vertexSet : singleUnivFinFour.vertexSet = Set.univ := rfl
lemma singleUnivFinFour_edgeSet : singleUnivFinFour.edgeSet = {Set.univ} := rfl
/-- `singleUnivFinFour` is `4`-uniform, `1`-regular, and has size `1`. -/
theorem singleUnivFinFour_uniform_regular :
    singleUnivFinFour.IsUniform 4 ∧ singleUnivFinFour.IsRegularOfDegree 1 ∧
      singleUnivFinFour.size = 1 := by
  refine ⟨fun e he ↦ ?_, fun v _ ↦ ?_, ?_⟩
  · rw [singleUnivFinFour_edgeSet, Set.mem_singleton_iff] at he; subst he
    exact ⟨Set.toFinite _, by simp⟩
  · have hinc : singleUnivFinFour.incEdges v = {Set.univ} := by
      ext e; simp only [mem_incEdges_iff, singleUnivFinFour_edgeSet, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Set.mem_univ v⟩⟩
    rw [degree_def, hinc, Set.ncard_singleton]
  · rw [size_def, singleUnivFinFour_edgeSet, Set.ncard_singleton]
/-- Positive and negative non-vacuity witnesses for `Hypergraph.IsTIndepSet` on `Fin 4`. -/
theorem exists_isTIndepSet_and_not_isTIndepSet_fin_four :
    (∃ (H : Hypergraph (Fin 4)) (S : Set (Fin 4)), H.IsTIndepSet 1 S ∧ S.Nonempty) ∧
      ∃ (H : Hypergraph (Fin 4)) (S : Set (Fin 4)), ¬ H.IsTIndepSet 1 S := by
  refine ⟨⟨singleUnivFinFour, {0}, ⟨Set.subset_univ _, fun e he ↦ ?_⟩, ⟨0, rfl⟩⟩,
    ⟨singleUnivFinFour, {0, 1}, fun hS ↦ ?_⟩⟩
  · rw [singleUnivFinFour_edgeSet, Set.mem_singleton_iff] at he; subst he; simp
  · have hnc := hS.ncard_inter_eq_zero_or (e := Set.univ) (by rw [singleUnivFinFour_edgeSet]; rfl)
    rw [Set.univ_inter, Set.ncard_pair (by decide)] at hnc; omega
/-- Positive and negative non-vacuity witnesses for `Hypergraph.IsSignedAdjTensor` on `Fin 4`. -/
theorem exists_isSignedAdjTensor_and_not_isSignedAdjTensor_fin_four :
    (∃ (H : Hypergraph (Fin 4)) (A : Hypermatrix 4 (Fin 4) ℝ), H.IsSignedAdjTensor 4 A) ∧
      ∃ (H : Hypergraph (Fin 4)) (A : Hypermatrix 4 (Fin 4) ℝ), ¬ H.IsSignedAdjTensor 4 A := by
  refine ⟨⟨singleUnivFinFour, singleUnivFinFour.adjTensor 4,
      singleUnivFinFour.isSignedAdjTensor_adjTensor 4⟩,
    ⟨singleUnivFinFour, (0 : Hypermatrix 4 (Fin 4) ℝ), fun hA ↦ ?_⟩⟩
  have habs := (hA.2 id).1 (by rw [singleUnivFinFour_edgeSet, Set.mem_singleton_iff, Set.range_id])
  norm_num at habs

/-- Concrete `Fin 4` verification of `minHEigenvalue`, `tIndepNum`, the even-uniform Hoffman bound
(`t = 1, 3`), the regular even–odd bipartite realization (`t = 1`), and the signed adjacency tensor
bound (`t = 2`) on `singleUnivFinFour`. -/
theorem singleUnivFinFour_witnesses :
    singleUnivFinFour.minHEigenvalue 4 = -1 ∧ singleUnivFinFour.tIndepNum 1 = 1 ∧
      singleUnivFinFour.tIndepNum 3 = 3 ∧ singleUnivFinFour.tIndepNum 2 = 2 ∧
      (∃ A ∈ singleUnivFinFour.signedAdjTensors 4, A.minHEigenvalue < 0 ∧
        (singleUnivFinFour.tIndepNum 2 : ℝ) ≤ (2 * (4 * (singleUnivFinFour.size : ℝ) -
            (Fintype.card (Fin 4) : ℝ) * A.minHEigenvalue) *
            (-A.minHEigenvalue) ^ ((2 : ℝ) / ((4 : ℝ) - 2))) /
            (((4 : ℝ) - 2) * (singleUnivFinFour.minDegree : ℝ) ^ ((4 : ℝ) / ((4 : ℝ) - 2)) +
              (4 * (singleUnivFinFour.minDegree : ℝ) - 2 * A.minHEigenvalue) *
                (-A.minHEigenvalue) ^ ((2 : ℝ) / ((4 : ℝ) - 2)))) := by
  obtain ⟨hU, hreg, _⟩ := singleUnivFinFour_uniform_regular
  have hex1 := singleUnivFinFour.even_odd_bipartite_regular_minHEigenvalue_and_equality
    (k := 4) (t := 1) (d := 1) (by decide) odd_one (by decide) (by decide) (by decide)
    singleUnivFinFour_vertexSet hU hreg (V₁ := {0}) (fun e he ↦ by
      rw [singleUnivFinFour_edgeSet, Set.mem_singleton_iff] at he; subst he; simp)
  have hex3 := singleUnivFinFour.even_odd_bipartite_regular_minHEigenvalue_and_equality
    (k := 4) (t := 3) (d := 1) (by decide) (by decide : Odd 3) (by decide) (by decide) (by decide)
    singleUnivFinFour_vertexSet hU hreg (V₁ := {0, 1, 2}) (fun e he ↦ by
      rw [singleUnivFinFour_edgeSet, Set.mem_singleton_iff] at he; subst he
      rw [Set.univ_inter, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)])
  have ht1 : singleUnivFinFour.tIndepNum 1 = 1 := Nat.cast_injective (R := ℝ) (by
    have h1 := hex1.2.2.2.2.2.1; rw [Set.ncard_singleton] at h1; simpa using h1)
  have ht3 : singleUnivFinFour.tIndepNum 3 = 3 := Nat.cast_injective (R := ℝ) (by
    have h3 := hex3.2.2.2.2.2.1
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)] at h3; simpa using h3)
  have ht2 : singleUnivFinFour.tIndepNum 2 = 2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨S, hS, hS_card⟩ :=
        exists_isTIndepSet_ncard_eq_tIndepNum (Set.toFinite V(singleUnivFinFour)) 2
      have hnc := hS.ncard_inter_eq_zero_or (e := Set.univ) (by rw [singleUnivFinFour_edgeSet]; rfl)
      rw [Set.univ_inter, hS_card] at hnc; rcases hnc with h0 | h2 <;> omega
    · have hS2 : singleUnivFinFour.IsTIndepSet 2 {0, 1} := ⟨Set.subset_univ _, fun e he ↦ by
        rw [singleUnivFinFour_edgeSet, Set.mem_singleton_iff] at he; subst he
        rw [Set.univ_inter, Set.ncard_pair (by decide)]; exact Or.inr rfl⟩
      have hle := singleUnivFinFour.ncard_le_tIndepNum_of_isTIndepSet
        (Set.toFinite V(singleUnivFinFour)) hS2
      rwa [Set.ncard_pair (by decide)] at hle
  exact ⟨by simpa using hex1.2.1, ht1, ht3, ht2,
    singleUnivFinFour.exists_isSignedAdjTensor_tIndepNum_le (k := 4) (t := 2) (by decide)
      (by decide) (by decide) (by decide) singleUnivFinFour_vertexSet hU (by omega)⟩
end Witnesses
end Hypergraph
