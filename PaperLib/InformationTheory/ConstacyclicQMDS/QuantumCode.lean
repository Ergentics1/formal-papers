module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Multi-Qudit Hilbert Spaces and Knill–Laflamme Error Detection/Correction

This module develops the Hilbert-space foundations of `q`-ary quantum error-correcting codes on
finite coordinate sets:

1. **Multi-qudit Hilbert spaces and local operators** (`QuantumInformation.QuditSpace`,
   `QuantumInformation.quditKet`, `QuantumInformation.opMat`, `QuantumInformation.matOp`,
   `QuantumInformation.IsSupportedOn`): the finite-dimensional complex Hilbert space
   `EuclideanSpace ℂ (ι → Q)` with computational basis `|x⟩` and local operator support predicates.
2. **Knill–Laflamme error detection and error correction**
   (`QuantumInformation.DetectsQuantumErrors`, `QuantumInformation.DetectsQuantumErrorsPure`,
   `QuantumInformation.CorrectsQuantumErrors`, `QuantumInformation.IsQuantumCode`,
   `QuantumInformation.IsQuantumCodeQary`, `QuantumInformation.IsQuantumMDS`,
   `QuantumInformation.detectsQuantumErrors_two_mul_iff_correctsQuantumErrors`): equivalence of
   detecting `2 e` quantum errors and correcting `e` quantum errors, and `((n, K, d))_q` quantum
   codes with purity enforced in the one-dimensional case `K = 1`.

## Main declarations

- `QuantumInformation.QuditSpace`, `QuantumInformation.quditKet`
- `QuantumInformation.IsSupportedOn`
- `QuantumInformation.DetectsQuantumErrors`, `QuantumInformation.DetectsQuantumErrorsPure`,
  `QuantumInformation.CorrectsQuantumErrors`
- `QuantumInformation.IsQuantumCode`, `QuantumInformation.IsQuantumCodeQary`,
  `QuantumInformation.IsQuantumMDS`
- `QuantumInformation.detectsQuantumErrors_two_mul_iff_correctsQuantumErrors`
- `QuantumInformation.not_isQuantumCode_span_quditKet_of_two_le`
-/

@[expose] public section

open Finset BigOperators
open scoped InnerProductSpace

namespace QuantumInformation

section QuditSpaceAndLocalOperators

/-- The `n`-qudit complex Hilbert space `ℓ²(ι → Q, ℂ)` for alphabet `Q` and coordinate set `ι`. -/
abbrev QuditSpace (Q ι : Type*) : Type _ :=
  EuclideanSpace ℂ (ι → Q)

/-- Computational basis ket `|x⟩ ∈ QuditSpace Q ι` associated with configuration `x : ι → Q`. -/
noncomputable def quditKet {Q ι : Type*} [Fintype ι] [DecidableEq Q] (x : ι → Q) :
    QuditSpace Q ι :=
  EuclideanSpace.single x 1

/-- Definitional representation of `quditKet x` as `EuclideanSpace.single x 1`. -/
theorem quditKet_def {Q ι : Type*} [Fintype ι] [DecidableEq Q] (x : ι → Q) :
    quditKet x = EuclideanSpace.single x 1 :=
  rfl

/-- Coordinate evaluation of `quditKet x` at configuration `y : ι → Q`. -/
@[simp, grind =]
theorem quditKet_apply {Q ι : Type*} [Fintype ι] [DecidableEq Q] (x y : ι → Q) :
    (quditKet x).ofLp y = if y = x then 1 else 0 := by
  simp [quditKet_def]

/-- Linear operator on `QuditSpace Q ι` synthesized from a computational-basis kernel `M`. -/
noncomputable def matOp {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι]
    (M : (ι → Q) → (ι → Q) → ℂ) : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι where
  toFun ψ := WithLp.toLp 2 fun x ↦ ∑ y : ι → Q, M x y * ψ.ofLp y
  map_add' ψ φ := by
    ext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext x
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Coordinate evaluation of `matOp M ψ`. -/
@[simp, grind =]
theorem matOp_apply {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι]
    (M : (ι → Q) → (ι → Q) → ℂ) (ψ : QuditSpace Q ι) (x : ι → Q) :
    (matOp M ψ).ofLp x = ∑ y : ι → Q, M x y * ψ.ofLp y :=
  rfl

variable {Q ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι] [DecidableEq ι]

/-- Inner product `⟪quditKet x, ψ⟫_ℂ` extracts the `x`-amplitude `ψ.ofLp x`. -/
@[simp]
theorem inner_quditKet_left (x : ι → Q) (ψ : QuditSpace Q ι) :
    ⟪quditKet x, ψ⟫_ℂ = ψ.ofLp x := by
  rw [quditKet_def, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Inner product `⟪ψ, quditKet x⟫_ℂ` extracts `star (ψ.ofLp x)`. -/
@[simp]
theorem inner_quditKet_right (ψ : QuditSpace Q ι) (x : ι → Q) :
    ⟪ψ, quditKet x⟫_ℂ = star (ψ.ofLp x) := by
  rw [quditKet_def, EuclideanSpace.inner_single_right, one_mul, RCLike.star_def]

/-- Expansion of any state `ψ : QuditSpace Q ι` in the computational basis `quditKet`. -/
theorem sum_ofLp_smul_quditKet (ψ : QuditSpace Q ι) :
    ∑ x : ι → Q, ψ.ofLp x • quditKet x = ψ := by
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, quditKet_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Computational-basis matrix entry `⟪quditKet x, E (quditKet y)⟫_ℂ` of a linear operator `E`. -/
noncomputable def opMat (E : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι) (x y : ι → Q) : ℂ :=
  ⟪quditKet x, E (quditKet y)⟫_ℂ

/-- Definitional formula `opMat E x y = ⟪quditKet x, E (quditKet y)⟫_ℂ`. -/
theorem opMat_def (E : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι) (x y : ι → Q) :
    opMat E x y = ⟪quditKet x, E (quditKet y)⟫_ℂ :=
  rfl

/-- Scalar linearity `opMat (c • E) x y = c * opMat E x y`. -/
@[simp]
theorem opMat_smul (c : ℂ) (E : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι) (x y : ι → Q) :
    opMat (c • E) x y = c * opMat E x y := by
  rw [opMat_def, LinearMap.smul_apply, inner_smul_right, opMat_def]

/-- Finite-sum linearity `opMat (∑ a ∈ s, F a) x y = ∑ a ∈ s, opMat (F a) x y`. -/
@[simp]
theorem opMat_sum {α : Type*} (s : Finset α) (F : α → QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι)
    (x y : ι → Q) :
    opMat (∑ a ∈ s, F a) x y = ∑ a ∈ s, opMat (F a) x y := by
  rw [opMat_def, LinearMap.sum_apply, inner_sum]
  rfl

/-- Matrix entry `opMat (matOp M) x y` recovers `M x y`. -/
@[simp]
theorem opMat_matOp (M : (ι → Q) → (ι → Q) → ℂ) (x y : ι → Q) :
    opMat (matOp M) x y = M x y := by
  simp [opMat, matOp_apply]

/-- Coordinate evaluation `(E ψ).ofLp x` via `opMat E`. -/
theorem apply_ofLp_eq_sum_opMat (E : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι) (ψ : QuditSpace Q ι)
    (x : ι → Q) :
    (E ψ).ofLp x = ∑ y : ι → Q, opMat E x y * ψ.ofLp y := by
  conv_lhs => rw [← sum_ofLp_smul_quditKet ψ, map_sum]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, opMat, inner_quditKet_left, mul_comm]

/-- Sesquilinear expansion of `⟪ψ, E φ⟫_ℂ` in terms of `opMat E`. -/
theorem inner_op_eq_sum_opMat (E : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι)
    (ψ φ : QuditSpace Q ι) :
    ⟪ψ, E φ⟫_ℂ = ∑ x : ι → Q, ∑ y : ι → Q, star (ψ.ofLp x) * φ.ofLp y * opMat E x y := by
  conv_lhs => rw [← sum_ofLp_smul_quditKet ψ, ← sum_ofLp_smul_quditKet φ, map_sum]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [inner_smul_left, map_smul, inner_smul_right, RCLike.star_def, opMat]
  ring

/-- Two operators on `QuditSpace Q ι` are equal iff their `opMat` kernels agree. -/
theorem opMat_ext {E₁ E₂ : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι}
    (h : ∀ x y : ι → Q, opMat E₁ x y = opMat E₂ x y) : E₁ = E₂ := by
  ext ψ x
  rw [apply_ofLp_eq_sum_opMat, apply_ofLp_eq_sum_opMat]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [h x y]

/-- `matOp (opMat E) = E` for every linear operator `E`. -/
@[simp]
theorem matOp_opMat (E : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι) : matOp (opMat E) = E :=
  opMat_ext fun x y ↦ opMat_matOp (opMat E) x y

/-- Matrix entry of `LinearMap.adjoint E` is `star (opMat E y x)`. -/
@[simp]
theorem opMat_adjoint (E : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι) (x y : ι → Q) :
    opMat (LinearMap.adjoint E) x y = star (opMat E y x) := by
  rw [opMat, LinearMap.adjoint_inner_right, ← inner_conj_symm, RCLike.star_def, opMat]

/-- Matrix entry of a composition `E₁.comp E₂` is matrix multiplication of `opMat` kernels. -/
theorem opMat_comp (E₁ E₂ : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι) (x y : ι → Q) :
    opMat (E₁.comp E₂) x y = ∑ z : ι → Q, opMat E₁ x z * opMat E₂ z y := by
  rw [opMat, LinearMap.comp_apply, inner_quditKet_left, apply_ofLp_eq_sum_opMat]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [opMat, inner_quditKet_left]

/-- Predicate asserting that `E : End_ℂ(QuditSpace Q ι)` acts locally on `S : Finset ι` and as the
identity on `ι \ S`. -/
def IsSupportedOn (S : Finset ι) (E : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι) : Prop :=
  ∃ M : (S → Q) → (S → Q) → ℂ,
    ∀ x y : ι → Q,
      opMat E x y =
        if ∀ i ∉ S, x i = y i then M (fun i ↦ x i.1) (fun i ↦ y i.1) else 0

/-- Monotonicity of `IsSupportedOn` with respect to subset inclusion `S ⊆ T`. -/
theorem IsSupportedOn.mono {S T : Finset ι} (hST : S ⊆ T)
    {E : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι} (hE : IsSupportedOn S E) :
    IsSupportedOn T E := by
  obtain ⟨M, hM⟩ := hE
  refine ⟨fun u v ↦ if ∀ j : T, j.1 ∉ S → u j = v j then
      M (fun i ↦ u ⟨i.1, hST i.2⟩) (fun i ↦ v ⟨i.1, hST i.2⟩) else 0, fun x y ↦ ?_⟩
  rw [hM x y]
  by_cases houtT : ∀ i ∉ T, x i = y i
  · simp only [eq_true houtT, ↓reduceIte]
    by_cases hin : ∀ j : T, j.1 ∉ S → x j.1 = y j.1
    · have houtS : ∀ i ∉ S, x i = y i := fun i hiS ↦
        if hiT : i ∈ T then hin ⟨i, hiT⟩ hiS else houtT i hiT
      simp only [eq_true houtS, eq_true hin, ↓reduceIte]
    · have houtS : ¬ ∀ i ∉ S, x i = y i := fun h ↦ hin fun j hj ↦ h j.1 hj
      simp only [eq_false houtS, eq_false hin, ↓reduceIte]
  · have houtS : ¬ ∀ i ∉ S, x i = y i := fun h ↦ houtT fun i hiT ↦ h i fun hiS ↦ hiT (hST hiS)
    simp only [eq_false houtT, eq_false houtS, ↓reduceIte]

/-- `IsSupportedOn S` is preserved under taking Hilbert-space adjoints. -/
theorem IsSupportedOn.adjoint {S : Finset ι} {E : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι}
    (hE : IsSupportedOn S E) :
    IsSupportedOn S (LinearMap.adjoint E) := by
  obtain ⟨M, hM⟩ := hE
  refine ⟨fun u v ↦ star (M v u), fun x y ↦ ?_⟩
  rw [opMat_adjoint, hM y x]
  have hiff : (∀ i ∉ S, y i = x i) ↔ ∀ i ∉ S, x i = y i :=
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ eq_comm
  by_cases h : ∀ i ∉ S, x i = y i
  · have hyx : ∀ i ∉ S, y i = x i := hiff.mpr h
    simp only [eq_true h, eq_true hyx, ↓reduceIte]
  · have hyx : ¬ ∀ i ∉ S, y i = x i := fun hy ↦ h (hiff.mp hy)
    simp only [eq_false h, eq_false hyx, ↓reduceIte, star_zero]

/-- Reconstruct a configuration `z : ι → Q` from values on `S₁ ∩ S₂`, `x` on `S₂ \ S₁`, `y` on
`S₁ \ S₂`, and a fallback configuration outside `S₁ ∪ S₂`. -/
def glueInter (S₁ S₂ : Finset ι) (u v : (↥(S₁ ∪ S₂)) → Q) (w : (↥(S₁ ∩ S₂)) → Q)
    (base : ι → Q) (i : ι) : Q :=
  if hi12 : i ∈ S₁ ∩ S₂ then w ⟨i, hi12⟩
  else if hi1 : i ∈ S₁ then v ⟨i, Finset.mem_union_left S₂ hi1⟩
  else if hi2 : i ∈ S₂ then u ⟨i, Finset.mem_union_right S₁ hi2⟩
  else base i

/-- Composition of operators supported on `S₁` and `S₂` is supported on `S₁ ∪ S₂`. -/
theorem IsSupportedOn.comp {S₁ S₂ : Finset ι} {E₁ E₂ : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι}
    (hE₁ : IsSupportedOn S₁ E₁) (hE₂ : IsSupportedOn S₂ E₂) :
    IsSupportedOn (S₁ ∪ S₂) (E₁.comp E₂) := by
  obtain ⟨M₁, hM₁⟩ := hE₁
  obtain ⟨M₂, hM₂⟩ := hE₂
  let mid1 (u v : (↥(S₁ ∪ S₂)) → Q) (w : (↥(S₁ ∩ S₂)) → Q) : S₁ → Q :=
    fun i ↦ if hi2 : i.1 ∈ S₂ then w ⟨i.1, Finset.mem_inter.mpr ⟨i.2, hi2⟩⟩
      else v ⟨i.1, Finset.mem_union_left S₂ i.2⟩
  let mid2 (u v : (↥(S₁ ∪ S₂)) → Q) (w : (↥(S₁ ∩ S₂)) → Q) : S₂ → Q :=
    fun i ↦ if hi1 : i.1 ∈ S₁ then w ⟨i.1, Finset.mem_inter.mpr ⟨hi1, i.2⟩⟩
      else u ⟨i.1, Finset.mem_union_right S₁ i.2⟩
  refine ⟨fun u v ↦ ∑ w : (↥(S₁ ∩ S₂)) → Q,
      M₁ (fun i ↦ u ⟨i.1, Finset.mem_union_left S₂ i.2⟩) (mid1 u v w) *
        M₂ (mid2 u v w) (fun i ↦ v ⟨i.1, Finset.mem_union_right S₁ i.2⟩), fun x y ↦ ?_⟩
  rw [opMat_comp]
  by_cases hout : ∀ i ∉ S₁ ∪ S₂, x i = y i
  · simp only [eq_true hout, ↓reduceIte]
    let u : (↥(S₁ ∪ S₂)) → Q := fun i ↦ x i.1
    let v : (↥(S₁ ∪ S₂)) → Q := fun i ↦ y i.1
    have hvanish : ∀ z : ι → Q,
        ¬ ((∀ i ∉ S₁, x i = z i) ∧ (∀ i ∉ S₂, z i = y i)) →
          opMat E₁ x z * opMat E₂ z y = 0 := by
      intro z hnot
      rw [hM₁ x z, hM₂ z y]
      by_cases h1 : ∀ i ∉ S₁, x i = z i
      · have h2 : ¬ ∀ i ∉ S₂, z i = y i := fun h2 ↦ hnot ⟨h1, h2⟩
        simp only [eq_false h2, ↓reduceIte, mul_zero]
      · simp only [eq_false h1, ↓reduceIte, zero_mul]
    have hfilt : (∑ z : ι → Q, opMat E₁ x z * opMat E₂ z y) =
        ∑ z ∈ Finset.univ.filter (fun z ↦ (∀ i ∉ S₁, x i = z i) ∧ (∀ i ∉ S₂, z i = y i)),
          opMat E₁ x z * opMat E₂ z y :=
      (Finset.sum_filter_of_ne fun z _ hnz ↦ by_contra fun hnot ↦ hnz (hvanish z hnot)).symm
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun w _ ↦ glueInter S₁ S₂ u v w x) ?_ ?_ ?_ ?_
    · intro w _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨fun i hi1 ↦ ?_, fun i hi2 ↦ ?_⟩⟩
      · have hi12 : i ∉ S₁ ∩ S₂ := fun h ↦ hi1 (Finset.mem_inter.mp h).1
        simp only [glueInter, hi12, hi1, ↓reduceDIte]
        by_cases hi2 : i ∈ S₂ <;> simp [hi2, u]
      · have hi12 : i ∉ S₁ ∩ S₂ := fun h ↦ hi2 (Finset.mem_inter.mp h).2
        simp only [glueInter, hi12, ↓reduceDIte]
        by_cases hi1 : i ∈ S₁
        · simp [hi1, v]
        · simp only [hi1, hi2, ↓reduceDIte]
          exact hout i (Finset.notMem_union.mpr ⟨hi1, hi2⟩)
    · intro w₁ _ w₂ _ heq
      ext ⟨i, hi12⟩
      have h := congrFun heq i
      simpa only [glueInter, hi12, ↓reduceDIte] using h
    · intro z hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨hz1, hz2⟩
      refine ⟨fun i ↦ z i.1, Finset.mem_univ _, ?_⟩
      ext i
      by_cases hi12 : i ∈ S₁ ∩ S₂
      · simp [glueInter, hi12]
      · by_cases hi1 : i ∈ S₁
        · have hi2 : i ∉ S₂ := fun h2 ↦ hi12 (Finset.mem_inter.mpr ⟨hi1, h2⟩)
          simp [glueInter, hi12, hi1, v, hz2 i hi2]
        · by_cases hi2 : i ∈ S₂
          · simp [glueInter, hi12, hi1, hi2, u, hz1 i hi1]
          · simp [glueInter, hi12, hi1, hi2, hz1 i hi1]
    · intro w _
      have hz1 : ∀ i ∉ S₁, x i = glueInter S₁ S₂ u v w x i := by
        intro i hi1
        have hi12 : i ∉ S₁ ∩ S₂ := fun h ↦ hi1 (Finset.mem_inter.mp h).1
        simp only [glueInter, hi12, hi1, ↓reduceDIte]
        by_cases hi2 : i ∈ S₂ <;> simp [hi2, u]
      have hz2 : ∀ i ∉ S₂, glueInter S₁ S₂ u v w x i = y i := by
        intro i hi2
        have hi12 : i ∉ S₁ ∩ S₂ := fun h ↦ hi2 (Finset.mem_inter.mp h).2
        simp only [glueInter, hi12, ↓reduceDIte]
        by_cases hi1 : i ∈ S₁
        · simp [hi1, v]
        · simp only [hi1, hi2, ↓reduceDIte]
          exact hout i (Finset.notMem_union.mpr ⟨hi1, hi2⟩)
      rw [hM₁, hM₂]
      simp only [eq_true hz1, eq_true hz2, ↓reduceIte]
      congr 2
      · ext ⟨i, hi1⟩
        by_cases hi2 : i ∈ S₂
        · have hi12 : i ∈ S₁ ∩ S₂ := Finset.mem_inter.mpr ⟨hi1, hi2⟩
          simp [mid1, glueInter, hi2, hi12]
        · have hi12 : i ∉ S₁ ∩ S₂ := fun h ↦ hi2 (Finset.mem_inter.mp h).2
          simp [mid1, glueInter, hi2, hi12, hi1, v]
      · ext ⟨i, hi2⟩
        by_cases hi1 : i ∈ S₁
        · have hi12 : i ∈ S₁ ∩ S₂ := Finset.mem_inter.mpr ⟨hi1, hi2⟩
          simp [mid2, glueInter, hi1, hi12]
        · have hi12 : i ∉ S₁ ∩ S₂ := fun h ↦ hi1 (Finset.mem_inter.mp h).1
          simp [mid2, glueInter, hi1, hi12, hi2, u]
  · simp only [eq_false hout, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [hM₁ x z, hM₂ z y]
    by_cases h1 : ∀ i ∉ S₁, x i = z i
    · have h2 : ¬ ∀ i ∉ S₂, z i = y i := fun h2 ↦ hout fun i hi ↦ by
        rcases Finset.notMem_union.mp hi with ⟨hi1, hi2⟩
        exact (h1 i hi1).trans (h2 i hi2)
      simp only [eq_false h2, ↓reduceIte, mul_zero]
    · simp only [eq_false h1, ↓reduceIte, zero_mul]

/-- Elementary local operator `|u⟩⟨v|_S ⊗ I_{ι \ S}` on `QuditSpace Q ι`. -/
noncomputable def localKetBra (S : Finset ι) (u v : S → Q) :
    QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι :=
  matOp fun x y ↦
    if (∀ i ∉ S, x i = y i) ∧ (fun i : S ↦ x i.1) = u ∧ (fun i : S ↦ y i.1) = v then 1 else 0

/-- Definitional formula for `localKetBra S u v`. -/
theorem localKetBra_def (S : Finset ι) (u v : S → Q) :
    localKetBra S u v =
      matOp fun x y ↦
        if (∀ i ∉ S, x i = y i) ∧ (fun i : S ↦ x i.1) = u ∧ (fun i : S ↦ y i.1) = v then 1
        else 0 :=
  rfl

/-- `localKetBra S u v` is supported on `S`. -/
theorem isSupportedOn_localKetBra (S : Finset ι) (u v : S → Q) :
    IsSupportedOn S (localKetBra S u v) := by
  refine ⟨fun u' v' ↦ if u' = u ∧ v' = v then 1 else 0, fun x y ↦ ?_⟩
  rw [localKetBra, opMat_matOp]
  by_cases h : ∀ i ∉ S, x i = y i
  · simp only [eq_true h, true_and, ↓reduceIte]
  · simp only [eq_false h, false_and, ↓reduceIte]

/-- Basis expansion of any operator `E` supported on `S` in terms of `localKetBra S u v`. -/
theorem eq_sum_localKetBra_of_isSupportedOn {S : Finset ι}
    {E : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι} (hE : IsSupportedOn S E) :
    ∃ M : (S → Q) → (S → Q) → ℂ,
      E = ∑ u : S → Q, ∑ v : S → Q, M u v • localKetBra S u v := by
  obtain ⟨M, hM⟩ := hE
  refine ⟨M, opMat_ext fun x y ↦ ?_⟩
  rw [hM x y]
  have hsum : opMat (∑ u : S → Q, ∑ v : S → Q, M u v • localKetBra S u v) x y =
      ∑ u : S → Q, ∑ v : S → Q, M u v * opMat (localKetBra S u v) x y := by
    simp only [opMat, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right]
  rw [hsum]
  by_cases hout : ∀ i ∉ S, x i = y i
  · simp only [eq_true hout, ↓reduceIte, localKetBra, opMat_matOp, true_and]
    rw [Finset.sum_eq_single_of_mem (fun i : S ↦ x i.1) (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem (fun i : S ↦ y i.1) (Finset.mem_univ _)]
      · simp
      · intro v _ hv; simp [hv.symm]
    · intro u _ hu
      exact Finset.sum_eq_zero fun v _ ↦ by simp [hu.symm]
  · simp only [eq_false hout, false_and, ↓reduceIte, localKetBra, opMat_matOp, mul_zero,
      Finset.sum_const_zero]

/-- Disjoint tensor factorization of `localKetBra (S₁ ∪ S₂) u v` as
`(localKetBra S₁ v₁ u₁).adjoint.comp (localKetBra S₂ u₂ v₂)`. -/
theorem localKetBra_union_eq_adjoint_comp {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂)
    (u v : (↥(S₁ ∪ S₂)) → Q) :
    localKetBra (S₁ ∪ S₂) u v =
      (LinearMap.adjoint (localKetBra S₁
        (fun i ↦ v ⟨i.1, Finset.mem_union_left S₂ i.2⟩)
        (fun i ↦ u ⟨i.1, Finset.mem_union_left S₂ i.2⟩))).comp
      (localKetBra S₂
        (fun i ↦ u ⟨i.1, Finset.mem_union_right S₁ i.2⟩)
        (fun i ↦ v ⟨i.1, Finset.mem_union_right S₁ i.2⟩)) := by
  refine opMat_ext fun x y ↦ ?_
  rw [opMat_comp]
  simp only [opMat_adjoint, localKetBra, opMat_matOp]
  let z₀ : ι → Q := fun i ↦
    if hi1 : i ∈ S₁ then v ⟨i, Finset.mem_union_left S₂ hi1⟩
    else if hi2 : i ∈ S₂ then u ⟨i, Finset.mem_union_right S₁ hi2⟩
    else x i
  by_cases hall : (∀ i ∉ S₁ ∪ S₂, x i = y i) ∧
      (fun i : ↥(S₁ ∪ S₂) ↦ x i.1) = u ∧ (fun i : ↥(S₁ ∪ S₂) ↦ y i.1) = v
  · simp only [eq_true hall, ↓reduceIte]
    rcases hall with ⟨hout, hxu, hyv⟩
    symm
    rw [Finset.sum_eq_single_of_mem z₀ (Finset.mem_univ _)]
    · have h1 : (∀ i ∉ S₁, z₀ i = x i) ∧
          (fun i : S₁ ↦ z₀ i.1) = (fun i : S₁ ↦ v ⟨i.1, Finset.mem_union_left S₂ i.2⟩) ∧
          (fun i : S₁ ↦ x i.1) = (fun i : S₁ ↦ u ⟨i.1, Finset.mem_union_left S₂ i.2⟩) := by
        refine ⟨fun i hi1 ↦ ?_, ?_, ?_⟩
        · simp only [z₀, hi1, ↓reduceDIte]
          by_cases hi2 : i ∈ S₂
          · rw [← hxu]; simp [hi2]
          · simp [hi2]
        · ext ⟨i, hi1⟩; simp [z₀, hi1]
        · ext ⟨i, hi1⟩; rw [← hxu]
      have h2 : (∀ i ∉ S₂, z₀ i = y i) ∧
          (fun i : S₂ ↦ z₀ i.1) = (fun i : S₂ ↦ u ⟨i.1, Finset.mem_union_right S₁ i.2⟩) ∧
          (fun i : S₂ ↦ y i.1) = (fun i : S₂ ↦ v ⟨i.1, Finset.mem_union_right S₁ i.2⟩) := by
        refine ⟨fun i hi2 ↦ ?_, ?_, ?_⟩
        · by_cases hi1 : i ∈ S₁
          · simp only [z₀, hi1, ↓reduceDIte]; rw [← hyv]
          · simp only [z₀, hi1, hi2, ↓reduceDIte]
            exact hout i (Finset.notMem_union.mpr ⟨hi1, hi2⟩)
        · ext ⟨i, hi2⟩
          have hi1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi2
          simp [z₀, hi1, hi2]
        · ext ⟨i, hi2⟩; rw [← hyv]
      simp only [eq_true h1, eq_true h2, ↓reduceIte, star_one, mul_one]
    · intro z _ hzne
      by_cases h1 : (∀ i ∉ S₁, z i = x i) ∧
          (fun i : S₁ ↦ z i.1) = (fun i : S₁ ↦ v ⟨i.1, Finset.mem_union_left S₂ i.2⟩) ∧
          (fun i : S₁ ↦ x i.1) = (fun i : S₁ ↦ u ⟨i.1, Finset.mem_union_left S₂ i.2⟩)
      · have h2 : ¬ ((∀ i ∉ S₂, z i = y i) ∧
            (fun i : S₂ ↦ z i.1) = (fun i : S₂ ↦ u ⟨i.1, Finset.mem_union_right S₁ i.2⟩) ∧
            (fun i : S₂ ↦ y i.1) = (fun i : S₂ ↦ v ⟨i.1, Finset.mem_union_right S₁ i.2⟩)) := by
          rintro ⟨_, hz2_in, _⟩
          apply hzne
          ext i
          by_cases hi1 : i ∈ S₁
          · have h := congrFun h1.2.1 ⟨i, hi1⟩
            simpa [z₀, hi1] using h
          · by_cases hi2 : i ∈ S₂
            · have h := congrFun hz2_in ⟨i, hi2⟩
              simpa [z₀, hi1, hi2] using h
            · simp [z₀, hi1, hi2, h1.1 i hi1]
        simp only [eq_false h2, ↓reduceIte, mul_zero]
      · simp only [eq_false h1, ↓reduceIte, star_zero, zero_mul]
  · simp only [eq_false hall, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases h1 : (∀ i ∉ S₁, z i = x i) ∧
        (fun i : S₁ ↦ z i.1) = (fun i : S₁ ↦ v ⟨i.1, Finset.mem_union_left S₂ i.2⟩) ∧
        (fun i : S₁ ↦ x i.1) = (fun i : S₁ ↦ u ⟨i.1, Finset.mem_union_left S₂ i.2⟩)
    · have h2 : ¬ ((∀ i ∉ S₂, z i = y i) ∧
          (fun i : S₂ ↦ z i.1) = (fun i : S₂ ↦ u ⟨i.1, Finset.mem_union_right S₁ i.2⟩) ∧
          (fun i : S₂ ↦ y i.1) = (fun i : S₂ ↦ v ⟨i.1, Finset.mem_union_right S₁ i.2⟩)) := by
        rintro ⟨hz2_out, hz2_in, hy2_in⟩
        apply hall
        refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
        · rcases Finset.notMem_union.mp hi with ⟨hi1, hi2⟩
          exact (h1.1 i hi1).symm.trans (hz2_out i hi2)
        · ext ⟨i, hi⟩
          rcases Finset.mem_union.mp hi with hi1 | hi2
          · exact congrFun h1.2.2 ⟨i, hi1⟩
          · have hi1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi2
            exact (h1.1 i hi1).symm.trans (congrFun hz2_in ⟨i, hi2⟩)
        · ext ⟨i, hi⟩
          rcases Finset.mem_union.mp hi with hi1 | hi2
          · have hi2 : i ∉ S₂ := Finset.disjoint_left.mp hdisj hi1
            exact (hz2_out i hi2).symm.trans (congrFun h1.2.1 ⟨i, hi1⟩)
          · exact congrFun hy2_in ⟨i, hi2⟩
      simp only [eq_false h2, ↓reduceIte, mul_zero]
    · simp only [eq_false h1, ↓reduceIte, star_zero, zero_mul]

/-- **Knill–Laflamme error detection**: `C ≤ QuditSpace Q ι` detects `t` quantum errors if every
operator `E` supported on at most `t` coordinates acts as a scalar multiple of the identity on `C`.
-/
def DetectsQuantumErrors (C : Submodule ℂ (QuditSpace Q ι)) (t : ℕ) : Prop :=
  ∀ S : Finset ι, S.card ≤ t →
    ∀ E : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι, IsSupportedOn S E →
      ∃ c : ℂ, ∀ ψ ∈ C, ∀ φ ∈ C, ⟪ψ, E φ⟫_ℂ = c * ⟪ψ, φ⟫_ℂ

/-- Monotonicity of `DetectsQuantumErrors` in the error weight bound `t`. -/
theorem DetectsQuantumErrors.mono {C : Submodule ℂ (QuditSpace Q ι)} {t₁ t₂ : ℕ}
    (h : DetectsQuantumErrors C t₂) (hle : t₁ ≤ t₂) : DetectsQuantumErrors C t₁ :=
  fun S hS E hE ↦ h S (hS.trans hle) E hE

/-- **Pure Knill–Laflamme error detection**: `C ≤ QuditSpace Q ι` purely detects `t` quantum errors
if every operator `E` supported on at most `t` coordinates acts on `C` as the normalized global
trace `(|Q| ^ |ι|)⁻¹ * Tr(E)` times the identity. -/
def DetectsQuantumErrorsPure (C : Submodule ℂ (QuditSpace Q ι)) (t : ℕ) : Prop :=
  ∀ S : Finset ι, S.card ≤ t →
    ∀ E : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι, IsSupportedOn S E →
      ∀ ψ ∈ C, ∀ φ ∈ C,
        ⟪ψ, E φ⟫_ℂ =
          (((Fintype.card Q : ℂ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Q, opMat E x x) * ⟪ψ, φ⟫_ℂ

/-- Monotonicity of `DetectsQuantumErrorsPure` in the error weight bound `t`. -/
theorem DetectsQuantumErrorsPure.mono {C : Submodule ℂ (QuditSpace Q ι)} {t₁ t₂ : ℕ}
    (h : DetectsQuantumErrorsPure C t₂) (hle : t₁ ≤ t₂) : DetectsQuantumErrorsPure C t₁ :=
  fun S hS E hE ↦ h S (hS.trans hle) E hE

/-- Pure quantum error detection implies Knill–Laflamme quantum error detection. -/
theorem DetectsQuantumErrorsPure.detectsQuantumErrors {C : Submodule ℂ (QuditSpace Q ι)} {t : ℕ}
    (h : DetectsQuantumErrorsPure C t) : DetectsQuantumErrors C t :=
  fun S hS E hE ↦ ⟨_, h S hS E hE⟩

/-- **Knill–Laflamme error correction**: `C ≤ QuditSpace Q ι` corrects `e` quantum errors if every
pair of operators `E₁, E₂` supported on at most `e` coordinates satisfies
`⟪E₁ ψ, E₂ φ⟫_ℂ = c * ⟪ψ, φ⟫_ℂ` on `C`. -/
def CorrectsQuantumErrors (C : Submodule ℂ (QuditSpace Q ι)) (e : ℕ) : Prop :=
  ∀ S₁ : Finset ι, S₁.card ≤ e →
    ∀ S₂ : Finset ι, S₂.card ≤ e →
      ∀ E₁ E₂ : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι,
        IsSupportedOn S₁ E₁ → IsSupportedOn S₂ E₂ →
          ∃ c : ℂ, ∀ ψ ∈ C, ∀ φ ∈ C, ⟪E₁ ψ, E₂ φ⟫_ℂ = c * ⟪ψ, φ⟫_ℂ

/-- Any finite subset `S : Finset ι` with `S.card ≤ 2 * e` splits into disjoint subsets `S₁, S₂`
with `S₁ ∪ S₂ = S`, `S₁.card ≤ e`, and `S₂.card ≤ e`. -/
theorem exists_disjoint_union_card_le {α : Type*} [DecidableEq α] (S : Finset α) {e : ℕ}
    (hS : S.card ≤ 2 * e) :
    ∃ S₁ S₂ : Finset α, Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S ∧ S₁.card ≤ e ∧ S₂.card ≤ e := by
  by_cases hle : S.card ≤ e
  · exact ⟨S, ∅, Finset.disjoint_empty_right S, Finset.union_empty S, hle, Nat.zero_le e⟩
  · obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq (by omega : e ≤ S.card)
    refine ⟨S₁, S \ S₁, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS₁_sub,
      hS₁_card.le, ?_⟩
    rw [Finset.card_sdiff_of_subset hS₁_sub, hS₁_card]
    omega

/-- **Equivalence of quantum error detection and error correction**: a subspace `C ≤ QuditSpace Q ι`
detects `2 * e` quantum errors if and only if it corrects `e` quantum errors. -/
theorem detectsQuantumErrors_two_mul_iff_correctsQuantumErrors
    (C : Submodule ℂ (QuditSpace Q ι)) (e : ℕ) :
    DetectsQuantumErrors C (2 * e) ↔ CorrectsQuantumErrors C e := by
  constructor
  · intro hdet S₁ hS₁ S₂ hS₂ E₁ E₂ hE₁ hE₂
    have hcard : (S₁ ∪ S₂).card ≤ 2 * e := (Finset.card_union_le S₁ S₂).trans (by omega)
    obtain ⟨c, hc⟩ := hdet (S₁ ∪ S₂) hcard ((LinearMap.adjoint E₁).comp E₂)
      (hE₁.adjoint.comp hE₂)
    refine ⟨c, fun ψ hψ φ hφ ↦ ?_⟩
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply]
    exact hc ψ hψ φ hφ
  · intro hcorr S hS E hE
    obtain ⟨S₁, S₂, hdisj, hunion, hS₁, hS₂⟩ := exists_disjoint_union_card_le S hS
    subst hunion
    obtain ⟨M, rfl⟩ := eq_sum_localKetBra_of_isSupportedOn hE
    have hterm : ∀ u v : (↥(S₁ ∪ S₂)) → Q,
        ∃ c : ℂ, ∀ ψ ∈ C, ∀ φ ∈ C, ⟪ψ, localKetBra (S₁ ∪ S₂) u v φ⟫_ℂ = c * ⟪ψ, φ⟫_ℂ := by
      intro u v
      rw [localKetBra_union_eq_adjoint_comp hdisj u v]
      obtain ⟨c, hc⟩ := hcorr S₁ hS₁ S₂ hS₂
        (localKetBra S₁ (fun i ↦ v ⟨i.1, Finset.mem_union_left S₂ i.2⟩)
          (fun i ↦ u ⟨i.1, Finset.mem_union_left S₂ i.2⟩))
        (localKetBra S₂ (fun i ↦ u ⟨i.1, Finset.mem_union_right S₁ i.2⟩)
          (fun i ↦ v ⟨i.1, Finset.mem_union_right S₁ i.2⟩))
        (isSupportedOn_localKetBra _ _ _) (isSupportedOn_localKetBra _ _ _)
      refine ⟨c, fun ψ hψ φ hφ ↦ ?_⟩
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      exact hc ψ hψ φ hφ
    choose c hc using hterm
    refine ⟨∑ u : (↥(S₁ ∪ S₂)) → Q, ∑ v : (↥(S₁ ∪ S₂)) → Q, M u v * c u v,
      fun ψ hψ φ hφ ↦ ?_⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hc u v ψ hψ φ hφ, mul_assoc]

/-- **`((n, K, d))_q` quantum error-correcting code** on `QuditSpace Q ι` (`n = Fintype.card ι`,
`q = Fintype.card Q`): complex dimension `K ≥ 1`, distance parameter `1 ≤ d ≤ n + 1`, detecting
`d - 1` quantum errors, and purely detecting `d - 1` quantum errors in the one-dimensional case
`K = 1` (Rains / Ketkar–Klappenecker–Kumar–Sarvepalli convention). -/
def IsQuantumCode (C : Submodule ℂ (QuditSpace Q ι)) (K d : ℕ) : Prop :=
  1 ≤ K ∧ 1 ≤ d ∧ Module.finrank ℂ C = K ∧ DetectsQuantumErrors C (d - 1) ∧
    d ≤ Fintype.card ι + 1 ∧ (K = 1 → DetectsQuantumErrorsPure C (d - 1))

/-- **`[[n, k, d]]_q` `q`-ary quantum code**: an `((n, q^k, d))_q` quantum code. -/
def IsQuantumCodeQary (C : Submodule ℂ (QuditSpace Q ι)) (k d : ℕ) : Prop :=
  IsQuantumCode C (Fintype.card Q ^ k) d

/-- Definitional characterization of `IsQuantumCodeQary`. -/
theorem isQuantumCodeQary_def (C : Submodule ℂ (QuditSpace Q ι)) (k d : ℕ) :
    IsQuantumCodeQary C k d ↔ IsQuantumCode C (Fintype.card Q ^ k) d :=
  Iff.rfl

/-- **`[[n, k, d]]_q` quantum MDS code**: an `[[n, k, d]]_q` quantum code attaining the Quantum
Singleton Bound `2(d - 1) ≤ n` and `k = n - 2(d - 1)`. -/
def IsQuantumMDS (C : Submodule ℂ (QuditSpace Q ι)) (k d : ℕ) : Prop :=
  IsQuantumCodeQary C k d ∧ 2 * (d - 1) ≤ Fintype.card ι ∧ k = Fintype.card ι - 2 * (d - 1)

/-- Additive parameter characterization `k + 2 * d = n + 2` of `IsQuantumMDS`. -/
theorem isQuantumMDS_iff_add_eq (C : Submodule ℂ (QuditSpace Q ι)) (k d : ℕ) :
    IsQuantumMDS C k d ↔ IsQuantumCodeQary C k d ∧ k + 2 * d = Fintype.card ι + 2 := by
  unfold IsQuantumMDS IsQuantumCodeQary IsQuantumCode
  constructor
  · rintro ⟨⟨hK, hd, hdim, hdet, hdn, hpure⟩, h2d, hk⟩
    exact ⟨⟨hK, hd, hdim, hdet, hdn, hpure⟩, by omega⟩
  · rintro ⟨⟨hK, hd, hdim, hdet, hdn, hpure⟩, hadd⟩
    exact ⟨⟨hK, hd, hdim, hdet, hdn, hpure⟩, by omega, by omega⟩


/-- Monotonicity of `N.choose` on the lower half `a ≤ b` with `2 * b ≤ N`. -/
theorem choose_mono_of_two_mul_le {N a b : ℕ} (hab : a ≤ b) (h2b : 2 * b ≤ N) :
    N.choose a ≤ N.choose b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction m with
  | zero => simp
  | succ m ih =>
    refine (ih (Nat.le_add_right a m) (by omega)).trans ?_
    have hstep := Nat.choose_succ_right_eq N (a + m)
    have hmul : N.choose (a + m) * (a + m + 1) ≤ N.choose (a + m) * (N - (a + m)) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [← hstep] at hmul
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos _)

/-- Elementary unimodality inequality `N.choose a ≤ N.choose b` whenever `a ≤ b` and `a + b ≤ N`. -/
theorem choose_le_choose_of_add_le {N a b : ℕ} (hab : a ≤ b) (hsum : a + b ≤ N) :
    N.choose a ≤ N.choose b := by
  by_cases h2b : 2 * b ≤ N
  · exact choose_mono_of_two_mul_le hab h2b
  · rw [← Nat.choose_symm (by omega : b ≤ N)]
    exact choose_mono_of_two_mul_le (by omega) (by omega)

/-- Number of size-`s` subsets of `Finset.univ` (`|ι| = n`) containing `J : Finset ι` (`|J| ≤ s`)
equals `(n - J.card).choose (s - J.card)`. -/
theorem card_powersetCard_filter_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) {s : ℕ} (hJ : J.card ≤ s) :
    #((Finset.univ.powersetCard s).filter fun S ↦ J ⊆ S) =
      (Fintype.card ι - J.card).choose (s - J.card) := by
  rw [← Finset.card_univ (α := ι), ← Finset.card_sdiff_of_subset (Finset.subset_univ J),
    ← Finset.card_powersetCard]
  symm
  refine Finset.card_bij (fun T _ ↦ J ∪ T) ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hdisj : Disjoint J T :=
      Finset.disjoint_left.mpr fun x hxJ hxT ↦ (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxJ
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩
    rw [Finset.card_union_of_disjoint hdisj, hT.2]
    omega
  · intro T₁ hT₁ T₂ hT₂ heq
    have hd₁ : Disjoint J T₁ := Finset.disjoint_left.mpr fun x hxJ hxT ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hT₁).1 hxT)).2 hxJ
    have hd₂ : Disjoint J T₂ := Finset.disjoint_left.mpr fun x hxJ hxT ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hT₂).1 hxT)).2 hxJ
    calc T₁ = (J ∪ T₁) \ J := (Finset.union_sdiff_cancel_left hd₁).symm
      _ = (J ∪ T₂) \ J := by rw [heq]
      _ = T₂ := Finset.union_sdiff_cancel_left hd₂
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    refine ⟨S \ J, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hS.2⟩
    · exact Finset.sdiff_subset_sdiff (Finset.subset_univ S) (Subset.refl J)
    · rw [Finset.card_sdiff_of_subset hS.2, hS.1.2]

/-- Configuration glueing equivalence `(S → Q) × (↥Sᶜ → Q) ≃ (ι → Q)` for `S : Finset ι`. -/
def splitComplEquiv {Q ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    ((S → Q) × ((↥Sᶜ) → Q)) ≃ (ι → Q) where
  toFun p i := if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, Finset.mem_compl.mpr hi⟩
  invFun x := (fun i ↦ x i.1, fun i ↦ x i.1)
  left_inv := fun ⟨u, w⟩ ↦ by
    ext ⟨i, hi⟩
    · simp [hi]
    · have hi' : i ∉ S := Finset.mem_compl.mp hi
      simp [hi']
  right_inv x := by
    ext i
    by_cases hi : i ∈ S <;> simp [hi]

/-- Coordinate evaluation of `splitComplEquiv S (u, w)` at `i ∈ S`. -/
@[simp]
theorem splitComplEquiv_apply_of_mem {Q ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (u : S → Q) (w : (↥Sᶜ) → Q) {i : ι} (hi : i ∈ S) :
    splitComplEquiv S (u, w) i = u ⟨i, hi⟩ := by
  simp [splitComplEquiv, hi]

/-- Coordinate evaluation of `splitComplEquiv S (u, w)` at `i ∉ S`. -/
@[simp]
theorem splitComplEquiv_apply_of_notMem {Q ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (u : S → Q) (w : (↥Sᶜ) → Q) {i : ι} (hi : i ∉ S) :
    splitComplEquiv S (u, w) i = w ⟨i, Finset.mem_compl.mpr hi⟩ := by
  simp [splitComplEquiv, hi]

/-- Global trace of an operator `E` supported on `S` via local kernel `M`:
`∑ x : ι → Q, opMat E x x = |Q|^(|ι| - |S|) * ∑ u : S → Q, M u u`. -/
theorem sum_diag_opMat_of_localKernel {S : Finset ι} {E : QuditSpace Q ι →ₗ[ℂ] QuditSpace Q ι}
    {M : (S → Q) → (S → Q) → ℂ}
    (hM : ∀ x y : ι → Q,
      opMat E x y = if ∀ i ∉ S, x i = y i then M (fun i ↦ x i.1) (fun i ↦ y i.1) else 0) :
    (∑ x : ι → Q, opMat E x x) =
      (Fintype.card Q : ℂ) ^ (Fintype.card ι - S.card) * ∑ u : S → Q, M u u := by
  rw [← Equiv.sum_comp (splitComplEquiv S), Fintype.sum_prod_type]
  have hterm : ∀ (u : S → Q) (w : (↥Sᶜ) → Q),
      opMat E (splitComplEquiv S (u, w)) (splitComplEquiv S (u, w)) = M u u := fun u w ↦ by
    rw [hM]
    simp only [implies_true, ↓reduceIte]
    congr 1 <;> ext ⟨i, hi⟩ <;> simp [hi]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    Finset.card_compl, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow]

/-- No computational basis product state `ℂ • |x⟩` is an `((n, 1, d))_q` quantum code with
`q ≥ 2`, `n ≥ 1`, and `d ≥ 2` (in particular, product states such as `|0000⟩` cannot be
`[[4, 0, 3]]_2` quantum MDS codes). -/
theorem not_isQuantumCode_span_quditKet_of_two_le [Nonempty ι] (hq : 2 ≤ Fintype.card Q)
    (x : ι → Q) {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsQuantumCode (Submodule.span ℂ {quditKet x}) 1 d := by
  intro hC
  have hpure : DetectsQuantumErrorsPure (Submodule.span ℂ {quditKet x}) (d - 1) :=
    hC.2.2.2.2.2 rfl
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let S : Finset ι := {i₀}
  let u₀ : S → Q := fun _ ↦ x i₀
  let E := localKetBra S u₀ u₀
  have hmem : quditKet x ∈ Submodule.span ℂ {quditKet x} := Submodule.subset_span rfl
  have heval := hpure S (by simp [S]; omega) E (isSupportedOn_localKetBra S u₀ u₀)
    (quditKet x) hmem (quditKet x) hmem
  have hlhs : ⟪quditKet x, E (quditKet x)⟫_ℂ = 1 := by
    change opMat E x x = 1
    dsimp only [E]
    rw [localKetBra, opMat_matOp]
    have hcond : (∀ i ∉ S, x i = x i) ∧ (fun i : S ↦ x i.1) = u₀ ∧
        (fun i : S ↦ x i.1) = u₀ := by
      refine ⟨fun _ _ ↦ rfl, ?_, ?_⟩ <;>
        exact funext fun ⟨i, hi⟩ ↦ by dsimp only [u₀]; rw [Finset.mem_singleton.mp hi]
    simp [hcond]
  have hnorm : ⟪quditKet x, quditKet x⟫_ℂ = 1 := by
    rw [inner_quditKet_left, quditKet_apply]
    simp
  have htr : (∑ y : ι → Q, opMat E y y) = (Fintype.card Q : ℂ) ^ (Fintype.card ι - 1) := by
    let M : (S → Q) → (S → Q) → ℂ := fun u v ↦ if u = u₀ ∧ v = u₀ then 1 else 0
    have hM : ∀ y z : ι → Q, opMat E y z =
        if ∀ i ∉ S, y i = z i then M (fun i ↦ y i.1) (fun i ↦ z i.1) else 0 := fun y z ↦ by
      dsimp only [E, M]
      rw [localKetBra, opMat_matOp]
      by_cases h : ∀ i ∉ S, y i = z i
      · simp only [eq_true h, true_and, ↓reduceIte]
      · simp only [eq_false h, false_and, ↓reduceIte]
    rw [sum_diag_opMat_of_localKernel (M := M) hM, Finset.card_singleton]
    have hsum1 : (∑ u : S → Q, M u u) = 1 := by
      rw [Finset.sum_eq_single_of_mem u₀ (Finset.mem_univ u₀)]
      · simp [M]
      · intro u _ hu; simp [M, hu]
    rw [hsum1, mul_one]
  rw [hlhs, hnorm, htr, mul_one] at heval
  have hq_ne : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_eq : (Fintype.card Q : ℂ) ^ Fintype.card ι =
      (Fintype.card Q : ℂ) * (Fintype.card Q : ℂ) ^ (Fintype.card ι - 1) := by
    rw [← pow_succ']
    congr 1
    have hpos : 0 < Fintype.card ι := Fintype.card_pos
    omega
  have hq1 : (Fintype.card Q : ℂ) = 1 := by
    have hmul : (Fintype.card Q : ℂ) ^ Fintype.card ι * 1 =
        (Fintype.card Q : ℂ) ^ (Fintype.card ι - 1) := by
      rw [heval, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq_ne), one_mul]
    rw [mul_one, hpow_eq] at hmul
    exact mul_right_cancel₀ (pow_ne_zero _ hq_ne) (by simpa using hmul)
  have hq1_nat : Fintype.card Q = 1 := by exact_mod_cast hq1
  omega

end QuditSpaceAndLocalOperators

end QuantumInformation
