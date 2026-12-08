module

public import PaperLib.InformationTheory.ConstacyclicQMDS.QuantumCode
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Qudit Quantum Error-Correcting Codes and the Quantum Singleton Bound

Multipartite qudit state spaces, local cylinder operators, Knill–Laflamme conditions for general
and pure qudit quantum codes, Rains' pure shortening step, the Quantum Singleton Bound, and pure
quantum Maximum Distance Separable (MDS) codes under standard Lean axioms, built directly on the
canonical `QuantumInformation.QuditSpace` Hilbert space.

## Main declarations
* `QuantumInformation.finrank_quditSpace`, `QuantumInformation.quditReindexEquiv`: dimension and
  reindexing equivalences on `QuantumInformation.QuditSpace`.
* `QuantumInformation.quditLocalOp`, `QuantumInformation.quditLocalOp_empty`,
  `QuantumInformation.quditLocalOp_one`, `QuantumInformation.quditLocalOp_add`,
  `QuantumInformation.quditLocalOp_smul`, `QuantumInformation.quditLocalOp_conjTranspose`,
  `QuantumInformation.quditLocalOp_mul`, `QuantumInformation.trace_quditLocalOp`,
  `QuantumInformation.toEuclideanLin_quditLocalOp_eq_matOp`,
  `QuantumInformation.isSupportedOn_toEuclideanLin_quditLocalOp`,
  `QuantumInformation.isSupportedOn_iff_exists_quditLocalOp`: cylinder extension of local
  matrices, `*-`algebra laws, global trace formula, and bridge to `QuantumInformation.matOp` /
  `QuantumInformation.IsSupportedOn`.
* `QuantumInformation.IsQuditQuantumCode`, `QuantumInformation.IsPureQuditQuantumCode`,
  `QuantumInformation.IsPureQuditQuantumCode.isQuditQuantumCode`,
  `QuantumInformation.IsQuditQuantumCode.detectsQuantumErrors`,
  `QuantumInformation.IsQuditQuantumCode.isQuantumCodeQary`,
  `QuantumInformation.isQuditQuantumCode_of_isQuantumCodeQary_of_pos`,
  `QuantumInformation.IsPureQuditQuantumCode.isQuantumCodeQary`,
  `QuantumInformation.IsPureQuditQuantumCode.mono_dist`,
  `QuantumInformation.IsQuditQuantumCode.le_card`,
  `QuantumInformation.IsPureQuditQuantumCode.le_card`,
  `QuantumInformation.IsQuditQuantumCode.map_quditReindexEquiv`,
  `QuantumInformation.IsPureQuditQuantumCode.map_quditReindexEquiv`: general and pure codes and
  their equivalence with `QuantumInformation.DetectsQuantumErrors` /
  `QuantumInformation.IsQuantumCodeQary`.
* `QuantumInformation.exists_isPureQuditQuantumCode_erase`,
  `QuantumInformation.IsPureQuditQuantumCode.add_two_mul_sub_one_le_card`,
  `QuantumInformation.IsPureQuditQuantumCode.quantum_singleton_bound`,
  `QuantumInformation.IsPureQuditQuantumMDS`,
  `QuantumInformation.IsPureQuditQuantumMDS.isQuantumMDS`,
  `QuantumInformation.isPureQuditQuantumMDS_top`,
  `QuantumInformation.exists_isPureQuditQuantumMDS_shortening`,
  `QuantumInformation.exists_isPureQuditQuantumMDS_propagation`,
  `QuantumInformation.exists_isPureQuditQuantumMDS_bell`,
  `QuantumInformation.exists_isPureQuditQuantumCode_singleton_violation_unit`: Rains' shortening,
  Quantum Singleton Bound, MDS propagation, bridge to `QuantumInformation.IsQuantumMDS`, and
  non-vacuity / sharpness witnesses.

## Formalization notes
None.
-/

public section
open scoped Matrix InnerProductSpace
namespace QuantumInformation
universe u v u₁ u₂ v₁ v₂

/-! ### 1. Multipartite qudit state space and reindexing equivalences -/

/-- The complex vector-space dimension of `QuditSpace A ι` is `|A| ^ |ι|`. -/
theorem finrank_quditSpace {ι : Type u} {A : Type v} [Fintype ι] [Fintype A] :
    Module.finrank ℂ (QuditSpace A ι) = Fintype.card A ^ Fintype.card ι := by
  classical
  rw [finrank_euclideanSpace, Fintype.card_fun]

section Reindex
variable {ι₁ : Type u₁} {ι₂ : Type u₂} {A₁ : Type v₁} {A₂ : Type v₂}
  [Fintype ι₁] [Fintype ι₂] [Fintype A₁] [Fintype A₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- Linear isometry equivalence between qudit state spaces induced by `eι : ι₁ ≃ ι₂` and
`eA : A₁ ≃ A₂`. -/
noncomputable def quditReindexEquiv (eι : ι₁ ≃ ι₂) (eA : A₁ ≃ A₂) :
    QuditSpace A₁ ι₁ ≃ₗᵢ[ℂ] QuditSpace A₂ ι₂ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (eι.arrowCongr eA)

/-- Definitional expansion of `quditReindexEquiv` via `LinearIsometryEquiv.piLpCongrLeft`. -/
theorem quditReindexEquiv_def (eι : ι₁ ≃ ι₂) (eA : A₁ ≃ A₂) :
    quditReindexEquiv eι eA = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (eι.arrowCongr eA) := by rfl

@[simp] theorem quditReindexEquiv_apply_ofLp (eι : ι₁ ≃ ι₂) (eA : A₁ ≃ A₂)
    (ψ : QuditSpace A₁ ι₁) (x₂ : ι₂ → A₂) :
    (quditReindexEquiv eι eA ψ).ofLp x₂ = ψ.ofLp (fun i₁ ↦ eA.symm (x₂ (eι i₁))) := by rfl

@[simp] theorem quditReindexEquiv_symm_apply_ofLp (eι : ι₁ ≃ ι₂) (eA : A₁ ≃ A₂)
    (φ : QuditSpace A₂ ι₂) (x₁ : ι₁ → A₁) :
    ((quditReindexEquiv eι eA).symm φ).ofLp x₁ = φ.ofLp (fun i₂ ↦ eA (x₁ (eι.symm i₂))) := by
  simp [quditReindexEquiv_def]; rfl
end Reindex

/-! ### 2. Local cylinder operators -/

section LocalOp
variable {ι : Type u} {A : Type v}

/-- Cylinder extension of a local operator `M : Matrix (S → A) (S → A) ℂ` supported on
`S : Finset ι` to a matrix on `ι → A` acting as `M` on `S` and as the identity outside `S`. -/
noncomputable def quditLocalOp (S : Finset ι) (M : Matrix (S → A) (S → A) ℂ) :
    Matrix (ι → A) (ι → A) ℂ := by
  classical
  exact Matrix.of fun x y ↦
    if ∀ i, i ∉ S → x i = y i then M (fun i : S ↦ x i) (fun i : S ↦ y i) else 0

@[simp] theorem quditLocalOp_apply (S : Finset ι) (M : Matrix (S → A) (S → A) ℂ) (x y : ι → A)
    [Decidable (∀ i, i ∉ S → x i = y i)] :
    quditLocalOp S M x y =
      if ∀ i, i ∉ S → x i = y i then M (fun i : S ↦ x i) (fun i : S ↦ y i) else 0 := by
  classical
  simp only [quditLocalOp, Matrix.of_apply]; split_ifs <;> rfl

/-- Definitional formula for `quditLocalOp`. -/
theorem quditLocalOp_def (S : Finset ι) (M : Matrix (S → A) (S → A) ℂ)
    [∀ x y : ι → A, Decidable (∀ i, i ∉ S → x i = y i)] :
    quditLocalOp S M = Matrix.of fun x y ↦
      if ∀ i, i ∉ S → x i = y i then M (fun i : S ↦ x i) (fun i : S ↦ y i) else 0 := by
  ext x y; exact quditLocalOp_apply S M x y

private lemma trace_congr_fintype {α : Type*} (f₁ f₂ : Fintype α) (N : Matrix α α ℂ) :
    @Matrix.trace α ℂ f₁ _ N = @Matrix.trace α ℂ f₂ _ N := by
  obtain rfl : f₁ = f₂ := Subsingleton.elim _ _; rfl

/-- A local operator supported on the empty set acts as multiplication by its scalar trace. -/
theorem quditLocalOp_empty [Fintype A]
    (M : Matrix ((∅ : Finset ι) → A) ((∅ : Finset ι) → A) ℂ) [DecidableEq (ι → A)] :
    quditLocalOp (∅ : Finset ι) M = M.trace • (1 : Matrix (ι → A) (ι → A) ℂ) := by
  rw [show M.trace = M default default by simp [Matrix.trace, Matrix.diag, Finset.univ_unique]]
  classical
  ext x y; rw [quditLocalOp_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [show (∀ i, i ∉ (∅ : Finset ι) → x i = y i) ↔ x = y by simp [funext_iff]]
  split_ifs with hxy
  · simp only [smul_eq_mul, mul_one]
    rw [Subsingleton.elim (fun i : (∅ : Finset ι) ↦ x i) default,
      Subsingleton.elim (fun i : (∅ : Finset ι) ↦ y i) default]
  · simp

/-- The cylinder extension of the local identity matrix is the global identity matrix. -/
@[simp] theorem quditLocalOp_one (S : Finset ι) [DecidableEq (S → A)] [DecidableEq (ι → A)] :
    quditLocalOp S (1 : Matrix (S → A) (S → A) ℂ) = 1 := by
  classical
  ext x y; by_cases hxy : x = y
  · subst hxy; simp
  · rw [quditLocalOp_apply, Matrix.one_apply, Matrix.one_apply]; simp only [hxy, ↓reduceIte]
    split_ifs with h1 h2
    · exact False.elim (hxy (funext fun i ↦ if hi : i ∈ S then congr_fun h2 ⟨i, hi⟩ else h1 i hi))
    all_goals rfl

/-- Cylinder extension of local operators is additive. -/
theorem quditLocalOp_add (S : Finset ι) (M N : Matrix (S → A) (S → A) ℂ) :
    quditLocalOp S (M + N) = quditLocalOp S M + quditLocalOp S N := by
  classical
  ext x y; simp only [quditLocalOp_apply, Matrix.add_apply]; split_ifs <;> simp

/-- Cylinder extension of local operators is `ℂ`-homogeneous. -/
theorem quditLocalOp_smul (S : Finset ι) (c : ℂ) (M : Matrix (S → A) (S → A) ℂ) :
    quditLocalOp S (c • M) = c • quditLocalOp S M := by
  classical
  ext x y; simp only [quditLocalOp_apply, Matrix.smul_apply]; split_ifs <;> simp

/-- Cylinder extension of local operators commutes with conjugate transposition. -/
theorem quditLocalOp_conjTranspose (S : Finset ι) (M : Matrix (S → A) (S → A) ℂ) :
    (quditLocalOp S M)ᴴ = quditLocalOp S Mᴴ := by
  classical
  ext x y; simp only [Matrix.conjTranspose_apply, quditLocalOp_apply,
    show (∀ i, i ∉ S → y i = x i) ↔ (∀ i, i ∉ S → x i = y i) from
      forall_congr' fun _ ↦ imp_congr_right fun _ ↦ eq_comm]
  split_ifs <;> simp

private def finsetSplitEquiv [DecidableEq ι] (S : Finset ι) :
    (ι → A) ≃ (S → A) × ({i : ι // i ∉ S} → A) :=
  Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ ↦ A)

private lemma finsetSplitEquiv_symm_mem [DecidableEq ι] (S : Finset ι)
    (u : S → A) (v : {i : ι // i ∉ S} → A) (s : S) :
    (finsetSplitEquiv S).symm (u, v) s.1 = u s := by
  simp [finsetSplitEquiv, Equiv.piEquivPiSubtypeProd, s.2]

private lemma finsetSplitEquiv_symm_notMem [DecidableEq ι] (S : Finset ι)
    (u : S → A) (v : {i : ι // i ∉ S} → A) {i : ι} (hi : i ∉ S) :
    (finsetSplitEquiv S).symm (u, v) i = v ⟨i, hi⟩ := by
  simp [finsetSplitEquiv, Equiv.piEquivPiSubtypeProd, hi]

/-- Cylinder extension of local operators preserves matrix multiplication. -/
theorem quditLocalOp_mul (S : Finset ι) [Fintype (S → A)] [Fintype (ι → A)]
    (M N : Matrix (S → A) (S → A) ℂ) :
    quditLocalOp S (M * N) = quditLocalOp S M * quditLocalOp S N := by
  classical
  let _ : Fintype ({i : ι // i ∉ S} → A) :=
    if hA : Nonempty A then
      Fintype.ofInjective (fun v i ↦ if hi : i ∉ S then v ⟨i, hi⟩ else Classical.choice hA)
        fun v₁ v₂ h ↦ funext fun j ↦ by simpa [j.2] using congr_fun h j.1
    else
      have : IsEmpty A := not_nonempty_iff.mp hA
      if hS : ∃ i, i ∉ S then
        @Fintype.ofIsEmpty _ ⟨fun v ↦ isEmptyElim (v ⟨hS.choose, hS.choose_spec⟩)⟩
      else have : IsEmpty {i : ι // i ∉ S} := ⟨fun j ↦ hS ⟨j.1, j.2⟩⟩; inferInstance
  ext x y
  have hsum : (quditLocalOp S M * quditLocalOp S N) x y = ∑ u : S → A, ∑ v : {i : ι // i ∉ S} → A,
      quditLocalOp S M x ((finsetSplitEquiv S).symm (u, v)) *
        quditLocalOp S N ((finsetSplitEquiv S).symm (u, v)) y := by
    rw [Matrix.mul_apply, ← (finsetSplitEquiv S).symm.sum_comp, Fintype.sum_prod_type]
  rw [hsum, quditLocalOp_apply]; split_ifs with hxy
  · rw [Matrix.mul_apply]; symm; refine Finset.sum_congr rfl fun u _ ↦ ?_
    let v₀ : {i : ι // i ∉ S} → A := fun j ↦ x j.1
    rw [Finset.sum_eq_single v₀]
    · have h1 : ∀ i, i ∉ S → x i = (finsetSplitEquiv S).symm (u, v₀) i := fun i hi ↦
        (finsetSplitEquiv_symm_notMem S u v₀ hi).symm
      have h2 : ∀ i, i ∉ S → (finsetSplitEquiv S).symm (u, v₀) i = y i := fun i hi ↦
        (finsetSplitEquiv_symm_notMem S u v₀ hi).trans (hxy i hi)
      rw [quditLocalOp_apply, quditLocalOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h, funext (finsetSplitEquiv_symm_mem S u v₀)]
    · intro v _ hv
      have hnot : ¬ ∀ i, i ∉ S → x i = (finsetSplitEquiv S).symm (u, v) i := fun hall ↦ hv <|
        funext fun j ↦ ((finsetSplitEquiv_symm_notMem S u v j.2).symm.trans (hall j.1 j.2).symm)
      rw [quditLocalOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]
    · intro hv₀; exact absurd (Finset.mem_univ v₀) hv₀
  · symm; refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    rw [quditLocalOp_apply, quditLocalOp_apply]; split_ifs with hxz hzy
    · exact absurd (fun i hi ↦ (hxz i hi).trans (hzy i hi)) hxy
    all_goals simp

/-- The trace of a cylinder operator `quditLocalOp S M` equals `|A| ^ (|ι| - |S|) * M.trace`. -/
theorem trace_quditLocalOp [Fintype ι] [Fintype A] (S : Finset ι)
    [Fintype (S → A)] [Fintype (ι → A)] (M : Matrix (S → A) (S → A) ℂ) :
    (quditLocalOp S M).trace = (Fintype.card A ^ (Fintype.card ι - S.card) : ℂ) * M.trace := by
  classical
  rw [trace_congr_fintype _ inferInstance (quditLocalOp S M),
    trace_congr_fintype _ inferInstance M, Matrix.trace, ← (finsetSplitEquiv S).symm.sum_comp,
    Fintype.sum_prod_type]
  have hterm : ∀ (u : S → A) (v : {i : ι // i ∉ S} → A),
      Matrix.diag (quditLocalOp S M) ((finsetSplitEquiv S).symm (u, v)) = M u u := fun u v ↦ by
    simp [Matrix.diag, quditLocalOp_apply, funext (finsetSplitEquiv_symm_mem S u v)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe, Nat.cast_pow]; rfl

/-- The Euclidean linear map `Matrix.toEuclideanLin (quditLocalOp S M)` coincides with `matOp`
applied to the cylinder-extended kernel of `M`. -/
theorem toEuclideanLin_quditLocalOp_eq_matOp [Fintype ι] [Fintype A]
    [DecidableEq ι] [DecidableEq A]
    (S : Finset ι) (M : Matrix (S → A) (S → A) ℂ) :
    Matrix.toEuclideanLin (quditLocalOp S M) =
      matOp (fun x y : ι → A ↦
        if ∀ i ∉ S, x i = y i then M (fun i : S ↦ x i.1) (fun i : S ↦ y i.1) else 0) := by
  ext ψ x
  change ((WithLp.toLp 2 (quditLocalOp S M *ᵥ ψ.ofLp) : QuditSpace A ι).ofLp x) =
    ∑ y : ι → A,
      (if ∀ i ∉ S, x i = y i then M (fun i : S ↦ x i.1) (fun i : S ↦ y i.1) else 0) * ψ.ofLp y
  rw [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [quditLocalOp_apply]

/-- For every `S : Finset ι` and `M : Matrix (S → A) (S → A) ℂ`, `Matrix.toEuclideanLin
(quditLocalOp S M)` is supported on `S` in the sense of `QuantumInformation.IsSupportedOn`. -/
theorem isSupportedOn_toEuclideanLin_quditLocalOp [Fintype ι] [Fintype A]
    [DecidableEq ι] [DecidableEq A]
    (S : Finset ι) (M : Matrix (S → A) (S → A) ℂ) :
    IsSupportedOn S (Matrix.toEuclideanLin (quditLocalOp S M)) := by
  refine ⟨fun u v ↦ M u v, fun x y ↦ ?_⟩
  rw [toEuclideanLin_quditLocalOp_eq_matOp S M, opMat_matOp (Q := A) (ι := ι)]

/-- An operator `E : QuditSpace A ι →ₗ[ℂ] QuditSpace A ι` is supported on `S` if and only if
`E = Matrix.toEuclideanLin (quditLocalOp S M)` for some local matrix `M`. -/
theorem isSupportedOn_iff_exists_quditLocalOp [Fintype ι] [Fintype A]
    [DecidableEq ι] [DecidableEq A]
    (S : Finset ι) (E : QuditSpace A ι →ₗ[ℂ] QuditSpace A ι) :
    IsSupportedOn S E ↔ ∃ M : Matrix (S → A) (S → A) ℂ,
      E = Matrix.toEuclideanLin (quditLocalOp S M) := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨Matrix.of M, opMat_ext fun x y ↦ ?_⟩
    rw [hM x y, toEuclideanLin_quditLocalOp_eq_matOp S (Matrix.of M),
      opMat_matOp (Q := A) (ι := ι)]
    rfl
  · rintro ⟨M, rfl⟩
    exact isSupportedOn_toEuclideanLin_quditLocalOp S M
end LocalOp

private lemma toEuclideanLin_one_apply {α : Type*} [Fintype α] [DecidableEq α]
    (φ : EuclideanSpace ℂ α) : Matrix.toEuclideanLin (1 : Matrix α α ℂ) φ = φ := by ext x; simp

/-! ### 3. Knill–Laflamme and pure qudit quantum error-correcting codes -/

section Codes
variable {ι : Type u} {A : Type v} [Fintype ι] [Fintype A]

/-- A subspace `Q ≤ QuditSpace A ι` is an `[[n, k, d]]_q` qudit quantum error-correcting code
(`n = |ι|`, `q = |A|`) if `dim_ℂ Q = q ^ k`, `1 ≤ d ≤ n + 1`, and every local operator `M` on
`< d` sites acts on `Q` as `c • id_Q` (with `c = q ^ (-|S|) * M.trace` when `k = 0`). -/
def IsQuditQuantumCode (Q : Submodule ℂ (QuditSpace A ι)) (k d : ℕ) : Prop := by
  classical
  exact Module.finrank ℂ Q = Fintype.card A ^ k ∧ 1 ≤ d ∧ d ≤ Fintype.card ι + 1 ∧
    ∀ S : Finset ι, S.card < d → ∀ M : Matrix (S → A) (S → A) ℂ,
      ∃ c : ℂ, (k = 0 → c = (Fintype.card A ^ S.card : ℂ)⁻¹ * M.trace) ∧ ∀ ψ ∈ Q, ∀ φ ∈ Q,
        inner ℂ ψ (Matrix.toEuclideanLin (quditLocalOp S M) φ) = c * inner ℂ ψ φ

/-- A subspace `Q ≤ QuditSpace A ι` is a *pure* `[[n, k, d]]_q` qudit quantum code if
`dim_ℂ Q = q ^ k`, `1 ≤ d ≤ n + 1`, and every local operator `M` on `|S| < d` sites compresses
on `Q` to `(q ^ (-|S|) * M.trace) • id_Q`. -/
def IsPureQuditQuantumCode (Q : Submodule ℂ (QuditSpace A ι)) (k d : ℕ) : Prop := by
  classical
  exact Module.finrank ℂ Q = Fintype.card A ^ k ∧ 1 ≤ d ∧ d ≤ Fintype.card ι + 1 ∧
    ∀ S : Finset ι, S.card < d → ∀ M : Matrix (S → A) (S → A) ℂ,
      ∀ ψ ∈ Q, ∀ φ ∈ Q, inner ℂ ψ (Matrix.toEuclideanLin (quditLocalOp S M) φ) =
        ((Fintype.card A ^ S.card : ℂ)⁻¹ * M.trace) * inner ℂ ψ φ

/-- Definitional characterization of `IsQuditQuantumCode`. -/
theorem isQuditQuantumCode_def [DecidableEq ι] [DecidableEq A]
    (Q : Submodule ℂ (QuditSpace A ι)) (k d : ℕ) :
    IsQuditQuantumCode Q k d ↔ Module.finrank ℂ Q = Fintype.card A ^ k ∧ 1 ≤ d ∧
      d ≤ Fintype.card ι + 1 ∧ ∀ S : Finset ι, S.card < d → ∀ M : Matrix (S → A) (S → A) ℂ,
        ∃ c : ℂ, (k = 0 → c = (Fintype.card A ^ S.card : ℂ)⁻¹ * M.trace) ∧ ∀ ψ ∈ Q, ∀ φ ∈ Q,
          inner ℂ ψ (Matrix.toEuclideanLin (quditLocalOp S M) φ) = c * inner ℂ ψ φ := by
  rw [IsQuditQuantumCode]; convert Iff.rfl

/-- Definitional characterization of `IsPureQuditQuantumCode`. -/
theorem isPureQuditQuantumCode_def [DecidableEq ι] [DecidableEq A]
    (Q : Submodule ℂ (QuditSpace A ι)) (k d : ℕ) :
    IsPureQuditQuantumCode Q k d ↔ Module.finrank ℂ Q = Fintype.card A ^ k ∧ 1 ≤ d ∧
      d ≤ Fintype.card ι + 1 ∧ ∀ S : Finset ι, S.card < d → ∀ M : Matrix (S → A) (S → A) ℂ,
        ∀ ψ ∈ Q, ∀ φ ∈ Q, inner ℂ ψ (Matrix.toEuclideanLin (quditLocalOp S M) φ) =
          ((Fintype.card A ^ S.card : ℂ)⁻¹ * M.trace) * inner ℂ ψ φ := by
  rw [IsPureQuditQuantumCode]; convert Iff.rfl

/-- Every pure `[[n, k, d]]_q` qudit quantum code is an `[[n, k, d]]_q` qudit quantum code. -/
theorem IsPureQuditQuantumCode.isQuditQuantumCode {Q : Submodule ℂ (QuditSpace A ι)} {k d : ℕ}
    (h : IsPureQuditQuantumCode Q k d) : IsQuditQuantumCode Q k d := by
  classical
  rw [isPureQuditQuantumCode_def] at h; rw [isQuditQuantumCode_def]
  rcases h with ⟨hdim, hd1, hdn, hpure⟩
  exact ⟨hdim, hd1, hdn, fun S hS M ↦
    ⟨(Fintype.card A ^ S.card : ℂ)⁻¹ * M.trace, fun _ ↦ rfl, hpure S hS M⟩⟩

/-- Every `[[n, k, d]]_q` qudit quantum code detects `d - 1` quantum errors in the sense of
`QuantumInformation.DetectsQuantumErrors`. -/
theorem IsQuditQuantumCode.detectsQuantumErrors [DecidableEq ι] [DecidableEq A]
    {Q : Submodule ℂ (QuditSpace A ι)} {k d : ℕ} (h : IsQuditQuantumCode Q k d) :
    DetectsQuantumErrors Q (d - 1) := by
  rw [isQuditQuantumCode_def] at h
  rcases h with ⟨_, hd1, _, hkl⟩
  intro S hS E hE
  obtain ⟨M, rfl⟩ := (isSupportedOn_iff_exists_quditLocalOp S E).mp hE
  obtain ⟨c, -, hc⟩ := hkl S (by omega) M
  exact ⟨c, hc⟩

/-- Every `[[n, k, d]]_q` qudit quantum code over a nonempty alphabet (or with `k = 0`) is a
`QuantumInformation.IsQuantumCodeQary`. -/
theorem IsQuditQuantumCode.isQuantumCodeQary [DecidableEq ι] [DecidableEq A]
    {Q : Submodule ℂ (QuditSpace A ι)} {k d : ℕ} (h : IsQuditQuantumCode Q k d)
    (hkA : k = 0 ∨ Nonempty A) :
    IsQuantumCodeQary Q k d := by
  have hdet := h.detectsQuantumErrors
  rw [isQuditQuantumCode_def] at h
  rcases h with ⟨hdim, hd1, hdn, hkl⟩
  refine ⟨?_, hd1, hdim, hdet, hdn, ?_⟩
  · rcases hkA with rfl | hA
    · simp
    · exact Nat.one_le_pow k (Fintype.card A) Fintype.card_pos
  · intro hpow1 S hS E hE ψ hψ φ hφ
    obtain ⟨M, rfl⟩ := (isSupportedOn_iff_exists_quditLocalOp S E).mp hE
    have hM_op : ∀ x y : ι → A,
        opMat (Matrix.toEuclideanLin (quditLocalOp S M)) x y =
          if ∀ i ∉ S, x i = y i then M (fun i ↦ x i.1) (fun i ↦ y i.1) else 0 := fun x y ↦ by
      rw [toEuclideanLin_quditLocalOp_eq_matOp, opMat_matOp (Q := A) (ι := ι)]
    have htr : (∑ x : ι → A, opMat (Matrix.toEuclideanLin (quditLocalOp S M)) x x) =
        (Fintype.card A : ℂ) ^ (Fintype.card ι - S.card) * M.trace := by
      simpa [Matrix.trace, Matrix.diag] using
        sum_diag_opMat_of_localKernel (M := fun u v ↦ M u v) hM_op
    by_cases hk0 : k = 0
    · obtain ⟨c, hc0, hc⟩ := hkl S (by omega) M
      rw [hc ψ hψ φ hφ, hc0 hk0, htr]
      by_cases hA0 : Fintype.card A = 0
      · have hle : 1 ≤ Fintype.card A ^ Fintype.card ι := by
          have := Submodule.finrank_le Q
          rw [hdim, hpow1, finrank_quditSpace] at this
          exact this
        have hn0 : Fintype.card ι = 0 := by
          by_contra hne
          rw [hA0, zero_pow hne] at hle
          omega
        have hS0 : S.card = 0 := Nat.eq_zero_of_le_zero (hn0 ▸ Finset.card_le_univ S)
        simp [hn0, hS0]
      · have hq_ne : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA0
        have hSn : S.card ≤ Fintype.card ι := Finset.card_le_univ S
        have hpow_eq : (Fintype.card A : ℂ) ^ Fintype.card ι =
            (Fintype.card A : ℂ) ^ S.card * (Fintype.card A : ℂ) ^ (Fintype.card ι - S.card) := by
          rw [← pow_add, Nat.add_sub_of_le hSn]
        congr 1
        rw [hpow_eq, mul_inv, mul_comm ((Fintype.card A : ℂ) ^ S.card)⁻¹, ← mul_assoc,
          mul_assoc _ ((Fintype.card A : ℂ) ^ (Fintype.card ι - S.card))⁻¹,
          inv_mul_cancel₀ (pow_ne_zero _ hq_ne), mul_one]
        ring
    · have hA1 : Fintype.card A = 1 := (Nat.pow_eq_one.mp hpow1).resolve_right hk0
      have : Unique A := (Fintype.card_eq_one_iff_nonempty_unique.mp hA1).some
      have hM : quditLocalOp S M = M.trace • (1 : Matrix (ι → A) (ι → A) ℂ) := by
        rw [show M.trace = M default default by
          simp [Matrix.trace, Matrix.diag, Finset.univ_unique]]
        ext x y
        rw [quditLocalOp_apply, Matrix.smul_apply, Matrix.one_apply]
        split_ifs with h1 h2
        · simp [Subsingleton.elim (fun i : S ↦ x i) default,
            Subsingleton.elim (fun i : S ↦ y i) default]
        · exact False.elim (h2 (Subsingleton.elim x y))
        · exact False.elim (h1 fun _ _ ↦ Subsingleton.elim _ _)
        · simp
      rw [htr, hM, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, inner_smul_right,
        hA1]
      simp

/-- Conversely, for `1 ≤ k` and `d ≤ |ι| + 1`, every `QuantumInformation.IsQuantumCodeQary Q k d`
is an `IsQuditQuantumCode Q k d`. -/
theorem isQuditQuantumCode_of_isQuantumCodeQary_of_pos [DecidableEq ι] [DecidableEq A]
    {Q : Submodule ℂ (QuditSpace A ι)} {k d : ℕ} (hk : 1 ≤ k) (hdn : d ≤ Fintype.card ι + 1)
    (h : IsQuantumCodeQary Q k d) :
    IsQuditQuantumCode Q k d := by
  rcases h with ⟨_, hd1, hdim, hdet, _, _⟩
  rw [isQuditQuantumCode_def]
  refine ⟨hdim, hd1, hdn, fun S hS M ↦ ?_⟩
  obtain ⟨c, hc⟩ := hdet S (by omega) (Matrix.toEuclideanLin (quditLocalOp S M))
    (isSupportedOn_toEuclideanLin_quditLocalOp S M)
  exact ⟨c, fun hk0 ↦ False.elim (by omega), hc⟩

/-- Every pure `[[n, k, d]]_q` qudit quantum code over a nonempty alphabet (or with `k = 0`) is a
`QuantumInformation.IsQuantumCodeQary`. -/
theorem IsPureQuditQuantumCode.isQuantumCodeQary [DecidableEq ι] [DecidableEq A]
    {Q : Submodule ℂ (QuditSpace A ι)} {k d : ℕ} (h : IsPureQuditQuantumCode Q k d)
    (hkA : k = 0 ∨ Nonempty A) :
    IsQuantumCodeQary Q k d :=
  h.isQuditQuantumCode.isQuantumCodeQary hkA

/-- Purity of a qudit quantum code is downward-monotone in distance `1 ≤ d' ≤ d`. -/
theorem IsPureQuditQuantumCode.mono_dist {Q : Submodule ℂ (QuditSpace A ι)} {k d d' : ℕ}
    (h : IsPureQuditQuantumCode Q k d) (hd'1 : 1 ≤ d') (hd'd : d' ≤ d) :
    IsPureQuditQuantumCode Q k d' := by
  classical
  rw [isPureQuditQuantumCode_def] at h ⊢; rcases h with ⟨hdim, _, hdn, hpure⟩
  exact ⟨hdim, hd'1, hd'd.trans hdn, fun S hS ↦ hpure S (hS.trans_le hd'd)⟩

/-- Any `[[n, k, d]]_q` qudit quantum code over an alphabet of size `q > 1` satisfies
`k ≤ n`. -/
theorem IsQuditQuantumCode.le_card {Q : Submodule ℂ (QuditSpace A ι)} {k d : ℕ}
    (hQ : IsQuditQuantumCode Q k d) (hq : 1 < Fintype.card A) : k ≤ Fintype.card ι := by
  classical
  rw [isQuditQuantumCode_def] at hQ
  have hle : Module.finrank ℂ Q ≤ Module.finrank ℂ (QuditSpace A ι) := Submodule.finrank_le Q
  rw [hQ.1, finrank_quditSpace] at hle
  exact (Nat.pow_le_pow_iff_right hq).mp hle

/-- Any pure `[[n, k, d]]_q` qudit quantum code over an alphabet of size `q > 1` satisfies
`k ≤ n`. -/
theorem IsPureQuditQuantumCode.le_card {Q : Submodule ℂ (QuditSpace A ι)} {k d : ℕ}
    (hQ : IsPureQuditQuantumCode Q k d) (hq : 1 < Fintype.card A) : k ≤ Fintype.card ι :=
  hQ.isQuditQuantumCode.le_card hq
end Codes

section ReindexCodes
variable {ι₁ : Type u₁} {ι₂ : Type u₂} {A₁ : Type v₁} {A₂ : Type v₂}
  [Fintype ι₁] [Fintype ι₂] [Fintype A₁] [Fintype A₂] [DecidableEq ι₁] [DecidableEq ι₂]

private def subFinsetArrowEquiv (eι : ι₁ ≃ ι₂) (eA : A₁ ≃ A₂) (S₂ : Finset ι₂) :
    (S₂.map eι.symm.toEmbedding → A₁) ≃ (S₂ → A₂) where
  toFun u₁ j₂ := eA (u₁ ⟨eι.symm j₂.1, Finset.mem_map_of_mem _ j₂.2⟩)
  invFun u₂ j₁ := eA.symm (u₂ ⟨eι j₁.1, by
    rcases Finset.mem_map.mp j₁.2 with ⟨k, hk, heq⟩; simpa [← heq] using hk⟩)
  left_inv u₁ := by ext j₁; simp
  right_inv u₂ := by ext j₂; simp

private lemma inner_quditReindexEquiv_quditLocalOp [DecidableEq A₁] [DecidableEq A₂]
    (eι : ι₁ ≃ ι₂) (eA : A₁ ≃ A₂) (S₂ : Finset ι₂) (M₂ : Matrix (S₂ → A₂) (S₂ → A₂) ℂ)
    (ψ₁ φ₁ : QuditSpace A₁ ι₁) :
    inner ℂ (quditReindexEquiv eι eA ψ₁)
        (Matrix.toEuclideanLin (quditLocalOp S₂ M₂) (quditReindexEquiv eι eA φ₁)) =
      inner ℂ ψ₁ (Matrix.toEuclideanLin (quditLocalOp (S₂.map eι.symm.toEmbedding)
        (M₂.submatrix (subFinsetArrowEquiv eι eA S₂) (subFinsetArrowEquiv eι eA S₂))) φ₁) := by
  let S₁ := S₂.map eι.symm.toEmbedding; let eS := subFinsetArrowEquiv eι eA S₂
  suffices hmap : Matrix.toEuclideanLin (quditLocalOp S₂ M₂) (quditReindexEquiv eι eA φ₁) =
      quditReindexEquiv eι eA (Matrix.toEuclideanLin (quditLocalOp S₁ (M₂.submatrix eS eS)) φ₁) by
    rw [hmap, LinearIsometryEquiv.inner_map_map]
  classical
  ext x₂
  simp only [Matrix.toLpLin_apply, quditReindexEquiv_apply_ofLp, Matrix.mulVec, dotProduct]
  rw [← (eι.arrowCongr eA).sum_comp]; refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
  have hmem : ∀ i₁ : ι₁, i₁ ∈ S₁ ↔ eι i₁ ∈ S₂ := fun i₁ ↦ by simp [S₁]
  have hcond : (∀ i₂, i₂ ∉ S₂ → x₂ i₂ = (eι.arrowCongr eA y₁) i₂) ↔
      (∀ i₁, i₁ ∉ S₁ → eA.symm (x₂ (eι i₁)) = y₁ i₁) :=
    ⟨fun h i₁ hi₁ ↦ by
      simpa [Equiv.arrowCongr_apply] using congr_arg eA.symm (h (eι i₁) (mt (hmem i₁).mpr hi₁)),
     fun h i₂ hi₂ ↦ by
      have hi₁ : eι.symm i₂ ∉ S₁ := fun hm ↦ hi₂ (by simpa using (hmem (eι.symm i₂)).mp hm)
      simpa [Equiv.arrowCongr_apply] using congr_arg eA (h (eι.symm i₂) hi₁)⟩
  rw [show (fun i₁ ↦ eA.symm ((eι.arrowCongr eA) y₁ (eι i₁))) = y₁ from
    funext fun _ ↦ by simp [Equiv.arrowCongr_apply]]
  congr 1; rw [quditLocalOp_apply, quditLocalOp_apply]; simp only [hcond]; split_ifs with hc
  · simp only [Matrix.submatrix_apply]; congr 1; ext j₂; simp [eS, subFinsetArrowEquiv]
  · rfl

private lemma finrank_map_quditReindexEquiv (eι : ι₁ ≃ ι₂) (eA : A₁ ≃ A₂)
    (Q : Submodule ℂ (QuditSpace A₁ ι₁)) :
    Module.finrank ℂ (Q.map
      (quditReindexEquiv eι eA : QuditSpace A₁ ι₁ →ₗ[ℂ] QuditSpace A₂ ι₂)) =
      Module.finrank ℂ Q := LinearEquiv.finrank_map_eq (quditReindexEquiv eι eA).toLinearEquiv Q

/-- Transfer of an `[[n, k, d]]_q` qudit code along coordinate and alphabet equivalences. -/
theorem IsQuditQuantumCode.map_quditReindexEquiv {Q : Submodule ℂ (QuditSpace A₁ ι₁)} {k d : ℕ}
    (hQ : IsQuditQuantumCode Q k d) (eι : ι₁ ≃ ι₂) (eA : A₁ ≃ A₂) :
    IsQuditQuantumCode (Q.map
      (quditReindexEquiv eι eA : QuditSpace A₁ ι₁ →ₗ[ℂ] QuditSpace A₂ ι₂)) k d := by
  classical
  rw [isQuditQuantumCode_def] at hQ ⊢; rcases hQ with ⟨hdim, hd1, hdn, hkl⟩
  refine ⟨by rw [finrank_map_quditReindexEquiv, hdim, Fintype.card_congr eA], hd1,
    by rwa [← Fintype.card_congr eι], fun S₂ hS₂ M₂ ↦ ?_⟩
  let S₁ := S₂.map eι.symm.toEmbedding; let eS := subFinsetArrowEquiv eι eA S₂
  obtain ⟨c, hc0, hc⟩ := hkl S₁ (by simpa [S₁] using hS₂) (M₂.submatrix eS eS)
  have htr : (M₂.submatrix eS eS).trace = M₂.trace := eS.sum_comp (fun u ↦ M₂ u u)
  refine ⟨c, fun hk0 ↦ by rw [hc0 hk0, htr, Fintype.card_congr eA]; simp [S₁], ?_⟩
  rintro _ ⟨ψ₁, hψ₁, rfl⟩ _ ⟨φ₁, hφ₁, rfl⟩
  change inner ℂ (quditReindexEquiv eι eA ψ₁)
      (Matrix.toEuclideanLin (quditLocalOp S₂ M₂) (quditReindexEquiv eι eA φ₁)) =
    c * inner ℂ (quditReindexEquiv eι eA ψ₁) (quditReindexEquiv eι eA φ₁)
  rw [inner_quditReindexEquiv_quditLocalOp, LinearIsometryEquiv.inner_map_map]
  exact hc ψ₁ hψ₁ φ₁ hφ₁

/-- Transfer of a pure `[[n, k, d]]_q` qudit code along coordinate and alphabet equivalences. -/
theorem IsPureQuditQuantumCode.map_quditReindexEquiv
    {Q : Submodule ℂ (QuditSpace A₁ ι₁)} {k d : ℕ}
    (hQ : IsPureQuditQuantumCode Q k d) (eι : ι₁ ≃ ι₂) (eA : A₁ ≃ A₂) :
    IsPureQuditQuantumCode (Q.map
      (quditReindexEquiv eι eA : QuditSpace A₁ ι₁ →ₗ[ℂ] QuditSpace A₂ ι₂)) k d := by
  classical
  rw [isPureQuditQuantumCode_def] at hQ ⊢; rcases hQ with ⟨hdim, hd1, hdn, hpure⟩
  refine ⟨by rw [finrank_map_quditReindexEquiv, hdim, Fintype.card_congr eA], hd1,
    by rwa [← Fintype.card_congr eι], ?_⟩
  rintro S₂ hS₂ M₂ _ ⟨ψ₁, hψ₁, rfl⟩ _ ⟨φ₁, hφ₁, rfl⟩
  let S₁ := S₂.map eι.symm.toEmbedding; let eS := subFinsetArrowEquiv eι eA S₂
  have htr : (M₂.submatrix eS eS).trace = M₂.trace := eS.sum_comp (fun u ↦ M₂ u u)
  change inner ℂ (quditReindexEquiv eι eA ψ₁)
      (Matrix.toEuclideanLin (quditLocalOp S₂ M₂) (quditReindexEquiv eι eA φ₁)) =
    ((Fintype.card A₂ ^ S₂.card : ℂ)⁻¹ * M₂.trace) *
      inner ℂ (quditReindexEquiv eι eA ψ₁) (quditReindexEquiv eι eA φ₁)
  rw [inner_quditReindexEquiv_quditLocalOp, LinearIsometryEquiv.inner_map_map,
    hpure S₁ (by simpa [S₁] using hS₂) (M₂.submatrix eS eS) ψ₁ hψ₁ φ₁ hφ₁, htr,
    Fintype.card_congr eA]; simp [S₁]
end ReindexCodes

/-! ### 4. Rains' pure shortening step, Quantum Singleton Bound, and pure quantum MDS codes -/

private lemma inner_eq_mul_inner_of_mem_span {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {s : Set E} (L : E →ₗ[ℂ] E) (c : ℂ)
    (hs : ∀ u ∈ s, ∀ w ∈ s, inner ℂ u (L w) = c * inner ℂ u w)
    {ψ φ : E} (hψ : ψ ∈ Submodule.span ℂ s) (hφ : φ ∈ Submodule.span ℂ s) :
    inner ℂ ψ (L φ) = c * inner ℂ ψ φ := by
  have hright : ∀ u ∈ s, inner ℂ u (L φ) = c * inner ℂ u φ := fun u hu ↦ by
    induction hφ using Submodule.span_induction with
    | mem w hw => exact hs u hu w hw
    | zero => simp
    | add x y _ _ ihx ihy => rw [map_add, inner_add_right, inner_add_right, ihx, ihy, mul_add]
    | smul a x _ ihx => rw [map_smul, inner_smul_right, inner_smul_right, ihx]; ring
  induction hψ using Submodule.span_induction with
  | mem u hu => exact hright u hu
  | zero => simp
  | add x y _ _ ihx ihy => rw [inner_add_left, inner_add_left, ihx, ihy, mul_add]
  | smul a x _ ihx => rw [inner_smul_left, inner_smul_left, ihx]; ring

private lemma card_subtype_ne_add_one {ι : Type u} [Fintype ι] (i₀ : ι)
    [Fintype {i : ι // i ≠ i₀}] : Fintype.card {i : ι // i ≠ i₀} + 1 = Fintype.card ι := by
  classical
  have heq : Fintype.card {i : ι // i ≠ i₀} + Fintype.card {i : ι // ¬ i ≠ i₀} = Fintype.card ι :=
    by rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl (· ≠ i₀))]
  have hU : Unique {i : ι // ¬ i ≠ i₀} :=
    ⟨⟨⟨i₀, not_not.mpr rfl⟩⟩, fun ⟨_, hj⟩ ↦ Subtype.ext (not_not.mp hj)⟩
  have := @Fintype.card_unique _ hU _; omega

private def siteInsertEquiv {ι : Type u} {A : Type v} [DecidableEq ι] (i₀ : ι) :
    A × ({i : ι // i ≠ i₀} → A) ≃ (ι → A) where
  toFun p i := if hi : i = i₀ then p.1 else p.2 ⟨i, hi⟩
  invFun x := (x i₀, fun j ↦ x j.1)
  left_inv p := Prod.ext (by simp) (funext fun j ↦ by simp [j.2])
  right_inv x := funext fun i ↦ by by_cases hi : i = i₀ <;> simp [hi]

private def liftEraseFinset {ι : Type u} [DecidableEq ι] (i₀ : ι)
    (S' : Finset {i : ι // i ≠ i₀}) : Finset ι :=
  insert i₀ (S'.map ⟨Subtype.val, Subtype.val_injective⟩)

private lemma card_liftEraseFinset {ι : Type u} [DecidableEq ι] (i₀ : ι)
    (S' : Finset {i : ι // i ≠ i₀}) : (liftEraseFinset i₀ S').card = S'.card + 1 := by
  rw [liftEraseFinset, Finset.card_insert_of_notMem (by simp), Finset.card_map]

private lemma mem_liftEraseFinset_iff_of_ne {ι : Type u} [DecidableEq ι] {i₀ i : ι}
    (hi : i ≠ i₀) (S' : Finset {i : ι // i ≠ i₀}) :
    i ∈ liftEraseFinset i₀ S' ↔ (⟨i, hi⟩ : {j : ι // j ≠ i₀}) ∈ S' := by
  simp [liftEraseFinset, hi]

private def liftEraseSupportEquiv {ι : Type u} {A : Type v} [DecidableEq ι] (i₀ : ι)
    (S' : Finset {i : ι // i ≠ i₀}) : (liftEraseFinset i₀ S' → A) ≃ A × (S' → A) where
  toFun u := (u ⟨i₀, Finset.mem_insert_self _ _⟩,
    fun j ↦ u ⟨j.1.1, Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ j.2)⟩)
  invFun p s := if hs : s.1 = i₀ then p.1
    else p.2 ⟨⟨s.1, hs⟩, (mem_liftEraseFinset_iff_of_ne hs S').mp s.2⟩
  left_inv u := funext fun s ↦ by
    by_cases hs : s.1 = i₀
    · simp only [hs, ↓reduceDIte]; congr 1; exact Subtype.ext hs.symm
    · simp [hs]
  right_inv p := Prod.ext (by simp) (funext fun j ↦ by simp [j.1.2])

private noncomputable def liftEraseMatrix {ι : Type u} {A : Type v}
    [DecidableEq ι] [DecidableEq A] (i₀ : ι) (S' : Finset {i : ι // i ≠ i₀})
    (M' : Matrix (S' → A) (S' → A) ℂ) (z z' : A) :
    Matrix (liftEraseFinset i₀ S' → A) (liftEraseFinset i₀ S' → A) ℂ :=
  (Matrix.of fun (p q : A × (S' → A)) ↦ if p.1 = z ∧ q.1 = z' then M' p.2 q.2 else 0).submatrix
    (liftEraseSupportEquiv i₀ S') (liftEraseSupportEquiv i₀ S')

private lemma trace_liftEraseMatrix {ι : Type u} {A : Type v} [Fintype A]
    [DecidableEq ι] [DecidableEq A] (i₀ : ι)
    (S' : Finset {i : ι // i ≠ i₀}) (M' : Matrix (S' → A) (S' → A) ℂ) (z z' : A) :
    (liftEraseMatrix i₀ S' M' z z').trace = if z = z' then M'.trace else 0 := by
  classical
  let B : Matrix (A × (S' → A)) (A × (S' → A)) ℂ :=
    Matrix.of fun p q ↦ if p.1 = z ∧ q.1 = z' then M' p.2 q.2 else 0
  have htr : (liftEraseMatrix i₀ S' M' z z').trace = B.trace :=
    (liftEraseSupportEquiv i₀ S').sum_comp (fun p ↦ B p p)
  rw [htr, Matrix.trace, Fintype.sum_prod_type]; split_ifs with hzz
  · subst hzz; rw [Finset.sum_eq_single z]
    · simp [B, Matrix.trace, Matrix.diag]
    · intro a _ haz; simp [B, Matrix.diag, haz]
    · intro hz; exact absurd (Finset.mem_univ z) hz
  · refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun u' _ ↦ ?_
    simp only [B, Matrix.diag, Matrix.of_apply]; split_ifs with h
    · exact absurd (h.1.symm.trans h.2) hzz
    · rfl

private lemma quditLocalOp_liftEraseMatrix_apply {ι : Type u} {A : Type v}
    [DecidableEq ι] [DecidableEq A] (i₀ : ι) (S' : Finset {i : ι // i ≠ i₀})
    (M' : Matrix (S' → A) (S' → A) ℂ) (z z' a b : A) (x' y' : {i : ι // i ≠ i₀} → A) :
    quditLocalOp (liftEraseFinset i₀ S') (liftEraseMatrix i₀ S' M' z z')
        (siteInsertEquiv i₀ (a, x')) (siteInsertEquiv i₀ (b, y')) =
      if a = z ∧ b = z' then quditLocalOp S' M' x' y' else 0 := by
  classical
  have hcond : (∀ i, i ∉ liftEraseFinset i₀ S' →
      siteInsertEquiv i₀ (a, x') i = siteInsertEquiv i₀ (b, y') i) ↔
      (∀ j, j ∉ S' → x' j = y' j) :=
    ⟨fun h j hj ↦ by
      simpa [siteInsertEquiv, j.2] using h j.1 (mt (mem_liftEraseFinset_iff_of_ne j.2 S').mp hj),
     fun h i hi ↦ by
      have hne : i ≠ i₀ := by rintro rfl; exact hi (Finset.mem_insert_self _ _)
      simpa [siteInsertEquiv, hne] using
        h ⟨i, hne⟩ (mt (mem_liftEraseFinset_iff_of_ne hne S').mpr hi)⟩
  have heval : ∀ (c : A) (w' : {i : ι // i ≠ i₀} → A),
      liftEraseSupportEquiv i₀ S' (fun s ↦ siteInsertEquiv i₀ (c, w') s.1) =
        (c, fun j : S' ↦ w' j.1) := fun c w' ↦
    Prod.ext (by simp [liftEraseSupportEquiv, siteInsertEquiv])
      (funext fun j ↦ by simp [liftEraseSupportEquiv, siteInsertEquiv, j.1.2])
  rw [quditLocalOp_apply, quditLocalOp_apply]; simp only [hcond]
  split_ifs with hc hab
  · simp [liftEraseMatrix, heval, hab]
  · simp [liftEraseMatrix, heval, hab]
  all_goals rfl

/-- **Rains' pure shortening step**: erasing any site `i₀ : ι` from a pure `[[n, k, d]]_q` qudit
quantum code with `|A| ≥ 1` and `d ≥ 2` yields a pure `[[n - 1, k + 1, d - 1]]_q` qudit quantum
code on `{i : ι // i ≠ i₀}`. -/
theorem exists_isPureQuditQuantumCode_erase {ι : Type u} {A : Type v}
    [Fintype ι] [Fintype A] {Q : Submodule ℂ (QuditSpace A ι)} {k d : ℕ}
    (hq : 1 ≤ Fintype.card A) (hd : 2 ≤ d) (i₀ : ι) [Fintype {i : ι // i ≠ i₀}]
    (hQ : IsPureQuditQuantumCode Q k d) :
    ∃ Q' : Submodule ℂ (QuditSpace A {i : ι // i ≠ i₀}),
      IsPureQuditQuantumCode Q' (k + 1) (d - 1) := by
  classical
  obtain rfl : ‹Fintype {i : ι // i ≠ i₀}› = Subtype.fintype (· ≠ i₀) := Subsingleton.elim _ _
  rw [isPureQuditQuantumCode_def] at hQ; rcases hQ with ⟨hdim, _, hdn, hpure⟩
  let q := Fintype.card A; let K_dim := Module.finrank ℂ Q
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let b : OrthonormalBasis (Fin K_dim) ℂ Q := stdOrthonormalBasis ℂ Q
  let v : Fin K_dim × A → QuditSpace A {i : ι // i ≠ i₀} := fun p ↦ WithLp.toLp 2 fun x' ↦
    (Real.sqrt (q : ℝ) : ℂ) * (b p.1 : QuditSpace A ι).ofLp (siteInsertEquiv i₀ (p.2, x'))
  have hv_inner : ∀ (S' : Finset {i : ι // i ≠ i₀}), S'.card < d - 1 →
      ∀ (M' : Matrix (S' → A) (S' → A) ℂ) (p₁ p₂ : Fin K_dim × A),
        inner ℂ (v p₁) (Matrix.toEuclideanLin (quditLocalOp S' M') (v p₂)) =
          ((q ^ S'.card : ℂ)⁻¹ * M'.trace) * (if p₁ = p₂ then 1 else 0) := by
    intro S' hS' M' ⟨m₁, z₁⟩ ⟨m₂, z₂⟩
    have hS : (liftEraseFinset i₀ S').card < d := by rw [card_liftEraseFinset]; omega
    have hexpand :
        inner ℂ (v (m₁, z₁)) (Matrix.toEuclideanLin (quditLocalOp S' M') (v (m₂, z₂))) =
          (q : ℂ) * inner ℂ (b m₁ : QuditSpace A ι) (Matrix.toEuclideanLin
            (quditLocalOp (liftEraseFinset i₀ S') (liftEraseMatrix i₀ S' M' z₁ z₂))
            (b m₂ : QuditSpace A ι)) := by
      rw [PiLp.inner_apply, PiLp.inner_apply, ← (siteInsertEquiv i₀).sum_comp,
        Fintype.sum_prod_type]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply]
      symm; rw [Finset.sum_eq_single z₁]
      · rw [Finset.mul_sum]
        have hsqrt : (Real.sqrt (q : ℝ) : ℂ) * (Real.sqrt (q : ℝ) : ℂ) = (q : ℂ) := by
          norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg q)
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        have hy_sum : ∑ y : ι → A, quditLocalOp (liftEraseFinset i₀ S')
            (liftEraseMatrix i₀ S' M' z₁ z₂) (siteInsertEquiv i₀ (z₁, x')) y *
            (b m₂ : QuditSpace A ι).ofLp y = ∑ y' : ({i : ι // i ≠ i₀} → A),
            quditLocalOp S' M' x' y' *
              (b m₂ : QuditSpace A ι).ofLp (siteInsertEquiv i₀ (z₂, y')) := by
          rw [← (siteInsertEquiv i₀).sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single z₂]
          · refine Finset.sum_congr rfl fun y' _ ↦ ?_
            rw [quditLocalOp_liftEraseMatrix_apply]; simp
          · intro b' _ hb'; refine Finset.sum_eq_zero fun y' _ ↦ ?_
            rw [quditLocalOp_liftEraseMatrix_apply]; simp [hb']
          · intro hz₂; exact absurd (Finset.mem_univ z₂) hz₂
        have hinner_y : ∑ y' : ({i : ι // i ≠ i₀} → A), quditLocalOp S' M' x' y' *
            ((Real.sqrt (q : ℝ) : ℂ) *
              (b m₂ : QuditSpace A ι).ofLp (siteInsertEquiv i₀ (z₂, y'))) =
            (Real.sqrt (q : ℝ) : ℂ) * ∑ y' : ({i : ι // i ≠ i₀} → A), quditLocalOp S' M' x' y' *
              (b m₂ : QuditSpace A ι).ofLp (siteInsertEquiv i₀ (z₂, y')) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        dsimp only [v]; rw [hy_sum, hinner_y, map_mul, Complex.conj_ofReal, ← hsqrt]; ring
      · intro a _ ha; refine Finset.sum_eq_zero fun x' _ ↦ ?_
        have hzero : ∑ y : ι → A, quditLocalOp (liftEraseFinset i₀ S')
            (liftEraseMatrix i₀ S' M' z₁ z₂) (siteInsertEquiv i₀ (a, x')) y *
            (b m₂ : QuditSpace A ι).ofLp y = 0 := by
          rw [← (siteInsertEquiv i₀).sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun b' _ ↦ Finset.sum_eq_zero fun y' _ ↦ ?_
          rw [quditLocalOp_liftEraseMatrix_apply]; simp [ha]
        rw [hzero, zero_mul]
      · intro hz₁; exact absurd (Finset.mem_univ z₁) hz₁
    rw [hexpand, hpure (liftEraseFinset i₀ S') hS (liftEraseMatrix i₀ S' M' z₁ z₂)
      (b m₁).1 (b m₁).2 (b m₂).1 (b m₂).2, ← Submodule.coe_inner,
      orthonormal_iff_ite.mp b.orthonormal, trace_liftEraseMatrix]
    have hpow : (q : ℂ) * (q ^ (liftEraseFinset i₀ S').card : ℂ)⁻¹ = (q ^ S'.card : ℂ)⁻¹ := by
      rw [card_liftEraseFinset, pow_succ, mul_inv, mul_comm (q ^ S'.card : ℂ)⁻¹, ← mul_assoc,
        mul_inv_cancel₀ hq_ne, one_mul]
    rw [show (q : ℂ) * (((q ^ (liftEraseFinset i₀ S').card : ℂ)⁻¹ *
        (if z₁ = z₂ then M'.trace else 0)) * (if m₁ = m₂ then (1 : ℂ) else 0)) =
        ((q : ℂ) * (q ^ (liftEraseFinset i₀ S').card : ℂ)⁻¹) *
        ((if z₁ = z₂ then M'.trace else 0) * (if m₁ = m₂ then 1 else 0)) by ring, hpow]
    by_cases hm : m₁ = m₂ <;> by_cases hz : z₁ = z₂ <;> simp [hm, hz]
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro p₁ p₂
    have h0 := hv_inner ∅ (by simp; omega) 1 p₁ p₂
    rw [quditLocalOp_one, toEuclideanLin_one_apply] at h0
    simpa [Matrix.trace, Finset.univ_unique] using h0
  refine ⟨Submodule.span ℂ (Set.range v), ?_⟩; rw [isPureQuditQuantumCode_def]
  refine ⟨?_, by omega, by have := card_subtype_ne_add_one i₀; omega, ?_⟩
  · rw [finrank_span_eq_card hv_ortho.linearIndependent, Fintype.card_prod, Fintype.card_fin]
    change K_dim * q = q ^ (k + 1); rw [show K_dim = q ^ k from hdim, pow_succ]
  · intro S' hS' M' ψ hψ φ hφ
    refine inner_eq_mul_inner_of_mem_span
      (Matrix.toEuclideanLin (quditLocalOp S' M')) ((q ^ S'.card : ℂ)⁻¹ * M'.trace) ?_ hψ hφ
    rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩; rw [hv_inner S' hS' M' p₁ p₂, orthonormal_iff_ite.mp hv_ortho]

/-- **Quantum Singleton Bound (additive form)**: every pure `[[n, k, d]]_q` qudit quantum code
with alphabet size `|A| > 1` satisfies `k + 2 * (d - 1) ≤ |ι|`. -/
theorem IsPureQuditQuantumCode.add_two_mul_sub_one_le_card {ι : Type u} {A : Type v}
    [Fintype ι] [Fintype A] {Q : Submodule ℂ (QuditSpace A ι)} {k d : ℕ}
    (hQ : IsPureQuditQuantumCode Q k d) (hq : 1 < Fintype.card A) :
    k + 2 * (d - 1) ≤ Fintype.card ι := by
  classical
  induction d using Nat.strong_induction_on generalizing ι k Q with
  | ind d ih =>
    by_cases hd2 : 2 ≤ d
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by have := hQ.2.2.1; omega)
      obtain ⟨Q', hQ'⟩ := exists_isPureQuditQuantumCode_erase hq.le hd2 i₀ hQ
      have := ih (d - 1) (by omega) hQ'; have := card_subtype_ne_add_one i₀; omega
    · obtain rfl : d = 1 := by have := hQ.2.1; omega
      simpa using hQ.isQuditQuantumCode.le_card hq

/-- **Quantum Singleton Bound**: every pure `[[n, k, d]]_q` qudit quantum code with alphabet size
`|A| > 1` satisfies `2 * d ≤ |ι| - k + 2`. -/
theorem IsPureQuditQuantumCode.quantum_singleton_bound {ι : Type u} {A : Type v}
    [Fintype ι] [Fintype A] {Q : Submodule ℂ (QuditSpace A ι)} {k d : ℕ}
    (hQ : IsPureQuditQuantumCode Q k d) (hq : 1 < Fintype.card A) :
    2 * d ≤ Fintype.card ι - k + 2 := by
  have := hQ.add_two_mul_sub_one_le_card hq; have := hQ.2.1; omega

/-- A subspace `Q ≤ QuditSpace A ι` is a *pure quantum MDS code* with parameters
`[[n, k, d]]_q` if it is a pure `[[n, k, d]]_q` code attaining equality `2 * d + k = |ι| + 2`
(equivalently `k ≤ |ι|` and `2 * d = |ι| - k + 2`) in the Quantum Singleton Bound. -/
def IsPureQuditQuantumMDS {ι : Type u} {A : Type v} [Fintype ι] [Fintype A]
    (Q : Submodule ℂ (QuditSpace A ι)) (k d : ℕ) : Prop :=
  IsPureQuditQuantumCode Q k d ∧ 2 * d + k = Fintype.card ι + 2

/-- Definitional characterization of `IsPureQuditQuantumMDS`. -/
theorem isPureQuditQuantumMDS_def {ι : Type u} {A : Type v} [Fintype ι] [Fintype A]
    (Q : Submodule ℂ (QuditSpace A ι)) (k d : ℕ) :
    IsPureQuditQuantumMDS Q k d ↔
      IsPureQuditQuantumCode Q k d ∧ 2 * d + k = Fintype.card ι + 2 := by rfl

/-- Every pure `[[n, k, d]]_q` quantum MDS code satisfies `k ≤ |ι|` and `2 * d = |ι| - k + 2`. -/
theorem IsPureQuditQuantumMDS.two_mul_eq {ι : Type u} {A : Type v} [Fintype ι] [Fintype A]
    {Q : Submodule ℂ (QuditSpace A ι)} {k d : ℕ} (hQ : IsPureQuditQuantumMDS Q k d) :
    k ≤ Fintype.card ι ∧ 2 * d = Fintype.card ι - k + 2 := by
  have hd1 := hQ.1.2.1; have heq := hQ.2; omega

/-- Every pure `[[n, k, d]]_q` quantum MDS code over a nonempty alphabet (or with `k = 0`) is a
`QuantumInformation.IsQuantumMDS` code. -/
theorem IsPureQuditQuantumMDS.isQuantumMDS {ι : Type u} {A : Type v}
    [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]
    {Q : Submodule ℂ (QuditSpace A ι)} {k d : ℕ} (hQ : IsPureQuditQuantumMDS Q k d)
    (hkA : k = 0 ∨ Nonempty A) :
    IsQuantumMDS Q k d := by
  rw [isQuantumMDS_iff_add_eq]
  exact ⟨hQ.1.isQuantumCodeQary hkA, by have := hQ.2; omega⟩

/-- Transfer of a pure quantum MDS code along coordinate and alphabet equivalences. -/
theorem IsPureQuditQuantumMDS.map_quditReindexEquiv
    {ι₁ : Type u₁} {ι₂ : Type u₂} {A₁ : Type v₁} {A₂ : Type v₂}
    [Fintype ι₁] [Fintype ι₂] [Fintype A₁] [Fintype A₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {Q : Submodule ℂ (QuditSpace A₁ ι₁)} {k d : ℕ}
    (hQ : IsPureQuditQuantumMDS Q k d) (eι : ι₁ ≃ ι₂) (eA : A₁ ≃ A₂) :
    IsPureQuditQuantumMDS
      (Q.map (quditReindexEquiv eι eA : QuditSpace A₁ ι₁ →ₗ[ℂ] QuditSpace A₂ ι₂)) k d :=
  ⟨hQ.1.map_quditReindexEquiv eι eA, by rw [← Fintype.card_congr eι]; exact hQ.2⟩

private def finNeZeroEquiv {m : ℕ} (hm : 1 ≤ m) :
    {i : Fin m // i ≠ ⟨0, hm⟩} ≃ Fin (m - 1) where
  toFun j := ⟨j.1.val - 1, by
    have : j.1.val ≠ 0 := fun h ↦ j.2 (Fin.ext h); have := j.1.isLt; omega⟩
  invFun k := ⟨⟨k.val + 1, by omega⟩, fun h ↦ by have := congr_arg Fin.val h; simp at this⟩
  left_inv j := by have : j.1.val ≠ 0 := fun h ↦ j.2 (Fin.ext h); ext; dsimp; omega
  right_inv _ := by ext; dsimp

/-- Iterated shortening of a pure `[[n₀, k₀, d₀]]_q` quantum MDS code `ℓ < d₀` times over an
alphabet with `|A| > 1` yields a pure `[[n₀ - ℓ, k₀ + ℓ, d₀ - ℓ]]_q` quantum MDS code. -/
theorem exists_isPureQuditQuantumMDS_shortening {A : Type v} [Fintype A]
    {n₀ k₀ d₀ ℓ : ℕ} (hq : 1 < Fintype.card A) (hℓ : ℓ < d₀)
    (h₀ : ∃ Q₀ : Submodule ℂ (QuditSpace A (Fin n₀)), IsPureQuditQuantumMDS Q₀ k₀ d₀) :
    ∃ Q : Submodule ℂ (QuditSpace A (Fin (n₀ - ℓ))),
      IsPureQuditQuantumMDS Q (k₀ + ℓ) (d₀ - ℓ) := by
  induction ℓ with
  | zero => simpa using h₀
  | succ ℓ ih =>
      obtain ⟨Qℓ, hQℓ, hmds⟩ := ih (by omega)
      have hadd := hQℓ.add_two_mul_sub_one_le_card hq; rw [Fintype.card_fin] at hadd hmds
      have hm : 1 ≤ n₀ - ℓ := by omega
      obtain ⟨Q', hQ'⟩ := exists_isPureQuditQuantumCode_erase hq.le (by omega) ⟨0, hm⟩ hQℓ
      have hQ_next := hQ'.map_quditReindexEquiv (finNeZeroEquiv hm) (Equiv.refl A)
      rw [show n₀ - (ℓ + 1) = n₀ - ℓ - 1 by omega, show k₀ + (ℓ + 1) = k₀ + ℓ + 1 by omega,
        show d₀ - (ℓ + 1) = d₀ - ℓ - 1 by omega]
      exact ⟨_, hQ_next, by rw [Fintype.card_fin]; omega⟩

/-- **Propagation of pure quantum MDS codes**: for `|A| > 1`, `2 ≤ d₀`, and `ℓ ≤ d₀ - 2`, the
existence of a pure `[[n₀, n₀ + 2 - 2 * d₀, d₀]]_q` quantum MDS code implies the existence of a
pure `[[n₀ - ℓ, n₀ + ℓ + 2 - 2 * d₀, d₀ - ℓ]]_q` quantum MDS code. -/
theorem exists_isPureQuditQuantumMDS_propagation {A : Type v} [Fintype A]
    {n₀ d₀ ℓ : ℕ} (hq : 1 < Fintype.card A) (hd₀ : 2 ≤ d₀) (hℓ : ℓ ≤ d₀ - 2)
    (h₀ : ∃ Q₀ : Submodule ℂ (QuditSpace A (Fin n₀)),
      IsPureQuditQuantumMDS Q₀ (n₀ + 2 - 2 * d₀) d₀) :
    ∃ Q : Submodule ℂ (QuditSpace A (Fin (n₀ - ℓ))),
      IsPureQuditQuantumMDS Q (n₀ + ℓ + 2 - 2 * d₀) (d₀ - ℓ) := by
  obtain ⟨Q₀, hQ₀⟩ := h₀; have hmds₀ := hQ₀.2; rw [Fintype.card_fin] at hmds₀
  obtain ⟨Q, hQ⟩ := exists_isPureQuditQuantumMDS_shortening hq (show ℓ < d₀ by omega) ⟨Q₀, hQ₀⟩
  rw [show n₀ + 2 - 2 * d₀ + ℓ = n₀ + ℓ + 2 - 2 * d₀ by omega] at hQ; exact ⟨Q, hQ⟩

/-! ### 5. Non-vacuity and hypothesis-sharpness witnesses -/

/-- The full qudit state space `⊤` is a pure `[[n, n, 1]]_q` quantum MDS code for every finite
index set `ι` and finite alphabet `A`. -/
theorem isPureQuditQuantumMDS_top {ι : Type u} {A : Type v} [Fintype ι] [Fintype A] :
    IsPureQuditQuantumMDS (⊤ : Submodule ℂ (QuditSpace A ι)) (Fintype.card ι) 1 := by
  classical
  rw [isPureQuditQuantumMDS_def, isPureQuditQuantumCode_def]
  refine ⟨⟨by rw [finrank_top, finrank_quditSpace], le_rfl, Nat.le_add_left 1 _, ?_⟩, by omega⟩
  intro S hS M ψ _ φ _; obtain rfl : S = ∅ := Finset.card_eq_zero.mp (by omega)
  rw [quditLocalOp_empty, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
    inner_smul_right, Finset.card_empty, pow_zero, inv_one, one_mul,
    trace_congr_fintype _ inferInstance M]

private lemma sum_fin_two_eq_diag {A : Type v} [Fintype A] [DecidableEq A]
    (f : (Fin 2 → A) → ℂ) :
    ∑ x : Fin 2 → A, (if x 0 = x 1 then f x else 0) = ∑ a : A, f (fun _ ↦ a) := by
  rw [← (piFinTwoEquiv (fun _ ↦ A)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_eq_single a]
  · rw [show (piFinTwoEquiv (fun _ ↦ A)).symm (a, a) = fun _ ↦ a from
      funext fun i ↦ by fin_cases i <;> rfl]; simp
  · intro b _ hba; simp [hba.symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- For every finite alphabet `A` with `|A| > 1`, the span of the maximally entangled two-qudit
Bell state `∑_{a ∈ A} |a, a⟩` is a pure `[[2, 0, 2]]_q` quantum MDS code on `Fin 2`. -/
theorem exists_isPureQuditQuantumMDS_bell {A : Type v} [Fintype A] (hq : 1 < Fintype.card A) :
    ∃ Q : Submodule ℂ (QuditSpace A (Fin 2)), IsPureQuditQuantumMDS Q 0 2 := by
  classical
  let q := Fintype.card A; have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card A by omega)
  let ψ_bell : QuditSpace A (Fin 2) := WithLp.toLp 2 fun x ↦ if x 0 = x 1 then (1 : ℂ) else 0
  have hψ_ne : ψ_bell ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_arg WithLp.ofLp h0) (fun _ ↦ a₀); simp [ψ_bell] at this
  have hnorm : inner ℂ ψ_bell ψ_bell = (q : ℂ) := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, ψ_bell]
    simp_rw [show ∀ x : Fin 2 → A, (if x 0 = x 1 then (1 : ℂ) else 0) *
        (starRingEnd ℂ) (if x 0 = x 1 then (1 : ℂ) else 0) =
        if x 0 = x 1 then (1 : ℂ) else 0 from fun _ ↦ by split_ifs <;> simp, sum_fin_two_eq_diag]
    simp [q]
  refine ⟨Submodule.span ℂ {ψ_bell}, ?_⟩
  rw [isPureQuditQuantumMDS_def, isPureQuditQuantumCode_def]
  refine ⟨⟨by rw [finrank_span_singleton hψ_ne, pow_zero], by omega, by simp, ?_⟩, by simp⟩
  intro S hS M ψ hψ φ hφ
  refine inner_eq_mul_inner_of_mem_span
    (Matrix.toEuclideanLin (quditLocalOp S M)) ((q ^ S.card : ℂ)⁻¹ * M.trace) ?_ hψ hφ
  rintro _ rfl _ rfl; rcases (show S.card = 0 ∨ S.card = 1 by omega) with h0 | h1
  · obtain rfl : S = ∅ := Finset.card_eq_zero.mp h0
    rw [quditLocalOp_empty, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
      inner_smul_right, Finset.card_empty, pow_zero, inv_one, one_mul,
      trace_congr_fintype _ inferInstance M]
  · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp h1
    have hlhs :
        inner ℂ ψ_bell (Matrix.toEuclideanLin (quditLocalOp {i₀} M) ψ_bell) = M.trace := by
      rw [PiLp.inner_apply]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, ψ_bell]
      have hstep1 : ∀ x : Fin 2 → A,
          (∑ y : Fin 2 → A, quditLocalOp {i₀} M x y * (if y 0 = y 1 then (1 : ℂ) else 0)) *
              (starRingEnd ℂ) (if x 0 = x 1 then (1 : ℂ) else 0) =
            if x 0 = x 1 then ∑ c : A, quditLocalOp {i₀} M x (fun _ ↦ c) else 0 := fun x ↦ by
        split_ifs with hx
        · rw [map_one, mul_one]; simp_rw [show ∀ y : Fin 2 → A, quditLocalOp {i₀} M x y *
            (if y 0 = y 1 then (1 : ℂ) else 0) = if y 0 = y 1 then quditLocalOp {i₀} M x y else 0
            from fun _ ↦ by split_ifs <;> simp, sum_fin_two_eq_diag]
        · simp
      simp_rw [hstep1, sum_fin_two_eq_diag]
      have hdiag : ∀ a : A, (∑ c : A, quditLocalOp {i₀} M (fun _ ↦ a) (fun _ ↦ c)) =
          M (fun _ ↦ a) (fun _ ↦ a) := fun a ↦ by
        rw [Finset.sum_eq_single a]
        · simp [quditLocalOp_apply]
        · intro c _ hca
          have hi₁ : i₀ + 1 ∉ ({i₀} : Finset (Fin 2)) := by fin_cases i₀ <;> decide
          have hnot : ¬ ∀ i, i ∉ ({i₀} : Finset (Fin 2)) → a = c :=
            fun hall ↦ hca.symm (hall _ hi₁)
          rw [quditLocalOp_apply]; split_ifs; rfl
        · intro ha; exact absurd (Finset.mem_univ a) ha
      simp_rw [hdiag]
      let e_sing : (({i₀} : Finset (Fin 2)) → A) ≃ A :=
        { toFun := fun u ↦ u ⟨i₀, Finset.mem_singleton_self i₀⟩, invFun := fun a _ ↦ a
          left_inv := fun u ↦ by
            ext ⟨j, hj⟩; obtain rfl : j = i₀ := Finset.mem_singleton.mp hj; rfl
          right_inv := fun _ ↦ rfl }
      rw [Matrix.trace, ← e_sing.symm.sum_comp]; rfl
    rw [hlhs, hnorm, Finset.card_singleton, pow_one, mul_assoc, mul_comm M.trace, ← mul_assoc,
      inv_mul_cancel₀ hq_ne, one_mul]

/-- **Sharpness of `1 < Fintype.card A` in the Quantum Singleton Bound**: over a `1`-element
alphabet `Unit`, the full space `⊤` on `Fin 1` is a pure `[[1, 0, 2]]_1` code even though
`2 * 2 ≤ Fintype.card (Fin 1) - 0 + 2` (`4 ≤ 3`) fails. -/
theorem exists_isPureQuditQuantumCode_singleton_violation_unit :
    ∃ Q : Submodule ℂ (QuditSpace Unit (Fin 1)),
      IsPureQuditQuantumCode Q 0 2 ∧ ¬ (2 * 2 ≤ Fintype.card (Fin 1) - 0 + 2) := by
  refine ⟨⊤, ?_, by simp⟩; rw [isPureQuditQuantumCode_def]
  refine ⟨by rw [finrank_top, finrank_quditSpace]; simp, by omega, by simp, ?_⟩
  intro S _ M ψ _ φ _
  have hM : quditLocalOp S M = M.trace • (1 : Matrix (Fin 1 → Unit) (Fin 1 → Unit) ℂ) := by
    rw [show M.trace = M default default by simp [Matrix.trace, Matrix.diag, Finset.univ_unique]]
    ext x y; rw [quditLocalOp_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs with h1 h2
    · simp only [smul_eq_mul, mul_one]
    · exact False.elim (h2 (Subsingleton.elim x y))
    · exact False.elim (h1 fun _ _ ↦ Subsingleton.elim _ _)
    · simp
  rw [hM, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, inner_smul_right]; simp

end QuantumInformation
