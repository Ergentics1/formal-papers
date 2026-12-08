module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

/-!
# Hilbert–Schmidt Inner Product, Polarization, and Trace-Class Products

This module develops the Hilbert–Schmidt operator predicate, the Hilbert–Schmidt sesquilinear
inner product and its complex polarization formula, basis-independent diagonal operator traces,
and the unconditional Cauchy–Schwarz nuclearity estimate for products $S^\dagger T$ of bounded
operators on Hilbert spaces, building directly on `TauCeti`'s Hilbert–Schmidt energy
(`ContinuousLinearMap.hilbertSchmidtEnergy`), Hilbert–Schmidt norm
(`ContinuousLinearMap.hilbertSchmidtNorm`), singular / approximation numbers
(`ContinuousLinearMap.singularValue`), and nuclear singular-value gauge
(`ContinuousLinearMap.nuclearENorm`).

## Main declarations

- `ContinuousLinearMap.IsHilbertSchmidt`,
  `ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top`,
  `ContinuousLinearMap.IsHilbertSchmidt.summable_norm_sq_apply`,
  `ContinuousLinearMap.IsHilbertSchmidt.tsum_norm_sq_apply`: the Hilbert–Schmidt predicate,
  basis-independence of finite Hilbert–Schmidt energy, square-summability of column norms,
  algebraic / adjoint / ideal closure, one-dimensional complex norm specialization, and
  nontrivial positive and negative witnesses on $\mathbb{C}$ and $\ell^2(\mathbb{N}, \mathbb{C})$.
- `PaperLib.ContinuousLinearMap.hilbertSchmidtInner`,
  `ContinuousLinearMap.hilbertSchmidtInner_eq_tsum`,
  `ContinuousLinearMap.four_mul_tsum_inner_apply`,
  `ContinuousLinearMap.four_mul_hilbertSchmidtInner`: the Hilbert–Schmidt inner product
  $\langle S, T \rangle_{\mathrm{HS}}$, absolute summability and Cauchy–Schwarz bounds, complex
  polarization across every orthonormal Hilbert basis, basis-independence, and sesquilinearity.
- `ContinuousLinearMap.HasSummableDiagonalTrace`,
  `ContinuousLinearMap.operatorTrace`: unconditional diagonal trace summability relative to an
  orthonormal Hilbert basis and the canonical operator trace $\mathrm{tr}(A)$.
- `ContinuousLinearMap.nuclearENorm_adjoint_comp_le`,
  `ContinuousLinearMap.IsHilbertSchmidt.nuclearENorm_adjoint_comp_le_ofReal`,
  `ContinuousLinearMap.IsHilbertSchmidt.nuclearENorm_adjoint_comp_lt_top`,
  `ContinuousLinearMap.tsum_inner_adjoint_comp_eq_hilbertSchmidtInner`,
  `ContinuousLinearMap.operatorTrace_adjoint_comp`,
  `ContinuousLinearMap.operatorTrace_sum_adjoint_comp`: unconditional Cauchy–Schwarz nuclearity
  $\|S^\dagger T\|_1 \le E_b(S)^{1/2} E_b(T)^{1/2}$ in $[0, \infty]$ and basis-independent trace
  identities $\mathrm{tr}(S^\dagger T) = \langle S, T \rangle_{\mathrm{HS}}$ for products and
  finite sums of Hilbert–Schmidt operators.

## Source correspondence

- `\label{sec:lcglie-plancherel}`: `ContinuousLinearMap.IsHilbertSchmidt`,
  `PaperLib.ContinuousLinearMap.hilbertSchmidtInner`,
  `ContinuousLinearMap.HasSummableDiagonalTrace`,
  `ContinuousLinearMap.operatorTrace`, `ContinuousLinearMap.nuclearENorm_adjoint_comp_le`
- `\label{def:lcglie-hs-and-plancherel}`: `ContinuousLinearMap.IsHilbertSchmidt`,
  `ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top`,
  `PaperLib.ContinuousLinearMap.hilbertSchmidtInner`,
  `ContinuousLinearMap.HasSummableDiagonalTrace`,
  `ContinuousLinearMap.operatorTrace` (parts (a) and (b), reusing
  `ContinuousLinearMap.hilbertSchmidtEnergy`, `ContinuousLinearMap.hilbertSchmidtNorm`,
  `ContinuousLinearMap.singularValue`, and `ContinuousLinearMap.nuclearENorm` from `TauCeti`)
- `\label{thm:lcglie-hs-nuclear-polarization}`:
  `ContinuousLinearMap.nuclearENorm_adjoint_comp_le`,
  `ContinuousLinearMap.IsHilbertSchmidt.nuclearENorm_adjoint_comp_le_ofReal`,
  `ContinuousLinearMap.IsHilbertSchmidt.nuclearENorm_adjoint_comp_lt_top`,
  `ContinuousLinearMap.IsHilbertSchmidt.summable_norm_inner_apply`,
  `ContinuousLinearMap.IsHilbertSchmidt.summable_inner_apply`,
  `ContinuousLinearMap.four_mul_tsum_inner_apply`,
  `ContinuousLinearMap.hilbertSchmidtInner_eq_tsum`,
  `ContinuousLinearMap.four_mul_hilbertSchmidtInner`,
  `ContinuousLinearMap.IsHilbertSchmidt.hasSummableDiagonalTrace_adjoint_comp`,
  `ContinuousLinearMap.tsum_inner_adjoint_comp_eq_hilbertSchmidtInner`,
  `ContinuousLinearMap.operatorTrace_adjoint_comp`,
  `ContinuousLinearMap.operatorTrace_sum_adjoint_comp` (part (i))
-/

@[expose] public section

open Filter
open scoped InnerProductSpace ENNReal lp Topology

namespace ContinuousLinearMap

/-! ### Hilbert–Schmidt operator predicate -/

section IsHilbertSchmidt

variable {𝕜 E F G ι α : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- A bounded linear operator $T : E \to_L F$ from a complete Hilbert space $E$ into an inner
product space $F$ is **Hilbert–Schmidt** if its Hilbert–Schmidt energy in the canonical Hilbert
basis of $E$ is finite. When $F$ is complete, this holds in every Hilbert basis of $E$. -/
def IsHilbertSchmidt (T : E →L[𝕜] F) : Prop :=
  T.hilbertSchmidtEnergy (exists_hilbertBasis 𝕜 E).choose_spec.choose ≠ ∞

/-- Definitional characterization of `ContinuousLinearMap.IsHilbertSchmidt`. -/
theorem isHilbertSchmidt_def (T : E →L[𝕜] F) :
    T.IsHilbertSchmidt =
      (T.hilbertSchmidtEnergy (exists_hilbertBasis 𝕜 E).choose_spec.choose ≠ ∞) :=
  rfl

@[simp, grind =]
theorem isHilbertSchmidt_iff (T : E →L[𝕜] F) :
    T.IsHilbertSchmidt ↔
      T.hilbertSchmidtEnergy (exists_hilbertBasis 𝕜 E).choose_spec.choose ≠ ∞ :=
  Iff.rfl

@[simp high]
theorem isHilbertSchmidt_zero : (0 : E →L[𝕜] F).IsHilbertSchmidt := by
  simp

/-- Scalar multiples of a Hilbert–Schmidt operator are Hilbert–Schmidt. -/
theorem IsHilbertSchmidt.smul {T : E →L[𝕜] F} (hT : T.IsHilbertSchmidt) (c : 𝕜) :
    (c • T).IsHilbertSchmidt := by
  rw [isHilbertSchmidt_iff, hilbertSchmidtEnergy_smul]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) hT

/-- The negation of a Hilbert–Schmidt operator is Hilbert–Schmidt. -/
theorem IsHilbertSchmidt.neg {T : E →L[𝕜] F} (hT : T.IsHilbertSchmidt) :
    (-T).IsHilbertSchmidt := by
  simpa using hT.smul (-1 : 𝕜)

/-- The sum of two Hilbert–Schmidt operators is Hilbert–Schmidt, by Minkowski's inequality for
the Hilbert–Schmidt energy. -/
theorem IsHilbertSchmidt.add {S T : E →L[𝕜] F} (hS : S.IsHilbertSchmidt)
    (hT : T.IsHilbertSchmidt) : (S + T).IsHilbertSchmidt := by
  let b₀ := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  have hS' : S.hilbertSchmidtEnergy b₀ ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hS
  have hT' : T.hilbertSchmidtEnergy b₀ ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hT
  have hlt : (S + T).hilbertSchmidtEnergy b₀ ^ (1 / 2 : ℝ) < ∞ :=
    (rpow_hilbertSchmidtEnergy_add_le S T b₀).trans_lt
      (ENNReal.add_lt_top.2 ⟨hS'.lt_top, hT'.lt_top⟩)
  rw [isHilbertSchmidt_iff]
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
  exact lt_irrefl ∞ hlt

/-- The difference of two Hilbert–Schmidt operators is Hilbert–Schmidt. -/
theorem IsHilbertSchmidt.sub {S T : E →L[𝕜] F} (hS : S.IsHilbertSchmidt)
    (hT : T.IsHilbertSchmidt) : (S - T).IsHilbertSchmidt :=
  sub_eq_add_neg S T ▸ hS.add hT.neg

/-- A finite sum of Hilbert–Schmidt operators is Hilbert–Schmidt. -/
theorem IsHilbertSchmidt.finset_sum {s : Finset α} {f : α → E →L[𝕜] F}
    (hf : ∀ a ∈ s, (f a).IsHilbertSchmidt) : (∑ a ∈ s, f a).IsHilbertSchmidt := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Left composition with any bounded operator preserves the Hilbert–Schmidt property. -/
theorem IsHilbertSchmidt.comp_left (A : F →L[𝕜] G) {T : E →L[𝕜] F}
    (hT : T.IsHilbertSchmidt) : (A ∘L T).IsHilbertSchmidt := by
  let b₀ := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  rw [isHilbertSchmidt_iff]
  refine ne_top_of_le_ne_top ?_ (hilbertSchmidtEnergy_comp_le_left A T b₀)
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) hT

/-- Every bounded operator out of a finite-dimensional Hilbert space is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_of_finiteDimensional [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F) :
    T.IsHilbertSchmidt := by
  let b₀ := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  have : Finite (exists_hilbertBasis 𝕜 E).choose := b₀.orthonormal.linearIndependent.finite
  cases nonempty_fintype (exists_hilbertBasis 𝕜 E).choose
  rw [isHilbertSchmidt_iff, hilbertSchmidtEnergy_def, tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.pow_ne_top eNorm_ne_top

/-- $T$ is Hilbert–Schmidt if and only if its Hilbert–Schmidt energy in any Hilbert basis $b$ of
$E$ is finite. -/
theorem isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) : T.IsHilbertSchmidt ↔ T.hilbertSchmidtEnergy b ≠ ∞ := by
  rw [isHilbertSchmidt_iff, T.hilbertSchmidtEnergy_indep _ b]

/-- A Hilbert–Schmidt operator has finite Hilbert–Schmidt energy in every Hilbert basis of the
source. -/
theorem IsHilbertSchmidt.hilbertSchmidtEnergy_ne_top {T : E →L[𝕜] F} (hT : T.IsHilbertSchmidt)
    (b : HilbertBasis ι 𝕜 E) : T.hilbertSchmidtEnergy b ≠ ∞ :=
  (T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).mp hT

/-- For a Hilbert–Schmidt operator, the squared column norms $i \mapsto \|T(b_i)\|^2$ are summable
in every Hilbert basis $b$ of the source. -/
theorem IsHilbertSchmidt.summable_norm_sq_apply {T : E →L[𝕜] F} (hT : T.IsHilbertSchmidt)
    (b : HilbertBasis ι 𝕜 E) : Summable fun i ↦ ‖T (b i)‖ ^ 2 :=
  (T.hilbertSchmidtEnergy_ne_top_iff_summable b).mp (hT.hilbertSchmidtEnergy_ne_top b)

/-- For a Hilbert–Schmidt operator, the column family $i \mapsto T(b_i)$ belongs to
$\ell^2(\iota, F)$ in every Hilbert basis $b$ of the source. -/
theorem IsHilbertSchmidt.memℓp_apply {T : E →L[𝕜] F} (hT : T.IsHilbertSchmidt)
    (b : HilbertBasis ι 𝕜 E) : Memℓp (fun i ↦ T (b i)) 2 :=
  (T.hilbertSchmidtEnergy_ne_top_iff_memℓp b).mp (hT.hilbertSchmidtEnergy_ne_top b)

/-- For a Hilbert–Schmidt operator, the sum of squared column norms in any Hilbert basis $b$
equals $\|T\|_{\mathrm{HS}}^2$. -/
theorem IsHilbertSchmidt.tsum_norm_sq_apply {T : E →L[𝕜] F} (hT : T.IsHilbertSchmidt)
    (b : HilbertBasis ι 𝕜 E) : (∑' i, ‖T (b i)‖ ^ 2) = T.hilbertSchmidtNorm ^ 2 := by
  rw [T.sq_hilbertSchmidtNorm b]
  have henergy : T.hilbertSchmidtEnergy b = ENNReal.ofReal (∑' i, ‖T (b i)‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hT.summable_norm_sq_apply b),
      hilbertSchmidtEnergy_def]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [henergy, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)]

section CompleteTarget

variable [CompleteSpace F]

/-- The adjoint of a Hilbert–Schmidt operator between complete Hilbert spaces is
Hilbert–Schmidt. -/
protected theorem IsHilbertSchmidt.adjoint {T : E →L[𝕜] F} (hT : T.IsHilbertSchmidt) :
    (ContinuousLinearMap.adjoint T).IsHilbertSchmidt := by
  rw [isHilbertSchmidt_iff,
    hilbertSchmidtEnergy_adjoint T (exists_hilbertBasis 𝕜 E).choose_spec.choose
      (exists_hilbertBasis 𝕜 F).choose_spec.choose]
  exact hT

/-- Taking the Hilbert-space adjoint preserves the Hilbert–Schmidt predicate in both
directions. -/
theorem isHilbertSchmidt_adjoint_iff (T : E →L[𝕜] F) :
    (ContinuousLinearMap.adjoint T).IsHilbertSchmidt ↔ T.IsHilbertSchmidt :=
  ⟨fun h ↦ by simpa using h.adjoint, IsHilbertSchmidt.adjoint⟩

/-- Right composition with any bounded operator preserves the Hilbert–Schmidt property when
target spaces are complete. -/
theorem IsHilbertSchmidt.comp_right [CompleteSpace G] {T : F →L[𝕜] G} (hT : T.IsHilbertSchmidt)
    (B : E →L[𝕜] F) : (T ∘L B).IsHilbertSchmidt := by
  rw [← isHilbertSchmidt_adjoint_iff, adjoint_comp]
  exact hT.adjoint.comp_left (ContinuousLinearMap.adjoint B)

end CompleteTarget

end IsHilbertSchmidt

section ScalarAndWitnesses

private noncomputable def unitHilbertBasisComplex : HilbertBasis Unit ℂ ℂ :=
  HilbertBasis.mk (v := fun _ : Unit ↦ (1 : ℂ))
    (orthonormal_iff_ite.mpr fun i j ↦ by simp [Subsingleton.elim i j])
    (fun z _ ↦ Submodule.le_topologicalClosure _
      (Submodule.mem_span_range_iff_exists_fun _ |>.mpr ⟨fun _ ↦ z, by simp⟩))

private lemma unitHilbertBasisComplex_apply (u : Unit) :
    unitHilbertBasisComplex u = (1 : ℂ) := by
  simp [unitHilbertBasisComplex]

/-- Every continuous $\mathbb{C}$-linear endomorphism of $\mathbb{C}$ is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_complex (T : ℂ →L[ℂ] ℂ) : T.IsHilbertSchmidt :=
  isHilbertSchmidt_of_finiteDimensional T

/-- On $\mathbb{C}$, the Hilbert–Schmidt norm of $T : \mathbb{C} \to_L \mathbb{C}$ equals
$\|T(1)\|$. -/
theorem hilbertSchmidtNorm_complex_eq_norm_apply_one (T : ℂ →L[ℂ] ℂ) :
    T.hilbertSchmidtNorm = ‖T 1‖ := by
  rw [T.hilbertSchmidtNorm_eq_sqrt unitHilbertBasisComplex, hilbertSchmidtEnergy_def, tsum_fintype]
  simp [unitHilbertBasisComplex_apply, ENNReal.toReal_pow, Real.sqrt_sq (norm_nonneg _)]

/-- Nontrivial positive witness: the identity operator on $\mathbb{C}$ is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_id_complex : (ContinuousLinearMap.id ℂ ℂ).IsHilbertSchmidt :=
  isHilbertSchmidt_complex _

/-- Nontrivial negative witness: the identity operator on the infinite-dimensional separable
Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$ is not Hilbert–Schmidt. -/
theorem not_isHilbertSchmidt_id_lp_nat :
    ¬ (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).IsHilbertSchmidt := by
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := default
  rw [isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b, hilbertSchmidtEnergy_def, not_not]
  have hterm (n : ℕ) :
      ‖(ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (b n)‖ₑ ^ 2 = 1 := by
    simp [← ofReal_norm, b.orthonormal.1 n]
  simp_rw [hterm]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

end ScalarAndWitnesses

/-! ### Hilbert–Schmidt inner product and complex polarization -/

section EnergyHelpers

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private lemma summable_norm_mul_norm_of_energy_ne_top {S T : E →L[𝕜] F}
    {b : HilbertBasis ι 𝕜 E} (hS : S.hilbertSchmidtEnergy b ≠ ∞)
    (hT : T.hilbertSchmidtEnergy b ≠ ∞) :
    Summable fun i ↦ ‖S (b i)‖ * ‖T (b i)‖ := by
  let fS : ℓ²(ι, F) := ⟨fun i ↦ S (b i), (S.hilbertSchmidtEnergy_ne_top_iff_memℓp b).mp hS⟩
  let fT : ℓ²(ι, F) := ⟨fun i ↦ T (b i), (T.hilbertSchmidtEnergy_ne_top_iff_memℓp b).mp hT⟩
  simpa [fS, fT] using lp.summable_mul (p := 2) (q := 2)
    (by simpa using Real.HolderConjugate.two_two) (lp.toNorm fS) (lp.toNorm fT)

private lemma tsum_norm_mul_norm_le_of_energy_ne_top {S T : E →L[𝕜] F}
    {b : HilbertBasis ι 𝕜 E} (hS : S.hilbertSchmidtEnergy b ≠ ∞)
    (hT : T.hilbertSchmidtEnergy b ≠ ∞) :
    (∑' i, ‖S (b i)‖ * ‖T (b i)‖) ≤
      √(S.hilbertSchmidtEnergy b).toReal * √(T.hilbertSchmidtEnergy b).toReal := by
  let fS : ℓ²(ι, F) := ⟨fun i ↦ S (b i), (S.hilbertSchmidtEnergy_ne_top_iff_memℓp b).mp hS⟩
  let fT : ℓ²(ι, F) := ⟨fun i ↦ T (b i), (T.hilbertSchmidtEnergy_ne_top_iff_memℓp b).mp hT⟩
  have hnorm (U : E →L[𝕜] F) (hU : U.hilbertSchmidtEnergy b ≠ ∞)
      (fU : ℓ²(ι, F)) (hfU : ∀ i, fU i = U (b i)) :
      ‖fU‖ = √(U.hilbertSchmidtEnergy b).toReal := by
    have hsq : ‖fU‖ ^ 2 = (U.hilbertSchmidtEnergy b).toReal := by
      have hs := lp.hasSum_norm (p := 2) (by norm_num) fU
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, hfU] at hs
      have henergy : U.hilbertSchmidtEnergy b = ENNReal.ofReal (‖fU‖ ^ 2) := by
        rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs.summable,
          hilbertSchmidtEnergy_def]
        simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [henergy, ENNReal.toReal_ofReal (by positivity)]
    rw [← hsq, Real.sqrt_sq (norm_nonneg fU)]
  have hle : (∑' i, ‖fS i‖ * ‖fT i‖) ≤ ‖fS‖ * ‖fT‖ := by
    simpa [lp.norm_toNorm] using lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
      (by simpa using Real.HolderConjugate.two_two) (lp.toNorm fS) (lp.toNorm fT)
  rwa [hnorm S hS fS (fun _ ↦ rfl), hnorm T hT fT (fun _ ↦ rfl)] at hle

private lemma summable_norm_inner_of_energy_ne_top {S T : E →L[𝕜] F}
    {b : HilbertBasis ι 𝕜 E} (hS : S.hilbertSchmidtEnergy b ≠ ∞)
    (hT : T.hilbertSchmidtEnergy b ≠ ∞) :
    Summable fun i ↦ ‖⟪S (b i), T (b i)⟫_𝕜‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ norm_inner_le_norm (S (b i)) (T (b i)))
    (summable_norm_mul_norm_of_energy_ne_top hS hT)

private lemma summable_inner_of_energy_ne_top {S T : E →L[𝕜] F} {b : HilbertBasis ι 𝕜 E}
    (hS : S.hilbertSchmidtEnergy b ≠ ∞) (hT : T.hilbertSchmidtEnergy b ≠ ∞) :
    Summable fun i ↦ ⟪S (b i), T (b i)⟫_𝕜 :=
  .of_norm (summable_norm_inner_of_energy_ne_top hS hT)

private lemma hasSum_ofReal_norm_sq_of_energy_ne_top {U : E →L[𝕜] F}
    {b : HilbertBasis ι 𝕜 E} (hU : U.hilbertSchmidtEnergy b ≠ ∞) :
    HasSum (fun i ↦ (‖U (b i)‖ : 𝕜) ^ 2)
      ((√(U.hilbertSchmidtEnergy b).toReal : 𝕜) ^ 2) := by
  have hs : Summable fun i ↦ ‖U (b i)‖ ^ 2 :=
    (U.hilbertSchmidtEnergy_ne_top_iff_summable b).mp hU
  have henergy : U.hilbertSchmidtEnergy b = ENNReal.ofReal (∑' i, ‖U (b i)‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs, hilbertSchmidtEnergy_def]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have htsum : (∑' i, ‖U (b i)‖ ^ 2) = (√(U.hilbertSchmidtEnergy b).toReal) ^ 2 := by
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, henergy,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)]
  have hr : HasSum (fun i ↦ ‖U (b i)‖ ^ 2) ((√(U.hilbertSchmidtEnergy b).toReal) ^ 2) :=
    htsum ▸ hs.hasSum
  simpa only [RCLike.ofRealCLM_apply, RCLike.ofReal_pow] using
    (RCLike.ofRealCLM (K := 𝕜)).hasSum hr

end EnergyHelpers

end ContinuousLinearMap

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section HilbertSchmidtInner

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The **Hilbert–Schmidt inner product** $\langle S, T \rangle_{\mathrm{HS}}$ of bounded
operators $S, T : E \to_L F$, evaluated in the canonical Hilbert basis of $E$. For
Hilbert–Schmidt operators into a complete Hilbert space $F$, it is absolutely summable and
independent of the Hilbert basis, conjugate-linear in $S$, and linear in $T$. -/
noncomputable def hilbertSchmidtInner (S T : E →L[𝕜] F) : 𝕜 :=
  ∑' i, ⟪S ((exists_hilbertBasis 𝕜 E).choose_spec.choose i),
    T ((exists_hilbertBasis 𝕜 E).choose_spec.choose i)⟫_𝕜

/-- Definitional formula for `PaperLib.ContinuousLinearMap.hilbertSchmidtInner`. -/
theorem hilbertSchmidtInner_def (S T : E →L[𝕜] F) :
    hilbertSchmidtInner S T =
      ∑' i, ⟪S ((exists_hilbertBasis 𝕜 E).choose_spec.choose i),
        T ((exists_hilbertBasis 𝕜 E).choose_spec.choose i)⟫_𝕜 :=
  rfl

@[simp]
theorem hilbertSchmidtInner_zero_left (T : E →L[𝕜] F) :
    hilbertSchmidtInner (0 : E →L[𝕜] F) T = 0 := by
  simp [hilbertSchmidtInner_def]

@[simp]
theorem hilbertSchmidtInner_zero_right (S : E →L[𝕜] F) :
    hilbertSchmidtInner S 0 = 0 := by
  simp [hilbertSchmidtInner_def]

@[simp]
theorem hilbertSchmidtInner_smul_left (c : 𝕜) (S T : E →L[𝕜] F) :
    hilbertSchmidtInner (c • S) T = starRingEnd 𝕜 c * hilbertSchmidtInner S T := by
  simp_rw [hilbertSchmidtInner_def, smul_apply, inner_smul_left, tsum_mul_left]

@[simp]
theorem hilbertSchmidtInner_smul_right (c : 𝕜) (S T : E →L[𝕜] F) :
    hilbertSchmidtInner S (c • T) = c * hilbertSchmidtInner S T := by
  simp_rw [hilbertSchmidtInner_def, smul_apply, inner_smul_right, tsum_mul_left]

/-- Additivity of the Hilbert–Schmidt inner product in its first argument. -/
theorem hilbertSchmidtInner_add_left {S₁ S₂ T : E →L[𝕜] F}
    (hS₁ : S₁.IsHilbertSchmidt) (hS₂ : S₂.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    hilbertSchmidtInner (S₁ + S₂) T =
      hilbertSchmidtInner S₁ T + hilbertSchmidtInner S₂ T := by
  rw [hilbertSchmidtInner_def, hilbertSchmidtInner_def, hilbertSchmidtInner_def]
  simp_rw [add_apply, inner_add_left]
  exact (summable_inner_of_energy_ne_top hS₁ hT).tsum_add
    (summable_inner_of_energy_ne_top hS₂ hT)

/-- Additivity of the Hilbert–Schmidt inner product in its second argument. -/
theorem hilbertSchmidtInner_add_right {S T₁ T₂ : E →L[𝕜] F}
    (hS : S.IsHilbertSchmidt) (hT₁ : T₁.IsHilbertSchmidt) (hT₂ : T₂.IsHilbertSchmidt) :
    hilbertSchmidtInner S (T₁ + T₂) =
      hilbertSchmidtInner S T₁ + hilbertSchmidtInner S T₂ := by
  rw [hilbertSchmidtInner_def, hilbertSchmidtInner_def, hilbertSchmidtInner_def]
  simp_rw [add_apply, inner_add_right]
  exact (summable_inner_of_energy_ne_top hS hT₁).tsum_add
    (summable_inner_of_energy_ne_top hS hT₂)

/-- The diagonal Hilbert–Schmidt inner product $\langle S, S \rangle_{\mathrm{HS}}$ equals the
squared Hilbert–Schmidt norm $\|S\|_{\mathrm{HS}}^2$ coerced to $\mathbb{k}$. -/
theorem hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm (S : E →L[𝕜] F) :
    hilbertSchmidtInner S S = (S.hilbertSchmidtNorm : 𝕜) ^ 2 := by
  let b₀ := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  rw [hilbertSchmidtInner_def, S.hilbertSchmidtNorm_eq_sqrt b₀]
  simp_rw [inner_self_eq_norm_sq_to_K]
  by_cases hS : S.hilbertSchmidtEnergy b₀ = ∞
  · have hns : ¬ Summable fun i ↦ ‖S (b₀ i)‖ ^ 2 := by
      rwa [← S.hilbertSchmidtEnergy_ne_top_iff_summable b₀, not_not]
    have hnsK : ¬ Summable fun i ↦ (‖S (b₀ i)‖ : 𝕜) ^ 2 := by
      simpa only [← RCLike.ofReal_pow, RCLike.summable_ofReal] using hns
    rw [tsum_eq_zero_of_not_summable hnsK, hS]
    simp
  · exact (hasSum_ofReal_norm_sq_of_energy_ne_top hS).tsum_eq

end HilbertSchmidtInner

end PaperLib.ContinuousLinearMap

namespace ContinuousLinearMap

open PaperLib.ContinuousLinearMap

section HilbertSchmidtInner

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Conjugate symmetry of the Hilbert–Schmidt inner product. -/
theorem hilbertSchmidtInner_conj_symm (S T : E →L[𝕜] F) :
    starRingEnd 𝕜 (hilbertSchmidtInner T S) = hilbertSchmidtInner S T := by
  rw [hilbertSchmidtInner_def, hilbertSchmidtInner_def, ← RCLike.star_def, tsum_star]
  simp_rw [RCLike.star_def, inner_conj_symm]

@[simp]
theorem hilbertSchmidtInner_neg_left (S T : E →L[𝕜] F) :
    hilbertSchmidtInner (-S) T = -hilbertSchmidtInner S T := by
  simpa using hilbertSchmidtInner_smul_left (-1 : 𝕜) S T

@[simp]
theorem hilbertSchmidtInner_neg_right (S T : E →L[𝕜] F) :
    hilbertSchmidtInner S (-T) = -hilbertSchmidtInner S T := by
  simpa using hilbertSchmidtInner_smul_right (-1 : 𝕜) S T

/-- Subtraction in the first argument of the Hilbert–Schmidt inner product. -/
theorem hilbertSchmidtInner_sub_left {S₁ S₂ T : E →L[𝕜] F}
    (hS₁ : S₁.IsHilbertSchmidt) (hS₂ : S₂.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    hilbertSchmidtInner (S₁ - S₂) T =
      hilbertSchmidtInner S₁ T - hilbertSchmidtInner S₂ T := by
  rw [sub_eq_add_neg, hilbertSchmidtInner_add_left hS₁ hS₂.neg hT, hilbertSchmidtInner_neg_left,
    sub_eq_add_neg]

/-- Subtraction in the second argument of the Hilbert–Schmidt inner product. -/
theorem hilbertSchmidtInner_sub_right {S T₁ T₂ : E →L[𝕜] F}
    (hS : S.IsHilbertSchmidt) (hT₁ : T₁.IsHilbertSchmidt) (hT₂ : T₂.IsHilbertSchmidt) :
    hilbertSchmidtInner S (T₁ - T₂) =
      hilbertSchmidtInner S T₁ - hilbertSchmidtInner S T₂ := by
  rw [sub_eq_add_neg, hilbertSchmidtInner_add_right hS hT₁ hT₂.neg,
    hilbertSchmidtInner_neg_right, sub_eq_add_neg]

/-- Absolute summability of the column inner products $i \mapsto \|\langle S b_i, T b_i \rangle\|$
in every Hilbert basis $b$ of $E$ when $S$ and $T$ are Hilbert–Schmidt. -/
theorem IsHilbertSchmidt.summable_norm_inner_apply {S T : E →L[𝕜] F}
    (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) (b : HilbertBasis ι 𝕜 E) :
    Summable fun i ↦ ‖⟪S (b i), T (b i)⟫_𝕜‖ :=
  summable_norm_inner_of_energy_ne_top (hS.hilbertSchmidtEnergy_ne_top b)
    (hT.hilbertSchmidtEnergy_ne_top b)

/-- Cauchy–Schwarz bound for the absolute column inner product sum in any Hilbert basis $b$. -/
theorem IsHilbertSchmidt.tsum_norm_inner_apply_le {S T : E →L[𝕜] F}
    (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) (b : HilbertBasis ι 𝕜 E) :
    (∑' i, ‖⟪S (b i), T (b i)⟫_𝕜‖) ≤
      S.hilbertSchmidtNorm * T.hilbertSchmidtNorm := by
  have hS_ne := hS.hilbertSchmidtEnergy_ne_top b
  have hT_ne := hT.hilbertSchmidtEnergy_ne_top b
  rw [S.hilbertSchmidtNorm_eq_sqrt b, T.hilbertSchmidtNorm_eq_sqrt b]
  refine ((summable_norm_inner_of_energy_ne_top hS_ne hT_ne).tsum_le_tsum
    (fun i ↦ norm_inner_le_norm (S (b i)) (T (b i)))
    (summable_norm_mul_norm_of_energy_ne_top hS_ne hT_ne)).trans ?_
  exact tsum_norm_mul_norm_le_of_energy_ne_top hS_ne hT_ne

/-- **Cauchy–Schwarz inequality for the Hilbert–Schmidt inner product.** For Hilbert–Schmidt
operators $S, T : E \to_L F$, $|\langle S, T \rangle_{\mathrm{HS}}| \le
\|S\|_{\mathrm{HS}}\,\|T\|_{\mathrm{HS}}$. -/
theorem norm_hilbertSchmidtInner_le {S T : E →L[𝕜] F}
    (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    ‖hilbertSchmidtInner S T‖ ≤ S.hilbertSchmidtNorm * T.hilbertSchmidtNorm := by
  let b₀ := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  rw [hilbertSchmidtInner_def]
  exact (norm_tsum_le_tsum_norm (hS.summable_norm_inner_apply hT b₀)).trans
    (hS.tsum_norm_inner_apply_le hT b₀)

/-- Unconditional summability of the column inner products $i \mapsto \langle S b_i, T b_i \rangle$
in every Hilbert basis $b$ of $E$ when $S$ and $T$ are Hilbert–Schmidt. -/
theorem IsHilbertSchmidt.summable_inner_apply {S T : E →L[𝕜] F}
    (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) (b : HilbertBasis ι 𝕜 E) :
    Summable fun i ↦ ⟪S (b i), T (b i)⟫_𝕜 :=
  .of_norm (hS.summable_norm_inner_apply hT b)

private lemma hasSum_ofReal_norm_sq_apply {U : E →L[𝕜] F} (hU : U.IsHilbertSchmidt)
    (b : HilbertBasis ι 𝕜 E) :
    HasSum (fun i ↦ (‖U (b i)‖ : 𝕜) ^ 2) ((U.hilbertSchmidtNorm : 𝕜) ^ 2) := by
  rw [U.hilbertSchmidtNorm_eq_sqrt b]
  exact hasSum_ofReal_norm_sq_of_energy_ne_top (hU.hilbertSchmidtEnergy_ne_top b)

private lemma tsum_inner_apply_eq_polarized {S T : E →L[𝕜] F}
    (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) (b : HilbertBasis ι 𝕜 E) :
    (∑' i, ⟪S (b i), T (b i)⟫_𝕜) =
      (((S + T).hilbertSchmidtNorm : 𝕜) ^ 2 - ((S - T).hilbertSchmidtNorm : 𝕜) ^ 2 +
        (((S - (RCLike.I : 𝕜) • T).hilbertSchmidtNorm : 𝕜) ^ 2 -
          ((S + (RCLike.I : 𝕜) • T).hilbertSchmidtNorm : 𝕜) ^ 2) * RCLike.I) / 4 := by
  have ha := hasSum_ofReal_norm_sq_apply (hS.add hT) b
  have hb := hasSum_ofReal_norm_sq_apply (hS.sub hT) b
  have hc := hasSum_ofReal_norm_sq_apply (hS.sub (hT.smul (RCLike.I : 𝕜))) b
  have hd := hasSum_ofReal_norm_sq_apply (hS.add (hT.smul (RCLike.I : 𝕜))) b
  have hcomb := (((ha.sub hb).add ((hc.sub hd).mul_right RCLike.I)).div_const 4)
  refine ( ?_ : HasSum (fun i ↦ ⟪S (b i), T (b i)⟫_𝕜) _ ).tsum_eq
  refine hcomb.congr_fun fun i ↦ ?_
  simpa only [add_apply, sub_apply, smul_apply] using
    inner_eq_sum_norm_sq_div_four (𝕜 := 𝕜) (S (b i)) (T (b i))

/-- **Basis independence of the Hilbert–Schmidt inner product.** For Hilbert–Schmidt operators
$S, T : E \to_L F$, $\langle S, T \rangle_{\mathrm{HS}}$ agrees with
$\sum_i \langle S b_i, T b_i \rangle$ in every Hilbert basis $b$ of $E$. -/
theorem hilbertSchmidtInner_eq_tsum {S T : E →L[𝕜] F}
    (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) (b : HilbertBasis ι 𝕜 E) :
    hilbertSchmidtInner S T = ∑' i, ⟪S (b i), T (b i)⟫_𝕜 := by
  rw [hilbertSchmidtInner_def,
    tsum_inner_apply_eq_polarized hS hT (exists_hilbertBasis 𝕜 E).choose_spec.choose,
    tsum_inner_apply_eq_polarized hS hT b]

end HilbertSchmidtInner

section ComplexPolarization

variable {E F ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

omit [CompleteSpace E] in
private lemma four_mul_inner_complex (x y : F) :
    4 * ⟪x, y⟫_ℂ =
      (‖y + x‖ : ℂ) ^ 2 - (‖y - x‖ : ℂ) ^ 2 -
        Complex.I * (‖y - Complex.I • x‖ : ℂ) ^ 2 +
        Complex.I * (‖y + Complex.I • x‖ : ℂ) ^ 2 := by
  have h3 : ‖y - Complex.I • x‖ = ‖x + Complex.I • y‖ := by
    have heq : y - Complex.I • x = (-Complex.I) • (x + Complex.I • y) := by
      rw [smul_add, neg_smul, neg_smul, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg,
        add_comm, sub_eq_add_neg]
    rw [heq, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have h4 : ‖y + Complex.I • x‖ = ‖x - Complex.I • y‖ := by
    have heq : y + Complex.I • x = Complex.I • (x - Complex.I • y) := by
      rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
    rw [heq, norm_smul, Complex.norm_I, one_mul]
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) x y]
  simp only [RCLike.I_to_complex, add_comm x y, norm_sub_rev x y, ← h3, ← h4]
  calc 4 * (((‖y + x‖ : ℂ) ^ 2 - (‖y - x‖ : ℂ) ^ 2 +
          ((‖y + Complex.I • x‖ : ℂ) ^ 2 -
            (‖y - Complex.I • x‖ : ℂ) ^ 2) * Complex.I) / 4)
      = (‖y + x‖ : ℂ) ^ 2 - (‖y - x‖ : ℂ) ^ 2 -
          Complex.I * (‖y - Complex.I • x‖ : ℂ) ^ 2 +
          Complex.I * (‖y + Complex.I • x‖ : ℂ) ^ 2 := by ring

/-- **Complex polarization for Hilbert–Schmidt column sums.** Over $\mathbb{C}$, for
Hilbert–Schmidt operators $S, T : E \to_L F$ into a complete Hilbert space $F$ and any Hilbert
basis $b$ of $E$, $4 \sum_i \langle S b_i, T b_i \rangle$ is expressed in terms of the squared
Hilbert–Schmidt norms of $T \pm S$ and $T \pm i S$. -/
theorem four_mul_tsum_inner_apply {S T : E →L[ℂ] F}
    (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) (b : HilbertBasis ι ℂ E) :
    4 * (∑' i, ⟪S (b i), T (b i)⟫_ℂ) =
      ((T + S).hilbertSchmidtNorm : ℂ) ^ 2 - ((T - S).hilbertSchmidtNorm : ℂ) ^ 2 -
        Complex.I * ((T - Complex.I • S).hilbertSchmidtNorm : ℂ) ^ 2 +
        Complex.I * ((T + Complex.I • S).hilbertSchmidtNorm : ℂ) ^ 2 := by
  let hsC (U : E →L[ℂ] F) (hU : U.IsHilbertSchmidt) :
      HasSum (fun i ↦ (‖U (b i)‖ : ℂ) ^ 2) ((U.hilbertSchmidtNorm : ℂ) ^ 2) :=
    hasSum_ofReal_norm_sq_apply hU b
  have ha := hsC _ (hT.add hS)
  have hb := hsC _ (hT.sub hS)
  have hc := hsC _ (hT.sub (hS.smul Complex.I))
  have hd := hsC _ (hT.add (hS.smul Complex.I))
  have hcomb := ((ha.sub hb).sub (hc.mul_left Complex.I)).add (hd.mul_left Complex.I)
  rw [← tsum_mul_left]
  refine ( ?_ : HasSum (fun i ↦ 4 * ⟪S (b i), T (b i)⟫_ℂ) _ ).tsum_eq
  refine hcomb.congr_fun fun i ↦ ?_
  simpa only [add_apply, sub_apply, smul_apply] using four_mul_inner_complex (S (b i)) (T (b i))

/-- **Complex polarization for the Hilbert–Schmidt inner product.** Over $\mathbb{C}$, for
Hilbert–Schmidt operators $S, T : E \to_L F$ into a complete Hilbert space $F$,
$4 \langle S, T \rangle_{\mathrm{HS}}$ equals the complex polarization combination of
$\|T \pm S\|_{\mathrm{HS}}^2$ and $\|T \pm i S\|_{\mathrm{HS}}^2$. -/
theorem four_mul_hilbertSchmidtInner {S T : E →L[ℂ] F}
    (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    4 * hilbertSchmidtInner S T =
      ((T + S).hilbertSchmidtNorm : ℂ) ^ 2 - ((T - S).hilbertSchmidtNorm : ℂ) ^ 2 -
        Complex.I * ((T - Complex.I • S).hilbertSchmidtNorm : ℂ) ^ 2 +
        Complex.I * ((T + Complex.I • S).hilbertSchmidtNorm : ℂ) ^ 2 := by
  rw [hilbertSchmidtInner_def]
  exact four_mul_tsum_inner_apply hS hT (exists_hilbertBasis ℂ E).choose_spec.choose

omit [CompleteSpace E] in
/-- On $\mathbb{C}$, the Hilbert–Schmidt inner product of $S, T : \mathbb{C} \to_L \mathbb{C}$
equals $\langle S(1), T(1) \rangle$. -/
theorem hilbertSchmidtInner_complex_eq (S T : ℂ →L[ℂ] ℂ) :
    hilbertSchmidtInner S T = ⟪S 1, T 1⟫_ℂ := by
  rw [hilbertSchmidtInner_eq_tsum (isHilbertSchmidt_complex S) (isHilbertSchmidt_complex T)
    unitHilbertBasisComplex, tsum_fintype]
  simp [unitHilbertBasisComplex_apply]

end ComplexPolarization

/-! ### Diagonal operator trace and Cauchy–Schwarz nuclearity of $S^\dagger T$ -/

section DiagonalTrace

variable {𝕜 H ι α : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A bounded endomorphism $A : H \to_L H$ has **summable diagonal trace** relative to a Hilbert
basis $b$ of $H$ if its diagonal matrix coefficients $i \mapsto \langle b_i, A b_i \rangle$ are
unconditionally summable in $\mathbb{k}$. -/
def HasSummableDiagonalTrace (A : H →L[𝕜] H) (b : HilbertBasis ι 𝕜 H) : Prop :=
  Summable fun i : ι ↦ ⟪b i, A (b i)⟫_𝕜

/-- Definitional characterization of `ContinuousLinearMap.HasSummableDiagonalTrace`. -/
theorem hasSummableDiagonalTrace_def (A : H →L[𝕜] H) (b : HilbertBasis ι 𝕜 H) :
    A.HasSummableDiagonalTrace b = Summable fun i : ι ↦ ⟪b i, A (b i)⟫_𝕜 :=
  rfl

@[simp, grind =]
theorem hasSummableDiagonalTrace_iff (A : H →L[𝕜] H) (b : HilbertBasis ι 𝕜 H) :
    A.HasSummableDiagonalTrace b ↔ Summable fun i : ι ↦ ⟪b i, A (b i)⟫_𝕜 :=
  Iff.rfl

@[simp high]
theorem hasSummableDiagonalTrace_zero (b : HilbertBasis ι 𝕜 H) :
    (0 : H →L[𝕜] H).HasSummableDiagonalTrace b := by
  simp

/-- Sums of operators with summable diagonal trace in $b$ have summable diagonal trace in $b$. -/
theorem HasSummableDiagonalTrace.add {A B : H →L[𝕜] H} {b : HilbertBasis ι 𝕜 H}
    (hA : A.HasSummableDiagonalTrace b) (hB : B.HasSummableDiagonalTrace b) :
    (A + B).HasSummableDiagonalTrace b := by
  rw [hasSummableDiagonalTrace_iff]
  simp_rw [add_apply, inner_add_right]
  exact Summable.add hA hB

/-- Scalar multiples of an operator with summable diagonal trace in $b$ have summable diagonal
trace in $b$. -/
theorem HasSummableDiagonalTrace.smul {A : H →L[𝕜] H} {b : HilbertBasis ι 𝕜 H}
    (hA : A.HasSummableDiagonalTrace b) (c : 𝕜) :
    (c • A).HasSummableDiagonalTrace b := by
  rw [hasSummableDiagonalTrace_iff]
  simp_rw [smul_apply, inner_smul_right]
  exact Summable.mul_left c hA

/-- Negation preserves summable diagonal trace in $b$. -/
theorem HasSummableDiagonalTrace.neg {A : H →L[𝕜] H} {b : HilbertBasis ι 𝕜 H}
    (hA : A.HasSummableDiagonalTrace b) : (-A).HasSummableDiagonalTrace b := by
  simpa using hA.smul (-1 : 𝕜)

/-- Subtraction preserves summable diagonal trace in $b$. -/
theorem HasSummableDiagonalTrace.sub {A B : H →L[𝕜] H} {b : HilbertBasis ι 𝕜 H}
    (hA : A.HasSummableDiagonalTrace b) (hB : B.HasSummableDiagonalTrace b) :
    (A - B).HasSummableDiagonalTrace b :=
  sub_eq_add_neg A B ▸ hA.add hB.neg

/-- Finite sums preserve summable diagonal trace in $b$. -/
theorem HasSummableDiagonalTrace.finset_sum {s : Finset α} {f : α → H →L[𝕜] H}
    {b : HilbertBasis ι 𝕜 H} (hf : ∀ a ∈ s, (f a).HasSummableDiagonalTrace b) :
    (∑ a ∈ s, f a).HasSummableDiagonalTrace b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Over any finite index type $\iota$, every operator has summable diagonal trace in $b$. -/
theorem hasSummableDiagonalTrace_of_finite [Finite ι] (A : H →L[𝕜] H)
    (b : HilbertBasis ι 𝕜 H) : A.HasSummableDiagonalTrace b := by
  rw [hasSummableDiagonalTrace_iff]
  exact .of_finite

/-- Over an infinite index type $\iota$, the identity operator does not have summable diagonal
trace in $b$ because every diagonal entry equals $1$. -/
theorem not_hasSummableDiagonalTrace_id_of_infinite [Infinite ι] (b : HilbertBasis ι 𝕜 H) :
    ¬ (ContinuousLinearMap.id 𝕜 H).HasSummableDiagonalTrace b := by
  classical
  rw [hasSummableDiagonalTrace_iff]
  have hdiag :
      (fun i : ι ↦ ⟪b i, (ContinuousLinearMap.id 𝕜 H) (b i)⟫_𝕜) = fun _ ↦ (1 : 𝕜) := by
    ext i
    simpa using orthonormal_iff_ite.mp b.orthonormal i i
  rw [hdiag]
  intro hs
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_cofinite_zero)

/-- Nontrivial positive witness: the identity operator on $\mathbb{C}$ has summable diagonal trace
in every Hilbert basis of $\mathbb{C}$. -/
theorem hasSummableDiagonalTrace_id_complex (b : HilbertBasis ι ℂ ℂ) :
    (ContinuousLinearMap.id ℂ ℂ).HasSummableDiagonalTrace b := by
  have : Finite ι := b.orthonormal.linearIndependent.finite
  exact hasSummableDiagonalTrace_of_finite _ b

/-- Nontrivial negative witness: the identity operator on $\ell^2(\mathbb{N}, \mathbb{C})$ fails
to have summable diagonal trace in any $\mathbb{N}$-indexed Hilbert basis. -/
theorem not_hasSummableDiagonalTrace_id_lp_nat
    (b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :
    ¬ (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).HasSummableDiagonalTrace b :=
  not_hasSummableDiagonalTrace_id_of_infinite b

end DiagonalTrace

section OperatorTrace

variable {𝕜 H α : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The **canonical operator trace** $\mathrm{tr}(A)$ of a bounded endomorphism $A : H \to_L H$,
evaluated in the canonical Hilbert basis of $H$. When $A = S^\dagger T$ for Hilbert–Schmidt
operators $S, T$, this agrees with $\sum_i \langle b_i, A b_i \rangle$ in every Hilbert basis $b$
of $H$ and equals $\langle S, T \rangle_{\mathrm{HS}}$. -/
noncomputable def operatorTrace (A : H →L[𝕜] H) : 𝕜 :=
  ∑' i, ⟪(exists_hilbertBasis 𝕜 H).choose_spec.choose i,
    A ((exists_hilbertBasis 𝕜 H).choose_spec.choose i)⟫_𝕜

/-- Definitional formula for `ContinuousLinearMap.operatorTrace`. -/
theorem operatorTrace_def (A : H →L[𝕜] H) :
    A.operatorTrace =
      ∑' i, ⟪(exists_hilbertBasis 𝕜 H).choose_spec.choose i,
        A ((exists_hilbertBasis 𝕜 H).choose_spec.choose i)⟫_𝕜 :=
  rfl

@[simp]
theorem operatorTrace_zero : (0 : H →L[𝕜] H).operatorTrace = 0 := by
  simp [operatorTrace_def]

@[simp]
theorem operatorTrace_smul (c : 𝕜) (A : H →L[𝕜] H) :
    (c • A).operatorTrace = c * A.operatorTrace := by
  simp_rw [operatorTrace_def, smul_apply, inner_smul_right, tsum_mul_left]

@[simp]
theorem operatorTrace_neg (A : H →L[𝕜] H) : (-A).operatorTrace = -A.operatorTrace := by
  simpa using operatorTrace_smul (-1 : 𝕜) A

/-- Additivity of the canonical operator trace for operators with summable diagonal trace in the
canonical Hilbert basis of $H$. -/
theorem operatorTrace_add {A B : H →L[𝕜] H}
    (hA : A.HasSummableDiagonalTrace (exists_hilbertBasis 𝕜 H).choose_spec.choose)
    (hB : B.HasSummableDiagonalTrace (exists_hilbertBasis 𝕜 H).choose_spec.choose) :
    (A + B).operatorTrace = A.operatorTrace + B.operatorTrace := by
  rw [operatorTrace_def, operatorTrace_def, operatorTrace_def]
  simp_rw [add_apply, inner_add_right]
  exact Summable.tsum_add hA hB

/-- Subtraction of the canonical operator trace for operators with summable diagonal trace in the
canonical Hilbert basis of $H$. -/
theorem operatorTrace_sub {A B : H →L[𝕜] H}
    (hA : A.HasSummableDiagonalTrace (exists_hilbertBasis 𝕜 H).choose_spec.choose)
    (hB : B.HasSummableDiagonalTrace (exists_hilbertBasis 𝕜 H).choose_spec.choose) :
    (A - B).operatorTrace = A.operatorTrace - B.operatorTrace := by
  rw [sub_eq_add_neg, operatorTrace_add hA hB.neg, operatorTrace_neg, sub_eq_add_neg]

/-- Finite-sum linearity of the canonical operator trace for families of operators with summable
diagonal trace in the canonical Hilbert basis of $H$. -/
theorem operatorTrace_finset_sum {s : Finset α} {f : α → H →L[𝕜] H}
    (hf : ∀ a ∈ s,
      (f a).HasSummableDiagonalTrace (exists_hilbertBasis 𝕜 H).choose_spec.choose) :
    (∑ a ∈ s, f a).operatorTrace = ∑ a ∈ s, (f a).operatorTrace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      operatorTrace_add (hf a (Finset.mem_insert_self a s))
        (HasSummableDiagonalTrace.finset_sum fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

end OperatorTrace

section CauchySchwarzNuclearity

variable {𝕜 E F H ι α : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Cauchy–Schwarz nuclearity of $S^\dagger T$ in extended nonnegative reals.** For any bounded
operators $S, T : E \to_L F$ between complete Hilbert spaces and any Hilbert basis $b$ of $E$,
$\|S^\dagger T\|_1 \le E_b(S)^{1/2}\,E_b(T)^{1/2}$ in $[0, \infty]$ (with $0 \cdot \infty = 0$ and
no finiteness assumption). -/
theorem nuclearENorm_adjoint_comp_le (S T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    (ContinuousLinearMap.adjoint S ∘L T).nuclearENorm ≤
      S.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) * T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) := by
  by_cases hS0 : S.hilbertSchmidtEnergy b = 0
  · have hSn : ‖S‖ₑ ^ 2 = 0 :=
      le_antisymm (hS0 ▸ S.enorm_sq_le_hilbertSchmidtEnergy b) bot_le
    have hS_eq : S = 0 := by simpa using hSn
    simp [hS_eq]
  by_cases hT0 : T.hilbertSchmidtEnergy b = 0
  · have hTn : ‖T‖ₑ ^ 2 = 0 :=
      le_antisymm (hT0 ▸ T.enorm_sq_le_hilbertSchmidtEnergy b) bot_le
    have hT_eq : T = 0 := by simpa using hTn
    simp [hT_eq]
  by_cases hStop : S.hilbertSchmidtEnergy b = ∞
  · have hTrpow_ne : T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, hT0]
    rw [hStop, ENNReal.top_rpow_of_pos (by positivity), ENNReal.top_mul hTrpow_ne]
    exact le_top
  by_cases hTtop : T.hilbertSchmidtEnergy b = ∞
  · have hSrpow_ne : S.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, hS0]
    rw [hTtop, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top hSrpow_ne]
    exact le_top
  let c := (exists_hilbertBasis 𝕜 F).choose_spec.choose
  have hSc : (ContinuousLinearMap.adjoint S).hilbertSchmidtEnergy c ≠ ∞ := by
    rwa [hilbertSchmidtEnergy_adjoint S b c]
  have hTc : (ContinuousLinearMap.adjoint T).hilbertSchmidtEnergy c ≠ ∞ := by
    rwa [hilbertSchmidtEnergy_adjoint T b c]
  let fS : ℓ²((exists_hilbertBasis 𝕜 F).choose, E) :=
    ⟨fun j ↦ ContinuousLinearMap.adjoint S (c j),
      ((ContinuousLinearMap.adjoint S).hilbertSchmidtEnergy_ne_top_iff_memℓp c).mp hSc⟩
  let fT : ℓ²((exists_hilbertBasis 𝕜 F).choose, E) :=
    ⟨fun j ↦ ContinuousLinearMap.adjoint T (c j),
      ((ContinuousLinearMap.adjoint T).hilbertSchmidtEnergy_ne_top_iff_memℓp c).mp hTc⟩
  have hfS_norm : ‖fS‖ = S.hilbertSchmidtNorm := by
    rw [← c.hilbertSchmidtNorm_columnOperator fS, c.columnOperator_mk _ _,
      hilbertSchmidtNorm_adjoint]
  have hfT_norm : ‖fT‖ = T.hilbertSchmidtNorm := by
    rw [← c.hilbertSchmidtNorm_columnOperator fT, c.columnOperator_mk _ _,
      hilbertSchmidtNorm_adjoint]
  let R : (exists_hilbertBasis 𝕜 F).choose → E →L[𝕜] E :=
    fun j ↦ (innerSL 𝕜 (ContinuousLinearMap.adjoint T (c j))).smulRight
      (ContinuousLinearMap.adjoint S (c j))
  have hmul_sum : Summable fun j ↦ ‖fT j‖ * ‖fS j‖ := by
    simpa using lp.summable_mul (p := 2) (q := 2)
      (by simpa using Real.HolderConjugate.two_two) (lp.toNorm fT) (lp.toNorm fS)
  have hR_norm : ∀ j, ‖R j‖ = ‖fT j‖ * ‖fS j‖ := by
    intro j
    simp [R, fT, fS, norm_smulRight_apply, innerSL_apply_norm]
  have hR_summable : Summable R := .of_norm (by simpa only [hR_norm] using hmul_sum)
  have hR_hasSum : HasSum R (ContinuousLinearMap.adjoint S ∘L T) := by
    suffices h_eq : (∑' j, R j) = ContinuousLinearMap.adjoint S ∘L T by
      exact h_eq ▸ hR_summable.hasSum
    ext v
    have hv1 : HasSum (fun j ↦ R j v) ((∑' j, R j) v) :=
      hR_summable.hasSum.mapL (ContinuousLinearMap.apply 𝕜 E v)
    have hv2 : HasSum (fun j ↦ R j v) ((ContinuousLinearMap.adjoint S ∘L T) v) := by
      refine ((c.hasSum_repr (T v)).mapL (ContinuousLinearMap.adjoint S)).congr_fun fun j ↦ ?_
      simp [R, c.repr_apply_apply, adjoint_inner_left]
    exact hv1.unique hv2
  have hR_nuclear : ∀ j, (R j).nuclearENorm = ENNReal.ofReal (‖fT j‖ * ‖fS j‖) := by
    intro j
    rw [nuclearENorm_smulRight, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    simp [fT, fS, ← ofReal_norm, innerSL_apply_norm]
  have hmul_le : (∑' j, ‖fT j‖ * ‖fS j‖) ≤ ‖fT‖ * ‖fS‖ := by
    simpa [lp.norm_toNorm] using lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
      (by simpa using Real.HolderConjugate.two_two) (lp.toNorm fT) (lp.toNorm fS)
  have hSrpow_fin : S.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hStop
  have hTrpow_fin : T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hTtop
  calc (ContinuousLinearMap.adjoint S ∘L T).nuclearENorm
      ≤ ∑' j, (R j).nuclearENorm := nuclearENorm_le_tsum_of_hasSum hR_hasSum
    _ = ∑' j, ENNReal.ofReal (‖fT j‖ * ‖fS j‖) := by simp_rw [hR_nuclear]
    _ = ENNReal.ofReal (∑' j, ‖fT j‖ * ‖fS j‖) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hmul_sum).symm
    _ ≤ ENNReal.ofReal (‖fT‖ * ‖fS‖) := ENNReal.ofReal_le_ofReal hmul_le
    _ = ENNReal.ofReal (S.hilbertSchmidtNorm * T.hilbertSchmidtNorm) := by
        rw [hfT_norm, hfS_norm, mul_comm]
    _ = S.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) * T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) := by
        rw [S.hilbertSchmidtNorm_eq_toReal_rpow b, T.hilbertSchmidtNorm_eq_toReal_rpow b,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hSrpow_fin,
          ENNReal.ofReal_toReal hTrpow_fin]

/-- For Hilbert–Schmidt operators $S, T : E \to_L F$ between complete Hilbert spaces, the
nuclear gauge of $S^\dagger T$ is bounded by $\|S\|_{\mathrm{HS}}\,\|T\|_{\mathrm{HS}}$. -/
theorem IsHilbertSchmidt.nuclearENorm_adjoint_comp_le_ofReal {S T : E →L[𝕜] F}
    (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    (ContinuousLinearMap.adjoint S ∘L T).nuclearENorm ≤
      ENNReal.ofReal (S.hilbertSchmidtNorm * T.hilbertSchmidtNorm) := by
  let b₀ := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  have hSrpow_fin : S.hilbertSchmidtEnergy b₀ ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hS
  have hTrpow_fin : T.hilbertSchmidtEnergy b₀ ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hT
  refine (nuclearENorm_adjoint_comp_le S T b₀).trans_eq ?_
  rw [S.hilbertSchmidtNorm_eq_toReal_rpow b₀, T.hilbertSchmidtNorm_eq_toReal_rpow b₀,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hSrpow_fin,
    ENNReal.ofReal_toReal hTrpow_fin]

/-- The product $S^\dagger T$ of Hilbert–Schmidt operators $S, T : E \to_L F$ between complete
Hilbert spaces has finite nuclear gauge. -/
theorem IsHilbertSchmidt.nuclearENorm_adjoint_comp_lt_top {S T : E →L[𝕜] F}
    (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    (ContinuousLinearMap.adjoint S ∘L T).nuclearENorm < ∞ :=
  (hS.nuclearENorm_adjoint_comp_le_ofReal hT).trans_lt ENNReal.ofReal_lt_top

/-- For Hilbert–Schmidt endomorphisms $S, T : H \to_L H$ of a complete Hilbert space $H$, the
product $S^\dagger T$ has summable diagonal trace in every Hilbert basis $b$ of $H$. -/
theorem IsHilbertSchmidt.hasSummableDiagonalTrace_adjoint_comp {S T : H →L[𝕜] H}
    (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) (b : HilbertBasis ι 𝕜 H) :
    (ContinuousLinearMap.adjoint S ∘L T).HasSummableDiagonalTrace b := by
  rw [hasSummableDiagonalTrace_iff]
  simp_rw [comp_apply, adjoint_inner_right]
  exact hS.summable_inner_apply hT b

/-- **Basis-independent diagonal trace of $S^\dagger T$.** For Hilbert–Schmidt endomorphisms
$S, T : H \to_L H$ and every Hilbert basis $b$ of $H$, the diagonal sum
$\sum_i \langle b_i, S^\dagger T b_i \rangle$ equals $\langle S, T \rangle_{\mathrm{HS}}$. -/
theorem tsum_inner_adjoint_comp_eq_hilbertSchmidtInner {S T : H →L[𝕜] H}
    (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) (b : HilbertBasis ι 𝕜 H) :
    (∑' i, ⟪b i, (ContinuousLinearMap.adjoint S ∘L T) (b i)⟫_𝕜) =
      hilbertSchmidtInner S T := by
  simp_rw [comp_apply, adjoint_inner_right]
  exact (hilbertSchmidtInner_eq_tsum hS hT b).symm

/-- **Canonical trace of $S^\dagger T$.** The canonical operator trace of $S^\dagger T$ equals
$\langle S, T \rangle_{\mathrm{HS}}$. -/
theorem operatorTrace_adjoint_comp (S T : H →L[𝕜] H) :
    (ContinuousLinearMap.adjoint S ∘L T).operatorTrace = hilbertSchmidtInner S T := by
  simp only [operatorTrace_def, comp_apply, adjoint_inner_right, hilbertSchmidtInner_def]

/-- A finite sum of trace-class products $\sum_{r \in s} S_r^\dagger T_r$ of Hilbert–Schmidt
operators has finite nuclear gauge. -/
theorem nuclearENorm_sum_adjoint_comp_lt_top {s : Finset α} {S T : α → E →L[𝕜] F}
    (hS : ∀ r ∈ s, (S r).IsHilbertSchmidt) (hT : ∀ r ∈ s, (T r).IsHilbertSchmidt) :
    (∑ r ∈ s, ContinuousLinearMap.adjoint (S r) ∘L T r).nuclearENorm < ∞ :=
  (nuclearENorm_sum_le s _).trans_lt
    (ENNReal.sum_lt_top.2 fun r hr ↦
      IsHilbertSchmidt.nuclearENorm_adjoint_comp_lt_top (hS r hr) (hT r hr))

/-- A finite sum $\sum_{r \in s} S_r^\dagger T_r$ of products of Hilbert–Schmidt endomorphisms
has summable diagonal trace in every Hilbert basis $b$ of $H$. -/
theorem hasSummableDiagonalTrace_sum_adjoint_comp {s : Finset α} {S T : α → H →L[𝕜] H}
    (hS : ∀ r ∈ s, (S r).IsHilbertSchmidt) (hT : ∀ r ∈ s, (T r).IsHilbertSchmidt)
    (b : HilbertBasis ι 𝕜 H) :
    (∑ r ∈ s, ContinuousLinearMap.adjoint (S r) ∘L T r).HasSummableDiagonalTrace b :=
  HasSummableDiagonalTrace.finset_sum fun r hr ↦
    IsHilbertSchmidt.hasSummableDiagonalTrace_adjoint_comp (hS r hr) (hT r hr) b

/-- In every Hilbert basis $b$ of $H$, the diagonal sum of a finite sum
$\sum_{r \in s} S_r^\dagger T_r$ of Hilbert–Schmidt products equals
$\sum_{r \in s} \langle S_r, T_r \rangle_{\mathrm{HS}}$. -/
theorem tsum_inner_sum_adjoint_comp {s : Finset α} {S T : α → H →L[𝕜] H}
    (hS : ∀ r ∈ s, (S r).IsHilbertSchmidt) (hT : ∀ r ∈ s, (T r).IsHilbertSchmidt)
    (b : HilbertBasis ι 𝕜 H) :
    (∑' i, ⟪b i, (∑ r ∈ s, ContinuousLinearMap.adjoint (S r) ∘L T r) (b i)⟫_𝕜) =
      ∑ r ∈ s, hilbertSchmidtInner (S r) (T r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_sum := IsHilbertSchmidt.hasSummableDiagonalTrace_adjoint_comp
      (hS a (Finset.mem_insert_self a s)) (hT a (Finset.mem_insert_self a s)) b
    have hs_sum := hasSummableDiagonalTrace_sum_adjoint_comp
      (fun r hr ↦ hS r (Finset.mem_insert_of_mem hr))
      (fun r hr ↦ hT r (Finset.mem_insert_of_mem hr)) b
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    simp_rw [add_apply, inner_add_right]
    rw [Summable.tsum_add ha_sum hs_sum,
      tsum_inner_adjoint_comp_eq_hilbertSchmidtInner (hS a (Finset.mem_insert_self a s))
        (hT a (Finset.mem_insert_self a s)) b,
      ih (fun r hr ↦ hS r (Finset.mem_insert_of_mem hr))
        (fun r hr ↦ hT r (Finset.mem_insert_of_mem hr))]

/-- The canonical operator trace of a finite sum $\sum_{r \in s} S_r^\dagger T_r$ of
Hilbert–Schmidt products equals $\sum_{r \in s} \langle S_r, T_r \rangle_{\mathrm{HS}}$. -/
theorem operatorTrace_sum_adjoint_comp {s : Finset α} {S T : α → H →L[𝕜] H}
    (hS : ∀ r ∈ s, (S r).IsHilbertSchmidt) (hT : ∀ r ∈ s, (T r).IsHilbertSchmidt) :
    (∑ r ∈ s, ContinuousLinearMap.adjoint (S r) ∘L T r).operatorTrace =
      ∑ r ∈ s, hilbertSchmidtInner (S r) (T r) :=
  tsum_inner_sum_adjoint_comp hS hT (exists_hilbertBasis 𝕜 H).choose_spec.choose

/-- On $\mathbb{C}$, the canonical operator trace of $A : \mathbb{C} \to_L \mathbb{C}$ equals
$A(1)$. -/
theorem operatorTrace_complex_eq_apply_one (A : ℂ →L[ℂ] ℂ) :
    A.operatorTrace = A 1 := by
  have hid : A.operatorTrace = hilbertSchmidtInner (ContinuousLinearMap.id ℂ ℂ) A := rfl
  rw [hid, hilbertSchmidtInner_complex_eq]
  simp

end CauchySchwarzNuclearity

end ContinuousLinearMap
