module

public import PaperLib.Analysis.OperatorAlgebraClassification.ConnesHaagerup
public import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.List.TFAE
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology

import PaperLib.Analysis.OperatorAlgebraClassification.CommutantInjectivity
import PaperLib.Analysis.OperatorAlgebraClassification.SemidiscreteBridge
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Algebra.Star.Unitary
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.InnerProductSpace.PartialIsometry
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.Complex

/-!
# Extended Connes–Haagerup Equivalences, Corners, Fundamental Groups, and Subfactors

Corner von Neumann algebras, conditional-expectation permanence, commuting AFD joins, Schwartz
Property P, semidiscreteness, abelian commutant injectivity, corner Type $\mathrm{II}_1$
preservation, fundamental groups, and extended Connes–Haagerup equivalences on `VonNeumannAlgebra`.

## Main declarations

In `namespace VonNeumannAlgebra`:
- **Corners, permanence, semidiscreteness, Property P, and witnesses**:
  `cornerSubspace`, `compressOp`, `liftCornerOp`, `cornerVonNeumannAlgebra`,
  `cornerVonNeumannAlgebraOneStarAlgEquiv`, `IsInjective.cornerVonNeumannAlgebra`,
  `IsInjective.of_conditionalExpectation`, `IsAFD.sup_commuting`, `HasSchwartzPropertyP`,
  `IsSemidiscrete`, `isProjectionCentral_cornerVonNeumannAlgebra`,
  `murrayVonNeumannSubequiv_or_of_isProjectionCentral`, `cornerDimension`,
  `isTypeII1Factor_cornerVonNeumannAlgebra`, `fundamentalGroup`, `one_mem_fundamentalGroup`,
  `isInjective_commutant_of_isAbelian`, `base_cases_injective_equivalences_fin_one`,
  `base_cases_injective_equivalences_fin_two`, `freeGroupTwo_separable_factor_not_isInjective`,
  `nonSeparable_real_lp_injective_not_isAFD_sharpness`.
- **Property P, semidiscreteness, commutant invariance, and extended TFAE equivalences**:
  `IsAFD.hasSchwartzPropertyP`, `HasSchwartzPropertyP.isInjective_commutant`,
  `HasSchwartzPropertyP.isInjective`, `IsSemidiscrete.isInjective`,
  `connes_injective_commutant_iff`, `connes_injective_tfae`.
- **Structural consequences**:
  `not_isSemidiscrete_and_not_hasSchwartzPropertyP_groupVonNeumannAlgebra_freeGroup`,
  `isInjective_and_isAFD_of_isAbelian`,
  `corner_starAlgEquiv_and_fundamentalGroup_of_isInjective_typeII1`,
  `subfactor_starAlgEquiv_of_isInjective_typeII1`,
  `commuting_injective_sup_and_typeII1_starAlgEquiv`.
-/

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace BoundedContinuousFunction Matrix
open Filter MeasureTheory TauCeti TopologicalSpace
open scoped Topology

namespace VonNeumannAlgebra

/-! ### Section 1: standard Lean axioms Corners, Permanence, Property P, Semidiscreteness, and
Witnesses -/

@[expose] public section

section StandardAxioms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Conditional-expectation permanence of injectivity (under standard Lean axioms):** if $M \le
N$, $N$ is
injective, and $N$ admits a $C^*$-conditional expectation onto $M$, then $M$ is injective. -/
theorem IsInjective.of_conditionalExpectation {M N : VonNeumannAlgebra H} (hMN : M ≤ N)
    (hN : N.IsInjective) (hE : Nonempty (CStarConditionalExpectation (inclusion hMN))) :
    M.IsInjective := by
  obtain ⟨E_N⟩ := hN; obtain ⟨E_M⟩ := hE
  have hinc (b : M) : inclusion (le_top : M ≤ ⊤) b = inclusion (le_top : N ≤ ⊤) (inclusion hMN b) :=
    Subtype.ext rfl
  refine ⟨{
    toPositiveLinearMap := PositiveLinearMap.mk₀
      { toFun := fun T ↦ E_M (E_N T), map_add' := fun _ _ ↦ by rw [map_add, map_add]
        map_smul' := fun _ _ ↦ by rw [map_smul, map_smul, RingHom.id_apply] }
      fun _ hT ↦ map_nonneg E_M (map_nonneg E_N hT)
    map_one' := by change E_M (E_N 1) = 1; rw [map_one E_N, map_one E_M]
    map_mul_left' := fun b a ↦ by
      change E_M (E_N (inclusion (le_top : M ≤ ⊤) b * a)) = b * E_M (E_N a)
      rw [hinc b, E_N.map_mul_left, E_M.map_mul_left]
    map_mul_right' := fun a b ↦ by
      change E_M (E_N (a * inclusion (le_top : M ≤ ⊤) b)) = E_M (E_N a) * b
      rw [hinc b, E_N.map_mul_right, E_M.map_mul_right] }⟩

/-- **Commuting AFD join (under standard Lean axioms):** if $N_1, N_2$ are AFD and $N_1 \le N_2'$,
then
$N_1 \sqcup N_2$ is AFD. -/
theorem IsAFD.sup_commuting {N₁ N₂ : VonNeumannAlgebra H} (h₁ : N₁.IsAFD) (h₂ : N₂.IsAFD)
    (hcomm : N₁ ≤ N₂.commutant) : (N₁ ⊔ N₂).IsAFD := by
  obtain ⟨F, hFm, hFfin, hFg⟩ := h₁; obtain ⟨G, hGm, hGfin, hGg⟩ := h₂
  have hFl (n : ℕ) : (F n : Set (H →L[ℂ] H)) ⊆ N₁ :=
    hFg ▸ (Set.subset_iUnion (fun k ↦ (F k : Set (H →L[ℂ] H))) n).trans (subset_adjoin _)
  have hGl (n : ℕ) : (G n : Set (H →L[ℂ] H)) ⊆ N₂ :=
    hGg ▸ (Set.subset_iUnion (fun k ↦ (G k : Set (H →L[ℂ] H))) n).trans (subset_adjoin _)
  have hFG {m k : ℕ} {a b : H →L[ℂ] H} (ha : a ∈ F m) (hb : b ∈ G k) : a * b = b * a :=
    (mem_commutant_iff.mp (hcomm (hFl m ha)) b (hGl k hb)).symm
  have hsm {S₁ S₂ : Set (H →L[ℂ] H)} {Q : Submodule ℂ (H →L[ℂ] H)}
      (h : ∀ a ∈ S₁, ∀ b ∈ S₂, a * b ∈ Q) {x y : H →L[ℂ] H}
      (hx : x ∈ Submodule.span ℂ S₁) (hy : y ∈ Submodule.span ℂ S₂) : x * y ∈ Q :=
    Submodule.span_induction (p := fun u _ ↦ u * y ∈ Q) (fun u hu ↦
      Submodule.span_induction (p := fun v _ ↦ u * v ∈ Q) (h u hu) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
        (fun c _ _ hv ↦ by rw [mul_smul_comm]; exact SMulMemClass.smul_mem c hv) hy)
      (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
      (fun c _ _ hu ↦ by rw [smul_mul_assoc]; exact SMulMemClass.smul_mem c hu) hx
  let P (n : ℕ) : Set (H →L[ℂ] H) := {x | ∃ a ∈ F n, ∃ b ∈ G n, x = a * b}
  let K (n : ℕ) : StarSubalgebra ℂ (H →L[ℂ] H) :=
    { carrier := (Submodule.span ℂ (P n) : Set (H →L[ℂ] H))
      zero_mem' := Submodule.zero_mem _, add_mem' := fun ha hb ↦ Submodule.add_mem _ ha hb
      one_mem' := Submodule.subset_span ⟨1, one_mem _, 1, one_mem _, (one_mul 1).symm⟩
      mul_mem' := fun hx hy ↦ hsm (by
        rintro _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        exact Submodule.subset_span ⟨a₁ * a₂, mul_mem ha₁ ha₂, b₁ * b₂, mul_mem hb₁ hb₂, by
          rw [mul_assoc, ← mul_assoc b₁, ← hFG ha₂ hb₁]; simp only [mul_assoc]⟩) hx hy
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact SMulMemClass.smul_mem c (Submodule.subset_span ⟨1, one_mem _, 1, one_mem _, by simp⟩)
      star_mem' := fun hx ↦ Submodule.span_induction
        (p := fun u _ ↦ star u ∈ Submodule.span ℂ (P n))
        (by rintro _ ⟨a, ha, b, hb, rfl⟩; exact Submodule.subset_span ⟨star a, star_mem ha, star b,
              star_mem hb, by rw [star_mul, hFG (star_mem ha) (star_mem hb)]⟩)
        (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [star_add]; exact add_mem h₁ h₂)
        (fun c _ _ hu ↦ by rw [star_smul]; exact SMulMemClass.smul_mem _ hu) hx }
  refine ⟨K, fun _ _ hmn ↦ Submodule.span_mono fun _ ⟨a, ha, b, hb, hx⟩ ↦
    ⟨a, hFm hmn ha, b, hGm hmn hb, hx⟩, fun n ↦ ?_, le_antisymm ?_ (sup_le ?_ ?_)⟩
  · have := hFfin n; have := hGfin n
    obtain ⟨sF, hsF⟩ := Module.Finite.fg_top (R := ℂ) (M := F n)
    obtain ⟨sG, hsG⟩ := Module.Finite.fg_top (R := ℂ) (M := G n)
    have hmem {A : StarSubalgebra ℂ (H →L[ℂ] H)} {s : Finset A}
        (hs : Submodule.span ℂ (s : Set A) = ⊤) {a : H →L[ℂ] H} (ha : a ∈ A) :
        a ∈ Submodule.span ℂ (Subtype.val '' (s : Set A)) := by
      have h := Submodule.mem_map_of_mem (f := A.toSubmodule.subtype)
        (show (⟨a, ha⟩ : A) ∈ Submodule.span ℂ (s : Set A) by rw [hs]; trivial)
      rwa [Submodule.map_span] at h
    let Q := Submodule.span ℂ
      (Set.image2 (· * ·) (Subtype.val '' (sF : Set (F n))) (Subtype.val '' (sG : Set (G n))))
    have hle : (K n).toSubmodule ≤ Q := Submodule.span_le.mpr <| by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hsm (fun u hu v hv ↦ Submodule.subset_span (Set.mem_image2.mpr ⟨u, hu, v, hv, rfl⟩))
        (hmem hsF ha) (hmem hsG hb)
    have : FiniteDimensional ℂ Q := FiniteDimensional.span_of_finite ℂ
      ((sF.finite_toSet.image _).image2 _ (sG.finite_toSet.image _))
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  · rw [adjoin_le_iff]; refine Set.iUnion_subset fun n ↦ ?_
    change ((Submodule.span ℂ (P n) : Submodule ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) ⊆
      ((N₁ ⊔ N₂).toStarSubalgebra.toSubmodule : Set (H →L[ℂ] H))
    rw [SetLike.coe_subset_coe, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (N₁ ⊔ N₂).mul_mem ((le_sup_left : N₁ ≤ N₁ ⊔ N₂) (hFl n ha))
      ((le_sup_right : N₂ ≤ N₁ ⊔ N₂) (hGl n hb))
  · rw [← hFg]; exact adjoin_mono (Set.iUnion_mono fun n a ha ↦
      Submodule.subset_span ⟨a, ha, 1, one_mem _, (mul_one a).symm⟩)
  · rw [← hGg]; exact adjoin_mono (Set.iUnion_mono fun n b hb ↦
      Submodule.subset_span ⟨1, one_mem _, b, hb, (one_mul b).symm⟩)

/-- **Schwartz Property P** for `M`: $M'$ meets the ultraweak closure of the convex hull of
$\{u T u^* : u \in \mathcal{U}(M)\}$ for every $T \in \mathcal{B}(H)$. -/
def HasSchwartzPropertyP (M : VonNeumannAlgebra H) : Prop :=
  ∀ T : H →L[ℂ] H, ∃ S ∈ M.commutant, ContinuousLinearMapUltraweak.ofCLM S ∈
    closure (ContinuousLinearMapUltraweak.ofCLM ''
      convexHull ℝ {A : H →L[ℂ] H | ∃ u ∈ unitary M, A = u.1 * T * star u.1})

/-- Definitional unfolding of `VonNeumannAlgebra.HasSchwartzPropertyP`. -/
theorem hasSchwartzPropertyP_def (M : VonNeumannAlgebra H) : M.HasSchwartzPropertyP =
    (∀ T : H →L[ℂ] H, ∃ S ∈ M.commutant, ContinuousLinearMapUltraweak.ofCLM S ∈
      closure (ContinuousLinearMapUltraweak.ofCLM ''
        convexHull ℝ {A : H →L[ℂ] H | ∃ u ∈ unitary M, A = u.1 * T * star u.1})) := rfl

/-- Defining equivalence for `VonNeumannAlgebra.HasSchwartzPropertyP`. -/
@[grind =] theorem hasSchwartzPropertyP_iff {M : VonNeumannAlgebra H} : M.HasSchwartzPropertyP ↔
    ∀ T : H →L[ℂ] H, ∃ S ∈ M.commutant, ContinuousLinearMapUltraweak.ofCLM S ∈
      closure (ContinuousLinearMapUltraweak.ofCLM ''
        convexHull ℝ {A : H →L[ℂ] H | ∃ u ∈ unitary M, A = u.1 * T * star u.1}) := Iff.rfl

/-- **Semidiscreteness** (Effros–Lance 1977): point-ultraweak approximation of $\mathrm{id}_M$ by
unital contractive completely positive factorizations through matrix $C^*$-algebras. -/
def IsSemidiscrete (M : VonNeumannAlgebra H) : Prop :=
  ∀ (F : Finset M) (G : Finset (lp (fun _ : ℕ ↦ H) 2 × lp (fun _ : ℕ ↦ H) 2)) {ε : ℝ},
    0 < ε → ∃ (n : ℕ) (φ : M →CP CStarMatrix (Fin n) (Fin n) ℂ)
      (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP M), φ.IsContractive ∧ ψ.IsContractive ∧
      φ 1 = 1 ∧ ψ 1 = 1 ∧ ∀ x ∈ F, ∀ p ∈ G,
        ‖⟪p.2, lp.ampliation ℕ 2 ((ψ (φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H)) p.1⟫_ℂ‖ < ε

/-- Definitional unfolding of `VonNeumannAlgebra.IsSemidiscrete`. -/
theorem isSemidiscrete_def (M : VonNeumannAlgebra H) : M.IsSemidiscrete =
    (∀ (F : Finset M) (G : Finset (lp (fun _ : ℕ ↦ H) 2 × lp (fun _ : ℕ ↦ H) 2)) {ε : ℝ},
      0 < ε → ∃ (n : ℕ) (φ : M →CP CStarMatrix (Fin n) (Fin n) ℂ)
        (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP M), φ.IsContractive ∧ ψ.IsContractive ∧
        φ 1 = 1 ∧ ψ 1 = 1 ∧ ∀ x ∈ F, ∀ p ∈ G,
          ‖⟪p.2, lp.ampliation ℕ 2 ((ψ (φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H)) p.1⟫_ℂ‖ < ε) := rfl

/-- Defining equivalence for `VonNeumannAlgebra.IsSemidiscrete`. -/
@[grind =] theorem isSemidiscrete_iff {M : VonNeumannAlgebra H} : M.IsSemidiscrete ↔
    ∀ (F : Finset M) (G : Finset (lp (fun _ : ℕ ↦ H) 2 × lp (fun _ : ℕ ↦ H) 2)) {ε : ℝ},
      0 < ε → ∃ (n : ℕ) (φ : M →CP CStarMatrix (Fin n) (Fin n) ℂ)
        (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP M), φ.IsContractive ∧ ψ.IsContractive ∧
        φ 1 = 1 ∧ ψ 1 = 1 ∧ ∀ x ∈ F, ∀ p ∈ G,
          ‖⟪p.2, lp.ampliation ℕ 2 ((ψ (φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H)) p.1⟫_ℂ‖ < ε := Iff.rfl

/-- On nontrivial `H`, every matrix factorization witnessing `IsSemidiscrete` has $n \ge 1$. -/
theorem isSemidiscrete_iff_exists_one_le [Nontrivial H] {M : VonNeumannAlgebra H} :
    M.IsSemidiscrete ↔
      ∀ (F : Finset M) (G : Finset (lp (fun _ : ℕ ↦ H) 2 × lp (fun _ : ℕ ↦ H) 2)) {ε : ℝ},
        0 < ε → ∃ n : ℕ, 1 ≤ n ∧ ∃ (φ : M →CP CStarMatrix (Fin n) (Fin n) ℂ)
          (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP M), φ.IsContractive ∧ ψ.IsContractive ∧
          φ 1 = 1 ∧ ψ 1 = 1 ∧ ∀ x ∈ F, ∀ p ∈ G,
            ‖⟪p.2, lp.ampliation ℕ 2 ((ψ (φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H)) p.1⟫_ℂ‖ < ε := by
  refine ⟨fun h F G ε hε ↦ ?_, fun h F G ε hε ↦ by obtain ⟨n, _, r⟩ := h F G hε; exact ⟨n, r⟩⟩
  obtain ⟨n, φ, ψ, hφ, hψ, hφ1, hψ1, ha⟩ := h F G hε
  refine ⟨n, ?_, φ, ψ, hφ, hψ, hφ1, hψ1, ha⟩; by_contra h0; obtain rfl : n = 0 := by omega
  have hM10 : (1 : M) = 0 := by
    rw [← hψ1, show (1 : CStarMatrix (Fin 0) (Fin 0) ℂ) = 0 from by ext i; exact Fin.elim0 i,
      map_zero]
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  exact hv (by simpa using congrArg (fun T : H →L[ℂ] H ↦ T v) (congrArg Subtype.val hM10))

private lemma norm_eq_of_mem_initial {T : H →L[ℂ] H} {x : H} (hx : (star T * T) x = x) :
    ‖T x‖ = ‖x‖ := by
  have hre := congrArg Complex.re <| calc
    ⟪T x, T x⟫_ℂ = ⟪x, (star T * T) x⟫_ℂ := by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪x, x⟫_ℂ := by rw [hx]
  simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
    Complex.ofReal_re] at hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre

/-- The **Murray–von Neumann fundamental group** $\mathcal{F}(M) \subseteq (0, \infty)$. -/
def fundamentalGroup {M : VonNeumannAlgebra H} (D : M → ℝ≥0∞) : Set ℝ :=
  {t : ℝ | 0 < t ∧
    (t ≤ 1 → ∃ (p : M) (hp : IsStarProjection p), D p = ENNReal.ofReal t ∧
      Nonempty (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp) ≃⋆ₐ[ℂ] M)) ∧
    (1 < t → ∃ (p : M) (hp : IsStarProjection p), D p = ENNReal.ofReal t⁻¹ ∧
      Nonempty (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp) ≃⋆ₐ[ℂ] M))}

/-- Definitional unfolding of `VonNeumannAlgebra.fundamentalGroup`. -/
theorem fundamentalGroup_def {M : VonNeumannAlgebra H} (D : M → ℝ≥0∞) : fundamentalGroup D =
    {t : ℝ | 0 < t ∧
      (t ≤ 1 → ∃ (p : M) (hp : IsStarProjection p), D p = ENNReal.ofReal t ∧
        Nonempty (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp) ≃⋆ₐ[ℂ] M)) ∧
      (1 < t → ∃ (p : M) (hp : IsStarProjection p), D p = ENNReal.ofReal t⁻¹ ∧
        Nonempty (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp) ≃⋆ₐ[ℂ] M))} := rfl

/-- Membership characterization for `VonNeumannAlgebra.fundamentalGroup`. -/
@[grind =] theorem mem_fundamentalGroup_iff {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    {t : ℝ} : t ∈ fundamentalGroup D ↔ 0 < t ∧
      (t ≤ 1 → ∃ (p : M) (hp : IsStarProjection p), D p = ENNReal.ofReal t ∧
        Nonempty (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp) ≃⋆ₐ[ℂ] M)) ∧
      (1 < t → ∃ (p : M) (hp : IsStarProjection p), D p = ENNReal.ofReal t⁻¹ ∧
        Nonempty (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp) ≃⋆ₐ[ℂ] M)) := Iff.rfl

/-- For every concrete Type $\mathrm{II}_1$ factor $(M, D)$, $1 \in \mathcal{F}(M)$ (in Lean with
standard axioms). -/
theorem one_mem_fundamentalGroup {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) : (1 : ℝ) ∈ fundamentalGroup D :=
  ⟨by norm_num, fun _ ↦ ⟨1, .one M, by rw [hT.apply_one_eq_one]; simp,
    ⟨cornerVonNeumannAlgebraOneStarAlgEquiv M⟩⟩, fun h ↦ absurd h (lt_irrefl 1)⟩

private lemma complexMean_conj_eq {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (μ : ComplexMean G) {f g : ComplexUCB G}
    (hfg : ∀ u : G, (f : G →ᵇ ℂ) u = (starRingEnd ℂ) ((g : G →ᵇ ℂ) u)) :
    (starRingEnd ℂ) (μ f) = μ g := by
  have hre : ComplexUCB.re f = ComplexUCB.re g := Subtype.ext <| BoundedContinuousFunction.ext
    fun u ↦ by rw [ComplexUCB.re_apply, ComplexUCB.re_apply, hfg u, Complex.conj_re]
  have him : ComplexUCB.im f = -ComplexUCB.im g := Subtype.ext <| BoundedContinuousFunction.ext
    fun u ↦ by
      change (ComplexUCB.im f : G →ᵇ ℝ) u = -(ComplexUCB.im g : G →ᵇ ℝ) u
      rw [ComplexUCB.im_apply, ComplexUCB.im_apply, hfg u, Complex.conj_im]
  rw [μ.apply_eq_toMean_re_add_toMean_im_mul_I f, μ.apply_eq_toMean_re_add_toMean_im_mul_I g,
    hre, him, map_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg]; ring

/-- **Under standard Lean axioms, injectivity of the commutant of an abelian von Neumann
algebra:** if $M \le M'$,
averaging over the amenable discrete commutative unitary group $\mathcal{U}(M)$ yields a
$C^*$-conditional expectation from $\mathcal{B}(H)$ onto $M'$. -/
theorem isInjective_commutant_of_isAbelian {M : VonNeumannAlgebra H} (hM : M ≤ M.commutant) :
    M.commutant.IsInjective := by
  rw [isInjective_iff_nonempty_subtype]; let G := unitary M
  let : CommGroup G := { (inferInstance : Group G) with
    mul_comm := fun u v ↦ Subtype.ext (Subtype.ext
      ((mem_commutant_iff.mp (hM u.1.2) v.1.1 v.1.2).symm)) }
  let : TopologicalSpace G := ⊥; have : DiscreteTopology G := ⟨rfl⟩
  have : IsTopologicalGroup G :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have : Amenable G := Amenable.of_commGroup
  obtain ⟨μ, hμ⟩ := (amenable_iff_exists_complexMean (G := G)).mp inferInstance
  let orb (T : H →L[ℂ] H) (u : G) : H →L[ℂ] H := u.1.1 * T * star u.1.1
  have hstar_mul (u : G) : star (u.1.1 : H →L[ℂ] H) * u.1.1 = 1 :=
    congrArg (fun x : M ↦ (x : H →L[ℂ] H)) (Unitary.coe_star_mul_self u)
  have hmul_star (u : G) : (u.1.1 : H →L[ℂ] H) * star u.1.1 = 1 :=
    congrArg (fun x : M ↦ (x : H →L[ℂ] H)) (Unitary.coe_mul_star_self u)
  have hnorm_u (u : G) : ‖(u.1.1 : H →L[ℂ] H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]; exact le_of_eq (norm_eq_of_mem_initial (by rw [hstar_mul u, one_apply_eq_self]))
  have hbound (T : H →L[ℂ] H) (ξ η : H) (u : G) : ‖⟪ξ, orb T u η⟫_ℂ‖ ≤ ‖T‖ * ‖ξ‖ * ‖η‖ := by
    have hst : ‖star (u.1.1 : H →L[ℂ] H)‖ ≤ 1 := by simpa using hnorm_u u
    have h1 : ‖orb T u‖ ≤ ‖T‖ := (norm_mul_le _ _).trans <|
      (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hnorm_u u) (norm_nonneg T)))
        hst (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (norm_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
      (norm_nonneg _)).trans_eq (by ring)
  let orbUCB (T : H →L[ℂ] H) (ξ η : H) : ComplexUCB G :=
    ⟨BoundedContinuousFunction.mkOfBound
      ⟨fun u : G ↦ ⟪ξ, orb T u η⟫_ℂ, continuous_of_discreteTopology⟩ (2 * (‖T‖ * ‖ξ‖ * ‖η‖))
      fun u v ↦ by
        rw [dist_eq_norm]; change ‖⟪ξ, orb T u η⟫_ℂ - ⟪ξ, orb T v η⟫_ℂ‖ ≤ _
        linarith [norm_sub_le (⟪ξ, orb T u η⟫_ℂ) (⟪ξ, orb T v η⟫_ℂ),
          hbound T ξ η u, hbound T ξ η v],
      mem_complexUCB_iff.mpr fun ε hε ↦ by
        rw [nhds_discrete, Filter.eventually_pure]; intro u; simpa using hε⟩
  let B (T : H →L[ℂ] H) (ξ η : H) : ℂ := μ (orbUCB T ξ η)
  have hμ_eq {f g : ComplexUCB G} (h : ∀ u, (f : G →ᵇ ℂ) u = (g : G →ᵇ ℂ) u) : μ f = μ g :=
    congrArg μ (Subtype.ext (BoundedContinuousFunction.ext h))
  have hμ_add {f g h : ComplexUCB G}
      (heq : ∀ u, (f : G →ᵇ ℂ) u = (g : G →ᵇ ℂ) u + (h : G →ᵇ ℂ) u) : μ f = μ g + μ h := by
    rw [← map_add]; exact hμ_eq heq
  have hμ_smul {c : ℂ} {f g : ComplexUCB G} (heq : ∀ u, (f : G →ᵇ ℂ) u = c * (g : G →ᵇ ℂ) u) :
      μ f = c * μ g := by rw [← smul_eq_mul, ← map_smul]; exact hμ_eq heq
  let dualVec (T : H →L[ℂ] H) (η : H) : H :=
    (InnerProductSpace.toDual ℂ H).symm <| LinearMap.mkContinuous
      { toFun := fun ξ ↦ (starRingEnd ℂ) (B T ξ η)
        map_add' := fun _ _ ↦ by
          rw [← map_add]; exact congrArg _ (hμ_add fun _ ↦ inner_add_left _ _ _)
        map_smul' := fun c ξ ↦ by
          rw [show B T (c • ξ) η = (starRingEnd ℂ) c * B T ξ η from
            hμ_smul fun _ ↦ inner_smul_left _ _ _, map_mul, Complex.conj_conj, RingHom.id_apply,
            smul_eq_mul] }
      (‖T‖ * ‖η‖) fun ξ ↦ by
        change ‖(starRingEnd ℂ) (B T ξ η)‖ ≤ _; rw [RCLike.norm_conj]
        have hb : ‖B T ξ η‖ ≤ ‖T‖ * ‖ξ‖ * ‖η‖ := (μ.norm_apply_le _).trans
          ((BoundedContinuousFunction.norm_le (by positivity)).mpr (hbound T ξ η))
        linarith
  have hdv (T : H →L[ℂ] H) (ξ η : H) : ⟪ξ, dualVec T η⟫_ℂ = B T ξ η := by
    rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]; exact Complex.conj_conj _
  let E_op (T : H →L[ℂ] H) : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := dualVec T
      map_add' := fun η₁ η₂ ↦ ext_inner_left ℂ fun ξ ↦ by
        rw [inner_add_right, hdv, hdv, hdv]
        exact hμ_add fun u ↦ by
          change ⟪ξ, orb T u (η₁ + η₂)⟫_ℂ = _; rw [map_add, inner_add_right]; rfl
      map_smul' := fun c η ↦ ext_inner_left ℂ fun ξ ↦ by
        rw [RingHom.id_apply, inner_smul_right, hdv, hdv]
        exact hμ_smul fun u ↦ by
          change ⟪ξ, orb T u (c • η)⟫_ℂ = _; rw [map_smul, inner_smul_right]; rfl }
    ‖T‖ fun η ↦ by
      change ‖dualVec T η‖ ≤ _; rw [LinearIsometryEquiv.norm_map]
      exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hE (T : H →L[ℂ] H) (ξ η : H) : ⟪ξ, E_op T η⟫_ℂ = B T ξ η := hdv T ξ η
  have hE_ext {A₁ A₂ : H →L[ℂ] H} (h : ∀ ξ η, ⟪ξ, A₁ η⟫_ℂ = ⟪ξ, A₂ η⟫_ℂ) : A₁ = A₂ :=
    ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ h ξ η
  have hE_comm (T : H →L[ℂ] H) : E_op T ∈ M.commutant := by
    rw [mem_commutant_iff]
    have hunit (v : G) : v.1.1 * E_op T = E_op T * v.1.1 := by
      have hconj : orb (E_op T) v = E_op T := hE_ext fun ξ η ↦ by
        have h1 : ⟪ξ, orb (E_op T) v η⟫_ℂ = ⟪star v.1.1 ξ, E_op T (star v.1.1 η)⟫_ℂ := by
          simp only [orb, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_left]
        rw [h1, hE, hE]; change μ _ = μ _; rw [← hμ.apply_leftTranslation v⁻¹ (orbUCB T ξ η)]
        exact hμ_eq fun u ↦ by
          rw [ComplexUCB.leftTranslation_apply]
          change ⟪star v.1.1 ξ, orb T u (star v.1.1 η)⟫_ℂ = ⟪ξ, orb T ((v⁻¹)⁻¹ * u) η⟫_ℂ
          rw [inv_inv, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
            ← ContinuousLinearMap.star_eq_adjoint]; dsimp only [orb]
          rw [show (v * u).1.1 = v.1.1 * u.1.1 from rfl, star_mul]
          simp only [mul_apply_eq_comp, mul_assoc]
      calc v.1.1 * E_op T = orb (E_op T) v * v.1.1 := by
            dsimp only [orb]; rw [mul_assoc (v.1.1 * E_op T), hstar_mul v, mul_one]
        _ = E_op T * v.1.1 := by rw [hconj]
    intro y hy
    obtain ⟨u, c, hy_eq, -⟩ := CStarAlgebra.exists_sum_four_unitary (⟨y, hy⟩ : M.toStarSubalgebra)
    rw [show y = ∑ i : Fin 4, c i • (u i : M).1 by simpa using congrArg Subtype.val hy_eq,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_mul_assoc, mul_smul_comm, hunit ⟨⟨(u i : M).1, (u i : M).2⟩, (u i).2⟩]
  have hE_pos {T : H →L[ℂ] H} (hT : 0 ≤ T) : 0 ≤ E_op T := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff] at hT ⊢
    have hTsa : star T = T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hT.1
    refine ⟨fun ξ η ↦ ?_, fun ξ ↦ ?_⟩
    · change ⟪E_op T ξ, η⟫_ℂ = ⟪ξ, E_op T η⟫_ℂ; rw [← inner_conj_symm, hE, hE]
      exact complexMean_conj_eq μ fun u ↦ by
        change ⟪η, orb T u ξ⟫_ℂ = (starRingEnd ℂ) ⟪ξ, orb T u η⟫_ℂ
        rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint]
        dsimp only [orb]; rw [star_mul, star_mul, star_star, hTsa, mul_assoc]
    · have hu_nn (u : G) : 0 ≤ ⟪ξ, orb T u ξ⟫_ℂ := by
        dsimp only [orb]; rw [mul_apply_eq_comp, mul_apply_eq_comp,
          ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
        exact (hT.1 (star u.1.1 ξ) (star u.1.1 ξ)).symm ▸ hT.2 (star u.1.1 ξ)
      have hμ_nn : 0 ≤ B T ξ ξ := by
        change 0 ≤ μ (orbUCB T ξ ξ)
        rw [show orbUCB T ξ ξ = ComplexUCB.ofReal (ComplexUCB.re (orbUCB T ξ ξ)) from
          Subtype.ext (BoundedContinuousFunction.ext fun u ↦ Complex.ext
            (by rw [ComplexUCB.ofReal_apply, Complex.ofReal_re, ComplexUCB.re_apply])
            (by rw [ComplexUCB.ofReal_apply, Complex.ofReal_im]
                exact (Complex.nonneg_iff.mp (hu_nn u)).2.symm))]
        exact μ.map_nonneg (UCB.le_def.mpr fun u ↦ by
          change (0 : ℝ) ≤ (ComplexUCB.re (orbUCB T ξ ξ) : G →ᵇ ℝ) u
          rw [ComplexUCB.re_apply]; exact (Complex.nonneg_iff.mp (hu_nn u)).1)
      rw [← inner_conj_symm, hE, Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp hμ_nn).2.symm]
      exact hμ_nn
  refine ⟨{
    toPositiveLinearMap := PositiveLinearMap.mk₀
      { toFun := fun T ↦ ⟨E_op T, hE_comm T⟩
        map_add' := fun T S ↦ Subtype.ext <| hE_ext fun ξ η ↦ by
          change ⟪ξ, E_op (T + S) η⟫_ℂ = ⟪ξ, (E_op T + E_op S) η⟫_ℂ
          rw [add_apply, inner_add_right, hE, hE, hE]
          exact hμ_add fun u ↦ by
            change ⟪ξ, orb (T + S) u η⟫_ℂ = _; dsimp only [orb]
            rw [mul_add, add_mul, add_apply, inner_add_right]; rfl
        map_smul' := fun c T ↦ Subtype.ext <| hE_ext fun ξ η ↦ by
          change ⟪ξ, E_op (c • T) η⟫_ℂ = ⟪ξ, (c • E_op T) η⟫_ℂ
          rw [smul_apply, inner_smul_right, hE, hE]
          exact hμ_smul fun u ↦ by
            change ⟪ξ, orb (c • T) u η⟫_ℂ = _; dsimp only [orb]
            rw [mul_smul_comm, smul_mul_assoc, smul_apply, inner_smul_right]; rfl }
      fun _ hT ↦ by rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero]; exact hE_pos hT
    map_one' := Subtype.ext <| hE_ext fun ξ η ↦ by
      change ⟪ξ, E_op 1 η⟫_ℂ = ⟪ξ, η⟫_ℂ; rw [hE]
      have hc : orbUCB 1 ξ η = ⟪ξ, η⟫_ℂ • (1 : ComplexUCB G) := Subtype.ext <|
        BoundedContinuousFunction.ext fun u ↦ by
          change ⟪ξ, orb 1 u η⟫_ℂ = ⟪ξ, η⟫_ℂ * 1
          dsimp only [orb]; rw [mul_one, hmul_star u, one_apply_eq_self, mul_one]
      change μ (orbUCB 1 ξ η) = ⟪ξ, η⟫_ℂ; rw [hc, map_smul, μ.map_one, smul_eq_mul, mul_one]
    map_mul_left' := fun b T ↦ Subtype.ext <| hE_ext fun ξ η ↦ by
      change ⟪ξ, E_op (b.1 * T) η⟫_ℂ = ⟪ξ, (b.1 * E_op T) η⟫_ℂ
      rw [hE, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hE]
      exact hμ_eq fun u ↦ by
        change ⟪ξ, orb (b.1 * T) u η⟫_ℂ = _; dsimp only [orb]
        rw [← mul_assoc, mem_commutant_iff.mp b.2 u.1.1 u.1.2, mul_assoc b.1, mul_assoc b.1,
          mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint]; rfl
    map_mul_right' := fun T b ↦ Subtype.ext <| hE_ext fun ξ η ↦ by
      change ⟪ξ, E_op (T * b.1) η⟫_ℂ = ⟪ξ, (E_op T * b.1) η⟫_ℂ; rw [hE, mul_apply_eq_comp, hE]
      exact hμ_eq fun u ↦ by
        change ⟪ξ, orb (T * b.1) u η⟫_ℂ = _; dsimp only [orb]
        rw [← mul_assoc u.1.1 T b.1, mul_assoc (u.1.1 * T) b.1 (star u.1.1),
          ← mem_commutant_iff.mp b.2 (star u.1.1) (star_mem u.1.2),
          ← mul_assoc (u.1.1 * T) (star u.1.1) b.1, mul_apply_eq_comp]; rfl }⟩

private noncomputable def topEuclideanEquivMatrix (n : ℕ) :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ where
  toFun T := CStarMatrix.ofMatrix (Matrix.toEuclideanLin.symm T.1.toLinearMap)
  invFun A := ⟨(Matrix.toEuclideanLin (CStarMatrix.ofMatrix.symm A)).toContinuousLinearMap, mem_top⟩
  left_inv _ := Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by
    simp [LinearMap.toContinuousLinearMap]
  right_inv A := by
    change CStarMatrix.ofMatrix (Matrix.toEuclideanLin.symm
      (Matrix.toEuclideanLin (CStarMatrix.ofMatrix.symm A))) = A; simp
  map_mul' _ _ := CStarMatrix.ofMatrix.symm.injective <| by
    rw [CStarMatrix.ofMatrix_symm_mul]; simp only [Equiv.symm_apply_apply]
    apply Matrix.toEuclideanLin.injective; ext _ _
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  map_add' T S := by
    change CStarMatrix.ofMatrix
      (Matrix.toEuclideanLin.symm (T.1.toLinearMap + S.1.toLinearMap)) = _; rw [map_add]; rfl
  map_smul' c T := by
    change CStarMatrix.ofMatrix (Matrix.toEuclideanLin.symm (c • T.1.toLinearMap)) = _
    rw [map_smul]; rfl
  map_star' T := CStarMatrix.ofMatrix.symm.injective <| by
    rw [CStarMatrix.ofMatrix_symm_star]; simp only [Equiv.symm_apply_apply]
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.toEuclideanLin.apply_symm_apply T.1.toLinearMap,
      ContinuousLinearMap.adjoint_toLinearMap, ← ContinuousLinearMap.star_eq_adjoint]
    exact Matrix.toEuclideanLin.apply_symm_apply (star T).1.toLinearMap

/-- The scalar von Neumann algebra $\mathbb{C} \cdot 1_H = \bot$ satisfies Schwartz Property P. -/
@[simp] theorem hasSchwartzPropertyP_bot : (⊥ : VonNeumannAlgebra H).HasSchwartzPropertyP := fun T ↦
  ⟨T, by rw [commutant_bot]; exact mem_top,
    subset_closure ⟨T, subset_convexHull ℝ _ ⟨1, one_mem _, by simp⟩, rfl⟩⟩

/-- The scalar von Neumann algebra $\mathbb{C} \cdot 1_H = \bot$ is semidiscrete. -/
theorem isSemidiscrete_bot : (⊥ : VonNeumannAlgebra H).IsSemidiscrete := fun _ _ ε hε ↦ by
  by_cases hH : Nontrivial H
  · obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hsc_inj : Function.Injective (algebraMap ℂ (⊥ : VonNeumannAlgebra H)) :=
      fun _ _ h ↦ sub_eq_zero.mp <| (smul_eq_zero.mp (by
        simpa [Algebra.algebraMap_eq_smul_one, sub_smul, sub_eq_zero] using
          congrArg (fun T : H →L[ℂ] H ↦ T v) (congrArg Subtype.val h))).resolve_right hv
    let e : (⊥ : VonNeumannAlgebra H) ≃⋆ₐ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ := StarAlgEquiv.symm
      { toFun := fun A ↦ algebraMap ℂ (⊥ : VonNeumannAlgebra H) (A 0 0)
        invFun := fun x ↦ CStarMatrix.ofMatrix (fun _ _ ↦ (mem_bot.mp x.2).choose)
        left_inv := fun A ↦ by
          ext i j; fin_cases i; fin_cases j
          exact hsc_inj (Subtype.ext (mem_bot.mp
            (algebraMap ℂ (⊥ : VonNeumannAlgebra H) (A 0 0)).2).choose_spec)
        right_inv := fun x ↦ Subtype.ext (mem_bot.mp x.2).choose_spec
        map_mul' := fun A B ↦ by
          change algebraMap ℂ (⊥ : VonNeumannAlgebra H) ((A * B) 0 0) = _
          rw [show (A * B) 0 0 = A 0 0 * B 0 0 by
            change (CStarMatrix.ofMatrix.symm A * CStarMatrix.ofMatrix.symm B) 0 0 = _
            simp [Matrix.mul_apply], map_mul]
        map_add' := fun A B ↦ map_add (algebraMap ℂ (⊥ : VonNeumannAlgebra H)) (A 0 0) (B 0 0)
        map_smul' := fun c A ↦ by
          change algebraMap ℂ (⊥ : VonNeumannAlgebra H) (c * A 0 0) = _
          rw [map_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        map_star' := fun A ↦ Subtype.ext <| by
          change algebraMap ℂ (H →L[ℂ] H) (star (A 0 0)) = _
          simp [Algebra.algebraMap_eq_smul_one] }
    exact ⟨1, CompletelyPositiveMap.ofNonUnitalStarAlgHom e.toNonUnitalStarAlgHom,
      CompletelyPositiveMap.ofNonUnitalStarAlgHom e.symm.toNonUnitalStarAlgHom,
      CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _,
      CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _, map_one e, map_one e.symm,
      fun _ _ _ _ ↦ by simp [CompletelyPositiveMap.ofNonUnitalStarAlgHom_apply, hε]⟩
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    have : Subsingleton (⊥ : VonNeumannAlgebra H) := inferInstance
    refine ⟨0, 0, 0, CompletelyPositiveMap.isContractive_zero,
      CompletelyPositiveMap.isContractive_zero, by ext i; exact Fin.elim0 i,
      Subsingleton.elim _ _, fun x _ p _ ↦ ?_⟩
    change ‖⟪p.2, lp.ampliation ℕ 2 (((0 : (⊥ : VonNeumannAlgebra H)) : H →L[ℂ] H) -
      (x : H →L[ℂ] H)) p.1⟫_ℂ‖ < ε
    rw [show ((0 : (⊥ : VonNeumannAlgebra H)) : H →L[ℂ] H) - (x : H →L[ℂ] H) = 0 from
      Subsingleton.elim _ _, map_zero, zero_apply, inner_zero_right, norm_zero]; exact hε

/-- On $\mathbb{C}^1$, $\mathcal{B}(\mathbb{C}^1) = \top$ satisfies Schwartz Property P. -/
theorem hasSchwartzPropertyP_top_fin_one :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1))).HasSchwartzPropertyP := fun T ↦ by
  let b := EuclideanSpace.basisFun (Fin 1) ℂ
  have hT : T ∈ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1))).commutant := by
    rw [commutant_top, mem_bot]; refine ⟨(T (b 0)).ofLp 0, ContinuousLinearMap.ext fun v ↦ ?_⟩
    have hv : v = v.ofLp 0 • b 0 := by ext i; fin_cases i; simp [b, EuclideanSpace.basisFun_apply]
    conv_rhs => rw [hv, map_smul]
    ext i; fin_cases i; simp [Algebra.algebraMap_eq_smul_one, mul_comm]
  exact ⟨T, hT, subset_closure ⟨T, subset_convexHull ℝ _ ⟨1, one_mem _, by simp⟩, rfl⟩⟩

/-- On $\mathbb{C}^2$, $\mathcal{B}(\mathbb{C}^2) = \top$ satisfies Schwartz Property P via
averaging over the four Pauli unitaries $\{I, Z, X, Y\}$, yielding $\frac{1}{2}\mathrm{Tr}(T) I$. -/
theorem hasSchwartzPropertyP_top_fin_two :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).HasSchwartzPropertyP := by
  let H2 := EuclideanSpace ℂ (Fin 2)
  let mk (M : Matrix (Fin 2) (Fin 2) ℂ) : H2 →L[ℂ] H2 :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap
  have hmk_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) : mk (M * N) = mk M * mk N :=
    ContinuousLinearMap.ext fun _ ↦ by simp [mk, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hmk_star (M : Matrix (Fin 2) (Fin 2) ℂ) : mk Mᴴ = star (mk M) := by
    apply ContinuousLinearMap.coe_inj.mp
    rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_toLinearMap]
    exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  let P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ match k with
    | 0 => Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 0
    | 1 => Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 1 else -1) else 0
    | 2 => Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
    | 3 => Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0
  have hP_unit (k : Fin 4) : (P k)ᴴ * P k = 1 ∧ P k * (P k)ᴴ = 1 := by
    fin_cases k <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  let U (k : Fin 4) : (⊤ : VonNeumannAlgebra H2) := ⟨mk (P k), mem_top⟩
  have hU_unit (k : Fin 4) : U k ∈ unitary (⊤ : VonNeumannAlgebra H2) := Unitary.mem_iff.mpr
    ⟨Subtype.ext (by
        change star (mk (P k)) * mk (P k) = 1
        rw [← hmk_star, ← hmk_mul, (hP_unit k).1]; ext _; simp [mk]),
     Subtype.ext (by
        change mk (P k) * star (mk (P k)) = 1
        rw [← hmk_star, ← hmk_mul, (hP_unit k).2]; ext _; simp [mk])⟩
  intro T; let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.toEuclideanLin.symm T.toLinearMap
  have hmkA : mk A = T := ContinuousLinearMap.coe_inj.mp (Matrix.toEuclideanLin.apply_symm_apply _)
  let tr : ℂ := (1 / 2 : ℂ) * (A 0 0 + A 1 1)
  have hM_avg : ∑ k : Fin 4, (1 / 4 : ℂ) • (P k * A * (P k)ᴴ) =
      tr • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h4 (X : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
        (P 0 * X * (P 0)ᴴ + P 1 * X * (P 1)ᴴ + P 2 * X * (P 2)ᴴ + P 3 * X * (P 3)ᴴ) i j =
        if i = j then 2 * (X 0 0 + X 1 1) else 0 := by
      fin_cases i <;> fin_cases j <;>
        (simp [P, Matrix.mul_apply, Fin.sum_univ_two];
         ring_nf; simp [Complex.I_sq]) <;> ring
    ext i j; simp only [Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hij := h4 A i j; simp only [Matrix.add_apply] at hij
    have hsm : (1 / 4 : ℂ) * (P 0 * A * (P 0)ᴴ) i j + (1 / 4 : ℂ) * (P 1 * A * (P 1)ᴴ) i j +
        (1 / 4 : ℂ) * (P 2 * A * (P 2)ᴴ) i j + (1 / 4 : ℂ) * (P 3 * A * (P 3)ᴴ) i j =
        (1 / 4 : ℂ) * ((P 0 * A * (P 0)ᴴ) i j + (P 1 * A * (P 1)ᴴ) i j +
          (P 2 * A * (P 2)ᴴ) i j + (P 3 * A * (P 3)ᴴ) i j) := by ring
    rw [hsm, hij, Matrix.one_apply]; split_ifs
    · simp [tr]; ring
    · simp
  let S : H2 →L[ℂ] H2 := ∑ k : Fin 4, ((1 / 4 : ℝ) • ((U k).1 * T * star (U k).1))
  have hS_bot : S ∈ (⊤ : VonNeumannAlgebra H2).commutant := by
    rw [commutant_top, mem_bot]; refine ⟨tr, ?_⟩
    have hmk_sum : mk (∑ k : Fin 4, (1 / 4 : ℂ) • (P k * A * (P k)ᴴ)) = S := by
      have hlin (M N : Matrix (Fin 2) (Fin 2) ℂ) : mk (M + N) = mk M + mk N :=
        ContinuousLinearMap.ext fun _ ↦ by simp [mk]
      have hsc (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : mk (c • M) = c • mk M :=
        ContinuousLinearMap.ext fun _ ↦ by simp [mk]
      have hreal (X : H2 →L[ℂ] H2) : ((1 / 4 : ℂ) • X) = ((1 / 4 : ℝ) • X) := by
        rw [← Complex.coe_smul (1 / 4 : ℝ)]; norm_num
      simp only [S, U, Fin.sum_univ_four, hlin, hsc, hmk_mul, hmk_star, hmkA, hreal]
    rw [← hmk_sum, hM_avg]; ext v i
    simp [mk, Algebra.algebraMap_eq_smul_one]
  exact ⟨S, hS_bot, subset_closure ⟨S, (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ by norm_num)
    (by norm_num) (fun k _ ↦ subset_convexHull ℝ _ ⟨U k, hU_unit k, rfl⟩), rfl⟩⟩

/-- For every $n \in \mathbb{N}$, the matrix algebra $\mathcal{B}(\mathbb{C}^n) = \top$ is
semidiscrete. -/
theorem isSemidiscrete_top_euclideanSpace (n : ℕ) :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))).IsSemidiscrete := by
  let e := topEuclideanEquivMatrix n
  exact fun _ _ _ hε ↦ ⟨n,
    CompletelyPositiveMap.ofNonUnitalStarAlgHom e.toNonUnitalStarAlgHom,
    CompletelyPositiveMap.ofNonUnitalStarAlgHom e.symm.toNonUnitalStarAlgHom,
    CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _,
    CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _, map_one e, map_one e.symm,
    fun _ _ _ _ ↦ by simp [CompletelyPositiveMap.ofNonUnitalStarAlgHom_apply, hε]⟩

/-- **Base-case (under standard Lean axioms) witnesses ($n = 1$):** on $\mathbb{C}^1$, both `⊥` and
`⊤` satisfy
`IsInjective`, `IsAFD`, `IsSemidiscrete`, `HasSchwartzPropertyP`, and `commutant.IsInjective`. -/
theorem base_cases_injective_equivalences_fin_one :
    ((⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1))).IsInjective ∧
      (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1))).IsAFD ∧
      (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1))).IsSemidiscrete ∧
      (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1))).HasSchwartzPropertyP ∧
      (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1))).commutant.IsInjective) ∧
    ((⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1))).IsInjective ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1))).IsAFD ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1))).IsSemidiscrete ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1))).HasSchwartzPropertyP ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1))).commutant.IsInjective) :=
  ⟨⟨isInjective_bot, isAFD_bot, isSemidiscrete_bot, hasSchwartzPropertyP_bot,
      by rw [commutant_bot]; exact isInjective_top⟩,
    ⟨isInjective_top, isAFD_top_of_finiteDimensional, isSemidiscrete_top_euclideanSpace 1,
      hasSchwartzPropertyP_top_fin_one, by rw [commutant_top]; exact isInjective_bot⟩⟩

/-- **Base-case (under standard Lean axioms) witnesses ($n = 2$):** on $\mathbb{C}^2$, both `⊥` and
`⊤` satisfy
`IsInjective`, `IsAFD`, `IsSemidiscrete`, `HasSchwartzPropertyP`, and `commutant.IsInjective`. -/
theorem base_cases_injective_equivalences_fin_two :
    ((⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsInjective ∧
      (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsAFD ∧
      (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsSemidiscrete ∧
      (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).HasSchwartzPropertyP ∧
      (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).commutant.IsInjective) ∧
    ((⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsInjective ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsAFD ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsSemidiscrete ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).HasSchwartzPropertyP ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).commutant.IsInjective) :=
  ⟨⟨isInjective_bot, isAFD_bot, isSemidiscrete_bot, hasSchwartzPropertyP_bot,
      by rw [commutant_bot]; exact isInjective_top⟩,
    ⟨isInjective_top, isAFD_top_of_finiteDimensional, isSemidiscrete_top_euclideanSpace 2,
      hasSchwartzPropertyP_top_fin_two, by rw [commutant_top]; exact isInjective_bot⟩⟩

/-- **Under standard Lean axioms, non-injective separable factor sharpness witness
$L(\mathbb{F}_2)$:** acting on
$\ell^2(\mathbb{F}_2)$, $L(\mathbb{F}_2)$ is a separable factor that is not injective. -/
theorem freeGroupTwo_separable_factor_not_isInjective :
    SeparableSpace (lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2) ∧
      (groupVonNeumannAlgebra (FreeGroup (Fin 2))).IsFactor ∧
      ¬ (groupVonNeumannAlgebra (FreeGroup (Fin 2))).IsInjective :=
  ⟨freeGroupTwo_factor_sharpness.1, isFactor_groupVonNeumannAlgebra_freeGroup,
    freeGroupTwo_factor_sharpness.2.2.2.2.2⟩

/-- **Under standard Lean axioms, separability sharpness witness on $\ell^2(\mathbb{R})$:**
$\ell^2(\mathbb{R})$ is
non-separable, and $\mathcal{B}(\ell^2(\mathbb{R})) = \top$ is injective with injective commutant
$\bot$, yet fails `IsAFD`. -/
theorem nonSeparable_real_lp_injective_not_isAFD_sharpness :
    ¬ SeparableSpace (lp (fun _ : ℝ ↦ ℂ) 2) ∧
      (⊤ : VonNeumannAlgebra (lp (fun _ : ℝ ↦ ℂ) 2)).IsInjective ∧
      (⊤ : VonNeumannAlgebra (lp (fun _ : ℝ ↦ ℂ) 2)).commutant.IsInjective ∧
      ¬ (⊤ : VonNeumannAlgebra (lp (fun _ : ℝ ↦ ℂ) 2)).IsAFD := by
  have hnotsep : ¬ SeparableSpace (lp (fun _ : ℝ ↦ ℂ) 2) := fun hsep ↦ by
    obtain ⟨D, hDc, hDd⟩ := hsep.exists_countable_dense
    let e (r : ℝ) : lp (fun _ : ℝ ↦ ℂ) 2 := lp.single 2 r 1
    have hdist {r s : ℝ} (hrs : r ≠ s) : (1 : ℝ) ≤ dist (e r) (e s) := by
      rw [dist_eq_norm]
      have hle := lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) (e r - e s) r
      have hv : (e r - e s) r = 1 := by classical simp [e, lp.single_apply, hrs]
      rwa [hv, norm_one] at hle
    have hex (r : ℝ) : ∃ g ∈ D, dist g (e r) < (1 / 2 : ℝ) := by
      obtain ⟨g, hgD, hgd⟩ := Metric.mem_closure_iff.mp
        (by rw [hDd.closure_eq]; trivial : e r ∈ closure D) (1 / 2) (by norm_num)
      exact ⟨g, hgD, by rwa [dist_comm]⟩
    choose g hgD hgd using hex
    have hinj : Function.Injective (fun r : ℝ ↦ (⟨g r, hgD r⟩ : D)) := fun r s hrs ↦ by
      by_contra hne; have hgs : g r = g s := congrArg Subtype.val hrs
      have h1 := hgd r; rw [hgs] at h1
      have h2 : dist (e r) (e s) < 1 := (dist_triangle (e r) (g r) (e s)).trans_lt
        (by rw [dist_comm (e r), hgs]; linarith [h1, hgd s])
      linarith [hdist hne]
    have : Countable D := hDc.to_subtype; have : Countable ℝ := hinj.countable
    exact Cardinal.not_countable_real Set.countable_univ
  exact ⟨hnotsep, isInjective_top, by rw [commutant_top]; exact isInjective_bot,
    not_isAFD_top_of_not_separableSpace hnotsep⟩

end StandardAxioms

end

/-! ### Section 2: Property P, Semidiscreteness, Commutant Invariance, and TFAE -/

public section

section PropertyPAndSemidiscrete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma opNorm_le_one_of_star_mul_self {u : H →L[ℂ] H} (hu : star u * u = 1) : ‖u‖ ≤ 1 := by
  have hsq : ‖u‖ * ‖u‖ = ‖(1 : H →L[ℂ] H)‖ := by rw [← CStarRing.norm_star_mul_self, hu]
  have h1le : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  nlinarith [norm_nonneg u]

private lemma opNorm_conj_le_of_star_mul_self {u : H →L[ℂ] H} (hu : star u * u = 1)
    (T : H →L[ℂ] H) : ‖u * T * star u‖ ≤ ‖T‖ := by
  have hnu : ‖u‖ ≤ 1 := opNorm_le_one_of_star_mul_self hu
  calc ‖u * T * star u‖ ≤ ‖u * T‖ * ‖star u‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖u‖ * ‖T‖) * ‖u‖ := by
        rw [norm_star]
        exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖T‖) * 1 := by gcongr
    _ = ‖T‖ := by ring

private lemma isCompact_ultraweak_closedBall (r : ℝ) :
    IsCompact (ContinuousLinearMapUltraweak.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r) := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro 𝒰 h𝒰
  let toWOT : ContinuousLinearMapUltraweak ℂ H H → (H →WOT[ℂ] H) :=
    fun A ↦ ContinuousLinearMapWOT.ofCLM A.toCLM
  have hmem_wot : ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r ∈
      𝒰.map toWOT := by
    refine Ultrafilter.mem_map.mpr (Filter.mem_of_superset (le_principal_iff.mp h𝒰) ?_)
    rintro _ ⟨T, hT, rfl⟩; exact ⟨T, hT, rfl⟩
  obtain ⟨_, ⟨S, hS, rfl⟩, hw⟩ :=
    (ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall 0 r).ultrafilter_le_nhds _
      (le_principal_iff.mpr hmem_wot)
  refine ⟨ContinuousLinearMapUltraweak.ofCLM S, ⟨S, hS, rfl⟩, ?_⟩
  rw [← Filter.tendsto_id',
    ContinuousLinearMapUltraweak.tendsto_iff_tendsto_toWOT_of_eventually_norm_le (C := r) ?_]
  · rw [Ultrafilter.coe_map] at hw; exact hw
  · filter_upwards [le_principal_iff.mp h𝒰] with A ⟨T, hT, hAT⟩
    rw [← hAT]; simpa [Metric.mem_closedBall, dist_zero_right] using hT

private lemma compactSpace_unitary_of_finiteDimensional' (F : StarSubalgebra ℂ (H →L[ℂ] H))
    [FiniteDimensional ℂ F] : CompactSpace (unitary F) := by
  have _ : ProperSpace F := FiniteDimensional.proper ℂ F
  have hsub : (unitary F : Set F) ⊆ Metric.closedBall (0 : F) 1 := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact opNorm_le_one_of_star_mul_self (congrArg Subtype.val hu.1)
  exact isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : F) 1).of_isClosed_subset isClosed_unitary hsub)

private lemma exists_haar_avg_mem_closure_convexHull
    (F : StarSubalgebra ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ F]
    {M : VonNeumannAlgebra H} (hFM : (F : Set (H →L[ℂ] H)) ⊆ M) (T : H →L[ℂ] H) :
    ∃ A : H →L[ℂ] H, ‖A‖ ≤ ‖T‖ ∧ A ∈ (F : Set (H →L[ℂ] H)).centralizer ∧
      ContinuousLinearMapUltraweak.ofCLM A ∈
        closure (ContinuousLinearMapUltraweak.ofCLM ''
          convexHull ℝ {B : H →L[ℂ] H | ∃ u ∈ unitary M, B = u.1 * T * star u.1}) := by
  classical
  have _ : CompactSpace (unitary F) := compactSpace_unitary_of_finiteDimensional' F
  let G := unitary F
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have hμ_univ : μ Set.univ = 1 := by
    simpa only [TopologicalSpace.PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G)))
  have _ : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.one_lt_top⟩
  have _ : Measure.IsMulLeftInvariant μ := Measure.isMulLeftInvariant_haarMeasure _
  let act (u : G) : H →L[ℂ] H := u.1.1 * T * star u.1.1
  have hnorm_act (u : G) : ‖act u‖ ≤ ‖T‖ :=
    opNorm_conj_le_of_star_mul_self (congrArg Subtype.val u.2.1) T
  have hcont_val : Continuous fun u : G ↦ (u.1.1 : H →L[ℂ] H) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hcont_act_norm : Continuous act :=
    (hcont_val.mul continuous_const).mul (continuous_star.comp hcont_val)
  have hcont_inner (x y : H) : Continuous fun u : G ↦ ⟪x, act u y⟫_ℂ :=
    continuous_const.inner ((ContinuousLinearMap.apply ℂ H y).continuous.comp hcont_act_norm)
  have hint (x y : H) : Integrable (fun u : G ↦ ⟪x, act u y⟫_ℂ) μ :=
    (hcont_inner x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound (x y : H) : ‖∫ u : G, ⟪x, act u y⟫_ℂ ∂μ‖ ≤ ‖T‖ * ‖y‖ * ‖x‖ := by
    calc ‖∫ u : G, ⟪x, act u y⟫_ℂ ∂μ‖
        ≤ ∫ u : G, ‖⟪x, act u y⟫_ℂ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : G, ‖T‖ * ‖y‖ * ‖x‖ ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun u ↦ ?_)
          calc ‖⟪x, act u y⟫_ℂ‖ ≤ ‖x‖ * ‖act u y‖ := norm_inner_le_norm _ _
            _ ≤ ‖x‖ * (‖act u‖ * ‖y‖) :=
                mul_le_mul_of_nonneg_left ((act u).le_opNorm y) (norm_nonneg _)
            _ ≤ ‖x‖ * (‖T‖ * ‖y‖) := by gcongr; exact hnorm_act u
            _ = ‖T‖ * ‖y‖ * ‖x‖ := by ring
      _ = (μ Set.univ).toReal * (‖T‖ * ‖y‖ * ‖x‖) := by simp [Measure.real]
      _ = ‖T‖ * ‖y‖ * ‖x‖ := by simp [hμ_univ]
  let φ_func (y : H) : StrongDual ℂ H := LinearMap.mkContinuous
    { toFun := fun x ↦ starRingEnd ℂ (∫ u : G, ⟪x, act u y⟫_ℂ ∂μ)
      map_add' := fun x₁ x₂ ↦ by
        have hadd : (fun u : G ↦ ⟪x₁ + x₂, act u y⟫_ℂ) =
            (fun u : G ↦ ⟪x₁, act u y⟫_ℂ + ⟪x₂, act u y⟫_ℂ) := by
          ext u; exact inner_add_left x₁ x₂ _
        rw [hadd, integral_add (hint x₁ y) (hint x₂ y), map_add]
      map_smul' := fun c x ↦ by
        have hsm : (fun u : G ↦ ⟪c • x, act u y⟫_ℂ) =
            (fun u : G ↦ starRingEnd ℂ c * ⟪x, act u y⟫_ℂ) := by
          ext u; exact inner_smul_left x (act u y) c
        rw [hsm, integral_const_mul, map_mul, Complex.conj_conj]
        simp only [RingHom.id_apply, smul_eq_mul] }
    (‖T‖ * ‖y‖) fun x ↦ by
      change ‖starRingEnd ℂ (∫ u : G, ⟪x, act u y⟫_ℂ ∂μ)‖ ≤ ‖T‖ * ‖y‖ * ‖x‖
      rw [RCLike.norm_conj]; exact hbound x y
  have hA_norm_pt (y : H) : ‖(InnerProductSpace.toDual ℂ H).symm (φ_func y)‖ ≤ ‖T‖ * ‖y‖ := by
    rw [(InnerProductSpace.toDual ℂ H).symm.norm_map]
    exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  let A : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun y ↦ (InnerProductSpace.toDual ℂ H).symm (φ_func y)
      map_add' := fun y₁ y₂ ↦ ext_inner_right ℂ fun x ↦ by
        rw [inner_add_left]
        have h (w : H) : ⟪(InnerProductSpace.toDual ℂ H).symm (φ_func w), x⟫_ℂ =
            starRingEnd ℂ (∫ u : G, ⟪x, act u w⟫_ℂ ∂μ) := by
          have h0 := congrArg (fun f : StrongDual ℂ H ↦ f x)
            ((InnerProductSpace.toDual ℂ H).apply_symm_apply (φ_func w))
          rwa [InnerProductSpace.toDual_apply_apply] at h0
        rw [h, h, h]
        have hadd : (fun u : G ↦ ⟪x, act u (y₁ + y₂)⟫_ℂ) =
            (fun u : G ↦ ⟪x, act u y₁⟫_ℂ + ⟪x, act u y₂⟫_ℂ) := by
          ext u; rw [map_add, inner_add_right]
        rw [hadd, integral_add (hint x y₁) (hint x y₂), map_add]
      map_smul' := fun c y ↦ ext_inner_right ℂ fun x ↦ by
        rw [RingHom.id_apply, inner_smul_left]
        have h (w : H) : ⟪(InnerProductSpace.toDual ℂ H).symm (φ_func w), x⟫_ℂ =
            starRingEnd ℂ (∫ u : G, ⟪x, act u w⟫_ℂ ∂μ) := by
          have h0 := congrArg (fun f : StrongDual ℂ H ↦ f x)
            ((InnerProductSpace.toDual ℂ H).apply_symm_apply (φ_func w))
          rwa [InnerProductSpace.toDual_apply_apply] at h0
        rw [h, h]
        have hsm : (fun u : G ↦ ⟪x, act u (c • y)⟫_ℂ) =
            (fun u : G ↦ c * ⟪x, act u y⟫_ℂ) := by
          ext u; rw [map_smul, inner_smul_right]
        rw [hsm, integral_const_mul, map_mul] }
    ‖T‖ hA_norm_pt
  have hA_inner (x y : H) : ⟪x, A y⟫_ℂ = ∫ u : G, ⟪x, act u y⟫_ℂ ∂μ := by
    have h0 : ⟪A y, x⟫_ℂ = starRingEnd ℂ (∫ u : G, ⟪x, act u y⟫_ℂ ∂μ) := by
      have h := congrArg (fun f : StrongDual ℂ H ↦ f x)
        ((InnerProductSpace.toDual ℂ H).apply_symm_apply (φ_func y))
      rwa [InnerProductSpace.toDual_apply_apply] at h
    rw [← inner_conj_symm, h0, Complex.conj_conj]
  refine ⟨A, LinearMap.mkContinuous_norm_le _ (norm_nonneg T) hA_norm_pt, ?_, ?_⟩
  · rw [Set.mem_centralizer_iff]
    intro a ha
    have hF_closed : IsClosed (F : Set (H →L[ℂ] H)) := F.toSubmodule.isClosed_of_finiteDimensional
    let _ : CStarAlgebra F := StarSubalgebra.cstarAlgebra F (h_closed := hF_closed)
    obtain ⟨us, cs, ha_sum, -⟩ := CStarAlgebra.exists_sum_four_unitary (⟨a, ha⟩ : F)
    have hcomm_u (v : G) : v.1.1 * A = A * v.1.1 := by
      have hv1 : star v.1.1 * v.1.1 = 1 := congrArg Subtype.val v.2.1
      have hconj : v.1.1 * A * star v.1.1 = A :=
        ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ by
          change ⟪x, v.1.1 (A (star v.1.1 y))⟫_ℂ = ⟪x, A y⟫_ℂ
          rw [ContinuousLinearMap.star_eq_adjoint,
            ← ContinuousLinearMap.adjoint_inner_left v.1.1 _ _, hA_inner, hA_inner]
          have hfn : (fun u : G ↦ ⟪v.1.1.adjoint x, act u (v.1.1.adjoint y)⟫_ℂ) =
              fun u : G ↦ ⟪x, act (v * u) y⟫_ℂ := by
            ext u
            have hvu : (v * u).1.1 = v.1.1 * u.1.1 := rfl
            have hvus : star (v * u).1.1 = star u.1.1 * star v.1.1 := by rw [hvu, star_mul]
            change _ = ⟪x, (v.1.1 * u.1.1) (T (star (v * u).1.1 y))⟫_ℂ
            rw [mul_apply_eq_comp, hvus, mul_apply_eq_comp,
              ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_adjoint,
              ContinuousLinearMap.star_eq_adjoint]
            rfl
          rw [hfn]
          exact MeasureTheory.integral_mul_left_eq_self (μ := μ) (fun w : G ↦ ⟪x, act w y⟫_ℂ) v
      calc v.1.1 * A = (v.1.1 * A) * (star v.1.1 * v.1.1) := by rw [hv1, mul_one]
        _ = (v.1.1 * A * star v.1.1) * v.1.1 := by simp only [mul_assoc]
        _ = A * v.1.1 := by rw [hconj]
    have ha_eq : a = ∑ i : Fin 4, cs i • (us i : F).1 := by
      have h1 := congrArg (fun x : F ↦ (x : H →L[ℂ] H)) ha_sum
      simpa using h1
    rw [ha_eq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm]
    exact congrArg (cs i • ·) (hcomm_u (us i))
  · let Orb : Set (H →L[ℂ] H) :=
      {B : H →L[ℂ] H | ∃ u ∈ unitary M, B = u.1 * T * star u.1}
    have hA_norm_clos : A ∈ closure (convexHull ℝ Orb) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let V (u : G) : Set G := {v : G | ‖act v - act u‖ < ε / 2}
      have hV_open (u : G) : IsOpen (V u) :=
        isOpen_lt (continuous_norm.comp (hcont_act_norm.sub continuous_const)) continuous_const
      have hcov : (Set.univ : Set G) ⊆ ⋃ u : G, V u := fun u _ ↦
        Set.mem_iUnion.mpr ⟨u, by simpa [V] using half_pos hε⟩
      obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV_open hcov
      let m := s.card
      let u : Fin m → G := fun i ↦ (s.equivFin.symm i).1
      have hcov_fin : ∀ g : G, ∃ i : Fin m, g ∈ V (u i) := fun g ↦ by
        obtain ⟨v, hv_s, hgv⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ g))
        exact ⟨s.equivFin ⟨v, hv_s⟩, by simpa [u] using hgv⟩
      let B (i : Fin m) : Set G := V (u i) \ ⋃ j ∈ Finset.univ.filter (· < i), V (u j)
      have hB_meas (i : Fin m) : MeasurableSet (B i) :=
        (hV_open (u i)).measurableSet.diff <|
          Finset.measurableSet_biUnion _ fun j _ ↦ (hV_open (u j)).measurableSet
      have hB_sub (i : Fin m) : B i ⊆ V (u i) := Set.sdiff_subset
      have hB_disj : Pairwise (Function.onFun Disjoint B) := fun i j hij ↦ by
        rw [Function.onFun, Set.disjoint_left]
        intro g hgi hgj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hgj.2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
            hgi.1⟩)
        · exact hgi.2 (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
            hgj.1⟩)
      have hB_union : ⋃ i : Fin m, B i = Set.univ := by
        ext g
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        let t : Finset (Fin m) := Finset.univ.filter fun k ↦ g ∈ V (u k)
        have ht_ne : t.Nonempty := by
          obtain ⟨k, hk⟩ := hcov_fin g
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
        let i₀ := t.min' ht_ne
        refine ⟨i₀, (Finset.mem_filter.mp (t.min'_mem ht_ne)).2, ?_⟩
        intro hmem
        obtain ⟨j, hj_lt, hgj⟩ := Set.mem_iUnion₂.mp hmem
        have hj_t : j ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgj⟩
        exact not_lt_of_ge (t.min'_le j hj_t) (Finset.mem_filter.mp hj_lt).2
      let w (i : Fin m) : ℝ := (μ (B i)).toReal
      have hw_nn (i : Fin m) : 0 ≤ w i := ENNReal.toReal_nonneg
      have hw_sum : ∑ i : Fin m, w i = 1 := by
        have hμ_sum : ∑ i : Fin m, μ (B i) = 1 := by
          rw [← hμ_univ, ← hB_union, measure_iUnion hB_disj hB_meas, tsum_fintype]
        have hfin : ∀ i ∈ (Finset.univ : Finset (Fin m)), μ (B i) ≠ ⊤ := fun i _ ↦
          measure_ne_top μ (B i)
        rw [← ENNReal.toReal_sum hfin, hμ_sum, ENNReal.toReal_one]
      let S : H →L[ℂ] H := ∑ i : Fin m, w i • act (u i)
      have hS_mem : S ∈ convexHull ℝ Orb := by
        refine (convex_convexHull ℝ Orb).sum_mem (fun i _ ↦ hw_nn i) hw_sum fun i _ ↦
          subset_convexHull ℝ Orb ?_
        let ui : M := ⟨(u i).1.1, hFM (u i).1.2⟩
        have hui : ui ∈ unitary M := Unitary.mem_iff.mpr
          ⟨Subtype.ext (congrArg (fun x : F ↦ (x : H →L[ℂ] H)) (u i).2.1),
           Subtype.ext (congrArg (fun x : F ↦ (x : H →L[ℂ] H)) (u i).2.2)⟩
        exact ⟨ui, hui, rfl⟩
      have hinner_diff (x y : H) : ‖⟪x, (A - S) y⟫_ℂ‖ ≤ (ε / 2) * ‖x‖ * ‖y‖ := by
        have hS_in : ⟪x, S y⟫_ℂ = ∑ i : Fin m, ∫ _ in B i, ⟪x, act (u i) y⟫_ℂ ∂μ := by
          have hSy : S y = ∑ i : Fin m, w i • act (u i) y := by
            simpa only [S, ContinuousLinearMap.apply_apply, smul_apply] using
              map_sum (ContinuousLinearMap.apply ℂ H y) (fun i : Fin m ↦ w i • act (u i))
                Finset.univ
          rw [hSy, inner_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Complex.coe_smul, inner_smul_right, setIntegral_const, Measure.real,
            Complex.real_smul]
        have hA_in : ⟪x, A y⟫_ℂ = ∑ i : Fin m, ∫ g in B i, ⟪x, act g y⟫_ℂ ∂μ := by
          rw [hA_inner, ← setIntegral_univ, ← hB_union]
          exact integral_iUnion_fintype hB_meas hB_disj fun i ↦ (hint x y).integrableOn
        have hdiff : ⟪x, (A - S) y⟫_ℂ =
            ∑ i : Fin m, ∫ g in B i, ⟪x, (act g - act (u i)) y⟫_ℂ ∂μ := by
          rw [sub_apply, inner_sub_right, hA_in, hS_in, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← integral_sub (hint x y).integrableOn (integrableOn_const (measure_ne_top μ _))]
          refine setIntegral_congr_fun (hB_meas i) fun g _ ↦ ?_
          rw [sub_apply, inner_sub_right]
        rw [hdiff]
        calc ‖∑ i : Fin m, ∫ g in B i, ⟪x, (act g - act (u i)) y⟫_ℂ ∂μ‖
            ≤ ∑ i : Fin m, ‖∫ g in B i, ⟪x, (act g - act (u i)) y⟫_ℂ ∂μ‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin m, ∫ g in B i, ‖⟪x, (act g - act (u i)) y⟫_ℂ‖ ∂μ :=
              Finset.sum_le_sum fun i _ ↦ norm_integral_le_integral_norm _
          _ ≤ ∑ i : Fin m, ∫ _ in B i, (ε / 2) * ‖x‖ * ‖y‖ ∂μ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hcont_d : Continuous fun g : G ↦ ‖⟪x, (act g - act (u i)) y⟫_ℂ‖ :=
                (continuous_const.inner ((ContinuousLinearMap.apply ℂ H y).continuous.comp
                  (hcont_act_norm.sub continuous_const))).norm
              refine setIntegral_mono_on
                (hcont_d.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).integrableOn
                (integrableOn_const (measure_ne_top μ _)) (hB_meas i) fun g hg ↦ ?_
              have hlt : ‖act g - act (u i)‖ < ε / 2 := hB_sub i hg
              calc ‖⟪x, (act g - act (u i)) y⟫_ℂ‖
                  ≤ ‖x‖ * ‖(act g - act (u i)) y‖ := norm_inner_le_norm _ _
                _ ≤ ‖x‖ * (‖act g - act (u i)‖ * ‖y‖) :=
                    mul_le_mul_of_nonneg_left ((act g - act (u i)).le_opNorm y) (norm_nonneg _)
                _ ≤ ‖x‖ * ((ε / 2) * ‖y‖) := by gcongr
                _ = (ε / 2) * ‖x‖ * ‖y‖ := by ring
          _ = ∑ i : Fin m, w i * ((ε / 2) * ‖x‖ * ‖y‖) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [setIntegral_const, Measure.real, smul_eq_mul]
          _ = (∑ i : Fin m, w i) * ((ε / 2) * ‖x‖ * ‖y‖) := (Finset.sum_mul _ _ _).symm
          _ = (ε / 2) * ‖x‖ * ‖y‖ := by rw [hw_sum, one_mul]
      have hnorm_le : ‖A - S‖ ≤ ε / 2 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun y ↦ ?_
        have hsq : ‖(A - S) y‖ ^ 2 ≤ (ε / 2) * ‖(A - S) y‖ * ‖y‖ := by
          simpa [inner_self_eq_norm_sq_to_K] using hinner_diff ((A - S) y) y
        nlinarith [norm_nonneg ((A - S) y), mul_nonneg (half_pos hε).le (norm_nonneg y)]
      refine ⟨S, hS_mem, ?_⟩
      rw [dist_eq_norm]
      linarith
    exact image_closure_subset_closure_image ContinuousLinearMapUltraweak.continuous_ofCLM
      ⟨A, hA_norm_clos, rfl⟩

/-- Every approximately finite-dimensional concrete von Neumann algebra satisfies Schwartz
Property P (on any complex Hilbert space `H`). -/
theorem IsAFD.hasSchwartzPropertyP {M : VonNeumannAlgebra H} (hM : M.IsAFD) :
    M.HasSchwartzPropertyP := by
  classical
  obtain ⟨F, hmono, hfin, hadj⟩ := hM
  intro T
  have hFM (n : ℕ) : (F n : Set (H →L[ℂ] H)) ⊆ M :=
    hadj ▸ (Set.subset_iUnion (fun k ↦ (F k : Set (H →L[ℂ] H))) n).trans (subset_adjoin _)
  have hex (n : ℕ) : ∃ A : H →L[ℂ] H, ‖A‖ ≤ ‖T‖ ∧ A ∈ (F n : Set (H →L[ℂ] H)).centralizer ∧
      ContinuousLinearMapUltraweak.ofCLM A ∈
        closure (ContinuousLinearMapUltraweak.ofCLM ''
          convexHull ℝ {B : H →L[ℂ] H | ∃ u ∈ unitary M, B = u.1 * T * star u.1}) := by
    have _ := hfin n
    exact exists_haar_avg_mem_closure_convexHull (F n) (hFM n) T
  choose A hA_norm hA_cent hA_mem using hex
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let K : Set (ContinuousLinearMapUltraweak ℂ H H) :=
    ContinuousLinearMapUltraweak.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) ‖T‖
  have hmemK : K ∈ 𝒰.map (fun n ↦ ContinuousLinearMapUltraweak.ofCLM (A n)) :=
    Ultrafilter.mem_map.mpr <| Eventually.of_forall fun n ↦
      ⟨A n, mem_closedBall_zero_iff.mpr (hA_norm n), rfl⟩
  obtain ⟨_, ⟨S, -, rfl⟩, hS_lim⟩ :=
    (isCompact_ultraweak_closedBall ‖T‖).ultrafilter_le_nhds _ (le_principal_iff.mpr hmemK)
  have hS_tend : Tendsto (fun n ↦ ContinuousLinearMapUltraweak.ofCLM (A n)) (𝒰 : Filter ℕ)
      (𝓝 (ContinuousLinearMapUltraweak.ofCLM S)) := by
    rwa [Ultrafilter.coe_map] at hS_lim
  have hS_comm : S ∈ M.commutant := by
    rw [← hadj, ← SetLike.mem_coe, coe_commutant_adjoin, Set.mem_centralizer_iff]
    intro a ha
    have ha_mem : ∃ m, a ∈ F m := by
      rcases ha with ha | ha
      · exact Set.mem_iUnion.mp ha
      · rcases Set.mem_iUnion.mp (show star a ∈ ⋃ n, (F n : Set (H →L[ℂ] H)) from ha) with ⟨m, hm⟩
        exact ⟨m, star_star a ▸ star_mem hm⟩
    rcases ha_mem with ⟨m, hm⟩
    have h1 : Tendsto (fun n ↦ ContinuousLinearMapUltraweak.ofCLM a *
        ContinuousLinearMapUltraweak.ofCLM (A n)) (𝒰 : Filter ℕ)
        (𝓝 (ContinuousLinearMapUltraweak.ofCLM a * ContinuousLinearMapUltraweak.ofCLM S)) :=
      ((continuous_const_mul (ContinuousLinearMapUltraweak.ofCLM a)).tendsto _).comp hS_tend
    have h2 : Tendsto (fun n ↦ ContinuousLinearMapUltraweak.ofCLM (A n) *
        ContinuousLinearMapUltraweak.ofCLM a) (𝒰 : Filter ℕ)
        (𝓝 (ContinuousLinearMapUltraweak.ofCLM S * ContinuousLinearMapUltraweak.ofCLM a)) :=
      ((continuous_mul_const (ContinuousLinearMapUltraweak.ofCLM a)).tendsto _).comp hS_tend
    have hev : ∀ᶠ n in (𝒰 : Filter ℕ),
        ContinuousLinearMapUltraweak.ofCLM a * ContinuousLinearMapUltraweak.ofCLM (A n) =
        ContinuousLinearMapUltraweak.ofCLM (A n) * ContinuousLinearMapUltraweak.ofCLM a := by
      refine h𝒰_le (Filter.eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩)
      exact ContinuousLinearMapUltraweak.toCLM_injective
        (Set.mem_centralizer_iff.mp (hA_cent n) a (hmono hn hm))
    exact congrArg ContinuousLinearMapUltraweak.toCLM (tendsto_nhds_unique (h1.congr' hev) h2)
  exact ⟨S, hS_comm, isClosed_closure.mem_of_tendsto hS_tend (Eventually.of_forall hA_mem)⟩

/-- **Schwartz (1963) / Tomiyama:** if a concrete von Neumann algebra `M` has Schwartz Property P,
then its commutant `M'` is injective (on any complex Hilbert space `H`). -/
theorem HasSchwartzPropertyP.isInjective_commutant {M : VonNeumannAlgebra H}
    (hP : M.HasSchwartzPropertyP) : M.commutant.IsInjective := by
  classical
  let Ball (T : H →L[ℂ] H) :=
    { A : ContinuousLinearMapUltraweak ℂ H H // ‖A.toCLM‖ ≤ ‖T‖ }
  have hBall_compact (T : H →L[ℂ] H) : CompactSpace (Ball T) := by
    have heq : { A : ContinuousLinearMapUltraweak ℂ H H | ‖A.toCLM‖ ≤ ‖T‖ } =
        ContinuousLinearMapUltraweak.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) ‖T‖ := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun h ↦ ⟨A.toCLM, h, rfl⟩, by rintro ⟨B, hB, rfl⟩; exact hB⟩
    exact isCompact_iff_compactSpace.mp (heq ▸ isCompact_ultraweak_closedBall ‖T‖)
  let _ (T : H →L[ℂ] H) : CompactSpace (Ball T) := hBall_compact T
  let P := ∀ T : H →L[ℂ] H, Ball T
  let F_op (f : P) (T : H →L[ℂ] H) : H →L[ℂ] H := (f T).1.toCLM
  have hcont_eval (T : H →L[ℂ] H) : Continuous fun f : P ↦ (f T).1 :=
    continuous_subtype_val.comp (continuous_apply T)
  have hnorm_conj (u : unitary M) (T : H →L[ℂ] H) : ‖u.1.1 * T * star u.1.1‖ ≤ ‖T‖ :=
    opNorm_conj_le_of_star_mul_self
      (congrArg (fun x : M ↦ (x : H →L[ℂ] H)) (Unitary.coe_star_mul_self u)) T
  let avgOp {n : ℕ} (w : Fin n → ℝ) (u : Fin n → unitary M) (T : H →L[ℂ] H) : H →L[ℂ] H :=
    ∑ i : Fin n, w i • ((u i).1.1 * T * star (u i).1.1)
  have havg_norm {n : ℕ} (w : Fin n → ℝ) (u : Fin n → unitary M)
      (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (T : H →L[ℂ] H) :
      ‖avgOp w u T‖ ≤ ‖T‖ := by
    calc ‖∑ i : Fin n, w i • ((u i).1.1 * T * star (u i).1.1)‖
        ≤ ∑ i : Fin n, ‖w i • ((u i).1.1 * T * star (u i).1.1)‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, w i * ‖(u i).1.1 * T * star (u i).1.1‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hw_nn i)]
      _ ≤ ∑ i : Fin n, w i * ‖T‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hnorm_conj (u i) T) (hw_nn i)
      _ = (∑ i : Fin n, w i) * ‖T‖ := (Finset.sum_mul _ _ _).symm
      _ = ‖T‖ := by rw [hw_sum, one_mul]
  let mkConv {n : ℕ} (w : Fin n → ℝ) (u : Fin n → unitary M)
      (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) : P :=
    fun T ↦ ⟨ContinuousLinearMapUltraweak.ofCLM (avgOp w u T), havg_norm w u hw_nn hw_sum T⟩
  let 𝒮 : Set P :=
    { f | ∃ (n : ℕ) (w : Fin n → ℝ) (u : Fin n → unitary M)
      (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1), f = mkConv w u hw_nn hw_sum }
  let Sbar : Set P := closure 𝒮
  have hSbar_cpt : IsCompact Sbar := isClosed_closure.isCompact
  have hSbar_add {f} (hf : f ∈ Sbar) (T₁ T₂ : H →L[ℂ] H) :
      F_op f (T₁ + T₂) = F_op f T₁ + F_op f T₂ := by
    have hcl : IsClosed {g : P | (g (T₁ + T₂)).1 = (g T₁).1 + (g T₂).1} :=
      isClosed_eq (hcont_eval _) ((hcont_eval _).add (hcont_eval _))
    have hsub : 𝒮 ⊆ {g : P | (g (T₁ + T₂)).1 = (g T₁).1 + (g T₂).1} := by
      rintro _ ⟨n, w, u, hw_nn, hw_sum, rfl⟩
      exact ContinuousLinearMapUltraweak.toCLM_injective <| by
        change avgOp w u (T₁ + T₂) = avgOp w u T₁ + avgOp w u T₂
        simp only [avgOp, mul_add, add_mul, smul_add, Finset.sum_add_distrib]
    exact congrArg ContinuousLinearMapUltraweak.toCLM (closure_minimal hsub hcl hf)
  have hSbar_smul {f} (hf : f ∈ Sbar) (c : ℂ) (T : H →L[ℂ] H) :
      F_op f (c • T) = c • F_op f T := by
    have hcl : IsClosed {g : P | (g (c • T)).1 = c • (g T).1} :=
      isClosed_eq (hcont_eval _) ((hcont_eval _).const_smul c)
    have hsub : 𝒮 ⊆ {g : P | (g (c • T)).1 = c • (g T).1} := by
      rintro _ ⟨n, w, u, hw_nn, hw_sum, rfl⟩
      exact ContinuousLinearMapUltraweak.toCLM_injective <| by
        change avgOp w u (c • T) = c • avgOp w u T
        simp only [avgOp, mul_smul_comm, smul_mul_assoc, smul_comm _ c, Finset.smul_sum]
    exact congrArg ContinuousLinearMapUltraweak.toCLM (closure_minimal hsub hcl hf)
  have hSbar_one {f} (hf : f ∈ Sbar) : F_op f 1 = 1 := by
    have hcl : IsClosed {g : P | (g 1).1 = 1} := isClosed_eq (hcont_eval 1) continuous_const
    have hsub : 𝒮 ⊆ {g : P | (g 1).1 = 1} := by
      rintro _ ⟨n, w, u, hw_nn, hw_sum, rfl⟩
      exact ContinuousLinearMapUltraweak.toCLM_injective <| by
        change avgOp w u 1 = 1
        have hmul (i : Fin n) : ((u i).1.1 : H →L[ℂ] H) * 1 * star (u i).1.1 = 1 := by
          rw [mul_one]
          exact congrArg (fun x : M ↦ (x : H →L[ℂ] H)) (Unitary.coe_mul_star_self (u i))
        simp only [avgOp, hmul, ← Finset.sum_smul, hw_sum, one_smul]
    exact congrArg ContinuousLinearMapUltraweak.toCLM (closure_minimal hsub hcl hf)
  have hSbar_mul_left {f} (hf : f ∈ Sbar) {b : H →L[ℂ] H} (hb : b ∈ M.commutant)
      (T : H →L[ℂ] H) : F_op f (b * T) = b * F_op f T := by
    have hcl : IsClosed {g : P | (g (b * T)).1 =
        ContinuousLinearMapUltraweak.ofCLM b * (g T).1} :=
      isClosed_eq (hcont_eval _)
        ((continuous_const_mul (ContinuousLinearMapUltraweak.ofCLM b)).comp (hcont_eval _))
    have hsub : 𝒮 ⊆ {g : P | (g (b * T)).1 =
        ContinuousLinearMapUltraweak.ofCLM b * (g T).1} := by
      rintro _ ⟨n, w, u, hw_nn, hw_sum, rfl⟩
      exact ContinuousLinearMapUltraweak.toCLM_injective <| by
        change avgOp w u (b * T) = b * avgOp w u T
        simp only [avgOp, Finset.mul_sum, mul_smul_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcomm : b * (u i).1.1 = (u i).1.1 * b :=
          (mem_commutant_iff.mp hb (u i).1.1 (u i).1.2).symm
        congr 1
        calc (u i).1.1 * (b * T) * star (u i).1.1
            = ((u i).1.1 * b) * T * star (u i).1.1 := by simp only [mul_assoc]
          _ = (b * (u i).1.1) * T * star (u i).1.1 := by rw [hcomm]
          _ = b * ((u i).1.1 * T * star (u i).1.1) := by simp only [mul_assoc]
    exact congrArg ContinuousLinearMapUltraweak.toCLM (closure_minimal hsub hcl hf)
  have hSbar_mul_right {f} (hf : f ∈ Sbar) {b : H →L[ℂ] H} (hb : b ∈ M.commutant)
      (T : H →L[ℂ] H) : F_op f (T * b) = F_op f T * b := by
    have hcl : IsClosed {g : P | (g (T * b)).1 =
        (g T).1 * ContinuousLinearMapUltraweak.ofCLM b} :=
      isClosed_eq (hcont_eval _)
        ((continuous_mul_const (ContinuousLinearMapUltraweak.ofCLM b)).comp (hcont_eval _))
    have hsub : 𝒮 ⊆ {g : P | (g (T * b)).1 =
        (g T).1 * ContinuousLinearMapUltraweak.ofCLM b} := by
      rintro _ ⟨n, w, u, hw_nn, hw_sum, rfl⟩
      exact ContinuousLinearMapUltraweak.toCLM_injective <| by
        change avgOp w u (T * b) = avgOp w u T * b
        simp only [avgOp, Finset.sum_mul, smul_mul_assoc]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcomm : b * star (u i).1.1 = star (u i).1.1 * b :=
          (mem_commutant_iff.mp hb (star (u i).1.1) (star_mem (u i).1.2)).symm
        congr 1
        calc (u i).1.1 * (T * b) * star (u i).1.1
            = (u i).1.1 * T * (b * star (u i).1.1) := by simp only [mul_assoc]
          _ = (u i).1.1 * T * (star (u i).1.1 * b) := by rw [hcomm]
          _ = ((u i).1.1 * T * star (u i).1.1) * b := by simp only [mul_assoc]
    exact congrArg ContinuousLinearMapUltraweak.toCLM (closure_minimal hsub hcl hf)
  have hSbar_fix {f} (hf : f ∈ Sbar) {b : H →L[ℂ] H} (hb : b ∈ M.commutant) : F_op f b = b := by
    simpa [mul_one, hSbar_one hf] using hSbar_mul_left hf hb 1
  have hcont_inner_op (T : H →L[ℂ] H) (ξ η : H) :
      Continuous fun g : P ↦ ⟪ξ, F_op g T η⟫_ℂ := by
    have h1 : Continuous fun A : ContinuousLinearMapUltraweak ℂ H H ↦ ⟪ξ, A.toCLM η⟫_ℂ := by
      refine (ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply
        (lp.single 2 0 η) (lp.single 2 0 ξ)).congr fun A ↦ ?_
      simp [lp.inner_single_left]
    exact h1.comp (hcont_eval T)
  have hSbar_nonneg {f} (hf : f ∈ Sbar) {T : H →L[ℂ] H} (hT : 0 ≤ T) : 0 ≤ F_op f T := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_iff_complex] at hT ⊢
    intro ξ
    have hcont_re : Continuous fun g : P ↦ ⟪F_op g T ξ, ξ⟫_ℂ :=
      (continuous_star.comp (hcont_inner_op T ξ ξ)).congr fun g ↦ inner_conj_symm _ _
    have hcl : IsClosed {g : P | ((⟪F_op g T ξ, ξ⟫_ℂ).re : ℂ) = ⟪F_op g T ξ, ξ⟫_ℂ ∧
        0 ≤ (⟪F_op g T ξ, ξ⟫_ℂ).re} :=
      (isClosed_eq (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hcont_re))
        hcont_re).inter (isClosed_le continuous_const (Complex.continuous_re.comp hcont_re))
    have hsub : 𝒮 ⊆ {g : P | ((⟪F_op g T ξ, ξ⟫_ℂ).re : ℂ) = ⟪F_op g T ξ, ξ⟫_ℂ ∧
        0 ≤ (⟪F_op g T ξ, ξ⟫_ℂ).re} := by
      rintro _ ⟨n, w, u, hw_nn, hw_sum, rfl⟩
      have havg : avgOp w u T ξ = ∑ i : Fin n, w i • ((u i).1.1 * T * star (u i).1.1) ξ := by
        simpa only [avgOp, ContinuousLinearMap.apply_apply, smul_apply] using
          map_sum (ContinuousLinearMap.apply ℂ H ξ)
            (fun i : Fin n ↦ w i • ((u i).1.1 * T * star (u i).1.1)) Finset.univ
      have hval : ⟪avgOp w u T ξ, ξ⟫_ℂ =
          ∑ i : Fin n, (w i : ℂ) * ⟪T (star (u i).1.1 ξ), star (u i).1.1 ξ⟫_ℂ := by
        rw [havg, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]
        congr 1
        rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint]
      change ((⟪avgOp w u T ξ, ξ⟫_ℂ).re : ℂ) = ⟪avgOp w u T ξ, ξ⟫_ℂ ∧
        0 ≤ (⟪avgOp w u T ξ, ξ⟫_ℂ).re
      rw [hval]
      refine ⟨?_, ?_⟩
      · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, Complex.ofReal_sum, Complex.ofReal_mul]
        exact Finset.sum_congr rfl fun i _ ↦ congrArg ((w i : ℂ) * ·) (hT (star (u i).1.1 ξ)).1
      · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero]
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (hT (star (u i).1.1 ξ)).2
    exact closure_minimal hsub hcl hf
  let compP (f g : P) : P := fun T ↦ ⟨(f (F_op g T)).1, (f (F_op g T)).2.trans (g T).2⟩
  have h𝒮_comp {f g} (hf : f ∈ 𝒮) (hg : g ∈ 𝒮) : compP f g ∈ 𝒮 := by
    rcases hf with ⟨n₁, w₁, u₁, hw₁, hs₁, rfl⟩
    rcases hg with ⟨n₂, w₂, u₂, hw₂, hs₂, rfl⟩
    let e : Fin n₁ × Fin n₂ ≃ Fin (n₁ * n₂) := finProdFinEquiv
    let w (k : Fin (n₁ * n₂)) : ℝ := w₁ (e.symm k).1 * w₂ (e.symm k).2
    let u (k : Fin (n₁ * n₂)) : unitary M := u₁ (e.symm k).1 * u₂ (e.symm k).2
    have hw_nn (k : Fin (n₁ * n₂)) : 0 ≤ w k := mul_nonneg (hw₁ _) (hw₂ _)
    have hw_sum : ∑ k : Fin (n₁ * n₂), w k = 1 := by
      rw [← e.sum_comp, Fintype.sum_prod_type]
      simp only [w, Equiv.symm_apply_apply, ← Finset.mul_sum, hs₂, mul_one, hs₁]
    refine ⟨n₁ * n₂, w, u, hw_nn, hw_sum, funext fun T ↦ Subtype.ext <|
      ContinuousLinearMapUltraweak.toCLM_injective ?_⟩
    change avgOp w₁ u₁ (avgOp w₂ u₂ T) = avgOp w u T
    dsimp only [avgOp]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum,
      smul_smul, w, u, Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change (w₁ i * w₂ j) • ((u₁ i).1.1 * ((u₂ j).1.1 * T * star (u₂ j).1.1) * star (u₁ i).1.1) =
      (w₁ i * w₂ j) • ((u₁ i).1.1 * (u₂ j).1.1 * T * star ((u₁ i).1.1 * (u₂ j).1.1))
    rw [star_mul]; simp only [mul_assoc]
  have hSbar_comp_left {f g} (hf : f ∈ 𝒮) (hg : g ∈ Sbar) : compP f g ∈ Sbar := by
    have hcont : Continuous fun x : P ↦ compP f x := by
      rcases hf with ⟨n, w, u, hw_nn, hw_sum, rfl⟩
      refine continuous_pi fun T ↦ Continuous.subtype_mk ?_ _
      have heq : (fun x : P ↦ (compP (mkConv w u hw_nn hw_sum) x T).1) =
          fun x : P ↦ ∑ i : Fin n, (w i : ℂ) • (ContinuousLinearMapUltraweak.ofCLM (u i).1.1 *
            (x T).1 * ContinuousLinearMapUltraweak.ofCLM (star (u i).1.1)) := by
        funext x; exact ContinuousLinearMapUltraweak.toCLM_injective <| by
          change avgOp w u (F_op x T) = ContinuousLinearMapUltraweak.addEquiv _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change w i • ((u i).1.1 * F_op x T * star (u i).1.1) =
            ((w i : ℂ) • (ContinuousLinearMapUltraweak.ofCLM (u i).1.1 * (x T).1 *
              ContinuousLinearMapUltraweak.ofCLM (star (u i).1.1))).toCLM
          rw [ContinuousLinearMapUltraweak.toCLM_smul, ContinuousLinearMapUltraweak.toCLM_mul,
            ContinuousLinearMapUltraweak.toCLM_mul, Complex.coe_smul]
      rw [heq]
      refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
      exact (((continuous_mul_const _).comp
        ((continuous_const_mul _).comp (hcont_eval T)))).const_smul (w i : ℂ)
    exact closure_minimal (t := (fun x : P ↦ compP f x) ⁻¹' Sbar)
      (fun x hx ↦ subset_closure (h𝒮_comp hf hx)) (isClosed_closure.preimage hcont) hg
  have hSbar_comp {f g} (hf : f ∈ Sbar) (hg : g ∈ Sbar) : compP f g ∈ Sbar := by
    have hcont : Continuous fun x : P ↦ compP x g :=
      continuous_pi fun T ↦ (hcont_eval (F_op g T)).subtype_mk _
    exact closure_minimal (t := (fun x : P ↦ compP x g) ⁻¹' Sbar)
      (fun x hx ↦ hSbar_comp_left hx hg) (isClosed_closure.preimage hcont) hf
  have hhit_one (T : H →L[ℂ] H) : ∃ f ∈ Sbar, F_op f T ∈ M.commutant := by
    obtain ⟨S, hS_comm, hS_mem⟩ := hP T
    let C_T : Set (H →L[ℂ] H) := {A | ∃ f ∈ 𝒮, F_op f T = A}
    have hC_conv : Convex ℝ C_T := by
      rintro A₁ ⟨_, ⟨n₁, w₁, u₁, hw₁, hs₁, rfl⟩, rfl⟩ A₂ ⟨_, ⟨n₂, w₂, u₂, hw₂, hs₂, rfl⟩, rfl⟩
        a b ha hb hab
      let w : Fin (n₁ + n₂) → ℝ := Fin.addCases (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j)
      let u : Fin (n₁ + n₂) → unitary M := Fin.addCases u₁ u₂
      have hw_nn (k : Fin (n₁ + n₂)) : 0 ≤ w k := by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · simpa [w] using mul_nonneg ha (hw₁ i)
        · simpa [w] using mul_nonneg hb (hw₂ j)
      have hw_sum : ∑ k : Fin (n₁ + n₂), w k = 1 := by
        rw [Fin.sum_univ_add]
        simp only [w, Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, hs₁, hs₂, mul_one,
          hab]
      refine ⟨mkConv w u hw_nn hw_sum, ⟨n₁ + n₂, w, u, hw_nn, hw_sum, rfl⟩, ?_⟩
      change avgOp w u T = a • avgOp w₁ u₁ T + b • avgOp w₂ u₂ T
      dsimp only [avgOp]
      rw [Fin.sum_univ_add]
      simp only [w, u, Fin.addCases_left, Fin.addCases_right, mul_smul, Finset.smul_sum]
    have hOrb_sub : {A : H →L[ℂ] H | ∃ u ∈ unitary M, A = u.1 * T * star u.1} ⊆ C_T := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨mkConv (fun _ : Fin 1 ↦ 1) (fun _ ↦ ⟨u, hu⟩) (fun _ ↦ zero_le_one) (by simp),
        ⟨1, fun _ ↦ 1, fun _ ↦ ⟨u, hu⟩, fun _ ↦ zero_le_one, by simp, rfl⟩, ?_⟩
      simp [F_op, mkConv, avgOp]
    have himg_sub : ContinuousLinearMapUltraweak.ofCLM ''
        convexHull ℝ {A : H →L[ℂ] H | ∃ u ∈ unitary M, A = u.1 * T * star u.1} ⊆
        (fun f : P ↦ (f T).1) '' Sbar := by
      rintro _ ⟨A, hA, rfl⟩
      obtain ⟨f, hf𝒮, hfA⟩ := convexHull_min hOrb_sub hC_conv hA
      exact ⟨f, subset_closure hf𝒮, ContinuousLinearMapUltraweak.toCLM_injective hfA⟩
    have himg_closed : IsClosed ((fun f : P ↦ (f T).1) '' Sbar) :=
      (hSbar_cpt.image (hcont_eval T)).isClosed
    obtain ⟨f, hfSbar, hfS⟩ := closure_minimal himg_sub himg_closed hS_mem
    have hfeq : F_op f T = S := congrArg ContinuousLinearMapUltraweak.toCLM hfS
    exact ⟨f, hfSbar, hfeq.symm ▸ hS_comm⟩
  have hfin_hit (F : Finset (H →L[ℂ] H)) : ∃ f ∈ Sbar, ∀ T ∈ F, F_op f T ∈ M.commutant := by
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨mkConv (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (by simp),
        subset_closure ⟨1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, rfl⟩,
        fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | @insert T₀ F _ ih =>
      obtain ⟨f₁, hf₁, hF₁⟩ := ih
      obtain ⟨f₂, hf₂, hT₀⟩ := hhit_one (F_op f₁ T₀)
      refine ⟨compP f₂ f₁, hSbar_comp hf₂ hf₁, fun T hT ↦ ?_⟩
      rcases Finset.mem_insert.mp hT with rfl | hTF
      · exact hT₀
      · change F_op f₂ (F_op f₁ T) ∈ M.commutant
        rw [hSbar_fix hf₂ (hF₁ T hTF)]
        exact hF₁ T hTF
  let K (T : H →L[ℂ] H) : Set P := {f : P | F_op f T ∈ M.commutant}
  have hK_closed (T : H →L[ℂ] H) : IsClosed (K T) := by
    have heq : K T = ⋂ a : M, {f : P | ContinuousLinearMapUltraweak.ofCLM a.1 * (f T).1 =
        (f T).1 * ContinuousLinearMapUltraweak.ofCLM a.1} := by
      ext f
      simp only [K, Set.mem_ofPred_eq, Set.mem_iInter, mem_commutant_iff, Subtype.forall]
      refine ⟨fun h a ha ↦ ContinuousLinearMapUltraweak.toCLM_injective (h a ha),
        fun h a ha ↦ congrArg ContinuousLinearMapUltraweak.toCLM (h a ha)⟩
    rw [heq]
    exact isClosed_iInter fun a ↦ isClosed_eq
      ((continuous_const_mul (ContinuousLinearMapUltraweak.ofCLM a.1)).comp (hcont_eval T))
      ((continuous_mul_const (ContinuousLinearMapUltraweak.ofCLM a.1)).comp (hcont_eval T))
  have hnonempty : (Sbar ∩ ⋂ T : H →L[ℂ] H, K T).Nonempty := by
    by_contra hempty
    have hdisj : Disjoint Sbar (⋂ T : H →L[ℂ] H, K T) :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hempty)
    obtain ⟨F, hF_disj⟩ := hSbar_cpt.elim_finite_subfamily_closed K hK_closed hdisj
    obtain ⟨f, hfS, hfF⟩ := hfin_hit F
    exact Set.disjoint_left.mp hF_disj hfS (Set.mem_iInter₂.mpr hfF)
  obtain ⟨f, hfSbar, hf_comm⟩ := hnonempty
  have hf_mem (T : H →L[ℂ] H) : F_op f T ∈ M.commutant := Set.mem_iInter.mp hf_comm T
  rw [isInjective_iff_nonempty_subtype]
  exact ⟨{
    toPositiveLinearMap := PositiveLinearMap.mk₀
      { toFun := fun T ↦ ⟨F_op f T, hf_mem T⟩
        map_add' := fun T₁ T₂ ↦ Subtype.ext (hSbar_add hfSbar T₁ T₂)
        map_smul' := fun c T ↦ Subtype.ext (hSbar_smul hfSbar c T) }
      fun _ hT ↦ by rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero]; exact hSbar_nonneg hfSbar hT
    map_one' := Subtype.ext (hSbar_one hfSbar)
    map_mul_left' := fun b T ↦ Subtype.ext (hSbar_mul_left hfSbar b.2 T)
    map_mul_right' := fun T b ↦ Subtype.ext (hSbar_mul_right hfSbar b.2 T) }⟩

/-- Every concrete von Neumann algebra with Schwartz Property P is injective. -/
theorem HasSchwartzPropertyP.isInjective {M : VonNeumannAlgebra H}
    (hP : M.HasSchwartzPropertyP) : M.IsInjective :=
  (connes_injective_commutant_iff_proof M).mpr hP.isInjective_commutant

/-- Every semidiscrete concrete von Neumann algebra is injective. -/
theorem IsSemidiscrete.isInjective {M : VonNeumannAlgebra H}
    (hS : M.IsSemidiscrete) : M.IsInjective :=
  HasUltraweakCPAP.isInjective hS

end PropertyPAndSemidiscrete

/-- **Commutant invariance of injectivity** (Connes 1976; Choi–Effros 1977; Tomiyama): a concrete
von Neumann algebra `M : VonNeumannAlgebra H` is injective iff `M.commutant` is injective. -/
theorem connes_injective_commutant_iff.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : M.IsInjective ↔ M.commutant.IsInjective :=
  connes_injective_commutant_iff_proof M

/-- **Extended Connes–Haagerup–Choi–Effros–Lance–Schwartz equivalences** (Connes 1976;
Choi–Effros 1977; Effros–Lance 1977; Schwartz 1963; Haagerup 1987): on any separable complex
Hilbert space `H`, a concrete von Neumann algebra `M : VonNeumannAlgebra H` is injective iff it is
approximately finite-dimensional, iff it is semidiscrete, iff it satisfies Schwartz Property P, iff
its commutant `M.commutant` is injective. -/
theorem connes_injective_tfae.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] (M : VonNeumannAlgebra H) :
    List.TFAE [M.IsInjective, M.IsAFD, M.IsSemidiscrete, M.HasSchwartzPropertyP,
      M.commutant.IsInjective] := by
  tfae_have 1 ↔ 2 := connes_haagerup_isInjective_iff_isAFD M
  tfae_have 1 ↔ 3 := isInjective_iff_hasUltraweakCPAP M
  tfae_have 2 → 4 := IsAFD.hasSchwartzPropertyP
  tfae_have 4 → 5 := HasSchwartzPropertyP.isInjective_commutant
  tfae_have 1 ↔ 5 := connes_injective_commutant_iff M
  tfae_finish

/-! ### Section 3: Structural Consequences -/

section ExtendedConnesCorollaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For every nontrivial type `α`, the free group factor $L(\mathbb{F}_\alpha)$ on
$\ell^2(\mathbb{F}_\alpha)$ is neither semidiscrete nor satisfies Schwartz Property P. -/
theorem not_isSemidiscrete_and_not_hasSchwartzPropertyP_groupVonNeumannAlgebra_freeGroup
    {α : Type*} [Nontrivial α] :
    ¬ (groupVonNeumannAlgebra (FreeGroup α)).IsSemidiscrete ∧
      ¬ (groupVonNeumannAlgebra (FreeGroup α)).HasSchwartzPropertyP :=
  ⟨fun h ↦ not_isInjective_groupVonNeumannAlgebra_freeGroup h.isInjective,
   fun h ↦ not_isInjective_groupVonNeumannAlgebra_freeGroup h.isInjective⟩

/-- Every abelian concrete von Neumann algebra ($M \le M'$) on any Hilbert space is injective,
and is AFD whenever `H` is separable. -/
theorem isInjective_and_isAFD_of_isAbelian {M : VonNeumannAlgebra H}
    (hM : M ≤ M.commutant) : M.IsInjective ∧ (SeparableSpace H → M.IsAFD) :=
  let hI := (connes_injective_commutant_iff M).mpr (isInjective_commutant_of_isAbelian hM)
  ⟨hI, fun _ ↦ (connes_haagerup_isInjective_iff_isAFD M).mp hI⟩

/-- **Corners and full fundamental group of the hyperfinite Type $\mathrm{II}_1$ factor:** for any
separable injective Type $\mathrm{II}_1$ factor $(M, D)$, every nonzero $*$-projection $p \in M$
satisfies $p M p \cong M$, and consequently $\mathcal{F}(M, D) = (0, \infty)$. -/
theorem corner_starAlgEquiv_and_fundamentalGroup_of_isInjective_typeII1 [SeparableSpace H]
    {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞} (hM : M.IsInjective)
    (hT : StarProjection.IsTypeII1Factor M D) :
    (∀ (p : M) (hp : IsStarProjection p), p ≠ 0 →
        Nonempty (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp) ≃⋆ₐ[ℂ] M)) ∧
      fundamentalGroup D = Set.Ioi (0 : ℝ) := by
  have hcorner : ∀ (p : M) (hp : IsStarProjection p), p ≠ 0 →
      Nonempty (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp) ≃⋆ₐ[ℂ] M) :=
    fun p hp hp0 ↦ by
      have : SeparableSpace (cornerSubspace p.1) := separableSpace_cornerSubspace p.1
      exact connes_injective_typeII1_factor_unique
        (hM.cornerVonNeumannAlgebra p.2 (isStarProjection_coe hp)) hM
        (isTypeII1Factor_cornerVonNeumannAlgebra hT hp hp0) hT
  have hmk {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) : ∃ (p : M) (hp : IsStarProjection p),
      D p = ENNReal.ofReal s ∧
        Nonempty (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp) ≃⋆ₐ[ℂ] M) := by
    obtain ⟨p, hp, hDp⟩ := StarProjection.mem_dimensionRange_iff.mp
      (show ENNReal.ofReal s ∈ StarProjection.dimensionRange M D by
        rw [hT.2.2.2, StarProjection.mem_typeII1Range_iff]; exact ENNReal.ofReal_le_one.mpr hs1)
    have hp0 : p ≠ 0 := fun h0 ↦ by
      rw [h0, hT.2.2.1.apply_zero] at hDp; exact (ENNReal.ofReal_pos.mpr hs0).ne' hDp.symm
    exact ⟨p, hp, hDp, hcorner p hp hp0⟩
  refine ⟨hcorner, ?_⟩
  ext t; rw [mem_fundamentalGroup_iff, Set.mem_Ioi]
  exact ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, fun ht1 ↦ hmk ht ht1,
    fun ht1 ↦ hmk (inv_pos.mpr ht) (inv_le_one_of_one_le₀ ht1.le)⟩⟩

/-- **Subfactor dichotomy for the hyperfinite Type $\mathrm{II}_1$ factor:** any Type
$\mathrm{II}_1$ subfactor $N \le M$ admitting a conditional expectation from a separable injective
Type $\mathrm{II}_1$ factor `M` is injective, AFD, and $*$-isomorphic to `M`. -/
theorem subfactor_starAlgEquiv_of_isInjective_typeII1 [SeparableSpace H]
    {N M : VonNeumannAlgebra H} (hNM : N ≤ M)
    (hE : Nonempty (CStarConditionalExpectation (inclusion hNM)))
    (hM : M.IsInjective) {DN : N → ℝ≥0∞} {DM : M → ℝ≥0∞}
    (hTN : StarProjection.IsTypeII1Factor N DN) (hTM : StarProjection.IsTypeII1Factor M DM) :
    N.IsInjective ∧ N.IsAFD ∧ Nonempty (N ≃⋆ₐ[ℂ] M) := by
  have hN : N.IsInjective := IsInjective.of_conditionalExpectation hNM hM hE
  exact ⟨hN, (connes_haagerup_isInjective_iff_isAFD N).mp hN,
    connes_injective_typeII1_factor_unique hN hM hTN hTM⟩

end ExtendedConnesCorollaries

/-- **Commuting join of injective von Neumann algebras & McDuff uniqueness:** on separable `H`,
commuting injective subalgebras $N_1 \le N_2'$ generate an injective AFD join $N_1 \sqcup N_2$;
moreover, if $M = N_1 \sqcup N_2$ is a Type $\mathrm{II}_1$ factor, then $M$ is $*$-isomorphic to
any separable injective Type $\mathrm{II}_1$ factor `R`. -/
theorem commuting_injective_sup_and_typeII1_starAlgEquiv.{u, v}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {N₁ N₂ : VonNeumannAlgebra H} (h₁ : N₁.IsInjective) (h₂ : N₂.IsInjective)
    (hcomm : N₁ ≤ N₂.commutant) :
    ((N₁ ⊔ N₂).IsInjective ∧ (N₁ ⊔ N₂).IsAFD) ∧
      ∀ {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        [SeparableSpace K] {M : VonNeumannAlgebra H} {R : VonNeumannAlgebra K},
        M = N₁ ⊔ N₂ → R.IsInjective →
        ∀ {DM : M → ℝ≥0∞} {DR : R → ℝ≥0∞},
          StarProjection.IsTypeII1Factor M DM → StarProjection.IsTypeII1Factor R DR →
          M.IsInjective ∧ M.IsAFD ∧ Nonempty (M ≃⋆ₐ[ℂ] R) := by
  have hafd : (N₁ ⊔ N₂).IsAFD :=
    ((connes_haagerup_isInjective_iff_isAFD N₁).mp h₁).sup_commuting
      ((connes_haagerup_isInjective_iff_isAFD N₂).mp h₂) hcomm
  have hinj : (N₁ ⊔ N₂).IsInjective := (connes_haagerup_isInjective_iff_isAFD _).mpr hafd
  refine ⟨⟨hinj, hafd⟩, fun {K} _ _ _ _ {M R} hMeq hR {DM DR} hTM hTR ↦ ?_⟩
  subst hMeq
  exact ⟨hinj, hafd, connes_injective_typeII1_factor_unique hinj hR hTM hTR⟩

end

end VonNeumannAlgebra
