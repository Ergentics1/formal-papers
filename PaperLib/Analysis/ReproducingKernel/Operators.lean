module

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace
public import PaperLib.Analysis.ReproducingKernel.Berezin
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Reproducing

/-!
# Unbounded Multiplication, Composition Operators, and Occupation Kernels on Scalar RKHSs

This module develops general operator-theoretic infrastructure for scalar reproducing kernel
Hilbert spaces (`RKHS 𝕜 H X 𝕜` over `RCLike 𝕜`), together with canonical instantiations, kernel
continuity theorems, and operator benchmarks on `TauCeti.HardySpace`:

1. **Scalar reproducing kernel vectors (`RKHS.scalarKerFun`)**: reproducing inner-product
   identities, diagonal squared-norm identity, and equivalence between continuity of
   `RKHS.scalarKerFun H` and `RKHS.kerFun H`.
2. **Maximal unbounded multiplication and Koopman composition operators (`RKHS.mulPMap`,
   `RKHS.compPMap`)**: graph characterizations, closedness as partially defined linear operators,
   membership of scalar reproducing kernels in the adjoint domain, and adjoint eigenvalue /
   Perron–Frobenius pushforward formulas on densely defined domains.
3. **Trajectory Bochner occupation kernels (`RKHS.bochnerOccupationKernel`)**: Bochner interval
   integrals of scalar reproducing kernels along trajectories `θ : ℝ → X`, trajectory evaluation
   integrability, reproducing inner-product formulas, boundedness of trajectory integration
   functionals, uniqueness characterizations, and constant-trajectory evaluations.
4. **Hardy space RKHS instance and kernel continuity (`TauCeti.HardySpace`)**: canonical scalar
   `RKHS` structure over `Metric.ball (0 : ℂ) 1`, norm continuity of both the Szegő reproducing
   kernel `TauCeti.HardySpace.reproducingKernel` and all generalized derivative kernels
   `TauCeti.HardySpace.genSzegoKernel`, and positive/negative operator benchmarks.

## Main declarations

- Scalar kernel API (`RKHS`): `RKHS.scalarKerFun`, `RKHS.scalarKerFun_def`,
  `RKHS.inner_scalarKerFun_left`, `RKHS.inner_scalarKerFun_right`, `RKHS.scalarKerFun_apply`,
  `RKHS.norm_scalarKerFun_sq`, `RKHS.continuous_scalarKerFun_iff`.
- Unbounded multiplication operators (`RKHS`): `RKHS.mulPMap`, `RKHS.mem_mulPMap_domain_iff`,
  `RKHS.mulPMap_apply_apply`, `RKHS.mulPMap_apply_eq_iff`, `RKHS.mem_mulPMap_graph_iff`,
  `RKHS.isClosed_mulPMap`, `RKHS.scalarKerFun_mem_adjoint_mulPMap_domain`,
  `RKHS.adjoint_mulPMap_scalarKerFun`.
- Unbounded Koopman / composition operators (`RKHS`): `RKHS.compPMap`,
  `RKHS.mem_compPMap_domain_iff`, `RKHS.compPMap_apply_apply`, `RKHS.compPMap_apply_eq_iff`,
  `RKHS.mem_compPMap_graph_iff`, `RKHS.isClosed_compPMap`,
  `RKHS.scalarKerFun_mem_adjoint_compPMap_domain`, `RKHS.adjoint_compPMap_scalarKerFun`,
  `RKHS.compPMap_id_domain`, `RKHS.compPMap_id_apply`.
- Trajectory Bochner occupation kernels (`RKHS`): `RKHS.bochnerOccupationKernel`,
  `RKHS.bochnerOccupationKernel_def`, `RKHS.intervalIntegrable_eval_of_intervalIntegrable`,
  `RKHS.inner_bochnerOccupationKernel_of_intervalIntegrable`,
  `RKHS.inner_bochnerOccupationKernel_right_of_intervalIntegrable`,
  `RKHS.norm_intervalIntegral_le_of_intervalIntegrable`, `RKHS.eq_bochnerOccupationKernel_iff`,
  `RKHS.intervalIntegrable_scalarKerFun_of_continuousOn`,
  `RKHS.intervalIntegrable_eval_of_continuousOn`, `RKHS.inner_bochnerOccupationKernel`,
  `RKHS.inner_bochnerOccupationKernel_right`, `RKHS.norm_intervalIntegral_le_of_continuousOn`,
  `RKHS.eq_bochnerOccupationKernel_iff_of_continuousOn`, `RKHS.bochnerOccupationKernel_const`.
- Hardy space RKHS & continuity (`TauCeti.HardySpace`): `TauCeti.HardySpace.coe_apply_ball`,
  `TauCeti.HardySpace.scalarKerFun_eq_reproducingKernel`, `TauCeti.HardySpace.kernel_apply_one`,
  `TauCeti.HardySpace.continuous_genSzegoKernel`,
  `TauCeti.HardySpace.continuous_reproducingKernel`,
  `TauCeti.HardySpace.bochnerOccupationKernel_const`, `TauCeti.HardySpace.compPMap_id_domain`,
  `TauCeti.HardySpace.compPMap_id_apply`, `TauCeti.HardySpace.mulPMap_subtypeVal_domain`,
  `TauCeti.HardySpace.mulPMap_subtypeVal_apply`,
  `TauCeti.HardySpace.sub_hardyBasis_mem_mulPMap_invOneSub_domain`,
  `TauCeti.HardySpace.hardyBasis_zero_notMem_mulPMap_invOneSub_domain`,
  `TauCeti.HardySpace.mulPMap_invOneSub_domain_ne_top` (using `TauCeti.HardySpace.instRKHS`
  from `PaperLib.Analysis.ReproducingKernel.Berezin`).
-/

public noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ComplexConjugate InnerProductSpace LinearPMap

namespace RKHS

/-! ### Section 1: Scalar Reproducing Kernel Vectors -/

section ScalarKerFun

variable (H : Type*) {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [RKHS 𝕜 H X 𝕜]

/-- The scalar reproducing kernel vector `k_x := RKHS.kerFun H x 1` at `x : X` in a scalar
reproducing kernel Hilbert space `H` over `𝕜`. -/
def scalarKerFun (x : X) : H :=
  RKHS.kerFun H x 1

/-- Definitional unfolding of `RKHS.scalarKerFun`. -/
theorem scalarKerFun_def (x : X) : scalarKerFun H x = RKHS.kerFun H x 1 := by
  rfl

variable {H} in
/-- Reproducing identity `⟪scalarKerFun H x, f⟫_𝕜 = f x` in the left inner-product slot. -/
@[simp, grind =]
theorem inner_scalarKerFun_left (x : X) (f : H) : ⟪scalarKerFun H x, f⟫_𝕜 = f x := by
  simp [scalarKerFun]

variable {H} in
/-- Conjugate reproducing identity `⟪f, scalarKerFun H x⟫_𝕜 = starRingEnd 𝕜 (f x)` in the right
inner-product slot. -/
@[simp, grind =]
theorem inner_scalarKerFun_right (f : H) (x : X) :
    ⟪f, scalarKerFun H x⟫_𝕜 = starRingEnd 𝕜 (f x) := by
  simp [scalarKerFun]

/-- Pointwise evaluation `scalarKerFun H y x = RKHS.kernel H x y 1` of a scalar reproducing kernel
vector. -/
@[simp, grind =]
theorem scalarKerFun_apply (y x : X) : scalarKerFun H y x = RKHS.kernel H x y 1 := by
  simp [scalarKerFun]

/-- Diagonal squared-norm identity `‖scalarKerFun H x‖ ^ 2 = ‖RKHS.kernel H x x 1‖`. -/
theorem norm_scalarKerFun_sq (x : X) : ‖scalarKerFun H x‖ ^ 2 = ‖RKHS.kernel H x x 1‖ := by
  have hself : ⟪scalarKerFun H x, scalarKerFun H x⟫_𝕜 = RKHS.kernel H x x 1 := by
    rw [inner_scalarKerFun_left, scalarKerFun_apply]
  have hnorm := congrArg norm hself
  rwa [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at hnorm

/-- Continuity of `scalarKerFun H : X → H` is equivalent to continuity of `RKHS.kerFun H`. -/
theorem continuous_scalarKerFun_iff [TopologicalSpace X] :
    Continuous (scalarKerFun H) ↔ Continuous (RKHS.kerFun H) := by
  constructor
  · intro h
    have heq : RKHS.kerFun H = fun x ↦
        (ContinuousLinearMap.id 𝕜 𝕜).smulRight (scalarKerFun H x) := by
      ext x
      simp [scalarKerFun]
    rw [heq]
    exact (ContinuousLinearMap.smulRightL 𝕜 𝕜 H (ContinuousLinearMap.id 𝕜 𝕜)).continuous.comp h
  · intro h
    exact ((ContinuousLinearMap.apply 𝕜 H (1 : 𝕜)).continuous).comp h

end ScalarKerFun

/-! ### Section 2: Unbounded Multiplication Operators -/

section MulPMap

variable (H : Type*) {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [RKHS 𝕜 H X 𝕜]

private def mulPMapDomain (f : X → 𝕜) : Submodule 𝕜 H where
  carrier := {g : H | ∃ h : H, ∀ x : X, h x = f x * g x}
  zero_mem' := ⟨0, fun x ↦ by simp⟩
  add_mem' := by
    rintro g₁ g₂ ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
    exact ⟨h₁ + h₂, fun x ↦ by simp [hh₁ x, hh₂ x, mul_add]⟩
  smul_mem' := by
    rintro c g ⟨h, hh⟩
    exact ⟨c • h, fun x ↦ by simp [hh x, mul_left_comm]⟩

/-- The maximal unbounded multiplication operator `M_f` on a scalar RKHS `H` associated to a symbol
`f : X → 𝕜`, with domain `{g : H | ∃ h : H, ∀ x : X, h x = f x * g x}` and pointwise action
`(M_f g) x = f x * g x`. -/
def mulPMap (f : X → 𝕜) : H →ₗ.[𝕜] H where
  domain := mulPMapDomain H f
  toFun :=
    { toFun := fun g ↦ Classical.choose g.2
      map_add' := fun g₁ g₂ ↦ RKHS.ext fun x ↦ by
        have h₁₂ : (Classical.choose (g₁ + g₂).2 : H) x =
            f x * ((g₁ + g₂ : mulPMapDomain H f) : H) x :=
          Classical.choose_spec (g₁ + g₂).2 x
        have h₁ : (Classical.choose g₁.2 : H) x = f x * (g₁ : H) x :=
          Classical.choose_spec g₁.2 x
        have h₂ : (Classical.choose g₂.2 : H) x = f x * (g₂ : H) x :=
          Classical.choose_spec g₂.2 x
        rw [RKHS.coe_add, Pi.add_apply, h₁₂, h₁, h₂, Submodule.coe_add, RKHS.coe_add,
          Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ RKHS.ext fun x ↦ by
        have hcg : (Classical.choose (c • g).2 : H) x = f x * ((c • g : mulPMapDomain H f) : H) x :=
          Classical.choose_spec (c • g).2 x
        have hg : (Classical.choose g.2 : H) x = f x * (g : H) x :=
          Classical.choose_spec g.2 x
        rw [RingHom.id_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hcg, hg,
          Submodule.coe_smul, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm] }

variable {H} in
/-- Membership characterization for the domain of `RKHS.mulPMap`. -/
@[simp, grind =]
theorem mem_mulPMap_domain_iff {f : X → 𝕜} {g : H} :
    g ∈ (mulPMap H f).domain ↔ ∃ h : H, ∀ x : X, h x = f x * g x := by
  rfl

variable {H} in
/-- Pointwise evaluation formula `(mulPMap H f g) x = f x * (g : H) x` on `(mulPMap H f).domain`. -/
@[simp, grind =]
theorem mulPMap_apply_apply {f : X → 𝕜} (g : (mulPMap H f).domain) (x : X) :
    mulPMap H f g x = f x * (g : H) x :=
  Classical.choose_spec g.2 x

variable {H} in
/-- Uniqueness characterization of the output of `RKHS.mulPMap`. -/
theorem mulPMap_apply_eq_iff {f : X → 𝕜} (g : (mulPMap H f).domain) (h : H) :
    mulPMap H f g = h ↔ ∀ x : X, h x = f x * (g : H) x := by
  constructor
  · rintro rfl x
    exact mulPMap_apply_apply g x
  · intro hh
    exact RKHS.ext fun x ↦ (mulPMap_apply_apply g x).trans (hh x).symm

variable {H} in
/-- Pointwise characterization of the graph of `RKHS.mulPMap`. -/
theorem mem_mulPMap_graph_iff {f : X → 𝕜} {p : H × H} :
    p ∈ (mulPMap H f).graph ↔ ∀ x : X, p.2 x = f x * p.1 x := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨g, hg₁, hg₂⟩ x
    rw [← hg₂, ← hg₁, mulPMap_apply_apply]
  · intro hp
    have hp₁ : p.1 ∈ (mulPMap H f).domain := mem_mulPMap_domain_iff.mpr ⟨p.2, hp⟩
    exact ⟨⟨p.1, hp₁⟩, rfl, (mulPMap_apply_eq_iff ⟨p.1, hp₁⟩ p.2).mpr hp⟩

/-- Every maximal multiplication operator `mulPMap H f` on a scalar RKHS is closed. -/
theorem isClosed_mulPMap (f : X → 𝕜) : (mulPMap H f).IsClosed := by
  change _root_.IsClosed ((mulPMap H f).graph : Set (H × H))
  have hgraph : ((mulPMap H f).graph : Set (H × H)) =
      ⋂ x : X, {p : H × H | p.2 x = f x * p.1 x} := by
    ext p
    simp only [SetLike.mem_coe, mem_mulPMap_graph_iff, mem_iInter, mem_ofPred_eq]
  rw [hgraph]
  refine isClosed_iInter fun x ↦ isClosed_eq ?_ ?_
  · exact (RKHS.continuous_eval_const x).comp continuous_snd
  · exact continuous_const.mul ((RKHS.continuous_eval_const x).comp continuous_fst)

/-- Every scalar reproducing kernel vector `scalarKerFun H x` belongs to the adjoint domain of
`mulPMap H f`. -/
theorem scalarKerFun_mem_adjoint_mulPMap_domain [CompleteSpace H] (f : X → 𝕜) (x : X) :
    scalarKerFun H x ∈ (mulPMap H f)†.domain := by
  refine LinearPMap.mem_adjoint_domain_of_exists (scalarKerFun H x)
    ⟨starRingEnd 𝕜 (f x) • scalarKerFun H x, fun g ↦ ?_⟩
  rw [inner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply,
    inner_scalarKerFun_left, inner_scalarKerFun_left, mulPMap_apply_apply]

variable {H} in
/-- When `mulPMap H f` is densely defined, its adjoint acts on `scalarKerFun H x` with eigenvalue
`starRingEnd 𝕜 (f x)`. -/
theorem adjoint_mulPMap_scalarKerFun [CompleteSpace H] {f : X → 𝕜}
    (hd : Dense ((mulPMap H f).domain : Set H)) (x : X) :
    (mulPMap H f)† ⟨scalarKerFun H x, scalarKerFun_mem_adjoint_mulPMap_domain H f x⟩ =
      starRingEnd 𝕜 (f x) • scalarKerFun H x := by
  refine LinearPMap.adjoint_apply_eq hd _ fun g ↦ ?_
  rw [inner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply,
    inner_scalarKerFun_left, inner_scalarKerFun_left, mulPMap_apply_apply]

end MulPMap

/-! ### Section 3: Unbounded Koopman / Composition Operators -/

section CompPMap

variable (H : Type*) {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [RKHS 𝕜 H X 𝕜]

private def compPMapDomain (φ : X → X) : Submodule 𝕜 H where
  carrier := {g : H | ∃ h : H, ∀ x : X, h x = g (φ x)}
  zero_mem' := ⟨0, fun x ↦ by simp⟩
  add_mem' := by
    rintro g₁ g₂ ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
    exact ⟨h₁ + h₂, fun x ↦ by simp [hh₁ x, hh₂ x]⟩
  smul_mem' := by
    rintro c g ⟨h, hh⟩
    exact ⟨c • h, fun x ↦ by simp [hh x]⟩

/-- The maximal unbounded Koopman (composition) operator `C_φ` on a scalar RKHS `H` associated to
`φ : X → X`, with domain `{g : H | ∃ h : H, ∀ x : X, h x = g (φ x)}` and pointwise action
`(C_φ g) x = g (φ x)`. -/
def compPMap (φ : X → X) : H →ₗ.[𝕜] H where
  domain := compPMapDomain H φ
  toFun :=
    { toFun := fun g ↦ Classical.choose g.2
      map_add' := fun g₁ g₂ ↦ RKHS.ext fun x ↦ by
        have h₁₂ : (Classical.choose (g₁ + g₂).2 : H) x =
            ((g₁ + g₂ : compPMapDomain H φ) : H) (φ x) :=
          Classical.choose_spec (g₁ + g₂).2 x
        have h₁ : (Classical.choose g₁.2 : H) x = (g₁ : H) (φ x) :=
          Classical.choose_spec g₁.2 x
        have h₂ : (Classical.choose g₂.2 : H) x = (g₂ : H) (φ x) :=
          Classical.choose_spec g₂.2 x
        rw [RKHS.coe_add, Pi.add_apply, h₁₂, h₁, h₂, Submodule.coe_add, RKHS.coe_add,
          Pi.add_apply]
      map_smul' := fun c g ↦ RKHS.ext fun x ↦ by
        have hcg : (Classical.choose (c • g).2 : H) x = ((c • g : compPMapDomain H φ) : H) (φ x) :=
          Classical.choose_spec (c • g).2 x
        have hg : (Classical.choose g.2 : H) x = (g : H) (φ x) :=
          Classical.choose_spec g.2 x
        rw [RingHom.id_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hcg, hg,
          Submodule.coe_smul, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul] }

variable {H} in
/-- Membership characterization for the domain of `RKHS.compPMap`. -/
@[simp, grind =]
theorem mem_compPMap_domain_iff {φ : X → X} {g : H} :
    g ∈ (compPMap H φ).domain ↔ ∃ h : H, ∀ x : X, h x = g (φ x) := by
  rfl

variable {H} in
/-- Pointwise evaluation formula `(compPMap H φ g) x = (g : H) (φ x)` on `(compPMap H φ).domain`. -/
@[simp, grind =]
theorem compPMap_apply_apply {φ : X → X} (g : (compPMap H φ).domain) (x : X) :
    compPMap H φ g x = (g : H) (φ x) :=
  Classical.choose_spec g.2 x

variable {H} in
/-- Uniqueness characterization of the output of `RKHS.compPMap`. -/
theorem compPMap_apply_eq_iff {φ : X → X} (g : (compPMap H φ).domain) (h : H) :
    compPMap H φ g = h ↔ ∀ x : X, h x = (g : H) (φ x) := by
  constructor
  · rintro rfl x
    exact compPMap_apply_apply g x
  · intro hh
    exact RKHS.ext fun x ↦ (compPMap_apply_apply g x).trans (hh x).symm

variable {H} in
/-- Pointwise characterization of the graph of `RKHS.compPMap`. -/
theorem mem_compPMap_graph_iff {φ : X → X} {p : H × H} :
    p ∈ (compPMap H φ).graph ↔ ∀ x : X, p.2 x = p.1 (φ x) := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨g, hg₁, hg₂⟩ x
    rw [← hg₂, ← hg₁, compPMap_apply_apply]
  · intro hp
    have hp₁ : p.1 ∈ (compPMap H φ).domain := mem_compPMap_domain_iff.mpr ⟨p.2, hp⟩
    exact ⟨⟨p.1, hp₁⟩, rfl, (compPMap_apply_eq_iff ⟨p.1, hp₁⟩ p.2).mpr hp⟩

/-- Every maximal Koopman composition operator `compPMap H φ` on a scalar RKHS is closed. -/
theorem isClosed_compPMap (φ : X → X) : (compPMap H φ).IsClosed := by
  change _root_.IsClosed ((compPMap H φ).graph : Set (H × H))
  have hgraph : ((compPMap H φ).graph : Set (H × H)) =
      ⋂ x : X, {p : H × H | p.2 x = p.1 (φ x)} := by
    ext p
    simp only [SetLike.mem_coe, mem_compPMap_graph_iff, mem_iInter, mem_ofPred_eq]
  rw [hgraph]
  refine isClosed_iInter fun x ↦ isClosed_eq ?_ ?_
  · exact (RKHS.continuous_eval_const x).comp continuous_snd
  · exact (RKHS.continuous_eval_const (φ x)).comp continuous_fst

/-- Every scalar reproducing kernel vector `scalarKerFun H x` belongs to the adjoint domain of
`compPMap H φ`. -/
theorem scalarKerFun_mem_adjoint_compPMap_domain [CompleteSpace H] (φ : X → X) (x : X) :
    scalarKerFun H x ∈ (compPMap H φ)†.domain := by
  refine LinearPMap.mem_adjoint_domain_of_exists (scalarKerFun H x)
    ⟨scalarKerFun H (φ x), fun g ↦ ?_⟩
  rw [inner_scalarKerFun_left, inner_scalarKerFun_left, compPMap_apply_apply]

variable {H} in
/-- When `compPMap H φ` is densely defined, its adjoint pushes `scalarKerFun H x` forward to
`scalarKerFun H (φ x)`. -/
theorem adjoint_compPMap_scalarKerFun [CompleteSpace H] {φ : X → X}
    (hd : Dense ((compPMap H φ).domain : Set H)) (x : X) :
    (compPMap H φ)† ⟨scalarKerFun H x, scalarKerFun_mem_adjoint_compPMap_domain H φ x⟩ =
      scalarKerFun H (φ x) := by
  refine LinearPMap.adjoint_apply_eq hd _ fun g ↦ ?_
  rw [inner_scalarKerFun_left, inner_scalarKerFun_left, compPMap_apply_apply]

/-- The Koopman operator at `id : X → X` has full domain `⊤`. -/
@[simp]
theorem compPMap_id_domain : (compPMap H (id : X → X)).domain = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro g
  exact mem_compPMap_domain_iff.mpr ⟨g, fun _ ↦ rfl⟩

variable {H} in
/-- The Koopman operator at `id : X → X` acts as the identity on its domain. -/
@[simp]
theorem compPMap_id_apply (g : (compPMap H (id : X → X)).domain) :
    compPMap H (id : X → X) g = (g : H) :=
  RKHS.ext fun x ↦ compPMap_apply_apply g x

end CompPMap

/-! ### Section 4: Trajectory Bochner Occupation Kernels -/

section BochnerOccupationKernel

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- The Bochner occupation kernel `∫ t in (0 : ℝ)..T, scalarKerFun H (θ t)` of a trajectory
`θ : ℝ → X` over the oriented interval `[0, T]` in a complex scalar RKHS `H`. -/
def bochnerOccupationKernel (θ : ℝ → X) (T : ℝ) : H :=
  ∫ t in (0 : ℝ)..T, scalarKerFun H (θ t)

/-- Definitional unfolding of `RKHS.bochnerOccupationKernel`. -/
theorem bochnerOccupationKernel_def (θ : ℝ → X) (T : ℝ) :
    bochnerOccupationKernel H θ T = ∫ t in (0 : ℝ)..T, scalarKerFun H (θ t) := by
  rfl

variable {H}

/-- If `t ↦ scalarKerFun H (θ t)` is Bochner interval-integrable on `[0, T]`, then for every
`g : H` the scalar trajectory evaluation `t ↦ g (θ t)` is interval-integrable on `[0, T]`. -/
theorem intervalIntegrable_eval_of_intervalIntegrable {θ : ℝ → X} {T : ℝ}
    (hcont : IntervalIntegrable (fun t ↦ scalarKerFun H (θ t)) MeasureTheory.volume 0 T) (g : H) :
    IntervalIntegrable (fun t ↦ g (θ t)) MeasureTheory.volume 0 T := by
  let L : H →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ g).restrictScalars ℝ)
  have hL : IntervalIntegrable (fun t ↦ L (scalarKerFun H (θ t))) MeasureTheory.volume 0 T :=
    ⟨L.integrable_comp hcont.1, L.integrable_comp hcont.2⟩
  refine hL.congr fun t _ ↦ ?_
  dsimp only [L]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    innerSL_apply_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    inner_conj_symm, inner_scalarKerFun_left]

/-- Conjugate reproducing identity
`⟪g, bochnerOccupationKernel H θ T⟫_ℂ = conj (∫ t in 0..T, g (θ t))` under interval integrability
of `t ↦ scalarKerFun H (θ t)`. -/
theorem inner_bochnerOccupationKernel_right_of_intervalIntegrable {θ : ℝ → X} {T : ℝ}
    (hcont : IntervalIntegrable (fun t ↦ scalarKerFun H (θ t)) MeasureTheory.volume 0 T)
    (g : H) :
    ⟪g, bochnerOccupationKernel H θ T⟫_ℂ = starRingEnd ℂ (∫ t in (0 : ℝ)..T, g (θ t)) := by
  rw [bochnerOccupationKernel_def, ← innerSL_apply_apply ℂ,
    ← (innerSL ℂ g).intervalIntegral_comp_comm hcont]
  simp_rw [innerSL_apply_apply, inner_scalarKerFun_right]
  exact intervalIntegral.intervalIntegral_conj

/-- Reproducing identity `⟪bochnerOccupationKernel H θ T, g⟫_ℂ = ∫ t in 0..T, g (θ t)` under
interval integrability of `t ↦ scalarKerFun H (θ t)`. -/
theorem inner_bochnerOccupationKernel_of_intervalIntegrable {θ : ℝ → X} {T : ℝ}
    (hcont : IntervalIntegrable (fun t ↦ scalarKerFun H (θ t)) MeasureTheory.volume 0 T)
    (g : H) :
    ⟪bochnerOccupationKernel H θ T, g⟫_ℂ = ∫ t in (0 : ℝ)..T, g (θ t) := by
  rw [← inner_conj_symm, inner_bochnerOccupationKernel_right_of_intervalIntegrable hcont g,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Cauchy–Schwarz bound `‖∫ t in 0..T, g (θ t)‖ ≤ ‖bochnerOccupationKernel H θ T‖ * ‖g‖` under
interval integrability of `t ↦ scalarKerFun H (θ t)`. -/
theorem norm_intervalIntegral_le_of_intervalIntegrable {θ : ℝ → X} {T : ℝ}
    (hcont : IntervalIntegrable (fun t ↦ scalarKerFun H (θ t)) MeasureTheory.volume 0 T) (g : H) :
    ‖∫ t in (0 : ℝ)..T, g (θ t)‖ ≤ ‖bochnerOccupationKernel H θ T‖ * ‖g‖ := by
  rw [← inner_bochnerOccupationKernel_of_intervalIntegrable hcont g]
  exact norm_inner_le_norm (bochnerOccupationKernel H θ T) g

/-- Uniqueness characterization of `RKHS.bochnerOccupationKernel` via its reproducing property
along the trajectory `θ`. -/
theorem eq_bochnerOccupationKernel_iff {θ : ℝ → X} {T : ℝ}
    (hcont : IntervalIntegrable (fun t ↦ scalarKerFun H (θ t)) MeasureTheory.volume 0 T)
    (k : H) :
    k = bochnerOccupationKernel H θ T ↔ ∀ g : H, ⟪k, g⟫_ℂ = ∫ t in (0 : ℝ)..T, g (θ t) := by
  constructor
  · rintro rfl g
    exact inner_bochnerOccupationKernel_of_intervalIntegrable hcont g
  · intro hk
    exact ext_inner_right ℂ fun g ↦
      (hk g).trans (inner_bochnerOccupationKernel_of_intervalIntegrable hcont g).symm

section ContinuousTrajectory

variable [TopologicalSpace X]

/-- Continuity of `scalarKerFun H` and `ContinuousOn θ (Set.uIcc 0 T)` imply Bochner interval
integrability of `t ↦ scalarKerFun H (θ t)` on `[0, T]`. -/
theorem intervalIntegrable_scalarKerFun_of_continuousOn {θ : ℝ → X} {T : ℝ}
    (hker : Continuous (scalarKerFun H)) (hθ : ContinuousOn θ (Set.uIcc 0 T)) :
    IntervalIntegrable (fun t ↦ scalarKerFun H (θ t)) MeasureTheory.volume 0 T :=
  (hker.comp_continuousOn hθ).intervalIntegrable

/-- Continuity of `scalarKerFun H` and `ContinuousOn θ (Set.uIcc 0 T)` imply interval
integrability of `t ↦ g (θ t)` on `[0, T]` for every `g : H`. -/
theorem intervalIntegrable_eval_of_continuousOn {θ : ℝ → X} {T : ℝ}
    (hker : Continuous (scalarKerFun H)) (hθ : ContinuousOn θ (Set.uIcc 0 T)) (g : H) :
    IntervalIntegrable (fun t ↦ g (θ t)) MeasureTheory.volume 0 T :=
  intervalIntegrable_eval_of_intervalIntegrable
    (intervalIntegrable_scalarKerFun_of_continuousOn hker hθ) g

/-- Reproducing identity `⟪bochnerOccupationKernel H θ T, g⟫_ℂ = ∫ t in 0..T, g (θ t)` for a
continuous kernel map and continuous trajectory on `Set.uIcc 0 T`. -/
theorem inner_bochnerOccupationKernel {θ : ℝ → X} {T : ℝ}
    (hker : Continuous (scalarKerFun H)) (hθ : ContinuousOn θ (Set.uIcc 0 T)) (g : H) :
    ⟪bochnerOccupationKernel H θ T, g⟫_ℂ = ∫ t in (0 : ℝ)..T, g (θ t) :=
  inner_bochnerOccupationKernel_of_intervalIntegrable
    (intervalIntegrable_scalarKerFun_of_continuousOn hker hθ) g

/-- Conjugate reproducing identity
`⟪g, bochnerOccupationKernel H θ T⟫_ℂ = conj (∫ t in 0..T, g (θ t))` for a continuous kernel map
and continuous trajectory on `Set.uIcc 0 T`. -/
theorem inner_bochnerOccupationKernel_right {θ : ℝ → X} {T : ℝ}
    (hker : Continuous (scalarKerFun H)) (hθ : ContinuousOn θ (Set.uIcc 0 T)) (g : H) :
    ⟪g, bochnerOccupationKernel H θ T⟫_ℂ = starRingEnd ℂ (∫ t in (0 : ℝ)..T, g (θ t)) :=
  inner_bochnerOccupationKernel_right_of_intervalIntegrable
    (intervalIntegrable_scalarKerFun_of_continuousOn hker hθ) g

/-- Boundedness `‖∫ t in 0..T, g (θ t)‖ ≤ ‖bochnerOccupationKernel H θ T‖ * ‖g‖` of the
trajectory integral functional for a continuous kernel map and continuous trajectory on
`Set.uIcc 0 T`. -/
theorem norm_intervalIntegral_le_of_continuousOn {θ : ℝ → X} {T : ℝ}
    (hker : Continuous (scalarKerFun H)) (hθ : ContinuousOn θ (Set.uIcc 0 T)) (g : H) :
    ‖∫ t in (0 : ℝ)..T, g (θ t)‖ ≤ ‖bochnerOccupationKernel H θ T‖ * ‖g‖ :=
  norm_intervalIntegral_le_of_intervalIntegrable
    (intervalIntegrable_scalarKerFun_of_continuousOn hker hθ) g

/-- Uniqueness characterization of `RKHS.bochnerOccupationKernel` for a continuous kernel map and
continuous trajectory on `Set.uIcc 0 T`. -/
theorem eq_bochnerOccupationKernel_iff_of_continuousOn {θ : ℝ → X} {T : ℝ}
    (hker : Continuous (scalarKerFun H)) (hθ : ContinuousOn θ (Set.uIcc 0 T)) (k : H) :
    k = bochnerOccupationKernel H θ T ↔ ∀ g : H, ⟪k, g⟫_ℂ = ∫ t in (0 : ℝ)..T, g (θ t) :=
  eq_bochnerOccupationKernel_iff (intervalIntegrable_scalarKerFun_of_continuousOn hker hθ) k

end ContinuousTrajectory

variable (H) in
/-- Along a constant trajectory `fun _ ↦ x`, the Bochner occupation kernel over `[0, T]` equals
`(T : ℂ) • scalarKerFun H x`. -/
@[simp]
theorem bochnerOccupationKernel_const (x : X) (T : ℝ) :
    bochnerOccupationKernel H (fun _ ↦ x) T = (T : ℂ) • scalarKerFun H x := by
  rw [bochnerOccupationKernel_def, intervalIntegral.integral_const, sub_zero, Complex.coe_smul]

end BochnerOccupationKernel

end RKHS

/-! ### Section 5: Canonical `RKHS` Instance, Kernel Continuity, and Benchmarks on `HardySpace` -/

namespace TauCeti.HardySpace

/-- Coercing `f : TauCeti.HardySpace` to a function on `Metric.ball (0 : ℂ) 1` evaluates
`f.diskFunction`. -/
@[simp, grind =]
theorem coe_apply_ball (f : TauCeti.HardySpace) (w : Metric.ball (0 : ℂ) 1) :
    (f : Metric.ball (0 : ℂ) 1 → ℂ) w = f.diskFunction w :=
  coe_rkhs_apply f w

/-- On `TauCeti.HardySpace`, the abstract scalar reproducing kernel vector `RKHS.scalarKerFun`
coincides with the Szegő reproducing kernel `TauCeti.HardySpace.reproducingKernel`. -/
@[simp, grind =]
theorem scalarKerFun_eq_reproducingKernel (w : Metric.ball (0 : ℂ) 1) :
    RKHS.scalarKerFun TauCeti.HardySpace w = reproducingKernel w := by
  refine (eq_reproducingKernel_iff w (RKHS.scalarKerFun TauCeti.HardySpace w)).mpr fun f ↦ ?_
  rw [RKHS.inner_scalarKerFun_left, coe_apply_ball]

/-- Closed-form scalar reproducing kernel `(1 - conj w * z)⁻¹` of `TauCeti.HardySpace` on
`Metric.ball (0 : ℂ) 1`. -/
theorem kernel_apply_one (z w : Metric.ball (0 : ℂ) 1) :
    RKHS.kernel TauCeti.HardySpace z w 1 = (1 - starRingEnd ℂ (w : ℂ) * (z : ℂ))⁻¹ := by
  rw [← RKHS.scalarKerFun_apply, scalarKerFun_eq_reproducingKernel, coe_apply_ball]
  exact diskFunction_reproducingKernel w (mem_ball_zero_iff.mp z.2)

private lemma nat_choose_le_pow_aux (n r : ℕ) : n.choose r ≤ n ^ r :=
  calc n.choose r ≤ n.choose r * r.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos r)
    _ = n.descFactorial r := by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ n ^ r := Nat.descFactorial_le_pow n r

/-- Norm continuity of the $r$-th generalized Szegő derivative kernel
`w ↦ TauCeti.HardySpace.genSzegoKernel w r` on `Metric.ball (0 : ℂ) 1`. -/
theorem continuous_genSzegoKernel (r : ℕ) :
    Continuous (fun w : Metric.ball (0 : ℂ) 1 ↦ genSzegoKernel w r) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hw₀ : ‖(w₀ : ℂ)‖ < 1 := mem_ball_zero_iff.mp w₀.2
  let ρ : ℝ := (‖(w₀ : ℂ)‖ + 1) / 2
  have hρ_gt : ‖(w₀ : ℂ)‖ < ρ := by dsimp only [ρ]; linarith
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ_gt
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
  have hev : ∀ᶠ w : Metric.ball (0 : ℂ) 1 in 𝓝 w₀, ‖(w : ℂ)‖ < ρ := by
    have hcont : Continuous (fun w : Metric.ball (0 : ℂ) 1 ↦ ‖(w : ℂ)‖) :=
      continuous_norm.comp continuous_subtype_val
    exact hcont.tendsto w₀ (Iio_mem_nhds hρ_gt)
  let bound : ℕ → ℝ := fun k ↦
    if k < r then 0 else 4 * (((k : ℝ) ^ (2 * r)) * (ρ ^ 2) ^ (k - r))
  have hbound_sum : Summable bound := by
    rw [← summable_nat_add_iff r]
    have hbase : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 * r)) * (ρ ^ 2) ^ n := by
      have hnorm : ‖ρ ^ 2‖ < 1 := by rwa [Real.norm_of_nonneg (sq_nonneg ρ)]
      simpa [Real.norm_of_nonneg, sq_nonneg] using
        summable_norm_pow_mul_geometric_of_norm_lt_one (2 * r) hnorm
    have hshift : Summable fun k : ℕ ↦ 4 * ((((k + r : ℕ) : ℝ) ^ (2 * r)) * (ρ ^ 2) ^ k) :=
      ((((summable_nat_add_iff r).mpr hbase).mul_right ((ρ ^ 2) ^ r)⁻¹).mul_left 4).congr
        fun k ↦ by
          rw [pow_add, mul_assoc ((k + r : ℕ) ^ (2 * r) : ℝ),
            mul_assoc ((ρ ^ 2) ^ k), mul_inv_cancel₀ (pow_ne_zero r (sq_pos_of_pos hρ_pos).ne'),
            mul_one]
    exact hshift.congr fun k ↦ by
      dsimp only [bound]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  have hsq : Tendsto
      (fun w : Metric.ball (0 : ℂ) 1 ↦ ‖genSzegoKernel w r - genSzegoKernel w₀ r‖ ^ 2)
      (𝓝 w₀) (𝓝 0) := by
    have hdom := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 w₀)
      (f := fun (w : Metric.ball (0 : ℂ) 1) (k : ℕ) ↦
        ‖hardyBasis.repr (genSzegoKernel w r) k - hardyBasis.repr (genSzegoKernel w₀ r) k‖ ^ 2)
      (g := fun _ ↦ 0) (bound := bound) hbound_sum ?_ ?_
    · rw [tsum_zero] at hdom
      refine hdom.congr' (Eventually.of_forall fun w ↦ ?_)
      change (∑' k : ℕ,
          ‖hardyBasis.repr (genSzegoKernel w r) k -
            hardyBasis.repr (genSzegoKernel w₀ r) k‖ ^ 2) =
        ‖genSzegoKernel w r - genSzegoKernel w₀ r‖ ^ 2
      have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
        (hardyBasis.repr (genSzegoKernel w r - genSzegoKernel w₀ r))
      rw [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hlp
      rw [hlp]
      refine tsum_congr fun k ↦ ?_
      rw [Real.rpow_two, map_sub, lp.coeFn_sub, Pi.sub_apply]
    · intro k
      have hk_cont : Continuous (fun w : Metric.ball (0 : ℂ) 1 ↦
          ‖hardyBasis.repr (genSzegoKernel w r) k -
            hardyBasis.repr (genSzegoKernel w₀ r) k‖ ^ 2) := by
        simp only [hardyBasis_repr_genSzegoKernel]
        by_cases hkr : k < r
        · simp only [hkr, ↓reduceIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
          exact continuous_const
        · simp only [hkr, ↓reduceIte]
          fun_prop
      simpa using hk_cont.tendsto w₀
    · filter_upwards [hev] with w hw k
      rw [Real.norm_of_nonneg (sq_nonneg _), hardyBasis_repr_genSzegoKernel,
        hardyBasis_repr_genSzegoKernel]
      by_cases hkr : k < r
      · simp [bound, hkr]
      · simp only [bound, hkr, ↓reduceIte, ← mul_sub]
        rw [norm_mul, Complex.norm_natCast, mul_pow]
        have hch : ((k.choose r : ℝ)) ^ 2 ≤ (k : ℝ) ^ (2 * r) := by
          have h1 : (k.choose r : ℝ) ≤ (k : ℝ) ^ r := by exact_mod_cast nat_choose_le_pow_aux k r
          exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2).trans_eq (by rw [← pow_mul, mul_comm])
        have hdiff : ‖(starRingEnd ℂ (w : ℂ)) ^ (k - r) -
            (starRingEnd ℂ (w₀ : ℂ)) ^ (k - r)‖ ≤ 2 * ρ ^ (k - r) := by
          calc ‖(starRingEnd ℂ (w : ℂ)) ^ (k - r) - (starRingEnd ℂ (w₀ : ℂ)) ^ (k - r)‖
              ≤ ‖(starRingEnd ℂ (w : ℂ)) ^ (k - r)‖ +
                  ‖(starRingEnd ℂ (w₀ : ℂ)) ^ (k - r)‖ := norm_sub_le _ _
            _ = ‖(w : ℂ)‖ ^ (k - r) + ‖(w₀ : ℂ)‖ ^ (k - r) := by
                rw [norm_pow, norm_pow, Complex.norm_conj, Complex.norm_conj]
            _ ≤ ρ ^ (k - r) + ρ ^ (k - r) :=
                add_le_add (pow_le_pow_left₀ (norm_nonneg _) hw.le _)
                  (pow_le_pow_left₀ (norm_nonneg _) hρ_gt.le _)
            _ = 2 * ρ ^ (k - r) := by ring
        have hdiff2 : ‖(starRingEnd ℂ (w : ℂ)) ^ (k - r) -
            (starRingEnd ℂ (w₀ : ℂ)) ^ (k - r)‖ ^ 2 ≤ 4 * (ρ ^ 2) ^ (k - r) := by
          calc ‖(starRingEnd ℂ (w : ℂ)) ^ (k - r) - (starRingEnd ℂ (w₀ : ℂ)) ^ (k - r)‖ ^ 2
              ≤ (2 * ρ ^ (k - r)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
            _ = 4 * (ρ ^ 2) ^ (k - r) := by
                rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (k - r)]; norm_num
        calc (k.choose r : ℝ) ^ 2 *
              ‖(starRingEnd ℂ (w : ℂ)) ^ (k - r) - (starRingEnd ℂ (w₀ : ℂ)) ^ (k - r)‖ ^ 2
            ≤ (k : ℝ) ^ (2 * r) * (4 * (ρ ^ 2) ^ (k - r)) :=
              mul_le_mul hch hdiff2 (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
          _ = 4 * ((k : ℝ) ^ (2 * r) * (ρ ^ 2) ^ (k - r)) := by ring
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- Norm continuity of the Szegő reproducing kernel
`TauCeti.HardySpace.reproducingKernel : Metric.ball (0 : ℂ) 1 → TauCeti.HardySpace`. -/
theorem continuous_reproducingKernel :
    Continuous (reproducingKernel : Metric.ball (0 : ℂ) 1 → TauCeti.HardySpace) := by
  simpa only [genSzegoKernel_zero] using continuous_genSzegoKernel 0

/-- Along a constant trajectory `fun _ ↦ w` in the open unit disc, the Bochner occupation kernel
on `TauCeti.HardySpace` over `[0, T]` equals `(T : ℂ) • reproducingKernel w`. -/
theorem bochnerOccupationKernel_const (w : Metric.ball (0 : ℂ) 1) (T : ℝ) :
    RKHS.bochnerOccupationKernel TauCeti.HardySpace (fun _ ↦ w) T =
      (T : ℂ) • reproducingKernel w := by
  rw [RKHS.bochnerOccupationKernel_const, scalarKerFun_eq_reproducingKernel]

/-- On `TauCeti.HardySpace`, the Koopman composition operator at `id` has full domain `⊤`. -/
theorem compPMap_id_domain :
    (RKHS.compPMap TauCeti.HardySpace
      (id : Metric.ball (0 : ℂ) 1 → Metric.ball (0 : ℂ) 1)).domain = ⊤ :=
  RKHS.compPMap_id_domain TauCeti.HardySpace

/-- On `TauCeti.HardySpace`, the Koopman composition operator at `id` acts as the identity. -/
theorem compPMap_id_apply
    (g : (RKHS.compPMap TauCeti.HardySpace
      (id : Metric.ball (0 : ℂ) 1 → Metric.ball (0 : ℂ) 1)).domain) :
    RKHS.compPMap TauCeti.HardySpace id g = (g : TauCeti.HardySpace) :=
  RKHS.compPMap_id_apply g

/-- On `TauCeti.HardySpace`, the multiplication operator by the coordinate `z ↦ (z : ℂ)` has full
domain `⊤`. -/
@[simp]
theorem mulPMap_subtypeVal_domain :
    (RKHS.mulPMap TauCeti.HardySpace (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ)).domain = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro g
  exact RKHS.mem_mulPMap_domain_iff.mpr ⟨TauCeti.hardyShift g, fun z ↦ by
    simpa only [coe_apply_ball] using TauCeti.diskFunction_hardyShift g (mem_ball_zero_iff.mp z.2)⟩

/-- On `TauCeti.HardySpace`, multiplication by `z ↦ (z : ℂ)` coincides with the unilateral shift
`TauCeti.hardyShift`. -/
@[simp]
theorem mulPMap_subtypeVal_apply
    (g : (RKHS.mulPMap TauCeti.HardySpace (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ)).domain) :
    RKHS.mulPMap TauCeti.HardySpace Subtype.val g =
      TauCeti.hardyShift (g : TauCeti.HardySpace) := by
  refine (RKHS.mulPMap_apply_eq_iff g (TauCeti.hardyShift (g : TauCeti.HardySpace))).mpr fun z ↦ ?_
  simpa only [coe_apply_ball] using
    TauCeti.diskFunction_hardyShift (g : TauCeti.HardySpace) (mem_ball_zero_iff.mp z.2)

/-- Positive domain witness for the unbounded multiplication operator by `z ↦ (1 - z)⁻¹` on
`TauCeti.HardySpace`: `hardyBasis 0 - hardyBasis 1` (with disk function `1 - z`) belongs to its
domain. -/
theorem sub_hardyBasis_mem_mulPMap_invOneSub_domain :
    TauCeti.hardyBasis 0 - TauCeti.hardyBasis 1 ∈
      (RKHS.mulPMap TauCeti.HardySpace
        (fun z : Metric.ball (0 : ℂ) 1 ↦ (1 - (z : ℂ))⁻¹)).domain := by
  refine RKHS.mem_mulPMap_domain_iff.mpr ⟨TauCeti.hardyBasis 0, fun z ↦ ?_⟩
  have hz : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.mp z.2
  have hne : 1 - (z : ℂ) ≠ 0 := by
    intro h0
    have heq : (z : ℂ) = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hz
    exact lt_irrefl 1 hz
  rw [RKHS.coe_sub, Pi.sub_apply, coe_apply_ball, coe_apply_ball,
    diskFunction_hardyBasis, diskFunction_hardyBasis, pow_zero, pow_one, inv_mul_cancel₀ hne]

/-- Negative domain witness for the unbounded multiplication operator by `z ↦ (1 - z)⁻¹` on
`TauCeti.HardySpace`: the constant function `hardyBasis 0` does not belong to its domain. -/
theorem hardyBasis_zero_notMem_mulPMap_invOneSub_domain :
    TauCeti.hardyBasis 0 ∉
      (RKHS.mulPMap TauCeti.HardySpace
        (fun z : Metric.ball (0 : ℂ) 1 ↦ (1 - (z : ℂ))⁻¹)).domain := by
  intro hmem
  obtain ⟨h, hh⟩ := RKHS.mem_mulPMap_domain_iff.mp hmem
  let δ : ℝ := 1 / (4 * ‖h‖ ^ 2 + 2)
  have hdenom_pos : 0 < 4 * ‖h‖ ^ 2 + 2 := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_nonneg ‖h‖])
  let r : ℝ := 1 - δ
  have hr_nonneg : 0 ≤ r := by dsimp only [r]; linarith
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hrc_norm : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
  have hrc_lt : ‖(r : ℂ)‖ < 1 := hrc_norm.symm ▸ hr_lt
  have hval := hh ⟨(r : ℂ), mem_ball_zero_iff.mpr hrc_lt⟩
  rw [coe_apply_ball, coe_apply_ball, diskFunction_hardyBasis, pow_zero, mul_one] at hval
  have h1mr : (1 : ℂ) - (r : ℂ) = (δ : ℂ) := by
    dsimp only [r]
    push_cast
    ring
  rw [h1mr] at hval
  have hnorm_val : ‖h.diskFunction (r : ℂ)‖ = δ⁻¹ := by
    rw [hval, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
  have hbound := h.norm_diskFunction_le hrc_lt
  rw [hnorm_val, hrc_norm] at hbound
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hsqrt_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1mr2_pos
  have hmul : δ⁻¹ * √(1 - r ^ 2) ≤ ‖h‖ := (le_div_iff₀ hsqrt_pos).mp hbound
  have hsq : (δ⁻¹ * √(1 - r ^ 2)) ^ 2 ≤ ‖h‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmul 2
  rw [mul_pow, Real.sq_sqrt h1mr2_pos.le] at hsq
  have h1mr2_eq : 1 - r ^ 2 = δ * (2 - δ) := by dsimp only [r]; ring
  rw [h1mr2_eq, sq, mul_assoc, inv_mul_cancel_left₀ hδ_pos.ne'] at hsq
  have hmul2 : 2 - δ ≤ ‖h‖ ^ 2 * δ := by
    have := mul_le_mul_of_nonneg_left hsq hδ_pos.le
    rwa [mul_inv_cancel_left₀ hδ_pos.ne', mul_comm] at this
  have hmul3 : (2 - δ) * (4 * ‖h‖ ^ 2 + 2) ≤ (‖h‖ ^ 2 * δ) * (4 * ‖h‖ ^ 2 + 2) :=
    mul_le_mul_of_nonneg_right hmul2 hdenom_pos.le
  have hδ_cancel : δ * (4 * ‖h‖ ^ 2 + 2) = 1 := one_div_mul_cancel hdenom_pos.ne'
  have hcontra : 2 * (4 * ‖h‖ ^ 2 + 2) - 1 ≤ ‖h‖ ^ 2 := by
    calc 2 * (4 * ‖h‖ ^ 2 + 2) - 1
        = (2 - δ) * (4 * ‖h‖ ^ 2 + 2) := by
          rw [sub_mul, hδ_cancel]
      _ ≤ (‖h‖ ^ 2 * δ) * (4 * ‖h‖ ^ 2 + 2) := hmul3
      _ = ‖h‖ ^ 2 := by rw [mul_assoc, hδ_cancel, mul_one]
  nlinarith [sq_nonneg ‖h‖]

/-- The maximal multiplication operator by `z ↦ (1 - z)⁻¹` on `TauCeti.HardySpace` is genuinely
unbounded in the sense that its domain is strictly smaller than `⊤`. -/
theorem mulPMap_invOneSub_domain_ne_top :
    (RKHS.mulPMap TauCeti.HardySpace
      (fun z : Metric.ball (0 : ℂ) 1 ↦ (1 - (z : ℂ))⁻¹)).domain ≠ ⊤ := by
  intro htop
  apply hardyBasis_zero_notMem_mulPMap_invOneSub_domain
  rw [htop]
  exact Submodule.mem_top

end TauCeti.HardySpace
