module

public import PaperLib.Dynamics.FixedPoints.RegularEquivariant

/-!
# Compact Equivariant Perturbations, A Priori Bounds, and Open Annuli

This module develops the topological and equivariant degree theory of compact perturbations,
*a priori* bound homotopies, and open annuli for equivariant nonlinear problems on real normed
$G$-representations. We formalize compact image closures (`Dynamics.HasCompactImageClosure`),
one-parameter compact perturbations (`Dynamics.compactPerturbation`) with compactness of zero and
fixed-point loci, the *a priori* bound homotopy family (`Dynamics.aPrioriFamily`) with normalization
and Kronecker fixed-point existence on balls, and open annuli (`Dynamics.openAnnulus`) with annulus
degree difference formulas and existence of nontrivial $H_0$-fixed points for both axiomatic and
regular equivariant Brouwer degrees.

## Main declarations

- `Dynamics.HasCompactImageClosure`, `Dynamics.compactPerturbation`,
  `Dynamics.isCompact_zeros_of_compactPerturbation`,
  `Dynamics.isCompact_fixedPoints_of_hasCompactImageClosure`: compact image closures and compactness
  of zero and fixed-point sets.
- `Dynamics.aPrioriFamily`, `Dynamics.aPrioriFamily_isAdmissibleGHomotopy`,
  `Dynamics.equivariantDegree_aPrioriFamily_eq_one`,
  `Dynamics.equivariantDegree_aPriori_ball_eq_one`,
  `Dynamics.exists_fixedPoint_of_aPriori_bound_ball`: the homotopy $\mathscr{F}_t(x) = x - t F(x)$,
  admissibility under *a priori* bounds on $B_R(0)$, degree normalization to $1_{A(G)}$, and the
  equivariant *a priori* bound fixed-point theorem.
- `Dynamics.openAnnulus`, `Dynamics.equivariantDegree_openAnnulus_eq_sub`,
  `Dynamics.equivariantDegree_openAnnulus_eq_one_sub`,
  `Dynamics.regularEquivariantDegree_openAnnulus_eq_sub`,
  `Dynamics.exists_nontrivial_fixedPoint_in_openAnnulus_of_one_sub`: the open annulus
  $\Omega(r, R) = \{x \in E \mid r < \|x\| < R\}$, annulus degree subtraction formulas, and
  existence of nonzero $H_0$-fixed points in $\Omega(r, R)$.
-/

@[expose] public section

namespace Dynamics

section CompactImageClosure

/-- A map $F : X \to Y$ into a topological space $Y$ has compact image closure on a subset
$S \subseteq X$ if $\overline{F(S)}$ is compact in $Y$. -/
def HasCompactImageClosure {X Y : Type*} [TopologicalSpace Y] (F : X → Y) (S : Set X) : Prop :=
  IsCompact (closure (F '' S))

/-- Definitional equality for `Dynamics.HasCompactImageClosure`. -/
theorem hasCompactImageClosure_def {X Y : Type*} [TopologicalSpace Y] (F : X → Y) (S : Set X) :
    HasCompactImageClosure F S = IsCompact (closure (F '' S)) := rfl

/-- Characterization of `Dynamics.HasCompactImageClosure` as compactness of `closure (F '' S)`. -/
@[simp, grind =]
theorem hasCompactImageClosure_iff {X Y : Type*} [TopologicalSpace Y] (F : X → Y) (S : Set X) :
    HasCompactImageClosure F S ↔ IsCompact (closure (F '' S)) := Iff.rfl

/-- Subset monotonicity of `HasCompactImageClosure`. -/
theorem HasCompactImageClosure.mono {X Y : Type*} [TopologicalSpace Y] {F : X → Y} {S₁ S₂ : Set X}
    (h : HasCompactImageClosure F S₂) (hsub : S₁ ⊆ S₂) : HasCompactImageClosure F S₁ :=
  h.of_isClosed_subset isClosed_closure (closure_mono (Set.image_mono hsub))

/-- Into a Hausdorff ($T_2$) space $Y$, every map continuous on a compact subset $S \subseteq X$ has
compact image closure on $S$. -/
theorem _root_.IsCompact.hasCompactImageClosure {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {F : X → Y} {S : Set X} (hS : IsCompact S)
    (hF : ContinuousOn F S) : HasCompactImageClosure F S := by
  rw [hasCompactImageClosure_iff]
  have hK : IsCompact (F '' S) := hS.image_of_continuousOn hF
  rwa [hK.isClosed.closure_eq]

/-- Every map $F : X \to Y$ has compact image closure on $\emptyset$. -/
theorem hasCompactImageClosure_empty {X Y : Type*} [TopologicalSpace Y] (F : X → Y) :
    HasCompactImageClosure F (∅ : Set X) := by
  simp [HasCompactImageClosure]

/-- On $\mathbb{R}$, the identity map has compact image closure on $[0, 1]$. -/
theorem hasCompactImageClosure_id_Icc : HasCompactImageClosure (id : ℝ → ℝ) (Set.Icc (0 : ℝ) 1) :=
  isCompact_Icc.hasCompactImageClosure continuousOn_id

/-- On $\mathbb{R}$, the identity map does not have compact image closure on $\mathbb{R}$. -/
theorem not_hasCompactImageClosure_id_univ : ¬ HasCompactImageClosure (id : ℝ → ℝ) Set.univ := by
  intro h
  have h1 : IsCompact (Set.univ : Set ℝ) := by simpa [HasCompactImageClosure] using h
  rcases h1.isBounded.exists_pos_norm_le with ⟨R, _, hR⟩
  have h2 := hR (R + 1) (Set.mem_univ _)
  rw [Real.norm_eq_abs, abs_of_pos (by linarith)] at h2
  linarith

/-- Positive non-vacuity witness for `HasCompactImageClosure` on $\mathbb{R}$. -/
theorem exists_hasCompactImageClosure :
    ∃ (F : ℝ → ℝ) (S : Set ℝ), S.Nonempty ∧ HasCompactImageClosure F S :=
  ⟨id, Set.Icc 0 1, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, hasCompactImageClosure_id_Icc⟩

/-- Negative non-tautology witness for `HasCompactImageClosure` on $\mathbb{R}$. -/
theorem exists_not_hasCompactImageClosure :
    ∃ (F : ℝ → ℝ) (S : Set ℝ), ¬ HasCompactImageClosure F S :=
  ⟨id, Set.univ, not_hasCompactImageClosure_id_univ⟩

end CompactImageClosure

section APrioriBoundsAndAnnulus

variable {G E : Type*} [Group G] [NormedAddCommGroup E]

/-- The one-parameter compact perturbation $\mathscr{F}(\alpha, x) := x - F(\alpha, x)$ associated
with $F : \mathbb{R} \times E \to E$. -/
def compactPerturbation (F : ℝ × E → E) (p : ℝ × E) : E := p.2 - F p

/-- Definitional equality for `Dynamics.compactPerturbation`. -/
theorem compactPerturbation_def (F : ℝ × E → E) :
    compactPerturbation F = fun p ↦ p.2 - F p := rfl

/-- Evaluation formula for `Dynamics.compactPerturbation`: `compactPerturbation F p = p.2 - F p`. -/
@[simp, grind =]
theorem compactPerturbation_apply (F : ℝ × E → E) (p : ℝ × E) :
    compactPerturbation F p = p.2 - F p := rfl

/-- A pair $p = (\alpha, x)$ is a zero of `compactPerturbation F` if and only if $x = F(\alpha, x)$.
-/
theorem compactPerturbation_eq_zero_iff (F : ℝ × E → E) (p : ℝ × E) :
    compactPerturbation F p = 0 ↔ p.2 = F p := sub_eq_zero

/-- Compactness of the zero set of $\mathscr{F}(\alpha, x) = x - F(\alpha, x)$ on a closed cylinder
$I \times \Omega$: if $I \subseteq \mathbb{R}$ is compact, $\Omega \subseteq E$ is closed, $F$ is
continuous, and $F$ has compact image closure on $I \times \Omega$, then
$(I \times \Omega) \cap \mathscr{F}^{-1}(0)$ is compact. -/
theorem isCompact_zeros_of_compactPerturbation {I : Set ℝ} {Ω : Set E} {F : ℝ × E → E}
    (hI : IsCompact I) (hΩ_closed : IsClosed Ω) (hF_cont : Continuous F)
    (hF_comp : HasCompactImageClosure F (I ×ˢ Ω)) :
    IsCompact ((I ×ˢ Ω) ∩ {p | compactPerturbation F p = 0}) := by
  have hK : IsCompact (I ×ˢ closure (F '' (I ×ˢ Ω))) := hI.prod hF_comp
  have hclosed : IsClosed ((I ×ˢ Ω) ∩ {p | compactPerturbation F p = 0}) :=
    (hI.isClosed.prod hΩ_closed).inter (isClosed_eq (continuous_snd.sub hF_cont) continuous_const)
  refine hK.of_isClosed_subset hclosed ?_
  rintro ⟨α, x⟩ ⟨⟨hα, hxΩ⟩, h0⟩
  have hEq : x = F (α, x) := (compactPerturbation_eq_zero_iff F (α, x)).mp h0
  exact ⟨hα, subset_closure ⟨(α, x), ⟨hα, hxΩ⟩, hEq.symm⟩⟩

/-- Compactness of the fixed-point set $\{x \in \Omega \mid F(x) = x\}$ of a continuous map
$F : E \to E$ with compact image closure on a closed set $\Omega \subseteq E$. -/
theorem isCompact_fixedPoints_of_hasCompactImageClosure {Ω : Set E} {F : E → E}
    (hΩ_closed : IsClosed Ω) (hF_cont : Continuous F) (hF_comp : HasCompactImageClosure F Ω) :
    IsCompact {x : E | x ∈ Ω ∧ F x = x} :=
  hF_comp.of_isClosed_subset (hΩ_closed.inter (isClosed_eq hF_cont continuous_id))
    fun x ⟨hxΩ, hxF⟩ ↦ subset_closure ⟨x, hxΩ, hxF⟩

/-- The one-parameter *a priori* bound homotopy $\mathscr{F}_t(x) := x - t F(x)$ associated with
$F : E \to E$ on a real normed space $E$. -/
def aPrioriFamily [NormedSpace ℝ E] (F : E → E) (t : ℝ) (x : E) : E := x - t • F x

/-- Definitional equality for `Dynamics.aPrioriFamily`. -/
theorem aPrioriFamily_def [NormedSpace ℝ E] (F : E → E) :
    aPrioriFamily F = fun t x ↦ x - t • F x := rfl

/-- Evaluation formula for `Dynamics.aPrioriFamily`: `aPrioriFamily F t x = x - t • F x`. -/
@[simp, grind =]
theorem aPrioriFamily_apply [NormedSpace ℝ E] (F : E → E) (t : ℝ) (x : E) :
    aPrioriFamily F t x = x - t • F x := rfl

/-- At $t = 0$, $\mathscr{F}_0 = \mathrm{id}_E$. -/
@[simp]
theorem aPrioriFamily_zero [NormedSpace ℝ E] (F : E → E) : aPrioriFamily F 0 = id := by
  ext x; simp

/-- At $t = 1$, $\mathscr{F}_1(x) = x - F(x)$. -/
theorem aPrioriFamily_one [NormedSpace ℝ E] (F : E → E) (x : E) :
    aPrioriFamily F 1 x = x - F x := by simp

/-- If $F : E \to E$ is $G$-equivariant, then $\mathscr{F}_t$ is $G$-equivariant for every
$t \in \mathbb{R}$. -/
theorem aPrioriFamily_isEquivariant [NormedSpace ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
    {F : E → E} (hF : MulAction.IsEquivariant G F) (t : ℝ) :
    MulAction.IsEquivariant G (aPrioriFamily F t) :=
  (MulAction.IsEquivariant.id G E).sub (hF.smul t)

/-- Under the *a priori* bound ($\mathscr{F}_t(x) = 0 \implies \|x\| < R$ for all $t \in [0, 1]$),
$\mathscr{F}_t$ vanishes nowhere on $\partial B_R(0)$. -/
theorem aPrioriFamily_ne_zero_on_frontier_ball [NormedSpace ℝ E] {F : E → E} {R : ℝ}
    (hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, aPrioriFamily F t x = 0 → ‖x‖ < R)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : E} (hx : x ∈ frontier (Metric.ball (0 : E) R)) :
    aPrioriFamily F t x ≠ 0 := by
  intro h0
  have hmem : x ∈ Metric.ball (0 : E) R := by simpa [dist_zero_right] using hbnd t ht x h0
  exact hx.2 ((Metric.isOpen_ball : IsOpen (Metric.ball (0 : E) R)).interior_eq.symm ▸ hmem)

/-- Under norm-isometric $G$-action and the *a priori* bound on $B_R(0)$, $\mathscr{F}_t$ is an
admissible $G$-homotopy on $B_R(0)$. -/
theorem aPrioriFamily_isAdmissibleGHomotopy [NormedSpace ℝ E] [DistribMulAction G E]
    [SMulCommClass G ℝ E] (hiso : ∀ (g : G) (x : E), ‖g • x‖ = ‖x‖)
    {F : E → E} {R : ℝ} (hF : MulAction.IsEquivariant G F)
    (hF_cont : ContinuousOn F (closure (Metric.ball (0 : E) R)))
    (hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, aPrioriFamily F t x = 0 → ‖x‖ < R) :
    IsAdmissibleGHomotopy G (aPrioriFamily F) (Metric.ball (0 : E) R) := by
  refine ⟨fun t ht ↦ ⟨Metric.isOpen_ball, Metric.isBounded_ball, ?_,
    aPrioriFamily_isEquivariant hF t,
    continuousOn_id.sub (continuousOn_const.smul hF_cont),
    fun x hx ↦ aPrioriFamily_ne_zero_on_frontier_ball hbnd ht hx⟩,
    continuousOn_snd.sub (continuousOn_fst.smul (hF_cont.comp continuousOn_snd fun _ hp ↦ hp.2))⟩
  rw [PaperLib.MulAction.isInvariantSet_iff]
  intro g x hx
  simp only [Metric.mem_ball, dist_zero_right] at hx ⊢
  rwa [hiso g x]

/-- Under the *a priori* bound on $B_R(0)$ ($R > 0$), homotopy invariance and normalization yield
`T.deg (aPrioriFamily F 1) (Metric.ball 0 R) = 1`. -/
theorem equivariantDegree_aPrioriFamily_eq_one [Finite G] [NormedSpace ℝ E] [DistribMulAction G E]
    [SMulCommClass G ℝ E] (T : EquivariantDegreeTheory G E)
    (hiso : ∀ (g : G) (x : E), ‖g • x‖ = ‖x‖) {F : E → E} {R : ℝ} (hR : 0 < R)
    (hF : MulAction.IsEquivariant G F)
    (hF_cont : ContinuousOn F (closure (Metric.ball (0 : E) R)))
    (hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, aPrioriFamily F t x = 0 → ‖x‖ < R) :
    T.deg (aPrioriFamily F 1) (Metric.ball (0 : E) R) = 1 := by
  have hhom := aPrioriFamily_isAdmissibleGHomotopy hiso hF hF_cont hbnd
  rw [T.homotopy (aPrioriFamily F) (Metric.ball (0 : E) R) hhom
      1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩,
    aPrioriFamily_zero,
    T.normalization_of_mem (isAdmissibleGPair_id_ball hiso hR) (Metric.mem_ball_self hR)]

/-- Under the *a priori* bound on $B_R(0)$ ($R > 0$),
`T.deg (fun x ↦ x - F x) (Metric.ball 0 R) = 1`. -/
theorem equivariantDegree_aPriori_ball_eq_one [Finite G] [NormedSpace ℝ E] [DistribMulAction G E]
    [SMulCommClass G ℝ E] (T : EquivariantDegreeTheory G E)
    (hiso : ∀ (g : G) (x : E), ‖g • x‖ = ‖x‖) {F : E → E} {R : ℝ} (hR : 0 < R)
    (hF : MulAction.IsEquivariant G F)
    (hF_cont : ContinuousOn F (closure (Metric.ball (0 : E) R)))
    (hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, aPrioriFamily F t x = 0 → ‖x‖ < R) :
    T.deg (fun x ↦ x - F x) (Metric.ball (0 : E) R) = 1 := by
  simp_rw [← aPrioriFamily_one F]
  exact equivariantDegree_aPrioriFamily_eq_one T hiso hR hF hF_cont hbnd

/-- Under the *a priori* bound on $B_R(0)$ ($R > 0$), the top $(G)$-coefficient of
`T.deg (aPrioriFamily F 1) (Metric.ball 0 R)` equals $1$. -/
theorem coeff_top_equivariantDegree_aPriori_ball [Finite G] [NormedSpace ℝ E] [DistribMulAction G E]
    [SMulCommClass G ℝ E] (T : EquivariantDegreeTheory G E)
    (hiso : ∀ (g : G) (x : E), ‖g • x‖ = ‖x‖) {F : E → E} {R : ℝ} (hR : 0 < R)
    (hF : MulAction.IsEquivariant G F)
    (hF_cont : ContinuousOn F (closure (Metric.ball (0 : E) R)))
    (hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, aPrioriFamily F t x = 0 → ‖x‖ < R) :
    (T.deg (aPrioriFamily F 1) (Metric.ball (0 : E) R)).coeff (OrbitType.mk ⊤) = 1 := by
  rw [equivariantDegree_aPrioriFamily_eq_one T hiso hR hF hF_cont hbnd, BurnsideRing.one_def,
    ← OrbitType.top_def, BurnsideRing.coeff_basis_self]

/-- On a finite-dimensional real normed $G$-representation $E$, `regularEquivariantDegree` evaluates
on `(aPrioriFamily F 0, Metric.ball 0 R)` ($R > 0$) to $1_{A(G)}$. -/
theorem regularEquivariantDegree_aPrioriFamily_zero_eq_one [Finite G] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
    (F : E → E) {R : ℝ} (hR : 0 < R) :
    regularEquivariantDegree G E (aPrioriFamily F 0) (Metric.ball (0 : E) R) = 1 := by
  rw [aPrioriFamily_zero, regularEquivariantDegree_id_of_mem (Metric.mem_ball_self hR)]

/-- Fixed-point existence in $B_R(0)^G$ from `regularEquivariantDegree = 1`. -/
theorem exists_fixedPoint_of_regularEquivariantDegree_ball [Finite G] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
    {F : E → E} {R : ℝ} (hF : MulAction.IsEquivariant G F)
    (hiso : ∀ (g : G) (x : E), ‖g • x‖ = ‖x‖)
    (hdeg : regularEquivariantDegree G E (aPrioriFamily F 1) (Metric.ball (0 : E) R) = 1) :
    ∃ x ∈ Metric.ball (0 : E) R ∩ MulAction.fixedPointsSet (⊤ : Subgroup G) E, F x = x := by
  have hball_inv : PaperLib.MulAction.IsInvariantSet G (Metric.ball (0 : E) R) := by
    rw [PaperLib.MulAction.isInvariantSet_iff]
    intro g x hx; simp only [Metric.mem_ball, dist_zero_right] at hx ⊢; rwa [hiso g x]
  have hcoeff :
      (regularEquivariantDegree G E (aPrioriFamily F 1) (Metric.ball (0 : E) R)).coeff
        (OrbitType.mk ⊤) ≠ 0 := by
    rw [hdeg, BurnsideRing.one_def, ← OrbitType.top_def, BurnsideRing.coeff_basis_self]
    exact one_ne_zero
  rcases regularEquivariantDegree_existence (aPrioriFamily_isEquivariant hF 1) hball_inv hcoeff with
    ⟨x, hx, h0⟩
  rw [aPrioriFamily_one, sub_eq_zero] at h0
  exact ⟨x, hx, h0.symm⟩

/-- Equivariant *a priori* bound fixed-point theorem on $B_R(0)$ ($R > 0$): if $F : E \to E$ is
$G$-equivariant and continuous on $\overline{B_R(0)}$, $G$ acts by norm isometries, and every
solution of $x = t F(x)$ ($t \in [0, 1]$) satisfies $\|x\| < R$, then there exists $x \in B_R(0)^G$
with $F(x) = x$. -/
theorem exists_fixedPoint_of_aPriori_bound_ball [Finite G] [NormedSpace ℝ E] [DistribMulAction G E]
    [SMulCommClass G ℝ E] (T : EquivariantDegreeTheory G E)
    (hiso : ∀ (g : G) (x : E), ‖g • x‖ = ‖x‖) {F : E → E} {R : ℝ} (hR : 0 < R)
    (hF : MulAction.IsEquivariant G F)
    (hF_cont : ContinuousOn F (closure (Metric.ball (0 : E) R)))
    (hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, aPrioriFamily F t x = 0 → ‖x‖ < R) :
    ∃ x ∈ Metric.ball (0 : E) R ∩ MulAction.fixedPointsSet (⊤ : Subgroup G) E, F x = x := by
  have hcoeff :
      (T.deg (aPrioriFamily F 1) (Metric.ball (0 : E) R)).coeff (OrbitType.mk ⊤) ≠ 0 := by
    rw [coeff_top_equivariantDegree_aPriori_ball T hiso hR hF hF_cont hbnd]
    exact one_ne_zero
  have hadm : IsAdmissibleGPair G (aPrioriFamily F 1) (Metric.ball (0 : E) R) :=
    (aPrioriFamily_isAdmissibleGHomotopy hiso hF hF_cont hbnd).admissible_at ⟨zero_le_one, le_rfl⟩
  rcases T.existence (aPrioriFamily F 1) (Metric.ball (0 : E) R) ⊤ hadm hcoeff with ⟨x, hx, h0⟩
  rw [aPrioriFamily_one, sub_eq_zero] at h0
  exact ⟨x, hx, h0.symm⟩

/-- The open annulus $\Omega(r, R) := \{x \in E \mid r < \|x\| < R\}$ in a normed additive
commutative group $E$. -/
def openAnnulus (r R : ℝ) : Set E := {x : E | r < ‖x‖ ∧ ‖x‖ < R}

/-- Definitional equality for `Dynamics.openAnnulus`. -/
theorem openAnnulus_def (r R : ℝ) :
    (openAnnulus r R : Set E) = {x : E | r < ‖x‖ ∧ ‖x‖ < R} := rfl

/-- Membership characterization for `Dynamics.openAnnulus`. -/
@[simp, grind =]
theorem mem_openAnnulus_iff {r R : ℝ} {x : E} :
    x ∈ openAnnulus r R ↔ r < ‖x‖ ∧ ‖x‖ < R := Iff.rfl

/-- The open annulus $\Omega(r, R)$ equals $B_R(0) \setminus \overline{B_r(0)}$. -/
theorem openAnnulus_eq_ball_diff_closedBall (r R : ℝ) :
    (openAnnulus r R : Set E) = Metric.ball (0 : E) R \ Metric.closedBall (0 : E) r := by
  ext x
  simp [openAnnulus, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, And.comm]

/-- The open annulus $\Omega(r, R)$ is open in $E$. -/
theorem isOpen_openAnnulus (r R : ℝ) : IsOpen (openAnnulus r R : Set E) := by
  rw [openAnnulus_eq_ball_diff_closedBall]
  exact Metric.isOpen_ball.sdiff Metric.isClosed_closedBall

/-- The open annulus $\Omega(r, R)$ is bounded in $E$. -/
theorem isBounded_openAnnulus (r R : ℝ) : Bornology.IsBounded (openAnnulus r R : Set E) := by
  rw [openAnnulus_eq_ball_diff_closedBall]
  exact Metric.isBounded_ball.subset Set.sdiff_subset

/-- In $\mathbb{R}$, $1 \in \Omega(0, 2)$. -/
theorem one_mem_openAnnulus_real : (1 : ℝ) ∈ openAnnulus (0 : ℝ) 2 := by simp

/-- For $0 \le r$, the origin $0$ does not belong to $\Omega(r, R)$. -/
theorem zero_notMem_openAnnulus {r R : ℝ} (hr : 0 ≤ r) : (0 : E) ∉ openAnnulus r R := by
  simp [not_lt_of_ge hr]

/-- Under a norm-isometric $G$-action on $E$, $\Omega(r, R)$ is $G$-invariant. -/
theorem isInvariantSet_openAnnulus [MulAction G E]
    (hiso : ∀ (g : G) (x : E), ‖g • x‖ = ‖x‖) (r R : ℝ) :
    PaperLib.MulAction.IsInvariantSet G (openAnnulus r R : Set E) := by
  rw [PaperLib.MulAction.isInvariantSet_iff]
  intro g x hx
  simp only [mem_openAnnulus_iff, hiso g x] at hx ⊢
  exact hx

/-- The open annulus $\Omega(r, R)$ and the inner ball $B_r(0)$ are disjoint. -/
theorem disjoint_openAnnulus_ball (r R : ℝ) :
    Disjoint (openAnnulus r R : Set E) (Metric.ball (0 : E) r) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hr : r < ‖x‖ := hx₁.1
  simp only [Metric.mem_ball, dist_zero_right] at hx₂
  linarith

private lemma openAnnulus_ball_additivity_conditions {f : E → E} {r R : ℝ} (hrR : r < R)
    (hsphere : ∀ x : E, ‖x‖ = r → f x ≠ 0) :
    (openAnnulus r R : Set E) ⊆ Metric.ball (0 : E) R ∧
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) R ∧
      ∀ x : E, x ∈ Metric.ball (0 : E) R → f x = 0 →
        x ∈ openAnnulus r R ∨ x ∈ Metric.ball (0 : E) r := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hxR hfx0 ↦ ?_⟩
  · simp only [Metric.mem_ball, dist_zero_right]; exact hx.2
  · simp only [Metric.mem_ball, dist_zero_right] at hx ⊢; linarith
  · simp only [Metric.mem_ball, dist_zero_right] at hxR
    rcases lt_trichotomy r ‖x‖ with hlt | heq | hgt
    · exact Or.inl ⟨hlt, hxR⟩
    · exact False.elim (hsphere x heq.symm hfx0)
    · exact Or.inr (by simpa [dist_zero_right] using hgt)

private lemma norm_smul_eq_of_isInvariantSet_ball [NormedSpace ℝ E] [DistribMulAction G E]
    [SMulCommClass G ℝ E] {R : ℝ} (hR : 0 < R)
    (hinv : PaperLib.MulAction.IsInvariantSet G (Metric.ball (0 : E) R))
    (g : G) (x : E) : ‖g • x‖ = ‖x‖ := by
  have hle : ∀ (g : G) (x : E), ‖g • x‖ ≤ ‖x‖ := by
    intro g x
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hpos : 0 < ‖x‖ + ε := by linarith [norm_nonneg x]
    set c : ℝ := R / (‖x‖ + ε)
    have hc : 0 < c := div_pos hR hpos
    have hmem : c • x ∈ Metric.ball (0 : E) R := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le, c]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
      nlinarith
    have hmem' : g • (c • x) ∈ Metric.ball (0 : E) R :=
      PaperLib.MulAction.isInvariantSet_iff.mp hinv g hmem
    rw [smul_comm] at hmem'
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le, c] at hmem'
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos] at hmem'
    nlinarith
  exact le_antisymm (hle g x) (by simpa using hle g⁻¹ (g • x))

/-- Annulus degree subtraction formula for an axiomatic `EquivariantDegreeTheory`: for $r < R$ and
any map $f : E \to E$ forming an admissible $G$-pair on $B_R(0)$ and omitting $0$ on $\|x\| = r$,
`T.deg f (openAnnulus r R) = T.deg f (Metric.ball 0 R) - T.deg f (Metric.ball 0 r)`. -/
theorem equivariantDegree_openAnnulus_eq_sub [Finite G] [NormedSpace ℝ E] [DistribMulAction G E]
    [SMulCommClass G ℝ E] (T : EquivariantDegreeTheory G E) (f : E → E) {r R : ℝ} (hrR : r < R)
    (hf : IsAdmissibleGPair G f (Metric.ball (0 : E) R))
    (hsphere : ∀ x : E, ‖x‖ = r → f x ≠ 0) :
    T.deg f (openAnnulus r R) =
      T.deg f (Metric.ball (0 : E) R) - T.deg f (Metric.ball (0 : E) r) := by
  have ⟨hsub1, hsub2, hzeros⟩ := openAnnulus_ball_additivity_conditions hrR hsphere
  have ⟨hinv1, hinv2⟩ : PaperLib.MulAction.IsInvariantSet G (openAnnulus r R : Set E) ∧
      PaperLib.MulAction.IsInvariantSet G (Metric.ball (0 : E) r) := by
    by_cases hR : 0 < R
    · have hiso := norm_smul_eq_of_isInvariantSet_ball hR hf.isInvariant
      refine ⟨isInvariantSet_openAnnulus hiso r R, ?_⟩
      rw [PaperLib.MulAction.isInvariantSet_iff]
      intro g x hx
      simp only [Metric.mem_ball, dist_zero_right] at hx ⊢
      rwa [hiso g x]
    · have hA : (openAnnulus r R : Set E) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        not_lt.mpr (le_trans (not_lt.mp hR) (norm_nonneg x)) hx.2
      have hB : Metric.ball (0 : E) r = ∅ := Metric.ball_eq_empty.mpr (by linarith)
      rw [hA, hB]
      exact ⟨PaperLib.MulAction.isInvariantSet_empty, PaperLib.MulAction.isInvariantSet_empty⟩
  have hadd : T.deg f (Metric.ball (0 : E) R) =
      T.deg f (openAnnulus r R) + T.deg f (Metric.ball (0 : E) r) :=
    T.additivity f (Metric.ball (0 : E) R) (openAnnulus r R) (Metric.ball (0 : E) r) hf
      (isOpen_openAnnulus r R) Metric.isOpen_ball hinv1 hinv2
      (disjoint_openAnnulus_ball r R) hsub1 hsub2 fun x ⟨hxR, hfx0⟩ ↦ hzeros x hxR hfx0
  rw [hadd, add_sub_cancel_right]

/-- Under the *a priori* bound on $B_R(0)$ ($0 < R$, $r < R$) and non-vanishing of $\mathscr{F}_1$
on $\|x\| = r$,
$G\text{-}\mathrm{deg}(\mathscr{F}_1, \Omega(r, R)) = (G) -
G\text{-}\mathrm{deg}(\mathscr{F}_1, B_r(0))$.
-/
theorem equivariantDegree_openAnnulus_eq_one_sub [Finite G] [NormedSpace ℝ E] [DistribMulAction G E]
    [SMulCommClass G ℝ E] (T : EquivariantDegreeTheory G E)
    (hiso : ∀ (g : G) (x : E), ‖g • x‖ = ‖x‖) {F : E → E} {r R : ℝ} (hR : 0 < R) (hrR : r < R)
    (hF : MulAction.IsEquivariant G F)
    (hF_cont : ContinuousOn F (closure (Metric.ball (0 : E) R)))
    (hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, aPrioriFamily F t x = 0 → ‖x‖ < R)
    (hsphere : ∀ x : E, ‖x‖ = r → aPrioriFamily F 1 x ≠ 0) :
    T.deg (aPrioriFamily F 1) (openAnnulus r R) =
      BurnsideRing.basis ⊤ - T.deg (aPrioriFamily F 1) (Metric.ball (0 : E) r) := by
  have hadm : IsAdmissibleGPair G (aPrioriFamily F 1) (Metric.ball (0 : E) R) :=
    (aPrioriFamily_isAdmissibleGHomotopy hiso hF hF_cont hbnd).admissible_at ⟨zero_le_one, le_rfl⟩
  rw [equivariantDegree_openAnnulus_eq_sub T (aPrioriFamily F 1) hrR hadm hsphere,
    equivariantDegree_aPrioriFamily_eq_one T hiso hR hF hF_cont hbnd, BurnsideRing.one_def]

/-- Annulus degree subtraction formula for `fixedPointRegularDegreeSubgroup` on a
finite-dimensional real normed $G$-representation $E$. -/
theorem fixedPointRegularDegreeSubgroup_openAnnulus_eq_sub [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
    (H : Subgroup G) (f : E → E) {r R : ℝ} (hrR : r < R)
    (hfin : {x : E | x ∈ Metric.ball (0 : E) R ∩ MulAction.fixedPointsSet H E ∧ f x = 0}.Finite)
    (hsphere : ∀ x : E, ‖x‖ = r → f x ≠ 0) :
    fixedPointRegularDegreeSubgroup G E H f (openAnnulus r R) =
      fixedPointRegularDegreeSubgroup G E H f (Metric.ball (0 : E) R) -
        fixedPointRegularDegreeSubgroup G E H f (Metric.ball (0 : E) r) := by
  have ⟨hsub1, hsub2, hzeros⟩ := openAnnulus_ball_additivity_conditions hrR hsphere
  have hadd : fixedPointRegularDegreeSubgroup G E H f (Metric.ball (0 : E) R) =
      fixedPointRegularDegreeSubgroup G E H f (openAnnulus r R) +
        fixedPointRegularDegreeSubgroup G E H f (Metric.ball (0 : E) r) :=
    fixedPointRegularDegreeSubgroup_additivity hfin (disjoint_openAnnulus_ball r R)
      hsub1 hsub2 fun x ⟨⟨hxR, _⟩, hfx0⟩ ↦ hzeros x hxR hfx0
  rw [hadd, add_sub_cancel_right]

/-- Burnside-ring annulus degree subtraction formula for `regularEquivariantDegree` on a
finite-dimensional real normed $G$-representation $E$. -/
theorem regularEquivariantDegree_openAnnulus_eq_sub [Finite G] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
    (f : E → E) {r R : ℝ} (hrR : r < R)
    (hfin : ∀ oL : OrbitType G,
      {x : E | x ∈ Metric.ball (0 : E) R ∩ MulAction.fixedPointsSet oL.out E ∧ f x = 0}.Finite)
    (hsphere : ∀ x : E, ‖x‖ = r → f x ≠ 0)
    (hmark_r : ∀ oL : OrbitType G,
      BurnsideRing.mark oL (regularEquivariantDegree G E f (Metric.ball (0 : E) r)) =
        fixedPointRegularDegree G E oL f (Metric.ball (0 : E) r)) :
    regularEquivariantDegree G E f (openAnnulus r R) =
      regularEquivariantDegree G E f (Metric.ball (0 : E) R) -
        regularEquivariantDegree G E f (Metric.ball (0 : E) r) := by
  have hadd : (fun oL : OrbitType G ↦ fixedPointRegularDegree G E oL f (Metric.ball (0 : E) R)) =
      fun oL ↦ fixedPointRegularDegree G E oL f (openAnnulus r R) +
        fixedPointRegularDegree G E oL f (Metric.ball (0 : E) r) := by
    ext oL
    have hsub := fixedPointRegularDegreeSubgroup_openAnnulus_eq_sub oL.out f hrR (hfin oL) hsphere
    simp only [fixedPointRegularDegree_eq_subgroup]
    linarith
  have hdeg : regularEquivariantDegree G E f (Metric.ball (0 : E) R) =
      regularEquivariantDegree G E f (openAnnulus r R) +
        regularEquivariantDegree G E f (Metric.ball (0 : E) r) := by
    simp only [regularEquivariantDegree_eq_ofMarks] at hmark_r ⊢
    rw [hadd, BurnsideRing.ofMarks_add_of_mark_eq hmark_r]
  rw [hdeg, add_sub_cancel_right]

/-- Existence of a nonzero $H_0$-fixed point in $\Omega(r, R)$ ($0 \le r$) via
`regularEquivariantDegree`. -/
theorem exists_nontrivial_fixedPoint_in_openAnnulus_of_regularEquivariantDegree
    [Finite G] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DistribMulAction G E] [SMulCommClass G ℝ E]
    {F : E → E} {r R : ℝ} (hr : 0 ≤ r) (hF : MulAction.IsEquivariant G F)
    (hiso : ∀ (g : G) (x : E), ‖g • x‖ = ‖x‖) (H₀ : Subgroup G)
    (hcoeff : (regularEquivariantDegree G E (aPrioriFamily F 1) (openAnnulus r R)).coeff
      (OrbitType.mk H₀) ≠ 0) :
    ∃ x ∈ openAnnulus r R ∩ MulAction.fixedPointsSet H₀ E, x ≠ 0 ∧ F x = x := by
  rcases regularEquivariantDegree_existence (aPrioriFamily_isEquivariant hF 1)
    (isInvariantSet_openAnnulus hiso r R) hcoeff with ⟨x, ⟨hxA, hxH⟩, h0⟩
  rw [aPrioriFamily_one, sub_eq_zero] at h0
  exact ⟨x, ⟨hxA, hxH⟩, fun hx0 ↦ zero_notMem_openAnnulus hr (hx0 ▸ hxA), h0.symm⟩

/-- Existence of a nonzero $H_0$-fixed point in $\Omega(r, R)$ ($0 \le r$) via an axiomatic
`EquivariantDegreeTheory` on an admissible $G$-pair $(\mathscr{F}_1, \Omega(r, R))$. -/
theorem exists_nontrivial_fixedPoint_in_openAnnulus [Finite G] [NormedSpace ℝ E]
    [DistribMulAction G E] [SMulCommClass G ℝ E]
    (T : EquivariantDegreeTheory G E) {F : E → E} {r R : ℝ} (hr : 0 ≤ r) (H₀ : Subgroup G)
    (hadm : IsAdmissibleGPair G (aPrioriFamily F 1) (openAnnulus r R))
    (hcoeff : (T.deg (aPrioriFamily F 1) (openAnnulus r R)).coeff (OrbitType.mk H₀) ≠ 0) :
    ∃ x ∈ openAnnulus r R ∩ MulAction.fixedPointsSet H₀ E, x ≠ 0 ∧ F x = x := by
  rcases T.existence (aPrioriFamily F 1) (openAnnulus r R) H₀ hadm hcoeff with ⟨x, ⟨hxA, hxH⟩, h0⟩
  rw [aPrioriFamily_one, sub_eq_zero] at h0
  exact ⟨x, ⟨hxA, hxH⟩, fun hx0 ↦ zero_notMem_openAnnulus hr (hx0 ▸ hxA), h0.symm⟩

/-- Existence of a nonzero $H_0$-fixed point in $\Omega(r, R)$ ($0 < r < R$) under the *a priori*
bound on $B_R(0)$ and non-vanishing $(H_0)$-coefficient of
$(G) - G\text{-}\mathrm{deg}(\mathscr{F}_1, B_r(0))$.
-/
theorem exists_nontrivial_fixedPoint_in_openAnnulus_of_one_sub
    [Finite G] [NormedSpace ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
    (T : EquivariantDegreeTheory G E) (hiso : ∀ (g : G) (x : E), ‖g • x‖ = ‖x‖)
    {F : E → E} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hF : MulAction.IsEquivariant G F)
    (hF_cont : ContinuousOn F (closure (Metric.ball (0 : E) R)))
    (hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, aPrioriFamily F t x = 0 → ‖x‖ < R)
    (hsphere : ∀ x : E, ‖x‖ = r → aPrioriFamily F 1 x ≠ 0) (H₀ : Subgroup G)
    (hcoeff : (BurnsideRing.basis ⊤ - T.deg (aPrioriFamily F 1) (Metric.ball (0 : E) r)).coeff
      (OrbitType.mk H₀) ≠ 0) :
    ∃ x ∈ openAnnulus r R ∩ MulAction.fixedPointsSet H₀ E, x ≠ 0 ∧ F x = x := by
  have hR : 0 < R := lt_trans hr hrR
  have hadm_ball : IsAdmissibleGPair G (aPrioriFamily F 1) (Metric.ball (0 : E) R) :=
    (aPrioriFamily_isAdmissibleGHomotopy hiso hF hF_cont hbnd).admissible_at ⟨zero_le_one, le_rfl⟩
  have ⟨hsub1, _, hzeros⟩ := openAnnulus_ball_additivity_conditions hrR hsphere
  have hadm_ann : IsAdmissibleGPair G (aPrioriFamily F 1) (openAnnulus r R) := by
    refine ⟨isOpen_openAnnulus r R, isBounded_openAnnulus r R, isInvariantSet_openAnnulus hiso r R,
      hadm_ball.isEquivariant, hadm_ball.continuousOn.mono (closure_mono hsub1), fun x hx h0 ↦ ?_⟩
    by_cases hxR : x ∈ Metric.ball (0 : E) R
    · rcases hzeros x hxR h0 with hxA | hxr
      · exact hx.2 ((isOpen_openAnnulus (E := E) r R).interior_eq.symm ▸ hxA)
      · exact Set.disjoint_left.mp
          ((disjoint_openAnnulus_ball (E := E) r R).closure_left Metric.isOpen_ball) hx.1 hxr
    · exact hadm_ball.ne_zero_on_frontier x
        ⟨closure_mono hsub1 hx.1, hadm_ball.isOpen.interior_eq.symm ▸ hxR⟩ h0
  rw [← equivariantDegree_openAnnulus_eq_one_sub T hiso hR hrR hF hF_cont hbnd hsphere] at hcoeff
  exact exists_nontrivial_fixedPoint_in_openAnnulus T hr.le H₀ hadm_ann hcoeff

/-- Concrete non-vacuity witness for `exists_fixedPoint_of_aPriori_bound_ball` under
$\mathbb{Z}^\times$ acting on $\mathbb{R}$ for the contraction $F(x) = x / 2$ on $B_1(0)$. -/
theorem exists_fixedPoint_halving_ball_units_int :
    ∃ x ∈ Metric.ball (0 : ℝ) 1 ∩ MulAction.fixedPointsSet (⊤ : Subgroup ℤˣ) ℝ, x / 2 = x := by
  refine exists_fixedPoint_of_aPriori_bound_ball unitsIntRealEquivariantDegreeTheory
    (fun g x ↦ by rcases Int.units_eq_one_or g with rfl | rfl <;> simp [Units.smul_def])
    zero_lt_one ?_ (continuous_id.div_const 2).continuousOn ?_
  · rw [MulAction.isEquivariant_iff]
    intro g x
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp [Units.smul_def, neg_div]
  · intro t ht x h0
    simp only [aPrioriFamily_apply, smul_eq_mul] at h0
    have hx0 : x = 0 := by nlinarith [ht.1, ht.2]
    simp [hx0]

end APrioriBoundsAndAnnulus

end Dynamics
