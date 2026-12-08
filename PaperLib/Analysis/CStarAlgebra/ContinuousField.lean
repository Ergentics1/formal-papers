module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.CStarAlgebra.Quotient

import Mathlib.Topology.UrysohnsLemma

/-!
# Fell's Continuous Fields of $C^*$-Algebras and Asymptotic Fields over $\mathbb{N} \cup \{\infty\}$

This module formalizes Fell and Dixmier's theory of continuous fields of (possibly non-unital)
complex $C^*$-algebras over topological spaces, their equivalence with $C_0(T)$-module closure over
locally compact Hausdorff spaces, trivial $C(T, B)$ and $C_0(T, B)$ fields, and asymptotic
continuous fields over $\mathbb{N} \cup \{\infty\}$ (`OnePoint ℕ`) constructed from contractive,
$*$-preserving, asymptotically multiplicative, and asymptotically isometric linear maps
$\beta_n : A_\infty \to A_n$.

## Main declarations

- `CStarAlgebra.IsContinuousField`, `CStarAlgebra.IsContinuousField.fiberEquiv`,
  `CStarAlgebra.IsContinuousField.exists_smul_zeroAtInfty`,
  `CStarAlgebra.isContinuousField_iff_zeroAtInfty_smul`,
  `CStarAlgebra.IsContinuousField.comp_starAlgEquiv`, `CStarAlgebra.IsContinuousField.map_fiber`,
  `CStarAlgebra.IsContinuousField.comapHomeomorph`,
  `CStarAlgebra.IsContinuousField.eq_zero_of_dense`,
  `CStarAlgebra.lpStarAlgHom`, `CStarAlgebra.IsContinuousField.norm_eq_sSup_of_compactSpace`,
  `CStarAlgebra.IsContinuousField.exists_norm_eq_of_compactSpace`: Fell–Dixmier axioms,
  $C_0(T)$-module characterization, structural invariance, dense faithfulness, isometric
  $\ell^\infty$-embedding, and compact supremum norm.
- `CStarAlgebra.continuousMapEval`, `CStarAlgebra.isContinuousField_continuousMap`,
  `CStarAlgebra.zeroAtInftyEval`, `CStarAlgebra.isContinuousField_zeroAtInfty`: trivial continuous
  fields $C(T, B)$ and $C_0(T, B)$.
- `CStarAlgebra.AsymptoticFiber`, `CStarAlgebra.asymptoticZeroIdeal`,
  `CStarAlgebra.asymptoticSection`, `CStarAlgebra.asymptoticSectionSumSubspace`,
  `CStarAlgebra.asymptoticFieldSubalgebra`, `CStarAlgebra.asymptoticFieldEval`,
  `CStarAlgebra.isContinuousField_asymptotic`,
  `CStarAlgebra.isContinuousField_asymptotic_of_homeomorph`: asymptotic continuous fields over
  `OnePoint ℕ` and homeomorphic bases.
- `CStarAlgebra.nontrivial_zeroAtInfty_real_complex`, `CStarAlgebra.asymptoticScalarMap`,
  `CStarAlgebra.isContinuousField_asymptoticScalarWitness`,
  `CStarAlgebra.not_isContinuousField_asymptoticZeroMapAlgebra`,
  `CStarAlgebra.not_isContinuousField_lp_onePoint_nat`,
  `CStarAlgebra.not_isContinuousField_const_Icc`, `CStarAlgebra.not_isContinuousField_const_real`,
  `CStarAlgebra.not_isContinuousField_restrict_Ioo`: positive and negative sharpness witnesses.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal ZeroAtInfty

namespace CStarAlgebra

/-! ### Fell–Dixmier Continuous Fields of $C^*$-Algebras -/

section FellAxioms

/-- A *continuous field of $C^*$-algebras* over a topological space $T$ (Fell 1961; Dixmier 1977)
consists of a complex $C^*$-algebra $A$, complex $C^*$-algebra fibers $(\mathrm{fiber}\,t)_{t \in
T}$, and surjective $*$-homomorphisms $\pi_t : A \to \mathrm{fiber}\,t$ separating points of $A$
such that:
1. for every $a \in A$, $t \mapsto \|\pi_t(a)\|$ is continuous on $T$ and vanishes at infinity
   along `cocompact T` (automatic when $T$ is compact);
2. *local closure* (Dixmier axiom (iv) for $C_0$-sections): any section $x \in \prod_{t \in T}
   \mathrm{fiber}\,t$ with $\|x_t\| \to 0$ along `cocompact T` that is locally approximable at
   every $t \in T$ by sections in $A$ arises as $x_t = \pi_t(a)$ for some $a \in A$. -/
def IsContinuousField (T : Type*) [TopologicalSpace T] (A : Type*) [NonUnitalCStarAlgebra A]
    (fiber : T → Type*) [∀ t, NonUnitalCStarAlgebra (fiber t)] (π : ∀ t, A →⋆ₙₐ[ℂ] fiber t) :
    Prop :=
  (∀ t, Function.Surjective (π t)) ∧
  (∀ a : A, (∀ t, π t a = 0) → a = 0) ∧
  (∀ a : A, Continuous fun t ↦ ‖π t a‖) ∧
  (∀ a : A, Tendsto (fun t ↦ ‖π t a‖) (cocompact T) (𝓝 0)) ∧
  (∀ x : ∀ t, fiber t,
    Tendsto (fun t ↦ ‖x t‖) (cocompact T) (𝓝 0) →
    (∀ t : T, ∀ ε > 0, ∃ a : A, ∀ᶠ s in 𝓝 t, ‖x s - π s a‖ < ε) →
    ∃ a : A, ∀ t, π t a = x t)

variable {T : Type*} [TopologicalSpace T] {A : Type*} [NonUnitalCStarAlgebra A]
  {fiber : T → Type*} [∀ t, NonUnitalCStarAlgebra (fiber t)] {π : ∀ t, A →⋆ₙₐ[ℂ] fiber t}

/-- Definitional unfolding of `CStarAlgebra.IsContinuousField`. -/
theorem isContinuousField_def :
    IsContinuousField T A fiber π ↔
      (∀ t, Function.Surjective (π t)) ∧
      (∀ a : A, (∀ t, π t a = 0) → a = 0) ∧
      (∀ a : A, Continuous fun t ↦ ‖π t a‖) ∧
      (∀ a : A, Tendsto (fun t ↦ ‖π t a‖) (cocompact T) (𝓝 0)) ∧
      (∀ x : ∀ t, fiber t,
        Tendsto (fun t ↦ ‖x t‖) (cocompact T) (𝓝 0) →
        (∀ t : T, ∀ ε > 0, ∃ a : A, ∀ᶠ s in 𝓝 t, ‖x s - π s a‖ < ε) →
        ∃ a : A, ∀ t, π t a = x t) := Iff.rfl

/-- Characterization of `CStarAlgebra.IsContinuousField`. -/
@[grind =]
theorem isContinuousField_iff :
    IsContinuousField T A fiber π ↔
      (∀ t, Function.Surjective (π t)) ∧
      (∀ a : A, (∀ t, π t a = 0) → a = 0) ∧
      (∀ a : A, Continuous fun t ↦ ‖π t a‖) ∧
      (∀ a : A, Tendsto (fun t ↦ ‖π t a‖) (cocompact T) (𝓝 0)) ∧
      (∀ x : ∀ t, fiber t,
        Tendsto (fun t ↦ ‖x t‖) (cocompact T) (𝓝 0) →
        (∀ t : T, ∀ ε > 0, ∃ a : A, ∀ᶠ s in 𝓝 t, ‖x s - π s a‖ < ε) →
        ∃ a : A, ∀ t, π t a = x t) := Iff.rfl

/-- In a continuous field of $C^*$-algebras, every fiber projection $\pi_t$ is surjective. -/
theorem IsContinuousField.surjective (h : IsContinuousField T A fiber π) (t : T) :
    Function.Surjective (π t) := h.1 t

/-- In a continuous field of $C^*$-algebras, any section vanishing at every fiber is zero. -/
theorem IsContinuousField.eq_zero_of_forall (h : IsContinuousField T A fiber π) (a : A)
    (ha : ∀ t, π t a = 0) : a = 0 := h.2.1 a ha

/-- In a continuous field of $C^*$-algebras, fiber evaluations separate points of $A$. -/
theorem IsContinuousField.eq_of_forall (h : IsContinuousField T A fiber π) {a b : A}
    (hab : ∀ t, π t a = π t b) : a = b :=
  sub_eq_zero.mp <| h.eq_zero_of_forall (a - b) fun t ↦ by rw [map_sub, hab t, sub_self]

/-- Extensionality of sections in a continuous field of $C^*$-algebras via fiber evaluations. -/
theorem IsContinuousField.ext_iff (h : IsContinuousField T A fiber π) {a b : A} :
    a = b ↔ ∀ t, π t a = π t b := ⟨fun hab _ ↦ hab ▸ rfl, h.eq_of_forall⟩

/-- In a continuous field of $C^*$-algebras, $t \mapsto \|\pi_t(a)\|$ is continuous on $T$. -/
theorem IsContinuousField.continuous_norm (h : IsContinuousField T A fiber π) (a : A) :
    Continuous fun t ↦ ‖π t a‖ := h.2.2.1 a

/-- In a continuous field of $C^*$-algebras, $t \mapsto \|\pi_t(a)\|$ vanishes at infinity along
`cocompact T`. -/
theorem IsContinuousField.tendsto_norm_cocompact (h : IsContinuousField T A fiber π) (a : A) :
    Tendsto (fun t ↦ ‖π t a‖) (cocompact T) (𝓝 0) := h.2.2.2.1 a

/-- Local closure (Dixmier axiom (iv)): any section vanishing at infinity and locally approximable
by elements of $A$ arises from an element of $A$. -/
theorem IsContinuousField.exists_of_locally_approx (h : IsContinuousField T A fiber π)
    (x : ∀ t, fiber t) (hx0 : Tendsto (fun t ↦ ‖x t‖) (cocompact T) (𝓝 0))
    (hloc : ∀ t : T, ∀ ε > 0, ∃ a : A, ∀ᶠ s in 𝓝 t, ‖x s - π s a‖ < ε) :
    ∃ a : A, ∀ t, π t a = x t :=
  h.2.2.2.2 x hx0 hloc

/-- Unique existence form of local closure in a continuous field of $C^*$-algebras. -/
theorem IsContinuousField.existsUnique_of_locally_approx (h : IsContinuousField T A fiber π)
    (x : ∀ t, fiber t) (hx0 : Tendsto (fun t ↦ ‖x t‖) (cocompact T) (𝓝 0))
    (hloc : ∀ t : T, ∀ ε > 0, ∃ a : A, ∀ᶠ s in 𝓝 t, ‖x s - π s a‖ < ε) :
    ∃! a : A, ∀ t, π t a = x t := by
  obtain ⟨a, ha⟩ := h.exists_of_locally_approx x hx0 hloc
  exact ⟨a, ha, fun b hb ↦ h.eq_of_forall fun t ↦ (hb t).trans (ha t).symm⟩

/-- Every continuous field of $C^*$-algebras is closed under pointwise multiplication by
$C_0(T, \mathbb{C})$. -/
theorem IsContinuousField.exists_smul_zeroAtInfty (h : IsContinuousField T A fiber π)
    (φ : C₀(T, ℂ)) (a : A) : ∃ b : A, ∀ t, π t b = φ t • π t a := by
  refine h.exists_of_locally_approx (fun t ↦ φ t • π t a) ?_ fun t ε hε ↦ ?_
  · refine squeeze_zero (g := fun t ↦ ‖φ t‖ * ‖a‖) (fun _ ↦ norm_nonneg _)
      (fun t ↦ (norm_smul (φ t) (π t a)).le.trans <|
        mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le (π t) a) (norm_nonneg _))
      ?_
    have hφ0 : Tendsto (fun t ↦ ‖φ t‖) (cocompact T) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp φ.zero_at_infty'
    simpa only [zero_mul] using hφ0.mul_const ‖a‖
  · refine ⟨φ t • a, ?_⟩
    have hlim : Tendsto (fun s ↦ ‖φ s - φ t‖ * ‖a‖) (𝓝 t) (𝓝 0) := by
      have hsub : Tendsto (fun s ↦ φ s - φ t) (𝓝 t) (𝓝 0) := by
        have hc : Tendsto (fun s ↦ φ s) (𝓝 t) (𝓝 (φ t)) := (map_continuous φ).continuousAt
        simpa only [sub_self] using hc.sub (tendsto_const_nhds (x := φ t))
      simpa only [zero_mul] using (tendsto_zero_iff_norm_tendsto_zero.mp hsub).mul_const ‖a‖
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with s hs
    have hle : ‖φ s • π s a - π s (φ t • a)‖ ≤ ‖φ s - φ t‖ * ‖a‖ := by
      rw [map_smul, ← sub_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le (π s) a) (norm_nonneg _)
    exact hle.trans_lt hs

/-- Unique $C_0(T, \mathbb{C})$-module action on sections of a continuous field of
$C^*$-algebras. -/
theorem IsContinuousField.existsUnique_smul_zeroAtInfty (h : IsContinuousField T A fiber π)
    (φ : C₀(T, ℂ)) (a : A) : ∃! b : A, ∀ t, π t b = φ t • π t a := by
  obtain ⟨b, hb⟩ := h.exists_smul_zeroAtInfty φ a
  exact ⟨b, hb, fun c hc ↦ h.eq_of_forall fun t ↦ (hc t).trans (hb t).symm⟩

/-- Over a compact base space $T$, every continuous field of $C^*$-algebras is closed under
pointwise multiplication by $C(T, \mathbb{C})$. -/
theorem IsContinuousField.exists_smul_continuousMap [CompactSpace T]
    (h : IsContinuousField T A fiber π) (φ : C(T, ℂ)) (a : A) :
    ∃ b : A, ∀ t, π t b = φ t • π t a :=
  h.exists_smul_zeroAtInfty ⟨φ, by rw [Filter.cocompact_eq_bot]; exact tendsto_bot⟩ a

/-- Isometric $*$-isomorphism $A / \ker(\pi_t) \simeq \mathrm{fiber}\,t$ induced by $\pi_t$. -/
noncomputable def IsContinuousField.fiberEquiv (h : IsContinuousField T A fiber π) (t : T) :
    A ⧸ TwoSidedIdeal.ker (π t) ≃⋆ₐ[ℂ] fiber t :=
  NonUnitalStarAlgHom.quotientKerEquivOfSurjective (h.surjective t)

/-- Evaluation of `IsContinuousField.fiberEquiv` on a quotient class. -/
@[simp, grind =]
theorem IsContinuousField.fiberEquiv_mk (h : IsContinuousField T A fiber π) (t : T) (a : A) :
    h.fiberEquiv t (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker (π t)) a) = π t a :=
  NonUnitalStarAlgHom.quotientKerEquivOfSurjective_mk (h.surjective t) a

end FellAxioms

/-! ### Structural Invariance, Dense Subspaces, and the Supremum Norm Formula -/

section LpHom

variable {T : Type*} {A : Type*} [NonUnitalCStarAlgebra A]
  {fiber : T → Type*} [∀ t, NonUnitalCStarAlgebra (fiber t)]

/-- Evaluation tuple $*$-homomorphism $A \to \ell^\infty(T, \mathrm{fiber})$ sending $a$ to
$(\pi_t(a))_{t \in T}$, bounded via automatic contractivity $\|\pi_t(a)\| \le \|a\|$. -/
noncomputable def lpStarAlgHom (π : ∀ t, A →⋆ₙₐ[ℂ] fiber t) : A →⋆ₙₐ[ℂ] lp fiber ∞ where
  toFun a := ⟨fun t ↦ π t a,
    memℓp_infty ⟨‖a‖, fun _ ⟨t, ht⟩ ↦ ht ▸ NonUnitalStarAlgHom.norm_apply_le (π t) a⟩⟩
  map_smul' c a := lp.ext <| funext fun t ↦ map_smul (π t) c a
  map_zero' := lp.ext <| funext fun t ↦ map_zero (π t)
  map_add' a b := lp.ext <| funext fun t ↦ map_add (π t) a b
  map_mul' a b := lp.ext <| funext fun t ↦ map_mul (π t) a b
  map_star' a := lp.ext <| funext fun t ↦ map_star (π t) a

/-- Definitional unfolding of `CStarAlgebra.lpStarAlgHom` on coordinates. -/
theorem lpStarAlgHom_def (π : ∀ t, A →⋆ₙₐ[ℂ] fiber t) (a : A) :
    (lpStarAlgHom π a : ∀ t, fiber t) = fun t ↦ π t a := rfl

/-- Coordinate evaluation of `CStarAlgebra.lpStarAlgHom`. -/
@[simp, grind =]
theorem lpStarAlgHom_apply (π : ∀ t, A →⋆ₙₐ[ℂ] fiber t) (a : A) (t : T) :
    lpStarAlgHom π a t = π t a := rfl

end LpHom

section StructuralProperties

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
  {A A' : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']
  {fiber : T → Type*} [∀ t, NonUnitalCStarAlgebra (fiber t)]
  {fiber' : T → Type*} [∀ t, NonUnitalCStarAlgebra (fiber' t)]
  {π : ∀ t, A →⋆ₙₐ[ℂ] fiber t}

/-- Pulling back a continuous field along a global $*$-isomorphism $e : A' \simeq A$. -/
theorem IsContinuousField.comp_starAlgEquiv (h : IsContinuousField T A fiber π)
    (e : A' ≃⋆ₐ[ℂ] A) :
    IsContinuousField T A' fiber (fun t ↦ (π t).comp e.toNonUnitalStarAlgHom) := by
  refine ⟨fun t ↦ (h.surjective t).comp e.surjective,
    fun a ha ↦ e.injective <| (h.eq_zero_of_forall (e a) ha).trans (map_zero e).symm,
    fun a ↦ h.continuous_norm (e a), fun a ↦ h.tendsto_norm_cocompact (e a),
    fun x hx0 hloc ↦ ?_⟩
  obtain ⟨a, ha⟩ := h.exists_of_locally_approx x hx0 fun t ε hε ↦ by
    obtain ⟨a', ha'⟩ := hloc t ε hε; exact ⟨e a', ha'⟩
  exact ⟨e.symm a, fun t ↦ by simpa using ha t⟩

/-- Equivalence of `IsContinuousField` under a global $*$-isomorphism $e : A' \simeq A$. -/
@[simp]
theorem isContinuousField_comp_starAlgEquiv_iff (e : A' ≃⋆ₐ[ℂ] A) :
    IsContinuousField T A' fiber (fun t ↦ (π t).comp e.toNonUnitalStarAlgHom) ↔
      IsContinuousField T A fiber π := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_starAlgEquiv e⟩
  convert h.comp_starAlgEquiv e.symm using 1; funext t; ext a; simp

/-- Transporting a continuous field along fiberwise $*$-isomorphisms $e_t$. -/
theorem IsContinuousField.map_fiber (h : IsContinuousField T A fiber π)
    (e : ∀ t, fiber t ≃⋆ₐ[ℂ] fiber' t) :
    IsContinuousField T A fiber' (fun t ↦ (e t).toNonUnitalStarAlgHom.comp (π t)) := by
  refine ⟨fun t ↦ (e t).surjective.comp (h.surjective t), fun a ha ↦ ?_, fun a ↦ ?_, fun a ↦ ?_,
    fun x' hx'0 hloc ↦ ?_⟩
  · refine h.eq_zero_of_forall a fun t ↦ (e t).injective ?_
    rw [map_zero]; exact ha t
  · simp_rw [NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
      StarAlgEquiv.norm_map]
    exact h.continuous_norm a
  · simp_rw [NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
      StarAlgEquiv.norm_map]
    exact h.tendsto_norm_cocompact a
  · let x : ∀ t, fiber t := fun t ↦ (e t).symm (x' t)
    have hx0 : Tendsto (fun t ↦ ‖x t‖) (cocompact T) (𝓝 0) := by
      simpa only [x, StarAlgEquiv.norm_map] using hx'0
    obtain ⟨a, ha⟩ := h.exists_of_locally_approx x hx0 fun t ε hε ↦ by
      obtain ⟨a, ha⟩ := hloc t ε hε
      refine ⟨a, ha.mono fun s hs ↦ ?_⟩
      have hnorm : ‖x s - π s a‖ = ‖x' s - e s (π s a)‖ := by
        rw [← StarAlgEquiv.norm_map (e s), map_sub]
        simp [x]
      simpa [hnorm] using hs
    exact ⟨a, fun t ↦ by simp [x, ha t]⟩

/-- Equivalence of `IsContinuousField` under fiberwise $*$-isomorphisms. -/
@[simp]
theorem isContinuousField_map_fiber_iff (e : ∀ t, fiber t ≃⋆ₐ[ℂ] fiber' t) :
    IsContinuousField T A fiber' (fun t ↦ (e t).toNonUnitalStarAlgHom.comp (π t)) ↔
      IsContinuousField T A fiber π := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_fiber e⟩
  convert h.map_fiber (fun t ↦ (e t).symm) using 1; funext t; ext a; simp

private lemma eqRec_apply_symm {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    {fiber : T → Type*} (e : S ≃ₜ T) (x : ∀ s, fiber (e s)) (s : S) :
    (e.apply_symm_apply (e s) ▸ x (e.symm (e s)) : fiber (e s)) = x s := by
  have h : ∀ (s' : S) (he : e s' = e s), (he ▸ x s' : fiber (e s)) = x s := by
    intro s' he; obtain rfl := e.injective he; rfl
  exact h (e.symm (e s)) (e.apply_symm_apply (e s))

/-- Pulling back a continuous field along a base homeomorphism $e : S \simeq_t T$. -/
theorem IsContinuousField.comapHomeomorph (h : IsContinuousField T A fiber π) (e : S ≃ₜ T) :
    IsContinuousField S A (fun s ↦ fiber (e s)) (fun s ↦ π (e s)) := by
  refine ⟨fun s ↦ h.surjective (e s), fun a ha ↦ ?_,
    fun a ↦ (h.continuous_norm a).comp e.continuous,
    fun a ↦ by
      have hmap : Tendsto (fun t ↦ ‖π t a‖) (Filter.map e (cocompact S)) (𝓝 0) := by
        rw [e.map_cocompact]; exact h.tendsto_norm_cocompact a
      exact hmap.comp tendsto_map,
    fun x hx0 hloc ↦ ?_⟩
  · refine h.eq_zero_of_forall a fun t ↦ ?_
    obtain ⟨s, rfl⟩ := e.surjective t; exact ha s
  · let y : ∀ t, fiber t := fun t ↦ e.apply_symm_apply t ▸ x (e.symm t)
    have hy_apply (s : S) : y (e s) = x s := eqRec_apply_symm e x s
    have hy0 : Tendsto (fun t ↦ ‖y t‖) (cocompact T) (𝓝 0) := by
      rw [← e.map_cocompact, tendsto_map'_iff]
      simpa only [Function.comp_def, hy_apply] using hx0
    obtain ⟨a, ha⟩ := h.exists_of_locally_approx y hy0 fun t ε hε ↦ by
      obtain ⟨s₀, rfl⟩ := e.surjective t
      obtain ⟨a, ha⟩ := hloc s₀ ε hε
      refine ⟨a, ?_⟩
      rw [← e.map_nhds_eq s₀, eventually_map]
      exact ha.mono fun s hs ↦ by simpa only [hy_apply s] using hs
    exact ⟨a, fun s ↦ (ha (e s)).trans (hy_apply s)⟩

/-- Equivalence of `IsContinuousField` under pullback along $e : S \simeq_t T$. -/
@[simp]
theorem isContinuousField_comapHomeomorph_iff (e : S ≃ₜ T) :
    IsContinuousField S A (fun s ↦ fiber (e s)) (fun s ↦ π (e s)) ↔
      IsContinuousField T A fiber π := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comapHomeomorph e⟩
  refine ⟨fun t ↦ ?_, fun a ha ↦ h.eq_zero_of_forall a fun s ↦ ha (e s), fun a ↦ ?_,
    fun a ↦ ?_, fun y hy0 hloc ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := e.surjective t; exact h.surjective s
  · refine ((h.continuous_norm a).comp e.symm.continuous).congr fun t ↦ ?_
    obtain ⟨s, rfl⟩ := e.surjective t; dsimp only [Function.comp_def]; rw [e.symm_apply_apply]
  · have hmap : Tendsto (fun s ↦ ‖π (e s) a‖) (Filter.map e.symm (cocompact T)) (𝓝 0) := by
      rw [e.symm.map_cocompact]; exact h.tendsto_norm_cocompact a
    refine (hmap.comp tendsto_map).congr fun t ↦ ?_
    obtain ⟨s, rfl⟩ := e.surjective t; dsimp only [Function.comp_def]; rw [e.symm_apply_apply]
  · have hx0 : Tendsto (fun s ↦ ‖y (e s)‖) (cocompact S) (𝓝 0) := by
      rw [← e.map_cocompact, tendsto_map'_iff] at hy0; exact hy0
    obtain ⟨a, ha⟩ := h.exists_of_locally_approx (fun s ↦ y (e s)) hx0 fun s ε hε ↦ by
      obtain ⟨a, ha⟩ := hloc (e s) ε hε
      rw [← e.map_nhds_eq s, eventually_map] at ha
      exact ⟨a, ha⟩
    refine ⟨a, fun t ↦ ?_⟩
    obtain ⟨s, rfl⟩ := e.surjective t; exact ha s

/-- Faithfulness of fiber evaluations along a dense subset $D \subseteq T$. -/
theorem IsContinuousField.eq_zero_of_dense (h : IsContinuousField T A fiber π) {D : Set T}
    (hD : Dense D) {a : A} (ha : ∀ t ∈ D, π t a = 0) : a = 0 :=
  h.eq_zero_of_forall a fun t ↦ norm_eq_zero.mp <|
    closure_minimal (fun s hs ↦ by simp [ha s hs])
      (isClosed_singleton.preimage (h.continuous_norm a)) (hD t)

/-- For a continuous field of $C^*$-algebras, `lpStarAlgHom π` is injective. -/
theorem IsContinuousField.lpStarAlgHom_injective (h : IsContinuousField T A fiber π) :
    Function.Injective (lpStarAlgHom π) :=
  fun _ _ hab ↦ h.eq_of_forall fun t ↦ congrFun (congrArg Subtype.val hab) t

/-- For a continuous field of $C^*$-algebras, `lpStarAlgHom π` is an isometry into `lp fiber ∞`. -/
theorem IsContinuousField.isometry_lpStarAlgHom (h : IsContinuousField T A fiber π) :
    Isometry (lpStarAlgHom π) :=
  NonUnitalStarAlgHom.isometry (lpStarAlgHom π) h.lpStarAlgHom_injective

/-- Norm preservation of `lpStarAlgHom π` on a continuous field of $C^*$-algebras. -/
@[simp]
theorem IsContinuousField.norm_lpStarAlgHom (h : IsContinuousField T A fiber π) (a : A) :
    ‖lpStarAlgHom π a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map (lpStarAlgHom π) h.lpStarAlgHom_injective a

/-- Over a compact base space $T$, the norm of every section $a \in A$ in a continuous field of
$C^*$-algebras equals $\sup_{t \in T} \|\pi_t(a)\|$ via isometric embedding into `lp fiber ∞`. -/
theorem IsContinuousField.norm_eq_sSup_of_compactSpace [CompactSpace T]
    (h : IsContinuousField T A fiber π) (a : A) :
    ‖a‖ = sSup (Set.range fun t ↦ ‖π t a‖) := by
  let Φ : A →⋆ₙₐ[ℂ] lp fiber ∞ :=
    { toFun x := ⟨fun t ↦ π t x, memℓp_infty (isCompact_range (h.continuous_norm x)).bddAbove⟩
      map_smul' c x := lp.ext <| funext fun t ↦ map_smul (π t) c x
      map_zero' := lp.ext <| funext fun t ↦ map_zero (π t)
      map_add' x y := lp.ext <| funext fun t ↦ map_add (π t) x y
      map_mul' x y := lp.ext <| funext fun t ↦ map_mul (π t) x y
      map_star' x := lp.ext <| funext fun t ↦ map_star (π t) x }
  have hΦ_inj : Function.Injective Φ :=
    fun x y hxy ↦ h.eq_of_forall fun t ↦ congrFun (congrArg Subtype.val hxy) t
  rw [← NonUnitalStarAlgHom.norm_map Φ hΦ_inj a, lp.norm_eq_ciSup]; rfl

/-- Over a compact nonempty base $T$, the section norm is attained at some fiber $t \in T$. -/
theorem IsContinuousField.exists_norm_eq_of_compactSpace [CompactSpace T] [Nonempty T]
    (h : IsContinuousField T A fiber π) (a : A) : ∃ t : T, ‖π t a‖ = ‖a‖ := by
  obtain ⟨t₀, -, ht₀⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty (h.continuous_norm a).continuousOn
  refine ⟨t₀, le_antisymm (NonUnitalStarAlgHom.norm_apply_le (π t₀) a) ?_⟩
  rw [h.norm_eq_sSup_of_compactSpace a]
  exact csSup_le (range_nonempty _) fun _ ⟨t, ht⟩ ↦ ht ▸ ht₀ (mem_univ t)

private lemma telescoping_partition_sum (m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range m, f i * ∏ j ∈ Finset.range i, (1 - f j) =
      1 - ∏ i ∈ Finset.range m, (1 - f i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ih]
    ring

/-- **Fell–Dixmier Equivalence**: over a locally compact Hausdorff space $T$, a family of
surjective, faithful, norm-continuous, $C_0$-vanishing fiber $*$-homomorphisms is a continuous
field of $C^*$-algebras if and only if $A$ is closed under pointwise multiplication by
$C_0(T, \mathbb{C})$. -/
theorem isContinuousField_iff_zeroAtInfty_smul [LocallyCompactSpace T] [T2Space T] :
    IsContinuousField T A fiber π ↔
      (∀ t, Function.Surjective (π t)) ∧
      (∀ a : A, (∀ t, π t a = 0) → a = 0) ∧
      (∀ a : A, Continuous fun t ↦ ‖π t a‖) ∧
      (∀ a : A, Tendsto (fun t ↦ ‖π t a‖) (cocompact T) (𝓝 0)) ∧
      (∀ (φ : C₀(T, ℂ)) (a : A), ∃ b : A, ∀ t, π t b = φ t • π t a) := by
  refine ⟨fun h ↦ ⟨h.surjective, h.eq_zero_of_forall, h.continuous_norm,
    h.tendsto_norm_cocompact, h.exists_smul_zeroAtInfty⟩, ?_⟩
  rintro ⟨hsurj, hfaith, hcont, hzero, hsmul⟩
  refine ⟨hsurj, hfaith, hcont, hzero, fun x hx0 hloc ↦ ?_⟩
  have hΦ_inj : Function.Injective (lpStarAlgHom π) := fun a b hab ↦
    sub_eq_zero.mp <| hfaith (a - b) fun t ↦ by
      have ht : π t a = π t b := congrFun (congrArg Subtype.val hab) t
      rw [map_sub, ht, sub_self]
  have hΦ_iso : Isometry (lpStarAlgHom π) := NonUnitalStarAlgHom.isometry (lpStarAlgHom π) hΦ_inj
  -- Step 1: `x` is bounded, hence defines an element of `lp fiber ∞`.
  have hx_bdd : ∃ C : ℝ, ∀ t : T, ‖x t‖ ≤ C := by
    obtain ⟨K, hK, hK_lt⟩ := Filter.hasBasis_cocompact.eventually_iff.mp
      (hx0.eventually (gt_mem_nhds one_pos))
    have hcover : ∀ t : T, ∃ U : Set T, IsOpen U ∧ t ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ U, ‖x s‖ ≤ C := by
      intro t
      obtain ⟨a, ha⟩ := hloc t 1 one_pos
      obtain ⟨U, hU_sub, hU_open, htU⟩ := mem_nhds_iff.mp ha
      refine ⟨U, hU_open, htU, 1 + ‖a‖, by positivity, fun s hs ↦ ?_⟩
      have h1 : ‖x s - π s a‖ < 1 := hU_sub hs
      have h2 : ‖π s a‖ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le (π s) a
      have htri : ‖x s‖ ≤ ‖x s - π s a‖ + ‖π s a‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x s - π s a) (π s a)
      linarith
    choose U hU_open htU C hC_nonneg hC using hcover
    obtain ⟨F, hKF⟩ := hK.elim_finite_subcover U hU_open (fun t _ ↦ mem_iUnion.mpr ⟨t, htU t⟩)
    refine ⟨max 1 (∑ t ∈ F, C t), fun s ↦ ?_⟩
    by_cases hsK : s ∈ K
    · obtain ⟨t, htF, hst⟩ := mem_iUnion₂.mp (hKF hsK)
      exact (hC t s hst).trans <|
        (Finset.single_le_sum (fun u _ ↦ hC_nonneg u) htF).trans (le_max_right _ _)
    · exact (le_of_lt (hK_lt hsK)).trans (le_max_left _ _)
  let x_lp : lp fiber ∞ := ⟨x, memℓp_infty ⟨hx_bdd.choose, by
    rintro _ ⟨t, rfl⟩; exact hx_bdd.choose_spec t⟩⟩
  -- Step 2: `x_lp` lies in the closure of the range of `lpStarAlgHom π`.
  have hx_mem_closure : x_lp ∈ closure (Set.range (lpStarAlgHom π)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨K, hK, hK_lt⟩ := Filter.hasBasis_cocompact.eventually_iff.mp
      (hx0.eventually (gt_mem_nhds (half_pos hε)))
    have hlocal : ∀ t : T, ∃ a : A, ∃ V : Set T, IsCompact V ∧ t ∈ interior V ∧
        ∃ f : C(T, ℝ), Set.EqOn f 1 V ∧ IsCompact (tsupport f) ∧
          (∀ s ∈ tsupport f, ‖x s - π s a‖ < ε / 2) ∧ ∀ s, f s ∈ Set.Icc 0 1 := by
      intro t
      obtain ⟨a, ha⟩ := hloc t (ε / 2) (half_pos hε)
      obtain ⟨U, hU_sub, hU_open, htU⟩ := mem_nhds_iff.mp ha
      obtain ⟨V, hV_comp, hV_nhds, hV_sub⟩ := exists_compact_subset hU_open htU
      obtain ⟨f, hf1, hfsupp_comp, hfsupp_sub, hf01⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hV_comp hU_open hV_sub
      exact ⟨a, V, hV_comp, hV_nhds, f, hf1, hfsupp_comp,
        fun s hs ↦ hU_sub (hfsupp_sub hs), hf01⟩
    choose a_loc V_loc hV_comp hV_int f_loc hf1 hfsupp_comp hfsupp_lt hf01 using hlocal
    obtain ⟨F, hKF⟩ := hK.elim_finite_subcover (fun t ↦ interior (V_loc t))
      (fun _ ↦ isOpen_interior) (fun t _ ↦ mem_iUnion.mpr ⟨t, hV_int t⟩)
    let L : List T := F.toList
    let m : ℕ := L.length
    have hL_cover : ∀ s ∈ K, ∃ i : Fin m, s ∈ V_loc (L.get i) := by
      intro s hsK
      obtain ⟨t, htF, hst⟩ := mem_iUnion₂.mp (hKF hsK)
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr htF)
      exact ⟨i, interior_subset hst⟩
    let g : ℕ → C(T, ℝ) := fun i ↦
      if hi : i < m then f_loc (L.get ⟨i, hi⟩) else 0
    have hg01 : ∀ i s, g i s ∈ Set.Icc (0 : ℝ) 1 := by
      intro i s; dsimp only [g]; split_ifs with hi
      · exact hf01 _ s
      · exact ⟨le_rfl, zero_le_one⟩
    let φ_real : Fin m → T → ℝ := fun i s ↦
      g i.1 s * ∏ j ∈ Finset.range i.1, (1 - g j s)
    have hφ_cont : ∀ i : Fin m, Continuous (φ_real i) := fun i ↦ by
      dsimp only [φ_real]
      have hprod : Continuous fun s ↦ ∏ j ∈ Finset.range i.1, (1 - g j s) := by
        induction i.1 with
        | zero => simpa using continuous_const
        | succ k ih =>
          have hstep : Continuous fun s ↦
              (∏ j ∈ Finset.range k, (1 - g j s)) * (1 - g k s) :=
            ih.mul (continuous_const.sub (g k).continuous)
          simpa only [Finset.prod_range_succ] using hstep
      exact (g i.1).continuous.mul hprod
    have hφ_nonneg : ∀ (i : Fin m) (s : T), 0 ≤ φ_real i s := fun i s ↦
      mul_nonneg (hg01 i.1 s).1 <| Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hg01 j s).2
    have hφ_zero_of_notMem : ∀ (i : Fin m) (s : T),
        s ∉ tsupport (f_loc (L.get i)) → φ_real i s = 0 := by
      intro i s hs
      have h0 : f_loc (L.get i) s = 0 := image_eq_zero_of_notMem_tsupport hs
      have hg0 : g i.1 s = 0 := by dsimp only [g]; rw [dite_eq_left i.2]; exact h0
      simp [φ_real, hg0]
    let φ_c0 : Fin m → C₀(T, ℂ) := fun i ↦
      { toFun := fun s ↦ (φ_real i s : ℂ)
        continuous_toFun := Complex.continuous_ofReal.comp (hφ_cont i)
        zero_at_infty' := tendsto_nhds.mpr fun W _ h0 ↦ by
          filter_upwards [(hfsupp_comp (L.get i)).compl_mem_cocompact] with s hs
          simp [hφ_zero_of_notMem i s hs, h0] }
    have hb_ex : ∀ i : Fin m, ∃ b : A, ∀ s, π s b = φ_c0 i s • π s (a_loc (L.get i)) :=
      fun i ↦ hsmul (φ_c0 i) (a_loc (L.get i))
    choose b_part hb_part using hb_ex
    let b : A := ∑ i : Fin m, b_part i
    refine ⟨lpStarAlgHom π b, ⟨b, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hnorm_le : ‖x_lp - lpStarAlgHom π b‖ ≤ ε / 2 := by
      refine lp.norm_le_of_forall_le (half_pos hε).le fun s ↦ ?_
      change ‖x s - π s b‖ ≤ ε / 2
      have hsum_val : ∑ i : Fin m, φ_real i s =
          1 - ∏ j ∈ Finset.range m, (1 - g j s) := by
        rw [← telescoping_partition_sum m (fun j ↦ g j s)]
        exact Fin.sum_univ_eq_sum_range (fun i ↦ g i s * ∏ j ∈ Finset.range i, (1 - g j s)) m
      have hprod_mem : (∏ j ∈ Finset.range m, (1 - g j s)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hg01 j s).2,
         Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (hg01 j s).2)
           (fun j _ ↦ sub_le_self 1 (hg01 j s).1)⟩
      let r : ℝ := ∏ j ∈ Finset.range m, (1 - g j s)
      have hdecomp : x s - π s b =
          (r : ℂ) • x s + ∑ i : Fin m, (φ_real i s : ℂ) • (x s - π s (a_loc (L.get i))) := by
        simp only [b, map_sum, hb_part, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        have hcoe_sum : (∑ i : Fin m, (φ_real i s : ℂ)) = ((1 - r : ℝ) : ℂ) := by
          rw [← Complex.ofReal_sum, hsum_val]
        rw [hcoe_sum, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
        abel
      have hterm_le : ∀ i : Fin m,
          ‖(φ_real i s : ℂ) • (x s - π s (a_loc (L.get i)))‖ ≤ φ_real i s * (ε / 2) := by
        intro i
        by_cases hs : s ∈ tsupport (f_loc (L.get i))
        · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hφ_nonneg i s)]
          exact mul_le_mul_of_nonneg_left (hfsupp_lt (L.get i) s hs).le (hφ_nonneg i s)
        · simp [hφ_zero_of_notMem i s hs]
      have hrem_le : ‖(r : ℂ) • x s‖ ≤ r * (ε / 2) := by
        by_cases hsK : s ∈ K
        · obtain ⟨i₀, hi₀⟩ := hL_cover s hsK
          have hg1 : g i₀.1 s = 1 := by
            dsimp only [g]; rw [dite_eq_left i₀.2]; exact hf1 (L.get i₀) hi₀
          have hr0 : r = 0 := Finset.prod_eq_zero (Finset.mem_range.mpr i₀.2) <| by
            simp [hg1]
          simp [hr0]
        · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hprod_mem.1]
          exact mul_le_mul_of_nonneg_left (hK_lt hsK).le hprod_mem.1
      calc ‖x s - π s b‖
          = ‖(r : ℂ) • x s + ∑ i : Fin m, (φ_real i s : ℂ) • (x s - π s (a_loc (L.get i)))‖ :=
            congrArg norm hdecomp
        _ ≤ ‖(r : ℂ) • x s‖ +
              ‖∑ i : Fin m, (φ_real i s : ℂ) • (x s - π s (a_loc (L.get i)))‖ :=
            norm_add_le _ _
        _ ≤ r * (ε / 2) + ∑ i : Fin m, φ_real i s * (ε / 2) :=
            add_le_add hrem_le <| (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm_le i)
        _ = (r + ∑ i : Fin m, φ_real i s) * (ε / 2) := by rw [← Finset.sum_mul, add_mul]
        _ = ε / 2 := by rw [hsum_val]; ring
    exact hnorm_le.trans_lt (half_lt_self hε)
  -- Step 3: `lpStarAlgHom π` has closed range by completeness of `A` and isometricity.
  have hclosed : IsClosed (Set.range (lpStarAlgHom π)) :=
    hΦ_iso.isUniformInducing.isComplete_range.isClosed
  obtain ⟨a, ha⟩ := hclosed.closure_subset hx_mem_closure
  exact ⟨a, fun t ↦ congrFun (congrArg Subtype.val ha) t⟩

end StructuralProperties

/-! ### Trivial Continuous Fields $C(T, B)$ and $C_0(T, B)$ -/

section TrivialContinuousFields

private lemma continuous_of_locally_approx_continuous {T B : Type*} [TopologicalSpace T]
    [SeminormedAddCommGroup B] {x : T → B}
    (hloc : ∀ t : T, ∀ ε > 0, ∃ f : T → B, Continuous f ∧ ∀ᶠ s in 𝓝 t, ‖x s - f s‖ < ε) :
    Continuous x := by
  rw [continuous_iff_continuousAt]
  intro t
  change Tendsto x (𝓝 t) (𝓝 (x t))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨f, hf_cont, hf_near⟩ := hloc t (ε / 3) (by positivity)
  have hft : ‖x t - f t‖ < ε / 3 := hf_near.self_of_nhds
  have hf_at : ∀ᶠ s in 𝓝 t, ‖f s - f t‖ < ε / 3 := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hf_cont.continuousAt.tendsto (ε / 3)
      (by positivity)
  filter_upwards [hf_near, hf_at] with s hs1 hs2
  rw [dist_eq_norm]
  have hdecomp : x s - x t = (x s - f s) + (f s - f t) - (x t - f t) := by abel
  calc ‖x s - x t‖
      = ‖(x s - f s) + (f s - f t) - (x t - f t)‖ := congrArg norm hdecomp
    _ ≤ ‖(x s - f s) + (f s - f t)‖ + ‖x t - f t‖ := norm_sub_le _ _
    _ ≤ ‖x s - f s‖ + ‖f s - f t‖ + ‖x t - f t‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Point evaluation at $t \in T$ on $C(T, B)$ bundled as a non-unital $*$-homomorphism. -/
def continuousMapEval (T : Type*) [TopologicalSpace T]
    (B : Type*) [NonUnitalCStarAlgebra B] (t : T) : C(T, B) →⋆ₙₐ[ℂ] B where
  toFun f := f t
  map_smul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
  map_mul' _ _ := rfl; map_star' _ := rfl

/-- Definitional unfolding of `CStarAlgebra.continuousMapEval`. -/
theorem continuousMapEval_def (T : Type*) [TopologicalSpace T]
    (B : Type*) [NonUnitalCStarAlgebra B] (t : T) (f : C(T, B)) :
    continuousMapEval T B t f = f t := rfl

/-- Evaluation rule for `CStarAlgebra.continuousMapEval`. -/
@[simp, grind =]
theorem continuousMapEval_apply {T : Type*} [TopologicalSpace T]
    {B : Type*} [NonUnitalCStarAlgebra B] (t : T) (f : C(T, B)) :
    continuousMapEval T B t f = f t := rfl

/-- Over a compact space $T$, $C(T, B)$ with point evaluations is a continuous field. -/
theorem isContinuousField_continuousMap (T : Type*) [TopologicalSpace T] [CompactSpace T]
    (B : Type*) [NonUnitalCStarAlgebra B] :
    IsContinuousField T C(T, B) (fun _ ↦ B) (continuousMapEval T B) := by
  refine ⟨fun _ b ↦ ⟨ContinuousMap.const T b, rfl⟩, fun _ hf ↦ ContinuousMap.ext hf,
    fun f ↦ f.continuous.norm, fun _ ↦ by rw [Filter.cocompact_eq_bot]; exact tendsto_bot,
    fun x _ hloc ↦ ?_⟩
  have hx_cont : Continuous x := continuous_of_locally_approx_continuous fun t ε hε ↦ by
    obtain ⟨f, hf⟩ := hloc t ε hε; exact ⟨f, f.continuous, hf⟩
  exact ⟨⟨x, hx_cont⟩, fun _ ↦ rfl⟩

/-- Point evaluation at $t \in T$ on $C_0(T, B)$ bundled as a non-unital $*$-homomorphism. -/
def zeroAtInftyEval (T : Type*) [TopologicalSpace T]
    (B : Type*) [NonUnitalCStarAlgebra B] (t : T) : C₀(T, B) →⋆ₙₐ[ℂ] B where
  toFun f := f t
  map_smul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
  map_mul' _ _ := rfl; map_star' _ := rfl

/-- Definitional unfolding of `CStarAlgebra.zeroAtInftyEval`. -/
theorem zeroAtInftyEval_def (T : Type*) [TopologicalSpace T]
    (B : Type*) [NonUnitalCStarAlgebra B] (t : T) (f : C₀(T, B)) :
    zeroAtInftyEval T B t f = f t := rfl

/-- Evaluation rule for `CStarAlgebra.zeroAtInftyEval`. -/
@[simp, grind =]
theorem zeroAtInftyEval_apply {T : Type*} [TopologicalSpace T]
    {B : Type*} [NonUnitalCStarAlgebra B] (t : T) (f : C₀(T, B)) :
    zeroAtInftyEval T B t f = f t := rfl

/-- For any locally compact Hausdorff space $T$ and complex $C^*$-algebra $B$, $C_0(T, B)$ with
point evaluations `zeroAtInftyEval T B` is a continuous field of $C^*$-algebras over $T$. -/
theorem isContinuousField_zeroAtInfty (T : Type*) [TopologicalSpace T] [LocallyCompactSpace T]
    [T2Space T] (B : Type*) [NonUnitalCStarAlgebra B] :
    IsContinuousField T C₀(T, B) (fun _ ↦ B) (zeroAtInftyEval T B) := by
  refine ⟨fun t b ↦ ?_, fun _ hf ↦ ZeroAtInftyContinuousMap.ext hf, fun f ↦ (map_continuous f).norm,
    fun f ↦ tendsto_zero_iff_norm_tendsto_zero.mp f.zero_at_infty', fun x hx0 hloc ↦ ?_⟩
  · obtain ⟨φ, hφ1, hsupp, -, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_singleton (x := t)) isOpen_univ (subset_univ {t})
    refine ⟨{ toFun := fun s ↦ (φ s : ℂ) • b
              continuous_toFun :=
                (Complex.continuous_ofReal.comp φ.continuous).smul continuous_const
              zero_at_infty' := tendsto_nhds.mpr fun U _ h0 ↦ by
                filter_upwards [hsupp.compl_mem_cocompact] with s hs
                simp [image_eq_zero_of_notMem_tsupport hs, h0] }, ?_⟩
    change (φ t : ℂ) • b = b; rw [hφ1 (mem_singleton t), Pi.one_apply, Complex.ofReal_one, one_smul]
  · have hx_cont : Continuous x := continuous_of_locally_approx_continuous fun t ε hε ↦ by
      obtain ⟨f, hf⟩ := hloc t ε hε; exact ⟨f, map_continuous f, hf⟩
    exact ⟨⟨⟨x, hx_cont⟩, tendsto_zero_iff_norm_tendsto_zero.mpr hx0⟩, fun _ ↦ rfl⟩

end TrivialContinuousFields

/-! ### Asymptotic Continuous Fields over `OnePoint ℕ` -/

section AsymptoticContinuousField

universe u

/-- Fiber family over `OnePoint ℕ` assigning $A_n$ to $n \in \mathbb{N}$ and $A_\infty$ to
$\infty$. -/
def AsymptoticFiber (A_nat : ℕ → Type u) (A_infty : Type u) : OnePoint ℕ → Type u :=
  fun t ↦ OnePoint.rec A_infty A_nat t

/-- Definitional unfolding of `CStarAlgebra.AsymptoticFiber`. -/
theorem asymptoticFiber_def (A_nat : ℕ → Type u) (A_infty : Type u) (t : OnePoint ℕ) :
    AsymptoticFiber A_nat A_infty t = OnePoint.rec A_infty A_nat t := rfl

/-- At $\infty$, `AsymptoticFiber A_nat A_infty` equals $A_\infty$. -/
theorem asymptoticFiber_infty (A_nat : ℕ → Type u) (A_infty : Type u) :
    AsymptoticFiber A_nat A_infty OnePoint.infty = A_infty := rfl

/-- At a finite index $n \in \mathbb{N}$, `AsymptoticFiber A_nat A_infty` equals $A_n$. -/
theorem asymptoticFiber_coe (A_nat : ℕ → Type u) (A_infty : Type u) (n : ℕ) :
    AsymptoticFiber A_nat A_infty n = A_nat n := rfl

/-- Fiberwise `NonUnitalCStarAlgebra` instance on `AsymptoticFiber A_nat A_infty`. -/
noncomputable instance instNonUnitalCStarAlgebraAsymptoticFiber
    (A_nat : ℕ → Type u) (A_infty : Type u)
    [h_nat : ∀ n, NonUnitalCStarAlgebra (A_nat n)] [h_inf : NonUnitalCStarAlgebra A_infty]
    (t : OnePoint ℕ) : NonUnitalCStarAlgebra (AsymptoticFiber A_nat A_infty t) :=
  OnePoint.rec h_inf h_nat t

/-- The asymptotic null two-sided ideal $J = \{a \in F : a_\infty = 0 \text{ and } \lim_{n \to
\infty} \|a_n\| = 0\}$ inside `lp (AsymptoticFiber A_nat A_infty) ∞`. -/
noncomputable def asymptoticZeroIdeal (A_nat : ℕ → Type u) (A_infty : Type u)
    [∀ n, NonUnitalCStarAlgebra (A_nat n)] [NonUnitalCStarAlgebra A_infty] :
    TwoSidedIdeal (lp (AsymptoticFiber A_nat A_infty) ∞) :=
  TwoSidedIdeal.mk'
    {a | a OnePoint.infty = 0 ∧ Tendsto (fun n : ℕ ↦ ‖a n‖) atTop (𝓝 0)}
    ⟨rfl, by simp⟩
    (fun {x y} hx hy ↦ ⟨by simp [hx.1, hy.1],
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_add_le (x n) (y n))
        (by simpa using hx.2.add hy.2)⟩)
    (fun {x} hx ↦ ⟨by simp [hx.1], by simpa using hx.2⟩)
    (fun {x y} hy ↦ ⟨by simp [hy.1], squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (norm_mul_le (x n) (y n)).trans <| mul_le_mul_of_nonneg_right
        (lp.norm_apply_le_norm ENNReal.top_ne_zero x n) (norm_nonneg _))
      (by simpa using hy.2.const_mul ‖x‖)⟩)
    (fun {x y} hx ↦ ⟨by simp [hx.1], squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (norm_mul_le (x n) (y n)).trans <| mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm ENNReal.top_ne_zero y n) (norm_nonneg _))
      (by simpa using hx.2.mul_const ‖y‖)⟩)

variable {A_nat : ℕ → Type u} {A_infty : Type u}
  [∀ n, NonUnitalCStarAlgebra (A_nat n)] [NonUnitalCStarAlgebra A_infty]

/-- Definitional unfolding of the underlying set of `CStarAlgebra.asymptoticZeroIdeal`. -/
theorem asymptoticZeroIdeal_def :
    (asymptoticZeroIdeal A_nat A_infty : Set (lp (AsymptoticFiber A_nat A_infty) ∞)) =
      {a | a OnePoint.infty = 0 ∧ Tendsto (fun n : ℕ ↦ ‖a n‖) atTop (𝓝 0)} :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

/-- Membership characterization for `CStarAlgebra.asymptoticZeroIdeal`. -/
@[simp, grind =]
theorem mem_asymptoticZeroIdeal_iff {a : lp (AsymptoticFiber A_nat A_infty) ∞} :
    a ∈ asymptoticZeroIdeal A_nat A_infty ↔
      a OnePoint.infty = 0 ∧ Tendsto (fun n : ℕ ↦ ‖a n‖) atTop (𝓝 0) :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a

/-- The asymptotic null ideal `asymptoticZeroIdeal A_nat A_infty` is closed under `star`. -/
theorem star_mem_asymptoticZeroIdeal {a : lp (AsymptoticFiber A_nat A_infty) ∞}
    (ha : a ∈ asymptoticZeroIdeal A_nat A_infty) :
    star a ∈ asymptoticZeroIdeal A_nat A_infty := by
  rw [mem_asymptoticZeroIdeal_iff] at ha ⊢
  exact ⟨by simp [ha.1], by simpa only [lp.star_apply, norm_star] using ha.2⟩

/-- Norm-closedness of `asymptoticZeroIdeal A_nat A_infty` in `lp (AsymptoticFiber _ _) ∞`. -/
instance isClosed_asymptoticZeroIdeal :
    IsClosed (asymptoticZeroIdeal A_nat A_infty : Set (lp (AsymptoticFiber A_nat A_infty) ∞)) := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  rw [SetLike.mem_coe, mem_asymptoticZeroIdeal_iff]
  refine ⟨norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)), Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨a, ha, hxa⟩ := Metric.mem_closure_iff.mp hx ε hε
    rw [SetLike.mem_coe, mem_asymptoticZeroIdeal_iff] at ha
    rw [zero_add, show ‖x OnePoint.infty‖ = ‖(x - a) OnePoint.infty‖ by simp [ha.1]]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (x - a) OnePoint.infty).trans
      (dist_eq_norm x a ▸ hxa).le
  · obtain ⟨a, ha, hxa⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
    rw [SetLike.mem_coe, mem_asymptoticZeroIdeal_iff] at ha
    filter_upwards [(Metric.tendsto_nhds.mp ha.2) (ε / 2) (half_pos hε)] with n han
    rw [Real.dist_0_eq_abs, abs_norm] at han ⊢
    have hle : ‖x n‖ ≤ ‖x - a‖ + ‖a n‖ := by
      simpa only [lp.coeFn_sub, Pi.sub_apply, sub_add_cancel] using
        (norm_add_le ((x - a) n) (a n)).trans
          (add_le_add (lp.norm_apply_le_norm ENNReal.top_ne_zero (x - a) n) le_rfl)
    exact hle.trans_lt ((add_lt_add (dist_eq_norm x a ▸ hxa) han).trans_eq (add_halves ε))

/-- Single-coordinate embedding placing $y \in A_n$ at $n \in \mathbb{N}$ and $0$ elsewhere. -/
noncomputable def asymptoticSingleNat (n : ℕ) (y : A_nat n) :
    lp (AsymptoticFiber A_nat A_infty) ∞ :=
  let f : ∀ t, AsymptoticFiber A_nat A_infty t :=
    fun t ↦ OnePoint.rec (0 : A_infty) (fun m ↦ if h : m = n then h ▸ y else 0) t
  ⟨f, memℓp_infty ⟨‖y‖, by
    rintro _ ⟨t, rfl⟩
    refine OnePoint.rec (C := fun t ↦ ‖f t‖ ≤ ‖y‖) ?_ (fun m ↦ ?_) t
    · change ‖(0 : A_infty)‖ ≤ ‖y‖; simp [norm_nonneg y]
    · change ‖(if h : m = n then h ▸ y else 0 : A_nat m)‖ ≤ ‖y‖
      by_cases h : m = n <;> [subst h; skip] <;> simp [*, norm_nonneg y]⟩⟩

/-- Definitional unfolding of `CStarAlgebra.asymptoticSingleNat` at a coordinate $t$. -/
theorem asymptoticSingleNat_def (n : ℕ) (y : A_nat n) (t : OnePoint ℕ) :
    asymptoticSingleNat (A_infty := A_infty) n y t =
      OnePoint.rec (0 : A_infty) (fun m ↦ if h : m = n then h ▸ y else 0) t := rfl

/-- Evaluation of `CStarAlgebra.asymptoticSingleNat` at its support index $n \in \mathbb{N}$. -/
theorem asymptoticSingleNat_apply_self (n : ℕ) (y : A_nat n) :
    asymptoticSingleNat (A_infty := A_infty) n y n = y := by
  change (if h : n = n then h ▸ y else 0 : A_nat n) = y; simp

/-- Every finite-index single-coordinate element belongs to `asymptoticZeroIdeal A_nat A_infty`. -/
theorem asymptoticSingleNat_mem_asymptoticZeroIdeal (n : ℕ) (y : A_nat n) :
    asymptoticSingleNat (A_infty := A_infty) n y ∈ asymptoticZeroIdeal A_nat A_infty := by
  rw [mem_asymptoticZeroIdeal_iff]
  refine ⟨rfl, tendsto_nhds.mpr fun U _ h0 ↦ ?_⟩
  filter_upwards [eventually_gt_atTop n] with m hm
  have hzero : ‖asymptoticSingleNat (A_infty := A_infty) n y m‖ = 0 := by
    change ‖(if h : m = n then h ▸ y else 0 : A_nat m)‖ = 0; simp [hm.ne']
  simpa [hzero] using h0

section SectionMap

variable (β : ∀ n : ℕ, A_infty →L[ℂ] A_nat n) (hcontr : ∀ (n : ℕ) (S : A_infty), ‖β n S‖ ≤ ‖S‖)

/-- Isometric continuous linear section map $S \mapsto b_S$ with $b_S(n) = \beta_n(S)$ and
$b_S(\infty) = S$, given contractions $\|\beta_n(S)\| \le \|S\|$. -/
noncomputable def asymptoticSection : A_infty →L[ℂ] lp (AsymptoticFiber A_nat A_infty) ∞ :=
  LinearMap.mkContinuous
    { toFun S := ⟨fun t ↦ OnePoint.rec S (fun n ↦ β n S) t, memℓp_infty ⟨‖S‖, by
        rintro _ ⟨t, rfl⟩
        exact OnePoint.rec (C := fun t ↦ ‖(OnePoint.rec S (fun n ↦ β n S) t :
          AsymptoticFiber A_nat A_infty t)‖ ≤ ‖S‖) le_rfl (fun n ↦ hcontr n S) t⟩⟩
      map_add' R S := lp.ext <| funext fun t ↦
        OnePoint.rec (C := fun t ↦ (OnePoint.rec (R + S) (fun n ↦ β n (R + S)) t :
          AsymptoticFiber A_nat A_infty t) =
          OnePoint.rec R (fun n ↦ β n R) t + OnePoint.rec S (fun n ↦ β n S) t)
          rfl (fun n ↦ map_add (β n) R S) t
      map_smul' c S := lp.ext <| funext fun t ↦
        OnePoint.rec (C := fun t ↦ (OnePoint.rec (c • S) (fun n ↦ β n (c • S)) t :
          AsymptoticFiber A_nat A_infty t) = c • OnePoint.rec S (fun n ↦ β n S) t)
          rfl (fun n ↦ map_smul (β n) c S) t }
    1 (fun S ↦ (one_mul ‖S‖).symm ▸ lp.norm_le_of_forall_le (norm_nonneg S) fun t ↦
      OnePoint.rec (C := fun t ↦ ‖(OnePoint.rec S (fun n ↦ β n S) t :
        AsymptoticFiber A_nat A_infty t)‖ ≤ ‖S‖) le_rfl (fun n ↦ hcontr n S) t)

/-- Definitional unfolding of `CStarAlgebra.asymptoticSection` on coordinates. -/
theorem asymptoticSection_def (S : A_infty) (t : OnePoint ℕ) :
    asymptoticSection β hcontr S t = OnePoint.rec S (fun n ↦ β n S) t := rfl

/-- Evaluation of `CStarAlgebra.asymptoticSection` at $\infty$. -/
theorem asymptoticSection_apply_infty (S : A_infty) :
    asymptoticSection β hcontr S OnePoint.infty = S := rfl

/-- Evaluation of `CStarAlgebra.asymptoticSection` at a finite index $n \in \mathbb{N}$. -/
theorem asymptoticSection_apply_coe (S : A_infty) (n : ℕ) :
    asymptoticSection β hcontr S n = β n S := rfl

/-- Under contractivity $\|\beta_n(S)\| \le \|S\|$, `asymptoticSection β hcontr` preserves norms. -/
@[simp]
theorem norm_asymptoticSection (S : A_infty) : ‖asymptoticSection β hcontr S‖ = ‖S‖ :=
  le_antisymm
    (lp.norm_le_of_forall_le (norm_nonneg S) fun t ↦
      OnePoint.rec (C := fun t ↦ ‖asymptoticSection β hcontr S t‖ ≤ ‖S‖)
        le_rfl (fun n ↦ hcontr n S) t)
    (lp.norm_apply_le_norm ENNReal.top_ne_zero (asymptoticSection β hcontr S) OnePoint.infty)

/-- The asymptotic section map $S \mapsto b_S$ is an isometry into `lp (AsymptoticFiber _ _) ∞`. -/
theorem isometry_asymptoticSection : Isometry (asymptoticSection β hcontr) :=
  AddMonoidHomClass.isometry_of_norm (asymptoticSection β hcontr) (norm_asymptoticSection β hcontr)

/-- If every $\beta_n$ preserves `star`, then `asymptoticSection β hcontr` commutes with `star`. -/
theorem map_star_asymptoticSection
    (hstar : ∀ (n : ℕ) (S : A_infty), β n (star S) = star (β n S)) (S : A_infty) :
    asymptoticSection β hcontr (star S) = star (asymptoticSection β hcontr S) :=
  lp.ext <| funext fun t ↦
    OnePoint.rec (C := fun t ↦
      asymptoticSection β hcontr (star S) t = (star (asymptoticSection β hcontr S)) t)
      rfl (fun n ↦ hstar n S) t

/-- Under asymptotic multiplicativity, $b_{R S} - b_R b_S$ lies in `asymptoticZeroIdeal`. -/
theorem asymptoticSection_mul_sub_mem_asymptoticZeroIdeal
    (hmul : ∀ R S : A_infty, Tendsto (fun n : ℕ ↦ ‖β n (R * S) - β n R * β n S‖) atTop (𝓝 0))
    (R S : A_infty) :
    asymptoticSection β hcontr (R * S) -
        asymptoticSection β hcontr R * asymptoticSection β hcontr S ∈
      asymptoticZeroIdeal A_nat A_infty :=
  mem_asymptoticZeroIdeal_iff.mpr ⟨sub_self (R * S), hmul R S⟩

/-- Sum subspace $A = J + B$ spanned by `asymptoticZeroIdeal` and `asymptoticSection`. -/
noncomputable def asymptoticSectionSumSubspace :
    Submodule ℂ (lp (AsymptoticFiber A_nat A_infty) ∞) :=
  (asymptoticZeroIdeal A_nat A_infty).toSubmodule ⊔
    LinearMap.range (asymptoticSection β hcontr).toLinearMap

/-- Definitional unfolding of `CStarAlgebra.asymptoticSectionSumSubspace`. -/
theorem asymptoticSectionSumSubspace_def :
    asymptoticSectionSumSubspace β hcontr = (asymptoticZeroIdeal A_nat A_infty).toSubmodule ⊔
      LinearMap.range (asymptoticSection β hcontr).toLinearMap := rfl

/-- Disjointness $J \cap B = \{0\}$ between `asymptoticZeroIdeal` and `asymptoticSection`. -/
theorem asymptoticZeroIdeal_inf_range_eq_bot :
    (asymptoticZeroIdeal A_nat A_infty).toSubmodule ⊓
        LinearMap.range (asymptoticSection β hcontr).toLinearMap = ⊥ := by
  rw [eq_bot_iff]; rintro x ⟨hxJ, hxB⟩; obtain ⟨S, rfl⟩ := hxB
  have hS : S = 0 := (mem_asymptoticZeroIdeal_iff.mp hxJ).1
  change asymptoticSection β hcontr S ∈ (⊥ : Submodule ℂ _)
  rw [hS, map_zero]; exact Submodule.zero_mem ⊥

/-- Characterization $x \in J + B \iff x - b_{x_\infty} \in J$. -/
theorem sub_asymptoticSection_mem_asymptoticZeroIdeal_iff
    {x : lp (AsymptoticFiber A_nat A_infty) ∞} :
    x ∈ asymptoticSectionSumSubspace β hcontr ↔
      x - asymptoticSection β hcontr (x OnePoint.infty) ∈ asymptoticZeroIdeal A_nat A_infty := by
  rw [asymptoticSectionSumSubspace_def, Submodule.mem_sup]
  refine ⟨?_, fun hx ↦ ⟨x - asymptoticSection β hcontr (x OnePoint.infty), hx,
    asymptoticSection β hcontr (x OnePoint.infty), ⟨x OnePoint.infty, rfl⟩, sub_add_cancel _ _⟩⟩
  rintro ⟨a, ha, y, hy, rfl⟩; obtain ⟨S, rfl⟩ := hy
  let a_inf : A_infty := a OnePoint.infty
  have ha_inf : a_inf = 0 := (mem_asymptoticZeroIdeal_iff.mp ha).1
  have hinf : (a + asymptoticSection β hcontr S) OnePoint.infty = S := by
    change a_inf + S = S; rw [ha_inf, zero_add]
  have hb : asymptoticSection β hcontr ((a + asymptoticSection β hcontr S) OnePoint.infty) =
      asymptoticSection β hcontr S := congrArg (asymptoticSection β hcontr) hinf
  change a + asymptoticSection β hcontr S -
      asymptoticSection β hcontr ((a + asymptoticSection β hcontr S) OnePoint.infty) ∈ _
  rwa [hb, add_sub_cancel_right]

/-- Coordinate-decay characterization $x \in J + B \iff \lim_{n \to \infty} \|(x - b_{x_\infty})_n\|
= 0$. -/
@[simp, grind =]
theorem mem_asymptoticSectionSumSubspace_iff {x : lp (AsymptoticFiber A_nat A_infty) ∞} :
    x ∈ asymptoticSectionSumSubspace β hcontr ↔
      Tendsto (fun n : ℕ ↦ ‖(x - asymptoticSection β hcontr (x OnePoint.infty)) n‖)
        atTop (𝓝 0) := by
  rw [sub_asymptoticSection_mem_asymptoticZeroIdeal_iff, mem_asymptoticZeroIdeal_iff]
  simp [show (x - asymptoticSection β hcontr (x OnePoint.infty)) OnePoint.infty = 0 from
    sub_self (x OnePoint.infty)]

/-- Norm-closedness of the sum subspace $A = J + B$ in `lp (AsymptoticFiber A_nat A_infty) ∞`. -/
theorem isClosed_asymptoticSectionSumSubspace :
    IsClosed (asymptoticSectionSumSubspace β hcontr :
      Set (lp (AsymptoticFiber A_nat A_infty) ∞)) := by
  let projJ : lp (AsymptoticFiber A_nat A_infty) ∞ →L[ℂ] lp (AsymptoticFiber A_nat A_infty) ∞ :=
    ContinuousLinearMap.id ℂ _ -
      (asymptoticSection β hcontr).comp
        (lp.evalCLM ℂ (AsymptoticFiber A_nat A_infty) ∞ OnePoint.infty)
  rw [show (asymptoticSectionSumSubspace β hcontr :
      Set (lp (AsymptoticFiber A_nat A_infty) ∞)) =
      projJ ⁻¹' (asymptoticZeroIdeal A_nat A_infty : Set _) from
    Set.ext fun _ ↦ sub_asymptoticSection_mem_asymptoticZeroIdeal_iff β hcontr]
  exact isClosed_asymptoticZeroIdeal.preimage projJ.continuous

end SectionMap

/-- Under asymptotic isometricity $\lim_{n \to \infty} \|\beta_n(S)\| = \|S\|$, every element
$x \in J + B$ satisfies $\lim_{n \to \infty} \|x_n\| = \|x_\infty\|$. -/
theorem tendsto_norm_of_mem_asymptoticSectionSumSubspace
    {β : ∀ n : ℕ, A_infty →L[ℂ] A_nat n} {hcontr : ∀ (n : ℕ) (S : A_infty), ‖β n S‖ ≤ ‖S‖}
    (hisom : ∀ S : A_infty, Tendsto (fun n : ℕ ↦ ‖β n S‖) atTop (𝓝 ‖S‖))
    {x : lp (AsymptoticFiber A_nat A_infty) ∞} (hx : x ∈ asymptoticSectionSumSubspace β hcontr) :
    Tendsto (fun n : ℕ ↦ ‖x n‖) atTop (𝓝 ‖x OnePoint.infty‖) := by
  rw [mem_asymptoticSectionSumSubspace_iff] at hx
  let b := asymptoticSection β hcontr (x OnePoint.infty)
  have hdiff : Tendsto (fun n : ℕ ↦ ‖x n‖ - ‖b n‖) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ by
      rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le (x n) (b n)) hx
  have hb : Tendsto (fun n : ℕ ↦ ‖b n‖) atTop (𝓝 ‖x OnePoint.infty‖) := hisom (x OnePoint.infty)
  simpa only [zero_add, sub_add_cancel] using hdiff.add hb

section Subalgebra

variable (β : ∀ n : ℕ, A_infty →L[ℂ] A_nat n) (hcontr : ∀ (n : ℕ) (S : A_infty), ‖β n S‖ ≤ ‖S‖)

/-- Multiplicative closure of $A = J + B$ under asymptotic multiplicativity of $(\beta_n)$. -/
theorem mul_mem_asymptoticSectionSumSubspace
    (hmul : ∀ R S : A_infty, Tendsto (fun n : ℕ ↦ ‖β n (R * S) - β n R * β n S‖) atTop (𝓝 0))
    {x y : lp (AsymptoticFiber A_nat A_infty) ∞}
    (hx : x ∈ asymptoticSectionSumSubspace β hcontr)
    (hy : y ∈ asymptoticSectionSumSubspace β hcontr) :
    x * y ∈ asymptoticSectionSumSubspace β hcontr := by
  rw [sub_asymptoticSection_mem_asymptoticZeroIdeal_iff] at hx hy ⊢
  let J := asymptoticZeroIdeal A_nat A_infty; let b := asymptoticSection β hcontr
  let R : A_infty := x OnePoint.infty; let S : A_infty := y OnePoint.infty
  have hdecomp : x * y - b ((x * y) OnePoint.infty) =
      (x - b R) * y + b R * (y - b S) - (b (R * S) - b R * b S) := by
    change x * y - b (R * S) = _; noncomm_ring
  rw [hdecomp]
  exact J.sub_mem (J.add_mem (J.mul_mem_right _ y hx) (J.mul_mem_left (b R) _ hy))
    (asymptoticSection_mul_sub_mem_asymptoticZeroIdeal β hcontr hmul R S)

/-- Involution closure of $A = J + B$ under $*$-preservation of $(\beta_n)$. -/
theorem star_mem_asymptoticSectionSumSubspace
    (hstar : ∀ (n : ℕ) (S : A_infty), β n (star S) = star (β n S))
    {x : lp (AsymptoticFiber A_nat A_infty) ∞} (hx : x ∈ asymptoticSectionSumSubspace β hcontr) :
    star x ∈ asymptoticSectionSumSubspace β hcontr := by
  rw [sub_asymptoticSection_mem_asymptoticZeroIdeal_iff] at hx ⊢
  let S : A_infty := x OnePoint.infty
  have hst : star x - asymptoticSection β hcontr ((star x) OnePoint.infty) =
      star (x - asymptoticSection β hcontr S) := by
    change star x - asymptoticSection β hcontr (star S) = _
    rw [map_star_asymptoticSection β hcontr hstar S, star_sub]
  rw [hst]; exact star_mem_asymptoticZeroIdeal hx

/-- Norm-closed non-unital $*$-subalgebra $A = J + B$ of `lp (AsymptoticFiber A_nat A_infty) ∞`. -/
noncomputable def asymptoticFieldSubalgebra
    (hstar : ∀ (n : ℕ) (S : A_infty), β n (star S) = star (β n S))
    (hmul : ∀ R S : A_infty, Tendsto (fun n : ℕ ↦ ‖β n (R * S) - β n R * β n S‖) atTop (𝓝 0)) :
    NonUnitalStarSubalgebra ℂ (lp (AsymptoticFiber A_nat A_infty) ∞) where
  toNonUnitalSubalgebra :=
    { toSubmodule := asymptoticSectionSumSubspace β hcontr
      mul_mem' := fun hx hy ↦ mul_mem_asymptoticSectionSumSubspace β hcontr hmul hx hy }
  star_mem' hx := star_mem_asymptoticSectionSumSubspace β hcontr hstar hx

variable (hstar : ∀ (n : ℕ) (S : A_infty), β n (star S) = star (β n S))
  (hmul : ∀ R S : A_infty, Tendsto (fun n : ℕ ↦ ‖β n (R * S) - β n R * β n S‖) atTop (𝓝 0))

/-- Definitional carrier equality between `asymptoticFieldSubalgebra` and
`asymptoticSectionSumSubspace`. -/
theorem asymptoticFieldSubalgebra_def :
    (asymptoticFieldSubalgebra β hcontr hstar hmul :
      Set (lp (AsymptoticFiber A_nat A_infty) ∞)) =
      asymptoticSectionSumSubspace β hcontr := rfl

/-- Coordinate-decay characterization of membership in `asymptoticFieldSubalgebra`. -/
@[simp, grind =]
theorem mem_asymptoticFieldSubalgebra_iff {x : lp (AsymptoticFiber A_nat A_infty) ∞} :
    x ∈ asymptoticFieldSubalgebra β hcontr hstar hmul ↔
      Tendsto (fun n : ℕ ↦ ‖(x - asymptoticSection β hcontr (x OnePoint.infty)) n‖)
        atTop (𝓝 0) :=
  mem_asymptoticSectionSumSubspace_iff β hcontr

/-- Norm-closedness instance equipping `asymptoticFieldSubalgebra` with `NonUnitalCStarAlgebra`. -/
instance isClosed_asymptoticFieldSubalgebra :
    IsClosed (asymptoticFieldSubalgebra β hcontr hstar hmul :
      Set (lp (AsymptoticFiber A_nat A_infty) ∞)) :=
  isClosed_asymptoticSectionSumSubspace β hcontr

/-- Coordinate evaluation $*$-homomorphism $\pi_t : A \to \mathcal{A}_t$ on
`asymptoticFieldSubalgebra`. -/
def asymptoticFieldEval (t : OnePoint ℕ) :
    asymptoticFieldSubalgebra β hcontr hstar hmul →⋆ₙₐ[ℂ] AsymptoticFiber A_nat A_infty t where
  toFun x := (x : lp (AsymptoticFiber A_nat A_infty) ∞) t
  map_smul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
  map_mul' _ _ := rfl; map_star' _ := rfl

/-- Definitional unfolding of `CStarAlgebra.asymptoticFieldEval`. -/
theorem asymptoticFieldEval_def (t : OnePoint ℕ)
    (x : asymptoticFieldSubalgebra β hcontr hstar hmul) :
    asymptoticFieldEval β hcontr hstar hmul t x =
      (x : lp (AsymptoticFiber A_nat A_infty) ∞) t := rfl

/-- Coordinate evaluation rule for `CStarAlgebra.asymptoticFieldEval`. -/
@[simp, grind =]
theorem asymptoticFieldEval_apply (t : OnePoint ℕ)
    (x : asymptoticFieldSubalgebra β hcontr hstar hmul) :
    asymptoticFieldEval β hcontr hstar hmul t x =
      (x : lp (AsymptoticFiber A_nat A_infty) ∞) t := rfl

/-- Every coordinate evaluation `asymptoticFieldEval β hcontr hstar hmul t` is surjective. -/
theorem asymptoticFieldEval_surjective (t : OnePoint ℕ) :
    Function.Surjective (asymptoticFieldEval β hcontr hstar hmul t) := by
  induction t using OnePoint.rec with
  | infty =>
    exact fun S ↦ ⟨⟨asymptoticSection β hcontr S, Submodule.mem_sup_right ⟨S, rfl⟩⟩, rfl⟩
  | coe n =>
    exact fun y ↦ ⟨⟨asymptoticSingleNat n y,
      Submodule.mem_sup_left (asymptoticSingleNat_mem_asymptoticZeroIdeal n y)⟩,
      asymptoticSingleNat_apply_self n y⟩

/-- Whenever $A_\infty$ is nontrivial, `asymptoticFieldSubalgebra` is nontrivial. -/
instance instNontrivialAsymptoticFieldSubalgebra [Nontrivial A_infty] :
    Nontrivial (asymptoticFieldSubalgebra β hcontr hstar hmul) := by
  have : Nontrivial (AsymptoticFiber A_nat A_infty OnePoint.infty) := ‹Nontrivial A_infty›
  exact (asymptoticFieldEval_surjective β hcontr hstar hmul OnePoint.infty).nontrivial

/-- The kernel of evaluation at $\infty$ on `asymptoticFieldSubalgebra` equals $J$. -/
@[simp]
theorem mem_ker_asymptoticFieldEval_infty_iff
    (x : asymptoticFieldSubalgebra β hcontr hstar hmul) :
    x ∈ TwoSidedIdeal.ker (asymptoticFieldEval β hcontr hstar hmul OnePoint.infty) ↔
      (x : lp (AsymptoticFiber A_nat A_infty) ∞) ∈ asymptoticZeroIdeal A_nat A_infty := by
  rw [TwoSidedIdeal.mem_ker, asymptoticFieldEval_apply]
  refine ⟨fun hx0 ↦ ?_, fun hxJ ↦ (mem_asymptoticZeroIdeal_iff.mp hxJ).1⟩
  have hsub := (sub_asymptoticSection_mem_asymptoticZeroIdeal_iff β hcontr).mp x.2
  let S : A_infty := (x : lp (AsymptoticFiber A_nat A_infty) ∞) OnePoint.infty
  have h0 : asymptoticSection β hcontr S = 0 := by rw [show S = 0 from hx0, map_zero]
  change (x : lp (AsymptoticFiber A_nat A_infty) ∞) - asymptoticSection β hcontr S ∈ _ at hsub
  rwa [h0, sub_zero] at hsub

/-- Local closure of `asymptoticFieldSubalgebra` over `OnePoint ℕ`: any section locally
approximable by elements of $A = J + B$ belongs to $A = J + B$. -/
theorem exists_mem_asymptoticFieldSubalgebra_of_locally_approx
    (x : ∀ t : OnePoint ℕ, AsymptoticFiber A_nat A_infty t)
    (hloc : ∀ t : OnePoint ℕ, ∀ ε > 0,
      ∃ a : asymptoticFieldSubalgebra β hcontr hstar hmul,
        ∀ᶠ s in 𝓝 t, ‖x s - asymptoticFieldEval β hcontr hstar hmul s a‖ < ε) :
    ∃ a : asymptoticFieldSubalgebra β hcontr hstar hmul,
      ∀ t, asymptoticFieldEval β hcontr hstar hmul t a = x t := by
  have hcoe : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 OnePoint.infty) :=
    (OnePoint.continuous_iff_from_nat (id : OnePoint ℕ → OnePoint ℕ)).mp continuous_id
  let b_inf := asymptoticSection β hcontr (x OnePoint.infty)
  have hlim : Tendsto (fun n : ℕ ↦ ‖x n - b_inf n‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨a, ha⟩ := hloc OnePoint.infty (ε / 3) (by positivity)
    have hainf : ‖x OnePoint.infty - a.1 OnePoint.infty‖ < ε / 3 := ha.self_of_nhds
    have ha_sub : Tendsto
        (fun n : ℕ ↦ ‖(a.1 - asymptoticSection β hcontr (a.1 OnePoint.infty)) n‖) atTop (𝓝 0) :=
      (mem_asymptoticFieldSubalgebra_iff β hcontr hstar hmul).mp a.2
    let b_a := asymptoticSection β hcontr (a.1 OnePoint.infty)
    filter_upwards [hcoe.eventually ha,
      (Metric.tendsto_nhds.mp ha_sub) (ε / 3) (by positivity)] with n hn1 hn2
    rw [Real.dist_0_eq_abs, abs_norm] at hn2 ⊢
    have hdecomp : x n - b_inf n =
        (x n - a.1 n) + (a.1 n - b_a n) + (b_a n - b_inf n) := by abel
    have hcontr_n : ‖b_a n - b_inf n‖ ≤ ‖x OnePoint.infty - a.1 OnePoint.infty‖ := by
      let S_a : A_infty := a.1 OnePoint.infty
      let S_x : A_infty := x OnePoint.infty
      have hsub_sec : b_a - b_inf = asymptoticSection β hcontr (S_a - S_x) :=
        (map_sub (asymptoticSection β hcontr) S_a S_x).symm
      calc ‖b_a n - b_inf n‖
          = ‖(b_a - b_inf) (n : OnePoint ℕ)‖ := rfl
        _ ≤ ‖b_a - b_inf‖ :=
            lp.norm_apply_le_norm ENNReal.top_ne_zero (b_a - b_inf) (n : OnePoint ℕ)
        _ = ‖asymptoticSection β hcontr (S_a - S_x)‖ := congrArg norm hsub_sec
        _ = ‖S_a - S_x‖ := norm_asymptoticSection β hcontr (S_a - S_x)
        _ = ‖x OnePoint.infty - a.1 OnePoint.infty‖ := norm_sub_rev S_a S_x
    have hn1' : ‖x n - a.1 n‖ < ε / 3 := hn1
    have hn2' : ‖a.1 n - b_a n‖ < ε / 3 := hn2
    calc ‖x n - b_inf n‖
        = ‖(x n - a.1 n) + (a.1 n - b_a n) + (b_a n - b_inf n)‖ := congrArg norm hdecomp
      _ ≤ ‖(x n - a.1 n) + (a.1 n - b_a n)‖ + ‖b_a n - b_inf n‖ := norm_add_le _ _
      _ ≤ ‖x n - a.1 n‖ + ‖a.1 n - b_a n‖ + ‖x OnePoint.infty - a.1 OnePoint.infty‖ :=
          add_le_add (norm_add_le _ _) hcontr_n
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
  let M : ℝ := max (1 + ‖x OnePoint.infty‖) (∑ k ∈ Finset.range N, ‖x (k : OnePoint ℕ)‖)
  have hx_memℓp : Memℓp x ∞ := memℓp_infty ⟨M, by
    rintro _ ⟨t, rfl⟩
    refine OnePoint.rec (C := fun t ↦ ‖x t‖ ≤ M) ?_ (fun n ↦ ?_) t
    · exact (show ‖x OnePoint.infty‖ ≤ 1 + ‖x OnePoint.infty‖ by linarith).trans (le_max_left _ _)
    · by_cases hn : n < N
      · exact (Finset.single_le_sum (f := fun k : ℕ ↦ ‖x (k : OnePoint ℕ)‖)
          (fun k _ ↦ norm_nonneg (x (k : OnePoint ℕ)))
          (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      · have hle : ‖x n‖ ≤ ‖x n - b_inf n‖ + ‖b_inf n‖ := by
          simpa only [sub_add_cancel] using norm_add_le (x n - b_inf n) (b_inf n)
        have h1 : ‖x n - b_inf n‖ < 1 := hN n (Nat.le_of_not_lt hn)
        have h2 : ‖b_inf n‖ ≤ ‖x OnePoint.infty‖ := by
          calc ‖b_inf (n : OnePoint ℕ)‖
              ≤ ‖b_inf‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero b_inf (n : OnePoint ℕ)
            _ = ‖x OnePoint.infty‖ := norm_asymptoticSection β hcontr (x OnePoint.infty)
        exact (show ‖x n‖ ≤ 1 + ‖x OnePoint.infty‖ by linarith).trans (le_max_left _ _)⟩
  let x_lp : lp (AsymptoticFiber A_nat A_infty) ∞ := ⟨x, hx_memℓp⟩
  have hx_mem : x_lp ∈ asymptoticFieldSubalgebra β hcontr hstar hmul :=
    (mem_asymptoticFieldSubalgebra_iff β hcontr hstar hmul).mpr hlim
  exact ⟨⟨x_lp, hx_mem⟩, fun _ ↦ rfl⟩

/-- **Asymptotic Continuous Field Theorem**: if $\beta_n : A_\infty \to A_n$ is contractive,
$*$-preserving, asymptotically multiplicative, and asymptotically isometric, then
`asymptoticFieldSubalgebra` with coordinate evaluations is a continuous field over `OnePoint ℕ`. -/
theorem isContinuousField_asymptotic
    (hisom : ∀ S : A_infty, Tendsto (fun n : ℕ ↦ ‖β n S‖) atTop (𝓝 ‖S‖)) :
    IsContinuousField (OnePoint ℕ) (asymptoticFieldSubalgebra β hcontr hstar hmul)
      (AsymptoticFiber A_nat A_infty) (asymptoticFieldEval β hcontr hstar hmul) :=
  ⟨asymptoticFieldEval_surjective β hcontr hstar hmul,
   fun _ hx ↦ Subtype.ext (lp.ext <| funext hx),
   fun x ↦ (OnePoint.continuous_iff_from_nat _).mpr
     (tendsto_norm_of_mem_asymptoticSectionSumSubspace hisom x.2),
   fun _ ↦ by rw [Filter.cocompact_eq_bot]; exact tendsto_bot,
   fun x _ hloc ↦ exists_mem_asymptoticFieldSubalgebra_of_locally_approx β hcontr hstar hmul x hloc⟩

/-- Exact equivalence between `IsContinuousField` on `asymptoticFieldSubalgebra` and asymptotic
isometricity of $(\beta_n)_{n \in \mathbb{N}}$. -/
theorem isContinuousField_asymptotic_iff :
    IsContinuousField (OnePoint ℕ) (asymptoticFieldSubalgebra β hcontr hstar hmul)
        (AsymptoticFiber A_nat A_infty) (asymptoticFieldEval β hcontr hstar hmul) ↔
      ∀ S : A_infty, Tendsto (fun n : ℕ ↦ ‖β n S‖) atTop (𝓝 ‖S‖) :=
  ⟨fun hcf S ↦ (OnePoint.continuous_iff_from_nat _).mp
    (hcf.continuous_norm ⟨asymptoticSection β hcontr S, Submodule.mem_sup_right ⟨S, rfl⟩⟩),
   isContinuousField_asymptotic β hcontr hstar hmul⟩

/-- Transport of the asymptotic continuous field along a homeomorphism $e : T \simeq_t \mathbb{N}
\cup \{\infty\}$. -/
theorem isContinuousField_asymptotic_of_homeomorph {T : Type*} [TopologicalSpace T]
    (e : T ≃ₜ OnePoint ℕ) (hisom : ∀ S : A_infty, Tendsto (fun n : ℕ ↦ ‖β n S‖) atTop (𝓝 ‖S‖)) :
    IsContinuousField T (asymptoticFieldSubalgebra β hcontr hstar hmul)
      (fun s ↦ AsymptoticFiber A_nat A_infty (e s))
      (fun s ↦ asymptoticFieldEval β hcontr hstar hmul (e s)) :=
  (isContinuousField_asymptotic β hcontr hstar hmul hisom).comapHomeomorph e

end Subalgebra

end AsymptoticContinuousField

/-! ### Non-Vacuity and Sharpness Witnesses on $\mathbb{C}$ -/

section Witnesses

/-- The trivial non-unital continuous field $C_0(\mathbb{R}, \mathbb{C})$ is nontrivial. -/
theorem nontrivial_zeroAtInfty_real_complex : Nontrivial C₀(ℝ, ℂ) :=
  ((isContinuousField_zeroAtInfty ℝ ℂ).surjective 0).nontrivial

/-- Strictly asymptotic scalar contraction $\beta_n(z) = \frac{n}{n + 1} z$ on $\mathbb{C}$. -/
noncomputable def asymptoticScalarMap (n : ℕ) : ℂ →L[ℂ] ℂ :=
  (((n : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ

/-- Definitional unfolding of `CStarAlgebra.asymptoticScalarMap`. -/
theorem asymptoticScalarMap_def (n : ℕ) (z : ℂ) :
    asymptoticScalarMap n z = (((n : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * z := rfl

/-- Evaluation rule for `CStarAlgebra.asymptoticScalarMap`. -/
@[simp, grind =]
theorem asymptoticScalarMap_apply (n : ℕ) (z : ℂ) :
    asymptoticScalarMap n z = (((n : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * z := rfl

/-- For every $n \ge 1$, `asymptoticScalarMap n` is strictly non-multiplicative at $1 \in
\mathbb{C}$. -/
theorem asymptoticScalarMap_not_mul {n : ℕ} (hn : 1 ≤ n) :
    asymptoticScalarMap n (1 * 1) ≠ asymptoticScalarMap n 1 * asymptoticScalarMap n 1 := by
  simp only [asymptoticScalarMap_apply, mul_one]; intro h
  have hr : (n : ℝ) / ((n : ℝ) + 1) = ((n : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1)) := by
    exact_mod_cast h
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hlt : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
  linarith [mul_left_cancel₀ (div_ne_zero hnpos.ne' hpos.ne') (by linarith :
    ((n : ℝ) / ((n : ℝ) + 1)) * 1 = ((n : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1)))]

private lemma norm_asymptoticScalarMap_coeff (n : ℕ) :
    ‖(((n : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)‖ = (n : ℝ) / ((n : ℝ) + 1) := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Contractivity $\|\beta_n(z)\| \le \|z\|$ of `asymptoticScalarMap`. -/
theorem norm_asymptoticScalarMap_le (n : ℕ) (z : ℂ) : ‖asymptoticScalarMap n z‖ ≤ ‖z‖ := by
  rw [asymptoticScalarMap_apply, norm_mul, norm_asymptoticScalarMap_coeff]
  exact mul_le_of_le_one_left (norm_nonneg z) ((div_le_one (by positivity)).mpr (by linarith))

/-- $*$-preservation of `asymptoticScalarMap`. -/
theorem map_star_asymptoticScalarMap (n : ℕ) (z : ℂ) :
    asymptoticScalarMap n (star z) = star (asymptoticScalarMap n z) := by
  simp [asymptoticScalarMap_apply, mul_comm]

private lemma tendsto_nat_div_succ_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have h_eq : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ ↦ 1 - ((n : ℝ) + 1)⁻¹ := by
    ext n; have : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [h_eq]; simpa using tendsto_const_nhds.sub hinv

/-- Asymptotic multiplicativity of `asymptoticScalarMap`. -/
theorem tendsto_asymptoticScalarMap_mul_sub (w z : ℂ) :
    Tendsto (fun n : ℕ ↦
      ‖asymptoticScalarMap n (w * z) - asymptoticScalarMap n w * asymptoticScalarMap n z‖)
      atTop (𝓝 0) := by
  have hdiff : Tendsto (fun n : ℕ ↦ |(n : ℝ) / ((n : ℝ) + 1) -
      ((n : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1))| * ‖w * z‖) atTop (𝓝 0) := by
    simpa using (tendsto_nat_div_succ_one.sub
      (tendsto_nat_div_succ_one.mul tendsto_nat_div_succ_one)).abs.mul_const ‖w * z‖
  have heq : (fun n : ℕ ↦
      ‖asymptoticScalarMap n (w * z) - asymptoticScalarMap n w * asymptoticScalarMap n z‖) =
      fun n : ℕ ↦ |(n : ℝ) / ((n : ℝ) + 1) -
        ((n : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1))| * ‖w * z‖ := by
    ext n
    have halg : asymptoticScalarMap n (w * z) -
        asymptoticScalarMap n w * asymptoticScalarMap n z =
        ((((n : ℝ) / ((n : ℝ) + 1) -
          ((n : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ)) * (w * z) := by
      simp only [asymptoticScalarMap_apply, Complex.ofReal_sub, Complex.ofReal_mul]; ring
    rw [halg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [heq]; exact hdiff

/-- Asymptotic isometricity of `asymptoticScalarMap`. -/
theorem tendsto_norm_asymptoticScalarMap (z : ℂ) :
    Tendsto (fun n : ℕ ↦ ‖asymptoticScalarMap n z‖) atTop (𝓝 ‖z‖) := by
  have heq : (fun n : ℕ ↦ ‖asymptoticScalarMap n z‖) =
      fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) * ‖z‖ := by
    ext n; rw [asymptoticScalarMap_apply, norm_mul, norm_asymptoticScalarMap_coeff]
  rw [heq]; simpa using tendsto_nat_div_succ_one.mul_const ‖z‖

/-- Concrete nontrivial asymptotic $C^*$-subalgebra over `OnePoint ℕ` from `asymptoticScalarMap`. -/
noncomputable abbrev asymptoticScalarWitnessAlgebra :
    NonUnitalStarSubalgebra ℂ (lp (AsymptoticFiber (fun _ : ℕ ↦ ℂ) ℂ) ∞) :=
  asymptoticFieldSubalgebra asymptoticScalarMap
    norm_asymptoticScalarMap_le map_star_asymptoticScalarMap tendsto_asymptoticScalarMap_mul_sub

/-- Positive witness: `asymptoticScalarWitnessAlgebra` is nontrivial and forms a continuous field
over `OnePoint ℕ`. -/
theorem isContinuousField_asymptoticScalarWitness :
    Nontrivial asymptoticScalarWitnessAlgebra ∧
    IsContinuousField (OnePoint ℕ) asymptoticScalarWitnessAlgebra
      (AsymptoticFiber (fun _ : ℕ ↦ ℂ) ℂ)
      (asymptoticFieldEval asymptoticScalarMap norm_asymptoticScalarMap_le
        map_star_asymptoticScalarMap tendsto_asymptoticScalarMap_mul_sub) :=
  ⟨inferInstance, isContinuousField_asymptotic asymptoticScalarMap norm_asymptoticScalarMap_le
    map_star_asymptoticScalarMap tendsto_asymptoticScalarMap_mul_sub
    tendsto_norm_asymptoticScalarMap⟩

/-- Asymptotic multiplicativity of the constant zero contraction `fun _ ↦ asymptoticScalarMap 0`. -/
theorem tendsto_asymptoticScalarMap_zero_mul_sub (w z : ℂ) :
    Tendsto (fun _ : ℕ ↦
      ‖asymptoticScalarMap 0 (w * z) - asymptoticScalarMap 0 w * asymptoticScalarMap 0 z‖)
      atTop (𝓝 0) := by
  simp [asymptoticScalarMap_apply]

/-- Asymptotic $C^*$-subalgebra over `OnePoint ℕ` built from $\beta_n = 0$
(`asymptoticScalarMap 0`). -/
noncomputable abbrev asymptoticZeroMapAlgebra :
    NonUnitalStarSubalgebra ℂ (lp (AsymptoticFiber (fun _ : ℕ ↦ ℂ) ℂ) ∞) :=
  asymptoticFieldSubalgebra (fun _ : ℕ ↦ asymptoticScalarMap 0)
    (fun _ ↦ norm_asymptoticScalarMap_le 0) (fun _ ↦ map_star_asymptoticScalarMap 0)
    tendsto_asymptoticScalarMap_zero_mul_sub

/-- Negative sharpness witness: `asymptoticZeroMapAlgebra` is nontrivial, yet fails
`IsContinuousField` over `OnePoint ℕ` when asymptotic isometricity is omitted. -/
theorem not_isContinuousField_asymptoticZeroMapAlgebra :
    Nontrivial asymptoticZeroMapAlgebra ∧
    ¬ IsContinuousField (OnePoint ℕ) asymptoticZeroMapAlgebra
      (AsymptoticFiber (fun _ : ℕ ↦ ℂ) ℂ)
      (asymptoticFieldEval (fun _ : ℕ ↦ asymptoticScalarMap 0)
        (fun _ ↦ norm_asymptoticScalarMap_le 0) (fun _ ↦ map_star_asymptoticScalarMap 0)
        tendsto_asymptoticScalarMap_zero_mul_sub) := by
  refine ⟨inferInstance, ?_⟩
  rw [isContinuousField_asymptotic_iff]; intro hisom
  have h1 := hisom (1 : ℂ); simp only [asymptoticScalarMap_apply, Nat.cast_zero, zero_div,
    Complex.ofReal_zero, zero_mul, norm_zero, norm_one] at h1
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h1)

/-- Coordinate evaluation $*$-homomorphism on $\ell^\infty(\mathbb{N} \cup \{\infty\},
\mathbb{C})$. -/
def lpOnePointNatEval (t : OnePoint ℕ) : lp (fun _ : OnePoint ℕ ↦ ℂ) ∞ →⋆ₙₐ[ℂ] ℂ where
  toFun x := x t
  map_smul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
  map_mul' _ _ := rfl; map_star' _ := rfl

/-- Evaluation rule for `CStarAlgebra.lpOnePointNatEval`. -/
@[simp, grind =]
theorem lpOnePointNatEval_apply (t : OnePoint ℕ) (x : lp (fun _ : OnePoint ℕ ↦ ℂ) ∞) :
    lpOnePointNatEval t x = x t := rfl

/-- Negative separation witness: $\ell^\infty(\mathbb{N} \cup \{\infty\}, \mathbb{C})$ with
coordinate projections is not a continuous field over `OnePoint ℕ`. -/
theorem not_isContinuousField_lp_onePoint_nat :
    ¬ IsContinuousField (OnePoint ℕ) (lp (fun _ : OnePoint ℕ ↦ ℂ) ∞)
      (fun _ ↦ ℂ) lpOnePointNatEval := by
  intro hcf; classical
  let e : lp (fun _ : OnePoint ℕ ↦ ℂ) ∞ := lp.single ∞ OnePoint.infty (1 : ℂ)
  have hcont := (OnePoint.continuous_iff_from_nat _).mp (hcf.continuous_norm e)
  have hlim0 : Tendsto (fun n : ℕ ↦ ‖lpOnePointNatEval n e‖) atTop (𝓝 (0 : ℝ)) := by
    rw [show (fun n : ℕ ↦ ‖lpOnePointNatEval n e‖) = fun _ ↦ (0 : ℝ) by ext n; simp [e]]
    exact tendsto_const_nhds
  rw [show ‖lpOnePointNatEval OnePoint.infty e‖ = 1 by simp [e]] at hcont
  exact zero_ne_one (tendsto_nhds_unique hlim0 hcont)

/-- Negative sharpness witness: constant scalar sections $\mathbb{C}$ over $[0, 1]$ fail
`IsContinuousField` (violating local closure / $C([0, 1])$-module closure despite satisfying
surjectivity, faithfulness, norm continuity, and compactness). -/
theorem not_isContinuousField_const_Icc :
    ¬ IsContinuousField (Set.Icc (0 : ℝ) 1) ℂ (fun _ ↦ ℂ)
      (fun _ ↦ NonUnitalStarAlgHom.id ℂ ℂ) := by
  intro hcf
  let φ : C(Set.Icc (0 : ℝ) 1, ℂ) :=
    ⟨fun t ↦ (t.1 : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩
  obtain ⟨b, hb⟩ := hcf.exists_smul_continuousMap φ (1 : ℂ)
  have h0 : b = 0 := by simpa [φ] using hb ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have h1 : b = 1 := by simpa [φ] using hb ⟨1, right_mem_Icc.mpr zero_le_one⟩
  exact zero_ne_one (h0.symm.trans h1)

/-- Negative sharpness witness: constant scalar sections $\mathbb{C}$ over $\mathbb{R}$ fail
`IsContinuousField` (violating vanishing at infinity along `cocompact ℝ`). -/
theorem not_isContinuousField_const_real :
    ¬ IsContinuousField ℝ ℂ (fun _ ↦ ℂ) (fun _ ↦ NonUnitalStarAlgHom.id ℂ ℂ) := by
  intro hcf
  have h1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (cocompact ℝ) (𝓝 0) := by
    simpa using hcf.tendsto_norm_cocompact (1 : ℂ)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- Negative sharpness witness: restricting $C([0, 1], \mathbb{C})$ to the dense open subspace
$(0, 1) \subset [0, 1]$ fails `IsContinuousField` (violating vanishing at infinity on $(0, 1)$). -/
theorem not_isContinuousField_restrict_Ioo :
    ¬ IsContinuousField (Set.Ioo (0 : ℝ) 1) C(Set.Icc (0 : ℝ) 1, ℂ) (fun _ ↦ ℂ)
      (fun t ↦ continuousMapEval (Set.Icc (0 : ℝ) 1) ℂ ⟨t.1, Ioo_subset_Icc_self t.2⟩) := by
  intro hcf
  have hnc : NoncompactSpace (Set.Ioo (0 : ℝ) 1) := by
    refine ⟨fun hcomp ↦ ?_⟩
    have hclosed : IsClosed (Set.Ioo (0 : ℝ) 1) :=
      (isCompact_iff_compactSpace.mpr ⟨hcomp⟩).isClosed
    have h0mem : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [← hclosed.closure_eq, closure_Ioo zero_ne_one]
      exact left_mem_Icc.mpr zero_le_one
    exact lt_irrefl 0 h0mem.1
  have h1 : Tendsto (fun _ : Set.Ioo (0 : ℝ) 1 ↦ (1 : ℝ))
      (cocompact (Set.Ioo (0 : ℝ) 1)) (𝓝 0) := by
    simpa using hcf.tendsto_norm_cocompact (ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℂ))
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

end Witnesses
end CStarAlgebra
