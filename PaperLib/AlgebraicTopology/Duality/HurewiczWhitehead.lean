module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Whitehead
public import TauCeti.AlgebraicTopology.Singular.BettiNumber

import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap
import TauCeti.AlgebraicTopology.Singular.Point
import TauCeti.Topology.Homotopy.HomotopyGroup.Product
import TauCeti.Topology.Homotopy.HomotopyGroup.TopologicalVectorSpace

/-!
# Homotopical Connectivity, the Hurewicz Commutator Kernel, and Cohomological Whitehead Invariance

This module develops $n$-connectedness of topological spaces (`TopologicalSpace.IsNConnected`),
its characterizations via path-connectivity, simple connectivity, and $(n + 1)$-connected terminal
maps, its invariance under weak homotopy equivalences, products, and real topological vector spaces,
and positive-degree singular homology vanishing up to degree $n$. Building on `TauCeti`'s degree-one
and higher Hurewicz isomorphisms and Whitehead's theorem on spaces of CW type, we establish:

1. **Poincaré–Hurewicz commutator kernel and perfectness criterion**: for a path-connected space
   $X$, the degree-one Hurewicz homomorphism $\pi_1(X, x_0) \to H_1(X; \mathbb{Z})$ is surjective
   with kernel equal to the commutator subgroup $[\pi_1(X, x_0), \pi_1(X, x_0)]$, so
   $H_1(X; \mathbb{Z})$ vanishes if and only if $\pi_1(X, x_0)$ is perfect.
2. **Finite-range homological Hurewicz connectivity criterion**: a $1$-connected space $X$ is
   $n$-connected ($n \ge 1$) if and only if $H_k(X; \mathbb{Z}) = 0$ for all $2 \le k \le n$.
3. **Cohomological, cup-product, Betti, and Euler invariance of weak homotopy equivalences**:
   every weak homotopy equivalence preserves singular Betti numbers over division rings and induces
   degreewise linear isomorphisms on singular cohomology over fields without CW hypotheses; between
   spaces of CW type, it induces degreewise linear isomorphisms on singular cohomology with
   arbitrary abelian coefficients, intertwines singular Alexander–Whitney cup products, and
   preserves topological Euler characteristics on spaces of finite CW type.
4. **Euclidean and spherical witnesses**: Euclidean spaces $\mathbb{R}^d$ are $n$-connected for all
   $n$, the unit $(n + 1)$-sphere $S^{n+1} \subseteq \mathbb{R}^{n+2}$ is $n$-connected and not
   $(n + 1)$-connected, and the unit $0$-sphere $S^0 \subseteq \mathbb{R}^1$ is neither
   $0$-connected nor weakly homotopy equivalent to $\mathbb{R}$.

## Main declarations

- `TopologicalSpace.IsNConnected`, `TopologicalSpace.isNConnected_def`,
  `TopologicalSpace.isNConnected_iff`, `TopologicalSpace.IsNConnected.nonempty`,
  `TopologicalSpace.IsNConnected.subsingleton_homotopyGroup`, `TopologicalSpace.IsNConnected.mono`:
  $n$-connected topological spaces and basic monotonicity.
- `TopologicalSpace.isNConnected_zero_iff_pathConnectedSpace`,
  `TopologicalSpace.isNConnected_one_iff_simplyConnectedSpace`,
  `TopologicalSpace.isNConnected_iff_const_punit_isNConnected`,
  `ContinuousMap.IsWeakHomotopyEquivalence.isNConnected_space_iff`,
  `ContinuousMap.HomotopyEquiv.isNConnected_space_iff`,
  `Homeomorph.isNConnected_space_iff`,
  `TopologicalSpace.isNConnected_prod_iff`,
  `TopologicalSpace.isNConnected_of_topologicalVectorSpace`,
  `TopologicalSpace.IsNConnected.isZero_singularHomology`:
  characterizations, homotopy/product invariance, and singular homology vanishing of $n$-connected
  spaces.
- `TauCeti.HurewiczOne.hurewicz₁_surjective`,
  `TauCeti.HurewiczOne.ker_hurewicz₁_eq_commutator`,
  `TauCeti.HurewiczOne.subsingleton_homology_one_iff_commutator_eq_top`,
  `TauCeti.HurewiczOne.isZero_homology_one_iff_commutator_eq_top`:
  surjectivity, commutator kernel, and perfectness criterion for the degree-one Hurewicz map.
- `TopologicalSpace.isNConnected_iff_forall_isZero_singularHomology`,
  `TopologicalSpace.isNConnected_iff_forall_subsingleton_singularHomology`,
  `TopologicalSpace.isNConnected_iff_forall_isZero_singularHomology_of_simplyConnectedSpace`,
  `TopologicalSpace.isNConnected_iff_forall_subsingleton_singularHomology_of_simplyConnectedSpace`:
  finite-range homological Hurewicz connectivity criteria for $1$-connected and simply connected
  spaces.
- `ContinuousMap.IsWeakHomotopyEquivalence.bettiNumber_eq`,
  `ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyFieldEquiv`,
  `ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyFieldEquiv_def`,
  `ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyFieldEquiv_apply`,
  `ContinuousMap.IsWeakHomotopyEquivalence.isIso_singularCohomologyMap_of_cwType`,
  `ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyLinearEquiv`,
  `ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyLinearEquiv_def`,
  `ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyLinearEquiv_apply`,
  `ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyLinearEquiv_symm_apply`,
  `ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyLinearEquiv_singularCup`,
  `ContinuousMap.IsWeakHomotopyEquivalence.eulerChar_eq`:
  unconditional Betti/field-cohomology invariance and CW-type arbitrary-coefficient cohomological,
  cup-product, and Euler characteristic invariance of weak homotopy equivalences.
- `TopologicalSpace.isNConnected_euclideanSpace`,
  `ContinuousMap.isWeakHomotopyEquivalence_of_euclideanSpace`,
  `ContinuousMap.isWeakHomotopyEquivalence_const_real_euclideanSpace_two`,
  `TopologicalSpace.isNConnected_sphere`,
  `TopologicalSpace.not_isNConnected_succ_sphere`,
  `TopologicalSpace.sphereZeroPos`,
  `TopologicalSpace.not_isNConnected_zero_sphere_zero`,
  `ContinuousMap.not_isWeakHomotopyEquivalence_const_real_sphereZeroPos`:
  nontrivial positive and negative witnesses on Euclidean spaces and unit spheres.
-/

public section

noncomputable section

open scoped Topology Topology.Homotopy ContinuousMap
open CategoryTheory Limits AlgebraicTopology MonoidalCategory

universe w v u

/-! ### `n`-connected topological spaces and characterizations -/

namespace TopologicalSpace

/-- A topological space $X$ is *$n$-connected* ($n \in \mathbb{N}$) if $X$ is nonempty and for
every $0 \le k \le n$ and every basepoint $x_0 \in X$, the homotopy set $\pi_k(X, x_0)$ is a
subsingleton. -/
def IsNConnected (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ ∀ k ≤ n, ∀ x₀ : X, Subsingleton (π_ k X x₀)

/-- Definitional unfolding of `TopologicalSpace.IsNConnected`. -/
theorem isNConnected_def (n : ℕ) (X : Type*) [TopologicalSpace X] :
    IsNConnected n X = (Nonempty X ∧ ∀ k ≤ n, ∀ x₀ : X, Subsingleton (π_ k X x₀)) :=
  (rfl)

section Basic

variable {m n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Unfolding equivalence for `TopologicalSpace.IsNConnected`. -/
@[grind =]
theorem isNConnected_iff :
    IsNConnected n X ↔ Nonempty X ∧ ∀ k ≤ n, ∀ x₀ : X, Subsingleton (π_ k X x₀) :=
  (Iff.rfl)

/-- Every $n$-connected topological space is nonempty. -/
theorem IsNConnected.nonempty (h : IsNConnected n X) : Nonempty X :=
  h.1

/-- In an $n$-connected topological space $X$, every homotopy set $\pi_k(X, x_0)$ with $k \le n$
is a subsingleton. -/
theorem IsNConnected.subsingleton_homotopyGroup (h : IsNConnected n X) {k : ℕ} (hk : k ≤ n)
    (x₀ : X) : Subsingleton (π_ k X x₀) :=
  h.2 k hk x₀

/-- Monotonicity of $n$-connectedness: if $m \le n$ and $X$ is $n$-connected, then $X$ is
$m$-connected. -/
theorem IsNConnected.mono (h : IsNConnected n X) (hmn : m ≤ n) : IsNConnected m X :=
  ⟨h.1, fun k hk x₀ ↦ h.2 k (hk.trans hmn) x₀⟩

/-- A topological space is $0$-connected if and only if it is path-connected. -/
theorem isNConnected_zero_iff_pathConnectedSpace :
    IsNConnected 0 X ↔ PathConnectedSpace X := by
  constructor
  · rintro ⟨⟨x₀⟩, h⟩
    exact (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x₀).mpr (h 0 le_rfl x₀)
  · intro hX
    refine ⟨hX.nonempty, fun k hk x₀ ↦ ?_⟩
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x₀).mp hX

/-- Every $n$-connected topological space is path-connected. -/
theorem IsNConnected.pathConnectedSpace (h : IsNConnected n X) : PathConnectedSpace X :=
  isNConnected_zero_iff_pathConnectedSpace.mp (h.mono (Nat.zero_le n))

/-- A topological space is $1$-connected if and only if it is simply connected. -/
theorem isNConnected_one_iff_simplyConnectedSpace :
    IsNConnected 1 X ↔ SimplyConnectedSpace X := by
  rw [simply_connected_iff_loops_nullhomotopic]
  constructor
  · intro h
    have hpc : PathConnectedSpace X := h.pathConnectedSpace
    refine ⟨hpc, fun x γ ↦ ?_⟩
    have h1 : Subsingleton (π_ 1 X x) := h.subsingleton_homotopyGroup le_rfl x
    have hfg : Subsingleton (FundamentalGroup X x) :=
      HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.mp h1
    have heq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)) :=
      hfg.elim _ _
    exact Quotient.exact (congrArg FundamentalGroup.toPath heq)
  · rintro ⟨hpc, hloops⟩
    have : SimplyConnectedSpace X := simply_connected_iff_loops_nullhomotopic.mpr ⟨hpc, hloops⟩
    refine ⟨hpc.nonempty, fun k hk x₀ ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · exact (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x₀).mp hpc
    · exact HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.mpr inferInstance

/-- For $1 \le n$, every $n$-connected topological space is simply connected. -/
theorem IsNConnected.simplyConnectedSpace (h : IsNConnected n X) (hn : 1 ≤ n) :
    SimplyConnectedSpace X :=
  isNConnected_one_iff_simplyConnectedSpace.mp (h.mono hn)

/-- Private universe-polymorphic helper: $X$ is $n$-connected if and only if the unique constant
map from $X$ to any one-point space $Z$ is $(n + 1)$-connected. -/
private theorem isNConnected_iff_const_unique_isNConnected {Z : Type*} [TopologicalSpace Z]
    [Unique Z] :
    IsNConnected n X ↔ (ContinuousMap.const X (default : Z)).IsNConnected (n + 1) := by
  let c : C(X, Z) := ContinuousMap.const X default
  constructor
  · rintro ⟨⟨x₀⟩, h⟩
    refine ⟨fun z ↦ ⟨x₀, Subsingleton.elim (c x₀) z ▸ Joined.refl (c x₀)⟩,
      fun k hk x ↦ ?_, fun k _ x b ↦ ?_⟩
    · have : Subsingleton (π_ k X x) := h k (Nat.lt_succ_iff.mp hk) x
      exact Function.injective_of_subsingleton _
    · exact ⟨⟦_root_.GenLoop.const⟧, Subsingleton.elim _ _⟩
  · intro hc
    obtain ⟨x₀, -⟩ := hc.exists_joined default
    refine ⟨⟨x₀⟩, fun k hk x ↦ ?_⟩
    exact (hc.injective k (Nat.lt_succ_of_le hk) x).subsingleton

/-- A binary product $X \times Y$ of topological spaces is $n$-connected if and only if both $X$
and $Y$ are $n$-connected. -/
theorem isNConnected_prod_iff :
    IsNConnected n (X × Y) ↔ IsNConnected n X ∧ IsNConnected n Y := by
  constructor
  · rintro ⟨⟨⟨x₀, y₀⟩⟩, h⟩
    refine ⟨⟨⟨x₀⟩, fun k hk x ↦ ?_⟩, ⟨⟨y₀⟩, fun k hk y ↦ ?_⟩⟩
    · have hprod : Subsingleton (π_ k X x × π_ k Y y₀) :=
        (HomotopyGroup.prodEquiv (N := Fin k) x y₀).subsingleton_congr.mp (h k hk (x, y₀))
      exact ⟨fun a₁ a₂ ↦ congrArg Prod.fst
        (@Subsingleton.elim _ hprod (a₁, ⟦_root_.GenLoop.const⟧) (a₂, ⟦_root_.GenLoop.const⟧))⟩
    · have hprod : Subsingleton (π_ k X x₀ × π_ k Y y) :=
        (HomotopyGroup.prodEquiv (N := Fin k) x₀ y).subsingleton_congr.mp (h k hk (x₀, y))
      exact ⟨fun b₁ b₂ ↦ congrArg Prod.snd
        (@Subsingleton.elim _ hprod (⟦_root_.GenLoop.const⟧, b₁) (⟦_root_.GenLoop.const⟧, b₂))⟩
  · rintro ⟨⟨hx, hX⟩, ⟨hy, hY⟩⟩
    refine ⟨nonempty_prod.mpr ⟨hx, hy⟩, fun k hk ⟨x, y⟩ ↦ ?_⟩
    have := hX k hk x
    have := hY k hk y
    exact (HomotopyGroup.prodEquiv (N := Fin k) x y).subsingleton_congr.mpr inferInstance

/-- Every topological vector space over $\mathbb{R}$ is $n$-connected for all $n \in \mathbb{N}$. -/
theorem isNConnected_of_topologicalVectorSpace (n : ℕ) (E : Type*)
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] :
    IsNConnected n E :=
  ⟨⟨0⟩, fun _ _ _ ↦ inferInstance⟩

end Basic

/-- A topological space $X$ is $n$-connected if and only if the unique constant continuous map
$X \to \mathrm{pt}$ to a one-point space in the same universe is an $(n + 1)$-connected map. -/
theorem isNConnected_iff_const_punit_isNConnected {n : ℕ} {X : Type u} [TopologicalSpace X] :
    IsNConnected n X ↔
      (ContinuousMap.const X (PUnit.unit : PUnit.{u + 1})).IsNConnected (n + 1) :=
  isNConnected_iff_const_unique_isNConnected

end TopologicalSpace

/-- Weak homotopy equivalences preserve and reflect $n$-connectedness of topological spaces. -/
theorem ContinuousMap.IsWeakHomotopyEquivalence.isNConnected_space_iff
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) {n : ℕ} :
    TopologicalSpace.IsNConnected n X ↔ TopologicalSpace.IsNConnected n Y := by
  rw [TopologicalSpace.isNConnected_iff_const_unique_isNConnected (Z := PUnit.{1}),
    TopologicalSpace.isNConnected_iff_const_unique_isNConnected (Z := PUnit.{1})]
  have hcomp : (ContinuousMap.const Y (PUnit.unit : PUnit.{1})).comp f =
      ContinuousMap.const X (PUnit.unit : PUnit.{1}) := rfl
  rw [← hcomp]
  exact hf.isNConnected_comp_iff'

/-- Homotopy equivalences preserve and reflect $n$-connectedness of topological spaces. -/
theorem ContinuousMap.HomotopyEquiv.isNConnected_space_iff
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) {n : ℕ} :
    TopologicalSpace.IsNConnected n X ↔ TopologicalSpace.IsNConnected n Y :=
  e.isWeakHomotopyEquivalence.isNConnected_space_iff

/-- Homeomorphisms preserve and reflect $n$-connectedness of topological spaces. -/
theorem Homeomorph.isNConnected_space_iff
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {n : ℕ} :
    TopologicalSpace.IsNConnected n X ↔ TopologicalSpace.IsNConnected n Y :=
  e.toHomotopyEquiv.isNConnected_space_iff

namespace TopologicalSpace

/-- If a topological space $X$ is $n$-connected, then for every coefficient ring $R$ and every
degree $m$ satisfying $1 \le m \le n$, the singular homology module $H_m(X; R)$ vanishes. -/
theorem IsNConnected.isZero_singularHomology {X : Type u} [TopologicalSpace X] {n : ℕ}
    (hX : IsNConnected n X) (R : Type u) [Ring R] {m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ n) :
    Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) m).obj
      (ModuleCat.of R R)).obj (TopCat.of X)) := by
  let c : C(X, PUnit.{u + 1}) := ContinuousMap.const X PUnit.unit
  have hc : c.IsNConnected (n + 1) := isNConnected_iff_const_punit_isNConnected.mp hX
  have : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).map
      (TopCat.ofHom c)) :=
    hc.isIso_singularHomologyMap R (Nat.lt_succ_of_le hm₂)
  have hPt : IsZero (((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).obj
      (TopCat.of PUnit.{u + 1})) :=
    (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) 0
      (ModuleCat.of R R) m (Nat.ne_of_gt hm₁)).of_iso
      ((TauCeti.pointSingularChainHomotopyEquiv (ModuleCat.of R R)
        (TopCat.of PUnit.{u + 1})).toHomologyIso m)
  exact hPt.of_iso
    (asIso (((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).map
      (TopCat.ofHom c)))

end TopologicalSpace

/-! ### Poincaré–Hurewicz surjectivity, commutator kernel, and perfectness criterion -/

namespace TauCeti.HurewiczOne

section CommutatorKernel

variable {X : TopCat.{0}} [PathConnectedSpace X] (x : X)

/-- **Poincaré–Hurewicz surjectivity**: on a path-connected topological space $X$, the degree-one
Hurewicz homomorphism $h_1 \colon \pi_1(X, x) \to H_1(X; \mathbb{Z})$ is surjective. -/
theorem hurewicz₁_surjective : Function.Surjective (hurewicz₁ X x) := by
  intro y
  obtain ⟨g, hg⟩ := Group.Abelianization.exists_eq_ofMul_of
    ((hurewiczAddEquiv x).symm (Multiplicative.toAdd y))
  refine ⟨g, Multiplicative.toAdd.injective ?_⟩
  rw [← hurewiczAb_ofMul_of x g, ← hurewiczAddEquiv_apply, ← hg, AddEquiv.apply_symm_apply]

/-- **Poincaré–Hurewicz commutator kernel theorem**: on a path-connected topological space $X$, the
kernel of the degree-one Hurewicz homomorphism $h_1 \colon \pi_1(X, x) \to H_1(X; \mathbb{Z})$
equals the commutator subgroup $[\pi_1(X, x), \pi_1(X, x)]$. -/
theorem ker_hurewicz₁_eq_commutator :
    (hurewicz₁ X x).ker = commutator (FundamentalGroup X x) := by
  ext g
  rw [MonoidHom.mem_ker, ← Multiplicative.toAdd.injective.eq_iff, toAdd_one,
    ← hurewiczAb_ofMul_of x g, ← hurewiczAddEquiv_apply,
    map_eq_zero_iff (hurewiczAddEquiv x) (hurewiczAddEquiv x).injective,
    ← Additive.toMul.injective.eq_iff, toMul_zero, toMul_ofMul,
    Group.Abelianization.of_eq_one_iff]

/-- On a path-connected topological space $X$, the first integral singular homology group
$H_1(X; \mathbb{Z})$ is a subsingleton if and only if the fundamental group $\pi_1(X, x)$ is
perfect, i.e., $[\pi_1(X, x), \pi_1(X, x)] = \top$. -/
theorem subsingleton_homology_one_iff_commutator_eq_top :
    Subsingleton (((TauCeti.singularChains ℤ).obj X).homology 1) ↔
      commutator (FundamentalGroup X x) = ⊤ := by
  rw [← (hurewiczHomologyAddEquiv x).subsingleton_congr,
    Additive.toMul.subsingleton_congr, subsingleton_iff_forall_eq (1 : Group.Abelianization _),
    Subgroup.eq_top_iff']
  constructor
  · intro h g
    exact Group.Abelianization.of_eq_one_iff.mp (h (Group.Abelianization.of g))
  · intro h a
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    exact Group.Abelianization.of_eq_one_iff.mpr (h g)

/-- On a path-connected topological space $X$, the first integral singular homology module
$H_1(X; \mathbb{Z})$ is a zero object in `ModuleCat ℤ` if and only if $\pi_1(X, x)$ is perfect,
i.e., $[\pi_1(X, x), \pi_1(X, x)] = \top$. -/
theorem isZero_homology_one_iff_commutator_eq_top :
    Limits.IsZero (((TauCeti.singularChains ℤ).obj X).homology 1) ↔
      commutator (FundamentalGroup X x) = ⊤ :=
  ModuleCat.isZero_iff_subsingleton.trans (subsingleton_homology_one_iff_commutator_eq_top x)

end CommutatorKernel

end TauCeti.HurewiczOne

/-! ### Finite-range homological Hurewicz connectivity criterion -/

namespace TopologicalSpace

section HurewiczConnectivity

/-- **Finite-range homological Hurewicz connectivity criterion**: a $1$-connected topological
space $X$ is $n$-connected ($n \ge 1$) if and only if its integral singular homology module
$H_k(X; \mathbb{Z})$ vanishes for every integer $k$ satisfying $2 \le k \le n$. -/
theorem isNConnected_iff_forall_isZero_singularHomology {X : Type} [TopologicalSpace X]
    (hX : IsNConnected 1 X) {n : ℕ} (hn : 1 ≤ n) :
    IsNConnected n X ↔
      ∀ k : ℕ, 2 ≤ k → k ≤ n →
        Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) := by
  constructor
  · intro h k hk₁ hk₂
    exact h.isZero_singularHomology ℤ (Nat.one_le_of_lt hk₁) hk₂
  · intro hHom
    have step : ∀ m : ℕ, m + 1 ≤ n → IsNConnected (m + 1) X := by
      intro m
      induction m with
      | zero =>
        intro _
        exact hX
      | succ m ih =>
        intro hm
        have hprev : IsNConnected (m + 1) X := ih (Nat.le_of_succ_le hm)
        refine ⟨hprev.nonempty, fun k hk x₀ ↦ ?_⟩
        rcases Nat.of_le_succ hk with hk' | rfl
        · exact hprev.subsingleton_homotopyGroup hk' x₀
        · have hlt : ∀ j < m + 2, Subsingleton (π_ j X x₀) := fun j hj ↦
            hprev.subsingleton_homotopyGroup (Nat.lt_succ_iff.mp hj) x₀
          have hSub : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 2)).obj
              (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
            ModuleCat.isZero_iff_subsingleton.mp
              (hHom (m + 2) (Nat.le_add_left 2 m) hm)
          have hAdd : Subsingleton (Additive (π_ (m + 2) X x₀)) :=
            (HomotopyGroup.hurewiczAddEquiv hlt).subsingleton_congr.mpr hSub
          exact Additive.ofMul.subsingleton_congr.mp hAdd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 1 m]
    exact step m (by omega)

/-- Subsingleton variant of the finite-range homological Hurewicz connectivity criterion for a
$1$-connected topological space $X$ and $1 \le n$. -/
theorem isNConnected_iff_forall_subsingleton_singularHomology {X : Type} [TopologicalSpace X]
    (hX : IsNConnected 1 X) {n : ℕ} (hn : 1 ≤ n) :
    IsNConnected n X ↔
      ∀ k : ℕ, 2 ≤ k → k ≤ n →
        Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) := by
  rw [isNConnected_iff_forall_isZero_singularHomology hX hn]
  simp only [ModuleCat.isZero_iff_subsingleton]

/-- **Finite-range homological Hurewicz connectivity criterion for simply connected spaces**: a
simply connected space $X$ is $n$-connected ($n \ge 1$) if and only if $H_k(X; \mathbb{Z}) = 0$
for all $2 \le k \le n$. -/
theorem isNConnected_iff_forall_isZero_singularHomology_of_simplyConnectedSpace
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] {n : ℕ} (hn : 1 ≤ n) :
    IsNConnected n X ↔
      ∀ k : ℕ, 2 ≤ k → k ≤ n →
        Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
  isNConnected_iff_forall_isZero_singularHomology
    (isNConnected_one_iff_simplyConnectedSpace.mpr inferInstance) hn

/-- Subsingleton variant of the finite-range homological Hurewicz connectivity criterion for a
simply connected space $X$ and $1 \le n$. -/
theorem isNConnected_iff_forall_subsingleton_singularHomology_of_simplyConnectedSpace
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] {n : ℕ} (hn : 1 ≤ n) :
    IsNConnected n X ↔
      ∀ k : ℕ, 2 ≤ k → k ≤ n →
        Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
  isNConnected_iff_forall_subsingleton_singularHomology
    (isNConnected_one_iff_simplyConnectedSpace.mpr inferInstance) hn

end HurewiczConnectivity

end TopologicalSpace

/-! ### Cohomological, cup-product, Betti, and Euler invariance of weak homotopy equivalences -/

namespace ContinuousMap.IsWeakHomotopyEquivalence

section Unconditional

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}

/-- **Unconditional Betti invariance of weak homotopy equivalences**: without CW hypotheses, every
weak homotopy equivalence $f \colon X \to Y$ preserves singular Betti numbers over any division
ring $k$ in every degree $j \in \mathbb{N}$. -/
theorem bettiNumber_eq (hf : f.IsWeakHomotopyEquivalence)
    (k : Type u) [DivisionRing k] (j : ℕ) :
    TauCeti.bettiNumber k X j = TauCeti.bettiNumber k Y j := by
  have : IsIso (((singularHomologyFunctor (ModuleCat.{u} k) j).obj (ModuleCat.of k k)).map
      (TopCat.ofHom f)) :=
    hf.isIso_singularHomologyMap (ModuleCat.of k k) j
  rw [TauCeti.bettiNumber_def, TauCeti.bettiNumber_def]
  exact (asIso (((singularHomologyFunctor (ModuleCat.{u} k) j).obj (ModuleCat.of k k)).map
    (TopCat.ofHom f))).toLinearEquiv.finrank_eq

/-- **Unconditional field-cohomology invariance of weak homotopy equivalences**: without CW
hypotheses, for every field $k$ and every degree $n \in \mathbb{N}$, the singular cohomology
pullback $f^* \colon H^n(Y; k) \to H^n(X; k)$ along a weak homotopy equivalence $f \colon X \to Y$
is a $k$-linear equivalence, obtained by transporting the transpose of the homology isomorphism
along Kronecker universal-coefficient duality. -/
def singularCohomologyFieldEquiv (hf : f.IsWeakHomotopyEquivalence)
    (k : Type u) [Field k] (n : ℕ) :
    (TopCat.of Y).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n ≃ₗ[k]
      (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n := by
  have : IsIso (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
      (TopCat.ofHom f)) :=
    hf.isIso_singularHomologyMap (ModuleCat.of k k) n
  let eH := (asIso (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
    (TopCat.ofHom f))).toLinearEquiv
  refine LinearEquiv.ofLinearMap
    (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom f) n).hom
    (((TopCat.of Y).singularCohomologyDualEquiv n).symm.toLinearMap ∘ₗ
      Module.Dual.transpose eH.symm.toLinearMap ∘ₗ
      ((TopCat.of X).singularCohomologyDualEquiv n).toLinearMap)
    ?_ ?_
  · ext β
    apply ((TopCat.of X).singularCohomologyDualEquiv n).injective
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe]
    change (TopCat.of X).singularCohomologyDualEquiv n
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k k) (TopCat.ofHom f) n _) = _
    rw [TopCat.singularCohomologyDualEquiv_singularCohomologyMap, LinearEquiv.apply_symm_apply]
    ext x
    have hx : eH.symm ((((singularHomologyFunctor (ModuleCat.{u} k) n).obj
        (ModuleCat.of k k)).map (TopCat.ofHom f)).hom x) = x :=
      eH.symm_apply_apply x
    simp only [Module.Dual.transpose_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hx]
  · ext α
    apply ((TopCat.of Y).singularCohomologyDualEquiv n).injective
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    ext y
    change (Module.Dual.transpose eH.symm.toLinearMap
      ((TopCat.of X).singularCohomologyDualEquiv n
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k k) (TopCat.ofHom f) n α))) y =
      ((TopCat.of Y).singularCohomologyDualEquiv n α) y
    rw [TopCat.singularCohomologyDualEquiv_singularCohomologyMap]
    have hy : (((singularHomologyFunctor (ModuleCat.{u} k) n).obj
        (ModuleCat.of k k)).map (TopCat.ofHom f)).hom (eH.symm y) = y :=
      eH.apply_symm_apply y
    simp only [Module.Dual.transpose_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hy]

/-- Definitional characterization of the forward linear map of
`ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyFieldEquiv`. -/
theorem singularCohomologyFieldEquiv_def (hf : f.IsWeakHomotopyEquivalence)
    (k : Type u) [Field k] (n : ℕ) :
    (hf.singularCohomologyFieldEquiv k n).toLinearMap =
      (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) (TopCat.ofHom f) n).hom :=
  (rfl)

/-- Evaluating `ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyFieldEquiv` applies
the singular cohomology pullback `TopCat.singularCohomologyMap`. -/
@[simp, grind =]
theorem singularCohomologyFieldEquiv_apply (hf : f.IsWeakHomotopyEquivalence)
    (k : Type u) [Field k] (n : ℕ)
    (α : (TopCat.of Y).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    hf.singularCohomologyFieldEquiv k n α =
      TopCat.singularCohomologyMap (TopCat.ofHom f) n α :=
  (rfl)

end Unconditional

section CWType

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TauCeti.CWType X] [TauCeti.CWType Y] {f : C(X, Y)}

/-- **Arbitrary-coefficient cohomological Whitehead invariance on CW-type spaces**: for a weak
homotopy equivalence $f \colon X \to Y$ between spaces of CW type, every $k$-linear abelian
category $\mathcal{C}$ with coproducts, every pair of objects $R, M \in \mathcal{C}$, and every
degree $n \in \mathbb{N}$, the singular cohomology pullback
$f^* \colon H^n(Y; R, M) \to H^n(X; R, M)$ is an isomorphism in `ModuleCat k`. -/
theorem isIso_singularCohomologyMap_of_cwType (hf : f.IsWeakHomotopyEquivalence)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom f) n) := by
  rw [← hf.homotopyEquiv_toFun]
  exact hf.homotopyEquiv.isIso_singularCohomologyMap R k M n

/-- Bundled $k$-linear equivalence $H^n(Y; R, M) \simeq_k H^n(X; R, M)$ induced on singular
cohomology by a weak homotopy equivalence $f \colon X \to Y$ between spaces of CW type, with
explicit inverse induced by the Whitehead homotopy inverse `hf.homotopyEquiv.invFun`. -/
def singularCohomologyLinearEquiv (hf : f.IsWeakHomotopyEquivalence)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    (TopCat.of Y).singularCohomology R k M n ≃ₗ[k]
      (TopCat.of X).singularCohomology R k M n := by
  have hcomp₁ : TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom hf.homotopyEquiv.invFun) n ≫
      TopCat.singularCohomologyMap (TopCat.ofHom f) n = 𝟙 _ := by
    have heq : TopCat.ofHom f ≫ TopCat.ofHom hf.homotopyEquiv.invFun =
        TopCat.ofHom hf.homotopyEquiv.toFun ≫ TopCat.ofHom hf.homotopyEquiv.invFun :=
      congrArg (· ≫ TopCat.ofHom hf.homotopyEquiv.invFun)
        (congrArg TopCat.ofHom hf.homotopyEquiv_toFun.symm)
    have hH : TopCat.Homotopy
        (TopCat.ofHom hf.homotopyEquiv.toFun ≫ TopCat.ofHom hf.homotopyEquiv.invFun)
        (𝟙 (TopCat.of X)) :=
      hf.homotopyEquiv.left_inv.some
    rw [← TopCat.singularCohomologyMap_comp, heq,
      hH.congr_singularCohomologyMap R k M n, TopCat.singularCohomologyMap_id]
  have hcomp₂ : TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom f) n ≫
      TopCat.singularCohomologyMap (TopCat.ofHom hf.homotopyEquiv.invFun) n = 𝟙 _ := by
    have heq : TopCat.ofHom hf.homotopyEquiv.invFun ≫ TopCat.ofHom f =
        TopCat.ofHom hf.homotopyEquiv.invFun ≫ TopCat.ofHom hf.homotopyEquiv.toFun :=
      congrArg (TopCat.ofHom hf.homotopyEquiv.invFun ≫ ·)
        (congrArg TopCat.ofHom hf.homotopyEquiv_toFun.symm)
    have hH' : TopCat.Homotopy
        (TopCat.ofHom hf.homotopyEquiv.invFun ≫ TopCat.ofHom hf.homotopyEquiv.toFun)
        (𝟙 (TopCat.of Y)) :=
      hf.homotopyEquiv.right_inv.some
    rw [← TopCat.singularCohomologyMap_comp, heq,
      hH'.congr_singularCohomologyMap R k M n, TopCat.singularCohomologyMap_id]
  exact
    { toLinearMap :=
        (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom f) n).hom
      invFun := (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopCat.ofHom hf.homotopyEquiv.invFun) n).hom
      left_inv := fun α ↦ ConcreteCategory.congr_hom hcomp₂ α
      right_inv := fun β ↦ ConcreteCategory.congr_hom hcomp₁ β }

/-- Definitional characterization of the forward linear map of
`ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyLinearEquiv`. -/
theorem singularCohomologyLinearEquiv_def (hf : f.IsWeakHomotopyEquivalence)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    (hf.singularCohomologyLinearEquiv R k M n).toLinearMap =
      (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom f) n).hom :=
  (rfl)

/-- Evaluating `ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyLinearEquiv` applies
the singular cohomology pullback `TopCat.singularCohomologyMap`. -/
@[simp, grind =]
theorem singularCohomologyLinearEquiv_apply (hf : f.IsWeakHomotopyEquivalence)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ)
    (α : (TopCat.of Y).singularCohomology R k M n) :
    hf.singularCohomologyLinearEquiv R k M n α =
      TopCat.singularCohomologyMap (TopCat.ofHom f) n α :=
  (rfl)

/-- Evaluating the inverse of
`ContinuousMap.IsWeakHomotopyEquivalence.singularCohomologyLinearEquiv`
applies the singular cohomology pullback along the Whitehead homotopy inverse
`hf.homotopyEquiv.invFun`. -/
@[simp, grind =]
theorem singularCohomologyLinearEquiv_symm_apply (hf : f.IsWeakHomotopyEquivalence)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ)
    (β : (TopCat.of X).singularCohomology R k M n) :
    (hf.singularCohomologyLinearEquiv R k M n).symm β =
      TopCat.singularCohomologyMap (TopCat.ofHom hf.homotopyEquiv.invFun) n β :=
  (rfl)

/-- **Cup-product compatibility of Whitehead cohomological equivalences**: for a weak homotopy
equivalence $f \colon X \to Y$ between spaces of CW type, the degreewise $k$-linear cohomology
equivalences `hf.singularCohomologyLinearEquiv` intertwine singular Alexander–Whitney cup products:
$f^*(\alpha \smile \beta) = f^*(\alpha) \smile f^*(\beta)$. -/
theorem singularCohomologyLinearEquiv_singularCup (hf : f.IsWeakHomotopyEquivalence)
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    [MonoidalCategory C] [MonoidalPreadditive C]
    (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]
    {R S T M N P : C} (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P)
    (p q n : ℕ) (h : p + q = n)
    (α : (TopCat.of Y).singularCohomology R k M p)
    (β : (TopCat.of Y).singularCohomology S k N q) :
    hf.singularCohomologyLinearEquiv T k P n ((TopCat.of Y).singularCup k u μ p q n h α β) =
      (TopCat.of X).singularCup k u μ p q n h
        (hf.singularCohomologyLinearEquiv R k M p α)
        (hf.singularCohomologyLinearEquiv S k N q β) :=
  (TopCat.singularCup_naturality (TopCat.ofHom f) k u μ p q n h α β).symm

end CWType

/-- **Euler characteristic invariance of weak homotopy equivalences on finite-CW-type spaces**:
a weak homotopy equivalence between spaces of finite CW type preserves topological Euler
characteristics. -/
theorem eulerChar_eq {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    [TauCeti.FiniteCWType X] [TauCeti.FiniteCWType Y] {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) :
    TauCeti.eulerChar X = TauCeti.eulerChar Y :=
  hf.homotopyEquiv.eulerChar_eq

end ContinuousMap.IsWeakHomotopyEquivalence

/-! ### Euclidean spaces, higher spheres, and disconnected zero-sphere witnesses -/

namespace TopologicalSpace

/-- Every finite-dimensional Euclidean space $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) is
$n$-connected for all $n \in \mathbb{N}$. -/
theorem isNConnected_euclideanSpace (n d : ℕ) :
    IsNConnected n (EuclideanSpace ℝ (Fin d)) :=
  isNConnected_of_topologicalVectorSpace n (EuclideanSpace ℝ (Fin d))

/-- For every $n \in \mathbb{N}$, the unit $(n + 1)$-sphere
$S^{n+1} \subseteq \mathbb{R}^{n+2}$ is $n$-connected. -/
theorem isNConnected_sphere (n : ℕ) :
    IsNConnected n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) := by
  have hne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin (n + 2)))
      (x := 0).mpr zero_le_one).coe_sort
  refine ⟨hne, fun k hk x₀ ↦ ?_⟩
  exact TauCeti.subsingleton_homotopyGroup_sphere_of_lt (n := n + 1)
    (by simp) (by simpa only [Nat.card_fin] using Nat.lt_succ_of_le hk) x₀

/-- Sharpness of sphere connectivity: for every $n \in \mathbb{N}$, the unit $(n + 1)$-sphere
$S^{n+1} \subseteq \mathbb{R}^{n+2}$ is *not* $(n + 1)$-connected, because its top integral
singular homology $H_{n+1}(S^{n+1}; \mathbb{Z}) \cong \mathbb{Z}$ is nonzero. -/
theorem not_isNConnected_succ_sphere (n : ℕ) :
    ¬ IsNConnected (n + 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) := by
  intro h
  have hZero := h.isZero_singularHomology ℤ (Nat.le_add_left 1 n) le_rfl
  let eTop : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) ≅
      ModuleCat.of ℤ ℤ :=
    ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) n).app
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))).symm ≪≫
      TauCeti.reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ)
        (EuclideanSpace.basisFun (Fin (n + 2)) ℝ)
  have hZ : Limits.IsZero (ModuleCat.of ℤ ℤ) := hZero.of_iso eTop.symm
  have : Subsingleton (ModuleCat.of ℤ ℤ) := ModuleCat.isZero_iff_subsingleton.mp hZ
  exact not_subsingleton ℤ this

/-- The positive unit vector $+e_0$ in the unit $0$-sphere
$S^0 \subseteq \mathbb{R}^1$ (`Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`). -/
def sphereZeroPos : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Definitional unfolding of `TopologicalSpace.sphereZeroPos`. -/
theorem sphereZeroPos_def :
    sphereZeroPos = ⟨EuclideanSpace.single 0 1, by simp⟩ :=
  (rfl)

/-- Coercion of `TopologicalSpace.sphereZeroPos` to `EuclideanSpace ℝ (Fin 1)`. -/
@[simp, grind =]
theorem coe_sphereZeroPos :
    (sphereZeroPos : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 1 :=
  (rfl)

/-- The unit $0$-sphere $S^0 \subseteq \mathbb{R}^1$ is *not* $0$-connected, since $+e_0$ and
$-e_0$ lie in distinct path components. -/
theorem not_isNConnected_zero_sphere_zero :
    ¬ IsNConnected 0 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  intro h
  have hpc : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    isNConnected_zero_iff_pathConnectedSpace.mp h
  have hsub : Subsingleton (ZerothHomotopy (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) :=
    (pathConnectedSpace_iff_zerothHomotopy.mp hpc).2
  exact TauCeti.zerothHomotopy_mk_neg_ne (by simp) sphereZeroPos (hsub.elim _ _)

end TopologicalSpace

namespace ContinuousMap

/-- Every continuous map between finite-dimensional Euclidean spaces
$\mathbb{R}^d \to \mathbb{R}^{d'}$ is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_of_euclideanSpace {d d' : ℕ}
    (f : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d'))) :
    f.IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_of_contractibleSpace f

/-- The constant zero continuous map $\mathbb{R} \to \mathbb{R}^2$ between nontrivial spaces of
distinct positive dimensions is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_const_real_euclideanSpace_two :
    (ContinuousMap.const ℝ (0 : EuclideanSpace ℝ (Fin 2))).IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_of_contractibleSpace _

/-- The constant continuous map $\mathbb{R} \to S^0$ at $+e_0$ is *not* a weak homotopy
equivalence, because $\mathbb{R}$ is $0$-connected whereas $S^0$ is not $0$-connected. -/
theorem not_isWeakHomotopyEquivalence_const_real_sphereZeroPos :
    ¬ (ContinuousMap.const ℝ TopologicalSpace.sphereZeroPos).IsWeakHomotopyEquivalence := by
  intro hf
  have hR : TopologicalSpace.IsNConnected 0 ℝ :=
    TopologicalSpace.isNConnected_of_topologicalVectorSpace 0 ℝ
  exact TopologicalSpace.not_isNConnected_zero_sphere_zero
    (hf.isNConnected_space_iff.mp hR)

end ContinuousMap

end
