module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Homotopy.HSpaces
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import TauCeti.Topology.WedgeSum

import TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum

/-!
# Whitehead Products and Vanishing on H-Spaces

For $p, q \in \mathbb{N}$ and a pointed topological space $(X, x_0)$, two generalized loops
$f \in \Omega^{\mathrm{Fin}\,p}(X, x_0)$ and $g \in \Omega^{\mathrm{Fin}\,q}(X, x_0)$ determine
the *Whitehead boundary map* on the product-cube boundary
$\partial(I^p \times I^q) = (\partial I^p \times I^q) \cup (I^p \times \partial I^q)$ sending
$(s, t) \mapsto g(t)$ for $s \in \partial I^p$ and $(s, t) \mapsto f(s)$ for $t \in \partial I^q$.
For positive degrees $p + 1, q + 1 \ge 1$, pulling back along a pointed homeomorphism
$S^{p+q+1} \simeq_t \partial(I^{p+1} \times I^{q+1})$ mapping the north pole to $(0, 0)$ yields a
pointed map $(S^{p+q+1}, e_{\mathrm{last}}) \to (X, x_0)$, hence a generalized loop in
$\Omega^{\mathrm{Fin}(p+q+1)}(X, x_0)$ whose homotopy class defines the graded Whitehead product
$[\,\cdot, \cdot\,] : \pi_{p+1}(X, x_0) \times \pi_{q+1}(X, x_0) \to \pi_{p+q+1}(X, x_0)$
(Whitehead 1941; Hatcher, Section 4.1).

When $X$ carries an H-space structure (`HSpace X`), the product map
$(s, t) \mapsto f(s) \wedge g(t)$ on the contractible cube $I^p \times I^q$ restricts on
$\partial(I^p \times I^q)$ to a map homotopic to the Whitehead boundary map via the left and right
homotopy-unit homotopies `HSpace.eHmul` and `HSpace.hmulE` (which both fix `HSpace.e` on the
overlap $\partial I^p \times \partial I^q$). Consequently every Whitehead product vanishes at the
unit `HSpace.e`, and by basepoint transport every Whitehead product vanishes at every basepoint of
a path-connected H-space.

Using a radial cone quotient $I \times \partial I^n \twoheadrightarrow I^n$, vanishing of a
Whitehead product $[\alpha, \beta] = 1$ in any positive degrees $(p + 1, q + 1)$ is equivalent
both to pointed null-homotopy of the Whitehead boundary map $w(f, g)$ and to continuous extension
of $w(f, g)$ across the full product cube $I^{p+1} \times I^{q+1}$. In degree $(1, 1)$ (i.e.
$p = q = 0$), extending $w(f, g)$ across $I \times I$ yields $a b = b a$ in $\pi_1(X, x_0)$.
Applying this to the figure-eight $S^1 \vee S^1$ (whose fundamental group is the non-abelian free
group $F_2$) yields a nontrivial non-vanishing Whitehead product and obstructs any H-space
structure on $S^1 \vee S^1$, contrasting with the vanishing of all Whitehead products on $S^1$.

## Main declarations

* `TauCeti.cubeProdBoundary`, `TauCeti.mem_cubeProdBoundary_iff`,
  `TauCeti.isClosed_cubeProdBoundary`, `TauCeti.zero_mem_cubeProdBoundary`: the product-cube
  boundary $\partial(I^p \times I^q) = (\partial I^p \times I^q) \cup (I^p \times \partial I^q)$.
* `TauCeti.cubeProdHomeomorphCube`, `TauCeti.cubeProdBoundaryHomeomorphCubeBoundary`,
  `TauCeti.sphereHomeomorphCubeBoundary`, `TauCeti.sphereHomeomorphCubeProdBoundary`: pointed
  homeomorphism $S^{p+q+1} \simeq_t \partial(I^{p+1} \times I^{q+1})$ sending
  `sphereNorthPole (p + q + 1)` to `(0, 0)`.
* `GenLoop.whiteheadBoundaryMap`, `GenLoop.whiteheadLoop`, `HomotopyGroup.whiteheadProduct`:
  Whitehead boundary map, Whitehead generalized loop, and graded Whitehead product
  $\pi_{p+1}(X, x_0) \times \pi_{q+1}(X, x_0) \to \pi_{p+q+1}(X, x_0)$.
* `GenLoop.homotopic_const_of_extends_cubeProd`,
  `GenLoop.exists_extends_cubeProd_of_nullhomotopic`: cube extension and null-homotopy on
  $\partial(I^p \times I^q)$.
* `HomotopyGroup.whiteheadProduct_eq_one_iff_nullhomotopic`,
  `HomotopyGroup.whiteheadProduct_eq_one_iff_homotopicRel`,
  `HomotopyGroup.whiteheadProduct_eq_one_iff_extends_cubeProd`,
  `HomotopyGroup.map_whiteheadProduct`, `HomotopyGroup.whiteheadProduct_one_left`,
  `HomotopyGroup.whiteheadProduct_one_right`,
  `HomotopyGroup.whiteheadProduct_transport_eq_one_iff`: free/pointed null-homotopy and
  cube-extension criteria, naturality, unital vanishing, and invariance of vanishing under
  basepoint transport.
* `GenLoop.whiteheadBoundaryMap_nullhomotopic_of_hSpace`,
  `GenLoop.whiteheadBoundaryMap_homotopic_const_of_hSpace`,
  `HSpace.whiteheadProduct_eq_one_at_e`, `HSpace.whiteheadProduct_eq_one`,
  `HSpace.whiteheadBoundaryMap_nullhomotopic`: vanishing of all Whitehead products on H-spaces.
* `HomotopyGroup.mul_comm_of_whiteheadProduct_eq_one`: degree-$(1, 1)$ commutator criterion.
* `HomotopyGroup.whiteheadProduct_circle_eq_one`,
  `TauCeti.exists_whiteheadProduct_wedgeSum_circle_fin_two_ne_one`: positive vanishing witness on
  `Circle` and `[Nontrivial]` non-vanishing Whitehead product witness on `S¹ ∨ S¹`.
-/

public section

noncomputable section

open Metric Set Topology Topology.Homotopy
open scoped unitInterval HSpaces

/-! ### Product-cube boundaries and pointed sphere identification -/

namespace TauCeti

/-- The boundary $\partial(I^p \times I^q) = (\partial I^p \times I^q) \cup
(I^p \times \partial I^q)$ of the product of two standard unit cubes. -/
def cubeProdBoundary (p q : ℕ) : Set ((I^(Fin p)) × (I^(Fin q))) :=
  {z | z.1 ∈ Cube.boundary (Fin p) ∨ z.2 ∈ Cube.boundary (Fin q)}

/-- Defining formula for `TauCeti.cubeProdBoundary`. -/
theorem cubeProdBoundary_def (p q : ℕ) :
    cubeProdBoundary p q = {z : (I^(Fin p)) × (I^(Fin q)) |
      z.1 ∈ Cube.boundary (Fin p) ∨ z.2 ∈ Cube.boundary (Fin q)} := by
  rfl

/-- Membership characterization for the product-cube boundary `cubeProdBoundary p q`. -/
@[simp, grind =]
theorem mem_cubeProdBoundary_iff {p q : ℕ} {z : (I^(Fin p)) × (I^(Fin q))} :
    z ∈ cubeProdBoundary p q ↔ z.1 ∈ Cube.boundary (Fin p) ∨ z.2 ∈ Cube.boundary (Fin q) := by
  rfl

/-- The product-cube boundary `cubeProdBoundary p q` is closed in `(I^(Fin p)) × (I^(Fin q))`. -/
theorem isClosed_cubeProdBoundary (p q : ℕ) : IsClosed (cubeProdBoundary p q) :=
  (Cube.isClosed_boundary.preimage continuous_fst).union
    (Cube.isClosed_boundary.preimage continuous_snd)

/-- The product-cube boundary `cubeProdBoundary p q` is compact. -/
instance instCompactSpaceCubeProdBoundary (p q : ℕ) : CompactSpace (cubeProdBoundary p q) :=
  isCompact_iff_compactSpace.mp (isClosed_cubeProdBoundary p q).isCompact

/-- The origin `(0, 0)` lies in `cubeProdBoundary p q` whenever `p ≠ 0`. -/
theorem zero_mem_cubeProdBoundary (p q : ℕ) [NeZero p] :
    ((0 : I^(Fin p)), (0 : I^(Fin q))) ∈ cubeProdBoundary p q :=
  Or.inl zero_mem_cubeBoundary

/-- Canonical homeomorphism `(I^(Fin p)) × (I^(Fin q)) ≃ₜ I^(Fin (p + q))`. -/
def cubeProdHomeomorphCube (p q : ℕ) : ((I^(Fin p)) × (I^(Fin q))) ≃ₜ I^(Fin (p + q)) where
  toFun z i := Sum.elim z.1 z.2 (finSumFinEquiv.symm i)
  invFun y := (fun i ↦ y (finSumFinEquiv (Sum.inl i)), fun j ↦ y (finSumFinEquiv (Sum.inr j)))
  left_inv z := by
    ext i <;> simp
  right_inv y := by
    ext i
    dsimp only
    have hi : finSumFinEquiv (finSumFinEquiv.symm i) = i := finSumFinEquiv.apply_symm_apply i
    cases h : finSumFinEquiv.symm i with
    | inl a => rw [h] at hi; exact congrArg (fun k ↦ (y k : ℝ)) hi
    | inr b => rw [h] at hi; exact congrArg (fun k ↦ (y k : ℝ)) hi
  continuous_toFun := continuous_pi fun i ↦ by
    cases finSumFinEquiv.symm i with
    | inl a => exact (continuous_apply a).comp continuous_fst
    | inr b => exact (continuous_apply b).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun i ↦ continuous_apply (finSumFinEquiv (Sum.inl i))).prodMk
      (continuous_pi fun j ↦ continuous_apply (finSumFinEquiv (Sum.inr j)))

/-- `cubeProdHomeomorphCube p q` maps `cubeProdBoundary p q` onto `Cube.boundary (Fin (p + q))`. -/
theorem cubeProdHomeomorphCube_mem_boundary_iff {p q : ℕ} (z : (I^(Fin p)) × (I^(Fin q))) :
    cubeProdHomeomorphCube p q z ∈ Cube.boundary (Fin (p + q)) ↔ z ∈ cubeProdBoundary p q := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j with
    | inl a => exact Or.inl ⟨a, by simpa [cubeProdHomeomorphCube] using hi⟩
    | inr b => exact Or.inr ⟨b, by simpa [cubeProdHomeomorphCube] using hi⟩
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · exact ⟨finSumFinEquiv (Sum.inl a), by simpa [cubeProdHomeomorphCube] using ha⟩
    · exact ⟨finSumFinEquiv (Sum.inr b), by simpa [cubeProdHomeomorphCube] using hb⟩

/-- Homeomorphism between the product-cube boundary `cubeProdBoundary p q` and
`Cube.boundary (Fin (p + q))`. -/
def cubeProdBoundaryHomeomorphCubeBoundary (p q : ℕ) :
    cubeProdBoundary p q ≃ₜ Cube.boundary (Fin (p + q)) :=
  (cubeProdHomeomorphCube p q).subtype fun z ↦ (cubeProdHomeomorphCube_mem_boundary_iff z).symm

/-- Homeomorphism between the Euclidean unit sphere `S^{n-1} ⊆ ℝⁿ` and `Cube.boundary (Fin n)`,
obtained by restricting `TauCeti.diskHomeomorphCube`. -/
def sphereHomeomorphCubeBoundary (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ Cube.boundary (Fin n) where
  toFun s :=
    ⟨diskHomeomorphCube.{0} n (TopCat.diskBoundaryInclusion.{0} n (ULift.up s)),
      (diskHomeomorphCube_mem_boundary_iff _).2 ⟨ULift.up s, rfl⟩⟩
  invFun y :=
    ⟨(((diskHomeomorphCube.{0} n).symm y.1 :
        ULift.{0} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
          EuclideanSpace ℝ (Fin n)),
      mem_sphere_zero_iff_norm.2 ((norm_down_diskHomeomorphCube_symm_eq_one_iff y.1).2 y.2)⟩
  left_inv s := by
    apply Subtype.ext
    have h := (diskHomeomorphCube.{0} n).symm_apply_apply
      (TopCat.diskBoundaryInclusion.{0} n (ULift.up s))
    have h1 := congrArg (fun d : TopCat.disk.{0} n ↦
      ((d : ULift.{0} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n))) h
    exact h1.trans (TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down.{0} n (ULift.up.{0} s))
  right_inv y := by
    apply Subtype.ext
    have hEq : TopCat.diskBoundaryInclusion.{0} n
        (ULift.up.{0} ⟨(((diskHomeomorphCube.{0} n).symm y.1 :
          ULift.{0} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
            EuclideanSpace ℝ (Fin n)),
          mem_sphere_zero_iff_norm.2 ((norm_down_diskHomeomorphCube_symm_eq_one_iff y.1).2 y.2)⟩) =
        (diskHomeomorphCube.{0} n).symm y.1 := by
      apply ULift.ext
      apply Subtype.ext
      exact TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down.{0} n _
    change diskHomeomorphCube.{0} n (TopCat.diskBoundaryInclusion.{0} n _) = y.1
    rw [hEq, (diskHomeomorphCube.{0} n).apply_symm_apply]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (diskHomeomorphCube.{0} n).continuous.comp
      ((TopCat.diskBoundaryInclusion.{0} n).hom.continuous.comp continuous_uliftUp)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.comp (continuous_uliftDown.comp
      ((diskHomeomorphCube.{0} n).symm.continuous.comp continuous_subtype_val))

/-- Orthogonal reflection on `EuclideanSpace ℝ (Fin n)` restricted to the unit sphere, mapping any
unit vector `v` to any unit vector `w`. -/
private def sphereReflect {n : ℕ}
    (v w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  let R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Submodule.reflection (ℝ ∙ ((v : EuclideanSpace ℝ (Fin n)) - (w : EuclideanSpace ℝ (Fin n))))ᗮ
  R.toHomeomorph.subtype fun x ↦ by simp

private theorem sphereReflect_apply_fst {n : ℕ}
    (v w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereReflect v w v = w := by
  apply Subtype.ext
  have hnorm : ‖(v : EuclideanSpace ℝ (Fin n))‖ = ‖(w : EuclideanSpace ℝ (Fin n))‖ := by
    rw [mem_sphere_zero_iff_norm.1 v.2, mem_sphere_zero_iff_norm.1 w.2]
  exact Submodule.reflection_sub hnorm

private def sphereHomeomorphCubeProdBoundaryAux (p q : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin ((p + q + 1) + 1))) 1 ≃ₜ
      cubeProdBoundary (p + 1) (q + 1) :=
  let hdim : (p + q + 1) + 1 = (p + 1) + (q + 1) := by omega
  let eSph : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((p + q + 1) + 1))) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin ((p + 1) + (q + 1)))) 1 :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim)).toHomeomorph.subtype fun x ↦ by simp
  (eSph.trans (sphereHomeomorphCubeBoundary ((p + 1) + (q + 1)))).trans
    (cubeProdBoundaryHomeomorphCubeBoundary (p + 1) (q + 1)).symm

/-- Pointed homeomorphism $S^{p+q+1} \simeq_t \partial(I^{p+1} \times I^{q+1})$ sending
`TauCeti.sphereNorthPole (p + q + 1)` to `((0, 0) : cubeProdBoundary (p + 1) (q + 1))`. -/
def sphereHomeomorphCubeProdBoundary (p q : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin ((p + q + 1) + 1))) 1 ≃ₜ
      cubeProdBoundary (p + 1) (q + 1) :=
  let aux := sphereHomeomorphCubeProdBoundaryAux p q
  (sphereReflect (sphereNorthPole (p + q + 1))
    (aux.symm ⟨(0, 0), zero_mem_cubeProdBoundary (p + 1) (q + 1)⟩)).trans aux

/-- `sphereHomeomorphCubeProdBoundary p q` maps the north pole to `(0, 0)`. -/
@[simp, grind =]
theorem sphereHomeomorphCubeProdBoundary_northPole (p q : ℕ) :
    sphereHomeomorphCubeProdBoundary p q (sphereNorthPole (p + q + 1)) =
      ⟨(0, 0), zero_mem_cubeProdBoundary (p + 1) (q + 1)⟩ := by
  dsimp only [sphereHomeomorphCubeProdBoundary, Homeomorph.trans_apply]
  rw [sphereReflect_apply_fst, Homeomorph.apply_symm_apply]

/-- Glue two continuous maps on `P × cubeProdBoundary p q` defined on `∂I^p × I^q` and
`I^p × ∂I^q` respectively, given agreement on `∂I^p × ∂I^q`. -/
private def cubeProdBoundaryPiecewise {p q : ℕ} {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] (L R : C(P × cubeProdBoundary p q, X))
    (hLR : ∀ w : P × cubeProdBoundary p q,
      w.2.1.1 ∈ Cube.boundary (Fin p) → w.2.1.2 ∈ Cube.boundary (Fin q) → L w = R w) :
    C(P × cubeProdBoundary p q, X) where
  toFun w := by
    classical
    exact if w.2.1.1 ∈ Cube.boundary (Fin p) then L w else R w
  continuous_toFun := by
    classical
    let A : Set (P × cubeProdBoundary p q) := {w | w.2.1.1 ∈ Cube.boundary (Fin p)}
    let B : Set (P × cubeProdBoundary p q) := {w | w.2.1.2 ∈ Cube.boundary (Fin q)}
    have hA : IsClosed A :=
      Cube.isClosed_boundary.preimage
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    have hB : IsClosed B :=
      Cube.isClosed_boundary.preimage
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    have hCov : A ∪ B = univ := by
      ext w
      simp only [mem_union, mem_univ, iff_true, A, B, mem_ofPred_eq]
      exact w.2.2
    have hCA : ContinuousOn
        (fun w : P × cubeProdBoundary p q ↦
          if w.2.1.1 ∈ Cube.boundary (Fin p) then L w else R w) A := by
      refine ContinuousOn.congr (f := L) L.continuous.continuousOn fun w hw ↦ ?_
      exact ite_eq_left_of_eq_true _ _ (eq_true hw)
    have hCB : ContinuousOn
        (fun w : P × cubeProdBoundary p q ↦
          if w.2.1.1 ∈ Cube.boundary (Fin p) then L w else R w) B := by
      refine ContinuousOn.congr (f := R) R.continuous.continuousOn fun w hw ↦ ?_
      by_cases h1 : w.2.1.1 ∈ Cube.boundary (Fin p)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
        exact hLR w h1 hw
      · exact ite_eq_right_of_eq_false _ _ (eq_false h1)
    rw [← continuousOn_univ, ← hCov]
    exact hCA.union_of_isClosed hCB hA hB

private theorem cubeProdBoundaryPiecewise_of_left {p q : ℕ} {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] {L R : C(P × cubeProdBoundary p q, X)}
    {hLR : ∀ w : P × cubeProdBoundary p q,
      w.2.1.1 ∈ Cube.boundary (Fin p) → w.2.1.2 ∈ Cube.boundary (Fin q) → L w = R w}
    {w : P × cubeProdBoundary p q} (hw : w.2.1.1 ∈ Cube.boundary (Fin p)) :
    cubeProdBoundaryPiecewise L R hLR w = L w := by
  classical
  change (if w.2.1.1 ∈ Cube.boundary (Fin p) then L w else R w) = L w
  exact ite_eq_left_of_eq_true _ _ (eq_true hw)

private theorem cubeProdBoundaryPiecewise_of_right {p q : ℕ} {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] {L R : C(P × cubeProdBoundary p q, X)}
    {hLR : ∀ w : P × cubeProdBoundary p q,
      w.2.1.1 ∈ Cube.boundary (Fin p) → w.2.1.2 ∈ Cube.boundary (Fin q) → L w = R w}
    {w : P × cubeProdBoundary p q} (hw : w.2.1.2 ∈ Cube.boundary (Fin q)) :
    cubeProdBoundaryPiecewise L R hLR w = R w := by
  classical
  change (if w.2.1.1 ∈ Cube.boundary (Fin p) then L w else R w) = R w
  by_cases h1 : w.2.1.1 ∈ Cube.boundary (Fin p)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    exact hLR w h1 hw
  · exact ite_eq_right_of_eq_false _ _ (eq_false h1)

end TauCeti

/-! ### Whitehead boundary map and generalized loop -/

namespace GenLoop

open TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- The Whitehead boundary map $\partial(I^p \times I^q) \to X$ associated to two generalized loops
$f \in \Omega^{\mathrm{Fin}\,p}(X, x_0)$ and $g \in \Omega^{\mathrm{Fin}\,q}(X, x_0)$, equal to
$g(t)$ on $\partial I^p \times I^q$ and $f(s)$ on $I^p \times \partial I^q$. -/
def whiteheadBoundaryMap {p q : ℕ} (f : Ω^ (Fin p) X x₀) (g : Ω^ (Fin q) X x₀) :
    C(cubeProdBoundary p q, X) :=
  (cubeProdBoundaryPiecewise (P := Unit)
    (g.1.comp ⟨fun w ↦ w.2.1.2, continuous_snd.comp (continuous_subtype_val.comp continuous_snd)⟩)
    (f.1.comp ⟨fun w ↦ w.2.1.1, continuous_fst.comp (continuous_subtype_val.comp continuous_snd)⟩)
    fun _ h1 h2 ↦ (g.2 _ h2).trans (f.2 _ h1).symm).comp
    ⟨fun z ↦ ((), z), continuous_const.prodMk continuous_id⟩

/-- On `∂I^p × I^q`, `GenLoop.whiteheadBoundaryMap f g` evaluates to `g`. -/
@[simp, grind =]
theorem whiteheadBoundaryMap_of_left {p q : ℕ} (f : Ω^ (Fin p) X x₀) (g : Ω^ (Fin q) X x₀)
    {z : cubeProdBoundary p q} (hz : z.1.1 ∈ Cube.boundary (Fin p)) :
    whiteheadBoundaryMap f g z = g z.1.2 := by
  dsimp only [whiteheadBoundaryMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  exact cubeProdBoundaryPiecewise_of_left (w := ((), z)) hz

/-- On `I^p × ∂I^q`, `GenLoop.whiteheadBoundaryMap f g` evaluates to `f`. -/
@[simp, grind =]
theorem whiteheadBoundaryMap_of_right {p q : ℕ} (f : Ω^ (Fin p) X x₀) (g : Ω^ (Fin q) X x₀)
    {z : cubeProdBoundary p q} (hz : z.1.2 ∈ Cube.boundary (Fin q)) :
    whiteheadBoundaryMap f g z = f z.1.1 := by
  dsimp only [whiteheadBoundaryMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  exact cubeProdBoundaryPiecewise_of_right (w := ((), z)) hz

/-- At `(0, 0)`, `GenLoop.whiteheadBoundaryMap f g` takes the basepoint value `x₀`. -/
@[simp, grind =]
theorem whiteheadBoundaryMap_zero {p q : ℕ} [NeZero p] [NeZero q]
    (f : Ω^ (Fin p) X x₀) (g : Ω^ (Fin q) X x₀) :
    whiteheadBoundaryMap f g ⟨(0, 0), zero_mem_cubeProdBoundary p q⟩ = x₀ := by
  rw [whiteheadBoundaryMap_of_left f g zero_mem_cubeBoundary]
  exact g.2 0 zero_mem_cubeBoundary

/-- Naturality of `GenLoop.whiteheadBoundaryMap` under based continuous maps. -/
theorem whiteheadBoundaryMap_map {p q : ℕ} (φ : C(X, Y)) (hφ : φ x₀ = y₀)
    (f : Ω^ (Fin p) X x₀) (g : Ω^ (Fin q) X x₀) :
    whiteheadBoundaryMap (GenLoop.map φ hφ f) (GenLoop.map φ hφ g) =
      φ.comp (whiteheadBoundaryMap f g) := by
  ext z
  rcases z.2 with h1 | h2
  · simp [whiteheadBoundaryMap_of_left _ _ h1]
  · simp [whiteheadBoundaryMap_of_right _ _ h2]

/-- Homotopies of generalized loops along a shared basepoint path `γ` induce a free homotopy
between the corresponding Whitehead boundary maps. -/
theorem whiteheadBoundaryMap_homotopic_of_homotopyAlong {p q : ℕ} {x₁ : X} {γ : Path x₀ x₁}
    {f₁ : Ω^ (Fin p) X x₀} {f₂ : Ω^ (Fin p) X x₁}
    {g₁ : Ω^ (Fin q) X x₀} {g₂ : Ω^ (Fin q) X x₁}
    (hf : TauCeti.GenLoop.HomotopyAlong γ f₁ f₂)
    (hg : TauCeti.GenLoop.HomotopyAlong γ g₁ g₂) :
    (whiteheadBoundaryMap f₁ g₁).Homotopic (whiteheadBoundaryMap f₂ g₂) := by
  let L : C(I × cubeProdBoundary p q, X) :=
    hg.toContinuousMap.comp ⟨fun w ↦ (w.1, w.2.1.2), continuous_fst.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))⟩
  let R : C(I × cubeProdBoundary p q, X) :=
    hf.toContinuousMap.comp ⟨fun w ↦ (w.1, w.2.1.1), continuous_fst.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))⟩
  let H := cubeProdBoundaryPiecewise L R fun w h1 h2 ↦
    (hg.map_boundary w.1 _ h2).trans (hf.map_boundary w.1 _ h1).symm
  refine ⟨⟨H, fun z ↦ ?_, fun z ↦ ?_⟩⟩
  · rcases z.2 with h1 | h2
    · exact (cubeProdBoundaryPiecewise_of_left (w := (0, z)) h1).trans
        ((hg.map_zero_left z.1.2).trans (whiteheadBoundaryMap_of_left f₁ g₁ h1).symm)
    · exact (cubeProdBoundaryPiecewise_of_right (w := (0, z)) h2).trans
        ((hf.map_zero_left z.1.1).trans (whiteheadBoundaryMap_of_right f₁ g₁ h2).symm)
  · rcases z.2 with h1 | h2
    · exact (cubeProdBoundaryPiecewise_of_left (w := (1, z)) h1).trans
        ((hg.map_one_left z.1.2).trans (whiteheadBoundaryMap_of_left f₂ g₂ h1).symm)
    · exact (cubeProdBoundaryPiecewise_of_right (w := (1, z)) h2).trans
        ((hf.map_one_left z.1.1).trans (whiteheadBoundaryMap_of_right f₂ g₂ h2).symm)

/-- Relative homotopies of generalized loops induce a pointed homotopy of Whitehead boundary maps
relative to `(0, 0)`. -/
theorem whiteheadBoundaryMap_homotopicRel {p q : ℕ} [NeZero p] [NeZero q]
    {f₁ f₂ : Ω^ (Fin p) X x₀} {g₁ g₂ : Ω^ (Fin q) X x₀}
    (hf : GenLoop.Homotopic f₁ f₂) (hg : GenLoop.Homotopic g₁ g₂) :
    (whiteheadBoundaryMap f₁ g₁).HomotopicRel (whiteheadBoundaryMap f₂ g₂)
      {⟨(0, 0), zero_mem_cubeProdBoundary p q⟩} := by
  rcases hf with ⟨Hf⟩
  rcases hg with ⟨Hg⟩
  let L : C(I × cubeProdBoundary p q, X) :=
    Hg.toContinuousMap.comp ⟨fun w ↦ (w.1, w.2.1.2), continuous_fst.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))⟩
  let R : C(I × cubeProdBoundary p q, X) :=
    Hf.toContinuousMap.comp ⟨fun w ↦ (w.1, w.2.1.1), continuous_fst.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))⟩
  let H := cubeProdBoundaryPiecewise L R fun w h1 h2 ↦
    ((Hg.eq_fst w.1 h2).trans (g₁.2 _ h2)).trans ((Hf.eq_fst w.1 h1).trans (f₁.2 _ h1)).symm
  refine ⟨⟨⟨H, fun z ↦ ?_, fun z ↦ ?_⟩, fun τ z hz ↦ ?_⟩⟩
  · rcases z.2 with h1 | h2
    · exact (cubeProdBoundaryPiecewise_of_left (w := (0, z)) h1).trans
        ((Hg.map_zero_left z.1.2).trans (whiteheadBoundaryMap_of_left f₁ g₁ h1).symm)
    · exact (cubeProdBoundaryPiecewise_of_right (w := (0, z)) h2).trans
        ((Hf.map_zero_left z.1.1).trans (whiteheadBoundaryMap_of_right f₁ g₁ h2).symm)
  · rcases z.2 with h1 | h2
    · exact (cubeProdBoundaryPiecewise_of_left (w := (1, z)) h1).trans
        ((Hg.map_one_left z.1.2).trans (whiteheadBoundaryMap_of_left f₂ g₂ h1).symm)
    · exact (cubeProdBoundaryPiecewise_of_right (w := (1, z)) h2).trans
        ((Hf.map_one_left z.1.1).trans (whiteheadBoundaryMap_of_right f₂ g₂ h2).symm)
  · obtain rfl := Set.mem_singleton_iff.1 hz
    let z0 : cubeProdBoundary p q := ⟨(0, 0), zero_mem_cubeProdBoundary p q⟩
    change H (τ, z0) = whiteheadBoundaryMap f₁ g₁ z0
    dsimp only [H]
    refine (cubeProdBoundaryPiecewise_of_left (w := (τ, z0)) zero_mem_cubeBoundary).trans ?_
    exact ((Hg.eq_fst τ zero_mem_cubeBoundary).trans (g₁.2 0 zero_mem_cubeBoundary)).trans
      (whiteheadBoundaryMap_zero f₁ g₁).symm

/-- The Whitehead generalized loop in $\Omega^{\mathrm{Fin}(p+q+1)}(X, x_0)$ associated to
$f \in \Omega^{\mathrm{Fin}(p+1)}(X, x_0)$ and $g \in \Omega^{\mathrm{Fin}(q+1)}(X, x_0)$. -/
def whiteheadLoop {p q : ℕ}
    (f : Ω^ (Fin (p + 1)) X x₀) (g : Ω^ (Fin (q + 1)) X x₀) : Ω^ (Fin (p + q + 1)) X x₀ :=
  (GenLoop.sphereEquiv (p + q + 1) X x₀).symm
    ⟨(whiteheadBoundaryMap f g).comp
        ⟨sphereHomeomorphCubeProdBoundary p q, (sphereHomeomorphCubeProdBoundary p q).continuous⟩,
      by
        change whiteheadBoundaryMap f g
          (sphereHomeomorphCubeProdBoundary p q (sphereNorthPole (p + q + 1))) = x₀
        rw [sphereHomeomorphCubeProdBoundary_northPole, whiteheadBoundaryMap_zero]⟩

/-- Spherical representation of `GenLoop.whiteheadLoop f g` via
`sphereHomeomorphCubeProdBoundary`. -/
@[simp, grind =]
theorem toSphere_whiteheadLoop {p q : ℕ}
    (f : Ω^ (Fin (p + 1)) X x₀) (g : Ω^ (Fin (q + 1)) X x₀) :
    GenLoop.toSphere (whiteheadLoop f g) =
      (whiteheadBoundaryMap f g).comp
        ⟨sphereHomeomorphCubeProdBoundary p q,
          (sphereHomeomorphCubeProdBoundary p q).continuous⟩ := by
  rw [← GenLoop.coe_sphereEquiv_apply, whiteheadLoop, Equiv.apply_symm_apply]

/-- Naturality of `GenLoop.whiteheadLoop` under based continuous maps. -/
theorem map_whiteheadLoop {p q : ℕ}
    (φ : C(X, Y)) (hφ : φ x₀ = y₀)
    (f : Ω^ (Fin (p + 1)) X x₀) (g : Ω^ (Fin (q + 1)) X x₀) :
    GenLoop.map φ hφ (whiteheadLoop f g) =
      whiteheadLoop (GenLoop.map φ hφ f) (GenLoop.map φ hφ g) := by
  apply (GenLoop.sphereEquiv (p + q + 1) Y y₀).injective
  apply Subtype.ext
  rw [GenLoop.coe_sphereEquiv_apply, GenLoop.coe_sphereEquiv_apply,
    GenLoop.toSphere_map, toSphere_whiteheadLoop, toSphere_whiteheadLoop,
    whiteheadBoundaryMap_map]
  rfl

/-- Any map on `cubeProdBoundary p q` that extends continuously to `(I^(Fin p)) × (I^(Fin q))` is
homotopic to the constant map at the extension's value at `(0, 0)`. -/
theorem homotopic_const_of_extends_cubeProd {p q : ℕ}
    (u : C(cubeProdBoundary p q, X)) (F : C((I^(Fin p)) × (I^(Fin q)), X))
    (hF : ∀ z : cubeProdBoundary p q, F z.1 = u z) :
    u.Homotopic (ContinuousMap.const _ (F (0, 0))) := by
  let scale : I × ((I^(Fin p)) × (I^(Fin q))) → (I^(Fin p)) × (I^(Fin q)) := fun w ↦
    (fun i ↦ ⟨(1 - (w.1 : ℝ)) * (w.2.1 i : ℝ),
        by have := w.1.2.2; have := (w.2.1 i).2.1; nlinarith,
        by have := w.1.2.1; have := (w.2.1 i).2.1; have := (w.2.1 i).2.2; nlinarith⟩,
      fun j ↦ ⟨(1 - (w.1 : ℝ)) * (w.2.2 j : ℝ),
        by have := w.1.2.2; have := (w.2.2 j).2.1; nlinarith,
        by have := w.1.2.1; have := (w.2.2 j).2.1; have := (w.2.2 j).2.2; nlinarith⟩)
  have hScale : Continuous scale := by
    refine Continuous.prodMk (continuous_pi fun i ↦ Continuous.subtype_mk ?_ _)
      (continuous_pi fun j ↦ Continuous.subtype_mk ?_ _)
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp ((continuous_apply i).comp
          (continuous_fst.comp continuous_snd)))
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp ((continuous_apply j).comp
          (continuous_snd.comp continuous_snd)))
  refine ⟨⟨⟨fun w ↦ F (scale (w.1, w.2.1)),
      F.continuous.comp (hScale.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)))⟩, fun z ↦ ?_, fun z ↦ ?_⟩⟩
  · have h0 : scale (0, z.1) = z.1 := by
      ext i <;> simp [scale]
    exact (congrArg F h0).trans (hF z)
  · have h1 : scale (1, z.1) = (0, 0) := by
      ext i <;> simp [scale]
    exact congrArg F h1

/-- $\ell^\infty$-distance of a point in `I^(Fin n)` from the cube center `(1/2, ..., 1/2)`. -/
private def cubeRadius {n : ℕ} [NeZero n] (x : I^(Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ |(x i : ℝ) - 1 / 2|)

/-- Radial cone projection `I × ∂I^n → I^n` linearly interpolating each boundary point to the
cube center `(1/2, ..., 1/2)`. -/
private def cubeConeMap (n : ℕ) : C(I × Cube.boundary (Fin n), I^(Fin n)) where
  toFun w i :=
    ⟨(1 - (w.1 : ℝ)) * (w.2.1 i : ℝ) + (w.1 : ℝ) * (1 / 2),
      by have := w.1.2.1; have := w.1.2.2; have := (w.2.1 i).2.1; nlinarith,
      by have := w.1.2.1; have := w.1.2.2; have := (w.2.1 i).2.2; nlinarith⟩
  continuous_toFun := by
    refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_snd)))).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)

private theorem cubeConeMap_radius {n : ℕ} [NeZero n] (w : I × Cube.boundary (Fin n)) :
    cubeRadius (cubeConeMap n w) = (1 - (w.1 : ℝ)) * (1 / 2) := by
  have hτ : 0 ≤ 1 - (w.1 : ℝ) := sub_nonneg.2 w.1.2.2
  have hcoord : ∀ i : Fin n,
      |((cubeConeMap n w) i : ℝ) - 1 / 2| = (1 - (w.1 : ℝ)) * |(w.2.1 i : ℝ) - 1 / 2| := by
    intro i
    have hEq : ((cubeConeMap n w) i : ℝ) - 1 / 2 = (1 - (w.1 : ℝ)) * ((w.2.1 i : ℝ) - 1 / 2) := by
      dsimp [cubeConeMap]; ring
    rw [hEq, abs_mul, abs_of_nonneg hτ]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [hcoord i]
    have hle : |(w.2.1 i : ℝ) - 1 / 2| ≤ 1 / 2 :=
      abs_le.2 ⟨by linarith [(w.2.1 i).2.1], by linarith [(w.2.1 i).2.2]⟩
    exact mul_le_mul_of_nonneg_left hle hτ
  · rcases w.2.2 with ⟨i, hi⟩
    refine le_trans ?_ (Finset.le_sup' (fun j : Fin n ↦ |((cubeConeMap n w) j : ℝ) - 1 / 2|)
      (Finset.mem_univ i))
    rw [hcoord i]
    rcases hi with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num

private theorem cubeConeMap_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (cubeConeMap n) := by
  intro x
  set r : ℝ := cubeRadius x with hr_def
  have hcoord_le : ∀ i : Fin n, |(x i : ℝ) - 1 / 2| ≤ 1 / 2 := fun i ↦
    abs_le.2 ⟨by linarith [(x i).2.1], by linarith [(x i).2.2]⟩
  have hle_r : ∀ i : Fin n, |(x i : ℝ) - 1 / 2| ≤ r := fun i ↦
    Finset.le_sup' (fun j : Fin n ↦ |(x j : ℝ) - 1 / 2|) (Finset.mem_univ i)
  have hr_nonneg : 0 ≤ r := le_trans (abs_nonneg _) (hle_r 0)
  have hr_le : r ≤ 1 / 2 := Finset.sup'_le _ _ fun i _ ↦ hcoord_le i
  by_cases hr0 : r = 0
  · refine ⟨(1, ⟨0, zero_mem_cubeBoundary⟩), ?_⟩
    ext i
    have hi0 : |(x i : ℝ) - 1 / 2| = 0 := le_antisymm (hr0 ▸ hle_r i) (abs_nonneg _)
    dsimp [cubeConeMap]
    linarith [abs_eq_zero.1 hi0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
    have h2r_pos : 0 < 2 * r := by linarith
    let τ : I := ⟨1 - 2 * r, by linarith, by linarith⟩
    have hdiv : ∀ i : Fin n, |((x i : ℝ) - 1 / 2) / (2 * r)| ≤ 1 / 2 := fun i ↦ by
      rw [abs_div, abs_of_pos h2r_pos, div_le_iff₀ h2r_pos]
      linarith [hle_r i]
    let y : I^(Fin n) := fun i ↦ ⟨1 / 2 + ((x i : ℝ) - 1 / 2) / (2 * r),
      by linarith [(abs_le.1 (hdiv i)).1], by linarith [(abs_le.1 (hdiv i)).2]⟩
    have hy_bd : y ∈ Cube.boundary (Fin n) := by
      rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i : Fin n ↦ |(x i : ℝ) - 1 / 2|) with ⟨i₀, -, hi₀⟩
      refine ⟨i₀, ?_⟩
      have hi₀' : |(x i₀ : ℝ) - 1 / 2| = r := hi₀.symm.trans hr_def.symm
      rcases eq_or_eq_neg_of_abs_eq hi₀' with hpos | hneg
      · right
        apply Subtype.ext
        change (1 : ℝ) / 2 + ((x i₀ : ℝ) - 1 / 2) / (2 * r) = 1
        rw [hpos]; field_simp [hr_pos.ne']; ring
      · left
        apply Subtype.ext
        change (1 : ℝ) / 2 + ((x i₀ : ℝ) - 1 / 2) / (2 * r) = 0
        rw [hneg]; field_simp [hr_pos.ne']; ring
    refine ⟨(τ, ⟨y, hy_bd⟩), ?_⟩
    ext i
    dsimp [cubeConeMap, τ, y]
    field_simp [hr_pos.ne']
    ring

private theorem isQuotientMap_cubeConeMap (n : ℕ) [NeZero n] : IsQuotientMap (cubeConeMap n) := by
  have : CompactSpace (Cube.boundary (Fin n)) :=
    isCompact_iff_compactSpace.mp Cube.isClosed_boundary.isCompact
  exact (cubeConeMap n).continuous.isClosedMap.isQuotientMap (cubeConeMap n).continuous
    (cubeConeMap_surjective n)

private theorem exists_extends_cube_of_nullhomotopic {n : ℕ} [NeZero n]
    {u : C(Cube.boundary (Fin n), X)} (hu : u.Nullhomotopic) :
    ∃ F : C(I^(Fin n), X), ∀ z : Cube.boundary (Fin n), F z.1 = u z := by
  rcases hu with ⟨c, ⟨K⟩⟩
  have hFactor : ∀ w₁ w₂ : I × Cube.boundary (Fin n),
      cubeConeMap n w₁ = cubeConeMap n w₂ → K w₁ = K w₂ := by
    intro w₁ w₂ heq
    have hrad := congrArg cubeRadius heq
    rw [cubeConeMap_radius, cubeConeMap_radius] at hrad
    have hτ : w₁.1 = w₂.1 := Subtype.ext (by linarith)
    by_cases h1 : w₁.1 = 1
    · have h2 : w₂.1 = 1 := hτ.symm.trans h1
      calc K w₁ = K (1, w₁.2) := by rw [← h1]
        _ = c := K.map_one_left w₁.2
        _ = K (1, w₂.2) := (K.map_one_left w₂.2).symm
        _ = K w₂ := by rw [← h2]
    · have hne : 1 - (w₁.1 : ℝ) ≠ 0 := fun hz ↦
        h1 (Subtype.ext (show (w₁.1 : ℝ) = 1 by linarith))
      have hz : w₁.2 = w₂.2 := by
        apply Subtype.ext
        ext i
        have hi : ((cubeConeMap n w₁) i : ℝ) = ((cubeConeMap n w₂) i : ℝ) :=
          congrArg (fun p : I^(Fin n) ↦ (p i : ℝ)) heq
        dsimp [cubeConeMap] at hi
        rw [hτ] at hi hne
        exact mul_left_cancel₀ hne (by linarith)
      rw [Prod.ext hτ hz]
  let F : C(I^(Fin n), X) := (isQuotientMap_cubeConeMap n).lift K.toContinuousMap hFactor
  refine ⟨F, fun z ↦ ?_⟩
  have hq : cubeConeMap n (0, z) = z.1 := by ext i; simp [cubeConeMap]
  have hF_apply : F (cubeConeMap n (0, z)) = K (0, z) :=
    congrArg (fun φ : C(I × Cube.boundary (Fin n), X) ↦ φ (0, z))
      ((isQuotientMap_cubeConeMap n).lift_comp K.toContinuousMap hFactor)
  rw [← hq, hF_apply]
  exact K.map_zero_left z

/-- Any freely nullhomotopic continuous map on `cubeProdBoundary p q` (with `p + q > 0`) extends
continuously across the full product cube `(I^(Fin p)) × (I^(Fin q))`. -/
theorem exists_extends_cubeProd_of_nullhomotopic {p q : ℕ} [NeZero (p + q)]
    {u : C(cubeProdBoundary p q, X)} (hu : u.Nullhomotopic) :
    ∃ F : C((I^(Fin p)) × (I^(Fin q)), X), ∀ z : cubeProdBoundary p q, F z.1 = u z := by
  let eB := cubeProdBoundaryHomeomorphCubeBoundary p q
  let u' : C(Cube.boundary (Fin (p + q)), X) := u.comp ⟨eB.symm, eB.symm.continuous⟩
  have hu' : u'.Nullhomotopic := hu.comp_left ⟨eB.symm, eB.symm.continuous⟩
  rcases exists_extends_cube_of_nullhomotopic hu' with ⟨F', hF'⟩
  refine ⟨F'.comp ⟨cubeProdHomeomorphCube p q, (cubeProdHomeomorphCube p q).continuous⟩, fun z ↦ ?_⟩
  change F' (cubeProdHomeomorphCube p q z.1) = u z
  have hval : (eB z).1 = cubeProdHomeomorphCube p q z.1 := rfl
  rw [← hval, hF' (eB z)]
  exact congrArg u (eB.symm_apply_apply z)

end GenLoop

/-! ### Graded Whitehead product on homotopy groups -/

namespace HomotopyGroup

open TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- The graded Whitehead product $[\,\cdot, \cdot\,] : \pi_{p+1}(X, x_0) \times \pi_{q+1}(X, x_0)
\to \pi_{p+q+1}(X, x_0)$. -/
def whiteheadProduct (p q : ℕ) :
    π_ (p + 1) X x₀ → π_ (q + 1) X x₀ → π_ (p + q + 1) X x₀ :=
  Quotient.lift₂ (fun f g ↦ (⟦GenLoop.whiteheadLoop f g⟧ : π_ (p + q + 1) X x₀))
    fun f₁ g₁ f₂ g₂ hf hg ↦ by
      apply Quotient.sound
      change GenLoop.Homotopic (GenLoop.whiteheadLoop f₁ g₁) (GenLoop.whiteheadLoop f₂ g₂)
      rw [GenLoop.homotopic_iff_toSphere, GenLoop.toSphere_whiteheadLoop,
        GenLoop.toSphere_whiteheadLoop]
      rcases GenLoop.whiteheadBoundaryMap_homotopicRel hf hg with ⟨H⟩
      let eMap : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin ((p + q + 1) + 1))) 1,
          cubeProdBoundary (p + 1) (q + 1)) :=
        ⟨sphereHomeomorphCubeProdBoundary p q, (sphereHomeomorphCubeProdBoundary p q).continuous⟩
      refine ⟨⟨⟨H.toContinuousMap.comp ((ContinuousMap.id I).prodMap eMap),
        fun s ↦ H.map_zero_left _, fun s ↦ H.map_one_left _⟩, fun τ s hs ↦ ?_⟩⟩
      obtain rfl := Set.mem_singleton_iff.1 hs
      change H (τ, sphereHomeomorphCubeProdBoundary p q (sphereNorthPole (p + q + 1))) =
        GenLoop.whiteheadBoundaryMap f₁ g₁
          (sphereHomeomorphCubeProdBoundary p q (sphereNorthPole (p + q + 1)))
      rw [sphereHomeomorphCubeProdBoundary_northPole]
      exact H.eq_fst τ
        (Set.mem_singleton (⟨(0, 0), zero_mem_cubeProdBoundary (p + 1) (q + 1)⟩ :
          cubeProdBoundary (p + 1) (q + 1)))

/-- Defining formula for `HomotopyGroup.whiteheadProduct` on quotient representatives. -/
theorem whiteheadProduct_def (p q : ℕ)
    (f : Ω^ (Fin (p + 1)) X x₀) (g : Ω^ (Fin (q + 1)) X x₀) :
    whiteheadProduct p q (⟦f⟧ : π_ (p + 1) X x₀) (⟦g⟧ : π_ (q + 1) X x₀) =
      (⟦GenLoop.whiteheadLoop f g⟧ : π_ (p + q + 1) X x₀) := by
  rfl

/-- Quotient representative formula for `HomotopyGroup.whiteheadProduct`. -/
@[simp, grind =]
theorem whiteheadProduct_mk (p q : ℕ)
    (f : Ω^ (Fin (p + 1)) X x₀) (g : Ω^ (Fin (q + 1)) X x₀) :
    whiteheadProduct p q (⟦f⟧ : π_ (p + 1) X x₀) (⟦g⟧ : π_ (q + 1) X x₀) =
      (⟦GenLoop.whiteheadLoop f g⟧ : π_ (p + q + 1) X x₀) := by
  rfl

/-- A Whitehead product `[⟦f⟧, ⟦g⟧]` vanishes in `π_{p+q+1}(X, x₀)` if and only if the Whitehead
boundary map `GenLoop.whiteheadBoundaryMap f g` is freely nullhomotopic. -/
theorem whiteheadProduct_eq_one_iff_nullhomotopic {p q : ℕ}
    (f : Ω^ (Fin (p + 1)) X x₀) (g : Ω^ (Fin (q + 1)) X x₀) :
    whiteheadProduct p q (⟦f⟧ : π_ (p + 1) X x₀) (⟦g⟧ : π_ (q + 1) X x₀) = 1 ↔
      (GenLoop.whiteheadBoundaryMap f g).Nullhomotopic := by
  change (⟦GenLoop.whiteheadLoop f g⟧ : HomotopyGroup (Fin (p + q + 1)) X x₀) =
      (1 : HomotopyGroup (Fin (p + q + 1)) X x₀) ↔ _
  refine (mk_eq_one_iff_nullhomotopic_toSphere (GenLoop.whiteheadLoop f g)).trans ?_
  rw [GenLoop.toSphere_whiteheadLoop]
  let e := sphereHomeomorphCubeProdBoundary p q
  let eMap : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin ((p + q + 1) + 1))) 1,
      cubeProdBoundary (p + 1) (q + 1)) := ⟨e, e.continuous⟩
  let eSymm : C(cubeProdBoundary (p + 1) (q + 1),
      Metric.sphere (0 : EuclideanSpace ℝ (Fin ((p + q + 1) + 1))) 1) := ⟨e.symm, e.symm.continuous⟩
  constructor
  · intro h
    have hcomp := h.comp_left eSymm
    have hEq : ((GenLoop.whiteheadBoundaryMap f g).comp eMap).comp eSymm =
        GenLoop.whiteheadBoundaryMap f g := by
      ext z
      exact congrArg (GenLoop.whiteheadBoundaryMap f g) (e.apply_symm_apply z)
    rwa [hEq] at hcomp
  · intro h
    exact h.comp_left eMap

/-- A Whitehead product `[⟦f⟧, ⟦g⟧]` vanishes in `π_{p+q+1}(X, x₀)` if and only if the Whitehead
boundary map `GenLoop.whiteheadBoundaryMap f g` is pointedly nullhomotopic (homotopic relative to
`{(0, 0)}` to the constant map at `x₀`). -/
theorem whiteheadProduct_eq_one_iff_homotopicRel {p q : ℕ}
    (f : Ω^ (Fin (p + 1)) X x₀) (g : Ω^ (Fin (q + 1)) X x₀) :
    whiteheadProduct p q (⟦f⟧ : π_ (p + 1) X x₀) (⟦g⟧ : π_ (q + 1) X x₀) = 1 ↔
      (GenLoop.whiteheadBoundaryMap f g).HomotopicRel (ContinuousMap.const _ x₀)
        {⟨(0, 0), zero_mem_cubeProdBoundary (p + 1) (q + 1)⟩} := by
  change (⟦GenLoop.whiteheadLoop f g⟧ : HomotopyGroup (Fin (p + q + 1)) X x₀) =
      (⟦GenLoop.const⟧ : HomotopyGroup (Fin (p + q + 1)) X x₀) ↔ _
  rw [Quotient.eq]
  change GenLoop.Homotopic (GenLoop.whiteheadLoop f g) GenLoop.const ↔ _
  rw [GenLoop.homotopic_iff_toSphere, GenLoop.toSphere_whiteheadLoop, GenLoop.toSphere_const]
  let e := sphereHomeomorphCubeProdBoundary p q
  let eMap : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin ((p + q + 1) + 1))) 1,
      cubeProdBoundary (p + 1) (q + 1)) := ⟨e, e.continuous⟩
  let eSymm : C(cubeProdBoundary (p + 1) (q + 1),
      Metric.sphere (0 : EuclideanSpace ℝ (Fin ((p + q + 1) + 1))) 1) := ⟨e.symm, e.symm.continuous⟩
  constructor
  · rintro ⟨H⟩
    refine ⟨⟨⟨H.toContinuousMap.comp ((ContinuousMap.id I).prodMap eSymm),
      fun z ↦ (H.map_zero_left (e.symm z)).trans
        (congrArg (GenLoop.whiteheadBoundaryMap f g) (e.apply_symm_apply z)),
      fun z ↦ H.map_one_left (e.symm z)⟩, fun τ z hz ↦ ?_⟩⟩
    obtain rfl := Set.mem_singleton_iff.1 hz
    have hsymm : e.symm ⟨(0, 0), zero_mem_cubeProdBoundary (p + 1) (q + 1)⟩ =
        sphereNorthPole (p + q + 1) :=
      e.symm_apply_eq.2 (sphereHomeomorphCubeProdBoundary_northPole p q).symm
    change H (τ, e.symm ⟨(0, 0), zero_mem_cubeProdBoundary (p + 1) (q + 1)⟩) = _
    rw [hsymm]
    exact (H.eq_fst τ (Set.mem_singleton (sphereNorthPole (p + q + 1)))).trans
      (congrArg (GenLoop.whiteheadBoundaryMap f g) (sphereHomeomorphCubeProdBoundary_northPole p q))
  · rintro ⟨H⟩
    refine ⟨⟨⟨H.toContinuousMap.comp ((ContinuousMap.id I).prodMap eMap),
      fun s ↦ H.map_zero_left (e s), fun s ↦ H.map_one_left (e s)⟩, fun τ s hs ↦ ?_⟩⟩
    obtain rfl := Set.mem_singleton_iff.1 hs
    change H (τ, e (sphereNorthPole (p + q + 1))) =
      GenLoop.whiteheadBoundaryMap f g (e (sphereNorthPole (p + q + 1)))
    rw [sphereHomeomorphCubeProdBoundary_northPole]
    exact H.eq_fst τ
      (Set.mem_singleton (⟨(0, 0), zero_mem_cubeProdBoundary (p + 1) (q + 1)⟩ :
        cubeProdBoundary (p + 1) (q + 1)))

/-- A Whitehead product `[⟦f⟧, ⟦g⟧]` vanishes in `π_{p+q+1}(X, x₀)` if and only if the Whitehead
boundary map `GenLoop.whiteheadBoundaryMap f g` extends continuously across the product cube
`I^(Fin (p + 1)) × I^(Fin (q + 1))`. -/
theorem whiteheadProduct_eq_one_iff_extends_cubeProd {p q : ℕ}
    (f : Ω^ (Fin (p + 1)) X x₀) (g : Ω^ (Fin (q + 1)) X x₀) :
    whiteheadProduct p q (⟦f⟧ : π_ (p + 1) X x₀) (⟦g⟧ : π_ (q + 1) X x₀) = 1 ↔
      ∃ F : C((I^(Fin (p + 1))) × (I^(Fin (q + 1))), X),
        ∀ z : cubeProdBoundary (p + 1) (q + 1), F z.1 = GenLoop.whiteheadBoundaryMap f g z := by
  rw [whiteheadProduct_eq_one_iff_nullhomotopic]
  exact ⟨GenLoop.exists_extends_cubeProd_of_nullhomotopic,
    fun ⟨F, hF⟩ ↦ ⟨F (0, 0), GenLoop.homotopic_const_of_extends_cubeProd _ F hF⟩⟩

/-- Naturality of `HomotopyGroup.whiteheadProduct` under based continuous maps. -/
theorem map_whiteheadProduct (p q : ℕ)
    (φ : C(X, Y)) (hφ : φ x₀ = y₀) (a : π_ (p + 1) X x₀) (b : π_ (q + 1) X x₀) :
    HomotopyGroup.map φ hφ (whiteheadProduct p q a b) =
      whiteheadProduct p q (HomotopyGroup.map φ hφ a) (HomotopyGroup.map φ hφ b) := by
  refine Quotient.inductionOn₂ a b fun f g ↦ ?_
  simp only [whiteheadProduct_mk, HomotopyGroup.map_mk, GenLoop.map_whiteheadLoop]
  rfl

/-- The Whitehead product vanishes whenever the left argument is `1`. -/
@[simp]
theorem whiteheadProduct_one_left (p q : ℕ) (b : π_ (q + 1) X x₀) :
    whiteheadProduct p q (1 : π_ (p + 1) X x₀) b = 1 := by
  refine Quotient.inductionOn b fun g ↦ ?_
  change whiteheadProduct p q (⟦GenLoop.const⟧ : π_ (p + 1) X x₀) (⟦g⟧ : π_ (q + 1) X x₀) = 1
  rw [whiteheadProduct_eq_one_iff_nullhomotopic]
  refine ⟨g 0, GenLoop.homotopic_const_of_extends_cubeProd _
    (g.1.comp ContinuousMap.snd) fun z ↦ ?_⟩
  rcases z.2 with h1 | h2
  · exact (GenLoop.whiteheadBoundaryMap_of_left _ _ h1).symm
  · rw [GenLoop.whiteheadBoundaryMap_of_right _ _ h2]
    exact g.2 _ h2

/-- The Whitehead product vanishes whenever the right argument is `1`. -/
@[simp]
theorem whiteheadProduct_one_right (p q : ℕ) (a : π_ (p + 1) X x₀) :
    whiteheadProduct p q a (1 : π_ (q + 1) X x₀) = 1 := by
  refine Quotient.inductionOn a fun f ↦ ?_
  change whiteheadProduct p q (⟦f⟧ : π_ (p + 1) X x₀) (⟦GenLoop.const⟧ : π_ (q + 1) X x₀) = 1
  rw [whiteheadProduct_eq_one_iff_nullhomotopic]
  refine ⟨f 0, GenLoop.homotopic_const_of_extends_cubeProd _
    (f.1.comp ContinuousMap.fst) fun z ↦ ?_⟩
  rcases z.2 with h1 | h2
  · rw [GenLoop.whiteheadBoundaryMap_of_left _ _ h1]
    exact f.2 _ h1
  · exact (GenLoop.whiteheadBoundaryMap_of_right _ _ h2).symm

/-- Vanishing of a Whitehead product is invariant under basepoint transport along any path `γ`. -/
theorem whiteheadProduct_transport_eq_one_iff {p q : ℕ}
    {x₁ : X} (γ : Path x₀ x₁) (a : π_ (p + 1) X x₀) (b : π_ (q + 1) X x₀) :
    whiteheadProduct p q (TauCeti.homotopyGroupEquivOfPath γ a)
      (TauCeti.homotopyGroupEquivOfPath γ b) = 1 ↔ whiteheadProduct p q a b = 1 := by
  refine Quotient.inductionOn₂ a b fun f g ↦ ?_
  simp only [TauCeti.homotopyGroupEquivOfPath_mk, whiteheadProduct_eq_one_iff_nullhomotopic]
  have hHom := GenLoop.whiteheadBoundaryMap_homotopic_of_homotopyAlong
    (TauCeti.GenLoop.collarHomotopyAlong γ f) (TauCeti.GenLoop.collarHomotopyAlong γ g)
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hHom.trans hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, hHom.symm.trans hc⟩

end HomotopyGroup

/-! ### Vanishing of Whitehead products on H-spaces -/

namespace GenLoop

open TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- In any H-space `(X, e, ∧)`, the Whitehead boundary map of two generalized loops based at the
H-space unit `HSpace.e` is freely nullhomotopic in every pair of degrees `p, q : ℕ`. -/
theorem whiteheadBoundaryMap_nullhomotopic_of_hSpace [HSpace X] {p q : ℕ}
    (f : Ω^ (Fin p) X HSpace.e) (g : Ω^ (Fin q) X HSpace.e) :
    (whiteheadBoundaryMap f g).Nullhomotopic := by
  let M : C((I^(Fin p)) × (I^(Fin q)), X) := HSpace.hmul.comp (f.1.prodMap g.1)
  let Mr : C(cubeProdBoundary p q, X) := M.comp ⟨Subtype.val, continuous_subtype_val⟩
  let L : C(I × cubeProdBoundary p q, X) :=
    HSpace.eHmul.toContinuousMap.comp ⟨fun w ↦ (w.1, g w.2.1.2), continuous_fst.prodMk
      (g.1.continuous.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))⟩
  let R : C(I × cubeProdBoundary p q, X) :=
    HSpace.hmulE.toContinuousMap.comp ⟨fun w ↦ (w.1, f w.2.1.1), continuous_fst.prodMk
      (f.1.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))⟩
  let H := cubeProdBoundaryPiecewise L R fun w h1 h2 ↦ by
    change HSpace.eHmul (w.1, g.1 w.2.1.2) = HSpace.hmulE (w.1, f.1 w.2.1.1)
    rw [g.2 _ h2, f.2 _ h1]
    have hL : HSpace.eHmul (w.1, HSpace.e (X := X)) = HSpace.e := by
      simpa [HSpace.hmul_e_e] using HSpace.eHmul.eq_fst w.1 (Set.mem_singleton (HSpace.e (X := X)))
    have hR : HSpace.hmulE (w.1, HSpace.e (X := X)) = HSpace.e := by
      simpa [HSpace.hmul_e_e] using HSpace.hmulE.eq_fst w.1 (Set.mem_singleton (HSpace.e (X := X)))
    exact hL.trans hR.symm
  have hMrHom : Mr.Homotopic (whiteheadBoundaryMap f g) := by
    refine ⟨⟨H, fun z ↦ ?_, fun z ↦ ?_⟩⟩
    · rcases z.2 with h1 | h2
      · refine (cubeProdBoundaryPiecewise_of_left (w := (0, z)) h1).trans ?_
        have h0 : HSpace.eHmul (0, g.1 z.1.2) = HSpace.e ⋀ g.1 z.1.2 :=
          HSpace.eHmul.map_zero_left (g.1 z.1.2)
        change HSpace.eHmul (0, g.1 z.1.2) = f.1 z.1.1 ⋀ g.1 z.1.2
        rw [h0, f.2 _ h1]
      · refine (cubeProdBoundaryPiecewise_of_right (w := (0, z)) h2).trans ?_
        have h0 : HSpace.hmulE (0, f.1 z.1.1) = f.1 z.1.1 ⋀ HSpace.e :=
          HSpace.hmulE.map_zero_left (f.1 z.1.1)
        change HSpace.hmulE (0, f.1 z.1.1) = f.1 z.1.1 ⋀ g.1 z.1.2
        rw [h0, g.2 _ h2]
    · rcases z.2 with h1 | h2
      · exact (cubeProdBoundaryPiecewise_of_left (w := (1, z)) h1).trans
          ((HSpace.eHmul.map_one_left (g.1 z.1.2)).trans
            (whiteheadBoundaryMap_of_left f g h1).symm)
      · exact (cubeProdBoundaryPiecewise_of_right (w := (1, z)) h2).trans
          ((HSpace.hmulE.map_one_left (f.1 z.1.1)).trans
            (whiteheadBoundaryMap_of_right f g h2).symm)
  exact ⟨M (0, 0), hMrHom.symm.trans (homotopic_const_of_extends_cubeProd Mr M fun _ ↦ rfl)⟩

/-- In any H-space `(X, e, ∧)`, for positive degrees `p, q ≥ 1`, the Whitehead boundary map of
loops based at `HSpace.e` is homotopic to the constant map at `HSpace.e`. -/
theorem whiteheadBoundaryMap_homotopic_const_of_hSpace [HSpace X] {p q : ℕ} [NeZero p] [NeZero q]
    (f : Ω^ (Fin p) X HSpace.e) (g : Ω^ (Fin q) X HSpace.e) :
    (whiteheadBoundaryMap f g).Homotopic (ContinuousMap.const _ HSpace.e) := by
  rcases whiteheadBoundaryMap_nullhomotopic_of_hSpace f g with ⟨c, ⟨H⟩⟩
  let z0 : cubeProdBoundary p q := ⟨(0, 0), zero_mem_cubeProdBoundary p q⟩
  let γ : Path c HSpace.e :=
    { toFun := fun t ↦ H (unitInterval.symm t, z0)
      continuous_toFun := H.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const)
      source' := by simp
      target' := by
        have h0 := H.map_zero_left z0
        rw [whiteheadBoundaryMap_zero] at h0
        simpa using h0 }
  refine ContinuousMap.Homotopic.trans ⟨H⟩ ⟨⟨⟨fun w ↦ γ w.1,
    γ.continuous.comp continuous_fst⟩, fun _ ↦ γ.source, fun _ ↦ γ.target⟩⟩

end GenLoop

namespace HSpace

open TauCeti

variable {X : Type*} [TopologicalSpace X] [HSpace X]

/-- In any H-space, every Whitehead product at the H-space unit `HSpace.e` vanishes. -/
theorem whiteheadProduct_eq_one_at_e (p q : ℕ)
    (a : π_ (p + 1) X HSpace.e) (b : π_ (q + 1) X HSpace.e) :
    HomotopyGroup.whiteheadProduct p q a b = 1 := by
  refine Quotient.inductionOn₂ a b fun f g ↦ ?_
  rw [HomotopyGroup.whiteheadProduct_eq_one_iff_nullhomotopic]
  exact GenLoop.whiteheadBoundaryMap_nullhomotopic_of_hSpace f g

/-- In any path-connected H-space, every Whitehead product vanishes at every basepoint `x₀ : X`. -/
theorem whiteheadProduct_eq_one [PathConnectedSpace X] {x₀ : X}
    (p q : ℕ) (a : π_ (p + 1) X x₀) (b : π_ (q + 1) X x₀) :
    HomotopyGroup.whiteheadProduct p q a b = 1 := by
  let γ : Path x₀ HSpace.e := PathConnectedSpace.somePath x₀ HSpace.e
  rw [← HomotopyGroup.whiteheadProduct_transport_eq_one_iff γ]
  exact whiteheadProduct_eq_one_at_e p q _ _

/-- In any path-connected H-space, the Whitehead boundary map of any pair of generalized loops at
any basepoint `x₀ : X` is freely nullhomotopic, in all degrees `p, q : ℕ`. -/
theorem whiteheadBoundaryMap_nullhomotopic [PathConnectedSpace X] {x₀ : X} {p q : ℕ}
    (f : Ω^ (Fin p) X x₀) (g : Ω^ (Fin q) X x₀) :
    (GenLoop.whiteheadBoundaryMap f g).Nullhomotopic := by
  let γ : Path x₀ HSpace.e := PathConnectedSpace.somePath x₀ HSpace.e
  have hHom := GenLoop.whiteheadBoundaryMap_homotopic_of_homotopyAlong
    (TauCeti.GenLoop.collarHomotopyAlong γ f) (TauCeti.GenLoop.collarHomotopyAlong γ g)
  rcases GenLoop.whiteheadBoundaryMap_nullhomotopic_of_hSpace
    (TauCeti.GenLoop.transport γ f) (TauCeti.GenLoop.transport γ g) with ⟨c, hc⟩
  exact ⟨c, hHom.trans hc⟩

end HSpace

/-! ### Degree `(1, 1)` commutator criterion and witnesses -/

namespace HomotopyGroup

open TauCeti

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- **Degree-`(1, 1)` commutator criterion**: if the Whitehead product `[a, b]` of two elements
`a, b ∈ π₁(X, x₀)` vanishes, then `a` and `b` commute in `π₁(X, x₀)`. -/
theorem mul_comm_of_whiteheadProduct_eq_one {a b : π_ 1 X x₀}
    (h : whiteheadProduct 0 0 a b = 1) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b (fun f g hfg ↦ ?_) h
  rcases (whiteheadProduct_eq_one_iff_extends_cubeProd f g).1 hfg with ⟨F0, hF0⟩
  let toCube : C(I × I, (I^(Fin 1)) × (I^(Fin 1))) :=
    ⟨fun p ↦ (fun _ ↦ p.1, fun _ ↦ p.2),
      (continuous_pi fun _ ↦ continuous_fst).prodMk (continuous_pi fun _ ↦ continuous_snd)⟩
  let F : C(I × I, X) := F0.comp toCube
  have hF_bot : ∀ u : I, F (u, 0) = f (fun _ ↦ u) := fun u ↦
    (hF0 ⟨(fun _ ↦ u, 0), Or.inr zero_mem_cubeBoundary⟩).trans
      (GenLoop.whiteheadBoundaryMap_of_right f g zero_mem_cubeBoundary)
  have hF_top : ∀ u : I, F (u, 1) = f (fun _ ↦ u) := fun u ↦
    (hF0 ⟨(fun _ ↦ u, fun _ ↦ 1), Or.inr ⟨0, Or.inr rfl⟩⟩).trans
      (GenLoop.whiteheadBoundaryMap_of_right f g ⟨0, Or.inr rfl⟩)
  have hF_left : ∀ v : I, F (0, v) = g (fun _ ↦ v) := fun v ↦
    (hF0 ⟨(0, fun _ ↦ v), Or.inl zero_mem_cubeBoundary⟩).trans
      (GenLoop.whiteheadBoundaryMap_of_left f g zero_mem_cubeBoundary)
  have hF_right : ∀ v : I, F (1, v) = g (fun _ ↦ v) := fun v ↦
    (hF0 ⟨(fun _ ↦ 1, fun _ ↦ v), Or.inl ⟨0, Or.inr rfl⟩⟩).trans
      (GenLoop.whiteheadBoundaryMap_of_left f g ⟨0, Or.inr rfl⟩)
  let pf : Path x₀ x₀ :=
    { toFun := fun t ↦ f (fun _ ↦ t)
      continuous_toFun := f.1.continuous.comp (continuous_pi fun _ ↦ continuous_id)
      source' := f.2 (fun _ ↦ 0) ⟨0, Or.inl rfl⟩
      target' := f.2 (fun _ ↦ 1) ⟨0, Or.inr rfl⟩ }
  let pg : Path x₀ x₀ :=
    { toFun := fun t ↦ g (fun _ ↦ t)
      continuous_toFun := g.1.continuous.comp (continuous_pi fun _ ↦ continuous_id)
      source' := g.2 (fun _ ↦ 0) ⟨0, Or.inl rfl⟩
      target' := g.2 (fun _ ↦ 1) ⟨0, Or.inr rfl⟩ }
  let segBot : Path ((0 : I), (0 : I)) (1, 0) :=
    ⟨⟨fun t ↦ (t, 0), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩
  let segRight : Path ((1 : I), (0 : I)) (1, 1) :=
    ⟨⟨fun t ↦ (1, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩
  let segLeft : Path ((0 : I), (0 : I)) (0, 1) :=
    ⟨⟨fun t ↦ (0, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩
  let segTop : Path ((0 : I), (1 : I)) (1, 1) :=
    ⟨⟨fun t ↦ (t, 1), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩
  let γ₁ : Path ((0 : I), (0 : I)) (1, 1) := segBot.trans segRight
  let γ₂ : Path ((0 : I), (0 : I)) (1, 1) := segLeft.trans segTop
  have hγ12 : γ₁.Homotopic γ₂ := by
    refine ⟨⟨⟨⟨fun w ↦
      (⟨(1 - (w.1 : ℝ)) * ((γ₁ w.2).1 : ℝ) + (w.1 : ℝ) * ((γ₂ w.2).1 : ℝ),
          by have := w.1.2.1; have := w.1.2.2; have := (γ₁ w.2).1.2.1; have := (γ₂ w.2).1.2.1
             nlinarith,
          by have := w.1.2.1; have := w.1.2.2; have := (γ₁ w.2).1.2.2; have := (γ₂ w.2).1.2.2
             nlinarith⟩,
        ⟨(1 - (w.1 : ℝ)) * ((γ₁ w.2).2 : ℝ) + (w.1 : ℝ) * ((γ₂ w.2).2 : ℝ),
          by have := w.1.2.1; have := w.1.2.2; have := (γ₁ w.2).2.2.1; have := (γ₂ w.2).2.2.1
             nlinarith,
          by have := w.1.2.1; have := w.1.2.2; have := (γ₁ w.2).2.2.2; have := (γ₂ w.2).2.2.2
             nlinarith⟩), by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
        · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_subtype_val.comp (continuous_fst.comp
              (γ₁.continuous.comp continuous_snd)))).add
            ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_subtype_val.comp (continuous_fst.comp
                (γ₂.continuous.comp continuous_snd))))
        · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_subtype_val.comp (continuous_snd.comp
              (γ₁.continuous.comp continuous_snd)))).add
            ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_subtype_val.comp (continuous_snd.comp
                (γ₂.continuous.comp continuous_snd))))⟩,
      fun t ↦ by ext <;> simp, fun t ↦ by ext <;> simp⟩, fun s t ht ↦ ?_⟩⟩
    rcases ht with rfl | rfl
    · have h10 : γ₁ 0 = (0, 0) := γ₁.source
      have h20 : γ₂ 0 = (0, 0) := γ₂.source
      ext <;> simp [h10, h20]
    · have h11 : γ₁ 1 = (1, 1) := γ₁.target
      have h21 : γ₂ 1 = (1, 1) := γ₂.target
      ext <;> simp [h11, h21]
  have hF00 : F (0, 0) = x₀ := (hF_bot 0).trans pf.source
  have hF11 : F (1, 1) = x₀ := (hF_top 1).trans pf.target
  have hFγ₁ : γ₁.map F.continuous = (pf.trans pg).cast hF00 hF11 := by
    ext t
    change F (γ₁ t) = (pf.trans pg) t
    simp only [Path.trans_apply, γ₁, segBot, segRight, pf, pg]
    split_ifs <;> [exact hF_bot _; exact hF_right _]
  have hFγ₂ : γ₂.map F.continuous = (pg.trans pf).cast hF00 hF11 := by
    ext t
    change F (γ₂ t) = (pg.trans pf) t
    simp only [Path.trans_apply, γ₂, segLeft, segTop, pf, pg]
    split_ifs <;> [exact hF_left _; exact hF_top _]
  have hPathHom : (pf.trans pg).Homotopic (pg.trans pf) := by
    have hmap : (γ₁.map F.continuous).Homotopic (γ₂.map F.continuous) := hγ12.map F
    rw [hFγ₁, hFγ₂] at hmap
    rcases hmap with ⟨H⟩
    exact ⟨⟨⟨H.toContinuousMap, fun t ↦ H.map_zero_left t, fun t ↦ H.map_one_left t⟩,
      fun s t ht ↦ H.eq_fst s ht⟩⟩
  let a' : π_ 1 X x₀ := ⟦f⟧
  let b' : π_ 1 X x₀ := ⟦g⟧
  change a' * b' = b' * a'
  have hmul1 : a' * b' = ⟦GenLoop.transAt (0 : Fin 1) g f⟧ :=
    HomotopyGroup.mul_spec (i := (0 : Fin 1))
  have hmul2 : b' * a' = ⟦GenLoop.transAt (0 : Fin 1) f g⟧ :=
    HomotopyGroup.mul_spec (i := (0 : Fin 1))
  rw [hmul1, hmul2]
  apply HomotopyGroup.pi1EquivFundamentalGroup.injective
  apply CategoryTheory.End.homEquiv.injective
  change (⟦genLoopEquivOfUnique (Fin 1) (GenLoop.transAt (0 : Fin 1) g f)⟧ :
      Path.Homotopic.Quotient x₀ x₀) =
    ⟦genLoopEquivOfUnique (Fin 1) (GenLoop.transAt (0 : Fin 1) f g)⟧
  apply Quotient.sound
  rw [show (0 : Fin 1) = default from rfl, HomotopyGroup.genLoopEquivOfUnique_transAt,
    HomotopyGroup.genLoopEquivOfUnique_transAt]
  exact hPathHom.symm

/-- Positive witness: every Whitehead product on the circle `Circle` vanishes in all positive
degrees. -/
theorem whiteheadProduct_circle_eq_one (p q : ℕ)
    (x₀ : Circle) (a : π_ (p + 1) Circle x₀) (b : π_ (q + 1) Circle x₀) :
    whiteheadProduct p q a b = 1 :=
  HSpace.whiteheadProduct_eq_one p q a b

end HomotopyGroup

namespace TauCeti

/-- `[Nontrivial]` negative witness: on the figure-eight wedge sum `S¹ ∨ S¹`, there exist elements
`a, b ∈ π₁(S¹ ∨ S¹)` whose Whitehead product `[a, b]` is nontrivial. -/
theorem exists_whiteheadProduct_wedgeSum_circle_fin_two_ne_one :
    Nontrivial (WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) ∧
      ∃ a b : π_ 1 (WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) (WedgeSum.base _),
        HomotopyGroup.whiteheadProduct 0 0 a b ≠ 1 := by
  refine ⟨⟨WedgeSum.incl _ 0 (-1), WedgeSum.base _, fun h ↦
    Circle.neg_ne_self 1 (WedgeSum.incl_eq_base_iff.1 h)⟩, ?_⟩
  let e : π_ 1 (WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) (WedgeSum.base _) ≃* FreeGroup (Fin 2) :=
    HomotopyGroup.pi1MulEquivFundamentalGroup.trans
      (WedgeSum.circleFundamentalGroupMulEquiv (Fin 2))
  refine ⟨e.symm (FreeGroup.of 0), e.symm (FreeGroup.of 1), fun hwp ↦ ?_⟩
  have hcomm := HomotopyGroup.mul_comm_of_whiteheadProduct_eq_one hwp
  have hfg : FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 =
      FreeGroup.of 1 * FreeGroup.of 0 := by
    have h01 := congrArg e hcomm
    simpa only [map_mul, MulEquiv.apply_symm_apply] using h01
  let φ : Fin 2 → Equiv.Perm (Fin 3) :=
    fun i ↦ if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
  have hlift := congrArg (fun w ↦ (FreeGroup.lift φ w : Equiv.Perm (Fin 3)) 0) hfg
  simp only [map_mul, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply, φ] at hlift
  revert hlift
  decide

end TauCeti

end
