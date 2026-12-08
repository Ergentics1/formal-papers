module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.Distribution
public import
  TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Symplectic.AlmostComplex

/-!
# Lightlike Submanifolds of Semi-Riemannian and Indefinite Kaehler Manifolds

This module develops the intrinsic differential-geometric foundations of lightlike submanifolds of
semi-Riemannian and indefinite Kaehler manifolds following Duggal--Bejancu (1996) and
Barros--Romero (1982), built directly on `TauCeti.Manifold.ContMDiffNondegenerateMetric`,
`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection`,
`TauCeti.SmoothAlmostComplexStructure`, `Manifold.IsImmersion`, and
`TauCeti.IsInvolutiveDistribution`:

1. **Indefinite Kaehler structures (`PseudoRiemannian.IsIndefiniteKaehler`)**: Hermitian metric
   compatibility `g (J X) (J Y) = g X Y` and parallelism `∇_X (J Y) = J (∇_X Y)` of a smooth
   almost complex structure `J` on a pseudo-Riemannian manifold `(M, g)` with respect to a
   covariant derivative `∇` (in standard applications, the Levi-Civita connection of `g`).
2. **Lightlike submanifold splittings (`PseudoRiemannian.LightlikeSubmanifold`)**: induced
   degenerate metric `ρ = ι^* g`, radical distribution `Rad(TN)`, normal bundle `(TN)^⊥`,
   screen distribution `S(TN)`, screen transversal bundle `S(TN^⊥)`, lightlike transversal bundle
   `ltr(TN)`, direct-sum projections, and classification into `s`-lightlike, coisotropic,
   isotropic, and totally lightlike submanifolds.
3. **Gauss--Weingarten calculus (`PseudoRiemannian.LightlikeGaussWeingarten`)**: ambient derivative
   along an immersion, induced torsion-free connection `∇`, lightlike and screen second
   fundamental forms `h^l, h^s`, shape operators `A_N, A_Z`, transversal connections
   `∇^l, D^s, D^l, ∇^s`, screen connection and second fundamental form `∇^*, h^*`, radical shape
   operator `A^*_ξ` and transversal connection `∇^{*t}`, fundamental metric identities, and the
   characterization of metricity of `∇` (`∇` is metric ↔ `h^l = 0` ↔ `Rad(TN)` is parallel).
4. **Canonical flat models**: constant nondegenerate metrics on finite-dimensional normed spaces,
   identification of their Levi-Civita connections with Fréchet differentiation, the flat negative-
   definite plane `(ℝ², negPlaneMetric)` and signature-`(2, 2)` indefinite Kaehler model
   `stdIndefiniteKaehlerPair` on `ℝ⁴₂` with explicit positive and negative `IsIndefiniteKaehler`
   witnesses.

## Main declarations

- `PseudoRiemannian.IsIndefiniteKaehler`, `PseudoRiemannian.isIndefiniteKaehler_iff`
- `PseudoRiemannian.inducedMetric`, `PseudoRiemannian.radicalDistribution`,
  `PseudoRiemannian.normalSubspace`
- `PseudoRiemannian.LightlikeSubmanifold`, `PseudoRiemannian.IsSLightlike`,
  `PseudoRiemannian.IsCoisotropic`, `PseudoRiemannian.IsIsotropic`,
  `PseudoRiemannian.IsTotallyLightlike`
- `PseudoRiemannian.AmbientDerivAlong`, `PseudoRiemannian.LightlikeGaussWeingarten`,
  `PseudoRiemannian.LightlikeGaussWeingarten.rad_parallel_iff_hL_screen_eq_zero`,
  `PseudoRiemannian.LightlikeGaussWeingarten.isMetricConnection_iff_hL_eq_zero`,
  `PseudoRiemannian.LightlikeGaussWeingarten.rad_parallel_iff_hL_eq_zero`,
  `PseudoRiemannian.LightlikeGaussWeingarten.isMetricConnection_iff_rad_parallel`,
  `PseudoRiemannian.LightlikeGaussWeingarten.isMetricConnection_of_hL_eq_zero`
- `PseudoRiemannian.constNondegenerateMetric`, `PseudoRiemannian.isIndefiniteKaehler_const`,
  `PseudoRiemannian.negPlaneMetric`, `PseudoRiemannian.isIndefiniteKaehler_negPlane`,
  `PseudoRiemannian.stdIndefiniteMetric`, `PseudoRiemannian.stdIndefiniteKaehlerPair`,
  `PseudoRiemannian.isIndefiniteKaehler_stdIndefiniteKaehlerPair`,
  `PseudoRiemannian.not_isIndefiniteKaehler_antiHermitian`
-/

@[expose] public section

open Bundle FiberBundle Function Module Set Topology VectorField
open scoped ContDiff Manifold

noncomputable section

namespace PseudoRiemannian

/-! ### 1. Indefinite Kaehler Manifolds -/

section IndefiniteKaehler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth almost complex structure `J` on a manifold `M` equipped with a smooth nondegenerate
metric `g` and a covariant derivative `cov` on `TM` satisfies `IsIndefiniteKaehler g cov J` if `J`
is `g`-orthogonal (`g (J u) (J v) = g u v`) and parallel with respect to `cov`
(`∇_X (J Y) = J (∇_X Y)`). For a textbook indefinite Kaehler manifold, pair this predicate with
`g.IsLeviCivitaConnection cov`. -/
structure IsIndefiniteKaehler
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (J : TauCeti.SmoothAlmostComplexStructure I M) : Prop where
  /-- Metric compatibility `g_x(J_x u, J_x v) = g_x(u, v)`. -/
  hermitian : ∀ (x : M) (u v : TangentSpace I x), g x (J x u) (J x v) = g x u v
  /-- Parallelism of `J` along differentiable vector fields. -/
  parallel_J : ∀ ⦃x : M⦄ ⦃X Y : Π y : M, TangentSpace I y⦄,
    MDiffAt (T% X) x → MDiffAt (T% Y) x →
      cov (fun y ↦ J y (Y y)) x (X x) = J x (cov Y x (X x))

theorem isIndefiniteKaehler_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (J : TauCeti.SmoothAlmostComplexStructure I M) :
    IsIndefiniteKaehler g cov J ↔
      (∀ (x : M) (u v : TangentSpace I x), g x (J x u) (J x v) = g x u v) ∧
      (∀ ⦃x : M⦄ ⦃X Y : Π y : M, TangentSpace I y⦄,
        MDiffAt (T% X) x → MDiffAt (T% Y) x →
          cov (fun y ↦ J y (Y y)) x (X x) = J x (cov Y x (X x))) :=
  ⟨fun h ↦ ⟨h.hermitian, h.parallel_J⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

namespace IsIndefiniteKaehler

variable {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {J : TauCeti.SmoothAlmostComplexStructure I M}

@[simp] theorem apply_J_apply_J (hK : IsIndefiniteKaehler g cov J)
    (x : M) (u v : TangentSpace I x) : g x (J x u) (J x v) = g x u v := hK.hermitian x u v

theorem apply_J_left (hK : IsIndefiniteKaehler g cov J)
    (x : M) (u v : TangentSpace I x) : g x (J x u) v = -g x u (J x v) := by
  have h := hK.hermitian x (J x u) v; rw [J.apply_apply, map_neg, neg_apply] at h; linarith

theorem apply_J_right (hK : IsIndefiniteKaehler g cov J)
    (x : M) (u v : TangentSpace I x) : g x u (J x v) = -g x (J x u) v := by
  linarith [hK.apply_J_left x u v]

theorem apply_J_self (hK : IsIndefiniteKaehler g cov J)
    (x : M) (u : TangentSpace I x) : g x (J x u) u = 0 := by
  have h := hK.apply_J_left x u u
  have hcomm : g x (J x u) u = g x u (J x u) := g.apply_comm x (J x u) u
  linarith

theorem cov_neg_J_apply (hK : IsIndefiniteKaehler g cov J)
    {x : M} {X Y : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov Y x (X x) = -J x (cov (fun y ↦ J y (Y y)) x (X x)) := by
  rw [hK.parallel_J hX hY, J.apply_apply, neg_neg]

end IsIndefiniteKaehler

end IndefiniteKaehler

/-! ### 2. Lightlike Submanifolds of Semi-Riemannian Manifolds -/

section LightlikeDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The **induced symmetric bilinear form** `ρ_x(u, v) = g_{ι(x)}(dι_x u, dι_x v)` on `T_x N`
pulled back along a smooth map `ι : N → M`. -/
def inducedMetric (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) : LinearMap.BilinForm ℝ (TangentSpace I' x) where
  toFun u :=
    { toFun := fun v ↦ g (ι x) (mfderiv I' I ι x u) (mfderiv I' I ι x v)
      map_add' := fun v₁ v₂ ↦ by simp [map_add]
      map_smul' := fun c v ↦ by simp [map_smul] }
  map_add' u₁ u₂ := by ext v; simp [map_add]
  map_smul' c u := by ext v; simp [map_smul]

theorem inducedMetric_def (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) (u v : TangentSpace I' x) :
    inducedMetric (I' := I') g ι x u v = g (ι x) (mfderiv I' I ι x u) (mfderiv I' I ι x v) := rfl

@[simp, grind =] theorem inducedMetric_apply
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) (u v : TangentSpace I' x) :
    inducedMetric (I' := I') g ι x u v = g (ι x) (mfderiv I' I ι x u) (mfderiv I' I ι x v) := rfl

theorem inducedMetric_symm
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) : (inducedMetric (I' := I') g ι x).IsSymm :=
  ⟨fun _ _ ↦ g.apply_comm (ι x) _ _⟩

/-- The **radical distribution** `Rad(T_x N) = {u ∈ T_x N | ∀ v ∈ T_x N, ρ_x(u, v) = 0}` of the
induced metric along `ι : N → M`. -/
def radicalDistribution (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) : Submodule ℝ (TangentSpace I' x) :=
  LinearMap.ker (inducedMetric (I' := I') g ι x)

theorem radicalDistribution_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) :
    radicalDistribution (I' := I') g ι x = LinearMap.ker (inducedMetric (I' := I') g ι x) := rfl

theorem mem_radicalDistribution_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) (u : TangentSpace I' x) :
    u ∈ radicalDistribution (I' := I') g ι x ↔
      ∀ v : TangentSpace I' x, inducedMetric (I' := I') g ι x u v = 0 := by
  rw [radicalDistribution_def, LinearMap.mem_ker, LinearMap.ext_iff]
  rfl

/-- The **ambient normal subspace** `(T_x N)^⊥ = {w ∈ T_{ι(x)} M | ∀ v ∈ T_x N, g(w, dι_x v) = 0}`
along `ι : N → M`. -/
def normalSubspace (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) : Submodule ℝ (TangentSpace I (ι x)) where
  carrier := {w : TangentSpace I (ι x) |
    ∀ v : TangentSpace I' x, g (ι x) w (mfderiv I' I ι x v) = 0}
  add_mem' ha hb v := by
    rw [map_add, add_apply, ha v, hb v, add_zero]
  zero_mem' _ := by simp
  smul_mem' c _ ha v := by
    rw [map_smul, smul_apply, smul_eq_mul, ha v, mul_zero]

theorem normalSubspace_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) :
    (normalSubspace (I' := I') g ι x : Set (TangentSpace I (ι x))) =
      {w | ∀ v : TangentSpace I' x, g (ι x) w (mfderiv I' I ι x v) = 0} := rfl

theorem mem_normalSubspace_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) (w : TangentSpace I (ι x)) :
    w ∈ normalSubspace (I' := I') g ι x ↔
      ∀ v : TangentSpace I' x, g (ι x) w (mfderiv I' I ι x v) = 0 := Iff.rfl

theorem pushforward_mem_normalSubspace_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) (x : N) (u : TangentSpace I' x) :
    mfderiv I' I ι x u ∈ normalSubspace (I' := I') g ι x ↔
      u ∈ radicalDistribution (I' := I') g ι x := by
  simp only [mem_normalSubspace_iff, mem_radicalDistribution_iff, inducedMetric_apply]

/-- A **lightlike submanifold** `(N, ι, S(TN), S(TN^⊥), ltr(TN))` of a semi-Riemannian manifold
`(M, g)` in the sense of Duggal--Bejancu (1996, Chapter 4):
- `ι : N → M` is a smooth immersion whose radical distribution `Rad(TN)` is nontrivial at every
  point;
- `screen` (`S(TN)`) is a nondegenerate complementary distribution to `Rad(TN)` in `TN`;
- `screenTransversal` (`S(TN^⊥)`) is a nondegenerate complementary bundle to `dι(Rad(TN))` in
  `(TN)^⊥`;
- `lightlikeTransversal` (`ltr(TN)`) is an isotropic bundle orthogonal to `dι(S(TN))` and
  `S(TN^⊥)` that pairs nondegenerately with `dι(Rad(TN))` and completes
  `tr(TN) = ltr(TN) ⊕ S(TN^⊥)` to a complement of `dι(TN)` in `TM|_N`. -/
structure LightlikeSubmanifold
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (ι : N → M) where
  /-- The underlying map `ι : N → M` is a smooth immersion. -/
  isImmersion : Manifold.IsImmersion I' I ∞ ι
  /-- The screen distribution `S(TN) ≤ TN`. -/
  screen : Π x : N, Submodule ℝ (TangentSpace I' x)
  /-- The screen transversal vector bundle `S(TN^⊥) ≤ (TN)^⊥`. -/
  screenTransversal : Π x : N, Submodule ℝ (TangentSpace I (ι x))
  /-- The lightlike transversal vector bundle `ltr(TN) ≤ TM|_N`. -/
  lightlikeTransversal : Π x : N, Submodule ℝ (TangentSpace I (ι x))
  /-- The radical distribution is nontrivial at every point (`rank Rad(TN) ≥ 1`). -/
  nontrivial_rad : ∀ x : N, Nontrivial (radicalDistribution (I' := I') g ι x)
  /-- `TN = Rad(TN) ⊕ S(TN)` at every point. -/
  isCompl_rad_screen : ∀ x : N, IsCompl (radicalDistribution (I' := I') g ι x) (screen x)
  /-- The induced metric restricts to a nondegenerate bilinear form on `S(TN)`. -/
  nondegenerate_screen : ∀ x : N,
    ((inducedMetric (I' := I') g ι x).restrict (screen x)).Nondegenerate
  /-- `S(TN^⊥)` lies in the ambient normal bundle `(TN)^⊥`. -/
  screenTransversal_le_normal : ∀ x : N, screenTransversal x ≤ normalSubspace (I' := I') g ι x
  /-- `dι(Rad(TN))` and `S(TN^⊥)` are disjoint. -/
  disjoint_rad_screenTransversal : ∀ x : N,
    Disjoint (Submodule.map (mfderiv I' I ι x).toLinearMap (radicalDistribution (I' := I') g ι x))
      (screenTransversal x)
  /-- `(TN)^⊥ = dι(Rad(TN)) ⊕ S(TN^⊥)`. -/
  sup_rad_screenTransversal_eq_normal : ∀ x : N,
    Submodule.map (mfderiv I' I ι x).toLinearMap (radicalDistribution (I' := I') g ι x) ⊔
      screenTransversal x = normalSubspace (I' := I') g ι x
  /-- The ambient metric restricts to a nondegenerate bilinear form on `S(TN^⊥)`. -/
  nondegenerate_screenTransversal : ∀ x : N,
    ((g (ι x)).toBilinForm.restrict (screenTransversal x)).Nondegenerate
  /-- `ltr(TN)` is isotropic with respect to `g`. -/
  isotropic_ltr : ∀ (x : N) {N₁ N₂ : TangentSpace I (ι x)},
    N₁ ∈ lightlikeTransversal x → N₂ ∈ lightlikeTransversal x → g (ι x) N₁ N₂ = 0
  /-- `ltr(TN)` is `g`-orthogonal to `dι(S(TN))`. -/
  ortho_ltr_screen : ∀ (x : N) {N₁ : TangentSpace I (ι x)},
    N₁ ∈ lightlikeTransversal x → ∀ {v : TangentSpace I' x}, v ∈ screen x →
      g (ι x) N₁ (mfderiv I' I ι x v) = 0
  /-- `ltr(TN)` is `g`-orthogonal to `S(TN^⊥)`. -/
  ortho_ltr_screenTransversal : ∀ (x : N) {N₁ Z : TangentSpace I (ι x)},
    N₁ ∈ lightlikeTransversal x → Z ∈ screenTransversal x → g (ι x) N₁ Z = 0
  /-- `dι(Rad(TN))` separates `ltr(TN)` under `g`. -/
  nondegenerate_rad_ltr_left : ∀ (x : N) {ξ : TangentSpace I' x},
    ξ ∈ radicalDistribution (I' := I') g ι x →
      (∀ N₁ ∈ lightlikeTransversal x, g (ι x) (mfderiv I' I ι x ξ) N₁ = 0) → ξ = 0
  /-- `ltr(TN)` separates `dι(Rad(TN))` under `g`. -/
  nondegenerate_rad_ltr_right : ∀ (x : N) {N₁ : TangentSpace I (ι x)},
    N₁ ∈ lightlikeTransversal x →
      (∀ ξ ∈ radicalDistribution (I' := I') g ι x, g (ι x) (mfderiv I' I ι x ξ) N₁ = 0) → N₁ = 0
  /-- `ltr(TN)` and `S(TN^⊥)` are disjoint inside `tr(TN)`. -/
  disjoint_ltr_screenTransversal : ∀ x : N,
    Disjoint (lightlikeTransversal x) (screenTransversal x)
  /-- `TM|_N = dι(TN) ⊕ tr(TN)` where `tr(TN) = ltr(TN) ⊕ S(TN^⊥)`. -/
  isCompl_tangent_transversal : ∀ x : N,
    IsCompl (LinearMap.range (mfderiv I' I ι x).toLinearMap)
      (lightlikeTransversal x ⊔ screenTransversal x)

namespace LightlikeSubmanifold

variable {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ι : N → M}

/-- The transversal vector bundle `tr(T_x N) = ltr(T_x N) ⊕ S(T_x N^⊥)`. -/
def transversal (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    Submodule ℝ (TangentSpace I (ι x)) :=
  L.lightlikeTransversal x ⊔ L.screenTransversal x

theorem transversal_def (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    L.transversal x = L.lightlikeTransversal x ⊔ L.screenTransversal x := rfl

/-- The differential `dι_x : T_x N → T_{ι(x)} M` is injective at every point `x : N`. -/
theorem mfderiv_injective (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    Function.Injective (mfderiv I' I ι x) := L.isImmersion.mfderiv_injective (by simp) x

/-- `Rad(T_x N)` and `S(T_x N)` are `ρ_x`-orthogonal. -/
theorem ortho_rad_screen (L : LightlikeSubmanifold (I' := I') g ι) (x : N)
    {ξ v : TangentSpace I' x} (hξ : ξ ∈ radicalDistribution (I' := I') g ι x)
    (_hv : v ∈ L.screen x) : inducedMetric (I' := I') g ι x ξ v = 0 :=
  (mem_radicalDistribution_iff g ι x ξ).mp hξ v

/-- `dι(S(T_x N))` and `S(T_x N^⊥)` are `g`-orthogonal. -/
theorem ortho_screen_screenTransversal (L : LightlikeSubmanifold (I' := I') g ι) (x : N)
    {v : TangentSpace I' x} (_hv : v ∈ L.screen x)
    {Z : TangentSpace I (ι x)} (hZ : Z ∈ L.screenTransversal x) :
    g (ι x) (mfderiv I' I ι x v) Z = 0 := by
  rw [g.apply_comm]; exact L.screenTransversal_le_normal x hZ v

/-- `ltr(T_x N)` and `S(T_x N^⊥)` are `g`-orthogonal. -/
theorem ortho_ltr_screenTransversal' (L : LightlikeSubmanifold (I' := I') g ι) (x : N)
    {N₁ Z : TangentSpace I (ι x)} (hN : N₁ ∈ L.lightlikeTransversal x)
    (hZ : Z ∈ L.screenTransversal x) : g (ι x) N₁ Z = 0 :=
  L.ortho_ltr_screenTransversal x hN hZ

/-- Any vector in `ltr(T_x N)` that is `g`-orthogonal to all of `T_x N` vanishes. -/
theorem eq_zero_of_mem_ltr_of_ortho_tangent (L : LightlikeSubmanifold (I' := I') g ι) (x : N)
    {N₁ : TangentSpace I (ι x)} (hN : N₁ ∈ L.lightlikeTransversal x)
    (hortho : ∀ v : TangentSpace I' x, g (ι x) N₁ (mfderiv I' I ι x v) = 0) : N₁ = 0 :=
  L.nondegenerate_rad_ltr_right x hN fun ξ _ ↦ by rw [g.apply_comm]; exact hortho ξ

/-- Any vector in `S(T_x N^⊥)` that is `g`-orthogonal to all of `S(T_x N^⊥)` vanishes. -/
theorem eq_zero_of_mem_screenTransversal_of_ortho (L : LightlikeSubmanifold (I' := I') g ι) (x : N)
    {Z : TangentSpace I (ι x)} (hZ : Z ∈ L.screenTransversal x)
    (hortho : ∀ E₁ ∈ L.screenTransversal x, g (ι x) Z E₁ = 0) : Z = 0 :=
  congrArg Subtype.val ((L.nondegenerate_screenTransversal x).1 ⟨Z, hZ⟩ fun w ↦ hortho w.1 w.2)

/-- Any vector in `S(T_x N)` that is `ρ_x`-orthogonal to all of `S(T_x N)` vanishes. -/
theorem eq_zero_of_mem_screen_of_ortho (L : LightlikeSubmanifold (I' := I') g ι) (x : N)
    {v : TangentSpace I' x} (hv : v ∈ L.screen x)
    (hortho : ∀ w ∈ L.screen x, inducedMetric (I' := I') g ι x v w = 0) : v = 0 :=
  congrArg Subtype.val ((L.nondegenerate_screen x).1 ⟨v, hv⟩ fun w ↦ hortho w.1 w.2)

/-- Canonical linear projection `P_rad : T_x N →ₗ[ℝ] Rad(T_x N)` along `S(T_x N)`. -/
def radProj (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    TangentSpace I' x →ₗ[ℝ] radicalDistribution (I' := I') g ι x :=
  Submodule.projectionOnto (radicalDistribution (I' := I') g ι x) (L.screen x)
    (L.isCompl_rad_screen x)

/-- Canonical linear projection `Q : T_x N →ₗ[ℝ] S(T_x N)` along `Rad(T_x N)`. -/
def screenProj (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    TangentSpace I' x →ₗ[ℝ] L.screen x :=
  Submodule.projectionOnto (L.screen x) (radicalDistribution (I' := I') g ι x)
    (L.isCompl_rad_screen x).symm

@[simp] theorem radProj_apply_of_mem_rad (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {ξ : TangentSpace I' x} (hξ : ξ ∈ radicalDistribution (I' := I') g ι x) :
    (L.radProj x ξ : TangentSpace I' x) = ξ :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left (L.isCompl_rad_screen x) hξ)

@[simp] theorem screenProj_apply_of_mem_rad (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {ξ : TangentSpace I' x} (hξ : ξ ∈ radicalDistribution (I' := I') g ι x) :
    (L.screenProj x ξ : TangentSpace I' x) = 0 :=
  congrArg Subtype.val
    (Submodule.projectionOnto_apply_right (L.isCompl_rad_screen x).symm ⟨ξ, hξ⟩)

@[simp] theorem screenProj_apply_of_mem_screen (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {v : TangentSpace I' x} (hv : v ∈ L.screen x) :
    (L.screenProj x v : TangentSpace I' x) = v :=
  congrArg Subtype.val
    (Submodule.projectionOnto_apply_of_mem_left (L.isCompl_rad_screen x).symm hv)

@[simp] theorem radProj_apply_of_mem_screen (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {v : TangentSpace I' x} (hv : v ∈ L.screen x) :
    (L.radProj x v : TangentSpace I' x) = 0 :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_right (L.isCompl_rad_screen x) ⟨v, hv⟩)

@[simp] theorem radProj_add_screenProj (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) (v : TangentSpace I' x) :
    (L.radProj x v : TangentSpace I' x) + (L.screenProj x v : TangentSpace I' x) = v := by
  have hmem : v ∈ radicalDistribution (I' := I') g ι x ⊔ L.screen x :=
    (L.isCompl_rad_screen x).sup_eq_top ▸ trivial
  rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, rfl⟩; simp [hu, hw]

/-- Uniqueness of the three-part decomposition
`T_{ι(x)} M = dι(T_x N) ⊕ ltr(T_x N) ⊕ S(T_x N^⊥)`. -/
theorem decomp_unique (L : LightlikeSubmanifold (I' := I') g ι) {x : N}
    {v₁ v₂ : TangentSpace I' x} {N₁ N₂ Z₁ Z₂ : TangentSpace I (ι x)}
    (hN₁ : N₁ ∈ L.lightlikeTransversal x) (hN₂ : N₂ ∈ L.lightlikeTransversal x)
    (hZ₁ : Z₁ ∈ L.screenTransversal x) (hZ₂ : Z₂ ∈ L.screenTransversal x)
    (heq : mfderiv I' I ι x v₁ + N₁ + Z₁ = mfderiv I' I ι x v₂ + N₂ + Z₂) :
    v₁ = v₂ ∧ N₁ = N₂ ∧ Z₁ = Z₂ := by
  have htr₁ := Submodule.add_mem _ (Submodule.mem_sup_left hN₁) (Submodule.mem_sup_right hZ₁)
  have htr₂ := Submodule.add_mem _ (Submodule.mem_sup_left hN₂) (Submodule.mem_sup_right hZ₂)
  have hdiff_tan : mfderiv I' I ι x (v₁ - v₂) = (N₂ + Z₂) - (N₁ + Z₁) := by
    rw [map_sub]
    calc mfderiv I' I ι x v₁ - mfderiv I' I ι x v₂
        = (mfderiv I' I ι x v₁ + N₁ + Z₁) - (mfderiv I' I ι x v₂ + N₂ + Z₂) +
            ((N₂ + Z₂) - (N₁ + Z₁)) := by abel
      _ = (N₂ + Z₂) - (N₁ + Z₁) := by rw [heq, sub_self, zero_add]
  have hmem_inter : mfderiv I' I ι x (v₁ - v₂) ∈ LinearMap.range (mfderiv I' I ι x).toLinearMap ⊓
      (L.lightlikeTransversal x ⊔ L.screenTransversal x) :=
    ⟨⟨v₁ - v₂, rfl⟩, hdiff_tan ▸ Submodule.sub_mem _ htr₂ htr₁⟩
  rw [(L.isCompl_tangent_transversal x).inf_eq_bot, Submodule.mem_bot] at hmem_inter
  have hv : v₁ = v₂ :=
    sub_eq_zero.mp (L.mfderiv_injective x (hmem_inter.trans (map_zero _).symm))
  have hNZ : N₁ + Z₁ = N₂ + Z₂ := (sub_eq_zero.mp (hdiff_tan.symm.trans hmem_inter)).symm
  have hNdiff : N₁ - N₂ = Z₂ - Z₁ := by
    calc N₁ - N₂ = (N₁ + Z₁) - (N₂ + Z₂) + (Z₂ - Z₁) := by abel
      _ = Z₂ - Z₁ := by rw [hNZ, sub_self, zero_add]
  have hmem_NZ : N₁ - N₂ ∈ L.lightlikeTransversal x ⊓ L.screenTransversal x :=
    ⟨Submodule.sub_mem _ hN₁ hN₂, hNdiff ▸ Submodule.sub_mem _ hZ₂ hZ₁⟩
  rw [(L.disjoint_ltr_screenTransversal x).eq_bot, Submodule.mem_bot] at hmem_NZ
  exact ⟨hv, sub_eq_zero.mp hmem_NZ, (sub_eq_zero.mp (hNdiff.symm.trans hmem_NZ)).symm⟩

/-- `ltr(T_x N)` is complementary to `dι(T_x N) ⊕ S(T_x N^⊥)` in `T_{ι(x)} M`. -/
theorem isCompl_ltr_tangent_sup_screenTransversal
    (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    IsCompl (L.lightlikeTransversal x)
      (LinearMap.range (mfderiv I' I ι x).toLinearMap ⊔ L.screenTransversal x) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext w; simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hN, hTZ⟩ ↦ ?_, fun h ↦ h ▸ ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩
    rcases Submodule.mem_sup.mp hTZ with ⟨_, ⟨v, rfl⟩, Z, hZ, hsum⟩
    have heq : mfderiv I' I ι x 0 + w + 0 = mfderiv I' I ι x v + 0 + Z := by simpa using hsum.symm
    exact (L.decomp_unique hN (Submodule.zero_mem _) (Submodule.zero_mem _) hZ heq).2.1
  · rw [← sup_assoc, sup_comm (L.lightlikeTransversal x), sup_assoc,
      (L.isCompl_tangent_transversal x).sup_eq_top]

/-- `S(T_x N^⊥)` is complementary to `dι(T_x N) ⊕ ltr(T_x N)` in `T_{ι(x)} M`. -/
theorem isCompl_screenTransversal_tangent_sup_ltr
    (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    IsCompl (L.screenTransversal x)
      (LinearMap.range (mfderiv I' I ι x).toLinearMap ⊔ L.lightlikeTransversal x) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext w; simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hZ, hTN⟩ ↦ ?_, fun h ↦ h ▸ ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩
    rcases Submodule.mem_sup.mp hTN with ⟨_, ⟨v, rfl⟩, N₁, hN₁, hsum⟩
    have heq : mfderiv I' I ι x 0 + 0 + w = mfderiv I' I ι x v + N₁ + 0 := by simpa using hsum.symm
    exact (L.decomp_unique (Submodule.zero_mem _) hN₁ hZ (Submodule.zero_mem _) heq).2.2
  · rw [sup_comm, sup_assoc, (L.isCompl_tangent_transversal x).sup_eq_top]

/-- Tangential range projection `T_{ι(x)} M →ₗ[ℝ] dι(T_x N)` along `tr(T_x N)`. -/
def tanRangeProj (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    TangentSpace I (ι x) →ₗ[ℝ] LinearMap.range (mfderiv I' I ι x).toLinearMap :=
  Submodule.projectionOnto (LinearMap.range (mfderiv I' I ι x).toLinearMap)
    (L.lightlikeTransversal x ⊔ L.screenTransversal x)
    (L.isCompl_tangent_transversal x)

/-- Tangential projection `tanProj : T_{ι(x)} M →ₗ[ℝ] T_x N` pulling back `tanRangeProj` along
the injective differential `dι_x`. -/
def tanProj (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    TangentSpace I (ι x) →ₗ[ℝ] TangentSpace I' x :=
  (LinearEquiv.ofInjective (mfderiv I' I ι x).toLinearMap (L.mfderiv_injective x)).symm.comp
    (L.tanRangeProj x)

/-- Lightlike transversal projection `L_proj : T_{ι(x)} M →ₗ[ℝ] ltr(T_x N)`. -/
def ltrProj (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    TangentSpace I (ι x) →ₗ[ℝ] L.lightlikeTransversal x :=
  Submodule.projectionOnto (L.lightlikeTransversal x)
    (LinearMap.range (mfderiv I' I ι x).toLinearMap ⊔ L.screenTransversal x)
    (L.isCompl_ltr_tangent_sup_screenTransversal x)

/-- Screen transversal projection `S_proj : T_{ι(x)} M →ₗ[ℝ] S(T_x N^⊥)`. -/
def screenTransvProj (L : LightlikeSubmanifold (I' := I') g ι) (x : N) :
    TangentSpace I (ι x) →ₗ[ℝ] L.screenTransversal x :=
  Submodule.projectionOnto (L.screenTransversal x)
    (LinearMap.range (mfderiv I' I ι x).toLinearMap ⊔ L.lightlikeTransversal x)
    (L.isCompl_screenTransversal_tangent_sup_ltr x)

@[simp] theorem mfderiv_tanProj (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) (w : TangentSpace I (ι x)) :
    mfderiv I' I ι x (L.tanProj x w) = (L.tanRangeProj x w : TangentSpace I (ι x)) := by
  simp only [tanProj, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact congrArg Subtype.val ((LinearEquiv.ofInjective (mfderiv I' I ι x).toLinearMap
    (L.mfderiv_injective x)).apply_symm_apply (L.tanRangeProj x w))

@[simp] theorem tanProj_mfderiv (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) (v : TangentSpace I' x) : L.tanProj x (mfderiv I' I ι x v) = v := by
  apply L.mfderiv_injective x; rw [L.mfderiv_tanProj]
  exact congrArg Subtype.val
    (Submodule.projectionOnto_apply_of_mem_left (L.isCompl_tangent_transversal x) ⟨v, rfl⟩)

@[simp] theorem ltrProj_mfderiv (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) (v : TangentSpace I' x) :
    (L.ltrProj x (mfderiv I' I ι x v) : TangentSpace I (ι x)) = 0 :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_right
    (L.isCompl_ltr_tangent_sup_screenTransversal x) ⟨_, Submodule.mem_sup_left ⟨v, rfl⟩⟩)

@[simp] theorem screenTransvProj_mfderiv (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) (v : TangentSpace I' x) :
    (L.screenTransvProj x (mfderiv I' I ι x v) : TangentSpace I (ι x)) = 0 :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_right
    (L.isCompl_screenTransversal_tangent_sup_ltr x) ⟨_, Submodule.mem_sup_left ⟨v, rfl⟩⟩)

@[simp] theorem tanProj_of_mem_ltr (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {N₁ : TangentSpace I (ι x)} (hN : N₁ ∈ L.lightlikeTransversal x) :
    L.tanProj x N₁ = 0 := by
  apply L.mfderiv_injective x; rw [L.mfderiv_tanProj, map_zero]
  exact congrArg Subtype.val (Submodule.projectionOnto_apply_right
    (L.isCompl_tangent_transversal x) ⟨N₁, Submodule.mem_sup_left hN⟩)

@[simp] theorem ltrProj_of_mem_ltr (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {N₁ : TangentSpace I (ι x)} (hN : N₁ ∈ L.lightlikeTransversal x) :
    (L.ltrProj x N₁ : TangentSpace I (ι x)) = N₁ :=
  congrArg Subtype.val
    (Submodule.projectionOnto_apply_of_mem_left (L.isCompl_ltr_tangent_sup_screenTransversal x) hN)

@[simp] theorem screenTransvProj_of_mem_ltr (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {N₁ : TangentSpace I (ι x)} (hN : N₁ ∈ L.lightlikeTransversal x) :
    (L.screenTransvProj x N₁ : TangentSpace I (ι x)) = 0 :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_right
    (L.isCompl_screenTransversal_tangent_sup_ltr x) ⟨N₁, Submodule.mem_sup_right hN⟩)

@[simp] theorem tanProj_of_mem_screenTransversal (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {Z : TangentSpace I (ι x)} (hZ : Z ∈ L.screenTransversal x) :
    L.tanProj x Z = 0 := by
  apply L.mfderiv_injective x; rw [L.mfderiv_tanProj, map_zero]
  exact congrArg Subtype.val (Submodule.projectionOnto_apply_right
    (L.isCompl_tangent_transversal x) ⟨Z, Submodule.mem_sup_right hZ⟩)

@[simp] theorem ltrProj_of_mem_screenTransversal (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {Z : TangentSpace I (ι x)} (hZ : Z ∈ L.screenTransversal x) :
    (L.ltrProj x Z : TangentSpace I (ι x)) = 0 :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_right
    (L.isCompl_ltr_tangent_sup_screenTransversal x) ⟨Z, Submodule.mem_sup_right hZ⟩)

@[simp] theorem screenTransvProj_of_mem_screenTransversal (L : LightlikeSubmanifold (I' := I') g ι)
    (x : N) {Z : TangentSpace I (ι x)} (hZ : Z ∈ L.screenTransversal x) :
    (L.screenTransvProj x Z : TangentSpace I (ι x)) = Z :=
  congrArg Subtype.val
    (Submodule.projectionOnto_apply_of_mem_left (L.isCompl_screenTransversal_tangent_sup_ltr x) hZ)

/-- **Ambient tangent decomposition**: every ambient tangent vector
`w ∈ T_{ι(x)} M` decomposes uniquely as `dι_x(tanProj w) + ltrProj w + screenTransvProj w`. -/
theorem eq_mfderiv_tanProj_add_ltrProj_add_screenTransvProj
    (L : LightlikeSubmanifold (I' := I') g ι) (x : N) (w : TangentSpace I (ι x)) :
    w = mfderiv I' I ι x (L.tanProj x w) +
      (L.ltrProj x w : TangentSpace I (ι x)) +
      (L.screenTransvProj x w : TangentSpace I (ι x)) := by
  have hmem : w ∈ LinearMap.range (mfderiv I' I ι x).toLinearMap ⊔
      (L.lightlikeTransversal x ⊔ L.screenTransversal x) :=
    (L.isCompl_tangent_transversal x).sup_eq_top ▸ trivial
  rcases Submodule.mem_sup.mp hmem with ⟨_, ⟨v, rfl⟩, tr, htr, rfl⟩
  rcases Submodule.mem_sup.mp htr with ⟨N₁, hN₁, Z₁, hZ₁, rfl⟩
  simp [L.tanProj_of_mem_ltr x hN₁, L.tanProj_of_mem_screenTransversal x hZ₁,
    L.ltrProj_of_mem_ltr x hN₁, L.ltrProj_of_mem_screenTransversal x hZ₁,
    L.screenTransvProj_of_mem_ltr x hN₁, L.screenTransvProj_of_mem_screenTransversal x hZ₁,
    add_assoc]

end LightlikeSubmanifold

/-! ### 3. Four Classes of Lightlike Submanifolds -/

section LightlikeClasses

variable {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ι : N → M}

/-- A lightlike submanifold is **proper lightlike** if both `S(TN)` and `S(TN^⊥)` are nontrivial
at every point. -/
def IsSLightlike (L : LightlikeSubmanifold (I' := I') g ι) : Prop :=
  ∀ x : N, Nontrivial (L.screen x) ∧ Nontrivial (L.screenTransversal x)

/-- A lightlike submanifold is **coisotropic** if `S(TN^⊥) = {0}` and `S(TN)` is nontrivial at
every point. -/
def IsCoisotropic (L : LightlikeSubmanifold (I' := I') g ι) : Prop :=
  ∀ x : N, L.screenTransversal x = ⊥ ∧ Nontrivial (L.screen x)

/-- A lightlike submanifold is **isotropic** if `S(TN) = {0}` and `S(TN^⊥)` is nontrivial at
every point. -/
def IsIsotropic (L : LightlikeSubmanifold (I' := I') g ι) : Prop :=
  ∀ x : N, L.screen x = ⊥ ∧ Nontrivial (L.screenTransversal x)

/-- A lightlike submanifold is **totally lightlike** if `S(TN) = {0}` and `S(TN^⊥) = {0}` at
every point. -/
def IsTotallyLightlike (L : LightlikeSubmanifold (I' := I') g ι) : Prop :=
  ∀ x : N, L.screen x = ⊥ ∧ L.screenTransversal x = ⊥

theorem IsIsotropic.tangent_eq_rad {L : LightlikeSubmanifold (I' := I') g ι}
    (h : IsIsotropic L) (x : N) : radicalDistribution (I' := I') g ι x = ⊤ := by
  have hc := L.isCompl_rad_screen x; rw [(h x).1] at hc
  simpa using hc.sup_eq_top

theorem IsTotallyLightlike.tangent_eq_rad {L : LightlikeSubmanifold (I' := I') g ι}
    (h : IsTotallyLightlike L) (x : N) : radicalDistribution (I' := I') g ι x = ⊤ := by
  have hc := L.isCompl_rad_screen x; rw [(h x).1] at hc
  simpa using hc.sup_eq_top

theorem IsCoisotropic.normal_eq_rad {L : LightlikeSubmanifold (I' := I') g ι}
    (h : IsCoisotropic L) (x : N) :
    Submodule.map (mfderiv I' I ι x).toLinearMap (radicalDistribution (I' := I') g ι x) =
      normalSubspace (I' := I') g ι x := by
  simpa [(h x).1] using L.sup_rad_screenTransversal_eq_normal x

end LightlikeClasses

/-! ### 4. Gauss--Weingarten Calculus on Lightlike Submanifolds -/

section GaussWeingarten

variable [IsManifold I' ∞ N]
  {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)} {ι : N → M}

/-- Ambient covariant differentiation along a smooth map `ι : N → M` compatible with `(M, g)`
and its Levi-Civita connection `cov`. -/
structure AmbientDerivAlong
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ι : N → M) where
  /-- Covariant derivative `∇̄_X U` of an ambient section `U` along `ι` in direction `X`. -/
  deriv : (Π x : N, TangentSpace I (ι x)) → (Π x : N, TangentSpace I' x) →
    Π x : N, TangentSpace I (ι x)
  /-- `ℝ`-linearity in the differentiated section. -/
  deriv_add : ∀ (U V : Π x : N, TangentSpace I (ι x)) (X : Π x : N, TangentSpace I' x) (x : N),
    deriv (U + V) X x = deriv U X x + deriv V X x
  /-- Scalar homogeneity in the differentiated section. -/
  deriv_smul : ∀ (c : ℝ) (U : Π x : N, TangentSpace I (ι x))
    (X : Π x : N, TangentSpace I' x) (x : N),
    deriv (c • U) X x = c • deriv U X x
  /-- Tensoriality (`ℝ`-linearity) in the direction field `X`. -/
  deriv_dir_add : ∀ (U : Π x : N, TangentSpace I (ι x))
    (X Y : Π x : N, TangentSpace I' x) (x : N),
    deriv U (X + Y) x = deriv U X x + deriv U Y x
  deriv_dir_smul : ∀ (c : ℝ) (U : Π x : N, TangentSpace I (ι x))
    (X : Π x : N, TangentSpace I' x) (x : N),
    deriv U (c • X) x = c • deriv U X x
  /-- Agreement with the ambient connection `cov` on locally extended ambient vector fields. -/
  deriv_comp_eq : ∀ {x : N} {U : Π y : N, TangentSpace I (ι y)}
    {U_ext : Π z : M, TangentSpace I z},
    MDiffAt (T% U_ext) (ι x) → (∀ᶠ y in 𝓝 x, U y = U_ext (ι y)) →
      ∀ X : Π y : N, TangentSpace I' y,
        deriv U X x = cov U_ext (ι x) (mfderiv I' I ι x (X x))
  /-- Metric compatibility `X(g(U, V)) = g(∇̄_X U, V) + g(U, ∇̄_X V)` along `ι` for locally
  extendable sections. -/
  metric_compat : ∀ {x : N} {U V : Π y : N, TangentSpace I (ι y)},
    (∃ U_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% U_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, U y = U_ext (ι y)) →
    (∃ V_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% V_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, V y = V_ext (ι y)) →
    ∀ X : Π y : N, TangentSpace I' y,
      mvfderiv I' (fun y ↦ g (ι y) (U y) (V y)) x (X x) =
        g (ι x) (deriv U X x) (V x) + g (ι x) (U x) (deriv V X x)
  /-- Torsion-freeness `∇̄_X (dι Y) - ∇̄_Y (dι X) = dι [X, Y]` along `ι`. -/
  torsion_free : ∀ {x : N} {X Y : Π y : N, TangentSpace I' y},
    MDiffAt (T% X) x → MDiffAt (T% Y) x →
      deriv (fun y ↦ mfderiv I' I ι y (Y y)) X x -
        deriv (fun y ↦ mfderiv I' I ι y (X y)) Y x =
      mfderiv I' I ι x (mlieBracket I' X Y x)

/-- The **Gauss--Weingarten package** of a lightlike submanifold `L` equipped with an ambient
covariant derivative `Damb` along `ι`, defining `∇`, `h^l`, `h^s`, `h`, `A_N`, `∇^l`, `D^s`,
`A_Z`, `D^l`, `∇^s`, `∇^*`, `h^*`, `A^*_ξ`, and `∇^{*t}` directly by direct-sum projection. -/
structure LightlikeGaussWeingarten
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {ι : N → M}
    (L : LightlikeSubmanifold (I' := I') g ι)
    (Damb : AmbientDerivAlong (I' := I') g cov ι) where
  /-- Pushforward of a tangent vector field `Y` on `N` to `TM|_N`. -/
  push : (Π x : N, TangentSpace I' x) → Π x : N, TangentSpace I (ι x) :=
    fun Y x ↦ mfderiv I' I ι x (Y x)

namespace LightlikeGaussWeingarten

variable {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {L : LightlikeSubmanifold (I' := I') g ι}
  {Damb : AmbientDerivAlong (I' := I') g cov ι}

/-- Induced linear connection `∇_X Y` on `N`. -/
def inducedConn (_GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I' x :=
  L.tanProj x (Damb.deriv (fun y ↦ mfderiv I' I ι y (Y y)) X x)

/-- Lightlike second fundamental form `h^l(X, Y) ∈ ltr(T_x N)`. -/
def hL (_GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I (ι x) :=
  L.ltrProj x (Damb.deriv (fun y ↦ mfderiv I' I ι y (Y y)) X x)

/-- Screen second fundamental form `h^s(X, Y) ∈ S(T_x N^⊥)`. -/
def hS (_GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I (ι x) :=
  L.screenTransvProj x (Damb.deriv (fun y ↦ mfderiv I' I ι y (Y y)) X x)

/-- Total second fundamental form `h(X, Y) = h^l(X, Y) + h^s(X, Y) ∈ tr(T_x N)`. -/
def secondFF (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I (ι x) :=
  GW.hL X Y x + GW.hS X Y x

/-- Lightlike shape operator `A_N X ∈ T_x N` for `N ∈ Γ(ltr(TN))`. -/
def shapeLtr (_GW : LightlikeGaussWeingarten cov L Damb)
    (N_sec : Π x : N, TangentSpace I (ι x))
    (X : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I' x :=
  -L.tanProj x (Damb.deriv N_sec X x)

/-- Lightlike transversal connection `∇^l_X N ∈ ltr(T_x N)`. -/
def connLtr (_GW : LightlikeGaussWeingarten cov L Damb)
    (N_sec : Π x : N, TangentSpace I (ι x))
    (X : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I (ι x) :=
  L.ltrProj x (Damb.deriv N_sec X x)

/-- Transversal operator `D^s(X, N) ∈ S(T_x N^⊥)`. -/
def mixedTransvDS (_GW : LightlikeGaussWeingarten cov L Damb)
    (X : Π x : N, TangentSpace I' x)
    (N_sec : Π x : N, TangentSpace I (ι x)) (x : N) : TangentSpace I (ι x) :=
  L.screenTransvProj x (Damb.deriv N_sec X x)

/-- Screen transversal shape operator `A_Z X ∈ T_x N` for `Z ∈ Γ(S(TN^⊥))`. -/
def shapeScreen (_GW : LightlikeGaussWeingarten cov L Damb)
    (Z_sec : Π x : N, TangentSpace I (ι x))
    (X : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I' x :=
  -L.tanProj x (Damb.deriv Z_sec X x)

/-- Transversal operator `D^l(X, Z) ∈ ltr(T_x N)`. -/
def mixedTransvDL (_GW : LightlikeGaussWeingarten cov L Damb)
    (X : Π x : N, TangentSpace I' x)
    (Z_sec : Π x : N, TangentSpace I (ι x)) (x : N) : TangentSpace I (ι x) :=
  L.ltrProj x (Damb.deriv Z_sec X x)

/-- Screen transversal connection `∇^s_X Z ∈ S(T_x N^⊥)`. -/
def connScreen (_GW : LightlikeGaussWeingarten cov L Damb)
    (Z_sec : Π x : N, TangentSpace I (ι x))
    (X : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I (ι x) :=
  L.screenTransvProj x (Damb.deriv Z_sec X x)

/-- Induced screen connection `∇^*_X (QY) ∈ S(T_x N)`. -/
def screenConn (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I' x :=
  L.screenProj x (GW.inducedConn X (fun y ↦ (L.screenProj y (Y y) : TangentSpace I' y)) x)

/-- Screen second fundamental form `h^*(X, QY) ∈ Rad(T_x N)`. -/
def screenSecondFF (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I' x :=
  L.radProj x (GW.inducedConn X (fun y ↦ (L.screenProj y (Y y) : TangentSpace I' y)) x)

/-- Radical shape operator `A^*_ξ X ∈ S(T_x N)` for `ξ ∈ Γ(Rad(TN))`. -/
def radShape (GW : LightlikeGaussWeingarten cov L Damb)
    (ξ : Π x : N, TangentSpace I' x)
    (X : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I' x :=
  -L.screenProj x (GW.inducedConn X ξ x)

/-- Radical transversal connection `∇^{*t}_X ξ ∈ Rad(T_x N)`. -/
def radTransvConn (GW : LightlikeGaussWeingarten cov L Damb)
    (ξ : Π x : N, TangentSpace I' x)
    (X : Π x : N, TangentSpace I' x) (x : N) : TangentSpace I' x :=
  L.radProj x (GW.inducedConn X ξ x)

@[simp] theorem hL_mem_ltr (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) :
    GW.hL X Y x ∈ L.lightlikeTransversal x := (L.ltrProj x _).2

@[simp] theorem hS_mem_screenTransversal (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) :
    GW.hS X Y x ∈ L.screenTransversal x := (L.screenTransvProj x _).2

@[simp] theorem connLtr_mem_ltr (GW : LightlikeGaussWeingarten cov L Damb)
    (N_sec : Π x : N, TangentSpace I (ι x)) (X : Π x : N, TangentSpace I' x) (x : N) :
    GW.connLtr N_sec X x ∈ L.lightlikeTransversal x := (L.ltrProj x _).2

@[simp] theorem mixedTransvDS_mem_screenTransversal (GW : LightlikeGaussWeingarten cov L Damb)
    (X : Π x : N, TangentSpace I' x) (N_sec : Π x : N, TangentSpace I (ι x)) (x : N) :
    GW.mixedTransvDS X N_sec x ∈ L.screenTransversal x := (L.screenTransvProj x _).2

@[simp] theorem mixedTransvDL_mem_ltr (GW : LightlikeGaussWeingarten cov L Damb)
    (X : Π x : N, TangentSpace I' x) (Z_sec : Π x : N, TangentSpace I (ι x)) (x : N) :
    GW.mixedTransvDL X Z_sec x ∈ L.lightlikeTransversal x := (L.ltrProj x _).2

@[simp] theorem connScreen_mem_screenTransversal (GW : LightlikeGaussWeingarten cov L Damb)
    (Z_sec : Π x : N, TangentSpace I (ι x)) (X : Π x : N, TangentSpace I' x) (x : N) :
    GW.connScreen Z_sec X x ∈ L.screenTransversal x := (L.screenTransvProj x _).2

@[simp] theorem screenConn_mem_screen (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) :
    GW.screenConn X Y x ∈ L.screen x := (L.screenProj x _).2

theorem screenSecondFF_mem_rad (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) :
    GW.screenSecondFF X Y x ∈ radicalDistribution (I' := I') g ι x := (L.radProj x _).2

@[simp] theorem radShape_mem_screen (GW : LightlikeGaussWeingarten cov L Damb)
    (ξ X : Π x : N, TangentSpace I' x) (x : N) :
    GW.radShape ξ X x ∈ L.screen x := Submodule.neg_mem _ (L.screenProj x _).2

theorem radTransvConn_mem_rad (GW : LightlikeGaussWeingarten cov L Damb)
    (ξ X : Π x : N, TangentSpace I' x) (x : N) :
    GW.radTransvConn ξ X x ∈ radicalDistribution (I' := I') g ι x := (L.radProj x _).2

/-- **Gauss formula**: `∇̄_X (dι Y) = dι(∇_X Y) + h^l(X, Y) + h^s(X, Y)`. -/
theorem gauss_formula (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) :
    Damb.deriv (fun y ↦ mfderiv I' I ι y (Y y)) X x =
      mfderiv I' I ι x (GW.inducedConn X Y x) + GW.hL X Y x + GW.hS X Y x :=
  L.eq_mfderiv_tanProj_add_ltrProj_add_screenTransvProj x _

/-- **Weingarten formula along `ltr(TN)`**: `∇̄_X N = -dι(A_N X) + ∇^l_X N + D^s(X, N)`. -/
theorem weingarten_ltr (GW : LightlikeGaussWeingarten cov L Damb)
    (N_sec : Π x : N, TangentSpace I (ι x)) (X : Π x : N, TangentSpace I' x) (x : N) :
    Damb.deriv N_sec X x =
      -(mfderiv I' I ι x (GW.shapeLtr N_sec X x)) +
        GW.connLtr N_sec X x + GW.mixedTransvDS X N_sec x := by
  simpa only [shapeLtr, connLtr, mixedTransvDS, map_neg, neg_neg] using
    L.eq_mfderiv_tanProj_add_ltrProj_add_screenTransvProj x (Damb.deriv N_sec X x)

/-- **Weingarten formula along `S(TN^⊥)`**: `∇̄_X Z = -dι(A_Z X) + D^l(X, Z) + ∇^s_X Z`. -/
theorem weingarten_screenTransversal (GW : LightlikeGaussWeingarten cov L Damb)
    (Z_sec : Π x : N, TangentSpace I (ι x)) (X : Π x : N, TangentSpace I' x) (x : N) :
    Damb.deriv Z_sec X x =
      -(mfderiv I' I ι x (GW.shapeScreen Z_sec X x)) +
        GW.mixedTransvDL X Z_sec x + GW.connScreen Z_sec X x := by
  simpa only [shapeScreen, mixedTransvDL, connScreen, map_neg, neg_neg] using
    L.eq_mfderiv_tanProj_add_ltrProj_add_screenTransvProj x (Damb.deriv Z_sec X x)

/-- **Screen Gauss formula**: `∇_X (Q Y) = ∇^*_X (Q Y) + h^*(X, Q Y)`. -/
theorem screen_gauss (GW : LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) :
    GW.inducedConn X (fun y ↦ (L.screenProj y (Y y) : TangentSpace I' y)) x =
      GW.screenConn X Y x + GW.screenSecondFF X Y x := by
  rw [add_comm]; exact (L.radProj_add_screenProj x _).symm

/-- **Radical Weingarten formula**: `∇_X ξ = -A^*_ξ X + ∇^{*t}_X ξ`. -/
theorem rad_weingarten (GW : LightlikeGaussWeingarten cov L Damb)
    (ξ X : Π x : N, TangentSpace I' x) (x : N) :
    GW.inducedConn X ξ x = -GW.radShape ξ X x + GW.radTransvConn ξ X x := by
  simp only [radShape, radTransvConn, neg_neg]; rw [add_comm]
  exact (L.radProj_add_screenProj x _).symm

private theorem torsion_decomp (GW : LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y : Π x : N, TangentSpace I' x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    (GW.inducedConn X Y x - GW.inducedConn Y X x = mlieBracket I' X Y x) ∧
      (GW.hL X Y x - GW.hL Y X x = 0) ∧
      (GW.hS X Y x - GW.hS Y X x = 0) := by
  have htf := Damb.torsion_free hX hY
  rw [GW.gauss_formula X Y x, GW.gauss_formula Y X x] at htf
  have hdiff : mfderiv I' I ι x (GW.inducedConn X Y x - GW.inducedConn Y X x) +
      (GW.hL X Y x - GW.hL Y X x) + (GW.hS X Y x - GW.hS Y X x) =
      mfderiv I' I ι x (mlieBracket I' X Y x) + 0 + 0 := by
    rw [map_sub]
    calc mfderiv I' I ι x (GW.inducedConn X Y x) - mfderiv I' I ι x (GW.inducedConn Y X x) +
          (GW.hL X Y x - GW.hL Y X x) + (GW.hS X Y x - GW.hS Y X x)
        = (mfderiv I' I ι x (GW.inducedConn X Y x) + GW.hL X Y x + GW.hS X Y x) -
            (mfderiv I' I ι x (GW.inducedConn Y X x) + GW.hL Y X x + GW.hS Y X x) := by abel
      _ = mfderiv I' I ι x (mlieBracket I' X Y x) + 0 + 0 := by rw [htf, add_zero, add_zero]
  exact L.decomp_unique (Submodule.sub_mem _ (GW.hL_mem_ltr X Y x) (GW.hL_mem_ltr Y X x))
    (Submodule.zero_mem _)
    (Submodule.sub_mem _ (GW.hS_mem_screenTransversal X Y x) (GW.hS_mem_screenTransversal Y X x))
    (Submodule.zero_mem _) hdiff

/-- **Torsion-freeness of the induced connection `∇`**: `∇_X Y - ∇_Y X = [X, Y]`. -/
theorem inducedConn_sub_inducedConn_eq_mlieBracket (GW : LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y : Π x : N, TangentSpace I' x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    GW.inducedConn X Y x - GW.inducedConn Y X x = mlieBracket I' X Y x :=
  (GW.torsion_decomp hX hY).1

/-- **Symmetry of `h^l`** for differentiable vector fields `X, Y`. -/
theorem hL_symm (GW : LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y : Π x : N, TangentSpace I' x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    GW.hL X Y x = GW.hL Y X x :=
  sub_eq_zero.mp (GW.torsion_decomp hX hY).2.1

/-- **Symmetry of `h^s`** for differentiable vector fields `X, Y`. -/
theorem hS_symm (GW : LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y : Π x : N, TangentSpace I' x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    GW.hS X Y x = GW.hS Y X x :=
  sub_eq_zero.mp (GW.torsion_decomp hX hY).2.2

/-- **Non-metricity identity**:
`(∇_X ρ)(Y, Z) = g(h^l(X, Y), dι Z) + g(h^l(X, Z), dι Y)`. -/
theorem non_metricity_identity (GW : LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y Z : Π y : N, TangentSpace I' y}
    (hY : ∃ Y_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y))
    (hZ : ∃ Z_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Z_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Z y) = Z_ext (ι y)) :
    mvfderiv I' (fun y ↦ inducedMetric (I' := I') g ι y (Y y) (Z y)) x (X x) -
      inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (Z x) -
      inducedMetric (I' := I') g ι x (Y x) (GW.inducedConn X Z x) =
      g (ι x) (GW.hL X Y x) (mfderiv I' I ι x (Z x)) +
        g (ι x) (GW.hL X Z x) (mfderiv I' I ι x (Y x)) := by
  have hm := Damb.metric_compat hY hZ X
  rw [GW.gauss_formula X Y x, GW.gauss_formula X Z x] at hm
  have hY_ortho : g (ι x) (GW.hS X Y x) (mfderiv I' I ι x (Z x)) = 0 :=
    L.screenTransversal_le_normal x (GW.hS_mem_screenTransversal X Y x) (Z x)
  have hZ_ortho : g (ι x) (mfderiv I' I ι x (Y x)) (GW.hS X Z x) = 0 := by
    rw [g.apply_comm]
    exact L.screenTransversal_le_normal x (GW.hS_mem_screenTransversal X Z x) (Y x)
  simp only [inducedMetric_apply, map_add, add_apply, hY_ortho, hZ_ortho, add_zero] at hm ⊢
  rw [g.apply_comm (ι x) (mfderiv I' I ι x (Y x)) (GW.hL X Z x)] at hm
  linarith

/-- **Fundamental identity (Eq. 7 of Duggal--Bejancu)**:
`g(h^s(X, Y), Z) + g(dι Y, D^l(X, Z)) = ρ(A_Z X, Y)`. -/
theorem eq7_identity (GW : LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y : Π y : N, TangentSpace I' y} {Z_sec : Π y : N, TangentSpace I (ι y)}
    (hY : ∃ Y_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y))
    (hZ : ∃ Z_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Z_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, Z_sec y = Z_ext (ι y))
    (hZ_mem : ∀ y, Z_sec y ∈ L.screenTransversal y) :
    g (ι x) (GW.hS X Y x) (Z_sec x) +
      g (ι x) (mfderiv I' I ι x (Y x)) (GW.mixedTransvDL X Z_sec x) =
      inducedMetric (I' := I') g ι x (GW.shapeScreen Z_sec X x) (Y x) := by
  have h0 : (fun y ↦ g (ι y) (mfderiv I' I ι y (Y y)) (Z_sec y)) = fun _ ↦ 0 := by
    ext y
    rw [g.apply_comm]
    exact L.screenTransversal_le_normal y (hZ_mem y) (Y y)
  have hm := Damb.metric_compat hY hZ X
  rw [h0, mvfderiv_const, zero_apply,
    GW.gauss_formula X Y x, GW.weingarten_screenTransversal Z_sec X x] at hm
  have h1 : g (ι x) (mfderiv I' I ι x (GW.inducedConn X Y x)) (Z_sec x) = 0 := by
    rw [g.apply_comm]
    exact L.screenTransversal_le_normal x (hZ_mem x) _
  have h2 : g (ι x) (GW.hL X Y x) (Z_sec x) = 0 :=
    L.ortho_ltr_screenTransversal x (GW.hL_mem_ltr X Y x) (hZ_mem x)
  have h3 : g (ι x) (mfderiv I' I ι x (Y x)) (GW.connScreen Z_sec X x) = 0 := by
    rw [g.apply_comm]
    exact L.screenTransversal_le_normal x (GW.connScreen_mem_screenTransversal Z_sec X x) _
  simp only [map_add, map_neg, add_apply, h1, h2, h3, zero_add, add_zero] at hm
  have hsymm : g (ι x) (mfderiv I' I ι x (Y x)) (mfderiv I' I ι x (GW.shapeScreen Z_sec X x)) =
      inducedMetric (I' := I') g ι x (GW.shapeScreen Z_sec X x) (Y x) :=
    g.apply_comm (ι x) _ _
  linarith

/-- **Fundamental identity (Eq. 8, first part)**:
`g(h^l(X, Q Y), ξ) = ρ(A^*_ξ X, Q Y)`. -/
theorem eq8_rad_identity (GW : LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y ξ : Π y : N, TangentSpace I' y}
    (hQY : ∃ QY_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% QY_ext) (ι x) ∧
        ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (L.screenProj y (Y y)) = QY_ext (ι y))
    (hξ : ∃ ξ_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% ξ_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (ξ y) = ξ_ext (ι y))
    (hξ_mem : ∀ y, ξ y ∈ radicalDistribution (I' := I') g ι y) :
    g (ι x) (GW.hL X (fun y ↦ (L.screenProj y (Y y) : TangentSpace I' y)) x)
      (mfderiv I' I ι x (ξ x)) =
      inducedMetric (I' := I') g ι x (GW.radShape ξ X x) (L.screenProj x (Y x)) := by
  have h0 : (fun y ↦ g (ι y) (mfderiv I' I ι y (L.screenProj y (Y y)))
      (mfderiv I' I ι y (ξ y))) = fun _ ↦ 0 := by
    ext y
    rw [g.apply_comm]
    exact (mem_radicalDistribution_iff g ι y (ξ y)).mp (hξ_mem y) _
  have hm := Damb.metric_compat hQY hξ X
  rw [h0, mvfderiv_const, zero_apply,
    GW.gauss_formula X (fun y ↦ (L.screenProj y (Y y) : TangentSpace I' y)) x,
    GW.gauss_formula X ξ x, GW.rad_weingarten ξ X x] at hm
  have h1 : g (ι x) (mfderiv I' I ι x
      (GW.inducedConn X (fun y ↦ (L.screenProj y (Y y) : TangentSpace I' y)) x))
      (mfderiv I' I ι x (ξ x)) = 0 := by
    rw [g.apply_comm]
    exact (mem_radicalDistribution_iff g ι x (ξ x)).mp (hξ_mem x) _
  have h2 : g (ι x) (GW.hS X (fun y ↦ (L.screenProj y (Y y) : TangentSpace I' y)) x)
      (mfderiv I' I ι x (ξ x)) = 0 :=
    L.screenTransversal_le_normal x (GW.hS_mem_screenTransversal _ _ x) _
  have h3 : g (ι x) (mfderiv I' I ι x (L.screenProj x (Y x)))
      (mfderiv I' I ι x (GW.radTransvConn ξ X x)) = 0 := by
    rw [g.apply_comm]
    exact (mem_radicalDistribution_iff g ι x _).mp (GW.radTransvConn_mem_rad ξ X x) _
  have h4 : g (ι x) (mfderiv I' I ι x (L.screenProj x (Y x))) (GW.hS X ξ x) = 0 := by
    rw [g.apply_comm]
    exact L.screenTransversal_le_normal x (GW.hS_mem_screenTransversal X ξ x) _
  have h5 : g (ι x) (mfderiv I' I ι x (L.screenProj x (Y x))) (GW.hL X ξ x) = 0 := by
    rw [g.apply_comm]
    exact L.ortho_ltr_screen x (GW.hL_mem_ltr X ξ x) (L.screenProj x (Y x)).2
  simp only [map_add, map_neg, add_apply,
    h1, h2, h3, h4, h5, zero_add, add_zero] at hm
  have hsymm : g (ι x) (mfderiv I' I ι x (L.screenProj x (Y x)))
      (mfderiv I' I ι x (GW.radShape ξ X x)) =
      inducedMetric (I' := I') g ι x (GW.radShape ξ X x) (L.screenProj x (Y x)) :=
    g.apply_comm (ι x) _ _
  linarith

/-- **Radical parallelism criterion (Duggal--Bejancu Theorem 4.1, part 1)**: `∇_X Y ∈ Rad(TN)`
for all differentiable `Y ∈ Γ(Rad(TN))` if and only if `h^l(X, Z) = 0` for all differentiable
`Z ∈ Γ(S(TN))`. -/
theorem rad_parallel_iff_hL_screen_eq_zero (GW : LightlikeGaussWeingarten cov L Damb) (x : N)
    (hdiff : ∀ (Y : Π y : N, TangentSpace I' y), MDiffAt (T% Y) x →
      ∃ Y_ext : Π z : M, TangentSpace I z,
        MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y))
    (hrad_ext : ∀ ξ₀ ∈ radicalDistribution (I' := I') g ι x, ∃ Y : Π y : N, TangentSpace I' y,
      MDiffAt (T% Y) x ∧ (∀ y, Y y ∈ radicalDistribution (I' := I') g ι y) ∧ Y x = ξ₀)
    (hscr_ext : ∀ w₀ ∈ L.screen x, ∃ Z : Π y : N, TangentSpace I' y,
      MDiffAt (T% Z) x ∧ (∀ y, Z y ∈ L.screen y) ∧ Z x = w₀) :
    (∀ (X Y : Π y : N, TangentSpace I' y), MDiffAt (T% X) x → MDiffAt (T% Y) x →
      (∀ y, Y y ∈ radicalDistribution (I' := I') g ι y) →
        GW.inducedConn X Y x ∈ radicalDistribution (I' := I') g ι x) ↔
      (∀ (X Z : Π y : N, TangentSpace I' y), MDiffAt (T% X) x → MDiffAt (T% Z) x →
        (∀ y, Z y ∈ L.screen y) → GW.hL X Z x = 0) := by
  have hkey (X Y Z : Π y : N, TangentSpace I' y) (hYd : MDiffAt (T% Y) x) (hZd : MDiffAt (T% Z) x)
      (hY : ∀ y, Y y ∈ radicalDistribution (I' := I') g ι y) (hZ : ∀ y, Z y ∈ L.screen y) :
      inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (Z x) +
        g (ι x) (mfderiv I' I ι x (Y x)) (GW.hL X Z x) = 0 := by
    have h0 : (fun y ↦ inducedMetric (I' := I') g ι y (Y y) (Z y)) = fun _ ↦ 0 :=
      funext fun y ↦ (mem_radicalDistribution_iff g ι y (Y y)).mp (hY y) (Z y)
    have hnm := GW.non_metricity_identity (X := X) (Y := Y) (Z := Z) (hdiff Y hYd) (hdiff Z hZd)
    have hYZ : inducedMetric (I' := I') g ι x (Y x) (GW.inducedConn X Z x) = 0 :=
      (mem_radicalDistribution_iff g ι x (Y x)).mp (hY x) _
    have hLZ : g (ι x) (GW.hL X Y x) (mfderiv I' I ι x (Z x)) = 0 :=
      L.ortho_ltr_screen x (GW.hL_mem_ltr X Y x) (hZ x)
    rw [h0, mvfderiv_const, zero_apply, zero_sub, hYZ, sub_zero, hLZ, zero_add, g.apply_comm] at hnm
    linarith
  refine ⟨fun hrad X Z hXd hZd hZ ↦ ?_, fun hhL X Y hXd hYd hY ↦ ?_⟩
  · refine L.nondegenerate_rad_ltr_right x (GW.hL_mem_ltr X Z x) fun ξ₀ hξ₀ ↦ ?_
    rcases hrad_ext ξ₀ hξ₀ with ⟨Y, hYd, hYm, hYx⟩
    have h1 := hkey X Y Z hYd hZd hYm hZ
    have h2 : inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (Z x) = 0 :=
      (mem_radicalDistribution_iff g ι x _).mp (hrad X Y hXd hYd hYm) (Z x)
    rwa [h2, zero_add, hYx] at h1
  · rw [mem_radicalDistribution_iff]; intro W
    rcases hscr_ext (L.screenProj x W : TangentSpace I' x) (L.screenProj x W).2 with
      ⟨Z, hZd, hZm, hZx⟩
    have h1 := hkey X Y Z hYd hZd hY hZm
    rw [hhL X Z hXd hZd hZm, map_zero, add_zero, hZx] at h1
    have hradW : inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (L.radProj x W) = 0 := by
      rw [(inducedMetric_symm g ι x).eq]
      exact (mem_radicalDistribution_iff g ι x _).mp (L.radProj x W).2 _
    rw [← L.radProj_add_screenProj x W, map_add, hradW, h1, add_zero]

private theorem hL_eq_zero_of_rad_pairing_antisymm (GW : LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y : Π y : N, TangentSpace I' y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hstep : ∀ ζ₀ ∈ radicalDistribution (I' := I') g ι x,
      ∃ Z : Π y : N, TangentSpace I' y, MDiffAt (T% Z) x ∧ Z x = ζ₀ ∧
        (g (ι x) (GW.hL X Y x) (mfderiv I' I ι x (Z x)) +
          g (ι x) (GW.hL X Z x) (mfderiv I' I ι x (Y x)) = 0) ∧
        (g (ι x) (GW.hL Z X x) (mfderiv I' I ι x (Y x)) +
          g (ι x) (GW.hL Z Y x) (mfderiv I' I ι x (X x)) = 0) ∧
        (g (ι x) (GW.hL Y Z x) (mfderiv I' I ι x (X x)) +
          g (ι x) (GW.hL Y X x) (mfderiv I' I ι x (Z x)) = 0)) :
    GW.hL X Y x = 0 := by
  refine L.nondegenerate_rad_ltr_right x (GW.hL_mem_ltr X Y x) fun ζ₀ hζ₀ ↦ ?_
  rcases hstep ζ₀ hζ₀ with ⟨Z, hZ, hZx, e1, e2, e3⟩
  rw [GW.hL_symm hX hZ] at e1; rw [GW.hL_symm hZ hY] at e2; rw [GW.hL_symm hY hX] at e3
  rw [← hZx, g.apply_comm]; linarith

/-- **Vanishing of `h^l` on radical vector fields**: for any differentiable sections
`ξ, η ∈ Γ(Rad(TN))`, `h^l(ξ, η) = 0`. -/
theorem hL_eq_zero_on_rad (GW : LightlikeGaussWeingarten cov L Damb) (x : N)
    (hdiff : ∀ (Y : Π y : N, TangentSpace I' y), MDiffAt (T% Y) x →
      ∃ Y_ext : Π z : M, TangentSpace I z,
        MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y))
    (hrad_ext : ∀ ξ₀ ∈ radicalDistribution (I' := I') g ι x, ∃ Y : Π y : N, TangentSpace I' y,
      MDiffAt (T% Y) x ∧ (∀ y, Y y ∈ radicalDistribution (I' := I') g ι y) ∧ Y x = ξ₀)
    {ξ η : Π y : N, TangentSpace I' y} (hξ : MDiffAt (T% ξ) x) (hη : MDiffAt (T% η) x)
    (hξ_mem : ∀ y, ξ y ∈ radicalDistribution (I' := I') g ι y)
    (hη_mem : ∀ y, η y ∈ radicalDistribution (I' := I') g ι y) : GW.hL ξ η x = 0 := by
  have hanti (A B C : Π y : N, TangentSpace I' y) (hB : MDiffAt (T% B) x) (hC : MDiffAt (T% C) x)
      (hBm : ∀ y, B y ∈ radicalDistribution (I' := I') g ι y)
      (hCm : ∀ y, C y ∈ radicalDistribution (I' := I') g ι y) :
      g (ι x) (GW.hL A B x) (mfderiv I' I ι x (C x)) +
        g (ι x) (GW.hL A C x) (mfderiv I' I ι x (B x)) = 0 := by
    have h0 : (fun y ↦ inducedMetric (I' := I') g ι y (B y) (C y)) = fun _ ↦ 0 :=
      funext fun y ↦ (mem_radicalDistribution_iff g ι y (B y)).mp (hBm y) (C y)
    have hnm := GW.non_metricity_identity (X := A) (Y := B) (Z := C) (hdiff B hB) (hdiff C hC)
    have h1 : inducedMetric (I' := I') g ι x (GW.inducedConn A B x) (C x) = 0 := by
      rw [(inducedMetric_symm g ι x).eq]
      exact (mem_radicalDistribution_iff g ι x (C x)).mp (hCm x) _
    have h2 : inducedMetric (I' := I') g ι x (B x) (GW.inducedConn A C x) = 0 :=
      (mem_radicalDistribution_iff g ι x (B x)).mp (hBm x) _
    rw [h0, mvfderiv_const, zero_apply, h1, h2] at hnm; linarith
  refine GW.hL_eq_zero_of_rad_pairing_antisymm hξ hη fun ζ₀ hζ₀ ↦ ?_
  rcases hrad_ext ζ₀ hζ₀ with ⟨ζ, hζ, hζm, hζx⟩
  exact ⟨ζ, hζ, hζx, hanti ξ η ζ hη hζ hη_mem hζm, hanti ζ ξ η hξ hη hξ_mem hη_mem,
    hanti η ζ ξ hζ hξ hζm hξ_mem⟩

/-- **Metricity characterization (Duggal--Bejancu Theorem 4.1)**: `∇` is compatible with the
degenerate induced metric `ρ` at `x` iff `h^l` vanishes on all differentiable vector fields. -/
theorem isMetricConnection_iff_hL_eq_zero (GW : LightlikeGaussWeingarten cov L Damb) (x : N)
    (hdiff : ∀ (Y : Π y : N, TangentSpace I' y), MDiffAt (T% Y) x →
      ∃ Y_ext : Π z : M, TangentSpace I z,
        MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y)) :
    (∀ X Y Z : Π y : N, TangentSpace I' y,
      MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      mvfderiv I' (fun y ↦ inducedMetric (I' := I') g ι y (Y y) (Z y)) x (X x) =
        inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (Z x) +
          inducedMetric (I' := I') g ι x (Y x) (GW.inducedConn X Z x)) ↔
      (∀ X Y : Π y : N, TangentSpace I' y,
        MDiffAt (T% X) x → MDiffAt (T% Y) x → GW.hL X Y x = 0) := by
  refine ⟨fun hmet X Y hX hY ↦ ?_, fun hhL X Y Z hX hY hZ ↦ ?_⟩
  · have hanti (A B C : Π y : N, TangentSpace I' y)
        (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) (hC : MDiffAt (T% C) x) :
        g (ι x) (GW.hL A B x) (mfderiv I' I ι x (C x)) +
          g (ι x) (GW.hL A C x) (mfderiv I' I ι x (B x)) = 0 := by
      linarith [GW.non_metricity_identity (X := A) (Y := B) (Z := C) (hdiff B hB) (hdiff C hC),
        hmet A B C hA hB hC]
    refine GW.hL_eq_zero_of_rad_pairing_antisymm hX hY fun ξ₀ _ ↦ ?_
    have hZ : MDiffAt (T% (extend E' ξ₀)) x := mdifferentiableAt_extend I' E' ξ₀
    exact ⟨extend E' ξ₀, hZ, extend_apply_self E' ξ₀, hanti X Y _ hX hY hZ,
      hanti _ X Y hZ hX hY, hanti Y _ X hY hZ hX⟩
  · have h1 := GW.non_metricity_identity (X := X) (Y := Y) (Z := Z) (hdiff Y hY) (hdiff Z hZ)
    simp only [hhL X Y hX hY, hhL X Z hX hZ, map_zero, zero_apply, add_zero] at h1; linarith

/-- **Radical parallelism vs. vanishing of `h^l` (Duggal--Bejancu Theorem 4.1)**: `Rad(TN)` is
parallel with respect to `∇` at `x` iff `h^l` vanishes on all differentiable vector fields. -/
theorem rad_parallel_iff_hL_eq_zero (GW : LightlikeGaussWeingarten cov L Damb) (x : N)
    (hdiff : ∀ (Y : Π y : N, TangentSpace I' y), MDiffAt (T% Y) x →
      ∃ Y_ext : Π z : M, TangentSpace I z,
        MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y))
    (hrad_ext : ∀ ξ₀ ∈ radicalDistribution (I' := I') g ι x, ∃ Y : Π y : N, TangentSpace I' y,
      MDiffAt (T% Y) x ∧ (∀ y, Y y ∈ radicalDistribution (I' := I') g ι y) ∧ Y x = ξ₀)
    (hscr_ext : ∀ w₀ ∈ L.screen x, ∃ Z : Π y : N, TangentSpace I' y,
      MDiffAt (T% Z) x ∧ (∀ y, Z y ∈ L.screen y) ∧ Z x = w₀) :
    (∀ (X Y : Π y : N, TangentSpace I' y), MDiffAt (T% X) x → MDiffAt (T% Y) x →
      (∀ y, Y y ∈ radicalDistribution (I' := I') g ι y) →
        GW.inducedConn X Y x ∈ radicalDistribution (I' := I') g ι x) ↔
      (∀ X Y : Π y : N, TangentSpace I' y,
        MDiffAt (T% X) x → MDiffAt (T% Y) x → GW.hL X Y x = 0) := by
  have hcongr_l {X₁ X₂ Y : Π y : N, TangentSpace I' y} (hY : MDiffAt (T% Y) x)
      (hXeq : X₁ x = X₂ x) : GW.hL X₁ Y x = GW.hL X₂ Y x := by
    rcases hdiff Y hY with ⟨Y_ext, hYe, hYev⟩; simp only [hL, Damb.deriv_comp_eq hYe hYev, hXeq]
  have hadd_l (X₁ X₂ Y : Π y : N, TangentSpace I' y) :
      GW.hL (X₁ + X₂) Y x = GW.hL X₁ Y x + GW.hL X₂ Y x := by
    simp only [hL, Damb.deriv_dir_add, map_add, Submodule.coe_add]
  have hadd_r (X Y₁ Y₂ : Π y : N, TangentSpace I' y) :
      GW.hL X (Y₁ + Y₂) x = GW.hL X Y₁ x + GW.hL X Y₂ x := by
    have hf : (fun y ↦ mfderiv I' I ι y ((Y₁ + Y₂) y)) =
        (fun y ↦ mfderiv I' I ι y (Y₁ y)) + (fun y ↦ mfderiv I' I ι y (Y₂ y)) :=
      funext fun y ↦ by simp only [Pi.add_apply, map_add]
    simp only [hL, hf, Damb.deriv_add, map_add, Submodule.coe_add]
  refine ⟨fun hrad X Y hX hY ↦ ?_, fun hhL ↦
    (GW.rad_parallel_iff_hL_screen_eq_zero x hdiff hrad_ext hscr_ext).mpr
      fun X Z hX hZ _ ↦ hhL X Z hX hZ⟩
  have hscr := (GW.rad_parallel_iff_hL_screen_eq_zero x hdiff hrad_ext hscr_ext).mp hrad
  rcases hrad_ext _ (L.radProj x (X x)).2 with ⟨Xr, hXr, hXrm, hXrx⟩
  rcases hscr_ext _ (L.screenProj x (X x)).2 with ⟨Xs, hXs, hXsm, hXsx⟩
  rcases hrad_ext _ (L.radProj x (Y x)).2 with ⟨Yr, hYr, hYrm, hYrx⟩
  rcases hscr_ext _ (L.screenProj x (Y x)).2 with ⟨Ys, hYs, hYsm, hYsx⟩
  have hX' := mdifferentiableAt_add_section hXr hXs
  have hY' := mdifferentiableAt_add_section hYr hYs
  calc GW.hL X Y x = GW.hL (Xr + Xs) Y x := hcongr_l hY (by simp [hXrx, hXsx])
    _ = GW.hL Y (Xr + Xs) x := GW.hL_symm hX' hY
    _ = GW.hL (Yr + Ys) (Xr + Xs) x := hcongr_l hX' (by simp [hYrx, hYsx])
    _ = GW.hL (Xr + Xs) (Yr + Ys) x := GW.hL_symm hY' hX'
    _ = GW.hL Xr Yr x + GW.hL Xr Ys x + (GW.hL Xs Yr x + GW.hL Xs Ys x) := by
          rw [hadd_l, hadd_r, hadd_r]
    _ = 0 := by
          rw [GW.hL_eq_zero_on_rad x hdiff hrad_ext hXr hYr hXrm hYrm, hscr Xr Ys hXr hYs hYsm,
            GW.hL_symm hXs hYr, hscr Yr Xs hYr hXs hXsm, hscr Xs Ys hXs hYs hYsm]; simp

/-- **Metricity vs. radical parallelism (Duggal--Bejancu Theorem 4.1)**: `∇` is compatible with
`ρ` at `x` iff `Rad(TN)` is parallel with respect to `∇` at `x`. -/
theorem isMetricConnection_iff_rad_parallel (GW : LightlikeGaussWeingarten cov L Damb) (x : N)
    (hdiff : ∀ (Y : Π y : N, TangentSpace I' y), MDiffAt (T% Y) x →
      ∃ Y_ext : Π z : M, TangentSpace I z,
        MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y))
    (hrad_ext : ∀ ξ₀ ∈ radicalDistribution (I' := I') g ι x, ∃ Y : Π y : N, TangentSpace I' y,
      MDiffAt (T% Y) x ∧ (∀ y, Y y ∈ radicalDistribution (I' := I') g ι y) ∧ Y x = ξ₀)
    (hscr_ext : ∀ w₀ ∈ L.screen x, ∃ Z : Π y : N, TangentSpace I' y,
      MDiffAt (T% Z) x ∧ (∀ y, Z y ∈ L.screen y) ∧ Z x = w₀) :
    (∀ X Y Z : Π y : N, TangentSpace I' y,
      MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      mvfderiv I' (fun y ↦ inducedMetric (I' := I') g ι y (Y y) (Z y)) x (X x) =
        inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (Z x) +
          inducedMetric (I' := I') g ι x (Y x) (GW.inducedConn X Z x)) ↔
      (∀ (X Y : Π y : N, TangentSpace I' y), MDiffAt (T% X) x → MDiffAt (T% Y) x →
        (∀ y, Y y ∈ radicalDistribution (I' := I') g ι y) →
          GW.inducedConn X Y x ∈ radicalDistribution (I' := I') g ι x) :=
  (GW.isMetricConnection_iff_hL_eq_zero x hdiff).trans
    (GW.rad_parallel_iff_hL_eq_zero x hdiff hrad_ext hscr_ext).symm

/-- **Vanishing of `h^l` implies metricity of `∇` and parallelism of `Rad(TN)`**
(Duggal--Bejancu Theorem 4.1, sufficiency direction). -/
theorem isMetricConnection_of_hL_eq_zero (GW : LightlikeGaussWeingarten cov L Damb) (x : N)
    (hdiff : ∀ (Y : Π y : N, TangentSpace I' y), MDiffAt (T% Y) x →
      ∃ Y_ext : Π z : M, TangentSpace I z,
        MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y))
    (hrad_ext : ∀ ξ₀ ∈ radicalDistribution (I' := I') g ι x, ∃ Y : Π y : N, TangentSpace I' y,
      MDiffAt (T% Y) x ∧ (∀ y, Y y ∈ radicalDistribution (I' := I') g ι y) ∧ Y x = ξ₀)
    (hscr_ext : ∀ w₀ ∈ L.screen x, ∃ Z : Π y : N, TangentSpace I' y,
      MDiffAt (T% Z) x ∧ (∀ y, Z y ∈ L.screen y) ∧ Z x = w₀)
    (hhL : ∀ X Y : Π y : N, TangentSpace I' y,
      MDiffAt (T% X) x → MDiffAt (T% Y) x → GW.hL X Y x = 0) :
    (∀ X Y Z : Π y : N, TangentSpace I' y,
      MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      mvfderiv I' (fun y ↦ inducedMetric (I' := I') g ι y (Y y) (Z y)) x (X x) =
        inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (Z x) +
          inducedMetric (I' := I') g ι x (Y x) (GW.inducedConn X Z x)) ∧
      (∀ (X Y : Π y : N, TangentSpace I' y), MDiffAt (T% X) x → MDiffAt (T% Y) x →
        (∀ y, Y y ∈ radicalDistribution (I' := I') g ι y) →
          GW.inducedConn X Y x ∈ radicalDistribution (I' := I') g ι x) :=
  ⟨(GW.isMetricConnection_iff_hL_eq_zero x hdiff).mpr hhL,
    (GW.rad_parallel_iff_hL_eq_zero x hdiff hrad_ext hscr_ext).mpr hhL⟩

end LightlikeGaussWeingarten
end GaussWeingarten
end LightlikeDefs

/-! ### 5. Flat Indefinite Kaehler Models and Witnesses -/

section FlatWitness

/-- A constant continuous symmetric nondegenerate bilinear form `B` on a normed space `V` defines
a smooth nondegenerate pseudo-Riemannian metric on the model manifold `V`. -/
def constNondegenerateMetric {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB_symm : B.toBilinForm.IsSymm)
    (hB_nondeg : B.toBilinForm.Nondegenerate) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, V)) (M := V) where
  toContMDiffSection :=
    let B' (y : V) : TangentSpace 𝓘(ℝ, V) y →L[ℝ] TangentSpace 𝓘(ℝ, V) y →L[ℝ] ℝ := B
    ⟨B', fun x ↦ by
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id, ?_⟩
      have hsymm (y v : V) :
          (trivializationAt V (fun z : V ↦ TangentSpace 𝓘(ℝ, V) z) x).symm y v = v := by
        have hmem : y ∈ (trivializationAt V (fun z : V ↦ TangentSpace 𝓘(ℝ, V) z) x).baseSet := by
          simp [TangentBundle.trivializationAt_baseSet]
        rw [← Trivialization.symmL_apply (R := ℝ) _ hmem, TangentBundle.symmL_model_space]; rfl
      have hcoord : (fun y : V ↦ ContinuousLinearMap.inCoordinates V (TangentSpace 𝓘(ℝ, V))
          (V →L[ℝ] ℝ) (fun z : V ↦ TangentSpace 𝓘(ℝ, V) z →L[ℝ] ℝ) x y x y (B' y)) = fun _ ↦ B := by
        funext y; ext u v
        rw [← TauCeti.Manifold.tangentBilinFormInCoordinates_def (I := 𝓘(ℝ, V)) (M := V) x y (B' y),
          TauCeti.Manifold.tangentBilinFormInCoordinates_apply (I := 𝓘(ℝ, V)) (M := V) x (x := y)
            (by simp [TangentBundle.trivializationAt_baseSet]) (B' y) u v, hsymm, hsymm]; rfl
      rw [hcoord]; exact contMDiffAt_const⟩
  symm _ := hB_symm
  nondegenerate _ := hB_nondeg

@[simp] theorem constNondegenerateMetric_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB_symm : B.toBilinForm.IsSymm)
    (hB_nondeg : B.toBilinForm.Nondegenerate) (x u v : V) :
    constNondegenerateMetric B hB_symm hB_nondeg x u v = B u v := rfl

/-- On a finite-dimensional real normed space `V`, the Levi-Civita connection of a constant
nondegenerate metric agrees with ordinary Fréchet differentiation on differentiable fields. -/
theorem constNondegenerateMetric_leviCivitaConnection_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB_symm : B.toBilinForm.IsSymm)
    (hB_nondeg : B.toBilinForm.Nondegenerate)
    {x : V} {Y : Π y : V, TangentSpace 𝓘(ℝ, V) y} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace 𝓘(ℝ, V) x) :
    (constNondegenerateMetric B hB_symm hB_nondeg).leviCivitaConnection Y x u =
      fderiv ℝ (fun y : V ↦ (Y y : V)) x u := by
  let g := constNondegenerateMetric B hB_symm hB_nondeg
  let uV : V := u
  let W : V → V := fun y ↦ Y y
  have hY' : DifferentiableAt ℝ W x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hY
  let Cu : Π y : V, TangentSpace 𝓘(ℝ, V) y := fun _ ↦ uV
  have hCu : MDiffAt (T% Cu) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const uV)
  exact sub_eq_zero.mp (hB_nondeg.1 _ fun w ↦ by
    let Cw : Π y : V, TangentSpace 𝓘(ℝ, V) y := fun _ ↦ w
    have hCw : MDiffAt (T% Cw) x :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const w)
    have hkos := g.two_apply_leviCivitaConnection_eq_koszul (X := Cu) (Y := Y) (Z := Cw) hCu hY hCw
    rw [g.koszul_apply] at hkos
    have hfd_r : mvfderiv 𝓘(ℝ, V) (fun y : V ↦ B (W y) w) x uV = B (fderiv ℝ W x uV) w := by
      rw [mvfderiv_eq_fderiv]
      exact congrArg (fun f : V →L[ℝ] ℝ ↦ f uV)
        ((B.flip w).hasFDerivAt.comp x hY'.hasFDerivAt).fderiv
    have hfd_l : mvfderiv 𝓘(ℝ, V) (fun y : V ↦ B uV (W y)) x w = B uV (fderiv ℝ W x w) := by
      rw [mvfderiv_eq_fderiv]
      exact congrArg (fun f : V →L[ℝ] ℝ ↦ f w) ((B uV).hasFDerivAt.comp x hY'.hasFDerivAt).fderiv
    have hfd_c : mvfderiv 𝓘(ℝ, V) (fun _ : V ↦ B w uV) x (W x) = 0 := by
      rw [mvfderiv_const, zero_apply]
    have hb1 : B (mlieBracket 𝓘(ℝ, V) Cu Y x : V) w = B (fderiv ℝ W x uV) w :=
      congrArg (fun v : V ↦ B v w) (mlieBracket_const_left_model_space uV Y x)
    have hb2 : B (mlieBracket 𝓘(ℝ, V) Cu Cw x : V) (W x) = 0 := by
      have h0 : (mlieBracket 𝓘(ℝ, V) Cu Cw x : V) = (0 : V) := mlieBracket_const_model_space uV w x
      rw [h0, map_zero, zero_apply]
    have hb3 : B (mlieBracket 𝓘(ℝ, V) Y Cw x : V) uV = -B (fderiv ℝ W x w) uV := by
      have h3 : (mlieBracket 𝓘(ℝ, V) Y Cw x : V) = -(fderiv ℝ W x w : V) :=
        mlieBracket_const_right_model_space Y w x
      rw [h3, map_neg, neg_apply]
    let L : V := g.leviCivitaConnection Y x u
    change 2 * B L w = mvfderiv 𝓘(ℝ, V) (fun y : V ↦ B (W y) w) x uV +
      mvfderiv 𝓘(ℝ, V) (fun _ : V ↦ B w uV) x (W x) -
      mvfderiv 𝓘(ℝ, V) (fun y : V ↦ B uV (W y)) x w +
      B (mlieBracket 𝓘(ℝ, V) Cu Y x : V) w - B (mlieBracket 𝓘(ℝ, V) Cu Cw x : V) (W x) -
      B (mlieBracket 𝓘(ℝ, V) Y Cw x : V) uV at hkos
    rw [hfd_r, hfd_l, hfd_c, hb1, hb2, hb3] at hkos
    have hsym : B (fderiv ℝ W x w) uV = B uV (fderiv ℝ W x w) := hB_symm.eq _ _
    change B (L - fderiv ℝ W x uV) w = 0; rw [map_sub, sub_apply]; linarith)

/-- Any constant Hermitian linear complex structure `(B, J₀)` on a finite-dimensional real normed
space `V` yields a genuine flat indefinite Kaehler manifold with respect to its Levi-Civita
connection. -/
theorem isIndefiniteKaehler_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB_symm : B.toBilinForm.IsSymm)
    (hB_nondeg : B.toBilinForm.Nondegenerate) (J₀ : V →L[ℝ] V) (hJ₀ : ∀ v, J₀ (J₀ v) = -v)
    (hHerm : ∀ u v : V, B (J₀ u) (J₀ v) = B u v) :
    IsIndefiniteKaehler (constNondegenerateMetric B hB_symm hB_nondeg)
      (constNondegenerateMetric B hB_symm hB_nondeg).leviCivitaConnection
      (TauCeti.SmoothAlmostComplexStructure.const J₀ hJ₀) where
  hermitian x u v := by
    rw [TauCeti.SmoothAlmostComplexStructure.const_apply J₀ hJ₀ x u,
      TauCeti.SmoothAlmostComplexStructure.const_apply J₀ hJ₀ x v]
    exact hHerm u v
  parallel_J {x} {X Y} _ hY := by
    let W : V → V := fun y ↦ Y y
    have hY' : DifferentiableAt ℝ W x :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hY
    have hJY := (TauCeti.SmoothAlmostComplexStructure.const J₀ hJ₀).mdifferentiableAt_apply hY
    rw [constNondegenerateMetric_leviCivitaConnection_apply B hB_symm hB_nondeg hJY (X x),
      constNondegenerateMetric_leviCivitaConnection_apply B hB_symm hB_nondeg hY (X x)]
    have hfun : (fun y : V ↦ (TauCeti.SmoothAlmostComplexStructure.const J₀ hJ₀ y (Y y) : V)) =
        J₀ ∘ W := funext fun y ↦ TauCeti.SmoothAlmostComplexStructure.const_apply J₀ hJ₀ y (Y y)
    have hcomp := (J₀.hasFDerivAt.comp x hY'.hasFDerivAt).fderiv
    rw [hfun, hcomp, TauCeti.SmoothAlmostComplexStructure.const_apply]; rfl

/-- The negative-definite bilinear form `((x₁, y₁), (x₂, y₂)) ↦ -x₁ * x₂ - y₁ * y₂` on `ℝ × ℝ`. -/
def negPlaneBilin : LinearMap.BilinForm ℝ (ℝ × ℝ) where
  toFun u := ⟨⟨fun v ↦ -u.1 * v.1 - u.2 * v.2, fun _ _ ↦ by simp; ring⟩, fun _ _ ↦ by simp; ring⟩
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp; ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp; ring

theorem negPlaneBilin_isSymm : negPlaneBilin.IsSymm := ⟨fun _ _ ↦ by simp [negPlaneBilin]; ring⟩

theorem negPlaneBilin_nondegenerate : negPlaneBilin.Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro u hu; have h1 := hu (1, 0); have h2 := hu (0, 1)
  simp only [negPlaneBilin, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
  apply Prod.ext <;> simp <;> linarith

/-- Continuous bilinear form version of `negPlaneBilin` on `ℝ × ℝ`. -/
def negPlaneCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap (negPlaneBilin u)
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [negPlaneBilin]; ring
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [negPlaneBilin] }

@[simp] theorem negPlaneCLM_apply (u v : ℝ × ℝ) : negPlaneCLM u v = -u.1 * v.1 - u.2 * v.2 := rfl

/-- The flat negative-definite smooth nondegenerate metric on `ℝ × ℝ` induced by
`negPlaneBilin`. -/
def negPlaneMetric :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) :=
  constNondegenerateMetric negPlaneCLM negPlaneBilin_isSymm negPlaneBilin_nondegenerate

/-- **Negative-definite flat Kaehler model**: `(ℝ × ℝ, negPlaneMetric)` with the standard product
complex structure `(x, y) ↦ (-y, x)` satisfies `IsIndefiniteKaehler`. -/
theorem isIndefiniteKaehler_negPlane :
    IsIndefiniteKaehler negPlaneMetric negPlaneMetric.leviCivitaConnection
      (TauCeti.SmoothAlmostComplexStructure.product ℝ) := by
  let Jp : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hJp : ∀ v : ℝ × ℝ, Jp (Jp v) = -v := fun v ↦ by ext <;> simp [Jp]
  have heq : TauCeti.SmoothAlmostComplexStructure.product ℝ =
      TauCeti.SmoothAlmostComplexStructure.const Jp hJp :=
    TauCeti.SmoothAlmostComplexStructure.ext fun x v ↦ by
      let v' : ℝ × ℝ := v
      exact (TauCeti.SmoothAlmostComplexStructure.product_apply x v').trans
        (TauCeti.SmoothAlmostComplexStructure.const_apply Jp hJp x v').symm
  rw [heq]
  exact isIndefiniteKaehler_const negPlaneCLM negPlaneBilin_isSymm negPlaneBilin_nondegenerate
    Jp hJp fun u v ↦ by simp [Jp, negPlaneCLM_apply]; ring

/-- Constant bilinear form `-p₀ q₀ - p₁ q₁ + p₂ q₂ + p₃ q₃` on `EuclideanSpace ℝ (Fin 4)`. -/
def stdIndefiniteBilin : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  let B₀ : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 4)) :=
    { toFun := fun p ↦ ⟨⟨fun q ↦ -p 0 * q 0 - p 1 * q 1 + p 2 * q 2 + p 3 * q 3,
        fun _ _ ↦ by simp; ring⟩, fun _ _ ↦ by simp; ring⟩
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring }
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ LinearMap.toContinuousLinearMap (B₀ p)
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [B₀]; ring
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [B₀] }

@[simp] theorem stdIndefiniteBilin_apply (p q : EuclideanSpace ℝ (Fin 4)) :
    stdIndefiniteBilin p q = -p 0 * q 0 - p 1 * q 1 + p 2 * q 2 + p 3 * q 3 := rfl

theorem stdIndefiniteBilin_isSymm : stdIndefiniteBilin.toBilinForm.IsSymm :=
  ⟨fun _ _ ↦ by simp [stdIndefiniteBilin_apply]; ring⟩

theorem stdIndefiniteBilin_nondegenerate : stdIndefiniteBilin.toBilinForm.Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro p hp
  have h0 := hp (EuclideanSpace.single 0 1); have h1 := hp (EuclideanSpace.single 1 1)
  have h2 := hp (EuclideanSpace.single 2 1); have h3 := hp (EuclideanSpace.single 3 1)
  simp [stdIndefiniteBilin_apply] at h0 h1 h2 h3
  ext i; fin_cases i <;> simp <;> linarith

/-- The canonical flat signature-`(2, 2)` smooth nondegenerate metric on
`ℝ⁴₂ = EuclideanSpace ℝ (Fin 4)`. -/
def stdIndefiniteMetric :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)) :=
  constNondegenerateMetric stdIndefiniteBilin stdIndefiniteBilin_isSymm
    stdIndefiniteBilin_nondegenerate

@[simp] theorem stdIndefiniteMetric_apply (x p q : EuclideanSpace ℝ (Fin 4)) :
    stdIndefiniteMetric x p q = -p 0 * q 0 - p 1 * q 1 + p 2 * q 2 + p 3 * q 3 := rfl

/-- `stdIndefiniteMetric` is genuinely indefinite: at every point it admits both timelike
(`g(u, u) < 0`) and spacelike (`g(v, v) > 0`) tangent vectors. -/
theorem stdIndefiniteMetric_indefinite (x : EuclideanSpace ℝ (Fin 4)) :
    ∃ u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x,
      stdIndefiniteMetric x u u < 0 ∧ 0 < stdIndefiniteMetric x v v := by
  refine ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 2 1, ?_, ?_⟩ <;>
    simp [stdIndefiniteMetric_apply]

/-- Linear complex structure `(x₀, x₁, x₂, x₃) ↦ (-x₁, x₀, -x₃, x₂)` on
`EuclideanSpace ℝ (Fin 4)`. -/
def stdIndefiniteJ₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![-p 1, p 0, -p 3, p 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

@[simp] theorem stdIndefiniteJ₀_apply (p : EuclideanSpace ℝ (Fin 4)) :
    stdIndefiniteJ₀ p = (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![-p 1, p 0, -p 3, p 2] := rfl

/-- Constant smooth almost complex structure `(x₀, x₁, x₂, x₃) ↦ (-x₁, x₀, -x₃, x₂)` on
`EuclideanSpace ℝ (Fin 4)`. -/
def stdIndefiniteJ : TauCeti.SmoothAlmostComplexStructure
    𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) :=
  TauCeti.SmoothAlmostComplexStructure.const stdIndefiniteJ₀ fun p ↦ by
    ext i; fin_cases i <;> simp

/-- **Positive witness**: `stdIndefiniteJ₀` is `stdIndefiniteBilin`-Hermitian
(`B(J₀ u, J₀ v) = B(u, v)`) on `ℝ⁴₂`. -/
theorem stdIndefiniteBilin_hermitian_stdIndefiniteJ₀ (p q : EuclideanSpace ℝ (Fin 4)) :
    stdIndefiniteBilin (stdIndefiniteJ₀ p) (stdIndefiniteJ₀ q) = stdIndefiniteBilin p q := by
  simp [stdIndefiniteBilin_apply, stdIndefiniteJ₀_apply]; ring

/-- The canonical flat signature-`(2, 2)` indefinite Kaehler pair `(g, J)` on
`ℝ⁴₂ = EuclideanSpace ℝ (Fin 4)`. -/
def stdIndefiniteKaehlerPair :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)) ×
      TauCeti.SmoothAlmostComplexStructure
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) :=
  (stdIndefiniteMetric, stdIndefiniteJ)

/-- The Levi-Civita connection of `stdIndefiniteKaehlerPair.1` satisfies
`IsLeviCivitaConnection`. -/
theorem isLeviCivitaConnection_stdIndefiniteKaehlerPair :
    stdIndefiniteKaehlerPair.1.IsLeviCivitaConnection
      stdIndefiniteKaehlerPair.1.leviCivitaConnection :=
  stdIndefiniteKaehlerPair.1.isLeviCivitaConnection_leviCivitaConnection

/-- **Positive indefinite Kaehler model witness**: `stdIndefiniteKaehlerPair` on `ℝ⁴₂` satisfies
`IsIndefiniteKaehler` with respect to its Levi-Civita connection. -/
theorem isIndefiniteKaehler_stdIndefiniteKaehlerPair :
    IsIndefiniteKaehler stdIndefiniteKaehlerPair.1
      stdIndefiniteKaehlerPair.1.leviCivitaConnection stdIndefiniteKaehlerPair.2 :=
  isIndefiniteKaehler_const stdIndefiniteBilin stdIndefiniteBilin_isSymm
    stdIndefiniteBilin_nondegenerate stdIndefiniteJ₀ (fun p ↦ by ext i; fin_cases i <;> simp)
    stdIndefiniteBilin_hermitian_stdIndefiniteJ₀

/-- Plane-swapping linear complex structure `(x₀, x₁, x₂, x₃) ↦ (-x₂, -x₃, x₀, x₁)` on
`EuclideanSpace ℝ (Fin 4)`. -/
def stdAntiHermitianJ₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![-p 2, -p 3, p 0, p 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

@[simp] theorem stdAntiHermitianJ₀_apply (p : EuclideanSpace ℝ (Fin 4)) :
    stdAntiHermitianJ₀ p = (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![-p 2, -p 3, p 0, p 1] := rfl

/-- Constant smooth almost complex structure `(x₀, x₁, x₂, x₃) ↦ (-x₂, -x₃, x₀, x₁)` on
`EuclideanSpace ℝ (Fin 4)`, which swaps the timelike and spacelike coordinate planes. -/
def stdAntiHermitianJ : TauCeti.SmoothAlmostComplexStructure
    𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) :=
  TauCeti.SmoothAlmostComplexStructure.const stdAntiHermitianJ₀ fun p ↦ by
    ext i; fin_cases i <;> simp

/-- **Negative witness**: swapping the two coordinate planes via
`(x₀, x₁, x₂, x₃) ↦ (-x₂, -x₃, x₀, x₁)` satisfies `(J'₀)² = -Id` on `ℝ⁴₂`
but breaks metric compatibility `B(J'₀ u, J'₀ v) = B(u, v)`. -/
theorem not_stdIndefiniteBilin_hermitian_antiHermitian :
    ∃ J'₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4),
      (∀ p, J'₀ (J'₀ p) = -p) ∧
      ¬ ∀ p q, stdIndefiniteBilin (J'₀ p) (J'₀ q) = stdIndefiniteBilin p q := by
  refine ⟨stdAntiHermitianJ₀, fun p ↦ by ext i; fin_cases i <;> simp, fun hH ↦ ?_⟩
  have h := hH (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  simp [stdAntiHermitianJ₀_apply, stdIndefiniteBilin_apply] at h; norm_num at h

/-- **Negative indefinite Kaehler witness**: `stdAntiHermitianJ` on `ℝ⁴₂` cannot make
`(stdIndefiniteKaehlerPair.1, cov, stdAntiHermitianJ)` an indefinite Kaehler manifold for any
covariant derivative `cov`. -/
theorem not_isIndefiniteKaehler_antiHermitian
    (cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x)) :
    ¬ IsIndefiniteKaehler stdIndefiniteKaehlerPair.1 cov stdAntiHermitianJ := by
  intro hK
  have h := hK.hermitian (0 : EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  simp only [stdIndefiniteKaehlerPair, stdIndefiniteMetric_apply, stdAntiHermitianJ,
    TauCeti.SmoothAlmostComplexStructure.const_apply] at h
  simp [stdAntiHermitianJ₀_apply] at h; norm_num at h

end FlatWitness

end PseudoRiemannian
