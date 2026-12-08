module

public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.ONeill.Isometry
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import TauCeti.Geometry.Manifold.Distribution.Kernel
import TauCeti.Geometry.Manifold.Riemannian.Submersion.Connection
import TauCeti.Geometry.Manifold.Riemannian.Submersion.Integrability
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# O'Neill's Horizontal Curvature Equations and the Gray–O'Neill Formula

Let $f : (M, g_M) \to (N, g_N)$ be a smooth Riemannian submersion between finite-dimensional
smooth Riemannian manifolds, with vertical distribution $\mathcal{V}_x = \ker(df_x)$, horizontal
distribution $\mathcal{H}_x = (\ker(df_x))^\perp$, isometric horizontal lift
$\mathsf{L}_x : T_{f(x)} N \to \mathcal{H}_x$, and O'Neill horizontal integrability tensor $A$.

Complementing `TauCeti.Geometry.Manifold.Riemannian.Submersion.Curvature` (which provides
`TauCeti.IsRiemannianSubmersion.starProjection_orthogonal_ker_curvatureTensor_horizontalLift`,
`TauCeti.IsRiemannianSubmersion.inner_curvatureTensor_self_of_mem_orthogonal_ker`, and
`TauCeti.IsRiemannianSubmersion.sectionalCurvature_horizontalLift_le`), this module establishes:

1. **Covariant derivative and Lie bracket decompositions on basic horizontal lifts** and
   **O'Neill's horizontal $(0, 4)$ curvature equations**, expressing
   $\mathrm{Rm}_x^M(\bar{u}, \bar{v}, \bar{w}, \bar{z})$ in terms of
   $\mathrm{Rm}_{f(x)}^N(u, v, w, z)$ and inner products of O'Neill's horizontal integrability
   tensor $A_x$.
2. **Additional Gray–O'Neill sectional curvature formulas and equality criteria**, showing
   $K_{f(x)}^N(u, v) = K_x^M(\bar{u}, \bar{v}) + 3 \|A_x(\bar{u}, \bar{v})\|^2 /
   (\|u\|^2 \|v\|^2 - \langle u, v \rangle^2)$ for linearly independent $u, v \in T_{f(x)} N$,
   with pointwise equality if and only if $A_x(\bar{u}, \bar{v}) = 0$ and global horizontal
   equality at $x$ if and only if $A_x = 0$ on $\mathcal{H}_x \times \mathcal{H}_x$.

Horizontal geodesic projection, preservation of horizontality along geodesics, and the separating
Riemannian product vs. Heisenberg $\mathrm{Nil} \to \mathbb{R}^2$ witnesses are developed in
`PaperLib.Geometry.Riemannian.SubmersionGeodesic`.

## Main declarations

- `TauCeti.IsRiemannianSubmersion.leviCivitaConnection_horizontalLift_submersion_curvature`,
  `TauCeti.IsRiemannianSubmersion.mlieBracket_horizontalLift_submersion_curvature`: full
  Levi–Civita covariant derivative and Lie bracket decompositions of basic horizontal lifts.
- `TauCeti.IsRiemannianSubmersion.riemannCurvatureTensor_horizontalLift`,
  `TauCeti.IsRiemannianSubmersion.riemannCurvatureTensor_of_mem_orthogonal_ker`:
  O'Neill's horizontal $(0, 4)$ curvature equations.
- `TauCeti.IsRiemannianSubmersion.inner_curvatureTensor_horizontalLift_self`,
  `TauCeti.IsRiemannianSubmersion.sectionalCurvature_eq_add_three_mul_norm_sq_of_orthonormal`,
  `TauCeti.IsRiemannianSubmersion.sectionalCurvature_eq_add_three_mul_norm_sq_div`,
  `TauCeti.IsRiemannianSubmersion.sectionalCurvature_horizontalLift_eq_iff`,
  `TauCeti.IsRiemannianSubmersion.forall_sectionalCurvature_horizontalLift_eq_iff`:
  Gray–O'Neill sectional curvature formulas and integrability equality criteria.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

namespace TauCeti.IsRiemannianSubmersion

/-! ### 1. Isometric properties of horizontal lifts on tangent two-planes -/

section HorizontalLiftGeometry

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {f : M → N} (h : IsRiemannianSubmersion I J f)

include h

/-- Horizontal lifting preserves orthonormal pairs of tangent vectors. -/
theorem orthonormal_horizontalLift (x : M) {u v : TangentSpace J (f x)}
    (huv : Orthonormal ℝ ![u, v]) :
    Orthonormal ℝ ![h.horizontalLift x u, h.horizontalLift x v] := by
  have hcomp : ![h.horizontalLift x u, h.horizontalLift x v] = h.horizontalLift x ∘ ![u, v] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp]
  exact (h.horizontalLift x).orthonormal_comp_iff.mpr huv

/-- Horizontal lifting preserves linear independence of tangent vector pairs. -/
theorem linearIndependent_horizontalLift (x : M) {u v : TangentSpace J (f x)}
    (huv : LinearIndependent ℝ ![u, v]) :
    LinearIndependent ℝ ![h.horizontalLift x u, h.horizontalLift x v] := by
  have hcomp : ![h.horizontalLift x u, h.horizontalLift x v] =
      (h.horizontalLift x).toLinearMap ∘ ![u, v] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp]
  exact LinearMap.linearIndependent_iff (h.horizontalLift x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (h.horizontalLift x).injective) |>.mpr huv

/-- Horizontal lifting preserves the $2 \times 2$ Gram matrix of a pair of tangent vectors. -/
@[simp]
theorem gram_horizontalLift (x : M) (u v : TangentSpace J (f x)) :
    Matrix.gram ℝ ![h.horizontalLift x u, h.horizontalLift x v] = Matrix.gram ℝ ![u, v] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [(h.horizontalLift x).inner_map_map]

end HorizontalLiftGeometry

/-! ### 2. Covariant derivative decomposition and O'Neill's horizontal curvature equation -/

section ConnectionAndCurvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  {f : M → N} (h : IsRiemannianSubmersion I J f)

include h

/-- **Full Levi–Civita covariant derivative formula on basic horizontal lifts.** For a $C^1$ vector
field $Y$ at $f(x)$ on $N$ and $u \in T_{f(x)} N$, the ambient Levi–Civita derivative of
$\overline{Y}(y) = \mathsf{L}_y(Y(f(y)))$ along $\mathsf{L}_x u$ equals
$\mathsf{L}_x(\nabla_u^N Y|_{f(x)}) + A_x(\mathsf{L}_x u, \mathsf{L}_x(Y(f(x))))$. -/
theorem leviCivitaConnection_horizontalLift_submersion_curvature {Y : Π y : N,
    TangentSpace J y} {x : M}
    (hY : CMDiffAt 1 (T% Y) (f x)) (u : TangentSpace J (f x)) :
    leviCivitaConnection I M (fun y ↦ h.horizontalLift y (Y (f y))) x (h.horizontalLift x u) =
      h.horizontalLift x (leviCivitaConnection J N Y (f x) u) +
        h.oneillA x (h.horizontalLift x u) (h.horizontalLift x (Y (f x))) := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := .of_le (n := ∞) (by simp)
  have hYM : MDiffAt (T% (fun y ↦ h.horizontalLift y (Y (f y)))) x :=
    (h.contMDiffAt_horizontalLift hY (by norm_num)).mdifferentiableAt one_ne_zero
  conv_lhs =>
    rw [← (mfderiv I J f x).ker.starProjection_add_starProjection_orthogonal
      (leviCivitaConnection I M (fun y ↦ h.horizontalLift y (Y (f y))) x (h.horizontalLift x u)),
      add_comm]
  rw [h.starProjection_covariantDerivative_horizontalLift
    (isLeviCivitaConnection_leviCivitaConnection I)
    (isLeviCivitaConnection_leviCivitaConnection J) hY u]
  congr 1
  rw [h.oneillA_apply_of_eventually_mem_orthogonal_ker hYM
      (.of_forall fun y ↦ h.horizontalLift_mem_orthogonal_ker y _),
    Submodule.starProjection_eq_self_iff.mpr (h.horizontalLift_mem_orthogonal_ker x u)]

/-- **Lie bracket decomposition of basic horizontal lifts.** For vector fields $X, Y$ on $N$ that
are $C^1$ at $f(x)$, the Lie bracket of their basic horizontal lifts at $x$ equals
$\mathsf{L}_x([X, Y]_{f(x)}) + 2 A_x(\mathsf{L}_x(X(f(x))), \mathsf{L}_x(Y(f(x))))$. -/
theorem mlieBracket_horizontalLift_submersion_curvature {X Y : Π y : N, TangentSpace J y} {x : M}
    (hX : CMDiffAt 1 (T% X) (f x)) (hY : CMDiffAt 1 (T% Y) (f x)) :
    mlieBracket I (fun y ↦ h.horizontalLift y (X (f y)))
        (fun y ↦ h.horizontalLift y (Y (f y))) x =
      h.horizontalLift x (mlieBracket J X Y (f x)) +
        (2 : ℝ) • h.oneillA x (h.horizontalLift x (X (f x))) (h.horizontalLift x (Y (f x))) := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := .of_le (n := ∞) (by simp)
  let _ : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  let _ : IsManifold J (minSmoothness ℝ 2) N := .of_le (n := ∞) (by simp)
  have hXM : MDiffAt (T% (fun y ↦ h.horizontalLift y (X (f y)))) x :=
    (h.contMDiffAt_horizontalLift hX (by norm_num)).mdifferentiableAt one_ne_zero
  have hYM : MDiffAt (T% (fun y ↦ h.horizontalLift y (Y (f y)))) x :=
    (h.contMDiffAt_horizontalLift hY (by norm_num)).mdifferentiableAt one_ne_zero
  conv_lhs =>
    rw [← (mfderiv I J f x).ker.starProjection_add_starProjection_orthogonal
      (mlieBracket I _ _ x), add_comm]
  rw [← h.horizontalLift_mfderiv, h.mfderiv_mlieBracket_horizontalLift hX hY,
    h.starProjection_ker_mlieBracket hXM hYM
      (.of_forall fun y ↦ h.horizontalLift_mem_orthogonal_ker y _)
      (.of_forall fun y ↦ h.horizontalLift_mem_orthogonal_ker y _)]

private theorem inner_leviCivitaConnection_mem_ker_horizontalLift
    {W Z : Π y : N, TangentSpace J y} {x : M}
    (hW : CMDiffAt 1 (T% W) (f x)) (hZ : CMDiffAt 1 (T% Z) (f x))
    {q : TangentSpace I x} (hq : q ∈ (mfderiv I J f x).ker) :
    ⟪leviCivitaConnection I M (fun y ↦ h.horizontalLift y (W (f y))) x q,
      h.horizontalLift x (Z (f x))⟫_ℝ =
      -⟪q, h.oneillA x (h.horizontalLift x (W (f x))) (h.horizontalLift x (Z (f x)))⟫_ℝ := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := .of_le (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  let _ : IsManifold J (minSmoothness ℝ 2) N := .of_le (n := ∞) (by simp)
  set Wbar : Π y : M, TangentSpace I y := fun y ↦ h.horizontalLift y (W (f y))
  set Zbar : Π y : M, TangentSpace I y := fun y ↦ h.horizontalLift y (Z (f y))
  have hWM : MDiffAt (T% Wbar) x :=
    (h.contMDiffAt_horizontalLift hW (by norm_num)).mdifferentiableAt one_ne_zero
  have hZM : MDiffAt (T% Zbar) x :=
    (h.contMDiffAt_horizontalLift hZ (by norm_num)).mdifferentiableAt one_ne_zero
  set Q : Π y : M, TangentSpace I y :=
    fun y ↦ (mfderiv I J f y).ker.starProjection (FiberBundle.extend E q y)
  have hQd : MDiffAt (T% Q) x :=
    ((h.contMDiff_starProjection_ker (n := ∞) (by simp)).mdifferentiableAt
      (by simp)).clm_bundle_apply (FiberBundle.mdifferentiableAt_extend I E q)
  have hQv : ∀ y, Q y ∈ (mfderiv I J f y).ker := fun _ ↦ Submodule.starProjection_apply_mem _ _
  have hQx : Q x = q := by
    simp [Q, FiberBundle.extend_apply_self, Submodule.starProjection_eq_self_iff.mpr hq]
  have htor := ((torsion_eq_zero_iff (leviCivitaConnection I M)).mp
    (torsion_leviCivitaConnection_eq_zero I)) hQd hWM
  rw [hQx] at htor
  have hbr_ker : mlieBracket I Wbar Q x ∈ (mfderiv I J f x).ker :=
    (h.isSubmersion.contMDiff x).mlieBracket_mem_ker_mfderiv_of_eventually_related
      (by simp [minSmoothness_of_isRCLikeNormedField]) hWM hQd (hW.mdifferentiableAt one_ne_zero)
      (.of_forall fun y ↦ h.mfderiv_horizontalLift y _) (.of_forall hQv)
  have hbr_orth : ⟪mlieBracket I Q Wbar x, Zbar x⟫_ℝ = 0 := by
    have hswap : mlieBracket I Q Wbar x = -mlieBracket I Wbar Q x := congrFun mlieBracket_swap x
    rw [hswap, inner_neg_left, neg_eq_zero]
    exact Submodule.inner_right_of_mem_orthogonal hbr_ker (h.horizontalLift_mem_orthogonal_ker x _)
  have hsub : ⟪leviCivitaConnection I M Wbar x q, Zbar x⟫_ℝ =
      ⟪leviCivitaConnection I M Q x (Wbar x), Zbar x⟫_ℝ := by
    have h1 := congrArg (fun v ↦ ⟪v, Zbar x⟫_ℝ) htor
    rw [inner_sub_left, hbr_orth] at h1; linarith
  have hm := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
    Wbar hQd hZM
  have hQZ : (fun y ↦ ⟪Q y, Zbar y⟫_ℝ) = fun _ ↦ 0 := funext fun y ↦
    Submodule.inner_right_of_mem_orthogonal (hQv y) (h.horizontalLift_mem_orthogonal_ker y _)
  rw [hQZ, mvfderiv_const, zero_apply] at hm
  beta_reduce at hm
  have hA := h.oneillA_apply_of_eventually_mem_orthogonal_ker hZM
    (.of_forall fun y ↦ h.horizontalLift_mem_orthogonal_ker y _) (Wbar x)
  rw [Submodule.starProjection_eq_self_iff.mpr (h.horizontalLift_mem_orthogonal_ker x _)] at hA
  have hproj : ⟪q, leviCivitaConnection I M Zbar x (Wbar x)⟫_ℝ =
      ⟪q, h.oneillA x (Wbar x) (Zbar x)⟫_ℝ := by
    rw [hA, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hq]
  rw [hQx] at hm; linarith

variable [T2Space M] [T2Space N]

/-- **O'Neill's horizontal $(0, 4)$ curvature equation (lifted form).** For any $x \in M$ and base
tangent vectors $u, v, w, z \in T_{f(x)} N$ with horizontal lifts $\bar{u} = \mathsf{L}_x u$,
$\bar{v} = \mathsf{L}_x v$, $\bar{w} = \mathsf{L}_x w$, $\bar{z} = \mathsf{L}_x z$,
$\mathrm{Rm}_x^M(\bar{u}, \bar{v}, \bar{w}, \bar{z})
  = \mathrm{Rm}_{f(x)}^N(u, v, w, z)
    + 2 \langle A_x(\bar{u}, \bar{v}), A_x(\bar{w}, \bar{z}) \rangle
    - \langle A_x(\bar{v}, \bar{w}), A_x(\bar{u}, \bar{z}) \rangle
    + \langle A_x(\bar{u}, \bar{w}), A_x(\bar{v}, \bar{z}) \rangle.$ -/
theorem riemannCurvatureTensor_horizontalLift (x : M) (u v w z : TangentSpace J (f x)) :
    (leviCivitaConnection I M).riemannCurvatureTensor x
        (h.horizontalLift x u) (h.horizontalLift x v)
        (h.horizontalLift x w) (h.horizontalLift x z) =
      (leviCivitaConnection J N).riemannCurvatureTensor (f x) u v w z +
        2 * ⟪h.oneillA x (h.horizontalLift x u) (h.horizontalLift x v),
          h.oneillA x (h.horizontalLift x w) (h.horizontalLift x z)⟫_ℝ -
        ⟪h.oneillA x (h.horizontalLift x v) (h.horizontalLift x w),
          h.oneillA x (h.horizontalLift x u) (h.horizontalLift x z)⟫_ℝ +
        ⟪h.oneillA x (h.horizontalLift x u) (h.horizontalLift x w),
          h.oneillA x (h.horizontalLift x v) (h.horizontalLift x z)⟫_ℝ := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  let _ : ContMDiffVectorBundle ∞ F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨U, hU, hUx⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ (V := TangentSpace J) u
  obtain ⟨V, hV, hVx⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ (V := TangentSpace J) v
  obtain ⟨W, hW, hWx⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ (V := TangentSpace J) w
  obtain ⟨Z, hZ, hZx⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ (V := TangentSpace J) z
  let liftField (B : Π y : N, TangentSpace J y) : Π y : M, TangentSpace I y :=
    fun y ↦ h.horizontalLift y (B (f y))
  have hlift (B : Π y : N, TangentSpace J y) (hB : CMDiff ∞ (T% B)) :
      CMDiff ∞ (T% (liftField B)) := fun y ↦ h.contMDiffAt_horizontalLift (hB (f y)) (by simp)
  have hUbar := hlift U hU; have hVbar := hlift V hV
  have hWbar := hlift W hW; have hZbar := hlift Z hZ
  have hstep (A B : Π y : N, TangentSpace J y) (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      ⟪leviCivitaConnection I M
          (fun y ↦ leviCivitaConnection I M (liftField W) y (liftField B y)) x (liftField A x),
        liftField Z x⟫_ℝ =
        ⟪leviCivitaConnection J N (fun q ↦ leviCivitaConnection J N W q (B q)) (f x) (A (f x)),
          Z (f x)⟫_ℝ -
          ⟪h.oneillA x (liftField B x) (liftField W x),
            h.oneillA x (liftField A x) (liftField Z x)⟫_ℝ := by
    have hBW : CMDiff ∞ (T% (fun q ↦ leviCivitaConnection J N W q (B q))) :=
      (leviCivitaConnection J N).contMDiff_apply hB hW
    have hAB_eq : (fun y ↦ leviCivitaConnection I M (liftField W) y (liftField B y)) =
        (fun y ↦ liftField (fun q ↦ leviCivitaConnection J N W q (B q)) y) +
          fun y ↦ h.oneillA y (liftField B y) (liftField W y) :=
      funext fun y ↦ h.leviCivitaConnection_horizontalLift_submersion_curvature
        ((hW (f y)).of_le (by simp)) (B (f y))
    have hliftBW := (hlift _ hBW x).mdifferentiableAt (by simp)
    have hAterm : MDiffAt (T% (fun y ↦ h.oneillA y (liftField B y) (liftField W y))) x := by
      have h1 := ((TauCeti.Manifold.contMDiff_hom_iff _).1 h.contMDiff_oneillA) _ (hlift B hB)
      have h2 := ((TauCeti.Manifold.contMDiff_hom_iff _).1 h1) _ hWbar
      exact (h2 x).mdifferentiableAt (by simp)
    have hadd := DFunLike.congr_fun
      ((leviCivitaConnection I M).isCovariantDerivativeOnUniv.add hliftBW hAterm) (liftField A x)
    rw [hAB_eq, hadd, add_apply, inner_add_left]
    have hp1 : ⟪leviCivitaConnection I M (liftField (fun q ↦ leviCivitaConnection J N W q (B q)))
          x (liftField A x), liftField Z x⟫_ℝ =
        ⟪leviCivitaConnection J N (fun q ↦ leviCivitaConnection J N W q (B q)) (f x) (A (f x)),
          Z (f x)⟫_ℝ := by
      rw [h.leviCivitaConnection_horizontalLift_submersion_curvature ((hBW (f x)).of_le (by simp))
        (A (f x)),
        inner_add_left,
        Submodule.inner_right_of_mem_orthogonal
          (h.oneillA_apply_mem_ker _ (h.horizontalLift_mem_orthogonal_ker x _))
          (h.horizontalLift_mem_orthogonal_ker x _),
        add_zero, (h.horizontalLift x).inner_map_map]
    have hp2 : ⟪leviCivitaConnection I M (fun y ↦ h.oneillA y (liftField B y) (liftField W y))
          x (liftField A x), liftField Z x⟫_ℝ =
        -⟪h.oneillA x (liftField B x) (liftField W x),
          h.oneillA x (liftField A x) (liftField Z x)⟫_ℝ := by
      have hm := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
        (liftField A) hAterm ((hZbar x).mdifferentiableAt (by simp))
      have hzero : (fun y ↦ ⟪h.oneillA y (liftField B y) (liftField W y), liftField Z y⟫_ℝ) =
          fun _ ↦ 0 := funext fun y ↦
        Submodule.inner_right_of_mem_orthogonal
          (h.oneillA_apply_mem_ker _ (h.horizontalLift_mem_orthogonal_ker y _))
          (h.horizontalLift_mem_orthogonal_ker y _)
      rw [hzero, mvfderiv_const, zero_apply] at hm
      beta_reduce at hm
      have hAZ_inner : ⟪h.oneillA x (liftField B x) (liftField W x),
            leviCivitaConnection I M (liftField Z) x (liftField A x)⟫_ℝ =
          ⟪h.oneillA x (liftField B x) (liftField W x),
            h.oneillA x (liftField A x) (liftField Z x)⟫_ℝ := by
        rw [h.leviCivitaConnection_horizontalLift_submersion_curvature ((hZ (f x)).of_le (by simp))
          (A (f x)),
          inner_add_right,
          Submodule.inner_right_of_mem_orthogonal
            (h.oneillA_apply_mem_ker _ (h.horizontalLift_mem_orthogonal_ker x _))
            (h.horizontalLift_mem_orthogonal_ker x _), zero_add]
      linarith
    rw [hp1, hp2]; ring
  have hbr_term :
      ⟪leviCivitaConnection I M (liftField W) x (mlieBracket I (liftField U) (liftField V) x),
        liftField Z x⟫_ℝ =
        ⟪leviCivitaConnection J N W (f x) (mlieBracket J U V (f x)), Z (f x)⟫_ℝ -
          2 * ⟪h.oneillA x (liftField U x) (liftField V x),
            h.oneillA x (liftField W x) (liftField Z x)⟫_ℝ := by
    rw [h.mlieBracket_horizontalLift_submersion_curvature ((hU (f x)).of_le (by simp))
      ((hV (f x)).of_le (by simp)),
      map_add, map_smul, inner_add_left, real_inner_smul_left]
    have hp1 : ⟪leviCivitaConnection I M (liftField W) x
          (h.horizontalLift x (mlieBracket J U V (f x))), liftField Z x⟫_ℝ =
        ⟪leviCivitaConnection J N W (f x) (mlieBracket J U V (f x)), Z (f x)⟫_ℝ := by
      rw [h.leviCivitaConnection_horizontalLift_submersion_curvature ((hW (f x)).of_le (by simp)),
        inner_add_left,
        Submodule.inner_right_of_mem_orthogonal
          (h.oneillA_apply_mem_ker _ (h.horizontalLift_mem_orthogonal_ker x _))
          (h.horizontalLift_mem_orthogonal_ker x _),
        add_zero, (h.horizontalLift x).inner_map_map]
    have hp2 := h.inner_leviCivitaConnection_mem_ker_horizontalLift
      ((hW (f x)).of_le (by simp)) ((hZ (f x)).of_le (by simp))
      (h.oneillA_apply_mem_ker (liftField U x)
        (h.horizontalLift_mem_orthogonal_ker x (V (f x))))
    rw [hp1, hp2]; ring
  rw [riemannCurvatureTensor_apply, riemannCurvatureTensor_apply,
    ← hUx, ← hVx, ← hWx, ← hZx,
    (leviCivitaConnection I M).curvatureTensor_apply x hUbar hVbar hWbar,
    (leviCivitaConnection J N).curvatureTensor_apply (f x) hU hV hW,
    curvatureOperator_apply, curvatureOperator_apply]
  simp only [inner_sub_left]
  have hs1 := hstep U V hU hV; have hs2 := hstep V U hV hU
  dsimp only [liftField] at hs1 hs2 hbr_term
  linarith

/-- **O'Neill's horizontal $(0, 4)$ curvature equation (horizontal-subspace form).** For horizontal
tangent vectors $\xi, \eta, \zeta, \theta \in (\ker df_x)^\perp$,
$\mathrm{Rm}_x^M(\xi, \eta, \zeta, \theta)
  = \mathrm{Rm}_{f(x)}^N(df_x \xi, df_x \eta, df_x \zeta, df_x \theta)
    + 2 \langle A_x(\xi, \eta), A_x(\zeta, \theta) \rangle
    - \langle A_x(\eta, \zeta), A_x(\xi, \theta) \rangle
    + \langle A_x(\xi, \zeta), A_x(\eta, \theta) \rangle.$ -/
theorem riemannCurvatureTensor_of_mem_orthogonal_ker (x : M) {ξ η ζ θ : TangentSpace I x}
    (hξ : ξ ∈ (mfderiv I J f x).kerᗮ) (hη : η ∈ (mfderiv I J f x).kerᗮ)
    (hζ : ζ ∈ (mfderiv I J f x).kerᗮ) (hθ : θ ∈ (mfderiv I J f x).kerᗮ) :
    (leviCivitaConnection I M).riemannCurvatureTensor x ξ η ζ θ =
      (leviCivitaConnection J N).riemannCurvatureTensor (f x)
          (mfderiv I J f x ξ) (mfderiv I J f x η) (mfderiv I J f x ζ) (mfderiv I J f x θ) +
        2 * ⟪h.oneillA x ξ η, h.oneillA x ζ θ⟫_ℝ -
        ⟪h.oneillA x η ζ, h.oneillA x ξ θ⟫_ℝ +
        ⟪h.oneillA x ξ ζ, h.oneillA x η θ⟫_ℝ := by
  have h1 := h.riemannCurvatureTensor_horizontalLift x
    (mfderiv I J f x ξ) (mfderiv I J f x η) (mfderiv I J f x ζ) (mfderiv I J f x θ)
  rwa [h.horizontalLift_mfderiv_of_mem x hξ, h.horizontalLift_mfderiv_of_mem x hη,
    h.horizontalLift_mfderiv_of_mem x hζ, h.horizontalLift_mfderiv_of_mem x hθ] at h1

/-! ### 3. Gray–O'Neill sectional curvature formula and monotonicity -/

/-- **Unnormalized Gray–O'Neill sectional curvature numerator identity.** For all $x \in M$ and
$u, v \in T_{f(x)} N$ (without any linear-independence assumption),
$\langle R_x^M(\bar{u}, \bar{v})\bar{v}, \bar{u} \rangle
= \langle R_{f(x)}^N(u, v)v, u \rangle - 3 \|A_x(\bar{u}, \bar{v})\|^2$. -/
theorem inner_curvatureTensor_horizontalLift_self (x : M) (u v : TangentSpace J (f x)) :
    ⟪(leviCivitaConnection I M).curvatureTensor x
        (h.horizontalLift x u) (h.horizontalLift x v) (h.horizontalLift x v),
      h.horizontalLift x u⟫_ℝ =
      ⟪(leviCivitaConnection J N).curvatureTensor (f x) u v v, u⟫_ℝ -
        3 * ‖h.oneillA x (h.horizontalLift x u) (h.horizontalLift x v)‖ ^ 2 := by
  have h1 := h.riemannCurvatureTensor_horizontalLift x u v v u
  rw [riemannCurvatureTensor_apply, riemannCurvatureTensor_apply,
    h.oneillA_self (h.horizontalLift_mem_orthogonal_ker x v), inner_zero_left,
    h.oneillA_antisymm (h.horizontalLift_mem_orthogonal_ker x v)
      (h.horizontalLift_mem_orthogonal_ker x u),
    inner_neg_right, real_inner_self_eq_norm_sq] at h1
  linarith

/-- Base-isolated unnormalized Gray–O'Neill numerator identity:
$\langle R_{f(x)}^N(u, v)v, u \rangle = \langle R_x^M(\bar{u}, \bar{v})\bar{v}, \bar{u} \rangle
+ 3 \|A_x(\bar{u}, \bar{v})\|^2$. -/
theorem inner_curvatureTensor_eq_add_three_mul_norm_sq_horizontalLift
    (x : M) (u v : TangentSpace J (f x)) :
    ⟪(leviCivitaConnection J N).curvatureTensor (f x) u v v, u⟫_ℝ =
      ⟪(leviCivitaConnection I M).curvatureTensor x
          (h.horizontalLift x u) (h.horizontalLift x v) (h.horizontalLift x v),
        h.horizontalLift x u⟫_ℝ +
        3 * ‖h.oneillA x (h.horizontalLift x u) (h.horizontalLift x v)‖ ^ 2 := by
  linarith [h.inner_curvatureTensor_horizontalLift_self x u v]

/-- **Gray–O'Neill sectional curvature formula for orthonormal pairs.** If $u, v \in T_{f(x)} N$
are orthonormal, $K_{f(x)}^N(u, v) = K_x^M(\bar{u}, \bar{v}) + 3 \|A_x(\bar{u}, \bar{v})\|^2$. -/
theorem sectionalCurvature_eq_add_three_mul_norm_sq_of_orthonormal
    (x : M) {u v : TangentSpace J (f x)} (huv : Orthonormal ℝ ![u, v]) :
    (leviCivitaConnection J N).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection J) (f x) u v =
      (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x
          (h.horizontalLift x u) (h.horizontalLift x v) +
        3 * ‖h.oneillA x (h.horizontalLift x u) (h.horizontalLift x v)‖ ^ 2 := by
  rw [sectionalCurvature_eq_of_orthonormal _ _ _ _ _ huv,
    sectionalCurvature_eq_of_orthonormal _ _ _ _ _ (h.orthonormal_horizontalLift x huv),
    h.inner_curvatureTensor_eq_add_three_mul_norm_sq_horizontalLift]

/-- **General Gray–O'Neill sectional curvature formula (Gram determinant form).** For any pair of
tangent vectors $u, v \in T_{f(x)} N$ (in particular, every linearly independent pair, where
$\det \mathrm{Gram}(u, v) > 0$),
$K_{f(x)}^N(u, v) = K_x^M(\bar{u}, \bar{v}) + 3 \|A_x(\bar{u}, \bar{v})\|^2 /
\det \mathrm{Gram}(u, v)$. -/
theorem sectionalCurvature_eq_add_three_mul_norm_sq_div_det_gram
    (x : M) (u v : TangentSpace J (f x)) :
    (leviCivitaConnection J N).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection J) (f x) u v =
      (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x
          (h.horizontalLift x u) (h.horizontalLift x v) +
        3 * ‖h.oneillA x (h.horizontalLift x u) (h.horizontalLift x v)‖ ^ 2 /
          (Matrix.gram ℝ ![u, v]).det := by
  rw [sectionalCurvature_apply, sectionalCurvature_apply, h.gram_horizontalLift,
    h.inner_curvatureTensor_eq_add_three_mul_norm_sq_horizontalLift, add_div]

/-- **General Gray–O'Neill sectional curvature formula.** For any linearly independent pair
$u, v \in T_{f(x)} N$ (so $\|u\|^2 \|v\|^2 - \langle u, v \rangle^2 > 0$),
$K_{f(x)}^N(u, v) = K_x^M(\bar{u}, \bar{v})
  + \frac{3 \|A_x(\bar{u}, \bar{v})\|^2}{\|u\|^2 \|v\|^2 - \langle u, v \rangle^2}.$ -/
theorem sectionalCurvature_eq_add_three_mul_norm_sq_div
    (x : M) {u v : TangentSpace J (f x)} (huv : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection J N).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection J) (f x) u v =
      (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x
          (h.horizontalLift x u) (h.horizontalLift x v) +
        3 * ‖h.oneillA x (h.horizontalLift x u) (h.horizontalLift x v)‖ ^ 2 /
          (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2) := by
  have hdet_pos : 0 < (Matrix.gram ℝ ![u, v]).det :=
    (Matrix.posDef_gram_of_linearIndependent huv).det_pos
  have hdet_eq : (Matrix.gram ℝ ![u, v]).det = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
    rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have harea_pos : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := hdet_eq ▸ hdet_pos
  apply mul_right_cancel₀ harea_pos.ne'
  rw [h.sectionalCurvature_eq_add_three_mul_norm_sq_div_det_gram, hdet_eq]

/-- **Pointwise Gray–O'Neill equality criterion.** For linearly independent $u, v \in T_{f(x)} N$,
$K_x^M(\bar{u}, \bar{v}) = K_{f(x)}^N(u, v)$ if and only if $A_x(\bar{u}, \bar{v}) = 0$. -/
theorem sectionalCurvature_horizontalLift_eq_iff (x : M) {u v : TangentSpace J (f x)}
    (huv : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x
        (h.horizontalLift x u) (h.horizontalLift x v) =
      (leviCivitaConnection J N).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection J) (f x) u v ↔
      h.oneillA x (h.horizontalLift x u) (h.horizontalLift x v) = 0 := by
  have hdet : 0 < (Matrix.gram ℝ ![u, v]).det :=
    (Matrix.posDef_gram_of_linearIndependent huv).det_pos
  rw [h.sectionalCurvature_eq_add_three_mul_norm_sq_div_det_gram x u v]
  constructor
  · intro heq
    have hdiv : 3 * ‖h.oneillA x (h.horizontalLift x u) (h.horizontalLift x v)‖ ^ 2 /
        (Matrix.gram ℝ ![u, v]).det = 0 := by linarith
    rcases (div_eq_zero_iff.mp hdiv) with hnum | hden
    · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
    · exact absurd hden hdet.ne'
  · intro hA; simp [hA]

/-- **Global horizontal Gray–O'Neill equality criterion at a point.** Horizontal sectional curvature
matches base sectional curvature on all linearly independent pairs in $T_{f(x)} N$ if and only if
O'Neill's integrability tensor $A_x$ vanishes on all horizontal pairs $\xi, \eta \in
(\ker df_x)^\perp$. -/
theorem forall_sectionalCurvature_horizontalLift_eq_iff (x : M) :
    (∀ u v : TangentSpace J (f x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x
        (h.horizontalLift x u) (h.horizontalLift x v) =
      (leviCivitaConnection J N).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection J) (f x) u v) ↔
    ∀ ξ ∈ (mfderiv I J f x).kerᗮ, ∀ η ∈ (mfderiv I J f x).kerᗮ, h.oneillA x ξ η = 0 := by
  refine ⟨fun hall ξ hξ η hη ↦ ?_, fun hzero u v huv ↦
    (h.sectionalCurvature_horizontalLift_eq_iff x huv).mpr
      (hzero _ (h.horizontalLift_mem_orthogonal_ker x u) _
        (h.horizontalLift_mem_orthogonal_ker x v))⟩
  let u := mfderiv I J f x ξ
  let v := mfderiv I J f x η
  rw [← h.horizontalLift_mfderiv_of_mem x hξ, ← h.horizontalLift_mfderiv_of_mem x hη]
  by_cases huv : LinearIndependent ℝ ![u, v]
  · exact (h.sectionalCurvature_horizontalLift_eq_iff x huv).mp (hall u v huv)
  · by_cases hu : u = 0
    · change h.oneillA x (h.horizontalLift x u) (h.horizontalLift x v) = 0
      rw [hu, map_zero, map_zero, zero_apply]
    · obtain ⟨c, hc⟩ := not_forall.mp ((LinearIndependent.pair_iff' hu).not.mp huv)
      change h.oneillA x (h.horizontalLift x u) (h.horizontalLift x v) = 0
      rw [← not_not.mp hc, map_smul, map_smul,
        h.oneillA_self (h.horizontalLift_mem_orthogonal_ker x u), smul_zero]

end ConnectionAndCurvature

end TauCeti.IsRiemannianSubmersion
