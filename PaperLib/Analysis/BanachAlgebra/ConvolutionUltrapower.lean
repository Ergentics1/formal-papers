/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.DiscreteConvolution
public import PaperLib.ModelTheory.Saturation.AlgebraicStar
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Pushforwards, Truncations, and Ultrapowers of Discrete Convolution Algebras

This module develops functorial pushforwards, finite-support coefficient truncations, Banach
ultrapowers along an ultrafilter, and the contractive atomic ultralimit homomorphism for discrete
$\ell^1$ monoid convolution algebras `DiscreteConvolution.MonoidLpOneAlgebra 𝕜 M`.

For `f : M → N` and complete nontrivially normed field `𝕜`, fiberwise summation defines a
contractive continuous linear map `mapDomainLinear f`, upgrading for `φ : M →* N` to a unital
algebra homomorphism `mapDomain φ` (isometric when injective) and for `e : M ≃* N` to
`mulEquivCongr`. Finite truncations `trunc s a` satisfy `‖trunc s a‖ + ‖trunc s a - a‖ = ‖a‖`
and converge to `a` in norm.

For `U : Ultrafilter ι`, `BanachUltrapower U E` is the normed quotient of `lp (fun _ : ι ↦ E) ∞`
by `{x | Tendsto (fun i ↦ ‖x i‖) U (𝓝 0)}`, carrying Banach space/ring/algebra instances with
exact ultralimit norm `Tendsto (fun i ↦ ‖x i‖) U (𝓝 ‖mk U x hx‖)` and isometric `const U`. Over a
proper field `𝕜`, coordinatewise ultralimits define `atomicUltralimitLinear U`, upgrading on any
`[CancelMonoid M]` via $\ell^\infty$–$\ell^1$ Young bounds and diffuse vanishing to the contractive
unital algebra homomorphism `atomicUltralimitAlgHom U`, with witnesses on `Multiplicative ℤ` and
`ℕ → ℕ`.

## Main declarations

* `DiscreteConvolution.MonoidLpOneAlgebra.mapDomainLinear`,
  `DiscreteConvolution.MonoidLpOneAlgebra.mapDomainLinearIsometry`,
  `DiscreteConvolution.MonoidLpOneAlgebra.mapDomain`,
  `DiscreteConvolution.MonoidLpOneAlgebra.mulEquivCongr`: functorial pushforwards and isometries.
* `DiscreteConvolution.MonoidLpOneAlgebra.trunc`,
  `DiscreteConvolution.MonoidLpOneAlgebra.norm_trunc_add_norm_trunc_sub`,
  `DiscreteConvolution.MonoidLpOneAlgebra.tendsto_trunc_atTop`,
  `DiscreteConvolution.MonoidLpOneAlgebra.exists_norm_trunc_sub_lt`: decidability-free finite
  truncations and $\ell^1$ approximation.
* `ultrapowerNullAddSubgroup`, `BanachUltrapower`, `BanachUltrapower.ofLp`, `BanachUltrapower.mk`,
  `BanachUltrapower.const`, `BanachUltrapower.constLinearIsometry`, `BanachUltrapower.constAlgHom`,
  `BanachUltrapower.tendsto_norm_mk`: Banach ultrapowers.
* `DiscreteConvolution.MonoidLpOneAlgebra.atomicUltralimitLinear`,
  `DiscreteConvolution.MonoidLpOneAlgebra.eventually_norm_ofConv_le_of_atomicUltralimit_lt`,
  `DiscreteConvolution.MonoidLpOneAlgebra.norm_ofConv_mul_le_of_forall_norm_left_le`,
  `DiscreteConvolution.MonoidLpOneAlgebra.norm_ofConv_mul_le_of_forall_norm_right_le`,
  `DiscreteConvolution.MonoidLpOneAlgebra.atomicUltralimitAlgHom`,
  `DiscreteConvolution.MonoidLpOneAlgebra.exists_nonconst_atomicUltralimitAlgHom_witness`,
  `DiscreteConvolution.MonoidLpOneAlgebra.exists_commMonoid_atomicUltralimitLinear_mul_ne`:
  contractive atomic ultralimit homomorphism, diffuse vanishing, and sharpness witnesses.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace DiscreteConvolution
namespace MonoidLpOneAlgebra

/-! ### Functorial pushforwards and multiplicative equivalences -/

section MapDomainLinear
variable {𝕜 M N P : Type*} [NontriviallyNormedField 𝕜]

/-- Norms `‖a.ofConv m.1‖` are summable over every fiber `{m : M // f m = n}`. -/
theorem summable_norm_ofConv_fiber (f : M → N) (a : MonoidLpOneAlgebra 𝕜 M) (n : N) :
    Summable fun m : {m : M // f m = n} ↦ ‖a.ofConv m.1‖ :=
  (summable_norm_ofConv a).subtype (fun m : M ↦ f m = n)

/-- Coordinates `a.ofConv m.1` are summable over every fiber `{m : M // f m = n}`. -/
theorem summable_ofConv_fiber [CompleteSpace 𝕜] (f : M → N) (a : MonoidLpOneAlgebra 𝕜 M) (n : N) :
    Summable fun m : {m : M // f m = n} ↦ a.ofConv m.1 :=
  (summable_norm_ofConv_fiber f a n).of_norm

private theorem hasSum_tsum_norm_fiber (f : M → N) (a : MonoidLpOneAlgebra 𝕜 M) :
    HasSum (fun n : N ↦ ∑' m : {m : M // f m = n}, ‖a.ofConv m.1‖) ‖a‖ :=
  (hasSum_norm a).tsum_fiberwise f

private theorem memℓp_mapDomain (f : M → N) (a : MonoidLpOneAlgebra 𝕜 M) :
    Memℓp (fun n : N ↦ ∑' m : {m : M // f m = n}, a.ofConv m.1) 1 := by
  refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_tsum_le_tsum_norm (summable_norm_ofConv_fiber f a n))
    (hasSum_tsum_norm_fiber f a).summable

/-- Functorial contractive continuous `𝕜`-linear pushforward induced by `f : M → N`, acting on
coordinates by fiberwise summation `n ↦ ∑' m : {m : M // f m = n}, a.ofConv m.1`. -/
def mapDomainLinear [CompleteSpace 𝕜] (f : M → N) :
    MonoidLpOneAlgebra 𝕜 M →L[𝕜] MonoidLpOneAlgebra 𝕜 N :=
  LinearMap.mkContinuous
    { toFun a := toConv ⟨fun n ↦ ∑' m : {m : M // f m = n}, a.ofConv m.1, by
        exact memℓp_mapDomain f a⟩
      map_add' a b := by
        ext n; exact (summable_ofConv_fiber f a n).tsum_add (summable_ofConv_fiber f b n)
      map_smul' c a := by ext n; exact (summable_ofConv_fiber f a n).tsum_mul_left c }
    1 (fun a ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        hasSum_le (fun n ↦ norm_tsum_le_tsum_norm (summable_norm_ofConv_fiber f a n))
          (hasSum_norm (toConv ⟨fun n ↦ ∑' m : {m : M // f m = n}, a.ofConv m.1,
            memℓp_mapDomain f a⟩)) (hasSum_tsum_norm_fiber f a))

section CompleteField
variable [CompleteSpace 𝕜]

/-- Unfolding equation for `mapDomainLinear f a`. -/
theorem mapDomainLinear_def (f : M → N) (a : MonoidLpOneAlgebra 𝕜 M) :
    mapDomainLinear f a = toConv ⟨fun n ↦ ∑' m : {m : M // f m = n}, a.ofConv m.1, by
      exact memℓp_mapDomain f a⟩ := (rfl)

@[simp, grind =] theorem ofConv_mapDomainLinear_apply (f : M → N) (a : MonoidLpOneAlgebra 𝕜 M)
    (n : N) : (mapDomainLinear f a).ofConv n = ∑' m : {m : M // f m = n}, a.ofConv m.1 := (rfl)

/-- `mapDomainLinear f` is norm-contractive: `‖mapDomainLinear f a‖ ≤ ‖a‖`. -/
theorem norm_mapDomainLinear_le (f : M → N) (a : MonoidLpOneAlgebra 𝕜 M) :
    ‖mapDomainLinear f a‖ ≤ ‖a‖ :=
  hasSum_le (fun n ↦ norm_tsum_le_tsum_norm (summable_norm_ofConv_fiber f a n))
    (hasSum_norm (mapDomainLinear f a)) (hasSum_tsum_norm_fiber f a)

/-- The operator norm of `mapDomainLinear f` is at most `1`. -/
theorem opNorm_mapDomainLinear_le (f : M → N) : ‖mapDomainLinear (𝕜 := 𝕜) f‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp, grind =] theorem mapDomainLinear_single (f : M → N) (m : M) (c : 𝕜) :
    mapDomainLinear f (single m c) = single (f m) c := by
  ext n; rw [ofConv_mapDomainLinear_apply]
  by_cases hn : n = f m
  · subst hn; rw [tsum_eq_single (⟨m, rfl⟩ : {x : M // f x = f m})]
    · simp
    · exact fun ⟨_, _⟩ hne ↦ ofConv_single_of_ne c fun h ↦ hne (Subtype.ext h)
  · rw [ofConv_single_of_ne c hn]
    exact (tsum_congr fun ⟨_, hx⟩ ↦ ofConv_single_of_ne c fun h ↦ hn (hx ▸ h ▸ rfl)).trans tsum_zero

@[simp] theorem mapDomainLinear_id :
    mapDomainLinear (𝕜 := 𝕜) (id : M → M) = ContinuousLinearMap.id 𝕜 (MonoidLpOneAlgebra 𝕜 M) := by
  ext a m; rw [ofConv_mapDomainLinear_apply, ContinuousLinearMap.id_apply,
    tsum_eq_single (⟨m, rfl⟩ : {x : M // id x = m})]
  exact fun ⟨_, hx⟩ hne ↦ False.elim (hne (Subtype.ext hx))

/-- Functorial composition law for `mapDomainLinear`. -/
theorem mapDomainLinear_comp (g : N → P) (f : M → N) :
    mapDomainLinear (𝕜 := 𝕜) (g ∘ f) =
      (mapDomainLinear (𝕜 := 𝕜) g).comp (mapDomainLinear (𝕜 := 𝕜) f) := by
  refine ContinuousLinearMap.ext fun a ↦ ?_
  have h1 := (hasSum_single a).mapL (mapDomainLinear (𝕜 := 𝕜) (g ∘ f))
  rw [show (fun m : M ↦ mapDomainLinear (g ∘ f) (single m (a.ofConv m))) =
      fun m : M ↦ ((mapDomainLinear g).comp (mapDomainLinear f)) (single m (a.ofConv m)) by
    ext m; simp [Function.comp_apply]] at h1
  exact h1.unique ((hasSum_single a).mapL
    ((mapDomainLinear (𝕜 := 𝕜) g).comp (mapDomainLinear (𝕜 := 𝕜) f)))

@[simp] theorem mapDomainLinear_mapDomainLinear (g : N → P) (f : M → N)
    (a : MonoidLpOneAlgebra 𝕜 M) :
    mapDomainLinear g (mapDomainLinear f a) = mapDomainLinear (g ∘ f) a := by
  rw [mapDomainLinear_comp, ContinuousLinearMap.comp_apply]

/-- When `f : M → N` is injective, `(mapDomainLinear f a).ofConv (f m) = a.ofConv m`. -/
theorem ofConv_mapDomainLinear_apply_of_injective {f : M → N} (hf : Function.Injective f)
    (a : MonoidLpOneAlgebra 𝕜 M) (m : M) : (mapDomainLinear f a).ofConv (f m) = a.ofConv m := by
  rw [ofConv_mapDomainLinear_apply, tsum_eq_single (⟨m, rfl⟩ : {x : M // f x = f m})]
  exact fun ⟨_, hx⟩ hne ↦ False.elim (hne (Subtype.ext (hf hx)))

/-- Outside `Set.range f`, every coordinate of `mapDomainLinear f a` vanishes. -/
theorem ofConv_mapDomainLinear_apply_of_notMem_range {f : M → N} (a : MonoidLpOneAlgebra 𝕜 M)
    {n : N} (hn : n ∉ Set.range f) : (mapDomainLinear f a).ofConv n = 0 := by
  rw [ofConv_mapDomainLinear_apply]
  have : IsEmpty {m : M // f m = n} := ⟨fun ⟨m, hm⟩ ↦ hn ⟨m, hm⟩⟩; exact tsum_empty

/-- When `f : M → N` is injective, `mapDomainLinear f` preserves $\ell^1$ norms isometrically. -/
theorem norm_mapDomainLinear_of_injective {f : M → N} (hf : Function.Injective f)
    (a : MonoidLpOneAlgebra 𝕜 M) : ‖mapDomainLinear f a‖ = ‖a‖ := by
  refine (hasSum_norm (mapDomainLinear f a)).unique <|
    (hasSum_tsum_norm_fiber f a).congr_fun fun n ↦ ?_
  by_cases hn : n ∈ Set.range f
  · rcases hn with ⟨m, rfl⟩
    rw [ofConv_mapDomainLinear_apply_of_injective hf a m,
      tsum_eq_single (⟨m, rfl⟩ : {x : M // f x = f m})]
    exact fun ⟨_, hx⟩ hne ↦ False.elim (hne (Subtype.ext (hf hx)))
  · rw [ofConv_mapDomainLinear_apply_of_notMem_range a hn, norm_zero]
    have : IsEmpty {x : M // f x = n} := ⟨fun ⟨x, hx⟩ ↦ hn ⟨x, hx⟩⟩; exact tsum_empty.symm

/-- Bundled `LinearIsometry` induced by an injective map `f : M → N`. -/
def mapDomainLinearIsometry {f : M → N} (hf : Function.Injective f) :
    MonoidLpOneAlgebra 𝕜 M →ₗᵢ[𝕜] MonoidLpOneAlgebra 𝕜 N :=
  { (mapDomainLinear (𝕜 := 𝕜) f).toLinearMap with
    norm_map' := norm_mapDomainLinear_of_injective hf }

@[simp] theorem mapDomainLinearIsometry_apply {f : M → N} (hf : Function.Injective f)
    (a : MonoidLpOneAlgebra 𝕜 M) : mapDomainLinearIsometry hf a = mapDomainLinear f a := (rfl)
end CompleteField
end MapDomainLinear

section MapDomainAlgHom
variable {𝕜 M N P : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [Monoid M] [Monoid N] [Monoid P]

private theorem mapDomainLinear_mul_single (φ : M →* N) (a : MonoidLpOneAlgebra 𝕜 M)
    (m₂ : M) (c₂ : 𝕜) :
    mapDomainLinear φ (a * single m₂ c₂) = mapDomainLinear φ a * single (φ m₂) c₂ := by
  let hL := (mapDomainLinear (𝕜 := 𝕜) φ).comp
    ((ContinuousLinearMap.mul 𝕜 (MonoidLpOneAlgebra 𝕜 M)).flip (single m₂ c₂))
  let hR := ((ContinuousLinearMap.mul 𝕜 (MonoidLpOneAlgebra 𝕜 N)).flip (single (φ m₂) c₂)).comp
    (mapDomainLinear (𝕜 := 𝕜) φ)
  have h1 := (hasSum_single a).mapL hL
  rw [show (fun m₁ : M ↦ hL (single m₁ (a.ofConv m₁))) =
      fun m₁ : M ↦ hR (single m₁ (a.ofConv m₁)) by ext m₁; simp [hL, hR, map_mul]] at h1
  exact h1.unique ((hasSum_single a).mapL hR)

private theorem mapDomainLinear_map_mul (φ : M →* N) (a b : MonoidLpOneAlgebra 𝕜 M) :
    mapDomainLinear φ (a * b) = mapDomainLinear φ a * mapDomainLinear φ b := by
  let hL := (mapDomainLinear (𝕜 := 𝕜) φ).comp (ContinuousLinearMap.mul 𝕜 (MonoidLpOneAlgebra 𝕜 M) a)
  let hR := (ContinuousLinearMap.mul 𝕜 (MonoidLpOneAlgebra 𝕜 N) (mapDomainLinear φ a)).comp
    (mapDomainLinear (𝕜 := 𝕜) φ)
  have h1 := (hasSum_single b).mapL hL
  rw [show (fun m₂ : M ↦ hL (single m₂ (b.ofConv m₂))) =
      fun m₂ : M ↦ hR (single m₂ (b.ofConv m₂)) from funext fun m₂ ↦ by
    change mapDomainLinear φ (a * single m₂ (b.ofConv m₂)) =
      mapDomainLinear φ a * mapDomainLinear φ (single m₂ (b.ofConv m₂))
    rw [mapDomainLinear_single]; exact mapDomainLinear_mul_single φ a m₂ (b.ofConv m₂)] at h1
  exact h1.unique ((hasSum_single b).mapL hR)

/-- Functorial contractive unital `𝕜`-algebra homomorphism induced by `φ : M →* N`. -/
def mapDomain (φ : M →* N) : MonoidLpOneAlgebra 𝕜 M →ₐ[𝕜] MonoidLpOneAlgebra 𝕜 N where
  toFun := mapDomainLinear φ
  map_one' := by rw [one_def, mapDomainLinear_single, map_one, ← one_def]
  map_mul' := by exact mapDomainLinear_map_mul φ
  map_zero' := map_zero (mapDomainLinear φ)
  map_add' := map_add (mapDomainLinear φ)
  commutes' c := by
    rw [algebraMap_eq_single, mapDomainLinear_single, map_one, ← algebraMap_eq_single]

/-- `mapDomain φ` agrees with `mapDomainLinear φ` on every element. -/
theorem mapDomain_def (φ : M →* N) (a : MonoidLpOneAlgebra 𝕜 M) :
    mapDomain φ a = mapDomainLinear φ a := (rfl)

@[simp, grind =] theorem ofConv_mapDomain_apply (φ : M →* N) (a : MonoidLpOneAlgebra 𝕜 M) (n : N) :
    (mapDomain φ a).ofConv n = ∑' m : {m : M // φ m = n}, a.ofConv m.1 := (rfl)

@[simp, grind =] theorem mapDomain_single (φ : M →* N) (m : M) (c : 𝕜) :
    mapDomain φ (single m c) = single (φ m) c := mapDomainLinear_single φ m c

/-- `mapDomain φ` is norm-contractive: `‖mapDomain φ a‖ ≤ ‖a‖`. -/
theorem norm_mapDomain_le (φ : M →* N) (a : MonoidLpOneAlgebra 𝕜 M) :
    ‖mapDomain φ a‖ ≤ ‖a‖ := norm_mapDomainLinear_le φ a

/-- `mapDomain φ` is continuous. -/
@[fun_prop] theorem continuous_mapDomain (φ : M →* N) : Continuous (mapDomain (𝕜 := 𝕜) φ) :=
  (mapDomainLinear (𝕜 := 𝕜) φ).continuous

@[simp] theorem mapDomain_id :
    mapDomain (𝕜 := 𝕜) (MonoidHom.id M) = AlgHom.id 𝕜 (MonoidLpOneAlgebra 𝕜 M) :=
  AlgHom.ext fun a ↦ by
    simpa only [mapDomain_def, MonoidHom.coe_id, ContinuousLinearMap.id_apply, AlgHom.id_apply]
      using DFunLike.congr_fun (mapDomainLinear_id (𝕜 := 𝕜) (M := M)) a

/-- Functorial composition law `mapDomain (ψ.comp φ) = (mapDomain ψ).comp (mapDomain φ)`. -/
theorem mapDomain_comp (ψ : N →* P) (φ : M →* N) :
    mapDomain (𝕜 := 𝕜) (ψ.comp φ) = (mapDomain (𝕜 := 𝕜) ψ).comp (mapDomain (𝕜 := 𝕜) φ) :=
  AlgHom.ext fun a ↦ (mapDomainLinear_mapDomainLinear (𝕜 := 𝕜) ψ φ a).symm

@[simp] theorem mapDomain_mapDomain (ψ : N →* P) (φ : M →* N) (a : MonoidLpOneAlgebra 𝕜 M) :
    mapDomain ψ (mapDomain φ a) = mapDomain (ψ.comp φ) a := by
  rw [mapDomain_comp, AlgHom.comp_apply]

@[simp] theorem mapDomain_ofMonoidAlgebra (φ : M →* N) (x : MonoidAlgebra 𝕜 M) :
    mapDomain φ (ofMonoidAlgebra x) = ofMonoidAlgebra (MonoidAlgebra.mapDomainAlgHom 𝕜 𝕜 φ x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy, ← map_add, ← map_add]
  | single m c => simp

/-- When `φ : M →* N` is injective, `(mapDomain φ a).ofConv (φ m) = a.ofConv m`. -/
theorem ofConv_mapDomain_apply_of_injective {φ : M →* N} (hφ : Function.Injective φ)
    (a : MonoidLpOneAlgebra 𝕜 M) (m : M) : (mapDomain φ a).ofConv (φ m) = a.ofConv m :=
  ofConv_mapDomainLinear_apply_of_injective hφ a m

/-- Outside `Set.range φ`, every coordinate of `mapDomain φ a` vanishes. -/
theorem ofConv_mapDomain_apply_of_notMem_range (φ : M →* N) (a : MonoidLpOneAlgebra 𝕜 M)
    {n : N} (hn : n ∉ Set.range φ) : (mapDomain φ a).ofConv n = 0 :=
  ofConv_mapDomainLinear_apply_of_notMem_range a hn

/-- When `φ : M →* N` is injective, `mapDomain φ` preserves $\ell^1$ norms isometrically. -/
theorem norm_mapDomain_of_injective {φ : M →* N} (hφ : Function.Injective φ)
    (a : MonoidLpOneAlgebra 𝕜 M) : ‖mapDomain φ a‖ = ‖a‖ := norm_mapDomainLinear_of_injective hφ a

/-- When `φ : M →* N` is injective, `mapDomain φ` is an isometry. -/
theorem isometry_mapDomain {φ : M →* N} (hφ : Function.Injective φ) :
    Isometry (mapDomain (𝕜 := 𝕜) φ) := (mapDomainLinearIsometry (𝕜 := 𝕜) hφ).isometry

/-- Isometric unital `𝕜`-algebra isomorphism induced by `e : M ≃* N`. -/
def mulEquivCongr (e : M ≃* N) : MonoidLpOneAlgebra 𝕜 M ≃ₐ[𝕜] MonoidLpOneAlgebra 𝕜 N :=
  AlgEquiv.ofAlgHom (mapDomain e.toMonoidHom) (mapDomain e.symm.toMonoidHom)
    (by rw [← mapDomain_comp, show e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id N by
          ext; simp, mapDomain_id])
    (by rw [← mapDomain_comp, show e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id M by
          ext; simp, mapDomain_id])

/-- Forward evaluation of `mulEquivCongr e` equals `mapDomain e.toMonoidHom`. -/
theorem mulEquivCongr_def (e : M ≃* N) (a : MonoidLpOneAlgebra 𝕜 M) :
    mulEquivCongr e a = mapDomain e.toMonoidHom a := (rfl)

@[simp] theorem mulEquivCongr_symm (e : M ≃* N) :
    (mulEquivCongr (𝕜 := 𝕜) e).symm = mulEquivCongr (𝕜 := 𝕜) e.symm := (rfl)

@[simp, grind =] theorem ofConv_mulEquivCongr_apply (e : M ≃* N) (a : MonoidLpOneAlgebra 𝕜 M)
    (n : N) : (mulEquivCongr e a).ofConv n = a.ofConv (e.symm n) := by
  simpa only [mulEquivCongr_def, MulEquiv.coe_toMonoidHom, e.apply_symm_apply n] using
    ofConv_mapDomain_apply_of_injective (φ := e.toMonoidHom) e.injective a (e.symm n)

@[simp, grind =] theorem mulEquivCongr_single (e : M ≃* N) (m : M) (c : 𝕜) :
    mulEquivCongr e (single m c) = single (e m) c := mapDomain_single e.toMonoidHom m c

@[simp] theorem norm_mulEquivCongr (e : M ≃* N) (a : MonoidLpOneAlgebra 𝕜 M) :
    ‖mulEquivCongr e a‖ = ‖a‖ := norm_mapDomain_of_injective (φ := e.toMonoidHom) e.injective a

@[simp] theorem mulEquivCongr_refl :
    mulEquivCongr (𝕜 := 𝕜) (MulEquiv.refl M) = AlgEquiv.refl := by ext; simp

/-- Transitivity of `mulEquivCongr` along composed multiplicative equivalences. -/
theorem mulEquivCongr_trans (e₁ : M ≃* N) (e₂ : N ≃* P) :
    mulEquivCongr (𝕜 := 𝕜) (e₁.trans e₂) =
      (mulEquivCongr (𝕜 := 𝕜) e₁).trans (mulEquivCongr (𝕜 := 𝕜) e₂) := by ext; simp

end MapDomainAlgHom

/-! ### Finite-support coefficient truncations and $\ell^1$ approximation -/

section Truncation
variable {𝕜 M : Type*} [NontriviallyNormedField 𝕜]

/-- Finite-support coefficient truncation `∑ m ∈ s, single m (a.ofConv m)` on `Finset M`. -/
def trunc (s : Finset M) (a : MonoidLpOneAlgebra 𝕜 M) : MonoidLpOneAlgebra 𝕜 M :=
  ∑ m ∈ s, single m (a.ofConv m)

/-- Definitional equation for `trunc s a`. -/
theorem trunc_def (s : Finset M) (a : MonoidLpOneAlgebra 𝕜 M) :
    trunc s a = ∑ m ∈ s, single m (a.ofConv m) := (rfl)

/-- Coordinate formula for `trunc s a`: equals `a.ofConv m` on `m ∈ s` and `0` outside `s`. -/
@[grind =] theorem ofConv_trunc_apply (s : Finset M) (a : MonoidLpOneAlgebra 𝕜 M) (m : M) :
    (trunc s a).ofConv m =
      @ite 𝕜 (m ∈ s) (Classical.propDecidable (m ∈ s)) (a.ofConv m) 0 := by
  rw [trunc_def, ofConv_sum_apply]
  by_cases hm : m ∈ s
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · simp
    · exact fun _ _ hxm ↦ ofConv_single_of_ne _ (Ne.symm hxm)
    · exact fun hnot ↦ absurd hm hnot
  · rw [ite_eq_right hm]
    exact Finset.sum_eq_zero fun _ hx ↦ ofConv_single_of_ne _ fun h ↦ hm (h ▸ hx)

/-- On `m ∈ s`, `(trunc s a).ofConv m = a.ofConv m`. -/
@[simp] theorem ofConv_trunc_of_mem {s : Finset M} (a : MonoidLpOneAlgebra 𝕜 M) {m : M}
    (hm : m ∈ s) : (trunc s a).ofConv m = a.ofConv m := by rw [ofConv_trunc_apply, ite_eq_left hm]

/-- Outside `s`, `(trunc s a).ofConv m = 0`. -/
@[simp] theorem ofConv_trunc_of_notMem {s : Finset M} (a : MonoidLpOneAlgebra 𝕜 M) {m : M}
    (hm : m ∉ s) : (trunc s a).ofConv m = 0 := by rw [ofConv_trunc_apply, ite_eq_right hm]

@[simp] theorem trunc_empty (a : MonoidLpOneAlgebra 𝕜 M) : trunc (∅ : Finset M) a = 0 := by
  simp [trunc_def]

@[simp] theorem trunc_zero (s : Finset M) : trunc s (0 : MonoidLpOneAlgebra 𝕜 M) = 0 := by
  simp [trunc_def]

@[simp] theorem trunc_add (s : Finset M) (a b : MonoidLpOneAlgebra 𝕜 M) :
    trunc s (a + b) = trunc s a + trunc s b := by simp [trunc_def, Finset.sum_add_distrib]

@[simp] theorem trunc_smul (s : Finset M) (c : 𝕜) (a : MonoidLpOneAlgebra 𝕜 M) :
    trunc s (c • a) = c • trunc s a := by simp [trunc_def, Finset.smul_sum]

/-- Exact $\ell^1$ norm of `trunc s a`: `‖trunc s a‖ = ∑ m ∈ s, ‖a.ofConv m‖`. -/
theorem norm_trunc (s : Finset M) (a : MonoidLpOneAlgebra 𝕜 M) :
    ‖trunc s a‖ = ∑ m ∈ s, ‖a.ofConv m‖ := by
  rw [← tsum_norm_ofConv (trunc s a), tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun m hm ↦ by rw [ofConv_trunc_of_mem a hm]
  · exact fun m hm ↦ by rw [ofConv_trunc_of_notMem a hm, norm_zero]

/-- Coefficient truncation is norm-contractive: `‖trunc s a‖ ≤ ‖a‖`. -/
theorem norm_trunc_le (s : Finset M) (a : MonoidLpOneAlgebra 𝕜 M) : ‖trunc s a‖ ≤ ‖a‖ := by
  rw [norm_trunc, ← tsum_norm_ofConv a]
  exact (summable_norm_ofConv a).sum_le_tsum s (fun _ _ ↦ norm_nonneg _)

/-- Exact $\ell^1$ norm decomposition `‖trunc s a‖ + ‖trunc s a - a‖ = ‖a‖`. -/
theorem norm_trunc_add_norm_trunc_sub (s : Finset M) (a : MonoidLpOneAlgebra 𝕜 M) :
    ‖trunc s a‖ + ‖trunc s a - a‖ = ‖a‖ := by
  classical
  rw [norm_trunc, ← tsum_norm_ofConv (trunc s a - a), ← tsum_norm_ofConv a,
    ← (summable_norm_ofConv (trunc s a - a)).sum_add_tsum_compl (s := s)]
  have hsum_zero : ∑ m ∈ s, ‖(trunc s a - a).ofConv m‖ = 0 := Finset.sum_eq_zero fun m hm ↦ by
    rw [ofConv_sub_apply, ofConv_trunc_of_mem a hm, sub_self, norm_zero]
  rw [hsum_zero, zero_add, ← (summable_norm_ofConv a).sum_add_tsum_compl (s := s)]
  congr 1; refine tsum_congr fun ⟨m, hm⟩ ↦ ?_
  rw [ofConv_sub_apply, ofConv_trunc_of_notMem a (by simpa using hm), zero_sub, norm_neg]

/-- Exact tail-norm formula `‖trunc s a - a‖ = ∑' m : {m : M // m ∉ s}, ‖a.ofConv m.1‖`. -/
theorem norm_trunc_sub (s : Finset M) (a : MonoidLpOneAlgebra 𝕜 M) :
    ‖trunc s a - a‖ = ∑' m : {m : M // m ∉ s}, ‖a.ofConv m.1‖ := by
  classical
  have hsplit := (summable_norm_ofConv a).sum_add_tsum_compl (s := s)
  rw [tsum_norm_ofConv, ← norm_trunc s a] at hsplit
  let e : (↑(s : Set M)ᶜ : Type _) ≃ {m : M // m ∉ s} :=
    ⟨fun x ↦ ⟨x.1, fun h ↦ x.2 (Finset.mem_coe.2 h)⟩,
     fun x ↦ ⟨x.1, fun h ↦ x.2 (Finset.mem_coe.1 h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have heq : (∑' x : (↑(s : Set M)ᶜ : Type _), ‖a.ofConv x.1‖) =
      ∑' m : {m : M // m ∉ s}, ‖a.ofConv m.1‖ := e.tsum_eq fun m ↦ ‖a.ofConv m.1‖
  linarith [norm_trunc_add_norm_trunc_sub s a, hsplit, heq]

/-- Every finite truncation `trunc s a` belongs to `Set.range ofMonoidAlgebra`. -/
theorem trunc_mem_range_ofMonoidAlgebra [CompleteSpace 𝕜] [Monoid M] (s : Finset M)
    (a : MonoidLpOneAlgebra 𝕜 M) : trunc s a ∈ Set.range (ofMonoidAlgebra (𝕜 := 𝕜) (M := M)) :=
  ⟨∑ m ∈ s, MonoidAlgebra.single m (a.ofConv m), by simp [trunc_def]⟩

/-- Finite-support truncations converge to `a` in $\ell^1$ norm along `Filter.atTop`. -/
theorem tendsto_trunc_atTop (a : MonoidLpOneAlgebra 𝕜 M) :
    Tendsto (fun s : Finset M ↦ trunc s a) atTop (𝓝 a) := hasSum_single a

/-- **$\ell^1$ finite-support approximation**: for every `a : MonoidLpOneAlgebra 𝕜 M` and `η > 0`,
there exists `s : Finset M` such that `‖trunc s a - a‖ < η`. -/
theorem exists_norm_trunc_sub_lt (a : MonoidLpOneAlgebra 𝕜 M) {η : ℝ} (hη : 0 < η) :
    ∃ s : Finset M, ‖trunc s a - a‖ < η := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (tendsto_trunc_atTop a) η hη)
  exact ⟨s, by simpa only [dist_eq_norm] using hs s le_rfl⟩

end Truncation
end MonoidLpOneAlgebra
end DiscreteConvolution

/-! ### Banach space and Banach algebra ultrapowers along an ultrafilter -/

section BanachUltrapowerSection

private theorem isBounded_range_of_norm_le {α E : Type*} [NormedAddCommGroup E] {f : α → E}
    {C : ℝ} (hf : ∀ a, ‖f a‖ ≤ C) : Bornology.IsBounded (Set.range f) :=
  Metric.isBounded_iff_subset_closedBall 0 |>.2
    ⟨C, by rintro _ ⟨a, rfl⟩; simpa [Metric.mem_closedBall] using hf a⟩

private theorem tendsto_limUnder_ultrafilter_proper {ι X : Type*} [MetricSpace X] [ProperSpace X]
    [Nonempty X] (U : Ultrafilter ι) {f : ι → X} (hf : Bornology.IsBounded (Set.range f)) :
    Tendsto f (U : Filter ι) (𝓝 ((U : Filter ι).limUnder f)) := by
  obtain ⟨i₀⟩ : Nonempty ι := Filter.nonempty_of_neBot (f := (U : Filter ι))
  obtain ⟨R, hR⟩ := hf.subset_closedBall (f i₀)
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (f i₀) R).ultrafilter_le_nhds' (U.map f)
    (Filter.mem_map.2 (Filter.Eventually.of_forall fun i ↦ hR ⟨i, rfl⟩))
  have hx' : Tendsto f (U : Filter ι) (𝓝 x) := hx; rwa [hx'.limUnder_eq]

private theorem tendsto_norm_limUnder_lp {ι E : Type*} [NormedAddCommGroup E] (U : Ultrafilter ι)
    (x : lp (fun _ : ι ↦ E) ∞) :
    Tendsto (fun i : ι ↦ ‖x i‖) (U : Filter ι) (𝓝 ((U : Filter ι).limUnder fun i ↦ ‖x i‖)) :=
  tendsto_limUnder_ultrafilter_proper U <| isBounded_range_of_norm_le fun i ↦ by
    simpa only [Real.norm_eq_abs, abs_norm] using lp.norm_apply_le_norm ENNReal.top_ne_zero x i

/-- The closed null additive subgroup `{x ∈ ℓ^∞(ι, E) | lim_{i → U} ‖x i‖ = 0}` of `ℓ^∞(ι, E)`. -/
def ultrapowerNullAddSubgroup {ι : Type*} (U : Ultrafilter ι) (E : Type*)
    [NormedAddCommGroup E] : AddSubgroup (lp (fun _ : ι ↦ E) ∞) where
  carrier := {x | Tendsto (fun i : ι ↦ ‖x i‖) (U : Filter ι) (𝓝 0)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ norm_add_le (x i) (y i))
    (by simpa using hx.add hy)
  neg_mem' {x} hx := by
    simpa only [Set.mem_ofPred_eq, lp.coeFn_neg, Pi.neg_apply, norm_neg] using hx

@[simp] theorem mem_ultrapowerNullAddSubgroup_iff {ι E : Type*} [NormedAddCommGroup E]
    (U : Ultrafilter ι) {x : lp (fun _ : ι ↦ E) ∞} :
    x ∈ ultrapowerNullAddSubgroup U E ↔ Tendsto (fun i : ι ↦ ‖x i‖) (U : Filter ι) (𝓝 0) := Iff.rfl

/-- Closedness of `ultrapowerNullAddSubgroup U E` in `ℓ^∞(ι, E)`. -/
instance isClosed_ultrapowerNullAddSubgroup {ι E : Type*} [NormedAddCommGroup E]
    (U : Ultrafilter ι) :
    IsClosed (ultrapowerNullAddSubgroup U E : Set (lp (fun _ : ι ↦ E) ∞)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro x hx
  have htend := tendsto_norm_limUnder_lp U x
  set r := (U : Filter ι).limUnder fun i : ι ↦ ‖x i‖
  have hr : 0 < r := lt_of_le_of_ne
    (ge_of_tendsto htend (Filter.Eventually.of_forall fun i ↦ norm_nonneg (x i)))
    fun hr0 ↦ hx (by change Tendsto _ _ (𝓝 0); rwa [hr0])
  refine ⟨r / 2, half_pos hr, fun y hy hy_mem ↦ U.neBot.ne (eventually_false_iff_eq_bot.mp ?_)⟩
  have hyx : ‖y - x‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hy_tend : Tendsto (fun i : ι ↦ ‖y i‖) (U : Filter ι) (𝓝 0) := hy_mem
  filter_upwards [htend.eventually (Ioi_mem_nhds (by linarith : 3 * r / 4 < r)),
    hy_tend.eventually (Iio_mem_nhds (by linarith : 0 < r / 4))] with i hxi hyi
  have hdiff : ‖x i‖ - ‖y i‖ ≤ ‖y - x‖ := (norm_sub_norm_le (x i) (y i)).trans
    (by simpa [norm_sub_rev] using lp.norm_apply_le_norm ENNReal.top_ne_zero (y - x) i)
  linarith

/-- The **Banach ultrapower** `E^U` of `E` along `U : Ultrafilter ι`, defined as the normed
quotient of `ℓ^∞(ι, E)` by `{x | lim_{i → U} ‖x i‖ = 0}`. -/
def BanachUltrapower {ι : Type*} (U : Ultrafilter ι) (E : Type*) [NormedAddCommGroup E] : Type _ :=
  lp (fun _ : ι ↦ E) ∞ ⧸ ultrapowerNullAddSubgroup U E

namespace BanachUltrapower

section NormedGroup
variable {ι E : Type*} [NormedAddCommGroup E] (U : Ultrafilter ι)

/-- Normed additive commutative group structure on `BanachUltrapower U E`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (BanachUltrapower U E) :=
  inferInstanceAs <| NormedAddCommGroup (lp (fun _ : ι ↦ E) ∞ ⧸ ultrapowerNullAddSubgroup U E)

/-- Completeness of `BanachUltrapower U E` when `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (BanachUltrapower U E) :=
  QuotientAddGroup.completeSpace_left (lp (fun _ : ι ↦ E) ∞) (ultrapowerNullAddSubgroup U E)

/-- Quotient projection `ℓ^∞(ι, E) →+ BanachUltrapower U E`. -/
def ofLp : lp (fun _ : ι ↦ E) ∞ →+ BanachUltrapower U E :=
  QuotientAddGroup.mk' (ultrapowerNullAddSubgroup U E)

/-- Unfolding equation for `ofLp`. -/
theorem ofLp_def (x : lp (fun _ : ι ↦ E) ∞) :
    ofLp U x = QuotientAddGroup.mk' (ultrapowerNullAddSubgroup U E) x := (rfl)

/-- Surjectivity of `ofLp U`. -/
theorem ofLp_surjective : Function.Surjective (ofLp U : lp (fun _ : ι ↦ E) ∞ → _) :=
  QuotientAddGroup.mk_surjective

/-- Induction principle on `BanachUltrapower U E` via bounded `ℓ^∞` representatives. -/
@[elab_as_elim]
theorem induction_on {p : BanachUltrapower U E → Prop} (u : BanachUltrapower U E)
    (h : ∀ x : lp (fun _ : ι ↦ E) ∞, p (ofLp U x)) : p u := Quotient.inductionOn' u h

@[simp] theorem ofLp_eq_zero_iff {x : lp (fun _ : ι ↦ E) ∞} :
    ofLp U x = 0 ↔ Tendsto (fun i : ι ↦ ‖x i‖) (U : Filter ι) (𝓝 0) :=
  QuotientAddGroup.eq_zero_iff x

/-- Equality of classes in `BanachUltrapower U E` holds iff `‖x i - y i‖ → 0` along `U`. -/
theorem ofLp_eq_iff {x y : lp (fun _ : ι ↦ E) ∞} :
    ofLp U x = ofLp U y ↔ Tendsto (fun i : ι ↦ ‖x i - y i‖) (U : Filter ι) (𝓝 0) := by
  rw [← sub_eq_zero, ← map_sub, ofLp_eq_zero_iff]; rfl

private theorem memℓp_infty_of_isBounded {x : ι → E} (hx : Bornology.IsBounded (Set.range x)) :
    Memℓp x ∞ := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).1 hx
  exact memℓp_infty ⟨C, by rintro _ ⟨i, rfl⟩; simpa [Metric.mem_closedBall] using hC ⟨i, rfl⟩⟩

/-- Construct an element of `BanachUltrapower U E` from a norm-bounded family `x : ι → E`. -/
def mk (x : ι → E) (hx : Bornology.IsBounded (Set.range x)) : BanachUltrapower U E :=
  ofLp U ⟨x, by exact memℓp_infty_of_isBounded hx⟩

/-- Definitional equation for `mk U x hx` in terms of `ofLp`. -/
theorem mk_def (x : ι → E) (hx : Bornology.IsBounded (Set.range x)) :
    mk U x hx = ofLp U ⟨x, by exact memℓp_infty_of_isBounded hx⟩ := (rfl)

/-- Every `x : lp (fun _ : ι ↦ E) ∞` has bounded range in `E`. -/
theorem isBounded_range_lp (x : lp (fun _ : ι ↦ E) ∞) : Bornology.IsBounded (Set.range x) :=
  isBounded_range_of_norm_le (lp.norm_apply_le_norm ENNReal.top_ne_zero x)

@[simp] theorem mk_coe_lp (x : lp (fun _ : ι ↦ E) ∞) :
    mk U x (isBounded_range_lp x) = ofLp U x := (rfl)

/-- Equality of `mk` classes holds iff `‖x i - y i‖ → 0` along `U`. -/
theorem mk_eq_mk_iff {x y : ι → E} (hx : Bornology.IsBounded (Set.range x))
    (hy : Bornology.IsBounded (Set.range y)) :
    mk U x hx = mk U y hy ↔ Tendsto (fun i : ι ↦ ‖x i - y i‖) (U : Filter ι) (𝓝 0) := ofLp_eq_iff U

@[simp] theorem mk_eq_zero_iff {x : ι → E} (hx : Bornology.IsBounded (Set.range x)) :
    mk U x hx = 0 ↔ Tendsto (fun i : ι ↦ ‖x i‖) (U : Filter ι) (𝓝 0) := ofLp_eq_zero_iff U

@[simp, grind =] theorem mk_zero (h0 : Bornology.IsBounded (Set.range fun _ : ι ↦ (0 : E))) :
    mk U (fun _ : ι ↦ (0 : E)) h0 = 0 := (mk_eq_zero_iff U h0).2 (by simp)

@[simp, grind =] theorem mk_add {x y : ι → E} (hx : Bornology.IsBounded (Set.range x))
    (hy : Bornology.IsBounded (Set.range y))
    (hxy : Bornology.IsBounded (Set.range fun i : ι ↦ x i + y i)) :
    mk U (fun i : ι ↦ x i + y i) hxy = mk U x hx + mk U y hy := (rfl)

@[simp, grind =] theorem mk_neg {x : ι → E} (hx : Bornology.IsBounded (Set.range x))
    (hneg : Bornology.IsBounded (Set.range fun i : ι ↦ -x i)) :
    mk U (fun i : ι ↦ -x i) hneg = -mk U x hx := (rfl)

@[simp, grind =] theorem mk_sub {x y : ι → E} (hx : Bornology.IsBounded (Set.range x))
    (hy : Bornology.IsBounded (Set.range y))
    (hxy : Bornology.IsBounded (Set.range fun i : ι ↦ x i - y i)) :
    mk U (fun i : ι ↦ x i - y i) hxy = mk U x hx - mk U y hy := (rfl)

/-- **Exact ultralimit norm formula on `BanachUltrapower U E`**: for every `x ∈ ℓ^∞(ι, E)`,
the coordinate norms `i ↦ ‖x i‖` converge along `U` to `‖ofLp U x‖`. -/
theorem tendsto_norm_ofLp (x : lp (fun _ : ι ↦ E) ∞) :
    Tendsto (fun i : ι ↦ ‖x i‖) (U : Filter ι) (𝓝 ‖ofLp U x‖) := by
  have htend := tendsto_norm_limUnder_lp U x
  set r := (U : Filter ι).limUnder fun i : ι ↦ ‖x i‖
  suffices hnorm : ‖ofLp U x‖ = r by rwa [hnorm]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · classical
    let S : Set ι := {i : ι | ‖x i‖ < r + ε}
    have hS : S ∈ (U : Filter ι) := htend.eventually (Iio_mem_nhds (by linarith))
    let z : lp (fun _ : ι ↦ E) ∞ := ⟨fun i ↦ if i ∈ S then 0 else x i, memℓp_infty ⟨‖x‖, by
      rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ S <;> simp [hi, lp.norm_apply_le_norm ENNReal.top_ne_zero x i]⟩⟩
    have hr0 : 0 ≤ r :=
      ge_of_tendsto htend (Filter.Eventually.of_forall fun i ↦ norm_nonneg (x i))
    have hbound : ‖x - z‖ ≤ r + ε := lp.norm_le_of_forall_le (by linarith) fun i ↦ by
      change ‖x i - (if i ∈ S then 0 else x i)‖ ≤ r + ε
      by_cases hi : i ∈ S
      · simpa [hi] using (show ‖x i‖ < r + ε from hi).le
      · simp only [ite_eq_right hi, sub_self, norm_zero]; linarith
    have hz0 : ofLp U z = 0 := (ofLp_eq_zero_iff U).2 <|
      tendsto_nhds_of_eventually_eq (by filter_upwards [hS] with i hi; simp [z, hi])
    exact (congrArg norm (by rw [map_sub, hz0, sub_zero] : ofLp U x = ofLp U (x - z))).le.trans <|
      (QuotientAddGroup.norm_mk_le_norm (S := ultrapowerNullAddSubgroup U E)).trans hbound
  · change r ≤ ‖(QuotientAddGroup.mk x : lp (fun _ : ι ↦ E) ∞ ⧸ ultrapowerNullAddSubgroup U E)‖
    rw [QuotientAddGroup.le_norm_iff]; intro y hy
    have hy_tend := tendsto_norm_limUnder_lp U y
    have hdiff : Tendsto (fun i : ι ↦ ‖y i‖ - ‖x i‖) (U : Filter ι) (𝓝 0) :=
      squeeze_zero_norm (fun i ↦ by
        simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le (y i) (x i)) ((ofLp_eq_iff U).1 hy)
    rw [← (tendsto_nhds_unique hy_tend (by simpa using hdiff.add htend) :
      ((U : Filter ι).limUnder fun i ↦ ‖y i‖) = r)]
    exact le_of_tendsto hy_tend
      (Filter.Eventually.of_forall (lp.norm_apply_le_norm ENNReal.top_ne_zero y))

/-- **Exact ultralimit norm formula for `mk U x hx`**: `Tendsto (fun i ↦ ‖x i‖) U (𝓝 ‖mk U x hx‖)`.
-/
theorem tendsto_norm_mk {x : ι → E} (hx : Bornology.IsBounded (Set.range x)) :
    Tendsto (fun i : ι ↦ ‖x i‖) (U : Filter ι) (𝓝 ‖mk U x hx‖) := tendsto_norm_ofLp U _

/-- Explicit `Filter.limUnder` formula for `‖mk U x hx‖`. -/
theorem norm_mk_eq_limUnder {x : ι → E} (hx : Bornology.IsBounded (Set.range x)) :
    ‖mk U x hx‖ = (U : Filter ι).limUnder fun i : ι ↦ ‖x i‖ :=
  (tendsto_norm_mk U hx).limUnder_eq.symm

/-- Eventual norm bound `∀ᶠ i in U, ‖x i‖ ≤ C` implies `‖mk U x hx‖ ≤ C`. -/
theorem norm_mk_le_of_eventually_le {x : ι → E} (hx : Bornology.IsBounded (Set.range x))
    {C : ℝ} (hC : ∀ᶠ i in (U : Filter ι), ‖x i‖ ≤ C) : ‖mk U x hx‖ ≤ C :=
  le_of_tendsto (tendsto_norm_mk U hx) hC

/-- Eventual lower norm bound `∀ᶠ i in U, c ≤ ‖x i‖` implies `c ≤ ‖mk U x hx‖`. -/
theorem le_norm_mk_of_eventually_le {x : ι → E} (hx : Bornology.IsBounded (Set.range x))
    {c : ℝ} (hc : ∀ᶠ i in (U : Filter ι), c ≤ ‖x i‖) : c ≤ ‖mk U x hx‖ :=
  ge_of_tendsto (tendsto_norm_mk U hx) hc

/-- Constant-family representative `constLp ι a : lp (fun _ : ι ↦ E) ∞`. -/
def constLp (ι : Type*) (a : E) : lp (fun _ : ι ↦ E) ∞ :=
  ⟨fun _ : ι ↦ a, memℓp_infty ⟨‖a‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩

@[simp] theorem constLp_apply (ι : Type*) (a : E) (i : ι) : constLp ι a i = a := (rfl)

/-- Diagonal embedding of `E` into `BanachUltrapower U E` via constant families. -/
def const (a : E) : BanachUltrapower U E := ofLp U (constLp ι a)

/-- Unfolding equation for `const U a`. -/
theorem const_def (a : E) : const U a = ofLp U (constLp ι a) := (rfl)

/-- `const U a` agrees with `mk U (fun _ ↦ a) _`. -/
theorem const_eq_mk (a : E)
    (ha : Bornology.IsBounded (Set.range fun _ : ι ↦ a) := isBounded_range_lp (constLp ι a)) :
    const U a = mk U (fun _ : ι ↦ a) ha := (rfl)

@[simp, grind =] theorem const_zero : const U (0 : E) = 0 := (ofLp_eq_zero_iff U).2 (by simp)

@[simp, grind =] theorem const_add (a b : E) : const U (a + b) = const U a + const U b := (rfl)

@[simp, grind =] theorem const_neg (a : E) : const U (-a) = -const U a := (rfl)

@[simp, grind =] theorem const_sub (a b : E) : const U (a - b) = const U a - const U b := (rfl)

@[simp] theorem norm_const (a : E) : ‖const U a‖ = ‖a‖ :=
  tendsto_nhds_unique (tendsto_norm_ofLp U (constLp ι a)) tendsto_const_nhds

/-- `const U` is an isometry. -/
theorem isometry_const : Isometry (const U : E → BanachUltrapower U E) :=
  AddMonoidHomClass.isometry_of_norm
    (f := ({ toFun := const U, map_zero' := const_zero U, map_add' := const_add U } :
      E →+ BanachUltrapower U E)) (norm_const U)

/-- `const U` is injective. -/
theorem const_injective : Function.Injective (const U : E → BanachUltrapower U E) :=
  (isometry_const U).injective

/-- Nontriviality of `BanachUltrapower U E` when `E` is nontrivial. -/
instance instNontrivial [Nontrivial E] : Nontrivial (BanachUltrapower U E) :=
  (const_injective U).nontrivial

end NormedGroup

section NormedSpace
variable {𝕜 ι E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (U : Ultrafilter ι)

/-- Scalar multiplication on `BanachUltrapower U E`. -/
instance instSMul : SMul 𝕜 (BanachUltrapower U E) where
  smul c := Quotient.map' (c • ·) fun x y hxy ↦ by
    rw [QuotientAddGroup.leftRel_apply, ← neg_mem_iff, neg_add_rev, neg_neg, add_comm,
      ← sub_eq_add_neg, mem_ultrapowerNullAddSubgroup_iff] at hxy ⊢
    rw [show (fun i : ι ↦ ‖(c • x - c • y) i‖) = fun i : ι ↦ ‖c‖ * ‖(x - y) i‖ by
      ext i; rw [← smul_sub, lp.coeFn_smul, Pi.smul_apply, norm_smul]]
    simpa using hxy.const_mul ‖c‖

@[simp] theorem ofLp_smul (c : 𝕜) (x : lp (fun _ : ι ↦ E) ∞) :
    ofLp U (c • x) = c • ofLp U x := (rfl)

@[simp, grind =] theorem mk_smul (c : 𝕜) {x : ι → E} (hx : Bornology.IsBounded (Set.range x))
    (hcx : Bornology.IsBounded (Set.range fun i : ι ↦ c • x i)) :
    mk U (fun i : ι ↦ c • x i) hcx = c • mk U x hx := (rfl)

@[simp, grind =] theorem const_smul (c : 𝕜) (a : E) : const U (c • a) = c • const U a := (rfl)

/-- `𝕜`-module structure on `BanachUltrapower U E`. -/
instance instModule : Module 𝕜 (BanachUltrapower U E) :=
  Function.Surjective.module 𝕜 (ofLp U) (ofLp_surjective U) (ofLp_smul U)

/-- Normed `𝕜`-vector space structure on `BanachUltrapower U E`. -/
instance instNormedSpace : NormedSpace 𝕜 (BanachUltrapower U E) where
  __ := instModule U
  norm_smul_le c u := induction_on U u fun x ↦ by
    rw [← ofLp_smul]
    exact le_of_tendsto_of_tendsto (tendsto_norm_ofLp U (c • x))
      ((tendsto_norm_ofLp U x).const_mul ‖c‖)
      (Filter.Eventually.of_forall fun i ↦ norm_smul_le c (x i))

variable (𝕜) in
/-- Bundled linear isometry `E →ₗᵢ[𝕜] BanachUltrapower U E` given by `const U`. -/
def constLinearIsometry : E →ₗᵢ[𝕜] BanachUltrapower U E :=
  ⟨⟨⟨const U, const_add U⟩, const_smul U⟩, norm_const U⟩

@[simp] theorem constLinearIsometry_apply (a : E) : constLinearIsometry 𝕜 U a = const U a := (rfl)

end NormedSpace

section NormedRing
variable {ι A : Type*} [NormedRing A] [NormOneClass A] (U : Ultrafilter ι)

/-- Multiplicative identity on `BanachUltrapower U A`. -/
instance instOne : One (BanachUltrapower U A) := ⟨ofLp U 1⟩

/-- Multiplication on `BanachUltrapower U A`. -/
instance instMul : Mul (BanachUltrapower U A) where
  mul := Quotient.map₂' (· * ·) fun x₁ x₂ hx y₁ y₂ hy ↦ by
    rw [QuotientAddGroup.leftRel_apply, ← neg_mem_iff, neg_add_rev, neg_neg, add_comm,
      ← sub_eq_add_neg, mem_ultrapowerNullAddSubgroup_iff] at hx hy ⊢
    have h1 := squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun i ↦ (norm_mul_le (x₁ i) (y₁ i - y₂ i)).trans
        (mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero x₁ i)
          (norm_nonneg _))) (by simpa using hy.const_mul ‖x₁‖)
    have h2 := squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun i ↦ (norm_mul_le (x₁ i - x₂ i) (y₂ i)).trans
        (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero y₂ i)
          (norm_nonneg _))) (by simpa using hx.mul_const ‖y₂‖)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (by simpa using h1.add h2)
    change ‖x₁ i * y₁ i - x₂ i * y₂ i‖ ≤ _
    rw [show x₁ i * y₁ i - x₂ i * y₂ i = x₁ i * (y₁ i - y₂ i) + (x₁ i - x₂ i) * y₂ i by
      rw [mul_sub, sub_mul, sub_add_sub_cancel]]
    exact norm_add_le _ _

@[simp] theorem ofLp_one : ofLp U (1 : lp (fun _ : ι ↦ A) ∞) = 1 := (rfl)

@[simp] theorem ofLp_mul (x y : lp (fun _ : ι ↦ A) ∞) :
    ofLp U (x * y) = ofLp U x * ofLp U y := (rfl)

@[simp, grind =] theorem mk_one (h1 : Bornology.IsBounded (Set.range fun _ : ι ↦ (1 : A))) :
    mk U (fun _ : ι ↦ (1 : A)) h1 = 1 := (rfl)

@[simp, grind =] theorem mk_mul {x y : ι → A} (hx : Bornology.IsBounded (Set.range x))
    (hy : Bornology.IsBounded (Set.range y))
    (hxy : Bornology.IsBounded (Set.range fun i : ι ↦ x i * y i)) :
    mk U (fun i : ι ↦ x i * y i) hxy = mk U x hx * mk U y hy := (rfl)

@[simp, grind =] theorem const_one : const U (1 : A) = 1 := (rfl)

@[simp, grind =] theorem const_mul (a b : A) : const U (a * b) = const U a * const U b := (rfl)

/-- Unital Banach ring structure on `BanachUltrapower U A`. -/
instance instNormedRing : NormedRing (BanachUltrapower U A) where
  __ := instNormedAddCommGroup U
  __ := instOne U
  __ := instMul U
  one_mul u := induction_on U u fun x ↦ by rw [← ofLp_one, ← ofLp_mul, one_mul]
  mul_one u := induction_on U u fun x ↦ by rw [← ofLp_one, ← ofLp_mul, mul_one]
  mul_assoc u v w := induction_on U u fun x ↦ induction_on U v fun y ↦ induction_on U w fun z ↦ by
    rw [← ofLp_mul, ← ofLp_mul, ← ofLp_mul, ← ofLp_mul, mul_assoc]
  left_distrib u v w := induction_on U u fun x ↦ induction_on U v fun y ↦
    induction_on U w fun z ↦ by
      change ofLp U x * ofLp U (y + z) = _; rw [← ofLp_mul, left_distrib, map_add, ofLp_mul,
        ofLp_mul]
  right_distrib u v w := induction_on U u fun x ↦ induction_on U v fun y ↦
    induction_on U w fun z ↦ by
      change ofLp U (x + y) * ofLp U z = _; rw [← ofLp_mul, right_distrib, map_add, ofLp_mul,
        ofLp_mul]
  zero_mul u := induction_on U u fun x ↦ by
    change ofLp U 0 * ofLp U x = ofLp U 0; rw [← ofLp_mul, zero_mul]
  mul_zero u := induction_on U u fun x ↦ by
    change ofLp U x * ofLp U 0 = ofLp U 0; rw [← ofLp_mul, mul_zero]
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le u v := induction_on U u fun x ↦ induction_on U v fun y ↦ by
    rw [← ofLp_mul]
    exact le_of_tendsto_of_tendsto (tendsto_norm_ofLp U (x * y))
      ((tendsto_norm_ofLp U x).mul (tendsto_norm_ofLp U y))
      (Filter.Eventually.of_forall fun i ↦ norm_mul_le (x i) (y i))

/-- `‖(1 : BanachUltrapower U A)‖ = 1`. -/
instance instNormOneClass : NormOneClass (BanachUltrapower U A) where
  norm_one := by change ‖const U (1 : A)‖ = 1; rw [norm_const, norm_one]
end NormedRing

section NormedCommRing
variable {ι A : Type*} [NormedCommRing A] [NormOneClass A] (U : Ultrafilter ι)
/-- Commutative Banach ring structure on `BanachUltrapower U A` when `A` is commutative. -/
instance instNormedCommRing : NormedCommRing (BanachUltrapower U A) where
  __ := instNormedRing U
  mul_comm u v := induction_on U u fun x ↦ induction_on U v fun y ↦ by
    change ofLp U (x * y) = ofLp U (y * x); rw [mul_comm]
end NormedCommRing

section NormedAlgebra
variable {𝕜 ι A : Type*} [NormedField 𝕜] [NormedRing A] [NormOneClass A] [NormedAlgebra 𝕜 A]
  (U : Ultrafilter ι)
/-- Normed `𝕜`-algebra structure on `BanachUltrapower U A`. -/
instance instNormedAlgebra : NormedAlgebra 𝕜 (BanachUltrapower U A) :=
  { Algebra.ofModule
      (fun c u v ↦ induction_on U u fun x ↦ induction_on U v fun y ↦ by
        rw [← ofLp_smul, ← ofLp_mul, ← ofLp_mul, ← ofLp_smul, smul_mul_assoc])
      (fun c u v ↦ induction_on U u fun x ↦ induction_on U v fun y ↦ by
        rw [← ofLp_mul, ← ofLp_smul, ← ofLp_smul, ← ofLp_mul, mul_smul_comm]) with
    norm_smul_le := norm_smul_le }

variable (𝕜) in
/-- Isometric diagonal `𝕜`-algebra embedding `A →ₐ[𝕜] BanachUltrapower U A`. -/
def constAlgHom : A →ₐ[𝕜] BanachUltrapower U A where
  toFun := const U
  map_one' := const_one U
  map_mul' := const_mul U
  map_zero' := const_zero U
  map_add' := const_add U
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, const_smul, const_one]

@[simp] theorem constAlgHom_apply (a : A) : constAlgHom 𝕜 U a = const U a := (rfl)
end NormedAlgebra
end BanachUltrapower
end BanachUltrapowerSection

/-! ### Contractive atomic ultralimit homomorphism `Q : ℓ¹(M)^U → ℓ¹(M^U)` -/

namespace DiscreteConvolution
namespace MonoidLpOneAlgebra

section AtomicUltralimitPrelim

/-- Boundedness of a family of point masses `i ↦ single (g i) (c i)` from boundedness of `c`. -/
theorem isBounded_range_single {𝕜 ι M : Type*} [NontriviallyNormedField 𝕜] (g : ι → M) {c : ι → 𝕜}
    (hc : Bornology.IsBounded (Set.range c)) :
    Bornology.IsBounded (Set.range fun i : ι ↦ single (g i) (c i)) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : 𝕜)).1 hc
  exact isBounded_range_of_norm_le fun i ↦ by
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_single] using hR ⟨i, rfl⟩

private theorem isBounded_range_ofConv_lp {𝕜 ι M : Type*} [NontriviallyNormedField 𝕜]
    (x : lp (fun _ : ι ↦ MonoidLpOneAlgebra 𝕜 M) ∞) (k : ι → M) :
    Bornology.IsBounded (Set.range fun i : ι ↦ (x i).ofConv (k i)) :=
  isBounded_range_of_norm_le fun i ↦
    (norm_ofConv_apply_le (x i) (k i)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero x i)

private theorem norm_trunc_union_sub_lt {𝕜 G : Type*} [NontriviallyNormedField 𝕜]
    (a : MonoidLpOneAlgebra 𝕜 G) {s t : Finset G} {δ : ℝ} (hsub : s ⊆ t)
    (hs : ‖trunc s a - a‖ < δ) : ‖trunc t a - a‖ < δ := by
  have hmono : ‖trunc s a‖ ≤ ‖trunc t a‖ := by
    rw [norm_trunc, norm_trunc]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
  linarith [norm_trunc_add_norm_trunc_sub s a, norm_trunc_add_norm_trunc_sub t a]

private def germRep {ι M : Type*} {l : Filter ι} (γ : Filter.Germ l M) : ι → M :=
  Classical.choose (Quot.exists_rep γ)

private theorem coe_germRep {ι M : Type*} {l : Filter ι} (γ : Filter.Germ l M) :
    (germRep γ : Filter.Germ l M) = γ := Classical.choose_spec (Quot.exists_rep γ)

private theorem eventually_injOn_germRep {ι M : Type*} (U : Ultrafilter ι)
    (F : Finset (Filter.Germ (U : Filter ι) M)) :
    ∀ᶠ i in (U : Filter ι),
      Set.InjOn (fun γ : Filter.Germ (U : Filter ι) M ↦ germRep γ i) (F : Set _) := by
  classical
  have hall : ∀ᶠ i in (U : Filter ι), ∀ γ ∈ F, ∀ δ ∈ F, γ ≠ δ → germRep γ i ≠ germRep δ i := by
    rw [eventually_all_finset]; intro γ _; rw [eventually_all_finset]; intro δ _
    by_cases hne : γ = δ
    · subst hne; simp
    · refine Filter.Eventually.mono ?_ fun _ h _ ↦ h
      by_contra hnot
      exact hne (by
        rw [← coe_germRep γ, ← coe_germRep δ, Filter.Germ.coe_eq]
        exact (U.mem_or_compl_mem _).resolve_right hnot)
  filter_upwards [hall] with i hi γ hγ δ hδ heq; by_contra hne; exact hi γ hγ δ hδ hne heq

private def germTermLp {𝕜 ι M : Type*} [NontriviallyNormedField 𝕜] (U : Ultrafilter ι)
    (x : lp (fun _ : ι ↦ MonoidLpOneAlgebra 𝕜 M) ∞)
    (γ : Filter.Germ (U : Filter ι) M) : lp (fun _ : ι ↦ MonoidLpOneAlgebra 𝕜 M) ∞ :=
  ⟨fun i : ι ↦ single (germRep γ i) ((x i).ofConv (germRep γ i)),
    memℓp_infty ⟨‖x‖, by
      rintro _ ⟨i, rfl⟩; dsimp only; rw [norm_single]
      exact (norm_ofConv_apply_le (x i) _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero x i)⟩⟩

private theorem eventually_norm_germAtomicTruncLp_le {𝕜 ι M : Type*} [NontriviallyNormedField 𝕜]
    (U : Ultrafilter ι) (x : lp (fun _ : ι ↦ MonoidLpOneAlgebra 𝕜 M) ∞)
    (F : Finset (Filter.Germ (U : Filter ι) M)) :
    ∀ᶠ i in (U : Filter ι), ‖(∑ γ ∈ F, germTermLp U x γ) i‖ ≤ ‖x‖ := by
  classical
  filter_upwards [eventually_injOn_germRep U F] with i hinj
  have hsum : (∑ γ ∈ F, germTermLp U x γ) i =
      ∑ γ ∈ F, single (germRep γ i) ((x i).ofConv (germRep γ i)) := by
    let ev : lp (fun _ : ι ↦ MonoidLpOneAlgebra 𝕜 M) ∞ →+ MonoidLpOneAlgebra 𝕜 M :=
      ⟨⟨fun z ↦ z i, rfl⟩, fun _ _ ↦ rfl⟩
    exact map_sum ev (fun γ ↦ germTermLp U x γ) F
  rw [hsum, ← Finset.sum_image (f := fun m : M ↦ single m ((x i).ofConv m)) hinj, ← trunc_def]
  exact (norm_trunc_le _ (x i)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero x i)

private theorem norm_ofLp_le_norm {ι E : Type*} [NormedAddCommGroup E] (U : Ultrafilter ι)
    (x : lp (fun _ : ι ↦ E) ∞) : ‖BanachUltrapower.ofLp U x‖ ≤ ‖x‖ :=
  le_of_tendsto (BanachUltrapower.tendsto_norm_ofLp U x)
    (Filter.Eventually.of_forall (lp.norm_apply_le_norm ENNReal.top_ne_zero x))

end AtomicUltralimitPrelim

section AtomicUltralimitLinear
variable {𝕜 ι M : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] (U : Ultrafilter ι)

private theorem tendsto_ofConv_lp (x : lp (fun _ : ι ↦ MonoidLpOneAlgebra 𝕜 M) ∞) (k : ι → M) :
    Tendsto (fun i : ι ↦ (x i).ofConv (k i)) (U : Filter ι)
      (𝓝 ((U : Filter ι).limUnder fun i : ι ↦ (x i).ofConv (k i))) :=
  tendsto_limUnder_ultrafilter_proper U (isBounded_range_ofConv_lp x k)

private theorem atomicCoeffLp_wd (x : lp (fun _ : ι ↦ MonoidLpOneAlgebra 𝕜 M) ∞)
    (k₁ k₂ : ι → M) (hk : k₁ =ᶠ[U] k₂) :
    ((U : Filter ι).limUnder fun i : ι ↦ (x i).ofConv (k₁ i)) =
      (U : Filter ι).limUnder fun i : ι ↦ (x i).ofConv (k₂ i) :=
  tendsto_nhds_unique
    ((tendsto_ofConv_lp U x k₁).congr' (hk.mono fun i hi ↦ congrArg (x i).ofConv hi))
    (tendsto_ofConv_lp U x k₂)

private def atomicCoeffLp (x : lp (fun _ : ι ↦ MonoidLpOneAlgebra 𝕜 M) ∞)
    (γ : Filter.Germ (U : Filter ι) M) : 𝕜 :=
  Filter.Germ.liftOn γ (fun k : ι → M ↦ (U : Filter ι).limUnder fun i : ι ↦ (x i).ofConv (k i))
    (atomicCoeffLp_wd U x)

private theorem sum_norm_atomicCoeffLp_le (x : lp (fun _ : ι ↦ MonoidLpOneAlgebra 𝕜 M) ∞)
    (F : Finset (Filter.Germ (U : Filter ι) M)) :
    ∑ γ ∈ F, ‖atomicCoeffLp U x γ‖ ≤ ‖BanachUltrapower.ofLp U x‖ := by
  classical
  have htend_sum : Tendsto (fun i : ι ↦ ∑ γ ∈ F, ‖(x i).ofConv (germRep γ i)‖) (U : Filter ι)
      (𝓝 (∑ γ ∈ F, ‖atomicCoeffLp U x γ‖)) := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_eq : atomicCoeffLp U x a =
          (U : Filter ι).limUnder fun i ↦ (x i).ofConv (germRep a i) :=
        congrArg (atomicCoeffLp U x) (coe_germRep a).symm
      rw [ha_eq]; exact ((tendsto_ofConv_lp U x (germRep a)).norm).add ih
  refine le_of_tendsto_of_tendsto htend_sum (BanachUltrapower.tendsto_norm_ofLp U x) ?_
  filter_upwards [eventually_injOn_germRep U F] with i hinj
  rw [← Finset.sum_image (f := fun m : M ↦ ‖(x i).ofConv m‖) hinj, ← norm_trunc]
  exact norm_trunc_le _ (x i)

private theorem memℓp_atomicCoeffLp (x : lp (fun _ : ι ↦ MonoidLpOneAlgebra 𝕜 M) ∞) :
    Memℓp (atomicCoeffLp U x) 1 := by
  refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
  exact summable_of_sum_le (fun _ ↦ norm_nonneg _) (sum_norm_atomicCoeffLp_le U x)

private theorem atomicCoeffLp_eq_of_rel {x y : lp (fun _ : ι ↦ MonoidLpOneAlgebra 𝕜 M) ∞}
    (hxy : (QuotientAddGroup.leftRel (ultrapowerNullAddSubgroup U (MonoidLpOneAlgebra 𝕜 M))) x y) :
    (toConv ⟨atomicCoeffLp U x, memℓp_atomicCoeffLp U x⟩ :
      MonoidLpOneAlgebra 𝕜 (Filter.Germ (U : Filter ι) M)) =
      toConv ⟨atomicCoeffLp U y, memℓp_atomicCoeffLp U y⟩ := by
  rw [QuotientAddGroup.leftRel_apply, ← neg_mem_iff, neg_add_rev, neg_neg, add_comm,
    ← sub_eq_add_neg, mem_ultrapowerNullAddSubgroup_iff] at hxy
  ext γ; refine Filter.Germ.inductionOn γ fun k ↦ sub_eq_zero.mp <|
    tendsto_nhds_unique ((tendsto_ofConv_lp U x k).sub (tendsto_ofConv_lp U y k)) <|
      squeeze_zero_norm (fun i ↦ ?_) hxy
  rw [← ofConv_sub_apply]; exact norm_ofConv_apply_le ((x - y) i) (k i)

/-- Underlying `𝕜`-linear map of `atomicUltralimitLinear`, sending `[x]` to the $\ell^1$ element on
`Filter.Germ U M` with `[k]`-coordinate `lim_{i → U} (x i).ofConv (k i)`. -/
def atomicUltralimitLinearMap :
    BanachUltrapower U (MonoidLpOneAlgebra 𝕜 M) →ₗ[𝕜]
      MonoidLpOneAlgebra 𝕜 (Filter.Germ (U : Filter ι) M) where
  toFun u := Quotient.liftOn' u
    (fun x ↦ toConv ⟨fun γ ↦ Filter.Germ.liftOn γ
      (fun k : ι → M ↦ (U : Filter ι).limUnder fun i : ι ↦ (x i).ofConv (k i))
      (by exact atomicCoeffLp_wd U x), by exact memℓp_atomicCoeffLp U x⟩)
    (by exact fun x y hxy ↦ atomicCoeffLp_eq_of_rel U hxy)
  map_add' u v := BanachUltrapower.induction_on U u fun x ↦
    BanachUltrapower.induction_on U v fun y ↦ by
      ext γ; exact Filter.Germ.inductionOn γ fun k ↦ tendsto_nhds_unique
        (tendsto_ofConv_lp U (x + y) k) ((tendsto_ofConv_lp U x k).add (tendsto_ofConv_lp U y k))
  map_smul' c u := BanachUltrapower.induction_on U u fun x ↦ by
    rw [← BanachUltrapower.ofLp_smul]; ext γ; exact Filter.Germ.inductionOn γ fun k ↦
      tendsto_nhds_unique (tendsto_ofConv_lp U (c • x) k) ((tendsto_ofConv_lp U x k).const_mul c)

private theorem norm_atomicUltralimitLinearMap_le
    (u : BanachUltrapower U (MonoidLpOneAlgebra 𝕜 M)) :
    ‖atomicUltralimitLinearMap U u‖ ≤ 1 * ‖u‖ :=
  BanachUltrapower.induction_on U u fun x ↦ by
    rw [one_mul]; change ‖toConv ⟨atomicCoeffLp U x, _⟩‖ ≤ ‖BanachUltrapower.ofLp U x‖
    rw [← tsum_norm_ofConv]
    exact Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) (sum_norm_atomicCoeffLp_le U x)

/-- The **contractive atomic ultralimit linear map**
`Q : BanachUltrapower U (MonoidLpOneAlgebra 𝕜 M) →L[𝕜] MonoidLpOneAlgebra 𝕜 (Filter.Germ U M)`
sending `[x]` to the $\ell^1$ element on `Filter.Germ U M` with `[k]`-coordinate
`lim_{i → U} x_i(k_i)`. -/
def atomicUltralimitLinear :
    BanachUltrapower U (MonoidLpOneAlgebra 𝕜 M) →L[𝕜]
      MonoidLpOneAlgebra 𝕜 (Filter.Germ (U : Filter ι) M) :=
  (atomicUltralimitLinearMap U).mkContinuous 1 (by exact norm_atomicUltralimitLinearMap_le U)

/-- `atomicUltralimitLinear U` agrees pointwise with `atomicUltralimitLinearMap U`. -/
theorem atomicUltralimitLinear_apply (u : BanachUltrapower U (MonoidLpOneAlgebra 𝕜 M)) :
    atomicUltralimitLinear U u = atomicUltralimitLinearMap U u := (rfl)

/-- Explicit `limUnder` formula for the `↑k`-coordinate of `atomicUltralimitLinear U (mk U x hx)`.
-/
theorem ofConv_atomicUltralimitLinear_mk_apply {x : ι → MonoidLpOneAlgebra 𝕜 M}
    (hx : Bornology.IsBounded (Set.range x)) (k : ι → M) :
    (atomicUltralimitLinear U (BanachUltrapower.mk U x hx)).ofConv
        (k : Filter.Germ (U : Filter ι) M) =
      (U : Filter ι).limUnder fun i : ι ↦ (x i).ofConv (k i) := (rfl)

/-- Coordinate convergence characterization of `atomicUltralimitLinear U` on `ofLp U x`. -/
theorem tendsto_ofConv_atomicUltralimitLinear_ofLp
    (x : lp (fun _ : ι ↦ MonoidLpOneAlgebra 𝕜 M) ∞) (k : ι → M) :
    Tendsto (fun i : ι ↦ (x i).ofConv (k i)) (U : Filter ι)
      (𝓝 ((atomicUltralimitLinear U (BanachUltrapower.ofLp U x)).ofConv
        (k : Filter.Germ (U : Filter ι) M))) := tendsto_ofConv_lp U x k

/-- Coordinate convergence characterization of `atomicUltralimitLinear U` on `mk U x hx`. -/
theorem tendsto_ofConv_atomicUltralimitLinear {x : ι → MonoidLpOneAlgebra 𝕜 M}
    (hx : Bornology.IsBounded (Set.range x)) (k : ι → M) :
    Tendsto (fun i : ι ↦ (x i).ofConv (k i)) (U : Filter ι)
      (𝓝 ((atomicUltralimitLinear U (BanachUltrapower.mk U x hx)).ofConv
        (k : Filter.Germ (U : Filter ι) M))) := tendsto_ofConv_lp U _ k

/-- `atomicUltralimitLinear U` is norm-contractive: `‖atomicUltralimitLinear U u‖ ≤ ‖u‖`. -/
theorem norm_atomicUltralimitLinear_le (u : BanachUltrapower U (MonoidLpOneAlgebra 𝕜 M)) :
    ‖atomicUltralimitLinear U u‖ ≤ ‖u‖ := by
  simpa only [atomicUltralimitLinear_apply, one_mul] using norm_atomicUltralimitLinearMap_le U u

/-- Operator norm bound `‖atomicUltralimitLinear U‖ ≤ 1`. -/
theorem opNorm_atomicUltralimitLinear_le : ‖atomicUltralimitLinear (𝕜 := 𝕜) (M := M) U‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_atomicUltralimitLinear_le U u

@[simp, grind =] theorem atomicUltralimitLinear_mk_single (g : ι → M) {c : ι → 𝕜}
    (hc : Bornology.IsBounded (Set.range c))
    (hgc : Bornology.IsBounded (Set.range fun i : ι ↦ single (g i) (c i)) :=
      isBounded_range_single g hc) :
    atomicUltralimitLinear U (BanachUltrapower.mk U (fun i : ι ↦ single (g i) (c i)) hgc) =
      single (g : Filter.Germ (U : Filter ι) M) ((U : Filter ι).limUnder c) := by
  ext γ; refine Filter.Germ.inductionOn γ fun k ↦
    tendsto_nhds_unique (tendsto_ofConv_atomicUltralimitLinear U hgc k) ?_
  by_cases hkg : (k : Filter.Germ (U : Filter ι) M) = (g : Filter.Germ (U : Filter ι) M)
  · rw [hkg, ofConv_single_self]; refine (tendsto_limUnder_ultrafilter_proper U hc).congr' ?_
    filter_upwards [Filter.Germ.coe_eq.1 hkg] with i hi; rw [hi, ofConv_single_self]
  · rw [ofConv_single_of_ne _ hkg]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [U.compl_mem_iff_notMem.2 fun h ↦ hkg (Filter.Germ.coe_eq.2 h)] with i hi
    exact (ofConv_single_of_ne (c i) hi).symm

@[simp, grind =] theorem atomicUltralimitLinear_const (a : MonoidLpOneAlgebra 𝕜 M) :
    atomicUltralimitLinear U (BanachUltrapower.const U a) =
      mapDomainLinear (fun m : M ↦ (m : Filter.Germ (U : Filter ι) M)) a := by
  let L₁ := (atomicUltralimitLinear (𝕜 := 𝕜) (M := M) U).comp
    (BanachUltrapower.constLinearIsometry 𝕜 U).toContinuousLinearMap
  have h1 := (hasSum_single a).mapL L₁
  have heq : (fun m : M ↦ L₁ (single m (a.ofConv m))) =
      fun m : M ↦ mapDomainLinear (fun x : M ↦ (x : Filter.Germ (U : Filter ι) M))
        (single m (a.ofConv m)) := funext fun m ↦ by
    change atomicUltralimitLinear U (BanachUltrapower.const U (single m (a.ofConv m))) = _
    have hcm : Bornology.IsBounded (Set.range fun _ : ι ↦ a.ofConv m) :=
      isBounded_range_of_norm_le fun _ ↦ le_rfl
    rw [BanachUltrapower.const_eq_mk U (single m (a.ofConv m))
      (isBounded_range_single (fun _ : ι ↦ m) hcm),
      atomicUltralimitLinear_mk_single U (fun _ : ι ↦ m) hcm,
      tendsto_const_nhds.limUnder_eq, mapDomainLinear_single]; rfl
  rw [heq] at h1
  exact h1.unique ((hasSum_single a).mapL
    (mapDomainLinear (𝕜 := 𝕜) (fun m : M ↦ (m : Filter.Germ (U : Filter ι) M))))

/-- **Quantitative diffuse-vanishing lemma**: if `‖atomicUltralimitLinear U (ofLp U z)‖ < δ`,
then eventually along `U` all coordinates of `z i` are uniformly bounded by `δ` in $\ell^\infty$. -/
theorem eventually_norm_ofConv_le_of_atomicUltralimit_lt
    (z : lp (fun _ : ι ↦ MonoidLpOneAlgebra 𝕜 M) ∞) {δ : ℝ}
    (hδ : ‖atomicUltralimitLinear U (BanachUltrapower.ofLp U z)‖ < δ) :
    ∀ᶠ i in (U : Filter ι), ∀ m : M, ‖(z i).ofConv m‖ ≤ δ := by
  by_contra hnot
  have hex : {i : ι | ∃ m : M, δ < ‖(z i).ofConv m‖} ∈ (U : Filter ι) := by
    filter_upwards [U.compl_mem_iff_notMem.2 hnot] with i hi
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] using hi
  classical
  obtain ⟨_, m₀, _⟩ := Filter.nonempty_of_mem hex
  let k : ι → M := fun i ↦ if h : ∃ m : M, δ < ‖(z i).ofConv m‖ then Classical.choose h else m₀
  have hk_gt : ∀ᶠ i in (U : Filter ι), δ ≤ ‖(z i).ofConv (k i)‖ := by
    filter_upwards [hex] with i hi
    have hki : k i = Classical.choose hi := dite_eq_left hi
    rw [hki]; exact (Classical.choose_spec hi).le
  linarith [ge_of_tendsto (tendsto_ofConv_atomicUltralimitLinear_ofLp U z k).norm hk_gt,
    norm_ofConv_apply_le (atomicUltralimitLinear U (BanachUltrapower.ofLp U z))
      (k : Filter.Germ (U : Filter ι) M)]

end AtomicUltralimitLinear

/-! ### Multiplicativity of the atomic ultralimit map on cancellative monoids -/

section YoungBounds
variable {𝕜 M : Type*} [NontriviallyNormedField 𝕜]

/-- Left $\ell^\infty$–$\ell^1$ Young convolution estimate on a right-cancellative monoid. -/
theorem norm_ofConv_mul_le_of_forall_norm_left_le [Monoid M] [IsRightCancelMul M]
    {a b : MonoidLpOneAlgebra 𝕜 M} {δ : ℝ} (hδ0 : 0 ≤ δ) (ha : ∀ m : M, ‖a.ofConv m‖ ≤ δ)
    (k : M) : ‖(a * b).ofConv k‖ ≤ δ * ‖b‖ := by
  have hinj : Function.Injective (fun p : {p : M × M // p.1 * p.2 = k} ↦ p.1.2) := by
    rintro ⟨⟨_, n₁⟩, h₁⟩ ⟨⟨_, n₂⟩, h₂⟩ (hn : n₁ = n₂)
    subst hn; exact Subtype.ext (Prod.ext (mul_right_cancel (h₁.trans h₂.symm)) rfl)
  have hsub := (summable_norm_ofConv b).comp_injective hinj
  calc ‖(a * b).ofConv k‖
      ≤ ∑' p : {p : M × M // p.1 * p.2 = k}, ‖a.ofConv p.1.1 * b.ofConv p.1.2‖ :=
        (congrArg norm (ofConv_mul_apply a b k)).le.trans <|
          norm_tsum_le_tsum_norm (summable_norm_ofConv_mul_fiber a b k)
    _ ≤ ∑' p : {p : M × M // p.1 * p.2 = k}, δ * ‖b.ofConv p.1.2‖ :=
        (summable_norm_ofConv_mul_fiber a b k).tsum_le_tsum
          (fun p ↦ (norm_mul _ _).le.trans
            (mul_le_mul_of_nonneg_right (ha p.1.1) (norm_nonneg _))) (hsub.mul_left δ)
    _ = δ * ∑' p : {p : M × M // p.1 * p.2 = k}, ‖b.ofConv p.1.2‖ := tsum_mul_left
    _ ≤ δ * ∑' m : M, ‖b.ofConv m‖ := mul_le_mul_of_nonneg_left (hsub.tsum_le_tsum_of_inj
        (fun p ↦ p.1.2) hinj (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (summable_norm_ofConv b))
        hδ0
    _ = δ * ‖b‖ := by rw [tsum_norm_ofConv]

/-- Right $\ell^1$–$\ell^\infty$ Young convolution estimate on a left-cancellative monoid. -/
theorem norm_ofConv_mul_le_of_forall_norm_right_le [Monoid M] [IsLeftCancelMul M]
    {a b : MonoidLpOneAlgebra 𝕜 M} {δ : ℝ} (hδ0 : 0 ≤ δ) (hb : ∀ m : M, ‖b.ofConv m‖ ≤ δ)
    (k : M) : ‖(a * b).ofConv k‖ ≤ ‖a‖ * δ := by
  have hinj : Function.Injective (fun p : {p : M × M // p.1 * p.2 = k} ↦ p.1.1) := by
    rintro ⟨⟨m₁, _⟩, h₁⟩ ⟨⟨m₂, _⟩, h₂⟩ (hm : m₁ = m₂)
    subst hm; exact Subtype.ext (Prod.ext rfl (mul_left_cancel (h₁.trans h₂.symm)))
  have hsub := (summable_norm_ofConv a).comp_injective hinj
  calc ‖(a * b).ofConv k‖
      ≤ ∑' p : {p : M × M // p.1 * p.2 = k}, ‖a.ofConv p.1.1 * b.ofConv p.1.2‖ :=
        (congrArg norm (ofConv_mul_apply a b k)).le.trans <|
          norm_tsum_le_tsum_norm (summable_norm_ofConv_mul_fiber a b k)
    _ ≤ ∑' p : {p : M × M // p.1 * p.2 = k}, ‖a.ofConv p.1.1‖ * δ :=
        (summable_norm_ofConv_mul_fiber a b k).tsum_le_tsum
          (fun p ↦ (norm_mul _ _).le.trans
            (mul_le_mul_of_nonneg_left (hb p.1.2) (norm_nonneg _))) (hsub.mul_right δ)
    _ = (∑' p : {p : M × M // p.1 * p.2 = k}, ‖a.ofConv p.1.1‖) * δ := tsum_mul_right
    _ ≤ (∑' m : M, ‖a.ofConv m‖) * δ := mul_le_mul_of_nonneg_right (hsub.tsum_le_tsum_of_inj
        (fun p ↦ p.1.1) hinj (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (summable_norm_ofConv a))
        hδ0
    _ = ‖a‖ * δ := by rw [tsum_norm_ofConv]

end YoungBounds

section AtomicUltralimitAlgHom
variable {𝕜 ι M : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] (U : Ultrafilter ι)

private theorem atomicUltralimitLinear_germAtomicTruncLp
    (x : lp (fun _ : ι ↦ MonoidLpOneAlgebra 𝕜 M) ∞) (F : Finset (Filter.Germ (U : Filter ι) M)) :
    atomicUltralimitLinear U (BanachUltrapower.ofLp U (∑ γ ∈ F, germTermLp U x γ)) =
      trunc F (atomicUltralimitLinear U (BanachUltrapower.ofLp U x)) := by
  rw [map_sum, map_sum, trunc_def]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hc := isBounded_range_ofConv_lp x (germRep γ)
  have hmk : BanachUltrapower.ofLp U (germTermLp U x γ) =
      BanachUltrapower.mk U (fun i ↦ single (germRep γ i) ((x i).ofConv (germRep γ i)))
        (isBounded_range_single _ hc) := rfl
  rw [hmk, atomicUltralimitLinear_mk_single U (germRep γ) hc,
    (tendsto_ofConv_atomicUltralimitLinear_ofLp U x (germRep γ)).limUnder_eq, coe_germRep γ]

private theorem atomicUltralimitLinear_mul_germAtomicTruncLp [Monoid M]
    (x y : lp (fun _ : ι ↦ MonoidLpOneAlgebra 𝕜 M) ∞) (F : Finset (Filter.Germ (U : Filter ι) M)) :
    atomicUltralimitLinear U
        (BanachUltrapower.ofLp U ((∑ γ ∈ F, germTermLp U x γ) * ∑ γ ∈ F, germTermLp U y γ)) =
      trunc F (atomicUltralimitLinear U (BanachUltrapower.ofLp U x)) *
        trunc F (atomicUltralimitLinear U (BanachUltrapower.ofLp U y)) := by
  rw [Finset.sum_mul, map_sum, map_sum, trunc_def, trunc_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [single_mul_single]
  have hcxy : Bornology.IsBounded
      (Set.range fun i : ι ↦ (x i).ofConv (germRep α i) * (y i).ofConv (germRep β i)) :=
    isBounded_range_of_norm_le fun i ↦ (norm_mul _ _).le.trans <| mul_le_mul
      ((norm_ofConv_apply_le (x i) _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero x i))
      ((norm_ofConv_apply_le (y i) _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero y i))
      (norm_nonneg _) (norm_nonneg _)
  have hmk : BanachUltrapower.ofLp U (germTermLp U x α * germTermLp U y β) =
      BanachUltrapower.mk U (fun i ↦ single (germRep α i * germRep β i)
          ((x i).ofConv (germRep α i) * (y i).ofConv (germRep β i)))
        (isBounded_range_single _ hcxy) := by
    apply congrArg (BanachUltrapower.ofLp U); ext i m
    change ((germTermLp U x α i) * (germTermLp U y β i)).ofConv m = _
    simp only [germTermLp, single_mul_single]
  have hout : (↑(fun i : ι ↦ germRep α i * germRep β i) : Filter.Germ (U : Filter ι) M) = α * β :=
    by
      change (germRep α : Filter.Germ (U : Filter ι) M) *
        (germRep β : Filter.Germ (U : Filter ι) M) = α * β
      rw [coe_germRep α, coe_germRep β]
  have htx := tendsto_ofConv_atomicUltralimitLinear_ofLp U x (germRep α); rw [coe_germRep α] at htx
  have hty := tendsto_ofConv_atomicUltralimitLinear_ofLp U y (germRep β); rw [coe_germRep β] at hty
  rw [hmk, atomicUltralimitLinear_mk_single U _ hcxy, hout, (htx.mul hty).limUnder_eq]

private theorem atomicUltralimitLinear_map_mul [CancelMonoid M]
    (u v : BanachUltrapower U (MonoidLpOneAlgebra 𝕜 M)) :
    atomicUltralimitLinear U (u * v) =
      atomicUltralimitLinear U u * atomicUltralimitLinear U v := by
  refine BanachUltrapower.induction_on U u fun x ↦ BanachUltrapower.induction_on U v fun y ↦ ?_
  rw [← BanachUltrapower.ofLp_mul]; ext γ; refine Filter.Germ.inductionOn γ fun k ↦ ?_
  set Qx := atomicUltralimitLinear U (BanachUltrapower.ofLp U x)
  set Qy := atomicUltralimitLinear U (BanachUltrapower.ofLp U y)
  set Qxy := atomicUltralimitLinear U (BanachUltrapower.ofLp U (x * y))
  suffices hzero : ∀ ε : ℝ, 0 < ε → ‖Qxy.ofConv (k : Filter.Germ (U : Filter ι) M) -
        (Qx * Qy).ofConv (k : Filter.Germ (U : Filter ι) M)‖ ≤ ε by
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ by
      simpa using hzero ε hε))
  intro ε hε; classical
  let C : ℝ := ‖x‖ + ‖y‖ + 1; have hC_pos : 0 < C := by positivity
  let δ : ℝ := min 1 (ε / (4 * C))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδC : δ * C ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hC_pos.le).trans_eq (by field_simp [hC_pos.ne'])
  obtain ⟨Fx, hFx⟩ := exists_norm_trunc_sub_lt Qx hδ_pos
  obtain ⟨Fy, hFy⟩ := exists_norm_trunc_sub_lt Qy hδ_pos
  let F : Finset (Filter.Germ (U : Filter ι) M) := Fx ∪ Fy
  have hFx_F := norm_trunc_union_sub_lt Qx (t := F) Finset.subset_union_left hFx
  have hFy_F := norm_trunc_union_sub_lt Qy (t := F) Finset.subset_union_right hFy
  let xF := ∑ γ ∈ F, germTermLp U x γ; let yF := ∑ γ ∈ F, germTermLp U y γ
  let x' := x - xF; let y' := y - yF
  have hQx' : ‖atomicUltralimitLinear U (BanachUltrapower.ofLp U x')‖ < δ := by
    rw [map_sub, map_sub, atomicUltralimitLinear_germAtomicTruncLp, norm_sub_rev]; exact hFx_F
  have hQy' : ‖atomicUltralimitLinear U (BanachUltrapower.ofLp U y')‖ < δ := by
    rw [map_sub, map_sub, atomicUltralimitLinear_germAtomicTruncLp, norm_sub_rev]; exact hFy_F
  have hdecomp : x * y = xF * yF + (x' * y + xF * y') := by
    calc x * y = (xF + x') * y := by rw [add_sub_cancel]
      _ = xF * (yF + y') + x' * y := by rw [add_mul, add_sub_cancel]
      _ = xF * yF + (x' * y + xF * y') := by rw [mul_add, add_assoc, add_comm (xF * y')]
  have hQxy_split : Qxy = trunc F Qx * trunc F Qy +
      atomicUltralimitLinear U (BanachUltrapower.ofLp U (x' * y + xF * y')) := by
    change atomicUltralimitLinear U (BanachUltrapower.ofLp U (x * y)) = _
    rw [hdecomp, map_add, map_add, atomicUltralimitLinear_mul_germAtomicTruncLp]
  have hlin : δ * ‖y‖ + ‖x‖ * δ ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left (by dsimp [C]; linarith [norm_nonneg x] : ‖y‖ ≤ C)
      hδ_pos.le
    have h2 := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [norm_nonneg y] : ‖x‖ ≤ C)
      hδ_pos.le
    linarith
  have herr_rem : ‖(atomicUltralimitLinear U
      (BanachUltrapower.ofLp U (x' * y + xF * y'))).ofConv
        (k : Filter.Germ (U : Filter ι) M)‖ ≤ ε / 2 := by
    refine le_of_tendsto
      (tendsto_ofConv_atomicUltralimitLinear_ofLp U (x' * y + xF * y') k).norm ?_
    filter_upwards [eventually_norm_ofConv_le_of_atomicUltralimit_lt U x' hQx',
      eventually_norm_ofConv_le_of_atomicUltralimit_lt U y' hQy',
      eventually_norm_germAtomicTruncLp_le U x F] with i hx'i hy'i hxFi
    change ‖(x' i * y i).ofConv (k i) + (xF i * y' i).ofConv (k i)‖ ≤ ε / 2
    exact (norm_add_le _ _).trans <| (add_le_add
      ((norm_ofConv_mul_le_of_forall_norm_left_le hδ_pos.le hx'i (k i)).trans
        (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero y i) hδ_pos.le))
      ((norm_ofConv_mul_le_of_forall_norm_right_le hδ_pos.le hy'i (k i)).trans
        (mul_le_mul_of_nonneg_right hxFi hδ_pos.le))).trans hlin
  have herr_trunc :
      ‖(trunc F Qx * trunc F Qy - Qx * Qy).ofConv (k : Filter.Germ (U : Filter ι) M)‖ ≤ ε / 2 := by
    have hQx_le : ‖Qx‖ ≤ ‖x‖ := (norm_atomicUltralimitLinear_le U _).trans (norm_ofLp_le_norm U x)
    have hQy_le : ‖trunc F Qy‖ ≤ ‖y‖ := (norm_trunc_le F Qy).trans <|
      (norm_atomicUltralimitLinear_le U _).trans (norm_ofLp_le_norm U y)
    have hsub : trunc F Qx * trunc F Qy - Qx * Qy =
        (trunc F Qx - Qx) * trunc F Qy + Qx * (trunc F Qy - Qy) := by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]
    exact (norm_ofConv_apply_le _ _).trans <| (congrArg norm hsub).le.trans <|
      (norm_add_le _ _).trans <| (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans <|
        (add_le_add (mul_le_mul hFx_F.le hQy_le (norm_nonneg _) hδ_pos.le)
          ((mul_le_mul_of_nonneg_left hFy_F.le (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hQx_le hδ_pos.le))).trans hlin
  rw [show Qxy.ofConv (k : Filter.Germ (U : Filter ι) M) - (Qx * Qy).ofConv ↑k =
      (trunc F Qx * trunc F Qy - Qx * Qy).ofConv ↑k +
        (atomicUltralimitLinear U (BanachUltrapower.ofLp U (x' * y + xF * y'))).ofConv ↑k by
    rw [hQxy_split, ofConv_add_apply, ofConv_sub_apply, sub_add_eq_add_sub, add_comm]]
  exact (norm_add_le _ _).trans (by linarith)

/-- **The contractive atomic ultralimit Banach algebra homomorphism**
`Q : BanachUltrapower U (MonoidLpOneAlgebra 𝕜 M) →ₐ[𝕜] MonoidLpOneAlgebra 𝕜 (Filter.Germ U M)`
for any cancellative monoid `M` and proper nontrivially normed field `𝕜`. -/
def atomicUltralimitAlgHom [CancelMonoid M] :
    BanachUltrapower U (MonoidLpOneAlgebra 𝕜 M) →ₐ[𝕜]
      MonoidLpOneAlgebra 𝕜 (Filter.Germ (U : Filter ι) M) :=
  AlgHom.ofLinearMap (atomicUltralimitLinear (𝕜 := 𝕜) (M := M) U).toLinearMap
    (by
      change atomicUltralimitLinear U (BanachUltrapower.const U 1) = 1
      rw [atomicUltralimitLinear_const, one_def, mapDomainLinear_single]; rfl)
    (by exact atomicUltralimitLinear_map_mul U)

/-- `atomicUltralimitAlgHom U` agrees pointwise with `atomicUltralimitLinear U`. -/
theorem atomicUltralimitAlgHom_def [CancelMonoid M]
    (u : BanachUltrapower U (MonoidLpOneAlgebra 𝕜 M)) :
    atomicUltralimitAlgHom U u = atomicUltralimitLinear U u := (rfl)

/-- `atomicUltralimitAlgHom U` is norm-contractive: `‖atomicUltralimitAlgHom U u‖ ≤ ‖u‖`. -/
theorem norm_atomicUltralimitAlgHom_le [CancelMonoid M]
    (u : BanachUltrapower U (MonoidLpOneAlgebra 𝕜 M)) :
    ‖atomicUltralimitAlgHom U u‖ ≤ ‖u‖ := norm_atomicUltralimitLinear_le U u

/-- `atomicUltralimitAlgHom U` is continuous. -/
@[fun_prop] theorem continuous_atomicUltralimitAlgHom [CancelMonoid M] :
    Continuous (atomicUltralimitAlgHom (𝕜 := 𝕜) (M := M) U) :=
  (atomicUltralimitLinear (𝕜 := 𝕜) (M := M) U).continuous

/-- Coordinatewise ultralimit characterization of `atomicUltralimitAlgHom U` on `mk U x hx`. -/
theorem tendsto_ofConv_atomicUltralimitAlgHom [CancelMonoid M]
    {x : ι → MonoidLpOneAlgebra 𝕜 M} (hx : Bornology.IsBounded (Set.range x)) (k : ι → M) :
    Tendsto (fun i : ι ↦ (x i).ofConv (k i)) (U : Filter ι)
      (𝓝 ((atomicUltralimitAlgHom U (BanachUltrapower.mk U x hx)).ofConv
        (k : Filter.Germ (U : Filter ι) M))) := tendsto_ofConv_atomicUltralimitLinear U hx k

@[simp, grind =] theorem atomicUltralimitAlgHom_const [CancelMonoid M]
    (a : MonoidLpOneAlgebra 𝕜 M) :
    atomicUltralimitAlgHom U (BanachUltrapower.const U a) =
      mapDomain (Filter.Germ.constMonoidHom (U : Filter ι)) a := atomicUltralimitLinear_const U a

@[simp, grind =] theorem atomicUltralimitAlgHom_mk_single [CancelMonoid M]
    (g : ι → M) {c : ι → 𝕜} (hc : Bornology.IsBounded (Set.range c))
    (hgc : Bornology.IsBounded (Set.range fun i : ι ↦ single (g i) (c i)) :=
      isBounded_range_single g hc) :
    atomicUltralimitAlgHom U (BanachUltrapower.mk U (fun i : ι ↦ single (g i) (c i)) hgc) =
      single (g : Filter.Germ (U : Filter ι) M) ((U : Filter ι).limUnder c) :=
  atomicUltralimitLinear_mk_single U g hc hgc

end AtomicUltralimitAlgHom

/-! ### Non-vacuity witnesses and sharpness of `[CancelMonoid M]` -/

section Witnesses

/-- Non-vacuity witness on `Multiplicative ℤ` along `Filter.hyperfilter ℕ`: a norm-one moving
point-mass class whose image under `atomicUltralimitAlgHom` is a non-constant germ point mass. -/
theorem exists_nonconst_atomicUltralimitAlgHom_witness :
    let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
    ∃ u : BanachUltrapower U (MonoidLpOneAlgebra ℂ (Multiplicative ℤ)),
      ‖u‖ = 1 ∧ ‖atomicUltralimitAlgHom U u‖ = 1 ∧
        ∀ m : Multiplicative ℤ,
          atomicUltralimitAlgHom U u ≠
            mapDomain (Filter.Germ.constMonoidHom (U : Filter ℕ)) (single m 1) := by
  intro U; let g : ℕ → Multiplicative ℤ := fun n ↦ Multiplicative.ofAdd (n : ℤ)
  have hc : Bornology.IsBounded (Set.range fun _ : ℕ ↦ (1 : ℂ)) :=
    isBounded_range_of_norm_le fun _ ↦ le_rfl
  let u := BanachUltrapower.mk U (fun n ↦ single (g n) (1 : ℂ)) (isBounded_range_single g hc)
  have hQ : atomicUltralimitAlgHom U u =
      single (g : Filter.Germ (U : Filter ℕ) (Multiplicative ℤ)) (1 : ℂ) := by
    rw [atomicUltralimitAlgHom_mk_single U g hc, tendsto_const_nhds.limUnder_eq]
  refine ⟨u, tendsto_nhds_unique (BanachUltrapower.tendsto_norm_mk U _) (by simp),
    by rw [hQ, norm_single, norm_one], fun m hm ↦ ?_⟩
  rw [hQ, mapDomain_single, Filter.Germ.constMonoidHom_apply] at hm
  have hgerm : (g : Filter.Germ (U : Filter ℕ) (Multiplicative ℤ)) = ↑m := by
    by_contra hne
    have hval := congrArg (fun a : MonoidLpOneAlgebra ℂ _ ↦ a.ofConv ↑g) hm
    rw [ofConv_single_self, ofConv_single_of_ne _ hne] at hval; exact one_ne_zero hval
  have hfin : {n : ℕ | g n = m}.Finite :=
    (Set.finite_singleton (Multiplicative.toAdd m).toNat).subset fun n hn ↦ by
      have hz : (n : ℤ) = Multiplicative.toAdd m := by
        simpa [g] using congrArg Multiplicative.toAdd hn
      simp [← hz]
  exact Filter.notMem_hyperfilter_of_finite hfin (Filter.Germ.coe_eq.1 hgerm)

/-- **Sharpness of `[CancelMonoid M]` for multiplicativity of `atomicUltralimitLinear`**:
on the canonical non-cancellative commutative monoid `ℕ → ℕ` under pointwise multiplication,
along `U = Filter.hyperfilter ℕ`, a norm-one diffuse sequence satisfies
`atomicUltralimitLinear U u = 0` while `atomicUltralimitLinear U (u * u) ≠ 0`. -/
theorem exists_commMonoid_atomicUltralimitLinear_mul_ne :
    let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
    ∃ u : BanachUltrapower U (MonoidLpOneAlgebra ℂ (ℕ → ℕ)),
      atomicUltralimitLinear U u = 0 ∧
        atomicUltralimitLinear U (u * u) ≠
          atomicUltralimitLinear U u * atomicUltralimitLinear U u := by
  intro U; let e : ℕ → (ℕ → ℕ) := fun j ↦ Pi.single j 1
  have he_inj : Function.Injective e := fun i j hij ↦ by
    by_contra hne; have hval := congrFun hij i; dsimp only [e] at hval
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval; exact one_ne_zero hval
  have he_mul_ne : ∀ {i j : ℕ}, i ≠ j → e i * e j = 0 := fun {i j} hij ↦ by
    ext r; change e i r * e j r = 0
    by_cases hri : r = i
    · subst hri; simp [e, Pi.single_eq_of_ne hij]
    · simp [e, Pi.single_eq_of_ne hri]
  have he_ne_zero : ∀ j : ℕ, e j ≠ 0 := fun j hj ↦ by
    have h := congrFun hj j; dsimp only [e] at h; rw [Pi.single_eq_same] at h; exact one_ne_zero h
  have hinv : ∀ n : ℕ, ‖((n + 1 : ℂ)⁻¹)‖ = ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    rw [norm_inv, ← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  let x : ℕ → MonoidLpOneAlgebra ℂ (ℕ → ℕ) := fun n ↦
    ((n + 1 : ℂ)⁻¹) • ∑ j ∈ Finset.range (n + 1), single (e j) (1 : ℂ)
  have hx_norm_le : ∀ n : ℕ, ‖x n‖ ≤ 1 := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc ‖x n‖ = ((n : ℝ) + 1)⁻¹ * ‖∑ j ∈ Finset.range (n + 1), single (e j) (1 : ℂ)‖ := by
          rw [norm_smul, hinv]
      _ ≤ ((n : ℝ) + 1)⁻¹ * ∑ _j ∈ Finset.range (n + 1), ‖(1 : ℂ)‖ := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_single]))
          (inv_nonneg.2 hpos.le)
      _ = 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, norm_one, mul_one,
          Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ hpos.ne']
  have hx_bdd := isBounded_range_of_norm_le hx_norm_le
  let u := BanachUltrapower.mk U x hx_bdd
  have hx_coord_le : ∀ n : ℕ, ∀ m : ℕ → ℕ, ‖(x n).ofConv m‖ ≤ ((n : ℝ) + 1)⁻¹ := fun n m ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show (x n).ofConv m = ((n + 1 : ℂ)⁻¹) *
        ∑ j ∈ Finset.range (n + 1), (single (e j) (1 : ℂ)).ofConv m by
      simp [x, ofConv_sum_apply], norm_mul, hinv]
    suffices hsum : ‖∑ j ∈ Finset.range (n + 1), (single (e j) (1 : ℂ)).ofConv m‖ ≤ 1 by
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hpos.le)).trans_eq (mul_one _)
    by_cases hex : ∃ j ∈ Finset.range (n + 1), m = e j
    · rcases hex with ⟨j₀, hj₀, rfl⟩; rw [Finset.sum_eq_single j₀]
      · simp
      · exact fun _ _ hjj₀ ↦ ofConv_single_of_ne _ fun h ↦ hjj₀ (he_inj h.symm)
      · exact fun hnot ↦ absurd hj₀ hnot
    · push Not at hex
      rw [Finset.sum_eq_zero fun j hj ↦ ofConv_single_of_ne _ (hex j hj), norm_zero]
      exact zero_le_one
  have htend_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) (U : Filter ℕ) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mono_left Nat.hyperfilter_le_atTop
  have hQu : atomicUltralimitLinear U u = 0 := by
    ext γ; refine Filter.Germ.inductionOn γ fun k ↦ ?_
    rw [ofConv_zero_apply]
    exact tendsto_nhds_unique (tendsto_ofConv_atomicUltralimitLinear U hx_bdd k)
      (squeeze_zero_norm (fun n ↦ hx_coord_le n (k n)) htend_inv)
  refine ⟨u, hQu, ?_⟩; rw [hQu, zero_mul]; intro hcontra
  have hx2_bdd := isBounded_range_of_norm_le fun n : ℕ ↦ (norm_mul_le (x n) (x n)).trans <|
    (mul_le_mul (hx_norm_le n) (hx_norm_le n) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hval0 : (atomicUltralimitLinear U (u * u)).ofConv
      ((0 : ℕ → ℕ) : Filter.Germ (U : Filter ℕ) (ℕ → ℕ)) = 0 := by rw [hcontra, ofConv_zero_apply]
  have hx2_at_zero : ∀ n : ℕ, (x n * x n).ofConv (0 : ℕ → ℕ) = 1 - ((n + 1 : ℂ)⁻¹) := fun n ↦ by
    have hpos_c : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    let S : MonoidLpOneAlgebra ℂ (ℕ → ℕ) := ∑ j ∈ Finset.range (n + 1), single (e j) (1 : ℂ)
    have hSS : S * S = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        single (e i * e j) (1 : ℂ) := by
      dsimp only [S]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [single_mul_single, mul_one]
    rw [show x n * x n = (((n + 1 : ℂ)⁻¹) * ((n + 1 : ℂ)⁻¹)) • (S * S) by
      change (((n + 1 : ℂ)⁻¹) • S) * (((n + 1 : ℂ)⁻¹) • S) = _
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul], hSS,
      ofConv_smul_apply, ofConv_sum_apply]
    have hinner : ∀ i ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (n + 1), (single (e i * e j) (1 : ℂ)).ofConv 0) = (n : ℂ) := by
      intro i hi; rw [← Finset.add_sum_erase (Finset.range (n + 1)) _ hi]
      have hei2 : e i * e i = e i := by
        ext r; change e i r * e i r = e i r; by_cases hr : r = i <;> simp [e, hr]
      rw [hei2, ofConv_single_of_ne _ (he_ne_zero i).symm, zero_add,
        Finset.sum_congr rfl fun j hj ↦ by
          rw [he_mul_ne (Ne.symm (Finset.ne_of_mem_erase hj)), ofConv_single_self],
        Finset.sum_const, Finset.card_erase_of_mem hi, Finset.card_range, Nat.add_sub_cancel]; simp
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [ofConv_sum_apply, hinner i hi]]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hpos_c]; ring
  have htend_one : Tendsto (fun n : ℕ ↦ (x n * x n).ofConv (0 : ℕ → ℕ)) (U : Filter ℕ) (𝓝 1) :=
    by simpa [hx2_at_zero] using (tendsto_const_nhds (x := (1 : ℂ))).sub <|
      tendsto_zero_iff_norm_tendsto_zero.mpr (htend_inv.congr fun n ↦ (hinv n).symm)
  have htend_zero : Tendsto (fun n : ℕ ↦ (x n * x n).ofConv (0 : ℕ → ℕ)) (U : Filter ℕ) (𝓝 0) := by
    have h := tendsto_ofConv_atomicUltralimitLinear U hx2_bdd (fun _ : ℕ ↦ (0 : ℕ → ℕ))
    rw [BanachUltrapower.mk_mul U hx_bdd hx_bdd hx2_bdd] at h
    exact hval0 ▸ h
  exact one_ne_zero (tendsto_nhds_unique htend_one htend_zero)

end Witnesses
end MonoidLpOneAlgebra
end DiscreteConvolution
