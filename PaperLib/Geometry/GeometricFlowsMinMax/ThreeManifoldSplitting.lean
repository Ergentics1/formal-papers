module

public import PaperLib.Topology.Manifold.Ellipticization
public import TauCeti.Geometry.Manifold.Riemannian.GeometricStructure.Basic
public import TauCeti.LowDimTopology.JSJDecomposition

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Manifold.ConnectedSum.Topology
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Three-Manifold Connected-Sum Splitting and Lens Space Seifert Fibrations

Self-contained standard-axioms topological theorems for 3-manifold prime splitting and lens space
Seifert fibrations:

* `PaperLib.Geometry.GeometricFlowsMinMax.isSeifertFibered_lensSpace_aux`: explicit two-chart
  Seifert fibration of every 3-dimensional lens space `TauCeti.LensSpace m ℓ`.
* `PaperLib.Geometry.GeometricFlowsMinMax.isSphereBoundsBall_of_homeomorph`: homeomorphism
  invariance of `TauCeti.IsSphereBoundsBall`.
* `PaperLib.Geometry.GeometricFlowsMinMax.isSmoothIteratedConnectedSum_trans_diffeomorph`:
  diffeomorphism invariance of `PaperLib.Topology.Manifold.IsSmoothIteratedConnectedSum`.
* `nonempty_homeomorph_sphere_or_factor_of_isSmoothIteratedConnectedSum`: every irreducible
  (`IsSphereBoundsBall`) iterated smooth connected sum of closed connected smooth 3-manifolds is
  homeomorphic to `S³` or to one of its factors.
-/

public noncomputable section

open Function Manifold Metric Module Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace PaperLib.Geometry.GeometricFlowsMinMax

universe u

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact


/-- Every 3-dimensional lens space `L(m; ℓ₀, ℓ₁)` admits a genuine topological Seifert fibration,
descended from the diagonal Hopf circle action on `S³ ⊆ ℂ²` onto the two solid tori `{z₀ ≠ 0}` and
`{z₁ ≠ 0}`. -/
theorem isSeifertFibered_lensSpace_aux (m : ℕ) [NeZero m] (ℓ : Fin 2 → (ZMod m)ˣ) :
    IsSeifertFibered (LensSpace m ℓ) := by
  classical
  let S := sphere (0 : EuclideanSpace ℂ (Fin 2)) 1
  let mk : S → LensSpace m ℓ := LensSpace.mk m ℓ
  have hnorm_sq (x : S) : ‖x.1 0‖ ^ 2 + ‖x.1 1‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq x.1
    rw [mem_sphere_zero_iff_norm.mp x.2, one_pow, Fin.sum_univ_two] at h
    exact h.symm
  have hnorm_sq_ij (i : Fin 2) (x : S) : ‖x.1 i‖ ^ 2 + ‖x.1 (i + 1)‖ ^ 2 = 1 := by
    fin_cases i
    · simpa using hnorm_sq x
    · simpa [add_comm] using hnorm_sq x
  have hne_ij (i : Fin 2) : i + 1 ≠ i := by fin_cases i <;> decide
  have hsmul_mem (t : Circle) (x : S) : (t : ℂ) • x.1 ∈ S := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Circle.norm_coe, one_mul,
      mem_sphere_zero_iff_norm.mp x.2]
  have htoCircle_pow_m (c : ZMod m) : (ZMod.toCircle c) ^ (m : ℤ) = 1 := by
    rw [zpow_natCast, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have htoCircle_zpow (c : ZMod m) (n : ℤ) :
      (ZMod.toCircle c) ^ n = ZMod.toCircle ((n : ZMod m) * c) := by
    rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul]
  have hrot_val (a : Multiplicative (ZMod m)) (x : S) :
      (lensRotation m ℓ a • x).1 = lensRotation m ℓ a x.1 :=
    LinearIsometryEquiv.coe_smul_unitSphere (lensRotation m ℓ a) x
  have hrot_apply (a : Multiplicative (ZMod m)) (x : S) (idx : Fin 2) :
      (lensRotation m ℓ a • x).1 idx =
        (ZMod.toCircle ((ℓ idx : ZMod m) * a.toAdd) : ℂ) * x.1 idx := by
    rw [hrot_val, lensRotation_apply]
  -- Descended Hopf circle fibration on `LensSpace m ℓ`.
  let r : Setoid (LensSpace m ℓ) :=
    { r := fun p q ↦ ∃ x y : S, mk x = p ∧ mk y = q ∧ ∃ t : Circle, (t : ℂ) • x.1 = y.1
      iseqv :=
        { refl := fun p ↦ by
            obtain ⟨x, rfl⟩ := LensSpace.mk_surjective m ℓ p
            exact ⟨x, x, rfl, rfl, 1, by simp⟩
          symm := by
            rintro p q ⟨x, y, rfl, rfl, t, ht⟩
            refine ⟨y, x, rfl, rfl, t⁻¹, ?_⟩
            rw [← ht, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
          trans := by
            rintro p q s ⟨x₁, y₁, rfl, hq1, t₁, ht₁⟩ ⟨x₂, y₂, hq2, rfl, t₂, ht₂⟩
            obtain ⟨a, ha⟩ := (LensSpace.mk_eq_mk_iff m ℓ y₁ x₂).mp (hq1.trans hq2.symm)
            refine ⟨x₁, lensRotation m ℓ a • y₂, rfl, LensSpace.mk_lensRotation_smul m ℓ a y₂,
              t₂ * t₁, ?_⟩
            ext idx
            have h1 : (t₁ : ℂ) * x₁.1 idx = y₁.1 idx := by
              simpa [PiLp.smul_apply] using
                congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v idx) ht₁
            have h2 : (t₂ : ℂ) * x₂.1 idx = y₂.1 idx := by
              simpa [PiLp.smul_apply] using
                congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v idx) ht₂
            have h3 : (ZMod.toCircle ((ℓ idx : ZMod m) * a.toAdd) : ℂ) * x₂.1 idx = y₁.1 idx := by
              simpa [lensRotation_apply] using
                congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v idx) ha
            change ((t₂ * t₁ : Circle) : ℂ) * x₁.1 idx = (lensRotation m ℓ a • y₂).1 idx
            rw [Circle.coe_mul, hrot_apply, ← h2]
            calc (t₂ : ℂ) * (t₁ : ℂ) * x₁.1 idx
                = (t₂ : ℂ) * ((t₁ : ℂ) * x₁.1 idx) := by ring
              _ = (t₂ : ℂ) * ((ZMod.toCircle ((ℓ idx : ZMod m) * a.toAdd) : ℂ) * x₂.1 idx) := by
                  rw [h1, ← h3]
              _ = (ZMod.toCircle ((ℓ idx : ZMod m) * a.toAdd) : ℂ) * ((t₂ : ℂ) * x₂.1 idx) := by
                  ring } }
  let mkCircle (z : ℂ) (hz : z ≠ 0) : Circle :=
    ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]⟩
  have hmkCircle_mul (c : Circle) (z : ℂ) (hz : z ≠ 0) :
      mkCircle ((c : ℂ) * z) (mul_ne_zero (Circle.coe_ne_zero c) hz) = c * mkCircle z hz := by
    apply Subtype.ext
    change ((c : ℂ) * z) / (‖(c : ℂ) * z‖ : ℂ) = (c : ℂ) * (z / (‖z‖ : ℂ))
    rw [norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
  have hV_open : IsOpen {a : SolidTorus | ‖(a.1 : ℂ)‖ < 1} :=
    isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
  -- Build a Seifert chart on the solid torus `U_i = mk '' {x | x.1 i ≠ 0}` for each `i : Fin 2`.
  have hchart (i : Fin 2) :
      ∃ p' q' : ℤ, 0 < q' ∧ IsCoprime p' q' ∧
        ∃ e : OpenPartialHomeomorph (LensSpace m ℓ) SolidTorus,
          e.source = mk '' {x : S | x.1 i ≠ 0} ∧ IsSeifertChart r p' q' e := by
    let j : Fin 2 := i + 1
    let k : ℤ := (((ℓ j * (ℓ i)⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℤ)
    have hk_mod : (k : ZMod m) * (ℓ i : ZMod m) = (ℓ j : ZMod m) := by
      have hk_eq : (k : ZMod m) = ((ℓ j * (ℓ i)⁻¹ : (ZMod m)ˣ) : ZMod m) := by
        simp [k]
      rw [hk_eq, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
    let Si : Set S := {x : S | x.1 i ≠ 0}
    let Ui : Set (LensSpace m ℓ) := mk '' Si
    let V : Set SolidTorus := {a : SolidTorus | ‖(a.1 : ℂ)‖ < 1}
    have hSi_open : IsOpen Si :=
      isOpen_ne_fun ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)
        continuous_const
    have hSi_rot (a : Multiplicative (ZMod m)) (x : S) :
        (lensRotation m ℓ a • x) ∈ Si ↔ x ∈ Si := by
      change (lensRotation m ℓ a • x).1 i ≠ 0 ↔ x.1 i ≠ 0
      rw [hrot_apply]
      simp [Circle.coe_ne_zero]
    have hmk_mem_Ui (x : S) : mk x ∈ Ui ↔ x ∈ Si := by
      constructor
      · rintro ⟨y, hy, hyx⟩
        obtain ⟨a, ha⟩ := (LensSpace.mk_eq_mk_iff m ℓ y x).mp hyx
        have hax : lensRotation m ℓ a • x = y := Subtype.ext ((hrot_val a x).trans ha)
        exact (hSi_rot a x).mp (hax.symm ▸ hy)
      · intro hx; exact ⟨x, hx, rfl⟩
    have hUi_open : IsOpen Ui := (LensSpace.isOpenQuotientMap_mk m ℓ).isOpenMap _ hSi_open
    have hcl_mem (z : ℂ) : (if ‖z‖ ≤ 1 then z else 0) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]; split_ifs with h <;> [exact h; simp]
    let φ : S → SolidTorus := fun x ↦
      if hx : x.1 i ≠ 0 then
        let w : Circle := mkCircle (x.1 i) hx
        let z : ℂ := ((w ^ (-k) : Circle) : ℂ) * x.1 j
        (⟨if ‖z‖ ≤ 1 then z else 0, hcl_mem z⟩, w ^ (m : ℤ))
      else
        (⟨0, mem_closedBall_self zero_le_one⟩, 1)
    have hφ_val {x : S} (hx : x.1 i ≠ 0) :
        ((φ x).1 : ℂ) = (((mkCircle (x.1 i) hx) ^ (-k) : Circle) : ℂ) * x.1 j ∧
        (φ x).2 = (mkCircle (x.1 i) hx) ^ (m : ℤ) := by
      have hz_le : ‖(((mkCircle (x.1 i) hx) ^ (-k) : Circle) : ℂ) * x.1 j‖ ≤ 1 := by
        rw [norm_mul, Circle.norm_coe, one_mul]
        have hsq := hnorm_sq_ij i x
        nlinarith [sq_nonneg ‖x.1 i‖, norm_nonneg (x.1 j)]
      dsimp only [φ]
      rw [dite_eq_left hx]
      dsimp only
      rw [ite_eq_left hz_le]
      exact ⟨rfl, rfl⟩
    have hφ_mem_V {x : S} (hx : x.1 i ≠ 0) : φ x ∈ V := by
      rw [mem_ofPred_eq, (hφ_val hx).1, norm_mul, Circle.norm_coe, one_mul]
      have hsq := hnorm_sq_ij i x
      have hpos : 0 < ‖x.1 i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      nlinarith [norm_nonneg (x.1 j)]
    have hφ_inv (a : Multiplicative (ZMod m)) (x : S) : φ (lensRotation m ℓ a • x) = φ x := by
      by_cases hx : x.1 i ≠ 0
      · have hax : (lensRotation m ℓ a • x).1 i ≠ 0 := (hSi_rot a x).mpr hx
        have hw : mkCircle ((lensRotation m ℓ a • x).1 i) hax =
            ZMod.toCircle ((ℓ i : ZMod m) * a.toAdd) * mkCircle (x.1 i) hx := by
          have heq : (lensRotation m ℓ a • x).1 i =
              (ZMod.toCircle ((ℓ i : ZMod m) * a.toAdd) : ℂ) * x.1 i := hrot_apply a x i
          simpa only [heq] using
            hmkCircle_mul (ZMod.toCircle ((ℓ i : ZMod m) * a.toAdd)) (x.1 i) hx
        refine Prod.ext (Subtype.ext ?_) ?_
        · rw [(hφ_val hax).1, (hφ_val hx).1, hw, mul_zpow, Circle.coe_mul, hrot_apply a x j]
          have hcancel :
              (((ZMod.toCircle ((ℓ i : ZMod m) * a.toAdd)) ^ (-k) : Circle) : ℂ) *
                (ZMod.toCircle ((ℓ j : ZMod m) * a.toAdd) : ℂ) = 1 := by
            rw [← Circle.coe_mul, htoCircle_zpow, ← AddChar.map_add_eq_mul]
            have h0 : ((-k : ℤ) : ZMod m) * ((ℓ i : ZMod m) * a.toAdd) +
                (ℓ j : ZMod m) * a.toAdd = 0 := by
              rw [Int.cast_neg, neg_mul, ← mul_assoc, hk_mod, neg_add_cancel]
            rw [h0, AddChar.map_zero_eq_one, Circle.coe_one]
          calc (((ZMod.toCircle ((ℓ i : ZMod m) * a.toAdd)) ^ (-k) : Circle) : ℂ) *
                (((mkCircle (x.1 i) hx) ^ (-k) : Circle) : ℂ) *
                ((ZMod.toCircle ((ℓ j : ZMod m) * a.toAdd) : ℂ) * x.1 j)
              = ((((ZMod.toCircle ((ℓ i : ZMod m) * a.toAdd)) ^ (-k) : Circle) : ℂ) *
                  (ZMod.toCircle ((ℓ j : ZMod m) * a.toAdd) : ℂ)) *
                  ((((mkCircle (x.1 i) hx) ^ (-k) : Circle) : ℂ) * x.1 j) := by ring
            _ = (((mkCircle (x.1 i) hx) ^ (-k) : Circle) : ℂ) * x.1 j := by rw [hcancel, one_mul]
        · rw [(hφ_val hax).2, (hφ_val hx).2, hw, mul_zpow, htoCircle_pow_m, one_mul]
      · have hax : ¬ (lensRotation m ℓ a • x).1 i ≠ 0 := fun h ↦ hx ((hSi_rot a x).mp h)
        simp only [φ, dite_eq_right hx, dite_eq_right hax]
    let Φ : LensSpace m ℓ → SolidTorus := LensSpace.lift m ℓ φ hφ_inv
    have hΦ_mk (x : S) : Φ (mk x) = φ x := LensSpace.lift_mk m ℓ φ hφ_inv x
    have hφ_cont : ContinuousOn φ Si := by
      have hw_cont : ContinuousOn (fun x : S ↦ x.1 i / (‖x.1 i‖ : ℂ)) Si :=
        ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).continuousOn.div
          (Complex.continuous_ofReal.comp (continuous_norm.comp
            ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val))).continuousOn
          fun x hx ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
      let wFn : S → Circle := fun x ↦ if hx : x.1 i ≠ 0 then mkCircle (x.1 i) hx else 1
      have hmkC_cont : ContinuousOn wFn Si := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.subtype_mk ?_ _
        have heq : (fun x : Si ↦ (wFn x.1 : ℂ)) =
            Si.domRestrict (fun x : S ↦ x.1 i / (‖x.1 i‖ : ℂ)) := by
          ext ⟨x, hx⟩
          change ((if h : x.1 i ≠ 0 then mkCircle (x.1 i) h else 1 : Circle) : ℂ) =
            x.1 i / (‖x.1 i‖ : ℂ)
          have hx' : x.1 i ≠ 0 := hx
          rw [dite_eq_left hx']
        change Continuous (fun x : Si ↦ (wFn x.1 : ℂ))
        rw [heq]
        exact continuousOn_iff_continuous_domRestrict.mp hw_cont
      have h1 : ContinuousOn (fun x : S ↦ ((φ x).1 : ℂ)) Si := by
        have hzpow : Continuous (fun w : Circle ↦ w ^ (-k)) := continuous_zpow (-k)
        refine ((continuous_subtype_val.comp hzpow).comp_continuousOn hmkC_cont |>.mul
          ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val).continuousOn).congr
          fun x hx ↦ ?_
        change ((φ x).1 : ℂ) = ((wFn x ^ (-k) : Circle) : ℂ) * x.1 j
        have hx' : x.1 i ≠ 0 := hx
        rw [(hφ_val hx').1]
        simp only [wFn, dite_eq_left hx']
      have h2 : ContinuousOn (fun x : S ↦ (φ x).2) Si := by
        have hzpow : Continuous (fun w : Circle ↦ w ^ (m : ℤ)) := continuous_zpow (m : ℤ)
        refine (hzpow.comp_continuousOn hmkC_cont).congr fun x hx ↦ ?_
        change (φ x).2 = (wFn x) ^ (m : ℤ)
        have hx' : x.1 i ≠ 0 := hx
        rw [(hφ_val hx').2]
        simp only [wFn, dite_eq_left hx']
      exact (continuousOn_iff_continuous_domRestrict.mpr
        ((continuousOn_iff_continuous_domRestrict.mp h1).subtype_mk _)).prodMk h2
    have hΦ_cont : ContinuousOn Φ Ui := by
      rw [continuousOn_open_iff hUi_open]
      intro W hW
      have hpre : mk ⁻¹' (Ui ∩ Φ ⁻¹' W) = Si ∩ φ ⁻¹' W := by
        ext x; simp [hmk_mem_Ui, hΦ_mk]
      rw [← (LensSpace.isOpenQuotientMap_mk m ℓ).isQuotientMap.isOpen_preimage, hpre]
      exact (continuousOn_open_iff hSi_open).mp hφ_cont W hW
    have hΦ_inj : InjOn Φ Ui := by
      rintro p hp q hq hpq
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨y, hy, rfl⟩ := hq
      rw [hΦ_mk, hΦ_mk] at hpq
      have h1 : ((φ x).1 : ℂ) = ((φ y).1 : ℂ) := congrArg (fun a : SolidTorus ↦ (a.1 : ℂ)) hpq
      have h2 : (φ x).2 = (φ y).2 := congrArg Prod.snd hpq
      rw [(hφ_val hx).1, (hφ_val hy).1] at h1
      rw [(hφ_val hx).2, (hφ_val hy).2] at h2
      have hwm : (mkCircle (y.1 i) hy * (mkCircle (x.1 i) hx)⁻¹) ^ m = 1 := by
        have h2' : (mkCircle (x.1 i) hx) ^ m = (mkCircle (y.1 i) hy) ^ m := by
          exact_mod_cast h2
        rw [mul_pow, inv_pow, ← h2', mul_inv_cancel]
      have hroot : toUnits (mkCircle (y.1 i) hy * (mkCircle (x.1 i) hx)⁻¹) ∈
          rootsOfUnity m Circle := by
        rw [mem_rootsOfUnity']
        exact hwm
      obtain ⟨c, hc⟩ := (bijective_rootsOfUnityAddChar m).2 ⟨_, hroot⟩
      have hc' : ZMod.toCircle c = mkCircle (y.1 i) hy * (mkCircle (x.1 i) hx)⁻¹ := by
        have := congrArg (fun u : rootsOfUnity m Circle ↦ (u.val : Circle)) hc
        simpa [ZMod.rootsOfUnityAddChar_val] using this
      let a : Multiplicative (ZMod m) := Multiplicative.ofAdd (((ℓ i)⁻¹ : (ZMod m)ˣ) * c)
      have hwa : ZMod.toCircle ((ℓ i : ZMod m) * a.toAdd) =
          mkCircle (y.1 i) hy * (mkCircle (x.1 i) hx)⁻¹ := by
        have hmul : (ℓ i : ZMod m) * a.toAdd = c := by
          simp [a, ← mul_assoc]
        rw [hmul, hc']
      have hwy : mkCircle (y.1 i) hy =
          ZMod.toCircle ((ℓ i : ZMod m) * a.toAdd) * mkCircle (x.1 i) hx := by
        rw [hwa, inv_mul_cancel_right]
      have hnj : ‖x.1 j‖ = ‖y.1 j‖ := by
        have hn := congrArg norm h1
        simpa only [norm_mul, Circle.norm_coe, one_mul] using hn
      have hni : ‖x.1 i‖ = ‖y.1 i‖ := by
        have hsqx := hnorm_sq_ij i x
        have hsqy := hnorm_sq_ij i y
        change ‖x.1 (i + 1)‖ = ‖y.1 (i + 1)‖ at hnj
        have hsq : ‖x.1 i‖ ^ 2 = ‖y.1 i‖ ^ 2 := by rw [hnj] at hsqx; linarith
        nlinarith [norm_nonneg (x.1 i), norm_nonneg (y.1 i)]
      refine ((LensSpace.mk_eq_mk_iff m ℓ x y).mpr ⟨a⁻¹, ?_⟩)
      suffices hrot : lensRotation m ℓ a x.1 = y.1 by
        rw [← hrot, map_inv]
        exact (lensRotation m ℓ a).symm_apply_apply x.1
      ext idx
      have hidx : idx = i ∨ idx = j := by fin_cases idx <;> fin_cases i <;> simp [j]
      rcases hidx with hEq | hEq
      · rw [hEq]; simp only [lensRotation_apply]
        have hx_eq : x.1 i = (‖x.1 i‖ : ℂ) * (mkCircle (x.1 i) hx : ℂ) := by
          change x.1 i = (‖x.1 i‖ : ℂ) * (x.1 i / (‖x.1 i‖ : ℂ))
          rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))]
        have hy_eq : y.1 i = (‖y.1 i‖ : ℂ) * (mkCircle (y.1 i) hy : ℂ) := by
          change y.1 i = (‖y.1 i‖ : ℂ) * (y.1 i / (‖y.1 i‖ : ℂ))
          rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy))]
        rw [hy_eq, ← hni, hwy, Circle.coe_mul]
        conv_lhs => rw [hx_eq]
        ring
      · rw [hEq]; simp only [lensRotation_apply]
        have h1' : y.1 j = (((mkCircle (y.1 i) hy) ^ k : Circle) : ℂ) *
            ((((mkCircle (x.1 i) hx) ^ (-k) : Circle) : ℂ) * x.1 j) := by
          rw [h1, ← mul_assoc, ← Circle.coe_mul, zpow_neg, mul_inv_cancel, Circle.coe_one, one_mul]
        rw [h1', hwy, mul_zpow, Circle.coe_mul, mul_assoc, ← mul_assoc _ _ (x.1 j),
          ← Circle.coe_mul, zpow_neg, mul_inv_cancel, Circle.coe_one, one_mul, htoCircle_zpow,
          ← mul_assoc, hk_mod]
    -- Lift any `(z, w)` with `‖z‖ ≤ 1` to a unit vector in `S`.
    have hlift_mem (z : closedBall (0 : ℂ) 1) (w : Circle) :
        (EuclideanSpace.equiv (Fin 2) ℂ).symm
          (fun idx : Fin 2 ↦ if idx = i then ((Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) : ℝ) : ℂ) * (w : ℂ)
            else ((w ^ k : Circle) : ℂ) * (z : ℂ)) ∈ S := by
      have hz1 : ‖(z : ℂ)‖ ^ 2 ≤ 1 := by
        have := mem_closedBall_zero_iff.mp z.2
        nlinarith [norm_nonneg (z : ℂ)]
      have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm
          (fun idx : Fin 2 ↦ if idx = i then ((Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) : ℝ) : ℂ) * (w : ℂ)
            else ((w ^ k : Circle) : ℂ) * (z : ℂ))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        fin_cases i
        · simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Circle.norm_coe, Real.sq_sqrt (sub_nonneg.mpr hz1)]
        · simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Circle.norm_coe, Real.sq_sqrt (sub_nonneg.mpr hz1)]
      rw [mem_sphere_zero_iff_norm]
      have hnn : 0 ≤ ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm
          (fun idx : Fin 2 ↦ if idx = i then ((Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) : ℝ) : ℂ) * (w : ℂ)
            else ((w ^ k : Circle) : ℂ) * (z : ℂ))‖ := norm_nonneg _
      nlinarith
    let liftPt (z : closedBall (0 : ℂ) 1) (w : Circle) : S :=
      ⟨(EuclideanSpace.equiv (Fin 2) ℂ).symm
        (fun idx : Fin 2 ↦ if idx = i then ((Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) : ℝ) : ℂ) * (w : ℂ)
          else ((w ^ k : Circle) : ℂ) * (z : ℂ)), hlift_mem z w⟩
    have hlift_cont : Continuous (fun p : closedBall (0 : ℂ) 1 × Circle ↦ liftPt p.1 p.2) := by
      refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp
        (continuous_pi fun idx ↦ ?_)) _
      by_cases hidx : idx = i
      · simp only [ite_eq_left hidx]
        exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub
          ((continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).pow 2)))).mul
          (continuous_subtype_val.comp continuous_snd)
      · simp only [ite_eq_right hidx]
        have hzpow : Continuous (fun w : Circle ↦ w ^ k) := continuous_zpow k
        exact (continuous_subtype_val.comp (hzpow.comp continuous_snd)).mul
          (continuous_subtype_val.comp continuous_fst)
    have hlift_prop {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) (w : Circle) :
        liftPt z w ∈ Si ∧ φ (liftPt z w) = (z, w ^ (m : ℤ)) := by
      have hpos : 0 < 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
      have hrt : 0 < Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) := Real.sqrt_pos.mpr hpos
      have hxi : (liftPt z w).1 i = ((Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) : ℝ) : ℂ) * (w : ℂ) := by
        simp [liftPt]
      have hxj : (liftPt z w).1 j = ((w ^ k : Circle) : ℂ) * (z : ℂ) := by
        dsimp only [liftPt, j]
        simp [hne_ij i]
      have hnz : (liftPt z w).1 i ≠ 0 := by
        rw [hxi]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hrt.ne') (Circle.coe_ne_zero w)
      have hmkC : mkCircle ((liftPt z w).1 i) hnz = w := by
        apply Subtype.ext
        change (liftPt z w).1 i / (‖(liftPt z w).1 i‖ : ℂ) = (w : ℂ)
        rw [hxi, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrt.le, Circle.norm_coe, mul_one,
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hrt.ne')]
      refine ⟨hnz, Prod.ext (Subtype.ext ?_) ?_⟩
      · rw [(hφ_val hnz).1, hmkC, hxj, ← mul_assoc, ← Circle.coe_mul, zpow_neg, inv_mul_cancel,
          Circle.coe_one, one_mul]
      · rw [(hφ_val hnz).2, hmkC]
    have hm_ne : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    have hsurj_m : Surjective (fun w : Circle ↦ w ^ (m : ℤ)) := by
      have : NeZero (m : ℤ) := ⟨hm_ne⟩
      exact (Circle.isQuotientCoveringMap_zpow (m : ℤ)).surjective
    let Ψ : SolidTorus → LensSpace m ℓ := fun a ↦ mk (liftPt a.1 (hsurj_m a.2).choose)
    have hΦ_Ψ {a : SolidTorus} (ha : a ∈ V) : Ψ a ∈ Ui ∧ Φ (Ψ a) = a := by
      have h1 := hlift_prop ha (hsurj_m a.2).choose
      have hspec : (hsurj_m a.2).choose ^ (m : ℤ) = a.2 := (hsurj_m a.2).choose_spec
      refine ⟨(hmk_mem_Ui _).mpr h1.1, ?_⟩
      rw [hΦ_mk, h1.2, hspec]
    have hΨ_Φ {p : LensSpace m ℓ} (hp : p ∈ Ui) : Ψ (Φ p) = p := by
      obtain ⟨x, hx, rfl⟩ := hp
      have ha : Φ (mk x) ∈ V := by rw [hΦ_mk]; exact hφ_mem_V hx
      exact hΦ_inj (hΦ_Ψ ha).1 ⟨x, hx, rfl⟩ (hΦ_Ψ ha).2
    have hΨ_cont : ContinuousOn Ψ V := by
      intro a₀ ha₀
      have : NeZero (m : ℤ) := ⟨hm_ne⟩
      obtain ⟨w₀, hw₀⟩ := hsurj_m a₀.2
      obtain ⟨em, hwm_src, hem_eq⟩ :=
        (Circle.isQuotientCoveringMap_zpow (m : ℤ)).isCoveringMap.isLocalHomeomorph w₀
      let W : Set SolidTorus := V ∩ Prod.snd ⁻¹' em.target
      have hW_open : IsOpen W := hV_open.inter (em.open_target.preimage continuous_snd)
      have ha₀W : a₀ ∈ W := by
        refine ⟨ha₀, ?_⟩
        have hw₀' : em w₀ = a₀.2 := (congrFun hem_eq w₀).symm.trans hw₀
        rw [mem_preimage, ← hw₀']
        exact em.map_source hwm_src
      let ψLoc : SolidTorus → LensSpace m ℓ := fun a ↦ mk (liftPt a.1 (em.symm a.2))
      have hψLoc_cont : ContinuousOn ψLoc W :=
        (LensSpace.continuous_mk m ℓ).comp_continuousOn
          (hlift_cont.comp_continuousOn (continuousOn_fst.prodMk
            (em.continuousOn_invFun.comp continuousOn_snd fun (_ : SolidTorus) (h : _ ∈ W) ↦ h.2)))
      have hagree : EqOn Ψ ψLoc W := fun a ha ↦ by
        have hlift_a := hlift_prop ha.1 (em.symm a.2)
        have hem_inv : (em.symm a.2) ^ (m : ℤ) = a.2 := by
          have := congrFun hem_eq (em.symm a.2)
          rw [em.right_inv ha.2] at this
          exact this
        have hΦloc : Φ (ψLoc a) = a := by
          dsimp only [ψLoc]; rw [hΦ_mk, hlift_a.2, hem_inv]
        exact hΦ_inj (hΦ_Ψ ha.1).1 ((hmk_mem_Ui _).mpr hlift_a.1) ((hΦ_Ψ ha.1).2.trans hΦloc.symm)
      exact ((hψLoc_cont.continuousAt (hW_open.mem_nhds ha₀W)).congr
        (Filter.eventually_of_mem (hW_open.mem_nhds ha₀W)
          fun a ha ↦ (hagree ha).symm)).continuousWithinAt
    let e : OpenPartialHomeomorph (LensSpace m ℓ) SolidTorus :=
      { toFun := Φ
        invFun := Ψ
        source := Ui
        target := V
        map_source' := by rintro p ⟨x, hx, rfl⟩; rw [hΦ_mk]; exact hφ_mem_V hx
        map_target' := fun a ha ↦ (hΦ_Ψ ha).1
        left_inv' := fun p hp ↦ hΨ_Φ hp
        right_inv' := fun a ha ↦ (hΦ_Ψ ha).2
        open_source := hUi_open
        open_target := hV_open
        continuousOn_toFun := hΦ_cont
        continuousOn_invFun := hΨ_cont }
    have hφ_smul {x : S} (hx : x.1 i ≠ 0) (t : Circle) :
        ((φ ⟨(t : ℂ) • x.1, hsmul_mem t x⟩).1 : ℂ) = ((t ^ (1 - k) : Circle) : ℂ) * ((φ x).1 : ℂ) ∧
        (φ ⟨(t : ℂ) • x.1, hsmul_mem t x⟩).2 = t ^ (m : ℤ) * (φ x).2 := by
      have htx : ((t : ℂ) • x.1) i ≠ 0 := by
        simpa [PiLp.smul_apply] using mul_ne_zero (Circle.coe_ne_zero t) hx
      have hwt : mkCircle (((t : ℂ) • x.1) i) htx = t * mkCircle (x.1 i) hx := by
        simpa [PiLp.smul_apply] using hmkCircle_mul t (x.1 i) hx
      refine ⟨?_, ?_⟩
      · rw [(hφ_val htx).1, (hφ_val hx).1, hwt, mul_zpow, Circle.coe_mul]
        simp only [PiLp.smul_apply, smul_eq_mul]
        have ht1k : ((t ^ (1 - k) : Circle) : ℂ) = (t : ℂ) * ((t ^ (-k) : Circle) : ℂ) := by
          rw [← Circle.coe_mul, sub_eq_add_neg, zpow_add, zpow_one]
        rw [ht1k]; ring
      · rw [(hφ_val htx).2, (hφ_val hx).2, hwt, mul_zpow]
    obtain ⟨p', q', hq', hpq, hfibEq⟩ :=
      SolidTorus.exists_isCoprime_fiberSetoid_eq (p := 1 - k) (q := (m : ℤ)) hm_ne
    refine ⟨p', q', hq', hpq, e, rfl, ⟨?_, ?_, ?_⟩⟩
    · rintro p hp q ⟨x, y, hxp, hyq, t, hxy⟩
      have hx : x ∈ Si := (hmk_mem_Ui x).mp (hxp ▸ hp)
      have hy : y ∈ Si := by
        have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) hxy
        simp only [PiLp.smul_apply, smul_eq_mul] at h1
        change y.1 i ≠ 0
        rw [← h1]; exact mul_ne_zero (Circle.coe_ne_zero t) hx
      exact hyq ▸ (hmk_mem_Ui y).mpr hy
    · rintro a ha b hab
      rw [← hfibEq, SolidTorus.fiberSetoid_iff] at hab
      obtain ⟨t, h1, -⟩ := hab
      change ‖(b.1 : ℂ)‖ < 1
      rw [← h1, norm_mul, Circle.norm_coe, one_mul]
      exact ha
    · rintro p hp q hq
      rw [← hfibEq, SolidTorus.fiberSetoid_iff]
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨y, hy, rfl⟩ := hq
      constructor
      · rintro ⟨x', y', hx', hy', t, hxy⟩
        have hx'i : x' ∈ Si := (hmk_mem_Ui x').mp (hx'.symm ▸ (hmk_mem_Ui x).mpr hx)
        have htx' : ⟨(t : ℂ) • x'.1, hsmul_mem t x'⟩ = y' := Subtype.ext hxy
        have heq1 : Φ (mk x) = φ x' := by rw [← hx', hΦ_mk]
        have heq2 : Φ (mk y) = φ y' := by rw [← hy', hΦ_mk]
        refine ⟨t, ?_, ?_⟩
        · change ((t ^ (1 - k) : Circle) : ℂ) * ((Φ (mk x)).1 : ℂ) = ((Φ (mk y)).1 : ℂ)
          rw [heq1, heq2, ← htx', (hφ_smul hx'i t).1]
        · change t ^ (m : ℤ) * (Φ (mk x)).2 = (Φ (mk y)).2
          rw [heq1, heq2, ← htx', (hφ_smul hx'i t).2]
      · rintro ⟨t, h1, h2⟩
        change ((t ^ (1 - k) : Circle) : ℂ) * ((Φ (mk x)).1 : ℂ) = ((Φ (mk y)).1 : ℂ) at h1
        change t ^ (m : ℤ) * (Φ (mk x)).2 = (Φ (mk y)).2 at h2
        rw [hΦ_mk, hΦ_mk] at h1 h2
        let tx : S := ⟨(t : ℂ) • x.1, hsmul_mem t x⟩
        have htxi : tx ∈ Si := by
          simpa [tx, Si, PiLp.smul_apply] using mul_ne_zero (Circle.coe_ne_zero t) hx
        have hΦeq : Φ (mk tx) = Φ (mk y) := by
          rw [hΦ_mk, hΦ_mk]
          refine Prod.ext (Subtype.ext ?_) ?_
          · rw [(hφ_smul hx t).1]; exact h1
          · rw [(hφ_smul hx t).2]; exact h2
        have hmkeq : mk tx = mk y :=
          hΦ_inj ((hmk_mem_Ui tx).mpr htxi) ((hmk_mem_Ui y).mpr hy) hΦeq
        exact ⟨x, tx, rfl, hmkeq, t, rfl⟩
  rw [isSeifertFibered_iff]
  refine ⟨r, isSeifertFibration_iff.mpr fun p ↦ ?_⟩
  obtain ⟨x, rfl⟩ := LensSpace.mk_surjective m ℓ p
  have hex : ∃ i : Fin 2, x.1 i ≠ 0 := by
    by_contra! h
    have hsq := hnorm_sq x
    rw [h 0, h 1] at hsq
    norm_num at hsq
  obtain ⟨i, hi⟩ := hex
  obtain ⟨p', q', hq', hpq, e, hsrc, hchart_i⟩ := hchart i
  exact ⟨p', q', hq', hpq, e, hsrc ▸ ⟨x, hi, rfl⟩, hchart_i⟩

theorem isSphereBoundsBall_of_homeomorph {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] (hM : IsSphereBoundsBall M) (e : M ≃ₜ N) : IsSphereBoundsBall N := by
  rw [isSphereBoundsBall_iff] at hM ⊢
  intro f hf hflat
  have hf' : IsClosedEmbedding ((e.symm : C(N, M)).comp f) := e.symm.isClosedEmbedding.comp hf
  have hflat' : IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ ((e.symm : C(N, M)).comp f) :=
    hflat.homeomorph_comp e.symm
  obtain ⟨g, hg, hgf⟩ := hM _ hf' hflat'
  refine ⟨(e : C(M, N)).comp g, e.isClosedEmbedding.comp hg, ?_⟩
  ext x
  have hx := congrArg (fun φ : C((TopCat.sphere 2 : TopCat.{u}), M) ↦ e (φ x)) hgf
  exact hx.trans (e.apply_symm_apply (f x))


private theorem isConnected_compl_image_closedBall_three
    {N : Type u} [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
    {e : EuclideanSpace ℝ (Fin 3) → N} (he : IsOpenEmbedding e) :
    IsConnected (e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ := by
  have hclosed : IsClosed (e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).image he.continuous).isClosed
  have hne : (e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ.Nonempty := by
    let v : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    refine ⟨e v, fun ⟨w, hw, hwe⟩ ↦ ?_⟩
    rw [he.injective hwe, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num),
      PiLp.norm_single] at hw; norm_num at hw
  refine ⟨hne, isPreconnected_iff_subset_of_disjoint_closed.mpr fun S T hS hT hsub hdisj ↦ ?_⟩
  let shell : Set (EuclideanSpace ℝ (Fin 3)) := {v | 1 < ‖v‖ ∧ ‖v‖ < 2}
  have hshell_sub : e '' shell ⊆ (e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwe⟩
    rw [he.injective hwe, mem_closedBall_zero_iff] at hw; linarith [hv.1]
  have hshell_conn : IsPreconnected (e '' shell) := by
    let ψ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo (1 : ℝ) 2 →
        EuclideanSpace ℝ (Fin 3) := fun p ↦ p.2.1 • p.1.1
    have hψ_range : range ψ = shell := by
      ext v; simp only [mem_range, shell, mem_ofPred_eq, Prod.exists, Subtype.exists]
      refine ⟨fun ⟨u, hu, t, ht, hv⟩ ↦ ?_, fun hv ↦ ?_⟩
      · rw [← hv, norm_smul, Real.norm_of_nonneg (by linarith [ht.1]),
          mem_sphere_zero_iff_norm.mp hu, mul_one]; exact ht
      · have hv0 : 0 < ‖v‖ := lt_trans zero_lt_one hv.1
        refine ⟨‖v‖⁻¹ • v, ?_, ‖v‖, hv, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
        · change ‖v‖ • (‖v‖⁻¹ • v) = v; rw [smul_smul, mul_inv_cancel₀ hv0.ne', one_smul]
    have _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Subtype.connectedSpace (isConnected_sphere
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
        (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one)
    have _ : ConnectedSpace (Ioo (1 : ℝ) 2) :=
      Subtype.connectedSpace ⟨⟨3 / 2, by norm_num, by norm_num⟩, isPreconnected_Ioo⟩
    rw [← hψ_range, ← range_comp]
    exact isPreconnected_range (he.continuous.comp ((continuous_subtype_val.comp
      continuous_snd).smul (continuous_subtype_val.comp continuous_fst)))
  have hside : ∀ (A B : Set N), IsClosed A → IsClosed B →
      (e '' closedBall 0 1)ᶜ ⊆ A ∪ B → (e '' closedBall 0 1)ᶜ ∩ (A ∩ B) = ∅ →
      e '' shell ⊆ A → (e '' closedBall 0 1)ᶜ ⊆ A := by
    intro A B hA hB hAB hAB_disj hAshell
    let V : Set N := e '' ball (0 : EuclideanSpace ℝ (Fin 3)) 2 ∪ ((e '' closedBall 0 1)ᶜ \ B)
    let W : Set N := (e '' closedBall 0 1)ᶜ \ A
    have hVopen : IsOpen V := (he.isOpenMap _ isOpen_ball).union (hclosed.isOpen_compl.sdiff hB)
    have hWopen : IsOpen W := hclosed.isOpen_compl.sdiff hA
    have hVWdisj : Disjoint V W := Set.disjoint_left.mpr fun x hxV hxW ↦ by
      rcases hxV with ⟨v, hv, rfl⟩ | ⟨_, hxB⟩
      · by_cases hv1 : ‖v‖ ≤ 1
        · exact hxW.1 ⟨v, mem_closedBall_zero_iff.mpr hv1, rfl⟩
        · exact hxW.2 (hAshell ⟨v, ⟨lt_of_not_ge hv1, mem_ball_zero_iff.mp hv⟩, rfl⟩)
      · rcases hAB hxW.1 with hAx | hBx
        · exact hxW.2 hAx
        · exact hxB hBx
    have hVWcov : V ∪ W = univ := by
      ext x; simp only [mem_union, mem_univ, iff_true]
      by_cases hx : x ∈ e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
      · rcases hx with ⟨v, hv, rfl⟩
        exact Or.inl (Or.inl ⟨v, mem_ball_zero_iff.mpr
          (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hv) (by norm_num)), rfl⟩)
      · rcases hAB hx with hAx | hBx
        · exact Or.inl (Or.inr ⟨hx, fun hBx' ↦ by
            have : x ∈ (e '' closedBall 0 1)ᶜ ∩ (A ∩ B) := ⟨hx, hAx, hBx'⟩
            rw [hAB_disj] at this; exact this⟩)
        · exact Or.inr ⟨hx, fun hAx' ↦ by
            have : x ∈ (e '' closedBall 0 1)ᶜ ∩ (A ∩ B) := ⟨hx, hAx', hBx⟩
            rw [hAB_disj] at this; exact this⟩
    intro x hx; by_contra hxA
    obtain ⟨y, _, hyV, hyW⟩ := isPreconnected_univ V W hVopen hWopen (by rw [hVWcov])
      ⟨e 0, mem_univ _, Or.inl ⟨0, mem_ball_self (by norm_num), rfl⟩⟩ ⟨x, mem_univ x, hx, hxA⟩
    exact Set.disjoint_left.mp hVWdisj hyV hyW
  have hshell_disj : e '' shell ∩ (S ∩ T) = ∅ := by
    ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hx, hST⟩
    have : x ∈ (e '' closedBall 0 1)ᶜ ∩ (S ∩ T) := ⟨hshell_sub hx, hST⟩
    rw [hdisj] at this; exact this
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hshell_conn S T hS hT
      (hshell_sub.trans hsub) hshell_disj with hSshell | hTshell
  · exact Or.inl (hside S T hS hT hsub hdisj hSshell)
  · exact Or.inr (hside T S hT hS (by rwa [union_comm]) (by rwa [inter_comm T S]) hTshell)


/-- Under standard Lean axioms, if a connected sum `N₁ # N₂` of two closed connected smooth
3-manifolds is irreducible (`IsSphereBoundsBall`), then it is homeomorphic to `N₁` or to `N₂`. -/
private theorem nonempty_homeomorph_left_or_right_of_isSmoothConnectedSum_irreducible
    {M N₁ N₂ : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace N₁] [T2Space N₁] [CompactSpace N₁] [ConnectedSpace N₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁] [IsManifold (𝓡 3) ∞ N₁]
    [TopologicalSpace N₂] [T2Space N₂] [CompactSpace N₂] [ConnectedSpace N₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂] [IsManifold (𝓡 3) ∞ N₂]
    (hM : IsSphereBoundsBall M)
    (hsum : PaperLib.Topology.Manifold.IsSmoothConnectedSum M N₁ N₂) :
    Nonempty (M ≃ₜ N₁) ∨ Nonempty (M ≃ₜ N₂) := by
  obtain ⟨e₁, e₂, h₁, h₂, d₁, d₂, ⟨φ⟩⟩ :=
    (PaperLib.Topology.Manifold.isSmoothConnectedSum_iff).mp hsum
  let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin 3)) h₁ h₂
  have _ : T2Space (ConnectedSum e₁ e₂) := ConnectedSum.t2Space h₁ h₂
  have _ : CompactSpace (ConnectedSum e₁ e₂) := ConnectedSum.compactSpace h₁ h₂
  have _ : IsManifold (𝓡 3) ∞ (ConnectedSum e₁ e₂) := ConnectedSum.isManifold h₁ h₂ d₁ d₂
  have hX : IsSphereBoundsBall (ConnectedSum e₁ e₂) :=
    isSphereBoundsBall_of_homeomorph hM φ.toHomeomorph.symm
  have hinv_norm : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 →
      ‖EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 v‖ = ‖v‖⁻¹ := fun v hv ↦ by
    rw [EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add,
      add_zero, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_pow, sq, mul_inv,
      mul_assoc, inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne', mul_one]
  have hinv_unit : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 →
      EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 v = v := fun v hv ↦ by
    rw [EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add,
      add_zero, hv]; simp
  have hne0 : ∀ s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      e₁ s.1 ∈ ConnectedSum.puncture e₁ := fun s ↦ ConnectedSum.mem_puncture.mpr fun hs ↦ by
    have h1 := mem_sphere_zero_iff_norm.mp s.2
    rw [h₁.injective hs, norm_zero] at h1; norm_num at h1
  let f : C((TopCat.sphere 2 : TopCat.{u}), ConnectedSum e₁ e₂) :=
    ⟨fun s ↦ ConnectedSum.inl e₁ e₂ ⟨e₁ s.down.1, hne0 s.down⟩,
      (ConnectedSum.continuous_inl e₁ e₂).comp
        ((h₁.continuous.comp (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk _)⟩
  have hf_closed : IsClosedEmbedding f := f.continuous.isClosedEmbedding fun s t hst ↦
    ULift.ext (Subtype.ext (h₁.injective
      (congrArg Subtype.val (ConnectedSum.inl_injective h₁.injective h₂.injective hst))))
  let collar : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → ConnectedSum e₁ e₂ :=
    fun p ↦ ConnectedSum.inl e₁ e₂ ⟨e₁ (Real.exp p.2 • p.1.1),
      ConnectedSum.mem_puncture.mpr fun h0 ↦ by
        have hnorm := congrArg norm (h₁.injective h0)
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos p.2).le,
          mem_sphere_zero_iff_norm.mp p.1.2, mul_one, norm_zero] at hnorm
        exact (Real.exp_pos p.2).ne' hnorm⟩
  have hcollar_open : IsOpenEmbedding collar := by
    let ψHomeo : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ ≃ₜ
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
      { toFun := fun p ↦ ⟨Real.exp p.2 • p.1.1, fun h0 ↦ by
          have hnorm := congrArg norm h0
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos p.2).le,
            mem_sphere_zero_iff_norm.mp p.1.2, mul_one, norm_zero] at hnorm
          exact (Real.exp_pos p.2).ne' hnorm⟩
        invFun := fun v ↦
          (⟨‖v.1‖⁻¹ • v.1, by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.2)]⟩, Real.log ‖v.1‖)
        left_inv := fun ⟨s, t⟩ ↦ by
          have hnorm : ‖Real.exp t • s.1‖ = Real.exp t := by
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le,
              mem_sphere_zero_iff_norm.mp s.2, mul_one]
          ext <;> simp [hnorm, smul_smul]
        right_inv := fun ⟨v, hv⟩ ↦ by
          ext : 1; simp [Real.exp_log (norm_pos_iff.mpr hv), smul_smul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv)]
        continuous_toFun := ((Real.continuous_exp.comp continuous_snd).smul
          (continuous_subtype_val.comp continuous_fst)).subtype_mk _
        continuous_invFun := (((continuous_subtype_val.norm.inv₀ fun v ↦
          norm_ne_zero_iff.mpr v.2).smul continuous_subtype_val).subtype_mk fun v ↦ by
            simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.2)]).prodMk
              (continuous_subtype_val.norm.log fun v ↦ norm_ne_zero_iff.mpr v.2) }
    have hcomp : collar = ConnectedSum.inl e₁ e₂ ∘
        (fun v : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ↦
          ⟨e₁ v.1, ConnectedSum.mem_puncture.mpr fun h0 ↦ v.2 (h₁.injective h0)⟩) ∘ ψHomeo := rfl
    rw [hcomp]
    refine (ConnectedSum.isOpenEmbedding_inl h₁ h₂).comp (IsOpenEmbedding.comp ?_
      ψHomeo.isOpenEmbedding)
    exact ((ConnectedSum.puncture e₁).isOpen.isOpenEmbedding_subtypeVal.of_comp_iff _).mp
      (h₁.comp isOpen_compl_singleton.isOpenEmbedding_subtypeVal)
  have hf_flat : IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ f := by
    have h1 : IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ
        (collar ∘ fun s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (s, (0 : ℝ))) :=
      (isLocallyFlat_prodMkLeft (N := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (F := EuclideanSpace ℝ (Fin 2)) (F' := ℝ)).isOpenEmbedding_comp hcollar_open
    have h2 : (f : TopCat.sphere.{u} 2 → ConnectedSum e₁ e₂) =
        (collar ∘ fun s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (s, (0 : ℝ))) ∘
          Homeomorph.ulift := by
      ext s; exact congrArg (ConnectedSum.inl e₁ e₂) (Subtype.ext (by simp [Homeomorph.ulift]))
    exact h2 ▸ h1.comp_homeomorph Homeomorph.ulift
  obtain ⟨g, hg_closed, hg_bdry⟩ := (isSphereBoundsBall_iff _).mp hX f hf_closed hf_flat
  let A₁ : Set (ConnectedSum e₁ e₂) := ConnectedSum.inl e₁ e₂ '' {x : ConnectedSum.puncture e₁ |
    x.1 ∉ e₁ '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}
  let A₂ : Set (ConnectedSum e₁ e₂) := ConnectedSum.inr e₁ e₂ '' {y : ConnectedSum.puncture e₂ |
    y.1 ∉ e₂ '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}
  have hA₁_open : IsOpen A₁ := (ConnectedSum.isOpenEmbedding_inl h₁ h₂).isOpenMap _
    (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).image
      h₁.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val)
  have hA₂_open : IsOpen A₂ := (ConnectedSum.isOpenEmbedding_inr h₁ h₂).isOpenMap _
    (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).image
      h₂.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val)
  have hA₁A₂_disj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun p ⟨x, hx, hpx⟩ ⟨y, hy, hpy⟩ ↦ by
    obtain ⟨v, hv, hvx, hvy⟩ :=
      (ConnectedSum.inl_eq_inr_iff h₁.injective h₂.injective).mp (hpx.trans hpy.symm)
    by_cases hv1 : ‖v‖ ≤ 1
    · exact hx ⟨v, mem_closedBall_zero_iff.mpr hv1, hvx⟩
    · push Not at hv1
      have hinv1 : ‖EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 v‖ ≤ 1 := by
        rw [hinv_norm v hv]; exact inv_le_one_of_one_le₀ hv1.le
      exact hy ⟨_, mem_closedBall_zero_iff.mpr hinv1, hvy⟩
  have hA₁S_disj : Disjoint A₁ (range f) := Set.disjoint_left.mpr fun _ ⟨x, hx, hpx⟩ ⟨s, hs⟩ ↦ by
    have hval := congrArg Subtype.val
      (ConnectedSum.inl_injective h₁.injective h₂.injective (hs.trans hpx.symm)).symm
    exact hx ⟨s.down.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp s.down.2).le,
      hval.symm⟩
  have hA₂S_disj : Disjoint A₂ (range f) := Set.disjoint_left.mpr fun _ ⟨y, hy, hpy⟩ ⟨s, hs⟩ ↦ by
    obtain ⟨v, _, hvx, hvy⟩ :=
      (ConnectedSum.inl_eq_inr_iff h₁.injective h₂.injective).mp (hs.trans hpy.symm)
    rw [h₁.injective hvx, hinv_unit s.down.1 (mem_sphere_zero_iff_norm.mp s.down.2)] at hvy
    exact hy ⟨s.down.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp s.down.2).le, hvy⟩
  have hpart : A₁ ∪ A₂ = (range f)ᶜ := by
    ext p; simp only [mem_union, mem_compl_iff]
    refine ⟨fun h hp ↦ h.elim (fun h1 ↦ Set.disjoint_left.mp hA₁S_disj h1 hp)
      (fun h2 ↦ Set.disjoint_left.mp hA₂S_disj h2 hp), fun hp ↦ ?_⟩
    obtain ⟨x | y, rfl⟩ := ConnectedSum.mk_surjective e₁ e₂ p
    · rw [ConnectedSum.mk_inl] at hp ⊢
      by_cases hx : x.1 ∈ e₁ '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
      · rcases hx with ⟨v, hv, hvx⟩
        have hv0 : v ≠ 0 := fun h0 ↦ ConnectedSum.mem_puncture.mp x.2 (by rw [← hvx, h0])
        have hv_lt : ‖v‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hv) fun h1 ↦
          hp ⟨ULift.up ⟨v, mem_sphere_zero_iff_norm.mpr h1⟩,
            congrArg (ConnectedSum.inl e₁ e₂) (Subtype.ext hvx)⟩
        right
        have hinv_gt : 1 < ‖EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 v‖ := by
          rw [hinv_norm v hv0]; exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hv0, hv_lt⟩
        have hy_mem := ConnectedSum.apply_inversion_mem_puncture h₂.injective hv0
        refine ⟨⟨e₂ (EuclideanGeometry.inversion 0 1 v), hy_mem⟩, fun ⟨w, hw, hwe⟩ ↦ by
          rw [h₂.injective hwe, mem_closedBall_zero_iff] at hw; linarith, ?_⟩
        have hgl := ConnectedSum.inl_eq_inr (e₁ := e₁) (e₂ := e₂) v (by rw [hvx]; exact x.2) hy_mem
        have hx_eq : (⟨e₁ v, by rw [hvx]; exact x.2⟩ : ConnectedSum.puncture e₁) = x :=
          Subtype.ext hvx
        simpa [hx_eq] using hgl.symm
      · exact Or.inl ⟨x, hx, rfl⟩
    · rw [ConnectedSum.mk_inr] at hp ⊢
      by_cases hy : y.1 ∈ e₂ '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
      · rcases hy with ⟨w, hw, hwy⟩
        have hw0 : w ≠ 0 := fun h0 ↦ ConnectedSum.mem_puncture.mp y.2 (by rw [← hwy, h0])
        have hw_lt : ‖w‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hw) fun h1 ↦ by
          refine hp ⟨ULift.up ⟨w, mem_sphere_zero_iff_norm.mpr h1⟩, ?_⟩
          have hinv_w := hinv_unit w h1
          have hgl := ConnectedSum.inl_eq_inr (e₁ := e₁) (e₂ := e₂) w
            (hne0 ⟨w, mem_sphere_zero_iff_norm.mpr h1⟩) (by rw [hinv_w, hwy]; exact y.2)
          have hy_eq : (⟨e₂ (EuclideanGeometry.inversion 0 1 w), by
              rw [hinv_w, hwy]; exact y.2⟩ : ConnectedSum.puncture e₂) = y :=
            Subtype.ext (show e₂ (EuclideanGeometry.inversion 0 1 w) = y.1 by rw [hinv_w, hwy])
          simpa [f, hy_eq] using hgl
        left
        have hinv_gt : 1 < ‖EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 w‖ := by
          rw [hinv_norm w hw0]; exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hw0, hw_lt⟩
        have hx_mem := ConnectedSum.apply_inversion_mem_puncture h₁.injective hw0
        refine ⟨⟨e₁ (EuclideanGeometry.inversion 0 1 w), hx_mem⟩, fun ⟨v, hv, hve⟩ ↦ by
          rw [h₁.injective hve, mem_closedBall_zero_iff] at hv; linarith, ?_⟩
        have hgl := ConnectedSum.inl_inversion_eq_inr (e₁ := e₁) (e₂ := e₂) hx_mem
          (by rw [hwy]; exact y.2)
        have hy_eq : (⟨e₂ w, by rw [hwy]; exact y.2⟩ : ConnectedSum.puncture e₂) = y :=
          Subtype.ext hwy
        simpa [hy_eq] using hgl
      · exact Or.inr ⟨y, hy, rfl⟩
  have hSide_conn : ∀ {N : Type u} [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
      {e : EuclideanSpace ℝ (Fin 3) → N} (he : IsOpenEmbedding e)
      (ι : ConnectedSum.puncture e → ConnectedSum e₁ e₂),
      Continuous ι → IsConnected (ι '' {x : ConnectedSum.puncture e |
        x.1 ∉ e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}) :=
    fun {N} _ _ _ {e} he ι hι ↦ by
      let j : ↥((e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ) → ConnectedSum e₁ e₂ :=
        fun x ↦ ι ⟨x.1, ConnectedSum.mem_puncture.mpr fun h0 ↦
          x.2 ⟨0, mem_closedBall_self zero_le_one, h0.symm⟩⟩
      have hrange : range j = ι '' {x : ConnectedSum.puncture e |
          x.1 ∉ e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1} := by
        ext p; simp only [mem_range, mem_image, mem_ofPred_eq, Subtype.exists]
        exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, ConnectedSum.mem_puncture.mpr fun h0 ↦
            hx ⟨0, mem_closedBall_self zero_le_one, h0.symm⟩, hx, h⟩,
          fun ⟨x, _, hx, h⟩ ↦ ⟨x, hx, h⟩⟩
      rw [← hrange]
      have _ : ConnectedSpace ↥((e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ) :=
        Subtype.connectedSpace (isConnected_compl_image_closedBall_three he)
      exact isConnected_range (hι.comp (continuous_subtype_val.subtype_mk _))
  have hA₁_conn : IsConnected A₁ := hSide_conn h₁ _ (ConnectedSum.continuous_inl e₁ e₂)
  have hA₂_conn : IsConnected A₂ := hSide_conn h₂ _ (ConnectedSum.continuous_inr e₁ e₂)
  let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
  let intMap : B → ConnectedSum e₁ e₂ := fun v ↦ g (ULift.up ⟨v.1, ball_subset_closedBall v.2⟩)
  have hint_cont : Continuous intMap :=
    g.continuous.comp (continuous_uliftUp.comp (continuous_subtype_val.subtype_mk _))
  have hint_inj : Function.Injective intMap := fun v w hvw ↦ by
    have h1 : (ULift.up ⟨v.1, ball_subset_closedBall v.2⟩ :
        ULift.{u} (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) =
        ULift.up ⟨w.1, ball_subset_closedBall w.2⟩ := hg_closed.injective hvw
    exact Subtype.ext (congrArg (fun d ↦ d.down.1) h1)
  have hD_open : IsOpen (range intMap) :=
    (hint_cont.isOpenEmbedding_of_injective (E := EuclideanSpace ℝ (Fin 3))
      (F := EuclideanSpace ℝ (Fin 3)) hint_inj rfl).isOpen_range
  have hD_conn : IsConnected (range intMap) := by
    have _ : ConnectedSpace B :=
      Subtype.connectedSpace ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball 0 1).isPreconnected⟩
    exact isConnected_range hint_cont
  have hD_sub : range intMap ⊆ A₁ ∪ A₂ := by
    rw [hpart]; rintro _ ⟨v, rfl⟩ ⟨s, hs⟩
    have hnorm := congrArg (fun d : TopCat.disk.{u} 3 ↦ ‖d.down.1‖)
      (hg_closed.injective (hs.symm.trans (ContinuousMap.congr_fun hg_bdry s).symm))
    have hv1 : ‖v.1‖ < 1 := mem_ball_zero_iff.mp v.2
    have hs1 : ‖s.down.1‖ = 1 := mem_sphere_zero_iff_norm.mp s.down.2
    change ‖v.1‖ = ‖s.down.1‖ at hnorm; linarith
  have hD_eq_inter : range intMap = range g ∩ (range f)ᶜ := by
    ext p; simp only [mem_inter_iff, mem_compl_iff, mem_range]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨⟨ULift.up ⟨v.1, ball_subset_closedBall v.2⟩, hv⟩,
      by simpa [hpart] using hD_sub ⟨v, hv⟩⟩, fun ⟨⟨d, hd⟩, hnot⟩ ↦ ?_⟩
    subst hd
    have hlt : ‖d.down.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.down.2) fun h1 ↦
      hnot ⟨ULift.up ⟨d.down.1, mem_sphere_zero_iff_norm.mpr h1⟩,
        (ContinuousMap.congr_fun hg_bdry
          (ULift.up ⟨d.down.1, mem_sphere_zero_iff_norm.mpr h1⟩)).symm⟩
    exact ⟨⟨d.down.1, mem_ball_zero_iff.mpr hlt⟩, rfl⟩
  -- If `range intMap` fills one open side `A_other`, replace that ball by
  -- `e_keep '' closedBall 0 1`
  -- to obtain a homeomorphism `ConnectedSum e₁ e₂ ≃ₜ N_keep`.
  have glueHomeo : ∀ {N : Type u} [TopologicalSpace N] [T2Space N]
      {e : EuclideanSpace ℝ (Fin 3) → N} (he : IsOpenEmbedding e)
      (ι : ConnectedSum.puncture e → ConnectedSum e₁ e₂) (hι : IsOpenEmbedding ι)
      {A_keep A_ball : Set (ConnectedSum e₁ e₂)}
      (_ : A_keep = ι '' {x : ConnectedSum.puncture e |
        x.1 ∉ e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1})
      (_ : IsConnected A_ball) (_ : Disjoint A_ball (range f)) (_ : Disjoint A_keep A_ball)
      (_ : Disjoint A_keep (range f)) (_ : A_keep ∪ A_ball = (range f)ᶜ)
      (_ : range intMap ⊆ A_ball)
      (_ : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖x.1‖ = 1 →
        ∃ hx : e x.1 ∈ ConnectedSum.puncture e, g (ULift.up x) = ι ⟨e x.1, hx⟩),
      Nonempty (ConnectedSum e₁ e₂ ≃ₜ N) :=
    fun {N} _ _ {e} he ι hι {A_keep A_ball} hkeep_def hball_conn hballS hdisj hkeepS hpart'
        hDsub hbdry_ι ↦ by
      have hDeq : range intMap = A_ball := by
        have hclopen : IsClopen {p : A_ball | (p : ConnectedSum e₁ e₂) ∈ range intMap} := by
          refine ⟨?_, hD_open.preimage continuous_subtype_val⟩
          have heq : {p : A_ball | (p : ConnectedSum e₁ e₂) ∈ range intMap} =
              (Subtype.val : A_ball → ConnectedSum e₁ e₂) ⁻¹' range g := by
            ext ⟨p, hp⟩
            simp only [mem_ofPred_eq, mem_preimage, hD_eq_inter, mem_inter_iff, mem_compl_iff]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Set.disjoint_left.mp hballS hp⟩⟩
          rw [heq]; exact hg_closed.isClosed_range.preimage continuous_subtype_val
        obtain ⟨p₀, hp₀⟩ := hD_conn.nonempty
        have _ : ConnectedSpace A_ball := Subtype.connectedSpace hball_conn
        have huniv := hclopen.eq_univ ⟨⟨p₀, hDsub hp₀⟩, hp₀⟩
        exact Set.Subset.antisymm hDsub fun p hp ↦
          show (⟨p, hp⟩ : A_ball) ∈ {q : A_ball | (q : ConnectedSum e₁ e₂) ∈ range intMap} from
            huniv ▸ mem_univ _
      have hgrange : range g = A_ball ∪ range f := by
        ext p
        constructor
        · rintro ⟨d, rfl⟩
          by_cases h1 : ‖d.down.1‖ = 1
          · exact Or.inr ⟨ULift.up ⟨d.down.1, mem_sphere_zero_iff_norm.mpr h1⟩,
              (ContinuousMap.congr_fun hg_bdry
                (ULift.up ⟨d.down.1, mem_sphere_zero_iff_norm.mpr h1⟩)).symm⟩
          · have hlt : ‖d.down.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.down.2) h1
            exact Or.inl (hDeq ▸ ⟨⟨d.down.1, mem_ball_zero_iff.mpr hlt⟩, rfl⟩)
        · rintro (hp | ⟨s, rfl⟩)
          · rw [← hDeq] at hp; rcases hp with ⟨v, rfl⟩
            exact ⟨ULift.up ⟨v.1, ball_subset_closedBall v.2⟩, rfl⟩
          · exact ⟨ULift.up ⟨s.down.1, sphere_subset_closedBall s.down.2⟩,
              ContinuousMap.congr_fun hg_bdry s⟩
      have hK₂_sub : A_keep ∪ range f ⊆ range ι := by
        rintro p (hp | ⟨s, rfl⟩)
        · rw [hkeep_def] at hp; rcases hp with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
        · have hs1 : ‖s.down.1‖ = 1 := mem_sphere_zero_iff_norm.mp s.down.2
          obtain ⟨hx, hgx⟩ := hbdry_ι ⟨s.down.1, sphere_subset_closedBall s.down.2⟩ hs1
          have hfs : f s = g (ULift.up ⟨s.down.1, sphere_subset_closedBall s.down.2⟩) :=
            (ContinuousMap.congr_fun hg_bdry s).symm
          exact ⟨⟨e s.down.1, hx⟩, (hfs.trans hgx).symm⟩
      have hK₁_closed : IsClosed (range g) := hg_closed.isClosed_range
      have hK₂_eq : A_keep ∪ range f = A_ballᶜ := by
        ext p; simp only [mem_union, mem_compl_iff]
        constructor
        · rintro (hp | hp) hball
          · exact Set.disjoint_left.mp hdisj hp hball
          · exact Set.disjoint_left.mp hballS hball hp
        · intro hnot
          by_cases hpf : p ∈ range f
          · exact Or.inr hpf
          · have hmem : p ∈ A_keep ∪ A_ball := hpart'.symm ▸ hpf
            exact Or.inl (hmem.resolve_right hnot)
      have hA_ball_open : IsOpen A_ball := hDeq ▸ hD_open
      have hK₂_closed : IsClosed (A_keep ∪ range f) := hK₂_eq ▸ hA_ball_open.isClosed_compl
      classical
      let hBall : ConnectedSum e₁ e₂ → N := fun p ↦
        if hp : p ∈ range g then e (hg_closed.isEmbedding.toHomeomorph.symm ⟨p, hp⟩).down.1
        else e 0
      let hKeep : ConnectedSum e₁ e₂ → N := fun p ↦
        if hp : p ∈ range ι then (hι.isEmbedding.toHomeomorph.symm ⟨p, hp⟩ :
          ConnectedSum.puncture e).1
        else e 0
      have hhBall_apply (d : TopCat.disk.{u} 3) : hBall (g d) = e d.down.1 := by
        have hmem : g d ∈ range g := ⟨d, rfl⟩
        dsimp only [hBall]
        rw [dite_eq_left hmem]
        have hsymm : hg_closed.isEmbedding.toHomeomorph.symm ⟨g d, hmem⟩ = d := by
          apply hg_closed.isEmbedding.toHomeomorph.injective
          simp [IsEmbedding.toHomeomorph]
        rw [hsymm]
      have hhKeep_apply (x : ConnectedSum.puncture e) : hKeep (ι x) = x.1 := by
        have hmem : ι x ∈ range ι := ⟨x, rfl⟩
        dsimp only [hKeep]
        rw [dite_eq_left hmem]
        have hsymm : hι.isEmbedding.toHomeomorph.symm ⟨ι x, hmem⟩ = x := by
          apply hι.isEmbedding.toHomeomorph.injective
          simp [IsEmbedding.toHomeomorph]
        rw [hsymm]
      have hhBall_cont : ContinuousOn hBall (range g) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : (range g).domRestrict hBall = fun p : range g ↦
            e (hg_closed.isEmbedding.toHomeomorph.symm p).down.1 := by
          ext ⟨p, hp⟩
          change (if h : p ∈ range g then e (hg_closed.isEmbedding.toHomeomorph.symm ⟨p, h⟩).down.1
            else e 0) = _
          rw [dite_eq_left hp]
        rw [heq]
        exact he.continuous.comp (continuous_subtype_val.comp (continuous_uliftDown.comp
          hg_closed.isEmbedding.toHomeomorph.symm.continuous))
      have hhKeep_cont : ContinuousOn hKeep (A_keep ∪ range f) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : (A_keep ∪ range f).domRestrict hKeep = fun p : ↥(A_keep ∪ range f) ↦
            (hι.isEmbedding.toHomeomorph.symm ⟨p.1, hK₂_sub p.2⟩ : ConnectedSum.puncture e).1 := by
          ext ⟨p, hp⟩
          change (if h : p ∈ range ι then
            (hι.isEmbedding.toHomeomorph.symm ⟨p, h⟩ : ConnectedSum.puncture e).1 else e 0) = _
          rw [dite_eq_left (hK₂_sub hp)]
        rw [heq]
        exact continuous_subtype_val.comp (hι.isEmbedding.toHomeomorph.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _))
      have hagree : ∀ p ∈ range g ∩ (A_keep ∪ range f), hBall p = hKeep p := by
        rintro p ⟨hp1, hp2⟩
        have hpf : p ∈ range f := by
          rw [hgrange] at hp1
          rcases hp1 with hball | hpf
          · rcases hp2 with hkeep | hpf
            · exact (Set.disjoint_left.mp hdisj hkeep hball).elim
            · exact hpf
          · exact hpf
        obtain ⟨s, rfl⟩ := hpf
        have hs1 : ‖s.down.1‖ = 1 := mem_sphere_zero_iff_norm.mp s.down.2
        obtain ⟨hx, hgx⟩ := hbdry_ι ⟨s.down.1, sphere_subset_closedBall s.down.2⟩ hs1
        have hfs : f s = g (ULift.up ⟨s.down.1, sphere_subset_closedBall s.down.2⟩) :=
          (ContinuousMap.congr_fun hg_bdry s).symm
        have h1 : hBall (f s) = e s.down.1 := by
          rw [hfs]
          exact hhBall_apply (ULift.up ⟨s.down.1, sphere_subset_closedBall s.down.2⟩)
        have h2 : hKeep (f s) = e s.down.1 := by
          rw [hfs, hgx]
          exact hhKeep_apply ⟨e s.down.1, hx⟩
        exact h1.trans h2.symm
      let H : ConnectedSum e₁ e₂ → N := fun p ↦ if p ∈ range g then hBall p else hKeep p
      have hH_on_K1 : EqOn H hBall (range g) := fun p hp ↦ ite_eq_left hp
      have hH_on_K2 : EqOn H hKeep (A_keep ∪ range f) := fun p hp ↦ by
        dsimp only [H]
        split_ifs with h1
        · exact hagree p ⟨h1, hp⟩
        · rfl
      have hH_cont : Continuous H := by
        rw [← continuousOn_univ]
        have huniv : range g ∪ (A_keep ∪ range f) = univ := by
          rw [hgrange, hK₂_eq]
          ext p
          simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
          tauto
        rw [← huniv]
        exact (hhBall_cont.congr hH_on_K1).union_of_isClosed (hhKeep_cont.congr hH_on_K2)
          hK₁_closed hK₂_closed
      have hH_bij : Bijective H := by
        constructor
        · intro p q hpq
          by_cases hp1 : p ∈ range g <;> by_cases hq1 : q ∈ range g
          · obtain ⟨dp, rfl⟩ := hp1
            obtain ⟨dq, rfl⟩ := hq1
            rw [hH_on_K1 ⟨dp, rfl⟩, hH_on_K1 ⟨dq, rfl⟩, hhBall_apply, hhBall_apply] at hpq
            have hdeq : dp = dq := ULift.ext (Subtype.ext (he.injective hpq))
            rw [hdeq]
          · obtain ⟨dp, rfl⟩ := hp1
            have hq2 : q ∈ A_keep := by
              have hq_not_f : q ∉ range f := fun h ↦ hq1 (hgrange ▸ Or.inr h)
              have hq_not_b : q ∉ A_ball := fun h ↦ hq1 (hgrange ▸ Or.inl h)
              exact ((hpart'.symm ▸ hq_not_f) : q ∈ A_keep ∪ A_ball).resolve_right hq_not_b
            rw [hkeep_def] at hq2
            obtain ⟨yq, hyq, rfl⟩ := hq2
            rw [hH_on_K1 ⟨dp, rfl⟩, hH_on_K2 (Or.inl (hkeep_def ▸ ⟨yq, hyq, rfl⟩)),
              hhBall_apply, hhKeep_apply] at hpq
            exact (hyq ⟨dp.down.1, dp.down.2, hpq⟩).elim
          · obtain ⟨dq, rfl⟩ := hq1
            have hp2 : p ∈ A_keep := by
              have hp_not_f : p ∉ range f := fun h ↦ hp1 (hgrange ▸ Or.inr h)
              have hp_not_b : p ∉ A_ball := fun h ↦ hp1 (hgrange ▸ Or.inl h)
              exact ((hpart'.symm ▸ hp_not_f) : p ∈ A_keep ∪ A_ball).resolve_right hp_not_b
            rw [hkeep_def] at hp2
            obtain ⟨yp, hyp, rfl⟩ := hp2
            rw [hH_on_K1 ⟨dq, rfl⟩, hH_on_K2 (Or.inl (hkeep_def ▸ ⟨yp, hyp, rfl⟩)),
              hhBall_apply, hhKeep_apply] at hpq
            exact (hyp ⟨dq.down.1, dq.down.2, hpq.symm⟩).elim
          · have hp2 : p ∈ A_keep ∪ range f := hK₂_eq ▸ fun h ↦ hp1 (hgrange ▸ Or.inl h)
            have hq2 : q ∈ A_keep ∪ range f := hK₂_eq ▸ fun h ↦ hq1 (hgrange ▸ Or.inl h)
            obtain ⟨xp, rfl⟩ := hK₂_sub hp2
            obtain ⟨xq, rfl⟩ := hK₂_sub hq2
            rw [hH_on_K2 hp2, hH_on_K2 hq2, hhKeep_apply, hhKeep_apply] at hpq
            exact congrArg ι (Subtype.ext hpq)
        · intro y
          by_cases hy : y ∈ e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
          · obtain ⟨v, hv, rfl⟩ := hy
            let d : TopCat.disk.{u} 3 := ULift.up ⟨v, hv⟩
            refine ⟨g d, ?_⟩
            rw [hH_on_K1 ⟨d, rfl⟩, hhBall_apply d]
          · have hy_punc : y ∈ ConnectedSum.puncture e :=
              ConnectedSum.mem_puncture.mpr fun h0 ↦
                hy ⟨0, mem_closedBall_self zero_le_one, h0.symm⟩
            have hmem : ι ⟨y, hy_punc⟩ ∈ A_keep := hkeep_def ▸ ⟨⟨y, hy_punc⟩, hy, rfl⟩
            refine ⟨ι ⟨y, hy_punc⟩, ?_⟩
            rw [hH_on_K2 (Or.inl hmem), hhKeep_apply]
      exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H hH_bij) hH_cont⟩
  have hbd_inl : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖x.1‖ = 1 →
      ∃ hx : e₁ x.1 ∈ ConnectedSum.puncture e₁,
        g (ULift.up x) = ConnectedSum.inl e₁ e₂ ⟨e₁ x.1, hx⟩ := fun x hx1 ↦ by
    refine ⟨hne0 ⟨x.1, mem_sphere_zero_iff_norm.mpr hx1⟩, ?_⟩
    exact ContinuousMap.congr_fun hg_bdry (ULift.up ⟨x.1, mem_sphere_zero_iff_norm.mpr hx1⟩)
  have hbd_inr : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖x.1‖ = 1 →
      ∃ hx : e₂ x.1 ∈ ConnectedSum.puncture e₂,
        g (ULift.up x) = ConnectedSum.inr e₁ e₂ ⟨e₂ x.1, hx⟩ := fun x hx1 ↦ by
    have hinv_x := hinv_unit x.1 hx1
    have hx_punc : e₂ x.1 ∈ ConnectedSum.puncture e₂ := ConnectedSum.mem_puncture.mpr fun h0 ↦ by
      rw [h₂.injective h0, norm_zero] at hx1; norm_num at hx1
    refine ⟨hx_punc, ?_⟩
    have h1 := ContinuousMap.congr_fun hg_bdry (ULift.up ⟨x.1, mem_sphere_zero_iff_norm.mpr hx1⟩)
    have hgl := ConnectedSum.inl_eq_inr (e₁ := e₁) (e₂ := e₂) x.1
      (hne0 ⟨x.1, mem_sphere_zero_iff_norm.mpr hx1⟩) (by rw [hinv_x]; exact hx_punc)
    have h2 : (⟨e₂ (EuclideanGeometry.inversion 0 1 x.1), by rw [hinv_x]; exact hx_punc⟩ :
        ConnectedSum.puncture e₂) = ⟨e₂ x.1, hx_punc⟩ :=
      Subtype.ext (congrArg e₂ hinv_x)
    exact h1.trans (hgl.trans (congrArg (ConnectedSum.inr e₁ e₂) h2))
  have hD_side : range intMap ⊆ A₁ ∨ range intMap ⊆ A₂ := by
    by_contra hboth
    obtain ⟨hn1, hn2⟩ := not_or.mp hboth
    rw [not_subset] at hn1 hn2
    obtain ⟨p1, hp1D, hp1n1⟩ := hn1
    obtain ⟨p2, hp2D, hp2n2⟩ := hn2
    have hp1_2 : p1 ∈ A₂ := (hD_sub hp1D).resolve_left hp1n1
    have hp2_1 : p2 ∈ A₁ := (hD_sub hp2D).resolve_right hp2n2
    obtain ⟨w, _, hw1, hw2⟩ := hD_conn.isPreconnected A₁ A₂ hA₁_open hA₂_open hD_sub
      ⟨p2, hp2D, hp2_1⟩ ⟨p1, hp1D, hp1_2⟩
    exact Set.disjoint_left.mp hA₁A₂_disj hw1 hw2
  rcases hD_side with hD1 | hD2
  · obtain ⟨eHomeo⟩ := glueHomeo h₂ (ConnectedSum.inr e₁ e₂)
      (ConnectedSum.isOpenEmbedding_inr h₁ h₂) rfl hA₁_conn hA₁S_disj hA₁A₂_disj.symm hA₂S_disj
      (by rwa [union_comm]) hD1 hbd_inr
    exact Or.inr ⟨φ.toHomeomorph.symm.trans eHomeo⟩
  · obtain ⟨eHomeo⟩ := glueHomeo h₁ (ConnectedSum.inl e₁ e₂)
      (ConnectedSum.isOpenEmbedding_inl h₁ h₂) rfl hA₂_conn hA₂S_disj hA₁A₂_disj hA₁S_disj
      hpart hD2 hbd_inl
    exact Or.inl ⟨φ.toHomeomorph.symm.trans eHomeo⟩


/-- Smooth diffeomorphism invariance of `PaperLib.Topology.Manifold.IsSmoothIteratedConnectedSum`.
-/
theorem isSmoothIteratedConnectedSum_trans_diffeomorph
    {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)] [∀ i, T1Space (P i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i)]
    {M N : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (h : PaperLib.Topology.Manifold.IsSmoothIteratedConnectedSum P M)
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) :
    PaperLib.Topology.Manifold.IsSmoothIteratedConnectedSum P N := by
  cases k with
  | zero =>
    obtain ⟨ψ⟩ := (PaperLib.Topology.Manifold.isSmoothIteratedConnectedSum_zero_iff P).mp h
    exact (PaperLib.Topology.Manifold.isSmoothIteratedConnectedSum_zero_iff P).mpr
      ⟨Φ.symm.trans ψ⟩
  | succ k =>
    obtain ⟨R, _, _, _, _, _, hR, hsum⟩ :=
      (PaperLib.Topology.Manifold.isSmoothIteratedConnectedSum_succ_iff P).mp h
    obtain ⟨e₁, e₂, h₁, h₂, d₁, d₂, ⟨ψ⟩⟩ :=
      (PaperLib.Topology.Manifold.isSmoothConnectedSum_iff).mp hsum
    let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin 3)) h₁ h₂
    exact (PaperLib.Topology.Manifold.isSmoothIteratedConnectedSum_succ_iff P).mpr
      ⟨R, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hR,
        (PaperLib.Topology.Manifold.isSmoothConnectedSum_iff).mpr
          ⟨e₁, e₂, h₁, h₂, d₁, d₂, ⟨ψ.trans Φ⟩⟩⟩

/-- Under standard Lean axioms, an irreducible (`IsSphereBoundsBall`) iterated smooth connected sum
of closed connected smooth 3-manifolds is homeomorphic to `S³` or to one of its factors `P i`. -/
theorem nonempty_homeomorph_sphere_or_factor_of_isSmoothIteratedConnectedSum
    {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)] [∀ i, T2Space (P i)]
    [∀ i, CompactSpace (P i)] [∀ i, ConnectedSpace (P i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i)] [∀ i, IsManifold (𝓡 3) ∞ (P i)]
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (hIrr : IsSphereBoundsBall M)
    (hsum : PaperLib.Topology.Manifold.IsSmoothIteratedConnectedSum P M) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      ∃ i : Fin k, Nonempty (M ≃ₜ P i) := by
  induction k generalizing M with
  | zero =>
    obtain ⟨φ⟩ := (PaperLib.Topology.Manifold.isSmoothIteratedConnectedSum_zero_iff P).mp hsum
    exact Or.inl ⟨φ.toHomeomorph⟩
  | succ k ih =>
    obtain ⟨N, _, _, _, _, _, hN, hconnSum⟩ :=
      (PaperLib.Topology.Manifold.isSmoothIteratedConnectedSum_succ_iff P).mp hsum
    have _ : ConnectedSpace N :=
      PaperLib.Topology.Manifold.connectedSpace_of_isSmoothIteratedConnectedSum hN
    rcases nonempty_homeomorph_left_or_right_of_isSmoothConnectedSum_irreducible hIrr hconnSum
      with h0 | hRight
    · exact Or.inr ⟨0, h0⟩
    · obtain ⟨eN⟩ := hRight
      have hIrrN : IsSphereBoundsBall N := isSphereBoundsBall_of_homeomorph hIrr eN
      rcases ih hIrrN hN with hS | ⟨i, ⟨ei⟩⟩
      · obtain ⟨eS⟩ := hS
        exact Or.inl ⟨eN.trans eS⟩
      · exact Or.inr ⟨i.succ, ⟨eN.trans ei⟩⟩

end PaperLib.Geometry.GeometricFlowsMinMax

end
