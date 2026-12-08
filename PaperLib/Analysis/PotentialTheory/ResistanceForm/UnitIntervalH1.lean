/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Sobolev Resistance Form `H¹([0, 1])` on the Unit Interval

Constructs the canonical one-dimensional Sobolev resistance form `(unitIntervalH1Energy,
unitIntervalH1Submodule)` on `Icc (0 : ℝ) 1`, verifying all five Kigami resistance-form axioms
(RF1)–(RF5) (including the Markov unit-clamping property via an elementary connected-component
chain rule for primitives of `L¹([0, 1])` functions) together with dyadic self-similarity for
`dyadicUnitIntervalIFS` and weights `r = (1/2, 1/2)`.

## Main declarations

* `PaperLib.Analysis.exists_interp_of_separates_points_of_clamp`: point separation plus constants
  and unit-clamping closure imply finite-set interpolation (Kigami RF3).
* `PaperLib.Analysis.dyadicUnitIntervalIFS`, `PaperLib.Analysis.dyadicUnitIntervalIFS_val`:
  the dyadic IFS restricted to `[0, 1]`.
* `PaperLib.Analysis.unitIntervalH1Submodule`, `PaperLib.Analysis.unitIntervalH1Energy`:
  the Sobolev space `H¹([0, 1])` and Dirichlet energy `ℰ(u, v) = ∫₀¹ u'(t) v'(t) dt`.
* `PaperLib.Analysis.unitIntervalH1_const_mem`, `PaperLib.Analysis.unitIntervalH1Energy_symm`,
  `PaperLib.Analysis.unitIntervalH1Energy_nonneg`,
  `PaperLib.Analysis.unitIntervalH1Energy_add_left`,
  `PaperLib.Analysis.unitIntervalH1Energy_smul_left`,
  `PaperLib.Analysis.unitIntervalH1Energy_eq_zero_iff`,
  `PaperLib.Analysis.unitIntervalH1_complete`, `PaperLib.Analysis.unitIntervalH1_interp`,
  `PaperLib.Analysis.unitIntervalH1_finite_resistance`,
  `PaperLib.Analysis.unitIntervalH1_markov`,
  `PaperLib.Analysis.unitIntervalH1_comp_dyadic_mem`,
  `PaperLib.Analysis.unitIntervalH1Energy_dyadic_selfSimilar`: Kigami resistance-form axioms and
  dyadic self-similarity for `H¹([0, 1])`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace PaperLib.Analysis

/-- In any subspace `ℱ ≤ (X → ℝ)` containing constants, separating points, and closed under unit
clamping, arbitrary values on any finite subset of `X` can be interpolated by an element of `ℱ`. -/
lemma exists_interp_of_separates_points_of_clamp {X : Type*} {ℱ : Submodule ℝ (X → ℝ)}
    (hconst : ∀ c : ℝ, Function.const X c ∈ ℱ)
    (hsep : ∀ p q : X, p ≠ q → ∃ u ∈ ℱ, u p ≠ u q)
    (hclamp : ∀ u ∈ ℱ, (fun x ↦ min (max (u x) 0) 1) ∈ ℱ)
    (V : Finset X) (v : X → ℝ) : ∃ u ∈ ℱ, ∀ x ∈ V, u x = v x := by
  classical
  have hbump (x : X) (hx : x ∈ V) :
      ∃ φ ∈ ℱ, φ x = 1 ∧ ∀ y ∈ V, y ≠ x → φ y = 0 := by
    have hpair (y : X) (hy : y ∈ V.erase x) :
        ∃ g ∈ ℱ, g x = 1 ∧ g y = 0 ∧ ∀ z : X, 0 ≤ g z ∧ g z ≤ 1 := by
      have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
      obtain ⟨w, hw, hne⟩ := hsep x y hxy
      let f : X → ℝ := (w x - w y)⁻¹ • (w - Function.const X (w y))
      have hf : f ∈ ℱ := ℱ.smul_mem _ (ℱ.sub_mem hw (hconst (w y)))
      refine ⟨fun z ↦ min (max (f z) 0) 1, hclamp f hf, ?_, ?_,
        fun z ↦ ⟨by simp, min_le_right _ _⟩⟩
      · have hfx : f x = 1 := by
          simp only [f, Pi.smul_apply, Pi.sub_apply, Function.const_apply, smul_eq_mul]
          exact inv_mul_cancel₀ (sub_ne_zero.mpr hne)
        simp [hfx]
      · have hfy : f y = 0 := by
          simp only [f, Pi.smul_apply, Pi.sub_apply, Function.const_apply, smul_eq_mul,
            sub_self, mul_zero]
        simp [hfy]
    choose g hg_mem hgx hgy hgbnd using fun y : {y // y ∈ V.erase x} ↦ hpair y.1 y.2
    by_cases hcard : (V.erase x).card = 0
    · refine ⟨Function.const X 1, hconst 1, rfl, fun y hy hyx ↦ ?_⟩
      have hmem : y ∈ V.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
      simp [Finset.card_eq_zero.mp hcard] at hmem
    · let S : X → ℝ := (∑ y ∈ (V.erase x).attach, g y) -
        Function.const X (((V.erase x).card : ℝ) - 1)
      have hS_mem : S ∈ ℱ :=
        ℱ.sub_mem (ℱ.sum_mem fun y _ ↦ hg_mem y) (hconst _)
      refine ⟨fun z ↦ min (max (S z) 0) 1, hclamp S hS_mem, ?_, fun y hy hyx ↦ ?_⟩
      · have hSx : S x = 1 := by
          simp only [S, Pi.sub_apply, Finset.sum_apply, Function.const_apply]
          have hsum : ∑ y ∈ (V.erase x).attach, g y x = ((V.erase x).card : ℝ) := by
            simp [hgx]
          linarith
        simp [hSx]
      · have hmem : y ∈ V.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
        have hSy : S y ≤ 0 := by
          simp only [S, Pi.sub_apply, Finset.sum_apply, Function.const_apply]
          let y₀ : {z // z ∈ V.erase x} := ⟨y, hmem⟩
          have hsplit := Finset.add_sum_erase (V.erase x).attach (fun z ↦ g z y)
            (Finset.mem_attach _ y₀)
          have hrest : ∑ z ∈ (V.erase x).attach.erase y₀, g z y ≤
              (((V.erase x).attach.erase y₀).card : ℝ) := by
            calc ∑ z ∈ (V.erase x).attach.erase y₀, g z y
                ≤ ∑ _z ∈ (V.erase x).attach.erase y₀, (1 : ℝ) :=
                  Finset.sum_le_sum fun z _ ↦ (hgbnd z y).2
              _ = (((V.erase x).attach.erase y₀).card : ℝ) := by simp
          have hcard_er : (((V.erase x).attach.erase y₀).card : ℝ) =
              ((V.erase x).card : ℝ) - 1 := by
            have h1 : ((V.erase x).attach.erase y₀).card + 1 = (V.erase x).card := by
              rw [Finset.card_erase_add_one (Finset.mem_attach _ y₀), Finset.card_attach]
            have h2 : (((V.erase x).attach.erase y₀).card : ℝ) + 1 = ((V.erase x).card : ℝ) := by
              exact_mod_cast h1
            linarith
          have hg0 : g y₀ y = 0 := hgy y₀
          linarith
        dsimp only
        rw [max_eq_right hSy, min_eq_left zero_le_one]
  choose φ hφ_mem hφ_one hφ_zero using fun x : {x // x ∈ V} ↦ hbump x.1 x.2
  refine ⟨∑ x ∈ V.attach, v x.1 • φ x, ℱ.sum_mem fun x _ ↦ ℱ.smul_mem _ (hφ_mem x), fun z hz ↦ ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ⟨z, hz⟩
    (fun x _ hxz ↦ by
      have hne : z ≠ x.1 := fun h ↦ hxz (Subtype.ext h.symm)
      rw [hφ_zero x z hz hne, mul_zero])
    (fun h ↦ (h (Finset.mem_attach _ ⟨z, hz⟩)).elim),
    hφ_one ⟨z, hz⟩, mul_one]

/-- The dyadic IFS `F_0(x) = x / 2`, `F_1(x) = (x + 1) / 2` restricted to `[0, 1]`. -/
def dyadicUnitIntervalIFS (i : Fin 2) (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨Dynamics.dyadicIFS i x.1, by
    rcases x with ⟨x, hx0, hx1⟩
    fin_cases i
    · simp only [Dynamics.dyadicIFS_apply, Nat.cast_zero, mem_Icc]
      constructor <;> linarith
    · simp only [Dynamics.dyadicIFS_apply, Nat.cast_one, mem_Icc]
      constructor <;> linarith⟩

@[simp]
lemma dyadicUnitIntervalIFS_val (i : Fin 2) (x : Icc (0 : ℝ) 1) :
    (dyadicUnitIntervalIFS i x : ℝ) = x.1 / 2 + (i : ℝ) / 2 := by
  simp only [dyadicUnitIntervalIFS, Dynamics.dyadicIFS_apply]; ring

/-- Weak-derivative predicate on `[0, 1]`: `g ∈ L²([0, 1])` represents `u : [0, 1] → ℝ` if
`u x = u 0 + ∫ t in Ioc 0 x, g t` for all `x ∈ [0, 1]`. -/
private def HasUnitIntervalWeakDeriv (u : Icc (0 : ℝ) 1 → ℝ) (g : ℝ → ℝ) : Prop :=
  MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
    ∀ x : Icc (0 : ℝ) 1, u x = u ⟨0, by norm_num⟩ + ∫ t in Ioc (0 : ℝ) x.1, g t

private lemma integrableOn_of_memLp_unitInterval {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    IntegrableOn g (Icc (0 : ℝ) 1) volume :=
  hg.integrable one_le_two

private lemma intervalIntegrable_of_integrableOn_unitInterval {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc (0 : ℝ) 1) volume) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable g volume a b :=
  (hg.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma ae_eq_zero_of_forall_integral_Ioc_eq_zero {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc (0 : ℝ) 1) volume)
    (h0 : ∀ x : Icc (0 : ℝ) 1, ∫ t in Ioc (0 : ℝ) x.1, g t = 0) :
    g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
  have hint : IntervalIntegrable g volume 0 1 :=
    intervalIntegrable_of_integrableOn_unitInterval hg (by norm_num) (by norm_num)
  have hderiv := hint.ae_hasDerivAt_integral
  have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff, measure_singleton]
  have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by simp [ae_iff, measure_singleton]
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hderiv, hne0, hne1] with x hx hx0 hx1 hxIcc
  have hxIoo : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hxIcc.1 hx0.symm, lt_of_le_of_ne hxIcc.2 hx1⟩
  have hgx : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, g t) (g x) x :=
    hx (by rw [uIcc_of_le zero_le_one]; exact hxIcc) 0
      (by rw [uIcc_of_le zero_le_one]; norm_num)
  have hzero_deriv : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, g t) 0 x := by
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hxIoo.1 hxIoo.2] with y hy
    rw [intervalIntegral.integral_of_le hy.1.le]
    exact h0 ⟨y, hy.1.le, hy.2.le⟩
  exact hgx.unique hzero_deriv

private lemma hasUnitIntervalWeakDeriv_ae_eq {u : Icc (0 : ℝ) 1 → ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : HasUnitIntervalWeakDeriv u g₁) (h₂ : HasUnitIntervalWeakDeriv u g₂) :
    g₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] g₂ := by
  have hsub : g₁ - g₂ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
    refine ae_eq_zero_of_forall_integral_Ioc_eq_zero
      ((integrableOn_of_memLp_unitInterval h₁.1).sub
        (integrableOn_of_memLp_unitInterval h₂.1)) fun x ↦ ?_
    have hi₁ : IntegrableOn g₁ (Ioc (0 : ℝ) x.1) volume :=
      (integrableOn_of_memLp_unitInterval h₁.1).mono_set
        (fun t ht ↦ ⟨ht.1.le, ht.2.trans x.2.2⟩)
    have hi₂ : IntegrableOn g₂ (Ioc (0 : ℝ) x.1) volume :=
      (integrableOn_of_memLp_unitInterval h₂.1).mono_set
        (fun t ht ↦ ⟨ht.1.le, ht.2.trans x.2.2⟩)
    rw [show ∫ t in Ioc (0 : ℝ) x.1, (g₁ - g₂) t =
        (∫ t in Ioc (0 : ℝ) x.1, g₁ t) - ∫ t in Ioc (0 : ℝ) x.1, g₂ t from
      integral_sub hi₁ hi₂]
    linarith [h₁.2 x, h₂.2 x]
  filter_upwards [hsub] with t ht
  exact sub_eq_zero.mp ht

/-- The Sobolev space `H¹([0, 1])` as a real linear subspace of `Icc (0 : ℝ) 1 → ℝ`. -/
def unitIntervalH1Submodule : Submodule ℝ (Icc (0 : ℝ) 1 → ℝ) where
  carrier := {u | ∃ g : ℝ → ℝ, HasUnitIntervalWeakDeriv u g}
  zero_mem' := ⟨0, MemLp.zero, fun _ ↦ by simp⟩
  add_mem' := by
    rintro u v ⟨gu, hgu⟩ ⟨gv, hgv⟩
    refine ⟨gu + gv, hgu.1.add hgv.1, fun x ↦ ?_⟩
    have hiu : IntegrableOn gu (Ioc (0 : ℝ) x.1) volume :=
      (integrableOn_of_memLp_unitInterval hgu.1).mono_set
        (fun t ht ↦ ⟨ht.1.le, ht.2.trans x.2.2⟩)
    have hiv : IntegrableOn gv (Ioc (0 : ℝ) x.1) volume :=
      (integrableOn_of_memLp_unitInterval hgv.1).mono_set
        (fun t ht ↦ ⟨ht.1.le, ht.2.trans x.2.2⟩)
    simp only [Pi.add_apply]
    rw [integral_add hiu hiv, hgu.2 x, hgv.2 x]; ring
  smul_mem' := by
    rintro c u ⟨gu, hgu⟩
    refine ⟨c • gu, hgu.1.const_smul c, fun x ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, hgu.2 x]; ring

private def unitIntervalWeakDeriv (u : Icc (0 : ℝ) 1 → ℝ) : ℝ → ℝ :=
  by classical
  exact if h : ∃ g : ℝ → ℝ, HasUnitIntervalWeakDeriv u g then h.choose else 0

private lemma hasUnitIntervalWeakDeriv_weakDeriv {u : Icc (0 : ℝ) 1 → ℝ}
    (hu : u ∈ unitIntervalH1Submodule) :
    HasUnitIntervalWeakDeriv u (unitIntervalWeakDeriv u) := by
  classical
  have hex : ∃ g : ℝ → ℝ, HasUnitIntervalWeakDeriv u g := hu
  change HasUnitIntervalWeakDeriv u
    (if h : ∃ g : ℝ → ℝ, HasUnitIntervalWeakDeriv u g then h.choose else 0)
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

/-- The Dirichlet resistance energy `ℰ(u, v) = ∫₀¹ u'(t) v'(t) dt` on `H¹([0, 1])`. -/
def unitIntervalH1Energy (u v : Icc (0 : ℝ) 1 → ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, unitIntervalWeakDeriv u t * unitIntervalWeakDeriv v t

private lemma unitIntervalH1Energy_eq {u v : Icc (0 : ℝ) 1 → ℝ} {gu gv : ℝ → ℝ}
    (hu : HasUnitIntervalWeakDeriv u gu) (hv : HasUnitIntervalWeakDeriv v gv) :
    unitIntervalH1Energy u v = ∫ t in Icc (0 : ℝ) 1, gu t * gv t := by
  have h1 := hasUnitIntervalWeakDeriv_ae_eq (hasUnitIntervalWeakDeriv_weakDeriv ⟨gu, hu⟩) hu
  have h2 := hasUnitIntervalWeakDeriv_ae_eq (hasUnitIntervalWeakDeriv_weakDeriv ⟨gv, hv⟩) hv
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with t ht1 ht2
  rw [ht1, ht2]

/-- Positive-part chain rule for primitives on `[0, 1]`: for `u(y) = c₀ + ∫₀ʸ g`,
`∫₀ˣ (if 0 < u t then g t else 0) dt = max (u x) 0 - max (u 0) 0`. -/
private lemma integral_posPart_of_primitive {g : ℝ → ℝ} {c₀ : ℝ}
    (hg : IntegrableOn g (Icc (0 : ℝ) 1) volume) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let u : ℝ → ℝ := fun y ↦ c₀ + ∫ t in (0 : ℝ)..y, g t
    ∫ t in (0 : ℝ)..x, (if 0 < u t then g t else 0) = max (u x) 0 - max (u 0) 0 := by
  intro u
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  have hu_prim : ContinuousOn (fun y ↦ ∫ t in (0 : ℝ)..y, g t) (Icc (0 : ℝ) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1)
      (by rwa [uIcc_of_le zero_le_one])
    rwa [uIcc_of_le zero_le_one] at h
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := continuousOn_const.add hu_prim
  have hu_sub {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
      ∫ t in a..b, g t = u b - u a := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := a) (c := b)
      (intervalIntegrable_of_integrableOn_unitInterval hg (by norm_num) ha)
      (intervalIntegrable_of_integrableOn_unitInterval hg ha hb)
    simp only [u]; linarith
  let U : Set ℝ := {t ∈ Ioo 0 x | 0 < u t}
  have hU_sub : U ⊆ Ioo 0 x := fun _ ht ↦ ht.1
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro t ⟨htIoo, htu⟩
    have hcont_t : ContinuousAt u t :=
      hu_cont.continuousAt (Icc_mem_nhds (by linarith [htIoo.1]) (by linarith [htIoo.2]))
    exact Filter.inter_mem (Ioo_mem_nhds htIoo.1 htIoo.2)
      (hcont_t.eventually (lt_mem_nhds htu))
  have hlhs_eq : ∫ t in (0 : ℝ)..x, (if 0 < u t then g t else 0) = ∫ t in U, g t := by
    rw [intervalIntegral.integral_of_le hx0, integral_Ioc_eq_integral_Ioo]
    have hcongr : EqOn (fun t ↦ if 0 < u t then g t else 0) (U.indicator g) (Ioo 0 x) := by
      intro t ht
      by_cases h : 0 < u t
      · simp only [h, ↓reduceIte, Set.indicator_of_mem (show t ∈ U from ⟨ht, h⟩)]
      · simp only [h, ↓reduceIte, Set.indicator_of_notMem (show t ∉ U from fun h' ↦ h h'.2)]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      setIntegral_indicator hU_open.measurableSet, inter_eq_right.mpr hU_sub]
  let 𝒮 : Set (Set ℝ) := (fun y ↦ connectedComponentIn U y) '' U
  have h𝒮_open : ∀ C ∈ 𝒮, IsOpen C := by
    rintro _ ⟨y, _, rfl⟩; exact hU_open.connectedComponentIn
  have h𝒮_ne : ∀ C ∈ 𝒮, C.Nonempty := by
    rintro _ ⟨y, hy, rfl⟩; exact ⟨y, mem_connectedComponentIn hy⟩
  have h𝒮_sub : ∀ C ∈ 𝒮, C ⊆ U := by
    rintro _ ⟨y, _, rfl⟩; exact connectedComponentIn_subset U y
  have h𝒮_conn : ∀ C ∈ 𝒮, IsConnected C := by
    rintro _ ⟨y, hy, rfl⟩; exact isConnected_connectedComponentIn_iff.mpr hy
  have h𝒮_disj : 𝒮.PairwiseDisjoint id := by
    rintro C₁ ⟨y₁, _, rfl⟩ C₂ ⟨y₂, _, rfl⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    exact hne ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)
  have h𝒮_count : 𝒮.Countable := h𝒮_disj.countable_of_isOpen h𝒮_open h𝒮_ne
  have hU_union : (⋃ C : 𝒮, (C : Set ℝ)) = U := by
    ext t; simp only [mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨C, hC, htC⟩ ↦ h𝒮_sub C hC htC,
      fun ht ↦ ⟨connectedComponentIn U t, ⟨t, ht, rfl⟩, mem_connectedComponentIn ht⟩⟩
  have hC_Ioo (C : Set ℝ) (hC : C ∈ 𝒮) :
      C = Ioo (sInf C) (sSup C) ∧ 0 ≤ sInf C ∧ sInf C < sSup C ∧ sSup C ≤ x := by
    have hne := h𝒮_ne C hC
    have hopen := h𝒮_open C hC
    have hconn := h𝒮_conn C hC
    have hsub := (h𝒮_sub C hC).trans hU_sub
    have hbl : BddBelow C := ⟨0, fun t ht ↦ (hsub ht).1.le⟩
    have hba : BddAbove C := ⟨x, fun t ht ↦ (hsub ht).2.le⟩
    have heq : C = Ioo (sInf C) (sSup C) := by
      ext t; constructor
      · intro ht
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t ht
        have hl : t - ε / 2 ∈ C :=
          hball (by
            rw [Metric.mem_ball, Real.dist_eq, show t - ε / 2 - t = -(ε / 2) by ring, abs_neg,
              abs_of_pos (by linarith)]
            linarith)
        have hr : t + ε / 2 ∈ C :=
          hball (by
            rw [Metric.mem_ball, Real.dist_eq, show t + ε / 2 - t = ε / 2 by ring,
              abs_of_pos (by linarith)]
            linarith)
        exact ⟨lt_of_le_of_lt (csInf_le hbl hl) (by linarith),
          lt_of_lt_of_le (by linarith) (le_csSup hba hr)⟩
      · intro ⟨hlt, hgt⟩
        obtain ⟨p, hpC, hpt⟩ := exists_lt_of_csInf_lt hne hlt
        obtain ⟨q, hqC, htq⟩ := exists_lt_of_lt_csSup hne hgt
        exact hconn.isPreconnected.ordConnected.out hpC hqC ⟨hpt.le, htq.le⟩
    have hlt : sInf C < sSup C := by
      obtain ⟨t, ht⟩ := hne
      rw [heq] at ht
      exact ht.1.trans ht.2
    exact ⟨heq, le_csInf hne fun t ht ↦ (hsub ht).1.le, hlt,
      csSup_le hne fun t ht ↦ (hsub ht).2.le⟩
  have hC_notMem (C : Set ℝ) (hC : C ∈ 𝒮) : sInf C ∉ U ∧ sSup C ∉ U := by
    rcases hC with ⟨y, hy, rfl⟩
    dsimp only
    obtain ⟨heq, _, hlt, _⟩ := hC_Ioo (connectedComponentIn U y) ⟨y, hy, rfl⟩
    constructor
    · intro ha
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open (sInf (connectedComponentIn U y)) ha
      let δ := min ε (sSup (connectedComponentIn U y) - sInf (connectedComponentIn U y))
      have hδ : 0 < δ := lt_min hε (sub_pos.mpr hlt)
      have hIoo_sub : Ioo (sInf (connectedComponentIn U y) - δ / 2)
          (sInf (connectedComponentIn U y) + δ / 2) ⊆ U := fun t ht ↦
        hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have hδ1 : δ ≤ ε := min_le_left _ _
          constructor <;> linarith [ht.1, ht.2])
      let z := sInf (connectedComponentIn U y) + δ / 4
      have hzC : z ∈ connectedComponentIn U y := by
        have hδ2 : δ ≤ sSup (connectedComponentIn U y) - sInf (connectedComponentIn U y) :=
          min_le_right _ _
        rw [heq]; exact ⟨by dsimp only [z]; linarith, by dsimp only [z]; linarith⟩
      have hzI : z ∈ Ioo (sInf (connectedComponentIn U y) - δ / 2)
          (sInf (connectedComponentIn U y) + δ / 2) :=
        ⟨by dsimp only [z]; linarith, by dsimp only [z]; linarith⟩
      have haI : sInf (connectedComponentIn U y) ∈
          Ioo (sInf (connectedComponentIn U y) - δ / 2)
            (sInf (connectedComponentIn U y) + δ / 2) := ⟨by linarith, by linarith⟩
      have haC' : sInf (connectedComponentIn U y) ∈ connectedComponentIn U z :=
        isPreconnected_Ioo.subset_connectedComponentIn hzI hIoo_sub haI
      have haC : sInf (connectedComponentIn U y) ∈ connectedComponentIn U y := by
        rwa [← connectedComponentIn_eq hzC] at haC'
      have haIoo : sInf (connectedComponentIn U y) ∈
          Ioo (sInf (connectedComponentIn U y)) (sSup (connectedComponentIn U y)) :=
        heq.subset haC
      exact lt_irrefl _ haIoo.1
    · intro hb
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open (sSup (connectedComponentIn U y)) hb
      let δ := min ε (sSup (connectedComponentIn U y) - sInf (connectedComponentIn U y))
      have hδ : 0 < δ := lt_min hε (sub_pos.mpr hlt)
      have hIoo_sub : Ioo (sSup (connectedComponentIn U y) - δ / 2)
          (sSup (connectedComponentIn U y) + δ / 2) ⊆ U := fun t ht ↦
        hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have hδ1 : δ ≤ ε := min_le_left _ _
          constructor <;> linarith [ht.1, ht.2])
      let z := sSup (connectedComponentIn U y) - δ / 4
      have hzC : z ∈ connectedComponentIn U y := by
        have hδ2 : δ ≤ sSup (connectedComponentIn U y) - sInf (connectedComponentIn U y) :=
          min_le_right _ _
        rw [heq]; exact ⟨by dsimp only [z]; linarith, by dsimp only [z]; linarith⟩
      have hzI : z ∈ Ioo (sSup (connectedComponentIn U y) - δ / 2)
          (sSup (connectedComponentIn U y) + δ / 2) :=
        ⟨by dsimp only [z]; linarith, by dsimp only [z]; linarith⟩
      have hbI : sSup (connectedComponentIn U y) ∈
          Ioo (sSup (connectedComponentIn U y) - δ / 2)
            (sSup (connectedComponentIn U y) + δ / 2) := ⟨by linarith, by linarith⟩
      have hbC' : sSup (connectedComponentIn U y) ∈ connectedComponentIn U z :=
        isPreconnected_Ioo.subset_connectedComponentIn hzI hIoo_sub hbI
      have hbC : sSup (connectedComponentIn U y) ∈ connectedComponentIn U y := by
        rwa [← connectedComponentIn_eq hzC] at hbC'
      have hbIoo : sSup (connectedComponentIn U y) ∈
          Ioo (sInf (connectedComponentIn U y)) (sSup (connectedComponentIn U y)) :=
        heq.subset hbC
      exact lt_irrefl _ hbIoo.2
  have hC_endpoints (C : Set ℝ) (hC : C ∈ 𝒮) :
      u (sInf C) = (if sInf C = 0 then max (u 0) 0 else 0) ∧
      u (sSup C) = (if sSup C = x then max (u x) 0 else 0) := by
    obtain ⟨heq, ha0, hab, hbx⟩ := hC_Ioo C hC
    obtain ⟨haU, hbU⟩ := hC_notMem C hC
    have hC_pos : ∀ t ∈ C, 0 ≤ u t := fun t ht ↦ (h𝒮_sub C hC ht).2.le
    have hcl_eq : closure C = Icc (sInf C) (sSup C) := by
      calc closure C = closure (Ioo (sInf C) (sSup C)) := congrArg closure heq
        _ = Icc (sInf C) (sSup C) := closure_Ioo hab.ne
    have ha_ge : 0 ≤ u (sInf C) := by
      have hcl : sInf C ∈ closure C := by rw [hcl_eq]; exact ⟨le_rfl, hab.le⟩
      have haI : sInf C ∈ Icc (0 : ℝ) 1 := ⟨ha0, by linarith⟩
      have htend : Tendsto u (𝓝[C] (sInf C)) (𝓝 (u (sInf C))) :=
        (hu_cont (sInf C) haI).mono_left <| nhdsWithin_mono _
          ((h𝒮_sub C hC).trans (hU_sub.trans (fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hx1⟩)))
      have hne_f : (𝓝[C] (sInf C)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
      exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hC_pos)
    have hb_ge : 0 ≤ u (sSup C) := by
      have hcl : sSup C ∈ closure C := by rw [hcl_eq]; exact ⟨hab.le, le_rfl⟩
      have hbI : sSup C ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hbx.trans hx1⟩
      have htend : Tendsto u (𝓝[C] (sSup C)) (𝓝 (u (sSup C))) :=
        (hu_cont (sSup C) hbI).mono_left <| nhdsWithin_mono _
          ((h𝒮_sub C hC).trans (hU_sub.trans (fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hx1⟩)))
      have hne_f : (𝓝[C] (sSup C)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
      exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hC_pos)
    constructor
    · by_cases h0 : sInf C = 0
      · simp only [h0, ↓reduceIte]; rw [max_eq_left (h0 ▸ ha_ge)]
      · simp only [h0, ↓reduceIte]
        have ha_pos : 0 < sInf C := lt_of_le_of_ne ha0 (Ne.symm h0)
        have ha_le : u (sInf C) ≤ 0 := by
          by_contra hlt
          push Not at hlt
          exact haU ⟨⟨ha_pos, hab.trans_le hbx⟩, hlt⟩
        exact le_antisymm ha_le ha_ge
    · by_cases h1 : sSup C = x
      · simp only [h1, ↓reduceIte]; rw [max_eq_left (h1 ▸ hb_ge)]
      · simp only [h1, ↓reduceIte]
        have hb_lt : sSup C < x := lt_of_le_of_ne hbx h1
        have hb_le : u (sSup C) ≤ 0 := by
          by_contra hlt
          push Not at hlt
          exact hbU ⟨⟨ha0.trans_lt hab, hb_lt⟩, hlt⟩
        exact le_antisymm hb_le hb_ge
  let f₁ : 𝒮 → ℝ := fun C ↦ if sSup C.1 = x then max (u x) 0 else 0
  let f₀ : 𝒮 → ℝ := fun C ↦ if sInf C.1 = 0 then max (u 0) 0 else 0
  have huniq_right : ∀ C₁ C₂ : 𝒮, sSup C₁.1 = x → sSup C₂.1 = x → C₁ = C₂ := by
    intro C₁ C₂ h1 h2
    obtain ⟨heq₁, _, hlt₁, _⟩ := hC_Ioo C₁.1 C₁.2
    obtain ⟨heq₂, _, hlt₂, _⟩ := hC_Ioo C₂.1 C₂.2
    by_contra hne
    have hdisj := h𝒮_disj C₁.2 C₂.2 (fun h ↦ hne (Subtype.ext h))
    let z := (max (sInf C₁.1) (sInf C₂.1) + x) / 2
    have hmax_lt : max (sInf C₁.1) (sInf C₂.1) < x := max_lt (h1 ▸ hlt₁) (h2 ▸ hlt₂)
    have hz₁ : z ∈ C₁.1 := by
      rw [heq₁, h1]; dsimp only [z]
      exact ⟨by linarith [le_max_left (sInf C₁.1) (sInf C₂.1)], by linarith⟩
    have hz₂ : z ∈ C₂.1 := by
      rw [heq₂, h2]; dsimp only [z]
      exact ⟨by linarith [le_max_right (sInf C₁.1) (sInf C₂.1)], by linarith⟩
    exact Set.disjoint_left.mp hdisj hz₁ hz₂
  have huniq_left : ∀ C₁ C₂ : 𝒮, sInf C₁.1 = 0 → sInf C₂.1 = 0 → C₁ = C₂ := by
    intro C₁ C₂ h1 h2
    obtain ⟨heq₁, _, hlt₁, _⟩ := hC_Ioo C₁.1 C₁.2
    obtain ⟨heq₂, _, hlt₂, _⟩ := hC_Ioo C₂.1 C₂.2
    by_contra hne
    have hdisj := h𝒮_disj C₁.2 C₂.2 (fun h ↦ hne (Subtype.ext h))
    let z := min (sSup C₁.1) (sSup C₂.1) / 2
    have hmin_pos : 0 < min (sSup C₁.1) (sSup C₂.1) := lt_min (h1 ▸ hlt₁) (h2 ▸ hlt₂)
    have hz₁ : z ∈ C₁.1 := by
      rw [heq₁, h1]; dsimp only [z]
      exact ⟨by linarith, by linarith [min_le_left (sSup C₁.1) (sSup C₂.1)]⟩
    have hz₂ : z ∈ C₂.1 := by
      rw [heq₂, h2]; dsimp only [z]
      exact ⟨by linarith, by linarith [min_le_right (sSup C₁.1) (sSup C₂.1)]⟩
    exact Set.disjoint_left.mp hdisj hz₁ hz₂
  have hf₁_hasSum : HasSum f₁ (max (u x) 0) := by
    by_cases hux : 0 < u x
    · have htend : Tendsto u (𝓝[Icc (0 : ℝ) 1] x) (𝓝 (u x)) := hu_cont x ⟨hx0, hx1⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
        (htend.eventually (lt_mem_nhds hux))
      let ε := min δ x
      have hε : 0 < ε := lt_min hδ hx_pos
      have hsub : Ioo (x - ε) x ⊆ U := fun t ht ↦ by
        refine ⟨⟨by linarith [ht.1, min_le_right δ x], ht.2⟩,
          hball ⟨?_, ⟨by linarith [ht.1, min_le_right δ x], ht.2.le.trans hx1⟩⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1, min_le_left δ x], by linarith [ht.2, hδ]⟩
      let y₀ := x - ε / 2
      have hy₀I : y₀ ∈ Ioo (x - ε) x := ⟨by dsimp only [y₀]; linarith, by dsimp only [y₀]; linarith⟩
      have hy₀U : y₀ ∈ U := hsub hy₀I
      let C₀ : 𝒮 := ⟨connectedComponentIn U y₀, ⟨y₀, hy₀U, rfl⟩⟩
      have hC₀_sub : Ioo (x - ε) x ⊆ C₀.1 :=
        isPreconnected_Ioo.subset_connectedComponentIn hy₀I hsub
      have hC₀_sup : sSup C₀.1 = x := by
        refine le_antisymm (hC_Ioo C₀.1 C₀.2).2.2.2 ?_
        have hba : BddAbove C₀.1 := ⟨x, fun t ht ↦ (hU_sub (h𝒮_sub C₀.1 C₀.2 ht)).2.le⟩
        have hle : ∀ t ∈ Ioo (x - ε) x, t ≤ sSup C₀.1 := fun t ht ↦ le_csSup hba (hC₀_sub ht)
        by_contra hlt
        push Not at hlt
        let z := (max (x - ε) (sSup C₀.1) + x) / 2
        have hmlt := max_lt (by linarith : x - ε < x) hlt
        have hzI : z ∈ Ioo (x - ε) x :=
          ⟨by dsimp only [z]; linarith [le_max_left (x - ε) (sSup C₀.1)],
            by dsimp only [z]; linarith⟩
        have hle_z := hle z hzI
        dsimp only [z] at hle_z
        linarith [le_max_right (x - ε) (sSup C₀.1)]
      have hzero : ∀ C : 𝒮, C ≠ C₀ → f₁ C = 0 := fun C hne ↦ by
        have hne' : sSup C.1 ≠ x := fun h ↦ hne (huniq_right C C₀ h hC₀_sup)
        simp only [f₁, hne', ↓reduceIte]
      simpa only [f₁, hC₀_sup, ↓reduceIte] using hasSum_single C₀ hzero
    · push Not at hux
      have hzero : f₁ = 0 := funext fun C ↦ by simp [f₁, max_eq_right hux]
      rw [hzero, max_eq_right hux]; exact hasSum_zero
  have hf₀_hasSum : HasSum f₀ (max (u 0) 0) := by
    by_cases hu0 : 0 < u 0
    · have htend : Tendsto u (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 (u 0)) := hu_cont 0 (by norm_num)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
        (htend.eventually (lt_mem_nhds hu0))
      let ε := min δ x
      have hε : 0 < ε := lt_min hδ hx_pos
      have hsub : Ioo 0 ε ⊆ U := fun t ht ↦ by
        refine ⟨⟨ht.1, ht.2.trans_le (min_le_right δ x)⟩,
          hball ⟨?_, ⟨ht.1.le, (ht.2.trans_le (min_le_right δ x)).le.trans hx1⟩⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2.trans_le (min_le_left δ x)
      let y₀ := ε / 2
      have hy₀I : y₀ ∈ Ioo 0 ε := ⟨by dsimp only [y₀]; linarith, by dsimp only [y₀]; linarith⟩
      have hy₀U : y₀ ∈ U := hsub hy₀I
      let C₀ : 𝒮 := ⟨connectedComponentIn U y₀, ⟨y₀, hy₀U, rfl⟩⟩
      have hC₀_sub : Ioo 0 ε ⊆ C₀.1 :=
        isPreconnected_Ioo.subset_connectedComponentIn hy₀I hsub
      have hC₀_inf : sInf C₀.1 = 0 := by
        refine le_antisymm ?_ (hC_Ioo C₀.1 C₀.2).2.1
        have hbl : BddBelow C₀.1 := ⟨0, fun t ht ↦ (hU_sub (h𝒮_sub C₀.1 C₀.2 ht)).1.le⟩
        have hle : ∀ t ∈ Ioo 0 ε, sInf C₀.1 ≤ t := fun t ht ↦ csInf_le hbl (hC₀_sub ht)
        by_contra hgt
        push Not at hgt
        let z := min ε (sInf C₀.1) / 2
        have hzI : z ∈ Ioo 0 ε :=
          ⟨by dsimp only [z]; linarith [lt_min hε hgt],
            by dsimp only [z]; linarith [min_le_left ε (sInf C₀.1), lt_min hε hgt]⟩
        have hle_z := hle z hzI
        dsimp only [z] at hle_z
        linarith [min_le_right ε (sInf C₀.1)]
      have hzero : ∀ C : 𝒮, C ≠ C₀ → f₀ C = 0 := fun C hne ↦ by
        have hne' : sInf C.1 ≠ 0 := fun h ↦ hne (huniq_left C C₀ h hC₀_inf)
        simp only [f₀, hne', ↓reduceIte]
      simpa only [f₀, hC₀_inf, ↓reduceIte] using hasSum_single C₀ hzero
    · push Not at hu0
      have hzero : f₀ = 0 := funext fun C ↦ by simp [f₀, max_eq_right hu0]
      rw [hzero, max_eq_right hu0]; exact hasSum_zero
  have : Countable 𝒮 := h𝒮_count.to_subtype
  have hint_U : IntegrableOn g (⋃ C : 𝒮, (C : Set ℝ)) volume := by
    rw [hU_union]
    exact hg.mono_set (hU_sub.trans (fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hx1⟩))
  have hterm (C : 𝒮) : ∫ t in (C : Set ℝ), g t = f₁ C - f₀ C := by
    obtain ⟨heq, ha0, hab, hbx⟩ := hC_Ioo C.1 C.2
    obtain ⟨hinf, hsup⟩ := hC_endpoints C.1 C.2
    rw [heq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      hu_sub ⟨ha0, by linarith⟩ ⟨by linarith, hbx.trans hx1⟩, hinf, hsup]
  rw [hlhs_eq, ← hU_union,
    integral_iUnion (s := fun C : 𝒮 ↦ (C : Set ℝ)) (fun C ↦ (h𝒮_open C.1 C.2).measurableSet)
      (fun C₁ C₂ hne ↦ h𝒮_disj C₁.2 C₂.2 (fun h ↦ hne (Subtype.ext h))) hint_U]
  simp_rw [hterm]
  exact (hf₁_hasSum.sub hf₀_hasSum).tsum_eq

private lemma unitIntervalH1_posPart {u : Icc (0 : ℝ) 1 → ℝ} (hu : u ∈ unitIntervalH1Submodule) :
    (fun x ↦ max (u x) 0) ∈ unitIntervalH1Submodule ∧
      unitIntervalH1Energy (fun x ↦ max (u x) 0) (fun x ↦ max (u x) 0) ≤
        unitIntervalH1Energy u u := by
  obtain ⟨g, hgu⟩ := hu
  have hg_int : IntegrableOn g (Icc (0 : ℝ) 1) volume := integrableOn_of_memLp_unitInterval hgu.1
  let uExt : ℝ → ℝ := fun y ↦ u ⟨0, by norm_num⟩ + ∫ t in (0 : ℝ)..y, g t
  have huExt_eq (x : Icc (0 : ℝ) 1) : uExt x.1 = u x := by
    simp only [uExt, intervalIntegral.integral_of_le x.2.1]; exact (hgu.2 x).symm
  have huExt_prim : ContinuousOn (fun y ↦ ∫ t in (0 : ℝ)..y, g t) (Icc (0 : ℝ) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1)
      (by rwa [uIcc_of_le zero_le_one])
    rwa [uIcc_of_le zero_le_one] at h
  have huExt_cont : ContinuousOn uExt (Icc (0 : ℝ) 1) := continuousOn_const.add huExt_prim
  let s : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | 0 < uExt t}
  have hs_meas : MeasurableSet s := by
    have hopen_sub : IsOpen {x : Icc (0 : ℝ) 1 | 0 < uExt x.1} :=
      isOpen_lt continuous_const huExt_cont.domRestrict
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hopen_sub
    have hs_eq : s = W ∩ Icc (0 : ℝ) 1 := by
      ext t; constructor
      · rintro ⟨htI, htu⟩
        have hmem : (⟨t, htI⟩ : Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' W := by
          rw [hW_eq]; exact htu
        exact ⟨hmem, htI⟩
      · rintro ⟨htW, htI⟩
        have hmem : (⟨t, htI⟩ : Icc (0 : ℝ) 1) ∈ {x : Icc (0 : ℝ) 1 | 0 < uExt x.1} := by
          rw [← hW_eq]; exact htW
        exact ⟨htI, hmem⟩
    rw [hs_eq]
    exact hW_open.measurableSet.inter measurableSet_Icc
  let g₁ : ℝ → ℝ := s.indicator g
  have hg₁_mem : MemLp g₁ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    hgu.1.indicator hs_meas.nullMeasurableSet
  have hpos_deriv : HasUnitIntervalWeakDeriv (fun x ↦ max (u x) 0) g₁ := by
    refine ⟨hg₁_mem, fun x ↦ ?_⟩
    have hcongr : EqOn g₁ (fun t ↦ if 0 < uExt t then g t else 0) (Ioc (0 : ℝ) x.1) := by
      intro t ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans x.2.2⟩
      by_cases h : 0 < uExt t
      · simp only [g₁, h, ↓reduceIte, Set.indicator_of_mem (show t ∈ s from ⟨htI, h⟩)]
      · simp only [g₁, h, ↓reduceIte, Set.indicator_of_notMem (show t ∉ s from fun h' ↦ h h'.2)]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le x.2.1,
      integral_posPart_of_primitive hg_int x.2.1 x.2.2]
    change max (u x) 0 = max (u ⟨0, by norm_num⟩) 0 + (max (uExt x.1) 0 - max (uExt 0) 0)
    rw [huExt_eq x, huExt_eq ⟨0, by norm_num⟩]
    ring
  refine ⟨⟨g₁, hpos_deriv⟩, ?_⟩
  rw [unitIntervalH1Energy_eq hpos_deriv hpos_deriv, unitIntervalH1Energy_eq hgu hgu]
  refine integral_mono (hg₁_mem.integrable_mul hg₁_mem) (hgu.1.integrable_mul hgu.1) fun t ↦ ?_
  by_cases ht : t ∈ s
  · simp [g₁, ht]
  · simp [g₁, ht, mul_self_nonneg]

@[simp]
lemma unitIntervalH1_const_mem (c : ℝ) :
    Function.const (Icc (0 : ℝ) 1) c ∈ unitIntervalH1Submodule :=
  ⟨0, MemLp.zero, fun _ ↦ by simp⟩

lemma unitIntervalH1Energy_symm {u v : Icc (0 : ℝ) 1 → ℝ}
    (hu : u ∈ unitIntervalH1Submodule) (hv : v ∈ unitIntervalH1Submodule) :
    unitIntervalH1Energy u v = unitIntervalH1Energy v u := by
  obtain ⟨gu, hgu⟩ := hu
  obtain ⟨gv, hgv⟩ := hv
  rw [unitIntervalH1Energy_eq hgu hgv, unitIntervalH1Energy_eq hgv hgu]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ mul_comm _ _)

lemma unitIntervalH1Energy_nonneg {u : Icc (0 : ℝ) 1 → ℝ} (hu : u ∈ unitIntervalH1Submodule) :
    0 ≤ unitIntervalH1Energy u u := by
  obtain ⟨gu, hgu⟩ := hu
  rw [unitIntervalH1Energy_eq hgu hgu]
  exact integral_nonneg fun t ↦ mul_self_nonneg _

lemma unitIntervalH1Energy_add_left {u v w : Icc (0 : ℝ) 1 → ℝ}
    (hu : u ∈ unitIntervalH1Submodule) (hv : v ∈ unitIntervalH1Submodule)
    (hw : w ∈ unitIntervalH1Submodule) :
    unitIntervalH1Energy (u + v) w = unitIntervalH1Energy u w + unitIntervalH1Energy v w := by
  obtain ⟨gu, hgu⟩ := hu
  obtain ⟨gv, hgv⟩ := hv
  obtain ⟨gw, hgw⟩ := hw
  have huv : HasUnitIntervalWeakDeriv (u + v) (gu + gv) := by
    refine ⟨hgu.1.add hgv.1, fun x ↦ ?_⟩
    have hiu : IntegrableOn gu (Ioc (0 : ℝ) x.1) volume :=
      (integrableOn_of_memLp_unitInterval hgu.1).mono_set
        (fun t ht ↦ ⟨ht.1.le, ht.2.trans x.2.2⟩)
    have hiv : IntegrableOn gv (Ioc (0 : ℝ) x.1) volume :=
      (integrableOn_of_memLp_unitInterval hgv.1).mono_set
        (fun t ht ↦ ⟨ht.1.le, ht.2.trans x.2.2⟩)
    simp only [Pi.add_apply]; rw [integral_add hiu hiv, hgu.2 x, hgv.2 x]; ring
  rw [unitIntervalH1Energy_eq huv hgw, unitIntervalH1Energy_eq hgu hgw,
    unitIntervalH1Energy_eq hgv hgw]
  have hsplit : (fun t ↦ (gu + gv) t * gw t) = fun t ↦ gu t * gw t + gv t * gw t :=
    funext fun t ↦ by simp only [Pi.add_apply]; ring
  have hiuw : IntegrableOn (fun t ↦ gu t * gw t) (Icc (0 : ℝ) 1) volume :=
    hgu.1.integrable_mul hgw.1
  have hivw : IntegrableOn (fun t ↦ gv t * gw t) (Icc (0 : ℝ) 1) volume :=
    hgv.1.integrable_mul hgw.1
  rw [hsplit, integral_add hiuw hivw]

lemma unitIntervalH1Energy_smul_left (c : ℝ) {u v : Icc (0 : ℝ) 1 → ℝ}
    (hu : u ∈ unitIntervalH1Submodule) (hv : v ∈ unitIntervalH1Submodule) :
    unitIntervalH1Energy (c • u) v = c * unitIntervalH1Energy u v := by
  obtain ⟨gu, hgu⟩ := hu
  obtain ⟨gv, hgv⟩ := hv
  have hcu : HasUnitIntervalWeakDeriv (c • u) (c • gu) := by
    refine ⟨hgu.1.const_smul c, fun x ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]; rw [integral_const_mul, hgu.2 x]; ring
  rw [unitIntervalH1Energy_eq hcu hgv, unitIntervalH1Energy_eq hgu hgv]
  have hsplit : (fun t ↦ (c • gu) t * gv t) = fun t ↦ c * (gu t * gv t) :=
    funext fun t ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsplit, integral_const_mul]

lemma unitIntervalH1Energy_eq_zero_iff {u : Icc (0 : ℝ) 1 → ℝ}
    (hu : u ∈ unitIntervalH1Submodule) :
    unitIntervalH1Energy u u = 0 ↔ ∃ c : ℝ, u = Function.const (Icc (0 : ℝ) 1) c := by
  obtain ⟨gu, hgu⟩ := hu
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [unitIntervalH1Energy_eq hgu hgu] at h0
    have hae : (fun t ↦ gu t * gu t) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun t ↦ mul_self_nonneg _)
        (hgu.1.integrable_mul hgu.1)).mp h0
    have hgu0 : gu =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
      filter_upwards [hae] with t ht
      exact mul_self_eq_zero.mp ht
    refine ⟨u ⟨0, by norm_num⟩, funext fun x ↦ ?_⟩
    rw [hgu.2 x]
    have hsub : gu =ᵐ[volume.restrict (Ioc (0 : ℝ) x.1)] 0 :=
      ae_restrict_of_ae_restrict_of_subset
        (show Ioc (0 : ℝ) x.1 ⊆ Icc (0 : ℝ) 1 from fun t ht ↦ ⟨ht.1.le, ht.2.trans x.2.2⟩) hgu0
    simp [integral_congr_ae hsub]
  · subst hc
    have h0 : HasUnitIntervalWeakDeriv (Function.const _ c) 0 := ⟨MemLp.zero, fun _ ↦ by simp⟩
    rw [unitIntervalH1Energy_eq h0 h0]; simp

lemma unitIntervalH1_complete {s : ℕ → Icc (0 : ℝ) 1 → ℝ}
    (hs : ∀ n : ℕ, s n ∈ unitIntervalH1Submodule)
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      unitIntervalH1Energy (s m - s n) (s m - s n) < ε) :
    ∃ u ∈ unitIntervalH1Submodule,
      Tendsto (fun n : ℕ ↦ unitIntervalH1Energy (s n - u) (s n - u)) atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  choose g hg using hs
  let G : ℕ → Lp ℝ 2 μ := fun n ↦ (hg n).1.toLp (g n)
  have hnorm_sq (m n : ℕ) :
      ‖G m - G n‖ ^ 2 = unitIntervalH1Energy (s m - s n) (s m - s n) := by
    have hsub_d : HasUnitIntervalWeakDeriv (s m - s n) (g m - g n) := by
      refine ⟨(hg m).1.sub (hg n).1, fun x ↦ ?_⟩
      have him : IntegrableOn (g m) (Ioc (0 : ℝ) x.1) volume :=
        (integrableOn_of_memLp_unitInterval (hg m).1).mono_set
          (fun t ht ↦ ⟨ht.1.le, ht.2.trans x.2.2⟩)
      have hin : IntegrableOn (g n) (Ioc (0 : ℝ) x.1) volume :=
        (integrableOn_of_memLp_unitInterval (hg n).1).mono_set
          (fun t ht ↦ ⟨ht.1.le, ht.2.trans x.2.2⟩)
      simp only [Pi.sub_apply]; rw [integral_sub him hin, (hg m).2 x, (hg n).2 x]; ring
    rw [unitIntervalH1Energy_eq hsub_d hsub_d, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (G m) (G n), (hg m).1.coeFn_toLp, (hg n).1.coeFn_toLp]
      with t hsub hm hn
    simp only [G, hsub, Pi.sub_apply, hm, hn, RCLike.inner_apply, conj_trivial]
  have hGcauchy : CauchySeq G := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hcauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖G m - G n‖ ^ 2 < ε ^ 2 := by rw [hnorm_sq m n]; exact hN m hm n hn
    nlinarith [norm_nonneg (G m - G n)]
  obtain ⟨Glim, hGlim⟩ := cauchySeq_tendsto_of_complete hGcauchy
  let u : Icc (0 : ℝ) 1 → ℝ := fun x ↦ ∫ t in Ioc (0 : ℝ) x.1, (Glim : ℝ → ℝ) t
  have hu_d : HasUnitIntervalWeakDeriv u (Glim : ℝ → ℝ) :=
    ⟨Lp.memLp Glim, fun x ↦ by simp [u]⟩
  refine ⟨u, ⟨(Glim : ℝ → ℝ), hu_d⟩, ?_⟩
  have hnorm0 : Tendsto (fun n ↦ ‖G n - Glim‖ ^ 2) atTop (𝓝 0) := by
    simpa [dist_eq_norm] using (tendsto_iff_dist_tendsto_zero.mp hGlim).pow 2
  refine hnorm0.congr fun n ↦ ?_
  have hsub_d : HasUnitIntervalWeakDeriv (s n - u) (g n - (Glim : ℝ → ℝ)) := by
    refine ⟨(hg n).1.sub (Lp.memLp Glim), fun x ↦ ?_⟩
    have hin : IntegrableOn (g n) (Ioc (0 : ℝ) x.1) volume :=
      (integrableOn_of_memLp_unitInterval (hg n).1).mono_set
        (fun t ht ↦ ⟨ht.1.le, ht.2.trans x.2.2⟩)
    have hil : IntegrableOn (Glim : ℝ → ℝ) (Ioc (0 : ℝ) x.1) volume :=
      (integrableOn_of_memLp_unitInterval (Lp.memLp Glim)).mono_set
        (fun t ht ↦ ⟨ht.1.le, ht.2.trans x.2.2⟩)
    simp only [Pi.sub_apply]; rw [integral_sub hin hil, (hg n).2 x, hu_d.2 x]; ring
  rw [unitIntervalH1Energy_eq hsub_d hsub_d, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (G n) Glim, (hg n).1.coeFn_toLp] with t hsub hn
  simp only [G, hsub, Pi.sub_apply, hn, RCLike.inner_apply, conj_trivial]

lemma unitIntervalH1_markov {u : Icc (0 : ℝ) 1 → ℝ} (hu : u ∈ unitIntervalH1Submodule) :
    (fun x ↦ min (max (u x) 0) 1) ∈ unitIntervalH1Submodule ∧
      unitIntervalH1Energy (fun x ↦ min (max (u x) 0) 1) (fun x ↦ min (max (u x) 0) 1) ≤
        unitIntervalH1Energy u u := by
  obtain ⟨hu1_mem, hu1_le⟩ := unitIntervalH1_posPart hu
  let u₁ : Icc (0 : ℝ) 1 → ℝ := fun x ↦ max (u x) 0
  let w : Icc (0 : ℝ) 1 → ℝ := Function.const _ 1 - u₁
  have hw_mem : w ∈ unitIntervalH1Submodule :=
    unitIntervalH1Submodule.sub_mem (unitIntervalH1_const_mem 1) hu1_mem
  have hw_eq : unitIntervalH1Energy w w = unitIntervalH1Energy u₁ u₁ := by
    obtain ⟨g₁, hg₁⟩ := hu1_mem
    have hgw : HasUnitIntervalWeakDeriv w (-g₁) := by
      refine ⟨hg₁.1.neg, fun x ↦ ?_⟩
      simp only [w, Pi.sub_apply, Function.const_apply, Pi.neg_apply, integral_neg]
      linarith [hg₁.2 x]
    rw [unitIntervalH1Energy_eq hgw hgw, unitIntervalH1Energy_eq hg₁ hg₁]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by simp)
  obtain ⟨hw1_mem, hw1_le⟩ := unitIntervalH1_posPart hw_mem
  let w₁ : Icc (0 : ℝ) 1 → ℝ := fun x ↦ max (w x) 0
  let u_bar : Icc (0 : ℝ) 1 → ℝ := Function.const _ 1 - w₁
  have hubar_eq : u_bar = fun x ↦ min (max (u x) 0) 1 := by
    ext x
    simp only [u_bar, w₁, w, u₁, Pi.sub_apply, Function.const_apply]
    rcases le_total (max (u x) 0) 1 with hle | hge
    · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
    · rw [min_eq_right hge, max_eq_right (by linarith)]; ring
  have hubar_mem : u_bar ∈ unitIntervalH1Submodule :=
    unitIntervalH1Submodule.sub_mem (unitIntervalH1_const_mem 1) hw1_mem
  have hubar_en : unitIntervalH1Energy u_bar u_bar = unitIntervalH1Energy w₁ w₁ := by
    obtain ⟨g₂, hg₂⟩ := hw1_mem
    have hgb : HasUnitIntervalWeakDeriv u_bar (-g₂) := by
      refine ⟨hg₂.1.neg, fun x ↦ ?_⟩
      simp only [u_bar, Pi.sub_apply, Function.const_apply, Pi.neg_apply, integral_neg]
      linarith [hg₂.2 x]
    rw [unitIntervalH1Energy_eq hgb hgb, unitIntervalH1Energy_eq hg₂ hg₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by simp)
  rw [← hubar_eq]
  exact ⟨hubar_mem, hubar_en.le.trans (hw1_le.trans (hw_eq.le.trans hu1_le))⟩

lemma unitIntervalH1_interp (V : Finset (Icc (0 : ℝ) 1)) (v : Icc (0 : ℝ) 1 → ℝ) :
    ∃ u ∈ unitIntervalH1Submodule, ∀ x ∈ V, u x = v x := by
  have hsep : ∀ p q : Icc (0 : ℝ) 1, p ≠ q → ∃ u ∈ unitIntervalH1Submodule, u p ≠ u q := by
    intro p q hpq
    refine ⟨Subtype.val, ⟨fun _ ↦ (1 : ℝ), memLp_const 1, fun x ↦ ?_⟩,
      fun h ↦ hpq (Subtype.ext h)⟩
    simp [x.2.1]
  exact exists_interp_of_separates_points_of_clamp unitIntervalH1_const_mem hsep
    (fun u hu ↦ (unitIntervalH1_markov hu).1) V v

lemma unitIntervalH1_finite_resistance (p q : Icc (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ unitIntervalH1Submodule,
      (u p - u q) ^ 2 ≤ C * unitIntervalH1Energy u u := by
  refine ⟨1, zero_le_one, fun u hu ↦ ?_⟩
  obtain ⟨g, hgu⟩ := hu
  rw [one_mul, unitIntervalH1Energy_eq hgu hgu]
  have hg_int : IntegrableOn g (Icc (0 : ℝ) 1) volume := integrableOn_of_memLp_unitInterval hgu.1
  have hdiff : |u p - u q| ≤ ∫ t in Icc (0 : ℝ) 1, |g t| := by
    have hpq : u p - u q = ∫ t in q.1..p.1, g t := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := q.1)
        (c := p.1)
        (intervalIntegrable_of_integrableOn_unitInterval hg_int (by norm_num) q.2)
        (intervalIntegrable_of_integrableOn_unitInterval hg_int q.2 p.2)
      have hp' : u p = u ⟨0, by norm_num⟩ + ∫ t in (0 : ℝ)..p.1, g t := by
        rw [intervalIntegral.integral_of_le p.2.1]; exact hgu.2 p
      have hq' : u q = u ⟨0, by norm_num⟩ + ∫ t in (0 : ℝ)..q.1, g t := by
        rw [intervalIntegral.integral_of_le q.2.1]; exact hgu.2 q
      linarith
    rw [hpq]
    rcases le_total q.1 p.1 with hle | hle
    · rw [intervalIntegral.integral_of_le hle]
      calc |∫ t in Ioc q.1 p.1, g t|
          ≤ ∫ t in Ioc q.1 p.1, |g t| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g
        _ ≤ ∫ t in Icc (0 : ℝ) 1, |g t| :=
            setIntegral_mono_set hg_int.norm (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Filter.Eventually.of_forall fun t ht ↦ ⟨q.2.1.trans ht.1.le, ht.2.trans p.2.2⟩)
    · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hle]
      calc |∫ t in Ioc p.1 q.1, g t|
          ≤ ∫ t in Ioc p.1 q.1, |g t| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g
        _ ≤ ∫ t in Icc (0 : ℝ) 1, |g t| :=
            setIntegral_mono_set hg_int.norm (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Filter.Eventually.of_forall fun t ht ↦ ⟨p.2.1.trans ht.1.le, ht.2.trans q.2.2⟩)
  let c : ℝ := ∫ t in Icc (0 : ℝ) 1, |g t|
  have hcs : c ^ 2 ≤ ∫ t in Icc (0 : ℝ) 1, g t * g t := by
    have hquad : 0 ≤ ∫ t in Icc (0 : ℝ) 1, (|g t| - c) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun t ↦ (|g t| - c) ^ 2) = fun t ↦ g t * g t - (2 * c) * |g t| + c ^ 2 :=
      funext fun t ↦ by rw [sub_sq, sq_abs, sq]; ring
    have hi1 : IntegrableOn (fun t ↦ g t * g t) (Icc (0 : ℝ) 1) volume :=
      hgu.1.integrable_mul hgu.1
    have hi2 : IntegrableOn (fun t ↦ (2 * c) * |g t|) (Icc (0 : ℝ) 1) volume :=
      hg_int.abs.const_mul (2 * c)
    have hi12 : IntegrableOn (fun t ↦ g t * g t - (2 * c) * |g t|) (Icc (0 : ℝ) 1) volume :=
      hi1.sub hi2
    have hi3 : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (Icc (0 : ℝ) 1) volume :=
      integrableOn_const (by simp)
    rw [hexp, integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul,
      setIntegral_const, smul_eq_mul] at hquad
    have hvol : (volume.real (Icc (0 : ℝ) 1)) = 1 := by
      simp [Measure.real, Real.volume_Icc]
    rw [hvol, one_mul] at hquad
    linarith
  have hsq_le : (u p - u q) ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs (u p - u q)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  exact hsq_le.trans hcs

private lemma hasUnitIntervalWeakDeriv_comp_dyadic {u : Icc (0 : ℝ) 1 → ℝ} {g : ℝ → ℝ}
    (hgu : HasUnitIntervalWeakDeriv u g) (i : Fin 2) :
    HasUnitIntervalWeakDeriv (u ∘ dyadicUnitIntervalIFS i)
      (fun t ↦ (1 / 2 : ℝ) * (hgu.1.aestronglyMeasurable.mk g) (t / 2 + (i : ℝ) / 2)) := by
  let gm : ℝ → ℝ := hgu.1.aestronglyMeasurable.mk g
  have hgm_ae : g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] gm :=
    hgu.1.aestronglyMeasurable.ae_eq_mk
  have hgm_meas : Measurable gm := hgu.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgm_lp : MemLp gm 2 (volume.restrict (Icc (0 : ℝ) 1)) := hgu.1.ae_eq hgm_ae
  have hgm_int : IntegrableOn gm (Icc (0 : ℝ) 1) volume :=
    integrableOn_of_memLp_unitInterval hgm_lp
  have hgm_sq : IntegrableOn (fun t ↦ gm t ^ 2) (Icc (0 : ℝ) 1) volume :=
    (memLp_two_iff_integrable_sq hgm_lp.aestronglyMeasurable).mp hgm_lp
  have hdi0 : 0 ≤ (i : ℝ) / 2 := by fin_cases i <;> norm_num
  have hdi1 : (i : ℝ) / 2 + 1 / 2 ≤ 1 := by fin_cases i <;> norm_num
  have hpull_memLp : MemLp (fun t ↦ (1 / 2 : ℝ) * gm (t / 2 + (i : ℝ) / 2)) 2
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    have haesm : AEStronglyMeasurable (fun t ↦ (1 / 2 : ℝ) * gm (t / 2 + (i : ℝ) / 2))
        (volume.restrict (Icc (0 : ℝ) 1)) :=
      (measurable_const.mul (hgm_meas.comp (by fun_prop))).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq haesm).mpr ?_
    have hsq_int : IntervalIntegrable (fun t ↦ gm (t / 2 + (i : ℝ) / 2) ^ 2) volume 0 1 := by
      have h1 : IntervalIntegrable (fun s ↦ gm s ^ 2) volume
          ((i : ℝ) / 2) ((i : ℝ) / 2 + 1 / 2) :=
        intervalIntegrable_of_integrableOn_unitInterval hgm_sq
          ⟨hdi0, by linarith⟩ ⟨by linarith, hdi1⟩
      have h2 := h1.comp_add_right ((i : ℝ) / 2)
      have h3 := h2.comp_mul_left (c := (1 / 2 : ℝ))
      have hbounds : ((i : ℝ) / 2 - (i : ℝ) / 2) / (1 / 2 : ℝ) = 0 ∧
          ((i : ℝ) / 2 + 1 / 2 - (i : ℝ) / 2) / (1 / 2 : ℝ) = 1 := by constructor <;> ring
      rw [hbounds.1, hbounds.2] at h3
      refine h3.congr fun t _ ↦ ?_
      congr 2; ring
    have hsq_on : IntegrableOn (fun t ↦ gm (t / 2 + (i : ℝ) / 2) ^ 2) (Icc (0 : ℝ) 1) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact hsq_int.1
    have hmul : (fun t ↦ ((1 / 2 : ℝ) * gm (t / 2 + (i : ℝ) / 2)) ^ 2) =
        fun t ↦ (1 / 4 : ℝ) * gm (t / 2 + (i : ℝ) / 2) ^ 2 := funext fun t ↦ by ring
    rw [hmul]
    exact hsq_on.const_mul (1 / 4)
  refine ⟨hpull_memLp, fun x ↦ ?_⟩
  have hx_sub : (0 : ℝ) / 2 + (i : ℝ) / 2 = (i : ℝ) / 2 := by ring
  have hcomp : ∫ t in Ioc (0 : ℝ) x.1, (1 / 2 : ℝ) * gm (t / 2 + (i : ℝ) / 2) =
      ∫ s in ((i : ℝ) / 2)..(x.1 / 2 + (i : ℝ) / 2), gm s := by
    rw [← intervalIntegral.integral_of_le x.2.1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div_add (f := gm) (by norm_num : (2 : ℝ) ≠ 0) ((i : ℝ) / 2),
      hx_sub, smul_eq_mul]
    ring
  rw [hcomp]
  have h0I : (i : ℝ) / 2 ∈ Icc (0 : ℝ) 1 := ⟨hdi0, by linarith⟩
  have hxI : x.1 / 2 + (i : ℝ) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := (i : ℝ) / 2) (c := x.1 / 2 + (i : ℝ) / 2)
    (intervalIntegrable_of_integrableOn_unitInterval hgm_int (by norm_num) h0I)
    (intervalIntegrable_of_integrableOn_unitInterval hgm_int h0I hxI)
  have hcongr_int (y : Icc (0 : ℝ) 1) :
      ∫ t in (0 : ℝ)..y.1, gm t = ∫ t in Ioc (0 : ℝ) y.1, g t := by
    rw [intervalIntegral.integral_of_le y.2.1]
    exact (integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset
        (show Ioc (0 : ℝ) y.1 ⊆ Icc (0 : ℝ) 1 from fun t ht ↦ ⟨ht.1.le, ht.2.trans y.2.2⟩)
        hgm_ae)).symm
  have hval0 : (dyadicUnitIntervalIFS i ⟨0, by norm_num⟩ : ℝ) = (i : ℝ) / 2 := by
    rw [dyadicUnitIntervalIFS_val]; ring
  have hvalx : (dyadicUnitIntervalIFS i x : ℝ) = x.1 / 2 + (i : ℝ) / 2 :=
    dyadicUnitIntervalIFS_val i x
  have hu_fx := hgu.2 (dyadicUnitIntervalIFS i x)
  have hu_f0 := hgu.2 (dyadicUnitIntervalIFS i ⟨0, by norm_num⟩)
  have heq1 := hcongr_int (dyadicUnitIntervalIFS i x)
  have heq0 := hcongr_int (dyadicUnitIntervalIFS i ⟨0, by norm_num⟩)
  rw [hvalx] at heq1 hu_fx
  rw [hval0] at heq0 hu_f0
  simp only [Function.comp_apply]
  linarith

lemma unitIntervalH1_comp_dyadic_mem {u : Icc (0 : ℝ) 1 → ℝ}
    (hu : u ∈ unitIntervalH1Submodule) (i : Fin 2) :
    u ∘ dyadicUnitIntervalIFS i ∈ unitIntervalH1Submodule := by
  obtain ⟨g, hgu⟩ := hu
  exact ⟨_, hasUnitIntervalWeakDeriv_comp_dyadic hgu i⟩

lemma unitIntervalH1Energy_dyadic_selfSimilar {u v : Icc (0 : ℝ) 1 → ℝ}
    (hu : u ∈ unitIntervalH1Submodule) (hv : v ∈ unitIntervalH1Submodule) :
    unitIntervalH1Energy u v =
      ∑ i : Fin 2, ((1 / 2 : ℝ))⁻¹ *
        unitIntervalH1Energy (u ∘ dyadicUnitIntervalIFS i) (v ∘ dyadicUnitIntervalIFS i) := by
  obtain ⟨gu, hgu⟩ := hu
  obtain ⟨gv, hgv⟩ := hv
  let gmu : ℝ → ℝ := hgu.1.aestronglyMeasurable.mk gu
  let gmv : ℝ → ℝ := hgv.1.aestronglyMeasurable.mk gv
  have hgmu_ae : gu =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] gmu :=
    hgu.1.aestronglyMeasurable.ae_eq_mk
  have hgmv_ae : gv =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] gmv :=
    hgv.1.aestronglyMeasurable.ae_eq_mk
  have hprod_int : IntegrableOn (fun s ↦ gmu s * gmv s) (Icc (0 : ℝ) 1) volume :=
    (hgu.1.ae_eq hgmu_ae).integrable_mul (hgv.1.ae_eq hgmv_ae)
  have hterm (i : Fin 2) :
      ((1 / 2 : ℝ))⁻¹ * unitIntervalH1Energy (u ∘ dyadicUnitIntervalIFS i)
          (v ∘ dyadicUnitIntervalIFS i) =
        ∫ s in ((i : ℝ) / 2)..(1 / 2 + (i : ℝ) / 2), gmu s * gmv s := by
    rw [unitIntervalH1Energy_eq (hasUnitIntervalWeakDeriv_comp_dyadic hgu i)
        (hasUnitIntervalWeakDeriv_comp_dyadic hgv i),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hmul : (fun t ↦ ((1 / 2 : ℝ) * gmu (t / 2 + (i : ℝ) / 2)) *
        ((1 / 2 : ℝ) * gmv (t / 2 + (i : ℝ) / 2))) =
        fun t ↦ (1 / 4 : ℝ) * (gmu (t / 2 + (i : ℝ) / 2) * gmv (t / 2 + (i : ℝ) / 2)) :=
      funext fun t ↦ by ring
    rw [hmul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div_add (f := fun s ↦ gmu s * gmv s)
        (by norm_num : (2 : ℝ) ≠ 0) ((i : ℝ) / 2),
      smul_eq_mul, zero_div, zero_add]
    ring
  rw [Fin.sum_univ_two, hterm 0, hterm 1]
  simp only [Fin.val_zero, Nat.cast_zero, zero_div, add_zero, Fin.val_one, Nat.cast_one]
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_unitInterval hprod_int (by norm_num) (by norm_num))
      (intervalIntegrable_of_integrableOn_unitInterval hprod_int (by norm_num) (by norm_num)),
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    unitIntervalH1Energy_eq hgu hgv]
  refine integral_congr_ae ?_
  filter_upwards [hgmu_ae, hgmv_ae] with t h1 h2
  rw [h1, h2]

end PaperLib.Analysis

end
