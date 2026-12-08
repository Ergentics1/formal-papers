/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.CrossedInjectivity
public import TauCeti.GroupTheory.Amenable.Abelian
public import TauCeti.GroupTheory.Amenable.Complex
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

/-!
# Injectivity of Discrete Amenable and Dyadic Crossed Products

This module completes the proof that discrete amenable unitary crossed products preserve
injectivity (`VonNeumannAlgebra.IsInjective.unitaryCrossedVNA`) and specializes it to Haagerup's
dyadic crossed product (`VonNeumannAlgebra.IsInjective.crossedVNA`).
-/

@[expose] public section

noncomputable section

open scoped BoundedContinuousFunction CStarAlgebra ComplexOrder ENNReal InnerProductSpace
  Pointwise symmDiff Topology
open Complex Filter Finset TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section AmenableCrossed

private lemma complexMean_conj {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (μ : ComplexMean G) {f g : ComplexUCB G}
    (h : ∀ u : G, (g : G →ᵇ ℂ) u = (starRingEnd ℂ) ((f : G →ᵇ ℂ) u)) :
    μ g = (starRingEnd ℂ) (μ f) := by
  have hre : ComplexUCB.re g = ComplexUCB.re f := Subtype.ext <| BoundedContinuousFunction.ext
    fun u ↦ by rw [ComplexUCB.re_apply, ComplexUCB.re_apply, h u, Complex.conj_re]
  have him : ComplexUCB.im g = -ComplexUCB.im f := Subtype.ext <| BoundedContinuousFunction.ext
    fun u ↦ by
      change (ComplexUCB.im g : G →ᵇ ℝ) u = -(ComplexUCB.im f : G →ᵇ ℝ) u
      rw [ComplexUCB.im_apply, ComplexUCB.im_apply, h u, Complex.conj_im]
  rw [μ.apply_eq_toMean_re_add_toMean_im_mul_I g, μ.apply_eq_toMean_re_add_toMean_im_mul_I f,
    hre, him, map_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg]; ring

private lemma crossedRightAct_norm_le {G K : Type*} [Group G] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) (k : G) :
    ‖crossedRightAct U hU_one hU_mul hU_star k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    rw [one_mul]
    exact le_of_eq ((crossedRightActEquiv U hU_one hU_mul hU_star k).norm_map ξ)

private lemma crossedRightAct_mul_inv {G K : Type*} [Group G] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) (k : G) :
    crossedRightAct U hU_one hU_mul hU_star k *
      crossedRightAct U hU_one hU_mul hU_star k⁻¹ = 1 := by
  rw [← crossedRightAct_mul, mul_inv_cancel, crossedRightAct_one]

private lemma crossedRightAct_inv_mul {G K : Type*} [Group G] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) (k : G) :
    crossedRightAct U hU_one hU_mul hU_star k⁻¹ *
      crossedRightAct U hU_one hU_mul hU_star k = 1 := by
  rw [← crossedRightAct_mul, inv_mul_cancel, crossedRightAct_one]

private lemma finsetTrunc_norm_sq {G K : Type*} [DecidableEq G] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (E : Finset G) (ζ : CrossedSpace G K) :
    ‖∑ a ∈ E, crossedIncl a (ζ a)‖ ^ 2 = ∑ a ∈ E, ‖ζ a‖ ^ 2 := by
  have h1 := norm_sq_crossedSpace (∑ a ∈ E, crossedIncl a (ζ a))
  have hcoeff (g : G) : (∑ a ∈ E, crossedIncl a (ζ a)) g = if g ∈ E then ζ g else 0 := by
    rw [lp.coeFn_sum, Finset.sum_apply]
    by_cases hg : g ∈ E
    · rw [Finset.sum_eq_single g]
      · simp [hg]
      · intro a _ ha; simp [ha]
      · intro hng; exact (hng hg).elim
    · rw [Finset.sum_eq_zero]
      · simp [hg]
      · intro a ha; have hne : g ≠ a := fun h ↦ hg (h ▸ ha); simp [hne]
  have hfin : ∀ g : G, g ∉ E →
      ‖(∑ a ∈ E, crossedIncl a (ζ a)) g‖ ^ 2 = 0 := fun g hg ↦ by
    rw [hcoeff g]; simp [hg]
  rw [← h1.tsum_eq, tsum_eq_sum hfin]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  rw [hcoeff g]; simp [hg]

private lemma finsetTrunc_norm_le {G K : Type*} [DecidableEq G] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (E : Finset G) (ζ : CrossedSpace G K) :
    ‖∑ a ∈ E, crossedIncl a (ζ a)‖ ≤ ‖ζ‖ := by
  have hsq : ‖∑ a ∈ E, crossedIncl a (ζ a)‖ ^ 2 ≤ ‖ζ‖ ^ 2 := by
    rw [finsetTrunc_norm_sq]
    exact ((norm_sq_crossedSpace ζ).summable.sum_le_tsum E
      (fun _ _ ↦ sq_nonneg _)).trans_eq (norm_sq_crossedSpace ζ).tsum_eq
  nlinarith [norm_nonneg (∑ a ∈ E, crossedIncl a (ζ a)), norm_nonneg ζ]

private lemma tendsto_finsetTrunc {G K : Type*} [DecidableEq G] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (ζ : CrossedSpace G K) :
    Tendsto (fun E : Finset G ↦ ∑ a ∈ E, crossedIncl a (ζ a)) atTop (𝓝 ζ) :=
  lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ζ

private noncomputable def crossedShiftD {G K : Type*} [Group G] [DecidableEq G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (S : CrossedSpace G K →L[ℂ] CrossedSpace G K) (h : G) :
    CrossedSpace G K →L[ℂ] CrossedSpace G K :=
  unitaryCrossedRep U hU_one hU_mul hU_star (U h * crossedEntry S h 1 * U h⁻¹) *
    crossedLeftShift h

private noncomputable def crossedAvgF {G K : Type*} [Group G] [DecidableEq G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (S : CrossedSpace G K →L[ℂ] CrossedSpace G K) (F : Finset G) :
    CrossedSpace G K →L[ℂ] CrossedSpace G K :=
  ((#F : ℂ)⁻¹) • ∑ h ∈ F * F⁻¹, (#(F ∩ (h • F)) : ℂ) •
    crossedShiftD U hU_one hU_mul hU_star S h

private lemma crossedShiftD_mem {G K : Type*} [Group G] [DecidableEq G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (M : VonNeumannAlgebra K)
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (hU_M : ∀ (g : G) (x : K →L[ℂ] K), x ∈ M → U g * x * U g⁻¹ ∈ M)
    {S : CrossedSpace G K →L[ℂ] CrossedSpace G K} (hS_block : S ∈ crossedBlockVNA M) (h : G) :
    crossedShiftD U hU_one hU_mul hU_star S h ∈ unitaryCrossedVNA M U hU_one hU_mul hU_star :=
  mul_mem
    (unitaryCrossedRep_mem_unitaryCrossedVNA M U hU_one hU_mul hU_star
      (hU_M h _ (mem_crossedBlockVNA_iff.mp hS_block h 1)))
    (crossedLeftShift_mem_unitaryCrossedVNA M U hU_one hU_mul hU_star h)

private lemma crossedAvgF_mem {G K : Type*} [Group G] [DecidableEq G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (M : VonNeumannAlgebra K)
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (hU_M : ∀ (g : G) (x : K →L[ℂ] K), x ∈ M → U g * x * U g⁻¹ ∈ M)
    {S : CrossedSpace G K →L[ℂ] CrossedSpace G K} (hS_block : S ∈ crossedBlockVNA M)
    (F : Finset G) :
    crossedAvgF U hU_one hU_mul hU_star S F ∈ unitaryCrossedVNA M U hU_one hU_mul hU_star :=
  (unitaryCrossedVNA M U hU_one hU_mul hU_star).smul_mem
    (sum_mem fun h _ ↦ (unitaryCrossedVNA M U hU_one hU_mul hU_star).smul_mem
      (crossedShiftD_mem M U hU_one hU_mul hU_star hU_M hS_block h) _) _

private lemma crossedShiftD_entry {G K : Type*} [Group G] [DecidableEq G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    {S : CrossedSpace G K →L[ℂ] CrossedSpace G K}
    (hS_comm : ∀ k : G,
      crossedRightAct U hU_one hU_mul hU_star k * S =
        S * crossedRightAct U hU_one hU_mul hU_star k)
    (h a b : G) :
    crossedEntry (crossedShiftD U hU_one hU_mul hU_star S h) a b =
      if a = h * b then crossedEntry S a b else 0 := by
  have hS_conj (k : G) :
      crossedRightAct U hU_one hU_mul hU_star k * S *
        crossedRightAct U hU_one hU_mul hU_star k⁻¹ = S := by
    rw [hS_comm k, mul_assoc, crossedRightAct_mul_inv, mul_one]
  dsimp only [crossedShiftD]
  rw [crossedEntry_unitaryCrossedRep_mul_leftShift]
  split_ifs with hab
  · subst hab
    have h1 : U (h * b)⁻¹ * U h = U b⁻¹ := by
      rw [← hU_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    have h2 : U h⁻¹ * U (h * b) = U b := by
      rw [← hU_mul, ← mul_assoc, inv_mul_cancel, one_mul]
    have hS_ab : crossedEntry S (h * b) b = U b⁻¹ * crossedEntry S h 1 * U b := by
      have hc := crossedEntry_conj_crossedRightAct U hU_one hU_mul hU_star b⁻¹ S (h * b) b
      rw [hS_conj b⁻¹] at hc
      simpa [inv_inv, mul_assoc] using hc
    rw [hS_ab]
    calc U (h * b)⁻¹ * (U h * crossedEntry S h 1 * U h⁻¹) * U (h * b)
        = (U (h * b)⁻¹ * U h) * crossedEntry S h 1 * (U h⁻¹ * U (h * b)) := by
          simp only [mul_assoc]
      _ = U b⁻¹ * crossedEntry S h 1 * U b := by rw [h1, h2]
  · rfl

private lemma crossedAvgF_incl {G K : Type*} [Group G] [DecidableEq G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    {S : CrossedSpace G K →L[ℂ] CrossedSpace G K}
    (hS_comm : ∀ k : G,
      crossedRightAct U hU_one hU_mul hU_star k * S =
        S * crossedRightAct U hU_one hU_mul hU_star k)
    (F : Finset G) (a b : G) (u v : K) :
    ⟪crossedIncl a u, crossedAvgF U hU_one hU_mul hU_star S F (crossedIncl b v)⟫_ℂ =
      ((#(F ∩ ((a * b⁻¹) • F)) : ℂ) / (#F : ℂ)) *
        ⟪crossedIncl a u, S (crossedIncl b v)⟫_ℂ := by
  have hD_ip (h : G) :
      ⟪crossedIncl a u, crossedShiftD U hU_one hU_mul hU_star S h (crossedIncl b v)⟫_ℂ =
        if a = h * b then ⟪crossedIncl a u, S (crossedIncl b v)⟫_ℂ else 0 := by
    have hid1 :
        ⟪crossedIncl a u, crossedShiftD U hU_one hU_mul hU_star S h (crossedIncl b v)⟫_ℂ =
          ⟪u, crossedEntry (crossedShiftD U hU_one hU_mul hU_star S h) a b v⟫_ℂ := by
      rw [inner_crossedIncl_left]; rfl
    have hid2 : ⟪crossedIncl a u, S (crossedIncl b v)⟫_ℂ =
        ⟪u, crossedEntry S a b v⟫_ℂ := by
      rw [inner_crossedIncl_left]; rfl
    rw [hid1, hid2, crossedShiftD_entry U hU_one hU_mul hU_star hS_comm]
    split_ifs <;> simp
  dsimp only [crossedAvgF]
  simp only [smul_apply, sum_apply, inner_smul_right, inner_sum, hD_ip]
  by_cases hne : (F ∩ ((a * b⁻¹) • F)).Nonempty
  · obtain ⟨w, hw⟩ := hne
    rw [Finset.mem_inter, Finset.mem_smul_finset] at hw
    rcases hw with ⟨hwF, y, hyF, hyw⟩
    have hyF_inv : y⁻¹ ∈ F⁻¹ := Finset.mem_inv'.mpr (by simpa using hyF)
    have hab_mem : a * b⁻¹ ∈ F * F⁻¹ := Finset.mem_mul.mpr ⟨w, hwF, y⁻¹,
      hyF_inv, by rw [← hyw, smul_eq_mul, mul_inv_cancel_right]⟩
    rw [Finset.sum_eq_single (a * b⁻¹)]
    · simp [div_eq_mul_inv]; ring
    · intro h _ hh; have hna : a ≠ h * b := fun heq ↦ hh (eq_mul_inv_of_mul_eq heq.symm)
      simp [hna]
    · intro hnm; exact (hnm hab_mem).elim
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_div,
      zero_mul, mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    by_cases hab : a = h * b
    · have h_eq : h = a * b⁻¹ := eq_mul_inv_of_mul_eq hab.symm
      subst h_eq
      simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    · simp [hab]

private lemma crossedAvgF_norm_le {G K : Type*} [Group G] [DecidableEq G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    {S : CrossedSpace G K →L[ℂ] CrossedSpace G K}
    (hS_comm : ∀ k : G,
      crossedRightAct U hU_one hU_mul hU_star k * S =
        S * crossedRightAct U hU_one hU_mul hU_star k)
    (F : Finset G) (hF : F.Nonempty) :
    ‖crossedAvgF U hU_one hU_mul hU_star S F‖ ≤ ‖S‖ := by
  classical
  have hF_pos : (0 : ℝ) < #F := Nat.cast_pos.mpr hF.card_pos
  have hfin_bound (E : Finset G) (η ξ : CrossedSpace G K) :
      let η' := ∑ a ∈ E, crossedIncl a (η a)
      let ξ' := ∑ b ∈ E, crossedIncl b (ξ b)
      ‖⟪η', crossedAvgF U hU_one hU_mul hU_star S F ξ'⟫_ℂ‖ ≤
        ‖S‖ * ‖η'‖ * ‖ξ'‖ := by
    intro η' ξ'
    let Z : Finset G := E⁻¹ * F
    let P (z : G) : CrossedSpace G K →L[ℂ] CrossedSpace G K :=
      crossedDiag (fun g ↦ if g * z ∈ F then 1 else 0) 1 zero_le_one
        (fun g ↦ by
          split_ifs
          · exact ContinuousLinearMap.norm_id_le
          · rw [norm_zero]; exact zero_le_one)
    have hP_incl (z a : G) (v : K) :
        P z (crossedIncl a v) = if a * z ∈ F then crossedIncl a v else 0 := by
      ext g
      simp only [P, crossedDiag_apply, crossedIncl_apply, lp.single_apply, Pi.single_apply]
      by_cases hga : g = a
      · subst hga; by_cases haz : g * z ∈ F <;> simp [haz]
      · by_cases haz : a * z ∈ F <;> simp [haz, hga]
    have hP_sum (z : G) (ζ : CrossedSpace G K) :
        P z (∑ a ∈ E, crossedIncl a (ζ a)) =
          ∑ a ∈ E, if a * z ∈ F then crossedIncl a (ζ a) else 0 := by
      simp_rw [map_sum, hP_incl]
    have hcount_ab (a b : G) (ha : a ∈ E) :
        (Z.filter fun z ↦ a * z ∈ F ∧ b * z ∈ F).card =
          (F ∩ ((a * b⁻¹) • F)).card := by
      refine Finset.card_bij (fun z _ ↦ a * z) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_smul_finset] at hz ⊢
        exact ⟨hz.2.1, b * z, hz.2.2, by rw [smul_eq_mul, mul_assoc, inv_mul_cancel_left]⟩
      · intro z₁ _ z₂ _ h; exact mul_left_cancel h
      · intro w hw
        simp only [Finset.mem_inter, Finset.mem_smul_finset, Finset.mem_filter] at hw ⊢
        rcases hw with ⟨hwF, y, hyF, hyw⟩
        have ha_inv : a⁻¹ ∈ E⁻¹ := Finset.mem_inv'.mpr (by simpa using ha)
        refine ⟨a⁻¹ * w, ⟨Finset.mem_mul.mpr ⟨a⁻¹, ha_inv, w, hwF, rfl⟩,
          by simp [hwF], ?_⟩, mul_inv_cancel_left a w⟩
        have hb : b * (a⁻¹ * w) = y := by rw [← hyw, smul_eq_mul]; group
        rwa [hb]
    have hcount_a (a : G) (ha : a ∈ E) :
        (Z.filter fun z ↦ a * z ∈ F).card = F.card := by
      refine Finset.card_bij (fun z _ ↦ a * z) ?_ ?_ ?_
      · intro z hz; exact (Finset.mem_filter.mp hz).2
      · intro z₁ _ z₂ _ h; exact mul_left_cancel h
      · intro w hw
        have ha_inv : a⁻¹ ∈ E⁻¹ := Finset.mem_inv'.mpr (by simpa using ha)
        exact ⟨a⁻¹ * w, Finset.mem_filter.mpr ⟨Finset.mem_mul.mpr
          ⟨a⁻¹, ha_inv, w, hw, rfl⟩, by simp [hw]⟩, mul_inv_cancel_left a w⟩
    have hrep :
        ⟪η', crossedAvgF U hU_one hU_mul hU_star S F ξ'⟫_ℂ =
          (#F : ℂ)⁻¹ * ∑ z ∈ Z, ⟪P z η', S (P z ξ')⟫_ℂ := by
      have hLHS : ⟪η', crossedAvgF U hU_one hU_mul hU_star S F ξ'⟫_ℂ = (#F : ℂ)⁻¹ *
          ∑ a ∈ E, ∑ b ∈ E, (#(F ∩ ((a * b⁻¹) • F)) : ℂ) *
            ⟪crossedIncl a (η a), S (crossedIncl b (ξ b))⟫_ℂ := by
        dsimp only [η', ξ']
        simp_rw [sum_inner, map_sum, inner_sum,
          crossedAvgF_incl U hU_one hU_mul hU_star hS_comm, div_eq_mul_inv]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      have hRHS : ∑ z ∈ Z, ⟪P z η', S (P z ξ')⟫_ℂ =
          ∑ a ∈ E, ∑ b ∈ E, (#(F ∩ ((a * b⁻¹) • F)) : ℂ) *
            ⟪crossedIncl a (η a), S (crossedIncl b (ξ b))⟫_ℂ := by
        have hterm (z : G) : ⟪P z η', S (P z ξ')⟫_ℂ =
            ∑ a ∈ E, ∑ b ∈ E, if a * z ∈ F ∧ b * z ∈ F then
              ⟪crossedIncl a (η a), S (crossedIncl b (ξ b))⟫_ℂ else 0 := by
          rw [show η' = ∑ a ∈ E, crossedIncl a (η a) from rfl,
            show ξ' = ∑ b ∈ E, crossedIncl b (ξ b) from rfl, hP_sum, hP_sum, sum_inner]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_sum, inner_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases ha : a * z ∈ F <;> by_cases hb : b * z ∈ F <;> simp [ha, hb]
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount_ab a b ha]
      rw [hLHS, hRHS]
    have hnorm_sum (ζ : CrossedSpace G K) :
        ∑ z ∈ Z, ‖P z (∑ a ∈ E, crossedIncl a (ζ a))‖ ^ 2 =
          (#F : ℝ) * ‖∑ a ∈ E, crossedIncl a (ζ a)‖ ^ 2 := by
      have hE_eq (z : G) :
          ‖P z (∑ a ∈ E, crossedIncl a (ζ a))‖ ^ 2 =
            ∑ a ∈ E, if a * z ∈ F then ‖ζ a‖ ^ 2 else 0 := by
        have h1 := norm_sq_crossedSpace (P z (∑ a ∈ E, crossedIncl a (ζ a)))
        have hcoeff (g : G) :
            (P z (∑ a ∈ E, crossedIncl a (ζ a))) g =
              if g ∈ E ∧ g * z ∈ F then ζ g else 0 := by
          rw [hP_sum, lp.coeFn_sum, Finset.sum_apply]
          by_cases hg : g ∈ E
          · rw [Finset.sum_eq_single g]
            · by_cases hgz : g * z ∈ F <;> simp [hg, hgz]
            · intro a _ ha; by_cases haz : a * z ∈ F <;> simp [haz, ha]
            · intro hng; exact (hng hg).elim
          · rw [Finset.sum_eq_zero]
            · simp [hg]
            · intro a ha; have hne : g ≠ a := fun h ↦ hg (h ▸ ha)
              by_cases haz : a * z ∈ F <;> simp [haz, hne]
        have hfin : ∀ g : G, g ∉ E →
            ‖(P z (∑ a ∈ E, crossedIncl a (ζ a))) g‖ ^ 2 = 0 :=
          fun g hg ↦ by
            rw [hcoeff g]; simp [hg]
        rw [← h1.tsum_eq, tsum_eq_sum hfin]
        refine Finset.sum_congr rfl fun g hg ↦ ?_
        by_cases hgz : g * z ∈ F
        · rw [hcoeff g]; simp [hg, hgz]
        · rw [hcoeff g]; simp [hgz]
      simp_rw [hE_eq]
      rw [Finset.sum_comm, finsetTrunc_norm_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount_a a ha, mul_comm]
    have hcs : (∑ z ∈ Z, ‖P z η'‖ * ‖P z ξ'‖) ^ 2 ≤
        (∑ z ∈ Z, ‖P z η'‖ ^ 2) * (∑ z ∈ Z, ‖P z ξ'‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Z (fun z ↦ ‖P z η'‖) (fun z ↦ ‖P z ξ'‖)
    have hcs' :
        ∑ z ∈ Z, ‖P z η'‖ * ‖P z ξ'‖ ≤ (#F : ℝ) * (‖η'‖ * ‖ξ'‖) := by
      have hr := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        hnorm_sum η, hnorm_sum ξ] at hr
      have hsq : ((#F : ℝ) * ‖η'‖ ^ 2) * ((#F : ℝ) * ‖ξ'‖ ^ 2) =
          ((#F : ℝ) * (‖η'‖ * ‖ξ'‖)) ^ 2 := by ring
      rwa [hsq, Real.sqrt_sq
        (mul_nonneg hF_pos.le (mul_nonneg (norm_nonneg _) (norm_nonneg _)))] at hr
    rw [hrep, norm_mul, norm_inv, Complex.norm_natCast]
    calc ((#F : ℝ)⁻¹) * ‖∑ z ∈ Z, ⟪P z η', S (P z ξ')⟫_ℂ‖
        ≤ (#F : ℝ)⁻¹ * ∑ z ∈ Z, ‖⟪P z η', S (P z ξ')⟫_ℂ‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (#F : ℝ)⁻¹ * ∑ z ∈ Z, ‖S‖ * (‖P z η'‖ * ‖P z ξ'‖) := by
          gcongr with z _
          calc ‖⟪P z η', S (P z ξ')⟫_ℂ‖
              ≤ ‖P z η'‖ * ‖S (P z ξ')‖ := norm_inner_le_norm _ _
            _ ≤ ‖P z η'‖ * (‖S‖ * ‖P z ξ'‖) := by gcongr; exact S.le_opNorm _
            _ = ‖S‖ * (‖P z η'‖ * ‖P z ξ'‖) := by ring
      _ = (#F : ℝ)⁻¹ * (‖S‖ * ∑ z ∈ Z, ‖P z η'‖ * ‖P z ξ'‖) := by
          rw [← Finset.mul_sum]
      _ ≤ (#F : ℝ)⁻¹ * (‖S‖ * ((#F : ℝ) * (‖η'‖ * ‖ξ'‖))) := by gcongr
      _ = ‖S‖ * ‖η'‖ * ‖ξ'‖ := by field_simp [hF_pos.ne']
  have hip_bound (η ξ : CrossedSpace G K) :
      ‖⟪η, crossedAvgF U hU_one hU_mul hU_star S F ξ⟫_ℂ‖ ≤
        ‖S‖ * ‖η‖ * ‖ξ‖ := by
    have h1 : Tendsto (fun E : Finset G ↦ ‖⟪∑ a ∈ E, crossedIncl a (η a),
        crossedAvgF U hU_one hU_mul hU_star S F (∑ b ∈ E, crossedIncl b (ξ b))⟫_ℂ‖)
        atTop (𝓝 ‖⟪η, crossedAvgF U hU_one hU_mul hU_star S F ξ⟫_ℂ‖) :=
      ((tendsto_finsetTrunc η).inner
        ((crossedAvgF U hU_one hU_mul hU_star S F).continuous.tendsto _ |>.comp
          (tendsto_finsetTrunc ξ))).norm
    have h2 : Tendsto (fun E : Finset G ↦ ‖S‖ * ‖∑ a ∈ E, crossedIncl a (η a)‖ *
        ‖∑ b ∈ E, crossedIncl b (ξ b)‖) atTop (𝓝 (‖S‖ * ‖η‖ * ‖ξ‖)) :=
      ((tendsto_const_nhds.mul (tendsto_finsetTrunc η).norm).mul
        (tendsto_finsetTrunc ξ).norm)
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun E ↦ hfin_bound E η ξ)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun ξ ↦ ?_
  have hsq := hip_bound (crossedAvgF U hU_one hU_mul hU_star S F ξ) ξ
  have hself : ‖⟪crossedAvgF U hU_one hU_mul hU_star S F ξ,
      crossedAvgF U hU_one hU_mul hU_star S F ξ⟫_ℂ‖ =
      ‖crossedAvgF U hU_one hU_mul hU_star S F ξ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow]; simp
  rw [hself] at hsq
  by_cases h0 : ‖crossedAvgF U hU_one hU_mul hU_star S F ξ‖ = 0
  · rw [h0]; exact mul_nonneg (norm_nonneg S) (norm_nonneg ξ)
  · have hpos : 0 < ‖crossedAvgF U hU_one hU_mul hU_star S F ξ‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

private lemma mem_unitaryCrossedVNA_of_mem_crossedBlockVNA_of_comm_crossedRightAct
    {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]
    [TauCeti.Amenable G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : VonNeumannAlgebra K)
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (hU_M : ∀ (g : G) (x : K →L[ℂ] K), x ∈ M → U g * x * U g⁻¹ ∈ M)
    {S : CrossedSpace G K →L[ℂ] CrossedSpace G K}
    (hS_block : S ∈ crossedBlockVNA M)
    (hS_comm : ∀ k : G,
      crossedRightAct U hU_one hU_mul hU_star k * S =
        S * crossedRightAct U hU_one hU_mul hU_star k) :
    S ∈ unitaryCrossedVNA M U hU_one hU_mul hU_star := by
  classical
  let A (F : Finset G) : CrossedSpace G K →L[ℂ] CrossedSpace G K :=
    crossedAvgF U hU_one hU_mul hU_star S F
  have hA_mem (F : Finset G) : A F ∈ unitaryCrossedVNA M U hU_one hU_mul hU_star :=
    crossedAvgF_mem M U hU_one hU_mul hU_star hU_M hS_block F
  have hA_incl (F : Finset G) (a b : G) (u v : K) :
      ⟪crossedIncl a u, A F (crossedIncl b v)⟫_ℂ =
        ((#(F ∩ ((a * b⁻¹) • F)) : ℂ) / (#F : ℂ)) *
          ⟪crossedIncl a u, S (crossedIncl b v)⟫_ℂ :=
    crossedAvgF_incl U hU_one hU_mul hU_star hS_comm F a b u v
  have hA_norm (F : Finset G) (hF : F.Nonempty) : ‖A F‖ ≤ ‖S‖ :=
    crossedAvgF_norm_le U hU_one hU_mul hU_star hS_comm F hF
  rw [← (unitaryCrossedVNA M U hU_one hU_mul hU_star).commutant_commutant, mem_commutant_iff]
  intro T' hT'
  ext1 ξ
  apply ext_inner_left ℂ
  intro η
  change ⟪η, T' (S ξ)⟫_ℂ = ⟪η, S (T' ξ)⟫_ℂ
  symm
  rw [← dist_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
  rw [zero_add]
  let C : ℝ := (‖S‖ + 1) * (‖T' ξ‖ + ‖T'.adjoint η‖ + ‖η‖ + ‖ξ‖ + 1)
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := ε / (12 * C)
  have hδ_pos : 0 < δ := by positivity
  let trunc (E : Finset G) (ζ : CrossedSpace G K) : CrossedSpace G K :=
    ∑ a ∈ E, crossedIncl a (ζ a)
  have hEv1 := Metric.tendsto_nhds.mp (tendsto_finsetTrunc η) δ hδ_pos
  have hEv2 := Metric.tendsto_nhds.mp (tendsto_finsetTrunc ξ) δ hδ_pos
  have hEv3 := Metric.tendsto_nhds.mp (tendsto_finsetTrunc (T' ξ)) δ hδ_pos
  have hEv4 := Metric.tendsto_nhds.mp (tendsto_finsetTrunc (T'.adjoint η)) δ hδ_pos
  have hEv : ∀ᶠ E : Finset G in atTop,
      ‖η - trunc E η‖ < δ ∧ ‖ξ - trunc E ξ‖ < δ ∧
      ‖T' ξ - trunc E (T' ξ)‖ < δ ∧
      ‖T'.adjoint η - trunc E (T'.adjoint η)‖ < δ := by
    filter_upwards [hEv1, hEv2, hEv3, hEv4] with E h1 h2 h3 h4
    simp only [dist_comm, dist_eq_norm] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨E, hη_d, hξ_d, hζ_d, hω_d⟩ := hEv.exists
  let η₀ := trunc E η; let ξ₀ := trunc E ξ
  let ζ₀ := trunc E (T' ξ); let ω₀ := trunc E (T'.adjoint η)
  have herr (B : CrossedSpace G K →L[ℂ] CrossedSpace G K) (hB : ‖B‖ ≤ ‖S‖)
      (a a₀ b b₀ : CrossedSpace G K) (ha : ‖a - a₀‖ < δ) (hb : ‖b - b₀‖ < δ)
      (ha₀ : ‖a₀‖ ≤ ‖a‖) (hbound : ‖a‖ + ‖b‖ ≤ C / (‖S‖ + 1)) :
      ‖⟪a, B b⟫_ℂ - ⟪a₀, B b₀⟫_ℂ‖ ≤ C * δ := by
    have heq :
        ⟪a, B b⟫_ℂ - ⟪a₀, B b₀⟫_ℂ =
          ⟪a - a₀, B b⟫_ℂ + ⟪a₀, B (b - b₀)⟫_ℂ := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    rw [heq]
    calc ‖⟪a - a₀, B b⟫_ℂ + ⟪a₀, B (b - b₀)⟫_ℂ‖
        ≤ ‖⟪a - a₀, B b⟫_ℂ‖ + ‖⟪a₀, B (b - b₀)⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖a - a₀‖ * ‖B b‖ + ‖a₀‖ * ‖B (b - b₀)‖ := by
          gcongr <;> exact norm_inner_le_norm _ _
      _ ≤ δ * (‖S‖ * ‖b‖) + ‖a‖ * (‖S‖ * δ) := by
          gcongr
          · exact (B.le_opNorm b).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg b))
          · exact (B.le_opNorm (b - b₀)).trans
              (mul_le_mul hB hb.le (norm_nonneg (b - b₀)) (norm_nonneg S))
      _ = ‖S‖ * (‖a‖ + ‖b‖) * δ := by ring
      _ ≤ (‖S‖ + 1) * (C / (‖S‖ + 1)) * δ := by gcongr; linarith
      _ = C * δ := by field_simp [show (‖S‖ + 1 : ℝ) ≠ 0 by positivity]
  let M₁ : ℝ := 1 + ∑ a ∈ E, ∑ b ∈ E,
    (‖⟪crossedIncl a (η a), S (crossedIncl b ((T' ξ) b))⟫_ℂ‖ +
     ‖⟪crossedIncl a ((T'.adjoint η) a), S (crossedIncl b (ξ b))⟫_ℂ‖)
  have hM₁_pos : 0 < M₁ := by positivity
  let δ' : ℝ := ε / (3 * M₁)
  have hδ'_pos : 0 < δ' := by positivity
  obtain ⟨F, hF, hF_foelner⟩ :=
    (TauCeti.amenable_iff_exists_finset (G := G)).mp inferInstance (E * E⁻¹) δ' hδ'_pos
  have hF_ratio (a b : G) (ha : a ∈ E) (hb : b ∈ E) :
      ‖((#(F ∩ ((a * b⁻¹) • F)) : ℂ) / (#F : ℂ) - 1)‖ ≤ δ' := by
    have hb_inv : b⁻¹ ∈ E⁻¹ := Finset.mem_inv'.mpr (by simpa using hb)
    have hmem : a * b⁻¹ ∈ E * E⁻¹ := Finset.mem_mul.mpr ⟨a, ha, b⁻¹, hb_inv, rfl⟩
    have hF_pos : (0 : ℝ) < #F := Nat.cast_pos.mpr hF.card_pos
    have hcardR :
        (#(F ∩ ((a * b⁻¹) • F)) : ℝ) = (#F : ℝ) - #(F \ ((a * b⁻¹) • F)) := by
      have := congrArg (Nat.cast (R := ℝ))
        (Finset.card_inter_add_card_sdiff F ((a * b⁻¹) • F))
      push_cast at this; linarith
    have hsub : ((#(F ∩ ((a * b⁻¹) • F)) : ℂ) / (#F : ℂ) - 1) =
        (((-(#(F \ ((a * b⁻¹) • F)) : ℝ) / (#F : ℝ)) : ℝ) : ℂ) := by
      rw [show (#(F ∩ ((a * b⁻¹) • F)) : ℂ) =
            ((#(F ∩ ((a * b⁻¹) • F)) : ℝ) : ℂ) by simp,
        show (#F : ℂ) = ((#F : ℝ) : ℂ) by simp, hcardR]
      push_cast; field_simp [hF_pos.ne']; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hF_pos]
    have hsdiff : #(F \ ((a * b⁻¹) • F)) ≤ #(((a * b⁻¹) • F) ∆ F) :=
      Finset.card_le_card fun x hx ↦ Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hx))
    have hlt := hF_foelner (a * b⁻¹) hmem
    have hle : (#(F \ ((a * b⁻¹) • F)) : ℝ) ≤ #(((a * b⁻¹) • F) ∆ F) := by
      exact_mod_cast hsdiff
    exact (div_le_iff₀ hF_pos).mpr (hle.trans hlt.le)
  have hdiff_E (α β : CrossedSpace G K)
      (hsum_le : ∑ a ∈ E, ∑ b ∈ E,
        ‖⟪crossedIncl a (α a), S (crossedIncl b (β b))⟫_ℂ‖ ≤ M₁) :
      ‖⟪trunc E α, A F (trunc E β)⟫_ℂ -
        ⟪trunc E α, S (trunc E β)⟫_ℂ‖ ≤ ε / 3 := by
    dsimp only [trunc]
    simp_rw [sum_inner, map_sum, inner_sum, hA_incl]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ a ∈ E, (∑ b ∈ E, ((#(F ∩ ((a * b⁻¹) • F)) : ℂ) / (#F : ℂ)) *
            ⟪crossedIncl a (α a), S (crossedIncl b (β b))⟫_ℂ -
          ∑ b ∈ E, ⟪crossedIncl a (α a), S (crossedIncl b (β b))⟫_ℂ)‖
        ≤ ∑ a ∈ E, ‖∑ b ∈ E, (((#(F ∩ ((a * b⁻¹) • F)) : ℂ) / (#F : ℂ) - 1) *
            ⟪crossedIncl a (α a), S (crossedIncl b (β b))⟫_ℂ)‖ := by
          refine norm_sum_le_of_le _ fun a _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine le_of_eq (congrArg norm (Finset.sum_congr rfl fun b _ ↦ by ring))
      _ ≤ ∑ a ∈ E, ∑ b ∈ E,
            ‖((#(F ∩ ((a * b⁻¹) • F)) : ℂ) / (#F : ℂ) - 1)‖ *
              ‖⟪crossedIncl a (α a), S (crossedIncl b (β b))⟫_ℂ‖ := by
          gcongr with a _
          refine (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun b _ ↦ (norm_mul _ _).le)
      _ ≤ ∑ a ∈ E, ∑ b ∈ E,
            δ' * ‖⟪crossedIncl a (α a), S (crossedIncl b (β b))⟫_ℂ‖ := by
          gcongr with a ha b hb
          exact hF_ratio a b ha hb
      _ = δ' * ∑ a ∈ E, ∑ b ∈ E,
            ‖⟪crossedIncl a (α a), S (crossedIncl b (β b))⟫_ℂ‖ := by
          simp_rw [← Finset.mul_sum]
      _ ≤ δ' * M₁ := by gcongr
      _ = ε / 3 := by dsimp only [δ']; field_simp [hM₁_pos.ne']
  have h1 : ‖⟪η₀, A F ζ₀⟫_ℂ - ⟪η₀, S ζ₀⟫_ℂ‖ ≤ ε / 3 :=
    hdiff_E η (T' ξ) (by
      have hle : ∑ a ∈ E, ∑ b ∈ E,
          ‖⟪crossedIncl a (η a), S (crossedIncl b ((T' ξ) b))⟫_ℂ‖ ≤
          ∑ a ∈ E, ∑ b ∈ E,
            (‖⟪crossedIncl a (η a), S (crossedIncl b ((T' ξ) b))⟫_ℂ‖ +
              ‖⟪crossedIncl a ((T'.adjoint η) a),
                S (crossedIncl b (ξ b))⟫_ℂ‖) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          le_add_of_nonneg_right (norm_nonneg _)
      dsimp only [M₁]; linarith)
  have h2 : ‖⟪ω₀, A F ξ₀⟫_ℂ - ⟪ω₀, S ξ₀⟫_ℂ‖ ≤ ε / 3 :=
    hdiff_E (T'.adjoint η) ξ (by
      have hle : ∑ a ∈ E, ∑ b ∈ E,
          ‖⟪crossedIncl a ((T'.adjoint η) a), S (crossedIncl b (ξ b))⟫_ℂ‖ ≤
          ∑ a ∈ E, ∑ b ∈ E,
            (‖⟪crossedIncl a (η a), S (crossedIncl b ((T' ξ) b))⟫_ℂ‖ +
              ‖⟪crossedIncl a ((T'.adjoint η) a),
                S (crossedIncl b (ξ b))⟫_ℂ‖) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          le_add_of_nonneg_left (norm_nonneg _)
      dsimp only [M₁]; linarith)
  have hcomm_AF : ⟪η, A F (T' ξ)⟫_ℂ = ⟪T'.adjoint η, A F ξ⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hc := (mem_commutant_iff.mp hT' (A F) (hA_mem F)).symm
    change ⟪η, (A F * T') ξ⟫_ℂ = ⟪η, (T' * A F) ξ⟫_ℂ
    rw [hc]
  have hadj_S : ⟪T'.adjoint η, S ξ⟫_ℂ = ⟪η, T' (S ξ)⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
  have he1 := herr S le_rfl η η₀ (T' ξ) ζ₀ hη_d hζ_d (finsetTrunc_norm_le E η) (by
    dsimp only [C]; rw [mul_div_cancel_left₀ _ (by positivity)]
    linarith [norm_nonneg (T'.adjoint η), norm_nonneg ξ])
  have he2 := herr (A F) (hA_norm F hF) η η₀ (T' ξ) ζ₀ hη_d hζ_d
    (finsetTrunc_norm_le E η) (by
      dsimp only [C]; rw [mul_div_cancel_left₀ _ (by positivity)]
      linarith [norm_nonneg (T'.adjoint η), norm_nonneg ξ])
  have he3 := herr S le_rfl (T'.adjoint η) ω₀ ξ ξ₀ hω_d hξ_d
    (finsetTrunc_norm_le E (T'.adjoint η)) (by
      dsimp only [C]; rw [mul_div_cancel_left₀ _ (by positivity)]
      linarith [norm_nonneg (T' ξ), norm_nonneg η])
  have he4 := herr (A F) (hA_norm F hF) (T'.adjoint η) ω₀ ξ ξ₀ hω_d hξ_d
    (finsetTrunc_norm_le E (T'.adjoint η)) (by
      dsimp only [C]; rw [mul_div_cancel_left₀ _ (by positivity)]
      linarith [norm_nonneg (T' ξ), norm_nonneg η])
  rw [dist_eq_norm, ← hadj_S]
  have htri : ⟪η, S (T' ξ)⟫_ℂ - ⟪T'.adjoint η, S ξ⟫_ℂ =
      (⟪η, S (T' ξ)⟫_ℂ - ⟪η₀, S ζ₀⟫_ℂ) -
        (⟪η₀, A F ζ₀⟫_ℂ - ⟪η₀, S ζ₀⟫_ℂ) +
      ((⟪ω₀, A F ξ₀⟫_ℂ - ⟪ω₀, S ξ₀⟫_ℂ) -
        (⟪η, A F (T' ξ)⟫_ℂ - ⟪η₀, A F ζ₀⟫_ℂ)) +
      ((⟪T'.adjoint η, A F ξ⟫_ℂ - ⟪ω₀, A F ξ₀⟫_ℂ) -
        (⟪T'.adjoint η, S ξ⟫_ℂ - ⟪ω₀, S ξ₀⟫_ℂ)) := by
    rw [hcomm_AF]; ring
  rw [htri]
  have h4Cd : 4 * (C * δ) = ε / 3 := by dsimp only [δ]; field_simp [hC_pos.ne']; ring
  have hbound1 :
      ‖(⟪η, S (T' ξ)⟫_ℂ - ⟪η₀, S ζ₀⟫_ℂ) -
        (⟪η₀, A F ζ₀⟫_ℂ - ⟪η₀, S ζ₀⟫_ℂ)‖ ≤ C * δ + ε / 3 :=
    (norm_sub_le _ _).trans (add_le_add he1 h1)
  have hbound2 :
      ‖(⟪ω₀, A F ξ₀⟫_ℂ - ⟪ω₀, S ξ₀⟫_ℂ) -
        (⟪η, A F (T' ξ)⟫_ℂ - ⟪η₀, A F ζ₀⟫_ℂ)‖ ≤ ε / 3 + C * δ :=
    (norm_sub_le _ _).trans (add_le_add h2 he2)
  have hbound3 :
      ‖(⟪T'.adjoint η, A F ξ⟫_ℂ - ⟪ω₀, A F ξ₀⟫_ℂ) -
        (⟪T'.adjoint η, S ξ⟫_ℂ - ⟪ω₀, S ξ₀⟫_ℂ)‖ ≤ C * δ + C * δ :=
    (norm_sub_le _ _).trans (add_le_add he4 he3)
  calc ‖_‖
      ≤ ‖(⟪η, S (T' ξ)⟫_ℂ - ⟪η₀, S ζ₀⟫_ℂ) -
          (⟪η₀, A F ζ₀⟫_ℂ - ⟪η₀, S ζ₀⟫_ℂ)‖ +
        ‖(⟪ω₀, A F ξ₀⟫_ℂ - ⟪ω₀, S ξ₀⟫_ℂ) -
          (⟪η, A F (T' ξ)⟫_ℂ - ⟪η₀, A F ζ₀⟫_ℂ)‖ +
        ‖(⟪T'.adjoint η, A F ξ⟫_ℂ - ⟪ω₀, A F ξ₀⟫_ℂ) -
          (⟪T'.adjoint η, S ξ⟫_ℂ - ⟪ω₀, S ξ₀⟫_ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (C * δ + ε / 3) + (ε / 3 + C * δ) + (C * δ + C * δ) :=
        add_le_add (add_le_add hbound1 hbound2) hbound3
    _ = 4 * (C * δ) + 2 * (ε / 3) := by ring
    _ = ε := by linarith

private lemma isInjective_of_clm_exp {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (N : VonNeumannAlgebra H')
    (E : (H' →L[ℂ] H') → (H' →L[ℂ] H'))
    (hE_mem : ∀ T, E T ∈ N)
    (hE_add : ∀ T S, E (T + S) = E T + E S)
    (hE_smul : ∀ (c : ℂ) T, E (c • T) = c • E T)
    (hE_pos : ∀ T, 0 ≤ T → 0 ≤ E T) (hE_one : E 1 = 1)
    (hE_left : ∀ b, b ∈ N → ∀ T, E (b * T) = b * E T)
    (hE_right : ∀ T b, b ∈ N → E (T * b) = E T * b) : N.IsInjective := by
  rw [isInjective_iff_nonempty_subtype]
  refine ⟨{
    toPositiveLinearMap := PositiveLinearMap.mk₀
      { toFun := fun T ↦ ⟨E T, hE_mem T⟩
        map_add' := fun T S ↦ Subtype.ext (hE_add T S)
        map_smul' := fun c T ↦ Subtype.ext (hE_smul c T) }
      fun _ hT ↦ Subtype.coe_le_coe.mp (by simpa [ZeroMemClass.coe_zero] using hE_pos _ hT)
    map_one' := Subtype.ext hE_one
    map_mul_left' := fun b T ↦ Subtype.ext (hE_left b.1 b.2 T)
    map_mul_right' := fun T b ↦ Subtype.ext (hE_right T b.1 b.2) }⟩

private lemma orb_norm_bound {G K : Type*} [Group G] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (T : CrossedSpace G K →L[ℂ] CrossedSpace G K) (ξ η : CrossedSpace G K) (k : G) :
    ‖⟪ξ, (crossedRightAct U hU_one hU_mul hU_star k * T *
      crossedRightAct U hU_one hU_mul hU_star k⁻¹) η⟫_ℂ‖ ≤
        ‖T‖ * ‖ξ‖ * ‖η‖ := by
  have hn1 := crossedRightAct_norm_le U hU_one hU_mul hU_star k
  have hn2 := crossedRightAct_norm_le U hU_one hU_mul hU_star k⁻¹
  have h1 : ‖crossedRightAct U hU_one hU_mul hU_star k * T *
      crossedRightAct U hU_one hU_mul hU_star k⁻¹‖ ≤ ‖T‖ :=
    (norm_mul_le _ _).trans <|
      (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hn1 (norm_nonneg T)))
        hn2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact (norm_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
    (norm_nonneg _)).trans_eq (by ring)

private noncomputable def crossedOrbUCB {G K : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (T : CrossedSpace G K →L[ℂ] CrossedSpace G K) (ξ η : CrossedSpace G K) :
    ComplexUCB G :=
  ⟨BoundedContinuousFunction.mkOfBound
    ⟨fun k : G ↦ ⟪ξ, (crossedRightAct U hU_one hU_mul hU_star k * T *
      crossedRightAct U hU_one hU_mul hU_star k⁻¹) η⟫_ℂ, continuous_of_discreteTopology⟩
    (2 * (‖T‖ * ‖ξ‖ * ‖η‖))
    fun u v ↦ by
      rw [dist_eq_norm]
      change ‖⟪ξ, (crossedRightAct U hU_one hU_mul hU_star u * T *
          crossedRightAct U hU_one hU_mul hU_star u⁻¹) η⟫_ℂ -
        ⟪ξ, (crossedRightAct U hU_one hU_mul hU_star v * T *
          crossedRightAct U hU_one hU_mul hU_star v⁻¹) η⟫_ℂ‖ ≤ _
      linarith [norm_sub_le
          ⟪ξ, (crossedRightAct U hU_one hU_mul hU_star u * T *
            crossedRightAct U hU_one hU_mul hU_star u⁻¹) η⟫_ℂ
          ⟪ξ, (crossedRightAct U hU_one hU_mul hU_star v * T *
            crossedRightAct U hU_one hU_mul hU_star v⁻¹) η⟫_ℂ,
        orb_norm_bound U hU_one hU_mul hU_star T ξ η u,
        orb_norm_bound U hU_one hU_mul hU_star T ξ η v],
    mem_complexUCB_iff.mpr fun ε hε ↦ by
      rw [nhds_discrete, Filter.eventually_pure]; intro u; simpa using hε⟩

private lemma mean_eq_of_pw {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (μ : ComplexMean G) {f g : ComplexUCB G}
    (h : ∀ u, (f : G →ᵇ ℂ) u = (g : G →ᵇ ℂ) u) : μ f = μ g :=
  congrArg μ (Subtype.ext (BoundedContinuousFunction.ext h))

private lemma mean_add_of_pw {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (μ : ComplexMean G) {f g h : ComplexUCB G}
    (heq : ∀ u, (f : G →ᵇ ℂ) u = (g : G →ᵇ ℂ) u + (h : G →ᵇ ℂ) u) :
    μ f = μ g + μ h := by
  rw [← map_add]; exact mean_eq_of_pw μ heq

private lemma mean_smul_of_pw {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (μ : ComplexMean G) {c : ℂ} {f g : ComplexUCB G}
    (heq : ∀ u, (f : G →ᵇ ℂ) u = c * (g : G →ᵇ ℂ) u) : μ f = c * μ g := by
  rw [← smul_eq_mul, ← map_smul]; exact mean_eq_of_pw μ heq

private noncomputable def crossedAvgDualVec {G K : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (μ : ComplexMean G)
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (T : CrossedSpace G K →L[ℂ] CrossedSpace G K) (η : CrossedSpace G K) :
    CrossedSpace G K :=
  (InnerProductSpace.toDual ℂ (CrossedSpace G K)).symm <| LinearMap.mkContinuous
    { toFun := fun ξ ↦ (starRingEnd ℂ)
        (μ (crossedOrbUCB U hU_one hU_mul hU_star T ξ η))
      map_add' := fun x₁ x₂ ↦ by
        rw [← map_add]
        exact congrArg _ (mean_add_of_pw μ fun _ ↦ by
          change ⟪x₁ + x₂, _⟫_ℂ = _; rw [inner_add_left]; rfl)
      map_smul' := fun c ξ ↦ by
        rw [show μ (crossedOrbUCB U hU_one hU_mul hU_star T (c • ξ) η) =
            (starRingEnd ℂ) c * μ (crossedOrbUCB U hU_one hU_mul hU_star T ξ η) from
          mean_smul_of_pw μ fun _ ↦ by
            change ⟪c • ξ, _⟫_ℂ = _; rw [inner_smul_left]; rfl,
          map_mul, Complex.conj_conj, RingHom.id_apply, smul_eq_mul] }
    (‖T‖ * ‖η‖) fun ξ ↦ by
      change ‖(starRingEnd ℂ) (μ (crossedOrbUCB U hU_one hU_mul hU_star T ξ η))‖ ≤ _
      rw [RCLike.norm_conj]
      have hb :
          ‖μ (crossedOrbUCB U hU_one hU_mul hU_star T ξ η)‖ ≤
            ‖T‖ * ‖ξ‖ * ‖η‖ :=
        (μ.norm_apply_le _).trans ((BoundedContinuousFunction.norm_le (by positivity)).mpr
          (orb_norm_bound U hU_one hU_mul hU_star T ξ η))
      linarith

private noncomputable def crossedAvgOp {G K : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (μ : ComplexMean G)
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (T : CrossedSpace G K →L[ℂ] CrossedSpace G K) :
    CrossedSpace G K →L[ℂ] CrossedSpace G K :=
  LinearMap.mkContinuous
    { toFun := crossedAvgDualVec μ U hU_one hU_mul hU_star T
      map_add' := fun η₁ η₂ ↦ ext_inner_left ℂ fun ξ ↦ by
        have hdv (η : CrossedSpace G K) :
            ⟪ξ, crossedAvgDualVec μ U hU_one hU_mul hU_star T η⟫_ℂ =
              μ (crossedOrbUCB U hU_one hU_mul hU_star T ξ η) := by
          rw [← inner_conj_symm, crossedAvgDualVec, InnerProductSpace.toDual_symm_apply]
          exact Complex.conj_conj _
        rw [inner_add_right, hdv, hdv, hdv]
        exact mean_add_of_pw μ fun u ↦ by
          change ⟪ξ, _⟫_ℂ = _; rw [map_add, inner_add_right]; rfl
      map_smul' := fun c η ↦ ext_inner_left ℂ fun ξ ↦ by
        have hdv (η : CrossedSpace G K) :
            ⟪ξ, crossedAvgDualVec μ U hU_one hU_mul hU_star T η⟫_ℂ =
              μ (crossedOrbUCB U hU_one hU_mul hU_star T ξ η) := by
          rw [← inner_conj_symm, crossedAvgDualVec, InnerProductSpace.toDual_symm_apply]
          exact Complex.conj_conj _
        rw [RingHom.id_apply, inner_smul_right, hdv, hdv]
        exact mean_smul_of_pw μ fun u ↦ by
          change ⟪ξ, _⟫_ℂ = _; rw [map_smul, inner_smul_right]; rfl }
    ‖T‖ fun η ↦ by
      change ‖crossedAvgDualVec μ U hU_one hU_mul hU_star T η‖ ≤ _
      dsimp only [crossedAvgDualVec]; rw [LinearIsometryEquiv.norm_map]
      exact LinearMap.mkContinuous_norm_le _ (by positivity) _

private lemma crossedAvgOp_inner {G K : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (μ : ComplexMean G)
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (T : CrossedSpace G K →L[ℂ] CrossedSpace G K) (ξ η : CrossedSpace G K) :
    ⟪ξ, crossedAvgOp μ U hU_one hU_mul hU_star T η⟫_ℂ =
      μ (crossedOrbUCB U hU_one hU_mul hU_star T ξ η) := by
  change ⟪ξ, crossedAvgDualVec μ U hU_one hU_mul hU_star T η⟫_ℂ = _
  rw [← inner_conj_symm, crossedAvgDualVec, InnerProductSpace.toDual_symm_apply]
  exact Complex.conj_conj _

private lemma crossedAvgOp_comm {G K : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {μ : ComplexMean G} (hμ : μ.IsLeftInvariant)
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (T : CrossedSpace G K →L[ℂ] CrossedSpace G K) (k : G) :
    crossedRightAct U hU_one hU_mul hU_star k *
        crossedAvgOp μ U hU_one hU_mul hU_star T =
      crossedAvgOp μ U hU_one hU_mul hU_star T *
        crossedRightAct U hU_one hU_mul hU_star k := by
  let ρ (g : G) := crossedRightAct U hU_one hU_mul hU_star g
  have hρ_adj (g : G) : (ρ g).adjoint = ρ g⁻¹ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact star_crossedRightAct U hU_one hU_mul hU_star g
  have hconj : ρ k * crossedAvgOp μ U hU_one hU_mul hU_star T * ρ k⁻¹ =
      crossedAvgOp μ U hU_one hU_mul hU_star T := by
    refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
    have h1 : ⟪ξ, (ρ k * crossedAvgOp μ U hU_one hU_mul hU_star T * ρ k⁻¹) η⟫_ℂ =
        ⟪ρ k⁻¹ ξ, crossedAvgOp μ U hU_one hU_mul hU_star T (ρ k⁻¹ η)⟫_ℂ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        hρ_adj k]
    rw [h1, crossedAvgOp_inner, crossedAvgOp_inner]
    change μ _ = μ _
    rw [← hμ.apply_leftTranslation k⁻¹ (crossedOrbUCB U hU_one hU_mul hU_star T ξ η)]
    exact mean_eq_of_pw μ fun u ↦ by
      rw [ComplexUCB.leftTranslation_apply]
      change ⟪ρ k⁻¹ ξ, (ρ u * T * ρ u⁻¹) (ρ k⁻¹ η)⟫_ℂ =
        ⟪ξ, (ρ ((k⁻¹)⁻¹ * u) * T * ρ ((k⁻¹)⁻¹ * u)⁻¹) η⟫_ℂ
      rw [inv_inv, ← hρ_adj k, ContinuousLinearMap.adjoint_inner_left, hρ_adj k]
      dsimp only [ρ]
      rw [crossedRightAct_mul, show (k * u)⁻¹ = u⁻¹ * k⁻¹ from mul_inv_rev k u,
        crossedRightAct_mul]
      simp only [mul_apply_eq_comp, mul_assoc]
  calc ρ k * crossedAvgOp μ U hU_one hU_mul hU_star T
      = (ρ k * crossedAvgOp μ U hU_one hU_mul hU_star T * ρ k⁻¹) * ρ k := by
        rw [mul_assoc (ρ k * _), crossedRightAct_inv_mul, mul_one]
    _ = crossedAvgOp μ U hU_one hU_mul hU_star T * ρ k := by rw [hconj]

private lemma crossedAvgOp_block {G K : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (μ : ComplexMean G) (M : VonNeumannAlgebra K)
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (hU_M : ∀ (g : G) (x : K →L[ℂ] K), x ∈ M → U g * x * U g⁻¹ ∈ M)
    {T : CrossedSpace G K →L[ℂ] CrossedSpace G K}
    (hT : T ∈ VonNeumannAlgebra.crossedBlockVNA M) :
    crossedAvgOp μ U hU_one hU_mul hU_star T ∈ VonNeumannAlgebra.crossedBlockVNA M := by
  classical
  rw [mem_crossedBlockVNA_iff]
  intro g l
  rw [← M.commutant_commutant, mem_commutant_iff]
  intro C hC
  ext1 v; apply ext_inner_left ℂ; intro u
  have hL :
      ⟪u, (C * crossedEntry (crossedAvgOp μ U hU_one hU_mul hU_star T) g l) v⟫_ℂ =
      ⟪crossedIncl g (star C u),
        crossedAvgOp μ U hU_one hU_mul hU_star T (crossedIncl l v)⟫_ℂ := by
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, inner_crossedIncl_left]; rfl
  have hR :
      ⟪u, (crossedEntry (crossedAvgOp μ U hU_one hU_mul hU_star T) g l * C) v⟫_ℂ =
      ⟪crossedIncl g u,
        crossedAvgOp μ U hU_one hU_mul hU_star T (crossedIncl l (C v))⟫_ℂ := by
    rw [mul_apply_eq_comp, inner_crossedIncl_left]; rfl
  rw [hL, hR, crossedAvgOp_inner, crossedAvgOp_inner]
  refine mean_eq_of_pw μ fun k ↦ ?_
  let ok := crossedRightAct U hU_one hU_mul hU_star k * T *
    crossedRightAct U hU_one hU_mul hU_star k⁻¹
  change ⟪crossedIncl g (star C u), ok (crossedIncl l v)⟫_ℂ =
    ⟪crossedIncl g u, ok (crossedIncl l (C v))⟫_ℂ
  have horb_mem : ok ∈ VonNeumannAlgebra.crossedBlockVNA M :=
    crossedRightAct_conj_mem_crossedBlockVNA U hU_one hU_mul hU_star hU_M k hT
  have hcomm := mem_commutant_iff.mp hC (crossedEntry ok g l)
    (mem_crossedBlockVNA_iff.mp horb_mem g l)
  have h1 : ⟪u, (C * crossedEntry ok g l) v⟫_ℂ =
      ⟪crossedIncl g (star C u), ok (crossedIncl l v)⟫_ℂ := by
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, inner_crossedIncl_left]; rfl
  have h2 : ⟪u, (crossedEntry ok g l * C) v⟫_ℂ =
      ⟪crossedIncl g u, ok (crossedIncl l (C v))⟫_ℂ := by
    rw [mul_apply_eq_comp, inner_crossedIncl_left]; rfl
  rw [← h1, ← h2, hcomm]

private lemma crossedAvgOp_pos {G K : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (μ : ComplexMean G)
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    {T : CrossedSpace G K →L[ℂ] CrossedSpace G K} (hT : 0 ≤ T) :
    0 ≤ crossedAvgOp μ U hU_one hU_mul hU_star T := by
  let ρ (k : G) := crossedRightAct U hU_one hU_mul hU_star k
  let orb (k : G) := ρ k * T * ρ k⁻¹
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff] at hT ⊢
  have hTsa : star T = T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hT.1
  refine ⟨fun ξ η ↦ ?_, fun ξ ↦ ?_⟩
  · change ⟪crossedAvgOp μ U hU_one hU_mul hU_star T ξ, η⟫_ℂ =
      ⟪ξ, crossedAvgOp μ U hU_one hU_mul hU_star T η⟫_ℂ
    rw [← inner_conj_symm, crossedAvgOp_inner, crossedAvgOp_inner]
    have hcc : μ (crossedOrbUCB U hU_one hU_mul hU_star T η ξ) =
        (starRingEnd ℂ) (μ (crossedOrbUCB U hU_one hU_mul hU_star T ξ η)) :=
      complexMean_conj μ fun k ↦ by
        change ⟪η, orb k ξ⟫_ℂ = (starRingEnd ℂ) ⟪ξ, orb k η⟫_ℂ
        rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint]
        dsimp only [orb, ρ]
        rw [star_mul, star_mul, star_crossedRightAct, star_crossedRightAct, inv_inv, hTsa,
          mul_assoc]
    change (starRingEnd ℂ) (μ (crossedOrbUCB U hU_one hU_mul hU_star T η ξ)) = _
    rw [hcc, Complex.conj_conj]
  · have hk_nn (k : G) : 0 ≤ ⟪ξ, orb k ξ⟫_ℂ := by
      dsimp only [orb, ρ]
      rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, star_crossedRightAct]
      exact (hT.1 (ρ k⁻¹ ξ) (ρ k⁻¹ ξ)).symm ▸ hT.2 (ρ k⁻¹ ξ)
    have hμ_nn : 0 ≤ μ (crossedOrbUCB U hU_one hU_mul hU_star T ξ ξ) := by
      rw [show crossedOrbUCB U hU_one hU_mul hU_star T ξ ξ =
          ComplexUCB.ofReal (ComplexUCB.re (crossedOrbUCB U hU_one hU_mul hU_star T ξ ξ)) from
        Subtype.ext (BoundedContinuousFunction.ext fun k ↦ Complex.ext
          (by rw [ComplexUCB.ofReal_apply, Complex.ofReal_re, ComplexUCB.re_apply])
          (by rw [ComplexUCB.ofReal_apply, Complex.ofReal_im]
              exact (Complex.nonneg_iff.mp (hk_nn k)).2.symm))]
      exact μ.map_nonneg (UCB.le_def.mpr fun k ↦ by
        change (0 : ℝ) ≤
          (ComplexUCB.re (crossedOrbUCB U hU_one hU_mul hU_star T ξ ξ) : G →ᵇ ℝ) k
        rw [ComplexUCB.re_apply]; exact (Complex.nonneg_iff.mp (hk_nn k)).1)
    rw [← inner_conj_symm, crossedAvgOp_inner,
      Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp hμ_nn).2.symm]
    exact hμ_nn

private lemma crossedAvgOp_add {G K : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (μ : ComplexMean G)
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (T₁ T₂ : CrossedSpace G K →L[ℂ] CrossedSpace G K) :
    crossedAvgOp μ U hU_one hU_mul hU_star (T₁ + T₂) =
      crossedAvgOp μ U hU_one hU_mul hU_star T₁ +
        crossedAvgOp μ U hU_one hU_mul hU_star T₂ := by
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  rw [add_apply, inner_add_right, crossedAvgOp_inner, crossedAvgOp_inner, crossedAvgOp_inner]
  refine mean_add_of_pw μ fun k ↦ ?_
  change ⟪ξ, (crossedRightAct U hU_one hU_mul hU_star k * (T₁ + T₂) *
    crossedRightAct U hU_one hU_mul hU_star k⁻¹) η⟫_ℂ = _
  rw [mul_add, add_mul, add_apply, inner_add_right]; rfl

private lemma crossedAvgOp_smul {G K : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (μ : ComplexMean G)
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (c : ℂ) (T : CrossedSpace G K →L[ℂ] CrossedSpace G K) :
    crossedAvgOp μ U hU_one hU_mul hU_star (c • T) =
      c • crossedAvgOp μ U hU_one hU_mul hU_star T := by
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  rw [smul_apply, inner_smul_right, crossedAvgOp_inner, crossedAvgOp_inner]
  refine mean_smul_of_pw μ fun k ↦ ?_
  change ⟪ξ, (crossedRightAct U hU_one hU_mul hU_star k * (c • T) *
    crossedRightAct U hU_one hU_mul hU_star k⁻¹) η⟫_ℂ = _
  rw [mul_smul_comm, smul_mul_assoc, smul_apply, inner_smul_right]; rfl

private lemma crossedAvgOp_one {G K : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (μ : ComplexMean G)
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) :
    crossedAvgOp μ U hU_one hU_mul hU_star 1 = 1 := by
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  rw [crossedAvgOp_inner, one_apply_eq_self]
  have hc :
      crossedOrbUCB U hU_one hU_mul hU_star 1 ξ η = ⟪ξ, η⟫_ℂ • (1 : ComplexUCB G) :=
    Subtype.ext <| BoundedContinuousFunction.ext fun k ↦ by
      change ⟪ξ, (crossedRightAct U hU_one hU_mul hU_star k * 1 *
        crossedRightAct U hU_one hU_mul hU_star k⁻¹) η⟫_ℂ = ⟪ξ, η⟫_ℂ * 1
      rw [mul_one, crossedRightAct_mul_inv, one_apply_eq_self, mul_one]
  change μ (crossedOrbUCB U hU_one hU_mul hU_star 1 ξ η) = ⟪ξ, η⟫_ℂ
  rw [hc, map_smul, μ.map_one, smul_eq_mul, mul_one]

private lemma crossedAvgOp_mul_left {G K : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (μ : ComplexMean G)
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    {b T : CrossedSpace G K →L[ℂ] CrossedSpace G K}
    (hb_comm : ∀ k : G, b * crossedRightAct U hU_one hU_mul hU_star k =
      crossedRightAct U hU_one hU_mul hU_star k * b) :
    crossedAvgOp μ U hU_one hU_mul hU_star (b * T) =
      b * crossedAvgOp μ U hU_one hU_mul hU_star T := by
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  rw [crossedAvgOp_inner, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, crossedAvgOp_inner]
  refine mean_eq_of_pw μ fun k ↦ ?_
  change ⟪ξ, (crossedRightAct U hU_one hU_mul hU_star k * (b * T) *
    crossedRightAct U hU_one hU_mul hU_star k⁻¹) η⟫_ℂ = _
  rw [← mul_assoc, ← hb_comm k, mul_assoc b, mul_assoc b, mul_apply_eq_comp,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]; rfl

private lemma crossedAvgOp_mul_right {G K : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (μ : ComplexMean G)
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    {T b : CrossedSpace G K →L[ℂ] CrossedSpace G K}
    (hb_comm : ∀ k : G, b * crossedRightAct U hU_one hU_mul hU_star k =
      crossedRightAct U hU_one hU_mul hU_star k * b) :
    crossedAvgOp μ U hU_one hU_mul hU_star (T * b) =
      crossedAvgOp μ U hU_one hU_mul hU_star T * b := by
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  rw [crossedAvgOp_inner, mul_apply_eq_comp, crossedAvgOp_inner]
  refine mean_eq_of_pw μ fun k ↦ ?_
  change ⟪ξ, (crossedRightAct U hU_one hU_mul hU_star k * (T * b) *
    crossedRightAct U hU_one hU_mul hU_star k⁻¹) η⟫_ℂ = _
  rw [← mul_assoc, mul_assoc (_ * T) b _, hb_comm k⁻¹, ← mul_assoc (_ * T) _ b,
    mul_apply_eq_comp]; rfl

/-- **Discrete amenable crossed-product injectivity:** if `M : VonNeumannAlgebra K` is injective
and `G` is a discrete amenable group acting by unitaries `U : G → (K →L[ℂ] K)`
normalizing `M`,
then the unitary crossed product `unitaryCrossedVNA M U ...` is injective. -/
theorem IsInjective.unitaryCrossedVNA {G K : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [TauCeti.Amenable G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : VonNeumannAlgebra K) (hM : M.IsInjective)
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (hU_M : ∀ (g : G) (x : K →L[ℂ] K), x ∈ M → U g * x * U g⁻¹ ∈ M) :
    (VonNeumannAlgebra.unitaryCrossedVNA M U hU_one hU_mul hU_star).IsInjective := by
  classical
  obtain ⟨⟨E_plm, hE1, hEleft, hEright⟩⟩ :=
    isInjective_iff_nonempty_subtype.mp (IsInjective.crossedBlockVNA (G := G) M hM)
  obtain ⟨μ, hμ⟩ := (amenable_iff_exists_complexMean (G := G)).mp inferInstance
  let avgOp := crossedAvgOp μ U hU_one hU_mul hU_star
  refine isInjective_of_clm_exp
    (VonNeumannAlgebra.unitaryCrossedVNA M U hU_one hU_mul hU_star)
    (fun T ↦ avgOp (E_plm T).1)
    (fun T ↦ mem_unitaryCrossedVNA_of_mem_crossedBlockVNA_of_comm_crossedRightAct
      M U hU_one hU_mul hU_star hU_M
      (crossedAvgOp_block μ M U hU_one hU_mul hU_star hU_M (E_plm T).2)
      (crossedAvgOp_comm hμ U hU_one hU_mul hU_star (E_plm T).1))
    (fun T S ↦ by
      rw [congrArg Subtype.val (map_add E_plm T S)]
      exact crossedAvgOp_add μ U hU_one hU_mul hU_star _ _)
    (fun c T ↦ by
      rw [congrArg Subtype.val (map_smul E_plm c T)]
      exact crossedAvgOp_smul μ U hU_one hU_mul hU_star c _)
    (fun T hT ↦ crossedAvgOp_pos μ U hU_one hU_mul hU_star
      (Subtype.coe_le_coe.mpr (map_nonneg E_plm hT)))
    (by
      rw [congrArg Subtype.val hE1]
      exact crossedAvgOp_one μ U hU_one hU_mul hU_star)
    (fun b hb T ↦ by
      let b_blk : VonNeumannAlgebra.crossedBlockVNA (G := G) M :=
        ⟨b, unitaryCrossedVNA_le_crossedBlockVNA M U hU_one hU_mul hU_star hU_M hb⟩
      have hEb : (E_plm (b * T)).1 = b * (E_plm T).1 :=
        congrArg Subtype.val (hEleft b_blk T)
      rw [hEb]
      exact crossedAvgOp_mul_left μ U hU_one hU_mul hU_star fun k ↦
        mem_commutant_iff.mp
          (crossedRightAct_mem_commutant_unitaryCrossedVNA M U hU_one hU_mul hU_star k)
          b hb)
    (fun T b hb ↦ by
      let b_blk : VonNeumannAlgebra.crossedBlockVNA (G := G) M :=
        ⟨b, unitaryCrossedVNA_le_crossedBlockVNA M U hU_one hU_mul hU_star hU_M hb⟩
      have hEb : (E_plm (T * b)).1 = (E_plm T).1 * b :=
        congrArg Subtype.val (hEright T b_blk)
      rw [hEb]
      exact crossedAvgOp_mul_right μ U hU_one hU_mul hU_star fun k ↦
        mem_commutant_iff.mp
          (crossedRightAct_mem_commutant_unitaryCrossedVNA M U hU_one hU_mul hU_star k)
          b hb)

end AmenableCrossed

section HaagerupCrossedInj

private noncomputable def crossedToHaagerupEquiv (K : Type) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] :
    CrossedSpace (Multiplicative DyadicG) K ≃ₗᵢ[ℂ] HaagerupSpace K where
  toFun ξ := ⟨fun g ↦ ξ (Multiplicative.ofAdd g),
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
      ((Multiplicative.toAdd.symm.summable_iff
        (f := fun m : Multiplicative DyadicG ↦ ‖ξ m‖ ^ (2 : ℝ≥0∞).toReal)).mpr
        ((lp.memℓp ξ).summable (by norm_num)))⟩
  invFun ξ := ⟨fun m ↦ ξ (Multiplicative.toAdd m),
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
      ((Multiplicative.toAdd.summable_iff
        (f := fun g : DyadicG ↦ ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal)).mpr
        ((lp.memℓp ξ).summable (by norm_num)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ξ := lp.ext <| funext fun _ ↦ rfl
  right_inv ξ := lp.ext <| funext fun _ ↦ rfl
  norm_map' ξ := by
    let η : HaagerupSpace K := ⟨fun g ↦ ξ (Multiplicative.ofAdd g),
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
        ((Multiplicative.toAdd.symm.summable_iff
          (f := fun m : Multiplicative DyadicG ↦ ‖ξ m‖ ^ (2 : ℝ≥0∞).toReal)).mpr
          ((lp.memℓp ξ).summable (by norm_num)))⟩
    change ‖η‖ = ‖ξ‖
    have hsq : ‖η‖ ^ 2 = ‖ξ‖ ^ 2 :=
      (norm_sq_haagerupSpace η).unique
        (Multiplicative.toAdd.symm.hasSum_iff.mpr (norm_sq_crossedSpace ξ))
    nlinarith [norm_nonneg η, norm_nonneg ξ]

/-- Injectivity is preserved by Haagerup's dyadic crossed product `crossedVNA`. -/
theorem IsInjective.crossedVNA {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {N : VonNeumannAlgebra K} (hN : N.IsInjective)
    (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N) :
    (crossedVNA N U_mod hU_unitary hU_star).IsInjective := by
  let U : Multiplicative DyadicG → (K →L[ℂ] K) :=
    fun m ↦ U_mod (dyadicToReal (Multiplicative.toAdd m))
  have hU_one : U 1 = 1 := by simp [U, hU_zero]
  have hU_mul : ∀ m₁ m₂ : Multiplicative DyadicG,
      U (m₁ * m₂) = U m₁ * U m₂ := fun m₁ m₂ ↦ by
    simp [U, map_add, hU_add]
  have hU_star' : ∀ m : Multiplicative DyadicG, star (U m) = U m⁻¹ := fun m ↦ by
    simp [U, map_neg, hU_star]
  have hU_M : ∀ (m : Multiplicative DyadicG) (x : K →L[ℂ] K),
      x ∈ N → U m * x * U m⁻¹ ∈ N :=
    fun m x hx ↦ by simpa [U, map_neg] using hU_N _ x hx
  let instTop : TopologicalSpace (Multiplicative DyadicG) := ⊥
  let instDisc : @DiscreteTopology (Multiplicative DyadicG) instTop := ⟨rfl⟩
  let instCM : @ContinuousMul (Multiplicative DyadicG) instTop _ :=
    @ContinuousMul.mk _ instTop _ <|
      (@continuous_def _ _ (@instTopologicalSpaceProd _ _ instTop instTop) instTop _).mpr
        fun _ _ ↦ @isOpen_discrete _ (@instTopologicalSpaceProd _ _ instTop instTop)
          (@instDiscreteTopologyProd _ _ instTop instTop instDisc instDisc) _
  let instCI : @ContinuousInv (Multiplicative DyadicG) instTop _ :=
    @ContinuousInv.mk _ instTop _ <|
      (@continuous_def _ _ instTop instTop _).mpr
        fun _ _ ↦ @isOpen_discrete _ instTop instDisc _
  let instTG : @IsTopologicalGroup (Multiplicative DyadicG) instTop _ :=
    @IsTopologicalGroup.mk _ instTop _ instCM instCI
  let instAm : @TauCeti.Amenable (Multiplicative DyadicG) _ instTop instTG :=
    @TauCeti.Amenable.of_commGroup (Multiplicative DyadicG) _ instTop instTG
  have hinj_unitary :
      (VonNeumannAlgebra.unitaryCrossedVNA N U hU_one hU_mul hU_star').IsInjective :=
    @IsInjective.unitaryCrossedVNA (Multiplicative DyadicG) K _ instTop instTG instDisc instAm
      _ _ _ N hN U hU_one hU_mul hU_star' hU_M
  let e := crossedToHaagerupEquiv K
  have heq_alg :
      (VonNeumannAlgebra.unitaryCrossedVNA N U hU_one hU_mul hU_star').mapLinearIsometryEquiv e =
        VonNeumannAlgebra.crossedVNA N U_mod hU_unitary hU_star := by
    rw [VonNeumannAlgebra.unitaryCrossedVNA_def, mapLinearIsometryEquiv_adjoin,
      VonNeumannAlgebra.crossedVNA_def]
    congr 1
    ext T
    change (∃ S ∈ (unitaryCrossedRep U hU_one hU_mul hU_star' '' (N : Set (K →L[ℂ] K))) ∪
      Set.range (crossedLeftShift (G := Multiplicative DyadicG) (K := K)),
      e.conjStarAlgEquiv S = T) ↔
      T ∈ (crossedRep U_mod hU_unitary hU_star '' (N : Set (K →L[ℂ] K))) ∪
        Set.range (lpShift (K := K))
    simp only [Set.mem_image, Set.mem_union, Set.mem_range]
    have h1 (η : CrossedSpace (Multiplicative DyadicG) K) (g : DyadicG) :
        e η g = η (Multiplicative.ofAdd g) := rfl
    have h2 (ξ : HaagerupSpace K) (m : Multiplicative DyadicG) :
        e.symm ξ m = ξ (Multiplicative.toAdd m) := rfl
    constructor
    · rintro ⟨S, (⟨x, hx, rfl⟩ | ⟨m, rfl⟩), rfl⟩
      · refine Or.inl ⟨x, hx, ?_⟩
        ext ξ g
        change (crossedRep U_mod hU_unitary hU_star x ξ) g =
          (e.conjStarAlgEquiv (unitaryCrossedRep U hU_one hU_mul hU_star' x) ξ) g
        rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
        change (crossedRep U_mod hU_unitary hU_star x ξ) g =
          e (unitaryCrossedRep U hU_one hU_mul hU_star' x (e.symm ξ)) g
        rw [h1, crossedRep_apply, unitaryCrossedRep_apply, h2]
        simp [U]
      · refine Or.inr ⟨Multiplicative.toAdd m, ?_⟩
        ext ξ g
        change (lpShift (Multiplicative.toAdd m) ξ) g =
          (e.conjStarAlgEquiv (crossedLeftShift m) ξ) g
        rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
        change (lpShift (Multiplicative.toAdd m) ξ) g = e (crossedLeftShift m (e.symm ξ)) g
        rw [h1, lpShift_apply, crossedLeftShift_apply, h2]
        simp [sub_eq_neg_add]
    · rintro (⟨x, hx, rfl⟩ | ⟨h, rfl⟩)
      · refine ⟨unitaryCrossedRep U hU_one hU_mul hU_star' x, Or.inl ⟨x, hx, rfl⟩, ?_⟩
        ext ξ g
        rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
        change e (unitaryCrossedRep U hU_one hU_mul hU_star' x (e.symm ξ)) g =
          crossedRep U_mod hU_unitary hU_star x ξ g
        rw [h1, unitaryCrossedRep_apply, crossedRep_apply, h2]
        simp [U]
      · refine ⟨crossedLeftShift (Multiplicative.ofAdd h),
          Or.inr ⟨Multiplicative.ofAdd h, rfl⟩, ?_⟩
        ext ξ g
        rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
        change e (crossedLeftShift (Multiplicative.ofAdd h) (e.symm ξ)) g = lpShift h ξ g
        rw [h1, crossedLeftShift_apply, lpShift_apply, h2]
        simp [sub_eq_neg_add]
  rw [← heq_alg, isInjective_mapLinearIsometryEquiv_iff]
  exact hinj_unitary

end HaagerupCrossedInj

end VonNeumannAlgebra
