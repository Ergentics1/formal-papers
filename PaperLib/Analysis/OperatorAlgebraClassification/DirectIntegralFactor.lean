/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIISplit
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Cantor Spectral Measures and Radon–Nikodym Fiber Densities

This module constructs finite Borel measures on the Cantor space `ℕ → Bool` attached to a
commuting sequence of star projections `z : ℕ → (H →L[ℂ] H)` and vectors in `H`, together with
their Radon–Nikodym densities and polarized complex fiber inner product densities.

## Main definitions

* `VonNeumannAlgebra.CantorSpace`: the Cantor space `ℕ → Bool`.
* `VonNeumannAlgebra.cylProj`: finite-prefix cylinder projections built from `z`.
* `VonNeumannAlgebra.cantorMeasure`: finite Borel measure on `CantorSpace` with total mass
  `‖Ω‖ ^ 2` obtained via Riesz–Markov–Kakutani from `cantorCylLambda`.
* `VonNeumannAlgebra.cantorRealDensity`: real Radon–Nikodym density of `cantorMeasure` with
  respect to a reference Borel measure `μ`.
* `VonNeumannAlgebra.fiberDensity`: complex fiber inner product density obtained by polarizing
  `cantorRealDensity`, satisfying a.e. sesquilinearity, adjoint compatibility for operators
  commuting with `z`, and the Cauchy–Schwarz bound `fiberDensity_norm_sq_le`.
-/

@[expose] public section

open scoped CompactlySupported ENNReal InnerProductSpace Topology
open CompactlySupportedContinuousMap Filter MeasureTheory TopologicalSpace

namespace VonNeumannAlgebra

section CantorMeasure

/-- Cantor space `ℕ → Bool` equipped with product topology and Borel measurable space. -/
abbrev CantorSpace := ℕ → Bool

private lemma isStarProjection_cylFactor {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : H →L[ℂ] H) (hz : IsStarProjection z)
    (t : Bool) : IsStarProjection (if t then z else 1 - z) := by
  cases t
  · simpa using hz.one_sub
  · simpa using hz

/-- Finite-prefix cylinder projection on `H` attached to `b : Fin m → Bool` and a commuting
sequence of star projections `z : ℕ → (H →L[ℂ] H)`. -/
noncomputable def cylProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (z : ℕ → H →L[ℂ] H) : ∀ m : ℕ, (Fin m → Bool) → H →L[ℂ] H
  | 0, _ => 1
  | m + 1, b => cylProj z m (Fin.init b) * (if b (Fin.last m) then z m else 1 - z m)

@[simp] lemma cylProj_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (z : ℕ → H →L[ℂ] H) (b : Fin 0 → Bool) : cylProj z 0 b = 1 := rfl

lemma cylProj_succ_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (z : ℕ → H →L[ℂ] H) (m : ℕ) (b : Fin (m + 1) → Bool) :
    cylProj z (m + 1) b =
      cylProj z m (Fin.init b) * (if b (Fin.last m) then z m else 1 - z m) := rfl

lemma cylProj_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (z : ℕ → H →L[ℂ] H) (m : ℕ) (b : Fin m → Bool) (t : Bool) :
    cylProj z (m + 1) (Fin.snoc b t) =
      cylProj z m b * (if t then z m else 1 - z m) := by
  rw [cylProj, Fin.init_snoc, Fin.snoc_last]

private lemma cylProj_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (z : ℕ → H →L[ℂ] H) (hcomm : ∀ i j, z i * z j = z j * z i)
    (i j : ℕ) (t₁ t₂ : Bool) :
    (if t₁ then z i else 1 - z i) * (if t₂ then z j else 1 - z j) =
      (if t₂ then z j else 1 - z j) * (if t₁ then z i else 1 - z i) := by
  cases t₁ <;> cases t₂ <;> simp [sub_mul, mul_sub, hcomm i j]; abel

private lemma cylProj_comm_factor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (z : ℕ → H →L[ℂ] H) (hcomm : ∀ i j, z i * z j = z j * z i) :
    ∀ (m k : ℕ) (b : Fin m → Bool) (t : Bool),
      cylProj z m b * (if t then z k else 1 - z k) =
        (if t then z k else 1 - z k) * cylProj z m b
  | 0, k, b, t => by rw [cylProj_zero, one_mul, mul_one]
  | m + 1, k, b, t => by
      have hb : b = Fin.snoc (Fin.init b) (b (Fin.last m)) := (Fin.snoc_init_self b).symm
      rw [hb, cylProj_succ]
      rw [mul_assoc, cylProj_comm z hcomm m k (b (Fin.last m)) t, ← mul_assoc,
        cylProj_comm_factor z hcomm m k (Fin.init b) t, mul_assoc]

lemma cylProj_isStarProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (z : ℕ → H →L[ℂ] H) (hz : ∀ n, IsStarProjection (z n))
    (hcomm : ∀ i j, z i * z j = z j * z i) :
    ∀ (m : ℕ) (b : Fin m → Bool), IsStarProjection (cylProj z m b)
  | 0, b => by rw [cylProj_zero]; exact ⟨mul_one 1, ContinuousLinearMap.adjoint_id⟩
  | m + 1, b => by
      have hb : b = Fin.snoc (Fin.init b) (b (Fin.last m)) := (Fin.snoc_init_self b).symm
      rw [hb, cylProj_succ]
      have h1 := cylProj_isStarProjection z hz hcomm m (Fin.init b)
      have h2 := isStarProjection_cylFactor (z m) (hz m) (b (Fin.last m))
      have hc := cylProj_comm_factor z hcomm m m (Fin.init b) (b (Fin.last m))
      exact ⟨by
        calc (cylProj z m (Fin.init b) * (if b (Fin.last m) then z m else 1 - z m)) *
              (cylProj z m (Fin.init b) * (if b (Fin.last m) then z m else 1 - z m))
            = cylProj z m (Fin.init b) * ((if b (Fin.last m) then z m else 1 - z m) *
                cylProj z m (Fin.init b)) * (if b (Fin.last m) then z m else 1 - z m) := by
                simp only [mul_assoc]
          _ = cylProj z m (Fin.init b) * (cylProj z m (Fin.init b) *
                (if b (Fin.last m) then z m else 1 - z m)) *
                (if b (Fin.last m) then z m else 1 - z m) := by rw [← hc]
          _ = (cylProj z m (Fin.init b) * cylProj z m (Fin.init b)) *
                ((if b (Fin.last m) then z m else 1 - z m) *
                  (if b (Fin.last m) then z m else 1 - z m)) := by simp only [mul_assoc]
          _ = cylProj z m (Fin.init b) * (if b (Fin.last m) then z m else 1 - z m) := by
                rw [h1.isIdempotentElem.eq, h2.isIdempotentElem.eq],
        by rw [IsSelfAdjoint, star_mul, h1.isSelfAdjoint.star_eq, h2.isSelfAdjoint.star_eq, hc]⟩

lemma cylProj_orth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (z : ℕ → H →L[ℂ] H) (hz : ∀ n, IsStarProjection (z n))
    (hcomm : ∀ i j, z i * z j = z j * z i) :
    ∀ {m : ℕ} {b₁ b₂ : Fin m → Bool}, b₁ ≠ b₂ → cylProj z m b₁ * cylProj z m b₂ = 0
  | 0, b₁, b₂, hne => absurd (Subsingleton.elim b₁ b₂) hne
  | m + 1, b₁, b₂, hne => by
      have hb₁ : b₁ = Fin.snoc (Fin.init b₁) (b₁ (Fin.last m)) := (Fin.snoc_init_self b₁).symm
      have hb₂ : b₂ = Fin.snoc (Fin.init b₂) (b₂ (Fin.last m)) := (Fin.snoc_init_self b₂).symm
      rw [hb₁, hb₂, cylProj_succ, cylProj_succ]
      have hreorder :
          (cylProj z m (Fin.init b₁) * (if b₁ (Fin.last m) then z m else 1 - z m)) *
            (cylProj z m (Fin.init b₂) * (if b₂ (Fin.last m) then z m else 1 - z m)) =
          (cylProj z m (Fin.init b₁) * cylProj z m (Fin.init b₂)) *
            ((if b₁ (Fin.last m) then z m else 1 - z m) *
              (if b₂ (Fin.last m) then z m else 1 - z m)) := by
        rw [mul_assoc, ← mul_assoc (if b₁ (Fin.last m) then z m else 1 - z m),
          ← cylProj_comm_factor z hcomm m m (Fin.init b₂) (b₁ (Fin.last m)), mul_assoc,
          ← mul_assoc]
      rw [hreorder]
      by_cases hinit : Fin.init b₁ = Fin.init b₂
      · have hlast : b₁ (Fin.last m) ≠ b₂ (Fin.last m) := fun h ↦ hne <| by
          rw [hb₁, hb₂, hinit, h]
        have hzm : (if b₁ (Fin.last m) then z m else 1 - z m) *
            (if b₂ (Fin.last m) then z m else 1 - z m) = 0 := by
          cases ht₁ : b₁ (Fin.last m) <;> cases ht₂ : b₂ (Fin.last m)
          · exact absurd (ht₁.trans ht₂.symm) hlast
          · simp [sub_mul, one_mul, (hz m).isIdempotentElem.eq]
          · simp [mul_sub, mul_one, (hz m).isIdempotentElem.eq]
          · exact absurd (ht₁.trans ht₂.symm) hlast
        rw [hzm, mul_zero]
      · rw [cylProj_orth z hz hcomm hinit, zero_mul]

private lemma cylProj_split {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (z : ℕ → H →L[ℂ] H) (m : ℕ) (b : Fin m → Bool) :
    cylProj z m b =
      cylProj z (m + 1) (Fin.snoc b true) + cylProj z (m + 1) (Fin.snoc b false) := by
  rw [cylProj_succ, cylProj_succ, ← mul_add]
  simp

lemma cylProj_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (z : ℕ → H →L[ℂ] H) :
    ∀ m : ℕ, ∑ b : Fin m → Bool, cylProj z m b = 1
  | 0 => by
      have : (Fin 0 → Bool) ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ Fin.elim0, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩
      rw [Fintype.sum_equiv this _ (fun _ ↦ 1) (fun b ↦ cylProj_zero z b)]
      simp
  | m + 1 => by
      let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
        ⟨fun b ↦ (Fin.init b, b (Fin.last m)), fun p ↦ Fin.snoc p.1 p.2,
          fun b ↦ Fin.snoc_init_self b,
          fun ⟨b, t⟩ ↦ by simp⟩
      rw [Fintype.sum_equiv e _ (fun p ↦ cylProj z (m + 1) (Fin.snoc p.1 p.2))
        (fun b ↦ by dsimp [e]; rw [Fin.snoc_init_self])]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool, ← cylProj_split]
      exact cylProj_sum z m

private lemma norm_sq_add_of_starProj_orth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (p q : H →L[ℂ] H)
    (hp : IsStarProjection p) (_hq : IsStarProjection q) (horth : p * q = 0) (v : H) :
    ‖(p + q) v‖ ^ 2 = ‖p v‖ ^ 2 + ‖q v‖ ^ 2 := by
  have hinner : ⟪p v, q v⟫_ℂ = 0 := by
    calc ⟪p v, q v⟫_ℂ = ⟪v, (star p * q) v⟫_ℂ := by
          have hcomp : (ContinuousLinearMap.adjoint p * q) v =
              ContinuousLinearMap.adjoint p (q v) := rfl
          change ⟪p v, q v⟫_ℂ = ⟪v, (ContinuousLinearMap.adjoint p * q) v⟫_ℂ
          rw [hcomp, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪v, (p * q) v⟫_ℂ := by rw [hp.isSelfAdjoint.star_eq]
      _ = 0 := by rw [horth, _root_.zero_apply, inner_zero_right]
  have hre : RCLike.re ⟪p v, q v⟫_ℂ = 0 := by
    rw [hinner, map_zero]
  change ‖p v + q v‖ ^ 2 = ‖p v‖ ^ 2 + ‖q v‖ ^ 2
  rw [norm_add_sq (𝕜 := ℂ) (p v) (q v), hre]
  ring

private lemma cylProj_norm_sq_split {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (m : ℕ) (b : Fin m → Bool) (v : H) :
    ‖cylProj z m b v‖ ^ 2 =
      ‖cylProj z (m + 1) (Fin.snoc b true) v‖ ^ 2 +
        ‖cylProj z (m + 1) (Fin.snoc b false) v‖ ^ 2 := by
  have hne : Fin.snoc (α := fun _ ↦ Bool) b true ≠
      Fin.snoc (α := fun _ ↦ Bool) b false := fun h ↦ by
    have hlast : Fin.snoc (α := fun _ ↦ Bool) b true (Fin.last m) =
        Fin.snoc (α := fun _ ↦ Bool) b false (Fin.last m) :=
      congrArg (fun f : Fin (m + 1) → Bool ↦ f (Fin.last m)) h
    simp only [Fin.snoc_last] at hlast
    cases hlast
  rw [cylProj_split z m b]
  exact norm_sq_add_of_starProj_orth _ _
    (cylProj_isStarProjection z hz hcomm (m + 1) _)
    (cylProj_isStarProjection z hz hcomm (m + 1) _)
    (cylProj_orth z hz hcomm hne) v

private lemma sum_norm_cylProj_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (v : H) : ∀ m : ℕ, ∑ b : Fin m → Bool, ‖cylProj z m b v‖ ^ 2 = ‖v‖ ^ 2
  | 0 => by
      have : (Fin 0 → Bool) ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ Fin.elim0, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩
      rw [Fintype.sum_equiv this _ (fun _ ↦ ‖v‖ ^ 2)
        (fun b ↦ by rw [cylProj_zero]; rfl)]
      simp
  | m + 1 => by
      let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
        ⟨fun b ↦ (Fin.init b, b (Fin.last m)), fun p ↦ Fin.snoc p.1 p.2,
          fun b ↦ Fin.snoc_init_self b,
          fun ⟨b, t⟩ ↦ by simp⟩
      rw [Fintype.sum_equiv e _ (fun p ↦ ‖cylProj z (m + 1) (Fin.snoc p.1 p.2) v‖ ^ 2)
        (fun b ↦ by dsimp [e]; rw [Fin.snoc_init_self])]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool, ← cylProj_norm_sq_split z hz hcomm m _ v]
      exact sum_norm_cylProj_sq z hz hcomm v m

/-- Cylinder set in `CantorSpace` determined by `b : Fin m → Bool`. -/
def cantorCyl (m : ℕ) (b : Fin m → Bool) : Set CantorSpace :=
  {x | ∀ i : Fin m, x i.1 = b i}

theorem mem_cantorCyl {m : ℕ} {b : Fin m → Bool} {x : CantorSpace} :
    x ∈ cantorCyl m b ↔ ∀ i : Fin m, x i.1 = b i := Iff.rfl

@[simp] theorem cantorCyl_zero (b : Fin 0 → Bool) : cantorCyl 0 b = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun _ i ↦ Fin.elim0 i

lemma isClopen_cantorCyl (m : ℕ) (b : Fin m → Bool) :
    IsClopen (cantorCyl m b) := by
  have heq : cantorCyl m b = ⋂ i : Fin m, (fun x : CantorSpace ↦ x i.1) ⁻¹' {b i} := by
    ext x; simp [cantorCyl]
  rw [heq]
  exact isClopen_iInter_of_finite fun i ↦
    (isClopen_discrete {b i}).preimage (continuous_apply i.1)

/-- Canonical representative in `CantorSpace` for the cylinder `cantorCyl m b`. -/
noncomputable def cylRep {m : ℕ} (b : Fin m → Bool) : CantorSpace :=
  fun k ↦ if h : k < m then b ⟨k, h⟩ else false

private lemma cylRep_mem_cantorCyl {m : ℕ} (b : Fin m → Bool) :
    cylRep b ∈ cantorCyl m b := fun i ↦ by simp [cylRep, i.isLt]

private noncomputable def cylTrunc (m : ℕ) (x : CantorSpace) : Fin m → Bool :=
  fun i ↦ x i.1

private lemma cylTrunc_snoc (m : ℕ) (x : CantorSpace) :
    cylTrunc (m + 1) x = Fin.snoc (cylTrunc m x) (x m) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [cylTrunc]
  · intro j; simp [cylTrunc, Fin.snoc_castSucc]

private lemma cantor_continuous_uniform_fin {f : CantorSpace → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ x y : CantorSpace, (∀ k < M, x k = y k) → |f x - f y| < ε := by
  have hnbhd : ∀ x : CantorSpace,
      ∃ M : ℕ, cantorCyl M (cylTrunc M x) ⊆ f ⁻¹' Metric.ball (f x) (ε / 2) := by
    intro x
    have hopen : IsOpen (f ⁻¹' Metric.ball (f x) (ε / 2)) :=
      Metric.isOpen_ball.preimage hf
    have hmem : f ⁻¹' Metric.ball (f x) (ε / 2) ∈ nhds x :=
      hopen.mem_nhds (Metric.mem_ball_self (half_pos hε))
    rw [nhds_pi, Filter.mem_pi] at hmem
    obtain ⟨I, hI_fin, t, ht, hsub⟩ := hmem
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ k ∈ I, k < M :=
      ⟨hI_fin.toFinset.sup id + 1, fun k hk ↦
        Nat.lt_succ_of_le (Finset.le_sup (f := id) (hI_fin.mem_toFinset.mpr hk))⟩
    refine ⟨M, fun y hy ↦ hsub fun k hk ↦ ?_⟩
    have hyk : y k = x k := hy ⟨k, hM k hk⟩
    rw [hyk]
    exact mem_of_mem_nhds (ht k)
  choose M hM using hnbhd
  have hopen_cyl : ∀ x : CantorSpace, IsOpen (cantorCyl (M x) (cylTrunc (M x) x)) :=
    fun x ↦ (isClopen_cantorCyl _ _).isOpen
  have hcover : (Set.univ : Set CantorSpace) ⊆
      ⋃ x : CantorSpace, cantorCyl (M x) (cylTrunc (M x) x) :=
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, fun i ↦ rfl⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x : CantorSpace ↦ cantorCyl (M x) (cylTrunc (M x) x)) hopen_cyl hcover
  refine ⟨S.sup M, fun x y hxy ↦ ?_⟩
  obtain ⟨x₀, hx₀S, hx₀⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
  have hM_le : M x₀ ≤ S.sup M := Finset.le_sup hx₀S
  have hy₀ : y ∈ cantorCyl (M x₀) (cylTrunc (M x₀) x₀) := fun i ↦ by
    rw [← hxy i.1 (lt_of_lt_of_le i.isLt hM_le)]
    exact hx₀ i
  have hfx : dist (f x) (f x₀) < ε / 2 := hM x₀ hx₀
  have hfy : dist (f y) (f x₀) < ε / 2 := hM x₀ hy₀
  rw [← Real.dist_eq]
  calc dist (f x) (f y) ≤ dist (f x) (f x₀) + dist (f x₀) (f y) := dist_triangle _ _ _
    _ = dist (f x) (f x₀) + dist (f y) (f x₀) := by rw [dist_comm (f x₀) (f y)]
    _ < ε / 2 + ε / 2 := add_lt_add hfx hfy
    _ = ε := add_halves ε

private noncomputable def finAddCastEquiv (M d : ℕ) :
    (Fin (M + d) → Bool) ≃ (Fin M → Bool) × (Fin d → Bool) where
  toFun c := (fun i ↦ c (Fin.castAdd d i), fun j ↦ c (Fin.natAdd M j))
  invFun p k := if h : k.1 < M then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - M, by omega⟩
  left_inv c := by
    ext k; by_cases h : k.1 < M
    · simp [h, Fin.castAdd]
    · simp only [h, ↓reduceDIte, Fin.natAdd]
      congr 1; ext; dsimp; omega
  right_inv p := by
    ext k
    · simp [Fin.castAdd]
    · have hk : ¬ (M + k.1 < M) := by omega
      simp [Fin.natAdd, hk]

private lemma cylProj_norm_sq_refine {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (M : ℕ) (v : H) (b : Fin M → Bool) :
    ∀ d : ℕ, (∑ t : Fin d → Bool,
        ‖cylProj z (M + d) ((finAddCastEquiv M d).symm (b, t)) v‖ ^ 2) =
      ‖cylProj z M b v‖ ^ 2
  | 0 => by
      have h0 : (Fin 0 → Bool) ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ Fin.elim0, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩
      rw [Fintype.sum_equiv h0 _ (fun _ ↦ ‖cylProj z M b v‖ ^ 2) fun t ↦ by
        congr 1; apply congrArg norm; apply congrArg (fun T : H →L[ℂ] H ↦ T v)
        congr 1; ext i; simp [finAddCastEquiv]]
      simp
  | d + 1 => by
      let e : (Fin (d + 1) → Bool) ≃ (Fin d → Bool) × Bool :=
        ⟨fun t ↦ (Fin.init t, t (Fin.last d)), fun p ↦ Fin.snoc p.1 p.2,
          fun t ↦ Fin.snoc_init_self t,
          fun ⟨t, s⟩ ↦ by simp⟩
      have hsplit : ∀ (t : Fin d → Bool) (s : Bool),
          (finAddCastEquiv M (d + 1)).symm (b, Fin.snoc t s) =
            Fin.snoc ((finAddCastEquiv M d).symm (b, t)) s := fun t s ↦ by
        ext k; refine Fin.lastCases ?_ ?_ k
        · have hk : ¬ (M + d < M) := by omega
          have hl : (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d := rfl
          simp [finAddCastEquiv, hk, hl]
        · intro j
          by_cases hj : j.1 < M
          · simp [finAddCastEquiv, hj, Fin.snoc_castSucc]
          · rw [Fin.snoc_castSucc]
            dsimp only [finAddCastEquiv, Equiv.coe_fn_symm_mk]
            have hjcs : (j.castSucc : Fin (M + (d + 1))).1 = j.1 := Fin.val_castSucc j
            have hj' : ¬ (j.castSucc : Fin (M + (d + 1))).1 < M := by simpa [hjcs] using hj
            rw [dite_eq_right_of_eq_false (eq_false hj'),
              dite_eq_right_of_eq_false (eq_false hj)]
            have hj_lt : j.1 < M + d := j.isLt
            have hlt : j.1 - M < d := by omega
            have hcs : (⟨(j.castSucc : Fin (M + (d + 1))).1 - M, by rw [hjcs]; omega⟩ :
                Fin (d + 1)) = Fin.castSucc (⟨j.1 - M, hlt⟩ : Fin d) := by
              ext; simp
            rw [hcs, Fin.snoc_castSucc]
      rw [Fintype.sum_equiv e _ (fun p ↦
          ‖cylProj z (M + (d + 1)) ((finAddCastEquiv M (d + 1)).symm (b, Fin.snoc p.1 p.2)) v‖ ^ 2)
        (fun t ↦ by dsimp [e]; rw [Fin.snoc_init_self])]
      rw [Fintype.sum_prod_type]
      have hinner : (∑ t : Fin d → Bool, ∑ s : Bool,
          ‖cylProj z (M + (d + 1)) ((finAddCastEquiv M (d + 1)).symm (b, Fin.snoc t s)) v‖ ^ 2) =
          ∑ t : Fin d → Bool,
            ‖cylProj z (M + d) ((finAddCastEquiv M d).symm (b, t)) v‖ ^ 2 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Fintype.sum_bool, hsplit t true, hsplit t false]
        exact (cylProj_norm_sq_split z hz hcomm (M + d)
          ((finAddCastEquiv M d).symm (b, t)) v).symm
      rw [hinner]
      exact cylProj_norm_sq_refine z hz hcomm M v b d

/-- Riemann-type cylinder approximation sum for a continuous function on `CantorSpace`. -/
noncomputable def cylApproxSum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (Ω : H) (M : ℕ) (f : CantorSpace → ℝ) : ℝ :=
  ∑ b : Fin M → Bool, f (cylRep b) * ‖cylProj z M b Ω‖ ^ 2

private lemma cylApproxSum_sub_add_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (Ω : H) {f : CantorSpace → ℝ} {M : ℕ} {ε : ℝ} (_hε : 0 ≤ ε)
    (hmod : ∀ x y : CantorSpace, (∀ k < M, x k = y k) → |f x - f y| ≤ ε) (d : ℕ) :
    |cylApproxSum z Ω (M + d) f - cylApproxSum z Ω M f| ≤ ε * ‖Ω‖ ^ 2 := by
  have h1 : cylApproxSum z Ω (M + d) f =
      ∑ b : Fin M → Bool, ∑ t : Fin d → Bool,
        f (cylRep ((finAddCastEquiv M d).symm (b, t))) *
          ‖cylProj z (M + d) ((finAddCastEquiv M d).symm (b, t)) Ω‖ ^ 2 := by
    dsimp only [cylApproxSum]
    rw [Fintype.sum_equiv (finAddCastEquiv M d) _
      (fun p ↦ f (cylRep ((finAddCastEquiv M d).symm p)) *
        ‖cylProj z (M + d) ((finAddCastEquiv M d).symm p) Ω‖ ^ 2)
      (fun c ↦ by simp only [Equiv.symm_apply_apply])]
    exact Fintype.sum_prod_type _
  have h2 : cylApproxSum z Ω M f =
      ∑ b : Fin M → Bool, ∑ t : Fin d → Bool,
        f (cylRep b) * ‖cylProj z (M + d) ((finAddCastEquiv M d).symm (b, t)) Ω‖ ^ 2 := by
    dsimp only [cylApproxSum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.mul_sum, cylProj_norm_sq_refine z hz hcomm M Ω b d]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  calc |∑ b : Fin M → Bool, (∑ t : Fin d → Bool,
          f (cylRep ((finAddCastEquiv M d).symm (b, t))) *
            ‖cylProj z (M + d) ((finAddCastEquiv M d).symm (b, t)) Ω‖ ^ 2 -
          ∑ t : Fin d → Bool,
            f (cylRep b) * ‖cylProj z (M + d) ((finAddCastEquiv M d).symm (b, t)) Ω‖ ^ 2)|
      ≤ ∑ b : Fin M → Bool, |∑ t : Fin d → Bool,
          (f (cylRep ((finAddCastEquiv M d).symm (b, t))) - f (cylRep b)) *
            ‖cylProj z (M + d) ((finAddCastEquiv M d).symm (b, t)) Ω‖ ^ 2| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun t _ ↦ by ring
    _ ≤ ∑ b : Fin M → Bool, ∑ t : Fin d → Bool,
          |(f (cylRep ((finAddCastEquiv M d).symm (b, t))) - f (cylRep b)) *
            ‖cylProj z (M + d) ((finAddCastEquiv M d).symm (b, t)) Ω‖ ^ 2| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b : Fin M → Bool, ∑ t : Fin d → Bool,
          ε * ‖cylProj z (M + d) ((finAddCastEquiv M d).symm (b, t)) Ω‖ ^ 2 := by
        refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg
          ‖cylProj z (M + d) ((finAddCastEquiv M d).symm (b, t)) Ω‖)]
        refine mul_le_mul_of_nonneg_right (hmod _ _ fun k hk ↦ ?_) (sq_nonneg _)
        simp [cylRep, hk, finAddCastEquiv, Nat.lt_add_right d hk]
    _ = ε * ‖Ω‖ ^ 2 := by
        simp_rw [← Finset.mul_sum, cylProj_norm_sq_refine z hz hcomm M Ω _ d]
        rw [sum_norm_cylProj_sq z hz hcomm Ω M]

private lemma cylApproxSum_cauchySeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (Ω : H) (f : C_c(CantorSpace, ℝ)) :
    CauchySeq (fun m ↦ cylApproxSum z Ω m f) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ : ℝ := ε / (2 * (‖Ω‖ ^ 2 + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨M, hM⟩ := cantor_continuous_uniform_fin f.continuous hδ
  refine ⟨M, fun m hm n hn ↦ ?_⟩
  obtain ⟨dm, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨dn, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hm_le := cylApproxSum_sub_add_le z hz hcomm Ω hδ.le
    (fun x y hxy ↦ (hM x y hxy).le) dm
  have hn_le := cylApproxSum_sub_add_le z hz hcomm Ω hδ.le
    (fun x y hxy ↦ (hM x y hxy).le) dn
  rw [Real.dist_eq]
  calc |cylApproxSum z Ω (M + dm) f - cylApproxSum z Ω (M + dn) f|
      ≤ |cylApproxSum z Ω (M + dm) f - cylApproxSum z Ω M f| +
          |cylApproxSum z Ω (M + dn) f - cylApproxSum z Ω M f| := by
        rw [abs_sub_comm (cylApproxSum z Ω (M + dn) f)]
        exact abs_sub_le _ _ _
    _ ≤ δ * ‖Ω‖ ^ 2 + δ * ‖Ω‖ ^ 2 := add_le_add hm_le hn_le
    _ = 2 * δ * ‖Ω‖ ^ 2 := by ring
    _ < 2 * δ * (‖Ω‖ ^ 2 + 1) := by gcongr; linarith
    _ = ε := by dsimp only [δ]; field_simp

/-- Positive linear functional on `C_c(CantorSpace, ℝ)` induced by commuting star projections `z`
and a vector `Ω`. -/
noncomputable def cantorCylLambda {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (Ω : H) : C_c(CantorSpace, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦ limUnder atTop (fun m ↦ cylApproxSum z Ω m f)
      map_add' := fun f g ↦ by
        have hfg : (fun m ↦ cylApproxSum z Ω m ⇑(f + g)) =
            (fun m ↦ cylApproxSum z Ω m f + cylApproxSum z Ω m g) := by
          ext m; dsimp only [cylApproxSum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ by
            simp [CompactlySupportedContinuousMap.coe_add, add_mul]
        have hf := (cylApproxSum_cauchySeq z hz hcomm Ω f).tendsto_limUnder
        have hg := (cylApproxSum_cauchySeq z hz hcomm Ω g).tendsto_limUnder
        rw [hfg]
        exact (hf.add hg).limUnder_eq
      map_smul' := fun c f ↦ by
        have hcf : (fun m ↦ cylApproxSum z Ω m ⇑(c • f)) =
            (fun m ↦ c * cylApproxSum z Ω m f) := by
          ext m; dsimp only [cylApproxSum]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by
            simp [CompactlySupportedContinuousMap.coe_smul, mul_assoc]
        have hf := (cylApproxSum_cauchySeq z hz hcomm Ω f).tendsto_limUnder
        rw [hcf, RingHom.id_apply, smul_eq_mul]
        exact (tendsto_const_nhds.mul hf).limUnder_eq }
    fun f hf ↦ by
      refine ge_of_tendsto (cylApproxSum_cauchySeq z hz hcomm Ω f).tendsto_limUnder ?_
      exact Eventually.of_forall fun m ↦ Finset.sum_nonneg fun b _ ↦
        mul_nonneg (hf (cylRep b)) (sq_nonneg _)

/-- Finite Borel measure on `CantorSpace` induced via Riesz–Markov–Kakutani, with total mass
`‖Ω‖ ^ 2`. -/
noncomputable def cantorMeasure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (Ω : H) : Measure CantorSpace :=
  RealRMK.rieszMeasure (cantorCylLambda z hz hcomm Ω)

private lemma cylApproxSum_indicator_cantorCyl {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (Ω : H) (m : ℕ) (b : Fin m → Bool) :
    ∀ d : ℕ, cylApproxSum z Ω (m + d)
      (Set.indicator (cantorCyl m b) 1) = ‖cylProj z m b Ω‖ ^ 2 := fun d ↦ by
  dsimp only [cylApproxSum]
  rw [Fintype.sum_equiv (finAddCastEquiv m d) _
    (fun p ↦ Set.indicator (cantorCyl m b) 1 (cylRep ((finAddCastEquiv m d).symm p)) *
      ‖cylProj z (m + d) ((finAddCastEquiv m d).symm p) Ω‖ ^ 2)
    (fun c ↦ by simp only [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans
      (cylProj_norm_sq_refine z hz hcomm m Ω b d)
    have hmem : cylRep ((finAddCastEquiv m d).symm (b, t)) ∈ cantorCyl m b := fun i ↦ by
      simp [cylRep, Nat.lt_add_right d i.isLt, finAddCastEquiv, i.isLt]
    simp [hmem]
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hnmem : cylRep ((finAddCastEquiv m d).symm (b', t)) ∉ cantorCyl m b := fun h ↦ hb' <| by
      ext i; simpa [cylRep, Nat.lt_add_right d i.isLt, finAddCastEquiv, i.isLt] using h i
    simp [hnmem]
  · intro hb; exact absurd (Finset.mem_univ b) hb

lemma isFiniteMeasure_cantorMeasure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (Ω : H) : IsFiniteMeasure (cantorMeasure z hz hcomm Ω) := by
  let f1 : C_c(CantorSpace, ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
  refine ⟨lt_of_le_of_lt (RealRMK.rieszMeasure_le_of_eq_one (cantorCylLambda z hz hcomm Ω)
    (f := f1) (fun _ ↦ zero_le_one) isCompact_univ fun _ _ ↦ rfl) ENNReal.ofReal_lt_top⟩

lemma cantorMeasure_cantorCyl {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (Ω : H) (m : ℕ) (b : Fin m → Bool) :
    cantorMeasure z hz hcomm Ω (cantorCyl m b) = ENNReal.ofReal (‖cylProj z m b Ω‖ ^ 2) := by
  let f : C_c(CantorSpace, ℝ) :=
    { toFun := Set.indicator (cantorCyl m b) 1
      continuous_toFun := (isClopen_cantorCyl m b).continuous_indicator continuous_one
      hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
  have hf_lim : cantorCylLambda z hz hcomm Ω f = ‖cylProj z m b Ω‖ ^ 2 := by
    dsimp only [cantorCylLambda]
    refine Tendsto.limUnder_eq ?_
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (cylApproxSum_indicator_cantorCyl z hz hcomm Ω m b d).symm
  have hint := RealRMK.integral_rieszMeasure (cantorCylLambda z hz hcomm Ω) f
  rw [hf_lim] at hint
  have hmeas_int : ∫ x, f x ∂(cantorMeasure z hz hcomm Ω) =
      (cantorMeasure z hz hcomm Ω).real (cantorCyl m b) := by
    change ∫ x, Set.indicator (cantorCyl m b) (fun _ ↦ (1 : ℝ)) x
      ∂(cantorMeasure z hz hcomm Ω) = _
    rw [integral_indicator (isClopen_cantorCyl m b).isOpen.measurableSet, setIntegral_const,
      smul_eq_mul, mul_one]
  have hreal : (cantorMeasure z hz hcomm Ω).real (cantorCyl m b) = ‖cylProj z m b Ω‖ ^ 2 :=
    hmeas_int.symm.trans hint
  have : IsFiniteMeasure (cantorMeasure z hz hcomm Ω) :=
    isFiniteMeasure_cantorMeasure z hz hcomm Ω
  have hfin : cantorMeasure z hz hcomm Ω (cantorCyl m b) ≠ ⊤ := (measure_lt_top _ _).ne
  rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, hreal]

lemma cantorMeasure_univ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (Ω : H) : cantorMeasure z hz hcomm Ω Set.univ = ENNReal.ofReal (‖Ω‖ ^ 2) := by
  have huniv : cantorCyl 0 (Fin.elim0 : Fin 0 → Bool) = Set.univ := by
    ext x; simp [cantorCyl]
  rw [← huniv, cantorMeasure_cantorCyl, cylProj_zero]
  rfl

lemma cylProj_comm_op {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (a : H →L[ℂ] H) (ha : ∀ n, a * z n = z n * a) :
    ∀ (m : ℕ) (b : Fin m → Bool), a * cylProj z m b = cylProj z m b * a
  | 0, b => by rw [cylProj_zero, mul_one, one_mul]
  | m + 1, b => by
      have hb : b = Fin.snoc (Fin.init b) (b (Fin.last m)) := (Fin.snoc_init_self b).symm
      rw [hb, cylProj_succ, ← mul_assoc, cylProj_comm_op z a ha m (Fin.init b), mul_assoc,
        mul_assoc]
      congr 1
      cases b (Fin.last m)
      · simp [sub_mul, mul_sub, ha m]
      · simp [ha m]

private lemma cantorCylLambda_le_of_comm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (Ω : H) (a : H →L[ℂ] H) (ha : ∀ n, a * z n = z n * a)
    (f : C_c(CantorSpace, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    cantorCylLambda z hz hcomm (a Ω) f ≤ ‖a‖ ^ 2 * cantorCylLambda z hz hcomm Ω f := by
  have hterm : ∀ m : ℕ, cylApproxSum z (a Ω) m f ≤ ‖a‖ ^ 2 * cylApproxSum z Ω m f := fun m ↦ by
    dsimp only [cylApproxSum]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hcomm_b := cylProj_comm_op z a ha m b
    have hnorm : ‖cylProj z m b (a Ω)‖ ^ 2 ≤ ‖a‖ ^ 2 * ‖cylProj z m b Ω‖ ^ 2 := by
      have heq : cylProj z m b (a Ω) = a (cylProj z m b Ω) := by
        have hl : (cylProj z m b * a) Ω = cylProj z m b (a Ω) := rfl
        have hr : (a * cylProj z m b) Ω = a (cylProj z m b Ω) := rfl
        rw [← hl, ← hcomm_b, hr]
      rw [heq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (a.le_opNorm _) 2
    calc f (cylRep b) * ‖cylProj z m b (a Ω)‖ ^ 2
        ≤ f (cylRep b) * (‖a‖ ^ 2 * ‖cylProj z m b Ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm (hf _)
      _ = ‖a‖ ^ 2 * (f (cylRep b) * ‖cylProj z m b Ω‖ ^ 2) := by ring
  dsimp only [cantorCylLambda]
  change limUnder atTop (fun m ↦ cylApproxSum z (a Ω) m f) ≤
    ‖a‖ ^ 2 * limUnder atTop (fun m ↦ cylApproxSum z Ω m f)
  exact le_of_tendsto_of_tendsto
    (cylApproxSum_cauchySeq z hz hcomm (a Ω) f).tendsto_limUnder
    (tendsto_const_nhds.mul (cylApproxSum_cauchySeq z hz hcomm Ω f).tendsto_limUnder)
    (Eventually.of_forall hterm)

lemma cantorMeasure_le_of_comm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (Ω : H) (a : H →L[ℂ] H) (ha : ∀ n, a * z n = z n * a) (S : Set CantorSpace) :
    cantorMeasure z hz hcomm (a Ω) S ≤
      ENNReal.ofReal (‖a‖ ^ 2) * cantorMeasure z hz hcomm Ω S := by
  let μ₁ := cantorMeasure z hz hcomm (a Ω)
  let μ₀ := cantorMeasure z hz hcomm Ω
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_cantorMeasure z hz hcomm (a Ω)
  have : IsFiniteMeasure μ₀ := isFiniteMeasure_cantorMeasure z hz hcomm Ω
  let denom : ℝ≥0∞ := ENNReal.ofReal (‖a‖ ^ 2) + 1
  have hdenom_ne : denom ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  have hdenom_pos : denom ≠ 0 := by simp [denom]
  have hcomp : ∀ K : Set CantorSpace, IsCompact K →
      μ₁ K ≤ ENNReal.ofReal (‖a‖ ^ 2) * μ₀ K := fun K hK ↦ by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
    obtain ⟨V, hKV, hV_open, hV_le⟩ := K.exists_isOpen_le_add μ₀
      (ne_of_gt (ENNReal.div_pos (ENNReal.coe_lt_coe.mpr hε).ne' hdenom_ne))
    obtain ⟨f0, hf1, hf2, hf3⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hV_open hKV
    let f : C_c(CantorSpace, ℝ) := ⟨f0, hasCompactSupport_def.mpr hf2⟩
    have hfV (x : CantorSpace) : f x ≤ V.indicator 1 x := by
      by_cases hx : x ∈ tsupport f
      · rw [Set.indicator_of_mem (hf3.1 hx), Pi.one_apply]
        exact (hf3.2 x).2
      · rw [image_eq_zero_of_notMem_tsupport hx]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hfK (x : CantorSpace) : K.indicator 1 x ≤ f x := by
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        exact (hf1 hx).ge
      · rw [Set.indicator_of_notMem hx]
        exact (hf3.2 x).1
    have hint1 : μ₁.real K ≤ ∫ x, f x ∂μ₁ := by
      rw [← integral_indicator_one hK.measurableSet]
      exact integral_mono ((continuousOn_const.integrableOn_compact hK).integrable_indicator
        hK.measurableSet) f.integrable hfK
    have hint0 : ∫ x, f x ∂μ₀ ≤ μ₀.real V := by
      rw [← integral_indicator_one hV_open.measurableSet]
      exact integral_mono f.integrable
        (IntegrableOn.integrable_indicator integrableOn_const hV_open.measurableSet) hfV
    have hlam := cantorCylLambda_le_of_comm z hz hcomm Ω a ha f fun x ↦ (hf3.2 x).1
    rw [← RealRMK.integral_rieszMeasure, ← RealRMK.integral_rieszMeasure] at hlam
    have hreal : μ₁.real K ≤ ‖a‖ ^ 2 * μ₀.real V :=
      hint1.trans (hlam.trans (mul_le_mul_of_nonneg_left hint0 (sq_nonneg _)))
    have hV_fin : μ₀ V ≠ ⊤ := (measure_lt_top μ₀ V).ne
    have h1_fin : μ₁ K ≠ ⊤ := (measure_lt_top μ₁ K).ne
    have henn : μ₁ K ≤ ENNReal.ofReal (‖a‖ ^ 2) * μ₀ V := by
      rw [← ENNReal.ofReal_toReal h1_fin, ← ENNReal.ofReal_toReal hV_fin,
        ← measureReal_def, ← measureReal_def, ← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hreal
    refine henn.trans ((mul_le_mul_right hV_le _).trans ?_)
    calc ENNReal.ofReal (‖a‖ ^ 2) * (μ₀ K + ↑ε / denom)
        = ENNReal.ofReal (‖a‖ ^ 2) * μ₀ K + ENNReal.ofReal (‖a‖ ^ 2) * (↑ε / denom) := mul_add _ _ _
      _ ≤ ENNReal.ofReal (‖a‖ ^ 2) * μ₀ K + denom * (↑ε / denom) := by
          gcongr
          exact le_self_add
      _ = ENNReal.ofReal (‖a‖ ^ 2) * μ₀ K + ↑ε := by
          rw [ENNReal.mul_div_cancel hdenom_pos hdenom_ne]
  have hopen : ∀ U : Set CantorSpace, IsOpen U →
      μ₁ U ≤ ENNReal.ofReal (‖a‖ ^ 2) * μ₀ U := fun U hU ↦ by
    rw [hU.measure_eq_iSup_isCompact (μ := μ₁)]
    refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
    exact (hcomp K hK).trans (mul_le_mul_right (measure_mono hKU) _)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  obtain ⟨U, hSU, hU_open, hU_le⟩ := S.exists_isOpen_le_add μ₀
    (ne_of_gt (ENNReal.div_pos (ENNReal.coe_lt_coe.mpr hε).ne' hdenom_ne))
  refine (measure_mono hSU).trans ((hopen U hU_open).trans ((mul_le_mul_right hU_le _).trans ?_))
  calc ENNReal.ofReal (‖a‖ ^ 2) * (μ₀ S + ↑ε / denom)
      = ENNReal.ofReal (‖a‖ ^ 2) * μ₀ S + ENNReal.ofReal (‖a‖ ^ 2) * (↑ε / denom) := mul_add _ _ _
    _ ≤ ENNReal.ofReal (‖a‖ ^ 2) * cantorMeasure z hz hcomm Ω S + denom * (↑ε / denom) := by
        gcongr
        exact le_self_add
    _ = ENNReal.ofReal (‖a‖ ^ 2) * cantorMeasure z hz hcomm Ω S + ↑ε := by
        rw [ENNReal.mul_div_cancel hdenom_pos hdenom_ne]

lemma cantorMeasure_ac_of_comm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (Ω : H) (a : H →L[ℂ] H) (ha : ∀ n, a * z n = z n * a) :
    cantorMeasure z hz hcomm (a Ω) ≪ cantorMeasure z hz hcomm Ω := by
  intro S hS
  have hle := cantorMeasure_le_of_comm z hz hcomm Ω a ha S
  rw [hS, mul_zero] at hle
  exact le_zero_iff.mp hle

private def cantorCylSet : Set (Set CantorSpace) :=
  Set.range (fun p : Σ m : ℕ, (Fin m → Bool) ↦ cantorCyl p.1 p.2)

private lemma cantorCyl_inter_of_le {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    (b₁ : Fin m₁ → Bool) (b₂ : Fin m₂ → Bool)
    (hagree : ∀ i : Fin m₁, b₁ i = b₂ ⟨i.1, lt_of_lt_of_le i.2 hle⟩) :
    cantorCyl m₁ b₁ ∩ cantorCyl m₂ b₂ = cantorCyl m₂ b₂ := by
  ext x
  simp only [Set.mem_inter_iff, cantorCyl, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro hx i
  rw [hagree i]
  exact hx ⟨i.1, lt_of_lt_of_le i.2 hle⟩

private lemma isPiSystem_cantorCylSet : IsPiSystem cantorCylSet := by
  rintro _ ⟨⟨m₁, b₁⟩, rfl⟩ _ ⟨⟨m₂, b₂⟩, rfl⟩ ⟨x, hx₁, hx₂⟩
  rcases le_total m₁ m₂ with hle | hle
  · refine ⟨⟨m₂, b₂⟩, ?_⟩
    exact (cantorCyl_inter_of_le hle b₁ b₂ fun i ↦ (hx₁ i).symm.trans
      (hx₂ ⟨i.1, lt_of_lt_of_le i.2 hle⟩)).symm
  · refine ⟨⟨m₁, b₁⟩, ?_⟩
    rw [Set.inter_comm]
    exact (cantorCyl_inter_of_le hle b₂ b₁ fun i ↦ (hx₂ i).symm.trans
      (hx₁ ⟨i.1, lt_of_lt_of_le i.2 hle⟩)).symm

private lemma cantor_measurableSpace_eq_generateFrom_cyl :
    (inferInstance : MeasurableSpace CantorSpace) = MeasurableSpace.generateFrom cantorCylSet := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [BorelSpace.measurable_eq (α := CantorSpace)]
    change borel CantorSpace ≤ MeasurableSpace.generateFrom cantorCylSet
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    change IsOpen U at hU
    have hU_eq : U = ⋃ p ∈ {p : Σ m : ℕ, (Fin m → Bool) | cantorCyl p.1 p.2 ⊆ U},
        cantorCyl p.1 p.2 := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hxU
        rw [isOpen_pi_iff] at hU
        obtain ⟨I, t, ht, hI_sub⟩ := hU x hxU
        let m : ℕ := I.sup (· + 1)
        refine ⟨⟨m, fun i ↦ x i.1⟩, ?_, fun i ↦ rfl⟩
        intro y hy
        refine hI_sub fun i hi ↦ ?_
        have him : i < m :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup (f := (· + 1)) hi)
        have heq : y i = x i := hy ⟨i, him⟩
        rw [heq]
        exact (ht i hi).2
      · rintro ⟨_, hsub, hx⟩
        exact hsub hx
    rw [hU_eq]
    refine MeasurableSet.biUnion (Set.to_countable _) fun p _ ↦ ?_
    exact MeasurableSpace.measurableSet_generateFrom ⟨p, rfl⟩
  · rintro _ ⟨⟨m, b⟩, rfl⟩
    exact (isClopen_cantorCyl m b).isOpen.measurableSet

lemma ae_eq_of_forall_cantorCyl_setIntegral_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    {f g : CantorSpace → E} (hf : Integrable f μ) (hg : Integrable g μ)
    (hcyl : ∀ (m : ℕ) (b : Fin m → Bool),
      ∫ x in cantorCyl m b, f x ∂μ = ∫ x in cantorCyl m b, g x ∂μ) :
    f =ᵐ[μ] g := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ ↦ hf.integrableOn) (fun s _ _ ↦ hg.integrableOn) ?_
  intro s hs _
  refine MeasurableSpace.induction_on_inter cantor_measurableSpace_eq_generateFrom_cyl
    isPiSystem_cantorCylSet ?_ ?_ ?_ ?_ s hs
  · simp
  · rintro t ⟨⟨m, b⟩, rfl⟩
    exact hcyl m b
  · intro t ht hteq
    rw [setIntegral_compl ht hf, setIntegral_compl ht hg, hteq]
    have huniv : Set.univ = cantorCyl 0 (Fin.elim0 : Fin 0 → Bool) := by
      ext x; simp [cantorCyl]
    have hint_univ : ∫ x, f x ∂μ = ∫ x, g x ∂μ := by
      rw [← setIntegral_univ, ← setIntegral_univ (f := g), huniv]
      exact hcyl 0 Fin.elim0
    rw [hint_univ]
  · intro F hF_disj hF_meas hF_eq
    rw [integral_iUnion hF_meas hF_disj hf.integrableOn,
      integral_iUnion hF_meas hF_disj hg.integrableOn]
    exact tsum_congr hF_eq

private lemma cantorCylLambda_add_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (u v : H) (f : C_c(CantorSpace, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    cantorCylLambda z hz hcomm (u + v) f ≤
      2 * cantorCylLambda z hz hcomm u f + 2 * cantorCylLambda z hz hcomm v f := by
  have hterm : ∀ m : ℕ, cylApproxSum z (u + v) m f ≤
      2 * cylApproxSum z u m f + 2 * cylApproxSum z v m f := fun m ↦ by
    dsimp only [cylApproxSum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hnorm : ‖cylProj z m b (u + v)‖ ^ 2 ≤
        2 * ‖cylProj z m b u‖ ^ 2 + 2 * ‖cylProj z m b v‖ ^ 2 := by
      rw [map_add]
      have htri : ‖cylProj z m b u + cylProj z m b v‖ ≤
          ‖cylProj z m b u‖ + ‖cylProj z m b v‖ := norm_add_le _ _
      have hsq : ‖cylProj z m b u + cylProj z m b v‖ ^ 2 ≤
          (‖cylProj z m b u‖ + ‖cylProj z m b v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖cylProj z m b u‖ - ‖cylProj z m b v‖)]
    calc f (cylRep b) * ‖cylProj z m b (u + v)‖ ^ 2
        ≤ f (cylRep b) * (2 * ‖cylProj z m b u‖ ^ 2 + 2 * ‖cylProj z m b v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm (hf _)
      _ = 2 * (f (cylRep b) * ‖cylProj z m b u‖ ^ 2) +
            2 * (f (cylRep b) * ‖cylProj z m b v‖ ^ 2) := by ring
  dsimp only [cantorCylLambda]
  change limUnder atTop (fun m ↦ cylApproxSum z (u + v) m f) ≤
    2 * limUnder atTop (fun m ↦ cylApproxSum z u m f) +
      2 * limUnder atTop (fun m ↦ cylApproxSum z v m f)
  exact le_of_tendsto_of_tendsto
    (cylApproxSum_cauchySeq z hz hcomm (u + v) f).tendsto_limUnder
    ((tendsto_const_nhds.mul (cylApproxSum_cauchySeq z hz hcomm u f).tendsto_limUnder).add
      (tendsto_const_nhds.mul (cylApproxSum_cauchySeq z hz hcomm v f).tendsto_limUnder))
    (Eventually.of_forall hterm)

lemma cantorMeasure_add_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (u v : H) (S : Set CantorSpace) :
    cantorMeasure z hz hcomm (u + v) S ≤
      2 * cantorMeasure z hz hcomm u S + 2 * cantorMeasure z hz hcomm v S := by
  let μuv := cantorMeasure z hz hcomm (u + v)
  let μu := cantorMeasure z hz hcomm u
  let μv := cantorMeasure z hz hcomm v
  have : IsFiniteMeasure μuv := isFiniteMeasure_cantorMeasure z hz hcomm (u + v)
  have : IsFiniteMeasure μu := isFiniteMeasure_cantorMeasure z hz hcomm u
  have : IsFiniteMeasure μv := isFiniteMeasure_cantorMeasure z hz hcomm v
  have hcomp : ∀ K : Set CantorSpace, IsCompact K →
      μuv K ≤ 2 * μu K + 2 * μv K := fun K hK ↦ by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨Vu, hKVu, hVu_open, hVu_le⟩ := K.exists_isOpen_le_add μu
      (ne_of_gt (ENNReal.div_pos (ENNReal.coe_lt_coe.mpr hε).ne' (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)))
    obtain ⟨Vv, hKVv, hVv_open, hVv_le⟩ := K.exists_isOpen_le_add μv
      (ne_of_gt (ENNReal.div_pos (ENNReal.coe_lt_coe.mpr hε).ne' (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)))
    let V := Vu ∩ Vv
    have hKV : K ⊆ V := Set.subset_inter hKVu hKVv
    have hV_open : IsOpen V := hVu_open.inter hVv_open
    obtain ⟨f0, hf1, hf2, hf3⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hV_open hKV
    let f : C_c(CantorSpace, ℝ) := ⟨f0, hasCompactSupport_def.mpr hf2⟩
    have hfV (x : CantorSpace) : f x ≤ V.indicator 1 x := by
      by_cases hx : x ∈ tsupport f
      · rw [Set.indicator_of_mem (hf3.1 hx), Pi.one_apply]
        exact (hf3.2 x).2
      · rw [image_eq_zero_of_notMem_tsupport hx]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hfK (x : CantorSpace) : K.indicator 1 x ≤ f x := by
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        exact (hf1 hx).ge
      · rw [Set.indicator_of_notMem hx]
        exact (hf3.2 x).1
    have hint1 : μuv.real K ≤ ∫ x, f x ∂μuv := by
      rw [← integral_indicator_one hK.measurableSet]
      exact integral_mono ((continuousOn_const.integrableOn_compact hK).integrable_indicator
        hK.measurableSet) f.integrable hfK
    have hintu : ∫ x, f x ∂μu ≤ μu.real V := by
      rw [← integral_indicator_one hV_open.measurableSet]
      exact integral_mono f.integrable
        (IntegrableOn.integrable_indicator integrableOn_const hV_open.measurableSet) hfV
    have hintv : ∫ x, f x ∂μv ≤ μv.real V := by
      rw [← integral_indicator_one hV_open.measurableSet]
      exact integral_mono f.integrable
        (IntegrableOn.integrable_indicator integrableOn_const hV_open.measurableSet) hfV
    have hlam := cantorCylLambda_add_le z hz hcomm u v f fun x ↦ (hf3.2 x).1
    rw [← RealRMK.integral_rieszMeasure, ← RealRMK.integral_rieszMeasure,
      ← RealRMK.integral_rieszMeasure] at hlam
    have hreal : μuv.real K ≤ 2 * μu.real V + 2 * μv.real V :=
      hint1.trans (hlam.trans (add_le_add (mul_le_mul_of_nonneg_left hintu (by norm_num))
        (mul_le_mul_of_nonneg_left hintv (by norm_num))))
    have henn : μuv K ≤ 2 * μu V + 2 * μv V := by
      rw [← ENNReal.ofReal_toReal (measure_lt_top μuv K).ne,
        ← ENNReal.ofReal_toReal (measure_lt_top μu V).ne,
        ← ENNReal.ofReal_toReal (measure_lt_top μv V).ne,
        ← measureReal_def, ← measureReal_def, ← measureReal_def,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hVu : μu V ≤ μu K + ↑ε / 4 := (measure_mono Set.inter_subset_left).trans hVu_le
    have hVv : μv V ≤ μv K + ↑ε / 4 := (measure_mono Set.inter_subset_right).trans hVv_le
    refine henn.trans ((add_le_add (mul_le_mul_right hVu 2) (mul_le_mul_right hVv 2)).trans ?_)
    have hquarter : (2 : ℝ≥0∞) * (↑ε / 4) + 2 * (↑ε / 4) = ↑ε := by
      rw [← mul_add, ← two_mul, ← mul_assoc]
      norm_num
      exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
    calc 2 * (μu K + ↑ε / 4) + 2 * (μv K + ↑ε / 4)
        = (2 * μu K + 2 * μv K) + (2 * (↑ε / 4) + 2 * (↑ε / 4)) := by ring
      _ ≤ 2 * μu K + 2 * μv K + ↑ε := by rw [hquarter]
  have hopen : ∀ U : Set CantorSpace, IsOpen U → μuv U ≤ 2 * μu U + 2 * μv U := fun U hU ↦ by
    rw [hU.measure_eq_iSup_isCompact (μ := μuv)]
    refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
    exact (hcomp K hK).trans (add_le_add (mul_le_mul_right (measure_mono hKU) 2)
      (mul_le_mul_right (measure_mono hKU) 2))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨Uu, hSUu, hUu_open, hUu_le⟩ := S.exists_isOpen_le_add μu
    (ne_of_gt (ENNReal.div_pos (ENNReal.coe_lt_coe.mpr hε).ne' (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)))
  obtain ⟨Uv, hSUv, hUv_open, hUv_le⟩ := S.exists_isOpen_le_add μv
    (ne_of_gt (ENNReal.div_pos (ENNReal.coe_lt_coe.mpr hε).ne' (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)))
  let U := Uu ∩ Uv
  have hSU : S ⊆ U := Set.subset_inter hSUu hSUv
  have hU_open : IsOpen U := hUu_open.inter hUv_open
  have hUu : μu U ≤ μu S + ↑ε / 4 := (measure_mono Set.inter_subset_left).trans hUu_le
  have hUv : μv U ≤ μv S + ↑ε / 4 := (measure_mono Set.inter_subset_right).trans hUv_le
  refine (measure_mono hSU).trans ((hopen U hU_open).trans ?_)
  refine (add_le_add (mul_le_mul_right hUu 2) (mul_le_mul_right hUv 2)).trans ?_
  have hquarter : (2 : ℝ≥0∞) * (↑ε / 4) + 2 * (↑ε / 4) = ↑ε := by
    rw [← mul_add, ← two_mul, ← mul_assoc]
    norm_num
    exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  calc 2 * (μu S + ↑ε / 4) + 2 * (μv S + ↑ε / 4)
      = (2 * μu S + 2 * μv S) + (2 * (↑ε / 4) + 2 * (↑ε / 4)) := by ring
    _ ≤ 2 * cantorMeasure z hz hcomm u S + 2 * cantorMeasure z hz hcomm v S + ↑ε := by
        rw [hquarter]

lemma cantorMeasure_smul_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (c : ℂ) (u : H) (S : Set CantorSpace) :
    cantorMeasure z hz hcomm (c • u) S ≤
      ENNReal.ofReal (‖c‖ ^ 2) * cantorMeasure z hz hcomm u S := by
  have hc_eq : c • u = (c • (1 : H →L[ℂ] H)) u := by simp
  rw [hc_eq]
  refine (cantorMeasure_le_of_comm z hz hcomm u (c • (1 : H →L[ℂ] H))
    (fun n ↦ by simp) S).trans ?_
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
  have hnorm : ‖c • (1 : H →L[ℂ] H)‖ ≤ ‖c‖ :=
    (ContinuousLinearMap.opNorm_smul_le c 1).trans
      (mul_le_of_le_one_right (norm_nonneg c) ContinuousLinearMap.norm_id_le)
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

lemma cantorMeasure_ac_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    {μ : Measure CantorSpace} {u v : H}
    (hu : cantorMeasure z hz hcomm u ≪ μ)
    (hv : cantorMeasure z hz hcomm v ≪ μ) :
    cantorMeasure z hz hcomm (u + v) ≪ μ := by
  intro S hS
  have hle := cantorMeasure_add_le z hz hcomm u v S
  rw [hu hS, hv hS, mul_zero, add_zero] at hle
  exact le_zero_iff.mp hle

lemma cantorMeasure_ac_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    {μ : Measure CantorSpace} (c : ℂ) {u : H}
    (hu : cantorMeasure z hz hcomm u ≪ μ) :
    cantorMeasure z hz hcomm (c • u) ≪ μ := by
  intro S hS
  have hle := cantorMeasure_smul_le z hz hcomm c u S
  rw [hu hS, mul_zero] at hle
  exact le_zero_iff.mp hle

/-- Real Radon-Nikodym density of `cantorMeasure z hz hcomm w` with respect to a reference
Borel measure `μ`. -/
noncomputable def cantorRealDensity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (μ : Measure CantorSpace) (w : H) (x : CantorSpace) : ℝ :=
  ((cantorMeasure z hz hcomm w).rnDeriv μ x).toReal

theorem cantorRealDensity_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (μ : Measure CantorSpace) (w : H) (x : CantorSpace) :
    cantorRealDensity z hz hcomm μ w x =
      ((cantorMeasure z hz hcomm w).rnDeriv μ x).toReal := rfl

lemma cantorRealDensity_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (μ : Measure CantorSpace) (w : H) (x : CantorSpace) :
    0 ≤ cantorRealDensity z hz hcomm μ w x :=
  ENNReal.toReal_nonneg

lemma integrable_cantorRealDensity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    (w : H) (hw : cantorMeasure z hz hcomm w ≪ μ) :
    Integrable (cantorRealDensity z hz hcomm μ w) μ := by
  have : IsFiniteMeasure (cantorMeasure z hz hcomm w) :=
    isFiniteMeasure_cantorMeasure z hz hcomm w
  have h1 : Integrable (fun _ : CantorSpace ↦ (1 : ℝ)) (cantorMeasure z hz hcomm w) :=
    integrable_const 1
  have h2 := (integrable_toReal_rnDeriv_mul_iff hw).mpr h1
  change Integrable (fun x ↦ ((cantorMeasure z hz hcomm w).rnDeriv μ x).toReal) μ
  simpa only [mul_one] using h2

lemma setIntegral_cantorRealDensity_cyl {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    (w : H) (hw : cantorMeasure z hz hcomm w ≪ μ)
    (m : ℕ) (b : Fin m → Bool) :
    ∫ x in cantorCyl m b, cantorRealDensity z hz hcomm μ w x ∂μ = ‖cylProj z m b w‖ ^ 2 := by
  have : IsFiniteMeasure (cantorMeasure z hz hcomm w) :=
    isFiniteMeasure_cantorMeasure z hz hcomm w
  have hint := setIntegral_toReal_rnDeriv_mul hw (f := fun _ ↦ (1 : ℝ))
    (isClopen_cantorCyl m b).isOpen.measurableSet
  simp only [mul_one] at hint
  change ∫ x in cantorCyl m b, ((cantorMeasure z hz hcomm w).rnDeriv μ x).toReal ∂μ = _
  rw [hint, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    cantorMeasure_cantorCyl, ENNReal.toReal_ofReal (sq_nonneg _)]

lemma cantorRealDensity_le_of_comm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    (w : H) (hw : cantorMeasure z hz hcomm w ≪ μ)
    (a : H →L[ℂ] H) (ha : ∀ n, a * z n = z n * a) :
    cantorRealDensity z hz hcomm μ (a w) ≤ᵐ[μ]
      fun x ↦ ‖a‖ ^ 2 * cantorRealDensity z hz hcomm μ w x := by
  have haw : cantorMeasure z hz hcomm (a w) ≪ μ :=
    (cantorMeasure_ac_of_comm z hz hcomm w a ha).trans hw
  have h1 := integrable_cantorRealDensity z hz hcomm (a w) haw
  have h2 := (integrable_cantorRealDensity z hz hcomm w hw).const_mul (‖a‖ ^ 2)
  refine ae_le_of_forall_setIntegral_le h1 h2 fun s hs _ ↦ ?_
  have : IsFiniteMeasure (cantorMeasure z hz hcomm (a w)) :=
    isFiniteMeasure_cantorMeasure z hz hcomm (a w)
  have : IsFiniteMeasure (cantorMeasure z hz hcomm w) :=
    isFiniteMeasure_cantorMeasure z hz hcomm w
  have hint1 := setIntegral_toReal_rnDeriv_mul haw (f := fun _ ↦ (1 : ℝ)) hs
  have hint2 := setIntegral_toReal_rnDeriv_mul hw (f := fun _ ↦ (1 : ℝ)) hs
  simp only [mul_one] at hint1 hint2
  change ∫ x in s, ((cantorMeasure z hz hcomm (a w)).rnDeriv μ x).toReal ∂μ ≤
    ∫ x in s, ‖a‖ ^ 2 * ((cantorMeasure z hz hcomm w).rnDeriv μ x).toReal ∂μ
  rw [integral_const_mul]
  rw [hint1, hint2, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one, measureReal_def, measureReal_def]
  have hle := cantorMeasure_le_of_comm z hz hcomm w a ha s
  have hfin2 : cantorMeasure z hz hcomm w s ≠ ⊤ :=
    (measure_lt_top _ s).ne
  have hmul_ne : ENNReal.ofReal (‖a‖ ^ 2) * cantorMeasure z hz hcomm w s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2
  calc (cantorMeasure z hz hcomm (a w) s).toReal
      ≤ (ENNReal.ofReal (‖a‖ ^ 2) * cantorMeasure z hz hcomm w s).toReal :=
        ENNReal.toReal_mono hmul_ne hle
    _ = ‖a‖ ^ 2 * (cantorMeasure z hz hcomm w s).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Complex Radon-Nikodym fiber inner product `(u, v) ↦ ⟪u, v⟫_x` induced by polarization of
`cantorRealDensity` with respect to a reference finite Borel measure `μ`. -/
noncomputable def fiberDensity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    (μ : Measure CantorSpace) (u v : H) (x : CantorSpace) : ℂ :=
  (((cantorRealDensity z hz hcomm μ (u + v) x -
      cantorRealDensity z hz hcomm μ (u - v) x : ℝ) : ℂ) +
    Complex.I * ((cantorRealDensity z hz hcomm μ (u - Complex.I • v) x -
      cantorRealDensity z hz hcomm μ (u + Complex.I • v) x : ℝ) : ℂ)) / 4

private lemma complex_inner_polarization {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (u v : E) :
    (((‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * ((‖u - Complex.I • v‖ ^ 2 - ‖u + Complex.I • v‖ ^ 2 : ℝ) : ℂ)) / 4 =
      ⟪u, v⟫_ℂ := by
  have hin : ∀ w : E, (‖w‖ : ℂ) ^ 2 = ⟪w, w⟫_ℂ := fun w ↦
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w).symm
  have hsq : ∀ x y : E, (‖x + y‖ : ℂ) ^ 2 =
      (‖x‖ : ℂ) ^ 2 + ⟪x, y⟫_ℂ + ⟪y, x⟫_ℂ + (‖y‖ : ℂ) ^ 2 := fun x y ↦ by
    rw [hin (x + y), hin x, hin y, inner_add_left, inner_add_right, inner_add_right]
    ring
  have hsq_sub : ∀ x y : E, (‖x - y‖ : ℂ) ^ 2 =
      (‖x‖ : ℂ) ^ 2 - ⟪x, y⟫_ℂ - ⟪y, x⟫_ℂ + (‖y‖ : ℂ) ^ 2 := fun x y ↦ by
    have h := hsq x (-y)
    simpa [sub_eq_add_neg] using h
  have h1 : (((‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 : ℝ) : ℂ)) = 2 * (⟪u, v⟫_ℂ + ⟪v, u⟫_ℂ) := by
    push_cast
    rw [hsq u v, hsq_sub u v]
    ring
  have h2 : (((‖u - Complex.I • v‖ ^ 2 - ‖u + Complex.I • v‖ ^ 2 : ℝ) : ℂ)) =
      -2 * (Complex.I * ⟪u, v⟫_ℂ - Complex.I * ⟪v, u⟫_ℂ) := by
    push_cast
    rw [hsq_sub u (Complex.I • v), hsq u (Complex.I • v), inner_smul_right, inner_smul_left]
    simp only [Complex.conj_I]
    ring
  rw [h1, h2]
  calc (2 * (⟪u, v⟫_ℂ + ⟪v, u⟫_ℂ) +
        Complex.I * (-2 * (Complex.I * ⟪u, v⟫_ℂ - Complex.I * ⟪v, u⟫_ℂ))) / 4
      = (2 * ⟪u, v⟫_ℂ + 2 * ⟪v, u⟫_ℂ - 2 * (Complex.I * Complex.I) * ⟪u, v⟫_ℂ +
          2 * (Complex.I * Complex.I) * ⟪v, u⟫_ℂ) / 4 := by ring
    _ = ⟪u, v⟫_ℂ := by rw [Complex.I_mul_I]; ring

lemma integrable_fiberDensity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    {u v : H} (hu : cantorMeasure z hz hcomm u ≪ μ)
    (hv : cantorMeasure z hz hcomm v ≪ μ) :
    Integrable (fiberDensity z hz hcomm μ u v) μ := by
  have hnegv : cantorMeasure z hz hcomm (-v) ≪ μ := by
    simpa using cantorMeasure_ac_smul z hz hcomm (-1 : ℂ) hv
  have hIv : cantorMeasure z hz hcomm (Complex.I • v) ≪ μ :=
    cantorMeasure_ac_smul z hz hcomm Complex.I hv
  have hnIv : cantorMeasure z hz hcomm (-(Complex.I • v)) ≪ μ := by
    simpa using cantorMeasure_ac_smul z hz hcomm (-Complex.I) hv
  have h1 := (integrable_cantorRealDensity z hz hcomm (u + v)
    (cantorMeasure_ac_add z hz hcomm hu hv)).sub
    (integrable_cantorRealDensity z hz hcomm (u - v)
      (by simpa [sub_eq_add_neg] using cantorMeasure_ac_add z hz hcomm hu hnegv))
  have h2 := (integrable_cantorRealDensity z hz hcomm (u - Complex.I • v)
    (by simpa [sub_eq_add_neg] using cantorMeasure_ac_add z hz hcomm hu hnIv)).sub
    (integrable_cantorRealDensity z hz hcomm (u + Complex.I • v)
      (cantorMeasure_ac_add z hz hcomm hu hIv))
  have hc1 := Complex.ofRealCLM.integrable_comp h1
  have hc2 := (Complex.ofRealCLM.integrable_comp h2).const_mul Complex.I
  exact (hc1.add hc2).div_const 4

lemma setIntegral_fiberDensity_cyl {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    {u v : H} (hu : cantorMeasure z hz hcomm u ≪ μ)
    (hv : cantorMeasure z hz hcomm v ≪ μ)
    (m : ℕ) (b : Fin m → Bool) :
    ∫ x in cantorCyl m b, fiberDensity z hz hcomm μ u v x ∂μ =
      ⟪cylProj z m b u, cylProj z m b v⟫_ℂ := by
  have hnegv : cantorMeasure z hz hcomm (-v) ≪ μ := by
    simpa using cantorMeasure_ac_smul z hz hcomm (-1 : ℂ) hv
  have hIv : cantorMeasure z hz hcomm (Complex.I • v) ≪ μ :=
    cantorMeasure_ac_smul z hz hcomm Complex.I hv
  have hnIv : cantorMeasure z hz hcomm (-(Complex.I • v)) ≪ μ := by
    simpa using cantorMeasure_ac_smul z hz hcomm (-Complex.I) hv
  have hi_add := (integrable_cantorRealDensity z hz hcomm (u + v)
    (cantorMeasure_ac_add z hz hcomm hu hv)).integrableOn (s := cantorCyl m b)
  have hi_sub := (integrable_cantorRealDensity z hz hcomm (u - v)
    (by simpa [sub_eq_add_neg] using cantorMeasure_ac_add z hz hcomm hu hnegv)).integrableOn
    (s := cantorCyl m b)
  have hi_subI := (integrable_cantorRealDensity z hz hcomm (u - Complex.I • v)
    (by simpa [sub_eq_add_neg] using cantorMeasure_ac_add z hz hcomm hu hnIv)).integrableOn
    (s := cantorCyl m b)
  have hi_addI := (integrable_cantorRealDensity z hz hcomm (u + Complex.I • v)
    (cantorMeasure_ac_add z hz hcomm hu hIv)).integrableOn (s := cantorCyl m b)
  have hr1 : ∫ x in cantorCyl m b,
      ((cantorRealDensity z hz hcomm μ (u + v) x -
        cantorRealDensity z hz hcomm μ (u - v) x : ℝ) : ℂ) ∂μ =
      ((‖cylProj z m b (u + v)‖ ^ 2 - ‖cylProj z m b (u - v)‖ ^ 2 : ℝ) : ℂ) := by
    rw [integral_complex_ofReal (f := fun x ↦
        cantorRealDensity z hz hcomm μ (u + v) x - cantorRealDensity z hz hcomm μ (u - v) x),
      integral_sub hi_add hi_sub,
      setIntegral_cantorRealDensity_cyl z hz hcomm (u + v)
        (cantorMeasure_ac_add z hz hcomm hu hv) m b,
      setIntegral_cantorRealDensity_cyl z hz hcomm (u - v)
        (by simpa [sub_eq_add_neg] using cantorMeasure_ac_add z hz hcomm hu hnegv) m b]
  have hr2 : ∫ x in cantorCyl m b,
      ((cantorRealDensity z hz hcomm μ (u - Complex.I • v) x -
        cantorRealDensity z hz hcomm μ (u + Complex.I • v) x : ℝ) : ℂ) ∂μ =
      ((‖cylProj z m b (u - Complex.I • v)‖ ^ 2 -
        ‖cylProj z m b (u + Complex.I • v)‖ ^ 2 : ℝ) : ℂ) := by
    rw [integral_complex_ofReal (f := fun x ↦
        cantorRealDensity z hz hcomm μ (u - Complex.I • v) x -
          cantorRealDensity z hz hcomm μ (u + Complex.I • v) x),
      integral_sub hi_subI hi_addI,
      setIntegral_cantorRealDensity_cyl z hz hcomm (u - Complex.I • v)
        (by simpa [sub_eq_add_neg] using cantorMeasure_ac_add z hz hcomm hu hnIv) m b,
      setIntegral_cantorRealDensity_cyl z hz hcomm (u + Complex.I • v)
        (cantorMeasure_ac_add z hz hcomm hu hIv) m b]
  have hc1 : Integrable (fun x ↦
      ((cantorRealDensity z hz hcomm μ (u + v) x -
        cantorRealDensity z hz hcomm μ (u - v) x : ℝ) : ℂ)) (μ.restrict (cantorCyl m b)) :=
    Complex.ofRealCLM.integrable_comp (hi_add.sub hi_sub)
  have hc2 : Integrable (fun x ↦ Complex.I *
      ((cantorRealDensity z hz hcomm μ (u - Complex.I • v) x -
        cantorRealDensity z hz hcomm μ (u + Complex.I • v) x : ℝ) : ℂ))
      (μ.restrict (cantorCyl m b)) :=
    (Complex.ofRealCLM.integrable_comp (hi_subI.sub hi_addI)).const_mul Complex.I
  change ∫ x in cantorCyl m b,
    (((cantorRealDensity z hz hcomm μ (u + v) x -
        cantorRealDensity z hz hcomm μ (u - v) x : ℝ) : ℂ) +
      Complex.I * ((cantorRealDensity z hz hcomm μ (u - Complex.I • v) x -
        cantorRealDensity z hz hcomm μ (u + Complex.I • v) x : ℝ) : ℂ)) / 4 ∂μ = _
  rw [integral_div, integral_add hc1 hc2, integral_const_mul, hr1, hr2]
  simp only [map_add, map_sub, map_smul]
  exact complex_inner_polarization (cylProj z m b u) (cylProj z m b v)

lemma fiberDensity_add_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    {u v₁ v₂ : H} (hu : cantorMeasure z hz hcomm u ≪ μ)
    (hv₁ : cantorMeasure z hz hcomm v₁ ≪ μ)
    (hv₂ : cantorMeasure z hz hcomm v₂ ≪ μ) :
    fiberDensity z hz hcomm μ u (v₁ + v₂) =ᵐ[μ]
      fun x ↦ fiberDensity z hz hcomm μ u v₁ x + fiberDensity z hz hcomm μ u v₂ x := by
  have hv12 : cantorMeasure z hz hcomm (v₁ + v₂) ≪ μ := cantorMeasure_ac_add z hz hcomm hv₁ hv₂
  refine ae_eq_of_forall_cantorCyl_setIntegral_eq
    (integrable_fiberDensity z hz hcomm hu hv12)
    ((integrable_fiberDensity z hz hcomm hu hv₁).add (integrable_fiberDensity z hz hcomm hu hv₂))
    fun m b ↦ ?_
  rw [integral_add (integrable_fiberDensity z hz hcomm hu hv₁).integrableOn
      (integrable_fiberDensity z hz hcomm hu hv₂).integrableOn,
    setIntegral_fiberDensity_cyl z hz hcomm hu hv12 m b,
    setIntegral_fiberDensity_cyl z hz hcomm hu hv₁ m b,
    setIntegral_fiberDensity_cyl z hz hcomm hu hv₂ m b, map_add, inner_add_right]

lemma fiberDensity_smul_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    {u v : H} (c : ℂ) (hu : cantorMeasure z hz hcomm u ≪ μ)
    (hv : cantorMeasure z hz hcomm v ≪ μ) :
    fiberDensity z hz hcomm μ u (c • v) =ᵐ[μ]
      fun x ↦ c * fiberDensity z hz hcomm μ u v x := by
  have hcv : cantorMeasure z hz hcomm (c • v) ≪ μ := cantorMeasure_ac_smul z hz hcomm c hv
  refine ae_eq_of_forall_cantorCyl_setIntegral_eq
    (integrable_fiberDensity z hz hcomm hu hcv)
    ((integrable_fiberDensity z hz hcomm hu hv).const_mul c)
    fun m b ↦ ?_
  rw [integral_const_mul, setIntegral_fiberDensity_cyl z hz hcomm hu hcv m b,
    setIntegral_fiberDensity_cyl z hz hcomm hu hv m b, map_smul, inner_smul_right]

lemma fiberDensity_conj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    {u v : H} (hu : cantorMeasure z hz hcomm u ≪ μ)
    (hv : cantorMeasure z hz hcomm v ≪ μ) :
    fiberDensity z hz hcomm μ u v =ᵐ[μ]
      fun x ↦ star (fiberDensity z hz hcomm μ v u x) := by
  have hconj : Integrable (fun x ↦ star (fiberDensity z hz hcomm μ v u x)) μ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (integrable_fiberDensity z hz hcomm hv hu)
  refine ae_eq_of_forall_cantorCyl_setIntegral_eq
    (integrable_fiberDensity z hz hcomm hu hv) hconj fun m b ↦ ?_
  have hcomp := ContinuousLinearMap.integral_comp_comm (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    ((integrable_fiberDensity z hz hcomm hv hu).integrableOn (s := cantorCyl m b))
  have hstar : (fun x ↦ star (fiberDensity z hz hcomm μ v u x)) =
      fun x ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) (fiberDensity z hz hcomm μ v u x) := rfl
  rw [hstar, hcomp, setIntegral_fiberDensity_cyl z hz hcomm hu hv m b,
    setIntegral_fiberDensity_cyl z hz hcomm hv hu m b]
  exact (inner_conj_symm _ _).symm

lemma fiberDensity_self_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    {u : H} (hu : cantorMeasure z hz hcomm u ≪ μ) :
    fiberDensity z hz hcomm μ u u =ᵐ[μ]
      fun x ↦ (cantorRealDensity z hz hcomm μ u x : ℂ) := by
  have hc : Integrable (fun x ↦ (cantorRealDensity z hz hcomm μ u x : ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp (integrable_cantorRealDensity z hz hcomm u hu)
  refine ae_eq_of_forall_cantorCyl_setIntegral_eq
    (integrable_fiberDensity z hz hcomm hu hu) hc fun m b ↦ ?_
  rw [integral_complex_ofReal (f := cantorRealDensity z hz hcomm μ u)]
  rw [setIntegral_fiberDensity_cyl z hz hcomm hu hu m b,
    setIntegral_cantorRealDensity_cyl z hz hcomm u hu m b, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

lemma cylProj_comm_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (a : H →L[ℂ] H) (ha : ∀ n, a * z n = z n * a) :
    ∀ n, ContinuousLinearMap.adjoint a * z n = z n * ContinuousLinearMap.adjoint a := by
  intro n
  have h1 : star (z n * a) = star (a * z n) := congrArg star (ha n).symm
  change star a * z n = z n * star a
  simpa [star_mul, (hz n).isSelfAdjoint.star_eq] using h1

lemma fiberDensity_comm_op {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    {u v : H} (hu : cantorMeasure z hz hcomm u ≪ μ)
    (hv : cantorMeasure z hz hcomm v ≪ μ)
    (a : H →L[ℂ] H) (ha : ∀ n, a * z n = z n * a) :
    fiberDensity z hz hcomm μ (a u) v =ᵐ[μ]
      fiberDensity z hz hcomm μ u (ContinuousLinearMap.adjoint a v) := by
  have hau : cantorMeasure z hz hcomm (a u) ≪ μ :=
    (cantorMeasure_ac_of_comm z hz hcomm u a ha).trans hu
  have hadj_v : cantorMeasure z hz hcomm (ContinuousLinearMap.adjoint a v) ≪ μ :=
    (cantorMeasure_ac_of_comm z hz hcomm v (ContinuousLinearMap.adjoint a)
      (cylProj_comm_adjoint z hz a ha)).trans hv
  refine ae_eq_of_forall_cantorCyl_setIntegral_eq
    (integrable_fiberDensity z hz hcomm hau hv)
    (integrable_fiberDensity z hz hcomm hu hadj_v) fun m b ↦ ?_
  rw [setIntegral_fiberDensity_cyl z hz hcomm hau hv m b,
    setIntegral_fiberDensity_cyl z hz hcomm hu hadj_v m b]
  have hc1 := cylProj_comm_op z a ha m b
  have hc2 := cylProj_comm_op z (ContinuousLinearMap.adjoint a) (cylProj_comm_adjoint z hz a ha) m b
  have h1 : cylProj z m b (a u) = a (cylProj z m b u) :=
    congrArg (fun T : H →L[ℂ] H ↦ T u) hc1.symm
  have h2 : cylProj z m b (ContinuousLinearMap.adjoint a v) =
      ContinuousLinearMap.adjoint a (cylProj z m b v) :=
    congrArg (fun T : H →L[ℂ] H ↦ T v) hc2.symm
  rw [h1, h2, ContinuousLinearMap.adjoint_inner_right]

private lemma complex_cauchy_schwarz_of_rat_quad {a b : ℝ} {z : ℂ}
    (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hq : ∀ r : ℚ × ℚ, 0 ≤ ‖(r.1 : ℂ) + Complex.I * (r.2 : ℂ)‖ ^ 2 * a +
      2 * ((star ((r.1 : ℂ) + Complex.I * (r.2 : ℂ)) * z).re) + b) :
    ‖z‖ ^ 2 ≤ a * b := by
  let P : ℂ → ℝ := fun t ↦ ‖t‖ ^ 2 * a + 2 * ((star t * z).re) + b
  have hP_cont : Continuous P := by
    refine ((continuous_norm.pow 2).mul continuous_const).add ?_ |>.add continuous_const
    exact continuous_const.mul (Complex.continuous_re.comp
      ((Complex.continuous_conj.comp continuous_id).mul continuous_const))
  have hP_dense : DenseRange (fun r : ℚ × ℚ ↦ (r.1 : ℂ) + Complex.I * (r.2 : ℂ)) := by
    rw [Metric.denseRange_iff]
    intro c ε hε
    obtain ⟨q₁, hq₁⟩ := exists_rat_btwn (show c.re - ε / 2 < c.re + ε / 2 by linarith)
    obtain ⟨q₂, hq₂⟩ := exists_rat_btwn (show c.im - ε / 2 < c.im + ε / 2 by linarith)
    refine ⟨(q₁, q₂), ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hre : ‖((q₁ : ℂ) + Complex.I * (q₂ : ℂ) - c).re‖ < ε / 2 := by
      simp [abs_lt]; constructor <;> linarith
    have him : ‖((q₁ : ℂ) + Complex.I * (q₂ : ℂ) - c).im‖ < ε / 2 := by
      simp [abs_lt]; constructor <;> linarith
    calc ‖(q₁ : ℂ) + Complex.I * (q₂ : ℂ) - c‖
        ≤ ‖((q₁ : ℂ) + Complex.I * (q₂ : ℂ) - c).re‖ +
            ‖((q₁ : ℂ) + Complex.I * (q₂ : ℂ) - c).im‖ := by
          simpa using Complex.norm_le_abs_re_add_abs_im ((q₁ : ℂ) + Complex.I * (q₂ : ℂ) - c)
      _ < ε / 2 + ε / 2 := add_lt_add hre him
      _ = ε := add_halves ε
  have hP_all : ∀ t : ℂ, 0 ≤ P t := fun t ↦ by
    have hcl : IsClosed {t : ℂ | 0 ≤ P t} := isClosed_le continuous_const hP_cont
    have hsub : Set.range (fun r : ℚ × ℚ ↦ (r.1 : ℂ) + Complex.I * (r.2 : ℂ)) ⊆
        {t : ℂ | 0 ≤ P t} := by
      rintro _ ⟨r, rfl⟩; exact hq r
    have hcl_sub := hcl.closure_subset_iff.mpr hsub
    rw [hP_dense.closure_eq] at hcl_sub
    exact hcl_sub (Set.mem_univ t)
  have hzz_eq : (star z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hz0 : z = 0 := by
      by_contra hzne
      have hzn : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzne)
      obtain ⟨N, hN⟩ := exists_nat_gt (b / (2 * ‖z‖ ^ 2))
      have hPN := hP_all (-(N : ℂ) * z)
      dsimp only [P] at hPN
      rw [mul_zero, zero_add] at hPN
      have hre : (star (-(N : ℂ) * z) * z).re = -(N : ℝ) * ‖z‖ ^ 2 := by
        have heq : star (-(N : ℂ) * z) * z = -(((N : ℝ) : ℂ) * (star z * z)) := by
          rw [star_mul]
          have hNconj : star (-(N : ℂ)) = -((N : ℝ) : ℂ) := by
            rw [Complex.star_def, map_neg, Complex.conj_natCast]; simp
          rw [hNconj]
          ring
        rw [heq, Complex.neg_re, Complex.re_ofReal_mul, hzz_eq]
        ring
      rw [hre] at hPN
      have hlt : b < 2 * (N : ℝ) * ‖z‖ ^ 2 := by
        have := (div_lt_iff₀ (by positivity : 0 < 2 * ‖z‖ ^ 2)).mp hN
        linarith
      linarith
    simp [hz0]
  · have hPt := hP_all (-(1 / (a : ℂ)) * z)
    dsimp only [P] at hPt
    have hn1 : ‖-(1 / (a : ℂ)) * z‖ ^ 2 * a = ‖z‖ ^ 2 / a := by
      rw [norm_mul, norm_neg, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha]
      field_simp [ha_pos.ne']
    have hn2 : (star (-(1 / (a : ℂ)) * z) * z).re = -(‖z‖ ^ 2 / a) := by
      have ha_conj : star (-(1 / (a : ℂ))) = ((-(1 / a) : ℝ) : ℂ) := by
        rw [Complex.star_def, map_neg, map_div₀, map_one, Complex.conj_ofReal]; simp
      rw [star_mul, ha_conj, mul_comm (star z), mul_assoc, Complex.re_ofReal_mul, hzz_eq]
      ring
    rw [hn1, hn2] at hPt
    have hdiv : ‖z‖ ^ 2 / a ≤ b := by linarith
    exact (div_le_iff₀ ha_pos).mp hdiv |>.trans_eq (mul_comm b a)

lemma fiberDensity_add_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    {u₁ u₂ v : H} (hu₁ : cantorMeasure z hz hcomm u₁ ≪ μ)
    (hu₂ : cantorMeasure z hz hcomm u₂ ≪ μ)
    (hv : cantorMeasure z hz hcomm v ≪ μ) :
    fiberDensity z hz hcomm μ (u₁ + u₂) v =ᵐ[μ]
      fun x ↦ fiberDensity z hz hcomm μ u₁ v x + fiberDensity z hz hcomm μ u₂ v x := by
  have hu12 : cantorMeasure z hz hcomm (u₁ + u₂) ≪ μ := cantorMeasure_ac_add z hz hcomm hu₁ hu₂
  filter_upwards [fiberDensity_conj z hz hcomm hu12 hv,
    fiberDensity_add_right z hz hcomm hv hu₁ hu₂,
    fiberDensity_conj z hz hcomm hu₁ hv, fiberDensity_conj z hz hcomm hu₂ hv] with x h1 h2 h3 h4
  rw [h1, h2, star_add, ← h3, ← h4]

lemma fiberDensity_smul_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    {u v : H} (c : ℂ) (hu : cantorMeasure z hz hcomm u ≪ μ)
    (hv : cantorMeasure z hz hcomm v ≪ μ) :
    fiberDensity z hz hcomm μ (c • u) v =ᵐ[μ]
      fun x ↦ star c * fiberDensity z hz hcomm μ u v x := by
  have hcu : cantorMeasure z hz hcomm (c • u) ≪ μ := cantorMeasure_ac_smul z hz hcomm c hu
  filter_upwards [fiberDensity_conj z hz hcomm hcu hv, fiberDensity_smul_right z hz hcomm c hv hu,
    fiberDensity_conj z hz hcomm hu hv] with x h1 h2 h3
  rw [h1, h2, star_mul', ← h3]

lemma fiberDensity_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i)
    {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    {u v : H} (hu : cantorMeasure z hz hcomm u ≪ μ)
    (hv : cantorMeasure z hz hcomm v ≪ μ) :
    ∀ᵐ x ∂μ, ‖fiberDensity z hz hcomm μ u v x‖ ^ 2 ≤
      cantorRealDensity z hz hcomm μ u x * cantorRealDensity z hz hcomm μ v x := by
  have hrat : ∀ r : ℚ × ℚ, ∀ᵐ x ∂μ,
      0 ≤ ‖(r.1 : ℂ) + Complex.I * (r.2 : ℂ)‖ ^ 2 * cantorRealDensity z hz hcomm μ u x +
        2 * ((star ((r.1 : ℂ) + Complex.I * (r.2 : ℂ)) * fiberDensity z hz hcomm μ u v x).re) +
        cantorRealDensity z hz hcomm μ v x := fun r ↦ by
    let c : ℂ := (r.1 : ℂ) + Complex.I * (r.2 : ℂ)
    have hcu : cantorMeasure z hz hcomm (c • u) ≪ μ := cantorMeasure_ac_smul z hz hcomm c hu
    have hcuv : cantorMeasure z hz hcomm (c • u + v) ≪ μ :=
      cantorMeasure_ac_add z hz hcomm hcu hv
    filter_upwards [fiberDensity_self_eq z hz hcomm hcuv,
      fiberDensity_add_right z hz hcomm hcuv hcu hv,
      fiberDensity_add_left z hz hcomm hcu hv hcu,
      fiberDensity_add_left z hz hcomm hcu hv hv,
      fiberDensity_smul_left z hz hcomm c hu hu,
      fiberDensity_smul_right z hz hcomm c hcu hu,
      fiberDensity_smul_left z hz hcomm c hu hv,
      fiberDensity_smul_right z hz hcomm c hv hu,
      fiberDensity_conj z hz hcomm hv hu,
      fiberDensity_self_eq z hz hcomm hu,
      fiberDensity_self_eq z hz hcomm hv]
      with x hs hr hl1 hl2 hsl1 hsr1 hsl2 hsr2 hconj hsu hsv
    have hpos : 0 ≤ (cantorRealDensity z hz hcomm μ (c • u + v) x : ℝ) :=
      cantorRealDensity_nonneg z hz hcomm μ (c • u + v) x
    have hlhs : (cantorRealDensity z hz hcomm μ (c • u + v) x : ℝ) =
        (fiberDensity z hz hcomm μ (c • u + v) (c • u + v) x).re := by
      rw [hs]; rfl
    rw [hlhs, hr, hl1, hl2, hsr1, hsl1, hsl2, hsr2, hsu, hsv, hconj] at hpos
    have h1 : (c * (star c * ↑(cantorRealDensity z hz hcomm μ u x))).re =
        ‖c‖ ^ 2 * cantorRealDensity z hz hcomm μ u x := by
      have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← mul_assoc, hcc, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2 : (star c * fiberDensity z hz hcomm μ u v x +
        c * star (fiberDensity z hz hcomm μ u v x)).re =
        2 * (star c * fiberDensity z hz hcomm μ u v x).re := by
      have hc2 : c * star (fiberDensity z hz hcomm μ u v x) =
          star (star c * fiberDensity z hz hcomm μ u v x) := by
        rw [star_mul', star_star, mul_comm]
      rw [Complex.add_re, hc2, Complex.star_def, Complex.conj_re]
      ring
    have hadd : (c * (star c * ↑(cantorRealDensity z hz hcomm μ u x)) +
        c * star (fiberDensity z hz hcomm μ u v x) +
        (star c * fiberDensity z hz hcomm μ u v x +
          ↑(cantorRealDensity z hz hcomm μ v x))).re =
        ‖c‖ ^ 2 * cantorRealDensity z hz hcomm μ u x +
          2 * (star c * fiberDensity z hz hcomm μ u v x).re +
          cantorRealDensity z hz hcomm μ v x := by
      simp only [Complex.add_re, Complex.ofReal_re]
      rw [← h1, ← h2]
      simp only [Complex.add_re]
      ring
    linarith [hpos, hadd]
  have hall : ∀ᵐ x ∂μ, ∀ r : ℚ × ℚ,
      0 ≤ ‖(r.1 : ℂ) + Complex.I * (r.2 : ℂ)‖ ^ 2 * cantorRealDensity z hz hcomm μ u x +
        2 * ((star ((r.1 : ℂ) + Complex.I * (r.2 : ℂ)) * fiberDensity z hz hcomm μ u v x).re) +
        cantorRealDensity z hz hcomm μ v x :=
    ae_all_iff.mpr hrat
  filter_upwards [hall] with x hx
  exact complex_cauchy_schwarz_of_rat_quad
    (cantorRealDensity_nonneg z hz hcomm μ u x)
    (cantorRealDensity_nonneg z hz hcomm μ v x) hx


end CantorMeasure

end VonNeumannAlgebra
