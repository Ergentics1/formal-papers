/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.KhovanskiiInduction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Separation.Regular
import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# Khovanskii's Uniform Bound on Connected Components

This file derives Khovanskii's uniform bound on the number of connected components of
exponential-polynomial zero sets and basic exponential-polynomial sets from the nonsingular
zero-count bound `Real.exists_khovanskii_nonsingular_bound` in `KhovanskiiInduction.lean`.

## Main results

- `Real.exists_khovanskii_single_component_bound`: uniform bound `K(n, r, d)` on the number of
  connected components of `{x : Fin n → ℝ | evalExpPoly hr P x = 0}` for `P.totalDegree ≤ d`.
- `Real.exists_khovanskii_system_component_bound`: uniform bound on connected components of a
  finite system `{x | ∀ i, evalExpPoly hr (P i) x = 0}`.
- `Real.exists_khovanskii_basic_component_bound`: uniform bound on connected components of a basic
  exponential-polynomial set `{x | (∀ i, evalExpPoly hr (P i) x = 0) ∧
  (∀ j, 0 < evalExpPoly hr (Q j) x)}`.
- `Real.ncard_connectedComponentIn_image_le`: continuous images do not increase the number of
  connected components.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped Matrix

namespace Real

/-! ### Section 1: Auxiliary Topological & Polynomial Lemmas -/

/-- A continuous image of a set with finitely many connected components has at most as many
connected components. -/
theorem ncard_connectedComponentIn_image_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : Set X} {f : X → Y} (hf : ContinuousOn f T) {K : ℕ}
    (hfin : ((fun x ↦ connectedComponentIn T x) '' T).Finite)
    (hcard : ((fun x ↦ connectedComponentIn T x) '' T).ncard ≤ K) :
    ((fun y ↦ connectedComponentIn (f '' T) y) '' (f '' T)).Finite ∧
      ((fun y ↦ connectedComponentIn (f '' T) y) '' (f '' T)).ncard ≤ K := by
  classical
  by_cases hT : T.Nonempty
  · let CT := (fun x ↦ connectedComponentIn T x) '' T
    let CY := (fun y ↦ connectedComponentIn (f '' T) y) '' (f '' T)
    let rep : Set X → X := fun C ↦
      if h : C.Nonempty then Classical.choose h else Classical.choose hT
    have hrep_mem : ∀ C ∈ CT, rep C ∈ C := by
      rintro C ⟨x, hxT, rfl⟩
      have hne : (connectedComponentIn T x).Nonempty := ⟨x, mem_connectedComponentIn hxT⟩
      change (if h : (connectedComponentIn T x).Nonempty then Classical.choose h
        else Classical.choose hT) ∈ connectedComponentIn T x
      rw [dite_eq_left hne]
      exact Classical.choose_spec hne
    let g : Set X → Set Y := fun C ↦ connectedComponentIn (f '' T) (f (rep C))
    have hsub : CY ⊆ g '' CT := by
      rintro _ ⟨y, ⟨x, hxT, rfl⟩, rfl⟩
      refine ⟨connectedComponentIn T x, ⟨x, hxT, rfl⟩, ?_⟩
      have hrx : rep (connectedComponentIn T x) ∈ connectedComponentIn T x :=
        hrep_mem _ ⟨x, hxT, rfl⟩
      have hconn : IsConnected (f '' connectedComponentIn T x) :=
        (isConnected_connectedComponentIn_iff.2 hxT).image f
          (hf.mono (connectedComponentIn_subset T x))
      have himg_sub : f '' connectedComponentIn T x ⊆ f '' T :=
        Set.image_mono (connectedComponentIn_subset T x)
      have hcomp_sub : f '' connectedComponentIn T x ⊆ connectedComponentIn (f '' T) (f x) :=
        hconn.isPreconnected.subset_connectedComponentIn ⟨x, mem_connectedComponentIn hxT, rfl⟩
          himg_sub
      have hfrx : f (rep (connectedComponentIn T x)) ∈ connectedComponentIn (f '' T) (f x) :=
        hcomp_sub ⟨_, hrx, rfl⟩
      exact (connectedComponentIn_eq hfrx).symm
    refine ⟨(hfin.image g).subset hsub, ?_⟩
    exact (Set.ncard_le_ncard hsub (hfin.image g)).trans
      ((Set.ncard_image_le hfin).trans hcard)
  · rw [Set.not_nonempty_iff_eq_empty] at hT
    subst hT
    simp

private lemma totalDegree_sub_le_comp {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (le_max_left _ _) ?_)
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    rw [neg_eq_neg_one_mul]
    have h1 : (-1 : MvPolynomial σ ℝ) = MvPolynomial.C (-1 : ℝ) := by simp
    rw [h1]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])
  exact hneg.trans (le_max_right _ _)

private lemma totalDegree_finset_sum_le_comp {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) (d : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_sq_le {σ : Type*} (p : MvPolynomial σ ℝ) :
    (p ^ 2).totalDegree ≤ 2 * p.totalDegree := by
  rw [sq]
  exact (MvPolynomial.totalDegree_mul p p).trans (by omega)

private lemma continuous_euclidNormSq {m : ℕ} :
    Continuous (euclidNormSq : (Fin m → ℝ) → ℝ) := by
  have heq : (euclidNormSq : (Fin m → ℝ) → ℝ) = fun y ↦ ∑ j : Fin m, (y j) ^ 2 := by
    ext y; exact euclidNormSq_def y
  rw [heq]
  fun_prop

private lemma isCompact_euclidNormSq_le {m : ℕ} (R : ℝ) :
    IsCompact {y : Fin m → ℝ | euclidNormSq y ≤ R ^ 2} := by
  have hcl : IsClosed {y : Fin m → ℝ | euclidNormSq y ≤ R ^ 2} :=
    isClosed_le continuous_euclidNormSq continuous_const
  have hsub : {y : Fin m → ℝ | euclidNormSq y ≤ R ^ 2} ⊆ Metric.closedBall 0 |R| := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (abs_nonneg R)]
    intro j
    have hj : (y j) ^ 2 ≤ R ^ 2 := by
      have hle : (y j) ^ 2 ≤ euclidNormSq y := by
        rw [euclidNormSq_def]
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (y i)) (Finset.mem_univ j)
      exact hle.trans hy
    have habs : |y j| ≤ |R| := sq_le_sq.1 hj
    simpa [Real.norm_eq_abs] using habs
  exact (isCompact_closedBall (0 : Fin m → ℝ) |R|).of_isClosed_subset hcl hsub

/-- Separate `L` points in distinct connected components of a compact set `S_R ⊆ ℝ^n` by
pairwise disjoint open sets `V i` covering all of `S_R`. -/
private lemma exists_disjoint_open_cover_of_distinct_components {n L : ℕ} (hL : 0 < L)
    {S_R : Set (Fin n → ℝ)} (hSR_cpt : IsCompact S_R)
    {x : Fin L → Fin n → ℝ} (hx_mem : ∀ i, x i ∈ S_R)
    (hx_dist : ∀ i j, i ≠ j →
      connectedComponentIn S_R (x i) ≠ connectedComponentIn S_R (x j)) :
    ∃ V : Fin L → Set (Fin n → ℝ),
      (∀ i, IsOpen (V i)) ∧ (∀ i, x i ∈ V i) ∧
      Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧ S_R ⊆ ⋃ i, V i := by
  classical
  have hSR_cs : CompactSpace ↥S_R := isCompact_iff_compactSpace.1 hSR_cpt
  -- Work inside the compact Hausdorff subtype `↥S_R`.
  have hclopen_sep : ∀ i j : Fin L, i ≠ j →
      ∃ U : Set ↥S_R,
        IsClopen U ∧ ⟨x i, hx_mem i⟩ ∈ U ∧ ⟨x j, hx_mem j⟩ ∉ U := by
    intro i j hij
    have hnot : (⟨x j, hx_mem j⟩ : ↥S_R) ∉
        connectedComponent (⟨x i, hx_mem i⟩ : ↥S_R) := by
      intro hmem
      have h1 : x j ∈ connectedComponentIn S_R (x i) := by
        rw [connectedComponentIn_eq_image (hx_mem i)]
        exact ⟨⟨x j, hx_mem j⟩, hmem, rfl⟩
      exact hx_dist i j hij (connectedComponentIn_eq h1)
    have heq := @connectedComponent_eq_iInter_isClopen ↥S_R _ _ hSR_cs ⟨x i, hx_mem i⟩
    rw [heq, Set.mem_iInter] at hnot
    push Not at hnot
    obtain ⟨⟨U, hUcl, hxiU⟩, hxjU⟩ := hnot
    exact ⟨U, hUcl, hxiU, hxjU⟩
  let sep : Fin L → Fin L → Set ↥S_R := fun i j ↦
    if h : i ≠ j then Classical.choose (hclopen_sep i j h) else Set.univ
  have hsep_cl : ∀ i j, IsClopen (sep i j) := fun i j ↦ by
    dsimp only [sep]
    split_ifs with h
    · exact (Classical.choose_spec (hclopen_sep i j h)).1
    · exact isClopen_univ
  have hsep_mem : ∀ i j, ⟨x i, hx_mem i⟩ ∈ sep i j := fun i j ↦ by
    dsimp only [sep]
    split_ifs with h
    · exact (Classical.choose_spec (hclopen_sep i j h)).2.1
    · trivial
  have hsep_not : ∀ i j, i ≠ j → ⟨x j, hx_mem j⟩ ∉ sep i j := fun i j h ↦ by
    dsimp only [sep]
    rw [dite_eq_left h]
    exact (Classical.choose_spec (hclopen_sep i j h)).2.2
  let D : Fin L → Set ↥S_R := fun i ↦
    (⋂ j : Fin L, sep i j) ∩ (⋂ j : Fin L, if j = i then Set.univ else (sep j i)ᶜ)
  have hD_cl : ∀ i, IsClopen (D i) := fun i ↦
    (isClopen_iInter_of_finite fun j ↦ hsep_cl i j).inter
      (isClopen_iInter_of_finite fun j ↦ by
        split_ifs
        · exact isClopen_univ
        · exact (hsep_cl j i).compl)
  have hD_mem : ∀ i, ⟨x i, hx_mem i⟩ ∈ D i := fun i ↦ by
    refine ⟨Set.mem_iInter.2 fun j ↦ hsep_mem i j, Set.mem_iInter.2 fun j ↦ ?_⟩
    split_ifs with hji
    · trivial
    · exact hsep_not j i hji
  have hD_disj : Pairwise fun i j ↦ Disjoint (D i) (D j) := by
    intro i j hij
    refine Set.disjoint_left.2 fun p hpi hpj ↦ ?_
    have h1 : p ∈ sep i j := Set.mem_iInter.1 hpi.1 j
    have h2 : p ∈ (if i = j then Set.univ else (sep i j)ᶜ) := Set.mem_iInter.1 hpj.2 i
    simp only [hij, ↓reduceIte, Set.mem_compl_iff] at h2
    exact h2 h1
  let i₀ : Fin L := ⟨0, hL⟩
  let rem : Set ↥S_R := (⋃ k : Fin L, D k)ᶜ
  have hrem_cl : IsClopen rem := (isClopen_iUnion_of_finite hD_cl).compl
  let E : Fin L → Set ↥S_R := fun i ↦ if i = i₀ then D i ∪ rem else D i
  have hE_cl : ∀ i, IsClopen (E i) := fun i ↦ by
    by_cases h : i = i₀
    · simp only [E, h, ↓reduceIte]; exact (hD_cl i₀).union hrem_cl
    · simp only [E, h, ↓reduceIte]; exact hD_cl i
  have hE_mem : ∀ i, ⟨x i, hx_mem i⟩ ∈ E i := fun i ↦ by
    by_cases h : i = i₀
    · simp only [E, h, ↓reduceIte]; exact Or.inl (hD_mem i₀)
    · simp only [E, h, ↓reduceIte]; exact hD_mem i
  have hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j) := by
    intro i j hij
    refine Set.disjoint_left.2 fun p hpi hpj ↦ ?_
    have hnotrem : ∀ k, p ∈ D k → p ∉ rem := fun k hk hrem ↦
      hrem (Set.mem_iUnion.2 ⟨k, hk⟩)
    by_cases hi : i = i₀
    · have hj : j ≠ i₀ := fun h ↦ hij (hi.trans h.symm)
      simp only [E, hi, hj, ↓reduceIte] at hpi hpj
      rcases hpi with hpi | hpi
      · exact Set.disjoint_left.1 (hD_disj hij) (hi ▸ hpi) hpj
      · exact hnotrem j hpj hpi
    · by_cases hj : j = i₀
      · simp only [E, hi, hj, ↓reduceIte] at hpi hpj
        rcases hpj with hpj | hpj
        · exact Set.disjoint_left.1 (hD_disj hij) hpi (hj ▸ hpj)
        · exact hnotrem i hpi hpj
      · simp only [E, hi, hj, ↓reduceIte] at hpi hpj
        exact Set.disjoint_left.1 (hD_disj hij) hpi hpj
  have hE_cov : ∀ p : ↥S_R, ∃ i, p ∈ E i := fun p ↦ by
    by_cases h : p ∈ ⋃ k : Fin L, D k
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h
      refine ⟨k, ?_⟩
      by_cases hk0 : k = i₀
      · simp only [E, hk0, ↓reduceIte]; exact Or.inl (hk0 ▸ hk)
      · simp only [E, hk0, ↓reduceIte]; exact hk
    · exact ⟨i₀, by simp only [E, ↓reduceIte]; exact Or.inr h⟩
  -- Map `E i` to compact subsets `C i` of `ℝ^n`, then thicken by uniform `δ > 0`.
  let C : Fin L → Set (Fin n → ℝ) := fun i ↦ Subtype.val '' E i
  have hC_cpt : ∀ i, IsCompact (C i) := fun i ↦ by
    have hC_cl : IsClosed (C i) :=
      hSR_cpt.isClosed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.1
        (hE_cl i).isClosed
    exact hSR_cpt.of_isClosed_subset hC_cl (by rintro _ ⟨p, -, rfl⟩; exact p.2)
  have hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j) := fun i j hij ↦
    Set.disjoint_left.2 fun y hyi hyj ↦ by
      rcases hyi with ⟨p, hp, rfl⟩
      rcases hyj with ⟨q, hq, hpq⟩
      have heq : p = q := Subtype.ext hpq.symm
      exact Set.disjoint_left.1 (hE_disj hij) hp (heq ▸ hq)
  have hdist_pos : ∀ i j : Fin L, i ≠ j →
      ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ C i, ∀ z ∈ C j, δ ≤ dist y z := by
    intro i j hij
    have hCi_ne : (C i).Nonempty := ⟨x i, ⟨x i, hx_mem i⟩, hE_mem i, rfl⟩
    have hCj_ne : (C j).Nonempty := ⟨x j, ⟨x j, hx_mem j⟩, hE_mem j, rfl⟩
    obtain ⟨⟨y₀, z₀⟩, ⟨hy₀, hz₀⟩, hmin⟩ :=
      ((hC_cpt i).prod (hC_cpt j)).exists_isMinOn
        (hCi_ne.prod hCj_ne) continuous_dist.continuousOn
    have hne : y₀ ≠ z₀ := fun h ↦ Set.disjoint_left.1 (hC_disj hij) hy₀ (h ▸ hz₀)
    refine ⟨dist y₀ z₀, dist_pos.2 hne, fun y hy z hz ↦ ?_⟩
    exact hmin (Set.mk_mem_prod hy hz)
  let dFun : Fin L → Fin L → ℝ := fun i j ↦
    if h : i ≠ j then Classical.choose (hdist_pos i j h) else 1
  have hdFun_pos : ∀ i j, 0 < dFun i j := fun i j ↦ by
    dsimp only [dFun]
    split_ifs with h
    · exact (Classical.choose_spec (hdist_pos i j h)).1
    · norm_num
  have hdFun_le : ∀ i j, i ≠ j →
      ∀ y ∈ C i, ∀ z ∈ C j, dFun i j ≤ dist y z := fun i j h ↦ by
    dsimp only [dFun]
    split_ifs
    exact (Classical.choose_spec (hdist_pos i j h)).2
  let pairs : Finset (Fin L × Fin L) := Finset.univ
  have hpairs_ne : pairs.Nonempty := ⟨(i₀, i₀), Finset.mem_univ _⟩
  obtain ⟨p₀, _, hp₀_min⟩ := pairs.exists_min_image (fun p ↦ dFun p.1 p.2) hpairs_ne
  let δ : ℝ := dFun p₀.1 p₀.2 / 3
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have : 0 < dFun p₀.1 p₀.2 := hdFun_pos p₀.1 p₀.2
    linarith
  let V : Fin L → Set (Fin n → ℝ) := fun i ↦ ⋃ y ∈ C i, Metric.ball y δ
  refine ⟨V, fun i ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball, fun i ↦ ?_, ?_, ?_⟩
  · exact Set.mem_biUnion ⟨⟨x i, hx_mem i⟩, hE_mem i, rfl⟩ (Metric.mem_ball_self hδ_pos)
  · intro i j hij
    refine Set.disjoint_left.2 fun w hwi hwj ↦ ?_
    obtain ⟨y, hyC, hwy⟩ := Set.mem_iUnion₂.1 hwi
    obtain ⟨z, hzC, hwz⟩ := Set.mem_iUnion₂.1 hwj
    have h1 : dFun p₀.1 p₀.2 ≤ dFun i j := hp₀_min (i, j) (Finset.mem_univ _)
    have h2 : dFun i j ≤ dist y z := hdFun_le i j hij y hyC z hzC
    have h3 : dist y z ≤ dist y w + dist w z := dist_triangle y w z
    have hp0_pos : 0 < dFun p₀.1 p₀.2 := hdFun_pos p₀.1 p₀.2
    rw [Metric.mem_ball, dist_comm] at hwy
    rw [Metric.mem_ball] at hwz
    dsimp only [δ] at hwy hwz
    linarith
  · intro y hyS
    obtain ⟨i, hi⟩ := hE_cov ⟨y, hyS⟩
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    exact Set.mem_biUnion ⟨⟨y, hyS⟩, hi, rfl⟩ (Metric.mem_ball_self hδ_pos)

/-- Lagrange multiplier on a regular level set `{z | G z = ε}` inside an open set `W`. -/
private lemma lagrange_multiplier_level_set {m : ℕ}
    {G : (Fin m → ℝ) → ℝ} {gradG : (Fin m → ℝ) → (Fin m → ℝ)}
    (hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G)
    (hG_fd : ∀ z, HasFDerivAt G (∑ j : Fin m, gradG z j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) z)
    {W : Set (Fin m → ℝ)} (hW : IsOpen W) {ε : ℝ} {z₀ z : Fin m → ℝ}
    (hzW : z ∈ W) (hzG : G z = ε) (hgrad_ne : gradG z ≠ 0)
    (hmin : ∀ w ∈ W, G w = ε → euclidNormSq (z - z₀) ≤ euclidNormSq (w - z₀)) :
    ∃ lam : ℝ, z - z₀ = lam • gradG z := by
  have hnsq_pos : 0 < euclidNormSq (gradG z) := euclidNormSq_pos hgrad_ne
  let lam : ℝ := dotProduct (z - z₀) (gradG z) / euclidNormSq (gradG z)
  let v : Fin m → ℝ := (z - z₀) - lam • gradG z
  have hv_orth : dotProduct (gradG z) v = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, ← euclidNormSq_eq_dotProduct,
      dotProduct_comm (gradG z) (z - z₀)]
    dsimp only [lam]
    have hne : euclidNormSq (gradG z) ≠ 0 := hnsq_pos.ne'
    field_simp
    ring
  refine ⟨lam, ?_⟩
  -- Build local map `Φ (t, s) = (t, G (z + t • v + s • gradG z) - ε)`.
  let p0 : ℝ × ℝ := (0, 0)
  let Ψ : ℝ × ℝ → Fin m → ℝ := fun p ↦ z + p.1 • v + p.2 • gradG z
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, G (Ψ p) - ε)
  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (contDiff_snd.smul contDiff_const)
  have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ :=
    contDiff_fst.prodMk ((hG_smooth.comp hΨ_smooth).sub contDiff_const)
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (euclidNormSq (gradG z)) hnsq_pos.ne'))
  have hL_apply : ∀ p : ℝ × ℝ, L p = (p.1, euclidNormSq (gradG z) * p.2) := fun p ↦ by
    simp [L, ContinuousLinearEquiv.unitsEquivAut, mul_comm]
  have hΨ_fd : HasFDerivAt Ψ
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (gradG z)) p0 := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ z + p.1 • v)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v) p0 := by
      simpa using (hasFDerivAt_const z p0).add
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p0)).smul_const v)
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 • gradG z)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (gradG z)) p0 :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p0)).smul_const (gradG z)
    exact h1.add h2
  have hΦ_fd : HasFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p0 := by
    have hΨ0 : Ψ p0 = z := by simp [Ψ, p0]
    have hcomp := ((hΨ0 ▸ hG_fd z).comp p0 hΨ_fd).sub_const ε
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ G (Ψ p) - ε)
        (euclidNormSq (gradG z) • ContinuousLinearMap.snd ℝ ℝ ℝ) p0 := by
      have hderiv_eq : (∑ j : Fin m, gradG (Ψ p0) j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (gradG z)) =
          euclidNormSq (gradG z) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        apply ContinuousLinearMap.ext
        rintro ⟨dt, ds⟩
        rw [hΨ0]
        simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
          FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
          FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        have hdot : ∑ j : Fin m, gradG z j * (dt * v j + ds * gradG z j) =
            dt * dotProduct (gradG z) v + ds * euclidNormSq (gradG z) := by
          rw [dotProduct, euclidNormSq_def, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hdot, hv_orth, mul_zero, zero_add, mul_comm]
      rw [← hderiv_eq]
      exact hcomp
    have hprod := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p0)).prodMk h2
    convert hprod using 1
    apply ContinuousLinearMap.ext
    rintro ⟨dt, ds⟩
    simp [hL_apply]
  have hΦ_at : ContDiffAt ℝ (⊤ : ℕ∞) Φ p0 := hΦ_smooth.contDiffAt
  have hΦ_strict : HasStrictFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p0 :=
    hΦ_at.hasStrictFDerivAt hΦ_fd (by simp)
  let e := hΦ_strict.toOpenPartialHomeomorph Φ
  have he0 : p0 ∈ e.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
  have he_map0 : e p0 = p0 := by
    change Φ p0 = p0
    simp [Φ, Ψ, p0, hzG]
  have he_symm0 : e.symm p0 = p0 := by
    conv_lhs => rw [← he_map0]
    exact e.left_inv he0
  have he_symm_fd : HasFDerivAt e.symm (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p0 := by
    have h := hΦ_strict.to_localInverse.hasFDerivAt
    have hΦ0 : Φ p0 = p0 := he_map0
    rw [HasStrictFDerivAt.localInverse_def, hΦ0] at h
    exact h
  -- Define curve `γ t = Ψ (e.symm (t, 0))` along `{G = ε}`.
  let γ : ℝ → Fin m → ℝ := fun t ↦ Ψ (e.symm (t, 0))
  have hγ0 : γ 0 = z := by simp [γ, he_symm0, Ψ, p0]
  have hγ_deriv : HasDerivAt γ v 0 := by
    have hpair : HasDerivAt (fun t : ℝ ↦ (t, (0 : ℝ))) (1, 0) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hsymm_d : HasDerivAt (fun t : ℝ ↦ e.symm (t, 0)) (L.symm (1, 0)) (0 : ℝ) :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (t, (0 : ℝ))) (0 : ℝ) he_symm_fd hpair
    have hLsymm_val : L.symm (1, 0) = (1, 0) := by
      apply L.injective
      rw [L.apply_symm_apply, hL_apply]
      simp
    rw [hLsymm_val] at hsymm_d
    have hcomp := (he_symm0 ▸ hΨ_fd).comp_hasDerivAt (0 : ℝ) hsymm_d
    have hval : ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (gradG z)) (1, 0) = v := by simp
    rw [hval] at hcomp
    exact hcomp
  have hγ_G : ∀ᶠ t in 𝓝 (0 : ℝ), G (γ t) = ε := by
    have htgt : p0 ∈ e.target := he_map0 ▸ e.map_source he0
    have hcont : ContinuousAt (fun t : ℝ ↦ (t, (0 : ℝ))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.preimage_mem_nhds (e.open_target.mem_nhds htgt)] with t ht
    have hΦeq : Φ (e.symm (t, 0)) = (t, 0) := e.right_inv ht
    have h2 : G (γ t) - ε = 0 := congrArg Prod.snd hΦeq
    linarith
  have hγ_W : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ W :=
    hγ_deriv.continuousAt.preimage_mem_nhds (hW.mem_nhds (hγ0.symm ▸ hzW))
  have hloc_min : IsLocalMin (fun t ↦ euclidNormSq (γ t - z₀)) 0 := by
    filter_upwards [hγ_G, hγ_W] with t htG htW
    simpa [hγ0] using hmin (γ t) htW htG
  have hsq_deriv : HasDerivAt (fun t ↦ euclidNormSq (γ t - z₀))
      (2 * dotProduct (z - z₀) v) 0 := by
    have hsub : HasDerivAt (fun t ↦ γ t - z₀) v 0 := hγ_deriv.sub_const z₀
    have hsum : HasDerivAt (fun t ↦ ∑ j : Fin m, (γ t j - z₀ j) ^ 2)
        (∑ j : Fin m, 2 * (z j - z₀ j) * v j) 0 := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hj : HasDerivAt (fun t ↦ γ t j - z₀ j) (v j) 0 :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt
          ).comp_hasDerivAt (0 : ℝ) hsub
      have hγ0j : γ 0 j = z j := congrFun hγ0 j
      have hfun : (fun t ↦ (γ t j - z₀ j) ^ 2) =
          fun t ↦ (γ t j - z₀ j) * (γ t j - z₀ j) := by
        ext t; exact sq _
      rw [hfun]
      convert hj.mul hj using 1
      rw [hγ0j]; ring
    have heq_f : (fun t ↦ euclidNormSq (γ t - z₀)) =
        fun t ↦ ∑ j : Fin m, (γ t j - z₀ j) ^ 2 := by
      ext t; simp [euclidNormSq_def]
    rw [heq_f]
    convert hsum using 1
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.sub_apply]; ring
  have hderiv0 : 2 * dotProduct (z - z₀) v = 0 := by
    rw [← hsq_deriv.deriv]; exact IsLocalMin.deriv_eq_zero hloc_min
  have hv_sq : euclidNormSq v = 0 := by
    have h1 : dotProduct (z - z₀) v = 0 := by linarith
    have h2 : z - z₀ = v + lam • gradG z := by simp [v]
    rw [h2, add_dotProduct, smul_dotProduct, smul_eq_mul, hv_orth, mul_zero, add_zero,
      ← euclidNormSq_eq_dotProduct] at h1
    exact h1
  have hv0 : v = 0 := euclidNormSq_eq_zero_iff.1 hv_sq
  exact sub_eq_zero.1 hv0

/-! ### Section 2: Main Connected-Component Bounds -/

/-- **Khovanskii's Uniform Bound on Connected Components (Single Equation)**: for every `n, r, d`
with `r ≤ n`, there exists `K` such that every exponential-polynomial zero set
`S = {x : Fin n → ℝ | evalExpPoly hr P x = 0}` of degree `≤ d` has at most `K` connected
components. -/
theorem exists_khovanskii_single_component_bound (n r d : ℕ) (hr : r ≤ n) :
    ∃ K : ℕ, ∀ (P : MvPolynomial (Fin n ⊕ Fin r) ℝ),
      P.totalDegree ≤ d →
      let S : Set (Fin n → ℝ) := {x | evalExpPoly hr P x = 0}
      let C : Set (Set (Fin n → ℝ)) := (fun x ↦ connectedComponentIn S x) '' S
      C.Finite ∧ C.ncard ≤ K := by
  classical
  have hr1 : r ≤ n + 1 := by omega
  have hr2 : r ≤ n + 2 := by omega
  let dG : ℕ := max (2 * d) 4
  obtain ⟨K, hK⟩ := exists_khovanskii_nonsingular_bound (n + 2) r (dG + 2) hr2
  refine ⟨K, fun P hPdeg ↦ ?_⟩
  dsimp only
  set S : Set (Fin n → ℝ) := {x | evalExpPoly hr P x = 0}
  set CC : Set (Set (Fin n → ℝ)) := (fun x ↦ connectedComponentIn S x) '' S
  -- Reduce finiteness & cardinality to bounding `L` points in distinct components of `S`.
  suffices hbound : ∀ (L : ℕ) (x : Fin L → Fin n → ℝ), (∀ i, x i ∈ S) →
      (∀ i j, i ≠ j → connectedComponentIn S (x i) ≠ connectedComponentIn S (x j)) →
      L ≤ K by
    have hfin : CC.Finite := by
      by_contra hinf
      obtain ⟨s, hsCC, hscard⟩ := Set.Infinite.exists_subset_card_eq hinf (K + 1)
      let e : Fin (K + 1) ≃ s := (s.equivFinOfCardEq hscard).symm
      have hpick : ∀ i : Fin (K + 1), ∃ y ∈ S, connectedComponentIn S y = (e i).1 :=
        fun i ↦ hsCC (e i).2
      choose x hxS hxeq using hpick
      have hdist : ∀ i j, i ≠ j →
          connectedComponentIn S (x i) ≠ connectedComponentIn S (x j) := fun i j hij h ↦
        hij (e.injective (Subtype.ext (by rw [← hxeq i, ← hxeq j, h])))
      have hle := hbound (K + 1) x hxS hdist
      omega
    refine ⟨hfin, ?_⟩
    let s : Finset (Set (Fin n → ℝ)) := hfin.toFinset
    let e : Fin s.card ≃ s := s.equivFin.symm
    have hpick : ∀ i : Fin s.card, ∃ y ∈ S, connectedComponentIn S y = (e i).1 :=
      fun i ↦ (hfin.mem_toFinset).1 (e i).2
    choose x hxS hxeq using hpick
    have hdist : ∀ i j, i ≠ j →
        connectedComponentIn S (x i) ≠ connectedComponentIn S (x j) := fun i j hij h ↦
      hij (e.injective (Subtype.ext (by rw [← hxeq i, ← hxeq j, h])))
    rw [Set.ncard_eq_toFinset_card CC hfin]
    exact hbound s.card x hxS hdist
  intro L x hxS hxdist
  by_cases hL0 : L = 0
  · omega
  have hL : 0 < L := Nat.pos_of_ne_zero hL0
  -- Step 1: Compact ball `S_R` containing all `x i`, and clopen separation.
  let R : ℝ := (∑ i : Fin L, euclidNormSq (x i)) + 1
  have hR_ge1 : 1 ≤ R := by
    have h0 : 0 ≤ ∑ i : Fin L, euclidNormSq (x i) :=
      Finset.sum_nonneg fun i _ ↦ euclidNormSq_nonneg (x i)
    linarith
  have hx_lt_R2 : ∀ i, euclidNormSq (x i) < R ^ 2 := fun i ↦ by
    have h1 : euclidNormSq (x i) ≤ ∑ k : Fin L, euclidNormSq (x k) :=
      Finset.single_le_sum (fun k _ ↦ euclidNormSq_nonneg (x k)) (Finset.mem_univ i)
    have h2 : R ≤ R ^ 2 := by nlinarith
    linarith
  let S_R : Set (Fin n → ℝ) := S ∩ {y | euclidNormSq y ≤ R ^ 2}
  have hS_closed : IsClosed S :=
    isClosed_eq (contDiff_evalExpPoly hr P).continuous continuous_const
  have hSR_cpt : IsCompact S_R :=
    (isCompact_euclidNormSq_le R).inter_left hS_closed
  have hx_SR : ∀ i, x i ∈ S_R := fun i ↦ ⟨hxS i, (hx_lt_R2 i).le⟩
  have hx_SR_dist : ∀ i j, i ≠ j →
      connectedComponentIn S_R (x i) ≠ connectedComponentIn S_R (x j) := by
    intro i j hij h
    have hmem : x j ∈ connectedComponentIn S_R (x i) := h ▸ mem_connectedComponentIn (hx_SR j)
    have hmemS : x j ∈ connectedComponentIn S (x i) :=
      connectedComponentIn_mono (x i) Set.inter_subset_left hmem
    exact hxdist i j hij (connectedComponentIn_eq hmemS)
  obtain ⟨V, hV_open, hxV, hV_disj, hSR_sub⟩ :=
    exists_disjoint_open_cover_of_distinct_components hL hSR_cpt hx_SR hx_SR_dist
  -- Step 2: Cylinder open sets `W i` in `ℝ^{n+1}` and coercive exponential polynomial `G`.
  let W : Fin L → Set (Fin (n + 1) → ℝ) := fun i ↦ {z | Fin.init z ∈ V i}
  have hinit_cont : Continuous (Fin.init : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) :=
    continuous_pi fun j ↦ continuous_apply j.castSucc
  have hW_open : ∀ i, IsOpen (W i) := fun i ↦ (hV_open i).preimage hinit_cont
  have hW_disj : Pairwise fun i j ↦ Disjoint (W i) (W j) := fun i j hij ↦
    Set.disjoint_left.2 fun z hzi hzj ↦ Set.disjoint_left.1 (hV_disj hij) hzi hzj
  let embed1 : Fin n ⊕ Fin r → Fin (n + 1) ⊕ Fin r :=
    Sum.elim (fun i ↦ Sum.inl i.castSucc) Sum.inr
  let P1 : MvPolynomial (Fin (n + 1) ⊕ Fin r) ℝ := MvPolynomial.rename embed1 P
  have hP1_deg : P1.totalDegree ≤ d := (MvPolynomial.totalDegree_rename_le embed1 P).trans hPdeg
  have hP1_eval : ∀ z : Fin (n + 1) → ℝ,
      evalExpPoly hr1 P1 z = evalExpPoly hr P (Fin.init z) := by
    intro z
    rw [evalExpPoly_def, evalExpPoly_def, MvPolynomial.eval_rename]
    refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun s ↦ ?_)
    rcases s with j | j
    · simp [embed1, Fin.init]
    · simp [embed1, Fin.init]
  let normSqPoly : MvPolynomial (Fin (n + 1) ⊕ Fin r) ℝ :=
    ∑ j : Fin (n + 1), (MvPolynomial.X (Sum.inl j)) ^ 2
  have hnormSq_deg : normSqPoly.totalDegree ≤ 2 :=
    totalDegree_finset_sum_le_comp _ _ 2 fun j _ ↦
      (totalDegree_sq_le _).trans (by simp [MvPolynomial.totalDegree_X])
  have hnormSq_eval : ∀ z : Fin (n + 1) → ℝ,
      evalExpPoly hr1 normSqPoly z = euclidNormSq z := by
    intro z
    rw [evalExpPoly_def, map_sum, euclidNormSq_def]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  let Gpoly : MvPolynomial (Fin (n + 1) ⊕ Fin r) ℝ :=
    P1 ^ 2 + (normSqPoly - MvPolynomial.C (R ^ 2)) ^ 2
  have hGpoly_deg : Gpoly.totalDegree ≤ dG := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact ((totalDegree_sq_le P1).trans (by omega)).trans (le_max_left _ _)
    · have hsub : (normSqPoly - MvPolynomial.C (R ^ 2)).totalDegree ≤ 2 :=
        (totalDegree_sub_le_comp _ _).trans
          (max_le hnormSq_deg (by rw [MvPolynomial.totalDegree_C]; omega))
      exact ((totalDegree_sq_le _).trans (by omega)).trans (le_max_right _ _)
  let G : (Fin (n + 1) → ℝ) → ℝ := fun z ↦ evalExpPoly hr1 Gpoly z
  have hG_eq : ∀ z, G z = (evalExpPoly hr P (Fin.init z)) ^ 2 + (euclidNormSq z - R ^ 2) ^ 2 := by
    intro z
    dsimp only [G, Gpoly]
    rw [evalExpPoly_def, map_add, map_pow, map_pow, map_sub, MvPolynomial.eval_C,
      ← evalExpPoly_def hr1 P1, ← evalExpPoly_def hr1 normSqPoly, hP1_eval, hnormSq_eval]
  have hG_nonneg : ∀ z, 0 ≤ G z := fun z ↦ by
    rw [hG_eq z]; positivity
  have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_evalExpPoly hr1 Gpoly
  let gradG : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun z j ↦ evalExpPoly hr1 (partialExpPoly j Gpoly) z
  have hG_fd : ∀ z, HasFDerivAt G (∑ j : Fin (n + 1), gradG z j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j) z :=
    fun z ↦ hasFDerivAt_evalExpPoly hr1 Gpoly z
  have hgradG_smooth : ContDiff ℝ (⊤ : ℕ∞) gradG :=
    contDiff_pi.2 fun j ↦ contDiff_evalExpPoly hr1 (partialExpPoly j Gpoly)
  -- Step 3: Compact sublevel set `B = {G ≤ 1}` and positive gap `m₀` outside `⋃ i, W i`.
  let B : Set (Fin (n + 1) → ℝ) := {z | G z ≤ 1}
  have hB_cpt : IsCompact B := by
    have hBcl : IsClosed B := isClosed_le hG_smooth.continuous continuous_const
    have hBsub : B ⊆ {z | euclidNormSq z ≤ (R ^ 2 + 1) ^ 2} := fun z hz ↦ by
      have h1 : (euclidNormSq z - R ^ 2) ^ 2 ≤ 1 := by
        have hG := hG_eq z
        have hsq : 0 ≤ (evalExpPoly hr P (Fin.init z)) ^ 2 := sq_nonneg _
        linarith [show G z ≤ 1 from hz]
      have h2 : euclidNormSq z - R ^ 2 ≤ 1 := by nlinarith
      have h3 : 1 ≤ R ^ 2 + 1 := by nlinarith [sq_nonneg R]
      change euclidNormSq z ≤ (R ^ 2 + 1) ^ 2
      nlinarith [euclidNormSq_nonneg z]
    exact (isCompact_euclidNormSq_le (R ^ 2 + 1)).of_isClosed_subset hBcl hBsub
  let E : Set (Fin (n + 1) → ℝ) := B \ ⋃ i, W i
  have hE_cpt : IsCompact E := hB_cpt.diff (isOpen_iUnion hW_open)
  have hE_pos : ∀ z ∈ E, 0 < G z := by
    intro z ⟨_, hzW⟩
    by_contra hle
    have hGz0 : G z = 0 := le_antisymm (not_lt.1 hle) (hG_nonneg z)
    rw [hG_eq z] at hGz0
    have hP0 : evalExpPoly hr P (Fin.init z) = 0 := by
      nlinarith [sq_nonneg (euclidNormSq z - R ^ 2)]
    have hnorm0 : euclidNormSq z = R ^ 2 := by
      have : (euclidNormSq z - R ^ 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (evalExpPoly hr P (Fin.init z))]
      nlinarith
    have hinit_le : euclidNormSq (Fin.init z) ≤ R ^ 2 := by
      rw [← hnorm0, euclidNormSq_def, euclidNormSq_def, Fin.sum_univ_castSucc]
      simp only [Fin.init, le_add_iff_nonneg_right]
      exact sq_nonneg _
    have hmemSR : Fin.init z ∈ S_R := ⟨hP0, hinit_le⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hSR_sub hmemSR)
    exact hzW (Set.mem_iUnion.2 ⟨i, hi⟩)
  obtain ⟨m₀, hm₀_pos, hm₀_le1, hm₀_E⟩ :
      ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ ≤ 1 ∧ ∀ z ∈ E, m₀ ≤ G z := by
    by_cases hEne : E.Nonempty
    · obtain ⟨zE, hzE, hminE⟩ := hE_cpt.exists_isMinOn hEne hG_smooth.continuous.continuousOn
      exact ⟨min (G zE) 1, lt_min (hE_pos zE hzE) zero_lt_one, min_le_right _ _,
        fun z hz ↦ (min_le_left _ _).trans (hminE hz)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hEne
      exact ⟨1, zero_lt_one, le_rfl, fun z hz ↦ by simp [hEne] at hz⟩
  -- Step 4: Morse–Sard on `G` and `Ψ (z, λ) = (G z, z - λ • gradG z)`.
  let critG : Set (Fin (n + 1) → ℝ) := {z | ¬ Function.Surjective (fderiv ℝ G z)}
  have hcritG_null : volume (G '' critG) = 0 := by
    have hc : ContDiff ℝ (n + 1) G := hG_smooth.of_le (by simp)
    exact hc.addHaar_image_criticalPoints_eq_zero volume (by simp)
  let Ψ : (Fin (n + 1) → ℝ) × ℝ → ℝ × (Fin (n + 1) → ℝ) :=
    fun p ↦ (G p.1, p.1 - p.2 • gradG p.1)
  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    (hG_smooth.comp contDiff_fst).prodMk
      (contDiff_fst.sub (contDiff_snd.smul (hgradG_smooth.comp contDiff_fst)))
  let critΨ : Set ((Fin (n + 1) → ℝ) × ℝ) := {p | ¬ Function.Surjective (fderiv ℝ Ψ p)}
  have hcritΨ_null : volume (Ψ '' critΨ) = 0 := by
    rw [Measure.volume_eq_prod]
    have hc : ContDiff ℝ 1 Ψ := hΨ_smooth.of_le (by simp)
    exact hc.addHaar_image_criticalPoints_eq_zero
      ((volume : Measure ℝ).prod (volume : Measure (Fin (n + 1) → ℝ)))
      (by simp [Module.finrank_prod, add_comm])
  let ball1 : Set (Fin (n + 1) → ℝ) := Metric.ball 0 1
  let box : Set (ℝ × (Fin (n + 1) → ℝ)) := Set.Ioo 0 m₀ ×ˢ ball1
  let bad : Set (ℝ × (Fin (n + 1) → ℝ)) := ((G '' critG) ×ˢ ball1) ∪ (Ψ '' critΨ)
  have hbad_null : volume bad = 0 := by
    have h1 : volume ((G '' critG) ×ˢ ball1) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hcritG_null, zero_mul]
    exact measure_union_null h1 hcritΨ_null
  have hbox_pos : volume box ≠ 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    refine mul_ne_zero ?_ ?_
    · rw [Real.volume_Ioo]; simp [hm₀_pos]
    · exact Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 zero_lt_one)
  have hdiff_ne : (box \ bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hbox_pos (measure_mono_null hemp hbad_null)
  obtain ⟨⟨ε, z₀⟩, ⟨⟨hε_pos, hε_lt⟩, hz₀_ball⟩, hnot_bad⟩ := hdiff_ne
  dsimp only at hε_pos hε_lt hz₀_ball
  have hε_regG : ∀ z, G z = ε → gradG z ≠ 0 := by
    intro z hGz h0
    apply hnot_bad
    refine Or.inl ⟨⟨z, ?_, hGz⟩, hz₀_ball⟩
    intro hsurj
    obtain ⟨v, hv⟩ := hsurj 1
    rw [(hG_fd z).fderiv] at hv
    simp [h0] at hv
  have hregΨ : ∀ p, Ψ p = (ε, z₀) → Function.Surjective (fderiv ℝ Ψ p) := by
    intro p hp
    by_contra hns
    exact hnot_bad (Or.inr ⟨p, hns, hp⟩)
  -- Step 5: On each compact `K i = {G = ε} ∩ W i`, minimize `euclidNormSq (· - z₀)`.
  have hpick_sol : ∀ i : Fin L, ∃ z ∈ W i, ∃ lam : ℝ,
      G z = ε ∧ z - z₀ = lam • gradG z := by
    intro i
    let Ki : Set (Fin (n + 1) → ℝ) := {z | G z = ε} ∩ W i
    have hKi_eq :
        Ki = ({z | G z = ε} \ ⋃ j ∈ (Finset.univ.erase i : Finset (Fin L)), W j) := by
      ext z
      constructor
      · rintro ⟨hzG, hzWi⟩
        refine ⟨hzG, fun hmem ↦ ?_⟩
        obtain ⟨j, hj, hzWj⟩ := Set.mem_iUnion₂.1 hmem
        exact Set.disjoint_left.1 (hW_disj (Finset.ne_of_mem_erase hj).symm) hzWi hzWj
      · rintro ⟨hzG, hnot⟩
        have hzG' : G z = ε := hzG
        have hzB : z ∈ B := show G z ≤ 1 by linarith
        have hzU : z ∈ ⋃ j : Fin L, W j := by
          by_contra hnotU
          have := hm₀_E z ⟨hzB, hnotU⟩
          linarith
        obtain ⟨j, hzWj⟩ := Set.mem_iUnion.1 hzU
        by_cases hji : j = i
        · exact ⟨hzG, hji ▸ hzWj⟩
        · have hmem_er : z ∈ ⋃ j ∈ (Finset.univ.erase i : Finset (Fin L)), W j :=
            Set.mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩, hzWj⟩
          exact absurd hmem_er hnot
    have hKi_cpt : IsCompact Ki := by
      have hGε_cpt : IsCompact {z | G z = ε} :=
        hB_cpt.of_isClosed_subset (isClosed_eq hG_smooth.continuous continuous_const)
          fun z hz ↦ show G z ≤ 1 by linarith [show G z = ε from hz]
      rw [hKi_eq]
      exact hGε_cpt.diff (isOpen_biUnion fun j _ ↦ hW_open j)
    have hKi_ne : Ki.Nonempty := by
      -- IVT on `s ↦ G (Fin.snoc (x i) s)` from `s₀ = √(R² - ‖x i‖²)` to large `s₁`.
      let s₀ : ℝ := Real.sqrt (R ^ 2 - euclidNormSq (x i))
      let s₁ : ℝ := s₀ + Real.sqrt (R ^ 2 + Real.sqrt ε + 1) + 1
      let φ : ℝ → ℝ := fun s ↦ G (Fin.snoc (α := fun _ ↦ ℝ) (x i) s)
      have hsnoc_cont : Continuous (fun s : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) (x i) s) := by
        refine continuous_pi fun j ↦ ?_
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp only [Fin.snoc_last]; exact continuous_id
        · simp only [Fin.snoc_castSucc]; exact continuous_const
      have hφ_cont : Continuous φ := hG_smooth.continuous.comp hsnoc_cont
      have hφ_eq : ∀ s, φ s = (euclidNormSq (x i) + s ^ 2 - R ^ 2) ^ 2 := fun s ↦ by
        dsimp only [φ]
        rw [hG_eq]
        have hinit : Fin.init (Fin.snoc (α := fun _ ↦ ℝ) (x i) s) = x i := by
          ext j; simp [Fin.init]
        have hP0 : evalExpPoly hr P (x i) = 0 := hxS i
        have hnsq : euclidNormSq (Fin.snoc (α := fun _ ↦ ℝ) (x i) s) =
            euclidNormSq (x i) + s ^ 2 := by
          rw [euclidNormSq_def, Fin.sum_univ_castSucc, euclidNormSq_def]
          simp
        rw [hinit, hP0, hnsq]; ring
      have hφ0 : φ s₀ = 0 := by
        rw [hφ_eq, Real.sq_sqrt (sub_nonneg.2 (hx_lt_R2 i).le)]
        ring
      have hs0_le_s1 : s₀ ≤ s₁ := by
        dsimp only [s₁]
        have := Real.sqrt_nonneg (R ^ 2 + Real.sqrt ε + 1)
        linarith
      have hφ1 : ε ≤ φ s₁ := by
        rw [hφ_eq]
        have h0 : 0 ≤ euclidNormSq (x i) := euclidNormSq_nonneg (x i)
        have h1 : 0 ≤ s₀ := Real.sqrt_nonneg _
        have h2 : 0 ≤ Real.sqrt (R ^ 2 + Real.sqrt ε + 1) := Real.sqrt_nonneg _
        have h3 : R ^ 2 + Real.sqrt ε + 1 ≤ s₁ ^ 2 := by
          have ha : Real.sqrt (R ^ 2 + Real.sqrt ε + 1) ≤ s₁ := by dsimp only [s₁]; linarith
          have hb : 0 ≤ R ^ 2 + Real.sqrt ε + 1 := by positivity
          calc R ^ 2 + Real.sqrt ε + 1
            _ = (Real.sqrt (R ^ 2 + Real.sqrt ε + 1)) ^ 2 := (Real.sq_sqrt hb).symm
            _ ≤ s₁ ^ 2 := sq_le_sq' (by linarith) ha
        have h4 : Real.sqrt ε ≤ euclidNormSq (x i) + s₁ ^ 2 - R ^ 2 := by linarith
        have h5 : (Real.sqrt ε) ^ 2 ≤ (euclidNormSq (x i) + s₁ ^ 2 - R ^ 2) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg ε]) h4
        rwa [Real.sq_sqrt hε_pos.le] at h5
      have hmem_Icc : ε ∈ Set.Icc (φ s₀) (φ s₁) := ⟨by linarith, hφ1⟩
      obtain ⟨s, _, hs_eq⟩ := intermediate_value_Icc hs0_le_s1 hφ_cont.continuousOn hmem_Icc
      refine ⟨Fin.snoc (α := fun _ ↦ ℝ) (x i) s, hs_eq, ?_⟩
      change Fin.init (Fin.snoc (α := fun _ ↦ ℝ) (x i) s) ∈ V i
      have hinit : Fin.init (Fin.snoc (α := fun _ ↦ ℝ) (x i) s) = x i := by
        ext j; simp [Fin.init]
      rw [hinit]
      exact hxV i
    have hdist_cont : Continuous fun z : Fin (n + 1) → ℝ ↦ euclidNormSq (z - z₀) :=
      continuous_euclidNormSq.comp (continuous_id.sub continuous_const)
    obtain ⟨zi, ⟨hziG, hziW⟩, hzi_min⟩ :=
      hKi_cpt.exists_isMinOn hKi_ne hdist_cont.continuousOn
    obtain ⟨lam, hlam⟩ := lagrange_multiplier_level_set hG_smooth hG_fd (hW_open i) hziW hziG
      (hε_regG zi hziG) (fun w hwW hwG ↦ hzi_min ⟨hwG, hwW⟩)
    exact ⟨zi, hziW, lam, hziG, hlam⟩
  choose zSol hzSol_W lamSol hzSol_G hzSol_lag using hpick_sol
  -- Step 6: Lift to `(n + 2) × (n + 2)` nonsingular exponential-polynomial system `Qsys`.
  let embed2 : Fin (n + 1) ⊕ Fin r → Fin (n + 2) ⊕ Fin r :=
    Sum.elim (fun i ↦ Sum.inl i.castSucc) Sum.inr
  let lift2 : MvPolynomial (Fin (n + 1) ⊕ Fin r) ℝ →ₐ[ℝ]
      MvPolynomial (Fin (n + 2) ⊕ Fin r) ℝ :=
    MvPolynomial.rename embed2
  have hlift2_eval : ∀ (R : MvPolynomial (Fin (n + 1) ⊕ Fin r) ℝ) (u : Fin (n + 2) → ℝ),
      evalExpPoly hr2 (lift2 R) u = evalExpPoly hr1 R (Fin.init u) := by
    intro R u
    rw [evalExpPoly_def, evalExpPoly_def, MvPolynomial.eval_rename]
    refine congrArg (fun f ↦ MvPolynomial.eval f R) (funext fun s ↦ ?_)
    rcases s with j | j
    · simp [embed2, Fin.init]
    · simp [embed2, Fin.init]
  let lamVar : MvPolynomial (Fin (n + 2) ⊕ Fin r) ℝ :=
    MvPolynomial.X (Sum.inl (Fin.last (n + 1)))
  let Qsys : Fin (n + 2) → MvPolynomial (Fin (n + 2) ⊕ Fin r) ℝ :=
    Fin.snoc
      (fun j : Fin (n + 1) ↦
        MvPolynomial.X (Sum.inl j.castSucc) -
          lamVar * lift2 (partialExpPoly j Gpoly) - MvPolynomial.C (z₀ j))
      (lift2 Gpoly - MvPolynomial.C ε)
  have hQsys_deg : ∀ i, (Qsys i).totalDegree ≤ dG + 2 := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Qsys, Fin.snoc_last]
      have h1 : (lift2 Gpoly).totalDegree ≤ dG :=
        (MvPolynomial.totalDegree_rename_le embed2 Gpoly).trans hGpoly_deg
      exact (totalDegree_sub_le_comp _ _).trans
        (max_le (by omega) (by rw [MvPolynomial.totalDegree_C]; omega))
    · simp only [Qsys, Fin.snoc_castSucc]
      have hpart : (lift2 (partialExpPoly j Gpoly)).totalDegree ≤ dG + 1 :=
        (MvPolynomial.totalDegree_rename_le embed2 _).trans
          ((totalDegree_partialExpPoly_le j Gpoly).trans (Nat.add_le_add_right hGpoly_deg 1))
      have hmul : (lamVar * lift2 (partialExpPoly j Gpoly)).totalDegree ≤ dG + 2 :=
        (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_X]; omega)
      have hsub1 : (MvPolynomial.X (Sum.inl j.castSucc) -
          lamVar * lift2 (partialExpPoly j Gpoly)).totalDegree ≤ dG + 2 :=
        (totalDegree_sub_le_comp _ _).trans
          (max_le (by rw [MvPolynomial.totalDegree_X]; omega) hmul)
      exact (totalDegree_sub_le_comp _ _).trans
        (max_le hsub1 (by rw [MvPolynomial.totalDegree_C]; omega))
  -- Relate `u ↦ evalExpPoly hr2 (Qsys ·) u` to `Ψ` via `toPair` and `fromPair`.
  let proj2 : ∀ j : Fin (n + 2), (Fin (n + 2) → ℝ) →L[ℝ] ℝ :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) ↦ ℝ) j
  let proj1 : ∀ j : Fin (n + 1), (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j
  let toPair : (Fin (n + 2) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) × ℝ :=
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.prod
        (ContinuousLinearMap.pi fun j : Fin (n + 1) ↦ proj2 j.castSucc)
        (proj2 (Fin.last (n + 1))))
      (ContinuousLinearMap.pi fun j : Fin (n + 2) ↦
        Fin.lastCases
          (ContinuousLinearMap.snd ℝ (Fin (n + 1) → ℝ) ℝ)
          (fun k ↦ (proj1 k).comp (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) ℝ)) j)
      (fun u ↦ by ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [proj1, proj2])
      (fun p ↦ by ext j <;> simp [proj1, proj2])
  let fromPair : (ℝ × (Fin (n + 1) → ℝ)) ≃L[ℝ] (Fin (n + 2) → ℝ) :=
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.pi fun j : Fin (n + 2) ↦
        Fin.lastCases
          (ContinuousLinearMap.fst ℝ ℝ (Fin (n + 1) → ℝ))
          (fun k ↦ (proj1 k).comp (ContinuousLinearMap.snd ℝ ℝ (Fin (n + 1) → ℝ))) j)
      (ContinuousLinearMap.prod
        (proj2 (Fin.last (n + 1)))
        (ContinuousLinearMap.pi fun j : Fin (n + 1) ↦ proj2 j.castSucc))
      (fun p ↦ by ext j <;> simp [proj1, proj2])
      (fun u ↦ by ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [proj1, proj2])
  have hQsys_eval : (fun u i ↦ evalExpPoly hr2 (Qsys i) u) =
      fun u ↦ fromPair (Ψ (toPair u) - (ε, z₀)) := by
    ext u i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Qsys, Fin.snoc_last]
      rw [evalExpPoly_def, map_sub, MvPolynomial.eval_C, ← evalExpPoly_def hr2 (lift2 Gpoly),
        hlift2_eval]
      simp only [fromPair, toPair, Ψ, proj1, proj2, ContinuousLinearEquiv.equivOfInverse_apply,
        ContinuousLinearMap.pi_apply, Fin.lastCases_last, ContinuousLinearMap.coe_fst',
        Prod.fst_sub, G]
      rfl
    · simp only [Qsys, Fin.snoc_castSucc]
      rw [evalExpPoly_def, map_sub, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Sum.elim_inl]
      have hlam_ev : MvPolynomial.eval
          (Sum.elim u (fun k : Fin r ↦ Real.exp (u ⟨k.1, by omega⟩))) lamVar =
          u (Fin.last (n + 1)) := by
        simp [lamVar]
      rw [hlam_ev, ← evalExpPoly_def hr2 (lift2 (partialExpPoly j Gpoly)), hlift2_eval]
      simp only [fromPair, toPair, Ψ, proj1, proj2, ContinuousLinearEquiv.equivOfInverse_apply,
        ContinuousLinearMap.pi_apply, Fin.lastCases_castSucc, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd', Prod.snd_sub,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, gradG]
      rfl
  -- Define `L` pairwise distinct nonsingular solutions `uSol i = Fin.snoc (zSol i) (lamSol i)`.
  let uSol : Fin L → Fin (n + 2) → ℝ :=
    fun i ↦ Fin.snoc (α := fun _ ↦ ℝ) (zSol i) (lamSol i)
  have huSol_pair : ∀ i, toPair (uSol i) = (zSol i, lamSol i) := fun i ↦ by
    ext j <;> simp [toPair, proj2, uSol]
  have huSol_inj : Function.Injective uSol := by
    intro i j heq
    by_contra hij
    have hz : zSol i = zSol j := by
      have h := congrArg (fun u ↦ (toPair u).1) heq
      simpa [huSol_pair] using h
    exact Set.disjoint_left.1 (hW_disj hij) (hzSol_W i) (hz ▸ hzSol_W j)
  have huSol_mem : ∀ i, (∀ k, evalExpPoly hr2 (Qsys k) (uSol i) = 0) ∧
      (expJacobian hr2 Qsys (uSol i)).det ≠ 0 := by
    intro i
    have hΨeq : Ψ (zSol i, lamSol i) = (ε, z₀) := by
      ext
      · exact hzSol_G i
      · simp only [Ψ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have h := congrFun (hzSol_lag i) ‹_›
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
        linarith
    refine ⟨fun k ↦ ?_, ?_⟩
    · have h := congrFun (congrFun hQsys_eval (uSol i)) k
      rw [h, huSol_pair i, hΨeq, sub_self, map_zero, Pi.zero_apply]
    · have hfd1 := hasFDerivAt_evalExpPoly_pi hr2 Qsys (uSol i)
      have hΨ_diff : DifferentiableAt ℝ Ψ (toPair (uSol i)) :=
        (hΨ_smooth.differentiable (by simp)).differentiableAt
      have hfd2 : HasFDerivAt (fun u ↦ fromPair (Ψ (toPair u) - (ε, z₀)))
          (fromPair.toContinuousLinearMap.comp
            ((fderiv ℝ Ψ (toPair (uSol i))).comp toPair.toContinuousLinearMap)) (uSol i) := by
        have h1 : HasFDerivAt (fun p ↦ Ψ p - (ε, z₀)) (fderiv ℝ Ψ (toPair (uSol i)))
            (toPair (uSol i)) := hΨ_diff.hasFDerivAt.sub_const (ε, z₀)
        exact fromPair.hasFDerivAt.comp (uSol i) (h1.comp (uSol i) toPair.hasFDerivAt)
      rw [hQsys_eval] at hfd1
      have hlin_eq := hfd1.unique hfd2
      have hsurj : Function.Surjective ((expJacobian hr2 Qsys (uSol i)).mulVecLin) := by
        change Function.Surjective ((expJacobian hr2 Qsys (uSol i)).mulVecLin.toContinuousLinearMap)
        rw [hlin_eq]
        exact fromPair.surjective.comp
          ((hregΨ _ (by rw [huSol_pair i]; exact hΨeq)).comp toPair.surjective)
      have hbij : Function.Bijective ((expJacobian hr2 Qsys (uSol i)).mulVecLin) :=
        ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
      intro hdet0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
      exact hv_ne (hbij.1 (by simpa using hv0))
  have hZ := hK Qsys hQsys_deg
  have hsub : Set.range uSol ⊆ {u | (∀ k, evalExpPoly hr2 (Qsys k) u = 0) ∧
      (expJacobian hr2 Qsys u).det ≠ 0} := by
    rintro _ ⟨i, rfl⟩; exact huSol_mem i
  have hle := Set.ncard_le_ncard hsub hZ.1
  rw [Set.ncard_range_of_injective huSol_inj, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  exact hle.trans hZ.2

/-- **Khovanskii's Uniform Bound on Connected Components (Finite System)**: for every `m, n, r, d`
with `r ≤ n`, there exists `K` such that every finite system of `m` exponential-polynomial
equations of degree `≤ d` has at most `K` connected components. -/
theorem exists_khovanskii_system_component_bound (m n r d : ℕ) (hr : r ≤ n) :
    ∃ K : ℕ, ∀ (P : Fin m → MvPolynomial (Fin n ⊕ Fin r) ℝ),
      (∀ i, (P i).totalDegree ≤ d) →
      let S : Set (Fin n → ℝ) := {x | ∀ i, evalExpPoly hr (P i) x = 0}
      let C : Set (Set (Fin n → ℝ)) := (fun x ↦ connectedComponentIn S x) '' S
      C.Finite ∧ C.ncard ≤ K := by
  obtain ⟨K, hK⟩ := exists_khovanskii_single_component_bound n r (2 * d) hr
  refine ⟨K, fun P hPdeg ↦ ?_⟩
  let Q : MvPolynomial (Fin n ⊕ Fin r) ℝ := ∑ i : Fin m, (P i) ^ 2
  have hQdeg : Q.totalDegree ≤ 2 * d :=
    totalDegree_finset_sum_le_comp _ _ (2 * d) fun i _ ↦
      (totalDegree_sq_le (P i)).trans (by have := hPdeg i; omega)
  have hset : {x : Fin n → ℝ | ∀ i, evalExpPoly hr (P i) x = 0} =
      {x : Fin n → ℝ | evalExpPoly hr Q x = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Q, evalExpPoly_def, map_sum, map_pow]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
    simp
  dsimp only
  rw [hset]
  exact hK Q hQdeg

/-- **Khovanskii's Uniform Bound on Connected Components (Basic Semianalytic Exponential Set)**:
for every `p, q, n, r, d` with `r ≤ n`, there exists `K` such that every basic set
`{x | (∀ i, evalExpPoly hr (P i) x = 0) ∧ (∀ j, 0 < evalExpPoly hr (Q j) x)}` of
degree `≤ d` has at most `K` connected components. -/
theorem exists_khovanskii_basic_component_bound (p q n r d : ℕ) (hr : r ≤ n) :
    ∃ K : ℕ, ∀ (P : Fin p → MvPolynomial (Fin n ⊕ Fin r) ℝ)
      (Q : Fin q → MvPolynomial (Fin n ⊕ Fin r) ℝ),
      (∀ i, (P i).totalDegree ≤ d) → (∀ j, (Q j).totalDegree ≤ d) →
      let S : Set (Fin n → ℝ) :=
        {x | (∀ i, evalExpPoly hr (P i) x = 0) ∧ (∀ j, 0 < evalExpPoly hr (Q j) x)}
      let C : Set (Set (Fin n → ℝ)) := (fun x ↦ connectedComponentIn S x) '' S
      C.Finite ∧ C.ncard ≤ K := by
  have hr' : r ≤ n + q := by omega
  obtain ⟨K, hK⟩ := exists_khovanskii_system_component_bound (p + q) (n + q) r (d + 2) hr'
  refine ⟨K, fun P Q hPdeg hQdeg ↦ ?_⟩
  let embed : Fin n ⊕ Fin r → Fin (n + q) ⊕ Fin r :=
    Sum.elim (fun i ↦ Sum.inl (Fin.castAdd q i)) Sum.inr
  let lift : MvPolynomial (Fin n ⊕ Fin r) ℝ →ₐ[ℝ]
      MvPolynomial (Fin (n + q) ⊕ Fin r) ℝ :=
    MvPolynomial.rename embed
  let proj : (Fin (n + q) → ℝ) → (Fin n → ℝ) := fun z i ↦ z (Fin.castAdd q i)
  have hlift_eval : ∀ (R : MvPolynomial (Fin n ⊕ Fin r) ℝ) (z : Fin (n + q) → ℝ),
      evalExpPoly hr' (lift R) z = evalExpPoly hr R (proj z) := by
    intro R z
    rw [evalExpPoly_def, evalExpPoly_def, MvPolynomial.eval_rename]
    refine congrArg (fun f ↦ MvPolynomial.eval f R) (funext fun s ↦ ?_)
    rcases s with j | j
    · simp [embed, proj]
    · simp [embed, proj, Fin.castAdd]
  let sys : Fin (p + q) → MvPolynomial (Fin (n + q) ⊕ Fin r) ℝ :=
    Fin.addCases (fun i ↦ lift (P i))
      (fun j ↦ (MvPolynomial.X (Sum.inl (Fin.natAdd n j))) ^ 2 * lift (Q j) - 1)
  have hsys_deg : ∀ k, (sys k).totalDegree ≤ d + 2 := fun k ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [sys, Fin.addCases_left]
      exact ((MvPolynomial.totalDegree_rename_le embed _).trans (hPdeg i)).trans (by omega)
    · simp only [sys, Fin.addCases_right]
      have h1 : ((MvPolynomial.X (Sum.inl (Fin.natAdd n j)) :
          MvPolynomial (Fin (n + q) ⊕ Fin r) ℝ) ^ 2).totalDegree ≤ 2 :=
        (totalDegree_sq_le _).trans (by simp [MvPolynomial.totalDegree_X])
      have h2 : (lift (Q j)).totalDegree ≤ d :=
        (MvPolynomial.totalDegree_rename_le embed _).trans (hQdeg j)
      have hmul : ((MvPolynomial.X (Sum.inl (Fin.natAdd n j))) ^ 2 * lift (Q j)).totalDegree ≤
          d + 2 := (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      have hC1 : (1 : MvPolynomial (Fin (n + q) ⊕ Fin r) ℝ).totalDegree = 0 := by
        rw [← MvPolynomial.C_1, MvPolynomial.totalDegree_C]
      exact (totalDegree_sub_le_comp _ _).trans (max_le hmul (by omega))
  let T : Set (Fin (n + q) → ℝ) := {z | ∀ k, evalExpPoly hr' (sys k) z = 0}
  let S : Set (Fin n → ℝ) :=
    {x | (∀ i, evalExpPoly hr (P i) x = 0) ∧ (∀ j, 0 < evalExpPoly hr (Q j) x)}
  have himg : proj '' T = S := by
    ext x
    constructor
    · rintro ⟨z, hzT, rfl⟩
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have h := hzT (Fin.castAdd q i)
        simpa [sys, hlift_eval] using h
      · have h := hzT (Fin.natAdd p j)
        simp only [sys, Fin.addCases_right] at h
        rw [evalExpPoly_def, map_sub, map_mul, map_pow, MvPolynomial.eval_X, map_one,
          Sum.elim_inl, ← evalExpPoly_def hr' (lift (Q j)), hlift_eval] at h
        have hprod : (z (Fin.natAdd n j)) ^ 2 * evalExpPoly hr (Q j) (proj z) = 1 := by linarith
        have hne0 : z (Fin.natAdd n j) ≠ 0 := fun h0 ↦ by simp [h0] at hprod
        have hsq_pos : 0 < (z (Fin.natAdd n j)) ^ 2 := sq_pos_of_ne_zero hne0
        nlinarith
    · rintro ⟨hPx, hQx⟩
      let z : Fin (n + q) → ℝ :=
        Fin.addCases x (fun j ↦ (Real.sqrt (evalExpPoly hr (Q j) x))⁻¹)
      have hproj_z : proj z = x := by
        ext i; simp [proj, z]
      refine ⟨z, fun k ↦ ?_, hproj_z⟩
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [sys, hlift_eval, hproj_z, hPx i]
      · simp only [sys, Fin.addCases_right]
        rw [evalExpPoly_def, map_sub, map_mul, map_pow, MvPolynomial.eval_X, map_one,
          Sum.elim_inl, ← evalExpPoly_def hr' (lift (Q j)), hlift_eval, hproj_z]
        simp only [z, Fin.addCases_right]
        rw [inv_pow, Real.sq_sqrt (hQx j).le, inv_mul_cancel₀ (hQx j).ne', sub_self]
  have hT := hK sys hsys_deg
  have hproj_cont : Continuous proj := continuous_pi fun i ↦ continuous_apply (Fin.castAdd q i)
  change ((fun x ↦ connectedComponentIn S x) '' S).Finite ∧
    ((fun x ↦ connectedComponentIn S x) '' S).ncard ≤ K
  rw [← himg]
  exact ncard_connectedComponentIn_image_le hproj_cont.continuousOn hT.1 hT.2

end Real
