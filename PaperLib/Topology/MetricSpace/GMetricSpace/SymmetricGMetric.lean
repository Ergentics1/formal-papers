module

public import PaperLib.Topology.MetricSpace.GMetricSpace.Basic

import Mathlib.Tactic

/-!
# Mustafa–Sims $G$-Metrics and Order-$2$ $g$-Metrics

This module establishes the exact equivalence between Mustafa–Sims $G$-metrics and Choi–Kim–Yang
order-$2$ $g$-metrics, characterizes symmetric Mustafa–Sims $G$-metrics via non-strict range
monotonicity, and exhibits a concrete asymmetric Mustafa–Sims $G$-metric (hence asymmetric
order-$2$ $g$-metric) on `Bool`:

1. **Order-$2$ equivalence**: every Mustafa–Sims $G$-metric $G$ (symmetric or asymmetric) induces
   a Choi–Kim–Yang order-$2$ $g$-metric `(v : Fin 3 → X) ↦ G (v 0) (v 1) (v 2)`
   (`PaperLib.GMetric.isGMetric_two_of_mustafaSims`,
   `PaperLib.GMetric.isGMetric_two_iff_mustafaSims`, `PaperLib.GMetric.isGMetric_two_iff`).
2. **Symmetric $G$-metrics via non-strict range monotonicity**: an order-$2$ $g$-metric satisfies
   non-strict range monotonicity $\operatorname{range}(u) \subseteq \operatorname{range}(v) \implies
   g(u) \le g(v)$ if and only if the underlying Mustafa–Sims $G$-metric is symmetric, i.e.,
   $G(x, x, y) = G(y, y, x)$ for all $x, y \in X$
   (`PaperLib.GMetric.isGMetric_two_range_mono_iff_symmetric`).
3. **Asymmetric witness on `Bool`**: `PaperLib.GMetric.asymMustafaSims` is a genuine Mustafa–Sims
   $G$-metric on `Bool` (`PaperLib.GMetric.isMustafaSimsGMetric_asymMustafaSims`) and therefore an
   order-$2$ $g$-metric (`PaperLib.GMetric.isGMetric_asymMustafaSims`) that fails two-point
   symmetry (`PaperLib.GMetric.not_symm_asymMustafaSims`), since
   `asymMustafaSims false false true = 1 ≠ 2 = asymMustafaSims true true false`.

## Main definitions

- `PaperLib.GMetric.asymMustafaSims`: explicit asymmetric Mustafa–Sims $G$-metric on `Bool`.

## Main results

- `PaperLib.GMetric.isGMetric_two_of_mustafaSims`,
  `PaperLib.GMetric.isGMetric_two_iff_mustafaSims`, `PaperLib.GMetric.isGMetric_two_iff`:
  exact equivalence between Mustafa–Sims $G$-metrics and Choi–Kim–Yang order-$2$ $g$-metrics.
- `PaperLib.GMetric.isGMetric_two_range_mono_iff_symmetric`: characterization of symmetric
  order-$2$ $g$-metrics via non-strict range monotonicity.
- `PaperLib.GMetric.asymMustafaSims_def`, `PaperLib.GMetric.asymMustafaSims_self`,
  `PaperLib.GMetric.asymMustafaSims_false_false_false`,
  `PaperLib.GMetric.asymMustafaSims_true_true_true`,
  `PaperLib.GMetric.asymMustafaSims_false_false_true`,
  `PaperLib.GMetric.asymMustafaSims_false_true_false`,
  `PaperLib.GMetric.asymMustafaSims_true_false_false`,
  `PaperLib.GMetric.asymMustafaSims_true_true_false`,
  `PaperLib.GMetric.asymMustafaSims_true_false_true`,
  `PaperLib.GMetric.asymMustafaSims_false_true_true`: evaluation lemmas for
  `PaperLib.GMetric.asymMustafaSims`.
- `PaperLib.GMetric.isMustafaSimsGMetric_asymMustafaSims`,
  `PaperLib.GMetric.isGMetric_asymMustafaSims`, `PaperLib.GMetric.not_symm_asymMustafaSims`:
  verification that `PaperLib.GMetric.asymMustafaSims` is an asymmetric Mustafa–Sims $G$-metric
  and order-$2$ $g$-metric on `Bool`.

## References

- Z. Mustafa and B. Sims, *A new approach to generalized metric spaces*, J. Nonlinear Convex
  Anal. (2006).
- H. Choi, S. Kim, and S. Y. Yang (2018), arXiv:1804.03651.
- W. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, Cham (2014),
  doi:10.1007/978-3-319-10927-5.

## Tags

G-metric space, generalized metric space, symmetric G-metric, Mustafa–Sims, Choi–Kim–Yang
-/

public section

namespace PaperLib.GMetric

/-! ### Equivalence of Mustafa–Sims $G$-Metrics and Order-$2$ $g$-Metrics -/

section Characterization

private lemma le_of_range_ssubset_aux {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) {u : Fin 3 → X} {a b c : X}
    (hmem : ∀ i : Fin 3, u i = a ∨ u i = b) (hc : ∀ i : Fin 3, u i ≠ c) :
    G (u 0) (u 1) (u 2) ≤ G a b c := by
  rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1 <;> rcases hmem 2 with h2 | h2
  · rw [h0, h1, h2, hG.self]; exact hG.nonneg _ _ _
  · rw [h0, h1, h2]; exact hG.le_of_ne fun h ↦ hc 2 (h2.trans h.symm)
  · rw [h0, h1, h2, hG.symm_xzy]; exact hG.le_of_ne fun h ↦ hc 1 (h1.trans h.symm)
  · rw [h0, h1, h2, hG.symm_zyx, hG.symm_yxz a b c]
    exact hG.le_of_ne fun h ↦ hc 0 (h0.trans h.symm)
  · rw [h0, h1, h2, hG.symm_yzx]; exact hG.le_of_ne fun h ↦ hc 0 (h0.trans h.symm)
  · rw [h0, h1, h2, hG.symm_xzy, hG.symm_yxz a b c]
    exact hG.le_of_ne fun h ↦ hc 1 (h1.trans h.symm)
  · rw [h0, h1, h2, hG.symm_yxz a b c]
    exact hG.le_of_ne fun h ↦ hc 2 (h2.trans h.symm)
  · rw [h0, h1, h2, hG.self]; exact hG.nonneg _ _ _

private lemma le_of_range_ssubset {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) {u v : Fin 3 → X} (hsub : Set.range u ⊂ Set.range v) :
    G (u 0) (u 1) (u 2) ≤ G (v 0) (v 1) (v 2) := by
  rcases Set.exists_of_ssubset hsub with ⟨_, ⟨k, rfl⟩, hnot⟩
  have hc : ∀ i : Fin 3, u i ≠ v k := fun i hi ↦ hnot ⟨i, hi⟩
  have hmem : ∀ i : Fin 3, u i = v 0 ∨ u i = v 1 ∨ u i = v 2 := by
    intro i
    rcases hsub.subset ⟨i, rfl⟩ with ⟨j, hj⟩
    fin_cases j <;> simp [hj.symm]
  fin_cases k
  · rw [hG.symm_yzx (v 0) (v 1) (v 2)]
    refine le_of_range_ssubset_aux hG (fun i ↦ ?_) hc
    rcases hmem i with h | h | h
    · exact (hc i h).elim
    · exact Or.inl h
    · exact Or.inr h
  · rw [hG.symm_xzy (v 0) (v 1) (v 2)]
    refine le_of_range_ssubset_aux hG (fun i ↦ ?_) hc
    rcases hmem i with h | h | h
    · exact Or.inl h
    · exact (hc i h).elim
    · exact Or.inr h
  · refine le_of_range_ssubset_aux hG (fun i ↦ ?_) hc
    rcases hmem i with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hc i h).elim

private lemma pair_le_triple_symm {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hsym : ∀ x y, G x x y = G y y x) (a b c : X) :
    G a a b ≤ G a b c := by
  classical
  by_cases hcb : c = b
  · rw [hcb]
    exact le_of_eq ((hG.symm_zyx a b b).trans (hsym b a)).symm
  · exact hG.le_of_ne hcb

private lemma pair_le_of_mem_symm {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hsym : ∀ x y, G x x y = G y y x)
    {a b x y z : X} (ha : a = x ∨ a = y ∨ a = z) (hb : b = x ∨ b = y ∨ b = z) :
    G a a b ≤ G x y z := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb]
  · rw [hG.self]; exact hG.nonneg _ _ _
  · exact pair_le_triple_symm hG hsym x y z
  · rw [hG.symm_xzy x y z]; exact pair_le_triple_symm hG hsym x z y
  · rw [hG.symm_yxz x y z]; exact pair_le_triple_symm hG hsym y x z
  · rw [hG.self]; exact hG.nonneg _ _ _
  · rw [hG.symm_yzx x y z]; exact pair_le_triple_symm hG hsym y z x
  · rw [hG.symm_zxy x y z]; exact pair_le_triple_symm hG hsym z x y
  · rw [hG.symm_zyx x y z]; exact pair_le_triple_symm hG hsym z y x
  · rw [hG.self]; exact hG.nonneg _ _ _

private lemma le_of_range_subset_symm {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hsym : ∀ x y, G x x y = G y y x)
    {u v : Fin 3 → X} (hsub : Set.range u ⊆ Set.range v) :
    G (u 0) (u 1) (u 2) ≤ G (v 0) (v 1) (v 2) := by
  classical
  have hmem : ∀ i : Fin 3, u i = v 0 ∨ u i = v 1 ∨ u i = v 2 := by
    intro i
    rcases hsub ⟨i, rfl⟩ with ⟨j, hj⟩
    fin_cases j <;> simp [hj.symm]
  by_cases h01 : u 0 = u 1
  · by_cases h12 : u 1 = u 2
    · rw [h01, h12, hG.self]
      exact hG.nonneg _ _ _
    · rw [← h01]
      exact pair_le_of_mem_symm hG hsym (hmem 0) (hmem 2)
  · by_cases h20 : u 2 = u 0
    · rw [h20, hG.symm_xzy (u 0) (u 1) (u 0)]
      exact pair_le_of_mem_symm hG hsym (hmem 0) (hmem 1)
    · by_cases h21 : u 2 = u 1
      · rw [h21, hG.symm_zyx (u 0) (u 1) (u 1), hsym (u 1) (u 0)]
        exact pair_le_of_mem_symm hG hsym (hmem 0) (hmem 1)
      · have hinj : Function.Injective u := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all
        let f : Fin 3 → Fin 3 := fun i ↦ Classical.choose (hsub ⟨i, rfl⟩)
        have hf : ∀ i, v (f i) = u i := fun i ↦ Classical.choose_spec (hsub ⟨i, rfl⟩)
        have hfinj : Function.Injective f := by
          intro i j hij
          apply hinj
          rw [← hf i, ← hf j, hij]
        let σ : Equiv.Perm (Fin 3) :=
          Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
        have hσ : ∀ i, v (σ i) = u i := fun i ↦ hf i
        rw [← hσ 0, ← hσ 1, ← hσ 2]
        exact le_of_eq (hG.symm_perm σ v)

private lemma split_rect_ineq {X : Type*} {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    (s t : ℕ) (hst : s + t + 1 = 2) (u : Fin (s + 1) → X) (v : Fin (t + 1) → X) (w : X) :
    G (splitVec hst u v 0) (splitVec hst u v 1) (splitVec hst u v 2) ≤
      G (padConst 2 (s + 1) (by omega) u w 0) (padConst 2 (s + 1) (by omega) u w 1)
          (padConst 2 (s + 1) (by omega) u w 2) +
        G (padConst 2 (t + 1) (by omega) v w 0) (padConst 2 (t + 1) (by omega) v w 1)
          (padConst 2 (t + 1) (by omega) v w 2) := by
  have hs_cases : (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by omega
  rcases hs_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hs0 : splitVec hst u v 0 = u 0 := splitVec_lt hst u v (by decide)
    have hs1 : splitVec hst u v 1 = v 0 := splitVec_ge hst u v (by decide)
    have hs2 : splitVec hst u v 2 = v 1 := splitVec_ge hst u v (by decide)
    have hp10 : padConst 2 1 (by omega) u w 0 = u 0 := padConst_lt (by omega) u w (by decide)
    have hp11 : padConst 2 1 (by omega) u w 1 = w := padConst_ge (by omega) u w (by decide)
    have hp12 : padConst 2 1 (by omega) u w 2 = w := padConst_ge (by omega) u w (by decide)
    have hp20 : padConst 2 2 (by omega) v w 0 = v 0 := padConst_lt (by omega) v w (by decide)
    have hp21 : padConst 2 2 (by omega) v w 1 = v 1 := padConst_lt (by omega) v w (by decide)
    have hp22 : padConst 2 2 (by omega) v w 2 = w := padConst_ge (by omega) v w (by decide)
    rw [hs0, hs1, hs2, hp10, hp11, hp12, hp20, hp21, hp22, hG.symm_zxy (v 0) (v 1) w]
    exact hG.rect_ineq (u 0) (v 0) (v 1) w
  · have hs0 : splitVec hst u v 0 = u 0 := splitVec_lt hst u v (by decide)
    have hs1 : splitVec hst u v 1 = u 1 := splitVec_lt hst u v (by decide)
    have hs2 : splitVec hst u v 2 = v 0 := splitVec_ge hst u v (by decide)
    have hp10 : padConst 2 2 (by omega) u w 0 = u 0 := padConst_lt (by omega) u w (by decide)
    have hp11 : padConst 2 2 (by omega) u w 1 = u 1 := padConst_lt (by omega) u w (by decide)
    have hp12 : padConst 2 2 (by omega) u w 2 = w := padConst_ge (by omega) u w (by decide)
    have hp20 : padConst 2 1 (by omega) v w 0 = v 0 := padConst_lt (by omega) v w (by decide)
    have hp21 : padConst 2 1 (by omega) v w 1 = w := padConst_ge (by omega) v w (by decide)
    have hp22 : padConst 2 1 (by omega) v w 2 = w := padConst_ge (by omega) v w (by decide)
    rw [hs0, hs1, hs2, hp10, hp11, hp12, hp20, hp21, hp22, hG.symm_zxy (u 0) (u 1) (v 0),
      hG.symm_zxy (u 0) (u 1) w]
    linarith [hG.rect_ineq (v 0) (u 0) (u 1) w]

/-- Every Mustafa–Sims $G$-metric (symmetric or asymmetric) induces a Choi–Kim–Yang order-$2$
$g$-metric `(v : Fin 3 → X) ↦ G (v 0) (v 1) (v 2)`. -/
theorem isGMetric_two_of_mustafaSims {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) :
    IsGMetric 2 (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) := by
  rw [isGMetric_iff]
  refine ⟨by decide, fun v ↦ hG.nonneg (v 0) (v 1) (v 2), fun v ↦ ?_,
    fun σ v ↦ hG.symm_perm σ v, fun u v hsub ↦ le_of_range_ssubset hG hsub,
    split_rect_ineq hG⟩
  rw [hG.eq_zero_iff]
  constructor
  · rintro ⟨h01, h12⟩ i j
    fin_cases i <;> fin_cases j <;> simp_all
  · intro h
    exact ⟨h 0 1, h 1 2⟩

/-- A function $G : X \times X \times X \to \mathbb{R}$ induces a Choi–Kim–Yang order-$2$
$g$-metric if and only if $G$ is a Mustafa–Sims $G$-metric. -/
theorem isGMetric_two_iff_mustafaSims {X : Type*} {G : X → X → X → ℝ} :
    IsGMetric 2 (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) ↔ IsMustafaSimsGMetric G :=
  ⟨fun hg ↦ hg.isMustafaSimsGMetric, isGMetric_two_of_mustafaSims⟩

/-- A function $g : X^3 \to \mathbb{R}$ is a Choi–Kim–Yang order-$2$ $g$-metric if and only if
$(x, y, z) \mapsto g(x, y, z)$ is a Mustafa–Sims $G$-metric. -/
theorem isGMetric_two_iff {X : Type*} {g : (Fin 3 → X) → ℝ} :
    IsGMetric 2 g ↔ IsMustafaSimsGMetric (fun x y z ↦ g ![x, y, z]) := by
  have hfn : (fun v : Fin 3 → X ↦ g ![v 0, v 1, v 2]) = g := by
    ext v
    congr 1
    ext i
    fin_cases i <;> rfl
  conv_lhs => rw [← hfn]
  exact isGMetric_two_iff_mustafaSims (G := fun x y z ↦ g ![x, y, z])

/-- An order-$2$ $g$-metric $g : X^3 \to \mathbb{R}$ satisfies non-strict range monotonicity
($\operatorname{range}(u) \subseteq \operatorname{range}(v) \implies g(u) \le g(v)$) if and only
if $(x, y, z) \mapsto g(x, y, z)$ is a symmetric Mustafa–Sims $G$-metric
($g(x, x, y) = g(y, y, x)$ for all $x, y \in X$). -/
theorem isGMetric_two_range_mono_iff_symmetric {X : Type*} {g : (Fin 3 → X) → ℝ} :
    (IsGMetric 2 g ∧ ∀ u v : Fin 3 → X, Set.range u ⊆ Set.range v → g u ≤ g v) ↔
      IsMustafaSimsGMetric (fun x y z ↦ g ![x, y, z]) ∧ ∀ x y, g ![x, x, y] = g ![y, y, x] := by
  have hfn : ∀ v : Fin 3 → X, ![v 0, v 1, v 2] = v := fun v ↦ by
    ext i; fin_cases i <;> rfl
  constructor
  · rintro ⟨hg, hmono⟩
    refine ⟨isGMetric_two_iff.mp hg, fun x y ↦ le_antisymm ?_ ?_⟩
    · refine hmono ![x, x, y] ![y, y, x] ?_
      rintro w ⟨i, rfl⟩
      fin_cases i
      · exact ⟨2, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
    · refine hmono ![y, y, x] ![x, x, y] ?_
      rintro w ⟨i, rfl⟩
      fin_cases i
      · exact ⟨2, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
  · rintro ⟨hG, hsym⟩
    refine ⟨isGMetric_two_iff.mpr hG, fun u v hsub ↦ ?_⟩
    simpa only [hfn u, hfn v] using le_of_range_subset_symm hG hsym hsub

end Characterization

/-! ### Asymmetric Mustafa–Sims $G$-Metric Witness on `Bool` -/

section AsymmetricWitness

/-- Asymmetric Mustafa–Sims $G$-metric on `Bool`: assigns `0` when all three arguments coincide,
`2` when at least two arguments are `true` (and not all coincide), and `1` when at least two
arguments are `false` (and not all coincide). -/
@[expose] def asymMustafaSims (x y z : Bool) : ℝ :=
  if x = y ∧ y = z then 0 else if (x && y) || (x && z) || (y && z) then 2 else 1

/-- Definitional unfolding of `PaperLib.GMetric.asymMustafaSims`. -/
lemma asymMustafaSims_def (x y z : Bool) :
    asymMustafaSims x y z =
      if x = y ∧ y = z then 0 else if (x && y) || (x && z) || (y && z) then 2 else 1 := rfl

/-- Diagonal vanishing of `PaperLib.GMetric.asymMustafaSims`. -/
@[simp, grind =]
lemma asymMustafaSims_self (x : Bool) : asymMustafaSims x x x = 0 := by
  simp [asymMustafaSims_def]

/-- Evaluation of `PaperLib.GMetric.asymMustafaSims` at `(false, false, false)`. -/
lemma asymMustafaSims_false_false_false : asymMustafaSims false false false = 0 :=
  asymMustafaSims_self false

/-- Evaluation of `PaperLib.GMetric.asymMustafaSims` at `(true, true, true)`. -/
lemma asymMustafaSims_true_true_true : asymMustafaSims true true true = 0 :=
  asymMustafaSims_self true

/-- Evaluation of `PaperLib.GMetric.asymMustafaSims` at `(false, false, true)`. -/
@[simp, grind =]
lemma asymMustafaSims_false_false_true : asymMustafaSims false false true = 1 := by
  simp [asymMustafaSims_def]

/-- Evaluation of `PaperLib.GMetric.asymMustafaSims` at `(false, true, false)`. -/
@[simp, grind =]
lemma asymMustafaSims_false_true_false : asymMustafaSims false true false = 1 := by
  simp [asymMustafaSims_def]

/-- Evaluation of `PaperLib.GMetric.asymMustafaSims` at `(true, false, false)`. -/
@[simp, grind =]
lemma asymMustafaSims_true_false_false : asymMustafaSims true false false = 1 := by
  simp [asymMustafaSims_def]

/-- Evaluation of `PaperLib.GMetric.asymMustafaSims` at `(true, true, false)`. -/
@[simp, grind =]
lemma asymMustafaSims_true_true_false : asymMustafaSims true true false = 2 := by
  simp [asymMustafaSims_def]

/-- Evaluation of `PaperLib.GMetric.asymMustafaSims` at `(true, false, true)`. -/
@[simp, grind =]
lemma asymMustafaSims_true_false_true : asymMustafaSims true false true = 2 := by
  simp [asymMustafaSims_def]

/-- Evaluation of `PaperLib.GMetric.asymMustafaSims` at `(false, true, true)`. -/
@[simp, grind =]
lemma asymMustafaSims_false_true_true : asymMustafaSims false true true = 2 := by
  simp [asymMustafaSims_def]

/-- `PaperLib.GMetric.asymMustafaSims` satisfies all axioms of a Mustafa–Sims $G$-metric on
`Bool`. -/
theorem isMustafaSimsGMetric_asymMustafaSims : IsMustafaSimsGMetric asymMustafaSims := by
  rw [isMustafaSimsGMetric_iff]
  refine ⟨?_, asymMustafaSims_self, ?_, ?_, ?_, ?_⟩
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp
  · intro x y hxy
    cases x <;> cases y <;> simp_all
  · intro x y z hzy
    cases x <;> cases y <;> cases z <;> simp_all
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp
  · intro x y z a
    cases x <;> cases y <;> cases z <;> cases a <;>
      (simp only [asymMustafaSims_self, asymMustafaSims_false_false_true,
        asymMustafaSims_false_true_false, asymMustafaSims_true_false_false,
        asymMustafaSims_true_true_false, asymMustafaSims_true_false_true,
        asymMustafaSims_false_true_true]; norm_num)

/-- `PaperLib.GMetric.asymMustafaSims` induces a genuine Choi–Kim–Yang order-$2$ $g$-metric on
`Bool`. -/
theorem isGMetric_asymMustafaSims :
    IsGMetric 2 (fun v : Fin 3 → Bool ↦ asymMustafaSims (v 0) (v 1) (v 2)) :=
  isGMetric_two_of_mustafaSims isMustafaSimsGMetric_asymMustafaSims

/-- `PaperLib.GMetric.asymMustafaSims` is not symmetric, since
`asymMustafaSims false false true = 1 ≠ 2 = asymMustafaSims true true false`. -/
theorem not_symm_asymMustafaSims :
    ¬ ∀ x y : Bool, asymMustafaSims x x y = asymMustafaSims y y x := by
  intro hsym
  have h := hsym false true
  simp only [asymMustafaSims_false_false_true, asymMustafaSims_true_true_false] at h
  norm_num at h

end AsymmetricWitness

end PaperLib.GMetric
