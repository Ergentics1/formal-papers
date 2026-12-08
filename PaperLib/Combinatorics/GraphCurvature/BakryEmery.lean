/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Discrete Bakry–Émery and $p$-Bakry–Émery Curvature on Weighted Graphs

This module develops discrete $p$-Laplace and Bakry–Émery $\Gamma$-calculus on locally finite
weighted graphs `(G, w, μ)` modeled directly on Mathlib's `SimpleGraph V`, positive symmetric edge
weights `G.IsPosEdgeWeight w`, and positive vertex measures `μ : V → ℝ`. It covers combinatorial
metric balls, spheres, and the incomplete $2$-ball $B_2^{\mathrm{inc}}(u)$; the discrete
$p$-Laplacian $\Delta_p$, bilinear $\Gamma_{p, u}$, gradient $\Gamma_p$, and iterated
$\Gamma_{2, p}$ operators alongside their classical ($p = 2$) specializations; Wang's curvature-
dimension condition $CD_p(m, \mathcal{K})$ and its variational formulation for $m = \infty$; unit-
weight local expansions on degree-$1$ and degree-$2$ neighborhoods; Cartesian product additivity
and classical ($p = 2$) superadditivity of $\Gamma_2$; and concrete positive and negative witnesses
on `⊤ : SimpleGraph (Fin 2)`.

## Main declarations

- `SimpleGraph.incompleteTwoBall`: the incomplete $2$-ball subgraph obtained by deleting edges
  inside the $2$-sphere (building on `SimpleGraph.metricBall` and `SimpleGraph.metricSphere`).
- `SimpleGraph.pLaplacian`, `SimpleGraph.weightedLaplacian`, `SimpleGraph.pGammaBilin`,
  `SimpleGraph.pGamma`, `SimpleGraph.pGamma2`, `SimpleGraph.gammaBilin`, `SimpleGraph.gamma`,
  `SimpleGraph.gamma2`: discrete $p$-Laplacian and $p$-Bakry–Émery operators together with their
  classical $p = 2$ counterparts, nonnegativity, zero characterization, constant-shift invariance,
  iterative Leibniz identity, $2$-ball locality, and incomplete-$2$-ball invariance.
- `SimpleGraph.pLaplacian_unit_of_neighborFinset_singleton`,
  `SimpleGraph.pGamma_unit_of_neighborFinset_singleton`, `SimpleGraph.pGamma2_unit_leaf_path`,
  `SimpleGraph.pLaplacian_unit_of_neighborFinset_pair`,
  `SimpleGraph.pGamma_unit_of_neighborFinset_pair`, `SimpleGraph.pGamma2_unit_middle_path`:
  unit-weight local expansions on degree-$1$ and degree-$2$ neighborhoods.
- `SimpleGraph.SatisfiesCDpAt`, `SimpleGraph.SatisfiesCDpPosAt`, `SimpleGraph.SatisfiesCDp`,
  `SimpleGraph.SatisfiesCDpPos`, `SimpleGraph.SatisfiesCDpInftyAt`,
  `SimpleGraph.SatisfiesCDpInftyPosAt`, `SimpleGraph.SatisfiesCDpInfty`,
  `SimpleGraph.pCurvatureQuotientSetInfty`, `SimpleGraph.IsPCurvatureAt`,
  `SimpleGraph.IsPCurvatureInftyAt`, `SimpleGraph.pCurvatureAt`, `SimpleGraph.pCurvatureInftyAt`,
  `SimpleGraph.HasNegInftyPCurvatureInftyAt`, `SimpleGraph.SatisfiesCDAt`,
  `SimpleGraph.SatisfiesCDInftyAt`, `SimpleGraph.SatisfiesCD`, `SimpleGraph.SatisfiesCDInfty`,
  `SimpleGraph.IsBakryEmeryCurvatureAt`, `SimpleGraph.IsBakryEmeryCurvatureInftyAt`,
  `SimpleGraph.bakryEmeryCurvatureAt`, `SimpleGraph.bakryEmeryCurvatureInftyAt`,
  `SimpleGraph.exists_pos_eq_add_const_on_finset`:
  $CD_p(m, \mathcal{K})$ and classical $CD(m, \mathcal{K})$ predicates, equivalence of positive
  and real-valued test functions, variational infimum characterization, $-\infty$ divergence, and
  $p = 2$ bridges.
- `SimpleGraph.prodSliceRight`, `SimpleGraph.prodSliceLeft`,
  `SimpleGraph.sum_neighborFinset_boxProd`, `SimpleGraph.boxProd_gamma2_unit_sub_eq_sum_sq`,
  `SimpleGraph.boxProd_gamma2_unit_ge`, `SimpleGraph.boxProd_satisfiesCDInftyAt_min`:
  Cartesian product additivity for $\Delta_p$ and $\Gamma_p$, exact classical $\Gamma_2$ excess
  identity, and $CD(\infty, \cdot)$ stability under box products.
- `SimpleGraph.top_fin2_satisfiesCDAt`, `SimpleGraph.top_fin2_satisfiesCDInftyAt`,
  `SimpleGraph.top_fin2_not_satisfiesCDpAt_five`,
  `SimpleGraph.top_fin2_not_satisfiesCDpInftyAt_five`: non-vacuity and non-tautology witnesses on
  the nontrivial complete graph on `Fin 2`.

## References

- D. Bakry, M. Émery, *Diffusions hypercontractives*, Séminaire de probabilités XIX, Lecture Notes
  in Math. 1123, Springer, 1985, 177–206.
- S. Liu, N. Peyerimhoff, *Eigenvalue ratios of nonnegatively curved graphs*, Combin. Probab.
  Comput. 27 (2018), no. 5, 829–850.
- L. Wang, *$p$-Laplace operator in a connected finite graph*, Comm. Anal. Geom. 31 (2023), no. 9,
  2277–2305.
- X. Xu, W. Shen, L. Wang, *The $CD_p$ curvature condition on a graph*, Front. Math. 19 (2024),
  no. 1, 181–192.
- C. Hu, *A brief note about $p$-curvature on graphs*, arXiv:2601.16010, 2026.
-/

@[expose] public section

namespace SimpleGraph

section MetricBalls

variable {V : Type*}

/-- The incomplete $2$-ball subgraph `B_2^{inc}(u)` of `G` centered at `u`, keeping every edge of
`G` incident to at least one vertex at extended distance at most `1` from `u`. -/
def incompleteTwoBall (G : SimpleGraph V) (u : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (G.edist u x ≤ 1 ∨ G.edist u y ≤ 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

@[simp, grind =]
lemma incompleteTwoBall_adj (G : SimpleGraph V) (u x y : V) :
    (G.incompleteTwoBall u).Adj x y ↔ G.Adj x y ∧ (G.edist u x ≤ 1 ∨ G.edist u y ≤ 1) :=
  Iff.rfl

/-- The incomplete $2$-ball at `u` is a subgraph of `G`. -/
theorem incompleteTwoBall_le (G : SimpleGraph V) (u : V) : G.incompleteTwoBall u ≤ G :=
  fun _ _ h ↦ h.1

lemma incompleteTwoBall_adj_self_left (G : SimpleGraph V) (u v : V) :
    (G.incompleteTwoBall u).Adj u v ↔ G.Adj u v := by
  simp

lemma incompleteTwoBall_adj_of_adj {G : SimpleGraph V} {u v z : V} (huv : G.Adj u v) :
    (G.incompleteTwoBall u).Adj v z ↔ G.Adj v z := by
  simp [edist_eq_one_iff_adj.mpr huv]

/-- Local finiteness of `G.incompleteTwoBall u` inherited from a locally finite graph `G`. -/
noncomputable instance instLocallyFiniteIncompleteTwoBall (G : SimpleGraph V) [G.LocallyFinite]
    (u : V) : (G.incompleteTwoBall u).LocallyFinite := by
  classical
  intro x
  refine Fintype.ofFinset ((G.neighborFinset x).filter ((G.incompleteTwoBall u).Adj x)) fun y ↦ ?_
  simp only [Finset.mem_filter, mem_neighborFinset, mem_neighborSet, and_iff_right_iff_imp]
  exact fun h ↦ G.incompleteTwoBall_le u h

@[simp, grind =]
lemma incompleteTwoBall_neighborFinset_self (G : SimpleGraph V) [G.LocallyFinite] (u : V) :
    (G.incompleteTwoBall u).neighborFinset u = G.neighborFinset u := by
  ext v
  simp [mem_neighborFinset]

lemma incompleteTwoBall_neighborFinset_of_adj {G : SimpleGraph V} [G.LocallyFinite] {u v : V}
    (huv : G.Adj u v) : (G.incompleteTwoBall u).neighborFinset v = G.neighborFinset v := by
  ext z
  rw [mem_neighborFinset, mem_neighborFinset, incompleteTwoBall_adj_of_adj huv]

end MetricBalls

section Operators

variable {V : Type*}

private lemma abs_rpow_sub_two_mul_self_mul {p : ℝ} (hp : 0 < p) (a : ℝ) :
    |a| ^ (p - 2) * a * a = |a| ^ p := by
  by_cases ha : a = 0
  · simp [ha, Real.zero_rpow hp.ne']
  · have hpos : 0 < |a| := abs_pos.mpr ha
    calc |a| ^ (p - 2) * a * a
        = |a| ^ (p - 2) * |a| ^ (2 : ℝ) := by rw [mul_assoc, Real.rpow_two, sq_abs, sq]
      _ = |a| ^ ((p - 2) + 2) := (Real.rpow_add hpos (p - 2) 2).symm
      _ = |a| ^ p := by ring_nf

private lemma abs_rpow_sub_two_mul_sq {p : ℝ} (hp : 1 < p) (a : ℝ) :
    (|a| ^ (p - 2) * a) * (|a| ^ (p - 2) * a) = |a| ^ (2 * p - 2) := by
  by_cases ha : a = 0
  · have hpos : 0 < 2 * p - 2 := by linarith
    simp [ha, Real.zero_rpow hpos.ne']
  · have hpos : 0 < |a| := abs_pos.mpr ha
    calc (|a| ^ (p - 2) * a) * (|a| ^ (p - 2) * a)
        = (|a| ^ (p - 2) * |a| ^ (p - 2)) * (a * a) := by ring
      _ = |a| ^ ((p - 2) + (p - 2)) * |a| ^ (2 : ℝ) := by
          rw [← Real.rpow_add hpos, Real.rpow_two, sq_abs, sq]
      _ = |a| ^ (((p - 2) + (p - 2)) + 2) := (Real.rpow_add hpos _ _).symm
      _ = |a| ^ (2 * p - 2) := by ring_nf

section OperatorDefs

variable (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℝ) (μ : V → ℝ)

/-- The discrete $p$-Laplacian `Δ_p u(x)` on a locally finite weighted graph `(G, w, μ)`. -/
noncomputable def pLaplacian (p : ℝ) (u : V → ℝ) (x : V) : ℝ :=
  (μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w x y * (|u y - u x| ^ (p - 2) * (u y - u x))

lemma pLaplacian_def (p : ℝ) (u : V → ℝ) (x : V) :
    G.pLaplacian w μ p u x =
      (μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w x y * (|u y - u x| ^ (p - 2) * (u y - u x)) := rfl

/-- The classical discrete weighted Laplacian `Δ u(x)` on `(G, w, μ)`. -/
noncomputable def weightedLaplacian (u : V → ℝ) (x : V) : ℝ :=
  (μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w x y * (u y - u x)

lemma weightedLaplacian_def (u : V → ℝ) (x : V) :
    G.weightedLaplacian w μ u x =
      (μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) := rfl

/-- The bilinear $p$-carré du champ operator `Γ_{p, u}(f, g)(x)` on `(G, w, μ)`. -/
noncomputable def pGammaBilin (p : ℝ) (u f g : V → ℝ) (x : V) : ℝ :=
  ((p - 1) / 2) * (μ x)⁻¹ *
    ∑ y ∈ G.neighborFinset x, w x y * |u y - u x| ^ (p - 2) * (f y - f x) * (g y - g x)

lemma pGammaBilin_def (p : ℝ) (u f g : V → ℝ) (x : V) :
    G.pGammaBilin w μ p u f g x =
      ((p - 1) / 2) * (μ x)⁻¹ *
        ∑ y ∈ G.neighborFinset x, w x y * |u y - u x| ^ (p - 2) * (f y - f x) * (g y - g x) :=
  rfl

/-- The $p$-carré du champ operator `Γ_p f(x) := Γ_{p, f}(f, f)(x)` on `(G, w, μ)`. -/
noncomputable def pGamma (p : ℝ) (f : V → ℝ) (x : V) : ℝ :=
  G.pGammaBilin w μ p f f f x

lemma pGamma_def (p : ℝ) (f : V → ℝ) (x : V) :
    G.pGamma w μ p f x = G.pGammaBilin w μ p f f f x := rfl

/-- Wang's iterated $p$-carré du champ operator `Γ_{2, p} f(x)` on `(G, w, μ)`. -/
noncomputable def pGamma2 (p : ℝ) (f : V → ℝ) (x : V) : ℝ :=
  (1 / (p * (p - 1) * μ x)) *
      ∑ y ∈ G.neighborFinset x,
        w x y * |f y - f x| ^ (p - 2) * (G.pGamma w μ p f y - G.pGamma w μ p f x) -
    (1 / (p - 1) ^ 2) * G.pGammaBilin w μ p f f (G.pLaplacian w μ p f) x

lemma pGamma2_def (p : ℝ) (f : V → ℝ) (x : V) :
    G.pGamma2 w μ p f x =
      (1 / (p * (p - 1) * μ x)) *
          ∑ y ∈ G.neighborFinset x,
            w x y * |f y - f x| ^ (p - 2) * (G.pGamma w μ p f y - G.pGamma w μ p f x) -
        (1 / (p - 1) ^ 2) * G.pGammaBilin w μ p f f (G.pLaplacian w μ p f) x := rfl

/-- The classical bilinear carré du champ operator `Γ(f, g)(x)` on `(G, w, μ)`. -/
noncomputable def gammaBilin (f g : V → ℝ) (x : V) : ℝ :=
  (1 / 2) * (μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w x y * (f y - f x) * (g y - g x)

lemma gammaBilin_def (f g : V → ℝ) (x : V) :
    G.gammaBilin w μ f g x =
      (1 / 2) * (μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w x y * (f y - f x) * (g y - g x) := rfl

/-- The classical carré du champ operator `Γ f(x) := Γ(f, f)(x)` on `(G, w, μ)`. -/
noncomputable def gamma (f : V → ℝ) (x : V) : ℝ :=
  G.gammaBilin w μ f f x

lemma gamma_def (f : V → ℝ) (x : V) : G.gamma w μ f x = G.gammaBilin w μ f f x := rfl

/-- The classical iterated carré du champ operator `Γ_2 f(x)` on `(G, w, μ)`. -/
noncomputable def gamma2 (f : V → ℝ) (x : V) : ℝ :=
  (1 / 2) * G.weightedLaplacian w μ (G.gamma w μ f) x -
    G.gammaBilin w μ f (G.weightedLaplacian w μ f) x

lemma gamma2_def (f : V → ℝ) (x : V) :
    G.gamma2 w μ f x =
      (1 / 2) * G.weightedLaplacian w μ (G.gamma w μ f) x -
        G.gammaBilin w μ f (G.weightedLaplacian w μ f) x := rfl

@[simp]
lemma pLaplacian_const (p c : ℝ) (x : V) : G.pLaplacian w μ p (fun _ ↦ c) x = 0 := by
  simp [pLaplacian_def]

@[simp]
lemma pGamma_const (p c : ℝ) (x : V) : G.pGamma w μ p (fun _ ↦ c) x = 0 := by
  simp [pGamma_def, pGammaBilin_def]

@[simp]
lemma pGamma2_const (p c : ℝ) (x : V) : G.pGamma2 w μ p (fun _ ↦ c) x = 0 := by
  simp [pGamma2_def, pGammaBilin_def]

/-- Constant-shift invariance of `SimpleGraph.pLaplacian`. -/
theorem pLaplacian_add_const (p : ℝ) (u : V → ℝ) (c : ℝ) (x : V) :
    G.pLaplacian w μ p (fun v ↦ u v + c) x = G.pLaplacian w μ p u x := by
  simp [pLaplacian_def]

/-- Constant-shift invariance of `SimpleGraph.pGammaBilin` in each function argument. -/
theorem pGammaBilin_add_const (p : ℝ) (u f g : V → ℝ) (c₁ c₂ c₃ : ℝ) (x : V) :
    G.pGammaBilin w μ p (fun v ↦ u v + c₁) (fun v ↦ f v + c₂) (fun v ↦ g v + c₃) x =
      G.pGammaBilin w μ p u f g x := by
  simp [pGammaBilin_def]

/-- Constant-shift invariance of `SimpleGraph.pGamma`. -/
theorem pGamma_add_const (p : ℝ) (f : V → ℝ) (c : ℝ) (x : V) :
    G.pGamma w μ p (fun v ↦ f v + c) x = G.pGamma w μ p f x :=
  G.pGammaBilin_add_const w μ p f f f c c c x

/-- Constant-shift invariance of `SimpleGraph.pGamma2`. -/
theorem pGamma2_add_const (p : ℝ) (f : V → ℝ) (c : ℝ) (x : V) :
    G.pGamma2 w μ p (fun v ↦ f v + c) x = G.pGamma2 w μ p f x := by
  have hΔ : G.pLaplacian w μ p (fun v ↦ f v + c) = G.pLaplacian w μ p f :=
    funext (G.pLaplacian_add_const w μ p f c)
  have hΓ : G.pGamma w μ p (fun v ↦ f v + c) = G.pGamma w μ p f :=
    funext (G.pGamma_add_const w μ p f c)
  have hB : G.pGammaBilin w μ p (fun v ↦ f v + c) (fun v ↦ f v + c)
      (G.pLaplacian w μ p f) x = G.pGammaBilin w μ p f f (G.pLaplacian w μ p f) x := by
    simpa using G.pGammaBilin_add_const w μ p f f (G.pLaplacian w μ p f) c c 0 x
  rw [pGamma2_def, pGamma2_def, hΔ, hΓ, hB]
  simp

@[simp, grind =]
lemma pLaplacian_two (u : V → ℝ) (x : V) :
    G.pLaplacian w μ 2 u x = G.weightedLaplacian w μ u x := by
  simp [pLaplacian_def, weightedLaplacian_def]

@[simp, grind =]
lemma pGammaBilin_two (u f g : V → ℝ) (x : V) :
    G.pGammaBilin w μ 2 u f g x = G.gammaBilin w μ f g x := by
  simp only [pGammaBilin_def, gammaBilin_def, sub_self, Real.rpow_zero, mul_one]
  norm_num

@[simp, grind =]
lemma pGamma_two (f : V → ℝ) (x : V) : G.pGamma w μ 2 f x = G.gamma w μ f x := by
  simp [pGamma_def, gamma_def]

@[simp, grind =]
lemma pGamma2_two (f : V → ℝ) (x : V) : G.pGamma2 w μ 2 f x = G.gamma2 w μ f x := by
  have hΔ : G.pLaplacian w μ 2 f = G.weightedLaplacian w μ f := funext (G.pLaplacian_two w μ f)
  have hΓ : G.pGamma w μ 2 f = G.gamma w μ f := funext (G.pGamma_two w μ f)
  rw [pGamma2_def, gamma2_def, weightedLaplacian_def, hΔ, hΓ, pGammaBilin_two]
  simp only [sub_self, Real.rpow_zero, mul_one]
  ring

/-- Classical iterative Leibniz identity expressing `Γ(f, g)` in terms of `Δ`. -/
theorem gammaBilin_eq_weightedLaplacian_mul_sub (f g : V → ℝ) (x : V) :
    G.gammaBilin w μ f g x =
      (1 / 2) * (G.weightedLaplacian w μ (fun v ↦ f v * g v) x -
        f x * G.weightedLaplacian w μ g x - g x * G.weightedLaplacian w μ f x) := by
  rw [gammaBilin_def, weightedLaplacian_def, weightedLaplacian_def, weightedLaplacian_def]
  have hsum :
      (∑ y ∈ G.neighborFinset x, w x y * (f y - f x) * (g y - g x)) =
        (∑ y ∈ G.neighborFinset x, w x y * (f y * g y - f x * g x)) -
        f x * (∑ y ∈ G.neighborFinset x, w x y * (g y - g x)) -
        g x * (∑ y ∈ G.neighborFinset x, w x y * (f y - f x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  ring

/-- Classical iterative Leibniz identity for the diagonal carré du champ `Γ f`. -/
theorem gamma_eq_weightedLaplacian_sq_sub (f : V → ℝ) (x : V) :
    G.gamma w μ f x =
      (1 / 2) * G.weightedLaplacian w μ (fun v ↦ f v ^ 2) x -
        f x * G.weightedLaplacian w μ f x := by
  rw [gamma_def, gammaBilin_eq_weightedLaplacian_mul_sub]
  simp only [sq]
  ring

/-- `SimpleGraph.pLaplacian` at `x` is invariant under passing to `G.incompleteTwoBall x`. -/
theorem incompleteTwoBall_pLaplacian (p : ℝ) (u : V → ℝ) (x : V) :
    (G.incompleteTwoBall x).pLaplacian w μ p u x = G.pLaplacian w μ p u x := by
  simp [pLaplacian_def]

/-- `SimpleGraph.pGamma` at `x` is invariant under passing to `G.incompleteTwoBall x`. -/
theorem incompleteTwoBall_pGamma (p : ℝ) (f : V → ℝ) (x : V) :
    (G.incompleteTwoBall x).pGamma w μ p f x = G.pGamma w μ p f x := by
  simp [pGamma_def, pGammaBilin_def]

/-- `SimpleGraph.pGamma2` at `x` is invariant under passing to `G.incompleteTwoBall x`. -/
theorem incompleteTwoBall_pGamma2 (p : ℝ) (f : V → ℝ) (x : V) :
    (G.incompleteTwoBall x).pGamma2 w μ p f x = G.pGamma2 w μ p f x := by
  rw [pGamma2_def, pGamma2_def, incompleteTwoBall_neighborFinset_self, incompleteTwoBall_pGamma,
    pGammaBilin_def, pGammaBilin_def, incompleteTwoBall_neighborFinset_self,
    incompleteTwoBall_pLaplacian]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hnb := incompleteTwoBall_neighborFinset_of_adj ((G.mem_neighborFinset x y).mp hy)
    simp [pGamma_def, pGammaBilin_def, hnb]
  · congr 2
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hnb := incompleteTwoBall_neighborFinset_of_adj ((G.mem_neighborFinset x y).mp hy)
    simp [pLaplacian_def, hnb]

end OperatorDefs

/-- For `1 < p`, `G.pGamma w μ p f x` equals
`((p - 1) / 2) * (μ x)⁻¹ * ∑_{y ~ x} w x y * |f y - f x|^p`. -/
theorem pGamma_eq_sum {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ} {μ : V → ℝ}
    {p : ℝ} (hp : 1 < p) (f : V → ℝ) (x : V) :
    G.pGamma w μ p f x =
      ((p - 1) / 2) * (μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w x y * |f y - f x| ^ p := by
  rw [pGamma_def, pGammaBilin_def]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  calc w x y * |f y - f x| ^ (p - 2) * (f y - f x) * (f y - f x)
      = w x y * (|f y - f x| ^ (p - 2) * (f y - f x) * (f y - f x)) := by ring
    _ = w x y * |f y - f x| ^ p := by rw [abs_rpow_sub_two_mul_self_mul (by linarith)]

/-- Nonnegativity of `G.pGamma w μ p f x` for `1 ≤ p`, positive symmetric edge weights, and
`0 < μ x`. -/
theorem pGamma_nonneg {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ} {μ : V → ℝ}
    {p : ℝ} (hp : 1 ≤ p) (hw : G.IsPosEdgeWeight w) {x : V} (hμ : 0 < μ x) (f : V → ℝ) :
    0 ≤ G.pGamma w μ p f x := by
  rw [pGamma_def, pGammaBilin_def]
  refine mul_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hμ.le)) ?_
  refine Finset.sum_nonneg fun y hy ↦ ?_
  have hterm : w x y * |f y - f x| ^ (p - 2) * (f y - f x) * (f y - f x) =
      (w x y * |f y - f x| ^ (p - 2)) * ((f y - f x) * (f y - f x)) := by ring
  rw [hterm]
  exact mul_nonneg
    (mul_nonneg (hw.nonneg ((G.mem_neighborFinset x y).mp hy))
      (Real.rpow_nonneg (abs_nonneg _) _))
    (mul_self_nonneg _)

/-- Nonnegativity of `G.gamma w μ f x` under positive symmetric edge weights and `0 < μ x`. -/
theorem gamma_nonneg {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ} {μ : V → ℝ}
    (hw : G.IsPosEdgeWeight w) {x : V} (hμ : 0 < μ x) (f : V → ℝ) :
    0 ≤ G.gamma w μ f x := by
  simpa using pGamma_nonneg (p := 2) (by norm_num) hw hμ f

/-- For `1 < p`, positive edge weights, and `0 < μ x`, `G.pGamma w μ p f x = 0` holds if and only
if `f` is constant on the closed $1$-neighborhood of `x`. -/
theorem pGamma_eq_zero_iff {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ} {μ : V → ℝ}
    {p : ℝ} (hp : 1 < p) (hw : G.IsPosEdgeWeight w) {x : V} (hμ : 0 < μ x) (f : V → ℝ) :
    G.pGamma w μ p f x = 0 ↔ ∀ y ∈ G.neighborFinset x, f y = f x := by
  rw [pGamma_eq_sum hp]
  have hcoeff : 0 < ((p - 1) / 2) * (μ x)⁻¹ := mul_pos (by linarith) (inv_pos.mpr hμ)
  rw [mul_eq_zero, or_iff_right hcoeff.ne']
  have hnn : ∀ y ∈ G.neighborFinset x, 0 ≤ w x y * |f y - f x| ^ p := fun y hy ↦
    mul_nonneg (hw.nonneg ((G.mem_neighborFinset x y).mp hy)) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine forall₂_congr fun y hy ↦ ?_
  have hwpos : 0 < w x y := hw.pos ((G.mem_neighborFinset x y).mp hy)
  rw [mul_eq_zero, or_iff_right hwpos.ne', Real.rpow_eq_zero (abs_nonneg _) (by linarith),
    abs_eq_zero, sub_eq_zero]

/-- For positive edge weights and `0 < μ x`, `G.gamma w μ f x = 0` holds if and only if `f` agrees
with `f x` at every neighbor of `x`. -/
theorem gamma_eq_zero_iff {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ} {μ : V → ℝ}
    (hw : G.IsPosEdgeWeight w) {x : V} (hμ : 0 < μ x) (f : V → ℝ) :
    G.gamma w μ f x = 0 ↔ ∀ y ∈ G.neighborFinset x, f y = f x := by
  simpa using pGamma_eq_zero_iff (p := 2) (by norm_num) hw hμ f

private lemma mem_metricBall_one_self (G : SimpleGraph V) (x : V) : x ∈ G.metricBall x 1 := by
  simp

private lemma mem_metricBall_one_of_mem_neighborFinset {G : SimpleGraph V} [G.LocallyFinite]
    {x y : V} (hy : y ∈ G.neighborFinset x) : y ∈ G.metricBall x 1 := by
  rw [mem_metricBall_iff, edist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x y).mp hy)]
  rfl

private lemma mem_metricBall_two_of_mem_metricBall_one {G : SimpleGraph V} {x y : V}
    (hy : y ∈ G.metricBall x 1) : y ∈ G.metricBall x 2 := by
  rw [mem_metricBall_iff] at hy ⊢
  exact hy.trans (by norm_cast)

private lemma mem_metricBall_two_of_neighbor_neighbor {G : SimpleGraph V} [G.LocallyFinite]
    {x y z : V} (hy : y ∈ G.neighborFinset x) (hz : z ∈ G.neighborFinset y) :
    z ∈ G.metricBall x 2 := by
  rw [mem_metricBall_iff]
  have h1 : G.edist x y = 1 := edist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x y).mp hy)
  have h2 : G.edist y z = 1 := edist_eq_one_iff_adj.mpr ((G.mem_neighborFinset y z).mp hz)
  calc G.edist x z ≤ G.edist x y + G.edist y z := G.edist_triangle
    _ = 1 + 1 := by rw [h1, h2]
    _ = (2 : ℕ) := by norm_cast

/-- Locality of `SimpleGraph.pLaplacian`: it depends only on values in the closed $1$-ball. -/
theorem pLaplacian_congr {G : SimpleGraph V} [G.LocallyFinite] (w : V → V → ℝ) (μ : V → ℝ)
    (p : ℝ) {u₁ u₂ : V → ℝ} {x : V} (hu : ∀ v ∈ G.metricBall x 1, u₁ v = u₂ v) :
    G.pLaplacian w μ p u₁ x = G.pLaplacian w μ p u₂ x := by
  rw [pLaplacian_def, pLaplacian_def]
  congr 1
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [hu y (mem_metricBall_one_of_mem_neighborFinset hy), hu x (mem_metricBall_one_self G x)]

/-- Locality of `SimpleGraph.pGammaBilin`: it depends only on values in the closed $1$-ball. -/
theorem pGammaBilin_congr {G : SimpleGraph V} [G.LocallyFinite] (w : V → V → ℝ) (μ : V → ℝ)
    (p : ℝ) {u₁ u₂ f₁ f₂ g₁ g₂ : V → ℝ} {x : V}
    (hu : ∀ v ∈ G.metricBall x 1, u₁ v = u₂ v)
    (hf : ∀ v ∈ G.metricBall x 1, f₁ v = f₂ v)
    (hg : ∀ v ∈ G.metricBall x 1, g₁ v = g₂ v) :
    G.pGammaBilin w μ p u₁ f₁ g₁ x = G.pGammaBilin w μ p u₂ f₂ g₂ x := by
  rw [pGammaBilin_def, pGammaBilin_def]
  congr 1
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy1 := mem_metricBall_one_of_mem_neighborFinset hy
  have hx1 := mem_metricBall_one_self G x
  rw [hu y hy1, hu x hx1, hf y hy1, hf x hx1, hg y hy1, hg x hx1]

/-- Locality of `SimpleGraph.pGamma`: it depends only on values in the closed $1$-ball. -/
theorem pGamma_congr {G : SimpleGraph V} [G.LocallyFinite] (w : V → V → ℝ) (μ : V → ℝ)
    (p : ℝ) {f₁ f₂ : V → ℝ} {x : V} (hf : ∀ v ∈ G.metricBall x 1, f₁ v = f₂ v) :
    G.pGamma w μ p f₁ x = G.pGamma w μ p f₂ x :=
  pGammaBilin_congr w μ p hf hf hf

/-- Locality of `SimpleGraph.pGamma2`: it depends only on values in the closed $2$-ball. -/
theorem pGamma2_congr {G : SimpleGraph V} [G.LocallyFinite] (w : V → V → ℝ) (μ : V → ℝ)
    (p : ℝ) {f₁ f₂ : V → ℝ} {x : V} (hf : ∀ v ∈ G.metricBall x 2, f₁ v = f₂ v) :
    G.pGamma2 w μ p f₁ x = G.pGamma2 w μ p f₂ x := by
  have hf1 : ∀ v ∈ G.metricBall x 1, f₁ v = f₂ v := fun v hv ↦
    hf v (mem_metricBall_two_of_mem_metricBall_one hv)
  have hf_nb : ∀ y ∈ G.neighborFinset x, ∀ v ∈ G.metricBall y 1, f₁ v = f₂ v := by
    intro y hy v hv
    rw [mem_metricBall_iff, Nat.cast_one, edist_le_one_iff_adj_or_eq] at hv
    rcases hv with hyv | rfl
    · exact hf v (mem_metricBall_two_of_neighbor_neighbor hy ((G.mem_neighborFinset y v).mpr hyv))
    · exact hf1 y (mem_metricBall_one_of_mem_neighborFinset hy)
  have hΔ : ∀ v ∈ G.metricBall x 1, G.pLaplacian w μ p f₁ v = G.pLaplacian w μ p f₂ v := by
    intro v hv
    rw [mem_metricBall_iff, Nat.cast_one, edist_le_one_iff_adj_or_eq] at hv
    rcases hv with hxv | rfl
    · exact pLaplacian_congr w μ p (hf_nb v ((G.mem_neighborFinset x v).mpr hxv))
    · exact pLaplacian_congr w μ p hf1
  rw [pGamma2_def, pGamma2_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [hf1 y (mem_metricBall_one_of_mem_neighborFinset hy), hf1 x (mem_metricBall_one_self G x),
      pGamma_congr w μ p (hf_nb y hy), pGamma_congr w μ p hf1]
  · congr 1
    exact pGammaBilin_congr w μ p hf1 hf1 hΔ

section UnitWeights

variable (G : SimpleGraph V) [G.LocallyFinite]

/-- Unit-weight evaluation of `SimpleGraph.pLaplacian`. -/
theorem pLaplacian_unit (p : ℝ) (u : V → ℝ) (x : V) :
    G.pLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) p u x =
      ∑ y ∈ G.neighborFinset x, |u y - u x| ^ (p - 2) * (u y - u x) := by
  simp [pLaplacian_def]

/-- Unit-weight evaluation of `SimpleGraph.weightedLaplacian`. -/
theorem weightedLaplacian_unit (u : V → ℝ) (x : V) :
    G.weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) u x =
      ∑ y ∈ G.neighborFinset x, (u y - u x) := by
  simp [weightedLaplacian_def]

/-- Unit-weight evaluation of `SimpleGraph.pGammaBilin`. -/
theorem pGammaBilin_unit (p : ℝ) (u f g : V → ℝ) (x : V) :
    G.pGammaBilin (fun _ _ ↦ 1) (fun _ ↦ 1) p u f g x =
      ((p - 1) / 2) *
        ∑ y ∈ G.neighborFinset x, |u y - u x| ^ (p - 2) * (f y - f x) * (g y - g x) := by
  simp [pGammaBilin_def]

/-- Unit-weight evaluation of `SimpleGraph.pGamma` for `1 < p`. -/
theorem pGamma_unit_eq_sum {p : ℝ} (hp : 1 < p) (f : V → ℝ) (x : V) :
    G.pGamma (fun _ _ ↦ 1) (fun _ ↦ 1) p f x =
      ((p - 1) / 2) * ∑ y ∈ G.neighborFinset x, |f y - f x| ^ p := by
  simp [pGamma_eq_sum hp]

/-- Unit-weight evaluation of `SimpleGraph.pGamma2`. -/
theorem pGamma2_unit (p : ℝ) (f : V → ℝ) (x : V) :
    G.pGamma2 (fun _ _ ↦ 1) (fun _ ↦ 1) p f x =
      (1 / (p * (p - 1))) *
          ∑ y ∈ G.neighborFinset x,
            |f y - f x| ^ (p - 2) *
              (G.pGamma (fun _ _ ↦ 1) (fun _ ↦ 1) p f y -
                G.pGamma (fun _ _ ↦ 1) (fun _ ↦ 1) p f x) -
        (1 / (p - 1) ^ 2) *
          G.pGammaBilin (fun _ _ ↦ 1) (fun _ ↦ 1) p f f
            (G.pLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) p f) x := by
  simp [pGamma2_def]

end UnitWeights

/-- Unit-weight $p$-Laplacian at a vertex of degree `1`. -/
theorem pLaplacian_unit_of_neighborFinset_singleton {G : SimpleGraph V} [G.LocallyFinite]
    (p : ℝ) (f : V → ℝ) {u v : V} (hu : G.neighborFinset u = {v}) :
    G.pLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) p f u =
      |f v - f u| ^ (p - 2) * (f v - f u) := by
  rw [pLaplacian_unit, hu, Finset.sum_singleton]

/-- Unit-weight `pGamma` at a vertex of degree `1` for `1 < p`. -/
theorem pGamma_unit_of_neighborFinset_singleton {G : SimpleGraph V} [G.LocallyFinite]
    {p : ℝ} (hp : 1 < p) (f : V → ℝ) {u v : V} (hu : G.neighborFinset u = {v}) :
    G.pGamma (fun _ _ ↦ 1) (fun _ ↦ 1) p f u = ((p - 1) / 2) * |f v - f u| ^ p := by
  rw [pGamma_unit_eq_sum G hp, hu, Finset.sum_singleton]

/-- Unit-weight $p$-Laplacian at a vertex of degree `2`. -/
theorem pLaplacian_unit_of_neighborFinset_pair [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (p : ℝ) (f : V → ℝ) {u v₁ v₂ : V}
    (hu : G.neighborFinset u = {v₁, v₂}) (hv : v₁ ≠ v₂) :
    G.pLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) p f u =
      |f v₁ - f u| ^ (p - 2) * (f v₁ - f u) + |f v₂ - f u| ^ (p - 2) * (f v₂ - f u) := by
  rw [pLaplacian_unit, hu, Finset.sum_pair hv]

/-- Unit-weight `pGamma` at a vertex of degree `2` for `1 < p`. -/
theorem pGamma_unit_of_neighborFinset_pair [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {p : ℝ} (hp : 1 < p) (f : V → ℝ) {u v₁ v₂ : V}
    (hu : G.neighborFinset u = {v₁, v₂}) (hv : v₁ ≠ v₂) :
    G.pGamma (fun _ _ ↦ 1) (fun _ ↦ 1) p f u =
      ((p - 1) / 2) * (|f v₁ - f u| ^ p + |f v₂ - f u| ^ p) := by
  rw [pGamma_unit_eq_sum G hp, hu, Finset.sum_pair hv]

/-- Explicit unit-weight expansion of `Γ_{2, p} f(u)` at a leaf `u` adjacent to a degree-$2$
vertex `v` with neighbors `u` and `z` (`u ≠ z`), for `1 < p`. -/
theorem pGamma2_unit_leaf_path [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] {p : ℝ}
    (hp : 1 < p) (f : V → ℝ) {u v z : V} (hu : G.neighborFinset u = {v})
    (hv : G.neighborFinset v = {u, z}) (huz : u ≠ z) :
    G.pGamma2 (fun _ _ ↦ 1) (fun _ ↦ 1) p f u =
      (1 / (p - 1)) * |f v - f u| ^ (2 * p - 2) +
        (1 / (2 * p)) * |f v - f u| ^ (p - 2) * |f z - f v| ^ p -
        (1 / (2 * (p - 1))) * |f v - f u| ^ (p - 2) * |f z - f v| ^ (p - 2) *
          (f v - f u) * (f z - f v) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  rw [pGamma2_unit, pGammaBilin_unit, hu, Finset.sum_singleton, Finset.sum_singleton,
    pGamma_unit_of_neighborFinset_singleton hp f hu,
    pGamma_unit_of_neighborFinset_pair hp f hv huz,
    pLaplacian_unit_of_neighborFinset_singleton p f hu,
    pLaplacian_unit_of_neighborFinset_pair p f hv huz]
  set A : ℝ := f v - f u
  have hnegA : f u - f v = -A := by simp [A]
  have habsA : |f u - f v| = |A| := by rw [hnegA, abs_neg]
  rw [habsA, hnegA, ← abs_rpow_sub_two_mul_sq hp A]
  field_simp [hp0, hp1]
  ring

/-- Explicit unit-weight expansion of `Γ_{2, p} f(u)` at a degree-$2$ vertex `u` with distinct
neighbors `v₁, v₂`, each of degree `2` with neighborhoods `{u, z₁}` and `{u, z₂}`, for `1 < p`. -/
theorem pGamma2_unit_middle_path [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] {p : ℝ}
    (hp : 1 < p) (f : V → ℝ) {u v₁ v₂ z₁ z₂ : V} (hu : G.neighborFinset u = {v₁, v₂})
    (hv : v₁ ≠ v₂) (hv₁ : G.neighborFinset v₁ = {u, z₁}) (huz₁ : u ≠ z₁)
    (hv₂ : G.neighborFinset v₂ = {u, z₂}) (huz₂ : u ≠ z₂) :
    G.pGamma2 (fun _ _ ↦ 1) (fun _ ↦ 1) p f u =
      (1 / (2 * p)) *
          (|f v₁ - f u| ^ (p - 2) * |f z₁ - f v₁| ^ p -
            |f v₁ - f u| ^ (p - 2) * |f v₂ - f u| ^ p +
            |f v₂ - f u| ^ (p - 2) * |f z₂ - f v₂| ^ p -
            |f v₂ - f u| ^ (p - 2) * |f v₁ - f u| ^ p) +
        (1 / (2 * (p - 1))) *
          (2 * |f v₁ - f u| ^ (2 * p - 2) + 2 * |f v₂ - f u| ^ (2 * p - 2) +
            2 * |f v₁ - f u| ^ (p - 2) * |f v₂ - f u| ^ (p - 2) * (f v₁ - f u) * (f v₂ - f u) -
            |f v₁ - f u| ^ (p - 2) * |f z₁ - f v₁| ^ (p - 2) * (f v₁ - f u) * (f z₁ - f v₁) -
            |f v₂ - f u| ^ (p - 2) * |f z₂ - f v₂| ^ (p - 2) * (f v₂ - f u) * (f z₂ - f v₂)) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  rw [pGamma2_unit, pGammaBilin_unit, hu, Finset.sum_pair hv, Finset.sum_pair hv,
    pGamma_unit_of_neighborFinset_pair hp f hu hv,
    pGamma_unit_of_neighborFinset_pair hp f hv₁ huz₁,
    pGamma_unit_of_neighborFinset_pair hp f hv₂ huz₂,
    pLaplacian_unit_of_neighborFinset_pair p f hu hv,
    pLaplacian_unit_of_neighborFinset_pair p f hv₁ huz₁,
    pLaplacian_unit_of_neighborFinset_pair p f hv₂ huz₂]
  set A : ℝ := f v₁ - f u
  set B : ℝ := f v₂ - f u
  have hnegA : f u - f v₁ = -A := by simp [A]
  have hnegB : f u - f v₂ = -B := by simp [B]
  have habsA : |f u - f v₁| = |A| := by rw [hnegA, abs_neg]
  have habsB : |f u - f v₂| = |B| := by rw [hnegB, abs_neg]
  rw [habsA, habsB, hnegA, hnegB, ← abs_rpow_sub_two_mul_sq hp A,
    ← abs_rpow_sub_two_mul_sq hp B]
  field_simp [hp0, hp1]
  ring

end Operators

section CurvatureDimension

variable {V : Type*}

section CDDefs

variable (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℝ) (μ : V → ℝ)

/-- Pointwise $CD_p(m, K)$ curvature-dimension condition at vertex `x` over all `f : V → ℝ`. -/
def SatisfiesCDpAt (p m K : ℝ) (x : V) : Prop :=
  ∀ f : V → ℝ,
    ((p - 1) / m) * (G.pLaplacian w μ p f x) ^ 2 +
      K * (G.pGamma w μ p f x) ^ ((2 * p - 2) / p) ≤ G.pGamma2 w μ p f x

lemma satisfiesCDpAt_iff (p m K : ℝ) (x : V) :
    G.SatisfiesCDpAt w μ p m K x ↔
      ∀ f : V → ℝ,
        ((p - 1) / m) * (G.pLaplacian w μ p f x) ^ 2 +
          K * (G.pGamma w μ p f x) ^ ((2 * p - 2) / p) ≤ G.pGamma2 w μ p f x := Iff.rfl

/-- Pointwise $CD_p(m, K)$ condition at `x` over strictly positive test functions `f : V → ℝ`. -/
def SatisfiesCDpPosAt (p m K : ℝ) (x : V) : Prop :=
  ∀ f : V → ℝ, (∀ v, 0 < f v) →
    ((p - 1) / m) * (G.pLaplacian w μ p f x) ^ 2 +
      K * (G.pGamma w μ p f x) ^ ((2 * p - 2) / p) ≤ G.pGamma2 w μ p f x

lemma satisfiesCDpPosAt_iff (p m K : ℝ) (x : V) :
    G.SatisfiesCDpPosAt w μ p m K x ↔
      ∀ f : V → ℝ, (∀ v, 0 < f v) →
        ((p - 1) / m) * (G.pLaplacian w μ p f x) ^ 2 +
          K * (G.pGamma w μ p f x) ^ ((2 * p - 2) / p) ≤ G.pGamma2 w μ p f x := Iff.rfl

/-- Global $CD_p(m, K)$ condition holding at every vertex of `G`. -/
def SatisfiesCDp (p m K : ℝ) : Prop :=
  ∀ x : V, G.SatisfiesCDpAt w μ p m K x

lemma satisfiesCDp_iff (p m K : ℝ) :
    G.SatisfiesCDp w μ p m K ↔ ∀ x : V, G.SatisfiesCDpAt w μ p m K x := Iff.rfl

/-- Global $CD_p(m, K)$ condition over strictly positive test functions at every vertex of `G`. -/
def SatisfiesCDpPos (p m K : ℝ) : Prop :=
  ∀ x : V, G.SatisfiesCDpPosAt w μ p m K x

lemma satisfiesCDpPos_iff (p m K : ℝ) :
    G.SatisfiesCDpPos w μ p m K ↔ ∀ x : V, G.SatisfiesCDpPosAt w μ p m K x := Iff.rfl

/-- Pointwise infinite-dimensional $CD_p(\infty, K)$ condition at vertex `x`. -/
def SatisfiesCDpInftyAt (p K : ℝ) (x : V) : Prop :=
  ∀ f : V → ℝ, K * (G.pGamma w μ p f x) ^ ((2 * p - 2) / p) ≤ G.pGamma2 w μ p f x

lemma satisfiesCDpInftyAt_iff (p K : ℝ) (x : V) :
    G.SatisfiesCDpInftyAt w μ p K x ↔
      ∀ f : V → ℝ, K * (G.pGamma w μ p f x) ^ ((2 * p - 2) / p) ≤ G.pGamma2 w μ p f x := Iff.rfl

/-- Pointwise $CD_p(\infty, K)$ condition at `x` over strictly positive test functions. -/
def SatisfiesCDpInftyPosAt (p K : ℝ) (x : V) : Prop :=
  ∀ f : V → ℝ, (∀ v, 0 < f v) →
    K * (G.pGamma w μ p f x) ^ ((2 * p - 2) / p) ≤ G.pGamma2 w μ p f x

lemma satisfiesCDpInftyPosAt_iff (p K : ℝ) (x : V) :
    G.SatisfiesCDpInftyPosAt w μ p K x ↔
      ∀ f : V → ℝ, (∀ v, 0 < f v) →
        K * (G.pGamma w μ p f x) ^ ((2 * p - 2) / p) ≤ G.pGamma2 w μ p f x := Iff.rfl

/-- Global infinite-dimensional $CD_p(\infty, K)$ condition holding at every vertex of `G`. -/
def SatisfiesCDpInfty (p K : ℝ) : Prop :=
  ∀ x : V, G.SatisfiesCDpInftyAt w μ p K x

lemma satisfiesCDpInfty_iff (p K : ℝ) :
    G.SatisfiesCDpInfty w μ p K ↔ ∀ x : V, G.SatisfiesCDpInftyAt w μ p K x := Iff.rfl

/-- Set of variational $p$-curvature Rayleigh quotients `Γ_{2, p} f(x) / (Γ_p f(x))^{(2p-2)/p}`
over all test functions `f` with `0 < Γ_p f(x)`. -/
def pCurvatureQuotientSetInfty (p : ℝ) (x : V) : Set ℝ :=
  {q : ℝ | ∃ f : V → ℝ, 0 < G.pGamma w μ p f x ∧
    q = G.pGamma2 w μ p f x / (G.pGamma w μ p f x) ^ ((2 * p - 2) / p)}

lemma pCurvatureQuotientSetInfty_def (p : ℝ) (x : V) :
    G.pCurvatureQuotientSetInfty w μ p x =
      {q : ℝ | ∃ f : V → ℝ, 0 < G.pGamma w μ p f x ∧
        q = G.pGamma2 w μ p f x / (G.pGamma w μ p f x) ^ ((2 * p - 2) / p)} := rfl

@[simp, grind =]
lemma mem_pCurvatureQuotientSetInfty_iff (p : ℝ) (x : V) (q : ℝ) :
    q ∈ G.pCurvatureQuotientSetInfty w μ p x ↔
      ∃ f : V → ℝ, 0 < G.pGamma w μ p f x ∧
        q = G.pGamma2 w μ p f x / (G.pGamma w μ p f x) ^ ((2 * p - 2) / p) := Iff.rfl

/-- Proposition asserting that `K` is the optimal $m$-dimensional $p$-curvature at vertex `x`. -/
def IsPCurvatureAt (p m : ℝ) (x : V) (K : ℝ) : Prop :=
  IsGreatest {k : ℝ | G.SatisfiesCDpAt w μ p m k x} K

lemma isPCurvatureAt_iff (p m : ℝ) (x : V) (K : ℝ) :
    G.IsPCurvatureAt w μ p m x K ↔
      G.SatisfiesCDpAt w μ p m K x ∧ ∀ k : ℝ, G.SatisfiesCDpAt w μ p m k x → k ≤ K := Iff.rfl

/-- Proposition asserting that `K` is the optimal infinite-dimensional $p$-curvature at `x`. -/
def IsPCurvatureInftyAt (p : ℝ) (x : V) (K : ℝ) : Prop :=
  IsGreatest {k : ℝ | G.SatisfiesCDpInftyAt w μ p k x} K

lemma isPCurvatureInftyAt_iff (p : ℝ) (x : V) (K : ℝ) :
    G.IsPCurvatureInftyAt w μ p x K ↔
      G.SatisfiesCDpInftyAt w μ p K x ∧ ∀ k : ℝ, G.SatisfiesCDpInftyAt w μ p k x → k ≤ K :=
  Iff.rfl

/-- The $m$-dimensional $p$-curvature at `x`, defined as `sSup {k | CD_p(m, k) at x}`. -/
noncomputable def pCurvatureAt (p m : ℝ) (x : V) : ℝ :=
  sSup {k : ℝ | G.SatisfiesCDpAt w μ p m k x}

lemma pCurvatureAt_def (p m : ℝ) (x : V) :
    G.pCurvatureAt w μ p m x = sSup {k : ℝ | G.SatisfiesCDpAt w μ p m k x} := rfl

/-- The infinite-dimensional $p$-curvature at `x`, defined as the infimum of the variational
quotient set `G.pCurvatureQuotientSetInfty w μ p x`. -/
noncomputable def pCurvatureInftyAt (p : ℝ) (x : V) : ℝ :=
  sInf (G.pCurvatureQuotientSetInfty w μ p x)

lemma pCurvatureInftyAt_def (p : ℝ) (x : V) :
    G.pCurvatureInftyAt w μ p x = sInf (G.pCurvatureQuotientSetInfty w μ p x) := rfl

/-- Divergence of the infinite-dimensional $p$-curvature at `x` to `-∞`: the variational quotient
set is not bounded below. -/
def HasNegInftyPCurvatureInftyAt (p : ℝ) (x : V) : Prop :=
  ¬ BddBelow (G.pCurvatureQuotientSetInfty w μ p x)

lemma hasNegInftyPCurvatureInftyAt_iff (p : ℝ) (x : V) :
    G.HasNegInftyPCurvatureInftyAt w μ p x ↔
      ¬ BddBelow (G.pCurvatureQuotientSetInfty w μ p x) := Iff.rfl

/-- Classical ($p = 2$) pointwise Bakry–Émery curvature-dimension condition `CD(m, K)` at `x`. -/
def SatisfiesCDAt (m K : ℝ) (x : V) : Prop :=
  ∀ f : V → ℝ, (1 / m) * (G.weightedLaplacian w μ f x) ^ 2 + K * G.gamma w μ f x ≤ G.gamma2 w μ f x

lemma satisfiesCDAt_iff (m K : ℝ) (x : V) :
    G.SatisfiesCDAt w μ m K x ↔
      ∀ f : V → ℝ,
        (1 / m) * (G.weightedLaplacian w μ f x) ^ 2 + K * G.gamma w μ f x ≤ G.gamma2 w μ f x :=
  Iff.rfl

/-- Classical ($p = 2$) pointwise infinite-dimensional Bakry–Émery condition `CD(∞, K)` at `x`. -/
def SatisfiesCDInftyAt (K : ℝ) (x : V) : Prop :=
  ∀ f : V → ℝ, K * G.gamma w μ f x ≤ G.gamma2 w μ f x

lemma satisfiesCDInftyAt_iff (K : ℝ) (x : V) :
    G.SatisfiesCDInftyAt w μ K x ↔
      ∀ f : V → ℝ, K * G.gamma w μ f x ≤ G.gamma2 w μ f x := Iff.rfl

/-- Classical ($p = 2$) global Bakry–Émery condition `CD(m, K)` on `G`. -/
def SatisfiesCD (m K : ℝ) : Prop :=
  ∀ x : V, G.SatisfiesCDAt w μ m K x

lemma satisfiesCD_iff (m K : ℝ) :
    G.SatisfiesCD w μ m K ↔ ∀ x : V, G.SatisfiesCDAt w μ m K x := Iff.rfl

/-- Classical ($p = 2$) global infinite-dimensional Bakry–Émery condition `CD(∞, K)` on `G`. -/
def SatisfiesCDInfty (K : ℝ) : Prop :=
  ∀ x : V, G.SatisfiesCDInftyAt w μ K x

lemma satisfiesCDInfty_iff (K : ℝ) :
    G.SatisfiesCDInfty w μ K ↔ ∀ x : V, G.SatisfiesCDInftyAt w μ K x := Iff.rfl

/-- Proposition asserting that `K` is the optimal classical $m$-dimensional Bakry–Émery curvature
at `x`. -/
def IsBakryEmeryCurvatureAt (m : ℝ) (x : V) (K : ℝ) : Prop :=
  IsGreatest {k : ℝ | G.SatisfiesCDAt w μ m k x} K

lemma isBakryEmeryCurvatureAt_iff (m : ℝ) (x : V) (K : ℝ) :
    G.IsBakryEmeryCurvatureAt w μ m x K ↔
      G.SatisfiesCDAt w μ m K x ∧ ∀ k : ℝ, G.SatisfiesCDAt w μ m k x → k ≤ K := Iff.rfl

/-- Proposition asserting that `K` is the optimal classical infinite-dimensional Bakry–Émery
curvature at `x`. -/
def IsBakryEmeryCurvatureInftyAt (x : V) (K : ℝ) : Prop :=
  IsGreatest {k : ℝ | G.SatisfiesCDInftyAt w μ k x} K

lemma isBakryEmeryCurvatureInftyAt_iff (x : V) (K : ℝ) :
    G.IsBakryEmeryCurvatureInftyAt w μ x K ↔
      G.SatisfiesCDInftyAt w μ K x ∧ ∀ k : ℝ, G.SatisfiesCDInftyAt w μ k x → k ≤ K := Iff.rfl

/-- Classical $m$-dimensional Bakry–Émery curvature at `x`. -/
noncomputable def bakryEmeryCurvatureAt (m : ℝ) (x : V) : ℝ :=
  sSup {k : ℝ | G.SatisfiesCDAt w μ m k x}

lemma bakryEmeryCurvatureAt_def (m : ℝ) (x : V) :
    G.bakryEmeryCurvatureAt w μ m x = sSup {k : ℝ | G.SatisfiesCDAt w μ m k x} := rfl

/-- Classical infinite-dimensional Bakry–Émery curvature at `x`. -/
noncomputable def bakryEmeryCurvatureInftyAt (x : V) : ℝ :=
  sSup {k : ℝ | G.SatisfiesCDInftyAt w μ k x}

lemma bakryEmeryCurvatureInftyAt_def (x : V) :
    G.bakryEmeryCurvatureInftyAt w μ x = sSup {k : ℝ | G.SatisfiesCDInftyAt w μ k x} := rfl

end CDDefs

/-- Any real-valued function `f` on `V` agrees up to an additive constant on a finite subset `s`
with some strictly positive function `g : V → ℝ`. -/
theorem exists_pos_eq_add_const_on_finset (f : V → ℝ) (s : Finset V) :
    ∃ c : ℝ, ∃ g : V → ℝ, (∀ v, 0 < g v) ∧ ∀ v ∈ s, g v = f v + c := by
  classical
  refine ⟨1 + ∑ u ∈ s, |f u|, fun v ↦ if v ∈ s then f v + (1 + ∑ u ∈ s, |f u|) else 1, ?_, ?_⟩
  · intro v
    dsimp only
    split_ifs with hv
    · have hle : |f v| ≤ ∑ u ∈ s, |f u| :=
        Finset.single_le_sum (fun u _ ↦ abs_nonneg (f u)) hv
      have hneg : -f v ≤ |f v| := neg_le_abs (f v)
      linarith
    · exact one_pos
  · intro v hv
    simp [hv]

private lemma exists_pos_same_pOperators (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℝ)
    (μ : V → ℝ) (p : ℝ) (f : V → ℝ) (x : V) :
    ∃ g : V → ℝ, (∀ v, 0 < g v) ∧
      G.pLaplacian w μ p g x = G.pLaplacian w μ p f x ∧
      G.pGamma w μ p g x = G.pGamma w μ p f x ∧
      G.pGamma2 w μ p g x = G.pGamma2 w μ p f x := by
  classical
  let s : Finset V :=
    insert x (G.neighborFinset x ∪ (G.neighborFinset x).biUnion fun y ↦ G.neighborFinset y)
  obtain ⟨c, g, hg_pos, hg_eq⟩ := exists_pos_eq_add_const_on_finset f s
  have hball2 : ∀ v ∈ G.metricBall x 2, v ∈ s := by
    intro v hv
    rw [mem_metricBall_iff] at hv
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hv)
    have hk_le : k ≤ 2 := ENat.natCast_le_natCast.mp (hk.trans_le hv)
    match k, hk, hk_le with
    | 0, hk0, _ =>
      have h0 : G.edist x v = 0 := by simpa using hk0.symm
      have hxv : x = v := G.edist_eq_zero_iff.mp h0
      subst hxv
      exact Finset.mem_insert_self x _
    | 1, hk1, _ =>
      have hadj : G.Adj x v := edist_eq_one_iff_adj.mp (by simpa using hk1.symm)
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ ((G.mem_neighborFinset x v).mpr hadj))
    | 2, hk2, _ =>
      obtain ⟨_, _, y, hxy, hvy⟩ := edist_eq_two_iff.mp (by simpa using hk2.symm)
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr
        ⟨y, (G.mem_neighborFinset x y).mpr hxy, (G.mem_neighborFinset y v).mpr hvy.symm⟩
  have hcongr2 : ∀ v ∈ G.metricBall x 2, g v = (fun u ↦ f u + c) v := fun v hv ↦
    hg_eq v (hball2 v hv)
  have hcongr1 : ∀ v ∈ G.metricBall x 1, g v = (fun u ↦ f u + c) v := fun v hv ↦
    hcongr2 v (mem_metricBall_two_of_mem_metricBall_one hv)
  refine ⟨g, hg_pos, ?_, ?_, ?_⟩
  · rw [pLaplacian_congr w μ p hcongr1, pLaplacian_add_const]
  · rw [pGamma_congr w μ p hcongr1, pGamma_add_const]
  · rw [pGamma2_congr w μ p hcongr2, pGamma2_add_const]

section CDTheorems

variable (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℝ) (μ : V → ℝ)

/-- Pointwise `CD_p(m, K)` over strictly positive test functions is equivalent to pointwise
`CD_p(m, K)` over all real-valued test functions. -/
theorem satisfiesCDpPosAt_iff_satisfiesCDpAt (p m K : ℝ) (x : V) :
    G.SatisfiesCDpPosAt w μ p m K x ↔ G.SatisfiesCDpAt w μ p m K x := by
  refine ⟨fun h f ↦ ?_, fun h f _ ↦ h f⟩
  obtain ⟨g, hg_pos, hΔ, hΓ, hΓ2⟩ := exists_pos_same_pOperators G w μ p f x
  rw [← hΔ, ← hΓ, ← hΓ2]
  exact h g hg_pos

/-- Global `CD_p(m, K)` over strictly positive test functions is equivalent to global
`CD_p(m, K)` over all real-valued test functions. -/
theorem satisfiesCDpPos_iff_satisfiesCDp (p m K : ℝ) :
    G.SatisfiesCDpPos w μ p m K ↔ G.SatisfiesCDp w μ p m K :=
  forall_congr' fun x ↦ satisfiesCDpPosAt_iff_satisfiesCDpAt G w μ p m K x

/-- Pointwise `CD_p(∞, K)` over strictly positive test functions is equivalent to pointwise
`CD_p(∞, K)` over all real-valued test functions. -/
theorem satisfiesCDpInftyPosAt_iff_satisfiesCDpInftyAt (p K : ℝ) (x : V) :
    G.SatisfiesCDpInftyPosAt w μ p K x ↔ G.SatisfiesCDpInftyAt w μ p K x := by
  refine ⟨fun h f ↦ ?_, fun h f _ ↦ h f⟩
  obtain ⟨g, hg_pos, _, hΓ, hΓ2⟩ := exists_pos_same_pOperators G w μ p f x
  rw [← hΓ, ← hΓ2]
  exact h g hg_pos

/-- `CD_p(∞, 0)` at `x` holds if and only if `Γ_{2, p} f(x) ≥ 0` for all `f : V → ℝ`. -/
theorem satisfiesCDpInftyAt_zero_iff (p : ℝ) (x : V) :
    G.SatisfiesCDpInftyAt w μ p 0 x ↔ ∀ f : V → ℝ, 0 ≤ G.pGamma2 w μ p f x := by
  simp [satisfiesCDpInftyAt_iff]

/-- Explicit characterization of `HasNegInftyPCurvatureInftyAt` via arbitrarily negative Rayleigh
quotients. -/
theorem hasNegInftyPCurvatureInftyAt_iff_forall_exists (p : ℝ) (x : V) :
    G.HasNegInftyPCurvatureInftyAt w μ p x ↔
      ∀ M : ℝ, ∃ f : V → ℝ, 0 < G.pGamma w μ p f x ∧
        G.pGamma2 w μ p f x / (G.pGamma w μ p f x) ^ ((2 * p - 2) / p) < M := by
  rw [hasNegInftyPCurvatureInftyAt_iff, not_bddBelow_iff]
  exact forall_congr' fun M ↦
    ⟨fun ⟨_, ⟨f, hΓ, rfl⟩, hlt⟩ ↦ ⟨f, hΓ, hlt⟩, fun ⟨f, hΓ, hlt⟩ ↦ ⟨_, ⟨f, hΓ, rfl⟩, hlt⟩⟩

/-- Pointwise `CD_p(m, K)` at `x` depends only on `G.incompleteTwoBall x`. -/
theorem incompleteTwoBall_satisfiesCDpAt_iff (p m K : ℝ) (x : V) :
    (G.incompleteTwoBall x).SatisfiesCDpAt w μ p m K x ↔ G.SatisfiesCDpAt w μ p m K x := by
  simp [satisfiesCDpAt_iff, incompleteTwoBall_pLaplacian, incompleteTwoBall_pGamma,
    incompleteTwoBall_pGamma2]

/-- Pointwise `CD_p(∞, K)` at `x` depends only on `G.incompleteTwoBall x`. -/
theorem incompleteTwoBall_satisfiesCDpInftyAt_iff (p K : ℝ) (x : V) :
    (G.incompleteTwoBall x).SatisfiesCDpInftyAt w μ p K x ↔ G.SatisfiesCDpInftyAt w μ p K x := by
  simp [satisfiesCDpInftyAt_iff, incompleteTwoBall_pGamma, incompleteTwoBall_pGamma2]

/-- At `p = 2`, `SatisfiesCDpAt` reduces to the classical Bakry–Émery condition `SatisfiesCDAt`. -/
theorem satisfiesCDpAt_two_iff (m K : ℝ) (x : V) :
    G.SatisfiesCDpAt w μ 2 m K x ↔ G.SatisfiesCDAt w μ m K x := by
  have h1 : ((2 : ℝ) - 1) / m = 1 / m := by norm_num
  have h2 : ((2 : ℝ) * 2 - 2) / 2 = 1 := by norm_num
  simp [satisfiesCDpAt_iff, satisfiesCDAt_iff, h1, h2]

/-- At `p = 2`, `SatisfiesCDpInftyAt` reduces to `SatisfiesCDInftyAt`. -/
theorem satisfiesCDpInftyAt_two_iff (K : ℝ) (x : V) :
    G.SatisfiesCDpInftyAt w μ 2 K x ↔ G.SatisfiesCDInftyAt w μ K x := by
  have h2 : ((2 : ℝ) * 2 - 2) / 2 = 1 := by norm_num
  simp [satisfiesCDpInftyAt_iff, satisfiesCDInftyAt_iff, h2]

/-- At `p = 2`, `IsPCurvatureInftyAt` reduces to `IsBakryEmeryCurvatureInftyAt`. -/
theorem isPCurvatureInftyAt_two_iff (x : V) (K : ℝ) :
    G.IsPCurvatureInftyAt w μ 2 x K ↔ G.IsBakryEmeryCurvatureInftyAt w μ x K := by
  simp [isPCurvatureInftyAt_iff, isBakryEmeryCurvatureInftyAt_iff, satisfiesCDpInftyAt_two_iff]

end CDTheorems

/-- Whenever `1 < p`, `w` is a positive symmetric edge weight, `μ` is strictly positive, and
`G.pGamma w μ p f x = 0`, we have `0 ≤ G.pGamma2 w μ p f x` (handling both `p = 2` and `p ≠ 2`). -/
theorem pGamma2_nonneg_of_pGamma_eq_zero {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ}
    {μ : V → ℝ} {p : ℝ} (hp : 1 < p) (hw : G.IsPosEdgeWeight w) (hμ : ∀ v, 0 < μ v)
    {f : V → ℝ} {x : V} (hf : G.pGamma w μ p f x = 0) :
    0 ≤ G.pGamma2 w μ p f x := by
  have hconst : ∀ y ∈ G.neighborFinset x, f y = f x := (pGamma_eq_zero_iff hp hw (hμ x) f).mp hf
  by_cases hp2 : p = 2
  · subst hp2
    rw [pGamma2_two, gamma2_def]
    have hγx : G.gamma w μ f x = 0 := by simpa [pGamma_two] using hf
    have hbilin : G.gammaBilin w μ f (G.weightedLaplacian w μ f) x = 0 := by
      rw [gammaBilin_def, Finset.sum_eq_zero fun y hy ↦ by simp [hconst y hy], mul_zero]
    rw [hbilin, sub_zero, weightedLaplacian_def]
    refine mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.mpr (hμ x).le) ?_)
    refine Finset.sum_nonneg fun y hy ↦ ?_
    rw [hγx, sub_zero]
    exact mul_nonneg (hw.nonneg ((G.mem_neighborFinset x y).mp hy)) (gamma_nonneg hw (hμ y) f)
  · have hsub : p - 2 ≠ 0 := sub_ne_zero.mpr hp2
    rw [pGamma2_def, pGammaBilin_def]
    have hsum1 : ∑ y ∈ G.neighborFinset x,
        w x y * |f y - f x| ^ (p - 2) * (G.pGamma w μ p f y - G.pGamma w μ p f x) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [hconst y hy, Real.zero_rpow hsub]
    have hsum2 : ∑ y ∈ G.neighborFinset x,
        w x y * |f y - f x| ^ (p - 2) * (f y - f x) *
          (G.pLaplacian w μ p f y - G.pLaplacian w μ p f x) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [hconst y hy]
    rw [hsum1, hsum2]
    simp

/-- Variational characterization of `CD_p(∞, K)` at `x`: for `1 < p`, positive edge weights, and
positive vertex measure, `G.SatisfiesCDpInftyAt w μ p K x` holds if and only if `K` is a lower
bound of `G.pCurvatureQuotientSetInfty w μ p x`. -/
theorem satisfiesCDpInftyAt_iff_mem_lowerBounds {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} {μ : V → ℝ} {p : ℝ} (hp : 1 < p) (hw : G.IsPosEdgeWeight w)
    (hμ : ∀ v, 0 < μ v) (K : ℝ) (x : V) :
    G.SatisfiesCDpInftyAt w μ p K x ↔ K ∈ lowerBounds (G.pCurvatureQuotientSetInfty w μ p x) := by
  constructor
  · intro hCD q hq
    rcases (mem_pCurvatureQuotientSetInfty_iff G w μ p x q).mp hq with ⟨f, hΓpos, rfl⟩
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hΓpos _)).mpr (hCD f)
  · intro hlb f
    rcases (pGamma_nonneg hp.le hw (hμ x) f).eq_or_lt with h0 | hpos
    · have hexp : (2 * p - 2) / p ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
      rw [← h0, Real.zero_rpow hexp, mul_zero]
      exact pGamma2_nonneg_of_pGamma_eq_zero hp hw hμ h0.symm
    · exact (le_div_iff₀ (Real.rpow_pos_of_pos hpos _)).mp (hlb ⟨f, hpos, rfl⟩)

/-- At any non-isolated vertex `x`, the variational quotient set is nonempty for `1 < p`, positive
edge weights, and `0 < μ x`. -/
theorem pCurvatureQuotientSetInfty_nonempty_of_not_isIsolated {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} {μ : V → ℝ} {p : ℝ} (hp : 1 < p) (hw : G.IsPosEdgeWeight w)
    {x : V} (hμ : 0 < μ x) (hx : ¬ G.IsIsolated x) :
    (G.pCurvatureQuotientSetInfty w μ p x).Nonempty := by
  classical
  obtain ⟨y, hxy⟩ := exists_adj_iff_not_isIsolated.mpr hx
  let f : V → ℝ := fun v ↦ if v = x then 1 else 0
  have hΓne : G.pGamma w μ p f x ≠ 0 := fun h0 ↦ by
    have hfy := (pGamma_eq_zero_iff hp hw hμ f).mp h0 y ((G.mem_neighborFinset x y).mpr hxy)
    simp [f, hxy.ne.symm] at hfy
  exact ⟨_, f, lt_of_le_of_ne (pGamma_nonneg hp.le hw hμ f) hΓne.symm, rfl⟩

/-- If `K` satisfies `CD_p(∞, K)` at `x` and is attained in `G.pCurvatureQuotientSetInfty w μ p x`,
then `K` is the optimal infinite-dimensional $p$-curvature at `x`. -/
theorem isPCurvatureInftyAt_of_satisfiesCDpInftyAt_of_mem {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} {μ : V → ℝ} {p K : ℝ} {x : V}
    (hCD : G.SatisfiesCDpInftyAt w μ p K x) (hK : K ∈ G.pCurvatureQuotientSetInfty w μ p x) :
    G.IsPCurvatureInftyAt w μ p x K := by
  refine ⟨hCD, fun k hk ↦ ?_⟩
  rcases hK with ⟨f, hΓpos, rfl⟩
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hΓpos _)).mpr (hk f)

/-- If `K` satisfies `CD_p(∞, K)` at `x` and belongs to `G.pCurvatureQuotientSetInfty w μ p x`,
then `G.pCurvatureInftyAt w μ p x = K`. -/
theorem pCurvatureInftyAt_eq_of_satisfiesCDpInftyAt_of_mem {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} {μ : V → ℝ} {p K : ℝ} {x : V}
    (hCD : G.SatisfiesCDpInftyAt w μ p K x) (hK : K ∈ G.pCurvatureQuotientSetInfty w μ p x) :
    G.pCurvatureInftyAt w μ p x = K :=
  IsLeast.csInf_eq ⟨hK, fun _ ⟨f, hΓpos, hq⟩ ↦ hq ▸ (le_div_iff₀ (Real.rpow_pos_of_pos hΓpos _)).mpr
    (hCD f)⟩

/-- If `K` is the optimal infinite-dimensional $p$-curvature at `x` and the variational quotient
set is nonempty, then `G.pCurvatureInftyAt w μ p x = K`. -/
theorem pCurvatureInftyAt_eq_of_isPCurvatureInftyAt {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} {μ : V → ℝ} {p K : ℝ} {x : V} (hp : 1 < p) (hw : G.IsPosEdgeWeight w)
    (hμ : ∀ v, 0 < μ v) (hne : (G.pCurvatureQuotientSetInfty w μ p x).Nonempty)
    (hK : G.IsPCurvatureInftyAt w μ p x K) :
    G.pCurvatureInftyAt w μ p x = K := by
  have hlb := (satisfiesCDpInftyAt_iff_mem_lowerBounds hp hw hμ K x).mp hK.1
  refine le_antisymm ?_ (le_csInf hne hlb)
  exact hK.2 ((satisfiesCDpInftyAt_iff_mem_lowerBounds hp hw hμ _ x).mpr fun q hq ↦
    csInf_le ⟨K, hlb⟩ hq)

/-- If `CD_p(∞, 0)` holds at `x` and the variational quotient set is nonempty, then
`0 ≤ G.pCurvatureInftyAt w μ p x`. -/
theorem pCurvatureInftyAt_nonneg_of_satisfiesCDpInftyAt_zero {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} {μ : V → ℝ} {p : ℝ} {x : V}
    (hne : (G.pCurvatureQuotientSetInfty w μ p x).Nonempty)
    (hCD : G.SatisfiesCDpInftyAt w μ p 0 x) :
    0 ≤ G.pCurvatureInftyAt w μ p x :=
  le_csInf hne fun _ ⟨f, hΓpos, hq⟩ ↦
    hq ▸ div_nonneg (by simpa using hCD f) (Real.rpow_pos_of_pos hΓpos _).le

/-- When the variational quotient set is nonempty and bounded below, the supremum of all `k`
satisfying `CD_p(∞, k)` at `x` equals the infimum `G.pCurvatureInftyAt w μ p x`. -/
theorem sSup_satisfiesCDpInftyAt_eq_pCurvatureInftyAt {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} {μ : V → ℝ} {p : ℝ} {x : V} (hp : 1 < p) (hw : G.IsPosEdgeWeight w)
    (hμ : ∀ v, 0 < μ v) (hne : (G.pCurvatureQuotientSetInfty w μ p x).Nonempty)
    (hbdd : BddBelow (G.pCurvatureQuotientSetInfty w μ p x)) :
    sSup {k : ℝ | G.SatisfiesCDpInftyAt w μ p k x} = G.pCurvatureInftyAt w μ p x := by
  have hset : {k : ℝ | G.SatisfiesCDpInftyAt w μ p k x} =
      lowerBounds (G.pCurvatureQuotientSetInfty w μ p x) :=
    Set.ext fun k ↦ satisfiesCDpInftyAt_iff_mem_lowerBounds hp hw hμ k x
  rw [hset]
  exact IsGreatest.csSup_eq ⟨fun _ hq ↦ csInf_le hbdd hq, fun _ hk ↦ le_csInf hne hk⟩

/-- If the $p$-curvature at `x` diverges to `-∞`, then `CD_p(∞, K)` fails at `x` for every real
`K`. -/
theorem not_satisfiesCDpInftyAt_of_hasNegInftyPCurvatureInftyAt {G : SimpleGraph V}
    [G.LocallyFinite] {w : V → V → ℝ} {μ : V → ℝ} {p : ℝ} {x : V}
    (hneg : G.HasNegInftyPCurvatureInftyAt w μ p x) (K : ℝ) :
    ¬ G.SatisfiesCDpInftyAt w μ p K x := by
  intro hCD
  obtain ⟨f, hΓpos, hlt⟩ := (hasNegInftyPCurvatureInftyAt_iff_forall_exists G w μ p x).mp hneg K
  have hle := (le_div_iff₀ (Real.rpow_pos_of_pos hΓpos _)).mpr (hCD f)
  linarith

/-- If `K` is the optimal classical infinite-dimensional Bakry–Émery curvature at `x`, then
`G.bakryEmeryCurvatureInftyAt w μ x = K`. -/
theorem bakryEmeryCurvatureInftyAt_eq_of_isBakryEmeryCurvatureInftyAt {G : SimpleGraph V}
    [G.LocallyFinite] {w : V → V → ℝ} {μ : V → ℝ} {x : V} {K : ℝ}
    (hK : G.IsBakryEmeryCurvatureInftyAt w μ x K) :
    G.bakryEmeryCurvatureInftyAt w μ x = K :=
  hK.csSup_eq

end CurvatureDimension

section BoxProd

variable {V₁ V₂ : Type*}

/-- Right slice `f^x : V₂ → ℝ` of `f : V₁ × V₂ → ℝ` obtained by fixing the first coordinate `x`. -/
def prodSliceRight (f : V₁ × V₂ → ℝ) (x : V₁) : V₂ → ℝ :=
  fun y ↦ f (x, y)

lemma prodSliceRight_def (f : V₁ × V₂ → ℝ) (x : V₁) :
    prodSliceRight f x = fun y ↦ f (x, y) := rfl

@[simp, grind =]
lemma prodSliceRight_apply (f : V₁ × V₂ → ℝ) (x : V₁) (y : V₂) :
    prodSliceRight f x y = f (x, y) := rfl

/-- Left slice `f_y : V₁ → ℝ` of `f : V₁ × V₂ → ℝ` obtained by fixing the second coordinate `y`. -/
def prodSliceLeft (f : V₁ × V₂ → ℝ) (y : V₂) : V₁ → ℝ :=
  fun x ↦ f (x, y)

lemma prodSliceLeft_def (f : V₁ × V₂ → ℝ) (y : V₂) :
    prodSliceLeft f y = fun x ↦ f (x, y) := rfl

@[simp, grind =]
lemma prodSliceLeft_apply (f : V₁ × V₂ → ℝ) (y : V₂) (x : V₁) :
    prodSliceLeft f y x = f (x, y) := rfl

/-- Summation over neighbors of `(x, y)` in the box product `G₁ □ G₂` splits into the sum over
neighbors of `x` in `G₁` plus the sum over neighbors of `y` in `G₂`. -/
theorem sum_neighborFinset_boxProd {M : Type*} [AddCommMonoid M]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (h : V₁ × V₂ → M) (x : V₁) (y : V₂) :
    ∑ z ∈ (G₁ □ G₂).neighborFinset (x, y), h z =
      (∑ x' ∈ G₁.neighborFinset x, h (x', y)) + ∑ y' ∈ G₂.neighborFinset y, h (x, y') := by
  rw [neighborFinset_boxProd, Finset.sum_disjUnion, Finset.sum_product, Finset.sum_product]
  simp

section BoxProdOps

variable (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [G₁.LocallyFinite] [G₂.LocallyFinite]

/-- Unit-weight additivity of `SimpleGraph.pLaplacian` on Cartesian products `G₁ □ G₂`. -/
theorem boxProd_pLaplacian_unit (p : ℝ) (f : V₁ × V₂ → ℝ) (x : V₁) (y : V₂) :
    (G₁ □ G₂).pLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) p f (x, y) =
      G₁.pLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) p (prodSliceLeft f y) x +
        G₂.pLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) p (prodSliceRight f x) y := by
  simp only [pLaplacian_unit]
  exact sum_neighborFinset_boxProd (fun z ↦ |f z - f (x, y)| ^ (p - 2) * (f z - f (x, y))) x y

/-- Unit-weight additivity of `SimpleGraph.pGammaBilin` on Cartesian products `G₁ □ G₂`. -/
theorem boxProd_pGammaBilin_unit (p : ℝ) (u f g : V₁ × V₂ → ℝ) (x : V₁) (y : V₂) :
    (G₁ □ G₂).pGammaBilin (fun _ _ ↦ 1) (fun _ ↦ 1) p u f g (x, y) =
      G₁.pGammaBilin (fun _ _ ↦ 1) (fun _ ↦ 1) p
          (prodSliceLeft u y) (prodSliceLeft f y) (prodSliceLeft g y) x +
        G₂.pGammaBilin (fun _ _ ↦ 1) (fun _ ↦ 1) p
          (prodSliceRight u x) (prodSliceRight f x) (prodSliceRight g x) y := by
  simp only [pGammaBilin_unit]
  rw [sum_neighborFinset_boxProd, mul_add]
  rfl

/-- Unit-weight additivity of `SimpleGraph.pGamma` on Cartesian products `G₁ □ G₂`. -/
theorem boxProd_pGamma_unit (p : ℝ) (f : V₁ × V₂ → ℝ) (x : V₁) (y : V₂) :
    (G₁ □ G₂).pGamma (fun _ _ ↦ 1) (fun _ ↦ 1) p f (x, y) =
      G₁.pGamma (fun _ _ ↦ 1) (fun _ ↦ 1) p (prodSliceLeft f y) x +
        G₂.pGamma (fun _ _ ↦ 1) (fun _ ↦ 1) p (prodSliceRight f x) y :=
  boxProd_pGammaBilin_unit G₁ G₂ p f f f x y

/-- Unit-weight additivity of `SimpleGraph.weightedLaplacian` on Cartesian products `G₁ □ G₂`. -/
theorem boxProd_weightedLaplacian_unit (f : V₁ × V₂ → ℝ) (x : V₁) (y : V₂) :
    (G₁ □ G₂).weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) f (x, y) =
      G₁.weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceLeft f y) x +
        G₂.weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceRight f x) y := by
  simpa using boxProd_pLaplacian_unit G₁ G₂ 2 f x y

/-- Unit-weight additivity of `SimpleGraph.gammaBilin` on Cartesian products `G₁ □ G₂`. -/
theorem boxProd_gammaBilin_unit (f g : V₁ × V₂ → ℝ) (x : V₁) (y : V₂) :
    (G₁ □ G₂).gammaBilin (fun _ _ ↦ 1) (fun _ ↦ 1) f g (x, y) =
      G₁.gammaBilin (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceLeft f y) (prodSliceLeft g y) x +
        G₂.gammaBilin (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceRight f x) (prodSliceRight g x) y := by
  simpa using boxProd_pGammaBilin_unit G₁ G₂ 2 f f g x y

/-- Unit-weight additivity of `SimpleGraph.gamma` on Cartesian products `G₁ □ G₂`. -/
theorem boxProd_gamma_unit (f : V₁ × V₂ → ℝ) (x : V₁) (y : V₂) :
    (G₁ □ G₂).gamma (fun _ _ ↦ 1) (fun _ ↦ 1) f (x, y) =
      G₁.gamma (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceLeft f y) x +
        G₂.gamma (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceRight f x) y :=
  boxProd_gammaBilin_unit G₁ G₂ f f x y

/-- Exact unit-weight excess identity for the classical operator `Γ_2` on Cartesian products
`G₁ □ G₂`: the difference `Γ_2 f(x, y) - Γ_2(f^x)(y) - Γ_2(f_y)(x)` equals half the sum of
squared mixed second differences across all product squares adjacent to `(x, y)`. -/
theorem boxProd_gamma2_unit_sub_eq_sum_sq (f : V₁ × V₂ → ℝ) (x : V₁) (y : V₂) :
    (G₁ □ G₂).gamma2 (fun _ _ ↦ 1) (fun _ ↦ 1) f (x, y) -
        G₂.gamma2 (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceRight f x) y -
        G₁.gamma2 (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceLeft f y) x =
      (1 / 2) * ∑ x' ∈ G₁.neighborFinset x, ∑ y' ∈ G₂.neighborFinset y,
        (f (x', y') - f (x', y) - f (x, y') + f (x, y)) ^ 2 := by
  have hΔγ :
      (G₁ □ G₂).weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1)
          ((G₁ □ G₂).gamma (fun _ _ ↦ 1) (fun _ ↦ 1) f) (x, y) -
        G₁.weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1)
          (G₁.gamma (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceLeft f y)) x -
        G₂.weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1)
          (G₂.gamma (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceRight f x)) y =
        (1 / 2) * ∑ x' ∈ G₁.neighborFinset x, ∑ y' ∈ G₂.neighborFinset y,
          ((f (x', y') - f (x', y)) ^ 2 - (f (x, y') - f (x, y)) ^ 2 +
            ((f (x', y') - f (x, y')) ^ 2 - (f (x', y) - f (x, y)) ^ 2)) := by
    rw [weightedLaplacian_unit, weightedLaplacian_unit, weightedLaplacian_unit,
      sum_neighborFinset_boxProd]
    have h1 :
        (∑ x' ∈ G₁.neighborFinset x,
          ((G₁ □ G₂).gamma (fun _ _ ↦ 1) (fun _ ↦ 1) f (x', y) -
            (G₁ □ G₂).gamma (fun _ _ ↦ 1) (fun _ ↦ 1) f (x, y))) -
          (∑ x' ∈ G₁.neighborFinset x,
            (G₁.gamma (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceLeft f y) x' -
              G₁.gamma (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceLeft f y) x)) =
        (1 / 2) * ∑ x' ∈ G₁.neighborFinset x, ∑ y' ∈ G₂.neighborFinset y,
          ((f (x', y') - f (x', y)) ^ 2 - (f (x, y') - f (x, y)) ^ 2) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [boxProd_gamma_unit, boxProd_gamma_unit]
      simp only [gamma_def, gammaBilin_def, prodSliceRight_apply, inv_one, mul_one, one_mul,
        Finset.sum_sub_distrib, sq]
      ring
    have h2 :
        (∑ y' ∈ G₂.neighborFinset y,
          ((G₁ □ G₂).gamma (fun _ _ ↦ 1) (fun _ ↦ 1) f (x, y') -
            (G₁ □ G₂).gamma (fun _ _ ↦ 1) (fun _ ↦ 1) f (x, y))) -
          (∑ y' ∈ G₂.neighborFinset y,
            (G₂.gamma (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceRight f x) y' -
              G₂.gamma (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceRight f x) y)) =
        (1 / 2) * ∑ x' ∈ G₁.neighborFinset x, ∑ y' ∈ G₂.neighborFinset y,
          ((f (x', y') - f (x, y')) ^ 2 - (f (x', y) - f (x, y)) ^ 2) := by
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      rw [boxProd_gamma_unit, boxProd_gamma_unit]
      simp only [gamma_def, gammaBilin_def, prodSliceLeft_apply, inv_one, mul_one, one_mul,
        Finset.sum_sub_distrib, sq]
      ring
    simp_rw [Finset.sum_add_distrib]
    linarith
  have hγΔ :
      (G₁ □ G₂).gammaBilin (fun _ _ ↦ 1) (fun _ ↦ 1) f
          ((G₁ □ G₂).weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) f) (x, y) -
        G₁.gammaBilin (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceLeft f y)
          (G₁.weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceLeft f y)) x -
        G₂.gammaBilin (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceRight f x)
          (G₂.weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceRight f x)) y =
        (1 / 2) * ∑ x' ∈ G₁.neighborFinset x, ∑ y' ∈ G₂.neighborFinset y,
          ((f (x', y) - f (x, y)) * ((f (x', y') - f (x', y)) - (f (x, y') - f (x, y))) +
            (f (x, y') - f (x, y)) * ((f (x', y') - f (x, y')) - (f (x', y) - f (x, y)))) := by
    simp only [gammaBilin_def, prodSliceLeft_apply, prodSliceRight_apply, inv_one, mul_one,
      one_mul]
    rw [sum_neighborFinset_boxProd]
    have h1 :
        (∑ x' ∈ G₁.neighborFinset x,
          (f (x', y) - f (x, y)) *
            ((G₁ □ G₂).weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) f (x', y) -
              (G₁ □ G₂).weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) f (x, y))) -
          (∑ x' ∈ G₁.neighborFinset x,
            (f (x', y) - f (x, y)) *
              (G₁.weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceLeft f y) x' -
                G₁.weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceLeft f y) x)) =
        ∑ x' ∈ G₁.neighborFinset x, ∑ y' ∈ G₂.neighborFinset y,
          (f (x', y) - f (x, y)) * ((f (x', y') - f (x', y)) - (f (x, y') - f (x, y))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [boxProd_weightedLaplacian_unit, boxProd_weightedLaplacian_unit]
      simp only [weightedLaplacian_unit, prodSliceRight_apply, ← Finset.mul_sum,
        Finset.sum_sub_distrib]
      ring
    have h2 :
        (∑ y' ∈ G₂.neighborFinset y,
          (f (x, y') - f (x, y)) *
            ((G₁ □ G₂).weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) f (x, y') -
              (G₁ □ G₂).weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) f (x, y))) -
          (∑ y' ∈ G₂.neighborFinset y,
            (f (x, y') - f (x, y)) *
              (G₂.weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceRight f x) y' -
                G₂.weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceRight f x) y)) =
        ∑ x' ∈ G₁.neighborFinset x, ∑ y' ∈ G₂.neighborFinset y,
          (f (x, y') - f (x, y)) * ((f (x', y') - f (x, y')) - (f (x', y) - f (x, y))) := by
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      rw [boxProd_weightedLaplacian_unit, boxProd_weightedLaplacian_unit]
      simp only [weightedLaplacian_unit, prodSliceLeft_apply, ← Finset.mul_sum,
        Finset.sum_sub_distrib]
      ring
    simp_rw [Finset.sum_add_distrib]
    linarith
  have hcomb :
      (1 / 2) * ((1 / 2) * ∑ x' ∈ G₁.neighborFinset x, ∑ y' ∈ G₂.neighborFinset y,
          ((f (x', y') - f (x', y)) ^ 2 - (f (x, y') - f (x, y)) ^ 2 +
            ((f (x', y') - f (x, y')) ^ 2 - (f (x', y) - f (x, y)) ^ 2))) -
        (1 / 2) * ∑ x' ∈ G₁.neighborFinset x, ∑ y' ∈ G₂.neighborFinset y,
          ((f (x', y) - f (x, y)) * ((f (x', y') - f (x', y)) - (f (x, y') - f (x, y))) +
            (f (x, y') - f (x, y)) * ((f (x', y') - f (x, y')) - (f (x', y) - f (x, y)))) =
      (1 / 2) * ∑ x' ∈ G₁.neighborFinset x, ∑ y' ∈ G₂.neighborFinset y,
        (f (x', y') - f (x', y) - f (x, y') + f (x, y)) ^ 2 := by
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [gamma2_def, gamma2_def, gamma2_def]
  linarith

/-- Classical ($p = 2$) unit-weight superadditivity of `Γ_2` on Cartesian products `G₁ □ G₂`. -/
theorem boxProd_gamma2_unit_ge (f : V₁ × V₂ → ℝ) (x : V₁) (y : V₂) :
    G₂.gamma2 (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceRight f x) y +
        G₁.gamma2 (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceLeft f y) x ≤
      (G₁ □ G₂).gamma2 (fun _ _ ↦ 1) (fun _ ↦ 1) f (x, y) := by
  have h := boxProd_gamma2_unit_sub_eq_sum_sq G₁ G₂ f x y
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ x' ∈ G₁.neighborFinset x, ∑ y' ∈ G₂.neighborFinset y,
      (f (x', y') - f (x', y) - f (x, y') + f (x, y)) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

end BoxProdOps

/-- Classical ($p = 2$) Bakry–Émery curvature `CD(∞, ·)` is preserved under Cartesian products with
unit weights, with curvature lower bound `min K₁ K₂`. -/
theorem boxProd_satisfiesCDInftyAt_min {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {K₁ K₂ : ℝ} {x : V₁} {y : V₂}
    (h₁ : G₁.SatisfiesCDInftyAt (fun _ _ ↦ 1) (fun _ ↦ 1) K₁ x)
    (h₂ : G₂.SatisfiesCDInftyAt (fun _ _ ↦ 1) (fun _ ↦ 1) K₂ y) :
    (G₁ □ G₂).SatisfiesCDInftyAt (fun _ _ ↦ 1) (fun _ ↦ 1) (min K₁ K₂) (x, y) := by
  intro f
  have hγ₁ : 0 ≤ G₁.gamma (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceLeft f y) x :=
    gamma_nonneg (isPosEdgeWeight_const G₁ one_pos) one_pos _
  have hγ₂ : 0 ≤ G₂.gamma (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceRight f x) y :=
    gamma_nonneg (isPosEdgeWeight_const G₂ one_pos) one_pos _
  calc min K₁ K₂ * (G₁ □ G₂).gamma (fun _ _ ↦ 1) (fun _ ↦ 1) f (x, y)
      = min K₁ K₂ * G₁.gamma (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceLeft f y) x +
          min K₁ K₂ * G₂.gamma (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceRight f x) y := by
        rw [boxProd_gamma_unit, mul_add]
    _ ≤ K₁ * G₁.gamma (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceLeft f y) x +
          K₂ * G₂.gamma (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceRight f x) y :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left K₁ K₂) hγ₁)
          (mul_le_mul_of_nonneg_right (min_le_right K₁ K₂) hγ₂)
    _ ≤ G₁.gamma2 (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceLeft f y) x +
          G₂.gamma2 (fun _ _ ↦ 1) (fun _ ↦ 1) (prodSliceRight f x) y :=
        add_le_add (h₁ _) (h₂ _)
    _ ≤ (G₁ □ G₂).gamma2 (fun _ _ ↦ 1) (fun _ ↦ 1) f (x, y) := by
        linarith [boxProd_gamma2_unit_ge G₁ G₂ f x y]

end BoxProd

section Witnesses

private lemma top_fin2_neighborFinset_zero :
    (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by
  ext y
  fin_cases y <;> simp

private lemma top_fin2_neighborFinset_one :
    (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by
  ext y
  fin_cases y <;> simp

private lemma top_fin2_operators (f : Fin 2 → ℝ) (x : Fin 2) :
    ((⊤ : SimpleGraph (Fin 2)).weightedLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) f x) ^ 2 =
        (f 1 - f 0) ^ 2 ∧
      (⊤ : SimpleGraph (Fin 2)).gamma (fun _ _ ↦ 1) (fun _ ↦ 1) f x =
        (1 / 2) * (f 1 - f 0) ^ 2 ∧
      (⊤ : SimpleGraph (Fin 2)).gamma2 (fun _ _ ↦ 1) (fun _ ↦ 1) f x =
        (f 1 - f 0) ^ 2 := by
  revert x
  rw [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [weightedLaplacian_unit, top_fin2_neighborFinset_zero, Finset.sum_singleton]
  · rw [gamma_def, gammaBilin_def, top_fin2_neighborFinset_zero, Finset.sum_singleton]
    ring
  · rw [gamma2_def, weightedLaplacian_unit, gammaBilin_def, top_fin2_neighborFinset_zero,
      Finset.sum_singleton, Finset.sum_singleton]
    simp only [gamma_def, gammaBilin_def, weightedLaplacian_unit,
      top_fin2_neighborFinset_zero, top_fin2_neighborFinset_one, Finset.sum_singleton, inv_one,
      mul_one, one_mul]
    ring
  · rw [weightedLaplacian_unit, top_fin2_neighborFinset_one, Finset.sum_singleton]
    ring
  · rw [gamma_def, gammaBilin_def, top_fin2_neighborFinset_one, Finset.sum_singleton]
    ring
  · rw [gamma2_def, weightedLaplacian_unit, gammaBilin_def, top_fin2_neighborFinset_one,
      Finset.sum_singleton, Finset.sum_singleton]
    simp only [gamma_def, gammaBilin_def, weightedLaplacian_unit,
      top_fin2_neighborFinset_zero, top_fin2_neighborFinset_one, Finset.sum_singleton, inv_one,
      mul_one, one_mul]
    ring

/-- Positive non-vacuity witness on the nontrivial complete graph `⊤ : SimpleGraph (Fin 2)`:
every vertex satisfies classical Bakry–Émery `CD(2, 1)` with unit weights. -/
theorem top_fin2_satisfiesCDAt (x : Fin 2) :
    (⊤ : SimpleGraph (Fin 2)).SatisfiesCDAt (fun _ _ ↦ 1) (fun _ ↦ 1) 2 1 x := by
  intro f
  obtain ⟨hΔ, hγ, hγ2⟩ := top_fin2_operators f x
  rw [hΔ, hγ, hγ2]
  linarith

/-- Positive non-vacuity witness on `⊤ : SimpleGraph (Fin 2)`: every vertex satisfies classical
Bakry–Émery `CD(∞, 2)` with unit weights. -/
theorem top_fin2_satisfiesCDInftyAt (x : Fin 2) :
    (⊤ : SimpleGraph (Fin 2)).SatisfiesCDInftyAt (fun _ _ ↦ 1) (fun _ ↦ 1) 2 x := by
  intro f
  obtain ⟨_, hγ, hγ2⟩ := top_fin2_operators f x
  rw [hγ, hγ2]
  linarith

/-- Negative non-tautology witness on `⊤ : SimpleGraph (Fin 2)`: `CD_2(2, 5)` fails at every
vertex with unit weights. -/
theorem top_fin2_not_satisfiesCDpAt_five (x : Fin 2) :
    ¬ (⊤ : SimpleGraph (Fin 2)).SatisfiesCDpAt (fun _ _ ↦ 1) (fun _ ↦ 1) 2 2 5 x := by
  rw [satisfiesCDpAt_two_iff]
  intro h
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hf := h f
  obtain ⟨hΔ, hγ, hγ2⟩ := top_fin2_operators f x
  rw [hΔ, hγ, hγ2] at hf
  norm_num [f] at hf

/-- Negative non-tautology witness on `⊤ : SimpleGraph (Fin 2)`: `CD_2(∞, 5)` fails at every
vertex with unit weights. -/
theorem top_fin2_not_satisfiesCDpInftyAt_five (x : Fin 2) :
    ¬ (⊤ : SimpleGraph (Fin 2)).SatisfiesCDpInftyAt (fun _ _ ↦ 1) (fun _ ↦ 1) 2 5 x := by
  rw [satisfiesCDpInftyAt_two_iff]
  intro h
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hf := h f
  obtain ⟨_, hγ, hγ2⟩ := top_fin2_operators f x
  rw [hγ, hγ2] at hf
  norm_num [f] at hf

end Witnesses

end SimpleGraph
