module

public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.ConeMetricSpace.ConeBMetric
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Generalized $c$-Distances in Cone Metric Spaces and Finite-Dimensional $\ell^\infty$ Cone Models

This module develops generalized $c$-distances on cone metric and cone $b$-metric spaces
(extending Cho–Saadati–Wang $c$-distances to Hussain–Shah cone $b$-metric spaces, as in
Bao–Xu–Shi–Rajić) together with the finite-dimensional $\ell^\infty$ Banach cone model and
matrix operators acting on it:

1. **Generalized $c$-distances (`PaperLib.ConeMetric.IsGeneralizedCDistance`)**: axioms,
   projections (`coneLe_zero`, `mem_cone`, `triangle`, `lim_le`, `lim_le_of_ge_one`,
   `ball_control`), self-distance instance
   `PaperLib.ConeMetric.IsConeBMetric.isGeneralizedCDistance`, uniqueness of limits from vanishing
   upper bounds (`eq_of_tendsto_zero`, `eq_of_eq_zero`), convergence from joint vanishing upper
   bounds (`convergesTo_of_tendsto_zero`), and Cauchy criteria
   (`isCauchySeq_of_tendsto_zero_of_lt`, `isCauchySeq_of_tendsto_zero_of_le`,
   `isCauchySeq_of_tendsto_zero_left`, plus legacy wrappers retaining an unused `1 ≤ b`
   parameter).
2. **Finite-dimensional $\ell^\infty$ Banach cone model (`PiLp ⊤ (fun _ : ι ↦ ℝ)`)**: the
   coordinatewise nonnegative orthant cone `PaperLib.ConeMetric.posConePiLp`, characterizations of
   `coneLe`, topological interior, `coneLl`, solidity, and normality with constant $1$, together
   with finite real matrix continuous linear operators `PaperLib.ConeMetric.matrixPiLpCLM`,
   cone invariance, exact row-sum operator norm `PaperLib.ConeMetric.norm_matrixPiLpCLM_eq`,
   general upper-triangular spectral radius bound
   `PaperLib.ConeMetric.gelfandRadius_matrixPiLpCLM_le_of_upperTriangular`, and their
   two-dimensional specializations (`posConePiLpTwo`, `mat2CLM`).

## Main definitions

- `PaperLib.ConeMetric.IsGeneralizedCDistance`: generalized $c$-distance predicate on cone
  $b$-metric spaces.
- `PaperLib.ConeMetric.posConePiLp`, `PaperLib.ConeMetric.posConePiLpTwo`: coordinatewise
  nonnegative orthant cones in `PiLp ⊤ (fun _ : ι ↦ ℝ)` and `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`.
- `PaperLib.ConeMetric.matrixPiLpCLM`, `PaperLib.ConeMetric.mat2CLM`: real matrix continuous
  linear operators on `PiLp ⊤ (fun _ : ι ↦ ℝ)` and `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`.

## Main results

- `PaperLib.ConeMetric.IsConeBMetric.isGeneralizedCDistance`,
  `PaperLib.ConeMetric.IsGeneralizedCDistance.eq_of_tendsto_zero`,
  `PaperLib.ConeMetric.IsGeneralizedCDistance.eq_of_eq_zero`,
  `PaperLib.ConeMetric.IsGeneralizedCDistance.convergesTo_of_tendsto_zero`,
  `PaperLib.ConeMetric.IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_of_lt`,
  `PaperLib.ConeMetric.IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_of_le`,
  `PaperLib.ConeMetric.IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_left`.
- `PaperLib.ConeMetric.isCone_posConePiLp`,
  `PaperLib.ConeMetric.interior_posConePiLp_nonempty`,
  `PaperLib.ConeMetric.isNormalConeWith_posConePiLp`,
  `PaperLib.ConeMetric.matrixPiLpCLM_mapsTo_posCone`,
  `PaperLib.ConeMetric.norm_matrixPiLpCLM_eq`,
  `PaperLib.ConeMetric.gelfandRadius_matrixPiLpCLM_le_of_upperTriangular`,
  `PaperLib.ConeMetric.gelfandRadius_matrixPiLpCLM_eq_of_upperTriangular`,
  `PaperLib.ConeMetric.gelfandRadius_upperTriMat2CLM_le`,
  `PaperLib.ConeMetric.gelfandRadius_upperTriMat2CLM_eq`.

## References

- Y. J. Cho, R. Saadati, and S. Wang, *Common fixed point theorems on generalized distance in
  ordered cone metric spaces*, Comput. Math. Appl. **61** (2011), 1254–1260,
  doi:10.1016/j.camwa.2011.01.004.
- N. Hussain and M. H. Shah, *KKM mappings in cone $b$-metric spaces*, Comput. Math. Appl. **62**
  (2011), 1677–1684, doi:10.1016/j.camwa.2011.06.004.
- B. Bao, S. Xu, L. Shi, and V. Č. Rajić, generalized $c$-distances on cone $b$-metric spaces
  over Banach algebras.
-/

public section

open Filter Metric Set
open scoped Topology

namespace PaperLib.ConeMetric

/-! ### Generalized $c$-Distances -/

section GeneralizedCDistanceDef

variable {X E : Type*} [TopologicalSpace E] [AddCommGroup E] [SMul ℝ E]

/-- A mapping $q : X \times X \to E$ is a *generalized $c$-distance* with parameter
$b \in \mathbb{R}$ on $(X, d)$ with respect to $P \subseteq E$ if:
(1) $0 \le_P q(x, y)$ for all $x, y \in X$;
(2) $q(x, z) \le_P b \cdot (q(x, y) + q(y, z))$ for all $x, y, z \in X$;
(3) whenever $(v_n)$ converges to $v_0$ in $(X, d)$ and $q(u, v_n) \le_P e \in P$ for all $n$,
    one has $q(u, v_0) \le_P b \cdot e$;
(4) for every $e^* \in \mathrm{int}(P)$ there exists $e \in \mathrm{int}(P)$ such that
    $q(z, x) \ll_P e$ and $q(z, y) \ll_P e$ imply $d(x, y) \ll_P e^*$ for all $x, y, z \in X$. -/
@[expose]
def IsGeneralizedCDistance (P : Set E) (b : ℝ) (d q : X → X → E) : Prop :=
  (∀ x y, coneLe P 0 (q x y)) ∧
  (∀ x y z, coneLe P (q x z) (b • (q x y + q y z))) ∧
  (∀ u : X, ∀ v : ℕ → X, ∀ v₀ : X, ∀ e ∈ P,
    ConvergesTo P d v v₀ → (∀ n : ℕ, coneLe P (q u (v n)) e) →
      coneLe P (q u v₀) (b • e)) ∧
  ∀ eStar ∈ interior P, ∃ e ∈ interior P, ∀ x y z : X,
    coneLl P (q z x) e → coneLl P (q z y) e → coneLl P (d x y) eStar

/-- Definitional unfolding of `PaperLib.ConeMetric.IsGeneralizedCDistance`. -/
lemma isGeneralizedCDistance_def (P : Set E) (b : ℝ) (d q : X → X → E) :
    IsGeneralizedCDistance P b d q =
      ((∀ x y, coneLe P 0 (q x y)) ∧
      (∀ x y z, coneLe P (q x z) (b • (q x y + q y z))) ∧
      (∀ u : X, ∀ v : ℕ → X, ∀ v₀ : X, ∀ e ∈ P,
        ConvergesTo P d v v₀ → (∀ n : ℕ, coneLe P (q u (v n)) e) →
          coneLe P (q u v₀) (b • e)) ∧
      ∀ eStar ∈ interior P, ∃ e ∈ interior P, ∀ x y z : X,
        coneLl P (q z x) e → coneLl P (q z y) e → coneLl P (d x y) eStar) := rfl

lemma isGeneralizedCDistance_iff {P : Set E} {b : ℝ} {d q : X → X → E} :
    IsGeneralizedCDistance P b d q ↔
      (∀ x y, coneLe P 0 (q x y)) ∧
      (∀ x y z, coneLe P (q x z) (b • (q x y + q y z))) ∧
      (∀ u : X, ∀ v : ℕ → X, ∀ v₀ : X, ∀ e ∈ P,
        ConvergesTo P d v v₀ → (∀ n : ℕ, coneLe P (q u (v n)) e) →
          coneLe P (q u v₀) (b • e)) ∧
      ∀ eStar ∈ interior P, ∃ e ∈ interior P, ∀ x y z : X,
        coneLl P (q z x) e → coneLl P (q z y) e → coneLl P (d x y) eStar := Iff.rfl

/-- Cone nonnegativity $0 \le_P q(x, y)$ of a generalized $c$-distance. -/
lemma IsGeneralizedCDistance.coneLe_zero {P : Set E} {b : ℝ} {d q : X → X → E}
    (hq : IsGeneralizedCDistance P b d q) (x y : X) : coneLe P 0 (q x y) :=
  hq.1 x y

/-- Every value $q(x, y)$ of a generalized $c$-distance belongs to the cone $P$. -/
lemma IsGeneralizedCDistance.mem_cone {P : Set E} {b : ℝ} {d q : X → X → E}
    (hq : IsGeneralizedCDistance P b d q) (x y : X) : q x y ∈ P :=
  coneLe_zero_left.mp (hq.coneLe_zero x y)

/-- Scaled triangle inequality $q(x, z) \le_P b \cdot (q(x, y) + q(y, z))$ of a generalized
$c$-distance. -/
lemma IsGeneralizedCDistance.triangle {P : Set E} {b : ℝ} {d q : X → X → E}
    (hq : IsGeneralizedCDistance P b d q) (x y z : X) :
    coneLe P (q x z) (b • (q x y + q y z)) :=
  hq.2.1 x y z

/-- Sequential right-argument closedness of a generalized $c$-distance: if $(v_n)$ converges to
$v_0$ and $q(u, v_n) \le_P e \in P$ for all $n \in \mathbb{N}$, then $q(u, v_0) \le_P b \cdot e$. -/
lemma IsGeneralizedCDistance.lim_le {P : Set E} {b : ℝ} {d q : X → X → E}
    (hq : IsGeneralizedCDistance P b d q) {u : X} {v : ℕ → X} {v₀ : X} {e : E}
    (he : e ∈ P) (hv : ConvergesTo P d v v₀) (huv : ∀ n : ℕ, coneLe P (q u (v n)) e) :
    coneLe P (q u v₀) (b • e) :=
  hq.2.2.1 u v v₀ e he hv huv

/-- Tail variant ($n \ge 1$) of sequential right-argument closedness for a generalized
$c$-distance. -/
lemma IsGeneralizedCDistance.lim_le_of_ge_one {P : Set E} {b : ℝ} {d q : X → X → E}
    (hq : IsGeneralizedCDistance P b d q) {u : X} {v : ℕ → X} {v₀ : X} {e : E}
    (he : e ∈ P) (hv : ConvergesTo P d v v₀) (huv : ∀ n ≥ 1, coneLe P (q u (v n)) e) :
    coneLe P (q u v₀) (b • e) := by
  refine hq.lim_le he (fun c hc ↦ ?_) (fun n ↦ huv (n + 1) (Nat.succ_pos n))
  obtain ⟨k, hk⟩ := hv c hc
  exact ⟨k, fun n hn ↦ hk (n + 1) (by omega)⟩

/-- Interior ball-control property of a generalized $c$-distance: for every
$e^* \in \mathrm{int}(P)$ there exists $e \in \mathrm{int}(P)$ such that $q(z, x) \ll_P e$ and
$q(z, y) \ll_P e$ imply $d(x, y) \ll_P e^*$. -/
lemma IsGeneralizedCDistance.ball_control {P : Set E} {b : ℝ} {d q : X → X → E}
    (hq : IsGeneralizedCDistance P b d q) {eStar : E} (heStar : eStar ∈ interior P) :
    ∃ e ∈ interior P, ∀ x y z : X,
      coneLl P (q z x) e → coneLl P (q z y) e → coneLl P (d x y) eStar :=
  hq.2.2.2 eStar heStar

end GeneralizedCDistanceDef

section GeneralizedCDistanceConvergence

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every cone $b$-metric $d$ on a space $X$ over a real normed space $E$ equipped with a solid
cone $P \subseteq E$ is itself a generalized $c$-distance on $(X, d)$ with parameter $b$. -/
theorem IsConeBMetric.isGeneralizedCDistance {P : Set E} (hP : IsCone P)
    (hsolid : (interior P).Nonempty) {b : ℝ} {d : X → X → E}
    (hd : IsConeBMetric P b d) : IsGeneralizedCDistance P b d d := by
  refine ⟨hd.coneLe_zero, hd.triangle, ?_, ?_⟩
  · intro u v v₀ e _ hv huv
    obtain ⟨c₀, hc₀⟩ := hsolid
    have hmem : ∀ k : ℕ, (((k : ℝ) + 1)⁻¹ : ℝ) • c₀ - (d u v₀ - b • e) ∈ P := by
      intro k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hc_int : coneLl P 0 ((((k : ℝ) + 1)⁻¹ * b⁻¹) • c₀) :=
        coneLl_zero_left.mpr
          (smul_mem_interior_of_pos hP hc₀ (mul_pos (inv_pos.mpr hk_pos) (inv_pos.mpr hd.pos)))
      obtain ⟨n, hn⟩ := hv _ hc_int
      have hvn : coneLe P (d (v (n + 1)) v₀) ((((k : ℝ) + 1)⁻¹ * b⁻¹) • c₀) :=
        coneLl_imp_coneLe (hn (n + 1) (Nat.lt_succ_self n))
      have htri : coneLe P (d u v₀) (b • (d u (v (n + 1)) + d (v (n + 1)) v₀)) :=
        hd.triangle u (v (n + 1)) v₀
      have hsum : coneLe P (b • (d u (v (n + 1)) + d (v (n + 1)) v₀))
          (b • (e + (((k : ℝ) + 1)⁻¹ * b⁻¹) • c₀)) :=
        hP.coneLe_smul hd.b_nonneg (hP.coneLe_add_add (huv (n + 1)) hvn)
      have hscale : b • (e + (((k : ℝ) + 1)⁻¹ * b⁻¹) • c₀) =
          b • e + (((k : ℝ) + 1)⁻¹ : ℝ) • c₀ := by
        rw [smul_add, smul_smul, mul_comm ((k : ℝ) + 1)⁻¹ b⁻¹,
          mul_inv_cancel_left₀ hd.pos.ne']
      have hle := hP.coneLe_trans htri (hscale ▸ hsum)
      rw [coneLe_iff] at hle
      have heq : (((k : ℝ) + 1)⁻¹ : ℝ) • c₀ - (d u v₀ - b • e) =
          (b • e + (((k : ℝ) + 1)⁻¹ : ℝ) • c₀) - d u v₀ := by abel
      exact heq ▸ hle
    have htend :
        Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℝ) • c₀ - (d u v₀ - b • e))
          atTop (𝓝 (-(d u v₀ - b • e))) := by
      have hinv : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
        (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp
      simpa only [zero_smul, zero_sub] using (hinv.smul_const c₀).sub_const (d u v₀ - b • e)
    have hneg : -(d u v₀ - b • e) ∈ P :=
      hP.isClosed.mem_of_tendsto htend (Eventually.of_forall hmem)
    rw [coneLe_iff]
    simpa only [neg_sub] using hneg
  · intro eStar heStar
    have hhalf_pos : (0 : ℝ) < (2 * b)⁻¹ := inv_pos.mpr (mul_pos zero_lt_two hd.pos)
    let e : E := (2 * b)⁻¹ • eStar
    refine ⟨e, smul_mem_interior_of_pos hP heStar hhalf_pos, fun x y z hzx hzy ↦ ?_⟩
    have hxz : e - d x z ∈ interior P := by
      simpa only [coneLl_iff, hd.symm x z] using hzx
    have hzy' : e - d z y ∈ interior P := coneLl_iff.mp hzy
    have hadd : (e - d x z) + (e - d z y) ∈ interior P := add_mem_interior hP hxz hzy'
    have hscale : b • ((e - d x z) + (e - d z y)) ∈ interior P :=
      smul_mem_interior_of_pos hP hadd hd.pos
    have hid : b • ((e - d x z) + (e - d z y)) = eStar - b • (d x z + d z y) := by
      dsimp only [e]
      rw [sub_add_sub_comm, ← two_smul ℝ, smul_sub, smul_smul, smul_smul]
      have hcoeff : b * 2 * (2 * b)⁻¹ = 1 := by
        field_simp [hd.pos.ne']
      rw [hcoeff, one_smul]
    rw [hid] at hscale
    exact hP.coneLl_of_coneLe_of_coneLl (hd.triangle x z y) (coneLl_iff.mpr hscale)

private lemma eventually_ball_control {P : Set E} {b : ℝ} {d q : X → X → E}
    (hq : IsGeneralizedCDistance P b d q) {a bseq : ℕ → E}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto bseq atTop (𝓝 0))
    {eStar : E} (heStar : eStar ∈ interior P) :
    ∃ e ∈ interior P, ∃ N : ℕ,
      (∀ n ≥ N, coneLl P (a n) e ∧ coneLl P (bseq n) e) ∧
      ∀ u v z : X, coneLl P (q z u) e → coneLl P (q z v) e → coneLl P (d u v) eStar := by
  obtain ⟨e, he, hball⟩ := hq.ball_control heStar
  obtain ⟨N₁, hN₁⟩ := eventually_coneLl_of_tendsto_zero ha (coneLl_zero_left.mpr he)
  obtain ⟨N₂, hN₂⟩ := eventually_coneLl_of_tendsto_zero hb (coneLl_zero_left.mpr he)
  exact ⟨e, he, max N₁ N₂,
    fun n hn ↦ ⟨hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)⟩,
    hball⟩

private lemma eq_zero_of_mem_of_forall_coneLl {P : Set E} (hP : IsCone P)
    (hsolid : (interior P).Nonempty) {w : E} (hw : w ∈ P)
    (hll : ∀ eStar ∈ interior P, coneLl P w eStar) : w = 0 := by
  obtain ⟨c₀, hc₀⟩ := hsolid
  have hmem : ∀ n : ℕ, (((n : ℝ) + 1)⁻¹ : ℝ) • c₀ - w ∈ P := fun n ↦
    coneLl_imp_coneLe (hll _ (smul_mem_interior_of_pos hP hc₀ (by positivity)))
  have htend : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ) • c₀ - w) atTop (𝓝 (-w)) := by
    have hinv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp
    simpa using (hinv.smul_const c₀).sub_const w
  exact hP.eq_zero_of_neg_mem hw (hP.isClosed.mem_of_tendsto htend (Eventually.of_forall hmem))

/-- Over a solid cone $P$, if $0 \le_P d(u_1, u_2)$, $d(x, y) = 0 \implies x = y$, and
$q(x_n, u_1) \le_P a_n$, $q(x_n, u_2) \le_P b_n$ for sequences $a_n, b_n \to 0$, then
$u_1 = u_2$. -/
theorem IsGeneralizedCDistance.eq_of_tendsto_zero {P : Set E} {b : ℝ} {d q : X → X → E}
    (hP : IsCone P) (hsolid : (interior P).Nonempty)
    (hd : ∀ x y, coneLe P 0 (d x y)) (hd0 : ∀ x y, d x y = 0 → x = y)
    (hq : IsGeneralizedCDistance P b d q) {a bseq : ℕ → E} {x : ℕ → X} {u₁ u₂ : X}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto bseq atTop (𝓝 0))
    (hxa : ∀ n, coneLe P (q (x n) u₁) (a n)) (hxb : ∀ n, coneLe P (q (x n) u₂) (bseq n)) :
    u₁ = u₂ := by
  refine hd0 u₁ u₂ (eq_zero_of_mem_of_forall_coneLl hP hsolid (coneLe_zero_left.mp (hd u₁ u₂))
    fun eStar heStar ↦ ?_)
  obtain ⟨e, _, N, hN, hball⟩ := eventually_ball_control hq ha hb heStar
  exact hball u₁ u₂ (x N)
    (hP.coneLl_of_coneLe_of_coneLl (hxa N) (hN N le_rfl).1)
    (hP.coneLl_of_coneLe_of_coneLl (hxb N) (hN N le_rfl).2)

/-- Over a solid cone $P$, if $0 \le_P d(u_1, u_2)$, $d(x, y) = 0 \implies x = y$, and
$q(u_3, u_1) = q(u_3, u_2) = 0$, then $u_1 = u_2$. -/
theorem IsGeneralizedCDistance.eq_of_eq_zero {P : Set E} {b : ℝ} {d q : X → X → E}
    (hP : IsCone P) (hsolid : (interior P).Nonempty)
    (hd : ∀ x y, coneLe P 0 (d x y)) (hd0 : ∀ x y, d x y = 0 → x = y)
    (hq : IsGeneralizedCDistance P b d q) {u₁ u₂ u₃ : X}
    (h1 : q u₃ u₁ = 0) (h2 : q u₃ u₂ = 0) : u₁ = u₂ :=
  hq.eq_of_tendsto_zero hP hsolid hd hd0 (a := fun _ ↦ 0) (bseq := fun _ ↦ 0)
    (x := fun _ ↦ u₃) tendsto_const_nhds tendsto_const_nhds
    (fun _ ↦ by rw [h1]; exact hP.coneLe_refl 0)
    (fun _ ↦ by rw [h2]; exact hP.coneLe_refl 0)

/-- If $q(x_n, y_n) \le_P a_n$ and $q(x_n, u_1) \le_P b_n$ with $a_n \to 0$ and $b_n \to 0$ in
norm, then $(y_n)$ converges to $u_1$ in $(X, d)$. -/
theorem IsGeneralizedCDistance.convergesTo_of_tendsto_zero {P : Set E} {b : ℝ} {d q : X → X → E}
    (hP : IsCone P) (hq : IsGeneralizedCDistance P b d q) {a bseq : ℕ → E} {x y : ℕ → X}
    {u₁ : X} (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto bseq atTop (𝓝 0))
    (hxy : ∀ n, coneLe P (q (x n) (y n)) (a n)) (hx : ∀ n, coneLe P (q (x n) u₁) (bseq n)) :
    ConvergesTo P d y u₁ := by
  intro eStar heStar
  obtain ⟨e, _, N, hN, hball⟩ := eventually_ball_control hq ha hb (coneLl_zero_left.mp heStar)
  exact ⟨N, fun n hn ↦ hball (y n) u₁ (x n)
    (hP.coneLl_of_coneLe_of_coneLl (hxy n) (hN n hn.le).1)
    (hP.coneLl_of_coneLe_of_coneLl (hx n) (hN n hn.le).2)⟩

/-- If $q(x_n, x_m) \le_P a_n$ for all $n < m$ with $a_n \to 0$ in norm, then $(x_n)$ is a Cauchy
sequence in $(X, d)$. -/
theorem IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_of_lt {P : Set E} {b : ℝ}
    {d q : X → X → E} (hP : IsCone P) (hq : IsGeneralizedCDistance P b d q) {a : ℕ → E}
    {x : ℕ → X} (ha : Tendsto a atTop (𝓝 0))
    (hx : ∀ n m, n < m → coneLe P (q (x n) (x m)) (a n)) : IsCauchySeq P d x := by
  intro ε hε
  obtain ⟨e, _, N, hN, hball⟩ := eventually_ball_control hq ha ha (coneLl_zero_left.mp hε)
  refine ⟨N + 1, fun i hi j hj ↦ hball (x i) (x j) (x N) ?_ ?_⟩
  · exact hP.coneLl_of_coneLe_of_coneLl (hx N i (by omega)) (hN N le_rfl).1
  · exact hP.coneLl_of_coneLe_of_coneLl (hx N j (by omega)) (hN N le_rfl).1

/-- Non-strict index variant ($n \le m$) of
`IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_of_lt`. -/
theorem IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_of_le {P : Set E} {b : ℝ}
    {d q : X → X → E} (hP : IsCone P) (hq : IsGeneralizedCDistance P b d q) {a : ℕ → E}
    {x : ℕ → X} (ha : Tendsto a atTop (𝓝 0))
    (hx : ∀ n m, n ≤ m → coneLe P (q (x n) (x m)) (a n)) : IsCauchySeq P d x :=
  hq.isCauchySeq_of_tendsto_zero_of_lt hP ha fun n m hnm ↦ hx n m hnm.le

/-- If $q(u_1, x_n) \le_P a_n$ for all $n \in \mathbb{N}$ with $a_n \to 0$ in norm, then $(x_n)$
is a Cauchy sequence in $(X, d)$. -/
theorem IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_left {P : Set E} {b : ℝ}
    {d q : X → X → E} (hP : IsCone P) (hq : IsGeneralizedCDistance P b d q) {a : ℕ → E}
    {x : ℕ → X} {u₁ : X} (ha : Tendsto a atTop (𝓝 0))
    (hx : ∀ n, coneLe P (q u₁ (x n)) (a n)) : IsCauchySeq P d x := by
  intro ε hε
  obtain ⟨e, _, N, hN, hball⟩ := eventually_ball_control hq ha ha (coneLl_zero_left.mp hε)
  exact ⟨N, fun i hi j hj ↦ hball (x i) (x j) u₁
    (hP.coneLl_of_coneLe_of_coneLl (hx i) (hN i hi).1)
    (hP.coneLl_of_coneLe_of_coneLl (hx j) (hN j hj).1)⟩

/-- Compatibility wrapper for `IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_of_lt` with an
unused $1 \le b$ hypothesis. -/
theorem IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero {P : Set E} {b : ℝ} {d q : X → X → E}
    (hP : IsCone P) (hb1 : 1 ≤ b) (hq : IsGeneralizedCDistance P b d q) {a : ℕ → E}
    {x : ℕ → X} (ha : Tendsto a atTop (𝓝 0))
    (hx : ∀ n m, n < m → coneLe P (q (x n) (x m)) (a n)) : IsCauchySeq P d x :=
  (fun _ ↦ hq.isCauchySeq_of_tendsto_zero_of_lt hP ha hx) hb1

/-- Compatibility wrapper for `IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_of_le` with an
unused $1 \le b$ hypothesis. -/
theorem IsGeneralizedCDistance.isCauchySeq_of_le_tendsto_zero {P : Set E} {b : ℝ}
    {d q : X → X → E} (hP : IsCone P) (hb1 : 1 ≤ b) (hq : IsGeneralizedCDistance P b d q)
    {a : ℕ → E} {x : ℕ → X} (ha : Tendsto a atTop (𝓝 0))
    (hx : ∀ n m, n ≤ m → coneLe P (q (x n) (x m)) (a n)) : IsCauchySeq P d x :=
  (fun _ ↦ hq.isCauchySeq_of_tendsto_zero_of_le hP ha hx) hb1

/-- Compatibility wrapper for `IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_left` with an
unused $1 \le b$ hypothesis. -/
theorem IsGeneralizedCDistance.isCauchySeq_of_left_tendsto_zero {P : Set E} {b : ℝ}
    {d q : X → X → E} (hP : IsCone P) (hb1 : 1 ≤ b) (hq : IsGeneralizedCDistance P b d q)
    {a : ℕ → E} {x : ℕ → X} {u₁ : X} (ha : Tendsto a atTop (𝓝 0))
    (hx : ∀ n, coneLe P (q u₁ (x n)) (a n)) : IsCauchySeq P d x :=
  (fun _ ↦ hq.isCauchySeq_of_tendsto_zero_left hP ha hx) hb1

end GeneralizedCDistanceConvergence

/-! ### Finite-Dimensional $\ell^\infty$ Banach Cone Model and Matrix Operators -/

section PiLpModel

/-- The coordinatewise nonnegative orthant cone $\{x \in \ell^\infty(\iota) : \forall i,\;
0 \le x_i\}$ in `PiLp ⊤ (fun _ : ι ↦ ℝ)`. -/
@[expose]
def posConePiLp (ι : Type*) : Set (PiLp ⊤ (fun _ : ι ↦ ℝ)) :=
  {x | ∀ i : ι, 0 ≤ x i}

/-- Definitional unfolding of `PaperLib.ConeMetric.posConePiLp`. -/
lemma posConePiLp_def (ι : Type*) :
    posConePiLp ι = {x : PiLp ⊤ (fun _ : ι ↦ ℝ) | ∀ i : ι, 0 ≤ x i} := rfl

@[grind =]
lemma mem_posConePiLp_iff {ι : Type*} {x : PiLp ⊤ (fun _ : ι ↦ ℝ)} :
    x ∈ posConePiLp ι ↔ ∀ i : ι, 0 ≤ x i := Iff.rfl

/-- Over `posConePiLp ι`, the cone order `coneLe (posConePiLp ι) x y` holds if and only if
$x_i \le y_i$ for all $i \in \iota$. -/
theorem coneLe_posConePiLp_iff {ι : Type*} {x y : PiLp ⊤ (fun _ : ι ↦ ℝ)} :
    coneLe (posConePiLp ι) x y ↔ ∀ i : ι, x i ≤ y i := by
  simp [coneLe_iff, mem_posConePiLp_iff, sub_nonneg]

/-- For any finite nonempty index type $\iota$, the coordinatewise nonnegative orthant
`posConePiLp ι` is a cone in `PiLp ⊤ (fun _ : ι ↦ ℝ)`. -/
theorem isCone_posConePiLp (ι : Type*) [Fintype ι] [Nonempty ι] : IsCone (posConePiLp ι) := by
  refine ⟨?_, ⟨0, fun _ ↦ le_rfl⟩, ?_, fun a b ha hb x hx y hy i ↦ ?_, fun x hx hnx ↦ ?_⟩
  · have hset : posConePiLp ι =
        ⋂ i : ι, (fun x : PiLp ⊤ (fun _ : ι ↦ ℝ) ↦ x i) ⁻¹' Set.Ici 0 := by
      ext x; simp [mem_posConePiLp_iff]
    rw [hset]
    exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply ⊤ _ i)
  · intro h
    have h1 : WithLp.toLp ⊤ (fun _ : ι ↦ (1 : ℝ)) ∈ posConePiLp ι := fun _ ↦ zero_le_one
    rw [h, Set.mem_singleton_iff] at h1
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h0 := congr_arg (fun z : PiLp ⊤ (fun _ : ι ↦ ℝ) ↦ z i₀) h1
    norm_num at h0
  · exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  · exact PiLp.ext fun i ↦ le_antisymm (neg_nonneg.mp (hnx i)) (hx i)

/-- The topological interior of `posConePiLp ι` consists of all vectors in
`PiLp ⊤ (fun _ : ι ↦ ℝ)` with strictly positive coordinates. -/
theorem mem_interior_posConePiLp_iff {ι : Type*} [Finite ι] {x : PiLp ⊤ (fun _ : ι ↦ ℝ)} :
    x ∈ interior (posConePiLp ι) ↔ ∀ i : ι, 0 < x i := by
  let : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro hx i
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let y : PiLp ⊤ (fun _ : ι ↦ ℝ) := WithLp.toLp ⊤ (fun j : ι ↦ x j - r / 2)
    have hy_dist : dist y x < r := by
      rw [dist_eq_norm, ← PiLp.norm_ofLp]
      have hle : ‖WithLp.ofLp (y - x)‖ ≤ r / 2 :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ by
          change ‖(x j - r / 2) - x j‖ ≤ r / 2
          rw [sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg (by positivity)]
      exact hle.trans_lt (half_lt_self hr)
    have hy_mem := interior_subset (hball hy_dist) i
    change 0 ≤ x i - r / 2 at hy_mem
    linarith
  · intro hx
    rcases isEmpty_or_nonempty ι with hι | hι
    · have huniv : posConePiLp ι = Set.univ := by
        ext y; simp [mem_posConePiLp_iff]
      simp [huniv]
    · let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : ι ↦ x i)
      have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hx i
      have hm_le : ∀ i : ι, m ≤ x i := fun i ↦ Finset.inf'_le (fun j : ι ↦ x j) (Finset.mem_univ i)
      refine mem_interior.mpr ⟨Metric.ball x m, fun y hy i ↦ ?_, Metric.isOpen_ball,
        Metric.mem_ball_self hm_pos⟩
      have hnorm : |y i - x i| < m := by
        rw [Metric.mem_ball, dist_eq_norm] at hy
        exact (PiLp.norm_apply_le (y - x) i).trans_lt hy
      linarith [abs_lt.mp hnorm, hm_le i]

/-- Over `posConePiLp ι`, the interior relation `coneLl (posConePiLp ι) x y` holds if and only if
$x_i < y_i$ for all $i \in \iota$. -/
theorem coneLl_posConePiLp_iff {ι : Type*} [Finite ι] {x y : PiLp ⊤ (fun _ : ι ↦ ℝ)} :
    coneLl (posConePiLp ι) x y ↔ ∀ i : ι, x i < y i := by
  simp [coneLl_iff, mem_interior_posConePiLp_iff, sub_pos]

/-- The coordinatewise nonnegative cone `posConePiLp ι` has nonempty interior. -/
theorem interior_posConePiLp_nonempty (ι : Type*) [Finite ι] :
    (interior (posConePiLp ι)).Nonempty :=
  ⟨WithLp.toLp ⊤ (fun _ : ι ↦ (1 : ℝ)),
    mem_interior_posConePiLp_iff.mpr fun _ ↦ zero_lt_one⟩

/-- The coordinatewise nonnegative cone `posConePiLp ι` is normal with constant $1$. -/
theorem isNormalConeWith_posConePiLp (ι : Type*) [Fintype ι] :
    IsNormalConeWith (posConePiLp ι) 1 := by
  refine ⟨zero_lt_one, fun x y hx hxy ↦ ?_⟩
  rw [coneLe_zero_left, mem_posConePiLp_iff] at hx
  rw [coneLe_posConePiLp_iff] at hxy
  rw [one_mul, ← PiLp.norm_ofLp x]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i ↦ ?_
  rw [Real.norm_of_nonneg (hx i)]
  exact (hxy i).trans ((le_abs_self (y i)).trans (PiLp.norm_apply_le y i))

/-- The coordinatewise nonnegative cone `posConePiLp ι` is a normal cone. -/
theorem isNormalCone_posConePiLp (ι : Type*) [Fintype ι] : IsNormalCone (posConePiLp ι) :=
  ⟨1, isNormalConeWith_posConePiLp ι⟩

/-- The continuous linear operator on `PiLp ⊤ (fun _ : ι ↦ ℝ)` induced by a finite real square
matrix $A \in \mathbb{R}^{\iota \times \iota}$ via $(A x)_i = \sum_{j \in \iota} A_{ij} x_j$. -/
@[expose]
noncomputable def matrixPiLpCLM {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    PiLp ⊤ (fun _ : ι ↦ ℝ) →L[ℝ] PiLp ⊤ (fun _ : ι ↦ ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp ⊤ (A.mulVec (WithLp.ofLp x))
      map_add' := fun x y ↦ by
        ext i
        simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        ext i
        simp [Matrix.mulVec, dotProduct, mul_left_comm, Finset.mul_sum] }

@[simp]
lemma matrixPiLpCLM_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (x : PiLp ⊤ (fun _ : ι ↦ ℝ)) (i : ι) :
    matrixPiLpCLM A x i = ∑ j : ι, A i j * x j := rfl

@[simp]
lemma matrixPiLpCLM_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matrixPiLpCLM (1 : Matrix ι ι ℝ) = 1 := by
  ext x i
  simp [Matrix.one_apply]

lemma matrixPiLpCLM_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    matrixPiLpCLM (A * B) = matrixPiLpCLM A * matrixPiLpCLM B := by
  ext x i
  change ((A * B).mulVec (WithLp.ofLp x)) i = (A.mulVec (B.mulVec (WithLp.ofLp x))) i
  rw [Matrix.mulVec_mulVec]

lemma matrixPiLpCLM_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (n : ℕ) :
    matrixPiLpCLM (A ^ n) = (matrixPiLpCLM A) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, matrixPiLpCLM_mul, ih]

/-- An entrywise nonnegative real matrix operator maps `posConePiLp ι` into itself. -/
theorem matrixPiLpCLM_mapsTo_posCone {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j : ι, 0 ≤ A i j) :
    Set.MapsTo (matrixPiLpCLM A) (posConePiLp ι) (posConePiLp ι) := fun _ hx i ↦
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hx j)

/-- Exact $\ell^\infty \to \ell^\infty$ operator norm of a finite real matrix operator:
$\|A\| = \sup_{i \in \iota} \sum_{j \in \iota} |A_{ij}|$. -/
theorem norm_matrixPiLpCLM_eq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ‖matrixPiLpCLM A‖ = ⨆ i : ι, ∑ j : ι, |A i j| := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hzero : matrixPiLpCLM A = 0 := by
      ext _ i
      exact hι.elim i
    simp [hzero]
  · have hbdd : BddAbove (Set.range fun i : ι ↦ ∑ j : ι, |A i j|) :=
      (Set.finite_range _).bddAbove
    have hM_nonneg : 0 ≤ ⨆ i : ι, ∑ j : ι, |A i j| :=
      le_ciSup_of_le hbdd (Classical.arbitrary ι) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ hM_nonneg fun x ↦ ?_
      rw [← PiLp.norm_ofLp (matrixPiLpCLM A x)]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hM_nonneg (norm_nonneg x))).2 fun i ↦ ?_
      change |∑ j : ι, A i j * x j| ≤ (⨆ k : ι, ∑ j : ι, |A k j|) * ‖x‖
      calc |∑ j : ι, A i j * x j|
          ≤ ∑ j : ι, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : ι, |A i j| * |x j| := by simp_rw [abs_mul]
        _ ≤ ∑ j : ι, |A i j| * ‖x‖ := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (abs_nonneg _)
        _ = (∑ j : ι, |A i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ (⨆ k : ι, ∑ j : ι, |A k j|) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (le_ciSup hbdd i) (norm_nonneg x)
    · refine ciSup_le fun i ↦ ?_
      let v : PiLp ⊤ (fun _ : ι ↦ ℝ) :=
        WithLp.toLp ⊤ (fun j : ι ↦ if 0 ≤ A i j then (1 : ℝ) else -1)
      have hv_norm : ‖v‖ ≤ 1 := by
        rw [← PiLp.norm_ofLp v]
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_
        change |if 0 ≤ A i j then (1 : ℝ) else -1| ≤ 1
        split_ifs <;> norm_num
      have hrow : matrixPiLpCLM A v i = ∑ j : ι, |A i j| := by
        simp only [matrixPiLpCLM_apply, v]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hij
        · rw [mul_one, abs_of_nonneg hij]
        · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hij)]
      have hsum_nonneg : 0 ≤ ∑ j : ι, |A i j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      calc ∑ j : ι, |A i j|
          = ‖matrixPiLpCLM A v i‖ := by rw [hrow, Real.norm_of_nonneg hsum_nonneg]
        _ ≤ ‖matrixPiLpCLM A v‖ := PiLp.norm_apply_le (matrixPiLpCLM A v) i
        _ ≤ ‖matrixPiLpCLM A‖ * ‖v‖ := ContinuousLinearMap.le_opNorm (matrixPiLpCLM A) v
        _ ≤ ‖matrixPiLpCLM A‖ * 1 := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
        _ = ‖matrixPiLpCLM A‖ := mul_one _

/-- For any upper-triangular finite real matrix $A \in \mathbb{R}^{\iota \times \iota}$ over a
linearly ordered finite index type $\iota$, the Gelfand spectral radius of `matrixPiLpCLM A` is
bounded above by the largest absolute diagonal entry $\sup_{i \in \iota} |A_{ii}|$. -/
theorem gelfandRadius_matrixPiLpCLM_le_of_upperTriangular
    {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j : ι, j < i → A i j = 0) :
    gelfandRadius (matrixPiLpCLM A) ≤ ⨆ i : ι, |A i i| := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hzero : matrixPiLpCLM A = 0 := by
      ext _ i
      exact hι.elim i
    simp [hzero]
  · set ρ : ℝ := ⨆ i : ι, |A i i|
    have hbdd_diag : BddAbove (Set.range fun i : ι ↦ |A i i|) := (Set.finite_range _).bddAbove
    have hρ_nonneg : 0 ≤ ρ := le_ciSup_of_le hbdd_diag (Classical.arbitrary ι) (abs_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let rank : ι → ℕ := fun i ↦ (Finset.univ.filter (· < i)).card
    have hrank_lt : ∀ {i j : ι}, i < j → rank i < rank j := by
      intro i j hij
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩,
          fun hi ↦ lt_irrefl i (Finset.mem_filter.mp hi).2⟩
      · intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.trans hij⟩
    let M : ℝ := ∑ i : ι, ∑ j : ι, |A i j|
    have hM_nonneg : 0 ≤ M :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    let t : ℝ := min 1 (ε / (M + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (by linarith))
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have htM : t * M ≤ ε := by
      have hdiv : ε / (M + 1) * M ≤ ε := by
        calc ε / (M + 1) * M
            ≤ ε / (M + 1) * (M + 1) := by gcongr; linarith
          _ = ε := div_mul_cancel₀ ε (by linarith)
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_nonneg).trans hdiv
    let D : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ t ^ rank i)
    let Dinv : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ (t ^ rank i)⁻¹)
    let B : Matrix ι ι ℝ := Dinv * A * D
    have hD_inv : D * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with i
      exact mul_inv_cancel₀ (pow_ne_zero _ ht_pos.ne')
    have hinv_D : Dinv * D = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with i
      exact inv_mul_cancel₀ (pow_ne_zero _ ht_pos.ne')
    have hA_eq : A = D * B * Dinv := by
      dsimp only [B]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hD_inv, Matrix.one_mul, Matrix.mul_assoc,
        hD_inv, Matrix.mul_one]
    have hApow : ∀ n : ℕ, A ^ n = D * B ^ n * Dinv := by
      intro n
      induction n with
      | zero => simpa using hD_inv.symm
      | succ n ih =>
        rw [pow_succ, ih, hA_eq, pow_succ]
        calc D * B ^ n * Dinv * (D * B * Dinv)
            = D * B ^ n * (Dinv * D) * B * Dinv := by simp only [Matrix.mul_assoc]
          _ = D * B ^ n * 1 * B * Dinv := by rw [hinv_D]
          _ = D * (B ^ n * B) * Dinv := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    have hB_norm : ‖matrixPiLpCLM B‖ ≤ ρ + ε := by
      rw [norm_matrixPiLpCLM_eq]
      refine ciSup_le fun i ↦ ?_
      have hB_entry : ∀ j : ι, B i j = (t ^ rank i)⁻¹ * A i j * t ^ rank j := by
        intro j
        simp [B, D, Dinv, Matrix.mul_apply, Matrix.diagonal_apply]
      have hBii : |B i i| ≤ ρ := by
        rw [hB_entry i, mul_comm _ (A i i), mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht_pos.ne'),
          mul_one]
        exact le_ciSup hbdd_diag i
      have hB_off : ∀ j ∈ Finset.univ.erase i, |B i j| ≤ t * |A i j| := by
        intro j hj
        have hji_ne : j ≠ i := (Finset.mem_erase.mp hj).1
        rcases lt_or_gt_of_ne hji_ne with hlt | hgt
        · simp [hB_entry j, hA i j hlt]
        · have hr : rank i < rank j := hrank_lt hgt
          have hpow_ratio : (t ^ rank i)⁻¹ * t ^ rank j = t ^ (rank j - rank i) := by
            have hdecomp : rank j = rank i + (rank j - rank i) := by omega
            conv_lhs => rw [hdecomp, pow_add, ← mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero _ ht_pos.ne'), one_mul]
          have hpow_le : t ^ (rank j - rank i) ≤ t := by
            simpa using pow_le_pow_of_le_one ht_pos.le ht_le_one (show 1 ≤ rank j - rank i by omega)
          rw [hB_entry j, mul_right_comm, hpow_ratio, abs_mul,
            abs_of_pos (pow_pos ht_pos _)]
          exact mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
      have hrow_le_M : ∑ j : ι, |A i j| ≤ M :=
        Finset.single_le_sum (f := fun k : ι ↦ ∑ j : ι, |A k j|)
          (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      calc ∑ j : ι, |B i j|
          = |B i i| + ∑ j ∈ Finset.univ.erase i, |B i j| :=
            (Finset.add_sum_erase Finset.univ (fun j ↦ |B i j|) (Finset.mem_univ i)).symm
        _ ≤ ρ + ∑ j ∈ Finset.univ.erase i, t * |A i j| :=
            add_le_add hBii (Finset.sum_le_sum hB_off)
        _ = ρ + t * ∑ j ∈ Finset.univ.erase i, |A i j| := by rw [← Finset.mul_sum]
        _ ≤ ρ + t * ∑ j : ι, |A i j| := by
            gcongr
            exact Finset.erase_subset _ _
        _ ≤ ρ + t * M := by gcongr
        _ ≤ ρ + ε := by linarith
    have hBpow_norm : ∀ n : ℕ, ‖(matrixPiLpCLM B) ^ n‖ ≤ (ρ + ε) ^ n := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · exact (norm_pow_le' _ (Nat.pos_of_ne_zero hn)).trans
          (pow_le_pow_left₀ (norm_nonneg _) hB_norm n)
    refine gelfandRadius_le_of_bound (C := ‖matrixPiLpCLM D‖ * ‖matrixPiLpCLM Dinv‖)
      (by linarith) fun n ↦ ?_
    rw [← matrixPiLpCLM_pow, hApow n, matrixPiLpCLM_mul, matrixPiLpCLM_mul, matrixPiLpCLM_pow]
    calc ‖matrixPiLpCLM D * (matrixPiLpCLM B) ^ n * matrixPiLpCLM Dinv‖
        ≤ ‖matrixPiLpCLM D * (matrixPiLpCLM B) ^ n‖ * ‖matrixPiLpCLM Dinv‖ :=
          norm_mul_le _ _
      _ ≤ (‖matrixPiLpCLM D‖ * ‖(matrixPiLpCLM B) ^ n‖) * ‖matrixPiLpCLM Dinv‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (‖matrixPiLpCLM D‖ * (ρ + ε) ^ n) * ‖matrixPiLpCLM Dinv‖ := by
          gcongr
          exact hBpow_norm n
      _ = ‖matrixPiLpCLM D‖ * ‖matrixPiLpCLM Dinv‖ * (ρ + ε) ^ n := by ring

/-- Exact Gelfand spectral radius of an upper-triangular finite real matrix operator:
$r(A) = \sup_{i \in \iota} |A_{ii}|$. -/
theorem gelfandRadius_matrixPiLpCLM_eq_of_upperTriangular
    {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j : ι, j < i → A i j = 0) :
    gelfandRadius (matrixPiLpCLM A) = ⨆ i : ι, |A i i| := by
  refine le_antisymm (gelfandRadius_matrixPiLpCLM_le_of_upperTriangular hA) ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [gelfandRadius_nonneg]
  · have hpow_tri : ∀ n : ℕ,
        (∀ i j : ι, j < i → (A ^ n) i j = 0) ∧ (∀ i : ι, (A ^ n) i i = (A i i) ^ n) := by
      intro n
      induction n with
      | zero =>
        exact ⟨fun i j hij ↦ by simp [hij.ne'], fun i ↦ by simp⟩
      | succ n ih =>
        obtain ⟨hsub, hdiag⟩ := ih
        refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · rw [pow_succ, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rcases lt_or_ge k i with hki | hik
          · rw [hsub i k hki, zero_mul]
          · rw [hA k j (hij.trans_le hik), mul_zero]
        · rw [pow_succ, pow_succ, Matrix.mul_apply, ← hdiag i]
          rw [Finset.sum_eq_single i]
          · intro k _ hki
            rcases lt_or_gt_of_ne hki with hlt | hgt
            · rw [hsub i k hlt, zero_mul]
            · rw [hA k i hgt, mul_zero]
          · intro hi
            exact (hi (Finset.mem_univ i)).elim
    refine ciSup_le fun i ↦ ?_
    refine ge_of_tendsto (tendsto_gelfandRadius (matrixPiLpCLM A)) ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hdiag_le : |A i i| ^ n ≤ ‖(matrixPiLpCLM A) ^ n‖ := by
      rw [← matrixPiLpCLM_pow, norm_matrixPiLpCLM_eq]
      have hbdd : BddAbove (Set.range fun k : ι ↦ ∑ j : ι, |(A ^ n) k j|) :=
        (Set.finite_range _).bddAbove
      calc |A i i| ^ n
          = |(A ^ n) i i| := by rw [(hpow_tri n).2 i, abs_pow]
        _ ≤ ∑ j : ι, |(A ^ n) i j| :=
            Finset.single_le_sum (f := fun j : ι ↦ |(A ^ n) i j|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        _ ≤ ⨆ k : ι, ∑ j : ι, |(A ^ n) k j| := le_ciSup hbdd i
    calc |A i i|
        = (|A i i| ^ n) ^ (n : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (abs_nonneg _) hn).symm
      _ ≤ ‖(matrixPiLpCLM A) ^ n‖ ^ (n : ℝ)⁻¹ :=
          Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) n) hdiag_le (by positivity)

end PiLpModel

/-! ### Standard 2D $\ell^\infty$ Banach Cone Model and Matrix Operators -/

section PiLpTwoModel

/-- The coordinatewise nonnegative cone $\{x \in \ell^\infty(\mathrm{Fin}\ 2) : \forall i,\;
0 \le x_i\}$ in `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`. -/
@[expose]
def posConePiLpTwo : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) :=
  {x | ∀ i : Fin 2, 0 ≤ x i}

/-- Definitional unfolding of `PaperLib.ConeMetric.posConePiLpTwo`. -/
lemma posConePiLpTwo_def :
    posConePiLpTwo = {x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) | ∀ i : Fin 2, 0 ≤ x i} := rfl

@[grind =]
lemma mem_posConePiLpTwo_iff {x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)} :
    x ∈ posConePiLpTwo ↔ ∀ i : Fin 2, 0 ≤ x i := Iff.rfl

/-- Over `posConePiLpTwo`, the cone order `coneLe posConePiLpTwo x y` holds if and only if
$x_i \le y_i$ for all $i \in \mathrm{Fin}\ 2$. -/
theorem coneLe_posConePiLpTwo_iff {x y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)} :
    coneLe posConePiLpTwo x y ↔ ∀ i : Fin 2, x i ≤ y i :=
  coneLe_posConePiLp_iff

/-- The coordinatewise nonnegative set `posConePiLpTwo` is a cone in
`PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`. -/
theorem isCone_posConePiLpTwo : IsCone posConePiLpTwo :=
  isCone_posConePiLp (Fin 2)

/-- The topological interior of `posConePiLpTwo` consists of all vectors in
`PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)` with strictly positive coordinates. -/
theorem mem_interior_posConePiLpTwo_iff {x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)} :
    x ∈ interior posConePiLpTwo ↔ ∀ i : Fin 2, 0 < x i :=
  mem_interior_posConePiLp_iff

/-- Over `posConePiLpTwo`, the interior relation `coneLl posConePiLpTwo x y` holds if and only if
$x_i < y_i$ for all $i \in \mathrm{Fin}\ 2$. -/
theorem coneLl_posConePiLpTwo_iff {x y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)} :
    coneLl posConePiLpTwo x y ↔ ∀ i : Fin 2, x i < y i :=
  coneLl_posConePiLp_iff

/-- The coordinatewise nonnegative cone `posConePiLpTwo` has nonempty interior. -/
theorem interior_posConePiLpTwo_nonempty : (interior posConePiLpTwo).Nonempty :=
  interior_posConePiLp_nonempty (Fin 2)

/-- The coordinatewise nonnegative cone `posConePiLpTwo` is normal with constant $1$. -/
theorem isNormalConeWith_posConePiLpTwo : IsNormalConeWith posConePiLpTwo 1 :=
  isNormalConeWith_posConePiLp (Fin 2)

/-- The coordinatewise nonnegative cone `posConePiLpTwo` is a normal cone. -/
theorem isNormalCone_posConePiLpTwo : IsNormalCone posConePiLpTwo :=
  isNormalCone_posConePiLp (Fin 2)

/-- The continuous linear operator on `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)` induced by the $2 \times 2$
real matrix $\begin{pmatrix} a_{11} & a_{12} \\ a_{21} & a_{22} \end{pmatrix}$. -/
@[expose]
noncomputable def mat2CLM (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp ⊤ ![a₁₁ * x 0 + a₁₂ * x 1, a₂₁ * x 0 + a₂₂ * x 1]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

@[simp]
lemma mat2CLM_apply_zero (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) :
    mat2CLM a₁₁ a₁₂ a₂₁ a₂₂ x 0 = a₁₁ * x 0 + a₁₂ * x 1 := rfl

@[simp]
lemma mat2CLM_apply_one (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) :
    mat2CLM a₁₁ a₁₂ a₂₁ a₂₂ x 1 = a₂₁ * x 0 + a₂₂ * x 1 := rfl

lemma mat2CLM_eq_matrixPiLpCLM (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    mat2CLM a₁₁ a₁₂ a₂₁ a₂₂ = matrixPiLpCLM (Matrix.of ![![a₁₁, a₁₂], ![a₂₁, a₂₂]]) := by
  ext x i
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- An entrywise nonnegative $2 \times 2$ matrix operator maps `posConePiLpTwo` into itself. -/
theorem mat2CLM_mapsTo_posCone {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (h₁₁ : 0 ≤ a₁₁) (h₁₂ : 0 ≤ a₁₂) (h₂₁ : 0 ≤ a₂₁) (h₂₂ : 0 ≤ a₂₂) :
    Set.MapsTo (mat2CLM a₁₁ a₁₂ a₂₁ a₂₂) posConePiLpTwo posConePiLpTwo := by
  rw [mat2CLM_eq_matrixPiLpCLM]
  refine matrixPiLpCLM_mapsTo_posCone fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simpa

/-- Upper bound on the $\ell^\infty \to \ell^\infty$ operator norm of `mat2CLM`:
$\|A\| \le \max(|a_{11}| + |a_{12}|, |a_{21}| + |a_{22}|)$. -/
theorem norm_mat2CLM_le (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    ‖mat2CLM a₁₁ a₁₂ a₂₁ a₂₂‖ ≤ max (|a₁₁| + |a₁₂|) (|a₂₁| + |a₂₂|) := by
  rw [mat2CLM_eq_matrixPiLpCLM, norm_matrixPiLpCLM_eq]
  refine ciSup_le fun i ↦ ?_
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- Exact $\ell^\infty \to \ell^\infty$ operator norm of an entrywise nonnegative $2 \times 2$
matrix operator: $\|A\| = \max(a_{11} + a_{12}, a_{21} + a_{22})$. -/
theorem norm_mat2CLM_eq {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (h₁₁ : 0 ≤ a₁₁) (h₁₂ : 0 ≤ a₁₂) (h₂₁ : 0 ≤ a₂₁) (h₂₂ : 0 ≤ a₂₂) :
    ‖mat2CLM a₁₁ a₁₂ a₂₁ a₂₂‖ = max (a₁₁ + a₁₂) (a₂₁ + a₂₂) := by
  rw [mat2CLM_eq_matrixPiLpCLM, norm_matrixPiLpCLM_eq]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun i ↦ ?_
    fin_cases i <;>
      simp [Fin.sum_univ_two, abs_of_nonneg h₁₁, abs_of_nonneg h₁₂,
        abs_of_nonneg h₂₁, abs_of_nonneg h₂₂]
  · have hbdd : BddAbove (Set.range fun i : Fin 2 ↦
        ∑ j : Fin 2, |(Matrix.of ![![a₁₁, a₁₂], ![a₂₁, a₂₂]]) i j|) :=
      (Set.finite_range _).bddAbove
    refine max_le ?_ ?_
    · simpa [Fin.sum_univ_two, abs_of_nonneg h₁₁, abs_of_nonneg h₁₂] using le_ciSup hbdd 0
    · simpa [Fin.sum_univ_two, abs_of_nonneg h₂₁, abs_of_nonneg h₂₂] using le_ciSup hbdd 1

/-- The Gelfand spectral radius of an upper-triangular $2 \times 2$ real matrix operator
$\begin{pmatrix} d_1 & c \\ 0 & d_2 \end{pmatrix}$ satisfies $r(A) \le \max(|d_1|, |d_2|)$. -/
theorem gelfandRadius_upperTriMat2CLM_le (d₁ c d₂ : ℝ) :
    gelfandRadius (mat2CLM d₁ c 0 d₂) ≤ max |d₁| |d₂| := by
  rw [mat2CLM_eq_matrixPiLpCLM]
  have htri : ∀ i j : Fin 2, j < i → (Matrix.of ![![d₁, c], ![0, d₂]]) i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  refine (gelfandRadius_matrixPiLpCLM_le_of_upperTriangular htri).trans ?_
  refine ciSup_le fun i ↦ ?_
  fin_cases i <;> simp

/-- The Gelfand spectral radius of an upper-triangular $2 \times 2$ real matrix operator
$\begin{pmatrix} d_1 & c \\ 0 & d_2 \end{pmatrix}$ equals $\max(|d_1|, |d_2|)$. -/
theorem gelfandRadius_upperTriMat2CLM_eq (d₁ c d₂ : ℝ) :
    gelfandRadius (mat2CLM d₁ c 0 d₂) = max |d₁| |d₂| := by
  rw [mat2CLM_eq_matrixPiLpCLM]
  have htri : ∀ i j : Fin 2, j < i → (Matrix.of ![![d₁, c], ![0, d₂]]) i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  rw [gelfandRadius_matrixPiLpCLM_eq_of_upperTriangular htri]
  have hbdd : BddAbove (Set.range fun i : Fin 2 ↦ |(Matrix.of ![![d₁, c], ![0, d₂]]) i i|) :=
    (Set.finite_range _).bddAbove
  refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp) (max_le ?_ ?_)
  · simpa using le_ciSup hbdd 0
  · simpa using le_ciSup hbdd 1

/-- The Gelfand spectral radius of a nonnegative upper-triangular $2 \times 2$ matrix operator
$\begin{pmatrix} d_1 & c \\ 0 & d_2 \end{pmatrix}$ with $0 \le d_1 < 1$, $0 \le d_2 < 1$, and
$c \ge 0$ is strictly less than $1$. -/
theorem gelfandRadius_upperTriMat2CLM_lt_one {d₁ d₂ c : ℝ}
    (hd₁0 : 0 ≤ d₁) (hd₁1 : d₁ < 1) (hd₂0 : 0 ≤ d₂) (hd₂1 : d₂ < 1) (hc : 0 ≤ c) :
    gelfandRadius (mat2CLM d₁ c 0 d₂) < 1 :=
  (fun _ ↦ by
    calc gelfandRadius (mat2CLM d₁ c 0 d₂)
        ≤ max |d₁| |d₂| := gelfandRadius_upperTriMat2CLM_le d₁ c d₂
      _ = max d₁ d₂ := by rw [abs_of_nonneg hd₁0, abs_of_nonneg hd₂0]
      _ < 1 := max_lt hd₁1 hd₂1) hc

end PiLpTwoModel

end PaperLib.ConeMetric
