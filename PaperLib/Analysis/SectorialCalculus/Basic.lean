module

public import PaperLib.Analysis.SectorialCalculus.Sector
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import PaperLib.Analysis.UnboundedOperator.ClosedRange
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization

/-!
# Sectorial Operators, Ergodic Splitting, Hilbert-Space Adjoints, and Iterated Powers

Foundational operator theory for sectorial operators $A : D(A) \subseteq X \to X$ of angle
$\omega \in [0, \pi)$ on complex normed, reflexive Banach, and Hilbert spaces, built directly on
`LinearPMap`, `LinearPMap.resolvent`, `LinearPMap.spectrum`, `LinearPMap.domainPow`, and
`LinearPMap.adjoint` from `Mathlib` and `TauCeti`.

## Main declarations

- `LinearPMap.IsSectorialOfAngle`: predicate for closed, densely defined sectorial operators of
  angle $\omega \in [0, \pi)$, with full accessor and monotonicity API
  (`LinearPMap.isSectorialOfAngle_iff`, `LinearPMap.IsSectorialOfAngle.mono`,
  `LinearPMap.isSectorialOfAngle_zero_iff`).
- `LinearPMap.IsSectorialOfAngle.tendsto_resolvent_neg_atTop`,
  `LinearPMap.IsSectorialOfAngle.tendsto_neg_mul_resolvent_atTop`,
  `LinearPMap.IsSectorialOfAngle.neg_mul_resolvent_eq_self_of_mem_ker`,
  `LinearPMap.IsSectorialOfAngle.tendsto_neg_mul_resolvent_nhdsWithin_zero_of_mem_closure_range`,
  `LinearPMap.IsSectorialOfAngle.disjoint_ker_closure_range`: strong resolvent limits on
  $(-\infty, 0)$ and disjointness of $\ker A$ and $\overline{\mathrm{ran}\, A}$.
- `LinearPMap.IsSectorialOfAngle.isCompl_ker_topologicalClosure_range`,
  `LinearPMap.IsSectorialOfAngle.ker_eq_bot_iff_dense_range`,
  `LinearPMap.IsSectorialOfAngle.kerProj`,
  `LinearPMap.IsSectorialOfAngle.isCompl_ker_topologicalClosure_range_hilbert`,
  `LinearPMap.IsSectorialOfAngle.ker_eq_bot_iff_dense_range_hilbert`: ergodic kernel-range
  splitting $X = \ker A \oplus \overline{\mathrm{ran}\, A}$ and bounded projection onto $\ker A$ on
  reflexive complex Banach spaces and complex Hilbert spaces.
- `LinearPMap.adjoint_adjoint_eq`, `LinearPMap.isResolventAt_adjoint_iff`,
  `LinearPMap.conj_mem_resolventSet_adjoint_iff`, `LinearPMap.adjoint_resolvent_eq`,
  `LinearPMap.IsSectorialOfAngle.adjoint`,
  `LinearPMap.IsSectorialOfAngle.ker_adjoint_eq_bot_of_ker_eq_bot`: Hilbert-space adjoint
  resolvent duality and preservation of sectoriality and injectivity under taking adjoints.
- `LinearPMap.pow`, `LinearPMap.resolvent_mem_domainPow_succ`,
  `LinearPMap.resolvent_pow_mem_domainPow`, `LinearPMap.resolvent_pow_comm`,
  `LinearPMap.IsSectorialOfAngle.dense_domainPow`,
  `LinearPMap.IsSectorialOfAngle.dense_domain_inf_range`: iterated operator powers $A^k$ on
  `LinearPMap.domainPow`, commutation with resolvents, and density of $D(A^k)$ and
  $D(A) \cap \mathrm{ran}\, A$.
- `LinearPMap.diagOneTwoPMap`, `LinearPMap.projFirstPMap`, `LinearPMap.negIdPMap`: nontrivial
  positive (injective and non-injective) and negative witnesses for `IsSectorialOfAngle`.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace LinearPMap

/-! ### Private auxiliary lemmas -/

section PrivateHelpers

private lemma tendsto_of_mem_closure_of_eventually_opNorm_le
    {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {l : Filter ι} {T : ι → X →L[ℂ] X} {L : X →L[ℂ] X} {s : Set X} {K : ℝ}
    (hK : 0 < K) (hbound : ∀ᶠ i in l, ‖T i‖ ≤ K)
    (hs : ∀ y ∈ s, Tendsto (fun i ↦ T i y) l (𝓝 (L y)))
    {x : X} (hx : x ∈ _root_.closure s) :
    Tendsto (fun i ↦ T i x) l (𝓝 (L x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := K + ‖L‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨y, hys, hyx⟩ := Metric.mem_closure_iff.mp hx (ε / (2 * M)) (by positivity)
  filter_upwards [hbound, (Metric.tendsto_nhds.mp (hs y hys)) (ε / 2) (half_pos hε)] with i hi hyi
  rw [dist_eq_norm] at hyx hyi ⊢
  have hsplit : T i x - L x = T i (x - y) + (T i y - L y) + L (y - x) := by
    rw [_root_.map_sub (T i), _root_.map_sub L]; abel
  have h1 : ‖T i (x - y)‖ ≤ K * ‖x - y‖ :=
    ((T i).le_opNorm (x - y)).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  have h2 : ‖L (y - x)‖ ≤ ‖L‖ * ‖x - y‖ :=
    (L.le_opNorm (y - x)).trans_eq (by rw [norm_sub_rev])
  have h3 : (K + ‖L‖) * ‖x - y‖ < ε / 2 :=
    (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hyx hM).trans_eq (by field_simp [hM.ne']))
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)

private lemma tendsto_toWeakSpace_prod {ι X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {l : Filter ι} {a b : ι → X} {p q : X}
    (ha : Tendsto (fun i ↦ toWeakSpace ℂ X (a i)) l (𝓝 (toWeakSpace ℂ X p)))
    (hb : Tendsto (fun i ↦ toWeakSpace ℂ X (b i)) l (𝓝 (toWeakSpace ℂ X q))) :
    Tendsto (fun i ↦ toWeakSpace ℂ (X × X) (a i, b i)) l (𝓝 (toWeakSpace ℂ (X × X) (p, q))) := by
  have hinj : Function.Injective (topDualPairing ℂ (X × X)).flip := fun u v huv ↦ by
    by_contra hne
    obtain ⟨φ, hφ⟩ := SeparatingDual.exists_separating_of_ne (R := ℂ) hne
    exact hφ (DFunLike.congr_fun huv φ)
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto _ hinj).mpr fun φ ↦ ?_
  let φ₁ : StrongDual ℂ X := φ.comp (ContinuousLinearMap.inl ℂ X X)
  let φ₂ : StrongDual ℂ X := φ.comp (ContinuousLinearMap.inr ℂ X X)
  have h1 : Tendsto (fun i ↦ φ₁ (a i)) l (𝓝 (φ₁ p)) :=
    ((WeakBilin.eval_continuous (topDualPairing ℂ X).flip φ₁).tendsto _).comp ha
  have h2 : Tendsto (fun i ↦ φ₂ (b i)) l (𝓝 (φ₂ q)) :=
    ((WeakBilin.eval_continuous (topDualPairing ℂ X).flip φ₂).tendsto _).comp hb
  have hsum : ∀ u v : X, φ (u, v) = φ₁ u + φ₂ v := fun u v ↦ by
    dsimp only [φ₁, φ₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply]
    rw [← _root_.map_add, Prod.mk_add_mk, add_zero, zero_add]
  change Tendsto (fun i ↦ φ (a i, b i)) l (𝓝 (φ (p, q)))
  simpa only [hsum] using h1.add h2

private lemma norm_div_sub_ofReal_le {θ r : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hr : 0 ≤ r) {z : ℂ} (hz : z ∉ Complex.closedSector θ) :
    ‖z / (z - (r : ℂ))‖ ≤ (Real.sin θ)⁻¹ := by
  rw [Complex.mem_closedSector_iff, not_or, not_le] at hz
  obtain ⟨hz0, harg⟩ := hz
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have h1le : (1 : ℝ) ≤ (Real.sin θ)⁻¹ := (one_le_inv₀ hsin_pos).mpr (Real.sin_le_one θ)
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp [hz0, h1le]
  · rcases le_or_gt z.re 0 with hre | hre
    · have hnorm_le : ‖z‖ ≤ ‖z - (r : ℂ)‖ := by
        have hsq : ‖z‖ ^ 2 ≤ ‖z - (r : ℂ)‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
          nlinarith
        nlinarith [norm_nonneg z, norm_nonneg (z - (r : ℂ))]
      rw [norm_div]
      exact ((div_le_one (lt_of_lt_of_le (norm_pos_iff.mpr hz0) hnorm_le)).mpr hnorm_le).trans h1le
    · have harg_lt : |z.arg| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
      have hsin_abs : Real.sin |z.arg| = |Real.sin z.arg| := by
        have hpi := abs_le.mp (Complex.abs_arg_le_pi z)
        rcases le_or_gt 0 z.arg with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hpi.2)]
        · have hsn : 0 ≤ Real.sin (-z.arg) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          rw [Real.sin_neg] at hsn
          rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos (by linarith)]
      have hsin_le : Real.sin θ ≤ |Real.sin z.arg| := by
        rw [← hsin_abs]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) harg_lt.le harg.le
      have him_eq : |z.im| = ‖z‖ * |Real.sin z.arg| := by
        simpa only [abs_mul, abs_norm] using (congrArg abs (Complex.norm_mul_sin_arg z)).symm
      have hlb : Real.sin θ * ‖z‖ ≤ ‖z - (r : ℂ)‖ := by
        calc Real.sin θ * ‖z‖
            ≤ |Real.sin z.arg| * ‖z‖ := mul_le_mul_of_nonneg_right hsin_le (norm_nonneg z)
          _ = |(z - (r : ℂ)).im| := by rw [mul_comm, ← him_eq]; simp
          _ ≤ ‖z - (r : ℂ)‖ := Complex.abs_im_le_norm _
      have hpos : 0 < ‖z - (r : ℂ)‖ :=
        lt_of_lt_of_le (mul_pos hsin_pos (norm_pos_iff.mpr hz0)) hlb
      rw [norm_div, div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ hsin_pos]; linarith

end PrivateHelpers

/-! ### Sectorial operators of angle $\omega \in [0, \pi)$ -/

section Sectorial

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A closed, densely defined linear operator `A` on a complex normed space `X` is *sectorial of
angle* $\omega \in [0, \pi)$ if its spectrum lies in $\overline{\Sigma}_\omega$ and, for every
$\theta \in (\omega, \pi)$, the scaled resolvent $z (z - A)^{-1}$ is uniformly bounded on
$\mathbb{C} \setminus \overline{\Sigma}_\theta$. -/
def IsSectorialOfAngle (A : X →ₗ.[ℂ] X) (ω : ℝ) : Prop :=
  0 ≤ ω ∧ ω < Real.pi ∧ A.IsClosed ∧ Dense (A.domain : Set X) ∧
    A.spectrum ⊆ Complex.closedSector ω ∧
    ∀ θ, ω < θ → θ < Real.pi →
      ∃ K > 0, ∀ z, z ∉ Complex.closedSector θ → ‖z • A.resolvent z‖ ≤ K

@[simp, grind =]
lemma isSectorialOfAngle_iff (A : X →ₗ.[ℂ] X) (ω : ℝ) :
    A.IsSectorialOfAngle ω ↔
      0 ≤ ω ∧ ω < Real.pi ∧ A.IsClosed ∧ Dense (A.domain : Set X) ∧
        A.spectrum ⊆ Complex.closedSector ω ∧
        ∀ θ, ω < θ → θ < Real.pi →
          ∃ K > 0, ∀ z, z ∉ Complex.closedSector θ → ‖z • A.resolvent z‖ ≤ K := by
  rfl

/-- The kernel of a closed partial linear map is a closed submodule. -/
theorem IsClosed.isClosed_ker {A : X →ₗ.[ℂ] X} (hA : A.IsClosed) :
    _root_.IsClosed (A.ker : Set X) := by
  have hpre : (A.ker : Set X) = (fun x : X ↦ (x, (0 : X))) ⁻¹' (A.graph : Set (X × X)) := by
    ext x; simp only [SetLike.mem_coe, mem_ker_iff, Set.mem_preimage, mem_graph_iff]
    exact ⟨fun ⟨y, hxy, hy⟩ ↦ ⟨y, hxy.symm, hy⟩, fun ⟨y, hxy, hy⟩ ↦ ⟨y, hxy.symm, hy⟩⟩
  rw [hpre]; exact hA.preimage (continuous_id.prodMk continuous_const)

namespace IsSectorialOfAngle

variable {A : X →ₗ.[ℂ] X} {ω : ℝ}

lemma nonneg (hA : A.IsSectorialOfAngle ω) : 0 ≤ ω := hA.1

lemma lt_pi (hA : A.IsSectorialOfAngle ω) : ω < Real.pi := hA.2.1

lemma isClosed (hA : A.IsSectorialOfAngle ω) : A.IsClosed := hA.2.2.1

lemma dense_domain (hA : A.IsSectorialOfAngle ω) : Dense (A.domain : Set X) := hA.2.2.2.1

lemma spectrum_subset (hA : A.IsSectorialOfAngle ω) : A.spectrum ⊆ Complex.closedSector ω :=
  hA.2.2.2.2.1

lemma isClosed_ker (hA : A.IsSectorialOfAngle ω) : _root_.IsClosed (A.ker : Set X) :=
  hA.isClosed.isClosed_ker

/-- Every scalar outside $\overline{\Sigma}_\omega$ belongs to the resolvent set of a sectorial
operator of angle $\omega$. -/
lemma mem_resolventSet (hA : A.IsSectorialOfAngle ω) {z : ℂ} (hz : z ∉ Complex.closedSector ω) :
    z ∈ A.resolventSet := by
  by_contra h; exact hz (hA.spectrum_subset ((A.mem_spectrum_iff z).mpr h))

/-- Uniform scaled resolvent bound outside $\overline{\Sigma}_\theta$ for every
$\theta \in (\omega, \pi)$. -/
lemma exists_resolvent_bound (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθπ : θ < Real.pi) :
    ∃ K > 0, ∀ z, z ∉ Complex.closedSector θ → ‖z • A.resolvent z‖ ≤ K :=
  hA.2.2.2.2.2 θ hωθ hθπ

/-- Monotonicity of sectoriality in the sector angle: if $A$ is sectorial of angle $\omega$ and
$\omega \le \omega' < \pi$, then $A$ is sectorial of angle $\omega'$. -/
lemma mono (hA : A.IsSectorialOfAngle ω) {ω' : ℝ} (hω : ω ≤ ω') (hω' : ω' < Real.pi) :
    A.IsSectorialOfAngle ω' :=
  ⟨hA.nonneg.trans hω, hω', hA.isClosed, hA.dense_domain,
    hA.spectrum_subset.trans (Complex.closedSector_mono hω),
    fun _ hθ hθπ ↦ hA.exists_resolvent_bound (lt_of_le_of_lt hω hθ) hθπ⟩

/-- Every negative real number $-t$ ($t > 0$) belongs to the resolvent set of a sectorial
operator. -/
lemma neg_ofReal_mem_resolventSet (hA : A.IsSectorialOfAngle ω) {t : ℝ} (ht : 0 < t) :
    -(t : ℂ) ∈ A.resolventSet :=
  hA.mem_resolventSet (Complex.neg_ofReal_notMem_closedSector ht hA.lt_pi)

/-- Uniform resolvent bound along the negative real half-line: there exists $K > 0$ such that
$\|t (-t - A)^{-1}\| \le K$ for all $t > 0$. -/
lemma exists_neg_ofReal_resolvent_bound (hA : A.IsSectorialOfAngle ω) :
    ∃ K > 0, ∀ t : ℝ, 0 < t → ‖(t : ℂ) • A.resolvent (-(t : ℂ))‖ ≤ K := by
  have hθπ : (ω + Real.pi) / 2 < Real.pi := by linarith [hA.lt_pi]
  obtain ⟨K, hK, hbound⟩ := hA.exists_resolvent_bound (by linarith [hA.lt_pi]) hθπ
  exact ⟨K, hK, fun t ht ↦ by
    simpa only [neg_smul, norm_neg] using
      hbound (-(t : ℂ)) (Complex.neg_ofReal_notMem_closedSector ht hθπ)⟩

/-- For a sectorial operator $A$, the resolvent $R(-t, A) x = (-t - A)^{-1} x$ tends to $0$ as
$t \to +\infty$ for every $x \in X$. -/
theorem tendsto_resolvent_neg_atTop (hA : A.IsSectorialOfAngle ω) (x : X) :
    Tendsto (fun t : ℝ ↦ A.resolvent (-(t : ℂ)) x) atTop (𝓝 0) := by
  obtain ⟨K, _, hbound⟩ := hA.exists_neg_ofReal_resolvent_bound
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun t : ℝ ↦ (K * ‖x‖) / t)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have h1 : t * ‖A.resolvent (-(t : ℂ)) x‖ ≤ K * ‖x‖ := by
    calc t * ‖A.resolvent (-(t : ℂ)) x‖
        = ‖((t : ℂ) • A.resolvent (-(t : ℂ))) x‖ := by
          rw [_root_.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      _ ≤ ‖(t : ℂ) • A.resolvent (-(t : ℂ))‖ * ‖x‖ :=
          ((t : ℂ) • A.resolvent (-(t : ℂ))).le_opNorm x
      _ ≤ K * ‖x‖ := mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg x)
  exact (le_div_iff₀ ht).mpr (by linarith)

/-- For a sectorial operator $A$, the normalized negative-real resolvent
$-t (-t - A)^{-1} x = t (t + A)^{-1} x$ converges strongly to $x$ as $t \to +\infty$. -/
theorem tendsto_neg_mul_resolvent_atTop (hA : A.IsSectorialOfAngle ω) (x : X) :
    Tendsto (fun t : ℝ ↦ -(t : ℂ) • A.resolvent (-(t : ℂ)) x) atTop (𝓝 x) := by
  obtain ⟨K, hK, hbound⟩ := hA.exists_neg_ofReal_resolvent_bound
  have hlim := tendsto_of_mem_closure_of_eventually_opNorm_le
    (l := atTop) (T := fun t : ℝ ↦ -(t : ℂ) • A.resolvent (-(t : ℂ)))
    (L := ContinuousLinearMap.id ℂ X) (s := (A.domain : Set X)) hK ?_ ?_ (hA.dense_domain x)
  · simpa only [_root_.smul_apply, ContinuousLinearMap.id_apply] using hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simpa only [neg_smul, norm_neg] using hbound t ht
  · intro y hy
    have htend : Tendsto (fun t : ℝ ↦ (-(t : ℂ) • A.resolvent (-(t : ℂ))) y - y) atTop (𝓝 0) :=
      (hA.tendsto_resolvent_neg_atTop (A ⟨y, hy⟩)).congr' <| by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hleft := resolvent_smul_sub_apply (hA.neg_ofReal_mem_resolventSet ht) ⟨y, hy⟩
        rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul] at hleft
        rw [_root_.smul_apply]
        exact (sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp hleft)).symm
    simpa only [ContinuousLinearMap.id_apply, sub_add_cancel, zero_add] using
      htend.add (tendsto_const_nhds (x := y))

/-- Every vector $x \in \ker A$ is fixed by $-t (-t - A)^{-1}$ for all $t > 0$. -/
theorem neg_mul_resolvent_eq_self_of_mem_ker (hA : A.IsSectorialOfAngle ω)
    {x : X} (hx : x ∈ A.ker) {t : ℝ} (ht : 0 < t) :
    -(t : ℂ) • A.resolvent (-(t : ℂ)) x = x := by
  obtain ⟨u, rfl, hu⟩ := mem_ker_iff.mp hx
  have hleft := resolvent_smul_sub_apply (hA.neg_ofReal_mem_resolventSet ht) u
  rwa [hu, sub_zero, ContinuousLinearMap.map_smul] at hleft

/-- For every $x \in \overline{\mathrm{ran}\, A}$, the normalized negative-real resolvent
$-t (-t - A)^{-1} x$ converges strongly to $0$ as $t \to 0^+$. -/
theorem tendsto_neg_mul_resolvent_nhdsWithin_zero_of_mem_closure_range
    (hA : A.IsSectorialOfAngle ω) {x : X}
    (hx : x ∈ ((LinearMap.range A.toFun).topologicalClosure : Set X)) :
    Tendsto (fun t : ℝ ↦ -(t : ℂ) • A.resolvent (-(t : ℂ)) x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := hA.exists_neg_ofReal_resolvent_bound
  have hcl : x ∈ _root_.closure (LinearMap.range A.toFun : Set X) := by
    rwa [← Submodule.topologicalClosure_coe]
  have hlim := tendsto_of_mem_closure_of_eventually_opNorm_le
    (l := 𝓝[>] 0) (T := fun t : ℝ ↦ -(t : ℂ) • A.resolvent (-(t : ℂ)))
    (L := (0 : X →L[ℂ] X)) (s := (LinearMap.range A.toFun : Set X)) hK ?_ ?_ hcl
  · simpa only [_root_.smul_apply, _root_.zero_apply] using hlim
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simpa only [neg_smul, norm_neg] using hbound t ht
  · intro y hy
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hy
    rw [_root_.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have hzero : Tendsto (fun t : ℝ ↦ t * ((K + 1) * ‖(u : X)‖)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [id_eq, zero_mul] using
        ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const ((K + 1) * ‖(u : X)‖)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hleft := resolvent_smul_sub_apply (hA.neg_ofReal_mem_resolventSet ht) u
    rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul] at hleft
    have hAu : A.resolvent (-(t : ℂ)) (A u) = -(t : ℂ) • A.resolvent (-(t : ℂ)) (u : X) - (u : X) :=
      (sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp hleft)).symm
    have hRu : ‖-(t : ℂ) • A.resolvent (-(t : ℂ)) (u : X)‖ ≤ K * ‖(u : X)‖ := by
      rw [neg_smul, norm_neg, ← _root_.smul_apply]
      exact (((t : ℂ) • A.resolvent (-(t : ℂ))).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _))
    rw [_root_.smul_apply, toFun_eq_coe, hAu, norm_smul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    have hbound_u : ‖-(t : ℂ) • A.resolvent (-(t : ℂ)) (u : X) - (u : X)‖ ≤ (K + 1) * ‖(u : X)‖ :=
      (norm_sub_le _ _).trans ((add_le_add hRu le_rfl).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hbound_u ht.le).trans_eq (by ring)

/-- For any sectorial operator $A$ on a complex normed space, $\ker A$ and
$\overline{\mathrm{ran}\, A}$ have trivial intersection. -/
theorem disjoint_ker_closure_range (hA : A.IsSectorialOfAngle ω) :
    Disjoint A.ker (LinearMap.range A.toFun).topologicalClosure := by
  refine Submodule.disjoint_def.mpr fun x hx_ker hx_cl ↦ ?_
  have hconst : Tendsto (fun t : ℝ ↦ -(t : ℂ) • A.resolvent (-(t : ℂ)) x) (𝓝[>] 0) (𝓝 x) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using
        (hA.neg_mul_resolvent_eq_self_of_mem_ker hx_ker ht).symm
  exact tendsto_nhds_unique hconst
    (hA.tendsto_neg_mul_resolvent_nhdsWithin_zero_of_mem_closure_range hx_cl)

end IsSectorialOfAngle

/-- An operator $A$ is sectorial of angle $0$ if and only if it is sectorial of every positive
angle $\omega \in (0, \pi)$. -/
theorem isSectorialOfAngle_zero_iff (A : X →ₗ.[ℂ] X) :
    A.IsSectorialOfAngle 0 ↔ ∀ ω, 0 < ω → ω < Real.pi → A.IsSectorialOfAngle ω := by
  refine ⟨fun hA ω hω0 hωπ ↦ hA.mono hω0.le hωπ, fun h ↦ ?_⟩
  have hhalf := h (Real.pi / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  refine ⟨le_rfl, Real.pi_pos, hhalf.isClosed, hhalf.dense_domain, fun z hz ↦ ?_,
    fun θ hθ0 hθπ ↦
      (h (θ / 2) (by linarith) (by linarith)).exists_resolvent_bound (by linarith) hθπ⟩
  rw [Complex.mem_closedSector_iff]
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  · right; by_contra hgt; push Not at hgt
    have hmem := (h (|z.arg| / 2) (by linarith)
      (by linarith [Complex.abs_arg_le_pi z, Real.pi_pos])).spectrum_subset hz
    rw [Complex.mem_closedSector_iff] at hmem
    rcases hmem with rfl | hle
    · exact hz0 rfl
    · linarith

end Sectorial

/-! ### Reflexive Banach-space ergodic splitting -/

section ReflexiveSplitting

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace IsSectorialOfAngle

variable {A : X →ₗ.[ℂ] X} {ω : ℝ}

/-- **Ergodic splitting on reflexive spaces**: if $A$ is sectorial on a reflexive complex Banach
space $X$, then $X = \ker A \oplus \overline{\mathrm{ran}\, A}$. -/
theorem isCompl_ker_topologicalClosure_range (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    IsCompl A.ker (LinearMap.range A.toFun).topologicalClosure := by
  refine ⟨hA.disjoint_ker_closure_range, codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  obtain ⟨K, _, hbound⟩ := hA.exists_neg_ofReal_resolvent_bound
  let t : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp only [t]; positivity
  let y : ℕ → X := fun n ↦ -(t n : ℂ) • A.resolvent (-(t n : ℂ)) x
  have hy_ball : ∀ n : ℕ, y n ∈ Metric.closedBall (0 : X) (K * ‖x‖) := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [y]; rw [neg_smul, norm_neg, ← _root_.smul_apply]
    exact (((t n : ℂ) • A.resolvent (-(t n : ℂ))).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hbound (t n) (ht_pos n)) (norm_nonneg x))
  have hcomp := TauCeti.isCompact_toWeakSpace_closedBall href (0 : X) (K * ‖x‖)
  obtain ⟨w, _, hw⟩ :=
    hcomp.exists_clusterPt (f := Filter.map (fun n ↦ toWeakSpace ℂ X (y n)) atTop)
      (Filter.le_principal_iff.mpr (Filter.mem_map.mpr
        (Filter.Eventually.of_forall fun n ↦ ⟨y n, hy_ball n, rfl⟩)))
  let p : X := (toWeakSpace ℂ X).symm w
  have hp_cl :
      ClusterPt (toWeakSpace ℂ X p) (Filter.map (fun n ↦ toWeakSpace ℂ X (y n)) atTop) := by
    simpa only [p, LinearEquiv.apply_symm_apply] using hw
  let F : Filter ℕ := atTop ⊓ Filter.comap (fun n ↦ toWeakSpace ℂ X (y n)) (𝓝 (toWeakSpace ℂ X p))
  have hF_ne : F.NeBot :=
    Filter.NeBot.of_map (f := F) (m := fun n ↦ toWeakSpace ℂ X (y n)) <| by
      change (Filter.map (fun n ↦ toWeakSpace ℂ X (y n))
        (atTop ⊓ Filter.comap (fun n ↦ toWeakSpace ℂ X (y n)) (𝓝 (toWeakSpace ℂ X p)))).NeBot
      rw [inf_comm, Filter.push_pull']; exact hp_cl
  have hFy : Tendsto (fun n ↦ toWeakSpace ℂ X (y n)) F (𝓝 (toWeakSpace ℂ X p)) :=
    tendsto_inf_right tendsto_comap
  let : NormedSpace ℝ X := .restrictScalars ℝ ℂ X
  let : IsScalarTower ℝ ℂ X := .of_algebraMap_smul fun _ _ ↦ rfl
  have : LocallyConvexSpace ℝ X := NormedSpace.toLocallyConvexSpace' ℂ
  have hxp : x - p ∈ (LinearMap.range A.toFun).topologicalClosure := by
    have hdiff_mem : ∀ n : ℕ, x - y n ∈ LinearMap.range A.toFun := fun n ↦ by
      refine LinearMap.mem_range.mpr ⟨-⟨A.resolvent (-(t n : ℂ)) x,
        resolvent_mem_domain (hA.neg_ofReal_mem_resolventSet (ht_pos n)) x⟩, ?_⟩
      rw [toFun_eq_coe, A.map_neg, apply_resolvent (hA.neg_ofReal_mem_resolventSet (ht_pos n)) x]
      dsimp only [y]; abel
    have hFdiff : Tendsto (fun n ↦ toWeakSpace ℂ X (x - y n)) F (𝓝 (toWeakSpace ℂ X (x - p))) := by
      simpa only [_root_.map_sub] using (tendsto_const_nhds (x := toWeakSpace ℂ X x)).sub hFy
    have hcl_weak : toWeakSpace ℂ X (x - p) ∈
        _root_.closure (toWeakSpace ℂ X '' (LinearMap.range A.toFun : Set X)) :=
      mem_closure_of_tendsto hFdiff
        (Filter.Eventually.of_forall fun n ↦ ⟨x - y n, hdiff_mem n, rfl⟩)
    have hconv : Convex ℝ (LinearMap.range A.toFun : Set X) :=
      ((LinearMap.range A.toFun).restrictScalars ℝ).convex
    rw [← hconv.toWeakSpace_closure ℂ] at hcl_weak
    obtain ⟨z, hz, hzeq⟩ := hcl_weak
    rwa [← (toWeakSpace ℂ X).injective hzeq]
  have hp_ker : p ∈ A.ker := by
    have hy_dom : ∀ n : ℕ, y n ∈ A.domain := fun n ↦
      A.domain.smul_mem (-(t n : ℂ))
        (resolvent_mem_domain (hA.neg_ofReal_mem_resolventSet (ht_pos n)) x)
    have hAy_eq : ∀ n : ℕ, A ⟨y n, hy_dom n⟩ = -(t n : ℂ) • (y n - x) := fun n ↦ by
      have hsub : (⟨y n, hy_dom n⟩ : A.domain) =
          -(t n : ℂ) • ⟨A.resolvent (-(t n : ℂ)) x,
            resolvent_mem_domain (hA.neg_ofReal_mem_resolventSet (ht_pos n)) x⟩ := Subtype.ext rfl
      rw [hsub, A.map_smul, apply_resolvent (hA.neg_ofReal_mem_resolventSet (ht_pos n)) x]
    have hAy_norm : Tendsto (fun n ↦ A ⟨y n, hy_dom n⟩) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hzero : Tendsto (fun n ↦ t n * ((K + 1) * ‖x‖)) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ((K + 1) * ‖x‖)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
      rw [hAy_eq n, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (ht_pos n).le]
      have hyn : ‖y n‖ ≤ K * ‖x‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hy_ball n
      exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hyn le_rfl))
        (ht_pos n).le).trans_eq (by ring)
    have hFAy : Tendsto (fun n ↦ toWeakSpace ℂ X (A ⟨y n, hy_dom n⟩)) F (𝓝 (toWeakSpace ℂ X 0)) :=
      ((toWeakSpaceCLM ℂ X).continuous.tendsto 0).comp (hAy_norm.mono_left inf_le_left)
    have hcl_weak : toWeakSpace ℂ (X × X) (p, 0) ∈
        _root_.closure (toWeakSpace ℂ (X × X) '' (A.graph : Set (X × X))) :=
      mem_closure_of_tendsto (tendsto_toWeakSpace_prod hFy hFAy)
        (Filter.Eventually.of_forall fun n ↦
          ⟨(y n, A ⟨y n, hy_dom n⟩), A.mem_graph ⟨y n, hy_dom n⟩, rfl⟩)
    let : NormedSpace ℝ (X × X) := .restrictScalars ℝ ℂ (X × X)
    let : IsScalarTower ℝ ℂ (X × X) := .of_algebraMap_smul fun _ _ ↦ rfl
    have : LocallyConvexSpace ℝ (X × X) := NormedSpace.toLocallyConvexSpace' ℂ
    have hconv : Convex ℝ (A.graph : Set (X × X)) := (A.graph.restrictScalars ℝ).convex
    rw [← hconv.toWeakSpace_closure ℂ, hA.isClosed.closure_eq] at hcl_weak
    obtain ⟨q, hq, hqeq⟩ := hcl_weak
    rw [(toWeakSpace ℂ (X × X)).injective hqeq, SetLike.mem_coe, A.mem_graph_iff] at hq
    obtain ⟨u, hu1, hu2⟩ := hq
    exact mem_ker_iff.mpr ⟨u, hu1.symm, hu2⟩
  rw [← add_sub_cancel p x]
  exact Submodule.add_mem_sup hp_ker hxp

/-- On a reflexive complex Banach space, a sectorial operator $A$ is injective if and only if
its range is dense. -/
theorem ker_eq_bot_iff_dense_range (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    A.ker = ⊥ ↔ Dense (LinearMap.range A.toFun : Set X) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have hcompl := hA.isCompl_ker_topologicalClosure_range href
  exact ⟨fun hker ↦ by have h := hcompl.sup_eq_top; rwa [hker, bot_sup_eq] at h,
    fun htop ↦ by have h := hcompl.inf_eq_bot; rwa [htop, inf_top_eq] at h⟩

private lemma isClosed_graph_kerProj (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    _root_.IsClosed
      ((A.ker.projection (LinearMap.range A.toFun).topologicalClosure
        (hA.isCompl_ker_topologicalClosure_range href)).graph : Set (X × X)) := by
  let hcompl := hA.isCompl_ker_topologicalClosure_range href
  let P₀ : X →ₗ[ℂ] X := A.ker.projection (LinearMap.range A.toFun).topologicalClosure hcompl
  have hxP : ∀ x : X, x - P₀ x ∈ (LinearMap.range A.toFun).topologicalClosure := fun x ↦ by
    rw [← Submodule.projection_apply_eq_zero_iff hcompl]
    change P₀ (x - P₀ x) = 0
    rw [LinearMap.map_sub, sub_eq_zero]
    exact (Submodule.projection_apply_of_mem_left hcompl
      (Submodule.projection_apply_mem hcompl x)).symm
  have heq : (P₀.graph : Set (X × X)) =
      (Prod.snd ⁻¹' (A.ker : Set X)) ∩
        ((fun p : X × X ↦ p.1 - p.2) ⁻¹'
          ((LinearMap.range A.toFun).topologicalClosure : Set X)) := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun h ↦ h ▸ ⟨Submodule.projection_apply_mem hcompl x, hxP x⟩, fun ⟨hy, hxy⟩ ↦ ?_⟩
    have hker : y - P₀ x ∈ A.ker := A.ker.sub_mem hy (Submodule.projection_apply_mem hcompl x)
    have hcl : y - P₀ x ∈ (LinearMap.range A.toFun).topologicalClosure := by
      have : y - P₀ x = (x - P₀ x) - (x - y) := by abel
      rw [this]; exact (LinearMap.range A.toFun).topologicalClosure.sub_mem (hxP x) hxy
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hcompl.disjoint _ hker hcl)
  rw [heq]
  exact (hA.isClosed_ker.preimage continuous_snd).inter
    ((Submodule.isClosed_topologicalClosure _).preimage (continuous_fst.sub continuous_snd))

/-- The bounded ergodic projection onto $\ker A$ along $\overline{\mathrm{ran}\, A}$ for a
sectorial operator $A$ on a reflexive complex Banach space. -/
noncomputable def kerProj (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) : X →L[ℂ] X :=
  let _ : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual href
  ContinuousLinearMap.ofIsClosedGraph (hA.isClosed_graph_kerProj href)

lemma coe_kerProj (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    (hA.kerProj href : X →ₗ[ℂ] X) =
      A.ker.projection (LinearMap.range A.toFun).topologicalClosure
        (hA.isCompl_ker_topologicalClosure_range href) := by
  let _ : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual href
  exact ContinuousLinearMap.coe_ofIsClosedGraph (hA.isClosed_graph_kerProj href)

lemma kerProj_mem_ker (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) (x : X) :
    hA.kerProj href x ∈ A.ker := by
  change (hA.kerProj href : X →ₗ[ℂ] X) x ∈ A.ker
  rw [hA.coe_kerProj href]; exact Submodule.projection_apply_mem _ x

lemma sub_kerProj_mem_closure_range (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) (x : X) :
    x - hA.kerProj href x ∈ (LinearMap.range A.toFun).topologicalClosure := by
  have hcompl := hA.isCompl_ker_topologicalClosure_range href
  rw [← Submodule.projection_apply_eq_zero_iff hcompl, LinearMap.map_sub, ← hA.coe_kerProj href]
  change hA.kerProj href x - (hA.kerProj href : X →ₗ[ℂ] X) (hA.kerProj href x) = 0
  rw [hA.coe_kerProj href,
    Submodule.projection_apply_of_mem_left hcompl (hA.kerProj_mem_ker href x), sub_self]

@[simp]
lemma kerProj_apply_of_mem_ker (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) {x : X} (hx : x ∈ A.ker) :
    hA.kerProj href x = x := by
  change (hA.kerProj href : X →ₗ[ℂ] X) x = x
  rw [hA.coe_kerProj href]; exact Submodule.projection_apply_of_mem_left _ hx

@[simp]
lemma kerProj_apply_of_mem_closure_range (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    {x : X} (hx : x ∈ (LinearMap.range A.toFun).topologicalClosure) : hA.kerProj href x = 0 := by
  change (hA.kerProj href : X →ₗ[ℂ] X) x = 0
  rw [hA.coe_kerProj href]; exact Submodule.projection_apply_of_mem_right _ hx

@[simp]
lemma kerProj_kerProj (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) (x : X) :
    hA.kerProj href (hA.kerProj href x) = hA.kerProj href x :=
  hA.kerProj_apply_of_mem_ker href (hA.kerProj_mem_ker href x)

/-- The ergodic kernel projection `kerProj` is idempotent: $P \circ P = P$. -/
theorem kerProj_comp_kerProj (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    (hA.kerProj href).comp (hA.kerProj href) = hA.kerProj href :=
  ContinuousLinearMap.ext (hA.kerProj_kerProj href)

/-- The range of `kerProj` equals $\ker A$. -/
theorem range_kerProj (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    LinearMap.range (hA.kerProj href : X →ₗ[ℂ] X) = A.ker :=
  (hA.coe_kerProj href) ▸ Submodule.range_projection _

/-- The kernel of `kerProj` equals $\overline{\mathrm{ran}\, A}$. -/
theorem ker_kerProj (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    LinearMap.ker (hA.kerProj href : X →ₗ[ℂ] X) = (LinearMap.range A.toFun).topologicalClosure := by
  ext x; rw [LinearMap.mem_ker, hA.coe_kerProj href, Submodule.projection_apply_eq_zero_iff]

/-- On a reflexive space, $-t (-t - A)^{-1} x \to \mathrm{kerProj}\, x$ strongly as $t \to 0^+$. -/
theorem tendsto_neg_mul_resolvent_nhdsWithin_zero_kerProj (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) (x : X) :
    Tendsto (fun t : ℝ ↦ -(t : ℂ) • A.resolvent (-(t : ℂ)) x) (𝓝[>] 0) (𝓝 (hA.kerProj href x)) := by
  have hlim := (tendsto_const_nhds (x := hA.kerProj href x)).add
    (hA.tendsto_neg_mul_resolvent_nhdsWithin_zero_of_mem_closure_range
      (hA.sub_kerProj_mem_closure_range href x))
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [ContinuousLinearMap.map_sub, smul_sub,
    hA.neg_mul_resolvent_eq_self_of_mem_ker (hA.kerProj_mem_ker href x) ht, add_sub_cancel]

end IsSectorialOfAngle

end ReflexiveSplitting

/-! ### Hilbert-space reflexivity and adjoint sectoriality -/

section HilbertAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every closed, densely defined operator $A$ on a complex Hilbert space satisfies
$A^{\dagger\dagger} = A$. -/
theorem adjoint_adjoint_eq {A : H →ₗ.[ℂ] H} (hAd : Dense (A.domain : Set H)) (hAc : A.IsClosed) :
    A.adjoint.adjoint = A := by
  apply eq_of_eq_graph
  rw [adjoint_graph_eq_graph_adjoint (dense_adjoint_domain hAc.isClosable),
    adjoint_graph_eq_graph_adjoint hAd, Submodule.adjoint_adjoint _ hAc.isComplete]

private lemma isResolventAt_adjoint_of_dense {A : H →ₗ.[ℂ] H}
    (hAd : Dense (A.domain : Set H)) {z : ℂ} {R : H →L[ℂ] H} (hR : IsResolventAt A z R) :
    IsResolventAt A.adjoint (starRingEnd ℂ z) R.adjoint := by
  rw [isResolventAt_iff_forall_mem_graph]
  have hRgraph := isResolventAt_iff_forall_mem_graph.mp hR
  refine ⟨fun y ↦ ?_, fun p hp ↦ ?_⟩
  · rw [adjoint_graph_eq_graph_adjoint hAd, Submodule.mem_adjoint_iff]
    intro a b hab
    have hinner := congrArg (fun u ↦ ⟪u, y⟫_ℂ) (hRgraph.2 (a, b) hab)
    rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul, inner_sub_left,
      inner_smul_left] at hinner
    rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right, inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right]
    linear_combination -hinner
  · rw [adjoint_graph_eq_graph_adjoint hAd, Submodule.mem_adjoint_iff] at hp
    refine ext_inner_left ℂ fun x ↦ ?_
    have hpair := hp (R x) (z • R x - x) (hRgraph.1 x)
    rw [inner_sub_left, inner_smul_left] at hpair
    rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right, inner_smul_right]
    linear_combination hpair

/-- For a closed, densely defined operator $A$ on a complex Hilbert space, $R^\dagger$ is the
resolvent of $A^\dagger$ at $\bar z$ if and only if $R$ is the resolvent of $A$ at $z$. -/
theorem isResolventAt_adjoint_iff {A : H →ₗ.[ℂ] H} (hAd : Dense (A.domain : Set H))
    (hAc : A.IsClosed) {z : ℂ} {R : H →L[ℂ] H} :
    IsResolventAt A.adjoint (starRingEnd ℂ z) R.adjoint ↔ IsResolventAt A z R := by
  refine ⟨fun h ↦ ?_, isResolventAt_adjoint_of_dense hAd⟩
  simpa only [adjoint_adjoint_eq hAd hAc, starRingEnd_self_apply,
    ContinuousLinearMap.adjoint_adjoint] using
    isResolventAt_adjoint_of_dense (dense_adjoint_domain hAc.isClosable) h

/-- For a closed, densely defined operator $A$ on a complex Hilbert space,
$\bar z \in \rho(A^\dagger)$ if and only if $z \in \rho(A)$. -/
theorem conj_mem_resolventSet_adjoint_iff {A : H →ₗ.[ℂ] H} (hAd : Dense (A.domain : Set H))
    (hAc : A.IsClosed) {z : ℂ} :
    starRingEnd ℂ z ∈ A.adjoint.resolventSet ↔ z ∈ A.resolventSet := by
  rw [mem_resolventSet_iff, mem_resolventSet_iff]
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S.adjoint, (isResolventAt_adjoint_iff hAd hAc).mp ?_⟩,
    fun ⟨R, hR⟩ ↦ ⟨R.adjoint, (isResolventAt_adjoint_iff hAd hAc).mpr hR⟩⟩
  simpa only [ContinuousLinearMap.adjoint_adjoint] using hS

/-- For a closed, densely defined operator $A$ on a complex Hilbert space and $z \in \rho(A)$,
the resolvent of the adjoint satisfies $R(\bar z, A^\dagger) = R(z, A)^\dagger$. -/
theorem adjoint_resolvent_eq {A : H →ₗ.[ℂ] H} (hAd : Dense (A.domain : Set H))
    (hAc : A.IsClosed) {z : ℂ} (hz : z ∈ A.resolventSet) :
    A.adjoint.resolvent (starRingEnd ℂ z) = (A.resolvent z).adjoint :=
  resolvent_eq_of_isResolventAt
    ((isResolventAt_adjoint_iff hAd hAc).mpr (isResolventAt_resolvent hz))

private lemma surjective_inclusionInDoubleDual_hilbert :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ H) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

namespace IsSectorialOfAngle

variable {A : H →ₗ.[ℂ] H} {ω : ℝ}

/-- Ergodic splitting $H = \ker A \oplus \overline{\mathrm{ran}\, A}$ for a sectorial operator on
a complex Hilbert space. -/
theorem isCompl_ker_topologicalClosure_range_hilbert (hA : A.IsSectorialOfAngle ω) :
    IsCompl A.ker (LinearMap.range A.toFun).topologicalClosure :=
  hA.isCompl_ker_topologicalClosure_range surjective_inclusionInDoubleDual_hilbert

/-- On a complex Hilbert space, a sectorial operator $A$ is injective if and only if its range is
dense. -/
theorem ker_eq_bot_iff_dense_range_hilbert (hA : A.IsSectorialOfAngle ω) :
    A.ker = ⊥ ↔ Dense (LinearMap.range A.toFun : Set H) :=
  hA.ker_eq_bot_iff_dense_range surjective_inclusionInDoubleDual_hilbert

/-- **Adjoint sectoriality**: if $A$ is sectorial of angle $\omega$ on a complex Hilbert space,
then its adjoint $A^\dagger$ is also sectorial of angle $\omega$. -/
theorem adjoint (hA : A.IsSectorialOfAngle ω) : A.adjoint.IsSectorialOfAngle ω := by
  refine ⟨hA.nonneg, hA.lt_pi, adjoint_isClosed hA.dense_domain,
    dense_adjoint_domain hA.isClosed.isClosable, ?_, ?_⟩
  · intro z hz
    rw [mem_spectrum_iff] at hz
    have hconj : starRingEnd ℂ z ∈ A.spectrum := by
      rw [mem_spectrum_iff]; intro hres
      have hres' := (conj_mem_resolventSet_adjoint_iff hA.dense_domain hA.isClosed).mpr hres
      rw [starRingEnd_self_apply] at hres'; exact hz hres'
    exact Complex.conj_mem_closedSector_iff.mp (hA.spectrum_subset hconj)
  · intro θ hωθ hθπ
    obtain ⟨K, hK, hbound⟩ := hA.exists_resolvent_bound hωθ hθπ
    refine ⟨K, hK, fun z hz ↦ ?_⟩
    set w : ℂ := starRingEnd ℂ z
    have hw_not : w ∉ Complex.closedSector θ := by rwa [Complex.conj_mem_closedSector_iff]
    have hw_res : w ∈ A.resolventSet :=
      hA.mem_resolventSet fun hmem ↦ hw_not (Complex.closedSector_mono hωθ.le hmem)
    have hres_eq : A.adjoint.resolvent z = (A.resolvent w).adjoint := by
      simpa only [w, starRingEnd_self_apply] using
        adjoint_resolvent_eq hA.dense_domain hA.isClosed hw_res
    have hsmul : z • A.adjoint.resolvent z = (w • A.resolvent w).adjoint := by
      rw [hres_eq, LinearIsometryEquiv.map_smulₛₗ, starRingEnd_self_apply]
    rw [hsmul, ContinuousLinearMap.adjoint.norm_map]
    exact hbound w hw_not

/-- If a sectorial operator $A$ on a complex Hilbert space is injective, then its adjoint
$A^\dagger$ is also injective. -/
theorem ker_adjoint_eq_bot_of_ker_eq_bot (hA : A.IsSectorialOfAngle ω) (hker : A.ker = ⊥) :
    A.adjoint.ker = ⊥ := by
  rw [ker_adjoint_eq_orthogonal_range hA.dense_domain, PaperLib.LinearPMap.range_def]
  exact Submodule.topologicalClosure_eq_top_iff.mp
    (Submodule.dense_iff_topologicalClosure_eq_top.mp
      (hA.ker_eq_bot_iff_dense_range_hilbert.mp hker))

/-- On a complex Hilbert space, a sectorial operator $A$ is injective if and only if its adjoint
$A^\dagger$ is injective. -/
theorem ker_adjoint_eq_bot_iff (hA : A.IsSectorialOfAngle ω) :
    A.adjoint.ker = ⊥ ↔ A.ker = ⊥ :=
  ⟨fun hker ↦ by
    have h := hA.adjoint.ker_adjoint_eq_bot_of_ker_eq_bot hker
    rwa [adjoint_adjoint_eq hA.dense_domain hA.isClosed] at h,
   hA.ker_adjoint_eq_bot_of_ker_eq_bot⟩

end IsSectorialOfAngle

end HilbertAdjoint

/-! ### Iterated operator powers on `LinearPMap.domainPow` and resolvent regularity -/

section IteratedPowers

section AlgebraicPowers

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- The $k$-th iterated partial linear operator $A^k$ defined on `A.domainPow k` by applying `A`
$k$ times in succession. -/
@[expose]
def pow (A : E →ₗ.[R] E) (k : ℕ) : E →ₗ.[R] E where
  domain := A.domainPow k
  toFun :=
    Nat.rec (motive := fun n ↦ A.domainPow n →ₗ[R] E)
      (A.domainPow 0).subtype
      (fun n ih ↦
        ih.comp
          ((A.toFun.comp (Submodule.inclusion (domainPow_succ_le_domain A n))).codRestrict
            (A.domainPow n) fun x ↦ apply_mem_domainPow x.2))
      k

@[simp]
lemma pow_domain (A : E →ₗ.[R] E) (k : ℕ) : (A.pow k).domain = A.domainPow k := rfl

@[simp, grind =]
lemma pow_zero_apply (A : E →ₗ.[R] E) (x : (A.pow 0).domain) : A.pow 0 x = (x : E) := rfl

@[simp, grind =]
lemma pow_succ_apply (A : E →ₗ.[R] E) (k : ℕ) (x : (A.pow (k + 1)).domain) :
    A.pow (k + 1) x =
      A.pow k ⟨A ⟨(x : E), domainPow_succ_le_domain A k x.2⟩, apply_mem_domainPow x.2⟩ := rfl

@[simp]
lemma pow_zero (A : E →ₗ.[R] E) : A.pow 0 = (LinearMap.id : E →ₗ[R] E).toPMap ⊤ :=
  LinearPMap.ext (domainPow_zero A) fun _ _ _ ↦ rfl

@[simp]
lemma pow_one (A : E →ₗ.[R] E) : A.pow 1 = A :=
  LinearPMap.ext (domainPow_one A) fun _ _ _ ↦ by rw [pow_succ_apply, pow_zero_apply]

end AlgebraicPowers

section ResolventRegularity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- At any resolvent point $z \in \rho(A)$, the resolvent $R(z, A)$ maps $D(A^k)$ into
$D(A^{k + 1})$. -/
theorem resolvent_mem_domainPow_succ {A : X →ₗ.[ℂ] X} {z : ℂ} (hz : z ∈ A.resolventSet)
    {k : ℕ} {x : X} (hx : x ∈ A.domainPow k) :
    A.resolvent z x ∈ A.domainPow (k + 1) := by
  induction k generalizing x with
  | zero => rw [domainPow_one]; exact resolvent_mem_domain hz x
  | succ k ih =>
    obtain ⟨hx_dom, hAx⟩ := mem_domainPow_succ.mp hx
    refine mem_domainPow_succ.mpr ⟨resolvent_mem_domain hz x, ?_⟩
    rw [← resolvent_apply_comm hz ⟨x, hx_dom⟩]; exact ih hAx

/-- At any resolvent point $z \in \rho(A)$, the $k$-th power $R(z, A)^k$ maps $X$ into
$D(A^k)$. -/
theorem resolvent_pow_mem_domainPow {A : X →ₗ.[ℂ] X} {z : ℂ} (hz : z ∈ A.resolventSet)
    (k : ℕ) (x : X) :
    ((A.resolvent z) ^ k) x ∈ A.domainPow k := by
  induction k with
  | zero => rw [domainPow_zero]; exact Submodule.mem_top
  | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact resolvent_mem_domainPow_succ hz ih

/-- At any resolvent point $z \in \rho(A)$, the resolvent $R(z, A)$ commutes with the $k$-th
power `A.pow k` on $D(A^k)$. -/
theorem resolvent_pow_comm {A : X →ₗ.[ℂ] X} {z : ℂ} (hz : z ∈ A.resolventSet)
    (k : ℕ) (x : (A.pow k).domain) :
    A.resolvent z (A.pow k x) =
      A.pow k ⟨A.resolvent z (x : X),
        domainPow_succ_le A k (resolvent_mem_domainPow_succ hz x.2)⟩ := by
  induction k with
  | zero => simp only [pow_zero_apply]
  | succ k ih =>
    have hx_dom : (x : X) ∈ A.domain := domainPow_succ_le_domain A k x.2
    rw [pow_succ_apply, pow_succ_apply]
    refine (ih ⟨A ⟨(x : X), hx_dom⟩, apply_mem_domainPow x.2⟩).trans ?_
    congr 1; exact Subtype.ext (resolvent_apply_comm hz ⟨(x : X), hx_dom⟩)

namespace IsSectorialOfAngle

variable {A : X →ₗ.[ℂ] X} {ω : ℝ}

/-- Every iterated domain $D(A^k)$ of a sectorial operator $A$ is dense in $X$. -/
theorem dense_domainPow (hA : A.IsSectorialOfAngle ω) (k : ℕ) :
    Dense (A.domainPow k : Set X) := by
  induction k with
  | zero => rw [domainPow_zero, Submodule.top_coe]; exact dense_univ
  | succ k ih =>
    rw [dense_iff_closure_eq]
    have hsub : (A.domainPow k : Set X) ⊆ _root_.closure (A.domainPow (k + 1) : Set X) := by
      intro y hy
      refine mem_closure_of_tendsto (hA.tendsto_neg_mul_resolvent_atTop y) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (A.domainPow (k + 1)).smul_mem (-(t : ℂ))
        (resolvent_mem_domainPow_succ (hA.neg_ofReal_mem_resolventSet ht) hy)
    have hcl := closure_minimal hsub isClosed_closure
    rw [ih.closure_eq] at hcl
    exact Set.Subset.antisymm (Set.subset_univ _) hcl

/-- If a sectorial operator $A$ has dense range, then $D(A) \cap \mathrm{ran}\, A$ is dense in
$X$. -/
theorem dense_domain_inf_range (hA : A.IsSectorialOfAngle ω)
    (hrange : Dense (LinearMap.range A.toFun : Set X)) :
    Dense ((A.domain ⊓ LinearMap.range A.toFun : Submodule ℂ X) : Set X) := by
  rw [dense_iff_closure_eq]
  have hsub : (LinearMap.range A.toFun : Set X) ⊆
      _root_.closure ((A.domain ⊓ LinearMap.range A.toFun : Submodule ℂ X) : Set X) := by
    intro y hy
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hy
    refine mem_closure_of_tendsto (hA.tendsto_neg_mul_resolvent_atTop (A u)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hres := hA.neg_ofReal_mem_resolventSet ht
    refine ⟨A.domain.smul_mem (-(t : ℂ)) (resolvent_mem_domain hres (A u)), ?_⟩
    rw [resolvent_apply_comm hres u]
    refine LinearMap.mem_range.mpr ⟨-(t : ℂ) • ⟨A.resolvent (-(t : ℂ)) (u : X),
      resolvent_mem_domain hres (u : X)⟩, ?_⟩
    rw [toFun_eq_coe, A.map_smul]
  have hcl := closure_minimal hsub isClosed_closure
  rw [hrange.closure_eq] at hcl
  exact Set.Subset.antisymm (Set.subset_univ _) hcl

end IsSectorialOfAngle

end ResolventRegularity

end IteratedPowers

/-! ### Non-vacuity positive and negative witnesses -/

section Witnesses

private noncomputable def diagTwoCLM (d : Fin 2 → ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ d i * x i)
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] }
    (max ‖d 0‖ ‖d 1‖)
    (fun x ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hM : 0 ≤ max ‖d 0‖ ‖d 1‖ := le_trans (norm_nonneg _) (le_max_left _ _)
      have hsq : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ d i * x i)‖ ^ 2 ≤
          (max ‖d 0‖ ‖d 1‖ * ‖x‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, norm_mul, mul_pow]
        have h0 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left ‖d 0‖ ‖d 1‖) 2
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right ‖d 0‖ ‖d 1‖) 2
        nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin 2 ↦ d i * x i)),
        mul_nonneg hM (norm_nonneg x)])

private lemma isSectorialOfAngle_zero_diagTwo (r : Fin 2 → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ((diagTwoCLM (fun i ↦ (r i : ℂ))).toLinearMap.toPMap ⊤).IsSectorialOfAngle 0 := by
  set d : Fin 2 → ℂ := fun i ↦ (r i : ℂ)
  set A : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (diagTwoCLM d).toLinearMap.toPMap ⊤
  have hres : ∀ z : ℂ, z ∉ Complex.closedSector 0 →
      IsResolventAt A z (diagTwoCLM (fun i ↦ (z - d i)⁻¹)) := by
    intro z hz
    have hne : ∀ i : Fin 2, z - d i ≠ 0 := fun i heq ↦ by
      have hz_eq : z = (r i : ℂ) := sub_eq_zero.mp heq
      exact hz (by rw [Complex.closedSector_zero_eq]
                   exact ⟨by simpa only [hz_eq, Complex.ofReal_re] using hr i, by simp [hz_eq]⟩)
    refine ⟨fun _ ↦ Submodule.mem_top, fun y ↦ ?_, fun x ↦ ?_⟩
    · ext i; change z * ((z - d i)⁻¹ * y i) - d i * ((z - d i)⁻¹ * y i) = y i
      linear_combination y i * mul_inv_cancel₀ (hne i)
    · ext i
      change (z - d i)⁻¹ * (z * (x : EuclideanSpace ℂ (Fin 2)) i -
        d i * (x : EuclideanSpace ℂ (Fin 2)) i) = (x : EuclideanSpace ℂ (Fin 2)) i
      linear_combination (x : EuclideanSpace ℂ (Fin 2)) i * inv_mul_cancel₀ (hne i)
  have hcl : A.IsClosed := isClosed_of_mem_resolventSet
    (hres (-1) (by
      simpa using Complex.neg_ofReal_notMem_closedSector zero_lt_one Real.pi_pos)).mem_resolventSet
  refine ⟨le_rfl, Real.pi_pos, hcl,
    by simpa only [A, LinearMap.toPMap_domain, Submodule.top_coe] using
      (dense_univ : Dense (Set.univ : Set (EuclideanSpace ℂ (Fin 2)))),
    fun z hz ↦ by by_contra hnot; exact (A.mem_spectrum_iff z).mp hz (hres z hnot).mem_resolventSet,
    fun θ hθ0 hθπ ↦ ?_⟩
  refine ⟨(Real.sin θ)⁻¹, inv_pos.mpr (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ), fun z hz ↦ ?_⟩
  have hReq : A.resolvent z = diagTwoCLM (fun i ↦ (z - d i)⁻¹) :=
    resolvent_eq_of_isResolventAt (hres z fun h0 ↦ hz (Complex.closedSector_mono hθ0.le h0))
  have hsmul : z • A.resolvent z = diagTwoCLM (fun i ↦ z / (z - d i)) := by
    ext x i; rw [hReq, _root_.smul_apply, PiLp.smul_apply, smul_eq_mul]
    change z * ((z - d i)⁻¹ * x i) = z / (z - d i) * x i; rw [div_eq_mul_inv, mul_assoc]
  rw [hsmul]
  exact (LinearMap.mkContinuous_norm_le _ (le_trans (norm_nonneg _) (le_max_left _ _)) _).trans
    (max_le (norm_div_sub_ofReal_le hθ0 hθπ (hr 0) hz) (norm_div_sub_ofReal_le hθ0 hθπ (hr 1) hz))

/-- Positive injective witness: $\mathrm{diag}(1, 2)$ on $\mathbb{C}^2$ as a `LinearPMap`. -/
noncomputable def diagOneTwoPMap : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (diagTwoCLM (fun i ↦ ((![(1 : ℝ), 2] i : ℝ) : ℂ))).toLinearMap.toPMap ⊤

/-- The diagonal operator `diagOneTwoPMap` is sectorial of angle $0$. -/
theorem isSectorialOfAngle_diagOneTwoPMap : diagOneTwoPMap.IsSectorialOfAngle 0 :=
  isSectorialOfAngle_zero_diagTwo ![1, 2] fun i ↦ by fin_cases i <;> norm_num

/-- The diagonal operator `diagOneTwoPMap` is injective (`ker = ⊥`). -/
theorem ker_diagOneTwoPMap : diagOneTwoPMap.ker = ⊥ := by
  rw [eq_bot_iff]; intro x hx; obtain ⟨u, rfl, hu⟩ := mem_ker_iff.mp hx
  rw [Submodule.mem_bot]; ext i
  have hi := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) hu
  change (((![(1 : ℝ), 2] i : ℝ) : ℂ) * (u : EuclideanSpace ℂ (Fin 2)) i) = 0 at hi
  fin_cases i <;> simpa using hi

/-- Positive non-injective witness: $\mathrm{diag}(1, 0)$ on $\mathbb{C}^2$ as a `LinearPMap`. -/
noncomputable def projFirstPMap : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (diagTwoCLM (fun i ↦ ((![(1 : ℝ), 0] i : ℝ) : ℂ))).toLinearMap.toPMap ⊤

/-- The coordinate projection `projFirstPMap` is sectorial of angle $0$. -/
theorem isSectorialOfAngle_projFirstPMap : projFirstPMap.IsSectorialOfAngle 0 :=
  isSectorialOfAngle_zero_diagTwo ![1, 0] fun i ↦ by fin_cases i <;> norm_num

/-- The coordinate projection `projFirstPMap` has nontrivial kernel. -/
theorem ker_projFirstPMap_ne_bot : projFirstPMap.ker ≠ ⊥ := by
  intro hbot
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(0 : ℂ), 1]
  have he₁_ker : e₁ ∈ projFirstPMap.ker := by
    refine mem_ker_iff.mpr ⟨⟨e₁, Submodule.mem_top⟩, rfl, ?_⟩
    ext i; change (((![(1 : ℝ), 0] i : ℝ) : ℂ) * e₁ i) = 0; fin_cases i <;> simp [e₁]
  rw [hbot, Submodule.mem_bot] at he₁_ker
  simpa [e₁] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) he₁_ker

/-- Negative non-tautology witness: $-I$ on a complex normed space `X` as a `LinearPMap`. -/
def negIdPMap (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : X →ₗ.[ℂ] X :=
  ((-LinearMap.id : X →ₗ[ℂ] X)).toPMap ⊤

/-- On any nontrivial complex normed space `X`, `negIdPMap X` is not sectorial of any angle. -/
theorem not_isSectorialOfAngle_negIdPMap (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] (ω : ℝ) : ¬ (negIdPMap X).IsSectorialOfAngle ω := by
  intro hA
  have hres : -(1 : ℂ) ∈ (negIdPMap X).resolventSet := by
    simpa using hA.neg_ofReal_mem_resolventSet zero_lt_one
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have heig : negIdPMap X ⟨x, Submodule.mem_top⟩ = (-(1 : ℂ)) • x := by simp [negIdPMap]
  exact hx (congrArg Subtype.val (eq_zero_of_apply_eq_smul hres ⟨x, Submodule.mem_top⟩ heig))

end Witnesses

end LinearPMap
