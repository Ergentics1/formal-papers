module

public import PaperLib.Combinatorics.SpectralGraph.ExpanderFamily
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import PaperLib.Probability.MixingCutoff.ContinuousChain

/-!
# Continuous-Time Matrix Cutoff, Expander Sequences, and the Transitive Expanders Conjecture

This module develops continuous-time cutoff for sequences of finite-state Markov transition
matrices, symmetric-support and sparsity invariants, simple random walk transition matrices on
finite simple graphs, expander sequences, and the Levin–Peres transitive expanders cutoff
conjecture:

1. **Symmetric support and sparsity (`Matrix.HasSymmetricSupport`, `Matrix.minPosEntry`)**:
   equivalence of positive-entry symmetry, preservation under powers of stochastic matrices, and
   the inverse-degree row support cardinality bound.
2. **Continuous-time matrix cutoff (`ProbabilityTheory.ExhibitsContChainCutoff`)**:
   ratio-of-mixing-times definition $t_{\mathrm{mix}}^{(n)}(\varepsilon') /
   t_{\mathrm{mix}}^{(n)}(\varepsilon) \to 1$, automatic divergence
   $t_{\mathrm{mix}}^{(n)}(\varepsilon) \to \infty$ and $|S_n| \ge 2$ via $1$-Lipschitz decay of
   `ctmcMaxTvDist`, equivalence with `ProbabilityTheory.HasContCutoff`, and window sufficiency.
3. **Graph random walks, spectral expanders, and `SimpleGraph.IsExpanderSequence`**:
   `SimpleGraph.randomWalkMatrix`, isomorphism invariance of mixing times and Poincaré/Cheeger
   constants, equivalence between `SimpleGraph.IsExpanderSequence` and uniform sparsity/Cheeger
   assumptions, the Poincaré lower bound $1 - \mu / d \le \gamma(K_G)$ for `(d, μ)`-spectral
   expanders, and explicit constant-degree expander sequences via
   `SimpleGraph.exists_isSpectralExpander_family`.
4. **Canonical open conjecture (`SimpleGraph.TransitiveExpanderCutoffConjecture`)**:
   Levin–Peres conjecture that every vertex-transitive expander sequence exhibits continuous-time
   cutoff, with universe-polymorphic transfer and constant-$K_2$ sharpness witnesses.

## Main declarations

* `Matrix.HasSymmetricSupport`, `Matrix.minPosEntry`,
  `Matrix.minPosEntry_pos_of_isStochasticMatrix`, `Matrix.card_filter_pos_le_inv_minPosEntry`.
* `ProbabilityTheory.ExhibitsContChainCutoff`,
  `ProbabilityTheory.ExhibitsContChainCutoff.tendsto_ctmcMixingTime_atTop`,
  `ProbabilityTheory.exhibitsContChainCutoff_iff_hasContCutoff`.
* `SimpleGraph.randomWalkMatrix`, `SimpleGraph.isStochasticMatrix_randomWalkMatrix`,
  `SimpleGraph.hasSymmetricSupport_randomWalkMatrix`,
  `SimpleGraph.isIrreducible_randomWalkMatrix_of_connected`,
  `SimpleGraph.stationaryDist_randomWalkMatrix_of_isRegularOfDegree`,
  `SimpleGraph.IsExpanderSequence`, `SimpleGraph.isExpanderSequence_iff_cheeger`,
  `SimpleGraph.isExpanderSequence_iff_minPosEntry_cheeger`,
  `SimpleGraph.IsSpectralExpander.one_sub_div_le_poincareConst`,
  `SimpleGraph.exists_isExpanderSequence`.
* `SimpleGraph.TransitiveExpanderCutoffConjecture`,
  `SimpleGraph.TransitiveExpanderCutoffConjecture.exhibitsCutoff`,
  `ProbabilityTheory.not_exhibitsContChainCutoff_const_swapMatrixFinTwo`.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix Topology
open Filter Finset ProbabilityTheory

/-! ### 1. Symmetric support and minimum positive transition probability -/

namespace Matrix

section SymmetricSupportAndSparsity

variable {S : Type*}

/-- A real square matrix `K` has **symmetric support** if `0 < K x y → 0 < K y x` for all
`x, y : S`. -/
def HasSymmetricSupport (K : Matrix S S ℝ) : Prop :=
  ∀ x y : S, 0 < K x y → 0 < K y x

/-- Definitional unfolding of `Matrix.HasSymmetricSupport`. -/
lemma hasSymmetricSupport_def (K : Matrix S S ℝ) :
    K.HasSymmetricSupport = ∀ x y : S, 0 < K x y → 0 < K y x := rfl

/-- Characterization of `Matrix.HasSymmetricSupport`. -/
@[simp, grind =]
lemma hasSymmetricSupport_iff (K : Matrix S S ℝ) :
    K.HasSymmetricSupport ↔ ∀ x y : S, 0 < K x y → 0 < K y x := Iff.rfl

/-- Symmetry of positive entries under `HasSymmetricSupport`. -/
lemma HasSymmetricSupport.symm {K : Matrix S S ℝ} (hK : K.HasSymmetricSupport) {x y : S}
    (hxy : 0 < K x y) : 0 < K y x :=
  hK x y hxy

/-- Bidirectional positivity equivalence under `HasSymmetricSupport`. -/
lemma HasSymmetricSupport.pos_iff {K : Matrix S S ℝ} (hK : K.HasSymmetricSupport) (x y : S) :
    0 < K x y ↔ 0 < K y x :=
  ⟨hK x y, hK y x⟩

/-- Powers of a nonnegative matrix with symmetric support inherit symmetric support. -/
theorem HasSymmetricSupport.pow [Fintype S] [DecidableEq S] {K : Matrix S S ℝ}
    (hK_nn : ∀ x y, 0 ≤ K x y) (hK : K.HasSymmetricSupport) (n : ℕ) :
    (K ^ n).HasSymmetricSupport := by
  induction n with
  | zero =>
    intro x y hxy
    by_cases h : x = y
    · subst h; exact hxy
    · simp [h] at hxy
  | succ k ih =>
    intro x y hxy
    rw [pow_succ', Matrix.mul_apply] at hxy
    rw [pow_succ, Matrix.mul_apply]
    obtain ⟨z, _, hz⟩ := (Finset.sum_pos_iff_of_nonneg fun w _ ↦
      mul_nonneg (hK_nn x w) (pow_apply_nonneg hK_nn k w y)).mp hxy
    have h1 : 0 < K x z := by
      by_contra! hle
      simp [le_antisymm hle (hK_nn x z)] at hz
    have h2 : 0 < (K ^ k) z y := by
      by_contra! hle
      simp [le_antisymm hle (pow_apply_nonneg hK_nn k z y)] at hz
    exact Finset.sum_pos'
      (fun w _ ↦ mul_nonneg (pow_apply_nonneg hK_nn k y w) (hK_nn w x))
      ⟨z, Finset.mem_univ z, mul_pos (ih z y h2) (hK.symm h1)⟩

/-- Minimum positive entry $\delta(K) = \min\{K(x, y) : 0 < K(x, y)\}$ of a matrix on a finite
state space (defaulting to $0$ if `K` has no strictly positive entries). -/
noncomputable def minPosEntry [Fintype S] (K : Matrix S S ℝ) : ℝ := by
  classical
  exact if h : ∃ x y : S, 0 < K x y then
    (Finset.univ.filter fun p : S × S ↦ 0 < K p.1 p.2).inf'
      (by rcases h with ⟨x, y, hxy⟩; exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩)
      (fun p ↦ K p.1 p.2)
  else 0

/-- Definitional unfolding of `Matrix.minPosEntry`. -/
lemma minPosEntry_def [Fintype S] (K : Matrix S S ℝ)
    [Decidable (∃ x y : S, 0 < K x y)] [DecidablePred fun p : S × S ↦ 0 < K p.1 p.2] :
    K.minPosEntry = if h : ∃ x y : S, 0 < K x y then
      (Finset.univ.filter fun p : S × S ↦ 0 < K p.1 p.2).inf'
        (by
          rcases h with ⟨x, y, hxy⟩
          exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩)
        (fun p ↦ K p.1 p.2)
      else 0 := by
  classical
  unfold minPosEntry
  split_ifs with h
  · congr! 2
  · rfl

/-- `K.minPosEntry` is always nonnegative. -/
lemma minPosEntry_nonneg [Fintype S] (K : Matrix S S ℝ) : 0 ≤ K.minPosEntry := by
  classical
  rw [minPosEntry_def]
  split_ifs with h
  · exact (Finset.le_inf'_iff _ _).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2.le
  · exact le_rfl

/-- Every strictly positive entry `K x y > 0` satisfies `K.minPosEntry ≤ K x y`. -/
theorem minPosEntry_le_of_pos [Fintype S] {K : Matrix S S ℝ} {x y : S} (hxy : 0 < K x y) :
    K.minPosEntry ≤ K x y := by
  classical
  rw [minPosEntry_def]
  split_ifs with h
  · exact Finset.inf'_le (fun p : S × S ↦ K p.1 p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), hxy⟩)
  · exact absurd ⟨x, y, hxy⟩ h

/-- Whenever `K` has at least one positive entry, `0 < K.minPosEntry`. -/
theorem minPosEntry_pos_of_exists [Fintype S] {K : Matrix S S ℝ} (h : ∃ x y : S, 0 < K x y) :
    0 < K.minPosEntry := by
  classical
  rw [minPosEntry_def]
  split_ifs
  exact (Finset.lt_inf'_iff _).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2

/-- Attainment of `Matrix.minPosEntry` when a positive entry exists. -/
theorem exists_eq_minPosEntry_of_exists [Fintype S] {K : Matrix S S ℝ}
    (h : ∃ x y : S, 0 < K x y) :
    ∃ x y : S, 0 < K x y ∧ K x y = K.minPosEntry := by
  classical
  rw [minPosEntry_def]
  split_ifs
  have hne : (Finset.univ.filter fun p : S × S ↦ 0 < K p.1 p.2).Nonempty := by
    rcases h with ⟨x, y, hxy⟩; exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩
  obtain ⟨⟨x, y⟩, hmem, heq⟩ := Finset.exists_mem_eq_inf' hne (fun p : S × S ↦ K p.1 p.2)
  exact ⟨x, y, (Finset.mem_filter.mp hmem).2, heq.symm⟩

private lemma exists_pos_entry_of_isStochasticMatrix [Fintype S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (x : S) : ∃ y : S, 0 < K x y := by
  by_contra! hle
  have h0 : ∑ y : S, K x y ≤ 0 := Finset.sum_nonpos fun y _ ↦ hle y
  linarith [hK.row_sum x]

/-- For any row-stochastic matrix `K` on a nonempty finite set `S`, `0 < K.minPosEntry`. -/
theorem minPosEntry_pos_of_isStochasticMatrix [Fintype S] [Nonempty S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) : 0 < K.minPosEntry := by
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨y, hy⟩ := exists_pos_entry_of_isStochasticMatrix hK x
  exact minPosEntry_pos_of_exists ⟨x, y, hy⟩

/-- For any row-stochastic matrix `K`, `K.minPosEntry ≤ 1`. -/
theorem minPosEntry_le_one_of_isStochasticMatrix [Fintype S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) : K.minPosEntry ≤ 1 := by
  by_cases hE : IsEmpty S
  · have hno : ¬ ∃ x y : S, 0 < K x y := fun ⟨x, _⟩ ↦ isEmptyElim x
    classical
    rw [minPosEntry_def]
    split_ifs
    exact zero_le_one
  · have : Nonempty S := not_isEmpty_iff.mp hE
    obtain ⟨x⟩ := ‹Nonempty S›
    obtain ⟨y, hy⟩ := exists_pos_entry_of_isStochasticMatrix hK x
    have hle1 : K x y ≤ 1 :=
      (Finset.single_le_sum (fun z _ ↦ hK.nonneg x z) (Finset.mem_univ y)).trans_eq (hK.row_sum x)
    exact (minPosEntry_le_of_pos hy).trans hle1

/-- Every row of a row-stochastic matrix `K` on a nonempty finite space has at most
`1 / K.minPosEntry` positive entries. -/
theorem card_filter_pos_le_inv_minPosEntry [Fintype S] [Nonempty S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (x : S) [DecidablePred fun y : S ↦ 0 < K x y] :
    ((Finset.univ.filter fun y : S ↦ 0 < K x y).card : ℝ) ≤ (K.minPosEntry)⁻¹ := by
  have hδ := minPosEntry_pos_of_isStochasticMatrix hK
  have hsum : ∑ _y ∈ Finset.univ.filter (fun y : S ↦ 0 < K x y), K.minPosEntry ≤
      ∑ y ∈ Finset.univ.filter (fun y : S ↦ 0 < K x y), K x y :=
    Finset.sum_le_sum fun y hy ↦ minPosEntry_le_of_pos (Finset.mem_filter.mp hy).2
  have hle1 : ∑ y ∈ Finset.univ.filter (fun y : S ↦ 0 < K x y), K x y ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun y ↦ hK.nonneg x y).trans_eq (hK.row_sum x)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [← one_div, le_div_iff₀ hδ]
  exact hsum.trans hle1

end SymmetricSupportAndSparsity

end Matrix

/-! ### 2. Continuous-time matrix cutoff and mixing-time divergence -/

namespace ProbabilityTheory

section MatrixCutoff

/-- **Continuous-time Markov chain cutoff** (ratio of mixing times): a sequence of transition
matrices $(K_n)_{n \in \mathbb{N}}$ on finite state spaces $(S_n)_{n \in \mathbb{N}}$ exhibits
continuous-time cutoff if for all $\varepsilon, \varepsilon' \in (0, 1)$,
$t_{\mathrm{mix}}^{(n)}(\varepsilon') / t_{\mathrm{mix}}^{(n)}(\varepsilon) \to 1$ as
$n \to \infty$. -/
def ExhibitsContChainCutoff {S : ℕ → Type*} [∀ n, Fintype (S n)]
    (K : ∀ n, Matrix (S n) (S n) ℝ) : Prop := by
  classical
  exact ∀ ε ε' : ℝ, 0 < ε → ε < 1 → 0 < ε' → ε' < 1 →
    Tendsto (fun n ↦
      ((K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMixingTime (K n).stationaryDist ε') /
        ((K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMixingTime (K n).stationaryDist ε))
      atTop (𝓝 1)

/-- Characterization of `ExhibitsContChainCutoff` with explicit `[DecidableEq (S n)]` instances.
-/
@[grind =]
theorem exhibitsContChainCutoff_iff {S : ℕ → Type*} [∀ n, Fintype (S n)]
    [instDec : ∀ n, DecidableEq (S n)] (K : ∀ n, Matrix (S n) (S n) ℝ) :
    ExhibitsContChainCutoff K ↔
      ∀ ε ε' : ℝ, 0 < ε → ε < 1 → 0 < ε' → ε' < 1 →
        Tendsto (fun n ↦
          ((K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMixingTime (K n).stationaryDist ε') /
            ((K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMixingTime (K n).stationaryDist ε))
          atTop (𝓝 1) := by
  refine forall_congr' fun ε ↦ forall_congr' fun ε' ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  have hstep (n : ℕ) (r : ℝ) :
      (@Matrix.ctmcMixingTime (S n) _ (Classical.decEq _)
        (K n - @One.one _ (let _ := Classical.decEq (S n); inferInstance))
        (K n).stationaryDist r) =
      (K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMixingTime (K n).stationaryDist r := by
    let F : DecidableEq (S n) → ℝ := fun d ↦
      @Matrix.ctmcMixingTime (S n) _ d
        (K n - @One.one _ (let _ := d; inferInstance)) (K n).stationaryDist r
    exact congrArg F (funext₂ fun _ _ ↦ Subsingleton.elim _ _)
  have hfn : (fun n ↦
      (@Matrix.ctmcMixingTime (S n) _ (Classical.decEq _)
        (K n - @One.one _ (let _ := Classical.decEq (S n); inferInstance))
        (K n).stationaryDist ε') /
      (@Matrix.ctmcMixingTime (S n) _ (Classical.decEq _)
        (K n - @One.one _ (let _ := Classical.decEq (S n); inferInstance))
        (K n).stationaryDist ε)) =
      fun n ↦ ((K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMixingTime (K n).stationaryDist ε') /
        ((K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMixingTime (K n).stationaryDist ε) := by
    funext n
    rw [hstep n ε', hstep n ε]
  exact iff_of_eq (congrArg (fun f ↦ Tendsto f atTop (𝓝 1)) hfn)

/-- Definitional equality for `ProbabilityTheory.ExhibitsContChainCutoff`. -/
theorem exhibitsContChainCutoff_def {S : ℕ → Type*} [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] (K : ∀ n, Matrix (S n) (S n) ℝ) :
    ExhibitsContChainCutoff K =
      (∀ ε ε' : ℝ, 0 < ε → ε < 1 → 0 < ε' → ε' < 1 →
        Tendsto (fun n ↦
          ((K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMixingTime (K n).stationaryDist ε') /
            ((K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMixingTime (K n).stationaryDist ε))
          atTop (𝓝 1)) :=
  propext (exhibitsContChainCutoff_iff K)

private lemma stationaryDist_singleton_eq_one {T : Type*} [Fintype T]
    (hAll : ∀ a b : T, a = b) (K : Matrix T T ℝ) (x : T) : K.stationaryDist x = 1 := by
  classical
  rw [Matrix.stationaryDist_def]
  have hw (r : T) : Matrix.treeWeightSum K r = 1 := by
    have : Unique {f : T → T // Matrix.IsInArborescence r f} :=
      ⟨⟨⟨fun _ ↦ r, rfl, fun y ↦ ⟨0, hAll y r⟩⟩⟩,
        fun ⟨f, _⟩ ↦ Subtype.ext (funext fun y ↦ hAll (f y) r)⟩
    rw [Matrix.treeWeightSum_def, Fintype.sum_unique, Matrix.arborescenceWeight_def]
    have hemp : Finset.univ.erase r = ∅ := by ext y; simp [hAll y r]
    rw [hemp, Finset.prod_empty]
  have hsum1 : ∑ s : T, K.treeWeightSum s = K.treeWeightSum x := by
    rw [← Finset.add_sum_erase Finset.univ K.treeWeightSum (Finset.mem_univ x)]
    have h0 : Finset.univ.erase x = ∅ := by ext y; simp [hAll y x]
    rw [h0, Finset.sum_empty, add_zero]
  rw [hw x, hsum1, hw x, div_one]

private lemma ctmcMaxTvDist_zero_ge_half_of_two_le_card {T : Type*} [Fintype T] [DecidableEq T]
    (hcard : 2 ≤ Fintype.card T) {K : Matrix T T ℝ} {π : T → ℝ} (hπ : IsProbDist π) :
    1 / 2 ≤ (K - (1 : Matrix T T ℝ)).ctmcMaxTvDist π 0 := by
  have : Nontrivial T := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x₀, -, hx₀_min⟩ := Finset.exists_min_image Finset.univ π Finset.univ_nonempty
  obtain ⟨y₀, hy₀⟩ := exists_ne x₀
  have hx₀_half : π x₀ ≤ 1 / 2 := by
    have hsum_pair : π x₀ + π y₀ ≤ ∑ z : T, π z := by
      rw [← Finset.sum_pair hy₀.symm]
      exact Finset.sum_le_univ_sum_of_nonneg hπ.nonneg
    linarith [hx₀_min y₀ (Finset.mem_univ y₀), hπ.sum_eq_one]
  have hsingle : tvDistVec (Pi.single x₀ (1 : ℝ) ᵥ*
      NormedSpace.exp ((0 : ℝ) • (K - (1 : Matrix T T ℝ)))) π = 1 - π x₀ := by
    rw [zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one, tvDistVec_apply]
    have hsplit : ∑ y : T, |(Pi.single x₀ (1 : ℝ) : T → ℝ) y - π y| =
        |1 - π x₀| + ∑ y ∈ Finset.univ.erase x₀, |0 - π y| := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun y ↦ |(Pi.single x₀ (1 : ℝ) : T → ℝ) y - π y|) (Finset.mem_univ x₀)]
      simp only [Pi.single_eq_same]
      refine congrArg (|1 - π x₀| + ·) (Finset.sum_congr rfl fun y hy ↦ ?_)
      simp [Finset.ne_of_mem_erase hy]
    have hx₀_le1 : π x₀ ≤ 1 := hπ.le_one x₀
    have herase : ∑ y ∈ Finset.univ.erase x₀, |0 - π y| = 1 - π x₀ := by
      have h1 : ∀ y ∈ Finset.univ.erase x₀, |0 - π y| = π y := fun y _ ↦ by
        rw [zero_sub, abs_neg, abs_of_nonneg (hπ.nonneg y)]
      rw [Finset.sum_congr rfl h1]
      linarith [Finset.add_sum_erase Finset.univ π (Finset.mem_univ x₀), hπ.sum_eq_one]
    rw [hsplit, abs_of_nonneg (sub_nonneg.mpr hx₀_le1), herase]; ring
  have hle := Matrix.tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist
    (K - (1 : Matrix T T ℝ)) π 0 (isProbDist_pi_single x₀)
  linarith

/-- Any sequence of transition matrices exhibiting `ExhibitsContChainCutoff` has at least `2`
states eventually (with no stationarity or irreducibility assumptions required). -/
theorem ExhibitsContChainCutoff.eventually_two_le_card {S : ℕ → Type*} [∀ n, Fintype (S n)]
    {K : ∀ n, Matrix (S n) (S n) ℝ} (hcut : ExhibitsContChainCutoff K) :
    ∀ᶠ n in atTop, 2 ≤ Fintype.card (S n) := by
  classical
  have hratio := (exhibitsContChainCutoff_iff K).mp hcut (3 / 8) (1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hratio.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  have htmix_ne :
      (K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMixingTime (K n).stationaryDist (3 / 8) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hn
    exact lt_irrefl (0 : ℝ) hn
  by_contra! hlt
  have hAll : ∀ a b : S n, a = b := Fintype.card_le_one_iff.mp (Nat.lt_succ_iff.mp hlt)
  have hzero :
      (K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMixingTime (K n).stationaryDist (3 / 8) = 0 := by
    refine le_antisymm (Matrix.ctmcMixingTime_le_of_forall_le le_rfl fun ν hν ↦ ?_)
      (Matrix.ctmcMixingTime_nonneg _ _ _)
    rw [zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one, tvDistVec_apply]
    have hzero_sum : ∑ x : S n, |ν x - (K n).stationaryDist x| = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hsum_x : ∑ z : S n, ν z = ν x := by
        rw [← Finset.add_sum_erase Finset.univ ν (Finset.mem_univ x)]
        have h0 : Finset.univ.erase x = ∅ := by ext y; simp [hAll y x]
        rw [h0, Finset.sum_empty, add_zero]
      have hνx : ν x = 1 := hsum_x.symm.trans hν.sum_eq_one
      rw [hνx, stationaryDist_singleton_eq_one hAll, sub_self, abs_zero]
    rw [hzero_sum, mul_zero]; norm_num
  exact htmix_ne hzero

/-- Under cutoff for irreducible stochastic matrices, the $\varepsilon$-mixing time diverges to
$+\infty$ for every $\varepsilon \in (0, 1)$. -/
theorem ExhibitsContChainCutoff.tendsto_ctmcMixingTime_atTop {S : ℕ → Type*} [∀ n, Fintype (S n)]
    [∀ n, Nonempty (S n)] [∀ n, DecidableEq (S n)] {K : ∀ n, Matrix (S n) (S n) ℝ}
    (hK : ∀ n, IsStochasticMatrix (K n)) (hIrr : ∀ n, (K n).IsIrreducible)
    (hcut : ExhibitsContChainCutoff K) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ (K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMixingTime (K n).stationaryDist ε)
      atTop atTop := by
  have hcut' := (exhibitsContChainCutoff_iff K).mp hcut
  let t₁ : ℕ → ℝ := fun n ↦
    (K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMixingTime (K n).stationaryDist (3 / 8)
  let t₂ : ℕ → ℝ := fun n ↦
    (K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMixingTime (K n).stationaryDist (1 / 8)
  have h12 : Tendsto (fun n ↦ t₂ n / t₁ n) atTop (𝓝 1) :=
    hcut' (3 / 8) (1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_gap : ∀ᶠ n in atTop, 0 < t₁ n ∧ (1 / 4 : ℝ) / t₁ n ≤ t₂ n / t₁ n - 1 := by
    filter_upwards [hcut.eventually_two_le_card,
      h12.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hcard hn_pos
    have ht₁_pos : 0 < t₁ n := by
      refine lt_of_le_of_ne (Matrix.ctmcMixingTime_nonneg _ _ _) (Ne.symm fun h0 ↦ ?_)
      change 0 < t₂ n / t₁ n at hn_pos
      rw [h0, div_zero] at hn_pos
      exact lt_irrefl (0 : ℝ) hn_pos
    have h0 : 1 / 2 ≤ (K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMaxTvDist (K n).stationaryDist 0 :=
      ctmcMaxTvDist_zero_ge_half_of_two_le_card hcard (Matrix.isProbDist_stationaryDist (hIrr n))
    have hd1 := (hK n).ctmcMaxTvDist_ctmcMixingTime_eq_of_isIrreducible (hIrr n)
      (Matrix.isStationaryMeasure_stationaryDist (hK n))
      (Matrix.isProbDist_stationaryDist (hIrr n)) (by norm_num : (0 : ℝ) < 3 / 8) (by linarith)
    have hd2 := (hK n).ctmcMaxTvDist_ctmcMixingTime_eq_of_isIrreducible (hIrr n)
      (Matrix.isStationaryMeasure_stationaryDist (hK n))
      (Matrix.isProbDist_stationaryDist (hIrr n)) (by norm_num : (0 : ℝ) < 1 / 8) (by linarith)
    have ht₁₂ : t₁ n ≤ t₂ n := by
      refine ((hK n).ctmcMixingTime_le_iff_of_isIrreducible (hIrr n)
        (Matrix.isStationaryMeasure_stationaryDist (hK n))
        (Matrix.isProbDist_stationaryDist (hIrr n)) (by norm_num : (0 : ℝ) < 3 / 8)
        (Matrix.ctmcMixingTime_nonneg _ _ _)).mpr ?_
      change (K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMaxTvDist (K n).stationaryDist (t₂ n) ≤ 3 / 8
      linarith [hd2]
    have hlip := (hK n).abs_ctmcMaxTvDist_sub_le
      (Matrix.isStationaryMeasure_stationaryDist (hK n))
      (Matrix.ctmcMixingTime_nonneg (K n - (1 : Matrix (S n) (S n) ℝ)) (K n).stationaryDist (3 / 8))
      (Matrix.ctmcMixingTime_nonneg (K n - (1 : Matrix (S n) (S n) ℝ)) (K n).stationaryDist (1 / 8))
    change |(K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMaxTvDist (K n).stationaryDist (t₂ n) -
        (K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMaxTvDist (K n).stationaryDist (t₁ n)| ≤
      |t₂ n - t₁ n| at hlip
    rw [hd1, hd2, show |(1 / 8 : ℝ) - 3 / 8| = 1 / 4 by norm_num,
      abs_of_nonneg (sub_nonneg.mpr ht₁₂)] at hlip
    refine ⟨ht₁_pos, ?_⟩
    rw [div_le_iff₀ ht₁_pos, sub_mul, div_mul_cancel₀ _ ht₁_pos.ne', one_mul]
    exact hlip
  have ht₁_top : Tendsto t₁ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    set M : ℝ := max B 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hdiff_lim : Tendsto (fun n ↦ t₂ n / t₁ n - 1) atTop (𝓝 0) := by
      simpa [sub_self] using h12.sub_const 1
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (h_gap.and (hdiff_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (4 * M) by positivity))))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨⟨ht₁_pos, hle⟩, hlt⟩ := hN n hn
    have hinv : (1 / 4 : ℝ) / t₁ n < 1 / (4 * M) := hle.trans_lt hlt
    have hMn : M < t₁ n := by
      have hmul := (div_lt_div_iff₀ ht₁_pos (by positivity : (0 : ℝ) < 4 * M)).mp hinv
      linarith
    exact (le_max_left B 1).trans hMn.le
  have hε_lim : Tendsto (fun n ↦
      ((K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMixingTime (K n).stationaryDist ε) / t₁ n)
      atTop (𝓝 1) := hcut' (3 / 8) ε (by norm_num) (by norm_num) hε0 hε1
  have hmul : Tendsto (fun n ↦
      (((K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMixingTime (K n).stationaryDist ε) / t₁ n) * t₁ n)
      atTop atTop := Tendsto.pos_mul_atTop zero_lt_one hε_lim ht₁_top
  refine hmul.congr' ?_
  filter_upwards [ht₁_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  exact div_mul_cancel₀ _ hn.ne'

/-- Equivalence between `ExhibitsContChainCutoff K` and `HasContCutoff` of the worst-case TV
distance profiles at scale `tmix n (1 / 4)` for sequences of irreducible stochastic matrices. -/
theorem exhibitsContChainCutoff_iff_hasContCutoff {S : ℕ → Type*} [∀ n, Fintype (S n)]
    [∀ n, Nonempty (S n)] [∀ n, DecidableEq (S n)] {K : ∀ n, Matrix (S n) (S n) ℝ}
    (hK : ∀ n, IsStochasticMatrix (K n)) (hIrr : ∀ n, (K n).IsIrreducible) :
    ExhibitsContChainCutoff K ↔
      HasContCutoff
        (fun n t ↦ (K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMaxTvDist (K n).stationaryDist t)
        (fun n ↦ (K n - (1 : Matrix (S n) (S n) ℝ)).ctmcMixingTime
          (K n).stationaryDist (1 / 4)) := by
  let Q := fun n ↦ K n - (1 : Matrix (S n) (S n) ℝ)
  let π := fun n ↦ (K n).stationaryDist
  let d := fun n t ↦ (Q n).ctmcMaxTvDist (π n) t
  let tmix := fun n ε ↦ (Q n).ctmcMixingTime (π n) ε
  constructor
  · intro hcut
    refine hasContCutoff_of_window_ratio_tendsto_zero (t_mix := tmix)
      (fun n t ht ↦ ⟨Matrix.ctmcMaxTvDist_nonneg _ _ _, Matrix.ctmcMaxTvDist_le_one
        (hK n).isMarkovGenerator_sub_one (Matrix.isProbDist_stationaryDist (hIrr n)) ht⟩)
      (fun n ε ↦ Matrix.ctmcMixingTime_nonneg _ _ _)
      (fun n ε t hε₀ _ ht ↦ ((hK n).ctmcMixingTime_le_iff_of_isIrreducible (hIrr n)
        (Matrix.isStationaryMeasure_stationaryDist (hK n))
        (Matrix.isProbDist_stationaryDist (hIrr n)) hε₀ ht).symm)
      (hcut.tendsto_ctmcMixingTime_atTop hK hIrr (by norm_num) (by norm_num))
      fun ε hε₀ hε_le ↦ ?_
    have hcut' := (exhibitsContChainCutoff_iff K).mp hcut
    have h1 := hcut' (1 / 4) ε (by norm_num) (by norm_num) hε₀ (hε_le.trans_lt (by norm_num))
    have h2 := hcut' (1 / 4) (1 - ε) (by norm_num) (by norm_num) (by linarith) (by linarith)
    have hsub := h1.sub h2
    rw [sub_self] at hsub
    exact hsub.congr fun n ↦ by simpa [tmix, Q, π] using (sub_div _ _ _).symm
  · intro hc
    have hcut' : ∀ ε ε' : ℝ, 0 < ε → ε < 1 → 0 < ε' → ε' < 1 →
        Tendsto (fun n ↦ tmix n ε' / tmix n ε) atTop (𝓝 1) := by
      have ht_ratio : ∀ ε : ℝ, 0 < ε → ε < 1 →
          Tendsto (fun n ↦ tmix n ε / tmix n (1 / 4)) atTop (𝓝 1) := fun ε hε0 hε1 ↦ by
        refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
        set η : ℝ := min (δ / 2) (1 / 2)
        have hη0 : 0 < η := lt_min (half_pos hδ) (by norm_num)
        have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
        have hη_lt : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          ((hc.tendsto_atTop.eventually (eventually_gt_atTop (0 : ℝ))).and
            (((hc.tendsto_upper hη0).eventually (Iio_mem_nhds hε0)).and
              ((hc.tendsto_lower hη0 hη1).eventually (Ioi_mem_nhds hε1))))
        refine ⟨N, fun n hn ↦ ?_⟩
        obtain ⟨htn, hdn_up, hdn_lo⟩ := hN n hn
        have hup : tmix n ε / tmix n (1 / 4) ≤ 1 + η := (div_le_iff₀ htn).mpr
          (((hK n).ctmcMixingTime_le_iff_of_isIrreducible (hIrr n)
            (Matrix.isStationaryMeasure_stationaryDist (hK n))
            (Matrix.isProbDist_stationaryDist (hIrr n)) hε0
            (by positivity)).mpr hdn_up.le)
        have hlo : 1 - η < tmix n ε / tmix n (1 / 4) := by
          rw [lt_div_iff₀ htn]
          by_contra! hle
          have hle_d := ((hK n).ctmcMixingTime_le_iff_of_isIrreducible (hIrr n)
            (Matrix.isStationaryMeasure_stationaryDist (hK n))
            (Matrix.isProbDist_stationaryDist (hIrr n)) hε0
            (mul_nonneg (sub_nonneg.mpr hη1.le) htn.le)).mp hle
          linarith
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      intro ε ε' hε0 hε1 hε'0 hε'1
      have hdiv := (ht_ratio ε' hε'0 hε'1).div (ht_ratio ε hε0 hε1) one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [(hc.tendsto_atTop.eventually (eventually_gt_atTop (0 : ℝ)))] with n htn
      have htn' : tmix n (1 / 4) ≠ 0 := htn.ne'
      simp only [Pi.div_apply]
      rw [div_div_div_cancel_right₀ htn']
    exact (exhibitsContChainCutoff_iff K).mpr hcut'

end MatrixCutoff

end ProbabilityTheory

/-! ### 3. Simple-graph random walks, expander sequences, and the Levin–Peres conjecture -/

namespace SimpleGraph

private lemma degree_congr_fintype {V : Type*} {G : SimpleGraph V} (v : V)
    (h₁ h₂ : Fintype (G.neighborSet v)) :
    @degree V G v h₁ = @degree V G v h₂ := by
  have h : h₁ = h₂ := Subsingleton.elim _ _
  subst h; rfl

section RandomWalkMatrix

variable {V : Type*}

/-- **Simple random walk transition matrix** $K_G$ on a finite simple graph $G$:
$K_G(x, y) = \deg_G(x)^{-1}$ if $\{x, y\} \in E(G)$ and $0$ otherwise when $\deg_G(x) > 0$,
and $\mathbf{1}_{x = y}$ at isolated vertices. -/
noncomputable def randomWalkMatrix [Fintype V] (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun x y ↦
    if G.degree x = 0 then (if x = y then 1 else 0)
    else if G.Adj x y then (G.degree x : ℝ)⁻¹ else 0

private lemma randomWalkMatrix_entry_congr {V : Type*} (G : SimpleGraph V) (x y : V)
    (d₁ d₂ : Decidable (x = y)) (r₁ r₂ : Decidable (G.Adj x y))
    (h₁ h₂ : Fintype (G.neighborSet x)) :
    (if @degree V G x h₁ = 0 then (@ite _ (x = y) d₁ (1 : ℝ) 0)
      else @ite _ (G.Adj x y) r₁ ((@degree V G x h₁ : ℝ)⁻¹) 0) =
    (if @degree V G x h₂ = 0 then (@ite _ (x = y) d₂ (1 : ℝ) 0)
      else @ite _ (G.Adj x y) r₂ ((@degree V G x h₂ : ℝ)⁻¹) 0) := by
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  have hr : r₁ = r₂ := Subsingleton.elim _ _
  have hh : h₁ = h₂ := Subsingleton.elim _ _
  subst hd hr hh; rfl

/-- Definitional unfolding of `SimpleGraph.randomWalkMatrix`. -/
lemma randomWalkMatrix_def [Fintype V] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] [G.LocallyFinite] :
    G.randomWalkMatrix = Matrix.of fun x y ↦
      if G.degree x = 0 then (if x = y then 1 else 0)
      else if G.Adj x y then (G.degree x : ℝ)⁻¹ else 0 := by
  ext x y
  simp only [randomWalkMatrix, Matrix.of_apply]
  exact randomWalkMatrix_entry_congr G x y _ _ _ _ _ _

/-- Entrywise evaluation of `G.randomWalkMatrix` when `0 < G.degree x`. -/
@[simp, grind =]
lemma randomWalkMatrix_apply_of_degree_pos [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [G.LocallyFinite] {x : V} (hx : 0 < G.degree x) (y : V) :
    G.randomWalkMatrix x y = if G.Adj x y then (G.degree x : ℝ)⁻¹ else 0 := by
  classical
  rw [randomWalkMatrix_def, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne']

/-- For any finite simple graph `G`, `G.randomWalkMatrix` is row-stochastic. -/
theorem isStochasticMatrix_randomWalkMatrix [Fintype V] (G : SimpleGraph V) :
    IsStochasticMatrix G.randomWalkMatrix := by
  classical
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [randomWalkMatrix_def, Matrix.of_apply]
    split_ifs with h0 hadj
    · exact zero_le_one
    · exact le_rfl
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  · rw [randomWalkMatrix_def]
    simp only [Matrix.of_apply]
    by_cases h0 : G.degree x = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [← Finset.sum_filter]
      have hset : Finset.univ.filter (fun y : V ↦ G.Adj x y) = G.neighborFinset x := by
        ext y; simp [mem_neighborFinset]
      rw [hset, Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h0)]

/-- For any finite simple graph `G`, `G.randomWalkMatrix` has symmetric support. -/
theorem hasSymmetricSupport_randomWalkMatrix [Fintype V] (G : SimpleGraph V) :
    G.randomWalkMatrix.HasSymmetricSupport := by
  classical
  intro x y hxy
  rw [randomWalkMatrix_def, Matrix.of_apply] at hxy ⊢
  by_cases h0x : G.degree x = 0
  · simp only [h0x, ↓reduceIte] at hxy
    split_ifs at hxy with heq
    · subst heq; simp [h0x]
    · exact absurd hxy (lt_irrefl 0)
  · simp only [h0x, ↓reduceIte] at hxy
    have hadj : G.Adj x y := by
      by_contra hno
      simp [hno] at hxy
    have hdy_pos : 0 < G.degree y := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset G y x).mpr hadj.symm⟩
    simp only [hdy_pos.ne', ↓reduceIte, hadj.symm, ↓reduceIte]
    exact inv_pos.mpr (Nat.cast_pos.mpr hdy_pos)

/-- Every vertex in a connected finite simple graph with `2 ≤ |V|` has positive degree. -/
lemma degree_pos_of_connected [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (x : V) : 0 < G.degree x := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y, hyx⟩ := exists_ne x
  obtain ⟨w⟩ := hG.preconnected x y
  cases w with
  | nil => exact absurd rfl hyx
  | cons hadj _ =>
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset G x _).mpr hadj⟩

/-- On a connected finite simple graph `G`, `G.randomWalkMatrix` is irreducible. -/
theorem isIrreducible_randomWalkMatrix_of_connected [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.randomWalkMatrix.IsIrreducible := by
  classical
  have hst := isStochasticMatrix_randomWalkMatrix G
  rw [Matrix.isIrreducible_iff_exists_pow_pos hst.nonneg]
  intro x y
  by_cases hcard : Fintype.card V = 1
  · have hAll : ∀ a b : V, a = b := Fintype.card_le_one_iff.mp hcard.le
    obtain rfl : x = y := hAll x y
    have hdeg0 : G.degree x = 0 := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun z hz ↦ ?_)
      exact G.ne_of_adj ((mem_neighborFinset G x z).mp hz) (hAll x z)
    refine ⟨1, Nat.one_pos, ?_⟩
    rw [pow_one, randomWalkMatrix_def, Matrix.of_apply, ite_eq_left hdeg0, ite_eq_left rfl]
    exact zero_lt_one
  · have h2 : 2 ≤ Fintype.card V := by
      have := Fintype.card_pos (α := V); omega
    obtain ⟨w⟩ := hG.preconnected x y
    rcases Nat.eq_zero_or_pos w.length with hlen0 | hlen_pos
    · have rfl_xy : x = y := by
        cases w with
        | nil => rfl
        | cons _ _ => simp at hlen0
      subst rfl_xy
      obtain ⟨z, hz⟩ : ∃ z, G.Adj x z := by
        have hd := degree_pos_of_connected hG h2 x
        rw [← card_neighborFinset_eq_degree] at hd
        obtain ⟨z, hzm⟩ := Finset.card_pos.mp hd
        exact ⟨z, (mem_neighborFinset G x z).mp hzm⟩
      refine ⟨2, by decide, ?_⟩
      rw [pow_two, Matrix.mul_apply]
      have hdx := degree_pos_of_connected hG h2 x
      have hdz := degree_pos_of_connected hG h2 z
      have hx_z : 0 < G.randomWalkMatrix x z := by
        rw [randomWalkMatrix_apply_of_degree_pos G hdx, ite_eq_left hz]
        exact inv_pos.mpr (Nat.cast_pos.mpr hdx)
      have hz_x : 0 < G.randomWalkMatrix z x := by
        rw [randomWalkMatrix_apply_of_degree_pos G hdz, ite_eq_left hz.symm]
        exact inv_pos.mpr (Nat.cast_pos.mpr hdz)
      exact Finset.sum_pos' (fun u _ ↦ mul_nonneg (hst.nonneg x u) (hst.nonneg u x))
        ⟨z, Finset.mem_univ z, mul_pos hx_z hz_x⟩
    · refine ⟨w.length, hlen_pos, ?_⟩
      clear hlen_pos
      induction w with
      | nil => simp at *
      | @cons u v y hadj w' ih =>
        rw [Walk.length_cons, pow_succ', Matrix.mul_apply]
        have hdu := degree_pos_of_connected hG h2 u
        have huv : 0 < G.randomWalkMatrix u v := by
          rw [randomWalkMatrix_apply_of_degree_pos G hdu, ite_eq_left hadj]
          exact inv_pos.mpr (Nat.cast_pos.mpr hdu)
        cases w' with
        | nil =>
          simp only [Walk.length_nil, pow_zero]
          exact Finset.sum_pos'
            (fun z _ ↦ mul_nonneg (hst.nonneg u z)
              (by rw [Matrix.one_apply]; split_ifs <;> norm_num))
            ⟨v, Finset.mem_univ v, by simpa using huv⟩
        | cons hadj' w'' =>
          exact Finset.sum_pos'
            (fun z _ ↦ mul_nonneg (hst.nonneg u z) ((hst.pow _).nonneg z _))
            ⟨v, Finset.mem_univ v, mul_pos huv ih⟩

/-- For a connected finite simple graph `G` with `2 ≤ |V|`, the unique stationary distribution of
`G.randomWalkMatrix` is proportional to vertex degrees: `π(x) = deg(x) / (2 * |E|)`. -/
theorem stationaryDist_randomWalkMatrix_of_connected [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (x : V) :
    G.randomWalkMatrix.stationaryDist x = (G.degree x : ℝ) / (∑ y : V, (G.degree y : ℝ)) := by
  classical
  have : Nonempty V := hG.nonempty
  set Z : ℝ := ∑ y : V, (G.degree y : ℝ)
  have hZ_pos : 0 < Z := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Finset.sum_pos' (fun y _ ↦ Nat.cast_nonneg _)
      ⟨v₀, Finset.mem_univ v₀, Nat.cast_pos.mpr (degree_pos_of_connected hG hcard v₀)⟩
  let π : V → ℝ := fun y ↦ (G.degree y : ℝ) / Z
  have hprob : IsProbDist π := by
    refine ⟨fun y ↦ div_nonneg (Nat.cast_nonneg _) hZ_pos.le, ?_⟩
    simp_rw [π, ← Finset.sum_div]
    exact div_self hZ_pos.ne'
  have hstat : IsStationaryMeasure G.randomWalkMatrix π := by
    rw [isStationaryMeasure_iff]
    ext y
    simp only [Matrix.vecMul, dotProduct, π]
    have hterm : ∀ z : V, (G.degree z : ℝ) / Z * G.randomWalkMatrix z y =
        if G.Adj z y then 1 / Z else 0 := fun z ↦ by
      have hdz := degree_pos_of_connected hG hcard z
      rw [randomWalkMatrix_apply_of_degree_pos G hdz]
      split_ifs with hadj
      · field_simp [(Nat.cast_pos.mpr hdz).ne', hZ_pos.ne']
      · simp
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hfilter : Finset.univ.filter (fun z : V ↦ G.Adj z y) = G.neighborFinset y := by
      ext z; simp [mem_neighborFinset, G.adj_comm]
    rw [hfilter, Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one_div]
  have heq := Matrix.eq_stationaryDist_of_isStationaryMeasure
    (isStochasticMatrix_randomWalkMatrix G) (isIrreducible_randomWalkMatrix_of_connected hG)
    hstat hprob
  have hx := congrFun heq x
  simpa [π, Z] using hx.symm

/-- For a connected `d`-regular finite simple graph with `1 ≤ d`, `G.randomWalkMatrix` has
uniform stationary distribution `π(x) = |V|⁻¹`. -/
theorem stationaryDist_randomWalkMatrix_of_isRegularOfDegree [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected) {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) (x : V) :
    G.randomWalkMatrix.stationaryDist x = (Fintype.card V : ℝ)⁻¹ := by
  classical
  have h2 : 2 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hpos : 0 < G.degree v₀ := by rw [hreg.degree_eq v₀]; exact hd
    rw [← card_neighborFinset_eq_degree] at hpos
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos
    have hne : v₀ ≠ w₀ := G.ne_of_adj ((mem_neighborFinset G v₀ w₀).mp hw₀)
    exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨v₀, w₀, hne⟩⟩
  rw [stationaryDist_randomWalkMatrix_of_connected hG h2 x]
  have hsum : ∑ y : V, (G.degree y : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
    simp_rw [hreg.degree_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hreg.degree_eq x, hsum]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hV0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hd0, hV0]

/-- If `G` is connected on `≥ 2` vertices and `∀ v, G.degree v ≤ Δ`, then
`(Δ : ℝ)⁻¹ ≤ G.randomWalkMatrix.minPosEntry`. -/
theorem inv_le_minPosEntry_randomWalkMatrix [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) {Δ : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ Δ) :
    (Δ : ℝ)⁻¹ ≤ G.randomWalkMatrix.minPosEntry := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨x, y, hxy_pos, hxy_eq⟩ :=
    Matrix.exists_eq_minPosEntry_of_exists (K := G.randomWalkMatrix) (by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hdv := degree_pos_of_connected hG hcard v₀
      rw [← card_neighborFinset_eq_degree] at hdv
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hdv
      refine ⟨v₀, w₀, ?_⟩
      rw [randomWalkMatrix_apply_of_degree_pos G (degree_pos_of_connected hG hcard v₀),
        ite_eq_left ((mem_neighborFinset G v₀ w₀).mp hw₀)]
      exact inv_pos.mpr (Nat.cast_pos.mpr (degree_pos_of_connected hG hcard v₀)))
  rw [← hxy_eq]
  rw [randomWalkMatrix_apply_of_degree_pos G (degree_pos_of_connected hG hcard x)] at hxy_pos ⊢
  split_ifs at hxy_pos ⊢ with hadj
  · have hdx : 0 < (G.degree x : ℝ) := Nat.cast_pos.mpr (degree_pos_of_connected hG hcard x)
    exact inv_anti₀ hdx (Nat.cast_le.mpr (hdeg x))
  · exact absurd hxy_pos (lt_irrefl 0)

/-- If `G` is connected on `≥ 2` vertices, every vertex degree satisfies
`(G.degree v : ℝ) ≤ G.randomWalkMatrix.minPosEntry⁻¹`. -/
theorem degree_le_inv_minPosEntry_randomWalkMatrix [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    (G.degree v : ℝ) ≤ (G.randomWalkMatrix.minPosEntry)⁻¹ := by
  classical
  have : Nonempty V := hG.nonempty
  have hdv := degree_pos_of_connected hG hcard v
  have hdv' : 0 < G.degree v := hdv
  rw [← card_neighborFinset_eq_degree] at hdv'
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hdv'
  have hadj := (mem_neighborFinset G v w).mp hw
  have hpos : 0 < G.randomWalkMatrix v w := by
    rw [randomWalkMatrix_apply_of_degree_pos G hdv, ite_eq_left hadj]
    exact inv_pos.mpr (Nat.cast_pos.mpr hdv)
  have hmin := Matrix.minPosEntry_le_of_pos hpos
  rw [randomWalkMatrix_apply_of_degree_pos G hdv, ite_eq_left hadj] at hmin
  have hδ := Matrix.minPosEntry_pos_of_isStochasticMatrix (isStochasticMatrix_randomWalkMatrix G)
  rw [← one_div, le_div_iff₀ (Nat.cast_pos.mpr hdv)] at hmin
  rw [← one_div, le_div_iff₀ hδ]
  linarith

section IsoInvariance

variable {W : Type*}

private lemma randomWalkMatrix_map_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (x y : V) :
    H.randomWalkMatrix (e x) (e y) = G.randomWalkMatrix x y := by
  classical
  rw [randomWalkMatrix_def, randomWalkMatrix_def, Matrix.of_apply, Matrix.of_apply,
    e.degree_eq x, e.map_rel_iff]
  by_cases h0 : G.degree x = 0
  · simp only [h0, ↓reduceIte, e.injective.eq_iff]
  · simp only [h0, ↓reduceIte]

private lemma randomWalkMatrix_pow_map_iso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) (x y : V) :
    (H.randomWalkMatrix ^ k) (e x) (e y) = (G.randomWalkMatrix ^ k) x y := by
  induction k generalizing x y with
  | zero =>
    by_cases h : x = y <;> simp [h, e.injective.eq_iff]
  | succ m ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp e.toEquiv (fun w ↦ H.randomWalkMatrix (e x) w *
      (H.randomWalkMatrix ^ m) w (e y))]
    exact Finset.sum_congr rfl fun z _ ↦ by
      change H.randomWalkMatrix (e x) (e z) * (H.randomWalkMatrix ^ m) (e z) (e y) = _
      rw [randomWalkMatrix_map_iso e x z, ih z y]

private lemma stationaryDist_iso_of_connected [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (hG : G.Connected) (x : V) :
    H.randomWalkMatrix.stationaryDist (e x) = G.randomWalkMatrix.stationaryDist x := by
  classical
  have : Nonempty V := hG.nonempty
  have hH : H.Connected :=
    { preconnected := fun u v ↦ by simpa using (hG.preconnected (e.symm u) (e.symm v)).map e.toHom
      nonempty := ⟨e hG.nonempty.some⟩ }
  have : Nonempty W := hH.nonempty
  let πG := G.randomWalkMatrix.stationaryDist
  let πH' : W → ℝ := fun w ↦ πG (e.symm w)
  have hprobG := Matrix.isProbDist_stationaryDist (isIrreducible_randomWalkMatrix_of_connected hG)
  have hstatG := Matrix.isStationaryMeasure_stationaryDist (isStochasticMatrix_randomWalkMatrix G)
  have hprobH' : IsProbDist πH' := by
    refine ⟨fun w ↦ hprobG.nonneg (e.symm w), ?_⟩
    exact (Equiv.sum_comp e.symm.toEquiv πG).trans hprobG.sum_eq_one
  have hstatH' : IsStationaryMeasure H.randomWalkMatrix πH' := by
    rw [isStationaryMeasure_iff]
    ext w
    rw [Matrix.vecMul, dotProduct]
    have hcomp : ∑ u : W, πH' u * H.randomWalkMatrix u w =
        ∑ v : V, πG v * G.randomWalkMatrix v (e.symm w) := by
      rw [← Equiv.sum_comp e.toEquiv (fun u ↦ πH' u * H.randomWalkMatrix u w)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      change πH' (e v) * H.randomWalkMatrix (e v) w = _
      simp only [πH', e.symm_apply_apply]
      rw [show w = e (e.symm w) from (e.apply_symm_apply w).symm,
        randomWalkMatrix_map_iso e v (e.symm w)]
      simp only [e.symm_apply_apply]
    rw [hcomp]
    exact congrFun ((isStationaryMeasure_iff _ _).mp hstatG) (e.symm w)
  have heq := Matrix.eq_stationaryDist_of_isStationaryMeasure
    (isStochasticMatrix_randomWalkMatrix H) (isIrreducible_randomWalkMatrix_of_connected hH)
    hstatH' hprobH'
  have hres := congrFun heq (e x)
  simpa [πH', πG] using hres.symm

/-- Graph isomorphisms preserve `G.randomWalkMatrix.poincareConst` for connected graphs. -/
theorem Iso.poincareConst_randomWalkMatrix_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (hG : G.Connected) :
    H.randomWalkMatrix.poincareConst = G.randomWalkMatrix.poincareConst := by
  classical
  let πG := G.randomWalkMatrix.stationaryDist
  let πH := H.randomWalkMatrix.stationaryDist
  have hπ : ∀ x : V, πH (e x) = πG x := fun x ↦ stationaryDist_iso_of_connected e hG x
  have hvar (f : W → ℝ) :
      Matrix.matrixVar H.randomWalkMatrix f =
        Matrix.matrixVar G.randomWalkMatrix (f ∘ e) := by
    simp only [Matrix.matrixVar_def]
    rw [← Equiv.sum_comp e.toEquiv]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmean : ∑ y : W, πH y * f y = ∑ y : V, πG y * (f ∘ e) y := by
      rw [← Equiv.sum_comp e.toEquiv]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      change πH (e y) * f (e y) = πG y * f (e y)
      rw [hπ y]
    change πH (e x) * (f (e x) - ∑ y : W, πH y * f y) ^ 2 =
      πG x * (f (e x) - ∑ y : V, πG y * (f ∘ e) y) ^ 2
    rw [hπ x, hmean]
  have heng (f : W → ℝ) :
      Matrix.matrixDirichlet H.randomWalkMatrix f =
        Matrix.matrixDirichlet G.randomWalkMatrix (f ∘ e) := by
    simp only [Matrix.matrixDirichlet_def]
    congr 1
    rw [← Equiv.sum_comp e.toEquiv]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Equiv.sum_comp e.toEquiv]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change πH (e x) * H.randomWalkMatrix (e x) (e y) * (f (e x) - f (e y)) ^ 2 =
      πG x * G.randomWalkMatrix x y * ((f ∘ e) x - (f ∘ e) y) ^ 2
    rw [hπ x, randomWalkMatrix_map_iso e x y]; rfl
  simp only [Matrix.poincareConst_def]
  have hex : (∃ f : W → ℝ, 0 < Matrix.matrixVar H.randomWalkMatrix f) ↔
      (∃ g : V → ℝ, 0 < Matrix.matrixVar G.randomWalkMatrix g) :=
    ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ e, hvar f ▸ hf⟩, fun ⟨g, hg⟩ ↦ ⟨g ∘ e.symm, by
      rw [hvar, show (g ∘ e.symm) ∘ e = g from by ext x; simp]; exact hg⟩⟩
  by_cases h1 : ∃ f : W → ℝ, 0 < Matrix.matrixVar H.randomWalkMatrix f <;>
    by_cases h2 : ∃ g : V → ℝ, 0 < Matrix.matrixVar G.randomWalkMatrix g
  · rw [ite_eq_left h1, ite_eq_left h2]
    congr 1; ext r
    refine ⟨fun ⟨f, hf, hr⟩ ↦ ⟨f ∘ e, ?_, ?_⟩, fun ⟨g, hg, hr⟩ ↦ ⟨g ∘ e.symm, ?_, ?_⟩⟩
    · change 0 < Matrix.matrixVar G.randomWalkMatrix (f ∘ e)
      rw [← hvar f]; exact hf
    · change Matrix.matrixDirichlet G.randomWalkMatrix (f ∘ e) /
          Matrix.matrixVar G.randomWalkMatrix (f ∘ e) = r
      rw [← heng f, ← hvar f]; exact hr
    · change 0 < Matrix.matrixVar H.randomWalkMatrix (g ∘ e.symm)
      rw [hvar, show (g ∘ e.symm) ∘ e = g from by ext x; simp]; exact hg
    · change Matrix.matrixDirichlet H.randomWalkMatrix (g ∘ e.symm) /
          Matrix.matrixVar H.randomWalkMatrix (g ∘ e.symm) = r
      rw [heng, hvar, show (g ∘ e.symm) ∘ e = g from by ext x; simp]; exact hr
  · exact absurd (hex.mp h1) h2
  · exact absurd (hex.mpr h2) h1
  · rw [ite_eq_right h1, ite_eq_right h2]

/-- Graph isomorphisms preserve `ctmcMaxTvDist` of `G.randomWalkMatrix`. -/
theorem Iso.ctmcMaxTvDist_randomWalkMatrix_eq [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : G.Connected)
    (t : ℝ) :
    (H.randomWalkMatrix - 1).ctmcMaxTvDist H.randomWalkMatrix.stationaryDist t =
      (G.randomWalkMatrix - 1).ctmcMaxTvDist G.randomWalkMatrix.stationaryDist t := by
  have : Nonempty V := hG.nonempty
  have : Nonempty W := ⟨e hG.nonempty.some⟩
  have hexp (x y : V) :
      NormedSpace.exp (t • (H.randomWalkMatrix - 1)) (e x) (e y) =
        NormedSpace.exp (t • (G.randomWalkMatrix - 1)) x y := by
    have hH := H.randomWalkMatrix.hasSum_exp_smul_sub_one_apply t (e x) (e y)
    have hG_s := G.randomWalkMatrix.hasSum_exp_smul_sub_one_apply t x y
    refine hH.unique (hG_s.congr_fun fun k ↦ ?_)
    rw [randomWalkMatrix_pow_map_iso e k x y]
  rw [Matrix.ctmcMaxTvDist_eq_sup', Matrix.ctmcMaxTvDist_eq_sup']
  refine le_antisymm (Finset.sup'_le _ _ fun w _ ↦ ?_) (Finset.sup'_le _ _ fun v _ ↦ ?_)
  · set v := e.symm w
    have htv : tvDistVec (NormedSpace.exp (t • (H.randomWalkMatrix - 1)) w)
          H.randomWalkMatrix.stationaryDist =
        tvDistVec (NormedSpace.exp (t • (G.randomWalkMatrix - 1)) v)
          G.randomWalkMatrix.stationaryDist := by
      rw [tvDistVec_apply, tvDistVec_apply, ← Equiv.sum_comp e.toEquiv]
      refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
      change |NormedSpace.exp (t • (H.randomWalkMatrix - 1)) w (e y) -
          H.randomWalkMatrix.stationaryDist (e y)| = _
      rw [show w = e v from (e.apply_symm_apply w).symm, hexp v y,
        stationaryDist_iso_of_connected e hG y]
    rw [htv]
    exact Finset.le_sup' (f := fun x : V ↦
      tvDistVec (NormedSpace.exp (t • (G.randomWalkMatrix - 1)) x)
        G.randomWalkMatrix.stationaryDist) (Finset.mem_univ v)
  · have htv : tvDistVec (NormedSpace.exp (t • (G.randomWalkMatrix - 1)) v)
          G.randomWalkMatrix.stationaryDist =
        tvDistVec (NormedSpace.exp (t • (H.randomWalkMatrix - 1)) (e v))
          H.randomWalkMatrix.stationaryDist := by
      rw [tvDistVec_apply, tvDistVec_apply, ← Equiv.sum_comp e.toEquiv]
      refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
      change _ = |NormedSpace.exp (t • (H.randomWalkMatrix - 1)) (e v) (e y) -
          H.randomWalkMatrix.stationaryDist (e y)|
      rw [hexp v y, stationaryDist_iso_of_connected e hG y]
    rw [htv]
    exact Finset.le_sup' (f := fun w : W ↦
      tvDistVec (NormedSpace.exp (t • (H.randomWalkMatrix - 1)) w)
        H.randomWalkMatrix.stationaryDist) (Finset.mem_univ (e v))

/-- Graph isomorphisms preserve `ctmcMixingTime` of `G.randomWalkMatrix`. -/
theorem Iso.ctmcMixingTime_randomWalkMatrix_eq [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : G.Connected)
    (ε : ℝ) :
    (H.randomWalkMatrix - 1).ctmcMixingTime H.randomWalkMatrix.stationaryDist ε =
      (G.randomWalkMatrix - 1).ctmcMixingTime G.randomWalkMatrix.stationaryDist ε := by
  have : Nonempty V := hG.nonempty
  have : Nonempty W := ⟨e hG.nonempty.some⟩
  simp only [Matrix.ctmcMixingTime_def]
  congr 1; ext t
  refine and_congr_right fun _ ↦ ?_
  rw [← Matrix.ctmcMaxTvDist_le_iff, ← Matrix.ctmcMaxTvDist_le_iff,
    Iso.ctmcMaxTvDist_randomWalkMatrix_eq e hG t]

end IsoInvariance

end RandomWalkMatrix

/-! ### 4. Expander sequences, spectral expanders, and TransitiveExpanderCutoffConjecture -/

section ExpanderSequences

/-- A sequence of finite simple graphs $(G_n)_{n \in \mathbb{N}}$ on vertex types $(V_n)$ is an
**expander sequence** if each $G_n$ is connected with $|V_n| \ge 2$, $|V_n| \to \infty$, the
maximum vertex degrees are uniformly bounded ($\exists \Delta, \forall n\, v, \deg_{G_n}(v) \le
\Delta$), and the random-walk Poincaré constants are bounded below by a positive constant
$\gamma_0 > 0$. -/
def IsExpanderSequence {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) : Prop :=
  (∀ n, (G n).Connected) ∧
    (∀ n, 2 ≤ Fintype.card (V n)) ∧
    Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop ∧
    (∃ Δ : ℕ, ∀ n (v : V n), by classical exact (G n).degree v ≤ Δ) ∧
    (∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ n, γ₀ ≤ (G n).randomWalkMatrix.poincareConst)

/-- Characterization of `SimpleGraph.IsExpanderSequence` with explicit `[LocallyFinite]` instances.
-/
@[grind =]
theorem isExpanderSequence_iff {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, (G n).LocallyFinite] :
    IsExpanderSequence G ↔
      (∀ n, (G n).Connected) ∧
        (∀ n, 2 ≤ Fintype.card (V n)) ∧
        Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop ∧
        (∃ Δ : ℕ, ∀ n (v : V n), (G n).degree v ≤ Δ) ∧
        (∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ n, γ₀ ≤ (G n).randomWalkMatrix.poincareConst) := by
  classical
  simp only [IsExpanderSequence]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (exists_congr fun _ ↦ forall₂_congr fun n v ↦ ?_) Iff.rfl
  rw [degree_congr_fintype v _ _]

/-- Definitional equality for `SimpleGraph.IsExpanderSequence`. -/
lemma isExpanderSequence_def {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, (G n).LocallyFinite] :
    IsExpanderSequence G =
      ((∀ n, (G n).Connected) ∧
        (∀ n, 2 ≤ Fintype.card (V n)) ∧
        Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop ∧
        (∃ Δ : ℕ, ∀ n (v : V n), (G n).degree v ≤ Δ) ∧
        (∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ n, γ₀ ≤ (G n).randomWalkMatrix.poincareConst)) :=
  propext (isExpanderSequence_iff G)

/-- An expander sequence equivalently satisfies uniform Cheeger conductance expansion
`∃ Φ₀ > 0, ∀ n, Φ₀ ≤ (G n).randomWalkMatrix.isoperimetricConst`. -/
theorem isExpanderSequence_iff_cheeger {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, (G n).LocallyFinite] :
    IsExpanderSequence G ↔
      (∀ n, (G n).Connected) ∧
        (∀ n, 2 ≤ Fintype.card (V n)) ∧
        Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop ∧
        (∃ Δ : ℕ, ∀ n (v : V n), (G n).degree v ≤ Δ) ∧
        (∃ Φ₀ : ℝ, 0 < Φ₀ ∧ ∀ n, Φ₀ ≤ (G n).randomWalkMatrix.isoperimetricConst) := by
  rw [isExpanderSequence_iff]
  refine and_congr_right fun hconn ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun ⟨γ₀, hγ₀, hγ⟩ ↦ ?_, fun ⟨Φ₀, hΦ₀, hΦ⟩ ↦ ?_⟩
  · refine ⟨γ₀ / 2, half_pos hγ₀, fun n ↦ ?_⟩
    have : Nonempty (V n) := (hconn n).nonempty
    have hc := Matrix.cheeger_inequality_of_isIrreducible
      (isStochasticMatrix_randomWalkMatrix (G n))
      (isIrreducible_randomWalkMatrix_of_connected (hconn n))
    linarith [hγ n, hc.2]
  · refine ⟨Φ₀ ^ 2 / 2, by positivity, fun n ↦ ?_⟩
    have : Nonempty (V n) := (hconn n).nonempty
    have hc := Matrix.cheeger_inequality_of_isIrreducible
      (isStochasticMatrix_randomWalkMatrix (G n))
      (isIrreducible_randomWalkMatrix_of_connected (hconn n))
    have hsq : Φ₀ ^ 2 ≤ (G n).randomWalkMatrix.isoperimetricConst ^ 2 :=
      pow_le_pow_left₀ hΦ₀.le (hΦ n) 2
    linarith [hc.1]

/-- An expander sequence is equivalently a sequence of connected finite simple graphs on `≥ 2`
vertices with `|V_n| → ∞` whose random-walk matrices satisfy Assumptions A1 (`inf δ > 0`) and A2
(`inf γ > 0`). -/
theorem isExpanderSequence_iff_minPosEntry_cheeger {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) :
    IsExpanderSequence G ↔
      (∀ n, (G n).Connected) ∧
        (∀ n, 2 ≤ Fintype.card (V n)) ∧
        Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop ∧
        (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ n, δ₀ ≤ (G n).randomWalkMatrix.minPosEntry) ∧
        (∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ n, γ₀ ≤ (G n).randomWalkMatrix.poincareConst) := by
  classical
  rw [isExpanderSequence_iff G]
  refine and_congr_right fun hconn ↦ and_congr_right fun hcard ↦ and_congr_right fun _ ↦
    and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨Δ, hΔ⟩
    refine ⟨((max Δ 1 : ℕ) : ℝ)⁻¹, by positivity, fun n ↦ ?_⟩
    exact inv_le_minPosEntry_randomWalkMatrix (hconn n) (hcard n)
      fun v ↦ (hΔ n v).trans (le_max_left Δ 1)
  · rintro ⟨δ₀, hδ₀, hδ⟩
    obtain ⟨Δ, hΔ⟩ := exists_nat_ge (δ₀⁻¹)
    refine ⟨Δ, fun n v ↦ ?_⟩
    have h1 := degree_le_inv_minPosEntry_randomWalkMatrix (hconn n) (hcard n) v
    have h2 : ((G n).randomWalkMatrix.minPosEntry)⁻¹ ≤ δ₀⁻¹ :=
      inv_anti₀ hδ₀ (hδ n)
    exact_mod_cast (h1.trans (h2.trans hΔ))

/-- **Levin–Peres Transitive Expanders Cutoff Conjecture** (open problem):
every vertex-transitive expander sequence of finite simple graphs exhibits continuous-time
total-variation cutoff for its simple random walk. -/
def TransitiveExpanderCutoffConjecture : Prop :=
  ∀ (V : ℕ → Type) [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n)),
    IsExpanderSequence G → (∀ n, (G n).IsVertexTransitive) →
      ExhibitsContChainCutoff (fun n ↦ (G n).randomWalkMatrix)

/-- Definitional unfolding of `SimpleGraph.TransitiveExpanderCutoffConjecture`. -/
lemma transitiveExpanderCutoffConjecture_def :
    TransitiveExpanderCutoffConjecture =
      (∀ (V : ℕ → Type) [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n)),
        IsExpanderSequence G → (∀ n, (G n).IsVertexTransitive) →
          ExhibitsContChainCutoff (fun n ↦ (G n).randomWalkMatrix)) := rfl

/-- Universe-polymorphic transfer of `SimpleGraph.TransitiveExpanderCutoffConjecture` to arbitrary
vertex-type universes `Type u` via graph-isomorphism invariance of random walks. -/
theorem TransitiveExpanderCutoffConjecture.exhibitsCutoff.{u}
    (hconj : TransitiveExpanderCutoffConjecture) {V : ℕ → Type u} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} (hexp : IsExpanderSequence G)
    (hvt : ∀ n, (G n).IsVertexTransitive) :
    ExhibitsContChainCutoff (fun n ↦ (G n).randomWalkMatrix) := by
  classical
  have hexp' := (isExpanderSequence_iff G).mp hexp
  let e : ∀ n, V n ≃ Fin (Fintype.card (V n)) := fun n ↦ Fintype.equivFin (V n)
  let G' : ∀ n, SimpleGraph (Fin (Fintype.card (V n))) := fun n ↦ (G n).map (e n).toEmbedding
  have hiso : ∀ n, G n ≃g G' n := fun n ↦
    { toEquiv := e n
      map_rel_iff' := fun {u v} ↦ by
        change ((G n).map (e n).toEmbedding).Adj ((e n) u) ((e n) v) ↔ (G n).Adj u v
        rw [SimpleGraph.map_adj]
        constructor
        · rintro ⟨u', v', huv', hu', hv'⟩
          rw [← (e n).injective hu', ← (e n).injective hv']; exact huv'
        · intro huv; exact ⟨u, v, huv, rfl, rfl⟩ }
  have hexp_G' : IsExpanderSequence G' := by
    rw [isExpanderSequence_iff]
    refine ⟨fun n ↦ ?_, fun n ↦ ?_, ?_, ?_, ?_⟩
    · exact
        { preconnected := fun u v ↦ by
            simpa using ((hexp'.1 n).preconnected ((hiso n).symm u) ((hiso n).symm v)).map
              (hiso n).toHom
          nonempty := ⟨(hiso n) (hexp'.1 n).nonempty.some⟩ }
    · simpa [Fintype.card_fin] using hexp'.2.1 n
    · simpa [Fintype.card_fin] using hexp'.2.2.1
    · obtain ⟨Δ, hΔ⟩ := hexp'.2.2.2.1
      refine ⟨Δ, fun n w ↦ ?_⟩
      rw [← (hiso n).apply_symm_apply w, (hiso n).degree_eq]
      exact hΔ n ((hiso n).symm w)
    · obtain ⟨γ₀, hγ₀, hγ⟩ := hexp'.2.2.2.2
      refine ⟨γ₀, hγ₀, fun n ↦ ?_⟩
      rw [Iso.poincareConst_randomWalkMatrix_eq (hiso n) (hexp'.1 n)]
      exact hγ n
  have hvt_G' : ∀ n, (G' n).IsVertexTransitive := fun n u v ↦ by
    obtain ⟨φ, hφ⟩ := hvt n ((hiso n).symm u) ((hiso n).symm v)
    refine ⟨(hiso n).symm.trans (φ.trans (hiso n)), ?_⟩
    simp [hφ]
  have hcut_G' := (exhibitsContChainCutoff_iff _).mp
    (hconj (fun n ↦ Fin (Fintype.card (V n))) G' hexp_G' hvt_G')
  rw [exhibitsContChainCutoff_iff]
  intro ε ε' hε0 hε1 hε'0 hε'1
  simpa only [Iso.ctmcMixingTime_randomWalkMatrix_eq (hiso _) (hexp'.1 _)] using
    hcut_G' ε ε' hε0 hε1 hε'0 hε'1

/-- **Poincaré lower bound for `(d, μ)`-spectral expanders**: if `G` is a `(d, μ)`-spectral
expander with `1 ≤ d`, then `1 - μ / d ≤ G.randomWalkMatrix.poincareConst`. -/
theorem IsSpectralExpander.one_sub_div_le_poincareConst {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) (hd : 1 ≤ d) :
    1 - μ / (d : ℝ) ≤ G.randomWalkMatrix.poincareConst := by
  classical
  have : Nonempty V := hG.nonempty
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hK := isStochasticMatrix_randomWalkMatrix G
  have hIrr := isIrreducible_randomWalkMatrix_of_connected hG.connected
  by_cases hμd : (d : ℝ) ≤ μ
  · have hnonneg : 0 ≤ G.randomWalkMatrix.poincareConst := by
      let _ : MeasurableSpace V := ⊤
      let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
      have := hK.isMarkovKernel_toKernel
      rw [Matrix.poincareConst_eq_spectralGap hK hIrr]
      exact ((hK.invariant_toKernel_iff (Matrix.isProbDist_stationaryDist hIrr)).mpr
        (Matrix.isStationaryMeasure_stationaryDist hK)).spectralGap_nonneg
    have hle0 : 1 - μ / (d : ℝ) ≤ 0 := by
      rw [sub_nonpos, one_le_div hd_pos]; exact hμd
    exact hle0.trans hnonneg
  · push Not at hμd
    have hπ_unif : ∀ x : V, G.randomWalkMatrix.stationaryDist x = (Fintype.card V : ℝ)⁻¹ :=
      stationaryDist_randomWalkMatrix_of_isRegularOfDegree hG.connected hd hG.isRegularOfDegree
    have hdir := hG.toDigraph_isSpectralExpander
    let _ : MeasurableSpace V := ⊤
    let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
    have := hK.isMarkovKernel_toKernel
    let π_m := (Matrix.isProbDist_stationaryDist hIrr).toPMF.toMeasure
    have hinv := (hK.invariant_toKernel_iff (Matrix.isProbDist_stationaryDist hIrr)).mpr
      (Matrix.isStationaryMeasure_stationaryDist hK)
    rw [Matrix.poincareConst_eq_spectralGap hK hIrr]
    by_cases hex : ∃ f : V → ℝ, 0 < Kernel.stationaryVar π_m f
    · rw [hinv.le_spectralGap_iff_isPoincareConstant hex, Kernel.isPoincareConstant_iff]
      intro f
      set m : ℝ := Kernel.stationaryMean π_m f
      set g : V → ℝ := fun x ↦ f x - m
      have hπ_real (x : V) : π_m.real {x} = (Fintype.card V : ℝ)⁻¹ := by
        rw [MeasureTheory.Measure.real,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
          IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (Matrix.stationaryDist_pos hIrr x).le,
          hπ_unif x]
      have hmean_g : ∑ x : V, g x = 0 := by
        have hsum_pi : ∑ x : V, π_m.real {x} * f x = m := (Kernel.stationaryMean_def π_m f).symm
        simp_rw [hπ_real, ← Finset.mul_sum] at hsum_pi
        have hV0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hm : ∑ x : V, f x = (Fintype.card V : ℝ) * m := by
          rw [← hsum_pi, ← mul_assoc, mul_inv_cancel₀ hV0, one_mul]
        simp_rw [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm,
          sub_self]
      have hvar_eq : Kernel.stationaryVar π_m f = (Fintype.card V : ℝ)⁻¹ * ∑ x : V, g x ^ 2 := by
        rw [Kernel.stationaryVar_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [hπ_real x]
      have hdx_pos (x : V) : 0 < G.degree x := by rw [hG.isRegularOfDegree.degree_eq x]; exact hd
      have hE_eq : hK.toKernel.dirichletEnergy π_m f =
          Kernel.stationaryVar π_m f -
            ((Fintype.card V : ℝ) * (d : ℝ))⁻¹ *
              ∑ x : V, ∑ y : V, PaperLib.Digraph.adjMatrix G.toDigraph ℝ x y * g x * g y := by
        have hdir_g : hK.toKernel.dirichletEnergy π_m f = hK.toKernel.dirichletEnergy π_m g := by
          rw [← hinv.dirichletEnergy_sub_const f m]
        have hpt (x y : V) :
            π_m.real {x} * (hK.toKernel x).real {y} * (g x - g y) ^ 2 =
              (Fintype.card V : ℝ)⁻¹ * ((if G.Adj x y then (d : ℝ)⁻¹ else 0) *
                (g x ^ 2 + g y ^ 2 - 2 * g x * g y)) := by
          rw [hπ_real x, hK.toKernel_real_singleton,
            randomWalkMatrix_apply_of_degree_pos G (hdx_pos x), hG.isRegularOfDegree.degree_eq x]
          ring
        have hdeg_sum : ∀ v : V, ∑ w : V, (if G.Adj v w then (d : ℝ)⁻¹ else 0) = 1 := fun v ↦ by
          rw [← Finset.sum_filter]
          have hs : Finset.univ.filter (fun w : V ↦ G.Adj v w) = G.neighborFinset v := by
            ext w; simp [mem_neighborFinset]
          rw [hs, Finset.sum_const, card_neighborFinset_eq_degree, hG.isRegularOfDegree.degree_eq v,
            nsmul_eq_mul, mul_inv_cancel₀ hd_pos.ne']
        have hsplit1 : (∑ x : V, ∑ y : V,
              (if G.Adj x y then (d : ℝ)⁻¹ else 0) * g x ^ 2) = ∑ x : V, g x ^ 2 :=
          Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_mul, hdeg_sum x, one_mul]
        have hsplit2 : (∑ x : V, ∑ y : V,
              (if G.Adj x y then (d : ℝ)⁻¹ else 0) * g y ^ 2) = ∑ y : V, g y ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hsym : ∀ x : V, (if G.Adj x y then (d : ℝ)⁻¹ else 0) =
              if G.Adj y x then (d : ℝ)⁻¹ else 0 := fun x ↦ by simp [G.adj_comm]
          simp_rw [hsym, ← Finset.sum_mul, hdeg_sum y, one_mul]
        have hsplit3 : (∑ x : V, ∑ y : V,
              (if G.Adj x y then (d : ℝ)⁻¹ else 0) * (2 * g x * g y)) =
            2 * (d : ℝ)⁻¹ *
              ∑ x : V, ∑ y : V, PaperLib.Digraph.adjMatrix G.toDigraph ℝ x y * g x * g y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hadj : G.Adj x y <;>
            simp [PaperLib.Digraph.adjMatrix_apply, toDigraph_adj, hadj]
          ring
        have hexpand : ∀ x y : V,
            (if G.Adj x y then (d : ℝ)⁻¹ else 0) * (g x ^ 2 + g y ^ 2 - 2 * g x * g y) =
              (if G.Adj x y then (d : ℝ)⁻¹ else 0) * g x ^ 2 +
              (if G.Adj x y then (d : ℝ)⁻¹ else 0) * g y ^ 2 -
              (if G.Adj x y then (d : ℝ)⁻¹ else 0) * (2 * g x * g y) := fun _ _ ↦ by ring
        calc hK.toKernel.dirichletEnergy π_m f
            = hK.toKernel.dirichletEnergy π_m g := hdir_g
          _ = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
                π_m.real {x} * (hK.toKernel x).real {y} * (g x - g y) ^ 2 :=
              hinv.dirichletEnergy_eq_half_sum_sq_sub g
          _ = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
                (Fintype.card V : ℝ)⁻¹ * ((if G.Adj x y then (d : ℝ)⁻¹ else 0) *
                  (g x ^ 2 + g y ^ 2 - 2 * g x * g y)) := by
              congr 1; exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hpt x y
          _ = (1 / 2 : ℝ) * ((Fintype.card V : ℝ)⁻¹ * ∑ x : V, ∑ y : V,
                (if G.Adj x y then (d : ℝ)⁻¹ else 0) * (g x ^ 2 + g y ^ 2 - 2 * g x * g y)) := by
              congr 1
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
          _ = (1 / 2 : ℝ) * ((Fintype.card V : ℝ)⁻¹ * (
                (∑ x : V, ∑ y : V, (if G.Adj x y then (d : ℝ)⁻¹ else 0) * g x ^ 2) +
                (∑ x : V, ∑ y : V, (if G.Adj x y then (d : ℝ)⁻¹ else 0) * g y ^ 2) -
                (∑ x : V, ∑ y : V, (if G.Adj x y then (d : ℝ)⁻¹ else 0) * (2 * g x * g y)))) := by
              congr 2; simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          _ = Kernel.stationaryVar π_m f -
                ((Fintype.card V : ℝ) * (d : ℝ))⁻¹ *
                  ∑ x : V, ∑ y : V, PaperLib.Digraph.adjMatrix G.toDigraph ℝ x y * g x * g y := by
              rw [hsplit1, hsplit2, hsplit3, hvar_eq]; ring
      have hbil := hdir.bilinear_bound_real hmean_g hmean_g
      rw [mul_assoc, Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hbil
      have hbound := (abs_le.mp hbil).2
      rw [hE_eq, hvar_eq]
      have hcoeff : 0 ≤ ((Fintype.card V : ℝ) * (d : ℝ))⁻¹ := by positivity
      have hstep := mul_le_mul_of_nonneg_left hbound hcoeff
      calc (1 - μ / (d : ℝ)) * ((Fintype.card V : ℝ)⁻¹ * ∑ x : V, g x ^ 2)
          = (Fintype.card V : ℝ)⁻¹ * ∑ x : V, g x ^ 2 -
              ((Fintype.card V : ℝ) * (d : ℝ))⁻¹ * (μ * ∑ x : V, g x ^ 2) := by ring
        _ ≤ (Fintype.card V : ℝ)⁻¹ * ∑ x : V, g x ^ 2 -
              ((Fintype.card V : ℝ) * (d : ℝ))⁻¹ *
                ∑ x : V, ∑ y : V, PaperLib.Digraph.adjMatrix G.toDigraph ℝ x y * g x * g y := by
              linarith
    · rw [Kernel.spectralGap_def, ite_eq_right hex]
      have hμ_nn : 0 ≤ μ / (d : ℝ) := div_nonneg hG.nonneg hd_pos.le
      linarith

/-- Unconditional existence under standard Lean axioms of explicit constant-degree `d`-regular
  expander
sequences for any spectral ratio `ε ∈ (0, 1)`. -/
theorem exists_isExpanderSequence {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (d : ℕ) (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (G : ∀ n, SimpleGraph (V n)),
      1 ≤ d ∧ IsExpanderSequence G ∧
        ∀ n, (G n).IsSpectralExpander d (ε * (d : ℝ)) := by
  classical
  obtain ⟨d, hd, N₀, hfam⟩ :=
    exists_isSpectralExpander_family hε0 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
  let pick (n : ℕ) : Σ m : ℕ, {G : SimpleGraph (Fin m) //
      ((1 - 1 / 2 : ℝ) * ((max 4 (max N₀ (2 * (n + 2))) : ℕ) : ℝ) ≤ (m : ℝ) ∧
        (m : ℝ) ≤ ((max 4 (max N₀ (2 * (n + 2))) : ℕ) : ℝ)) ∧
        G.IsSpectralExpander d (ε * (d : ℝ))} :=
    let N := max 4 (max N₀ (2 * (n + 2)))
    let hN := le_trans (le_max_left N₀ _) (le_max_right 4 _)
    let m := (hfam N hN).choose
    let hm := (hfam N hN).choose_spec
    ⟨m, ⟨hm.2.choose, hm.1, hm.2.choose_spec⟩⟩
  refine ⟨d, fun n ↦ Fin (pick n).1, fun _ ↦ inferInstance, fun n ↦ (pick n).2.1, hd, ?_,
    fun n ↦ (pick n).2.2.2⟩
  rw [isExpanderSequence_iff]
  refine ⟨fun n ↦ (pick n).2.2.2.connected, fun n ↦ ?_, ?_, ⟨d, fun n v ↦ ?_⟩,
    ⟨1 - ε, sub_pos.mpr hε1, fun n ↦ ?_⟩⟩
  · have hm_ge : (2 : ℝ) ≤ ((pick n).1 : ℝ) := by
      have h1 : (4 : ℝ) ≤ ((max 4 (max N₀ (2 * (n + 2))) : ℕ) : ℝ) := by
        exact_mod_cast le_max_left 4 (max N₀ (2 * (n + 2)))
      linarith [(pick n).2.2.1.1]
    rw [Fintype.card_fin]
    exact_mod_cast hm_ge
  · rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun n hn ↦ ?_⟩
    have hm_ge : (n + 2 : ℝ) ≤ ((pick n).1 : ℝ) := by
      have h1 : (2 * (n + 2) : ℝ) ≤ ((max 4 (max N₀ (2 * (n + 2))) : ℕ) : ℝ) := by
        exact_mod_cast (le_max_right N₀ (2 * (n + 2))).trans (le_max_right 4 _)
      linarith [(pick n).2.2.1.1]
    have hnat : n + 2 ≤ (pick n).1 := by exact_mod_cast hm_ge
    simpa [Fintype.card_fin] using hn.trans ((Nat.le_add_right n 2).trans hnat)
  · exact ((pick n).2.2.2.isRegularOfDegree.degree_eq v).le
  · have hbd := (pick n).2.2.2.one_sub_div_le_poincareConst hd
    have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    simpa [mul_div_cancel_right₀ _ hd0] using hbd

end ExpanderSequences

end SimpleGraph

/-! ### 5. Non-vacuity and sharpness witnesses -/

namespace ProbabilityTheory

section Witnesses

private lemma randomWalkMatrix_top_fin_two_eq :
    (⊤ : SimpleGraph (Fin 2)).randomWalkMatrix = swapMatrixFinTwo := by
  classical
  ext x y
  have hd : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v = 1 := fun v ↦ by
    fin_cases v <;> decide
  rw [SimpleGraph.randomWalkMatrix_apply_of_degree_pos _ (by rw [hd x]; exact Nat.one_pos), hd x]
  fin_cases x <;> fin_cases y <;> simp [swapMatrixFinTwo_apply]

/-- Sharpness witness for `Tendsto card atTop atTop` in `TransitiveExpanderCutoffConjecture`:
the constant sequence `K_n = swapMatrixFinTwo` (simple random walk on the vertex-transitive graph
`K_2`) satisfies irreducibility, symmetric support, `δ = 1 > 0`, and `γ = 2 > 0`, yet fails
`ExhibitsContChainCutoff` because `tmix(1/8) / tmix(1/4) = 2 ≠ 1`. -/
theorem not_exhibitsContChainCutoff_const_swapMatrixFinTwo :
    (⊤ : SimpleGraph (Fin 2)).IsVertexTransitive ∧
      (⊤ : SimpleGraph (Fin 2)).randomWalkMatrix.minPosEntry = 1 ∧
      ¬ ExhibitsContChainCutoff (fun _ : ℕ ↦ (⊤ : SimpleGraph (Fin 2)).randomWalkMatrix) := by
  classical
  refine ⟨fun u v ↦ ⟨⟨Equiv.swap u v, fun {a b} ↦ by simp⟩, Equiv.swap_apply_left u v⟩,
    ?_, fun hcut ↦ ?_⟩
  · rw [randomWalkMatrix_top_fin_two_eq]
    apply le_antisymm
      (Matrix.minPosEntry_le_one_of_isStochasticMatrix isStochasticMatrix_swapMatrixFinTwo)
    rw [Matrix.minPosEntry_def]
    split_ifs with h
    · refine (Finset.le_inf'_iff _ _).mpr fun ⟨i, j⟩ hp ↦ ?_
      have hij := (Finset.mem_filter.mp hp).2
      fin_cases i <;> fin_cases j <;> simp [swapMatrixFinTwo_apply] at hij ⊢
    · exact absurd ⟨0, 1, by simp [swapMatrixFinTwo_apply]⟩ h
  · have hlim := (exhibitsContChainCutoff_iff _).mp hcut (1 / 4) (1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hconst : ∀ n : ℕ,
        (((⊤ : SimpleGraph (Fin 2)).randomWalkMatrix - 1).ctmcMixingTime
            (⊤ : SimpleGraph (Fin 2)).randomWalkMatrix.stationaryDist (1 / 8)) /
          (((⊤ : SimpleGraph (Fin 2)).randomWalkMatrix - 1).ctmcMixingTime
            (⊤ : SimpleGraph (Fin 2)).randomWalkMatrix.stationaryDist (1 / 4)) = 2 := by
      intro _
      have hflip : (⊤ : SimpleGraph (Fin 2)).randomWalkMatrix - (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.flipGeneratorFinTwo := by
        rw [randomWalkMatrix_top_fin_two_eq]
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.flipGeneratorFinTwo_apply, swapMatrixFinTwo_apply]
      have hπ : (⊤ : SimpleGraph (Fin 2)).randomWalkMatrix.stationaryDist =
          fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
        ext x
        simpa [Fintype.card_fin] using
          SimpleGraph.stationaryDist_randomWalkMatrix_of_isRegularOfDegree
            (G := (⊤ : SimpleGraph (Fin 2))) SimpleGraph.connected_top (d := 1) le_rfl
            (fun v ↦ by fin_cases v <;> decide) x
      rw [hflip, hπ,
        Matrix.ctmcMixingTime_flipGeneratorFinTwo_of_le_half (by norm_num) (by norm_num),
        Matrix.ctmcMixingTime_flipGeneratorFinTwo_of_le_half (by norm_num) (by norm_num)]
      have hlog4 : Real.log (2 * (1 / 8 : ℝ)) = 2 * Real.log (2 * (1 / 4 : ℝ)) := by
        rw [show (2 : ℝ) * (1 / 8 : ℝ) = (2 * (1 / 4 : ℝ)) ^ 2 by norm_num, Real.log_pow]
        ring
      have hlog_ne : Real.log (2 * (1 / 4 : ℝ)) ≠ 0 :=
        (Real.log_neg (by norm_num) (by norm_num)).ne
      rw [hlog4]; field_simp [hlog_ne]
    rw [show (fun n : ℕ ↦
        (((⊤ : SimpleGraph (Fin 2)).randomWalkMatrix - 1).ctmcMixingTime
            (⊤ : SimpleGraph (Fin 2)).randomWalkMatrix.stationaryDist (1 / 8)) /
          (((⊤ : SimpleGraph (Fin 2)).randomWalkMatrix - 1).ctmcMixingTime
            (⊤ : SimpleGraph (Fin 2)).randomWalkMatrix.stationaryDist (1 / 4))) =
        fun _ ↦ (2 : ℝ) from funext hconst] at hlim
    have h21 : (2 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at h21

end Witnesses

end ProbabilityTheory

namespace SimpleGraph

/-- Non-vacuity witness: there exists an explicit `d`-regular expander sequence of unbounded size
satisfying `SimpleGraph.IsExpanderSequence` (for `ε = 1 / 2`). -/
theorem exists_isExpanderSequence_witness :
    ∃ (d : ℕ) (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (G : ∀ n, SimpleGraph (V n)),
      1 ≤ d ∧ IsExpanderSequence G := by
  obtain ⟨d, V, instF, G, hd, hexp, -⟩ :=
    exists_isExpanderSequence (ε := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨d, V, instF, G, hd, hexp⟩

end SimpleGraph
