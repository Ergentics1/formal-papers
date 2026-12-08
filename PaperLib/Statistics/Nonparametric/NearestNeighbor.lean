module

public import PaperLib.Data.Fintype.OrderStatistic
public import PaperLib.Statistics.Nonparametric.Regression

/-!
# Metric Nearest-Neighbor Embeddings, Radial Similarity, and Vector-Valued Smoothers

Domain-agnostic metric $m$-nearest-neighbor ($m$-NN) selection on pseudo-metric spaces, canonical
order-statistic existence and uniqueness theory on finite index sets, equivalence with strictly
antitone radial-kernel similarity selection (including squared-exponential covariance profiles), and
vector-valued weighted and uniform $m$-NN regression smoothers with deterministic Lipschitz error
bounds and sharpness witnesses.

## Main declarations

- `ProbabilityTheory.IsNearestNeighborEmbedding`, `ProbabilityTheory.nearestNeighborEmbedding`,
  `ProbabilityTheory.isNearestNeighborEmbedding_nearestNeighborEmbedding`,
  `ProbabilityTheory.exists_isNearestNeighborEmbedding_iff`: ordered $m$-NN embeddings, canonical
  sorted construction, and cardinality characterization $m \le |\iota|$.
- `ProbabilityTheory.IsNearestNeighborEmbedding.dist_eq_orderStatistic`,
  `ProbabilityTheory.isNearestNeighborEmbedding_iff_dist_eq_orderStatistic`,
  `ProbabilityTheory.IsNearestNeighborEmbedding.dist_eq_dist`,
  `ProbabilityTheory.IsNearestNeighborEmbedding.eq_of_injective_dist`,
  `ProbabilityTheory.IsNearestNeighborEmbedding.eq_castLE_of_injective_dist`: exact order-statistic
  equivalence, invariance of sorted distance profiles, uniqueness, and prefix nestedness.
- `ProbabilityTheory.isNearestNeighborEmbedding_iff_radialKernel`,
  `ProbabilityTheory.isNearestNeighborEmbedding_iff_squaredExp`: radial-kernel similarity selection.
- `ProbabilityTheory.knnSmoother`, `ProbabilityTheory.uniformKnnSmoother`,
  `ProbabilityTheory.knnSmoother_eq_linearSmoother`, `LinearMap.map_knnSmoother`,
  `ProbabilityTheory.knnSmoother_add_const`,
  `ProbabilityTheory.norm_knnSmoother_sub_le_of_lipschitz`,
  `ProbabilityTheory.norm_knnSmoother_sub_le_orderStatistic_of_lipschitz`,
  `ProbabilityTheory.norm_uniformKnnSmoother_sub_le_orderStatistic_of_lipschitz`: vector-valued
  $m$-NN smoothers, linear and shift equivariance, and deterministic Lipschitz error bounds.
- `ProbabilityTheory.exists_nontrivial_isNearestNeighborEmbedding`,
  `ProbabilityTheory.exists_nontrivial_not_isNearestNeighborEmbedding`,
  `ProbabilityTheory.uniformKnnSmoother_degradation_witness`: witnesses on $\mathbb{R}$.
-/

@[expose] public section
namespace ProbabilityTheory

section NearestNeighborEmbeddingDefs
variable {α ι : Type*} [PseudoMetricSpace α] {m : ℕ}

/-- An injective map $\sigma : \mathrm{Fin}\,m \hookrightarrow \iota$ is an ordered
$m$-nearest-neighbor embedding of $x : \iota \to \alpha$ around $z \in \alpha$ if
$l \mapsto d(x_{\sigma(l)}, z)$ is monotone and no $j \notin \mathrm{range}(\sigma)$ lies strictly
closer to $z$ than any selected point $x_{\sigma(l)}$. -/
def IsNearestNeighborEmbedding (x : ι → α) (z : α) (σ : Fin m ↪ ι) : Prop :=
  Monotone (fun l : Fin m ↦ dist (x (σ l)) z) ∧
    ∀ (l : Fin m) (j : ι), j ∉ Set.range σ → dist (x (σ l)) z ≤ dist (x j) z

/-- Unfolding lemma for `IsNearestNeighborEmbedding`. -/
lemma isNearestNeighborEmbedding_def (x : ι → α) (z : α) (σ : Fin m ↪ ι) :
    IsNearestNeighborEmbedding x z σ =
      (Monotone (fun l : Fin m ↦ dist (x (σ l)) z) ∧
        ∀ (l : Fin m) (j : ι), j ∉ Set.range σ → dist (x (σ l)) z ≤ dist (x j) z) := rfl

/-- Logical characterization of `IsNearestNeighborEmbedding`. -/
@[simp, grind =] lemma isNearestNeighborEmbedding_iff {x : ι → α} {z : α} {σ : Fin m ↪ ι} :
    IsNearestNeighborEmbedding x z σ ↔
      Monotone (fun l : Fin m ↦ dist (x (σ l)) z) ∧
        ∀ (l : Fin m) (j : ι), j ∉ Set.range σ → dist (x (σ l)) z ≤ dist (x j) z := Iff.rfl

/-- Distance monotonicity along an ordered $m$-nearest-neighbor embedding. -/
lemma IsNearestNeighborEmbedding.monotone_dist {x : ι → α} {z : α} {σ : Fin m ↪ ι}
    (hσ : IsNearestNeighborEmbedding x z σ) :
    Monotone (fun l : Fin m ↦ dist (x (σ l)) z) := hσ.1

/-- Every selected point in an ordered $m$-nearest-neighbor embedding is at least as close to $z$
as every unselected point $j \notin \mathrm{range}(\sigma)$. -/
lemma IsNearestNeighborEmbedding.dist_le_of_notMem_range {x : ι → α} {z : α} {σ : Fin m ↪ ι}
    (hσ : IsNearestNeighborEmbedding x z σ) (l : Fin m) {j : ι} (hj : j ∉ Set.range σ) :
    dist (x (σ l)) z ≤ dist (x j) z := hσ.2 l j hj

/-- Every embedding $\mathrm{Fin}\,0 \hookrightarrow \iota$ is vacuously a $0$-nearest-neighbor
embedding. -/
theorem isNearestNeighborEmbedding_zero (x : ι → α) (z : α) (σ : Fin 0 ↪ ι) :
    IsNearestNeighborEmbedding x z σ :=
  ⟨fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l⟩

/-- For $m \ge 1$, the initial entry $\sigma(0)$ of an ordered $(m + 1)$-nearest-neighbor embedding
minimizes $d(x_i, z)$ over the entire index type $\iota$. -/
theorem IsNearestNeighborEmbedding.dist_zero_le {x : ι → α} {z : α} {σ : Fin (m + 1) ↪ ι}
    (hσ : IsNearestNeighborEmbedding x z σ) (i : ι) :
    dist (x (σ 0)) z ≤ dist (x i) z := by
  by_cases hi : i ∈ Set.range σ
  · rcases hi with ⟨r, rfl⟩; exact hσ.monotone_dist (Fin.zero_le r)
  · exact hσ.dist_le_of_notMem_range 0 hi

/-- Transporting an ordered $m$-nearest-neighbor embedding along an equivalence $e : \iota' \simeq
\iota$. -/
theorem IsNearestNeighborEmbedding.trans_equiv {ι' : Type*} (e : ι' ≃ ι)
    {x : ι → α} {z : α} {σ : Fin m ↪ ι'} (hσ : IsNearestNeighborEmbedding (x ∘ e) z σ) :
    IsNearestNeighborEmbedding x z (σ.trans e.toEmbedding) := by
  refine ⟨hσ.monotone_dist, fun l j hj ↦ ?_⟩
  have hj' : e.symm j ∉ Set.range σ := fun ⟨r, hr⟩ ↦ hj ⟨r, by simp [hr]⟩
  simpa using hσ.dist_le_of_notMem_range l hj'

/-- Reindexing invariance of `IsNearestNeighborEmbedding` along an equivalence $e : \iota' \simeq
\iota$. -/
theorem isNearestNeighborEmbedding_trans_equiv_iff {ι' : Type*} (e : ι' ≃ ι)
    (x : ι → α) (z : α) (σ : Fin m ↪ ι') :
    IsNearestNeighborEmbedding x z (σ.trans e.toEmbedding) ↔
      IsNearestNeighborEmbedding (x ∘ e) z σ := by
  refine ⟨fun h ↦ ?_, IsNearestNeighborEmbedding.trans_equiv e⟩
  have hx : x = (x ∘ e) ∘ e.symm := by ext i; simp
  rw [hx] at h; convert h.trans_equiv e.symm using 1; ext l; simp

/-- Restricting an ordered $m$-nearest-neighbor embedding to its initial $k$ ranks ($k \le m$)
produces an ordered $k$-nearest-neighbor embedding. -/
theorem IsNearestNeighborEmbedding.castLE {k : ℕ} (hkm : k ≤ m) {x : ι → α} {z : α}
    {σ : Fin m ↪ ι} (hσ : IsNearestNeighborEmbedding x z σ) :
    IsNearestNeighborEmbedding x z ((Fin.castLEEmb hkm).trans σ) := by
  refine ⟨fun l₁ l₂ hl ↦ hσ.monotone_dist (Fin.le_def.mpr hl), fun l j hj ↦ ?_⟩
  by_cases hjσ : j ∈ Set.range σ
  · rcases hjσ with ⟨r, rfl⟩
    have hkr : k ≤ (r : ℕ) := by
      by_contra hlt; exact hj ⟨⟨r.1, Nat.lt_of_not_ge hlt⟩, by simp⟩
    exact hσ.monotone_dist (Fin.le_def.mpr (le_trans (Nat.le_of_lt l.2) hkr))
  · exact hσ.dist_le_of_notMem_range (Fin.castLE hkm l) hjσ

private lemma isNearestNeighborEmbedding_dist_le_dist {x : ι → α} {z : α}
    {σ₁ σ₂ : Fin m ↪ ι} (h₁ : IsNearestNeighborEmbedding x z σ₁)
    (h₂ : IsNearestNeighborEmbedding x z σ₂) (l : Fin m) :
    dist (x (σ₂ l)) z ≤ dist (x (σ₁ l)) z := by
  classical
  by_contra hlt; rw [not_le] at hlt
  let s₁ : Finset ι := (Finset.Iic l).map σ₁
  let s₂ : Finset ι := (Finset.Iio l).map σ₂
  have hcard : s₂.card < s₁.card := by simp [s₁, s₂]
  have hnot_sub : ¬ s₁ ⊆ s₂ := fun hsub ↦ (not_le_of_gt hcard) (Finset.card_le_card hsub)
  obtain ⟨i, hi₁, hi₂⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_map.mp hi₁
  have hi_lt : dist (x (σ₁ r₁)) z < dist (x (σ₂ l)) z :=
    lt_of_le_of_lt (h₁.monotone_dist (Finset.mem_Iic.mp hr₁)) hlt
  by_cases hmem : σ₁ r₁ ∈ Set.range σ₂
  · obtain ⟨r₂, hr₂⟩ := hmem
    have hnot_lt : ¬ r₂ < l := fun hrl ↦
      hi₂ (hr₂ ▸ Finset.mem_map.mpr ⟨r₂, Finset.mem_Iio.mpr hrl, rfl⟩)
    exact (not_le_of_gt hi_lt) (hr₂ ▸ h₂.monotone_dist (le_of_not_gt hnot_lt))
  · exact (not_le_of_gt hi_lt) (h₂.dist_le_of_notMem_range l hmem)

/-- Any two ordered $m$-nearest-neighbor embeddings for $(x, z)$ induce the exact same sorted
distance profile $l \mapsto d(x_{\sigma(l)}, z)$. -/
theorem IsNearestNeighborEmbedding.dist_eq_dist {x : ι → α} {z : α} {σ₁ σ₂ : Fin m ↪ ι}
    (h₁ : IsNearestNeighborEmbedding x z σ₁) (h₂ : IsNearestNeighborEmbedding x z σ₂)
    (l : Fin m) : dist (x (σ₁ l)) z = dist (x (σ₂ l)) z :=
  le_antisymm (isNearestNeighborEmbedding_dist_le_dist h₂ h₁ l)
    (isNearestNeighborEmbedding_dist_le_dist h₁ h₂ l)

/-- When the distances $i \mapsto d(x_i, z)$ are pairwise distinct, the ordered
$m$-nearest-neighbor embedding for $(x, z)$ is unique whenever it exists. -/
theorem IsNearestNeighborEmbedding.eq_of_injective_dist {x : ι → α} {z : α}
    (hinj : Function.Injective (fun i ↦ dist (x i) z)) {σ₁ σ₂ : Fin m ↪ ι}
    (h₁ : IsNearestNeighborEmbedding x z σ₁) (h₂ : IsNearestNeighborEmbedding x z σ₂) :
    σ₁ = σ₂ := by ext l; exact hinj (h₁.dist_eq_dist h₂ l)

/-- Under injective distances $i \mapsto d(x_i, z)$, any ordered $k$-nearest-neighbor embedding
($k \le m$) equals the initial $k$-rank prefix of any ordered $m$-nearest-neighbor embedding. -/
theorem IsNearestNeighborEmbedding.eq_castLE_of_injective_dist {k : ℕ} (hkm : k ≤ m)
    {x : ι → α} {z : α} (hinj : Function.Injective (fun i ↦ dist (x i) z))
    {τ : Fin k ↪ ι} {σ : Fin m ↪ ι} (hτ : IsNearestNeighborEmbedding x z τ)
    (hσ : IsNearestNeighborEmbedding x z σ) : τ = (Fin.castLEEmb hkm).trans σ :=
  hτ.eq_of_injective_dist hinj (hσ.castLE hkm)

/-- Pointwise nestedness of ordered nearest-neighbor embeddings as $m$ increases when
$i \mapsto d(x_i, z)$ is injective. -/
theorem IsNearestNeighborEmbedding.apply_eq_castLE_of_injective_dist {k : ℕ} (hkm : k ≤ m)
    {x : ι → α} {z : α} (hinj : Function.Injective (fun i ↦ dist (x i) z))
    {τ : Fin k ↪ ι} {σ : Fin m ↪ ι} (hτ : IsNearestNeighborEmbedding x z τ)
    (hσ : IsNearestNeighborEmbedding x z σ) (l : Fin k) : τ l = σ (Fin.castLE hkm l) := by
  rw [hτ.eq_castLE_of_injective_dist hkm hinj hσ]; rfl

/-- Range nestedness $\mathrm{range}(\tau) \subseteq \mathrm{range}(\sigma)$ for $k \le m$ when
$i \mapsto d(x_i, z)$ is injective. -/
theorem IsNearestNeighborEmbedding.range_subset_of_injective_dist {k : ℕ} (hkm : k ≤ m)
    {x : ι → α} {z : α} (hinj : Function.Injective (fun i ↦ dist (x i) z))
    {τ : Fin k ↪ ι} {σ : Fin m ↪ ι} (hτ : IsNearestNeighborEmbedding x z τ)
    (hσ : IsNearestNeighborEmbedding x z σ) : Set.range τ ⊆ Set.range σ := fun _ ⟨l, hl⟩ ↦
  ⟨Fin.castLE hkm l, hl ▸ (hτ.apply_eq_castLE_of_injective_dist hkm hinj hσ l).symm⟩
end NearestNeighborEmbeddingDefs

/-! ### Finite Existence, Canonical Witness, and Order-Statistic Characterization -/

section FiniteExistenceAndOrderStatistic
variable {α ι : Type*} [PseudoMetricSpace α] [Fintype ι] {m : ℕ}

/-- At rank $l$, at least $l + 1$ points of $\iota$ lie within distance $d(x_{\sigma(l)}, z)$ of
$z$. -/
theorem IsNearestNeighborEmbedding.lt_card_filter_dist_le {x : ι → α} {z : α} {σ : Fin m ↪ ι}
    (hσ : IsNearestNeighborEmbedding x z σ) (l : Fin m) :
    (l : ℕ) < (Finset.univ.filter fun i ↦ dist (x i) z ≤ dist (x (σ l)) z).card := by
  have hsub : (Finset.Iic l).map σ ⊆
      Finset.univ.filter fun i ↦ dist (x i) z ≤ dist (x (σ l)) z := fun i hi ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.monotone_dist (Finset.mem_Iic.mp hr)⟩
  have hcard : ((Finset.Iic l).map σ).card = (l : ℕ) + 1 := by simp
  have hle := Finset.card_le_card hsub; omega

/-- At rank $l$, at most $l$ points of $\iota$ lie strictly closer to $z$ than $x_{\sigma(l)}$. -/
theorem IsNearestNeighborEmbedding.card_filter_dist_lt_le {x : ι → α} {z : α} {σ : Fin m ↪ ι}
    (hσ : IsNearestNeighborEmbedding x z σ) (l : Fin m) :
    (Finset.univ.filter fun i ↦ dist (x i) z < dist (x (σ l)) z).card ≤ (l : ℕ) := by
  classical
  have hsub : (Finset.univ.filter fun i ↦ dist (x i) z < dist (x (σ l)) z) ⊆
      (Finset.Iio l).map σ := fun i hi ↦ by
    have hlt : dist (x i) z < dist (x (σ l)) z := (Finset.mem_filter.mp hi).2
    have hmem : i ∈ Set.range σ := by
      by_contra hnot; exact (not_le_of_gt hlt) (hσ.dist_le_of_notMem_range l hnot)
    obtain ⟨r, rfl⟩ := hmem
    have hrl : r < l := by
      by_contra hge; exact (not_le_of_gt hlt) (hσ.monotone_dist (le_of_not_gt hge))
    exact Finset.mem_map.mpr ⟨r, Finset.mem_Iio.mpr hrl, rfl⟩
  exact (Finset.card_le_card hsub).trans_eq (by simp)

/-- Cardinality necessity: any ordered $m$-nearest-neighbor embedding into a finite index type
$\iota$ satisfies $m \le |\iota|$. -/
theorem IsNearestNeighborEmbedding.le_card {x : ι → α} {z : α} {σ : Fin m ↪ ι}
    (hσ : IsNearestNeighborEmbedding x z σ) : m ≤ Fintype.card ι := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ k =>
    exact Nat.succ_le_of_lt
      ((hσ.lt_card_filter_dist_le (Fin.last k)).trans_le (Finset.card_le_univ _))

/-- Canonical ordered $m$-nearest-neighbor embedding on a finite index type $\iota$ for $m \le
|\iota|$, constructed by sorting the distance tuple via `Tuple.sort` along `Fintype.equivFin ι`. -/
noncomputable def nearestNeighborEmbedding (hm : m ≤ Fintype.card ι) (x : ι → α) (z : α) :
    Fin m ↪ ι where
  toFun l := (Fintype.equivFin ι).symm
    (Tuple.sort (fun k ↦ dist (x ((Fintype.equivFin ι).symm k)) z) (Fin.castLE hm l))
  inj' := ((Fintype.equivFin ι).symm.injective.comp (Tuple.sort _).injective).comp
    (Fin.castLE_injective hm)

/-- Unfolding lemma for `nearestNeighborEmbedding`. -/
lemma nearestNeighborEmbedding_def (hm : m ≤ Fintype.card ι) (x : ι → α) (z : α) (l : Fin m) :
    nearestNeighborEmbedding hm x z l =
      (Fintype.equivFin ι).symm
        (Tuple.sort (fun k ↦ dist (x ((Fintype.equivFin ι).symm k)) z) (Fin.castLE hm l)) := rfl

/-- Prefix nestedness of the canonical `nearestNeighborEmbedding` across $k \le m \le |\iota|$. -/
lemma nearestNeighborEmbedding_castLE {k : ℕ} (hkm : k ≤ m) (hm : m ≤ Fintype.card ι)
    (x : ι → α) (z : α) (l : Fin k) :
    nearestNeighborEmbedding (hkm.trans hm) x z l =
      nearestNeighborEmbedding hm x z (Fin.castLE hkm l) := rfl

/-- Specification of `nearestNeighborEmbedding`: for every $m \le |\iota|$,
`nearestNeighborEmbedding hm x z` is an ordered $m$-nearest-neighbor embedding for $(x, z)$. -/
theorem isNearestNeighborEmbedding_nearestNeighborEmbedding (hm : m ≤ Fintype.card ι)
    (x : ι → α) (z : α) :
    IsNearestNeighborEmbedding x z (nearestNeighborEmbedding hm x z) := by
  let e := Fintype.equivFin ι
  let d : Fin (Fintype.card ι) → ℝ := fun k ↦ dist (x (e.symm k)) z
  let π := Tuple.sort d
  have hmono : Monotone (d ∘ π) := Tuple.monotone_sort d
  refine ⟨fun l₁ l₂ hl ↦ hmono (Fin.le_def.mpr hl), fun l j hj ↦ ?_⟩
  let r : Fin (Fintype.card ι) := π.symm (e j)
  have hrj : e.symm (π r) = j := by simp [r]
  have hmr : m ≤ (r : ℕ) := by
    by_contra hlt
    exact hj ⟨⟨r.1, Nat.lt_of_not_ge hlt⟩, by
      simpa [nearestNeighborEmbedding_def, e, d, π] using hrj⟩
  have hle : d (π (Fin.castLE hm l)) ≤ d (π r) :=
    hmono (Fin.le_def.mpr (le_trans (Nat.le_of_lt l.2) hmr))
  simpa only [nearestNeighborEmbedding_def, d, π, e, hrj] using hle

/-- Existence of an ordered $m$-nearest-neighbor embedding whenever $m \le |\iota|$. -/
theorem exists_isNearestNeighborEmbedding (hm : m ≤ Fintype.card ι) (x : ι → α) (z : α) :
    ∃ σ : Fin m ↪ ι, IsNearestNeighborEmbedding x z σ :=
  ⟨nearestNeighborEmbedding hm x z, isNearestNeighborEmbedding_nearestNeighborEmbedding hm x z⟩

/-- An ordered $m$-nearest-neighbor embedding for $(x, z)$ exists if and only if $m \le |\iota|$. -/
theorem exists_isNearestNeighborEmbedding_iff (x : ι → α) (z : α) :
    (∃ σ : Fin m ↪ ι, IsNearestNeighborEmbedding x z σ) ↔ m ≤ Fintype.card ι :=
  ⟨fun ⟨_, hσ⟩ ↦ hσ.le_card, fun hm ↦ exists_isNearestNeighborEmbedding hm x z⟩

/-- Exact order-statistic formula: for any ordered $m$-nearest-neighbor embedding $\sigma$, the
$l$-th selected distance $d(x_{\sigma(l)}, z)$ equals the $l$-th order statistic of
$i \mapsto d(x_i, z)$. -/
theorem IsNearestNeighborEmbedding.dist_eq_orderStatistic {x : ι → α} {z : α} {σ : Fin m ↪ ι}
    (hσ : IsNearestNeighborEmbedding x z σ) (l : Fin m) :
    dist (x (σ l)) z =
      PaperLib.Fintype.orderStatistic ⟨l.1, lt_of_lt_of_le l.2 hσ.le_card⟩
        (fun i ↦ dist (x i) z) := by
  symm; rw [PaperLib.Fintype.orderStatistic_eq_iff]
  exact ⟨hσ.lt_card_filter_dist_le l, hσ.card_filter_dist_lt_le l⟩

/-- Exact order-statistic equivalence: an embedding $\sigma : \mathrm{Fin}\,m \hookrightarrow \iota$
is an ordered $m$-nearest-neighbor embedding for $(x, z)$ if and only if $d(x_{\sigma(l)}, z)$
equals the $l$-th order statistic of $i \mapsto d(x_i, z)$ for every $l \in \mathrm{Fin}\,m$. -/
theorem isNearestNeighborEmbedding_iff_dist_eq_orderStatistic (x : ι → α) (z : α)
    (σ : Fin m ↪ ι) :
    IsNearestNeighborEmbedding x z σ ↔
      ∀ l : Fin m, dist (x (σ l)) z =
        PaperLib.Fintype.orderStatistic
          ⟨l.1, lt_of_lt_of_le l.2 (Fintype.card_fin m ▸ Fintype.card_le_of_embedding σ)⟩
          (fun i ↦ dist (x i) z) := by
  refine ⟨fun hσ l ↦ hσ.dist_eq_orderStatistic l, fun h ↦ ?_⟩
  have hmono : Monotone (fun l : Fin m ↦ dist (x (σ l)) z) := fun l₁ l₂ hl ↦ by
    dsimp only; rw [h l₁, h l₂]
    exact PaperLib.Fintype.orderStatistic_mono (fun i ↦ dist (x i) z) hl
  refine ⟨hmono, fun l j hj ↦ ?_⟩
  classical
  by_contra hlt; rw [not_le] at hlt
  let S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ dist (x (σ r)) z ≤ dist (x j) z
  have hl_not : l ∉ S := by simp [S, not_le.mpr hlt]
  have hk_lt : S.card < m := by
    simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ S, fun heq ↦ hl_not (heq ▸ Finset.mem_univ l)⟩)
  let rk : Fin m := ⟨S.card, hk_lt⟩
  have hj_lt_rk : dist (x j) z < dist (x (σ rk)) z := by
    by_contra hle; rw [not_lt] at hle
    have hsub : Finset.Iic rk ⊆ S := fun r hr ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmono (Finset.mem_Iic.mp hr)).trans hle⟩
    have hcard_rk : (Finset.Iic rk).card = S.card + 1 := by simp [rk]
    have hbad := Finset.card_le_card hsub; omega
  have hj_not_map : j ∉ S.map σ := fun hmem ↦ by
    obtain ⟨r, -, hr⟩ := Finset.mem_map.mp hmem; exact hj ⟨r, hr⟩
  have hins_sub : insert j (S.map σ) ⊆ Finset.univ.filter fun i ↦ dist (x i) z ≤ dist (x j) z := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hmap
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    · obtain ⟨r, hrS, rfl⟩ := Finset.mem_map.mp hmap
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hrS).2⟩
  have hcard_ins : S.card < (Finset.univ.filter fun i ↦ dist (x i) z ≤ dist (x j) z).card := by
    have hc : (insert j (S.map σ)).card = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj_not_map, Finset.card_map]
    have hle := Finset.card_le_card hins_sub; omega
  have hos_le : PaperLib.Fintype.orderStatistic
      ⟨rk.1, lt_of_lt_of_le rk.2 (Fintype.card_fin m ▸ Fintype.card_le_of_embedding σ)⟩
      (fun i ↦ dist (x i) z) ≤ dist (x j) z :=
    (PaperLib.Fintype.orderStatistic_le_iff _ _ _).mpr hcard_ins
  rw [← h rk] at hos_le; exact (not_le_of_gt hj_lt_rk) hos_le

/-- Distance at rank $l$ along `nearestNeighborEmbedding` equals the $l$-th order statistic. -/
@[simp] theorem dist_nearestNeighborEmbedding (hm : m ≤ Fintype.card ι) (x : ι → α) (z : α)
    (l : Fin m) : dist (x (nearestNeighborEmbedding hm x z l)) z =
      PaperLib.Fintype.orderStatistic (l.castLE hm) (fun i ↦ dist (x i) z) :=
  (isNearestNeighborEmbedding_nearestNeighborEmbedding hm x z).dist_eq_orderStatistic l

/-- Under injective distances $i \mapsto d(x_i, z)$, every ordered $m$-nearest-neighbor embedding
coincides with `nearestNeighborEmbedding`. -/
theorem IsNearestNeighborEmbedding.eq_nearestNeighborEmbedding_of_injective_dist
    {x : ι → α} {z : α} (hinj : Function.Injective (fun i ↦ dist (x i) z))
    {σ : Fin m ↪ ι} (hσ : IsNearestNeighborEmbedding x z σ) :
    σ = nearestNeighborEmbedding hσ.le_card x z :=
  hσ.eq_of_injective_dist hinj (isNearestNeighborEmbedding_nearestNeighborEmbedding hσ.le_card x z)

/-- On a finite index type, the initial selected distance $d(x_{\sigma(0)}, z)$ ($m \ge 1$) equals
the minimum distance $\min_{i \in \iota} d(x_i, z)$. -/
theorem IsNearestNeighborEmbedding.dist_zero_eq_inf' {x : ι → α} {z : α}
    {σ : Fin (m + 1) ↪ ι} (hσ : IsNearestNeighborEmbedding x z σ) :
    dist (x (σ 0)) z = Finset.univ.inf' ⟨σ 0, Finset.mem_univ _⟩ (fun i ↦ dist (x i) z) := by
  have : Nonempty ι := ⟨σ 0⟩
  rw [hσ.dist_eq_orderStatistic 0]
  exact PaperLib.Fintype.orderStatistic_zero (fun i ↦ dist (x i) z)
end FiniteExistenceAndOrderStatistic

section RadialKernelSimilarity
variable {α ι : Type*} [PseudoMetricSpace α] {m : ℕ}

/-- **Radial-kernel similarity characterization of ordered $m$-nearest-neighbor embeddings.**
For any radial profile $\varphi : \mathbb{R} \to \mathbb{R}$ strictly antitone on $[0, \infty)$,
$\sigma : \mathrm{Fin}\,m \hookrightarrow \iota$ is an ordered $m$-nearest-neighbor embedding for
$(x, z)$ if and only if $l \mapsto \varphi(d(x_{\sigma(l)}, z))$ is antitone and no unselected point
has strictly larger $\varphi$-similarity to $z$ than any selected point. -/
theorem isNearestNeighborEmbedding_iff_radialKernel {φ : ℝ → ℝ}
    (hφ : StrictAntiOn φ (Set.Ici 0)) (x : ι → α) (z : α) (σ : Fin m ↪ ι) :
    IsNearestNeighborEmbedding x z σ ↔
      Antitone (fun l : Fin m ↦ φ (dist (x (σ l)) z)) ∧
        ∀ (l : Fin m) (j : ι), j ∉ Set.range σ → φ (dist (x j) z) ≤ φ (dist (x (σ l)) z) := by
  have hmem : ∀ i : ι, dist (x i) z ∈ Set.Ici (0 : ℝ) := fun _ ↦ dist_nonneg
  rw [isNearestNeighborEmbedding_iff]
  refine and_congr
    ⟨fun hm l₁ l₂ hl ↦ (hφ.le_iff_ge (hmem _) (hmem _)).mpr (hm hl),
      fun ha l₁ l₂ hl ↦ (hφ.le_iff_ge (hmem _) (hmem _)).mp (ha hl)⟩ ?_
  exact forall_congr' fun l ↦ forall_congr' fun j ↦
    imp_congr_right fun _ ↦ (hφ.le_iff_ge (hmem j) (hmem (σ l))).symm

private lemma strictAntiOn_squaredExp {σOutSq σInSq : ℝ} (hOut : 0 < σOutSq) (hIn : 0 < σInSq) :
    StrictAntiOn (fun r : ℝ ↦ σOutSq * Real.exp (-(r ^ 2 / σInSq))) (Set.Ici 0) :=
  fun _ hr₁ _ _ hr ↦ mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right
      (pow_lt_pow_left₀ hr hr₁ (by decide)) hIn))) hOut

/-- **Squared-exponential covariance similarity equivalence.** For positive output variance
$\sigma_{\mathrm{out}}^2 > 0$ and positive squared lengthscale $\sigma_{\mathrm{in}}^2 > 0$,
ordered $m$-nearest-neighbor selection coincides with selecting the $m$ points maximizing the
squared-exponential kernel $\sigma_{\mathrm{out}}^2 \exp(-d(x_i, z)^2 / \sigma_{\mathrm{in}}^2)$
in nonincreasing order of similarity. -/
theorem isNearestNeighborEmbedding_iff_squaredExp {σOutSq σInSq : ℝ}
    (hOut : 0 < σOutSq) (hIn : 0 < σInSq) (x : ι → α) (z : α) (σ : Fin m ↪ ι) :
    IsNearestNeighborEmbedding x z σ ↔
      Antitone (fun l : Fin m ↦ σOutSq * Real.exp (-(dist (x (σ l)) z ^ 2 / σInSq))) ∧
        ∀ (l : Fin m) (j : ι), j ∉ Set.range σ →
          σOutSq * Real.exp (-(dist (x j) z ^ 2 / σInSq)) ≤
            σOutSq * Real.exp (-(dist (x (σ l)) z ^ 2 / σInSq)) :=
  isNearestNeighborEmbedding_iff_radialKernel (strictAntiOn_squaredExp hOut hIn) x z σ
end RadialKernelSimilarity

section KnnSmootherModule
variable {ι E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}

/-- Vector-valued weighted $m$-nearest-neighbor smoother
$\hat{m}_{\mathrm{NN}}(w, y, \sigma) = \sum_{l \in \mathrm{Fin}\,m} w_l \cdot y_{\sigma(l)}$. -/
def knnSmoother (w : Fin m → ℝ) (y : ι → E) (σ : Fin m ↪ ι) : E := ∑ l : Fin m, w l • y (σ l)

/-- Unfolding lemma for `knnSmoother`. -/
lemma knnSmoother_def (w : Fin m → ℝ) (y : ι → E) :
    knnSmoother w y = fun σ ↦ ∑ l : Fin m, w l • y (σ l) := rfl

/-- Pointwise evaluation of `knnSmoother`. -/
@[simp, grind =] lemma knnSmoother_apply (w : Fin m → ℝ) (y : ι → E) (σ : Fin m ↪ ι) :
    knnSmoother w y σ = ∑ l : Fin m, w l • y (σ l) := rfl

/-- At $m = 0$, `knnSmoother` evaluates to $0$. -/
@[grind =] theorem knnSmoother_zero (w : Fin 0 → ℝ) (y : ι → E) (σ : Fin 0 ↪ ι) :
    knnSmoother w y σ = 0 := by simp

/-- Composing the selection embedding $\sigma$ with an embedding $f : \iota' \hookrightarrow \iota$
evaluates `knnSmoother` against $y \circ f$. -/
theorem knnSmoother_trans {ι' : Type*} (f : ι' ↪ ι) (w : Fin m → ℝ) (y : ι → E)
    (σ : Fin m ↪ ι') : knnSmoother w y (σ.trans f) = knnSmoother w (y ∘ f) σ := rfl

/-- Reindexing targets and the selection embedding along an equivalence $e : \iota' \simeq \iota$
preserves `knnSmoother`. -/
theorem knnSmoother_trans_equiv {ι' : Type*} (e : ι' ≃ ι) (w : Fin m → ℝ) (y : ι → E)
    (σ : Fin m ↪ ι') : knnSmoother w y (σ.trans e.toEmbedding) = knnSmoother w (y ∘ e) σ := rfl

/-- `knnSmoother` applied to a constant target $c \in E$ scales $c$ by $\sum_l w_l$. -/
theorem knnSmoother_const (w : Fin m → ℝ) (c : E) (σ : Fin m ↪ ι) :
    knnSmoother w (fun _ ↦ c) σ = (∑ l : Fin m, w l) • c := by
  rw [knnSmoother_apply, Finset.sum_smul]

/-- When $\sum_l w_l = 1$, `knnSmoother` reproduces every constant target $c \in E$. -/
theorem knnSmoother_const_of_sum_eq_one {w : Fin m → ℝ} (hw : ∑ l : Fin m, w l = 1)
    (c : E) (σ : Fin m ↪ ι) : knnSmoother w (fun _ ↦ c) σ = c := by
  rw [knnSmoother_const, hw, one_smul]

/-- Additivity of `knnSmoother` in the target vector $y$. -/
theorem knnSmoother_add (w : Fin m → ℝ) (y₁ y₂ : ι → E) (σ : Fin m ↪ ι) :
    knnSmoother w (fun i ↦ y₁ i + y₂ i) σ = knnSmoother w y₁ σ + knnSmoother w y₂ σ := by
  simp only [knnSmoother_apply, smul_add, Finset.sum_add_distrib]

/-- Real scalar homogeneity of `knnSmoother` in the target vector $y$. -/
theorem knnSmoother_smul (w : Fin m → ℝ) (a : ℝ) (y : ι → E) (σ : Fin m ↪ ι) :
    knnSmoother w (fun i ↦ a • y i) σ = a • knnSmoother w y σ := by
  rw [knnSmoother_apply, knnSmoother_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ smul_comm (w l) a (y (σ l))

/-- Constant-shift equivariance of `knnSmoother` whenever $\sum_l w_l = 1$. -/
theorem knnSmoother_add_const {w : Fin m → ℝ} (hw : ∑ l : Fin m, w l = 1)
    (y : ι → E) (c : E) (σ : Fin m ↪ ι) :
    knnSmoother w (fun i ↦ y i + c) σ = knnSmoother w y σ + c := by
  rw [knnSmoother_add, knnSmoother_const_of_sum_eq_one hw]
end KnnSmootherModule
end ProbabilityTheory

namespace LinearMap
/-- Every $\mathbb{R}$-linear map $T : E \to_{\mathbb{R}} F$ commutes with
`ProbabilityTheory.knnSmoother`. -/
theorem map_knnSmoother {ι E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {m : ℕ} (T : E →ₗ[ℝ] F) (w : Fin m → ℝ) (y : ι → E)
    (σ : Fin m ↪ ι) :
    T (ProbabilityTheory.knnSmoother w y σ) = ProbabilityTheory.knnSmoother w (T ∘ y) σ := by
  simp only [ProbabilityTheory.knnSmoother_apply, map_sum, LinearMap.map_smul, Function.comp_apply]
end LinearMap

namespace ProbabilityTheory
section KnnSmootherUniform
variable {ι E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}

/-- Vector-valued uniform $m$-nearest-neighbor smoother
$\bar{m}_{\mathrm{NN}}(y, \sigma) = m^{-1} \sum_{l \in \mathrm{Fin}\,m} y_{\sigma(l)}$
(totalized to $0 \in E$ when $m = 0$). -/
noncomputable def uniformKnnSmoother (y : ι → E) (σ : Fin m ↪ ι) : E :=
  (m : ℝ)⁻¹ • ∑ l : Fin m, y (σ l)

/-- Unfolding lemma for `uniformKnnSmoother`. -/
lemma uniformKnnSmoother_def (y : ι → E) :
    uniformKnnSmoother (m := m) y = fun σ ↦ (m : ℝ)⁻¹ • ∑ l : Fin m, y (σ l) := rfl

/-- Pointwise evaluation of `uniformKnnSmoother`. -/
@[simp, grind =] lemma uniformKnnSmoother_apply (y : ι → E) (σ : Fin m ↪ ι) :
    uniformKnnSmoother y σ = (m : ℝ)⁻¹ • ∑ l : Fin m, y (σ l) := rfl

/-- Explicit boundary guard: at $m = 0$, `uniformKnnSmoother` evaluates to $0$. -/
@[grind =] theorem uniformKnnSmoother_zero (y : ι → E) (σ : Fin 0 ↪ ι) :
    uniformKnnSmoother y σ = 0 := by simp

/-- `uniformKnnSmoother` agrees with `knnSmoother` under constant weight $m^{-1}$ for every
$m \in \mathbb{N}$ (including $m = 0$). -/
theorem uniformKnnSmoother_eq_knnSmoother (y : ι → E) (σ : Fin m ↪ ι) :
    uniformKnnSmoother y σ = knnSmoother (fun _ ↦ (m : ℝ)⁻¹) y σ := by
  rw [uniformKnnSmoother_apply, knnSmoother_apply, Finset.smul_sum]

private lemma sum_const_inv_eq_one {m : ℕ} (hm : 0 < m) : ∑ _ : Fin m, (m : ℝ)⁻¹ = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp [hm_ne]

/-- Composing the selection embedding $\sigma$ with an embedding $f : \iota' \hookrightarrow \iota$
evaluates `uniformKnnSmoother` against $y \circ f$. -/
theorem uniformKnnSmoother_trans {ι' : Type*} (f : ι' ↪ ι) (y : ι → E) (σ : Fin m ↪ ι') :
    uniformKnnSmoother y (σ.trans f) = uniformKnnSmoother (y ∘ f) σ := rfl

/-- Reindexing targets and the selection embedding along an equivalence $e : \iota' \simeq \iota$
preserves `uniformKnnSmoother`. -/
theorem uniformKnnSmoother_trans_equiv {ι' : Type*} (e : ι' ≃ ι) (y : ι → E) (σ : Fin m ↪ ι') :
    uniformKnnSmoother y (σ.trans e.toEmbedding) = uniformKnnSmoother (y ∘ e) σ := rfl
end KnnSmootherUniform
end ProbabilityTheory

namespace LinearMap
/-- Every $\mathbb{R}$-linear map $T : E \to_{\mathbb{R}} F$ commutes with
`ProbabilityTheory.uniformKnnSmoother`. -/
theorem map_uniformKnnSmoother {ι E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {m : ℕ} (T : E →ₗ[ℝ] F) (y : ι → E) (σ : Fin m ↪ ι) :
    T (ProbabilityTheory.uniformKnnSmoother y σ) =
      ProbabilityTheory.uniformKnnSmoother (T ∘ y) σ := by
  rw [ProbabilityTheory.uniformKnnSmoother_eq_knnSmoother, T.map_knnSmoother,
    ← ProbabilityTheory.uniformKnnSmoother_eq_knnSmoother]
end LinearMap

namespace ProbabilityTheory
section KnnSmootherConst
variable {ι E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
/-- For $0 < m$, `uniformKnnSmoother` reproduces every constant target $c \in E$. -/
theorem uniformKnnSmoother_const (hm : 0 < m) (c : E) (σ : Fin m ↪ ι) :
    uniformKnnSmoother (fun _ ↦ c) σ = c := by
  rw [uniformKnnSmoother_eq_knnSmoother, knnSmoother_const_of_sum_eq_one (sum_const_inv_eq_one hm)]

/-- For $0 < m$, `uniformKnnSmoother` is equivariant under constant target shifts $y_i + c$. -/
theorem uniformKnnSmoother_add_const (hm : 0 < m) (y : ι → E) (c : E) (σ : Fin m ↪ ι) :
    uniformKnnSmoother (fun i ↦ y i + c) σ = uniformKnnSmoother y σ + c := by
  rw [uniformKnnSmoother_eq_knnSmoother, uniformKnnSmoother_eq_knnSmoother,
    knnSmoother_add_const (sum_const_inv_eq_one hm)]

/-- At $m = 0$, shift equivariance of `uniformKnnSmoother` fails for every $c \ne 0$. -/
theorem uniformKnnSmoother_zero_add_const_ne (y : ι → E) {c : E} (hc : c ≠ 0) (σ : Fin 0 ↪ ι) :
    uniformKnnSmoother (fun i ↦ y i + c) σ ≠ uniformKnnSmoother y σ + c := by
  rw [uniformKnnSmoother_zero, uniformKnnSmoother_zero, zero_add]; exact hc.symm

/-- Special case $m = 1$: `knnSmoother` evaluates to $w_0 \cdot y_{\sigma(0)}$. -/
theorem knnSmoother_fin_one (w : Fin 1 → ℝ) (y : ι → E) (σ : Fin 1 ↪ ι) :
    knnSmoother w y σ = w 0 • y (σ 0) := by simp

/-- Special case $m = 1$ with unit weight sum: `knnSmoother` evaluates to $y_{\sigma(0)}$. -/
theorem knnSmoother_fin_one_of_sum_eq_one {w : Fin 1 → ℝ} (hw : ∑ l : Fin 1, w l = 1)
    (y : ι → E) (σ : Fin 1 ↪ ι) : knnSmoother w y σ = y (σ 0) := by
  have hw0 : w 0 = 1 := by simpa using hw
  rw [knnSmoother_fin_one, hw0, one_smul]

/-- Special case $m = 1$: `uniformKnnSmoother` evaluates directly to $y_{\sigma(0)}$. -/
theorem uniformKnnSmoother_fin_one (y : ι → E) (σ : Fin 1 ↪ ι) :
    uniformKnnSmoother y σ = y (σ 0) := by simp

/-- For a $1$-nearest-neighbor embedding $\sigma : \mathrm{Fin}\,1 \hookrightarrow \iota$,
`uniformKnnSmoother y σ` equals $y_{\sigma(0)}$, where $x_{\sigma(0)}$ globally minimizes
$d(x_i, z)$ over all $i \in \iota$. -/
theorem uniformKnnSmoother_fin_one_and_dist_le {α : Type*} [PseudoMetricSpace α]
    {x : ι → α} {z : α} {σ : Fin 1 ↪ ι} (hσ : IsNearestNeighborEmbedding x z σ) (y : ι → E) :
    uniformKnnSmoother y σ = y (σ 0) ∧ ∀ i : ι, dist (x (σ 0)) z ≤ dist (x i) z :=
  ⟨uniformKnnSmoother_fin_one y σ, hσ.dist_zero_le⟩
end KnnSmootherConst

section ScalarBridge
variable {ι : Type*} {m : ℕ}

/-- When $E = \mathbb{R}$, `knnSmoother` coincides with `ProbabilityTheory.linearSmoother` applied
to the selected response tuple $y \circ \sigma$. -/
theorem knnSmoother_eq_linearSmoother (w : Fin m → ℝ) (y : ι → ℝ) (σ : Fin m ↪ ι) :
    knnSmoother w y σ = linearSmoother w (y ∘ σ) := by simp [smul_eq_mul]

/-- When $E = \mathbb{R}$, `uniformKnnSmoother` coincides with `ProbabilityTheory.linearSmoother`
with constant weight $m^{-1}$ applied to $y \circ \sigma$. -/
theorem uniformKnnSmoother_eq_linearSmoother (y : ι → ℝ) (σ : Fin m ↪ ι) :
    uniformKnnSmoother y σ = linearSmoother (fun _ ↦ (m : ℝ)⁻¹) (y ∘ σ) := by
  rw [uniformKnnSmoother_eq_knnSmoother, knnSmoother_eq_linearSmoother]

/-- Lower range bound for `knnSmoother` under convex weights ($w_l \ge 0, \sum_l w_l = 1$). -/
theorem le_knnSmoother {w : Fin m → ℝ} {y : ι → ℝ} {σ : Fin m ↪ ι} {a : ℝ}
    (hw_nonneg : ∀ l, 0 ≤ w l) (hw_sum : ∑ l, w l = 1) (ha : ∀ l, a ≤ y (σ l)) :
    a ≤ knnSmoother w y σ := by
  rw [← knnSmoother_const_of_sum_eq_one hw_sum a σ, knnSmoother_apply, knnSmoother_apply]
  exact Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (ha l) (hw_nonneg l)

/-- Upper range bound for `knnSmoother` under convex weights ($w_l \ge 0, \sum_l w_l = 1$). -/
theorem knnSmoother_le {w : Fin m → ℝ} {y : ι → ℝ} {σ : Fin m ↪ ι} {b : ℝ}
    (hw_nonneg : ∀ l, 0 ≤ w l) (hw_sum : ∑ l, w l = 1) (hb : ∀ l, y (σ l) ≤ b) :
    knnSmoother w y σ ≤ b := by
  rw [← knnSmoother_const_of_sum_eq_one hw_sum b σ, knnSmoother_apply, knnSmoother_apply]
  exact Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hb l) (hw_nonneg l)
end ScalarBridge

section LipschitzBounds
variable {α ι E : Type*} [PseudoMetricSpace α] [SeminormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
/-- **Deterministic Lipschitz error bound for vector-valued weighted $m$-NN smoothers.**
If $\sum_l w_l = 1$, $f : \alpha \to E$ satisfies $\|f(u) - f(z)\| \le L\,d(u, z)$ for all
$u \in \alpha$, and $y_i = f(x_i)$, then
$\|\hat{m}_{\mathrm{NN}}(w, y, \sigma) - f(z)\| \le L \sum_l |w_l|\,d(x_{\sigma(l)}, z)$. -/
theorem norm_knnSmoother_sub_le_of_lipschitz {x : ι → α} {z : α} (σ : Fin m ↪ ι)
    {w : Fin m → ℝ} (hw_sum : ∑ l : Fin m, w l = 1) {f : α → E} {y : ι → E} {L : ℝ}
    (hf : ∀ u : α, ‖f u - f z‖ ≤ L * dist u z) (hy : ∀ i : ι, y i = f (x i)) :
    ‖knnSmoother w y σ - f z‖ ≤ L * ∑ l : Fin m, |w l| * dist (x (σ l)) z := by
  have hdiff : knnSmoother w y σ - f z = ∑ l : Fin m, w l • (f (x (σ l)) - f z) := by
    calc
      knnSmoother w y σ - f z
          = (∑ l : Fin m, w l • f (x (σ l))) - (∑ l : Fin m, w l) • f z := by
            rw [knnSmoother_apply, hw_sum, one_smul]
            exact congrArg (· - f z) (Finset.sum_congr rfl fun l _ ↦ by rw [hy (σ l)])
      _ = ∑ l : Fin m, w l • (f (x (σ l)) - f z) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun l _ ↦ (smul_sub (w l) (f (x (σ l))) (f z)).symm
  rw [hdiff, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hf (x (σ l))) (abs_nonneg (w l))).trans_eq
    (mul_left_comm |w l| L (dist (x (σ l)) z))

/-- Nonnegative-weight specialization of `norm_knnSmoother_sub_le_of_lipschitz`. -/
theorem norm_knnSmoother_sub_le_of_lipschitz_nonneg {x : ι → α} {z : α} (σ : Fin m ↪ ι)
    {w : Fin m → ℝ} (hw_nonneg : ∀ l : Fin m, 0 ≤ w l) (hw_sum : ∑ l : Fin m, w l = 1)
    {f : α → E} {y : ι → E} {L : ℝ} (hf : ∀ u : α, ‖f u - f z‖ ≤ L * dist u z)
    (hy : ∀ i : ι, y i = f (x i)) :
    ‖knnSmoother w y σ - f z‖ ≤ L * ∑ l : Fin m, w l * dist (x (σ l)) z := by
  refine (norm_knnSmoother_sub_le_of_lipschitz σ hw_sum hf hy).trans_eq ?_
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [abs_of_nonneg (hw_nonneg l)]

/-- **Order-statistic Lipschitz error bound for convex-weight $m$-NN smoothers.**
On a finite index type $\iota$, for $0 < m$, an ordered $m$-nearest-neighbor embedding $\sigma$,
and weights satisfying $w_l \ge 0$ and $\sum_l w_l = 1$, $\|\hat{m}_{\mathrm{NN}}(w, y, \sigma) -
f(z)\|$ is bounded by $L$ times the $(m - 1)$-th order statistic of $i \mapsto d(x_i, z)$. -/
theorem norm_knnSmoother_sub_le_orderStatistic_of_lipschitz [Fintype ι]
    (hm : 0 < m) {x : ι → α} {z : α} {σ : Fin m ↪ ι} (hσ : IsNearestNeighborEmbedding x z σ)
    {w : Fin m → ℝ} (hw_nonneg : ∀ l : Fin m, 0 ≤ w l) (hw_sum : ∑ l : Fin m, w l = 1)
    {f : α → E} {y : ι → E} {L : ℝ} (hf : ∀ u : α, ‖f u - f z‖ ≤ L * dist u z)
    (hy : ∀ i : ι, y i = f (x i)) :
    ‖knnSmoother w y σ - f z‖ ≤
      L * PaperLib.Fintype.orderStatistic
        ⟨m - 1, lt_of_lt_of_le (Nat.sub_lt hm Nat.one_pos) hσ.le_card⟩
        (fun i ↦ dist (x i) z) := by
  let lmax : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hbase := norm_knnSmoother_sub_le_of_lipschitz_nonneg σ hw_nonneg hw_sum hf hy
  by_cases hL : 0 ≤ L
  · refine hbase.trans ?_
    have hsum_le : ∑ l : Fin m, w l * dist (x (σ l)) z ≤ dist (x (σ lmax)) z := by
      calc
        ∑ l : Fin m, w l * dist (x (σ l)) z
            ≤ ∑ l : Fin m, w l * dist (x (σ lmax)) z :=
              Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
                (hσ.monotone_dist (Fin.le_def.mpr (Nat.le_sub_one_of_lt l.2))) (hw_nonneg l)
        _ = dist (x (σ lmax)) z := by rw [← Finset.sum_mul, hw_sum, one_mul]
    rw [← hσ.dist_eq_orderStatistic lmax]
    exact mul_le_mul_of_nonneg_left hsum_le hL
  · rw [not_le] at hL
    have hdist_zero : ∀ u : α, dist u z = 0 := fun u ↦ by
      by_contra hne
      have hpos : 0 < dist u z := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
      linarith [norm_nonneg (f u - f z), hf u, mul_neg_of_neg_of_pos hL hpos]
    exact hbase.trans (by simp [hdist_zero])

/-- **Order-statistic Lipschitz error bound for `uniformKnnSmoother`.**
For $0 < m$ and an ordered $m$-nearest-neighbor embedding $\sigma$,
$\|\bar{m}_{\mathrm{NN}}(y, \sigma) - f(z)\|$ is bounded by $L$ times the $(m - 1)$-th order
statistic of $i \mapsto d(x_i, z)$. -/
theorem norm_uniformKnnSmoother_sub_le_orderStatistic_of_lipschitz [Fintype ι]
    (hm : 0 < m) {x : ι → α} {z : α} {σ : Fin m ↪ ι}
    (hσ : IsNearestNeighborEmbedding x z σ) {f : α → E} {y : ι → E} {L : ℝ}
    (hf : ∀ u : α, ‖f u - f z‖ ≤ L * dist u z) (hy : ∀ i : ι, y i = f (x i)) :
    ‖uniformKnnSmoother y σ - f z‖ ≤
      L * PaperLib.Fintype.orderStatistic
        ⟨m - 1, lt_of_lt_of_le (Nat.sub_lt hm Nat.one_pos) hσ.le_card⟩
        (fun i ↦ dist (x i) z) := by
  rw [uniformKnnSmoother_eq_knnSmoother]
  exact norm_knnSmoother_sub_le_orderStatistic_of_lipschitz hm hσ
    (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg m)) (sum_const_inv_eq_one hm) hf hy
end LipschitzBounds

section Witnesses

/-- Concrete positive witness on $\mathbb{R}$: for $x = (4, 0, 1)$ around $z = 0$, the successor
embedding $0 \mapsto 1, 1 \mapsto 2$ is an ordered $2$-nearest-neighbor embedding. -/
theorem isNearestNeighborEmbedding_fin3_witness :
    IsNearestNeighborEmbedding (![4, 0, 1] : Fin 3 → ℝ) 0 (Fin.succEmb 2) := by
  rw [isNearestNeighborEmbedding_iff]
  refine ⟨fun l₁ l₂ hl ↦ ?_, fun l j hj ↦ ?_⟩
  · fin_cases l₁ <;> fin_cases l₂ <;> simp_all
  · fin_cases j
    · fin_cases l <;> norm_num
    · exact absurd ⟨0, rfl⟩ hj
    · exact absurd ⟨1, rfl⟩ hj

/-- Concrete negative witness violating unselected separation: for $x = (4, 0, 1)$ around $z = 0$,
$0 \mapsto 1, 1 \mapsto 0$ omits the closer index $2$ ($|1 - 0| = 1 < 4 = |4 - 0|$). -/
theorem not_isNearestNeighborEmbedding_fin3_unselected :
    ¬ IsNearestNeighborEmbedding (![4, 0, 1] : Fin 3 → ℝ) 0
      ((Fin.castLEEmb (by decide : 2 ≤ 3)).trans (Equiv.swap (0 : Fin 3) 1).toEmbedding) := by
  intro h
  have hj : (2 : Fin 3) ∉ Set.range ((Fin.castLEEmb (by decide : 2 ≤ 3)).trans
      (Equiv.swap (0 : Fin 3) 1).toEmbedding) := by
    rintro ⟨l, hl⟩; fin_cases l <;> revert hl <;> decide
  have hle := h.dist_le_of_notMem_range 1 hj; norm_num [Real.dist_eq] at hle

/-- Concrete negative witness violating distance monotonicity while satisfying unselected
separation: for $x = (4, 0, 1)$ around $z = 0$, $0 \mapsto 2, 1 \mapsto 1$ selects $\{1, 2\}$ in
strictly decreasing distance order ($1 > 0$). -/
theorem not_isNearestNeighborEmbedding_fin3_unsorted :
    ¬ IsNearestNeighborEmbedding (![4, 0, 1] : Fin 3 → ℝ) 0
      ((Equiv.swap (0 : Fin 2) 1).toEmbedding.trans (Fin.succEmb 2)) := by
  intro h
  have hle := h.monotone_dist (show (0 : Fin 2) ≤ 1 by decide); norm_num [Real.dist_eq] at hle

/-- Positive witness for `IsNearestNeighborEmbedding` on $\mathrm{Fin}\,3 \to \mathbb{R}$. -/
theorem exists_nontrivial_isNearestNeighborEmbedding :
    ∃ (x : Fin 3 → ℝ) (z : ℝ) (σ : Fin 2 ↪ Fin 3), IsNearestNeighborEmbedding x z σ :=
  ⟨![4, 0, 1], 0, Fin.succEmb 2, isNearestNeighborEmbedding_fin3_witness⟩

/-- Negative witness for `IsNearestNeighborEmbedding` on $\mathrm{Fin}\,3 \to \mathbb{R}$. -/
theorem exists_nontrivial_not_isNearestNeighborEmbedding :
    ∃ (x : Fin 3 → ℝ) (z : ℝ) (σ : Fin 2 ↪ Fin 3), ¬ IsNearestNeighborEmbedding x z σ :=
  ⟨![4, 0, 1], 0, (Fin.castLEEmb (by decide : 2 ≤ 3)).trans (Equiv.swap (0 : Fin 3) 1).toEmbedding,
    not_isNearestNeighborEmbedding_fin3_unselected⟩

/-- **Explicit local-smoothing degradation witness on $\mathbb{R}$.**
For $f = \mathrm{id}$ on $x = (0, 1, 4)$ around $z = 0$, the canonical $1$-NN and $3$-NN embeddings
$\sigma_1, \sigma_3$ satisfy $|\bar{m}_{\mathrm{NN}}(f \circ x, \sigma_1) - f(0)| = 0 < 5 / 3 =
|\bar{m}_{\mathrm{NN}}(f \circ x, \sigma_3) - f(0)|$. -/
theorem uniformKnnSmoother_degradation_witness :
    let x : Fin 3 → ℝ := ![0, 1, 4]
    let z : ℝ := 0
    let f : ℝ → ℝ := id
    let σ₁ : Fin 1 ↪ Fin 3 := nearestNeighborEmbedding (by decide) x z
    let σ₃ : Fin 3 ↪ Fin 3 := nearestNeighborEmbedding (by decide) x z
    |uniformKnnSmoother (f ∘ x) σ₁ - f z| = 0 ∧
      |uniformKnnSmoother (f ∘ x) σ₃ - f z| = 5 / 3 ∧
      |uniformKnnSmoother (f ∘ x) σ₁ - f z| < |uniformKnnSmoother (f ∘ x) σ₃ - f z| := by
  intro x z f σ₁ σ₃
  have hinj : Function.Injective (fun i : Fin 3 ↦ dist (x i) z) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    all_goals first | rfl | norm_num [x, z, Real.dist_eq] at hij
  have h1 : IsNearestNeighborEmbedding x z (Fin.castLEEmb (by decide : 1 ≤ 3)) := by
    rw [isNearestNeighborEmbedding_iff]
    refine ⟨fun l₁ l₂ _ ↦ by fin_cases l₁; fin_cases l₂; rfl, fun l j hj ↦ ?_⟩
    fin_cases l; fin_cases j
    · exact absurd ⟨0, rfl⟩ hj
    · norm_num [x, z, Real.dist_eq]
    · norm_num [x, z, Real.dist_eq]
  have h3 : IsNearestNeighborEmbedding x z (Function.Embedding.refl (Fin 3)) := by
    rw [isNearestNeighborEmbedding_iff]
    refine ⟨fun l₁ l₂ hl ↦ ?_, fun _ j hj ↦ absurd ⟨j, rfl⟩ hj⟩
    fin_cases l₁ <;> fin_cases l₂ <;> simp_all [x, z]
  have hσ₁_eq : σ₁ = Fin.castLEEmb (by decide : 1 ≤ 3) :=
    (isNearestNeighborEmbedding_nearestNeighborEmbedding (by decide) x z).eq_of_injective_dist
      hinj h1
  have hσ₃_eq : σ₃ = Function.Embedding.refl (Fin 3) :=
    (isNearestNeighborEmbedding_nearestNeighborEmbedding (by decide) x z).eq_of_injective_dist
      hinj h3
  have herr₁ : |uniformKnnSmoother (f ∘ x) σ₁ - f z| = 0 := by
    rw [hσ₁_eq, uniformKnnSmoother_fin_one]; norm_num [x, z, f]
  have herr₃ : |uniformKnnSmoother (f ∘ x) σ₃ - f z| = 5 / 3 := by
    rw [hσ₃_eq, uniformKnnSmoother_apply, Fin.sum_univ_three]; norm_num [x, z, f]
  exact ⟨herr₁, herr₃, by linarith⟩

/-- Existential witness that increasing neighborhood size $m$ from $1$ to $3$ can strictly degrade
uniform-weight $m$-nearest-neighbor regression accuracy on $\mathbb{R}$. -/
theorem exists_uniformKnnSmoother_degradation :
    ∃ (x : Fin 3 → ℝ) (z : ℝ) (σ₁ : Fin 1 ↪ Fin 3) (σ₃ : Fin 3 ↪ Fin 3),
      IsNearestNeighborEmbedding x z σ₁ ∧ IsNearestNeighborEmbedding x z σ₃ ∧
        |uniformKnnSmoother (id ∘ x) σ₁ - id z| < |uniformKnnSmoother (id ∘ x) σ₃ - id z| := by
  let x : Fin 3 → ℝ := ![0, 1, 4]
  exact ⟨x, 0, nearestNeighborEmbedding (by decide) x 0, nearestNeighborEmbedding (by decide) x 0,
    isNearestNeighborEmbedding_nearestNeighborEmbedding (by decide) x 0,
    isNearestNeighborEmbedding_nearestNeighborEmbedding (by decide) x 0,
    uniformKnnSmoother_degradation_witness.2.2⟩
end Witnesses
end ProbabilityTheory
