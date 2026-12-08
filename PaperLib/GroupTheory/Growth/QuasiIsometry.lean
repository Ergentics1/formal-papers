module

public import PaperLib.GroupTheory.Growth.Basic

import Mathlib.Geometry.Group.Growth.QuotientInter
import TauCeti.GroupTheory.Schreier
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Quasi-Isometry Invariance, Finite-Index Subgroups, and Low-Degree Word Growth

Functoriality of word-ball growth (`Group.wordGrowth`) under quasi-isometric embeddings between
group word-metric spaces (`Group.WithWordDist`), invariance of growth equivalence
(`Group.GrowthEquiv`) and all four group growth regimes (`Group.HasPolynomialGrowth`,
`Group.HasSubexponentialGrowth`, `Group.HasIntermediateGrowth`, `Group.HasExponentialGrowth`) under
quasi-isometries, finite-index subgroups, and abstract commensurability
(`Group.IsAbstractlyCommensurable`), quotient-subgroup word-ball cardinality bounds, finite-kernel
growth invariance, the characterization of degree-`0` word growth (finite groups), and linear word
growth for infinite virtually cyclic groups.

## Main declarations

* `Group.GrowthLe.of_isQuasiIsometricEmbedding_withWordDist`,
  `Group.GrowthEquiv.of_isQuasiIsometry_withWordDist`,
  `Group.GrowthEquiv.of_isQuasiIsometric_withWordDist`,
  `Group.hasPolynomialGrowth_iff_of_isQuasiIsometric_withWordDist`,
  `Group.hasSubexponentialGrowth_iff_of_isQuasiIsometric_withWordDist`,
  `Group.hasExponentialGrowth_iff_of_isQuasiIsometric_withWordDist`,
  `Group.hasIntermediateGrowth_iff_of_isQuasiIsometric_withWordDist`: coarse monotonicity and
  quasi-isometry invariance of word growth and all four growth regimes.
* `Group.growthLe_wordGrowth_subgroup`, `Group.HasPolynomialGrowth.subgroup`,
  `Group.HasSubexponentialGrowth.subgroup`, `Group.HasExponentialGrowth.of_subgroup`,
  `Group.growthEquiv_wordGrowth_of_finiteIndex`, `Group.hasPolynomialGrowth_iff_of_finiteIndex`,
  `Group.hasSubexponentialGrowth_iff_of_finiteIndex`,
  `Group.hasExponentialGrowth_iff_of_finiteIndex`,
  `Group.hasIntermediateGrowth_iff_of_finiteIndex`,
  `Group.IsAbstractlyCommensurable.hasPolynomialGrowth_iff`,
  `Group.IsAbstractlyCommensurable.hasSubexponentialGrowth_iff`,
  `Group.IsAbstractlyCommensurable.hasExponentialGrowth_iff`,
  `Group.IsAbstractlyCommensurable.hasIntermediateGrowth_iff`: subgroup monotonicity, Schreier
  finite-index growth equivalence, and abstract commensurability invariance.
* `Group.wordBall_image`, `Group.inv_wordBall`, `Group.wordGrowth_map_mulEquiv`,
  `Group.wordGrowth_quotient_mul_card_inter_le`,
  `Group.wordGrowth_le_wordGrowth_quotient_mul_card_inter_two_mul`,
  `Group.growthEquiv_wordGrowth_quotient_of_finite`,
  `Group.finite_iff_exists_wordGrowth_le`, `Group.finite_iff_growthEquiv_one`,
  `Group.growthLe_id_wordGrowth_of_infinite`, `Group.wordGrowth_multiplicative_int_singleton`,
  `Group.growthEquiv_wordGrowth_int_singleton`,
  `Group.growthEquiv_wordGrowth_of_isVirtuallyCyclic_of_infinite`,
  `Group.growthEquiv_wordGrowth_dihedralGroup_zero`,
  `Group.closure_dihedralGroup_zero_sr_pair`,
  `Group.growthEquiv_wordGrowth_dihedralGroup_zero_sr`: quotient-subgroup bounds, finite-kernel
  extensions, exact characterization of degree-`0` growth (finite groups), linear lower bounds for
  infinite groups, and linear word growth for infinite virtually cyclic groups (including
  `DihedralGroup 0`).
-/

public section

open scoped Finset Pointwise

namespace Group

/-! ### Coarse Monotonicity and Quasi-Isometry Invariance of Word Growth -/

section QuasiIsometryInvariance

private lemma hasPolynomialGrowth_of_growthLe_wordGrowth {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {S₁ : Finset G₁} {S₂ : Finset G₂} (hS₁ : Subgroup.closure (S₁ : Set G₁) = ⊤)
    (hS₂ : Subgroup.closure (S₂ : Set G₂) = ⊤) (hle : GrowthLe (wordGrowth S₁) (wordGrowth S₂))
    [h₂ : HasPolynomialGrowth G₂] : HasPolynomialGrowth G₁ := by
  obtain ⟨d, hd⟩ := (hasPolynomialGrowth_iff.mp h₂).2 S₂ hS₂
  exact hasPolynomialGrowth_iff_exists.mpr ⟨S₁, hS₁, d, hle.trans hd⟩

private lemma hasSubexponentialGrowth_of_growthLe_wordGrowth {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {S₁ : Finset G₁} {S₂ : Finset G₂} (hS₁ : Subgroup.closure (S₁ : Set G₁) = ⊤)
    (hS₂ : Subgroup.closure (S₂ : Set G₂) = ⊤) (hle : GrowthLe (wordGrowth S₁) (wordGrowth S₂))
    [h₂ : HasSubexponentialGrowth G₂] : HasSubexponentialGrowth G₁ := by
  have hr₂ : growthRate S₂ = 1 := (hasSubexponentialGrowth_iff.mp h₂).2 S₂ hS₂
  exact hasSubexponentialGrowth_iff_exists.mpr ⟨S₁, hS₁, growthRate_eq_one_of_growthLe hle hr₂⟩

private lemma hasExponentialGrowth_of_growthLe_wordGrowth {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {S₁ : Finset G₁} {S₂ : Finset G₂} (hS₁ : Subgroup.closure (S₁ : Set G₁) = ⊤)
    (hS₂ : Subgroup.closure (S₂ : Set G₂) = ⊤) (hle : GrowthLe (wordGrowth S₁) (wordGrowth S₂))
    [h₁ : HasExponentialGrowth G₁] : HasExponentialGrowth G₂ := by
  have hlt₁ : 1 < growthRate S₁ := (hasExponentialGrowth_iff.mp h₁).2 S₁ hS₁
  have hpow : GrowthLe (fun n ↦ 2 ^ n) (wordGrowth S₂) :=
    (one_lt_growthRate_iff_growthLe_two_pow.mp hlt₁).trans hle
  exact hasExponentialGrowth_iff_exists.mpr
    ⟨S₂, hS₂, one_lt_growthRate_iff_growthLe_two_pow.mpr hpow⟩

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂] {S₁ : Finset G₁} {S₂ : Finset G₂}
  [hS₁ : Fact (Subgroup.closure (S₁ : Set G₁) = ⊤)]
  [hS₂ : Fact (Subgroup.closure (S₂ : Set G₂) = ⊤)]

/-- **Coarse monotonicity of word growth**: any $(L, C)$-quasi-isometric embedding between group
word-metric spaces `(G₁, d_{S₁}) → (G₂, d_{S₂})` induces
`GrowthLe (wordGrowth S₁) (wordGrowth S₂)`. -/
theorem GrowthLe.of_isQuasiIsometricEmbedding_withWordDist {L C : ℝ}
    {f : WithWordDist (S₁ : Set G₁) → WithWordDist (S₂ : Set G₂)}
    (hf : Metric.IsQuasiIsometricEmbedding L C f) :
    GrowthLe (wordGrowth S₁) (wordGrowth S₂) := by
  classical
  let g : G₁ → G₂ := fun x ↦ (f (.ofGroup x)).toGroup
  let y₀ : G₂ := g 1
  let φ : G₁ → G₂ := fun x ↦ y₀⁻¹ * g x
  let R : ℕ := ⌊L * C⌋₊
  let K : ℕ := ⌈L⌉₊ + ⌈C⌉₊ + 1
  have hL_pos : 0 < L := hf.pos
  have hC_nonneg : 0 ≤ C := hf.nonneg
  have hK1 : 1 ≤ K := Nat.le_add_left 1 _
  let M : ℕ := max (wordGrowth S₁ R) K
  refine growthLe_iff.mpr ⟨M, hK1.trans (le_max_right _ _), fun n hn ↦ ?_⟩
  have himg_sub : (wordBall S₁ n).image φ ⊆ wordBall S₂ (K * n) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hx_len : wordLength (S₁ : Set G₁) x ≤ n := (mem_wordBall_iff.mp hx).2
    have hhi := hf.dist_le (.ofGroup 1) (.ofGroup x)
    rw [dist_withWordDist, dist_withWordDist, WithWordDist.toGroup_ofGroup,
      WithWordDist.toGroup_ofGroup, wordDist_def, wordDist_def, inv_one, one_mul] at hhi
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hx_real : (wordLength (S₁ : Set G₁) x : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hx_len
    have h1 : L * (wordLength (S₁ : Set G₁) x : ℝ) ≤ (⌈L⌉₊ : ℝ) * (n : ℝ) :=
      mul_le_mul (Nat.le_ceil L) hx_real (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2 : C ≤ (⌈C⌉₊ : ℝ) * (n : ℝ) :=
      (Nat.le_ceil C).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hn_real)
    have hK_eq : ((K * n : ℕ) : ℝ) = ((⌈L⌉₊ : ℝ) + (⌈C⌉₊ : ℝ) + 1) * (n : ℝ) := by
      dsimp only [K]; push_cast; ring
    have hbound : (wordLength (S₂ : Set G₂) (φ x) : ℝ) ≤ ((K * n : ℕ) : ℝ) := by
      rw [hK_eq]; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact mem_wordBall_iff.mpr ⟨hS₂.out ▸ Subgroup.mem_top _, Nat.cast_le.mp hbound⟩
  have hfiber : ∀ y ∈ (wordBall S₁ n).image φ,
      #{x ∈ wordBall S₁ n | φ x = y} ≤ wordGrowth S₁ R := by
    intro y hy
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hy
    have hinj : Function.Injective (fun x : G₁ ↦ x₀⁻¹ * x) := mul_right_injective x₀⁻¹
    have hsub : ({x ∈ wordBall S₁ n | φ x = φ x₀}).image (fun x ↦ x₀⁻¹ * x) ⊆ wordBall S₁ R := by
      intro z hz
      obtain ⟨x, hx_f, rfl⟩ := Finset.mem_image.mp hz
      have hφ_eq : φ x = φ x₀ := (Finset.mem_filter.mp hx_f).2
      have hg_eq : g x = g x₀ := mul_left_cancel hφ_eq
      have hf_eq : f (.ofGroup x) = f (.ofGroup x₀) := WithWordDist.ext hg_eq
      have hlo := hf.le_dist (.ofGroup x₀) (.ofGroup x)
      rw [hf_eq, dist_self, dist_withWordDist, WithWordDist.toGroup_ofGroup,
        WithWordDist.toGroup_ofGroup, wordDist_def] at hlo
      have hstep : L⁻¹ * (wordLength (S₁ : Set G₁) (x₀⁻¹ * x) : ℝ) ≤ C := by linarith
      have hmul : (wordLength (S₁ : Set G₁) (x₀⁻¹ * x) : ℝ) ≤ L * C := by
        have h := mul_le_mul_of_nonneg_left hstep hL_pos.le
        rwa [mul_inv_cancel_left₀ hL_pos.ne'] at h
      exact mem_wordBall_iff.mpr ⟨hS₁.out ▸ Subgroup.mem_top _,
        Nat.le_floor_iff (mul_nonneg hL_pos.le hC_nonneg) |>.mpr hmul⟩
    rw [← card_wordBall, ← Finset.card_image_of_injective _ hinj]
    exact Finset.card_le_card hsub
  have hsum : wordGrowth S₁ n ≤ ((wordBall S₁ n).image φ).card * wordGrowth S₁ R := by
    rw [← card_wordBall, Finset.card_eq_sum_card_image φ]
    exact Finset.sum_le_card_nsmul _ _ _ hfiber
  have himg_card : ((wordBall S₁ n).image φ).card ≤ wordGrowth S₂ (K * n) := by
    rw [← card_wordBall]; exact Finset.card_le_card himg_sub
  calc wordGrowth S₁ n
      ≤ wordGrowth S₂ (K * n) * wordGrowth S₁ R :=
        hsum.trans (Nat.mul_le_mul_right _ himg_card)
    _ = wordGrowth S₁ R * wordGrowth S₂ (K * n) := Nat.mul_comm _ _
    _ ≤ M * wordGrowth S₂ (M * n) :=
        Nat.mul_le_mul (le_max_left _ _)
          (wordGrowth_mono (Nat.mul_le_mul_right n (le_max_right _ _)))

/-- Any $(L, C)$-quasi-isometry between group word-metric spaces induces `Group.GrowthEquiv`
between their word-growth functions. -/
theorem GrowthEquiv.of_isQuasiIsometry_withWordDist {L C : ℝ}
    {f : WithWordDist (S₁ : Set G₁) → WithWordDist (S₂ : Set G₂)}
    (hf : Metric.IsQuasiIsometry L C f) :
    GrowthEquiv (wordGrowth S₁) (wordGrowth S₂) := by
  obtain ⟨g, hg, -, -⟩ := hf.exists_quasiInverse
  exact growthEquiv_iff.mpr
    ⟨GrowthLe.of_isQuasiIsometricEmbedding_withWordDist hf.isQuasiIsometricEmbedding,
      GrowthLe.of_isQuasiIsometricEmbedding_withWordDist hg.isQuasiIsometricEmbedding⟩

/-- **Quasi-isometry invariance of word-growth equivalence**: if `(G₁, d_{S₁})` and `(G₂, d_{S₂})`
are quasi-isometric, then `wordGrowth S₁` and `wordGrowth S₂` are growth-equivalent. -/
theorem GrowthEquiv.of_isQuasiIsometric_withWordDist
    (hqi : Metric.IsQuasiIsometric (WithWordDist (S₁ : Set G₁)) (WithWordDist (S₂ : Set G₂))) :
    GrowthEquiv (wordGrowth S₁) (wordGrowth S₂) := by
  obtain ⟨L, C, f, hf⟩ := Metric.isQuasiIsometric_iff.mp hqi
  exact GrowthEquiv.of_isQuasiIsometry_withWordDist hf

/-- Polynomial word growth is invariant under quasi-isometry between group word-metric spaces. -/
theorem hasPolynomialGrowth_iff_of_isQuasiIsometric_withWordDist
    (hqi : Metric.IsQuasiIsometric (WithWordDist (S₁ : Set G₁)) (WithWordDist (S₂ : Set G₂))) :
    HasPolynomialGrowth G₁ ↔ HasPolynomialGrowth G₂ := by
  obtain ⟨h₁₂, h₂₁⟩ := growthEquiv_iff.mp (GrowthEquiv.of_isQuasiIsometric_withWordDist hqi)
  exact ⟨fun _ ↦ hasPolynomialGrowth_of_growthLe_wordGrowth hS₂.out hS₁.out h₂₁,
    fun _ ↦ hasPolynomialGrowth_of_growthLe_wordGrowth hS₁.out hS₂.out h₁₂⟩

/-- Subexponential word growth is invariant under quasi-isometry between group word-metric
spaces. -/
theorem hasSubexponentialGrowth_iff_of_isQuasiIsometric_withWordDist
    (hqi : Metric.IsQuasiIsometric (WithWordDist (S₁ : Set G₁)) (WithWordDist (S₂ : Set G₂))) :
    HasSubexponentialGrowth G₁ ↔ HasSubexponentialGrowth G₂ := by
  obtain ⟨h₁₂, h₂₁⟩ := growthEquiv_iff.mp (GrowthEquiv.of_isQuasiIsometric_withWordDist hqi)
  exact ⟨fun _ ↦ hasSubexponentialGrowth_of_growthLe_wordGrowth hS₂.out hS₁.out h₂₁,
    fun _ ↦ hasSubexponentialGrowth_of_growthLe_wordGrowth hS₁.out hS₂.out h₁₂⟩

/-- Exponential word growth is invariant under quasi-isometry between group word-metric spaces. -/
theorem hasExponentialGrowth_iff_of_isQuasiIsometric_withWordDist
    (hqi : Metric.IsQuasiIsometric (WithWordDist (S₁ : Set G₁)) (WithWordDist (S₂ : Set G₂))) :
    HasExponentialGrowth G₁ ↔ HasExponentialGrowth G₂ := by
  obtain ⟨h₁₂, h₂₁⟩ := growthEquiv_iff.mp (GrowthEquiv.of_isQuasiIsometric_withWordDist hqi)
  exact ⟨fun _ ↦ hasExponentialGrowth_of_growthLe_wordGrowth hS₁.out hS₂.out h₁₂,
    fun _ ↦ hasExponentialGrowth_of_growthLe_wordGrowth hS₂.out hS₁.out h₂₁⟩

/-- Intermediate word growth is invariant under quasi-isometry between group word-metric spaces. -/
theorem hasIntermediateGrowth_iff_of_isQuasiIsometric_withWordDist
    (hqi : Metric.IsQuasiIsometric (WithWordDist (S₁ : Set G₁)) (WithWordDist (S₂ : Set G₂))) :
    HasIntermediateGrowth G₁ ↔ HasIntermediateGrowth G₂ := by
  rw [hasIntermediateGrowth_iff, hasIntermediateGrowth_iff,
    hasSubexponentialGrowth_iff_of_isQuasiIsometric_withWordDist hqi,
    hasPolynomialGrowth_iff_of_isQuasiIsometric_withWordDist hqi]

end QuasiIsometryInvariance

/-! ### Subgroup Monotonicity, Schreier Finite-Index Equivalence, and Commensurability -/

section SubgroupAndCommensurability

/-- Group homomorphisms map word balls onto word balls over the image finset:
`(wordBall S n).image f = wordBall (S.image f) n`. -/
theorem wordBall_image {G Q : Type*} [Group G] [Group Q] [DecidableEq G] [DecidableEq Q]
    (f : G →* Q) (S : Finset G) (n : ℕ) :
    (wordBall S n).image f = wordBall (S.image f) n := by
  apply Finset.coe_injective
  rw [Finset.coe_image, coe_wordBall, coe_wordBall, Finset.coe_image]
  have hU : f '' symmUnit (S : Set G) = symmUnit (f '' (S : Set G)) := by
    ext y; simp only [Set.mem_image, mem_symmUnit_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx | hx | rfl, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (Or.inl ⟨x⁻¹, hx, map_inv f x⟩)
      · exact Or.inr (Or.inr (map_one f))
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, hy⟩ | rfl)
      · exact ⟨x, Or.inl hx, rfl⟩
      · exact ⟨x⁻¹, Or.inr (Or.inl (by simpa using hx)), by rw [map_inv, hy, inv_inv]⟩
      · exact ⟨1, Or.inr (Or.inr rfl), map_one f⟩
  induction n with
  | zero => ext y; simp [pow_zero, Set.mem_one]
  | succ n ih => rw [pow_succ, Set.image_mul f, ih, hU, ← pow_succ]

private lemma wordGrowth_eq_wordGrowth_image_of_injective {K G : Type*} [Group K] [Group G]
    [DecidableEq G] {f : K →* G} (hf : Function.Injective f) (T : Finset K) (n : ℕ) :
    wordGrowth T n = wordGrowth (T.image f) n := by
  let _ : DecidableEq K := Classical.decEq K
  rw [← card_wordBall, ← card_wordBall, ← wordBall_image, Finset.card_image_of_injective _ hf]

section SubgroupMonotonicity

variable {G : Type*} [Group G]

/-- **Subgroup monotonicity of word growth**: if `S` generates `G`, then for any subgroup `H ≤ G`
and finite subset `T : Finset H`, `wordGrowth T` is growth-dominated by `wordGrowth S`. -/
theorem growthLe_wordGrowth_subgroup {H : Subgroup G} {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (T : Finset H) :
    GrowthLe (wordGrowth T) (wordGrowth S) := by
  classical
  exact (GrowthLe.of_le fun n _ ↦
    (wordGrowth_eq_wordGrowth_image_of_injective H.subtype_injective T n).le).trans
    (growthLe_wordGrowth_of_closure_eq_top hS)

/-- Every finitely generated subgroup of a group of polynomial word growth has polynomial word
growth. -/
theorem HasPolynomialGrowth.subgroup (H : Subgroup G) [hFG : Group.FG H]
    [HasPolynomialGrowth G] : HasPolynomialGrowth H := by
  obtain ⟨S, hS, _, _⟩ := hasPolynomialGrowth_iff_exists.mp ‹HasPolynomialGrowth G›
  obtain ⟨_, T, -, hT⟩ := Group.fg_iff'.mp hFG
  exact hasPolynomialGrowth_of_growthLe_wordGrowth hT hS (growthLe_wordGrowth_subgroup hS T)

/-- Every finitely generated subgroup of a group of subexponential word growth has subexponential
word growth. -/
theorem HasSubexponentialGrowth.subgroup (H : Subgroup G) [hFG : Group.FG H]
    [HasSubexponentialGrowth G] : HasSubexponentialGrowth H := by
  obtain ⟨S, hS, _⟩ := hasSubexponentialGrowth_iff_exists.mp ‹HasSubexponentialGrowth G›
  obtain ⟨_, T, -, hT⟩ := Group.fg_iff'.mp hFG
  exact hasSubexponentialGrowth_of_growthLe_wordGrowth hT hS (growthLe_wordGrowth_subgroup hS T)

/-- If a finitely generated group `G` contains a subgroup `H` of exponential word growth, then `G`
itself has exponential word growth. -/
theorem HasExponentialGrowth.of_subgroup (H : Subgroup G) [hFG : Group.FG G]
    [HasExponentialGrowth H] : HasExponentialGrowth G := by
  obtain ⟨T, hT, _⟩ := hasExponentialGrowth_iff_exists.mp ‹HasExponentialGrowth H›
  obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp hFG
  exact hasExponentialGrowth_of_growthLe_wordGrowth hT hS (growthLe_wordGrowth_subgroup hS T)

/-- **Schreier finite-index word-growth equivalence**: if `H ≤ G` has finite index, `S` generates
`G`, and `T` generates `H`, then `wordGrowth T` and `wordGrowth S` are growth-equivalent. -/
theorem growthEquiv_wordGrowth_of_finiteIndex {H : Subgroup G} [H.FiniteIndex] {S : Finset G}
    {T : Finset H} (hS : Subgroup.closure (S : Set G) = ⊤)
    (hT : Subgroup.closure (T : Set H) = ⊤) :
    GrowthEquiv (wordGrowth T) (wordGrowth S) := by
  classical
  refine growthEquiv_iff.mpr ⟨growthLe_wordGrowth_subgroup hS T, ?_⟩
  obtain ⟨R, hR⟩ := H.exists_finset_isPredecessorTransversal hS
  let hc : Subgroup.IsComplement (H : Set G) (R : Set G) := hR.isComplement
  let σ : G → H := fun g ↦ ⟨g * (hc.toRightFun g : G)⁻¹, hc.mul_inv_toRightFun_mem g⟩
  let T₀ : Finset H := (R * symmUnitFinset S).image σ
  have hρ_eq : ∀ z u : G,
      (hc.toRightFun (z * u) : G) = (hc.toRightFun ((hc.toRightFun z : G) * u) : G) := by
    intro z u
    refine congrArg Subtype.val
      ((Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mp hc (z * u)).unique
        (hc.mul_inv_toRightFun_mem (z * u)) ?_)
    have hz : z * (hc.toRightFun z : G)⁻¹ ∈ H := hc.mul_inv_toRightFun_mem z
    have hzu : ((hc.toRightFun z : G) * u) *
        (hc.toRightFun ((hc.toRightFun z : G) * u) : G)⁻¹ ∈ H := hc.mul_inv_toRightFun_mem _
    have hmul_eq : z * u * (hc.toRightFun ((hc.toRightFun z : G) * u) : G)⁻¹ =
        (z * (hc.toRightFun z : G)⁻¹) *
          (((hc.toRightFun z : G) * u) *
            (hc.toRightFun ((hc.toRightFun z : G) * u) : G)⁻¹) := by group
    rw [hmul_eq]
    exact H.mul_mem hz hzu
  have hind : ∀ m : ℕ, ∀ r ∈ R, ∀ x ∈ wordBall S m, σ (r * x) ∈ wordBall T₀ m := by
    intro m; induction m with
    | zero =>
      intro r hr x hx
      rw [wordBall_zero, Finset.mem_singleton] at hx; subst hx
      have hσ1 : σ (r * 1) = 1 := Subtype.ext (by
        simp only [σ, mul_one, Subgroup.coe_one,
          hc.coe_toRightFun_of_mem (Finset.mem_coe.mpr hr), mul_inv_cancel])
      rw [hσ1]; exact one_mem_wordBall T₀ 0
    | succ m ih =>
      intro r hr x hx
      rw [wordBall_add, wordBall_one] at hx ⊢
      obtain ⟨y, hy, u, hu, rfl⟩ := Finset.mem_mul.mp hx
      let r' : G := (hc.toRightFun (r * y) : G)
      have hr' : r' ∈ R := Finset.mem_coe.mp (hc.toRightFun (r * y)).2
      have hcocycle : σ (r * (y * u)) = σ (r * y) * σ (r' * u) := by
        apply Subtype.ext
        dsimp only [σ, r']
        rw [Subgroup.coe_mul, ← mul_assoc r y u, hρ_eq (r * y) u]
        group
      rw [hcocycle]
      exact Finset.mul_mem_mul (ih r hr y hy)
        (subset_symmUnitFinset T₀ (Finset.mem_image_of_mem σ (Finset.mul_mem_mul hr' hu)))
  have hR1 : (1 : G) ∈ R := Finset.mem_coe.mp hR.one_mem
  have hball_sub : ∀ n : ℕ, wordBall S n ⊆ (wordBall T₀ n).image H.subtype * R := fun n g hg ↦ by
    have hmem : σ g ∈ wordBall T₀ n := by simpa only [one_mul] using hind n 1 hR1 g hg
    refine Finset.mem_mul.mpr ⟨(σ g : G), Finset.mem_image_of_mem H.subtype hmem,
      (hc.toRightFun g : G), Finset.mem_coe.mp (hc.toRightFun g).2, ?_⟩
    dsimp only [σ]; group
  have hcard_le : ∀ n : ℕ, wordGrowth S n ≤ R.card * wordGrowth T₀ n := fun n ↦ by
    rw [← card_wordBall, ← card_wordBall, Nat.mul_comm]
    calc (wordBall S n).card
        ≤ ((wordBall T₀ n).image H.subtype * R).card := Finset.card_le_card (hball_sub n)
      _ ≤ ((wordBall T₀ n).image H.subtype).card * R.card := Finset.card_mul_le
      _ ≤ (wordBall T₀ n).card * R.card := Nat.mul_le_mul_right R.card Finset.card_image_le
  exact (GrowthLe.of_le fun n _ ↦ hcard_le n).trans
    ((GrowthLe.const_mul R.card (GrowthLe.refl _) (monotone_wordGrowth T₀)).trans
      (growthLe_wordGrowth_of_closure_eq_top hT))

/-- For any finite-index subgroup `H ≤ G`, `H` has polynomial word growth iff `G` has polynomial
word growth. -/
theorem hasPolynomialGrowth_iff_of_finiteIndex (H : Subgroup G) [H.FiniteIndex] :
    HasPolynomialGrowth H ↔ HasPolynomialGrowth G := by
  refine ⟨fun hH ↦ ?_, fun hG ↦ ?_⟩
  · have hFGG : Group.FG G := (fg_iff_fg_of_finiteIndex H).mpr (hasPolynomialGrowth_iff.mp hH).1
    obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp hFGG
    obtain ⟨T, hT, _, _⟩ := hasPolynomialGrowth_iff_exists.mp hH
    exact hasPolynomialGrowth_of_growthLe_wordGrowth hS hT
      (growthEquiv_iff.mp (growthEquiv_wordGrowth_of_finiteIndex hS hT)).2
  · have : Group.FG G := (hasPolynomialGrowth_iff.mp hG).1
    exact HasPolynomialGrowth.subgroup H

/-- For any finite-index subgroup `H ≤ G`, `H` has subexponential word growth iff `G` has
subexponential word growth. -/
theorem hasSubexponentialGrowth_iff_of_finiteIndex (H : Subgroup G) [H.FiniteIndex] :
    HasSubexponentialGrowth H ↔ HasSubexponentialGrowth G := by
  refine ⟨fun hH ↦ ?_, fun hG ↦ ?_⟩
  · have hFGG : Group.FG G := (fg_iff_fg_of_finiteIndex H).mpr (hasSubexponentialGrowth_iff.mp hH).1
    obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp hFGG
    obtain ⟨T, hT, _⟩ := hasSubexponentialGrowth_iff_exists.mp hH
    exact hasSubexponentialGrowth_of_growthLe_wordGrowth hS hT
      (growthEquiv_iff.mp (growthEquiv_wordGrowth_of_finiteIndex hS hT)).2
  · have : Group.FG G := (hasSubexponentialGrowth_iff.mp hG).1
    exact HasSubexponentialGrowth.subgroup H

/-- For any finite-index subgroup `H ≤ G`, `H` has exponential word growth iff `G` has exponential
word growth. -/
theorem hasExponentialGrowth_iff_of_finiteIndex (H : Subgroup G) [H.FiniteIndex] :
    HasExponentialGrowth H ↔ HasExponentialGrowth G := by
  refine ⟨fun hH ↦ ?_, fun hG ↦ ?_⟩
  · have : Group.FG G := (fg_iff_fg_of_finiteIndex H).mpr (hasExponentialGrowth_iff.mp hH).1
    exact HasExponentialGrowth.of_subgroup H
  · have : Group.FG G := (hasExponentialGrowth_iff.mp hG).1
    obtain ⟨S, hS, _⟩ := hasExponentialGrowth_iff_exists.mp hG
    obtain ⟨_, T, -, hT⟩ := Group.fg_iff'.mp (inferInstance : Group.FG H)
    exact hasExponentialGrowth_of_growthLe_wordGrowth hS hT
      (growthEquiv_iff.mp (growthEquiv_wordGrowth_of_finiteIndex hS hT)).2

/-- For any finite-index subgroup `H ≤ G`, `H` has intermediate word growth iff `G` has
intermediate word growth. -/
theorem hasIntermediateGrowth_iff_of_finiteIndex (H : Subgroup G) [H.FiniteIndex] :
    HasIntermediateGrowth H ↔ HasIntermediateGrowth G := by
  rw [hasIntermediateGrowth_iff, hasIntermediateGrowth_iff,
    hasSubexponentialGrowth_iff_of_finiteIndex H, hasPolynomialGrowth_iff_of_finiteIndex H]

end SubgroupMonotonicity

section Commensurability

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- Polynomial word growth is an abstract commensurability invariant across arbitrary groups. -/
theorem IsAbstractlyCommensurable.hasPolynomialGrowth_iff
    (h : IsAbstractlyCommensurable G₁ G₂) : HasPolynomialGrowth G₁ ↔ HasPolynomialGrowth G₂ := by
  obtain ⟨H₁, H₂, _, _, ⟨e⟩⟩ := isAbstractlyCommensurable_iff.mp h
  rw [← hasPolynomialGrowth_iff_of_finiteIndex H₁, hasPolynomialGrowth_congr e,
    hasPolynomialGrowth_iff_of_finiteIndex H₂]

/-- Subexponential word growth is an abstract commensurability invariant across arbitrary
groups. -/
theorem IsAbstractlyCommensurable.hasSubexponentialGrowth_iff
    (h : IsAbstractlyCommensurable G₁ G₂) :
    HasSubexponentialGrowth G₁ ↔ HasSubexponentialGrowth G₂ := by
  obtain ⟨H₁, H₂, _, _, ⟨e⟩⟩ := isAbstractlyCommensurable_iff.mp h
  rw [← hasSubexponentialGrowth_iff_of_finiteIndex H₁, hasSubexponentialGrowth_congr e,
    hasSubexponentialGrowth_iff_of_finiteIndex H₂]

/-- Exponential word growth is an abstract commensurability invariant across arbitrary groups. -/
theorem IsAbstractlyCommensurable.hasExponentialGrowth_iff
    (h : IsAbstractlyCommensurable G₁ G₂) :
    HasExponentialGrowth G₁ ↔ HasExponentialGrowth G₂ := by
  obtain ⟨H₁, H₂, _, _, ⟨e⟩⟩ := isAbstractlyCommensurable_iff.mp h
  rw [← hasExponentialGrowth_iff_of_finiteIndex H₁, hasExponentialGrowth_congr e,
    hasExponentialGrowth_iff_of_finiteIndex H₂]

/-- Intermediate word growth is an abstract commensurability invariant across arbitrary groups. -/
theorem IsAbstractlyCommensurable.hasIntermediateGrowth_iff
    (h : IsAbstractlyCommensurable G₁ G₂) :
    HasIntermediateGrowth G₁ ↔ HasIntermediateGrowth G₂ := by
  rw [Group.hasIntermediateGrowth_iff, Group.hasIntermediateGrowth_iff,
    h.hasSubexponentialGrowth_iff, h.hasPolynomialGrowth_iff]

end Commensurability

end SubgroupAndCommensurability

/-! ### Quotient-Subgroup Bounds, Finite-Kernel Extensions, and Degrees `0` and `1` -/

section QuotientAndLowDegree

/-- Pointwise inversion fixes every word ball `Group.wordBall S n`. -/
@[simp] theorem inv_wordBall {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (n : ℕ) :
    (wordBall S n)⁻¹ = wordBall S n := by
  ext g
  rw [Finset.mem_inv', mem_wordBall_iff, mem_wordBall_iff, inv_mem_iff, wordLength_inv]

/-- Multiplicative group isomorphisms preserve `Group.wordGrowth` along `Finset.map`. -/
@[simp] theorem wordGrowth_map_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (S : Finset G₁) (n : ℕ) :
    wordGrowth (S.map (e : G₁ ≃ G₂).toEmbedding) n = wordGrowth S n := by
  classical
  have himg : S.map (e : G₁ ≃ G₂).toEmbedding = S.image e.toMonoidHom := Finset.map_eq_image _ _
  rw [himg, ← wordGrowth_eq_wordGrowth_image_of_injective e.injective S n]

section QuotientBounds

variable {G : Type*} [Group G]

/-- Lower bound on `wordGrowth S (m + n)` by quotient ball growth times subgroup intersection
cardinality: $\gamma_{\pi(S)}(m)\,\lvert B_S(n) \cap N \rvert \le \gamma_S(m + n)$. -/
theorem wordGrowth_quotient_mul_card_inter_le {N : Subgroup G} [N.Normal] [DecidableEq G]
    [DecidablePred (· ∈ N)] [instQ : DecidableEq (G ⧸ N)] (S : Finset G) (m n : ℕ) :
    wordGrowth (S.image (QuotientGroup.mk' N)) m * #{x ∈ wordBall S n | x ∈ N} ≤
      wordGrowth S (m + n) := by
  obtain rfl : instQ = QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem N :=
    Subsingleton.elim _ _
  have h := Finset.card_pow_quotient_mul_pow_inter_subgroup_le
    (H := N) (A := symmUnitFinset S) (m := m) (n := n)
  simpa only [← wordBall_def, wordBall_image, card_wordBall] using h

/-- Upper bound on `wordGrowth S n` by quotient ball growth times doubled-radius subgroup
intersection cardinality: $\gamma_S(n) \le \gamma_{\pi(S)}(n)\,\lvert B_S(2n) \cap N \rvert$. -/
theorem wordGrowth_le_wordGrowth_quotient_mul_card_inter_two_mul {N : Subgroup G} [N.Normal]
    [DecidableEq G] [DecidablePred (· ∈ N)] [instQ : DecidableEq (G ⧸ N)] (S : Finset G) (n : ℕ) :
    wordGrowth S n ≤
      wordGrowth (S.image (QuotientGroup.mk' N)) n * #{x ∈ wordBall S (2 * n) | x ∈ N} := by
  obtain rfl : instQ = QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem N :=
    Subsingleton.elim _ _
  have h := Finset.le_card_quotient_mul_sq_inter_subgroup (H := N) (inv_wordBall S n)
  have hsq : wordBall S n ^ 2 = wordBall S (2 * n) := by rw [sq, ← wordBall_add, ← two_mul]
  simpa only [hsq, wordBall_image, card_wordBall] using h

/-- **Finite-kernel word-growth invariance**: if `N ◁ G` is finite, then for every `S : Finset G`,
`wordGrowth S` and `wordGrowth (S.image (QuotientGroup.mk' N))` are growth-equivalent. -/
theorem growthEquiv_wordGrowth_quotient_of_finite (N : Subgroup G) [N.Normal] [Finite N]
    [DecidableEq (G ⧸ N)] (S : Finset G) :
    GrowthEquiv (wordGrowth S) (wordGrowth (S.image (QuotientGroup.mk' N))) := by
  let _ : DecidableEq G := Classical.decEq G
  let _ : DecidablePred (· ∈ N) := Classical.decPred (· ∈ N)
  let _ : Fintype N := Fintype.ofFinite N
  refine growthEquiv_iff.mpr ⟨?_, growthLe_wordGrowth_image (QuotientGroup.mk' N) S⟩
  have hinter : ∀ k : ℕ, #{x ∈ wordBall S k | x ∈ N} ≤ Fintype.card N := fun k ↦ by
    let emb : {x // x ∈ ({x ∈ wordBall S k | x ∈ N} : Finset G)} → N :=
      fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
    have hinj : Function.Injective emb :=
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : N ↦ (z : G)) h)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective emb hinj
  have hle : ∀ n : ℕ,
      wordGrowth S n ≤ Fintype.card N * wordGrowth (S.image (QuotientGroup.mk' N)) n := fun n ↦
    (wordGrowth_le_wordGrowth_quotient_mul_card_inter_two_mul S n).trans
      ((Nat.mul_le_mul_left _ (hinter (2 * n))).trans_eq (Nat.mul_comm _ _))
  exact (GrowthLe.of_le fun n _ ↦ hle n).trans
    (GrowthLe.const_mul (Fintype.card N) (GrowthLe.refl _) (monotone_wordGrowth _))

end QuotientBounds

section LowDegreeClassification

private lemma wordLength_zpow_le_natAbs_of_mem {G : Type*} [Group G] {A : Set G} {a : G}
    (ha : a ∈ A) (k : ℤ) : wordLength A (a ^ k) ≤ k.natAbs := by
  have hpow : ∀ m : ℕ, wordLength A (a ^ m) ≤ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      exact (wordLength_mul_le_of_mem_closure
        (Subgroup.pow_mem _ (Subgroup.subset_closure ha) m)
        (Subgroup.subset_closure ha)).trans (Nat.add_le_add ih (wordLength_le_one_of_mem ha))
  rcases Int.natAbs_eq k with hk | hk
  · nth_rw 1 [hk]; rw [zpow_natCast]; exact hpow k.natAbs
  · nth_rw 1 [hk]; rw [zpow_neg, zpow_natCast, wordLength_inv]; exact hpow k.natAbs

/-- For a finite generating set `S` of `G`, `G` is finite iff `wordGrowth S` is bounded. -/
theorem finite_iff_exists_wordGrowth_le {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    Finite G ↔ ∃ C : ℕ, ∀ n : ℕ, wordGrowth S n ≤ C := by
  refine ⟨fun _ ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · classical
    let _ : Fintype G := Fintype.ofFinite G
    exact ⟨Fintype.card G, fun n ↦ by rw [← card_wordBall]; exact Finset.card_le_univ _⟩
  · by_contra hinf
    have : Infinite G := not_finite_iff_infinite.mp hinf
    have hcl_inf : (Subgroup.closure (S : Set G) : Set G).Infinite := by
      rw [hS, Subgroup.coe_top]; exact Set.infinite_univ
    have hge := add_one_le_wordGrowth_of_infinite hcl_inf C
    have hle := hC C
    omega

/-- **Degree-`0` word-growth characterization**: for a finite generating set `S` of `G`, `G` is
finite iff `wordGrowth S` is growth-equivalent to `fun _ ↦ 1`. -/
theorem finite_iff_growthEquiv_one {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    Finite G ↔ GrowthEquiv (wordGrowth S) (fun _ ↦ 1) := by
  rw [finite_iff_exists_wordGrowth_le hS, growthEquiv_iff]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨growthLe_iff.mpr ⟨max C 1, le_max_right C 1, fun n _ ↦ ?_⟩,
    GrowthLe.of_le fun n _ ↦ one_le_wordGrowth S n⟩, fun ⟨hle, _⟩ ↦ ?_⟩
  · rw [Nat.mul_one]; exact (hC n).trans (le_max_left C 1)
  · obtain ⟨C, _, hC⟩ := growthLe_iff.mp hle
    refine ⟨max C 1, fun n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (hC n hn).trans (by rw [Nat.mul_one]; exact le_max_left C 1)

/-- Every infinite group generated by a finite set `S` has at least linear word growth:
`GrowthLe (fun n ↦ n) (wordGrowth S)`. -/
theorem growthLe_id_wordGrowth_of_infinite {G : Type*} [Group G] [Infinite G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    GrowthLe (fun n ↦ n) (wordGrowth S) := by
  have hcl_inf : (Subgroup.closure (S : Set G) : Set G).Infinite := by
    rw [hS, Subgroup.coe_top]; exact Set.infinite_univ
  exact GrowthLe.of_le fun n _ ↦
    (Nat.le_succ n).trans (add_one_le_wordGrowth_of_infinite hcl_inf n)

/-- Exact word-ball cardinality $\gamma_{\{1\}}(n) = 2 n + 1$ on `Multiplicative ℤ` over the
standard singleton generator `{Multiplicative.ofAdd 1}`. -/
@[simp] theorem wordGrowth_multiplicative_int_singleton (n : ℕ) :
    wordGrowth ({Multiplicative.ofAdd (1 : ℤ)} : Finset (Multiplicative ℤ)) n = 2 * n + 1 := by
  let S : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
  let box : Finset (Multiplicative ℤ) :=
    (Finset.Icc (-(n : ℤ)) (n : ℤ)).map Multiplicative.ofAdd.toEmbedding
  have hbd : ∀ m : ℕ, ∀ u ∈ wordBall S m, Multiplicative.toAdd u ∈ Set.Icc (-(m : ℤ)) m := by
    intro m; induction m with
    | zero => intro u hu; rw [wordBall_zero, Finset.mem_singleton] at hu; subst hu; simp
    | succ m ih =>
      intro _ hu; rw [wordBall_add, wordBall_one] at hu
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp hu
      obtain ⟨hx1, hx2⟩ := ih x hx
      have hy_bd : Multiplicative.toAdd y ∈ Set.Icc (-1 : ℤ) 1 := by
        rcases mem_symmUnitFinset_iff.mp hy with hmem | hinv | rfl
        · rw [Finset.mem_singleton] at hmem; subst hmem; simp
        · rw [Finset.mem_singleton, inv_eq_iff_eq_inv] at hinv; subst hinv; simp
        · simp
      obtain ⟨hy1, hy2⟩ := hy_bd
      rw [toAdd_mul, Set.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
  have heq : wordBall S n = box := by
    ext u
    refine ⟨fun hu ↦ Finset.mem_map.mpr ⟨Multiplicative.toAdd u,
      Finset.mem_Icc.mpr (hbd n u hu), ofAdd_toAdd u⟩, fun hmap ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hmap
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hu_eq : Multiplicative.ofAdd.toEmbedding k = (Multiplicative.ofAdd (1 : ℤ)) ^ k := by
      change Multiplicative.ofAdd k = _
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    have ha : Multiplicative.ofAdd (1 : ℤ) ∈ (S : Set (Multiplicative ℤ)) := by simp [S]
    rw [hu_eq, mem_wordBall_iff]
    exact ⟨Subgroup.zpow_mem _ (Subgroup.subset_closure ha) k,
      (wordLength_zpow_le_natAbs_of_mem ha k).trans (by omega)⟩
  rw [← card_wordBall, heq]
  simp only [box, Finset.card_map, Int.card_Icc]; omega

/-- On `Multiplicative ℤ`, `wordGrowth {Multiplicative.ofAdd 1}` is growth-equivalent to
`fun n ↦ n`. -/
theorem growthEquiv_wordGrowth_int_singleton :
    GrowthEquiv
      (wordGrowth ({Multiplicative.ofAdd (1 : ℤ)} : Finset (Multiplicative ℤ)))
      (fun n ↦ n) := by
  have heq : wordGrowth ({Multiplicative.ofAdd (1 : ℤ)} : Finset (Multiplicative ℤ)) =
      fun n ↦ (2 * n + 1) ^ 1 := funext fun n ↦ by simp
  have hid : (fun n : ℕ ↦ n) = fun n ↦ n ^ 1 := funext fun n ↦ (pow_one n).symm
  rw [heq, hid]
  exact growthEquiv_two_mul_add_one_pow 1

/-- **Linear (degree-`1`) word growth for infinite virtually cyclic groups**: if `G` is infinite
and virtually cyclic and `S` generates `G`, then `wordGrowth S` is growth-equivalent to
`fun n ↦ n`. -/
theorem growthEquiv_wordGrowth_of_isVirtuallyCyclic_of_infinite {G : Type*} [Group G]
    [IsVirtuallyCyclic G] [Infinite G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    GrowthEquiv (wordGrowth S) (fun n ↦ n) := by
  obtain ⟨H, hCyc, hFI⟩ := IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex G
  have : IsCyclic H := hCyc
  have : H.FiniteIndex := hFI
  have : Infinite H := by
    by_contra hfin
    have : Finite H := not_infinite_iff_finite.mp hfin
    have hcard_ne : Nat.card G ≠ 0 := by
      rw [← H.card_mul_index]
      exact mul_ne_zero Nat.card_pos.ne' Subgroup.index_ne_zero
    exact (not_finite_iff_infinite.mpr ‹Infinite G›) (Nat.finite_of_card_ne_zero hcard_ne)
  let e : Multiplicative ℤ ≃* H := intCyclicMulEquiv
  let S₀ : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
  have hS₀ : Subgroup.closure (S₀ : Set (Multiplicative ℤ)) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure (S₀ : Set (Multiplicative ℤ)) :=
      Subgroup.subset_closure (by simp [S₀])
    simpa only [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd] using
      Subgroup.zpow_mem _ h1 (Multiplicative.toAdd x)
  let T : Finset H := S₀.map e.toEmbedding
  have hT : Subgroup.closure (T : Set H) = ⊤ := by
    have hcoe : (T : Set H) = e.toMonoidHom '' (S₀ : Set (Multiplicative ℤ)) := by
      ext y; simp [T]
    rw [hcoe, ← MonoidHom.map_closure, hS₀,
      Subgroup.map_top_of_surjective e.toMonoidHom e.surjective]
  have hT_eq : wordGrowth T = wordGrowth S₀ := funext (wordGrowth_map_mulEquiv e S₀)
  exact (growthEquiv_wordGrowth_of_finiteIndex hS hT).symm.trans
    (hT_eq ▸ growthEquiv_wordGrowth_int_singleton)

/-- Every finite generating set `S` of the infinite dihedral group `DihedralGroup 0` has linear
word growth (`GrowthEquiv (wordGrowth S) (fun n ↦ n)`). -/
theorem growthEquiv_wordGrowth_dihedralGroup_zero {S : Finset (DihedralGroup 0)}
    (hS : Subgroup.closure (S : Set (DihedralGroup 0)) = ⊤) :
    GrowthEquiv (wordGrowth S) (fun n ↦ n) := by
  have : IsVirtuallyCyclic (DihedralGroup 0) :=
    ⟨TauCeti.dihedralRotations 0, TauCeti.isCyclic_dihedralRotations 0, inferInstance⟩
  exact growthEquiv_wordGrowth_of_isVirtuallyCyclic_of_infinite hS

/-- The adjacent reflections `sr 0` and `sr 1` generate the infinite dihedral group
`DihedralGroup 0`. -/
theorem closure_dihedralGroup_zero_sr_pair :
    Subgroup.closure ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup 0)) = ⊤ := by
  let K : Subgroup (DihedralGroup 0) :=
    Subgroup.closure ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup 0))
  have hs0 : DihedralGroup.sr 0 ∈ K := Subgroup.subset_closure (by simp)
  have hs1 : DihedralGroup.sr 1 ∈ K := Subgroup.subset_closure (by simp)
  have hr1 : DihedralGroup.r 1 ∈ K := by simpa using K.mul_mem hs0 hs1
  have hr : ∀ i : ZMod 0, DihedralGroup.r i ∈ K := fun i ↦ by
    have hpow : (DihedralGroup.r (1 : ZMod 0)) ^ (ZMod.cast i : ℤ) = DihedralGroup.r i := by
      rw [DihedralGroup.r_zpow, one_mul, ZMod.intCast_zmod_cast]
    exact hpow ▸ K.zpow_mem hr1 (ZMod.cast i : ℤ)
  refine eq_top_iff.mpr fun g _ ↦ ?_
  cases g with
  | r i => exact hr i
  | sr i => simpa using K.mul_mem hs0 (hr i)

/-- Unconditional linear word-growth witness on `DihedralGroup 0` over `{sr 0, sr 1}`. -/
theorem growthEquiv_wordGrowth_dihedralGroup_zero_sr :
    GrowthEquiv
      (wordGrowth ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Finset (DihedralGroup 0)))
      (fun n ↦ n) :=
  growthEquiv_wordGrowth_dihedralGroup_zero (by simpa using closure_dihedralGroup_zero_sr_pair)

end LowDegreeClassification

end QuotientAndLowDegree

end Group
