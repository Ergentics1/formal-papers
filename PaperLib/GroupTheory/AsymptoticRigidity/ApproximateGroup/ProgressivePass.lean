module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.UniformReduction

/-!
# Progressive Basis Construction (Pass 1: Inductive Structure and Step Lemmas)

This module sets up the inductive invariant and core helper lemmas for Pass 1 of the
Breuillard–Green–Tao progressive basis construction inside a nilpotent Gleason ball quotient
`Q_n = gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ`.

Specifically, it defines:
- the power-representability predicate `IsGoodElt` and telescoping reduction set `RedSet`
  together with its finiteness and halving-closure properties (`halving_mem_redSet`),
- positive-power rescaling and Lie-direction preservation lemmas
  (`FiniteGleasonFrame.exists_oneParam_pow_smul`,
  `FiniteGleasonFrame.oneParam_of_gleasonNorm_mul_inv_zero`),
- the stage-`k` inductive invariant `ProgressiveStage F ρ k` (storing `k` generators
  `u : Fin k → ∀ n, seq.G n` in reversed order so that prepending a new generator at index `0`
  preserves previous tail-commutator relations, together with linearly independent Lie directions
  `X`, uniform raw upper-triangularity, and below-threshold power-representability witnesses `w`),
  along with the `k = 0` base stage `progressiveStageZero` and ordering bound
  `ProgressiveStage.exists_ord_bound`,
- the minimal non-representable witness lemma `ProgressiveStage.exists_minimal_bad_elt` and the
  commutator power-lifting lemma `ProgressiveStage.exists_raw_upperTriangular_cons`.
-/

@[expose] public section

open Filter Topology Set Subgroup
open scoped Pointwise BigOperators commutatorElement

namespace Group

section ProgressivePassHelpers

variable {seq : ApproxSeq} {M : LieQuotient seq} {S : LieSandwich M}

/-- Power-representability predicate in `Q_n` for a generator tuple `u : Fin k → G`. -/
def IsGoodElt {G : Type*} [Group G] {B : Set G} (hBinv : B⁻¹ = B) (ρ : ℝ)
    [(gleasonCoreIn B hBinv ρ).Normal] {k : ℕ}
    (u : Fin k → G) (hu : ∀ i, u i ∈ gleasonBallSubgroup B ρ)
    (E : ℕ) (C_rep : ℝ)
    (q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ) : Prop :=
  q ^ E ∈ noncommProgression
    (fun i ↦ (QuotientGroup.mk ⟨u i, hu i⟩ :
      gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ))
    (fun i ↦ C_rep * quotGleasonNorm B hBinv ρ q / gleasonNorm B (u i))

/-- Unfolding characterization of `Group.IsGoodElt`. -/
theorem isGoodElt_iff {G : Type*} [Group G] {B : Set G} (hBinv : B⁻¹ = B) (ρ : ℝ)
    [(gleasonCoreIn B hBinv ρ).Normal] {k : ℕ}
    (u : Fin k → G) (hu : ∀ i, u i ∈ gleasonBallSubgroup B ρ)
    (E : ℕ) (C_rep : ℝ)
    (q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ) :
    IsGoodElt hBinv ρ u hu E C_rep q ↔
      q ^ E ∈ noncommProgression
        (fun i ↦ (QuotientGroup.mk ⟨u i, hu i⟩ :
          gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ))
        (fun i ↦ C_rep * quotGleasonNorm B hBinv ρ q / gleasonNorm B (u i)) :=
  Iff.rfl

/-- Telescoping reduction set `Red_k(z)` in `Q_n`: elements `y` of norm `≤ ν(z)` whose quotient
difference `y⁻¹ * z` lies in the progression of `u` at scale
`2 * C_step * (ν(z) - ν(y)) / ν(u i)`. -/
def RedSet {G : Type*} [Group G] {B : Set G} (hBinv : B⁻¹ = B) (ρ : ℝ)
    [(gleasonCoreIn B hBinv ρ).Normal] {k : ℕ}
    (u : Fin k → G) (hu : ∀ i, u i ∈ gleasonBallSubgroup B ρ)
    (C_step : ℝ)
    (z : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ) :
    Set (gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ) :=
  {y | quotGleasonNorm B hBinv ρ y ≤ quotGleasonNorm B hBinv ρ z ∧
    y⁻¹ * z ∈ noncommProgression
      (fun i ↦ (QuotientGroup.mk ⟨u i, hu i⟩ :
        gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ))
      (fun i ↦ 2 * C_step * (quotGleasonNorm B hBinv ρ z - quotGleasonNorm B hBinv ρ y) /
        gleasonNorm B (u i))}

/-- Finiteness of the open Gleason ball `{q ∈ Q_n | quotGleasonNorm q < ρ}` when `B` is finite
and `ρ ≤ δ`. -/
theorem finite_quotGleasonBall {G : Type*} [Group G] {B : Set G} (hBfin : B.Finite)
    (hBinv : B⁻¹ = B) {δ ρ : ℝ} (hρδ : ρ ≤ δ)
    (hδ : ∀ L : List G, (L.map (escapeNorm B)).sum < δ → L.prod ∈ B) :
    {q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ |
      quotGleasonNorm B hBinv ρ q < ρ}.Finite := by
  let _ : Finite B := hBfin.to_subtype
  let S₀ : Set B := {x : B | gleasonNorm B x.1 < ρ}
  let φ : S₀ → gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ :=
    fun x ↦ QuotientGroup.mk ⟨x.1.1, Subgroup.subset_closure x.2⟩
  have hsub : {q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ |
      quotGleasonNorm B hBinv ρ q < ρ} ⊆ Set.range φ := by
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change quotGleasonNorm B hBinv ρ (QuotientGroup.mk g) < ρ at hq
    rw [quotGleasonNorm_mk] at hq
    have hgB : g.1 ∈ B := mem_of_gleasonNorm_lt hδ (lt_of_lt_of_le hq hρδ)
    refine ⟨⟨⟨g.1, hgB⟩, hq⟩, ?_⟩
    exact congrArg QuotientGroup.mk (Subtype.ext rfl)
  exact (Set.finite_range φ).subset hsub

/-- `z ∈ RedSet ... z` whenever `C_step ≥ 0` and all generator norms are nonneg. -/
theorem self_mem_redSet {G : Type*} [Group G] {B : Set G} (hBinv : B⁻¹ = B) (ρ : ℝ)
    [(gleasonCoreIn B hBinv ρ).Normal] {k : ℕ}
    (u : Fin k → G) (hu : ∀ i, u i ∈ gleasonBallSubgroup B ρ)
    (C_step : ℝ) (z : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ) :
    z ∈ RedSet hBinv ρ u hu C_step z := by
  refine ⟨le_rfl, ?_⟩
  rw [inv_mul_cancel]
  exact one_mem_noncommProgression _ fun i ↦ by simp

/-- Finiteness of `RedSet ... z` whenever `quotGleasonNorm z < ρ` and `B` is finite. -/
theorem finite_redSet {G : Type*} [Group G] {B : Set G} (hBfin : B.Finite)
    (hBinv : B⁻¹ = B) {δ ρ : ℝ} (hρδ : ρ ≤ δ)
    (hδ : ∀ L : List G, (L.map (escapeNorm B)).sum < δ → L.prod ∈ B)
    [(gleasonCoreIn B hBinv ρ).Normal] {k : ℕ}
    (u : Fin k → G) (hu : ∀ i, u i ∈ gleasonBallSubgroup B ρ)
    (C_step : ℝ) {z : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ}
    (hz : quotGleasonNorm B hBinv ρ z < ρ) :
    (RedSet hBinv ρ u hu C_step z).Finite :=
  (finite_quotGleasonBall hBfin hBinv hρδ hδ).subset fun _ hy ↦ lt_of_le_of_lt hy.1 hz

/-- Telescoping halving closure of `RedSet`: if `y ∈ RedSet z` and `y' = y * ∏ u_i^{-q_i}` has
`ν(y') < ν(y) / 2` with `|q_i| ν(u_i) ≤ C_step ν(y)`, then `y' ∈ RedSet z`. -/
theorem halving_mem_redSet {G : Type*} [Group G] {B : Set G} (hBinv : B⁻¹ = B) (ρ : ℝ)
    [(gleasonCoreIn B hBinv ρ).Normal] {k : ℕ}
    {u : Fin k → G} {hu : ∀ i, u i ∈ gleasonBallSubgroup B ρ}
    (hupos : ∀ i, 0 < gleasonNorm B (u i))
    {C_step : ℝ} (hC : 0 < C_step)
    {z y : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ}
    (hy : y ∈ RedSet hBinv ρ u hu C_step z)
    (q : Fin k → ℤ)
    (hq_bd : ∀ i, |(q i : ℝ)| * gleasonNorm B (u i) ≤ C_step * quotGleasonNorm B hBinv ρ y)
    (hy'_lt : quotGleasonNorm B hBinv ρ
      (y * (List.ofFn fun i : Fin k ↦
        (QuotientGroup.mk ⟨u i, hu i⟩ :
          gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ) ^ (-q i)).prod) <
      (1 / 2) * quotGleasonNorm B hBinv ρ y) :
    y * (List.ofFn fun i : Fin k ↦
      (QuotientGroup.mk ⟨u i, hu i⟩ :
        gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ) ^ (-q i)).prod ∈
      RedSet hBinv ρ u hu C_step z := by
  let uq : Fin k → gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ :=
    fun i ↦ QuotientGroup.mk ⟨u i, hu i⟩
  let w : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ :=
    (List.ofFn fun i : Fin k ↦ uq i ^ (-q i)).prod
  let y' := y * w
  have hy_nn : 0 ≤ quotGleasonNorm B hBinv ρ y := quotGleasonNorm_nonneg _
  have hy'_le_y : quotGleasonNorm B hBinv ρ y' ≤ quotGleasonNorm B hBinv ρ y := by
    have : quotGleasonNorm B hBinv ρ y' < (1 / 2) * quotGleasonNorm B hBinv ρ y := hy'_lt
    linarith
  refine ⟨hy'_le_y.trans hy.1, ?_⟩
  have hw_mem : w ∈ noncommProgression uq
      (fun i ↦ C_step * quotGleasonNorm B hBinv ρ y / gleasonNorm B (u i)) := by
    have heq : w = evalOrderedBox uq (fun i ↦ -q i) := rfl
    rw [heq]
    refine evalOrderedBox_mem_noncommProgression_of_abs_le uq fun i ↦ ?_
    rw [Int.cast_neg, abs_neg, le_div_iff₀ (hupos i)]
    exact hq_bd i
  have hwinv_mem : w⁻¹ ∈ noncommProgression uq
      (fun i ↦ C_step * quotGleasonNorm B hBinv ρ y / gleasonNorm B (u i)) := by
    rw [← inv_noncommProgression uq]
    exact Set.inv_mem_inv.mpr hw_mem
  have hprod_eq : y'⁻¹ * z = w⁻¹ * (y⁻¹ * z) := by
    dsimp only [y']; group
  rw [hprod_eq]
  have hmul := mul_mem_noncommProgression_add hwinv_mem hy.2
  refine noncommProgression_mono_scale uq (fun i ↦ ?_) hmul
  have hup := hupos i
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hup)
  have hlt : quotGleasonNorm B hBinv ρ y' < (1 / 2) * quotGleasonNorm B hBinv ρ y := hy'_lt
  nlinarith

/-- If `y ∈ RedSet z` has `ν(y) = ν(z)`, then `y = z`. -/
theorem eq_of_mem_redSet_of_norm_eq {G : Type*} [Group G] {B : Set G} (hBinv : B⁻¹ = B)
    (ρ : ℝ) [(gleasonCoreIn B hBinv ρ).Normal] {k : ℕ}
    {u : Fin k → G} {hu : ∀ i, u i ∈ gleasonBallSubgroup B ρ}
    {C_step : ℝ} {z y : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ}
    (hy : y ∈ RedSet hBinv ρ u hu C_step z)
    (heq : quotGleasonNorm B hBinv ρ y = quotGleasonNorm B hBinv ρ z) :
    y = z := by
  have hmem := hy.2
  simp only [heq, sub_self, mul_zero, zero_div] at hmem
  rcases hmem with ⟨w, hw, hweq⟩
  have hw_nil : w = [] := by
    cases w with
    | nil => rfl
    | cons hd tl =>
      have hcnt := hw hd.1
      simp only [List.countP_cons, beq_self_eq_true, ↓reduceIte, Int.floor_zero] at hcnt
      omega
  rw [hw_nil] at hweq
  have h1 : y⁻¹ * z = 1 := hweq.symm
  exact (inv_mul_eq_one.mp h1)

/-- Elementary integer-floor ratio limit `⌊t * M n⌋ / M n → t` as `M n → ∞`. -/
theorem tendsto_intFloor_mul_div_ultra {M_seq : ℕ → ℕ} {t : ℝ}
    (hM_top : Tendsto (fun n ↦ (M_seq n : ℝ)) (ultraFilter : Filter ℕ) atTop) :
    Tendsto (fun n ↦ ((⌊t * (M_seq n : ℝ)⌋ : ℤ) : ℝ) / (M_seq n : ℝ))
      (ultraFilter : Filter ℕ) (𝓝 t) := by
  have hM_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (M_seq n : ℝ) :=
    (tendsto_atTop.mp hM_top 1).mono fun _ h ↦ by linarith
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hbig := tendsto_atTop.mp hM_top (2 / ε)
  refine (hM_pos.and hbig).mono fun n ⟨hMp, hMb⟩ ↦ ?_
  rw [Real.dist_eq, abs_lt]
  have h1 : (⌊t * (M_seq n : ℝ)⌋ : ℝ) ≤ t * (M_seq n : ℝ) := Int.floor_le _
  have h2 : t * (M_seq n : ℝ) - 1 < (⌊t * (M_seq n : ℝ)⌋ : ℝ) := by
    linarith [Int.lt_floor_add_one (t * (M_seq n : ℝ))]
  have h3 : (⌊t * (M_seq n : ℝ)⌋ : ℝ) / (M_seq n : ℝ) ≤ t := (div_le_iff₀ hMp).mpr h1
  have h4 : t - 1 / (M_seq n : ℝ) < (⌊t * (M_seq n : ℝ)⌋ : ℝ) / (M_seq n : ℝ) := by
    rw [lt_div_iff₀ hMp]
    have : (t - 1 / (M_seq n : ℝ)) * (M_seq n : ℝ) = t * (M_seq n : ℝ) - 1 := by
      field_simp [ne_of_gt hMp]
    linarith
  have h5 : 1 / (M_seq n : ℝ) < ε := by
    rw [div_lt_iff₀ hMp]
    have : 2 ≤ ε * (M_seq n : ℝ) := by have := (div_le_iff₀ hε).mp hMb; linarith
    linarith
  constructor <;> linarith

/-- **Positive Power Rescaling**: if `w` has infinitesimal positive Gleason norm with Lie direction
`Y`, and `M_pow ≥ 1`, then `w' n = (w n) ^ M_pow` has infinitesimal positive Gleason norm and Lie
direction `c • Y` for some `c > 0`, and satisfies `ν(w n) ≤ (2 / F.δ) * ν(w' n)` a.e. -/
theorem FiniteGleasonFrame.exists_oneParam_pow_smul (F : FiniteGleasonFrame S)
    {w : ∀ n, seq.G n} {Y : LieSpace M.D}
    (hw_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (w n))
    (hw_lim : Tendsto (fun n ↦ gleasonNorm (S.B n) (w n)) (ultraFilter : Filter ℕ) (𝓝 0))
    (hw_Y : ∀ t : ℝ, ∃ g : M.liftSubgroup,
      UltraGroup.mk (fun n ↦
        w n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (w n)⌋₊ : ℕ) : ℝ)⌋) = g.1.1 ∧
      M.projL g = LieSpace.exp (t • Y))
    {M_pow : ℕ} (hM : 1 ≤ M_pow) :
    (∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (w n ^ M_pow)) ∧
    Tendsto (fun n ↦ gleasonNorm (S.B n) (w n ^ M_pow)) (ultraFilter : Filter ℕ) (𝓝 0) ∧
    (∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (w n) ≤ (2 / F.δ) * gleasonNorm (S.B n) (w n ^ M_pow)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, ∃ g : M.liftSubgroup,
      UltraGroup.mk (fun n ↦
        (w n ^ M_pow) ^
          ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (w n ^ M_pow)⌋₊ : ℕ) : ℝ)⌋) =
        g.1.1 ∧
      M.projL g = LieSpace.exp (t • (c • Y)) := by
  have hMR : (0 : ℝ) < (M_pow : ℝ) := by exact_mod_cast hM
  have hsmall : ∀ᶠ n in (ultraFilter : Filter ℕ),
      (M_pow : ℝ) * gleasonNorm (S.B n) (w n) ≤ F.δ / 2 := by
    have hlt := (Metric.tendsto_nhds.mp hw_lim) ((F.δ / 2) / (M_pow : ℝ))
      (div_pos (half_pos F.δ_pos) hMR)
    refine hlt.mono fun n hn ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
    exact le_of_lt ((lt_div_iff₀' hMR).mp hn)
  have hge_ev : ∀ᶠ n in (ultraFilter : Filter ℕ),
      (F.δ / 2) * (M_pow : ℝ) * gleasonNorm (S.B n) (w n) ≤
        gleasonNorm (S.B n) (w n ^ M_pow) :=
    (S.B_props.and (F.escape_sum.and hsmall)).mono fun n ⟨⟨_, h1B, _⟩, hδn, hsm⟩ ↦
      gleasonNorm_pow_ge_of_escape_sum h1B hδn hsm
  have hpos' : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (w n ^ M_pow) :=
    (hw_pos.and hge_ev).mono fun n ⟨hwp, hge⟩ ↦
      lt_of_lt_of_le (mul_pos (mul_pos (half_pos F.δ_pos) hMR) hwp) hge
  have hlim' : Tendsto (fun n ↦ gleasonNorm (S.B n) (w n ^ M_pow))
      (ultraFilter : Filter ℕ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hlt := (Metric.tendsto_nhds.mp hw_lim) (ε / (M_pow : ℝ)) (div_pos hε hMR)
    refine hlt.mono fun n hn ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn ⊢
    exact (gleasonNorm_pow_le (S.B n) (w n) M_pow).trans_lt ((lt_div_iff₀' hMR).mp hn)
  have hrev : ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (w n) ≤ (2 / F.δ) * gleasonNorm (S.B n) (w n ^ M_pow) := by
    refine (hw_pos.and hge_ev).mono fun n ⟨hwp, hge⟩ ↦ ?_
    have h1 : (F.δ / 2) * gleasonNorm (S.B n) (w n) ≤
        (F.δ / 2) * (M_pow : ℝ) * gleasonNorm (S.B n) (w n) := by
      have hM1 : (1 : ℝ) ≤ (M_pow : ℝ) := by exact_mod_cast hM
      have := mul_le_mul_of_nonneg_left hM1 (le_of_lt (half_pos F.δ_pos))
      nlinarith
    have h2 := h1.trans hge
    have h3 := mul_le_mul_of_nonneg_left h2
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt F.δ_pos))
    have hsimp : (2 / F.δ) * ((F.δ / 2) * gleasonNorm (S.B n) (w n)) =
        gleasonNorm (S.B n) (w n) := by field_simp [ne_of_gt F.δ_pos]
    linarith
  refine ⟨hpos', hlim', hrev, ?_⟩
  have hlam_mem : ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (w n ^ M_pow) / gleasonNorm (S.B n) (w n) ∈
        Set.Icc ((F.δ / 2) * (M_pow : ℝ)) (M_pow : ℝ) := by
    refine (hw_pos.and hge_ev).mono fun n ⟨hwp, hge⟩ ↦ ?_
    refine ⟨(le_div_iff₀ hwp).mpr hge, (div_le_iff₀ hwp).mpr (gleasonNorm_pow_le _ _ _)⟩
  obtain ⟨lam, hlam_Icc, hlam_lim⟩ :=
    exists_tendsto_ultraFilter_of_isCompact isCompact_Icc hlam_mem
  have hlam_pos : 0 < lam := lt_of_lt_of_le (mul_pos (half_pos F.δ_pos) hMR) hlam_Icc.1
  let c : ℝ := (M_pow : ℝ) / lam
  have hc_pos : 0 < c := div_pos hMR hlam_pos
  let Mw : ℕ → ℕ := fun n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (w n)⌋₊
  let Mw' : ℕ → ℕ := fun n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (w n ^ M_pow)⌋₊
  have hMw_top : Tendsto (fun n ↦ (Mw n : ℝ)) (ultraFilter : Filter ℕ) atTop :=
    (F.exists_oneParam_of_gleasonNorm_tendsto_zero hw_pos hw_lim).choose_spec.2.1
  have hMw'_top : Tendsto (fun n ↦ (Mw' n : ℝ)) (ultraFilter : Filter ℕ) atTop :=
    (F.exists_oneParam_of_gleasonNorm_tendsto_zero hpos' hlim').choose_spec.2.1
  have hMw_prod := tendsto_rescale_prod_ultra F hw_pos hw_lim
  have hMw'_prod := tendsto_rescale_prod_ultra F hpos' hlim'
  have hMw_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mw n : ℝ) :=
    (tendsto_atTop.mp hMw_top 1).mono fun _ h ↦ by linarith
  have hMw'_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mw' n : ℝ) :=
    (tendsto_atTop.mp hMw'_top 1).mono fun _ h ↦ by linarith
  refine ⟨c, hc_pos, fun t ↦ ?_⟩
  have hfl := tendsto_intFloor_mul_div_ultra (t := t) hMw'_top
  have hratio : Tendsto (fun n ↦
      ((((M_pow : ℤ) * ⌊t * (Mw' n : ℝ)⌋ : ℤ) : ℝ)) / (Mw n : ℝ))
      (ultraFilter : Filter ℕ) (𝓝 (t * c)) := by
    have h1 := (((tendsto_const_nhds (x := (M_pow : ℝ))).mul hfl).mul
      (hMw'_prod.div hMw_prod (by linarith [F.δ_pos]))).div hlam_lim (ne_of_gt hlam_pos)
    have hlim_eq : (M_pow : ℝ) * t * ((F.δ / 2) / (F.δ / 2)) / lam = t * c := by
      dsimp only [c]; field_simp [ne_of_gt F.δ_pos, ne_of_gt hlam_pos]
    rw [hlim_eq] at h1
    refine h1.congr' ?_
    refine (hw_pos.and (hpos'.and (hMw_pos.and hMw'_pos))).mono
      fun n ⟨hwp, hwp', hMwp, hMw'p⟩ ↦ ?_
    dsimp only [Mw, Mw', Pi.div_apply]
    set mw : ℝ := (⌊(F.δ / 2) / gleasonNorm (S.B n) (w n)⌋₊ : ℝ)
    set mw' : ℝ := (⌊(F.δ / 2) / gleasonNorm (S.B n) (w n ^ M_pow)⌋₊ : ℝ)
    have hmw_ne : mw ≠ 0 := ne_of_gt hMwp
    have hmw'_ne : mw' ≠ 0 := ne_of_gt hMw'p
    push_cast
    field_simp [ne_of_gt hwp, ne_of_gt hwp', hmw_ne, hmw'_ne]
  obtain ⟨g, hgeq, hgproj⟩ :=
    F.projL_zpow_of_tendsto_ratio hw_pos hMw_top (hw_Y (t * c)) hratio
  refine ⟨g, ?_, by rw [hgproj, smul_smul]⟩
  rw [← hgeq]
  refine Quotient.sound (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only [Mw']
  rw [← zpow_natCast, ← zpow_mul]

/-- If `y n` and `w n` lie in the same Gleason-zero coset a.e. (`ν(y n * (w n)⁻¹) = 0`),
then `y` shares the exact same rescaled one-parameter Lie direction `Y` as `w`. -/
theorem FiniteGleasonFrame.oneParam_of_gleasonNorm_mul_inv_zero (F : FiniteGleasonFrame S)
    {w y : ∀ n, seq.G n} {Y : LieSpace M.D}
    (hw_Y : ∀ t : ℝ, ∃ g : M.liftSubgroup,
      UltraGroup.mk (fun n ↦
        w n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (w n)⌋₊ : ℕ) : ℝ)⌋) = g.1.1 ∧
      M.projL g = LieSpace.exp (t • Y))
    (hrel : ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (y n * (w n)⁻¹) = 0)
    (hnorm_eq : ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (y n) = gleasonNorm (S.B n) (w n))
    (hmem_ball : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∃ (ρ₀ : ℝ) (hBinv : (S.B n)⁻¹ = S.B n)
        (_ : (gleasonCoreIn (S.B n) hBinv ρ₀).Normal),
        w n ∈ gleasonBallSubgroup (S.B n) ρ₀ ∧ y n ∈ gleasonBallSubgroup (S.B n) ρ₀) :
    ∀ t : ℝ, ∃ g : M.liftSubgroup,
      UltraGroup.mk (fun n ↦
        y n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (y n)⌋₊ : ℕ) : ℝ)⌋) = g.1.1 ∧
      M.projL g = LieSpace.exp (t • Y) := fun t ↦ by
  obtain ⟨g, hgeq, hgproj⟩ := hw_Y t
  let k : ℕ → ℤ := fun n ↦
    ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (y n)⌋₊ : ℕ) : ℝ)⌋
  have hdiff0 : ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) ((y n ^ k n) * (w n ^ k n)⁻¹) = 0 := by
    refine (hrel.and hmem_ball).mono fun n ⟨hr0, ρ₀, hBinv, hinst, hwB, hyB⟩ ↦ ?_
    let _ := hinst
    let qmk : gleasonBallSubgroup (S.B n) ρ₀ →*
        gleasonBallSubgroup (S.B n) ρ₀ ⧸ gleasonCoreIn (S.B n) hBinv ρ₀ :=
      QuotientGroup.mk' _
    have hq_eq : qmk ⟨y n, hyB⟩ = qmk ⟨w n, hwB⟩ := by
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
      refine (quotGleasonNorm_eq_zero_iff _).mp ?_
      change quotGleasonNorm (S.B n) hBinv ρ₀ (QuotientGroup.mk _) = 0
      rw [quotGleasonNorm_mk]
      exact hr0
    let z_sub : gleasonBallSubgroup (S.B n) ρ₀ :=
      ⟨y n, hyB⟩ ^ k n * (⟨w n, hwB⟩ ^ k n)⁻¹
    have hz_val : z_sub.1 = (y n ^ k n) * (w n ^ k n)⁻¹ := by
      simp [z_sub]
    rw [← hz_val, ← quotGleasonNorm_mk (hBinv := hBinv) (ρ := ρ₀) z_sub]
    change quotGleasonNorm (S.B n) hBinv ρ₀ (qmk z_sub) = 0
    have hqz : qmk z_sub = 1 := by
      dsimp only [z_sub]
      rw [map_mul, map_inv, map_zpow, map_zpow, hq_eq, mul_inv_cancel]
    rw [hqz, quotGleasonNorm_one]
  have hlim0 : Tendsto (fun n ↦ gleasonNorm (S.B n) ((y n ^ k n) * (w n ^ k n)⁻¹))
      (ultraFilter : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.congr' (hdiff0.mono fun _ h ↦ h.symm)
  obtain ⟨gd, hgd_eq, hgd_1⟩ := F.tendsto_gleasonNorm_zero_iff_projL_eq_one.mp hlim0
  refine ⟨gd * g, ?_, by rw [map_mul, hgd_1, one_mul, hgproj]⟩
  change UltraGroup.mk (fun n ↦ y n ^ k n) = gd.1.1 * g.1.1
  rw [← hgd_eq, ← hgeq]
  refine Quotient.sound (hnorm_eq.mono fun n hne ↦ ?_)
  dsimp only [k]
  rw [hne]; group

/-- Linear independence is preserved when prepending a vector outside the span. -/
theorem linearIndependent_finCons {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    {X : Fin k → E} {v : E} (hli : LinearIndependent ℝ X)
    (hv : v ∉ Submodule.span ℝ (Set.range X)) :
    LinearIndependent ℝ (Fin.cons v X) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  rw [Fin.sum_univ_succ] at hg
  simp only [Fin.cons_zero, Fin.cons_succ] at hg
  have hg0 : g 0 = 0 := by
    by_contra h0
    have hv_eq : v = -(g 0)⁻¹ • ∑ i : Fin k, g i.succ • X i := by
      have h1 : g 0 • v = -∑ i : Fin k, g i.succ • X i := eq_neg_of_add_eq_zero_left hg
      calc v = (g 0)⁻¹ • (g 0 • v) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
        _ = (g 0)⁻¹ • (-∑ i : Fin k, g i.succ • X i) := by rw [h1]
        _ = -(g 0)⁻¹ • ∑ i : Fin k, g i.succ • X i := by rw [smul_neg, neg_smul]
    have hmem : v ∈ Submodule.span ℝ (Set.range X) := by
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    exact hv hmem
  rw [hg0, zero_smul, zero_add] at hg
  have hgtail := Fintype.linearIndependent_iff.mp hli (fun i ↦ g i.succ) hg
  intro i
  exact Fin.cases hg0 hgtail i

end ProgressivePassHelpers

/-! ### Pass 1 Inductive Structure and Base Stage -/

section ProgressiveStageDef

variable {seq : ApproxSeq} {M : LieQuotient seq} {S : LieSandwich M}

/-- Inductive invariant for Pass 1 of the Breuillard–Green–Tao progressive basis construction at
stage `k`: `k` linearly independent, raw upper-triangular generators stored in reversed order
(`u 0 = w'_{k-1}, ..., u (k-1) = w'_0`), together with their minimal-norm pre-powers `w j` and
below-threshold power-representability witnesses `E_prev j, C_prev j`. -/
structure ProgressiveStage (F : FiniteGleasonFrame S) (ρ : ℝ) (k : ℕ) where
  /-- Generators `u 0, ..., u (k-1)` in reversed order (`u 0` largest, `u (k-1)` smallest). -/
  u : Fin k → ∀ n, seq.G n
  /-- Rescaled Lie directions of `u`. -/
  X : Fin k → LieSpace M.D
  /-- Linear independence of `X` in `LieSpace M.D`. -/
  hli : LinearIndependent ℝ X
  /-- Positivity of generator Gleason norms a.e. -/
  hu_pos : ∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (u i n)
  /-- Infinitesimality of generator Gleason norms. -/
  hu_lim : ∀ i, Tendsto (fun n ↦ gleasonNorm (S.B n) (u i n))
    (ultraFilter : Filter ℕ) (𝓝 0)
  /-- Rescaled one-parameter limits of `u i` equal `exp(t • X i)`. -/
  hu_X : ∀ i (t : ℝ), ∃ g : M.liftSubgroup,
    UltraGroup.mk (fun n ↦
      u i n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊ : ℕ) : ℝ)⌋) =
      g.1.1 ∧
    M.projL g = LieSpace.exp (t • X i)
  /-- Raw upper-triangularity constant `cRaw ≥ 0`. -/
  cRaw : ℝ
  /-- Nonnegativity of `cRaw`. -/
  hC_raw : 0 ≤ cRaw
  /-- Raw upper-triangular commutator relations in `Q_n` a.e. -/
  hraw : ∀ᶠ n in (ultraFilter : Filter ℕ),
    ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
      (hu_mem : ∀ i : Fin k, u i n ∈ gleasonBallSubgroup (S.B n) ρ),
      ∀ i j : Fin k, i < j → ∀ b₁ b₂ : Bool,
        ⁅signedGen (QuotientGroup.mk ⟨u i n, hu_mem i⟩ :
            gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) b₁,
          signedGen (QuotientGroup.mk ⟨u j n, hu_mem j⟩ :
            gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) b₂⁆ ∈
          noncommProgression
            (tailGen (fun l ↦ (QuotientGroup.mk ⟨u l n, hu_mem l⟩ :
              gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)) j)
            (fun m ↦ cRaw * gleasonNorm (S.B n) (u i n) * gleasonNorm (S.B n) (u j n) /
              gleasonNorm (S.B n) (u (tailIdx j m) n))
  /-- Minimal-norm pre-power witnesses `w j` (with `u j n = (w j n) ^ mPow j`). -/
  w : Fin k → ∀ n, seq.G n
  /-- Positivity of `w j` Gleason norms a.e. -/
  hw_pos : ∀ j, ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (w j n)
  /-- Infinitesimality of `w j` Gleason norms. -/
  hw_lim : ∀ j, Tendsto (fun n ↦ gleasonNorm (S.B n) (w j n))
    (ultraFilter : Filter ℕ) (𝓝 0)
  /-- Commutator-power exponents `mPow j ≥ 1`. -/
  mPow : Fin k → ℕ
  /-- Positivity `1 ≤ mPow j`. -/
  hM_pow : ∀ j, 1 ≤ mPow j
  /-- Relation `u j n = (w j n) ^ mPow j`. -/
  hu_eq_pow : ∀ j n, u j n = (w j n) ^ mPow j
  /-- Non-increasing norm ordering `ν(w j n) ≤ ν(w i n)` for `i < j` a.e. -/
  hmono_w : ∀ i j : Fin k, i < j → ∀ᶠ n in (ultraFilter : Filter ℕ),
    gleasonNorm (S.B n) (w j n) ≤ gleasonNorm (S.B n) (w i n)
  /-- Power exponents `ePrev j ≥ 1` for below-`ν(w j)` representability in `tailGen u j`. -/
  ePrev : Fin k → ℕ
  /-- Positivity `1 ≤ ePrev j`. -/
  hE_prev : ∀ j, 1 ≤ ePrev j
  /-- Divisibility chain: every `ePrev j` divides `ePrev 0`. -/
  hE_div : ∀ (hk : 0 < k) (j : Fin k), ePrev j ∣ ePrev ⟨0, hk⟩
  /-- Base exponent `ePrev (k - 1) = 1` (ensuring `{ν < ν(w_0)} = {1}`). -/
  hE_last : ∀ hk : 0 < k, ePrev ⟨k - 1, Nat.sub_lt hk one_pos⟩ = 1
  /-- Representability scale constants `cPrev j > 0`. -/
  cPrev : Fin k → ℝ
  /-- Positivity `0 < cPrev j`. -/
  hC_prev : ∀ j, 0 < cPrev j
  /-- Below-threshold representability: every `q ∈ Q_n` with `ν(q) < ν(w j n)` has
  `q ^ ePrev j` in `tailGen uq j` at scale `cPrev j * ν(q) / ν(u (tailIdx j l) n)`. -/
  hmin : ∀ j : Fin k, ∀ᶠ n in (ultraFilter : Filter ℕ),
    ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
      (hu_mem : ∀ i : Fin k, u i n ∈ gleasonBallSubgroup (S.B n) ρ),
      ∀ q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ,
        quotGleasonNorm (S.B n) hBinv ρ q < gleasonNorm (S.B n) (w j n) →
        q ^ ePrev j ∈ noncommProgression
          (tailGen (fun l ↦ (QuotientGroup.mk ⟨u l n, hu_mem l⟩ :
            gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)) j)
          (fun l ↦ cPrev j * quotGleasonNorm (S.B n) hBinv ρ q /
            gleasonNorm (S.B n) (u (tailIdx j l) n))

/-- Base stage `k = 0` of Pass 1 (empty basis). -/
noncomputable def progressiveStageZero (F : FiniteGleasonFrame S) (ρ : ℝ) :
    ProgressiveStage F ρ 0 where
  u := Fin.elim0
  X := Fin.elim0
  hli := linearIndependent_empty_type
  hu_pos := fun i ↦ Fin.elim0 i
  hu_lim := fun i ↦ Fin.elim0 i
  hu_X := fun i ↦ Fin.elim0 i
  cRaw := 0
  hC_raw := le_rfl
  hraw := Filter.Eventually.of_forall fun _ _ _ _ i ↦ Fin.elim0 i
  w := Fin.elim0
  hw_pos := fun i ↦ Fin.elim0 i
  hw_lim := fun i ↦ Fin.elim0 i
  mPow := Fin.elim0
  hM_pow := fun i ↦ Fin.elim0 i
  hu_eq_pow := fun i ↦ Fin.elim0 i
  hmono_w := fun i ↦ Fin.elim0 i
  ePrev := Fin.elim0
  hE_prev := fun i ↦ Fin.elim0 i
  hE_div := fun hk ↦ False.elim (Nat.lt_irrefl 0 hk)
  hE_last := fun hk ↦ False.elim (Nat.lt_irrefl 0 hk)
  cPrev := Fin.elim0
  hC_prev := fun i ↦ Fin.elim0 i
  hmin := fun i ↦ Fin.elim0 i

/-- Uniform ordering constant for a nonempty `ProgressiveStage`:
`ν(u i n) ≤ C_ord * ν(w 0 n)` a.e. -/
theorem ProgressiveStage.exists_ord_bound {F : FiniteGleasonFrame S} {ρ : ℝ} {k : ℕ}
    (st : ProgressiveStage F ρ k) (hk : 0 < k) :
    ∃ C_ord : ℝ, 1 ≤ C_ord ∧ ∀ i : Fin k, ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (st.u i n) ≤ C_ord * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n) := by
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let Mmax : ℕ := Finset.univ.sup' hne st.mPow
  have hMmax_ge : 1 ≤ Mmax :=
    (st.hM_pow ⟨0, hk⟩).trans (Finset.le_sup' st.mPow (Finset.mem_univ ⟨0, hk⟩))
  refine ⟨(Mmax : ℝ), by exact_mod_cast hMmax_ge, fun i ↦ ?_⟩
  have hmono_i : ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (st.w i n) ≤ gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n) := by
    by_cases hi0 : i = ⟨0, hk⟩
    · subst hi0; exact Filter.Eventually.of_forall fun _ ↦ le_rfl
    · have hlt : (⟨0, hk⟩ : Fin k) < i := by
        change 0 < i.1; exact Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0)
      exact st.hmono_w ⟨0, hk⟩ i hlt
  refine hmono_i.mono fun n hle ↦ ?_
  rw [st.hu_eq_pow i n]
  have hpow := gleasonNorm_pow_le (S.B n) (st.w i n) (st.mPow i)
  have hMi : (st.mPow i : ℝ) ≤ (Mmax : ℝ) := by
    exact_mod_cast Finset.le_sup' st.mPow (Finset.mem_univ i)
  calc gleasonNorm (S.B n) (st.w i n ^ st.mPow i)
      ≤ (st.mPow i : ℝ) * gleasonNorm (S.B n) (st.w i n) := hpow
    _ ≤ (Mmax : ℝ) * gleasonNorm (S.B n) (st.w ⟨0, hk⟩ n) :=
        mul_le_mul hMi hle (gleasonNorm_nonneg _ _) (by exact_mod_cast (Nat.zero_le Mmax))

end ProgressiveStageDef

/-! ### Minimal Non-Representable Witness and Commutator Power Lifting -/

section ProgressivePassSteps

variable {seq : ApproxSeq} {M : LieQuotient seq} {S : LieSandwich M}

/-- Dependent `Fin.cons` for sequences `∀ n, seq.G n`. -/
def consSeq {k : ℕ} (a : ∀ n, seq.G n) (u : Fin k → ∀ n, seq.G n) :
    Fin (k + 1) → ∀ n, seq.G n :=
  Fin.cons (α := fun _ ↦ ∀ n, seq.G n) a u

@[simp] lemma consSeq_zero {k : ℕ} (a : ∀ n, seq.G n) (u : Fin k → ∀ n, seq.G n) :
    consSeq a u 0 = a := rfl

@[simp] lemma consSeq_succ {k : ℕ} (a : ∀ n, seq.G n) (u : Fin k → ∀ n, seq.G n)
    (i : Fin k) :
    consSeq a u i.succ = u i := rfl

/-- Equality of `noncommProgression` across equal rank expressions via `Fin.cast`. -/
theorem noncommProgression_congr_fin {G : Type*} [Group G] {r₁ r₂ : ℕ} (h : r₁ = r₂)
    {u₁ : Fin r₁ → G} {u₂ : Fin r₂ → G}
    {N₁ : Fin r₁ → ℝ} {N₂ : Fin r₂ → ℝ}
    (hu : ∀ i : Fin r₁, u₁ i = u₂ (i.cast h))
    (hN : ∀ i : Fin r₁, N₁ i = N₂ (i.cast h)) :
    noncommProgression u₁ N₁ = noncommProgression u₂ N₂ := by
  subst h
  have hu' : u₁ = u₂ := funext hu
  have hN' : N₁ = N₂ := funext hN
  rw [hu', hN']

lemma tailIdx_finSucc_cast {k : ℕ} (j : Fin k)
    (l : Fin ((k + 1) - (j.succ.1 + 1))) :
    tailIdx j.succ l =
      (tailIdx j (l.cast (by simp only [Fin.val_succ]; omega))).succ := by
  apply Fin.ext
  simp only [val_tailIdx, Fin.val_succ, Fin.val_cast]
  omega

lemma tailIdx_zero_cast {k : ℕ}
    (l : Fin ((k + 1) - ((0 : Fin (k + 1)).1 + 1))) :
    tailIdx (0 : Fin (k + 1)) l =
      (l.cast (by simp only [Fin.val_zero]; omega)).succ := by
  apply Fin.ext
  change (0 : Fin (k + 1)).1 + 1 + l.1 = l.1 + 1
  simp only [Fin.val_zero]
  omega

lemma span_range_ne_top_of_lt_finrank {k : ℕ} (X : Fin k → LieSpace M.D)
    (hkd : k < Module.finrank ℝ (LieSpace M.D)) :
    Submodule.span ℝ (Set.range X) ≠ ⊤ := by
  classical
  intro htop
  have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range X)) ≤ k := by
    have h1 := finrank_span_le_card (R := ℝ) (Set.range X)
    have h2 : (Set.range X).toFinset.card ≤ Fintype.card (Fin k) := by
      rw [Set.toFinset_range]; exact Finset.card_image_le
    simpa [Fintype.card_fin] using h1.trans h2
  rw [htop, finrank_top] at hle
  omega

/-- **Minimal Non-Representable Witness**: given `st : ProgressiveStage F ρ k` with
`k < finrank ℝ (LieSpace M.D)` and any parameters `E_new ≥ 1`, `C_new > 0`, `0 < ρ_new ≤ ρ`,
there exists a sequence `w_new` of infinitesimal positive Gleason norm `< ρ_new` that is a.e.
minimal-norm among elements of `{q ∈ Q_n | ν(q) < ρ_new}` failing `IsGoodElt`. -/
theorem ProgressiveStage.exists_minimal_bad_elt {F : FiniteGleasonFrame S} {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ F.δ) {k : ℕ} (st : ProgressiveStage F ρ k)
    (hkd : k < Module.finrank ℝ (LieSpace M.D))
    {E_new : ℕ} (hE_new : 1 ≤ E_new) {C_new ρ_new : ℝ}
    (hC_new : 0 < C_new) (hρ_new_pos : 0 < ρ_new) (hρ_new_le : ρ_new ≤ ρ) :
    ∃ w_new : ∀ n, seq.G n,
      (∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (w_new n)) ∧
      Tendsto (fun n ↦ gleasonNorm (S.B n) (w_new n)) (ultraFilter : Filter ℕ) (𝓝 0) ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ), gleasonNorm (S.B n) (w_new n) < ρ_new) ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
          (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
          (hw_mem : w_new n ∈ gleasonBallSubgroup (S.B n) ρ),
          ¬ IsGoodElt hBinv ρ (fun i ↦ st.u i n) hu_mem E_new C_new
            (QuotientGroup.mk ⟨w_new n, hw_mem⟩)) ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
          (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
          (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
          quotGleasonNorm (S.B n) hBinv ρ q < gleasonNorm (S.B n) (w_new n) →
          IsGoodElt hBinv ρ (fun i ↦ st.u i n) hu_mem E_new C_new q) := by
  classical
  obtain ⟨v, Y, hv_pos, hv_lim, hY_not, hv_Y⟩ :=
    F.exists_infinitesimal_dir_outside (span_range_ne_top_of_lt_finrank st.X hkd)
  have hu_lt_ρ : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ i : Fin k, gleasonNorm (S.B n) (st.u i n) < ρ := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have hlt := (Metric.tendsto_nhds.mp (st.hu_lim i)) ρ hρ_pos
    exact hlt.mono fun n hn ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
  have hv_lt_ρnew : ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (v n) < ρ_new := by
    have hlt := (Metric.tendsto_nhds.mp hv_lim) ρ_new hρ_new_pos
    exact hlt.mono fun n hn ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
  have hv_not_good : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
        (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
        (hv_mem : v n ∈ gleasonBallSubgroup (S.B n) ρ),
        ¬ IsGoodElt hBinv ρ (fun i ↦ st.u i n) hu_mem E_new C_new
          (QuotientGroup.mk ⟨v n, hv_mem⟩) := by
    by_contra hnot
    have hgood : ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∃ (hBinv : (S.B n)⁻¹ = S.B n) (_ : (gleasonCoreIn (S.B n) hBinv ρ).Normal)
          (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
          (hv_mem : v n ∈ gleasonBallSubgroup (S.B n) ρ),
          IsGoodElt hBinv ρ (fun i ↦ st.u i n) hu_mem E_new C_new
            (QuotientGroup.mk ⟨v n, hv_mem⟩) := by
      refine (Ultrafilter.eventually_not.mpr hnot).mono fun n hn ↦ ?_
      push Not at hn
      exact hn
    have hspan := F.mem_span_of_pow_mem_noncommProgression_of_raw_upperTriangular
      st.hu_pos st.hu_lim st.hu_X hv_pos hv_lim hv_Y st.hC_raw hC_new hE_new st.hraw hgood
    exact hY_not hspan
  have hu_pos_all : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ i : Fin k, 0 < gleasonNorm (S.B n) (st.u i n) :=
    Filter.eventually_all.mpr st.hu_pos
  have hex_min : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∃ g : seq.G n,
        0 < gleasonNorm (S.B n) g ∧
        gleasonNorm (S.B n) g ≤ gleasonNorm (S.B n) (v n) ∧
        gleasonNorm (S.B n) g < ρ_new ∧
        (∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
          (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
          (hg_mem : g ∈ gleasonBallSubgroup (S.B n) ρ),
          ¬ IsGoodElt hBinv ρ (fun i ↦ st.u i n) hu_mem E_new C_new
            (QuotientGroup.mk ⟨g, hg_mem⟩)) ∧
        (∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
          (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
          (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
          quotGleasonNorm (S.B n) hBinv ρ q < gleasonNorm (S.B n) g →
          IsGoodElt hBinv ρ (fun i ↦ st.u i n) hu_mem E_new C_new q) := by
    refine (S.B_props.and (F.escape_sum.and (F.conj_le.and (hu_lt_ρ.and (hu_pos_all.and
        (hv_lt_ρnew.and hv_not_good)))))).mono
      fun n ⟨⟨hBfin, _, hBinv⟩, hδn, hconjn, huρ, hupos, hvρ, hvbad⟩ ↦ ?_
    let _ : (gleasonCoreIn (S.B n) hBinv ρ).Normal := normal_gleasonCoreIn hρ_le hδn hconjn
    have hu_mem0 : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ :=
      fun i ↦ Subgroup.subset_closure (huρ i)
    have hv_mem0 : v n ∈ gleasonBallSubgroup (S.B n) ρ :=
      Subgroup.subset_closure (lt_of_lt_of_le hvρ hρ_new_le)
    let Q := gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ
    let S_bad : Set Q :=
      {q : Q | quotGleasonNorm (S.B n) hBinv ρ q < ρ_new ∧
        ¬ IsGoodElt hBinv ρ (fun i ↦ st.u i n) hu_mem0 E_new C_new q}
    have hSfin : S_bad.Finite :=
      (finite_quotGleasonBall hBfin hBinv hρ_le hδn).subset fun _ hq ↦
        lt_of_lt_of_le hq.1 hρ_new_le
    let qv : Q := QuotientGroup.mk ⟨v n, hv_mem0⟩
    have hqv_mem : qv ∈ hSfin.toFinset :=
      hSfin.mem_toFinset.mpr ⟨by simpa [qv] using hvρ, hvbad hBinv hu_mem0 hv_mem0⟩
    obtain ⟨qmin, hqmin_mem, hqmin_le⟩ :=
      Finset.exists_min_image hSfin.toFinset (quotGleasonNorm (S.B n) hBinv ρ) ⟨qv, hqv_mem⟩
    have hqmin_spec := hSfin.mem_toFinset.mp hqmin_mem
    obtain ⟨g_sub, hg_eq⟩ := QuotientGroup.mk_surjective qmin
    have hnorm_eq : gleasonNorm (S.B n) g_sub.1 = quotGleasonNorm (S.B n) hBinv ρ qmin := by
      rw [← hg_eq, quotGleasonNorm_mk]
    have hqmin_ne1 : qmin ≠ 1 := by
      intro h1
      apply hqmin_spec.2
      rw [h1]
      dsimp only [IsGoodElt]
      rw [one_pow, quotGleasonNorm_one, mul_zero]
      exact one_mem_noncommProgression _ fun _ ↦ by simp
    have hg_pos : 0 < gleasonNorm (S.B n) g_sub.1 := by
      rw [hnorm_eq]
      exact lt_of_le_of_ne (quotGleasonNorm_nonneg _)
        (Ne.symm (mt (quotGleasonNorm_eq_zero_iff qmin).mp hqmin_ne1))
    have hg_le_v : gleasonNorm (S.B n) g_sub.1 ≤ gleasonNorm (S.B n) (v n) := by
      rw [hnorm_eq]
      exact (hqmin_le qv hqv_mem).trans_eq (quotGleasonNorm_mk ⟨v n, hv_mem0⟩)
    refine ⟨g_sub.1, hg_pos, hg_le_v, hnorm_eq.symm ▸ hqmin_spec.1, ?_, ?_⟩
    · intro hBinv' _ hu_mem' hg_mem'
      have hq_same : (QuotientGroup.mk ⟨g_sub.1, hg_mem'⟩ : Q) = qmin := by
        rw [← hg_eq]
      simpa only [hq_same] using hqmin_spec.2
    · intro hBinv' _ hu_mem' q hqlt
      by_contra hbad_q
      have hq_lt_ρnew : quotGleasonNorm (S.B n) hBinv ρ q < ρ_new :=
        lt_trans hqlt (hnorm_eq.symm ▸ hqmin_spec.1)
      have hq_in : q ∈ hSfin.toFinset := hSfin.mem_toFinset.mpr ⟨hq_lt_ρnew, hbad_q⟩
      have hle := hqmin_le q hq_in
      linarith
  let w_new : ∀ n, seq.G n := fun n ↦
    if h : ∃ g : seq.G n,
        0 < gleasonNorm (S.B n) g ∧
        gleasonNorm (S.B n) g ≤ gleasonNorm (S.B n) (v n) ∧
        gleasonNorm (S.B n) g < ρ_new ∧
        (∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
          (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
          (hg_mem : g ∈ gleasonBallSubgroup (S.B n) ρ),
          ¬ IsGoodElt hBinv ρ (fun i ↦ st.u i n) hu_mem E_new C_new
            (QuotientGroup.mk ⟨g, hg_mem⟩)) ∧
        (∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
          (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
          (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
          quotGleasonNorm (S.B n) hBinv ρ q < gleasonNorm (S.B n) g →
          IsGoodElt hBinv ρ (fun i ↦ st.u i n) hu_mem E_new C_new q)
    then h.choose else 1
  have hw_ev : ∀ᶠ n in (ultraFilter : Filter ℕ),
      0 < gleasonNorm (S.B n) (w_new n) ∧
      gleasonNorm (S.B n) (w_new n) ≤ gleasonNorm (S.B n) (v n) ∧
      gleasonNorm (S.B n) (w_new n) < ρ_new ∧
      (∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
        (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
        (hg_mem : w_new n ∈ gleasonBallSubgroup (S.B n) ρ),
        ¬ IsGoodElt hBinv ρ (fun i ↦ st.u i n) hu_mem E_new C_new
          (QuotientGroup.mk ⟨w_new n, hg_mem⟩)) ∧
      (∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
        (hu_mem : ∀ i : Fin k, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
        (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
        quotGleasonNorm (S.B n) hBinv ρ q < gleasonNorm (S.B n) (w_new n) →
        IsGoodElt hBinv ρ (fun i ↦ st.u i n) hu_mem E_new C_new q) :=
    hex_min.mono fun n hn ↦ by
      simpa only [w_new, dite_eq_left_of_eq_true (eq_true hn)] using hn.choose_spec
  have hw_lim : Tendsto (fun n ↦ gleasonNorm (S.B n) (w_new n))
      (ultraFilter : Filter ℕ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hv_sm := (Metric.tendsto_nhds.mp hv_lim) ε hε
    refine (hw_ev.and hv_sm).mono fun n ⟨⟨_, hle, _, _, _⟩, hvn⟩ ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hvn ⊢
    exact lt_of_le_of_lt hle hvn
  exact ⟨w_new, hw_ev.mono fun _ h ↦ h.1, hw_lim, hw_ev.mono fun _ h ↦ h.2.2.1,
    hw_ev.mono fun _ h ↦ h.2.2.2.1, hw_ev.mono fun _ h ↦ h.2.2.2.2⟩

/-- **Commutator Power Lifting**: given `st : ProgressiveStage F ρ k`, a new infinitesimal witness
`w_new`, and `E_new ≥ 1` divisible by all `st.ePrev j`, there exist `M_new ≥ 1` and
`C_raw_new ≥ 0` such that `consSeq (fun n ↦ w_new n ^ M_new) st.u` is raw
`C_raw_new`-upper-triangular in `Q_n` a.e. -/
theorem ProgressiveStage.exists_raw_upperTriangular_cons {F : FiniteGleasonFrame S} {ρ : ℝ}
    (hρ_pos : 0 < ρ) {s : ℕ}
    (hnilQ : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal],
        IsNilpotentOfStep (gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) s)
    {k : ℕ} (st : ProgressiveStage F ρ k)
    {w_new : ∀ n, seq.G n}
    (hw_lim : Tendsto (fun n ↦ gleasonNorm (S.B n) (w_new n)) (ultraFilter : Filter ℕ) (𝓝 0))
    {E_new : ℕ} (hE_new : 1 ≤ E_new) (hdiv : ∀ j : Fin k, st.ePrev j ∣ E_new) :
    ∃ (M_new : ℕ) (C_raw_new : ℝ), 1 ≤ M_new ∧ 0 ≤ C_raw_new ∧
      ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
          (hu_mem : ∀ i : Fin (k + 1),
            consSeq (fun m ↦ w_new m ^ M_new) st.u i n ∈ gleasonBallSubgroup (S.B n) ρ),
          ∀ i j : Fin (k + 1), i < j → ∀ b₁ b₂ : Bool,
            ⁅signedGen (QuotientGroup.mk
                ⟨consSeq (fun m ↦ w_new m ^ M_new) st.u i n, hu_mem i⟩ :
                gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) b₁,
              signedGen (QuotientGroup.mk
                ⟨consSeq (fun m ↦ w_new m ^ M_new) st.u j n, hu_mem j⟩ :
                gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) b₂⁆ ∈
              noncommProgression
                (tailGen (fun l ↦ (QuotientGroup.mk
                  ⟨consSeq (fun m ↦ w_new m ^ M_new) st.u l n, hu_mem l⟩ :
                  gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)) j)
                (fun m ↦ C_raw_new *
                  gleasonNorm (S.B n) (consSeq (fun m ↦ w_new m ^ M_new) st.u i n) *
                  gleasonNorm (S.B n) (consSeq (fun m ↦ w_new m ^ M_new) st.u j n) /
                  gleasonNorm (S.B n)
                    (consSeq (fun m ↦ w_new m ^ M_new) st.u (tailIdx j m) n)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, 0, le_rfl, le_rfl, Filter.Eventually.of_forall fun _ _ _ _ i j hij ↦ ?_⟩
    exact False.elim (by omega)
  obtain ⟨M_new, L_comm, hM_new, -, hL_lcs, hcomm_eq⟩ :=
    exists_commutator_pow_left_eq_prod_pow s E_new hE_new
  obtain ⟨C_L, R_L, hR_L, hL_bd⟩ := exists_quotGleasonNorm_list_eval_comm_le hL_lcs
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let D_max : ℝ := Finset.univ.sup' hne fun j : Fin k ↦
    ((E_new / st.ePrev j : ℕ) : ℝ) * st.cPrev j
  have hD_nn : 0 ≤ D_max := by
    refine le_trans ?_ (Finset.le_sup' (f := fun j : Fin k ↦
      ((E_new / st.ePrev j : ℕ) : ℝ) * st.cPrev j) (Finset.mem_univ ⟨0, hk⟩))
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (st.hC_prev ⟨0, hk⟩))
  let C_new0 : ℝ :=
    (L_comm.length : ℝ) * D_max * (C_L : ℝ) * F.cConj * F.cComm * (2 / F.δ)
  have hC_new0_nn : 0 ≤ C_new0 := by
    have h1 : 0 ≤ F.cConj := le_trans zero_le_one F.cConj_ge_one
    have h2 : 0 ≤ F.cComm := le_of_lt F.cComm_pos
    have h3 : 0 ≤ 2 / F.δ := div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt F.δ_pos)
    dsimp only [C_new0]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (Nat.cast_nonneg _) hD_nn) (Nat.cast_nonneg _)) h1) h2) h3
  let C_raw_new : ℝ := max st.cRaw C_new0
  have hC_raw_nn : 0 ≤ C_raw_new := le_trans st.hC_raw (le_max_left _ _)
  refine ⟨M_new, C_raw_new, hM_new, hC_raw_nn, ?_⟩
  have hsmall_pow : ∀ᶠ n in (ultraFilter : Filter ℕ),
      (M_new : ℝ) * gleasonNorm (S.B n) (w_new n) ≤ F.δ / 2 := by
    have hMR : (0 : ℝ) < (M_new : ℝ) := by exact_mod_cast hM_new
    have hlt := (Metric.tendsto_nhds.mp hw_lim) ((F.δ / 2) / (M_new : ℝ))
      (div_pos (half_pos F.δ_pos) hMR)
    exact hlt.mono fun n hn ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
      exact le_of_lt ((lt_div_iff₀' hMR).mp hn)
  have hrev_pow : ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (w_new n) ≤ (2 / F.δ) * gleasonNorm (S.B n) (w_new n ^ M_new) := by
    refine (S.B_props.and (F.escape_sum.and hsmall_pow)).mono
      fun n ⟨⟨_, h1B, _⟩, hδn, hsm⟩ ↦ ?_
    have hge := gleasonNorm_pow_ge_of_escape_sum h1B hδn hsm
    have hM1 : (1 : ℝ) ≤ (M_new : ℝ) := by exact_mod_cast hM_new
    have h1 : (F.δ / 2) * gleasonNorm (S.B n) (w_new n) ≤
        gleasonNorm (S.B n) (w_new n ^ M_new) := by
      have hfac := mul_le_mul_of_nonneg_left hM1 (le_of_lt (half_pos F.δ_pos))
      have := mul_le_mul_of_nonneg_right hfac (gleasonNorm_nonneg (S.B n) (w_new n))
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt F.δ_pos))
    have hsimp : (2 / F.δ) * ((F.δ / 2) * gleasonNorm (S.B n) (w_new n)) =
        gleasonNorm (S.B n) (w_new n) := by field_simp [ne_of_gt F.δ_pos]
    linarith
  have hsmall_L : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ j : Fin k,
        (R_L : ℝ) * (gleasonNorm (S.B n) (w_new n) + gleasonNorm (S.B n) (st.u j n)) < F.δ ∧
        (C_L : ℝ) * F.cConj * F.cComm * (st.mPow j : ℝ) *
          gleasonNorm (S.B n) (w_new n) < 1 := by
    refine Filter.eventually_all.mpr fun j ↦ ?_
    have hRpos : (0 : ℝ) < (R_L : ℝ) := by exact_mod_cast hR_L
    have hw1 := (Metric.tendsto_nhds.mp hw_lim) (F.δ / (2 * (R_L : ℝ)))
      (by have := F.δ_pos; positivity)
    have hu1 := (Metric.tendsto_nhds.mp (st.hu_lim j)) (F.δ / (2 * (R_L : ℝ)))
      (by have := F.δ_pos; positivity)
    let K_j : ℝ := (C_L : ℝ) * F.cConj * F.cComm * (st.mPow j : ℝ) + 1
    have hKj_pos : 0 < K_j := by
      have h1 : 0 ≤ F.cConj := le_trans zero_le_one F.cConj_ge_one
      have h2 : 0 ≤ F.cComm := le_of_lt F.cComm_pos
      have h3 : 0 ≤ (C_L : ℝ) * F.cConj * F.cComm * (st.mPow j : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h1) h2) (Nat.cast_nonneg _)
      dsimp only [K_j]; linarith
    have hw2 := (Metric.tendsto_nhds.mp hw_lim) (1 / K_j) (one_div_pos.mpr hKj_pos)
    refine (hw1.and (hu1.and hw2)).mono fun n ⟨hw1n, hu1n, hw2n⟩ ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hw1n hu1n hw2n
    constructor
    · have hsum : gleasonNorm (S.B n) (w_new n) + gleasonNorm (S.B n) (st.u j n) <
          F.δ / (R_L : ℝ) := by
        have hadd := add_lt_add hw1n hu1n
        have hsimp : F.δ / (2 * (R_L : ℝ)) + F.δ / (2 * (R_L : ℝ)) = F.δ / (R_L : ℝ) := by
          field_simp [ne_of_gt hRpos]; ring
        linarith
      exact (lt_div_iff₀' hRpos).mp hsum
    · have hlt := (lt_div_iff₀' hKj_pos).mp hw2n
      dsimp only [K_j] at hlt
      nlinarith [gleasonNorm_nonneg (S.B n) (w_new n)]
  have hw_lt_ρ : ∀ᶠ n in (ultraFilter : Filter ℕ), gleasonNorm (S.B n) (w_new n) < ρ :=
    ((Metric.tendsto_nhds.mp hw_lim) ρ hρ_pos).mono fun n hn ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
  have hst_wpos : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ j : Fin k, 0 < gleasonNorm (S.B n) (st.w j n) :=
    Filter.eventually_all.mpr st.hw_pos
  have hst_upos : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ j : Fin k, 0 < gleasonNorm (S.B n) (st.u j n) :=
    Filter.eventually_all.mpr st.hu_pos
  have hst_hmin := Filter.eventually_all.mpr st.hmin
  refine (F.escape_sum.and (F.conj_le.and (F.comm_le.and (hnilQ.and (st.hraw.and
      (hst_hmin.and (hst_wpos.and (hst_upos.and (hw_lt_ρ.and (hrev_pow.and hsmall_L)))))))))).mono
    fun n ⟨hδn, hconjn, hcommn, hniln, hrawn, hminn, hwposn, huposn, hwρ, hrevn, hsmL⟩ ↦ ?_
  intro hBinv _ hu_mem i j hij b₁ b₂
  let Q := gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ
  let uq : Fin (k + 1) → Q := fun l ↦
    QuotientGroup.mk ⟨consSeq (fun m ↦ w_new m ^ M_new) st.u l n, hu_mem l⟩
  let hu_st : ∀ l : Fin k, st.u l n ∈ gleasonBallSubgroup (S.B n) ρ := fun l ↦ hu_mem l.succ
  let uq_st : Fin k → Q := fun l ↦ QuotientGroup.mk ⟨st.u l n, hu_st l⟩
  refine Fin.cases ?_ (fun j' ↦ ?_) j hij
  · intro hlt; exact False.elim (Fin.not_lt_zero i hlt)
  · intro hij
    have hrank : (k + 1) - (j'.succ.1 + 1) = k - (j'.1 + 1) := by
      simp only [Fin.val_succ]; omega
    have hprog_eq : ∀ (f : Fin (k + 1) → ℝ),
        noncommProgression (tailGen uq j'.succ) (fun m ↦ f (tailIdx j'.succ m)) =
          noncommProgression (tailGen uq_st j') (fun m ↦ f (tailIdx j' m).succ) := fun f ↦
      noncommProgression_congr_fin hrank
        (fun m ↦ by simp only [tailGen_apply, tailIdx_finSucc_cast]; rfl)
        (fun m ↦ by simp only [tailIdx_finSucc_cast])
    refine Fin.cases ?_ (fun i' ↦ ?_) i hij
    · intro _
      have hw_mem : w_new n ∈ gleasonBallSubgroup (S.B n) ρ := Subgroup.subset_closure hwρ
      let qw : Q := QuotientGroup.mk ⟨w_new n, hw_mem⟩
      have huq0 : uq 0 = qw ^ M_new := by
        change QuotientGroup.mk ⟨w_new n ^ M_new, hu_mem 0⟩ =
          (QuotientGroup.mk' (gleasonCoreIn (S.B n) hBinv ρ) ⟨w_new n, hw_mem⟩) ^ M_new
        rw [← map_pow]
        exact congrArg QuotientGroup.mk (Subtype.ext (by simp))
      let a : Q := signedGen qw b₁
      let b : Q := signedGen (uq j'.succ) b₂
      have hsa : signedGen (uq 0) b₁ = a ^ M_new := by
        rw [huq0]; cases b₁ <;> simp [a, signedGen_true, signedGen_false, inv_pow]
      have hna : quotGleasonNorm (S.B n) hBinv ρ a = gleasonNorm (S.B n) (w_new n) := by
        cases b₁
        · change quotGleasonNorm (S.B n) hBinv ρ qw⁻¹ = _
          rw [quotGleasonNorm_inv]; exact quotGleasonNorm_mk _
        · exact quotGleasonNorm_mk _
      have hnb : quotGleasonNorm (S.B n) hBinv ρ b = gleasonNorm (S.B n) (st.u j' n) := by
        cases b₂
        · change quotGleasonNorm (S.B n) hBinv ρ (uq j'.succ)⁻¹ = _
          rw [quotGleasonNorm_inv]; exact quotGleasonNorm_mk _
        · exact quotGleasonNorm_mk _
      let f0 : Fin (k + 1) → ℝ := fun idx ↦ C_raw_new *
        gleasonNorm (S.B n) (consSeq (fun m ↦ w_new m ^ M_new) st.u 0 n) *
        gleasonNorm (S.B n) (consSeq (fun m ↦ w_new m ^ M_new) st.u j'.succ n) /
        gleasonNorm (S.B n) (consSeq (fun m ↦ w_new m ^ M_new) st.u idx n)
      change ⁅signedGen (uq 0) b₁, signedGen (uq j'.succ) b₂⁆ ∈
        noncommProgression (tailGen uq j'.succ) (fun m ↦ f0 (tailIdx j'.succ m))
      rw [hprog_eq f0, hsa, hcomm_eq Q (hniln hBinv) a b]
      have hfac_mem : ∀ x ∈ L_comm.map (fun w ↦ (FreeGroup.lift ![a, b] w) ^ E_new),
          x ∈ noncommProgression (tailGen uq_st j')
            (fun m ↦ (D_max * (C_L : ℝ) * F.cConj * F.cComm * (2 / F.δ)) *
              gleasonNorm (S.B n) (w_new n ^ M_new) * gleasonNorm (S.B n) (st.u j' n) /
              gleasonNorm (S.B n) (st.u (tailIdx j' m) n)) := by
        intro x hx
        obtain ⟨w, hwL, rfl⟩ := List.mem_map.mp hx
        let z : Q := FreeGroup.lift ![a, b] w
        have hsm_ab : (R_L : ℝ) *
            (quotGleasonNorm (S.B n) hBinv ρ a + quotGleasonNorm (S.B n) hBinv ρ b) < F.δ := by
          rw [hna, hnb]; exact (hsmL j').1
        have hz_le : quotGleasonNorm (S.B n) hBinv ρ z ≤
            (C_L : ℝ) * F.cConj * F.cComm *
              gleasonNorm (S.B n) (w_new n) * gleasonNorm (S.B n) (st.u j' n) := by
          simpa [hna, hnb, z] using hL_bd (seq.G n) hBinv
            (le_trans zero_le_one F.cConj_ge_one) (le_of_lt F.cComm_pos)
            hδn hconjn hcommn a b hsm_ab w hwL
        have hz_lt_w : quotGleasonNorm (S.B n) hBinv ρ z < gleasonNorm (S.B n) (st.w j' n) := by
          have hu_le : gleasonNorm (S.B n) (st.u j' n) ≤
              (st.mPow j' : ℝ) * gleasonNorm (S.B n) (st.w j' n) := by
            rw [st.hu_eq_pow j' n]; exact gleasonNorm_pow_le _ _ _
          have h1 : (C_L : ℝ) * F.cConj * F.cComm * gleasonNorm (S.B n) (w_new n) ≥ 0 := by
            have := le_trans zero_le_one F.cConj_ge_one
            have := le_of_lt F.cComm_pos
            have := gleasonNorm_nonneg (S.B n) (w_new n)
            positivity
          calc quotGleasonNorm (S.B n) hBinv ρ z
              ≤ (C_L : ℝ) * F.cConj * F.cComm * gleasonNorm (S.B n) (w_new n) *
                  ((st.mPow j' : ℝ) * gleasonNorm (S.B n) (st.w j' n)) :=
                hz_le.trans (mul_le_mul_of_nonneg_left hu_le h1)
            _ = ((C_L : ℝ) * F.cConj * F.cComm * (st.mPow j' : ℝ) *
                  gleasonNorm (S.B n) (w_new n)) * gleasonNorm (S.B n) (st.w j' n) := by ring
            _ < 1 * gleasonNorm (S.B n) (st.w j' n) :=
                mul_lt_mul_of_pos_right (hsmL j').2 (hwposn j')
            _ = gleasonNorm (S.B n) (st.w j' n) := one_mul _
        have hzE := hminn j' hBinv hu_st z hz_lt_w
        have hpow_eq : z ^ E_new = (z ^ st.ePrev j') ^ (E_new / st.ePrev j') := by
          rw [← pow_mul, Nat.mul_div_cancel' (hdiv j')]
        rw [show (FreeGroup.lift ![a, b] w) ^ E_new = z ^ E_new from rfl, hpow_eq]
        have hmem := pow_mem_noncommProgression_mul hzE (E_new / st.ePrev j')
        refine noncommProgression_mono_scale (tailGen uq_st j') (fun m ↦ ?_) hmem
        have hDm : ((E_new / st.ePrev j' : ℕ) : ℝ) * st.cPrev j' ≤ D_max :=
          Finset.le_sup' (f := fun j : Fin k ↦ ((E_new / st.ePrev j : ℕ) : ℝ) * st.cPrev j)
            (Finset.mem_univ j')
        have hpos_den : 0 < gleasonNorm (S.B n) (st.u (tailIdx j' m) n) :=
          huposn (tailIdx j' m)
        have hnum_le : (((E_new / st.ePrev j' : ℕ) : ℝ) * st.cPrev j') *
              quotGleasonNorm (S.B n) hBinv ρ z ≤
            (D_max * (C_L : ℝ) * F.cConj * F.cComm * (2 / F.δ)) *
              gleasonNorm (S.B n) (w_new n ^ M_new) * gleasonNorm (S.B n) (st.u j' n) := by
          have hz2 : quotGleasonNorm (S.B n) hBinv ρ z ≤
              (C_L : ℝ) * F.cConj * F.cComm *
                ((2 / F.δ) * gleasonNorm (S.B n) (w_new n ^ M_new)) *
                gleasonNorm (S.B n) (st.u j' n) := by
            have hcc : 0 ≤ (C_L : ℝ) * F.cConj * F.cComm := by
              have := le_trans zero_le_one F.cConj_ge_one
              have := le_of_lt F.cComm_pos
              positivity
            exact hz_le.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrevn hcc) (gleasonNorm_nonneg _ _))
          calc (((E_new / st.ePrev j' : ℕ) : ℝ) * st.cPrev j') *
                quotGleasonNorm (S.B n) hBinv ρ z
              ≤ D_max * ((C_L : ℝ) * F.cConj * F.cComm *
                  ((2 / F.δ) * gleasonNorm (S.B n) (w_new n ^ M_new)) *
                  gleasonNorm (S.B n) (st.u j' n)) :=
                mul_le_mul hDm hz2 (quotGleasonNorm_nonneg _) hD_nn
            _ = (D_max * (C_L : ℝ) * F.cConj * F.cComm * (2 / F.δ)) *
                  gleasonNorm (S.B n) (w_new n ^ M_new) * gleasonNorm (S.B n) (st.u j' n) := by
                ring
        calc ((E_new / st.ePrev j' : ℕ) : ℝ) *
              (st.cPrev j' * quotGleasonNorm (S.B n) hBinv ρ z /
                gleasonNorm (S.B n) (st.u (tailIdx j' m) n))
            = (((E_new / st.ePrev j' : ℕ) : ℝ) * st.cPrev j') *
                quotGleasonNorm (S.B n) hBinv ρ z /
                gleasonNorm (S.B n) (st.u (tailIdx j' m) n) := by ring
          _ ≤ (D_max * (C_L : ℝ) * F.cConj * F.cComm * (2 / F.δ)) *
                gleasonNorm (S.B n) (w_new n ^ M_new) * gleasonNorm (S.B n) (st.u j' n) /
                gleasonNorm (S.B n) (st.u (tailIdx j' m) n) :=
              div_le_div_of_nonneg_right hnum_le (le_of_lt hpos_den)
      have hprod := list_prod_mem_noncommProgression_mul hfac_mem
      rw [List.length_map] at hprod
      refine noncommProgression_mono_scale (tailGen uq_st j') (fun m ↦ ?_) hprod
      dsimp only [f0]
      simp only [consSeq_zero, consSeq_succ]
      have hle_C : C_new0 ≤ C_raw_new := le_max_right _ _
      have hnn : 0 ≤ gleasonNorm (S.B n) (w_new n ^ M_new) * gleasonNorm (S.B n) (st.u j' n) :=
        mul_nonneg (gleasonNorm_nonneg _ _) (gleasonNorm_nonneg _ _)
      have hden_nn : 0 ≤ gleasonNorm (S.B n) (st.u (tailIdx j' m) n) := gleasonNorm_nonneg _ _
      calc (L_comm.length : ℝ) *
            ((D_max * (C_L : ℝ) * F.cConj * F.cComm * (2 / F.δ)) *
              gleasonNorm (S.B n) (w_new n ^ M_new) * gleasonNorm (S.B n) (st.u j' n) /
              gleasonNorm (S.B n) (st.u (tailIdx j' m) n))
          = C_new0 * (gleasonNorm (S.B n) (w_new n ^ M_new) * gleasonNorm (S.B n) (st.u j' n)) /
              gleasonNorm (S.B n) (st.u (tailIdx j' m) n) := by dsimp only [C_new0]; ring
        _ ≤ C_raw_new *
              (gleasonNorm (S.B n) (w_new n ^ M_new) * gleasonNorm (S.B n) (st.u j' n)) /
              gleasonNorm (S.B n) (st.u (tailIdx j' m) n) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_C hnn) hden_nn
        _ = C_raw_new * gleasonNorm (S.B n) (w_new n ^ M_new) * gleasonNorm (S.B n) (st.u j' n) /
              gleasonNorm (S.B n) (st.u (tailIdx j' m) n) := by ring
    · intro hij'
      have hlt' : i' < j' := Fin.succ_lt_succ_iff.mp hij'
      have hprev := hrawn hBinv hu_st i' j' hlt' b₁ b₂
      let fi : Fin (k + 1) → ℝ := fun idx ↦ C_raw_new *
        gleasonNorm (S.B n) (consSeq (fun m ↦ w_new m ^ M_new) st.u i'.succ n) *
        gleasonNorm (S.B n) (consSeq (fun m ↦ w_new m ^ M_new) st.u j'.succ n) /
        gleasonNorm (S.B n) (consSeq (fun m ↦ w_new m ^ M_new) st.u idx n)
      change ⁅signedGen (uq i'.succ) b₁, signedGen (uq j'.succ) b₂⁆ ∈
        noncommProgression (tailGen uq j'.succ) (fun m ↦ fi (tailIdx j'.succ m))
      rw [hprog_eq fi]
      refine noncommProgression_mono_scale (tailGen uq_st j') (fun m ↦ ?_) hprev
      dsimp only [fi]
      simp only [consSeq_succ]
      have hle_C : st.cRaw ≤ C_raw_new := le_max_left _ _
      have hnn : 0 ≤ gleasonNorm (S.B n) (st.u i' n) * gleasonNorm (S.B n) (st.u j' n) :=
        mul_nonneg (gleasonNorm_nonneg _ _) (gleasonNorm_nonneg _ _)
      have hden_nn : 0 ≤ gleasonNorm (S.B n) (st.u (tailIdx j' m) n) := gleasonNorm_nonneg _ _
      calc st.cRaw * gleasonNorm (S.B n) (st.u i' n) * gleasonNorm (S.B n) (st.u j' n) /
            gleasonNorm (S.B n) (st.u (tailIdx j' m) n)
          = st.cRaw * (gleasonNorm (S.B n) (st.u i' n) * gleasonNorm (S.B n) (st.u j' n)) /
              gleasonNorm (S.B n) (st.u (tailIdx j' m) n) := by ring
        _ ≤ C_raw_new * (gleasonNorm (S.B n) (st.u i' n) * gleasonNorm (S.B n) (st.u j' n)) /
              gleasonNorm (S.B n) (st.u (tailIdx j' m) n) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_C hnn) hden_nn
        _ = C_raw_new * gleasonNorm (S.B n) (st.u i' n) * gleasonNorm (S.B n) (st.u j' n) /
              gleasonNorm (S.B n) (st.u (tailIdx j' m) n) := by ring

end ProgressivePassSteps

end Group

