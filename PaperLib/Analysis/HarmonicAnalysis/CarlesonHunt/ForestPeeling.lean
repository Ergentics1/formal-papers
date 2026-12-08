module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.TreeEstimate
public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.EnergySelection
public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.BmoEnergy

/-!
# Forest Peeling for the Discrete Carleson Form

This module combines the single-tree estimate (`TreeEstimate`) with greedy mass and energy tree
selections (`MassSelection`, `EnergySelection`) to establish:

* `hasMassBound_two`: every tile collection has universal mass bound `2`.
* `norm_carlesonForm_tree_deep_le`: rapid spatial decay on trees whose tiles sit deep inside an
  exceptional set `Ω` disjoint from `G'`.
* `peelConst` and `norm_carlesonForm_peeling_le`: unified parameterized mass/energy peeling bound
  on a tile collection with a tree bound of mass exponent `θ`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set
open scoped ContDiff ENNReal Finset FourierTransform NNReal SchwartzMap Topology

namespace CarlesonHunt

/-! ### 1. Universal Mass Bound and Deep-Tree Decay -/

/-- Every tile collection satisfies `HasMassBound M N G' S 2` for any decay exponent `M ≥ 2`. -/
lemma hasMassBound_two {M : ℕ} (hM : 2 ≤ M) (N : ℝ → ℝ) (G' : Set ℝ) (S : Finset Tile) :
    HasMassBound M N G' S 2 := by
  refine ⟨by norm_num, fun _ _ P' _ => ?_⟩
  rw [Tile.spatialLen_eq]
  simp_rw [Tile.weight_eq]
  exact (setIntegral_le_integral (integrable_bumpWeight (N := M) hM P'.k P'.spatialCenter)
    (.of_forall fun _ => (bumpWeight_pos _ _ _ _).le)).trans
    (integral_bumpWeight_le (N := M) hM P'.k P'.spatialCenter)

/-- Every dyadic interval is contained in its dyadic parent `(k + 1, n / 2)`. -/
private lemma dyadicInt_subset_parent (k n : ℤ) :
    dyadicInt k n ⊆ dyadicInt (k + 1) (n / 2) := by
  intro x hx
  rw [dyadicInt_def, Set.mem_Ico] at hx ⊢
  have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
  have hlo : (2 * (n / 2) : ℤ) ≤ n := by omega
  have hhi : n + 1 ≤ 2 * (n / 2 + 1) := by omega
  have hloR : (2 * (n / 2 : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
  have hhiR : (n : ℝ) + 1 ≤ (2 * (n / 2 + 1 : ℤ) : ℝ) := by exact_mod_cast hhi
  rw [hpow]
  push_cast at hloR hhiR ⊢
  exact ⟨by nlinarith, by nlinarith⟩

/-- Helper: `bumpWeight (4 + K) k c x ≤ (2⁻¹)^(K * m) * bumpWeight 4 k c x` whenever
`|x - c| ≥ 2^m * 2^k`. -/
private lemma bumpWeight_add_le_of_dist_ge (K m : ℕ) (k : ℤ) (c x : ℝ)
    (hdist : (2 : ℝ) ^ m * (2 : ℝ) ^ k ≤ |x - c|) :
    bumpWeight (4 + K) k c x ≤ (2 : ℝ)⁻¹ ^ (K * m) * bumpWeight 4 k c x := by
  rw [bumpWeight_mul_add 4 K k c x, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (bumpWeight_pos 4 k c x).le
  rw [bumpWeight_def, Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hbase : (2 : ℝ) ^ m ≤ 1 + |x - c| / (2 : ℝ) ^ k := by
    have hdiv : (2 : ℝ) ^ m ≤ |x - c| / (2 : ℝ) ^ k :=
      (le_div_iff₀ (two_zpow_pos k)).mpr hdist
    linarith
  have hpow : ((2 : ℝ) ^ m) ^ K ≤ (1 + |x - c| / (2 : ℝ) ^ k) ^ K :=
    pow_le_pow_left₀ (by positivity) hbase K
  rw [← pow_mul, mul_comm m K] at hpow
  rw [inv_pow]
  exact inv_anti₀ (by positivity) hpow

/-- **Deep-Tree Decay Bound**: if `G'` is disjoint from `Ω` and every tile `P` in a tree `T`
with top `(kTop, nTop, ξTop)` has `ball P.spatialCenter (2^(d+3) * 2^P.k) ⊆ Ω`, then for any
`K_dec ≥ 1`, `‖carlesonForm N T f g‖ ≤ 41472 * phiDecayConst (4 + K_dec) *
(2⁻¹)^(K_dec * (d + 3)) * E * 2^kTop`. -/
theorem norm_carlesonForm_tree_deep_le (K_dec d : ℕ)
    {N : ℝ → ℝ} (hN : Measurable N) {G' Ω : Set ℝ} (hG' : MeasurableSet G')
    (hdisj : Disjoint G' Ω)
    {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ} (hT : IsTree T kTop nTop ξTop)
    (hDeep : ∀ P ∈ T, ball P.spatialCenter ((2 : ℝ) ^ (d + 3) * (2 : ℝ) ^ P.k) ⊆ Ω)
    {f g : ℝ → ℂ} {E : ℝ} (hE : HasEnergyBound T f E)
    (hg_meas : Measurable g) (hg_supp : ∀ x, x ∉ G' → g x = 0) (hg_norm : ∀ x, ‖g x‖ ≤ 1) :
    ‖carlesonForm N T f g‖ ≤
      41472 * phiDecayConst (4 + K_dec) * (2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * E * (2 : ℝ) ^ kTop := by
  classical
  by_cases hT_ne : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hT_ne
    subst hT_ne
    simp only [carlesonForm_empty, norm_zero]
    positivity [phiDecayConst_pos (4 + K_dec), hE.1]
  let kMin : ℤ := T.inf' hT_ne (fun P => P.k)
  have hkMin_le : ∀ P ∈ T, kMin ≤ P.k := fun P hP => Finset.inf'_le _ hP
  obtain ⟨P₀, hP₀T⟩ := hT_ne
  have hkMin_top : kMin ≤ kTop := (hkMin_le P₀ hP₀T).trans (tree_scale_le hT hP₀T)
  let fuel : ℕ := (kTop - kMin).toNat
  have hfuel : kTop - (fuel : ℤ) = kMin := by omega
  let J : Finset (ℤ × ℤ) := czSplit Ω fuel kTop nTop
  have hJ_disj : (J : Set (ℤ × ℤ)).PairwiseDisjoint (fun q => dyadicInt q.1 q.2) :=
    czSplit_disjoint Ω fuel kTop nTop
  have hJ_union : ⋃ q ∈ J, dyadicInt q.1 q.2 = dyadicInt kTop nTop :=
    czSplit_biUnion Ω fuel kTop nTop
  have hJ_sum : ∑ q ∈ J, (2 : ℝ) ^ q.1 = (2 : ℝ) ^ kTop := czSplit_sum_lengths Ω fuel kTop nTop
  have hP_sub_Ω : ∀ P ∈ T, P.spatialInt ⊆ Ω := fun P hPT x hx => by
    refine hDeep P hPT ?_
    rw [Metric.mem_ball, Real.dist_eq, Tile.spatialCenter_eq]
    rw [Tile.spatialInt_eq] at hx
    have h1 := abs_sub_dyadicCenter_le hx
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 3) := one_le_pow₀ (by norm_num)
    have h3 : (0 : ℝ) < (2 : ℝ) ^ P.k := two_zpow_pos P.k
    nlinarith
  have hP_ex : ∀ P ∈ T, ∃ q ∈ J, P.spatialInt ⊆ dyadicInt q.1 q.2 := fun P hPT => by
    have hc_mem : P.spatialCenter ∈ dyadicInt kTop nTop :=
      (hT P hPT).1 (by
        rw [Tile.spatialCenter_eq, Tile.spatialInt_eq]
        exact dyadicCenter_mem_dyadicInt _ _)
    rw [← hJ_union, Set.mem_iUnion₂] at hc_mem
    rcases hc_mem with ⟨q, hqJ, hcq⟩
    refine ⟨q, hqJ, ?_⟩
    have hle : P.k ≤ q.1 := by
      by_contra hlt
      push Not at hlt
      have hq_lt_top : q.1 < kTop := lt_of_lt_of_le hlt (tree_scale_le hT hPT)
      have hpar_not := czSplit_parent_not_sub Ω fuel kTop nTop q hqJ hq_lt_top
      have hpar_sub : dyadicInt (q.1 + 1) (q.2 / 2) ⊆ P.spatialInt := by
        rw [Tile.spatialInt_eq]
        refine dyadicInt_subset_of_inter (by omega) ⟨P.spatialCenter,
          dyadicInt_subset_parent q.1 q.2 hcq, ?_⟩
        rw [Tile.spatialCenter_eq]; exact dyadicCenter_mem_dyadicInt _ _
      exact hpar_not (hpar_sub.trans (hP_sub_Ω P hPT))
    rw [Tile.spatialInt_eq]
    refine dyadicInt_subset_of_inter hle ⟨P.spatialCenter, ?_, hcq⟩
    rw [Tile.spatialCenter_eq]; exact dyadicCenter_mem_dyadicInt _ _
  let Tq : (ℤ × ℤ) → Finset Tile := fun q => T.filter (fun P => P.spatialInt ⊆ dyadicInt q.1 q.2)
  have hT_eq : T = J.biUnion Tq := by
    ext P; simp only [Finset.mem_biUnion, Tq, Finset.mem_filter]
    exact ⟨fun hP => let ⟨q, hq, hsub⟩ := hP_ex P hP; ⟨q, hq, hP, hsub⟩,
      fun ⟨_, _, hP, _⟩ => hP⟩
  have hTq_disj : (J : Set (ℤ × ℤ)).PairwiseDisjoint Tq := by
    intro q₁ h1 q₂ h2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P hP1 hP2
    have hc : P.spatialCenter ∈ P.spatialInt := by
      rw [Tile.spatialCenter_eq, Tile.spatialInt_eq]; exact dyadicCenter_mem_dyadicInt _ _
    exact Set.disjoint_left.mp (hJ_disj h1 h2 hne)
      ((Finset.mem_filter.mp hP1).2 hc) ((Finset.mem_filter.mp hP2).2 hc)
  have hform_sum : carlesonForm N T f g = ∑ q ∈ J, carlesonForm N (Tq q) f g := by
    rw [hT_eq]
    have haux : ∀ s : Finset (ℤ × ℤ), (s : Set (ℤ × ℤ)).PairwiseDisjoint Tq →
        carlesonForm N (s.biUnion Tq) f g = ∑ q ∈ s, carlesonForm N (Tq q) f g := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hpw
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hdisj_a : Disjoint (Tq a) (s.biUnion Tq) := by
          rw [Finset.disjoint_biUnion_right]
          intro b hb
          exact hpw (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hb)
            (fun h => ha (h ▸ hb))
        rw [carlesonForm_union_disjoint hN hdisj_a f g hg_meas hg_norm,
          ih (hpw.subset (Finset.subset_insert _ _))]
    exact haux J hTq_disj
  have hq_bound : ∀ q ∈ J, ‖carlesonForm N (Tq q) f g‖ ≤
      41472 * phiDecayConst (4 + K_dec) * (2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * E * (2 : ℝ) ^ q.1 := by
    intro q hqJ
    by_cases hTq_ne : (Tq q).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hTq_ne
      rw [hTq_ne, carlesonForm_empty, norm_zero]
      positivity [phiDecayConst_pos (4 + K_dec), hE.1]
    have hq_sub_Ω : dyadicInt q.1 q.2 ⊆ Ω := by
      have hsc := czSplit_scale_bounds Ω fuel kTop nTop q hqJ
      by_cases hlt : kMin < q.1
      · exact czSplit_stopped Ω fuel kTop nTop q hqJ (by omega)
      · obtain ⟨P, hPTq⟩ := hTq_ne
        have hPT : P ∈ T := (Finset.mem_filter.mp hPTq).1
        have hsub : P.spatialInt ⊆ dyadicInt q.1 q.2 := (Finset.mem_filter.mp hPTq).2
        have hPk : P.k = q.1 := by
          have h1 := hkMin_le P hPT
          have h2 : P.k ≤ q.1 := by
            rw [Tile.spatialInt_eq] at hsub; exact dyadicInt_scale_le_of_subset hsub
          omega
        have heq : dyadicInt q.1 q.2 = P.spatialInt := by
          rw [Tile.spatialInt_eq]
          have hc : P.spatialCenter ∈ dyadicInt q.1 q.2 :=
            hsub (by
              rw [Tile.spatialCenter_eq, Tile.spatialInt_eq]
              exact dyadicCenter_mem_dyadicInt _ _)
          have hc2 : P.spatialCenter ∈ dyadicInt q.1 P.n := by
            rw [← hPk, Tile.spatialCenter_eq]; exact dyadicCenter_mem_dyadicInt _ _
          have hn := (existsUnique_mem_dyadicInt q.1 P.spatialCenter).unique hc hc2
          rw [hPk, hn]
        rw [heq]; exact hP_sub_Ω P hPT
    have hG'_disj_q : Disjoint G' (dyadicInt q.1 q.2) := hdisj.mono_right hq_sub_Ω
    let leftEnd : ℝ := (q.2 : ℝ) * (2 : ℝ) ^ q.1
    let rightEnd : ℝ := ((q.2 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ q.1
    have hP_bound : ∀ P ∈ Tq q, ‖carlesonForm N {P} f g‖ ≤
        1296 * phiDecayConst (4 + K_dec) * (2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * E *
          (2 : ℝ) ^ P.k * (P.weight 3 leftEnd + P.weight 3 rightEnd) := fun P hPTq => by
      have hPT : P ∈ T := (Finset.mem_filter.mp hPTq).1
      have hsub : P.spatialInt ⊆ dyadicInt q.1 q.2 := (Finset.mem_filter.mp hPTq).2
      have hsupp_eq : carlesonForm N {P} f g =
          ∫ x in G', carlesonModel N {P} f x * star (g x) := by
        rw [carlesonForm_def, ← integral_indicator hG']
        refine integral_congr_ae (.of_forall fun x => ?_)
        by_cases hx : x ∈ G'
        · simp [hx]
        · simp [hx, hg_supp x hx]
      rw [hsupp_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ x ∈ G', ‖carlesonModel N {P} f x * star (g x)‖ ≤
          (phiDecayConst (4 + K_dec) * (2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * E) *
            bumpWeight 4 P.k P.spatialCenter x := fun x hx => by
        rw [carlesonModel_def, Finset.sum_singleton, norm_mul, norm_mul, norm_mul, norm_star]
        have hind : ‖(tileSet N P).indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 := by
          by_cases h : x ∈ tileSet N P <;> simp [h]
        have hcoef := norm_tileCoeff_le_of_energy hE hPT
        have hwp := norm_wavePacket_le (4 + K_dec) P x
        rw [Tile.weight_eq] at hwp
        have hx_not_Ω : x ∉ Ω := Set.disjoint_left.mp hdisj hx
        have hdist : (2 : ℝ) ^ (d + 3) * (2 : ℝ) ^ P.k ≤ |x - P.spatialCenter| := by
          by_contra hlt
          push Not at hlt
          exact hx_not_Ω (hDeep P hPT (by rw [Metric.mem_ball, Real.dist_eq]; exact hlt))
        have hbw := bumpWeight_add_le_of_dist_ge K_dec (d + 3) P.k P.spatialCenter x hdist
        have hwp' : ‖wavePacket P x‖ ≤ phiDecayConst (4 + K_dec) * (2 : ℝ) ^ (-(P.k : ℝ) / 2) *
            ((2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * bumpWeight 4 P.k P.spatialCenter x) :=
          hwp.trans (mul_le_mul_of_nonneg_left hbw (by positivity [phiDecayConst_pos (4 + K_dec)]))
        have h2k_cancel : (2 : ℝ) ^ ((P.k : ℝ) / 2) * (2 : ℝ) ^ (-(P.k : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            show (P.k : ℝ) / 2 + -(P.k : ℝ) / 2 = 0 by ring, Real.rpow_zero]
        have h1 : ‖tileCoeff f P‖ * ‖wavePacket P x‖ *
              ‖(tileSet N P).indicator (fun _ => (1 : ℂ)) x‖ * ‖g x‖ ≤
            ‖tileCoeff f P‖ * ‖wavePacket P x‖ := by
          have hmul1 : ‖(tileSet N P).indicator (fun _ => (1 : ℂ)) x‖ * ‖g x‖ ≤ 1 := by
            nlinarith [norm_nonneg ((tileSet N P).indicator (fun _ => (1 : ℂ)) x),
              norm_nonneg (g x), hg_norm x]
          nlinarith [mul_nonneg (norm_nonneg (tileCoeff f P)) (norm_nonneg (wavePacket P x))]
        refine h1.trans ?_
        calc ‖tileCoeff f P‖ * ‖wavePacket P x‖
            ≤ (E * (2 : ℝ) ^ ((P.k : ℝ) / 2)) *
                (phiDecayConst (4 + K_dec) * (2 : ℝ) ^ (-(P.k : ℝ) / 2) *
                  ((2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * bumpWeight 4 P.k P.spatialCenter x)) :=
              mul_le_mul hcoef hwp' (norm_nonneg _) (mul_nonneg hE.1 (by positivity))
          _ = (phiDecayConst (4 + K_dec) * (2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * E) *
                ((2 : ℝ) ^ ((P.k : ℝ) / 2) * (2 : ℝ) ^ (-(P.k : ℝ) / 2)) *
                bumpWeight 4 P.k P.spatialCenter x := by ring
          _ = _ := by rw [h2k_cancel, mul_one]
      let r₀ : ℝ := min |P.spatialCenter - leftEnd| |P.spatialCenter - rightEnd|
      have hr₀_ge : (2 : ℝ) ^ P.k / 2 ≤ r₀ := by
        have hlo : leftEnd ≤ (P.n : ℝ) * (2 : ℝ) ^ P.k := by
          have hmem : (P.n : ℝ) * (2 : ℝ) ^ P.k ∈ dyadicInt q.1 q.2 :=
            hsub (by
              rw [Tile.spatialInt_eq, dyadicInt_def, Set.mem_Ico]
              have := two_zpow_pos P.k; exact ⟨le_rfl, by linarith⟩)
          rw [dyadicInt_def, Set.mem_Ico] at hmem; exact hmem.1
        have hhi : ((P.n + 1 : ℤ) : ℝ) * (2 : ℝ) ^ P.k ≤ rightEnd := by
          by_contra hgt
          push Not at hgt
          have hmid_in : max ((P.n : ℝ) * (2 : ℝ) ^ P.k) rightEnd ∈ P.spatialInt := by
            rw [Tile.spatialInt_eq, dyadicInt_def, Set.mem_Ico]
            have := two_zpow_pos P.k; push_cast at hgt ⊢
            exact ⟨le_max_left _ _, max_lt (by linarith) hgt⟩
          have hmem_q := hsub hmid_in
          rw [dyadicInt_def, Set.mem_Ico] at hmem_q
          have hright : ((q.2 : ℝ) + 1) * (2 : ℝ) ^ q.1 = rightEnd := by
            dsimp only [rightEnd]; push_cast; rfl
          rw [hright] at hmem_q
          exact not_lt_of_ge (le_max_right ((P.n : ℝ) * (2 : ℝ) ^ P.k) rightEnd) hmem_q.2
        dsimp only [r₀, leftEnd, rightEnd]
        rw [Tile.spatialCenter_eq, dyadicCenter_def]
        have h2k := two_zpow_pos P.k
        dsimp only [leftEnd, rightEnd] at hlo hhi
        push_cast at hlo hhi ⊢
        refine le_min ?_ ?_
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      have hdist_G' : ∀ x ∈ G', r₀ ≤ |x - P.spatialCenter| := fun x hx => by
        have hx_not_q : x ∉ dyadicInt q.1 q.2 := Set.disjoint_left.mp hG'_disj_q hx
        have hc_in_q : P.spatialCenter ∈ dyadicInt q.1 q.2 :=
          hsub (by
            rw [Tile.spatialCenter_eq, Tile.spatialInt_eq]
            exact dyadicCenter_mem_dyadicInt _ _)
        rw [dyadicInt_def, Set.mem_Ico] at hc_in_q
        rw [dyadicInt_def, Set.mem_Ico, not_and_or, not_le, not_lt] at hx_not_q
        dsimp only [r₀, leftEnd, rightEnd]
        push_cast
        rcases hx_not_q with h1 | h2
        · refine (min_le_left _ _).trans ?_
          rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith)]; linarith
        · refine (min_le_right _ _).trans ?_
          rw [abs_of_neg (by linarith), abs_of_nonneg (by linarith)]; linarith
      have hint_lhs : IntegrableOn (fun x => ‖carlesonModel N {P} f x * star (g x)‖) G' volume :=
        (integrable_carlesonModel_mul_conj hN {P} f g hg_meas hg_norm).norm.integrableOn
      have hint_bw : IntegrableOn (fun x => bumpWeight 4 P.k P.spatialCenter x) G' volume :=
        (integrable_bumpWeight (N := 4) (by omega) P.k P.spatialCenter).integrableOn
      have hout := integral_bumpWeight_outside_le hr₀_ge hG' hdist_G'
      have hw3 : (1 + r₀ / (2 : ℝ) ^ P.k) ^ (-(3 : ℝ)) ≤
          P.weight 3 leftEnd + P.weight 3 rightEnd := by
        rw [Tile.weight_eq, Tile.weight_eq, bumpWeight_def, bumpWeight_def,
          show (-(3 : ℕ) : ℝ) = -(3 : ℝ) by norm_num]
        rcases le_total |P.spatialCenter - leftEnd| |P.spatialCenter - rightEnd| with h | h
        · have hr₀_eq : r₀ = |leftEnd - P.spatialCenter| := by
            dsimp only [r₀]; rw [min_eq_left h, abs_sub_comm]
          rw [hr₀_eq]
          have hnn : 0 ≤ (1 + |rightEnd - P.spatialCenter| / (2 : ℝ) ^ P.k) ^ (-(3 : ℝ)) := by
            positivity
          linarith
        · have hr₀_eq : r₀ = |rightEnd - P.spatialCenter| := by
            dsimp only [r₀]; rw [min_eq_right h, abs_sub_comm]
          rw [hr₀_eq]
          have hnn : 0 ≤ (1 + |leftEnd - P.spatialCenter| / (2 : ℝ) ^ P.k) ^ (-(3 : ℝ)) := by
            positivity
          linarith
      calc ∫ x in G', ‖carlesonModel N {P} f x * star (g x)‖
          ≤ ∫ x in G', (phiDecayConst (4 + K_dec) * (2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * E) *
              bumpWeight 4 P.k P.spatialCenter x :=
            setIntegral_mono_on hint_lhs (hint_bw.const_mul _) hG' hpt
        _ = (phiDecayConst (4 + K_dec) * (2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * E) *
              ∫ x in G', bumpWeight 4 P.k P.spatialCenter x := integral_const_mul _ _
        _ ≤ (phiDecayConst (4 + K_dec) * (2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * E) *
              (1296 * (2 : ℝ) ^ P.k * (1 + r₀ / (2 : ℝ) ^ P.k) ^ (-(3 : ℝ))) :=
            mul_le_mul_of_nonneg_left hout (by positivity [phiDecayConst_pos (4 + K_dec), hE.1])
        _ ≤ (phiDecayConst (4 + K_dec) * (2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * E) *
              (1296 * (2 : ℝ) ^ P.k * (P.weight 3 leftEnd + P.weight 3 rightEnd)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hw3 (by positivity))
              (by positivity [phiDecayConst_pos (4 + K_dec), hE.1])
        _ = _ := by ring
    have hTq_sum : carlesonForm N (Tq q) f g = ∑ P ∈ Tq q, carlesonForm N {P} f g := by
      have haux : ∀ s : Finset Tile, carlesonForm N s f g = ∑ P ∈ s, carlesonForm N {P} f g := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, ← Finset.union_singleton,
            carlesonForm_union_disjoint hN (Finset.disjoint_singleton_right.mpr ha) f g
              hg_meas hg_norm, ih, add_comm]
      exact haux (Tq q)
    have hweight_sum : ∑ P ∈ Tq q, (2 : ℝ) ^ P.k * (P.weight 3 leftEnd + P.weight 3 rightEnd) ≤
        32 * (2 : ℝ) ^ q.1 := by
      let jOf : Tile → ℕ := fun P => (q.1 - P.k).toNat
      let D : Finset ℕ := (Tq q).image jOf
      rw [← Finset.sum_fiberwise_of_maps_to (g := jOf) (t := D)
        (fun P hP => Finset.mem_image_of_mem _ hP)]
      have hfib : ∀ j ∈ D, ∑ P ∈ (Tq q).filter (fun P => jOf P = j),
          (2 : ℝ) ^ P.k * (P.weight 3 leftEnd + P.weight 3 rightEnd) ≤
            16 * (2 : ℝ) ^ q.1 * (2 : ℝ)⁻¹ ^ j := fun j _ => by
        have hsub : (Tq q).filter (fun P => jOf P = j) ⊆
            T.filter (fun P => P.k = q.1 - (j : ℤ)) := by
          intro P hP
          have h1 := Finset.mem_filter.mp hP
          have h2 := Finset.mem_filter.mp h1.1
          have hle : P.k ≤ q.1 := by
            have h := h2.2; rw [Tile.spatialInt_eq] at h; exact dyadicInt_scale_le_of_subset h
          have hj : (q.1 - P.k).toNat = j := h1.2
          exact Finset.mem_filter.mpr ⟨h2.1, by omega⟩
        have heq : ∀ P ∈ (Tq q).filter (fun P => jOf P = j),
            (2 : ℝ) ^ P.k * (P.weight 3 leftEnd + P.weight 3 rightEnd) =
              ((2 : ℝ) ^ q.1 * (2 : ℝ)⁻¹ ^ j) * (P.weight 3 leftEnd + P.weight 3 rightEnd) := by
          intro P hP
          have hk : P.k = q.1 - (j : ℤ) := (Finset.mem_filter.mp (hsub hP)).2
          rw [hk, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast,
            inv_pow]
        rw [Finset.sum_congr rfl heq, ← Finset.mul_sum, Finset.sum_add_distrib]
        have hL8 : ∑ P ∈ (Tq q).filter (fun P => jOf P = j), P.weight 3 leftEnd ≤ 8 :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun P _ _ => by
            rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le).trans
            (sum_tree_weight_fixed_scale_le hT (by omega) _ leftEnd)
        have hR8 : ∑ P ∈ (Tq q).filter (fun P => jOf P = j), P.weight 3 rightEnd ≤ 8 :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun P _ _ => by
            rw [Tile.weight_eq]; exact (bumpWeight_pos _ _ _ _).le).trans
            (sum_tree_weight_fixed_scale_le hT (by omega) _ rightEnd)
        calc ((2 : ℝ) ^ q.1 * (2 : ℝ)⁻¹ ^ j) *
              ((∑ P ∈ (Tq q).filter (fun P => jOf P = j), P.weight 3 leftEnd) +
                (∑ P ∈ (Tq q).filter (fun P => jOf P = j), P.weight 3 rightEnd))
            ≤ ((2 : ℝ) ^ q.1 * (2 : ℝ)⁻¹ ^ j) * (8 + 8) :=
              mul_le_mul_of_nonneg_left (add_le_add hL8 hR8) (by positivity)
          _ = 16 * (2 : ℝ) ^ q.1 * (2 : ℝ)⁻¹ ^ j := by ring
      calc ∑ j ∈ D, ∑ P ∈ (Tq q).filter (fun P => jOf P = j),
              (2 : ℝ) ^ P.k * (P.weight 3 leftEnd + P.weight 3 rightEnd)
          ≤ ∑ j ∈ D, 16 * (2 : ℝ) ^ q.1 * (2 : ℝ)⁻¹ ^ j := Finset.sum_le_sum hfib
        _ = (16 * (2 : ℝ) ^ q.1) * ∑ j ∈ D, (2 : ℝ)⁻¹ ^ j := by rw [Finset.mul_sum]
        _ ≤ (16 * (2 : ℝ) ^ q.1) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_two_pow_le D) (by positivity)
        _ = 32 * (2 : ℝ) ^ q.1 := by ring
    rw [hTq_sum]
    calc ‖∑ P ∈ Tq q, carlesonForm N {P} f g‖
        ≤ ∑ P ∈ Tq q, ‖carlesonForm N {P} f g‖ := norm_sum_le _ _
      _ ≤ ∑ P ∈ Tq q, (1296 * phiDecayConst (4 + K_dec) * (2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * E) *
            ((2 : ℝ) ^ P.k * (P.weight 3 leftEnd + P.weight 3 rightEnd)) :=
          Finset.sum_le_sum fun P hP => (hP_bound P hP).trans_eq (by ring)
      _ = (1296 * phiDecayConst (4 + K_dec) * (2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * E) *
            ∑ P ∈ Tq q, (2 : ℝ) ^ P.k * (P.weight 3 leftEnd + P.weight 3 rightEnd) := by
          rw [Finset.mul_sum]
      _ ≤ (1296 * phiDecayConst (4 + K_dec) * (2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * E) *
            (32 * (2 : ℝ) ^ q.1) :=
          mul_le_mul_of_nonneg_left hweight_sum
            (by positivity [phiDecayConst_pos (4 + K_dec), hE.1])
      _ = 41472 * phiDecayConst (4 + K_dec) *
            (2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * E * (2 : ℝ) ^ q.1 := by
          ring
  rw [hform_sum]
  calc ‖∑ q ∈ J, carlesonForm N (Tq q) f g‖
      ≤ ∑ q ∈ J, ‖carlesonForm N (Tq q) f g‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ J, (41472 * phiDecayConst (4 + K_dec) * (2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * E) *
          (2 : ℝ) ^ q.1 := Finset.sum_le_sum fun q hq => (hq_bound q hq).trans_eq (by ring)
    _ = (41472 * phiDecayConst (4 + K_dec) * (2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * E) *
          ∑ q ∈ J, (2 : ℝ) ^ q.1 := by rw [Finset.mul_sum]
    _ = 41472 * phiDecayConst (4 + K_dec) * (2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * E * (2 : ℝ) ^ kTop := by
        rw [hJ_sum]

/-! ### 2. Unified Parameterized Mass/Energy Peeling -/

/-- Elementary geometric interpolation: if `0 ≤ x`, `x ≤ A`, `x ≤ B`, and `0 < β < 1`, then
`x ≤ A ^ β * B ^ (1 - β)`. -/
lemma le_rpow_mul_rpow_of_le {x A B β : ℝ} (hx : 0 ≤ x) (hA : x ≤ A) (hB : x ≤ B)
    (hβ0 : 0 < β) (hβ1 : β < 1) : x ≤ A ^ β * B ^ (1 - β) := by
  by_cases hx0 : x = 0
  · subst hx0
    exact mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have h1 : x ^ β ≤ A ^ β := Real.rpow_le_rpow hx hA hβ0.le
  have h2 : x ^ (1 - β) ≤ B ^ (1 - β) := Real.rpow_le_rpow hx hB (by linarith)
  calc x = x ^ (β + (1 - β)) := by rw [add_sub_cancel, Real.rpow_one]
    _ = x ^ β * x ^ (1 - β) := Real.rpow_add hx_pos β (1 - β)
    _ ≤ A ^ β * B ^ (1 - β) := mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg (hx.trans hA) _)

/-- Finite geometric sum bound `∑ i : Fin n, r ^ (i : ℕ) ≤ (1 - r)⁻¹` for `0 ≤ r < 1`. -/
private lemma sum_fin_pow_le_inv_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i : Fin n, r ^ (i : ℕ) ≤ (1 - r)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun k => r ^ k), geom_sum_eq hr1.ne]
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
    rw [← neg_sub 1 (r ^ n), ← neg_sub 1 r, neg_div_neg_eq]]
  rw [div_eq_mul_inv]
  calc (1 - r ^ n) * (1 - r)⁻¹ ≤ 1 * (1 - r)⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr h1mr.le)
    _ = (1 - r)⁻¹ := one_mul _

/-- Iterated `M`-step mass peeling on a finite tile collection `S`. -/
private lemma exists_mass_peeling {N : ℝ → ℝ} (hN : Measurable N)
    {G' : Set ℝ} (hG' : MeasurableSet G') (hG'_fin : volume G' ≠ ⊤)
    (S : Finset Tile) : ∀ M_max : ℕ,
    ∃ (R : Finset Tile) (U : Fin M_max → Finset Tile) (trees : Fin M_max → List SelectedTree),
      R ⊆ S ∧
      HasMassBound 4 N G' R (2 * (2 : ℝ)⁻¹ ^ M_max) ∧
      (∀ m : Fin M_max, U m = unionTiles (trees m) ∧ U m ⊆ S ∧
        HasMassBound 4 N G' (U m) (2 * (2 : ℝ)⁻¹ ^ (m : ℕ)) ∧
        (trees m).Pairwise (fun t₁ t₂ => Disjoint t₁.tiles t₂.tiles) ∧
        (∀ t ∈ trees m, IsTree t.tiles t.kTop t.nTop t.ξTop) ∧
        ((trees m).map (fun t => (2 : ℝ) ^ t.kTop)).sum ≤
          64 * (2 : ℝ) ^ (m : ℕ) * volume.real G') ∧
      (Set.univ : Set (Fin M_max)).PairwiseDisjoint U ∧
      Disjoint R (Finset.univ.biUnion U) ∧
      S = R ∪ Finset.univ.biUnion U
  | 0 => ⟨S, Fin.elim0, Fin.elim0, Finset.Subset.rfl, by
      simpa using hasMassBound_two (M := 4) (by omega) N G' S,
      fun m => Fin.elim0 m, fun a => Fin.elim0 a, by simp, by simp⟩
  | M_max + 1 => by
    classical
    obtain ⟨R, U, trees, hRS, hR_mass, hU, hU_disj, hRU_disj, hS_eq⟩ :=
      exists_mass_peeling hN hG' hG'_fin S M_max
    have hμ_pos : (0 : ℝ) < 2 * (2 : ℝ)⁻¹ ^ (M_max + 1) := by positivity
    obtain ⟨R', tLast, hdec, hR'_mass, htLast_sum⟩ :=
      exists_mass_decomposition (M := 4) (by omega) hN hG' hG'_fin R hμ_pos
    let U' : Fin (M_max + 1) → Finset Tile := Fin.snoc U (unionTiles tLast)
    let trees' : Fin (M_max + 1) → List SelectedTree := Fin.snoc trees tLast
    have hR'_sub_R : R' ⊆ R := hdec.2.1 ▸ Finset.subset_union_left
    have ht_sub_R : unionTiles tLast ⊆ R := hdec.2.1 ▸ Finset.subset_union_right
    have hbiUnion_eq : Finset.univ.biUnion U' = unionTiles tLast ∪ Finset.univ.biUnion U := by
      ext P
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨m, hm⟩
        refine Fin.lastCases ?_ ?_ m hm
        · intro h; exact Or.inl (by simpa [U'] using h)
        · intro i h; exact Or.inr ⟨i, by simpa [U'] using h⟩
      · rintro (h | ⟨i, hi⟩)
        · exact ⟨Fin.last M_max, by simpa [U'] using h⟩
        · exact ⟨i.castSucc, by simpa [U'] using hi⟩
    refine ⟨R', U', trees', hR'_sub_R.trans hRS, hR'_mass, ?_, ?_, ?_, ?_⟩
    · intro m
      refine Fin.lastCases ?_ ?_ m
      · simp only [U', trees', Fin.snoc_last, Fin.val_last, true_and]
        refine ⟨ht_sub_R.trans hRS, hR_mass.mono ht_sub_R, hdec.2.2.1, hdec.2.2.2, ?_⟩
        refine htLast_sum.trans_eq ?_
        have hinv : (2 * (2 : ℝ)⁻¹ ^ (M_max + 1))⁻¹ = (2 : ℝ) ^ M_max := by
          rw [pow_succ, show 2 * ((2 : ℝ)⁻¹ ^ M_max * (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ ^ M_max by ring,
            inv_pow, inv_inv]
        rw [hinv]
      · intro i
        simpa only [U', trees', Fin.snoc_castSucc, Fin.val_castSucc] using hU i
    · intro a _ b _ hab
      cases a using Fin.lastCases with
      | last =>
        cases b using Fin.lastCases with
        | last => exact (hab rfl).elim
        | cast j =>
          simp only [Function.onFun, U', Fin.snoc_last, Fin.snoc_castSucc]
          exact hRU_disj.mono ht_sub_R (Finset.subset_biUnion_of_mem U (Finset.mem_univ j))
      | cast i =>
        cases b using Fin.lastCases with
        | last =>
          simp only [Function.onFun, U', Fin.snoc_last, Fin.snoc_castSucc]
          exact (hRU_disj.mono ht_sub_R (Finset.subset_biUnion_of_mem U (Finset.mem_univ i))).symm
        | cast j =>
          simp only [Function.onFun, U', Fin.snoc_castSucc]
          exact hU_disj (Set.mem_univ i) (Set.mem_univ j) (fun h => hab (congrArg Fin.castSucc h))
    · rw [hbiUnion_eq, Finset.disjoint_union_right]
      exact ⟨hdec.1, hRU_disj.mono_left hR'_sub_R⟩
    · rw [hbiUnion_eq, ← Finset.union_assoc, ← hdec.2.1, ← hS_eq]

/-- Iterated `J`-step energy peeling on a finite tile collection `S`. -/
private lemma exists_energy_peeling {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (S : Finset Tile) {E₀ : ℝ} (hE₀ : 0 < E₀) (hS_E : HasEnergyBound S f E₀) : ∀ J_max : ℕ,
    ∃ (R' : Finset Tile) (V : Fin J_max → Finset Tile) (etrees : Fin J_max → List SelectedTree),
      R' ⊆ S ∧
      HasEnergyBound R' f (E₀ * (2 : ℝ)⁻¹ ^ J_max) ∧
      (∀ j : Fin J_max, V j = unionTiles (etrees j) ∧ V j ⊆ S ∧
        HasEnergyBound (V j) f (E₀ * (2 : ℝ)⁻¹ ^ (j : ℕ)) ∧
        (etrees j).Pairwise (fun t₁ t₂ => Disjoint t₁.tiles t₂.tiles) ∧
        (∀ t ∈ etrees j, IsTree t.tiles t.kTop t.nTop t.ξTop) ∧
        ((etrees j).map (fun t => (2 : ℝ) ^ t.kTop)).sum ≤
          4 * energySelectConst * ((E₀ * (2 : ℝ)⁻¹ ^ (j : ℕ)) ^ 2)⁻¹ * ∫ x, ‖f x‖ ^ 2) ∧
      (Set.univ : Set (Fin J_max)).PairwiseDisjoint V ∧
      Disjoint R' (Finset.univ.biUnion V) ∧
      S = R' ∪ Finset.univ.biUnion V
  | 0 => ⟨S, Fin.elim0, Fin.elim0, Finset.Subset.rfl, by simpa using hS_E,
      fun j => Fin.elim0 j, fun a => Fin.elim0 a, by simp, by simp⟩
  | J_max + 1 => by
    classical
    obtain ⟨R', V, etrees, hRS, hR_E, hV, hV_disj, hRV_disj, hS_eq⟩ :=
      exists_energy_peeling hf S hE₀ hS_E J_max
    have hEj_pos : (0 : ℝ) < E₀ * (2 : ℝ)⁻¹ ^ (J_max + 1) := by positivity
    have hR_E2 : HasEnergyBound R' f (2 * (E₀ * (2 : ℝ)⁻¹ ^ (J_max + 1))) := by
      convert hR_E using 1
      rw [pow_succ]; ring
    obtain ⟨R'', tLast, hdec, hR''_E, htLast_sum⟩ :=
      exists_energy_decomposition hf R' hEj_pos hR_E2
    let V' : Fin (J_max + 1) → Finset Tile := Fin.snoc V (unionTiles tLast)
    let etrees' : Fin (J_max + 1) → List SelectedTree := Fin.snoc etrees tLast
    have hR''_sub_R : R'' ⊆ R' := hdec.2.1 ▸ Finset.subset_union_left
    have ht_sub_R : unionTiles tLast ⊆ R' := hdec.2.1 ▸ Finset.subset_union_right
    have hbiUnion_eq : Finset.univ.biUnion V' = unionTiles tLast ∪ Finset.univ.biUnion V := by
      ext P
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨j, hj⟩
        refine Fin.lastCases ?_ ?_ j hj
        · intro h; exact Or.inl (by simpa [V'] using h)
        · intro i h; exact Or.inr ⟨i, by simpa [V'] using h⟩
      · rintro (h | ⟨i, hi⟩)
        · exact ⟨Fin.last J_max, by simpa [V'] using h⟩
        · exact ⟨i.castSucc, by simpa [V'] using hi⟩
    refine ⟨R'', V', etrees', hR''_sub_R.trans hRS, hR''_E, ?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [V', etrees', Fin.snoc_last, Fin.val_last, true_and]
        refine ⟨ht_sub_R.trans hRS, hR_E.mono ht_sub_R, hdec.2.2.1, hdec.2.2.2, ?_⟩
        refine htLast_sum.trans_eq ?_
        have hsq : ((E₀ * (2 : ℝ)⁻¹ ^ (J_max + 1)) ^ 2)⁻¹ =
            4 * ((E₀ * (2 : ℝ)⁻¹ ^ J_max) ^ 2)⁻¹ := by
          rw [show (2 : ℝ)⁻¹ ^ (J_max + 1) = (2 : ℝ)⁻¹ ^ J_max * (2 : ℝ)⁻¹ from pow_succ _ _,
            show E₀ * ((2 : ℝ)⁻¹ ^ J_max * (2 : ℝ)⁻¹) =
              (E₀ * (2 : ℝ)⁻¹ ^ J_max) * (2 : ℝ)⁻¹ by ring, mul_pow, mul_inv]
          norm_num; ring
        rw [hsq]; ring
      · intro i
        simpa only [V', etrees', Fin.snoc_castSucc, Fin.val_castSucc] using hV i
    · intro a _ b _ hab
      cases a using Fin.lastCases with
      | last =>
        cases b using Fin.lastCases with
        | last => exact (hab rfl).elim
        | cast j =>
          simp only [Function.onFun, V', Fin.snoc_last, Fin.snoc_castSucc]
          exact hRV_disj.mono ht_sub_R (Finset.subset_biUnion_of_mem V (Finset.mem_univ j))
      | cast i =>
        cases b using Fin.lastCases with
        | last =>
          simp only [Function.onFun, V', Fin.snoc_last, Fin.snoc_castSucc]
          exact (hRV_disj.mono ht_sub_R (Finset.subset_biUnion_of_mem V (Finset.mem_univ i))).symm
        | cast j =>
          simp only [Function.onFun, V', Fin.snoc_castSucc]
          exact hV_disj (Set.mem_univ i) (Set.mem_univ j) (fun h => hab (congrArg Fin.castSucc h))
    · rw [hbiUnion_eq, Finset.disjoint_union_right]
      exact ⟨hdec.1, hRV_disj.mono_left hR''_sub_R⟩
    · rw [hbiUnion_eq, ← Finset.union_assoc, ← hdec.2.1, ← hS_eq]

/-- Helper: restricting a disjoint list of trees to a subset `W` gives a bound on
`‖carlesonForm N (unionTiles trees ∩ W) f g‖` from a single-tree estimate. -/
private lemma norm_carlesonForm_unionTiles_inter_le {N : ℝ → ℝ} (hN : Measurable N)
    {S W : Finset Tile} {trees : List SelectedTree}
    (_ht_sub : unionTiles trees ⊆ S)
    (hpw : trees.Pairwise (fun t₁ t₂ => Disjoint t₁.tiles t₂.tiles))
    (htree : ∀ t ∈ trees, IsTree t.tiles t.kTop t.nTop t.ξTop)
    {f g : ℝ → ℂ} (hg_meas : Measurable g) (hg_norm : ∀ x, ‖g x‖ ≤ 1)
    {C : ℝ} (_hC : 0 ≤ C)
    (hBound : ∀ (T : Finset Tile) (k n : ℤ) (ξ : ℝ), T ⊆ unionTiles trees ∩ W →
      IsTree T k n ξ → ‖carlesonForm N T f g‖ ≤ C * (2 : ℝ) ^ k) :
    ‖carlesonForm N (unionTiles trees ∩ W) f g‖ ≤
      C * (trees.map (fun t => (2 : ℝ) ^ t.kTop)).sum := by
  classical
  let treesW : List SelectedTree :=
    trees.map (fun t => ⟨t.tiles ∩ W, t.kTop, t.nTop, t.ξTop⟩)
  have hunion : unionTiles treesW = unionTiles trees ∩ W := by
    have haux : ∀ l : List SelectedTree,
        unionTiles (l.map (fun t => ⟨t.tiles ∩ W, t.kTop, t.nTop, t.ξTop⟩)) =
          unionTiles l ∩ W := by
      intro l
      induction l with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, unionTiles_cons, Finset.union_inter_distrib_right, ih]
    exact haux trees
  have hpwW : treesW.Pairwise (fun t₁ t₂ => Disjoint t₁.tiles t₂.tiles) := by
    rw [List.pairwise_map]
    exact hpw.imp fun h => h.mono Finset.inter_subset_left Finset.inter_subset_left
  rw [← hunion, carlesonForm_unionTiles hN hpwW f g hg_meas hg_norm]
  have hsum_le : ∀ l : List SelectedTree,
      (∀ t ∈ l, ‖carlesonForm N t.tiles f g‖ ≤ C * (2 : ℝ) ^ t.kTop) →
      ‖(l.map (fun t => carlesonForm N t.tiles f g)).sum‖ ≤
        C * (l.map (fun t => (2 : ℝ) ^ t.kTop)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      exact (norm_add_le _ _).trans (add_le_add (hl t (List.mem_cons_self ..))
        (ih fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')))
  refine (hsum_le treesW fun t ht => ?_).trans_eq ?_
  · rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    refine hBound (t₀.tiles ∩ W) t₀.kTop t₀.nTop t₀.ξTop ?_ ?_
    · exact Finset.inter_subset_inter_right (subset_unionTiles_of_mem ht₀)
    · exact fun P hP => htree t₀ ht₀ P (Finset.mem_inter.mp hP).1
  · congr 1
    simp only [treesW, List.map_map, Function.comp_def]

/-- Universal peeling constant `peelConst θ β` for `0 < β < 1/2`, `1 - β < θ ≤ 1`. -/
def peelConst (θ β : ℝ) : ℝ :=
  (4 * energySelectConst) ^ β * (128 : ℝ) ^ (1 - β) * (2 : ℝ) ^ (θ - (1 - β)) *
    (1 - (2 : ℝ)⁻¹ ^ (1 - 2 * β))⁻¹ * (1 - (2 : ℝ)⁻¹ ^ (θ - (1 - β)))⁻¹

lemma peelConst_pos {θ β : ℝ} (_hβ0 : 0 < β) (hβ_half : β < 1 / 2) (hθβ : 1 - β < θ) :
    0 < peelConst θ β := by
  have h1 : (2 : ℝ)⁻¹ ^ (1 - 2 * β) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have h2 : (2 : ℝ)⁻¹ ^ (θ - (1 - β)) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  rw [peelConst]
  have h1' : 0 < 1 - (2 : ℝ)⁻¹ ^ (1 - 2 * β) := sub_pos.mpr h1
  have h2' : 0 < 1 - (2 : ℝ)⁻¹ ^ (θ - (1 - β)) := sub_pos.mpr h2
  positivity [energySelectConst_pos]

/-- **Unified Parameterized Peeling Bound**: given `θ ∈ (0, 1]`, `β ∈ (0, 1/2)` with `1 - β < θ`,
and a tree estimate `‖carlesonForm N T f g‖ ≤ K * E * μ^θ * 2^k` on subtrees of `S`,
`‖carlesonForm N S f g‖ ≤ peelConst θ β * K * E₀^(1 - 2β) * (∫ ‖f‖^2)^β * (volume.real G')^(1 - β)`.
-/
theorem norm_carlesonForm_peeling_le {θ β K E₀ : ℝ}
    (hθ0 : 0 < θ) (hβ0 : 0 < β) (hβ_half : β < 1 / 2) (hθβ : 1 - β < θ)
    (hK : 0 ≤ K) (hE₀ : 0 < E₀)
    {N : ℝ → ℝ} (hN : Measurable N)
    {G' : Set ℝ} (hG' : MeasurableSet G') (hG'_fin : volume G' ≠ ⊤)
    {f g : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg_meas : Measurable g) (hg_norm : ∀ x, ‖g x‖ ≤ 1)
    {S : Finset Tile} (hS_E : HasEnergyBound S f E₀)
    (hTree : ∀ (T : Finset Tile) (k n : ℤ) (ξ : ℝ) (E μ : ℝ),
      T ⊆ S → IsTree T k n ξ → HasEnergyBound T f E → HasMassBound 4 N G' T μ →
      ‖carlesonForm N T f g‖ ≤ K * E * μ ^ θ * (2 : ℝ) ^ k) :
    ‖carlesonForm N S f g‖ ≤
      peelConst θ β * K * E₀ ^ (1 - 2 * β) *
        (∫ x, ‖f x‖ ^ 2) ^ β * (volume.real G') ^ (1 - β) := by
  classical
  have hβ1 : β < 1 := by linarith
  have hL2_nn : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hG'_nn : 0 ≤ volume.real G' := ENNReal.toReal_nonneg
  have hform_biUnion : ∀ {ι : Type} (s : Finset ι) (A : ι → Finset Tile),
      (s : Set ι).PairwiseDisjoint A →
      carlesonForm N (s.biUnion A) f g = ∑ i ∈ s, carlesonForm N (A i) f g := by
    intro ι s A
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hpw
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hdisj : Disjoint (A a) (s.biUnion A) := by
        rw [Finset.disjoint_biUnion_right]
        exact fun b hb => hpw (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hb)
          (fun h => ha (h ▸ hb))
      rw [carlesonForm_union_disjoint hN hdisj f g hg_meas hg_norm,
        ih (hpw.subset (Finset.subset_insert _ _))]
  have hsingle : ∀ P ∈ S, ∀ E μ : ℝ, HasEnergyBound {P} f E → HasMassBound 4 N G' {P} μ →
      ‖carlesonForm N {P} f g‖ ≤ K * E * μ ^ θ * (2 : ℝ) ^ P.k := fun P hPS E μ hE hμ => by
    refine hTree {P} P.k P.n (dyadicCenter (-P.k) P.m) E μ (Finset.singleton_subset_iff.mpr hPS)
      (fun Q hQ => ?_) hE hμ
    rw [Finset.mem_singleton.mp hQ, Tile.spatialInt_eq, Tile.freqInt_eq]
    exact ⟨Subset.rfl, dyadicCenter_mem_dyadicInt _ _⟩
  have hsum_single : ∀ (A : Finset Tile) (E μ : ℝ), A ⊆ S → HasEnergyBound A f E →
      HasMassBound 4 N G' A μ →
      ‖carlesonForm N A f g‖ ≤ K * E * μ ^ θ * ∑ P ∈ S, (2 : ℝ) ^ P.k := fun A E μ hAS hE hμ => by
    have hA_eq : carlesonForm N A f g = ∑ P ∈ A, carlesonForm N {P} f g := by
      have h := hform_biUnion A (fun P : Tile => ({P} : Finset Tile)) (fun a _ b _ hab =>
        Finset.disjoint_singleton.mpr hab)
      simpa using h
    rw [hA_eq]
    calc ‖∑ P ∈ A, carlesonForm N {P} f g‖
        ≤ ∑ P ∈ A, ‖carlesonForm N {P} f g‖ := norm_sum_le _ _
      _ ≤ ∑ P ∈ A, (K * E * μ ^ θ) * (2 : ℝ) ^ P.k :=
          Finset.sum_le_sum fun P hPA =>
            (hsingle P (hAS hPA) E μ (hE.mono (Finset.singleton_subset_iff.mpr hPA))
              (hμ.mono (Finset.singleton_subset_iff.mpr hPA))).trans_eq (by ring)
      _ = (K * E * μ ^ θ) * ∑ P ∈ A, (2 : ℝ) ^ P.k := by rw [Finset.mul_sum]
      _ ≤ (K * E * μ ^ θ) * ∑ P ∈ S, (2 : ℝ) ^ P.k :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hAS fun _ _ _ => (two_zpow_pos _).le)
            (mul_nonneg (mul_nonneg hK hE.1) (Real.rpow_nonneg hμ.1 _))
      _ = _ := by ring
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let L_S : ℝ := ∑ P ∈ S, (2 : ℝ) ^ P.k
  have hLS_nn : 0 ≤ L_S := Finset.sum_nonneg fun _ _ => (two_zpow_pos _).le
  -- Choose `M_max` so the mass remainder `≤ ε / 2`.
  have hM_ex : ∃ M_max : ℕ, K * E₀ * (2 * (2 : ℝ)⁻¹ ^ M_max) ^ θ * L_S ≤ ε / 2 := by
    have htend : Tendsto (fun M : ℕ => K * E₀ * (2 * (2 : ℝ)⁻¹ ^ M) ^ θ * L_S) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => (2 : ℝ)⁻¹ ^ M) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 : Tendsto (fun M : ℕ => (2 * (2 : ℝ)⁻¹ ^ M) ^ θ) atTop (𝓝 ((2 * 0 : ℝ) ^ θ)) :=
        ((tendsto_const_nhds.mul h1).rpow_const (Or.inr hθ0.le))
      rw [mul_zero, Real.zero_rpow hθ0.ne'] at h2
      simpa using ((tendsto_const_nhds.mul h2).mul tendsto_const_nhds :
        Tendsto (fun M : ℕ => (K * E₀) * (2 * (2 : ℝ)⁻¹ ^ M) ^ θ * L_S) atTop
          (𝓝 ((K * E₀) * 0 * L_S)))
    have hev := (Metric.tendsto_atTop.mp htend) (ε / 2) (by linarith)
    obtain ⟨M_max, hM⟩ := hev
    refine ⟨M_max, ?_⟩
    have h0 := hM M_max le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
    exact h0.le
  -- Choose `J_max` so the energy remainder `≤ ε / 2`.
  have hJ_ex : ∃ J_max : ℕ, K * (E₀ * (2 : ℝ)⁻¹ ^ J_max) * (2 : ℝ) ^ θ * L_S ≤ ε / 2 := by
    have htend : Tendsto (fun J : ℕ => K * (E₀ * (2 : ℝ)⁻¹ ^ J) * (2 : ℝ) ^ θ * L_S)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun J : ℕ => (2 : ℝ)⁻¹ ^ J) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (((tendsto_const_nhds.mul (tendsto_const_nhds.mul h1)).mul
        tendsto_const_nhds).mul tendsto_const_nhds :
        Tendsto (fun J : ℕ => K * (E₀ * (2 : ℝ)⁻¹ ^ J) * (2 : ℝ) ^ θ * L_S) atTop
          (𝓝 (K * (E₀ * 0) * (2 : ℝ) ^ θ * L_S)))
    have hev := (Metric.tendsto_atTop.mp htend) (ε / 2) (by linarith)
    obtain ⟨J_max, hJ⟩ := hev
    refine ⟨J_max, ?_⟩
    have h0 := hJ J_max le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
    exact h0.le
  obtain ⟨M_max, hM_rem⟩ := hM_ex
  obtain ⟨J_max, hJ_rem⟩ := hJ_ex
  obtain ⟨R, U, trees, hRS, hR_mass, hU, hU_disj, hRU_disj, hS_mass⟩ :=
    exists_mass_peeling hN hG' hG'_fin S M_max
  obtain ⟨R', V, etrees, hR'S, hR'_E, hV, hV_disj, hRV_disj, hS_en⟩ :=
    exists_energy_peeling hf S hE₀ hS_E J_max
  let Uall := Finset.univ.biUnion U
  let Vall := Finset.univ.biUnion V
  have hS_split : S = R ∪ ((R' \ R) ∪ (Uall ∩ Vall)) := by
    ext P
    constructor
    · intro hPS
      by_cases hPR : P ∈ R
      · exact Finset.mem_union_left _ hPR
      · refine Finset.mem_union_right _ ?_
        have hPU : P ∈ Uall := by
          rw [hS_mass] at hPS
          exact (Finset.mem_union.mp hPS).resolve_left hPR
        by_cases hPR' : P ∈ R'
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hPR', hPR⟩)
        · have hPV : P ∈ Vall := by
            rw [hS_en] at hPS
            exact (Finset.mem_union.mp hPS).resolve_left hPR'
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hPU, hPV⟩)
    · intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hRS h1
      · rcases Finset.mem_union.mp h2 with h3 | h4
        · exact hR'S (Finset.mem_sdiff.mp h3).1
        · exact hS_mass ▸ Finset.mem_union_right _ (Finset.mem_inter.mp h4).1
  have hdisj1 : Disjoint R ((R' \ R) ∪ (Uall ∩ Vall)) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_sdiff, hRU_disj.mono_right Finset.inter_subset_left⟩
  have hdisj2 : Disjoint (R' \ R) (Uall ∩ Vall) :=
    hRV_disj.mono Finset.sdiff_subset Finset.inter_subset_right
  have hUV_eq : Uall ∩ Vall = Finset.univ.biUnion (fun m : Fin M_max =>
      Finset.univ.biUnion (fun j : Fin J_max => U m ∩ V j)) := by
    ext P; simp [Uall, Vall]
  have hform_total : carlesonForm N S f g =
      carlesonForm N R f g + carlesonForm N (R' \ R) f g +
        ∑ m : Fin M_max, ∑ j : Fin J_max, carlesonForm N (U m ∩ V j) f g := by
    rw [hS_split, carlesonForm_union_disjoint hN hdisj1 f g hg_meas hg_norm,
      carlesonForm_union_disjoint hN hdisj2 f g hg_meas hg_norm, ← add_assoc]
    congr 1
    rw [hUV_eq]
    have houter := hform_biUnion Finset.univ
      (fun m : Fin M_max => Finset.univ.biUnion (fun j : Fin J_max => U m ∩ V j))
      (fun m₁ _ m₂ _ hne => by
        rw [Function.onFun, Finset.disjoint_biUnion_left]
        intro j₁ _; rw [Finset.disjoint_biUnion_right]; intro j₂ _
        exact (hU_disj (Set.mem_univ m₁) (Set.mem_univ m₂) hne).mono
          Finset.inter_subset_left Finset.inter_subset_left)
    rw [houter]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact hform_biUnion Finset.univ (fun j : Fin J_max => U m ∩ V j) (fun j₁ _ j₂ _ hne =>
      (hV_disj (Set.mem_univ j₁) (Set.mem_univ j₂) hne).mono
        Finset.inter_subset_right Finset.inter_subset_right)
  have hrem1 : ‖carlesonForm N R f g‖ ≤ ε / 2 :=
    (hsum_single R E₀ (2 * (2 : ℝ)⁻¹ ^ M_max) hRS (hS_E.mono hRS) hR_mass).trans hM_rem
  have hrem2 : ‖carlesonForm N (R' \ R) f g‖ ≤ ε / 2 :=
    (hsum_single (R' \ R) (E₀ * (2 : ℝ)⁻¹ ^ J_max) 2 (Finset.sdiff_subset.trans hR'S)
      (hR'_E.mono Finset.sdiff_subset)
      (hasMassBound_two (M := 4) (by omega) N G' _)).trans hJ_rem
  have hslice : ∀ (m : Fin M_max) (j : Fin J_max),
      ‖carlesonForm N (U m ∩ V j) f g‖ ≤
        K * (4 * energySelectConst) ^ β * (128 : ℝ) ^ (1 - β) * (2 : ℝ) ^ (θ - (1 - β)) *
          E₀ ^ (1 - 2 * β) * (∫ x, ‖f x‖ ^ 2) ^ β * (volume.real G') ^ (1 - β) *
          ((2 : ℝ)⁻¹ ^ (θ - (1 - β))) ^ (m : ℕ) *
          ((2 : ℝ)⁻¹ ^ (1 - 2 * β)) ^ (j : ℕ) := fun m j => by
    let μ_m : ℝ := 2 * (2 : ℝ)⁻¹ ^ (m : ℕ)
    let E_j : ℝ := E₀ * (2 : ℝ)⁻¹ ^ (j : ℕ)
    have hμ_pos : 0 < μ_m := by positivity
    have hE_pos : 0 < E_j := by positivity
    obtain ⟨hUm_eq, hUm_sub, hUm_mass, hUm_pw, hUm_tree, hUm_sum⟩ := hU m
    obtain ⟨hVj_eq, hVj_sub, hVj_E, hVj_pw, hVj_tree, hVj_sum⟩ := hV j
    have hUV_sub : U m ∩ V j ⊆ S := Finset.inter_subset_left.trans hUm_sub
    have hUV_E : HasEnergyBound (U m ∩ V j) f E_j := hVj_E.mono Finset.inter_subset_right
    have hUV_mass : HasMassBound 4 N G' (U m ∩ V j) μ_m := hUm_mass.mono Finset.inter_subset_left
    have hC_nn : 0 ≤ K * E_j * μ_m ^ θ := by positivity
    -- Bound 1 via mass trees `trees m`
    have hB_mass : ‖carlesonForm N (U m ∩ V j) f g‖ ≤
        K * E_j * μ_m ^ θ * (128 * μ_m⁻¹ * volume.real G') := by
      have h1 := norm_carlesonForm_unionTiles_inter_le hN (hUm_eq ▸ hUm_sub) hUm_pw hUm_tree
        hg_meas hg_norm hC_nn (W := V j) (fun T k n ξ hTsub hT => by
          rw [← hUm_eq] at hTsub
          exact hTree T k n ξ E_j μ_m (hTsub.trans hUV_sub) hT (hUV_E.mono hTsub)
            (hUV_mass.mono hTsub))
      rw [← hUm_eq] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC_nn)
      refine hUm_sum.trans_eq ?_
      have hμ_inv : 128 * μ_m⁻¹ = 64 * (2 : ℝ) ^ (m : ℕ) := by
        dsimp only [μ_m]
        rw [mul_inv, inv_pow, inv_inv]; ring
      rw [hμ_inv]
    -- Bound 2 via energy trees `etrees j`
    have hB_en : ‖carlesonForm N (U m ∩ V j) f g‖ ≤
        K * E_j * μ_m ^ θ * (4 * energySelectConst * (E_j ^ 2)⁻¹ * ∫ x, ‖f x‖ ^ 2) := by
      have h1 := norm_carlesonForm_unionTiles_inter_le hN (hVj_eq ▸ hVj_sub) hVj_pw hVj_tree
        hg_meas hg_norm hC_nn (W := U m) (fun T k n ξ hTsub hT => by
          rw [← hVj_eq, Finset.inter_comm] at hTsub
          exact hTree T k n ξ E_j μ_m (hTsub.trans hUV_sub) hT (hUV_E.mono hTsub)
            (hUV_mass.mono hTsub))
      rw [← hVj_eq, Finset.inter_comm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hVj_sum hC_nn)
    have hcomb := le_rpow_mul_rpow_of_le (norm_nonneg _) hB_en hB_mass hβ0 hβ1
    refine hcomb.trans_eq ?_
    have hK_pow : (K * E_j * μ_m ^ θ) ^ β * (K * E_j * μ_m ^ θ) ^ (1 - β) = K * E_j * μ_m ^ θ := by
      by_cases hC0 : K * E_j * μ_m ^ θ = 0
      · rw [hC0, Real.zero_rpow hβ0.ne', zero_mul]
      · have hCpos : 0 < K * E_j * μ_m ^ θ := lt_of_le_of_ne hC_nn (Ne.symm hC0)
        rw [← Real.rpow_add hCpos, add_sub_cancel, Real.rpow_one]
    have hE_pow : E_j * ((E_j ^ 2)⁻¹) ^ β =
        E₀ ^ (1 - 2 * β) * ((2 : ℝ)⁻¹ ^ (1 - 2 * β)) ^ (j : ℕ) := by
      have h1 : ((E_j ^ 2)⁻¹) ^ β = E_j ^ (-(2 * β)) := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast E_j 2,
          ← Real.rpow_mul hE_pos.le, ← Real.rpow_neg hE_pos.le]
        push_cast; rfl
      rw [h1, ← Real.rpow_one_add' hE_pos.le (by linarith : (1 : ℝ) + -(2 * β) ≠ 0),
        show (1 : ℝ) + -(2 * β) = 1 - 2 * β by ring]
      dsimp only [E_j]
      rw [Real.mul_rpow hE₀.le (by positivity), ← Real.rpow_natCast ((2 : ℝ)⁻¹) j,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), mul_comm (j : ℝ),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), Real.rpow_natCast]
    have hμ_pow : μ_m ^ θ * (μ_m⁻¹) ^ (1 - β) =
        (2 : ℝ) ^ (θ - (1 - β)) * ((2 : ℝ)⁻¹ ^ (θ - (1 - β))) ^ (m : ℕ) := by
      have h1 : (μ_m⁻¹) ^ (1 - β) = μ_m ^ (-(1 - β)) := by
        rw [Real.inv_rpow hμ_pos.le, Real.rpow_neg hμ_pos.le]
      rw [h1, ← Real.rpow_add hμ_pos, show θ + -(1 - β) = θ - (1 - β) by ring]
      dsimp only [μ_m]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
        ← Real.rpow_natCast ((2 : ℝ)⁻¹) m,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), mul_comm (m : ℝ),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), Real.rpow_natCast]
    have hfac1 : (K * E_j * μ_m ^ θ * (4 * energySelectConst * (E_j ^ 2)⁻¹ * ∫ x, ‖f x‖ ^ 2)) ^ β =
        (K * E_j * μ_m ^ θ) ^ β *
          ((4 * energySelectConst) ^ β * ((E_j ^ 2)⁻¹) ^ β * (∫ x, ‖f x‖ ^ 2) ^ β) := by
      rw [Real.mul_rpow hC_nn (by positivity [energySelectConst_pos])]
      congr 1
      rw [Real.mul_rpow (by positivity [energySelectConst_pos]) hL2_nn,
        Real.mul_rpow (by positivity [energySelectConst_pos]) (by positivity)]
    have hfac2 : (K * E_j * μ_m ^ θ * (128 * μ_m⁻¹ * volume.real G')) ^ (1 - β) =
        (K * E_j * μ_m ^ θ) ^ (1 - β) *
          ((128 : ℝ) ^ (1 - β) * (μ_m⁻¹) ^ (1 - β) * (volume.real G') ^ (1 - β)) := by
      rw [Real.mul_rpow hC_nn (by positivity)]
      congr 1
      rw [Real.mul_rpow (by positivity) hG'_nn,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 128) (by positivity)]
    rw [hfac1, hfac2]
    calc (K * E_j * μ_m ^ θ) ^ β *
            ((4 * energySelectConst) ^ β * ((E_j ^ 2)⁻¹) ^ β * (∫ x, ‖f x‖ ^ 2) ^ β) *
          ((K * E_j * μ_m ^ θ) ^ (1 - β) *
            ((128 : ℝ) ^ (1 - β) * (μ_m⁻¹) ^ (1 - β) * (volume.real G') ^ (1 - β)))
        = ((K * E_j * μ_m ^ θ) ^ β * (K * E_j * μ_m ^ θ) ^ (1 - β)) *
            (4 * energySelectConst) ^ β * (128 : ℝ) ^ (1 - β) *
            ((E_j ^ 2)⁻¹) ^ β * (μ_m⁻¹) ^ (1 - β) *
            (∫ x, ‖f x‖ ^ 2) ^ β * (volume.real G') ^ (1 - β) := by ring
      _ = K * (4 * energySelectConst) ^ β * (128 : ℝ) ^ (1 - β) *
            (E_j * ((E_j ^ 2)⁻¹) ^ β) * (μ_m ^ θ * (μ_m⁻¹) ^ (1 - β)) *
            (∫ x, ‖f x‖ ^ 2) ^ β * (volume.real G') ^ (1 - β) := by rw [hK_pow]; ring
      _ = _ := by rw [hE_pow, hμ_pow]; ring
  have hmain_sum : ‖∑ m : Fin M_max, ∑ j : Fin J_max, carlesonForm N (U m ∩ V j) f g‖ ≤
      peelConst θ β * K * E₀ ^ (1 - 2 * β) * (∫ x, ‖f x‖ ^ 2) ^ β * (volume.real G') ^ (1 - β) := by
    let B : ℝ := K * (4 * energySelectConst) ^ β * (128 : ℝ) ^ (1 - β) *
      (2 : ℝ) ^ (θ - (1 - β)) * E₀ ^ (1 - 2 * β) * (∫ x, ‖f x‖ ^ 2) ^ β *
      (volume.real G') ^ (1 - β)
    have hB_nn : 0 ≤ B := by positivity [energySelectConst_pos]
    have hr1 : (2 : ℝ)⁻¹ ^ (θ - (1 - β)) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
    have hr2 : (2 : ℝ)⁻¹ ^ (1 - 2 * β) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
    calc ‖∑ m : Fin M_max, ∑ j : Fin J_max, carlesonForm N (U m ∩ V j) f g‖
        ≤ ∑ m : Fin M_max, ∑ j : Fin J_max, ‖carlesonForm N (U m ∩ V j) f g‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ m : Fin M_max, ∑ j : Fin J_max,
            B * ((2 : ℝ)⁻¹ ^ (θ - (1 - β))) ^ (m : ℕ) *
              ((2 : ℝ)⁻¹ ^ (1 - 2 * β)) ^ (j : ℕ) :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun j _ => hslice m j
      _ = B * (∑ m : Fin M_max, ((2 : ℝ)⁻¹ ^ (θ - (1 - β))) ^ (m : ℕ)) *
            (∑ j : Fin J_max, ((2 : ℝ)⁻¹ ^ (1 - 2 * β)) ^ (j : ℕ)) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ B * (1 - (2 : ℝ)⁻¹ ^ (θ - (1 - β)))⁻¹ * (1 - (2 : ℝ)⁻¹ ^ (1 - 2 * β))⁻¹ := by
          have h1 := sum_fin_pow_le_inv_sub (by positivity) hr1 M_max
          have h2 := sum_fin_pow_le_inv_sub (by positivity) hr2 J_max
          have h1_nn : 0 ≤ ∑ m : Fin M_max, ((2 : ℝ)⁻¹ ^ (θ - (1 - β))) ^ (m : ℕ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have h2_nn : 0 ≤ (1 - (2 : ℝ)⁻¹ ^ (1 - 2 * β))⁻¹ :=
            inv_nonneg.mpr (sub_nonneg.mpr hr2.le)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hB_nn) h2
            (Finset.sum_nonneg fun _ _ => by positivity)
            (mul_nonneg hB_nn (inv_nonneg.mpr (sub_nonneg.mpr hr1.le)))
      _ = peelConst θ β * K * E₀ ^ (1 - 2 * β) * (∫ x, ‖f x‖ ^ 2) ^ β *
            (volume.real G') ^ (1 - β) := by
          rw [peelConst]; dsimp only [B]; ring
  rw [hform_total]
  calc ‖carlesonForm N R f g + carlesonForm N (R' \ R) f g +
          ∑ m : Fin M_max, ∑ j : Fin J_max, carlesonForm N (U m ∩ V j) f g‖
      ≤ ‖carlesonForm N R f g‖ + ‖carlesonForm N (R' \ R) f g‖ +
          ‖∑ m : Fin M_max, ∑ j : Fin J_max, carlesonForm N (U m ∩ V j) f g‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ε / 2 + ε / 2 +
          peelConst θ β * K * E₀ ^ (1 - 2 * β) * (∫ x, ‖f x‖ ^ 2) ^ β *
            (volume.real G') ^ (1 - β) := by linarith
    _ = peelConst θ β * K * E₀ ^ (1 - 2 * β) * (∫ x, ‖f x‖ ^ 2) ^ β *
          (volume.real G') ^ (1 - β) + ε := by ring


end CarlesonHunt

end
