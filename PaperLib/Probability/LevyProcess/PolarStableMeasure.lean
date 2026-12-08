module

public import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
public import PaperLib.Probability.LevyProcess.AlphaStableProcess

/-!
# Canonical Lévy Triplets and Sato's Polar Spectral Representation

Develops the canonical Lévy triplet representation for càdlàg Lévy processes on $\mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`) and Sato's polar spectral characterization of multivariate symmetric
$\alpha$-stable Lévy processes ($\alpha \in (0, 2)$), building on
`PaperLib.Probability.LevyProcess.LevyKhintchineDecomp` and
`PaperLib.Probability.LevyProcess.AlphaStableProcess`:

1. **Canonical Lévy triplet of a càdlàg Lévy process**
   (`ProbabilityTheory.existsUnique_levyTriplet_of_isLevyProcess`): every càdlàg Lévy process
   $(X_t)_{t \ge 0}$ on $\mathbb{R}^d$ admits a unique Lévy triplet $\tau$ such that
   $\mathbb{P} \circ X_s^{-1} = P_s^\tau$ for every $s \in \mathbb{R}_{\ge 0}$.
2. **Polar power-law Lévy measures** (`ProbabilityTheory.radialPowerMeasure`,
   `ProbabilityTheory.polarStableLevyMeasure`,
   `ProbabilityTheory.isLevyMeasure_polarStableLevyMeasure`,
   `ProbabilityTheory.polarStableLevyMeasure_real_compl_closedBall_one`,
   `ProbabilityTheory.polarStableLevyMeasure_real_compl_ball_one`,
   `ProbabilityTheory.polarStableLevyMeasure_injective`,
   `ProbabilityTheory.integral_polarStableLevyMeasure_of_symm`): pushforward of
   $\mu \otimes (\mathbf{1}_{(0, \infty)}(r)\,r^{-(1+\alpha)}\,\mathrm{d}r)$ under
   $(z, r) \mapsto r z$ for a finite spherical measure $\mu$ on
   $\mathcal{S} = \{z \in \mathbb{R}^d : \|z\| = 1\}$, exterior shell masses
   $\mu(\mathcal{S}) / \alpha$, injectivity of $\mu \mapsto \nu_{\alpha, \mu}$, and bilateral
   radial integral reduction under antipodal symmetry of $\mu$.
3. **Symmetric $\alpha$-stable Lévy processes and Sato's polar spectral theorem**
   (`ProbabilityTheory.IsSymAlphaStableProcess`,
   `ProbabilityTheory.IsSymAlphaStableProcess.existsUnique_polar_spectral`): characterization of
   the unique canonical triplet $\tau = (0, 0, \nu_{\alpha, \mu})$ of any $d$-dimensional
   symmetric $\alpha$-stable Lévy process via a unique nonzero finite reflection-symmetric
   spherical spectral measure $\mu$.
4. **Non-vacuity and separation witnesses**
   (`ProbabilityTheory.isSymAlphaStableProcess_three_halves`,
   `ProbabilityTheory.not_isSymAlphaStableProcess_zero`): explicit one-dimensional symmetric
   $(3 / 2)$-stable Lévy process realized as the difference of two independent spectrally
   positive $(3 / 2)$-stable processes, and non-degeneracy separation via the identically zero
   process.

## Main declarations

* `ProbabilityTheory.existsUnique_levyTriplet_of_isLevyProcess`.
* `ProbabilityTheory.radialPowerMeasure`, `ProbabilityTheory.radialPowerMeasure_def`,
  `ProbabilityTheory.polarStableLevyMeasure`, `ProbabilityTheory.polarStableLevyMeasure_def`,
  `ProbabilityTheory.isLevyMeasure_polarStableLevyMeasure`,
  `ProbabilityTheory.polarStableLevyMeasure_real_compl_closedBall_one`,
  `ProbabilityTheory.polarStableLevyMeasure_real_compl_ball_one`,
  `ProbabilityTheory.polarStableLevyMeasure_injective`,
  `ProbabilityTheory.integral_polarStableLevyMeasure_of_symm`.
* `ProbabilityTheory.IsSymAlphaStableProcess`, `ProbabilityTheory.isSymAlphaStableProcess_iff`,
  `ProbabilityTheory.IsSymAlphaStableProcess.existsUnique_polar_spectral`.
* `ProbabilityTheory.isSymAlphaStableProcess_three_halves`,
  `ProbabilityTheory.not_isSymAlphaStableProcess_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev UnitSphere (d : ℕ) := Metric.sphere (0 : Euc d) 1

/-! ### Canonical Lévy triplet of a càdlàg Lévy process -/

section CanonicalTriplet

variable {d : ℕ}

private lemma continuousWithinAt_Ici_of_isCadlag {E : Type*} [TopologicalSpace E] {g : ℝ → E}
    (hg : IsCadlag (fun s : ℝ≥0 ↦ g (s : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt g (Ici t) t := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  let t' : ℝ≥0 := ⟨t, ht⟩
  have hmap : Tendsto Real.toNNReal (𝓝[>] t) (𝓝[>] t') :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have hc := (continuous_real_toNNReal.tendsto t).mono_left
            (nhdsWithin_le_nhds (s := Ioi t)); rwa [Real.toNNReal_of_nonneg ht] at hc)
      (by filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
          change t' < Real.toNNReal s
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s (ht.trans hs.le)]; exact hs)
  exact ((hg.isRightContinuous t').tendsto.comp hmap).congr'
    (by filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        simp [Real.coe_toNNReal s (ht.trans hs.le)])

private lemma isConvSemigroup_map_of_isLevyProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → Euc d} (hX : IsLevyProcess P X) :
    IsConvSemigroup (fun s : ℝ≥0 ↦ P.map (X s)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hprob_map : ∀ {f : Ω → Euc d}, Measurable f → IsProbabilityMeasure (P.map f) :=
    fun hf ↦ ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; exact measure_univ⟩
  rw [isConvSemigroup_iff]
  refine ⟨?_, ⟨fun s ↦ hprob_map (hX.measurable_eval s.2), fun s t ↦ ?_⟩⟩
  · have hz : X (0 : ℝ≥0) = fun _ ↦ (0 : Euc d) := funext hX.zero_apply
    rw [hz, Measure.map_const, measure_univ, one_smul]
  · refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    have hms := hX.measurable_eval s.2
    have hmst := hX.measurable_eval (s + t).2
    have hind : IndepFun (X s) (fun ω ↦ X (s + t) ω - X s ω) P :=
      hX.hasIndepIncrements.indepFun_eval_sub (r := (0 : ℝ≥0)) (s := s) (t := s + t)
        zero_le le_self_add (ae_of_all P hX.zero_apply)
    have hcexp : Continuous
        (fun z : EuclideanSpace ℝ (Fin d) ↦ Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I)) := by
      fun_prop
    have hmul := (hind.comp hcexp.measurable hcexp.measurable).integral_mul_eq_mul_integral
      (hcexp.measurable.comp hms).aestronglyMeasurable
      (hcexp.measurable.comp (hmst.sub hms)).aestronglyMeasurable
    have hstat : P.map (fun ω ↦ X (s + t) ω - X s ω) = P.map (X t) := by
      have hsub : P.map (fun ω ↦ X (s + t) ω - X s ω) =
          P.map (X (((s + t : ℝ≥0) : ℝ) - (s : ℝ))) :=
        hX.map_sub_eq s.2 (by exact_mod_cast (le_self_add : s ≤ s + t))
      have ht_eq : ((s + t : ℝ≥0) : ℝ) - (s : ℝ) = (t : ℝ) := by push_cast; ring
      rw [ht_eq] at hsub
      simpa only [NNReal.coe_add] using hsub
    have : IsProbabilityMeasure (P.map (X s)) := hprob_map hms
    have : IsProbabilityMeasure (P.map (X t)) := hprob_map (hX.measurable_eval t.2)
    have hint_map : ∀ {f : Ω → Euc d}, Measurable f →
        ∫ x : Euc d, Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I) ∂P.map f =
          ∫ ω, Complex.exp ((⟪f ω, u⟫ : ℂ) * Complex.I) ∂P :=
      fun hf ↦ integral_map (hf.aemeasurable (μ := P)) hcexp.aestronglyMeasurable
    rw [charFun_conv]
    calc charFun (P.map (X (s + t))) u
      _ = ∫ ω, Complex.exp ((⟪X (s + t) ω, u⟫ : ℂ) * Complex.I) ∂P :=
          (charFun_apply u).trans (hint_map hmst)
      _ = (∫ ω, Complex.exp ((⟪X s ω, u⟫ : ℂ) * Complex.I) ∂P) *
            ∫ ω, Complex.exp ((⟪X (s + t) ω - X s ω, u⟫ : ℂ) * Complex.I) ∂P :=
          (integral_congr_ae (ae_of_all _ fun ω ↦ by
            conv_lhs => rw [(add_sub_cancel (X s ω) (X (s + t) ω)).symm]
            rw [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]; rfl)).trans hmul
      _ = charFun (P.map (X s)) u * charFun (P.map (X t)) u :=
          congrArg₂ (· * ·) ((charFun_apply u).trans (hint_map hms)).symm
            ((congrFun (congrArg charFun hstat) u).symm.trans
              ((charFun_apply u).trans (hint_map (hmst.sub hms)))).symm

/-- Every càdlàg Lévy process on $\mathbb{R}^d$ has a unique canonical Lévy triplet $\tau$
whose convolution semigroup reproduces all one-dimensional marginal laws. -/
theorem existsUnique_levyTriplet_of_isLevyProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X) :
    ∃! τ : LevyTriplet d, ∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup τ s := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let μ : ℝ≥0 → Measure (Euc d) := fun s ↦ P.map (X s)
  have hsg : IsConvSemigroup μ := isConvSemigroup_map_of_isLevyProcess hX
  obtain ⟨τ, hτ1, hτ_uniq⟩ :=
    existsUnique_levyTriplet_of_isInfinitelyDivisible (hsg.isInfinitelyDivisible 1)
  refine ⟨τ, fun s ↦ ?_, fun τ' hτ' ↦ hτ_uniq τ' (hτ' 1)⟩
  have hnat : ∀ n : ℕ, μ (n : ℝ≥0) = levyKhintchineSemigroup τ (n : ℝ≥0) := fun n ↦ by
    rw [hsg.natCast_eq_convolutionPower n,
      (isConvSemigroup_levyKhintchineSemigroup τ).natCast_eq_convolutionPower n, hτ1]
  have hrat : ∀ p q : ℕ, 0 < q →
      μ ((p : ℝ≥0) / (q : ℝ≥0)) = levyKhintchineSemigroup τ ((p : ℝ≥0) / (q : ℝ≥0)) :=
    fun p q hq ↦ by
      let r : ℝ≥0 := (p : ℝ≥0) / (q : ℝ≥0)
      have hqr : r * (q : ℝ≥0) = (p : ℝ≥0) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne')
      have : IsProbabilityMeasure (μ r) := hsg.isProbabilityMeasure r
      have hpow1 : (μ r).convolutionPower q = μ (p : ℝ≥0) := by
        have h1 := ((hsg.scale r).natCast_eq_convolutionPower q).symm
        simpa only [mul_one, hqr] using h1
      have hpow2 : (levyKhintchineSemigroup τ r).convolutionPower q =
          levyKhintchineSemigroup τ (p : ℝ≥0) := by
        have h2 :=
          (((isConvSemigroup_levyKhintchineSemigroup τ).scale r).natCast_eq_convolutionPower
            q).symm
        simpa only [mul_one, hqr] using h2
      exact (isInfinitelyDivisible_levyKhintchineSemigroup τ (p : ℝ≥0)).root_unique hq
        (hpow1.trans (hnat p)) hpow2
  have : IsProbabilityMeasure (μ s) := hsg.isProbabilityMeasure s
  have : IsFiniteMeasure (μ s) := ⟨measure_lt_top (μ s) Set.univ⟩
  refine levyKhintchineSemigroup_eq_of_charFun fun u ↦ ?_
  choose q hq_gt hq_lt using fun n : ℕ ↦
    exists_rat_btwn (lt_add_of_pos_right (s : ℝ) (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹))
  let r : ℕ → ℝ≥0 := fun n ↦ ⟨(q n : ℝ), (NNReal.coe_nonneg s).trans (hq_gt n).le⟩
  have hr_eq : ∀ n : ℕ, μ (r n) = levyKhintchineSemigroup τ (r n) := fun n ↦ by
    have hq_nn : (0 : ℚ) ≤ q n := Rat.cast_nonneg.mp ((NNReal.coe_nonneg s).trans (hq_gt n).le)
    have hnum : ((q n).num.natAbs : ℤ) = (q n).num :=
      Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq_nn)
    have hr_div : r n = ((q n).num.natAbs : ℝ≥0) / ((q n).den : ℝ≥0) := by
      ext; change (q n : ℝ) = ((q n).num.natAbs : ℝ) / ((q n).den : ℝ)
      rw [← Int.cast_natCast, hnum, Rat.cast_def]
    rw [hr_div]; exact hrat (q n).num.natAbs (q n).den (q n).pos
  have hr_tend : Tendsto r atTop (𝓝 s) := by
    rw [← NNReal.tendsto_coe]
    have hlim : Tendsto (fun n : ℕ ↦ (s : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 ((s : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim) (fun n ↦ (hq_gt n).le) (fun n ↦ (hq_lt n).le)
  have hchar_left : Tendsto (fun n ↦ charFun (μ (r n)) u) atTop (𝓝 (charFun (μ s) u)) := by
    have hcexp : Continuous (fun z : Euc d ↦ Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I)) := by
      fun_prop
    have hcexp' : Continuous
        (fun z : EuclideanSpace ℝ (Fin d) ↦ Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I)) := hcexp
    have hchar_t : ∀ t : ℝ≥0,
        charFun (μ t) u = ∫ ω, Complex.exp ((⟪X t ω, u⟫ : ℂ) * Complex.I) ∂P := fun t ↦
      (charFun_apply u).trans
        (integral_map (hX.measurable_eval t.2).aemeasurable hcexp'.aestronglyMeasurable)
    simp_rw [hchar_t]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hcexp.measurable.comp (hX.measurable_eval (r n).2)).aestronglyMeasurable)
      (integrable_const 1)
      (fun _ ↦ ae_of_all _ fun _ ↦ by simp [Complex.norm_exp_ofReal_mul_I])
      (ae_of_all _ fun ω ↦ (hcexp.tendsto _).comp
        ((continuousWithinAt_Ici_of_isCadlag (g := fun t : ℝ ↦ X t ω)
          (hX.isCadlag ω) s.2).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (NNReal.tendsto_coe.mpr hr_tend) (.of_forall fun n ↦ (hq_gt n).le))))
  have hchar_right : Tendsto (fun n ↦ charFun (μ (r n)) u) atTop
      (𝓝 (Complex.exp ((s : ℂ) * levyKhintchineExponent τ u))) := by
    simp_rw [hr_eq, charFun_levyKhintchineSemigroup]
    exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp NNReal.continuous_coe).mul continuous_const)).tendsto s).comp
      hr_tend
  exact tendsto_nhds_unique hchar_left hchar_right

end CanonicalTriplet

/-! ### Polar power-law Lévy measures -/

section PolarMeasure

/-- Radial power-law measure $\mathbf{1}_{(0, \infty)}(r)\, r^{-(1 + \alpha)}\,\mathrm{d}r$ on
$\mathbb{R}$. -/
def radialPowerMeasure (α : ℝ) : Measure ℝ :=
  volume.withDensity fun r : ℝ ↦
    Set.Ioi (0 : ℝ) |>.indicator (fun r ↦ ENNReal.ofReal (r ^ (-(1 + α)))) r

/-- Defining equation for `ProbabilityTheory.radialPowerMeasure`. -/
theorem radialPowerMeasure_def (α : ℝ) :
    radialPowerMeasure α = volume.withDensity fun r : ℝ ↦
      Set.Ioi (0 : ℝ) |>.indicator (fun r ↦ ENNReal.ofReal (r ^ (-(1 + α)))) r := (rfl)

/-- Polar $\alpha$-stable Lévy measure on $\mathbb{R}^d$ induced by a spherical measure $\mu$ on
the unit sphere $\mathcal{S} = \{z \in \mathbb{R}^d : \|z\| = 1\}$. -/
def polarStableLevyMeasure {d : ℕ} (α : ℝ)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (μ.prod (radialPowerMeasure α)).map
    (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
      p.2 • (p.1 : EuclideanSpace ℝ (Fin d)))

/-- Defining equation for `ProbabilityTheory.polarStableLevyMeasure`. -/
theorem polarStableLevyMeasure_def {d : ℕ} (α : ℝ)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    polarStableLevyMeasure α μ = (μ.prod (radialPowerMeasure α)).map
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
        p.2 • (p.1 : EuclideanSpace ℝ (Fin d))) := (rfl)

private def polarMap (d : ℕ) (p : UnitSphere d × ℝ) : Euc d := p.2 • (p.1 : Euc d)

private lemma measurable_polarMap (d : ℕ) : Measurable (polarMap d) :=
  (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable

private lemma measurable_radialPowerDensity (α : ℝ) :
    Measurable fun r : ℝ ↦
      (Set.Ioi (0 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (r ^ (-(1 + α)))) r :=
  ((measurable_id.pow_const (-(1 + α))).ennreal_ofReal).indicator measurableSet_Ioi

private lemma radialPowerMeasure_Iic_zero (α : ℝ) : radialPowerMeasure α (Iic 0) = 0 := by
  rw [radialPowerMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic (fun r hr ↦
      Set.indicator_of_notMem (not_lt.mpr hr) _),
    lintegral_zero]

private lemma radialPowerMeasure_singleton (α r : ℝ) : radialPowerMeasure α {r} = 0 := by
  rw [radialPowerMeasure_def, withDensity_apply _ isClosed_singleton.measurableSet,
    Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]

private lemma radialPowerMeasure_Ioi {α a : ℝ} (hα₀ : 0 < α) (ha : 0 < a) :
    radialPowerMeasure α (Ioi a) = ENNReal.ofReal (a ^ (-α) / α) := by
  have hderiv : ∀ r ∈ Ici a,
      HasDerivAt (fun x : ℝ ↦ -(1 / α) * x ^ (-α)) (r ^ (-(1 + α))) r := fun r hr ↦ by
    have hd := (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hr).ne') (p := -α)).const_mul
      (-(1 / α))
    convert hd using 1
    have h1 : -(1 / α) * (-α) = 1 := by field_simp [hα₀.ne']
    have h2 : -α - 1 = -(1 + α) := by ring
    rw [← mul_assoc, h1, one_mul, h2]
  have hint_on : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 + α))) (Ioi a) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ha
  have htend : Tendsto (fun x : ℝ ↦ -(1 / α) * x ^ (-α)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := -(1 / α))).mul (tendsto_rpow_neg_atTop hα₀)
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_on htend
  rw [radialPowerMeasure_def, withDensity_apply _ measurableSet_Ioi,
    setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ Set.indicator_of_mem (ha.trans hr) _,
    ← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ Real.rpow_nonneg (ha.trans hr).le _),
    hint]
  congr 1; ring

private lemma sigmaFinite_radialPowerMeasure {α : ℝ} (hα₀ : 0 < α) :
    SigmaFinite (radialPowerMeasure α) := by
  let S : ℕ → Set ℝ := fun n ↦ Iic (0 : ℝ) ∪ Ioi (((n : ℝ) + 1)⁻¹)
  refine ⟨⟨S, fun _ ↦ Set.mem_univ _, fun n ↦ (measure_union_le _ _).trans_lt ?_, ?_⟩⟩
  · rw [radialPowerMeasure_Iic_zero, zero_add, radialPowerMeasure_Ioi hα₀ (by positivity)]
    exact ENNReal.ofReal_lt_top
  · ext r; simp only [mem_iUnion, mem_univ, iff_true, S, mem_union, mem_Iic, mem_Ioi]
    rcases le_or_gt r 0 with hr | hr
    · exact ⟨0, Or.inl hr⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      exact ⟨n, Or.inr (by simpa [one_div] using hn)⟩

private lemma norm_smul_sphere {d : ℕ} (z : UnitSphere d) (r : ℝ) :
    ‖r • (z : Euc d)‖ = |r| := by
  rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2, mul_one]

private lemma radialPowerMeasure_abs_ge {α a : ℝ} (hα₀ : 0 < α) (ha : 0 < a) :
    radialPowerMeasure α {r : ℝ | a ≤ |r|} = ENNReal.ofReal (a ^ (-α) / α) := by
  have h2 : {r : ℝ | a ≤ |r|} = ({r : ℝ | a ≤ |r|} ∩ Iic 0) ∪ Ici a := by
    ext r; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_Iic, mem_Ici]
    rcases le_or_gt r 0 with hr | hr
    · rw [abs_of_nonpos hr]
      exact ⟨fun h ↦ Or.inl ⟨h, hr⟩, fun h ↦ h.elim And.left fun h2 ↦ by linarith [ha, hr, h2]⟩
    · rw [abs_of_pos hr]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h1 ↦ by linarith [hr, h1.2]) id⟩
  have hnull : radialPowerMeasure α ({r : ℝ | a ≤ |r|} ∩ Iic 0) = 0 :=
    le_antisymm ((measure_mono inter_subset_right).trans_eq (radialPowerMeasure_Iic_zero α)) bot_le
  have hIci : radialPowerMeasure α (Ici a) = radialPowerMeasure α (Ioi a) := by
    rw [← Ioi_union_left,
      measure_union (disjoint_left.mpr fun _ hx1 hx2 ↦ ne_of_gt (mem_Ioi.mp hx1)
        (mem_singleton_iff.mp hx2)) isClosed_singleton.measurableSet,
      radialPowerMeasure_singleton, add_zero]
  rw [h2, measure_union (Disjoint.mono_left inter_subset_right
      (disjoint_left.mpr fun r hr1 hr2 ↦ by linarith [mem_Iic.mp hr1, mem_Ici.mp hr2]))
      measurableSet_Ici, hnull, zero_add, hIci, radialPowerMeasure_Ioi hα₀ ha]

/-- For $\alpha \in (0, 2)$ and any finite spherical measure $\mu$ on $\mathcal{S}$,
`polarStableLevyMeasure α μ` is a valid Lévy measure on $\mathbb{R}^d$. -/
theorem isLevyMeasure_polarStableLevyMeasure {d : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure μ] :
    IsLevyMeasure (polarStableLevyMeasure α μ) := by
  have : SigmaFinite (radialPowerMeasure α) := sigmaFinite_radialPowerMeasure hα₀
  rw [isLevyMeasure_iff]
  refine ⟨?_, ?_⟩
  · rw [polarStableLevyMeasure_def]
    change (μ.prod (radialPowerMeasure α)).map (polarMap d) {(0 : Euc d)} = 0
    rw [Measure.map_apply (measurable_polarMap d) isClosed_singleton.measurableSet]
    have hpre : polarMap d ⁻¹' {(0 : Euc d)} = univ ×ˢ {(0 : ℝ)} := by
      ext ⟨z, r⟩
      have hz0 : (z : Euc d) ≠ 0 := fun hz ↦ by
        have := mem_sphere_zero_iff_norm.mp z.2; simp [hz] at this
      simp [polarMap, smul_eq_zero, hz0]
    rw [hpre, Measure.prod_prod, radialPowerMeasure_singleton, mul_zero]
  · rw [polarStableLevyMeasure_def]
    have hmeas_int' :
        Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (min (‖x‖ ^ 2) 1)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((continuous_norm.pow 2).min continuous_const).measurable
    have hpm_meas :
        Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
          p.2 • (p.1 : EuclideanSpace ℝ (Fin d))) := measurable_polarMap d
    rw [lintegral_map hmeas_int' hpm_meas,
      lintegral_prod
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
          ENNReal.ofReal (min (‖p.2 • (p.1 : EuclideanSpace ℝ (Fin d))‖ ^ 2) 1))
        (hmeas_int'.comp hpm_meas).aemeasurable]
    simp_rw [show ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∫⁻ r : ℝ, ENNReal.ofReal (min (‖r • (z : EuclideanSpace ℝ (Fin d))‖ ^ 2) 1)
            ∂(radialPowerMeasure α) =
          ∫⁻ r : ℝ, ENNReal.ofReal (min (r ^ 2) 1) ∂(radialPowerMeasure α) from fun z ↦
      lintegral_congr fun r ↦ by
        rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2, mul_one, sq_abs],
      lintegral_const]
    refine ENNReal.mul_lt_top ?_ (measure_lt_top μ Set.univ)
    have huniv : (Set.univ : Set ℝ) = Iic 0 ∪ (Ioc 0 1 ∪ Ioi 1) := by
      ext r; simp only [mem_univ, mem_union, mem_Iic, mem_Ioc, mem_Ioi, true_iff]
      rcases le_or_gt r 0 with hr0 | hr0
      · exact Or.inl hr0
      · rcases le_or_gt r 1 with hr1 | hr1
        · exact Or.inr (Or.inl ⟨hr0, hr1⟩)
        · exact Or.inr (Or.inr hr1)
    rw [← setLIntegral_univ, huniv,
      lintegral_union (measurableSet_Ioc.union measurableSet_Ioi)
        (disjoint_left.mpr fun r hr1 hr2 ↦ by
          rcases hr2 with hr2 | hr2
          · linarith [mem_Iic.mp hr1, hr2.1]
          · linarith [mem_Iic.mp hr1, mem_Ioi.mp hr2]),
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    refine ENNReal.add_lt_top.mpr ⟨
      (setLIntegral_measure_zero _ _ (radialPowerMeasure_Iic_zero α)).trans_lt ENNReal.zero_lt_top,
      ENNReal.add_lt_top.mpr ⟨?_, ?_⟩⟩
    · rw [radialPowerMeasure_def, setLIntegral_withDensity_eq_setLIntegral_mul _
        (measurable_radialPowerDensity α) (by fun_prop) measurableSet_Ioc]
      have hcongr : ∫⁻ r in Ioc (0 : ℝ) 1,
          ((Ioi (0 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (r ^ (-(1 + α)))) *
            fun r ↦ ENNReal.ofReal (min (r ^ 2) 1)) r ∂volume =
          ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ (1 - α)) ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        have hr0 : 0 < r := hr.1
        have hr1 : r ≤ 1 := hr.2
        simp only [Pi.mul_apply, Set.indicator_of_mem (mem_Ioi.mpr hr0),
          min_eq_left (pow_le_one₀ hr0.le hr1)]
        rw [mul_comm, ← ENNReal.ofReal_mul (sq_nonneg r), ← Real.rpow_natCast r 2,
          ← Real.rpow_add hr.1]
        congr 2; push_cast; ring
      have hint : IntegrableOn (fun r : ℝ ↦ r ^ (1 - α)) (Ioc 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < 1 - α))
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ Real.rpow_nonneg hr.1.le _)]
      exact ENNReal.ofReal_lt_top
    · calc ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (min (r ^ 2) 1) ∂(radialPowerMeasure α)
        _ ≤ ∫⁻ _ in Ioi (1 : ℝ), (1 : ℝ≥0∞) ∂(radialPowerMeasure α) :=
            setLIntegral_mono' measurableSet_Ioi fun _ _ ↦
              ENNReal.ofReal_le_one.mpr (min_le_right _ _)
        _ = radialPowerMeasure α (Ioi 1) := by simp
        _ = ENNReal.ofReal ((1 : ℝ) ^ (-α) / α) := radialPowerMeasure_Ioi hα₀ zero_lt_one
        _ < ⊤ := ENNReal.ofReal_lt_top

/-- Exterior closed-ball mass
$\nu_{\alpha, \mu}(\{y : \|y\| \ge 1\}) = \mu(\mathcal{S}) / \alpha$. -/
theorem polarStableLevyMeasure_real_compl_closedBall_one {d : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    (polarStableLevyMeasure α μ).real {y | 1 ≤ ‖y‖} = μ.real Set.univ / α := by
  have : SigmaFinite (radialPowerMeasure α) := sigmaFinite_radialPowerMeasure hα₀
  rw [measureReal_def, polarStableLevyMeasure_def]
  change ((μ.prod (radialPowerMeasure α)).map (polarMap d) {y : Euc d | 1 ≤ ‖y‖}).toReal =
    μ.real Set.univ / α
  rw [Measure.map_apply (measurable_polarMap d)
      (measurableSet_le measurable_const continuous_norm.measurable),
    show polarMap d ⁻¹' {y : Euc d | 1 ≤ ‖y‖} = univ ×ˢ {r : ℝ | 1 ≤ |r|} by
      ext ⟨z, r⟩; simp [polarMap, norm_smul_sphere],
    Measure.prod_prod, radialPowerMeasure_abs_ge hα₀ zero_lt_one, Real.one_rpow,
    ENNReal.toReal_mul, ← measureReal_def, ENNReal.toReal_ofReal (by positivity), one_div,
    div_eq_mul_inv]

/-- Exterior open-ball mass
$\nu_{\alpha, \mu}(\{y : \|y\| > 1\}) = \mu(\mathcal{S}) / \alpha$. -/
theorem polarStableLevyMeasure_real_compl_ball_one {d : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    (polarStableLevyMeasure α μ).real {y | 1 < ‖y‖} = μ.real Set.univ / α := by
  have : SigmaFinite (radialPowerMeasure α) := sigmaFinite_radialPowerMeasure hα₀
  have h2 : {r : ℝ | 1 < |r|} = ({r : ℝ | 1 < |r|} ∩ Iic 0) ∪ Ioi 1 := by
    ext r; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_Iic, mem_Ioi]
    rcases le_or_gt r 0 with hr | hr
    · rw [abs_of_nonpos hr]
      exact ⟨fun h ↦ Or.inl ⟨h, hr⟩, fun h ↦ h.elim And.left fun h2 ↦ by linarith [hr, h2]⟩
    · rw [abs_of_pos hr]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h1 ↦ by linarith [hr, h1.2]) id⟩
  rw [measureReal_def, polarStableLevyMeasure_def]
  change ((μ.prod (radialPowerMeasure α)).map (polarMap d) {y : Euc d | 1 < ‖y‖}).toReal =
    μ.real Set.univ / α
  rw [Measure.map_apply (measurable_polarMap d)
      (measurableSet_lt measurable_const continuous_norm.measurable),
    show polarMap d ⁻¹' {y : Euc d | 1 < ‖y‖} = univ ×ˢ {r : ℝ | 1 < |r|} by
      ext ⟨z, r⟩; simp [polarMap, norm_smul_sphere],
    Measure.prod_prod, h2,
    measure_union (Disjoint.mono_left inter_subset_right
      (disjoint_left.mpr fun r hr1 hr2 ↦ by linarith [mem_Iic.mp hr1, mem_Ioi.mp hr2]))
      measurableSet_Ioi,
    le_antisymm ((measure_mono inter_subset_right).trans_eq (radialPowerMeasure_Iic_zero α)) bot_le,
    zero_add, radialPowerMeasure_Ioi hα₀ zero_lt_one, Real.one_rpow,
    ENNReal.toReal_mul, ← measureReal_def, ENNReal.toReal_ofReal (by positivity), one_div,
    div_eq_mul_inv]

/-- When the spherical spectral measure $\mu$ is antipodally symmetric
($\mu(-\mathrm{d}z) = \mu(\mathrm{d}z)$), integration against $\nu_{\alpha, \mu}$ reduces to
half the spherical average of bilateral one-dimensional power-law integrals along rays
$\mathbb{R} z$. -/
theorem integral_polarStableLevyMeasure_of_symm {d : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure μ]
    (hμ_sym : μ.map (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ -z) = μ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g (polarStableLevyMeasure α μ)) :
    ∫ y, g y ∂(polarStableLevyMeasure α μ) =
      (1 / 2 : ℝ) * ∫ z,
        (∫ w : ℝ, g (w • (z : EuclideanSpace ℝ (Fin d))) * |w| ^ (-(1 + α))) ∂μ := by
  have : SigmaFinite (radialPowerMeasure α) := sigmaFinite_radialPowerMeasure hα₀
  have hg_prod : Integrable (fun p : UnitSphere d × ℝ ↦ g (p.2 • (p.1 : Euc d)))
      (μ.prod (radialPowerMeasure α)) :=
    (integrable_map_measure hg.aestronglyMeasurable (measurable_polarMap d).aemeasurable).mp hg
  have hmap_int : ∫ y, g y ∂(polarStableLevyMeasure α μ) =
      ∫ z, (∫ r, g (r • (z : Euc d)) ∂(radialPowerMeasure α)) ∂μ := by
    rw [polarStableLevyMeasure_def]
    change ∫ y : Euc d, g y ∂((μ.prod (radialPowerMeasure α)).map (polarMap d)) = _
    rw [integral_map (measurable_polarMap d).aemeasurable hg.aestronglyMeasurable]
    change ∫ p : UnitSphere d × ℝ, g (p.2 • (p.1 : Euc d)) ∂(μ.prod (radialPowerMeasure α)) = _
    rw [integral_prod _ hg_prod]
  let wPos : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun r ↦ r ^ (-(1 + α)))
  have hwPos_eq : ∀ r : ℝ,
      ((Ioi (0 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (r ^ (-(1 + α)))) r).toReal = wPos r :=
    fun r ↦ by
      by_cases hr : 0 < r
      · simp [wPos, hr, Real.rpow_nonneg hr.le]
      · simp [wPos, hr]
  have hr_int_eq : ∀ z : UnitSphere d,
      ∫ r, g (r • (z : Euc d)) ∂(radialPowerMeasure α) =
        ∫ r : ℝ, wPos r * g (r • (z : Euc d)) := fun z ↦ by
    rw [radialPowerMeasure_def,
      integral_withDensity_eq_integral_toReal_smul (measurable_radialPowerDensity α)
        (ae_of_all _ fun r ↦ by by_cases hr : 0 < r <;> simp [Set.indicator, hr])]
    exact integral_congr_ae (ae_of_all _ fun r ↦ by dsimp only; rw [hwPos_eq r, smul_eq_mul])
  have hae_int_r : ∀ᵐ z : UnitSphere d ∂μ,
      Integrable (fun r : ℝ ↦ wPos r * g (r • (z : Euc d))) volume := by
    filter_upwards [hg_prod.prod_right_ae] with z hz
    rw [radialPowerMeasure_def, integrable_withDensity_iff (measurable_radialPowerDensity α)
      (ae_of_all _ fun r ↦ by by_cases hr : 0 < r <;> simp [Set.indicator, hr])] at hz
    exact hz.congr (ae_of_all _ fun r ↦ by dsimp only; rw [hwPos_eq r, mul_comm])
  have hμ_int_pos : Integrable
      (fun z : UnitSphere d ↦ ∫ r : ℝ, wPos r * g (r • (z : Euc d))) μ := by
    simpa only [hr_int_eq] using hg_prod.integral_prod_left
  have hmp_real : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hneg_fn : ∀ z : UnitSphere d,
      (fun r : ℝ ↦ wPos r * g (r • ((-z : UnitSphere d) : Euc d))) =
        (fun w : ℝ ↦ ((Iio (0 : ℝ)).indicator (fun w ↦ |w| ^ (-(1 + α))) w) *
          g (w • (z : Euc d))) ∘ Neg.neg := by
    intro z; ext r; simp only [Function.comp_apply, wPos]
    have hneg_coe : ((-z : UnitSphere d) : Euc d) = -(z : Euc d) := rfl
    rw [hneg_coe, smul_neg, ← neg_smul]
    by_cases hr : 0 < r
    · rw [Set.indicator_of_mem (mem_Ioi.mpr hr),
        Set.indicator_of_mem (mem_Iio.mpr (neg_lt_zero.mpr hr)), abs_neg, abs_of_pos hr]
    · rw [Set.indicator_of_notMem (mt mem_Ioi.mp hr),
        Set.indicator_of_notMem (mt mem_Iio.mp (by linarith))]
  have hneg_sph : ∀ z : UnitSphere d,
      ∫ r : ℝ, wPos r * g (r • ((-z : UnitSphere d) : Euc d)) =
        ∫ r : ℝ, ((Iio (0 : ℝ)).indicator (fun w ↦ |w| ^ (-(1 + α))) r) *
          g (r • (z : Euc d)) := fun z ↦ by
    rw [hneg_fn z, ← hmp_real.integral_comp' (f := MeasurableEquiv.neg ℝ)]
    simp only [Function.comp_apply, MeasurableEquiv.neg_apply, neg_neg]
  have hmp_sph : MeasurePreserving (Neg.neg : UnitSphere d → UnitSphere d) μ μ :=
    ⟨measurable_neg, hμ_sym⟩
  have hsym_int : ∫ z, (∫ r : ℝ, wPos r * g (r • (z : Euc d))) ∂μ =
      ∫ z, (∫ w : ℝ, ((Iio (0 : ℝ)).indicator (fun w ↦ |w| ^ (-(1 + α))) w) *
        g (w • (z : Euc d))) ∂μ := by
    rw [← hmp_sph.integral_comp' (f := MeasurableEquiv.neg (UnitSphere d))]
    exact integral_congr_ae (ae_of_all _ hneg_sph)
  have hμ_int_neg : Integrable
      (fun z : UnitSphere d ↦ ∫ w : ℝ,
        ((Iio (0 : ℝ)).indicator (fun w ↦ |w| ^ (-(1 + α))) w) * g (w • (z : Euc d))) μ :=
    ((hmp_sph.integrable_comp_emb (MeasurableEquiv.neg (UnitSphere d)).measurableEmbedding).mpr
      hμ_int_pos).congr (ae_of_all _ hneg_sph)
  have hae_int_neg : ∀ᵐ z : UnitSphere d ∂μ, Integrable
      (fun w : ℝ ↦ ((Iio (0 : ℝ)).indicator (fun w ↦ |w| ^ (-(1 + α))) w) *
        g (w • (z : Euc d))) volume := by
    filter_upwards [hmp_sph.quasiMeasurePreserving.ae hae_int_r] with z hz
    have hcomp := (hmp_real.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hz
    rw [hneg_fn z] at hcomp
    have hinv : (fun w : ℝ ↦ ((Iio (0 : ℝ)).indicator (fun w ↦ |w| ^ (-(1 + α))) w) *
        g (w • (z : Euc d))) =
        (((fun w : ℝ ↦ ((Iio (0 : ℝ)).indicator (fun w ↦ |w| ^ (-(1 + α))) w) *
          g (w • (z : Euc d))) ∘ Neg.neg) ∘ Neg.neg) := funext fun w ↦ by simp
    rwa [hinv]
  have hsum_z : ∀ᵐ z : UnitSphere d ∂μ,
      (∫ r : ℝ, wPos r * g (r • (z : Euc d))) +
        (∫ w : ℝ, ((Iio (0 : ℝ)).indicator (fun w ↦ |w| ^ (-(1 + α))) w) *
          g (w • (z : Euc d))) =
      ∫ w : ℝ, g (w • (z : Euc d)) * |w| ^ (-(1 + α)) := by
    filter_upwards [hae_int_r, hae_int_neg] with z hpos hneg
    rw [← integral_add hpos hneg]
    refine integral_congr_ae ?_
    have hne0 : ∀ᵐ w ∂volume, w ≠ (0 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne0] with w hw
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · simp [wPos, Set.indicator_of_notMem (mt mem_Ioi.mp (not_lt.mpr hlt.le)),
        Set.indicator_of_mem (mem_Iio.mpr hlt), mul_comm]
    · simp [wPos, Set.indicator_of_mem (mem_Ioi.mpr hgt),
        Set.indicator_of_notMem (mt mem_Iio.mp (not_lt.mpr hgt.le)), abs_of_pos hgt, mul_comm]
  have htwice : (2 : ℝ) * ∫ y, g y ∂(polarStableLevyMeasure α μ) =
      ∫ z, (∫ w : ℝ, g (w • (z : Euc d)) * |w| ^ (-(1 + α))) ∂μ := by
    rw [two_mul, hmap_int]; simp_rw [hr_int_eq]; conv_lhs => arg 2; rw [hsym_int]
    rw [← integral_add hμ_int_pos hμ_int_neg]; exact integral_congr_ae hsum_z
  linarith

private def normalizeToSphere {d : ℕ} (z₀ : UnitSphere d) (y : Euc d) : UnitSphere d :=
  if hy : y = 0 then z₀
  else ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩

private lemma normalizeToSphere_of_ne_zero {d : ℕ} (z₀ : UnitSphere d) {y : Euc d} (hy : y ≠ 0) :
    (normalizeToSphere z₀ y : Euc d) = ‖y‖⁻¹ • y := by simp [normalizeToSphere, hy]

private lemma measurable_normalizeToSphere {d : ℕ} (z₀ : UnitSphere d) :
    Measurable (normalizeToSphere z₀) := by
  have hcont : ContinuousOn (fun y : Euc d ↦ ‖y‖⁻¹ • y) {(0 : Euc d)}ᶜ :=
    (continuous_norm.continuousOn.inv₀ fun _ hy ↦ norm_ne_zero_iff.mpr hy).smul continuousOn_id
  refine measurable_of_restrict_of_restrict_compl (s := {(0 : Euc d)})
    isClosed_singleton.measurableSet ?_ ?_
  · rw [Set.domRestrict_eq]
    change Measurable (fun x : ({(0 : Euc d)} : Set (Euc d)) ↦ normalizeToSphere z₀ x)
    have hconst : (fun x : ({(0 : Euc d)} : Set (Euc d)) ↦ normalizeToSphere z₀ x) =
        fun _ ↦ z₀ := by ext x; simp [normalizeToSphere, mem_singleton_iff.mp x.2]
    rw [hconst]; exact measurable_const
  · rw [Set.domRestrict_eq]
    have hsub : Continuous (fun x : ({(0 : Euc d)}ᶜ : Set (Euc d)) ↦
        (⟨‖(x : Euc d)‖⁻¹ • (x : Euc d), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]⟩ : UnitSphere d)) :=
      Continuous.subtype_mk hcont.domRestrict _
    have heq : (normalizeToSphere z₀ ∘ Subtype.val :
        ({(0 : Euc d)}ᶜ : Set (Euc d)) → UnitSphere d) =
        (fun x : ({(0 : Euc d)}ᶜ : Set (Euc d)) ↦
          (⟨‖(x : Euc d)‖⁻¹ • (x : Euc d), by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]⟩ : UnitSphere d)) :=
      funext fun x ↦ by ext; simp [normalizeToSphere_of_ne_zero z₀ x.2]
    rw [heq]; exact hsub.measurable

private def polarSector {d : ℕ} (z₀ : UnitSphere d) (B : Set (UnitSphere d)) (a : ℝ) :
    Set (Euc d) :=
  {y : Euc d | a ≤ ‖y‖ ∧ normalizeToSphere z₀ y ∈ B}

private lemma measurableSet_polarSector {d : ℕ} (z₀ : UnitSphere d) {B : Set (UnitSphere d)}
    (hB : MeasurableSet B) (a : ℝ) : MeasurableSet (polarSector z₀ B a) :=
  (measurableSet_le measurable_const continuous_norm.measurable).inter
    ((measurable_normalizeToSphere z₀) hB)

private lemma polarStableLevyMeasure_polarSector {d : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (μ : Measure (UnitSphere d)) (z₀ : UnitSphere d) {B : Set (UnitSphere d)}
    (hB : MeasurableSet B) {a : ℝ} (ha : 0 < a) :
    polarStableLevyMeasure α μ (polarSector z₀ B a) = ENNReal.ofReal (a ^ (-α) / α) * μ B := by
  have : SigmaFinite (radialPowerMeasure α) := sigmaFinite_radialPowerMeasure hα₀
  have hpre_pol : polarMap d ⁻¹' (polarSector z₀ B a) =
      ((polarMap d ⁻¹' (polarSector z₀ B a)) ∩ (univ ×ˢ Iic 0)) ∪ (B ×ˢ Ici a) := by
    ext ⟨z, r⟩
    simp only [mem_preimage, polarSector, mem_ofPred_eq, mem_union, mem_inter_iff,
      mem_prod, mem_univ, true_and, mem_Iic, mem_Ici, polarMap, norm_smul_sphere]
    rcases le_or_gt r 0 with hr | hr
    · rw [abs_of_nonpos hr]
      exact ⟨fun h ↦ Or.inl ⟨h, hr⟩, fun h ↦ h.elim And.left fun h2 ↦ by linarith [h2.2]⟩
    · rw [abs_of_pos hr]
      have hne : r • (z : Euc d) ≠ 0 := fun h ↦ by
        have := norm_smul_sphere z r; rw [h, norm_zero, abs_of_pos hr] at this; linarith
      have hdir : normalizeToSphere z₀ (r • (z : Euc d)) = z := by
        ext; rw [normalizeToSphere_of_ne_zero z₀ hne, norm_smul_sphere, abs_of_pos hr,
          smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      rw [hdir]
      exact ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩,
        fun h ↦ h.elim (fun h1 ↦ by linarith [h1.2]) fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
  have hnull_pol : (μ.prod (radialPowerMeasure α))
      ((polarMap d ⁻¹' (polarSector z₀ B a)) ∩ (univ ×ˢ Iic 0)) = 0 :=
    le_antisymm ((measure_mono inter_subset_right).trans_eq
      (by rw [Measure.prod_prod, radialPowerMeasure_Iic_zero, mul_zero])) bot_le
  have hIci_pol : radialPowerMeasure α (Ici a) = radialPowerMeasure α (Ioi a) := by
    rw [← Ioi_union_left,
      measure_union (disjoint_left.mpr fun _ hx1 hx2 ↦ ne_of_gt (mem_Ioi.mp hx1)
        (mem_singleton_iff.mp hx2)) isClosed_singleton.measurableSet,
      radialPowerMeasure_singleton, add_zero]
  rw [polarStableLevyMeasure_def]
  change ((μ.prod (radialPowerMeasure α)).map (polarMap d)) (polarSector z₀ B a) = _
  rw [Measure.map_apply (measurable_polarMap d) (measurableSet_polarSector z₀ hB a),
    hpre_pol,
    measure_union (Disjoint.mono_left inter_subset_right
      (disjoint_left.mpr fun p hp1 hp2 ↦
        by linarith [mem_Iic.mp (mem_prod.mp hp1).2, mem_Ici.mp hp2.2]))
      (hB.prod measurableSet_Ici),
    hnull_pol, zero_add, Measure.prod_prod, hIci_pol, radialPowerMeasure_Ioi hα₀ ha,
    mul_comm]

/-- For $\alpha > 0$, the polar stable Lévy measure map $\mu \mapsto \nu_{\alpha, \mu}$ is
injective on Borel measures on the unit sphere $\mathcal{S}$. -/
theorem polarStableLevyMeasure_injective {d : ℕ} {α : ℝ} (hα₀ : 0 < α) :
    Function.Injective (polarStableLevyMeasure (d := d) α) := by
  intro μ₁ μ₂ h
  by_cases hne : Nonempty (UnitSphere d)
  · obtain ⟨z₀⟩ := hne
    refine Measure.ext fun B hB ↦ ?_
    have hsec : ENNReal.ofReal ((1 : ℝ) ^ (-α) / α) * μ₁ B =
        ENNReal.ofReal ((1 : ℝ) ^ (-α) / α) * μ₂ B :=
      (polarStableLevyMeasure_polarSector hα₀ μ₁ z₀ hB zero_lt_one).symm.trans
        ((congrArg (· (polarSector z₀ B 1)) h).trans
          (polarStableLevyMeasure_polarSector hα₀ μ₂ z₀ hB zero_lt_one))
    have hmul := congrArg (ENNReal.ofReal α * ·) hsec
    rwa [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hα₀.le, Real.one_rpow,
      mul_one_div_cancel hα₀.ne', ENNReal.ofReal_one, one_mul, one_mul] at hmul
  · have : IsEmpty (UnitSphere d) := not_nonempty_iff.mp hne
    exact Measure.ext fun B _ ↦ by rw [Set.eq_empty_of_isEmpty B, measure_empty, measure_empty]

end PolarMeasure

/-! ### Symmetric $\alpha$-stable Lévy processes and Sato's polar spectral theorem -/

section SatoPolarSpectral

variable {d : ℕ}

/-- A $d$-dimensional **symmetric $\alpha$-stable Lévy process** ($\alpha \in (0, 2)$): a
non-degenerate càdlàg Lévy process on $\mathbb{R}^d$ that is reflection-symmetric in law and
strictly $\alpha$-self-similar. -/
structure IsSymAlphaStableProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ) : Prop where
  alpha_pos : 0 < α
  alpha_lt_two : α < 2
  isLevyProcess : IsLevyProcess P X
  symm : ∀ t : ℝ, 0 ≤ t → P.map (fun ω ↦ -X t ω) = P.map (X t)
  selfSimilar : ∀ {c t : ℝ}, 0 < c → 0 ≤ t →
    P.map (X (c * t)) = P.map (fun ω ↦ (c ^ α⁻¹) • X t ω)
  nondegenerate : P.map (X 1) ≠ Measure.dirac 0

/-- Unfolding characterization of `ProbabilityTheory.IsSymAlphaStableProcess`. -/
@[simp, grind =]
theorem isSymAlphaStableProcess_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    IsSymAlphaStableProcess P X α ↔
      0 < α ∧ α < 2 ∧ IsLevyProcess P X ∧
        (∀ t : ℝ, 0 ≤ t → P.map (fun ω ↦ -X t ω) = P.map (X t)) ∧
        (∀ {c t : ℝ}, 0 < c → 0 ≤ t →
          P.map (X (c * t)) = P.map (fun ω ↦ (c ^ α⁻¹) • X t ω)) ∧
        P.map (X 1) ≠ Measure.dirac 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

private lemma borel_subtype_eq_generateFrom_sector (z₀ : UnitSphere d) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    (inferInstance : MeasurableSpace {y : Euc d // a₀ ≤ ‖y‖}) =
      MeasurableSpace.generateFrom {U : Set {y : Euc d // a₀ ≤ ‖y‖} |
        ∃ (B : Set (UnitSphere d)) (a : ℝ),
          MeasurableSet B ∧ a₀ ≤ a ∧ U = Subtype.val ⁻¹' (polarSector z₀ B a)} := by
  let E := {y : Euc d // a₀ ≤ ‖y‖}
  let R := {r : ℝ // a₀ ≤ r}
  let C_E : Set (Set E) := {U : Set E |
    ∃ (B : Set (UnitSphere d)) (a : ℝ),
      MeasurableSet B ∧ a₀ ≤ a ∧ U = Subtype.val ⁻¹' (polarSector z₀ B a)}
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun U ⟨B, _, hB, _, hU⟩ ↦
    hU ▸ (measurableSet_polarSector z₀ hB _).preimage measurable_subtype_coe)
  let Φ : UnitSphere d × R → E := fun p ↦ ⟨p.2.1 • (p.1 : Euc d), by
    rw [norm_smul_sphere, abs_of_pos (ha₀.trans_le p.2.2)]; exact p.2.2⟩
  let Ψ : E → UnitSphere d × R := fun y ↦ ⟨normalizeToSphere z₀ y.1, ⟨‖y.1‖, y.2⟩⟩
  have hΨΦ : ∀ p : UnitSphere d × R, Ψ (Φ p) = p := fun ⟨z, r⟩ ↦ by
    have hr : 0 < r.1 := ha₀.trans_le r.2
    have hne : r.1 • (z : Euc d) ≠ 0 := fun h ↦ by
      have := norm_smul_sphere z r.1; rw [h, norm_zero, abs_of_pos hr] at this; linarith
    ext
    · dsimp only [Φ, Ψ]
      rw [normalizeToSphere_of_ne_zero z₀ hne, norm_smul_sphere, abs_of_pos hr, smul_smul,
        inv_mul_cancel₀ hr.ne', one_smul]
    · dsimp only [Φ, Ψ]; rw [norm_smul_sphere, abs_of_pos hr]
  have hΨ_cont : Continuous Ψ := by
    have hne : ∀ y : E, (y : Euc d) ≠ 0 := fun y hy ↦ by
      have := y.2; simp [hy] at this; linarith
    have h1 : Continuous (fun y : E ↦
        (⟨‖(y : Euc d)‖⁻¹ • (y : Euc d), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne y))]⟩ : UnitSphere d)) :=
      Continuous.subtype_mk
        (((continuous_norm.comp continuous_subtype_val).inv₀
          fun y ↦ norm_ne_zero_iff.mpr (hne y)).smul continuous_subtype_val) _
    have hnorm : Continuous (fun y : E ↦ normalizeToSphere z₀ y.1) :=
      h1.congr fun y ↦ by ext; simp [normalizeToSphere_of_ne_zero z₀ (hne y)]
    exact hnorm.prodMk ((continuous_norm.comp continuous_subtype_val).subtype_mk _)
  let e : UnitSphere d × R ≃ₜ E :=
    { toFun := Φ, invFun := Ψ, left_inv := hΨΦ
      right_inv := fun y ↦ by
        have hne : (y : Euc d) ≠ 0 := fun hy ↦ by have := y.2; simp [hy] at this; linarith
        ext; dsimp only [Φ, Ψ]
        rw [normalizeToSphere_of_ne_zero z₀ hne, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]
      continuous_toFun := ((continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _
      continuous_invFun := hΨ_cont }
  let C_prod : Set (Set (UnitSphere d × R)) :=
    {W : Set (UnitSphere d × R) |
      ∃ (B : Set (UnitSphere d)) (a : ℝ),
        MeasurableSet B ∧ a₀ ≤ a ∧ W = B ×ˢ {r : R | a ≤ r.1}}
  have hC_map : (fun U ↦ e ⁻¹' U) '' C_E = C_prod := by
    have hpre_sec : ∀ (B : Set (UnitSphere d)) (a : ℝ),
        e ⁻¹' (Subtype.val ⁻¹' polarSector z₀ B a) = B ×ˢ {r : R | a ≤ r.1} := fun B a ↦ by
      ext ⟨z, r⟩
      have hdir : normalizeToSphere z₀ (r.1 • (z : Euc d)) = z := congrArg Prod.fst (hΨΦ ⟨z, r⟩)
      simp only [mem_preimage, polarSector, mem_ofPred_eq, mem_prod, e,
        Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, Φ, norm_smul_sphere,
        abs_of_pos (ha₀.trans_le r.2), hdir]
      exact and_comm
    ext W; simp only [mem_image, C_prod, C_E, mem_ofPred_eq]
    exact ⟨by rintro ⟨U, ⟨B, a, hB, ha, rfl⟩, rfl⟩; exact ⟨B, a, hB, ha, hpre_sec B a⟩,
      by rintro ⟨B, a, hB, ha, rfl⟩; exact ⟨_, ⟨B, a, hB, ha, rfl⟩, hpre_sec B a⟩⟩
  have hR_gen : (inferInstance : MeasurableSpace R) =
      MeasurableSpace.generateFrom {I : Set R | ∃ a : ℝ, a₀ ≤ a ∧ I = {r : R | a ≤ r.1}} := by
    rw [Subtype.instMeasurableSpace, Real.measurableSpace, borel_eq_generateFrom_Ici,
      MeasurableSpace.comap_generateFrom]
    refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      rw [show (Subtype.val : R → ℝ) ⁻¹' Ici a = {x : R | max a₀ a ≤ x.1} by
        ext x; simp only [mem_preimage, mem_Ici, max_le_iff]
        exact ⟨fun h ↦ ⟨x.2, h⟩, fun h ↦ h.2⟩]
      exact MeasurableSpace.measurableSet_generateFrom ⟨max a₀ a, le_max_left _ _, rfl⟩
    · rintro _ ⟨a, _, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨Ici a, ⟨a, rfl⟩, rfl⟩
  have hprod_gen : (inferInstance : MeasurableSpace (UnitSphere d × R)) ≤
      MeasurableSpace.generateFrom C_prod := by
    rw [← generateFrom_prod]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨B, hB, I, hI, rfl⟩
    change MeasurableSet B at hB; change @MeasurableSet R inferInstance I at hI; rw [hR_gen] at hI
    have hI_gen : MeasurableSet[MeasurableSpace.generateFrom C_prod] (univ ×ˢ I) := by
      induction hI with
      | basic J hJ =>
        obtain ⟨a, ha, rfl⟩ := hJ
        refine MeasurableSpace.measurableSet_generateFrom ?_
        exact ⟨univ, a, MeasurableSet.univ, ha, rfl⟩
      | empty => simp
      | compl J _ ih =>
        rw [show univ ×ˢ Jᶜ = (univ ×ˢ J)ᶜ by ext p; simp]; exact ih.compl
      | iUnion f _ ih =>
        rw [show univ ×ˢ (⋃ n, f n) = ⋃ n, (univ ×ˢ f n) by ext p; simp]
        exact MeasurableSet.iUnion ih
    have hB_gen : MeasurableSet[MeasurableSpace.generateFrom C_prod] (B ×ˢ univ) := by
      have h1 : MeasurableSet[MeasurableSpace.generateFrom C_prod] (B ×ˢ {r : R | a₀ ≤ r.1}) :=
        MeasurableSpace.measurableSet_generateFrom ⟨B, a₀, hB, le_rfl, rfl⟩
      rwa [show B ×ˢ {r : R | a₀ ≤ r.1} = B ×ˢ univ by ext ⟨z, r⟩; simp [r.2]] at h1
    dsimp only
    rw [show B ×ˢ I = (B ×ˢ univ) ∩ (univ ×ˢ I) by ext p; simp]; exact hB_gen.inter hI_gen
  intro U hU
  have hpre : MeasurableSet[MeasurableSpace.generateFrom C_prod] (e ⁻¹' U) :=
    hprod_gen (e ⁻¹' U) (e.continuous.measurable hU)
  rw [← hC_map, ← MeasurableSpace.comap_generateFrom] at hpre
  obtain ⟨V, hV, hVU⟩ := hpre
  rwa [← Set.preimage_injective.mpr e.surjective hVU]

private lemma restrict_compl_zero_map_linear {ν : Measure (Euc d)} (hν0 : ν {0} = 0)
    (L : Euc d →ₗ[ℝ] Euc d) (hL0 : (L : Euc d → Euc d) ⁻¹' {0} = {0}) :
    (ν.map (L : Euc d → Euc d)).restrict {0}ᶜ = ν.map (L : Euc d → Euc d) := by
  have h0 : (ν.map (L : Euc d → Euc d)) {0} = 0 := by
    rw [Measure.map_apply (by fun_prop) isClosed_singleton.measurableSet, hL0, hν0]
  have hadd := Measure.restrict_add_restrict_compl
    (μ := ν.map (L : Euc d → Euc d)) (s := {(0 : Euc d)}) isClosed_singleton.measurableSet
  calc (ν.map (L : Euc d → Euc d)).restrict {0}ᶜ
      = (ν.map (L : Euc d → Euc d)).restrict {0} + (ν.map (L : Euc d → Euc d)).restrict {0}ᶜ := by
          rw [Measure.restrict_eq_zero.mpr h0, zero_add]
    _ = ν.map (L : Euc d → Euc d) := hadd

/-- **Sato's polar spectral characterization**: every $d$-dimensional symmetric $\alpha$-stable
Lévy process ($\alpha \in (0, 2)$) has a unique canonical Lévy triplet $\tau$ with zero drift,
zero Gaussian covariance, and a reflection-symmetric polar power-law Lévy measure
$\nu_{\alpha, \mu}$ determined by a unique nonzero finite antipodally symmetric spectral measure
$\mu$ on the unit sphere. -/
theorem IsSymAlphaStableProcess.existsUnique_polar_spectral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℝ}
    (hX : IsSymAlphaStableProcess P X α) :
    ∃! (p : LevyTriplet d × Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)),
      IsFiniteMeasure p.2 ∧
      (∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup p.1 s) ∧
      p.1.drift = 0 ∧ p.1.cov = 0 ∧
      p.1.levyMeasure.map Neg.neg = p.1.levyMeasure ∧
      p.2.map (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ -z) = p.2 ∧
      p.1.levyMeasure = polarStableLevyMeasure α p.2 ∧
      0 < p.2.real Set.univ ∧
      p.1.levyMeasure.real {y | 1 ≤ ‖y‖} = p.2.real Set.univ / α ∧
      p.1.levyMeasure.real {y | 1 < ‖y‖} = p.2.real Set.univ / α := by
  have : IsProbabilityMeasure P := hX.isLevyProcess.isProbabilityMeasure
  obtain ⟨τ, hτ_sg, hτ_uniq⟩ := existsUnique_levyTriplet_of_isLevyProcess hX.isLevyProcess
  have hα₀ : 0 < α := hX.alpha_pos
  have hα₂ : α < 2 := hX.alpha_lt_two
  let L_neg : Euc d →ₗ[ℝ] Euc d := -LinearMap.id
  have hneg_triplet : τ.mapLinear L_neg = τ := by
    have hmap1 : (P.map (X (1 : ℝ≥0))).map L_neg = P.map (X (1 : ℝ≥0)) := by
      change (P.map (X 1)).map L_neg = P.map (X 1)
      rw [Measure.map_map (by fun_prop) (hX.isLevyProcess.measurable_eval zero_le_one)]
      exact hX.symm 1 zero_le_one
    rw [hτ_sg 1, levyKhintchineSemigroup_map_linearMap] at hmap1
    exact (ofInfinitelyDivisible_eq (isInfinitelyDivisible_levyKhintchineSemigroup τ 1)
      hmap1.symm).symm.trans
      (ofInfinitelyDivisible_eq (isInfinitelyDivisible_levyKhintchineSemigroup τ 1) rfl)
  have hdrift : τ.drift = 0 := by
    have hd := congrArg LevyTriplet.drift hneg_triplet
    rw [LevyTriplet.mapLinear_drift] at hd
    have hfn : (fun z : Euc d ↦ (1 / (1 + ‖L_neg z‖ ^ 2) - 1 / (1 + ‖z‖ ^ 2)) • L_neg z) = 0 := by
      ext z; simp [L_neg]
    rw [hfn] at hd; simp [L_neg] at hd
    have h2 : (2 : ℝ) • τ.drift = 0 := by
      rw [two_smul]
      calc τ.drift + τ.drift = (-τ.drift) + τ.drift := congrArg (· + τ.drift) hd.symm
        _ = 0 := neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hlevy_sym : τ.levyMeasure.map Neg.neg = τ.levyMeasure := by
    have hl := congrArg LevyTriplet.levyMeasure hneg_triplet
    rwa [LevyTriplet.mapLinear_levyMeasure,
      restrict_compl_zero_map_linear τ.isLevyMeasure.measure_singleton_zero L_neg
        (by ext z; simp [L_neg])] at hl
  have hscale_triplet : ∀ r : ℝ, 0 < r →
      (τ.mapLinear (r • LinearMap.id)).cov = (r ^ α) • τ.cov ∧
      τ.levyMeasure.map (fun y ↦ r • y) = ENNReal.ofReal (r ^ α) • τ.levyMeasure :=
    fun r hr ↦ by
      let c : ℝ := r ^ α
      have hc : 0 < c := Real.rpow_pos_of_pos hr α
      have hcr : c ^ α⁻¹ = r := by
        rw [← Real.rpow_mul hr.le, mul_inv_cancel₀ hα₀.ne', Real.rpow_one]
      let c_nn : ℝ≥0 := ⟨c, hc.le⟩
      let L_r : Euc d →ₗ[ℝ] Euc d := r • LinearMap.id
      have hself : P.map (fun ω ↦ r • X (1 : ℝ≥0) ω) = P.map (X c_nn) := by
        have h1 := (hX.selfSimilar hc zero_le_one).symm
        rwa [mul_one, hcr] at h1
      have hmap_r : P.map (fun ω ↦ r • X (1 : ℝ≥0) ω) = (P.map (X (1 : ℝ≥0))).map L_r := by
        change P.map (fun ω ↦ r • X 1 ω) = (P.map (X 1)).map L_r
        rw [Measure.map_map (by fun_prop) (hX.isLevyProcess.measurable_eval zero_le_one)]; rfl
      rw [hmap_r, hτ_sg 1, levyKhintchineSemigroup_map_linearMap] at hself
      have hsg_eq : levyKhintchineSemigroup τ c_nn = levyKhintchineSemigroup (τ.mapLinear L_r) 1 :=
        (hτ_sg c_nn).symm.trans hself.symm
      let τ_sc : LevyTriplet d :=
        { drift := c • τ.drift, cov := c • τ.cov, cov_posSemidef := τ.cov_posSemidef.smul hc.le,
          levyMeasure := ENNReal.ofReal c • τ.levyMeasure,
          isLevyMeasure := by
            rw [isLevyMeasure_iff]
            exact ⟨by simp [τ.isLevyMeasure.measure_singleton_zero], by
              rw [lintegral_smul_measure]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top τ.isLevyMeasure.2⟩ }
      have hexp_sc : ∀ u : Euc d,
          levyKhintchineExponent τ_sc u = (c : ℂ) * levyKhintchineExponent τ u := fun u ↦ by
        rw [levyKhintchineExponent_def, levyKhintchineExponent_def]
        simp only [τ_sc, inner_smul_left, RCLike.conj_to_real, Complex.ofReal_mul,
          integral_smul_measure, ENNReal.toReal_ofReal hc.le, Complex.real_smul,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
      have hid := isInfinitelyDivisible_levyKhintchineSemigroup (τ.mapLinear L_r) 1
      have hlog1 : levyKhintchineExponent (τ.mapLinear L_r) = hid.logCharFun :=
        hid.logCharFun_eq (continuous_levyKhintchineExponent _) (levyKhintchineExponent_zero _)
          fun u ↦ by rw [charFun_levyKhintchineSemigroup]; simp
      have hcont_sc : Continuous (levyKhintchineExponent τ_sc) := by
        have hfn_sc : levyKhintchineExponent τ_sc = fun u ↦ (c : ℂ) * levyKhintchineExponent τ u :=
          funext hexp_sc
        rw [hfn_sc]
        exact continuous_const.mul (continuous_levyKhintchineExponent τ)
      have hlog2 : levyKhintchineExponent τ_sc = hid.logCharFun :=
        hid.logCharFun_eq hcont_sc
          (by rw [hexp_sc, levyKhintchineExponent_zero, mul_zero])
          fun u ↦ by
            rw [hexp_sc, ← hsg_eq, charFun_levyKhintchineSemigroup]
            rfl
      have htrip_eq : τ.mapLinear L_r = τ_sc :=
        levyTriplet_eq_of_levyKhintchineExponent_eq (hlog1.trans hlog2.symm)
      refine ⟨congrArg LevyTriplet.cov htrip_eq, ?_⟩
      have hlevy_eq := congrArg LevyTriplet.levyMeasure htrip_eq
      rwa [LevyTriplet.mapLinear_levyMeasure,
        restrict_compl_zero_map_linear τ.isLevyMeasure.measure_singleton_zero L_r
          (by ext y; simp [L_r, hr.ne'])] at hlevy_eq
  have hcov : τ.cov = 0 := by
    obtain ⟨hcov2, _⟩ := hscale_triplet 2 zero_lt_two
    rw [LevyTriplet.mapLinear_cov] at hcov2
    let M2 : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i j : Fin d ↦
        (((2 : ℝ) • (LinearMap.id : Euc d →ₗ[ℝ] Euc d)) (EuclideanSpace.single j (1 : ℝ))).ofLp i
    have hM2_entry : ∀ i j : Fin d, M2 i j = if i = j then 2 else 0 := fun i j ↦ by
      simp [M2]
    have hmat : ∀ i j : Fin d, (M2 * τ.cov * M2.transpose) i j = (4 : ℝ) * τ.cov i j :=
      fun i j ↦ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hM2_entry]
        rw [Finset.sum_eq_single j (fun _ _ hk ↦ by simp [hk.symm])
            (fun h ↦ absurd (Finset.mem_univ j) h),
          Finset.sum_eq_single i (fun _ _ hk ↦ by simp [hk.symm])
            (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp; ring
    have hlt4 : (2 : ℝ) ^ α < 4 :=
      (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hα₂).trans_eq (by norm_num)
    refine Matrix.ext fun i j ↦ ?_
    have hij : (M2 * τ.cov * M2.transpose) i j = ((2 : ℝ) ^ α • τ.cov) i j :=
      congrFun (congrFun hcov2 i) j
    rw [hmat i j, Matrix.smul_apply, smul_eq_mul] at hij
    rw [Matrix.zero_apply]
    exact mul_left_cancel₀ (sub_ne_zero.mpr hlt4.ne') (by linarith)
  have hd_pos : 0 < d := by
    by_contra hd0; push Not at hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_le_zero hd0
    subst hd_eq
    have hlevy0 : τ.levyMeasure = 0 := Measure.ext fun s _ ↦ by
      simp only [FunLike.coe_zero, Pi.zero_apply]
      exact le_antisymm ((measure_mono (subset_univ _)).trans_eq (by
        rw [show (Set.univ : Set (Euc 0)) = {0} by ext y; simp [Subsingleton.elim y 0],
          τ.isLevyMeasure.measure_singleton_zero])) bot_le
    let τ₀ : LevyTriplet 0 := LevyTriplet.gaussian 0 0 Matrix.PosSemidef.zero
    have hτ0 : τ = τ₀ := LevyTriplet.ext
      (hdrift.trans (LevyTriplet.gaussian_drift _ _ _).symm)
      (hcov.trans (LevyTriplet.gaussian_cov _ _ _).symm)
      (hlevy0.trans (LevyTriplet.gaussian_levyMeasure _ _ _).symm)
    have h1 : P.map (X (1 : ℝ≥0)) = Measure.dirac 0 := by
      rw [hτ_sg 1, hτ0]
      refine Measure.ext_of_charFun (funext fun u ↦ ?_)
      rw [charFun_levyKhintchineSemigroup, levyKhintchineExponent_def,
        LevyTriplet.gaussian_drift, LevyTriplet.gaussian_cov, LevyTriplet.gaussian_levyMeasure]
      simp [charFun_dirac]
    exact hX.nondegenerate h1
  let z₀ : UnitSphere d := ⟨EuclideanSpace.single ⟨0, hd_pos⟩ (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm]; simp⟩
  have : IsFiniteMeasure (τ.levyMeasure.restrict {y : Euc d | 1 ≤ ‖y‖}) :=
    τ.isLevyMeasure.isFiniteMeasure_restrict_norm_ge zero_lt_one
  let μ : Measure (UnitSphere d) :=
    (ENNReal.ofReal α • τ.levyMeasure.restrict {y : Euc d | 1 ≤ ‖y‖}).map (normalizeToSphere z₀)
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.map_apply (measurable_normalizeToSphere z₀) MeasurableSet.univ, smul_apply,
      smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hμ_sym : μ.map (fun z : UnitSphere d ↦ -z) = μ := by
    have hnorm_sym : {y : Euc d | 1 ≤ ‖y‖} = Neg.neg ⁻¹' {y : Euc d | 1 ≤ ‖y‖} := by
      ext y; simp [norm_neg]
    have hrest_sym : (τ.levyMeasure.restrict {y : Euc d | 1 ≤ ‖y‖}).map Neg.neg =
        τ.levyMeasure.restrict {y : Euc d | 1 ≤ ‖y‖} := by
      conv_lhs => rw [hnorm_sym]
      rw [← Measure.restrict_map measurable_neg
        (measurableSet_le measurable_const continuous_norm.measurable), hlevy_sym]
    rw [Measure.map_map measurable_neg (measurable_normalizeToSphere z₀)]
    have hcomp_ae : (Neg.neg ∘ normalizeToSphere z₀) =ᵐ[
        ENNReal.ofReal α • τ.levyMeasure.restrict {y : Euc d | 1 ≤ ‖y‖}]
        (normalizeToSphere z₀ ∘ Neg.neg) := by
      rw [Filter.EventuallyEq, ae_iff, smul_apply, smul_eq_mul]
      have hnull : (τ.levyMeasure.restrict {y : Euc d | 1 ≤ ‖y‖})
          {y | ¬(Neg.neg ∘ normalizeToSphere z₀) y = (normalizeToSphere z₀ ∘ Neg.neg) y} = 0 := by
        rw [Measure.restrict_apply' (measurableSet_le measurable_const continuous_norm.measurable)]
        refine measure_mono_null (fun y hy ↦ ?_) τ.isLevyMeasure.measure_singleton_zero
        rcases eq_or_ne y 0 with rfl | hy0
        · exact mem_singleton 0
        · exfalso; apply hy.1; ext; simp [normalizeToSphere_of_ne_zero z₀ hy0,
            normalizeToSphere_of_ne_zero z₀ (neg_ne_zero.mpr hy0), norm_neg, smul_neg]
      rw [hnull, mul_zero]
    rw [Measure.map_congr hcomp_ae,
      ← Measure.map_map (measurable_normalizeToSphere z₀) measurable_neg,
      Measure.map_smul, hrest_sym]
    exact measurable_neg.aemeasurable
  have hsector_eq : ∀ {B : Set (UnitSphere d)} (hB : MeasurableSet B) {a : ℝ} (ha : 0 < a),
      τ.levyMeasure (polarSector z₀ B a) = polarStableLevyMeasure α μ (polarSector z₀ B a) :=
    fun {B} hB {a} ha ↦ by
      have hμB : μ B = ENNReal.ofReal α * τ.levyMeasure (polarSector z₀ B 1) := by
        rw [Measure.map_apply (measurable_normalizeToSphere z₀) hB, smul_apply,
          Measure.restrict_apply ((measurable_normalizeToSphere z₀) hB), smul_eq_mul]
        congr 2; ext y; simp [polarSector, and_comm]
      have h1_val : τ.levyMeasure (polarSector z₀ B 1) = ENNReal.ofReal α⁻¹ * μ B := by
        rw [hμB, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hα₀.le),
          inv_mul_cancel₀ hα₀.ne', ENNReal.ofReal_one, one_mul]
      have hpre_scale :
          (fun y : Euc d ↦ a⁻¹ • y) ⁻¹' (polarSector z₀ B 1) = polarSector z₀ B a := by
        ext y
        simp only [mem_preimage, polarSector, mem_ofPred_eq, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr ha)]
        by_cases hy0 : y = 0
        · simp [hy0, ha.not_ge]
        · have hay0 : a⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero ha.ne') hy0
          have hsc : a * ‖y‖⁻¹ * a⁻¹ = ‖y‖⁻¹ := by
            field_simp [ha.ne', norm_ne_zero_iff.mpr hy0]
          have hdir : normalizeToSphere z₀ (a⁻¹ • y) = normalizeToSphere z₀ y := by
            ext; rw [normalizeToSphere_of_ne_zero z₀ hay0, normalizeToSphere_of_ne_zero z₀ hy0,
              norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), mul_inv, inv_inv,
              smul_smul, hsc]
          rw [hdir]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨hay, h2⟩ ↦ ⟨?_, h2⟩⟩
          · have := mul_le_mul_of_nonneg_left h1 ha.le
            rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at this
          · have := mul_le_mul_of_nonneg_left hay (inv_nonneg.mpr ha.le)
            rwa [inv_mul_cancel₀ ha.ne'] at this
      obtain ⟨_, hlevy_sc⟩ := hscale_triplet a⁻¹ (inv_pos.mpr ha)
      have hτ_sec : τ.levyMeasure (polarSector z₀ B a) = ENNReal.ofReal (a ^ (-α) / α) * μ B := by
        rw [← hpre_scale, ← Measure.map_apply (by fun_prop) (measurableSet_polarSector z₀ hB 1),
          hlevy_sc, smul_apply, smul_eq_mul, h1_val, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr ha.le) α),
          Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, div_eq_mul_inv]
      rw [hτ_sec, polarStableLevyMeasure_polarSector hα₀ μ z₀ hB ha]
  have hlevy_eq : τ.levyMeasure = polarStableLevyMeasure α μ := by
    have hpol_levy : IsLevyMeasure (polarStableLevyMeasure α μ) :=
      isLevyMeasure_polarStableLevyMeasure hα₀ hα₂ μ
    have hshell : ∀ n : ℕ, ∀ S : Set (Euc d), MeasurableSet S →
        τ.levyMeasure (S ∩ {y : Euc d | ((n : ℝ) + 1)⁻¹ ≤ ‖y‖}) =
          polarStableLevyMeasure α μ (S ∩ {y : Euc d | ((n : ℝ) + 1)⁻¹ ≤ ‖y‖}) :=
      fun n S hS ↦ by
        let a₀ : ℝ := ((n : ℝ) + 1)⁻¹
        have ha₀ : 0 < a₀ := by positivity
        let E := {y : Euc d // a₀ ≤ ‖y‖}
        have hE_meas : MeasurableSet {y : Euc d | a₀ ≤ ‖y‖} :=
          measurableSet_le measurable_const continuous_norm.measurable
        have hEmb : MeasurableEmbedding (Subtype.val : E → Euc d) :=
          MeasurableEmbedding.subtype_coe hE_meas
        let ν₁ : Measure E := τ.levyMeasure.comap Subtype.val
        let ν₂ : Measure E := (polarStableLevyMeasure α μ).comap Subtype.val
        have himg_univ : (Subtype.val : E → Euc d) '' Set.univ = polarSector z₀ Set.univ a₀ := by
          ext y; simp [polarSector]
        have hν₁_univ : ν₁ Set.univ = τ.levyMeasure (polarSector z₀ Set.univ a₀) := by
          rw [Measure.comap_apply Subtype.val hEmb.injective hEmb.measurableSet_image' _
            MeasurableSet.univ, himg_univ]
        have hν₂_univ : ν₂ Set.univ = polarStableLevyMeasure α μ (polarSector z₀ Set.univ a₀) := by
          rw [Measure.comap_apply Subtype.val hEmb.injective hEmb.measurableSet_image' _
            MeasurableSet.univ, himg_univ]
        have hE_eq_sec : {y : Euc d | a₀ ≤ ‖y‖} = polarSector z₀ Set.univ a₀ := by
          ext y; simp [polarSector]
        have hfin_ν₁ : IsFiniteMeasure ν₁ := ⟨by
          rw [hν₁_univ, hsector_eq MeasurableSet.univ ha₀, ← hE_eq_sec]
          exact hpol_levy.measure_norm_ge_lt_top ha₀⟩
        let C_E : Set (Set E) := {U : Set E |
          ∃ (B : Set (UnitSphere d)) (a : ℝ),
            MeasurableSet B ∧ a₀ ≤ a ∧ U = Subtype.val ⁻¹' (polarSector z₀ B a)}
        have hpi : IsPiSystem C_E := by
          rintro _ ⟨B₁, a₁, hB₁, ha₁, rfl⟩ _ ⟨B₂, a₂, hB₂, ha₂, rfl⟩ _
          refine ⟨B₁ ∩ B₂, max a₁ a₂, hB₁.inter hB₂, le_max_of_le_left ha₁, ?_⟩
          ext y; simp only [mem_preimage, polarSector, mem_ofPred_eq, mem_inter_iff, max_le_iff]
          tauto
        have hν_eq : ν₁ = ν₂ := ext_of_generate_finite C_E
          (borel_subtype_eq_generateFrom_sector z₀ ha₀) hpi
          (by
            rintro _ ⟨B, a, hB, ha, rfl⟩
            have himg : (Subtype.val : E → Euc d) '' (Subtype.val ⁻¹' polarSector z₀ B a) =
                polarSector z₀ B a := by
              ext x; simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right,
                exists_eq_right, polarSector, mem_ofPred_eq]
              exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨ha.trans h1, h1⟩, h2⟩⟩
            rw [Measure.comap_apply Subtype.val hEmb.injective hEmb.measurableSet_image' _
                ((measurableSet_polarSector z₀ hB a).preimage measurable_subtype_coe),
              Measure.comap_apply Subtype.val hEmb.injective hEmb.measurableSet_image' _
                ((measurableSet_polarSector z₀ hB a).preimage measurable_subtype_coe),
              himg, hsector_eq hB (ha₀.trans_le ha)])
          (hν₁_univ.trans ((hsector_eq MeasurableSet.univ ha₀).trans hν₂_univ.symm))
        have hU_eq := congrArg (· ((Subtype.val : E → Euc d) ⁻¹' S)) hν_eq
        have himgS : (Subtype.val : E → Euc d) '' ((Subtype.val : E → Euc d) ⁻¹' S) =
            S ∩ {y : Euc d | a₀ ≤ ‖y‖} := by ext x; simp [and_comm]
        rw [Measure.comap_apply Subtype.val hEmb.injective hEmb.measurableSet_image' _
            (hS.preimage measurable_subtype_coe),
          Measure.comap_apply Subtype.val hEmb.injective hEmb.measurableSet_image' _
            (hS.preimage measurable_subtype_coe),
          himgS] at hU_eq
        exact hU_eq
    refine Measure.ext fun S hS ↦ ?_
    let A : ℕ → Set (Euc d) := fun n ↦ S ∩ {y : Euc d | ((n : ℝ) + 1)⁻¹ ≤ ‖y‖}
    have hA_mono : Monotone A := fun m n hmn ↦ inter_subset_inter_right S fun y (hy : _ ≤ ‖y‖) ↦
      (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans hy
    have hA_union : ⋃ n : ℕ, A n = S ∩ {(0 : Euc d)}ᶜ := by
      ext y; simp only [A, mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_compl_singleton_iff]
      refine ⟨fun ⟨_, hyS, hyn⟩ ↦
          ⟨hyS, norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) hyn).ne'⟩,
        fun ⟨hyS, hy0⟩ ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hy0)
      exact ⟨n, hyS, by simpa [one_div] using hn.le⟩
    have h1 := tendsto_measure_iUnion_atTop (μ := τ.levyMeasure) hA_mono
    have h2 := tendsto_measure_iUnion_atTop (μ := polarStableLevyMeasure α μ) hA_mono
    rw [hA_union] at h1 h2
    have hcompl_eq : τ.levyMeasure (S ∩ {0}ᶜ) = polarStableLevyMeasure α μ (S ∩ {0}ᶜ) :=
      tendsto_nhds_unique h1 (h2.congr fun n ↦ (hshell n S hS).symm)
    have hstrip : ∀ ν : Measure (Euc d), ν {0} = 0 → ν S = ν (S ∩ {0}ᶜ) := fun ν h0 ↦ by
      have hpart : S ∩ {(0 : Euc d)} ∪ S \ {(0 : Euc d)} = S := inter_union_sdiff S {(0 : Euc d)}
      have hcap0 : ν (S ∩ {0}) = 0 :=
        le_antisymm ((measure_mono inter_subset_right).trans_eq h0) bot_le
      calc ν S = ν (S ∩ {(0 : Euc d)} ∪ S \ {(0 : Euc d)}) := congrArg ν hpart.symm
        _ = ν (S ∩ {(0 : Euc d)}) + ν (S \ {(0 : Euc d)}) :=
            measure_union (disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2)
              (hS.diff isClosed_singleton.measurableSet)
        _ = ν (S ∩ {0}ᶜ) := by rw [hcap0, zero_add, Set.sdiff_eq]
    rw [hstrip τ.levyMeasure τ.isLevyMeasure.measure_singleton_zero,
      hstrip (polarStableLevyMeasure α μ) hpol_levy.measure_singleton_zero, hcompl_eq]
  have hμ_pos : 0 < μ.real Set.univ := by
    rcases measureReal_nonneg (μ := μ) (s := Set.univ).eq_or_lt with h0 | hpos
    · exfalso
      have hμ0 : μ = 0 := by
        have h0' : (μ Set.univ).toReal = 0 := h0.symm
        rw [ENNReal.toReal_eq_zero_iff] at h0'
        exact h0'.elim Measure.measure_univ_eq_zero.mp fun htop ↦ absurd htop (measure_ne_top μ _)
      have hlevy0 : τ.levyMeasure = 0 := by rw [hlevy_eq, hμ0, polarStableLevyMeasure_def]; simp
      let τ₀ : LevyTriplet d := LevyTriplet.gaussian 0 0 Matrix.PosSemidef.zero
      have hτ0 : τ = τ₀ := LevyTriplet.ext
        (hdrift.trans (LevyTriplet.gaussian_drift _ _ _).symm)
        (hcov.trans (LevyTriplet.gaussian_cov _ _ _).symm)
        (hlevy0.trans (LevyTriplet.gaussian_levyMeasure _ _ _).symm)
      have h1 : P.map (X (1 : ℝ≥0)) = Measure.dirac 0 := by
        rw [hτ_sg 1, hτ0]
        refine Measure.ext_of_charFun (funext fun u ↦ ?_)
        rw [charFun_levyKhintchineSemigroup, levyKhintchineExponent_def,
          LevyTriplet.gaussian_drift, LevyTriplet.gaussian_cov, LevyTriplet.gaussian_levyMeasure]
        simp [charFun_dirac]
      exact hX.nondegenerate h1
    · exact hpos
  refine ⟨(τ, μ),
    ⟨hμ_fin, hτ_sg, hdrift, hcov, hlevy_sym, hμ_sym, hlevy_eq, hμ_pos,
      by rw [hlevy_eq]; exact polarStableLevyMeasure_real_compl_closedBall_one hα₀ μ,
      by rw [hlevy_eq]; exact polarStableLevyMeasure_real_compl_ball_one hα₀ μ⟩, ?_⟩
  rintro ⟨τ', μ'⟩ ⟨_, hτ'_sg, _, _, _, _, hlevy'_eq, _, _, _⟩
  have hτ' : τ' = τ := hτ_uniq τ' hτ'_sg
  refine Prod.ext hτ' (polarStableLevyMeasure_injective hα₀ ?_)
  rw [← hlevy'_eq, hτ', hlevy_eq]

end SatoPolarSpectral

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private lemma iIndepFun_prod_sub {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {A : ℕ → Ω₁ → ℝ} {B : ℕ → Ω₂ → ℝ} (hAm : ∀ i, Measurable (A i)) (hBm : ∀ i, Measurable (B i))
    (hA : iIndepFun A P₁) (hB : iIndepFun B P₂) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ A i ω.1 - B i ω.2) (P₁.prod P₂) := by
  have hpair : iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ (A i ω.1, B i ω.2)) (P₁.prod P₂) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S E hE
    let g : ℕ → ℝ → ℝ≥0∞ := fun i x ↦ P₂ {ω₂ | (x, B i ω₂) ∈ E i}
    have hg_meas : ∀ i ∈ S, Measurable (g i) := fun i hi ↦ by
      have hEm : MeasurableSet {p : ℝ × Ω₂ | (p.1, B i p.2) ∈ E i} :=
        (hE i hi).preimage (measurable_fst.prodMk ((hBm i).comp measurable_snd))
      have heq : g i = fun x ↦
          ∫⁻ ω₂, {p : ℝ × Ω₂ | (p.1, B i p.2) ∈ E i}.indicator 1 (x, ω₂) ∂P₂ :=
        funext fun x ↦
          (lintegral_indicator_one (hEm.preimage (measurable_const.prodMk measurable_id))).symm
      rw [heq]; exact (measurable_const.indicator hEm).lintegral_prod_right'
    have hg_ne_top : ∀ i x, g i x ≠ ⊤ := fun i x ↦ measure_ne_top P₂ _
    have hg_le_one : ∀ i x, (g i x).toReal ≤ 1 := fun i x ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using (measure_mono (subset_univ _) : g i x ≤ P₂ univ))
    have hprod_le : ∀ (U : Finset ℕ) (ω₁ : Ω₁), ∏ i ∈ U, (g i (A i ω₁)).toReal ≤ 1 :=
      fun U ω₁ ↦ by
        induction U using Finset.induction_on with
        | empty => simp
        | @insert x U hx ih =>
          rw [Finset.prod_insert hx]
          exact (mul_le_mul (hg_le_one x _) ih
            (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) zero_le_one).trans_eq (mul_one 1)
    have hbd_prod : ∀ (U : Finset ℕ) (hU : U ⊆ S),
        Integrable (fun ω₁ ↦ ∏ i ∈ U, (g i (A i ω₁)).toReal) P₁ := fun U hU ↦
      Integrable.of_bound
        (Finset.measurable_prod U fun i hi ↦
          ((hg_meas i (hU hi)).ennreal_toReal).comp (hAm i)).aestronglyMeasurable 1
        (ae_of_all _ fun ω₁ ↦ by
          rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
          exact hprod_le U ω₁)
    have hof_prod : ∀ (U : Finset ℕ) (hU : U ⊆ S),
        ∫⁻ ω₁, (∏ i ∈ U, g i (A i ω₁)) ∂P₁ =
          ENNReal.ofReal (∫ ω₁, (∏ i ∈ U, (g i (A i ω₁)).toReal) ∂P₁) := fun U hU ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal (hbd_prod U hU)
        (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
      refine lintegral_congr fun ω₁ ↦ ?_
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
      exact Finset.prod_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal (hg_ne_top i (A i ω₁))).symm
    have hprod_eval : ∀ (T : Finset ℕ) (hT : T ⊆ S),
        (P₁.prod P₂) (⋂ i ∈ T, {ω : Ω₁ × Ω₂ | (A i ω.1, B i ω.2) ∈ E i}) =
          ∫⁻ ω₁, (∏ i ∈ T, g i (A i ω₁)) ∂P₁ := fun T hT ↦ by
      have hUm : MeasurableSet (⋂ i ∈ T, {ω : Ω₁ × Ω₂ | (A i ω.1, B i ω.2) ∈ E i}) :=
        MeasurableSet.biInter T.countable_toSet fun i hi ↦
          (hE i (hT hi)).preimage
            (((hAm i).comp measurable_fst).prodMk ((hBm i).comp measurable_snd))
      rw [Measure.prod_apply hUm]
      refine lintegral_congr fun ω₁ ↦ ?_
      have hsec : Prod.mk ω₁ ⁻¹' (⋂ i ∈ T, {ω : Ω₁ × Ω₂ | (A i ω.1, B i ω.2) ∈ E i}) =
          ⋂ i ∈ T, B i ⁻¹' ((fun y : ℝ ↦ (A i ω₁, y)) ⁻¹' E i) := by ext ω₂; simp
      rw [hsec]
      exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp hB T
        fun i hi ↦ (hE i (hT hi)).preimage (measurable_const.prodMk measurable_id)
    have hlin_prod : ∀ (T : Finset ℕ) (hT : T ⊆ S),
        ∫⁻ ω₁, (∏ i ∈ T, g i (A i ω₁)) ∂P₁ = ∏ i ∈ T, ∫⁻ ω₁, g i (A i ω₁) ∂P₁ := by
      intro T; induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert a T ha ih =>
        intro hT; simp_rw [Finset.prod_insert ha]
        have ha_mem : a ∈ S := hT (Finset.mem_insert_self a T)
        have hT_sub : T ⊆ S := fun i hi ↦ hT (Finset.mem_insert_of_mem hi)
        have h1 : IndepFun (A a) (fun ω₁ (i : T) ↦ A i ω₁) P₁ :=
          (hA.indepFun_finset {a} T (Finset.disjoint_singleton_left.mpr ha) hAm).comp
            (measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset ℕ)))
            measurable_id
        have h3 : IndepFun (fun ω₁ ↦ (g a (A a ω₁)).toReal)
            (fun ω₁ ↦ ∏ i : T, (g i (A i ω₁)).toReal) P₁ :=
          h1.comp (hg_meas a ha_mem).ennreal_toReal
            (Finset.measurable_prod (Finset.univ : Finset T) fun i _ ↦
              ((hg_meas i.1 (hT_sub i.2)).ennreal_toReal).comp (measurable_pi_apply i))
        have h4 : IndepFun (fun ω₁ ↦ (g a (A a ω₁)).toReal)
            (fun ω₁ ↦ ∏ i ∈ T, (g i (A i ω₁)).toReal) P₁ := by
          convert h3 using 1
          ext ω₁; exact (Finset.prod_coe_sort T fun i ↦ (g i (A i ω₁)).toReal).symm
        have hbd1 := hbd_prod {a} (Finset.singleton_subset_iff.mpr ha_mem)
        have hbd2 := hbd_prod T hT_sub
        have hbd12 := hbd_prod (insert a T) hT
        simp only [Finset.prod_singleton] at hbd1
        simp only [Finset.prod_insert ha] at hbd12
        have hmul_r :=
          h4.integral_mul_eq_mul_integral hbd1.aestronglyMeasurable hbd2.aestronglyMeasurable
        have hof1 := hof_prod {a} (Finset.singleton_subset_iff.mpr ha_mem)
        have hof12 := hof_prod (insert a T) hT
        simp only [Finset.prod_singleton] at hof1
        simp only [Finset.prod_insert ha, Pi.mul_apply] at hof12 hmul_r
        rw [hof12, hmul_r, ENNReal.ofReal_mul (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
          ← hof1, ← hof_prod T hT_sub, ih hT_sub]
    exact (hprod_eval S Subset.rfl).trans ((hlin_prod S Subset.rfl).trans
      (Finset.prod_congr rfl fun i hi ↦ by
        have h1 := hprod_eval {i} (Finset.singleton_subset_iff.mpr hi)
        simp only [Finset.mem_singleton, Finset.prod_singleton] at h1
        convert h1.symm using 2; ext ω; simp))
  exact hpair.comp (fun _ p ↦ p.1 - p.2) fun _ ↦ measurable_sub

private lemma charFun_map_prod_sub {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f₁ : Ω₁ → ℝ} {f₂ : Ω₂ → ℝ} (hm₁ : Measurable f₁) (hm₂ : Measurable f₂) (u : ℝ) :
    charFun ((P₁.prod P₂).map (fun ω ↦ f₁ ω.1 - f₂ ω.2)) u =
      charFun (P₁.map f₁) u * charFun (P₂.map f₂) (-u) := by
  let P := P₁.prod P₂
  let φ : ℝ → ℂ := fun x ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)
  have hcexp : Continuous φ := by dsimp only [φ]; fun_prop
  have hm1' : Measurable (fun ω : Ω₁ × Ω₂ ↦ f₁ ω.1) := hm₁.comp measurable_fst
  have hm2' : Measurable (fun ω : Ω₁ × Ω₂ ↦ -f₂ ω.2) := (hm₂.comp measurable_snd).neg
  have hmul : ∫ ω : Ω₁ × Ω₂, φ (f₁ ω.1) * φ (-f₂ ω.2) ∂P =
      (∫ ω : Ω₁ × Ω₂, φ (f₁ ω.1) ∂P) * ∫ ω : Ω₁ × Ω₂, φ (-f₂ ω.2) ∂P :=
    (((indepFun_prod hm₁ hm₂).comp measurable_id measurable_neg).comp
      hcexp.measurable hcexp.measurable).integral_mul_eq_mul_integral
      (hcexp.measurable.comp hm1').aestronglyMeasurable
      (hcexp.measurable.comp hm2').aestronglyMeasurable
  have hmap1 : P.map (fun ω : Ω₁ × Ω₂ ↦ f₁ ω.1) = P₁.map f₁ := by
    change P.map (f₁ ∘ Prod.fst) = P₁.map f₁
    rw [← Measure.map_map hm₁ measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hmap2 : P.map (fun ω : Ω₁ × Ω₂ ↦ -f₂ ω.2) = (P₂.map f₂).map Neg.neg := by
    change P.map ((Neg.neg ∘ f₂) ∘ Prod.snd) = (P₂.map f₂).map Neg.neg
    rw [← Measure.map_map (measurable_neg.comp hm₂) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_map measurable_neg hm₂]
  have hneg_cf : charFun ((P₂.map f₂).map Neg.neg) u = charFun (P₂.map f₂) (-u) := by
    conv_lhs =>
      rw [charFun_apply_real,
        integral_map measurable_neg.aemeasurable hcexp.aestronglyMeasurable]
    conv_rhs => rw [charFun_apply_real]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [φ]; simp only [Complex.ofReal_neg]; ring_nf
  have hsum_fn : (fun ω : Ω₁ × Ω₂ ↦ f₁ ω.1 - f₂ ω.2) =
      (fun ω : Ω₁ × Ω₂ ↦ f₁ ω.1) + (fun ω : Ω₁ × Ω₂ ↦ -f₂ ω.2) := funext fun ω ↦ sub_eq_add_neg _ _
  rw [hsum_fn, charFun_apply_real,
    integral_map (hm1'.add hm2').aemeasurable hcexp.aestronglyMeasurable,
    show (fun ω : Ω₁ × Ω₂ ↦
        φ (((fun ω : Ω₁ × Ω₂ ↦ f₁ ω.1) + (fun ω : Ω₁ × Ω₂ ↦ -f₂ ω.2)) ω)) =
      fun ω ↦ φ (f₁ ω.1) * φ (-f₂ ω.2) by
        ext ω; dsimp only [φ]
        simp only [Pi.add_apply, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add],
    hmul, ← integral_map hm1'.aemeasurable hcexp.aestronglyMeasurable,
    ← integral_map hm2'.aemeasurable hcexp.aestronglyMeasurable,
    ← charFun_apply_real, ← charFun_apply_real, hmap1, hmap2, hneg_cf]

/-- Concrete one-dimensional symmetric $(3 / 2)$-stable Lévy process constructed as the
difference of two independent spectrally positive $(3 / 2)$-stable Lévy processes. -/
theorem isSymAlphaStableProcess_three_halves :
    IsSymAlphaStableProcess
      ((strictlyAlphaStableLaw (3 / 2) 1).prod (strictlyAlphaStableLaw (3 / 2) 1))
      (fun (t : ℝ) (ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) ↦
        EuclideanSpace.single (0 : Fin 1)
          (strictlyAlphaStablePosProcess (3 / 2) 1 t ω.1 -
            strictlyAlphaStablePosProcess (3 / 2) 1 t ω.2))
      (3 / 2) := by
  let P₀ := strictlyAlphaStableLaw (3 / 2) 1
  let P := P₀.prod P₀
  let Y := strictlyAlphaStablePosProcess (3 / 2) 1
  have hY : IsLevyProcess P₀ Y := exists_strictlyAlphaStable_three_halves.1.1
  have : IsProbabilityMeasure P₀ := hY.isProbabilityMeasure
  let Z : ℝ → Measure (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ := fun t ω ↦ Y t ω.1 - Y t ω.2
  have hZ_meas : ∀ {t : ℝ}, 0 ≤ t → Measurable (Z t) := fun {t} ht ↦
    ((hY.measurable_eval ht).comp measurable_fst).sub ((hY.measurable_eval ht).comp measurable_snd)
  have hZ_char : ∀ {t : ℝ}, 0 ≤ t → ∀ u : ℝ,
      charFun (P.map (Z t)) u = Complex.exp (-((2 * t * |u| ^ (3 / 2 : ℝ) : ℝ) : ℂ)) :=
    fun {t} ht u ↦ by
      rw [charFun_map_prod_sub (hY.measurable_eval ht) (hY.measurable_eval ht) u,
        charFun_map_strictlyAlphaStablePosProcess (by norm_num) (by norm_num) one_pos ht u,
        charFun_map_strictlyAlphaStablePosProcess (by norm_num) (by norm_num) one_pos ht (-u),
        ← Complex.exp_add]
      congr 1; simp only [abs_neg, Real.sign_neg, Complex.ofReal_neg]; push_cast; ring
  have hZ_levy : IsLevyProcess P Z := by
    refine ⟨⟨inferInstance, fun _ ht ↦ hZ_meas ht,
        ae_of_all _ fun ω ↦ by simp [Z, hY.zero_apply], ?_, fun s t hs hst ↦ ?_,
        fun t ht ε hε ↦ ?_⟩,
      fun ω ↦ (hY.isCadlag ω.1).sub (hY.isCadlag ω.2),
      fun ω ↦ by simp [Z, hY.zero_apply]⟩
    · rw [hasIndepIncrements_iff_nat]
      intro t ht; dsimp only [Z]
      convert iIndepFun_prod_sub
        (fun i ↦ (hY.measurable_eval (t (i + 1)).2).sub (hY.measurable_eval (t i).2))
        (fun i ↦ (hY.measurable_eval (t (i + 1)).2).sub (hY.measurable_eval (t i).2))
        (hY.hasIndepIncrements.nat ht) (hY.hasIndepIncrements.nat ht) using 2
      ext ω; change _ = (Y _ ω.1 - Y _ ω.1) - (Y _ ω.2 - Y _ ω.2); abel_nf; congr 1
      exact add_left_comm _ _ _
    · refine Measure.ext_of_charFun (funext fun u ↦ ?_)
      rw [show (fun ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦ Z t ω - Z s ω) =
          fun ω ↦ (fun ω₁ ↦ Y t ω₁ - Y s ω₁) ω.1 - (fun ω₂ ↦ Y t ω₂ - Y s ω₂) ω.2 by
            ext ω; dsimp only [Z]; ring]
      exact (charFun_map_prod_sub
          ((hY.measurable_eval (hs.trans hst)).sub (hY.measurable_eval hs))
          ((hY.measurable_eval (hs.trans hst)).sub (hY.measurable_eval hs)) u).trans (by
        have hmap_sub : P₀.map (Y t - Y s) = P₀.map (Y (t - s)) := hY.map_sub_eq hs hst
        rw [hmap_sub, hZ_char (sub_nonneg.mpr hst) u,
          charFun_map_strictlyAlphaStablePosProcess (by norm_num) (by norm_num) one_pos
            (sub_nonneg.mpr hst) u,
          charFun_map_strictlyAlphaStablePosProcess (by norm_num) (by norm_num) one_pos
            (sub_nonneg.mpr hst) (-u),
          ← Complex.exp_add]
        congr 1; simp only [abs_neg, Real.sign_neg, Complex.ofReal_neg]; push_cast; ring)
    · have h1 := hY.tendsto_measure_norm_sub_gt ht (half_pos hε)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using h1.add h1) (fun _ ↦ zero_le) fun s ↦ ?_
      have hsub : {ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) | ε < ‖Z s ω - Z t ω‖} ⊆
          ({ω | ε / 2 < ‖Y s ω.1 - Y t ω.1‖}) ∪ ({ω | ε / 2 < ‖Y s ω.2 - Y t ω.2‖}) := by
        intro ω hω; simp only [mem_ofPred_eq, mem_union, Real.norm_eq_abs, Z] at hω ⊢
        by_contra hnot; push Not at hnot
        have htri : |(Y s ω.1 - Y t ω.1) - (Y s ω.2 - Y t ω.2)| ≤
            |Y s ω.1 - Y t ω.1| + |Y s ω.2 - Y t ω.2| := abs_sub _ _
        have hrew2 : (Y s ω.1 - Y t ω.1) - (Y s ω.2 - Y t ω.2) =
            (Y s ω.1 - Y s ω.2) - (Y t ω.1 - Y t ω.2) := by ring
        rw [← hrew2] at hω; linarith [hnot.1, hnot.2]
      have hfst : P {ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) | ε / 2 < ‖Y s ω.1 - Y t ω.1‖} =
          P₀ {ω₁ | ε / 2 < ‖Y s ω₁ - Y t ω₁‖} := by
        rw [show {ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) | ε / 2 < ‖Y s ω.1 - Y t ω.1‖} =
            {ω₁ | ε / 2 < ‖Y s ω₁ - Y t ω₁‖} ×ˢ univ by ext ω; simp,
          Measure.prod_prod, measure_univ, mul_one]
      have hsnd : P {ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) | ε / 2 < ‖Y s ω.2 - Y t ω.2‖} =
          P₀ {ω₂ | ε / 2 < ‖Y s ω₂ - Y t ω₂‖} := by
        rw [show {ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) | ε / 2 < ‖Y s ω.2 - Y t ω.2‖} =
            univ ×ˢ {ω₂ | ε / 2 < ‖Y s ω₂ - Y t ω₂‖} by ext ω; simp,
          Measure.prod_prod, measure_univ, one_mul]
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by
        rw [hfst, hsnd]; simp only [Real.norm_eq_abs]))
  let L_single : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := EuclideanSpace.single (0 : Fin 1)
        map_add' := fun x y ↦ by ext i; fin_cases i; simp
        map_smul' := fun c x ↦ by ext i; fin_cases i; simp }
  have hX_levy : IsLevyProcess P
      (fun (t : ℝ) (ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) ↦
        EuclideanSpace.single (0 : Fin 1) (Z t ω)) :=
    hZ_levy.comp_continuousLinearMap L_single
  have hX_char : ∀ {t : ℝ}, 0 ≤ t → ∀ u : EuclideanSpace ℝ (Fin 1),
      charFun (P.map (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (Z t ω))) u =
        Complex.exp (-((2 * t * |u 0| ^ (3 / 2 : ℝ) : ℝ) : ℂ)) :=
    fun {t} ht u ↦ by
      have hmap : P.map (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (Z t ω)) =
          (P.map (Z t)).map L_single := by
        rw [Measure.map_map L_single.measurable (hZ_meas ht)]; rfl
      rw [hmap, charFun_apply, integral_map L_single.measurable.aemeasurable (by fun_prop),
        ← hZ_char ht (u 0), charFun_apply_real]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [L_single, EuclideanSpace.inner_single_left, mul_comm]
  refine ⟨by norm_num, by norm_num, hX_levy, fun t ht ↦ ?_, fun {c t} hc ht ↦ ?_, fun hdeg ↦ ?_⟩
  · refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    have hneg : P.map (fun ω ↦ -EuclideanSpace.single (0 : Fin 1) (Z t ω)) =
        (P.map (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (Z t ω))).map Neg.neg := by
      rw [Measure.map_map measurable_neg (hX_levy.measurable_eval ht)]; rfl
    rw [hneg, charFun_apply, integral_map measurable_neg.aemeasurable (by fun_prop),
      show ∫ y : EuclideanSpace ℝ (Fin 1), Complex.exp ((⟪-y, u⟫ : ℂ) * Complex.I) ∂_ =
        charFun (P.map (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (Z t ω))) (-u) by
          rw [charFun_apply]; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          simp [inner_neg_left, inner_neg_right],
      hX_char ht (-u), hX_char ht u]; simp
  · refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    have hsm : P.map (fun ω ↦ (c ^ (3 / 2 : ℝ)⁻¹) • EuclideanSpace.single (0 : Fin 1) (Z t ω)) =
        (P.map (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (Z t ω))).map
          (fun y ↦ (c ^ (3 / 2 : ℝ)⁻¹) • y) := by
      rw [Measure.map_map (measurable_const_smul _) (hX_levy.measurable_eval ht)]; rfl
    rw [hX_char (mul_nonneg hc.le ht) u, hsm, charFun_apply,
      integral_map (measurable_const_smul _).aemeasurable (by fun_prop),
      show ∫ y : EuclideanSpace ℝ (Fin 1),
          Complex.exp ((⟪(c ^ (3 / 2 : ℝ)⁻¹) • y, u⟫ : ℂ) * Complex.I) ∂_ =
        charFun (P.map (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (Z t ω)))
          ((c ^ (3 / 2 : ℝ)⁻¹) • u) by
          rw [charFun_apply]; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          simp [inner_smul_left, inner_smul_right],
      hX_char ht ((c ^ (3 / 2 : ℝ)⁻¹) • u)]
    congr 1; congr 1; congr 1
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hc _)]
    rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) (abs_nonneg _),
      ← Real.rpow_mul hc.le, inv_mul_cancel₀ (by norm_num), Real.rpow_one]; ring
  · have h1 := congrArg (fun ν ↦ charFun ν (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) hdeg
    rw [hX_char zero_le_one, charFun_dirac] at h1
    simp only [EuclideanSpace.single, mul_one,
      inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h1
    have hre := congrArg Complex.re h1
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_re, Complex.one_re, Real.exp_eq_one_iff] at hre
    norm_num at hre

/-- Separation witness: the identically zero process fails `IsSymAlphaStableProcess` because
its time-$1$ marginal is $\delta_0$. -/
theorem not_isSymAlphaStableProcess_zero :
    ¬ IsSymAlphaStableProcess (Measure.dirac ())
      (fun (_ : ℝ) (_ : Unit) ↦ (0 : EuclideanSpace ℝ (Fin 1))) (3 / 2) :=
  fun h ↦ h.nondegenerate (by simp)

end Witnesses

end ProbabilityTheory
