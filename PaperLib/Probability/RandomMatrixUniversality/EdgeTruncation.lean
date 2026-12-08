module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import TauCeti.Analysis.Matrix.HoffmanWielandt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic

/-!
# Edge Truncation and Finite-Mixture Decomposition

This module implements coordinatewise Stage 1 truncation, recentering, and exact finite-mixture
product-measure decomposition for complex Hermitian asymptotic Wigner matrices with `4 + ε`
moments:

1. **Real-coordinate representation** (`gueHCoord` / `hermOfCoord`): any complex Hermitian
   asymptotic Wigner matrix `H` has law `(Measure.pi μ).map hermOfCoord` on `Fin N × Fin N → ℝ`
   (`map_eq_map_pi_hermOfCoord`).
2. **Stage 1 truncation & recentering** (`truncStage1`, `centeredStage1`): truncates off-diagonal
   real/imaginary coordinates at `N^{-γ}` (`γ = ε₀ / (4 (4 + ε₀))`, `ε₀ = min ε 1`) and diagonal
   entries at `N^{-1/4 - ε₀ / (8 (4 + ε₀))}`, proving `P(H ≠ H₁) ≤ 2 (M + 1) N^{-ε₀/8}` and a
   deterministic Hoffman--Wielandt recentering bound `≤ 2 (M + 1) N^{-3/4 - ε₀/8}`.
3. **Exact finite-mixture decomposition** (`pi_eq_sum_mixture`): decomposes any finite product
   measure `Measure.pi μ` at thresholds `τ : ι → ℝ` into a finite mixture over subsets
   `T : Finset ι` of large coordinates using `smallCond` and `largeCond`, together with support,
   mean, and variance-perturbation bounds for `smallCond`.
-/

noncomputable section

open Complex Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal BigOperators Matrix.Norms.Frobenius

namespace ProbabilityTheory

public section

/-! ### Real-coordinate encoding of Hermitian matrices -/

/-- Extract the `N^2` real coordinates of an `N × N` complex matrix: real parts on the upper
triangle `i ≤ j` and imaginary parts of `(j, i)` on the strict lower triangle `j < i`. -/
def gueHCoord {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N) : ℝ :=
  if p.1 ≤ p.2 then (M p.1 p.2).re else (M p.2 p.1).im

/-- Definitional unfolding of `gueHCoord`. -/
theorem gueHCoord_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N) :
    gueHCoord M p = if p.1 ≤ p.2 then (M p.1 p.2).re else (M p.2 p.1).im := by rfl

/-- Reconstruct an `N × N` complex Hermitian matrix from its `N^2` real coordinates. -/
def hermOfCoord {N : ℕ} (g : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if i < j then ⟨g (i, j), g (j, i)⟩
    else if i = j then ⟨g (i, i), 0⟩
    else ⟨g (j, i), -g (i, j)⟩

/-- Definitional unfolding of `hermOfCoord`. -/
theorem hermOfCoord_def {N : ℕ} (g : Fin N × Fin N → ℝ) (i j : Fin N) :
    hermOfCoord g i j =
      if i < j then ⟨g (i, j), g (j, i)⟩
      else if i = j then ⟨g (i, i), 0⟩
      else ⟨g (j, i), -g (i, j)⟩ := by rfl

/-- Every matrix constructed by `hermOfCoord` is Hermitian. -/
theorem isHermitian_hermOfCoord {N : ℕ} (g : Fin N × Fin N → ℝ) :
    (hermOfCoord g).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, hermOfCoord_def, star_def]
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have hji : ¬ j < i := not_lt.mpr hlt.le
    have hne : j ≠ i := hlt.ne'
    simp [hlt, hji, hne, Complex.ext_iff]
  · subst heq
    simp [Complex.ext_iff]
  · have hij : ¬ i < j := not_lt.mpr hgt.le
    have hne : i ≠ j := hgt.ne'
    simp [hgt, hij, hne, Complex.ext_iff]

/-- `hermOfCoord` is left-inverse to `gueHCoord` on Hermitian matrices. -/
theorem hermOfCoord_hermCoord {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) :
    hermOfCoord (gueHCoord M) = M := by
  ext i j
  simp only [hermOfCoord_def, gueHCoord_def]
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have hle : i ≤ j := hlt.le
    have hnot : ¬ j ≤ i := not_le.mpr hlt
    simp [hlt, hle, hnot]
  · subst heq
    have him : (M i i).im = 0 := by
      have h := congrFun (congrFun hM i) i
      simp only [Matrix.conjTranspose_apply, star_def, Complex.ext_iff, Complex.conj_im] at h
      linarith
    simp [Complex.ext_iff, him]
  · have hij : ¬ i < j := not_lt.mpr hgt.le
    have hne : i ≠ j := hgt.ne'
    have hle : j ≤ i := hgt.le
    have hnot : ¬ i ≤ j := not_le.mpr hgt
    have h := congrFun (congrFun hM i) j
    simp only [Matrix.conjTranspose_apply, star_def, Complex.ext_iff, Complex.conj_re,
      Complex.conj_im] at h
    simp [hij, hne, hle, hnot, h.1, h.2]

/-- `gueHCoord` is left-inverse to `hermOfCoord` on all real coordinate vectors. -/
@[simp] theorem hermCoord_hermOfCoord {N : ℕ} (g : Fin N × Fin N → ℝ) :
    gueHCoord (hermOfCoord g) = g := by
  funext ⟨i, j⟩
  simp only [gueHCoord_def, hermOfCoord_def]
  rcases lt_trichotomy i j with hlt | heq | hgt
  · simp [hlt, hlt.le]
  · subst heq; simp
  · have hnot : ¬ i ≤ j := not_le.mpr hgt
    simp [hnot, hgt]

/-- `hermOfCoord` is additive in the coordinate vector. -/
@[simp] theorem hermOfCoord_add {N : ℕ} (g₁ g₂ : Fin N × Fin N → ℝ) :
    hermOfCoord (g₁ + g₂) = hermOfCoord g₁ + hermOfCoord g₂ := by
  ext i j
  simp only [Matrix.add_apply, hermOfCoord_def, Pi.add_apply]
  split_ifs <;> simp [Complex.ext_iff]
  ring

/-- `hermOfCoord` respects subtraction. -/
@[simp] theorem hermOfCoord_sub {N : ℕ} (g₁ g₂ : Fin N × Fin N → ℝ) :
    hermOfCoord (g₁ - g₂) = hermOfCoord g₁ - hermOfCoord g₂ := by
  ext i j
  simp only [Matrix.sub_apply, hermOfCoord_def, Pi.sub_apply]
  split_ifs <;> simp [Complex.ext_iff]
  ring

/-- Norm bound on entries of `hermOfCoord g`. -/
theorem norm_hermOfCoord_apply_le {N : ℕ} (g : Fin N × Fin N → ℝ) (i j : Fin N) :
    ‖hermOfCoord g i j‖ ≤ |g (i, j)| + |g (j, i)| := by
  rw [hermOfCoord_def]
  split_ifs with h1 h2
  · have h := Complex.norm_le_abs_re_add_abs_im (⟨g (i, j), g (j, i)⟩ : ℂ)
    simpa using h
  · subst h2
    have h : ‖(⟨g (i, i), 0⟩ : ℂ)‖ = |g (i, i)| := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [Real.sqrt_mul_self_eq_abs]
    linarith [abs_nonneg (g (i, i))]
  · calc ‖(⟨g (j, i), -g (i, j)⟩ : ℂ)‖
        ≤ |g (j, i)| + |-g (i, j)| := by
          have h := Complex.norm_le_abs_re_add_abs_im (⟨g (j, i), -g (i, j)⟩ : ℂ)
          simpa using h
      _ = |g (i, j)| + |g (j, i)| := by rw [abs_neg, add_comm]

/-- Squared norm identity for entries of `hermOfCoord g`. -/
theorem norm_sq_hermOfCoord_apply {N : ℕ} (g : Fin N × Fin N → ℝ) (i j : Fin N) :
    ‖hermOfCoord g i j‖ ^ 2 =
      if i = j then g (i, i) ^ 2 else g (i, j) ^ 2 + g (j, i) ^ 2 := by
  rw [hermOfCoord_def]
  rcases lt_trichotomy i j with hlt | heq | hgt
  · simp only [hlt, hlt.ne, ↓reduceIte]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  · subst heq; simp only [lt_irrefl, ↓reduceIte]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  · have hij : ¬ i < j := not_lt.mpr hgt.le
    simp only [hij, hgt.ne', ↓reduceIte]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- `hermOfCoord` is continuous. -/
theorem continuous_hermOfCoord (N : ℕ) :
    Continuous (hermOfCoord : (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hfn : (fun g : Fin N × Fin N → ℝ ↦ hermOfCoord g i j) =
      if i < j then fun g ↦ (g (i, j) : ℂ) + (g (j, i) : ℂ) * I
      else if i = j then fun g ↦ (g (i, i) : ℂ)
      else fun g ↦ (g (j, i) : ℂ) + (-(g (i, j)) : ℂ) * I := by
    funext g
    rw [hermOfCoord_def]
    split_ifs <;> simp [Complex.ext_iff]
  rw [hfn]
  split_ifs <;> fun_prop

/-- `hermOfCoord` is measurable. -/
theorem measurable_hermOfCoord (N : ℕ) :
    Measurable (hermOfCoord : (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ) :=
  (continuous_hermOfCoord N).measurable

/-- `gueHCoord` is measurable when every matrix entry is measurable. -/
theorem measurable_gueHCoord {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hm : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (p : Fin N × Fin N) : Measurable (fun ω ↦ gueHCoord (H ω) p) := by
  unfold gueHCoord
  split_ifs
  · exact Complex.continuous_re.measurable.comp (hm p.1 p.2)
  · exact Complex.continuous_im.measurable.comp (hm p.2 p.1)

/-- For any complex Hermitian asymptotic Wigner matrix `H`, its `N^2` real coordinates
`gueHCoord (H ω)` are mutually independent (`iIndepFun`). -/
theorem iIndepFun_hermCoord {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hsym : IsComplexHermitianEnsemble H P) :
    iIndepFun (fun p : Fin N × Fin N ↦ fun ω ↦ gueHCoord (H ω) p) P := by
  have hind : iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
      fun ω ↦ H ω p.1.1 p.1.2) P :=
    ((isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW).2.2.2.2.2.1
  have hsym' := (isComplexHermitianEnsemble_def H P).mp hsym
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hmeas
  let U := {ij : Fin N × Fin N // ij.1 ≤ ij.2}
  let sRe : U → Set ℝ := fun q ↦ if q.1 ∈ S then sets q.1 else Set.univ
  let sIm : U → Set ℝ := fun q ↦
    if q.1.1 < q.1.2 ∧ (q.1.2, q.1.1) ∈ S then sets (q.1.2, q.1.1) else Set.univ
  have hsRe_meas (q : U) : MeasurableSet (sRe q) := by
    dsimp [sRe]; split_ifs with h
    · exact hmeas q.1 h
    · exact MeasurableSet.univ
  have hsIm_meas (q : U) : MeasurableSet (sIm q) := by
    dsimp [sIm]; split_ifs with h
    · exact hmeas (q.1.2, q.1.1) h.2
    · exact MeasurableSet.univ
  let cSet : U → Set ℂ := fun q ↦
    Complex.re ⁻¹' (sRe q) ∩ Complex.im ⁻¹' (sIm q)
  have hcSet_meas (q : U) : MeasurableSet (cSet q) :=
    (Complex.continuous_re.measurable (hsRe_meas q)).inter
      (Complex.continuous_im.measurable (hsIm_meas q))
  have hinter : (⋂ p ∈ S, (fun ω ↦ gueHCoord (H ω) p) ⁻¹' sets p) =
      ⋂ q ∈ (Finset.univ : Finset U), (fun ω ↦ H ω q.1.1 q.1.2) ⁻¹' cSet q := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, cSet, Set.mem_inter_iff]
    constructor
    · intro h q _
      rcases q with ⟨⟨i, j⟩, hij⟩
      constructor
      · dsimp [sRe]; split_ifs with hmem
        · have h1 := h (i, j) hmem
          simpa [gueHCoord_def, hij] using h1
        · trivial
      · dsimp [sIm]; split_ifs with hmem
        · have h1 := h (j, i) hmem.2
          have hnot : ¬ j ≤ i := not_le.mpr hmem.1
          simpa [gueHCoord_def, hnot] using h1
        · trivial
    · intro h ⟨i, j⟩ hmem
      by_cases hij : i ≤ j
      · have h1 := (h ⟨(i, j), hij⟩ (Finset.mem_univ _)).1
        dsimp [sRe] at h1
        simp only [hmem, ↓reduceIte] at h1
        simpa [gueHCoord_def, hij] using h1
      · have hlt : j < i := not_le.mp hij
        have h1 := (h ⟨(j, i), hlt.le⟩ (Finset.mem_univ _)).2
        dsimp [sIm] at h1
        simp only [hlt, hmem, and_self, ↓reduceIte] at h1
        simpa [gueHCoord_def, hij] using h1
  rw [hinter]
  have hind_apply := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ
    (sets := cSet) (fun q _ ↦ hcSet_meas q)
  rw [hind_apply]
  have hfactor (q : U) :
      P ((fun ω ↦ H ω q.1.1 q.1.2) ⁻¹' cSet q) =
        P ((fun ω ↦ (H ω q.1.1 q.1.2).re) ⁻¹' sRe q) *
          P ((fun ω ↦ (H ω q.1.1 q.1.2).im) ⁻¹' sIm q) := by
    rcases q with ⟨⟨i, j⟩, hij⟩
    have hpre : (fun ω ↦ H ω i j) ⁻¹' cSet ⟨(i, j), hij⟩ =
        (fun ω ↦ (H ω i j).re) ⁻¹' sRe ⟨(i, j), hij⟩ ∩
          (fun ω ↦ (H ω i j).im) ⁻¹' sIm ⟨(i, j), hij⟩ := rfl
    rw [hpre]
    by_cases he : i = j
    · subst he
      have hsIm_univ : sIm ⟨(i, i), hij⟩ = Set.univ := by simp [sIm]
      rw [hsIm_univ, Set.preimage_univ, Set.inter_univ, measure_univ, mul_one]
    · have hlt : i < j := lt_of_le_of_ne hij he
      exact (hsym' i j hlt).1.measure_inter_preimage_eq_mul _ _
        (hsRe_meas ⟨(i, j), hij⟩) (hsIm_meas ⟨(i, j), hij⟩)
  simp_rw [hfactor, Finset.prod_mul_distrib]
  -- Split `Fin N × Fin N` into upper (`p.1 ≤ p.2`) and strict lower (`p.2 < p.1`).
  let f : Fin N × Fin N → ℝ≥0∞ :=
    fun p ↦ if p ∈ S then P ((fun ω ↦ gueHCoord (H ω) p) ⁻¹' sets p) else 1
  have hprod_re :
      ∏ q : U, P ((fun ω ↦ (H ω q.1.1 q.1.2).re) ⁻¹' sRe q) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≤ p.2), f p := by
    refine Finset.prod_bij (fun (q : U) _ ↦ q.1) (fun q _ ↦ by simp [q.2])
      (fun q₁ _ q₂ _ h ↦ Subtype.ext h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩) ?_
    intro q _
    dsimp [sRe, f]
    split_ifs with hmem
    · congr 1; ext ω; simp [gueHCoord_def, q.2]
    · simp
  have hprod_im :
      ∏ q : U, P ((fun ω ↦ (H ω q.1.1 q.1.2).im) ⁻¹' sIm q) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1 ≤ p.2), f p := by
    have hsplit : ∏ q : U, P ((fun ω ↦ (H ω q.1.1 q.1.2).im) ⁻¹' sIm q) =
        ∏ q ∈ Finset.univ.filter (fun q : U ↦ q.1.1 < q.1.2),
          P ((fun ω ↦ (H ω q.1.1 q.1.2).im) ⁻¹' sIm q) := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun q _ hq ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have h1 : sIm q = Set.univ := by simp [sIm, hq]
      rw [h1, Set.preimage_univ, measure_univ]
    rw [hsplit]
    refine Finset.prod_bij (fun (q : U) _ ↦ (q.1.2, q.1.1))
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact not_le.mpr hq)
      (fun q₁ _ q₂ _ h ↦ Subtype.ext (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hlt : p.2 < p.1 := not_le.mp hp
        exact ⟨⟨(p.2, p.1), hlt.le⟩, by simp [hlt], Prod.ext rfl rfl⟩) ?_
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    dsimp [sIm, f]
    have hnot : ¬ q.1.2 ≤ q.1.1 := not_le.mpr hq
    split_ifs with h1 h2 h3
    · congr 1; ext ω; simp [gueHCoord_def, hnot]
    · exact absurd h1.2 h2
    · exact absurd ⟨hq, h3⟩ h1
    · simp
  rw [hprod_re, hprod_im, Finset.prod_filter_mul_prod_filter_not]
  dsimp [f]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1
  ext p; simp

/-- Law pushforward identity: the law of any complex Hermitian asymptotic Wigner matrix `H` equals
the pushforward of the product measure of its `N^2` real coordinates under `hermOfCoord`. -/
theorem map_eq_map_pi_hermOfCoord {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hsym : IsComplexHermitianEnsemble H P) :
    P.map H =
      (Measure.pi (fun p : Fin N × Fin N ↦ P.map (fun ω ↦ gueHCoord (H ω) p))).map hermOfCoord := by
  have hm : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j :=
    ((isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW).2.2.2.2.1
  have hind := iIndepFun_hermCoord hW hsym
  have hpi : P.map (fun ω p ↦ gueHCoord (H ω) p) =
      Measure.pi (fun p : Fin N × Fin N ↦ P.map (fun ω ↦ gueHCoord (H ω) p)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun p ↦ (measurable_gueHCoord hm p).aemeasurable)).mp hind
  have hmg : Measurable (fun ω (p : Fin N × Fin N) ↦ gueHCoord (H ω) p) :=
    measurable_pi_iff.mpr fun p ↦ measurable_gueHCoord hm p
  have hcomp : (hermOfCoord ∘ fun ω p ↦ gueHCoord (H ω) p) = H := by
    funext ω
    exact hermOfCoord_hermCoord (hW.isHermitian ω)
  rw [← hpi, Measure.map_map (measurable_hermOfCoord N) hmg, hcomp]

/-! ### Elementary 1D tail-moment and truncation inequalities -/

/-- Hard coordinate truncation at threshold `τ`: returns `x` if `|x| ≤ τ` and `0` otherwise. -/
def truncReal (τ x : ℝ) : ℝ := if |x| ≤ τ then x else 0

/-- Definitional unfolding of `truncReal`. -/
theorem truncReal_def (τ x : ℝ) : truncReal τ x = if |x| ≤ τ then x else 0 := by rfl

/-- `truncReal τ` is measurable. -/
theorem measurable_truncReal (τ : ℝ) : Measurable (truncReal τ) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const

/-- Pointwise bound `|truncReal τ x| ≤ τ` whenever `0 ≤ τ`. -/
theorem abs_truncReal_le {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) : |truncReal τ x| ≤ τ := by
  rw [truncReal_def]; split_ifs with h
  · exact h
  · simp [hτ]

/-- Pointwise bound `|truncReal τ x| ≤ |x|`. -/
theorem abs_truncReal_le_abs (τ x : ℝ) : |truncReal τ x| ≤ |x| := by
  rw [truncReal_def]; split_ifs
  · exact le_rfl
  · simp

/-- Monotonicity of moments under lowering exponent from `4 + ε` to `4 + min ε 1`. -/
theorem rpow_four_add_min_le {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : 0 ≤ x) :
    x ^ (4 + min ε 1) ≤ 1 + x ^ (4 + ε) := by
  by_cases hx1 : x ≤ 1
  · have hle : x ^ (4 + min ε 1) ≤ 1 :=
      Real.rpow_le_one hx hx1 (by positivity)
    linarith [Real.rpow_nonneg hx (4 + ε)]
  · push Not at hx1
    have hle : x ^ (4 + min ε 1) ≤ x ^ (4 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [min_le_left ε 1])
    linarith

/-- Markov's inequality for `|X|^r` (`0 < τ`, `0 < r`). -/
theorem prob_abs_gt_le_of_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hint : Integrable (fun ω ↦ |X ω| ^ r) P) :
    P.real {ω | τ < |X ω|} ≤ (∫ ω, |X ω| ^ r ∂P) / τ ^ r := by
  have hsub : {ω | τ < |X ω|} ⊆ {ω | τ ^ r ≤ |X ω| ^ r} := fun ω hω ↦
    Real.rpow_le_rpow hτ.le (le_of_lt hω) hr.le
  have hpos : 0 < τ ^ r := Real.rpow_pos_of_pos hτ r
  have h1 : τ ^ r * P.real {ω | τ ^ r ≤ |X ω| ^ r} ≤ ∫ ω, |X ω| ^ r ∂P :=
    mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) r) hint (τ ^ r)
  have hmono : P.real {ω | τ < |X ω|} ≤ P.real {ω | τ ^ r ≤ |X ω| ^ r} :=
    measureReal_mono hsub
  rw [le_div_iff₀ hpos]
  calc P.real {ω | τ < |X ω|} * τ ^ r
      = τ ^ r * P.real {ω | τ < |X ω|} := mul_comm _ _
    _ ≤ τ ^ r * P.real {ω | τ ^ r ≤ |X ω| ^ r} := mul_le_mul_of_nonneg_left hmono hpos.le
    _ ≤ ∫ ω, |X ω| ^ r ∂P := h1

/-- Tail `k`-th moment bound (`0 ≤ k ≤ r`, `0 < τ`) from an `r`-th moment. -/
theorem integral_indicator_gt_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {τ k r : ℝ} (hτ : 0 < τ) (_hk : 0 ≤ k) (hkr : k ≤ r)
    (hXm : Measurable X) (hint : Integrable (fun ω ↦ |X ω| ^ r) P) :
    ∫ ω, (if τ < |X ω| then |X ω| ^ k else 0) ∂P ≤ (∫ ω, |X ω| ^ r ∂P) / τ ^ (r - k) := by
  have hpos : 0 < τ ^ (r - k) := Real.rpow_pos_of_pos hτ (r - k)
  have hpw (ω : Ω) :
      (if τ < |X ω| then |X ω| ^ k else 0) ≤ |X ω| ^ r / τ ^ (r - k) := by
    split_ifs with h
    · rw [le_div_iff₀ hpos]
      have hxpos : 0 < |X ω| := hτ.trans h
      have h1 : τ ^ (r - k) ≤ |X ω| ^ (r - k) :=
        Real.rpow_le_rpow hτ.le h.le (sub_nonneg.mpr hkr)
      calc |X ω| ^ k * τ ^ (r - k)
          ≤ |X ω| ^ k * |X ω| ^ (r - k) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hxpos.le k)
        _ = |X ω| ^ (k + (r - k)) := (Real.rpow_add hxpos k (r - k)).symm
        _ = |X ω| ^ r := by ring_nf
    · exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) r) hpos.le
  have hXabs : Measurable fun ω ↦ |X ω| := continuous_abs.measurable.comp hXm
  have hmeas : Measurable (fun ω ↦ if τ < |X ω| then |X ω| ^ k else 0) :=
    Measurable.ite (measurableSet_lt measurable_const hXabs)
      (hXabs.pow_const k) measurable_const
  have hint_lhs : Integrable (fun ω ↦ if τ < |X ω| then |X ω| ^ k else 0) P :=
    (hint.div_const (τ ^ (r - k))).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg
          (by split_ifs <;> [exact Real.rpow_nonneg (abs_nonneg _) k; exact le_rfl])]
        exact hpw ω)
  calc ∫ ω, (if τ < |X ω| then |X ω| ^ k else 0) ∂P
      ≤ ∫ ω, |X ω| ^ r / τ ^ (r - k) ∂P :=
        integral_mono hint_lhs (hint.div_const _) hpw
    _ = (∫ ω, |X ω| ^ r ∂P) / τ ^ (r - k) := integral_div _ _

/-- Mean shift of `truncReal τ X` for a centered variable `X` (`∫ X = 0`, `1 ≤ r`). -/
theorem abs_integral_truncReal_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {τ r : ℝ} (hτ : 0 < τ) (hr : 1 ≤ r) (hXm : Measurable X)
    (hX1 : Integrable X P) (hX0 : ∫ ω, X ω ∂P = 0)
    (hint : Integrable (fun ω ↦ |X ω| ^ r) P) :
    |∫ ω, truncReal τ (X ω) ∂P| ≤ (∫ ω, |X ω| ^ r ∂P) / τ ^ (r - 1) := by
  have hXabs : Measurable fun ω ↦ |X ω| := continuous_abs.measurable.comp hXm
  have htail_meas : Measurable (fun ω ↦ if τ < |X ω| then X ω else 0) :=
    Measurable.ite (measurableSet_lt measurable_const hXabs) hXm measurable_const
  have htail_int : Integrable (fun ω ↦ if τ < |X ω| then X ω else 0) P :=
    hX1.norm.mono' htail_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      split_ifs <;> simp)
  have hsplit : (fun ω ↦ truncReal τ (X ω)) =
      fun ω ↦ X ω - (if τ < |X ω| then X ω else 0) := by
    funext ω; rw [truncReal_def]; split_ifs with h1 h2 h3
    · exact absurd h2 (not_lt.mpr h1)
    · ring
    · ring
    · exact absurd (le_of_not_gt h3) h1
  rw [hsplit, integral_sub hX1 htail_int, hX0, zero_sub, abs_neg]
  calc |∫ ω, (if τ < |X ω| then X ω else 0) ∂P|
      ≤ ∫ ω, |if τ < |X ω| then X ω else 0| ∂P := abs_integral_le_integral_abs
    _ = ∫ ω, (if τ < |X ω| then |X ω| ^ (1 : ℝ) else 0) ∂P := by
        congr 1; funext ω; split_ifs <;> simp
    _ ≤ (∫ ω, |X ω| ^ r ∂P) / τ ^ (r - 1) :=
        integral_indicator_gt_rpow_le hτ zero_le_one hr hXm hint

/-- Variance drop of `truncReal τ X` (`2 ≤ r`). -/
theorem integral_truncReal_sq_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {τ r : ℝ} (hτ : 0 < τ) (hr : 2 ≤ r) (hXm : Measurable X)
    (hX2 : Integrable (fun ω ↦ X ω ^ 2) P)
    (hint : Integrable (fun ω ↦ |X ω| ^ r) P) :
    0 ≤ (∫ ω, X ω ^ 2 ∂P) - (∫ ω, truncReal τ (X ω) ^ 2 ∂P) ∧
    (∫ ω, X ω ^ 2 ∂P) - (∫ ω, truncReal τ (X ω) ^ 2 ∂P) ≤
      (∫ ω, |X ω| ^ r ∂P) / τ ^ (r - 2) := by
  have htrunc_int : Integrable (fun ω ↦ truncReal τ (X ω) ^ 2) P :=
    hX2.mono' ((measurable_truncReal τ).comp hXm |>.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (truncReal τ (X ω)), ← sq_abs (X ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncReal_le_abs τ (X ω)) 2)
  rw [← integral_sub hX2 htrunc_int]
  have hdiff : (fun ω ↦ X ω ^ 2 - truncReal τ (X ω) ^ 2) =
      fun ω ↦ if τ < |X ω| then |X ω| ^ (2 : ℝ) else 0 := by
    funext ω; rw [truncReal_def]; split_ifs with h1 h2 h3
    · exact absurd h2 (not_lt.mpr h1)
    · ring
    · simp [sq_abs]
    · exact absurd (le_of_not_gt h3) h1
  rw [hdiff]
  refine ⟨integral_nonneg fun ω ↦ by split_ifs <;> positivity,
    integral_indicator_gt_rpow_le hτ (by norm_num) hr hXm hint⟩

/-- Real-coordinate `4 + min ε 1` moment bound deduced from the `4 + ε` complex entry moment. -/
theorem integral_abs_hermCoord_rpow_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) (p : Fin N × Fin N) :
    Integrable (fun ω ↦ |gueHCoord (H ω) p| ^ (4 + min ε 1)) P ∧
    ∫ ω, |gueHCoord (H ω) p| ^ (4 + min ε 1) ∂P ≤
      (M + 1) * (N : ℝ) ^ (-(4 + min ε 1) / 2) := by
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  let i : Fin N := if p.1 ≤ p.2 then p.1 else p.2
  let j : Fin N := if p.1 ≤ p.2 then p.2 else p.1
  have hbound (ω : Ω) : |gueHCoord (H ω) p| ≤ ‖H ω i j‖ := by
    rw [gueHCoord_def]; dsimp only [i, j]; split_ifs
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  have hscale (ω : Ω) :
      ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ = Real.sqrt N * ‖H ω i j‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqpos.le]
  have hint_big : Integrable (fun ω ↦ ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε)) P := by
    have hp_pos : (0 : ℝ) < 4 + ε := by linarith
    have h1 := (hmem i j).integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp_pos.le] using h1
  have hmeas_c : Measurable (fun ω ↦ gueHCoord (H ω) p) :=
    measurable_gueHCoord ((isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW).2.2.2.2.1 p
  have hpw (ω : Ω) :
      |gueHCoord (H ω) p| ^ (4 + ε₀) ≤
        (1 + ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε)) * (N : ℝ) ^ (-(4 + ε₀) / 2) := by
    have hpow_eq : (Real.sqrt N) ^ (-(4 + ε₀)) = (N : ℝ) ^ (-(4 + ε₀) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 1; ring
    have h1 : |gueHCoord (H ω) p| ≤ (Real.sqrt N)⁻¹ * ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ := by
      rw [hscale, inv_mul_cancel_left₀ hsqpos.ne']; exact hbound ω
    calc |gueHCoord (H ω) p| ^ (4 + ε₀)
        ≤ ((Real.sqrt N)⁻¹ * ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖) ^ (4 + ε₀) :=
          Real.rpow_le_rpow (abs_nonneg _) h1 (by positivity)
      _ = (Real.sqrt N)⁻¹ ^ (4 + ε₀) * ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε₀) :=
          Real.mul_rpow (inv_nonneg.mpr hsqpos.le) (norm_nonneg _)
      _ = (N : ℝ) ^ (-(4 + ε₀) / 2) * ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε₀) := by
          rw [Real.inv_rpow hsqpos.le, ← Real.rpow_neg hsqpos.le, hpow_eq]
      _ ≤ (N : ℝ) ^ (-(4 + ε₀) / 2) * (1 + ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε)) :=
          mul_le_mul_of_nonneg_left (rpow_four_add_min_le hε (norm_nonneg _))
            (Real.rpow_nonneg hNpos.le _)
      _ = (1 + ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε)) * (N : ℝ) ^ (-(4 + ε₀) / 2) :=
          mul_comm _ _
  have hint_dom : Integrable (fun ω ↦
      (1 + ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε)) * (N : ℝ) ^ (-(4 + ε₀) / 2)) P :=
    ((integrable_const (1 : ℝ)).add hint_big).mul_const _
  have hint_c : Integrable (fun ω ↦ |gueHCoord (H ω) p| ^ (4 + ε₀)) P :=
    hint_dom.mono'
      ((continuous_abs.measurable.comp hmeas_c).pow_const (4 + ε₀)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact hpw ω)
  refine ⟨hint_c, ?_⟩
  calc ∫ ω, |gueHCoord (H ω) p| ^ (4 + ε₀) ∂P
      ≤ ∫ ω, (1 + ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε)) *
          (N : ℝ) ^ (-(4 + ε₀) / 2) ∂P := integral_mono hint_c hint_dom hpw
    _ = (∫ ω, (1 + ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε)) ∂P) *
          (N : ℝ) ^ (-(4 + ε₀) / 2) := integral_mul_const _ _
    _ = (1 + ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P) *
          (N : ℝ) ^ (-(4 + ε₀) / 2) := by
        rw [integral_add (integrable_const _) hint_big, integral_const]; simp
    _ ≤ (M + 1) * (N : ℝ) ^ (-(4 + ε₀) / 2) :=
        mul_le_mul_of_nonneg_right (by linarith [hmom i j]) (Real.rpow_nonneg hNpos.le _)

/-! ### Stage 1 truncation and recentering (`H → H₁ → H₂`) -/

/-- Stage 1 off-diagonal truncation exponent `γ = ε₀ / (4 (4 + ε₀))`. -/
def stage1OffExp (ε : ℝ) : ℝ := min ε 1 / (4 * (4 + min ε 1))

/-- Definitional expansion of `stage1OffExp`. -/
theorem stage1OffExp_def (ε : ℝ) : stage1OffExp ε = min ε 1 / (4 * (4 + min ε 1)) := by rfl

/-- Stage 1 diagonal truncation exponent `1/4 + ε₀ / (8 (4 + ε₀))`. -/
def stage1DiagExp (ε : ℝ) : ℝ := 1 / 4 + min ε 1 / (8 * (4 + min ε 1))

/-- Definitional expansion of `stage1DiagExp`. -/
theorem stage1DiagExp_def (ε : ℝ) :
    stage1DiagExp ε = 1 / 4 + min ε 1 / (8 * (4 + min ε 1)) := by rfl

/-- Coordinatewise Stage 1 truncation threshold `τ₁(p)`. -/
def stage1Cutoff (N : ℕ) (ε : ℝ) (p : Fin N × Fin N) : ℝ :=
  if p.1 = p.2 then (N : ℝ) ^ (-stage1DiagExp ε) else (N : ℝ) ^ (-stage1OffExp ε)

/-- Definitional expansion of `stage1Cutoff`. -/
theorem stage1Cutoff_def (N : ℕ) (ε : ℝ) (p : Fin N × Fin N) :
    stage1Cutoff N ε p =
      if p.1 = p.2 then (N : ℝ) ^ (-stage1DiagExp ε) else (N : ℝ) ^ (-stage1OffExp ε) := by rfl

/-- Coordinatewise truncation map on `Fin N × Fin N → ℝ`. -/
def gueTCoord {N : ℕ} (τ : Fin N × Fin N → ℝ) (g : Fin N × Fin N → ℝ)
    (p : Fin N × Fin N) : ℝ :=
  truncReal (τ p) (g p)

/-- Definitional expansion of `gueTCoord`. -/
theorem gueTCoord_def {N : ℕ} (τ : Fin N × Fin N → ℝ) (g : Fin N × Fin N → ℝ)
    (p : Fin N × Fin N) : gueTCoord τ g p = truncReal (τ p) (g p) := by rfl

/-- Stage 1 coordinatewise truncated Hermitian matrix `H₁`. -/
def truncStage1 {Ω : Type*} {N : ℕ} (ε : ℝ) (H : Ω → Matrix (Fin N) (Fin N) ℂ) (ω : Ω) :
    Matrix (Fin N) (Fin N) ℂ :=
  hermOfCoord (gueTCoord (stage1Cutoff N ε) (gueHCoord (H ω)))

/-- Definitional expansion of `truncStage1`. -/
theorem truncStage1_def {Ω : Type*} {N : ℕ} (ε : ℝ) (H : Ω → Matrix (Fin N) (Fin N) ℂ) (ω : Ω) :
    truncStage1 ε H ω = hermOfCoord (gueTCoord (stage1Cutoff N ε) (gueHCoord (H ω))) := by rfl

/-- Coordinatewise mean of Stage 1 truncated matrix `H₁`. -/
def stage1MeanCoord {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (ε : ℝ) (P : Measure Ω)
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N) : ℝ :=
  ∫ ω, truncReal (stage1Cutoff N ε p) (gueHCoord (H ω) p) ∂P

/-- Definitional expansion of `stage1MeanCoord`. -/
theorem stage1MeanCoord_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (ε : ℝ) (P : Measure Ω)
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N) :
    stage1MeanCoord ε P H p = ∫ ω, truncReal (stage1Cutoff N ε p) (gueHCoord (H ω) p) ∂P := by rfl

/-- Mean matrix of Stage 1 truncated matrix `H₁`. -/
def stage1Mean {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (ε : ℝ) (P : Measure Ω)
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  hermOfCoord (stage1MeanCoord ε P H)

/-- Definitional expansion of `stage1Mean`. -/
theorem stage1Mean_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (ε : ℝ) (P : Measure Ω)
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) :
    stage1Mean ε P H = hermOfCoord (stage1MeanCoord ε P H) := by rfl

/-- Centered Stage 1 truncated Hermitian matrix `H₂ = H₁ - E[H₁]`. -/
def centeredStage1 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (ε : ℝ) (P : Measure Ω)
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (ω : Ω) : Matrix (Fin N) (Fin N) ℂ :=
  truncStage1 ε H ω - stage1Mean ε P H

/-- Definitional expansion of `centeredStage1`. -/
theorem centeredStage1_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (ε : ℝ) (P : Measure Ω)
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (ω : Ω) :
    centeredStage1 ε P H ω = truncStage1 ε H ω - stage1Mean ε P H := by rfl

/-- `truncStage1` is pointwise Hermitian. -/
theorem isHermitian_truncStage1 {Ω : Type*} {N : ℕ} (ε : ℝ)
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (ω : Ω) :
    (truncStage1 ε H ω).IsHermitian :=
  isHermitian_hermOfCoord _

/-- `centeredStage1` is pointwise Hermitian. -/
theorem isHermitian_centeredStage1 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (ε : ℝ)
    (P : Measure Ω) (H : Ω → Matrix (Fin N) (Fin N) ℂ) (ω : Ω) :
    (centeredStage1 ε P H ω).IsHermitian := by
  rw [centeredStage1, truncStage1, stage1Mean, ← hermOfCoord_sub]
  exact isHermitian_hermOfCoord _

/-- Stage 1 truncation agrees with `H` except on an event of probability `≤ 2 (M + 1) N^{-ε₀/8}`. -/
theorem prob_ne_truncStage1_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) :
    P.real {ω | H ω ≠ truncStage1 ε H ω} ≤ 2 * (M + 1) * (N : ℝ) ^ (-(min ε 1) / 8) := by
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hsub : {ω | H ω ≠ truncStage1 ε H ω} ⊆
      ⋃ p : Fin N × Fin N, {ω | stage1Cutoff N ε p < |gueHCoord (H ω) p|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    apply hω
    have hcoord : gueTCoord (stage1Cutoff N ε) (gueHCoord (H ω)) = gueHCoord (H ω) := by
      funext p; rw [gueTCoord, truncReal_def, ite_eq_left (hnot p)]
    rw [truncStage1, hcoord, hermOfCoord_hermCoord (hW.isHermitian ω)]
  have hle_sum : P.real {ω | H ω ≠ truncStage1 ε H ω} ≤
      ∑ p : Fin N × Fin N, P.real {ω | stage1Cutoff N ε p < |gueHCoord (H ω) p|} := by
    calc P.real {ω | H ω ≠ truncStage1 ε H ω}
        ≤ P.real (⋃ p : Fin N × Fin N, {ω | stage1Cutoff N ε p < |gueHCoord (H ω) p|}) :=
          measureReal_mono hsub
      _ ≤ ∑ p : Fin N × Fin N, P.real {ω | stage1Cutoff N ε p < |gueHCoord (H ω) p|} := by
          simpa [Finset.mem_univ] using
            measureReal_biUnion_finset_le (Finset.univ : Finset (Fin N × Fin N))
              (fun p ↦ {ω | stage1Cutoff N ε p < |gueHCoord (H ω) p|})
  have hterm (p : Fin N × Fin N) :
      P.real {ω | stage1Cutoff N ε p < |gueHCoord (H ω) p|} ≤
        if p.1 = p.2 then (M + 1) * (N : ℝ) ^ (-1 - ε₀ / 8)
        else (M + 1) * (N : ℝ) ^ (-2 - ε₀ / 4) := by
    have hcut_pos : 0 < stage1Cutoff N ε p := by
      rw [stage1Cutoff]; split_ifs <;> exact Real.rpow_pos_of_pos hNpos _
    have ⟨hint, hmom_c⟩ := integral_abs_hermCoord_rpow_le hN hε hW hmem hmom p
    have hmk := prob_abs_gt_le_of_rpow hcut_pos (by positivity : (0 : ℝ) < 4 + ε₀) hint
    have hstep : P.real {ω | stage1Cutoff N ε p < |gueHCoord (H ω) p|} ≤
        ((M + 1) * (N : ℝ) ^ (-(4 + ε₀) / 2)) / (stage1Cutoff N ε p) ^ (4 + ε₀) :=
      hmk.trans (div_le_div_of_nonneg_right hmom_c (Real.rpow_pos_of_pos hcut_pos _).le)
    refine hstep.trans_eq ?_
    rw [stage1Cutoff]; split_ifs
    · rw [← Real.rpow_mul hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le, mul_assoc,
        ← Real.rpow_add hNpos]
      congr 2
      have h4 : (4 + ε₀) ≠ 0 := by linarith
      unfold stage1DiagExp
      change -(4 + ε₀) / 2 + -(-(1 / 4 + ε₀ / (8 * (4 + ε₀))) * (4 + ε₀)) = -1 - ε₀ / 8
      field_simp [h4]; ring
    · rw [← Real.rpow_mul hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le, mul_assoc,
        ← Real.rpow_add hNpos]
      congr 2
      have h4 : (4 + ε₀) ≠ 0 := by linarith
      unfold stage1OffExp
      change -(4 + ε₀) / 2 + -(-(ε₀ / (4 * (4 + ε₀))) * (4 + ε₀)) = -2 - ε₀ / 4
      field_simp [h4]; ring
  have hsum_le :
      ∑ p : Fin N × Fin N, P.real {ω | stage1Cutoff N ε p < |gueHCoord (H ω) p|} ≤
        ∑ p : Fin N × Fin N, (if p.1 = p.2 then (M + 1) * (N : ℝ) ^ (-1 - ε₀ / 8)
          else (M + 1) * (N : ℝ) ^ (-2 - ε₀ / 4)) :=
    Finset.sum_le_sum fun p _ ↦ hterm p
  have hdiag_card : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2)).card = N := by
    have hbij : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2)) =
        Finset.univ.image (fun i : Fin N ↦ (i, i)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h), Finset.card_fin]
  have hoff_card : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)).card ≤ N * N := by
    calc (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)).card
        ≤ (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_filter_le _ _
      _ = N * N := by simp
  have hcalc :
      ∑ p : Fin N × Fin N, (if p.1 = p.2 then (M + 1) * (N : ℝ) ^ (-1 - ε₀ / 8)
        else (M + 1) * (N : ℝ) ^ (-2 - ε₀ / 4)) ≤ 2 * (M + 1) * (N : ℝ) ^ (-ε₀ / 8) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hdiag_card, nsmul_eq_mul, nsmul_eq_mul]
    have h1 : (N : ℝ) * ((M + 1) * (N : ℝ) ^ (-1 - ε₀ / 8)) =
        (M + 1) * (N : ℝ) ^ (-ε₀ / 8) := by
      rw [mul_left_comm, ← Real.rpow_one_add' hNpos.le (by linarith : (1 : ℝ) + (-1 - ε₀ / 8) ≠ 0)]
      congr 2; ring
    have h2 : ((Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1 = p.2)).card : ℝ) *
        ((M + 1) * (N : ℝ) ^ (-2 - ε₀ / 4)) ≤ (M + 1) * (N : ℝ) ^ (-ε₀ / 8) := by
      have hc : ((Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1 = p.2)).card : ℝ) ≤
          (N : ℝ) ^ (2 : ℝ) := by
        have h' : ((Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)).card : ℝ) ≤
            ((N * N : ℕ) : ℝ) := Nat.cast_le.mpr hoff_card
        simpa [Real.rpow_two, sq] using h'
      calc _ ≤ (N : ℝ) ^ (2 : ℝ) * ((M + 1) * (N : ℝ) ^ (-2 - ε₀ / 4)) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (M + 1) * ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-2 - ε₀ / 4)) := by ring
        _ = (M + 1) * (N : ℝ) ^ (-ε₀ / 4) := by
            rw [← Real.rpow_add hNpos]; congr 2; ring
        _ ≤ (M + 1) * (N : ℝ) ^ (-ε₀ / 8) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
              (by positivity)
    linarith
  exact hle_sum.trans (hsum_le.trans hcalc)

/-- Pointwise bound on `stage1MeanCoord`: `≤ (M + 1) N^{-5/4 - ε₀/8}` on the diagonal and
`≤ (M + 1) N^{-2 - ε₀/4}` off the diagonal. -/
theorem abs_stage1MeanCoord_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) (p : Fin N × Fin N) :
    |stage1MeanCoord ε P H p| ≤
      if p.1 = p.2 then (M + 1) * (N : ℝ) ^ (-(5 : ℝ) / 4 - (min ε 1) / 8)
      else (M + 1) * (N : ℝ) ^ (-(2 : ℝ) - (min ε 1) / 4) := by
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hcut_pos : 0 < stage1Cutoff N ε p := by
    rw [stage1Cutoff]; split_ifs <;> exact Real.rpow_pos_of_pos hNpos _
  have hW' := (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hXm : Measurable (fun ω ↦ gueHCoord (H ω) p) := measurable_gueHCoord hW'.2.2.2.2.1 p
  have h2 : ∀ i j, Integrable (fun ω ↦ H ω i j) P :=
    fun i j ↦ (hW'.2.2.2.2.2.2.1 i j).integrable one_le_two
  have hX1 : Integrable (fun ω ↦ gueHCoord (H ω) p) P := by
    unfold gueHCoord; split_ifs
    · exact Complex.reCLM.integrable_comp (h2 p.1 p.2)
    · exact Complex.imCLM.integrable_comp (h2 p.2 p.1)
  have hX0 : ∫ ω, gueHCoord (H ω) p ∂P = 0 := by
    have hz : ∀ i j, ∫ ω, H ω i j ∂P = 0 := hW'.2.2.2.2.2.2.2.1
    unfold gueHCoord; split_ifs
    · rw [show (fun ω ↦ (H ω p.1 p.2).re) = fun ω ↦ Complex.reCLM (H ω p.1 p.2) from rfl,
        Complex.reCLM.integral_comp_comm (h2 p.1 p.2), hz p.1 p.2, map_zero]
    · rw [show (fun ω ↦ (H ω p.2 p.1).im) = fun ω ↦ Complex.imCLM (H ω p.2 p.1) from rfl,
        Complex.imCLM.integral_comp_comm (h2 p.2 p.1), hz p.2 p.1, map_zero]
  have ⟨hint, hmom_c⟩ := integral_abs_hermCoord_rpow_le hN hε hW hmem hmom p
  have h1 := abs_integral_truncReal_le hcut_pos (by linarith : (1 : ℝ) ≤ 4 + ε₀) hXm hX1 hX0 hint
  have hstep : |stage1MeanCoord ε P H p| ≤
      ((M + 1) * (N : ℝ) ^ (-(4 + ε₀) / 2)) / (stage1Cutoff N ε p) ^ (4 + ε₀ - 1) :=
    h1.trans (div_le_div_of_nonneg_right hmom_c (Real.rpow_pos_of_pos hcut_pos _).le)
  refine hstep.trans ?_
  rw [stage1Cutoff]; split_ifs
  · rw [← Real.rpow_mul hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le, mul_assoc,
      ← Real.rpow_add hNpos]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity)
    have h4 : (0 : ℝ) < 4 + ε₀ := by linarith
    unfold stage1DiagExp
    change -(4 + ε₀) / 2 + -(-(1 / 4 + ε₀ / (8 * (4 + ε₀))) * (4 + ε₀ - 1)) ≤ -5 / 4 - ε₀ / 8
    have hfrac : ε₀ / (8 * (4 + ε₀)) * (4 + ε₀ - 1) ≤ ε₀ / 8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  · rw [← Real.rpow_mul hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le, mul_assoc,
      ← Real.rpow_add hNpos]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity)
    have h4 : (0 : ℝ) < 4 + ε₀ := by linarith
    unfold stage1OffExp
    change -(4 + ε₀) / 2 + -(-(ε₀ / (4 * (4 + ε₀))) * (4 + ε₀ - 1)) ≤ -2 - ε₀ / 4
    have hfrac : ε₀ / (4 * (4 + ε₀)) * (4 + ε₀ - 1) ≤ ε₀ / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

/-- Frobenius-squared norm bound on the Stage 1 mean shift `stage1Mean`. -/
theorem frobenius_stage1Mean_sq_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) :
    ∑ i : Fin N, ∑ j : Fin N, ‖stage1Mean ε P H i j‖ ^ 2 ≤
      3 * (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 2 - (min ε 1) / 4) := by
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hmean := abs_stage1MeanCoord_le hN hε hM hW hmem hmom
  have hentry (i j : Fin N) :
      ‖stage1Mean ε P H i j‖ ^ 2 ≤
        if i = j then (M + 1) ^ 2 * (N : ℝ) ^ (-(5 : ℝ) / 2 - ε₀ / 4)
        else 2 * (M + 1) ^ 2 * (N : ℝ) ^ (-(4 : ℝ) - ε₀ / 2) := by
    rw [stage1Mean, norm_sq_hermOfCoord_apply]
    split_ifs with hij
    · subst hij
      have h1 := hmean (i, i)
      simp only [↓reduceIte] at h1
      have hsq : stage1MeanCoord ε P H (i, i) ^ 2 ≤
          ((M + 1) * (N : ℝ) ^ (-(5 : ℝ) / 4 - ε₀ / 8)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      refine hsq.trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
      congr 2; push_cast; ring
    · have h1 := hmean (i, j)
      have h2 := hmean (j, i)
      simp only [hij, Ne.symm hij, ↓reduceIte] at h1 h2
      have hsq1 : stage1MeanCoord ε P H (i, j) ^ 2 ≤
          (M + 1) ^ 2 * (N : ℝ) ^ (-(4 : ℝ) - ε₀ / 2) := by
        calc stage1MeanCoord ε P H (i, j) ^ 2
            ≤ ((M + 1) * (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 4)) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = (M + 1) ^ 2 * (N : ℝ) ^ (-(4 : ℝ) - ε₀ / 2) := by
              rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
              congr 2; push_cast; ring
      have hsq2 : stage1MeanCoord ε P H (j, i) ^ 2 ≤
          (M + 1) ^ 2 * (N : ℝ) ^ (-(4 : ℝ) - ε₀ / 2) := by
        calc stage1MeanCoord ε P H (j, i) ^ 2
            ≤ ((M + 1) * (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 4)) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
          _ = (M + 1) ^ 2 * (N : ℝ) ^ (-(4 : ℝ) - ε₀ / 2) := by
              rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
              congr 2; push_cast; ring
      linarith
  have hsum_le : ∑ i : Fin N, ∑ j : Fin N, ‖stage1Mean ε P H i j‖ ^ 2 ≤
      ∑ i : Fin N, ∑ j : Fin N,
        (if i = j then (M + 1) ^ 2 * (N : ℝ) ^ (-(5 : ℝ) / 2 - ε₀ / 4)
        else 2 * (M + 1) ^ 2 * (N : ℝ) ^ (-(4 : ℝ) - ε₀ / 2)) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
  refine hsum_le.trans ?_
  have hrow (i : Fin N) :
      ∑ j : Fin N, (if i = j then (M + 1) ^ 2 * (N : ℝ) ^ (-(5 : ℝ) / 2 - ε₀ / 4)
        else 2 * (M + 1) ^ 2 * (N : ℝ) ^ (-(4 : ℝ) - ε₀ / 2)) ≤
        (M + 1) ^ 2 * (N : ℝ) ^ (-(5 : ℝ) / 2 - ε₀ / 4) +
          (N : ℝ) * (2 * (M + 1) ^ 2 * (N : ℝ) ^ (-(4 : ℝ) - ε₀ / 2)) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 : (Finset.univ.filter (fun j : Fin N ↦ i = j)).card = 1 := by
      have : Finset.univ.filter (fun j : Fin N ↦ i = j) = {i} := by ext j; simp [eq_comm]
      rw [this, Finset.card_singleton]
    have h2 : ((Finset.univ.filter (fun j : Fin N ↦ ¬ i = j)).card : ℝ) ≤ N := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun j ↦ ¬ i = j)
      simpa using (Nat.cast_le (α := ℝ)).mpr this
    rw [h1, Nat.cast_one, one_mul]
    gcongr
  calc ∑ i : Fin N, ∑ j : Fin N, _
      ≤ ∑ _i : Fin N, ((M + 1) ^ 2 * (N : ℝ) ^ (-(5 : ℝ) / 2 - ε₀ / 4) +
          (N : ℝ) * (2 * (M + 1) ^ 2 * (N : ℝ) ^ (-(4 : ℝ) - ε₀ / 2))) :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (N : ℝ) * ((M + 1) ^ 2 * (N : ℝ) ^ (-(5 : ℝ) / 2 - ε₀ / 4)) +
          (N : ℝ) ^ (2 : ℝ) * (2 * (M + 1) ^ 2 * (N : ℝ) ^ (-(4 : ℝ) - ε₀ / 2)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_add, Real.rpow_two, sq]; ring
    _ = (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 2 - ε₀ / 4) +
          2 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 2) := by
        have ha : (N : ℝ) * (N : ℝ) ^ (-(5 : ℝ) / 2 - ε₀ / 4) =
            (N : ℝ) ^ (-(3 : ℝ) / 2 - ε₀ / 4) := by
          rw [← Real.rpow_one_add' hNpos.le (by linarith)]; congr 1; ring
        have hb : (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(4 : ℝ) - ε₀ / 2) =
            (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 2) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
        linear_combination (M + 1) ^ 2 * ha + 2 * (M + 1) ^ 2 * hb
    _ ≤ 3 * (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 2 - ε₀ / 4) := by
        have hle : (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 2) ≤ (N : ℝ) ^ (-(3 : ℝ) / 2 - ε₀ / 4) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        nlinarith [sq_nonneg (M + 1)]

/-- Deterministic Hoffman--Wielandt bound: recentering `truncStage1` to `centeredStage1` moves
every eigenvalue by at most `2 (M + 1) N^{-3/4 - ε₀/8} ≪ N^{-2/3}`. -/
theorem abs_eigenvalues₀_truncStage1_sub_centeredStage1_le {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    [IsProbabilityMeasure P] {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) (ω : Ω)
    (k : Fin (Fintype.card (Fin N))) :
    |(isHermitian_truncStage1 ε H ω).eigenvalues₀ k -
        (isHermitian_centeredStage1 ε P H ω).eigenvalues₀ k| ≤
      2 * (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 4 - (min ε 1) / 8) := by
  set ε₀ := min ε 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hhw := (isHermitian_truncStage1 ε H ω).sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq
    (isHermitian_centeredStage1 ε P H ω)
  have hsub_eq : truncStage1 ε H ω - centeredStage1 ε P H ω = stage1Mean ε P H := by
    rw [centeredStage1, sub_sub_cancel]
  rw [hsub_eq] at hhw
  have hsq_k : ((isHermitian_truncStage1 ε H ω).eigenvalues₀ k -
      (isHermitian_centeredStage1 ε P H ω).eigenvalues₀ k) ^ 2 ≤
      4 * (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 2 - ε₀ / 4) := by
    have h1 : ((isHermitian_truncStage1 ε H ω).eigenvalues₀ k -
        (isHermitian_centeredStage1 ε P H ω).eigenvalues₀ k) ^ 2 ≤
        ∑ i : Fin (Fintype.card (Fin N)),
          ((isHermitian_truncStage1 ε H ω).eigenvalues₀ i -
            (isHermitian_centeredStage1 ε P H ω).eigenvalues₀ i) ^ 2 :=
      Finset.single_le_sum
        (f := fun i : Fin (Fintype.card (Fin N)) ↦
          ((isHermitian_truncStage1 ε H ω).eigenvalues₀ i -
            (isHermitian_centeredStage1 ε P H ω).eigenvalues₀ i) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have h2 : ∑ i : Fin N, ∑ j : Fin N, ‖stage1Mean ε P H i j‖ ^ 2 ≤
        3 * (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 2 - ε₀ / 4) :=
      frobenius_stage1Mean_sq_le hN hε hM hW hmem hmom
    have hnorm : ‖stage1Mean ε P H‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, ‖stage1Mean ε P H i j‖ ^ 2 := by
      have hnn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, ‖stage1Mean ε P H i j‖ ^ (2 : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
    have h3 : ((isHermitian_truncStage1 ε H ω).eigenvalues₀ k -
        (isHermitian_centeredStage1 ε P H ω).eigenvalues₀ k) ^ 2 ≤
        3 * (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 2 - ε₀ / 4) := by
      calc _ ≤ ‖stage1Mean ε P H‖ ^ 2 := h1.trans hhw
        _ = ∑ i : Fin N, ∑ j : Fin N, ‖stage1Mean ε P H i j‖ ^ 2 := hnorm
        _ ≤ 3 * (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 2 - ε₀ / 4) := h2
    have hpos : 0 ≤ (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 2 - ε₀ / 4) := by positivity
    linarith
  have hrhs : (2 * (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 4 - ε₀ / 8)) ^ 2 =
      4 * (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 2 - ε₀ / 4) := by
    rw [mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
    congr 2; push_cast; ring
  rw [← hrhs, ← sq_abs] at hsq_k
  exact le_of_sq_le_sq hsq_k (by positivity)

/-! ### Exact finite-mixture decomposition of product measures -/

/-- Tail probability `μ.real {x | τ < |x|}` of a real measure `μ` at threshold `τ`. -/
def tailProb (μ : Measure ℝ) (τ : ℝ) : ℝ := μ.real {x | τ < |x|}

/-- Conditional small-entry measure on `|x| ≤ τ` (or `dirac 0` if `tailProb μ τ = 1`). -/
def smallCond (μ : Measure ℝ) (τ : ℝ) : Measure ℝ :=
  if tailProb μ τ < 1 then
    (ENNReal.ofReal (1 - tailProb μ τ))⁻¹ • μ.restrict {x | |x| ≤ τ}
  else Measure.dirac 0

/-- Conditional large-entry measure on `|x| > τ` (or `dirac 0` if `tailProb μ τ = 0`). -/
def largeCond (μ : Measure ℝ) (τ : ℝ) : Measure ℝ :=
  if 0 < tailProb μ τ then
    (ENNReal.ofReal (tailProb μ τ))⁻¹ • μ.restrict {x | τ < |x|}
  else Measure.dirac 0

/-- `tailProb μ τ ∈ [0, 1]` for any probability measure `μ`. -/
theorem tailProb_mem_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : ℝ) :
    tailProb μ τ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, by
    rw [tailProb, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩

/-- `smallCond μ τ` is a probability measure. -/
theorem isProbabilityMeasure_smallCond (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : ℝ) :
    IsProbabilityMeasure (smallCond μ τ) := by
  constructor
  unfold smallCond
  split_ifs with hp
  · have hmeas : MeasurableSet {x : ℝ | |x| ≤ τ} :=
      measurableSet_le continuous_abs.measurable measurable_const
    have hcomp : {x : ℝ | |x| ≤ τ}ᶜ = {x : ℝ | τ < |x|} := by ext x; simp
    have hle : 0 < 1 - tailProb μ τ := sub_pos.mpr hp
    have hval : μ {x : ℝ | |x| ≤ τ} = ENNReal.ofReal (1 - tailProb μ τ) := by
      have h1 : μ {x : ℝ | |x| ≤ τ} + μ {x : ℝ | τ < |x|} = 1 := by
        rw [← hcomp, measure_add_measure_compl hmeas, measure_univ]
      have hfin : μ {x : ℝ | τ < |x|} ≠ ⊤ := measure_ne_top _ _
      have hfin2 : μ {x : ℝ | |x| ≤ τ} ≠ ⊤ := measure_ne_top _ _
      have hreal : (μ {x : ℝ | |x| ≤ τ}).toReal + tailProb μ τ = 1 := by
        rw [tailProb, measureReal_def, ← ENNReal.toReal_add hfin2 hfin, h1, ENNReal.toReal_one]
      rw [← ENNReal.ofReal_toReal hfin2]; congr 1; linarith
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hval]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hle).ne' ENNReal.ofReal_ne_top
  · simp

/-- `largeCond μ τ` is a probability measure. -/
theorem isProbabilityMeasure_largeCond (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : ℝ) :
    IsProbabilityMeasure (largeCond μ τ) := by
  constructor
  unfold largeCond
  split_ifs with hp
  · have hfin : μ {x : ℝ | τ < |x|} ≠ ⊤ := measure_ne_top _ _
    have hval : μ {x : ℝ | τ < |x|} = ENNReal.ofReal (tailProb μ τ) := by
      rw [tailProb, measureReal_def, ENNReal.ofReal_toReal hfin]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hval]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  · simp

/-- Exact convex decomposition `μ = (1 - p) • smallCond μ τ + p • largeCond μ τ`. -/
theorem measure_eq_convex_smallCond_largeCond (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : ℝ) :
    μ = ENNReal.ofReal (1 - tailProb μ τ) • smallCond μ τ +
      ENNReal.ofReal (tailProb μ τ) • largeCond μ τ := by
  have hmeas_le : MeasurableSet {x : ℝ | |x| ≤ τ} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hcomp : {x : ℝ | |x| ≤ τ}ᶜ = {x : ℝ | τ < |x|} := by ext x; simp
  have hp_mem := tailProb_mem_Icc μ τ
  have h1 : ENNReal.ofReal (1 - tailProb μ τ) • smallCond μ τ = μ.restrict {x | |x| ≤ τ} := by
    unfold smallCond
    split_ifs with hp
    · rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp)).ne'
        ENNReal.ofReal_ne_top, one_smul]
    · have hp1 : tailProb μ τ = 1 := le_antisymm hp_mem.2 (not_lt.mp hp)
      rw [hp1, sub_self, ENNReal.ofReal_zero, zero_smul]
      symm
      rw [Measure.restrict_eq_zero]
      have htot : μ {x : ℝ | |x| ≤ τ} + μ {x : ℝ | τ < |x|} = 1 := by
        rw [← hcomp, measure_add_measure_compl hmeas_le, measure_univ]
      have hgt1 : μ {x : ℝ | τ < |x|} = 1 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, ← tailProb, hp1,
          ENNReal.ofReal_one]
      rw [hgt1] at htot
      exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using htot)
  have h2 : ENNReal.ofReal (tailProb μ τ) • largeCond μ τ = μ.restrict {x | τ < |x|} := by
    unfold largeCond
    split_ifs with hp
    · rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp).ne'
        ENNReal.ofReal_ne_top, one_smul]
    · have hp0 : tailProb μ τ = 0 := le_antisymm (not_lt.mp hp) hp_mem.1
      rw [hp0, ENNReal.ofReal_zero, zero_smul]
      symm
      rw [Measure.restrict_eq_zero, ← ENNReal.ofReal_toReal (measure_ne_top μ _),
        ← measureReal_def, ← tailProb, hp0, ENNReal.ofReal_zero]
  rw [h1, h2, ← hcomp, Measure.restrict_add_restrict_compl hmeas_le]

/-- Exact finite-mixture expansion of a product measure `Measure.pi μ` at thresholds `τ`. -/
theorem pi_eq_sum_mixture {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (τ : ι → ℝ) :
    Measure.pi μ =
      ∑ T : Finset ι,
        ((∏ c ∈ T, ENNReal.ofReal (tailProb (μ c) (τ c))) *
          (∏ c ∈ Tᶜ, ENNReal.ofReal (1 - tailProb (μ c) (τ c)))) •
        Measure.pi (fun c ↦ if c ∈ T then largeCond (μ c) (τ c) else smallCond (μ c) (τ c)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hsum_apply : ∀ (S : Finset (Finset ι)) (f : Finset ι → Measure (ι → ℝ)) (A : Set (ι → ℝ)),
      (∑ T ∈ S, f T) A = ∑ T ∈ S, f T A := fun S f A ↦ by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, add_apply, ih, Finset.sum_cons]
  rw [hsum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hpi_T (T : Finset ι) :
      Measure.pi (fun c ↦ if c ∈ T then largeCond (μ c) (τ c) else smallCond (μ c) (τ c))
        (Set.univ.pi s) =
      ∏ c : ι, (if c ∈ T then largeCond (μ c) (τ c) (s c) else smallCond (μ c) (τ c) (s c)) := by
    have hprob : ∀ c, IsProbabilityMeasure
        (if c ∈ T then largeCond (μ c) (τ c) else smallCond (μ c) (τ c)) := fun c ↦ by
      split_ifs
      · exact isProbabilityMeasure_largeCond (μ c) (τ c)
      · exact isProbabilityMeasure_smallCond (μ c) (τ c)
    have hfin : ∀ c, IsFiniteMeasure
        (if c ∈ T then largeCond (μ c) (τ c) else smallCond (μ c) (τ c)) := fun c ↦
      ⟨by rw [(hprob c).measure_univ]; exact ENNReal.one_lt_top⟩
    have hsf : ∀ c, SigmaFinite
        (if c ∈ T then largeCond (μ c) (τ c) else smallCond (μ c) (τ c)) := fun c ↦
      @IsFiniteMeasure.toSigmaFinite _ _ _ (hfin c)
    rw [@Measure.pi_pi _ _ _ _ _ hsf]
    congr 1; funext c; split_ifs <;> rfl
  simp_rw [hpi_T]
  let a : ι → ℝ≥0∞ := fun c ↦
    ENNReal.ofReal (1 - tailProb (μ c) (τ c)) * smallCond (μ c) (τ c) (s c)
  let b : ι → ℝ≥0∞ := fun c ↦
    ENNReal.ofReal (tailProb (μ c) (τ c)) * largeCond (μ c) (τ c) (s c)
  have hterm (T : Finset ι) :
      (∏ c ∈ T, ENNReal.ofReal (tailProb (μ c) (τ c))) *
          (∏ c ∈ Tᶜ, ENNReal.ofReal (1 - tailProb (μ c) (τ c))) *
        ∏ c : ι, (if c ∈ T then largeCond (μ c) (τ c) (s c) else smallCond (μ c) (τ c) (s c)) =
      (∏ c ∈ T, b c) * (∏ c ∈ Tᶜ, a c) := by
    have hsplit : ∏ c : ι,
        (if c ∈ T then largeCond (μ c) (τ c) (s c) else smallCond (μ c) (τ c) (s c)) =
        (∏ c ∈ T, largeCond (μ c) (τ c) (s c)) * (∏ c ∈ Tᶜ, smallCond (μ c) (τ c) (s c)) := by
      rw [← Finset.prod_mul_prod_compl T]
      congr 1
      · exact Finset.prod_congr rfl fun c hc ↦ ite_eq_left hc
      · exact Finset.prod_congr rfl fun c hc ↦ ite_eq_right (Finset.mem_compl.mp hc)
    rw [hsplit]
    simp only [a, b, Finset.prod_mul_distrib]
    ring
  simp_rw [hterm]
  have hadd : ∏ c : ι, (b c + a c) =
      ∑ T ∈ (Finset.univ : Finset ι).powerset, (∏ c ∈ T, b c) * (∏ c ∈ Finset.univ \ T, a c) :=
    Finset.prod_add b a Finset.univ
  have hpow : ∑ T : Finset ι, (∏ c ∈ T, b c) * (∏ c ∈ Tᶜ, a c) =
      ∏ c : ι, (b c + a c) := by
    rw [hadd]
    refine Finset.sum_congr (by ext T; simp) fun T _ ↦ ?_
    rw [Finset.compl_eq_univ_sdiff]
  rw [hpow]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  have hcvx := congrArg (fun m : Measure ℝ ↦ m (s c))
    (measure_eq_convex_smallCond_largeCond (μ c) (τ c))
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hcvx
  rw [hcvx, add_comm]

/-- Almost everywhere under `smallCond μ τ` (when `0 ≤ τ`), `|x| ≤ τ`. -/
theorem ae_abs_le_smallCond {μ : Measure ℝ} {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ᵐ x ∂(smallCond μ τ), |x| ≤ τ := by
  unfold smallCond
  split_ifs
  · rw [ae_iff]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, not_le]
    have h0 : μ.restrict {x : ℝ | |x| ≤ τ} {x : ℝ | τ < |x|} = 0 := by
      rw [Measure.restrict_apply' (measurableSet_le continuous_abs.measurable measurable_const)]
      have hempty : {x : ℝ | τ < |x|} ∩ {x : ℝ | |x| ≤ τ} = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]; intro h1 h2; linarith
      rw [hempty, measure_empty]
    simp [h0]
  · simp [hτ]

/-- Definitional expansion of `tailProb`. -/
theorem tailProb_def (μ : Measure ℝ) (τ : ℝ) : tailProb μ τ = μ.real {x | τ < |x|} := by rfl

/-- Almost everywhere under `largeCond μ τ` (when `0 < tailProb μ τ`), `τ < |x|`. -/
theorem ae_lt_abs_largeCond {μ : Measure ℝ} {τ : ℝ} (hp : 0 < tailProb μ τ) :
    ∀ᵐ x ∂(largeCond μ τ), τ < |x| := by
  have hdef : largeCond μ τ = (ENNReal.ofReal (tailProb μ τ))⁻¹ • μ.restrict {x | τ < |x|} :=
    ite_eq_left hp
  rw [hdef, ae_iff]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, not_lt]
  have h0 : μ.restrict {x : ℝ | τ < |x|} {x : ℝ | |x| ≤ τ} = 0 := by
    rw [Measure.restrict_apply' (measurableSet_lt measurable_const continuous_abs.measurable)]
    have hempty : {x : ℝ | |x| ≤ τ} ∩ {x : ℝ | τ < |x|} = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]; intro h1 h2; linarith
    rw [hempty, measure_empty]
  simp [h0]

/-- Almost everywhere under `smallCond μ τ` and `largeCond μ τ`, any a.e. bound under `μ`
(such as `|x| ≤ B` with `0 ≤ B`) is preserved. -/
theorem ae_abs_le_smallCond_of_ae {μ : Measure ℝ} {τ B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᵐ x ∂μ, |x| ≤ B) : ∀ᵐ x ∂(smallCond μ τ), |x| ≤ B := by
  unfold smallCond; split_ifs
  · rw [ae_iff] at h ⊢
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have h0 : μ.restrict {x : ℝ | |x| ≤ τ} {x : ℝ | ¬ |x| ≤ B} = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans h.le) bot_le
    rw [h0, mul_zero]
  · simp [hB]

/-- Almost everywhere under `largeCond μ τ`, any a.e. bound `|x| ≤ B` (`0 ≤ B`) under `μ` holds. -/
theorem ae_abs_le_largeCond_of_ae {μ : Measure ℝ} {τ B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᵐ x ∂μ, |x| ≤ B) : ∀ᵐ x ∂(largeCond μ τ), |x| ≤ B := by
  unfold largeCond; split_ifs
  · rw [ae_iff] at h ⊢
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have h0 : μ.restrict {x : ℝ | τ < |x|} {x : ℝ | ¬ |x| ≤ B} = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans h.le) bot_le
    rw [h0, mul_zero]
  · simp [hB]

/-- Almost everywhere under `smallCond μ τ`, `|x| ≤ τ`, and moments scale by `(1 - p)⁻¹`. -/
theorem integral_nonneg_smallCond_le {μ : Measure ℝ} {τ : ℝ}
    (hp : tailProb μ τ ≤ 1 / 2) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hint : Integrable f μ) :
    Integrable f (smallCond μ τ) ∧ ∫ x, f x ∂(smallCond μ τ) ≤ 2 * ∫ x, f x ∂μ := by
  have hp1 : tailProb μ τ < 1 := by linarith
  have hsub_pos : 0 < 1 - tailProb μ τ := by linarith
  have hdef : smallCond μ τ = (ENNReal.ofReal (1 - tailProb μ τ))⁻¹ • μ.restrict {x | |x| ≤ τ} :=
    ite_eq_left hp1
  rw [hdef]
  have hint_r : Integrable f (μ.restrict {x | |x| ≤ τ}) := hint.restrict
  have hne : (ENNReal.ofReal (1 - tailProb μ τ))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hsub_pos).ne'
  refine ⟨hint_r.smul_measure hne, ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hsub_pos.le, smul_eq_mul]
  have hle_int : ∫ x, f x ∂(μ.restrict {x | |x| ≤ τ}) ≤ ∫ x, f x ∂μ :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall hf)
  have hinv : (1 - tailProb μ τ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hsub_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  calc (1 - tailProb μ τ)⁻¹ * ∫ x, f x ∂(μ.restrict {x | |x| ≤ τ})
      ≤ 2 * ∫ x, f x ∂(μ.restrict {x | |x| ≤ τ}) :=
        mul_le_mul_of_nonneg_right hinv (integral_nonneg hf)
    _ ≤ 2 * ∫ x, f x ∂μ := mul_le_mul_of_nonneg_left hle_int (by norm_num)

/-- Mean bound for `smallCond μ τ` when `∫ x ∂μ = 0` and `tailProb μ τ ≤ 1/2`. -/
theorem abs_integral_smallCond_le {μ : Measure ℝ} {τ r : ℝ}
    (hτ : 0 < τ) (hr : 1 ≤ r) (hp : tailProb μ τ ≤ 1 / 2)
    (h1 : Integrable (fun x : ℝ ↦ x) μ) (h0 : ∫ x : ℝ, x ∂μ = 0)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) :
    |∫ x, x ∂(smallCond μ τ)| ≤ 2 * ((∫ x, |x| ^ r ∂μ) / τ ^ (r - 1)) := by
  have hp1 : tailProb μ τ < 1 := by linarith
  have hsub_pos : 0 < 1 - tailProb μ τ := by linarith
  have hdef : smallCond μ τ = (ENNReal.ofReal (1 - tailProb μ τ))⁻¹ • μ.restrict {x | |x| ≤ τ} :=
    ite_eq_left hp1
  rw [hdef, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hsub_pos.le,
    smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hsub_pos.le)]
  have hinv : (1 - tailProb μ τ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hsub_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have heq : ∫ x, x ∂(μ.restrict {x | |x| ≤ τ}) = ∫ x, truncReal τ x ∂μ := by
    rw [← integral_indicator (measurableSet_le continuous_abs.measurable measurable_const)]
    congr 1
  rw [heq]
  have hb := abs_integral_truncReal_le hτ hr measurable_id h1 h0 hint
  calc (1 - tailProb μ τ)⁻¹ * |∫ x, truncReal τ x ∂μ|
      ≤ 2 * |∫ x, truncReal τ x ∂μ| := mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
    _ ≤ 2 * ((∫ x, |x| ^ r ∂μ) / τ ^ (r - 1)) := mul_le_mul_of_nonneg_left hb (by norm_num)

/-- Variance perturbation bound for `smallCond μ τ` (`2 ≤ r`, `tailProb μ τ ≤ 1/2`). -/
theorem abs_integral_sq_smallCond_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ r : ℝ}
    (hτ : 0 < τ) (hr : 2 ≤ r) (hp : tailProb μ τ ≤ 1 / 2)
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) :
    |∫ x, x ^ 2 ∂(smallCond μ τ) - ∫ x, x ^ 2 ∂μ| ≤
      2 * ((∫ x, |x| ^ r ∂μ) / τ ^ (r - 2) + tailProb μ τ * ∫ x, x ^ 2 ∂μ) := by
  have hp1 : tailProb μ τ < 1 := by linarith
  have hsub_pos : 0 < 1 - tailProb μ τ := by linarith
  have hdef : smallCond μ τ = (ENNReal.ofReal (1 - tailProb μ τ))⁻¹ • μ.restrict {x | |x| ≤ τ} :=
    ite_eq_left hp1
  rw [hdef, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hsub_pos.le,
    smul_eq_mul]
  have heq : ∫ x, x ^ 2 ∂(μ.restrict {x | |x| ≤ τ}) = ∫ x, truncReal τ x ^ 2 ∂μ := by
    rw [← integral_indicator (measurableSet_le continuous_abs.measurable measurable_const)]
    congr 1; funext x; by_cases hx : |x| ≤ τ <;> simp [Set.indicator, truncReal_def, hx]
  rw [heq]
  have hdrop := integral_truncReal_sq_sub_le hτ hr measurable_id h2 hint
  dsimp only [id] at hdrop
  set v := ∫ x, x ^ 2 ∂μ
  set vt := ∫ x, truncReal τ x ^ 2 ∂μ
  set p := tailProb μ τ
  have hrew : (1 - p)⁻¹ * vt - v = (1 - p)⁻¹ * ((vt - v) + p * v) := by
    field_simp [hsub_pos.ne']; ring
  rw [hrew, abs_mul, abs_of_nonneg (inv_nonneg.mpr hsub_pos.le)]
  have hinv : (1 - p)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hsub_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hv_nonneg : 0 ≤ v := integral_nonneg fun _ ↦ sq_nonneg _
  have hp_nonneg : 0 ≤ p := (tailProb_mem_Icc μ τ).1
  have habs : |(vt - v) + p * v| ≤ (∫ x, |x| ^ r ∂μ) / τ ^ (r - 2) + p * v := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_sub_comm, abs_of_nonneg hdrop.1]; exact hdrop.2
    · rw [abs_of_nonneg (mul_nonneg hp_nonneg hv_nonneg)]
  exact (mul_le_mul_of_nonneg_right hinv (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left habs (by norm_num))

end

end ProbabilityTheory

