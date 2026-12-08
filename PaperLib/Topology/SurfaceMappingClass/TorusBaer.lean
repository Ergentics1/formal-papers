module

public import PaperLib.Topology.SurfaceMappingClass.BaseCases
public import PaperLib.Topology.SurfaceMappingClass.TorusMeridian
public import PaperLib.Topology.SurfaceMappingClass.AnnulusIsotopy

/-!
# Unconditional Torus Dehn--Nielsen--Baer Theorem

This module completes the unconditional proof under standard Lean axioms of the torus
Dehn--Nielsen--Baer theorem
(`Homeomorph.torusDehnNielsenBaerProperty_proved`) and derives the unconditional bijectivity of
`toOutFundamentalGroup` on `Circle × Circle`
(`Homeomorph.MappingClassGroup.bijective_toOutFundamentalGroup_torus_proved`):

1. **Meridian-fixing isotopy reduction (`mem_isotopyIdentitySubgroup_of_fix_meridian`)**:
   - Any `h : Circle × Circle ≃ₜ Circle × Circle` homotopic to `id` and fixing `S¹ × {1}`
     pointwise lifts to a `ℤ²`-equivariant `F : ℂ ≃ₜ ℂ` fixing `ℝ × {0}` and `ℝ × {1}` pointwise,
     restricts to a zero-twist boundary-fixing homeomorphism of `CompactAnnulus`, is ambiently
     isotopic to `id` rel `annulusBoundary` by
     `exists_ambientIsotopy_annulus_rel_boundary_of_zero_twist`, and descends back to an ambient
     isotopy on `Circle × Circle`.
2. **Unconditional Torus DNB (`Homeomorph.torusDehnNielsenBaerProperty_proved`)**:
   - Combines Step 1a (`exists_ambientIsotopy_torus_meridian_to_polygonal`), Step 1b
     (`exists_ambientIsotopy_torus_disjoint_horizontal`), Step 1c (vertical rotation +
     `exists_ambientIsotopy_torus_strip_core` + circle orientation-preserving isotopy on
     `S¹ × {1}`), and Step 2 to prove `Homeomorph.torusDehnNielsenBaerProperty_proved` and
     `Homeomorph.MappingClassGroup.bijective_toOutFundamentalGroup_torus_proved`.
-/

public section

open Set Function Filter Metric Topology unitInterval TopologicalSpace Matrix
open scoped Real MatrixGroups
open PaperLib.LowComplexityTorus

namespace TauCeti

/-! ### 1. Cutting Along `S¹ × {1}` and Zero-Twist Annulus Reduction -/

section CutAlongMeridian

private lemma homeomorphCircle_coe (x : ℝ) :
    AddCircle.homeomorphCircle one_ne_zero (x : AddCircle (1 : ℝ)) = Circle.exp (2 * π * x) := by
  rw [AddCircle.homeomorphCircle, Homeomorph.trans_apply, AddCircle.homeomorphAddCircle_apply_mk,
    AddCircle.homeomorphCircle'_apply_mk]
  simp [mul_comm (2 * π)]

private lemma eq_of_continuous_range_lattice {g : ℝ → ℂ} (hgc : Continuous g)
    (hlat : ∀ t : ℝ, ∃ m n : ℤ, g t = (m : ℂ) + (n : ℂ) * Complex.I) (x : ℝ) : g x = g 0 := by
  obtain ⟨m₀, n₀, h0⟩ := hlat 0
  let p₀ : ℂ := (m₀ : ℂ) + (n₀ : ℂ) * Complex.I
  let U : Set ℂ := ball p₀ (1 / 2)
  let V : Set ℂ :=
    ⋃ p ∈ {p : ℤ × ℤ | p ≠ (m₀, n₀)}, ball ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) (1 / 2)
  have hU : IsOpen U := isOpen_ball
  have hV : IsOpen V := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hdisj : Disjoint U V := Set.disjoint_left.mpr fun z hzU hzV ↦ by
    simp only [V, mem_iUnion] at hzV; rcases hzV with ⟨⟨m, n⟩, hne, hzB⟩
    have hdist : dist ((m : ℂ) + (n : ℂ) * Complex.I) p₀ < 1 := by
      have h1 := mem_ball.mp hzU; have h2 := mem_ball.mp hzB
      linarith [dist_triangle_left ((m : ℂ) + (n : ℂ) * Complex.I) p₀ z]
    have hre : |(m : ℝ) - (m₀ : ℝ)| < 1 := by
      have := Complex.abs_re_le_norm (((m : ℂ) + (n : ℂ) * Complex.I) - p₀)
      simp only [p₀, Complex.sub_re, Complex.add_re, Complex.intCast_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.intCast_im, Complex.I_im, zero_mul, sub_zero,
        add_zero] at this
      exact this.trans_lt (by simpa [Complex.dist_eq] using hdist)
    have him : |(n : ℝ) - (n₀ : ℝ)| < 1 := by
      have := Complex.abs_im_le_norm (((m : ℂ) + (n : ℂ) * Complex.I) - p₀)
      simp only [p₀, Complex.sub_im, Complex.add_im, Complex.intCast_im, Complex.mul_im,
        Complex.intCast_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
        zero_add] at this
      exact this.trans_lt (by simpa [Complex.dist_eq] using hdist)
    have hm : m = m₀ := by
      by_contra h
      have : (1 : ℝ) ≤ |(m - m₀ : ℤ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
      push_cast at this; linarith
    have hn : n = n₀ := by
      by_contra h
      have : (1 : ℝ) ≤ |(n - n₀ : ℤ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
      push_cast at this; linarith
    exact hne (Prod.ext hm hn)
  have hsub : range g ⊆ U ∪ V := by
    rintro _ ⟨t, rfl⟩; obtain ⟨m, n, hmn⟩ := hlat t
    by_cases hEq : (m, n) = (m₀, n₀)
    · left; rw [hmn, (Prod.mk.inj hEq).1, (Prod.mk.inj hEq).2]; exact mem_ball_self (by norm_num)
    · right; exact mem_iUnion.mpr ⟨(m, n), mem_iUnion.mpr ⟨hEq, hmn ▸ mem_ball_self (by norm_num)⟩⟩
  have hconn : IsPreconnected (range g) := by
    rw [← image_univ]; exact isPreconnected_univ.image g hgc.continuousOn
  rcases hconn.subset_or_subset hU hV hdisj hsub with hL | hR
  · have hgx : g x ∈ U := hL (mem_range_self x)
    obtain ⟨m, n, hmn⟩ := hlat x
    by_contra hne
    have hmn_ne : (m, n) ≠ (m₀, n₀) := fun h ↦ hne (by
      rw [hmn, h0, (Prod.mk.inj h).1, (Prod.mk.inj h).2])
    exact Set.disjoint_left.mp hdisj hgx
      (mem_iUnion.mpr ⟨(m, n), mem_iUnion.mpr ⟨hmn_ne, hmn ▸ mem_ball_self (by norm_num)⟩⟩)
  · exact absurd (hR (mem_range_self 0))
      (Set.disjoint_left.mp hdisj (h0 ▸ mem_ball_self (by norm_num)))

/-- Quotient map `q : CompactAnnulus → Circle × Circle` identifying the two boundary circles
`s = 0` and `s = 1` with `S¹ × {1}`. -/
private noncomputable def annulusToTorus : CompactAnnulus → Circle × Circle :=
  fun p ↦ (AddCircle.homeomorphCircle one_ne_zero p.1, Circle.exp (2 * π * (p.2 : ℝ)))

private lemma continuous_annulusToTorus : Continuous annulusToTorus := by
  unfold annulusToTorus; fun_prop

private lemma annulusToTorus_stripToAnnulus (z : annulusStrip) :
    annulusToTorus (stripToAnnulus z) = torusCover z.1 := by
  simp only [annulusToTorus, stripToAnnulus_apply, torusCover_apply, homeomorphCircle_coe]

private lemma annulusToTorus_surjective : Surjective annulusToTorus := fun p ↦ by
  obtain ⟨z, hz⟩ := torusCover_surjective p
  let z' : annulusStrip := ⟨⟨z.re, Int.fract z.im⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨stripToAnnulus z', ?_⟩
  rw [annulusToTorus_stripToAnnulus, ← hz]
  have h1 : z = z'.1 + ((0 : ℤ) : ℂ) + (⌊z.im⌋ : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [z']
    · simp only [z', Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]
      linarith [Int.floor_add_fract z.im]
  rw [h1, torusCover_add_lattice]

private lemma annulusToTorus_eq_iff {p₁ p₂ : CompactAnnulus} :
    annulusToTorus p₁ = annulusToTorus p₂ ↔
      p₁ = p₂ ∨ (p₁.1 = p₂.1 ∧
        (((p₁.2 : ℝ) = 0 ∧ (p₂.2 : ℝ) = 1) ∨ ((p₁.2 : ℝ) = 1 ∧ (p₂.2 : ℝ) = 0))) := by
  constructor
  · intro hEq
    have hθ : p₁.1 = p₂.1 :=
      (AddCircle.homeomorphCircle one_ne_zero).injective (congrArg Prod.fst hEq)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp (congrArg Prod.snd hEq)
    have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    have hdiff : (p₁.2 : ℝ) - (p₂.2 : ℝ) = (k : ℝ) := by
      have : 2 * π * ((p₁.2 : ℝ) - (p₂.2 : ℝ)) = 2 * π * (k : ℝ) := by linarith
      exact mul_left_cancel₀ h2pi this
    have hk_le : |k| ≤ 1 := by
      have h1 : |(p₁.2 : ℝ) - (p₂.2 : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [p₁.2.2.1, p₂.2.2.2], by linarith [p₁.2.2.2, p₂.2.2.1]⟩
      rw [hdiff] at h1; exact_mod_cast h1
    have hkbd := abs_le.mp hk_le
    rcases (show k = 0 ∨ k = 1 ∨ k = -1 by omega) with rfl | rfl | rfl
    · left; exact Prod.ext hθ (Subtype.ext (by simp at hdiff; linarith))
    · right; refine ⟨hθ, Or.inr ⟨?_, ?_⟩⟩
      · simp at hdiff; linarith [p₁.2.2.2, p₂.2.2.1]
      · simp at hdiff; linarith [p₁.2.2.2, p₂.2.2.1]
    · right; refine ⟨hθ, Or.inl ⟨?_, ?_⟩⟩
      · simp at hdiff; linarith [p₁.2.2.1, p₂.2.2.2]
      · simp at hdiff; linarith [p₁.2.2.1, p₂.2.2.2]
  · rintro (rfl | ⟨hθ, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · rfl
    · simp only [annulusToTorus, hθ, h1, h2, mul_zero, mul_one, Circle.exp_zero,
        Circle.exp_two_pi]
    · simp only [annulusToTorus, hθ, h1, h2, mul_zero, mul_one, Circle.exp_zero,
        Circle.exp_two_pi]

/-- Step 2 of torus DNB: any self-homeomorphism `h` of `Circle × Circle` that is homotopic to `id`
and fixes the meridian `S¹ × {1}` pointwise lies in `Homeomorph.isotopyIdentitySubgroup`. -/
private lemma mem_isotopyIdentitySubgroup_of_fix_meridian
    (h : Circle × Circle ≃ₜ Circle × Circle)
    (hhom : (h : C(Circle × Circle, Circle × Circle)).Homotopic
      (ContinuousMap.id (Circle × Circle)))
    (hfix : ∀ u : Circle, h (u, 1) = (u, 1)) :
    h ∈ Homeomorph.isotopyIdentitySubgroup (Circle × Circle) := by
  obtain ⟨F, hFshift, hFcov⟩ := exists_z2Equiv_lift_of_homotopic_id h hhom
  -- Since `h` fixes `S¹ × {1}`, `x ↦ F x - x` is continuous into `ℤ + ℤ * i`, hence constant.
  have hFx_lat (x : ℝ) : ∃ m n : ℤ, F (x : ℂ) - (x : ℂ) = (m : ℂ) + (n : ℂ) * Complex.I := by
    have h1 : torusCover (F (x : ℂ)) = torusCover (x : ℂ) := by
      rw [hFcov]; simp only [torusCover_apply, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        Circle.exp_zero]; exact hfix _
    obtain ⟨m, n, hmn⟩ := torusCover_eq_iff.mp h1
    rw [latticeVec_apply] at hmn
    exact ⟨m, n, by linear_combination hmn⟩
  obtain ⟨m₀, n₀, h00⟩ := hFx_lat 0
  let F₀ : ℂ ≃ₜ ℂ := F.trans (Homeomorph.addRight (-((m₀ : ℂ) + (n₀ : ℂ) * Complex.I)))
  have hF₀cov (z : ℂ) : torusCover (F₀ z) = h (torusCover z) := by
    change torusCover (F z + -((m₀ : ℂ) + (n₀ : ℂ) * Complex.I)) = h (torusCover z)
    rw [show F z + -((m₀ : ℂ) + (n₀ : ℂ) * Complex.I) =
      F z + ((-m₀ : ℤ) : ℂ) + ((-n₀ : ℤ) : ℂ) * Complex.I by push_cast; ring,
      torusCover_add_lattice, hFcov]
  have hF₀shift (z : ℂ) (m n : ℤ) :
      F₀ (z + (m : ℂ) + (n : ℂ) * Complex.I) = F₀ z + (m : ℂ) + (n : ℂ) * Complex.I := by
    change F (z + (m : ℂ) + (n : ℂ) * Complex.I) + _ = F z + _ + _ + _
    have hs := hFshift m n z
    rw [latticeVec_apply] at hs
    rw [add_assoc, hs]; ring
  have hF₀_real (x : ℝ) : F₀ (x : ℂ) = (x : ℂ) := by
    let g : ℝ → ℂ := fun t ↦ F₀ (t : ℂ) - (t : ℂ)
    have hgc : Continuous g := by fun_prop
    have hglat (t : ℝ) : ∃ m n : ℤ, g t = (m : ℂ) + (n : ℂ) * Complex.I := by
      obtain ⟨m, n, hmn⟩ := hFx_lat t
      refine ⟨m - m₀, n - n₀, ?_⟩
      change F (t : ℂ) + -((m₀ : ℂ) + (n₀ : ℂ) * Complex.I) - (t : ℂ) = _
      push_cast; linear_combination hmn
    have hconst : g x = g 0 := eq_of_continuous_range_lattice hgc hglat x
    have hg0 : g 0 = 0 := by
      change F 0 + -((m₀ : ℂ) + (n₀ : ℂ) * Complex.I) - 0 = 0
      simp only [Complex.ofReal_zero, sub_zero] at h00; linear_combination h00
    exact sub_eq_zero.mp (hconst.trans hg0)
  have hF₀_intLine (x : ℝ) (n : ℤ) :
      F₀ ((x : ℂ) + (n : ℂ) * Complex.I) = (x : ℂ) + (n : ℂ) * Complex.I := by
    have := hF₀shift (x : ℂ) 0 n; simpa [hF₀_real] using this
  -- Prove `F₀` preserves the open strip `{0 < im < 1}` and hence `annulusStrip`.
  have hF₀_open_strip : ∀ z : ℂ, 0 < z.im ∧ z.im < 1 → 0 < (F₀ z).im ∧ (F₀ z).im < 1 := by
    let O : Set ℂ := {z : ℂ | 0 < z.im ∧ z.im < 1}
    have hO_conn : IsPreconnected O :=
      ((convex_halfSpace_gt Complex.imCLM.isLinear 0).inter
        (convex_halfSpace_lt Complex.imCLM.isLinear 1)).isPreconnected
    have hO_no_int : ∀ z ∈ O, ∀ n : ℤ, (F₀ z).im ≠ (n : ℝ) := fun z hz n hEq ↦ by
      let w : ℂ := ((F₀ z).re : ℂ) + (n : ℂ) * Complex.I
      have hw : F₀ w = F₀ z := by
        rw [hF₀_intLine]; exact Complex.ext (by simp) (by simp [hEq])
      have hzim : z.im = (n : ℝ) := by
        have hzw := congrArg Complex.im (F₀.injective hw)
        simp only [w, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.intCast_re,
          Complex.I_im, mul_one, Complex.intCast_im, Complex.I_re, mul_zero, add_zero,
          zero_add] at hzw
        exact hzw.symm
      rcases (show n ≤ 0 ∨ 1 ≤ n by omega) with hle | hge
      · have hleR : (n : ℝ) ≤ 0 := by exact_mod_cast hle
        linarith [hz.1]
      · have hgeR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
        linarith [hz.2]
    -- `im (F₀ (I/2))` lies in `(k, k + 1)` for some `k : ℤ`; connected image stays in `(k, k + 1)`.
    let k : ℤ := ⌊(F₀ ((1 / 2 : ℝ) * Complex.I)).im⌋
    have hhalf_in : (1 / 2 : ℝ) * Complex.I ∈ O := by simp [O]; norm_num
    have hhalf_gt : (k : ℝ) < (F₀ ((1 / 2 : ℝ) * Complex.I)).im :=
      lt_of_le_of_ne (Int.floor_le _) (hO_no_int _ hhalf_in k).symm
    have hhalf_lt : (F₀ ((1 / 2 : ℝ) * Complex.I)).im < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hO_band : ∀ z ∈ O, (k : ℝ) < (F₀ z).im ∧ (F₀ z).im < (k : ℝ) + 1 := fun z hz ↦ by
      have hsub : (fun w ↦ (F₀ w).im) '' O ⊆ Ioo (k : ℝ) ((k : ℝ) + 1) ∪
          (Iio (k : ℝ) ∪ Ioi ((k : ℝ) + 1)) := by
        rintro _ ⟨w, hw, rfl⟩
        rcases lt_or_gt_of_ne (hO_no_int w hw k) with h1 | h1
        · exact Or.inr (Or.inl h1)
        · rcases lt_or_gt_of_ne (hO_no_int w hw (k + 1)) with h2 | h2
          · exact Or.inl ⟨h1, by push_cast at h2; exact h2⟩
          · exact Or.inr (Or.inr (by push_cast at h2; exact h2))
      rcases (hO_conn.image (fun w ↦ (F₀ w).im)
        (Complex.continuous_im.comp F₀.continuous).continuousOn).subset_or_subset
        isOpen_Ioo (isOpen_Iio.union isOpen_Ioi)
        (Set.disjoint_left.mpr fun x hx hR ↦ hR.elim (not_lt_of_gt hx.1) (not_lt_of_gt hx.2))
        hsub with hL | hR
      · exact hL ⟨z, hz, rfl⟩
      · rcases hR ⟨_, hhalf_in, rfl⟩ with h1 | h2
        · exact absurd h1 (not_lt_of_gt hhalf_gt)
        · exact absurd h2 (not_lt_of_gt hhalf_lt)
    -- Continuity at `0` (`F₀ 0 = 0`) and `I` (`F₀ I = I`) forces `k = 0`.
    have hk_0 : (k : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (k : ℝ) + 1 := by
      have h0 : F₀ 0 = 0 := by simpa using hF₀_real 0
      have hlim : Tendsto (fun n : ℕ ↦ (F₀ (((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I)).im)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I)
            atTop (𝓝 0) := by
          have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)
          have h2 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
            have := Complex.continuous_ofReal.continuousAt.tendsto.comp ht
            simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using this
          simpa using h2.mul_const Complex.I
        have h3 := (Complex.continuous_im.comp F₀.continuous).continuousAt.tendsto.comp h1
        simpa [Function.comp_def, h0] using h3
      have hmem : ∀ n : ℕ, ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I ∈ O := fun n ↦ by
        change 0 < (((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I).im ∧
          (((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I).im < 1
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
      exact ⟨ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (hO_band _ (hmem n)).1.le),
             le_of_tendsto hlim (Eventually.of_forall fun n ↦ (hO_band _ (hmem n)).2.le)⟩
    have hk_1 : (k : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have h1_val : F₀ Complex.I = Complex.I := by simpa using hF₀_intLine 0 1
      have hlim : Tendsto (fun n : ℕ ↦ (F₀ (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I)).im)
          atTop (𝓝 1) := by
        have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
        have h2 : Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 1) := by
          have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub
              (by simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using ht)
          have := Complex.continuous_ofReal.continuousAt.tendsto.comp hsub
          simpa [Function.comp_def] using this
        have h3 := (Complex.continuous_im.comp F₀.continuous).continuousAt.tendsto.comp
          (h2.mul_const Complex.I)
        simpa [Function.comp_def, h1_val] using h3
      have hmem : ∀ n : ℕ, ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I ∈ O := fun n ↦ by
        change 0 < (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I).im ∧
          (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I).im < 1
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        exact ⟨by linarith, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]⟩
      exact ⟨ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (hO_band _ (hmem n)).1.le),
             le_of_tendsto hlim (Eventually.of_forall fun n ↦ (hO_band _ (hmem n)).2.le)⟩
    have hk0 : k = 0 := by
      have hle : k ≤ 0 := by exact_mod_cast hk_0.1
      have hge : 0 ≤ k := by exact_mod_cast (by linarith [hk_1.2] : (0 : ℝ) ≤ (k : ℝ))
      omega
    intro z hz; simpa [hk0] using hO_band z hz
  have hF₀_strip (z : ℂ) (hz : z ∈ annulusStrip) : F₀ z ∈ annulusStrip := by
    rcases eq_or_lt_of_le hz.1 with h0 | h0
    · have : z = (z.re : ℂ) := Complex.ext rfl (by simp [h0])
      rw [this, hF₀_real]; exact ⟨le_rfl, zero_le_one⟩
    · rcases eq_or_lt_of_le hz.2 with h1 | h1
      · have : z = (z.re : ℂ) + ((1 : ℤ) : ℂ) * Complex.I := Complex.ext (by simp) (by simp [h1])
        rw [this, hF₀_intLine]; exact ⟨by simp, by simp⟩
      · have := hF₀_open_strip z ⟨h0, h1⟩; exact ⟨this.1.le, this.2.le⟩
  have hF₀symm_strip (z : ℂ) (hz : z ∈ annulusStrip) : F₀.symm z ∈ annulusStrip := by
    set w := F₀.symm z
    have hFw : F₀ w = z := F₀.apply_symm_apply z
    rcases eq_or_lt_of_le hz.1 with h0 | h0
    · set x : ℝ := z.re
      have hzEq : z = (x : ℂ) := Complex.ext rfl (by simp [h0])
      have hwEq : w = (x : ℂ) := F₀.injective (by rw [hFw, hF₀_real, hzEq])
      rw [hwEq]; exact ⟨le_rfl, zero_le_one⟩
    · rcases eq_or_lt_of_le hz.2 with h1 | h1
      · set x : ℝ := z.re
        have hzEq : z = (x : ℂ) + ((1 : ℤ) : ℂ) * Complex.I :=
          Complex.ext (by simp [x]) (by simp [h1])
        have hwEq : w = (x : ℂ) + ((1 : ℤ) : ℂ) * Complex.I :=
          F₀.injective (by rw [hFw, hF₀_intLine, hzEq])
        rw [hwEq]; exact ⟨by simp, by simp⟩
      · let n : ℤ := ⌊w.im⌋
        have hwn : w.im ≠ (n : ℝ) := fun hEq ↦ by
          set wx : ℝ := w.re
          have hwEq : w = (wx : ℂ) + (n : ℂ) * Complex.I :=
            Complex.ext (by simp [wx]) (by simp [hEq])
          have hzEq : z = (wx : ℂ) + (n : ℂ) * Complex.I := by
            rw [← hFw, hwEq, hF₀_intLine]
          have hzim : z.im = (n : ℝ) := by simpa using congrArg Complex.im hzEq
          rcases (show n ≤ 0 ∨ 1 ≤ n by omega) with hle | hge
          · have hleR : (n : ℝ) ≤ 0 := by exact_mod_cast hle
            linarith
          · have hgeR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
            linarith
        have hsh_in : 0 < (w - (n : ℂ) * Complex.I).im ∧ (w - (n : ℂ) * Complex.I).im < 1 := by
          simp only [Complex.sub_im, Complex.mul_im, Complex.intCast_re, Complex.I_im, mul_one,
            Complex.intCast_im, Complex.I_re, mul_zero, add_zero]
          exact ⟨sub_pos.mpr (lt_of_le_of_ne (Int.floor_le w.im) hwn.symm),
                 by linarith [Int.lt_floor_add_one w.im]⟩
        have hFsh := hF₀_open_strip _ hsh_in
        have hFsh_eq : F₀ (w - (n : ℂ) * Complex.I) = z - (n : ℂ) * Complex.I := by
          have := hF₀shift (w - (n : ℂ) * Complex.I) 0 n
          simp only [Int.cast_zero, add_zero, sub_add_cancel, hFw] at this
          linear_combination -this
        rw [hFsh_eq] at hFsh
        simp only [Complex.sub_im, Complex.mul_im, Complex.intCast_re, Complex.I_im, mul_one,
          Complex.intCast_im, Complex.I_re, mul_zero, add_zero] at hFsh
        have hn0 : n = 0 := by
          have h1' : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < (n : ℝ))
          have h2' : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
          omega
        rw [hn0, Int.cast_zero, zero_mul, sub_zero] at hsh_in
        exact ⟨hsh_in.1.le, hsh_in.2.le⟩
  let F_strip : annulusStrip ≃ₜ annulusStrip :=
    { toFun := fun z ↦ ⟨F₀ z.1, hF₀_strip z.1 z.2⟩
      invFun := fun z ↦ ⟨F₀.symm z.1, hF₀symm_strip z.1 z.2⟩
      left_inv := fun z ↦ Subtype.ext (F₀.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (F₀.apply_symm_apply z.1)
      continuous_toFun := Continuous.subtype_mk (F₀.continuous.comp continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk (F₀.symm.continuous.comp continuous_subtype_val) _ }
  -- Descend `F_strip` to a zero-twist boundary-fixing `h_A : CompactAnnulus ≃ₜ CompactAnnulus`.
  have hstrip_surj : Surjective stripToAnnulus := fun ⟨θ, s⟩ ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact ⟨⟨⟨x, s.1⟩, s.2⟩, by rw [stripToAnnulus_apply]⟩
  have hq_strip : IsQuotientMap stripToAnnulus :=
    isCoveringMap_stripToAnnulus.isOpenMap.isQuotientMap stripToAnnulus.continuous hstrip_surj
  have hF_strip_per : ∀ z w : annulusStrip, stripToAnnulus z = stripToAnnulus w →
      stripToAnnulus (F_strip z) = stripToAnnulus (F_strip w) := by
    intro z w hEq
    obtain ⟨m, hm⟩ := stripToAnnulus_eq_iff.mp hEq
    refine stripToAnnulus_eq_iff.mpr ⟨m, ?_⟩
    change F₀ z.1 = F₀ w.1 + (m : ℂ)
    rw [hm]; simpa using hF₀shift w.1 m 0
  have hF_strip_symm_per : ∀ z w : annulusStrip, stripToAnnulus z = stripToAnnulus w →
      stripToAnnulus (F_strip.symm z) = stripToAnnulus (F_strip.symm w) := by
    intro z w hEq
    obtain ⟨m, hm⟩ := stripToAnnulus_eq_iff.mp hEq
    refine stripToAnnulus_eq_iff.mpr ⟨m, ?_⟩
    change F₀.symm z.1 = F₀.symm w.1 + (m : ℂ)
    apply F₀.injective; rw [F₀.apply_symm_apply, hm]
    simpa [F₀.apply_symm_apply] using (hF₀shift (F₀.symm w.1) m 0).symm
  let hA_fun : CompactAnnulus → CompactAnnulus :=
    fun p ↦ stripToAnnulus (F_strip (hstrip_surj p).choose)
  let hA_inv : CompactAnnulus → CompactAnnulus :=
    fun p ↦ stripToAnnulus (F_strip.symm (hstrip_surj p).choose)
  have hhA_cov (z : annulusStrip) : hA_fun (stripToAnnulus z) = stripToAnnulus (F_strip z) :=
    hF_strip_per _ z (hstrip_surj (stripToAnnulus z)).choose_spec
  have hhA_inv_cov (z : annulusStrip) :
      hA_inv (stripToAnnulus z) = stripToAnnulus (F_strip.symm z) :=
    hF_strip_symm_per _ z (hstrip_surj (stripToAnnulus z)).choose_spec
  have hhA_cont : Continuous hA_fun := hq_strip.continuous_iff.mpr <| by
    have : hA_fun ∘ stripToAnnulus = stripToAnnulus ∘ F_strip := funext hhA_cov
    rw [this]; exact stripToAnnulus.continuous.comp F_strip.continuous
  have hhA_inv_cont : Continuous hA_inv := hq_strip.continuous_iff.mpr <| by
    have : hA_inv ∘ stripToAnnulus = stripToAnnulus ∘ F_strip.symm := funext hhA_inv_cov
    rw [this]; exact stripToAnnulus.continuous.comp F_strip.symm.continuous
  let h_A : CompactAnnulus ≃ₜ CompactAnnulus :=
    { toFun := hA_fun, invFun := hA_inv
      left_inv := fun p ↦ by
        obtain ⟨z, rfl⟩ := hstrip_surj p
        rw [hhA_cov, hhA_inv_cov, F_strip.symm_apply_apply]
      right_inv := fun p ↦ by
        obtain ⟨z, rfl⟩ := hstrip_surj p
        rw [hhA_inv_cov, hhA_cov, F_strip.apply_symm_apply]
      continuous_toFun := hhA_cont, continuous_invFun := hhA_inv_cont }
  have hhA_bd : ∀ p ∈ annulusBoundary, h_A p = p := fun p hp ↦ by
    obtain ⟨z, rfl⟩ := hstrip_surj p
    change hA_fun (stripToAnnulus z) = stripToAnnulus z; rw [hhA_cov]
    rcases (mem_annulusBoundary_iff _).mp hp with h0 | h1
    · have hz0 : z.1 = (z.1.re : ℂ) := Complex.ext rfl (by simpa [stripToAnnulus_apply] using h0)
      have hFz : F_strip z = z := Subtype.ext (by change F₀ z.1 = z.1; rw [hz0, hF₀_real])
      rw [hFz]
    · have hz1 : z.1 = (z.1.re : ℂ) + ((1 : ℤ) : ℂ) * Complex.I :=
        Complex.ext (by simp) (by simpa [stripToAnnulus_apply] using h1)
      have hFz : F_strip z = z := Subtype.ext (by change F₀ z.1 = z.1; rw [hz1, hF₀_intLine])
      rw [hFz]
  have hhA_zero : ∀ G : annulusStrip ≃ₜ annulusStrip,
      (∀ z, stripToAnnulus (G z) = h_A (stripToAnnulus z)) →
      (G ⟨0, by simp [annulusStrip_def]⟩ : ℂ) = 0 →
      (G ⟨Complex.I, by simp [annulusStrip_def]⟩ : ℂ) = Complex.I := by
    intro G hGcov hG0
    have hGF : (G : annulusStrip → annulusStrip) = F_strip :=
      isCoveringMap_stripToAnnulus.eq_of_comp_eq G.continuous F_strip.continuous
        (funext fun z ↦ (hGcov z).trans (hhA_cov z))
        (a := ⟨0, by simp [annulusStrip_def]⟩)
        (Subtype.ext (by rw [hG0]; change (0 : ℂ) = F₀ 0; symm; simpa using hF₀_real 0))
    have hGI := congrArg Subtype.val (congrFun hGF ⟨Complex.I, by simp [annulusStrip_def]⟩)
    rw [hGI]; change F₀ Complex.I = Complex.I; simpa using hF₀_intLine 0 1
  obtain ⟨Φ_A, hΦA_fin, hΦA_bd⟩ :=
    exists_ambientIsotopy_annulus_rel_boundary_of_zero_twist h_A hhA_bd hhA_zero
  -- Descend `Φ_A` along the closed quotient map `I × CompactAnnulus → I × (Circle × Circle)`.
  let qTot : I × CompactAnnulus → I × (Circle × Circle) := fun p ↦ (p.1, annulusToTorus p.2)
  have hqTot_cont : Continuous qTot :=
    continuous_fst.prodMk (continuous_annulusToTorus.comp continuous_snd)
  have hqTot_surj : Surjective qTot := fun ⟨t, p⟩ ↦
    let ⟨a, ha⟩ := annulusToTorus_surjective p; ⟨(t, a), Prod.ext rfl ha⟩
  have hqTot_quot : IsQuotientMap qTot :=
    hqTot_cont.isClosedMap.isQuotientMap hqTot_cont hqTot_surj
  have hΦA_resp : ∀ t p₁ p₂, annulusToTorus p₁ = annulusToTorus p₂ →
      annulusToTorus (Φ_A.toContinuousMap (t, p₁)) =
        annulusToTorus (Φ_A.toContinuousMap (t, p₂)) := by
    intro t p₁ p₂ hEq
    rcases annulusToTorus_eq_iff.mp hEq with rfl | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rfl
    · rw [hΦA_bd t p₁ ((mem_annulusBoundary_iff _).mpr (Or.inl h1)),
          hΦA_bd t p₂ ((mem_annulusBoundary_iff _).mpr (Or.inr h2))]; exact hEq
    · rw [hΦA_bd t p₁ ((mem_annulusBoundary_iff _).mpr (Or.inr h1)),
          hΦA_bd t p₂ ((mem_annulusBoundary_iff _).mpr (Or.inl h2))]; exact hEq
  have hΦA_inv_bd (t : I) (p : CompactAnnulus) (hp : p ∈ annulusBoundary) :
      (Φ_A.totalHomeomorph.symm (t, p)).2 = p := by
    have h0 : Φ_A.totalHomeomorph (t, p) = (t, p) := by
      rw [AmbientIsotopy.totalHomeomorph_apply, hΦA_bd t p hp]
    simpa [h0] using congrArg Prod.snd (Φ_A.totalHomeomorph.symm_apply_apply (t, p))
  have hΦA_inv_resp : ∀ t p₁ p₂, annulusToTorus p₁ = annulusToTorus p₂ →
      annulusToTorus (Φ_A.totalHomeomorph.symm (t, p₁)).2 =
        annulusToTorus (Φ_A.totalHomeomorph.symm (t, p₂)).2 := by
    intro t p₁ p₂ hEq
    rcases annulusToTorus_eq_iff.mp hEq with rfl | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rfl
    · rw [hΦA_inv_bd t p₁ ((mem_annulusBoundary_iff _).mpr (Or.inl h1)),
          hΦA_inv_bd t p₂ ((mem_annulusBoundary_iff _).mpr (Or.inr h2))]; exact hEq
    · rw [hΦA_inv_bd t p₁ ((mem_annulusBoundary_iff _).mpr (Or.inr h1)),
          hΦA_inv_bd t p₂ ((mem_annulusBoundary_iff _).mpr (Or.inl h2))]; exact hEq
  let Φfun : I × (Circle × Circle) → Circle × Circle :=
    fun q ↦ annulusToTorus (Φ_A.toContinuousMap (q.1, (annulusToTorus_surjective q.2).choose))
  let Φinv : I × (Circle × Circle) → Circle × Circle := fun q ↦
    annulusToTorus (Φ_A.totalHomeomorph.symm (q.1, (annulusToTorus_surjective q.2).choose)).2
  have hΦfun_q (t : I) (p : CompactAnnulus) :
      Φfun (t, annulusToTorus p) = annulusToTorus (Φ_A.toContinuousMap (t, p)) :=
    hΦA_resp t _ p (annulusToTorus_surjective (annulusToTorus p)).choose_spec
  have hΦinv_q (t : I) (p : CompactAnnulus) :
      Φinv (t, annulusToTorus p) = annulusToTorus (Φ_A.totalHomeomorph.symm (t, p)).2 :=
    hΦA_inv_resp t _ p (annulusToTorus_surjective (annulusToTorus p)).choose_spec
  have hΦfun_cont : Continuous Φfun := hqTot_quot.continuous_iff.mpr <| by
    have : Φfun ∘ qTot = annulusToTorus ∘ Φ_A.toContinuousMap := funext fun ⟨t, p⟩ ↦ hΦfun_q t p
    rw [this]; exact continuous_annulusToTorus.comp Φ_A.continuous
  have hΦinv_cont : Continuous Φinv := hqTot_quot.continuous_iff.mpr <| by
    have : Φinv ∘ qTot = annulusToTorus ∘ Prod.snd ∘ Φ_A.totalHomeomorph.symm :=
      funext fun ⟨t, p⟩ ↦ hΦinv_q t p
    rw [this]
    exact continuous_annulusToTorus.comp (continuous_snd.comp Φ_A.totalHomeomorph.symm.continuous)
  let Htot : (I × (Circle × Circle)) ≃ₜ (I × (Circle × Circle)) :=
    { toFun := fun q ↦ (q.1, Φfun q)
      invFun := fun q ↦ (q.1, Φinv q)
      left_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl <| by
        obtain ⟨p, rfl⟩ := annulusToTorus_surjective x
        dsimp only; rw [hΦfun_q, hΦinv_q]
        have := congrArg Prod.snd (Φ_A.totalHomeomorph.symm_apply_apply (t, p))
        simpa [AmbientIsotopy.totalHomeomorph_apply] using congrArg annulusToTorus this
      right_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl <| by
        obtain ⟨p, rfl⟩ := annulusToTorus_surjective x
        dsimp only; rw [hΦinv_q, hΦfun_q]
        have ht := Φ_A.totalHomeomorph_symm_fst (t, p)
        have hv := congrArg Prod.snd (Φ_A.totalHomeomorph.apply_symm_apply (t, p))
        rw [AmbientIsotopy.totalHomeomorph_apply] at hv; dsimp only at hv
        rw [← Prod.mk.eta (p := Φ_A.totalHomeomorph.symm (t, p)), ht] at hv
        exact congrArg annulusToTorus hv
      continuous_toFun := continuous_fst.prodMk hΦfun_cont
      continuous_invFun := continuous_fst.prodMk hΦinv_cont }
  let Φ : AmbientIsotopy (Circle × Circle) :=
    { toContinuousMap := ⟨Φfun, hΦfun_cont⟩
      isHomeomorph_total' := Htot.isHomeomorph
      map_zero_left' := fun x ↦ by
        obtain ⟨p, rfl⟩ := annulusToTorus_surjective x
        rw [hΦfun_q, Φ_A.map_zero_left] }
  have hΦ_fin : Φ.finalHomeomorph = h := Homeomorph.ext fun x ↦ by
    obtain ⟨p, rfl⟩ := annulusToTorus_surjective x
    obtain ⟨z, rfl⟩ := hstrip_surj p
    rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
    change Φfun (1, annulusToTorus (stripToAnnulus z)) = h (annulusToTorus (stripToAnnulus z))
    rw [hΦfun_q]
    have h1 : Φ_A.toContinuousMap (1, stripToAnnulus z) = h_A (stripToAnnulus z) := by
      rw [← AmbientIsotopy.final_apply, ← AmbientIsotopy.finalHomeomorph_apply, hΦA_fin]
    rw [h1]; change annulusToTorus (hA_fun (stripToAnnulus z)) = _
    rw [hhA_cov, annulusToTorus_stripToAnnulus, annulusToTorus_stripToAnnulus]
    exact hF₀cov z.1
  exact Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ, hΦ_fin⟩

end CutAlongMeridian

end TauCeti

/-! ### 2. Unconditional Torus Dehn--Nielsen--Baer Theorem -/

namespace Homeomorph

open TauCeti

/-- **Unconditional Torus Dehn--Nielsen--Baer theorem**: every self-homeomorphism of
`Circle × Circle` homotopic to `ContinuousMap.id (Circle × Circle)` belongs to
`Homeomorph.isotopyIdentitySubgroup (Circle × Circle)`. -/
theorem torusDehnNielsenBaerProperty_proved : TorusDehnNielsenBaerProperty := by
  rw [torusDehnNielsenBaerProperty_iff]
  intro h hhom
  obtain ⟨F, hFshift, hFcov⟩ := exists_z2Equiv_lift_of_homotopic_id h hhom
  -- Step 1a: polygonal meridian `γ` in `F '' {-1/4 < im < 1/4}` and core isotopy in the bicollar.
  have hFshift' (z : ℂ) (m n : ℤ) :
      F (z + (m : ℂ) + (n : ℂ) * Complex.I) = F z + (m : ℂ) + (n : ℂ) * Complex.I := by
    simpa [latticeVec_apply, add_assoc] using hFshift m n z
  obtain ⟨y₀, γ, Φ₁, -, -, hγ, -, hΦ₁_img'⟩ :=
    exists_ambientIsotopy_torus_meridian_to_polygonal h F hFshift' hFcov
  have hΦ₁_img : (h.trans Φ₁.finalHomeomorph) '' (univ ×ˢ {(1 : Circle)}) =
      torusCover '' range γ := by
    rw [show (h.trans Φ₁.finalHomeomorph : Circle × Circle → Circle × Circle) =
        Φ₁.finalHomeomorph ∘ h from rfl, image_comp]
    exact hΦ₁_img'
  -- Step 1b: horizontal bigon elimination on `γ`.
  obtain ⟨Φ₂, Ψ₂, k₀, hΨ₂cov, hΨ₂shift, hstrip⟩ :=
    exists_ambientIsotopy_torus_disjoint_horizontal hγ
  let γ₁ : ℝ → ℂ := fun t ↦ Ψ₂.finalHomeomorph (γ t)
  have hγ₁c : Continuous γ₁ := Ψ₂.finalHomeomorph.continuous.comp hγ.continuous
  have hγ₁i : Injective γ₁ := Ψ₂.finalHomeomorph.injective.comp hγ.injective
  have hγ₁per (t : ℝ) : γ₁ (t + 1) = γ₁ t + 1 := by
    dsimp only [γ₁]; rw [hγ.quasi_periodic]
    simpa [AmbientIsotopy.finalHomeomorph_apply] using hΨ₂shift 1 (γ t) 1 0
  -- Compactness + `1`-periodicity give a strict sub-strip `(a, b) ⊆ (k₀ + y₀ - 1, k₀ + y₀)`.
  obtain ⟨tmin, -, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
    (Complex.continuous_im.comp hγ₁c).continuousOn
  obtain ⟨tmax, -, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
    (Complex.continuous_im.comp hγ₁c).continuousOn
  have hγ₁_im_per (t : ℝ) : (γ₁ t).im = (γ₁ (Int.fract t)).im := by
    have hper_int : ∀ (x : ℝ) (n : ℤ), γ₁ (x + (n : ℝ)) = γ₁ x + (n : ℂ) := fun x n ↦ by
      induction n using Int.induction_on with
      | zero => simp
      | succ k ihk =>
        rw [show x + (((k : ℤ) + 1 : ℤ) : ℝ) = (x + ((k : ℤ) : ℝ)) + 1 by push_cast; ring,
          hγ₁per, ihk]; push_cast; ring
      | pred k ihk =>
        have h1 := hγ₁per (x + ((-(k : ℤ) - 1 : ℤ) : ℝ))
        rw [show x + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(k : ℤ) : ℤ) : ℝ) by
          push_cast; ring] at h1
        rw [ihk] at h1; push_cast at h1 ⊢; linear_combination -h1
    have h1 := hper_int (Int.fract t) ⌊t⌋
    rw [show Int.fract t + (⌊t⌋ : ℝ) = t by linarith [Int.floor_add_fract t]] at h1
    rw [h1]; simp
  let a : ℝ := ((k₀ : ℝ) + y₀ - 1 + (γ₁ tmin).im) / 2
  let b : ℝ := ((γ₁ tmax).im + ((k₀ : ℝ) + y₀)) / 2
  have hmin_le_max : (γ₁ tmin).im ≤ (γ₁ tmax).im :=
    hmin ⟨Int.fract_nonneg tmax, (Int.fract_lt_one tmax).le⟩ |> fun h ↦ by
      simpa [← hγ₁_im_per tmax] using h
  have ha_lt_b : a < b := by
    dsimp only [a, b]; linarith
  have hba_lt1 : b - a < 1 := by
    have h1 := (hstrip tmin).1; have h2 := (hstrip tmax).2; dsimp only [a, b]; linarith
  have hγ₁_ab (t : ℝ) : a < (γ₁ t).im ∧ (γ₁ t).im < b := by
    have hfr : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hlo : (γ₁ tmin).im ≤ (γ₁ t).im := by rw [hγ₁_im_per t]; exact hmin hfr
    have hhi : (γ₁ t).im ≤ (γ₁ tmax).im := by rw [hγ₁_im_per t]; exact hmax hfr
    have h1 := (hstrip tmin).1; have h2 := (hstrip tmax).2; dsimp only [a, b]
    exact ⟨by linarith, by linarith⟩
  -- Step 1c: strip core isotopy + rigid vertical rotation + circle isotopy on `S¹ × {1}`.
  obtain ⟨Φ₃, hΦ₃_img⟩ :=
    exists_ambientIsotopy_torus_strip_core ha_lt_b hba_lt1 hγ₁c hγ₁i hγ₁per hγ₁_ab
  let m_mid : ℝ := (a + b) / 2
  let H_rot : (I × (Circle × Circle)) ≃ₜ (I × (Circle × Circle)) :=
    { toFun := fun q ↦ (q.1, (q.2.1, Circle.exp (-(2 * π * (q.1 : ℝ) * m_mid)) * q.2.2))
      invFun := fun q ↦ (q.1, (q.2.1, Circle.exp (2 * π * (q.1 : ℝ) * m_mid) * q.2.2))
      left_inv := fun ⟨t, u, v⟩ ↦ Prod.ext rfl (Prod.ext rfl (by
        dsimp only; rw [← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]))
      right_inv := fun ⟨t, u, v⟩ ↦ Prod.ext rfl (Prod.ext rfl (by
        dsimp only; rw [← mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, one_mul]))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let Φ_rot : AmbientIsotopy (Circle × Circle) :=
    { toContinuousMap :=
        ⟨fun q ↦ (q.2.1, Circle.exp (-(2 * π * (q.1 : ℝ) * m_mid)) * q.2.2), by fun_prop⟩
      isHomeomorph_total' := H_rot.isHomeomorph
      map_zero_left' := fun ⟨u, v⟩ ↦ by simp }
  let Φ_all : AmbientIsotopy (Circle × Circle) := (Φ₁.trans Φ₂).trans (Φ₃.symm.trans Φ_rot)
  let h₁ : Circle × Circle ≃ₜ Circle × Circle := h.trans Φ_all.finalHomeomorph
  have hh₁_hom : (h₁ : C(Circle × Circle, Circle × Circle)).Homotopic
      (ContinuousMap.id (Circle × Circle)) := by
    have hΦ_hom : (Φ_all.finalHomeomorph : C(Circle × Circle, Circle × Circle)).Homotopic
        (ContinuousMap.id (Circle × Circle)) :=
      (homotopic_id_of_mem_isotopyIdentitySubgroup
        (mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ_all, rfl⟩)).symm
    have hcomp_hom : (h₁ : C(Circle × Circle, Circle × Circle)).Homotopic
        (h : C(Circle × Circle, Circle × Circle)) := by
      obtain ⟨H₁⟩ := hΦ_hom
      refine ⟨{ toFun := fun q ↦ H₁ (q.1, h q.2)
                continuous_toFun := by fun_prop
                map_zero_left := fun x ↦ H₁.map_zero_left (h x)
                map_one_left := fun x ↦ H₁.map_one_left (h x) }⟩
    exact hcomp_hom.trans hhom
  have hh₁_mer : h₁ '' (univ ×ˢ {(1 : Circle)}) = univ ×ˢ {(1 : Circle)} := by
    have h1 : (h.trans (Φ₁.trans Φ₂).finalHomeomorph) '' (univ ×ˢ {(1 : Circle)}) =
        torusCover '' range γ₁ := by
      have hcomp : (h.trans (Φ₁.trans Φ₂).finalHomeomorph : Circle × Circle → Circle × Circle) =
          Φ₂.finalHomeomorph ∘ (h.trans Φ₁.finalHomeomorph) := funext fun p ↦ by
        simp [AmbientIsotopy.finalHomeomorph_trans]
      rw [hcomp, image_comp, hΦ₁_img, image_image]
      ext q; simp only [mem_image, mem_range, exists_exists_eq_and, γ₁]
      refine exists_congr fun t ↦ ?_
      rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
        AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply, ← hΨ₂cov]
    have hcomp2 : (h₁ : Circle × Circle → Circle × Circle) =
        Φ_rot.finalHomeomorph ∘ Φ₃.finalHomeomorph.symm ∘
          (h.trans (Φ₁.trans Φ₂).finalHomeomorph) := funext fun p ↦ by
      simp [h₁, Φ_all, AmbientIsotopy.finalHomeomorph_trans, AmbientIsotopy.finalHomeomorph_symm]
    have hsymm_id : (Φ₃.finalHomeomorph.symm ∘ Φ₃.finalHomeomorph :
        Circle × Circle → Circle × Circle) = id :=
      funext fun p ↦ Φ₃.finalHomeomorph.symm_apply_apply p
    rw [hcomp2, image_comp, image_comp, h1, ← hΦ₃_img,
      ← image_comp (Φ₃.finalHomeomorph.symm : Circle × Circle → Circle × Circle)
        (Φ₃.finalHomeomorph : Circle × Circle → Circle × Circle), hsymm_id, image_id]
    ext ⟨u, v⟩; simp only [mem_image, mem_prod, mem_univ, mem_singleton_iff, true_and, Prod.exists]
    constructor
    · rintro ⟨a', _, rfl, hEq⟩
      have h2 := congrArg Prod.snd hEq
      rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] at h2
      change (Circle.exp (-(2 * π * 1 * m_mid)) * Circle.exp (2 * π * m_mid)) = v at h2
      rw [mul_one, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero] at h2; exact h2.symm
    · rintro rfl; refine ⟨u, Circle.exp (2 * π * m_mid), rfl, ?_⟩
      rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      refine Prod.ext rfl ?_
      change Circle.exp (-(2 * π * 1 * m_mid)) * Circle.exp (2 * π * m_mid) = 1
      rw [mul_one, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero]
  -- Extract the circle homeomorphism `ψ` on `S¹ × {1}` and isotope it to `id`.
  have hh₁_snd (u : Circle) : (h₁ (u, 1)).2 = 1 := by
    have hmem : h₁ (u, 1) ∈ (univ ×ˢ {(1 : Circle)} : Set (Circle × Circle)) :=
      hh₁_mer ▸ ⟨(u, 1), ⟨trivial, rfl⟩, rfl⟩
    exact hmem.2
  have hh₁symm_snd (u : Circle) : (h₁.symm (u, 1)).2 = 1 := by
    have hmem : h₁.symm (u, 1) ∈ (univ ×ˢ {(1 : Circle)} : Set (Circle × Circle)) := by
      have : h₁.symm '' (univ ×ˢ {(1 : Circle)}) = univ ×ˢ {(1 : Circle)} := by
        conv_lhs => rw [← hh₁_mer]
        rw [← image_comp, show (h₁.symm ∘ h₁ : Circle × Circle → Circle × Circle) = id from
          funext fun p ↦ h₁.symm_apply_apply p, image_id]
      exact this ▸ ⟨(u, 1), ⟨trivial, rfl⟩, rfl⟩
    exact hmem.2
  let ψ : Circle ≃ₜ Circle :=
    { toFun := fun u ↦ (h₁ (u, 1)).1
      invFun := fun u ↦ (h₁.symm (u, 1)).1
      left_inv := fun u ↦ by
        have h1 : h₁ (u, 1) = ((h₁ (u, 1)).1, 1) := Prod.ext rfl (hh₁_snd u)
        have h2 := congrArg Prod.fst (h₁.symm_apply_apply (u, 1))
        rwa [h1] at h2
      right_inv := fun u ↦ by
        have h1 : h₁.symm (u, 1) = ((h₁.symm (u, 1)).1, 1) := Prod.ext rfl (hh₁symm_snd u)
        have h2 := congrArg Prod.fst (h₁.apply_symm_apply (u, 1))
        rwa [h1] at h2
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hψ_orient : circleOrientationHom ψ = 1 := by
    have hψ_hom : (ψ : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle) := by
      obtain ⟨H⟩ := hh₁_hom
      refine ⟨{ toFun := fun q ↦ (H (q.1, (q.2, 1))).1
                continuous_toFun := by fun_prop
                map_zero_left := fun u ↦ by simp [ψ]
                map_one_left := fun u ↦ by simp }⟩
    exact (homotopic_iff_circleOrientationHom_eq.mp hψ_hom).trans circleOrientationHom_refl
  obtain ⟨Φ_S, hΦS_fin⟩ := exists_ambientIsotopy_circle_of_circleOrientationHom_eq_one ψ.symm
    (by rw [show ψ.symm = ψ⁻¹ from rfl, map_inv, hψ_orient, inv_one])
  let H_S : (I × (Circle × Circle)) ≃ₜ (I × (Circle × Circle)) :=
    { toFun := fun q ↦ (q.1, (Φ_S.toContinuousMap (q.1, q.2.1), q.2.2))
      invFun := fun q ↦ (q.1, ((Φ_S.totalHomeomorph.symm (q.1, q.2.1)).2, q.2.2))
      left_inv := fun ⟨t, u, v⟩ ↦ Prod.ext rfl (Prod.ext (by
        have := congrArg Prod.snd (Φ_S.totalHomeomorph.symm_apply_apply (t, u))
        simpa [AmbientIsotopy.totalHomeomorph_apply] using this) rfl)
      right_inv := fun ⟨t, u, v⟩ ↦ Prod.ext rfl (Prod.ext (by
        have ht := Φ_S.totalHomeomorph_symm_fst (t, u)
        have hv := congrArg Prod.snd (Φ_S.totalHomeomorph.apply_symm_apply (t, u))
        rw [AmbientIsotopy.totalHomeomorph_apply] at hv; dsimp only at hv
        rw [← Prod.mk.eta (p := Φ_S.totalHomeomorph.symm (t, u)), ht] at hv; exact hv) rfl)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let Φ_S_torus : AmbientIsotopy (Circle × Circle) :=
    { toContinuousMap := ⟨fun q ↦ (Φ_S.toContinuousMap (q.1, q.2.1), q.2.2), by fun_prop⟩
      isHomeomorph_total' := H_S.isHomeomorph
      map_zero_left' := fun ⟨u, v⟩ ↦ Prod.ext (Φ_S.map_zero_left u) rfl }
  let h' : Circle × Circle ≃ₜ Circle × Circle := h₁.trans Φ_S_torus.finalHomeomorph
  have hh'_hom : (h' : C(Circle × Circle, Circle × Circle)).Homotopic
      (ContinuousMap.id (Circle × Circle)) := by
    have hΦ_hom : (Φ_S_torus.finalHomeomorph : C(Circle × Circle, Circle × Circle)).Homotopic
        (ContinuousMap.id (Circle × Circle)) :=
      (homotopic_id_of_mem_isotopyIdentitySubgroup
        (mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ_S_torus, rfl⟩)).symm
    have hcomp_hom : (h' : C(Circle × Circle, Circle × Circle)).Homotopic
        (h₁ : C(Circle × Circle, Circle × Circle)) := by
      obtain ⟨H₁⟩ := hΦ_hom
      refine ⟨{ toFun := fun q ↦ H₁ (q.1, h₁ q.2)
                continuous_toFun := by fun_prop
                map_zero_left := fun x ↦ H₁.map_zero_left (h₁ x)
                map_one_left := fun x ↦ H₁.map_one_left (h₁ x) }⟩
    exact hcomp_hom.trans hh₁_hom
  have hh'_fix (u : Circle) : h' (u, 1) = (u, 1) := by
    dsimp only [h']; rw [Homeomorph.trans_apply, AmbientIsotopy.finalHomeomorph_apply,
      AmbientIsotopy.final_apply]
    change (Φ_S.toContinuousMap (1, (h₁ (u, 1)).1), (h₁ (u, 1)).2) = (u, 1)
    rw [← AmbientIsotopy.final_apply, ← AmbientIsotopy.finalHomeomorph_apply, hΦS_fin, hh₁_snd u]
    exact Prod.ext (ψ.symm_apply_apply u) rfl
  -- Step 2: `h' ∈ isotopyIdentitySubgroup`, hence `h ∈ isotopyIdentitySubgroup`!
  have hh'_mem : h' ∈ isotopyIdentitySubgroup (Circle × Circle) :=
    mem_isotopyIdentitySubgroup_of_fix_meridian h' hh'_hom hh'_fix
  have hΦ_tot_mem :
      (Φ_all.trans Φ_S_torus).finalHomeomorph ∈ isotopyIdentitySubgroup (Circle × Circle) :=
    mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ_all.trans Φ_S_torus, rfl⟩
  have hh_eq : h = ((Φ_all.trans Φ_S_torus).finalHomeomorph)⁻¹ * h' := Homeomorph.ext fun p ↦ by
    change h p = (Φ_all.trans Φ_S_torus).finalHomeomorph.symm (Φ_S_torus.finalHomeomorph
      (Φ_all.finalHomeomorph (h p)))
    rw [AmbientIsotopy.finalHomeomorph_trans, Homeomorph.symm_trans_apply,
      Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  rw [hh_eq]; exact mul_mem (inv_mem hΦ_tot_mem) hh'_mem

namespace MappingClassGroup

/-- Unconditional bijectivity of `toOutFundamentalGroup` on `Circle × Circle`. -/
theorem bijective_toOutFundamentalGroup_torus_proved :
    Function.Bijective (toOutFundamentalGroup ((1 : Circle), (1 : Circle))) :=
  (Function.Bijective.of_comp_iff' outAutFundamentalGroupTorusMulEquiv.bijective _).mp <| by
    change Function.Bijective
      (outAutFundamentalGroupTorusMulEquiv.toMonoidHom.comp
        (toOutFundamentalGroup ((1 : Circle), (1 : Circle))))
    rw [outAutFundamentalGroupTorusMulEquiv_comp_toOutFundamentalGroup]
    exact Homeomorph.torusDehnNielsenBaerProperty_proved.bijective_torusGLHom

end MappingClassGroup

end Homeomorph
