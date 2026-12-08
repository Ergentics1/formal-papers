module

public import PaperLib.Topology.SurfaceMappingClass.DnbTorusBigon
public import PaperLib.Topology.SurfaceMappingClass.AnnulusIsotopy

import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Polygonal Meridian Approximation and Core-Curve Isotopy on the Two-Torus

Given a self-homeomorphism `h : Circle × Circle ≃ₜ Circle × Circle` homotopic to `id` with
`ℤ²`-equivariant lift `F : ℂ ≃ₜ ℂ`, this module performs Step 1a of the torus Baer theorem:

1. **Simple `1`-quasi-periodic polygonal meridian (`exists_polygonal_torus_meridian`)**:
   - Samples `F` along `[0, 1] × {0}` at fine mesh `1 / N` inside the bicollar tube
     `F '' {-1/4 < im < 1/4}`, eliminates self-intersections by finite polygonal shortcutting
     while tracking edge localization indices (preventing shifted intersections `|k₁ - k₂| ≥ N/4`),
     and chooses a generic horizontal level `y₀ ∈ (0, 1)` avoiding all vertex heights so the
     resulting piecewise-linear curve `γ : ℝ → ℂ` satisfies `IsTorusMeridianCurve y₀ γ`.
2. **Core-curve isotopy in a strip and bicollar (`exists_ambientIsotopy_torus_strip_core`,
   `exists_ambientIsotopy_torus_meridian_to_polygonal`)**:
   - Proves that any simple `1`-quasi-periodic curve `α : ℝ → ℂ` strictly inside an open horizontal
     strip `{z | a < z.im ∧ z.im < b}` of height `b - a < 1` is ambiently isotopic in
     `Circle × Circle` to the midline `S¹ × {exp(2π i (a + b) / 2)}` by embedding it as a Jordan
     curve in the complex annulus `1 < ‖z‖ < 2` enclosing `0` (via
     `hasContinuousLogOn_sub_iff_notMem_filledHull`) and applying
     `exists_ambientIsotopy_compactAnnulus_core`.
   - Pulls the polygonal meridian `γ` back through `F` to the standard strip `{-1/4 < im < 1/4}`
     and pushes the resulting boundary-fixing annulus isotopy forward into `Circle × Circle` via
     `h` to isotope `h '' (S¹ × {1})` onto `torusCover '' range γ`.
-/

public section

open Set Function Filter Metric Topology unitInterval TopologicalSpace
open scoped Real
open PaperLib.LowComplexityTorus

namespace TauCeti

/-! ### 1. Simple `1`-Quasi-Periodic Polygonal Meridian in a Bicollar Tube -/

section PolygonalMeridian

private lemma emod_toNat_lt (j : ℤ) {L : ℕ} (hL : L ≠ 0) :
    (j % (L : ℤ)).toNat < L := by
  have hpos : (0 : ℤ) < L := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hL)
  have hnn : 0 ≤ j % (L : ℤ) := Int.emod_nonneg j hpos.ne'
  have hlt : j % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos j hpos
  exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hnn]; exact hlt)

/-- Periodic vertex extension of a nonempty list `V : List ℂ` with shift `+1` per period. -/
private def extVert (V : List ℂ) (j : ℤ) : ℂ :=
  if h : V.length = 0 then 0
  else V[(j % (V.length : ℤ)).toNat]'(emod_toNat_lt j h) + ((j / (V.length : ℤ) : ℤ) : ℂ)

/-- Periodic integer-index extension of `K : List ℤ` with shift `+N` per period `K.length`. -/
private def extIdx (N : ℕ) (K : List ℤ) (j : ℤ) : ℤ :=
  if h : K.length = 0 then 0
  else K[(j % (K.length : ℤ)).toNat]'(emod_toNat_lt j h) + j / (K.length : ℤ) * (N : ℤ)

private lemma int_ediv_emod_decomp (j : ℤ) {L : ℕ} (hL : L ≠ 0) :
    (j % (L : ℤ)).toNat < L ∧ j = ((j % (L : ℤ)).toNat : ℤ) + (j / (L : ℤ)) * (L : ℤ) := by
  have hpos : (0 : ℤ) < L := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hL)
  have hto : ((j % (L : ℤ)).toNat : ℤ) = j % (L : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg j hpos.ne')
  have h := Int.emod_add_mul_ediv j (L : ℤ)
  exact ⟨emod_toNat_lt j hL, by rw [hto]; linarith [mul_comm (L : ℤ) (j / (L : ℤ))]⟩

private lemma extVert_add_mul_len {V : List ℂ} (hV : V.length ≠ 0) (j q : ℤ) :
    extVert V (j + q * (V.length : ℤ)) = extVert V j + (q : ℂ) := by
  have hpos : (0 : ℤ) < V.length := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hV)
  simp only [extVert, hV, ↓reduceDIte, Int.add_mul_emod_self_right,
    Int.add_mul_ediv_right _ _ hpos.ne']
  push_cast; ring

private lemma extVert_add_len {V : List ℂ} (hV : V.length ≠ 0) (j : ℤ) :
    extVert V (j + (V.length : ℤ)) = extVert V j + 1 := by
  simpa using extVert_add_mul_len hV j 1

private lemma extVert_of_lt {V : List ℂ} {i : ℕ} (hi : i < V.length) :
    extVert V (i : ℤ) = V[i] := by
  have hne : V.length ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
  have hmod : (i : ℤ) % (V.length : ℤ) = (i : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg i) (Int.ofNat_lt.mpr hi)
  have hdiv : (i : ℤ) / (V.length : ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg i) (Int.ofNat_lt.mpr hi)
  simp [extVert, hne, hmod, hdiv]

private lemma extIdx_add_mul_len (N : ℕ) {K : List ℤ} (hK : K.length ≠ 0) (j q : ℤ) :
    extIdx N K (j + q * (K.length : ℤ)) = extIdx N K j + q * (N : ℤ) := by
  have hpos : (0 : ℤ) < K.length := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hK)
  simp only [extIdx, hK, ↓reduceDIte, Int.add_mul_emod_self_right,
    Int.add_mul_ediv_right _ _ hpos.ne']
  ring

private lemma extIdx_add_len (N : ℕ) {K : List ℤ} (hK : K.length ≠ 0) (j : ℤ) :
    extIdx N K (j + (K.length : ℤ)) = extIdx N K j + (N : ℤ) := by
  simpa using extIdx_add_mul_len N hK j 1

private lemma extIdx_of_lt (N : ℕ) {K : List ℤ} {i : ℕ} (hi : i < K.length) :
    extIdx N K (i : ℤ) = K[i] := by
  have hne : K.length ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
  have hmod : (i : ℤ) % (K.length : ℤ) = (i : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg i) (Int.ofNat_lt.mpr hi)
  have hdiv : (i : ℤ) / (K.length : ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg i) (Int.ofNat_lt.mpr hi)
  simp [extIdx, hne, hmod, hdiv]

private lemma extIdx_lt_succ_of_fin (N : ℕ) {K : List ℤ} (hK : K.length ≠ 0)
    (h : ∀ r : ℕ, r < K.length → extIdx N K (r : ℤ) < extIdx N K ((r : ℤ) + 1)) :
    ∀ j : ℤ, extIdx N K j < extIdx N K (j + 1) := by
  intro j
  obtain ⟨hr, hj⟩ := int_ediv_emod_decomp j hK
  set q := j / (K.length : ℤ); set r := (j % (K.length : ℤ)).toNat
  rw [hj, show (r : ℤ) + q * (K.length : ℤ) + 1 = ((r : ℤ) + 1) + q * (K.length : ℤ) by ring,
    extIdx_add_mul_len N hK, extIdx_add_mul_len N hK]
  linarith [h r hr]

private lemma extVert_im_mem {V : List ℂ} (hV : V.length ≠ 0) (j : ℤ) :
    ∃ v ∈ V, (extVert V j).im = v.im := by
  obtain ⟨hidx, -⟩ := int_ediv_emod_decomp j hV
  refine ⟨V[(j % (V.length : ℤ)).toNat], List.getElem_mem hidx, ?_⟩
  simp [extVert, hV]

/-- Collinear fold-back lemma: if two segments `segment ℝ a b` and `segment ℝ b c` share a point
`p ≠ b`, then `segment ℝ a c` is contained in one of the two segments. -/
private lemma segment_subset_of_inter_ne_mid {a b c p : ℂ} (hp_ne : p ≠ b)
    (hp1 : p ∈ segment ℝ a b) (hp2 : p ∈ segment ℝ b c) :
    segment ℝ a c ⊆ segment ℝ a b ∨ segment ℝ a c ⊆ segment ℝ b c := by
  rw [segment_eq_image] at hp1 hp2
  rcases hp1 with ⟨u, hu, huEq⟩; rcases hp2 with ⟨v, hv, hvEq⟩
  have hu_lt : u < 1 := lt_of_le_of_ne hu.2 fun h ↦ hp_ne (by simpa [h] using huEq.symm)
  have hv_pos : 0 < v := lt_of_le_of_ne hv.1 fun h ↦ hp_ne (by simpa [← h] using hvEq.symm)
  have h1u : 0 < 1 - u := sub_pos.mpr hu_lt
  have hrel : (1 - u) • (a - b) = v • (c - b) := by
    have h1 : p - b = (1 - u) • (a - b) := by
      rw [← huEq]; simp only [Complex.real_smul]; push_cast; ring
    have h2 : p - b = v • (c - b) := by
      rw [← hvEq]; simp only [Complex.real_smul]; push_cast; ring
    exact h1.symm.trans h2
  rcases le_total (1 - u) v with hle | hle
  · left
    have hc_mem : c ∈ segment ℝ a b := by
      rw [segment_eq_image]
      refine ⟨1 - (1 - u) / v,
        ⟨by linarith [(div_le_one hv_pos).mpr hle], by linarith [div_pos h1u hv_pos]⟩, ?_⟩
      have hcb : c - b = ((1 - u) / v) • (a - b) := by
        rw [div_eq_inv_mul, mul_smul, hrel, inv_smul_smul₀ hv_pos.ne']
      have hcb' : c = b + ((1 - u) / v) • (a - b) := eq_add_of_sub_eq' hcb
      rw [hcb']; simp only [Complex.real_smul]; push_cast; ring
    exact (convex_segment a b).segment_subset (left_mem_segment ℝ a b) hc_mem
  · right
    have ha_mem : a ∈ segment ℝ b c := by
      rw [segment_eq_image]
      refine ⟨v / (1 - u), ⟨div_nonneg hv_pos.le h1u.le, (div_le_one h1u).mpr hle⟩, ?_⟩
      have hab : a - b = (v / (1 - u)) • (c - b) := by
        rw [div_eq_inv_mul, mul_smul, ← hrel, inv_smul_smul₀ h1u.ne']
      have hab' : a = b + (v / (1 - u)) • (c - b) := eq_add_of_sub_eq' hab
      rw [hab']; simp only [Complex.real_smul]; push_cast; ring
    exact (convex_segment b c).segment_subset ha_mem (right_mem_segment ℝ b c)

/-- Cyclic shift of `(V, K)` by integer offset `s`: replaces index `j` with `j + s` while
preserving `extVert` and `extIdx` (shifted by `s`). -/
private def shiftChain (N : ℕ) (V : List ℂ) (K : List ℤ) (s : ℤ) : List ℂ × List ℤ :=
  (List.ofFn fun i : Fin V.length ↦ extVert V ((i : ℤ) + s),
   List.ofFn fun i : Fin K.length ↦ extIdx N K ((i : ℤ) + s))

private lemma extVert_shiftChain (N : ℕ) {V : List ℂ} {K : List ℤ} (hV : V.length ≠ 0)
    (s j : ℤ) : extVert (shiftChain N V K s).1 j = extVert V (j + s) := by
  obtain ⟨-, hj⟩ := int_ediv_emod_decomp j hV
  have heq : j + s = (((j % (V.length : ℤ)).toNat : ℤ) + s) +
      (j / (V.length : ℤ)) * (V.length : ℤ) := by linarith
  conv_rhs => rw [heq]
  rw [extVert_add_mul_len hV]
  simp only [extVert, shiftChain, List.length_ofFn, hV, ↓reduceDIte, List.getElem_ofFn]

private lemma extIdx_shiftChain (N : ℕ) {V : List ℂ} {K : List ℤ} (hK : K.length ≠ 0)
    (s j : ℤ) : extIdx N (shiftChain N V K s).2 j = extIdx N K (j + s) := by
  obtain ⟨-, hj⟩ := int_ediv_emod_decomp j hK
  have heq : j + s = (((j % (K.length : ℤ)).toNat : ℤ) + s) +
      (j / (K.length : ℤ)) * (K.length : ℤ) := by linarith
  conv_rhs => rw [heq]
  rw [extIdx_add_mul_len N hK]
  simp only [extIdx, shiftChain, List.length_ofFn, hK, ↓reduceDIte, List.getElem_ofFn]

/-- Core polygonal shortcutting induction: any admissible localized periodic chain `(V, K)` inside
`U` can be shortened to one with non-degenerate edges where no two distinct edges intersect except
consecutive edges at their shared endpoint. -/
private lemma exists_simple_periodic_chain {U : Set ℂ} {fRe : ℂ → ℝ} {N : ℕ} (hN : 8 ≤ N)
    (hU_sh : ∀ z : ℂ, z + 1 ∈ U ↔ z ∈ U)
    (hfRe_sh : ∀ z : ℂ, fRe (z + 1) = fRe z + 1)
    {V₀ : List ℂ} {K₀ : List ℤ} (hL₀ : V₀.length = K₀.length) (hne₀ : V₀.length ≠ 0)
    (hinc₀ : ∀ j : ℤ, extIdx N K₀ j < extIdx N K₀ (j + 1))
    (hloc₀ : ∀ j : ℤ, ∀ w ∈ segment ℝ (extVert V₀ j) (extVert V₀ (j + 1)),
      w ∈ U ∧ |fRe w - (extIdx N K₀ j : ℝ) / (N : ℝ)| < 1 / 8) :
    ∃ (V : List ℂ), V.length ≠ 0 ∧
      (∀ j : ℤ, extVert V j ≠ extVert V (j + 1)) ∧
      (∀ j : ℤ, segment ℝ (extVert V j) (extVert V (j + 1)) ⊆ U) ∧
      (∀ j₁ j₂ : ℤ, j₁ < j₂ →
        ∀ p ∈ segment ℝ (extVert V j₁) (extVert V (j₁ + 1)) ∩
              segment ℝ (extVert V j₂) (extVert V (j₂ + 1)),
          j₂ = j₁ + 1 ∧ p = extVert V j₂) := by
  classical
  have hind : ∀ n : ℕ, ∀ (V : List ℂ) (K : List ℤ),
      V.length ≤ n → V.length = K.length → V.length ≠ 0 →
      (∀ j : ℤ, extIdx N K j < extIdx N K (j + 1)) →
      (∀ j : ℤ, ∀ w ∈ segment ℝ (extVert V j) (extVert V (j + 1)),
        w ∈ U ∧ |fRe w - (extIdx N K j : ℝ) / (N : ℝ)| < 1 / 8) →
      ∃ (V' : List ℂ), V'.length ≠ 0 ∧
        (∀ j : ℤ, extVert V' j ≠ extVert V' (j + 1)) ∧
        (∀ j : ℤ, segment ℝ (extVert V' j) (extVert V' (j + 1)) ⊆ U) ∧
        (∀ j₁ j₂ : ℤ, j₁ < j₂ →
          ∀ p ∈ segment ℝ (extVert V' j₁) (extVert V' (j₁ + 1)) ∩
                segment ℝ (extVert V' j₂) (extVert V' (j₂ + 1)),
            j₂ = j₁ + 1 ∧ p = extVert V' j₂) := by
    intro n; induction n with
    | zero => intro V _ hle _ hne _ _; omega
    | succ n ih =>
      intro V K hlen hLK hVne hinc hloc
      have hKne : K.length ≠ 0 := hLK ▸ hVne
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hstrict_mono : StrictMono (extIdx N K) := strictMono_int_of_lt_succ hinc
      -- Helper: any periodic list invariance reduces edge check to `[0, L)`.
      have hloc_of_sub {V' : List ℂ} {K' : List ℤ} (hLK' : V'.length = K'.length)
          (hVne' : V'.length ≠ 0)
          (h0 : ∀ i : ℕ, i < V'.length →
            ∀ w ∈ segment ℝ (extVert V' (i : ℤ)) (extVert V' ((i : ℤ) + 1)),
              w ∈ U ∧ |fRe w - (extIdx N K' (i : ℤ) : ℝ) / (N : ℝ)| < 1 / 8) :
          ∀ j : ℤ, ∀ w ∈ segment ℝ (extVert V' j) (extVert V' (j + 1)),
            w ∈ U ∧ |fRe w - (extIdx N K' j : ℝ) / (N : ℝ)| < 1 / 8 := by
        intro j w hw
        obtain ⟨hr_lt, hj_eq⟩ := int_ediv_emod_decomp j hVne'
        set q : ℤ := j / (V'.length : ℤ)
        set r : ℕ := (j % (V'.length : ℤ)).toNat
        have hU_int : ∀ (z : ℂ) (m : ℤ), z + (m : ℂ) ∈ U ↔ z ∈ U := fun z m ↦ by
          induction m using Int.induction_on with
          | zero => simp
          | succ k ihk =>
            rw [show z + (((k : ℤ) + 1 : ℤ) : ℂ) = (z + ((k : ℤ) : ℂ)) + 1 by push_cast; ring,
              hU_sh, ihk]
          | pred k ihk =>
            have h1 := hU_sh (z + ((-(k : ℤ) - 1 : ℤ) : ℂ))
            rw [show z + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = z + ((-(k : ℤ) : ℤ) : ℂ) by
              push_cast; ring] at h1
            exact h1.symm.trans ihk
        have hfRe_int : ∀ (z : ℂ) (m : ℤ), fRe (z + (m : ℂ)) = fRe z + (m : ℝ) := fun z m ↦ by
          induction m using Int.induction_on with
          | zero => simp
          | succ k ihk =>
            rw [show z + (((k : ℤ) + 1 : ℤ) : ℂ) = (z + ((k : ℤ) : ℂ)) + 1 by push_cast; ring,
              hfRe_sh, ihk]; push_cast; ring
          | pred k ihk =>
            have h1 := hfRe_sh (z + ((-(k : ℤ) - 1 : ℤ) : ℂ))
            rw [show z + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = z + ((-(k : ℤ) : ℤ) : ℂ) by
              push_cast; ring] at h1
            rw [ihk] at h1; push_cast at h1 ⊢; linarith
        have hw' : w - (q : ℂ) ∈ segment ℝ (extVert V' (r : ℤ)) (extVert V' ((r : ℤ) + 1)) := by
          rw [hj_eq, show (r : ℤ) + q * (V'.length : ℤ) + 1 = ((r : ℤ) + 1) + q * (V'.length : ℤ)
            by ring, extVert_add_mul_len hVne', extVert_add_mul_len hVne'] at hw
          rw [segment_eq_image] at hw ⊢; rcases hw with ⟨t, ht, hEq⟩
          refine ⟨t, ht, ?_⟩
          simp only [Complex.real_smul] at hEq ⊢; push_cast at hEq ⊢; linear_combination hEq
        obtain ⟨hmem, hdist⟩ := h0 r hr_lt (w - (q : ℂ)) hw'
        have hidx_eq : extIdx N K' j = extIdx N K' (r : ℤ) + q * (N : ℤ) := by
          rw [hj_eq, hLK']; exact extIdx_add_mul_len N (hLK' ▸ hVne') (r : ℤ) q
        refine ⟨(hU_int (w - (q : ℂ)) q).mpr hmem |> fun h ↦ by simpa using h, ?_⟩
        have hf_eq : fRe w = fRe (w - (q : ℂ)) + (q : ℝ) := by
          have := hfRe_int (w - (q : ℂ)) q; simpa using this
        rw [hf_eq, hidx_eq]; push_cast
        have hcalc : fRe (w - (q : ℂ)) + (q : ℝ) -
            ((extIdx N K' (r : ℤ) : ℝ) + (q : ℝ) * (N : ℝ)) / (N : ℝ) =
            fRe (w - (q : ℂ)) - (extIdx N K' (r : ℤ) : ℝ) / (N : ℝ) := by
          field_simp [hNpos.ne']; ring
        rwa [hcalc]
      -- Case 0: check for a degenerate edge `extVert V j = extVert V (j + 1)`.
      by_cases hdeg : ∃ j : ℤ, extVert V j = extVert V (j + 1)
      · rcases hdeg with ⟨j₀, hj₀⟩
        have hlen_ge2 : 2 ≤ V.length := by
          by_contra hlt; have h1 : V.length = 1 := by omega
          have h2 := extVert_add_len hVne j₀
          rw [h1] at h2; simp only [Nat.cast_one] at h2
          exact one_ne_zero (show (1 : ℂ) = 0 by linear_combination h2.symm.trans hj₀.symm)
        let VK1 := shiftChain N V K j₀
        let V1 := VK1.1; let K1 := VK1.2
        have hV1len : V1.length = V.length := List.length_ofFn
        have hK1len : K1.length = K.length := List.length_ofFn
        have hV1_01 : extVert V1 0 = extVert V1 1 := by
          rw [extVert_shiftChain N hVne, extVert_shiftChain N hVne]
          simpa [zero_add, add_comm] using hj₀
        let V' := V1.tail; let K' := K1.tail
        have hV'len : V'.length = V.length - 1 := by simp [V', hV1len]
        have hK'len : K'.length = K.length - 1 := by simp [K', hK1len]
        have hV'ne : V'.length ≠ 0 := by omega
        have hK'ne : K'.length ≠ 0 := by omega
        have hLK' : V'.length = K'.length := by omega
        have hV'_at : ∀ i : ℕ, i < V'.length → extVert V' (i : ℤ) = extVert V1 ((i : ℤ) + 1) := by
          intro i hi; rw [extVert_of_lt hi, List.getElem_tail]
          have hi1 : i + 1 < V1.length := by omega
          rw [← extVert_of_lt hi1]; push_cast; rfl
        have hK'_at : ∀ i : ℕ, i < K'.length → extIdx N K' (i : ℤ) = extIdx N K1 ((i : ℤ) + 1) := by
          intro i hi; rw [extIdx_of_lt N hi, List.getElem_tail]
          have hi1 : i + 1 < K1.length := by omega
          rw [← extIdx_of_lt N hi1]; push_cast; rfl
        have hV'_top : extVert V' (V'.length : ℤ) = extVert V1 (V1.length : ℤ) := by
          have h0 : extVert V' 0 = extVert V1 1 := by
            simpa using hV'_at 0 (Nat.pos_of_ne_zero hV'ne)
          rw [show (V'.length : ℤ) = 0 + (V'.length : ℤ) by ring, extVert_add_len hV'ne,
            h0, ← hV1_01, show (V1.length : ℤ) = 0 + (V1.length : ℤ) by ring,
            extVert_add_len (by omega)]
        have hK'_inc : ∀ j : ℤ, extIdx N K' j < extIdx N K' (j + 1) :=
          extIdx_lt_succ_of_fin N hK'ne fun r hr ↦ by
            rw [hK'_at r hr]
            by_cases hlast : r + 1 < K'.length
            · rw [show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by push_cast; rfl, hK'_at (r + 1) hlast,
                extIdx_shiftChain N hKne, extIdx_shiftChain N hKne]
              exact hstrict_mono (by omega)
            · rw [show (r : ℤ) + 1 = 0 + (K'.length : ℤ) by omega, extIdx_add_len N hK'ne,
                show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, hK'_at 0 (Nat.pos_of_ne_zero hK'ne),
                extIdx_shiftChain N hKne, extIdx_shiftChain N hKne]
              have h1 := extIdx_add_len N hKne (((0 : ℕ) : ℤ) + 1 + j₀)
              rw [← h1]
              exact hstrict_mono (by omega)
        refine ih V' K' (by omega) hLK' hV'ne hK'_inc (hloc_of_sub hLK' hV'ne fun i hi w hw ↦ ?_)
        rw [hV'_at i hi, extVert_shiftChain N hVne] at hw
        rw [hK'_at i (hLK' ▸ hi), extIdx_shiftChain N hKne]
        by_cases hlast : i + 1 < V'.length
        · rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; rfl, hV'_at (i + 1) hlast,
            extVert_shiftChain N hVne] at hw
          push_cast at hw
          exact hloc ((i : ℤ) + 1 + j₀) w (by simpa [add_assoc, add_comm, add_left_comm] using hw)
        · have hnext : extVert V' ((i : ℤ) + 1) = extVert V (((i : ℤ) + 1 + j₀) + 1) := by
            rw [show (i : ℤ) + 1 = (V'.length : ℤ) by omega, hV'_top, extVert_shiftChain N hVne]
            congr 1; omega
          rw [hnext] at hw; exact hloc ((i : ℤ) + 1 + j₀) w hw
      · push Not at hdeg
        -- Case 1: check for any improper intersection between edges `j₁ < j₂`.
        by_cases hint : ∃ j₁ j₂ : ℤ, j₁ < j₂ ∧
            ∃ p ∈ segment ℝ (extVert V j₁) (extVert V (j₁ + 1)) ∩
                  segment ℝ (extVert V j₂) (extVert V (j₂ + 1)),
              ¬(j₂ = j₁ + 1 ∧ p = extVert V j₂)
        · rcases hint with ⟨j₁, j₂, hj₁₂, p, ⟨hp1, hp2⟩, hnot_triv⟩
          -- Localization gives `extIdx N K j₂ - extIdx N K j₁ < N / 4`, hence `j₂ < j₁ + V.length`.
          have hdiff_idx : extIdx N K j₂ - extIdx N K j₁ < (N : ℤ) := by
            have h1 := (hloc j₁ p hp1).2; have h2 := (hloc j₂ p hp2).2
            have h3 : |(extIdx N K j₂ : ℝ) / (N : ℝ) - (extIdx N K j₁ : ℝ) / (N : ℝ)| < 1 / 4 := by
              have htri := abs_sub_le ((extIdx N K j₂ : ℝ) / (N : ℝ)) (fRe p)
                ((extIdx N K j₁ : ℝ) / (N : ℝ))
              rw [abs_sub_comm ((extIdx N K j₂ : ℝ) / (N : ℝ)) (fRe p)] at htri
              linarith
            have h4 : ((extIdx N K j₂ - extIdx N K j₁ : ℤ) : ℝ) < (N : ℝ) := by
              have hlt := (abs_lt.mp h3).2
              rw [← sub_div, div_lt_iff₀ hNpos] at hlt
              push_cast; linarith
            exact_mod_cast h4
          have hj₂_lt : j₂ < j₁ + (V.length : ℤ) := by
            by_contra hge; push Not at hge
            have hle := hstrict_mono.monotone (show j₁ + (K.length : ℤ) ≤ j₂ by omega)
            rw [extIdx_add_len N hKne] at hle; omega
          -- Shift so `j₁ = 0` and let `d := (j₂ - j₁).toNat` (`1 ≤ d < V.length`).
          let VK1 := shiftChain N V K j₁
          let V1 := VK1.1; let K1 := VK1.2
          have hV1len : V1.length = V.length := List.length_ofFn
          have hK1len : K1.length = K.length := List.length_ofFn
          let d : ℕ := (j₂ - j₁).toNat
          have hd_pos : 1 ≤ d := by omega
          have hd_lt : d < V1.length := by omega
          have hd_eq : (d : ℤ) = j₂ - j₁ := Int.toNat_of_nonneg (by omega)
          have hp1' : p ∈ segment ℝ (extVert V1 0) (extVert V1 1) := by
            rw [extVert_shiftChain N hVne, extVert_shiftChain N hVne]; simpa [add_comm] using hp1
          have hp2' : p ∈ segment ℝ (extVert V1 (d : ℤ)) (extVert V1 ((d : ℤ) + 1)) := by
            rw [extVert_shiftChain N hVne, extVert_shiftChain N hVne, hd_eq]
            have h1 : j₂ - j₁ + j₁ = j₂ := by ring
            have h2 : j₂ - j₁ + 1 + j₁ = j₂ + 1 := by ring
            rw [h1, h2]; exact hp2
          by_cases hd1 : d = 1
          · -- Adjacent fold-back: `segment (extVert V1 0) (extVert V1 2)` lies in edge 0 or edge 1!
            have hp_ne : p ≠ extVert V1 1 := fun h ↦ hnot_triv ⟨by omega, by
              rw [extVert_shiftChain N hVne] at h; rw [h]; congr 1; omega⟩
            have hp2'' : p ∈ segment ℝ (extVert V1 1) (extVert V1 2) := by
              rw [hd1] at hp2'; simpa using hp2'
            have hV1_ge2 : 2 ≤ V1.length := by omega
            -- Delete vertex `1` from `V1`, and delete either `K1[1]` or `K1[0]` depending on which
            -- edge contains `segment ℝ (extVert V1 0) (extVert V1 2)`.
            let V' : List ℂ := V1.eraseIdx 1
            have hV'len : V'.length = V.length - 1 := by
              rw [List.length_eraseIdx_of_lt (by omega), hV1len]
            have hV'ne : V'.length ≠ 0 := by omega
            have hV'_at : ∀ i : ℕ, i < V'.length →
                extVert V' (i : ℤ) = if i = 0 then extVert V1 0 else extVert V1 ((i : ℤ) + 1) := by
              intro i hi; rw [extVert_of_lt hi]; dsimp only [V']
              rw [List.getElem_eraseIdx]
              split_ifs with h1 h0 h0
              · have hi0 : i = 0 := by omega
                subst hi0; rw [← extVert_of_lt (i := 0) (by omega)]; rfl
              · omega
              · omega
              · rw [← extVert_of_lt (i := i + 1) (by omega)]; push_cast; rfl
            have hV'_top : extVert V' (V'.length : ℤ) = extVert V1 (V1.length : ℤ) := by
              have h0 : extVert V' 0 = extVert V1 0 := by
                simpa using hV'_at 0 (Nat.pos_of_ne_zero hV'ne)
              rw [show (V'.length : ℤ) = 0 + (V'.length : ℤ) by ring, extVert_add_len hV'ne, h0,
                show (V1.length : ℤ) = 0 + (V1.length : ℤ) by ring, extVert_add_len (by omega)]
            have hfold := segment_subset_of_inter_ne_mid hp_ne hp1' hp2''
            -- Helper: erase index `idx_drop ∈ {0, 1}` from `K1` preserves strict monotonicity!
            have hK_erase_inc (idx_drop : ℕ) (hidx : idx_drop < 2) :
                let K' := K1.eraseIdx idx_drop
                K'.length = V'.length ∧
                (∀ j : ℤ, extIdx N K' j < extIdx N K' (j + 1)) ∧
                (∀ i : ℕ, i < K'.length →
                  extIdx N K' (i : ℤ) =
                    if i < idx_drop then extIdx N K1 (i : ℤ) else extIdx N K1 ((i : ℤ) + 1)) := by
              intro K'
              have hK'len : K'.length = V'.length := by
                rw [List.length_eraseIdx_of_lt (by omega), hK1len, ← hLK, hV'len]
              have hK'ne : K'.length ≠ 0 := hK'len ▸ hV'ne
              have hK'_at : ∀ i : ℕ, i < K'.length →
                  extIdx N K' (i : ℤ) =
                    if i < idx_drop then extIdx N K1 (i : ℤ) else extIdx N K1 ((i : ℤ) + 1) := by
                intro i hi; rw [extIdx_of_lt N hi]; dsimp only [K']
                rw [List.getElem_eraseIdx]
                split_ifs with hlt
                · rw [← extIdx_of_lt N (i := i) (by omega)]
                · rw [← extIdx_of_lt N (i := i + 1) (by omega)]; push_cast; rfl
              refine ⟨hK'len, extIdx_lt_succ_of_fin N hK'ne fun r hr ↦ ?_, hK'_at⟩
              rw [hK'_at r hr]
              by_cases hlast : r + 1 < K'.length
              · rw [show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by push_cast; rfl, hK'_at (r + 1) hlast]
                split_ifs
                · rw [extIdx_shiftChain N hKne, extIdx_shiftChain N hKne]
                  exact hstrict_mono (by omega)
                · rw [extIdx_shiftChain N hKne, extIdx_shiftChain N hKne]
                  exact hstrict_mono (by omega)
                · omega
                · rw [extIdx_shiftChain N hKne, extIdx_shiftChain N hKne]
                  exact hstrict_mono (by omega)
              · rw [show (r : ℤ) + 1 = 0 + (K'.length : ℤ) by omega, extIdx_add_len N hK'ne,
                  show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, hK'_at 0 (Nat.pos_of_ne_zero hK'ne)]
                split_ifs
                · rw [extIdx_shiftChain N hKne, extIdx_shiftChain N hKne]
                  have h1 := extIdx_add_len N hKne (((0 : ℕ) : ℤ) + j₁)
                  rw [← h1]; exact hstrict_mono (by omega)
                · rw [extIdx_shiftChain N hKne, extIdx_shiftChain N hKne]
                  have h1 := extIdx_add_len N hKne (((0 : ℕ) : ℤ) + 1 + j₁)
                  rw [← h1]; exact hstrict_mono (by omega)
                · rw [extIdx_shiftChain N hKne, extIdx_shiftChain N hKne]
                  have h1 := extIdx_add_len N hKne (((0 : ℕ) : ℤ) + j₁)
                  rw [← h1]; exact hstrict_mono (by omega)
                · rw [extIdx_shiftChain N hKne, extIdx_shiftChain N hKne]
                  have h1 := extIdx_add_len N hKne (((0 : ℕ) : ℤ) + 1 + j₁)
                  rw [← h1]; exact hstrict_mono (by omega)
            rcases hfold with hsub0 | hsub1
            · obtain ⟨hK'len, hK'_inc, hK'_at⟩ := hK_erase_inc 1 (by omega)
              refine ih V' (K1.eraseIdx 1) (by omega) hK'len.symm hV'ne hK'_inc
                (hloc_of_sub hK'len.symm hV'ne fun i hi w hw ↦ ?_)
              rw [hV'_at i hi] at hw; rw [hK'_at i (hK'len ▸ hi)]
              by_cases h0 : i = 0
              · subst h0; simp only [↓reduceIte, zero_lt_one, Nat.cast_zero, zero_add] at hw ⊢
                rw [extIdx_shiftChain N hKne, zero_add]
                have hw' : w ∈ segment ℝ (extVert V1 0) (extVert V1 1) := by
                  by_cases hlt1 : 1 < V'.length
                  · rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, hV'_at 1 hlt1] at hw
                    simp only [one_ne_zero, ↓reduceIte] at hw; exact hsub0 hw
                  · have hV1_2 : V1.length = 2 := by omega
                    rw [show (1 : ℤ) = (V'.length : ℤ) by omega, hV'_top, hV1_2] at hw
                    exact hsub0 hw
                rw [extVert_shiftChain N hVne, extVert_shiftChain N hVne] at hw'
                exact hloc j₁ w (by simpa [add_comm] using hw')
              · simp only [h0, ↓reduceIte] at hw
                simp only [show ¬(i < 1) by omega, ↓reduceIte]
                rw [extVert_shiftChain N hVne] at hw; rw [extIdx_shiftChain N hKne]
                by_cases hlast : i + 1 < V'.length
                · rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; rfl,
                    hV'_at (i + 1) hlast] at hw
                  simp only [Nat.add_one_ne_zero, ↓reduceIte] at hw
                  rw [extVert_shiftChain N hVne] at hw
                  exact hloc ((i : ℤ) + 1 + j₁) w
                    (by simpa [add_assoc, add_comm, add_left_comm] using hw)
                · have hnext : extVert V' ((i : ℤ) + 1) = extVert V (((i : ℤ) + 1 + j₁) + 1) := by
                    rw [show (i : ℤ) + 1 = (V'.length : ℤ) by omega, hV'_top,
                      extVert_shiftChain N hVne]
                    congr 1; omega
                  rw [hnext] at hw; exact hloc ((i : ℤ) + 1 + j₁) w hw
            · obtain ⟨hK'len, hK'_inc, hK'_at⟩ := hK_erase_inc 0 (by omega)
              refine ih V' (K1.eraseIdx 0) (by omega) hK'len.symm hV'ne hK'_inc
                (hloc_of_sub hK'len.symm hV'ne fun i hi w hw ↦ ?_)
              rw [hV'_at i hi] at hw; rw [hK'_at i (hK'len ▸ hi)]
              simp only [Nat.not_lt_zero, ↓reduceIte]
              rw [extIdx_shiftChain N hKne]
              by_cases h0 : i = 0
              · subst h0; simp only [↓reduceIte, Nat.cast_zero, zero_add] at hw ⊢
                have hw' : w ∈ segment ℝ (extVert V1 1) (extVert V1 2) := by
                  by_cases hlt1 : 1 < V'.length
                  · rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, hV'_at 1 hlt1] at hw
                    simp only [one_ne_zero, ↓reduceIte] at hw; exact hsub1 hw
                  · have hV1_2 : V1.length = 2 := by omega
                    rw [show (1 : ℤ) = (V'.length : ℤ) by omega, hV'_top, hV1_2] at hw
                    exact hsub1 hw
                rw [extVert_shiftChain N hVne, extVert_shiftChain N hVne] at hw'
                exact hloc (1 + j₁) w (by simpa [add_assoc, add_comm, add_left_comm] using hw')
              · simp only [h0, ↓reduceIte] at hw
                rw [extVert_shiftChain N hVne] at hw
                by_cases hlast : i + 1 < V'.length
                · rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; rfl,
                    hV'_at (i + 1) hlast] at hw
                  simp only [Nat.add_one_ne_zero, ↓reduceIte] at hw
                  rw [extVert_shiftChain N hVne] at hw
                  exact hloc ((i : ℤ) + 1 + j₁) w
                    (by simpa [add_assoc, add_comm, add_left_comm] using hw)
                · have hnext : extVert V' ((i : ℤ) + 1) = extVert V (((i : ℤ) + 1 + j₁) + 1) := by
                    rw [show (i : ℤ) + 1 = (V'.length : ℤ) by omega, hV'_top,
                      extVert_shiftChain N hVne]
                    congr 1; omega
                  rw [hnext] at hw; exact hloc ((i : ℤ) + 1 + j₁) w hw
          · -- Non-adjacent intersection (`2 ≤ d < V1.length`): shortcut `[0, ..., d]` through `p`!
            have hd_ge2 : 2 ≤ d := by omega
            let V' : List ℂ := [extVert V1 0, p] ++ V1.drop (d + 1)
            let K' : List ℤ := [extIdx N K1 0, extIdx N K1 (d : ℤ)] ++ K1.drop (d + 1)
            have hV'len : V'.length = V.length - d + 1 := by simp [V', hV1len]; omega
            have hK'len : K'.length = K.length - d + 1 := by simp [K', hK1len]; omega
            have hV'ne : V'.length ≠ 0 := by omega
            have hK'ne : K'.length ≠ 0 := by omega
            have hLK' : V'.length = K'.length := by omega
            have hV'_0 : extVert V' 0 = extVert V1 0 := by
              rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, extVert_of_lt (by omega)]; simp [V']
            have hV'_1 : extVert V' 1 = p := by
              rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, extVert_of_lt (by omega)]; simp [V']
            have hV'_ge2 : ∀ i : ℕ, 2 ≤ i → i < V'.length →
                extVert V' (i : ℤ) = extVert V1 ((i : ℤ) + (d : ℤ) - 1) := by
              intro i hi2 hi; rw [extVert_of_lt hi]
              have hget : V'[i] = V1[d + 1 + (i - 2)]'(by omega) := by
                dsimp only [V']; rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_cons, List.length_nil, List.getElem_drop]
              rw [hget, ← extVert_of_lt (by omega)]; congr 1; omega
            have hV'_top : extVert V' (V'.length : ℤ) = extVert V1 (V1.length : ℤ) := by
              rw [show (V'.length : ℤ) = 0 + (V'.length : ℤ) by ring, extVert_add_len hV'ne, hV'_0,
                show (V1.length : ℤ) = 0 + (V1.length : ℤ) by ring, extVert_add_len (by omega)]
            have hK'_0 : extIdx N K' 0 = extIdx N K1 0 := by
              rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, extIdx_of_lt N (by omega)]; simp [K']
            have hK'_1 : extIdx N K' 1 = extIdx N K1 (d : ℤ) := by
              rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, extIdx_of_lt N (by omega)]; simp [K']
            have hK'_ge2 : ∀ i : ℕ, 2 ≤ i → i < K'.length →
                extIdx N K' (i : ℤ) = extIdx N K1 ((i : ℤ) + (d : ℤ) - 1) := by
              intro i hi2 hi; rw [extIdx_of_lt N hi]
              have hget : K'[i] = K1[d + 1 + (i - 2)]'(by omega) := by
                dsimp only [K']; rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_cons, List.length_nil, List.getElem_drop]
              rw [hget, ← extIdx_of_lt N (by omega)]; congr 1; omega
            have hK'_inc : ∀ j : ℤ, extIdx N K' j < extIdx N K' (j + 1) :=
              extIdx_lt_succ_of_fin N hK'ne fun r hr ↦ by
                rcases eq_or_ne r 0 with rfl | hr0
                · rw [show ((0 : ℕ) : ℤ) = 0 by rfl, zero_add, hK'_0, hK'_1,
                    extIdx_shiftChain N hKne, extIdx_shiftChain N hKne]
                  exact hstrict_mono (by omega)
                · rcases eq_or_ne r 1 with rfl | hr1
                  · rw [show ((1 : ℕ) : ℤ) = 1 by rfl, hK'_1]
                    by_cases h2lt : 2 < K'.length
                    · rw [show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by rfl, hK'_ge2 2 le_rfl h2lt,
                        extIdx_shiftChain N hKne, extIdx_shiftChain N hKne]
                      exact hstrict_mono (by omega)
                    · rw [show (1 : ℤ) + 1 = 0 + (K'.length : ℤ) by omega, extIdx_add_len N hK'ne,
                        hK'_0, extIdx_shiftChain N hKne, extIdx_shiftChain N hKne,
                        ← extIdx_add_len N hKne]
                      exact hstrict_mono (by omega)
                  · rw [hK'_ge2 r (by omega) hr]
                    by_cases hlast : r + 1 < K'.length
                    · rw [show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by push_cast; rfl,
                        hK'_ge2 (r + 1) (by omega) hlast, extIdx_shiftChain N hKne,
                        extIdx_shiftChain N hKne]
                      exact hstrict_mono (by omega)
                    · rw [show (r : ℤ) + 1 = 0 + (K'.length : ℤ) by omega, extIdx_add_len N hK'ne,
                        hK'_0, extIdx_shiftChain N hKne, extIdx_shiftChain N hKne,
                        ← extIdx_add_len N hKne]
                      exact hstrict_mono (by omega)
            refine ih V' K' (by omega) hLK' hV'ne hK'_inc
              (hloc_of_sub hLK' hV'ne fun i hi w hw ↦ ?_)
            rcases eq_or_ne i 0 with rfl | hi0
            · rw [show ((0 : ℕ) : ℤ) = 0 by rfl, zero_add, hV'_0, hV'_1] at hw
              rw [show ((0 : ℕ) : ℤ) = 0 by rfl, hK'_0, extIdx_shiftChain N hKne, zero_add]
              have hw' := (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hp1' hw
              rw [extVert_shiftChain N hVne, extVert_shiftChain N hVne] at hw'
              exact hloc j₁ w (by simpa [add_comm] using hw')
            · rcases eq_or_ne i 1 with rfl | hi1
              · rw [show ((1 : ℕ) : ℤ) = 1 by rfl, hV'_1] at hw
                rw [show ((1 : ℕ) : ℤ) = 1 by rfl, hK'_1, extIdx_shiftChain N hKne]
                have hnext : extVert V' (1 + 1) = extVert V1 ((d : ℤ) + 1) := by
                  by_cases h2lt : 2 < V'.length
                  · rw [show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by rfl, hV'_ge2 2 le_rfl h2lt]
                    congr 1; ring
                  · rw [show (1 : ℤ) + 1 = (V'.length : ℤ) by omega, hV'_top]; congr 1; omega
                rw [hnext] at hw
                have hw' := (convex_segment _ _).segment_subset hp2' (right_mem_segment ℝ _ _) hw
                rw [extVert_shiftChain N hVne, extVert_shiftChain N hVne] at hw'
                exact hloc ((d : ℤ) + j₁) w
                  (by simpa [add_assoc, add_comm, add_left_comm] using hw')
              · rw [hV'_ge2 i (by omega) hi] at hw
                rw [hK'_ge2 i (by omega) (hLK' ▸ hi), extIdx_shiftChain N hKne]
                have hnext : extVert V' ((i : ℤ) + 1) = extVert V1 ((i : ℤ) + (d : ℤ)) := by
                  by_cases hlast : i + 1 < V'.length
                  · rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; rfl,
                      hV'_ge2 (i + 1) (by omega) hlast]; congr 1; push_cast; ring
                  · rw [show (i : ℤ) + 1 = (V'.length : ℤ) by omega, hV'_top]; congr 1; omega
                rw [hnext, extVert_shiftChain N hVne, extVert_shiftChain N hVne] at hw
                exact hloc ((i : ℤ) + (d : ℤ) - 1 + j₁) w
                  (by simpa [sub_add_cancel, add_assoc, add_comm, add_left_comm] using hw)
        · push Not at hint
          exact ⟨V, hVne, hdeg, fun j w hw ↦ (hloc j w hw).1, hint⟩
  exact hind V₀.length V₀ K₀ le_rfl hL₀ hne₀ hinc₀ hloc₀

/-- Piecewise-linear parametrization of a nonempty periodic vertex list `V : List ℂ`,
mapping `[j / L, (j + 1) / L]` affinely onto `segment ℝ (extVert V j) (extVert V (j + 1))`. -/
private noncomputable def plCurve (V : List ℂ) (t : ℝ) : ℂ :=
  let L : ℝ := (V.length : ℝ)
  let j : ℤ := ⌊t * L⌋
  let u : ℝ := Int.fract (t * L)
  (1 - u) • extVert V j + u • extVert V (j + 1)

private lemma plCurve_quasi_periodic {V : List ℂ} (hV : V.length ≠ 0) (t : ℝ) :
    plCurve V (t + 1) = plCurve V t + 1 := by
  dsimp only [plCurve]
  have h1 : (t + 1) * (V.length : ℝ) = t * (V.length : ℝ) + ((V.length : ℤ) : ℝ) := by
    push_cast; ring
  rw [h1, Int.floor_add_intCast, Int.fract_add_intCast,
    show ⌊t * (V.length : ℝ)⌋ + (V.length : ℤ) + 1 = (⌊t * (V.length : ℝ)⌋ + 1) + (V.length : ℤ)
      by ring,
    extVert_add_len hV, extVert_add_len hV]
  simp only [Complex.real_smul]; push_cast; ring

private lemma plCurve_at_div {V : List ℂ} (hV : V.length ≠ 0) (j : ℤ) :
    plCurve V ((j : ℝ) / (V.length : ℝ)) = extVert V j := by
  have hLp : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
  dsimp only [plCurve]
  rw [div_mul_cancel₀ _ hLp.ne', Int.floor_intCast, Int.fract_intCast]
  simp

private lemma plCurve_on_edge {V : List ℂ} (hV : V.length ≠ 0) (j : ℤ) {t : ℝ}
    (ht : t ∈ Icc ((j : ℝ) / (V.length : ℝ)) (((j : ℝ) + 1) / (V.length : ℝ))) :
    plCurve V t = (1 - (t * (V.length : ℝ) - (j : ℝ))) • extVert V j +
      (t * (V.length : ℝ) - (j : ℝ)) • extVert V (j + 1) := by
  have hLp : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
  have hlo : (j : ℝ) ≤ t * (V.length : ℝ) := (div_le_iff₀ hLp).mp ht.1
  have hhi : t * (V.length : ℝ) ≤ (j : ℝ) + 1 := (le_div_iff₀ hLp).mp ht.2
  rcases eq_or_lt_of_le hhi with hEq | hlt
  · have htEq : t = (((j + 1 : ℤ) : ℝ)) / (V.length : ℝ) := by
      push_cast; exact (eq_div_iff hLp.ne').mpr hEq
    rw [hEq, htEq, plCurve_at_div hV (j + 1)]; simp
  · have hfl : ⌊t * (V.length : ℝ)⌋ = j := Int.floor_eq_iff.mpr ⟨hlo, hlt⟩
    dsimp only [plCurve]; rw [Int.fract, hfl]

private lemma continuous_plCurve {V : List ℂ} (hV : V.length ≠ 0) : Continuous (plCurve V) := by
  have hLp : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
  rw [continuous_iff_continuousAt]; intro t
  let j : ℤ := ⌊t * (V.length : ℝ)⌋
  let I_L : Set ℝ := Icc (((j - 1 : ℤ) : ℝ) / (V.length : ℝ)) ((j : ℝ) / (V.length : ℝ))
  let I_R : Set ℝ := Icc ((j : ℝ) / (V.length : ℝ)) (((j : ℝ) + 1) / (V.length : ℝ))
  have hcont_seg (m : ℤ) : ContinuousOn (plCurve V)
      (Icc ((m : ℝ) / (V.length : ℝ)) (((m : ℝ) + 1) / (V.length : ℝ))) := by
    refine ContinuousOn.congr (f := fun s ↦ (1 - (s * (V.length : ℝ) - (m : ℝ))) • extVert V m +
      (s * (V.length : ℝ) - (m : ℝ)) • extVert V (m + 1)) (by fun_prop) fun s hs ↦
      plCurve_on_edge hV m hs
  have hcont_union : ContinuousOn (plCurve V) (I_L ∪ I_R) := by
    have hL : ContinuousOn (plCurve V) I_L := by
      have hEq : (((j - 1 : ℤ) : ℝ) + 1) / (V.length : ℝ) = (j : ℝ) / (V.length : ℝ) := by
        push_cast; ring
      simpa [I_L, hEq] using hcont_seg (j - 1)
    exact ContinuousOn.union_of_isClosed hL (hcont_seg j) isClosed_Icc isClosed_Icc
  have hmem : I_L ∪ I_R ∈ 𝓝 t := by
    refine Filter.mem_of_superset (Ioo_mem_nhds
      (show (((j - 1 : ℤ) : ℝ)) / (V.length : ℝ) < t by
        rw [div_lt_iff₀ hLp]; push_cast; linarith [Int.floor_le (t * (V.length : ℝ))])
      (show t < ((j : ℝ) + 1) / (V.length : ℝ) by
        rw [lt_div_iff₀ hLp]; exact Int.lt_floor_add_one (t * (V.length : ℝ)))) fun s hs ↦ ?_
    rcases le_or_gt s ((j : ℝ) / (V.length : ℝ)) with h | h
    · exact Or.inl ⟨hs.1.le, h⟩
    · exact Or.inr ⟨h.le, hs.2.le⟩
  exact hcont_union.continuousAt hmem

/-- Step 1a (polygonal approximation): given a `ℤ²`-equivariant homeomorphism `F : ℂ ≃ₜ ℂ`, there
exist a generic level `y₀ ∈ (0, 1)` and a simple `1`-quasi-periodic polygonal meridian curve
`γ : ℝ → ℂ` lying inside the bicollar tube `F '' {-1/4 < im < 1/4}` and satisfying
`IsTorusMeridianCurve y₀ γ`. -/
theorem exists_polygonal_torus_meridian (F : ℂ ≃ₜ ℂ)
    (hFshift : ∀ (z : ℂ) (m n : ℤ),
      F (z + (m : ℂ) + (n : ℂ) * Complex.I) = F z + (m : ℂ) + (n : ℂ) * Complex.I) :
    ∃ (y₀ : ℝ) (γ : ℝ → ℂ),
      0 < y₀ ∧ y₀ < 1 ∧
      IsTorusMeridianCurve y₀ γ ∧
      (∀ t : ℝ, γ t ∈ F '' {z : ℂ | -1 / 4 < z.im ∧ z.im < 1 / 4}) := by
  classical
  have hFsymm_shift : ∀ (z : ℂ) (m n : ℤ),
      F.symm (z + (m : ℂ) + (n : ℂ) * Complex.I) = F.symm z + (m : ℂ) + (n : ℂ) * Complex.I := by
    intro z m n; apply F.injective
    rw [F.apply_symm_apply, hFshift, F.apply_symm_apply]
  let S_tube : Set ℂ := {z : ℂ | -1 / 4 < z.im ∧ z.im < 1 / 4}
  let U_tube : Set ℂ := F '' S_tube
  have hS_open : IsOpen S_tube :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hU_open : IsOpen U_tube := F.isOpenMap _ hS_open
  have hU_sh : ∀ z : ℂ, z + 1 ∈ U_tube ↔ z ∈ U_tube := fun z ↦ by
    constructor
    · rintro ⟨w, hw, hEq⟩
      refine ⟨w - 1, by simpa [S_tube] using hw, ?_⟩
      have := hFshift (w - 1) 1 0; simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero,
        sub_add_cancel] at this; linear_combination this.symm.trans hEq
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w + 1, by simpa [S_tube] using hw, ?_⟩
      have := hFshift w 1 0; simpa using this
  have hU_disj_im : ∀ (n : ℤ), n ≠ 0 → ∀ z w : ℂ, z ∈ U_tube → w ∈ U_tube →
      z + (n : ℂ) * Complex.I ≠ w := by
    rintro n hn _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hEq
    have h1 : F (a + (n : ℂ) * Complex.I) = F b := by
      have := hFshift a 0 n; simp only [Int.cast_zero, add_zero] at this
      exact this.trans hEq
    have hab := congrArg Complex.im (F.injective h1)
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.I_im, mul_one,
      Complex.intCast_im, Complex.I_re, mul_zero, add_zero] at hab
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hdiff : |(n : ℝ)| ≤ |b.im| + |a.im| := by
      have := abs_sub b.im a.im; rw [show b.im - a.im = (n : ℝ) by linarith] at this; exact this
    have ha' : |a.im| < 1 / 4 := abs_lt.mpr ⟨by linarith [ha.1], ha.2⟩
    have hb' : |b.im| < 1 / 4 := abs_lt.mpr ⟨by linarith [hb.1], hb.2⟩
    linarith
  let K : Set ℂ := (fun x : ℝ ↦ F (x : ℂ)) '' Icc (0 : ℝ) 1
  have hK_cpt : IsCompact K := isCompact_Icc.image (F.continuous.comp Complex.continuous_ofReal)
  have hK_sub : K ⊆ U_tube := by
    rintro _ ⟨x, -, rfl⟩; exact ⟨(x : ℂ), by simp [S_tube]; norm_num, rfl⟩
  obtain ⟨δ₁, hδ₁p, hthick₁⟩ := hK_cpt.exists_thickening_subset_open hU_open hK_sub
  have hcl_cpt : IsCompact (closure (thickening (δ₁ / 2) K)) :=
    (hK_cpt.isBounded.thickening).isCompact_closure
  obtain ⟨δ₂', hδ₂'p, huc_symm⟩ := Metric.uniformContinuousOn_iff.mp
    (hcl_cpt.uniformContinuousOn_of_continuous F.symm.continuous.continuousOn) (1 / 8) (by norm_num)
  let δ₂ : ℝ := min δ₂' (δ₁ / 2)
  have hδ₂p : 0 < δ₂ := lt_min hδ₂'p (half_pos hδ₁p)
  obtain ⟨η, hηp, huc_F⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (F.continuous.comp Complex.continuous_ofReal).continuousOn) δ₂ hδ₂p
  let N : ℕ := max 8 (Nat.ceil (2 / η) + 1)
  have hN8 : 8 ≤ N := le_max_left _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_inv : 1 / (N : ℝ) < η := by
    have h1 : 2 / η < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by
      exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right 8 _))
    rw [div_lt_iff₀ hNpos]; have := (div_lt_iff₀ hηp).mp h1; linarith
  let V₀ : List ℂ := List.ofFn fun i : Fin N ↦ F (((i : ℝ) / (N : ℝ) : ℝ) : ℂ)
  let K₀ : List ℤ := List.ofFn fun i : Fin N ↦ (i : ℤ)
  have hV₀len : V₀.length = N := List.length_ofFn
  have hK₀len : K₀.length = N := List.length_ofFn
  have hV₀_ext : ∀ j : ℤ, extVert V₀ j = F (((j : ℝ) / (N : ℝ) : ℝ) : ℂ) := fun j ↦ by
    obtain ⟨hr_lt, hj_int⟩ := int_ediv_emod_decomp j (show N ≠ 0 by omega)
    set q := j / (N : ℤ); set r := (j % (N : ℤ)).toNat
    have hj_eq : (j : ℝ) / (N : ℝ) = (r : ℝ) / (N : ℝ) + (q : ℝ) := by
      have h3 : (j : ℝ) = (r : ℝ) + (q : ℝ) * (N : ℝ) := by exact_mod_cast hj_int
      rw [h3]; field_simp [hNpos.ne']
    simp only [extVert, hV₀len, show N ≠ 0 by omega, ↓reduceDIte, V₀, List.getElem_ofFn]
    rw [hj_eq]; push_cast
    have hsh := hFshift (((r : ℝ) / (N : ℝ) : ℝ) : ℂ) q 0
    simpa using hsh.symm
  have hK₀_ext : ∀ j : ℤ, extIdx N K₀ j = j := fun j ↦ by
    obtain ⟨-, hj_int⟩ := int_ediv_emod_decomp j (show N ≠ 0 by omega)
    simp only [extIdx, hK₀len, show N ≠ 0 by omega, ↓reduceDIte, K₀, List.getElem_ofFn]
    linarith
  have hloc₀ : ∀ j : ℤ, ∀ w ∈ segment ℝ (extVert V₀ j) (extVert V₀ (j + 1)),
      w ∈ U_tube ∧ |(F.symm w).re - (extIdx N K₀ j : ℝ) / (N : ℝ)| < 1 / 8 := by
    intro j w hw
    obtain ⟨hr_lt, hj_eq⟩ := int_ediv_emod_decomp j (show N ≠ 0 by omega)
    set q := j / (N : ℤ); set r := (j % (N : ℤ)).toNat
    let x₁ : ℝ := (r : ℝ) / (N : ℝ); let x₂ : ℝ := ((r + 1 : ℕ) : ℝ) / (N : ℝ)
    have hx₁ : x₁ ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hr_lt.le)⟩
    have hx₂ : x₂ ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hr_lt)⟩
    have hdist_x : dist x₁ x₂ < η := by
      rw [Real.dist_eq, show x₁ - x₂ = -(1 / (N : ℝ)) by dsimp only [x₁, x₂]; push_cast; ring,
        abs_neg, abs_of_pos (one_div_pos.mpr hNpos)]; exact hN_inv
    have hdist_F : dist (F (x₁ : ℂ)) (F (x₂ : ℂ)) < δ₂ := huc_F x₁ hx₁ x₂ hx₂ hdist_x
    have hvj : extVert V₀ j = F (x₁ : ℂ) + (q : ℂ) := by
      rw [hV₀_ext]
      have h1 : (j : ℝ) / (N : ℝ) = x₁ + (q : ℝ) := by
        rw [hj_eq]; dsimp only [x₁]; push_cast; field_simp [hNpos.ne']
      rw [h1]; push_cast; simpa using hFshift (x₁ : ℂ) q 0
    have hvj1 : extVert V₀ (j + 1) = F (x₂ : ℂ) + (q : ℂ) := by
      rw [hV₀_ext]
      have h1 : ((j + 1 : ℤ) : ℝ) / (N : ℝ) = x₂ + (q : ℝ) := by
        rw [hj_eq]; dsimp only [x₂]; push_cast; field_simp [hNpos.ne']; ring
      rw [h1]; push_cast; simpa using hFshift (x₂ : ℂ) q 0
    rw [hvj, hvj1, segment_eq_image] at hw; rcases hw with ⟨t, ht, rfl⟩
    let w₀ : ℂ := (1 - t) • F (x₁ : ℂ) + t • F (x₂ : ℂ)
    have hw_eq : (1 - t) • (F (x₁ : ℂ) + (q : ℂ)) + t • (F (x₂ : ℂ) + (q : ℂ)) =
        w₀ + (q : ℂ) := by
      dsimp only [w₀]; simp only [Complex.real_smul]; push_cast; ring
    have hw₀_dist : dist w₀ (F (x₁ : ℂ)) < δ₂ := by
      rw [Complex.dist_eq, show w₀ - F (x₁ : ℂ) = t • (F (x₂ : ℂ) - F (x₁ : ℂ)) by
        dsimp only [w₀]; simp only [Complex.real_smul]; push_cast; ring,
        norm_smul, Real.norm_of_nonneg ht.1, ← Complex.dist_eq, dist_comm]
      exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt hdist_F
    have hw₀_thick : w₀ ∈ thickening (δ₁ / 2) K :=
      mem_thickening_iff.mpr ⟨F (x₁ : ℂ), ⟨x₁, hx₁, rfl⟩,
        lt_of_lt_of_le hw₀_dist (min_le_right _ _)⟩
    have hFx₁_thick : F (x₁ : ℂ) ∈ thickening (δ₁ / 2) K :=
      self_subset_thickening (half_pos hδ₁p) K ⟨x₁, hx₁, rfl⟩
    have hw₀_U : w₀ ∈ U_tube := hthick₁ (thickening_mono (by linarith) K hw₀_thick)
    have hU_int : ∀ (z : ℂ) (m : ℤ), z + (m : ℂ) ∈ U_tube ↔ z ∈ U_tube := fun z m ↦ by
      induction m using Int.induction_on with
      | zero => simp
      | succ k ihk =>
        rw [show z + (((k : ℤ) + 1 : ℤ) : ℂ) = (z + ((k : ℤ) : ℂ)) + 1 by push_cast; ring,
          hU_sh, ihk]
      | pred k ihk =>
        have h1 := hU_sh (z + ((-(k : ℤ) - 1 : ℤ) : ℂ))
        rw [show z + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = z + ((-(k : ℤ) : ℤ) : ℂ) by
          push_cast; ring] at h1
        exact h1.symm.trans ihk
    dsimp only; rw [hw_eq, hK₀_ext]
    refine ⟨(hU_int w₀ q).mpr hw₀_U, ?_⟩
    have hsymm_dist : dist (F.symm w₀) (x₁ : ℂ) < 1 / 8 := by
      have h1 := huc_symm w₀ (subset_closure hw₀_thick) (F (x₁ : ℂ)) (subset_closure hFx₁_thick)
        (lt_of_lt_of_le hw₀_dist (min_le_left _ _))
      simpa using h1
    have hsymm_q : F.symm (w₀ + (q : ℂ)) = F.symm w₀ + (q : ℂ) := by
      have := hFsymm_shift w₀ q 0; simpa using this
    have hj_div : (j : ℝ) / (N : ℝ) = x₁ + (q : ℝ) := by
      rw [hj_eq]; dsimp only [x₁]; push_cast; field_simp [hNpos.ne']
    rw [hsymm_q, hj_div]
    have hre_sub : (F.symm w₀ + (q : ℂ)).re - (x₁ + (q : ℝ)) =
        (F.symm w₀ - (x₁ : ℂ)).re := by simp
    rw [hre_sub]
    exact (Complex.abs_re_le_norm _).trans_lt (by simpa [Complex.dist_eq] using hsymm_dist)
  obtain ⟨V, hVne, hVdeg, hV_U, hV_simple⟩ := exists_simple_periodic_chain hN8 hU_sh
    (fun z ↦ by have := hFsymm_shift z 1 0; simp only [Int.cast_one, Int.cast_zero, zero_mul,
      add_zero] at this; rw [this]; simp)
    (hV₀len.trans hK₀len.symm) (by omega) (fun j ↦ by rw [hK₀_ext, hK₀_ext]; omega) hloc₀
  -- Pick `y₀ ∈ (0, 1)` avoiding the finite set `{Int.fract v.im | v ∈ V}`.
  let badY : Set ℝ := (fun v : ℂ ↦ Int.fract v.im) '' {v | v ∈ V}
  have hbad_fin : badY.Finite := V.finite_toSet.image _
  have hgood_ne : (Ioo (0 : ℝ) 1 \ badY).Nonempty :=
    ((Set.Ioo_infinite zero_lt_one).sdiff hbad_fin).nonempty
  obtain ⟨y₀, ⟨hy₀_pos, hy₀_lt1⟩, hy₀_good⟩ := hgood_ne
  have hvert_off : ∀ (j : ℤ) (k : ℤ), (extVert V j).im ≠ (k : ℝ) + y₀ := fun j k hEq ↦ by
    obtain ⟨v, hv, hvim⟩ := extVert_im_mem hVne j
    refine hy₀_good ⟨v, hv, ?_⟩
    dsimp only
    rw [← hvim, hEq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hy₀_pos.le, hy₀_lt1⟩]
  let γ : ℝ → ℂ := plCurve V
  have hLp : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hVne)
  have hγ_edge (t : ℝ) : γ t ∈ segment ℝ (extVert V ⌊t * (V.length : ℝ)⌋)
      (extVert V (⌊t * (V.length : ℝ)⌋ + 1)) := by
    rw [segment_eq_image]
    exact ⟨Int.fract (t * (V.length : ℝ)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
  have hγ_U : ∀ t : ℝ, γ t ∈ U_tube := fun t ↦ hV_U _ (hγ_edge t)
  have hγ_inj : Injective γ := by
    intro s t hEq
    wlog hst : s ≤ t generalizing s t
    · exact (this hEq.symm (le_of_not_ge hst)).symm
    let js : ℤ := ⌊s * (V.length : ℝ)⌋; let jt : ℤ := ⌊t * (V.length : ℝ)⌋
    have hjs_le : js ≤ jt := Int.floor_mono (mul_le_mul_of_nonneg_right hst hLp.le)
    rcases eq_or_lt_of_le hjs_le with hjeq | hjlt
    · have h1 : (1 - Int.fract (s * (V.length : ℝ))) • extVert V js +
          Int.fract (s * (V.length : ℝ)) • extVert V (js + 1) =
          (1 - Int.fract (t * (V.length : ℝ))) • extVert V js +
          Int.fract (t * (V.length : ℝ)) • extVert V (js + 1) := by
        simpa [γ, plCurve, js, jt, hjeq] using hEq
      have hdiff : ((Int.fract (s * (V.length : ℝ)) - Int.fract (t * (V.length : ℝ)) : ℝ) : ℂ) *
          (extVert V (js + 1) - extVert V js) = 0 := by
        simp only [Complex.real_smul] at h1; push_cast at h1 ⊢; linear_combination h1
      have hfr_eq : Int.fract (s * (V.length : ℝ)) = Int.fract (t * (V.length : ℝ)) := by
        rcases mul_eq_zero.mp hdiff with h0 | h0
        · exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
        · exact absurd (sub_eq_zero.mp h0).symm (hVdeg js)
      have hmul : s * (V.length : ℝ) = t * (V.length : ℝ) := by
        linarith [Int.floor_add_fract (s * (V.length : ℝ)),
          Int.floor_add_fract (t * (V.length : ℝ)), show (js : ℝ) = (jt : ℝ) by exact_mod_cast hjeq]
      exact mul_right_cancel₀ hLp.ne' hmul
    · obtain ⟨hnext, hp⟩ := hV_simple js jt hjlt (γ s) ⟨hγ_edge s, hEq ▸ hγ_edge t⟩
      have h1 : (1 - Int.fract (s * (V.length : ℝ))) • extVert V js +
          Int.fract (s * (V.length : ℝ)) • extVert V (js + 1) = extVert V (js + 1) := by
        simpa [γ, plCurve, js, hnext] using hp
      have hdiff : ((1 - Int.fract (s * (V.length : ℝ)) : ℝ) : ℂ) *
          (extVert V js - extVert V (js + 1)) = 0 := by
        simp only [Complex.real_smul] at h1; push_cast at h1 ⊢; linear_combination h1
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · exfalso; linarith [Complex.ofReal_eq_zero.mp h0, Int.fract_lt_one (s * (V.length : ℝ))]
      · exact absurd (sub_eq_zero.mp h0) (hVdeg js)
  -- Check `IsTorusMeridianCurve y₀ γ`: finite crossings and local segments.
  have hγ_fin : ({t ∈ Ico (0 : ℝ) 1 | ∃ k : ℤ, (γ t).im = (k : ℝ) + y₀}).Finite := by
    have hsub : {t ∈ Ico (0 : ℝ) 1 | ∃ k : ℤ, (γ t).im = (k : ℝ) + y₀} ⊆
        ⋃ i ∈ Finset.range V.length,
          {t ∈ Ico ((i : ℝ) / (V.length : ℝ)) (((i : ℝ) + 1) / (V.length : ℝ)) |
            ∃ k : ℤ, (γ t).im = (k : ℝ) + y₀} := by
      rintro t ⟨⟨ht0, ht1⟩, hk⟩
      let j : ℕ := ⌊t * (V.length : ℝ)⌋.toNat
      have hj_nn : (0 : ℤ) ≤ ⌊t * (V.length : ℝ)⌋ := Int.floor_nonneg.mpr (mul_nonneg ht0 hLp.le)
      have hj_lt : j < V.length := by
        have hlt : t * (V.length : ℝ) < (V.length : ℝ) := by nlinarith
        have hlt' : ⌊t * (V.length : ℝ)⌋ < (V.length : ℤ) :=
          Int.floor_lt.mpr (by exact_mod_cast hlt)
        omega
      refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_range.mpr hj_lt, ⟨?_, ?_⟩, hk⟩⟩
      · rw [div_le_iff₀ hLp]
        have := Int.floor_le (t * (V.length : ℝ))
        have hcast : (j : ℝ) = (⌊t * (V.length : ℝ)⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hj_nn
        linarith
      · rw [lt_div_iff₀ hLp]
        have := Int.lt_floor_add_one (t * (V.length : ℝ))
        have hcast : (j : ℝ) = (⌊t * (V.length : ℝ)⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hj_nn
        linarith
    refine ((Finset.range V.length).finite_toSet.biUnion fun i _ ↦ ?_).subset hsub
    -- On edge `i`, `(γ t).im` is affine in `t`, hitting each `k + y₀` at most once.
    let a : ℂ := extVert V (i : ℤ); let b : ℂ := extVert V ((i : ℤ) + 1)
    by_cases hab : a.im = b.im
    · have hempty : {t ∈ Ico ((i : ℝ) / (V.length : ℝ)) (((i : ℝ) + 1) / (V.length : ℝ)) |
          ∃ k : ℤ, (γ t).im = (k : ℝ) + y₀} = ∅ := by
        ext t; simp only [mem_empty_iff_false, iff_false]
        rintro ⟨ht, k, hEq⟩
        have he := plCurve_on_edge hVne (i : ℤ) ⟨ht.1, ht.2.le⟩
        have him : (γ t).im = a.im := by
          change (plCurve V t).im = a.im; rw [he]
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, a, b, hab]; ring
        exact hvert_off (i : ℤ) k (him ▸ hEq)
      rw [hempty]; exact finite_empty
    · let K_range : Finset ℤ := Finset.Icc (⌊min a.im b.im - y₀⌋ - 1) (⌈max a.im b.im - y₀⌉ + 1)
      refine (K_range.finite_toSet.image fun k : ℤ ↦
        ((i : ℝ) + ((k : ℝ) + y₀ - a.im) / (b.im - a.im)) / (V.length : ℝ)).subset ?_
      rintro t ⟨ht, k, hk⟩
      have he := plCurve_on_edge hVne (i : ℤ) ⟨ht.1, ht.2.le⟩
      set u : ℝ := t * (V.length : ℝ) - (i : ℝ)
      have hu0 : 0 ≤ u := sub_nonneg.mpr ((div_le_iff₀ hLp).mp ht.1)
      have hu1 : u ≤ 1 := by linarith [(lt_div_iff₀ hLp).mp ht.2]
      have him : (γ t).im = (1 - u) * a.im + u * b.im := by
        change (plCurve V t).im = _; rw [he]
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, a, b, u, Int.cast_natCast]
      have hk_bd : min a.im b.im ≤ (k : ℝ) + y₀ ∧ (k : ℝ) + y₀ ≤ max a.im b.im := by
        rw [← hk, him]; constructor
        · calc min a.im b.im = (1 - u) * min a.im b.im + u * min a.im b.im := by ring
            _ ≤ (1 - u) * a.im + u * b.im := add_le_add
                (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
                (mul_le_mul_of_nonneg_left (min_le_right _ _) hu0)
        · calc (1 - u) * a.im + u * b.im ≤ (1 - u) * max a.im b.im + u * max a.im b.im :=
                add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
                  (mul_le_mul_of_nonneg_left (le_max_right _ _) hu0)
            _ = max a.im b.im := by ring
      refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · have h1 : (⌊min a.im b.im - y₀⌋ : ℝ) ≤ min a.im b.im - y₀ := Int.floor_le _
        have h2 : (⌊min a.im b.im - y₀⌋ - 1 : ℝ) ≤ (k : ℝ) := by linarith
        exact_mod_cast h2
      · have h1 : max a.im b.im - y₀ ≤ (⌈max a.im b.im - y₀⌉ : ℝ) := Int.le_ceil _
        have h2 : (k : ℝ) ≤ (⌈max a.im b.im - y₀⌉ + 1 : ℝ) := by linarith
        exact_mod_cast h2
      · have hne : b.im - a.im ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
        have hu_eq : u = ((k : ℝ) + y₀ - a.im) / (b.im - a.im) :=
          eq_div_of_mul_eq hne (by linarith)
        dsimp only; rw [← hu_eq]; dsimp only [u]; field_simp [hLp.ne']; ring
  -- Local straight segment at every crossing `γ t` (strictly interior to its edge!).
  have hγ_loc : ∀ t : ℝ, (∃ k : ℤ, (γ t).im = (k : ℝ) + y₀) →
      ∃ (r : ℝ), 0 < r ∧ ∃ (u v : ℂ), u.im < (γ t).im ∧ (γ t).im < v.im ∧
        ball (γ t) r ∩ range γ = ball (γ t) r ∩ segment ℝ u v := by
    rintro t ⟨k, hk⟩
    let j : ℤ := ⌊t * (V.length : ℝ)⌋
    let a : ℂ := extVert V j; let b : ℂ := extVert V (j + 1)
    have hgt_in : γ t ∈ segment ℝ a b := hγ_edge t
    have hgt_ne_a : γ t ≠ a := fun h ↦ hvert_off j k (by dsimp only [a] at h; rw [← h]; exact hk)
    have hgt_ne_b : γ t ≠ b := fun h ↦
      hvert_off (j + 1) k (by dsimp only [b] at h; rw [← h]; exact hk)
    have hab_im : a.im ≠ b.im := fun hEq ↦ by
      rw [segment_eq_image] at hgt_in; rcases hgt_in with ⟨w, -, hwEq⟩
      have him := congrArg Complex.im hwEq
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, hEq] at him
      exact hvert_off (j + 1) k (by linarith)
    -- Bound away all other edges `m ≠ j`: for `|m - j|` large, real part shifts by `ℤ`; finite
    -- remaining edges `m ≠ j` are compact and do not contain `γ t`!
    obtain ⟨M_V, hM_V⟩ := isBounded_iff_forall_norm_le.mp
      ((isCompact_Icc.image (continuous_plCurve hVne) : IsCompact (γ '' Icc (0 : ℝ) 1)).isBounded)
    let Q_far : ℕ := Nat.ceil (2 * M_V + 4)
    let nearEdges : Finset ℤ :=
      (Finset.Icc (j - ((Q_far : ℤ) + 2) * (V.length : ℤ))
                  (j + ((Q_far : ℤ) + 2) * (V.length : ℤ))).erase j
    let K_other : Set ℂ :=
      ⋃ m ∈ nearEdges, segment ℝ (extVert V m) (extVert V (m + 1))
    have hKother_cl : IsClosed K_other := nearEdges.finite_toSet.isClosed_biUnion fun _ _ ↦ by
      rw [segment_eq_image]; exact (isCompact_Icc.image (by fun_prop)).isClosed
    have hgt_not_other : γ t ∉ K_other := by
      simp only [K_other, mem_iUnion]
      rintro ⟨m, hm, hmem⟩
      have hmne : m ≠ j := (Finset.mem_erase.mp hm).1
      rcases lt_or_gt_of_ne hmne with hlt | hgt
      · obtain ⟨h1, hp⟩ := hV_simple m j hlt (γ t) ⟨hmem, hgt_in⟩
        exact hgt_ne_a hp
      · obtain ⟨h1, hp⟩ := hV_simple j m hgt (γ t) ⟨hgt_in, hmem⟩
        exact hgt_ne_b (by dsimp only [b]; rw [← h1]; exact hp)
    obtain ⟨r₁, hr₁p, hr₁⟩ := Metric.isOpen_iff.mp hKother_cl.isOpen_compl (γ t) hgt_not_other
    let r : ℝ := min r₁ 1
    have hrp : 0 < r := lt_min hr₁p zero_lt_one
    have hball_eq : ball (γ t) r ∩ range γ = ball (γ t) r ∩ segment ℝ a b := by
      ext w; simp only [mem_inter_iff]; constructor
      · rintro ⟨hwB, s, rfl⟩
        refine ⟨hwB, ?_⟩
        let m : ℤ := ⌊s * (V.length : ℝ)⌋
        by_cases hmj : m = j
        · dsimp only [a, b]; rw [← hmj]; exact hγ_edge s
        · exfalso
          by_cases hnear : m ∈ nearEdges
          · exact hr₁ (ball_subset_ball (min_le_left _ _) hwB)
              (mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hnear, hγ_edge s⟩⟩)
          · have hlt1 : dist (γ s) (γ t) < 1 := lt_of_lt_of_le (mem_ball.mp hwB) (min_le_right _ _)
            have hγ_int : ∀ (x : ℝ) (q : ℤ), γ (x + (q : ℝ)) = γ x + (q : ℂ) := fun x q ↦ by
              induction q using Int.induction_on with
              | zero => simp
              | succ n ihn =>
                dsimp only [γ] at ihn ⊢
                rw [show x + (((n : ℤ) + 1 : ℤ) : ℝ) = (x + ((n : ℤ) : ℝ)) + 1 by push_cast; ring,
                  plCurve_quasi_periodic hVne, ihn]; push_cast; ring
              | pred n ihn =>
                dsimp only [γ] at ihn ⊢
                have h1 := plCurve_quasi_periodic hVne (x + ((-(n : ℤ) - 1 : ℤ) : ℝ))
                rw [show x + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(n : ℤ) : ℤ) : ℝ) by
                  push_cast; ring] at h1
                rw [ihn] at h1; push_cast at h1 ⊢; linear_combination -h1
            have hre_s : (γ s).re = (γ (Int.fract s)).re + (⌊s⌋ : ℝ) := by
              have h1 := hγ_int (Int.fract s) ⌊s⌋
              rw [show Int.fract s + (⌊s⌋ : ℝ) = s by linarith [Int.floor_add_fract s]] at h1
              rw [h1]; simp
            have hre_t : (γ t).re = (γ (Int.fract t)).re + (⌊t⌋ : ℝ) := by
              have h1 := hγ_int (Int.fract t) ⌊t⌋
              rw [show Int.fract t + (⌊t⌋ : ℝ) = t by linarith [Int.floor_add_fract t]] at h1
              rw [h1]; simp
            have hfs : |(γ (Int.fract s)).re| ≤ M_V := (Complex.abs_re_le_norm _).trans
              (hM_V _ ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, rfl⟩)
            have hft : |(γ (Int.fract t)).re| ≤ M_V := (Complex.abs_re_le_norm _).trans
              (hM_V _ ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩)
            have hdiff_re : |(γ s).re - (γ t).re| < 1 :=
              (Complex.abs_re_le_norm (γ s - γ t)).trans_lt (by rwa [← Complex.dist_eq])
            have hfl_diff : |(⌊s⌋ : ℝ) - (⌊t⌋ : ℝ)| < 2 * M_V + 1 := by
              have h1 : (⌊s⌋ : ℝ) - (⌊t⌋ : ℝ) =
                  ((γ s).re - (γ t).re) - (γ (Int.fract s)).re + (γ (Int.fract t)).re := by linarith
              rw [h1]
              have t1 := abs_add_le
                (((γ s).re - (γ t).re) - (γ (Int.fract s)).re) (γ (Int.fract t)).re
              have t2 := abs_sub ((γ s).re - (γ t).re) (γ (Int.fract s)).re
              linarith
            have hst_bd : |s - t| < 2 * M_V + 3 := by
              have h1 : s - t = ((⌊s⌋ : ℝ) - (⌊t⌋ : ℝ)) + (Int.fract s - Int.fract t) := by
                linarith [Int.floor_add_fract s, Int.floor_add_fract t]
              rw [h1]
              have hfr_abs : |Int.fract s - Int.fract t| ≤ 1 :=
                abs_le.mpr ⟨by linarith [Int.fract_nonneg s, Int.fract_lt_one t],
                  by linarith [Int.fract_lt_one s, Int.fract_nonneg t]⟩
              linarith [abs_add_le ((⌊s⌋ : ℝ) - (⌊t⌋ : ℝ)) (Int.fract s - Int.fract t)]
            have hmj_bd : |(m : ℝ) - (j : ℝ)| < ((Q_far : ℝ) + 2) * (V.length : ℝ) := by
              have h1 : |(m : ℝ) - (j : ℝ)| ≤ |s * (V.length : ℝ) - t * (V.length : ℝ)| + 1 := by
                have hm1 := Int.floor_le (s * (V.length : ℝ))
                have hm2 := Int.lt_floor_add_one (s * (V.length : ℝ))
                have hj1 := Int.floor_le (t * (V.length : ℝ))
                have hj2 := Int.lt_floor_add_one (t * (V.length : ℝ))
                rw [abs_le]; constructor <;>
                  linarith [le_abs_self (s * (V.length : ℝ) - t * (V.length : ℝ)),
                    neg_le_abs (s * (V.length : ℝ) - t * (V.length : ℝ))]
              have h2 : |s * (V.length : ℝ) - t * (V.length : ℝ)| = |s - t| * (V.length : ℝ) := by
                rw [← sub_mul, abs_mul, abs_of_pos hLp]
              have hQ : 2 * M_V + 4 ≤ (Q_far : ℝ) := Nat.le_ceil _
              have hLge1 : (1 : ℝ) ≤ (V.length : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hVne)
              nlinarith
            exact hnear (Finset.mem_erase.mpr ⟨hmj, Finset.mem_Icc.mpr ⟨
              by exact_mod_cast (show (j : ℝ) - ((Q_far : ℝ) + 2) * (V.length : ℝ) ≤ (m : ℝ) by
                linarith [(abs_lt.mp hmj_bd).1]),
              by exact_mod_cast (show (m : ℝ) ≤ (j : ℝ) + ((Q_far : ℝ) + 2) * (V.length : ℝ) by
                linarith [(abs_lt.mp hmj_bd).2])⟩⟩)
      · rintro ⟨hwB, hwS⟩
        refine ⟨hwB, ?_⟩
        rw [segment_eq_image] at hwS; rcases hwS with ⟨u, hu, rfl⟩
        refine ⟨((j : ℝ) + u) / (V.length : ℝ), ?_⟩
        have ht_in : ((j : ℝ) + u) / (V.length : ℝ) ∈
            Icc ((j : ℝ) / (V.length : ℝ)) (((j : ℝ) + 1) / (V.length : ℝ)) :=
          ⟨div_le_div_of_nonneg_right (by linarith [hu.1]) hLp.le,
           div_le_div_of_nonneg_right (by linarith [hu.2]) hLp.le⟩
        change plCurve V (((j : ℝ) + u) / (V.length : ℝ)) = _
        rw [plCurve_on_edge hVne j ht_in, div_mul_cancel₀ _ hLp.ne', add_sub_cancel_left]
    rcases lt_or_gt_of_ne hab_im with hlt | hgt
    · refine ⟨r, hrp, a, b, ?_, ?_, hball_eq⟩
      · rw [segment_eq_image] at hgt_in; rcases hgt_in with ⟨w, hw, hwEq⟩
        have hw_pos : 0 < w := lt_of_le_of_ne hw.1 fun h ↦ hgt_ne_a (by
          rw [← h] at hwEq; simp at hwEq; exact hwEq.symm)
        have him := congrArg Complex.im hwEq
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero] at him; nlinarith
      · rw [segment_eq_image] at hgt_in; rcases hgt_in with ⟨w, hw, hwEq⟩
        have hw_lt : w < 1 := lt_of_le_of_ne hw.2 fun h ↦ hgt_ne_b (by
          rw [h] at hwEq; simp at hwEq; exact hwEq.symm)
        have him := congrArg Complex.im hwEq
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero] at him; nlinarith
    · refine ⟨r, hrp, b, a, ?_, ?_, by rw [segment_symm ℝ b a]; exact hball_eq⟩
      · rw [segment_eq_image] at hgt_in; rcases hgt_in with ⟨w, hw, hwEq⟩
        have hw_lt : w < 1 := lt_of_le_of_ne hw.2 fun h ↦ hgt_ne_b (by
          rw [h] at hwEq; simp at hwEq; exact hwEq.symm)
        have him := congrArg Complex.im hwEq
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero] at him; nlinarith
      · rw [segment_eq_image] at hgt_in; rcases hgt_in with ⟨w, hw, hwEq⟩
        have hw_pos : 0 < w := lt_of_le_of_ne hw.1 fun h ↦ hgt_ne_a (by
          rw [← h] at hwEq; simp at hwEq; exact hwEq.symm)
        have him := congrArg Complex.im hwEq
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero] at him; nlinarith
  exact ⟨y₀, γ, hy₀_pos, hy₀_lt1,
    { continuous := continuous_plCurve hVne
      injective := hγ_inj
      quasi_periodic := plCurve_quasi_periodic hVne
      disjoint_shift := fun n hn s t ↦ hU_disj_im n hn (γ s) (γ t) (hγ_U s) (hγ_U t)
      finite_crossings := hγ_fin
      local_segment := hγ_loc }, hγ_U⟩

end PolygonalMeridian

/-! ### 2. Strip Core-Curve Isotopy and Bicollar Meridian Isotopy -/

section CoreCurveIsotopy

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

/-- Any simple `1`-quasi-periodic curve `α : ℝ → ℂ` strictly inside an open horizontal strip
`{z | a < z.im ∧ z.im < b}` of height `b - a < 1` is the image of the midline
`S¹ × {exp(2π i (a + b) / 2)}` under the final homeomorphism of an ambient isotopy of
`Circle × Circle`. -/
theorem exists_ambientIsotopy_torus_strip_core {a b : ℝ} (hab : a < b) (hba1 : b - a < 1)
    {α : ℝ → ℂ} (hαc : Continuous α) (hαi : Injective α)
    (hαper : ∀ t : ℝ, α (t + 1) = α t + 1)
    (hαim : ∀ t : ℝ, a < (α t).im ∧ (α t).im < b) :
    ∃ Φ : AmbientIsotopy (Circle × Circle),
      Φ.finalHomeomorph '' (univ ×ˢ {Circle.exp (2 * π * ((a + b) / 2))}) =
        torusCover '' range α := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  let cH : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  -- Embed `CompactAnnulus` into `Circle × Circle` across `[a, b]`.
  let ι : CompactAnnulus → Circle × Circle :=
    fun p ↦ (cH p.1, Circle.exp (2 * π * (a + (p.2 : ℝ) * (b - a))))
  have hιc : Continuous ι := by fun_prop
  have hιi : Injective ι := by
    rintro ⟨θ₁, s₁⟩ ⟨θ₂, s₂⟩ hEq
    have h1 := cH.injective (congrArg Prod.fst hEq)
    have h2 := Circle.exp_eq_exp.mp (congrArg Prod.snd hEq)
    rcases h2 with ⟨k, hk⟩
    have hdiff : ((s₁ : ℝ) - (s₂ : ℝ)) * (b - a) = (k : ℝ) := by
      have : 2 * π * (((s₁ : ℝ) - (s₂ : ℝ)) * (b - a)) = 2 * π * (k : ℝ) := by linarith
      exact mul_left_cancel₀ h2pi this
    have hk0 : k = 0 := by
      by_contra hkne
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have hs_abs : |(s₁ : ℝ) - (s₂ : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [s₁.2.1, s₂.2.2], by linarith [s₁.2.2, s₂.2.1]⟩
      have hprod : |((s₁ : ℝ) - (s₂ : ℝ)) * (b - a)| ≤ b - a := by
        rw [abs_mul, abs_of_pos hba_pos]; exact mul_le_of_le_one_left hba_pos.le hs_abs
      rw [hdiff] at hprod; linarith
    rw [hk0, Int.cast_zero] at hdiff
    have hsEq : (s₁ : ℝ) = (s₂ : ℝ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hba_pos.ne')
    exact Prod.ext h1 (Subtype.ext hsEq)
  have hι_open : IsOpen (ι '' annulusBoundaryᶜ) := by
    have himg : ι '' annulusBoundaryᶜ = torusCover '' {z : ℂ | a < z.im ∧ z.im < b} := by
      ext p; constructor
      · rintro ⟨⟨θ, s⟩, hs, rfl⟩
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
        have hs_Ioo : 0 < (s : ℝ) ∧ (s : ℝ) < 1 := by
          simp only [mem_compl_iff, mem_annulusBoundary_iff, not_or] at hs
          exact ⟨lt_of_le_of_ne s.2.1 (Ne.symm hs.1), lt_of_le_of_ne s.2.2 hs.2⟩
        refine ⟨⟨x, a + (s : ℝ) * (b - a)⟩, ⟨by nlinarith, by nlinarith⟩, ?_⟩
        simp [torusCover_apply, ι, cH, homeomorphCircle_coe]
      · rintro ⟨z, ⟨hza, hzb⟩, rfl⟩
        let s : I := ⟨(z.im - a) / (b - a), div_nonneg (by linarith) hba_pos.le,
          (div_le_one hba_pos).mpr (by linarith)⟩
        refine ⟨((z.re : AddCircle (1 : ℝ)), s), ?_, ?_⟩
        · simp only [mem_compl_iff, mem_annulusBoundary_iff, not_or, s]
          exact ⟨fun h ↦ by have := (div_eq_zero_iff.mp h).resolve_right hba_pos.ne'; linarith,
                 fun h ↦ by have := (div_eq_one_iff_eq hba_pos.ne').mp h; linarith⟩
        · simp only [ι, torusCover_apply, cH, homeomorphCircle_coe, s]
          congr 2; field_simp [hba_pos.ne']; ring
    rw [himg]
    exact isOpenMap_torusCover _ ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))
  -- Pull `α` into `CompactAnnulus` as an embedded circle `J ⊆ annulusInterior`.
  have hα_int : ∀ (t : ℝ) (k : ℤ), α (t + (k : ℝ)) = α t + (k : ℂ) := fun t k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ihn =>
      rw [show t + (((n : ℤ) + 1 : ℤ) : ℝ) = (t + ((n : ℤ) : ℝ)) + 1 by push_cast; ring,
        hαper, ihn]; push_cast; ring
    | pred n ihn =>
      have h1 := hαper (t + ((-(n : ℤ) - 1 : ℤ) : ℝ))
      rw [show t + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-(n : ℤ) : ℤ) : ℝ) by
        push_cast; ring] at h1
      rw [ihn] at h1; push_cast at h1 ⊢; linear_combination -h1
  let φ : ℝ → CompactAnnulus := fun t ↦
    (((α t).re : AddCircle (1 : ℝ)),
     ⟨((α t).im - a) / (b - a), div_nonneg (by linarith [(hαim t).1]) hba_pos.le,
       (div_le_one hba_pos).mpr (by linarith [(hαim t).2])⟩)
  have hφc : Continuous φ := Continuous.prodMk
    ((QuotientAddGroup.continuous_mk).comp (Complex.continuous_re.comp hαc))
    (Continuous.subtype_mk (((Complex.continuous_im.comp hαc).sub continuous_const).div_const _) _)
  have hφ_per : ∀ t : ℝ, φ (t + 1) = φ t := fun t ↦ by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change (((α (t + 1)).re : AddCircle (1 : ℝ))) = ((α t).re : AddCircle (1 : ℝ))
      rw [hαper, Complex.add_re, Complex.one_re, QuotientAddGroup.eq_iff_sub_mem]
      exact ⟨1, by simp⟩
    · dsimp only [φ]; rw [hαper]; simp
  have hφ_int : ∀ (t : ℝ) (k : ℤ), φ (t + (k : ℝ)) = φ t := fun t k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ihn =>
      rw [show t + (((n : ℤ) + 1 : ℤ) : ℝ) = (t + ((n : ℤ) : ℝ)) + 1 by push_cast; ring,
        hφ_per, ihn]
    | pred n ihn =>
      have h1 := hφ_per (t + ((-(n : ℤ) - 1 : ℤ) : ℝ))
      rw [show t + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-(n : ℤ) : ℤ) : ℝ) by
        push_cast; ring] at h1
      exact h1.symm.trans ihn
  have hφ_lift : ∀ t₁ t₂ : ℝ,
      (t₁ : AddCircle (1 : ℝ)) = (t₂ : AddCircle (1 : ℝ)) → φ t₁ = φ t₂ := by
    intro t₁ t₂ hEq
    rw [QuotientAddGroup.eq_iff_sub_mem] at hEq
    rcases hEq with ⟨k, hk⟩
    have h1 : t₁ = t₂ + (k : ℝ) := by simp only [zsmul_eq_mul, mul_one] at hk; linarith
    rw [h1, hφ_int]
  let e_add : AddCircle (1 : ℝ) → CompactAnnulus := Quotient.lift φ (fun _ _ h ↦
    hφ_lift _ _ (Quotient.sound h))
  have he_add_cont : Continuous e_add := hφc.quotient_lift _
  have he_add_inj : Injective e_add := by
    intro θ₁ θ₂ hEq
    obtain ⟨t₁, rfl⟩ := QuotientAddGroup.mk_surjective θ₁
    obtain ⟨t₂, rfl⟩ := QuotientAddGroup.mk_surjective θ₂
    change φ t₁ = φ t₂ at hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg (fun p : CompactAnnulus ↦ (p.2 : ℝ)) hEq
    dsimp only [φ] at h1 h2
    rw [QuotientAddGroup.eq_iff_sub_mem] at h1; rcases h1 with ⟨k, hk⟩
    have hre : (α t₁).re = (α t₂).re + (k : ℝ) := by
      simp only [zsmul_eq_mul, mul_one] at hk; linarith
    have him : (α t₁).im = (α t₂).im := by
      have := (div_eq_div_iff hba_pos.ne' hba_pos.ne').mp h2; nlinarith
    have hαEq : α t₁ = α (t₂ + (k : ℝ)) := by
      rw [hα_int]; exact Complex.ext (by simpa using hre) (by simpa using him)
    have htEq : t₁ = t₂ + (k : ℝ) := hαi hαEq
    rw [QuotientAddGroup.eq_iff_sub_mem]; exact ⟨k, by simp [htEq]⟩
  let e_circ : Circle → CompactAnnulus := e_add ∘ cH.symm
  let J : Set CompactAnnulus := range e_circ
  have hJ_eq_range : J = range φ := by
    ext p; simp only [J, e_circ, mem_range, Function.comp_apply]; constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (cH.symm z)
      exact ⟨t, by rw [← ht]; rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨cH (t : AddCircle (1 : ℝ)), by simp [e_add]⟩
  let eC : CompactAnnulus → ℂ := fun p ↦ (compactAnnulusToComplex p : ℂ)
  have heCc : Continuous eC := continuous_subtype_val.comp compactAnnulusToComplex.continuous
  have heCi : Injective eC := fun _ _ h ↦ compactAnnulusToComplex.injective (Subtype.ext h)
  have hJ_jc : IsJordanCurve (eC '' J) := by
    let f : Circle → eC '' J := fun z ↦ ⟨eC (e_circ z), ⟨e_circ z, mem_range_self z, rfl⟩⟩
    have hfbij : Bijective f :=
      ⟨fun z₁ z₂ h ↦
        cH.symm.injective (he_add_inj (heCi (congrArg (Subtype.val : ↥(eC '' J) → ℂ) h))),
       fun ⟨_, _, ⟨z, rfl⟩, rfl⟩ ↦ ⟨z, rfl⟩⟩
    exact isJordanCurve_iff.mpr ⟨((Continuous.subtype_mk
      (heCc.comp (he_add_cont.comp cH.symm.continuous)) _).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective f hfbij)).symm⟩
  have hJ_int : J ⊆ annulusInterior := by
    rw [hJ_eq_range]; rintro _ ⟨t, rfl⟩
    rw [mem_annulusInterior_iff]; dsimp only [φ]
    exact ⟨div_pos (by linarith [(hαim t).1]) hba_pos,
           (div_lt_one hba_pos).mpr (by linarith [(hαim t).2])⟩
  -- Prove `0 ∈ filledHull (eC '' J)` via `hasContinuousLogOn_sub_iff_notMem_filledHull`.
  have h0_in : (0 : ℂ) ∈ filledHull (eC '' J) := by
    have hJC_cpt : IsCompact (eC '' J) := by
      have hJ_cpt : IsCompact J := by
        rw [show J = range e_circ from rfl]
        exact isCompact_range (he_add_cont.comp cH.symm.continuous)
      exact hJ_cpt.image heCc
    by_contra hnot
    obtain ⟨L, hLc, hLexp⟩ := hasContinuousLogOn_iff.mp
      ((hasContinuousLogOn_sub_iff_notMem_filledHull hJC_cpt.isClosed hJC_cpt.isBounded).mpr hnot)
    let r : ℝ → ℝ := fun t ↦ 1 + ((α t).im - a) / (b - a)
    have hr_pos (t : ℝ) : 0 < r t := by
      dsimp only [r]
      have : 0 < ((α t).im - a) / (b - a) := div_pos (by linarith [(hαim t).1]) hba_pos
      linarith
    have hψ_val (t : ℝ) : eC (φ t) =
        Complex.exp ((Real.log (r t) : ℂ) + ((2 * π * (α t).re : ℝ) : ℂ) * Complex.I) := by
      dsimp only [eC]; rw [compactAnnulusToComplex_apply]; dsimp only [φ]
      rw [homeomorphCircle_coe, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hr_pos t),
        Circle.coe_exp]
    have hmem_JC (t : ℝ) : eC (φ t) ∈ eC '' J := ⟨φ t, hJ_eq_range ▸ mem_range_self t, rfl⟩
    let w : ℝ → ℂ := fun t ↦
      (L (eC (φ t)) -
        ((Real.log (r t) : ℂ) + ((2 * π * (α t).re : ℝ) : ℂ) * Complex.I)) /
      ((2 * π : ℂ) * Complex.I)
    have hwc : Continuous w := by
      have h1 : Continuous (fun t ↦ L (eC (φ t))) :=
        hLc.comp_continuous (heCc.comp hφc) hmem_JC
      have h2 : Continuous (fun t ↦ Real.log (r t)) :=
        Continuous.log (by fun_prop) (fun t ↦ (hr_pos t).ne')
      exact (h1.sub ((Complex.continuous_ofReal.comp h2).add
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (Complex.continuous_re.comp hαc))).mul
          continuous_const))).div_const _
    have hden : (2 * π : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast h2pi) Complex.I_ne_zero
    have hw_int : ∀ t : ℝ, ∃ m n : ℤ, w t = (m : ℂ) + (n : ℂ) * Complex.I := fun t ↦ by
      have hexp : Complex.exp (L (eC (φ t))) =
          Complex.exp ((Real.log (r t) : ℂ) + ((2 * π * (α t).re : ℝ) : ℂ) * Complex.I) := by
        have h1 := hLexp _ (hmem_JC t); rw [sub_zero] at h1; rw [h1, hψ_val t]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      refine ⟨k, 0, ?_⟩
      dsimp only [w]; rw [Int.cast_zero, zero_mul, add_zero, div_eq_iff hden]; linear_combination hk
    have hw_const : w 1 = w 0 := eq_of_continuous_range_lattice hwc hw_int 1
    have hnum_eq : L (eC (φ 1)) -
        ((Real.log (r 1) : ℂ) + ((2 * π * (α 1).re : ℝ) : ℂ) * Complex.I) =
        L (eC (φ 0)) -
        ((Real.log (r 0) : ℂ) + ((2 * π * (α 0).re : ℝ) : ℂ) * Complex.I) :=
      (div_eq_div_iff hden hden).mp hw_const |> fun h ↦ mul_right_cancel₀ hden h
    have hφ10 : φ 1 = φ 0 := by simpa using hφ_per 0
    have hr10 : r 1 = r 0 := by dsimp only [r]; rw [show (1 : ℝ) = 0 + 1 by ring, hαper]; simp
    have hre10 : (α 1).re = (α 0).re + 1 := by rw [show (1 : ℝ) = 0 + 1 by ring, hαper]; simp
    rw [hφ10, hr10, hre10] at hnum_eq
    have : ((2 * π : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast at hnum_eq ⊢; linear_combination -hnum_eq
    exact hden (by push_cast at this; exact this)
  obtain ⟨Φ_A, hΦA_bd, hΦA_img⟩ := exists_ambientIsotopy_compactAnnulus_core hJ_int hJ_jc h0_in
  obtain ⟨Φ, hΦin, -⟩ := exists_extendAmbientIsotopy_of_open_interior ι hιc hιi hι_open Φ_A hΦA_bd
  refine ⟨Φ, ?_⟩
  have hmid : (univ ×ˢ {Circle.exp (2 * π * ((a + b) / 2))} : Set (Circle × Circle)) =
      ι '' (univ ×ˢ {(⟨1 / 2, by norm_num, by norm_num⟩ : I)}) := by
    ext ⟨u, v⟩
    simp only [mem_prod, mem_univ, mem_singleton_iff, true_and, mem_image, Prod.exists, ι]
    constructor
    · rintro rfl
      refine ⟨cH.symm u, ⟨1 / 2, by norm_num, by norm_num⟩, rfl, ?_⟩
      exact Prod.ext (cH.apply_symm_apply u) (by dsimp only; congr 1; ring)
    · rintro ⟨θ, -, rfl, hEq⟩
      have h2 := congrArg Prod.snd hEq; dsimp only at h2
      rw [← h2]; congr 1; ring
  have hιJ : ι '' J = torusCover '' range α := by
    rw [hJ_eq_range, ← range_comp, ← range_comp]
    ext p; simp only [mem_range, Function.comp_apply]; refine exists_congr fun t ↦ ?_
    simp only [ι, φ, torusCover_apply, cH, homeomorphCircle_coe]
    have : a + ((α t).im - a) / (b - a) * (b - a) = (α t).im := by field_simp [hba_pos.ne']; ring
    rw [this]
  have hcomm : (Φ.finalHomeomorph : Circle × Circle → Circle × Circle) ∘ ι =
      ι ∘ Φ_A.finalHomeomorph := funext fun p ↦ by
    simp only [Function.comp_apply, AmbientIsotopy.finalHomeomorph_apply,
      AmbientIsotopy.final_apply]
    exact hΦin 1 p
  rw [hmid, ← image_comp, hcomm, image_comp, hΦA_img, hιJ]

/-- Step 1a (core-curve isotopy to a polygonal meridian): given a self-homeomorphism
`h : Circle × Circle ≃ₜ Circle × Circle` with `ℤ²`-equivariant lift `F : ℂ ≃ₜ ℂ`, there exist a
generic horizontal level `y₀ ∈ (0, 1)`, a simple `1`-quasi-periodic polygonal meridian `γ : ℝ → ℂ`
inside `F '' {-1/4 < im < 1/4}` satisfying `IsTorusMeridianCurve y₀ γ`, and an ambient isotopy
`Φ : AmbientIsotopy (Circle × Circle)` taking `h '' (S¹ × {1})` onto `torusCover '' range γ`. -/
theorem exists_ambientIsotopy_torus_meridian_to_polygonal
    (h : Circle × Circle ≃ₜ Circle × Circle) (F : ℂ ≃ₜ ℂ)
    (hFshift : ∀ (z : ℂ) (m n : ℤ),
      F (z + (m : ℂ) + (n : ℂ) * Complex.I) = F z + (m : ℂ) + (n : ℂ) * Complex.I)
    (hFcov : ∀ z : ℂ, torusCover (F z) = h (torusCover z)) :
    ∃ (y₀ : ℝ) (γ : ℝ → ℂ) (Φ : AmbientIsotopy (Circle × Circle)),
      0 < y₀ ∧ y₀ < 1 ∧
      IsTorusMeridianCurve y₀ γ ∧
      (∀ t : ℝ, γ t ∈ F '' {z : ℂ | -1 / 4 < z.im ∧ z.im < 1 / 4}) ∧
      Φ.finalHomeomorph '' (h '' (univ ×ˢ {(1 : Circle)})) = torusCover '' range γ := by
  obtain ⟨y₀, γ, hy₀_pos, hy₀_lt1, hγ, hγ_tube⟩ := exists_polygonal_torus_meridian F hFshift
  let α : ℝ → ℂ := fun t ↦ F.symm (γ t)
  have hFsymm_shift (z : ℂ) (m n : ℤ) :
      F.symm (z + (m : ℂ) + (n : ℂ) * Complex.I) = F.symm z + (m : ℂ) + (n : ℂ) * Complex.I := by
    apply F.injective; rw [F.apply_symm_apply, hFshift, F.apply_symm_apply]
  have hαim : ∀ t : ℝ, -1 / 4 < (α t).im ∧ (α t).im < 1 / 4 := fun t ↦ by
    rcases hγ_tube t with ⟨z, hz, hzEq⟩
    have : α t = z := by dsimp only [α]; rw [← hzEq, F.symm_apply_apply]
    rwa [this]
  obtain ⟨Φ₀, hΦ₀_img⟩ := exists_ambientIsotopy_torus_strip_core (a := -1 / 4) (b := 1 / 4)
    (α := α) (by norm_num) (by norm_num) (F.symm.continuous.comp hγ.continuous)
    (F.symm.injective.comp hγ.injective)
    (fun t ↦ by dsimp only [α]; rw [hγ.quasi_periodic]; simpa using hFsymm_shift (γ t) 1 0) hαim
  have hΦ₀_img' : Φ₀.finalHomeomorph '' (univ ×ˢ {(1 : Circle)}) = torusCover '' range α := by
    have hmid0 : (-1 / 4 + 1 / 4 : ℝ) / 2 = 0 := by norm_num
    rw [hmid0, mul_zero, Circle.exp_zero] at hΦ₀_img
    exact hΦ₀_img
  refine ⟨y₀, γ, Φ₀.transport h, hy₀_pos, hy₀_lt1, hγ, hγ_tube, ?_⟩
  have hcomp : ((Φ₀.transport h).finalHomeomorph ∘ h : Circle × Circle → Circle × Circle) =
      h ∘ Φ₀.finalHomeomorph := funext fun p ↦ by
    simp [AmbientIsotopy.finalHomeomorph_transport]
  rw [← image_comp, hcomp, image_comp, hΦ₀_img', image_image]
  ext q; simp only [mem_image, mem_range, exists_exists_eq_and, α]
  refine exists_congr fun t ↦ ?_
  rw [← hFcov, F.apply_symm_apply]

end CoreCurveIsotopy

end TauCeti
