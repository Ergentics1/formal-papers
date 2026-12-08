module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LorentzStructure

import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Classification of Hyperbolic Isometries and Discrete Subgroups of `O⁺(n, 1)`

This module develops the translation-length classification of fixed-point-free elements of
`TauCeti.OrthochronousLorentz` and the fundamental structural lemmas for discrete subgroups:

1. **Translation length and classification predicates**: `translationLength`, `IsParabolic`,
   `IsLoxodromic`, conjugation and inversion invariance.
2. **Upper half-space hyperbolic distance & similarity displacement**:
   `cosh_hyperboloidDist_cayley_sub_one`, `cosh_hyperboloidDist_lorentzSimilarity_eq`,
   `translationLength_lorentzSimilarity`, and normal forms on the boundary sphere.
3. **Complete classification of fixed-point-free isometries** (for `[FiniteDimensional ℝ E]`):
   - Every fixed-point-free element fixes at least one point of `Metric.sphere 0 1`
     (`exists_fixed_sphere_of_forall_smul_ne`).
   - Parabolic/loxodromic dichotomy (`isParabolic_or_isLoxodromic_of_forall_smul_ne`).
   - Conjugacy normal forms and exact boundary fixed-point counts:
     `IsParabolic.exists_conj_similarity`, `IsParabolic.existsUnique_fixed_sphere`,
     `IsLoxodromic.exists_conj_similarity`, `IsLoxodromic.exists_two_fixed_sphere`,
     `isParabolic_iff_exists_conj_similarity`, `isLoxodromic_iff_exists_conj_similarity`.
4. **Discrete subgroup lemmas**:
   - `finite_inter_of_isCompact_discrete`: compact subsets intersect discrete subgroups finitely.
   - `IsParabolic.fixed_sphere_eq_of_commute`: commuting isometries fix a parabolic's unique
     boundary fixed point.
   - `not_exists_common_fixed_sphere_of_isParabolic_isLoxodromic`: in a discrete subgroup, a
     parabolic and a loxodromic element cannot share a boundary fixed point.
   - `not_exists_injective_mulIntProdInt_commute_loxodromic`: the centralizer of a loxodromic
     element in a discrete subgroup contains no isomorphic copy of `ℤ × ℤ`.
-/

@[expose] public section

noncomputable section

open Filter Manifold Metric Set Topology
open scoped InnerProductSpace Pointwise

namespace TauCeti

/-! ### 1. Translation Length, `IsParabolic`, and `IsLoxodromic` -/

section TranslationLength

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Translation length `ℓ(g) = inf_{q ∈ ℍⁿ} d(q, g • q)` of `g ∈ O⁺(V)`. -/
def translationLength (g : OrthochronousLorentz V) : ℝ :=
  ⨅ q : hyperboloid V, Hyperboloid.hyperboloidDist q (g • q)

theorem translationLength_nonneg (g : OrthochronousLorentz V) : 0 ≤ translationLength g :=
  Real.iInf_nonneg fun q ↦ Hyperboloid.hyperboloidDist_nonneg q (g • q)

theorem translationLength_le (g : OrthochronousLorentz V) (q : hyperboloid V) :
    translationLength g ≤ Hyperboloid.hyperboloidDist q (g • q) :=
  ciInf_le ⟨0, by rintro _ ⟨q', rfl⟩; exact Hyperboloid.hyperboloidDist_nonneg _ _⟩ q

theorem le_translationLength_iff (g : OrthochronousLorentz V) (r : ℝ) :
    r ≤ translationLength g ↔
      ∀ q : hyperboloid V, r ≤ Hyperboloid.hyperboloidDist q (g • q) := by
  have _ : Nonempty (hyperboloid V) :=
    ⟨⟨(1, 0), by simp [mem_hyperboloid, minkowskiNormSq_def]⟩⟩
  exact le_ciInf_iff
    ⟨0, by rintro _ ⟨q', rfl⟩; exact Hyperboloid.hyperboloidDist_nonneg _ _⟩

@[simp] theorem translationLength_one : translationLength (1 : OrthochronousLorentz V) = 0 := by
  refine le_antisymm ?_ (translationLength_nonneg 1)
  let o : hyperboloid V := ⟨(1, 0), by simp [mem_hyperboloid, minkowskiNormSq_def]⟩
  calc translationLength (1 : OrthochronousLorentz V)
      ≤ Hyperboloid.hyperboloidDist o ((1 : OrthochronousLorentz V) • o) :=
        translationLength_le 1 o
    _ = 0 := by rw [one_smul, Hyperboloid.hyperboloidDist_self]

theorem translationLength_conj (h g : OrthochronousLorentz V) :
    translationLength (h * g * h⁻¹) = translationLength g := by
  refine le_antisymm ?_ ?_
  · rw [le_translationLength_iff]
    intro q
    calc translationLength (h * g * h⁻¹)
        ≤ Hyperboloid.hyperboloidDist (h • q) ((h * g * h⁻¹) • (h • q)) :=
          translationLength_le _ (h • q)
      _ = Hyperboloid.hyperboloidDist (h • q) (h • (g • q)) := by
          congr 1; simp [mul_smul]
      _ = Hyperboloid.hyperboloidDist q (g • q) :=
          OrthochronousLorentz.hyperboloidDist_smul h q (g • q)
  · rw [le_translationLength_iff]
    intro q
    calc translationLength g
        ≤ Hyperboloid.hyperboloidDist (h⁻¹ • q) (g • (h⁻¹ • q)) :=
          translationLength_le g (h⁻¹ • q)
      _ = Hyperboloid.hyperboloidDist (h • (h⁻¹ • q)) (h • (g • (h⁻¹ • q))) :=
          (OrthochronousLorentz.hyperboloidDist_smul h _ _).symm
      _ = Hyperboloid.hyperboloidDist q ((h * g * h⁻¹) • q) := by
          simp [mul_smul]

@[simp] theorem translationLength_inv (g : OrthochronousLorentz V) :
    translationLength g⁻¹ = translationLength g := by
  have hle : ∀ x : OrthochronousLorentz V,
      translationLength x⁻¹ ≤ translationLength x := fun x ↦ by
    rw [le_translationLength_iff]
    intro q
    calc translationLength x⁻¹
        ≤ Hyperboloid.hyperboloidDist (x • q) (x⁻¹ • (x • q)) :=
          translationLength_le x⁻¹ (x • q)
      _ = Hyperboloid.hyperboloidDist (x • q) q := by rw [inv_smul_smul]
      _ = Hyperboloid.hyperboloidDist q (x • q) := Hyperboloid.hyperboloidDist_comm _ _
  exact le_antisymm (hle g) (by simpa using hle g⁻¹)

/-- An isometry `g ∈ O⁺(V)` is **parabolic** if it has no fixed point in `ℍⁿ` and
`translationLength g = 0`. -/
def IsParabolic (g : OrthochronousLorentz V) : Prop :=
  (∀ q : hyperboloid V, g • q ≠ q) ∧ translationLength g = 0

/-- An isometry `g ∈ O⁺(V)` is **loxodromic** if it has no fixed point in `ℍⁿ` and
`0 < translationLength g`. -/
def IsLoxodromic (g : OrthochronousLorentz V) : Prop :=
  (∀ q : hyperboloid V, g • q ≠ q) ∧ 0 < translationLength g

theorem isParabolic_or_isLoxodromic_of_forall_smul_ne {g : OrthochronousLorentz V}
    (hfix : ∀ q : hyperboloid V, g • q ≠ q) : IsParabolic g ∨ IsLoxodromic g := by
  rcases eq_or_lt_of_le (translationLength_nonneg g) with h0 | hpos
  · exact Or.inl ⟨hfix, h0.symm⟩
  · exact Or.inr ⟨hfix, hpos⟩

theorem IsParabolic.ne_one {g : OrthochronousLorentz V} (hg : IsParabolic g) : g ≠ 1 := by
  rintro rfl
  let o : hyperboloid V := ⟨(1, 0), by simp [mem_hyperboloid, minkowskiNormSq_def]⟩
  exact hg.1 o (one_smul _ o)

theorem IsLoxodromic.ne_one {g : OrthochronousLorentz V} (hg : IsLoxodromic g) : g ≠ 1 := by
  rintro rfl; exact (lt_irrefl (0 : ℝ)) (translationLength_one (V := V) ▸ hg.2)

theorem IsParabolic.not_isLoxodromic {g : OrthochronousLorentz V} (hg : IsParabolic g) :
    ¬ IsLoxodromic g := fun hl ↦ (ne_of_gt hl.2) hg.2

theorem isParabolic_conj (h g : OrthochronousLorentz V) :
    IsParabolic (h * g * h⁻¹) ↔ IsParabolic g := by
  refine ⟨fun ⟨hfix, hl⟩ ↦ ⟨fun q hq ↦ hfix (h • q) ?_, ?_⟩,
    fun ⟨hfix, hl⟩ ↦ ⟨fun q hq ↦ hfix (h⁻¹ • q) ?_, ?_⟩⟩
  · simp [mul_smul, hq]
  · rwa [translationLength_conj] at hl
  · have h1 := congrArg (h⁻¹ • ·) hq
    simpa [mul_smul] using h1
  · rwa [translationLength_conj]

theorem isLoxodromic_conj (h g : OrthochronousLorentz V) :
    IsLoxodromic (h * g * h⁻¹) ↔ IsLoxodromic g := by
  refine ⟨fun ⟨hfix, hl⟩ ↦ ⟨fun q hq ↦ hfix (h • q) ?_, ?_⟩,
    fun ⟨hfix, hl⟩ ↦ ⟨fun q hq ↦ hfix (h⁻¹ • q) ?_, ?_⟩⟩
  · simp [mul_smul, hq]
  · rwa [translationLength_conj] at hl
  · have h1 := congrArg (h⁻¹ • ·) hq
    simpa [mul_smul] using h1
  · rwa [translationLength_conj]

private lemma forall_inv_smul_ne_iff (g : OrthochronousLorentz V) :
    (∀ q : hyperboloid V, g⁻¹ • q ≠ q) ↔ ∀ q : hyperboloid V, g • q ≠ q :=
  ⟨fun h q hq ↦ h q (by rw [← hq, inv_smul_smul, hq]),
   fun h q hq ↦ h q (by rw [← hq, smul_inv_smul, hq])⟩

theorem isParabolic_inv (g : OrthochronousLorentz V) : IsParabolic g⁻¹ ↔ IsParabolic g := by
  simp only [IsParabolic, forall_inv_smul_ne_iff, translationLength_inv]

theorem isLoxodromic_inv (g : OrthochronousLorentz V) : IsLoxodromic g⁻¹ ↔ IsLoxodromic g := by
  simp only [IsLoxodromic, forall_inv_smul_ne_iff, translationLength_inv]

end TranslationLength

/-! ### 2. Upper Half-Space Distance and Similarity Displacement Formula -/

section SimilarityDisplacement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma cayleyToHyperboloid_val_eq (p : UpperHalfSpace E) :
    (cayleyToHyperboloid p : ℝ × WithLp 2 (E × ℝ)) =
      ((1 + ‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + (p : WithLp 2 (E × ℝ)).snd ^ 2) /
          (2 * (p : WithLp 2 (E × ℝ)).snd),
        WithLp.toLp 2
          ((p : WithLp 2 (E × ℝ)).snd⁻¹ • (p : WithLp 2 (E × ℝ)).fst,
            (‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + (p : WithLp 2 (E × ℝ)).snd ^ 2 - 1) /
              (2 * (p : WithLp 2 (E × ℝ)).snd))) := rfl

/-- Exact hyperbolic distance formula in the upper half-space model:
`cosh d(p, q) - 1 = (‖x - y‖² + (t - s)²) / (2 t s)`. -/
theorem cosh_hyperboloidDist_cayley_sub_one (p q : UpperHalfSpace E) :
    Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid p) (cayleyToHyperboloid q)) - 1 =
      (‖(p : WithLp 2 (E × ℝ)).fst - (q : WithLp 2 (E × ℝ)).fst‖ ^ 2 +
        (UpperHalfSpace.height p - UpperHalfSpace.height q) ^ 2) /
        (2 * UpperHalfSpace.height p * UpperHalfSpace.height q) := by
  have hp : UpperHalfSpace.height p ≠ 0 := (UpperHalfSpace.height_pos p).ne'
  have hq : UpperHalfSpace.height q ≠ 0 := (UpperHalfSpace.height_pos q).ne'
  have hR : ∀ a b : ℝ, ⟪a, b⟫_ℝ = b * a := fun _ _ ↦ rfl
  rw [Hyperboloid.cosh_hyperboloidDist, cayleyToHyperboloid_val_eq p,
    cayleyToHyperboloid_val_eq q, lorentzForm_apply, WithLp.prod_inner_apply]
  simp only [UpperHalfSpace.snd_coe, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hR, norm_sub_sq_real]
  field_simp [hp, hq]
  ring

/-- Exact displacement formula for `lorentzSimilarity c hc A b` at `p : UpperHalfSpace E`. -/
theorem cosh_hyperboloidDist_lorentzSimilarity_eq (c : ℝ) (hc : 0 < c)
    (A : E ≃ₗᵢ[ℝ] E) (b : E) (p : UpperHalfSpace E) :
    Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid p)
        (lorentzSimilarity c hc A b • cayleyToHyperboloid p)) =
      Real.cosh (Real.log c) +
        ‖(p : WithLp 2 (E × ℝ)).fst - (c • A (p : WithLp 2 (E × ℝ)).fst + b)‖ ^ 2 /
          (2 * c * UpperHalfSpace.height p ^ 2) := by
  rw [← cayleyToHyperboloid_similarity]
  have hsub := cosh_hyperboloidDist_cayley_sub_one p (UpperHalfSpace.similarity c hc A b p)
  have hcosh : Real.cosh (Real.log c) = (c + c⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hc]
  have hp : UpperHalfSpace.height p ≠ 0 := (UpperHalfSpace.height_pos p).ne'
  have hc0 : c ≠ 0 := hc.ne'
  simp only [UpperHalfSpace.coe_similarity_apply, UpperHalfSpace.height_similarity_apply,
    WithLp.toLp_fst] at hsub
  rw [hcosh]
  have h1 : Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid p)
      (cayleyToHyperboloid (UpperHalfSpace.similarity c hc A b p))) =
      (‖(p : WithLp 2 (E × ℝ)).fst - (c • A (p : WithLp 2 (E × ℝ)).fst + b)‖ ^ 2 +
        (UpperHalfSpace.height p - c * UpperHalfSpace.height p) ^ 2) /
        (2 * UpperHalfSpace.height p * (c * UpperHalfSpace.height p)) + 1 := by linarith
  rw [h1]
  field_simp [hc0, hp]
  ring

/-- Quantitative displacement lower bound: `|log c| ≤ d(q, lorentzSimilarity c hc A b • q)`. -/
theorem abs_log_le_hyperboloidDist_lorentzSimilarity (c : ℝ) (hc : 0 < c)
    (A : E ≃ₗᵢ[ℝ] E) (b : E) (q : hyperboloid (WithLp 2 (E × ℝ))) :
    |Real.log c| ≤ Hyperboloid.hyperboloidDist q (lorentzSimilarity c hc A b • q) := by
  let p := hyperboloidToUpperHalfSpace q
  rw [(cayley_hyperboloidToUpperHalfSpace q).symm]
  have hge : Real.cosh (Real.log c) ≤
      Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid p)
        (lorentzSimilarity c hc A b • cayleyToHyperboloid p)) := by
    rw [cosh_hyperboloidDist_lorentzSimilarity_eq]
    have hnonneg : 0 ≤
        ‖(p : WithLp 2 (E × ℝ)).fst - (c • A (p : WithLp 2 (E × ℝ)).fst + b)‖ ^ 2 /
          (2 * c * UpperHalfSpace.height p ^ 2) := by
      have hp : 0 < UpperHalfSpace.height p := UpperHalfSpace.height_pos p
      positivity
    linarith
  have habs := Real.cosh_le_cosh.mp hge
  rwa [abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _)] at habs

/-- Exact translation length of any similarity:
`translationLength (lorentzSimilarity c hc A b) = |Real.log c|`. -/
@[simp] theorem translationLength_lorentzSimilarity (c : ℝ) (hc : 0 < c)
    (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    translationLength (lorentzSimilarity c hc A b) = |Real.log c| := by
  refine le_antisymm ?_ ((le_translationLength_iff _ _).mpr
    (abs_log_le_hyperboloidDist_lorentzSimilarity c hc A b))
  let pt : ℕ → UpperHalfSpace E := fun n ↦
    UpperHalfSpace.mk (WithLp.toLp 2 (0, (n : ℝ) + 1)) (by simpa using Nat.cast_add_one_pos n)
  have hseq : Tendsto (fun n : ℕ ↦
      Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid (pt n))
        (lorentzSimilarity c hc A b • cayleyToHyperboloid (pt n))))
      atTop (𝓝 (Real.cosh (Real.log c))) := by
    have hfun : ∀ n : ℕ,
        Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid (pt n))
          (lorentzSimilarity c hc A b • cayleyToHyperboloid (pt n))) =
        Real.cosh (Real.log c) + ‖b‖ ^ 2 / (2 * c * ((n : ℝ) + 1) ^ 2) := fun n ↦ by
      rw [cosh_hyperboloidDist_lorentzSimilarity_eq]
      simp [pt, UpperHalfSpace.coe_mk, UpperHalfSpace.height_mk]
    simp_rw [hfun]
    have h0 : Tendsto (fun n : ℕ ↦ ‖b‖ ^ 2 / (2 * c * ((n : ℝ) + 1) ^ 2))
        atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ 2 * c * ((n : ℝ) + 1) ^ 2) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity)
          ((tendsto_pow_atTop two_ne_zero).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      exact tendsto_const_nhds.div_atTop hden
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hcosh_le : Real.cosh (translationLength (lorentzSimilarity c hc A b)) ≤
      Real.cosh (Real.log c) := by
    refine ge_of_tendsto hseq (Eventually.of_forall fun n ↦ ?_)
    rw [Real.cosh_le_cosh, abs_of_nonneg (translationLength_nonneg _),
      abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _)]
    exact translationLength_le _ _
  have habs := Real.cosh_le_cosh.mp hcosh_le
  rwa [abs_of_nonneg (translationLength_nonneg _)] at habs

theorem lorentzSimilarity_pow (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (n : ℕ) :
    lorentzSimilarity c hc A 0 ^ n = lorentzSimilarity (c ^ n) (pow_pos hc n) (A ^ n) 0 := by
  induction n with
  | zero =>
      simp only [pow_zero]
      exact lorentzSimilarity_one.symm
  | succ m ih =>
      rw [pow_succ', ih, lorentzSimilarity_mul]
      simp only [pow_succ', map_zero, smul_zero, add_zero]
      congr 1

end SimilarityDisplacement

/-! ### 3. Boundary Fixed Points and Complete Classification -/

section Classification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_fixedPoint_similarity {c : ℝ} (hc : 0 < c) (hc_ne : c ≠ 1)
    (A : E ≃ₗᵢ[ℝ] E) (b : E) : ∃ x₀ : E, c • A x₀ + b = x₀ := by
  rcases lt_or_gt_of_ne hc_ne with hlt | hgt
  · let f : E → E := fun x ↦ c • A x + b
    have hcontr : ContractingWith ⟨c, hc.le⟩ f := by
      refine ⟨hlt, fun x y ↦ ?_⟩
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      have hnorm : ‖f x - f y‖ = c * ‖x - y‖ := by
        simp only [f, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, norm_smul,
          Real.norm_eq_abs, abs_of_pos hc, LinearIsometryEquiv.norm_map]
      rw [hnorm, ENNReal.ofReal_mul hc.le]
      exact le_of_eq (congrArg (· * _) (ENNReal.ofReal_eq_coe_nnreal hc.le))
    obtain ⟨x₀, hx₀, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
    exact ⟨x₀, hx₀⟩
  · let f : E → E := fun x ↦ c⁻¹ • A.symm (x - b)
    have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc
    have hcontr : ContractingWith ⟨c⁻¹, hc_inv_pos.le⟩ f := by
      refine ⟨inv_lt_one_of_one_lt₀ hgt, fun x y ↦ ?_⟩
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      have hnorm : ‖f x - f y‖ = c⁻¹ * ‖x - y‖ := by
        simp only [f, ← smul_sub, ← map_sub, sub_sub_sub_cancel_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos hc_inv_pos, LinearIsometryEquiv.norm_map]
      rw [hnorm, ENNReal.ofReal_mul hc_inv_pos.le]
      exact le_of_eq (congrArg (· * _) (ENNReal.ofReal_eq_coe_nnreal hc_inv_pos.le))
    obtain ⟨x₀, hx₀, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
    refine ⟨x₀, ?_⟩
    have h2 : c • A (c⁻¹ • A.symm (x₀ - b)) = c • A x₀ :=
      congrArg (fun u ↦ c • A u) (hx₀ : c⁻¹ • A.symm (x₀ - b) = x₀)
    rw [map_smul, A.apply_symm_apply, smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at h2
    rw [← h2]; abel

/-- Every fixed-point-free isometry `g ∈ O⁺(WithLp 2 (E × ℝ))` fixes at least one point on
`Metric.sphere 0 1`. -/
theorem exists_fixed_sphere_of_forall_smul_ne
    {g : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hfix : ∀ q : hyperboloid (WithLp 2 (E × ℝ)), g • q ≠ q) :
    ∃ ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1, g • ξ = ξ := by
  let o := cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E))
  have hex_seq : ∃ q : ℕ → hyperboloid (WithLp 2 (E × ℝ)),
      Tendsto (fun n ↦ Hyperboloid.hyperboloidDist (q n) (g • q n)) atTop
        (𝓝 (translationLength g)) := by
    have hstep : ∀ n : ℕ, ∃ q : hyperboloid (WithLp 2 (E × ℝ)),
        Hyperboloid.hyperboloidDist q (g • q) <
          translationLength g + ((n : ℝ) + 1)⁻¹ := fun n ↦ by
      by_contra hall; push Not at hall
      have hle : translationLength g + ((n : ℝ) + 1)⁻¹ ≤ translationLength g :=
        (le_translationLength_iff g _).mpr hall
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    choose q hq using hstep
    refine ⟨q, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ translationLength_le g (q n)) (fun n ↦ (hq n).le)⟩
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [add_zero] using tendsto_const_nhds.add h0
  obtain ⟨q, hq_tend⟩ := hex_seq
  let qv : ℕ → ℝ × WithLp 2 (E × ℝ) := fun n ↦ (q n : ℝ × WithLp 2 (E × ℝ))
  by_cases hbdd : ∃ R : ℝ, ∀ n : ℕ, (qv n).1 ≤ R
  · -- Case 1: minimizing sequence stays in a compact region → minimum attained at `q₀`
    obtain ⟨R, hR⟩ := hbdd
    have hq_ball : ∀ n : ℕ,
        qv n ∈ Metric.closedBall (0 : ℝ × WithLp 2 (E × ℝ)) R := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      have ht_pos : 0 < (qv n).1 := Hyperboloid.time_pos (q n)
      have hsq : (qv n).1 ^ 2 = 1 + ‖(qv n).2‖ ^ 2 := Hyperboloid.time_sq (q n)
      refine ⟨by rw [Real.norm_eq_abs, abs_of_pos ht_pos]; exact hR n, ?_⟩
      nlinarith [norm_nonneg (qv n).2, hR n]
    obtain ⟨v₀, _, φ, hφ_mono, hv₀⟩ :=
      (isCompact_closedBall (0 : ℝ × WithLp 2 (E × ℝ)) R).tendsto_subseq hq_ball
    have hv₀_mem : v₀ ∈ hyperboloid (WithLp 2 (E × ℝ)) := by
      rw [mem_hyperboloid, minkowskiNormSq_def]
      have ht1 : 1 ≤ v₀.1 := ge_of_tendsto (continuous_fst.continuousAt.tendsto.comp hv₀)
        (Eventually.of_forall fun n ↦ by
          dsimp only [Function.comp_def, qv]
          have hsq := Hyperboloid.time_sq (q (φ n))
          have hpos := Hyperboloid.time_pos (q (φ n))
          nlinarith [sq_nonneg ‖(q (φ n) : ℝ × WithLp 2 (E × ℝ)).2‖])
      have hform : lorentzForm v₀ v₀ = -1 := by
        have hcont : Continuous (fun u : ℝ × WithLp 2 (E × ℝ) ↦ lorentzForm u u) := by
          have heq : (fun u : ℝ × WithLp 2 (E × ℝ) ↦ lorentzForm u u) =
              fun u ↦ ⟪u.2, u.2⟫_ℝ - u.1 * u.1 :=
            funext fun u ↦ lorentzForm_apply u u
          rw [heq]
          exact (continuous_snd.inner continuous_snd).sub (continuous_fst.mul continuous_fst)
        refine tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hv₀)
          (tendsto_const_nhds.congr fun n ↦ ?_)
        dsimp only [Function.comp_def, qv]
        rw [lorentzForm_apply, real_inner_self_eq_norm_sq]
        linarith [Hyperboloid.time_sq (q (φ n))]
      rw [lorentzForm_apply, real_inner_self_eq_norm_sq] at hform
      exact ⟨by linarith, by linarith⟩
    let q₀ : hyperboloid (WithLp 2 (E × ℝ)) := ⟨v₀, hv₀_mem⟩
    have hmin_q₀ : Hyperboloid.hyperboloidDist q₀ (g • q₀) = translationLength g := by
      have hcont : Continuous (fun u : ℝ × WithLp 2 (E × ℝ) ↦ -lorentzForm u (g u)) := by
        have heq : (fun u : ℝ × WithLp 2 (E × ℝ) ↦ -lorentzForm u (g u)) =
            fun u ↦ -(⟪u.2, (g u).2⟫_ℝ - u.1 * (g u).1) :=
          funext fun u ↦ congrArg Neg.neg (lorentzForm_apply u (g u))
        rw [heq]
        exact ((continuous_snd.inner (continuous_snd.comp g.toEquiv.continuous)).sub
          (continuous_fst.mul (continuous_fst.comp g.toEquiv.continuous))).neg
      have hlim1 : Tendsto (fun n ↦ Real.cosh (Hyperboloid.hyperboloidDist (q (φ n))
            (g • q (φ n)))) atTop (𝓝 (Real.cosh (Hyperboloid.hyperboloidDist q₀ (g • q₀)))) := by
        have ht := hcont.continuousAt.tendsto.comp hv₀
        have heq_rhs : -lorentzForm v₀ (g v₀) =
            Real.cosh (Hyperboloid.hyperboloidDist q₀ (g • q₀)) := by
          rw [Hyperboloid.cosh_hyperboloidDist, OrthochronousLorentz.coe_smul_hyperboloid]
        rw [heq_rhs] at ht
        refine ht.congr fun n ↦ ?_
        dsimp only [Function.comp_def, qv]
        rw [Hyperboloid.cosh_hyperboloidDist, OrthochronousLorentz.coe_smul_hyperboloid]
      have hlim2 : Tendsto (fun n ↦ Real.cosh (Hyperboloid.hyperboloidDist (q (φ n))
            (g • q (φ n)))) atTop (𝓝 (Real.cosh (translationLength g))) :=
        Real.continuous_cosh.continuousAt.tendsto.comp (hq_tend.comp hφ_mono.tendsto_atTop)
      have hcosh_eq := tendsto_nhds_unique hlim1 hlim2
      have hle1 := Real.cosh_le_cosh.mp hcosh_eq.le
      have hle2 := Real.cosh_le_cosh.mp hcosh_eq.ge
      rw [abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _),
        abs_of_nonneg (translationLength_nonneg _)] at hle1 hle2
      exact le_antisymm hle1 hle2
    let s₀ : OrthochronousLorentz (WithLp 2 (E × ℝ)) :=
      (upperHalfSpaceIwasawaSection (hyperboloidToUpperHalfSpace q₀)).1
    have hs₀ : s₀ • o = q₀ := by
      rw [upperHalfSpaceIwasawaSection_smul_base, cayley_hyperboloidToUpperHalfSpace]
    let g₁ := s₀⁻¹ * g * s₀
    obtain ⟨k₁, k₂, ℓ, hℓ_nonneg, hℓ_eq, hcart⟩ := exists_cartan_decomp g₁
    let h_conj : OrthochronousLorentz (WithLp 2 (E × ℝ)) := k₁.1⁻¹ * s₀⁻¹
    let g' := h_conj * g * h_conj⁻¹
    have hℓ_pos : 0 < ℓ := by
      refine lt_of_le_of_ne hℓ_nonneg fun h0 ↦ hfix q₀ ?_
      have hd0 : Hyperboloid.hyperboloidDist o (g₁ • o) = 0 := by rw [← hℓ_eq, ← h0]
      have hg1o : g₁ • o = o := by
        have hcosh : Real.cosh (Hyperboloid.hyperboloidDist o (g₁ • o)) = 1 := by
          rw [hd0, Real.cosh_zero]
        rw [Hyperboloid.cosh_hyperboloidDist,
          show (o : ℝ × WithLp 2 (E × ℝ)) = (1, 0) from cayleyToHyperboloid_basePoint,
          lorentzForm_apply] at hcosh
        simp only [inner_zero_left, one_mul, zero_sub, neg_neg] at hcosh
        have hsq := Hyperboloid.time_sq (g₁ • o)
        rw [hcosh] at hsq
        have h2 :
            ((g₁ • o : hyperboloid (WithLp 2 (E × ℝ))) : ℝ × WithLp 2 (E × ℝ)).2 = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
        exact Subtype.ext (by
          rw [show (o : ℝ × WithLp 2 (E × ℝ)) = (1, 0) from cayleyToHyperboloid_basePoint]
          exact Prod.ext hcosh h2)
      have h1 := congrArg (s₀ • ·) hg1o
      simpa only [g₁, mul_smul, smul_inv_smul, hs₀] using h1
    have hg'_min : ∀ r : hyperboloid (WithLp 2 (E × ℝ)),
        Hyperboloid.hyperboloidDist o (g' • o) ≤ Hyperboloid.hyperboloidDist r (g' • r) := by
      intro r
      have hko : k₁.1 • o = o := Subtype.ext (by
        rw [OrthochronousLorentz.coe_smul_hyperboloid,
          show (o : ℝ × WithLp 2 (E × ℝ)) = (1, 0) from cayleyToHyperboloid_basePoint]
        exact k₁.2)
      have ho_val : Hyperboloid.hyperboloidDist o (g' • o) = translationLength g' := by
        rw [translationLength_conj, ← hmin_q₀, ← hs₀, ← hko]
        calc Hyperboloid.hyperboloidDist (k₁.1 • o) (g' • (k₁.1 • o))
            = Hyperboloid.hyperboloidDist o (g' • o) := by rw [hko]
          _ = Hyperboloid.hyperboloidDist (h_conj⁻¹ • o) (g • (h_conj⁻¹ • o)) := by
              rw [← OrthochronousLorentz.hyperboloidDist_smul h_conj⁻¹ o (g' • o)]
              simp [g', mul_smul]
          _ = Hyperboloid.hyperboloidDist (s₀ • (k₁.1 • o))
                (g • (s₀ • (k₁.1 • o))) := by simp [h_conj, mul_smul]
      rw [ho_val]; exact translationLength_le g' r
    have hg'_o : g' (1, 0) = (Real.cosh ℓ, WithLp.toLp 2 (0, Real.sinh ℓ)) := by
      have hk1o : k₁.1 (1, 0) = (1, 0) := k₁.2
      have hk2o : k₂.1 (1, 0) = (1, 0) := k₂.2
      have hg'eq : g' = lorentzBoost ℓ * (k₂.1 * k₁.1) := by
        calc g' = k₁.1⁻¹ * g₁ * k₁.1 := by simp [g', g₁, h_conj, mul_assoc]
          _ = k₁.1⁻¹ * (k₁.1 * lorentzBoost ℓ * k₂.1) * k₁.1 := by rw [hcart]
          _ = lorentzBoost ℓ * (k₂.1 * k₁.1) := by group
      rw [hg'eq, OrthochronousLorentz.mul_apply, OrthochronousLorentz.mul_apply, hk1o, hk2o,
        lorentzBoost_apply_base]
    -- First variation along `lorentzBoost s • o` forces `g' • sphereInfinity = sphereInfinity`
    let eL : WithLp 2 (E × ℝ) := WithLp.toLp 2 (0, 1)
    let a : ℝ := (g' (0, eL)).1
    let w : WithLp 2 (E × ℝ) := (g' (0, eL)).2
    have hgeL : g' (0, eL) = (a, w) := Prod.ext rfl rfl
    have heL_norm : ‖eL‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]; simp [eL]
    have hvar : ∀ s : ℝ,
        0 ≤ Real.sinh s *
          (Real.sinh s * (Real.cosh ℓ - lorentzForm ((0 : ℝ), eL) (a, w)) +
            Real.cosh s * (a - Real.sinh ℓ)) := fun s ↦ by
      let qs := lorentzBoost (E := E) s • o
      have hqs_val : (qs : ℝ × WithLp 2 (E × ℝ)) =
          Real.cosh s • ((1 : ℝ), (0 : WithLp 2 (E × ℝ))) +
            Real.sinh s • ((0 : ℝ), eL) := by
        rw [OrthochronousLorentz.coe_smul_hyperboloid,
          show (o : ℝ × WithLp 2 (E × ℝ)) = (1, 0) from cayleyToHyperboloid_basePoint,
          lorentzBoost_apply_base]
        refine Prod.ext (by simp)
          ((WithLp.ext_iff 2).mpr (Prod.ext (by simp [eL]) (by simp [eL])))
      have hle_cosh : Real.cosh (Hyperboloid.hyperboloidDist o (g' • o)) ≤
          Real.cosh (Hyperboloid.hyperboloidDist qs (g' • qs)) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _),
          abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _)]
        exact hg'_min qs
      rw [Hyperboloid.cosh_hyperboloidDist, Hyperboloid.cosh_hyperboloidDist,
        OrthochronousLorentz.coe_smul_hyperboloid g' o,
        OrthochronousLorentz.coe_smul_hyperboloid g' qs,
        show (o : ℝ × WithLp 2 (E × ℝ)) = (1, 0) from cayleyToHyperboloid_basePoint,
        hqs_val, map_add g'.toEquiv, map_smul g'.toEquiv, map_smul g'.toEquiv,
        hg'_o, hgeL] at hle_cosh
      have hL1 : lorentzForm ((1 : ℝ), (0 : WithLp 2 (E × ℝ)))
          (Real.cosh ℓ, WithLp.toLp 2 (0, Real.sinh ℓ)) = -Real.cosh ℓ := by
        simp [lorentzForm_apply]
      have hL2 : lorentzForm ((1 : ℝ), (0 : WithLp 2 (E × ℝ))) (a, w) = -a := by
        simp [lorentzForm_apply]
      have hL3 : lorentzForm ((0 : ℝ), eL) (Real.cosh ℓ, WithLp.toLp 2 (0, Real.sinh ℓ)) =
          Real.sinh ℓ := by
        rw [lorentzForm_apply, WithLp.prod_inner_apply]; simp [eL]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hL1, hL2, hL3] at hle_cosh
      have hsq : Real.cosh s ^ 2 * Real.cosh ℓ - Real.cosh ℓ =
          Real.sinh s ^ 2 * Real.cosh ℓ := by
        linear_combination Real.cosh ℓ * Real.cosh_sq_sub_sinh_sq s
      linarith [hle_cosh, hsq]
    have ha_eq : a = Real.sinh ℓ := by
      let c0 : ℝ := Real.cosh ℓ - lorentzForm ((0 : ℝ), eL) (a, w)
      let c1 : ℝ := a - Real.sinh ℓ
      have hpos_seq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hneg_seq : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa using hpos_seq.neg
      have hge0 : 0 ≤ c1 := by
        have ht : Tendsto (fun n : ℕ ↦
            Real.sinh ((n : ℝ) + 1)⁻¹ * c0 + Real.cosh ((n : ℝ) + 1)⁻¹ * c1)
            atTop (𝓝 c1) := by
          simpa [Real.sinh_zero, Real.cosh_zero] using
            ((Real.continuous_sinh.continuousAt.tendsto.comp hpos_seq).mul tendsto_const_nhds).add
              ((Real.continuous_cosh.continuousAt.tendsto.comp hpos_seq).mul tendsto_const_nhds)
        refine ge_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
        have hs : 0 < Real.sinh ((n : ℝ) + 1)⁻¹ := Real.sinh_pos_iff.mpr (by positivity)
        exact nonneg_of_mul_nonneg_right (hvar ((n : ℝ) + 1)⁻¹) hs
      have hle0 : c1 ≤ 0 := by
        have ht : Tendsto (fun n : ℕ ↦
            Real.sinh (-((n : ℝ) + 1)⁻¹) * c0 + Real.cosh (-((n : ℝ) + 1)⁻¹) * c1)
            atTop (𝓝 c1) := by
          simpa [Real.sinh_zero, Real.cosh_zero] using
            ((Real.continuous_sinh.continuousAt.tendsto.comp hneg_seq).mul tendsto_const_nhds).add
              ((Real.continuous_cosh.continuousAt.tendsto.comp hneg_seq).mul tendsto_const_nhds)
        refine le_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
        have hpos_s : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
        have hs : Real.sinh (-((n : ℝ) + 1)⁻¹) < 0 := by
          rw [Real.sinh_neg]; linarith [Real.sinh_pos_iff.mpr hpos_s]
        nlinarith [hvar (-((n : ℝ) + 1)⁻¹)]
      linarith
    have hw_inner : ⟪w, eL⟫_ℝ = Real.cosh ℓ := by
      have h0 := g'.lorentzForm_map (0, eL) (1, 0)
      rw [hgeL, hg'_o, lorentzForm_apply, lorentzForm_apply] at h0
      have hprod : ⟪w, WithLp.toLp 2 ((0 : E), Real.sinh ℓ)⟫_ℝ =
          Real.sinh ℓ * ⟪w, eL⟫_ℝ := by
        rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; simp [eL]
      rw [hprod, ha_eq] at h0
      have hsinh_ne : Real.sinh ℓ ≠ 0 := (Real.sinh_pos_iff.mpr hℓ_pos).ne'
      have hmul : Real.sinh ℓ * (⟪w, eL⟫_ℝ - Real.cosh ℓ) = 0 := by
        simp only [inner_zero_right, zero_mul, sub_zero] at h0; linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsinh_ne)
    have hw_norm : ‖w‖ ^ 2 = Real.cosh ℓ ^ 2 := by
      have h1 := g'.lorentzForm_map (0, eL) (0, eL)
      rw [hgeL, lorentzForm_apply, lorentzForm_apply, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, heL_norm, ha_eq] at h1
      linarith [Real.cosh_sq_sub_sinh_sq ℓ]
    have hw_eq : w = Real.cosh ℓ • eL := by
      have hsq : ‖w - Real.cosh ℓ • eL‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos ℓ), mul_pow,
          heL_norm, mul_one, inner_smul_right, hw_inner, hw_norm]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hg'_inf : g' • (sphereInfinity (E := E)) = sphereInfinity := Subtype.ext <| by
      rw [OrthochronousLorentz.coe_smul_sphere]
      have hsplit : ((1 : ℝ), (sphereInfinity (E := E) : WithLp 2 (E × ℝ))) =
          ((1 : ℝ), (0 : WithLp 2 (E × ℝ))) + ((0 : ℝ), eL) := by ext <;> simp [eL]
      have hval : g' (1, (sphereInfinity (E := E) : WithLp 2 (E × ℝ))) =
          Real.exp ℓ • (1, (sphereInfinity (E := E) : WithLp 2 (E × ℝ))) := by
        rw [hsplit, map_add, hg'_o, hgeL, ha_eq, hw_eq]
        have hexp : Real.cosh ℓ + Real.sinh ℓ = Real.exp ℓ := Real.cosh_add_sinh ℓ
        refine Prod.ext (by simp [hexp]) ((WithLp.ext_iff 2).mpr (Prod.ext (by simp [eL])
          (by simp [eL, hexp])))
      rw [hval]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
      exact inv_smul_smul₀ (Real.exp_pos ℓ).ne' _
    refine ⟨h_conj⁻¹ • sphereInfinity, ?_⟩
    calc g • (h_conj⁻¹ • sphereInfinity)
        = h_conj⁻¹ • (g' • sphereInfinity) := by simp [g', mul_smul]
      _ = h_conj⁻¹ • sphereInfinity := by rw [hg'_inf]
  · -- Case 2: time coordinate is unbounded → extract boundary cluster point fixed by `g`
    push Not at hbdd
    let _ := Classical.decEq (WithLp 2 (E × ℝ))
    have hex_sub : ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ (qv (φ k)).1) atTop atTop := by
      have hstep : ∀ k m : ℕ, ∃ n : ℕ, m < n ∧ (k : ℝ) < (qv n).1 := by
        intro k m
        let M : ℝ := max (k : ℝ)
          ((Finset.range (m + 1)).sup' ⟨0, by simp⟩ fun i ↦ (qv i).1)
        obtain ⟨n, hn⟩ := hbdd M
        refine ⟨n, ?_, lt_of_le_of_lt (le_max_left _ _) hn⟩
        by_contra hle; push Not at hle
        have hmem : n ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        have hle_M : (qv n).1 ≤ M :=
          le_trans (Finset.le_sup' (f := fun i ↦ (qv i).1) hmem) (le_max_right _ _)
        linarith
      choose next hnext_gt hnext_val using hstep
      let φ : ℕ → ℕ := Nat.rec (next 0 0) (fun k prev ↦ next (k + 1) prev)
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (k + 1) (φ k)
      have hφ_ge : ∀ k : ℕ, (k : ℝ) < (qv (φ k)).1 := fun k ↦ by
        cases k with
        | zero => exact hnext_val 0 0
        | succ m => exact hnext_val (m + 1) (φ m)
      exact ⟨φ, hφ_mono,
        tendsto_atTop_mono (fun k ↦ (hφ_ge k).le) tendsto_natCast_atTop_atTop⟩
    obtain ⟨φ, hφ_mono, htime_top⟩ := hex_sub
    let dir : ℕ → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 := fun k ↦
      if h : (qv (φ k)).2 = 0 then sphereInfinity
      else ⟨‖(qv (φ k)).2‖⁻¹ • (qv (φ k)).2,
        mem_sphere_zero_iff_norm.mpr (unit_smul_norm h)⟩
    obtain ⟨ξ, hξ_mem, ψ, hψ_mono, hdir_tend⟩ :=
      (isCompact_sphere (0 : WithLp 2 (E × ℝ)) 1).tendsto_subseq (fun k ↦ (dir k).2)
    let ξs : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 := ⟨ξ, hξ_mem⟩
    let idx : ℕ → ℕ := fun k ↦ φ (ψ k)
    have hidx_time : Tendsto (fun k ↦ (qv (idx k)).1) atTop atTop :=
      htime_top.comp hψ_mono.tendsto_atTop
    have hratio : Tendsto (fun k ↦ ‖(qv (idx k)).2‖ / (qv (idx k)).1) atTop (𝓝 1) := by
      have hinv2 : Tendsto (fun k ↦ ((qv (idx k)).1 ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hidx_time)
      have hsq_tend : Tendsto (fun k ↦ Real.sqrt (1 - ((qv (idx k)).1 ^ 2)⁻¹))
          atTop (𝓝 1) := by
        simpa only [Function.comp_def, sub_zero, Real.sqrt_one] using
          Real.continuous_sqrt.continuousAt.tendsto.comp
            ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv2)
      refine hsq_tend.congr' ?_
      filter_upwards [hidx_time.eventually (eventually_gt_atTop 1)] with k hk
      have ht_pos : 0 < (qv (idx k)).1 := by linarith
      have hsq : (qv (idx k)).1 ^ 2 = 1 + ‖(qv (idx k)).2‖ ^ 2 :=
        Hyperboloid.time_sq (q (idx k))
      have heq : 1 - ((qv (idx k)).1 ^ 2)⁻¹ = (‖(qv (idx k)).2‖ / (qv (idx k)).1) ^ 2 := by
        field_simp [ht_pos.ne']; linarith
      rw [heq, Real.sqrt_sq (div_nonneg (norm_nonneg _) ht_pos.le)]
    let sv : ℕ → ℝ × WithLp 2 (E × ℝ) := fun k ↦ ((qv (idx k)).1)⁻¹ • qv (idx k)
    have hscaled : Tendsto sv atTop (𝓝 ((1 : ℝ), (ξs : WithLp 2 (E × ℝ)))) := by
      have hfst : Tendsto (fun k ↦ (sv k).1) atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hidx_time.eventually (eventually_gt_atTop 0)] with k hk
        simp [sv, inv_mul_cancel₀ hk.ne']
      have hsnd : Tendsto (fun k ↦ (sv k).2) atTop (𝓝 (ξs : WithLp 2 (E × ℝ))) := by
        have hsm : Tendsto (fun k ↦
            (‖(qv (idx k)).2‖ / (qv (idx k)).1) • (dir (ψ k) : WithLp 2 (E × ℝ)))
            atTop (𝓝 (ξs : WithLp 2 (E × ℝ))) := by
          simpa only [Function.comp_def, one_smul] using hratio.smul hdir_tend
        refine hsm.congr' ?_
        filter_upwards [hidx_time.eventually (eventually_gt_atTop 1)] with k hk
        have hsq : (qv (idx k)).1 ^ 2 = 1 + ‖(qv (idx k)).2‖ ^ 2 :=
          Hyperboloid.time_sq (q (idx k))
        have hne : (qv (idx k)).2 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hsq; nlinarith
        have hdir_val : (dir (ψ k) : WithLp 2 (E × ℝ)) =
            ‖(qv (idx k)).2‖⁻¹ • (qv (idx k)).2 := by
          dsimp only [dir]
          split_ifs with h0
          · exact (hne h0).elim
          · rfl
        rw [hdir_val, smul_smul, div_eq_mul_inv]
        have hcoeff : ‖(qv (idx k)).2‖ * (qv (idx k)).1⁻¹ * ‖(qv (idx k)).2‖⁻¹ =
            (qv (idx k)).1⁻¹ := by field_simp [norm_ne_zero_iff.mpr hne]
        exact congrArg (· • (qv (idx k)).2) hcoeff
      exact hfst.prodMk_nhds hsnd
    have hform_lim : Tendsto (fun k ↦ lorentzForm (sv k) (g (sv k))) atTop
        (𝓝 (lorentzForm (1, (ξs : WithLp 2 (E × ℝ)))
          (g (1, (ξs : WithLp 2 (E × ℝ)))))) := by
      have hcont : Continuous (fun u : ℝ × WithLp 2 (E × ℝ) ↦ lorentzForm u (g u)) := by
        have heq : (fun u : ℝ × WithLp 2 (E × ℝ) ↦ lorentzForm u (g u)) =
            fun u ↦ ⟪u.2, (g u).2⟫_ℝ - u.1 * (g u).1 :=
          funext fun u ↦ lorentzForm_apply u (g u)
        rw [heq]
        exact (continuous_snd.inner (continuous_snd.comp g.toEquiv.continuous)).sub
          (continuous_fst.mul (continuous_fst.comp g.toEquiv.continuous))
      exact (hcont.continuousAt (x := (1, (ξs : WithLp 2 (E × ℝ))))).tendsto.comp hscaled
    have hform_zero : Tendsto (fun k ↦ lorentzForm (sv k) (g (sv k))) atTop (𝓝 0) := by
      have hcosh_tend : Tendsto (fun k ↦
          -Real.cosh (Hyperboloid.hyperboloidDist (q (idx k)) (g • q (idx k))))
          atTop (𝓝 (-Real.cosh (translationLength g))) :=
        (Real.continuous_cosh.continuousAt.tendsto.comp
          (hq_tend.comp (hφ_mono.comp hψ_mono).tendsto_atTop)).neg
      have hinv2 : Tendsto (fun k ↦ ((qv (idx k)).1 ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hidx_time)
      have hprod : Tendsto (fun k ↦
          ((qv (idx k)).1 ^ 2)⁻¹ *
            (-Real.cosh (Hyperboloid.hyperboloidDist (q (idx k)) (g • q (idx k)))))
          atTop (𝓝 0) := by simpa only [zero_mul] using hinv2.mul hcosh_tend
      refine hprod.congr fun k ↦ ?_
      simp only [sv]
      rw [map_smul, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
        Hyperboloid.cosh_hyperboloidDist, OrthochronousLorentz.coe_smul_hyperboloid, neg_neg]
      ring
    have hzero : lorentzForm (1, (ξs : WithLp 2 (E × ℝ)))
        (g (1, (ξs : WithLp 2 (E × ℝ)))) = 0 :=
      tendsto_nhds_unique hform_lim hform_zero
    let gξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 := g • ξs
    have hgξ_eq : g (1, (ξs : WithLp 2 (E × ℝ))) =
        (g (1, (ξs : WithLp 2 (E × ℝ)))).1 • (1, (gξ : WithLp 2 (E × ℝ))) := by
      have h1 := congrArg ((g (1, (ξs : WithLp 2 (E × ℝ)))).1 • ·)
        (g.lightlike_smul_sphere ξs).symm
      rwa [smul_smul, mul_inv_cancel₀ (g.lightlike_time_pos ξs).ne', one_smul] at h1
    rw [hgξ_eq, map_smul, smul_eq_mul, lorentzForm_apply, one_mul] at hzero
    have hinner : ⟪(ξs : WithLp 2 (E × ℝ)), (gξ : WithLp 2 (E × ℝ))⟫_ℝ = 1 := by
      have h1 := (mul_eq_zero.mp hzero).resolve_left (g.lightlike_time_pos ξs).ne'
      linarith
    have hsq0 : ‖(ξs : WithLp 2 (E × ℝ)) - (gξ : WithLp 2 (E × ℝ))‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp ξs.2,
        mem_sphere_zero_iff_norm.mp gξ.2, hinner]
      ring
    exact ⟨ξs, (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)))).symm⟩

/-- Every parabolic isometry is conjugate to a Euclidean isometry `lorentzSimilarity 1 _ A b`
with `b ≠ 0` and `A b = b`. -/
theorem IsParabolic.exists_conj_similarity {g : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hg : IsParabolic g) :
    ∃ (h : OrthochronousLorentz (WithLp 2 (E × ℝ))) (A : E ≃ₗᵢ[ℝ] E) (b : E),
      b ≠ 0 ∧ A b = b ∧ h * g * h⁻¹ = lorentzSimilarity 1 one_pos A b := by
  obtain ⟨ξ, hξ⟩ := exists_fixed_sphere_of_forall_smul_ne hg.1
  obtain ⟨h₁, hh₁⟩ :=
    OrthochronousLorentz.exists_smul_sphere_eq ξ (sphereInfinity (E := E))
  have hfix_inf : (h₁ * g * h₁⁻¹) • (sphereInfinity (E := E)) = sphereInfinity := by
    rw [mul_smul, mul_smul, ← hh₁, inv_smul_smul, hξ, hh₁]
  obtain ⟨c, hc, A, b, hsim⟩ := exists_lorentzSimilarity_of_smul_sphereInfinity hfix_inf
  have hc1 : c = 1 := by
    have h0 : |Real.log c| = 0 := by
      rw [← translationLength_lorentzSimilarity c hc A b, ← hsim, translationLength_conj, hg.2]
    rw [← Real.exp_log hc, abs_eq_zero.mp h0, Real.exp_zero]
  subst hc1
  let T : E →ₗ[ℝ] E := LinearMap.id - A.toLinearMap
  let K : Submodule ℝ E := LinearMap.range T
  obtain ⟨r, hr, b₀, hb₀_orth, hb_decomp⟩ := K.exists_add_mem_mem_orthogonal b
  obtain ⟨x₀, hx₀⟩ := hr
  have hAb₀ : A b₀ = b₀ := by
    have hinner : ∀ w : E, ⟪w, b₀ - A b₀⟫_ℝ = 0 := fun w ↦ by
      have h1 : ⟪T (A.symm w), b₀⟫_ℝ = 0 := hb₀_orth _ ⟨A.symm w, rfl⟩
      have hTw : T (A.symm w) = A.symm w - w := by
        change A.symm w - A (A.symm w) = A.symm w - w
        rw [A.apply_symm_apply]
      rw [hTw, inner_sub_left] at h1
      have h2 : ⟪A.symm w, b₀⟫_ℝ = ⟪w, A b₀⟫_ℝ := by
        rw [← A.inner_map_map (A.symm w) b₀, A.apply_symm_apply]
      rw [inner_sub_right]; linarith
    have h0 := hinner (b₀ - A b₀)
    rw [real_inner_self_eq_norm_sq] at h0
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ by
    have hpara' : IsParabolic (lorentzSimilarity 1 one_pos A b) :=
      hsim ▸ (isParabolic_conj h₁ g).mpr hg
    let p : UpperHalfSpace E := UpperHalfSpace.mk (WithLp.toLp 2 (x₀, 1)) (by simp)
    refine hpara'.1 (cayleyToHyperboloid p) ?_
    rw [← cayleyToHyperboloid_similarity]
    congr 1; apply UpperHalfSpace.ext; apply (WithLp.ext_iff 2).mpr
    have hbx : A x₀ + b = x₀ := by
      have hr' : x₀ - A x₀ = r := hx₀
      have hb' : r = b := by simpa [h0] using hb_decomp.symm
      rw [← hb', ← hr']; abel
    have hp_coe : (p : WithLp 2 (E × ℝ)) = WithLp.toLp 2 (x₀, 1) := UpperHalfSpace.coe_mk _ _
    have hp_ht : UpperHalfSpace.height p = 1 := UpperHalfSpace.height_mk _ _
    simp only [UpperHalfSpace.coe_similarity_apply, hp_coe, hp_ht, one_smul, one_mul,
      WithLp.toLp_fst, WithLp.ofLp_toLp]
    exact Prod.ext hbx rfl
  refine ⟨lorentzUpperHorocycle (-x₀) * h₁, A, b₀, hb₀_ne, hAb₀, ?_⟩
  calc (lorentzUpperHorocycle (-x₀) * h₁) * g * (lorentzUpperHorocycle (-x₀) * h₁)⁻¹
      = lorentzUpperHorocycle (-x₀) * (h₁ * g * h₁⁻¹) * lorentzUpperHorocycle x₀ := by
        rw [mul_inv_rev, lorentzUpperHorocycle_inv, neg_neg]; group
    _ = lorentzUpperHorocycle (-x₀) * lorentzSimilarity 1 one_pos A b *
          lorentzUpperHorocycle x₀ := by rw [hsim]
    _ = lorentzSimilarity 1 one_pos A (A x₀ + b - x₀) := by
        rw [lorentzUpperHorocycle_eq_similarity, lorentzUpperHorocycle_eq_similarity,
          lorentzSimilarity_mul, lorentzSimilarity_mul]
        simp only [one_mul, LinearIsometryEquiv.refl_trans, LinearIsometryEquiv.trans_refl,
          LinearIsometryEquiv.coe_refl, id_eq, one_smul, sub_eq_add_neg]
        congr 1; abel
    _ = lorentzSimilarity 1 one_pos A b₀ := by
        congr 1
        have hr' : x₀ - A x₀ = r := hx₀
        rw [hb_decomp, ← hr']; abel

/-- A parabolic isometry has a **unique** fixed point on `Metric.sphere 0 1`. -/
theorem IsParabolic.existsUnique_fixed_sphere {g : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hg : IsParabolic g) :
    ∃! ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1, g • ξ = ξ := by
  obtain ⟨h, A, b, hb_ne, hAb, hconj⟩ := hg.exists_conj_similarity
  refine ⟨h⁻¹ • sphereInfinity, ?_, ?_⟩
  · calc g • (h⁻¹ • sphereInfinity) = h⁻¹ • ((h * g * h⁻¹) • sphereInfinity) := by
          simp [mul_smul]
      _ = h⁻¹ • sphereInfinity := by rw [hconj, lorentzSimilarity_smul_sphereInfinity]
  · intro ξ hξ
    have hinf : (lorentzSimilarity 1 one_pos A b) • (h • ξ) = h • ξ := by
      rw [← hconj]; simp [mul_smul, hξ]
    by_contra hne
    have hne' : h • ξ ≠ sphereInfinity := fun heq ↦
      hne (by rw [← heq, inv_smul_smul])
    obtain ⟨z, hz⟩ := exists_stereoToSphere_eq hne'
    rw [← hz, lorentzSimilarity_smul_stereoToSphere, one_smul] at hinf
    have hAz : A z + b = z := stereoToSphere_injective hinf
    have hinner : ⟪b, b⟫_ℝ = 0 := by
      have h1 : ⟪z - A z, b⟫_ℝ = 0 := by
        rw [inner_sub_left, ← A.inner_map_map z b, hAb, sub_self]
      rwa [show z - A z = b from (eq_sub_of_add_eq' hAz).symm] at h1
    rw [real_inner_self_eq_norm_sq] at hinner
    exact hb_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hinner))

/-- Every loxodromic isometry is conjugate to `lorentzSimilarity (exp (translationLength g)) _ A 0`.
-/
theorem IsLoxodromic.exists_conj_similarity {g : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hg : IsLoxodromic g) :
    ∃ (h : OrthochronousLorentz (WithLp 2 (E × ℝ))) (A : E ≃ₗᵢ[ℝ] E),
      h * g * h⁻¹ =
        lorentzSimilarity (Real.exp (translationLength g)) (Real.exp_pos _) A 0 := by
  obtain ⟨ξ, hξ⟩ := exists_fixed_sphere_of_forall_smul_ne hg.1
  obtain ⟨h₁, hh₁⟩ :=
    OrthochronousLorentz.exists_smul_sphere_eq ξ (sphereInfinity (E := E))
  have hfix_inf : (h₁ * g * h₁⁻¹) • (sphereInfinity (E := E)) = sphereInfinity := by
    rw [mul_smul, mul_smul, ← hh₁, inv_smul_smul, hξ, hh₁]
  obtain ⟨c, hc, A, b, hsim⟩ := exists_lorentzSimilarity_of_smul_sphereInfinity hfix_inf
  have habs : |Real.log c| = translationLength g := by
    rw [← translationLength_lorentzSimilarity c hc A b, ← hsim, translationLength_conj]
  have hc_ne_one : c ≠ 1 := fun h1 ↦ by
    rw [h1, Real.log_one, abs_zero] at habs; exact hg.2.ne habs
  obtain ⟨x₀, hx₀⟩ := exists_fixedPoint_similarity hc hc_ne_one A b
  let h₂ := lorentzUpperHorocycle (-x₀) * h₁
  have hsim0 : h₂ * g * h₂⁻¹ = lorentzSimilarity c hc A 0 := by
    calc h₂ * g * h₂⁻¹
        = lorentzUpperHorocycle (-x₀) * (h₁ * g * h₁⁻¹) * lorentzUpperHorocycle x₀ := by
          simp only [h₂, mul_inv_rev, lorentzUpperHorocycle_inv, neg_neg]; group
      _ = lorentzUpperHorocycle (-x₀) * lorentzSimilarity c hc A b *
            lorentzUpperHorocycle x₀ := by rw [hsim]
      _ = lorentzSimilarity c hc A (c • A x₀ + b - x₀) := by
          rw [lorentzUpperHorocycle_eq_similarity, lorentzUpperHorocycle_eq_similarity,
            lorentzSimilarity_mul, lorentzSimilarity_mul]
          simp only [one_mul, mul_one, LinearIsometryEquiv.refl_trans,
            LinearIsometryEquiv.trans_refl, LinearIsometryEquiv.coe_refl, id_eq, one_smul,
            sub_eq_add_neg]
          congr 1; abel
      _ = lorentzSimilarity c hc A 0 := by rw [hx₀, sub_self]
  rcases lt_or_gt_of_ne hc_ne_one with hlt | hgt
  · have hlog_neg : Real.log c < 0 := Real.log_neg hc hlt
    have hcexp : c⁻¹ = Real.exp (translationLength g) := by
      rw [← habs, abs_of_neg hlog_neg, Real.exp_neg, Real.exp_log hc]
    refine ⟨lorentzUnitInversion * h₂, A, ?_⟩
    calc (lorentzUnitInversion * h₂) * g * (lorentzUnitInversion * h₂)⁻¹
        = lorentzUnitInversion * (h₂ * g * h₂⁻¹) * lorentzUnitInversion := by
          rw [mul_inv_rev, lorentzUnitInversion_inv]; group
      _ = lorentzUnitInversion * lorentzSimilarity c hc A 0 * lorentzUnitInversion := by rw [hsim0]
      _ = lorentzSimilarity c⁻¹ (inv_pos.mpr hc) A 0 :=
          lorentzUnitInversion_conj_similarity_zero c hc A
      _ = lorentzSimilarity (Real.exp (translationLength g)) (Real.exp_pos _) A 0 := by
          congr 1
  · have hlog_pos : 0 < Real.log c := Real.log_pos hgt
    have hcexp : c = Real.exp (translationLength g) := by
      rw [← habs, abs_of_pos hlog_pos, Real.exp_log hc]
    exact ⟨h₂, A, by rw [hsim0]; congr 1⟩

/-- A loxodromic isometry has exact fixed-point set `{ξ₁, ξ₂}` (`ξ₁ ≠ ξ₂`) on
`Metric.sphere 0 1`. -/
theorem IsLoxodromic.exists_two_fixed_sphere {g : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hg : IsLoxodromic g) :
    ∃ ξ₁ ξ₂ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1,
      ξ₁ ≠ ξ₂ ∧ g • ξ₁ = ξ₁ ∧ g • ξ₂ = ξ₂ ∧
      ∀ ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1,
        g • ξ = ξ → ξ = ξ₁ ∨ ξ = ξ₂ := by
  obtain ⟨h, A, hconj⟩ := hg.exists_conj_similarity
  have hc_gt : 1 < Real.exp (translationLength g) := Real.one_lt_exp_iff.mpr hg.2
  generalize translationLength g = ℓ at hconj hc_gt
  refine ⟨h⁻¹ • (sphereZero (E := E)), h⁻¹ • (sphereInfinity (E := E)), ?_, ?_, ?_, ?_⟩
  · intro heq; exact sphereZero_ne_sphereInfinity (MulAction.injective h⁻¹ heq)
  · rw [← mul_smul, show g * h⁻¹ = h⁻¹ * (h * g * h⁻¹) by group, mul_smul, hconj,
      lorentzSimilarity_smul_sphereZero, stereoToSphere_zero]
  · rw [← mul_smul, show g * h⁻¹ = h⁻¹ * (h * g * h⁻¹) by group, mul_smul, hconj,
      lorentzSimilarity_smul_sphereInfinity]
  · intro ξ hξ
    by_cases hinf : h • ξ = sphereInfinity
    · exact Or.inr (by rw [← hinf, inv_smul_smul])
    · left
      obtain ⟨z, hz⟩ := exists_stereoToSphere_eq hinf
      have hfix' : lorentzSimilarity (Real.exp ℓ) (Real.exp_pos ℓ) A 0 •
          stereoToSphere z = stereoToSphere z := by rw [hz, ← hconj]; simp [mul_smul, hξ]
      rw [lorentzSimilarity_smul_stereoToSphere, add_zero] at hfix'
      have hAz : Real.exp ℓ • A z = z := stereoToSphere_injective hfix'
      have hnorm : Real.exp ℓ * ‖z‖ = ‖z‖ := by
        have h1 := congrArg norm hAz
        rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos ℓ),
          LinearIsometryEquiv.norm_map] at h1
      have hfac : (Real.exp ℓ - 1) * ‖z‖ = 0 := by rw [sub_mul, one_mul, hnorm, sub_self]
      have hz0 : z = 0 := norm_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
        (sub_ne_zero.mpr hc_gt.ne'))
      rw [hz0, stereoToSphere_zero] at hz
      rw [hz, inv_smul_smul]

theorem isParabolic_iff_exists_conj_similarity {g : OrthochronousLorentz (WithLp 2 (E × ℝ))} :
    IsParabolic g ↔
      ∃ (h : OrthochronousLorentz (WithLp 2 (E × ℝ))) (A : E ≃ₗᵢ[ℝ] E) (b : E),
        b ≠ 0 ∧ A b = b ∧ h * g * h⁻¹ = lorentzSimilarity 1 one_pos A b := by
  refine ⟨IsParabolic.exists_conj_similarity, ?_⟩
  rintro ⟨h, A, b, hb_ne, hAb, hconj⟩
  rw [← isParabolic_conj h g, hconj]
  refine ⟨fun q hq ↦ ?_, by simp⟩
  let p := hyperboloidToUpperHalfSpace q
  have hp_fix : UpperHalfSpace.similarity 1 one_pos A b p = p :=
    PaperLib.Dynamics.HomogeneousTeichmullerRigidity.cayleyHomeomorph.injective <| by
    change cayleyToHyperboloid _ = cayleyToHyperboloid _
    rw [cayleyToHyperboloid_similarity, cayley_hyperboloidToUpperHalfSpace, hq]
  have hAx : A (p : WithLp 2 (E × ℝ)).fst + b = (p : WithLp 2 (E × ℝ)).fst := by
    simpa [UpperHalfSpace.coe_similarity_apply] using
      congrArg (fun r : UpperHalfSpace E ↦ (r : WithLp 2 (E × ℝ)).fst) hp_fix
  have hinner : ⟪b, b⟫_ℝ = 0 := by
    have h1 : ⟪(p : WithLp 2 (E × ℝ)).fst - A (p : WithLp 2 (E × ℝ)).fst, b⟫_ℝ = 0 := by
      rw [inner_sub_left, ← A.inner_map_map _ b, hAb, sub_self]
    rwa [show (p : WithLp 2 (E × ℝ)).fst - A (p : WithLp 2 (E × ℝ)).fst = b from
      (eq_sub_of_add_eq' hAx).symm] at h1
  rw [real_inner_self_eq_norm_sq] at hinner
  exact hb_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hinner))

theorem isLoxodromic_iff_exists_conj_similarity {g : OrthochronousLorentz (WithLp 2 (E × ℝ))} :
    IsLoxodromic g ↔
      ∃ (h : OrthochronousLorentz (WithLp 2 (E × ℝ))) (ℓ : ℝ) (A : E ≃ₗᵢ[ℝ] E),
        0 < ℓ ∧ h * g * h⁻¹ = lorentzSimilarity (Real.exp ℓ) (Real.exp_pos ℓ) A 0 := by
  refine ⟨fun hg ↦
    let ⟨h, A, hc⟩ := hg.exists_conj_similarity
    ⟨h, translationLength g, A, hg.2, hc⟩, ?_⟩
  rintro ⟨h, ℓ, A, hℓ, hconj⟩
  rw [← isLoxodromic_conj h g, hconj]
  refine ⟨fun q hq ↦ ?_, by simp [abs_of_pos hℓ, hℓ]⟩
  let p := hyperboloidToUpperHalfSpace q
  have hp_fix : UpperHalfSpace.similarity (Real.exp ℓ) (Real.exp_pos ℓ) A 0 p = p :=
    PaperLib.Dynamics.HomogeneousTeichmullerRigidity.cayleyHomeomorph.injective <| by
      change cayleyToHyperboloid _ = cayleyToHyperboloid _
      rw [cayleyToHyperboloid_similarity, cayley_hyperboloidToUpperHalfSpace, hq]
  have hht := congrArg UpperHalfSpace.height hp_fix
  simp only [UpperHalfSpace.height_similarity_apply] at hht
  have h1 : Real.exp ℓ = 1 :=
    mul_right_cancel₀ (UpperHalfSpace.height_pos p).ne' (by simpa using hht)
  exact (Real.one_lt_exp_iff.mpr hℓ).ne' h1

end Classification

/-! ### 4. Discrete Subgroup Lemmas -/

section DiscreteSubgroups

/-- A compact subset of a `T1Space` topological group intersects any discrete subgroup finitely. -/
theorem finite_inter_of_isCompact_discrete {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T1Space G] (Γ : Subgroup G) [DiscreteTopology Γ]
    {K : Set G} (hK : IsCompact K) : (K ∩ (Γ : Set G)).Finite := by
  have hclosed : IsClosed (Γ : Set G) := Γ.isClosed_of_discreteTopology
  have hcomp : IsCompact (K ∩ (Γ : Set G)) := hK.inter_right hclosed
  have himg : (Subtype.val : Γ → G) '' ((Subtype.val : Γ → G) ⁻¹' K) =
      K ∩ (Γ : Set G) := by ext x; simp [and_comm]
  have hpre_comp : IsCompact ((Subtype.val : Γ → G) ⁻¹' K) :=
    Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by rwa [himg])
  have hpre_fin : ((Subtype.val : Γ → G) ⁻¹' K).Finite := hpre_comp.finite_of_discrete
  rw [← himg]; exact hpre_fin.image _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Any isometry commuting with a parabolic isometry `g` fixes the unique boundary fixed point
of `g`. -/
theorem IsParabolic.fixed_sphere_eq_of_commute
    {g h : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hg : IsParabolic g) (hcomm : h * g = g * h)
    {ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1} (hξ : g • ξ = ξ) :
    h • ξ = ξ := by
  obtain ⟨ξ₀, _, huniq⟩ := hg.existsUnique_fixed_sphere
  have hξeq : ξ = ξ₀ := huniq ξ hξ
  have hhξ : g • (h • ξ) = h • ξ := by rw [← mul_smul, ← hcomm, mul_smul, hξ]
  rw [huniq (h • ξ) hhξ, hξeq]

/-- In a discrete subgroup `Γ ≤ O⁺(WithLp 2 (E × ℝ))`, a parabolic element and a loxodromic
element cannot share a boundary fixed point. -/
theorem not_exists_common_fixed_sphere_of_isParabolic_isLoxodromic
    (Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))) [DiscreteTopology Γ]
    {p γ : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hpΓ : p ∈ Γ) (hγΓ : γ ∈ Γ) (hp : IsParabolic p) (hγ : IsLoxodromic γ) :
    ¬ ∃ ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1, p • ξ = ξ ∧ γ • ξ = ξ := by
  rintro ⟨ξ, hpξ, hγξ⟩
  obtain ⟨h₁, hh₁⟩ :=
    OrthochronousLorentz.exists_smul_sphere_eq ξ (sphereInfinity (E := E))
  have hfix_p1 : (h₁ * p * h₁⁻¹) • (sphereInfinity (E := E)) = sphereInfinity := by
    rw [mul_smul, mul_smul, ← hh₁, inv_smul_smul, hpξ, hh₁]
  have hfix_γ1 : (h₁ * γ * h₁⁻¹) • (sphereInfinity (E := E)) = sphereInfinity := by
    rw [mul_smul, mul_smul, ← hh₁, inv_smul_smul, hγξ, hh₁]
  obtain ⟨c₀, hc₀, Aγ₀, bγ₀, hγ_sim0⟩ :=
    exists_lorentzSimilarity_of_smul_sphereInfinity hfix_γ1
  have hlog_ne : |Real.log c₀| ≠ 0 := by
    rw [← translationLength_lorentzSimilarity c₀ hc₀ Aγ₀ bγ₀, ← hγ_sim0,
      translationLength_conj]
    exact hγ.2.ne'
  have hc₀_ne : c₀ ≠ 1 := fun h1 ↦ hlog_ne (by rw [h1, Real.log_one, abs_zero])
  have hex_contr : ∃ (γ₁ : OrthochronousLorentz (WithLp 2 (E × ℝ)))
      (c : ℝ) (hc : 0 < c) (Aγ : E ≃ₗᵢ[ℝ] E) (bγ : E),
      γ₁ ∈ Γ ∧ c < 1 ∧ h₁ * γ₁ * h₁⁻¹ = lorentzSimilarity c hc Aγ bγ := by
    rcases lt_or_gt_of_ne hc₀_ne with hlt | hgt
    · exact ⟨γ, c₀, hc₀, Aγ₀, bγ₀, hγΓ, hlt, hγ_sim0⟩
    · refine ⟨γ⁻¹, c₀⁻¹, inv_pos.mpr hc₀, Aγ₀.symm,
        -(c₀⁻¹ • Aγ₀.symm bγ₀), Γ.inv_mem hγΓ, inv_lt_one_of_one_lt₀ hgt, ?_⟩
      rw [← lorentzSimilarity_inv c₀ hc₀ Aγ₀ bγ₀, ← hγ_sim0]; group
  obtain ⟨γ₁, c, hc, Aγ, bγ, hγ₁Γ, hc_lt, hγ_sim⟩ := hex_contr
  obtain ⟨x₀, hx₀⟩ := exists_fixedPoint_similarity hc hc_lt.ne Aγ bγ
  let h := lorentzUpperHorocycle (-x₀) * h₁
  have hγ_conj : h * γ₁ * h⁻¹ = lorentzSimilarity c hc Aγ 0 := by
    calc h * γ₁ * h⁻¹
        = lorentzUpperHorocycle (-x₀) * (h₁ * γ₁ * h₁⁻¹) *
            lorentzUpperHorocycle x₀ := by
          simp only [h, mul_inv_rev, lorentzUpperHorocycle_inv, neg_neg]; group
      _ = lorentzUpperHorocycle (-x₀) * lorentzSimilarity c hc Aγ bγ *
            lorentzUpperHorocycle x₀ := by rw [hγ_sim]
      _ = lorentzSimilarity c hc Aγ (c • Aγ x₀ + bγ - x₀) := by
          rw [lorentzUpperHorocycle_eq_similarity, lorentzUpperHorocycle_eq_similarity,
            lorentzSimilarity_mul, lorentzSimilarity_mul]
          simp only [one_mul, mul_one, LinearIsometryEquiv.refl_trans,
            LinearIsometryEquiv.trans_refl, LinearIsometryEquiv.coe_refl, id_eq, one_smul,
            sub_eq_add_neg]
          congr 1; abel
      _ = lorentzSimilarity c hc Aγ 0 := by rw [hx₀, sub_self]
  have hp_fix_inf : (h * p * h⁻¹) • (sphereInfinity (E := E)) = sphereInfinity := by
    calc (h * p * h⁻¹) • sphereInfinity
        = lorentzUpperHorocycle (-x₀) • ((h₁ * p * h₁⁻¹) •
            (lorentzUpperHorocycle x₀ • sphereInfinity)) := by
          simp only [h, mul_inv_rev, lorentzUpperHorocycle_inv, neg_neg, mul_smul]
      _ = sphereInfinity := by
          rw [lorentzUpperHorocycle_eq_similarity x₀, lorentzSimilarity_smul_sphereInfinity,
            hfix_p1, lorentzUpperHorocycle_eq_similarity (-x₀),
            lorentzSimilarity_smul_sphereInfinity]
  obtain ⟨cp, hcp, Ap, bp, hp_sim⟩ := exists_lorentzSimilarity_of_smul_sphereInfinity hp_fix_inf
  have hcp1 : cp = 1 := by
    have h0 : |Real.log cp| = 0 := by
      rw [← translationLength_lorentzSimilarity cp hcp Ap bp, ← hp_sim, translationLength_conj,
        hp.2]
    rw [← Real.exp_log hcp, abs_eq_zero.mp h0, Real.exp_zero]
  subst hcp1
  have hbp_ne : bp ≠ 0 := fun h0 ↦ by
    have hp' : IsParabolic (lorentzSimilarity 1 one_pos Ap 0) :=
      h0 ▸ hp_sim ▸ (isParabolic_conj h p).mpr hp
    refine hp'.1 (cayleyToHyperboloid upperHalfSpaceBasePoint) ?_
    rw [← cayleyToHyperboloid_similarity]
    congr 1; apply UpperHalfSpace.ext; apply (WithLp.ext_iff 2).mpr
    simp [UpperHalfSpace.coe_similarity_apply]
  let seq : ℕ → OrthochronousLorentz (WithLp 2 (E × ℝ)) :=
    fun k ↦ γ₁ ^ k * p * (γ₁ ^ k)⁻¹
  have hseq_mem : ∀ k : ℕ, seq k ∈ Γ := fun k ↦
    Γ.mul_mem (Γ.mul_mem (Γ.pow_mem hγ₁Γ k) hpΓ) (Γ.inv_mem (Γ.pow_mem hγ₁Γ k))
  have hseq_conj : ∀ k : ℕ, h * seq k * h⁻¹ =
      lorentzUpperHorocycle (c ^ k • (Aγ ^ k) bp) *
        lorentzOfLinearIsometryEquiv
          (linearIsometryEquivProdId ((Aγ ^ k) * Ap * (Aγ ^ k)⁻¹)) := fun k ↦ by
    have hpow : h * γ₁ ^ k * h⁻¹ = lorentzSimilarity (c ^ k) (pow_pos hc k) (Aγ ^ k) 0 := by
      rw [← conj_pow, hγ_conj, lorentzSimilarity_pow]
    have hpow_inv : h * (γ₁ ^ k)⁻¹ * h⁻¹ =
        lorentzSimilarity (c ^ k)⁻¹ (inv_pos.mpr (pow_pos hc k)) (Aγ ^ k).symm 0 := by
      have h1 : h * (γ₁ ^ k)⁻¹ * h⁻¹ = (h * γ₁ ^ k * h⁻¹)⁻¹ := by group
      rw [h1, hpow, lorentzSimilarity_inv]; simp
    calc h * (γ₁ ^ k * p * (γ₁ ^ k)⁻¹) * h⁻¹
        = (h * γ₁ ^ k * h⁻¹) * (h * p * h⁻¹) * (h * (γ₁ ^ k)⁻¹ * h⁻¹) := by group
      _ = lorentzSimilarity (c ^ k) (pow_pos hc k) (Aγ ^ k) 0 *
            lorentzSimilarity 1 one_pos Ap bp *
            lorentzSimilarity (c ^ k)⁻¹ (inv_pos.mpr (pow_pos hc k)) (Aγ ^ k).symm 0 := by
          rw [hpow, hp_sim, hpow_inv]
      _ = lorentzSimilarity 1 one_pos ((Aγ ^ k) * Ap * (Aγ ^ k)⁻¹)
            (c ^ k • (Aγ ^ k) bp) := by
          rw [lorentzSimilarity_mul, lorentzSimilarity_mul]
          have hcm : c ^ k * 1 * (c ^ k)⁻¹ = 1 := by
            rw [mul_one, mul_inv_cancel₀ (pow_pos hc k).ne']
          simp only [hcm, map_zero, smul_zero, add_zero, zero_add]
          congr 1
      _ = lorentzUpperHorocycle (c ^ k • (Aγ ^ k) bp) *
            lorentzOfLinearIsometryEquiv
              (linearIsometryEquivProdId ((Aγ ^ k) * Ap * (Aγ ^ k)⁻¹)) := by
          rw [← lorentzSimilarity_one_zero, lorentzUpperHorocycle_eq_similarity,
            lorentzSimilarity_mul]
          simp only [one_mul, LinearIsometryEquiv.trans_refl, LinearIsometryEquiv.coe_refl, id_eq,
            smul_zero, zero_add]
  have hseq_inj : Function.Injective seq := by
    intro k₁ k₂ heq
    have h1 := congrArg (fun g : OrthochronousLorentz (WithLp 2 (E × ℝ)) ↦
      (h * g * h⁻¹) • (sphereZero (E := E))) heq
    simp only [hseq_conj, mul_smul, ← lorentzSimilarity_one_zero,
      lorentzUpperHorocycle_eq_similarity, lorentzSimilarity_smul_sphereZero,
      stereoToSphere_zero] at h1
    have hvec : c ^ k₁ • (Aγ ^ k₁) bp = c ^ k₂ • (Aγ ^ k₂) bp :=
      stereoToSphere_injective h1
    have hnorm := congrArg norm hvec
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hc _),
      LinearIsometryEquiv.norm_map] at hnorm
    have hpow_eq : c ^ k₁ = c ^ k₂ := mul_right_cancel₀ (norm_ne_zero_iff.mpr hbp_ne) hnorm
    have hanti : StrictAnti fun k : ℕ ↦ c ^ k :=
      fun _ _ hlt ↦ pow_lt_pow_right_of_lt_one₀ hc hc_lt hlt
    exact hanti.injective hpow_eq
  let K0 : Set (OrthochronousLorentz (WithLp 2 (E × ℝ))) :=
    (lorentzUpperHorocycle '' Metric.closedBall (0 : E) ‖bp‖) *
      (lorentzBaseStabilizer (WithLp 2 (E × ℝ)) : Set _)
  have hK0_comp : IsCompact K0 :=
    ((isCompact_closedBall (0 : E) ‖bp‖).image continuous_lorentzUpperHorocycle).mul
      isCompact_lorentzBaseStabilizer
  let K : Set (OrthochronousLorentz (WithLp 2 (E × ℝ))) :=
    (fun g ↦ h⁻¹ * g * h) '' K0
  have hK_comp : IsCompact K :=
    hK0_comp.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hseq_sub : Set.range seq ⊆ K ∩ (Γ : Set _) := by
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨h * seq k * h⁻¹, ?_, by group⟩, hseq_mem k⟩
    rw [hseq_conj k]
    refine Set.mul_mem_mul ?_ (lorentzOfLinearIsometryEquiv_mem_baseStabilizer _)
    refine ⟨c ^ k • (Aγ ^ k) bp, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (pow_pos hc k), LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg bp) (pow_le_one₀ hc.le hc_lt.le)
  exact Set.infinite_range_of_injective hseq_inj
    ((finite_inter_of_isCompact_discrete Γ hK_comp).subset hseq_sub)

/-- The centralizer of a loxodromic element in a discrete subgroup `Γ ≤ O⁺` contains no
isomorphic copy of `ℤ × ℤ`. -/
theorem not_exists_injective_mulIntProdInt_commute_loxodromic
    (Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))) [DiscreteTopology Γ]
    {γ : OrthochronousLorentz (WithLp 2 (E × ℝ))} (hγ : IsLoxodromic γ)
    (ψ : Multiplicative (ℤ × ℤ) →* Γ)
    (hcomm : ∀ x : Multiplicative (ℤ × ℤ), (ψ x).1 * γ = γ * (ψ x).1) :
    ¬ Function.Injective ψ := by
  intro hinj
  obtain ⟨h, Aγ, hγ_conj⟩ := hγ.exists_conj_similarity
  have hcγ_gt : 1 < Real.exp (translationLength γ) := Real.one_lt_exp_iff.mpr hγ.2
  let sqHom : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) :=
    { toFun := fun x ↦ x * x
      map_one' := mul_one 1
      map_mul' := fun x y ↦ by rw [mul_assoc, mul_left_comm y x y, ← mul_assoc] }
  have hsq_inj : Function.Injective sqHom := by
    intro x y hxy
    have hadd : Multiplicative.toAdd x + Multiplicative.toAdd x =
        Multiplicative.toAdd y + Multiplicative.toAdd y := by
      simpa [sqHom] using congrArg Multiplicative.toAdd hxy
    have h1 : (Multiplicative.toAdd x).1 = (Multiplicative.toAdd y).1 := by
      have := congrArg Prod.fst hadd; dsimp at this; omega
    have h2 : (Multiplicative.toAdd x).2 = (Multiplicative.toAdd y).2 := by
      have := congrArg Prod.snd hadd; dsimp at this; omega
    exact Multiplicative.toAdd.injective (Prod.ext h1 h2)
  let ψ' : Multiplicative (ℤ × ℤ) →* Γ := ψ.comp sqHom
  have hψ'_inj : Function.Injective ψ' := hinj.comp hsq_inj
  -- Any `g` commuting with `h * γ * h⁻¹` preserves `{sphereZero, sphereInfinity}`, so `g^2`
  -- fixes both.
  have hfix_pair : ∀ x : Multiplicative (ℤ × ℤ),
      (h * (ψ' x).1 * h⁻¹) • (sphereZero (E := E)) = sphereZero ∧
      (h * (ψ' x).1 * h⁻¹) • (sphereInfinity (E := E)) = sphereInfinity := by
    intro x
    let g := h * (ψ x).1 * h⁻¹
    have hcomm_g : g * (h * γ * h⁻¹) = (h * γ * h⁻¹) * g := by
      calc g * (h * γ * h⁻¹) = h * ((ψ x).1 * γ) * h⁻¹ := by simp only [g]; group
        _ = h * (γ * (ψ x).1) * h⁻¹ := by rw [hcomm x]
        _ = (h * γ * h⁻¹) * g := by simp only [g]; group
    have hγ'_fix : ∀ ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1,
        (h * γ * h⁻¹) • ξ = ξ → ξ = sphereZero ∨ ξ = sphereInfinity := by
      intro ξ hξ
      by_cases hinf : ξ = sphereInfinity
      · exact Or.inr hinf
      · left
        obtain ⟨z, hz⟩ := exists_stereoToSphere_eq hinf
        rw [hγ_conj, ← hz, lorentzSimilarity_smul_stereoToSphere, add_zero] at hξ
        have hAz : Real.exp (translationLength γ) • Aγ z = z := stereoToSphere_injective hξ
        have hnorm : Real.exp (translationLength γ) * ‖z‖ = ‖z‖ := by
          have h1 := congrArg norm hAz
          rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            LinearIsometryEquiv.norm_map] at h1
        have hfac : (Real.exp (translationLength γ) - 1) * ‖z‖ = 0 := by
          rw [sub_mul, one_mul, hnorm, sub_self]
        have hz0 : z = 0 := norm_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
          (sub_ne_zero.mpr hcγ_gt.ne'))
        rw [← hz, hz0, stereoToSphere_zero]
    have hpres : ∀ ξ ∈ ({sphereZero, sphereInfinity} :
        Set (Metric.sphere (0 : WithLp 2 (E × ℝ)) 1)),
        g • ξ = sphereZero ∨ g • ξ = sphereInfinity := by
      rintro ξ (rfl | rfl)
      · exact hγ'_fix _ (by
          rw [← mul_smul, ← hcomm_g, mul_smul, hγ_conj, lorentzSimilarity_smul_sphereZero,
            stereoToSphere_zero])
      · exact hγ'_fix _ (by
          rw [← mul_smul, ← hcomm_g, mul_smul, hγ_conj, lorentzSimilarity_smul_sphereInfinity])
    have hg2 : h * (ψ' x).1 * h⁻¹ = g * g := by
      change h * (ψ (x * x)).1 * h⁻¹ = g * g
      rw [map_mul]; simp only [Subgroup.coe_mul, g]; group
    rw [hg2]
    rcases hpres sphereZero (Or.inl rfl) with h0 | h0 <;>
      rcases hpres sphereInfinity (Or.inr rfl) with h1 | h1
    · exfalso; exact sphereZero_ne_sphereInfinity (MulAction.injective g (h0.trans h1.symm))
    · exact ⟨by rw [mul_smul, h0, h0], by rw [mul_smul, h1, h1]⟩
    · exact ⟨by rw [mul_smul, h0, h1], by rw [mul_smul, h1, h0]⟩
    · exfalso; exact sphereZero_ne_sphereInfinity (MulAction.injective g (h0.trans h1.symm))
  have hdecomp : ∀ x : Multiplicative (ℤ × ℤ),
      ∃ (t : ℝ) (k : lorentzBaseStabilizer (WithLp 2 (E × ℝ))),
        h * (ψ' x).1 * h⁻¹ = lorentzBoost t * k.1 ∧
        t = Real.log (((h * (ψ' x).1 * h⁻¹)
          (1, (sphereInfinity (E := E) : WithLp 2 (E × ℝ)))).1) := fun x ↦ by
    obtain ⟨hfix0, hfix_inf⟩ := hfix_pair x
    obtain ⟨c, hc, A, b, hsim⟩ := exists_lorentzSimilarity_of_smul_sphereInfinity hfix_inf
    have hb0 : b = 0 := by
      rw [hsim, lorentzSimilarity_smul_sphereZero, ← stereoToSphere_zero] at hfix0
      exact stereoToSphere_injective hfix0
    subst hb0
    refine ⟨Real.log c, ⟨lorentzOfLinearIsometryEquiv (linearIsometryEquivProdId A),
      lorentzOfLinearIsometryEquiv_mem_baseStabilizer _⟩, ?_, ?_⟩
    · change h * (ψ' x).1 * h⁻¹ =
        lorentzBoost (Real.log c) * lorentzOfLinearIsometryEquiv (linearIsometryEquivProdId A)
      rw [hsim, lorentzBoost_eq_similarity, ← lorentzSimilarity_one_zero, lorentzSimilarity_mul]
      simp only [Real.exp_log hc, mul_one, LinearIsometryEquiv.trans_refl,
        LinearIsometryEquiv.coe_refl, id_eq, smul_zero, add_zero]
    · rw [hsim, lorentzSimilarity_apply_sphereInfinity]; simp
  let Lfun : ℤ × ℤ → ℝ := fun z ↦
    Real.log (((h * (ψ' (Multiplicative.ofAdd z)).1 * h⁻¹)
      (1, (sphereInfinity (E := E) : WithLp 2 (E × ℝ)))).1)
  have hL_add : ∀ z₁ z₂ : ℤ × ℤ,
      Lfun (z₁ + z₂) = Lfun z₁ + Lfun z₂ := fun z₁ z₂ ↦ by
    have hmul : h * (ψ' (Multiplicative.ofAdd (z₁ + z₂))).1 * h⁻¹ =
        (h * (ψ' (Multiplicative.ofAdd z₁)).1 * h⁻¹) *
          (h * (ψ' (Multiplicative.ofAdd z₂)).1 * h⁻¹) := by
      rw [ofAdd_add, map_mul, Subgroup.coe_mul]; group
    have hscale : ∀ z : ℤ × ℤ,
        (h * (ψ' (Multiplicative.ofAdd z)).1 * h⁻¹)
          (1, (sphereInfinity (E := E) : WithLp 2 (E × ℝ))) =
        ((h * (ψ' (Multiplicative.ofAdd z)).1 * h⁻¹)
          (1, (sphereInfinity (E := E) : WithLp 2 (E × ℝ)))).1 •
          (1, (sphereInfinity (E := E) : WithLp 2 (E × ℝ))) := fun z ↦ by
      obtain ⟨c, hc, A, b, hsim⟩ :=
        exists_lorentzSimilarity_of_smul_sphereInfinity (hfix_pair (Multiplicative.ofAdd z)).2
      rw [hsim, lorentzSimilarity_apply_sphereInfinity]; simp
    have hpos1 : 0 < ((h * (ψ' (Multiplicative.ofAdd z₁)).1 * h⁻¹)
        (1, (sphereInfinity (E := E) : WithLp 2 (E × ℝ)))).1 :=
      (h * (ψ' (Multiplicative.ofAdd z₁)).1 * h⁻¹).lightlike_time_pos sphereInfinity
    have hpos2 : 0 < ((h * (ψ' (Multiplicative.ofAdd z₂)).1 * h⁻¹)
        (1, (sphereInfinity (E := E) : WithLp 2 (E × ℝ)))).1 :=
      (h * (ψ' (Multiplicative.ofAdd z₂)).1 * h⁻¹).lightlike_time_pos sphereInfinity
    have h1 : ((h * (ψ' (Multiplicative.ofAdd (z₁ + z₂))).1 * h⁻¹)
        (1, (sphereInfinity (E := E) : WithLp 2 (E × ℝ)))).1 =
        ((h * (ψ' (Multiplicative.ofAdd z₁)).1 * h⁻¹)
          (1, (sphereInfinity (E := E) : WithLp 2 (E × ℝ)))).1 *
        ((h * (ψ' (Multiplicative.ofAdd z₂)).1 * h⁻¹)
          (1, (sphereInfinity (E := E) : WithLp 2 (E × ℝ)))).1 := by
      let g₁ := h * (ψ' (Multiplicative.ofAdd z₁)).1 * h⁻¹
      let g₂ := h * (ψ' (Multiplicative.ofAdd z₂)).1 * h⁻¹
      let vInf : ℝ × WithLp 2 (E × ℝ) := (1, (sphereInfinity (E := E) : WithLp 2 (E × ℝ)))
      have hvec : (g₁ * g₂) vInf = ((g₁ vInf).1 * (g₂ vInf).1) • vInf := by
        calc (g₁ * g₂) vInf = g₁ (g₂ vInf) := OrthochronousLorentz.mul_apply g₁ g₂ vInf
          _ = g₁ ((g₂ vInf).1 • vInf) := congrArg (g₁ ·) (hscale z₂)
          _ = (g₂ vInf).1 • g₁ vInf := map_smul g₁.toEquiv _ _
          _ = (g₂ vInf).1 • ((g₁ vInf).1 • vInf) := congrArg ((g₂ vInf).1 • ·) (hscale z₁)
          _ = ((g₁ vInf).1 * (g₂ vInf).1) • vInf := by rw [smul_smul, mul_comm]
      rw [hmul]
      simpa only [vInf, Prod.smul_fst, smul_eq_mul, mul_one] using congrArg Prod.fst hvec
    simp only [Lfun, h1, Real.log_mul hpos1.ne' hpos2.ne']
  let L : (ℤ × ℤ) →+ ℝ := AddMonoidHom.mk' Lfun hL_add
  let α : ℝ := L (1, 0)
  let β : ℝ := L (0, 1)
  have hL_eval : ∀ a b : ℤ, L (a, b) = (a : ℝ) * α + (b : ℝ) * β := fun a b ↦ by
    have hsplit : (a, b) = a • ((1 : ℤ), (0 : ℤ)) + b • ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
  let M : ℝ := |α|
  let zSeq : ℕ → ℤ × ℤ := fun n ↦
    if α = 0 then ((n : ℤ), 0) else (-⌊(n : ℝ) * (β / α)⌋, (n : ℤ))
  have hzSeq_inj : Function.Injective zSeq := by
    intro n₁ n₂ heq
    by_cases hα : α = 0
    · simp only [zSeq, hα, ↓reduceIte, Prod.mk.injEq, Nat.cast_inj] at heq; exact heq.1
    · simp only [zSeq, hα, ↓reduceIte, Prod.mk.injEq, Nat.cast_inj] at heq; exact heq.2
  have hzSeq_bdd : ∀ n : ℕ, L (zSeq n) ∈ Set.Icc (-M) M := fun n ↦ by
    rw [Set.mem_Icc, ← abs_le]
    by_cases hα : α = 0
    · simp [zSeq, hα, hL_eval, M]
    · simp only [zSeq, hα, ↓reduceIte, hL_eval, Int.cast_neg, Int.cast_natCast]
      have hfac : (-(⌊(n : ℝ) * (β / α)⌋ : ℝ)) * α + (n : ℝ) * β =
          α * ((n : ℝ) * (β / α) - ⌊(n : ℝ) * (β / α)⌋) := by field_simp [hα]; ring
      rw [hfac, abs_mul]
      have h0 : 0 ≤ (n : ℝ) * (β / α) - ⌊(n : ℝ) * (β / α)⌋ := Int.fract_nonneg _
      have h1 : (n : ℝ) * (β / α) - ⌊(n : ℝ) * (β / α)⌋ < 1 := Int.fract_lt_one _
      rw [abs_of_nonneg h0]
      exact mul_le_of_le_one_right (abs_nonneg α) h1.le
  let K0 : Set (OrthochronousLorentz (WithLp 2 (E × ℝ))) :=
    (lorentzBoost '' Set.Icc (-M) M) * (lorentzBaseStabilizer (WithLp 2 (E × ℝ)) : Set _)
  have hK0_comp : IsCompact K0 :=
    (isCompact_Icc.image continuous_lorentzBoost).mul isCompact_lorentzBaseStabilizer
  let K : Set (OrthochronousLorentz (WithLp 2 (E × ℝ))) := (fun g ↦ h⁻¹ * g * h) '' K0
  have hK_comp : IsCompact K :=
    hK0_comp.image ((continuous_const.mul continuous_id).mul continuous_const)
  let elemSeq : ℕ → OrthochronousLorentz (WithLp 2 (E × ℝ)) :=
    fun n ↦ (ψ' (Multiplicative.ofAdd (zSeq n))).1
  have helem_inj : Function.Injective elemSeq :=
    Subtype.val_injective.comp (hψ'_inj.comp (Multiplicative.ofAdd.injective.comp hzSeq_inj))
  have helem_sub : Set.range elemSeq ⊆ K ∩ (Γ : Set _) := by
    rintro _ ⟨n, rfl⟩
    refine ⟨⟨h * elemSeq n * h⁻¹, ?_, by group⟩, (ψ' (Multiplicative.ofAdd (zSeq n))).2⟩
    obtain ⟨t, k, htk, ht_eq⟩ := hdecomp (Multiplicative.ofAdd (zSeq n))
    rw [show h * elemSeq n * h⁻¹ = lorentzBoost t * k.1 from htk]
    refine Set.mul_mem_mul ⟨t, ?_, rfl⟩ k.2
    rw [ht_eq]; exact hzSeq_bdd n
  exact Set.infinite_range_of_injective helem_inj
    ((finite_inter_of_isCompact_discrete Γ hK_comp).subset helem_sub)

end DiscreteSubgroups

end TauCeti
end
