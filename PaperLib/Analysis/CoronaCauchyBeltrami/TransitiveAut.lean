module

public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.Topology.Covering.Countable

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Bases
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Action
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification
import TauCeti.Geometry.Manifold.Algebra.Quotient
import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism
import TauCeti.Geometry.Manifold.Instances.UniversalCover
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Topology
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Farkas–Kra Classification of Compact Riemann Surfaces with Transitive Automorphism Group

This module proves the Farkas–Kra classification of compact connected Hausdorff second-countable
Riemann surfaces with transitive biholomorphic automorphism group
(`Complex.riemannSurfaceTransitiveAutClassification`) from the Poincaré–Koebe uniformization
theorem (`Complex.poincareKoebe_uniformization`), together with supporting infrastructure and
sharpness counterexamples,

1. **$\mathrm{SL}_2(\mathbb{R})$ and $\mathrm{PSL}_2(\mathbb{R})$ centralizer rigidity**
   (`Complex.sl2_mul_ne_neg_mul`, `Complex.matrix_fin2_comm_of_comm_nonscalar`,
   `Complex.psl2R_comm_of_comm_ne_one`): no two matrices in $\mathrm{SL}_2(\mathbb{R})$
   anticommute, and the centralizer of any nontrivial element of $\mathrm{PSL}_2(\mathbb{R})$ is
   abelian.
2. **Automorphisms of $\mathbb{H}$ and abelian quotients**
   (`Complex.exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane`,
   `Complex.not_compactSpace_of_abelian_free_psl2R_quotient`): every biholomorphic automorphism of
   $\mathbb{H}$ acts via a unique element of $\mathrm{PSL}_2(\mathbb{R})$, and no abelian free
   subgroup of $\mathrm{PSL}_2(\mathbb{R})$ admits a compact quotient.
3. **Sharpness counterexamples**
   (`Complex.not_biholomorph_riemannSphere_or_markedComplexTorus_complex`,
   `Complex.not_biholomorph_riemannSphere_or_markedComplexTorus_upperHalfPlane`,
   `Complex.hasTransitiveBiholomorphAut_sum_riemannSphere`,
   `Complex.not_biholomorph_riemannSphere_or_markedComplexTorus_sum_riemannSphere`): dropping
   compactness ($\mathbb{C}$, $\mathbb{H}$) or connectedness ($\widehat{\mathbb{C}} \oplus
   \widehat{\mathbb{C}}$) refutes the classification.
4. **Farkas–Kra classification** (`Complex.riemannSurfaceTransitiveAutClassification` and its
   unpacked form): every compact connected Hausdorff second-countable Riemann surface with
   transitive biholomorphic automorphism group is biholomorphic either to `OnePoint ℂ` or to
   `MarkedComplexTorus τ` for some $\tau \in \mathbb{H}$.

## Main declarations

- `Complex.sl2_mul_ne_neg_mul`, `Complex.matrix_fin2_comm_of_comm_nonscalar`,
  `Complex.psl2R_comm_of_comm_ne_one`.
- `Complex.exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane`,
  `Complex.not_compactSpace_of_abelian_free_psl2R_quotient`,
  `Complex.exists_fixedPoint_gl2C_onePoint`.
- `Complex.not_biholomorph_riemannSphere_or_markedComplexTorus_complex`,
  `Complex.not_biholomorph_riemannSphere_or_markedComplexTorus_upperHalfPlane`,
  `Complex.hasTransitiveBiholomorphAut_sum_riemannSphere`,
  `Complex.not_biholomorph_riemannSphere_or_markedComplexTorus_sum_riemannSphere`.
- `Complex.riemannSurfaceTransitiveAutClassification`,
  `Complex.nonempty_biholomorph_riemannSphere_or_markedComplexTorus_of_hasTransitiveBiholomorphAut`.

- `sec:ccb-riemann-uniformization`: `Complex.riemannSurfaceTransitiveAutClassification`,
  `Complex.psl2R_comm_of_comm_ne_one`
- `thm:ccb-poincare-koebe-farkas-kra`: `Complex.riemannSurfaceTransitiveAutClassification`,
  `Complex.nonempty_biholomorph_riemannSphere_or_markedComplexTorus_of_hasTransitiveBiholomorphAut`,
  `Complex.not_biholomorph_riemannSphere_or_markedComplexTorus_complex`,
  `Complex.not_biholomorph_riemannSphere_or_markedComplexTorus_upperHalfPlane`,
  `Complex.hasTransitiveBiholomorphAut_sum_riemannSphere`,
  `Complex.not_biholomorph_riemannSphere_or_markedComplexTorus_sum_riemannSphere`
-/

public section

open Filter Function Matrix Metric OnePoint Set Topology TopologicalSpace
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane

/-! ### Auxiliary topological lemmas -/

private lemma countable_of_pairwiseDisjoint_nonempty_isOpen {X ι : Type*} [TopologicalSpace X]
    [SeparableSpace X] {U : ι → Set X} (hopen : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty) (hdisj : Pairwise (Disjoint on U)) : Countable ι := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable D := hD_count.to_subtype
  have hmem : ∀ i, ∃ d : D, (d : X) ∈ U i := fun i ↦ by
    obtain ⟨x, hxU, hxD⟩ := hD_dense.inter_open_nonempty (U i) (hopen i) (hne i)
    exact ⟨⟨x, hxD⟩, hxU⟩
  choose f hf using hmem
  refine Function.Injective.countable (f := f) fun i j hij ↦ ?_
  by_contra hne_ij
  exact Set.disjoint_left.mp (hdisj hne_ij) (hf i) (hij ▸ hf j)

private lemma isBounded_range_of_isQuotientMap_compact {X S : Type*} [TopologicalSpace X]
    [TopologicalSpace S] [CompactSpace S] {p : X → S} (hp : IsQuotientMap p)
    {g : X → ℝ} (hg : Continuous g) (hinv : ∀ x y : X, p x = p y → g x = g y) :
    Bornology.IsBounded (Set.range g) := by
  let f : S → ℝ := fun s ↦ g (Classical.choose (hp.surjective s))
  have hfp : f ∘ p = g := funext fun x ↦ hinv _ x (Classical.choose_spec (hp.surjective (p x)))
  have hf_cont : Continuous f := hp.continuous_iff.mpr (hfp.symm ▸ hg)
  have hrange : Set.range g = Set.range f := by
    rw [← hfp, Set.range_comp, hp.surjective.range_eq, Set.image_univ]
  exact hrange ▸ (isCompact_range hf_cont).isBounded

namespace Complex

section SL2CentralizerRigidity

/-- No two matrices in $\mathrm{SL}_2(\mathbb{R})$ anticommute: $M H \ne - (H M)$. -/
theorem sl2_mul_ne_neg_mul {H M : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : H.det = 1) (hM : M.det = 1) : M * H ≠ -(H * M) := by
  intro heq
  set p := H 0 0; set q := H 0 1; set r := H 1 0; set s := H 1 1
  set a := M 0 0; set b := M 0 1; set c := M 1 0; set d := M 1 1
  have hdetH : p * s - q * r = 1 := by simpa [Matrix.det_fin_two, p, q, r, s] using hH
  have hdetM : a * d - b * c = 1 := by simpa [Matrix.det_fin_two, a, b, c, d] using hM
  have e00 : 2 * a * p + b * r + c * q = 0 := by
    have h := congrFun (congrFun heq 0) 0
    simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two] at h; linarith
  have e01 : a * q + b * s + p * b + q * d = 0 := by
    have h := congrFun (congrFun heq 0) 1
    simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two] at h; linarith
  have e10 : c * p + d * r + r * a + s * c = 0 := by
    have h := congrFun (congrFun heq 1) 0
    simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two] at h; linarith
  have e11 : c * q + 2 * d * s + r * b = 0 := by
    have h := congrFun (congrFun heq 1) 1
    simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two] at h; linarith
  have htrH : p + s = 0 := by
    linear_combination (d * e00 - b * e10 - c * e01 + a * e11 - 2 * (p + s) * hdetM) / 2
  have htrM : a + d = 0 := by
    linear_combination (s * e00 - r * e01 - q * e10 + p * e11 - 2 * (a + d) * hdetH) / 2
  have hqr : q * r = -(1 + p ^ 2) := by linear_combination -hdetH + p * htrH
  have hbc : b * c = -(1 + a ^ 2) := by linear_combination -hdetM + a * htrM
  have hcontra : (b * r - c * q) ^ 2 + 4 * a ^ 2 + 4 * p ^ 2 + 4 = 0 := by
    linear_combination (b * r + c * q - 2 * a * p) * e00 - 4 * (q * r) * hbc +
      4 * (1 + a ^ 2) * hqr
  nlinarith [sq_nonneg (b * r - c * q), sq_nonneg a, sq_nonneg p]

private lemma exists_linear_comb_one_of_comm_nonscalar {H M : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : ¬ ∃ c : ℝ, H = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (hcomm : M * H = H * M) :
    ∃ α β : ℝ, M = α • (1 : Matrix (Fin 2) (Fin 2) ℝ) + β • H := by
  set p := H 0 0; set q := H 0 1; set r := H 1 0; set s := H 1 1
  set a := M 0 0; set b := M 0 1; set c := M 1 0; set d := M 1 1
  have e00 : b * r = c * q := by
    have h := congrFun (congrFun hcomm 0) 0; simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    linarith
  have e01 : (a - d) * q = b * (p - s) := by
    have h := congrFun (congrFun hcomm 0) 1; simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    linarith
  have e10 : (a - d) * r = c * (p - s) := by
    have h := congrFun (congrFun hcomm 1) 0; simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    linarith
  have hmk : ∀ β : ℝ, (a - d = β * (p - s)) → b = β * q → c = β * r →
      M = (d - β * s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + β • H := fun β h1 h2 h3 ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
        ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, mul_one, mul_zero, zero_add]
    · change a = d - β * s + β * p; linarith
    · exact h2
    · exact h3
    · change d = d - β * s + β * s; ring
  by_cases hq : q ≠ 0
  · refine ⟨d - (b / q) * s, b / q, hmk (b / q) ?_ (by field_simp [hq]) ?_⟩
    · field_simp [hq]; linarith
    · field_simp [hq]; linarith
  · push Not at hq
    by_cases hr : r ≠ 0
    · refine ⟨d - (c / r) * s, c / r, hmk (c / r) ?_ ?_ (by field_simp [hr])⟩
      · field_simp [hr]; linarith
      · field_simp [hr]; linarith
    · push Not at hr
      have hps : p - s ≠ 0 := fun hps0 ↦ hH ⟨p, by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [p, q, r, s, hq, hr, sub_eq_zero.mp hps0]⟩
      have hb0 : b = 0 := (mul_eq_zero.mp (by rw [← e01, hq, mul_zero])).resolve_right hps
      have hc0 : c = 0 := (mul_eq_zero.mp (by rw [← e10, hr, mul_zero])).resolve_right hps
      refine ⟨d - ((a - d) / (p - s)) * s, (a - d) / (p - s),
        hmk ((a - d) / (p - s)) (by field_simp [hps]) (by rw [hb0, hq, mul_zero])
          (by rw [hc0, hr, mul_zero])⟩

/-- Any two $2 \times 2$ real matrices commuting with a non-scalar matrix commute with each
other. -/
theorem matrix_fin2_comm_of_comm_nonscalar {H M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : ¬ ∃ c : ℝ, H = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (h1 : M₁ * H = H * M₁) (h2 : M₂ * H = H * M₂) : M₁ * M₂ = M₂ * M₁ := by
  obtain ⟨α₁, β₁, rfl⟩ := exists_linear_comb_one_of_comm_nonscalar hH h1
  obtain ⟨α₂, β₂, rfl⟩ := exists_linear_comb_one_of_comm_nonscalar hH h2
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, one_mul, mul_one]
  rw [mul_comm α₁ α₂, mul_comm α₁ β₂, mul_comm β₁ α₂, mul_comm β₁ β₂]
  abel

private lemma sl2_comm_of_psl_comm {M H : SL(2, ℝ)}
    (h : (↑M : PSL(2, ℝ)) * (↑H : PSL(2, ℝ)) = (↑H : PSL(2, ℝ)) * (↑M : PSL(2, ℝ))) :
    (M : Matrix (Fin 2) (Fin 2) ℝ) * H = H * M := by
  have hq : (↑(M * H) : PSL(2, ℝ)) = (↑(H * M) : PSL(2, ℝ)) := by
    simpa only [QuotientGroup.mk_mul] using h
  rw [QuotientGroup.eq, Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hq
  rcases hq with hpos | hneg
  · have heq : M * H = H * M := inv_mul_eq_one.mp hpos
    simpa using congrArg Subtype.val heq
  · have heqSL : H * M = -(M * H) := by
      simpa [mul_assoc] using congrArg (fun x : SL(2, ℝ) ↦ (M * H) * x) hneg
    have heq : (H : Matrix (Fin 2) (Fin 2) ℝ) * M = -((M : Matrix (Fin 2) (Fin 2) ℝ) * H) := by
      simpa using congrArg Subtype.val heqSL
    exact absurd (by rw [heq, neg_neg]) (sl2_mul_ne_neg_mul H.prop M.prop)

/-- **Centralizer rigidity in $\mathrm{PSL}_2(\mathbb{R})$**: if a nontrivial element
$h \in \mathrm{PSL}_2(\mathbb{R})$ commutes with both $g_1$ and $g_2$, then $g_1$ and $g_2$
commute. -/
theorem psl2R_comm_of_comm_ne_one {h g₁ g₂ : PSL(2, ℝ)} (hh : h ≠ 1)
    (h1 : g₁ * h = h * g₁) (h2 : g₂ * h = h * g₂) : g₁ * g₂ = g₂ * g₁ := by
  refine QuotientGroup.induction_on h (fun H hh h1 h2 ↦ ?_) hh h1 h2
  refine QuotientGroup.induction_on g₁ (fun M₁ h1 ↦ ?_) h1
  refine QuotientGroup.induction_on g₂ (fun M₂ h2 ↦ ?_) h2
  have hH_nonscalar : ¬ ∃ c : ℝ, (H : Matrix (Fin 2) (Fin 2) ℝ) = c • 1 := by
    rintro ⟨c, hc⟩
    have hc2 : c ^ 2 = 1 := by
      have hdet := H.prop
      rw [hc, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet; exact hdet
    have hmem : H ∈ Subgroup.center SL(2, ℝ) := by
      rw [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
      rcases sq_eq_one_iff.mp hc2 with rfl | rfl
      · exact Or.inl (Subtype.ext (by simpa using hc))
      · exact Or.inr (Subtype.ext (by simpa using hc))
    exact hh ((QuotientGroup.eq_one_iff H).mpr hmem)
  have hcommSL : M₁ * M₂ = M₂ * M₁ := Subtype.ext <|
    matrix_fin2_comm_of_comm_nonscalar hH_nonscalar
      (sl2_comm_of_psl_comm h1) (sl2_comm_of_psl_comm h2)
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hcommSL]

end SL2CentralizerRigidity

section UpperHalfPlaneAutomorphisms

private lemma differentiableOn_cayley_conj (φ : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) :
    DifferentiableOn ℂ (fun w : ℂ ↦
      by
        classical
        exact if hw : w ∈ Metric.ball (0 : ℂ) 1 then
          (cayleyBiholomorphBallUpperHalfPlane.symm
            (φ (cayleyBiholomorphBallUpperHalfPlane ⟨w, hw⟩)) : ℂ)
        else 0) (Metric.ball (0 : ℂ) 1) := by
  classical
  have : Nonempty (Metric.ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
  let hopen := (Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℂ) 1)).isOpenEmbedding_subtypeVal
  let ψ : (Metric.ball (0 : ℂ) 1) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (Metric.ball (0 : ℂ) 1) :=
    (cayleyBiholomorphBallUpperHalfPlane.trans φ).trans cayleyBiholomorphBallUpperHalfPlane.symm
  have hsymm_cm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω
      (hopen.toOpenPartialHomeomorph (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ)).symm
      (Metric.ball (0 : ℂ) 1) := by
    convert contMDiffOn_isOpenEmbedding_symm hopen
    exact Subtype.range_coe.symm
  have hcomp_cd : ContDiffOn ℂ ω
      ((Subtype.val ∘ ψ) ∘
        (hopen.toOpenPartialHomeomorph (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ)).symm)
      (Metric.ball (0 : ℂ) 1) :=
    contMDiffOn_iff_contDiffOn.mp
      (((contMDiff_isOpenEmbedding hopen).comp ψ.contMDiff).comp_contMDiffOn hsymm_cm)
  refine (hcomp_cd.differentiableOn (by simp)).congr fun w hw ↦ ?_
  have hleft : (hopen.toOpenPartialHomeomorph (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ)).symm w =
      ⟨w, hw⟩ :=
    Subtype.ext (hopen.toOpenPartialHomeomorph_right_inv Subtype.val ⟨⟨w, hw⟩, rfl⟩)
  simp only [Function.comp_apply, hleft, ψ, hw, ↓reduceDIte]
  rfl

private lemma exists_psl2R_of_unitDisc_params (u : Circle) (a : Complex.UnitDisc) :
    ∃ g : PSL(2, ℝ), ∀ z : ℍ,
      ((g • z : ℍ) : ℂ) =
        Complex.I * (1 + (u : ℂ) * ((((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) - (a : ℂ)) /
          (1 - (starRingEnd ℂ) (a : ℂ) * (((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I))))) /
        (1 - (u : ℂ) * ((((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) - (a : ℂ)) /
          (1 - (starRingEnd ℂ) (a : ℂ) * (((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I))))) := by
  set uc : ℂ := (u : ℂ)
  set ac : ℂ := (a : ℂ)
  set acb : ℂ := (starRingEnd ℂ) ac
  have hu_ne : uc ≠ 0 := u.coe_ne_zero
  have hu_conj : (starRingEnd ℂ) uc = uc⁻¹ := by rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
  let A00 : ℂ := Complex.I * (1 - acb + uc * (1 - ac))
  let A01 : ℂ := uc * (1 + ac) - (1 + acb)
  let A10 : ℂ := (1 - acb) - uc * (1 - ac)
  let A11 : ℂ := Complex.I * ((1 + acb) + uc * (1 + ac))
  let α : ℂ := if uc = -1 then 1 else Complex.I * (1 + uc⁻¹)
  have hα_conj : (starRingEnd ℂ) α = -uc * α := by
    dsimp only [α]
    split_ifs with h1
    · simp [h1]
    · simp only [map_mul, Complex.conj_I, map_add, map_one, map_inv₀, hu_conj, inv_inv]
      field_simp [hu_ne]; ring
  have hreal : ∀ X : ℂ, (starRingEnd ℂ) X = -(uc⁻¹) * X → (((α * X).re : ℂ)) = α * X := by
    intro X hX
    have hconj : (starRingEnd ℂ) (α * X) = α * X := by
      rw [map_mul, hα_conj, hX]; field_simp [hu_ne]
    exact Complex.ext (by simp) (by simp [Complex.conj_eq_iff_im.mp hconj])
  have hB00 : (((α * A00).re : ℂ)) = α * A00 := hreal A00 (by
    simp only [A00, acb, map_mul, Complex.conj_I, map_add, map_sub, map_one,
      RingHomCompTriple.comp_apply, RingHom.id_apply, hu_conj]
    field_simp [hu_ne]; ring)
  have hB01 : (((α * A01).re : ℂ)) = α * A01 := hreal A01 (by
    simp only [A01, acb, map_sub, map_mul, map_add, map_one,
      RingHomCompTriple.comp_apply, RingHom.id_apply, hu_conj]
    field_simp [hu_ne]; ring)
  have hB10 : (((α * A10).re : ℂ)) = α * A10 := hreal A10 (by
    simp only [A10, acb, map_sub, map_mul, map_one,
      RingHomCompTriple.comp_apply, RingHom.id_apply, hu_conj]
    field_simp [hu_ne]; ring)
  have hB11 : (((α * A11).re : ℂ)) = α * A11 := hreal A11 (by
    simp only [A11, acb, map_mul, Complex.conj_I, map_add, map_one,
      RingHomCompTriple.comp_apply, RingHom.id_apply, hu_conj]
    field_simp [hu_ne]; ring)
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![ (α * A00).re, (α * A01).re ], ![ (α * A10).re, (α * A11).re ]]
  have ha_lt : Complex.normSq ac < 1 := by
    rw [← Complex.sq_norm]; nlinarith [a.norm_lt_one, norm_nonneg ac]
  have hA_det : A00 * A11 - A01 * A10 = -4 * uc * (1 - (Complex.normSq ac : ℂ)) := by
    have hns : ac * acb = (Complex.normSq ac : ℂ) := Complex.mul_conj ac
    dsimp only [A00, A01, A10, A11]; rw [← hns]; ring_nf; rw [Complex.I_sq]; ring
  have hB_det_pos : 0 < B.det := by
    have hdetC : (B.det : ℂ) = α ^ 2 * (A00 * A11 - A01 * A10) := by
      simp only [B, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.ofReal_sub, Complex.ofReal_mul, hB00, hB01, hB10, hB11]
      ring
    rw [hA_det] at hdetC
    dsimp only [α] at hdetC
    split_ifs at hdetC with h1
    · have hval : (B.det : ℂ) = ((4 * (1 - Complex.normSq ac) : ℝ) : ℂ) := by
        rw [hdetC, h1]; push_cast; ring
      linarith [Complex.ofReal_injective hval]
    · have h1u_ne : 1 + uc ≠ 0 := fun h0 ↦ h1 (eq_neg_of_add_eq_zero_right h0)
      have hnsu : (1 + uc) * (1 + uc⁻¹) = (Complex.normSq (1 + uc) : ℂ) := by
        simpa [hu_conj] using Complex.mul_conj (1 + uc)
      have hval : (B.det : ℂ) =
          ((4 * Complex.normSq (1 + uc) * (1 - Complex.normSq ac) : ℝ) : ℂ) := by
        rw [hdetC]; push_cast; rw [← hnsu, mul_pow, Complex.I_sq]; field_simp [hu_ne]; ring
      rw [Complex.ofReal_injective hval]
      exact mul_pos (mul_pos (by norm_num) (Complex.normSq_pos.mpr h1u_ne)) (sub_pos.mpr ha_lt)
  let gGL : GL(2, ℝ)⁺ :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero B hB_det_pos.ne', by
      simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.mkOfDetNeZero]
        using hB_det_pos⟩
  refine ⟨glPosToPSL2R gGL, fun z ↦ ?_⟩
  rw [UpperHalfPlane.glPosToPSL2R_smul]
  change (((gGL : GL (Fin 2) ℝ) • z : ℍ) : ℂ) = _
  rw [UpperHalfPlane.coe_smul_of_det_pos gGL.2]
  have hzI : (z : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im, UpperHalfPlane.coe_im] at him
    linarith [z.im_pos]
  set w : ℂ := ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp (cayley_toUnitBall_mem z)
  have hden1 : 1 - acb * w ≠ 0 := fun h0 ↦ by
    have hnorm : ‖acb‖ * ‖w‖ = 1 := by
      simpa [norm_mul] using (congrArg norm (sub_eq_zero.mp h0)).symm
    have hacb_lt : ‖acb‖ < 1 := by simpa [acb] using a.norm_lt_one
    linarith [mul_lt_mul'' hacb_lt hw_lt (norm_nonneg _) (norm_nonneg _)]
  have hden2 : 1 - uc * ((w - ac) / (1 - acb * w)) ≠ 0 := fun h0 ↦ by
    have hnorm : ‖uc * ((w - ac) / (1 - acb * w))‖ = 1 := by
      simpa using (congrArg norm (sub_eq_zero.mp h0)).symm
    have hmod : ‖(w - ac) / (1 - acb * w)‖ < 1 := by
      let hw_disc : Complex.UnitDisc := Complex.UnitDisc.mk w hw_lt
      simpa [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, ac, acb, hw_disc] using
        (TauCeti.unitDiscStandardAutomorphismEquiv 1 a hw_disc).norm_lt_one
    rw [norm_mul, show ‖uc‖ = 1 from by simp [uc], one_mul] at hnorm
    linarith
  have hB : ((gGL : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = B := rfl
  have hnum_eq : UpperHalfPlane.num (gGL : GL (Fin 2) ℝ) (z : ℂ) = α * (A00 * (z : ℂ) + A01) := by
    rw [UpperHalfPlane.num, hB]
    simp only [B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hB00, hB01]; ring
  have hden_eq : UpperHalfPlane.denom (gGL : GL (Fin 2) ℝ) (z : ℂ) = α * (A10 * (z : ℂ) + A11) := by
    rw [UpperHalfPlane.denom, hB]
    simp only [B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hB10, hB11]; ring
  have hnum_w : A00 * (z : ℂ) + A01 =
      Complex.I * (((z : ℂ) + Complex.I) * (1 - acb * w + uc * (w - ac))) := by
    dsimp only [A00, A01, w]; field_simp [hzI]; ring_nf; rw [Complex.I_sq]; ring
  have hden_w : A10 * (z : ℂ) + A11 =
      ((z : ℂ) + Complex.I) * (1 - acb * w - uc * (w - ac)) := by
    dsimp only [A10, A11, w]; field_simp [hzI]; ring
  have hden_ne : α * (((z : ℂ) + Complex.I) * (1 - acb * w - uc * (w - ac))) ≠ 0 := by
    rw [← hden_w, ← hden_eq]
    exact UpperHalfPlane.denom_ne_zero (gGL : GL (Fin 2) ℝ) z
  rw [hnum_eq, hden_eq, hnum_w, hden_w, div_eq_div_iff hden_ne hden2]
  field_simp [hden1]

/-- **Automorphism classification of $\mathbb{H}$**: every biholomorphic automorphism of the upper
half-plane $\mathbb{H}$ is the Möbius action of a unique element of $\mathrm{PSL}_2(\mathbb{R})$. -/
theorem exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane (φ : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) :
    ∃! g : PSL(2, ℝ), ∀ z : ℍ, φ z = g • z := by
  classical
  let f : ℂ → ℂ := fun w ↦
    if hw : w ∈ Metric.ball (0 : ℂ) 1 then
      (cayleyBiholomorphBallUpperHalfPlane.symm
        (φ (cayleyBiholomorphBallUpperHalfPlane ⟨w, hw⟩)) : ℂ)
    else 0
  let g : ℂ → ℂ := fun w ↦
    if hw : w ∈ Metric.ball (0 : ℂ) 1 then
      (cayleyBiholomorphBallUpperHalfPlane.symm
        (φ.symm (cayleyBiholomorphBallUpperHalfPlane ⟨w, hw⟩)) : ℂ)
    else 0
  have hf_eq : ∀ w (hw : w ∈ Metric.ball (0 : ℂ) 1),
      f w = (cayleyBiholomorphBallUpperHalfPlane.symm
        (φ (cayleyBiholomorphBallUpperHalfPlane ⟨w, hw⟩)) : ℂ) := fun w hw ↦ by
    simp only [f, hw, ↓reduceDIte]
  have hg_eq : ∀ w (hw : w ∈ Metric.ball (0 : ℂ) 1),
      g w = (cayleyBiholomorphBallUpperHalfPlane.symm
        (φ.symm (cayleyBiholomorphBallUpperHalfPlane ⟨w, hw⟩)) : ℂ) := fun w hw ↦ by
    simp only [g, hw, ↓reduceDIte]
  have hf_maps : MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun w hw ↦
    hf_eq w hw ▸ (cayleyBiholomorphBallUpperHalfPlane.symm
      (φ (cayleyBiholomorphBallUpperHalfPlane ⟨w, hw⟩))).2
  have hg_maps : MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun w hw ↦
    hg_eq w hw ▸ (cayleyBiholomorphBallUpperHalfPlane.symm
      (φ.symm (cayleyBiholomorphBallUpperHalfPlane ⟨w, hw⟩))).2
  have hgf : LeftInvOn g f (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [hg_eq (f w) (hf_maps hw),
      show (⟨f w, hf_maps hw⟩ : Metric.ball (0 : ℂ) 1) =
        cayleyBiholomorphBallUpperHalfPlane.symm
          (φ (cayleyBiholomorphBallUpperHalfPlane ⟨w, hw⟩)) from Subtype.ext (hf_eq w hw),
      cayleyBiholomorphBallUpperHalfPlane.apply_symm_apply, φ.symm_apply_apply,
      cayleyBiholomorphBallUpperHalfPlane.symm_apply_apply]
  have hfg : RightInvOn g f (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [hf_eq (g w) (hg_maps hw),
      show (⟨g w, hg_maps hw⟩ : Metric.ball (0 : ℂ) 1) =
        cayleyBiholomorphBallUpperHalfPlane.symm
          (φ.symm (cayleyBiholomorphBallUpperHalfPlane ⟨w, hw⟩)) from Subtype.ext (hg_eq w hw),
      cayleyBiholomorphBallUpperHalfPlane.apply_symm_apply, φ.apply_symm_apply,
      cayleyBiholomorphBallUpperHalfPlane.symm_apply_apply]
  obtain ⟨u, a, -, hua⟩ :=
    TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
      (differentiableOn_cayley_conj φ) (differentiableOn_cayley_conj φ.symm)
      hf_maps hg_maps hgf hfg
  obtain ⟨γ, hγ⟩ := exists_psl2R_of_unitDisc_params u a
  have hact : ∀ z : ℍ, φ z = γ • z := fun z ↦ UpperHalfPlane.ext <| by
    have hw_mem : ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) ∈ Metric.ball (0 : ℂ) 1 :=
      cayley_toUnitBall_mem z
    let w_disc : Complex.UnitDisc := Complex.UnitDisc.mk _ (mem_ball_zero_iff.mp hw_mem)
    have hfw : f (w_disc : ℂ) =
        (u : ℂ) * (((w_disc : ℂ) - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * (w_disc : ℂ))) := by
      have h := hua w_disc
      rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at h
      exact h
    have hf_eval : f (w_disc : ℂ) = (cayleyBiholomorphBallUpperHalfPlane.symm (φ z) : ℂ) := by
      rw [hf_eq (w_disc : ℂ) hw_mem]
      have hcz : cayleyBiholomorphBallUpperHalfPlane ⟨(w_disc : ℂ), hw_mem⟩ = z :=
        cayleyBiholomorphBallUpperHalfPlane.apply_symm_apply z
      rw [hcz]
    have hφz : (φ z : ℂ) =
        Complex.I * (1 + (cayleyBiholomorphBallUpperHalfPlane.symm (φ z) : ℂ)) /
          (1 - (cayleyBiholomorphBallUpperHalfPlane.symm (φ z) : ℂ)) :=
      (congrArg (fun x : ℍ ↦ (x : ℂ))
        (cayleyBiholomorphBallUpperHalfPlane.apply_symm_apply (φ z))).symm
    rw [hφz, ← hf_eval, hfw, hγ z]; rfl
  exact ⟨γ, hact, fun γ' hγ' ↦ eq_of_smul_eq_smul (α := ℍ) fun z ↦ (hγ' z).symm.trans (hact z)⟩

private lemma sl2_conj_eq_of_mul_eq (M K : SL(2, ℝ)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hmul : (M : Matrix (Fin 2) (Fin 2) ℝ) * K = K * R) :
    ((K⁻¹ * M * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = R := by
  have hKinv : ((K⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * K = 1 := by
    change ((K⁻¹ * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1; rw [inv_mul_cancel]; rfl
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc,
    hmul, ← Matrix.mul_assoc, hKinv, Matrix.one_mul]

private lemma exists_fixedPoint_sl2R_of_trace_sq_lt_four {M : SL(2, ℝ)}
    (htr : (M 0 0 + M 1 1) ^ 2 < 4) : ∃ z : ℍ, M • z = z := by
  set p := M 0 0; set q := M 0 1; set r := M 1 0; set s := M 1 1
  have hdet : p * s - q * r = 1 := by have h := M.prop; rw [Matrix.det_fin_two] at h; exact h
  have hr : r ≠ 0 := fun hr0 ↦ by
    have hps : p * s = 1 := by rw [hr0, mul_zero, sub_zero] at hdet; exact hdet
    nlinarith [sq_nonneg (p - s)]
  have hD_pos : 0 < 4 - (p + s) ^ 2 := by linarith
  set d : ℝ := Real.sqrt (4 - (p + s) ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hD_pos
  have hd_sq : d ^ 2 = 4 - (p + s) ^ 2 := Real.sq_sqrt hD_pos.le
  let σ : ℝ := if 0 < r then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσr_pos : 0 < σ / (2 * r) := by
    dsimp only [σ]
    split_ifs with hpos
    · positivity
    · exact div_pos_of_neg_of_neg (by norm_num) (by linarith [lt_of_le_of_ne (not_lt.mp hpos) hr])
  set x : ℝ := (p - s) / (2 * r)
  set y : ℝ := σ * d / (2 * r)
  have hy_pos : 0 < y := by
    rw [show y = (σ / (2 * r)) * d by dsimp only [y]; ring]; exact mul_pos hσr_pos hd_pos
  let z0 : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let z : ℍ := ⟨z0, by simpa [z0] using hy_pos⟩
  refine ⟨z, UpperHalfPlane.ext ?_⟩
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have hden : (r : ℂ) * z0 + (s : ℂ) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.toGL M) z
  change ((p : ℂ) * z0 + (q : ℂ)) / ((r : ℂ) * z0 + (s : ℂ)) = z0
  rw [div_eq_iff hden]
  have hz0_re : z0.re = x := by simp [z0]
  have hz0_im_eq : z0.im = y := by simp [z0]
  have hσd : (σ * d) ^ 2 = 4 - (p + s) ^ 2 := by rw [mul_pow, hσ_sq, one_mul, hd_sq]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, hz0_re, hz0_im_eq]
    dsimp only [x, y]; field_simp [hr]
    linear_combination -4 * hdet + hσd
  · simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, sub_zero, hz0_re, hz0_im_eq]
    dsimp only [x, y]; field_simp [hr]; ring

private lemma exists_conj_upperTriangular_of_parabolic {M : SL(2, ℝ)}
    (htr : (M 0 0 + M 1 1) ^ 2 = 4) (hns : M ≠ 1 ∧ M ≠ -1) :
    ∃ (K : SL(2, ℝ)) (ε t : ℝ), (ε = 1 ∨ ε = -1) ∧ t ≠ 0 ∧
      ((K⁻¹ * M * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![ε, t], ![0, ε]] := by
  set p := M 0 0; set q := M 0 1; set r := M 1 0; set s := M 1 1
  have hdet : p * s - q * r = 1 := by have h := M.prop; rw [Matrix.det_fin_two] at h; exact h
  have hε : p + s = 2 ∨ p + s = -2 := by
    rcases mul_eq_zero.mp (by linarith : (p + s - 2) * (p + s + 2) = 0) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hstep : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → p + s = 2 * ε →
      ∃ (K : SL(2, ℝ)) (t : ℝ), t ≠ 0 ∧
        ((K⁻¹ * M * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![ε, t], ![0, ε]] := by
    intro ε hε1 hsum
    have hε2 : ε ^ 2 = 1 := by rcases hε1 with rfl | rfl <;> norm_num
    have hqr : q * r = -(p - ε) ^ 2 := by
      have hs : s = 2 * ε - p := by linarith
      rw [hs] at hdet; linear_combination -hdet + hε2
    by_cases hr : r = 0
    · have hpε : p = ε := by
        linarith [sq_eq_zero_iff.mp (by rw [← neg_eq_zero, ← hqr, hr, mul_zero] : (p - ε) ^ 2 = 0)]
      have hsε : s = ε := by linarith
      have hq : q ≠ 0 := fun hq0 ↦ by
        rcases hε1 with rfl | rfl
        · exact hns.1 (by
            ext i j; fin_cases i <;> fin_cases j <;> simp [p, q, r, s, hpε, hq0, hr, hsε])
        · exact hns.2 (by
            ext i j; fin_cases i <;> fin_cases j <;> simp [p, q, r, s, hpε, hq0, hr, hsε])
      refine ⟨1, q, hq, by ext i j; fin_cases i <;> fin_cases j <;> simp [p, q, r, s, hpε, hr, hsε]⟩
    · let Kmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![p - ε, -(r⁻¹)], ![r, 0]]
      let K : SL(2, ℝ) := ⟨Kmat, by simp [Kmat, Matrix.det_fin_two]; field_simp [hr]⟩
      refine ⟨K, -(r⁻¹), neg_ne_zero.mpr (inv_ne_zero hr), sl2_conj_eq_of_mul_eq M K _ ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [K, Kmat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one]
      · change p * (p - ε) + q * r = (p - ε) * ε + -(r⁻¹) * 0; linear_combination hqr
      · change p * -(r⁻¹) + q * 0 = (p - ε) * -(r⁻¹) + -(r⁻¹) * ε; ring
      · change r * (p - ε) + s * r = r * ε + 0 * 0; linear_combination r * hsum
      · change r * -(r⁻¹) + s * 0 = r * -(r⁻¹) + 0 * ε; ring
  rcases hε with h2 | hm2
  · obtain ⟨K, t, ht, hK⟩ := hstep 1 (Or.inl rfl) (by linarith)
    exact ⟨K, 1, t, Or.inl rfl, ht, hK⟩
  · obtain ⟨K, t, ht, hK⟩ := hstep (-1) (Or.inr rfl) (by linarith)
    exact ⟨K, -1, t, Or.inr rfl, ht, hK⟩

private lemma exists_conj_diagonal_of_hyperbolic {M : SL(2, ℝ)}
    (htr : 4 < (M 0 0 + M 1 1) ^ 2) :
    ∃ (K : SL(2, ℝ)) (l₁ l₂ : ℝ), l₁ ≠ l₂ ∧
      ((K⁻¹ * M * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![l₁, 0], ![0, l₂]] := by
  set p := M 0 0; set q := M 0 1; set r := M 1 0; set s := M 1 1
  have hdet : p * s - q * r = 1 := by have h := M.prop; rw [Matrix.det_fin_two] at h; exact h
  by_cases hr : r = 0
  · have hps : p * s = 1 := by rw [hr, mul_zero, sub_zero] at hdet; exact hdet
    have hpns : p - s ≠ 0 := fun h0 ↦ by have hpeq : p = s := sub_eq_zero.mp h0; nlinarith
    let Kmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -(q / (p - s))], ![0, 1]]
    let K : SL(2, ℝ) := ⟨Kmat, by simp [Kmat, Matrix.det_fin_two]⟩
    refine ⟨K, p, s, sub_ne_zero.mp hpns, sl2_conj_eq_of_mul_eq M K _ ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [K, Kmat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one]
    · change p * 1 + q * 0 = 1 * p + -(q / (p - s)) * 0; ring
    · change p * -(q / (p - s)) + q * 1 = 1 * 0 + -(q / (p - s)) * s; field_simp [hpns]; ring
    · change r * 1 + s * 0 = 0 * p + 1 * 0; simp [hr]
    · change r * -(q / (p - s)) + s * 1 = 0 * 0 + 1 * s; simp [hr]
  · have hD_pos : 0 < (p + s) ^ 2 - 4 := by linarith
    set d : ℝ := Real.sqrt ((p + s) ^ 2 - 4)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hD_pos
    have hd_sq : d ^ 2 = (p + s) ^ 2 - 4 := Real.sq_sqrt hD_pos.le
    set l₁ : ℝ := (p + s + d) / 2
    set l₂ : ℝ := (p + s - d) / 2
    have hne : l₁ ≠ l₂ := fun h0 ↦ hd_pos.ne' (by dsimp only [l₁, l₂] at h0; linarith)
    have hchar1 : l₁ ^ 2 - (p + s) * l₁ + 1 = 0 := by
      dsimp only [l₁]; linear_combination (1 / 4 : ℝ) * hd_sq
    have hchar2 : l₂ ^ 2 - (p + s) * l₂ + 1 = 0 := by
      dsimp only [l₂]; linear_combination (1 / 4 : ℝ) * hd_sq
    set D : ℝ := (l₁ - l₂) * r
    have hD_ne : D ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) hr
    let Kmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![l₁ - s, (l₂ - s) / D], ![r, r / D]]
    let K : SL(2, ℝ) := ⟨Kmat, by
      simp only [Kmat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hD_def : D = (l₁ - l₂) * r := rfl
      field_simp [hD_ne]; linear_combination -hD_def⟩
    refine ⟨K, l₁, l₂, hne, sl2_conj_eq_of_mul_eq M K _ ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [K, Kmat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one]
    · change p * (l₁ - s) + q * r = (l₁ - s) * l₁ + (l₂ - s) / D * 0
      linear_combination -hdet - hchar1
    · change p * ((l₂ - s) / D) + q * (r / D) = (l₁ - s) * 0 + (l₂ - s) / D * l₂
      field_simp [hD_ne]; linear_combination -hdet - hchar2
    · change r * (l₁ - s) + s * r = r * l₁ + r / D * 0; ring
    · change r * ((l₂ - s) / D) + s * (r / D) = r * 0 + r / D * l₂; field_simp [hD_ne]; ring

/-- No compact topological space admits a quotient map from $\mathbb{H}$ whose fibers are the
orbits of a free abelian subgroup $\Gamma \le \mathrm{PSL}_2(\mathbb{R})$. -/
theorem not_compactSpace_of_abelian_free_psl2R_quotient {S : Type*} [TopologicalSpace S]
    [CompactSpace S] {p : ℍ → S} (hp : IsQuotientMap p)
    (Γ : Subgroup PSL(2, ℝ))
    (hfib : ∀ z w : ℍ, p z = p w ↔ ∃ γ ∈ Γ, γ • z = w)
    (hfree : ∀ γ ∈ Γ, γ ≠ 1 → ∀ z : ℍ, γ • z ≠ z)
    (hcomm : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ * γ₂ = γ₂ * γ₁) : False := by
  by_cases htriv : ∀ γ ∈ Γ, γ = 1
  · have hinj : Function.Injective p := fun z w hzw ↦ by
      obtain ⟨γ, hγ, rfl⟩ := (hfib z w).mp hzw; rw [htriv γ hγ, one_smul]
    let e := Equiv.ofBijective p ⟨hinj, hp.surjective⟩
    have hhom : Homeomorph ℍ S :=
      { toEquiv := e
        continuous_toFun := hp.continuous
        continuous_invFun := hp.continuous_iff.mpr (by
          change Continuous ((⇑e.symm) ∘ p)
          rw [show (⇑e.symm) ∘ p = id from funext fun z ↦ e.symm_apply_apply z]
          exact continuous_id) }
    exact not_compactSpace_upperHalfPlane hhom.symm.compactSpace
  · push Not at htriv
    obtain ⟨γ₀, hγ₀Γ, hγ₀_ne⟩ := htriv
    refine QuotientGroup.induction_on γ₀ (fun M₀ hγ₀Γ hγ₀_ne ↦ ?_) hγ₀Γ hγ₀_ne
    have hM₀_ns : M₀ ≠ 1 ∧ M₀ ≠ -1 := by
      have hnc : M₀ ∉ Subgroup.center SL(2, ℝ) := fun hc ↦
        hγ₀_ne ((QuotientGroup.eq_one_iff M₀).mpr hc)
      rwa [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one, not_or] at hnc
    have htr_ge : 4 ≤ (M₀ 0 0 + M₀ 1 1) ^ 2 := by
      by_contra hlt; push Not at hlt
      obtain ⟨z, hz⟩ := exists_fixedPoint_sl2R_of_trace_sq_lt_four hlt
      exact hfree (↑M₀) hγ₀Γ hγ₀_ne z (by simpa [UpperHalfPlane.pslMk_smul] using hz)
    have hconj_comm : ∀ (K M : SL(2, ℝ)), (↑M : PSL(2, ℝ)) ∈ Γ →
        ((K⁻¹ * M * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
          ((K⁻¹ * M₀ * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        ((K⁻¹ * M₀ * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
          ((K⁻¹ * M * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := fun K M hM ↦ by
      refine sl2_comm_of_psl_comm ?_
      have h0 := hcomm (↑M) hM (↑M₀) hγ₀Γ
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_assoc, mul_inv_cancel_left]
      rw [← mul_assoc (↑M : PSL(2, ℝ)), h0, mul_assoc]
    have hbdd_of_inv : ∀ (K : SL(2, ℝ)) (g : ℍ → ℝ), Continuous g →
        (∀ M : SL(2, ℝ), (↑M : PSL(2, ℝ)) ∈ Γ → ∀ z : ℍ, g ((K⁻¹ * M * K) • z) = g z) →
        Bornology.IsBounded (Set.range g) := fun K g hg hginv ↦
      isBounded_range_of_isQuotientMap_compact
        (hp.comp (Homeomorph.smul (Matrix.SpecialLinearGroup.toGL K)).isQuotientMap) hg
        fun z w hzw ↦ by
          obtain ⟨γ, hγ, hγz⟩ := (hfib (K • z) (K • w)).mp hzw
          refine QuotientGroup.induction_on γ (fun M hM hMz ↦ ?_) hγ hγz
          have hw : (K⁻¹ * M * K) • z = w := by
            rw [mul_smul, mul_smul, show M • (K • z) = K • w from hMz, inv_smul_smul]
          rw [← hw]; exact (hginv M hM z).symm
    rcases eq_or_lt_of_le htr_ge with htr_eq | htr_gt
    · obtain ⟨K, ε, t, -, ht, hK⟩ := exists_conj_upperTriangular_of_parabolic htr_eq.symm hM₀_ns
      have hbdd := hbdd_of_inv K (fun z : ℍ ↦ z.im)
        (Complex.continuous_im.comp UpperHalfPlane.continuous_coe) fun M hM z ↦ by
        set N : SL(2, ℝ) := K⁻¹ * M * K
        have hmat : (N : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.of ![![ε, t], ![0, ε]] =
            Matrix.of ![![ε, t], ![0, ε]] * N := by simpa [N, hK] using hconj_comm K M hM
        have hN10 : N 1 0 = 0 := by
          have h00 := congrFun (congrFun hmat 0) 0
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] at h00
          exact (mul_eq_zero.mp (by linarith : t * N 1 0 = 0)).resolve_left ht
        have hN00 : N 0 0 = N 1 1 := by
          have h01 := congrFun (congrFun hmat 0) 1
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] at h01
          linarith [(mul_eq_zero.mp (by linarith : t * (N 0 0 - N 1 1) = 0)).resolve_left ht]
        have hN11_sq : (N 1 1) ^ 2 = 1 := by
          have hdetN : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1 := by
            have h := N.prop; rw [Matrix.det_fin_two] at h; exact h
          rw [hN10, hN00] at hdetN; nlinarith
        rw [← Matrix.SpecialLinearGroup.toGL_smul, UpperHalfPlane.im_smul_eq_div_normSq]
        have hden : Complex.normSq
            (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL N) z) = 1 := by
          change Complex.normSq ((N 1 0 : ℂ) * (z : ℂ) + (N 1 1 : ℂ)) = 1
          rw [hN10, Complex.ofReal_zero, zero_mul, zero_add, Complex.normSq_ofReal]; linarith
        simp [hden]
      obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ)
      have hpos : 0 < max R 0 + 1 := by positivity
      let z0 : ℍ := ⟨((max R 0 + 1 : ℝ) : ℂ) * Complex.I, by simp [hpos]⟩
      have hmem : z0.im ∈ Metric.closedBall (0 : ℝ) R := hR ⟨z0, rfl⟩
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, z0, UpperHalfPlane.im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero, abs_of_pos hpos] at hmem
      linarith [le_max_left R 0]
    · obtain ⟨K, l₁, l₂, hne, hK⟩ := exists_conj_diagonal_of_hyperbolic htr_gt
      have hbdd := hbdd_of_inv K (fun z : ℍ ↦ z.re / z.im)
        ((Complex.continuous_re.comp UpperHalfPlane.continuous_coe).div
          (Complex.continuous_im.comp UpperHalfPlane.continuous_coe) (fun z ↦ z.im_pos.ne'))
        fun M hM z ↦ by
        set N : SL(2, ℝ) := K⁻¹ * M * K
        have hmat : (N : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.of ![![l₁, 0], ![0, l₂]] =
            Matrix.of ![![l₁, 0], ![0, l₂]] * N := by simpa [N, hK] using hconj_comm K M hM
        have hN01 : N 0 1 = 0 := by
          have h01 := congrFun (congrFun hmat 0) 1
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] at h01
          exact (mul_eq_zero.mp (by linarith : (l₁ - l₂) * N 0 1 = 0)).resolve_left
            (sub_ne_zero.mpr hne)
        have hN10 : N 1 0 = 0 := by
          have h10 := congrFun (congrFun hmat 1) 0
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] at h10
          exact (mul_eq_zero.mp (by linarith : (l₁ - l₂) * N 1 0 = 0)).resolve_left
            (sub_ne_zero.mpr hne)
        have hprod : N 0 0 * N 1 1 = 1 := by
          have hdetN : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1 := by
            have h := N.prop; rw [Matrix.det_fin_two] at h; exact h
          rw [hN01, hN10] at hdetN; linarith
        have hN11_ne : N 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hprod
        have hratio_pos : 0 < N 0 0 / N 1 1 := by
          rw [show N 0 0 / N 1 1 = 1 / (N 1 1) ^ 2 by field_simp [hN11_ne]; linarith]; positivity
        have hcoe : ((N • z : ℍ) : ℂ) = ((N 0 0 / N 1 1 : ℝ) : ℂ) * (z : ℂ) := by
          rw [UpperHalfPlane.coe_specialLinearGroup_apply]
          change ((N 0 0 : ℂ) * (z : ℂ) + (N 0 1 : ℂ)) / ((N 1 0 : ℂ) * (z : ℂ) + (N 1 1 : ℂ)) = _
          rw [hN01, hN10, Complex.ofReal_zero, add_zero, zero_mul, zero_add, Complex.ofReal_div]
          ring
        have hre : (N • z : ℍ).re = (N 0 0 / N 1 1) * z.re := by
          rw [UpperHalfPlane.re, hcoe]; simp
        have him : (N • z : ℍ).im = (N 0 0 / N 1 1) * z.im := by
          rw [UpperHalfPlane.im, hcoe]; simp
        rw [hre, him, mul_div_mul_left _ _ hratio_pos.ne']
      obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ)
      have hpos : 0 < max R 0 + 1 := by positivity
      let z0 : ℍ := ⟨((max R 0 + 1 : ℝ) : ℂ) + Complex.I, by simp⟩
      have hmem : z0.re / z0.im ∈ Metric.closedBall (0 : ℝ) R := hR ⟨z0, rfl⟩
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, z0, UpperHalfPlane.re,
        UpperHalfPlane.im, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
        Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, div_one,
        abs_of_pos hpos] at hmem
      linarith [le_max_left R 0]

end UpperHalfPlaneAutomorphisms

section ModelCasesAndSharpness

/-- Every Möbius transformation $g \in \mathrm{GL}_2(\mathbb{C})$ has a fixed point on
`OnePoint ℂ`. -/
theorem exists_fixedPoint_gl2C_onePoint (g : GL (Fin 2) ℂ) : ∃ p : OnePoint ℂ, g • p = p := by
  classical
  set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
  by_cases hc : c = 0
  · refine ⟨(∞ : OnePoint ℂ), ?_⟩
    rw [OnePoint.smul_infty_eq_ite]
    simp [c, hc]
  · obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq ((d - a) ^ 2 + 4 * c * b) Nat.zero_lt_two
    let z : ℂ := ((a - d) + δ) / (2 * c)
    have h2c : (2 : ℂ) * c ≠ 0 := mul_ne_zero two_ne_zero hc
    have hquad : c * z ^ 2 + (d - a) * z - b = 0 := by
      dsimp only [z]
      field_simp [h2c]
      linear_combination hδ
    have hden : c * z + d ≠ 0 := by
      intro hczd
      have hdet : a * d - b * c ≠ 0 := by
        simpa [Matrix.det_fin_two, a, b, c, d] using g.det_ne_zero
      have hab : a * z + b = 0 := by linear_combination z * hczd - hquad
      exact hdet (by linear_combination a * hczd - c * hab)
    refine ⟨(z : OnePoint ℂ), ?_⟩
    rw [OnePoint.smul_some_eq_ite]
    change (if c * z + d = 0 then (∞ : OnePoint ℂ)
      else (((a * z + b) / (c * z + d) : ℂ) : OnePoint ℂ)) = (z : OnePoint ℂ)
    simp only [hden, ↓reduceIte]
    congr 1
    rw [div_eq_iff hden]
    linear_combination -hquad

private noncomputable def deckBiholomorph {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [LocallyPathConnectedSpace S] [TauCeti.SemilocallySimplyConnectedSpace S]
    (x₀ : S) (γ : FundamentalGroup S x₀) :
    TauCeti.UniversalCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ TauCeti.UniversalCover x₀ where
  toEquiv := MulAction.toPerm γ
  contMDiff_toFun := (TauCeti.UniversalCover.contMDiff_iff (x₀ := x₀)).mpr
    ⟨continuous_const_smul γ, by
      have hcomp : TauCeti.UniversalCover.proj ∘ ⇑(MulAction.toPerm γ) =
          TauCeti.UniversalCover.proj := funext (TauCeti.UniversalCover.proj_smul γ)
      rw [hcomp]
      exact TauCeti.UniversalCover.contMDiff_proj x₀⟩
  contMDiff_invFun := (TauCeti.UniversalCover.contMDiff_iff (x₀ := x₀)).mpr
    ⟨continuous_const_smul γ⁻¹, by
      have hcomp : TauCeti.UniversalCover.proj ∘ ⇑(MulAction.toPerm γ).symm =
          TauCeti.UniversalCover.proj := funext (TauCeti.UniversalCover.proj_smul γ⁻¹)
      rw [hcomp]
      exact TauCeti.UniversalCover.contMDiff_proj x₀⟩

private theorem nonempty_biholomorph_riemannSphere_of_universalCover {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S]
    [LocallyPathConnectedSpace S] [PathConnectedSpace S]
    [TauCeti.SemilocallySimplyConnectedSpace S]
    (x₀ : S) (e : TauCeti.UniversalCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) :
    Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) := by
  have hinj : Function.Injective (TauCeti.UniversalCover.proj (x₀ := x₀)) := by
    intro u₁ u₂ hproj
    obtain ⟨γ, hγ⟩ := TauCeti.UniversalCover.proj_eq_iff_mem_orbit.mp hproj.symm
    let ψ : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
      (e.symm.trans (deckBiholomorph x₀ γ)).trans e
    obtain ⟨g, hg⟩ := ψ.exists_coe_eq_smul (by simp : (ω : WithTop ℕ∞) ≠ 0)
    obtain ⟨p, hp⟩ := exists_fixedPoint_gl2C_onePoint g
    have hfix : γ • (e.symm p) = e.symm p := by
      have hψp : ψ p = p := by rw [congrFun hg p, hp]
      have := congrArg e.symm hψp
      change e.symm (e (γ • e.symm p)) = e.symm p at this
      simpa using this
    have hγ1 : γ = 1 :=
      IsCancelSMul.right_cancel γ 1 (e.symm p) (hfix.trans (one_smul _ _).symm)
    dsimp only at hγ
    rw [← hγ, hγ1, one_smul]
  have hbij : Function.Bijective (TauCeti.UniversalCover.proj (x₀ := x₀)) :=
    ⟨hinj, TauCeti.UniversalCover.proj_surjective⟩
  let hproj_diff : TauCeti.UniversalCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S :=
    (TauCeti.UniversalCover.isLocalDiffeomorph_proj x₀).diffeomorphOfBijective hbij
  exact ⟨hproj_diff.symm.trans e⟩

private theorem exists_biholomorph_markedComplexTorus_of_universalCover {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S]
    [CompactSpace S] [LocallyPathConnectedSpace S] [PathConnectedSpace S]
    [TauCeti.SemilocallySimplyConnectedSpace S]
    (x₀ : S) (e : TauCeti.UniversalCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) :
    ∃ τ : ℍ, Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ MarkedComplexTorus τ) := by
  let p : ℂ → S := TauCeti.UniversalCover.proj ∘ e.symm
  have hp_cov : IsCoveringMap p :=
    (TauCeti.UniversalCover.isCoveringMap x₀).comp_homeomorph e.symm.toHomeomorph
  have hp_surj : Function.Surjective p :=
    TauCeti.UniversalCover.proj_surjective.comp e.symm.surjective
  have hp_loc : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p := fun z ↦
    (e.symm.isLocalDiffeomorph z).comp (K := 𝓘(ℂ)) (P := S)
      (TauCeti.UniversalCover.isLocalDiffeomorph_proj x₀ (e.symm z))
  have hp_quot : IsQuotientMap p := hp_cov.isQuotientMap hp_surj
  have htrans : ∀ γ : FundamentalGroup S x₀,
      ∃ b : ℂ, ∀ z : ℂ, e (γ • e.symm z) = z + b := by
    intro γ
    let ψ : ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ := (e.symm.trans (deckBiholomorph x₀ γ)).trans e
    have hψ_diff : Differentiable ℂ ψ :=
      (contMDiff_iff_contDiff.mp ψ.contMDiff).differentiable (by simp)
    obtain ⟨a, b, -, hab⟩ := hψ_diff.exists_eq_mul_add_of_injective ψ.injective
    have ha1 : a = 1 := by
      by_contra hne
      have h1a : (1 : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      let z₀ : ℂ := b / (1 - a)
      have hfix : ψ z₀ = z₀ := by rw [hab z₀]; dsimp only [z₀]; field_simp [h1a]; ring
      have hγ_fix : γ • e.symm z₀ = e.symm z₀ := by
        have := congrArg e.symm hfix
        change e.symm (e (γ • e.symm z₀)) = e.symm z₀ at this
        simpa using this
      have hγ1 : γ = 1 :=
        IsCancelSMul.right_cancel γ 1 (e.symm z₀) (hγ_fix.trans (one_smul _ _).symm)
      have hψ_id : ∀ z : ℂ, ψ z = z := fun z ↦ by
        change e (γ • e.symm z) = z; rw [hγ1, one_smul, e.apply_symm_apply]
      have hb0 : b = 0 := by have := (hψ_id 0).symm.trans (hab 0); simpa using this.symm
      have ha_eq : a = 1 := by have := (hψ_id 1).symm.trans (hab 1); simpa [hb0] using this.symm
      exact hne ha_eq
    refine ⟨b, fun z ↦ ?_⟩
    have := hab z
    change e (γ • e.symm z) = a * z + b at this
    simpa [ha1] using this
  let L_add : AddSubgroup ℂ :=
    { carrier := {b : ℂ | ∃ γ : FundamentalGroup S x₀, ∀ z : ℂ, e (γ • e.symm z) = z + b}
      zero_mem' := ⟨1, fun z ↦ by simp⟩
      add_mem' := by
        rintro b₁ b₂ ⟨γ₁, hγ₁⟩ ⟨γ₂, hγ₂⟩
        refine ⟨γ₂ * γ₁, fun z ↦ ?_⟩
        rw [mul_smul, ← e.symm_apply_apply (γ₁ • e.symm z), hγ₁, hγ₂, add_assoc]
      neg_mem' := by
        rintro b ⟨γ, hγ⟩
        refine ⟨γ⁻¹, fun z ↦ ?_⟩
        have h1 := hγ (z + -b)
        rw [neg_add_cancel_right] at h1
        have h2 := congrArg (fun u ↦ e (γ⁻¹ • e.symm u)) h1
        simpa [inv_smul_smul] using h2.symm }
  let L : Submodule ℤ ℂ := L_add.toIntSubmodule
  have hp_eq_iff : ∀ z w : ℂ, p z = p w ↔ z - w ∈ L := by
    intro z w
    change TauCeti.UniversalCover.proj (e.symm z) = TauCeti.UniversalCover.proj (e.symm w) ↔
      z - w ∈ L_add
    rw [TauCeti.UniversalCover.proj_eq_iff_mem_orbit]
    constructor
    · rintro ⟨γ, hγ⟩
      obtain ⟨b, hb⟩ := htrans γ
      have hzw : z = w + b := by
        have := congrArg e hγ
        change e (γ • e.symm w) = e (e.symm z) at this
        rw [hb w, e.apply_symm_apply] at this
        exact this.symm
      rw [show z - w = b by linear_combination hzw]
      exact ⟨γ, hb⟩
    · rintro ⟨γ, hγ⟩
      refine ⟨γ, e.injective ?_⟩
      change e (γ • e.symm w) = e (e.symm z)
      rw [hγ w, e.apply_symm_apply]
      ring
  have : DiscreteTopology L := by
    have hfib_eq : (L : Set ℂ) = p ⁻¹' {p 0} := by
      ext z
      simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff]
      simpa using (hp_eq_iff z 0).symm
    have : DiscreteTopology (p ⁻¹' {p 0}) := (hp_cov (p 0)).discreteTopology_fiber
    rw [discreteTopology_iff_forall_isOpen]
    intro s
    let e_sub : L ≃ₜ p ⁻¹' {p 0} := Homeomorph.setCongr hfib_eq
    rw [← e_sub.isOpen_image]
    exact isOpen_discrete _
  have : IsZLattice ℝ L := by
    refine ⟨?_⟩
    by_contra hne
    let W : Submodule ℝ ℂ := Submodule.span ℝ (L : Set ℂ)
    have hW_orth : Wᗮ ≠ ⊥ := fun hbot ↦ hne <| by
      change W = ⊤
      rw [← Submodule.orthogonal_orthogonal W, hbot, Submodule.bot_orthogonal_eq_top]
    obtain ⟨u, huW, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth
    let φ : ℂ → ℝ := fun z ↦ @inner ℝ ℂ _ u z
    have hbdd : Bornology.IsBounded (Set.range φ) :=
      isBounded_range_of_isQuotientMap_compact hp_quot (continuous_const.inner continuous_id)
        fun z w hzw ↦ by
          have h0 : @inner ℝ ℂ _ u (z - w) = 0 := by
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal W u).mp huW (z - w)
              (Submodule.subset_span ((hp_eq_iff z w).mp hzw))
          linarith [show φ z - φ w = 0 by simpa [φ, inner_sub_right] using h0]
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ)
    have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    let t : ℝ := (max R 0 + 1) / (‖u‖ ^ 2)
    have hmem : φ (t • u) ∈ Metric.closedBall (0 : ℝ) R := hR ⟨t • u, rfl⟩
    have hval : φ (t • u) = max R 0 + 1 := by
      simp only [φ, inner_smul_right, real_inner_self_eq_norm_sq, t]
      exact div_mul_cancel₀ _ hu_pos.ne'
    rw [hval, Metric.mem_closedBall, Real.dist_eq, sub_zero,
      abs_of_pos (by positivity : 0 < max R 0 + 1)] at hmem
    linarith [le_max_left R 0]
  obtain ⟨ι, hfin, hdec, b, hb_span⟩ := ZLattice.exists_basis_span_eq ℝ L
  have hcard : Fintype.card ι = 2 := by
    rw [← Module.finrank_eq_card_basis b, Complex.finrank_real_complex]
  let eι : ι ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let b2 : Module.Basis (Fin 2) ℝ ℂ := b.reindex eι
  let P : PeriodPair :=
    { ω₁ := b2 0
      ω₂ := b2 1
      indep := by
        convert b2.linearIndependent using 1
        ext i; fin_cases i <;> rfl }
  have hPL : P.lattice = L := by
    have hpair : ({P.ω₁, P.ω₂} : Set ℂ) = Set.range b2 := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two, P]
      exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
    have hrange : Set.range b2 = Set.range b := by
      ext z
      simp only [b2, Module.Basis.coe_reindex, Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨eι.symm i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨eι j, by simpa using hj⟩⟩
    rw [PeriodPair.lattice, hpair, hrange, hb_span]
  obtain ⟨c, τ, hct⟩ := P.exists_lattice_eq_smul_periodPair
  have hL_eq : L = (c • τ.periodPair).lattice := hPL.symm.trans hct
  let q_fun : AddAction.orbitRel.Quotient L ℂ → S :=
    Quotient.lift p fun z w hrel ↦ by
      obtain ⟨⟨l, hl⟩, hlw⟩ := hrel
      have hlw' : l + w = z := hlw
      have hzw : z - w = l := by linear_combination -hlw'
      exact (hp_eq_iff z w).mpr (hzw.symm ▸ hl)
  have hq_bij : Function.Bijective q_fun := by
    refine ⟨fun x y hxy ↦ ?_, fun s ↦ ?_⟩
    · refine Quotient.inductionOn₂ x y (fun z w hzw ↦ ?_) hxy
      rw [L.orbitRelQuotient_mk_eq_mk_iff]
      exact (hp_eq_iff z w).mp hzw
    · obtain ⟨z, rfl⟩ := hp_surj s
      exact ⟨Quotient.mk _ z, rfl⟩
  let q_equiv : AddAction.orbitRel.Quotient L ℂ ≃ S := Equiv.ofBijective q_fun hq_bij
  have hq_contMDiff : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω q_equiv := by
    rw [← (TauCeti.isLocalDiffeomorph_addQuotientMk (G := L) (M := ℂ) (I := 𝓘(ℂ))
      (n := ω)).contMDiff_comp_iff Quotient.mk_surjective le_rfl]
    exact hp_loc.contMDiff
  have hq_symm_contMDiff : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω q_equiv.symm := by
    rw [← hp_loc.contMDiff_comp_iff hp_surj le_rfl]
    have hcomp : (⇑q_equiv.symm) ∘ p = Quotient.mk (AddAction.orbitRel L ℂ) :=
      funext fun z ↦ q_equiv.symm_apply_apply (Quotient.mk _ z)
    rw [hcomp]
    exact (TauCeti.isLocalDiffeomorph_addQuotientMk (G := L) (M := ℂ) (I := 𝓘(ℂ))
      (n := ω)).contMDiff
  let e_quot : AddAction.orbitRel.Quotient L ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S :=
    { toEquiv := q_equiv
      contMDiff_toFun := hq_contMDiff
      contMDiff_invFun := hq_symm_contMDiff }
  let mulCinv : ℂ ≃ₗ[ℤ] ℂ :=
    { toFun := fun z ↦ ((c⁻¹ : ℂˣ) : ℂ) * z
      invFun := fun z ↦ (c : ℂ) * z
      left_inv := fun z ↦ by simp
      right_inv := fun z ↦ by simp
      map_add' := fun z w ↦ mul_add _ _ _
      map_smul' := fun n z ↦ by simp only [zsmul_eq_mul, RingHom.id_apply]; ring }
  have hmap : L.map (mulCinv : ℂ →ₗ[ℤ] ℂ) = periodLattice τ := by
    ext z
    rw [Submodule.mem_map, periodLattice_def]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hL_eq] at hw
      have hcw : ((c : ℂ) * (((c⁻¹ : ℂˣ) : ℂ) * w)) = w := by simp
      rw [← PeriodPair.mul_mem_lattice_smul_iff (c := c) (L := τ.periodPair)]
      simpa [mulCinv, hcw] using hw
    · intro hz
      refine ⟨(c : ℂ) * z, ?_, by simp [mulCinv]⟩
      rw [hL_eq]
      exact (PeriodPair.mul_mem_lattice_smul_iff (c := c) (L := τ.periodPair)).mpr hz
  let e_scale : AddAction.orbitRel.Quotient L ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ MarkedComplexTorus τ :=
    L.orbitRelQuotientDiffeomorph (periodLattice τ) mulCinv hmap
      (contDiff_const.mul contDiff_id) (contDiff_const.mul contDiff_id)
  exact ⟨τ, ⟨e_quot.symm.trans e_scale⟩⟩

private theorem not_hasTransitiveBiholomorphAut_of_universalCover_upperHalfPlane {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S]
    [CompactSpace S] [LocallyPathConnectedSpace S] [PathConnectedSpace S]
    [TauCeti.SemilocallySimplyConnectedSpace S]
    (x₀ : S) (e : TauCeti.UniversalCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ)
    (htr : HasTransitiveBiholomorphAut S) : False := by
  let p : ℍ → S := TauCeti.UniversalCover.proj ∘ e.symm
  have hp_cov : IsCoveringMap p :=
    (TauCeti.UniversalCover.isCoveringMap x₀).comp_homeomorph e.symm.toHomeomorph
  have hp_surj : Function.Surjective p :=
    TauCeti.UniversalCover.proj_surjective.comp e.symm.surjective
  have hp_loc : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p := fun z ↦
    (e.symm.isLocalDiffeomorph z).comp (K := 𝓘(ℂ)) (P := S)
      (TauCeti.UniversalCover.isLocalDiffeomorph_proj x₀ (e.symm z))
  have hp_quot : IsQuotientMap p := hp_cov.isQuotientMap hp_surj
  have : SimplyConnectedSpace ℍ :=
    e.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mp
      (TauCeti.UniversalCover.simplyConnectedSpace x₀)
  have : LocallyPathConnectedSpace ℍ :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ) ℍ
  let Γ : Subgroup PSL(2, ℝ) :=
    { carrier := {g : PSL(2, ℝ) | ∀ z : ℍ, p (g • z) = p z}
      one_mem' := fun z ↦ by simp
      mul_mem' := fun {g₁ g₂} h₁ h₂ z ↦ by rw [mul_smul, h₁, h₂]
      inv_mem' := fun {g} hg z ↦ by
        have := hg (g⁻¹ • z)
        rw [smul_inv_smul] at this
        exact this.symm }
  have hfib : ∀ z w : ℍ, p z = p w ↔ ∃ γ ∈ Γ, γ • z = w := by
    intro z w
    constructor
    · intro hzw
      obtain ⟨δ, hδ⟩ := TauCeti.UniversalCover.proj_eq_iff_mem_orbit.mp hzw.symm
      dsimp only at hδ
      let ψ : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ := (e.symm.trans (deckBiholomorph x₀ δ)).trans e
      obtain ⟨γ, hγ, -⟩ := exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane ψ
      refine ⟨γ, fun u ↦ ?_, ?_⟩
      · rw [← hγ u]
        change TauCeti.UniversalCover.proj (e.symm (e (δ • e.symm u))) =
          TauCeti.UniversalCover.proj (e.symm u)
        rw [e.symm_apply_apply, TauCeti.UniversalCover.proj_smul]
      · rw [← hγ z]
        change e (δ • e.symm z) = w
        rw [hδ, e.apply_symm_apply]
    · rintro ⟨γ, hγ, rfl⟩
      exact (hγ z).symm
  have hfree : ∀ γ ∈ Γ, γ ≠ 1 → ∀ z : ℍ, γ • z ≠ z := by
    intro γ hγ hne z hfix
    have hcont : Continuous (fun u : ℍ ↦ γ • u) :=
      QuotientGroup.induction_on γ fun M ↦ continuous_const_smul (Matrix.SpecialLinearGroup.toGL M)
    have heq : (fun u : ℍ ↦ γ • u) = id :=
      hp_cov.eq_of_comp_eq hcont continuous_id (funext hγ) z hfix
    exact hne (eq_of_smul_eq_smul (α := ℍ) fun u ↦ (congrFun heq u).trans (one_smul _ u).symm)
  have hnot_abel : ¬ ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ * γ₂ = γ₂ * γ₁ := fun hcomm ↦
    not_compactSpace_of_abelian_free_psl2R_quotient hp_quot Γ hfib hfree hcomm
  push Not at hnot_abel
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hnc⟩ := hnot_abel
  have hΓ_count : Countable Γ := by
    have : DiscreteTopology (p ⁻¹' {p UpperHalfPlane.I}) :=
      (hp_cov (p UpperHalfPlane.I)).discreteTopology_fiber
    have : Countable (p ⁻¹' {p UpperHalfPlane.I}) :=
      countable_of_pairwiseDisjoint_nonempty_isOpen
        (U := fun x : p ⁻¹' {p UpperHalfPlane.I} ↦ ({x} : Set (p ⁻¹' {p UpperHalfPlane.I})))
        (fun _ ↦ isOpen_discrete _) (fun x ↦ ⟨x, rfl⟩)
        (fun _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    refine Function.Injective.countable
      (f := fun γ : Γ ↦ (⟨γ.1 • UpperHalfPlane.I, γ.2 UpperHalfPlane.I⟩ :
        p ⁻¹' {p UpperHalfPlane.I}))
      fun g₁ g₂ heq ↦ ?_
    have hact : (g₂.1⁻¹ * g₁.1) • UpperHalfPlane.I = UpperHalfPlane.I := by
      rw [mul_smul, show g₁.1 • UpperHalfPlane.I = g₂.1 • UpperHalfPlane.I from
        congrArg Subtype.val heq, inv_smul_smul]
    by_contra hne
    have hmul_ne : g₂.1⁻¹ * g₁.1 ≠ 1 := fun h0 ↦ hne (Subtype.ext (inv_mul_eq_one.mp h0).symm)
    exact hfree _ (Γ.mul_mem (Γ.inv_mem g₂.2) g₁.2) hmul_ne UpperHalfPlane.I hact
  have hlift : ∀ w : ℍ, ∃ h : PSL(2, ℝ), h • UpperHalfPlane.I = w ∧
      ∀ γ ∈ Γ, h * γ * h⁻¹ ∈ Γ := by
    intro w
    obtain ⟨Φ, hΦ⟩ := htr (p UpperHalfPlane.I) (p w)
    obtain ⟨F, ⟨hF0, hFp⟩, -⟩ := hp_cov.existsUnique_continuousMap_lifts
      ⟨Φ ∘ p, Φ.continuous.comp hp_cov.continuous⟩ UpperHalfPlane.I w hΦ.symm
    obtain ⟨G, ⟨hG0, hGp⟩, -⟩ := hp_cov.existsUnique_continuousMap_lifts
      ⟨Φ.symm ∘ p, Φ.symm.continuous.comp hp_cov.continuous⟩ w UpperHalfPlane.I
      (by simp [← hΦ])
    have hGF : (G ∘ F : ℍ → ℍ) = id := by
      refine hp_cov.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id ?_
        UpperHalfPlane.I (by simp [hF0, hG0])
      ext z
      have h1 := congrFun hGp (F z)
      have h2 := congrFun hFp z
      simp only [Function.comp_apply, ContinuousMap.coe_mk] at h1 h2 ⊢
      rw [h1, h2, Φ.symm_apply_apply]; rfl
    have hFG : (F ∘ G : ℍ → ℍ) = id := by
      refine hp_cov.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id ?_
        w (by simp [hG0, hF0])
      ext z
      have h1 := congrFun hFp (G z)
      have h2 := congrFun hGp z
      simp only [Function.comp_apply, ContinuousMap.coe_mk] at h1 h2 ⊢
      rw [h1, h2, Φ.apply_symm_apply]; rfl
    let ψ : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ :=
      { toEquiv :=
          { toFun := F
            invFun := G
            left_inv := fun z ↦ congrFun hGF z
            right_inv := fun z ↦ congrFun hFG z }
        contMDiff_toFun := ContMDiff.of_comp_isLocalDiffeomorph hp_loc F.continuous (by
          change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (p ∘ F)
          rw [hFp]; exact Φ.contMDiff.comp hp_loc.contMDiff)
        contMDiff_invFun := ContMDiff.of_comp_isLocalDiffeomorph hp_loc G.continuous (by
          change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (p ∘ G)
          rw [hGp]; exact Φ.symm.contMDiff.comp hp_loc.contMDiff) }
    obtain ⟨h, hh, -⟩ := exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane ψ
    refine ⟨h, (hh UpperHalfPlane.I).symm.trans hF0, fun γ hγ z ↦ ?_⟩
    have hp_h : ∀ u : ℍ, p (h • u) = Φ (p u) := fun u ↦ by
      rw [← hh u]; exact congrFun hFp u
    rw [mul_smul, mul_smul, hp_h, hγ, ← hp_h, smul_inv_smul]
  choose hw hw_act hw_norm using hlift
  let F_conj : ℍ → Γ × Γ := fun w ↦
    (⟨hw w * γ₁ * (hw w)⁻¹, hw_norm w γ₁ hγ₁⟩, ⟨hw w * γ₂ * (hw w)⁻¹, hw_norm w γ₂ hγ₂⟩)
  have hnot_inj : ¬ Function.Injective F_conj := by
    intro hinj
    have : Countable ℍ := hinj.countable
    have : Countable ℝ :=
      Function.Injective.countable (f := fun t : ℝ ↦ (⟨(t : ℂ) + Complex.I, by simp⟩ : ℍ))
        fun t₁ t₂ ht ↦ by simpa [UpperHalfPlane.re] using congrArg (fun z : ℍ ↦ z.re) ht
    exact Cardinal.not_countable_real (Set.to_countable Set.univ)
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨w₁, w₂, hF_eq, hw_ne⟩ := hnot_inj
  let h : PSL(2, ℝ) := (hw w₂)⁻¹ * hw w₁
  have hh_ne : h ≠ 1 := fun hh1 ↦
    hw_ne (by rw [← hw_act w₁, ← hw_act w₂, (inv_mul_eq_one.mp hh1).symm])
  have hcomm1 : γ₁ * h = h * γ₁ := by
    have h1 : hw w₁ * γ₁ * (hw w₁)⁻¹ = hw w₂ * γ₁ * (hw w₂)⁻¹ :=
      congrArg (fun x : Γ × Γ ↦ x.1.1) hF_eq
    simpa [h, mul_assoc] using
      (congrArg (fun x : PSL(2, ℝ) ↦ (hw w₂)⁻¹ * x * hw w₁) h1).symm
  have hcomm2 : γ₂ * h = h * γ₂ := by
    have h1 : hw w₁ * γ₂ * (hw w₁)⁻¹ = hw w₂ * γ₂ * (hw w₂)⁻¹ :=
      congrArg (fun x : Γ × Γ ↦ x.2.1) hF_eq
    simpa [h, mul_assoc] using
      (congrArg (fun x : PSL(2, ℝ) ↦ (hw w₂)⁻¹ * x * hw w₁) h1).symm
  exact hnc (psl2R_comm_of_comm_ne_one hh_ne hcomm1 hcomm2)

/-! ### Under standard Lean axioms, hypothesis-sharpness counterexamples -/

/-- Sharpness (under standard Lean axioms) counterexample (dropping `CompactSpace`): $\mathbb{C}$
  has
a transitive
biholomorphic automorphism group (`Complex.hasTransitiveBiholomorphAut_complex`), yet is
biholomorphic to neither `OnePoint ℂ` nor any `MarkedComplexTorus τ`. -/
theorem not_biholomorph_riemannSphere_or_markedComplexTorus_complex :
    ¬ (Nonempty (ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
       ∃ τ : ℍ, Nonempty (ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ MarkedComplexTorus τ)) := by
  rintro (h | ⟨τ, h⟩)
  · obtain ⟨e⟩ := h; exact not_compactSpace_complex e.symm.toHomeomorph.compactSpace
  · obtain ⟨e⟩ := h; exact not_compactSpace_complex e.symm.toHomeomorph.compactSpace

/-- Sharpness (under standard Lean axioms) counterexample (dropping `CompactSpace`): $\mathbb{H}$
  has
a transitive
biholomorphic automorphism group (`Complex.hasTransitiveBiholomorphAut_upperHalfPlane`), yet is
biholomorphic to neither `OnePoint ℂ` nor any `MarkedComplexTorus τ`. -/
theorem not_biholomorph_riemannSphere_or_markedComplexTorus_upperHalfPlane :
    ¬ (Nonempty (ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
       ∃ τ : ℍ, Nonempty (ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ MarkedComplexTorus τ)) := by
  rintro (h | ⟨τ, h⟩)
  · obtain ⟨e⟩ := h; exact not_compactSpace_upperHalfPlane e.symm.toHomeomorph.compactSpace
  · obtain ⟨e⟩ := h; exact not_compactSpace_upperHalfPlane e.symm.toHomeomorph.compactSpace

/-- The disjoint union of two Riemann spheres $\widehat{\mathbb{C}} \oplus \widehat{\mathbb{C}}$
has a transitive biholomorphic automorphism group. -/
theorem hasTransitiveBiholomorphAut_sum_riemannSphere :
    HasTransitiveBiholomorphAut (OnePoint ℂ ⊕ OnePoint ℂ) := by
  intro x y
  let sumAut : (OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) →
      (OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) →
      (OnePoint ℂ ⊕ OnePoint ℂ) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (OnePoint ℂ ⊕ OnePoint ℂ) := fun Φ Ψ ↦
    { toEquiv := Equiv.sumCongr Φ.toEquiv Ψ.toEquiv
      contMDiff_toFun := ContMDiff.sumElim (ContMDiff.inl.comp Φ.contMDiff)
        (ContMDiff.inr.comp Ψ.contMDiff)
      contMDiff_invFun := ContMDiff.sumElim (ContMDiff.inl.comp Φ.symm.contMDiff)
        (ContMDiff.inr.comp Ψ.symm.contMDiff) }
  let swap : (OnePoint ℂ ⊕ OnePoint ℂ) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (OnePoint ℂ ⊕ OnePoint ℂ) :=
    { toEquiv := Equiv.sumComm (OnePoint ℂ) (OnePoint ℂ)
      contMDiff_toFun := ContMDiff.swap
      contMDiff_invFun := ContMDiff.swap }
  rcases x with x | x <;> rcases y with y | y
  · obtain ⟨Φ, hΦ⟩ := hasTransitiveBiholomorphAut_riemannSphere x y
    exact ⟨sumAut Φ (Diffeomorph.refl _ _ _), by change Sum.inl (Φ x) = Sum.inl y; rw [hΦ]⟩
  · obtain ⟨Φ, hΦ⟩ := hasTransitiveBiholomorphAut_riemannSphere x y
    exact ⟨(sumAut Φ (Diffeomorph.refl _ _ _)).trans swap, by
      change Sum.inr (Φ x) = Sum.inr y; rw [hΦ]⟩
  · obtain ⟨Φ, hΦ⟩ := hasTransitiveBiholomorphAut_riemannSphere x y
    exact ⟨(sumAut (Diffeomorph.refl _ _ _) Φ).trans swap, by
      change Sum.inl (Φ x) = Sum.inl y; rw [hΦ]⟩
  · obtain ⟨Φ, hΦ⟩ := hasTransitiveBiholomorphAut_riemannSphere x y
    exact ⟨sumAut (Diffeomorph.refl _ _ _) Φ, by change Sum.inr (Φ x) = Sum.inr y; rw [hΦ]⟩

/-- Sharpness (under standard Lean axioms) counterexample (dropping `ConnectedSpace`): the compact
Hausdorff
second-countable Riemann surface `OnePoint ℂ ⊕ OnePoint ℂ` has a transitive biholomorphic
automorphism group (`Complex.hasTransitiveBiholomorphAut_sum_riemannSphere`), yet is biholomorphic
to neither `OnePoint ℂ` nor any `MarkedComplexTorus τ`. -/
theorem not_biholomorph_riemannSphere_or_markedComplexTorus_sum_riemannSphere :
    ¬ (Nonempty ((OnePoint ℂ ⊕ OnePoint ℂ) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
       ∃ τ : ℍ, Nonempty ((OnePoint ℂ ⊕ OnePoint ℂ) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ MarkedComplexTorus τ)) := by
  have hnot_conn : ¬ ConnectedSpace (OnePoint ℂ ⊕ OnePoint ℂ) := by
    intro hconn
    let inlRange : Set (OnePoint ℂ ⊕ OnePoint ℂ) := Set.range Sum.inl
    let inrRange : Set (OnePoint ℂ ⊕ OnePoint ℂ) := Set.range Sum.inr
    have hcompl : inlRangeᶜ = inrRange := by ext x; cases x <;> simp [inlRange, inrRange]
    have hclopen : IsClopen inlRange :=
      ⟨isOpen_compl_iff.mp (hcompl ▸ IsOpenEmbedding.inr.isOpen_range),
        IsOpenEmbedding.inl.isOpen_range⟩
    have hsub : (Set.univ : Set (OnePoint ℂ ⊕ OnePoint ℂ)) ⊆ inlRange :=
      isPreconnected_univ.subset_isClopen hclopen
        ⟨Sum.inl (∞ : OnePoint ℂ), trivial, ⟨(∞ : OnePoint ℂ), rfl⟩⟩
    obtain ⟨z, hz⟩ := hsub (Set.mem_univ (Sum.inr (∞ : OnePoint ℂ)))
    exact Sum.inl_ne_inr hz
  rintro (h | ⟨τ, h⟩)
  · obtain ⟨e⟩ := h
    have : ConnectedSpace (OnePoint ℂ) :=
      connectedSpace_iff_univ.mpr isSimplyConnectedSpace_riemannSphere.2.1.isConnected
    exact hnot_conn (e.symm.surjective.connectedSpace e.symm.continuous)
  · obtain ⟨e⟩ := h
    exact hnot_conn (e.symm.surjective.connectedSpace e.symm.continuous)

end ModelCasesAndSharpness

section TransitiveAutClassification

/-- **Farkas–Kra Transitive Conformal Automorphism Classification** (unpacked form): every compact
connected Hausdorff second-countable Riemann surface with transitive biholomorphic automorphism
group is biholomorphic either to `OnePoint ℂ` or to `MarkedComplexTorus τ` for some
$\tau \in \mathbb{H}$. -/
theorem nonempty_biholomorph_riemannSphere_or_markedComplexTorus_of_hasTransitiveBiholomorphAut
    (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [CompactSpace S] [ConnectedSpace S] [T2Space S] [SecondCountableTopology S]
    (htr : HasTransitiveBiholomorphAut S) :
    Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
    ∃ τ : ℍ, Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ MarkedComplexTorus τ) := by
  have : LocallyPathConnectedSpace S :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ) S
  have : PathConnectedSpace S := ModelWithCorners.pathConnectedSpace 𝓘(ℂ) S
  have : TauCeti.SemilocallySimplyConnectedSpace S :=
    ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℂ) S
  obtain ⟨x₀⟩ := ConnectedSpace.toNonempty (α := S)
  have : T2Space (TauCeti.UniversalCover x₀) :=
    (TauCeti.UniversalCover.isCoveringMap x₀).t2Space
  have : SecondCountableTopology (TauCeti.UniversalCover x₀) :=
    (TauCeti.UniversalCover.isCoveringMap x₀).secondCountableTopology
  have hsc : IsSimplyConnectedSpace (TauCeti.UniversalCover x₀) :=
    isSimplyConnectedSpace_of_simplyConnectedSpace (TauCeti.UniversalCover x₀)
  rcases poincareKoebe_uniformization (TauCeti.UniversalCover x₀) hsc with h1 | h2 | h3
  · obtain ⟨e⟩ := h1
    exact Or.inl (nonempty_biholomorph_riemannSphere_of_universalCover x₀ e)
  · obtain ⟨e⟩ := h2
    exact Or.inr (exists_biholomorph_markedComplexTorus_of_universalCover x₀ e)
  · obtain ⟨e⟩ := h3
    exact (not_hasTransitiveBiholomorphAut_of_universalCover_upperHalfPlane x₀ e htr).elim

/-- **Farkas–Kra Transitive Conformal Automorphism Classification** proved from Poincaré–Koebe
uniformization (`Complex.poincareKoebe_uniformization`). -/
theorem riemannSurfaceTransitiveAutClassification : RiemannSurfaceTransitiveAutClassification :=
  fun S _ _ _ _ _ _ _ htr ↦
    nonempty_biholomorph_riemannSphere_or_markedComplexTorus_of_hasTransitiveBiholomorphAut S htr

end TransitiveAutClassification

end Complex
