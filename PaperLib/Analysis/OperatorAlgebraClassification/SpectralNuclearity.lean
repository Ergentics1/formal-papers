module

public import PaperLib.Analysis.OperatorAlgebraClassification.CompactStabilization
public import PaperLib.Analysis.OperatorAlgebraClassification.KTheorySuspension
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.UnitInterval
public import TauCeti.Analysis.CStarAlgebra.Quotient

import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import PaperLib.Analysis.OperatorSpace.CStarAlgebra
import PaperLib.Analysis.OperatorSpace.CompletelyPositive

/-!
# Canonical Spectral Nuclearity and Permanence for Non-Unital $C^*$-Algebras

Develops canonical order-independent spectral nuclearity (`CStarAlgebra.IsSpectralNuclear`) for
non-unital $C^*$-algebras, complete contractivity of non-unital c.c.p. maps
(`CStarAlgebra.isContractive_mapCStarMatrix`), permanence of nuclearity under finite matrix
amplifications (`CStarAlgebra.instIsNuclearCStarAlgebraCStarMatrixOfNuclear`) and compact
stabilization (`CStarAlgebra.isSpectralNuclear_compactStabilization_iff`), nuclearity of
$C([0, 1], \mathbb{C})$ (`CStarAlgebra.instIsNuclearCStarAlgebraContinuousMapUnitInterval`),
separability permanence for matrices and compact stabilizations, the canonical stabilization
isomorphism $\mathrm{M}_n(A) \otimes \mathcal{K} \simeq_{\star a} A \otimes \mathcal{K}$
(`CStarAlgebra.compactStabilizationMatrixEquiv`), and non-nuclearity of cones over non-nuclear
$C^*$-algebras (`CStarAlgebra.not_isNuclearCStarAlgebra_cone_of_not_isNuclearCStarAlgebra`).
-/

@[expose] public section
noncomputable section

open TopologicalSpace
open scoped CStarAlgebra ComplexOrder ENNReal Matrix Topology

namespace CStarAlgebra

/-! ### Canonical Spectral Nuclearity and Permanence -/
section SpectralNuclearity

/-- Canonical nuclearity predicate on a non-unital $C^*$-algebra `A`, expressed via the unique
spectral order `CStarAlgebra.spectralOrder A`. -/
def IsSpectralNuclear (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  @IsNuclearCStarAlgebra A _ (CStarAlgebra.spectralOrder A) (CStarAlgebra.spectralOrderedRing A)

/-- Definitional unfolding of `IsSpectralNuclear`. -/
theorem isSpectralNuclear_def (A : Type*) [NonUnitalCStarAlgebra A] :
    IsSpectralNuclear A =
      @IsNuclearCStarAlgebra A _ (CStarAlgebra.spectralOrder A)
        (CStarAlgebra.spectralOrderedRing A) := rfl

/-- For any `[PartialOrder A] [StarOrderedRing A]` on a non-unital $C^*$-algebra `A`,
`IsSpectralNuclear A` is equivalent to `IsNuclearCStarAlgebra A`. -/
theorem isSpectralNuclear_iff {A : Type*} [NonUnitalCStarAlgebra A]
    [po : PartialOrder A] [sor : StarOrderedRing A] :
    IsSpectralNuclear A ↔ IsNuclearCStarAlgebra A := by
  have hpo : po = CStarAlgebra.spectralOrder A := partialOrder_eq_spectralOrder
  subst hpo
  have hsor : sor = CStarAlgebra.spectralOrderedRing A := Subsingleton.elim _ _
  subst hsor
  rfl

/-- Every subsingleton (zero) non-unital $C^*$-algebra is nuclear. -/
theorem IsNuclearCStarAlgebra.of_subsingleton {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [Subsingleton A] : IsNuclearCStarAlgebra A where
  approx_cpap _ _ hε := ⟨0, 0, 0, CompletelyPositiveMap.isContractive_zero,
    CompletelyPositiveMap.isContractive_zero, fun a _ ↦ by
      have _ : Subsingleton (CStarMatrix (Fin 0) (Fin 0) ℂ) :=
        ⟨fun _ _ ↦ CStarMatrix.ext fun i ↦ i.elim0⟩
      rw [Subsingleton.elim ((0 : A →CP CStarMatrix (Fin 0) (Fin 0) ℂ) a) 0, map_zero,
        Subsingleton.elim (0 - a) 0, norm_zero]
      exact hε⟩

/-- Every subsingleton non-unital $C^*$-algebra is spectrally nuclear. -/
theorem isSpectralNuclear_of_subsingleton {A : Type*} [NonUnitalCStarAlgebra A]
    [Subsingleton A] : IsSpectralNuclear A := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact (isSpectralNuclear_iff (A := A)).mpr IsNuclearCStarAlgebra.of_subsingleton

/-- `IsSpectralNuclear` is invariant under $*$-isomorphisms. -/
theorem _root_.StarAlgEquiv.isSpectralNuclear_iff {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    IsSpectralNuclear A ↔ IsSpectralNuclear B := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  exact (CStarAlgebra.isSpectralNuclear_iff (A := A)).trans <|
    e.isNuclearCStarAlgebra_iff.trans (CStarAlgebra.isSpectralNuclear_iff (A := B)).symm

/-- Entrywise matrix amplification `φ^{(n)} : M_n(A) →CP M_n(B)` of a completely positive map
`φ : A →CP B` between non-unital $C^*$-algebras. -/
def _root_.CompletelyPositiveMap.mapCStarMatrix {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (n : ℕ) (φ : A →CP B) :
    CStarMatrix (Fin n) (Fin n) A →CP CStarMatrix (Fin n) (Fin n) B where
  toLinearMap :=
    { toFun X := X.map φ
      map_add' X Y := by ext i j; simp
      map_smul' c X := by ext i j; simp }
  map_cstarMatrix_nonneg' k M hM := by
    let eA := CStarMatrix.blockNonUnitalStarAlgEquiv (m := Fin k) (n := Fin n) (A := A)
    let eB := CStarMatrix.blockNonUnitalStarAlgEquiv (m := Fin k) (n := Fin n) (A := B)
    let rA := CStarMatrix.reindexₐ ℂ A (finProdFinEquiv (m := k) (n := n))
    let rB := CStarMatrix.reindexₐ ℂ B (finProdFinEquiv (m := k) (n := n))
    have hflatA : 0 ≤ rA (eA M) :=
      map_nonneg rA ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff M).mpr hM)
    have hflatB : 0 ≤ (rA (eA M)).map φ := φ.map_cstarMatrix_nonneg' (k * n) (rA (eA M)) hflatA
    have heq : (rA (eA M)).map φ =
        rB (eB (M.map fun X : CStarMatrix (Fin n) (Fin n) A ↦ X.map φ)) := by
      apply CStarMatrix.ext; intro p q
      rfl
    rw [heq] at hflatB
    have h1 : 0 ≤ eB (M.map fun X : CStarMatrix (Fin n) (Fin n) A ↦ X.map φ) := by
      have := map_nonneg rB.symm hflatB
      simpa using this
    exact (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mp h1

/-- Evaluation of `CompletelyPositiveMap.mapCStarMatrix`. -/
@[simp] theorem _root_.CompletelyPositiveMap.mapCStarMatrix_apply {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (n : ℕ) (φ : A →CP B) (X : CStarMatrix (Fin n) (Fin n) A) :
    φ.mapCStarMatrix n X = X.map φ := rfl

private lemma cstarMatrix_nonneg_of_map_inr {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n : ℕ} {M : CStarMatrix (Fin n) (Fin n) A}
    (h : 0 ≤ CStarMatrix.mapₙₐ (Unitization.inrNonUnitalStarAlgHom ℂ A) M) : 0 ≤ M := by
  have hinj : Function.Injective
      (CStarMatrix.mapₙₐ (n := Fin n) (Unitization.inrNonUnitalStarAlgHom ℂ A)) :=
    fun M₁ M₂ hM ↦ by
      ext i j; exact Unitization.inr_injective (CStarMatrix.ext_iff.mpr hM i j)
  rw [← NonUnitalStarAlgHom.map_le_map_iff _ hinj, map_zero]
  exact h

/-- **Complete contractivity of non-unital c.c.p. maps**: every contractive completely positive
map `φ : A →CP B` between non-unital $C^*$-algebras satisfies `‖X.map φ‖ ≤ ‖X‖` for all
$X \in \mathrm{M}_n(A)$. -/
theorem _root_.CompletelyPositiveMap.isContractive_mapCStarMatrix {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {φ : A →CP B} (hφ : φ.IsContractive) (n : ℕ) : (φ.mapCStarMatrix n).IsContractive := by
  intro X
  change ‖X.map φ‖ ≤ ‖X‖
  obtain h0 | hpos := (norm_nonneg X).eq_or_lt
  · have hX : X = 0 := norm_eq_zero.mp h0.symm
    have hm : (0 : CStarMatrix (Fin n) (Fin n) A).map φ = 0 := by ext i j; simp
    rw [hX, hm, norm_zero]
    exact norm_nonneg _
  · set c : ℂ := ((‖X‖⁻¹ : ℝ) : ℂ)
    have hc_norm : ‖c‖ = ‖X‖⁻¹ := by simp [c]
    set Y : CStarMatrix (Fin n) (Fin n) A := c • X
    have hY_norm : ‖Y‖ ≤ 1 := by rw [norm_smul, hc_norm, inv_mul_cancel₀ hpos.ne']
    let ιA := Unitization.inrNonUnitalStarAlgHom ℂ A
    let ιB := Unitization.inrNonUnitalStarAlgHom ℂ B
    have hιA_inj : Function.Injective (CStarMatrix.mapₙₐ (n := Fin n) ιA) := fun M₁ M₂ h ↦ by
      ext i j; exact Unitization.inr_injective (CStarMatrix.ext_iff.mpr h i j)
    have hιB_inj : Function.Injective (CStarMatrix.mapₙₐ (n := Fin n) ιB) := fun M₁ M₂ h ↦ by
      ext i j; exact Unitization.inr_injective (CStarMatrix.ext_iff.mpr h i j)
    let Y' : CStarMatrix (Fin n) (Fin n) (Unitization ℂ A) := CStarMatrix.mapₙₐ ιA Y
    have hY'_norm : ‖Y'‖ ≤ 1 := by
      rwa [NonUnitalStarAlgHom.norm_map _ hιA_inj]
    have h2_Y' : 0 ≤ CStarMatrix.twoByTwo 1 Y' (star Y') 1 :=
      (CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one Y').mpr hY'_norm
    let l := CStarAlgebra.approximateUnit A
    have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit A
    let diagE (e : A) : CStarMatrix (Fin n) (Fin n) A :=
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin n ↦ e)
    have hbound : ∀ᶠ e in l, ‖(diagE e * Y * diagE e).map φ‖ ≤ 1 := by
      filter_upwards [hl.eventually_nonneg, hl.eventually_norm] with e he_nn he_norm
      have he_sa : IsSelfAdjoint e := IsSelfAdjoint.of_nonneg he_nn
      let E' : CStarMatrix (Fin n) (Fin n) (Unitization ℂ A) := CStarMatrix.mapₙₐ ιA (diagE e)
      have hE'_sa : IsSelfAdjoint E' := by
        apply CStarMatrix.ext; intro i j
        change star (ιA (diagE e j i)) = ιA (diagE e i j)
        simp only [diagE, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp [← map_star, he_sa.star_eq]
        · have hji : j ≠ i := fun h ↦ hij h.symm
          simp [hij, hji]
      let D' : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin n) (Fin n) (Unitization ℂ A)) :=
        CStarMatrix.twoByTwo E' 0 0 E'
      have hD'_sa : IsSelfAdjoint D' := by
        rw [IsSelfAdjoint, CStarMatrix.star_twoByTwo, hE'_sa.star_eq, star_zero]
      have hconj : 0 ≤ D' * CStarMatrix.twoByTwo 1 Y' (star Y') 1 * D' :=
        hD'_sa.conjugate_nonneg h2_Y'
      have hconj_eq : D' * CStarMatrix.twoByTwo 1 Y' (star Y') 1 * D' =
          CStarMatrix.twoByTwo (E' * E') (E' * Y' * E') (star (E' * Y' * E')) (E' * E') := by
        simp only [D', CStarMatrix.twoByTwo_mul, mul_one, mul_zero, zero_mul, add_zero,
          zero_add, star_mul, hE'_sa.star_eq, mul_assoc]
      rw [hconj_eq] at hconj
      let M_A : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin n) (Fin n) A) :=
        CStarMatrix.twoByTwo (diagE e * diagE e) (diagE e * Y * diagE e)
          (star (diagE e * Y * diagE e)) (diagE e * diagE e)
      have hM_A_nn : 0 ≤ M_A := by
        let eA := CStarMatrix.blockNonUnitalStarAlgEquiv (m := Fin 2) (n := Fin n) (A := A)
        let eUA := CStarMatrix.blockNonUnitalStarAlgEquiv (m := Fin 2) (n := Fin n)
          (A := Unitization ℂ A)
        let rA := CStarMatrix.reindexₐ ℂ A (finProdFinEquiv (m := 2) (n := n))
        let rUA := CStarMatrix.reindexₐ ℂ (Unitization ℂ A) (finProdFinEquiv (m := 2) (n := n))
        have hflat_UA : 0 ≤ rUA (eUA (CStarMatrix.twoByTwo (E' * E') (E' * Y' * E')
            (star (E' * Y' * E')) (E' * E'))) :=
          map_nonneg rUA ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr hconj)
        have hmap_eq : CStarMatrix.mapₙₐ ιA (rA (eA M_A)) =
            rUA (eUA (CStarMatrix.twoByTwo (E' * E') (E' * Y' * E')
              (star (E' * Y' * E')) (E' * E'))) := by
          apply CStarMatrix.ext; intro p q
          obtain ⟨⟨p1, p2⟩, rfl⟩ := finProdFinEquiv.surjective p
          obtain ⟨⟨q1, q2⟩, rfl⟩ := finProdFinEquiv.surjective q
          change ιA (eA M_A (finProdFinEquiv.symm (finProdFinEquiv (p1, p2)))
              (finProdFinEquiv.symm (finProdFinEquiv (q1, q2)))) =
            eUA (CStarMatrix.twoByTwo (E' * E') (E' * Y' * E') (star (E' * Y' * E')) (E' * E'))
              (finProdFinEquiv.symm (finProdFinEquiv (p1, p2)))
              (finProdFinEquiv.symm (finProdFinEquiv (q1, q2)))
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          change (CStarMatrix.mapₙₐ ιA (M_A p1 q1)) p2 q2 =
            (CStarMatrix.twoByTwo (E' * E') (E' * Y' * E') (star (E' * Y' * E')) (E' * E'))
              p1 q1 p2 q2
          match p1, q1 with
          | 0, 0 => simp only [M_A, E', CStarMatrix.twoByTwo_apply, ↓reduceIte, map_mul]
          | 0, 1 =>
            simp only [M_A, E', Y', CStarMatrix.twoByTwo_apply, ↓reduceIte, one_ne_zero, map_mul]
          | 1, 0 =>
            simp only [M_A, E', Y', CStarMatrix.twoByTwo_apply, ↓reduceIte, one_ne_zero,
              map_mul, map_star]
          | 1, 1 =>
            simp only [M_A, E', CStarMatrix.twoByTwo_apply, ↓reduceIte, one_ne_zero, map_mul]
        rw [← hmap_eq] at hflat_UA
        have hflat_A : 0 ≤ rA (eA M_A) := cstarMatrix_nonneg_of_map_inr hflat_UA
        have h1 : 0 ≤ eA M_A := by simpa using map_nonneg rA.symm hflat_A
        exact (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff M_A).mp h1
      have hM_B_nn := (φ.mapCStarMatrix n).map_cstarMatrix_nonneg' 2 M_A hM_A_nn
      have hM_UB_nn : 0 ≤ CStarMatrix.twoByTwo
          (CStarMatrix.mapₙₐ ιB ((diagE e * diagE e).map φ))
          (CStarMatrix.mapₙₐ ιB ((diagE e * Y * diagE e).map φ))
          (star (CStarMatrix.mapₙₐ ιB ((diagE e * Y * diagE e).map φ)))
          (CStarMatrix.mapₙₐ ιB ((diagE e * diagE e).map φ)) := by
        have h1 := map_nonneg (CStarMatrix.mapₙₐ (n := Fin 2) (CStarMatrix.mapₙₐ (n := Fin n) ιB))
          hM_B_nn
        have h2 : CStarMatrix.mapₙₐ (n := Fin 2) (CStarMatrix.mapₙₐ (n := Fin n) ιB)
            (M_A.map (φ.mapCStarMatrix n)) =
            CStarMatrix.twoByTwo
              (CStarMatrix.mapₙₐ ιB ((diagE e * diagE e).map φ))
              (CStarMatrix.mapₙₐ ιB ((diagE e * Y * diagE e).map φ))
              (star (CStarMatrix.mapₙₐ ιB ((diagE e * Y * diagE e).map φ)))
              (CStarMatrix.mapₙₐ ιB ((diagE e * diagE e).map φ)) := by
          apply CStarMatrix.ext; intro p q
          apply CStarMatrix.ext; intro i j
          fin_cases p <;> fin_cases q
          · rfl
          · rfl
          · change ιB (φ ((star (diagE e * Y * diagE e)) i j)) =
              star (ιB (φ ((diagE e * Y * diagE e) j i)))
            rw [CStarMatrix.star_apply, StarHomClass.map_star, map_star]
          · rfl
        rwa [← h2]
      have hdom := CStarMatrix.norm_le_of_nonneg_twoByTwo hM_UB_nn
      rw [NonUnitalStarAlgHom.norm_map _ hιB_inj, NonUnitalStarAlgHom.norm_map _ hιB_inj] at hdom
      have hdiag_eq : (diagE e * diagE e).map φ =
          CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦ if i = j then φ (e * e) else 0) := by
        ext i j
        simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply, diagE,
          CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply, Matrix.of_apply]
        by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [hk]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
        · have hsum0 : (∑ k : Fin n, (if i = k then e else 0) * (if k = j then e else 0)) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by
              by_cases hik : i = k
              · subst hik; simp [hij]
              · simp [hik]
          rw [hsum0, map_zero]
          simp [hij]
      have hdiag_le : ‖(diagE e * diagE e).map φ‖ ≤ 1 := by
        rw [hdiag_eq]
        calc ‖(CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦
                if i = j then φ (e * e) else 0) : CStarMatrix (Fin n) (Fin n) B)‖
            ≤ ‖φ (e * e)‖ := CStarMatrix.norm_ofMatrix_diag_const_le n (φ (e * e))
          _ ≤ ‖e * e‖ := hφ (e * e)
          _ ≤ ‖e‖ * ‖e‖ := norm_mul_le e e
          _ ≤ 1 * 1 := mul_le_mul he_norm he_norm (norm_nonneg e) zero_le_one
          _ = 1 := one_mul 1
      exact hdom.trans hdiag_le
    have htend_entry (i j : Fin n) :
        Filter.Tendsto (fun e : A ↦ φ ((diagE e * Y * diagE e) i j)) l (nhds (φ (Y i j))) := by
      have hval (e : A) : (diagE e * Y * diagE e) i j = e * Y i j * e := by
        simp only [CStarMatrix.mul_apply, diagE, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          congr 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [hk.symm]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
        · intro k _ hk; simp [hk]
        · intro hj; exact (hj (Finset.mem_univ _)).elim
      simp_rw [hval]
      have hmul_tend : Filter.Tendsto (fun e : A ↦ e * Y i j * e) l (nhds (Y i j)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have h1 : ∀ᶠ e in l, dist (e * Y i j) (Y i j) < ε / 2 :=
          Metric.tendsto_nhds.mp (hl.tendsto_mul_right (Y i j)) (ε / 2) (half_pos hε)
        have h2 : ∀ᶠ e in l, dist (Y i j * e) (Y i j) < ε / 2 :=
          Metric.tendsto_nhds.mp (hl.tendsto_mul_left (Y i j)) (ε / 2) (half_pos hε)
        filter_upwards [h1, h2, hl.eventually_norm] with e he1 he2 hen
        rw [dist_eq_norm] at he1 he2 ⊢
        calc ‖e * Y i j * e - Y i j‖
            = ‖(e * Y i j - Y i j) * e + (Y i j * e - Y i j)‖ := by congr 1; noncomm_ring
          _ ≤ ‖(e * Y i j - Y i j) * e‖ + ‖Y i j * e - Y i j‖ := norm_add_le _ _
          _ ≤ ‖e * Y i j - Y i j‖ * ‖e‖ + ‖Y i j * e - Y i j‖ := by
              gcongr; exact norm_mul_le _ _
          _ ≤ ‖e * Y i j - Y i j‖ * 1 + ‖Y i j * e - Y i j‖ := by gcongr
          _ < ε / 2 + ε / 2 := by rw [mul_one]; exact add_lt_add he1 he2
          _ = ε := add_halves ε
      exact (hφ.continuous.tendsto (Y i j)).comp hmul_tend
    have htend_mat :
        Filter.Tendsto (fun e : A ↦ (diagE e * Y * diagE e).map φ) l (nhds (Y.map φ)) := by
      have hpi : Filter.Tendsto
          (fun e : A ↦ (Matrix.of fun i j : Fin n ↦ φ ((diagE e * Y * diagE e) i j)))
          l (nhds (Matrix.of fun i j : Fin n ↦ φ (Y i j))) :=
        tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ htend_entry i j
      exact (CStarMatrix.ofMatrixL (m := Fin n) (n := Fin n) (A := B)).continuous.continuousAt
        |>.tendsto.comp hpi
    have hY_map_le : ‖Y.map φ‖ ≤ 1 :=
      le_of_tendsto (continuous_norm.continuousAt.tendsto.comp htend_mat) hbound
    have hY_map : Y.map φ = c • X.map φ := by ext i j; simp [Y]
    rw [hY_map, norm_smul, hc_norm] at hY_map_le
    exact (inv_mul_le_iff₀ hpos).mp hY_map_le |>.trans_eq (mul_one _)

/-- Matrix algebras $\mathrm{M}_n(A)$ over a nuclear non-unital $C^*$-algebra `A` are nuclear. -/
instance instIsNuclearCStarAlgebraCStarMatrixOfNuclear {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [IsNuclearCStarAlgebra A] (n : ℕ) :
    IsNuclearCStarAlgebra (CStarMatrix (Fin n) (Fin n) A) where
  approx_cpap F {ε} hε := by
    classical
    by_cases hn : n = 0
    · subst hn
      have _ : Subsingleton (CStarMatrix (Fin 0) (Fin 0) A) :=
        ⟨fun _ _ ↦ CStarMatrix.ext fun i ↦ i.elim0⟩
      exact IsNuclearCStarAlgebra.of_subsingleton.approx_cpap F hε
    · have hn_pos : (0 : ℝ) < (n : ℝ) * (n : ℝ) := by
        have : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        positivity
      let F_ent : Finset A :=
        F.biUnion fun M ↦ Finset.univ.image fun p : Fin n × Fin n ↦ M p.1 p.2
      obtain ⟨k, ψ, η, hψ, hη, hF⟩ :=
        IsNuclearCStarAlgebra.approx_cpap F_ent (div_pos hε hn_pos)
      let eBlk := CStarMatrix.blockNonUnitalStarAlgEquiv (m := Fin n) (n := Fin k) (A := ℂ)
      let rBlk := CStarMatrix.reindexₐ ℂ ℂ (finProdFinEquiv (m := n) (n := k))
      let eFlat : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) ℂ) ≃⋆ₐ[ℂ]
          CStarMatrix (Fin (n * k)) (Fin (n * k)) ℂ := eBlk.trans rBlk
      let ψn : CStarMatrix (Fin n) (Fin n) A →CP CStarMatrix (Fin (n * k)) (Fin (n * k)) ℂ :=
        (CompletelyPositiveMap.ofNonUnitalStarAlgHom eFlat.toNonUnitalStarAlgHom).comp
          (ψ.mapCStarMatrix n)
      let ηn : CStarMatrix (Fin (n * k)) (Fin (n * k)) ℂ →CP CStarMatrix (Fin n) (Fin n) A :=
        (η.mapCStarMatrix n).comp
          (CompletelyPositiveMap.ofNonUnitalStarAlgHom eFlat.symm.toNonUnitalStarAlgHom)
      refine ⟨n * k, ψn, ηn,
        (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _).comp
          (CompletelyPositiveMap.isContractive_mapCStarMatrix hψ n),
        (CompletelyPositiveMap.isContractive_mapCStarMatrix hη n).comp
          (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _), fun M hM ↦ ?_⟩
      have heval : ηn (ψn M) = M.map (fun a ↦ η (ψ a)) := by
        change ((eFlat.symm (eFlat (M.map ψ))).map η) = M.map (fun a ↦ η (ψ a))
        rw [eFlat.symm_apply_apply]
        ext i j; rfl
      rw [heval]
      calc ‖M.map (fun a ↦ η (ψ a)) - M‖
          ≤ ∑ i : Fin n, ∑ j : Fin n, ‖(M.map (fun a ↦ η (ψ a)) - M) i j‖ :=
            norm_cstarMatrix_le_sum _
        _ < ∑ _i : Fin n, ∑ _j : Fin n, (ε / ((n : ℝ) * (n : ℝ))) := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
              ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩) fun i _ ↦ ?_
            refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
              ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩) fun j _ ↦ ?_
            exact hF (M i j) (Finset.mem_biUnion.mpr
              ⟨M, hM, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩)
        _ = ε := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']

/-- The commutative unital $C^*$-algebra $C([0, 1], \mathbb{C})$ is nuclear (via piecewise-linear
tent partitions of unity `tentFun` on a uniform grid). -/
instance instIsNuclearCStarAlgebraContinuousMapUnitInterval :
    IsNuclearCStarAlgebra C(unitInterval, ℂ) where
  approx_cpap F {ε} hε := by
    classical
    have hN_ex : ∃ N : ℕ, 0 < N ∧ ∀ f ∈ F, ∀ s t : unitInterval,
        |(s : ℝ) - (t : ℝ)| < 1 / (N : ℝ) → ‖f s - f t‖ < ε / 2 := by
      have hex_f : ∀ f : F, ∃ δ : ℝ, 0 < δ ∧ ∀ s t : unitInterval,
          |(s : ℝ) - (t : ℝ)| < δ → ‖f.1 s - f.1 t‖ < ε / 2 := fun f ↦ by
        obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp
          (CompactSpace.uniformContinuous_of_continuous f.1.continuous) (ε / 2) (half_pos hε)
        exact ⟨δ, hδpos, fun s t hst ↦ by
          simpa [dist_eq_norm] using hδ (by simpa [Subtype.dist_eq, Real.dist_eq] using hst)⟩
      choose δ hδpos hδ using hex_f
      by_cases hFne : F.Nonempty
      · let S : Finset ℝ := Finset.univ.image δ
        have hSne : S.Nonempty := (Finset.univ_nonempty_iff.mpr
          ⟨⟨hFne.choose, hFne.choose_spec⟩⟩).image δ
        let δmin : ℝ := S.min' hSne
        have hδmin_pos : 0 < δmin := by
          obtain ⟨f, _, hf⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
          change 0 < S.min' hSne
          rw [← hf]
          exact hδpos f
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδmin_pos
        refine ⟨N + 1, Nat.succ_pos N, fun f hf s t hst ↦ hδ ⟨f, hf⟩ s t ?_⟩
        rw [Nat.cast_succ] at hst
        refine hst.trans (hN.trans_le ?_)
        exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨⟨f, hf⟩, Finset.mem_univ _, rfl⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hFne
        exact ⟨1, Nat.one_pos, fun f hf ↦ by simp [hFne] at hf⟩
    obtain ⟨N, hN, hgrid⟩ := hN_ex
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let pt (k : Fin (N + 1)) : unitInterval :=
      ⟨(k : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg _) hNpos.le,
        (div_le_one hNpos).mpr (by exact_mod_cast Nat.le_of_lt_succ k.2)⟩
    let ψHom : C(unitInterval, ℂ) →⋆ₙₐ[ℂ] CStarMatrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
      { toFun f := CStarMatrix.ofMatrix (Matrix.diagonal fun k ↦ f (pt k))
        map_smul' c f := by ext i j; by_cases h : i = j <;> simp [h]
        map_zero' := by ext i j; simp
        map_add' f g := by ext i j; by_cases h : i = j <;> simp [h]
        map_mul' f g := by
          ext i j
          simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply,
            ContinuousMap.mul_apply]
          by_cases h : i = j
          · subst h
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [hk]
            · intro hi; exact (hi (Finset.mem_univ _)).elim
          · simp only [h, ↓reduceIte]
            exact (Finset.sum_eq_zero fun k _ ↦ by
              by_cases hik : i = k
              · subst hik; simp [h]
              · simp [hik]).symm
        map_star' f := by
          ext i j
          simp only [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply,
            ContinuousMap.star_apply]
          by_cases h : i = j
          · subst h; simp
          · have h' : j ≠ i := fun heq ↦ h heq.symm
            simp [h, h'] }
    let ψ : C(unitInterval, ℂ) →CP CStarMatrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
      CompletelyPositiveMap.ofNonUnitalStarAlgHom ψHom
    let tentC (k : Fin (N + 1)) : C(unitInterval, ℂ) :=
      ⟨fun t ↦ (tentFun N k t : ℂ), Complex.continuous_ofReal.comp (continuous_tentFun N k)⟩
    let ηLin : CStarMatrix (Fin (N + 1)) (Fin (N + 1)) ℂ →ₗ[ℂ] C(unitInterval, ℂ) :=
      { toFun M := ∑ k : Fin (N + 1), M k k • tentC k
        map_add' M₁ M₂ := by
          simp only [CStarMatrix.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' c M := by
          simp only [CStarMatrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
            mul_smul] }
    let η : CStarMatrix (Fin (N + 1)) (Fin (N + 1)) ℂ →CP C(unitInterval, ℂ) :=
      { toLinearMap := ηLin
        map_cstarMatrix_nonneg' m M hM := by
          rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hM ⊢
          intro v
          rw [ContinuousMap.le_def]
          intro t
          change (0 : ℂ) ≤ _
          have hsum_eq :
              (∑ i : Fin m, ∑ j : Fin m, star (v i) * (M.map ηLin i j) * v j) t =
                ∑ k : Fin (N + 1), (tentFun N k t : ℂ) *
                  (∑ i : Fin m, ∑ j : Fin m, star (v i t) * (M i j k k) * v j t) := by
            simp only [ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.star_apply,
              CStarMatrix.map_apply, ηLin, LinearMap.coe_mk, AddHom.coe_mk,
              ContinuousMap.smul_apply, smul_eq_mul, tentC, ContinuousMap.coe_mk]
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            conv_lhs =>
              arg 2; ext i
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum_eq]
          refine Finset.sum_nonneg fun k _ ↦ ?_
          have htk : (0 : ℂ) ≤ (tentFun N k t : ℂ) :=
            Complex.zero_le_real.mpr (tentFun_nonneg N k t)
          let w : Fin m → CStarMatrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
            fun i ↦ singleCStarMat k k (v i t)
          have hdiag_nn := CStarMatrix.nonneg_diag_of_nonneg (hM w) k
          have hval_k : (∑ i : Fin m, ∑ j : Fin m, star (w i) * M i j * w j) k k =
              ∑ i : Fin m, ∑ j : Fin m, star (v i t) * M i j k k * v j t := by
            simp only [CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply, w,
              singleCStarMat_apply]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single k]
            · simp only [and_self, ↓reduceIte]
              congr 1
              rw [Finset.sum_eq_single k]
              · simp
              · intro r _ hr; simp [hr]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            · intro r _ hr; simp [hr]
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          rw [hval_k] at hdiag_nn
          exact mul_nonneg htk hdiag_nn }
    have hη1 : η 1 = 1 := by
      ext t
      change (∑ k : Fin (N + 1), ((1 : CStarMatrix (Fin (N + 1)) (Fin (N + 1)) ℂ) k k) • tentC k)
        t = 1
      simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
        CStarMatrix.one_apply, ↓reduceIte, one_mul, tentC, ContinuousMap.coe_mk]
      exact_mod_cast sum_tentFun hN t
    have hη_contr : η.IsContractive :=
      (CompletelyPositiveMap.isContractive_iff_norm_map_one_le η).mpr (by rw [hη1]; simp)
    refine ⟨N + 1, ψ, η, CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom ψHom,
      hη_contr, fun f hf ↦ ?_⟩
    have hle : ‖η (ψ f) - f‖ ≤ ε / 2 := by
      refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun t ↦ ?_
      have hdiff : (η (ψ f) - f) t =
          ∑ k : Fin (N + 1), (tentFun N k t : ℂ) * (f (pt k) - f t) := by
        have hsum1 : (∑ k : Fin (N + 1), (tentFun N k t : ℂ)) = 1 := by
          exact_mod_cast sum_tentFun hN t
        change (∑ k : Fin (N + 1), (ψHom f k k) • tentC k) t - f t = _
        simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, ψHom,
          NonUnitalStarAlgHom.coe_mk, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply,
          ↓reduceIte, tentC, ContinuousMap.coe_mk]
        calc (∑ k : Fin (N + 1), f (pt k) * (tentFun N k t : ℂ)) - f t
            = (∑ k : Fin (N + 1), f (pt k) * (tentFun N k t : ℂ)) -
                (∑ k : Fin (N + 1), (tentFun N k t : ℂ)) * f t := by rw [hsum1, one_mul]
          _ = ∑ k : Fin (N + 1), (tentFun N k t : ℂ) * (f (pt k) - f t) := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hdiff]
      calc ‖∑ k : Fin (N + 1), (tentFun N k t : ℂ) * (f (pt k) - f t)‖
          ≤ ∑ k : Fin (N + 1), ‖(tentFun N k t : ℂ) * (f (pt k) - f t)‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin (N + 1), tentFun N k t * (ε / 2) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (tentFun_nonneg N k t)]
            by_cases hpos : 0 < tentFun N k t
            · have hdist : |(pt k : ℝ) - (t : ℝ)| < 1 / (N : ℝ) := by
                rw [abs_sub_comm]; exact dist_lt_of_tentFun_pos hN k t hpos
              exact mul_le_mul_of_nonneg_left (hgrid f hf (pt k) t hdist).le hpos.le
            · have hzero : tentFun N k t = 0 :=
                le_antisymm (not_lt.mp hpos) (tentFun_nonneg N k t)
              rw [hzero, zero_mul, zero_mul]
        _ = ε / 2 := by rw [← Finset.sum_mul, sum_tentFun hN t, one_mul]
    exact hle.trans_lt (half_lt_self hε)

/-- Separability of finite matrix $C^*$-algebras `CStarMatrix (Fin n) (Fin n) A` whenever `A` is
separable. -/
instance instSeparableSpaceCStarMatrix {n : ℕ} {A : Type*} [NonUnitalCStarAlgebra A]
    [SeparableSpace A] : SeparableSpace (CStarMatrix (Fin n) (Fin n) A) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have _ : SeparableSpace (Matrix (Fin n) (Fin n) A) :=
    show SeparableSpace (Fin n → Fin n → A) from inferInstance
  exact (CStarMatrix.ofMatrixL (m := Fin n) (n := Fin n) (A := A)).surjective.denseRange
    |>.separableSpace (CStarMatrix.ofMatrixL (m := Fin n) (n := Fin n) (A := A)).continuous

/-- Separability of `CompactStabilization A` whenever `A` is separable. -/
instance instSeparableSpaceCompactStabilization {A : Type*} [NonUnitalCStarAlgebra A]
    [SeparableSpace A] : SeparableSpace (CompactStabilization A) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  choose D hD_count hD_dense using fun n ↦
    (inferInstance : SeparableSpace (CStarMatrix (Fin n) (Fin n) A)).exists_countable_dense
  refine ⟨⋃ n : ℕ, CompactStabilization.cornerMat A n '' D n,
    Set.countable_iUnion fun n ↦ (hD_count n).image _, ?_⟩
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro x
  have hdense_union : Dense (⋃ n : ℕ, Set.range (CompactStabilization.cornerMat A n)) := by
    refine Dense.mono ?_ (CompactStabilization.denseRange_ofFinMat A)
    rintro _ ⟨X, rfl⟩
    refine Set.mem_iUnion.mpr ⟨X.bound, X.toMatrix X.bound, ?_⟩
    change CompactStabilization.ofFinMat A (FinMat.ofMatrix X.bound (X.toMatrix X.bound)) =
      CompactStabilization.ofFinMat A X
    rw [FinMat.ofMatrix_toMatrix le_rfl]
  have hx : x ∈ closure (⋃ n : ℕ, Set.range (CompactStabilization.cornerMat A n)) := by
    rw [hdense_union.closure_eq]; trivial
  refine closure_minimal (Set.iUnion_subset fun n y hy ↦ ?_) isClosed_closure hx
  rcases hy with ⟨M, rfl⟩
  have hM : M ∈ closure (D n) := by rw [(hD_dense n).closure_eq]; trivial
  have hcont : Continuous (CompactStabilization.cornerMat A n) :=
    (CompactStabilization.cornerMat_isometry A n).continuous
  exact closure_mono (Set.subset_iUnion (fun k ↦ CompactStabilization.cornerMat A k '' D k) n)
    (image_closure_subset_closure_image hcont (Set.mem_image_of_mem _ hM))

private def finMatUpperLeftLin {A : Type*} [NonUnitalCStarAlgebra A] (n : ℕ) :
    FinMat A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) A where
  toFun X := X.toMatrix n
  map_add' X Y := by ext i j; simp [FinMat.toMatrix_apply]
  map_smul' c X := by ext i j; simp [FinMat.toMatrix_apply]

private lemma norm_finMat_toMatrix_le {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (n : ℕ) (X : FinMat A) :
    ‖X.toMatrix n‖ ≤ ‖X‖ := by
  let N := max n X.bound
  have hnN : n ≤ N := le_max_left n X.bound
  have hbN : X.bound ≤ N := le_max_right n X.bound
  have hX_norm : ‖X‖ = ‖X.toMatrix N‖ := by
    have hpad : padZeroHom hbN A (X.toMatrix X.bound) = X.toMatrix N := by
      ext i j
      simp only [padZeroHom_apply, FinMat.toMatrix_apply]
      by_cases hi : i.1 < X.bound <;> by_cases hj : j.1 < X.bound
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceDIte]
        exact (FinMat.eq_zero_of_bound_le le_rfl (fun h ↦ hj h.2)).symm
      · simp only [hi, ↓reduceDIte]
        exact (FinMat.eq_zero_of_bound_le le_rfl (fun h ↦ hi h.1)).symm
      · simp only [hi, ↓reduceDIte]
        exact (FinMat.eq_zero_of_bound_le le_rfl (fun h ↦ hi h.1)).symm
    rw [← hpad, norm_padZeroHom hbN]; rfl
  let ιA := Unitization.inrNonUnitalStarAlgHom ℂ A
  have hιA_inj : Function.Injective (CStarMatrix.mapₙₐ (n := Fin N) ιA) := fun M₁ M₂ h ↦ by
    ext i j; exact Unitization.inr_injective (CStarMatrix.ext_iff.mpr h i j)
  let P : CStarMatrix (Fin N) (Fin N) (Unitization ℂ A) :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun i : Fin N ↦
      if i.1 < n then (1 : Unitization ℂ A) else 0)
  have hP_proj : IsStarProjection P := by
    refine ⟨?_, ?_⟩
    · apply CStarMatrix.ext; intro i j
      simp only [P, CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · by_cases hi : i.1 < n <;> simp [hi]
        · intro k _ hk; simp [hk]
        · intro hi; exact (hi (Finset.mem_univ _)).elim
      · simp only [hij, ↓reduceIte]
        exact Finset.sum_eq_zero fun k _ ↦ by
          by_cases hik : i = k
          · subst hik; simp [hij]
          · simp [hik]
    · apply CStarMatrix.ext; intro i j
      simp only [P, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i.1 < n <;> simp [hi]
      · have hji : j ≠ i := fun h ↦ hij h.symm
        simp [hij, hji]
  have hP_mul : CStarMatrix.mapₙₐ ιA (padZeroHom hnN A (X.toMatrix n)) =
      P * CStarMatrix.mapₙₐ ιA (X.toMatrix N) * P := by
    apply CStarMatrix.ext; intro i j
    change ιA (padZeroHom hnN A (X.toMatrix n) i j) =
      (P * CStarMatrix.mapₙₐ ιA (X.toMatrix N) * P) i j
    simp only [padZeroHom_apply, CStarMatrix.mul_apply, P,
      CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      have hleft : (∑ x : Fin N,
          (if i = x then if i.1 < n then (1 : Unitization ℂ A) else 0 else 0) *
            (CStarMatrix.mapₙₐ ιA (X.toMatrix N)) x j) =
          (if i.1 < n then (1 : Unitization ℂ A) else 0) * ιA (X.toMatrix N i j) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro hi; exact (hi (Finset.mem_univ _)).elim
      rw [hleft]
      by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;>
        simp [hi, hj, FinMat.toMatrix_apply]
    · intro k _ hk; simp [hk]
    · intro hj; exact (hj (Finset.mem_univ _)).elim
  calc ‖X.toMatrix n‖ = ‖padZeroHom hnN A (X.toMatrix n)‖ := (norm_padZeroHom hnN _).symm
    _ = ‖CStarMatrix.mapₙₐ ιA (padZeroHom hnN A (X.toMatrix n))‖ :=
        (NonUnitalStarAlgHom.norm_map _ hιA_inj _).symm
    _ = ‖P * CStarMatrix.mapₙₐ ιA (X.toMatrix N) * P‖ := by rw [hP_mul]
    _ ≤ ‖P * CStarMatrix.mapₙₐ ιA (X.toMatrix N)‖ * ‖P‖ := norm_mul_le _ _
    _ ≤ (‖P‖ * ‖CStarMatrix.mapₙₐ ιA (X.toMatrix N)‖) * ‖P‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg P)
    _ ≤ (1 * ‖CStarMatrix.mapₙₐ ιA (X.toMatrix N)‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hP_proj.norm_le P) (norm_nonneg _))
          (hP_proj.norm_le P) (norm_nonneg P) (by positivity)
    _ = ‖X‖ := by rw [one_mul, mul_one, NonUnitalStarAlgHom.norm_map _ hιA_inj, hX_norm]

private def compactUpperLeftCP {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A]
    [PartialOrder (CompactStabilization A)] [StarOrderedRing (CompactStabilization A)] (n : ℕ) :
    CompactStabilization A →CP CStarMatrix (Fin n) (Fin n) A := by
  have hlip : LipschitzWith 1 (finMatUpperLeftLin (A := A) n) :=
    LipschitzWith.of_dist_le_mul fun X Y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact norm_finMat_toMatrix_le n (X - Y)
  have huc : UniformContinuous (finMatUpperLeftLin (A := A) n) := hlip.uniformContinuous
  let f : CompactStabilization A → CStarMatrix (Fin n) (Fin n) A :=
    UniformSpace.Completion.extension (finMatUpperLeftLin (A := A) n)
  have hf_cont : Continuous f := UniformSpace.Completion.continuous_extension
  let fLin : CompactStabilization A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) A :=
    { toFun := f
      map_add' x y := by
        induction x, y using UniformSpace.Completion.induction_on₂ with
        | hp =>
          exact isClosed_eq (hf_cont.comp continuous_add)
            ((hf_cont.comp continuous_fst).add (hf_cont.comp continuous_snd))
        | ih X Y =>
          dsimp only [f]
          rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.extension_coe huc,
            UniformSpace.Completion.extension_coe huc, UniformSpace.Completion.extension_coe huc,
            map_add]
      map_smul' c x := by
        induction x using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_eq (hf_cont.comp (continuous_const_smul c))
            ((continuous_const_smul c).comp hf_cont)
        | ih X =>
          dsimp only [f]
          rw [← UniformSpace.Completion.coe_smul, UniformSpace.Completion.extension_coe huc,
            UniformSpace.Completion.extension_coe huc, map_smul]; rfl }
  refine
    { toLinearMap := fLin
      map_cstarMatrix_nonneg' k M hM := by
        obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
        have happrox : ∀ (i j : Fin k) (m : ℕ), ∃ X : FinMat A,
            dist (CompactStabilization.ofFinMat A X) (R i j) < (1 : ℝ) / ((m : ℝ) + 1) :=
          fun i j m ↦ by
            obtain ⟨y, hy_ball, ⟨X, rfl⟩⟩ := Metric.dense_iff.mp
              (CompactStabilization.denseRange_ofFinMat A) (R i j) (1 / ((m : ℝ) + 1))
              (by positivity)
            exact ⟨X, Metric.mem_ball.mp hy_ball⟩
        choose Xm hXm using happrox
        let Rm (m : ℕ) : CStarMatrix (Fin k) (Fin k) (CompactStabilization A) :=
          CStarMatrix.ofMatrix (Matrix.of fun i j ↦ CompactStabilization.ofFinMat A (Xm i j m))
        have hRm_tend : Filter.Tendsto Rm Filter.atTop (nhds R) := by
          have hpi : Filter.Tendsto (fun m ↦ Matrix.of fun i j ↦
              CompactStabilization.ofFinMat A (Xm i j m)) Filter.atTop
              (nhds (Matrix.of fun i j ↦ R i j)) :=
            tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
              rw [Metric.tendsto_atTop]
              intro ε hε
              obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
              refine ⟨K, fun m hm ↦ (hXm i j m).trans_le ?_⟩
              calc (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
                    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
                _ ≤ ε := hK.le
          exact (CStarMatrix.ofMatrixL (m := Fin k) (n := Fin k)
            (A := CompactStabilization A)).continuous.continuousAt.tendsto.comp hpi
        have hMm_tend : Filter.Tendsto (fun m ↦ (star (Rm m) * Rm m).map fLin)
            Filter.atTop (nhds (M.map fLin)) := by
          rw [hR]
          have hmul : Filter.Tendsto (fun m ↦ star (Rm m) * Rm m) Filter.atTop
              (nhds (star R * R)) := (continuous_star.tendsto R |>.comp hRm_tend).mul hRm_tend
          have hmap_cont : Continuous (fun Z : CStarMatrix (Fin k) (Fin k)
              (CompactStabilization A) ↦ Z.map fLin) :=
            (CStarMatrix.ofMatrixL (m := Fin k) (n := Fin k)
              (A := CStarMatrix (Fin n) (Fin n) A)).continuous.comp <|
              continuous_pi fun i ↦ continuous_pi fun j ↦
                hf_cont.comp ((continuous_apply j).comp ((continuous_apply i).comp
                  (CStarMatrix.ofMatrixL (m := Fin k) (n := Fin k)
                    (A := CompactStabilization A)).symm.continuous))
          exact (hmap_cont.tendsto _).comp hmul
        have hMm_nn : ∀ m : ℕ, 0 ≤ (star (Rm m) * Rm m).map fLin := fun m ↦ by
          let N := max n (Finset.univ.sup fun p : Fin k × Fin k ↦ (Xm p.1 p.2 m).bound)
          have hle_N (i j : Fin k) : (Xm i j m).bound ≤ N :=
            (Finset.le_sup (f := fun p : Fin k × Fin k ↦ (Xm p.1 p.2 m).bound)
              (Finset.mem_univ (i, j))).trans (le_max_right _ _)
          have hnN : n ≤ N := le_max_left _ _
          let Qm : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin N) (Fin N) A) :=
            CStarMatrix.ofMatrix (Matrix.of fun i j ↦ (Xm i j m).toMatrix N)
          have hQm_nn : 0 ≤ star Qm * Qm := star_mul_self_nonneg Qm
          let subN : CStarMatrix (Fin N) (Fin N) A →CP CStarMatrix (Fin n) (Fin n) A :=
            { toLinearMap :=
                { toFun M := CStarMatrix.ofMatrix (Matrix.of fun r s : Fin n ↦
                    M (Fin.castLE hnN r) (Fin.castLE hnN s))
                  map_add' _ _ := by ext; rfl
                  map_smul' _ _ := by ext; rfl }
              map_cstarMatrix_nonneg' d Z hZ := by
                let ιA := Unitization.inrNonUnitalStarAlgHom ℂ A
                let emb : CStarMatrix (Fin n) (Fin n) A →⋆ₙₐ[ℂ]
                    CStarMatrix (Fin N) (Fin N) (Unitization ℂ A) :=
                  (CStarMatrix.mapₙₐ (n := Fin N) ιA).comp (padZeroHom hnN A)
                have hemb_inj : Function.Injective (CStarMatrix.mapₙₐ (n := Fin d) emb) := by
                  intro W₁ W₂ hW
                  ext i j r s
                  have h1 : ιA (padZeroHom hnN A (W₁ i j) (Fin.castLE hnN r) (Fin.castLE hnN s)) =
                      ιA (padZeroHom hnN A (W₂ i j) (Fin.castLE hnN r) (Fin.castLE hnN s)) :=
                    congrArg (fun W ↦ W i j (Fin.castLE hnN r) (Fin.castLE hnN s)) hW
                  simp only [padZeroHom_apply, Fin.val_castLE, r.2, s.2, ↓reduceDIte, Fin.eta] at h1
                  exact Unitization.inr_injective h1
                let P : CStarMatrix (Fin N) (Fin N) (Unitization ℂ A) :=
                  CStarMatrix.ofMatrix (Matrix.diagonal fun r : Fin N ↦
                    if r.1 < n then (1 : Unitization ℂ A) else 0)
                have hZU : 0 ≤ CStarMatrix.mapₙₐ (n := Fin d)
                    (CStarMatrix.mapₙₐ (n := Fin N) ιA) Z :=
                  map_nonneg _ hZ
                have hconj := (CompletelyPositiveMap.conj P).map_cstarMatrix_nonneg' d _ hZU
                rw [← NonUnitalStarAlgHom.map_le_map_iff (CStarMatrix.mapₙₐ (n := Fin d) emb)
                  hemb_inj, map_zero]
                refine le_of_le_of_eq hconj ?_
                apply CStarMatrix.ext; intro i j
                apply CStarMatrix.ext; intro r s
                change (star P * (CStarMatrix.mapₙₐ ιA (Z i j)) * P) r s =
                  ιA (padZeroHom hnN A (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin n ↦
                    Z i j (Fin.castLE hnN p) (Fin.castLE hnN q))) r s)
                simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, P,
                  CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply, padZeroHom_apply,
                  Matrix.of_apply]
                rw [Finset.sum_eq_single s]
                · simp only [↓reduceIte]
                  have hleft : (∑ x : Fin N, star (if x = r then
                      if x.1 < n then (1 : Unitization ℂ A) else 0 else 0) *
                      (CStarMatrix.mapₙₐ ιA (Z i j)) x s) =
                      (if r.1 < n then (1 : Unitization ℂ A) else 0) * ιA (Z i j r s) := by
                    rw [Finset.sum_eq_single r]
                    · by_cases hr : r.1 < n <;> simp [hr]
                    · intro x _ hx; simp [hx]
                    · intro hr; exact (hr (Finset.mem_univ _)).elim
                  rw [hleft]
                  by_cases hr : r.1 < n <;> by_cases hs : s.1 < n <;> simp [hr, hs]
                · intro x _ hx; simp [hx]
                · intro hs; exact (hs (Finset.mem_univ _)).elim }
          have hsub_eq : (star (Rm m) * Rm m).map fLin = (star Qm * Qm).map subN := by
            ext i j r s
            simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
              Rm, Qm, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
            have hsum_fm : (∑ l : Fin k, star (CompactStabilization.ofFinMat A (Xm l i m)) *
                CompactStabilization.ofFinMat A (Xm l j m)) =
                CompactStabilization.ofFinMat A
                  (∑ l : Fin k, star (Xm l i m) * Xm l j m) := by
              rw [map_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by rw [← map_star, ← map_mul]
            rw [hsum_fm]
            change (UniformSpace.Completion.extension (finMatUpperLeftLin (A := A) n)
              ((∑ l : Fin k, star (Xm l i m) * Xm l j m : FinMat A) :
                CompactStabilization A)) r s =
              (∑ l : Fin k, star ((Xm l i m).toMatrix N) * (Xm l j m).toMatrix N)
                (Fin.castLE hnN r) (Fin.castLE hnN s)
            rw [UniformSpace.Completion.extension_coe huc]
            simp only [finMatUpperLeftLin, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
              CStarMatrix.sum_apply]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hstar_bd : (star (Xm l i m)).bound ≤ N :=
              (FinMat.bound_star (Xm l i m)).trans (hle_N l i)
            have hmul_to := FinMat.toMatrix_mul hstar_bd (hle_N l j)
            have hmul_rs := congrFun (congrFun hmul_to (Fin.castLE hnN r)) (Fin.castLE hnN s)
            simpa [FinMat.toMatrix_apply, CStarMatrix.mul_apply,
              FinMat.toMatrix_star] using hmul_rs
          rw [hsub_eq]
          exact subN.map_cstarMatrix_nonneg' k (star Qm * Qm) hQm_nn
        exact isClosed_Ici.mem_of_tendsto hMm_tend (Filter.Eventually.of_forall hMm_nn) }

/-- The cone $CA = \{f \in C([0, 1], A) \mid f(0) = 0\}$ over a non-nuclear $C^*$-algebra `A` is
non-nuclear (evaluation at $1$ admits the c.c.p. section $a \mapsto (t \mapsto t \cdot a)$). -/
theorem not_isNuclearCStarAlgebra_cone_of_not_isNuclearCStarAlgebra {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [PartialOrder (ConeCStar A)] [StarOrderedRing (ConeCStar A)]
    (hA : ¬ IsNuclearCStarAlgebra A) : ¬ IsNuclearCStarAlgebra (ConeCStar A) := by
  intro hC
  let ιLin : A →ₗ[ℂ] ConeCStar A :=
    { toFun a :=
        ⟨⟨fun t ↦ ((t : ℝ) : ℂ) • a,
          (Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const⟩,
          by change ((0 : ℝ) : ℂ) • a = 0; simp⟩
      map_add' a b := Subtype.ext (ContinuousMap.ext fun t ↦ smul_add _ a b)
      map_smul' c a := Subtype.ext (ContinuousMap.ext fun t ↦ smul_comm _ c a) }
  let ι : A →CP ConeCStar A :=
    { toLinearMap := ιLin
      map_cstarMatrix_nonneg' k M hM := by
        obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
        let R_cone : CStarMatrix (Fin k) (Fin k) (ConeCStar A) :=
          CStarMatrix.ofMatrix (Matrix.of fun i j ↦
            ⟨⟨fun t ↦ ((Real.sqrt (t : ℝ)) : ℂ) • R i j,
              (Complex.continuous_ofReal.comp
                (Real.continuous_sqrt.comp continuous_subtype_val)).smul continuous_const⟩,
              by change ((Real.sqrt 0 : ℝ) : ℂ) • R i j = 0; simp⟩)
        have heq : (star R * R).map ιLin = star R_cone * R_cone := by
          apply CStarMatrix.ext; intro i j
          apply Subtype.ext; apply ContinuousMap.ext; intro t
          let ev : ConeCStar A →⋆ₙₐ[ℂ] A :=
            { toFun f := f.1 t
              map_zero' := rfl
              map_add' _ _ := rfl
              map_mul' _ _ := rfl
              map_smul' _ _ := rfl
              map_star' _ := rfl }
          change ev (ιLin ((star R * R) i j)) = ev ((star R_cone * R_cone) i j)
          simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum, map_mul, map_star]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          change ((t : ℝ) : ℂ) • (star (R l i) * R l j) =
            star (((Real.sqrt (t : ℝ)) : ℂ) • R l i) *
              (((Real.sqrt (t : ℝ)) : ℂ) • R l j)
          rw [star_smul, mul_smul_comm, smul_mul_assoc, smul_smul, Complex.star_def,
            Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt t.2.1]
        rw [heq]
        exact star_mul_self_nonneg R_cone }
  have hι_contr : ι.IsContractive := fun a ↦ by
    change ‖(ι a).1‖ ≤ ‖a‖
    refine (ContinuousMap.norm_le _ (norm_nonneg a)).mpr fun t ↦ ?_
    change ‖((t : ℝ) : ℂ) • a‖ ≤ ‖a‖
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
    exact (mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg a)).trans_eq (one_mul _)
  let ρ : ConeCStar A →CP A := CompletelyPositiveMap.ofNonUnitalStarAlgHom (coneEvalOne A)
  have hρ_contr : ρ.IsContractive := CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _
  have hleft : ∀ a : A, ρ (ι a) = a := fun a ↦ by
    change ((1 : ℝ) : ℂ) • a = a; simp
  exact hA (IsNuclearCStarAlgebra.of_ccp_retract ι ρ hι_contr hρ_contr hleft)


/-- Compact stabilization preserves and reflects spectral nuclearity:
`CompactStabilization A` ($A \otimes \mathcal{K}$) is nuclear iff `A` is nuclear. -/
theorem isSpectralNuclear_compactStabilization_iff.{u} (A : Type u) [NonUnitalCStarAlgebra A] :
    IsSpectralNuclear (CompactStabilization A) ↔ IsSpectralNuclear A := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder (CompactStabilization A) := CStarAlgebra.spectralOrder _
  have _ : StarOrderedRing (CompactStabilization A) := CStarAlgebra.spectralOrderedRing _
  rw [isSpectralNuclear_iff, isSpectralNuclear_iff]
  constructor
  · intro _
    let ρ1 : CompactStabilization A →CP A :=
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom
        (CStarMatrix.toOneByOne (Fin 1) ℂ A).symm.toNonUnitalStarAlgHom).comp
        (compactUpperLeftCP (A := A) 1)
    have hρ1_contr : ρ1.IsContractive := fun x ↦ by
      have h1 : ‖(compactUpperLeftCP (A := A) 1) x‖ ≤ ‖x‖ := by
        induction x using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_le (continuous_norm.comp UniformSpace.Completion.continuous_extension)
            continuous_norm
        | ih X =>
          have hlip : LipschitzWith 1 (finMatUpperLeftLin (A := A) 1) :=
            LipschitzWith.of_dist_le_mul fun U V ↦ by
              rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
              exact norm_finMat_toMatrix_le 1 (U - V)
          change ‖UniformSpace.Completion.extension (finMatUpperLeftLin (A := A) 1)
              (X : CompactStabilization A)‖ ≤ ‖(X : CompactStabilization A)‖
          rw [UniformSpace.Completion.extension_coe hlip.uniformContinuous,
            UniformSpace.Completion.norm_coe]
          exact norm_finMat_toMatrix_le 1 X
      exact (NonUnitalStarAlgHom.norm_apply_le
        (CStarMatrix.toOneByOne (Fin 1) ℂ A).symm.toNonUnitalStarAlgHom _).trans h1
    have hleft : ∀ a : A, ρ1 (CompactStabilization.cornerToCompact A a) = a := fun a ↦ by
      have hlip : LipschitzWith 1 (finMatUpperLeftLin (A := A) 1) :=
        LipschitzWith.of_dist_le_mul fun U V ↦ by
          rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
          exact norm_finMat_toMatrix_le 1 (U - V)
      rw [CompactStabilization.cornerToCompact_apply, CompactStabilization.single]
      change (CStarMatrix.toOneByOne (Fin 1) ℂ A).symm
        (UniformSpace.Completion.extension (finMatUpperLeftLin (A := A) 1)
          (FinMat.single 0 0 a : CompactStabilization A)) = a
      rw [UniformSpace.Completion.extension_coe hlip.uniformContinuous]
      change ((FinMat.single 0 0 a).toMatrix 1) 0 0 = a
      simp [FinMat.toMatrix_apply, FinMat.single_toFinsupp]
    exact IsNuclearCStarAlgebra.of_ccp_retract
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom (CompactStabilization.cornerToCompact A)) ρ1
      (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _) hρ1_contr hleft
  · intro _
    have hdense : Dense (⋃ n : ℕ, Set.range (CompactStabilization.cornerMat A n)) := by
      refine Dense.mono ?_ (CompactStabilization.denseRange_ofFinMat A)
      rintro _ ⟨X, rfl⟩
      refine Set.mem_iUnion.mpr ⟨X.bound, X.toMatrix X.bound, ?_⟩
      change CompactStabilization.ofFinMat A (FinMat.ofMatrix X.bound (X.toMatrix X.bound)) =
        CompactStabilization.ofFinMat A X
      rw [FinMat.ofMatrix_toMatrix le_rfl]
    have hcorner_mono : ∀ {m k : ℕ} (hmk : m ≤ k),
        Set.range (CompactStabilization.cornerMat A m) ⊆
          Set.range (CompactStabilization.cornerMat A k) := by
      intro m k hmk
      rintro _ ⟨M, rfl⟩
      refine ⟨padZeroHom hmk A M, ?_⟩
      change CompactStabilization.ofFinMat A (FinMat.ofMatrix k (padZeroHom hmk A M)) =
        CompactStabilization.ofFinMat A (FinMat.ofMatrix m M)
      congr 1
      apply FinMat.ext; intro i j
      simp only [FinMat.ofMatrix_apply]
      by_cases h1 : i < m ∧ j < m
      · have h2 : i < k ∧ j < k := ⟨lt_of_lt_of_le h1.1 hmk, lt_of_lt_of_le h1.2 hmk⟩
        simp only [h1, h2]
        simp [padZeroHom_apply, h1.1, h1.2]
      · by_cases h2 : i < k ∧ j < k
        · simp only [h1, h2, ↓reduceDIte, padZeroHom_apply]
          by_cases hi : i < m
          · have hj : ¬ j < m := fun hj ↦ h1 ⟨hi, hj⟩
            simp [hi, hj]
          · simp [hi]
        · simp only [h1, h2, ↓reduceDIte]
    refine IsNuclearCStarAlgebra.of_dense_iUnion_ccp_retract
      (S := fun n : ℕ ↦ CStarMatrix (Fin n) (Fin n) A)
      (j := fun n ↦ CompactStabilization.cornerMat A n)
      (ρ := fun n ↦ compactUpperLeftCP (A := A) n)
      (fun n x ↦ by
        induction x using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_le (continuous_norm.comp UniformSpace.Completion.continuous_extension)
            continuous_norm
        | ih X =>
          have hlip : LipschitzWith 1 (finMatUpperLeftLin (A := A) n) :=
            LipschitzWith.of_dist_le_mul fun U V ↦ by
              rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
              exact norm_finMat_toMatrix_le n (U - V)
          change ‖UniformSpace.Completion.extension (finMatUpperLeftLin (A := A) n)
              (X : CompactStabilization A)‖ ≤ ‖(X : CompactStabilization A)‖
          rw [UniformSpace.Completion.extension_coe hlip.uniformContinuous,
            UniformSpace.Completion.norm_coe]
          exact norm_finMat_toMatrix_le n X)
      (fun n M ↦ by
        have hlip : LipschitzWith 1 (finMatUpperLeftLin (A := A) n) :=
          LipschitzWith.of_dist_le_mul fun U V ↦ by
            rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
            exact norm_finMat_toMatrix_le n (U - V)
        change UniformSpace.Completion.extension (finMatUpperLeftLin (A := A) n)
          ((FinMat.ofMatrix n M : FinMat A) : CompactStabilization A) = M
        rw [UniformSpace.Completion.extension_coe hlip.uniformContinuous]
        ext i j; simp [finMatUpperLeftLin, FinMat.toMatrix_apply, FinMat.ofMatrix_apply, i.2, j.2])
      (fun i₁ i₂ ↦ ⟨max i₁ i₂, hcorner_mono (le_max_left i₁ i₂), hcorner_mono (le_max_right i₁ i₂)⟩)
      hdense


/-- Canonical $*$-isomorphism $\mathcal{K} \otimes \mathrm{M}_n(A) \simeq_{\star a}
\mathcal{K} \otimes A$ for $n > 0$. -/
def compactStabilizationMatrixEquiv.{u} {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (n : ℕ) (hn : 0 < n) :
    CompactStabilization (CStarMatrix (Fin n) (Fin n) A) ≃⋆ₐ[ℂ] CompactStabilization A := by
  let eFlat (k : ℕ) :
      CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin n) (Fin n) A) ≃⋆ₐ[ℂ]
        CStarMatrix (Fin (k * n)) (Fin (k * n)) A :=
    (CStarMatrix.blockNonUnitalStarAlgEquiv (m := Fin k) (n := Fin n) (A := A)).trans
      (CStarMatrix.reindexₐ ℂ A (finProdFinEquiv (m := k) (n := n)))
  let fwdFun (X : FinMat (CStarMatrix (Fin n) (Fin n) A)) : FinMat A :=
    FinMat.ofMatrix (X.bound * n) (eFlat X.bound (X.toMatrix X.bound))
  have hfwd_eq (X : FinMat (CStarMatrix (Fin n) (Fin n) A)) {k : ℕ} (hk : X.bound ≤ k) :
      fwdFun X = FinMat.ofMatrix (k * n) (eFlat k (X.toMatrix k)) := by
    apply FinMat.ext
    intro i j
    simp only [fwdFun, FinMat.ofMatrix_apply]
    by_cases h1 : i < X.bound * n ∧ j < X.bound * n
    · have h2 : i < k * n ∧ j < k * n :=
        ⟨lt_of_lt_of_le h1.1 (Nat.mul_le_mul_right n hk),
         lt_of_lt_of_le h1.2 (Nat.mul_le_mul_right n hk)⟩
      simp only [h1, h2]; rfl
    · by_cases h2 : i < k * n ∧ j < k * n
      · simp only [h1, h2, ↓reduceDIte]
        have hnot : ¬ (i / n < X.bound ∧ j / n < X.bound) := fun hlt ↦
          h1 ⟨(Nat.div_lt_iff_lt_mul hn).mp hlt.1, (Nat.div_lt_iff_lt_mul hn).mp hlt.2⟩
        have h0 : X.toFinsupp (i / n, j / n) = 0 := FinMat.eq_zero_of_bound_le le_rfl hnot
        change (0 : A) = X.toFinsupp (i / n, j / n) ⟨i % n, Nat.mod_lt i hn⟩
          ⟨j % n, Nat.mod_lt j hn⟩
        rw [h0]; rfl
      · simp only [h1, h2, ↓reduceDIte]
  let fwdFin : FinMat (CStarMatrix (Fin n) (Fin n) A) →⋆ₙₐ[ℂ] FinMat A :=
    { toFun := fwdFun
      map_zero' := by
        rw [hfwd_eq 0 (Nat.zero_le 0), FinMat.toMatrix_zero, map_zero]
        exact (FinMat.ofMatrixHom (0 * n) A).map_zero
      map_smul' c X := by
        rw [hfwd_eq (c • X) (FinMat.bound_smul_le c X), FinMat.toMatrix_smul, map_smul]
        exact (FinMat.ofMatrixHom (X.bound * n) A).map_smul c _
      map_add' X Y := by
        let k := max X.bound Y.bound
        rw [hfwd_eq (X + Y) (FinMat.bound_add_le X Y), hfwd_eq X (le_max_left _ _),
          hfwd_eq Y (le_max_right _ _), FinMat.toMatrix_add, map_add]
        exact (FinMat.ofMatrixHom (k * n) A).map_add _ _
      map_star' X := by
        rw [hfwd_eq (star X) (FinMat.bound_star X), FinMat.toMatrix_star, map_star]
        exact map_star (FinMat.ofMatrixHom (X.bound * n) A) _
      map_mul' X Y := by
        let k := max X.bound Y.bound
        rw [hfwd_eq (X * Y) (FinMat.bound_mul_le X Y), hfwd_eq X (le_max_left _ _),
          hfwd_eq Y (le_max_right _ _),
          FinMat.toMatrix_mul (le_max_left _ _) (le_max_right _ _), map_mul]
        exact (FinMat.ofMatrixHom (k * n) A).map_mul _ _ }
  let bwdFun (Y : FinMat A) : FinMat (CStarMatrix (Fin n) (Fin n) A) :=
    FinMat.ofMatrix (Y.bound + 1) ((eFlat (Y.bound + 1)).symm (Y.toMatrix ((Y.bound + 1) * n)))
  have hbwd_eq (Y : FinMat A) {k : ℕ} (hk : Y.bound ≤ k * n) :
      bwdFun Y = FinMat.ofMatrix k ((eFlat k).symm (Y.toMatrix (k * n))) := by
    apply FinMat.ext
    intro i j
    simp only [bwdFun, FinMat.ofMatrix_apply]
    ext r s
    by_cases h1 : i < Y.bound + 1 ∧ j < Y.bound + 1 <;> by_cases h2 : i < k ∧ j < k
    · simp only [h1, h2]; rfl
    · simp only [h1, h2, ↓reduceDIte]
      change Y.toFinsupp (r.1 + n * i, s.1 + n * j) = 0
      have hnot : ¬ (r.1 + n * i < Y.bound ∧ s.1 + n * j < Y.bound) := fun hlt ↦ by
        have hi : i < k := by
          by_contra hik; push Not at hik
          have : k * n ≤ r.1 + n * i := by nlinarith
          omega
        have hj : j < k := by
          by_contra hjk; push Not at hjk
          have : k * n ≤ s.1 + n * j := by nlinarith
          omega
        exact h2 ⟨hi, hj⟩
      exact FinMat.eq_zero_of_bound_le le_rfl hnot
    · simp only [h1, h2, ↓reduceDIte]
      change (0 : A) = Y.toFinsupp (r.1 + n * i, s.1 + n * j)
      have hnot : ¬ (r.1 + n * i < Y.bound ∧ s.1 + n * j < Y.bound) := fun hlt ↦ by
        have hi : i < Y.bound + 1 := by nlinarith
        have hj : j < Y.bound + 1 := by nlinarith
        exact h1 ⟨hi, hj⟩
      exact (FinMat.eq_zero_of_bound_le le_rfl hnot).symm
    · simp only [h1, h2, ↓reduceDIte]
  let bwdFin : FinMat A →⋆ₙₐ[ℂ] FinMat (CStarMatrix (Fin n) (Fin n) A) :=
    { toFun := bwdFun
      map_zero' := by
        rw [hbwd_eq 0 (k := 0) (by simp [FinMat.bound_zero]), FinMat.toMatrix_zero, map_zero]
        exact (FinMat.ofMatrixHom 0 _).map_zero
      map_smul' c Y := by
        have hk : (c • Y).bound ≤ (Y.bound + 1) * n :=
          (FinMat.bound_smul_le c Y).trans
            ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hn))
        rw [hbwd_eq (c • Y) hk, FinMat.toMatrix_smul, map_smul]
        exact (FinMat.ofMatrixHom (Y.bound + 1) _).map_smul c _
      map_add' Y₁ Y₂ := by
        let k := max Y₁.bound Y₂.bound + 1
        have h1 : Y₁.bound ≤ k * n :=
          (le_max_left Y₁.bound Y₂.bound).trans
            ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right k hn))
        have h2 : Y₂.bound ≤ k * n :=
          (le_max_right Y₁.bound Y₂.bound).trans
            ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right k hn))
        have h12 : (Y₁ + Y₂).bound ≤ k * n :=
          (FinMat.bound_add_le Y₁ Y₂).trans
            ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right k hn))
        rw [hbwd_eq (Y₁ + Y₂) h12, hbwd_eq Y₁ h1, hbwd_eq Y₂ h2, FinMat.toMatrix_add, map_add]
        exact (FinMat.ofMatrixHom k _).map_add _ _
      map_star' Y := by
        have hk : (star Y).bound ≤ (Y.bound + 1) * n :=
          (FinMat.bound_star Y).trans
            ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hn))
        rw [hbwd_eq (star Y) hk, FinMat.toMatrix_star, map_star]
        exact map_star (FinMat.ofMatrixHom (Y.bound + 1) _) _
      map_mul' Y₁ Y₂ := by
        let k := max Y₁.bound Y₂.bound + 1
        have h1 : Y₁.bound ≤ k * n :=
          (le_max_left Y₁.bound Y₂.bound).trans
            ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right k hn))
        have h2 : Y₂.bound ≤ k * n :=
          (le_max_right Y₁.bound Y₂.bound).trans
            ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right k hn))
        have h12 : (Y₁ * Y₂).bound ≤ k * n :=
          (FinMat.bound_mul_le Y₁ Y₂).trans
            ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right k hn))
        rw [hbwd_eq (Y₁ * Y₂) h12, hbwd_eq Y₁ h1, hbwd_eq Y₂ h2, FinMat.toMatrix_mul h1 h2,
          map_mul]
        exact (FinMat.ofMatrixHom k _).map_mul _ _ }
  have hbwd_fwd (X : FinMat (CStarMatrix (Fin n) (Fin n) A)) : bwdFin (fwdFin X) = X := by
    have hbd : (fwdFin X).bound ≤ X.bound * n := FinMat.bound_ofMatrix_le _ _
    change bwdFun (fwdFun X) = X
    rw [hbwd_eq (fwdFun X) hbd]
    simp only [fwdFun, FinMat.toMatrix_ofMatrix, StarAlgEquiv.symm_apply_apply]
    exact FinMat.ofMatrix_toMatrix le_rfl
  have hfwd_bwd (Y : FinMat A) : fwdFin (bwdFin Y) = Y := by
    have hbd : (bwdFin Y).bound ≤ Y.bound + 1 := FinMat.bound_ofMatrix_le _ _
    change fwdFun (bwdFun Y) = Y
    rw [hfwd_eq (bwdFun Y) hbd]
    simp only [bwdFun, FinMat.toMatrix_ofMatrix, StarAlgEquiv.apply_symm_apply]
    exact FinMat.ofMatrix_toMatrix ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hn))
  let fwd := CompactStabilization.lift ((CompactStabilization.ofFinMat A).comp fwdFin)
  let bwd := CompactStabilization.lift
    ((CompactStabilization.ofFinMat (CStarMatrix (Fin n) (Fin n) A)).comp bwdFin)
  have hbf : bwd.comp fwd = NonUnitalStarAlgHom.id ℂ _ := by
    refine CompactStabilization.ext_hom fun i j a ↦ ?_
    change bwd (fwd (CompactStabilization.ofFinMat _ (FinMat.single i j a))) =
      CompactStabilization.ofFinMat _ (FinMat.single i j a)
    simp only [fwd, bwd, CompactStabilization.lift_ofFinMat, NonUnitalStarAlgHom.comp_apply,
      hbwd_fwd]
  have hfb : fwd.comp bwd = NonUnitalStarAlgHom.id ℂ _ := by
    refine CompactStabilization.ext_hom fun i j a ↦ ?_
    change fwd (bwd (CompactStabilization.ofFinMat _ (FinMat.single i j a))) =
      CompactStabilization.ofFinMat _ (FinMat.single i j a)
    simp only [fwd, bwd, CompactStabilization.lift_ofFinMat, NonUnitalStarAlgHom.comp_apply,
      hfwd_bwd]
  exact
    { toFun := fwd
      invFun := bwd
      left_inv x := DFunLike.congr_fun hbf x
      right_inv y := DFunLike.congr_fun hfb y
      map_mul' := fwd.map_mul
      map_add' := fwd.map_add
      map_smul' := fwd.map_smul
      map_star' := map_star fwd }


end SpectralNuclearity

end CStarAlgebra
