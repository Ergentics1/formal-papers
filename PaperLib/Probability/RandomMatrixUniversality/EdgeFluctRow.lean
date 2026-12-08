module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeMinorRes

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Integration

/-!
# Row-Fluctuation Schur Formula and Minor Stability (`EdgeFluctRow`)

Establishes the explicit Schur representation and minor-stability bounds for row fluctuations of
inverse diagonal minor resolvents in the block-sparse generalized Wigner ensemble
`EdgeEnsembleHyp`:

* `rowCondExp_inv_minorRes_eq`: explicit Schur formula for
  `rowCondExp E i (fun g' ↦ (gMinRes E g' z V i i)⁻¹)` when `i ∉ blockVerts E.T` and `i ∉ V`.
* `norm_rowFluct_inv_minorRes_le`: stability bound lifting bounds on
  `rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹)` to minors `gMinRes E g' z V` for
  `V ⊆ (blockVerts E.T)ᶜ` with `V.card ≤ K`, uniformly across
  `{z : ℂ | 3 / 2 ≤ z.re ∧ 0 < z.im ≤ 2}`.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability Filter
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

noncomputable section

/-! ### Section 1: Explicit Schur Formula and Minor Stability for `rowFluct` -/

/-- Integrability of a finite sum of complex-valued integrable functions. -/
private theorem integrable_finset_sum_complex {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Linearity of the Bochner integral over finite sums of complex-valued integrable functions. -/
private theorem integral_finset_sum_complex {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hft : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hint_t : Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := integrable_finset_sum_complex t hft
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a t)) hint_t, ih hft, Finset.sum_insert ha]

/-- Explicit Schur formula for `rowCondExp E i (fun g ↦ (gMinRes E g z V i i)⁻¹)` when
`i ∉ blockVerts E.T` and `i ∉ V`. -/
theorem rowCondExp_inv_minorRes_eq {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : z.im ≠ 0)
    {V : Finset (Fin N)} {i : Fin N} (hiB : i ∉ blockVerts E.T) (hiV : i ∉ V)
    (g : Fin N × Fin N → ℝ) :
    rowCondExp E i (fun g' ↦ (gMinRes E g' z V i i)⁻¹) g =
      E.M₂ i i - z -
        ∑ k ∈ (insert i V)ᶜ,
          (((∫ x, x ^ 2 ∂(E.ν (i, k))) + ∫ x, x ^ 2 ∂(E.ν (k, i)) : ℝ) : ℂ) *
            gMinRes E g z (insert i V) k k -
        ∑ k ∈ (insert i V)ᶜ, ∑ l ∈ (insert i V)ᶜ,
          E.M₂ i k * gMinRes E g z (insert i V) k l * E.M₂ l i := by
  let _ := E.hν_prob
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ) (· ∈ vertexCoords i)
  let P₁ := Measure.pi (fun p : {p // p ∈ vertexCoords i} ↦ E.ν p.1)
  have hB_row (k : Fin N) : E.B i k = 0 :=
    E.hB_supp i k (notMem_blockCoords_of_notMem_blockVerts hiB)
  have hB_col (l : Fin N) : E.B l i = 0 :=
    E.hB_supp l i (notMem_blockCoords_of_notMem_blockVerts_right hiB)
  have hschur_pt (g' : Fin N × Fin N → ℝ) :
      (gMinRes E g' z V i i)⁻¹ =
        hermOfCoord g' i i + E.M₂ i i - z -
          ∑ k ∈ (insert i V)ᶜ, ∑ l ∈ (insert i V)ᶜ,
            (hermOfCoord g' i k + E.M₂ i k) * gMinRes E g' z (insert i V) k l *
              (hermOfCoord g' l i + E.M₂ l i) := by
    let A_V : Matrix {k // k ∉ V} {k // k ∉ V} ℂ :=
      (E.mat g').submatrix Subtype.val Subtype.val
    have hA_V : A_V.IsHermitian := (E.isHermitian_mat g').submatrix Subtype.val
    let Ci : Finset {k // k ∉ V} := {⟨i, hiV⟩}
    let i_sub : {a : {k // k ∉ V} // a ∈ Ci} := ⟨⟨i, hiV⟩, Finset.mem_singleton_self _⟩
    have huniq : ∀ a : {a : {k // k ∉ V} // a ∈ Ci}, a = i_sub := fun a ↦
      Subtype.ext (Finset.mem_singleton.mp a.2)
    have hinv_1x1 : (((A_V - z • 1)⁻¹.submatrix (Subtype.val : {a // a ∈ Ci} → {k // k ∉ V})
        Subtype.val)⁻¹) i_sub i_sub = (gMinRes E g' z V i i)⁻¹ := by
      have hu := (Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_submatrix_inv_sub_smul_one hA_V hz Ci)
      have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv _ hu) i_sub) i_sub
      rw [Matrix.mul_apply, Finset.sum_eq_single i_sub (fun b _ hb ↦ (hb (huniq b)).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim)] at hmul
      simp only [Matrix.one_apply_eq, Matrix.submatrix_apply, i_sub] at hmul
      rw [minorRes_of_notMem E g' z hiV hiV]
      exact eq_inv_of_mul_eq_one_right hmul
    have hblk := congrFun (congrFun (block_schur_inv_eq hA_V hz Ci) i_sub) i_sub
    rw [hinv_1x1] at hblk
    let eqv : {u : {k // k ∉ V} // u ∉ Ci} ≃ {k // k ∉ insert i V} :=
      { toFun := fun u ↦ ⟨u.1.1, by
          intro hm; rcases Finset.mem_insert.mp hm with h1 | hV
          · exact u.2 (Finset.mem_singleton.mpr (Subtype.ext h1))
          · exact u.1.2 hV⟩
        invFun := fun k ↦ ⟨⟨k.1, fun hV ↦ k.2 (Finset.mem_insert_of_mem hV)⟩, by
          intro hm
          have h1 : k.1 = i := congrArg Subtype.val (Finset.mem_singleton.mp hm)
          exact k.2 (Finset.mem_insert.mpr (Or.inl h1))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsub_eq : (A_V.submatrix (Subtype.val : {u // u ∉ Ci} → {k // k ∉ V})
        (Subtype.val : {u // u ∉ Ci} → {k // k ∉ V}) - z • 1)⁻¹ =
        (((E.mat g').submatrix (Subtype.val : {k // k ∉ insert i V} → Fin N)
          (Subtype.val : {k // k ∉ insert i V} → Fin N) - z • 1)⁻¹).submatrix eqv eqv := by
      have hmat : A_V.submatrix (Subtype.val : {u // u ∉ Ci} → {k // k ∉ V})
          (Subtype.val : {u // u ∉ Ci} → {k // k ∉ V}) - z • 1 =
          ((E.mat g').submatrix (Subtype.val : {k // k ∉ insert i V} → Fin N)
            (Subtype.val : {k // k ∉ insert i V} → Fin N) - z • 1).submatrix eqv eqv := by
        ext a b
        simp [A_V, eqv, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Subtype.ext_iff]
      rw [hmat, Matrix.inv_submatrix_equiv]
    rw [hblk, Matrix.sub_apply, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.mul_apply, hsub_eq]
    have hmat_ii : A_V ⟨i, hiV⟩ ⟨i, hiV⟩ = hermOfCoord g' i i + E.M₂ i i := by
      simp [A_V, hB_row i]
    rw [show A_V i_sub.1 i_sub.1 = hermOfCoord g' i i + E.M₂ i i from hmat_ii]
    congr 1
    simp_rw [Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_coe_sort (insert i V)ᶜ]
    refine Finset.sum_bij (fun k _ ↦ ⟨(eqv k).1, Finset.mem_compl.mpr (eqv k).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ _ k₂ _ h ↦ eqv.injective (Subtype.ext (Subtype.mk.inj h)))
      (fun y _ ↦ ⟨eqv.symm ⟨y.1, Finset.mem_compl.mp y.2⟩, Finset.mem_univ _, by simp⟩)
      fun k _ ↦ ?_
    rw [← Finset.sum_coe_sort (insert i V)ᶜ]
    refine Finset.sum_bij (fun l _ ↦ ⟨(eqv l).1, Finset.mem_compl.mpr (eqv l).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun l₁ _ l₂ _ h ↦ eqv.injective (Subtype.ext (Subtype.mk.inj h)))
      (fun y _ ↦ ⟨eqv.symm ⟨y.1, Finset.mem_compl.mp y.2⟩, Finset.mem_univ _, by simp⟩)
      fun l _ ↦ ?_
    have hk_eq : A_V i_sub.1 k.1 = hermOfCoord g' i (eqv k).1 + E.M₂ i (eqv k).1 := by
      simp [A_V, i_sub, hB_row, eqv]
    have hl_eq : A_V l.1 i_sub.1 = hermOfCoord g' (eqv l).1 i + E.M₂ (eqv l).1 i := by
      simp [A_V, i_sub, hB_col, eqv]
    rw [hk_eq, hl_eq, minorRes_of_notMem E g' z (eqv k).2 (eqv l).2]
  have hR_const (k l : Fin N) (g₁ : {p // p ∈ vertexCoords i} → ℝ) :
      gMinRes E (e.symm (g₁, (e g).2)) z (insert i V) k l =
        gMinRes E g z (insert i V) k l :=
    (indepOfVertex_def i _).mp (indepOfVertex_minorRes E z (Finset.mem_insert_self i V) k l)
      _ _ fun p hp ↦ by
        simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
          MeasurableEquiv.piEquivPiSubtypeProd_apply, hp]
  have hp_mem (p : Fin N × Fin N) (hp : p ∈ vertexCoords i) :
      Integrable (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦ g₁ ⟨p, hp⟩) P₁ ∧
      (∫ g₁, g₁ ⟨p, hp⟩ ∂P₁ = 0) ∧
      Integrable (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦ g₁ ⟨p, hp⟩ ^ 2) P₁ ∧
      (∫ g₁, g₁ ⟨p, hp⟩ ^ 2 ∂P₁ = ∫ x, x ^ 2 ∂(E.ν p)) := by
    have hmp := measurePreserving_eval (fun q : {q // q ∈ vertexCoords i} ↦ E.ν q.1) ⟨p, hp⟩
    have hp_notB : p ∉ blockCoords E.T := by
      rcases (mem_vertexCoords_iff i p).mp hp with h1 | h2
      · rw [← Prod.eta p, h1]; exact notMem_blockCoords_of_notMem_blockVerts hiB
      · rw [← Prod.eta p, h2]; exact notMem_blockCoords_of_notMem_blockVerts_right hiB
    have hbdd : ∀ᵐ x ∂(E.ν p), |x| ≤ 2 * stage2Cutoff N ε p := E.hν_bdd p hp_notB
    have hint1 : Integrable (id : ℝ → ℝ) (E.ν p) :=
      Integrable.of_bound aestronglyMeasurable_id (2 * stage2Cutoff N ε p)
        (hbdd.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
    have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (E.ν p) :=
      Integrable.of_bound (measurable_id.pow_const 2).aestronglyMeasurable
        ((2 * stage2Cutoff N ε p) ^ 2)
        (hbdd.mono fun _ hx ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
    refine ⟨hmp.integrable_comp_of_integrable hint1, ?_,
      hmp.integrable_comp_of_integrable hint2, ?_⟩
    · rw [← E.hν_zero p, ← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable (by fun_prop)]
    · rw [← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable (by fun_prop)]
  have hX_int (k : Fin N) :
      Integrable (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦
        hermOfCoord (e.symm (g₁, (e g).2)) i k) P₁ ∧
      ∫ g₁, hermOfCoord (e.symm (g₁, (e g).2)) i k ∂P₁ = 0 := by
    have h1 : (i, k) ∈ vertexCoords i := (mem_vertexCoords_iff i _).mpr (Or.inl rfl)
    have h2 : (k, i) ∈ vertexCoords i := (mem_vertexCoords_iff i _).mpr (Or.inr rfl)
    have hm1 := hp_mem (i, k) h1
    have hm2 := hp_mem (k, i) h2
    have h1c : Integrable (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦ (g₁ ⟨(i, k), h1⟩ : ℂ)) P₁ :=
      hm1.1.ofReal
    have h2c : Integrable (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦ (g₁ ⟨(k, i), h2⟩ : ℂ)) P₁ :=
      hm2.1.ofReal
    have hfun : (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦
        hermOfCoord (e.symm (g₁, (e g).2)) i k) =
        if i < k then fun g₁ ↦ (g₁ ⟨(i, k), h1⟩ : ℂ) + I * (g₁ ⟨(k, i), h2⟩ : ℂ)
        else if i = k then fun g₁ ↦ (g₁ ⟨(i, k), h1⟩ : ℂ)
        else fun g₁ ↦ (g₁ ⟨(k, i), h2⟩ : ℂ) - I * (g₁ ⟨(i, k), h1⟩ : ℂ) := by
      ext g₁; rw [hermOfCoord_def]
      by_cases hlt : i < k
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        apply Complex.ext <;> simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, h1, h2]
      · by_cases heq : i = k
        · subst heq; rw [ite_eq_right hlt, ite_eq_left rfl, ite_eq_right hlt, ite_eq_left rfl]
          apply Complex.ext <;> simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, h1]
        · rw [ite_eq_right hlt, ite_eq_right heq, ite_eq_right hlt, ite_eq_right heq]
          apply Complex.ext <;> simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, h1, h2]
    rw [hfun]
    have hi1_eq : ∫ g₁, (g₁ ⟨(i, k), h1⟩ : ℂ) ∂P₁ = 0 := by
      simpa [hm1.2.1] using Complex.ofRealCLM.integral_comp_comm hm1.1
    have hi2_eq : ∫ g₁, (g₁ ⟨(k, i), h2⟩ : ℂ) ∂P₁ = 0 := by
      simpa [hm2.2.1] using Complex.ofRealCLM.integral_comp_comm hm2.1
    split_ifs
    · refine ⟨h1c.add (h2c.const_mul I), ?_⟩
      rw [integral_add h1c (h2c.const_mul I), integral_const_mul, hi1_eq, hi2_eq]; simp
    · refine ⟨h1c, hi1_eq⟩
    · refine ⟨h2c.sub (h1c.const_mul I), ?_⟩
      rw [integral_sub h2c (h1c.const_mul I), integral_const_mul, hi1_eq, hi2_eq]; simp
  have hX_prod (k l : Fin N) (hk : k ≠ i) (hl : l ≠ i) :
      Integrable (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦
        hermOfCoord (e.symm (g₁, (e g).2)) i k * hermOfCoord (e.symm (g₁, (e g).2)) l i) P₁ ∧
      ∫ g₁, hermOfCoord (e.symm (g₁, (e g).2)) i k * hermOfCoord (e.symm (g₁, (e g).2)) l i ∂P₁ =
        if k = l then (((∫ x, x ^ 2 ∂(E.ν (i, k))) + ∫ x, x ^ 2 ∂(E.ν (k, i)) : ℝ) : ℂ) else 0 := by
    have hli (g₁ : {q // q ∈ vertexCoords i} → ℝ) :
        hermOfCoord (e.symm (g₁, (e g).2)) l i = star (hermOfCoord (e.symm (g₁, (e g).2)) i l) := by
      have hH := congrFun (congrFun (isHermitian_hermOfCoord (e.symm (g₁, (e g).2))).eq i) l
      rw [Matrix.conjTranspose_apply] at hH
      have hst := congrArg star hH
      simpa using hst
    simp_rw [hli]
    have h1k : (i, k) ∈ vertexCoords i := (mem_vertexCoords_iff i _).mpr (Or.inl rfl)
    have h2k : (k, i) ∈ vertexCoords i := (mem_vertexCoords_iff i _).mpr (Or.inr rfl)
    have h1l : (i, l) ∈ vertexCoords i := (mem_vertexCoords_iff i _).mpr (Or.inl rfl)
    have h2l : (l, i) ∈ vertexCoords i := (mem_vertexCoords_iff i _).mpr (Or.inr rfl)
    have hpi : iIndepFun (fun (q : {q // q ∈ vertexCoords i}) (g₁ : {q // q ∈ vertexCoords i} → ℝ) ↦
        g₁ q) P₁ := iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    by_cases hkl : k = l
    · subst hkl
      have hhm1 := hp_mem (i, k) h1k
      have hhm2 := hp_mem (k, i) h2k
      have hmul_eq (g₁ : {q // q ∈ vertexCoords i} → ℝ) :
          hermOfCoord (e.symm (g₁, (e g).2)) i k * star (hermOfCoord (e.symm (g₁, (e g).2)) i k) =
            ((g₁ ⟨(i, k), h1k⟩ ^ 2 + g₁ ⟨(k, i), h2k⟩ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hermOfCoord_def]
        have hm1 : e.symm (g₁, (e g).2) (i, k) = g₁ ⟨(i, k), h1k⟩ := by
          simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, h1k]
        have hm2 : e.symm (g₁, (e g).2) (k, i) = g₁ ⟨(k, i), h2k⟩ := by
          simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, h2k]
        by_cases hlt : i < k
        · rw [ite_eq_left hlt, hm1, hm2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [sq]
        · rw [ite_eq_right hlt, ite_eq_right hk.symm, hm1, hm2, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply]
          simp [sq]; ring
      simp_rw [hmul_eq]; simp only [ite_true]
      refine ⟨(hhm1.2.2.1.add hhm2.2.2.1).ofReal, ?_⟩
      have hsum_r := Complex.ofRealCLM.integral_comp_comm (hhm1.2.2.1.add hhm2.2.2.1)
      have hadd_r := integral_add hhm1.2.2.1 hhm2.2.2.1
      simpa only [Pi.add_apply, Complex.ofRealCLM_apply, hadd_r, hhm1.2.2.2, hhm2.2.2.2]
        using hsum_r
    · simp only [ite_eq_right hkl]
      let Sk : Finset {q // q ∈ vertexCoords i} := {⟨(i, k), h1k⟩, ⟨(k, i), h2k⟩}
      let Sl : Finset {q // q ∈ vertexCoords i} := {⟨(i, l), h1l⟩, ⟨(l, i), h2l⟩}
      have hdisj : Disjoint Sk Sl := by
        rw [Finset.disjoint_left]; intro q hqk hql
        simp only [Sk, Sl, Finset.mem_insert, Finset.mem_singleton] at hqk hql
        rcases hqk with rfl | rfl <;> rcases hql with h | h
        · exact hkl (Prod.mk.inj (Subtype.mk.inj h)).2
        · exact hk (Prod.mk.inj (Subtype.mk.inj h)).2
        · exact hl (Prod.mk.inj (Subtype.mk.inj h)).2.symm
        · exact hkl (Prod.mk.inj (Subtype.mk.inj h)).1
      have hindep : IndepFun
          (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦ hermOfCoord (e.symm (g₁, (e g).2)) i k)
          (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦
            star (hermOfCoord (e.symm (g₁, (e g).2)) i l)) P₁ := by
        have hind_fin := hpi.indepFun_finset Sk Sl hdisj (fun q ↦ measurable_pi_apply q)
        let φk (u : Sk → ℝ) : ℂ :=
          if i < k then
            (u ⟨⟨(i, k), h1k⟩, by simp [Sk]⟩ : ℂ) + I * (u ⟨⟨(k, i), h2k⟩, by simp [Sk]⟩ : ℂ)
          else (u ⟨⟨(k, i), h2k⟩, by simp [Sk]⟩ : ℂ) - I * (u ⟨⟨(i, k), h1k⟩, by simp [Sk]⟩ : ℂ)
        let φl (u : Sl → ℝ) : ℂ :=
          star (if i < l then
            (u ⟨⟨(i, l), h1l⟩, by simp [Sl]⟩ : ℂ) + I * (u ⟨⟨(l, i), h2l⟩, by simp [Sl]⟩ : ℂ)
          else (u ⟨⟨(l, i), h2l⟩, by simp [Sl]⟩ : ℂ) - I * (u ⟨⟨(i, l), h1l⟩, by simp [Sl]⟩ : ℂ))
        have hφk_m : Measurable φk := by
          dsimp only [φk]; split_ifs
          · exact (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)).add
              (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
                (measurable_pi_apply _)))
          · exact (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)).sub
              (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
                (measurable_pi_apply _)))
        have hφl_m : Measurable φl := by
          refine continuous_star.measurable.comp ?_
          split_ifs
          · exact (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)).add
              (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
                (measurable_pi_apply _)))
          · exact (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)).sub
              (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
                (measurable_pi_apply _)))
        refine (hind_fin.comp hφk_m hφl_m).congr (.of_forall fun g₁ ↦ ?_) (.of_forall fun g₁ ↦ ?_)
        · dsimp only [Function.comp_def, φk]; rw [hermOfCoord_def]
          by_cases hlt : i < k
          · rw [ite_eq_left hlt, ite_eq_left hlt]
            apply Complex.ext <;>
              simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, h1k, h2k]
          · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right hk.symm]
            apply Complex.ext <;>
              simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, h1k, h2k]
        · dsimp only [Function.comp_def, φl]; congr 1; rw [hermOfCoord_def]
          by_cases hlt : i < l
          · rw [ite_eq_left hlt, ite_eq_left hlt]
            apply Complex.ext <;>
              simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, h1l, h2l]
          · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right hl.symm]
            apply Complex.ext <;>
              simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, h1l, h2l]
      have hXi := (hX_int k).1
      have hXl : Integrable (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦
          star (hermOfCoord (e.symm (g₁, (e g).2)) i l)) P₁ :=
        Complex.conjCLE.toContinuousLinearMap.integrable_comp (hX_int l).1
      refine ⟨hindep.integrable_mul hXi hXl, ?_⟩
      rw [hindep.integral_fun_mul_eq_mul_integral hXi.aestronglyMeasurable hXl.aestronglyMeasurable,
        (hX_int k).2, zero_mul]
  rw [rowCondExp_def]
  change ∫ g₁, (gMinRes E (e.symm (g₁, (e g).2)) z V i i)⁻¹ ∂P₁ = _
  simp_rw [hschur_pt, hR_const]
  have hterm_int (k l : Fin N) (hk : k ∈ (insert i V)ᶜ) (hl : l ∈ (insert i V)ᶜ) :
      Integrable (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦
        (hermOfCoord (e.symm (g₁, (e g).2)) i k + E.M₂ i k) *
          gMinRes E g z (insert i V) k l *
          (hermOfCoord (e.symm (g₁, (e g).2)) l i + E.M₂ l i)) P₁ ∧
      ∫ g₁, (hermOfCoord (e.symm (g₁, (e g).2)) i k + E.M₂ i k) *
          gMinRes E g z (insert i V) k l *
          (hermOfCoord (e.symm (g₁, (e g).2)) l i + E.M₂ l i) ∂P₁ =
        (if k = l then (((∫ x, x ^ 2 ∂(E.ν (i, k))) + ∫ x, x ^ 2 ∂(E.ν (k, i)) : ℝ) : ℂ) *
          gMinRes E g z (insert i V) k k else 0) +
        E.M₂ i k * gMinRes E g z (insert i V) k l * E.M₂ l i := by
    have hk_ne : k ≠ i := fun h ↦ Finset.mem_compl.mp hk (h ▸ Finset.mem_insert_self i V)
    have hl_ne : l ≠ i := fun h ↦ Finset.mem_compl.mp hl (h ▸ Finset.mem_insert_self i V)
    set Rkl := gMinRes E g z (insert i V) k l
    have hexp (g₁ : {q // q ∈ vertexCoords i} → ℝ) :
        (hermOfCoord (e.symm (g₁, (e g).2)) i k + E.M₂ i k) * Rkl *
          (hermOfCoord (e.symm (g₁, (e g).2)) l i + E.M₂ l i) =
        Rkl * (hermOfCoord (e.symm (g₁, (e g).2)) i k * hermOfCoord (e.symm (g₁, (e g).2)) l i) +
        (Rkl * E.M₂ l i) * hermOfCoord (e.symm (g₁, (e g).2)) i k +
        (E.M₂ i k * Rkl) * hermOfCoord (e.symm (g₁, (e g).2)) l i +
        (E.M₂ i k * Rkl * E.M₂ l i) := by ring
    simp_rw [hexp]
    have hli_int : Integrable (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦
        hermOfCoord (e.symm (g₁, (e g).2)) l i) P₁ ∧
        ∫ g₁, hermOfCoord (e.symm (g₁, (e g).2)) l i ∂P₁ = 0 := by
      have hli (g₁ : {q // q ∈ vertexCoords i} → ℝ) :
          hermOfCoord (e.symm (g₁, (e g).2)) l i =
            star (hermOfCoord (e.symm (g₁, (e g).2)) i l) := by
        have hH := congrFun (congrFun (isHermitian_hermOfCoord (e.symm (g₁, (e g).2))).eq i) l
        rw [Matrix.conjTranspose_apply] at hH
        have hst := congrArg star hH; simpa using hst
      simp_rw [hli]
      refine ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp (hX_int l).1, ?_⟩
      simp only [Complex.star_def, integral_conj, (hX_int l).2, map_zero]
    have hp := hX_prod k l hk_ne hl_ne
    have hi1 : Integrable (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦
        Rkl * (hermOfCoord (e.symm (g₁, (e g).2)) i k *
          hermOfCoord (e.symm (g₁, (e g).2)) l i)) P₁ := hp.1.const_mul Rkl
    have hi2 : Integrable (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦
        (Rkl * E.M₂ l i) * hermOfCoord (e.symm (g₁, (e g).2)) i k) P₁ :=
      (hX_int k).1.const_mul (Rkl * E.M₂ l i)
    have hi3 : Integrable (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦
        (E.M₂ i k * Rkl) * hermOfCoord (e.symm (g₁, (e g).2)) l i) P₁ :=
      hli_int.1.const_mul (E.M₂ i k * Rkl)
    have hi4 : Integrable (fun _ : {q // q ∈ vertexCoords i} → ℝ ↦
        E.M₂ i k * Rkl * E.M₂ l i) P₁ := integrable_const _
    have hi12 : Integrable (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦
        Rkl * (hermOfCoord (e.symm (g₁, (e g).2)) i k *
          hermOfCoord (e.symm (g₁, (e g).2)) l i) +
        (Rkl * E.M₂ l i) * hermOfCoord (e.symm (g₁, (e g).2)) i k) P₁ := hi1.add hi2
    have hi123 : Integrable (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦
        Rkl * (hermOfCoord (e.symm (g₁, (e g).2)) i k *
          hermOfCoord (e.symm (g₁, (e g).2)) l i) +
        (Rkl * E.M₂ l i) * hermOfCoord (e.symm (g₁, (e g).2)) i k +
        (E.M₂ i k * Rkl) * hermOfCoord (e.symm (g₁, (e g).2)) l i) P₁ := hi12.add hi3
    refine ⟨hi123.add hi4, ?_⟩
    rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, hp.2, (hX_int k).2, hli_int.2]
    simp only [mul_zero, add_zero]
    congr 1; split_ifs with hkl
    · subst hkl; ring
    · simp
  have hsum_int : Integrable (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦
      ∑ k ∈ (insert i V)ᶜ, ∑ l ∈ (insert i V)ᶜ,
        (hermOfCoord (e.symm (g₁, (e g).2)) i k + E.M₂ i k) *
          gMinRes E g z (insert i V) k l *
          (hermOfCoord (e.symm (g₁, (e g).2)) l i + E.M₂ l i)) P₁ :=
    integrable_finset_sum_complex _ fun k hk ↦
      integrable_finset_sum_complex _ fun l hl ↦ (hterm_int k l hk hl).1
  have hhead1 : Integrable (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦
      hermOfCoord (e.symm (g₁, (e g).2)) i i + E.M₂ i i) P₁ :=
    (hX_int i).1.add (integrable_const _)
  have hhead_int : Integrable (fun g₁ : {q // q ∈ vertexCoords i} → ℝ ↦
      hermOfCoord (e.symm (g₁, (e g).2)) i i + E.M₂ i i - z) P₁ :=
    hhead1.sub (integrable_const _)
  rw [integral_sub hhead_int hsum_int, integral_sub hhead1 (integrable_const _),
    integral_add (hX_int i).1 (integrable_const _), (hX_int i).2,
    integral_const, integral_const, probReal_univ, one_smul, one_smul, zero_add]
  rw [integral_finset_sum_complex _ fun k hk ↦
    integrable_finset_sum_complex _ fun l hl ↦ (hterm_int k l hk hl).1]
  have hsum_eq : ∑ k ∈ (insert i V)ᶜ, ∫ g₁, ∑ l ∈ (insert i V)ᶜ,
        (hermOfCoord (e.symm (g₁, (e g).2)) i k + E.M₂ i k) *
          gMinRes E g z (insert i V) k l *
          (hermOfCoord (e.symm (g₁, (e g).2)) l i + E.M₂ l i) ∂P₁ =
      (∑ k ∈ (insert i V)ᶜ,
        (((∫ x, x ^ 2 ∂(E.ν (i, k))) + ∫ x, x ^ 2 ∂(E.ν (k, i)) : ℝ) : ℂ) *
          gMinRes E g z (insert i V) k k) +
      ∑ k ∈ (insert i V)ᶜ, ∑ l ∈ (insert i V)ᶜ,
        E.M₂ i k * gMinRes E g z (insert i V) k l * E.M₂ l i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_finset_sum_complex _ fun l hl ↦ (hterm_int k l hk hl).1,
      Finset.sum_congr rfl fun l hl ↦ (hterm_int k l hk hl).2]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq (insert i V)ᶜ k, ite_eq_left hk]
  rw [hsum_eq]; ring

/-- Helper: quadratic form `E.M₂ i ·` against `gMinRes E g z U` is bounded by `C_M * Φ_Z`. -/
private theorem norm_M2_quad_minorRes_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    {z : ℂ} (hz : 0 < z.im) {Φ_Z : ℝ} (hN_le : 1 / ((N : ℝ) * z.im) ≤ Φ_Z)
    {U : Finset (Fin N)} {i : Fin N} (hiU : i ∈ U) :
    ‖∑ k ∈ Uᶜ, ∑ l ∈ Uᶜ, E.M₂ i k * gMinRes E g z U k l * E.M₂ l i‖ ≤ C_M * Φ_Z := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  let A_U : Matrix {k // k ∉ U} {k // k ∉ U} ℂ :=
    (E.mat g).submatrix Subtype.val Subtype.val
  have hA_U : A_U.IsHermitian := (E.isHermitian_mat g).submatrix Subtype.val
  let v : {k // k ∉ U} → ℂ := fun k ↦ E.M₂ k.1 i
  have hv_star (k : {k // k ∉ U}) : star (v k) = E.M₂ i k.1 := by
    have h := congrFun (congrFun E.hM₂_herm.eq i) k.1
    rw [Matrix.conjTranspose_apply] at h; exact h
  have hv_sq : ∑ k : {k // k ∉ U}, ‖v k‖ ^ 2 ≤ C_M / (N : ℝ) ^ 2 := by
    have hsub : ∑ k : {k // k ∉ U}, ‖v k‖ ^ 2 = ∑ k ∈ Uᶜ, ‖E.M₂ i k‖ ^ 2 := by
      rw [← Finset.sum_coe_sort Uᶜ]
      refine Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mpr k.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mp y.2⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦ by
          dsimp only [v]; rw [← norm_star, hv_star]
    rw [hsub]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_erase.mpr
      ⟨fun hki ↦ Finset.mem_compl.mp hk (hki ▸ hiU), Finset.mem_univ k⟩)
      (fun _ _ _ ↦ sq_nonneg _)).trans (E.hM₂_row i)
  have hquad_eq : ∑ k ∈ Uᶜ, ∑ l ∈ Uᶜ, E.M₂ i k * gMinRes E g z U k l * E.M₂ l i =
      star v ⬝ᵥ ((A_U - z • 1)⁻¹ *ᵥ v) := by
    rw [dotProduct, ← Finset.sum_coe_sort Uᶜ]
    refine Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mp k.2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mpr y.2⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, hv_star, Finset.mul_sum]
    rw [← Finset.sum_coe_sort Uᶜ]
    refine Finset.sum_bij (fun l _ ↦ ⟨l.1, Finset.mem_compl.mp l.2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mpr y.2⟩, Finset.mem_univ _, rfl⟩) fun l _ ↦ ?_
    rw [minorRes_of_notMem E g z (Finset.mem_compl.mp k.2) (Finset.mem_compl.mp l.2)]
    dsimp only [v, A_U]; ring
  rw [hquad_eq]
  let x : EuclideanSpace ℂ {k // k ∉ U} := WithLp.toLp 2 v
  have hx_sq : ‖x‖ ^ 2 = ∑ k : {k // k ∉ U}, ‖v k‖ ^ 2 := EuclideanSpace.norm_sq_eq x
  have hop : ‖(A_U - z • 1)⁻¹‖ ≤ z.im⁻¹ := by
    simpa [abs_of_pos hz] using hA_U.l2_opNorm_inv_sub_smul_one_le (z := z) hz.ne'
  have hinner : ‖star v ⬝ᵥ ((A_U - z • 1)⁻¹ *ᵥ v)‖ ≤
      ‖x‖ * ‖Matrix.toEuclideanCLM (n := {k // k ∉ U}) (𝕜 := ℂ) (A_U - z • 1)⁻¹ x‖ := by
    have hdot : star v ⬝ᵥ ((A_U - z • 1)⁻¹ *ᵥ v) =
        inner ℂ x (Matrix.toEuclideanCLM (n := {k // k ∉ U}) (𝕜 := ℂ) (A_U - z • 1)⁻¹ x) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [x, dotProduct, mul_comm]
    rw [hdot]; exact norm_inner_le_norm _ _
  have hle_op : ‖Matrix.toEuclideanCLM (n := {k // k ∉ U}) (𝕜 := ℂ) (A_U - z • 1)⁻¹ x‖ ≤
      z.im⁻¹ * ‖x‖ := by
    calc _ ≤ ‖Matrix.toEuclideanCLM (n := {k // k ∉ U}) (𝕜 := ℂ) (A_U - z • 1)⁻¹‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(A_U - z • 1)⁻¹‖ * ‖x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ z.im⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast E.hN
  calc ‖star v ⬝ᵥ ((A_U - z • 1)⁻¹ *ᵥ v)‖
      ≤ ‖x‖ * (z.im⁻¹ * ‖x‖) :=
        hinner.trans (mul_le_mul_of_nonneg_left hle_op (norm_nonneg _))
    _ = z.im⁻¹ * ‖x‖ ^ 2 := by ring
    _ ≤ z.im⁻¹ * (C_M / (N : ℝ) ^ 2) := by
        rw [hx_sq]; exact mul_le_mul_of_nonneg_left hv_sq (inv_nonneg.mpr hz.le)
    _ = (C_M / (N : ℝ)) * (1 / ((N : ℝ) * z.im)) := by field_simp [hNpos.ne', hz.ne']
    _ ≤ C_M * Φ_Z := mul_le_mul (div_le_self E.hC_M.le hN1) hN_le (by positivity) E.hC_M.le

/-- Helper: inductive difference `(gMinRes E g z V i i)⁻¹ - (E.res g z i i)⁻¹`. -/
private theorem norm_inv_minorRes_sub_res_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hg_supp : g ∈ supportEvent E) (hB_op : ‖E.blockTotal g‖ ≤ 1 / 8)
    {z : ℂ} (hre : 3 / 2 ≤ z.re) (hz : 0 < z.im) (hz2 : z.im ≤ 2)
    (hclose : ∀ a b : Fin N,
      z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ 1 / 50)
    {Φ_rem Φ_Z : ℝ} (hΦ_nn : 0 ≤ Φ_rem) (hΦZ_nn : 0 ≤ Φ_Z)
    (hoff : ∀ a b : Fin N, a ∉ blockVerts E.T → b ∉ blockVerts E.T → a ≠ b →
      ‖E.res g z a b‖ ≤ (16 / z.re ^ 2) * (Φ_rem + ‖hermOfCoord g a b‖))
    {K : ℕ}
    (hsmall : ((K : ℝ) + 1) ^ 2 * (4096 * (Φ_rem + 3 * (N : ℝ) ^ (-stage2OffExp ε))) ≤ 1 / 300)
    (hb2 : 2560 * (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ≤ Φ_rem)
    (hΦ_le : Φ_rem ≤ Φ_Z)
    {V : Finset (Fin N)} (hV : V ⊆ (blockVerts E.T)ᶜ) (hVK : V.card ≤ K)
    {i : Fin N} (hiB : i ∉ blockVerts E.T) (hiV : i ∉ V) :
    ‖(gMinRes E g z V i i)⁻¹ - (E.res g z i i)⁻¹‖ ≤ (K : ℝ) * 70000 * Φ_Z := by
  have hzre_pos : 0 < z.re := by linarith
  have hsc := minorRes_scaled_bounds E hg_supp hB_op hre hz hz2 hclose hΦ_nn hoff hsmall hb2
  have hstep : ∀ U : Finset (Fin N), U ⊆ (blockVerts E.T)ᶜ → U.card ≤ K → i ∉ U →
      ‖(gMinRes E g z U i i)⁻¹ - (E.res g z i i)⁻¹‖ ≤ (U.card : ℝ) * 70000 * Φ_Z := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _ _ _; simp [minorRes_empty]
    | @insert w U hwU ih =>
      intro hUsub hUcard hiU
      have hwB : w ∉ blockVerts E.T := Finset.mem_compl.mp (hUsub (Finset.mem_insert_self w U))
      have hUs : U ⊆ (blockVerts E.T)ᶜ := fun x hx ↦ hUsub (Finset.mem_insert_of_mem hx)
      have hUc_ins : U.card + 1 ≤ K := by rwa [Finset.card_insert_of_notMem hwU] at hUcard
      have hUc : U.card ≤ K := Nat.le_of_succ_le hUc_ins
      have hiU' : i ∉ U := fun h ↦ hiU (Finset.mem_insert_of_mem h)
      have hiw : i ≠ w := fun h ↦ hiU (h ▸ Finset.mem_insert_self w U)
      obtain ⟨hUd, hUo⟩ := hsc U hUs hUc
      obtain ⟨hUd', _⟩ := hsc (insert w U) hUsub hUcard
      have htri := norm_add_le
        ((gMinRes E g z (insert w U) i i)⁻¹ - (gMinRes E g z U i i)⁻¹)
        ((gMinRes E g z U i i)⁻¹ - (E.res g z i i)⁻¹)
      rw [sub_add_sub_cancel] at htri
      have h1 : ‖(gMinRes E g z (insert w U) i i)⁻¹ - (gMinRes E g z U i i)⁻¹‖ ≤
          70000 * Φ_Z := by
        rw [norm_sub_rev, inv_minorRes_sub_insert_eq E g hz hwU hiU,
          norm_mul, norm_mul, norm_mul, norm_mul, norm_neg]
        have hX1 := norm_hermOfCoord_off_le_of_support hg_supp hiw
        have hX2 := norm_hermOfCoord_off_le_of_support hg_supp hiw.symm
        set b := 3 * (N : ℝ) ^ (-stage2OffExp ε)
        set α := ((U.card : ℝ) + 1) * Φ_rem + b
        have hUc1 : (U.card : ℝ) + 1 ≤ (K : ℝ) + 1 := by
          exact_mod_cast (Nat.le_succ_of_le hUc_ins)
        have hα_sq : 1280 * α ^ 2 ≤ 2 * Φ_rem := by
          have hsq_exp : α ^ 2 ≤ 2 * (((U.card : ℝ) + 1) * Φ_rem) ^ 2 + 2 * b ^ 2 := by
            dsimp only [α]; nlinarith [sq_nonneg (((U.card : ℝ) + 1) * Φ_rem - b)]
          have hsq_K : ((U.card : ℝ) + 1) ^ 2 ≤ ((K : ℝ) + 1) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hUc1 2
          have hp1 : 2560 * (((U.card : ℝ) + 1) * Φ_rem) ^ 2 ≤ Φ_rem := by
            have : ((U.card : ℝ) + 1) ^ 2 * (2560 * Φ_rem) ≤ 1 := by
              have h0 : ((K : ℝ) + 1) ^ 2 * (4096 * Φ_rem) ≤ 1 / 300 := by
                nlinarith [hsmall, show 0 ≤ b by dsimp only [b]; positivity,
                  sq_nonneg ((K : ℝ) + 1)]
              nlinarith [hsq_K, hΦ_nn]
            calc 2560 * (((U.card : ℝ) + 1) * Φ_rem) ^ 2
                = (((U.card : ℝ) + 1) ^ 2 * (2560 * Φ_rem)) * Φ_rem := by ring
              _ ≤ 1 * Φ_rem := mul_le_mul_of_nonneg_right this hΦ_nn
              _ = Φ_rem := one_mul _
          nlinarith [hsq_exp, hp1, hb2]
        have ho1 := (hUo i w hiB hwB hiw hiU' hwU).trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hX1) (by positivity))
        have ho2 := (hUo w i hwB hiB hiw.symm hwU hiU').trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hX2) (by positivity))
        have hd1 := (hUd i hiB hiU').2
        have hd2 := (hUd' i hiB hiU).2
        have hd3 := (hUd w hwB hwU).2
        have hprod : ‖gMinRes E g z U i w‖ * ‖gMinRes E g z U w i‖ *
            ‖(gMinRes E g z U i i)⁻¹‖ * ‖(gMinRes E g z (insert w U) i i)⁻¹‖ *
            ‖(gMinRes E g z U w w)⁻¹‖ ≤ (16 / z.re ^ 2 * α) * (16 / z.re ^ 2 * α) *
              (60 * z.re) * (60 * z.re) * (60 * z.re) :=
          mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul ho1 ho2 (norm_nonneg _) (by positivity))
            hd1 (norm_nonneg _) (by positivity)) hd2 (norm_nonneg _) (by positivity))
            hd3 (norm_nonneg _) (by positivity)
        have hcoef : (16 / z.re ^ 2 * α) * (16 / z.re ^ 2 * α) *
            (60 * z.re) * (60 * z.re) * (60 * z.re) = (55296000 / z.re) * α ^ 2 := by
          field_simp [hzre_pos.ne']; ring
        have hz_bound : 55296000 / z.re ≤ 17500 * 2560 := by
          rw [div_le_iff₀ hzre_pos]; linarith
        calc _ ≤ (55296000 / z.re) * α ^ 2 := hprod.trans_eq hcoef
          _ ≤ (17500 * 2560) * α ^ 2 := mul_le_mul_of_nonneg_right hz_bound (sq_nonneg _)
          _ = 35000 * (1280 * α ^ 2) := by ring
          _ ≤ 35000 * (2 * Φ_rem) := by linarith [hα_sq]
          _ ≤ 70000 * Φ_Z := by linarith [hΦ_le]
      rw [Finset.card_insert_of_notMem hwU, Nat.cast_add, Nat.cast_one]
      linarith [htri, h1, ih hUs hUc hiU']
  exact (hstep V hV hVK hiV).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hVK) (by norm_num))
      hΦZ_nn)

/-- Bound on `rowFluct E i (fun g' ↦ (gMinRes E g' z V i i)⁻¹) g` for `V ⊆ (blockVerts E.T)ᶜ`
with `V.card ≤ K`, lifted from `V = ∅`. -/
theorem norm_rowFluct_inv_minorRes_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hg_supp : g ∈ supportEvent E) (hB_op : ‖E.blockTotal g‖ ≤ 1 / 8)
    {z : ℂ} (hre : 3 / 2 ≤ z.re) (hz : 0 < z.im) (hz2 : z.im ≤ 2)
    (hclose : ∀ a b : Fin N,
      z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ 1 / 50)
    {Φ_rem Φ_Z : ℝ} (hΦ_nn : 0 ≤ Φ_rem) (hΦZ_nn : 0 ≤ Φ_Z)
    (hoff : ∀ a b : Fin N, a ∉ blockVerts E.T → b ∉ blockVerts E.T → a ≠ b →
      ‖E.res g z a b‖ ≤ (16 / z.re ^ 2) * (Φ_rem + ‖hermOfCoord g a b‖))
    {K : ℕ}
    (hsmall : ((K : ℝ) + 1) ^ 2 * (4096 * (Φ_rem + 3 * (N : ℝ) ^ (-stage2OffExp ε))) ≤ 1 / 300)
    (hb2 : 2560 * (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ≤ Φ_rem)
    (hΦ_le : Φ_rem ≤ Φ_Z) (hN_le : 1 / ((N : ℝ) * z.im) ≤ Φ_Z)
    (hQ0 : ∀ i : Fin N, i ∉ blockVerts E.T →
      ‖rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ Φ_Z)
    {V : Finset (Fin N)} (hV : V ⊆ (blockVerts E.T)ᶜ) (hVK : V.card ≤ K)
    {i : Fin N} (hiB : i ∉ blockVerts E.T) (hiV : i ∉ V) :
    ‖rowFluct E i (fun g' ↦ (gMinRes E g' z V i i)⁻¹) g‖ ≤
      (1 + (K : ℝ) * (70000 + 18 * C_v) + 2 * C_M) * Φ_Z := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hzre_pos : 0 < z.re := by linarith
  have hCv_nn : 0 ≤ C_v := E.hC_v.le
  have hinv_le_Z : 1 / (N : ℝ) ≤ 2 * Φ_Z := by
    have : 1 / (N : ℝ) ≤ 2 * (1 / ((N : ℝ) * z.im)) := by
      rw [mul_one_div, div_le_div_iff₀ hNpos (by positivity)]; nlinarith [hz2, hNpos]
    linarith [hN_le]
  have hsc := minorRes_scaled_bounds E hg_supp hB_op hre hz hz2 hclose hΦ_nn hoff hsmall hb2
  have hdiff_inv := norm_inv_minorRes_sub_res_le E hg_supp hB_op hre hz hz2 hclose hΦ_nn hΦZ_nn
    hoff hsmall hb2 hΦ_le hV hVK hiB hiV
  have hdiff_E : ‖rowCondExp E i (fun g' ↦ (gMinRes E g' z V i i)⁻¹) g -
      rowCondExp E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤
      ((K : ℝ) * (18 * C_v) + 2 * C_M) * Φ_Z := by
    have hE0 : rowCondExp E i (fun g' ↦ (E.res g' z i i)⁻¹) g =
        rowCondExp E i (fun g' ↦ (gMinRes E g' z ∅ i i)⁻¹) g := by
      simp_rw [minorRes_empty]
    rw [hE0, rowCondExp_inv_minorRes_eq E hz.ne' hiB hiV g,
      rowCondExp_inv_minorRes_eq E hz.ne' hiB (Finset.notMem_empty i) g]
    let μ (k : Fin N) : ℝ := (∫ x, x ^ 2 ∂(E.ν (i, k))) + ∫ x, x ^ 2 ∂(E.ν (k, i))
    have hμ_nn (k : Fin N) : 0 ≤ μ k :=
      add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hμ_le (k : Fin N) : μ k ≤ 2 * C_v / N :=
      (add_le_add (E.hν_var (i, k)) (E.hν_var (k, i))).trans_eq (by ring)
    have hmu_diff : ‖(∑ k ∈ (insert i ∅)ᶜ, (μ k : ℂ) * gMinRes E g z (insert i ∅) k k) -
        ∑ k ∈ (insert i V)ᶜ, (μ k : ℂ) * gMinRes E g z (insert i V) k k‖ ≤
        (K : ℝ) * (18 * C_v) * Φ_Z := by
      have hsub_compl : (insert i V)ᶜ ⊆ (insert i ∅)ᶜ :=
        Finset.compl_subset_compl.mpr (Finset.insert_subset_insert i (Finset.empty_subset V))
      have hsdiff : (insert i ∅)ᶜ \ (insert i V)ᶜ = V := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_insert,
          Finset.notMem_empty, or_false, not_or, not_and, not_not]
        exact ⟨fun ⟨hxi, h⟩ ↦ h hxi, fun hxV ↦ ⟨fun h ↦ hiV (h ▸ hxV), fun _ ↦ hxV⟩⟩
      have hsplit : (∑ k ∈ (insert i ∅)ᶜ, (μ k : ℂ) * gMinRes E g z (insert i ∅) k k) -
          ∑ k ∈ (insert i V)ᶜ, (μ k : ℂ) * gMinRes E g z (insert i V) k k =
          (∑ k ∈ V, (μ k : ℂ) * gMinRes E g z (insert i ∅) k k) +
          ∑ k ∈ (insert i V)ᶜ, (μ k : ℂ) *
            (gMinRes E g z (insert i ∅) k k - gMinRes E g z (insert i V) k k) := by
        rw [← Finset.sum_sdiff hsub_compl, hsdiff, add_sub_assoc, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ (mul_sub _ _ _).symm
      rw [hsplit]
      have hp1 : ‖∑ k ∈ V, (μ k : ℂ) * gMinRes E g z (insert i ∅) k k‖ ≤
          (K : ℝ) * (16 * C_v) * Φ_Z := by
        have h1K : 1 ≤ K ∨ K = 0 := by omega
        have hdiag_bd (k : Fin N) (hkV : k ∈ V) : ‖gMinRes E g z (insert i ∅) k k‖ ≤ 4 := by
          have hkB : k ∉ blockVerts E.T := Finset.mem_compl.mp (hV hkV)
          have hki : k ∉ insert i (∅ : Finset (Fin N)) := by
            simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
            exact fun h ↦ hiV (h ▸ hkV)
          have hsub_i : (insert i (∅ : Finset (Fin N))) ⊆ (blockVerts E.T)ᶜ := by
            intro x hx; simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
            exact Finset.mem_compl.mpr (hx ▸ hiB)
          have hcard_i : (insert i (∅ : Finset (Fin N))).card ≤ K := by
            rcases h1K with h1 | h0
            · simpa using h1
            · subst h0; exact absurd (Finset.card_eq_zero.mp (Nat.le_zero.mp hVK) ▸ hkV)
                (Finset.notMem_empty k)
          have hbd := ((hsc (insert i ∅) hsub_i hcard_i).1 k hkB hki).1
          exact hbd.trans (by rw [div_le_iff₀ hzre_pos]; linarith)
        calc ‖∑ k ∈ V, (μ k : ℂ) * gMinRes E g z (insert i ∅) k k‖
            ≤ ∑ k ∈ V, ‖(μ k : ℂ) * gMinRes E g z (insert i ∅) k k‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ V, ((2 * C_v / N) * 4) := Finset.sum_le_sum fun k hk ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ_nn k)]
              exact mul_le_mul (hμ_le k) (hdiag_bd k hk) (norm_nonneg _) (by positivity)
          _ = (V.card : ℝ) * (8 * C_v * (1 / (N : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (K : ℝ) * (8 * C_v * (2 * Φ_Z)) :=
              mul_le_mul (by exact_mod_cast hVK)
                (mul_le_mul_of_nonneg_left hinv_le_Z (by positivity))
                (by positivity) (Nat.cast_nonneg _)
          _ = (K : ℝ) * (16 * C_v) * Φ_Z := by ring
      have hp2 : ‖∑ k ∈ (insert i V)ᶜ, (μ k : ℂ) *
            (gMinRes E g z (insert i ∅) k k - gMinRes E g z (insert i V) k k)‖ ≤
          (K : ℝ) * (2 * C_v) * Φ_Z := by
        have hunion : V ∪ insert i (∅ : Finset (Fin N)) = insert i V := by ext x; simp
        have hward := sum_norm_diag_sub_minor_union_le E g hz (insert i ∅) V
        rw [hunion] at hward
        calc ‖∑ k ∈ (insert i V)ᶜ, (μ k : ℂ) *
                (gMinRes E g z (insert i ∅) k k - gMinRes E g z (insert i V) k k)‖
            ≤ ∑ k ∈ (insert i V)ᶜ, ‖(μ k : ℂ) *
                (gMinRes E g z (insert i ∅) k k - gMinRes E g z (insert i V) k k)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ k ∈ (insert i V)ᶜ, (2 * C_v / N) *
                ‖gMinRes E g z (insert i ∅) k k - gMinRes E g z (insert i V) k k‖ :=
              Finset.sum_le_sum fun k _ ↦ by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ_nn k)]
                exact mul_le_mul_of_nonneg_right (hμ_le k) (norm_nonneg _)
          _ = (2 * C_v / N) * ∑ k ∈ (insert i V)ᶜ,
                ‖gMinRes E g z (insert i ∅) k k - gMinRes E g z (insert i V) k k‖ :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * C_v / N) * ((V.card : ℝ) / z.im) :=
              mul_le_mul_of_nonneg_left hward (by positivity)
          _ = (V.card : ℝ) * (2 * C_v) * (1 / ((N : ℝ) * z.im)) := by
              field_simp [hNpos.ne', hz.ne']
          _ ≤ (K : ℝ) * (2 * C_v) * Φ_Z :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hVK) (by positivity))
                hN_le (by positivity) (by positivity)
      exact ((norm_add_le _ _).trans (add_le_add hp1 hp2)).trans_eq (by ring)
    have hrew : (E.M₂ i i - z - ∑ k ∈ (insert i V)ᶜ, (μ k : ℂ) * gMinRes E g z (insert i V) k k -
          ∑ k ∈ (insert i V)ᶜ, ∑ l ∈ (insert i V)ᶜ,
            E.M₂ i k * gMinRes E g z (insert i V) k l * E.M₂ l i) -
        (E.M₂ i i - z - ∑ k ∈ (insert i ∅)ᶜ, (μ k : ℂ) * gMinRes E g z (insert i ∅) k k -
          ∑ k ∈ (insert i ∅)ᶜ, ∑ l ∈ (insert i ∅)ᶜ,
            E.M₂ i k * gMinRes E g z (insert i ∅) k l * E.M₂ l i) =
        ((∑ k ∈ (insert i ∅)ᶜ, (μ k : ℂ) * gMinRes E g z (insert i ∅) k k) -
          ∑ k ∈ (insert i V)ᶜ, (μ k : ℂ) * gMinRes E g z (insert i V) k k) +
        (∑ k ∈ (insert i ∅)ᶜ, ∑ l ∈ (insert i ∅)ᶜ,
          E.M₂ i k * gMinRes E g z (insert i ∅) k l * E.M₂ l i) -
        (∑ k ∈ (insert i V)ᶜ, ∑ l ∈ (insert i V)ᶜ,
          E.M₂ i k * gMinRes E g z (insert i V) k l * E.M₂ l i) := by ring
    change ‖(E.M₂ i i - z - ∑ k ∈ (insert i V)ᶜ, (μ k : ℂ) * gMinRes E g z (insert i V) k k -
          ∑ k ∈ (insert i V)ᶜ, ∑ l ∈ (insert i V)ᶜ,
            E.M₂ i k * gMinRes E g z (insert i V) k l * E.M₂ l i) -
        (E.M₂ i i - z - ∑ k ∈ (insert i ∅)ᶜ, (μ k : ℂ) * gMinRes E g z (insert i ∅) k k -
          ∑ k ∈ (insert i ∅)ᶜ, ∑ l ∈ (insert i ∅)ᶜ,
            E.M₂ i k * gMinRes E g z (insert i ∅) k l * E.M₂ l i)‖ ≤ _
    rw [hrew]
    have hq1 := norm_M2_quad_minorRes_le E g hz hN_le (Finset.mem_insert_self i ∅)
    have hq2 := norm_M2_quad_minorRes_le E g hz hN_le (Finset.mem_insert_self i V)
    have htri := (norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hmu_diff hq1)) hq2)
    linarith
  have hQ_rew : rowFluct E i (fun g' ↦ (gMinRes E g' z V i i)⁻¹) g =
      rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g +
      ((gMinRes E g z V i i)⁻¹ - (E.res g z i i)⁻¹) -
      (rowCondExp E i (fun g' ↦ (gMinRes E g' z V i i)⁻¹) g -
        rowCondExp E i (fun g' ↦ (E.res g' z i i)⁻¹) g) := by
    rw [rowFluct_def, rowFluct_def]; ring
  rw [hQ_rew]
  have htri := (norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (hQ0 i hiB) hdiff_inv)) hdiff_E)
  linarith

end

end

end ProbabilityTheory
