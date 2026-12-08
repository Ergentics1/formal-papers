module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeStrongStep

/-!
# Strong Edge Schur Bounds

This file proves the deterministic block-Schur bounds for the strong edge local semicircle law:
- `blockResolvent_B_diag_eq_of_notMem`: identifies `blockResolvent E.B z i i` with `m_sc(z)`
  for non-block vertices `i ∉ blockVerts E.T`.
- `block_res_B_sub_eq`: exact block residual identity `GC - MC = -(MC * ((GC⁻¹ - MC⁻¹) * GC))`
  on each two-step component `C = comp E.T i`.
- `strong_schur_bounds`: on `supportEvent E` and `StrongPointLdi`, bounds every block Schur
  residual by `ε_R`, splits every non-block diagonal residual into `rowFluct` plus `ε_det`,
  and proves the peeled off-block bound with `ε_O` plus the symmetric double sum of `‖X_{ab}‖`.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

/-- For any `i ∉ blockVerts E.T`, `blockResolvent E.B z i i = m_sc(z)`. -/
theorem blockResolvent_B_diag_eq_of_notMem {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {z : ℂ} (hz : 0 < z.im) {i : Fin N} (hi : i ∉ blockVerts E.T) :
    blockResolvent E.B z i i = resolventTransform (semicircleReal 0 1) z := by
  have hB_blk : ∀ x ∈ ({i} : Finset (Fin N)), ∀ y ∉ ({i} : Finset (Fin N)), E.B x y = 0 := by
    intro x hx y _; rw [Finset.mem_singleton.mp hx]; exact E.b_eq_zero_of_notMem_blockVerts hi
  let f : {x // x ∈ ({i} : Finset (Fin N))} → Fin N := Subtype.val
  have hsub := blockResolvent_submatrix_eq E.hB_herm {i} hB_blk hz
  have hzero : E.B.submatrix f f = 0 := by
    ext x y
    simp only [f, Matrix.submatrix_apply, Matrix.zero_apply, Finset.mem_singleton.mp x.2,
      E.b_eq_zero_of_notMem_blockVerts hi]
  change (blockResolvent E.B z).submatrix f f = blockResolvent (E.B.submatrix f f) z at hsub
  rw [hzero, blockResolvent_def (B := (0 : Matrix _ _ ℂ)), zero_sub] at hsub
  set m := resolventTransform (semicircleReal 0 1) z
  have hq := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at hq
  simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hq
  have hm_mul : (-(z + m)) * m = 1 := by linear_combination -hq
  have hinv : (-((z + m) • (1 : Matrix {x // x ∈ ({i} : Finset (Fin N))}
      {x // x ∈ ({i} : Finset (Fin N))} ℂ)))⁻¹ = m • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, ← neg_smul,
      smul_smul, show -(z + m) * m = 1 from hm_mul, one_smul]
  rw [hinv] at hsub
  have hpt := congrFun (congrFun hsub ⟨i, Finset.mem_singleton_self i⟩)
    ⟨i, Finset.mem_singleton_self i⟩
  simpa only [f, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] using hpt

/-- Exact block residual identity `GC - MC = -(MC * ((GC⁻¹ - MC⁻¹) * GC))` on `C = comp E.T i`. -/
theorem block_res_B_sub_eq {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    {z : ℂ} (hz : 0 < z.im) (i : Fin N) :
    let C := comp E.T i
    let GC := (E.res g z).submatrix (Subtype.val : {x // x ∈ C} → Fin N)
      (Subtype.val : {x // x ∈ C} → Fin N)
    let MC := (blockResolvent E.B z).submatrix
      (Subtype.val : {x // x ∈ C} → Fin N) (Subtype.val : {x // x ∈ C} → Fin N)
    GC - MC = -(MC * ((GC⁻¹ - MC⁻¹) * GC)) := by
  intro C GC MC
  have heq_rel := equivalence_twoStepAdj_of_goodGraph E.hT
  have hB_blk : ∀ x ∈ C, ∀ y ∉ C, E.B x y = 0 := fun x hx y hy ↦
    E.b_eq_zero_of_not_twoStepAdj fun hxy ↦ hy (by
      have hx' : x ∈ comp E.T i := hx; rw [comp_def, Finset.mem_filter] at hx'
      change y ∈ comp E.T i; rw [comp_def, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, heq_rel.trans hx'.2 hxy⟩)
  have huMC : IsUnit MC := by
    have hMC_eq : MC = blockResolvent (E.B.submatrix
        (Subtype.val : {x // x ∈ C} → Fin N) Subtype.val) z :=
      blockResolvent_submatrix_eq E.hB_herm C hB_blk hz
    rw [hMC_eq, blockResolvent_def]
    exact Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_sub_blockResolvent_shift (E.hB_herm.submatrix _)
      hz)
  have huGC : IsUnit GC := by
    dsimp only [GC]; rw [E.res_def]
    exact isUnit_submatrix_inv_sub_smul_one (E.isHermitian_mat g) hz.ne' C
  have hu1 := (Matrix.isUnit_iff_isUnit_det _).mp huMC
  have hu2 := (Matrix.isUnit_iff_isUnit_det _).mp huGC
  have hmul : MC * ((GC⁻¹ - MC⁻¹) * GC) = MC - GC := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hu2, Matrix.mul_one,
      ← Matrix.mul_assoc MC MC⁻¹, Matrix.mul_nonsing_inv _ hu1, Matrix.one_mul]
  rw [hmul, neg_sub]

private lemma sum_compl_sq_le_ward {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    {z : ℂ} (hz : 0 < z.im) (C : Finset (Fin N)) (c : Fin N) {I_G : ℝ}
    (hdiag : (E.res g z c c).im ≤ I_G) :
    ∑ k : {k // k ∉ C}, ‖E.res g z k.1 c‖ ^ 2 ≤ I_G / z.im ∧
    ∑ k : {k // k ∉ C}, ‖E.res g z c k.1‖ ^ 2 ≤ I_G / z.im := by
  have hle_sum (f : Fin N → ℝ) (hf : ∀ x, 0 ≤ f x) :
      ∑ k : {k // k ∉ C}, f k.1 ≤ ∑ k : Fin N, f k := by
    have hsub : ∑ k : {k // k ∉ C}, f k.1 = ∑ k ∈ Cᶜ, f k := by
      rw [← Finset.sum_coe_sort Cᶜ]
      exact Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mpr k.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mp y.2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
    rw [hsub]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ hf _
  constructor
  · refine (hle_sum (fun k ↦ ‖E.res g z k c‖ ^ 2) fun _ ↦ sq_nonneg _).trans ?_
    rw [E.res_def, sum_norm_inv_sub_smul_one_col_sq (E.isHermitian_mat g) hz.ne' c]
    exact div_le_div_of_nonneg_right (by simpa [E.res_def] using hdiag) hz.le
  · refine (hle_sum (fun k ↦ ‖E.res g z c k‖ ^ 2) fun _ ↦ sq_nonneg _).trans ?_
    rw [E.res_def, sum_norm_inv_sub_smul_one_row_sq (E.isHermitian_mat g) hz.ne' c]
    exact div_le_div_of_nonneg_right (by simpa [E.res_def] using hdiag) hz.le

/-- Strong deterministic block-Schur bounds on `supportEvent E ∩ StrongPointLdi`:
1. Every block Schur residual has norm at most `ε_R`.
2. For every non-block vertex `i ∉ blockVerts E.T`, `rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g`
   is bounded by `2 * N^(-stage2DiagExp ε) + τ_D + τ_Q + 2 * τ_M`, and subtracting `rowFluct`
   leaves a purely deterministic residual of norm at most `ε_det`.
3. Every non-two-step-adjacent off-block entry `E.res g z i j` is bounded by `ε_O` plus
   `(16 / z.re ^ 2) * ∑ a ∈ comp E.T i, ∑ b ∈ comp E.T j, ‖hermOfCoord g a b‖`. -/
theorem strong_schur_bounds {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hg_supp : g ∈ supportEvent E) (hB_op : ‖E.B‖ ≤ 1 / 8)
    {z : ℂ} (hre : 3 / 2 ≤ z.re) (hz : 0 < z.im) (hz2 : z.im ≤ 2)
    (hclose : ∀ a b : Fin N, z.re * ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ 1 / 50)
    {I_G M_off τ_L τ_M τ_Q τ_D : ℝ} (hI : 0 ≤ I_G) (hτL : 0 ≤ τ_L)
    (hdiag_im : ∀ k : Fin N, (E.res g z k k).im ≤ I_G)
    (hmin_all : ∀ i : Fin N, g ∈ MinorOffBdd E z (comp E.T i) I_G (4 / z.re) M_off)
    (hg_ldi : g ∈ StrongPointLdi E z I_G (4 / z.re) M_off τ_L τ_M τ_Q τ_D) :
    let ε_det : ℝ :=
      C_M / N + c₃ / N +
      c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) +
      12 * c₂ / (N * z.re) + 90 * c₂ * z.re * I_G / (N * z.im) +
      8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re +
      (C_M / N) * Real.sqrt (I_G / (N * z.im))
    let ε_F : ℝ := 2 * (N : ℝ) ^ (-stage2DiagExp ε) + τ_D + τ_Q + 2 * τ_M
    let ε_R : ℝ := ε_det + Real.sqrt C_M / N + ε_F
    let ε_O : ℝ := (12 / z.re) * (τ_L + Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im)))
    (∀ i : Fin N,
      let C := comp E.T i
      let GC := (E.res g z).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
        (Subtype.val : {a // a ∈ C} → Fin N)
      let MC := (blockResolvent E.B z).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
        (Subtype.val : {a // a ∈ C} → Fin N)
      ∀ a b : {a // a ∈ C},
        ‖(GC⁻¹ - MC⁻¹) a b +
          (if a = b then ∑ k : Fin N, (E.s a.1 k : ℂ) *
            (E.res g z k k - blockResolvent E.B z k k) else 0)‖ ≤ ε_R) ∧
    (∀ i : Fin N, i ∉ blockVerts E.T →
      ‖rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ ε_F ∧
      ‖((E.res g z i i)⁻¹ - (blockResolvent E.B z i i)⁻¹) +
        (∑ k : Fin N, (E.s i k : ℂ) * (E.res g z k k - blockResolvent E.B z k k)) -
        rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ ε_det) ∧
    (∀ i j : Fin N, ¬ twoStepAdj E.T i j →
      ‖E.res g z i j‖ ≤ ε_O + (16 / z.re ^ 2) *
        ∑ a ∈ comp E.T i, ∑ b ∈ comp E.T j, ‖hermOfCoord g a b‖) := by
  intro ε_det ε_F ε_R ε_O
  have hbt : E.blockTotal g = E.B := blockTotal_eq_B_of_mem_support E hg_supp
  have heq_rel := equivalence_twoStepAdj_of_goodGraph E.hT
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hzre_pos : 0 < z.re := by linarith
  have hC_M := E.hC_M; have hc₂ : 0 < c₂ := lt_of_lt_of_le E.hc₁ E.hc₁₂; have hc₃ := E.hc₃
  have hC_B := E.hC_B; have hC_v := E.hC_v
  have hM2_entry (a b : Fin N) : ‖E.M₂ a b‖ ≤ (C_M + Real.sqrt C_M) / N := by
    by_cases hab : a = b
    · subst hab
      exact (E.hM₂_diag a).trans (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hNpos.le)
    · have hsq : ‖E.M₂ a b‖ ^ 2 ≤ C_M / (N : ℝ) ^ 2 :=
        (Finset.single_le_sum (f := fun k ↦ ‖E.M₂ a k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)).trans (E.hM₂_row a)
      have hrt : ‖E.M₂ a b‖ ≤ Real.sqrt C_M / N :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
          (hsq.trans_eq (by rw [div_pow, Real.sq_sqrt hC_M.le]))
      exact hrt.trans (div_le_div_of_nonneg_right (by linarith) hNpos.le)
  have hcomp_adj {i x : Fin N} (hx : x ∈ comp E.T i) : twoStepAdj E.T i x := by
    rw [comp_def, Finset.mem_filter] at hx; exact hx.2
  have hcomp_mem (i : Fin N) : ∀ x : Fin N, x ∈ comp E.T i ↔ twoStepAdj E.T i x := fun x ↦ by
    rw [comp_def, Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩
  have hcore (i : Fin N) :
      let C := comp E.T i
      let GC := (E.res g z).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
        (Subtype.val : {a // a ∈ C} → Fin N)
      let MC := (blockResolvent E.B z).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
        (Subtype.val : {a // a ∈ C} → Fin N)
      let R := ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
      ∀ a b : {a // a ∈ C},
        let μk (k : {k // k ∉ C}) : ℝ :=
          (∫ x, x ^ 2 ∂(E.ν (a.1, k.1))) + ∫ x, x ^ 2 ∂(E.ν (k.1, a.1))
        let detTerm : ℂ :=
          (if a = b then
            (resolventTransform (semicircleReal 0 1) z -
              ∑ k : Fin N, (E.s a.1 k : ℂ) * blockResolvent E.B z k k) +
            (∑ k : {k // k ∈ C}, (E.s a.1 k.1 : ℂ) * E.res g z k.1 k.1) +
            (∑ k : {k // k ∉ C}, (E.s a.1 k.1 : ℂ) * (E.res g z k.1 k.1 - R k k)) +
            (∑ k : {k // k ∉ C}, ((E.s a.1 k.1 - μk k : ℝ) : ℂ) * R k k)
          else 0) -
          (∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1)
        let flTerm : ℂ :=
          (if a = b then
            -(∑ k : {k // k ∉ C}, R k k * ((‖hermOfCoord g a.1 k.1‖ ^ 2 - μk k : ℝ) : ℂ))
          else 0) -
          (∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
            (if a.1 = b.1 ∧ k = l then (0 : ℂ) else R k l) *
              hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1)) -
          (∑ k : {k // k ∉ C}, hermOfCoord g a.1 k.1 *
            ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1) -
          (∑ l : {l // l ∉ C}, star (hermOfCoord g b.1 l.1) *
            ∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k l)
        ((GC⁻¹ - MC⁻¹) a b +
          (if a = b then ∑ k : Fin N, (E.s a.1 k : ℂ) *
            (E.res g z k k - blockResolvent E.B z k k) else 0) =
          (E.mat g a.1 b.1 - E.B a.1 b.1) + detTerm + flTerm) ∧
        ‖E.M₂ a.1 a.1 + detTerm‖ ≤ ε_det ∧
        ‖detTerm‖ ≤ ε_det - C_M / N ∧
        ‖flTerm‖ ≤ τ_D + τ_Q + 2 * τ_M := by
    intro C GC MC R a b μk detTerm flTerm
    have hmin_off := hmin_all i
    have hmin_bdd : g ∈ MinorBdd E z C I_G (4 / z.re) :=
      ((mem_minorOffBdd_iff E z C I_G (4 / z.re) M_off g).mp hmin_off).1
    have hR_im : ∀ k : {k // k ∉ C}, (R k k).im ≤ I_G :=
      ((mem_minorBdd_iff E z C I_G (4 / z.re) g).mp hmin_bdd).1
    have hR_bdd : ∀ k l : {k // k ∉ C}, ‖R k l‖ ≤ 4 / z.re :=
      ((mem_minorBdd_iff E z C I_G (4 / z.re) g).mp hmin_bdd).2
    have hldi := ((mem_strongPointLdi_iff E z I_G (4 / z.re) M_off τ_L τ_M τ_Q τ_D g).mp
      hg_ldi i).2 hmin_bdd
    have hmin0 := minorBdd_of_entrywise_close E (by rwa [hbt]) hre hz hz2
      (by simpa only [hbt] using hclose) i
    have hGC_op : ‖GC‖ ≤ 4 / z.re := hmin0.1
    have hGC_inv_op : ‖GC⁻¹‖ ≤ 10 * z.re := hmin0.2.1
    have hRherm : ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N)).IsHermitian :=
      (E.isHermitian_mat g).submatrix _
    have hcardC : (Fintype.card {x // x ∈ C} : ℝ) ≤ 3 := by
      rw [Fintype.card_coe]; exact_mod_cast card_comp_le_three_of_goodGraph E.hT i
    have hcardCc : (Fintype.card {k // k ∉ C} : ℝ) ≤ N := by
      have hle : Fintype.card {k // k ∉ C} ≤ Fintype.card (Fin N) := Fintype.card_subtype_le _
      rw [Fintype.card_fin] at hle; exact_mod_cast hle
    have hM2_col (c : {c // c ∈ C}) :
        ∑ k : {k // k ∉ C}, ‖E.M₂ k.1 c.1‖ ^ 2 ≤ C_M / (N : ℝ) ^ 2 := by
      have hsub : ∑ k : {k // k ∉ C}, ‖E.M₂ k.1 c.1‖ ^ 2 = ∑ k ∈ Cᶜ, ‖E.M₂ c.1 k‖ ^ 2 := by
        rw [← Finset.sum_coe_sort Cᶜ]
        refine Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mpr k.2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mp y.2⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦ ?_
        have hs := congrFun (congrFun E.hM₂_herm.eq c.1) k.1
        rw [Matrix.conjTranspose_apply] at hs; rw [← hs, norm_star]
      rw [hsub]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_erase.mpr
        ⟨fun hkc ↦ Finset.mem_compl.mp hk (hkc ▸ c.2), Finset.mem_univ k⟩)
        (fun _ _ _ ↦ sq_nonneg _)).trans (E.hM₂_row c.1)
    have hB_off (x : {x // x ∈ C}) (k : {k // k ∉ C}) : E.B x.1 k.1 = 0 ∧ E.B k.1 x.1 = 0 := by
      have hna : ¬ twoStepAdj E.T x.1 k.1 := fun h ↦ k.2
        ((hcomp_mem i k.1).mpr (heq_rel.trans (hcomp_adj x.2) h))
      exact ⟨E.b_eq_zero_of_not_twoStepAdj hna,
        E.b_eq_zero_of_not_twoStepAdj fun h ↦ hna (heq_rel.symm h)⟩
    have hH_off (x : {x // x ∈ C}) (k : {k // k ∉ C}) :
        E.mat g x.1 k.1 = hermOfCoord g x.1 k.1 + E.M₂ x.1 k.1 := by
      rw [E.mat_def]; simp [Matrix.add_apply, (hB_off x k).1]
    have hH_off_symm (k : {k // k ∉ C}) (y : {y // y ∈ C}) :
        E.mat g k.1 y.1 = star (hermOfCoord g y.1 k.1) + E.M₂ k.1 y.1 := by
      rw [E.mat_def]; simp only [Matrix.add_apply, (hB_off y k).2, zero_add]
      have hs := congrFun (congrFun (isHermitian_hermOfCoord g).eq y.1) k.1
      rw [Matrix.conjTranspose_apply] at hs; rw [← hs, star_star]
    have hid_main : (GC⁻¹ - MC⁻¹) a b +
        (if a = b then ∑ k : Fin N, (E.s a.1 k : ℂ) *
          (E.res g z k k - blockResolvent E.B z k k) else 0) =
        (E.mat g a.1 b.1 - E.B a.1 b.1) + detTerm + flTerm := by
      have hschur := congrFun (congrFun (block_schur_inv_eq (E.isHermitian_mat g) hz.ne' C) a) b
      have hB_blk : ∀ x ∈ C, ∀ y ∉ C, E.B x y = 0 := fun x hx y hy ↦
        E.b_eq_zero_of_not_twoStepAdj fun hxy ↦ hy
          ((hcomp_mem i y).mpr (heq_rel.trans (hcomp_adj hx) hxy))
      have hMC_inv : MC⁻¹ = E.B.submatrix (Subtype.val : {a // a ∈ C} → Fin N) Subtype.val -
          (z + resolventTransform (semicircleReal 0 1) z) • 1 := by
        have hMC_eq : MC = blockResolvent (E.B.submatrix
            (Subtype.val : {a // a ∈ C} → Fin N) Subtype.val) z :=
          blockResolvent_submatrix_eq E.hB_herm C hB_blk hz
        rw [hMC_eq, blockResolvent_def]
        exact Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
          (isUnit_sub_blockResolvent_shift (E.hB_herm.submatrix _) hz))
      have hMC_ab : MC⁻¹ a b = E.B a.1 b.1 -
          (if a = b then z + resolventTransform (semicircleReal 0 1) z else 0) := by
        simpa only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using
            congrFun (congrFun hMC_inv a) b
      let H12 := (E.mat g).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N)
      let H21 := (E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {a // a ∈ C} → Fin N)
      have hGC_inv_ab : GC⁻¹ a b = E.mat g a.1 b.1 - (if a = b then z else 0) -
          (H12 * R * H21) a b := by
        simpa only [GC, E.res_def, H12, H21, R, Matrix.sub_apply, Matrix.submatrix_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using hschur
      have hquad_exp : (H12 * R * H21) a b =
          (∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
            R k l * hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1)) +
          (∑ k : {k // k ∉ C}, hermOfCoord g a.1 k.1 * ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1) +
          (∑ l : {l // l ∉ C}, star (hermOfCoord g b.1 l.1) *
            ∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k l) +
          (∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1) := by
        have h1 : (H12 * R * H21) a b =
            ∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C}, H12 a k * R k l * H21 l b := by
          rw [Matrix.mul_assoc, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
        rw [h1]
        have hexp (k l : {k // k ∉ C}) :
            H12 a k * R k l * H21 l b =
            (R k l * hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1)) +
            (hermOfCoord g a.1 k.1 * (R k l * E.M₂ l.1 b.1)) +
            (star (hermOfCoord g b.1 l.1) * (E.M₂ a.1 k.1 * R k l)) +
            (E.M₂ a.1 k.1 * (R k l * E.M₂ l.1 b.1)) := by
          simp only [H12, H21, Matrix.submatrix_apply, hH_off a k, hH_off_symm l b]; ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1; congr 1
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.mul_sum]
      have hdiag_split : ∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
            R k l * hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1) =
          (∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
            (if a.1 = b.1 ∧ k = l then (0 : ℂ) else R k l) *
              hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1)) +
          (if a = b then ∑ k : {k // k ∉ C}, R k k * ((‖hermOfCoord g a.1 k.1‖ ^ 2 : ℝ) : ℂ)
            else 0) := by
        by_cases hab : a = b
        · subst hab
          have hstep (k : {k // k ∉ C}) :
              ∑ l : {l // l ∉ C}, R k l * hermOfCoord g a.1 k.1 * star (hermOfCoord g a.1 l.1) =
              (∑ l : {l // l ∉ C}, (if a.1 = a.1 ∧ k = l then (0 : ℂ) else R k l) *
                hermOfCoord g a.1 k.1 * star (hermOfCoord g a.1 l.1)) +
              R k k * ((‖hermOfCoord g a.1 k.1‖ ^ 2 : ℝ) : ℂ) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
            have hrest : ∑ l ∈ Finset.univ.erase k,
                (if a.1 = a.1 ∧ k = l then (0 : ℂ) else R k l) *
                  hermOfCoord g a.1 k.1 * star (hermOfCoord g a.1 l.1) =
                ∑ l ∈ Finset.univ.erase k,
                  R k l * hermOfCoord g a.1 k.1 * star (hermOfCoord g a.1 l.1) :=
              Finset.sum_congr rfl fun l hl ↦ by
                rw [ite_eq_right fun h ↦ (Finset.ne_of_mem_erase hl).symm h.2]
            rw [hrest, ite_eq_left ⟨rfl, rfl⟩, zero_mul, zero_mul, zero_add, add_comm]
            congr 1; rw [mul_assoc, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
          simp_rw [hstep, Finset.sum_add_distrib, ite_true]
        · rw [ite_eq_right hab, add_zero]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
            rw [ite_eq_right fun h ↦ hab (Subtype.ext h.1)]
      have hdiag_id : (if a = b then
          resolventTransform (semicircleReal 0 1) z +
            (∑ k : Fin N, (E.s a.1 k : ℂ) * (E.res g z k k - blockResolvent E.B z k k)) -
            ∑ k : {k // k ∉ C}, R k k * ((‖hermOfCoord g a.1 k.1‖ ^ 2 : ℝ) : ℂ) else 0) =
          if a = b then
            (resolventTransform (semicircleReal 0 1) z -
              ∑ k : Fin N, (E.s a.1 k : ℂ) * blockResolvent E.B z k k) +
            (∑ k : {k // k ∈ C}, (E.s a.1 k.1 : ℂ) * E.res g z k.1 k.1) +
            (∑ k : {k // k ∉ C}, (E.s a.1 k.1 : ℂ) * (E.res g z k.1 k.1 - R k k)) +
            (∑ k : {k // k ∉ C}, ((E.s a.1 k.1 - μk k : ℝ) : ℂ) * R k k) -
            (∑ k : {k // k ∉ C}, R k k * ((‖hermOfCoord g a.1 k.1‖ ^ 2 - μk k : ℝ) : ℂ))
          else 0 := by
        split_ifs with hab
        · have hsplit_s : ∑ k : Fin N, (E.s a.1 k : ℂ) * E.res g z k k =
              (∑ k : {k // k ∈ C}, (E.s a.1 k.1 : ℂ) * E.res g z k.1 k.1) +
                ∑ k : {k // k ∉ C}, (E.s a.1 k.1 : ℂ) * E.res g z k.1 k.1 := by
            rw [← Finset.sum_add_sum_compl C, ← Finset.sum_coe_sort C, ← Finset.sum_coe_sort Cᶜ]
            congr 1
            exact Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mp k.2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
              (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mpr y.2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
          have hsub_s : ∑ k : Fin N, (E.s a.1 k : ℂ) * (E.res g z k k - blockResolvent E.B z k k) =
              (∑ k : Fin N, (E.s a.1 k : ℂ) * E.res g z k k) -
                ∑ k : Fin N, (E.s a.1 k : ℂ) * blockResolvent E.B z k k := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
          rw [hsub_s, hsplit_s]
          have hcomb : (∑ k : {k // k ∉ C}, (E.s a.1 k.1 : ℂ) * (E.res g z k.1 k.1 - R k k)) +
              (∑ k : {k // k ∉ C}, ((E.s a.1 k.1 - μk k : ℝ) : ℂ) * R k k) -
              (∑ k : {k // k ∉ C}, R k k * ((‖hermOfCoord g a.1 k.1‖ ^ 2 - μk k : ℝ) : ℂ)) =
              (∑ k : {k // k ∉ C}, (E.s a.1 k.1 : ℂ) * E.res g z k.1 k.1) -
                ∑ k : {k // k ∉ C}, R k k * ((‖hermOfCoord g a.1 k.1‖ ^ 2 : ℝ) : ℂ) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
          linear_combination -hcomb
        · rfl
      rw [Matrix.sub_apply, hGC_inv_ab, hMC_ab, hquad_exp, hdiag_split]
      dsimp only [detTerm, flTerm]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte] at hdiag_id ⊢; linear_combination hdiag_id
      · simp only [hab, ↓reduceIte]; ring
    have hT2 : ‖resolventTransform (semicircleReal 0 1) z -
        ∑ k : Fin N, (E.s a.1 k : ℂ) * blockResolvent E.B z k k‖ ≤
        c₃ / N + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) *
          (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by
      rw [norm_sub_rev, ← hbt]
      refine (norm_sum_s_mul_blockResolvent_sub_le E (E.isHermitian_blockTotal g)
        ((by rwa [hbt] : ‖E.blockTotal g‖ ≤ 1 / 8).trans (by norm_num))
        (sum_norm_blockTotal_diag_le hg_supp)
        (sum_norm_blockTotal_sq_le hg_supp) hz a.1).trans_eq ?_; ring
    have hT3 : ‖∑ k : {k // k ∈ C}, (E.s a.1 k.1 : ℂ) * E.res g z k.1 k.1‖ ≤
        12 * c₂ / (N * z.re) := by
      have hG_diag (k : {k // k ∈ C}) : ‖E.res g z k.1 k.1‖ ≤ 4 / z.re :=
        (Matrix.norm_apply_le_l2_opNorm GC k k).trans hGC_op
      calc ‖∑ k : {k // k ∈ C}, (E.s a.1 k.1 : ℂ) * E.res g z k.1 k.1‖
          ≤ ∑ _k : {k // k ∈ C}, ((c₂ / N) * (4 / z.re)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (E.hs_nonneg _ _)]
              exact mul_le_mul (E.hs_le a.1 k.1) (hG_diag k) (norm_nonneg _) (by positivity))
        _ = (Fintype.card {k // k ∈ C} : ℝ) * ((c₂ / N) * (4 / z.re)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * ((c₂ / N) * (4 / z.re)) := mul_le_mul_of_nonneg_right hcardC (by positivity)
        _ = 12 * c₂ / (N * z.re) := by ring
    have hT4 : ‖∑ k : {k // k ∉ C}, (E.s a.1 k.1 : ℂ) * (E.res g z k.1 k.1 - R k k)‖ ≤
        90 * c₂ * z.re * I_G / (N * z.im) := by
      have hsub_kk (k : {k // k ∉ C}) : E.res g z k.1 k.1 - R k k =
          ∑ c : {c // c ∈ C}, ∑ d : {d // d ∈ C},
            E.res g z k.1 c.1 * GC⁻¹ c d * E.res g z d.1 k.1 := by
        have h := congrFun (congrFun (submatrix_inv_sub_smul_one_sub_minor
          (E.isHermitian_mat g) hz.ne' C) k) k
        rw [Finset.sum_comm]
        simpa only [GC, R, E.res_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply,
          Finset.sum_mul] using h
      have hcd_sum (c d : {c // c ∈ C}) :
          ∑ k : {k // k ∉ C}, ‖E.res g z k.1 c.1‖ * ‖E.res g z d.1 k.1‖ ≤ I_G / z.im := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {k // k ∉ C})
          (fun k ↦ ‖E.res g z k.1 c.1‖) (fun k ↦ ‖E.res g z d.1 k.1‖)
        have hcol := (sum_compl_sq_le_ward E g hz C c.1 (hdiag_im c.1)).1
        have hrow := (sum_compl_sq_le_ward E g hz C d.1 (hdiag_im d.1)).2
        refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).mp ?_
        calc (∑ k : {k // k ∉ C}, ‖E.res g z k.1 c.1‖ * ‖E.res g z d.1 k.1‖) ^ 2
            ≤ (∑ k : {k // k ∉ C}, ‖E.res g z k.1 c.1‖ ^ 2) *
                (∑ k : {k // k ∉ C}, ‖E.res g z d.1 k.1‖ ^ 2) := hcs
          _ ≤ (I_G / z.im) * (I_G / z.im) :=
              mul_le_mul hcol hrow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
          _ = (I_G / z.im) ^ 2 := by ring
      have hnorm_sum : ∑ k : {k // k ∉ C}, ‖E.res g z k.1 k.1 - R k k‖ ≤
          90 * z.re * I_G / z.im := by
        calc ∑ k : {k // k ∉ C}, ‖E.res g z k.1 k.1 - R k k‖
            ≤ ∑ k : {k // k ∉ C}, ∑ c : {c // c ∈ C}, ∑ d : {d // d ∈ C},
                (10 * z.re) * (‖E.res g z k.1 c.1‖ * ‖E.res g z d.1 k.1‖) :=
              Finset.sum_le_sum fun k _ ↦ by
                rw [hsub_kk k]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_))
                rw [norm_mul, norm_mul, mul_comm ‖E.res g z k.1 c.1‖, mul_assoc]
                exact mul_le_mul_of_nonneg_right
                  ((Matrix.norm_apply_le_l2_opNorm GC⁻¹ c d).trans hGC_inv_op) (by positivity)
          _ = ∑ c : {c // c ∈ C}, ∑ d : {d // d ∈ C},
                (10 * z.re) * ∑ k : {k // k ∉ C}, ‖E.res g z k.1 c.1‖ * ‖E.res g z d.1 k.1‖ := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ ↦ ?_
              rw [← Finset.mul_sum]
          _ ≤ ∑ _c : {c // c ∈ C}, ∑ _d : {d // d ∈ C}, ((10 * z.re) * (I_G / z.im)) :=
              Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦
                mul_le_mul_of_nonneg_left (hcd_sum c d) (by positivity)
          _ = (Fintype.card {c // c ∈ C} : ℝ) ^ 2 * ((10 * z.re) * (I_G / z.im)) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 3 ^ 2 * ((10 * z.re) * (I_G / z.im)) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardC 2) (by positivity)
          _ = 90 * z.re * I_G / z.im := by ring
      calc ‖∑ k : {k // k ∉ C}, (E.s a.1 k.1 : ℂ) * (E.res g z k.1 k.1 - R k k)‖
          ≤ ∑ k : {k // k ∉ C}, (c₂ / N) * ‖E.res g z k.1 k.1 - R k k‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (E.hs_nonneg _ _)]
              exact mul_le_mul_of_nonneg_right (E.hs_le a.1 k.1) (norm_nonneg _))
        _ = (c₂ / N) * ∑ k : {k // k ∉ C}, ‖E.res g z k.1 k.1 - R k k‖ := by rw [← Finset.mul_sum]
        _ ≤ (c₂ / N) * (90 * z.re * I_G / z.im) :=
            mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
        _ = 90 * c₂ * z.re * I_G / (N * z.im) := by ring
    have hT5 : ‖∑ k : {k // k ∉ C}, ((E.s a.1 k.1 - μk k : ℝ) : ℂ) * R k k‖ ≤
        8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re := by
      have hmatch (k : {k // k ∉ C}) :
          |E.s a.1 k.1 - μk k| ≤ 2 * C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4) := by
        rw [abs_sub_comm]
        have hmom := hermOfCoord_cut_moments E (fun _ ↦ 0) a.2 k.2
        simpa only [μk, hmom.2.2.2.1] using hmom.2.2.2.2.2.1
      calc ‖∑ k : {k // k ∉ C}, ((E.s a.1 k.1 - μk k : ℝ) : ℂ) * R k k‖
          ≤ ∑ _k : {k // k ∉ C},
              ((2 * C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) * (4 / z.re)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (hmatch k) (hR_bdd k k) (norm_nonneg _) (by positivity))
        _ = (Fintype.card {k // k ∉ C} : ℝ) *
              ((2 * C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) * (4 / z.re)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * ((2 * C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) * (4 / z.re)) :=
            mul_le_mul_of_nonneg_right hcardCc (by positivity)
        _ = 8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re := by
            have hpow : (N : ℝ) * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4) =
                (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) := by
              rw [mul_comm, ← Real.rpow_add_one hNpos.ne']; congr 1; ring
            calc (N : ℝ) * ((2 * C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) * (4 / z.re))
                = 8 * C_v * ((N : ℝ) * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) / z.re := by ring
              _ = 8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re := by rw [hpow]
    have hT8 : ‖∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1‖ ≤
        (C_M / N) * Real.sqrt (I_G / (N * z.im)) := by
      have h1 := norm_star_dotProduct_res_mulVec_le hRherm hz (by positivity)
        (hM2_col a) (hM2_col b) hI hR_im
      have heq : ∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1 =
          star (fun k : {k // k ∉ C} ↦ E.M₂ k.1 a.1) ⬝ᵥ
            (R *ᵥ (fun l : {l // l ∉ C} ↦ E.M₂ l.1 b.1)) := by
        rw [dotProduct]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hs := congrFun (congrFun E.hM₂_herm.eq a.1) k.1
        rw [Matrix.conjTranspose_apply] at hs
        simp only [Pi.star_apply, hs, Matrix.mulVec, dotProduct]
      rw [heq]
      refine h1.trans ?_
      calc (C_M / (N : ℝ) ^ 2) * Real.sqrt ((Fintype.card {k // k ∉ C} : ℝ) * (I_G / z.im))
          ≤ (C_M / (N : ℝ) ^ 2) * Real.sqrt ((N : ℝ) * (I_G / z.im)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hcardCc
              (by positivity))) (by positivity)
        _ = (C_M / N) * Real.sqrt (I_G / (N * z.im)) := by
            have hrt : Real.sqrt ((N : ℝ) * (I_G / z.im)) / N =
                Real.sqrt (I_G / (N * z.im)) := by
              refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
              rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
              field_simp [hNpos.ne', hz.ne']
            calc (C_M / (N : ℝ) ^ 2) * Real.sqrt ((N : ℝ) * (I_G / z.im))
                = (C_M / N) * (Real.sqrt ((N : ℝ) * (I_G / z.im)) / N) := by ring
              _ = (C_M / N) * Real.sqrt (I_G / (N * z.im)) := by rw [hrt]
    have hdet_le : ‖detTerm‖ ≤ ε_det - C_M / N := by
      dsimp only [detTerm]
      have hdiag_bd : ‖if a = b then
            (resolventTransform (semicircleReal 0 1) z -
              ∑ k : Fin N, (E.s a.1 k : ℂ) * blockResolvent E.B z k k) +
            (∑ k : {k // k ∈ C}, (E.s a.1 k.1 : ℂ) * E.res g z k.1 k.1) +
            (∑ k : {k // k ∉ C}, (E.s a.1 k.1 : ℂ) * (E.res g z k.1 k.1 - R k k)) +
            (∑ k : {k // k ∉ C}, ((E.s a.1 k.1 - μk k : ℝ) : ℂ) * R k k)
          else 0‖ ≤
          (c₃ / N + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) *
            (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24)) +
          12 * c₂ / (N * z.re) + 90 * c₂ * z.re * I_G / (N * z.im) +
          8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re := by
        split_ifs
        · exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add hT2 hT3)) hT4)) hT5)
        · rw [norm_zero]; positivity
      exact ((norm_sub_le _ _).trans (add_le_add hdiag_bd hT8)).trans_eq
        (by dsimp only [ε_det]; ring)
    have hfl_le : ‖flTerm‖ ≤ τ_D + τ_Q + 2 * τ_M := by
      dsimp only [flTerm]
      have hD : ‖if a = b then -(∑ k : {k // k ∉ C}, R k k *
          ((‖hermOfCoord g a.1 k.1‖ ^ 2 - μk k : ℝ) : ℂ)) else 0‖ ≤ τ_D := by
        split_ifs
        · rw [norm_neg]; exact hldi.2.2 a
        · rw [norm_zero]; exact (norm_nonneg _).trans (hldi.2.2 a)
      have hQ := hldi.2.1 a b
      have hM1 := (hldi.1 a b).1
      have hM2 := (hldi.1 a b).2
      exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add hD hQ)) hM1)) hM2)).trans_eq (by ring)
    refine ⟨hid_main, ?_, hdet_le, hfl_le⟩
    exact ((norm_add_le _ _).trans (add_le_add (E.hM₂_diag a.1) hdet_le)).trans_eq (by ring)
  refine ⟨fun i a b ↦ ?_, fun i hiB ↦ ?_, fun i j hij ↦ ?_⟩
  · have hc := hcore i a b
    rw [hc.1]
    have hT1 : ‖E.mat g a.1 b.1 - E.B a.1 b.1‖ ≤
        (C_M + Real.sqrt C_M) / N + 2 * (N : ℝ) ^ (-stage2DiagExp ε) := by
      have hadj : twoStepAdj E.T a.1 b.1 :=
        heq_rel.trans (heq_rel.symm (hcomp_adj a.2)) (hcomp_adj b.2)
      rw [← hbt, E.mat_def, E.blockTotal_def]; simp only [Matrix.add_apply]
      by_cases hbv : a.1 ∈ blockVerts E.T ∧ b.1 ∈ blockVerts E.T
      · rw [ite_eq_left ⟨hbv.1, hbv.2, hadj⟩,
          show hermOfCoord g a.1 b.1 + (E.B a.1 b.1 + E.M₂ a.1 b.1) -
            (E.B a.1 b.1 + hermOfCoord g a.1 b.1) = E.M₂ a.1 b.1 by ring]
        exact (hM2_entry a.1 b.1).trans (le_add_of_nonneg_right (by positivity))
      · have hab_eq : a.1 = b.1 := by
          by_contra hne; apply hbv; constructor
          · by_contra ha_not
            have hcomp := comp_eq_singleton_of_notMem_blockVerts ha_not
            have hb_mem : b.1 ∈ comp E.T a.1 := (hcomp_mem a.1 b.1).mpr hadj
            rw [hcomp, Finset.mem_singleton] at hb_mem; exact hne hb_mem.symm
          · by_contra hb_not
            have hcomp := comp_eq_singleton_of_notMem_blockVerts hb_not
            have ha_mem : a.1 ∈ comp E.T b.1 := (hcomp_mem b.1 a.1).mpr (heq_rel.symm hadj)
            rw [hcomp, Finset.mem_singleton] at ha_mem; exact hne ha_mem
        rw [ite_eq_right fun h ↦ hbv ⟨h.1, h.2.1⟩,
          show hermOfCoord g a.1 b.1 + (E.B a.1 b.1 + E.M₂ a.1 b.1) - (E.B a.1 b.1 + 0) =
            E.M₂ a.1 b.1 + hermOfCoord g a.1 b.1 by ring, hab_eq]
        exact (norm_add_le _ _).trans
          (add_le_add (hM2_entry b.1 b.1) (norm_hermOfCoord_diag_le_of_support hg_supp b.1))
    calc ‖(E.mat g a.1 b.1 - E.B a.1 b.1) + _ + _‖
        ≤ ‖E.mat g a.1 b.1 - E.B a.1 b.1‖ + (ε_det - C_M / N) + (τ_D + τ_Q + 2 * τ_M) :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hc.2.2.1))
            hc.2.2.2)
      _ ≤ ((C_M + Real.sqrt C_M) / N + 2 * (N : ℝ) ^ (-stage2DiagExp ε)) +
            (ε_det - C_M / N) + (τ_D + τ_Q + 2 * τ_M) := by linarith [hT1]
      _ = ε_R := by dsimp only [ε_R, ε_F]; ring
  · have hC_eq : comp E.T i = {i} := comp_eq_singleton_of_notMem_blockVerts hiB
    have hiC : i ∈ comp E.T i := by rw [hC_eq]; exact Finset.mem_singleton_self i
    have hc := hcore i ⟨i, hiC⟩ ⟨i, hiC⟩
    let C := comp E.T i
    let R := ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
      (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
    let μk (k : {k // k ∉ C}) : ℝ :=
      (∫ x, x ^ 2 ∂(E.ν (i, k.1))) + ∫ x, x ^ 2 ∂(E.ν (k.1, i))
    have hGC_11 : (((E.res g z).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
        (Subtype.val : {a // a ∈ C} → Fin N))⁻¹) ⟨i, hiC⟩ ⟨i, hiC⟩ = (E.res g z i i)⁻¹ := by
      have hu : IsUnit ((E.res g z).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
          (Subtype.val : {a // a ∈ C} → Fin N)) := by
        rw [E.res_def]; exact isUnit_submatrix_inv_sub_smul_one (E.isHermitian_mat g) hz.ne' C
      have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        hu)) ⟨i, hiC⟩) ⟨i, hiC⟩
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single ⟨i, hiC⟩
        (fun x _ hx ↦ (hx (Subtype.ext (Finset.mem_singleton.mp (hC_eq ▸ x.2)))).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim)] at hmul
      simp only [Matrix.submatrix_apply] at hmul
      exact eq_inv_of_mul_eq_one_left hmul
    have hMC_11 : (((blockResolvent E.B z).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
        (Subtype.val : {a // a ∈ C} → Fin N))⁻¹) ⟨i, hiC⟩ ⟨i, hiC⟩ =
        (blockResolvent E.B z i i)⁻¹ := by
      have hMii := blockResolvent_B_diag_eq_of_notMem E hz hiB
      have hB_blk : ∀ x ∈ C, ∀ y ∉ C, E.B x y = 0 := fun x hx _ _ ↦ by
        have hx' : x ∈ comp E.T i := hx
        rw [hC_eq, Finset.mem_singleton] at hx'
        rw [hx']; exact E.b_eq_zero_of_notMem_blockVerts hiB
      have hu : IsUnit ((blockResolvent E.B z).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
          (Subtype.val : {a // a ∈ C} → Fin N)) := by
        rw [blockResolvent_submatrix_eq E.hB_herm C hB_blk hz, blockResolvent_def]
        exact Matrix.isUnit_nonsing_inv_iff.mpr
          (isUnit_sub_blockResolvent_shift (E.hB_herm.submatrix _) hz)
      have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        hu)) ⟨i, hiC⟩) ⟨i, hiC⟩
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single ⟨i, hiC⟩
        (fun x _ hx ↦ (hx (Subtype.ext (Finset.mem_singleton.mp (hC_eq ▸ x.2)))).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim)] at hmul
      simp only [Matrix.submatrix_apply] at hmul
      exact eq_inv_of_mul_eq_one_left hmul
    have hce := rowCondExp_inv_minorRes_eq E hz.ne' hiB (Finset.notMem_empty i) g
    have hfl_eq : rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g =
        hermOfCoord g i i +
        (-(∑ k : {k // k ∉ C}, R k k * ((‖hermOfCoord g i k.1‖ ^ 2 - μk k : ℝ) : ℂ)) -
          (∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
            (if i = i ∧ k = l then (0 : ℂ) else R k l) *
              hermOfCoord g i k.1 * star (hermOfCoord g i l.1)) -
          (∑ k : {k // k ∉ C}, hermOfCoord g i k.1 * ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 i) -
          (∑ l : {l // l ∉ C}, star (hermOfCoord g i l.1) *
            ∑ k : {k // k ∉ C}, E.M₂ i k.1 * R k l)) := by
      have hce_res : rowCondExp E i (fun g' ↦ (E.res g' z i i)⁻¹) g =
          E.M₂ i i - z - (∑ k : {k // k ∉ C}, (μk k : ℂ) * R k k) -
          (∑ k : {k // k ∉ C}, E.M₂ i k.1 * ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 i) := by
        have hfun : (fun g' ↦ (E.res g' z i i)⁻¹) = (fun g' ↦ (gMinRes E g' z ∅ i i)⁻¹) :=
          funext fun g' ↦ by rw [minorRes_empty]
        rw [hfun, hce]
        have hsing : insert i (∅ : Finset (Fin N)) = C := by dsimp only [C]; rw [hC_eq]; simp
        have hsum1 : ∑ k ∈ (insert i (∅ : Finset (Fin N)))ᶜ,
            (((∫ x, x ^ 2 ∂E.ν (i, k)) + ∫ x, x ^ 2 ∂E.ν (k, i) : ℝ) : ℂ) *
            gMinRes E g z (insert i ∅) k k = ∑ k : {k // k ∉ C}, (μk k : ℂ) * R k k := by
          rw [hsing, ← Finset.sum_coe_sort Cᶜ]
          refine Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mp k.2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mpr y.2⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦ ?_
          rw [minorRes_of_notMem E g z (Finset.mem_compl.mp k.2) (Finset.mem_compl.mp k.2)]
        have hsum2 : ∑ k ∈ (insert i (∅ : Finset (Fin N)))ᶜ,
            ∑ l ∈ (insert i (∅ : Finset (Fin N)))ᶜ,
            E.M₂ i k * gMinRes E g z (insert i ∅) k l * E.M₂ l i =
            ∑ k : {k // k ∉ C}, E.M₂ i k.1 * ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 i := by
          rw [hsing, ← Finset.sum_coe_sort Cᶜ]
          refine Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mp k.2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mpr y.2⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦ ?_
          rw [← Finset.sum_coe_sort Cᶜ, Finset.mul_sum]
          refine Finset.sum_bij (fun l _ ↦ ⟨l.1, Finset.mem_compl.mp l.2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mpr y.2⟩, Finset.mem_univ _, rfl⟩) fun l _ ↦ ?_
          rw [minorRes_of_notMem E g z (Finset.mem_compl.mp k.2) (Finset.mem_compl.mp l.2),
            mul_assoc]
        rw [hsum1, hsum2]
      have hGii_inv := hc.1
      simp only [Matrix.sub_apply, ite_true] at hGii_inv
      rw [hGC_11, hMC_11] at hGii_inv
      have hMii_inv : (blockResolvent E.B z i i)⁻¹ =
          -(z + resolventTransform (semicircleReal 0 1) z) := by
        rw [blockResolvent_B_diag_eq_of_notMem E hz hiB]
        have hq := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
        rw [semicircleResidual_def] at hq
        simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hq
        exact (eq_inv_of_mul_eq_one_left (by linear_combination -hq)).symm
      have hmat_ii : E.mat g i i - E.B i i = hermOfCoord g i i + E.M₂ i i := by
        rw [E.mat_def]; simp only [Matrix.add_apply]; ring
      have hsplit_s : ∑ k : Fin N, (E.s i k : ℂ) * E.res g z k k =
          (∑ k : {k // k ∈ C}, (E.s i k.1 : ℂ) * E.res g z k.1 k.1) +
            ∑ k : {k // k ∉ C}, (E.s i k.1 : ℂ) * E.res g z k.1 k.1 := by
        rw [← Finset.sum_add_sum_compl C, ← Finset.sum_coe_sort C, ← Finset.sum_coe_sort Cᶜ]
        congr 1
        exact Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mp k.2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mpr y.2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
      have hsub_s : ∑ k : Fin N, (E.s i k : ℂ) * (E.res g z k k - blockResolvent E.B z k k) =
          (∑ k : Fin N, (E.s i k : ℂ) * E.res g z k k) -
            ∑ k : Fin N, (E.s i k : ℂ) * blockResolvent E.B z k k := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hdiff_s : (∑ k : {k // k ∉ C}, (E.s i k.1 : ℂ) * (E.res g z k.1 k.1 - R k k)) +
          (∑ k : {k // k ∉ C}, ((E.s i k.1 - μk k : ℝ) : ℂ) * R k k) =
          (∑ k : {k // k ∉ C}, (E.s i k.1 : ℂ) * E.res g z k.1 k.1) -
            ∑ k : {k // k ∉ C}, (μk k : ℂ) * R k k := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
      rw [rowFluct_def, hce_res]
      rw [hMii_inv, hmat_ii, hsub_s, hsplit_s] at hGii_inv
      dsimp only [R, μk] at hdiff_s hGii_inv ⊢
      have htrue_q : (∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
          (if i = i ∧ k = l then (0 : ℂ) else ((E.mat g).submatrix
            (Subtype.val : {k // k ∉ C} → Fin N)
            (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l) *
            hermOfCoord g i k.1 * star (hermOfCoord g i l.1)) =
          ∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
            (if True ∧ k = l then (0 : ℂ) else ((E.mat g).submatrix
              (Subtype.val : {k // k ∉ C} → Fin N)
              (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l) *
              hermOfCoord g i k.1 * star (hermOfCoord g i l.1) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp
      rw [htrue_q]
      linear_combination hGii_inv + hdiff_s
    constructor
    · rw [hfl_eq]
      have hfl_b : ‖-∑ k : {k // k ∉ C}, R k k * ((‖hermOfCoord g i k.1‖ ^ 2 - μk k : ℝ) : ℂ) -
          (∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
            (if i = i ∧ k = l then (0 : ℂ) else R k l) *
              hermOfCoord g i k.1 * star (hermOfCoord g i l.1)) -
          (∑ k : {k // k ∉ C}, hermOfCoord g i k.1 * ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 i) -
          (∑ l : {l // l ∉ C}, star (hermOfCoord g i l.1) *
            ∑ k : {k // k ∉ C}, E.M₂ i k.1 * R k l)‖ ≤ τ_D + τ_Q + 2 * τ_M := by
        have h := hc.2.2.2; simpa only [ite_true] using h
      dsimp only [ε_F]
      exact ((norm_add_le _ _).trans
        (add_le_add (norm_hermOfCoord_diag_le_of_support hg_supp i) hfl_b)).trans_eq (by ring)
    · have hGii_inv := hc.1
      simp only [Matrix.sub_apply, ite_true] at hGii_inv
      rw [hGC_11, hMC_11] at hGii_inv
      have hmat_ii : E.mat g i i - E.B i i = hermOfCoord g i i + E.M₂ i i := by
        rw [E.mat_def]; simp only [Matrix.add_apply]; ring
      have hsub_eq : ((E.res g z i i)⁻¹ - (blockResolvent E.B z i i)⁻¹) +
          (∑ k : Fin N, (E.s i k : ℂ) * (E.res g z k k - blockResolvent E.B z k k)) -
          rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g = E.M₂ i i +
            ((resolventTransform (semicircleReal 0 1) z -
              ∑ k : Fin N, (E.s i k : ℂ) * blockResolvent E.B z k k) +
            (∑ k : {k // k ∈ C}, (E.s i k.1 : ℂ) * E.res g z k.1 k.1) +
            (∑ k : {k // k ∉ C}, (E.s i k.1 : ℂ) * (E.res g z k.1 k.1 - R k k)) +
            (∑ k : {k // k ∉ C}, ((E.s i k.1 - μk k : ℝ) : ℂ) * R k k) -
            (∑ k : {k // k ∉ C}, E.M₂ i k.1 * ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 i)) := by
        rw [hGii_inv, hmat_ii, hfl_eq]
        dsimp only [R, μk]
        have htrue_q : (∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
            (if i = i ∧ k = l then (0 : ℂ) else ((E.mat g).submatrix
              (Subtype.val : {k // k ∉ C} → Fin N)
              (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l) *
              hermOfCoord g i k.1 * star (hermOfCoord g i l.1)) =
            ∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
              (if True ∧ k = l then (0 : ℂ) else ((E.mat g).submatrix
                (Subtype.val : {k // k ∉ C} → Fin N)
                (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l) *
                hermOfCoord g i k.1 * star (hermOfCoord g i l.1) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp
        rw [htrue_q]; ring
      rw [hsub_eq]
      simpa only [↓reduceIte] using hc.2.1
  · let C := comp E.T i
    have hiC : i ∈ C := (hcomp_mem i i).mpr (heq_rel.refl i)
    have hjC : j ∉ C := fun h ↦ hij (hcomp_adj h)
    let R := ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
      (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
    have hmin_off := hmin_all i
    have hmin_bdd := ((mem_minorOffBdd_iff E z C I_G (4 / z.re) M_off g).mp hmin_off).1
    have hR_im := ((mem_minorBdd_iff E z C I_G (4 / z.re) g).mp hmin_bdd).1
    have hR_bdd := ((mem_minorBdd_iff E z C I_G (4 / z.re) g).mp hmin_bdd).2
    have hL_bd := ((mem_strongPointLdi_iff E z I_G (4 / z.re) M_off τ_L τ_M τ_Q τ_D g).mp
      hg_ldi i).1 hmin_off
    have hmin0 := minorBdd_of_entrywise_close E (by rwa [hbt]) hre hz hz2
      (by simpa only [hbt] using hclose) i
    have hGC_op : ‖(E.res g z).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
        (Subtype.val : {a // a ∈ C} → Fin N)‖ ≤ 4 / z.re := hmin0.1
    have hRherm : ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N)).IsHermitian :=
      (E.isHermitian_mat g).submatrix _
    have hcardC : (Fintype.card {a // a ∈ C} : ℝ) ≤ 3 := by
      rw [Fintype.card_coe]; exact_mod_cast card_comp_le_three_of_goodGraph E.hT i
    have hoff := res_offblock_eq_neg_mul (E.isHermitian_mat g) hz.ne' C hiC hjC
    rw [E.res_def, hoff, norm_neg]
    have hH_off (a : {a // a ∈ C}) (k : {k // k ∉ C}) :
        E.mat g a.1 k.1 = hermOfCoord g a.1 k.1 + E.M₂ a.1 k.1 := by
      have hna : ¬ twoStepAdj E.T a.1 k.1 := fun h ↦ k.2
        ((hcomp_mem i k.1).mpr (heq_rel.trans (hcomp_adj a.2) h))
      rw [E.mat_def]; simp [Matrix.add_apply, E.b_eq_zero_of_not_twoStepAdj hna]
    have hM2_lin (a : {a // a ∈ C}) :
        ‖∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k ⟨j, hjC⟩‖ ≤
          Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im)) := by
      have hM2_row : ∑ k : {k // k ∉ C}, ‖E.M₂ a.1 k.1‖ ^ 2 ≤ C_M / (N : ℝ) ^ 2 := by
        have hsub : ∑ k : {k // k ∉ C}, ‖E.M₂ a.1 k.1‖ ^ 2 = ∑ k ∈ Cᶜ, ‖E.M₂ a.1 k‖ ^ 2 := by
          rw [← Finset.sum_coe_sort Cᶜ]
          exact Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mpr k.2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mp y.2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
        rw [hsub]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_erase.mpr
          ⟨fun hka ↦ Finset.mem_compl.mp hk (hka ▸ a.2), Finset.mem_univ k⟩)
          (fun _ _ _ ↦ sq_nonneg _)).trans (E.hM₂_row a.1)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {k // k ∉ C})
        (fun k ↦ ‖E.M₂ a.1 k.1‖) (fun k ↦ ‖R k ⟨j, hjC⟩‖)
      have hcol : ∑ k : {k // k ∉ C}, ‖R k ⟨j, hjC⟩‖ ^ 2 ≤ I_G / z.im := by
        dsimp only [R]; rw [sum_norm_inv_sub_smul_one_col_sq hRherm hz.ne' ⟨j, hjC⟩]
        exact div_le_div_of_nonneg_right (hR_im ⟨j, hjC⟩) hz.le
      refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by positivity)]
      calc ‖∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k ⟨j, hjC⟩‖ ^ 2
          ≤ (∑ k : {k // k ∉ C}, ‖E.M₂ a.1 k.1‖ * ‖R k ⟨j, hjC⟩‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])) 2
        _ ≤ (∑ k : {k // k ∉ C}, ‖E.M₂ a.1 k.1‖ ^ 2) * ∑ k : {k // k ∉ C}, ‖R k ⟨j, hjC⟩‖ ^ 2 := hcs
        _ ≤ (C_M / (N : ℝ) ^ 2) * (I_G / z.im) :=
            mul_le_mul hM2_row hcol (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = C_M * I_G / ((N : ℝ) ^ 2 * z.im) := by ring
    have hpeel (a : {a // a ∈ C}) :
        ‖∑ k : {k // k ∉ C}, E.mat g a.1 k.1 * R k ⟨j, hjC⟩‖ ≤
          (τ_L + Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im))) +
          (4 / z.re) * ∑ b ∈ comp E.T j, ‖hermOfCoord g a.1 b‖ := by
      have hsplit1 : ∑ k : {k // k ∉ C}, E.mat g a.1 k.1 * R k ⟨j, hjC⟩ =
          (∑ k ∈ Finset.univ.filter (fun k : {k // k ∉ C} ↦ ¬ twoStepAdj E.T k.1 j),
            hermOfCoord g a.1 k.1 * R k ⟨j, hjC⟩) +
          (∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k ⟨j, hjC⟩) +
          (∑ k ∈ Finset.univ.filter (fun k : {k // k ∉ C} ↦ twoStepAdj E.T k.1 j),
            hermOfCoord g a.1 k.1 * R k ⟨j, hjC⟩) := by
        have h1 : ∑ k : {k // k ∉ C}, E.mat g a.1 k.1 * R k ⟨j, hjC⟩ =
            (∑ k : {k // k ∉ C}, hermOfCoord g a.1 k.1 * R k ⟨j, hjC⟩) +
            (∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k ⟨j, hjC⟩) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hH_off a k, add_mul]
        have h2 := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k : {k // k ∉ C} ↦ twoStepAdj E.T k.1 j)
          (fun k ↦ hermOfCoord g a.1 k.1 * R k ⟨j, hjC⟩)).symm
        rw [h1, h2]; ring
      have hblk_j : ‖∑ k ∈ Finset.univ.filter (fun k : {k // k ∉ C} ↦ twoStepAdj E.T k.1 j),
            hermOfCoord g a.1 k.1 * R k ⟨j, hjC⟩‖ ≤
          (4 / z.re) * ∑ b ∈ comp E.T j, ‖hermOfCoord g a.1 b‖ := by
        have hsub_j : ∑ k ∈ Finset.univ.filter (fun k : {k // k ∉ C} ↦ twoStepAdj E.T k.1 j),
            ‖hermOfCoord g a.1 k.1‖ = ∑ b ∈ comp E.T j, ‖hermOfCoord g a.1 b‖ := by
          refine Finset.sum_bij (fun k _ ↦ k.1) (fun k hk ↦ ?_)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
          · exact (hcomp_mem j k.1).mpr (heq_rel.symm (Finset.mem_filter.mp hk).2)
          · have hbC : b ∉ C := fun h ↦
              hij (heq_rel.trans (hcomp_adj h) (heq_rel.symm (hcomp_adj hb)))
            exact ⟨⟨b, hbC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_rel.symm (hcomp_adj hb)⟩,
              rfl⟩
        calc ‖∑ k ∈ Finset.univ.filter (fun k : {k // k ∉ C} ↦ twoStepAdj E.T k.1 j),
                hermOfCoord g a.1 k.1 * R k ⟨j, hjC⟩‖
            ≤ ∑ k ∈ Finset.univ.filter (fun k : {k // k ∉ C} ↦ twoStepAdj E.T k.1 j),
                ‖hermOfCoord g a.1 k.1‖ * (4 / z.re) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left (hR_bdd k ⟨j, hjC⟩) (norm_nonneg _))
          _ = (4 / z.re) * ∑ k ∈ Finset.univ.filter (fun k : {k // k ∉ C} ↦ twoStepAdj E.T k.1 j),
                ‖hermOfCoord g a.1 k.1‖ := by rw [← Finset.sum_mul, mul_comm]
          _ = (4 / z.re) * ∑ b ∈ comp E.T j, ‖hermOfCoord g a.1 b‖ := by rw [hsub_j]
      rw [hsplit1]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (hL_bd a ⟨j, hjC⟩) (hM2_lin a))) hblk_j)
    have hsum_comp : ∑ a : {a // a ∈ C}, ∑ b ∈ comp E.T j, ‖hermOfCoord g a.1 b‖ =
        ∑ a ∈ comp E.T i, ∑ b ∈ comp E.T j, ‖hermOfCoord g a b‖ :=
      Finset.sum_coe_sort (comp E.T i) (fun a ↦ ∑ b ∈ comp E.T j, ‖hermOfCoord g a b‖)
    calc ‖∑ a : {a // a ∈ C}, (E.mat g - z • 1)⁻¹ i a.1 *
            ∑ k : {k // k ∉ C}, E.mat g a.1 k.1 * R k ⟨j, hjC⟩‖
        ≤ ∑ a : {a // a ∈ C}, (4 / z.re) *
            ((τ_L + Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im))) +
              (4 / z.re) * ∑ b ∈ comp E.T j, ‖hermOfCoord g a.1 b‖) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ by
            rw [norm_mul]
            exact mul_le_mul (by
              have hpt := (Matrix.norm_apply_le_l2_opNorm
                ((E.res g z).submatrix (Subtype.val : {x // x ∈ C} → Fin N)
                  (Subtype.val : {x // x ∈ C} → Fin N)) ⟨i, hiC⟩ a).trans hGC_op
              simpa only [E.res_def, Matrix.submatrix_apply] using hpt) (hpeel a)
              (norm_nonneg _) (by positivity))
      _ = (Fintype.card {a // a ∈ C} : ℝ) *
            ((4 / z.re) * (τ_L + Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im)))) +
          (16 / z.re ^ 2) * ∑ a : {a // a ∈ C}, ∑ b ∈ comp E.T j, ‖hermOfCoord g a.1 b‖ := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, ← mul_assoc, ← Finset.mul_sum]
          congr 1; ring
      _ ≤ 3 * ((4 / z.re) * (τ_L + Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im)))) +
          (16 / z.re ^ 2) * ∑ a ∈ comp E.T i, ∑ b ∈ comp E.T j, ‖hermOfCoord g a b‖ := by
          rw [hsum_comp]
          exact add_le_add (mul_le_mul_of_nonneg_right hcardC (by positivity)) le_rfl
      _ = ε_O + (16 / z.re ^ 2) * ∑ a ∈ comp E.T i, ∑ b ∈ comp E.T j, ‖hermOfCoord g a b‖ := by
          dsimp only [ε_O]; ring

end

end ProbabilityTheory
