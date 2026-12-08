module

public import PaperLib.Combinatorics.AssociationScheme.BoseMesner
public import PaperLib.Combinatorics.Digraph.ExpanderMixing

import TauCeti.Analysis.Matrix.Normal

/-!
# Low-Rank Commutativity and Rank-6 Lower Bound for Directed Strongly Regular Graphs

Elementary proof that every finite association scheme of rank at most $5$ is commutative,
together with the real-spectrum characterization of Hermitian matrices among normal matrices and
the resulting non-commutativity and rank-$\ge 6$ lower bound for loopless directed strongly regular
graphs whose adjacency matrix lies in a Bose--Mesner algebra.

## Main declarations

* `IsAssociationScheme.isCommAssociationScheme_of_card_le_five`: every finite association scheme of
  rank at most $5$ is commutative.
* `Matrix.isHermitian_of_isStarNormal_of_eigenvalue_im_eq_zero`: every normal complex matrix with
  real eigenvalues is Hermitian.
* `IsAssociationScheme.not_isCommAssociationScheme_of_dsrg`: a loopless DSRG with $0 < t < k$
  cannot belong to the Bose--Mesner algebra of a commutative association scheme.
* `IsAssociationScheme.six_le_card_of_dsrg`: every association scheme whose Bose--Mesner algebra
  contains a loopless DSRG with $0 < t < k$ has rank at least $6$.
* `AssociationScheme.exists_looped_dsrg_in_comm_scheme`: sharpness witness for `D.IsLoopless`.
-/

@[expose] public section

open scoped Matrix
open AssociationScheme
open PaperLib.Digraph (adjMatrix adjMatrix_apply)

/-! ### Section 1: Commutativity of Association Schemes of Rank at Most 5 -/

section RankLeFiveCommutativity

private lemma conj_unitary_mul {X : Type*} [Fintype X] [DecidableEq X]
    {U A B : Matrix X X ℂ} (hU : U ∈ Matrix.unitaryGroup X ℂ) :
    (star U * A * U) * (star U * B * U) = star U * (A * B) * U := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U (star U), Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul]

private lemma conj_unitary_symm {X : Type*} [Fintype X] [DecidableEq X]
    {U A D : Matrix X X ℂ} (hU : U ∈ Matrix.unitaryGroup X ℂ) (h : star U * A * U = D) :
    A = U * D * star U := by
  rw [← h]; simp only [Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.mul_one]
  rw [← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul]

private lemma isHermitian_of_conj_diagonal_real {X : Type*} [Fintype X] [DecidableEq X]
    (U : Matrix X X ℂ) {d : X → ℂ} (hreal : ∀ x, (d x).im = 0) :
    (U * Matrix.diagonal d * star U).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
  simp only [star_mul, star_star, Matrix.mul_assoc]; congr 2
  rw [Matrix.star_eq_conjTranspose]; ext x y
  by_cases hxy : x = y
  · subst hxy; simp [Complex.conj_eq_iff_im.mpr (hreal x)]
  · simp [Matrix.conjTranspose_apply, hxy, Ne.symm hxy]

section MatrixTwoAntiInvolution

private lemma matrixTwo_anticomm_traceless (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.trace = 0) (hB : B.trace = 0) :
    A * B + B * A =
      (A 0 0 * B 0 0 * 2 + A 0 1 * B 1 0 + A 1 0 * B 0 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hA11 : A 1 1 = -A 0 0 :=
    eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace, Fin.sum_univ_two] using hA)
  have hB11 : B 1 1 = -B 0 0 :=
    eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace, Fin.sum_univ_two] using hB)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA11, hB11] <;> ring

private lemma matrixTwo_cayley_hamilton (B : Matrix (Fin 2) (Fin 2) ℂ) :
    B * B - B.trace • B + B.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

private lemma matrixTwo_smul_of_mul_zero_traceless {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.trace = 0) (hB : B.trace = 0) (hAne : A ≠ 0) (hAB : A * B = 0) :
    ∃ c : ℂ, B = c • A := by
  have hA11 : A 1 1 = -A 0 0 :=
    eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace, Fin.sum_univ_two] using hA)
  have hB11 : B 1 1 = -B 0 0 :=
    eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace, Fin.sum_univ_two] using hB)
  have e00 := congr_fun (congr_fun hAB 0) 0; have e01 := congr_fun (congr_fun hAB 0) 1
  have e10 := congr_fun (congr_fun hAB 1) 0; have e11 := congr_fun (congr_fun hAB 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply, hA11, hB11] at e00 e01 e10 e11
  have h1 : A 0 0 * B 0 1 = A 0 1 * B 0 0 := by linear_combination e01
  have h2 : A 1 0 * B 0 0 = A 0 0 * B 1 0 := by linear_combination e10
  have h3 : A 0 1 * B 1 0 = A 1 0 * B 0 1 := by linear_combination e00 - e11
  have hcases : A 0 0 ≠ 0 ∨ A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 := by
    by_contra! h; apply hAne; ext i j
    fin_cases i <;> fin_cases j <;> simp [hA11, h.1, h.2.1, h.2.2]
  rcases hcases with ha | hb | hc
  · refine ⟨B 0 0 / A 0 0, Matrix.ext fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul, hA11, hB11] <;>
      field_simp [ha]
    · linear_combination h1
    · linear_combination -h2
  · refine ⟨B 0 1 / A 0 1, Matrix.ext fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul, hA11, hB11] <;>
      field_simp [hb]
    · linear_combination -h1
    · linear_combination h3
    · linear_combination h1
  · refine ⟨B 1 0 / A 1 0, Matrix.ext fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul, hA11, hB11] <;>
      field_simp [hc]
    · linear_combination h2
    · linear_combination -h3
    · linear_combination -h2

private lemma matrixTwo_antiInvolution_props
    (τ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (h1 : τ 1 = 1) (hmul : ∀ A B, τ (A * B) = τ B * τ A) (hinv : ∀ A, τ (τ A) = A) :
    (∀ B, τ B = -B → B.trace = 0 ∧ B * B = (-B.det) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      Module.finrank ℂ (LinearMap.ker (τ + LinearMap.id)) ≠ 2 := by
  have hskew : ∀ B, τ B = -B →
      B.trace = 0 ∧ B * B = (-B.det) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun B hB ↦ by
    have htr : B.trace = 0 := by
      by_cases hBz : B = 0
      · simp [hBz]
      · have hch := matrixTwo_cayley_hamilton B
        have hch' := congr_arg τ hch
        simp only [map_add, map_sub, map_smul, hmul, h1, hB, neg_mul_neg, smul_neg, sub_neg_eq_add,
          map_zero] at hch'
        have hdiff : ((2 : ℂ) * B.trace) • B = 0 := by
          have : (B * B + B.trace • B + B.det • 1) - (B * B - B.trace • B + B.det • 1) = 0 := by
            rw [hch', hch, sub_self]
          convert this using 1; ext i j; simp; ring
        exact (mul_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hBz)).resolve_left two_ne_zero
    have hch := matrixTwo_cayley_hamilton B; rw [htr, zero_smul, sub_zero] at hch
    exact ⟨htr, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hch⟩
  refine ⟨hskew, fun hdim ↦ ?_⟩
  let Sym : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) := LinearMap.ker (τ - LinearMap.id)
  let Skew : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) := LinearMap.ker (τ + LinearMap.id)
  have hmemSym : ∀ M, M ∈ Sym ↔ τ M = M := fun M ↦ by simp [Sym, sub_eq_zero]
  have hmemSkew : ∀ M, M ∈ Skew ↔ τ M = -M := fun M ↦ by simp [Skew, add_eq_zero_iff_eq_neg]
  have hdisj : Disjoint Sym Skew := Submodule.disjoint_def.mpr fun M h1M h2M ↦
    (smul_eq_zero.mp ((two_smul ℂ M).trans (add_eq_zero_iff_neg_eq.mpr
      (((hmemSkew M).mp h2M).symm.trans ((hmemSym M).mp h1M))))).resolve_left two_ne_zero
  have hsup : Sym ⊔ Skew = ⊤ := eq_top_iff.mpr fun M _ ↦ by
    rw [show M = ((2 : ℂ)⁻¹ • (M + τ M)) + ((2 : ℂ)⁻¹ • (M - τ M)) by ext i j; simp; ring]
    exact Submodule.add_mem_sup ((hmemSym _).mpr (by simp [map_add, hinv, add_comm]))
      ((hmemSkew _).mpr (by simp only [map_smul, map_sub, hinv]; ext i j; simp; ring))
  have hSkew_dim : Module.finrank ℂ Skew = 2 := hdim
  have hSym_dim : Module.finrank ℂ Sym = 2 := by
    have htot := Submodule.finrank_sup_add_finrank_inf_eq Sym Skew
    rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, finrank_top] at htot
    have h4 : Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ) = 4 := by
      rw [Module.finrank_matrix]; norm_num
    omega
  let trSym : Sym →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ M.1.trace, map_add' := fun _ _ ↦ Matrix.trace_add _ _,
      map_smul' := fun _ _ ↦ by simp [Matrix.trace_smul] }
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker trSym) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker trSym
    have hle : Module.finrank ℂ (LinearMap.range trSym) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range trSym)
    omega
  obtain ⟨⟨⟨A, hAsym⟩, hAtr_ker⟩, hAne_sub⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have hAne : A ≠ 0 := fun h ↦ hAne_sub (Subtype.ext (Subtype.ext h))
  have hAtr : A.trace = 0 := hAtr_ker
  have hAtau : τ A = A := (hmemSym A).mp hAsym
  have h1mem : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Sym := (hmemSym 1).mpr h1
  have hSym_tr0_span : ∀ M ∈ Sym, M.trace = 0 → ∃ c : ℂ, M = c • A := fun M hMs hMtr ↦ by
    have hlin : ¬ LinearIndependent ℂ ![(⟨1, h1mem⟩ : Sym), ⟨A, hAsym⟩, ⟨M, hMs⟩] := fun hli ↦ by
      have hle := hli.fintype_card_le_finrank; simp [hSym_dim] at hle
    rw [Fintype.linearIndependent_iff] at hlin; push Not at hlin
    obtain ⟨c, hc, i, hi⟩ := hlin
    have hval : c 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + c 1 • A + c 2 • M = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using congr_arg Subtype.val hc
    have hc0 : c 0 = 0 := by
      simpa [Matrix.trace_add, Matrix.trace_smul, hAtr, hMtr] using congr_arg Matrix.trace hval
    rw [hc0, zero_smul, zero_add] at hval
    have hc2 : c 2 ≠ 0 := fun hc2z ↦ by
      rw [hc2z, zero_smul, add_zero] at hval
      have hc1 : c 1 = 0 := (smul_eq_zero.mp hval).resolve_right hAne
      fin_cases i <;> exact hi (by assumption)
    exact ⟨-(c 1 / c 2), by
      have : c 2 • M = (-c 1) • A := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hval
      calc M = (c 2)⁻¹ • (c 2 • M) := by rw [inv_smul_smul₀ hc2]
        _ = (-(c 1 / c 2)) • A := by rw [this, smul_smul]; congr 1; ring⟩
  have hAB_anti : ∀ B ∈ Skew, A * B + B * A = 0 := fun B hB ↦ by
    have hBt := (hmemSkew B).mp hB
    exact Submodule.disjoint_def.mp hdisj _
      (matrixTwo_anticomm_traceless A B hAtr (hskew B hBt).1 ▸ Submodule.smul_mem _ _ h1mem)
      ((hmemSkew _).mpr (by rw [map_add, hmul, hmul, hAtau, hBt]; ext i j; simp))
  have hcomm_span : ∀ B ∈ Skew, ∃ c : ℂ, A * B - B * A = c • A := fun B hB ↦
    hSym_tr0_span _ ((hmemSym _).mpr (by
        rw [map_sub, hmul, hmul, hAtau, (hmemSkew B).mp hB]; ext i j; simp; ring))
      (by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self])
  let b := Module.finBasisOfFinrankEq ℂ Skew hdim
  obtain ⟨c₀, hc₀⟩ := hcomm_span (b 0).1 (b 0).2
  obtain ⟨c₁, hc₁⟩ := hcomm_span (b 1).1 (b 1).2
  let Bsub : Skew := if c₀ = 0 then b 0 else c₁ • b 0 - c₀ • b 1
  have hBne : Bsub.1 ≠ 0 := fun h0 ↦ by
    have hsub0 : Bsub = 0 := Subtype.ext h0
    by_cases hz : c₀ = 0
    · simp only [Bsub, hz, ↓reduceIte] at hsub0; exact b.ne_zero 0 hsub0
    · simp only [Bsub, hz, ↓reduceIte] at hsub0
      exact hz (neg_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent ![c₁, -c₀]
        (by simpa [Fin.sum_univ_two, sub_eq_add_neg] using hsub0) 1))
  have hsub0 : A * Bsub.1 - Bsub.1 * A = 0 := by
    by_cases hz : c₀ = 0
    · simp [Bsub, hz, hc₀]
    · simp only [Bsub, hz, ↓reduceIte, Submodule.coe_sub, SetLike.val_smul]
      calc A * (c₁ • (b 0).1 - c₀ • (b 1).1) - (c₁ • (b 0).1 - c₀ • (b 1).1) * A
          = c₁ • (A * (b 0).1 - (b 0).1 * A) - c₀ • (A * (b 1).1 - (b 1).1 * A) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
              abel
        _ = 0 := by rw [hc₀, hc₁, smul_smul, smul_smul, mul_comm c₁ c₀, sub_self]
  have hAB0 : A * Bsub.1 = 0 := by
    have h2 : (2 : ℂ) • (A * Bsub.1) = 0 := by
      calc (2 : ℂ) • (A * Bsub.1) = (A * Bsub.1 + Bsub.1 * A) + (A * Bsub.1 - Bsub.1 * A) := by
            ext i j; simp; ring
        _ = 0 := by rw [hAB_anti Bsub.1 Bsub.2, hsub0, add_zero]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  obtain ⟨c, hc⟩ := matrixTwo_smul_of_mul_zero_traceless hAtr
    (hskew Bsub.1 ((hmemSkew Bsub.1).mp Bsub.2)).1 hAne hAB0
  exact hBne (Submodule.disjoint_def.mp hdisj Bsub.1 (hc ▸ Submodule.smul_mem _ c hAsym) Bsub.2)

end MatrixTwoAntiInvolution

section StarMatrixAlg
variable {X : Type*} [Fintype X]

private structure IsStarMatrixAlg (S : Submodule ℂ (Matrix X X ℂ)) (E : Matrix X X ℂ) : Prop where
  unit_mem : E ∈ S
  unit_herm : Eᴴ = E
  mul_unit : ∀ M ∈ S, E * M = M ∧ M * E = M
  mul_mem : ∀ M ∈ S, ∀ N ∈ S, M * N ∈ S
  conjTranspose_mem : ∀ M ∈ S, Mᴴ ∈ S

private lemma IsStarMatrixAlg.unit_sq {S : Submodule ℂ (Matrix X X ℂ)} {E : Matrix X X ℂ}
    (hS : IsStarMatrixAlg S E) : E * E = E := (hS.mul_unit E hS.unit_mem).1

private lemma IsStarMatrixAlg.comm_of_forall_herm_scalar {S : Submodule ℂ (Matrix X X ℂ)}
    {E : Matrix X X ℂ} (hS : IsStarMatrixAlg S E)
    (hall : ∀ H ∈ S, Hᴴ = H → ∃ c : ℂ, H = c • E) : ∀ M ∈ S, ∀ N ∈ S, M * N = N * M := by
  have hsc : ∀ M ∈ S, ∃ c : ℂ, M = c • E := fun M hM ↦ by
    obtain ⟨c₁, hc₁⟩ := hall _ (S.smul_mem ((2 : ℂ)⁻¹) (S.add_mem hM (hS.conjTranspose_mem M hM)))
      (by simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm])
    obtain ⟨c₂, hc₂⟩ := hall _
      (S.smul_mem ((2 * Complex.I)⁻¹) (S.sub_mem hM (hS.conjTranspose_mem M hM)))
      (by ext x y; simp; ring)
    refine ⟨c₁ + Complex.I * c₂, ?_⟩
    rw [show M = ((2 : ℂ)⁻¹ • (M + Mᴴ)) + Complex.I • ((2 * Complex.I)⁻¹ • (M - Mᴴ)) by
        ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [Complex.I_ne_zero]; ring, hc₁, hc₂, smul_smul, ← add_smul]
  intro M hM N hN; obtain ⟨c, rfl⟩ := hsc M hM; obtain ⟨d, rfl⟩ := hsc N hN
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

private lemma IsStarMatrixAlg.exists_proj_split {S : Submodule ℂ (Matrix X X ℂ)}
    {E H : Matrix X X ℂ}
    (hS : IsStarMatrixAlg S E) (hH : H ∈ S) (hHh : Hᴴ = H) (hnot : ∀ c : ℂ, H ≠ c • E) :
    ∃ P₁ P₂ : Matrix X X ℂ, P₁ ∈ S ∧ P₂ ∈ S ∧ P₁ ≠ 0 ∧ P₂ ≠ 0 ∧ P₁ᴴ = P₁ ∧ P₂ᴴ = P₂ ∧
      P₁ * P₁ = P₁ ∧ P₂ * P₂ = P₂ ∧ P₁ * P₂ = 0 ∧ P₂ * P₁ = 0 ∧ P₁ + P₂ = E := by
  classical
  have hE_norm : IsStarNormal E := ⟨by rw [Matrix.star_eq_conjTranspose, hS.unit_herm]⟩
  have hH_norm : IsStarNormal H := ⟨by rw [Matrix.star_eq_conjTranspose, hHh]⟩
  have hEH := (hS.mul_unit H hH).1; have hHE := (hS.mul_unit H hH).2
  obtain ⟨U, hU, d, hd⟩ := TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal ![E, H]
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp [Commute, SemiconjBy, hEH, hHE])
  have hstar_mul : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hdE : star U * E * U = Matrix.diagonal (d 0) := hd 0
  have hdH : star U * H * U = Matrix.diagonal (d 1) := hd 1
  have hE_eq := conj_unitary_symm hU hdE; have hH_eq := conj_unitary_symm hU hdH
  have hconj : ∀ f : X → ℂ, star U * (U * Matrix.diagonal f * star U) * U = Matrix.diagonal f := by
    intro f; simp only [Matrix.mul_assoc, hstar_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hstar_mul, Matrix.one_mul]
  have hmulD : ∀ f g : X → ℂ, (U * Matrix.diagonal f * star U) * (U * Matrix.diagonal g * star U) =
      U * Matrix.diagonal (fun x ↦ f x * g x) * star U := fun f g ↦ by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hstar_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal f), Matrix.diagonal_mul_diagonal]
  have hdE01 : ∀ x, d 0 x = 0 ∨ d 0 x = 1 := fun x ↦ by
    have hsq : Matrix.diagonal (d 0) * Matrix.diagonal (d 0) = Matrix.diagonal (d 0) := by
      rw [← hdE, conj_unitary_mul hU, hS.unit_sq]
    have hxx := congr_fun (congr_fun hsq x) x
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hxx
    exact (mul_eq_zero.mp (by linear_combination hxx : d 0 x * (d 0 x - 1) = 0)).imp_right
      sub_eq_zero.mp
  have hdH0 : ∀ x, d 0 x = 0 → d 1 x = 0 := fun x hx ↦ by
    have hm : Matrix.diagonal (d 0) * Matrix.diagonal (d 1) = Matrix.diagonal (d 1) := by
      rw [← hdE, ← hdH, conj_unitary_mul hU, hEH]
    have hxx := congr_fun (congr_fun hm x) x; simp [hx] at hxx; exact hxx.symm
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, d 0 x₁ = 1 := by
    by_contra! hall
    have hE0 : E = 0 := by
      rw [hE_eq, show d 0 = 0 from funext fun x ↦ (hdE01 x).resolve_right (hall x)]; simp
    exact hnot 0 (by rw [← hEH, hE0, Matrix.zero_mul, zero_smul])
  let lam := d 1 x₁
  obtain ⟨x₂, hx₂, hlam2⟩ : ∃ x₂, d 0 x₂ = 1 ∧ d 1 x₂ ≠ lam := by
    by_contra! hall; apply hnot lam
    rw [hH_eq, hE_eq, ← Matrix.smul_mul, ← Matrix.mul_smul]; congr 2; ext x y
    by_cases hxy : x = y
    · subst hxy; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rcases hdE01 x with h0 | h1
      · rw [hdH0 x h0, h0, mul_zero]
      · rw [hall x h1, h1, mul_one]
    · simp [Matrix.diagonal_apply_ne _ hxy]
  let V : Finset ℂ := (Finset.univ.image (d 1)).erase lam
  let L : List {μ // μ ∈ V} := V.attach.toList
  let fac : {μ // μ ∈ V} → Matrix X X ℂ := fun μ ↦ (lam - μ.1)⁻¹ • (H - μ.1 • E)
  let dFac : {μ // μ ∈ V} → X → ℂ := fun μ x ↦ (lam - μ.1)⁻¹ * (d 1 x - μ.1 * d 0 x)
  have hfac_eq : ∀ μ, fac μ = U * Matrix.diagonal (dFac μ) * star U := fun μ ↦ by
    dsimp [fac, dFac]; rw [hH_eq, hE_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul,
      ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext x y; by_cases hxy : x = y <;> simp [hxy]
  let P₁ : Matrix X X ℂ := L.foldr (fun μ M ↦ fac μ * M) E
  have hP₁_mem : P₁ ∈ S := by
    have hfold : ∀ l : List {μ // μ ∈ V}, l.foldr (fun μ M ↦ fac μ * M) E ∈ S := fun l ↦ by
      induction l with
      | nil => exact hS.unit_mem
      | cons _ _ ih =>
        exact hS.mul_mem _ (S.smul_mem _ (S.sub_mem hH (S.smul_mem _ hS.unit_mem))) _ ih
    exact hfold L
  let ind₁ : X → ℂ := fun x ↦ if d 0 x = 1 ∧ d 1 x = lam then 1 else 0
  have hP₁_diag : P₁ = U * Matrix.diagonal ind₁ * star U := by
    have hfold_eq : ∀ l : List {μ // μ ∈ V}, l.foldr (fun μ M ↦ fac μ * M) E =
        U * Matrix.diagonal (fun x ↦ (l.map fun μ ↦ dFac μ x).prod * d 0 x) * star U := fun l ↦ by
      induction l with
      | nil => simpa using hE_eq
      | cons a _ ih =>
        rw [List.foldr_cons, ih, hfac_eq a, hmulD]; congr 2; congr 1; ext x; simp [mul_assoc]
    dsimp only [P₁]; rw [hfold_eq L]; congr 2; congr 1; ext x; dsimp only [ind₁]
    split_ifs with hcond
    · rw [hcond.1, mul_one]
      refine List.prod_eq_one fun z hz ↦ ?_
      obtain ⟨μ, _, rfl⟩ := List.mem_map.mp hz
      dsimp [dFac]; rw [hcond.1, hcond.2, mul_one]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (Finset.mem_erase.mp μ.2).1.symm)
    · rcases hdE01 x with h0 | h1
      · simp [h0]
      · have hmemV : d 1 x ∈ V := Finset.mem_erase.mpr
          ⟨fun h ↦ hcond ⟨h1, h⟩, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
        rw [List.prod_eq_zero (List.mem_map.mpr ⟨⟨d 1 x, hmemV⟩,
          Finset.mem_toList.mpr (Finset.mem_attach _ _), by simp [dFac, h1]⟩), zero_mul]
  have hP₁h : P₁ᴴ = P₁ := hP₁_diag ▸ isHermitian_of_conj_diagonal_real U
    fun x ↦ by dsimp [ind₁]; split_ifs <;> simp
  have hP₁sq : P₁ * P₁ = P₁ := by
    rw [hP₁_diag, hmulD]; congr 2; congr 1; ext x; dsimp [ind₁]; split_ifs <;> simp
  have hP₁ne : P₁ ≠ 0 := fun h0 ↦ by
    have h := hconj ind₁; rw [← hP₁_diag, h0, Matrix.mul_zero, Matrix.zero_mul] at h
    simpa [ind₁, hx₁, lam] using congr_fun (congr_fun h x₁) x₁
  have hP₁neE : P₁ ≠ E := fun hEq ↦ by
    have h := (hconj ind₁).symm.trans (by rw [← hP₁_diag, hEq, hdE])
    simpa [ind₁, hx₂, hlam2] using congr_fun (congr_fun h x₂) x₂
  exact ⟨P₁, E - P₁, hP₁_mem, S.sub_mem hS.unit_mem hP₁_mem, hP₁ne, sub_ne_zero.mpr hP₁neE.symm,
    hP₁h, by simp [Matrix.conjTranspose_sub, hS.unit_herm, hP₁h], hP₁sq,
    by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hS.unit_sq, (hS.mul_unit P₁ hP₁_mem).1,
      (hS.mul_unit P₁ hP₁_mem).2, hP₁sq]; abel,
    by rw [Matrix.mul_sub, (hS.mul_unit P₁ hP₁_mem).2, hP₁sq, sub_self],
    by rw [Matrix.sub_mul, (hS.mul_unit P₁ hP₁_mem).1, hP₁sq, sub_self], add_sub_cancel _ _⟩

private def peirceBlock (S : Submodule ℂ (Matrix X X ℂ)) (P Q : Matrix X X ℂ) :
    Submodule ℂ (Matrix X X ℂ) where
  carrier := {M ∈ S | P * M * Q = M}
  add_mem' := fun ⟨h1, h1'⟩ ⟨h2, h2'⟩ ↦
    ⟨S.add_mem h1 h2, by rw [Matrix.mul_add, Matrix.add_mul, h1', h2']⟩
  zero_mem' := ⟨S.zero_mem, by simp⟩
  smul_mem' := fun c _ ⟨h1, h1'⟩ ↦
    ⟨S.smul_mem c h1, by rw [Matrix.mul_smul, Matrix.smul_mul, h1']⟩

private lemma peirceBlock_mem {S : Submodule ℂ (Matrix X X ℂ)} {E Q R M : Matrix X X ℂ}
    (hS : IsStarMatrixAlg S E) (hQ : Q ∈ S) (hR : R ∈ S) (hQQ : Q * Q = Q) (hRR : R * R = R)
    (hM : M ∈ S) : Q * M * R ∈ peirceBlock S Q R :=
  ⟨hS.mul_mem _ (hS.mul_mem _ hQ _ hM) _ hR, by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ, Matrix.mul_assoc, Matrix.mul_assoc, hRR,
      ← Matrix.mul_assoc]⟩

private lemma peirceBlock_isStarMatrixAlg {S : Submodule ℂ (Matrix X X ℂ)} {E P : Matrix X X ℂ}
    (hS : IsStarMatrixAlg S E) (hP : P ∈ S) (hPh : Pᴴ = P) (hPP : P * P = P) :
    IsStarMatrixAlg (peirceBlock S P P) P :=
  ⟨⟨hP, by rw [hPP, hPP]⟩, hPh,
    fun M hM ↦ ⟨by rw [← hM.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP],
      by rw [← hM.2, Matrix.mul_assoc, hPP]⟩,
    fun M hM N hN ↦ ⟨hS.mul_mem M hM.1 N hN.1, by
      have h1 : P * M = M := by rw [← hM.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
      have h2 : N * P = N := by rw [← hN.2, Matrix.mul_assoc, hPP]
      rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2]⟩,
    fun M hM ↦ ⟨hS.conjTranspose_mem M hM.1, by
      calc P * Mᴴ * P = (P * M * P)ᴴ := by simp [Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc]
        _ = Mᴴ := congr_arg Matrix.conjTranspose hM.2⟩⟩

private lemma finrank_peirce_decomp {S : Submodule ℂ (Matrix X X ℂ)} {E P₁ P₂ : Matrix X X ℂ}
    (hS : IsStarMatrixAlg S E) (hP₁ : P₁ ∈ S) (hP₂ : P₂ ∈ S)
    (h11 : P₁ * P₁ = P₁) (h22 : P₂ * P₂ = P₂) (h12 : P₁ * P₂ = 0) (h21 : P₂ * P₁ = 0)
    (hsum : P₁ + P₂ = E) :
    Module.finrank ℂ S =
      Module.finrank ℂ (peirceBlock S P₁ P₁) + Module.finrank ℂ (peirceBlock S P₁ P₂) +
      Module.finrank ℂ (peirceBlock S P₂ P₁) + Module.finrank ℂ (peirceBlock S P₂ P₂) := by
  have hproj : ∀ (Q₁ R₁ Q₂ R₂ M : Matrix X X ℂ), Q₁ * Q₂ = 0 ∨ R₂ * R₁ = 0 →
      Q₁ * (Q₂ * M * R₂) * R₁ = 0 := fun Q₁ R₁ Q₂ R₂ M h ↦ by
    rcases h with hL | hR
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hL, Matrix.zero_mul, Matrix.zero_mul,
        Matrix.zero_mul]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, hR, Matrix.mul_zero, Matrix.mul_zero]
  let e : S ≃ₗ[ℂ] (peirceBlock S P₁ P₁ × peirceBlock S P₁ P₂) ×
      (peirceBlock S P₂ P₁ × peirceBlock S P₂ P₂) :=
    { toFun := fun M ↦
        ((⟨_, peirceBlock_mem hS hP₁ hP₁ h11 h11 M.2⟩,
          ⟨_, peirceBlock_mem hS hP₁ hP₂ h11 h22 M.2⟩),
         (⟨_, peirceBlock_mem hS hP₂ hP₁ h22 h11 M.2⟩,
          ⟨_, peirceBlock_mem hS hP₂ hP₂ h22 h22 M.2⟩))
      invFun := fun t ↦ ⟨t.1.1.1 + t.1.2.1 + t.2.1.1 + t.2.2.1,
        S.add_mem (S.add_mem (S.add_mem t.1.1.2.1 t.1.2.2.1) t.2.1.2.1) t.2.2.2.1⟩
      map_add' := fun _ _ ↦ by ext <;> simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by ext <;> simp [Matrix.smul_mul]
      left_inv := fun M ↦ Subtype.ext <| by
        change P₁ * M.1 * P₁ + P₁ * M.1 * P₂ + P₂ * M.1 * P₁ + P₂ * M.1 * P₂ = M.1
        calc P₁ * M.1 * P₁ + P₁ * M.1 * P₂ + P₂ * M.1 * P₁ + P₂ * M.1 * P₂
            = (P₁ + P₂) * M.1 * (P₁ + P₂) := by simp only [Matrix.add_mul, Matrix.mul_add]; abel
          _ = M.1 := by rw [hsum, (hS.mul_unit M.1 M.2).1, (hS.mul_unit M.1 M.2).2]
      right_inv := fun ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ⟨⟨c, hc⟩, ⟨d, hd⟩⟩⟩ ↦ by
        apply Prod.ext <;> apply Prod.ext <;> apply Subtype.ext <;> dsimp only <;>
          simp only [Matrix.mul_add, Matrix.add_mul]
        · rw [ha.2, ← hb.2, ← hc.2, ← hd.2, hproj P₁ P₁ P₁ P₂ b (.inr h21),
            hproj P₁ P₁ P₂ P₁ c (.inl h12), hproj P₁ P₁ P₂ P₂ d (.inl h12)]; simp
        · rw [← ha.2, hb.2, ← hc.2, ← hd.2, hproj P₁ P₂ P₁ P₁ a (.inr h12),
            hproj P₁ P₂ P₂ P₁ c (.inl h12), hproj P₁ P₂ P₂ P₂ d (.inl h12)]; simp
        · rw [← ha.2, ← hb.2, hc.2, ← hd.2, hproj P₂ P₁ P₁ P₁ a (.inl h21),
            hproj P₂ P₁ P₁ P₂ b (.inl h21), hproj P₂ P₁ P₂ P₂ d (.inr h21)]; simp
        · rw [← ha.2, ← hb.2, ← hc.2, hd.2, hproj P₂ P₂ P₁ P₁ a (.inl h21),
            hproj P₂ P₂ P₁ P₂ b (.inl h21), hproj P₂ P₂ P₂ P₁ c (.inr h12)]; simp }
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod]; ring

private lemma finrank_peirce_symm {S : Submodule ℂ (Matrix X X ℂ)} {E P₁ P₂ : Matrix X X ℂ}
    (hS : IsStarMatrixAlg S E) (hP₁h : P₁ᴴ = P₁) (hP₂h : P₂ᴴ = P₂) :
    Module.finrank ℂ (peirceBlock S P₁ P₂) = Module.finrank ℂ (peirceBlock S P₂ P₁) := by
  have hle : ∀ (Q₁ Q₂ : Matrix X X ℂ), Q₁ᴴ = Q₁ → Q₂ᴴ = Q₂ →
      Module.finrank ℂ (peirceBlock S Q₁ Q₂) ≤ Module.finrank ℂ (peirceBlock S Q₂ Q₁) :=
    fun Q₁ Q₂ hQ₁ hQ₂ ↦ by
      let b := Module.finBasis ℂ (peirceBlock S Q₁ Q₂)
      let v : Fin (Module.finrank ℂ (peirceBlock S Q₁ Q₂)) → peirceBlock S Q₂ Q₁ := fun i ↦
        ⟨(b i).1ᴴ, hS.conjTranspose_mem _ (b i).2.1, by
          calc Q₂ * (b i).1ᴴ * Q₁ = (Q₁ * (b i).1 * Q₂)ᴴ := by
                simp [Matrix.conjTranspose_mul, hQ₁, hQ₂, Matrix.mul_assoc]
            _ = (b i).1ᴴ := congr_arg Matrix.conjTranspose (b i).2.2⟩
      have hli : LinearIndependent ℂ v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
        have hconj : ∑ j, star (c j) • (b j).1 = 0 := by
          simpa [v, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul] using
            congr_arg (Matrix.conjTranspose ∘ Subtype.val) hc
        exact star_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent _
          (Subtype.ext (by simpa using hconj)) i)
      simpa using hli.fintype_card_le_finrank
  exact le_antisymm (hle P₁ P₂ hP₁h hP₂h) (hle P₂ P₁ hP₂h hP₁h)

private lemma comm_of_peirce_offdiag_zero {S : Submodule ℂ (Matrix X X ℂ)} {E P₁ P₂ : Matrix X X ℂ}
    (hS : IsStarMatrixAlg S E) (hP₁ : P₁ ∈ S) (hP₂ : P₂ ∈ S)
    (h11 : P₁ * P₁ = P₁) (h22 : P₂ * P₂ = P₂) (h12 : P₁ * P₂ = 0) (h21 : P₂ * P₁ = 0)
    (hsum : P₁ + P₂ = E) (h12z : Module.finrank ℂ (peirceBlock S P₁ P₂) = 0)
    (h21z : Module.finrank ℂ (peirceBlock S P₂ P₁) = 0)
    (hc11 : ∀ M ∈ peirceBlock S P₁ P₁, ∀ N ∈ peirceBlock S P₁ P₁, M * N = N * M)
    (hc22 : ∀ M ∈ peirceBlock S P₂ P₂, ∀ N ∈ peirceBlock S P₂ P₂, M * N = N * M) :
    ∀ M ∈ S, ∀ N ∈ S, M * N = N * M := by
  have hsplit : ∀ M ∈ S, M = P₁ * M * P₁ + P₂ * M * P₂ := fun M hM ↦ by
    have hM12 : P₁ * M * P₂ = 0 := congr_arg Subtype.val (@Subsingleton.elim _
      (Module.finrank_zero_iff.mp h12z) ⟨_, peirceBlock_mem hS hP₁ hP₂ h11 h22 hM⟩ 0)
    have hM21 : P₂ * M * P₁ = 0 := congr_arg Subtype.val (@Subsingleton.elim _
      (Module.finrank_zero_iff.mp h21z) ⟨_, peirceBlock_mem hS hP₂ hP₁ h22 h11 hM⟩ 0)
    calc M = (P₁ + P₂) * M * (P₁ + P₂) := by rw [hsum, (hS.mul_unit M hM).1, (hS.mul_unit M hM).2]
      _ = P₁ * M * P₁ + P₁ * M * P₂ + P₂ * M * P₁ + P₂ * M * P₂ := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
      _ = P₁ * M * P₁ + P₂ * M * P₂ := by rw [hM12, hM21, add_zero, add_zero]
  have hcross : ∀ (Q R M N : Matrix X X ℂ), Q * R = 0 → (Q * M * Q) * (R * N * R) = 0 :=
    fun Q R M N hQR ↦ by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q R, hQR, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
  intro M hM N hN
  conv_lhs => rw [hsplit M hM, hsplit N hN]
  conv_rhs => rw [hsplit M hM, hsplit N hN]
  simp only [Matrix.add_mul, Matrix.mul_add, hcross P₁ P₂ M N h12, hcross P₂ P₁ M N h21,
    hcross P₁ P₂ N M h12, hcross P₂ P₁ N M h21, add_zero, zero_add]
  rw [hc11 _ (peirceBlock_mem hS hP₁ hP₁ h11 h11 hM) _ (peirceBlock_mem hS hP₁ hP₁ h11 h11 hN),
    hc22 _ (peirceBlock_mem hS hP₂ hP₂ h22 h22 hM) _ (peirceBlock_mem hS hP₂ hP₂ h22 h22 hN)]

private lemma isStarMatrixAlg_comm_of_finrank_le_three :
    ∀ n ≤ 3, ∀ (S : Submodule ℂ (Matrix X X ℂ)) (E : Matrix X X ℂ),
      IsStarMatrixAlg S E → Module.finrank ℂ S = n → ∀ M ∈ S, ∀ N ∈ S, M * N = N * M := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn S E hS hdim
    by_cases hall : ∀ H ∈ S, Hᴴ = H → ∃ c : ℂ, H = c • E
    · exact hS.comm_of_forall_herm_scalar hall
    · push Not at hall; obtain ⟨H, hH, hHh, hnot⟩ := hall
      obtain ⟨P₁, P₂, hP₁, hP₂, hP₁ne, hP₂ne, hP₁h, hP₂h, h11, h22, h12, h21, hsum⟩ :=
        hS.exists_proj_split hH hHh hnot
      have hdecomp := finrank_peirce_decomp hS hP₁ hP₂ h11 h22 h12 h21 hsum
      have hsymm := finrank_peirce_symm hS hP₁h hP₂h
      have h11_pos : 0 < Module.finrank ℂ (peirceBlock S P₁ P₁) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨P₁, hP₁, by rw [h11, h11]⟩, fun h ↦ hP₁ne (congr_arg Subtype.val h)⟩
      have h22_pos : 0 < Module.finrank ℂ (peirceBlock S P₂ P₂) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨P₂, hP₂, by rw [h22, h22]⟩, fun h ↦ hP₂ne (congr_arg Subtype.val h)⟩
      exact comm_of_peirce_offdiag_zero hS hP₁ hP₂ h11 h22 h12 h21 hsum (by omega) (by omega)
        (ih _ (by omega) (by omega) _ _ (peirceBlock_isStarMatrixAlg hS hP₁ hP₁h h11) rfl)
        (ih _ (by omega) (by omega) _ _ (peirceBlock_isStarMatrixAlg hS hP₂ hP₂h h22) rfl)

private lemma trace_mul_conjTranspose_pos {M : Matrix X X ℂ} (hM : M ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (M * Mᴴ).trace = (r : ℂ) := by
  have htr : (M * Mᴴ).trace = ((∑ x : X, ∑ y : X, ‖M x y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  obtain ⟨x, y, hxy⟩ : ∃ x y, M x y ≠ 0 := by by_contra! h; exact hM (Matrix.ext h)
  exact ⟨∑ u : X, ∑ v : X, ‖M u v‖ ^ 2,
    Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨x, Finset.mem_univ x, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨y, Finset.mem_univ y, sq_pos_of_pos (norm_pos_iff.mpr hxy)⟩⟩, htr⟩

private lemma exists_matrixTwo_iso_of_finrank_eq_four {S : Submodule ℂ (Matrix X X ℂ)}
    {E : Matrix X X ℂ} (hS : IsStarMatrixAlg S E) (hdim : Module.finrank ℂ S = 4)
    (hnc : ¬ ∀ M ∈ S, ∀ N ∈ S, M * N = N * M) :
    ∃ (Φ : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℂ] S),
      (Φ 1).1 = E ∧ ∀ A B, (Φ (A * B)).1 = (Φ A).1 * (Φ B).1 := by
  have hall : ¬ ∀ H ∈ S, Hᴴ = H → ∃ c : ℂ, H = c • E :=
    fun h ↦ hnc (hS.comm_of_forall_herm_scalar h)
  push Not at hall; obtain ⟨H, hH, hHh, hnot⟩ := hall
  obtain ⟨P₁, P₂, hP₁, hP₂, hP₁ne, hP₂ne, hP₁h, hP₂h, h11, h22, h12, h21, hsum⟩ :=
    hS.exists_proj_split hH hHh hnot
  have hdecomp := finrank_peirce_decomp hS hP₁ hP₂ h11 h22 h12 h21 hsum
  have hsymm := finrank_peirce_symm hS hP₁h hP₂h
  have h11_pos : 0 < Module.finrank ℂ (peirceBlock S P₁ P₁) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨P₁, hP₁, by rw [h11, h11]⟩, fun h ↦ hP₁ne (congr_arg Subtype.val h)⟩
  have h22_pos : 0 < Module.finrank ℂ (peirceBlock S P₂ P₂) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨P₂, hP₂, by rw [h22, h22]⟩, fun h ↦ hP₂ne (congr_arg Subtype.val h)⟩
  have h12_pos : 0 < Module.finrank ℂ (peirceBlock S P₁ P₂) := by
    by_contra h0; push Not at h0
    have h12z : Module.finrank ℂ (peirceBlock S P₁ P₂) = 0 := Nat.eq_zero_of_le_zero h0
    exact hnc (comm_of_peirce_offdiag_zero hS hP₁ hP₂ h11 h22 h12 h21 hsum h12z (by omega)
      (isStarMatrixAlg_comm_of_finrank_le_three _ (by omega) _ _
        (peirceBlock_isStarMatrixAlg hS hP₁ hP₁h h11) rfl)
      (isStarMatrixAlg_comm_of_finrank_le_three _ (by omega) _ _
        (peirceBlock_isStarMatrixAlg hS hP₂ hP₂h h22) rfl))
  have hd11 : Module.finrank ℂ (peirceBlock S P₁ P₁) = 1 := by omega
  have hd22 : Module.finrank ℂ (peirceBlock S P₂ P₂) = 1 := by omega
  obtain ⟨⟨Y, hYS, hYblk⟩, hYne_sub⟩ := Module.finrank_pos_iff_exists_ne_zero.mp h12_pos
  have hYne : Y ≠ 0 := fun h ↦ hYne_sub (Subtype.ext h)
  have hP₁_one : ∀ M ∈ peirceBlock S P₁ P₁, ∃ c : ℂ, M = c • P₁ := fun M hM ↦
    let ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero'
      (⟨P₁, hP₁, by rw [h11, h11]⟩ : peirceBlock S P₁ P₁)
      (fun h ↦ hP₁ne (congr_arg Subtype.val h))).mp hd11 ⟨M, hM⟩
    ⟨c, (congr_arg Subtype.val hc).symm⟩
  have hP₂_one : ∀ M ∈ peirceBlock S P₂ P₂, ∃ c : ℂ, M = c • P₂ := fun M hM ↦
    let ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero'
      (⟨P₂, hP₂, by rw [h22, h22]⟩ : peirceBlock S P₂ P₂)
      (fun h ↦ hP₂ne (congr_arg Subtype.val h))).mp hd22 ⟨M, hM⟩
    ⟨c, (congr_arg Subtype.val hc).symm⟩
  have hY1 : P₁ * Y = Y := by rw [← hYblk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h11]
  obtain ⟨c, hc⟩ := hP₁_one (Y * Yᴴ) ⟨hS.mul_mem Y hYS Yᴴ (hS.conjTranspose_mem Y hYS), by
    have hYh1 : Yᴴ * P₁ = Yᴴ := by rw [← hP₁h, ← Matrix.conjTranspose_mul, hY1]
    rw [← Matrix.mul_assoc, hY1, Matrix.mul_assoc, hYh1]⟩
  obtain ⟨rY, hrYpos, hrY⟩ := trace_mul_conjTranspose_pos hYne
  obtain ⟨rP, hrPpos, hrP⟩ := trace_mul_conjTranspose_pos hP₁ne
  have hc_eq : c = ((rY / rP : ℝ) : ℂ) := by
    have htr := congr_arg Matrix.trace hc
    rw [hrY, Matrix.trace_smul, show P₁.trace = (rP : ℂ) by rw [← hrP, hP₁h, h11],
      smul_eq_mul] at htr
    have hrPne : (rP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrPpos.ne'
    rw [Complex.ofReal_div]; field_simp [hrPne]; linear_combination htr.symm
  let s : ℝ := Real.sqrt (rY / rP)
  have hs_ne : (s : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hrYpos hrPpos)).ne'
  have hs_sq : (s : ℂ) * (s : ℂ) = c := by
    rw [hc_eq, ← Complex.ofReal_mul, Real.mul_self_sqrt (div_pos hrYpos hrPpos).le]
  let E12 : Matrix X X ℂ := ((s : ℂ)⁻¹) • Y; let E21 : Matrix X X ℂ := E12ᴴ
  have hE12_mem : E12 ∈ S := S.smul_mem _ hYS
  have hE21_mem : E21 ∈ S := hS.conjTranspose_mem E12 hE12_mem
  have hE12_blk : P₁ * E12 * P₂ = E12 := by simp [E12, Matrix.mul_smul, Matrix.smul_mul, hYblk]
  have hE21_blk : P₂ * E21 * P₁ = E21 := by
    calc P₂ * E21 * P₁ = (P₁ * E12 * P₂)ᴴ := by
          simp [E21, Matrix.conjTranspose_mul, hP₁h, hP₂h, Matrix.mul_assoc]
      _ = E21 := congr_arg Matrix.conjTranspose hE12_blk
  have hE12_ne : E12 ≠ 0 := by simp [E12, inv_ne_zero hs_ne, hYne]
  have hE12_E21 : E12 * E21 = P₁ := by
    dsimp [E12, E21]; rw [Matrix.conjTranspose_smul, show star ((s : ℂ)⁻¹) = (s : ℂ)⁻¹ by simp,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, smul_smul, ← hs_sq,
      show (s : ℂ)⁻¹ * (s : ℂ)⁻¹ * ((s : ℂ) * (s : ℂ)) = 1 by field_simp [hs_ne], one_smul]
  have hP₁E12 : P₁ * E12 = E12 := by rw [← hE12_blk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h11]
  have hE12P₂ : E12 * P₂ = E12 := by rw [← hE12_blk, Matrix.mul_assoc, h22]
  have hP₂E21 : P₂ * E21 = E21 := by rw [← hE21_blk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h22]
  have hE21P₁ : E21 * P₁ = E21 := by rw [← hE21_blk, Matrix.mul_assoc, h11]
  have hP₂E12 : P₂ * E12 = 0 := by
    rw [← hE12_blk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h21, Matrix.zero_mul, Matrix.zero_mul]
  have hE12P₁ : E12 * P₁ = 0 := by rw [← hE12_blk, Matrix.mul_assoc, h21, Matrix.mul_zero]
  have hP₁E21 : P₁ * E21 = 0 := by
    rw [← hE21_blk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h12, Matrix.zero_mul, Matrix.zero_mul]
  have hE21P₂ : E21 * P₂ = 0 := by rw [← hE21_blk, Matrix.mul_assoc, h12, Matrix.mul_zero]
  obtain ⟨d, hd⟩ := hP₂_one (E21 * E12) ⟨hS.mul_mem _ hE21_mem _ hE12_mem, by
    rw [← Matrix.mul_assoc, hP₂E21, Matrix.mul_assoc, hE12P₂]⟩
  have hE21_E12 : E21 * E12 = P₂ := by
    have hd1 : d = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by
      calc (d - 1) • E12 = E12 * (d • P₂) - E12 := by
            rw [sub_smul, one_smul, Matrix.mul_smul, hE12P₂]
        _ = (E12 * E21) * E12 - E12 := by rw [← hd, Matrix.mul_assoc]
        _ = 0 := by rw [hE12_E21, hP₁E12, sub_self])).resolve_right hE12_ne)
    rw [hd, hd1, one_smul]
  have hE12_sq : E12 * E12 = 0 := by
    calc E12 * E12 = (E12 * P₂) * E12 := by rw [hE12P₂]
      _ = E12 * (P₂ * E12) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hP₂E12, Matrix.mul_zero]
  have hE21_sq : E21 * E21 = 0 := by
    calc E21 * E21 = (E21 * P₁) * E21 := by rw [hE21P₁]
      _ = E21 * (P₁ * E21) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hP₁E21, Matrix.mul_zero]
  let f : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] S :=
    { toFun := fun B ↦ ⟨B 0 0 • P₁ + B 0 1 • E12 + B 1 0 • E21 + B 1 1 • P₂,
        S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ hP₁) (S.smul_mem _ hE12_mem))
          (S.smul_mem _ hE21_mem)) (S.smul_mem _ hP₂)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext x y; simp; ring)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext x y; simp; ring) }
  have hf_mul : ∀ A B, (f (A * B)).1 = (f A).1 * (f B).1 := fun A B ↦ by
    change (A * B) 0 0 • P₁ + (A * B) 0 1 • E12 + (A * B) 1 0 • E21 + (A * B) 1 1 • P₂ =
      (A 0 0 • P₁ + A 0 1 • E12 + A 1 0 • E21 + A 1 1 • P₂) *
      (B 0 0 • P₁ + B 0 1 • E12 + B 1 0 • E21 + B 1 1 • P₂)
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      h11, h22, h12, h21, hP₁E12, hE12P₂, hP₂E12, hE12P₁, hP₂E21, hE21P₁, hP₁E21, hE21P₂,
      hE12_E21, hE21_E12, hE12_sq, hE21_sq, smul_zero, add_zero, zero_add,
      Matrix.mul_apply, Fin.sum_univ_two]
    ext x y; simp; ring
  have hf_inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun B hB ↦ by
    have hv : B 0 0 • P₁ + B 0 1 • E12 + B 1 0 • E21 + B 1 1 • P₂ = 0 := congr_arg Subtype.val hB
    have hE21_ne : E21 ≠ 0 :=
      fun h0 ↦ hE12_ne (by simpa [E21] using congr_arg Matrix.conjTranspose h0)
    have h00 : B 0 0 = 0 := (smul_eq_zero.mp (by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_zero,
        Matrix.zero_mul, h11, h12, h21, hP₁E12, hE12P₁, hP₁E21, smul_zero, add_zero, zero_add] using
        congr_arg (fun M ↦ P₁ * M * P₁) hv)).resolve_right hP₁ne
    have h01 : B 0 1 = 0 := (smul_eq_zero.mp (by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_zero,
        Matrix.zero_mul, h11, h12, h21, h22, hP₁E12, hE12P₂, hP₁E21, smul_zero, add_zero, zero_add]
        using congr_arg (fun M ↦ P₁ * M * P₂) hv)).resolve_right hE12_ne
    have h10 : B 1 0 = 0 := (smul_eq_zero.mp (by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_zero,
        Matrix.zero_mul, h11, h12, h21, h22, hP₂E12, hP₂E21, hE21P₁, smul_zero, add_zero, zero_add]
        using congr_arg (fun M ↦ P₂ * M * P₁) hv)).resolve_right hE21_ne
    have h11' : B 1 1 = 0 := (smul_eq_zero.mp (by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_zero,
        Matrix.zero_mul, h12, h21, h22, hP₂E12, hP₂E21, hE21P₂, smul_zero, add_zero, zero_add] using
        congr_arg (fun M ↦ P₂ * M * P₂) hv)).resolve_right hP₂ne
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11']
  have hfin_eq : Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ) = Module.finrank ℂ S := by
    rw [Module.finrank_matrix, hdim]; norm_num
  exact ⟨LinearEquiv.ofBijective f
    ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hf_inj⟩,
    by change (f 1).1 = E; simp [f, hsum], hf_mul⟩

end StarMatrixAlg

section RankLeFiveMain
variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ}

private lemma rank_five_four_nsym_false (hA : IsAssociationScheme i₀ A)
    {A0 : Submodule ℂ (Matrix X X ℂ)} (hA0_sub : ∀ M ∈ A0, M ∈ hA.boseMesnerSubmodule)
    (hskew_mem : ∀ M ∈ hA.boseMesnerSubmodule, Mᵀ = -M → M ∈ A0)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℂ] A0)
    (τ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hτ : ∀ B, (Φ (τ B)).1 = (Φ B).1ᵀ)
    (hτdim : Module.finrank ℂ (LinearMap.ker (τ + LinearMap.id)) ≠ 2)
    {a b : I} (ha : hA.transposeIndex a ≠ a) (hb : hA.transposeIndex b ≠ b)
    (hba : b ≠ a) (hba' : b ≠ hA.transposeIndex a)
    (hnsym : ∀ i, hA.transposeIndex i ≠ i →
      i = a ∨ i = hA.transposeIndex a ∨ i = b ∨ i = hA.transposeIndex b) : False := by
  classical
  have hb'_ne_a : hA.transposeIndex b ≠ a :=
    fun h ↦ hba' (by rw [← h, hA.transposeIndex_involutive])
  have hb'_ne_a' : hA.transposeIndex b ≠ hA.transposeIndex a := fun h ↦
    hba (by rw [← hA.transposeIndex_involutive b, h, hA.transposeIndex_involutive])
  let S1 := A a - A (hA.transposeIndex a); let S2 := A b - A (hA.transposeIndex b)
  have hS1 : S1 ∈ A0 := hskew_mem S1 (Submodule.sub_mem _ (hA.apply_mem_boseMesnerSubmodule _)
    (hA.apply_mem_boseMesnerSubmodule _)) (by simp [S1, Matrix.transpose_sub, hA.transpose_eq])
  have hS2 : S2 ∈ A0 := hskew_mem S2 (Submodule.sub_mem _ (hA.apply_mem_boseMesnerSubmodule _)
    (hA.apply_mem_boseMesnerSubmodule _)) (by simp [S2, Matrix.transpose_sub, hA.transpose_eq])
  have hmk_ker : ∀ (S : Matrix X X ℂ) (hS : S ∈ A0), Sᵀ = -S →
      Φ.symm ⟨S, hS⟩ ∈ LinearMap.ker (τ + LinearMap.id) := fun S hS hSt ↦ by
    simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
    apply Φ.injective; rw [map_add, map_zero]; apply Subtype.ext
    change (Φ (τ (Φ.symm ⟨S, hS⟩))).1 + (Φ (Φ.symm ⟨S, hS⟩)).1 = 0
    rw [hτ, LinearEquiv.apply_symm_apply]; simp [hSt]
  let v : Fin 2 → LinearMap.ker (τ + LinearMap.id) :=
    ![⟨Φ.symm ⟨S1, hS1⟩, hmk_ker S1 hS1 (by simp [S1, Matrix.transpose_sub, hA.transpose_eq])⟩,
      ⟨Φ.symm ⟨S2, hS2⟩, hmk_ker S2 hS2 (by simp [S2, Matrix.transpose_sub, hA.transpose_eq])⟩]
  have hv_li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum0 : c 0 • S1 + c 1 • S2 = 0 := by
      simpa [v, Fin.sum_univ_two] using
        congr_arg (fun z : LinearMap.ker (τ + LinearMap.id) ↦ (Φ z.1).1) hc
    have hlin : ∑ i : I,
        (if i = a then c 0 else if i = hA.transposeIndex a then -c 0
          else if i = b then c 1 else if i = hA.transposeIndex b then -c 1 else 0) • A i = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ {a, hA.transposeIndex a, b, hA.transposeIndex b})
        (fun i _ hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                         simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2])]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        ha.symm, hba.symm, hba'.symm, hb.symm, hb'_ne_a.symm, hb'_ne_a'.symm, or_self,
        not_false_eq_true, ↓reduceIte, ha, hba, hba', hb, hb'_ne_a, hb'_ne_a']
      convert hsum0 using 1; dsimp [S1, S2]; ext x y; simp; ring
    have hc0 := Fintype.linearIndependent_iff.mp hA.linearIndependent _ hlin a
    have hc1 := Fintype.linearIndependent_iff.mp hA.linearIndependent _ hlin b
    simp only [↓reduceIte, hba, hba'] at hc0 hc1; intro i; fin_cases i <;> assumption
  have hv_span : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨B, hB⟩ _
    have hBt : (Φ B).1ᵀ = -(Φ B).1 := by
      simpa [hτ, add_eq_zero_iff_eq_neg] using congr_arg (fun z ↦ (Φ z).1) hB
    obtain ⟨c, hc⟩ := hA.mem_boseMesnerSubmodule_iff.mp (hA0_sub _ (Φ B).2)
    have htr_c : ∀ i, c (hA.transposeIndex i) = -c i := fun i ↦ by
      have h1 : ∑ k, c (hA.transposeIndex k) • A k = ∑ k, (-c k) • A k := by
        calc ∑ k, c (hA.transposeIndex k) • A k
            = ∑ k, c k • A (hA.transposeIndex k) :=
              (Equiv.sum_comp ⟨hA.transposeIndex, hA.transposeIndex,
                hA.transposeIndex_involutive, hA.transposeIndex_involutive⟩
                (fun k ↦ c (hA.transposeIndex k) • A k)).symm.trans
                (Finset.sum_congr rfl fun k _ ↦ by simp [hA.transposeIndex_involutive])
          _ = (∑ k, c k • A k)ᵀ := by
              rw [Matrix.transpose_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
                rw [Matrix.transpose_smul, hA.transpose_eq]
          _ = ∑ k, (-c k) • A k := by rw [← hc, hBt, hc, ← Finset.sum_neg_distrib]; simp
      have hdiff : ∑ k, (c (hA.transposeIndex k) + c k) • A k = 0 := by
        simp_rw [add_smul, Finset.sum_add_distrib, h1, neg_smul, Finset.sum_neg_distrib,
          neg_add_cancel]
      exact eq_neg_of_add_eq_zero_left
        (Fintype.linearIndependent_iff.mp hA.linearIndependent _ hdiff i)
    have hB_eq : (Φ B).1 = c a • S1 + c b • S2 := by
      let T : Finset I := {a, hA.transposeIndex a, b, hA.transposeIndex b}
      have hzero : ∀ i ∉ T, c i = 0 := by
        intro i hi
        have heq : hA.transposeIndex i = i := by
          by_contra hne; simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rcases hnsym i hne with rfl | rfl | rfl | rfl <;> tauto
        have hneg := htr_c i; rw [heq] at hneg
        exact (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * c i = 0)).resolve_left
          two_ne_zero
      rw [hc, ← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi ↦ by simp [hzero i hi])]
      simp only [T, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, ha.symm, hba.symm, hba'.symm, hb.symm, hb'_ne_a.symm, hb'_ne_a'.symm,
        or_self, not_false_eq_true, htr_c a, htr_c b]
      dsimp [S1, S2]; ext x y; simp; ring
    have hmem : (⟨B, hB⟩ : LinearMap.ker (τ + LinearMap.id)) = c a • v 0 + c b • v 1 := by
      apply Subtype.ext; apply Φ.injective; apply Subtype.ext; simpa [v] using hB_eq
    rw [hmem]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  exact hτdim (by
    simpa using Module.finrank_eq_card_basis (Module.Basis.mk hv_li (by rw [hv_span])))

private lemma rank_five_two_nsym_false (hA : IsAssociationScheme i₀ A) (hcard5 : Fintype.card I = 5)
    {a : I} (ha : hA.transposeIndex a ≠ a) {c : ℂ}
    (hS_sq : (A a - A (hA.transposeIndex a)) * (A a - A (hA.transposeIndex a)) =
      c • (1 - ((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ)) : False := by
  classical
  let S := A a - A (hA.transposeIndex a)
  obtain ⟨x₀⟩ := hA.nonempty_vertex
  have hXpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr hA.nonempty_vertex
  have hXne : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hXpos.ne'
  have hX_ge : 2 * valency A a + 3 ≤ Fintype.card X := by
    let T : Finset I := {i₀, a, hA.transposeIndex a}
    have ha_ne_i0 : a ≠ i₀ := fun h ↦ ha (by rw [h, hA.transposeIndex_i₀])
    have ha'_ne_i0 : hA.transposeIndex a ≠ i₀ := fun h ↦
      ha_ne_i0 (by rw [← hA.transposeIndex_involutive a, h, hA.transposeIndex_i₀])
    have hTcard : T.card = 3 := by simp [T, ha_ne_i0.symm, ha'_ne_i0.symm, ha.symm]
    have hcompl_card : (Finset.univ \ T).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard5, hTcard]
    have hsum_split : ∑ i : I, valency A i =
        (∑ i ∈ T, valency A i) + ∑ i ∈ Finset.univ \ T, valency A i :=
      (Finset.sum_sdiff (Finset.subset_univ T)).symm.trans (add_comm _ _)
    have hTsum : ∑ i ∈ T, valency A i = 1 + 2 * valency A a := by
      simp only [T, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, ha_ne_i0.symm, ha'_ne_i0.symm, ha.symm, or_self,
        not_false_eq_true, hA.valency_i₀, hA.valency_transposeIndex]; omega
    have hCsum : 2 ≤ ∑ i ∈ Finset.univ \ T, valency A i := by
      calc 2 = ∑ _i ∈ Finset.univ \ T, 1 := by simp [hcompl_card]
        _ ≤ ∑ i ∈ Finset.univ \ T, valency A i := Finset.sum_le_sum fun i _ ↦ hA.valency_pos i
    rw [← hA.sum_valency, hsum_split, hTsum]; omega
  have hdiag : (S * S) x₀ x₀ = -(2 * (valency A a : ℂ)) := by
    have h1 : S * S = A a * A a - A a * A (hA.transposeIndex a) -
        A (hA.transposeIndex a) * A a + A (hA.transposeIndex a) * A (hA.transposeIndex a) := by
      dsimp [S]; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
    have hev : ∀ i j : I, (A i * A j) x₀ x₀ = (intersectionNumber A i j i₀ : ℂ) := fun i j ↦ by
      rw [hA.mul_eq_sum_intersectionNumber, Matrix.sum_apply, Finset.sum_eq_single i₀]
      · simp [hA.apply_i₀]
      · intro k _ hki; simp [hA.diag_apply_eq k x₀, hki]
      · simp
    rw [h1]; simp only [Matrix.add_apply, Matrix.sub_apply, hev, hA.intersectionNumber_i₀_upper,
      hA.transposeIndex_involutive, hA.valency_transposeIndex, ha.symm, ha, ↓reduceIte]; ring
  have hXm1_ne : ((Fintype.card X : ℂ) - 1) ≠ 0 := by
    have : ((Fintype.card X - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have hc_val : c =
      -(2 * (valency A a : ℂ) * (Fintype.card X : ℂ)) / ((Fintype.card X : ℂ) - 1) := by
    have hd := congr_fun (congr_fun hS_sq x₀) x₀; rw [hdiag] at hd
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, allOnes_apply,
      smul_eq_mul, mul_one] at hd
    field_simp [hXne, hXm1_ne] at hd ⊢; linear_combination -hd
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : X, y₀ ≠ x₀ := by
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
    exact if h : u = x₀ then ⟨v, h ▸ huv.symm⟩ else ⟨u, h⟩
  have hoff : (S * S) x₀ y₀ = (2 * (valency A a : ℂ)) / ((Fintype.card X : ℂ) - 1) := by
    have h := congr_fun (congr_fun hS_sq x₀) y₀
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hy₀.symm, allOnes_apply,
      smul_eq_mul, mul_one, zero_sub, hc_val] at h
    rw [h]; field_simp [hXne, hXm1_ne]
  have hint : ∃ m : ℤ, (S * S) x₀ y₀ = (m : ℂ) := by
    let fZ : X → X → ℤ := fun u v ↦
      (if A a u v = 1 then 1 else 0) - (if A (hA.transposeIndex a) u v = 1 then 1 else 0)
    have hSc : ∀ u v, S u v = (fZ u v : ℂ) := fun u v ↦ by
      dsimp [S, fZ]
      rcases hA.isZeroOneMatrix a u v with h0 | h1 <;>
      rcases hA.isZeroOneMatrix (hA.transposeIndex a) u v with h0' | h1' <;> simp [*]
    refine ⟨∑ z : X, fZ x₀ z * fZ z y₀, ?_⟩
    rw [Matrix.mul_apply, Int.cast_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [hSc, hSc, Int.cast_mul]
  obtain ⟨m, hm⟩ := hint
  have hmulZ : m * ((Fintype.card X : ℤ) - 1) = 2 * (valency A a : ℤ) := by
    have h := hm.symm.trans hoff; field_simp [hXm1_ne] at h
    have hC : (m : ℂ) * ((Fintype.card X : ℂ) - 1) = (2 * valency A a : ℂ) := by
      linear_combination h
    exact_mod_cast hC
  have hka_pos : 0 < valency A a := hA.valency_pos a
  have hm_pos : 0 < m := by nlinarith
  nlinarith

private def boseMesnerOrthoSubmodule (hA : IsAssociationScheme i₀ A) :
    Submodule ℂ (Matrix X X ℂ) where
  carrier := {M ∈ hA.boseMesnerSubmodule | M * (((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ) = 0}
  add_mem' := fun ⟨h1, h1'⟩ ⟨h2, h2'⟩ ↦
    ⟨Submodule.add_mem _ h1 h2, by rw [Matrix.add_mul, h1', h2', add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, Matrix.zero_mul _⟩
  smul_mem' := fun c _ ⟨h1, h1'⟩ ↦
    ⟨Submodule.smul_mem _ c h1, by rw [Matrix.smul_mul, h1', smul_zero]⟩

private lemma boseMesner_mul_e0 (hA : IsAssociationScheme i₀ A) {M : Matrix X X ℂ}
    (hM : M ∈ hA.boseMesnerSubmodule) :
    ∃ c : ℂ,
      M * (((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ) = c • (((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ) ∧
      (((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ) * M =
        c • (((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ) := by
  obtain ⟨a, rfl⟩ := hA.mem_boseMesnerSubmodule_iff.mp hM
  refine ⟨∑ i, a i * (valency A i : ℂ), ?_, ?_⟩
  · rw [Finset.sum_mul, Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hA.mul_allOnes, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  · rw [Finset.mul_sum, Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hA.allOnes_mul, smul_smul, smul_smul, smul_smul]
    congr 1; ring

private lemma boseMesnerOrthoSubmodule_props (hA : IsAssociationScheme i₀ A) :
    let e0 : Matrix X X ℂ := ((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ
    IsStarMatrixAlg (boseMesnerOrthoSubmodule hA) (1 - e0) ∧
      (∀ M ∈ boseMesnerOrthoSubmodule hA, Mᵀ ∈ boseMesnerOrthoSubmodule hA) ∧
      (∀ M ∈ hA.boseMesnerSubmodule, Mᵀ = -M → M ∈ boseMesnerOrthoSubmodule hA) ∧
      Module.finrank ℂ (boseMesnerOrthoSubmodule hA) + 1 = Fintype.card I ∧
      ((∀ M ∈ boseMesnerOrthoSubmodule hA, ∀ N ∈ boseMesnerOrthoSubmodule hA, M * N = N * M) →
        IsCommAssociationScheme i₀ A) := by
  classical
  dsimp only
  obtain ⟨x₀⟩ := hA.nonempty_vertex
  have hXpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr hA.nonempty_vertex
  have hXne : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hXpos.ne'
  let e0 : Matrix X X ℂ := ((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ
  let I0 : Matrix X X ℂ := 1 - e0
  have he0_mem : e0 ∈ hA.boseMesnerSubmodule :=
    Submodule.smul_mem _ _ hA.allOnes_mem_boseMesnerSubmodule
  have he0_sq : e0 * e0 = e0 := by
    ext x y; simp only [e0, Matrix.smul_apply, Matrix.mul_apply, allOnes_apply, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]; field_simp [hXne]
  have he0_tr : e0ᵀ = e0 := by simp [e0]
  have he0_herm : e0ᴴ = e0 := by simp [e0, Matrix.conjTranspose_smul]
  have he0_ne : e0 ≠ 0 := fun h0 ↦ by simpa [e0, hXne] using congr_fun (congr_fun h0 x₀) x₀
  have hmem_e0 : ∀ {M : Matrix X X ℂ}, M ∈ boseMesnerOrthoSubmodule hA → M * e0 = 0 :=
    fun hM ↦ hM.2
  have he0_mul_zero : ∀ M ∈ boseMesnerOrthoSubmodule hA, e0 * M = 0 := fun M ⟨hM, hMe⟩ ↦ by
    obtain ⟨c, hc1, hc2⟩ := boseMesner_mul_e0 hA hM
    rw [hc2, (smul_eq_zero.mp (hc1.symm.trans hMe)).resolve_right he0_ne, zero_smul]
  have hA0_alg : IsStarMatrixAlg (boseMesnerOrthoSubmodule hA) I0 :=
    ⟨⟨Submodule.sub_mem _ hA.one_mem_boseMesnerSubmodule he0_mem,
        by change I0 * e0 = 0; rw [Matrix.sub_mul, Matrix.one_mul, he0_sq, sub_self]⟩,
      by simp [I0, Matrix.conjTranspose_sub, he0_herm],
      fun M hM ↦ ⟨by rw [Matrix.sub_mul, Matrix.one_mul, he0_mul_zero M hM, sub_zero],
        by rw [Matrix.mul_sub, Matrix.mul_one, hmem_e0 hM, sub_zero]⟩,
      fun M hM N hN ↦ ⟨hA.mul_mem_boseMesnerSubmodule hM.1 hN.1, by
        change (M * N) * e0 = 0; rw [Matrix.mul_assoc, hmem_e0 hN, Matrix.mul_zero]⟩,
      fun M hM ↦ ⟨hA.conjTranspose_mem_boseMesnerSubmodule hM.1, by
        change Mᴴ * e0 = 0
        rw [← he0_herm, ← Matrix.conjTranspose_mul, he0_mul_zero M hM, Matrix.conjTranspose_zero]⟩⟩
  have hA0_tr : ∀ M ∈ boseMesnerOrthoSubmodule hA, Mᵀ ∈ boseMesnerOrthoSubmodule hA := fun M hM ↦
    ⟨hA.transpose_mem_boseMesnerSubmodule hM.1, by
      change Mᵀ * e0 = 0
      rw [← he0_tr, ← Matrix.transpose_mul, he0_mul_zero M hM, Matrix.transpose_zero]⟩
  have hskew_mem : ∀ M ∈ hA.boseMesnerSubmodule, Mᵀ = -M → M ∈ boseMesnerOrthoSubmodule hA :=
    fun M hM hMt ↦ by
      refine ⟨hM, ?_⟩; obtain ⟨c, hc1, hc2⟩ := boseMesner_mul_e0 hA hM
      have h1 : (M * e0)ᵀ = e0 * Mᵀ := by rw [Matrix.transpose_mul, he0_tr]
      rw [hc1, hMt, Matrix.transpose_smul, he0_tr, Matrix.mul_neg, hc2, ← neg_smul] at h1
      have hc0 : c = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp (by
        have : c • e0 + c • e0 = c • e0 + (-c) • e0 := by rw [← h1]
        rw [← add_smul, ← add_smul, add_neg_cancel, zero_smul] at this
        simpa [two_mul] using this)).resolve_right he0_ne)).resolve_left two_ne_zero
      rw [hc1, hc0, zero_smul]
  let φ : hA.boseMesnerSubmodule →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ (Fintype.card X : ℂ) * (M.1 * e0) x₀ x₀
      map_add' := fun _ _ ↦ by simp [Matrix.add_mul, mul_add]
      map_smul' := fun _ _ ↦ by simp; ring }
  have hA0_dim : Module.finrank ℂ (boseMesnerOrthoSubmodule hA) + 1 = Fintype.card I := by
    have eKer : LinearMap.ker φ ≃ₗ[ℂ] boseMesnerOrthoSubmodule hA :=
      { toFun := fun M ↦ ⟨M.1.1, M.1.2, by
          obtain ⟨c, hc1, _⟩ := boseMesner_mul_e0 hA M.1.2
          have h0 : (Fintype.card X : ℂ) * (M.1.1 * e0) x₀ x₀ = 0 := M.2
          rw [hc1] at h0
          simp only [Matrix.smul_apply, allOnes_apply, smul_eq_mul, mul_one] at h0
          have hc0 : c = 0 := by
            have hsimp : (Fintype.card X : ℂ) * (c * (Fintype.card X : ℂ)⁻¹) = c := by
              field_simp [hXne]
            rwa [hsimp] at h0
          rw [hc1, hc0, zero_smul]⟩
        invFun := fun M ↦ ⟨⟨M.1, M.2.1⟩, by
          change (Fintype.card X : ℂ) * (M.1 * e0) x₀ x₀ = 0
          rw [hmem_e0 M.2, Matrix.zero_apply, mul_zero]⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun z _ ↦
      ⟨z • ⟨e0, he0_mem⟩, by
        have hφ1 : φ ⟨e0, he0_mem⟩ = 1 := by
          change (Fintype.card X : ℂ) * (e0 * e0) x₀ x₀ = 1
          rw [he0_sq]; simp [e0, mul_inv_cancel₀ hXne]
        rw [map_smul, hφ1, smul_eq_mul, mul_one]⟩
    rw [hrange, finrank_top, Module.finrank_self, LinearEquiv.finrank_eq eKer,
      hA.finrank_boseMesnerSubmodule] at hrn; omega
  refine ⟨hA0_alg, hA0_tr, hskew_mem, hA0_dim, fun hcomm0 ↦ ?_⟩
  rw [← hA.boseMesnerSubalgebra_comm_iff]; intro M hM N hN
  obtain ⟨c, hc1, _⟩ := boseMesner_mul_e0 hA hM; obtain ⟨d, hd1, _⟩ := boseMesner_mul_e0 hA hN
  have hM0 : M - c • e0 ∈ boseMesnerOrthoSubmodule hA :=
    ⟨Submodule.sub_mem _ hM (Submodule.smul_mem _ c he0_mem), by
      change (M - c • e0) * e0 = 0
      rw [Matrix.sub_mul, Matrix.smul_mul, he0_sq, hc1, sub_self]⟩
  have hN0 : N - d • e0 ∈ boseMesnerOrthoSubmodule hA :=
    ⟨Submodule.sub_mem _ hN (Submodule.smul_mem _ d he0_mem), by
      change (N - d • e0) * e0 = 0
      rw [Matrix.sub_mul, Matrix.smul_mul, he0_sq, hd1, sub_self]⟩
  rw [← add_sub_cancel (c • e0) M, ← add_sub_cancel (d • e0) N]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, he0_sq,
    hmem_e0 hM0, hmem_e0 hN0, he0_mul_zero _ hM0, he0_mul_zero _ hN0, smul_zero, add_zero,
    zero_add, smul_smul, mul_comm c d, hcomm0 _ hM0 _ hN0]

/-- **Rank $\le 5$ Commutativity Theorem**: every finite association scheme of rank at most $5$
($|I| \le 5$) is commutative. -/
theorem IsAssociationScheme.isCommAssociationScheme_of_card_le_five
    (hA : IsAssociationScheme i₀ A) (hcard : Fintype.card I ≤ 5) :
    IsCommAssociationScheme i₀ A := by
  classical
  let e0 : Matrix X X ℂ := ((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ
  let I0 : Matrix X X ℂ := 1 - e0
  obtain ⟨hA0_alg, hA0_tr, hskew_mem, hA0_dim, hcomm_of⟩ := boseMesnerOrthoSubmodule_props hA
  apply hcomm_of
  by_cases hle3 : Module.finrank ℂ (boseMesnerOrthoSubmodule hA) ≤ 3
  · exact isStarMatrixAlg_comm_of_finrank_le_three _ hle3
      (boseMesnerOrthoSubmodule hA) I0 hA0_alg rfl
  · by_contra hnc
    obtain ⟨Φ, hΦ1, hΦmul⟩ := exists_matrixTwo_iso_of_finrank_eq_four hA0_alg (by omega) hnc
    let trA0 : boseMesnerOrthoSubmodule hA →ₗ[ℂ] boseMesnerOrthoSubmodule hA :=
      { toFun := fun M ↦ ⟨M.1ᵀ, hA0_tr M.1 M.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (Matrix.transpose_add _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (Matrix.transpose_smul _ _) }
    let τ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
      Φ.symm.toLinearMap.comp (trA0.comp Φ.toLinearMap)
    have hτ : ∀ B, (Φ (τ B)).1 = (Φ B).1ᵀ := fun B ↦ by simp [τ, trA0]
    obtain ⟨hτskew, hτdim⟩ := matrixTwo_antiInvolution_props τ
      (Φ.injective (Subtype.ext (by rw [hτ, hΦ1]; simp [Matrix.transpose_sub])))
      (fun B C ↦ Φ.injective (Subtype.ext (by rw [hτ, hΦmul, hΦmul, hτ, hτ, Matrix.transpose_mul])))
      (fun B ↦ Φ.injective (Subtype.ext (by rw [hτ, hτ, Matrix.transpose_transpose])))
    let nsym : Finset I := Finset.univ.filter fun i ↦ hA.transposeIndex i ≠ i
    have hnsym_ne : nsym.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
      hnc fun M hM N hN ↦ (hA.boseMesnerSubalgebra_comm_iff.mpr
        (IsSymmAssociationScheme.isCommAssociationScheme ⟨hA, fun i ↦ by
          rw [Matrix.IsSymm, hA.transpose_eq i]
          by_contra hne; exact Finset.notMem_empty i
            (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun heq ↦ hne (congr_arg A heq)⟩)⟩))
        M hM.1 N hN.1
    obtain ⟨a, ha⟩ := hnsym_ne
    have ha_ne : hA.transposeIndex a ≠ a := (Finset.mem_filter.mp ha).2
    let rem : Finset I := (nsym.erase a).erase (hA.transposeIndex a)
    by_cases hrem : rem.Nonempty
    · obtain ⟨b, hb⟩ := hrem
      have hb_nsym : b ∈ nsym := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2
      have hba : b ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      have hba' : b ≠ hA.transposeIndex a := (Finset.mem_erase.mp hb).1
      have hb_ne : hA.transposeIndex b ≠ b := (Finset.mem_filter.mp hb_nsym).2
      have hb'_ne_a : hA.transposeIndex b ≠ a :=
        fun h ↦ hba' (by rw [← h, hA.transposeIndex_involutive])
      have hb'_ne_a' : hA.transposeIndex b ≠ hA.transposeIndex a := fun h ↦
        hba (by rw [← hA.transposeIndex_involutive b, h, hA.transposeIndex_involutive])
      have hinv_m : ∀ i ∈ nsym, hA.transposeIndex i ∈ nsym := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
          (Finset.mem_filter.mp hi).2 (h.symm.trans (hA.transposeIndex_involutive i))⟩
      have hsub : ({a, hA.transposeIndex a, b, hA.transposeIndex b} : Finset I) ⊆ nsym := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ha
        · exact hinv_m a ha
        · exact hb_nsym
        · exact hinv_m b hb_nsym
      have hnsym_le4 : nsym.card ≤ 4 := by
        have hle := Finset.card_le_card (show nsym ⊆ Finset.univ.erase i₀ from fun i hi ↦
          Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_filter.mp hi).2 (by rw [h, hA.transposeIndex_i₀]),
              Finset.mem_univ i⟩)
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ] at hle; omega
      have hnsym_eq : nsym = {a, hA.transposeIndex a, b, hA.transposeIndex b} :=
        (Finset.eq_of_subset_of_card_le hsub (by
          simp [ha_ne.symm, hba.symm, hba'.symm, hb_ne.symm, hb'_ne_a.symm, hb'_ne_a'.symm]
          omega)).symm
      exact rank_five_four_nsym_false hA (fun M (h : M ∈ boseMesnerOrthoSubmodule hA) ↦ h.1)
        hskew_mem Φ τ hτ hτdim ha_ne hb_ne hba hba' fun i hi ↦ by
          have hm : i ∈ ({a, hA.transposeIndex a, b, hA.transposeIndex b} : Finset I) :=
            hnsym_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          simpa using hm
    · let S := A a - A (hA.transposeIndex a)
      have hS_A0 : S ∈ boseMesnerOrthoSubmodule hA :=
        hskew_mem S (Submodule.sub_mem _ (hA.apply_mem_boseMesnerSubmodule _)
          (hA.apply_mem_boseMesnerSubmodule _)) (by simp [S, Matrix.transpose_sub, hA.transpose_eq])
      let B := Φ.symm ⟨S, hS_A0⟩
      have hB_skew : τ B = -B := Φ.injective (Subtype.ext (by
        rw [hτ]; simp [B, S, Matrix.transpose_sub, hA.transpose_eq]))
      have hS_sq : S * S = (-B.det) • I0 := by
        have h1 : (Φ (B * B)).1 = S * S := by rw [hΦmul]; simp [B]
        rw [← h1, (hτskew B hB_skew).2, map_smul]; simp [hΦ1, I0, e0]
      exact rank_five_two_nsym_false hA (by omega) ha_ne hS_sq

end RankLeFiveMain
end RankLeFiveCommutativity

/-! ### Section 2: Real-Spectrum Normal Matrices and Rank-6 Lower Bound for DSRGs -/

section NormalRealSpectrumAndDSRG

/-- Every normal complex square matrix whose eigenvalues are all real is Hermitian. -/
theorem Matrix.isHermitian_of_isStarNormal_of_eigenvalue_im_eq_zero {X : Type*} [Fintype X]
    {M : Matrix X X ℂ} [IsStarNormal M]
    (hreal : ∀ μ : ℂ, (∃ v : X → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v) → μ.im = 0) :
    M.IsHermitian := by
  classical
  obtain ⟨U, hU, d, hd⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal M
  have hstar_mul : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hM_eq := conj_unitary_symm hU hd
  have hd_real : ∀ x : X, (d x).im = 0 := fun x ↦ hreal (d x)
    ⟨U *ᵥ Pi.single x (1 : ℂ), fun h0 ↦ by
      have h1 := congr_arg (star U *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, hstar_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      simpa using congr_fun h1 x, by
      rw [hM_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hstar_mul,
        Matrix.mul_one, ← Matrix.mulVec_mulVec]
      have hdiag : Matrix.diagonal d *ᵥ Pi.single x (1 : ℂ) = d x • Pi.single x (1 : ℂ) := by
        ext y; by_cases hxy : y = x <;> simp [Matrix.mulVec_diagonal, hxy]
      rw [hdiag, Matrix.mulVec_smul]⟩
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, hM_eq]
  simp only [star_mul, star_star, Matrix.mul_assoc]
  congr 2; rw [Matrix.star_eq_conjTranspose]; ext x y
  by_cases hxy : x = y
  · subst hxy; simp [Complex.conj_eq_iff_im.mpr (hd_real x)]
  · simp [Matrix.conjTranspose_apply, hxy, Ne.symm hxy]

section DSRGBounds
variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ}

private lemma dsrg_disc_neg_false {D : Digraph X} (hloop : D.IsLoopless) (x₀ : X)
    {k t l μ : ℕ} (ht : 0 < t) (htk : t < k)
    (hrow : adjMatrix D ℝ * allOnes X ℝ = (k : ℝ) • allOnes X ℝ)
    (hsq : adjMatrix D ℝ * adjMatrix D ℝ =
      (t : ℝ) • 1 + (l : ℝ) • adjMatrix D ℝ + (μ : ℝ) • (allOnes X ℝ - 1 - adjMatrix D ℝ))
    (htr_re : (k : ℝ) + ((Fintype.card X - 1 : ℕ) : ℝ) * (((l : ℝ) - (μ : ℝ)) / 2) = 0) :
    False := by
  classical
  have hXpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hparam : (k : ℝ) ^ 2 = (t : ℝ) - (μ : ℝ) + ((l : ℝ) - (μ : ℝ)) * (k : ℝ) +
      (μ : ℝ) * (Fintype.card X : ℝ) := by
    have h1 := congr_arg (· * allOnes X ℝ) hsq
    have hA2J : (adjMatrix D ℝ * adjMatrix D ℝ) * allOnes X ℝ = ((k : ℝ) ^ 2) • allOnes X ℝ := by
      rw [Matrix.mul_assoc, hrow, Matrix.mul_smul, hrow, smul_smul, sq]
    have hJ2 : allOnes X ℝ * allOnes X ℝ = (Fintype.card X : ℝ) • allOnes X ℝ := by
      ext x y; simp [Matrix.mul_apply]
    rw [hA2J] at h1
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hrow, hJ2,
      smul_smul] at h1
    have hev := congr_fun (congr_fun h1 x₀) x₀
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, allOnes_apply,
      smul_eq_mul, mul_one] at hev
    linarith
  have hk_le : k ≤ Fintype.card X - 1 := by
    have h1 := congr_fun (congr_fun hrow x₀) x₀
    simp only [Matrix.mul_apply, allOnes_apply, mul_one, Matrix.smul_apply, smul_eq_mul] at h1
    have hle : ∑ y : X, adjMatrix D ℝ x₀ y ≤ ((Fintype.card X - 1 : ℕ) : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀),
        Digraph.adjMatrix_apply_of_not_adj (hloop x₀), zero_add]
      calc ∑ y ∈ Finset.univ.erase x₀, adjMatrix D ℝ x₀ y
          ≤ ∑ _y ∈ Finset.univ.erase x₀, (1 : ℝ) := Finset.sum_le_sum fun y _ ↦ by
            simp only [PaperLib.Digraph.adjMatrix_apply]; split_ifs <;> norm_num
        _ = ((Fintype.card X - 1 : ℕ) : ℝ) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ x₀)]
    rw [h1] at hle; exact_mod_cast hle
  have hZ1 : ((μ : ℤ) - (l : ℤ)) * ((Fintype.card X - 1 : ℕ) : ℤ) = 2 * (k : ℤ) := by
    have hR : ((μ : ℝ) - (l : ℝ)) * ((Fintype.card X - 1 : ℕ) : ℝ) = 2 * (k : ℝ) := by linarith
    exact_mod_cast hR
  have hZ2 : (k : ℤ) * (k : ℤ) = (t : ℤ) + ((l : ℤ) - (μ : ℤ)) * (k : ℤ) +
      (μ : ℤ) * ((Fintype.card X - 1 : ℕ) : ℤ) := by
    have hXn : ((Fintype.card X - 1 : ℕ) : ℝ) = (Fintype.card X : ℝ) - 1 := by
      rw [Nat.cast_sub hXpos, Nat.cast_one]
    exact_mod_cast (by rw [hXn]; linarith :
      (k : ℝ) * (k : ℝ) = (t : ℝ) + ((l : ℝ) - (μ : ℝ)) * (k : ℝ) +
        (μ : ℝ) * ((Fintype.card X - 1 : ℕ) : ℝ))
  let dInt : ℤ := (μ : ℤ) - (l : ℤ)
  have hZ1' : dInt * ((Fintype.card X - 1 : ℕ) : ℤ) = 2 * (k : ℤ) := hZ1
  have hd_cases : dInt = 1 ∨ dInt = 2 := by
    have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
    have hnm1_pos : (0 : ℤ) < ((Fintype.card X - 1 : ℕ) : ℤ) := by omega
    have hd_pos : 0 < dInt := by nlinarith
    have hd_le : dInt ≤ 2 := by nlinarith
    omega
  rcases hd_cases with hd1 | hd2
  · have hnm1 : ((Fintype.card X - 1 : ℕ) : ℤ) = 2 * (k : ℤ) := by nlinarith
    have ht_eq : (t : ℤ) = (k : ℤ) * ((k : ℤ) + 1 - 2 * (μ : ℤ)) := by
      have : (l : ℤ) - (μ : ℤ) = -1 := by omega
      nlinarith
    have : 0 < (k : ℤ) + 1 - 2 * (μ : ℤ) := by nlinarith
    nlinarith
  · have hnm1 : ((Fintype.card X - 1 : ℕ) : ℤ) = (k : ℤ) := by nlinarith
    have ht_eq : (t : ℤ) = (k : ℤ) * ((k : ℤ) + 2 - (μ : ℤ)) := by
      have : (l : ℤ) - (μ : ℤ) = -2 := by omega
      nlinarith
    have : 0 < (k : ℤ) + 2 - (μ : ℤ) := by nlinarith
    nlinarith

private lemma dsrg_normal_diag_data {D : Digraph X} [Nonempty X] {k t l μ : ℕ}
    (hM_norm : IsStarNormal (adjMatrix D ℂ))
    (hrow : adjMatrix D ℝ * allOnes X ℝ = (k : ℝ) • allOnes X ℝ)
    (hcol : allOnes X ℝ * adjMatrix D ℝ = (k : ℝ) • allOnes X ℝ)
    (hsq : adjMatrix D ℝ * adjMatrix D ℝ =
      (t : ℝ) • 1 + (l : ℝ) • adjMatrix D ℝ + (μ : ℝ) • (allOnes X ℝ - 1 - adjMatrix D ℝ)) :
    ∃ (U : Matrix X X ℂ) (_ : U ∈ Matrix.unitaryGroup X ℂ) (d : X → ℂ) (x₀ : X),
      star U * adjMatrix D ℂ * U = Matrix.diagonal d ∧
      d x₀ = k ∧
      ∀ x ≠ x₀, d x * d x = ((t : ℂ) - (μ : ℂ)) + ((l : ℂ) - (μ : ℂ)) * d x := by
  classical
  have hXpos : 0 < Fintype.card X := Fintype.card_pos
  have hXne : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hXpos.ne'
  let M : Matrix X X ℂ := adjMatrix D ℂ
  let e0 : Matrix X X ℂ := ((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ
  have he0_norm : IsStarNormal e0 :=
    ⟨by rw [Matrix.star_eq_conjTranspose]; simp [e0, Matrix.conjTranspose_smul]⟩
  have he0_sq : e0 * e0 = e0 := by
    ext x y; simp only [e0, Matrix.smul_apply, Matrix.mul_apply, allOnes_apply, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]; field_simp [hXne]
  have he0_tr : e0.trace = 1 := by
    simp only [e0, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, allOnes_apply, smul_eq_mul,
      mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ hXne
  have hMJ : M * allOnes X ℂ = (k : ℂ) • allOnes X ℂ := by
    ext x y; simpa [M, Matrix.mul_apply, Digraph.ofReal_adjMatrix_apply] using
      congr_arg Complex.ofReal (congr_fun (congr_fun hrow x) y)
  have hJM : allOnes X ℂ * M = (k : ℂ) • allOnes X ℂ := by
    ext x y; simpa [M, Matrix.mul_apply, Digraph.ofReal_adjMatrix_apply] using
      congr_arg Complex.ofReal (congr_fun (congr_fun hcol x) y)
  have hMe0 : M * e0 = (k : ℂ) • e0 := by dsimp [e0]; rw [Matrix.mul_smul, hMJ, smul_comm]
  have he0M : e0 * M = (k : ℂ) • e0 := by dsimp [e0]; rw [Matrix.smul_mul, hJM, smul_comm]
  have hMsq : M * M = ((t : ℂ) - (μ : ℂ)) • 1 + ((l : ℂ) - (μ : ℂ)) • M +
      ((μ : ℂ) * (Fintype.card X : ℂ)) • e0 := by
    ext x y
    have h := congr_arg Complex.ofReal (congr_fun (congr_fun hsq x) y)
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      allOnes_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one,
      Digraph.ofReal_adjMatrix_apply] at h
    rw [show ((1 : Matrix X X ℝ) x y : ℂ) = (1 : Matrix X X ℂ) x y by
      by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]] at h
    simp only [M, e0, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, allOnes_apply,
      smul_eq_mul, mul_one]; rw [h]; field_simp [hXne]; ring
  obtain ⟨U, hU, d, hd⟩ := TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal ![e0, M]
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp [Commute, SemiconjBy, hMe0, he0M])
  have hstar_mul : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hmul_star : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hd0 : star U * e0 * U = Matrix.diagonal (d 0) := hd 0
  have hdM : star U * M * U = Matrix.diagonal (d 1) := hd 1
  have hd0_01 : ∀ x, d 0 x = 0 ∨ d 0 x = 1 := fun x ↦ by
    have hsq' : Matrix.diagonal (d 0) * Matrix.diagonal (d 0) = Matrix.diagonal (d 0) := by
      rw [← hd0, conj_unitary_mul hU, he0_sq]
    have hxx := congr_fun (congr_fun hsq' x) x
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hxx
    exact (mul_eq_zero.mp (by linear_combination hxx : d 0 x * (d 0 x - 1) = 0)).imp_right
      sub_eq_zero.mp
  let S1 : Finset X := Finset.univ.filter fun x ↦ d 0 x = 1
  have hS1_card : S1.card = 1 := by
    have htr : ∑ x : X, d 0 x = 1 := (Matrix.trace_diagonal (d 0)).symm.trans (by
      rw [← hd0, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hmul_star, Matrix.one_mul, he0_tr])
    apply Nat.cast_injective (R := ℂ)
    rw [Nat.cast_one, ← htr, Finset.card_eq_sum_ones, Nat.cast_sum,
      ← Finset.sum_subset (Finset.subset_univ S1)]
    · exact Finset.sum_congr rfl fun x hx ↦ by simpa using (Finset.mem_filter.mp hx).2.symm
    · intro x _ hx
      exact (hd0_01 x).resolve_right fun h1 ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩)
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hS1_card
  have hd0_x₀ : d 0 x₀ = 1 :=
    (Finset.mem_filter.mp (show x₀ ∈ S1 from hx₀ ▸ Finset.mem_singleton_self x₀)).2
  have hd0_ne : ∀ x ≠ x₀, d 0 x = 0 := fun x hx ↦ (hd0_01 x).resolve_right fun h1 ↦
    hx (Finset.mem_singleton.mp (hx₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩))
  refine ⟨U, hU, d 1, x₀, hdM, ?_, fun x hx ↦ ?_⟩
  · have hm : Matrix.diagonal (d 1) * Matrix.diagonal (d 0) = (k : ℂ) • Matrix.diagonal (d 0) := by
      rw [← hdM, ← hd0, conj_unitary_mul hU, hMe0, Matrix.mul_smul, Matrix.smul_mul]
    simpa [Matrix.diagonal_mul_diagonal, hd0_x₀] using congr_fun (congr_fun hm x₀) x₀
  · have hm : Matrix.diagonal (d 1) * Matrix.diagonal (d 1) =
        ((t : ℂ) - (μ : ℂ)) • 1 + ((l : ℂ) - (μ : ℂ)) • Matrix.diagonal (d 1) +
          ((μ : ℂ) * (Fintype.card X : ℂ)) • Matrix.diagonal (d 0) := by
      rw [← hdM, ← hd0, conj_unitary_mul hU, hMsq]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hstar_mul]
    simpa [Matrix.diagonal_mul_diagonal, hd0_ne x hx] using congr_fun (congr_fun hm x) x

/-- If a loopless directed strongly regular graph $D$ with parameters $(n, k, t, \lambda, \mu)$
satisfying $0 < t < k$ has its adjacency matrix inside the Bose--Mesner algebra of an association
scheme $(A_i)_{i \in I}$, then the scheme cannot be commutative. -/
theorem IsAssociationScheme.not_isCommAssociationScheme_of_dsrg
    (hA : IsAssociationScheme i₀ A) {D : Digraph X} (hloop : D.IsLoopless)
    (hmem : adjMatrix D ℂ ∈ hA.boseMesnerSubalgebra) {k t l μ : ℕ} (ht : 0 < t) (htk : t < k)
    (hrow : adjMatrix D ℝ * allOnes X ℝ = (k : ℝ) • allOnes X ℝ)
    (hcol : allOnes X ℝ * adjMatrix D ℝ = (k : ℝ) • allOnes X ℝ)
    (hsq : adjMatrix D ℝ * adjMatrix D ℝ =
      (t : ℝ) • 1 + (l : ℝ) • adjMatrix D ℝ + (μ : ℝ) • (allOnes X ℝ - 1 - adjMatrix D ℝ)) :
    ¬ IsCommAssociationScheme i₀ A := by
  classical
  intro hcomm
  have _ : Nonempty X := hA.nonempty_vertex
  let M : Matrix X X ℂ := adjMatrix D ℂ
  have hM_norm : IsStarNormal M := ⟨by
    rw [Matrix.star_eq_conjTranspose]
    exact (hA.boseMesnerSubalgebra_comm_iff.mpr hcomm) _
      (hA.conjTranspose_mem_boseMesnerSubmodule hmem) _ hmem⟩
  obtain ⟨U, hU, d, x₀, hdM, hdM_x₀, hdM_quad⟩ := dsrg_normal_diag_data hM_norm hrow hcol hsq
  have hmul_star : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  let Δ : ℝ := ((l : ℝ) - (μ : ℝ)) ^ 2 + 4 * ((t : ℝ) - (μ : ℝ))
  by_cases hΔ : 0 ≤ Δ
  · have hd_real : ∀ x : X, (d x).im = 0 := fun x ↦ by
      by_cases hx : x = x₀
      · subst hx; simp [hdM_x₀]
      · let z : ℂ := d x - (((l : ℝ) - (μ : ℝ)) / 2 : ℝ)
        have hz_sq : z * z = ((Δ / 4 : ℝ) : ℂ) := by
          dsimp [z, Δ]; push_cast; linear_combination hdM_quad x hx
        have him := congr_arg Complex.im hz_sq; have hre := congr_arg Complex.re hz_sq
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re] at him hre
        have hzim0 : z.im = 0 := by
          rcases mul_eq_zero.mp (by linarith : z.re * z.im = 0) with hzre0 | hzim0
          · nlinarith
          · exact hzim0
        simpa [z] using hzim0
    have hM_herm : M.IsHermitian := by
      rw [show M = U * Matrix.diagonal d * star U from conj_unitary_symm hU hdM]
      exact isHermitian_of_conj_diagonal_real U hd_real
    have hM_symm : ∀ y : X, adjMatrix D ℝ y x₀ = adjMatrix D ℝ x₀ y := fun y ↦ by
      have h := congr_fun (congr_fun hM_herm.eq x₀) y
      simp only [M, Matrix.conjTranspose_apply, ← Digraph.ofReal_adjMatrix_apply, Complex.star_def,
        Complex.conj_ofReal] at h
      exact Complex.ofReal_injective h
    have hdiag_k : (adjMatrix D ℝ * adjMatrix D ℝ) x₀ x₀ = (k : ℝ) := by
      have h1 := congr_fun (congr_fun hrow x₀) x₀
      simp only [Matrix.mul_apply, allOnes_apply, mul_one, Matrix.smul_apply, smul_eq_mul] at h1
      rw [Matrix.mul_apply, ← h1]
      exact Finset.sum_congr rfl fun y _ ↦ by
        rw [hM_symm y]; simp only [PaperLib.Digraph.adjMatrix_apply]; split_ifs <;> ring
    have hdiag_t : (adjMatrix D ℝ * adjMatrix D ℝ) x₀ x₀ = (t : ℝ) := by
      have h := congr_fun (congr_fun hsq x₀) x₀
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        allOnes_apply, smul_eq_mul, Digraph.adjMatrix_apply_of_not_adj (hloop x₀)] at h; linarith
    exact htk.ne (Nat.cast_injective (hdiag_k.symm.trans hdiag_t)).symm
  · push Not at hΔ
    have hd_re : ∀ x ≠ x₀, (d x).re = ((l : ℝ) - (μ : ℝ)) / 2 := fun x hx ↦ by
      let z : ℂ := d x - (((l : ℝ) - (μ : ℝ)) / 2 : ℝ)
      have hz_sq : z * z = ((Δ / 4 : ℝ) : ℂ) := by
        dsimp [z, Δ]; push_cast; linear_combination hdM_quad x hx
      have him := congr_arg Complex.im hz_sq; have hre := congr_arg Complex.re hz_sq
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re] at him hre
      have hzre0 : z.re = 0 := by
        rcases mul_eq_zero.mp (by linarith : z.re * z.im = 0) with hzre0 | hzim0
        · exact hzre0
        · nlinarith
      have : (d x).re - ((l : ℝ) - (μ : ℝ)) / 2 = 0 := by simpa [z] using hzre0
      linarith
    have htr0 : M.trace = 0 :=
      Finset.sum_eq_zero fun x _ ↦ Digraph.adjMatrix_apply_of_not_adj (hloop x)
    have htr_eq : ∑ x : X, d x = 0 := (Matrix.trace_diagonal d).symm.trans (by
      rw [← hdM, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hmul_star, Matrix.one_mul, htr0])
    have htr_re : (k : ℝ) + ((Fintype.card X - 1 : ℕ) : ℝ) * (((l : ℝ) - (μ : ℝ)) / 2) = 0 := by
      have hre := congr_arg Complex.re htr_eq
      rw [Complex.re_sum, Complex.zero_re, ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hdM_x₀,
        Complex.natCast_re, Finset.sum_congr rfl fun x hx ↦ hd_re x (Finset.mem_erase.mp hx).1,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
        nsmul_eq_mul] at hre
      exact hre
    exact dsrg_disc_neg_false hloop x₀ ht htk hrow hsq htr_re

/-- **Rank-$\ge 6$ Lower Bound for DSRGs in Association Schemes**: any association scheme whose
Bose--Mesner algebra contains the adjacency matrix of a loopless directed strongly regular graph
with $0 < t < k$ has rank at least $6$. -/
theorem IsAssociationScheme.six_le_card_of_dsrg
    (hA : IsAssociationScheme i₀ A) {D : Digraph X} (hloop : D.IsLoopless)
    (hmem : adjMatrix D ℂ ∈ hA.boseMesnerSubalgebra) {k t l μ : ℕ} (ht : 0 < t) (htk : t < k)
    (hrow : adjMatrix D ℝ * allOnes X ℝ = (k : ℝ) • allOnes X ℝ)
    (hcol : allOnes X ℝ * adjMatrix D ℝ = (k : ℝ) • allOnes X ℝ)
    (hsq : adjMatrix D ℝ * adjMatrix D ℝ =
      (t : ℝ) • 1 + (l : ℝ) • adjMatrix D ℝ + (μ : ℝ) • (allOnes X ℝ - 1 - adjMatrix D ℝ)) :
    6 ≤ Fintype.card I := by
  by_contra hlt
  exact hA.not_isCommAssociationScheme_of_dsrg hloop hmem ht htk hrow hcol hsq
    (hA.isCommAssociationScheme_of_card_le_five (by omega))

end DSRGBounds
end NormalRealSpectrumAndDSRG

/-! ### Section 3: Sharpness Witness -/

section ConcreteWitnesses
namespace AssociationScheme

/-- Sharpness witness for `IsAssociationScheme.not_isCommAssociationScheme_of_dsrg`: dropping
`D.IsLoopless` allows the complete looped digraph `⊤` on `Fin 3` to satisfy the DSRG matrix
equations with $k = 3, t = 1, \lambda = 3, \mu = 1$ ($0 < t < k$) inside the rank-$2$ commutative
scheme `completeSchemeAdj (Fin 3)`. -/
theorem exists_looped_dsrg_in_comm_scheme :
    let hcomm := (isSymmAssociationScheme_completeSchemeAdj (Fin 3)).isCommAssociationScheme
    let D : Digraph (Fin 3) := ⊤
    adjMatrix D ℂ ∈ hcomm.1.boseMesnerSubalgebra ∧
    adjMatrix D ℝ * allOnes (Fin 3) ℝ = (3 : ℝ) • allOnes (Fin 3) ℝ ∧
    allOnes (Fin 3) ℝ * adjMatrix D ℝ = (3 : ℝ) • allOnes (Fin 3) ℝ ∧
    adjMatrix D ℝ * adjMatrix D ℝ =
      (1 : ℝ) • 1 + (3 : ℝ) • adjMatrix D ℝ + (1 : ℝ) • (allOnes (Fin 3) ℝ - 1 - adjMatrix D ℝ) ∧
    IsCommAssociationScheme (0 : Fin 2) (completeSchemeAdj (Fin 3)) := by
  refine ⟨?_, ?_, ?_, ?_,
    (isSymmAssociationScheme_completeSchemeAdj (Fin 3)).isCommAssociationScheme⟩
  · have heq : adjMatrix (⊤ : Digraph (Fin 3)) ℂ = allOnes (Fin 3) ℂ := by ext x y; simp
    rw [heq]
    exact (isSymmAssociationScheme_completeSchemeAdj (Fin 3)).1.allOnes_mem_boseMesnerSubmodule
  · ext x y; simp [Matrix.mul_apply]
  · ext x y; simp [Matrix.mul_apply]
  · ext x y; fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply]

end AssociationScheme
end ConcreteWitnesses
