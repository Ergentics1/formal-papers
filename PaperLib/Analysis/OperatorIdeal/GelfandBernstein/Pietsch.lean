module

public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Separation
public import Mathlib.Analysis.RCLike.Basic

import TauCeti.Analysis.Normed.Module.KadecSnobar

/-!
# Pietsch's Approximation-to-Gelfand and Approximation-to-Kolmogorov Inequalities

Over $\mathbb{R}$ or $\mathbb{C}$, the approximation numbers $a_n(T)$ of any bounded linear
operator $T : E \to F$ between normed spaces are universally bounded above in terms of its Gelfand
numbers $c_n(T)$ and Kolmogorov numbers $d_n(T)$ with factor $1 + \sqrt{n}$ (hence $2\sqrt{n}$ for
$n \ge 1$). The Gelfand bound combines topological closure of finite-codimension subspaces with the
Garling–Gordon projection theorem, while the Kolmogorov bound applies the Kadec–Snobar projection
theorem to finite-dimensional subspaces of the codomain. Together with the three-dimensional
operators `ContinuousLinearMap.banachSeparationOp` ($\ell_\infty^3(\mathbb{R}) \to
\ell_2^3(\mathbb{R})$) and `ContinuousLinearMap.banachSeparationDualOp`
($\ell_2^3(\mathbb{R}) \to \ell_1^3(\mathbb{R})$), this exhibits nontrivial strict separation
sandwiched inside Pietsch's universal bound under standard Lean axioms.

## Main declarations

* `ContinuousLinearMap.singularValue_le_one_add_sqrt_mul_gelfandNumber`,
  `ContinuousLinearMap.singularValue_le_two_sqrt_mul_gelfandNumber`: Pietsch's universal upper
  bounds $a_n(T) \le (1 + \sqrt{n})\,c_n(T)$ and (for $n \ge 1$) $a_n(T) \le 2\sqrt{n}\,c_n(T)$.
* `ContinuousLinearMap.singularValue_le_one_add_sqrt_mul_kolmogorovNumber`,
  `ContinuousLinearMap.singularValue_le_two_sqrt_mul_kolmogorovNumber`: Pietsch's universal upper
  bounds $a_n(T) \le (1 + \sqrt{n})\,d_n(T)$ and (for $n \ge 1$) $a_n(T) \le 2\sqrt{n}\,d_n(T)$.
* `ContinuousLinearMap.singularValue_le_one_add_sqrt_mul_min_gelfandNumber_kolmogorovNumber`,
  `ContinuousLinearMap.singularValue_le_two_sqrt_mul_min_gelfandNumber_kolmogorovNumber`: combined
  upper bounds against $\min(c_n(T), d_n(T))$.
* `ContinuousLinearMap.banachSeparationOp_gelfandNumber_one_lt_singularValue_and_le_pietsch`,
  `ContinuousLinearMap.banachSeparationDualOp_kolmogorovNumber_one_lt_singularValue_and_le_pietsch`:
  explicit three-dimensional sandwich witnesses at $n = 1$.
-/

public section

open scoped NNReal

namespace ContinuousLinearMap

private lemma finiteDimensional_of_rank_le_nat {K M : Type*} [DivisionRing K] [AddCommGroup M]
    [Module K M] {n : ℕ} (h : Module.rank K M ≤ n) : FiniteDimensional K M :=
  Module.rank_lt_aleph0_iff.mp (h.trans_lt Cardinal.natCast_lt_aleph0)

private lemma one_add_sqrt_le_two_sqrt {n : ℕ} (hn : 1 ≤ n) :
    1 + Real.sqrt n ≤ 2 * Real.sqrt n := by
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  linarith

section PietschBounds

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem singularValue_le_one_add_sqrt_mul_norm_comp_subtypeL
    (T : E →L[𝕜] F) {n : ℕ} {M : Submodule 𝕜 E} (hM : Module.rank 𝕜 (E ⧸ M) ≤ n) :
    (T.singularValue n : ℝ) ≤ (1 + Real.sqrt n) * ‖T ∘L M.subtypeL‖ := by
  set Mbar : Submodule 𝕜 E := M.topologicalClosure
  have hMbar_closed : IsClosed (Mbar : Set E) := M.isClosed_topologicalClosure
  have hMbar_codim : Module.rank 𝕜 (E ⧸ Mbar) ≤ n :=
    (LinearMap.rank_le_of_surjective _
      (Submodule.factor_surjective M.le_topologicalClosure)).trans hM
  have : FiniteDimensional 𝕜 (E ⧸ Mbar) := finiteDimensional_of_rank_le_nat hMbar_codim
  have hfinrank : Module.finrank 𝕜 (E ⧸ Mbar) ≤ n := by
    rwa [← Module.finrank_eq_rank, Nat.cast_le] at hMbar_codim
  have hTMbar : ∀ z ∈ Mbar, ‖T z‖ ≤ ‖T ∘L M.subtypeL‖ * ‖z‖ := fun z hz ↦ by
    have hz_cl : z ∈ closure (M : Set E) := by rwa [← Submodule.topologicalClosure_coe]
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hz_cl
    exact (isClosed_le (continuous_norm.comp T.continuous)
      (continuous_const.mul continuous_norm)).mem_of_tendsto hu_lim
      (Filter.Eventually.of_forall fun k ↦ (T ∘L M.subtypeL).le_opNorm ⟨u k, hu_mem k⟩)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set B : ℝ := ‖T ∘L M.subtypeL‖
  have hB : 0 ≤ B := norm_nonneg _
  set ε : ℝ := δ / (B + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨P, hP_idem, hP_ker, hP_norm⟩ :=
    Mbar.exists_isIdempotentElem_ker_eq_norm_le_sqrt_finrank_add hMbar_closed hε
  have hP_le : ‖P‖ ≤ Real.sqrt n + ε :=
    hP_norm.trans (add_le_add_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hfinrank)) ε)
  have hP_rank : P.rank ≤ n := by
    have heq : Module.rank 𝕜 (E ⧸ LinearMap.ker (P : E →ₗ[𝕜] E)) = P.rank :=
      (P : E →ₗ[𝕜] E).quotKerEquivRange.rank_eq
    have hker_eq : LinearMap.ker (P : E →ₗ[𝕜] E) = Mbar := hP_ker
    exact heq ▸ hker_eq ▸ hMbar_codim
  have hTP_rank : (T ∘L P).rank ≤ n := by
    have hle := (LinearMap.lift_rank_comp_le_right (P : E →ₗ[𝕜] E) (T : E →ₗ[𝕜] F)).trans
      (Cardinal.lift_le.mpr hP_rank)
    rwa [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hle
  have hsub_mem : ∀ x : E, x - P x ∈ Mbar := fun x ↦ by
    rw [← hP_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
    exact (ContinuousLinearMap.ext_iff.mp hP_idem x).symm
  have hdiff_norm : ‖T - T ∘L P‖ ≤ B * (1 + Real.sqrt n + ε) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hxP : ‖x - P x‖ ≤ (1 + Real.sqrt n + ε) * ‖x‖ := calc
      ‖x - P x‖ ≤ ‖x‖ + ‖P x‖ := norm_sub_le x (P x)
      _ ≤ ‖x‖ + ‖P‖ * ‖x‖ := add_le_add_right (P.le_opNorm x) ‖x‖
      _ ≤ ‖x‖ + (Real.sqrt n + ε) * ‖x‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_right hP_le (norm_nonneg x)) ‖x‖
      _ = (1 + Real.sqrt n + ε) * ‖x‖ := by ring
    calc ‖(T - T ∘L P) x‖ = ‖T (x - P x)‖ := by rw [sub_apply, comp_apply, ← map_sub]
      _ ≤ B * ‖x - P x‖ := hTMbar (x - P x) (hsub_mem x)
      _ ≤ B * ((1 + Real.sqrt n + ε) * ‖x‖) := mul_le_mul_of_nonneg_left hxP hB
      _ = B * (1 + Real.sqrt n + ε) * ‖x‖ := (mul_assoc _ _ _).symm
  have hsv : (T.singularValue n : ℝ) ≤ B * (1 + Real.sqrt n + ε) :=
    (NNReal.coe_le_coe.mpr (T.singularValue_le_nnnorm_sub hTP_rank)).trans hdiff_norm
  have hεB : ε * B ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- **Pietsch's approximation-to-Gelfand inequality.** Over `ℝ` or `ℂ`, for every bounded linear
operator `T : E →L[𝕜] F` between normed spaces and every `n : ℕ`,
`a_n(T) ≤ (1 + √n) * c_n(T)`. -/
theorem singularValue_le_one_add_sqrt_mul_gelfandNumber
    (T : E →L[𝕜] F) (n : ℕ) :
    (T.singularValue n : ℝ) ≤ (1 + Real.sqrt n) * (T.gelfandNumber n : ℝ) := by
  have : Nonempty {M : Submodule 𝕜 E // IsClosed (M : Set E) ∧ Module.rank 𝕜 (E ⧸ M) ≤ n} :=
    ⟨⟨⊤, Submodule.top_coe (R := 𝕜) (M := E) ▸ isClosed_univ, by simp⟩⟩
  let C : ℝ≥0 := ⟨1 + Real.sqrt n, by positivity⟩
  suffices h : T.singularValue n ≤ C * T.gelfandNumber n by exact_mod_cast h
  rw [gelfandNumber_def, NNReal.mul_iInf]
  refine le_ciInf fun M ↦ ?_
  exact_mod_cast singularValue_le_one_add_sqrt_mul_norm_comp_subtypeL T M.2.2

/-- **Pietsch's `2√n` approximation-to-Gelfand inequality.** Over `ℝ` or `ℂ`, for every bounded
linear operator `T : E →L[𝕜] F` between normed spaces and every `n ≥ 1`,
`a_n(T) ≤ 2 * √n * c_n(T)`. -/
theorem singularValue_le_two_sqrt_mul_gelfandNumber
    (T : E →L[𝕜] F) {n : ℕ} (hn : 1 ≤ n) :
    (T.singularValue n : ℝ) ≤ 2 * Real.sqrt n * (T.gelfandNumber n : ℝ) :=
  (T.singularValue_le_one_add_sqrt_mul_gelfandNumber n).trans
    (mul_le_mul_of_nonneg_right (one_add_sqrt_le_two_sqrt hn) (T.gelfandNumber n).2)

private theorem singularValue_le_one_add_sqrt_mul_norm_mkQL_comp
    (T : E →L[𝕜] F) {n : ℕ} {V : Submodule 𝕜 F} (hV : Module.rank 𝕜 V ≤ n) :
    (T.singularValue n : ℝ) ≤ (1 + Real.sqrt n) * ‖V.mkQL ∘L T‖ := by
  have : FiniteDimensional 𝕜 V := finiteDimensional_of_rank_le_nat hV
  have hfinrank : Module.finrank 𝕜 V ≤ n := by
    rwa [← Module.finrank_eq_rank, Nat.cast_le] at hV
  obtain ⟨P, hP_id, hP_norm⟩ := V.exists_projection_norm_le_sqrt_finrank
  have hP_le : ‖P‖ ≤ Real.sqrt n :=
    hP_norm.trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr hfinrank))
  set R : E →L[𝕜] F := (V.subtypeL ∘L P) ∘L T
  have hR_rank : R.rank ≤ n :=
    (Submodule.rank_mono (by rintro _ ⟨x, rfl⟩; exact (P (T x)).2)).trans hV
  set S : F →L[𝕜] F := ContinuousLinearMap.id 𝕜 F - V.subtypeL ∘L P
  have hker : V ≤ S.ker := fun y hy ↦ by
    have hPy : P y = ⟨y, hy⟩ := hP_id ⟨y, hy⟩
    simp [S, hPy]
  let L : F ⧸ V →L[𝕜] F := V.liftQL S hker
  have hfac : T - R = L ∘L (V.mkQL ∘L T) := by
    ext x
    simp [R, S, L]
  have hS_norm : ‖S‖ ≤ 1 + Real.sqrt n :=
    (norm_sub_le _ _).trans <| add_le_add norm_id_le <|
      ((opNorm_comp_le V.subtypeL P).trans
        (mul_le_of_le_one_left (norm_nonneg P) V.norm_subtypeL_le)).trans hP_le
  have hL_norm : ‖L‖ ≤ 1 + Real.sqrt n := (V.norm_liftQL_le S hker).trans hS_norm
  refine (NNReal.coe_le_coe.mpr (T.singularValue_le_nnnorm_sub hR_rank)).trans ?_
  rw [coe_nnNorm, hfac]
  exact (opNorm_comp_le L (V.mkQL ∘L T)).trans
    (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _))

/-- **Pietsch's approximation-to-Kolmogorov inequality.** Over `ℝ` or `ℂ`, for every bounded linear
operator `T : E →L[𝕜] F` between normed spaces and every `n : ℕ`,
`a_n(T) ≤ (1 + √n) * d_n(T)`. -/
theorem singularValue_le_one_add_sqrt_mul_kolmogorovNumber
    (T : E →L[𝕜] F) (n : ℕ) :
    (T.singularValue n : ℝ) ≤ (1 + Real.sqrt n) * (T.kolmogorovNumber n : ℝ) := by
  have : Nonempty {V : Submodule 𝕜 F // Module.rank 𝕜 V ≤ n} := ⟨⟨⊥, by simp⟩⟩
  let C : ℝ≥0 := ⟨1 + Real.sqrt n, by positivity⟩
  suffices h : T.singularValue n ≤ C * T.kolmogorovNumber n by exact_mod_cast h
  rw [kolmogorovNumber_def, NNReal.mul_iInf]
  refine le_ciInf fun V ↦ ?_
  exact_mod_cast singularValue_le_one_add_sqrt_mul_norm_mkQL_comp T V.2

/-- **Pietsch's `2√n` approximation-to-Kolmogorov inequality.** Over `ℝ` or `ℂ`, for every bounded
linear operator `T : E →L[𝕜] F` between normed spaces and every `n ≥ 1`,
`a_n(T) ≤ 2 * √n * d_n(T)`. -/
theorem singularValue_le_two_sqrt_mul_kolmogorovNumber
    (T : E →L[𝕜] F) {n : ℕ} (hn : 1 ≤ n) :
    (T.singularValue n : ℝ) ≤ 2 * Real.sqrt n * (T.kolmogorovNumber n : ℝ) :=
  (T.singularValue_le_one_add_sqrt_mul_kolmogorovNumber n).trans
    (mul_le_mul_of_nonneg_right (one_add_sqrt_le_two_sqrt hn) (T.kolmogorovNumber n).2)

/-- Over `ℝ` or `ℂ`, for every bounded linear operator `T : E →L[𝕜] F` between normed spaces and
every `n : ℕ`, `a_n(T) ≤ (1 + √n) * min(c_n(T), d_n(T))`. -/
theorem singularValue_le_one_add_sqrt_mul_min_gelfandNumber_kolmogorovNumber
    (T : E →L[𝕜] F) (n : ℕ) :
    (T.singularValue n : ℝ) ≤
      (1 + Real.sqrt n) * min (T.gelfandNumber n : ℝ) (T.kolmogorovNumber n : ℝ) := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min (T.singularValue_le_one_add_sqrt_mul_gelfandNumber n)
    (T.singularValue_le_one_add_sqrt_mul_kolmogorovNumber n)

/-- Over `ℝ` or `ℂ`, for every bounded linear operator `T : E →L[𝕜] F` between normed spaces and
every `n ≥ 1`, `a_n(T) ≤ 2 * √n * min(c_n(T), d_n(T))`. -/
theorem singularValue_le_two_sqrt_mul_min_gelfandNumber_kolmogorovNumber
    (T : E →L[𝕜] F) {n : ℕ} (hn : 1 ≤ n) :
    (T.singularValue n : ℝ) ≤
      2 * Real.sqrt n * min (T.gelfandNumber n : ℝ) (T.kolmogorovNumber n : ℝ) := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min (T.singularValue_le_two_sqrt_mul_gelfandNumber hn)
    (T.singularValue_le_two_sqrt_mul_kolmogorovNumber hn)

end PietschBounds

section BanachSeparationWitnesses

/-- On the three-dimensional operator `banachSeparationOp : ℓ_∞³(ℝ) →L[ℝ] ℓ_2³(ℝ)`, the first
approximation number strictly exceeds the first Gelfand number (`√2 < √(8 / 3)`) while remaining
bounded above by Pietsch's universal `(1 + √1)` multiple. -/
theorem banachSeparationOp_gelfandNumber_one_lt_singularValue_and_le_pietsch :
    (banachSeparationOp.gelfandNumber 1 : ℝ) < (banachSeparationOp.singularValue 1 : ℝ) ∧
      (banachSeparationOp.singularValue 1 : ℝ) ≤
        (1 + Real.sqrt 1) * (banachSeparationOp.gelfandNumber 1 : ℝ) := by
  refine ⟨?_, by simpa using banachSeparationOp.singularValue_le_one_add_sqrt_mul_gelfandNumber 1⟩
  rw [gelfandNumber_banachSeparationOp_one, singularValue_banachSeparationOp_one]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- On the three-dimensional dual operator `banachSeparationDualOp : ℓ_2³(ℝ) →L[ℝ] ℓ_1³(ℝ)`, the
first approximation number strictly exceeds the first Kolmogorov number (`√2 < √(8 / 3)`) while
remaining bounded above by Pietsch's universal `(1 + √1)` multiple. -/
theorem banachSeparationDualOp_kolmogorovNumber_one_lt_singularValue_and_le_pietsch :
    (banachSeparationDualOp.kolmogorovNumber 1 : ℝ) <
        (banachSeparationDualOp.singularValue 1 : ℝ) ∧
      (banachSeparationDualOp.singularValue 1 : ℝ) ≤
        (1 + Real.sqrt 1) * (banachSeparationDualOp.kolmogorovNumber 1 : ℝ) := by
  refine ⟨?_,
    by simpa using banachSeparationDualOp.singularValue_le_one_add_sqrt_mul_kolmogorovNumber 1⟩
  rw [kolmogorovNumber_banachSeparationDualOp_one, singularValue_banachSeparationDualOp_one]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

end BanachSeparationWitnesses

end ContinuousLinearMap
