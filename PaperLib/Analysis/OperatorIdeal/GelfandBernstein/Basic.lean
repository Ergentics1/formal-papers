module

public import TauCeti.Analysis.Normed.Operator.SNumbers.Bernstein
public import TauCeti.Analysis.Normed.Operator.SNumbers.Gelfand
public import TauCeti.Analysis.Normed.Operator.SNumbers.Kolmogorov
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

/-!
# Gelfand Numbers, Bernstein Numbers, and Algebraic $s$-Number Calculus

Supplementary algebraic calculus for Gelfand numbers `ContinuousLinearMap.gelfandNumber` ($c_n(T)$)
and Bernstein numbers `ContinuousLinearMap.bernsteinNumber` ($b_n(T)$) over arbitrary nontrivially
normed fields (extending `TauCeti.Analysis.Normed.Operator.SNumbers.Gelfand` and
`TauCeti.Analysis.Normed.Operator.SNumbers.Bernstein`), together with the universal algebraic
hierarchy $b_n(T) \le c_n(T) \le a_n(T)$ and $d_n(T) \le a_n(T)$.

## Main declarations

* `ContinuousLinearMap.exists_nnnorm_comp_subtypeL_lt_of_gelfandNumber_lt`: near-optimal subspaces
  of codimension at most $n$ for $c_n(T)$.
* `ContinuousLinearMap.gelfandNumber_add_index_le`,
  `ContinuousLinearMap.gelfandNumber_comp_add_le_mul`,
  `ContinuousLinearMap.gelfandNumber_comp_le_left`,
  `ContinuousLinearMap.gelfandNumber_comp_le_right`, `ContinuousLinearMap.gelfandNumber_smul`,
  `ContinuousLinearMap.gelfandNumber_neg`,
  `ContinuousLinearMap.gelfandNumber_linearIsometry_comp`: mixed-index algebraic calculus,
  homogeneity, and codomain isometric extension invariance for $c_n(T)$.
* `ContinuousLinearMap.bernsteinNumber_eq_zero_of_rank_domain_le`,
  `ContinuousLinearMap.le_bernsteinNumber`, `ContinuousLinearMap.bernsteinNumber_smul`,
  `ContinuousLinearMap.bernsteinNumber_neg`: supplementary lower bounds and homogeneity for
  $b_n(T)$.
* `ContinuousLinearMap.bernsteinNumber_le_gelfandNumber`,
  `ContinuousLinearMap.gelfandNumber_le_singularValue`,
  `ContinuousLinearMap.kolmogorovNumber_le_singularValue`,
  `ContinuousLinearMap.max_gelfandNumber_kolmogorovNumber_le_singularValue`: algebraic inequalities
  $b_n(T) \le c_n(T) \le a_n(T)$ and $d_n(T) \le a_n(T)$ over any nontrivially normed field.
* `TauCeti.SNumbers.isSNumberSequence_gelfand`: Pietsch $s$-number sequence structure on
  `TauCeti.SNumbers.gelfand`.
-/

public section

open scoped NNReal

namespace ContinuousLinearMap
section Seminormed

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

private instance instNonemptyClosedSubmoduleRankLe (n : ℕ) :
    Nonempty {M : Submodule 𝕜 E // IsClosed (M : Set E) ∧ Module.rank 𝕜 (E ⧸ M) ≤ n} :=
  ⟨⟨⊤, Submodule.top_coe (R := 𝕜) (M := E) ▸ isClosed_univ, by simp⟩⟩

/-- If `cₙ(T) < c`, some subspace of codimension at most `n` gives restriction norm `< c`. -/
theorem exists_nnnorm_comp_subtypeL_lt_of_gelfandNumber_lt {T : E →L[𝕜] F} {n : ℕ} {c : ℝ≥0}
    (h : T.gelfandNumber n < c) :
    ∃ M : Submodule 𝕜 E, Module.rank 𝕜 (E ⧸ M) ≤ n ∧ ‖T ∘L M.subtypeL‖₊ < c :=
  let ⟨M, _, hM, hlt⟩ := T.exists_nnnorm_comp_subtypeL_lt h
  ⟨M, hM, hlt⟩

/-- Mixed-index subadditivity `c_{m+n}(S + T) ≤ c_m(S) + c_n(T)`. -/
theorem gelfandNumber_add_index_le (S T : E →L[𝕜] F) (m n : ℕ) :
    (S + T).gelfandNumber (m + n) ≤ S.gelfandNumber m + T.gelfandNumber n := by
  rw [gelfandNumber_def S, gelfandNumber_def T]; refine NNReal.le_iInf_add_iInf fun M₁ M₂ ↦ ?_
  let f : E →ₗ[𝕜] (E ⧸ M₁.1) × (E ⧸ M₂.1) := M₁.1.mkQ.prod M₂.1.mkQ
  have hrank : Module.rank 𝕜 (E ⧸ (M₁.1 ⊓ M₂.1)) ≤ ↑(m + n) := by
    rw [← (by ext x; simp [f] : LinearMap.ker f = M₁.1 ⊓ M₂.1), f.quotKerEquivRange.rank_eq]
    refine (Submodule.rank_le _).trans ?_
    rw [rank_prod, Cardinal.lift_id, Cardinal.lift_id, Nat.cast_add]
    exact add_le_add M₁.2.2 M₂.2.2
  refine ((S + T).gelfandNumber_le hrank).trans ?_; rw [add_comp]
  exact (nnNorm_add_le _ _).trans (add_le_add
    (opNNNorm_le_bound _ _ fun x ↦ (S ∘L M₁.1.subtypeL).le_opNorm ⟨x.1, x.2.1⟩)
    (opNNNorm_le_bound _ _ fun x ↦ (T ∘L M₂.1.subtypeL).le_opNorm ⟨x.1, x.2.2⟩))

/-- Mixed-index submultiplicativity `c_{m+n}(B ∘L T) ≤ c_m(B) * c_n(T)`. -/
theorem gelfandNumber_comp_add_le_mul (B : F →L[𝕜] G) (T : E →L[𝕜] F) (m n : ℕ) :
    (B ∘L T).gelfandNumber (m + n) ≤ B.gelfandNumber m * T.gelfandNumber n := by
  rw [gelfandNumber_def B, gelfandNumber_def T, NNReal.iInf_mul]
  refine le_ciInf fun N ↦ ?_; rw [NNReal.mul_iInf]; refine le_ciInf fun M ↦ ?_
  set K : Submodule 𝕜 M.1 := N.1.comap ((T : E →ₗ[𝕜] F).comp M.1.subtype)
  set L : Submodule 𝕜 E := K.map M.1.subtype; have hLM : L ≤ M.1 := Submodule.map_subtype_le M.1 K
  have hK_codim : Module.rank 𝕜 (M.1 ⧸ K) ≤ m := by
    let φ : M.1 →ₗ[𝕜] F ⧸ N.1 := N.1.mkQ.comp ((T : E →ₗ[𝕜] F).comp M.1.subtype)
    have hle := φ.quotKerEquivRange.lift_rank_eq.le.trans
      (Cardinal.lift_le.mpr ((Submodule.rank_le _).trans N.2.2))
    rwa [show LinearMap.ker φ = K by ext x; simp [φ, K],
      Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hle
  have hL_codim : Module.rank 𝕜 (E ⧸ L) ≤ ↑(m + n) := by
    let ψ : E ⧸ L →ₗ[𝕜] E ⧸ M.1 := Submodule.factor hLM
    let ι : (M.1 ⧸ K) →ₗ[𝕜] (E ⧸ L) := K.liftQ (L.mkQ.comp M.1.subtype) fun x hx ↦ by
      simpa [L, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero] using hx
    have hkerψ : LinearMap.ker ψ ≤ LinearMap.range ι := fun q hq ↦ by
      obtain ⟨x, rfl⟩ := L.mkQ_surjective q
      exact ⟨Submodule.Quotient.mk ⟨x, by simpa [ψ, Submodule.Quotient.mk_eq_zero] using hq⟩, rfl⟩
    have h1 := Submodule.rank_quotient_add_rank (LinearMap.ker ψ)
    rw [(ψ.quotKerEquivOfSurjective (Submodule.factor_surjective hLM)).rank_eq] at h1
    have hker_le : Module.rank 𝕜 (LinearMap.ker ψ) ≤ m := (Submodule.rank_mono hkerψ).trans <| by
      simpa only [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] using
        (lift_rank_range_le ι).trans (Cardinal.lift_le.mpr hK_codim)
    rw [← h1, Nat.cast_add, add_comm]; exact add_le_add hker_le M.2.2
  refine ((B ∘L T).gelfandNumber_le hL_codim).trans ?_
  let T' : L →L[𝕜] N.1 := (T ∘L L.subtypeL).codRestrict N.1
    (by rintro ⟨_, ⟨⟨_, _⟩, hxK, rfl⟩⟩; exact hxK)
  rw [show (B ∘L T) ∘L L.subtypeL = (B ∘L N.1.subtypeL) ∘L T' by ext; rfl]
  exact (opNNNorm_comp_le _ _).trans (mul_le_mul_right
    (opNNNorm_le_bound _ _ fun x ↦ (T ∘L M.1.subtypeL).le_opNorm ⟨x.1, hLM x.2⟩) _)

/-- Postcomposition bound `c_n(B ∘L T) ≤ ‖B‖₊ * c_n(T)`. -/
theorem gelfandNumber_comp_le_left (B : F →L[𝕜] G) (T : E →L[𝕜] F) (n : ℕ) :
    (B ∘L T).gelfandNumber n ≤ ‖B‖₊ * T.gelfandNumber n := by
  simpa using B.gelfandNumber_comp_add_le_mul T 0 n

/-- Precomposition bound `c_n(T ∘L A) ≤ c_n(T) * ‖A‖₊`. -/
theorem gelfandNumber_comp_le_right (T : F →L[𝕜] G) (A : E →L[𝕜] F) (n : ℕ) :
    (T ∘L A).gelfandNumber n ≤ T.gelfandNumber n * ‖A‖₊ := by
  simpa using T.gelfandNumber_comp_add_le_mul A n 0

/-- Scalar homogeneity `c_n(c • T) = ‖c‖₊ * c_n(T)`. -/
@[simp, grind =] theorem gelfandNumber_smul (c : 𝕜) (T : E →L[𝕜] F) (n : ℕ) :
    (c • T).gelfandNumber n = ‖c‖₊ * T.gelfandNumber n := by
  have hle (a : 𝕜) (S : E →L[𝕜] F) : (a • S).gelfandNumber n ≤ ‖a‖₊ * S.gelfandNumber n := by
    rw [gelfandNumber_def S, NNReal.mul_iInf]
    refine le_ciInf fun M ↦ ((a • S).gelfandNumber_le M.2.2).trans ?_
    rw [smul_comp]; exact nnNorm_smul_le a (S ∘L M.1.subtypeL)
  refine (hle c T).antisymm ?_; rcases eq_or_ne c 0 with rfl | hc; · simp
  calc ‖c‖₊ * T.gelfandNumber n = ‖c‖₊ * (c⁻¹ • c • T).gelfandNumber n := by rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖₊ * (‖c⁻¹‖₊ * (c • T).gelfandNumber n) := by gcongr; exact hle _ _
    _ = (c • T).gelfandNumber n := by
        rw [← mul_assoc, nnNorm_inv, mul_inv_cancel₀ (nnNorm_ne_zero_iff.mpr hc), one_mul]

/-- Negation invariance `c_n(-T) = c_n(T)`. -/
@[simp, grind =] theorem gelfandNumber_neg (T : E →L[𝕜] F) (n : ℕ) :
    (-T).gelfandNumber n = T.gelfandNumber n := by simpa using gelfandNumber_smul (-1 : 𝕜) T n

/-- Codomain isometric extension invariance `c_n(J ∘L T) = c_n(T)`. -/
theorem gelfandNumber_linearIsometry_comp (J : F →ₗᵢ[𝕜] G) (T : E →L[𝕜] F) (n : ℕ) :
    (J.toContinuousLinearMap ∘L T).gelfandNumber n = T.gelfandNumber n := by
  simp only [gelfandNumber_def]; congr 1; funext M; apply NNReal.coe_injective
  simp only [coe_nnNorm, comp_assoc]; exact J.norm_toContinuousLinearMap_comp

/-- Universal dominance `c_n(T) ≤ a_n(T)` over any nontrivially normed field. -/
theorem gelfandNumber_le_singularValue (T : E →L[𝕜] F) (n : ℕ) :
    T.gelfandNumber n ≤ T.singularValue n :=
  le_singularValue_iff.mpr fun R hR ↦ by
    simpa [sub_add_cancel, gelfandNumber_eq_zero_of_rank_le hR] using
      (T - R).gelfandNumber_add_index_le R 0 n

/-- Universal dominance `d_n(T) ≤ a_n(T)` over any nontrivially normed field. -/
theorem kolmogorovNumber_le_singularValue (T : E →L[𝕜] F) (n : ℕ) :
    T.kolmogorovNumber n ≤ T.singularValue n :=
  le_singularValue_iff.mpr fun R hR ↦ by
    simpa [kolmogorovNumber_eq_zero_of_rank_le hR] using R.kolmogorovNumber_add_le (T - R) n

/-- Over any nontrivially normed field, `max (c_n(T)) (d_n(T)) ≤ a_n(T)`. -/
theorem max_gelfandNumber_kolmogorovNumber_le_singularValue (T : E →L[𝕜] F) (n : ℕ) :
    max (T.gelfandNumber n) (T.kolmogorovNumber n) ≤ T.singularValue n :=
  max_le (T.gelfandNumber_le_singularValue n) (T.kolmogorovNumber_le_singularValue n)

end Seminormed

section NormedDomain

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If `Module.rank 𝕜 E ≤ n`, then `bₙ(T) = 0`. -/
theorem bernsteinNumber_eq_zero_of_rank_domain_le (T : E →L[𝕜] F) {n : ℕ}
    (hE : Module.rank 𝕜 E ≤ n) : T.bernsteinNumber n = 0 :=
  bernsteinNumber_eq_zero_of_rank_le <|
    Cardinal.lift_le_nat_iff.mp <| (lift_rank_range_le (T : E →ₗ[𝕜] F)).trans <|
      Cardinal.lift_le_nat_iff.mpr hE

/-- Any `r`-coercive subspace of dimension `> n` bounds `bₙ(T)` from below. -/
theorem le_bernsteinNumber (T : E →L[𝕜] F) {n : ℕ} {V : Submodule 𝕜 E}
    (hV : (n : Cardinal) < Module.rank 𝕜 V) {r : ℝ≥0}
    (hr : ∀ x ∈ V, (r : ℝ) * ‖x‖ ≤ ‖T x‖) : r ≤ T.bernsteinNumber n := by
  obtain ⟨M, hMV, hM⟩ := Submodule.exists_le_rank_eq (M := V) (k := n + 1)
    (by rw [Nat.cast_add_one]; exact Cardinal.natCast_add_one_le_iff.mpr hV)
  exact T.le_bernsteinNumber_of_rank_eq (by exact_mod_cast hM) fun x hx ↦
    by exact_mod_cast hr x (hMV hx)

/-- Scalar homogeneity `b_n(c • T) = ‖c‖₊ * b_n(T)`. -/
@[simp, grind =] theorem bernsteinNumber_smul (c : 𝕜) (T : E →L[𝕜] F) (n : ℕ) :
    (c • T).bernsteinNumber n = ‖c‖₊ * T.bernsteinNumber n := by
  have hle (a : 𝕜) (S : E →L[𝕜] F) : (a • S).bernsteinNumber n ≤ ‖a‖₊ * S.bernsteinNumber n := by
    rcases eq_or_ne a 0 with rfl | ha; · simp
    refine bernsteinNumber_le_iff.mpr fun M hM d hd ↦
      (div_le_iff₀' (pos_iff_ne_zero.mpr (nnNorm_ne_zero_iff.mpr ha))).mp
        (S.le_bernsteinNumber_of_rank_eq hM fun x hxM ↦ ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀' (pos_iff_ne_zero.mpr (nnNorm_ne_zero_iff.mpr ha))]
    simpa [smul_apply, nnNorm_smul] using hd x hxM
  refine (hle c T).antisymm ?_; rcases eq_or_ne c 0 with rfl | hc; · simp
  calc ‖c‖₊ * T.bernsteinNumber n = ‖c‖₊ * (c⁻¹ • c • T).bernsteinNumber n := by
        rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖₊ * (‖c⁻¹‖₊ * (c • T).bernsteinNumber n) := by gcongr; exact hle _ _
    _ = (c • T).bernsteinNumber n := by
        rw [← mul_assoc, nnNorm_inv, mul_inv_cancel₀ (nnNorm_ne_zero_iff.mpr hc), one_mul]

/-- Negation invariance `b_n(-T) = b_n(T)`. -/
@[simp, grind =] theorem bernsteinNumber_neg (T : E →L[𝕜] F) (n : ℕ) :
    (-T).bernsteinNumber n = T.bernsteinNumber n := by simpa using bernsteinNumber_smul (-1 : 𝕜) T n

/-- Universal algebraic dominance `b_n(T) ≤ c_n(T)` over any nontrivially normed field. -/
theorem bernsteinNumber_le_gelfandNumber (T : E →L[𝕜] F) (n : ℕ) :
    T.bernsteinNumber n ≤ T.gelfandNumber n := by
  refine bernsteinNumber_le_iff.mpr fun V hV r hr ↦ le_gelfandNumber_iff.mpr fun M _ hM ↦ ?_
  have hV' : (n : Cardinal) < Module.rank 𝕜 V := hV ▸ by exact_mod_cast Nat.lt_succ_self n
  have hnot_disj : ¬ Disjoint V M := fun hdisj ↦ by
    have hinj : Function.Injective (M.mkQ.domRestrict V) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨x, hxV⟩ hxM
      exact Subtype.ext
        (Submodule.disjoint_def.mp hdisj x hxV ((Submodule.Quotient.mk_eq_zero M).mp hxM))
    have hle := (LinearEquiv.ofInjective _ hinj).rank_eq.le.trans ((Submodule.rank_le _).trans hM)
    exact hV'.not_ge hle
  rw [Submodule.disjoint_def] at hnot_disj; push Not at hnot_disj
  obtain ⟨x, hxV, hxM, hx0⟩ := hnot_disj
  exact le_of_mul_le_mul_right
    ((hr x hxV).trans ((T ∘L M.subtypeL).le_opNNNorm ⟨x, hxM⟩)) (nnNorm_pos.mpr hx0)

end NormedDomain
end ContinuousLinearMap

universe u
namespace TauCeti.SNumbers
variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]

/-- Gelfand numbers satisfy Pietsch's five `s`-number axioms over every nontrivially normed
field. -/
theorem isSNumberSequence_gelfand : IsSNumberSequence (gelfand (𝕜 := 𝕜)) :=
  isStrictSNumberSequence_gelfand.toIsSNumberSequence

end TauCeti.SNumbers
