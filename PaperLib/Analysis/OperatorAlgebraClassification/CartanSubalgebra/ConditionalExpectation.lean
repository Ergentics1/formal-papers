module

public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann
public import PaperLib.Analysis.VonNeumannAlgebra.FactorType

/-!
# Faithful Normal Conditional Expectations on Concrete Von Neumann Algebras

Foundations (under standard Lean axioms) for faithful and normal $C^*$-conditional expectations
between concrete von Neumann algebras, supporting the Feldman–Moore definition of Cartan
subalgebras in `PaperLib.Analysis.OperatorAlgebraClassification.CartanSubalgebra`:

* `VonNeumannAlgebra.IsFaithfulConditionalExpectation`: faithfulness
  ($E(x^* x) = 0 \implies x = 0$), with characterization on positive elements
  `VonNeumannAlgebra.isFaithfulConditionalExpectation_iff_nonneg`.
* `VonNeumannAlgebra.IsNormalConditionalExpectation`: order-normality (preservation of least upper
  bounds of nonempty upward-directed sets of positive elements).
* `VonNeumannAlgebra.HasFaithfulNormalConditionalExpectation`: existence of a faithful normal
  conditional expectation $E : M \to A$ for $A \le M$.
* `VonNeumannAlgebra.isNormalConditionalExpectation_of_finiteDimensional`: automatic normality of
  every $C^*$-conditional expectation out of a finite-dimensional concrete von Neumann algebra.
* `VonNeumannAlgebra.not_isFaithfulConditionalExpectation_top_of_isDiffuse`: no diffuse concrete
  von Neumann algebra $A \le \mathcal{B}(H)$ admits a faithful $C^*$-conditional expectation
  $\mathcal{B}(H) \to A$ (ruling out regular diffuse MASAs such as
  $L^\infty(\mathbb{R}) \subset \mathcal{B}(L^2(\mathbb{R}))$ from being Cartan subalgebras).
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open TauCeti

namespace VonNeumannAlgebra

section ConditionalExpectations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A $C^*$-conditional expectation `E : M → A` is **faithful** if `E (star x * x) = 0 → x = 0`. -/
def IsFaithfulConditionalExpectation {M A : VonNeumannAlgebra H} {hAM : A ≤ M}
    (E : CStarConditionalExpectation (inclusion hAM)) : Prop :=
  ∀ x : M, E (star x * x) = 0 → x = 0

/-- Definitional equality for `VonNeumannAlgebra.IsFaithfulConditionalExpectation`. -/
theorem isFaithfulConditionalExpectation_def {M A : VonNeumannAlgebra H} {hAM : A ≤ M}
    (E : CStarConditionalExpectation (inclusion hAM)) :
    IsFaithfulConditionalExpectation E = (∀ x : M, E (star x * x) = 0 → x = 0) := rfl

/-- Characterization of faithfulness for a $C^*$-conditional expectation. -/
@[grind =] theorem isFaithfulConditionalExpectation_iff {M A : VonNeumannAlgebra H} {hAM : A ≤ M}
    {E : CStarConditionalExpectation (inclusion hAM)} :
    IsFaithfulConditionalExpectation E ↔ ∀ x : M, E (star x * x) = 0 → x = 0 := Iff.rfl

/-- Faithfulness of a $C^*$-conditional expectation is equivalent to vanishing on no nonzero
positive element. -/
theorem isFaithfulConditionalExpectation_iff_nonneg {M A : VonNeumannAlgebra H} {hAM : A ≤ M}
    {E : CStarConditionalExpectation (inclusion hAM)} :
    IsFaithfulConditionalExpectation E ↔ ∀ x : M, 0 ≤ x → E x = 0 → x = 0 := by
  refine ⟨fun hE x hx hEx ↦ ?_, fun hE x hx ↦ ?_⟩
  · have hsq : star (CFC.sqrt x) * CFC.sqrt x = x := by
      rw [(CFC.sqrt_nonneg x).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self x hx]
    rw [← hsq, hE (CFC.sqrt x) (by rwa [hsq]), mul_zero]
  · have h0 := hE (star x * x) (star_mul_self_nonneg x) hx
    have hn : ‖x‖ ^ 2 = 0 := by rw [sq, ← CStarRing.norm_star_mul_self, h0, norm_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

/-- A $C^*$-conditional expectation `E : M → A` is **normal** if it preserves least upper bounds
of nonempty upward-directed sets of positive elements. -/
def IsNormalConditionalExpectation {M A : VonNeumannAlgebra H} {hAM : A ≤ M}
    (E : CStarConditionalExpectation (inclusion hAM)) : Prop :=
  ∀ (S : Set M) (x : M), S.Nonempty → (∀ s ∈ S, 0 ≤ s) → DirectedOn (· ≤ ·) S →
    IsLUB S x → IsLUB (E '' S) (E x)

/-- Definitional equality for `VonNeumannAlgebra.IsNormalConditionalExpectation`. -/
theorem isNormalConditionalExpectation_def {M A : VonNeumannAlgebra H} {hAM : A ≤ M}
    (E : CStarConditionalExpectation (inclusion hAM)) :
    IsNormalConditionalExpectation E = (∀ (S : Set M) (x : M), S.Nonempty → (∀ s ∈ S, 0 ≤ s) →
      DirectedOn (· ≤ ·) S → IsLUB S x → IsLUB (E '' S) (E x)) := rfl

/-- Characterization of normality for a $C^*$-conditional expectation. -/
@[grind =] theorem isNormalConditionalExpectation_iff {M A : VonNeumannAlgebra H} {hAM : A ≤ M}
    {E : CStarConditionalExpectation (inclusion hAM)} :
    IsNormalConditionalExpectation E ↔ ∀ (S : Set M) (x : M), S.Nonempty → (∀ s ∈ S, 0 ≤ s) →
      DirectedOn (· ≤ ·) S → IsLUB S x → IsLUB (E '' S) (E x) := Iff.rfl

/-- A von Neumann subalgebra `A` of `M` admits a **faithful normal conditional expectation** if
`A ≤ M` and there exists a faithful normal $C^*$-conditional expectation `E : M → A`. -/
def HasFaithfulNormalConditionalExpectation (M A : VonNeumannAlgebra H) : Prop :=
  ∃ (hAM : A ≤ M) (E : CStarConditionalExpectation (inclusion hAM)),
    IsFaithfulConditionalExpectation E ∧ IsNormalConditionalExpectation E

/-- Definitional equality for `VonNeumannAlgebra.HasFaithfulNormalConditionalExpectation`. -/
theorem hasFaithfulNormalConditionalExpectation_def (M A : VonNeumannAlgebra H) :
    HasFaithfulNormalConditionalExpectation M A =
      (∃ (hAM : A ≤ M) (E : CStarConditionalExpectation (inclusion hAM)),
        IsFaithfulConditionalExpectation E ∧ IsNormalConditionalExpectation E) := rfl

/-- Characterization of the existence of a faithful normal conditional expectation from `M` onto
`A`. -/
@[grind =] theorem hasFaithfulNormalConditionalExpectation_iff {M A : VonNeumannAlgebra H} :
    HasFaithfulNormalConditionalExpectation M A ↔
      ∃ (hAM : A ≤ M) (E : CStarConditionalExpectation (inclusion hAM)),
        IsFaithfulConditionalExpectation E ∧ IsNormalConditionalExpectation E := Iff.rfl

private lemma isClosed_nonneg_vonNeumann (M : VonNeumannAlgebra H) :
    IsClosed {a : M | (0 : M) ≤ a} := by
  have heq : {a : M | (0 : M) ≤ a} =
      {a : M | star a = a} ∩ ⋂ v : H, {a : M | (0 : ℝ) ≤ (⟪a.1 v, v⟫_ℂ).re} := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero, ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_iff]
    refine ⟨fun ⟨hsym, hpos⟩ ↦ ⟨Subtype.ext
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsym).star_eq,
        fun v ↦ (Complex.nonneg_iff.mp (hpos v)).1⟩, fun ⟨hsa, hre⟩ ↦ ?_⟩
    have hsym' := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (congrArg Subtype.val hsa)
    refine ⟨hsym', fun v ↦ Complex.nonneg_iff.mpr ⟨hre v, ?_⟩⟩
    have hc := congrArg Complex.im (inner_conj_symm v (a.1 v))
    have hvv : ⟪a.1 v, v⟫_ℂ = ⟪v, a.1 v⟫_ℂ := hsym' v v
    rw [← hvv, Complex.conj_im] at hc; linarith
  rw [heq]
  exact (isClosed_eq continuous_star continuous_id).inter (isClosed_iInter fun v ↦
    isClosed_le continuous_const (Complex.continuous_re.comp
      (((ContinuousLinearMap.apply ℂ _ v).continuous.comp continuous_subtype_val).inner
        continuous_const)))

/-- Every $C^*$-conditional expectation out of a finite-dimensional concrete von Neumann algebra
is normal. -/
theorem isNormalConditionalExpectation_of_finiteDimensional {M A : VonNeumannAlgebra H}
    [FiniteDimensional ℂ M] {hAM : A ≤ M} (E : CStarConditionalExpectation (inclusion hAM)) :
    IsNormalConditionalExpectation E := by
  intro S x hne hpos hdir hlub
  refine ⟨fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ E.toPositiveLinearMap.monotone (hlub.1 hs), fun b hb ↦ ?_⟩
  have hge0 := isClosed_nonneg_vonNeumann M
  have hle_cl (y : M) : IsClosed {a : M | a ≤ y} := by
    simpa [Set.preimage, sub_nonneg] using hge0.preimage (continuous_const.sub continuous_id)
  have hge_cl (y : M) : IsClosed {a : M | y ≤ a} := by
    simpa [Set.preimage, sub_nonneg] using hge0.preimage (continuous_id.sub continuous_const)
  have : ProperSpace M := FiniteDimensional.proper ℂ M
  have hcompact : IsCompact {a : M | 0 ≤ a ∧ a ≤ x} :=
    (isCompact_closedBall (0 : M) ‖x‖).of_isClosed_subset (hge0.inter (hle_cl x))
      fun a ⟨ha0, hax⟩ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (CStarAlgebra.norm_le_iff_le_algebraMap a (norm_nonneg x) ha0).mpr
          (hax.trans (((hpos _ hne.some_mem).trans (hlub.1 hne.some_mem)).isSelfAdjoint
            |>.le_algebraMap_norm_self))
  let tails : S → Set M := fun s ↦ closure (S ∩ {a : M | s.1 ≤ a})
  have hbound : ∀ G : Finset S, ∃ t ∈ S, ∀ s ∈ G, s.1 ≤ t := fun G ↦ by
    classical
    induction G using Finset.induction_on with
    | empty => exact ⟨hne.some, hne.some_mem, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | @insert a G _ ih =>
      obtain ⟨t, htS, hGt⟩ := ih; obtain ⟨u, huS, hau, htu⟩ := hdir a.1 a.2 t htS
      exact ⟨u, huS, fun s hs ↦ (Finset.mem_insert.mp hs).elim (fun h ↦ h ▸ hau)
        fun hsG ↦ (hGt s hsG).trans htu⟩
  have hnonempty : ({a : M | 0 ≤ a ∧ a ≤ x} ∩ ⋂ s : S, tails s).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
    obtain ⟨F, hF⟩ := (isCompact_iff_finite_subfamily_closed.mp hcompact)
      tails (fun _ ↦ isClosed_closure) hempty
    obtain ⟨t, htS, hFt⟩ := hbound F
    exact Set.disjoint_iff_inter_eq_empty.mp hF |>.subset
      ⟨⟨hpos t htS, hlub.1 htS⟩, Set.mem_iInter₂.mpr fun s hs ↦ subset_closure ⟨htS, hFt s hs⟩⟩
  obtain ⟨y, hy_mem, hy_all⟩ := hnonempty
  have hyx : y = x := le_antisymm hy_mem.2 (hlub.2 fun s hs ↦
    ((hge_cl s).closure_subset_iff.mpr Set.inter_subset_right) (Set.mem_iInter.mp hy_all ⟨s, hs⟩))
  have hx_cl : x ∈ closure S := hyx ▸
    closure_mono Set.inter_subset_left (Set.mem_iInter.mp hy_all ⟨hne.some, hne.some_mem⟩)
  have hEb_cl : IsClosed {m : M | E m ≤ b} := by
    simpa [Set.preimage, sub_nonneg] using
      (isClosed_nonneg_vonNeumann A).preimage (continuous_const.sub E.lipschitz.continuous)
  exact (hEb_cl.closure_subset_iff.mpr fun s hs ↦ hb ⟨s, hs, rfl⟩) hx_cl

private lemma exists_ortho_proj_split_sum {M : Type*} [Ring M] [StarRing M]
    (hdiff : StarProjection.IsDiffuse M) {r : M} (hr : IsStarProjection r) (hr0 : r ≠ 0) :
    ∃ e r' : M, IsStarProjection e ∧ e ≠ 0 ∧ StarProjection.ProjLe e r ∧
      IsStarProjection r' ∧ r' ≠ 0 ∧ StarProjection.ProjLe r' r ∧ e * r' = 0 ∧ e + r' = r := by
  have hnot := hdiff r; rw [StarProjection.isMinimalProjection_iff] at hnot; push Not at hnot
  obtain ⟨q, hq, hqr, hq0, hqne⟩ := hnot hr0 hr
  refine ⟨q, r - q, hq, hq0, hqr, hqr.isStarProjection_sub hq hr, sub_ne_zero.mpr hqne.symm, ?_,
    hqr.mul_sub hq, add_sub_cancel q r⟩
  rw [StarProjection.projLe_iff, sub_mul, hr.isIdempotentElem.eq, hqr.mul_eq]

/-- **Obstruction to faithful conditional expectations onto diffuse subalgebras of
$\mathcal{B}(H)$:** on any nontrivial complex Hilbert space `H`, if `A` is a diffuse concrete
von Neumann algebra, then no $C^*$-conditional expectation from $\mathcal{B}(H) = \top$ onto `A`
can be faithful (every such expectation vanishes on all rank-one projections). -/
theorem not_isFaithfulConditionalExpectation_top_of_isDiffuse [Nontrivial H]
    {A : VonNeumannAlgebra H} (hAdiff : StarProjection.IsDiffuse A)
    (E : CStarConditionalExpectation (inclusion (le_top : A ≤ ⊤))) :
    ¬ IsFaithfulConditionalExpectation E := by
  intro hfaith
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : H)
  let ξ : H := (‖ξ₀‖⁻¹ : ℂ) • ξ₀
  have hξ : ‖ξ‖ = 1 := by simp [ξ, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ₀)]
  let pOp : H →L[ℂ] H := InnerProductSpace.rankOne ℂ ξ ξ
  let p : (⊤ : VonNeumannAlgebra H) := ⟨pOp, mem_top⟩
  have hp_star : star p = p := Subtype.ext <| by
    change star pOp = pOp; simp [pOp, ContinuousLinearMap.star_eq_adjoint]
  have hp_sq : p * p = p := Subtype.ext <| ContinuousLinearMap.ext fun v ↦ by
    change InnerProductSpace.rankOne ℂ ξ ξ (InnerProductSpace.rankOne ℂ ξ ξ v) =
      InnerProductSpace.rankOne ℂ ξ ξ v
    simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hξ]
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have hξ1 : pOp ξ = ξ := by
      simp [pOp, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hξ]
    have hξ0 : ξ = 0 := by
      simpa [p, hξ1] using congrArg (fun T : (⊤ : VonNeumannAlgebra H) ↦ T.1 ξ) h0
    exact zero_ne_one (by rw [← hξ, hξ0, norm_zero] : (0 : ℝ) = 1)
  let x : A := E p
  have hx0 : 0 ≤ x := map_nonneg E (by
    rw [show p = star p * p by rw [hp_star, hp_sq]]; exact star_mul_self_nonneg p)
  have hx_sa : IsSelfAdjoint x := hx0.isSelfAdjoint
  have hx_ne : x ≠ 0 := fun h ↦ hp_ne (hfaith p (by rw [hp_star, hp_sq]; exact h))
  let c : ℝ := ‖x‖ / 2
  have hc_pos : 0 < c := half_pos (norm_pos_iff.mpr hx_ne)
  let f : ℝ → ℝ := fun t ↦ max (t - c) 0
  have hf_cont : Continuous f := (continuous_id.sub continuous_const).max continuous_const
  let y : A := cfc f x
  have hy0 : (0 : A) ≤ y := cfc_nonneg fun t _ ↦ le_max_right (t - c) 0
  have hy_sa : star y.1 = y.1 := congrArg Subtype.val hy0.isSelfAdjoint.star_eq
  have hy_ne : y ≠ 0 := fun hy_zero ↦ by
    have hle : x - algebraMap ℝ A c ≤ y := by
      have hsub : cfc (fun t : ℝ ↦ t - c) x = x - algebraMap ℝ A c := by
        rw [cfc_sub (f := fun t ↦ t) (g := fun _ ↦ c) (a := x) continuousOn_id continuousOn_const,
          cfc_id' ℝ x hx_sa, cfc_const c x hx_sa]
      rw [← hsub]
      exact cfc_mono (f := fun t : ℝ ↦ t - c) (g := f) (a := x)
        (fun t _ ↦ le_max_left (t - c) 0)
        (hf := (continuous_id.sub continuous_const).continuousOn) (hg := hf_cont.continuousOn)
    rw [hy_zero, sub_nonpos] at hle
    have hnx : ‖x‖ ≤ ‖x‖ / 2 := (CStarAlgebra.norm_le_iff_le_algebraMap x hc_pos.le hx0).mpr hle
    linarith [norm_pos_iff.mpr hx_ne]
  have hyxy : 0 ≤ y * x * y - algebraMap ℝ A c * (y * y) := by
    have h1 : cfc (fun t : ℝ ↦ f t * t * f t) x = y * x * y := by
      rw [cfc_mul (f := fun t ↦ f t * t) (g := f) (a := x)
            (hf_cont.mul continuous_id).continuousOn hf_cont.continuousOn,
          cfc_mul (f := f) (g := fun t ↦ t) (a := x) hf_cont.continuousOn continuousOn_id,
          cfc_id' ℝ x hx_sa]
    have h2 : cfc (fun t : ℝ ↦ c * (f t * f t)) x = algebraMap ℝ A c * (y * y) := by
      rw [cfc_mul (f := fun _ ↦ c) (g := fun t ↦ f t * f t) (a := x)
            continuousOn_const (hf_cont.mul hf_cont).continuousOn,
          cfc_const c x hx_sa,
          cfc_mul (f := f) (g := f) (a := x) hf_cont.continuousOn hf_cont.continuousOn]
    have h3 : y * x * y - algebraMap ℝ A c * (y * y) =
        cfc (fun t : ℝ ↦ f t * t * f t - c * (f t * f t)) x := by
      rw [cfc_sub (f := fun t ↦ f t * t * f t) (g := fun t ↦ c * (f t * f t)) (a := x)
            ((hf_cont.mul continuous_id).mul hf_cont).continuousOn
            (continuous_const.mul (hf_cont.mul hf_cont)).continuousOn, h1, h2]
    rw [h3]
    refine cfc_nonneg fun t _ ↦ ?_
    rw [show f t * t * f t - c * (f t * f t) = (t - c) * (f t) ^ 2 by ring]
    rcases le_total (t - c) 0 with hle | hge
    · simp [f, max_eq_right hle]
    · positivity
  have hadj {T : H →L[ℂ] H} (hT : star T = T) (u w : H) : ⟪u, T w⟫_ℂ = ⟪T u, w⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hT]
  let U : Submodule ℂ H := (LinearMap.range y.1.toLinearMap).topologicalClosure
  have : U.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace U
  have hU_inv (a : H →L[ℂ] H) (ha : a ∈ A.commutant) : ∀ w ∈ U, a w ∈ U := fun w hw ↦
    closure_minimal (fun _ hmem ↦ by
      obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hmem
      change a (y.1 u) ∈ U
      rw [show a (y.1 u) = y.1 (a u) from
        congrArg (fun T : H →L[ℂ] H ↦ T u) (mem_commutant_iff.mp ha y.1 y.2).symm]
      exact Submodule.le_topologicalClosure _ (LinearMap.mem_range.mpr ⟨a u, rfl⟩))
      ((Submodule.isClosed_topologicalClosure _).preimage a.continuous) hw
  have hr_mem : U.starProjection ∈ A := by
    rw [← commutant_commutant A, mem_commutant_iff]; intro a ha; ext1 v
    have hco : a (v - U.starProjection v) ∈ Uᗮ := (Submodule.mem_orthogonal U _).mpr fun u hu ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
      exact (Submodule.mem_orthogonal U _).mp (Submodule.sub_starProjection_mem_orthogonal v) _
        (hU_inv (star a) (star_mem ha) u hu)
    have hzero : U.starProjection (a (v - U.starProjection v)) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ)]
      have h1 : ⟪U.starProjection (a (v - U.starProjection v)),
          a (v - U.starProjection v) - U.starProjection (a (v - U.starProjection v))⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal U _).mp (Submodule.sub_starProjection_mem_orthogonal _) _
          (Submodule.starProjection_apply_mem U _)
      have h2 : ⟪U.starProjection (a (v - U.starProjection v)),
          a (v - U.starProjection v)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal U _).mp hco _ (Submodule.starProjection_apply_mem U _)
      rw [inner_sub_right, h2, zero_sub, neg_eq_zero] at h1; exact h1
    change a (U.starProjection v) = U.starProjection (a v)
    conv_rhs => rw [show v = U.starProjection v + (v - U.starProjection v) by abel, map_add,
      map_add, hzero, add_zero, Submodule.starProjection_eq_self_iff.mpr
        (hU_inv a ha _ (Submodule.starProjection_apply_mem U v))]
  let r : A := ⟨U.starProjection, hr_mem⟩
  have hr_proj : IsStarProjection r :=
    ⟨Subtype.ext (isStarProjection_starProjection (U := U)).isIdempotentElem.eq,
     Subtype.ext (isStarProjection_starProjection (U := U)).isSelfAdjoint.star_eq⟩
  have hr_ne : r ≠ 0 := fun hr0 ↦ hy_ne <| Subtype.ext <| ContinuousLinearMap.ext fun u ↦ by
    have hr0' : U.starProjection = 0 := congrArg Subtype.val hr0
    have hfix : U.starProjection (y.1 u) = y.1 u := Submodule.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure (LinearMap.range y.1.toLinearMap)
        (LinearMap.mem_range.mpr ⟨u, rfl⟩))
    rw [← hfix, hr0', zero_apply]; rfl
  have hU_lb : ∀ w ∈ U, c * ‖w‖ ^ 2 ≤ (⟪w, x.1 w⟫_ℂ).re :=
    (isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (Complex.continuous_re.comp
        (continuous_id.inner x.1.continuous))).closure_subset_iff.mpr <| by
      intro _ hmem
      obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hmem
      have hre : 0 ≤ (⟪u, ((y * x * y).1 - (algebraMap ℝ A c * (y * y)).1) u⟫_ℂ).re :=
        (Complex.nonneg_iff.mp ((ContinuousLinearMap.nonneg_iff_isPositive.mp
          (Subtype.coe_le_coe.mpr hyxy)).inner_nonneg_right u)).1
      have h1 : ⟪u, (y * x * y).1 u⟫_ℂ = ⟪y.1 u, x.1 (y.1 u)⟫_ℂ := by
        rw [mul_assoc]; change ⟪u, y.1 (x.1 (y.1 u))⟫_ℂ = _; exact hadj hy_sa u _
      have h2 : (⟪u, (algebraMap ℝ A c * (y * y)).1 u⟫_ℂ).re = c * ‖y.1 u‖ ^ 2 := by
        change (⟪u, (c : ℂ) • y.1 (y.1 u)⟫_ℂ).re = _
        rw [inner_smul_right, hadj hy_sa, inner_self_eq_norm_sq_to_K]
        simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [sub_apply, inner_sub_right, Complex.sub_re, h1, h2] at hre
      change c * ‖y.1 u‖ ^ 2 ≤ (⟪y.1 u, x.1 (y.1 u)⟫_ℂ).re
      linarith
  have hhalve : ∀ n : ℕ, ∀ w : A, IsStarProjection w → w ≠ 0 →
      ∃ w' : A, IsStarProjection w' ∧ w' ≠ 0 ∧ StarProjection.ProjLe w' w ∧
        ‖w'.1 ξ‖ ^ 2 ≤ (1 / 2 : ℝ) ^ n * ‖w.1 ξ‖ ^ 2 := fun n ↦ by
    induction n with
    | zero => exact fun w hw hw0 ↦ ⟨w, hw, hw0, StarProjection.projLe_refl hw, by simp⟩
    | succ n ih =>
      intro w hw hw0
      obtain ⟨w₁, w₂, hw₁, hw₁0, hw₁w, hw₂, hw₂0, hw₂w, hw12, hadd⟩ :=
        exists_ortho_proj_split_sum hAdiff hw hw0
      have hinner0 : ⟪w₁.1 ξ, w₂.1 ξ⟫_ℂ = 0 := by
        rw [← hadj (congrArg Subtype.val hw₁.isSelfAdjoint.star_eq)]
        change ⟪ξ, (w₁ * w₂).1 ξ⟫_ℂ = 0
        rw [hw12, ZeroMemClass.coe_zero, zero_apply, inner_zero_right]
      have hpyth : ‖w₁.1 ξ‖ ^ 2 + ‖w₂.1 ξ‖ ^ 2 = ‖w.1 ξ‖ ^ 2 := by
        rw [← show w₁.1 ξ + w₂.1 ξ = w.1 ξ by rw [← add_apply, ← AddMemClass.coe_add, hadd],
          @norm_add_sq ℂ H, hinner0, map_zero]; ring
      obtain ⟨u, hu, hu0, huw, hu_le⟩ : ∃ u : A, IsStarProjection u ∧ u ≠ 0 ∧
          StarProjection.ProjLe u w ∧ ‖u.1 ξ‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w.1 ξ‖ ^ 2 :=
        if hle : ‖w₁.1 ξ‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w.1 ξ‖ ^ 2 then ⟨w₁, hw₁, hw₁0, hw₁w, hle⟩
        else ⟨w₂, hw₂, hw₂0, hw₂w, by linarith⟩
      obtain ⟨w', hw', hw'0, hw'u, hw'_le⟩ := ih u hu hu0
      exact ⟨w', hw', hw'0, hw'u.trans huw, hw'_le.trans (by
        have := mul_le_mul_of_nonneg_left hu_le (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n)
        linarith [show (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) * ‖w.1 ξ‖ ^ 2) =
          (1 / 2 : ℝ) ^ (n + 1) * ‖w.1 ξ‖ ^ 2 by ring])⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 : ℝ) ^ n * ‖r.1 ξ‖ ^ 2 < c :=
    if h0 : ‖r.1 ξ‖ ^ 2 = 0 then ⟨0, by rw [h0, mul_zero]; exact hc_pos⟩
    else by
      have hpos : 0 < ‖r.1 ξ‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
      obtain ⟨n, hn⟩ :=
        exists_pow_lt_of_lt_one (div_pos hc_pos hpos) (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨n, (lt_div_iff₀ hpos).mp hn⟩
  obtain ⟨q, hq, hq0, hqr, hq_norm⟩ := hhalve n r hr_proj hr_ne
  have hq_sa : star q.1 = q.1 := congrArg Subtype.val hq.isSelfAdjoint.star_eq
  have hq_sq : q.1 * q.1 = q.1 := congrArg Subtype.val hq.isIdempotentElem.eq
  have hpOp_star : star pOp = pOp := congrArg Subtype.val hp_star
  have hqpq : inclusion le_top q * p * inclusion le_top q ≤
      ((‖q.1 ξ‖ ^ 2 : ℝ) : ℂ) • inclusion le_top q := by
    rw [← sub_nonneg, ← Subtype.coe_le_coe, ZeroMemClass.coe_zero,
      ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp <| by
      change star (((‖q.1 ξ‖ ^ 2 : ℝ) : ℂ) • q.1 - q.1 * pOp * q.1) =
        ((‖q.1 ξ‖ ^ 2 : ℝ) : ℂ) • q.1 - q.1 * pOp * q.1
      simp [star_sub, star_smul, star_mul, hq_sa, hpOp_star, mul_assoc], fun v ↦ ?_⟩
    have hinner_q : ⟪q.1 v, v⟫_ℂ = ((‖q.1 v‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [← hq_sq]
      rw [mul_apply_eq_comp, ← hadj hq_sa, inner_self_eq_norm_sq_to_K]
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
    have hinner_qpq : ⟪(q.1 * pOp * q.1) v, v⟫_ℂ = ((‖⟪ξ, q.1 v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp, ← hadj hq_sa]
      simp only [pOp, InnerProductSpace.rankOne_apply, inner_smul_left]
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hcs : ‖⟪ξ, q.1 v⟫_ℂ‖ ^ 2 ≤ ‖q.1 ξ‖ ^ 2 * ‖q.1 v‖ ^ 2 := by
      rw [show ⟪ξ, q.1 v⟫_ℂ = ⟪q.1 ξ, q.1 v⟫_ℂ by
        conv_lhs => rw [← hq_sq]
        rw [mul_apply_eq_comp, hadj hq_sa], ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (q.1 ξ) (q.1 v)) 2
    change 0 ≤ ⟪(((‖q.1 ξ‖ ^ 2 : ℝ) : ℂ) • q.1 - q.1 * pOp * q.1) v, v⟫_ℂ
    rw [sub_apply, smul_apply, inner_sub_left, inner_smul_left, hinner_q, hinner_qpq,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact Complex.nonneg_iff.mpr
      ⟨by rw [Complex.ofReal_re]; exact sub_nonneg.mpr hcs, (Complex.ofReal_im _).symm⟩
  have hq_ub : q * x * q ≤ ((‖q.1 ξ‖ ^ 2 : ℝ) : ℂ) • q := by
    simpa [x, E.map_mul_right, E.map_mul_left, map_smul, E.map_inclusion] using
      E.toPositiveLinearMap.monotone hqpq
  obtain ⟨v, hv⟩ : ∃ v : H, q.1 v ≠ 0 := by
    by_contra hall; push Not at hall; exact hq0 (Subtype.ext (ContinuousLinearMap.ext hall))
  have hqv_mem : q.1 v ∈ U := by
    have hrq : r * q = q := by
      rw [← hq.isSelfAdjoint.star_eq, ← hr_proj.isSelfAdjoint.star_eq, ← star_mul, hqr.mul_eq,
        hq.isSelfAdjoint.star_eq]
    rw [← congrArg (fun T : A ↦ T.1 v) hrq]; exact Submodule.starProjection_apply_mem U _
  have hlb := hU_lb (q.1 v) hqv_mem
  have hub : (⟪q.1 v, x.1 (q.1 v)⟫_ℂ).re ≤ ‖q.1 ξ‖ ^ 2 * ‖q.1 v‖ ^ 2 := by
    have hre : 0 ≤ (⟪v, ((((‖q.1 ξ‖ ^ 2 : ℝ) : ℂ) • q).1 - (q * x * q).1) v⟫_ℂ).re :=
      (Complex.nonneg_iff.mp ((ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr (sub_nonneg.mpr hq_ub))).inner_nonneg_right v)).1
    have hlhs : ⟪v, (q * x * q).1 v⟫_ℂ = ⟪q.1 v, x.1 (q.1 v)⟫_ℂ := by
      rw [mul_assoc]; change ⟪v, q.1 (x.1 (q.1 v))⟫_ℂ = _; exact hadj hq_sa v _
    have hrhs : (⟪v, (((‖q.1 ξ‖ ^ 2 : ℝ) : ℂ) • q).1 v⟫_ℂ).re = ‖q.1 ξ‖ ^ 2 * ‖q.1 v‖ ^ 2 := by
      change (⟪v, ((‖q.1 ξ‖ ^ 2 : ℝ) : ℂ) • q.1 v⟫_ℂ).re = _
      rw [inner_smul_right, show ⟪v, q.1 v⟫_ℂ = ⟪q.1 v, q.1 v⟫_ℂ by
        conv_lhs => rw [← hq_sq]
        rw [mul_apply_eq_comp, hadj hq_sa], inner_self_eq_norm_sq_to_K]
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [sub_apply, inner_sub_right, Complex.sub_re, hlhs, hrhs] at hre
    linarith
  have hv_pos : 0 < ‖q.1 v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith [hq_norm.trans_lt hn]

end ConditionalExpectations

end VonNeumannAlgebra
