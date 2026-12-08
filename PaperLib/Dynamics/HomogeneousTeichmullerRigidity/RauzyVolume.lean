module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyRecurrence
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

import Mathlib.MeasureTheory.Measure.Regular

/-!
# Projective Simplex Jacobian and Induced First-Return Map

This file proves the existence of an unbordered positive return loop `γ₀` at any irreducible
permutation pair `π`, establishes the exact projective simplex Jacobian formula for nonnegative
unimodular matrices, and constructs the measurable full-branch induced Rauzy–Veech first-return
map and its Teichmüller roof time on the base simplex cylinder `Δ₀ = Δ(γ₀)`.

## Main declarations

- `Dynamics.IsUnbordered`, `Dynamics.exists_neat_pos_rvLoop`: existence of an unbordered positive
  return loop `γ₀` at any irreducible permutation pair `π`.
- `Dynamics.rvSimplex`, `Dynamics.rvProj`, `Dynamics.rvSimplexMeasure`, `Dynamics.rvProjAction`:
  the probability simplex, radial projection, projected cone measure, and projective matrix action.
- `Dynamics.rvSimplexMeasure_projAction_image`: exact Jacobian formula
  `λ_Δ(T_A(S)) = ∫⁻ x in S, (∑ α, (A *ᵥ x) α) ^ (-d) ∂λ_Δ` for nonnegative unimodular `A`.
- `Dynamics.IsFirstReturnWord`, `Dynamics.ae_exists_firstReturnWord_rvSimplexCyl`: first-return
  words and full-measure decomposition of `Δ₀` into disjoint first-return branches.
- `Dynamics.rvInducedWord`, `Dynamics.rvInducedMap`, `Dynamics.rvInducedRoof`,
  `Dynamics.measurable_rvInducedMap`, `Dynamics.measurable_rvInducedRoof`: the induced first-return
  map, its Teichmüller roof time, and their measurability.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped Matrix ENNReal

namespace Dynamics

section NeatPositiveLoop

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- A finite word `γ` is *unbordered* (neat) if no nonempty proper prefix of `γ` is also a
suffix of `γ`. -/
def IsUnbordered (γ : List Bool) : Prop :=
  γ ≠ [] ∧ ∀ k : ℕ, 1 ≤ k → k < γ.length → γ.drop k ≠ γ.take (γ.length - k)

lemma isUnbordered_iff {γ : List Bool} :
    IsUnbordered γ ↔
      γ ≠ [] ∧ ∀ k : ℕ, 1 ≤ k → k < γ.length → γ.drop k ≠ γ.take (γ.length - k) := Iff.rfl

private lemma rvPathPerm_replicate_mul {π : PermPair 𝒜} {t : Bool} {p : ℕ}
    (hp : fvPathPerm (List.replicate p t) π = π) (m : ℕ) :
    fvPathPerm (List.replicate (m * p) t) π = π := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : List.replicate ((m + 1) * p) t =
        List.replicate (m * p) t ++ List.replicate p t := by
      rw [Nat.succ_mul, List.replicate_add]
    rw [hsplit, fvPathPerm_append, ih, hp]

/-- **Existence of an Unbordered Positive Return Loop**: for any irreducible permutation pair `π`
with `2 ≤ |𝒜|`, there exists an unbordered nonempty loop `γ₀` at `π` whose cocycle matrix
`fvPathMat γ₀ π` has all entries `≥ 1`. -/
theorem exists_neat_pos_rvLoop {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) :
    ∃ γ₀ : List Bool, IsUnbordered γ₀ ∧ fvPathPerm γ₀ π = π ∧
      ∀ α β : 𝒜, 1 ≤ fvPathMat γ₀ π α β := by
  classical
  obtain ⟨γ₁, _, hγ₁_perm, hγ₁_pos⟩ := exists_pos_rvLoop hπ hm
  let pf : ℕ := Fintype.card 𝒜 - 1 - (π.bot (topRightLabel π) : ℕ)
  let pt : ℕ := Fintype.card 𝒜 - 1 - (π.top (botRightLabel π) : ℕ)
  have hne : topRightLabel π ≠ botRightLabel π := hπ.topRightLabel_ne_botRightLabel hm
  have hpf : 1 ≤ pf := by
    have hlt := bot_lt_card_sub_one_iff.mpr hne
    omega
  have hpt : 1 ≤ pt := by
    have hlt : (π.top (botRightLabel π) : ℕ) < Fintype.card 𝒜 - 1 := by
      have h1 := bot_lt_card_sub_one_iff (π := π.swap).mpr
        (by simpa [topRightLabel_swap, botRightLabel_swap] using hne.symm)
      simpa [PermPair.swap_bot, topRightLabel_swap] using h1
    omega
  let tail : List Bool := List.replicate pt true ++ γ₁ ++ List.replicate pt true
  let m : ℕ := tail.length + 1
  let M : ℕ := m * pf
  have htail_len : 1 ≤ tail.length := by
    simp only [tail, List.length_append, List.length_replicate]; omega
  have hM_gt : tail.length < M := by
    have : m * 1 ≤ m * pf := Nat.mul_le_mul_left m hpf
    dsimp only [M, m] at this ⊢; omega
  let γ₀ : List Bool := List.replicate M false ++ tail
  have hlen : γ₀.length = M + tail.length := by
    simp [γ₀, List.length_append, List.length_replicate]
  have hγ₀_ne : γ₀ ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [hlen, List.length_nil] at this
    omega
  have hγ₀_perm : fvPathPerm γ₀ π = π := by
    have hpf_loop : fvPathPerm (List.replicate pf false) π = π := rvPathPerm_replicate_false π
    have hpt_loop : fvPathPerm (List.replicate pt true) π = π := rvPathPerm_replicate_true π
    have hM_loop : fvPathPerm (List.replicate M false) π = π :=
      rvPathPerm_replicate_mul hpf_loop m
    have htail_perm : fvPathPerm tail π = π := by
      dsimp only [tail]
      rw [fvPathPerm_append, fvPathPerm_append, hpt_loop, hγ₁_perm, hpt_loop]
    dsimp only [γ₀]
    rw [fvPathPerm_append, hM_loop, htail_perm]
  have hγ₀_pos : ∀ α β : 𝒜, 1 ≤ fvPathMat γ₀ π α β := by
    intro α β
    have hpf_loop : fvPathPerm (List.replicate pf false) π = π := rvPathPerm_replicate_false π
    have hpt_loop : fvPathPerm (List.replicate pt true) π = π := rvPathPerm_replicate_true π
    have hM_loop : fvPathPerm (List.replicate M false) π = π :=
      rvPathPerm_replicate_mul hpf_loop m
    let pre : List Bool := List.replicate M false ++ List.replicate pt true
    let post : List Bool := List.replicate pt true
    have hsplit : γ₀ = pre ++ γ₁ ++ post := by
      simp [γ₀, tail, pre, post, List.append_assoc]
    have hpre_perm : fvPathPerm pre π = π := by
      dsimp only [pre]; rw [fvPathPerm_append, hM_loop, hpt_loop]
    have hpreγ₁_perm : fvPathPerm (pre ++ γ₁) π = π := by
      rw [fvPathPerm_append, hpre_perm, hγ₁_perm]
    rw [hsplit, fvPathMat_append, fvPathMat_append, hpre_perm, hpreγ₁_perm]
    have hdiag1 : (1 : ℤ) ≤ fvPathMat pre π α α := one_le_fvPathMat_diag hπ hm pre α
    have hdiag2 : (1 : ℤ) ≤ fvPathMat post π β β := one_le_fvPathMat_diag hπ hm post β
    have hmid : (1 : ℤ) ≤ fvPathMat γ₁ π α β := hγ₁_pos α β
    have hprod1 : (1 : ℤ) ≤ (fvPathMat pre π * fvPathMat γ₁ π) α β := by
      rw [Matrix.mul_apply]
      calc (1 : ℤ) ≤ fvPathMat pre π α α * fvPathMat γ₁ π α β := by nlinarith
        _ ≤ ∑ k, fvPathMat pre π α k * fvPathMat γ₁ π k β :=
          Finset.single_le_sum (fun k _ ↦ mul_nonneg (rvPathMat_entry_nonneg pre π α k)
            (rvPathMat_entry_nonneg γ₁ π k β)) (Finset.mem_univ α)
    rw [Matrix.mul_apply]
    calc (1 : ℤ) ≤ (fvPathMat pre π * fvPathMat γ₁ π) α β * fvPathMat post π β β := by nlinarith
      _ ≤ ∑ k, (fvPathMat pre π * fvPathMat γ₁ π) α k * fvPathMat post π k β :=
        Finset.single_le_sum (fun k _ ↦ mul_nonneg
          (by
            rw [Matrix.mul_apply]
            exact Finset.sum_nonneg fun r _ ↦
              mul_nonneg (rvPathMat_entry_nonneg pre π α r)
                (rvPathMat_entry_nonneg γ₁ π r k))
          (rvPathMat_entry_nonneg post π k β)) (Finset.mem_univ β)
  have hget_lt : ∀ i (hi : i < M), γ₀[i]'(by omega) = false := by
    intro i hi
    have hi1 : i < (List.replicate M false).length := by simpa using hi
    simp only [γ₀, List.getElem_append_left hi1, List.getElem_replicate]
  have hget_last : γ₀[γ₀.length - 1]'(by omega) = true := by
    have heq : γ₀ = (List.replicate M false ++ List.replicate pt true ++ γ₁) ++
        List.replicate pt true := by
      simp [γ₀, tail, List.append_assoc]
    have hidx : (List.replicate M false ++ List.replicate pt true ++ γ₁).length ≤
        γ₀.length - 1 := by
      simp only [hlen, tail, List.length_append, List.length_replicate]; omega
    have h1 := List.getElem_append_right (as := List.replicate M false ++
      List.replicate pt true ++ γ₁) (bs := List.replicate pt true) (i := γ₀.length - 1) hidx
      (h₂ := by rw [← heq]; omega)
    have h2 : γ₀[γ₀.length - 1]'(by omega) =
        (List.replicate pt true)[γ₀.length - 1 -
          (List.replicate M false ++ List.replicate pt true ++ γ₁).length]'(by
          simp only [hlen, tail, List.length_append, List.length_replicate]; omega) := by
      simpa only [heq] using h1
    simpa only [List.getElem_replicate] using h2
  have hget_M : γ₀[M]'(by omega) = true := by
    have htail0 : tail[0]'(by omega) = true := by
      have hlt0 : 0 < (List.replicate pt true).length := by simp only [List.length_replicate]; omega
      have heq_t : tail = List.replicate pt true ++ (γ₁ ++ List.replicate pt true) := by
        simp [tail, List.append_assoc]
      have h3 := List.getElem_append_left (as := List.replicate pt true)
        (bs := γ₁ ++ List.replicate pt true) hlt0 (h' := by rw [← heq_t]; omega)
      simpa [← heq_t] using h3
    simp [γ₀, htail0]
  refine ⟨γ₀, ⟨hγ₀_ne, ?_⟩, hγ₀_perm, hγ₀_pos⟩
  intro k hk1 hklt heq
  by_cases hlen_le : γ₀.length - k ≤ M
  · have hidx : γ₀.length - k - 1 < (γ₀.drop k).length := by simp; omega
    have hval := congrArg (fun l : List Bool ↦ l[γ₀.length - k - 1]?) heq
    have hlhs : (γ₀.drop k)[γ₀.length - k - 1]? = some true := by
      rw [List.getElem?_eq_getElem hidx, List.getElem_drop]
      have hadd : k + (γ₀.length - k - 1) = γ₀.length - 1 := by omega
      simp only [hadd, hget_last]
    have hrhs : (γ₀.take (γ₀.length - k))[γ₀.length - k - 1]? = some false := by
      have hidx2 : γ₀.length - k - 1 < (γ₀.take (γ₀.length - k)).length := by simp; omega
      rw [List.getElem?_eq_getElem hidx2, List.getElem_take]
      simp only [hget_lt (γ₀.length - k - 1) (by omega)]
    rw [hlhs, hrhs] at hval
    exact Bool.noConfusion (Option.some.inj hval)
  · have hidx_M : M - k < (γ₀.drop k).length := by simp; omega
    have hval := congrArg (fun l : List Bool ↦ l[M - k]?) heq
    have hlhs : (γ₀.drop k)[M - k]? = some true := by
      rw [List.getElem?_eq_getElem hidx_M, List.getElem_drop]
      have hadd : k + (M - k) = M := by omega
      simp only [hadd, hget_M]
    have hrhs : (γ₀.take (γ₀.length - k))[M - k]? = some false := by
      have hidx2 : M - k < (γ₀.take (γ₀.length - k)).length := by simp; omega
      rw [List.getElem?_eq_getElem hidx2, List.getElem_take]
      simp only [hget_lt (M - k) (by omega)]
    rw [hlhs, hrhs] at hval
    exact Bool.noConfusion (Option.some.inj hval)

end NeatPositiveLoop

/-- The open probability simplex `Δ = {x > 0 : ∑ α, x α = 1}` in `𝒜 → ℝ`. -/
def rvSimplex (𝒜 : Type*) [Fintype 𝒜] : Set (𝒜 → ℝ) :=
  {x | IsPosLengthVec x ∧ ietTotalLength x = 1}

/-- Radial projection `x ↦ (∑ α, x α)⁻¹ • x` onto the probability simplex. -/
noncomputable def rvProj {𝒜 : Type*} [Fintype 𝒜] (x : 𝒜 → ℝ) : 𝒜 → ℝ :=
  (ietTotalLength x)⁻¹ • x

/-- Projected exponential cone measure on the simplex `Δ`. -/
noncomputable def rvSimplexMeasure (𝒜 : Type*) [Fintype 𝒜] : Measure (𝒜 → ℝ) :=
  (rvConeMeasure 𝒜).map rvProj

section SimplexMeasureAndJacobian

variable {𝒜 : Type*} [Fintype 𝒜]

@[simp] lemma mem_rvSimplex_iff {x : 𝒜 → ℝ} :
    x ∈ rvSimplex 𝒜 ↔ IsPosLengthVec x ∧ ietTotalLength x = 1 := Iff.rfl

lemma rvProj_def (x : 𝒜 → ℝ) : rvProj x = (ietTotalLength x)⁻¹ • x := rfl

lemma ietTotalLength_smul (c : ℝ) (x : 𝒜 → ℝ) :
    ietTotalLength (c • x) = c * ietTotalLength x := by
  simp only [ietTotalLength_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

lemma ietTotalLength_pos_of_pos [Nonempty 𝒜] {x : 𝒜 → ℝ} (hx : IsPosLengthVec x) :
    0 < ietTotalLength x := by
  rw [ietTotalLength_apply]
  exact Finset.sum_pos (fun a _ ↦ hx a) Finset.univ_nonempty

lemma rvProj_smul {c : ℝ} (hc : 0 < c) (x : 𝒜 → ℝ) : rvProj (c • x) = rvProj x := by
  rw [rvProj_def, rvProj_def, ietTotalLength_smul, mul_inv, smul_smul]
  congr 1
  field_simp [hc.ne']

lemma rvProj_mem_rvSimplex [Nonempty 𝒜] {x : 𝒜 → ℝ} (hx : IsPosLengthVec x) :
    rvProj x ∈ rvSimplex 𝒜 := by
  have htot : 0 < ietTotalLength x := ietTotalLength_pos_of_pos hx
  refine ⟨fun α ↦ mul_pos (inv_pos.mpr htot) (hx α), ?_⟩
  rw [rvProj_def, ietTotalLength_smul, inv_mul_cancel₀ htot.ne']

lemma rvProj_eq_self {x : 𝒜 → ℝ} (hx : x ∈ rvSimplex 𝒜) : rvProj x = x := by
  rw [rvProj_def, hx.2, inv_one, one_smul]

lemma continuous_ietTotalLength_vol : Continuous (ietTotalLength (𝒜 := 𝒜)) := by
  classical
  have h : ∀ s : Finset 𝒜, Continuous (fun x : 𝒜 → ℝ ↦ ∑ a ∈ s, x a) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_apply a).add ih
  have heq : (ietTotalLength (𝒜 := 𝒜)) = (fun x : 𝒜 → ℝ ↦ ∑ a : 𝒜, x a) :=
    funext ietTotalLength_apply
  rw [heq]
  exact h Finset.univ

lemma measurable_rvProj : Measurable (rvProj (𝒜 := 𝒜)) :=
  (continuous_ietTotalLength_vol.measurable.inv).smul measurable_id

lemma continuousOn_rvProj_posLength [Nonempty 𝒜] :
    ContinuousOn (rvProj (𝒜 := 𝒜)) {x | IsPosLengthVec x} := by
  change ContinuousOn (fun x : 𝒜 → ℝ ↦ (ietTotalLength x)⁻¹ • x) {x | IsPosLengthVec x}
  exact (continuous_ietTotalLength_vol.continuousOn.inv₀
    fun x hx ↦ (ietTotalLength_pos_of_pos hx).ne').smul continuousOn_id

lemma measurableSet_rvSimplex : MeasurableSet (rvSimplex 𝒜) :=
  measurableSet_posLengthSet.inter
    (isClosed_eq continuous_ietTotalLength_vol
      (continuous_const (X := 𝒜 → ℝ) (y := (1 : ℝ)))).measurableSet

/-- Radial cone over a subset `S ⊆ rvSimplex 𝒜`: `{x > 0 : rvProj x ∈ S}`. -/
noncomputable def rvConeOver (S : Set (𝒜 → ℝ)) : Set (𝒜 → ℝ) :=
  rvProj ⁻¹' S ∩ {x : 𝒜 → ℝ | IsPosLengthVec x}

@[simp] lemma mem_rvConeOver_iff {S : Set (𝒜 → ℝ)} {x : 𝒜 → ℝ} :
    x ∈ rvConeOver S ↔ rvProj x ∈ S ∧ IsPosLengthVec x := Iff.rfl

lemma measurableSet_rvConeOver {S : Set (𝒜 → ℝ)} (hS : MeasurableSet S) :
    MeasurableSet (rvConeOver S) :=
  (measurable_rvProj hS).inter measurableSet_posLengthSet

lemma rvSimplexMeasure_def : rvSimplexMeasure 𝒜 = (rvConeMeasure 𝒜).map rvProj := rfl

lemma rvSimplexMeasure_apply {S : Set (𝒜 → ℝ)} (hS : MeasurableSet S) :
    rvSimplexMeasure 𝒜 S = rvConeMeasure 𝒜 (rvConeOver S) := by
  rw [rvSimplexMeasure_def, Measure.map_apply measurable_rvProj hS]
  have hcompl : rvConeMeasure 𝒜 {x : 𝒜 → ℝ | IsPosLengthVec x}ᶜ = 0 := by
    rw [rvConeMeasure_eq_zero_iff measurableSet_posLengthSet.compl,
      Measure.restrict_apply measurableSet_posLengthSet.compl,
      Set.compl_inter_self, measure_empty]
  have hsplit : rvProj ⁻¹' S = rvConeOver S ∪ (rvProj ⁻¹' S ∩ {x | IsPosLengthVec x}ᶜ) := by
    ext x; simp [rvConeOver]
  have hnull : rvConeMeasure 𝒜 (rvProj ⁻¹' S ∩ {x | IsPosLengthVec x}ᶜ) = 0 :=
    measure_mono_null Set.inter_subset_right hcompl
  have hle : rvConeMeasure 𝒜 (rvProj ⁻¹' S) ≤ rvConeMeasure 𝒜 (rvConeOver S) := by
    calc rvConeMeasure 𝒜 (rvProj ⁻¹' S)
        = rvConeMeasure 𝒜 (rvConeOver S ∪ (rvProj ⁻¹' S ∩ {x | IsPosLengthVec x}ᶜ)) :=
          congrArg (rvConeMeasure 𝒜) hsplit
      _ ≤ rvConeMeasure 𝒜 (rvConeOver S) +
            rvConeMeasure 𝒜 (rvProj ⁻¹' S ∩ {x | IsPosLengthVec x}ᶜ) :=
          measure_union_le _ _
      _ = rvConeMeasure 𝒜 (rvConeOver S) := by rw [hnull, add_zero]
  exact le_antisymm hle (measure_mono (μ := rvConeMeasure 𝒜) Set.inter_subset_left)

lemma rvConeMeasure_apply_eq_lintegral {S : Set (𝒜 → ℝ)} (hS : MeasurableSet S)
    (hsub : S ⊆ {x | IsPosLengthVec x}) :
    rvConeMeasure 𝒜 S =
      ∫⁻ x in S, ENNReal.ofReal (Real.exp (-ietTotalLength x)) ∂volume := by
  rw [rvConeMeasure_def, withDensity_apply _ hS]
  refine setLIntegral_congr_fun hS (fun x hx ↦ ?_)
  exact Set.indicator_of_mem (hsub hx) _

lemma rvSimplexMeasure_apply_eq_lintegral {S : Set (𝒜 → ℝ)} (hS : MeasurableSet S) :
    rvSimplexMeasure 𝒜 S =
      ∫⁻ x in rvConeOver S, ENNReal.ofReal (Real.exp (-ietTotalLength x)) ∂volume := by
  rw [rvSimplexMeasure_apply hS]
  exact rvConeMeasure_apply_eq_lintegral (measurableSet_rvConeOver hS) Set.inter_subset_right

lemma rvSimplexMeasure_compl_rvSimplex [Nonempty 𝒜] :
    rvSimplexMeasure 𝒜 (rvSimplex 𝒜)ᶜ = 0 := by
  rw [rvSimplexMeasure_apply measurableSet_rvSimplex.compl]
  have hempty : rvConeOver (rvSimplex 𝒜)ᶜ = ∅ := by
    ext x; simp only [mem_rvConeOver_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro h hx
    exact h (rvProj_mem_rvSimplex hx)
  rw [hempty, measure_empty]

/-- Constant-rate radial scaling integral on any measurable cone `rvConeOver S`. -/
lemma lintegral_exp_neg_const_mul_rvConeOver {S : Set (𝒜 → ℝ)} (hS : MeasurableSet S)
    {c : ℝ} (hc : 0 < c) :
    ∫⁻ x in rvConeOver S, ENNReal.ofReal (Real.exp (-c * ietTotalLength x)) ∂volume =
      ENNReal.ofReal ((c ^ Fintype.card 𝒜)⁻¹) * rvSimplexMeasure 𝒜 S := by
  let g : (𝒜 → ℝ) → (𝒜 → ℝ) := fun x ↦ c • x
  have hg_meas : Measurable g := measurable_const_smul c
  have hmap : Measure.map g volume = ENNReal.ofReal ((c ^ Fintype.card 𝒜)⁻¹) • volume := by
    ext A hA
    rw [Measure.map_apply hg_meas hA, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hpre : g ⁻¹' A = (fun x : 𝒜 → ℝ ↦ c • x) ⁻¹' A := rfl
    rw [hpre, Measure.addHaar_preimage_smul volume hc.ne']
    have hdim : Module.finrank ℝ (𝒜 → ℝ) = Fintype.card 𝒜 := Module.finrank_pi ℝ
    rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos hc _))]
  let f : (𝒜 → ℝ) → ℝ≥0∞ := Set.indicator (rvConeOver S)
    fun y ↦ ENNReal.ofReal (Real.exp (-ietTotalLength y))
  have hf_meas : Measurable f :=
    (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp continuous_ietTotalLength_vol.neg)).measurable.indicator
      (measurableSet_rvConeOver hS)
  have hcomp : ∀ x : 𝒜 → ℝ, f (g x) =
      Set.indicator (rvConeOver S)
        (fun x ↦ ENNReal.ofReal (Real.exp (-c * ietTotalLength x))) x := by
    intro x
    have hmem : g x ∈ rvConeOver S ↔ x ∈ rvConeOver S := by
      simp only [mem_rvConeOver_iff, g]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨by rwa [rvProj_smul hc] at h1, fun α ↦ pos_of_mul_pos_right (h2 α) hc.le⟩
      · intro ⟨h1, h2⟩
        exact ⟨by rwa [rvProj_smul hc], fun α ↦ mul_pos hc (h2 α)⟩
    by_cases hx : x ∈ rvConeOver S
    · have hgx : g x ∈ rvConeOver S := hmem.mpr hx
      simp only [f, Set.indicator_of_mem hx, Set.indicator_of_mem hgx, g, ietTotalLength_smul]
      ring_nf
    · have hgx : g x ∉ rvConeOver S := fun h ↦ hx (hmem.mp h)
      simp only [f, Set.indicator_of_notMem hx, Set.indicator_of_notMem hgx]
  have h1 : ∫⁻ x, f (g x) ∂volume = ∫⁻ y, f y ∂(Measure.map g volume) :=
    (lintegral_map hf_meas hg_meas).symm
  rw [hmap, lintegral_smul_measure] at h1
  have hlhs : ∫⁻ x, f (g x) ∂volume =
      ∫⁻ x in rvConeOver S, ENNReal.ofReal (Real.exp (-c * ietTotalLength x)) ∂volume := by
    simp_rw [hcomp]
    exact lintegral_indicator (measurableSet_rvConeOver hS) _
  have hrhs : ∫⁻ y, f y ∂volume = rvSimplexMeasure 𝒜 S := by
    rw [rvSimplexMeasure_apply_eq_lintegral hS]
    exact lintegral_indicator (measurableSet_rvConeOver hS) _
  rw [hlhs, hrhs] at h1
  simpa [smul_eq_mul] using h1

/-- **Radial-Exponential Integration Identity on the Simplex**: for any measurable `S ⊆ rvSimplex 𝒜`
and measurable `φ : (𝒜 → ℝ) → ℝ` strictly positive on `S`,
`∫⁻ x in rvConeOver S, exp(-φ(rvProj x) * |x|) dx = ∫⁻ x in S, (φ x) ^ (-d) dλ_Δ(x)`. -/
theorem lintegral_exp_neg_mul_rvConeOver [Nonempty 𝒜] {S : Set (𝒜 → ℝ)} (hS : MeasurableSet S)
    {φ : (𝒜 → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_pos : ∀ x ∈ S, 0 < φ x) :
    ∫⁻ x in rvConeOver S,
        ENNReal.ofReal (Real.exp (-φ (rvProj x) * ietTotalLength x)) ∂volume =
      ∫⁻ x in S, ENNReal.ofReal (((φ x) ^ Fintype.card 𝒜)⁻¹) ∂(rvSimplexMeasure 𝒜) := by
  let d := Fintype.card 𝒜
  let LHS : ℝ≥0∞ := ∫⁻ x in rvConeOver S,
      ENNReal.ofReal (Real.exp (-φ (rvProj x) * ietTotalLength x)) ∂volume
  let RHS : ℝ≥0∞ := ∫⁻ x in S, ENNReal.ofReal (((φ x) ^ d)⁻¹) ∂(rvSimplexMeasure 𝒜)
  have hbound : ∀ r : ℝ, 1 < r →
      LHS ≤ ENNReal.ofReal (r ^ d) * RHS ∧ RHS ≤ ENNReal.ofReal (r ^ d) * LHS := by
    intro r hr
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    have hlogr : 0 < Real.log r := Real.log_pos hr
    let A : ℤ → Set (𝒜 → ℝ) := fun k ↦ {x ∈ S | r ^ k ≤ φ x ∧ φ x < r ^ (k + 1)}
    have hA_meas : ∀ k : ℤ, MeasurableSet (A k) := fun k ↦
      hS.inter ((measurableSet_le measurable_const hφ_meas).inter
        (measurableSet_lt hφ_meas measurable_const))
    have hA_disj : Pairwise (Disjoint on A) := by
      intro k₁ k₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : r ^ (k₁ + 1) ≤ r ^ k₂ := zpow_le_zpow_right₀ hr.le (by omega)
        linarith [hx1.2.2, hx2.2.1]
      · have hle : r ^ (k₂ + 1) ≤ r ^ k₁ := zpow_le_zpow_right₀ hr.le (by omega)
        linarith [hx2.2.2, hx1.2.1]
    have hA_union : ⋃ k : ℤ, A k = S := by
      ext x
      simp only [Set.mem_iUnion, A, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hxS, _⟩; exact hxS
      · intro hxS
        have hpos : 0 < φ x := hφ_pos x hxS
        let k : ℤ := Int.floor (Real.log (φ x) / Real.log r)
        refine ⟨k, hxS, ?_, ?_⟩
        · have hle : (k : ℝ) ≤ Real.log (φ x) / Real.log r := Int.floor_le _
          have hmul : (k : ℝ) * Real.log r ≤ Real.log (φ x) := (le_div_iff₀ hlogr).mp hle
          rw [← Real.rpow_intCast r k, Real.rpow_def_of_pos hr0, mul_comm]
          exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log hpos)
        · have hlt : Real.log (φ x) / Real.log r < (k : ℝ) + 1 := Int.lt_floor_add_one _
          have hmul : Real.log (φ x) < ((k : ℝ) + 1) * Real.log r := (div_lt_iff₀ hlogr).mp hlt
          have hcast : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [← Real.rpow_intCast r (k + 1), Real.rpow_def_of_pos hr0, hcast, mul_comm]
          exact (Real.exp_log hpos).symm.trans_lt (Real.exp_lt_exp.mpr hmul)
    have hcone_disj : Pairwise (Disjoint on fun k ↦ rvConeOver (A k)) := by
      intro k₁ k₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp (hA_disj hne) hx1.1 hx2.1
    have hcone_union : ⋃ k : ℤ, rvConeOver (A k) = rvConeOver S := by
      ext x
      simp only [Set.mem_iUnion, mem_rvConeOver_iff]
      constructor
      · rintro ⟨k, h1, h2⟩; exact ⟨hA_union ▸ Set.mem_iUnion.mpr ⟨k, h1⟩, h2⟩
      · intro ⟨h1, h2⟩
        rw [← hA_union, Set.mem_iUnion] at h1
        obtain ⟨k, hk⟩ := h1
        exact ⟨k, hk, h2⟩
    have hLHS_k : ∀ k : ℤ,
        ENNReal.ofReal (((r ^ (k + 1)) ^ d)⁻¹) * rvSimplexMeasure 𝒜 (A k) ≤
          ∫⁻ x in rvConeOver (A k),
            ENNReal.ofReal (Real.exp (-φ (rvProj x) * ietTotalLength x)) ∂volume ∧
        ∫⁻ x in rvConeOver (A k),
            ENNReal.ofReal (Real.exp (-φ (rvProj x) * ietTotalLength x)) ∂volume ≤
          ENNReal.ofReal (((r ^ k) ^ d)⁻¹) * rvSimplexMeasure 𝒜 (A k) := by
      intro k
      have hk_pos : 0 < r ^ k := zpow_pos hr0 k
      have hk1_pos : 0 < r ^ (k + 1) := zpow_pos hr0 (k + 1)
      constructor
      · rw [← lintegral_exp_neg_const_mul_rvConeOver (hA_meas k) hk1_pos]
        refine setLIntegral_mono_ae' (measurableSet_rvConeOver (hA_meas k))
          (Eventually.of_forall fun x hx ↦ ?_)
        have hxt : 0 < ietTotalLength x := ietTotalLength_pos_of_pos hx.2
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hx.1.2.2]))
      · rw [← lintegral_exp_neg_const_mul_rvConeOver (hA_meas k) hk_pos]
        refine setLIntegral_mono_ae' (measurableSet_rvConeOver (hA_meas k))
          (Eventually.of_forall fun x hx ↦ ?_)
        have hxt : 0 < ietTotalLength x := ietTotalLength_pos_of_pos hx.2
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hx.1.2.1]))
    have hRHS_k : ∀ k : ℤ,
        ENNReal.ofReal (((r ^ (k + 1)) ^ d)⁻¹) * rvSimplexMeasure 𝒜 (A k) ≤
          ∫⁻ x in A k, ENNReal.ofReal (((φ x) ^ d)⁻¹) ∂(rvSimplexMeasure 𝒜) ∧
        ∫⁻ x in A k, ENNReal.ofReal (((φ x) ^ d)⁻¹) ∂(rvSimplexMeasure 𝒜) ≤
          ENNReal.ofReal (((r ^ k) ^ d)⁻¹) * rvSimplexMeasure 𝒜 (A k) := by
      intro k
      have hk_pos : 0 < r ^ k := zpow_pos hr0 k
      have hk1_pos : 0 < r ^ (k + 1) := zpow_pos hr0 (k + 1)
      constructor
      · calc ENNReal.ofReal (((r ^ (k + 1)) ^ d)⁻¹) * rvSimplexMeasure 𝒜 (A k)
            = ∫⁻ _ in A k, ENNReal.ofReal (((r ^ (k + 1)) ^ d)⁻¹) ∂(rvSimplexMeasure 𝒜) :=
              (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in A k, ENNReal.ofReal (((φ x) ^ d)⁻¹) ∂(rvSimplexMeasure 𝒜) := by
              refine setLIntegral_mono_ae' (hA_meas k) (Eventually.of_forall fun x hx ↦ ?_)
              have hpx : 0 < φ x := hφ_pos x hx.1
              exact ENNReal.ofReal_le_ofReal ((inv_le_inv₀ (pow_pos hk1_pos d)
                (pow_pos hpx d)).mpr (pow_le_pow_left₀ hpx.le hx.2.2.le d))
      · calc ∫⁻ x in A k, ENNReal.ofReal (((φ x) ^ d)⁻¹) ∂(rvSimplexMeasure 𝒜)
            ≤ ∫⁻ _ in A k, ENNReal.ofReal (((r ^ k) ^ d)⁻¹) ∂(rvSimplexMeasure 𝒜) := by
              refine setLIntegral_mono_ae' (hA_meas k) (Eventually.of_forall fun x hx ↦ ?_)
              exact ENNReal.ofReal_le_ofReal ((inv_le_inv₀ (pow_pos (hφ_pos x hx.1) d)
                (pow_pos hk_pos d)).mpr (pow_le_pow_left₀ hk_pos.le hx.2.1 d))
          _ = ENNReal.ofReal (((r ^ k) ^ d)⁻¹) * rvSimplexMeasure 𝒜 (A k) :=
              setLIntegral_const _ _
    have hstep_ratio : ∀ k : ℤ,
        ENNReal.ofReal (((r ^ k) ^ d)⁻¹) =
          ENNReal.ofReal (r ^ d) * ENNReal.ofReal (((r ^ (k + 1)) ^ d)⁻¹) := by
      intro k
      rw [← ENNReal.ofReal_mul (pow_nonneg hr0.le d)]
      congr 1
      rw [zpow_add_one₀ hr0.ne', mul_pow, mul_inv]
      field_simp [(pow_pos hr0 d).ne', (pow_pos (zpow_pos hr0 k) d).ne']
    have hLHS_sum : LHS = ∑' k : ℤ, ∫⁻ x in rvConeOver (A k),
        ENNReal.ofReal (Real.exp (-φ (rvProj x) * ietTotalLength x)) ∂volume := by
      dsimp only [LHS]
      rw [← hcone_union, lintegral_iUnion (fun k ↦ measurableSet_rvConeOver (hA_meas k)) hcone_disj]
    have hRHS_sum : RHS = ∑' k : ℤ,
        ∫⁻ x in A k, ENNReal.ofReal (((φ x) ^ d)⁻¹) ∂(rvSimplexMeasure 𝒜) := by
      dsimp only [RHS]
      rw [← hA_union, lintegral_iUnion hA_meas hA_disj]
    constructor
    · rw [hLHS_sum, hRHS_sum, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k ↦ ?_
      calc ∫⁻ x in rvConeOver (A k),
              ENNReal.ofReal (Real.exp (-φ (rvProj x) * ietTotalLength x)) ∂volume
          ≤ ENNReal.ofReal (((r ^ k) ^ d)⁻¹) * rvSimplexMeasure 𝒜 (A k) := (hLHS_k k).2
        _ = ENNReal.ofReal (r ^ d) *
              (ENNReal.ofReal (((r ^ (k + 1)) ^ d)⁻¹) * rvSimplexMeasure 𝒜 (A k)) := by
            rw [hstep_ratio k, mul_assoc]
        _ ≤ ENNReal.ofReal (r ^ d) *
              ∫⁻ x in A k, ENNReal.ofReal (((φ x) ^ d)⁻¹) ∂(rvSimplexMeasure 𝒜) :=
            mul_le_mul_right (hRHS_k k).1 _
    · rw [hRHS_sum, hLHS_sum, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k ↦ ?_
      calc ∫⁻ x in A k, ENNReal.ofReal (((φ x) ^ d)⁻¹) ∂(rvSimplexMeasure 𝒜)
          ≤ ENNReal.ofReal (((r ^ k) ^ d)⁻¹) * rvSimplexMeasure 𝒜 (A k) := (hRHS_k k).2
        _ = ENNReal.ofReal (r ^ d) *
              (ENNReal.ofReal (((r ^ (k + 1)) ^ d)⁻¹) * rvSimplexMeasure 𝒜 (A k)) := by
            rw [hstep_ratio k, mul_assoc]
        _ ≤ ENNReal.ofReal (r ^ d) *
              ∫⁻ x in rvConeOver (A k),
                ENNReal.ofReal (Real.exp (-φ (rvProj x) * ietTotalLength x)) ∂volume :=
            mul_le_mul_right (hLHS_k k).1 _
  have hr_seq : ∀ n : ℕ, 1 < (1 : ℝ) + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have htend_r : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 + 1 / ((n : ℝ) + 1)) ^ d))
      atTop (𝓝 (1 : ℝ≥0∞)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    have h2 : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) ^ d) atTop (𝓝 (1 ^ d)) :=
      h1.pow d
    rw [one_pow] at h2
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.continuous_ofReal.tendsto 1).comp h2
  have h1 : LHS ≤ RHS := by
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 + 1 / ((n : ℝ) + 1)) ^ d) * RHS)
        atTop (𝓝 (1 * RHS)) :=
      ENNReal.Tendsto.mul_const htend_r (Or.inl one_ne_zero)
    rw [one_mul] at hlim
    exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (hbound _ (hr_seq n)).1)
  have h2 : RHS ≤ LHS := by
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 + 1 / ((n : ℝ) + 1)) ^ d) * LHS)
        atTop (𝓝 (1 * LHS)) :=
      ENNReal.Tendsto.mul_const htend_r (Or.inl one_ne_zero)
    rw [one_mul] at hlim
    exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (hbound _ (hr_seq n)).2)
  exact le_antisymm h1 h2

/-- Projective linear action `x ↦ rvProj (A *ᵥ x)` of a real matrix `A` on the simplex. -/
noncomputable def rvProjAction (A : Matrix 𝒜 𝒜 ℝ) (x : 𝒜 → ℝ) : 𝒜 → ℝ :=
  rvProj (A *ᵥ x)

lemma rvProjAction_def (A : Matrix 𝒜 𝒜 ℝ) (x : 𝒜 → ℝ) :
    rvProjAction A x = rvProj (A *ᵥ x) := rfl

lemma isPosLengthVec_mulVec_of_nonneg_det_ne_zero [DecidableEq 𝒜] {A : Matrix 𝒜 𝒜 ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hdet : A.det ≠ 0) {x : 𝒜 → ℝ} (hx : IsPosLengthVec x) :
    IsPosLengthVec (A *ᵥ x) := by
  intro i
  by_contra hle
  push Not at hle
  have hsum_nonneg : 0 ≤ (A *ᵥ x) i :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) (hx j).le
  have hzero : (A *ᵥ x) i = 0 := le_antisymm hle hsum_nonneg
  have hrow : ∀ j : 𝒜, A i j = 0 := by
    intro j
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ mul_nonneg (hnn i k) (hx k).le)).mp hzero j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hterm).resolve_right (hx j).ne'
  have hdet0 : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i hrow
  exact hdet hdet0

lemma rvProjAction_mul [DecidableEq 𝒜] [Nonempty 𝒜] {A B : Matrix 𝒜 𝒜 ℝ}
    (hBnn : ∀ i j, 0 ≤ B i j) (hBdet : B.det ≠ 0) {x : 𝒜 → ℝ} (hx : IsPosLengthVec x) :
    rvProjAction (A * B) x = rvProjAction A (rvProjAction B x) := by
  have hBx : IsPosLengthVec (B *ᵥ x) := isPosLengthVec_mulVec_of_nonneg_det_ne_zero hBnn hBdet hx
  have htot : 0 < ietTotalLength (B *ᵥ x) := ietTotalLength_pos_of_pos hBx
  rw [rvProjAction_def, rvProjAction_def, rvProjAction_def]
  conv_rhs => rw [rvProj_def (B *ᵥ x), Matrix.mulVec_smul]
  rw [rvProj_smul (inv_pos.mpr htot), Matrix.mulVec_mulVec]

/-- **Exact Projective Simplex Jacobian Formula**: for every nonnegative unimodular real matrix `A`
(`∀ i j, 0 ≤ A i j` and `|A.det| = 1`) and every measurable `S ⊆ rvSimplex 𝒜`,
`rvSimplexMeasure 𝒜 (rvProjAction A '' S) = ∫⁻ x in S, (ietTotalLength (A *ᵥ x)) ^ (-|𝒜|) ∂λ_Δ`. -/
theorem rvSimplexMeasure_projAction_image [DecidableEq 𝒜] [Nonempty 𝒜] {A : Matrix 𝒜 𝒜 ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hdet : |A.det| = 1)
    {S : Set (𝒜 → ℝ)} (hS : MeasurableSet S) (hS_sub : S ⊆ rvSimplex 𝒜) :
    MeasurableSet (rvProjAction A '' S) ∧
    rvSimplexMeasure 𝒜 (rvProjAction A '' S) =
      ∫⁻ x in S, ENNReal.ofReal (((ietTotalLength (A *ᵥ x)) ^ Fintype.card 𝒜)⁻¹)
        ∂(rvSimplexMeasure 𝒜) := by
  have hdet_ne : A.det ≠ 0 := by
    intro h; rw [h] at hdet; simp at hdet
  let T : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ) := Matrix.toLin' A
  have hTdet : LinearMap.det T ≠ 0 := by rw [LinearMap.det_toLin']; exact hdet_ne
  let e : (𝒜 → ℝ) ≃L[ℝ] (𝒜 → ℝ) := (T.equivOfDetNeZero hTdet).toContinuousLinearEquiv
  have he_apply : ∀ x, e x = A *ᵥ x := fun _ ↦ rfl
  have hcone_eq : rvConeOver (rvProjAction A '' S) = e '' rvConeOver S := by
    ext y
    constructor
    · rintro ⟨⟨s, hsS, hproj⟩, hypos⟩
      have hs_pos : IsPosLengthVec s := (hS_sub hsS).1
      have hAs_pos : IsPosLengthVec (A *ᵥ s) :=
        isPosLengthVec_mulVec_of_nonneg_det_ne_zero hnn hdet_ne hs_pos
      have hc_pos : 0 < ietTotalLength y / ietTotalLength (A *ᵥ s) :=
        div_pos (ietTotalLength_pos_of_pos hypos) (ietTotalLength_pos_of_pos hAs_pos)
      let c : ℝ := ietTotalLength y / ietTotalLength (A *ᵥ s)
      refine ⟨c • s, ⟨?_, fun α ↦ mul_pos hc_pos (hs_pos α)⟩, ?_⟩
      · change rvProj (c • s) ∈ S
        rwa [rvProj_smul hc_pos, rvProj_eq_self (hS_sub hsS)]
      · rw [he_apply, Matrix.mulVec_smul]
        have h1 : rvProj y = (ietTotalLength (A *ᵥ s))⁻¹ • (A *ᵥ s) := hproj.symm
        have h2 : y = ietTotalLength y • rvProj y := by
          rw [rvProj_def, smul_smul, mul_inv_cancel₀ (ietTotalLength_pos_of_pos hypos).ne',
            one_smul]
        rw [h2, h1, smul_smul]; dsimp only [c]; rw [div_eq_mul_inv]
    · rintro ⟨x, ⟨hxS, hxpos⟩, rfl⟩
      have hAx_pos : IsPosLengthVec (A *ᵥ x) :=
        isPosLengthVec_mulVec_of_nonneg_det_ne_zero hnn hdet_ne hxpos
      refine ⟨⟨rvProj x, hxS, ?_⟩, hAx_pos⟩
      rw [rvProjAction_def, he_apply]
      conv_lhs => rw [rvProj_def x, Matrix.mulVec_smul]
      rw [rvProj_smul (inv_pos.mpr (ietTotalLength_pos_of_pos hxpos))]
  have himg_eq : rvProjAction A '' S = (e '' rvConeOver S) ∩ rvSimplex 𝒜 := by
    ext z
    constructor
    · rintro ⟨s, hsS, rfl⟩
      have hs_pos : IsPosLengthVec s := (hS_sub hsS).1
      have hAs_pos : IsPosLengthVec (A *ᵥ s) :=
        isPosLengthVec_mulVec_of_nonneg_det_ne_zero hnn hdet_ne hs_pos
      have hmemΔ : rvProjAction A s ∈ rvSimplex 𝒜 := rvProj_mem_rvSimplex hAs_pos
      refine ⟨?_, hmemΔ⟩
      rw [← hcone_eq]
      exact ⟨⟨s, hsS, (rvProj_eq_self hmemΔ).symm⟩, hmemΔ.1⟩
    · rintro ⟨hz, hzΔ⟩
      rw [← hcone_eq] at hz
      have h1 : rvProj z ∈ rvProjAction A '' S := hz.1
      rwa [rvProj_eq_self hzΔ] at h1
  have hcone_meas : MeasurableSet (e '' rvConeOver S) :=
    e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr (measurableSet_rvConeOver hS)
  have himg_meas : MeasurableSet (rvProjAction A '' S) := by
    rw [himg_eq]; exact hcone_meas.inter measurableSet_rvSimplex
  refine ⟨himg_meas, ?_⟩
  have hT_mp : MeasurePreserving e volume volume := by
    refine ⟨e.continuous.measurable, ?_⟩
    ext B hB
    rw [Measure.map_apply e.continuous.measurable hB]
    have hpre : e ⁻¹' B = (e.symm : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ)) '' B := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      refine ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
      rw [← hxy]
      change e (e.symm y) ∈ B
      rwa [e.apply_symm_apply]
    have hdet_symm : |(LinearMap.det (e.symm : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ)))| = 1 := by
      have hmul : LinearMap.det (e : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ)) *
          LinearMap.det (e.symm : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ)) = 1 := by
        rw [← LinearMap.det_comp]
        have hc : (e : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ)).comp (e.symm : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ)) =
            LinearMap.id := LinearMap.ext fun v ↦ e.apply_symm_apply v
        rw [hc, LinearMap.det_id]
      have h1 : |LinearMap.det (e : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ))| = 1 := by
        have : LinearMap.det (e : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ)) = A.det := LinearMap.det_toLin' A
        rw [this, hdet]
      have h2 := congrArg abs hmul
      rw [abs_mul, h1, one_mul, abs_one] at h2
      exact h2
    rw [hpre, Measure.addHaar_image_linearMap, hdet_symm, ENNReal.ofReal_one, one_mul]
  rw [rvSimplexMeasure_apply_eq_lintegral himg_meas, hcone_eq]
  have hpre_img : e ⁻¹' (e '' rvConeOver S) = rvConeOver S := e.injective.preimage_image _
  have hchg : ∫⁻ y in e '' rvConeOver S,
        ENNReal.ofReal (Real.exp (-ietTotalLength y)) ∂volume =
      ∫⁻ x in rvConeOver S,
        ENNReal.ofReal (Real.exp (-ietTotalLength (e x))) ∂volume := by
    have hf : Measurable fun y : 𝒜 → ℝ ↦ ENNReal.ofReal (Real.exp (-ietTotalLength y)) :=
      ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp continuous_ietTotalLength_vol.measurable.neg)
    conv_lhs => rw [← hT_mp.map_eq]
    rw [setLIntegral_map hcone_meas hf e.continuous.measurable, hpre_img]
  rw [hchg]
  have hcongr : ∫⁻ x in rvConeOver S,
        ENNReal.ofReal (Real.exp (-ietTotalLength (e x))) ∂volume =
      ∫⁻ x in rvConeOver S,
        ENNReal.ofReal (Real.exp (-ietTotalLength (A *ᵥ rvProj x) * ietTotalLength x)) ∂volume := by
    refine setLIntegral_congr_fun (measurableSet_rvConeOver hS) fun x hx ↦ ?_
    have hxt : 0 < ietTotalLength x := ietTotalLength_pos_of_pos hx.2
    have hmul : e x = ietTotalLength x • (A *ᵥ rvProj x) := by
      rw [he_apply, rvProj_def, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hxt.ne', one_smul]
    rw [hmul, ietTotalLength_smul]
    ring_nf
  rw [hcongr]
  have hφ_meas : Measurable (fun x : 𝒜 → ℝ ↦ ietTotalLength (A *ᵥ x)) :=
    continuous_ietTotalLength_vol.measurable.comp
      (Matrix.toLin' A).continuous_of_finiteDimensional.measurable
  have hφ_pos : ∀ x ∈ S, 0 < ietTotalLength (A *ᵥ x) := fun x hx ↦
    ietTotalLength_pos_of_pos
      (isPosLengthVec_mulVec_of_nonneg_det_ne_zero hnn hdet_ne (hS_sub hx).1)
  exact lintegral_exp_neg_mul_rvConeOver hS hφ_meas hφ_pos

end SimplexMeasureAndJacobian

section FirstReturnInducedMap

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Real matrix of a combinatorial Rauzy path `γ` at `π`. -/
noncomputable def rvPathMatReal (γ : List Bool) (π : PermPair 𝒜) : Matrix 𝒜 𝒜 ℝ :=
  (fvPathMat γ π).map (Int.cast : ℤ → ℝ)

lemma rvPathMatReal_def (γ : List Bool) (π : PermPair 𝒜) :
    rvPathMatReal γ π = (fvPathMat γ π).map (Int.cast : ℤ → ℝ) := rfl

lemma rvPathMatReal_entry_nonneg (γ : List Bool) (π : PermPair 𝒜) (i j : 𝒜) :
    0 ≤ rvPathMatReal γ π i j := by
  rw [rvPathMatReal_def, Matrix.map_apply]
  exact_mod_cast rvPathMat_entry_nonneg γ π i j

lemma rvPathMatReal_append (γ₁ γ₂ : List Bool) (π : PermPair 𝒜) :
    rvPathMatReal (γ₁ ++ γ₂) π =
      rvPathMatReal γ₁ π * rvPathMatReal γ₂ (fvPathPerm γ₁ π) := by
  rw [rvPathMatReal_def, fvPathMat_append]
  ext i j
  simp [rvPathMatReal_def, Matrix.mul_apply]

lemma det_rvPathMatReal [DecidableEq 𝒜] {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    (rvPathMatReal γ π).det = 1 := by
  have h1 : (rvPathMatReal γ π).det = ((fvPathMat γ π).det : ℝ) := by
    simpa [rvPathMatReal_def] using (RingHom.map_det (Int.castRingHom ℝ) (fvPathMat γ π)).symm
  rw [h1, det_fvPathMat hπ hm γ, Int.cast_one]

/-- Inverse of the real Rauzy path matrix `rvPathMatReal γ π` (using canonical classical
decidable equality on `𝒜` so all callers share the exact same inverse definition). -/
noncomputable def rvPathMatRealInv (γ : List Bool) (π : PermPair 𝒜) : Matrix 𝒜 𝒜 ℝ :=
  let := Classical.typeDecidableEq 𝒜
  (rvPathMatReal γ π)⁻¹

lemma rvPathMatRealInv_eq [DecidableEq 𝒜] (γ : List Bool) (π : PermPair 𝒜) :
    rvPathMatRealInv γ π = (rvPathMatReal γ π)⁻¹ := by
  dsimp only [rvPathMatRealInv]
  congr!

lemma rvPathMatRealInv_mul [DecidableEq 𝒜] {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    rvPathMatRealInv γ π * rvPathMatReal γ π = 1 := by
  rw [rvPathMatRealInv_eq]
  exact Matrix.nonsing_inv_mul _ (by rw [det_rvPathMatReal hπ hm γ]; exact isUnit_one)

lemma rvPathMatReal_mul_inv [DecidableEq 𝒜] {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    rvPathMatReal γ π * rvPathMatRealInv γ π = 1 := by
  rw [rvPathMatRealInv_eq]
  exact Matrix.mul_nonsing_inv _ (by rw [det_rvPathMatReal hπ hm γ]; exact isUnit_one)

lemma rvPathMatRealInv_mulVec {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) (x : 𝒜 → ℝ) :
    rvPathMatRealInv γ π *ᵥ (rvPathMatReal γ π *ᵥ x) = x := by
  classical
  rw [Matrix.mulVec_mulVec, rvPathMatRealInv_mul hπ hm γ, Matrix.one_mulVec]

/-- Simplex cylinder `Δ(γ) = Δ ∩ rvCylinder π γ`. -/
noncomputable def rvSimplexCyl (π : PermPair 𝒜) (γ : List Bool) : Set (𝒜 → ℝ) :=
  rvSimplex 𝒜 ∩ rvCylinder π γ

lemma rvSimplexCyl_def (π : PermPair 𝒜) (γ : List Bool) :
    rvSimplexCyl π γ = rvSimplex 𝒜 ∩ rvCylinder π γ := rfl

lemma measurableSet_rvSimplexCyl {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    MeasurableSet (rvSimplexCyl π γ) :=
  measurableSet_rvSimplex.inter (rvCylinder_measurableSet hπ hm γ)

lemma rvConeOver_rvSimplexCyl {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    rvConeOver (rvSimplexCyl π γ) = rvCylinder π γ := by
  ext x
  constructor
  · rintro ⟨⟨_, ⟨y, hypos, hproj⟩⟩, hxpos⟩
    have hxt : 0 < ietTotalLength x := ietTotalLength_pos_of_pos hxpos
    refine ⟨ietTotalLength x • y, fun α ↦ mul_pos hxt (hypos α), ?_⟩
    dsimp only at hproj ⊢
    rw [Matrix.mulVec_smul, hproj, rvProj_def, smul_smul, mul_inv_cancel₀ hxt.ne', one_smul]
  · rintro ⟨y, hypos, rfl⟩
    have hxpos : IsPosLengthVec ((fvPathMat γ π).map (Int.cast : ℤ → ℝ) *ᵥ y) :=
      (rvIter_of_mulVec_rvPathMat hπ hm γ hypos).1
    have hxt : 0 < ietTotalLength ((fvPathMat γ π).map (Int.cast : ℤ → ℝ) *ᵥ y) :=
      ietTotalLength_pos_of_pos hxpos
    refine ⟨⟨rvProj_mem_rvSimplex hxpos, ?_⟩, hxpos⟩
    refine ⟨(ietTotalLength ((fvPathMat γ π).map (Int.cast : ℤ → ℝ) *ᵥ y))⁻¹ • y,
      fun α ↦ mul_pos (inv_pos.mpr hxt) (hypos α), ?_⟩
    dsimp only
    rw [Matrix.mulVec_smul, rvProj_def]

lemma rvSimplexMeasure_rvSimplexCyl {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    rvSimplexMeasure 𝒜 (rvSimplexCyl π γ) = ENNReal.ofReal (rvCylWeight π γ) := by
  rw [rvSimplexMeasure_apply (measurableSet_rvSimplexCyl hπ hm γ),
    rvConeOver_rvSimplexCyl hπ hm γ, rvConeMeasure_rvCylinder hπ hm γ]

lemma rvSimplexMeasure_univ {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) :
    rvSimplexMeasure 𝒜 Set.univ = 1 := by
  classical
  rw [rvSimplexMeasure_apply MeasurableSet.univ]
  have hcone : rvConeOver (Set.univ : Set (𝒜 → ℝ)) = rvCylinder π [] := by
    ext x
    simp only [mem_rvConeOver_iff, Set.mem_univ, true_and, rvCylinder_def, Set.mem_image,
      Set.mem_ofPred_eq]
    have h1 : (fvPathMat ([] : List Bool) π).map (Int.cast : ℤ → ℝ) = 1 := by
      rw [fvPathMat_nil]; ext i j; simp [Matrix.one_apply]
    rw [h1]; simp
  rw [hcone, rvConeMeasure_rvCylinder hπ hm [], rvCylWeight_nil, ENNReal.ofReal_one]

/-- Normalized reference probability measure `μ₀` on the base simplex cylinder `Δ₀ = Δ(γ₀)`. -/
noncomputable def rvRefMeasure (π : PermPair 𝒜) (γ₀ : List Bool) : Measure (𝒜 → ℝ) :=
  (rvSimplexMeasure 𝒜 (rvSimplexCyl π γ₀))⁻¹ •
    (rvSimplexMeasure 𝒜).restrict (rvSimplexCyl π γ₀)

lemma rvRefMeasure_def (π : PermPair 𝒜) (γ₀ : List Bool) :
    rvRefMeasure π γ₀ =
      (rvSimplexMeasure 𝒜 (rvSimplexCyl π γ₀))⁻¹ •
        (rvSimplexMeasure 𝒜).restrict (rvSimplexCyl π γ₀) := rfl

lemma isProbabilityMeasure_rvRefMeasure {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ₀ : List Bool) :
    IsProbabilityMeasure (rvRefMeasure π γ₀) := by
  refine ⟨?_⟩
  rw [rvRefMeasure_def, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    rvSimplexMeasure_rvSimplexCyl hπ hm γ₀]
  have hpos : 0 < rvCylWeight π γ₀ := rvCylWeight_pos hπ hm γ₀
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- A word `η` is a *first-return word* to `(π, γ₀)` if it starts with `γ₀`, returns to `π`, and
has no earlier return to `(π, γ₀)` inside `η ++ γ₀`. -/
def IsFirstReturnWord (π : PermPair 𝒜) (γ₀ η : List Bool) : Prop :=
  γ₀ <+: η ∧ fvPathPerm η π = π ∧
    ∀ k : ℕ, 1 ≤ k → k < η.length →
      ¬ (fvPathPerm (η.take k) π = π ∧ ((η ++ γ₀).drop k).take γ₀.length = γ₀)

lemma isFirstReturnWord_iff {π : PermPair 𝒜} {γ₀ η : List Bool} :
    IsFirstReturnWord π γ₀ η ↔
      γ₀ <+: η ∧ fvPathPerm η π = π ∧
        ∀ k : ℕ, 1 ≤ k → k < η.length →
          ¬ (fvPathPerm (η.take k) π = π ∧ ((η ++ γ₀).drop k).take γ₀.length = γ₀) := Iff.rfl

lemma isFirstReturnWord_self {π : PermPair 𝒜} {γ₀ : List Bool}
    (hunb : IsUnbordered γ₀) (hperm : fvPathPerm γ₀ π = π) :
    IsFirstReturnWord π γ₀ γ₀ := by
  refine ⟨List.prefix_refl γ₀, hperm, fun k hk1 hklt ⟨_, hdrop⟩ ↦ ?_⟩
  apply hunb.2 k hk1 hklt
  have htake := congrArg (List.take (γ₀.length - k)) hdrop
  rw [List.take_take, min_eq_left (by omega)] at htake
  have h1 : (((γ₀ ++ γ₀).drop k).take (γ₀.length - k)) = γ₀.drop k := by
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp)]
    simp
  rw [h1] at htake
  exact htake

lemma rvSimplexCyl_append_eq_projAction {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ η : List Bool}
    (hperm : fvPathPerm η π = π) :
    rvSimplexCyl π (η ++ γ₀) =
      rvProjAction (rvPathMatReal η π) '' rvSimplexCyl π γ₀ := by
  classical
  have hnn : ∀ i j, 0 ≤ rvPathMatReal η π i j := rvPathMatReal_entry_nonneg η π
  have hdet : (rvPathMatReal η π).det ≠ 0 := by
    rw [det_rvPathMatReal hπ hm η]; exact one_ne_zero
  ext x
  constructor
  · rintro ⟨hxΔ, ⟨y, hypos, rfl⟩⟩
    have hmat : (fvPathMat (η ++ γ₀) π).map (Int.cast : ℤ → ℝ) =
        rvPathMatReal η π * rvPathMatReal γ₀ π := by
      have h1 := rvPathMatReal_append η γ₀ π
      rw [hperm] at h1
      exact h1
    have hBy_pos : IsPosLengthVec (rvPathMatReal γ₀ π *ᵥ y) :=
      (rvIter_of_mulVec_rvPathMat hπ hm γ₀ hypos).1
    let z : 𝒜 → ℝ := rvProj (rvPathMatReal γ₀ π *ᵥ y)
    have hz_mem : z ∈ rvSimplexCyl π γ₀ := by
      refine ⟨rvProj_mem_rvSimplex hBy_pos, ?_⟩
      have htot := ietTotalLength_pos_of_pos hBy_pos
      refine ⟨(ietTotalLength (rvPathMatReal γ₀ π *ᵥ y))⁻¹ • y,
        fun α ↦ mul_pos (inv_pos.mpr htot) (hypos α), ?_⟩
      dsimp only
      rw [Matrix.mulVec_smul]; rfl
    refine ⟨z, hz_mem, ?_⟩
    have htot := ietTotalLength_pos_of_pos hBy_pos
    rw [rvProjAction_def]
    dsimp only [z]
    rw [rvProj_def (rvPathMatReal γ₀ π *ᵥ y), Matrix.mulVec_smul,
      rvProj_smul (inv_pos.mpr htot), Matrix.mulVec_mulVec, ← hmat]
    exact rvProj_eq_self hxΔ
  · rintro ⟨z, ⟨hzΔ, ⟨y, hypos, hzy⟩⟩, rfl⟩
    have hAz_pos : IsPosLengthVec (rvPathMatReal η π *ᵥ z) :=
      isPosLengthVec_mulVec_of_nonneg_det_ne_zero hnn hdet hzΔ.1
    refine ⟨rvProj_mem_rvSimplex hAz_pos, ?_⟩
    have htot := ietTotalLength_pos_of_pos hAz_pos
    have hmat : (fvPathMat (η ++ γ₀) π).map (Int.cast : ℤ → ℝ) =
        rvPathMatReal η π * rvPathMatReal γ₀ π := by
      have h1 := rvPathMatReal_append η γ₀ π
      rw [hperm] at h1
      exact h1
    refine ⟨(ietTotalLength (rvPathMatReal η π *ᵥ z))⁻¹ • y,
      fun α ↦ mul_pos (inv_pos.mpr htot) (hypos α), ?_⟩
    dsimp only at hzy ⊢
    rw [hmat, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      show rvPathMatReal γ₀ π *ᵥ y = z from hzy, rvProjAction_def, rvProj_def]

lemma rvSimplexCyl_firstReturn_disjoint {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ η₁ η₂ : List Bool} (hγ₀_ne : γ₀ ≠ [])
    (h₁ : IsFirstReturnWord π γ₀ η₁) (h₂ : IsFirstReturnWord π γ₀ η₂) (hne : η₁ ≠ η₂) :
    Disjoint (rvSimplexCyl π (η₁ ++ γ₀)) (rvSimplexCyl π (η₂ ++ γ₀)) := by
  have hnot_pre : ∀ {a b : List Bool}, IsFirstReturnWord π γ₀ a → IsFirstReturnWord π γ₀ b →
      a ≠ b → ¬ (a ++ γ₀) <+: (b ++ γ₀) := by
    intro a b ha hb hab ⟨s, hs⟩
    have hlen_le : a.length ≤ b.length := by
      have h1 := congrArg List.length hs
      simp only [List.length_append] at h1; omega
    rcases Nat.eq_or_lt_of_le hlen_le with heq | hlt
    · apply hab
      have h1 := congrArg (List.take a.length) hs
      rw [List.append_assoc, List.take_left, List.take_append_of_le_length (by omega),
        heq, List.take_length] at h1
      exact h1
    · have ha_len : 1 ≤ a.length := by
        have h1 : γ₀.length ≤ a.length := ha.1.length_le
        have h2 : 0 < γ₀.length := List.length_pos_of_ne_nil hγ₀_ne
        omega
      have htake : b.take a.length = a := by
        have h1 := congrArg (List.take a.length) hs
        rw [List.append_assoc, List.take_left,
          List.take_append_of_le_length (by omega)] at h1
        exact h1.symm
      have hdrop : ((b ++ γ₀).drop a.length).take γ₀.length = γ₀ := by
        rw [← hs, List.append_assoc, List.drop_left, List.take_left]
      exact hb.2.2 a.length ha_len hlt ⟨by rw [htake, ha.2.1], hdrop⟩
  have hdisj := rvCylinder_disjoint_of_not_prefix hπ hm
    (hnot_pre h₁ h₂ hne) (hnot_pre h₂ h₁ hne.symm)
  exact hdisj.mono Set.inter_subset_right Set.inter_subset_right

/-- For an infinitely Rauzy–Veech inducible vector `ℓ` returning to `π` at step `n`, landing in
`rvCylinder π γ₀` at step `n` is equivalent to `rvOrbitWord π ℓ (n + γ₀.length) =
rvOrbitWord π ℓ n ++ γ₀`. -/
lemma mem_rvCylinder_lenIter_iff_orbitWord {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hinf : IsInfinitelyRauzyInducible π ℓ)
    {n : ℕ} (hret : rauzyVeechPermIter n π ℓ = π) (γ₀ : List Bool) :
    rauzyVeechLenIter n π ℓ ∈ rvCylinder π γ₀ ↔
      rvOrbitWord π ℓ (n + γ₀.length) = rvOrbitWord π ℓ n ++ γ₀ := by
  classical
  constructor
  · rintro ⟨z, hzpos, hz⟩
    dsimp only at hz
    have hcoc := hinf.cocycle_mulVec_lenIter_of_le hπ hm (Nat.zero_le n)
    simp only [rauzyVeechLenIter_zero] at hcoc
    rw [← (rvOrbitWord_perm_mat hinf n).2, ← hz] at hcoc
    have hmat : rvPathMatReal (rvOrbitWord π ℓ n ++ γ₀) π =
        rvPathMatReal (rvOrbitWord π ℓ n) π * rvPathMatReal γ₀ π := by
      rw [rvPathMatReal_append, (rvOrbitWord_perm_mat hinf n).1, hret]
    have hℓ_eq : ℓ = (fvPathMat (rvOrbitWord π ℓ n ++ γ₀) π).map (Int.cast : ℤ → ℝ) *ᵥ z := by
      change ℓ = rvPathMatReal (rvOrbitWord π ℓ n ++ γ₀) π *ᵥ z
      rw [hmat, ← Matrix.mulVec_mulVec]
      exact hcoc.symm
    have hw := (rvIter_of_mulVec_rvPathMat hπ hm (rvOrbitWord π ℓ n ++ γ₀) hzpos).2.2.2.2
    rw [← hℓ_eq, List.length_append, rvOrbitWord_length] at hw
    exact hw
  · intro hword
    have hcoc1 := hinf.cocycle_mulVec_lenIter_of_le hπ hm (Nat.zero_le n)
    have hcoc2 := hinf.cocycle_mulVec_lenIter_of_le hπ hm (Nat.zero_le (n + γ₀.length))
    simp only [rauzyVeechLenIter_zero] at hcoc1 hcoc2
    rw [← (rvOrbitWord_perm_mat hinf n).2] at hcoc1
    rw [← (rvOrbitWord_perm_mat hinf (n + γ₀.length)).2, hword] at hcoc2
    have hmat : (fvPathMat (rvOrbitWord π ℓ n ++ γ₀) π).map (Int.cast : ℤ → ℝ) =
        rvPathMatReal (rvOrbitWord π ℓ n) π * rvPathMatReal γ₀ π := by
      have h1 := rvPathMatReal_append (rvOrbitWord π ℓ n) γ₀ π
      rw [(rvOrbitWord_perm_mat hinf n).1, hret] at h1
      exact h1
    rw [hmat, ← Matrix.mulVec_mulVec] at hcoc2
    set A := rvPathMatReal (rvOrbitWord π ℓ n) π
    have hdet : A.det = 1 := det_rvPathMatReal hπ hm _
    have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (by rw [hdet]; exact isUnit_one)
    have heq := congrArg (A⁻¹ *ᵥ ·) (hcoc1.trans hcoc2.symm)
    have hlen : rauzyVeechLenIter n π ℓ =
        (fvPathMat γ₀ π).map (Int.cast : ℤ → ℝ) *ᵥ
          rauzyVeechLenIter (n + γ₀.length) π ℓ := by
      change A⁻¹ *ᵥ (A *ᵥ rauzyVeechLenIter n π ℓ) =
        A⁻¹ *ᵥ (A *ᵥ (rvPathMatReal γ₀ π *ᵥ rauzyVeechLenIter (n + γ₀.length) π ℓ)) at heq
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
        Matrix.one_mulVec] at heq
      exact heq
    exact ⟨rauzyVeechLenIter (n + γ₀.length) π ℓ,
      hinf.isPosLengthVec hπ hm (n + γ₀.length), hlen.symm⟩

/-- Almost every point of `Δ₀ = rvSimplexCyl π γ₀` (for unbordered `γ₀`) lies in a unique
first-return branch `rvSimplexCyl π (η ++ γ₀)`. -/
theorem ae_exists_firstReturnWord_rvSimplexCyl {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hunb : IsUnbordered γ₀) :
    rvSimplexMeasure 𝒜 (rvSimplexCyl π γ₀ \
      ⋃ η ∈ {η : List Bool | IsFirstReturnWord π γ₀ η}, rvSimplexCyl π (η ++ γ₀)) = 0 := by
  classical
  let Good : Set (𝒜 → ℝ) :=
    ⋃ η ∈ {η : List Bool | IsFirstReturnWord π γ₀ η}, rvSimplexCyl π (η ++ γ₀)
  have hGood_meas : MeasurableSet Good :=
    MeasurableSet.biUnion (Set.to_countable _) fun η _ ↦
      measurableSet_rvSimplexCyl hπ hm (η ++ γ₀)
  have hDiff_meas : MeasurableSet (rvSimplexCyl π γ₀ \ Good) :=
    (measurableSet_rvSimplexCyl hπ hm γ₀).diff hGood_meas
  rw [rvSimplexMeasure_apply hDiff_meas]
  have hae : ∀ᵐ x ∂(rvConeMeasure 𝒜),
      IsInfinitelyRauzyInducible π x ∧
      ∀ N : ℕ, ∃ n ≥ N, rauzyVeechPermIter n π x = π ∧
        rauzyVeechLenIter n π x ∈ rvCylinder π γ₀ :=
    (ae_isInfinitelyRauzyInducible_rvConeMeasure hπ hm).and
      (ae_infinitely_often_rvCylinder hπ hm γ₀)
  rw [ae_iff] at hae
  refine measure_mono_null ?_ hae
  intro x hx
  simp only [Set.mem_ofPred_eq]
  rintro ⟨hinf, hret_io⟩
  have hxΔ₀ : rvProj x ∈ rvSimplexCyl π γ₀ := hx.1.1
  have hxnot : rvProj x ∉ Good := hx.1.2
  have hx_cyl : x ∈ rvCylinder π γ₀ := by
    rw [← rvConeOver_rvSimplexCyl hπ hm γ₀]
    exact ⟨hxΔ₀, hx.2⟩
  have hword0 : rvOrbitWord π x γ₀.length = γ₀ := by
    obtain ⟨y, hypos, rfl⟩ := hx_cyl
    exact (rvIter_of_mulVec_rvPathMat hπ hm γ₀ hypos).2.2.2.2
  have hex : ∃ n : ℕ, 1 ≤ n ∧ rauzyVeechPermIter n π x = π ∧
      rauzyVeechLenIter n π x ∈ rvCylinder π γ₀ := hret_io 1
  let n₀ : ℕ := Nat.find hex
  have hn₀_spec : 1 ≤ n₀ ∧ rauzyVeechPermIter n₀ π x = π ∧
      rauzyVeechLenIter n₀ π x ∈ rvCylinder π γ₀ := Nat.find_spec hex
  have hn₀_min : ∀ k < n₀, ¬ (1 ≤ k ∧ rauzyVeechPermIter k π x = π ∧
      rauzyVeechLenIter k π x ∈ rvCylinder π γ₀) := fun k hk ↦ Nat.find_min hex hk
  let η : List Bool := rvOrbitWord π x n₀
  have hη_len : η.length = n₀ := rvOrbitWord_length π x n₀
  have hη_perm : fvPathPerm η π = π := by
    rw [(rvOrbitWord_perm_mat hinf n₀).1, hn₀_spec.2.1]
  have hword_full : rvOrbitWord π x (n₀ + γ₀.length) = η ++ γ₀ :=
    (mem_rvCylinder_lenIter_iff_orbitWord hπ hm hinf hn₀_spec.2.1 γ₀).mp hn₀_spec.2.2
  have hge_len : γ₀.length ≤ n₀ := by
    by_contra hlt
    push Not at hlt
    apply hunb.2 n₀ hn₀_spec.1 hlt
    have htake1 : (rvOrbitWord π x (n₀ + γ₀.length)).take γ₀.length = γ₀ := by
      rw [rvOrbitWord_take π x (by omega), hword0]
    rw [hword_full] at htake1
    have hdrop := congrArg (List.drop n₀) htake1
    have hlhs : ((η ++ γ₀).take γ₀.length).drop n₀ = γ₀.take (γ₀.length - n₀) := by
      rw [List.drop_take, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega : η.length ≤ n₀), List.nil_append]
    rw [hlhs] at hdrop
    exact hdrop.symm
  have hpre : γ₀ <+: η := by
    have htake : η.take γ₀.length = γ₀ := by
      dsimp only [η]
      rw [rvOrbitWord_take π x hge_len, hword0]
    exact ⟨η.drop γ₀.length, by simpa [htake] using List.take_append_drop γ₀.length η⟩
  have hfr : IsFirstReturnWord π γ₀ η := by
    refine ⟨hpre, hη_perm, fun k hk1 hklt ⟨hkperm, hkdrop⟩ ↦ ?_⟩
    rw [hη_len] at hklt
    have htake_k : η.take k = rvOrbitWord π x k := rvOrbitWord_take π x hklt.le
    have hperm_k : rauzyVeechPermIter k π x = π := by
      rw [← (rvOrbitWord_perm_mat hinf k).1, ← htake_k, hkperm]
    have hword_k : rvOrbitWord π x (k + γ₀.length) = rvOrbitWord π x k ++ γ₀ := by
      have h1 : rvOrbitWord π x (k + γ₀.length) =
          (rvOrbitWord π x (n₀ + γ₀.length)).take (k + γ₀.length) :=
        (rvOrbitWord_take π x (by omega)).symm
      rw [h1, hword_full, List.take_add, List.take_append_of_le_length (by omega),
        htake_k, hkdrop]
    have hcyl_k : rauzyVeechLenIter k π x ∈ rvCylinder π γ₀ :=
      (mem_rvCylinder_lenIter_iff_orbitWord hπ hm hinf hperm_k γ₀).mpr hword_k
    exact hn₀_min k hklt ⟨hk1, hperm_k, hcyl_k⟩
  apply hxnot
  refine Set.mem_iUnion₂.mpr ⟨η, hfr, rvProj_mem_rvSimplex hx.2, ?_⟩
  have hx_in : x ∈ rvCylinder π (η ++ γ₀) := by
    have h1 := mem_rvCylinder_rvOrbitWord hπ hm hinf (n₀ + γ₀.length)
    rwa [hword_full] at h1
  rw [← rvConeOver_rvSimplexCyl hπ hm (η ++ γ₀)] at hx_in
  exact hx_in.1.2

/-- First-return word `η(x)` associated to `x ∈ Δ₀` (defaults to `γ₀` outside the full-measure
union of first-return branches). -/
noncomputable def rvInducedWord (π : PermPair 𝒜) (γ₀ : List Bool) (x : 𝒜 → ℝ) : List Bool :=
  let := Classical.propDecidable
  if h : ∃ η : List Bool, IsFirstReturnWord π γ₀ η ∧ x ∈ rvSimplexCyl π (η ++ γ₀) then
    Classical.choose h
  else γ₀

/-- Induced first-return map `F : Δ₀ → Δ₀` sending `x ∈ Δ(η ++ γ₀)` to `rvProj (B_η⁻¹ *ᵥ x)`. -/
noncomputable def rvInducedMap (π : PermPair 𝒜) (γ₀ : List Bool) (x : 𝒜 → ℝ) : 𝒜 → ℝ :=
  let := Classical.propDecidable
  if h : ∃ η : List Bool, IsFirstReturnWord π γ₀ η ∧ x ∈ rvSimplexCyl π (η ++ γ₀) then
    rvProjAction (rvPathMatRealInv (Classical.choose h) π) x
  else x

/-- Teichmüller roof time `t_F(x) = log |B_{η(x)} (F x)|` for the induced first-return map. -/
noncomputable def rvInducedRoof (π : PermPair 𝒜) (γ₀ : List Bool) (x : 𝒜 → ℝ) : ℝ :=
  Real.log (ietTotalLength (rvPathMatReal (rvInducedWord π γ₀ x) π *ᵥ rvInducedMap π γ₀ x))

lemma rvInducedRoof_def (π : PermPair 𝒜) (γ₀ : List Bool) (x : 𝒜 → ℝ) :
    rvInducedRoof π γ₀ x =
      Real.log (ietTotalLength (rvPathMatReal (rvInducedWord π γ₀ x) π *ᵥ
        rvInducedMap π γ₀ x)) :=
  rfl

lemma rvInducedWord_of_mem {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ η : List Bool} (hγ₀_ne : γ₀ ≠ [])
    (hη : IsFirstReturnWord π γ₀ η) {x : 𝒜 → ℝ} (hx : x ∈ rvSimplexCyl π (η ++ γ₀)) :
    rvInducedWord π γ₀ x = η := by
  classical
  have hex : ∃ η' : List Bool, IsFirstReturnWord π γ₀ η' ∧ x ∈ rvSimplexCyl π (η' ++ γ₀) :=
    ⟨η, hη, hx⟩
  simp only [rvInducedWord, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  by_contra hne
  exact Set.disjoint_left.mp
    (rvSimplexCyl_firstReturn_disjoint hπ hm hγ₀_ne hspec.1 hη hne) hspec.2 hx

lemma rvInducedMap_projAction {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ η : List Bool} (hγ₀_ne : γ₀ ≠ [])
    (hη : IsFirstReturnWord π γ₀ η) {y : 𝒜 → ℝ} (hy : y ∈ rvSimplexCyl π γ₀) :
    rvInducedMap π γ₀ (rvProjAction (rvPathMatReal η π) y) = y ∧
    rvInducedWord π γ₀ (rvProjAction (rvPathMatReal η π) y) = η := by
  classical
  have hx : rvProjAction (rvPathMatReal η π) y ∈ rvSimplexCyl π (η ++ γ₀) := by
    rw [rvSimplexCyl_append_eq_projAction hπ hm hη.2.1]
    exact ⟨y, hy, rfl⟩
  have hword : rvInducedWord π γ₀ (rvProjAction (rvPathMatReal η π) y) = η :=
    rvInducedWord_of_mem hπ hm hγ₀_ne hη hx
  have hex : ∃ η' : List Bool, IsFirstReturnWord π γ₀ η' ∧
      rvProjAction (rvPathMatReal η π) y ∈ rvSimplexCyl π (η' ++ γ₀) := ⟨η, hη, hx⟩
  have hch : Classical.choose hex = η := by
    have h1 := hword
    simp only [rvInducedWord, hex, ↓reduceDIte] at h1
    exact h1
  refine ⟨?_, hword⟩
  simp only [rvInducedMap, hex, ↓reduceDIte, hch]
  have hnn := rvPathMatReal_entry_nonneg η π
  have hdet : (rvPathMatReal η π).det = 1 := det_rvPathMatReal hπ hm η
  have hAy_pos : IsPosLengthVec (rvPathMatReal η π *ᵥ y) :=
    isPosLengthVec_mulVec_of_nonneg_det_ne_zero hnn (by rw [hdet]; exact one_ne_zero) hy.1.1
  have htot := ietTotalLength_pos_of_pos hAy_pos
  have hinv : rvPathMatRealInv η π * rvPathMatReal η π = 1 := rvPathMatRealInv_mul hπ hm η
  rw [rvProjAction_def, rvProjAction_def, rvProj_def (rvPathMatReal η π *ᵥ y), Matrix.mulVec_smul,
    rvProj_smul (inv_pos.mpr htot), Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  exact rvProj_eq_self hy.1

lemma rvInducedRoof_projAction {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ η : List Bool} (hγ₀_ne : γ₀ ≠ [])
    (hη : IsFirstReturnWord π γ₀ η) {y : 𝒜 → ℝ} (hy : y ∈ rvSimplexCyl π γ₀) :
    rvInducedRoof π γ₀ (rvProjAction (rvPathMatReal η π) y) =
      Real.log (ietTotalLength (rvPathMatReal η π *ᵥ y)) := by
  obtain ⟨hF, hW⟩ := rvInducedMap_projAction hπ hm hγ₀_ne hη hy
  rw [rvInducedRoof_def, hW, hF]

lemma rvInducedMap_eq_proj_lenIter {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ η : List Bool} (hγ₀_ne : γ₀ ≠ [])
    (hη : IsFirstReturnWord π γ₀ η) {x : 𝒜 → ℝ} (hx : x ∈ rvSimplexCyl π (η ++ γ₀)) :
    rvInducedMap π γ₀ x = rvProj (rauzyVeechLenIter η.length π x) ∧
    rvInducedRoof π γ₀ x =
      Real.log (ietTotalLength x / ietTotalLength (rauzyVeechLenIter η.length π x)) := by
  classical
  have hx_img : x ∈ rvProjAction (rvPathMatReal η π) '' rvSimplexCyl π γ₀ := by
    rwa [← rvSimplexCyl_append_eq_projAction hπ hm hη.2.1]
  obtain ⟨y, hy, rfl⟩ := hx_img
  obtain ⟨hF, hW⟩ := rvInducedMap_projAction hπ hm hγ₀_ne hη hy
  have hnn := rvPathMatReal_entry_nonneg η π
  have hdet : (rvPathMatReal η π).det = 1 := det_rvPathMatReal hπ hm η
  have hAy_pos : IsPosLengthVec (rvPathMatReal η π *ᵥ y) :=
    isPosLengthVec_mulVec_of_nonneg_det_ne_zero hnn (by rw [hdet]; exact one_ne_zero) hy.1.1
  have htot := ietTotalLength_pos_of_pos hAy_pos
  have hlen_eq : rauzyVeechLenIter η.length π (rvProjAction (rvPathMatReal η π) y) =
      (ietTotalLength (rvPathMatReal η π *ᵥ y))⁻¹ • y := by
    have hmul : rvProjAction (rvPathMatReal η π) y =
        (fvPathMat η π).map (Int.cast : ℤ → ℝ) *ᵥ
          ((ietTotalLength (rvPathMatReal η π *ᵥ y))⁻¹ • y) := by
      rw [rvProjAction_def, rvProj_def, Matrix.mulVec_smul]; rfl
    rw [hmul]
    exact (rvIter_of_mulVec_rvPathMat hπ hm η
      (fun α ↦ mul_pos (inv_pos.mpr htot) (hy.1.1 α))).2.2.1
  refine ⟨?_, ?_⟩
  · rw [hF, hlen_eq, rvProj_smul (inv_pos.mpr htot), rvProj_eq_self hy.1]
  · rw [rvInducedRoof, hW, hF, hlen_eq, ietTotalLength_smul, hy.1.2, mul_one,
      rvProjAction_def, (rvProj_mem_rvSimplex hAy_pos).2, div_inv_eq_mul, one_mul]

lemma measurable_rvInducedMap {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_ne : γ₀ ≠ []) :
    Measurable (rvInducedMap π γ₀) := by
  classical
  intro S hS
  let U : Set (𝒜 → ℝ) :=
    ⋃ η ∈ {η : List Bool | IsFirstReturnWord π γ₀ η}, rvSimplexCyl π (η ++ γ₀)
  have hU : MeasurableSet U :=
    MeasurableSet.biUnion (Set.to_countable _) fun η _ ↦
      measurableSet_rvSimplexCyl hπ hm (η ++ γ₀)
  have hsplit : rvInducedMap π γ₀ ⁻¹' S =
      (⋃ η ∈ {η : List Bool | IsFirstReturnWord π γ₀ η},
        rvSimplexCyl π (η ++ γ₀) ∩
          rvProjAction (rvPathMatRealInv η π) ⁻¹' S) ∪ (Uᶜ ∩ S) := by
    ext x
    by_cases hxU : x ∈ U
    · obtain ⟨η, hη, hxη⟩ := Set.mem_iUnion₂.mp hxU
      have hF : rvInducedMap π γ₀ x = rvProjAction (rvPathMatRealInv η π) x := by
        have hex : ∃ η', IsFirstReturnWord π γ₀ η' ∧ x ∈ rvSimplexCyl π (η' ++ γ₀) :=
          ⟨η, hη, hxη⟩
        have hch : Classical.choose hex = η := by
          have h1 := rvInducedWord_of_mem hπ hm hγ₀_ne hη hxη
          simp only [rvInducedWord, hex, ↓reduceDIte] at h1; exact h1
        simp only [rvInducedMap, hex, ↓reduceDIte, hch]
      simp only [Set.mem_preimage, hF, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_compl_iff, hxU, not_true_eq_false, false_and, or_false]
      constructor
      · intro hxS; exact ⟨η, hη, hxη, hxS⟩
      · rintro ⟨η', hη', hxη', hxS⟩
        have heq : η' = η := by
          by_contra hne
          exact Set.disjoint_left.mp
            (rvSimplexCyl_firstReturn_disjoint hπ hm hγ₀_ne hη' hη hne) hxη' hxη
        rwa [heq] at hxS
    · have hnot : ¬ ∃ η', IsFirstReturnWord π γ₀ η' ∧ x ∈ rvSimplexCyl π (η' ++ γ₀) :=
        fun ⟨η, hη, hxη⟩ ↦ hxU (Set.mem_iUnion₂.mpr ⟨η, hη, hxη⟩)
      have hF : rvInducedMap π γ₀ x = x := by simp only [rvInducedMap, hnot, ↓reduceDIte]
      simp only [Set.mem_preimage, hF, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_compl_iff, hxU, not_false_eq_true, true_and]
      exact ⟨fun hxS ↦ Or.inr hxS,
        fun h ↦ h.elim (fun ⟨η, hη, hxη, _⟩ ↦ (hnot ⟨η, hη, hxη⟩).elim) id⟩
  rw [hsplit]
  refine (MeasurableSet.biUnion (Set.to_countable _) fun η _ ↦ ?_).union (hU.compl.inter hS)
  have hact : Measurable (rvProjAction (rvPathMatRealInv η π)) :=
    measurable_rvProj.comp
      (Matrix.toLin' (rvPathMatRealInv η π)).continuous_of_finiteDimensional.measurable
  exact (measurableSet_rvSimplexCyl hπ hm (η ++ γ₀)).inter (hact hS)

lemma measurableSet_preimage_rvInducedWord {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_ne : γ₀ ≠ []) (S : Set (List Bool)) :
    MeasurableSet (rvInducedWord π γ₀ ⁻¹' S) := by
  classical
  let U : Set (𝒜 → ℝ) :=
    ⋃ η ∈ {η : List Bool | IsFirstReturnWord π γ₀ η}, rvSimplexCyl π (η ++ γ₀)
  have hU : MeasurableSet U :=
    MeasurableSet.biUnion (Set.to_countable _) fun η _ ↦
      measurableSet_rvSimplexCyl hπ hm (η ++ γ₀)
  have hsplit : rvInducedWord π γ₀ ⁻¹' S =
      (⋃ η ∈ {η : List Bool | IsFirstReturnWord π γ₀ η ∧ η ∈ S}, rvSimplexCyl π (η ++ γ₀)) ∪
        if γ₀ ∈ S then Uᶜ else ∅ := by
    ext x
    by_cases hxU : x ∈ U
    · obtain ⟨η, hη, hxη⟩ := Set.mem_iUnion₂.mp hxU
      have hW : rvInducedWord π γ₀ x = η := rvInducedWord_of_mem hπ hm hγ₀_ne hη hxη
      simp only [Set.mem_preimage, hW, Set.mem_union, Set.mem_iUnion]
      constructor
      · intro hηS; exact Or.inl ⟨η, ⟨hη, hηS⟩, hxη⟩
      · rintro (⟨η', ⟨hη', hη'S⟩, hxη'⟩ | hcompl)
        · have heq : η' = η := by
            by_contra hne
            exact Set.disjoint_left.mp
              (rvSimplexCyl_firstReturn_disjoint hπ hm hγ₀_ne hη' hη hne) hxη' hxη
          rwa [← heq]
        · split_ifs at hcompl
          · exact (hcompl hxU).elim
          · exact hcompl.elim
    · have hnot : ¬ ∃ η', IsFirstReturnWord π γ₀ η' ∧ x ∈ rvSimplexCyl π (η' ++ γ₀) :=
        fun ⟨η, hη, hxη⟩ ↦ hxU (Set.mem_iUnion₂.mpr ⟨η, hη, hxη⟩)
      have hW : rvInducedWord π γ₀ x = γ₀ := by simp only [rvInducedWord, hnot, ↓reduceDIte]
      simp only [Set.mem_preimage, hW, Set.mem_union, Set.mem_iUnion]
      constructor
      · intro hγS; exact Or.inr (by simp [hγS, hxU])
      · rintro (⟨η', ⟨hη', _⟩, hxη'⟩ | hcompl)
        · exact (hnot ⟨η', hη', hxη'⟩).elim
        · by_contra hnotS
          simp [hnotS] at hcompl
  rw [hsplit]
  refine (MeasurableSet.biUnion (Set.to_countable _) fun η _ ↦
    measurableSet_rvSimplexCyl hπ hm (η ++ γ₀)).union ?_
  split_ifs
  · exact hU.compl
  · exact MeasurableSet.empty

lemma measurable_comp_rvInducedWord {β : Type*} [MeasurableSpace β] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_ne : γ₀ ≠ []) (f : List Bool → β) :
    Measurable (fun x ↦ f (rvInducedWord π γ₀ x)) :=
  fun S _ ↦ measurableSet_preimage_rvInducedWord hπ hm hγ₀_ne (f ⁻¹' S)

lemma measurable_rvInducedRoof {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_ne : γ₀ ≠ []) :
    Measurable (rvInducedRoof π γ₀) := by
  have hF : Measurable (rvInducedMap π γ₀) := measurable_rvInducedMap hπ hm hγ₀_ne
  have hmv : Measurable (fun x ↦ rvPathMatReal (rvInducedWord π γ₀ x) π *ᵥ
      rvInducedMap π γ₀ x) := by
    rw [measurable_pi_iff]
    intro i
    change Measurable fun x ↦ ∑ j : 𝒜, rvPathMatReal (rvInducedWord π γ₀ x) π i j *
      rvInducedMap π γ₀ x j
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_comp_rvInducedWord hπ hm hγ₀_ne (fun η ↦ rvPathMatReal η π i j)).mul
        ((measurable_pi_apply j).comp hF))
  exact Real.measurable_log.comp (continuous_ietTotalLength_vol.measurable.comp hmv)

end FirstReturnInducedMap

end Dynamics
