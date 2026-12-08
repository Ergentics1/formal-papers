module

public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.Entropy.DiscreteBits
public import PaperLib.InformationTheory.Entropy.Typicality
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Causal-State Discrete Memoryless Channels and Operational Block Codes

General discrete memoryless channels $p(y \mid x, s)$ with i.i.d.\ state $S \sim p_S$ observed
causally at the encoder: single-letter causal-state joint laws (`causalStateJointPMF`),
effective channel (`causalStateEffChannel`), base-$2$ information measures
(`causalMessageMutualInfoBits`, `causalJointInputStateMutualInfoBits`,
`causalCondStateMutualInfoBits`), the Kim--Sutivong--Cover state amplification region
(`InCausalAmpRegion`) and Merhav--Shamai state masking region (`InCausalMaskRegion`), operational
causal-state block codes (`CausalStateBlockCode`) with deterministic specialization
(`IsDeterministic`), and achievability predicates and diagonalization helpers.

## Main declarations

- `InformationTheory.IsDetCausalEncoder`, `InformationTheory.isDetCausalEncoder_def`,
  `InformationTheory.isDetCausalEncoder_iff`, `InformationTheory.causalStateJointPMF`,
  `InformationTheory.causalStateJointPMF_def`, `InformationTheory.causalStateJointPMF_apply`,
  `InformationTheory.map_fst_causalStateJointPMF`,
  `InformationTheory.map_aux_causalStateJointPMF`,
  `InformationTheory.causalStateEffChannel`, `InformationTheory.causalStateEffChannel_def`,
  `InformationTheory.causalStateEffChannel_apply`,
  `InformationTheory.causalStateOutputPMF`, `InformationTheory.causalStateOutputPMF_def`,
  `InformationTheory.causalStateOutputPMF_eq_channelOutputPMF`.
- `InformationTheory.causalMessageMutualInfoBits`,
  `InformationTheory.causalJointInputStateMutualInfoBits`,
  `InformationTheory.causalCondStateMutualInfoBits`,
  `InformationTheory.causalMessageMutualInfoBits_eq_channelMutualInfo`,
  `InformationTheory.causalJointInputStateMutualInfoBits_eq_add_cond`,
  `InformationTheory.causalJointInputStateMutualInfoBits_eq_add_of_isDetCausalEncoder`,
  `InformationTheory.causalMessageMutualInfoBits_le_jointInputState`,
  `InformationTheory.causalCondStateMutualInfoBits_le_stateEntropy`.
- `InformationTheory.InCausalAmpRegion`, `InformationTheory.inCausalAmpRegion_iff`,
  `InformationTheory.inCausalAmpRegion_equiv_aux_iff`,
  `InformationTheory.InCausalMaskRegion`, `InformationTheory.inCausalMaskRegion_iff`,
  `InformationTheory.inCausalMaskRegion_equiv_aux_iff`.
- `InformationTheory.statePrefix`, `InformationTheory.CausalStateBlockCode`,
  `InformationTheory.CausalStateBlockCode.IsDeterministic`,
  `InformationTheory.CausalStateBlockCode.isDeterministic_of_one`,
  `InformationTheory.CausalStateBlockCode.blockFullPMF`,
  `InformationTheory.CausalStateBlockCode.blockStateOutputPMF`,
  `InformationTheory.CausalStateBlockCode.blockAvgError`,
  `InformationTheory.CausalStateBlockCode.blockESUReduction`,
  `InformationTheory.IsCausalStateAmpAchievable`,
  `InformationTheory.IsDetCausalStateAmpAchievable`,
  `InformationTheory.IsCausalStateMaskAchievable`,
  `InformationTheory.IsDetCausalStateMaskAchievable`,
  `InformationTheory.isCausalStateAmpAchievable_of_eps`,
  `InformationTheory.isDetCausalStateAmpAchievable_of_eps`,
  `InformationTheory.isCausalStateMaskAchievable_of_eps`,
  `InformationTheory.isDetCausalStateMaskAchievable_of_eps`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

private lemma tsum_fintype_uncond {α β : Type*} [Fintype α] [AddCommMonoid β] [TopologicalSpace β]
    (f : α → β) : (∑' a, f a) = ∑ a : α, f a :=
  tsum_fintype (L := SummationFilter.unconditional α) f

/-! ### 1. Single-Letter Causal-State Channels and Rate Regions -/

section SingleLetterModel

section BaseLaws

variable {S U X Y : Type*}

/-- Predicate asserting that a causal encoder kernel `pX : U → S → PMF X` is deterministic
(`PMF.pure`) for every `(u, s)`. -/
def IsDetCausalEncoder (pX : U → S → PMF X) : Prop :=
  ∀ u s, ∃ x, pX u s = PMF.pure x

/-- Definitional unfolding of `IsDetCausalEncoder`. -/
lemma isDetCausalEncoder_def (pX : U → S → PMF X) :
    IsDetCausalEncoder pX = ∀ u s, ∃ x, pX u s = PMF.pure x := by rfl

/-- Equivalence characterization for `IsDetCausalEncoder`. -/
@[simp, grind =] theorem isDetCausalEncoder_iff (pX : U → S → PMF X) :
    IsDetCausalEncoder pX ↔ ∀ u s, ∃ x, pX u s = PMF.pure x := by rfl

/-- Deterministic kernels remain deterministic after reindexing along `e : U ≃ U'`. -/
theorem isDetCausalEncoder_comp_symm {U' : Type*} {pX : U → S → PMF X} (e : U ≃ U')
    (hdet : IsDetCausalEncoder pX) : IsDetCausalEncoder (fun u' s ↦ pX (e.symm u') s) :=
  fun u' s ↦ hdet (e.symm u') s

/-- Single-letter joint PMF $p(s, u, x, y) = p_S(s)\, p_U(u)\, p_X(x \mid u, s)\, p_Y(y \mid x, s)$
on $S \times U \times X \times Y$ for a state-dependent channel `pY` with causal encoder
`(pU, pX)`. -/
def causalStateJointPMF (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X)
    (pY : X → S → PMF Y) : PMF (S × U × X × Y) :=
  pS.bind fun s ↦ pU.bind fun u ↦ (pX u s).bind fun x ↦ (pY x s).map fun y ↦ (s, u, x, y)

/-- Definitional unfolding of `causalStateJointPMF`. -/
lemma causalStateJointPMF_def (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X)
    (pY : X → S → PMF Y) :
    causalStateJointPMF pS pU pX pY =
      pS.bind fun s ↦ pU.bind fun u ↦ (pX u s).bind fun x ↦ (pY x s).map fun y ↦
        (s, u, x, y) := by rfl

/-- Pointwise evaluation of `causalStateJointPMF` at `(s, u, x, y)`. -/
@[simp, grind =] theorem causalStateJointPMF_apply (pS : PMF S) (pU : PMF U)
    (pX : U → S → PMF X) (pY : X → S → PMF Y) (s : S) (u : U) (x : X) (y : Y) :
    causalStateJointPMF pS pU pX pY (s, u, x, y) = pS s * pU u * pX u s x * pY x s y := by
  classical
  rw [causalStateJointPMF_def, PMF.bind_apply, tsum_eq_single s]
  · rw [PMF.bind_apply, tsum_eq_single u]
    · rw [PMF.bind_apply, tsum_eq_single x]
      · rw [PMF.map_apply, tsum_eq_single y]
        · simp [mul_assoc]
        · intro y' hy'; simp [hy'.symm]
      · intro x' hx'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hx'.symm], mul_zero]
    · intro u' hu'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun x' ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hu'.symm], mul_zero], mul_zero]
  · intro s' hs'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun u' ↦ by
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun x' ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hs'.symm], mul_zero], mul_zero],
      mul_zero]

private lemma pmf_map_const_fn {α β : Type*} (p : PMF α) (b : β) :
    p.map (fun _ ↦ b) = PMF.pure b :=
  PMF.map_const p b

private lemma map_causalStateJointPMF_eq {α : Type*} (pS : PMF S) (pU : PMF U)
    (pX : U → S → PMF X) (pY : X → S → PMF Y) (f : S × U × X × Y → α)
    (g : S → U → X → PMF α) (hg : ∀ s u x, (pY x s).map (fun y ↦ f (s, u, x, y)) = g s u x) :
    (causalStateJointPMF pS pU pX pY).map f =
      pS.bind fun s ↦ pU.bind fun u ↦ (pX u s).bind fun x ↦ g s u x := by
  rw [causalStateJointPMF_def, PMF.map_bind]
  congr 1; funext s
  rw [PMF.map_bind]
  congr 1; funext u
  rw [PMF.map_bind]
  congr 1; funext x
  rw [PMF.map_comp]
  exact hg s u x

private lemma map_causalStateJointPMF_const_y {α : Type*} (pS : PMF S) (pU : PMF U)
    (pX : U → S → PMF X) (pY : X → S → PMF Y) (f : S × U × X → α) :
    (causalStateJointPMF pS pU pX pY).map (fun z ↦ f (z.1, z.2.1, z.2.2.1)) =
      pS.bind fun s ↦ pU.bind fun u ↦ (pX u s).map fun x ↦ f (s, u, x) := by
  refine (map_causalStateJointPMF_eq pS pU pX pY _ (fun s u x ↦ PMF.pure (f (s, u, x)))
    fun s u x ↦ PMF.map_const (pY x s) (f (s, u, x))).trans ?_
  rfl

/-- Marginalizing `causalStateJointPMF` onto the state coordinate `S` recovers `pS`. -/
@[simp, grind =] theorem map_fst_causalStateJointPMF (pS : PMF S) (pU : PMF U)
    (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    (causalStateJointPMF pS pU pX pY).map Prod.fst = pS := by
  rw [map_causalStateJointPMF_const_y pS pU pX pY (fun z ↦ z.1)]
  simp only [pmf_map_const_fn, PMF.bind_const, PMF.bind_pure]

/-- Marginalizing `causalStateJointPMF` onto the auxiliary coordinate `U` recovers `pU`. -/
@[simp, grind =] theorem map_aux_causalStateJointPMF (pS : PMF S) (pU : PMF U)
    (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    (causalStateJointPMF pS pU pX pY).map (fun z ↦ z.2.1) = pU := by
  rw [map_causalStateJointPMF_const_y pS pU pX pY (fun z ↦ z.2.1)]
  simp only [pmf_map_const_fn, PMF.bind_pure, PMF.bind_const]

/-- Effective discrete channel `U → PMF Y` obtained by averaging over state $S \sim p_S$ and
causal kernel `pX`. -/
def causalStateEffChannel (pS : PMF S) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    U → PMF Y :=
  fun u ↦ pS.bind fun s ↦ (pX u s).bind fun x ↦ pY x s

/-- Definitional unfolding of `causalStateEffChannel`. -/
lemma causalStateEffChannel_def (pS : PMF S) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    causalStateEffChannel pS pX pY =
      fun u ↦ pS.bind fun s ↦ (pX u s).bind fun x ↦ pY x s := by rfl

/-- Pointwise evaluation of `causalStateEffChannel pS pX pY u y` as a finite sum. -/
theorem causalStateEffChannel_apply [Fintype S] [Fintype X] (pS : PMF S) (pX : U → S → PMF X)
    (pY : X → S → PMF Y) (u : U) (y : Y) :
    causalStateEffChannel pS pX pY u y = ∑ s : S, ∑ x : X, pS s * (pX u s x * pY x s y) := by
  simp [causalStateEffChannel_def, PMF.bind_apply, Finset.mul_sum]

/-- Marginal channel output PMF `p(y)` on `Y` induced by `causalStateJointPMF`. -/
def causalStateOutputPMF (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X)
    (pY : X → S → PMF Y) : PMF Y :=
  (causalStateJointPMF pS pU pX pY).map (fun z ↦ z.2.2.2)

/-- Definitional unfolding of `causalStateOutputPMF`. -/
lemma causalStateOutputPMF_def (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X)
    (pY : X → S → PMF Y) :
    causalStateOutputPMF pS pU pX pY =
      (causalStateJointPMF pS pU pX pY).map (fun z ↦ z.2.2.2) := by rfl

/-- `causalStateOutputPMF` coincides with the output pushforward
`pU.bind (causalStateEffChannel pS pX pY)`. -/
theorem causalStateOutputPMF_eq_channelOutputPMF (pS : PMF S) (pU : PMF U)
    (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    causalStateOutputPMF pS pU pX pY =
      pU.bind (causalStateEffChannel pS pX pY) := by
  rw [causalStateOutputPMF_def, causalStateJointPMF_def, PMF.bind_comm pS pU, PMF.map_bind]
  congr 1; funext u
  rw [PMF.map_bind, causalStateEffChannel_def]
  congr 1; funext s
  rw [PMF.map_bind]
  congr 1; funext x
  rw [PMF.map_comp,
    show (fun z : S × U × X × Y ↦ z.2.2.2) ∘ (fun y' ↦ (s, u, x, y')) = id from rfl, PMF.map_id]

private lemma map_stateAux_causalStateJointPMF (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X)
    (pY : X → S → PMF Y) :
    (causalStateJointPMF pS pU pX pY).map (fun z ↦ (z.1, z.2.1)) =
      pS.bind fun s ↦ pU.map fun u ↦ (s, u) := by
  rw [map_causalStateJointPMF_const_y pS pU pX pY (fun z ↦ (z.1, z.2.1))]
  simp only [pmf_map_const_fn]; rfl

private lemma map_auxOutput_causalStateJointPMF (pS : PMF S) (pU : PMF U)
    (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    (causalStateJointPMF pS pU pX pY).map (fun z ↦ (z.2.1, z.2.2.2)) =
      pU.bind fun u ↦ (causalStateEffChannel pS pX pY u).map fun y ↦ (u, y) := by
  rw [causalStateJointPMF_def, PMF.bind_comm pS pU, PMF.map_bind]
  congr 1; funext u
  rw [PMF.map_bind, causalStateEffChannel_def, PMF.map_bind]
  congr 1; funext s
  rw [PMF.map_bind, PMF.map_bind]
  congr 1; funext x
  rw [PMF.map_comp]; rfl

private lemma map_stateAux_apply (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X)
    (pY : X → S → PMF Y) (s : S) (u : U) :
    ((causalStateJointPMF pS pU pX pY).map fun z ↦ (z.1, z.2.1)) (s, u) = pS s * pU u := by
  classical
  rw [map_stateAux_causalStateJointPMF, PMF.bind_apply, tsum_eq_single s]
  · rw [PMF.map_apply, tsum_eq_single u]
    · simp
    · intro u' hu'; simp [hu'.symm]
  · intro s' hs'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun u' ↦ by simp [hs'.symm], mul_zero]

private lemma map_causalStateJointPMF_equiv {U' : Type*} (pS : PMF S) (pU : PMF U)
    (pX : U → S → PMF X) (pY : X → S → PMF Y) (e : U ≃ U') :
    causalStateJointPMF pS (pU.map e) (fun u' s ↦ pX (e.symm u') s) pY =
      (causalStateJointPMF pS pU pX pY).map (fun z ↦ (z.1, e z.2.1, z.2.2.1, z.2.2.2)) := by
  classical
  ext ⟨s, u', x, y⟩
  rw [causalStateJointPMF_apply]
  conv_rhs => rw [PMF.map_apply]
  rw [tsum_eq_single (s, e.symm u', x, y)]
  · rw [PMF.map_apply, tsum_eq_single (e.symm u')
      (fun u hu ↦ by simp [show u' ≠ e u from fun h ↦ hu (e.eq_symm_apply.mpr h.symm)])]
    simp [causalStateJointPMF_apply]
  · intro z hz
    by_cases h : (s, u', x, y) = (z.1, e z.2.1, z.2.2.1, z.2.2.2)
    · exfalso; apply hz; rcases z with ⟨s₁, u₁, x₁, y₁⟩; simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, hu, rfl, rfl⟩; rw [hu, Equiv.symm_apply_apply]
    · simp [h]

end BaseLaws

section InformationMeasures

variable {S U X Y : Type*}

/-- Single-letter message mutual information $I_2(U; Y)$ in bits. -/
def causalMessageMutualInfoBits [Fintype U] [Fintype Y] (pS : PMF S) (pU : PMF U)
    (pX : U → S → PMF X) (pY : X → S → PMF Y) : ℝ :=
  condMutualInfoRVBits (causalStateJointPMF pS pU pX pY)
    (fun z ↦ z.2.1) (fun z ↦ z.2.2.2) (fun _ ↦ ())

/-- Definitional unfolding of `causalMessageMutualInfoBits`. -/
lemma causalMessageMutualInfoBits_def [Fintype U] [Fintype Y] (pS : PMF S) (pU : PMF U)
    (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    causalMessageMutualInfoBits pS pU pX pY =
      condMutualInfoRVBits (causalStateJointPMF pS pU pX pY)
        (fun z ↦ z.2.1) (fun z ↦ z.2.2.2) (fun _ ↦ ()) := by rfl

/-- Single-letter joint input-state mutual information $I_2(X, S; Y)$ in bits. -/
def causalJointInputStateMutualInfoBits [Fintype S] [Fintype X] [Fintype Y] (pS : PMF S)
    (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) : ℝ :=
  condMutualInfoRVBits (causalStateJointPMF pS pU pX pY)
    (fun z ↦ (z.2.2.1, z.1)) (fun z ↦ z.2.2.2) (fun _ ↦ ())

/-- Definitional unfolding of `causalJointInputStateMutualInfoBits`. -/
lemma causalJointInputStateMutualInfoBits_def [Fintype S] [Fintype X] [Fintype Y] (pS : PMF S)
    (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    causalJointInputStateMutualInfoBits pS pU pX pY =
      condMutualInfoRVBits (causalStateJointPMF pS pU pX pY)
        (fun z ↦ (z.2.2.1, z.1)) (fun z ↦ z.2.2.2) (fun _ ↦ ()) := by rfl

/-- Single-letter conditional state mutual information $I_2(S; Y \mid U)$ in bits. -/
def causalCondStateMutualInfoBits [Fintype S] [Fintype U] [Fintype Y] (pS : PMF S) (pU : PMF U)
    (pX : U → S → PMF X) (pY : X → S → PMF Y) : ℝ :=
  condMutualInfoRVBits (causalStateJointPMF pS pU pX pY)
    (fun z ↦ z.1) (fun z ↦ z.2.2.2) (fun z ↦ z.2.1)

/-- Definitional unfolding of `causalCondStateMutualInfoBits`. -/
lemma causalCondStateMutualInfoBits_def [Fintype S] [Fintype U] [Fintype Y] (pS : PMF S)
    (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    causalCondStateMutualInfoBits pS pU pX pY =
      condMutualInfoRVBits (causalStateJointPMF pS pU pX pY)
        (fun z ↦ z.1) (fun z ↦ z.2.2.2) (fun z ↦ z.2.1) := by rfl

/-- Nonnegativity of `causalMessageMutualInfoBits`. -/
theorem causalMessageMutualInfoBits_nonneg [Fintype U] [Fintype Y] (pS : PMF S) (pU : PMF U)
    (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    0 ≤ causalMessageMutualInfoBits pS pU pX pY := condMutualInfoRVBits_nonneg _ _ _ _

/-- Nonnegativity of `causalJointInputStateMutualInfoBits`. -/
theorem causalJointInputStateMutualInfoBits_nonneg [Fintype S] [Fintype X] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    0 ≤ causalJointInputStateMutualInfoBits pS pU pX pY := condMutualInfoRVBits_nonneg _ _ _ _

/-- Nonnegativity of `causalCondStateMutualInfoBits`. -/
theorem causalCondStateMutualInfoBits_nonneg [Fintype S] [Fintype U] [Fintype Y] (pS : PMF S)
    (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    0 ≤ causalCondStateMutualInfoBits pS pU pX pY := condMutualInfoRVBits_nonneg _ _ _ _

/-- Conditional state mutual information is at most state entropy: $I_2(S; Y \mid U) \le H_2(S)$. -/
theorem causalCondStateMutualInfoBits_le_stateEntropy [Fintype S] [Fintype U] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    causalCondStateMutualInfoBits pS pU pX pY ≤ entropyRVBits pS id := by
  have hst : entropyRVBits pS id =
      entropyRVBits (causalStateJointPMF pS pU pX pY) Prod.fst := by
    rw [entropyRVBits_def, entropyRVBits_def, PMF.map_id, map_fst_causalStateJointPMF]
  rw [causalCondStateMutualInfoBits_def, condMutualInfoRVBits_eq_cond_sub, hst]
  have h1 : condEntropyRVBits (causalStateJointPMF pS pU pX pY) Prod.fst (fun z ↦ z.2.1) ≤
      entropyRVBits (causalStateJointPMF pS pU pX pY) Prod.fst :=
    condEntropyRVBits_le_entropyRVBits _ _ _
  have h2 : 0 ≤ condEntropyRVBits (causalStateJointPMF pS pU pX pY) Prod.fst
      (fun z ↦ (z.2.2.2, z.2.1)) := condEntropyRVBits_nonneg _ _ _
  linarith

/-- Bridge between `causalMessageMutualInfoBits` and
`PaperLib.InformationTheory.channelMutualInfo pU.toMeasure` of
`discreteChannelToKernel (causalStateEffChannel pS pX pY)` in bits. -/
theorem causalMessageMutualInfoBits_eq_channelMutualInfo [Fintype U] [Fintype Y]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    causalMessageMutualInfoBits pS pU pX pY =
      (PaperLib.InformationTheory.channelMutualInfo pU.toMeasure
        (discreteChannelToKernel (causalStateEffChannel pS pX pY))).toReal / Real.log 2 := by
  have hcompProd :
      pU.toMeasure ⊗ₘ discreteChannelToKernel (causalStateEffChannel pS pX pY) =
        ((causalStateJointPMF pS pU pX pY).map fun z ↦ (z.2.1, z.2.2.2)).toMeasure := by
    rw [map_auxOutput_causalStateJointPMF]
    ext s hs
    rw [Measure.compProd_apply hs, PMF.toMeasure_bind_apply _ _ s hs, lintegral_fintype,
      tsum_fintype_uncond]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [discreteChannelToKernel_apply,
      PMF.toMeasure_apply_singleton _ u (measurableSet_singleton u),
      mul_comm]
    congr 1
    rw [← PMF.toMeasure_map (Prod.mk u) _ measurable_prodMk_left,
      Measure.map_apply measurable_prodMk_left hs]
  rw [PaperLib.InformationTheory.channelMutualInfo_def, hcompProd,
    causalMessageMutualInfoBits_def, condMutualInfoRVBits_of_subsingleton_cond,
    entropyRVBits_def, entropyRVBits_def, entropyRVBits_def]
  have hfst : ((causalStateJointPMF pS pU pX pY).map fun z ↦ (z.2.1, z.2.2.2)).map Prod.fst =
      pU := by
    rw [PMF.map_comp]; exact map_aux_causalStateJointPMF pS pU pX pY
  have hsnd : ((causalStateJointPMF pS pU pX pY).map fun z ↦ (z.2.1, z.2.2.2)).map Prod.snd =
      causalStateOutputPMF pS pU pX pY := by
    rw [PMF.map_comp]; rfl
  have hf : (causalStateJointPMF pS pU pX pY).map (fun z ↦ z.2.1) = pU :=
    map_aux_causalStateJointPMF pS pU pX pY
  have hs : (causalStateJointPMF pS pU pX pY).map (fun z ↦ z.2.2.2) =
      causalStateOutputPMF pS pU pX pY := rfl
  rw [hf, hs, toReal_mutualInfo_eq]
  have hm1 : ((causalStateJointPMF pS pU pX pY).map fun z ↦ (z.2.1, z.2.2.2)).toMeasure.fst =
      pU.toMeasure := by
    change ((causalStateJointPMF pS pU pX pY).map
      fun z ↦ (z.2.1, z.2.2.2)).toMeasure.map Prod.fst = pU.toMeasure
    rw [PMF.toMeasure_map Prod.fst _ measurable_fst, hfst]
  have hm2 : ((causalStateJointPMF pS pU pX pY).map fun z ↦ (z.2.1, z.2.2.2)).toMeasure.snd =
      (causalStateOutputPMF pS pU pX pY).toMeasure := by
    change ((causalStateJointPMF pS pU pX pY).map
      fun z ↦ (z.2.1, z.2.2.2)).toMeasure.map Prod.snd =
      (causalStateOutputPMF pS pU pX pY).toMeasure
    rw [PMF.toMeasure_map Prod.snd _ measurable_snd, hsnd]
  rw [hm1, hm2, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
    pmfShannonEntropyReal_def]
  ring

/-- Independence of `S` and `U` in `causalStateJointPMF`: `I_2(U; S) = 0`. -/
theorem condMutualInfoRVBits_aux_state_eq_zero [Fintype S] [Fintype U]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    condMutualInfoRVBits (causalStateJointPMF pS pU pX pY)
      (fun z ↦ z.2.1) (fun z ↦ z.1) (fun _ ↦ ()) = 0 := by
  classical
  rw [condMutualInfoRVBits_eq_zero_iff]
  intro u s _
  have h1 : ((causalStateJointPMF pS pU pX pY).map fun z ↦ (z.2.1, z.1, ())) (u, s, ()) =
      pS s * pU u := by
    rw [← map_stateAux_apply pS pU pX pY s u, PMF.map_apply, PMF.map_apply]
    exact tsum_congr fun z ↦ by simp [Prod.mk.injEq, and_comm]
  have h2 : ((causalStateJointPMF pS pU pX pY).map fun z ↦ (z.2.1, ())) (u, ()) = pU u := by
    rw [← map_aux_causalStateJointPMF pS pU pX pY, PMF.map_apply, PMF.map_apply]
    exact tsum_congr fun z ↦ by simp [Prod.mk.injEq]
  have h3 : ((causalStateJointPMF pS pU pX pY).map fun z ↦ (z.1, ())) (s, ()) = pS s := by
    rw [← map_fst_causalStateJointPMF pS pU pX pY, PMF.map_apply, PMF.map_apply]
    exact tsum_congr fun z ↦ by simp [Prod.mk.injEq]
  have h4 : ((causalStateJointPMF pS pU pX pY).map fun _ : S × U × X × Y ↦ ()) () = 1 := by simp
  rw [h1, h2, h3, h4, mul_one, mul_comm (pU u)]

/-- Markov chain $U - (X, S) - Y$ in `causalStateJointPMF`: $I_2(U; Y \mid X, S) = 0$. -/
theorem condMutualInfoRVBits_aux_output_given_input_state_eq_zero
    [Fintype S] [Fintype U] [Fintype X] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    condMutualInfoRVBits (causalStateJointPMF pS pU pX pY) (fun z ↦ z.2.1) (fun z ↦ z.2.2.2)
      (fun z ↦ (z.2.2.1, z.1)) = 0 := by
  classical
  rw [condMutualInfoRVBits_eq_zero_iff]
  intro u y ⟨x, s⟩
  have hfull : ((causalStateJointPMF pS pU pX pY).map
      fun z ↦ (z.2.1, z.2.2.2, (z.2.2.1, z.1))) (u, y, (x, s)) =
      pS s * pU u * pX u s x * pY x s y := by
    rw [map_causalStateJointPMF_eq pS pU pX pY _
      (fun s' u' x' ↦ (pY x' s').map fun y' ↦ (u', y', (x', s'))) fun _ _ _ ↦ rfl,
      PMF.bind_apply, tsum_eq_single s]
    · rw [PMF.bind_apply, tsum_eq_single u]
      · rw [PMF.bind_apply, tsum_eq_single x]
        · rw [PMF.map_apply, tsum_eq_single y]
          · simp [mul_assoc]
          · intro y' hy'; simp [hy'.symm]
        · intro x' hx'
          rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hx'.symm], mul_zero]
      · intro u' hu'
        rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun x' ↦ by
          rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hu'.symm], mul_zero], mul_zero]
    · intro s' hs'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun u' ↦ by
        rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun x' ↦ by
          rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hs'.symm], mul_zero], mul_zero],
        mul_zero]
  have hXS : ((causalStateJointPMF pS pU pX pY).map fun z ↦ (z.2.2.1, z.1)) (x, s) =
      pS s * ∑ u' : U, pU u' * pX u' s x := by
    rw [map_causalStateJointPMF_const_y pS pU pX pY (fun z ↦ (z.2.2, z.1)),
      PMF.bind_apply, tsum_eq_single s]
    · rw [PMF.bind_apply, tsum_fintype_uncond, Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [PMF.map_apply, tsum_eq_single x]
      · simp
      · intro x' hx'; simp [hx'.symm]
    · intro s' hs'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun u' ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun x' ↦ by simp [hs'.symm], mul_zero], mul_zero]
  have hUXS : ((causalStateJointPMF pS pU pX pY).map
      fun z ↦ (z.2.1, (z.2.2.1, z.1))) (u, (x, s)) =
      pS s * pU u * pX u s x := by
    rw [map_causalStateJointPMF_const_y pS pU pX pY (fun z ↦ (z.2.1, (z.2.2, z.1))),
      PMF.bind_apply, tsum_eq_single s]
    · rw [PMF.bind_apply, tsum_eq_single u]
      · rw [PMF.map_apply, tsum_eq_single x]
        · simp [mul_assoc]
        · intro x' hx'; simp [hx'.symm]
      · intro u' hu'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun x' ↦ by simp [hu'.symm], mul_zero]
    · intro s' hs'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun u' ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun x' ↦ by simp [hs'.symm], mul_zero], mul_zero]
  have hYXS : ((causalStateJointPMF pS pU pX pY).map
      fun z ↦ (z.2.2.2, (z.2.2.1, z.1))) (y, (x, s)) =
      (pS s * ∑ u' : U, pU u' * pX u' s x) * pY x s y := by
    rw [map_causalStateJointPMF_eq pS pU pX pY _
      (fun s' _ x' ↦ (pY x' s').map fun y' ↦ (y', (x', s'))) fun _ _ _ ↦ rfl,
      PMF.bind_apply, tsum_eq_single s]
    · rw [PMF.bind_apply, tsum_fintype_uncond, Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [PMF.bind_apply, tsum_eq_single x]
      · rw [PMF.map_apply, tsum_eq_single y]
        · simp only [↓reduceIte]; ring
        · intro y' hy'; simp [hy'.symm]
      · intro x' hx'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hx'.symm], mul_zero]
    · intro s' hs'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun u' ↦ by
        rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun x' ↦ by
          rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hs'.symm], mul_zero], mul_zero],
        mul_zero]
  rw [hfull, hXS, hUXS, hYXS]; ring

/-- For any causal-state encoder `(pU, pX)`, $I_2(X, S; Y) = I_2(U; Y) + I_2(X, S; Y \mid U)$. -/
theorem causalJointInputStateMutualInfoBits_eq_add_cond
    [Fintype S] [Fintype U] [Fintype X] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    causalJointInputStateMutualInfoBits pS pU pX pY =
      causalMessageMutualInfoBits pS pU pX pY +
        condMutualInfoRVBits (causalStateJointPMF pS pU pX pY)
          (fun z ↦ (z.2.2.1, z.1)) (fun z ↦ z.2.2.2) (fun z ↦ z.2.1) := by
  let P := causalStateJointPMF pS pU pX pY
  let Uf : S × U × X × Y → U := fun z ↦ z.2.1
  let XSf : S × U × X × Y → X × S := fun z ↦ (z.2.2.1, z.1)
  let Yf : S × U × X × Y → Y := fun z ↦ z.2.2.2
  rw [causalJointInputStateMutualInfoBits_def, causalMessageMutualInfoBits_def,
    condMutualInfoRVBits_comm P XSf Yf _, condMutualInfoRVBits_comm P Uf Yf _,
    condMutualInfoRVBits_comm P XSf Yf Uf,
    condMutualInfoRVBits_eq_cond_sub, condMutualInfoRVBits_eq_cond_sub,
    condMutualInfoRVBits_eq_cond_sub]
  have hU_unit : condEntropyRVBits P Yf (fun z ↦ (Uf z, ())) = condEntropyRVBits P Yf Uf :=
    condEntropyRVBits_equiv_right P (Equiv.prodPUnit U) Yf _ Uf (fun _ ↦ rfl)
  have hXS_unit : condEntropyRVBits P Yf (fun z ↦ (XSf z, ())) = condEntropyRVBits P Yf XSf :=
    condEntropyRVBits_equiv_right P (Equiv.prodPUnit (X × S)) Yf _ XSf (fun _ ↦ rfl)
  have hXSU : condEntropyRVBits P Yf (fun z ↦ (XSf z, Uf z)) = condEntropyRVBits P Yf XSf := by
    have hmarkov := condMutualInfoRVBits_aux_output_given_input_state_eq_zero pS pU pX pY
    rw [condMutualInfoRVBits_comm, condMutualInfoRVBits_eq_cond_sub] at hmarkov
    have heq := condEntropyRVBits_equiv_right P (Equiv.prodComm U (X × S)) Yf
      (fun z ↦ (Uf z, XSf z)) (fun z ↦ (XSf z, Uf z)) (fun _ ↦ rfl)
    linarith [hmarkov, heq]
  rw [hU_unit, hXS_unit, hXSU]; ring

/-- Message mutual information never exceeds joint input-state mutual information:
`causalMessageMutualInfoBits pS pU pX pY ≤ causalJointInputStateMutualInfoBits pS pU pX pY`. -/
theorem causalMessageMutualInfoBits_le_jointInputState
    [Fintype S] [Fintype U] [Fintype X] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    causalMessageMutualInfoBits pS pU pX pY ≤
      causalJointInputStateMutualInfoBits pS pU pX pY := by
  linarith [causalJointInputStateMutualInfoBits_eq_add_cond pS pU pX pY,
    condMutualInfoRVBits_nonneg (causalStateJointPMF pS pU pX pY)
      (fun z ↦ (z.2.2.1, z.1)) (fun z ↦ z.2.2.2) (fun z ↦ z.2.1)]

/-- When `IsDetCausalEncoder pX`, $I_2(X, S; Y) = I_2(U; Y) + I_2(S; Y \mid U)$. -/
theorem causalJointInputStateMutualInfoBits_eq_add_of_isDetCausalEncoder
    [Fintype S] [Fintype U] [Fintype X] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y)
    (hdet : IsDetCausalEncoder pX) :
    causalJointInputStateMutualInfoBits pS pU pX pY =
      causalMessageMutualInfoBits pS pU pX pY + causalCondStateMutualInfoBits pS pU pX pY := by
  choose f hf using hdet
  let P := causalStateJointPMF pS pU pX pY
  let Uf : S × U × X × Y → U := fun z ↦ z.2.1
  let Xf : S × U × X × Y → X := fun z ↦ z.2.2.1
  let Sf : S × U × X × Y → S := fun z ↦ z.1
  let Yf : S × U × X × Y → Y := fun z ↦ z.2.2.2
  have hX_SU : condEntropyRVBits P Xf (fun z ↦ (Sf z, Uf z)) = 0 := by
    let g : S × U → X := fun p ↦ f p.2 p.1
    have hsupp : ∀ z, P z ≠ 0 → Xf z = g (Sf z, Uf z) := fun ⟨s, u, x, y⟩ hz ↦ by
      rw [show P (s, u, x, y) = pS s * pU u * pX u s x * pY x s y from
        causalStateJointPMF_apply pS pU pX pY s u x y, hf u s, PMF.pure_apply] at hz
      by_contra hne
      exact hz (by simp [Xf, Sf, Uf, g] at hne; simp [hne])
    have hmap : P.map (fun z ↦ (Xf z, (Sf z, Uf z))) =
        P.map (fun z ↦ (g (Sf z, Uf z), (Sf z, Uf z))) := by
      ext ⟨x, s, u⟩
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun z ↦ ?_
      by_cases hz : P z = 0
      · simp [hz]
      · rw [hsupp z hz]
    rw [condEntropyRVBits_def, hmap, ← condEntropyRVBits_def]
    exact condEntropyRVBits_comp_self P g (fun z ↦ (Sf z, Uf z))
  have hXS_U : condEntropyRVBits P (fun z ↦ (Xf z, Sf z)) Uf = condEntropyRVBits P Sf Uf := by
    have h1 := condEntropyRVBits_prod_left P Xf Sf Uf
    have h2 := condEntropyRVBits_nonneg P Xf (fun z ↦ (Sf z, Uf z))
    linarith
  have hXS_YU : condEntropyRVBits P (fun z ↦ (Xf z, Sf z)) (fun z ↦ (Yf z, Uf z)) =
      condEntropyRVBits P Sf (fun z ↦ (Yf z, Uf z)) := by
    have h1 := condEntropyRVBits_prod_left P Xf Sf (fun z ↦ (Yf z, Uf z))
    let e3 : S × (Y × U) ≃ Y × (S × U) :=
      { toFun := fun p ↦ (p.2.1, (p.1, p.2.2)),
        invFun := fun p ↦ (p.2.1, (p.1, p.2.2)),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have h3 : condEntropyRVBits P Xf (fun z ↦ (Sf z, (Yf z, Uf z))) =
        condEntropyRVBits P Xf (fun z ↦ (Yf z, (Sf z, Uf z))) :=
      condEntropyRVBits_equiv_right P e3 Xf _ _ (fun _ ↦ rfl)
    have h4 := condEntropyRVBits_prod_right_le P Xf Yf (fun z ↦ (Sf z, Uf z))
    have h5 := condEntropyRVBits_nonneg P Xf (fun z ↦ (Sf z, (Yf z, Uf z)))
    linarith
  have hcm : condMutualInfoRVBits P (fun z ↦ (Xf z, Sf z)) Yf Uf =
      causalCondStateMutualInfoBits pS pU pX pY := by
    rw [condMutualInfoRVBits_eq_cond_sub, hXS_U, hXS_YU, ← condMutualInfoRVBits_eq_cond_sub,
      causalCondStateMutualInfoBits_def]
  rw [causalJointInputStateMutualInfoBits_eq_add_cond, hcm]

/-- Single-letter causal state amplification rate region:
$0 \le R$, $0 \le \Delta_a$, $R \le I_2(U; Y)$, $\Delta_a \le H_2(S)$, and
$R + \Delta_a \le I_2(X, S; Y)$. -/
def InCausalAmpRegion [Fintype S] [Fintype U] [Fintype X] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y)
    (R Δ_a : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ Δ_a ∧ R ≤ causalMessageMutualInfoBits pS pU pX pY ∧
    Δ_a ≤ entropyRVBits pS id ∧ R + Δ_a ≤ causalJointInputStateMutualInfoBits pS pU pX pY

/-- Definitional unfolding of `InCausalAmpRegion`. -/
lemma inCausalAmpRegion_def [Fintype S] [Fintype U] [Fintype X] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y)
    (R Δ_a : ℝ) :
    InCausalAmpRegion pS pU pX pY R Δ_a =
      (0 ≤ R ∧ 0 ≤ Δ_a ∧ R ≤ causalMessageMutualInfoBits pS pU pX pY ∧
        Δ_a ≤ entropyRVBits pS id ∧
        R + Δ_a ≤ causalJointInputStateMutualInfoBits pS pU pX pY) := by rfl

/-- Membership characterization for `InCausalAmpRegion`. -/
@[simp, grind =] theorem inCausalAmpRegion_iff [Fintype S] [Fintype U] [Fintype X] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y)
    (R Δ_a : ℝ) :
    InCausalAmpRegion pS pU pX pY R Δ_a ↔
      0 ≤ R ∧ 0 ≤ Δ_a ∧ R ≤ causalMessageMutualInfoBits pS pU pX pY ∧
        Δ_a ≤ entropyRVBits pS id ∧
        R + Δ_a ≤ causalJointInputStateMutualInfoBits pS pU pX pY := by rfl

/-- Single-letter causal state masking rate region:
$0 \le R \le I_2(U; Y)$ and $\Delta_m \ge I_2(S; Y \mid U)$. -/
def InCausalMaskRegion [Fintype S] [Fintype U] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y)
    (R Δ_m : ℝ) : Prop :=
  0 ≤ R ∧ R ≤ causalMessageMutualInfoBits pS pU pX pY ∧
    causalCondStateMutualInfoBits pS pU pX pY ≤ Δ_m

/-- Definitional unfolding of `InCausalMaskRegion`. -/
lemma inCausalMaskRegion_def [Fintype S] [Fintype U] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y)
    (R Δ_m : ℝ) :
    InCausalMaskRegion pS pU pX pY R Δ_m =
      (0 ≤ R ∧ R ≤ causalMessageMutualInfoBits pS pU pX pY ∧
        causalCondStateMutualInfoBits pS pU pX pY ≤ Δ_m) := by rfl

/-- Membership characterization for `InCausalMaskRegion`. -/
@[simp, grind =] theorem inCausalMaskRegion_iff [Fintype S] [Fintype U] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y)
    (R Δ_m : ℝ) :
    InCausalMaskRegion pS pU pX pY R Δ_m ↔
      0 ≤ R ∧ R ≤ causalMessageMutualInfoBits pS pU pX pY ∧
        causalCondStateMutualInfoBits pS pU pX pY ≤ Δ_m := by rfl

private lemma condMutualInfoRVBits_map {Ω Ω' α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (f : Ω → Ω') (U : Ω' → α) (V : Ω' → β) (W : Ω' → γ) :
    condMutualInfoRVBits (P.map f) U V W =
      condMutualInfoRVBits P (U ∘ f) (V ∘ f) (W ∘ f) := by
  simp only [condMutualInfoRVBits_def, condEntropyRVBits_def, PMF.map_comp]
  rfl

/-- Invariance of `causalMessageMutualInfoBits` under auxiliary-alphabet equivalences. -/
theorem causalMessageMutualInfoBits_equiv_aux {U' : Type*} [Fintype U] [Fintype U'] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) (e : U ≃ U') :
    causalMessageMutualInfoBits pS (pU.map e) (fun u' s ↦ pX (e.symm u') s) pY =
      causalMessageMutualInfoBits pS pU pX pY := by
  rw [causalMessageMutualInfoBits_def, causalMessageMutualInfoBits_def,
    map_causalStateJointPMF_equiv, condMutualInfoRVBits_map]
  exact condMutualInfoRVBits_comp_equiv_left _ e
    (fun z : S × U × X × Y ↦ z.2.1) (fun z ↦ z.2.2.2) (fun _ ↦ ())

/-- Invariance of `causalJointInputStateMutualInfoBits` under auxiliary-alphabet equivalences. -/
theorem causalJointInputStateMutualInfoBits_equiv_aux [Fintype S] [Fintype X] [Fintype Y]
    {U' : Type*} (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y)
    (e : U ≃ U') :
    causalJointInputStateMutualInfoBits pS (pU.map e) (fun u' s ↦ pX (e.symm u') s) pY =
      causalJointInputStateMutualInfoBits pS pU pX pY := by
  rw [causalJointInputStateMutualInfoBits_def, causalJointInputStateMutualInfoBits_def,
    map_causalStateJointPMF_equiv, condMutualInfoRVBits_map]
  rfl

/-- Invariance of `causalCondStateMutualInfoBits` under auxiliary-alphabet equivalences. -/
theorem causalCondStateMutualInfoBits_equiv_aux [Fintype S] {U' : Type*} [Fintype U] [Fintype U']
    [Fintype Y] (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y)
    (e : U ≃ U') :
    causalCondStateMutualInfoBits pS (pU.map e) (fun u' s ↦ pX (e.symm u') s) pY =
      causalCondStateMutualInfoBits pS pU pX pY := by
  rw [causalCondStateMutualInfoBits_def, causalCondStateMutualInfoBits_def,
    map_causalStateJointPMF_equiv, condMutualInfoRVBits_map]
  exact condMutualInfoRVBits_comp_equiv_right _ e
    (fun z : S × U × X × Y ↦ z.1) (fun z ↦ z.2.2.2) (fun z ↦ z.2.1)

/-- Invariance of `InCausalAmpRegion` under auxiliary-alphabet equivalences. -/
theorem inCausalAmpRegion_equiv_aux_iff [Fintype S] {U' : Type*} [Fintype U] [Fintype U']
    [Fintype X] [Fintype Y] (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X)
    (pY : X → S → PMF Y) (e : U ≃ U') (R Δ_a : ℝ) :
    InCausalAmpRegion pS (pU.map e) (fun u' s ↦ pX (e.symm u') s) pY R Δ_a ↔
      InCausalAmpRegion pS pU pX pY R Δ_a := by
  simp only [inCausalAmpRegion_iff, causalMessageMutualInfoBits_equiv_aux,
    causalJointInputStateMutualInfoBits_equiv_aux]

/-- Invariance of `InCausalMaskRegion` under auxiliary-alphabet equivalences. -/
theorem inCausalMaskRegion_equiv_aux_iff [Fintype S] {U' : Type*} [Fintype U] [Fintype U']
    [Fintype Y] (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y)
    (e : U ≃ U') (R Δ_m : ℝ) :
    InCausalMaskRegion pS (pU.map e) (fun u' s ↦ pX (e.symm u') s) pY R Δ_m ↔
      InCausalMaskRegion pS pU pX pY R Δ_m := by
  simp only [inCausalMaskRegion_iff, causalMessageMutualInfoBits_equiv_aux,
    causalCondStateMutualInfoBits_equiv_aux]

end InformationMeasures

end SingleLetterModel

/-! ### 2. Operational Causal-State Block Codes and Achievability -/

section OperationalBlockCodes

/-- Prefix slice `(s₀, ..., s_t)` extracted from `s : Fin n → S` at slot `t : Fin n`. -/
def statePrefix {S : Type*} {n : ℕ} (t : Fin n) (s : Fin n → S) : Fin (t.1 + 1) → S :=
  fun j ↦ s ⟨j.1, Nat.lt_of_lt_of_le j.2 t.2⟩

/-- Definitional unfolding of `statePrefix`. -/
lemma statePrefix_def {S : Type*} {n : ℕ} (t : Fin n) (s : Fin n → S) :
    statePrefix t s = fun j ↦ s ⟨j.1, Nat.lt_of_lt_of_le j.2 t.2⟩ := by rfl

/-- Operational `(n, M, K)` causal-state block code for a state-dependent discrete channel. The
encoder holds private randomness `k : Fin K` independent of `(m, s^n)` and chooses symbol `x_t`
causally from `(m, k, s₀, ..., s_t)`. -/
@[ext]
structure CausalStateBlockCode (S X Y : Type*) (n M K : ℕ) where
  /-- Encoder private randomness probability mass function on `Fin K`. -/
  pK : PMF (Fin K)
  /-- Causal encoder mapping `(t, m, k, s^t) ↦ x_t`. -/
  encoder : (t : Fin n) → Fin M → Fin K → (Fin (t.1 + 1) → S) → X
  /-- Block decoder mapping the received channel output `y^n` to a message estimate. -/
  decoder : (Fin n → Y) → Fin M

namespace CausalStateBlockCode

section Laws

variable {S X Y : Type*} {n M K : ℕ}

/-- A `CausalStateBlockCode` is deterministic when its encoder output does not depend on the
private randomness coordinate `k : Fin K`. -/
def IsDeterministic (C : CausalStateBlockCode S X Y n M K) : Prop :=
  ∀ t m k₁ k₂ h, C.encoder t m k₁ h = C.encoder t m k₂ h

/-- Definitional unfolding of `IsDeterministic`. -/
lemma isDeterministic_def (C : CausalStateBlockCode S X Y n M K) :
    C.IsDeterministic = ∀ t m k₁ k₂ h, C.encoder t m k₁ h = C.encoder t m k₂ h := by rfl

/-- Any code with `K = 1` is automatically deterministic. -/
theorem isDeterministic_of_one (C : CausalStateBlockCode S X Y n M 1) : C.IsDeterministic :=
  fun _ _ k₁ k₂ _ ↦ by rw [Subsingleton.elim k₁ k₂]

/-- Full joint probability mass function on `(m, k, s^n, y^n)` induced by uniform message
`m ~ Unif(Fin M)`, private randomness `k ~ C.pK`, i.i.d. state `s^n ~ pS^⊗n`, and causal encoding
across the memoryless channel `pY`. -/
def blockFullPMF (pS : PMF S) (pY : X → S → PMF Y) (hM : 0 < M)
    (C : CausalStateBlockCode S X Y n M K) :
    PMF (Fin M × Fin K × (Fin n → S) × (Fin n → Y)) :=
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  (PMF.uniformFintype (Fin M)).bind fun m ↦
    C.pK.bind fun k ↦
      (PMF.pi fun _ : Fin n ↦ pS).bind fun s ↦
        (PMF.pi fun t : Fin n ↦ pY (C.encoder t m k (statePrefix t s)) (s t)).map
          fun y ↦ (m, k, s, y)

/-- Definitional unfolding of `blockFullPMF`. -/
lemma blockFullPMF_def (pS : PMF S) (pY : X → S → PMF Y) (hM : 0 < M)
    (C : CausalStateBlockCode S X Y n M K) :
    C.blockFullPMF pS pY hM =
      let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
      (PMF.uniformFintype (Fin M)).bind fun m ↦
        C.pK.bind fun k ↦
          (PMF.pi fun _ : Fin n ↦ pS).bind fun s ↦
            (PMF.pi fun t : Fin n ↦ pY (C.encoder t m k (statePrefix t s)) (s t)).map
              fun y ↦ (m, k, s, y) := by rfl

/-- Pointwise evaluation of `C.blockFullPMF pS pY hM`. -/
@[simp, grind =] theorem blockFullPMF_apply (pS : PMF S) (pY : X → S → PMF Y) (hM : 0 < M)
    (C : CausalStateBlockCode S X Y n M K) (m : Fin M) (k : Fin K) (s : Fin n → S)
    (y : Fin n → Y) :
    C.blockFullPMF pS pY hM (m, k, s, y) =
      (M : ℝ≥0∞)⁻¹ * C.pK k * (∏ t : Fin n, pS (s t)) *
        (∏ t : Fin n, pY (C.encoder t m k (statePrefix t s)) (s t) (y t)) := by
  classical
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [blockFullPMF_def, PMF.bind_apply, tsum_eq_single m]
  · rw [PMF.bind_apply, tsum_eq_single k]
    · rw [PMF.bind_apply, tsum_eq_single s]
      · rw [PMF.map_apply, tsum_eq_single y]
        · simp [PMF.uniformFintype_apply, Fintype.card_fin, PMF.pi_apply, mul_assoc]
        · intro y' hy'; simp [hy'.symm]
      · intro s' hs'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hs'.symm], mul_zero]
    · intro k' hk'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun s' ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hk'.symm], mul_zero], mul_zero]
  · intro m' hm'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun k' ↦ by
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun s' ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hm'.symm], mul_zero], mul_zero],
      mul_zero]

/-- Marginal joint law of `(S^n, Y^n)` induced by `C.blockFullPMF pS pY hM`. -/
def blockStateOutputPMF (pS : PMF S) (pY : X → S → PMF Y) (hM : 0 < M)
    (C : CausalStateBlockCode S X Y n M K) : PMF ((Fin n → S) × (Fin n → Y)) :=
  (C.blockFullPMF pS pY hM).map fun z ↦ (z.2.2.1, z.2.2.2)

/-- Definitional unfolding of `blockStateOutputPMF`. -/
lemma blockStateOutputPMF_def (pS : PMF S) (pY : X → S → PMF Y) (hM : 0 < M)
    (C : CausalStateBlockCode S X Y n M K) :
    C.blockStateOutputPMF pS pY hM =
      (C.blockFullPMF pS pY hM).map fun z ↦ (z.2.2.1, z.2.2.2) := by rfl

/-- Marginal message distribution under `C.blockFullPMF pS pY hM` is `PMF.uniformFintype (Fin M)`.
-/
@[simp] theorem map_msg_blockFullPMF (pS : PMF S) (pY : X → S → PMF Y) (hM : 0 < M)
    (C : CausalStateBlockCode S X Y n M K) :
    (C.blockFullPMF pS pY hM).map Prod.fst =
      @PMF.uniformFintype (Fin M) _ (Fin.pos_iff_nonempty.mp hM) := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [blockFullPMF_def, PMF.map_bind]
  have h1 : (fun m : Fin M ↦ (C.pK.bind fun k ↦ (PMF.pi fun _ : Fin n ↦ pS).bind fun s ↦
      (PMF.pi fun t : Fin n ↦ pY (C.encoder t m k (statePrefix t s)) (s t)).map
        fun y ↦ (m, k, s, y)).map Prod.fst) = PMF.pure := funext fun m ↦ by
    rw [PMF.map_bind]
    have h2 : (fun k : Fin K ↦ ((PMF.pi fun _ : Fin n ↦ pS).bind fun s ↦
        (PMF.pi fun t : Fin n ↦ pY (C.encoder t m k (statePrefix t s)) (s t)).map
          fun y ↦ (m, k, s, y)).map Prod.fst) = fun _ ↦ PMF.pure m := funext fun k ↦ by
      rw [PMF.map_bind]
      have h3 : (fun s : Fin n → S ↦
          ((PMF.pi fun t : Fin n ↦ pY (C.encoder t m k (statePrefix t s)) (s t)).map
            fun y ↦ (m, k, s, y)).map Prod.fst) = fun _ ↦ PMF.pure m := funext fun s ↦ by
        rw [PMF.map_comp,
          show Prod.fst ∘ (fun y ↦ (m, k, s, y)) = Function.const (Fin n → Y) m from rfl,
          PMF.map_const]
      rw [h3, PMF.bind_const]
    rw [h2, PMF.bind_const]
  rw [h1, PMF.bind_pure]

/-- Marginal state block distribution under `C.blockFullPMF pS pY hM` is `pS^⊗n`. -/
@[simp, grind =] theorem map_state_blockFullPMF (pS : PMF S) (pY : X → S → PMF Y) (hM : 0 < M)
    (C : CausalStateBlockCode S X Y n M K) :
    (C.blockFullPMF pS pY hM).map (fun z ↦ z.2.2.1) = PMF.pi (fun _ : Fin n ↦ pS) := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [blockFullPMF_def, PMF.map_bind]
  have h1 : (fun m : Fin M ↦ (C.pK.bind fun k ↦ (PMF.pi fun _ : Fin n ↦ pS).bind fun s ↦
      (PMF.pi fun t : Fin n ↦ pY (C.encoder t m k (statePrefix t s)) (s t)).map
        fun y ↦ (m, k, s, y)).map fun z ↦ z.2.2.1) =
      fun _ ↦ PMF.pi (fun _ : Fin n ↦ pS) := funext fun m ↦ by
    rw [PMF.map_bind]
    have h2 : (fun k : Fin K ↦ ((PMF.pi fun _ : Fin n ↦ pS).bind fun s ↦
        (PMF.pi fun t : Fin n ↦ pY (C.encoder t m k (statePrefix t s)) (s t)).map
          fun y ↦ (m, k, s, y)).map fun z ↦ z.2.2.1) =
        fun _ ↦ PMF.pi (fun _ : Fin n ↦ pS) := funext fun k ↦ by
      rw [PMF.map_bind]
      have h3 : (fun s : Fin n → S ↦
          ((PMF.pi fun t : Fin n ↦ pY (C.encoder t m k (statePrefix t s)) (s t)).map
            fun y ↦ (m, k, s, y)).map fun z ↦ z.2.2.1) = PMF.pure := funext fun s ↦ by
        rw [PMF.map_comp,
          show (fun z : Fin M × Fin K × (Fin n → S) × (Fin n → Y) ↦ z.2.2.1) ∘
            (fun y ↦ (m, k, s, y)) = Function.const (Fin n → Y) s from rfl,
          PMF.map_const]
      rw [h3, PMF.bind_pure]
    rw [h2, PMF.bind_const]
  rw [h1, PMF.bind_const]

/-- Average block decoding error probability `P[C.decoder Y^n ≠ M]` under uniform message
`M ~ Unif(Fin M)`. -/
def blockAvgError (pS : PMF S) (pY : X → S → PMF Y) (hM : 0 < M)
    (C : CausalStateBlockCode S X Y n M K) : ℝ :=
  ((C.blockFullPMF pS pY hM).toOuterMeasure {z | C.decoder z.2.2.2 ≠ z.1}).toReal

/-- Definitional unfolding of `blockAvgError`. -/
lemma blockAvgError_def (pS : PMF S) (pY : X → S → PMF Y) (hM : 0 < M)
    (C : CausalStateBlockCode S X Y n M K) :
    C.blockAvgError pS pY hM =
      ((C.blockFullPMF pS pY hM).toOuterMeasure {z | C.decoder z.2.2.2 ≠ z.1}).toReal := by rfl

/-- `0 ≤ C.blockAvgError pS pY hM`. -/
theorem blockAvgError_nonneg (pS : PMF S) (pY : X → S → PMF Y) (hM : 0 < M)
    (C : CausalStateBlockCode S X Y n M K) : 0 ≤ C.blockAvgError pS pY hM :=
  ENNReal.toReal_nonneg

/-- `C.blockAvgError pS pY hM ≤ 1`. -/
theorem blockAvgError_le_one (pS : PMF S) (pY : X → S → PMF Y) (hM : 0 < M)
    (C : CausalStateBlockCode S X Y n M K) : C.blockAvgError pS pY hM ≤ 1 :=
  PMF.toReal_toOuterMeasure_le_one _ _

/-- For single-message (`M = 1`) codes, decoding error is `0`. -/
@[simp, grind =] theorem blockAvgError_one (pS : PMF S) (pY : X → S → PMF Y)
    (C : CausalStateBlockCode S X Y n 1 K) : C.blockAvgError pS pY Nat.one_pos = 0 := by
  have hempty : ({z : Fin 1 × Fin K × (Fin n → S) × (Fin n → Y) |
      C.decoder z.2.2.2 ≠ z.1} : Set _) = ∅ := by
    ext z; simp [Subsingleton.elim (C.decoder z.2.2.2) z.1]
  simp [blockAvgError_def, hempty]

/-- Normalized block energy-state uncertainty reduction
$\Delta = \frac{1}{n} I_2(S^n; Y^n)$ in bits per channel use (and `0` at `n = 0`). -/
def blockESUReduction [Fintype S] [Fintype Y] (pS : PMF S) (pY : X → S → PMF Y) (hM : 0 < M)
    (C : CausalStateBlockCode S X Y n M K) : ℝ :=
  condMutualInfoRVBits (C.blockStateOutputPMF pS pY hM) Prod.fst Prod.snd (fun _ ↦ ()) /
    (n : ℝ)

/-- Definitional unfolding of `blockESUReduction`. -/
lemma blockESUReduction_def [Fintype S] [Fintype Y] (pS : PMF S) (pY : X → S → PMF Y)
    (hM : 0 < M) (C : CausalStateBlockCode S X Y n M K) :
    C.blockESUReduction pS pY hM =
      condMutualInfoRVBits (C.blockStateOutputPMF pS pY hM) Prod.fst Prod.snd (fun _ ↦ ()) /
        (n : ℝ) := by rfl

/-- Nonnegativity of normalized block ESU reduction `0 ≤ C.blockESUReduction pS pY hM`. -/
theorem blockESUReduction_nonneg [Fintype S] [Fintype Y] (pS : PMF S) (pY : X → S → PMF Y)
    (hM : 0 < M) (C : CausalStateBlockCode S X Y n M K) : 0 ≤ C.blockESUReduction pS pY hM :=
  div_nonneg (condMutualInfoRVBits_nonneg _ _ _ _) (Nat.cast_nonneg n)

end Laws

end CausalStateBlockCode

section AchievabilityPredicates

variable {S X Y : Type*}

/-- Operational causal-state amplification achievability for `(pS, pY)`:
`(R, Δ_a)` is achievable if `R, Δ_a ≥ 0` and there exists a sequence of causal block codes with
vanishing average error, asymptotic rate at least `R`, and asymptotic normalized state mutual
information `I_2(S^n; Y^n) / n` at least `Δ_a`. -/
def IsCausalStateAmpAchievable [Fintype S] [Fintype Y] (pS : PMF S) (pY : X → S → PMF Y)
    (R Δ_a : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ Δ_a ∧
  ∃ (M K : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, CausalStateBlockCode S X Y n (M n) (K n)),
    Tendsto (fun n ↦ (C n).blockAvgError pS pY (hM n)) atTop (nhds 0) ∧
    ∀ ε > 0, ∀ᶠ n in atTop,
      R - ε ≤ Real.logb 2 (M n) / (n : ℝ) ∧
      Δ_a - ε ≤ (C n).blockESUReduction pS pY (hM n)

/-- Deterministic causal-state amplification achievability (`IsDeterministic`). -/
def IsDetCausalStateAmpAchievable [Fintype S] [Fintype Y] (pS : PMF S) (pY : X → S → PMF Y)
    (R Δ_a : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ Δ_a ∧
  ∃ (M K : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, CausalStateBlockCode S X Y n (M n) (K n)),
    (∀ n, (C n).IsDeterministic) ∧
    Tendsto (fun n ↦ (C n).blockAvgError pS pY (hM n)) atTop (nhds 0) ∧
    ∀ ε > 0, ∀ᶠ n in atTop,
      R - ε ≤ Real.logb 2 (M n) / (n : ℝ) ∧
      Δ_a - ε ≤ (C n).blockESUReduction pS pY (hM n)

/-- Every deterministic-achievable state amplification pair is operationally achievable. -/
theorem IsDetCausalStateAmpAchievable.isCausalStateAmpAchievable [Fintype S] [Fintype Y]
    {pS : PMF S} {pY : X → S → PMF Y} {R Δ_a : ℝ}
    (h : IsDetCausalStateAmpAchievable pS pY R Δ_a) :
    IsCausalStateAmpAchievable pS pY R Δ_a := by
  rcases h with ⟨hR, hΔ, M, K, hM, C, _, herr, hlim⟩
  exact ⟨hR, hΔ, M, K, hM, C, herr, hlim⟩

/-- Operational causal-state masking achievability for `(pS, pY)`:
`(R, Δ_m)` is achievable if `R ≥ 0` and there exists a sequence of causal block codes with
vanishing average error, asymptotic rate at least `R`, and asymptotic normalized state mutual
information `I_2(S^n; Y^n) / n` at most `Δ_m`. -/
def IsCausalStateMaskAchievable [Fintype S] [Fintype Y] (pS : PMF S) (pY : X → S → PMF Y)
    (R Δ_m : ℝ) : Prop :=
  0 ≤ R ∧
  ∃ (M K : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, CausalStateBlockCode S X Y n (M n) (K n)),
    Tendsto (fun n ↦ (C n).blockAvgError pS pY (hM n)) atTop (nhds 0) ∧
    ∀ ε > 0, ∀ᶠ n in atTop,
      R - ε ≤ Real.logb 2 (M n) / (n : ℝ) ∧
      (C n).blockESUReduction pS pY (hM n) ≤ Δ_m + ε

/-- Deterministic causal-state masking achievability (`IsDeterministic`). -/
def IsDetCausalStateMaskAchievable [Fintype S] [Fintype Y] (pS : PMF S) (pY : X → S → PMF Y)
    (R Δ_m : ℝ) : Prop :=
  0 ≤ R ∧
  ∃ (M K : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, CausalStateBlockCode S X Y n (M n) (K n)),
    (∀ n, (C n).IsDeterministic) ∧
    Tendsto (fun n ↦ (C n).blockAvgError pS pY (hM n)) atTop (nhds 0) ∧
    ∀ ε > 0, ∀ᶠ n in atTop,
      R - ε ≤ Real.logb 2 (M n) / (n : ℝ) ∧
      (C n).blockESUReduction pS pY (hM n) ≤ Δ_m + ε

/-- Every deterministic-achievable state masking pair is operationally achievable. -/
theorem IsDetCausalStateMaskAchievable.isCausalStateMaskAchievable [Fintype S] [Fintype Y]
    {pS : PMF S} {pY : X → S → PMF Y} {R Δ_m : ℝ}
    (h : IsDetCausalStateMaskAchievable pS pY R Δ_m) :
    IsCausalStateMaskAchievable pS pY R Δ_m := by
  rcases h with ⟨hR, M, K, hM, C, _, herr, hlim⟩
  exact ⟨hR, M, K, hM, C, herr, hlim⟩

private lemma diagonalize_nat_family {P : ℕ → ℕ → Prop}
    (hP : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, P (k + 1) n) :
    ∃ (κ : ℕ → ℕ),
      (∀ᶠ n in atTop, P (κ n) n) ∧ Tendsto κ atTop atTop := by
  classical
  choose N₀ hN₀ using hP
  let N : ℕ → ℕ := Nat.rec 0 fun k acc ↦ max (acc + 1) (N₀ k)
  have hN_strict : ∀ k, N k < N (k + 1) := fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ hN_strict
  have hN_bound : ∀ k n, N (k + 1) ≤ n → P (k + 1) n := fun k n hn ↦
    hN₀ k n ((le_max_right _ _).trans hn)
  have hN_le : ∀ k, k ≤ N k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hN_strict k))
  let hex_n : ∀ n : ℕ, ∃ k : ℕ, n < N (k + 1) := fun n ↦ ⟨n, by have := hN_le (n + 1); omega⟩
  let κ : ℕ → ℕ := fun n ↦ Nat.find (hex_n n)
  refine ⟨κ, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (N 1)] with n hn
    have hnot : ¬ n < N 1 := not_lt.mpr hn
    have hspec : n < N (κ n + 1) := Nat.find_spec (hex_n n)
    have hk_pos : 0 < κ n := by
      by_contra hk0
      have h0 : κ n = 0 := by omega
      rw [h0] at hspec; exact hnot hspec
    have hmin := Nat.find_min (hex_n n) (show κ n - 1 < κ n by omega)
    have hge : N ((κ n - 1) + 1) ≤ n := not_lt.mp hmin
    rw [show κ n = (κ n - 1) + 1 by omega]
    exact hN_bound (κ n - 1) n hge
  · rw [tendsto_atTop_atTop]
    intro B
    refine ⟨N (B + 1), fun n hn ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hspec : n < N (κ n + 1) := Nat.find_spec (hex_n n)
    have hmono := hN_mono.monotone (show κ n + 1 ≤ B + 1 by omega)
    omega

private lemma diagonalize_causal_codes {S X Y : Type*}
    (pS : PMF S) (pY : X → S → PMF Y)
    (Q : ∀ ⦃n M K : ℕ⦄, 0 < M → CausalStateBlockCode S X Y n M K → ℝ → Prop)
    (D : ∀ ⦃n M K : ℕ⦄, CausalStateBlockCode S X Y n M K → Prop)
    (hQ_mono : ∀ ⦃n M K : ℕ⦄ (hM : 0 < M) (C : CausalStateBlockCode S X Y n M K)
      {ε₁ ε₂ : ℝ}, ε₁ ≤ ε₂ → Q hM C ε₁ → Q hM C ε₂)
    (h : ∀ ε > 0, ∃ (M K : ℕ → ℕ) (hM : ∀ n, 0 < M n)
      (C : ∀ n, CausalStateBlockCode S X Y n (M n) (K n)),
        (∀ n, D (C n)) ∧
        Tendsto (fun n ↦ (C n).blockAvgError pS pY (hM n)) atTop (nhds 0) ∧
        ∀ᶠ n in atTop, Q (hM n) (C n) ε) :
    ∃ (M K : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, CausalStateBlockCode S X Y n (M n) (K n)),
      (∀ n, D (C n)) ∧
      Tendsto (fun n ↦ (C n).blockAvgError pS pY (hM n)) atTop (nhds 0) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, Q (hM n) (C n) ε := by
  have hex : ∀ k : ℕ, ∃ (M K : ℕ → ℕ) (hM : ∀ n, 0 < M n)
      (C : ∀ n, CausalStateBlockCode S X Y n (M n) (K n)),
        (∀ n, D (C n)) ∧
        Tendsto (fun n ↦ (C n).blockAvgError pS pY (hM n)) atTop (nhds 0) ∧
        ∀ᶠ n in atTop, Q (hM n) (C n) (1 / ((k : ℝ) + 1)) := fun k ↦
    h (1 / ((k : ℝ) + 1)) (by positivity)
  choose Mf Kf hMf Cf hDf herrf hlimf using hex
  have hP : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (Cf k n).blockAvgError pS pY (hMf k n) ≤ 1 / ((k : ℝ) + 1) ∧
      Q (hMf k n) (Cf k n) (1 / ((k : ℝ) + 1)) := by
    intro k
    have he1 : ∀ᶠ n in atTop,
        (Cf k n).blockAvgError pS pY (hMf k n) < 1 / ((k : ℝ) + 1) :=
      (herrf k).eventually (gt_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hlimf k).and he1)
    exact ⟨N, fun n hn ↦ ⟨(hN n hn).2.le, (hN n hn).1⟩⟩
  obtain ⟨κ, hκP, hκtop⟩ := diagonalize_nat_family (P := fun k n ↦
    k ≥ 1 ∧ (Cf (k - 1) n).blockAvgError pS pY (hMf (k - 1) n) ≤ 1 / (k : ℝ) ∧
    Q (hMf (k - 1) n) (Cf (k - 1) n) (1 / (k : ℝ))) (fun k ↦ by
      rcases hP k with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ⟨by omega, ?_⟩⟩
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      exact hN n hn)
  refine ⟨fun n ↦ Mf (κ n - 1) n, fun n ↦ Kf (κ n - 1) n,
    fun n ↦ hMf (κ n - 1) n, fun n ↦ Cf (κ n - 1) n, fun n ↦ hDf (κ n - 1) n, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hε
    have hbig : ∀ᶠ n in atTop, K₀ + 1 ≤ κ n := hκtop.eventually_ge_atTop (K₀ + 1)
    refine eventually_atTop.mp ?_
    filter_upwards [hκP, hbig] with n hkn hbig_n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (CausalStateBlockCode.blockAvgError_nonneg _ _ _ _)]
    have hle : (1 : ℝ) / (κ n : ℝ) ≤ 1 / ((K₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hbig_n)
    exact lt_of_le_of_lt hkn.2.1 (hle.trans_lt hK₀)
  · intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hε
    have hbig : ∀ᶠ n in atTop, K₀ + 1 ≤ κ n := hκtop.eventually_ge_atTop (K₀ + 1)
    filter_upwards [hκP, hbig] with n hkn hbig_n
    have hle : (1 : ℝ) / (κ n : ℝ) ≤ ε :=
      ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hbig_n)).trans_lt hK₀).le
    exact hQ_mono (hMf (κ n - 1) n) (Cf (κ n - 1) n) hle hkn.2.2

/-- Diagonalization lemma for `IsCausalStateAmpAchievable`: if for every `ε > 0` there is an
`ε`-good causal code sequence, then `(R, Δ_a)` is operationally achievable by a single sequence. -/
theorem isCausalStateAmpAchievable_of_eps [Fintype S] [Fintype Y]
    {pS : PMF S} {pY : X → S → PMF Y} {R Δ_a : ℝ} (hR : 0 ≤ R) (hΔ : 0 ≤ Δ_a)
    (h : ∀ ε > 0, ∃ (M K : ℕ → ℕ) (hM : ∀ n, 0 < M n)
      (C : ∀ n, CausalStateBlockCode S X Y n (M n) (K n)),
        Tendsto (fun n ↦ (C n).blockAvgError pS pY (hM n)) atTop (nhds 0) ∧
        ∀ᶠ n in atTop,
          R - ε ≤ Real.logb 2 (M n) / (n : ℝ) ∧
          Δ_a - ε ≤ (C n).blockESUReduction pS pY (hM n)) :
    IsCausalStateAmpAchievable pS pY R Δ_a := by
  refine ⟨hR, hΔ, ?_⟩
  obtain ⟨M, K, hM, C, _, herr, hlim⟩ := diagonalize_causal_codes pS pY
    (fun {n M _} hM C ε ↦ R - ε ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧
      Δ_a - ε ≤ C.blockESUReduction pS pY hM)
    (fun {_ _ _} _ ↦ True)
    (fun _ _ _ _ _ _ _ hle ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)
    (fun ε hε ↦ by
      rcases h ε hε with ⟨M, K, hM, C, herr, hlim⟩
      exact ⟨M, K, hM, C, fun _ ↦ trivial, herr, hlim⟩)
  exact ⟨M, K, hM, C, herr, hlim⟩

/-- Diagonalization lemma for `IsDetCausalStateAmpAchievable`. -/
theorem isDetCausalStateAmpAchievable_of_eps [Fintype S] [Fintype Y]
    {pS : PMF S} {pY : X → S → PMF Y} {R Δ_a : ℝ} (hR : 0 ≤ R) (hΔ : 0 ≤ Δ_a)
    (h : ∀ ε > 0, ∃ (M K : ℕ → ℕ) (hM : ∀ n, 0 < M n)
      (C : ∀ n, CausalStateBlockCode S X Y n (M n) (K n)),
        (∀ n, (C n).IsDeterministic) ∧
        Tendsto (fun n ↦ (C n).blockAvgError pS pY (hM n)) atTop (nhds 0) ∧
        ∀ᶠ n in atTop,
          R - ε ≤ Real.logb 2 (M n) / (n : ℝ) ∧
          Δ_a - ε ≤ (C n).blockESUReduction pS pY (hM n)) :
    IsDetCausalStateAmpAchievable pS pY R Δ_a := by
  refine ⟨hR, hΔ, ?_⟩
  exact diagonalize_causal_codes pS pY
    (fun {n M _} hM C ε ↦ R - ε ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧
      Δ_a - ε ≤ C.blockESUReduction pS pY hM)
    (fun {_ _ _} C ↦ C.IsDeterministic)
    (fun _ _ _ _ _ _ _ hle ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)
    h

/-- Diagonalization lemma for `IsCausalStateMaskAchievable`. -/
theorem isCausalStateMaskAchievable_of_eps [Fintype S] [Fintype Y]
    {pS : PMF S} {pY : X → S → PMF Y} {R Δ_m : ℝ} (hR : 0 ≤ R)
    (h : ∀ ε > 0, ∃ (M K : ℕ → ℕ) (hM : ∀ n, 0 < M n)
      (C : ∀ n, CausalStateBlockCode S X Y n (M n) (K n)),
        Tendsto (fun n ↦ (C n).blockAvgError pS pY (hM n)) atTop (nhds 0) ∧
        ∀ᶠ n in atTop,
          R - ε ≤ Real.logb 2 (M n) / (n : ℝ) ∧
          (C n).blockESUReduction pS pY (hM n) ≤ Δ_m + ε) :
    IsCausalStateMaskAchievable pS pY R Δ_m := by
  refine ⟨hR, ?_⟩
  obtain ⟨M, K, hM, C, _, herr, hlim⟩ := diagonalize_causal_codes pS pY
    (fun {n M _} hM C ε ↦ R - ε ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧
      C.blockESUReduction pS pY hM ≤ Δ_m + ε)
    (fun {_ _ _} _ ↦ True)
    (fun _ _ _ _ _ _ _ hle ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)
    (fun ε hε ↦ by
      rcases h ε hε with ⟨M, K, hM, C, herr, hlim⟩
      exact ⟨M, K, hM, C, fun _ ↦ trivial, herr, hlim⟩)
  exact ⟨M, K, hM, C, herr, hlim⟩

/-- Diagonalization lemma for `IsDetCausalStateMaskAchievable`. -/
theorem isDetCausalStateMaskAchievable_of_eps [Fintype S] [Fintype Y]
    {pS : PMF S} {pY : X → S → PMF Y} {R Δ_m : ℝ} (hR : 0 ≤ R)
    (h : ∀ ε > 0, ∃ (M K : ℕ → ℕ) (hM : ∀ n, 0 < M n)
      (C : ∀ n, CausalStateBlockCode S X Y n (M n) (K n)),
        (∀ n, (C n).IsDeterministic) ∧
        Tendsto (fun n ↦ (C n).blockAvgError pS pY (hM n)) atTop (nhds 0) ∧
        ∀ᶠ n in atTop,
          R - ε ≤ Real.logb 2 (M n) / (n : ℝ) ∧
          (C n).blockESUReduction pS pY (hM n) ≤ Δ_m + ε) :
    IsDetCausalStateMaskAchievable pS pY R Δ_m := by
  refine ⟨hR, ?_⟩
  exact diagonalize_causal_codes pS pY
    (fun {n M _} hM C ε ↦ R - ε ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧
      C.blockESUReduction pS pY hM ≤ Δ_m + ε)
    (fun {_ _ _} C ↦ C.IsDeterministic)
    (fun _ _ _ _ _ _ _ hle ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)
    h

end AchievabilityPredicates

end OperationalBlockCodes

end InformationTheory

end
