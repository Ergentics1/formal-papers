module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Conditional Mutual Information, Markov Chain Data Processing, and AWGN Bounds

Conditional mutual information $I_P(X; Y \mid Z)$ on general standard Borel measurable spaces via
kernel disintegration, the mutual-information chain rule $I_P(X; (Y, Z)) = I_P(X; Z) +
I_P(X; Y \mid Z)$, symmetry, nonnegativity, vanishing under conditional independence and exogenous
noise channels, conditional data-processing inequalities along Markov chains, the discrete-input
entropy upper bound $I_P(X; Y \mid Z) \le H_{P,\mathbb{R}}(X)$, and the multi-letter scalar AWGN
capacity upper bound $I(\mu, \kappa_{\mathrm{AWGN}}) \le \frac{q}{2}\log(1 + P/\sigma^2)$.

## Main declarations

* `InformationTheory.condMutualInfoRV`, `InformationTheory.condMutualInfoRV_def`,
  `InformationTheory.condMutualInfoRV_comm`: conditional mutual information $I_P(X; Y \mid Z)$ and
  its symmetry in $(X, Y)$.
* `InformationTheory.mutualInfoRV_prod_right_eq_add`,
  `InformationTheory.mutualInfoRV_prod_left_eq_add`: exact chain rule for mutual information
  $I_P(X; (Y, Z)) = I_P(X; Z) + I_P(X; Y \mid Z)$.
* `InformationTheory.condMutualInfoRV_eq_zero_of_indepFun`,
  `InformationTheory.condMutualInfoRV_eq_zero_of_indepFun_of_comp`,
  `InformationTheory.condMutualInfoRV_comp_right_le`,
  `InformationTheory.condMutualInfoRV_comp_left_le`,
  `InformationTheory.condMutualInfoRV_prod_right_eq_add`,
  `InformationTheory.condMutualInfoRV_le_of_condMutualInfoRV_eq_zero`,
  `InformationTheory.condMutualInfoRV_eq_of_condMutualInfoRV_eq_zero`,
  `InformationTheory.mutualInfoRV_le_condMutualInfoRV_of_indepFun`: conditional independence
  vanishing, exogenous noise Markov chains, deterministic and Markov-chain conditional data
  processing, and conditioning gain under independence.
* `InformationTheory.condMutualInfoRV_le_ofReal_shannonEntropyRVReal`,
  `InformationTheory.toReal_condMutualInfoRV_le_shannonEntropyRVReal`: discrete-input Shannon
  entropy upper bound on conditional mutual information.
* `InformationTheory.awgnKernel`, `InformationTheory.channelMutualInfo_pi_gaussianReal_le`:
  $q$-letter scalar AWGN Markov kernel and capacity upper bound under per-coordinate variance
  constraints.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open PaperLib.InformationTheory (channelMutualInfo)
open scoped ENNReal NNReal

namespace InformationTheory

section ConditionalMutualInfo

variable {α β γ δ η Ω : Type*}
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ]
  [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
  [MeasurableSpace η]
  [MeasurableSpace Ω]

/-- The **conditional mutual information** $I_P(X; Y \mid Z) \in [0, \infty]$ of two random
variables $X : \Omega \to \alpha$ and $Y : \Omega \to \beta$ given $Z : \Omega \to \gamma$ under a
measure $P$, defined by disintegrating the joint law of $(Z, (X, Y))$ along $Z$ and integrating the
fiberwise mutual information $I(P_{(X,Y)\mid Z=z})$ against $Z_\# P$. -/
def condMutualInfoRV (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ≥0∞ :=
  let ρ := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  ∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst

/-- Definitional unfolding of `condMutualInfoRV`. -/
theorem condMutualInfoRV_def (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    condMutualInfoRV X Y Z P =
      let ρ := P.map fun ω ↦ (Z ω, (X ω, Y ω))
      ∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst := rfl

omit [Nonempty α] [Nonempty β] in
private lemma measurable_mutualInfo_kernel {κ : Kernel γ (α × β)} [IsFiniteKernel κ] :
    Measurable fun z ↦ mutualInfo (κ z) := by
  have heq : (fun z ↦ mutualInfo (κ z)) =
      fun z ↦ klDiv (κ z) (Kernel.prod (Kernel.fst κ) (Kernel.snd κ) z) := by
    ext z
    rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]
    rfl
  rw [heq]
  exact Kernel.measurable_klDiv κ (Kernel.prod (Kernel.fst κ) (Kernel.snd κ))

private lemma klDiv_map_measurableEquiv' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- Conditional mutual information is symmetric in its first two random-variable arguments. -/
theorem condMutualInfoRV_comm {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV X Y Z P = condMutualInfoRV Y X Z P := by
  let ρ₁ := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  let ρ₂ := P.map fun ω ↦ (Z ω, (Y ω, X ω))
  have : IsFiniteMeasure ρ₁ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ρ₂ := Measure.isFiniteMeasure_map _ _
  have hρ₂ : ρ₂ = ρ₁.map (Prod.map id Prod.swap) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_id.prodMap measurable_swap).aemeasurable (hZ.prodMk (hX.prodMk hY))]
    rfl
  have hfst : ρ₂.fst = ρ₁.fst := by
    rw [hρ₂, Measure.fst, Measure.map_map measurable_fst (measurable_id.prodMap measurable_swap)]
    rfl
  have hcomp : ρ₂ = ρ₂.fst ⊗ₘ (ρ₁.condKernel.map Prod.swap) := by
    rw [hfst, hρ₂]
    conv_lhs => rw [← ρ₁.disintegrate ρ₁.condKernel]
    ext s hs
    rw [Measure.map_apply (measurable_id.prodMap measurable_swap) hs,
      Measure.compProd_apply hs, Measure.compProd_apply
        ((measurable_id.prodMap measurable_swap) hs)]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.map_apply _ measurable_swap,
      Measure.map_apply measurable_swap (measurable_prodMk_left hs)]
    rfl
  have hae := eq_condKernel_of_measure_eq_compProd (ρ₁.condKernel.map Prod.swap) hcomp
  dsimp only [condMutualInfoRV]
  rw [hfst]
  refine lintegral_congr_ae ?_
  filter_upwards [hfst ▸ hae] with z hz
  rw [← hz, Kernel.map_apply _ measurable_swap, mutualInfo_swap]

/-- **Chain rule for mutual information**: for almost-everywhere measurable random variables
$X, Y, Z$ under a probability measure $P$,
$I_P(X; (Y, Z)) = I_P(X; Z) + I_P(X; Y \mid Z)$. -/
theorem mutualInfoRV_prod_right_eq_add {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) :
    mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P =
      mutualInfoRV X Z P + condMutualInfoRV X Y Z P := by
  let ρ := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  have hm_ρ : AEMeasurable (fun ω ↦ (Z ω, (X ω, Y ω))) P := hZ.prodMk (hX.prodMk hY)
  have hm_joint : AEMeasurable (fun ω ↦ (X ω, (Y ω, Z ω))) P := hX.prodMk (hY.prodMk hZ)
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm_ρ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map fun ω ↦ (X ω, (Y ω, Z ω))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm_joint MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let e : α × (β × γ) ≃ᵐ γ × (α × β) :=
    { toEquiv :=
        { toFun := fun p ↦ (p.2.2, (p.1, p.2.1))
          invFun := fun q ↦ (q.2.1, (q.2.2, q.1))
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      measurable_toFun := measurable_snd.snd.prodMk (measurable_fst.prodMk measurable_snd.fst)
      measurable_invFun := measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst) }
  have hmap_joint : (P.map fun ω ↦ (X ω, (Y ω, Z ω))).map e = ρ := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hm_joint]
    rfl
  let κY : Kernel γ β := Kernel.snd ρ.condKernel
  let η : Kernel γ (α × β) := Kernel.prod (Kernel.const γ (P.map X)) κY
  have hYZ : (P.map fun ω ↦ (X ω, (Y ω, Z ω))).snd = (ρ.fst ⊗ₘ κY).map Prod.swap := by
    rw [Measure.snd_map_prodMk₀ hX (hY.prodMk hZ)]
    have hproj : P.map (fun ω ↦ (Y ω, Z ω)) = ρ.map (fun q ↦ (q.2.2, q.1)) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        (measurable_snd.snd.prodMk measurable_fst).aemeasurable hm_ρ]
      rfl
    rw [hproj]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    ext s hs
    rw [Measure.map_apply (measurable_snd.snd.prodMk measurable_fst) hs,
      Measure.map_apply measurable_swap hs,
      Measure.compProd_apply (measurable_swap hs),
      Measure.compProd_apply ((measurable_snd.snd.prodMk measurable_fst) hs)]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.snd_apply,
      Measure.map_apply measurable_snd (measurable_prodMk_left (measurable_swap hs))]
    rfl
  have hmap_prod : ((P.map fun ω ↦ (X ω, (Y ω, Z ω))).fst.prod
      (P.map fun ω ↦ (X ω, (Y ω, Z ω))).snd).map e = ρ.fst ⊗ₘ η := by
    rw [Measure.fst_map_prodMk₀ hX (hY.prodMk hZ), hYZ]
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.prod_apply (e.measurable hs),
      Measure.compProd_apply hs]
    have h1 : ∀ x : α,
        ((ρ.fst ⊗ₘ κY).map Prod.swap) (Prod.mk x ⁻¹' (⇑e ⁻¹' s)) =
          ∫⁻ z, κY z {y : β | (z, (x, y)) ∈ s} ∂ρ.fst := fun x ↦ by
      rw [Measure.map_apply measurable_swap (measurable_prodMk_left (e.measurable hs)),
        Measure.compProd_apply (measurable_swap (measurable_prodMk_left (e.measurable hs)))]
      refine lintegral_congr fun z ↦ ?_
      congr 1
    simp_rw [h1]
    have hmeas_swap : Measurable (fun p : α × γ ↦ κY p.2 {y : β | (p.2, (p.1, y)) ∈ s}) := by
      have hset : MeasurableSet ((fun q : (α × γ) × β ↦ (q.1.2, (q.1.1, q.2))) ⁻¹' s) :=
        (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)) hs
      exact (Kernel.comap κY Prod.snd measurable_snd).measurable_kernel_prodMk_left hset
    rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.prod_apply, Kernel.const_apply, Measure.prod_apply (measurable_prodMk_left hs)]
    refine lintegral_congr fun x ↦ ?_
    congr 1
  rw [mutualInfoRV_def, mutualInfo_def, ← klDiv_map_measurableEquiv' _ _ e, hmap_joint,
    hmap_prod]
  conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
  rw [TauCeti.klDiv_compProd_eq_add_lintegral, Measure.fst_compProd, klDiv_self, zero_add]
  have hpoint : ∀ z : γ,
      klDiv (ρ.condKernel z) (η z) =
        mutualInfo (ρ.condKernel z) + klDiv (ρ.condKernel z).fst (P.map X) := fun z ↦ by
    rw [Kernel.prod_apply, Kernel.const_apply, Kernel.snd_apply]
    exact klDiv_prod_snd_eq_mutualInfo_add (ρ.condKernel z) (P.map X)
  simp_rw [hpoint]
  rw [lintegral_add_left measurable_mutualInfo_kernel]
  have hfst_term : ∫⁻ z, klDiv (ρ.condKernel z).fst (P.map X) ∂ρ.fst = mutualInfoRV X Z P := by
    have hXZ : P.map (fun ω ↦ (Z ω, X ω)) = ρ.fst ⊗ₘ Kernel.fst ρ.condKernel := by
      have hproj : P.map (fun ω ↦ (Z ω, X ω)) = ρ.map (Prod.map id Prod.fst) := by
        rw [AEMeasurable.map_map_of_aemeasurable
          (measurable_id.prodMap measurable_fst).aemeasurable hm_ρ]
        rfl
      rw [hproj]
      conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
      ext s hs
      rw [Measure.map_apply (measurable_id.prodMap measurable_fst) hs,
        Measure.compProd_apply hs, Measure.compProd_apply
          ((measurable_id.prodMap measurable_fst) hs)]
      refine lintegral_congr fun z ↦ ?_
      rw [Kernel.fst_apply, Measure.map_apply measurable_fst (measurable_prodMk_left hs)]
      rfl
    have hprod_term : ρ.fst.prod (P.map X) = ρ.fst ⊗ₘ Kernel.const γ (P.map X) :=
      (Measure.compProd_const).symm
    have hkl : ∫⁻ z, klDiv (ρ.condKernel z).fst (P.map X) ∂ρ.fst =
        klDiv (ρ.fst ⊗ₘ Kernel.fst ρ.condKernel) (ρ.fst ⊗ₘ Kernel.const γ (P.map X)) := by
      rw [TauCeti.klDiv_compProd_right]
      refine lintegral_congr fun z ↦ ?_
      rw [Kernel.fst_apply, Kernel.const_apply]
      rfl
    have hfst_eq : (P.map fun ω ↦ (Z ω, X ω)).fst = ρ.fst := by
      rw [Measure.fst_map_prodMk₀ hZ hX, Measure.fst_map_prodMk₀ hZ (hX.prodMk hY)]
    have hsnd_eq : (P.map fun ω ↦ (Z ω, X ω)).snd = P.map X :=
      Measure.snd_map_prodMk₀ hZ hX
    rw [hkl, ← hXZ, ← hprod_term, ← hfst_eq, ← hsnd_eq, ← mutualInfo_def, ← mutualInfoRV_def,
      mutualInfoRV_comm hZ hX]
  rw [hfst_term, add_comm]
  rfl

/-- Symmetric chain rule for mutual information:
$I_P((X, Z); Y) = I_P(Z; Y) + I_P(X; Y \mid Z)$. -/
theorem mutualInfoRV_prod_left_eq_add {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) :
    mutualInfoRV (fun ω ↦ (X ω, Z ω)) Y P =
      mutualInfoRV Z Y P + condMutualInfoRV X Y Z P := by
  rw [mutualInfoRV_comm (hX.prodMk hZ) hY, mutualInfoRV_prod_right_eq_add hY hX hZ,
    mutualInfoRV_comm hY hZ, condMutualInfoRV_comm hY hX hZ]

/-- If $X$ is independent of $(Y, Z)$ under $P$, then $I_P(X; Y \mid Z) = 0$. -/
theorem condMutualInfoRV_eq_zero_of_indepFun {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) (hind : X ⟂ᵢ[P] fun ω ↦ (Y ω, Z ω)) :
    condMutualInfoRV X Y Z P = 0 := by
  have h0 := (mutualInfoRV_eq_zero_iff_indepFun hX (hY.prodMk hZ)).2 hind
  rw [mutualInfoRV_prod_right_eq_add hX hY hZ, add_eq_zero] at h0
  exact h0.2

/-- **Exogenous-noise Markov chain**: if $N$ is independent of $(A, B)$ under $P$ and
$Y = g(B, N)$ is a measurable function of $(B, N)$, then $I_P(A; Y \mid B) = 0$. -/
theorem condMutualInfoRV_eq_zero_of_indepFun_of_comp {A : Ω → α} {B : Ω → γ} {N : Ω → η}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hN : AEMeasurable N P)
    {g : γ × η → β} (hg : Measurable g) (hind : N ⟂ᵢ[P] fun ω ↦ (A ω, B ω)) :
    condMutualInfoRV A (fun ω ↦ g (B ω, N ω)) B P = 0 := by
  have hgBN : AEMeasurable (fun ω ↦ g (B ω, N ω)) P := hg.comp_aemeasurable (hB.prodMk hN)
  let ρ := P.map fun ω ↦ (B ω, (A ω, g (B ω, N ω)))
  let ρBA := P.map fun ω ↦ (B ω, A ω)
  have hm_ρ : AEMeasurable (fun ω ↦ (B ω, (A ω, g (B ω, N ω)))) P :=
    hB.prodMk (hA.prodMk hgBN)
  have hm_BA : AEMeasurable (fun ω ↦ (B ω, A ω)) P := hB.prodMk hA
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm_ρ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ρBA :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm_BA MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map N) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hN MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let κg : Kernel γ β :=
    Kernel.map (Kernel.prod (Kernel.deterministic id measurable_id) (Kernel.const γ (P.map N))) g
  have hκg : IsMarkovKernel κg := Kernel.IsMarkovKernel.map _ hg
  let κ : Kernel γ (α × β) := Kernel.prod ρBA.condKernel κg
  have hfst : ρ.fst = ρBA.fst := by
    change (P.map fun ω ↦ (B ω, (A ω, g (B ω, N ω)))).fst = (P.map fun ω ↦ (B ω, A ω)).fst
    rw [Measure.fst_map_prodMk₀ hB (hA.prodMk hgBN), Measure.fst_map_prodMk₀ hB hA]
  have hjoint_N : P.map (fun ω ↦ ((B ω, A ω), N ω)) = ρBA.prod (P.map N) := by
    have hswap : (P.map fun ω ↦ (N ω, (A ω, B ω))) = (P.map N).prod (P.map fun ω ↦ (A ω, B ω)) :=
      (indepFun_iff_map_prod_eq_prod_map_map hN (hA.prodMk hB)).1 hind
    have hmap : P.map (fun ω ↦ ((B ω, A ω), N ω)) =
        (P.map fun ω ↦ (N ω, (A ω, B ω))).map (fun q ↦ ((q.2.2, q.2.1), q.1)) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hN.prodMk (hA.prodMk hB))]
      rfl
    rw [hmap, hswap]
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs,
      Measure.prod_apply
        ((by fun_prop : Measurable fun q : η × (α × γ) ↦ ((q.2.2, q.2.1), q.1)) hs),
      Measure.prod_apply hs]
    have hinner : ∀ n : η,
        (P.map fun ω ↦ (A ω, B ω)) {p : α × γ | ((p.2, p.1), n) ∈ s} =
          ∫⁻ x : γ × α, s.indicator 1 (x, n) ∂ρBA := fun n ↦ by
      have hBA : ρBA = (P.map fun ω ↦ (A ω, B ω)).map Prod.swap := by
        rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hA.prodMk hB)]
        rfl
      have hset_swap : MeasurableSet {p : α × γ | ((p.2, p.1), n) ∈ s} :=
        measurable_swap (measurable_prodMk_right hs)
      change (P.map fun ω ↦ (A ω, B ω)) {p | ((p.2, p.1), n) ∈ s} =
        ∫⁻ x : γ × α, ((fun x ↦ (x, n)) ⁻¹' s).indicator 1 x ∂ρBA
      rw [hBA,
        lintegral_map (measurable_one.indicator (measurable_prodMk_right hs)) measurable_swap,
        ← lintegral_indicator_one hset_swap]
      rfl
    have houter : ∀ x : γ × α,
        (P.map N) (Prod.mk x ⁻¹' s) = ∫⁻ n : η, s.indicator 1 (x, n) ∂P.map N := fun x ↦ by
      rw [← lintegral_indicator_one (measurable_prodMk_left hs)]
      rfl
    change ∫⁻ n, (P.map fun ω ↦ (A ω, B ω)) {p : α × γ | ((p.2, p.1), n) ∈ s} ∂P.map N = _
    simp_rw [hinner, houter]
    exact lintegral_lintegral_swap ((measurable_one.indicator hs).comp measurable_swap).aemeasurable
  have hcomp : ρ = ρ.fst ⊗ₘ κ := by
    let ψ : (γ × α) × η → γ × (α × β) := fun q ↦ (q.1.1, (q.1.2, g (q.1.1, q.2)))
    have hψ : Measurable ψ := by fun_prop
    have hρ_map : ρ = (P.map fun ω ↦ ((B ω, A ω), N ω)).map ψ := by
      rw [AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable (hm_BA.prodMk hN)]
      rfl
    change ρ = ρ.fst ⊗ₘ κ
    rw [hfst, hρ_map, hjoint_N]
    conv_lhs => rw [← ρBA.disintegrate ρBA.condKernel]
    ext s hs
    rw [Measure.map_apply hψ hs, Measure.prod_apply (hψ hs),
      Measure.lintegral_compProd (measurable_measure_prodMk_left (hψ hs)),
      Measure.compProd_apply hs]
    refine lintegral_congr fun b ↦ ?_
    rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left hs)]
    refine lintegral_congr fun a ↦ ?_
    dsimp [κg]
    have hg_set : MeasurableSet (g ⁻¹' (Prod.mk a ⁻¹' (Prod.mk b ⁻¹' s))) :=
      hg (measurable_prodMk_left (measurable_prodMk_left hs))
    rw [Kernel.map_apply _ hg,
      Measure.map_apply hg (measurable_prodMk_left (measurable_prodMk_left hs)),
      Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
      Measure.prod_apply hg_set,
      lintegral_dirac' (id b) (measurable_measure_prodMk_left hg_set)]
    rfl
  have hae := eq_condKernel_of_measure_eq_compProd κ hcomp
  rw [condMutualInfoRV_def]
  refine (lintegral_congr_ae (hae.mono fun b hb ↦ ?_)).trans lintegral_zero
  rw [← hb]
  dsimp [κ]
  rw [Kernel.prod_apply, mutualInfo_prod]

/-- **Deterministic post-processing inequality** for conditional mutual information: if
$g : \beta \times \gamma \to \delta$ is measurable, then
$I_P(X; g(Y, Z) \mid Z) \le I_P(X; Y \mid Z)$. -/
theorem condMutualInfoRV_comp_right_le {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    {g : β × γ → δ} (hg : Measurable g) :
    condMutualInfoRV X (fun ω ↦ g (Y ω, Z ω)) Z P ≤ condMutualInfoRV X Y Z P := by
  let ρ := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  let ρ' := P.map fun ω ↦ (Z ω, (X ω, g (Y ω, Z ω)))
  have : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ρ' := Measure.isFiniteMeasure_map _ _
  let φ : γ × (α × β) → γ × (α × δ) := fun p ↦ (p.1, (p.2.1, g (p.2.2, p.1)))
  have hφ : Measurable φ :=
    measurable_fst.prodMk
      (measurable_snd.fst.prodMk (hg.comp (measurable_snd.snd.prodMk measurable_fst)))
  have hρ' : ρ' = ρ.map φ := by
    rw [AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hZ.prodMk (hX.prodMk hY))]
    rfl
  have hfst : ρ'.fst = ρ.fst := by
    rw [hρ', Measure.fst, Measure.map_map measurable_fst hφ]
    rfl
  let κ' : Kernel γ (α × δ) :=
    { toFun := fun z ↦ (ρ.condKernel z).map (Prod.map id fun y ↦ g (y, z))
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        have heq : (fun z ↦ ((ρ.condKernel z).map (Prod.map id fun y ↦ g (y, z))) s) =
            fun z ↦ ρ.condKernel z {q : α × β | (z, (q.1, g (q.2, z))) ∈ Set.univ ×ˢ s} := by
          ext z
          rw [Measure.map_apply (by fun_prop) hs]
          congr 1; ext ⟨x, y⟩; simp
        rw [heq]
        exact Kernel.measurable_kernel_prodMk_left (hφ (MeasurableSet.univ.prod hs)) }
  have hinst : IsMarkovKernel κ' := ⟨fun z ↦
    ⟨by
      dsimp [κ']
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩⟩
  have hcomp : ρ' = ρ'.fst ⊗ₘ κ' := by
    rw [hfst, hρ']
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    ext s hs
    rw [Measure.map_apply hφ hs, Measure.compProd_apply hs, Measure.compProd_apply (hφ hs)]
    refine lintegral_congr fun z ↦ ?_
    dsimp [κ']
    rw [Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
    rfl
  have hae := eq_condKernel_of_measure_eq_compProd κ' hcomp
  dsimp only [condMutualInfoRV]
  rw [hfst]
  refine lintegral_mono_ae ?_
  filter_upwards [hfst ▸ hae] with z hz
  rw [← hz]
  exact mutualInfo_map_prodMap_le (ρ.condKernel z) measurable_id
    (hg.comp (measurable_id.prodMk measurable_const))

/-- **Deterministic pre-processing inequality** for conditional mutual information: if
$f : \alpha \times \gamma \to \delta$ is measurable, then
$I_P(f(X, Z); Y \mid Z) \le I_P(X; Y \mid Z)$. -/
theorem condMutualInfoRV_comp_left_le {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    {f : α × γ → δ} (hf : Measurable f) :
    condMutualInfoRV (fun ω ↦ f (X ω, Z ω)) Y Z P ≤ condMutualInfoRV X Y Z P := by
  have hfXZ : AEMeasurable (fun ω ↦ f (X ω, Z ω)) P := hf.comp_aemeasurable (hX.prodMk hZ)
  rw [condMutualInfoRV_comm hfXZ hY hZ, condMutualInfoRV_comm hX hY hZ]
  exact condMutualInfoRV_comp_right_le hY hX hZ hf

/-- **Conditional chain rule** for conditional mutual information:
$I_P(X; (Y, W) \mid Z) = I_P(X; Y \mid Z) + I_P(X; W \mid (Y, Z))$. -/
theorem condMutualInfoRV_prod_right_eq_add {X : Ω → α} {Y : Ω → β} {W : Ω → δ} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hW : AEMeasurable W P)
    (hZ : AEMeasurable Z P) :
    condMutualInfoRV X (fun ω ↦ (Y ω, W ω)) Z P =
      condMutualInfoRV X Y Z P + condMutualInfoRV X W (fun ω ↦ (Y ω, Z ω)) P := by
  let ρ := P.map fun ω ↦ (Z ω, (X ω, (Y ω, W ω)))
  have hm_ρ : AEMeasurable (fun ω ↦ (Z ω, (X ω, (Y ω, W ω)))) P :=
    hZ.prodMk (hX.prodMk (hY.prodMk hW))
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm_ρ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let e : (β × γ) × (α × δ) ≃ᵐ γ × (α × (β × δ)) :=
    { toEquiv :=
        { toFun := fun p ↦ (p.1.2, (p.2.1, (p.1.1, p.2.2)))
          invFun := fun q ↦ ((q.2.2.1, q.1), (q.2.1, q.2.2.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ ↦ rfl }
      measurable_toFun :=
        measurable_fst.snd.prodMk
          (measurable_snd.fst.prodMk (measurable_fst.fst.prodMk measurable_snd.snd))
      measurable_invFun :=
        (measurable_snd.snd.fst.prodMk measurable_fst).prodMk
          (measurable_snd.fst.prodMk measurable_snd.snd.snd) }
  let κ₀ : Kernel γ (β × (α × δ)) :=
    Kernel.map ρ.condKernel fun q : α × (β × δ) ↦ (q.2.1, (q.1, q.2.2))
  let κ₂ : Kernel (γ × β) (α × δ) := ProbabilityTheory.Kernel.condKernel κ₀
  have hdisj_fiber : ∀ z : γ,
      (ρ.condKernel z).map (fun q : α × (β × δ) ↦ (q.2.1, (q.1, q.2.2))) =
        ((ρ.condKernel z).map (fun q : α × (β × δ) ↦ q.2.1)) ⊗ₘ
          (Kernel.comap κ₂ (fun y : β ↦ (z, y)) (measurable_const.prodMk measurable_id)) := by
    intro z
    have h0 : Kernel.fst κ₀ ⊗ₖ κ₂ = κ₀ := κ₀.disintegrate κ₂
    have h0z := DFunLike.congr_fun h0 z
    have hfst_z : Kernel.fst κ₀ z = (ρ.condKernel z).map (fun q : α × (β × δ) ↦ q.2.1) := by
      rw [Kernel.fst_apply, Kernel.map_apply _ (by fun_prop),
        Measure.map_map measurable_fst (by fun_prop)]
      rfl
    ext s hs
    have h0zs := congrArg (fun m ↦ m s) h0z
    rw [Kernel.compProd_apply hs, Kernel.map_apply _ (by fun_prop), hfst_z] at h0zs
    rw [Measure.compProd_apply hs]
    exact h0zs.symm
  have hYZ_eq : (P.map fun ω ↦ (Y ω, Z ω)) =
      (ρ.fst ⊗ₘ (Kernel.map ρ.condKernel fun q : α × (β × δ) ↦ q.2.1)).map Prod.swap := by
    have hm : (P.map fun ω ↦ (Y ω, Z ω)) = ρ.map (fun q ↦ (q.2.2.1, q.1)) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm_ρ]
      rfl
    rw [hm]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, Measure.map_apply measurable_swap hs,
      Measure.compProd_apply (measurable_swap hs),
      Measure.compProd_apply
        ((by fun_prop : Measurable fun q : γ × (α × (β × δ)) ↦ (q.2.2.1, q.1)) hs)]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.map_apply _ (by fun_prop),
      Measure.map_apply (by fun_prop) (measurable_prodMk_left (measurable_swap hs))]
    rfl
  let κcomap : Kernel (β × γ) (α × δ) :=
    Kernel.comap κ₂ (fun p : β × γ ↦ (p.2, p.1)) (measurable_snd.prodMk measurable_fst)
  have hcomp_prod : (P.map fun ω ↦ ((Y ω, Z ω), (X ω, W ω))) =
      (P.map fun ω ↦ ((Y ω, Z ω), (X ω, W ω))).fst ⊗ₘ κcomap := by
    rw [Measure.fst_map_prodMk₀ (hY.prodMk hZ) (hX.prodMk hW)]
    have hfull : (P.map fun ω ↦ ((Y ω, Z ω), (X ω, W ω))).map e = ρ := by
      rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
        ((hY.prodMk hZ).prodMk (hX.prodMk hW))]
      rfl
    have hinv : P.map (fun ω ↦ ((Y ω, Z ω), (X ω, W ω))) = ρ.map e.symm := by
      rw [← hfull, Measure.map_map e.symm.measurable e.measurable]
      simp
    rw [hinv]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    ext s hs
    rw [Measure.map_apply e.symm.measurable hs]
    have hlhs : ∫⁻ z, ρ.condKernel z {q : α × (β × δ) | e.symm (z, q) ∈ s} ∂ρ.fst =
        ∫⁻ z, ∫⁻ y, κ₂ (z, y) {r : α × δ | ((y, z), r) ∈ s}
          ∂((ρ.condKernel z).map fun q : α × (β × δ) ↦ q.2.1) ∂ρ.fst := by
      refine lintegral_congr fun z ↦ ?_
      have hz := hdisj_fiber z
      have hset : {q : α × (β × δ) | e.symm (z, q) ∈ s} =
          (fun q : α × (β × δ) ↦ (q.2.1, (q.1, q.2.2))) ⁻¹'
            ((fun p : β × (α × δ) ↦ ((p.1, z), p.2)) ⁻¹' s) := by
        ext ⟨x, y, w⟩; rfl
      have hmeas_p : MeasurableSet ((fun p : β × (α × δ) ↦ ((p.1, z), p.2)) ⁻¹' s) :=
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd) hs
      rw [hset, ← Measure.map_apply (by fun_prop) hmeas_p,
        hz, Measure.compProd_apply hmeas_p]
      refine lintegral_congr fun y ↦ ?_
      rw [Kernel.comap_apply]
      rfl
    rw [Measure.compProd_apply (e.symm.measurable hs)]
    change ∫⁻ z, ρ.condKernel z {q : α × (β × δ) | e.symm (z, q) ∈ s} ∂ρ.fst = _
    rw [hlhs, hYZ_eq, Measure.compProd_apply hs, lintegral_map]
    · rw [Measure.lintegral_compProd]
      · refine lintegral_congr fun z ↦ ?_
        rw [Kernel.map_apply _ (by fun_prop)]
        refine lintegral_congr fun y ↦ ?_
        rw [Kernel.comap_apply]
        rfl
      · exact (Kernel.measurable_kernel_prodMk_left hs).comp (measurable_snd.prodMk measurable_fst)
    · exact Kernel.measurable_kernel_prodMk_left hs
    · exact measurable_swap
  have hae := eq_condKernel_of_measure_eq_compProd κcomap hcomp_prod
  have hfiber : ∀ z : γ,
      mutualInfo (ρ.condKernel z) =
        mutualInfo ((ρ.condKernel z).map fun q : α × (β × δ) ↦ (q.1, q.2.1)) +
          ∫⁻ y, mutualInfo (κ₂ (z, y))
            ∂((ρ.condKernel z).map fun q : α × (β × δ) ↦ q.2.1) := fun z ↦ by
    let Q := ρ.condKernel z
    have h1 := mutualInfoRV_prod_right_eq_add (P := Q)
      (X := fun q : α × (β × δ) ↦ q.1) (Y := fun q : α × (β × δ) ↦ q.2.2)
      (Z := fun q : α × (β × δ) ↦ q.2.1)
      measurable_fst.aemeasurable measurable_snd.snd.aemeasurable measurable_snd.fst.aemeasurable
    have hQ_swap : mutualInfo (Q.map fun q : α × (β × δ) ↦ (q.1, (q.2.2, q.2.1))) =
        mutualInfo Q := by
      have h1_le : mutualInfo (Q.map (Prod.map id Prod.swap)) ≤ mutualInfo Q :=
        mutualInfo_map_prodMap_le Q measurable_id measurable_swap
      have h2_le : mutualInfo Q ≤ mutualInfo (Q.map (Prod.map id Prod.swap)) := by
        have hcomp_id : (Prod.map id Prod.swap ∘ Prod.map id Prod.swap :
            α × (β × δ) → α × (β × δ)) = id := by
          ext ⟨x, y, w⟩ <;> rfl
        have hid : Q = (Q.map (Prod.map id Prod.swap)).map (Prod.map id Prod.swap) := by
          rw [Measure.map_map (measurable_id.prodMap measurable_swap)
            (measurable_id.prodMap measurable_swap), hcomp_id, Measure.map_id]
        conv_lhs => rw [hid]
        exact mutualInfo_map_prodMap_le _ measurable_id measurable_swap
      exact le_antisymm h1_le h2_le
    rw [mutualInfoRV_def, mutualInfoRV_def, hQ_swap] at h1
    rw [h1]
    congr 1
    dsimp only [condMutualInfoRV]
    have hQ2 : (Q.map fun q : α × (β × δ) ↦ (q.2.1, (q.1, q.2.2))).fst =
        Q.map fun q : α × (β × δ) ↦ q.2.1 := by
      rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
      rfl
    rw [hQ2]
    refine lintegral_congr_ae ?_
    have hae_z := eq_condKernel_of_measure_eq_compProd
      (Kernel.comap κ₂ (fun y : β ↦ (z, y)) (measurable_const.prodMk measurable_id))
      (hQ2 ▸ hdisj_fiber z)
    filter_upwards [hQ2 ▸ hae_z] with y hy
    rw [← hy, Kernel.comap_apply]
  dsimp only [condMutualInfoRV]
  refine (lintegral_congr fun z ↦ hfiber z).trans ?_
  let κ₁ : Kernel γ (α × β) := Kernel.map ρ.condKernel fun q : α × (β × δ) ↦ (q.1, q.2.1)
  have hκ₁ : IsMarkovKernel κ₁ := Kernel.IsMarkovKernel.map _ (by fun_prop)
  have hκ₁_apply : ∀ z : γ,
      mutualInfo (Measure.map (fun q : α × (β × δ) ↦ (q.1, q.2.1)) (ρ.condKernel z)) =
        mutualInfo (κ₁ z) := fun z ↦ by
    dsimp [κ₁]
    rw [Kernel.map_apply _ (by fun_prop)]
  simp_rw [hκ₁_apply]
  rw [lintegral_add_left (measurable_mutualInfo_kernel (κ := κ₁))]
  congr 1
  · have hXY_Z : (P.map fun ω ↦ (Z ω, (X ω, Y ω))) = ρ.fst ⊗ₘ κ₁ := by
      have hm : (P.map fun ω ↦ (Z ω, (X ω, Y ω))) =
          ρ.map (fun q ↦ (q.1, (q.2.1, q.2.2.1))) := by
        rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm_ρ]
        rfl
      rw [hm]
      conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
      ext s hs
      rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply hs,
        Measure.compProd_apply
          ((by fun_prop : Measurable fun q : γ × (α × (β × δ)) ↦ (q.1, (q.2.1, q.2.2.1))) hs)]
      refine lintegral_congr fun z ↦ ?_
      dsimp [κ₁]
      rw [Kernel.map_apply _ (by fun_prop),
        Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
      rfl
    have hfst1 : (P.map fun ω ↦ (Z ω, (X ω, Y ω))).fst = ρ.fst := by
      rw [hXY_Z, Measure.fst_compProd]
    have hae1 : ∀ᵐ z ∂ρ.fst, κ₁ z = (P.map fun ω ↦ (Z ω, (X ω, Y ω))).condKernel z := by
      rw [← hfst1]
      exact eq_condKernel_of_measure_eq_compProd κ₁ (hXY_Z.trans (by rw [hfst1]))
    rw [hfst1]
    refine lintegral_congr_ae (μ := ρ.fst) ?_
    filter_upwards [hae1] with z hz
    exact congrArg mutualInfo hz
  · refine Eq.trans ?_ (lintegral_congr_ae (hae.mono fun p hp ↦ congrArg mutualInfo hp))
    rw [Measure.fst_map_prodMk₀ (hY.prodMk hZ) (hX.prodMk hW), hYZ_eq, lintegral_map]
    · rw [Measure.lintegral_compProd]
      · refine lintegral_congr fun z ↦ ?_
        rw [Kernel.map_apply _ (by fun_prop)]
        refine lintegral_congr fun y ↦ ?_
        rw [Kernel.comap_apply]
        rfl
      · exact (measurable_mutualInfo_kernel (κ := κcomap)).comp measurable_swap
    · exact measurable_mutualInfo_kernel (κ := κcomap)
    · exact measurable_swap

/-- **Markov-chain conditional data processing**: if $I_P(X; W \mid (Y, Z)) = 0$ (i.e., $X - Y - W$
forms a Markov chain given $Z$), then $I_P(X; W \mid Z) \le I_P(X; Y \mid Z)$. -/
theorem condMutualInfoRV_le_of_condMutualInfoRV_eq_zero {X : Ω → α} {Y : Ω → β} {W : Ω → δ}
    {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hW : AEMeasurable W P)
    (hZ : AEMeasurable Z P) (hmarkov : condMutualInfoRV X W (fun ω ↦ (Y ω, Z ω)) P = 0) :
    condMutualInfoRV X W Z P ≤ condMutualInfoRV X Y Z P := by
  have hproj : condMutualInfoRV X W Z P ≤ condMutualInfoRV X (fun ω ↦ (Y ω, W ω)) Z P :=
    condMutualInfoRV_comp_right_le hX (hY.prodMk hW) hZ (g := fun p ↦ p.1.2) measurable_fst.snd
  rw [condMutualInfoRV_prod_right_eq_add hX hY hW hZ, hmarkov, add_zero] at hproj
  exact hproj

/-- **Two-way Markov-chain conditional mutual information equality**: if both
$I_P(X; W \mid (Y, Z)) = 0$ and $I_P(X; Y \mid (W, Z)) = 0$, then
$I_P(X; W \mid Z) = I_P(X; Y \mid Z)$. -/
theorem condMutualInfoRV_eq_of_condMutualInfoRV_eq_zero {X : Ω → α} {Y : Ω → β} {W : Ω → δ}
    {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hW : AEMeasurable W P)
    (hZ : AEMeasurable Z P) (h1 : condMutualInfoRV X W (fun ω ↦ (Y ω, Z ω)) P = 0)
    (h2 : condMutualInfoRV X Y (fun ω ↦ (W ω, Z ω)) P = 0) :
    condMutualInfoRV X W Z P = condMutualInfoRV X Y Z P :=
  le_antisymm (condMutualInfoRV_le_of_condMutualInfoRV_eq_zero hX hY hW hZ h1)
    (condMutualInfoRV_le_of_condMutualInfoRV_eq_zero hX hW hY hZ h2)

/-- If $X \perp_P Z$, then conditioning on $Z$ cannot decrease mutual information:
$I_P(X; Y) \le I_P(X; Y \mid Z) = I_P(X; (Y, Z))$. -/
theorem mutualInfoRV_le_condMutualInfoRV_of_indepFun {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hind : X ⟂ᵢ[P] Z) :
    mutualInfoRV X Y P ≤ condMutualInfoRV X Y Z P := by
  have h0 : mutualInfoRV X Z P = 0 := (mutualInfoRV_eq_zero_iff_indepFun hX hZ).2 hind
  have hchain := mutualInfoRV_prod_right_eq_add hX hY hZ
  rw [h0, zero_add] at hchain
  rw [← hchain, mutualInfoRV_def, mutualInfoRV_def]
  have hmap : (P.map fun ω ↦ (X ω, Y ω)) =
      (P.map fun ω ↦ (X ω, (Y ω, Z ω))).map (Prod.map id Prod.fst) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_id.prodMap measurable_fst).aemeasurable (hX.prodMk (hY.prodMk hZ))]
    rfl
  rw [hmap]
  exact mutualInfo_map_prodMap_le _ measurable_id measurable_fst

omit [StandardBorelSpace α] [Nonempty α] in
private lemma mutualInfo_le_ofReal_shannonEntropyReal_fst [Fintype α] [MeasurableSingletonClass α]
    (Q : Measure (α × β)) [IsProbabilityMeasure Q] :
    mutualInfo Q ≤ ENNReal.ofReal (shannonEntropyReal Q.fst) := by
  have hdisj : Q = Q.fst ⊗ₘ Q.condKernel := (Q.disintegrate Q.condKernel).symm
  have hprod : Q.fst.prod Q.snd = Q.fst ⊗ₘ Kernel.const α Q.snd := Measure.compProd_const.symm
  rw [mutualInfo_def]
  have hkl_eq : klDiv Q (Q.fst.prod Q.snd) =
      klDiv (Q.fst ⊗ₘ Q.condKernel) (Q.fst ⊗ₘ Kernel.const α Q.snd) := by
    rw [hprod]
    conv_lhs => arg 1; rw [hdisj]
  rw [hkl_eq, TauCeti.klDiv_compProd_right, lintegral_fintype]
  have hterm : ∀ a : α, klDiv (Q.condKernel a) (Kernel.const α Q.snd a) * Q.fst {a} ≤
      ENNReal.ofReal (Real.negMulLog (Q.fst.real {a})) := fun a ↦ by
    rw [Kernel.const_apply]
    by_cases ha : Q.fst {a} = 0
    · simp [ha, Measure.real]
    · have hle_snd : ∀ s, MeasurableSet s → Q.fst {a} * Q.condKernel a s ≤ Q.snd s := by
        intro s hs
        have hcomp := congrArg (fun m : Measure (α × β) ↦ m (Set.univ ×ˢ s)) hdisj
        rw [Measure.compProd_apply (MeasurableSet.univ.prod hs), lintegral_fintype] at hcomp
        have hsnd_eq : Q (Set.univ ×ˢ s) = Q.snd s := by
          rw [Measure.snd_apply hs]
          congr 1; ext ⟨x, y⟩; simp
        rw [hsnd_eq] at hcomp
        have hsub : Q.fst {a} * Q.condKernel a {b | (a, b) ∈ Set.univ ×ˢ s} ≤
            ∑ x : α, Q.fst {x} * Q.condKernel x {b | (x, b) ∈ Set.univ ×ˢ s} :=
          Finset.single_le_sum
            (f := fun x ↦ Q.fst {x} * Q.condKernel x {b | (x, b) ∈ Set.univ ×ˢ s})
            (fun _ _ ↦ bot_le) (Finset.mem_univ a)
        simpa [hcomp, mul_comm] using hsub
      have hac : Q.condKernel a ≪ Q.snd := Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
        have h0 := hle_snd s hs
        rw [hs0, nonpos_iff_eq_zero, mul_eq_zero] at h0
        exact h0.resolve_left ha
      have ha_pos : 0 < Q.fst.real {a} := ENNReal.toReal_pos ha (measure_ne_top _ _)
      have ha_le_one : Q.fst.real {a} ≤ 1 := by
        have hm := measureReal_mono (μ := Q.fst) (Set.subset_univ ({a} : Set α))
        rwa [probReal_univ] at hm
      have hkl_le : klDiv (Q.condKernel a) Q.snd ≤ ENNReal.ofReal (-Real.log (Q.fst.real {a})) := by
        rw [klDiv_eq_lintegral_klFun_of_ac hac]
        have hrn_enn : ∀ᵐ b ∂Q.snd,
            Q.fst {a} * (Q.condKernel a).rnDeriv Q.snd b ≤ 1 := by
          refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
            (measurable_const.mul (Measure.measurable_rnDeriv _ _)) fun E hE _ ↦ ?_
          rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
            Measure.setLIntegral_rnDeriv hac, setLIntegral_one]
          exact hle_snd E hE
        have hrn_snd : ∀ᵐ b ∂Q.snd,
            ((Q.condKernel a).rnDeriv Q.snd b).toReal ≤ (Q.fst.real {a})⁻¹ := by
          filter_upwards [hrn_enn] with b hb
          have hb_enn : (Q.condKernel a).rnDeriv Q.snd b ≤ (Q.fst {a})⁻¹ := by
            simpa using (ENNReal.mul_le_iff_le_inv ha (measure_ne_top _ _)).1 hb
          have hfin : (Q.fst {a})⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr ha
          simpa [Measure.real, ENNReal.toReal_inv] using
            (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin hb_enn) hfin).2 hb_enn
        let r : β → ℝ := fun b ↦ ((Q.condKernel a).rnDeriv Q.snd b).toReal
        have hr_meas : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
        have hr_int : Integrable r Q.snd :=
          (Measure.integrable_toReal_rnDeriv (μ := Q.condKernel a) (ν := Q.snd))
        have hr_integral : ∫ b, r b ∂Q.snd = 1 := by
          rw [Measure.integral_toReal_rnDeriv hac, probReal_univ]
        let C : ℝ := Real.exp (-1) + (Q.fst.real {a})⁻¹ * (-Real.log (Q.fst.real {a}))
        have hrlog_int : Integrable (fun b ↦ r b * Real.log (r b)) Q.snd := by
          refine Integrable.of_bound
            (hr_meas.mul (Real.measurable_log.comp hr_meas)).aestronglyMeasurable C ?_
          filter_upwards [hrn_snd] with b hb
          rw [Real.norm_eq_abs, abs_le]
          have hr_nn : 0 ≤ r b := ENNReal.toReal_nonneg
          have hlow : -Real.exp (-1) ≤ r b * Real.log (r b) := by
            rcases hr_nn.eq_or_lt with hr0 | hrpos
            · have hr0' : r b = 0 := hr0.symm
              rw [hr0', zero_mul]
              exact neg_nonpos.mpr (Real.exp_pos (-1)).le
            · have h1 := Real.add_one_le_exp (-1 + -Real.log (r b))
              rw [add_right_comm (-1) (-Real.log (r b)) 1, neg_add_cancel, zero_add,
                Real.exp_add, Real.exp_neg (Real.log (r b)), Real.exp_log hrpos] at h1
              have h2 := mul_le_mul_of_nonneg_left h1 hrpos.le
              rw [mul_comm (Real.exp (-1)), ← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul] at h2
              linarith
          have hhigh :
              r b * Real.log (r b) ≤ (Q.fst.real {a})⁻¹ * (-Real.log (Q.fst.real {a})) := by
            rcases hr_nn.eq_or_lt with hr0 | hrpos
            · have hr0' : r b = 0 := hr0.symm
              rw [hr0', zero_mul]
              exact mul_nonneg (inv_nonneg.mpr ha_pos.le)
                (neg_nonneg.mpr (Real.log_nonpos ha_pos.le ha_le_one))
            · have hlog : Real.log (r b) ≤ -Real.log (Q.fst.real {a}) := by
                rw [← Real.log_inv]
                exact Real.log_le_log hrpos hb
              exact (mul_le_mul_of_nonneg_left hlog hr_nn).trans
                (mul_le_mul_of_nonneg_right hb
                  (neg_nonneg.mpr (Real.log_nonpos ha_pos.le ha_le_one)))
          constructor
          · linarith [show 0 ≤ (Q.fst.real {a})⁻¹ * (-Real.log (Q.fst.real {a})) by
              exact mul_nonneg (inv_nonneg.mpr ha_pos.le)
                (neg_nonneg.mpr (Real.log_nonpos ha_pos.le ha_le_one))]
          · linarith [Real.exp_pos (-1)]
        have hklFun_int : Integrable (fun b ↦ klFun (r b)) Q.snd := by
          have heq : (fun b ↦ klFun (r b)) = fun b ↦ r b * Real.log (r b) + 1 - r b :=
            funext fun b ↦ rfl
          rw [heq]
          exact (hrlog_int.add (integrable_const 1)).sub hr_int
        have hklFun_nn : ∀ b, 0 ≤ klFun (r b) := fun b ↦ klFun_nonneg ENNReal.toReal_nonneg
        rw [← ofReal_integral_eq_lintegral_ofReal hklFun_int (ae_of_all _ hklFun_nn)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsplit_int : ∫ b, klFun (r b) ∂Q.snd = ∫ b, r b * Real.log (r b) ∂Q.snd := by
          have hsub_int : ∫ b, (r b * Real.log (r b) + 1 - r b) ∂Q.snd =
              (∫ b, (r b * Real.log (r b) + 1) ∂Q.snd) - ∫ b, r b ∂Q.snd :=
            integral_sub (hrlog_int.add (integrable_const 1)) hr_int
          have hadd_int : ∫ b, (r b * Real.log (r b) + 1) ∂Q.snd =
              (∫ b, r b * Real.log (r b) ∂Q.snd) + ∫ _, (1 : ℝ) ∂Q.snd :=
            integral_add hrlog_int (integrable_const 1)
          change ∫ b, (r b * Real.log (r b) + 1 - r b) ∂Q.snd = _
          rw [hsub_int, hadd_int, integral_const, probReal_univ, smul_eq_mul, one_mul, hr_integral]
          ring
        rw [hsplit_int]
        have hae_le : (fun b ↦ r b * Real.log (r b)) ≤ᵐ[Q.snd]
            fun b ↦ r b * (-Real.log (Q.fst.real {a})) := by
          filter_upwards [hrn_snd] with b hb
          rcases (ENNReal.toReal_nonneg (a := (Q.condKernel a).rnDeriv Q.snd b)).eq_or_lt with
            hr0 | hrpos
          · have hr0' : r b = 0 := hr0.symm; simp [hr0']
          · have hlog : Real.log (r b) ≤ -Real.log (Q.fst.real {a}) := by
              rw [← Real.log_inv]
              exact Real.log_le_log hrpos hb
            exact mul_le_mul_of_nonneg_left hlog hrpos.le
        calc ∫ b, r b * Real.log (r b) ∂Q.snd
          _ ≤ ∫ b, r b * (-Real.log (Q.fst.real {a})) ∂Q.snd :=
              integral_mono_ae hrlog_int (hr_int.mul_const _) hae_le
          _ = (∫ b, r b ∂Q.snd) * (-Real.log (Q.fst.real {a})) := integral_mul_const _ _
          _ = -Real.log (Q.fst.real {a}) := by rw [hr_integral, one_mul]
      calc klDiv (Q.condKernel a) Q.snd * Q.fst {a}
        _ ≤ ENNReal.ofReal (-Real.log (Q.fst.real {a})) * Q.fst {a} := by gcongr
        _ = ENNReal.ofReal (-Real.log (Q.fst.real {a})) * ENNReal.ofReal (Q.fst.real {a}) := by
            rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ = ENNReal.ofReal (Real.negMulLog (Q.fst.real {a})) := by
            rw [← ENNReal.ofReal_mul (neg_nonneg.mpr (Real.log_nonpos ha_pos.le ha_le_one)),
              Real.negMulLog]
            ring_nf
  calc ∑ a : α, klDiv (Q.condKernel a) (Kernel.const α Q.snd a) * Q.fst {a}
    _ ≤ ∑ a : α, ENNReal.ofReal (Real.negMulLog (Q.fst.real {a})) :=
        Finset.sum_le_sum fun a _ ↦ hterm a
    _ = ENNReal.ofReal (∑ a : α, Real.negMulLog (Q.fst.real {a})) := by
        refine (ENNReal.ofReal_sum_of_nonneg fun a _ ↦ ?_).symm
        have hle1 : Q.fst.real {a} ≤ 1 := by
          have hm := measureReal_mono (μ := Q.fst) (Set.subset_univ ({a} : Set α))
          rwa [probReal_univ] at hm
        exact Real.negMulLog_nonneg measureReal_nonneg hle1
    _ = ENNReal.ofReal (shannonEntropyReal Q.fst) := rfl

/-- **Discrete-input Shannon entropy upper bound**: when $X$ takes values in a finite space $\alpha$
and $Z$ is standard Borel, $I_P(X; Y \mid Z) \le H_{P,\mathbb{R}}(X)$. -/
theorem condMutualInfoRV_le_ofReal_shannonEntropyRVReal [Fintype α] [MeasurableSingletonClass α]
    [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV X Y Z P ≤ ENNReal.ofReal (shannonEntropyRVReal X P) := by
  have hle : condMutualInfoRV X Y Z P ≤ mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P := by
    rw [mutualInfoRV_prod_right_eq_add hX hY hZ]
    exact le_add_self
  refine hle.trans ?_
  rw [mutualInfoRV_def]
  have : IsProbabilityMeasure (P.map fun ω ↦ (X ω, (Y ω, Z ω))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hX.prodMk (hY.prodMk hZ)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine (mutualInfo_le_ofReal_shannonEntropyReal_fst _).trans_eq ?_
  rw [Measure.fst_map_prodMk₀ hX (hY.prodMk hZ), shannonEntropyRVReal_def]

/-- Real-valued discrete-input Shannon entropy upper bound:
$(I_P(X; Y \mid Z))_{\mathbb{R}} \le H_{P,\mathbb{R}}(X)$. -/
theorem toReal_condMutualInfoRV_le_shannonEntropyRVReal [Fintype α] [MeasurableSingletonClass α]
    [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    (condMutualInfoRV X Y Z P).toReal ≤ shannonEntropyRVReal X P := by
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  exact ENNReal.toReal_le_of_le_ofReal (shannonEntropyReal_nonneg (P.map X))
    (condMutualInfoRV_le_ofReal_shannonEntropyRVReal hX hY hZ)

end ConditionalMutualInfo

section AWGNChannel

private lemma measurable_gaussianReal_left (v : ℝ≥0) :
    Measurable fun m : ℝ ↦ gaussianReal m v := by
  by_cases hv : v = 0
  · subst hv
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [gaussianReal_zero_var, Measure.dirac_apply' _ hs]
    exact measurable_one.indicator hs
  · refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [gaussianReal_apply _ hv s]
    have hpdf : Measurable fun p : ℝ × ℝ ↦ gaussianPDF p.1 v p.2 :=
      ENNReal.measurable_ofReal.comp
        (measurable_uncurry_gaussianPDFReal.comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    exact hpdf.lintegral_prod_right'

/-- The $q$-letter memoryless scalar additive white Gaussian noise (AWGN) Markov kernel
mapping $x \in \mathbb{R}^\iota$ to the product Gaussian law
$\bigotimes_{i \in \iota} \mathcal{N}(x_i, v)$. -/
def awgnKernel (ι : Type*) [Fintype ι] (v : ℝ≥0) : Kernel (ι → ℝ) (ι → ℝ) where
  toFun x := Measure.pi fun i : ι ↦ gaussianReal (x i) v
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    refine MeasurableSpace.induction_on_inter (m := MeasurableSpace.pi)
      (C := fun t _ ↦ Measurable fun x : ι → ℝ ↦
        (Measure.pi fun i : ι ↦ gaussianReal (x i) v) t)
      generateFrom_pi.symm isPiSystem_pi
      (by simp) ?_ ?_ ?_ s hs
    · rintro t ⟨S, hS, rfl⟩
      simp_rw [Measure.pi_pi]
      refine Finset.measurable_prod _ fun i _ ↦ ?_
      exact ((Measure.measurable_coe (hS i trivial)).comp
        (measurable_gaussianReal_left v)).comp (measurable_pi_apply i)
    · intro t ht ih
      simp_rw [measure_compl ht (measure_ne_top _ _), measure_univ]
      exact measurable_const.sub ih
    · intro f hdisj hf ih
      simp_rw [measure_iUnion hdisj hf]
      exact Measurable.tsum ih

instance instIsMarkovKernel_awgnKernel (ι : Type*) [Fintype ι] (v : ℝ≥0) :
    IsMarkovKernel (awgnKernel ι v) :=
  ⟨fun x ↦ by dsimp [awgnKernel]; infer_instance⟩

/-- **Multi-letter scalar AWGN mutual information upper bound**: if each coordinate $X_i$ has
finite second moment and variance $\mathrm{Var}(X_i) \le P$ ($P \ge 0$) across a scalar AWGN
channel with noise variance $v > 0$, then
$I(\mu, \kappa_{\mathrm{AWGN}}) \le \frac{|\iota|}{2} \log(1 + P / v)$. -/
theorem channelMutualInfo_pi_gaussianReal_le {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] {v : ℝ≥0} (hv : v ≠ 0)
    {P : ℝ} (hP : 0 ≤ P)
    (hmem : ∀ i : ι, MemLp (fun x : ι → ℝ ↦ x i) 2 μ)
    (hvar : ∀ i : ι, Var[fun x : ι → ℝ ↦ x i; μ] ≤ P) :
    channelMutualInfo μ (awgnKernel ι v) ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) / 2 * Real.log (1 + P / (v : ℝ))) := by
  classical
  let m : ι → ℝ := fun i ↦ ∫ x : ι → ℝ, x i ∂μ
  let w : ℝ≥0 := v + P.toNNReal
  have hw : w ≠ 0 := add_ne_zero.mpr (Or.inl hv)
  let ν : Measure (ι → ℝ) := Measure.pi fun i : ι ↦ gaussianReal (m i) w
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hw_val : (w : ℝ) = (v : ℝ) + P := by
    simp [w, Real.coe_toNNReal P hP]
  have hw_pos : (0 : ℝ) < (w : ℝ) := by linarith
  have hdual := channelMutualInfo_le_lintegral_klDiv μ (awgnKernel ι v) ν
  have hpoint : ∀ x : ι → ℝ,
      klDiv (awgnKernel ι v x) ν =
        ENNReal.ofReal (∑ i : ι,
          2⁻¹ * (Real.log ((w : ℝ) / (v : ℝ)) +
            ((v : ℝ) + (x i - m i) ^ 2) / (w : ℝ) - 1)) := fun x ↦ by
    dsimp [awgnKernel, ν]
    rw [klDiv_pi_gaussianReal x m (fun _ ↦ hv) (fun _ ↦ hw), Finset.mul_sum]
  simp_rw [hpoint] at hdual
  have hint_coord : ∀ i : ι,
      Integrable (fun x : ι → ℝ ↦
        2⁻¹ * (Real.log ((w : ℝ) / (v : ℝ)) +
          ((v : ℝ) + (x i - m i) ^ 2) / (w : ℝ) - 1)) μ := fun i ↦ by
    have hsq : Integrable (fun x : ι → ℝ ↦ (x i - m i) ^ 2) μ :=
      ((hmem i).sub (memLp_const (m i))).integrable_sq
    have h1 : Integrable (fun x : ι → ℝ ↦ ((v : ℝ) + (x i - m i) ^ 2) / (w : ℝ)) μ :=
      ((integrable_const (v : ℝ)).add hsq).div_const (w : ℝ)
    exact ((integrable_const _).add h1 |>.sub (integrable_const _)).const_mul 2⁻¹
  have hint_sum_eq : ∀ s : Finset ι,
      Integrable (fun x : ι → ℝ ↦ ∑ i ∈ s,
        2⁻¹ * (Real.log ((w : ℝ) / (v : ℝ)) +
          ((v : ℝ) + (x i - m i) ^ 2) / (w : ℝ) - 1)) μ ∧
      ∫ x : ι → ℝ, (∑ i ∈ s,
        2⁻¹ * (Real.log ((w : ℝ) / (v : ℝ)) +
          ((v : ℝ) + (x i - m i) ^ 2) / (w : ℝ) - 1)) ∂μ =
      ∑ i ∈ s, ∫ x : ι → ℝ,
        2⁻¹ * (Real.log ((w : ℝ) / (v : ℝ)) +
          ((v : ℝ) + (x i - m i) ^ 2) / (w : ℝ) - 1) ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hint_coord a).add ih.1, by rw [integral_add (hint_coord a) ih.1, ih.2]⟩
  obtain ⟨hint_sum, hint_eq⟩ := hint_sum_eq Finset.univ
  have hnonneg : ∀ x : ι → ℝ,
      0 ≤ ∑ i : ι,
        2⁻¹ * (Real.log ((w : ℝ) / (v : ℝ)) +
          ((v : ℝ) + (x i - m i) ^ 2) / (w : ℝ) - 1) := fun x ↦ by
    have hkl := toReal_klDiv_pi_gaussianReal x m (fun _ ↦ hv) (fun _ ↦ hw)
    have hkl_nn : 0 ≤ (klDiv (Measure.pi fun i ↦ gaussianReal (x i) v)
        (Measure.pi fun i ↦ gaussianReal (m i) w)).toReal := ENNReal.toReal_nonneg
    rw [hkl, Finset.mul_sum] at hkl_nn
    exact hkl_nn
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sum (ae_of_all _ hnonneg)] at hdual
  refine hdual.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hint_eq]
  have hbound_i : ∀ i : ι,
      ∫ x : ι → ℝ, 2⁻¹ * (Real.log ((w : ℝ) / (v : ℝ)) +
        ((v : ℝ) + (x i - m i) ^ 2) / (w : ℝ) - 1) ∂μ ≤
        2⁻¹ * Real.log (1 + P / (v : ℝ)) := fun i ↦ by
    have hsq : Integrable (fun x : ι → ℝ ↦ (x i - m i) ^ 2) μ :=
      ((hmem i).sub (memLp_const (m i))).integrable_sq
    have h1 : Integrable (fun x : ι → ℝ ↦ ((v : ℝ) + (x i - m i) ^ 2) / (w : ℝ)) μ :=
      ((integrable_const (v : ℝ)).add hsq).div_const (w : ℝ)
    have hsub : ∫ x : ι → ℝ, (Real.log ((w : ℝ) / (v : ℝ)) +
        ((v : ℝ) + (x i - m i) ^ 2) / (w : ℝ) - 1) ∂μ =
        (∫ x : ι → ℝ, (Real.log ((w : ℝ) / (v : ℝ)) +
          ((v : ℝ) + (x i - m i) ^ 2) / (w : ℝ)) ∂μ) - ∫ _, (1 : ℝ) ∂μ :=
      integral_sub ((integrable_const _).add h1) (integrable_const _)
    have hadd : ∫ x : ι → ℝ, (Real.log ((w : ℝ) / (v : ℝ)) +
        ((v : ℝ) + (x i - m i) ^ 2) / (w : ℝ)) ∂μ =
        (∫ _, Real.log ((w : ℝ) / (v : ℝ)) ∂μ) +
          ∫ x : ι → ℝ, ((v : ℝ) + (x i - m i) ^ 2) / (w : ℝ) ∂μ :=
      integral_add (integrable_const _) h1
    rw [integral_const_mul, hsub, hadd, integral_div,
      integral_add (integrable_const _) hsq,
      integral_const, integral_const, integral_const, probReal_univ, smul_eq_mul, one_mul,
      one_smul, one_smul]
    have hvar_eq : ∫ x : ι → ℝ, (x i - m i) ^ 2 ∂μ = Var[fun x : ι → ℝ ↦ x i; μ] := by
      simpa [m] using (variance_eq_integral (hmem i).aemeasurable).symm
    rw [hvar_eq]
    have hquot : ((v : ℝ) + Var[fun x : ι → ℝ ↦ x i; μ]) / (w : ℝ) ≤ 1 := by
      rw [div_le_one hw_pos, hw_val]
      linarith [hvar i]
    have hdiv_eq : (w : ℝ) / (v : ℝ) = 1 + P / (v : ℝ) := by
      rw [hw_val, add_div, div_self hv_pos.ne']
    rw [hdiv_eq]
    linarith
  calc ∑ i : ι, ∫ x : ι → ℝ, 2⁻¹ * (Real.log ((w : ℝ) / (v : ℝ)) +
        ((v : ℝ) + (x i - m i) ^ 2) / (w : ℝ) - 1) ∂μ
    _ ≤ ∑ _i : ι, 2⁻¹ * Real.log (1 + P / (v : ℝ)) := Finset.sum_le_sum fun i _ ↦ hbound_i i
    _ = (Fintype.card ι : ℝ) / 2 * Real.log (1 + P / (v : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

end AWGNChannel

end InformationTheory
end
