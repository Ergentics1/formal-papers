module

public import PaperLib.Topology.Constructions.Quotient.GoodQuotient
public import PaperLib.Topology.Sets.Constructible
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Instances.Rat

import PaperLib.Topology.Constructions.Quotient.OrbitSeparation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Constructible Stability, Analytic-to-Zariski Openness, and Separated Orbifold Quotients

This module develops the group-action, constructibility, analytic-refinement, and orbifold-quotient
foundations of Geometric Invariant Theory (GIT) on `Mathlib`, `TauCeti`, and `PaperLib.Topology`:

1. **Maximal-torus conjugacy and Chevalley constructibility**: $G$-orbit saturations
   `MulAction.orbitSaturation` (`PaperLib.MulAction.IsInvariantSet`), group- and torus-weight
   stability `AlgebraicGeometry.IsGroupWeightStable` / `AlgebraicGeometry.IsTorusWeightStable`,
   conjugacy reduction to $H_{\mathrm{normal}} \setminus (G \cdot Z_T)$, and Chevalley
   constructible-image maps `Topology.IsConstructibleImageMap`.
2. **Analytic refinements and Zariski openness**: analytic refinements
   `Topology.IsAnalyticRefinement` preserving constructible closures, Zariski openness of
   analytic-open constructible loci, and the affine-line Zariski topology
   `Topology.affineLineZariskiTopology` on infinite $T_1$ spaces without isolated points.
3. **Orbit specialization-closedness and separated orbifold quotients**: closedness of the orbit
   relation `MulAction.IsOrbitSpecializationClosed`, finite-stabilizer loci
   `MulAction.HasFiniteStabilizersOn`, unobstructed deformation vanishing
   `AlgebraicGeometry.IsUnobstructedDeformationOn`, and separated orbifold quotients
   `MulAction.IsSeparatedOrbifoldQuotient` / `MulAction.HasSeparatedOrbifoldQuotient` with
   good-quotient upgrade, orbit homeomorphism $U / G \simeq_t M$, universal continuous descent,
   finite-stabilizer implication, local finite-quotient chart open embeddings and homeomorphisms
   $V_\alpha / \Gamma_\alpha \simeq_t \varphi_\alpha(V_\alpha)$, finite-group realizations, and
   $\mathbb{Z}/2\mathbb{Z}$ / $\mathbb{Z}$ witnesses on $\mathbb{R}$.

## Main declarations

- `MulAction.orbitSaturation`, `AlgebraicGeometry.IsGroupWeightStable`,
  `AlgebraicGeometry.IsTorusWeightStable`, `Topology.IsConstructibleImageMap`,
  `AlgebraicGeometry.isTopConstructible_preimage_groupStableLocus`.
- `Topology.IsAnalyticRefinement`, `Topology.affineLineZariskiTopology`,
  `AlgebraicGeometry.isOpen_zariski_groupStableLocus`.
- `MulAction.IsOrbitSpecializationClosed`, `MulAction.HasFiniteStabilizersOn`,
  `AlgebraicGeometry.IsUnobstructedDeformationOn`, `MulAction.IsSeparatedOrbifoldQuotient`,
  `MulAction.HasSeparatedOrbifoldQuotient`, `MulAction.localChartQuotientDesc`,
  `MulAction.localChartQuotientHomeomorph`.
-/

@[expose] public section

/-! ### Orbit saturation, maximal-torus conjugacy, and Chevalley constructibility -/

namespace MulAction
/-- $G$-orbit saturation $G \cdot Z = \{g \cdot z \mid g \in G, z \in Z\}$ of $Z \subseteq H$. -/
def orbitSaturation (G : Type*) {H : Type*} [SMul G H] (Z : Set H) : Set H :=
  (fun p : G × H ↦ p.1 • p.2) '' (Set.univ ×ˢ Z)

/-- Definitional equation expressing `MulAction.orbitSaturation G Z` as the image of
`Set.univ ×ˢ Z` under the scalar action. -/
lemma orbitSaturation_def (G : Type*) {H : Type*} [SMul G H] (Z : Set H) :
    orbitSaturation G Z = (fun p : G × H ↦ p.1 • p.2) '' (Set.univ ×ˢ Z) := rfl

/-- Membership characterization of the orbit saturation `MulAction.orbitSaturation G Z`. -/
@[simp, grind =]
lemma mem_orbitSaturation_iff {G H : Type*} [SMul G H] {Z : Set H} {h : H} :
    h ∈ orbitSaturation G Z ↔ ∃ g : G, ∃ z ∈ Z, g • z = h :=
  ⟨fun ⟨⟨g, z⟩, ⟨_, hz⟩, heq⟩ ↦ ⟨g, z, hz, heq⟩,
   fun ⟨g, z, hz, heq⟩ ↦ ⟨(g, z), ⟨Set.mem_univ g, hz⟩, heq⟩⟩

/-- Under a monoid action of $G$ on $H$, $G \cdot Z$ is $G$-invariant
(`PaperLib.MulAction.IsInvariantSet`). -/
theorem isInvariantSet_orbitSaturation {G H : Type*} [Monoid G] [MulAction G H] (Z : Set H) :
    PaperLib.MulAction.IsInvariantSet G (orbitSaturation G Z) := by
  rw [PaperLib.MulAction.isInvariantSet_iff]
  intro g h hh; obtain ⟨g', z, hz, rfl⟩ := mem_orbitSaturation_iff.mp hh
  exact mem_orbitSaturation_iff.mpr ⟨g * g', z, hz, mul_smul g g' z⟩
end MulAction

namespace AlgebraicGeometry
/-- Pointwise group-weight stability: $0 < w(h, \varphi)$ for all $\varphi \in \mathrm{adm}(h)$. -/
def IsGroupWeightStable {H ΛG k : Type*} [Zero k] [LT k] (adm : H → Set ΛG) (w : H → ΛG → k)
    (h : H) : Prop := ∀ φ ∈ adm h, 0 < w h φ

/-- Definitional unfolding of `AlgebraicGeometry.IsGroupWeightStable`. -/
lemma isGroupWeightStable_def {H ΛG k : Type*} [Zero k] [LT k] (adm : H → Set ΛG)
    (w : H → ΛG → k) (h : H) : IsGroupWeightStable adm w h = ∀ φ ∈ adm h, 0 < w h φ := rfl

/-- Equivalence characterization of `AlgebraicGeometry.IsGroupWeightStable`. -/
@[grind =]
lemma isGroupWeightStable_iff {H ΛG k : Type*} [Zero k] [LT k] {adm : H → Set ΛG}
    {w : H → ΛG → k} {h : H} : IsGroupWeightStable adm w h ↔ ∀ φ ∈ adm h, 0 < w h φ := Iff.rfl

/-- Pointwise torus-weight stability of $h \in H$ along $\iota : \Lambda_T \to \Lambda_G$. -/
def IsTorusWeightStable {H ΛT ΛG k : Type*} [Zero k] [LT k] (ι : ΛT → ΛG) (adm : H → Set ΛG)
    (w : H → ΛG → k) (h : H) : Prop := ∀ ψ : ΛT, ι ψ ∈ adm h → 0 < w h (ι ψ)

/-- Definitional unfolding of `AlgebraicGeometry.IsTorusWeightStable`. -/
lemma isTorusWeightStable_def {H ΛT ΛG k : Type*} [Zero k] [LT k] (ι : ΛT → ΛG)
    (adm : H → Set ΛG) (w : H → ΛG → k) (h : H) :
    IsTorusWeightStable ι adm w h = ∀ ψ : ΛT, ι ψ ∈ adm h → 0 < w h (ι ψ) := rfl

/-- Equivalence characterization of `AlgebraicGeometry.IsTorusWeightStable`. -/
@[grind =]
lemma isTorusWeightStable_iff {H ΛT ΛG k : Type*} [Zero k] [LT k] {ι : ΛT → ΛG}
    {adm : H → Set ΛG} {w : H → ΛG → k} {h : H} :
    IsTorusWeightStable ι adm w h ↔ ∀ ψ : ΛT, ι ψ ∈ adm h → 0 < w h (ι ψ) := Iff.rfl

/-- Positive non-vacuity witness for `AlgebraicGeometry.IsGroupWeightStable` on $\mathbb{R}$. -/
theorem isGroupWeightStable_abs_real :
    IsGroupWeightStable (fun _ : ℝ ↦ {φ : ℝ | φ ≠ 0}) (fun h φ : ℝ ↦ (h ^ 2 + 1) * |φ|) (1 : ℝ) :=
  fun _ hφ ↦ mul_pos (by positivity) (abs_pos.mpr hφ)

/-- Negative non-tautology witness for `AlgebraicGeometry.IsGroupWeightStable` on $\mathbb{R}$. -/
theorem not_isGroupWeightStable_neg_abs_real :
    ¬ IsGroupWeightStable (fun _ : ℝ ↦ {φ : ℝ | φ ≠ 0}) (fun _ φ : ℝ ↦ -|φ|) (1 : ℝ) :=
  fun h ↦ by have h1 := h 1 one_ne_zero; norm_num at h1

/-- Positive non-vacuity witness for `AlgebraicGeometry.IsTorusWeightStable` on $\mathbb{R}$. -/
theorem isTorusWeightStable_abs_real :
    IsTorusWeightStable (fun ψ : ℝ ↦ 2 * ψ) (fun _ : ℝ ↦ {φ : ℝ | φ ≠ 0})
      (fun h φ : ℝ ↦ (h ^ 2 + 1) * |φ|) (1 : ℝ) :=
  fun _ hψ ↦ mul_pos (by positivity) (abs_pos.mpr hψ)

/-- Negative non-tautology witness for `AlgebraicGeometry.IsTorusWeightStable` on $\mathbb{R}$. -/
theorem not_isTorusWeightStable_neg_abs_real :
    ¬ IsTorusWeightStable (fun ψ : ℝ ↦ 2 * ψ) (fun _ : ℝ ↦ {φ : ℝ | φ ≠ 0})
        (fun _ φ : ℝ ↦ -|φ|) (1 : ℝ) :=
  fun h ↦ by have h1 := h 1 (by norm_num); norm_num at h1
section ConjugacyReduction
variable {G H ΛT ΛG k : Type*} [Group G] [MulAction G H] [MulAction G ΛG] [Zero k] [LT k]
/-- Maximal-torus conjugacy reduction: under $G$-conjugacy onto $\iota(\Lambda_T)$ and
$G$-equivariance of $\mathrm{adm}$ and $w$, $h$ is group-weight stable iff every $g \cdot h$ is
torus-weight stable. -/
theorem isGroupWeightStable_iff_forall_orbit_isTorusWeightStable
    (ι : ΛT → ΛG) (adm : H → Set ΛG) (w : H → ΛG → k)
    (hconj : ∀ φ : ΛG, ∃ (g : G) (ψ : ΛT), g • φ = ι ψ)
    (hadm : ∀ (g : G) (h : H) (φ : ΛG), g • φ ∈ adm (g • h) ↔ φ ∈ adm h)
    (hw : ∀ (g : G) (h : H) (φ : ΛG), w (g • h) (g • φ) = w h φ) (h : H) :
    IsGroupWeightStable adm w h ↔ ∀ g : G, IsTorusWeightStable ι adm w (g • h) := by
  refine ⟨fun hst g ψ hψ ↦ ?_, fun horb φ hφ ↦ ?_⟩
  · have hpos := hst (g⁻¹ • ι ψ) ((hadm g h (g⁻¹ • ι ψ)).mp (by simpa using hψ))
    rwa [← hw g h (g⁻¹ • ι ψ), smul_inv_smul] at hpos
  · obtain ⟨g, ψ, hgψ⟩ := hconj φ
    have hpos := horb g ψ (hgψ ▸ (hadm g h φ).mpr hφ); rwa [← hgψ, hw g h φ] at hpos

/-- Orbit-saturation complement formula for the group-weight stable locus inside a $G$-invariant
subset `baseLocus` ($H_{\mathrm{normal}} \subseteq H$). -/
theorem groupStableLocus_eq_sdiff_orbitSaturation (ι : ΛT → ΛG) (adm : H → Set ΛG) (w : H → ΛG → k)
    {baseLocus : Set H} (hinv : PaperLib.MulAction.IsInvariantSet G baseLocus)
    (hconj : ∀ φ : ΛG, ∃ (g : G) (ψ : ΛT), g • φ = ι ψ)
    (hadm : ∀ (g : G) (h : H) (φ : ΛG), g • φ ∈ adm (g • h) ↔ φ ∈ adm h)
    (hw : ∀ (g : G) (h : H) (φ : ΛG), w (g • h) (g • φ) = w h φ) :
    {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h} = baseLocus \
      MulAction.orbitSaturation G {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z} := by
  ext h; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, MulAction.mem_orbitSaturation_iff,
    isGroupWeightStable_iff_forall_orbit_isTorusWeightStable ι adm w hconj hadm hw]
  refine ⟨fun ⟨hh, hall⟩ ↦ ⟨hh, ?_⟩, fun ⟨hh, hno⟩ ↦ ⟨hh, fun g ↦ ?_⟩⟩
  · rintro ⟨g, _, ⟨_, hnot⟩, rfl⟩; exact hnot (by simpa using hall g⁻¹)
  · by_contra hnot; exact hno ⟨g⁻¹, g • h, ⟨hinv.smul_mem g hh, hnot⟩, inv_smul_smul g h⟩
end ConjugacyReduction
end AlgebraicGeometry

namespace Topology
/-- A map $f : X \to Y$ is a **constructible-image map** if it sends topologically constructible
subsets of $X$ to topologically constructible subsets of $Y$. -/
def IsConstructibleImageMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop := ∀ E : Set X, IsTopConstructible E → IsTopConstructible (f '' E)

/-- Definitional unfolding of `Topology.IsConstructibleImageMap`. -/
lemma isConstructibleImageMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : IsConstructibleImageMap f =
      ∀ E : Set X, IsTopConstructible E → IsTopConstructible (f '' E) := rfl

/-- Equivalence characterization of `Topology.IsConstructibleImageMap`. -/
@[grind =]
lemma isConstructibleImageMap_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} : IsConstructibleImageMap f ↔
      ∀ E : Set X, IsTopConstructible E → IsTopConstructible (f '' E) := Iff.rfl

/-- Every homeomorphism $e : X \simeq_t Y$ is a constructible-image map. -/
theorem isConstructibleImageMap_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsConstructibleImageMap e :=
  fun _ hE ↦ e.isTopConstructible_image_iff.mpr hE

/-- Positive `[Nontrivial]` witness: $x \mapsto -x$ on $\mathbb{R}$ is a constructible-image map. -/
theorem isConstructibleImageMap_neg_real : IsConstructibleImageMap (fun x : ℝ ↦ -x) :=
  isConstructibleImageMap_of_homeomorph (Homeomorph.neg ℝ)

/-- Chevalley's theorem for prime spectra of Noetherian commutative rings. -/
theorem isConstructibleImageMap_primeSpectrum_comap {R S : Type*} [CommRing R]
    [IsNoetherianRing R] [CommRing S] [IsNoetherianRing S] {φ : R →+* S}
    (hφ : φ.FinitePresentation) : IsConstructibleImageMap (PrimeSpectrum.comap φ) := by
  intro E hE; rw [isTopConstructible_iff_isConstructible] at hE ⊢
  exact PrimeSpectrum.isConstructible_comap_image hφ hE

/-- Negative witness: $\mathbb{Q} \hookrightarrow \mathbb{R}$ is not a constructible-image map. -/
theorem not_isConstructibleImageMap_ratCast_real : ¬ IsConstructibleImageMap ((↑) : ℚ → ℝ) := by
  intro h; have himg := h Set.univ IsTopConstructible.univ
  rw [Set.image_univ] at himg; exact not_isTopConstructible_range_ratCast himg

/-- Under a constructible-image action map $G \times H \to H$, $G \cdot Z$ is topologically
constructible whenever $Z \subseteq H$ is topologically constructible. -/
theorem isTopConstructible_orbitSaturation_of_chevalley {G H : Type*} [SMul G H]
    [TopologicalSpace G] [TopologicalSpace H]
    (hact : IsConstructibleImageMap (fun p : G × H ↦ p.1 • p.2))
    {Z : Set H} (hZ : IsTopConstructible Z) :
    IsTopConstructible (MulAction.orbitSaturation G Z) := by
  have hprod : (Set.univ : Set G) ×ˢ Z = Prod.snd ⁻¹' Z := by ext ⟨g, h⟩; simp
  rw [MulAction.orbitSaturation_def, hprod]; exact hact _ (hZ.preimage continuous_snd)

/-- For any finite group $G$ acting by homeomorphisms on $H$, $G \cdot Z$ is topologically
constructible whenever $Z \subseteq H$ is topologically constructible. -/
theorem isTopConstructible_orbitSaturation_of_finite {G H : Type*} [Group G] [Finite G]
    [MulAction G H] [TopologicalSpace H] [ContinuousConstSMul G H]
    {Z : Set H} (hZ : IsTopConstructible Z) :
    IsTopConstructible (MulAction.orbitSaturation G Z) := by
  have heq : MulAction.orbitSaturation G Z = ⋃ g : G, (Homeomorph.smul g) '' Z := by
    ext h; simp [MulAction.mem_orbitSaturation_iff]
  rw [heq]
  exact IsTopConstructible.iUnion fun g ↦ (Homeomorph.smul g).isTopConstructible_image_iff.mpr hZ
end Topology

namespace AlgebraicGeometry
/-- Under maximal-torus conjugacy and a constructible-image action map $G \times H \to H$, the
preimage of the group-weight stable locus in `baseLocus` along any continuous $f : B \to H$ is
topologically constructible in $B$. -/
theorem isTopConstructible_preimage_groupStableLocus {B G H ΛT ΛG k : Type*}
    [Group G] [MulAction G H] [MulAction G ΛG] [Zero k] [LT k]
    [TopologicalSpace B] [TopologicalSpace G] [TopologicalSpace H]
    (ι : ΛT → ΛG) (adm : H → Set ΛG) (w : H → ΛG → k)
    {baseLocus : Set H} (hbase : Topology.IsTopConstructible baseLocus)
    (hinv : PaperLib.MulAction.IsInvariantSet G baseLocus)
    (hconj : ∀ φ : ΛG, ∃ (g : G) (ψ : ΛT), g • φ = ι ψ)
    (hadm : ∀ (g : G) (h : H) (φ : ΛG), g • φ ∈ adm (g • h) ↔ φ ∈ adm h)
    (hw : ∀ (g : G) (h : H) (φ : ΛG), w (g • h) (g • φ) = w h φ)
    (hZT : Topology.IsTopConstructible
      {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z})
    (hact : Topology.IsConstructibleImageMap (fun p : G × H ↦ p.1 • p.2))
    {f : B → H} (hf : Continuous f) :
    Topology.IsTopConstructible
      (f ⁻¹' {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h}) := by
  rw [groupStableLocus_eq_sdiff_orbitSaturation ι adm w hinv hconj hadm hw]
  exact (hbase.sdiff
    (Topology.isTopConstructible_orbitSaturation_of_chevalley hact hZT)).preimage hf
end AlgebraicGeometry

/-! ### Analytic refinements and Zariski openness of constructible loci -/

namespace Topology
/-- Given coarse ($\tau_{\mathrm{Zar}}$) and fine ($\tau_{\mathrm{an}}$) topologies on $S$,
$\tau_{\mathrm{an}}$ is an **analytic refinement** of $\tau_{\mathrm{Zar}}$ if `tAn ≤ tZar` and both
assign the same closure to every $\tau_{\mathrm{Zar}}$-topologically constructible subset. -/
def IsAnalyticRefinement {S : Type*} (tZar tAn : TopologicalSpace S) : Prop :=
  tAn ≤ tZar ∧ ∀ E : Set S, @IsTopConstructible S tZar E → @closure S tZar E = @closure S tAn E

/-- Definitional unfolding of `Topology.IsAnalyticRefinement`. -/
lemma isAnalyticRefinement_def {S : Type*} (tZar tAn : TopologicalSpace S) :
    IsAnalyticRefinement tZar tAn = (tAn ≤ tZar ∧
      ∀ E : Set S, @IsTopConstructible S tZar E → @closure S tZar E = @closure S tAn E) := rfl

/-- Equivalence characterization of `Topology.IsAnalyticRefinement`. -/
@[grind =]
lemma isAnalyticRefinement_iff {S : Type*} {tZar tAn : TopologicalSpace S} :
    IsAnalyticRefinement tZar tAn ↔ tAn ≤ tZar ∧
      ∀ E : Set S, @IsTopConstructible S tZar E → @closure S tZar E = @closure S tAn E := Iff.rfl

/-- Every analytic refinement `tAn` of `tZar` satisfies `tAn ≤ tZar`. -/
lemma IsAnalyticRefinement.le {S : Type*} {tZar tAn : TopologicalSpace S}
    (href : IsAnalyticRefinement tZar tAn) : tAn ≤ tZar := href.1

/-- An analytic refinement preserves closures of `tZar`-topologically constructible subsets. -/
lemma IsAnalyticRefinement.closure_eq {S : Type*} {tZar tAn : TopologicalSpace S}
    (href : IsAnalyticRefinement tZar tAn) {E : Set S} (hE : @IsTopConstructible S tZar E) :
    @closure S tZar E = @closure S tAn E := href.2 E hE

/-- Under an analytic refinement $\tau_{\mathrm{an}}$ of $\tau_{\mathrm{Zar}}$, every
$\tau_{\mathrm{Zar}}$-topologically constructible $\tau_{\mathrm{an}}$-open subset is
$\tau_{\mathrm{Zar}}$-open. -/
theorem IsAnalyticRefinement.isOpen_zariski_of_isOpen_analytic {S : Type*}
    {tZar tAn : TopologicalSpace S} (href : IsAnalyticRefinement tZar tAn) {U : Set S}
    (hcons : @IsTopConstructible S tZar U) (hopen : @IsOpen S tAn U) : @IsOpen S tZar U := by
  let : TopologicalSpace S := tZar
  rw [← isClosed_compl_iff, ← closure_eq_iff_isClosed, href.closure_eq hcons.compl]
  exact @IsClosed.closure_eq S tAn Uᶜ (@IsOpen.isClosed_compl S tAn U hopen)

/-- Under an analytic refinement, a $\tau_{\mathrm{Zar}}$-topologically constructible subset is
$\tau_{\mathrm{Zar}}$-open if and only if it is $\tau_{\mathrm{an}}$-open. -/
theorem IsAnalyticRefinement.isOpen_zariski_iff_isOpen_analytic {S : Type*}
    {tZar tAn : TopologicalSpace S} (href : IsAnalyticRefinement tZar tAn) {U : Set S}
    (hcons : @IsTopConstructible S tZar U) : @IsOpen S tZar U ↔ @IsOpen S tAn U :=
  ⟨fun hU ↦ href.le U hU, href.isOpen_zariski_of_isOpen_analytic hcons⟩

/-- On a $\tau_{\mathrm{Zar}}$-Noetherian space, every retrocompact-constructible subset that is
$\tau_{\mathrm{an}}$-open under an analytic refinement is $\tau_{\mathrm{Zar}}$-open. -/
theorem IsAnalyticRefinement.isOpen_zariski_of_isConstructible_of_isOpen_analytic {S : Type*}
    {tZar tAn : TopologicalSpace S} (href : IsAnalyticRefinement tZar tAn)
    [hnoeth : @TopologicalSpace.NoetherianSpace S tZar] {U : Set S}
    (hcons : @IsConstructible S tZar U) (hopen : @IsOpen S tAn U) : @IsOpen S tZar U :=
  href.isOpen_zariski_of_isOpen_analytic
    ((@isTopConstructible_iff_isConstructible S tZar hnoeth U).mpr hcons) hopen

/-- The **affine-line Zariski topology** $\tau_{\mathrm{Zar}}(K)$ on $K$, whose open subsets are
$\emptyset$ and the cofinite subsets of $K$. -/
@[instance_reducible]
def affineLineZariskiTopology (K : Type*) : TopologicalSpace K where
  IsOpen U := U = ∅ ∨ Uᶜ.Finite
  isOpen_univ := Or.inr (by simp)
  isOpen_inter U₁ U₂ h₁ h₂ := h₁.elim (fun h ↦ Or.inl (h ▸ Set.empty_inter U₂)) fun h₁ ↦
    h₂.elim (fun h ↦ Or.inl (h ▸ Set.inter_empty U₁)) fun h₂ ↦
      Or.inr (by rw [Set.compl_inter]; exact h₁.union h₂)
  isOpen_sUnion S hS := by
    by_cases hex : ∃ U ∈ S, U ≠ ∅
    · obtain ⟨U₀, hU₀, hne⟩ := hex
      exact (hS U₀ hU₀).elim (fun h ↦ False.elim (hne h)) fun hfin ↦
        Or.inr (hfin.subset (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hU₀)))
    · push Not at hex; exact Or.inl (Set.sUnion_eq_empty.mpr hex)

/-- Closed subsets in `Topology.affineLineZariskiTopology K` are `Set.univ` and finite subsets. -/
theorem isClosed_affineLineZariskiTopology_iff {K : Type*} {Z : Set K} :
    @IsClosed K (affineLineZariskiTopology K) Z ↔ Z = Set.univ ∨ Z.Finite := by
  let : TopologicalSpace K := affineLineZariskiTopology K
  rw [← isOpen_compl_iff]
  have hdef : @IsOpen K (affineLineZariskiTopology K) Zᶜ ↔ Zᶜ = ∅ ∨ Zᶜᶜ.Finite := Iff.rfl
  rw [hdef, compl_compl, Set.compl_empty_iff]

/-- Topologically constructible subsets in `Topology.affineLineZariskiTopology K` are the finite
and the cofinite subsets of $K$. -/
theorem isTopConstructible_affineLineZariskiTopology_iff {K : Type*} {E : Set K} :
    @IsTopConstructible K (affineLineZariskiTopology K) E ↔ E.Finite ∨ Eᶜ.Finite := by
  let : TopologicalSpace K := affineLineZariskiTopology K
  refine ⟨fun hE ↦ ?_, fun h ↦ h.elim
    (fun hf ↦ @IsClosed.isTopConstructible K (affineLineZariskiTopology K) E
      (isClosed_affineLineZariskiTopology_iff.mpr (Or.inr hf)))
    (@IsOpen.isTopConstructible K (affineLineZariskiTopology K) E ∘ Or.inr)⟩
  rw [isTopConstructible_iff, constructibleSubalgebra_def] at hE
  induction hE using BooleanSubalgebra.closure_bot_sup_induction with
  | mem U hU => exact hU.elim (fun h ↦ Or.inl (h ▸ Set.finite_empty)) Or.inr
  | bot => exact Or.inl Set.finite_empty
  | sup A _ B _ hA hB =>
    exact hA.elim (fun hAf ↦ hB.elim (fun hBf ↦ Or.inl (hAf.union hBf)) fun hBc ↦
      Or.inr (hBc.subset (Set.compl_subset_compl.mpr Set.subset_union_right))) fun hAc ↦
      Or.inr (hAc.subset (Set.compl_subset_compl.mpr Set.subset_union_left))
  | compl _ _ hA => rw [compl_compl]; exact hA.symm

private lemma dense_compl_of_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    [∀ x : X, Filter.NeBot (nhdsWithin x {x}ᶜ)] {s : Set X} (hs : s.Finite) : Dense sᶜ := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [Set.compl_empty]; exact dense_univ
  | @insert a t _ _ ih =>
    have hins : (insert a t)ᶜ = {a}ᶜ ∩ tᶜ := by ext; simp
    exact hins ▸ (dense_compl_singleton a).inter_of_isOpen_left ih isClosed_singleton.isOpen_compl

/-- Every infinite $T_1$ topological space $(K, \tau_{\mathrm{an}})$ without isolated points is an
analytic refinement of `Topology.affineLineZariskiTopology K`. -/
theorem isAnalyticRefinement_affineLineZariskiTopology (K : Type*) [tAn : TopologicalSpace K]
    [T1Space K] [Infinite K] [∀ x : K, Filter.NeBot (nhdsWithin x {x}ᶜ)] :
    IsAnalyticRefinement (affineLineZariskiTopology K) tAn := by
  refine ⟨fun U hU ↦ hU.elim (fun h ↦ h ▸ isOpen_empty)
    (fun hfin ↦ compl_compl U ▸ hfin.isClosed.isOpen_compl), fun E hE ↦ ?_⟩
  rcases isTopConstructible_affineLineZariskiTopology_iff.mp hE with hfin | hcfin
  · have hclZ : @IsClosed K (affineLineZariskiTopology K) E :=
      isClosed_affineLineZariskiTopology_iff.mpr (Or.inr hfin)
    rw [@IsClosed.closure_eq K (affineLineZariskiTopology K) E hclZ, hfin.isClosed.closure_eq]
  · have hdZ : @closure K (affineLineZariskiTopology K) E = Set.univ := by
      let : TopologicalSpace K := affineLineZariskiTopology K
      refine Set.eq_univ_of_forall fun x ↦ by_contradiction fun hx ↦ ?_
      have hcl : @IsClosed K (affineLineZariskiTopology K) (closure E) := isClosed_closure
      rcases isClosed_affineLineZariskiTopology_iff.mp hcl with huniv | hfin_cl
      · exact hx (huniv ▸ Set.mem_univ x)
      · exact Set.infinite_univ (by
          rw [← Set.union_compl_self E]; exact (hfin_cl.subset subset_closure).union hcfin)
    have hdAn : @closure K tAn E = Set.univ := by
      have hd : Dense Eᶜᶜ := dense_compl_of_finite hcfin; rw [compl_compl] at hd
      exact hd.closure_eq
    rw [hdZ, hdAn]

/-- Positive witness: Euclidean $\mathbb{R}$ refines `Topology.affineLineZariskiTopology ℝ`. -/
theorem isAnalyticRefinement_real :
    IsAnalyticRefinement (affineLineZariskiTopology ℝ) inferInstance :=
  isAnalyticRefinement_affineLineZariskiTopology ℝ

/-- Negative witness: `affineLineZariskiTopology ℝ` does not refine Euclidean $\mathbb{R}$. -/
theorem not_isAnalyticRefinement_euclidean_zariski_real :
    ¬ IsAnalyticRefinement (inferInstance : TopologicalSpace ℝ) (affineLineZariskiTopology ℝ) := by
  rintro ⟨hle, _⟩; rcases hle (Set.Ioo 0 1) isOpen_Ioo with hemp | hcfin
  · have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    rw [hemp] at hmem; exact hmem
  · refine Set.Ici_infinite (1 : ℝ) (hcfin.subset fun x hx hmem ↦ ?_)
    linarith [Set.mem_Ici.mp hx, hmem.2]
end Topology

namespace AlgebraicGeometry
/-- End-to-end Zariski openness of the group-weight stable locus under an analytic refinement
$\tau_{\mathrm{an}}$ of $\tau_{\mathrm{Zar}}$. -/
theorem isOpen_zariski_groupStableLocus {G H ΛT ΛG k : Type*}
    [Group G] [MulAction G H] [MulAction G ΛG] [Zero k] [LT k]
    [TopologicalSpace G] {tAn : TopologicalSpace H} [tZar : TopologicalSpace H]
    (href : Topology.IsAnalyticRefinement tZar tAn)
    (ι : ΛT → ΛG) (adm : H → Set ΛG) (w : H → ΛG → k)
    {baseLocus : Set H} (hbase : @Topology.IsTopConstructible H tZar baseLocus)
    (hinv : PaperLib.MulAction.IsInvariantSet G baseLocus)
    (hconj : ∀ φ : ΛG, ∃ (g : G) (ψ : ΛT), g • φ = ι ψ)
    (hadm : ∀ (g : G) (h : H) (φ : ΛG), g • φ ∈ adm (g • h) ↔ φ ∈ adm h)
    (hw : ∀ (g : G) (h : H) (φ : ΛG), w (g • h) (g • φ) = w h φ)
    (hZT : @Topology.IsTopConstructible H tZar
      {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z})
    (hact : @Topology.IsConstructibleImageMap (G × H) H _ tZar (fun p : G × H ↦ p.1 • p.2))
    (hopen_an : @IsOpen H tAn {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h}) :
    @IsOpen H tZar {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h} := by
  have hcons := isTopConstructible_preimage_groupStableLocus ι adm w hbase hinv hconj hadm hw hZT
    hact (@continuous_id H tZar)
  rw [Set.preimage_id] at hcons
  exact href.isOpen_zariski_of_isOpen_analytic hcons hopen_an
end AlgebraicGeometry

/-! ### Orbit specialization-closedness, finite stabilizers, and unobstructed deformations -/

namespace MulAction
/-- A group action of $G$ on a topological space $X$ is **orbit specialization-closed** if the
orbit equivalence relation $\{(x_1, x_2) \in X \times X \mid \exists g \in G,\; g \cdot x_2 = x_1\}$
is closed in $X \times X$. -/
def IsOrbitSpecializationClosed (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X] :
    Prop := IsClosed {p : X × X | (orbitRel G X).r p.1 p.2}

/-- Definitional unfolding of `MulAction.IsOrbitSpecializationClosed`. -/
lemma isOrbitSpecializationClosed_def (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X] :
    IsOrbitSpecializationClosed G X = IsClosed {p : X × X | (orbitRel G X).r p.1 p.2} := rfl

/-- Equivalence characterization of `MulAction.IsOrbitSpecializationClosed`. -/
@[grind =]
lemma isOrbitSpecializationClosed_iff {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] :
    IsOrbitSpecializationClosed G X ↔ IsClosed {p : X × X | (orbitRel G X).r p.1 p.2} := Iff.rfl

/-- Filter-limit orbit uniqueness on an orbit specialization-closed $G$-space $X$. -/
theorem orbitRel_of_tendsto_of_isOrbitSpecializationClosed {G X T : Type*} [Group G]
    [MulAction G X] [TopologicalSpace X] (hsep : IsOrbitSpecializationClosed G X) {l : Filter T}
    [l.NeBot] {u₁ u₂ : T → X} {x₁ x₂ : X} (h₁ : Filter.Tendsto u₁ l (nhds x₁))
    (h₂ : Filter.Tendsto u₂ l (nhds x₂)) (horb : ∀ᶠ t in l, ∃ g : G, g • u₂ t = u₁ t) :
    ∃ g : G, g • x₂ = x₁ :=
  hsep.mem_of_tendsto (h₁.prodMk_nhds h₂) horb

/-- If $\pi : X \to M$ is an open geometric quotient map on an orbit specialization-closed
$G$-space $X$, then $M$ is Hausdorff (`T2Space M`). -/
theorem IsGeometricQuotient.t2Space_of_isOpenMap_of_isOrbitSpecializationClosed
    {G X M : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace M]
    {π : X → M} (hπ : PaperLib.MulAction.IsGeometricQuotient G π) (hop : IsOpenMap π)
    (hsep : IsOrbitSpecializationClosed G X) : T2Space M := by
  rw [t2_iff_isClosed_diagonal, ← isOpen_compl_iff]
  have heq : (Set.diagonal M)ᶜ =
      Prod.map π π '' ({p : X × X | (orbitRel G X).r p.1 p.2}ᶜ) := by
    ext ⟨m₁, m₂⟩
    simp only [Set.mem_compl_iff, Set.mem_diagonal_iff, Set.mem_image, Prod.exists, Prod.map_apply,
      Prod.mk.injEq, Set.mem_ofPred_eq]
    refine ⟨fun hne ↦ ?_, fun ⟨x₁, x₂, hnot, hm₁, hm₂⟩ heq ↦
      hnot (hπ.eq_iff_mem_orbit.mp (hm₁.trans (heq.trans hm₂.symm)))⟩
    obtain ⟨x₁, rfl⟩ := hπ.surjective m₁; obtain ⟨x₂, rfl⟩ := hπ.surjective m₂
    exact ⟨x₁, x₂, mt hπ.eq_iff_mem_orbit.mpr hne, rfl, rfl⟩
  rw [heq]; exact (hop.prodMap hop) _ hsep.isOpen_compl

/-- Every continuous finite-group action on Hausdorff $X$ is orbit specialization-closed. -/
theorem isOrbitSpecializationClosed_of_finite (G X : Type*) [Group G] [Finite G]
    [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X] [T2Space X] :
    IsOrbitSpecializationClosed G X := by
  have heq : {p : X × X | (orbitRel G X).r p.1 p.2} = ⋃ g : G, {p : X × X | g • p.2 = p.1} := by
    ext ⟨x₁, x₂⟩; simp [orbitRel_apply, mem_orbit_iff]
  rw [isOrbitSpecializationClosed_iff, heq]
  exact isClosed_iUnion_of_finite fun g ↦
    isClosed_eq ((continuous_const_smul g).comp continuous_snd) continuous_fst

/-- A subset $U \subseteq X$ has **finite stabilizers** if `stabilizer G x` is finite on $U$. -/
def HasFiniteStabilizersOn (G : Type*) {X : Type*} [Group G] [MulAction G X] (U : Set X) : Prop :=
  ∀ x ∈ U, Finite (stabilizer G x)

/-- Definitional unfolding of `MulAction.HasFiniteStabilizersOn`. -/
lemma hasFiniteStabilizersOn_def (G : Type*) {X : Type*} [Group G] [MulAction G X] (U : Set X) :
    HasFiniteStabilizersOn G U = ∀ x ∈ U, Finite (stabilizer G x) := rfl

/-- Equivalence characterization of `MulAction.HasFiniteStabilizersOn`. -/
@[grind =]
lemma hasFiniteStabilizersOn_iff {G X : Type*} [Group G] [MulAction G X] {U : Set X} :
    HasFiniteStabilizersOn G U ↔ ∀ x ∈ U, Finite (stabilizer G x) := Iff.rfl

/-- Restriction of finite stabilizers to a `SubMulAction G X`. -/
theorem HasFiniteStabilizersOn.stabilizer_subMulAction {G X : Type*} [Group G] [MulAction G X]
    {U : SubMulAction G X} (hU : HasFiniteStabilizersOn G (U : Set X)) (u : U) :
    Finite (stabilizer G u) := by
  have heq : stabilizer G u = stabilizer G (u : X) := by ext g; simp [Subtype.ext_iff]
  rw [heq]; exact hU u.1 u.2
end MulAction

namespace AlgebraicGeometry
section UnobstructedDeformation
variable {H R DefMod ObsMod : Type*} [Semiring R] [AddCommMonoid DefMod] [Module R DefMod]
  [AddCommMonoid ObsMod] [Module R ObsMod]
/-- A deformation family $(T^1_u, \mathrm{Obs}_u, \mathrm{ob}_u)$ is **unobstructed on**
$U \subseteq H$ if each $\mathrm{ob}_u$ ($u \in U$) maps $T^1_u$ into $\mathrm{Obs}_u$ and
$\mathrm{Obs}_u = \bot$ for all $u \in U$. -/
def IsUnobstructedDeformationOn (U : Set H) (T1 : H → Submodule R DefMod)
    (Obs : H → Submodule R ObsMod) (ob : H → DefMod → ObsMod) : Prop :=
  (∀ u ∈ U, ∀ ξ ∈ T1 u, ob u ξ ∈ Obs u) ∧ ∀ u ∈ U, Obs u = ⊥

/-- Definitional unfolding of `AlgebraicGeometry.IsUnobstructedDeformationOn`. -/
lemma isUnobstructedDeformationOn_def (U : Set H) (T1 : H → Submodule R DefMod)
    (Obs : H → Submodule R ObsMod) (ob : H → DefMod → ObsMod) :
    IsUnobstructedDeformationOn U T1 Obs ob =
      ((∀ u ∈ U, ∀ ξ ∈ T1 u, ob u ξ ∈ Obs u) ∧ ∀ u ∈ U, Obs u = ⊥) := rfl

/-- Equivalence characterization of `AlgebraicGeometry.IsUnobstructedDeformationOn`. -/
@[grind =]
lemma isUnobstructedDeformationOn_iff {U : Set H} {T1 : H → Submodule R DefMod}
    {Obs : H → Submodule R ObsMod} {ob : H → DefMod → ObsMod} :
    IsUnobstructedDeformationOn U T1 Obs ob ↔
      (∀ u ∈ U, ∀ ξ ∈ T1 u, ob u ξ ∈ Obs u) ∧ ∀ u ∈ U, Obs u = ⊥ := Iff.rfl

/-- On an unobstructed locus $U \subseteq H$, every deformation $\xi \in T^1_u$ ($u \in U$) has
$\mathrm{ob}_u(\xi) = 0$. -/
theorem IsUnobstructedDeformationOn.obstructionMap_eq_zero {U : Set H}
    {T1 : H → Submodule R DefMod} {Obs : H → Submodule R ObsMod} {ob : H → DefMod → ObsMod}
    (hunob : IsUnobstructedDeformationOn U T1 Obs ob) {u : H} (hu : u ∈ U) {ξ : DefMod}
    (hξ : ξ ∈ T1 u) : ob u ξ = 0 := by
  have hmem : ob u ξ ∈ Obs u := hunob.1 u hu ξ hξ; rwa [hunob.2 u hu, Submodule.mem_bot] at hmem
end UnobstructedDeformation
/-- Positive `[Nontrivial]` witness for `IsUnobstructedDeformationOn` on $\mathbb{R}$. -/
theorem isUnobstructedDeformationOn_zero_real :
    IsUnobstructedDeformationOn (Set.univ : Set ℝ) (fun _ : ℝ ↦ (⊤ : Submodule ℝ ℝ))
      (fun _ : ℝ ↦ (⊥ : Submodule ℝ ℝ)) (fun _ _ : ℝ ↦ (0 : ℝ)) :=
  ⟨fun _ _ _ _ ↦ Submodule.zero_mem ⊥, fun _ _ ↦ rfl⟩

/-- Negative witness for `IsUnobstructedDeformationOn` on $\mathbb{R}$ via $\xi \mapsto \xi^2$. -/
theorem not_isUnobstructedDeformationOn_sq_real :
    ¬ IsUnobstructedDeformationOn (Set.univ : Set ℝ) (fun _ : ℝ ↦ (⊤ : Submodule ℝ ℝ))
        (fun _ : ℝ ↦ (⊤ : Submodule ℝ ℝ)) (fun _ ξ : ℝ ↦ ξ ^ 2) :=
  fun ⟨_, hbot⟩ ↦ top_ne_bot (hbot 0 (Set.mem_univ 0))
end AlgebraicGeometry

/-! ### Separated orbifold quotients and local finite-group quotient charts -/

namespace MulAction
universe u
section SeparatedOrbifoldQuotient
/-- A map $\pi : U \to M$ is a **separated orbifold quotient modeled on** $V$ if $M$ is Hausdorff,
$\pi$ is a topological quotient map and geometric quotient for $G$, and $M$ is covered by images
$\varphi_\alpha(V_\alpha)$ of open finite-subgroup slice charts $V_\alpha \subseteq V$ carrying
continuous $\Gamma_\alpha$-actions $\sigma_\alpha$, continuous $\Gamma_\alpha$-equivariant slice
lifts $\tilde{\varphi}_\alpha : V_\alpha \to U$ whose $G$-orbit intersections in $V_\alpha$ lie
in $\Gamma_\alpha$ (recovering the $\Gamma_\alpha$-action and local $G$-stabilizers), and open
projections $\varphi_\alpha = \pi \circ \tilde{\varphi}_\alpha : V_\alpha \to M$ inducing open
embeddings $V_\alpha / \Gamma_\alpha \hookrightarrow M$. -/
def IsSeparatedOrbifoldQuotient (G : Type*) {U : Type u} {M : Type*} (V : Type*) [Group G]
    [MulAction G U] [TopologicalSpace U] [TopologicalSpace M] [TopologicalSpace V] (π : U → M) :
    Prop := T2Space M ∧ Topology.IsQuotientMap π ∧ PaperLib.MulAction.IsGeometricQuotient G π ∧
  ∃ (A : Type u) (Vdom : A → Set V) (Γ : A → Subgroup G) (σ : A → G → V → V) (lift : A → V → U)
    (φ : A → V → M), (⋃ α, φ α '' Vdom α) = Set.univ ∧ ∀ α, IsOpen (Vdom α) ∧
    IsOpenMap ((Vdom α).domRestrict (φ α)) ∧ Finite (Γ α) ∧ ContinuousOn (lift α) (Vdom α) ∧
    (∀ g ∈ Γ α, ContinuousOn (σ α g) (Vdom α)) ∧ (∀ v ∈ Vdom α, σ α 1 v = v) ∧
    (∀ g₁ ∈ Γ α, ∀ g₂ ∈ Γ α, ∀ v ∈ Vdom α,
      σ α g₂ v ∈ Vdom α ∧ σ α (g₁ * g₂) v = σ α g₁ (σ α g₂ v)) ∧
    (∀ v ∈ Vdom α, φ α v = π (lift α v)) ∧
    (∀ g ∈ Γ α, ∀ v ∈ Vdom α, lift α (σ α g v) = g • lift α v) ∧
    ∀ g : G, ∀ v₁ ∈ Vdom α, ∀ v₂ ∈ Vdom α,
      g • lift α v₂ = lift α v₁ → g ∈ Γ α ∧ σ α g v₂ = v₁

/-- Definitional unfolding of `MulAction.IsSeparatedOrbifoldQuotient`. -/
lemma isSeparatedOrbifoldQuotient_def (G : Type*) {U : Type u} {M : Type*} (V : Type*) [Group G]
    [MulAction G U] [TopologicalSpace U] [TopologicalSpace M] [TopologicalSpace V] (π : U → M) :
    IsSeparatedOrbifoldQuotient G V π = (T2Space M ∧ Topology.IsQuotientMap π ∧
      PaperLib.MulAction.IsGeometricQuotient G π ∧ ∃ (A : Type u) (Vdom : A → Set V)
        (Γ : A → Subgroup G) (σ : A → G → V → V) (lift : A → V → U) (φ : A → V → M),
        (⋃ α, φ α '' Vdom α) = Set.univ ∧
        ∀ α, IsOpen (Vdom α) ∧ IsOpenMap ((Vdom α).domRestrict (φ α)) ∧ Finite (Γ α) ∧
          ContinuousOn (lift α) (Vdom α) ∧ (∀ g ∈ Γ α, ContinuousOn (σ α g) (Vdom α)) ∧
          (∀ v ∈ Vdom α, σ α 1 v = v) ∧ (∀ g₁ ∈ Γ α, ∀ g₂ ∈ Γ α, ∀ v ∈ Vdom α,
            σ α g₂ v ∈ Vdom α ∧ σ α (g₁ * g₂) v = σ α g₁ (σ α g₂ v)) ∧
          (∀ v ∈ Vdom α, φ α v = π (lift α v)) ∧
          (∀ g ∈ Γ α, ∀ v ∈ Vdom α, lift α (σ α g v) = g • lift α v) ∧
          ∀ g : G, ∀ v₁ ∈ Vdom α, ∀ v₂ ∈ Vdom α,
            g • lift α v₂ = lift α v₁ → g ∈ Γ α ∧ σ α g v₂ = v₁) := rfl

/-- Equivalence characterization of `MulAction.IsSeparatedOrbifoldQuotient`. -/
@[grind =]
lemma isSeparatedOrbifoldQuotient_iff {G : Type*} {U : Type u} {M V : Type*} [Group G]
    [MulAction G U] [TopologicalSpace U] [TopologicalSpace M] [TopologicalSpace V] {π : U → M} :
    IsSeparatedOrbifoldQuotient G V π ↔ T2Space M ∧ Topology.IsQuotientMap π ∧
      PaperLib.MulAction.IsGeometricQuotient G π ∧ ∃ (A : Type u) (Vdom : A → Set V)
        (Γ : A → Subgroup G) (σ : A → G → V → V) (lift : A → V → U) (φ : A → V → M),
        (⋃ α, φ α '' Vdom α) = Set.univ ∧
        ∀ α, IsOpen (Vdom α) ∧ IsOpenMap ((Vdom α).domRestrict (φ α)) ∧ Finite (Γ α) ∧
          ContinuousOn (lift α) (Vdom α) ∧ (∀ g ∈ Γ α, ContinuousOn (σ α g) (Vdom α)) ∧
          (∀ v ∈ Vdom α, σ α 1 v = v) ∧ (∀ g₁ ∈ Γ α, ∀ g₂ ∈ Γ α, ∀ v ∈ Vdom α,
            σ α g₂ v ∈ Vdom α ∧ σ α (g₁ * g₂) v = σ α g₁ (σ α g₂ v)) ∧
          (∀ v ∈ Vdom α, φ α v = π (lift α v)) ∧
          (∀ g ∈ Γ α, ∀ v ∈ Vdom α, lift α (σ α g v) = g • lift α v) ∧
          ∀ g : G, ∀ v₁ ∈ Vdom α, ∀ v₂ ∈ Vdom α,
            g • lift α v₂ = lift α v₁ → g ∈ Γ α ∧ σ α g v₂ = v₁ := Iff.rfl

/-- Existence of a separated orbifold quotient of a $G$-space $U$ modeled on $V$. -/
def HasSeparatedOrbifoldQuotient (G : Type*) (U : Type u) (V : Type*)
    [Group G] [MulAction G U] [TopologicalSpace U] [TopologicalSpace V] : Prop :=
  ∃ (M : Type u) (tM : TopologicalSpace M) (π : U → M),
    @IsSeparatedOrbifoldQuotient G U M V _ _ _ tM _ π

/-- Definitional unfolding of `MulAction.HasSeparatedOrbifoldQuotient`. -/
lemma hasSeparatedOrbifoldQuotient_def (G : Type*) (U : Type u) (V : Type*)
    [Group G] [MulAction G U] [TopologicalSpace U] [TopologicalSpace V] :
    HasSeparatedOrbifoldQuotient G U V =
      ∃ (M : Type u) (tM : TopologicalSpace M) (π : U → M),
        @IsSeparatedOrbifoldQuotient G U M V _ _ _ tM _ π := rfl

/-- Equivalence characterization of `MulAction.HasSeparatedOrbifoldQuotient`. -/
@[grind =]
lemma hasSeparatedOrbifoldQuotient_iff {G : Type*} {U : Type u} {V : Type*}
    [Group G] [MulAction G U] [TopologicalSpace U] [TopologicalSpace V] :
    HasSeparatedOrbifoldQuotient G U V ↔
      ∃ (M : Type u) (tM : TopologicalSpace M) (π : U → M),
        @IsSeparatedOrbifoldQuotient G U M V _ _ _ tM _ π := Iff.rfl
section OrbifoldProjections
variable {G : Type*} {U : Type u} {M V : Type*} [Group G] [MulAction G U]
  [TopologicalSpace U] [TopologicalSpace M] [TopologicalSpace V] {π : U → M}
/-- The target space $M$ of a separated orbifold quotient $\pi : U \to M$ is Hausdorff. -/
lemma IsSeparatedOrbifoldQuotient.t2Space (h : IsSeparatedOrbifoldQuotient G V π) : T2Space M := h.1

/-- Every separated orbifold quotient $\pi : U \to M$ is a topological quotient map. -/
lemma IsSeparatedOrbifoldQuotient.isQuotientMap (h : IsSeparatedOrbifoldQuotient G V π) :
    Topology.IsQuotientMap π := h.2.1

/-- Every separated orbifold quotient $\pi : U \to M$ is a geometric quotient for $G$. -/
lemma IsSeparatedOrbifoldQuotient.isGeometricQuotient (h : IsSeparatedOrbifoldQuotient G V π) :
    PaperLib.MulAction.IsGeometricQuotient G π := h.2.2.1

/-- Every separated orbifold quotient $\pi : U \to M$ is a good quotient
(`PaperLib.MulAction.IsGoodQuotient`). -/
theorem IsSeparatedOrbifoldQuotient.isGoodQuotient (h : IsSeparatedOrbifoldQuotient G V π) :
    PaperLib.MulAction.IsGoodQuotient G π :=
  h.isGeometricQuotient.isGoodQuotient_of_isQuotientMap h.isQuotientMap

/-- Canonical homeomorphism $U / G \simeq_t M$ induced by a separated orbifold quotient. -/
noncomputable def IsSeparatedOrbifoldQuotient.orbitHomeomorph
    (h : IsSeparatedOrbifoldQuotient G V π) : orbitRel.Quotient G U ≃ₜ M :=
  h.isGeometricQuotient.orbitHomeomorph h.isQuotientMap

/-- Evaluation of `IsSeparatedOrbifoldQuotient.orbitHomeomorph` on an orbit class `⟦u⟧`. -/
@[simp, grind =]
lemma IsSeparatedOrbifoldQuotient.orbitHomeomorph_mk
    (h : IsSeparatedOrbifoldQuotient G V π) (u : U) : h.orbitHomeomorph ⟦u⟧ = π u :=
  h.isGeometricQuotient.orbitHomeomorph_mk h.isQuotientMap u

/-- Evaluation of the inverse of `IsSeparatedOrbifoldQuotient.orbitHomeomorph` on $\pi(u)$. -/
@[simp]
lemma IsSeparatedOrbifoldQuotient.orbitHomeomorph_symm_apply
    (h : IsSeparatedOrbifoldQuotient G V π) (u : U) : h.orbitHomeomorph.symm (π u) = ⟦u⟧ :=
  h.isGeometricQuotient.orbitHomeomorph_symm_apply h.isQuotientMap u

/-- Universal continuous descent along a separated orbifold quotient $\pi : U \to M$. -/
theorem IsSeparatedOrbifoldQuotient.existsUnique_continuous_factor
    (h : IsSeparatedOrbifoldQuotient G V π) (Z : Type*) [TopologicalSpace Z] (f : U → Z)
    (hf_cont : Continuous f) (hf_inv : PaperLib.MulAction.IsInvariantMap G f) :
    ∃! fBar : M → Z, Continuous fBar ∧ fBar ∘ π = f := by
  let fQ : orbitRel.Quotient G U → Z := hf_inv.orbitRelQuotientLift
  have hfQ_comp : fQ ∘ Quotient.mk (orbitRel G U) = f := hf_inv.orbitRelQuotientLift_comp_mk
  have hmk : Topology.IsQuotientMap (Quotient.mk (orbitRel G U)) := isQuotientMap_quot_mk
  have hfQ_cont : Continuous fQ := hmk.continuous_iff.mpr (hfQ_comp.symm ▸ hf_cont)
  let e := h.orbitHomeomorph
  refine ⟨fQ ∘ e.symm, ⟨hfQ_cont.comp e.symm.continuous, by ext u; simp [fQ, e]⟩, ?_⟩
  rintro g ⟨_, hg_eq⟩; ext m; obtain ⟨u, rfl⟩ := h.isGeometricQuotient.surjective m
  have hgu : g (π u) = f u := congrFun hg_eq u; rw [hgu]; simp [fQ, e]

/-- Every separated orbifold quotient $\pi : U \to M$ has finite stabilizers everywhere on $U$. -/
theorem IsSeparatedOrbifoldQuotient.hasFiniteStabilizersOn
    (h : IsSeparatedOrbifoldQuotient G V π) : HasFiniteStabilizersOn G (Set.univ : Set U) := by
  intro u _
  obtain ⟨A, Vdom, Γ, σ, lift, φ, hcov, hcharts⟩ := h.2.2.2
  obtain ⟨α, v, hv, hφv⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (π u))
  have hc := hcharts α
  have hfin : Finite (Γ α) := hc.2.2.1
  have hcomp : φ α v = π (lift α v) := hc.2.2.2.2.2.2.2.1 v hv
  have hslice := hc.2.2.2.2.2.2.2.2.2
  obtain ⟨k, hk⟩ := mem_orbit_iff.mp
    (h.isGeometricQuotient.eq_iff_mem_orbit.mp (hcomp.symm.trans hφv))
  let conjMap : stabilizer G u → Γ α := fun g ↦
    ⟨k * g.1 * k⁻¹, (hslice (k * g.1 * k⁻¹) v hv v hv (by
      have hgu : g.1 • u = u := g.2
      calc (k * g.1 * k⁻¹) • lift α v
          = k • (g.1 • (k⁻¹ • (k • u))) := by rw [mul_smul, mul_smul, hk]
        _ = k • (g.1 • u) := by rw [inv_smul_smul]
        _ = lift α v := by rw [hgu, hk])).1⟩
  have hinj : Function.Injective conjMap := fun g₁ g₂ hEq ↦ Subtype.ext <| by
    have hval : k * g₁.1 * k⁻¹ = k * g₂.1 * k⁻¹ := congrArg Subtype.val hEq
    exact mul_left_cancel (mul_right_cancel hval)
  exact Finite.of_injective conjMap hinj
end OrbifoldProjections
section LocalChartDescent
variable {G V M : Type*} [Group G] {Vdom : Set V} {Γ : Subgroup G} {σ : G → V → V} {φ : V → M}
/-- Induced `MulAction` of a chart subgroup $\Gamma \le G$ on $V_{\mathrm{dom}} \subseteq V$. -/
@[instance_reducible]
def orbifoldChartMulAction (h1 : ∀ v ∈ Vdom, σ 1 v = v)
    (hmul : ∀ g₁ ∈ Γ, ∀ g₂ ∈ Γ, ∀ v ∈ Vdom,
      σ g₂ v ∈ Vdom ∧ σ (g₁ * g₂) v = σ g₁ (σ g₂ v)) : MulAction Γ Vdom where
  smul g v := ⟨σ g.1 v.1, (hmul g.1 g.2 g.1 g.2 v.1 v.2).1⟩
  one_smul v := Subtype.ext (h1 v.1 v.2)
  mul_smul g₁ g₂ v := Subtype.ext (hmul g₁.1 g₁.2 g₂.1 g₂.2 v.1 v.2).2

/-- Continuity of each $\sigma(g, \cdot)$ on $V_{\mathrm{dom}}$ equips
`MulAction.orbifoldChartMulAction` with `ContinuousConstSMul`. -/
theorem continuousConstSMul_orbifoldChartMulAction [TopologicalSpace V]
    (h1 : ∀ v ∈ Vdom, σ 1 v = v)
    (hmul : ∀ g₁ ∈ Γ, ∀ g₂ ∈ Γ, ∀ v ∈ Vdom,
      σ g₂ v ∈ Vdom ∧ σ (g₁ * g₂) v = σ g₁ (σ g₂ v))
    (hσ : ∀ g ∈ Γ, ContinuousOn (σ g) Vdom) :
    @ContinuousConstSMul Γ Vdom _ (orbifoldChartMulAction h1 hmul).toSMul := by
  let : MulAction Γ Vdom := orbifoldChartMulAction h1 hmul
  exact ⟨fun g ↦ (continuousOn_iff_continuous_domRestrict.mp (hσ g.1 g.2)).subtype_mk _⟩

/-- Descended local finite-quotient chart map $V_{\mathrm{dom}} / \Gamma \to M$. -/
def localChartQuotientDesc (h1 : ∀ v ∈ Vdom, σ 1 v = v)
    (hmul : ∀ g₁ ∈ Γ, ∀ g₂ ∈ Γ, ∀ v ∈ Vdom,
      σ g₂ v ∈ Vdom ∧ σ (g₁ * g₂) v = σ g₁ (σ g₂ v))
    (heq : ∀ v₁ ∈ Vdom, ∀ v₂ ∈ Vdom, φ v₁ = φ v₂ ↔ ∃ g ∈ Γ, σ g v₂ = v₁) :
    @orbitRel.Quotient Γ Vdom _ (orbifoldChartMulAction h1 hmul) → M := by
  let : MulAction Γ Vdom := orbifoldChartMulAction h1 hmul
  exact PaperLib.MulAction.IsInvariantMap.orbitRelQuotientLift (f := fun v : Vdom ↦ φ v.1) fun g v ↦
    (heq (g • v).1 (g • v).2 v.1 v.2).mpr ⟨g.1, g.2, rfl⟩

/-- Evaluation of `MulAction.localChartQuotientDesc` on a chart orbit class. -/
@[simp, grind =]
lemma localChartQuotientDesc_mk (h1 : ∀ v ∈ Vdom, σ 1 v = v)
    (hmul : ∀ g₁ ∈ Γ, ∀ g₂ ∈ Γ, ∀ v ∈ Vdom,
      σ g₂ v ∈ Vdom ∧ σ (g₁ * g₂) v = σ g₁ (σ g₂ v))
    (heq : ∀ v₁ ∈ Vdom, ∀ v₂ ∈ Vdom, φ v₁ = φ v₂ ↔ ∃ g ∈ Γ, σ g v₂ = v₁) (v : Vdom) :
    localChartQuotientDesc (φ := φ) h1 hmul heq
      (@Quotient.mk _ (@orbitRel Γ Vdom _ (orbifoldChartMulAction h1 hmul)) v) = φ v.1 := by
  let : MulAction Γ Vdom := orbifoldChartMulAction h1 hmul
  dsimp only [localChartQuotientDesc]
  exact PaperLib.MulAction.IsInvariantMap.orbitRelQuotientLift_mk _ v

/-- The descended local chart map $V_{\mathrm{dom}} / \Gamma \to M$ is injective. -/
theorem injective_localChartQuotientDesc (h1 : ∀ v ∈ Vdom, σ 1 v = v)
    (hmul : ∀ g₁ ∈ Γ, ∀ g₂ ∈ Γ, ∀ v ∈ Vdom,
      σ g₂ v ∈ Vdom ∧ σ (g₁ * g₂) v = σ g₁ (σ g₂ v))
    (heq : ∀ v₁ ∈ Vdom, ∀ v₂ ∈ Vdom, φ v₁ = φ v₂ ↔ ∃ g ∈ Γ, σ g v₂ = v₁) :
    Function.Injective (localChartQuotientDesc (φ := φ) h1 hmul heq) := by
  let : MulAction Γ Vdom := orbifoldChartMulAction h1 hmul
  intro q₁ q₂ hφ; induction q₁ using Quotient.inductionOn with | h v₁ =>
  induction q₂ using Quotient.inductionOn with | h v₂ =>
  rw [localChartQuotientDesc_mk h1 hmul heq v₁, localChartQuotientDesc_mk h1 hmul heq v₂] at hφ
  obtain ⟨g, hg, hgv⟩ := (heq v₁.1 v₁.2 v₂.1 v₂.2).mp hφ
  exact Quotient.sound (mem_orbit_iff.mpr ⟨⟨g, hg⟩, Subtype.ext hgv⟩)

/-- The range of $V_{\mathrm{dom}} / \Gamma \to M$ equals $\varphi(V_{\mathrm{dom}})$. -/
theorem range_localChartQuotientDesc (h1 : ∀ v ∈ Vdom, σ 1 v = v)
    (hmul : ∀ g₁ ∈ Γ, ∀ g₂ ∈ Γ, ∀ v ∈ Vdom,
      σ g₂ v ∈ Vdom ∧ σ (g₁ * g₂) v = σ g₁ (σ g₂ v))
    (heq : ∀ v₁ ∈ Vdom, ∀ v₂ ∈ Vdom, φ v₁ = φ v₂ ↔ ∃ g ∈ Γ, σ g v₂ = v₁) :
    Set.range (localChartQuotientDesc (φ := φ) h1 hmul heq) = φ '' Vdom := by
  let : MulAction Γ Vdom := orbifoldChartMulAction h1 hmul
  ext m; refine ⟨?_, fun ⟨v, hv, hm⟩ ↦ ⟨Quotient.mk (orbitRel Γ Vdom) ⟨v, hv⟩,
    (localChartQuotientDesc_mk h1 hmul heq ⟨v, hv⟩).trans hm⟩⟩
  rintro ⟨q, rfl⟩; induction q using Quotient.inductionOn with
  | h v => rw [localChartQuotientDesc_mk h1 hmul heq v]; exact ⟨v.1, v.2, rfl⟩

/-- When $\varphi$ is continuous on $V_{\mathrm{dom}}$, the descended chart map
$V_{\mathrm{dom}} / \Gamma \to M$ is continuous. -/
theorem continuous_localChartQuotientDesc [TopologicalSpace V] [TopologicalSpace M]
    (h1 : ∀ v ∈ Vdom, σ 1 v = v)
    (hmul : ∀ g₁ ∈ Γ, ∀ g₂ ∈ Γ, ∀ v ∈ Vdom,
      σ g₂ v ∈ Vdom ∧ σ (g₁ * g₂) v = σ g₁ (σ g₂ v))
    (heq : ∀ v₁ ∈ Vdom, ∀ v₂ ∈ Vdom, φ v₁ = φ v₂ ↔ ∃ g ∈ Γ, σ g v₂ = v₁)
    (hφ : ContinuousOn φ Vdom) :
    Continuous (localChartQuotientDesc (φ := φ) h1 hmul heq) := by
  let : MulAction Γ Vdom := orbifoldChartMulAction h1 hmul
  have hmk : Topology.IsQuotientMap (Quotient.mk (orbitRel Γ Vdom)) := isQuotientMap_quot_mk
  rw [hmk.continuous_iff]
  have hcomp : localChartQuotientDesc (φ := φ) h1 hmul heq ∘ Quotient.mk (orbitRel Γ Vdom) =
      Vdom.domRestrict φ := by
    ext v; exact localChartQuotientDesc_mk h1 hmul heq v
  rw [hcomp]
  exact continuousOn_iff_continuous_domRestrict.mp hφ

/-- When $\varphi|_{V_{\mathrm{dom}}} : V_{\mathrm{dom}} \to M$ is an open map, the descended
chart map $V_{\mathrm{dom}} / \Gamma \to M$ is an open map. -/
theorem isOpenMap_localChartQuotientDesc [TopologicalSpace V] [TopologicalSpace M]
    (h1 : ∀ v ∈ Vdom, σ 1 v = v)
    (hmul : ∀ g₁ ∈ Γ, ∀ g₂ ∈ Γ, ∀ v ∈ Vdom,
      σ g₂ v ∈ Vdom ∧ σ (g₁ * g₂) v = σ g₁ (σ g₂ v))
    (heq : ∀ v₁ ∈ Vdom, ∀ v₂ ∈ Vdom, φ v₁ = φ v₂ ↔ ∃ g ∈ Γ, σ g v₂ = v₁)
    (hopen : IsOpenMap (Vdom.domRestrict φ)) :
    IsOpenMap (localChartQuotientDesc (φ := φ) h1 hmul heq) := by
  let : MulAction Γ Vdom := orbifoldChartMulAction h1 hmul
  intro W hW
  have hpre : IsOpen (Quotient.mk (orbitRel Γ Vdom) ⁻¹' W) :=
    isQuotientMap_quot_mk.continuous.isOpen_preimage W hW
  have himg : localChartQuotientDesc (φ := φ) h1 hmul heq '' W =
      Vdom.domRestrict φ '' (Quotient.mk (orbitRel Γ Vdom) ⁻¹' W) := by
    ext m; refine ⟨?_, ?_⟩
    · rintro ⟨q, hq, rfl⟩
      induction q using Quotient.inductionOn with
      | h v => exact ⟨v, hq, (localChartQuotientDesc_mk h1 hmul heq v).symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨Quotient.mk (orbitRel Γ Vdom) v, hv, localChartQuotientDesc_mk h1 hmul heq v⟩
  rw [himg]
  exact hopen _ hpre

/-- When $\varphi|_{V_{\mathrm{dom}}}$ is continuous and open, the descended chart map
$V_{\mathrm{dom}} / \Gamma \to M$ is an open embedding. -/
theorem isOpenEmbedding_localChartQuotientDesc [TopologicalSpace V] [TopologicalSpace M]
    (h1 : ∀ v ∈ Vdom, σ 1 v = v)
    (hmul : ∀ g₁ ∈ Γ, ∀ g₂ ∈ Γ, ∀ v ∈ Vdom,
      σ g₂ v ∈ Vdom ∧ σ (g₁ * g₂) v = σ g₁ (σ g₂ v))
    (heq : ∀ v₁ ∈ Vdom, ∀ v₂ ∈ Vdom, φ v₁ = φ v₂ ↔ ∃ g ∈ Γ, σ g v₂ = v₁)
    (hφ : ContinuousOn φ Vdom) (hopen : IsOpenMap (Vdom.domRestrict φ)) :
    Topology.IsOpenEmbedding (localChartQuotientDesc (φ := φ) h1 hmul heq) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_localChartQuotientDesc h1 hmul heq hφ)
    (injective_localChartQuotientDesc h1 hmul heq)
    (isOpenMap_localChartQuotientDesc h1 hmul heq hopen)

/-- Local finite-quotient chart homeomorphism $V_{\mathrm{dom}} / \Gamma \simeq_t
\varphi(V_{\mathrm{dom}})$ induced by a continuous open chart projection
$\varphi|_{V_{\mathrm{dom}}}$. -/
noncomputable def localChartQuotientHomeomorph [TopologicalSpace V] [TopologicalSpace M]
    (h1 : ∀ v ∈ Vdom, σ 1 v = v)
    (hmul : ∀ g₁ ∈ Γ, ∀ g₂ ∈ Γ, ∀ v ∈ Vdom,
      σ g₂ v ∈ Vdom ∧ σ (g₁ * g₂) v = σ g₁ (σ g₂ v))
    (heq : ∀ v₁ ∈ Vdom, ∀ v₂ ∈ Vdom, φ v₁ = φ v₂ ↔ ∃ g ∈ Γ, σ g v₂ = v₁)
    (hφ : ContinuousOn φ Vdom) (hopen : IsOpenMap (Vdom.domRestrict φ)) :
    @orbitRel.Quotient Γ Vdom _ (orbifoldChartMulAction h1 hmul) ≃ₜ (φ '' Vdom) :=
  (isOpenEmbedding_localChartQuotientDesc h1 hmul heq hφ hopen).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_localChartQuotientDesc h1 hmul heq))

/-- Underlying value of `MulAction.localChartQuotientHomeomorph` on a chart orbit class. -/
@[simp, grind =]
lemma localChartQuotientHomeomorph_mk [TopologicalSpace V] [TopologicalSpace M]
    (h1 : ∀ v ∈ Vdom, σ 1 v = v)
    (hmul : ∀ g₁ ∈ Γ, ∀ g₂ ∈ Γ, ∀ v ∈ Vdom,
      σ g₂ v ∈ Vdom ∧ σ (g₁ * g₂) v = σ g₁ (σ g₂ v))
    (heq : ∀ v₁ ∈ Vdom, ∀ v₂ ∈ Vdom, φ v₁ = φ v₂ ↔ ∃ g ∈ Γ, σ g v₂ = v₁)
    (hφ : ContinuousOn φ Vdom) (hopen : IsOpenMap (Vdom.domRestrict φ)) (v : Vdom) :
    (localChartQuotientHomeomorph (φ := φ) h1 hmul heq hφ hopen
      (@Quotient.mk _ (@orbitRel Γ Vdom _ (orbifoldChartMulAction h1 hmul)) v) : M) = φ v.1 :=
  localChartQuotientDesc_mk h1 hmul heq v
end LocalChartDescent

/-- Every point $m \in M$ of a separated orbifold quotient $\pi : U \to M$ admits an open
neighborhood homeomorphic to $V_{\mathrm{dom}} / \Gamma$ for a continuous action of a finite
subgroup $\Gamma \le G$ on an open chart domain $V_{\mathrm{dom}} \subseteq V$. -/
theorem IsSeparatedOrbifoldQuotient.exists_localChart_homeomorph {G : Type*} {U : Type u}
    {M V : Type*} [Group G] [MulAction G U] [TopologicalSpace U] [TopologicalSpace M]
    [TopologicalSpace V] {π : U → M} (h : IsSeparatedOrbifoldQuotient G V π) (m : M) :
    ∃ (Vdom : Set V) (Γ : Subgroup G) (inst : MulAction Γ Vdom),
      IsOpen Vdom ∧ Finite Γ ∧ @ContinuousConstSMul Γ Vdom _ inst.toSMul ∧
      ∃ (W : Set M), IsOpen W ∧ m ∈ W ∧
        Nonempty (@orbitRel.Quotient Γ Vdom _ inst ≃ₜ W) := by
  obtain ⟨A, Vdom, Γ, σ, lift, φ, hcov, hcharts⟩ := h.2.2.2
  obtain ⟨α, hmW⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ m)
  obtain ⟨hVopen, hopen, hfin, hlift_cont, hσ_cont, h1, hmul, hcomp, hequiv, hslice⟩ := hcharts α
  have hWopen : IsOpen (φ α '' Vdom α) := by
    simpa [Set.range_domRestrict] using hopen Set.univ isOpen_univ
  have hφ_cont : ContinuousOn (φ α) (Vdom α) :=
    (h.isQuotientMap.continuous.comp_continuousOn hlift_cont).congr hcomp
  have heq : ∀ v₁ ∈ Vdom α, ∀ v₂ ∈ Vdom α, φ α v₁ = φ α v₂ ↔ ∃ g ∈ Γ α, σ α g v₂ = v₁ := by
    intro v₁ hv₁ v₂ hv₂
    rw [hcomp v₁ hv₁, hcomp v₂ hv₂, h.isGeometricQuotient.eq_iff_mem_orbit, mem_orbit_iff]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, hslice g v₁ hv₁ v₂ hv₂ hg⟩, fun ⟨g, hgΓ, hgv⟩ ↦ ?_⟩
    exact ⟨g, by rw [← hequiv g hgΓ v₂ hv₂, hgv]⟩
  exact ⟨Vdom α, Γ α, orbifoldChartMulAction h1 hmul, hVopen, hfin,
    continuousConstSMul_orbifoldChartMulAction h1 hmul hσ_cont, φ α '' Vdom α, hWopen, hmW,
    ⟨localChartQuotientHomeomorph (φ := φ α) h1 hmul heq hφ_cont hopen⟩⟩

/-- Every continuous action of a finite group $G$ on a Hausdorff space $U$ makes
`Quotient.mk (orbitRel G U)` onto $U / G$ a separated orbifold quotient modeled on $U$. -/
theorem isSeparatedOrbifoldQuotient_quotientMk_of_finite (G : Type*) (U : Type u)
    [Group G] [Finite G] [MulAction G U] [TopologicalSpace U] [ContinuousConstSMul G U]
    [T2Space U] : IsSeparatedOrbifoldQuotient G U (Quotient.mk (orbitRel G U)) := by
  let π : U → orbitRel.Quotient G U := Quotient.mk (orbitRel G U)
  have hgeom : PaperLib.MulAction.IsGeometricQuotient G π :=
    PaperLib.MulAction.isGeometricQuotient_quotientMk
  have hquot : Topology.IsQuotientMap π := isQuotientMap_quot_mk
  have ht2 : T2Space (orbitRel.Quotient G U) :=
    IsGeometricQuotient.t2Space_of_isOpenMap_of_isOrbitSpecializationClosed hgeom
      isOpenMap_quotient_mk'_mul (isOrbitSpecializationClosed_of_finite G U)
  refine ⟨ht2, hquot, hgeom, PUnit.{u + 1}, fun _ ↦ Set.univ, fun _ ↦ ⊤, fun _ g v ↦ g • v,
    fun _ v ↦ v, fun _ ↦ π, ?_, fun _ ↦ ?_⟩
  · ext m; simp only [Set.mem_iUnion, Set.image_univ, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨u, rfl⟩ := hgeom.surjective m; exact ⟨PUnit.unit, u, rfl⟩
  · refine ⟨isOpen_univ, isOpenMap_quotient_mk'_mul.comp isOpen_univ.isOpenMap_subtype_val,
      Subtype.finite, continuousOn_id, fun g _ ↦ (continuous_const_smul g).continuousOn,
      fun _ _ ↦ one_smul G _, fun _ _ _ _ _ _ ↦ ⟨Set.mem_univ _, mul_smul _ _ _⟩,
      fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun g _ _ _ _ hg ↦ ⟨Subgroup.mem_top g, hg⟩⟩

/-- Every continuous action of a finite group $G$ on a Hausdorff space $U$ admits a separated
orbifold quotient modeled on $U$. -/
theorem hasSeparatedOrbifoldQuotient_of_finite (G : Type*) (U : Type u)
    [Group G] [Finite G] [MulAction G U] [TopologicalSpace U] [ContinuousConstSMul G U]
    [T2Space U] : HasSeparatedOrbifoldQuotient G U U :=
  ⟨orbitRel.Quotient G U, inferInstance, Quotient.mk (orbitRel G U),
    isSeparatedOrbifoldQuotient_quotientMk_of_finite G U⟩

/-- For any continuous action of a finite group $G$ on an ambient Hausdorff space $H$ and any open
`SubMulAction` $U \subseteq H$, $U \to U / G$ is a separated orbifold quotient modeled on $H$. -/
theorem isSeparatedOrbifoldQuotient_quotientMk_subMulAction_of_finite (G : Type*) {H : Type u}
    [Group G] [Finite G] [MulAction G H] [TopologicalSpace H] [ContinuousConstSMul G H]
    [T2Space H] (U : SubMulAction G H) (hU : IsOpen (U : Set H)) :
    IsSeparatedOrbifoldQuotient G H (Quotient.mk (orbitRel G U)) := by
  classical
  let π : U → orbitRel.Quotient G U := Quotient.mk (orbitRel G U)
  have hgeom : PaperLib.MulAction.IsGeometricQuotient G π :=
    PaperLib.MulAction.isGeometricQuotient_quotientMk
  have hquot : Topology.IsQuotientMap π := isQuotientMap_quot_mk
  have ht2 : T2Space (orbitRel.Quotient G U) :=
    IsGeometricQuotient.t2Space_of_isOpenMap_of_isOrbitSpecializationClosed hgeom
      isOpenMap_quotient_mk'_mul (isOrbitSpecializationClosed_of_finite G U)
  let lift : U → H → U := fun α v ↦ if hv : v ∈ (U : Set H) then ⟨v, hv⟩ else α
  let φ : U → H → orbitRel.Quotient G U := fun α v ↦ π (lift α v)
  have himg : ∀ α : U, φ α '' (U : Set H) = Set.univ := fun α ↦ by
    ext m; simp only [Set.mem_image, Set.mem_univ, iff_true, φ, lift]
    obtain ⟨⟨u, hu⟩, rfl⟩ := hgeom.surjective m
    have hu' : u ∈ (U : Set H) := hu; exact ⟨u, hu', by rw [dite_eq_left hu']⟩
  have hres_lift : ∀ α : U, (U : Set H).domRestrict (lift α) = id := fun α ↦ by
    ext ⟨v, hv⟩; dsimp only [Set.domRestrict_apply, lift, id_eq]; rw [dite_eq_left hv]
  have hres_φ : ∀ α : U, (U : Set H).domRestrict (φ α) = π := fun α ↦ by
    ext ⟨v, hv⟩; dsimp only [Set.domRestrict_apply, φ, lift]; rw [dite_eq_left hv]
  refine ⟨ht2, hquot, hgeom, U, fun _ ↦ (U : Set H), fun _ ↦ ⊤, fun _ g v ↦ g • v,
    lift, φ, ?_, fun α ↦ ?_⟩
  · ext m; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨u, rfl⟩ := hgeom.surjective m; exact ⟨u, (himg u).symm ▸ Set.mem_univ _⟩
  · refine ⟨hU, (hres_φ α).symm ▸ isOpenMap_quotient_mk'_mul, Subtype.finite,
      continuousOn_iff_continuous_domRestrict.mpr ((hres_lift α).symm ▸ continuous_id),
      fun g _ ↦ (continuous_const_smul g).continuousOn, fun _ _ ↦ one_smul G _,
      fun _ _ g₂ _ v hv ↦ ⟨U.smul_mem g₂ hv, mul_smul _ _ _⟩, fun _ _ ↦ rfl,
      fun g _ v hv ↦ ?_, fun g v₁ hv₁ v₂ hv₂ hg ↦ ?_⟩
    · have hgv : g • v ∈ (U : Set H) := U.smul_mem g hv
      dsimp only [lift]; rw [dite_eq_left hv, dite_eq_left hgv]; rfl
    · dsimp only [lift] at hg
      rw [dite_eq_left hv₁, dite_eq_left hv₂] at hg
      exact ⟨Subgroup.mem_top g, congrArg Subtype.val hg⟩

/-- Every open `SubMulAction` $U \subseteq H$ inside an ambient Hausdorff $G$-space $H$ for a
finite group $G$ acting continuously admits a separated orbifold quotient modeled on $H$. -/
theorem hasSeparatedOrbifoldQuotient_subMulAction_of_finite (G : Type*) {H : Type u}
    [Group G] [Finite G] [MulAction G H] [TopologicalSpace H] [ContinuousConstSMul G H]
    [T2Space H] (U : SubMulAction G H) (hU : IsOpen (U : Set H)) :
    HasSeparatedOrbifoldQuotient G U H :=
  ⟨orbitRel.Quotient G U, inferInstance, Quotient.mk (orbitRel G U),
    isSeparatedOrbifoldQuotient_quotientMk_subMulAction_of_finite G U hU⟩

/-- Every open $G$-invariant subset `U : Set H` of an ambient Hausdorff $G$-space $H$ for a finite
group $G$ acting continuously admits a separated orbifold quotient modeled on $H$. -/
theorem hasSeparatedOrbifoldQuotient_invariantOpen_of_finite {G : Type*} {H : Type u}
    [Group G] [Finite G] [MulAction G H] [TopologicalSpace H] [ContinuousConstSMul G H]
    [T2Space H] {U : Set H} (hinv : PaperLib.MulAction.IsInvariantSet G U) (hU : IsOpen U) :
    HasSeparatedOrbifoldQuotient G hinv.toSubMulAction H :=
  hasSeparatedOrbifoldQuotient_subMulAction_of_finite G hinv.toSubMulAction
    (hinv.coe_toSubMulAction.symm ▸ hU)
end SeparatedOrbifoldQuotient

/-! ### Sign-involution and discontinuous bounded-sign witnesses on $\mathbb{R}$ -/
section ZModTwoSignWitness
/-- Scalar action formula of `Multiplicative (ZMod 2)` on $\mathbb{R}$ (`x ↦ -x`). -/
def zmodTwoSignAct (g : Multiplicative (ZMod 2)) (x : ℝ) : ℝ :=
  if Multiplicative.toAdd g = 0 then x else -x

/-- Definitional equation for `MulAction.zmodTwoSignAct`. -/
lemma zmodTwoSignAct_def :
    zmodTwoSignAct = fun (g : Multiplicative (ZMod 2)) (x : ℝ) ↦
      if Multiplicative.toAdd g = 0 then x else -x := rfl

/-- Evaluation formula for `MulAction.zmodTwoSignAct`. -/
@[simp, grind =]
lemma zmodTwoSignAct_apply (g : Multiplicative (ZMod 2)) (x : ℝ) :
    zmodTwoSignAct g x = if Multiplicative.toAdd g = 0 then x else -x := rfl

/-- Multiplicativity law for `MulAction.zmodTwoSignAct`. -/
lemma zmodTwoSignAct_mul (g₁ g₂ : Multiplicative (ZMod 2)) (x : ℝ) :
    zmodTwoSignAct (g₁ * g₂) x = zmodTwoSignAct g₁ (zmodTwoSignAct g₂ x) := by
  rw [zmodTwoSignAct_apply, zmodTwoSignAct_apply, zmodTwoSignAct_apply, toAdd_mul]
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h01 (Multiplicative.toAdd g₁) with h₁ | h₁ <;>
    rcases h01 (Multiplicative.toAdd g₂) with h₂ | h₂ <;> simp [h₁, h₂, h10, h11]

/-- Sign-involution `MulAction` of `Multiplicative (ZMod 2)` on $\mathbb{R}$ (`x ↦ -x`). -/
@[instance_reducible]
def zmodTwoSignMulAction : MulAction (Multiplicative (ZMod 2)) ℝ :=
  { smul := zmodTwoSignAct, one_smul := fun _ ↦ rfl, mul_smul := zmodTwoSignAct_mul }
attribute [local instance] zmodTwoSignMulAction
private lemma continuousConstSMul_zmodTwoSign :
    ContinuousConstSMul (Multiplicative (ZMod 2)) ℝ := ⟨fun g ↦ by
  change Continuous fun x : ℝ ↦ if Multiplicative.toAdd g = 0 then x else -x
  split_ifs
  · exact continuous_id
  · exact continuous_neg⟩

/-- Positive `[Nontrivial]` witness: $\mathbb{R} \to \mathbb{R} / (\mathbb{Z}/2\mathbb{Z})$ is a
separated orbifold quotient modeled on $\mathbb{R}$. -/
theorem isSeparatedOrbifoldQuotient_zmodTwoSignReal :
    IsSeparatedOrbifoldQuotient (Multiplicative (ZMod 2)) ℝ
      (Quotient.mk (orbitRel (Multiplicative (ZMod 2)) ℝ)) := by
  have : ContinuousConstSMul (Multiplicative (ZMod 2)) ℝ := continuousConstSMul_zmodTwoSign
  have : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
  exact isSeparatedOrbifoldQuotient_quotientMk_of_finite (Multiplicative (ZMod 2)) ℝ

/-- Negative witness: `fun _ : ℝ ↦ (0 : ℝ)` is not a separated orbifold quotient. -/
theorem not_isSeparatedOrbifoldQuotient_constZero_real :
    ¬ IsSeparatedOrbifoldQuotient (Multiplicative (ZMod 2)) ℝ (fun _ : ℝ ↦ (0 : ℝ)) :=
  fun h ↦ by obtain ⟨_, hu⟩ := h.isGeometricQuotient.surjective (1 : ℝ); exact zero_ne_one hu

/-- Positive `[Nontrivial]` witness for `MulAction.HasSeparatedOrbifoldQuotient` on $\mathbb{R}$. -/
theorem hasSeparatedOrbifoldQuotient_zmodTwoSignReal :
    HasSeparatedOrbifoldQuotient (Multiplicative (ZMod 2)) ℝ ℝ :=
  ⟨orbitRel.Quotient (Multiplicative (ZMod 2)) ℝ, inferInstance,
    Quotient.mk (orbitRel (Multiplicative (ZMod 2)) ℝ),
    isSeparatedOrbifoldQuotient_zmodTwoSignReal⟩

/-- Positive `[Nontrivial]` witness for `MulAction.IsOrbitSpecializationClosed` on $\mathbb{R}$. -/
theorem isOrbitSpecializationClosed_zmodTwoSignReal :
    IsOrbitSpecializationClosed (Multiplicative (ZMod 2)) ℝ := by
  have : ContinuousConstSMul (Multiplicative (ZMod 2)) ℝ := continuousConstSMul_zmodTwoSign
  have : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
  exact isOrbitSpecializationClosed_of_finite (Multiplicative (ZMod 2)) ℝ

/-- Positive `[Nontrivial]` witness for `MulAction.HasFiniteStabilizersOn` on $\mathbb{R}$. -/
theorem hasFiniteStabilizersOn_zmodTwoSignReal :
    HasFiniteStabilizersOn (Multiplicative (ZMod 2)) (Set.univ : Set ℝ) := by
  have : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
  exact fun _ _ ↦ Subtype.finite

/-- Negative witness for `HasFiniteStabilizersOn` under trivial `Multiplicative ℤ` on `ℝ`. -/
theorem not_hasFiniteStabilizersOn_real_add :
    ¬ @HasFiniteStabilizersOn (Multiplicative ℤ) ℝ _
        (MulAction.compHom ℝ (1 : Multiplicative ℤ →* Equiv.Perm ℝ)) (Set.univ : Set ℝ) := by
  let : MulAction (Multiplicative ℤ) ℝ := MulAction.compHom ℝ (1 : Multiplicative ℤ →* Equiv.Perm ℝ)
  intro hfin; have hfin0 : Finite (stabilizer (Multiplicative ℤ) (0 : ℝ)) := hfin 0 (Set.mem_univ 0)
  have htop : stabilizer (Multiplicative ℤ) (0 : ℝ) = ⊤ := by ext g; simp [compHom_smul_def]
  rw [htop] at hfin0
  have : Finite ℤ := Finite.of_equiv (⊤ : Subgroup (Multiplicative ℤ))
    (Subgroup.topEquiv.toEquiv.trans Multiplicative.toAdd); exact not_finite ℤ

/-- Negative witness: the trivial `Multiplicative ℤ`-action on `ℝ` has infinite stabilizers and
hence admits no separated orbifold quotient for any model space `V`. -/
theorem not_hasSeparatedOrbifoldQuotient_real_add (V : Type*) [TopologicalSpace V] :
    ¬ @HasSeparatedOrbifoldQuotient (Multiplicative ℤ) ℝ V _
        (MulAction.compHom ℝ (1 : Multiplicative ℤ →* Equiv.Perm ℝ)) _ _ := by
  let : MulAction (Multiplicative ℤ) ℝ := MulAction.compHom ℝ (1 : Multiplicative ℤ →* Equiv.Perm ℝ)
  rintro ⟨M, tM, π, h⟩; let : TopologicalSpace M := tM
  exact not_hasFiniteStabilizersOn_real_add h.hasFiniteStabilizersOn

/-- For the `Multiplicative (ZMod 2)` sign action on $\mathbb{R}$, $\mathrm{Stab}(0) \ne \bot$. -/
theorem stabilizer_zmodTwoSignReal_zero_ne_bot :
    stabilizer (Multiplicative (ZMod 2)) (0 : ℝ) ≠ ⊥ := by
  intro hbot
  have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈ stabilizer (Multiplicative (ZMod 2)) (0 : ℝ) := by
    change zmodTwoSignAct (Multiplicative.ofAdd (1 : ZMod 2)) 0 = 0; simp
  rw [hbot, Subgroup.mem_bot] at hmem
  exact absurd (Multiplicative.ofAdd.injective hmem) (by decide)

/-- For the `Multiplicative (ZMod 2)` sign action on $\mathbb{R}$, $\mathrm{Stab}(1) = \bot$. -/
theorem stabilizer_zmodTwoSignReal_one_eq_bot :
    stabilizer (Multiplicative (ZMod 2)) (1 : ℝ) = ⊥ := by
  ext g; rw [mem_stabilizer_iff, Subgroup.mem_bot]
  change zmodTwoSignAct g 1 = 1 ↔ g = 1; rw [zmodTwoSignAct_apply]
  refine ⟨fun hg ↦ ?_, fun hg ↦ by subst hg; simp⟩
  by_cases h0 : Multiplicative.toAdd g = 0
  · exact Multiplicative.toAdd.injective h0
  · rw [ite_eq_right h0] at hg; linarith

/-- Under the `Multiplicative (ZMod 2)` sign action on `ℝ`, no `Fin 2` chart model exists. -/
theorem not_hasSeparatedOrbifoldQuotient_zmodTwoSignReal_finTwo :
    ¬ HasSeparatedOrbifoldQuotient (Multiplicative (ZMod 2)) ℝ (Fin 2) := by
  rintro ⟨M, tM, π, h⟩; let : TopologicalSpace M := tM
  obtain ⟨A, Vdom, _, _, _, φ, hcov, hcharts⟩ := h.2.2.2
  obtain ⟨α, hmemW⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (π 0))
  have hopenW : IsOpen (φ α '' Vdom α) := by
    simpa [Set.range_domRestrict] using (hcharts α).2.1 Set.univ isOpen_univ
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (hopenW.preimage h.isQuotientMap.continuous) 0 hmemW
  have hmem_pair : ∀ x : ℝ, |x| < ε → π x = φ α 0 ∨ π x = φ α 1 := fun x hx ↦ by
    obtain ⟨v, _, hv_eq⟩ := hball (by simpa [Real.dist_eq] using hx)
    fin_cases v
    · exact Or.inl hv_eq.symm
    · exact Or.inr hv_eq.symm
  have hne_pos : ∀ {x y : ℝ}, 0 < x → x < y → π x ≠ π y := fun hx hxy heq ↦ by
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp (h.isGeometricQuotient.eq_iff_mem_orbit.mp heq)
    change zmodTwoSignAct g _ = _ at hg
    rw [zmodTwoSignAct_apply] at hg; split_ifs at hg <;> linarith
  have h1 := hmem_pair (ε / 4) (by rw [abs_of_pos (by linarith)]; linarith)
  have h2 := hmem_pair (ε / 3) (by rw [abs_of_pos (by linarith)]; linarith)
  have h3 := hmem_pair (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> first
    | exact hne_pos (by linarith) (by linarith) (h1.trans h2.symm)
    | exact hne_pos (by linarith) (by linarith) (h1.trans h3.symm)
    | exact hne_pos (by linarith) (by linarith) (h2.trans h3.symm)
end ZModTwoSignWitness
section BoundedSignWitness
/-- Discontinuous bounded-sign action formula of `Multiplicative (ZMod 2)` on $\mathbb{R}$,
negating $(-1, 1)$ and fixing $(-\infty, -1] \cup [1, \infty)$. -/
noncomputable def boundedSignAct (g : Multiplicative (ZMod 2)) (x : ℝ) : ℝ :=
  if Multiplicative.toAdd g = 0 then x else if |x| < 1 then -x else x

/-- Definitional equation for `MulAction.boundedSignAct`. -/
lemma boundedSignAct_def :
    boundedSignAct = fun (g : Multiplicative (ZMod 2)) (x : ℝ) ↦
      if Multiplicative.toAdd g = 0 then x else if |x| < 1 then -x else x := rfl

/-- Evaluation formula for `MulAction.boundedSignAct`. -/
@[simp, grind =]
lemma boundedSignAct_apply (g : Multiplicative (ZMod 2)) (x : ℝ) :
    boundedSignAct g x = if Multiplicative.toAdd g = 0 then x else if |x| < 1 then -x else x := rfl

/-- Multiplicativity law for `MulAction.boundedSignAct`. -/
lemma boundedSignAct_mul (g₁ g₂ : Multiplicative (ZMod 2)) (x : ℝ) :
    boundedSignAct (g₁ * g₂) x = boundedSignAct g₁ (boundedSignAct g₂ x) := by
  rw [boundedSignAct_apply, boundedSignAct_apply, boundedSignAct_apply, toAdd_mul]
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases hx : |x| < 1 <;>
    rcases h01 (Multiplicative.toAdd g₁) with h₁ | h₁ <;>
    rcases h01 (Multiplicative.toAdd g₂) with h₂ | h₂ <;> simp [h₁, h₂, hx, h10, h11]

/-- Discontinuous bounded-sign `MulAction` of `Multiplicative (ZMod 2)` on $\mathbb{R}$. -/
@[instance_reducible]
noncomputable def boundedSignMulAction : MulAction (Multiplicative (ZMod 2)) ℝ :=
  { smul := boundedSignAct, one_smul := fun _ ↦ rfl, mul_smul := boundedSignAct_mul }
attribute [local instance] boundedSignMulAction
private lemma tendsto_one_sub_inv_add_two :
    Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2) : ℝ)) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2) : ℝ)) =
      fun n : ℕ ↦ 1 - (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) := by ext n; push_cast; ring
  rw [h2]; simpa using tendsto_const_nhds.sub (h0.comp (Filter.tendsto_add_atTop_nat 1))

private lemma boundedSign_orbit_seq (n : ℕ) :
    Multiplicative.ofAdd (1 : ZMod 2) • (-(1 - 1 / ((n : ℝ) + 2))) = 1 - 1 / ((n : ℝ) + 2) := by
  have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
  have hlt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have habs : |-(1 - 1 / ((n : ℝ) + 2))| < 1 := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
  have h10 : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 0 := by decide
  change boundedSignAct (Multiplicative.ofAdd (1 : ZMod 2)) (-(1 - 1 / ((n : ℝ) + 2))) = _
  rw [boundedSignAct_apply, ite_eq_right h10, ite_eq_left habs, neg_neg]

private lemma not_boundedSign_orbit_one_neg_one (g : Multiplicative (ZMod 2)) :
    g • (-1 : ℝ) ≠ 1 := by
  intro hg; change boundedSignAct g (-1) = 1 at hg; rw [boundedSignAct_apply] at hg
  have h1 : ¬ |(-1 : ℝ)| < 1 := by norm_num
  split_ifs at hg <;> linarith

/-- The discontinuous bounded-sign action on $\mathbb{R}$ is not orbit specialization-closed. -/
theorem not_isOrbitSpecializationClosed_boundedSignReal :
    ¬ IsOrbitSpecializationClosed (Multiplicative (ZMod 2)) ℝ := by
  intro hcl; have hlim := tendsto_one_sub_inv_add_two
  obtain ⟨g, hg⟩ := orbitRel_of_tendsto_of_isOrbitSpecializationClosed hcl hlim hlim.neg
    (Filter.Eventually.of_forall fun n ↦ ⟨Multiplicative.ofAdd 1, boundedSign_orbit_seq n⟩)
  exact not_boundedSign_orbit_one_neg_one g hg

/-- Under the discontinuous bounded-sign action of `Multiplicative (ZMod 2)` on $\mathbb{R}$, no
continuous geometric quotient onto a Hausdorff space exists. -/
theorem not_exists_t2Space_continuous_isGeometricQuotient_boundedSignReal :
    ¬ ∃ (M : Type*) (tM : TopologicalSpace M) (π : ℝ → M),
        @T2Space M tM ∧ @Continuous ℝ M _ tM π ∧
          PaperLib.MulAction.IsGeometricQuotient (Multiplicative (ZMod 2)) π := by
  rintro ⟨M, tM, π, ht2, hcont, hgeom⟩
  let : TopologicalSpace M := tM; have : T2Space M := ht2
  have hlim := tendsto_one_sub_inv_add_two
  have hqeq : ∀ n : ℕ, π (1 - 1 / ((n : ℝ) + 2)) = π (-(1 - 1 / ((n : ℝ) + 2))) := fun n ↦
    hgeom.eq_iff_mem_orbit.mpr (mem_orbit_iff.mpr ⟨Multiplicative.ofAdd 1, boundedSign_orbit_seq n⟩)
  have ht1' : Filter.Tendsto (fun n : ℕ ↦ π (-(1 - 1 / ((n : ℝ) + 2)))) Filter.atTop (nhds (π 1)) :=
    by simpa only [Function.comp_def, hqeq] using (hcont.tendsto 1).comp hlim
  have heq : π 1 = π (-1) := tendsto_nhds_unique ht1' ((hcont.tendsto (-1)).comp hlim.neg)
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp (hgeom.eq_iff_mem_orbit.mp heq)
  exact not_boundedSign_orbit_one_neg_one g hg

/-- The discontinuous bounded-sign action on $\mathbb{R}$ has no separated orbifold quotient. -/
theorem not_hasSeparatedOrbifoldQuotient_boundedSignReal (V : Type*) [TopologicalSpace V] :
    ¬ HasSeparatedOrbifoldQuotient (Multiplicative (ZMod 2)) ℝ V := fun ⟨M, tM, π, h⟩ ↦ by
  let : TopologicalSpace M := tM
  exact not_exists_t2Space_continuous_isGeometricQuotient_boundedSignReal
    ⟨M, tM, π, h.t2Space, h.isQuotientMap.continuous, h.isGeometricQuotient⟩
end BoundedSignWitness
end MulAction
