module

public import PaperLib.NumberTheory.ModularForms.MoonshineGroup.OrbitStructure
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField
public import TauCeti.Analysis.Complex.RiemannSurface.Ramification
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.ModularFunctionField
import PaperLib.NumberTheory.ModularForms.UniformizerDescent
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Elliptic.LocalMultiplicity
import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.RamificationDegree
import TauCeti.Analysis.Complex.Fuchsian.Covolume
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Extension
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Cofinite
import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Different.Tame
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Decomposition
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero

/-!
# Function Field, Riemann–Hurwitz, and Gauss–Bonnet Genus for $X_0(N)^+$

Identifies the meromorphic function field $\mathcal{M}(X_0(N)^+)$ as the Galois fixed field of
$\mathcal{M}(X_0(N))$ under the projective moonshine group quotient
$\Gamma_0(N)^+ / \Gamma_0(N) \cong (\mathbb{Z}/2\mathbb{Z})^{\omega(N)}$, proves the
algebraic Riemann–Hurwitz identity for $X_0(N) \to X_0(N)^+$, and derives the non-circular
Gauss–Bonnet hyperbolic covolume identity for the genuine algebraic genus
`TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve N))`.

## Main declarations

- `ModularForm.isFunctionField_moonshineCurve`, `ModularForm.isIntegrallyClosedIn_moonshineCurve`.
- `ModularForm.riemannHurwitz_X0_moonshineCurve`: exact algebraic Riemann–Hurwitz formula relating
  the genus of $X_0(N)$ and $X_0(N)^+$ via the ramification degree of the covering
  $X_0(N) \to X_0(N)^+$.
- `ModularForm.oneCuspGaussBonnetVolume_genus_moonshineCurve_eq_covolume`: non-circular
  Gauss–Bonnet hyperbolic area identity for the genuine genus, unique cusp, and elliptic orbits
  of `(moonshineGroup N).detOnePSLImage`.
-/

@[expose] public section

namespace ModularForm

open AutomorphicForm Complex Matrix Matrix.SpecialLinearGroup Real Subgroup
  Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface UpperHalfPlane
open scoped MatrixGroups Pointwise TauCeti.ExactDivisor Topology

private lemma periods_moonshineGroup (N : ℕ) :
    (moonshineGroup N).periods = AddSubgroup.zmultiples (1 : ℝ) := by
  have hneg : (-1 : GL (Fin 2) ℝ) ∈ moonshineGroup N := gamma0_le_moonshineGroup N
    (Subgroup.mem_map.mpr ⟨-1, by simp [CongruenceSubgroup.Gamma0_mem],
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩)
  rw [Subgroup.periods, Subgroup.adjoinNegOne_eq_self_iff.mpr hneg]
  exact strictPeriods_moonshineGroup N

private lemma isFiniteRelIndex_gamma0PSL_moonshinePSL (N : ℕ) :
    ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).IsFiniteRelIndex
      (moonshineGroup N).detOnePSLImage :=
  Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr <| by
    rw [Subgroup.relIndex, index_gamma0PSL_in_moonshinePSL]; positivity

private noncomputable def moonshineAutHom (N : ℕ) :
    (moonshineGroup N).detOnePSLImage →*
      (MeromorphicFunction
          (((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).CompactifiedQuotient) ≃ₐ[ℂ]
        MeromorphicFunction
          (((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).CompactifiedQuotient))
    where
  toFun g := (Subgroup.compactifiedQuotientConjComap (moonshinePSL_normalizes_gamma0PSL N g)).symm
  map_one' := by
    rw [Subgroup.compactifiedQuotientConjComap_of_mem (Subgroup.one_mem _)]
    rfl
  map_mul' g₁ g₂ := by
    apply AlgEquiv.ext; intro F
    have htr := Subgroup.compactifiedQuotientConjComap_trans
      (moonshinePSL_normalizes_gamma0PSL N g₂) (moonshinePSL_normalizes_gamma0PSL N g₁)
    change (Subgroup.compactifiedQuotientConjComap
      (moonshinePSL_normalizes_gamma0PSL N (g₁ * g₂))).symm F =
      (Subgroup.compactifiedQuotientConjComap
        (moonshinePSL_normalizes_gamma0PSL N g₁)).symm
        ((Subgroup.compactifiedQuotientConjComap
          (moonshinePSL_normalizes_gamma0PSL N g₂)).symm F)
    apply (Subgroup.compactifiedQuotientConjComap
      (moonshinePSL_normalizes_gamma0PSL N (g₁ * g₂))).injective
    rw [AlgEquiv.apply_symm_apply, htr, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]

private lemma moonshineAutHom_symm_apply (N : ℕ) (g : (moonshineGroup N).detOnePSLImage)
    (F : MeromorphicFunction (PaperLib.ModularCurve.X0 N)) (x : PaperLib.ModularCurve.X0 N) :
    (moonshineAutHom N g).symm F x =
      F (Subgroup.compactifiedQuotientConj (moonshinePSL_normalizes_gamma0PSL N g) x) := by
  change Subgroup.compactifiedQuotientConjComap (moonshinePSL_normalizes_gamma0PSL N g) F x = _
  exact Subgroup.compactifiedQuotientConjComap_apply _ F x

private lemma moonshineAutHom_apply_of_mem_fixedField {N : ℕ}
    {F : MeromorphicFunction (PaperLib.ModularCurve.X0 N)}
    (hF : F ∈ IntermediateField.fixedField (moonshineAutHom N).range)
    (g : (moonshineGroup N).detOnePSLImage) (x : PaperLib.ModularCurve.X0 N) :
    F (Subgroup.compactifiedQuotientConj (moonshinePSL_normalizes_gamma0PSL N g) x) = F x := by
  have hfix : moonshineAutHom N g F = F :=
    (IntermediateField.mem_fixedField_iff _ F).mp hF (moonshineAutHom N g) ⟨g, rfl⟩
  have hsymm : (moonshineAutHom N g).symm F = F := by
    calc (moonshineAutHom N g).symm F = (moonshineAutHom N g).symm (moonshineAutHom N g F) := by
          rw [hfix]
      _ = F := (moonshineAutHom N g).symm_apply_apply F
  have happ := congrArg (fun G : MeromorphicFunction (PaperLib.ModularCurve.X0 N) ↦ G x) hsymm
  simpa only [moonshineAutHom_symm_apply] using happ

private lemma ker_moonshineAutHom (N : ℕ) [NeZero N] :
    (moonshineAutHom N).ker =
      ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).subgroupOf
        (moonshineGroup N).detOnePSLImage := by
  ext g
  simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro hg
    have hact : ∀ x : PaperLib.ModularCurve.X0 N,
        Subgroup.compactifiedQuotientConj (moonshinePSL_normalizes_gamma0PSL N g) x = x := by
      intro x
      apply PaperLib.ModularCurve.placeOfPointX0_injective N
      apply TauCeti.Place.integers_injective
      ext F
      rw [PaperLib.ModularCurve.integers_placeOfPointX0,
        PaperLib.ModularCurve.integers_placeOfPointX0]
      have hF : (moonshineAutHom N g).symm F = F := by
        rw [hg]; rfl
      have hx := congrArg (fun G : MeromorphicFunction (PaperLib.ModularCurve.X0 N) ↦ G x) hF
      rw [moonshineAutHom_symm_apply] at hx
      rw [hx]
    have : Countable (moonshineGroup N).detOnePSLImage := by
      let Δ := (CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R
      choose sec hsec using surjective_moonshinePSLExactDivisorHom N
      have hinj : Function.Injective (fun x : (moonshineGroup N).detOnePSLImage ↦
          (moonshinePSLExactDivisorHom N x,
            (⟨((sec (moonshinePSLExactDivisorHom N x))⁻¹ * x).1, by
              have hker : (sec (moonshinePSLExactDivisorHom N x))⁻¹ * x ∈
                  (moonshinePSLExactDivisorHom N).ker := by
                rw [MonoidHom.mem_ker, map_mul, map_inv, hsec, inv_mul_cancel]
              rw [ker_moonshinePSLExactDivisorHom] at hker
              exact hker⟩ : Δ))) := by
        intro x₁ x₂ h
        have h1 : moonshinePSLExactDivisorHom N x₁ = moonshinePSLExactDivisorHom N x₂ :=
          congrArg Prod.fst h
        have h2 : (sec (moonshinePSLExactDivisorHom N x₁))⁻¹ * x₁ =
            (sec (moonshinePSLExactDivisorHom N x₂))⁻¹ * x₂ :=
          Subtype.ext (congrArg (fun p ↦ p.2.1) h)
        rw [h1] at h2
        exact mul_left_cancel h2
      have : Countable Δ := Set.countable_coe_iff.mpr <|
        (Set.countable_range (fun γ : CongruenceSubgroup.Gamma0 N ↦ _root_.sl2zToPSL2R γ.1)).mono
          (by rintro _ ⟨γ, hγ, rfl⟩; exact ⟨⟨γ, hγ⟩, rfl⟩)
      exact hinj.countable
    obtain ⟨z, hz⟩ := Subgroup.freeLocus_nonempty (moonshineGroup N).detOnePSLImage
    have hxz := hact (.ofQuotient (Quotient.mk'' z))
    rw [Subgroup.compactifiedQuotientConj_ofQuotient] at hxz
    have hq := Subgroup.CompactifiedQuotient.ofQuotient.inj hxz
    rw [Quotient.mk''_eq_mk, Subgroup.quotientConjHomeomorph_mk, ← Quotient.mk''_eq_mk] at hq
    obtain ⟨⟨δ, hδ⟩, hδz⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' hq)
    have hstab : (⟨δ⁻¹, Subgroup.inv_mem _ (gamma0PSL_le_moonshinePSL N hδ)⟩ * g :
        (moonshineGroup N).detOnePSLImage) ∈
        MulAction.stabilizer (moonshineGroup N).detOnePSLImage z := by
      change (δ⁻¹ * g.1) • z = z
      rw [mul_smul, inv_smul_eq_iff]
      exact hδz.symm
    rw [(mem_freeLocus (moonshineGroup N).detOnePSLImage ℍ).mp hz, Subgroup.mem_bot] at hstab
    have heq : g.1 = δ := by
      have h1 := congrArg Subtype.val hstab
      change δ⁻¹ * g.1 = 1 at h1
      exact (inv_mul_eq_one.mp h1).symm
    rw [heq]; exact hδ
  · intro hg
    apply AlgEquiv.ext; intro F
    have h1 : Subgroup.compactifiedQuotientConjComap (moonshinePSL_normalizes_gamma0PSL N g) =
        AlgEquiv.refl :=
      Subgroup.compactifiedQuotientConjComap_of_mem hg _
    change (Subgroup.compactifiedQuotientConjComap (moonshinePSL_normalizes_gamma0PSL N g)).symm F =
      F
    rw [h1]; rfl

private lemma finite_range_moonshineAutHom (N : ℕ) [NeZero N] :
    Finite (moonshineAutHom N).range := by
  have hEq : (moonshineAutHom N).range ≃ TauCeti.Nat.ExactDivisor N :=
    (QuotientGroup.quotientKerEquivRange (moonshineAutHom N)).toEquiv.symm.trans <|
      (QuotientGroup.quotientMulEquivOfEq
        ((ker_moonshineAutHom N).trans (ker_moonshinePSLExactDivisorHom N).symm)).toEquiv.trans
        (QuotientGroup.quotientKerEquivOfSurjective (moonshinePSLExactDivisorHom N)
          (surjective_moonshinePSLExactDivisorHom N)).toEquiv
  exact Finite.of_equiv (TauCeti.Nat.ExactDivisor N) hEq.symm

private lemma card_range_moonshineAutHom (N : ℕ) [NeZero N] :
    Nat.card (moonshineAutHom N).range = 2 ^ N.primeFactors.card := by
  have hEq : (moonshineAutHom N).range ≃ TauCeti.Nat.ExactDivisor N :=
    (QuotientGroup.quotientKerEquivRange (moonshineAutHom N)).toEquiv.symm.trans <|
      (QuotientGroup.quotientMulEquivOfEq
        ((ker_moonshineAutHom N).trans (ker_moonshinePSLExactDivisorHom N).symm)).toEquiv.trans
        (QuotientGroup.quotientKerEquivOfSurjective (moonshinePSLExactDivisorHom N)
          (surjective_moonshinePSLExactDivisorHom N)).toEquiv
  rw [Nat.card_congr hEq, card_exactDivisor]

private lemma moonshineCurve_meromorphic_descent {N : ℕ} (hN : 0 < N) (hsq : Squarefree N)
    (F : MeromorphicFunction (PaperLib.ModularCurve.X0 N))
    (hF : F ∈ IntermediateField.fixedField (moonshineAutHom N).range) :
    ∃ H : MeromorphicFunction (moonshineCurve N),
      Subgroup.compactifiedQuotientComap (gamma0PSL_le_moonshinePSL N) H = F := by
  have : NeZero N := ⟨hN.ne'⟩
  let Δ := (CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R
  let Γ := (moonshineGroup N).detOnePSLImage
  have hinv : ∀ (g : Γ) (z : ℍ),
      F.finitePart (.ofQuotient (Quotient.mk (MulAction.orbitRel Δ ℍ) (g.1 • z))) =
        F.finitePart (.ofQuotient (Quotient.mk (MulAction.orbitRel Δ ℍ) z)) := fun g z ↦ by
    have hval := moonshineAutHom_apply_of_mem_fixedField hF g
      (.ofQuotient (Quotient.mk (MulAction.orbitRel Δ ℍ) z))
    rw [Subgroup.compactifiedQuotientConj_ofQuotient, Subgroup.quotientConjHomeomorph_mk] at hval
    rw [MeromorphicFunction.finitePart_def, MeromorphicFunction.finitePart_def, hval]
  let h_quot : MulAction.orbitRel.Quotient Γ ℍ → ℂ :=
    Quotient.lift (fun z : ℍ ↦ F.finitePart (.ofQuotient (Quotient.mk (MulAction.orbitRel Δ ℍ) z)))
      fun z₁ z₂ hrel ↦ by
        obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp hrel
        exact hinv g z₂
  let h : moonshineCurve N → ℂ := fun x ↦ match x with
    | .ofQuotient q => h_quot q
    | .ofCusp _ => 0
  have hh_eq : ∀ z : ℍ, h (.ofQuotient (Quotient.mk (MulAction.orbitRel Γ ℍ) z)) =
      F.finitePart (.ofQuotient (Quotient.mk (MulAction.orbitRel Δ ℍ) z)) := fun _ ↦ rfl
  have hh_mero : ∀ x : moonshineCurve N, RiemannSurface.MeromorphicAt h x := by
    intro x
    cases x with
    | ofQuotient q =>
      induction q using Quotient.inductionOn with
      | h z =>
        rw [Subgroup.CompactifiedQuotient.meromorphicAt_ofQuotient_mk_iff]
        have hcomp : h ∘ Subgroup.CompactifiedQuotient.ofQuotient ∘
            Quotient.mk (MulAction.orbitRel Γ ℍ) =
            F.finitePart ∘ Subgroup.CompactifiedQuotient.ofQuotient ∘
              Quotient.mk (MulAction.orbitRel Δ ℍ) := funext hh_eq
        rw [hcomp, ← Subgroup.CompactifiedQuotient.meromorphicAt_ofQuotient_mk_iff]
        exact F.meromorphicAt_finitePart _
    | ofCusp C =>
      let DΓ := (moonshineGroup N).cuspDatumInftyDetOnePSLImage (periods_moonshineGroup N)
      have huniq : C = DΓ.cuspOrbit := by
        have hcard1 : Nat.card Γ.CuspOrbit = 1 := card_cuspOrbit_moonshineGroup hN hsq
        have hsub : Subsingleton Γ.CuspOrbit :=
          (Nat.card_eq_one_iff_unique.mp hcard1).1
        exact Subsingleton.elim C DΓ.cuspOrbit
      rw [huniq]
      let f : ℍ → ℂ := fun z ↦ F.finitePart (.ofQuotient (Quotient.mk (MulAction.orbitRel Δ ℍ) z))
      rw [Subgroup.CompactifiedQuotient.meromorphicAt_ofCusp_iff DΓ hh_eq]
      let G0 : Subgroup (GL (Fin 2) ℝ) := (CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)
      have hper0 : G0.periods = AddSubgroup.zmultiples (1 : ℝ) :=
        CongruenceSubgroup.periods_Gamma0 N
      have hG0_det : G0.detOnePSLImage = Δ :=
        Subgroup.detOnePSLImage_map_mapGL (CongruenceSubgroup.Gamma0 N)
      let DΔ0 := G0.cuspDatumInftyDetOnePSLImage hper0
      let DΔ : Δ.CuspDatum :=
        { cusp := DΔ0.cusp
          scaling := DΔ0.scaling
          generator := ⟨DΔ0.generator.1, hG0_det ▸ DΔ0.generator.2⟩
          width := DΔ0.width
          width_pos := DΔ0.width_pos
          zpowers_generator := by
            ext ⟨p, hp⟩
            have hst := DΔ0.zpowers_generator
            have hmem : (⟨p, hG0_det.symm ▸ hp⟩ : G0.detOnePSLImage) ∈
                Subgroup.zpowers DΔ0.generator ↔
                (⟨p, hG0_det.symm ▸ hp⟩ : G0.detOnePSLImage) ∈
                  MulAction.stabilizer G0.detOnePSLImage DΔ0.cusp := by
              rw [hst]
            simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_zpowers_iff, Subtype.ext_iff,
              Subgroup.coe_zpow] at hmem ⊢
            exact hmem
          scaling_mul_generator_mul_inv := DΔ0.scaling_mul_generator_mul_inv }
      have hcusp_ext : TauCeti.Subgroup.CuspDatum.cuspExtension DΓ f =
          TauCeti.Subgroup.CuspDatum.cuspExtension DΔ f := by
        ext q
        rw [TauCeti.Subgroup.CuspDatum.cuspExtension_def,
          TauCeti.Subgroup.CuspDatum.cuspExtension_def]
        simp only [DΓ, DΔ, DΔ0, Subgroup.cuspDatumInftyDetOnePSLImage_scaling,
          Subgroup.cuspDatumInftyDetOnePSLImage_width]
      rw [hcusp_ext, ← Subgroup.CompactifiedQuotient.meromorphicAt_ofCusp_iff DΔ (fun _ ↦ rfl)]
      exact F.meromorphicAt_finitePart _
  have : Nonempty (moonshineCurve N) := ⟨.ofQuotient (Quotient.mk _ UpperHalfPlane.I)⟩
  let H : MeromorphicFunction (moonshineCurve N) := MeromorphicFunction.ofMeromorphic hh_mero
  refine ⟨H, ?_⟩
  have hcomp_eq : Subgroup.compactifiedQuotientComap (gamma0PSL_le_moonshinePSL N) H =
      MeromorphicFunction.ofMeromorphic F.meromorphicAt_finitePart := by
    refine MeromorphicFunction.eq_of_eventually_apply_eq fun x ↦ ?_
    have : Δ.IsFiniteRelIndex Γ := isFiniteRelIndex_gamma0PSL_moonshinePSL N
    have hmap_cont :
        ContinuousAt (Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N)) x :=
      (Subgroup.CompactifiedQuotient.mdifferentiable_compactifiedQuotientMap
        _).continuous.continuousAt
    have hH_sph := TauCeti.RiemannSurface.eventually_sphereMap_eq (hh_mero
      (Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N) x))
    have hF_sph := TauCeti.RiemannSurface.eventually_sphereMap_eq (F.meromorphicAt_finitePart x)
    have hfin_open : ∀ᶠ y in 𝓝[≠] x,
        Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N) y ≠
          Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N) x := by
      let hf := TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap
        (gamma0PSL_le_moonshinePSL N)
      have hfib : (hf ⁻¹' {hf x} \ {x}).Finite := (hf.finite_fiber (hf x)).sdiff
      filter_upwards [nhdsWithin_le_nhds (hfib.isClosed.isOpen_compl.mem_nhds (by simp)),
        self_mem_nhdsWithin] with y hy hne
      intro heq
      have hmem : y ∈ hf ⁻¹' {hf x} := Set.mem_preimage.mpr <| Set.mem_singleton_iff.mpr <| by
        simpa only [hf, TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap] using heq
      exact hy ⟨hmem, hne⟩
    have hquot_ev : ∀ᶠ y in 𝓝[≠] x, ∃ q : MulAction.orbitRel.Quotient Δ ℍ, y = .ofQuotient q := by
      have hcusp_fin : (Set.range (Subgroup.CompactifiedQuotient.ofCusp (Γ := Δ))).Finite := by
        have := (CongruenceSubgroup.Gamma0 N).isCofinite_map_sl2zToPSL2R.finite_cuspOrbit
        exact Set.finite_range _
      have hopen : IsOpen (Set.range (Subgroup.CompactifiedQuotient.ofCusp (Γ := Δ)) \ {x})ᶜ :=
        hcusp_fin.sdiff.isClosed.isOpen_compl
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin]
        with y hy hne
      cases y with
      | ofQuotient q => exact ⟨q, rfl⟩
      | ofCusp C => exact (hy ⟨⟨C, rfl⟩, hne⟩).elim
    have hpull : Filter.Tendsto (Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N))
        (𝓝[≠] x) (𝓝[≠] (Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N) x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hmap_cont.mono_left nhdsWithin_le_nhds) hfin_open
    filter_upwards [hpull.eventually hH_sph, hF_sph, hquot_ev] with y hHy hFy hq
    obtain ⟨q, rfl⟩ := hq
    rw [Subgroup.compactifiedQuotientComap_apply, MeromorphicFunction.coe_ofMeromorphic,
      MeromorphicFunction.coe_ofMeromorphic, hHy, hFy]
    induction q using Quotient.inductionOn with
    | h z =>
      rw [Subgroup.compactifiedQuotientMap_ofQuotient]
      exact congrArg (OnePoint.some : ℂ → OnePoint ℂ) (hh_eq z)
  rwa [MeromorphicFunction.ofMeromorphic_finitePart] at hcomp_eq

private noncomputable def moonshineMeromorphicEquivFixedField {N : ℕ} (hN : 0 < N)
    (hsq : Squarefree N) :
    MeromorphicFunction (moonshineCurve N) ≃ₐ[ℂ]
      ↥(IntermediateField.fixedField (moonshineAutHom N).range) := by
  have hmem : ∀ H : MeromorphicFunction (moonshineCurve N),
      Subgroup.compactifiedQuotientComap (gamma0PSL_le_moonshinePSL N) H ∈
        IntermediateField.fixedField (moonshineAutHom N).range := fun H ↦ by
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨g, rfl⟩
    apply (moonshineAutHom N g).symm.injective
    rw [(moonshineAutHom N g).symm_apply_apply]
    apply MeromorphicFunction.ext; intro x
    rw [moonshineAutHom_symm_apply, Subgroup.compactifiedQuotientComap_apply,
      Subgroup.compactifiedQuotientComap_apply]
    have hΓ : ConjAct.toConjAct g.1 • (moonshineGroup N).detOnePSLImage =
        (moonshineGroup N).detOnePSLImage :=
      Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer g.2)
    have hcomp := Subgroup.compactifiedQuotientConjComap_compactifiedQuotientComap
      (moonshinePSL_normalizes_gamma0PSL N g) hΓ (gamma0PSL_le_moonshinePSL N)
      (gamma0PSL_le_moonshinePSL N) H
    rw [Subgroup.compactifiedQuotientConjComap_of_mem g.2 hΓ, AlgEquiv.coe_refl, id] at hcomp
    have hx := congrArg (fun G : MeromorphicFunction (PaperLib.ModularCurve.X0 N) ↦ G x) hcomp
    simpa only [Subgroup.compactifiedQuotientConjComap_apply,
      Subgroup.compactifiedQuotientComap_apply] using hx.symm
  let f : MeromorphicFunction (moonshineCurve N) →ₐ[ℂ]
      ↥(IntermediateField.fixedField (moonshineAutHom N).range) :=
    { toFun := fun H ↦ ⟨Subgroup.compactifiedQuotientComap (gamma0PSL_le_moonshinePSL N) H, hmem H⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b)
      commutes' := fun c ↦ Subtype.ext (AlgHom.commutes _ c) }
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro H₁ H₂ hEq
    exact Subgroup.compactifiedQuotientComap_injective (gamma0PSL_le_moonshinePSL N)
      (congrArg Subtype.val hEq)
  · rintro ⟨F, hF⟩
    obtain ⟨H, hH⟩ := moonshineCurve_meromorphic_descent hN hsq F hF
    exact ⟨H, Subtype.ext hH⟩

/-- For squarefree $N > 0$, $\mathcal{M}(X_0(N)^+)$ is an algebraic function field over
$\mathbb{C}$. -/
theorem isFunctionField_moonshineCurve {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    TauCeti.IsFunctionField ℂ (MeromorphicFunction (moonshineCurve N)) := by
  have : NeZero N := ⟨hN.ne'⟩
  have := finite_range_moonshineAutHom N
  let E := IntermediateField.fixedField (moonshineAutHom N).range
  have hFE : TauCeti.IsFunctionField ℂ ↥E :=
    (PaperLib.ModularCurve.isFunctionField_X0 N).fixedField (moonshineAutHom N).range
  let e : ↥E ≃ₐ[ℂ] MeromorphicFunction (moonshineCurve N) :=
    (moonshineMeromorphicEquivFixedField hN hsq).symm
  let : Algebra ↥E (MeromorphicFunction (moonshineCurve N)) := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower ℂ ↥E (MeromorphicFunction (moonshineCurve N)) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  have : FiniteDimensional ↥E (MeromorphicFunction (moonshineCurve N)) :=
    Module.Finite.equiv
      ({ toFun := e
         map_add' := map_add e
         map_smul' := fun a b ↦ by
           change e (a * b) = e a * e b
           exact map_mul e a b
         invFun := e.symm
         left_inv := e.symm_apply_apply
         right_inv := e.apply_symm_apply } : ↥E ≃ₗ[↥E] MeromorphicFunction (moonshineCurve N))
  exact hFE.finite_extension

/-- For squarefree $N > 0$, $\mathbb{C}$ is integrally closed in $\mathcal{M}(X_0(N)^+)$. -/
theorem isIntegrallyClosedIn_moonshineCurve {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    IsIntegrallyClosedIn ℂ (MeromorphicFunction (moonshineCurve N)) := by
  have : NeZero N := ⟨hN.ne'⟩
  let E := IntermediateField.fixedField (moonshineAutHom N).range
  have hexE : IsIntegrallyClosedIn ℂ ↥E :=
    E.val.isIntegrallyClosedIn E.val.injective (PaperLib.ModularCurve.isIntegrallyClosedIn_X0 N)
  exact (moonshineMeromorphicEquivFixedField hN hsq).toAlgHom.isIntegrallyClosedIn
    (moonshineMeromorphicEquivFixedField hN hsq).injective hexE

private lemma smul_placeEquivX0_eq (N : ℕ) [NeZero N] (g : (moonshineGroup N).detOnePSLImage)
    (x : PaperLib.ModularCurve.X0 N) :
    let E := IntermediateField.fixedField (moonshineAutHom N).range
    let σ : MeromorphicFunction (PaperLib.ModularCurve.X0 N) ≃ₐ[↥E]
        MeromorphicFunction (PaperLib.ModularCurve.X0 N) :=
      { toRingEquiv := (moonshineAutHom N g).toRingEquiv
        commutes' := fun ⟨F, hF⟩ ↦
          (IntermediateField.mem_fixedField_iff _ F).mp hF (moonshineAutHom N g) ⟨g, rfl⟩ }
    σ • (PaperLib.ModularCurve.placeEquivX0 N x) =
      PaperLib.ModularCurve.placeEquivX0 N
        (Subgroup.compactifiedQuotientConj (moonshinePSL_normalizes_gamma0PSL N g) x) := by
  intro E σ
  apply TauCeti.Place.integers_injective
  ext F
  rw [TauCeti.Place.mem_integers_smul_iff, PaperLib.ModularCurve.placeEquivX0_apply,
    PaperLib.ModularCurve.placeEquivX0_apply, PaperLib.ModularCurve.integers_placeOfPointX0,
    PaperLib.ModularCurve.integers_placeOfPointX0]
  have hsymm : σ.symm F = (moonshineAutHom N g).symm F := rfl
  rw [hsymm, moonshineAutHom_symm_apply]

private lemma ramificationIdx_placeEquivX0_moonshine_eq_localMultiplicity {N : ℕ} [NeZero N]
    (hN : 0 < N) (hsq : Squarefree N) (x : PaperLib.ModularCurve.X0 N) :
    TauCeti.Place.ramificationIdx ↥(IntermediateField.fixedField (moonshineAutHom N).range)
        (PaperLib.ModularCurve.placeEquivX0 N x) =
      localMultiplicity (Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N)) x := by
  have := finite_range_moonshineAutHom N
  have := isFiniteRelIndex_gamma0PSL_moonshinePSL N
  let G := (moonshineAutHom N).range
  let E := IntermediateField.fixedField G
  let P := PaperLib.ModularCurve.placeEquivX0 N x
  have hcardG : Nat.card G = 2 ^ N.primeFactors.card := card_range_moonshineAutHom N
  have hfinrank : Module.finrank ↥E (MeromorphicFunction (PaperLib.ModularCurve.X0 N)) =
      2 ^ N.primeFactors.card := by
    rw [← IsGaloisGroup.card_eq_finrank G E _, hcardG]
  have hrel : TauCeti.Place.relativeDegree ℂ ↥E P = 1 := by
    have hdeg1 : P.degree = 1 :=
      P.degree_eq_one_of_isAlgClosed_of_isFunctionField (PaperLib.ModularCurve.isFunctionField_X0 N)
    have hmul := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree ℂ ↥E P
    rw [hdeg1] at hmul
    exact Nat.eq_one_of_mul_eq_one_left hmul.symm
  have hfund := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (F := ↥E) P
  rw [hrel, mul_one, hfinrank] at hfund
  let Fset := { Q : TauCeti.Place ℂ (MeromorphicFunction (PaperLib.ModularCurve.X0 N)) |
    Q.restrict ℂ ↥E = P.restrict ℂ ↥E }
  have hFset_eq : Fset = PaperLib.ModularCurve.placeEquivX0 N ''
      { y : PaperLib.ModularCurve.X0 N |
        Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N) y =
          Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N) x } := by
    ext Q
    obtain ⟨y, rfl⟩ := (PaperLib.ModularCurve.placeEquivX0 N).surjective Q
    rw [Set.mem_image]
    simp only [Set.mem_ofPred_eq, Equiv.apply_eq_iff_eq, exists_eq_right, Fset]
    constructor
    · intro hrest
      obtain ⟨σ, hσ⟩ := TauCeti.Place.exists_smul_eq_of_restrict_eq hrest.symm
      have hσ_mem : σ.restrictScalars ℂ ∈ G := by
        have hgal := (IsGaloisGroup.mulEquivCongr G
          Gal(MeromorphicFunction (PaperLib.ModularCurve.X0 N) / ↥E) ↥E
          (MeromorphicFunction (PaperLib.ModularCurve.X0 N))).surjective σ
        obtain ⟨⟨τ, hτ⟩, hτeq⟩ := hgal
        have : σ.restrictScalars ℂ = τ := by
          apply AlgEquiv.ext; intro f
          have hsmul := IsGaloisGroup.mulEquivCongr_apply_smul G
            Gal(MeromorphicFunction (PaperLib.ModularCurve.X0 N) / ↥E) ↥E
            (MeromorphicFunction (PaperLib.ModularCurve.X0 N)) ⟨τ, hτ⟩ f
          rw [hτeq] at hsmul
          exact hsmul
        rwa [this]
      obtain ⟨g, hg⟩ := hσ_mem
      have hact := smul_placeEquivX0_eq N g x
      have hσ_eq : σ • P =
          PaperLib.ModularCurve.placeEquivX0 N
            (Subgroup.compactifiedQuotientConj (moonshinePSL_normalizes_gamma0PSL N g) x) := by
        convert hact using 2
        apply AlgEquiv.ext; intro f
        exact congrArg (fun e : MeromorphicFunction (PaperLib.ModularCurve.X0 N) ≃ₐ[ℂ] _ ↦ e f)
          hg.symm
      rw [hσ_eq] at hσ
      have hy : y = Subgroup.compactifiedQuotientConj (moonshinePSL_normalizes_gamma0PSL N g) x :=
        (PaperLib.ModularCurve.placeEquivX0 N).injective hσ.symm
      rw [hy]
      have hΓ : ConjAct.toConjAct g.1 • (moonshineGroup N).detOnePSLImage =
          (moonshineGroup N).detOnePSLImage :=
        Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer g.2)
      rw [Subgroup.compactifiedQuotientMap_compactifiedQuotientConj
        (moonshinePSL_normalizes_gamma0PSL N g) hΓ (gamma0PSL_le_moonshinePSL N)
        (gamma0PSL_le_moonshinePSL N),
        Subgroup.compactifiedQuotientConj_of_mem g.2 hΓ, id]
    · intro hmap
      apply TauCeti.Place.integers_injective
      ext ⟨f, hf⟩
      obtain ⟨H, hH⟩ := moonshineCurve_meromorphic_descent hN hsq f hf
      dsimp only [P]
      rw [TauCeti.Place.mem_integers_restrict_iff, TauCeti.Place.mem_integers_restrict_iff,
        PaperLib.ModularCurve.placeEquivX0_apply, PaperLib.ModularCurve.placeEquivX0_apply,
        PaperLib.ModularCurve.integers_placeOfPointX0,
        PaperLib.ModularCurve.integers_placeOfPointX0]
      change f y ≠ (OnePoint.infty : OnePoint ℂ) ↔ f x ≠ (OnePoint.infty : OnePoint ℂ)
      rw [← hH, Subgroup.compactifiedQuotientComap_apply, Subgroup.compactifiedQuotientComap_apply,
        hmap]
  have hncard_eq : Fset.ncard =
      Nat.card { y : PaperLib.ModularCurve.X0 N //
        Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N) y =
          Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N) x } := by
    rw [hFset_eq, Set.ncard_image_of_injective _ (PaperLib.ModularCurve.placeEquivX0 N).injective]
    exact (Nat.card_coe_set_eq _).symm
  rw [hncard_eq] at hfund
  cases x with
  | ofQuotient q =>
    induction q using Quotient.inductionOn' with
    | h z =>
      have hloc : localMultiplicity (Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N))
          (.ofQuotient (Quotient.mk'' z)) =
          Nat.card ((MulAction.stabilizer (moonshineGroup N).detOnePSLImage z).map
            (moonshinePSLExactDivisorHom N)) := by
        rw [Quotient.mk''_eq_mk,
          localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex]
        have h1 := Subgroup.card_stabilizer_mul_ellipticRamificationIndex
          (gamma0PSL_le_moonshinePSL N) z
        have h2 := card_stabilizer_moonshinePSL_eq (N := N) z
        have hpos : 0 < Nat.card (MulAction.stabilizer
            ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) := by
          have : Finite (MulAction.stabilizer
              ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) z) :=
            (ProperlyDiscontinuousSMul.finite_stabilizer z).to_subtype
          exact Nat.card_pos
        exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2)
      have hfib_eq : { y : PaperLib.ModularCurve.X0 N //
            Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N) y =
              Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N)
                (.ofQuotient (Quotient.mk'' z)) } ≃
          { q' : MulAction.orbitRel.Quotient
              ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
              gamma0ToMoonshineOrbit N q' = Quotient.mk'' z } :=
        { toFun := fun ⟨y, hy⟩ ↦ match y, hy with
            | .ofQuotient q', hy' => ⟨q', by
                rw [Subgroup.compactifiedQuotientMap_ofQuotient,
                  Subgroup.compactifiedQuotientMap_ofQuotient] at hy'
                exact Subgroup.CompactifiedQuotient.ofQuotient.inj hy'⟩
            | .ofCusp _, hy' => by
                rw [Subgroup.compactifiedQuotientMap_ofCusp,
                  Subgroup.compactifiedQuotientMap_ofQuotient] at hy'
                cases hy'
          invFun := fun ⟨q', hq'⟩ ↦ ⟨.ofQuotient q', by
            rw [Subgroup.compactifiedQuotientMap_ofQuotient,
              Subgroup.compactifiedQuotientMap_ofQuotient]
            exact congrArg Subgroup.CompactifiedQuotient.ofQuotient hq'⟩
          left_inv := fun ⟨y, hy⟩ ↦ by
            cases y with
            | ofQuotient q' => rfl
            | ofCusp _ =>
              rw [Subgroup.compactifiedQuotientMap_ofCusp,
                Subgroup.compactifiedQuotientMap_ofQuotient] at hy
              cases hy
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr hfib_eq] at hfund
      have hcf := card_fiber_gamma0ToMoonshineOrbit (N := N) z
      have hpos : 0 < Nat.card { q' : MulAction.orbitRel.Quotient
            ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
              gamma0ToMoonshineOrbit N q' = Quotient.mk'' z } :=
        Nat.pos_of_mul_pos_right (by rw [hcf]; positivity)
      rw [hloc]
      exact Nat.eq_of_mul_eq_mul_left hpos (hfund.trans hcf.symm)
  | ofCusp C =>
    have hfib_cusp : { y : PaperLib.ModularCurve.X0 N //
          Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N) y =
            Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N) (.ofCusp C) } ≃
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).CuspOrbit :=
      { toFun := fun ⟨y, hy⟩ ↦ match y, hy with
          | .ofCusp C', _ => C'
          | .ofQuotient _, hy' => by
              rw [Subgroup.compactifiedQuotientMap_ofQuotient,
                Subgroup.compactifiedQuotientMap_ofCusp] at hy'
              cases hy'
        invFun := fun C' ↦ ⟨.ofCusp C', by
          rw [Subgroup.compactifiedQuotientMap_ofCusp, Subgroup.compactifiedQuotientMap_ofCusp]
          have hsub : Subsingleton (moonshineGroup N).detOnePSLImage.CuspOrbit :=
            (Nat.card_eq_one_iff_unique.mp (card_cuspOrbit_moonshineGroup hN hsq)).1
          exact congrArg Subgroup.CompactifiedQuotient.ofCusp (Subsingleton.elim _ _)⟩
        left_inv := fun ⟨y, hy⟩ ↦ by
          cases y with
          | ofCusp C' => rfl
          | ofQuotient _ =>
            rw [Subgroup.compactifiedQuotientMap_ofQuotient,
              Subgroup.compactifiedQuotientMap_ofCusp] at hy
            cases hy
        right_inv := fun _ ↦ rfl }
    have hcard_div : N.divisors.card = 2 ^ N.primeFactors.card := by
      rw [← card_exactDivisor N, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        { toFun := fun ⟨d, hd⟩ ↦
            ⟨d, exactDivisor_of_dvd_of_squarefree hsq (Nat.mem_divisors.mp hd).1⟩
          invFun := fun e ↦ ⟨e.1, Nat.mem_divisors.mpr ⟨e.2.dvd, hN.ne'⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hcusp_card : Nat.card ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).CuspOrbit =
        2 ^ N.primeFactors.card := by
      rw [TauCeti.card_cuspOrbit_Gamma0]
      have hdiv : ∀ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) = 1 := fun d hd ↦ by
        have hcop : Nat.Coprime d (N / d) :=
          (exactDivisor_of_dvd_of_squarefree hsq (Nat.mem_divisors.mp hd).1).coprime
        rw [hcop.gcd_eq_one, Nat.totient_one]
      rw [Finset.sum_congr rfl hdiv, Finset.sum_const, smul_eq_mul, mul_one, hcard_div]
    rw [Nat.card_congr hfib_cusp, hcusp_card] at hfund
    have hram1 : TauCeti.Place.ramificationIdx ↥E P = 1 :=
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ N.primeFactors.card)
        (hfund.trans (mul_one _).symm)
    have hloc1 : localMultiplicity (Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N))
        (.ofCusp C) = 1 := by
      have : CompactSpace
          (((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).CompactifiedQuotient) :=
        (CongruenceSubgroup.Gamma0 N).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
      let f := TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap
        (gamma0PSL_le_moonshinePSL N)
      let S := (f.finite_fiber (f (.ofCusp C))).toFinset
      have hdeg : ∑ x ∈ S, localMultiplicity f x = degree f :=
        (TauCeti.RiemannSurface.degree_eq_fiber_sum f (f (.ofCusp C))).symm
      rw [TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap,
        Subgroup.degree_compactifiedQuotientMap, index_gamma0PSL_in_moonshinePSL] at hdeg
      have hScard : S.card = 2 ^ N.primeFactors.card := by
        have hEqS : (S : Type) ≃ { y : PaperLib.ModularCurve.X0 N //
            Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N) y =
              Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N) (.ofCusp C) } :=
          Equiv.subtypeEquivRight fun y ↦ by
            simp [S, f, TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap]
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card,
          Nat.card_congr hEqS, Nat.card_congr hfib_cusp, hcusp_card]
      have hge1 : ∀ y ∈ S, 1 ≤ localMultiplicity
          (Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N)) y := fun y _ ↦
        Nat.succ_le_of_lt <| by
          simpa only [f, TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap] using
            TauCeti.RiemannSurface.localMultiplicity_pos f y
      have hCmem : (.ofCusp C : PaperLib.ModularCurve.X0 N) ∈ S := by simp [S]
      have hsum_ge : S.card ≤ ∑ y ∈ S, localMultiplicity
          (Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N)) y := by
        calc S.card = ∑ _ ∈ S, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum hge1
      have hsum_eq : ∑ y ∈ S, localMultiplicity
          (Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N)) y = S.card := by
        rw [hScard]; exact hdeg
      by_contra hne
      have hgt : 2 ≤ localMultiplicity
          (Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N)) (.ofCusp C) := by
        have := hge1 _ hCmem; omega
      have hstrict : S.card < ∑ y ∈ S, localMultiplicity
          (Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N)) y := by
        calc S.card = ∑ _ ∈ S, 1 := by simp
          _ < _ := Finset.sum_lt_sum hge1 ⟨.ofCusp C, hCmem, hgt⟩
      omega
    rw [hram1, hloc1]

/-- Exact algebraic Riemann–Hurwitz formula for the Galois covering $X_0(N) \to X_0(N)^+$ at
squarefree level $N > 0$:
$$2 g(X_0(N)) - 2 = 2^{\omega(N)} (2 g(X_0(N)^+) - 2) + R(X_0(N) \to X_0(N)^+).$$ -/
theorem riemannHurwitz_X0_moonshineCurve {N : ℕ} (hN : 0 < N) (hsq : Squarefree N) :
    2 * (TauCeti.genus ℂ (MeromorphicFunction
        (((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).CompactifiedQuotient)) : ℤ) - 2 =
      (2 ^ N.primeFactors.card : ℤ) *
        (2 * (TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve N)) : ℤ) - 2) +
      (TauCeti.RiemannSurface.ramificationDegree
        (Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N)) : ℤ) := by
  have : NeZero N := ⟨hN.ne'⟩
  have := finite_range_moonshineAutHom N
  have := isFiniteRelIndex_gamma0PSL_moonshinePSL N
  have : CompactSpace
      (((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).CompactifiedQuotient) :=
    (CongruenceSubgroup.Gamma0 N).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let G := (moonshineAutHom N).range
  let E := IntermediateField.fixedField G
  have hFE : TauCeti.IsFunctionField ℂ ↥E :=
    (PaperLib.ModularCurve.isFunctionField_X0 N).fixedField G
  have hexE : IsIntegrallyClosedIn ℂ ↥E :=
    E.val.isIntegrallyClosedIn E.val.injective (PaperLib.ModularCurve.isIntegrallyClosedIn_X0 N)
  have hhur := (TauCeti.two_mul_genus_sub_two_eq_iff_forall_isTame hFE
    (PaperLib.ModularCurve.isFunctionField_X0 N) hexE
    (PaperLib.ModularCurve.isIntegrallyClosedIn_X0 N)).mpr
      (fun P ↦ TauCeti.Place.isTame_of_charZero ℂ ↥E P)
  rw [TauCeti.geometricDegree_eq_finrank] at hhur
  have hfinrank : Module.finrank ↥E (MeromorphicFunction (PaperLib.ModularCurve.X0 N)) =
      2 ^ N.primeFactors.card := by
    rw [← IsGaloisGroup.card_eq_finrank G E _, card_range_moonshineAutHom N]
  have hgenus_eq : TauCeti.genus ℂ ↥E =
      TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve N)) := by
    exact TauCeti.genus_eq_of_ringEquiv (RingEquiv.refl ℂ)
      (moonshineMeromorphicEquivFixedField hN hsq).toRingEquiv fun c ↦ by
        change (moonshineMeromorphicEquivFixedField hN hsq) (algebraMap ℂ _ c) = algebraMap ℂ _ c
        exact (moonshineMeromorphicEquivFixedField hN hsq).commutes c
  have hdeg_tame : TauCeti.Divisor.degree
      (TauCeti.Divisor.tameDifferent ℂ (MeromorphicFunction (PaperLib.ModularCurve.X0 N)) hFE) =
      (TauCeti.RiemannSurface.ramificationDegree
        (Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N)) : ℤ) := by
    have hdeg_sum : TauCeti.Divisor.degree (TauCeti.Divisor.tameDifferent ℂ
        (MeromorphicFunction (PaperLib.ModularCurve.X0 N)) hFE) =
        ∑ᶠ P : TauCeti.Place ℂ (MeromorphicFunction (PaperLib.ModularCurve.X0 N)),
          ((TauCeti.Place.ramificationIdx ↥E P : ℤ) - 1) := by
      rw [TauCeti.Divisor.degree_eq_sum_support]
      have hsupp : Function.support
          (fun P : TauCeti.Place ℂ (MeromorphicFunction (PaperLib.ModularCurve.X0 N)) ↦
            ((TauCeti.Place.ramificationIdx ↥E P : ℤ) - 1)) ⊆
          (TauCeti.Divisor.tameDifferent ℂ
            (MeromorphicFunction (PaperLib.ModularCurve.X0 N)) hFE).support := by
        intro P hP
        rw [Finset.mem_coe, Finsupp.mem_support_iff]
        change (TauCeti.Divisor.tameDifferent ℂ _ hFE).coeff P ≠ 0
        rw [TauCeti.Divisor.coeff_tameDifferent]
        exact hP
      rw [finsum_eq_sum_of_support_subset _ hsupp]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField
        (PaperLib.ModularCurve.isFunctionField_X0 N), Nat.cast_one, mul_one]
      change (TauCeti.Divisor.tameDifferent ℂ _ hFE).coeff P = _
      exact TauCeti.Divisor.coeff_tameDifferent ℂ _ hFE P
    rw [hdeg_sum, ← finsum_comp_equiv (PaperLib.ModularCurve.placeEquivX0 N)]
    let hf := TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap
      (gamma0PSL_le_moonshinePSL N)
    have hcast := TauCeti.RiemannSurface.cast_ramificationDegree (R := ℤ) hf
    simp only [hf, TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap] at hcast
    rw [hcast]
    exact finsum_congr fun x ↦ by
      rw [ramificationIdx_placeEquivX0_moonshine_eq_localMultiplicity hN hsq x]
  rw [hfinrank, hgenus_eq, hdeg_tame] at hhur
  exact hhur

/-- **Non-circular Gauss–Bonnet hyperbolic area identity for $X_0(N)^+$**:
for every squarefree level $N > 0$, the genuine algebraic genus
`TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve N))`, the unique cusp, and the actual
elliptic orbits of `(moonshineGroup N).detOnePSLImage` satisfy
$$2\pi \left(2 g(X_0(N)^+) - 1 + \sum_{q \in \mathcal{E}(\Gamma_0(N)^+)}
    \left(1 - \frac{1}{m_q}\right)\right)
  = \frac{\pi}{3} \cdot \frac{[\mathcal{S}\mathcal{L} : \Gamma_0(N)^+ \cap \mathcal{S}\mathcal{L}]}
    {[\Gamma_0(N)^+ : \Gamma_0(N)^+ \cap \mathcal{S}\mathcal{L}]}.$$ -/
theorem oneCuspGaussBonnetVolume_genus_moonshineCurve_eq_covolume {N : ℕ} (hN : 0 < N)
    (hsq : Squarefree N) :
    2 * Real.pi *
      (2 * (TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve N)) : ℝ) - 1 +
        ∑ᶠ q ∈ (moonshineGroup N).detOnePSLImage.ellipticOrbits,
          (1 - (TauCeti.cardStabilizerOnOrbit q : ℝ)⁻¹)) =
      (Real.pi / 3) * (((moonshineGroup N ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) /
        (((moonshineGroup N ⊓ 𝒮ℒ).subgroupOf (moonshineGroup N)).index : ℝ) := by
  have : NeZero N := ⟨hN.ne'⟩
  have := isFiniteRelIndex_gamma0PSL_moonshinePSL N
  have hrh := riemannHurwitz_X0_moonshineCurve hN hsq
  have hrhR : (2 * (TauCeti.genus ℂ (MeromorphicFunction (PaperLib.ModularCurve.X0 N)) : ℝ) - 2) =
      (2 ^ N.primeFactors.card : ℝ) *
        (2 * (TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve N)) : ℝ) - 2) +
      (TauCeti.RiemannSurface.ramificationDegree
        (Subgroup.compactifiedQuotientMap (gamma0PSL_le_moonshinePSL N)) : ℝ) := by
    exact_mod_cast hrh
  have hram := TauCeti.Fuchsian.ramificationDegree_eq_index_mul_cusps_add_elliptic_sub
    (gamma0PSL_le_moonshinePSL N) (isCofinite_moonshinePSL hN)
  rw [index_gamma0PSL_in_moonshinePSL N, card_cuspOrbit_moonshineGroup hN hsq,
    TauCeti.card_cuspOrbit_Gamma0] at hram
  have hX0 := PaperLib.ModularCurve.twelve_mul_genus_meromorphicFunction_X0_sub_one N
  have hX0R : 12 * ((TauCeti.genus ℂ (MeromorphicFunction (PaperLib.ModularCurve.X0 N)) : ℝ) - 1) =
      ((CongruenceSubgroup.Gamma0 N).index : ℝ) -
        3 * (Nat.card { x : ZMod N // x ^ 2 + 1 = 0 } : ℝ) -
        4 * (Nat.card { x : ZMod N // x ^ 2 - x + 1 = 0 } : ℝ) -
        6 * ∑ g ∈ N.divisors, (Nat.totient (Nat.gcd g (N / g)) : ℝ) := by
    exact_mod_cast hX0
  have hell_gamma0 :
      ∑ᶠ q ∈ ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).ellipticOrbits,
          (1 - (TauCeti.cardStabilizerOnOrbit q : ℝ)⁻¹) =
        (Nat.card { x : ZMod N // x ^ 2 + 1 = 0 } : ℝ) / 2 +
          2 * (Nat.card { x : ZMod N // x ^ 2 - x + 1 = 0 } : ℝ) / 3 := by
    have hfin := (CongruenceSubgroup.Gamma0 N).isCofinite_map_sl2zToPSL2R.finite_ellipticOrbits
    let Δ := (CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R
    let S₂ : Set (MulAction.orbitRel.Quotient Δ ℍ) := { q | TauCeti.cardStabilizerOnOrbit q = 2 }
    let S₃ : Set (MulAction.orbitRel.Quotient Δ ℍ) := { q | TauCeti.cardStabilizerOnOrbit q = 3 }
    have hunion : Δ.ellipticOrbits = S₂ ∪ S₃ := by
      ext q
      induction q using Quotient.inductionOn' with
      | h z =>
        rw [Quotient.mk''_eq_mk, Subgroup.quotientMk_mem_ellipticOrbits_iff, Set.mem_union,
          Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_freeLocus, ← Subgroup.card_eq_one,
          ← Quotient.mk''_eq_mk, TauCeti.cardStabilizerOnOrbit_mk]
        constructor
        · intro hz
          rcases (CongruenceSubgroup.Gamma0 N).exists_smul_eq_of_card_stabilizer_ne_one hz with
            ⟨_, -, h2⟩ | ⟨_, -, h3⟩
          · exact Or.inl h2
          · exact Or.inr h3
        · rintro (h2 | h3) <;> omega
    have hfin₂ : S₂.Finite := hfin.subset (hunion ▸ Set.subset_union_left)
    have hfin₃ : S₃.Finite := hfin.subset (hunion ▸ Set.subset_union_right)
    have hdisj : Disjoint S₂ S₃ := Set.disjoint_left.mpr fun q h2 h3 ↦ by
      change TauCeti.cardStabilizerOnOrbit q = 2 at h2
      change TauCeti.cardStabilizerOnOrbit q = 3 at h3; omega
    have hsum_set {S : Set (MulAction.orbitRel.Quotient Δ ℍ)} (hSfin : S.Finite) (e : ℕ)
        (he : ∀ q ∈ S, TauCeti.cardStabilizerOnOrbit q = e) :
        ∑ᶠ q ∈ S, (1 - (TauCeti.cardStabilizerOnOrbit q : ℝ)⁻¹) =
          (Nat.card S : ℝ) * (1 - (e : ℝ)⁻¹) := by
      have hcongr : ∑ᶠ q ∈ S, (1 - (TauCeti.cardStabilizerOnOrbit q : ℝ)⁻¹) =
          ∑ᶠ q ∈ S, (1 - (e : ℝ)⁻¹) :=
        finsum_mem_congr rfl fun q hq ↦ by rw [he q hq]
      rw [hcongr, finsum_mem_eq_finite_toFinset_sum _ hSfin, Finset.sum_const, nsmul_eq_mul,
        ← Set.ncard_eq_toFinset_card S hSfin, Nat.card_coe_set_eq]
    rw [hunion, finsum_mem_union hdisj hfin₂ hfin₃, hsum_set hfin₂ 2 fun _ h ↦ h,
      hsum_set hfin₃ 3 fun _ h ↦ h]
    have hcard₂ : Nat.card S₂ = Nat.card { x : ZMod N // x ^ 2 + 1 = 0 } :=
      Nat.card_congr (TauCeti.gamma0OrderTwoEllipticEquiv N).symm
    have hcard₃ : Nat.card S₃ = Nat.card { x : ZMod N // x ^ 2 - x + 1 = 0 } :=
      Nat.card_congr (TauCeti.gamma0OrderThreeEllipticEquiv N).symm
    rw [hcard₂, hcard₃]
    ring
  rw [hell_gamma0] at hram
  have hGamma0_idx : ((CongruenceSubgroup.Gamma0 N).index : ℝ) =
      ∏ p ∈ N.primeFactors, ((p : ℝ) + 1) := by
    have h1 := CongruenceSubgroup.Gamma0_index_mul_prod_primeFactors (N := N)
    rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
    have h2 : (CongruenceSubgroup.Gamma0 N).index = ∏ p ∈ N.primeFactors, (p + 1) :=
      Nat.eq_of_mul_eq_mul_left hN (by rw [mul_comm, h1])
    rw [h2]; push_cast; rfl
  have hprod_div : (∏ p ∈ N.primeFactors, (((p : ℝ) + 1) / 2)) =
      ((CongruenceSubgroup.Gamma0 N).index : ℝ) / (2 ^ N.primeFactors.card : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, hGamma0_idx]
  rw [moonshineGroup_covolume_eq hN hsq, hprod_div]
  have hpow_ne : (2 ^ N.primeFactors.card : ℝ) ≠ 0 := by positivity
  have hkey : (2 ^ N.primeFactors.card : ℝ) *
      (2 * (TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve N)) : ℝ) - 1 +
        ∑ᶠ q ∈ (moonshineGroup N).detOnePSLImage.ellipticOrbits,
          (1 - (TauCeti.cardStabilizerOnOrbit q : ℝ)⁻¹)) =
      ((CongruenceSubgroup.Gamma0 N).index : ℝ) / 6 := by
    push_cast at hram ⊢
    linarith
  have hkey' : (2 * (TauCeti.genus ℂ (MeromorphicFunction (moonshineCurve N)) : ℝ) - 1 +
        ∑ᶠ q ∈ (moonshineGroup N).detOnePSLImage.ellipticOrbits,
          (1 - (TauCeti.cardStabilizerOnOrbit q : ℝ)⁻¹)) =
      ((CongruenceSubgroup.Gamma0 N).index : ℝ) / 6 / (2 ^ N.primeFactors.card : ℝ) := by
    rw [eq_div_iff hpow_ne, mul_comm]; exact hkey
  rw [hkey']
  ring

end ModularForm
