module

public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered

import PaperLib.Analysis.Normed.BanachLattice.AutomaticContinuity
import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.ExtremePoints
import PaperLib.Topology.ContinuousMap.Multiplier
import PaperLib.Topology.ContinuousMap.StoneWeierstrass.Unitization
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Linear Lattice Isomorphisms on $C_0(X, \mathbb{R})$ and $C(X, \mathbb{R})$

This module develops separability infrastructure and the representation theorem for linear lattice
isomorphisms on spaces of real-valued continuous functions vanishing at infinity and on compact
Hausdorff spaces:

1. **Separability instances**: `OnePoint.instSecondCountableTopology` for second-countable locally
   compact Hausdorff spaces; `ZeroAtInftyContinuousMap.instSecondCountableTopology` and
   `ZeroAtInftyContinuousMap.instSeparableSpace` via the isometric one-point embedding
   $C_0(X, E) \hookrightarrow C(X^+, E)$ (reusing `BoundedContinuousFunction.instPosSMulMono` from
   `PaperLib.Analysis.Normed.BanachLattice.LpOrder`, and
   `ZeroAtInftyContinuousMap.instHasSolidNorm` and `ZeroAtInftyContinuousMap.instPosSMulMono` from
   `PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples`).
2. **Lattice functionals and isomorphisms on $C_0(X, \mathbb{R})$**: Automatic continuity
   (`ZeroAtInftyContinuousMap.continuous_of_map_sup`, `toContinuousLinearEquiv`), classification of
   nonzero lattice functionals as $c \, \mathrm{ev}_x$ ($c > 0$,
   `existsUnique_pos_mul_eval_of_map_sup`), and the representation theorem $(T f)(y) =
   a(y) f(\varphi(y))$ for $T \colon C_0(X, \mathbb{R}) \simeq C_0(Y, \mathbb{R})$ between
   locally compact Hausdorff spaces (`latticeHomeomorph`, `latticeWeight`,
   `existsUnique_latticeEquiv`).
3. **Compact specialization on $C(X, \mathbb{R})$**: `ContinuousMap.latticeHomeomorph`,
   `ContinuousMap.latticeWeight` ($a = T(1)$), and `ContinuousMap.existsUnique_latticeEquiv` via
   `ContinuousMap.liftZeroAtInftyLinearIsometryEquiv`.

## Main declarations

- `OnePoint.instSecondCountableTopology`,
  `ZeroAtInftyContinuousMap.instSecondCountableTopology`,
  `ZeroAtInftyContinuousMap.instSeparableSpace`
- `LinearEquiv.map_sup_symm`, `ZeroAtInftyContinuousMap.continuous_of_map_sup`,
  `ZeroAtInftyContinuousMap.toContinuousLinearEquiv`,
  `ZeroAtInftyContinuousMap.existsUnique_pos_mul_eval_of_map_sup`,
  `ZeroAtInftyContinuousMap.weightedLatticeEquiv`, `ZeroAtInftyContinuousMap.latticeHomeomorph`,
  `ZeroAtInftyContinuousMap.latticeWeight`, `ZeroAtInftyContinuousMap.apply_eq_latticeWeight_mul`,
  `ZeroAtInftyContinuousMap.exists_bounds_latticeWeight`,
  `ZeroAtInftyContinuousMap.sInf_range_latticeWeight_pos`,
  `ZeroAtInftyContinuousMap.bddAbove_range_latticeWeight`,
  `ZeroAtInftyContinuousMap.existsUnique_latticeEquiv`,
  `ZeroAtInftyContinuousMap.latticeWeight_eq_one_of_isometry`
- `ContinuousMap.latticeHomeomorph`, `ContinuousMap.latticeWeight`,
  `ContinuousMap.apply_eq_latticeWeight_mul`, `ContinuousMap.latticeWeight_eq_apply_one`,
  `ContinuousMap.existsUnique_latticeEquiv`, `ContinuousMap.latticeWeight_eq_one_of_isometry`
-/

public section

open Filter Metric Set TopologicalSpace
open scoped Topology ZeroAtInfty CompactlySupported BoundedContinuousFunction

/-! ### Separability infrastructure -/

namespace OnePoint

/-- The one-point compactification of a second-countable locally compact Hausdorff space is second
countable. -/
scoped instance instSecondCountableTopology {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] :
    SecondCountableTopology (OnePoint X) := by
  let B := countableBasis X
  have hB_basis : IsTopologicalBasis B := isBasis_countableBasis X
  have hB_count : B.Countable := countable_countableBasis X
  let B₀ : Set (Set X) := {U : Set X | U ∈ B ∧ IsCompact (closure U)}
  let K_set : Set (Set X) := closure '' B₀
  have hB₀_sub : B₀ ⊆ B := fun _ h ↦ h.1
  have hK_count : K_set.Countable := (hB_count.mono hB₀_sub).image closure
  let S : Set (Set (OnePoint X)) := (((↑) '' ·) '' B) ∪
    ((fun t : Set (Set X) ↦ (((↑) '' ⋃₀ t : Set (OnePoint X)))ᶜ) ''
      {t : Set (Set X) | t.Finite ∧ t ⊆ K_set})
  have hS_count : S.Countable :=
    (hB_count.image _).union ((Set.countable_ofPred_finite_subset hK_count).image _)
  have hS_basis : IsTopologicalBasis S := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro W (⟨U, hU, rfl⟩ | ⟨t, ⟨ht_fin, ht_sub⟩, rfl⟩)
      · exact OnePoint.isOpen_image_coe.mpr (hB_basis.isOpen hU)
      · refine OnePoint.isOpen_compl_image_coe.mpr
          ⟨ht_fin.isClosed_sUnion fun L hL ↦ ?_, ht_fin.isCompact_sUnion fun L hL ↦ ?_⟩
        · obtain ⟨U, -, rfl⟩ := ht_sub hL; exact isClosed_closure
        · obtain ⟨U, hU, rfl⟩ := ht_sub hL; exact hU.2
    · intro p O hpO hO
      induction p using OnePoint.rec with
      | infty =>
        have hK_comp := ((OnePoint.isOpen_iff_of_mem hpO).mp hO).2
        let K : Set X := (((↑) : X → OnePoint X) ⁻¹' O)ᶜ
        have hcov : ∀ x ∈ K, ∃ U ∈ B, x ∈ U ∧ IsCompact (closure U) := fun x _ ↦ by
          obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds x
          obtain ⟨U, hUB, hxU, hUC⟩ := hB_basis.mem_nhds_iff.mp hC_nhds
          exact ⟨U, hUB, hxU,
            hC_comp.of_isClosed_subset isClosed_closure (closure_minimal hUC hC_comp.isClosed)⟩
        choose U hUB hxU hU_comp using hcov
        let V : K → Set X := fun x ↦ U x.1 x.2
        obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover V (fun x ↦ hB_basis.isOpen (hUB x.1 x.2))
          (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU x hx⟩)
        let t : Set (Set X) := (fun x : K ↦ closure (V x)) '' (s : Set K)
        have ht_sub : t ⊆ K_set := by
          rintro _ ⟨x, -, rfl⟩; exact ⟨V x, ⟨hUB x.1 x.2, hU_comp x.1 x.2⟩, rfl⟩
        have hKt : K ⊆ ⋃₀ t := fun x hx ↦ by
          obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs hx)
          exact Set.mem_sUnion.mpr ⟨closure (V y), ⟨y, hy, rfl⟩, subset_closure hxy⟩
        refine ⟨(((↑) '' ⋃₀ t : Set (OnePoint X)))ᶜ,
          Or.inr ⟨t, ⟨s.finite_toSet.image _, ht_sub⟩, rfl⟩,
          OnePoint.infty_notMem_image_coe, fun q hq ↦ ?_⟩
        induction q using OnePoint.rec with
        | infty => exact hpO
        | coe z => by_contra hzO; exact hq ⟨z, hKt hzO, rfl⟩
      | coe x =>
        obtain ⟨U, hUB, hxU, hUO⟩ :=
          hB_basis.mem_nhds_iff.mp ((hO.preimage OnePoint.continuous_coe).mem_nhds hpO)
        refine ⟨(↑) '' U, Or.inl ⟨U, hUB, rfl⟩, ⟨x, hxU, rfl⟩, ?_⟩
        rintro _ ⟨y, hyU, rfl⟩; exact hUO hyU
  exact ⟨⟨S, hS_count, hS_basis.eq_generateFrom⟩⟩

end OnePoint

namespace ZeroAtInftyContinuousMap

section Separability

open scoped OnePoint

/-- `C₀(X, E)` is second countable whenever `X` is second countable locally compact Hausdorff and
`E` is a second-countable normed group. -/
scoped instance instSecondCountableTopology {X E : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] [NormedAddCommGroup E]
    [SecondCountableTopology E] : SecondCountableTopology C₀(X, E) :=
  (isometry_toOnePoint (X := X) (β := E)).isUniformInducing.isInducing.secondCountableTopology

/-- `C₀(X, E)` is separable whenever `X` is second countable locally compact Hausdorff and `E` is
a second-countable normed group. -/
scoped instance instSeparableSpace {X E : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [SecondCountableTopology X] [NormedAddCommGroup E] [SecondCountableTopology E] :
    SeparableSpace C₀(X, E) :=
  inferInstance

end Separability

end ZeroAtInftyContinuousMap

/-! ### Lattice-preserving linear maps, automatic continuity, and functionals -/

section LatticeHelpers

private lemma monotone_of_map_sup {E F : Type*} [SemilatticeSup E] [SemilatticeSup F]
    (L : E → F) (hsup : ∀ f g, L (f ⊔ g) = L f ⊔ L g) : Monotone L := fun _ _ hfg ↦
  sup_eq_right.mp (by rw [← hsup, sup_of_le_right hfg])

private lemma map_nonneg_of_map_sup {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [SemilatticeSup E] [AddCommMonoid F] [Module ℝ F] [SemilatticeSup F] (L : E →ₗ[ℝ] F)
    (hsup : ∀ f g, L (f ⊔ g) = L f ⊔ L g) {f : E} (hf : 0 ≤ f) : 0 ≤ L f := by
  simpa only [map_zero] using monotone_of_map_sup L hsup hf

private lemma map_abs_of_map_sup {E F : Type*} [AddCommGroup E] [Module ℝ E] [Lattice E]
    [AddCommGroup F] [Module ℝ F] [Lattice F] (L : E →ₗ[ℝ] F)
    (hsup : ∀ f g, L (f ⊔ g) = L f ⊔ L g) (f : E) : L |f| = |L f| := by
  change L (f ⊔ -f) = L f ⊔ -L f; rw [hsup, map_neg]

namespace LinearEquiv

/-- The inverse of a `⊔`-preserving linear equivalence preserves `⊔`. -/
theorem map_sup_symm {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [SemilatticeSup E] [AddCommMonoid F] [Module ℝ F] [SemilatticeSup F]
    (T : E ≃ₗ[ℝ] F) (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (g₁ g₂ : F) :
    T.symm (g₁ ⊔ g₂) = T.symm g₁ ⊔ T.symm g₂ := by
  apply T.injective; rw [T.apply_symm_apply, hsup, T.apply_symm_apply, T.apply_symm_apply]

end LinearEquiv

end LatticeHelpers

namespace ZeroAtInftyContinuousMap

section AutomaticContinuity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every `ℝ`-linear lattice homomorphism `C₀(X, ℝ) →ₗ[ℝ] C₀(Y, ℝ)` is automatically continuous.
-/
theorem continuous_of_map_sup (L : C₀(X, ℝ) →ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, L (f ⊔ g) = L f ⊔ L g) : Continuous L :=
  LinearMap.continuous_of_nonneg L fun _ hf ↦ map_nonneg_of_map_sup L hsup hf

/-- Upgrade a `⊔`-preserving `ℝ`-linear equivalence `T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ)` to a
`ContinuousLinearEquiv` via automatic continuity of positive operators on Banach lattices. -/
@[expose]
noncomputable def toContinuousLinearEquiv (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) : C₀(X, ℝ) ≃L[ℝ] C₀(Y, ℝ) where
  __ := T
  continuous_toFun := continuous_of_map_sup T.toLinearMap hsup
  continuous_invFun := continuous_of_map_sup T.symm.toLinearMap (T.map_sup_symm hsup)

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.toContinuousLinearEquiv`. -/
lemma toContinuousLinearEquiv_def (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    (toContinuousLinearEquiv T hsup).toLinearEquiv = T := rfl

/-- Pointwise evaluation of `ZeroAtInftyContinuousMap.toContinuousLinearEquiv`. -/
@[simp, grind =]
theorem toContinuousLinearEquiv_apply (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (f : C₀(X, ℝ)) :
    toContinuousLinearEquiv T hsup f = T f := rfl

/-- Inverse evaluation of `ZeroAtInftyContinuousMap.toContinuousLinearEquiv`. -/
@[simp, grind =]
theorem toContinuousLinearEquiv_symm_apply (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (g : C₀(Y, ℝ)) :
    (toContinuousLinearEquiv T hsup).symm g = T.symm g := rfl

end AutomaticContinuity

section LatticeFunctionals

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

private lemma eq_and_eq_of_forall_mul_apply_eq_of_pos {x₁ x₂ : X} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h : ∀ f : C₀(X, ℝ), c₁ * f x₁ = c₂ * f x₂) : x₁ = x₂ ∧ c₁ = c₂ := by
  have hx : x₁ = x₂ := by
    by_contra hne
    obtain ⟨v, hv₁, hv₂⟩ := exists_apply_eq_one_apply_eq_zero (𝕜 := ℝ) hne
    have hval := h v; rw [hv₁, mul_one, hv₂, mul_zero] at hval; exact hc₁.ne' hval
  subst hx
  obtain ⟨u, hux, -⟩ := exists_apply_eq_one (𝕜 := ℝ) x₁
  have hval := h u; rw [hux, mul_one, mul_one] at hval; exact ⟨rfl, hval⟩

/-- Every nonzero `ℝ`-linear lattice homomorphism `ψ : C₀(X, ℝ) →ₗ[ℝ] ℝ` on a locally compact
Hausdorff space `X` is a unique positive scalar multiple `c * f x` (`0 < c`) of point evaluation at
`x : X`. -/
theorem existsUnique_pos_mul_eval_of_map_sup (ψ : C₀(X, ℝ) →ₗ[ℝ] ℝ)
    (hsup : ∀ f g : C₀(X, ℝ), ψ (f ⊔ g) = ψ f ⊔ ψ g) (hψ : ψ ≠ 0) :
    ∃! p : X × ℝ, 0 < p.2 ∧ ∀ f : C₀(X, ℝ), ψ f = p.2 * f p.1 := by
  have hcont := LinearMap.continuous_of_nonneg ψ fun _ hf ↦ map_nonneg_of_map_sup ψ hsup hf
  have hmono := monotone_of_map_sup ψ hsup
  obtain ⟨h₀, hh₀_ne⟩ : ∃ h₀ : C_c(X, ℝ), ψ h₀.toZeroAtInfty ≠ 0 := by
    by_contra! hall; apply hψ; ext f
    exact congrFun (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty.equalizer
      hcont continuous_const (funext fun h ↦ hall h)) f
  let g₀ : C₀(X, ℝ) := |h₀.toZeroAtInfty|
  let K : Set X := tsupport (h₀ : X → ℝ)
  have hg₀_pos : 0 < ψ g₀ := by
    rw [show g₀ = |h₀.toZeroAtInfty| from rfl, map_abs_of_map_sup ψ hsup]
    exact abs_pos.mpr hh₀_ne
  have hg₀_supp : ∀ z ∉ K, g₀ z = 0 := fun z hz ↦ by
    simp [g₀, abs_apply, image_eq_zero_of_notMem_tsupport hz]
  have hK_comp : IsCompact K := h₀.hasCompactSupport
  have hK_ne : K.Nonempty := by
    by_contra hK_empty; rw [Set.not_nonempty_iff_eq_empty] at hK_empty
    have hg₀0 : g₀ = 0 := ext fun z ↦ hg₀_supp z (by simp [hK_empty])
    rw [hg₀0, map_zero] at hg₀_pos; exact lt_irrefl 0 hg₀_pos
  have hex_pt : ∃ x ∈ K, ∀ f : C₀(X, ℝ), ψ f = 0 → f x = 0 := by
    by_contra! hbad
    choose f_raw hf_ker hf_ne using hbad
    let f_abs : K → C₀(X, ℝ) := fun x ↦ |f_raw x.1 x.2|
    have hf_abs_ker : ∀ x : K, ψ (f_abs x) = 0 := fun x ↦ by
      rw [show f_abs x = |f_raw x.1 x.2| from rfl, map_abs_of_map_sup ψ hsup,
        hf_ker x.1 x.2, abs_zero]
    obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover (fun x : K ↦ {z : X | 0 < f_abs x z})
      (fun x ↦ isOpen_lt continuous_const (map_continuous (f_abs x)))
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by simp [f_abs, abs_apply, hf_ne x hx]⟩)
    let F : C₀(X, ℝ) := ∑ x ∈ s, f_abs x
    have hF_ker : ψ F = 0 := by simp [F, map_sum, hf_abs_ker]
    have hF_sum : ∀ z : X, F z = ∑ y ∈ s, f_abs y z := fun z ↦ by
      change (∑ y ∈ s, f_abs y : C₀(X, ℝ)) z = ∑ y ∈ s, f_abs y z
      simpa only [Finset.sum_apply] using congrFun (ZeroAtInftyContinuousMap.coe_sum s f_abs) z
    have hF_pos : ∀ z ∈ K, 0 < F z := fun z hz ↦ by
      obtain ⟨x, hxs, hzx⟩ := Set.mem_iUnion₂.mp (hs hz); rw [hF_sum z]
      exact lt_of_lt_of_le hzx (Finset.single_le_sum (f := fun y ↦ f_abs y z)
        (fun y _ ↦ by simp [f_abs, abs_apply]) hxs)
    obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_comp.exists_isMinOn hK_ne (map_continuous F).continuousOn
    let δ : ℝ := F z₀
    have hδ_pos : 0 < δ := hF_pos z₀ hz₀K
    have hle_scale : g₀ ≤ (‖g₀‖ / δ) • F := fun z ↦ by
      rw [_root_.smul_apply, smul_eq_mul]
      by_cases hzK : z ∈ K
      · have hcoeff : 0 ≤ ‖g₀‖ / δ := div_nonneg (norm_nonneg g₀) hδ_pos.le
        calc g₀ z ≤ ‖g₀‖ := (le_abs_self (g₀ z)).trans (norm_coe_le_norm g₀ z)
          _ = (‖g₀‖ / δ) * δ := (div_mul_cancel₀ ‖g₀‖ hδ_pos.ne').symm
          _ ≤ (‖g₀‖ / δ) * F z := mul_le_mul_of_nonneg_left (hz₀_min hzK) hcoeff
      · rw [hg₀_supp z hzK]
        refine mul_nonneg (div_nonneg (norm_nonneg g₀) hδ_pos.le) ?_
        rw [hF_sum z]; exact Finset.sum_nonneg fun x _ ↦ by simp [f_abs, abs_apply]
    have hψ_le : ψ g₀ ≤ (‖g₀‖ / δ) * ψ F := by
      simpa only [map_smul, smul_eq_mul] using hmono hle_scale
    rw [hF_ker, mul_zero] at hψ_le; linarith
  obtain ⟨x, -, hx⟩ := hex_pt
  obtain ⟨u, hux, -, hu_Icc⟩ := exists_apply_eq_one_of_isOpen isOpen_univ (Set.mem_univ x)
  let c : ℝ := ψ u
  have hrep : ∀ f : C₀(X, ℝ), ψ f = c * f x := fun f ↦ by
    have hval := hx (c • f - ψ f • u) (by simp [c, mul_comm])
    rw [_root_.sub_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      hux, mul_one, sub_eq_zero] at hval
    exact hval.symm
  have hc_pos : 0 < c := by
    refine lt_of_le_of_ne (map_nonneg_of_map_sup ψ hsup fun z ↦ (hu_Icc z).1) ?_
    intro hc0; apply hψ; ext f; simp [hrep f, ← hc0]
  refine ⟨(x, c), ⟨hc_pos, hrep⟩, ?_⟩
  rintro ⟨x', c'⟩ ⟨hc', hrep'⟩
  obtain ⟨hx_eq, hc_eq⟩ :=
    eq_and_eq_of_forall_mul_apply_eq_of_pos hc' fun f ↦ (hrep' f).symm.trans (hrep f)
  exact Prod.ext hx_eq hc_eq

end LatticeFunctionals

section WeightedLatticeEquiv

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Weighted composition `f ↦ (y ↦ a y * f (φ y))` along a homeomorphism `φ : Y ≃ₜ X` and a
bounded-away-from-zero continuous weight `a : C(Y, ℝ)` as a linear equivalence
`C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ)` preserving `⊔`. -/
@[expose]
noncomputable def weightedLatticeEquiv (φ : Y ≃ₜ X) (a : C(Y, ℝ))
    (ha : ∃ m M : ℝ, 0 < m ∧ ∀ y, m ≤ a y ∧ a y ≤ M) : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ) where
  toFun f :=
    { toFun := fun y ↦ a y * f (φ y)
      continuous_toFun := a.continuous.mul ((map_continuous f).comp φ.continuous)
      zero_at_infty' := by
        obtain ⟨m, M, hm, hma⟩ := ha
        let B : ℝ := max M 1
        have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        filter_upwards [Metric.tendsto_nhds.mp (zero_at_infty (f.comp φ.toCocompactMap))
          (ε / B) (div_pos hε hB)] with y hy
        rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (hm.trans_le (hma y).1)]
        rw [coe_comp_to_continuous_fun, Function.comp_apply, dist_zero_right,
          Real.norm_eq_abs] at hy
        calc a y * |f (φ y)| ≤ B * |f (φ y)| :=
            mul_le_mul_of_nonneg_right ((hma y).2.trans (le_max_left M 1)) (abs_nonneg _)
          _ < B * (ε / B) := mul_lt_mul_of_pos_left hy hB
          _ = ε := mul_div_cancel₀ ε hB.ne' }
  invFun g :=
    { toFun := fun x ↦ (a (φ.symm x))⁻¹ * g (φ.symm x)
      continuous_toFun :=
        ((a.continuous.comp φ.symm.continuous).inv₀ fun x ↦
          let ⟨_, _, hm, hma⟩ := ha; (hm.trans_le (hma (φ.symm x)).1).ne').mul
          ((map_continuous g).comp φ.symm.continuous)
      zero_at_infty' := by
        obtain ⟨m, _, hm, hma⟩ := ha
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        filter_upwards [Metric.tendsto_nhds.mp (zero_at_infty (g.comp φ.symm.toCocompactMap))
          (ε * m) (mul_pos hε hm)] with x hx
        have hpos : 0 < a (φ.symm x) := hm.trans_le (hma (φ.symm x)).1
        rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
        rw [coe_comp_to_continuous_fun, Function.comp_apply, dist_zero_right,
          Real.norm_eq_abs] at hx
        calc (a (φ.symm x))⁻¹ * |g (φ.symm x)| ≤ m⁻¹ * |g (φ.symm x)| :=
            mul_le_mul_of_nonneg_right ((inv_le_inv₀ hpos hm).mpr (hma (φ.symm x)).1) (abs_nonneg _)
          _ < m⁻¹ * (ε * m) := mul_lt_mul_of_pos_left hx (inv_pos.mpr hm)
          _ = ε := by rw [mul_comm ε m, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul] }
  left_inv f := by
    ext x; obtain ⟨_, _, hm, hma⟩ := ha
    change (a (φ.symm x))⁻¹ * (a (φ.symm x) * f (φ (φ.symm x))) = f x
    rw [inv_mul_cancel_left₀ (hm.trans_le (hma (φ.symm x)).1).ne', φ.apply_symm_apply]
  right_inv g := by
    ext y; obtain ⟨_, _, hm, hma⟩ := ha
    change a y * ((a (φ.symm (φ y)))⁻¹ * g (φ.symm (φ y))) = g y
    rw [φ.symm_apply_apply, mul_inv_cancel_left₀ (hm.trans_le (hma y).1).ne']
  map_add' f₁ f₂ := by ext y; exact mul_add (a y) (f₁ (φ y)) (f₂ (φ y))
  map_smul' r f := by ext y; exact mul_left_comm (a y) r (f (φ y))

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.weightedLatticeEquiv`. -/
theorem weightedLatticeEquiv_def (φ : Y ≃ₜ X) (a : C(Y, ℝ))
    (ha : ∃ m M : ℝ, 0 < m ∧ ∀ y, m ≤ a y ∧ a y ≤ M) (f : C₀(X, ℝ)) :
    (weightedLatticeEquiv φ a ha f : Y → ℝ) = fun y ↦ a y * f (φ y) := rfl

/-- Pointwise forward evaluation of `ZeroAtInftyContinuousMap.weightedLatticeEquiv`. -/
@[simp, grind =]
theorem weightedLatticeEquiv_apply (φ : Y ≃ₜ X) (a : C(Y, ℝ))
    (ha : ∃ m M : ℝ, 0 < m ∧ ∀ y, m ≤ a y ∧ a y ≤ M) (f : C₀(X, ℝ)) (y : Y) :
    weightedLatticeEquiv φ a ha f y = a y * f (φ y) := rfl

/-- Pointwise inverse evaluation of `ZeroAtInftyContinuousMap.weightedLatticeEquiv`. -/
@[simp, grind =]
theorem weightedLatticeEquiv_symm_apply (φ : Y ≃ₜ X) (a : C(Y, ℝ))
    (ha : ∃ m M : ℝ, 0 < m ∧ ∀ y, m ≤ a y ∧ a y ≤ M) (g : C₀(Y, ℝ)) (x : X) :
    (weightedLatticeEquiv φ a ha).symm g x = (a (φ.symm x))⁻¹ * g (φ.symm x) := rfl

/-- `weightedLatticeEquiv φ a ha` preserves pointwise binary suprema. -/
theorem map_sup_weightedLatticeEquiv (φ : Y ≃ₜ X) (a : C(Y, ℝ))
    (ha : ∃ m M : ℝ, 0 < m ∧ ∀ y, m ≤ a y ∧ a y ≤ M) (f g : C₀(X, ℝ)) :
    weightedLatticeEquiv φ a ha (f ⊔ g) =
      weightedLatticeEquiv φ a ha f ⊔ weightedLatticeEquiv φ a ha g := by
  ext y; obtain ⟨_, _, hm, hma⟩ := ha
  rw [sup_apply, weightedLatticeEquiv_apply, weightedLatticeEquiv_apply,
    weightedLatticeEquiv_apply, sup_apply]
  exact mul_max_of_nonneg (f (φ y)) (g (φ y)) (hm.trans_le (hma y).1).le

end WeightedLatticeEquiv

/-! ### Main representation theorem for linear lattice isomorphisms on `C₀` -/

section LatticeRepresentation

variable {X Y Z : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
  [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z]

private lemma exists_point_and_pos_weight (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (y : Y) :
    ∃ (x : X) (c : ℝ), 0 < c ∧ ∀ f : C₀(X, ℝ), T f y = c * f x := by
  let ψ : C₀(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ T f y
      map_add' := fun f g ↦ by rw [map_add, _root_.add_apply]
      map_smul' := fun r f ↦ by rw [map_smul, _root_.smul_apply, smul_eq_mul]; rfl }
  have hψ_sup : ∀ f g : C₀(X, ℝ), ψ (f ⊔ g) = ψ f ⊔ ψ g := fun f g ↦ by
    change T (f ⊔ g) y = T f y ⊔ T g y; rw [hsup, sup_apply]
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hvy, -⟩ := exists_apply_eq_one (𝕜 := ℝ) y
    have hv0 : T (T.symm v) y = 0 := DFunLike.congr_fun h0 (T.symm v)
    rw [T.apply_symm_apply, hvy] at hv0; exact one_ne_zero hv0
  obtain ⟨⟨x, c⟩, ⟨hc, hrep⟩, -⟩ := existsUnique_pos_mul_eval_of_map_sup ψ hψ_sup hψ_ne
  exact ⟨x, c, hc, hrep⟩

private noncomputable def rawLatticePoint (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (y : Y) : X :=
  (exists_point_and_pos_weight T hsup y).choose

private noncomputable def rawLatticeWeight (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (y : Y) : ℝ :=
  (exists_point_and_pos_weight T hsup y).choose_spec.choose

private lemma rawLatticeWeight_pos (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (y : Y) : 0 < rawLatticeWeight T hsup y :=
  (exists_point_and_pos_weight T hsup y).choose_spec.choose_spec.1

private lemma apply_eq_rawLattice (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (f : C₀(X, ℝ)) (y : Y) :
    T f y = rawLatticeWeight T hsup y * f (rawLatticePoint T hsup y) :=
  (exists_point_and_pos_weight T hsup y).choose_spec.choose_spec.2 f

private lemma continuous_rawLatticePoint (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) : Continuous (rawLatticePoint T hsup) := by
  refine continuous_iff_continuousAt.mpr fun y₀ ↦
    (nhds_basis_opens (rawLatticePoint T hsup y₀)).tendsto_right_iff.mpr ?_
  rintro U ⟨hy₀U, hU_open⟩
  obtain ⟨h, hh_one, hh_supp, -⟩ := exists_apply_eq_one_of_isOpen hU_open hy₀U
  have hW_open : IsOpen {y : Y | T h y ≠ 0} := isOpen_ne_fun (map_continuous (T h)) continuous_const
  have hy₀W : y₀ ∈ {y : Y | T h y ≠ 0} := by
    change T h y₀ ≠ 0; rw [apply_eq_rawLattice T hsup h y₀, hh_one, mul_one]
    exact (rawLatticeWeight_pos T hsup y₀).ne'
  filter_upwards [hW_open.mem_nhds hy₀W] with y hy
  change T h y ≠ 0 at hy; rw [apply_eq_rawLattice T hsup h y] at hy
  by_contra hnotU; exact right_ne_zero_of_mul hy (hh_supp _ hnotU)

private lemma continuous_rawLatticeWeight (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) : Continuous (rawLatticeWeight T hsup) := by
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
  obtain ⟨V, e, hV_open, hxV, heV, -⟩ :=
    BoundedContinuousFunction.exists_zeroAtInfty_eq_one_on_nhds (𝕜 := ℝ)
      (rawLatticePoint T hsup y₀)
  have hev : rawLatticeWeight T hsup =ᶠ[𝓝 y₀] (T e : Y → ℝ) := by
    filter_upwards [(continuous_rawLatticePoint T hsup).continuousAt (hV_open.mem_nhds hxV)]
      with y hy
    rw [apply_eq_rawLattice T hsup e y, heV (rawLatticePoint T hsup y) hy, mul_one]
  exact ((map_continuous (T e)).continuousAt).congr hev.symm

private lemma leftInv_rawLatticePoint (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    Function.LeftInverse
      (rawLatticePoint T.symm (T.map_sup_symm hsup)) (rawLatticePoint T hsup) := fun y ↦ by
  have hid : ∀ g : C₀(Y, ℝ), (1 : ℝ) * g y =
      (rawLatticeWeight T hsup y *
        rawLatticeWeight T.symm (T.map_sup_symm hsup) (rawLatticePoint T hsup y)) *
        g (rawLatticePoint T.symm (T.map_sup_symm hsup) (rawLatticePoint T hsup y)) := fun g ↦ by
    calc (1 : ℝ) * g y = T (T.symm g) y := by rw [one_mul, T.apply_symm_apply]
      _ = rawLatticeWeight T hsup y * (T.symm g) (rawLatticePoint T hsup y) :=
          apply_eq_rawLattice T hsup (T.symm g) y
      _ = _ := by
          rw [apply_eq_rawLattice T.symm (T.map_sup_symm hsup) g (rawLatticePoint T hsup y),
            mul_assoc]
  exact (eq_and_eq_of_forall_mul_apply_eq_of_pos zero_lt_one hid).1.symm

/-- The canonical homeomorphism `Y ≃ₜ X` associated to a linear lattice isomorphism
`T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ)` between locally compact Hausdorff spaces. -/
noncomputable def latticeHomeomorph (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) : Y ≃ₜ X where
  toFun := rawLatticePoint T hsup
  invFun := rawLatticePoint T.symm (T.map_sup_symm hsup)
  left_inv := leftInv_rawLatticePoint T hsup
  right_inv := leftInv_rawLatticePoint T.symm (T.map_sup_symm hsup)
  continuous_toFun := continuous_rawLatticePoint T hsup
  continuous_invFun := continuous_rawLatticePoint T.symm (T.map_sup_symm hsup)

/-- The canonical continuous positive weight `a : C(Y, ℝ)` associated to a linear lattice
isomorphism `T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ)` between locally compact Hausdorff spaces. -/
noncomputable def latticeWeight (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) : C(Y, ℝ) where
  toFun := rawLatticeWeight T hsup
  continuous_toFun := continuous_rawLatticeWeight T hsup

/-- Every linear lattice isomorphism `T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ)` between locally compact
Hausdorff spaces acts by `(T f) y = latticeWeight T hsup y * f (latticeHomeomorph T hsup y)`. -/
theorem apply_eq_latticeWeight_mul (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (f : C₀(X, ℝ)) (y : Y) :
    T f y = latticeWeight T hsup y * f (latticeHomeomorph T hsup y) :=
  apply_eq_rawLattice T hsup f y

/-- The lattice weight `latticeWeight T hsup` is strictly positive everywhere on `Y`. -/
theorem latticeWeight_pos (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (y : Y) : 0 < latticeWeight T hsup y :=
  rawLatticeWeight_pos T hsup y

/-- The lattice homeomorphism of `T.symm` is `(latticeHomeomorph T hT).symm`. -/
@[simp, grind =]
theorem latticeHomeomorph_symm (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hT : ∀ f g, T (f ⊔ g) = T f ⊔ T g)
    (hT_symm : ∀ f g, T.symm (f ⊔ g) = T.symm f ⊔ T.symm g) :
    latticeHomeomorph T.symm hT_symm = (latticeHomeomorph T hT).symm :=
  Homeomorph.ext fun _ ↦ rfl

/-- Pointwise formula for the lattice weight of `T.symm`. -/
@[simp, grind =]
theorem latticeWeight_symm_apply (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hT : ∀ f g, T (f ⊔ g) = T f ⊔ T g)
    (hT_symm : ∀ f g, T.symm (f ⊔ g) = T.symm f ⊔ T.symm g) (x : X) :
    latticeWeight T.symm hT_symm x = (latticeWeight T hT ((latticeHomeomorph T hT).symm x))⁻¹ := by
  let y := (latticeHomeomorph T hT).symm x
  obtain ⟨u, huy, -⟩ := exists_apply_eq_one (𝕜 := ℝ) y
  have h1 : (T (T.symm u)) y = 1 := by rw [T.apply_symm_apply, huy]
  have h2 := apply_eq_latticeWeight_mul T hT (T.symm u) y
  have h3 := apply_eq_latticeWeight_mul T.symm hT_symm u x
  have hφ : latticeHomeomorph T hT y = x := (latticeHomeomorph T hT).apply_symm_apply x
  have hφ' : latticeHomeomorph T.symm hT_symm x = y := by rw [latticeHomeomorph_symm T hT hT_symm]
  rw [hφ', huy, mul_one] at h3; rw [hφ, h3] at h2
  exact eq_inv_of_mul_eq_one_left (by linarith [h1, h2])

private lemma latticeWeight_le_of_bound (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) {C : ℝ} (hC : ∀ f : C₀(X, ℝ), ‖T f‖ ≤ C * ‖f‖)
    (y : Y) : latticeWeight T hsup y ≤ C := by
  obtain ⟨u, hux, hu_norm⟩ := exists_apply_eq_one (𝕜 := ℝ) (latticeHomeomorph T hsup y)
  have hu_ge1 : (1 : ℝ) ≤ ‖u‖ := by
    calc (1 : ℝ) = ‖u (latticeHomeomorph T hsup y)‖ := by rw [hux, norm_one]
    _ ≤ ‖u‖ := norm_coe_le_norm u _
  have hC0 : 0 ≤ C := by have h0 := norm_nonneg (T u); nlinarith [hC u]
  calc latticeWeight T hsup y = |latticeWeight T hsup y| :=
      (abs_of_pos (latticeWeight_pos T hsup y)).symm
    _ = |T u y| := by rw [apply_eq_latticeWeight_mul T hsup u y, hux, mul_one]
    _ ≤ ‖T u‖ := norm_coe_le_norm (T u) y
    _ ≤ C * ‖u‖ := hC u
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hu_norm hC0
    _ = C := mul_one C

/-- The lattice weight `latticeWeight T hsup` is uniformly bounded above and bounded away from `0`
on `Y`, without assuming `Nonempty Y`. -/
theorem exists_bounds_latticeWeight (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    ∃ m M : ℝ, 0 < m ∧ ∀ y : Y, m ≤ latticeWeight T hsup y ∧ latticeWeight T hsup y ≤ M := by
  obtain ⟨C₁, -, hC₁⟩ := PositiveLinearMap.exists_norm_apply_le_of_completeSpace
    (PositiveLinearMap.mk₀ T.toLinearMap fun _ hf ↦ map_nonneg_of_map_sup T.toLinearMap hsup hf)
  have hsup_symm := T.map_sup_symm hsup
  obtain ⟨C₂, -, hC₂⟩ := PositiveLinearMap.exists_norm_apply_le_of_completeSpace
    (PositiveLinearMap.mk₀ T.symm.toLinearMap
      fun _ hf ↦ map_nonneg_of_map_sup T.symm.toLinearMap hsup_symm hf)
  let M₂ : ℝ := max C₂ 1
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right C₂ 1)
  refine ⟨M₂⁻¹, C₁, inv_pos.mpr hM₂_pos, fun y ↦ ⟨?_, latticeWeight_le_of_bound T hsup hC₁ y⟩⟩
  have hsymm_le : latticeWeight T.symm hsup_symm (latticeHomeomorph T hsup y) ≤ M₂ :=
    (latticeWeight_le_of_bound T.symm hsup_symm hC₂ (latticeHomeomorph T hsup y)).trans
      (le_max_left C₂ 1)
  rw [latticeWeight_symm_apply T hsup hsup_symm, Homeomorph.symm_apply_apply] at hsymm_le
  rw [← mul_one M₂⁻¹, inv_mul_le_iff₀ hM₂_pos]
  calc (1 : ℝ) = (latticeWeight T hsup y)⁻¹ * latticeWeight T hsup y :=
      (inv_mul_cancel₀ (latticeWeight_pos T hsup y).ne').symm
    _ ≤ M₂ * latticeWeight T hsup y :=
      mul_le_mul_of_nonneg_right hsymm_le (latticeWeight_pos T hsup y).le

/-- When `Y` is nonempty, `0 < sInf (Set.range (latticeWeight T hsup))`. -/
theorem sInf_range_latticeWeight_pos [Nonempty Y] (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    0 < sInf (Set.range (latticeWeight T hsup)) := by
  obtain ⟨m, _, hm, hbounds⟩ := exists_bounds_latticeWeight T hsup
  exact lt_of_lt_of_le hm (le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun y ↦
    (hbounds y).1))

/-- The range of `latticeWeight T hsup` is bounded above. -/
theorem bddAbove_range_latticeWeight (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    BddAbove (Set.range (latticeWeight T hsup)) := by
  obtain ⟨_, M, _, hbounds⟩ := exists_bounds_latticeWeight T hsup
  exact ⟨M, Set.forall_mem_range.mpr fun y ↦ (hbounds y).2⟩

private lemma eq_lattice_of_forall_apply_eq (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) {φ : Y ≃ₜ X} {a : C(Y, ℝ)}
    (ha_pos : ∀ y, 0 < a y) (hp : ∀ (f : C₀(X, ℝ)) (y : Y), T f y = a y * f (φ y)) :
    latticeHomeomorph T hsup = φ ∧ latticeWeight T hsup = a := by
  have hpt : ∀ y : Y, (φ y = latticeHomeomorph T hsup y) ∧ (a y = latticeWeight T hsup y) :=
    fun y ↦ eq_and_eq_of_forall_mul_apply_eq_of_pos (ha_pos y) fun f ↦
      (hp f y).symm.trans (apply_eq_latticeWeight_mul T hsup f y)
  exact ⟨Homeomorph.ext fun y ↦ (hpt y).1.symm, ContinuousMap.ext fun y ↦ (hpt y).2.symm⟩

/-- **Representation theorem for linear lattice isomorphisms on `C₀`**. Every `ℝ`-linear lattice
isomorphism `T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ)` between locally compact Hausdorff spaces is uniquely
represented as `(T f) y = a y * f (φ y)` for a homeomorphism `φ : Y ≃ₜ X` and a continuous weight
`a : C(Y, ℝ)` bounded away from `0` and `∞`. -/
theorem existsUnique_latticeEquiv (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    ∃! p : (Y ≃ₜ X) × C(Y, ℝ),
      (∃ m M : ℝ, 0 < m ∧ ∀ y, m ≤ p.2 y ∧ p.2 y ≤ M) ∧
      ∀ (f : C₀(X, ℝ)) (y : Y), T f y = p.2 y * f (p.1 y) := by
  refine ⟨(latticeHomeomorph T hsup, latticeWeight T hsup),
    ⟨exists_bounds_latticeWeight T hsup, apply_eq_latticeWeight_mul T hsup⟩, ?_⟩
  rintro ⟨φ, a⟩ ⟨⟨m, _, hm, hma⟩, hp⟩
  obtain ⟨hφ, ha_eq⟩ := eq_lattice_of_forall_apply_eq T hsup (fun y ↦ hm.trans_le (hma y).1) hp
  exact Prod.ext hφ.symm ha_eq.symm

/-- The lattice homeomorphism of `weightedLatticeEquiv φ a ha` recovers `φ`. -/
@[simp, grind =]
theorem latticeHomeomorph_weightedLatticeEquiv (φ : Y ≃ₜ X) (a : C(Y, ℝ))
    (ha : ∃ m M : ℝ, 0 < m ∧ ∀ y, m ≤ a y ∧ a y ≤ M) :
    latticeHomeomorph (weightedLatticeEquiv φ a ha) (map_sup_weightedLatticeEquiv φ a ha) = φ :=
  (eq_lattice_of_forall_apply_eq _ _ (fun y ↦
    let ⟨_, _, hm, hma⟩ := ha; hm.trans_le (hma y).1) fun _ _ ↦ rfl).1

/-- The lattice weight of `weightedLatticeEquiv φ a ha` recovers `a`. -/
@[simp, grind =]
theorem latticeWeight_weightedLatticeEquiv (φ : Y ≃ₜ X) (a : C(Y, ℝ))
    (ha : ∃ m M : ℝ, 0 < m ∧ ∀ y, m ≤ a y ∧ a y ≤ M) :
    latticeWeight (weightedLatticeEquiv φ a ha) (map_sup_weightedLatticeEquiv φ a ha) = a :=
  (eq_lattice_of_forall_apply_eq _ _ (fun y ↦
    let ⟨_, _, hm, hma⟩ := ha; hm.trans_le (hma y).1) fun _ _ ↦ rfl).2

/-- The lattice homeomorphism of `LinearEquiv.refl ℝ C₀(X, ℝ)` is `Homeomorph.refl X`. -/
@[simp, grind =]
theorem latticeHomeomorph_refl :
    latticeHomeomorph (LinearEquiv.refl ℝ C₀(X, ℝ)) (fun _ _ ↦ rfl) = Homeomorph.refl X :=
  (eq_lattice_of_forall_apply_eq _ _ (a := 1) (fun _ ↦ zero_lt_one)
    fun f x ↦ (one_mul (f x)).symm).1

/-- The lattice weight of `LinearEquiv.refl ℝ C₀(X, ℝ)` is `1`. -/
@[simp, grind =]
theorem latticeWeight_refl :
    latticeWeight (LinearEquiv.refl ℝ C₀(X, ℝ)) (fun _ _ ↦ rfl) = 1 :=
  (eq_lattice_of_forall_apply_eq _ _ (φ := Homeomorph.refl X) (a := 1) (fun _ ↦ zero_lt_one)
    fun f x ↦ (one_mul (f x)).symm).2

private lemma lattice_trans_pt (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hT : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (S : C₀(Y, ℝ) ≃ₗ[ℝ] C₀(Z, ℝ))
    (hS : ∀ f g, S (f ⊔ g) = S f ⊔ S g)
    (hST : ∀ f g, (T.trans S) (f ⊔ g) = (T.trans S) f ⊔ (T.trans S) g) (z : Z) :
    latticeHomeomorph (T.trans S) hST z =
        latticeHomeomorph T hT (latticeHomeomorph S hS z) ∧
      latticeWeight (T.trans S) hST z =
        latticeWeight S hS z * latticeWeight T hT (latticeHomeomorph S hS z) := by
  refine eq_and_eq_of_forall_mul_apply_eq_of_pos (latticeWeight_pos (T.trans S) hST z) fun f ↦ ?_
  rw [← apply_eq_latticeWeight_mul (T.trans S) hST f z, LinearEquiv.trans_apply,
    apply_eq_latticeWeight_mul S hS, apply_eq_latticeWeight_mul T hT, mul_assoc]

/-- Composition formula for lattice homeomorphisms: `φ_{S ∘ T} = φ_T ∘ φ_S`. -/
@[simp, grind =]
theorem latticeHomeomorph_trans (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hT : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (S : C₀(Y, ℝ) ≃ₗ[ℝ] C₀(Z, ℝ))
    (hS : ∀ f g, S (f ⊔ g) = S f ⊔ S g)
    (hST : ∀ f g, (T.trans S) (f ⊔ g) = (T.trans S) f ⊔ (T.trans S) g) :
    latticeHomeomorph (T.trans S) hST = (latticeHomeomorph S hS).trans (latticeHomeomorph T hT) :=
  Homeomorph.ext fun z ↦ (lattice_trans_pt T hT S hS hST z).1

/-- Pointwise cocycle formula for lattice weights: `a_{S ∘ T} z = a_S z * a_T (φ_S z)`. -/
@[simp, grind =]
theorem latticeWeight_trans_apply (T : C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ))
    (hT : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (S : C₀(Y, ℝ) ≃ₗ[ℝ] C₀(Z, ℝ))
    (hS : ∀ f g, S (f ⊔ g) = S f ⊔ S g)
    (hST : ∀ f g, (T.trans S) (f ⊔ g) = (T.trans S) f ⊔ (T.trans S) g) (z : Z) :
    latticeWeight (T.trans S) hST z =
      latticeWeight S hS z * latticeWeight T hT (latticeHomeomorph S hS z) :=
  (lattice_trans_pt T hT S hS hST z).2

/-- Every isometric linear lattice isomorphism `T : C₀(X, ℝ) ≃ₗᵢ[ℝ] C₀(Y, ℝ)` has weight `1`. -/
theorem latticeWeight_eq_one_of_isometry (T : C₀(X, ℝ) ≃ₗᵢ[ℝ] C₀(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    latticeWeight T.toLinearEquiv hsup = 1 := by
  ext y; change latticeWeight T.toLinearEquiv hsup y = 1
  have hT_le : latticeWeight T.toLinearEquiv hsup y ≤ 1 :=
    latticeWeight_le_of_bound T.toLinearEquiv hsup
      (fun f ↦ by rw [LinearIsometryEquiv.coe_toLinearEquiv, one_mul]; exact (T.norm_map f).le) y
  have hsup_symm := T.toLinearEquiv.map_sup_symm hsup
  have hS_le : latticeWeight T.toLinearEquiv.symm hsup_symm
      (latticeHomeomorph T.toLinearEquiv hsup y) ≤ 1 :=
    latticeWeight_le_of_bound T.toLinearEquiv.symm hsup_symm
      (fun g ↦ by
        have hg : T.toLinearEquiv.symm g = T.symm g := rfl
        rw [hg, one_mul]; exact (T.symm.norm_map g).le)
      (latticeHomeomorph T.toLinearEquiv hsup y)
  rw [latticeWeight_symm_apply T.toLinearEquiv hsup hsup_symm,
    Homeomorph.symm_apply_apply] at hS_le
  have hge : 1 ≤ latticeWeight T.toLinearEquiv hsup y :=
    (inv_le_one_iff₀.mp hS_le).resolve_left
      (not_le_of_gt (latticeWeight_pos T.toLinearEquiv hsup y))
  exact le_antisymm hT_le hge

end LatticeRepresentation

end ZeroAtInftyContinuousMap

/-! ### Compact `C(X, ℝ)` specialization -/

namespace ContinuousMap

section LatticeRepresentation

variable {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]

private noncomputable def conjZeroAtInftyLE (T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ)) :
    C₀(X, ℝ) ≃ₗ[ℝ] C₀(Y, ℝ) :=
  (liftZeroAtInftyLinearIsometryEquiv X ℝ ℝ).toLinearEquiv.symm.trans
    (T.trans (liftZeroAtInftyLinearIsometryEquiv Y ℝ ℝ).toLinearEquiv)

omit [T2Space X] [T2Space Y] in
private lemma map_sup_conjZeroAtInftyLE (T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (f g : C₀(X, ℝ)) :
    conjZeroAtInftyLE T (f ⊔ g) = conjZeroAtInftyLE T f ⊔ conjZeroAtInftyLE T g := by
  let eX := (liftZeroAtInftyLinearIsometryEquiv X ℝ ℝ).toLinearEquiv
  let eY := (liftZeroAtInftyLinearIsometryEquiv Y ℝ ℝ).toLinearEquiv
  have heX : ∀ u v : C₀(X, ℝ), eX.symm (u ⊔ v) = eX.symm u ⊔ eX.symm v := fun _ _ ↦ by ext; rfl
  have heY : ∀ u v : C(Y, ℝ), eY (u ⊔ v) = eY u ⊔ eY v := fun _ _ ↦ by ext; rfl
  change eY (T (eX.symm (f ⊔ g))) = eY (T (eX.symm f)) ⊔ eY (T (eX.symm g))
  rw [heX, hsup, heY]

/-- The canonical homeomorphism `Y ≃ₜ X` associated to a linear lattice isomorphism
`T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ)` between compact Hausdorff spaces. -/
noncomputable def latticeHomeomorph (T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) : Y ≃ₜ X :=
  ZeroAtInftyContinuousMap.latticeHomeomorph (conjZeroAtInftyLE T)
    (map_sup_conjZeroAtInftyLE T hsup)

/-- The canonical continuous positive weight `a : C(Y, ℝ)` associated to a linear lattice
isomorphism `T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ)` between compact Hausdorff spaces. -/
noncomputable def latticeWeight (T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) : C(Y, ℝ) :=
  ZeroAtInftyContinuousMap.latticeWeight (conjZeroAtInftyLE T)
    (map_sup_conjZeroAtInftyLE T hsup)

/-- Every linear lattice isomorphism `T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ)` between compact Hausdorff spaces
acts by `(T f) y = latticeWeight T hsup y * f (latticeHomeomorph T hsup y)`. -/
theorem apply_eq_latticeWeight_mul (T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (f : C(X, ℝ)) (y : Y) :
    T f y = latticeWeight T hsup y * f (latticeHomeomorph T hsup y) :=
  ZeroAtInftyContinuousMap.apply_eq_latticeWeight_mul (conjZeroAtInftyLE T)
    (map_sup_conjZeroAtInftyLE T hsup) (liftZeroAtInftyLinearIsometryEquiv X ℝ ℝ f) y

/-- On compact Hausdorff spaces, `latticeWeight T hsup` equals `T 1`. -/
@[grind =]
theorem latticeWeight_eq_apply_one (T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) : latticeWeight T hsup = T 1 := by
  ext y; simpa only [one_apply, mul_one] using (apply_eq_latticeWeight_mul T hsup 1 y).symm

/-- The lattice weight `ContinuousMap.latticeWeight T hsup` is strictly positive everywhere on `Y`.
-/
theorem latticeWeight_pos (T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (y : Y) : 0 < latticeWeight T hsup y :=
  ZeroAtInftyContinuousMap.latticeWeight_pos (conjZeroAtInftyLE T)
    (map_sup_conjZeroAtInftyLE T hsup) y

/-- The lattice weight `ContinuousMap.latticeWeight T hsup` is bounded above and bounded away from
`0` on `Y`. -/
theorem exists_bounds_latticeWeight (T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    ∃ m M : ℝ, 0 < m ∧ ∀ y : Y, m ≤ latticeWeight T hsup y ∧ latticeWeight T hsup y ≤ M :=
  ZeroAtInftyContinuousMap.exists_bounds_latticeWeight (conjZeroAtInftyLE T)
    (map_sup_conjZeroAtInftyLE T hsup)

private lemma eq_lattice_of_forall_apply_eq (T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) {φ : Y ≃ₜ X} {a : C(Y, ℝ)}
    (ha_pos : ∀ y, 0 < a y) (hp : ∀ (f : C(X, ℝ)) (y : Y), T f y = a y * f (φ y)) :
    latticeHomeomorph T hsup = φ ∧ latticeWeight T hsup = a :=
  ZeroAtInftyContinuousMap.eq_lattice_of_forall_apply_eq (conjZeroAtInftyLE T)
    (map_sup_conjZeroAtInftyLE T hsup) ha_pos fun f y ↦ hp f.toContinuousMap y

/-- **Compact specialization of the lattice isomorphism representation theorem.** Every `ℝ`-linear
lattice isomorphism `T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ)` between compact Hausdorff spaces is uniquely
represented as `(T f) y = a y * f (φ y)` for `φ : Y ≃ₜ X` and `a : C(Y, ℝ)` (`a = T 1`) bounded
away from `0` and `∞`. -/
theorem existsUnique_latticeEquiv (T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    ∃! p : (Y ≃ₜ X) × C(Y, ℝ),
      (∃ m M : ℝ, 0 < m ∧ ∀ y, m ≤ p.2 y ∧ p.2 y ≤ M) ∧
      ∀ (f : C(X, ℝ)) (y : Y), T f y = p.2 y * f (p.1 y) := by
  refine ⟨(latticeHomeomorph T hsup, latticeWeight T hsup),
    ⟨exists_bounds_latticeWeight T hsup, apply_eq_latticeWeight_mul T hsup⟩, ?_⟩
  rintro ⟨φ, a⟩ ⟨⟨m, _, hm, hma⟩, hp⟩
  obtain ⟨hφ, ha_eq⟩ := eq_lattice_of_forall_apply_eq T hsup (fun y ↦ hm.trans_le (hma y).1) hp
  exact Prod.ext hφ.symm ha_eq.symm

/-- The lattice homeomorphism of `LinearEquiv.refl ℝ C(X, ℝ)` is `Homeomorph.refl X`. -/
@[simp, grind =]
theorem latticeHomeomorph_refl :
    latticeHomeomorph (LinearEquiv.refl ℝ C(X, ℝ)) (fun _ _ ↦ rfl) = Homeomorph.refl X :=
  (eq_lattice_of_forall_apply_eq _ _ (a := 1) (fun _ ↦ zero_lt_one)
    fun f x ↦ (one_mul (f x)).symm).1

/-- The lattice weight of `LinearEquiv.refl ℝ C(X, ℝ)` is `1`. -/
@[simp, grind =]
theorem latticeWeight_refl :
    latticeWeight (LinearEquiv.refl ℝ C(X, ℝ)) (fun _ _ ↦ rfl) = 1 :=
  (eq_lattice_of_forall_apply_eq _ _ (φ := Homeomorph.refl X) (a := 1) (fun _ ↦ zero_lt_one)
    fun f x ↦ (one_mul (f x)).symm).2

/-- The lattice homeomorphism of `T.symm` on compact spaces is `(latticeHomeomorph T hT).symm`. -/
@[simp, grind =]
theorem latticeHomeomorph_symm (T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ))
    (hT : ∀ f g, T (f ⊔ g) = T f ⊔ T g)
    (hT_symm : ∀ f g, T.symm (f ⊔ g) = T.symm f ⊔ T.symm g) :
    latticeHomeomorph T.symm hT_symm = (latticeHomeomorph T hT).symm :=
  ZeroAtInftyContinuousMap.latticeHomeomorph_symm (conjZeroAtInftyLE T)
    (map_sup_conjZeroAtInftyLE T hT) (map_sup_conjZeroAtInftyLE T.symm hT_symm)

/-- Pointwise formula for the lattice weight of `T.symm` on compact spaces. -/
@[simp, grind =]
theorem latticeWeight_symm_apply (T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ))
    (hT : ∀ f g, T (f ⊔ g) = T f ⊔ T g)
    (hT_symm : ∀ f g, T.symm (f ⊔ g) = T.symm f ⊔ T.symm g) (x : X) :
    latticeWeight T.symm hT_symm x = (latticeWeight T hT ((latticeHomeomorph T hT).symm x))⁻¹ :=
  ZeroAtInftyContinuousMap.latticeWeight_symm_apply (conjZeroAtInftyLE T)
    (map_sup_conjZeroAtInftyLE T hT) (map_sup_conjZeroAtInftyLE T.symm hT_symm) x

/-- Composition formula for lattice homeomorphisms on compact spaces. -/
@[simp, grind =]
theorem latticeHomeomorph_trans (T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ))
    (hT : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (S : C(Y, ℝ) ≃ₗ[ℝ] C(Z, ℝ))
    (hS : ∀ f g, S (f ⊔ g) = S f ⊔ S g)
    (hST : ∀ f g, (T.trans S) (f ⊔ g) = (T.trans S) f ⊔ (T.trans S) g) :
    latticeHomeomorph (T.trans S) hST = (latticeHomeomorph S hS).trans (latticeHomeomorph T hT) :=
  ZeroAtInftyContinuousMap.latticeHomeomorph_trans (conjZeroAtInftyLE T)
    (map_sup_conjZeroAtInftyLE T hT) (conjZeroAtInftyLE S)
    (map_sup_conjZeroAtInftyLE S hS) (map_sup_conjZeroAtInftyLE (T.trans S) hST)

/-- Pointwise cocycle formula for lattice weights on compact spaces. -/
@[simp, grind =]
theorem latticeWeight_trans_apply (T : C(X, ℝ) ≃ₗ[ℝ] C(Y, ℝ))
    (hT : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (S : C(Y, ℝ) ≃ₗ[ℝ] C(Z, ℝ))
    (hS : ∀ f g, S (f ⊔ g) = S f ⊔ S g)
    (hST : ∀ f g, (T.trans S) (f ⊔ g) = (T.trans S) f ⊔ (T.trans S) g) (z : Z) :
    latticeWeight (T.trans S) hST z =
      latticeWeight S hS z * latticeWeight T hT (latticeHomeomorph S hS z) :=
  ZeroAtInftyContinuousMap.latticeWeight_trans_apply (conjZeroAtInftyLE T)
    (map_sup_conjZeroAtInftyLE T hT) (conjZeroAtInftyLE S)
    (map_sup_conjZeroAtInftyLE S hS) (map_sup_conjZeroAtInftyLE (T.trans S) hST) z

/-- Every isometric linear lattice isomorphism `T : C(X, ℝ) ≃ₗᵢ[ℝ] C(Y, ℝ)` on compact Hausdorff
spaces has weight `1`. -/
theorem latticeWeight_eq_one_of_isometry (T : C(X, ℝ) ≃ₗᵢ[ℝ] C(Y, ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    latticeWeight T.toLinearEquiv hsup = 1 :=
  ZeroAtInftyContinuousMap.latticeWeight_eq_one_of_isometry
    ((liftZeroAtInftyLinearIsometryEquiv X ℝ ℝ).symm.trans
      (T.trans (liftZeroAtInftyLinearIsometryEquiv Y ℝ ℝ)))
    (map_sup_conjZeroAtInftyLE T.toLinearEquiv hsup)

end LatticeRepresentation

end ContinuousMap

end
