module

public import PaperLib.GroupTheory.Pushout.Basic
public import TauCeti.GroupTheory.PushoutI.DehnTwist
public import TauCeti.GroupTheory.PushoutI.Map

import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Amalgamated Free Products, Relator Presentations, and Dehn Twists

This module develops indexed amalgamated pushouts `Monoid.PushoutI`, binary amalgamation relator
subgroups inside free products `Monoid.Coprod`, free-product quotient presentations and Schreier
injectivity/intersection theorems for universal pushout squares of groups `Group.IsPushoutSquare`,
general Dehn twist automorphisms (with uniqueness) along centralizer elements bridging `TauCeti`'s
`Monoid.PushoutI.dehnTwist`, and the non-abelian squaring amalgam $C *_C C$ over arbitrary infinite
cyclic groups (specializing to the Klein bottle group $\mathbb{Z} *_{2\mathbb{Z}} \mathbb{Z}$).

## Main declarations

- `Monoid.PushoutI.sup_iSup_range_of_base_eq_top`, `Monoid.PushoutI.iSup_range_of_eq_top`,
  `Monoid.PushoutI.sup_range_of_eq_top`: subgroup-join generation of indexed amalgamated pushouts of
  groups
- `Monoid.PushoutI.congr`, `Monoid.PushoutI.congr_symm`, `Monoid.PushoutI.congr_refl`: isomorphism
  congruence on `Monoid.PushoutI` at `Monoid` generality (building on `TauCeti`'s
  `Monoid.PushoutI.map`)
- `Group.isPushoutSquare_pushoutI`, `Group.amalgamationRel`, `Group.amalgamationRel_le_ker_iff`,
  `Group.isPushoutSquare_quotient_amalgamationRel`: realization of `Group.IsPushoutSquare` via
  `Bool`-indexed `Monoid.PushoutI` and via normal-closure quotients of `Monoid.Coprod`
- `Group.IsPushoutSquare.surjective_coprodLift`,
  `Group.IsPushoutSquare.ker_coprodLift_eq_amalgamationRel`,
  `Group.IsPushoutSquare.coprodQuotientMulEquiv`: free-product presentation and canonical quotient
  isomorphism for arbitrary universal pushout squares of groups
- `Group.IsPushoutSquare.injective_left`, `Group.IsPushoutSquare.injective_right`,
  `Group.IsPushoutSquare.inf_range_eq_range_comp`: Schreier injectivity and subgroup-intersection
  theorem for injective group spans
- `Group.IsPushoutSquare.dehnTwist`, `Group.IsPushoutSquare.eq_dehnTwist_of_apply`,
  `Group.IsPushoutSquare.existsUnique_dehnTwist`, `Group.IsPushoutSquare.dehnTwistHom`,
  `Group.IsPushoutSquare.mulEquiv_pushoutI_dehnTwist`: Dehn twist automorphisms on universal
  pushout squares along centralizers, uniqueness characterization, and equivariance with
  `Monoid.PushoutI.dehnTwist`
- `Monoid.PushoutI.not_commute_of_powTwo_of_zpowers_eq_top`,
  `Monoid.PushoutI.exists_not_commute_powTwo_of_zpowers_eq_top`,
  `Monoid.PushoutI.nontrivial_powTwo_of_zpowers_eq_top`,
  `Monoid.PushoutI.not_commute_powTwo`, `Monoid.PushoutI.nontrivial_powTwo`,
  `Group.exists_nontrivial_isPushoutSquare_noncomm`, `MonoidHom.isCommutingSquare_powTwo_id`,
  `Group.not_isPushoutSquare_powTwo_id_of_zpowers_eq_top`, `Group.not_isPushoutSquare_powTwo_id`,
  `Group.exists_nontrivial_not_isPushoutSquare`: non-abelian squaring amalgams over infinite cyclic
  groups and non-pushout witnesses
-/

@[expose] public section

open scoped Monoid.Coprod

namespace Monoid.PushoutI

section SubgroupGeneration

variable {ι H : Type*} {G : ι → Type*} [Group H] [∀ i, Group (G i)]

/-- For any indexed group span $\varphi : \prod_{i \in \iota} (H \to^* G_i)$, the join of the factor
ranges $\bigsqcup_i \mathrm{im}(\mathrm{of}\ i)$ together with the base range
$\mathrm{im}(\mathrm{base}\ \varphi)$ equals the entire amalgamated pushout `Monoid.PushoutI φ`. -/
theorem sup_iSup_range_of_base_eq_top (φ : ∀ i : ι, H →* G i) :
    (⨆ i, (of (φ := φ) i).range) ⊔ (base φ).range = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine PushoutI.induction_on x (fun i g ↦ ?_) (fun h ↦ ?_) (fun _ _ hx hy ↦ mul_mem hx hy)
  · exact Subgroup.mem_sup_left (Subgroup.mem_iSup_of_mem i ⟨g, rfl⟩)
  · exact Subgroup.mem_sup_right ⟨h, rfl⟩

/-- Over a nonempty index type $\iota$, the join of the canonical factor ranges
$\bigsqcup_i \mathrm{im}(\mathrm{of}\ i)$ equals the entire group pushout `Monoid.PushoutI φ`. -/
@[simp]
theorem iSup_range_of_eq_top [Nonempty ι] (φ : ∀ i : ι, H →* G i) :
    (⨆ i, (of (φ := φ) i).range) = ⊤ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hbase : (base φ).range ≤ ⨆ i, (of (φ := φ) i).range := by
    rintro _ ⟨h, rfl⟩
    rw [← of_apply_eq_base φ i₀ h]
    exact Subgroup.mem_iSup_of_mem i₀ ⟨φ i₀ h, rfl⟩
  rw [← sup_eq_left.mpr hbase, sup_iSup_range_of_base_eq_top]

end SubgroupGeneration

section BoolGeneration

/-- For any `Bool`-indexed group span $\varphi : \forall b : \mathrm{Bool},\, G_0 \to^* G_b$, the
canonical factor ranges at `false` and `true` generate `Monoid.PushoutI φ` as a subgroup. -/
@[simp, grind =]
theorem sup_range_of_eq_top {G₀ : Type*} {G : Bool → Type*} [Group G₀] [∀ b, Group (G b)]
    (φ : ∀ b : Bool, G₀ →* G b) :
    (of (φ := φ) false).range ⊔ (of (φ := φ) true).range = ⊤ := by
  have hsup : (of (φ := φ) false).range ⊔ (of (φ := φ) true).range =
      ⨆ b : Bool, (of (φ := φ) b).range := by
    apply le_antisymm
    · exact sup_le (le_iSup (fun b : Bool ↦ (of (φ := φ) b).range) false)
        (le_iSup (fun b : Bool ↦ (of (φ := φ) b).range) true)
    · exact iSup_le (Bool.rec le_sup_left le_sup_right)
  rw [hsup, iSup_range_of_eq_top]

end BoolGeneration

section Functoriality

variable {ι H H' : Type*} {M M' : ι → Type*}
  [Monoid H] [Monoid H']
  [∀ i, Monoid (M i)] [∀ i, Monoid (M' i)]

/-- Multiplicative isomorphism `PushoutI φ ≃* PushoutI φ'` induced by compatible multiplicative
isomorphisms $e_0 : H \simeq^* H'$ and $(e_i : M_i \simeq^* M'_i)_{i \in \iota}$ between indexed
monoid spans. -/
def congr {φ : ∀ i : ι, H →* M i} {φ' : ∀ i : ι, H' →* M' i}
    (e₀ : H ≃* H') (e : ∀ i, M i ≃* M' i)
    (hcomm : ∀ i, (e i : M i →* M' i).comp (φ i) = (φ' i).comp (e₀ : H →* H')) :
    PushoutI φ ≃* PushoutI φ' :=
  MonoidHom.toMulEquiv
    (map (fun i ↦ (e i : M i →* M' i)) (e₀ : H →* H') hcomm)
    (map (fun i ↦ ((e i).symm : M' i →* M i)) (e₀.symm : H' →* H) fun i ↦ by
      ext y; apply (e i).injective
      have hy : e i (φ i (e₀.symm y)) = φ' i (e₀ (e₀.symm y)) :=
        DFunLike.congr_fun (hcomm i) (e₀.symm y)
      change e i ((e i).symm (φ' i y)) = e i (φ i (e₀.symm y))
      rw [(e i).apply_symm_apply, hy, e₀.apply_symm_apply])
    (by
      refine hom_ext (fun i ↦ ?_) ?_
      · ext x; simp [(e i).symm_apply_apply]
      · ext h; simp [e₀.symm_apply_apply])
    (by
      refine hom_ext (fun i ↦ ?_) ?_
      · ext y; simp [(e i).apply_symm_apply]
      · ext h'; simp [e₀.apply_symm_apply])

/-- Definitional unfolding of the underlying monoid homomorphism of `Monoid.PushoutI.congr` via
`Monoid.PushoutI.map`. -/
lemma congr_def {φ : ∀ i : ι, H →* M i} {φ' : ∀ i : ι, H' →* M' i}
    (e₀ : H ≃* H') (e : ∀ i, M i ≃* M' i)
    (hcomm : ∀ i, (e i : M i →* M' i).comp (φ i) = (φ' i).comp (e₀ : H →* H')) :
    (congr e₀ e hcomm).toMonoidHom =
      map (fun i ↦ (e i : M i →* M' i)) (e₀ : H →* H') hcomm :=
  rfl

/-- Evaluation of `Monoid.PushoutI.congr` on a canonical factor element `of i x`. -/
@[simp, grind =]
theorem congr_of {φ : ∀ i : ι, H →* M i} {φ' : ∀ i : ι, H' →* M' i}
    (e₀ : H ≃* H') (e : ∀ i, M i ≃* M' i)
    (hcomm : ∀ i, (e i : M i →* M' i).comp (φ i) = (φ' i).comp (e₀ : H →* H'))
    (i : ι) (x : M i) :
    congr e₀ e hcomm (of i x) = of i (e i x) :=
  map_of _ _ hcomm i x

/-- Evaluation of `Monoid.PushoutI.congr` on a canonical base element `base φ h`. -/
@[simp, grind =]
theorem congr_base {φ : ∀ i : ι, H →* M i} {φ' : ∀ i : ι, H' →* M' i}
    (e₀ : H ≃* H') (e : ∀ i, M i ≃* M' i)
    (hcomm : ∀ i, (e i : M i →* M' i).comp (φ i) = (φ' i).comp (e₀ : H →* H')) (h : H) :
    congr e₀ e hcomm (base φ h) = base φ' (e₀ h) :=
  map_base _ _ hcomm h

/-- Evaluation of `(Monoid.PushoutI.congr e₀ e hcomm).symm` on a canonical factor element
`of i y`. -/
@[simp, grind =]
theorem congr_symm_of {φ : ∀ i : ι, H →* M i} {φ' : ∀ i : ι, H' →* M' i}
    (e₀ : H ≃* H') (e : ∀ i, M i ≃* M' i)
    (hcomm : ∀ i, (e i : M i →* M' i).comp (φ i) = (φ' i).comp (e₀ : H →* H'))
    (i : ι) (y : M' i) :
    (congr e₀ e hcomm).symm (of i y) = of i ((e i).symm y) := by
  apply (congr e₀ e hcomm).injective
  rw [(congr e₀ e hcomm).apply_symm_apply, congr_of, (e i).apply_symm_apply]

/-- Evaluation of `(Monoid.PushoutI.congr e₀ e hcomm).symm` on a canonical base element
`base φ' h'`. -/
@[simp, grind =]
theorem congr_symm_base {φ : ∀ i : ι, H →* M i} {φ' : ∀ i : ι, H' →* M' i}
    (e₀ : H ≃* H') (e : ∀ i, M i ≃* M' i)
    (hcomm : ∀ i, (e i : M i →* M' i).comp (φ i) = (φ' i).comp (e₀ : H →* H')) (h' : H') :
    (congr e₀ e hcomm).symm (base φ' h') = base φ (e₀.symm h') := by
  apply (congr e₀ e hcomm).injective
  rw [(congr e₀ e hcomm).apply_symm_apply, congr_base, e₀.apply_symm_apply]

/-- Inverse of `Monoid.PushoutI.congr` equals `congr` applied to the inverse span isomorphisms. -/
theorem congr_symm {φ : ∀ i : ι, H →* M i} {φ' : ∀ i : ι, H' →* M' i}
    (e₀ : H ≃* H') (e : ∀ i, M i ≃* M' i)
    (hcomm : ∀ i, (e i : M i →* M' i).comp (φ i) = (φ' i).comp (e₀ : H →* H'))
    (hsymm : ∀ i, ((e i).symm : M' i →* M i).comp (φ' i) = (φ i).comp (e₀.symm : H' →* H) :=
      fun i ↦ by
        ext y
        apply (e i).injective
        have hy : e i (φ i (e₀.symm y)) = φ' i (e₀ (e₀.symm y)) :=
          DFunLike.congr_fun (hcomm i) (e₀.symm y)
        change e i ((e i).symm (φ' i y)) = e i (φ i (e₀.symm y))
        rw [(e i).apply_symm_apply, hy, e₀.apply_symm_apply]) :
    (congr e₀ e hcomm).symm = congr e₀.symm (fun i ↦ (e i).symm) hsymm :=
  rfl

/-- Congruence of `Monoid.PushoutI` along reflexive multiplicative isomorphisms yields
`MulEquiv.refl`. -/
@[simp]
theorem congr_refl (φ : ∀ i : ι, H →* M i)
    (hcomm : ∀ i, (MulEquiv.refl (M i) : M i →* M i).comp (φ i) =
      (φ i).comp (MulEquiv.refl H : H →* H) :=
      fun i ↦ (MonoidHom.id_comp (φ i)).trans (MonoidHom.comp_id (φ i)).symm) :
    congr (MulEquiv.refl H) (fun i ↦ MulEquiv.refl (M i)) hcomm =
      MulEquiv.refl (PushoutI φ) := by
  apply MulEquiv.toMonoidHom_injective
  rw [congr_def]
  exact map_id (φ := φ)

end Functoriality

end Monoid.PushoutI

namespace Group

section PushoutISquare

universe w

/-- For any `Bool`-indexed group span $\varphi : \forall b : \mathrm{Bool},\, G_0 \to^* G_b$, the
canonical inclusions `Monoid.PushoutI.of false` and `Monoid.PushoutI.of true` form a universal
pushout square of groups. -/
theorem isPushoutSquare_pushoutI {G₀ : Type*} {G : Bool → Type*} [Group G₀] [∀ b, Group (G b)]
    (φ : ∀ b : Bool, G₀ →* G b) :
    IsPushoutSquare.{w} (φ false) (φ true)
      (Monoid.PushoutI.of (φ := φ) false) (Monoid.PushoutI.of (φ := φ) true) := by
  rw [isPushoutSquare_iff]
  refine ⟨?_, fun {K} _ f₁ f₂ hcomm ↦ ?_⟩
  · rw [MonoidHom.isCommutingSquare_iff]
    exact (Monoid.PushoutI.of_comp_eq_base false).trans
      (Monoid.PushoutI.of_comp_eq_base true).symm
  · let f : ∀ b : Bool, G b →* K := Bool.rec f₁ f₂
    have hf : ∀ b : Bool, (f b).comp (φ b) = f₁.comp (φ false) :=
      Bool.rec rfl hcomm.w.symm
    have hlift (b : Bool) : (Monoid.PushoutI.lift f (f₁.comp (φ false)) hf).comp
        (Monoid.PushoutI.of b) = f b :=
      MonoidHom.ext (Monoid.PushoutI.lift_of f _ hf)
    exact ⟨Monoid.PushoutI.lift f (f₁.comp (φ false)) hf, ⟨hlift false, hlift true⟩,
      fun Ψ ⟨hΨ₁, hΨ₂⟩ ↦ Monoid.PushoutI.hom_ext_nonempty
        (Bool.rec (hΨ₁.trans (hlift false).symm) (hΨ₂.trans (hlift true).symm))⟩

end PushoutISquare

section AmalgamationRel

universe w

variable {G₀ G₁ G₂ : Type*} [Group G₀] [Group G₁] [Group G₂]

/-- Binary amalgamation relator subgroup $R(i_1, i_2) \trianglelefteq G_1 * G_2$ inside the free
product `Monoid.Coprod`, defined as the normal closure of
$\{\mathrm{inl}(i_1(x))\, \mathrm{inr}(i_2(x))^{-1} \mid x \in G_0\}$. -/
def amalgamationRel (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) : Subgroup (G₁ ∗ G₂) :=
  Subgroup.normalClosure
    (Set.range fun x : G₀ ↦ Monoid.Coprod.inl (i₁ x) * (Monoid.Coprod.inr (i₂ x))⁻¹)

/-- Definitional unfolding of `Group.amalgamationRel`. -/
lemma amalgamationRel_def (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) :
    amalgamationRel i₁ i₂ =
      Subgroup.normalClosure
        (Set.range fun x : G₀ ↦ Monoid.Coprod.inl (i₁ x) * (Monoid.Coprod.inr (i₂ x))⁻¹) :=
  rfl

/-- The binary amalgamation relator subgroup `Group.amalgamationRel` is normal in $G_1 * G_2$. -/
instance instNormalAmalgamationRel (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) :
    (amalgamationRel i₁ i₂).Normal :=
  Subgroup.normalClosure_normal

/-- Every elementary amalgamation relator $\mathrm{inl}(i_1(x))\, \mathrm{inr}(i_2(x))^{-1}$ belongs
to `Group.amalgamationRel i₁ i₂`. -/
theorem mul_inv_mem_amalgamationRel (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) (x : G₀) :
    Monoid.Coprod.inl (i₁ x) * (Monoid.Coprod.inr (i₂ x))⁻¹ ∈ amalgamationRel i₁ i₂ :=
  Subgroup.subset_normalClosure ⟨x, rfl⟩

/-- The amalgamation relator subgroup $R(i_1, i_2)$ is contained in the kernel of the free-product
homomorphism `Monoid.Coprod.lift f₁ f₂` if and only if $(i_1, i_2, f_1, f_2)$ is a commuting
square. -/
@[simp, grind =]
theorem amalgamationRel_le_ker_iff {K : Type*} [Group K]
    (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) (f₁ : G₁ →* K) (f₂ : G₂ →* K) :
    amalgamationRel i₁ i₂ ≤ (Monoid.Coprod.lift f₁ f₂).ker ↔
      i₁.IsCommutingSquare i₂ f₁ f₂ := by
  rw [amalgamationRel_def, ← Subgroup.normalClosure_subset_iff, Set.range_subset_iff,
    MonoidHom.isCommutingSquare_iff_forall]
  refine forall_congr' fun x ↦ ?_
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv,
    Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr, mul_inv_eq_one]

/-- Quotienting the free product $G_1 * G_2$ by `Group.amalgamationRel i₁ i₂` yields a universal
pushout square of groups along `QuotientGroup.mk'` composed with `inl` and `inr`. -/
theorem isPushoutSquare_quotient_amalgamationRel (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) :
    IsPushoutSquare.{w} i₁ i₂
      ((QuotientGroup.mk' (amalgamationRel i₁ i₂)).comp Monoid.Coprod.inl)
      ((QuotientGroup.mk' (amalgamationRel i₁ i₂)).comp Monoid.Coprod.inr) := by
  let R := amalgamationRel i₁ i₂
  let q := QuotientGroup.mk' R
  have hqlift : Monoid.Coprod.lift (q.comp Monoid.Coprod.inl) (q.comp Monoid.Coprod.inr) = q :=
    (Monoid.Coprod.comp_lift q Monoid.Coprod.inl Monoid.Coprod.inr).symm.trans
      (by rw [Monoid.Coprod.lift_inl_inr, MonoidHom.comp_id])
  have hcomm : i₁.IsCommutingSquare i₂ (q.comp Monoid.Coprod.inl) (q.comp Monoid.Coprod.inr) := by
    rw [← amalgamationRel_le_ker_iff, hqlift, QuotientGroup.ker_mk']
  rw [isPushoutSquare_iff]
  refine ⟨hcomm, fun {K} _ f₁ f₂ hf ↦ ?_⟩
  have hle : R ≤ (Monoid.Coprod.lift f₁ f₂).ker :=
    (amalgamationRel_le_ker_iff i₁ i₂ f₁ f₂).mpr hf
  let Φ : (G₁ ∗ G₂) ⧸ R →* K := QuotientGroup.lift R (Monoid.Coprod.lift f₁ f₂) hle
  have hΦq : Φ.comp q = Monoid.Coprod.lift f₁ f₂ := QuotientGroup.lift_comp_mk' R _ hle
  have hΦ₁ : Φ.comp (q.comp Monoid.Coprod.inl) = f₁ := by
    rw [← MonoidHom.comp_assoc, hΦq, Monoid.Coprod.lift_comp_inl]
  have hΦ₂ : Φ.comp (q.comp Monoid.Coprod.inr) = f₂ := by
    rw [← MonoidHom.comp_assoc, hΦq, Monoid.Coprod.lift_comp_inr]
  refine ⟨Φ, ⟨hΦ₁, hΦ₂⟩, fun Ψ ⟨hΨ₁, hΨ₂⟩ ↦ ?_⟩
  apply QuotientGroup.monoidHom_ext
  apply Monoid.Coprod.hom_ext
  · rw [MonoidHom.comp_assoc, hΨ₁, ← hΦ₁, ← MonoidHom.comp_assoc]
  · rw [MonoidHom.comp_assoc, hΨ₂, ← hΦ₂, ← MonoidHom.comp_assoc]

end AmalgamationRel

section CoprodPresentation

universe u u₁ u₂

/-- For any universal pushout square of groups $(i_1, i_2, j_1, j_2)$ into $G$, the induced
free-product homomorphism `Monoid.Coprod.lift j₁ j₂ : G₁ ∗ G₂ →* G` is surjective. -/
theorem IsPushoutSquare.surjective_coprodLift {G₀ G₁ G₂ : Type*} {G : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) :
    Function.Surjective (Monoid.Coprod.lift j₁ j₂) := by
  rw [← MonoidHom.range_eq_top, Monoid.Coprod.range_lift]
  exact h.sup_range_eq_top

/-- For any universal pushout square of groups $(i_1, i_2, j_1, j_2)$, the kernel of the induced
free-product homomorphism `Monoid.Coprod.lift j₁ j₂` equals `Group.amalgamationRel i₁ i₂`. -/
theorem IsPushoutSquare.ker_coprodLift_eq_amalgamationRel {G₀ G : Type*}
    {G₁ : Type u₁} {G₂ : Type u₂} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{max u₁ u₂} i₁ i₂ j₁ j₂) :
    (Monoid.Coprod.lift j₁ j₂).ker = amalgamationRel i₁ i₂ := by
  apply le_antisymm
  · let q := QuotientGroup.mk' (amalgamationRel i₁ i₂)
    have hcomm := (isPushoutSquare_quotient_amalgamationRel.{0} i₁ i₂).isCommutingSquare
    let Φ := h.desc (q.comp Monoid.Coprod.inl) (q.comp Monoid.Coprod.inr) hcomm
    have hcomp : Φ.comp (Monoid.Coprod.lift j₁ j₂) = q :=
      Monoid.Coprod.hom_ext
        (by rw [MonoidHom.comp_assoc, Monoid.Coprod.lift_comp_inl, h.desc_comp_left])
        (by rw [MonoidHom.comp_assoc, Monoid.Coprod.lift_comp_inr, h.desc_comp_right])
    intro w hw
    rw [MonoidHom.mem_ker] at hw
    have hqw : w ∈ q.ker := by rw [MonoidHom.mem_ker, ← hcomp, MonoidHom.comp_apply, hw, map_one]
    rwa [QuotientGroup.ker_mk'] at hqw
  · exact (amalgamationRel_le_ker_iff i₁ i₂ j₁ j₂).mpr h.isCommutingSquare

section CoprodQuotientEquiv

variable {G₀ : Type*} {G₁ G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
  {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}

/-- Canonical group isomorphism `(G₁ ∗ G₂) ⧸ amalgamationRel i₁ i₂ ≃* G` presenting the apex $G$ of
any universal pushout square of groups as the quotient of the free product $G_1 * G_2$ by the
amalgamation relator subgroup. -/
noncomputable def IsPushoutSquare.coprodQuotientMulEquiv (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) :
    (G₁ ∗ G₂) ⧸ amalgamationRel i₁ i₂ ≃* G :=
  QuotientGroup.liftEquiv (amalgamationRel i₁ i₂)
    h.surjective_coprodLift h.ker_coprodLift_eq_amalgamationRel.symm

/-- Definitional unfolding of `Group.IsPushoutSquare.coprodQuotientMulEquiv`. -/
lemma IsPushoutSquare.coprodQuotientMulEquiv_def (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) :
    h.coprodQuotientMulEquiv =
      QuotientGroup.liftEquiv (amalgamationRel i₁ i₂)
        h.surjective_coprodLift h.ker_coprodLift_eq_amalgamationRel.symm :=
  rfl

/-- Evaluation of `Group.IsPushoutSquare.coprodQuotientMulEquiv` on the coset of a free-product
word `w : G₁ ∗ G₂`. -/
@[simp, grind =]
theorem IsPushoutSquare.coprodQuotientMulEquiv_apply_mk
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (w : G₁ ∗ G₂) :
    h.coprodQuotientMulEquiv (QuotientGroup.mk w) = Monoid.Coprod.lift j₁ j₂ w :=
  rfl

/-- Evaluation of `h.coprodQuotientMulEquiv.symm` on an element `j₁ x` from the left factor. -/
@[simp, grind =]
theorem IsPushoutSquare.coprodQuotientMulEquiv_symm_apply_left
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (x : G₁) :
    h.coprodQuotientMulEquiv.symm (j₁ x) = QuotientGroup.mk (Monoid.Coprod.inl x) := by
  apply h.coprodQuotientMulEquiv.injective
  rw [MulEquiv.apply_symm_apply, coprodQuotientMulEquiv_apply_mk, Monoid.Coprod.lift_apply_inl]

/-- Evaluation of `h.coprodQuotientMulEquiv.symm` on an element `j₂ y` from the right factor. -/
@[simp, grind =]
theorem IsPushoutSquare.coprodQuotientMulEquiv_symm_apply_right
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (y : G₂) :
    h.coprodQuotientMulEquiv.symm (j₂ y) = QuotientGroup.mk (Monoid.Coprod.inr y) := by
  apply h.coprodQuotientMulEquiv.injective
  rw [MulEquiv.apply_symm_apply, coprodQuotientMulEquiv_apply_mk, Monoid.Coprod.lift_apply_inr]

end CoprodQuotientEquiv

end CoprodPresentation

section BoolRecInstance

universe u

/-- Canonical group structure on a `Bool`-indexed pair of groups `Bool.rec G₁ G₂`. -/
@[instance_reducible, instance]
def instGroupBoolRec {G₁ G₂ : Type u} [Group G₁] [Group G₂] (b : Bool) :
    Group (Bool.rec (motive := fun _ ↦ Type u) G₁ G₂ b) :=
  Bool.rec (motive := fun b ↦ Group (Bool.rec (motive := fun _ ↦ Type u) G₁ G₂ b))
    ‹Group G₁› ‹Group G₂› b

end BoolRecInstance

section InjectivityAndIntersection

universe u u₀ u₁ u₂

private lemma exists_desc_pushoutI_ulift_aux {H₀ G₁' G₂' : Type u} {G₀ G₁ G₂ G : Type*}
    [Group H₀] [Group G₁'] [Group G₂'] [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    (e₀ : H₀ ≃* G₀) (e₁ : G₁' ≃* G₁) (e₂ : G₂' ≃* G₂) :
    ∃ (K : Type u) (_ : Group K) (f₁ : G₁ →* K) (f₂ : G₂ →* K) (Φ : G →* K),
      Function.Injective f₁ ∧ Function.Injective f₂ ∧ Φ.comp j₁ = f₁ ∧ Φ.comp j₂ = f₂ := by
  have hφ : ∀ b : Bool,
      Function.Injective
        (Bool.rec (motive := fun b ↦ H₀ →* Bool.rec G₁' G₂' b)
          ((e₁.symm : G₁ →* G₁').comp (i₁.comp (e₀ : H₀ →* G₀)))
          ((e₂.symm : G₂ →* G₂').comp (i₂.comp (e₀ : H₀ →* G₀))) b) :=
    Bool.rec (e₁.symm.injective.comp (hi₁.comp e₀.injective))
      (e₂.symm.injective.comp (hi₂.comp e₀.injective))
  let f₁ := (Monoid.PushoutI.of (G := Bool.rec G₁' G₂')
    (φ := Bool.rec (motive := fun b ↦ H₀ →* Bool.rec G₁' G₂' b)
      ((e₁.symm : G₁ →* G₁').comp (i₁.comp (e₀ : H₀ →* G₀)))
      ((e₂.symm : G₂ →* G₂').comp (i₂.comp (e₀ : H₀ →* G₀)))) false).comp (e₁.symm : G₁ →* G₁')
  let f₂ := (Monoid.PushoutI.of (G := Bool.rec G₁' G₂')
    (φ := Bool.rec (motive := fun b ↦ H₀ →* Bool.rec G₁' G₂' b)
      ((e₁.symm : G₁ →* G₁').comp (i₁.comp (e₀ : H₀ →* G₀)))
      ((e₂.symm : G₂ →* G₂').comp (i₂.comp (e₀ : H₀ →* G₀)))) true).comp (e₂.symm : G₂ →* G₂')
  have hf : i₁.IsCommutingSquare i₂ f₁ f₂ := by
    rw [MonoidHom.isCommutingSquare_iff_forall]
    intro x
    have hb₀ := Monoid.PushoutI.of_apply_eq_base (G := Bool.rec G₁' G₂')
      (Bool.rec (motive := fun b ↦ H₀ →* Bool.rec G₁' G₂' b)
        ((e₁.symm : G₁ →* G₁').comp (i₁.comp (e₀ : H₀ →* G₀)))
        ((e₂.symm : G₂ →* G₂').comp (i₂.comp (e₀ : H₀ →* G₀)))) false (e₀.symm x)
    have hb₁ := Monoid.PushoutI.of_apply_eq_base (G := Bool.rec G₁' G₂')
      (Bool.rec (motive := fun b ↦ H₀ →* Bool.rec G₁' G₂' b)
        ((e₁.symm : G₁ →* G₁').comp (i₁.comp (e₀ : H₀ →* G₀)))
        ((e₂.symm : G₂ →* G₂').comp (i₂.comp (e₀ : H₀ →* G₀)))) true (e₀.symm x)
    have heq := hb₀.trans hb₁.symm
    change f₁ (i₁ (e₀ (e₀.symm x))) = f₂ (i₂ (e₀ (e₀.symm x))) at heq
    rwa [e₀.apply_symm_apply] at heq
  exact ⟨_, inferInstance, f₁, f₂, h.desc f₁ f₂ hf,
    (Monoid.PushoutI.of_injective (G := Bool.rec G₁' G₂') hφ false).comp e₁.symm.injective,
    (Monoid.PushoutI.of_injective (G := Bool.rec G₁' G₂') hφ true).comp e₂.symm.injective,
    h.desc_comp_left f₁ f₂ hf, h.desc_comp_right f₁ f₂ hf⟩

/-- Schreier left-factor injectivity for universal pushout squares of groups: if both span maps
$i_1 : G_0 \to^* G_1$ and $i_2 : G_0 \to^* G_2$ are injective, then $j_1 : G_1 \to^* G$ is
injective. -/
theorem IsPushoutSquare.injective_left {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂} {G : Type*}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{max u₀ (max u₁ u₂)} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂) :
    Function.Injective j₁ := by
  obtain ⟨_, _, f₁, _, Φ, hf₁, _, hΦ₁, _⟩ :=
    exists_desc_pushoutI_ulift_aux h hi₁ hi₂
      (MulEquiv.ulift : ULift.{max u₁ u₂} G₀ ≃* G₀)
      (MulEquiv.ulift : ULift.{max u₀ u₂} G₁ ≃* G₁)
      (MulEquiv.ulift : ULift.{max u₀ u₁} G₂ ≃* G₂)
  exact Function.Injective.of_comp (f := Φ) (by simpa only [← MonoidHom.coe_comp, hΦ₁] using hf₁)

/-- Schreier right-factor injectivity for universal pushout squares of groups: if both span maps
$i_1 : G_0 \to^* G_1$ and $i_2 : G_0 \to^* G_2$ are injective, then $j_2 : G_2 \to^* G$ is
injective. -/
theorem IsPushoutSquare.injective_right {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂} {G : Type*}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{max u₀ (max u₁ u₂)} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂) :
    Function.Injective j₂ := by
  obtain ⟨_, _, _, f₂, Φ, _, hf₂, _, hΦ₂⟩ :=
    exists_desc_pushoutI_ulift_aux h hi₁ hi₂
      (MulEquiv.ulift : ULift.{max u₁ u₂} G₀ ≃* G₀)
      (MulEquiv.ulift : ULift.{max u₀ u₂} G₁ ≃* G₁)
      (MulEquiv.ulift : ULift.{max u₀ u₁} G₂ ≃* G₂)
  exact Function.Injective.of_comp (f := Φ) (by simpa only [← MonoidHom.coe_comp, hΦ₂] using hf₂)

private lemma inf_range_pushoutI_aux {H₀ G₁ G₂ G : Type u}
    [Group H₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : H₀ →* G₁} {i₂ : H₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂) :
    j₁.range ⊓ j₂.range = (j₁.comp i₁).range := by
  have hφ : ∀ b : Bool,
      Function.Injective (Bool.rec (motive := fun b ↦ H₀ →* Bool.rec G₁ G₂ b) i₁ i₂ b) :=
    Bool.rec hi₁ hi₂
  have hp := isPushoutSquare_pushoutI.{u} (G := Bool.rec G₁ G₂)
    (Bool.rec (motive := fun b ↦ H₀ →* Bool.rec G₁ G₂ b) i₁ i₂)
  let θ := hp.mulEquiv h
  have hinf := congrArg (Subgroup.map (θ : _ →* G))
    (Monoid.PushoutI.inf_of_range_eq_base_range (G := Bool.rec G₁ G₂) hφ Bool.false_ne_true)
  have hmap := Subgroup.map_inf_eq
    (Monoid.PushoutI.of (G := Bool.rec G₁ G₂)
      (φ := Bool.rec (motive := fun b ↦ H₀ →* Bool.rec G₁ G₂ b) i₁ i₂) false).range
    (Monoid.PushoutI.of (G := Bool.rec G₁ G₂)
      (φ := Bool.rec (motive := fun b ↦ H₀ →* Bool.rec G₁ G₂ b) i₁ i₂) true).range
    (θ : _ →* G) θ.injective
  rw [hmap, MonoidHom.map_range, MonoidHom.map_range,
    MonoidHom.map_range, hp.mulEquiv_comp_left h, hp.mulEquiv_comp_right h,
    ← Monoid.PushoutI.of_comp_eq_base (G := Bool.rec G₁ G₂)
      (φ := Bool.rec (motive := fun b ↦ H₀ →* Bool.rec G₁ G₂ b) i₁ i₂) false,
    ← MonoidHom.comp_assoc, hp.mulEquiv_comp_left h] at hinf
  exact hinf

/-- Subgroup intersection theorem for injective group spans: if $i_1 : G_0 \to^* G_1$ and
$i_2 : G_0 \to^* G_2$ are injective, then in any universal pushout square $(i_1, i_2, j_1, j_2)$
the factor images intersect precisely along the amalgamated base image
$(j_1 \circ i_1).\mathrm{range}$. -/
theorem IsPushoutSquare.inf_range_eq_range_comp {G₀ : Type*} {G₁ G₂ G : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂) :
    j₁.range ⊓ j₂.range = (j₁.comp i₁).range := by
  let H₀ := i₁.range
  let i₁' : H₀ →* G₁ := H₀.subtype
  let e₀ : G₀ ≃* H₀ := MonoidHom.ofInjective hi₁
  let i₂' : H₀ →* G₂ := i₂.comp (e₀.symm : H₀ →* G₀)
  have h' : IsPushoutSquare.{u} i₁' i₂' j₁ j₂ := by
    refine h.of_mulEquiv (e₀ := e₀) (e₁ := MulEquiv.refl G₁) (e₂ := MulEquiv.refl G₂)
      (e := MulEquiv.refl G) ?_ ?_ rfl rfl
    · ext x; rfl
    · ext x
      exact (congrArg i₂ (e₀.symm_apply_apply x)).symm
  have hinf := inf_range_pushoutI_aux h' H₀.subtype_injective (hi₂.comp e₀.symm.injective)
  have hrange : (j₁.comp i₁').range = (j₁.comp i₁).range := by
    ext g
    simp only [MonoidHom.mem_range, MonoidHom.comp_apply]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨e₀.symm y, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨e₀ x, hx⟩⟩
    have hy' : i₁ (e₀.symm y) = i₁' y := congrArg i₁' (e₀.apply_symm_apply y)
    rw [hy', hy]
  exact hinf.trans hrange

end InjectivityAndIntersection

section DehnTwist

universe u

variable {G₀ G₁ G₂ : Type*} {G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]

private lemma isCommutingSquare_conj_centralizer {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (hc : i₁.IsCommutingSquare i₂ j₁ j₂)
    (z : Subgroup.centralizer (Set.range i₂)) :
    i₁.IsCommutingSquare i₂ j₁ (j₂.comp (MulAut.conj (z : G₂)).toMonoidHom) := by
  rw [MonoidHom.isCommutingSquare_iff_forall]
  intro x
  have hz : i₂ x * (z : G₂) = (z : G₂) * i₂ x :=
    Subgroup.mem_centralizer_iff.mp z.property (i₂ x) ⟨x, rfl⟩
  have hconj : (MulAut.conj (z : G₂)) (i₂ x) = i₂ x := by
    rw [MulAut.conj_apply, ← hz, mul_inv_cancel_right]
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hconj]
  exact hc.apply_eq x

private lemma desc_conj_comp {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (z w : Subgroup.centralizer (Set.range i₂)) :
    (h.desc j₁ (j₂.comp (MulAut.conj (z : G₂)).toMonoidHom)
        (isCommutingSquare_conj_centralizer h.isCommutingSquare z)).comp
      (h.desc j₁ (j₂.comp (MulAut.conj (w : G₂)).toMonoidHom)
        (isCommutingSquare_conj_centralizer h.isCommutingSquare w)) =
      h.desc j₁ (j₂.comp (MulAut.conj ((z * w : Subgroup.centralizer (Set.range i₂)) :
          G₂)).toMonoidHom)
        (isCommutingSquare_conj_centralizer h.isCommutingSquare (z * w)) := by
  refine h.hom_ext_target ?_ ?_
  · rw [MonoidHom.comp_assoc, h.desc_comp_left, h.desc_comp_left, h.desc_comp_left]
  · ext y
    simp only [MonoidHom.comp_apply, h.desc_apply_right, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, MulAut.mul_apply, map_mul, map_inv, Subgroup.coe_mul, mul_inv_rev,
      mul_assoc]

private lemma desc_conj_one {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) :
    h.desc j₁ (j₂.comp (MulAut.conj ((1 : Subgroup.centralizer (Set.range i₂)) : G₂)).toMonoidHom)
      (isCommutingSquare_conj_centralizer h.isCommutingSquare 1) = MonoidHom.id G := by
  refine h.hom_ext_target ?_ ?_
  · rw [h.desc_comp_left, MonoidHom.id_comp]
  · ext y
    simp only [MonoidHom.comp_apply, h.desc_apply_right, Subgroup.coe_one, map_one,
      MulEquiv.coe_toMonoidHom, MulAut.one_apply, MonoidHom.id_apply]

/-- Dehn twist automorphism $\tau_z \in \mathrm{Aut}(G)$ of the apex of a universal pushout square
$(i_1, i_2, j_1, j_2)$ along an element $z \in C_{G_2}(\mathrm{im}(i_2))$, fixing $j_1(x)$ for all
$x \in G_1$ and sending $j_2(y) \mapsto j_2(z)\, j_2(y)\, j_2(z)^{-1}$ for all $y \in G_2$. -/
noncomputable def IsPushoutSquare.dehnTwist {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (z : Subgroup.centralizer (Set.range i₂)) : MulAut G :=
  MonoidHom.toMulEquiv
    (h.desc j₁ (j₂.comp (MulAut.conj (z : G₂)).toMonoidHom) (by
      rw [MonoidHom.isCommutingSquare_iff_forall]; intro x
      have hz := Subgroup.mem_centralizer_iff.mp z.property (i₂ x) ⟨x, rfl⟩
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hz,
        mul_inv_cancel_right] using h.isCommutingSquare.apply_eq x))
    (h.desc j₁
      (j₂.comp (MulAut.conj ((z⁻¹ : Subgroup.centralizer (Set.range i₂)) : G₂)).toMonoidHom) (by
      rw [MonoidHom.isCommutingSquare_iff_forall]; intro x
      have hz := Subgroup.mem_centralizer_iff.mp z⁻¹.property (i₂ x) ⟨x, rfl⟩
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hz,
        mul_inv_cancel_right] using h.isCommutingSquare.apply_eq x))
    (by rw [desc_conj_comp, inv_mul_cancel, desc_conj_one])
    (by rw [desc_conj_comp, mul_inv_cancel, desc_conj_one])

/-- Definitional unfolding of the underlying monoid homomorphism of
`Group.IsPushoutSquare.dehnTwist`. -/
lemma IsPushoutSquare.dehnTwist_def {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (z : Subgroup.centralizer (Set.range i₂)) :
    (h.dehnTwist z).toMonoidHom =
      h.desc j₁ (j₂.comp (MulAut.conj (z : G₂)).toMonoidHom) (by
        rw [MonoidHom.isCommutingSquare_iff_forall]; intro x
        have hz := Subgroup.mem_centralizer_iff.mp z.property (i₂ x) ⟨x, rfl⟩
        simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hz,
          mul_inv_cancel_right] using h.isCommutingSquare.apply_eq x) :=
  rfl

/-- The Dehn twist `h.dehnTwist z` fixes every element `j₁ x` coming from the left factor $G_1$. -/
@[simp, grind =]
theorem IsPushoutSquare.dehnTwist_apply_left {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (z : Subgroup.centralizer (Set.range i₂)) (x : G₁) :
    h.dehnTwist z (j₁ x) = j₁ x := by
  change (h.dehnTwist z).toMonoidHom (j₁ x) = j₁ x
  rw [h.dehnTwist_def, h.desc_apply_left]

/-- The Dehn twist `h.dehnTwist z` conjugates every element `j₂ y` coming from the right factor
$G_2$ by `j₂ z`. -/
@[simp, grind =]
theorem IsPushoutSquare.dehnTwist_apply_right {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (z : Subgroup.centralizer (Set.range i₂)) (y : G₂) :
    h.dehnTwist z (j₂ y) = j₂ z * j₂ y * (j₂ z)⁻¹ := by
  change (h.dehnTwist z).toMonoidHom (j₂ y) = j₂ z * j₂ y * (j₂ z)⁻¹
  rw [h.dehnTwist_def, h.desc_apply_right]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv]

/-- Uniqueness characterization of `Group.IsPushoutSquare.dehnTwist`: any automorphism
$\tau \in \mathrm{Aut}(G)$ fixing $j_1(x)$ for all $x \in G_1$ and sending $j_2(y) \mapsto
j_2(z)\, j_2(y)\, j_2(z)^{-1}$ for all $y \in G_2$ equals `h.dehnTwist z`. -/
theorem IsPushoutSquare.eq_dehnTwist_of_apply {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    {z : Subgroup.centralizer (Set.range i₂)} {τ : MulAut G}
    (h₁ : ∀ x, τ (j₁ x) = j₁ x)
    (h₂ : ∀ y, τ (j₂ y) = j₂ z * j₂ y * (j₂ z)⁻¹) :
    τ = h.dehnTwist z := by
  apply MulEquiv.toMonoidHom_injective
  refine h.hom_ext ?_ ?_
  · ext x; exact (h₁ x).trans (h.dehnTwist_apply_left z x).symm
  · ext y; exact (h₂ y).trans (h.dehnTwist_apply_right z y).symm

/-- Existence and uniqueness of the Dehn twist automorphism $\tau_z \in \mathrm{Aut}(G)$ along any
centralizer element $z \in C_{G_2}(\mathrm{im}(i_2))$ on a universal pushout square of groups. -/
theorem IsPushoutSquare.existsUnique_dehnTwist {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (z : Subgroup.centralizer (Set.range i₂)) :
    ∃! τ : MulAut G,
      (∀ x, τ (j₁ x) = j₁ x) ∧ (∀ y, τ (j₂ y) = j₂ z * j₂ y * (j₂ z)⁻¹) :=
  ⟨h.dehnTwist z, ⟨h.dehnTwist_apply_left z, h.dehnTwist_apply_right z⟩,
    fun _ ⟨h₁, h₂⟩ ↦ h.eq_dehnTwist_of_apply h₁ h₂⟩

/-- The Dehn twist along $1 \in C_{G_2}(\mathrm{im}(i_2))$ is the trivial automorphism. -/
@[simp]
theorem IsPushoutSquare.dehnTwist_one {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) :
    h.dehnTwist 1 = 1 := by
  apply MulEquiv.toMonoidHom_injective
  rw [h.dehnTwist_def, desc_conj_one]
  rfl

/-- Multiplication of parameters in $C_{G_2}(\mathrm{im}(i_2))$ corresponds to composition of Dehn
twists in `MulAut G`. -/
@[simp]
theorem IsPushoutSquare.dehnTwist_mul {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (z w : Subgroup.centralizer (Set.range i₂)) :
    h.dehnTwist (z * w) = h.dehnTwist z * h.dehnTwist w := by
  apply MulEquiv.toMonoidHom_injective
  change (h.dehnTwist (z * w)).toMonoidHom =
    (h.dehnTwist z).toMonoidHom.comp (h.dehnTwist w).toMonoidHom
  rw [h.dehnTwist_def, h.dehnTwist_def, h.dehnTwist_def, desc_conj_comp]

/-- Inverting the centralizer parameter inverts the induced Dehn twist automorphism. -/
@[simp]
theorem IsPushoutSquare.dehnTwist_inv {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (z : Subgroup.centralizer (Set.range i₂)) :
    h.dehnTwist z⁻¹ = (h.dehnTwist z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← h.dehnTwist_mul, inv_mul_cancel, h.dehnTwist_one]

/-- Group homomorphism $C_{G_2}(\mathrm{im}(i_2)) \to^* \mathrm{Aut}(G)$ sending each centralizer
parameter $z$ to its Dehn twist automorphism `h.dehnTwist z`. -/
noncomputable def IsPushoutSquare.dehnTwistHom {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) :
    Subgroup.centralizer (Set.range i₂) →* MulAut G where
  toFun := h.dehnTwist
  map_one' := h.dehnTwist_one
  map_mul' := h.dehnTwist_mul

/-- Evaluation of `Group.IsPushoutSquare.dehnTwistHom` at a centralizer parameter $z$. -/
@[simp]
theorem IsPushoutSquare.dehnTwistHom_apply {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (z : Subgroup.centralizer (Set.range i₂)) :
    h.dehnTwistHom z = h.dehnTwist z :=
  rfl

end DehnTwist

section DehnTwistBridge

universe u

/-- The canonical apex isomorphism from `Monoid.PushoutI (Bool.rec i₁ i₂)` to $G$ intertwines
`Monoid.PushoutI.dehnTwist` with `Group.IsPushoutSquare.dehnTwist`. -/
theorem IsPushoutSquare.mulEquiv_pushoutI_dehnTwist {G₀ G₁ G₂ G : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (z : Subgroup.centralizer (Set.range i₂))
    (w : Monoid.PushoutI (Bool.rec (motive := fun b ↦ G₀ →* Bool.rec G₁ G₂ b) i₁ i₂)) :
    ((isPushoutSquare_pushoutI (G := Bool.rec G₁ G₂) (Bool.rec i₁ i₂)).mulEquiv h)
        (Monoid.PushoutI.dehnTwist (G := Bool.rec G₁ G₂) (Bool.rec i₁ i₂) z w) =
      h.dehnTwist z
        (((isPushoutSquare_pushoutI (G := Bool.rec G₁ G₂) (Bool.rec i₁ i₂)).mulEquiv h) w) := by
  have hp := isPushoutSquare_pushoutI.{u} (G := Bool.rec G₁ G₂)
    (Bool.rec (motive := fun b ↦ G₀ →* Bool.rec G₁ G₂ b) i₁ i₂)
  have hhom : ((hp.mulEquiv h) : _ →* G).comp
      (Monoid.PushoutI.dehnTwist (G := Bool.rec G₁ G₂)
        (Bool.rec (motive := fun b ↦ G₀ →* Bool.rec G₁ G₂ b) i₁ i₂) z).toMonoidHom =
      (h.dehnTwist z).toMonoidHom.comp ((hp.mulEquiv h) : _ →* G) := by
    apply Monoid.PushoutI.hom_ext_nonempty (G := Bool.rec G₁ G₂); intro b; cases b
    · ext x
      change (hp.mulEquiv h) (Monoid.PushoutI.dehnTwist (G := Bool.rec G₁ G₂)
        (Bool.rec (motive := fun b ↦ G₀ →* Bool.rec G₁ G₂ b) i₁ i₂) z
        (Monoid.PushoutI.of (G := Bool.rec G₁ G₂) false x)) =
        h.dehnTwist z ((hp.mulEquiv h) (Monoid.PushoutI.of (G := Bool.rec G₁ G₂) false x))
      rw [Monoid.PushoutI.dehnTwist_of_false, hp.mulEquiv_apply_left h, h.dehnTwist_apply_left]
    · ext y
      change (hp.mulEquiv h) (Monoid.PushoutI.dehnTwist (G := Bool.rec G₁ G₂)
        (Bool.rec (motive := fun b ↦ G₀ →* Bool.rec G₁ G₂ b) i₁ i₂) z
        (Monoid.PushoutI.of (G := Bool.rec G₁ G₂) true y)) =
        h.dehnTwist z ((hp.mulEquiv h) (Monoid.PushoutI.of (G := Bool.rec G₁ G₂) true y))
      rw [Monoid.PushoutI.dehnTwist_of_true, map_mul, map_mul, map_inv,
        hp.mulEquiv_apply_right h, hp.mulEquiv_apply_right h, h.dehnTwist_apply_right]
  exact DFunLike.congr_fun hhom w

end DehnTwistBridge

end Group

section KleinBottleAmalgam

universe w

private lemma zpowersHom_swap_comp_powTwo {n : ℕ} (i j : Fin n) :
    (zpowersHom (Equiv.Perm (Fin n)) (Equiv.swap i j)).comp
      (powMonoidHom (α := Multiplicative ℤ) 2) = 1 := by
  ext x
  rw [MonoidHom.comp_apply, powMonoidHom_apply, map_pow, zpowersHom_apply, sq, ← zpow_add,
    ← two_mul, zpow_mul, zpow_two, Equiv.swap_mul_self, one_zpow, MonoidHom.one_apply]

private lemma comp_powTwo_eq_powTwo_comp {M N : Type*} [CommMonoid M] [CommMonoid N]
    (f : M →* N) :
    f.comp (powMonoidHom 2) = (powMonoidHom 2).comp f :=
  MonoidHom.ext fun x ↦ map_pow f x 2

private lemma not_commute_powTwo_int :
    ¬ Commute
      (Monoid.PushoutI.of (φ := fun _ : Bool ↦ powMonoidHom (α := Multiplicative ℤ) 2) false
        (Multiplicative.ofAdd 1))
      (Monoid.PushoutI.of (φ := fun _ : Bool ↦ powMonoidHom (α := Multiplicative ℤ) 2) true
        (Multiplicative.ofAdd 1)) := by
  let f : Bool → Multiplicative ℤ →* Equiv.Perm (Fin 3) :=
    Bool.rec (zpowersHom _ (Equiv.swap 0 1)) (zpowersHom _ (Equiv.swap 1 2))
  have hf : ∀ b : Bool, (f b).comp (powMonoidHom (α := Multiplicative ℤ) 2) = 1 :=
    Bool.rec (zpowersHom_swap_comp_powTwo 0 1) (zpowersHom_swap_comp_powTwo 1 2)
  let ρ := Monoid.PushoutI.lift (φ := fun _ : Bool ↦ powMonoidHom 2) f 1 hf
  intro hcomm
  have hρ : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 =
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by
    simpa only [map_mul, ρ, Monoid.PushoutI.lift_of, f, zpowersHom_apply, toAdd_ofAdd,
      zpow_one] using congrArg ρ hcomm.eq
  exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hρ) (by decide)

/-- In the amalgamated free product $C *_C C$ of an infinite cyclic group $C = \langle t \rangle$
along its squaring homomorphism `powMonoidHom 2`, the images of the generator $t$ along the two
branches `false` and `true` do not commute. -/
theorem Monoid.PushoutI.not_commute_of_powTwo_of_zpowers_eq_top
    {C : Type*} [CommGroup C] [Infinite C] {t : C} (ht : Subgroup.zpowers t = ⊤) :
    ¬ Commute
      (Monoid.PushoutI.of (φ := fun _ : Bool ↦ powMonoidHom (α := C) 2) false t)
      (Monoid.PushoutI.of (φ := fun _ : Bool ↦ powMonoidHom (α := C) 2) true t) := by
  let e : Multiplicative ℤ ≃* C := intEquivOfZPowersEqTop t ht
  have he : e.symm t = Multiplicative.ofAdd 1 := intEquivOfZPowersEqTop_symm_self ht
  let E := Monoid.PushoutI.congr (φ := fun _ : Bool ↦ powMonoidHom (α := Multiplicative ℤ) 2)
    (φ' := fun _ : Bool ↦ powMonoidHom (α := C) 2) e (fun _ ↦ e)
    (fun _ ↦ comp_powTwo_eq_powTwo_comp (e : Multiplicative ℤ →* C))
  intro hcomm
  refine not_commute_powTwo_int ?_
  simpa only [MulEquiv.coe_toMonoidHom, E, Monoid.PushoutI.congr_symm_of, he]
    using hcomm.map E.symm.toMonoidHom

/-- For any infinite cyclic group $C = \langle t \rangle$, the amalgamated free product $C *_C C$
along the squaring homomorphism `powMonoidHom 2` is non-abelian. -/
theorem Monoid.PushoutI.exists_not_commute_powTwo_of_zpowers_eq_top
    {C : Type*} [CommGroup C] [Infinite C] {t : C} (ht : Subgroup.zpowers t = ⊤) :
    ∃ x y : Monoid.PushoutI (fun _ : Bool ↦ powMonoidHom (α := C) 2), ¬ Commute x y :=
  ⟨_, _, Monoid.PushoutI.not_commute_of_powTwo_of_zpowers_eq_top ht⟩

/-- For any infinite cyclic group $C = \langle t \rangle$, the amalgamated free product $C *_C C$
along the squaring homomorphism `powMonoidHom 2` is nontrivial. -/
theorem Monoid.PushoutI.nontrivial_powTwo_of_zpowers_eq_top
    {C : Type*} [CommGroup C] [Infinite C] {t : C} (ht : Subgroup.zpowers t = ⊤) :
    Nontrivial (Monoid.PushoutI (fun _ : Bool ↦ powMonoidHom (α := C) 2)) := by
  refine ⟨⟨1, Monoid.PushoutI.of (φ := fun _ : Bool ↦ powMonoidHom (α := C) 2) false t,
    fun h ↦ Monoid.PushoutI.not_commute_of_powTwo_of_zpowers_eq_top ht ?_⟩⟩
  rw [← h]
  exact Commute.one_left _

private lemma zpowers_ofAdd_one_eq_top :
    Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro x
  refine Subgroup.mem_zpowers_iff.mpr ⟨Multiplicative.toAdd x, ?_⟩
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- In the Klein bottle amalgamated free product $\mathbb{Z} *_{2\mathbb{Z}} \mathbb{Z}$ realized by
`Monoid.PushoutI` along the squaring span `powMonoidHom 2` on `Multiplicative ℤ`, the images of the
generator `Multiplicative.ofAdd 1` along the two branches do not commute. -/
theorem Monoid.PushoutI.not_commute_powTwo :
    ¬ Commute
      (Monoid.PushoutI.of (φ := fun _ : Bool ↦ powMonoidHom (α := Multiplicative ℤ) 2) false
        (Multiplicative.ofAdd 1))
      (Monoid.PushoutI.of (φ := fun _ : Bool ↦ powMonoidHom (α := Multiplicative ℤ) 2) true
        (Multiplicative.ofAdd 1)) :=
  Monoid.PushoutI.not_commute_of_powTwo_of_zpowers_eq_top zpowers_ofAdd_one_eq_top

/-- The Klein bottle amalgamated free product
`Monoid.PushoutI (fun _ : Bool ↦ powMonoidHom (α := Multiplicative ℤ) 2)` is nontrivial. -/
theorem Monoid.PushoutI.nontrivial_powTwo :
    Nontrivial (Monoid.PushoutI (fun _ : Bool ↦ powMonoidHom (α := Multiplicative ℤ) 2)) :=
  Monoid.PushoutI.nontrivial_powTwo_of_zpowers_eq_top zpowers_ofAdd_one_eq_top

/-- Non-vacuity witness: there exist four nontrivial groups carrying a universal pushout square
`Group.IsPushoutSquare.{0}` whose apex group is non-abelian ($\exists x, y \in G,\, \neg
\mathrm{Commute}\ x\ y$), realized by the Klein bottle squaring amalgam
$\mathbb{Z} *_{2\mathbb{Z}} \mathbb{Z}$. -/
theorem Group.exists_nontrivial_isPushoutSquare_noncomm :
    ∃ (G₀ G₁ G₂ G : Type) (_ : Group G₀) (_ : Group G₁) (_ : Group G₂) (_ : Group G)
      (_ : Nontrivial G₀) (_ : Nontrivial G₁) (_ : Nontrivial G₂) (_ : Nontrivial G)
      (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) (j₁ : G₁ →* G) (j₂ : G₂ →* G),
      Group.IsPushoutSquare.{0} i₁ i₂ j₁ j₂ ∧ ∃ x y : G, ¬ Commute x y := by
  have hZ : Nontrivial (Multiplicative ℤ) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  let φ : Bool → Multiplicative ℤ →* Multiplicative ℤ := fun _ ↦ powMonoidHom 2
  exact ⟨Multiplicative ℤ, Multiplicative ℤ, Multiplicative ℤ, Monoid.PushoutI φ,
    inferInstance, inferInstance, inferInstance, inferInstance,
    hZ, hZ, hZ, Monoid.PushoutI.nontrivial_powTwo,
    φ false, φ true, Monoid.PushoutI.of (φ := φ) false, Monoid.PushoutI.of (φ := φ) true,
    Group.isPushoutSquare_pushoutI φ,
    _, _, Monoid.PushoutI.not_commute_powTwo⟩

/-- On any commutative group $C$, the squaring span `powMonoidHom 2` and identity cocone
`MonoidHom.id C` form a commuting square. -/
theorem MonoidHom.isCommutingSquare_powTwo_id (C : Type*) [CommGroup C] :
    (powMonoidHom (α := C) 2).IsCommutingSquare
      (powMonoidHom 2) (MonoidHom.id C) (MonoidHom.id C) :=
  rfl

private lemma not_isPushoutSquare_powTwo_id_int :
    ¬ Group.IsPushoutSquare.{w}
        (powMonoidHom (α := Multiplicative ℤ) 2) (powMonoidHom 2)
        (MonoidHom.id (Multiplicative ℤ)) (MonoidHom.id (Multiplicative ℤ)) := by
  intro h
  let u : Equiv.Perm (Fin 3) ≃* ULift.{w} (Equiv.Perm (Fin 3)) := MulEquiv.ulift.symm
  let f₁ : Multiplicative ℤ →* ULift.{w} (Equiv.Perm (Fin 3)) :=
    u.toMonoidHom.comp (zpowersHom (Equiv.Perm (Fin 3)) (Equiv.swap 0 1))
  let f₂ : Multiplicative ℤ →* ULift.{w} (Equiv.Perm (Fin 3)) :=
    u.toMonoidHom.comp (zpowersHom (Equiv.Perm (Fin 3)) (Equiv.swap 1 2))
  have hcomm : (powMonoidHom (α := Multiplicative ℤ) 2).IsCommutingSquare
      (powMonoidHom 2) f₁ f₂ := by
    rw [MonoidHom.isCommutingSquare_iff]
    change u.toMonoidHom.comp
        ((zpowersHom (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)).comp (powMonoidHom 2)) =
      u.toMonoidHom.comp
        ((zpowersHom (Equiv.Perm (Fin 3)) (Equiv.swap 1 2)).comp (powMonoidHom 2))
    rw [zpowersHom_swap_comp_powTwo 0 1, zpowersHom_swap_comp_powTwo 1 2]
  obtain ⟨Φ, ⟨hΦ₁, hΦ₂⟩, -⟩ := h.existsUnique f₁ f₂ hcomm
  have hu : u (Equiv.swap (0 : Fin 3) 1) = u (Equiv.swap (1 : Fin 3) 2) := by
    simpa only [MonoidHom.comp_id, f₁, f₂, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      zpowersHom_apply, toAdd_ofAdd, zpow_one] using
      DFunLike.congr_fun (hΦ₁.symm.trans hΦ₂) (Multiplicative.ofAdd 1)
  exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) (u.injective hu)) (by decide)

/-- On any infinite cyclic group $C = \langle t \rangle$, the commuting square
`(powMonoidHom 2, powMonoidHom 2, id, id)` fails to be a universal pushout square of groups into
any target universe $w$. -/
theorem Group.not_isPushoutSquare_powTwo_id_of_zpowers_eq_top
    {C : Type*} [CommGroup C] [Infinite C] {t : C} (ht : Subgroup.zpowers t = ⊤) :
    ¬ Group.IsPushoutSquare.{w}
        (powMonoidHom (α := C) 2) (powMonoidHom 2)
        (MonoidHom.id C) (MonoidHom.id C) := by
  let e : Multiplicative ℤ ≃* C := intEquivOfZPowersEqTop t ht
  have he_sq : (e : Multiplicative ℤ →* C).comp (powMonoidHom 2) =
      (powMonoidHom 2).comp (e : Multiplicative ℤ →* C) :=
    comp_powTwo_eq_powTwo_comp (e : Multiplicative ℤ →* C)
  have he_id : (e : Multiplicative ℤ →* C).comp (MonoidHom.id (Multiplicative ℤ)) =
      (MonoidHom.id C).comp (e : Multiplicative ℤ →* C) :=
    (MonoidHom.comp_id _).trans (MonoidHom.id_comp _).symm
  rw [← Group.IsPushoutSquare.congr_iff he_sq he_sq he_id he_id]
  exact not_isPushoutSquare_powTwo_id_int

/-- On `Multiplicative ℤ`, the commuting square `(powMonoidHom 2, powMonoidHom 2, id, id)` fails to
be a universal pushout square of groups into any target universe $w$, because distinct reflections
in $\mathfrak{S}_3$ agree on squares without factoring through a single homomorphism out of
$\mathbb{Z}$. -/
theorem Group.not_isPushoutSquare_powTwo_id :
    ¬ Group.IsPushoutSquare.{w}
        (powMonoidHom (α := Multiplicative ℤ) 2) (powMonoidHom 2)
        (MonoidHom.id (Multiplicative ℤ)) (MonoidHom.id (Multiplicative ℤ)) :=
  Group.not_isPushoutSquare_powTwo_id_of_zpowers_eq_top zpowers_ofAdd_one_eq_top

/-- Non-tautology witness: there exists a nontrivial group carrying injective endomorphisms that
form a commuting square yet fail `Group.IsPushoutSquare.{0}`. -/
theorem Group.exists_nontrivial_not_isPushoutSquare :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (i₁ i₂ j₁ j₂ : G →* G),
      i₁.IsCommutingSquare i₂ j₁ j₂ ∧ ¬ Group.IsPushoutSquare.{0} i₁ i₂ j₁ j₂ :=
  ⟨Multiplicative ℤ, inferInstance,
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩,
    powMonoidHom 2, powMonoidHom 2, MonoidHom.id _, MonoidHom.id _,
    MonoidHom.isCommutingSquare_powTwo_id (Multiplicative ℤ),
    Group.not_isPushoutSquare_powTwo_id⟩

end KleinBottleAmalgam
