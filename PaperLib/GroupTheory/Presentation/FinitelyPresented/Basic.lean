module

public import Mathlib.GroupTheory.Presentation
public import TauCeti.GroupTheory.FinitelyPresentedGroup

/-!
# Normal-Closure Compactness, B. H. Neumann's Theorem, and Wall's Retract Theorem

This module develops the core structural criteria for finitely presented groups
(`Group.IsFinitelyPresented` and `AddGroup.IsFinitelyPresented`) and finitely normally generated
subgroups (`Subgroup.IsFinitelyNormallyGenerated` and `AddSubgroup.IsFinitelyNormallyGenerated`),
building on `Mathlib.GroupTheory.FinitelyPresentedGroup`, `Mathlib.GroupTheory.Presentation`, and
`TauCeti.GroupTheory.FinitelyPresentedGroup`:

1. **Compactness of normal closure**: membership in `Subgroup.normalClosure S` and finite normal
   generation of `Subgroup.normalClosure S` reduce to finite subsets `F ⊆ S`.
2. **Multiplicative--additive transport**: equivalence and typeclass transfer between
   `Group.IsFinitelyPresented (Multiplicative A)` and `AddGroup.IsFinitelyPresented A` (and
   dually for `Additive G`).
3. **B. H. Neumann's theorem (1937)**: building on
   `Group.IsFinitelyPresented.isFinitelyNormallyGenerated_ker` from
   `TauCeti.GroupTheory.FinitelyPresentedGroup`, for a finitely presented group `G`, *every*
   surjective homomorphism from a finitely generated group onto `G` has finitely normally generated
   kernel; in particular every presentation of `G` on finitely many generators admits a finite
   subset of relators with the same normal closure.
4. **Wall's retract theorem**: any group retract of a finitely presented group is finitely
   presented.

## Main declarations

* `Subgroup.mem_normalClosure_iff_exists_finite`,
  `Subgroup.isFinitelyNormallyGenerated_normalClosure_iff`,
  `Subgroup.IsFinitelyNormallyGenerated.sup`: finite-subset compactness of normal closures.
* `Group.isFinitelyPresented_multiplicative_iff`, `AddGroup.isFinitelyPresented_additive_iff`,
  `Group.IsFinitelyPresented.instMultiplicative`, `AddGroup.IsFinitelyPresented.instAdditive`:
  multiplicative--additive transport for `IsFinitelyPresented`.
* `Group.IsFinitelyPresented.fg`, `PresentedGroup.instFG`,
  `Group.IsFinitelyPresented.isFinitelyNormallyGenerated_ker_of_fg`,
  `Group.isFinitelyPresented_iff_fg_and_forall_ker`,
  `Group.Presentation.exists_finite_subset_rel`,
  `PresentedGroup.exists_finite_subset_normalClosure_eq`: B. H. Neumann's theorem.
* `MonoidHom.isFinitelyNormallyGenerated_ker_of_retract`,
  `Group.IsFinitelyPresented.of_retract`: Wall's retract theorem.
-/

public section

/-! ### 1. Compactness of Normal Closure -/

section NormalClosureCompactness

variable {G : Type*} [Group G]

/-- An element belongs to the normal closure of `S` if and only if it belongs to the normal
closure of a finite subset `F ⊆ S`. -/
@[to_additive /-- An element belongs to the additive normal closure of `S` if and only if it
belongs to the additive normal closure of a finite subset `F ⊆ S`. -/]
theorem Subgroup.mem_normalClosure_iff_exists_finite {S : Set G} {g : G} :
    g ∈ Subgroup.normalClosure S ↔
      ∃ F ⊆ S, F.Finite ∧ g ∈ Subgroup.normalClosure F := by
  constructor
  · intro hg
    let K : Subgroup G :=
      { carrier := {x : G | ∃ F ⊆ S, F.Finite ∧ x ∈ Subgroup.normalClosure F}
        one_mem' := ⟨∅, Set.empty_subset S, Set.finite_empty, one_mem _⟩
        mul_mem' := by
          rintro _ _ ⟨F₁, h₁, hf₁, hx⟩ ⟨F₂, h₂, hf₂, hy⟩
          exact ⟨F₁ ∪ F₂, Set.union_subset h₁ h₂, hf₁.union hf₂,
            mul_mem (Subgroup.normalClosure_mono Set.subset_union_left hx)
              (Subgroup.normalClosure_mono Set.subset_union_right hy)⟩
        inv_mem' := by rintro _ ⟨F, hF, hf, hx⟩; exact ⟨F, hF, hf, inv_mem hx⟩ }
    have : K.Normal := ⟨by
      rintro x ⟨F, hF, hf, hx⟩ a
      exact ⟨F, hF, hf, Subgroup.normalClosure_normal.conj_mem x hx a⟩⟩
    have hSK : S ⊆ K := fun s hs ↦
      ⟨{s}, Set.singleton_subset_iff.mpr hs, Set.finite_singleton s,
        Subgroup.subset_normalClosure (Set.mem_singleton s)⟩
    exact show g ∈ K from Subgroup.normalClosure_le_normal hSK hg
  · rintro ⟨F, hFS, -, hg⟩; exact Subgroup.normalClosure_mono hFS hg

/-- The normal closure of a set `S` is finitely normally generated if and only if some finite
subset `F ⊆ S` has the same normal closure as `S`. -/
@[to_additive /-- The additive normal closure of a set `S` is finitely normally generated if and
only if some finite subset `F ⊆ S` has the same additive normal closure as `S`. -/]
theorem Subgroup.isFinitelyNormallyGenerated_normalClosure_iff (S : Set G) :
    (Subgroup.normalClosure S).IsFinitelyNormallyGenerated ↔
      ∃ F ⊆ S, F.Finite ∧ Subgroup.normalClosure F = Subgroup.normalClosure S := by
  refine ⟨?_, by rintro ⟨F, -, hFfin, hEq⟩; exact ⟨F, hFfin, hEq⟩⟩
  rintro ⟨T, hTfin, hT⟩
  have hmem : ∀ t : T, ∃ F, F ⊆ S ∧ F.Finite ∧ (t : G) ∈ Subgroup.normalClosure F := fun t ↦ by
    obtain ⟨F, hFS, hFfin, htF⟩ := Subgroup.mem_normalClosure_iff_exists_finite.mp
      (hT ▸ Subgroup.subset_normalClosure t.2)
    exact ⟨F, hFS, hFfin, htF⟩
  choose F hFS hFfin htF using hmem
  have : Finite T := hTfin.to_subtype
  refine ⟨⋃ t : T, F t, Set.iUnion_subset hFS, Set.finite_iUnion hFfin,
    le_antisymm (Subgroup.normalClosure_mono (Set.iUnion_subset hFS)) ?_⟩
  rw [← hT]
  exact Subgroup.normalClosure_le_normal fun x hx ↦
    Subgroup.normalClosure_mono (Set.subset_iUnion F ⟨x, hx⟩) (htF ⟨x, hx⟩)

/-- The join of two finitely normally generated subgroups is finitely normally generated. -/
@[to_additive /-- The join of two finitely normally generated additive subgroups is finitely
normally generated. -/]
theorem Subgroup.IsFinitelyNormallyGenerated.sup {M N : Subgroup G}
    (hM : M.IsFinitelyNormallyGenerated) (hN : N.IsFinitelyNormallyGenerated) :
    (M ⊔ N).IsFinitelyNormallyGenerated := by
  obtain ⟨S, hSfin, rfl⟩ := hM
  obtain ⟨T, hTfin, rfl⟩ := hN
  exact ⟨S ∪ T, hSfin.union hTfin, Subgroup.normalClosure_union S T⟩

end NormalClosureCompactness

/-! ### 2. Multiplicative--Additive Transport for `IsFinitelyPresented` -/

section MulAddBridge

private def addSubgroupToMul {A : Type*} [AddGroup A] (K : AddSubgroup A) :
    Subgroup (Multiplicative A) where
  carrier := {x : Multiplicative A | Multiplicative.toAdd x ∈ K}
  one_mem' := K.zero_mem
  mul_mem' hx hy := K.add_mem hx hy
  inv_mem' hx := K.neg_mem hx

private lemma normalClosure_ofAdd_image {A : Type*} [AddGroup A] (S : Set A) :
    Subgroup.normalClosure (Multiplicative.ofAdd '' S) =
      addSubgroupToMul (AddSubgroup.normalClosure S) := by
  refine le_antisymm ?_ ?_
  · have : (addSubgroupToMul (AddSubgroup.normalClosure S)).Normal :=
      ⟨fun n hn g ↦ by
        change Multiplicative.toAdd g + Multiplicative.toAdd n + -(Multiplicative.toAdd g) ∈
          AddSubgroup.normalClosure S
        simpa [sub_eq_add_neg, add_assoc] using
          AddSubgroup.normalClosure_normal.conj_mem (Multiplicative.toAdd n) hn
            (Multiplicative.toAdd g)⟩
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨s, hs, rfl⟩
    change s ∈ AddSubgroup.normalClosure S
    exact AddSubgroup.subset_normalClosure hs
  · intro x hx
    set M := Subgroup.normalClosure (Multiplicative.ofAdd '' S)
    let K : AddSubgroup A :=
      { carrier := {a : A | Multiplicative.ofAdd a ∈ M}
        zero_mem' := M.one_mem
        add_mem' := fun hx₁ hx₂ ↦ M.mul_mem hx₁ hx₂
        neg_mem' := fun hx₁ ↦ M.inv_mem hx₁ }
    have : K.Normal := ⟨fun n hn g ↦ Subgroup.normalClosure_normal.conj_mem
      (Multiplicative.ofAdd n) hn (Multiplicative.ofAdd g)⟩
    have hSK : S ⊆ K := fun s hs ↦ by
      change Multiplicative.ofAdd s ∈ M
      exact Subgroup.subset_normalClosure ⟨s, hs, rfl⟩
    exact AddSubgroup.normalClosure_le_normal hSK hx

/-- `Multiplicative A` is finitely presented as a multiplicative group if and only if `A` is
finitely presented as an additive group. -/
@[simp]
theorem Group.isFinitelyPresented_multiplicative_iff {A : Type*} [AddGroup A] :
    Group.IsFinitelyPresented (Multiplicative A) ↔ AddGroup.IsFinitelyPresented A := by
  constructor
  · rintro ⟨n, φ, hφ, S, hSfin, hS⟩
    let e := FreeGroup.freeGroupEquivMultiplicative (α := Fin n)
    let ψ : FreeAddGroup (Fin n) →+ A := (φ.comp e.symm.toMonoidHom).toAdditive
    have hψ : Function.Surjective ψ := fun a ↦ by
      obtain ⟨w, hw⟩ := hφ (Multiplicative.ofAdd a)
      exact ⟨Multiplicative.toAdd (e w), by
        change Multiplicative.toAdd (φ (e.symm (e w))) = a; simp [hw]⟩
    let T : Set (FreeAddGroup (Fin n)) := Multiplicative.toAdd '' (e '' S)
    refine ⟨⟨n, ψ, hψ, T, (hSfin.image _).image _, ?_⟩⟩
    have hmap : Subgroup.normalClosure (e '' S) = (Subgroup.normalClosure S).map e.toMonoidHom :=
      (Subgroup.map_normalClosure S e.toMonoidHom e.surjective).symm
    have hnc : Subgroup.normalClosure (e '' S) =
        addSubgroupToMul (AddSubgroup.normalClosure T) := by
      have himg : Multiplicative.ofAdd '' T = e '' S := by ext y; simp [T]
      simpa [himg] using normalClosure_ofAdd_image T
    ext x
    change Multiplicative.ofAdd x ∈ addSubgroupToMul (AddSubgroup.normalClosure T) ↔ x ∈ ψ.ker
    rw [← hnc, hmap, hS, Subgroup.mem_map]
    refine ⟨?_, fun hxker ↦
      ⟨e.symm (Multiplicative.ofAdd x), MonoidHom.mem_ker.mpr hxker, e.apply_symm_apply _⟩⟩
    rintro ⟨w, hw, hwe⟩
    change Multiplicative.toAdd (φ (e.symm (Multiplicative.ofAdd x))) = 0
    have hwe' : e w = Multiplicative.ofAdd x := hwe
    rw [← hwe', e.symm_apply_apply, MonoidHom.mem_ker.mp hw]; rfl
  · rintro ⟨n, ψ, hψ, S, hSfin, hS⟩
    let e := FreeGroup.freeGroupEquivMultiplicative (α := Fin n)
    let φ : FreeGroup (Fin n) →* Multiplicative A := ψ.toMultiplicative.comp e.toMonoidHom
    have hφ : Function.Surjective φ := fun y ↦ by
      obtain ⟨w, hw⟩ := hψ (Multiplicative.toAdd y)
      exact ⟨e.symm (Multiplicative.ofAdd w), by
        change Multiplicative.ofAdd (ψ (Multiplicative.toAdd (e (e.symm _)))) = y; simp [hw]⟩
    refine ⟨⟨n, φ, hφ, e.symm '' (Multiplicative.ofAdd '' S), (hSfin.image _).image _, ?_⟩⟩
    have hmap : Subgroup.normalClosure (e.symm '' (Multiplicative.ofAdd '' S)) =
        (Subgroup.normalClosure (Multiplicative.ofAdd '' S)).map e.symm.toMonoidHom :=
      (Subgroup.map_normalClosure _ e.symm.toMonoidHom e.symm.surjective).symm
    rw [hmap, normalClosure_ofAdd_image, hS]
    ext w; rw [Subgroup.mem_map]
    exact ⟨fun ⟨y, hy, hw⟩ ↦ hw ▸ by
        change Multiplicative.ofAdd (ψ (Multiplicative.toAdd (e (e.symm y)))) = 1
        rw [e.apply_symm_apply]; exact congrArg Multiplicative.ofAdd hy,
      fun hw ↦ ⟨e w, congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hw),
        e.symm_apply_apply w⟩⟩

/-- `Additive G` is finitely presented as an additive group if and only if `G` is finitely
presented as a multiplicative group. -/
@[simp]
theorem AddGroup.isFinitelyPresented_additive_iff {G : Type*} [Group G] :
    AddGroup.IsFinitelyPresented (Additive G) ↔ Group.IsFinitelyPresented G := by
  rw [← Group.isFinitelyPresented_multiplicative_iff]
  exact ⟨fun _ ↦ Group.IsFinitelyPresented.equiv (MulEquiv.multiplicativeAdditive G),
    fun _ ↦ Group.IsFinitelyPresented.equiv (MulEquiv.multiplicativeAdditive G).symm⟩

namespace Group.IsFinitelyPresented

/-- `Multiplicative A` inherits `Group.IsFinitelyPresented` from
`AddGroup.IsFinitelyPresented A`. -/
instance instMultiplicative {A : Type*} [AddGroup A]
    [AddGroup.IsFinitelyPresented A] : Group.IsFinitelyPresented (Multiplicative A) :=
  Group.isFinitelyPresented_multiplicative_iff.mpr ‹_›

end Group.IsFinitelyPresented

namespace AddGroup.IsFinitelyPresented

/-- `Additive G` inherits `AddGroup.IsFinitelyPresented` from `Group.IsFinitelyPresented G`. -/
instance instAdditive {G : Type*} [Group G]
    [Group.IsFinitelyPresented G] : AddGroup.IsFinitelyPresented (Additive G) :=
  AddGroup.isFinitelyPresented_additive_iff.mpr ‹_›

end AddGroup.IsFinitelyPresented

end MulAddBridge

/-! ### 3. B. H. Neumann's Theorem (1937) -/

section Neumann

namespace Group.IsFinitelyPresented

/-- Every finitely presented group is finitely generated. -/
@[to_additive /-- Every finitely presented additive group is finitely generated. -/]
instance fg (G : Type*) [Group G] [hG : Group.IsFinitelyPresented G] :
    Group.FG G := by
  obtain ⟨n, φ, hφ, -⟩ := hG.out
  exact (Group.Generators.ofFreeGroupHom φ hφ).fg

end Group.IsFinitelyPresented

namespace PresentedGroup

/-- A group presented on a finite generator alphabet is finitely generated. -/
instance instFG {α : Type*} [Finite α] (R : Set (FreeGroup α)) :
    Group.FG (PresentedGroup R) :=
  Group.fg_of_surjective (PresentedGroup.mk_surjective R)

end PresentedGroup

/-- **B. H. Neumann's theorem for arbitrary finitely generated additive domain.** Any surjective
homomorphism `f : G →+ H` from a finitely generated additive group `G` onto a finitely presented
additive group `H` has finitely normally generated kernel. -/
theorem AddGroup.IsFinitelyPresented.isFinitelyNormallyGenerated_ker_of_fg {G H : Type*}
    [AddGroup G] [AddGroup H] [hFG : AddGroup.FG G] [AddGroup.IsFinitelyPresented H] (f : G →+ H)
    (hf : Function.Surjective f) : f.ker.IsFinitelyNormallyGenerated := by
  have : Group.FG (Multiplicative G) := AddGroup.fg_iff_mul_fg.mp hFG
  obtain ⟨S, hSfin, hS⟩ :=
    Group.IsFinitelyPresented.isFinitelyNormallyGenerated_ker (g := f.toMultiplicative) hf
  refine ⟨Multiplicative.toAdd '' S, hSfin.image _, ?_⟩
  have himg : Multiplicative.ofAdd '' (Multiplicative.toAdd '' S) = S := by ext y; simp
  have hnc : addSubgroupToMul (AddSubgroup.normalClosure (Multiplicative.toAdd '' S)) =
      f.toMultiplicative.ker := by
    rw [← normalClosure_ofAdd_image, himg, hS]
  ext x
  exact SetLike.ext_iff.mp hnc (Multiplicative.ofAdd x)

/-- **B. H. Neumann's theorem for arbitrary finitely generated domain.** Any surjective
homomorphism `f : G →* H` from a finitely generated group `G` onto a finitely presented group `H`
has finitely normally generated kernel. -/
@[to_additive existing]
theorem Group.IsFinitelyPresented.isFinitelyNormallyGenerated_ker_of_fg {G H : Type*}
    [Group G] [Group H] [Group.FG G] [Group.IsFinitelyPresented H] (f : G →* H)
    (hf : Function.Surjective f) : f.ker.IsFinitelyNormallyGenerated :=
  Group.IsFinitelyPresented.isFinitelyNormallyGenerated_ker hf

/-- **Neumann's universal characterization of finite presentability.** A group `G` is finitely
presented if and only if `G` is finitely generated and every surjective homomorphism from a
finitely generated free group `FreeGroup (Fin n)` onto `G` has finitely normally generated
kernel. -/
@[to_additive /-- **Neumann's universal characterization of additive finite presentability.** An
additive group `G` is finitely presented if and only if `G` is finitely generated and every
surjective homomorphism from `FreeAddGroup (Fin n)` onto `G` has finitely normally generated
kernel. -/]
theorem Group.isFinitelyPresented_iff_fg_and_forall_ker {G : Type*} [Group G] :
    Group.IsFinitelyPresented G ↔
      Group.FG G ∧
        ∀ (n : ℕ) (φ : FreeGroup (Fin n) →* G),
          Function.Surjective φ → φ.ker.IsFinitelyNormallyGenerated := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun _ φ hφ ↦
    Group.IsFinitelyPresented.isFinitelyNormallyGenerated_ker_of_fg φ hφ⟩, ?_⟩
  rintro ⟨hFG, hker⟩
  obtain ⟨n, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp hFG
  exact ⟨⟨n, P.lift, P.lift_surjective, hker n P.lift P.lift_surjective⟩⟩

/-- **B. H. Neumann's finite-subpresentation theorem for `Group.Presentation`.** Every
presentation of a finitely presented group `G` on a finite generating family `ι` admits a finite
subset `R₀ ⊆ P.rel` with the same normal closure as `P.rel`. -/
theorem Group.Presentation.exists_finite_subset_rel {G ι : Type*} [Group G]
    [Group.IsFinitelyPresented G] [Finite ι] (P : Group.Presentation G ι) :
    ∃ R₀ ⊆ P.rel, R₀.Finite ∧ Subgroup.normalClosure R₀ = Subgroup.normalClosure P.rel := by
  have hker := Group.IsFinitelyPresented.isFinitelyNormallyGenerated_ker P.lift_surjective
  rw [P.ker_lift] at hker
  exact (Subgroup.isFinitelyNormallyGenerated_normalClosure_iff P.rel).mp hker

/-- **B. H. Neumann's finite-subpresentation theorem for `PresentedGroup`.** If `PresentedGroup R`
on a finite alphabet `α` is finitely presented, then some finite subset `R₀ ⊆ R` has the same
normal closure as `R`. -/
theorem PresentedGroup.exists_finite_subset_normalClosure_eq {α : Type*} [Finite α]
    (R : Set (FreeGroup α)) [Group.IsFinitelyPresented (PresentedGroup R)] :
    ∃ R₀ ⊆ R, R₀.Finite ∧ Subgroup.normalClosure R₀ = Subgroup.normalClosure R := by
  have hker := Group.IsFinitelyPresented.isFinitelyNormallyGenerated_ker
    (PresentedGroup.mk_surjective R)
  have hmk : (PresentedGroup.mk R).ker = Subgroup.normalClosure R :=
    QuotientGroup.ker_mk' (Subgroup.normalClosure R)
  rw [hmk] at hker
  exact (Subgroup.isFinitelyNormallyGenerated_normalClosure_iff R).mp hker

end Neumann

/-! ### 4. Wall's Retract Theorem -/

section WallRetract

/-- If `r : G →* H` has a right inverse `i : H →* G` (`r.comp i = MonoidHom.id H`) and `G` is
finitely generated, then `r.ker` is finitely normally generated. -/
@[to_additive /-- If `r : G →+ H` has a right inverse `i : H →+ G`
(`r.comp i = AddMonoidHom.id H`) and `G` is finitely generated, then `r.ker` is finitely normally
generated. -/]
theorem MonoidHom.isFinitelyNormallyGenerated_ker_of_retract {G H : Type*} [Group G] [Group H]
    [hFG : Group.FG G] (i : H →* G) (r : G →* H) (hri : r.comp i = MonoidHom.id H) :
    r.ker.IsFinitelyNormallyGenerated := by
  obtain ⟨S, hScl, hSfin⟩ := Group.fg_iff.mp hFG
  let f : G →* G := i.comp r
  refine ⟨(fun s ↦ s * (f s)⁻¹) '' S, hSfin.image _, ?_⟩
  set N := Subgroup.normalClosure ((fun s ↦ s * (f s)⁻¹) '' S)
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_
  · rintro _ ⟨s, -, rfl⟩
    change r (s * (f s)⁻¹) = 1
    have hrs : r (f s) = r s := by change (r.comp i) (r s) = r s; rw [hri, MonoidHom.id_apply]
    simp [hrs]
  · intro g hg
    let π : G →* G ⧸ N := QuotientGroup.mk' N
    have hπf : π = π.comp f := MonoidHom.eq_of_eqOn_dense hScl fun s hs ↦ by
      have hone : π (s * (f s)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨s, hs, rfl⟩)
      simpa [MonoidHom.comp_apply, mul_inv_eq_one] using hone
    have hfg : f g = 1 := by simp [f, MonoidHom.mem_ker.mp hg]
    exact (QuotientGroup.eq_one_iff g).mp ((DFunLike.congr_fun hπf g).trans (by simp [hfg]))

/-- **Wall's Retract Theorem.** Any group retract `H` of a finitely presented group `G`
(`r.comp i = MonoidHom.id H`) is finitely presented. -/
@[to_additive /-- **Wall's Retract Theorem (additive).** Any additive group retract `H` of a
finitely presented additive group `G` (`r.comp i = AddMonoidHom.id H`) is finitely presented. -/]
theorem Group.IsFinitelyPresented.of_retract {G H : Type*} [Group G] [Group H]
    [Group.IsFinitelyPresented G] (i : H →* G) (r : G →* H) (hri : r.comp i = MonoidHom.id H) :
    Group.IsFinitelyPresented H := by
  have hsurj : Function.Surjective r := fun h ↦ ⟨i h, by simp [← MonoidHom.comp_apply, hri]⟩
  exact Group.IsFinitelyPresented.of_surjective r hsurj
    (MonoidHom.isFinitelyNormallyGenerated_ker_of_retract i r hri)

end WallRetract

end
