module

public import PaperLib.Order.Lattice.OrthomodularSum
public import PaperLib.Order.Lattice.Orthoposet.Basic

/-!
# Orthoposet Constructions, Finite Orthogonal Joins, and Morphism Sharpness

Building on `PaperLib.Order.Lattice.Orthoposet.Basic` and
`PaperLib.Order.Lattice.OrthomodularSum`, this module completes the abstract theory of
orthoposets, orthomodular posets, bundled morphisms, and two-valued states. It establishes
fixed-point freedom and orthogonality calculus on general orthoposets, relative-difference
involution and cancellation laws, finite pairwise-orthogonal joins
(`PaperLib.OrthomodularPoset.finsetOrthJoin`), induced orthomodular structures on principal lower
intervals `Set.Iic a`, Cartesian products `α × β`, and paired height-two horizontal sums
`ModularM (κ ⊕ κ)`, the Boolean-homomorphism characterization
`PaperLib.Orthoposet.TwoValuedState α ≃ PaperLib.OrthoposetHom α Bool`, and both sharpness
counterexamples separating orthoposet morphisms from monotone maps and isomorphisms.

## Main definitions

- `PaperLib.Orthoposet.toOrtholatticeOfExistsIsLUB`: canonical upgrade from an orthoposet with
  binary least upper bounds to an `Ortholattice`.
- `PaperLib.OrthomodularPoset.finsetOrthJoin`: least upper bound of a finite pairwise-orthogonal
  subset in an orthomodular poset.
- `PaperLib.Set.Iic.instOrthoposet`, `PaperLib.Set.Iic.instOrthomodularPoset`: induced
  orthoposet and orthomodular poset structures on principal lower intervals `Set.Iic a`.
- `PaperLib.Prod.instOrthoposet`, `PaperLib.Prod.instOrthomodularPoset`: coordinatewise
  orthoposet and orthomodular poset structures on Cartesian products `α × β`.
- `PaperLib.ModularM.instComplSum`, `PaperLib.ModularM.instOrtholatticeSum`,
  `PaperLib.ModularM.instComplOrthomodularLatticeSum`, `PaperLib.ModularM.instBooleanAlgebraSum`,
  `PaperLib.ModularM.inlTwoValuedState`: horizontal sums `MO_k` on `ModularM (κ ⊕ κ)` and
  canonical two-valued state.
- `PaperLib.Orthoposet.TwoValuedState.toOrthoposetHomBool`,
  `PaperLib.Orthoposet.TwoValuedState.ofOrthoposetHomBool`,
  `PaperLib.Orthoposet.TwoValuedState.equivOrthoposetHomBool`: equivalence
  `TwoValuedState α ≃ OrthoposetHom α Bool` on general orthoposets.
- `PaperLib.OrthoposetHom.benzeneToMO2`, `PaperLib.OrthoposetHom.mo3ToPowersetFin3`,
  `PaperLib.OrthoposetHom.mo3ToPowersetFin3Hom`: explicit sharpness witnesses for monotonicity
  non-redundancy on `BenzeneO6` and bijective non-isomorphisms on `MO_3`.

## Main results

- `PaperLib.Orthoposet.compl_ne_self`, `PaperLib.Orthoposet.Orthogonal.mono`,
  `PaperLib.Orthoposet.Orthogonal.isGLB_bot`,
  `PaperLib.Orthoposet.exists_isLUB_finset_of_pairwise_orthogonal`: fixed-point freedom,
  orthogonality calculus, and existence of finite orthogonal joins.
- `PaperLib.OrthomodularPoset.orthDiff_orthDiff`,
  `PaperLib.OrthomodularPoset.eq_of_le_of_isGLB_compl_bot`,
  `PaperLib.OrthomodularPoset.eq_of_le_of_isLUB_compl_top`,
  `PaperLib.OrthomodularPoset.isLUB_finsetOrthJoin`: involutive relative differences,
  orthomodular cancellation, and universal properties of finite orthogonal joins.
- `PaperLib.ModularM.not_distrib_of_nontrivial`,
  `PaperLib.ModularM.isEmpty_orthoposetIso_of_booleanAlgebra`,
  `PaperLib.BenzeneO6.exists_ne_orthogonal_isLUB_top`: non-distributivity of `MO_k` for
  `Nontrivial κ` and non-unique complements in `BenzeneO6`.
- `PaperLib.OrthoposetHom.map_compl_orthogonal_isGLB`,
  `PaperLib.OrthoposetHom.map_finset_pairwise_orthogonal_isLUB`,
  `PaperLib.Orthoposet.TwoValuedState.map_finsetOrthJoin`: dual meet preservation and finite
  orthogonal join additivity.
- `PaperLib.OrthoposetHom.bijective_benzeneToMO2`,
  `PaperLib.OrthoposetHom.benzeneToMO2_map_orthogonal_isLUB`,
  `PaperLib.OrthoposetHom.not_monotone_benzeneToMO2`,
  `PaperLib.OrthoposetHom.exists_orthogonal_not_map_orthogonal_benzeneToMO2`,
  `PaperLib.OrthoposetHom.not_exists_orthoposetHom_benzeneToMO2`,
  `PaperLib.OrthoposetHom.isEmpty_orthoposetIso_benzeneO6_mo2`,
  `PaperLib.OrthoposetHom.bijective_mo3ToPowersetFin3Hom`,
  `PaperLib.OrthoposetHom.not_monotone_symm_mo3ToPowersetFin3Hom`,
  `PaperLib.OrthoposetHom.not_exists_orthoposetHom_symm_mo3ToPowersetFin3Hom`,
  `PaperLib.OrthoposetHom.isEmpty_orthoposetIso_mo3_powersetFin3`: sharpness witnesses showing
  monotonicity is non-redundant on non-orthomodular orthoposets and bijective morphisms need not be
  isomorphisms.

## References

- P. Pták and S. Pulmannová, *Orthomodular Structures as Quantum Logics*,
  Kluwer Academic Publishers, 1991.
- G. Kalmbach, *Orthomodular Lattices*, 1984, `doi:10.1016/s0304-0208(08)73817-9`.
- S. Gudder, *Partial algebraic structures associated with orthomodular posets*,
  Pacific Journal of Mathematics, 1972, `doi:10.2140/pjm.1972.41.717`.
- M. Navara and P. Pták, *Almost Boolean orthomodular posets*,
  Journal of Pure and Applied Algebra, 1989, `doi:10.1016/0022-4049(89)90108-4`.
-/

public section

namespace PaperLib

open Orthoposet

namespace Orthoposet
section DualityAndJoins
variable {α : Type*} [Orthoposet α]

/-- On any nontrivial orthoposet, orthocomplementation has no fixed points (`xᶜ ≠ x`). -/
theorem compl_ne_self [Nontrivial α] (x : α) : xᶜ ≠ x := fun h ↦
  (bot_ne_top : (⊥ : α) ≠ ⊤) <| by
    have hx : x = ⊥ := le_compl_self_iff.mp h.symm.le
    simpa [hx] using h.symm

/-- Top `⊤` is orthogonal on the left to `x` if and only if `x = ⊥`. -/
@[grind =] theorem orthogonal_top_left_iff {x : α} : Orthogonal (⊤ : α) x ↔ x = ⊥ := by
  rw [orthogonal_iff, top_le_iff, Orthoposet.compl_eq_top]

/-- Top `⊤` is orthogonal on the right to `x` if and only if `x = ⊥`. -/
@[grind =] theorem orthogonal_top_right_iff {x : α} : Orthogonal x (⊤ : α) ↔ x = ⊥ := by
  rw [orthogonal_iff, Orthoposet.compl_top, le_bot_iff]

/-- Orthogonality is downward closed in both arguments. -/
theorem Orthogonal.mono {x x' y y' : α} (hx : x' ≤ x) (hy : y' ≤ y) (h : Orthogonal x y) :
    Orthogonal x' y' :=
  (orthogonal_iff x' y').mpr (hx.trans (((orthogonal_iff x y).mp h).trans (compl_anti hy)))

/-- Every orthogonal pair `{x, y}` in an orthoposet has `⊥` as greatest lower bound. -/
theorem Orthogonal.isGLB_bot {x y : α} (h : Orthogonal x y) : IsGLB {x, y} ⊥ := by
  refine ⟨fun _ _ ↦ bot_le, fun z hz ↦ (isGLB_compl y).2 ?_⟩
  simp only [lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, Set.mem_ofPred_eq] at hz ⊢
  exact ⟨hz.2, hz.1.trans ((orthogonal_iff x y).mp h)⟩

/-- Any orthoposet in which every pair of elements admits a least upper bound upgrades canonically
to an `Ortholattice`, with binary meets constructed by De Morgan duality `x ⊓ y = (xᶜ ⊔ yᶜ)ᶜ`. -/
@[instance_reducible, expose]
noncomputable def toOrtholatticeOfExistsIsLUB
    (hsup : ∀ x y : α, ∃ z : α, IsLUB {x, y} z) : _root_.Ortholattice α := by
  let supFn : α → α → α := fun x y ↦ (hsup x y).choose
  have hsup_lub : ∀ x y : α, IsLUB {x, y} (supFn x y) := fun x y ↦ (hsup x y).choose_spec
  let infFn : α → α → α := fun x y ↦ (supFn xᶜ yᶜ)ᶜ
  have hinf_glb : ∀ x y : α, IsGLB {x, y} (infFn x y) := fun x y ↦ by
    have hlub : IsLUB {xᶜ, yᶜ} (infFn x y)ᶜ := by
      dsimp only [infFn]; rw [Orthoposet.compl_compl]; exact hsup_lub xᶜ yᶜ
    simpa only [Orthoposet.compl_compl] using
      (isGLB_pair_compl_iff_isLUB (x := xᶜ) (y := yᶜ) (z := infFn x y)).mpr hlub
  let instLat : Lattice α := Lattice.ofIsLUBofIsGLB supFn infFn hsup_lub hinf_glb
  exact { instLat with
    le_top := fun _ ↦ le_top, bot_le := fun _ ↦ bot_le
    compl_compl := Orthoposet.compl_compl, compl_anti := compl_anti
    inf_compl_eq_bot := fun x ↦ (hinf_glb x xᶜ).unique (isGLB_compl x)
    sup_compl_eq_top := fun x ↦ (hsup_lub x xᶜ).unique (isLUB_compl x) }

/-- If `z` is the least upper bound of `t` and every element of `t` is orthogonal to `w`, then `z`
is orthogonal to `w`. -/
theorem orthogonal_of_isLUB_of_forall_orthogonal {t : Set α} {z w : α}
    (hz : IsLUB t z) (hw : ∀ x ∈ t, Orthogonal x w) : Orthogonal z w :=
  (orthogonal_iff z w).mpr (hz.2 fun x hx ↦ (orthogonal_iff x w).mp (hw x hx))

private lemma isLUB_insert_iff_isLUB_pair {a u z : α} {t : Set α} (hu : IsLUB t u) :
    IsLUB (insert a t) z ↔ IsLUB {a, u} z := by
  simp only [IsLUB, IsLeast, upperBounds, lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨haz, htz⟩, hmin⟩ ↦ ⟨⟨haz, hu.2 htz⟩, fun b ⟨hab, hub⟩ ↦
      hmin ⟨hab, fun x hx ↦ (hu.1 hx).trans hub⟩⟩,
    fun ⟨⟨haz, huz⟩, hmin⟩ ↦ ⟨⟨haz, fun x hx ↦ (hu.1 hx).trans huz⟩,
      fun b ⟨hab, htb⟩ ↦ hmin ⟨hab, hu.2 htb⟩⟩⟩

/-- In any orthoposet satisfying orthogonal binary join completeness, every finite
pairwise-orthogonal subset `s : Finset α` admits a least upper bound. -/
theorem exists_isLUB_finset_of_pairwise_orthogonal
    (horth : ∀ {x y : α}, Orthogonal x y → ∃ z : α, IsLUB {x, y} z)
    {s : Finset α} (hs : (s : Set α).Pairwise Orthogonal) : ∃ z : α, IsLUB (s : Set α) z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, by simp⟩
  | insert a t hat ih =>
    rw [Finset.coe_insert, Set.pairwise_insert_of_symm] at hs
    obtain ⟨u, hu⟩ := ih hs.1
    obtain ⟨v, hv⟩ := horth (orthogonal_of_isLUB_of_forall_orthogonal hu
      fun x hx ↦ (hs.2 x hx fun hxa ↦ hat (hxa ▸ hx)).symm).symm
    exact ⟨v, by rw [Finset.coe_insert]; exact (isLUB_insert_iff_isLUB_pair hu).mpr hv⟩
end DualityAndJoins
end Orthoposet

namespace OrthomodularPoset
section CancellationAndFinsetJoins
variable {α : Type*} [OrthomodularPoset α]
private lemma isLUB_pair_bot_right (x : α) : IsLUB {x, ⊥} x := by
  simp [IsLUB, IsLeast, upperBounds, lowerBounds]

/-- Universal lower-bound characterization of the relative orthogonal difference `orthDiff h`. -/
@[simp, grind =] theorem le_orthDiff_iff {x y z : α} (h : x ≤ y) :
    z ≤ orthDiff h ↔ z ≤ y ∧ z ≤ xᶜ := by
  refine ⟨fun hz ↦ ⟨hz.trans (orthDiff_le h),
    hz.trans ((orthogonal_iff _ _).mp (orthogonal_orthDiff h).symm)⟩,
    fun ⟨hzy, hzxc⟩ ↦ (isGLB_orthDiff h).2 fun u hu ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hu with huy | hu
  exacts [huy ▸ hzy, Set.mem_singleton_iff.mp hu ▸ hzxc]

/-- Double relative orthogonal difference law: `y ⊖ (y ⊖ x) = x` for `h : x ≤ y`. -/
@[simp, grind =] theorem orthDiff_orthDiff {x y : α} (h : x ≤ y) : orthDiff (orthDiff_le h) = x :=
  (eq_orthDiff_of_orthogonal_isLUB (orthDiff_le h) (orthogonal_orthDiff h).symm
    (Set.pair_comm x (orthDiff h) ▸ isLUB_orthDiff h)).symm

/-- Orthomodular cancellation law (infimum form): if `x ≤ y` and `IsGLB {y, xᶜ} ⊥`, then `x = y`. -/
theorem eq_of_le_of_isGLB_compl_bot {x y : α} (h : x ≤ y) (hbot : IsGLB {y, xᶜ} ⊥) : x = y :=
  (isLUB_pair_bot_right x).unique (((isGLB_orthDiff h).unique hbot) ▸ isLUB_orthDiff h)

/-- Orthomodular cancellation law (supremum form): if `x ≤ y` and `IsLUB {x, yᶜ} ⊤`, then
`x = y`. -/
theorem eq_of_le_of_isLUB_compl_top {x y : α} (h : x ≤ y) (htop : IsLUB {x, yᶜ} ⊤) : x = y := by
  have hglb : IsGLB {xᶜ, yᶜᶜ} ⊥ :=
    isGLB_pair_compl_iff_isLUB.mpr (by simpa only [Orthoposet.compl_bot] using htop)
  rw [Orthoposet.compl_compl, Set.pair_comm xᶜ y] at hglb
  exact eq_of_le_of_isGLB_compl_bot h hglb

/-- The least upper bound in an orthomodular poset of a finite pairwise-orthogonal subset `s`. -/
noncomputable def finsetOrthJoin (s : Finset α) (hs : (s : Set α).Pairwise Orthogonal) : α :=
  (exists_isLUB_finset_of_pairwise_orthogonal exists_isLUB_of_orthogonal hs).choose

/-- `finsetOrthJoin s hs` is the least upper bound of `(s : Set α)`. -/
theorem isLUB_finsetOrthJoin {s : Finset α} (hs : (s : Set α).Pairwise Orthogonal) :
    IsLUB (s : Set α) (finsetOrthJoin s hs) :=
  (exists_isLUB_finset_of_pairwise_orthogonal exists_isLUB_of_orthogonal hs).choose_spec

/-- Every member of `s` lies below `finsetOrthJoin s hs`. -/
theorem le_finsetOrthJoin {s : Finset α} (hs : (s : Set α).Pairwise Orthogonal) {x : α}
    (hx : x ∈ s) : x ≤ finsetOrthJoin s hs := (isLUB_finsetOrthJoin hs).1 hx

/-- Order characterization of upper bounds of `finsetOrthJoin s hs`. -/
@[grind =] theorem finsetOrthJoin_le_iff {s : Finset α}
    (hs : (s : Set α).Pairwise Orthogonal) {z : α} :
    finsetOrthJoin s hs ≤ z ↔ ∀ x ∈ s, x ≤ z :=
  ⟨fun hz _ hx ↦ (le_finsetOrthJoin hs hx).trans hz,
    fun hz ↦ (isLUB_finsetOrthJoin hs).2 fun x hx ↦ hz x hx⟩

/-- The finite orthogonal join of the empty finset is `⊥`. -/
@[simp, grind =] theorem finsetOrthJoin_empty
    (hs : ((∅ : Finset α) : Set α).Pairwise Orthogonal) : finsetOrthJoin ∅ hs = ⊥ :=
  (isLUB_finsetOrthJoin hs).unique (by simp)

/-- The finite orthogonal join of a singleton `{x}` is `x`. -/
@[simp, grind =] theorem finsetOrthJoin_singleton {x : α}
    (hs : (({x} : Finset α) : Set α).Pairwise Orthogonal) : finsetOrthJoin {x} hs = x :=
  (isLUB_finsetOrthJoin hs).unique (by simp)

/-- If every element of `s` is orthogonal to `w`, then `finsetOrthJoin s hs` is orthogonal to
`w`. -/
theorem orthogonal_finsetOrthJoin_left {s : Finset α} (hs : (s : Set α).Pairwise Orthogonal)
    {w : α} (hw : ∀ x ∈ s, Orthogonal x w) : Orthogonal (finsetOrthJoin s hs) w :=
  orthogonal_of_isLUB_of_forall_orthogonal (isLUB_finsetOrthJoin hs) fun x hx ↦ hw x hx

private lemma insert_finsetOrthJoin_aux {a z : α} {r : Finset α} (har : a ∉ r)
    (ht : (insert a (r : Set α)).Pairwise Orthogonal) (hz : IsLUB (insert a (r : Set α)) z) :
    ∃ (hr : (r : Set α).Pairwise Orthogonal),
      Orthogonal a (finsetOrthJoin r hr) ∧ IsLUB {a, finsetOrthJoin r hr} z := by
  rw [Set.pairwise_insert_of_symm] at ht
  refine ⟨ht.1, (orthogonal_of_isLUB_of_forall_orthogonal (isLUB_finsetOrthJoin ht.1) fun x hx ↦
    (ht.2 x hx fun hxa ↦ har (hxa ▸ hx)).symm).symm,
    (isLUB_insert_iff_isLUB_pair (isLUB_finsetOrthJoin ht.1)).mp hz⟩
end CancellationAndFinsetJoins
end OrthomodularPoset

namespace Set.Iic
variable {α : Type*} [OrthomodularPoset α] {a : α}
/-- Relative orthocomplementation `x^{\perp_a} = a ⊖ x` on `Set.Iic a`. -/
noncomputable instance instCompl : Compl (Set.Iic a) where
  compl x := ⟨OrthomodularPoset.orthDiff x.2, OrthomodularPoset.orthDiff_le x.2⟩

/-- Coercion to `α` of the relative orthocomplement on `Set.Iic a`. -/
@[simp, grind =] theorem coe_compl_orthDiff (x : Set.Iic a) :
    ((xᶜ : Set.Iic a) : α) = OrthomodularPoset.orthDiff (Set.mem_Iic.mp x.2) := by rfl

/-- Every principal lower interval `Set.Iic a` of an orthomodular poset is an orthoposet under
relative orthocomplementation `xᶜ = ⟨orthDiff x.2, orthDiff_le x.2⟩`. -/
noncomputable instance instOrthoposet : Orthoposet (Set.Iic a) where
  compl_compl x := Subtype.ext (OrthomodularPoset.orthDiff_orthDiff (Set.mem_Iic.mp x.2))
  compl_anti {x y} hxy := (OrthomodularPoset.le_orthDiff_iff (Set.mem_Iic.mp x.2)).mpr
    ⟨OrthomodularPoset.orthDiff_le (Set.mem_Iic.mp y.2),
      ((Orthoposet.orthogonal_iff _ _).mp
        (OrthomodularPoset.orthogonal_orthDiff (Set.mem_Iic.mp y.2)).symm).trans
        (Orthoposet.compl_anti hxy)⟩
  isGLB_compl x := by
    refine ⟨fun _ _ ↦ bot_le, fun z hz ↦ ?_⟩
    have hzxc : (z : α) ≤ ((xᶜ : Set.Iic a) : α) := hz (Set.mem_insert_of_mem x rfl)
    rw [coe_compl_orthDiff, OrthomodularPoset.le_orthDiff_iff] at hzxc
    change (z : α) ≤ ⊥
    refine (Orthoposet.isGLB_compl (x : α)).2 ?_
    simp only [lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, Set.mem_ofPred_eq]
    exact ⟨hz (Set.mem_insert x {xᶜ}), hzxc.2⟩
  isLUB_compl x := by
    refine ⟨fun _ _ ↦ le_top, fun w hw ↦ ?_⟩
    change a ≤ (w : α)
    refine (OrthomodularPoset.isLUB_orthDiff (Set.mem_Iic.mp x.2)).2 ?_
    simp only [upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, Set.mem_ofPred_eq]
    exact ⟨hw (Set.mem_insert x {xᶜ}), hw (Set.mem_insert_of_mem x rfl)⟩

/-- Relative orthogonality in `Set.Iic a` coincides with orthogonality in `α`. -/
@[grind =] theorem orthogonal_iff {x y : Set.Iic a} :
    Orthogonal x y ↔ Orthogonal (x : α) (y : α) := by
  rw [Orthoposet.orthogonal_iff, Orthoposet.orthogonal_iff, ← Subtype.coe_le_coe,
    coe_compl_orthDiff, OrthomodularPoset.le_orthDiff_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Set.mem_Iic.mp x.2, h⟩⟩

private lemma isLUB_mk_of_isLUB {x y : Set.Iic a} {z : α} (hza : z ≤ a)
    (hz : IsLUB {(x : α), (y : α)} z) : IsLUB {x, y} (⟨z, hza⟩ : Set.Iic a) := by
  refine ⟨fun u hu ↦ ?_, fun w hw ↦ hz.2 fun u hu ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp hu with hux | hu
    exacts [hux ▸ hz.1 (Set.mem_insert (x : α) {(y : α)}),
      Set.mem_singleton_iff.mp hu ▸ hz.1 (Set.mem_insert_of_mem (x : α) rfl)]
  · rcases Set.mem_insert_iff.mp hu with hux | hu
    exacts [hux ▸ hw (Set.mem_insert x {y}),
      Set.mem_singleton_iff.mp hu ▸ hw (Set.mem_insert_of_mem x rfl)]

/-- Every principal lower interval `Set.Iic a` of an orthomodular poset is an orthomodular poset
whose orthogonal joins and relative differences restrict those of `α`. -/
noncomputable instance instOrthomodularPoset : OrthomodularPoset (Set.Iic a) :=
  OrthomodularPoset.ofOrthogonalExists (α := Set.Iic a)
    (by
      intro x y hxy
      have hxy' : Orthogonal (x : α) (y : α) := orthogonal_iff.mp hxy
      exact ⟨⟨OrthomodularPoset.orthJoin hxy',
          OrthomodularPoset.orthJoin_le hxy' (Set.mem_Iic.mp x.2) (Set.mem_Iic.mp y.2)⟩,
        isLUB_mk_of_isLUB _ (OrthomodularPoset.isLUB_orthJoin hxy')⟩)
    (by
      intro x y hxy
      have hxy' : (x : α) ≤ (y : α) := Subtype.coe_le_coe.mpr hxy
      have hd_le : OrthomodularPoset.orthDiff hxy' ≤ a :=
        (OrthomodularPoset.orthDiff_le hxy').trans (Set.mem_Iic.mp y.2)
      exact ⟨⟨OrthomodularPoset.orthDiff hxy', hd_le⟩,
        orthogonal_iff.mpr (OrthomodularPoset.orthogonal_orthDiff hxy'),
        isLUB_mk_of_isLUB (x := x) (y := ⟨OrthomodularPoset.orthDiff hxy', hd_le⟩)
          (Set.mem_Iic.mp y.2) (OrthomodularPoset.isLUB_orthDiff hxy')⟩)

/-- Coercion to `α` commutes with orthogonal joins `orthJoin` on `Set.Iic a`. -/
@[simp, grind =] theorem coe_orthJoin {x y : Set.Iic a} (h : Orthogonal x y) :
    ((OrthomodularPoset.orthJoin h : Set.Iic a) : α) =
      OrthomodularPoset.orthJoin (orthogonal_iff.mp h) := by
  have h' : Orthogonal (x : α) (y : α) := orthogonal_iff.mp h
  exact (congrArg Subtype.val <| OrthomodularPoset.eq_orthJoin_of_isLUB h
    (isLUB_mk_of_isLUB (OrthomodularPoset.orthJoin_le h' (Set.mem_Iic.mp x.2) (Set.mem_Iic.mp y.2))
      (OrthomodularPoset.isLUB_orthJoin h'))).symm

/-- Coercion to `α` commutes with relative orthogonal differences `orthDiff` on `Set.Iic a`. -/
@[simp, grind =] theorem coe_orthDiff {x y : Set.Iic a} (h : x ≤ y) :
    ((OrthomodularPoset.orthDiff h : Set.Iic a) : α) =
      OrthomodularPoset.orthDiff (Subtype.coe_le_coe.mpr h) := by
  have h' : (x : α) ≤ (y : α) := Subtype.coe_le_coe.mpr h
  let d : Set.Iic a :=
    ⟨OrthomodularPoset.orthDiff h', (OrthomodularPoset.orthDiff_le h').trans (Set.mem_Iic.mp y.2)⟩
  exact (congrArg Subtype.val <| OrthomodularPoset.eq_orthDiff_of_orthogonal_isLUB (d := d) h
    (orthogonal_iff.mpr (OrthomodularPoset.orthogonal_orthDiff h'))
    (isLUB_mk_of_isLUB (x := x) (y := d) (Set.mem_Iic.mp y.2)
      (OrthomodularPoset.isLUB_orthDiff h'))).symm

end Set.Iic

namespace Prod
section Orthoposet
variable {α β : Type*} [Orthoposet α] [Orthoposet β]

/-- Coordinatewise orthoposet structure on the Cartesian product `α × β` of two orthoposets. -/
instance instOrthoposet : Orthoposet (α × β) where
  compl_compl p := Prod.ext (Orthoposet.compl_compl p.1) (Orthoposet.compl_compl p.2)
  compl_anti h := ⟨Orthoposet.compl_anti h.1, Orthoposet.compl_anti h.2⟩
  isGLB_compl p := by
    refine ⟨fun _ _ ↦ bot_le, fun z hz ↦ ?_⟩
    simp only [lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, Set.mem_ofPred_eq] at hz
    refine ⟨(Orthoposet.isGLB_compl p.1).2 ?_,
      (Orthoposet.isGLB_compl p.2).2 ?_⟩ <;>
      simp only [lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq, Set.mem_ofPred_eq]
    exacts [⟨hz.1.1, hz.2.1⟩, ⟨hz.1.2, hz.2.2⟩]
  isLUB_compl p := by
    refine ⟨fun _ _ ↦ le_top, fun w hw ↦ ?_⟩
    simp only [upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, Set.mem_ofPred_eq] at hw
    refine ⟨(Orthoposet.isLUB_compl p.1).2 ?_,
      (Orthoposet.isLUB_compl p.2).2 ?_⟩ <;>
      simp only [upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq, Set.mem_ofPred_eq]
    exacts [⟨hw.1.1, hw.2.1⟩, ⟨hw.1.2, hw.2.2⟩]

/-- Coordinatewise characterization of orthogonality in `α × β`. -/
@[grind =] theorem orthogonal_iff {p q : α × β} :
    Orthogonal p q ↔ Orthogonal p.1 q.1 ∧ Orthogonal p.2 q.2 := Iff.rfl

end Orthoposet

section OrthomodularPoset
variable {α β : Type*} [OrthomodularPoset α] [OrthomodularPoset β]

private lemma isLUB_prod_pair {p q : α × β} {z₁ : α} {z₂ : β}
    (h₁ : IsLUB {p.1, q.1} z₁) (h₂ : IsLUB {p.2, q.2} z₂) : IsLUB {p, q} (z₁, z₂) := by
  simp only [IsLUB, IsLeast, upperBounds, lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq] at h₁ h₂ ⊢
  exact ⟨⟨⟨h₁.1.1, h₂.1.1⟩, ⟨h₁.1.2, h₂.1.2⟩⟩,
    fun w ⟨hwp, hwq⟩ ↦ ⟨h₁.2 ⟨hwp.1, hwq.1⟩, h₂.2 ⟨hwp.2, hwq.2⟩⟩⟩

/-- Coordinatewise orthomodular poset structure on `α × β`. -/
noncomputable instance instOrthomodularPoset : OrthomodularPoset (α × β) :=
  OrthomodularPoset.ofOrthogonalExists (α := α × β)
    (by
      intro p q h
      rcases orthogonal_iff.mp h with ⟨h₁, h₂⟩
      exact ⟨(OrthomodularPoset.orthJoin h₁, OrthomodularPoset.orthJoin h₂),
        isLUB_prod_pair (OrthomodularPoset.isLUB_orthJoin h₁)
          (OrthomodularPoset.isLUB_orthJoin h₂)⟩)
    (by
      intro p q h
      rcases Prod.le_def.mp h with ⟨h₁, h₂⟩
      exact ⟨(OrthomodularPoset.orthDiff h₁, OrthomodularPoset.orthDiff h₂),
        orthogonal_iff.mpr ⟨OrthomodularPoset.orthogonal_orthDiff h₁,
          OrthomodularPoset.orthogonal_orthDiff h₂⟩,
        isLUB_prod_pair (OrthomodularPoset.isLUB_orthDiff h₁)
          (OrthomodularPoset.isLUB_orthDiff h₂)⟩)

/-- First coordinate of an orthogonal join in `α × β`. -/
@[simp, grind =] theorem fst_orthJoin {p q : α × β} (h : Orthogonal p q) :
    (OrthomodularPoset.orthJoin h).1 = OrthomodularPoset.orthJoin h.1 :=
  (congrArg Prod.fst <| OrthomodularPoset.eq_orthJoin_of_isLUB h
    (isLUB_prod_pair (OrthomodularPoset.isLUB_orthJoin h.1)
      (OrthomodularPoset.isLUB_orthJoin h.2))).symm

/-- Second coordinate of an orthogonal join in `α × β`. -/
@[simp, grind =] theorem snd_orthJoin {p q : α × β} (h : Orthogonal p q) :
    (OrthomodularPoset.orthJoin h).2 = OrthomodularPoset.orthJoin h.2 :=
  (congrArg Prod.snd <| OrthomodularPoset.eq_orthJoin_of_isLUB h
    (isLUB_prod_pair (OrthomodularPoset.isLUB_orthJoin h.1)
      (OrthomodularPoset.isLUB_orthJoin h.2))).symm

/-- First coordinate of a relative orthogonal difference in `α × β`. -/
@[simp, grind =] theorem fst_orthDiff {p q : α × β} (h : p ≤ q) :
    (OrthomodularPoset.orthDiff h).1 = OrthomodularPoset.orthDiff h.1 :=
  (congrArg Prod.fst <| OrthomodularPoset.eq_orthDiff_of_orthogonal_isLUB
    (d := (OrthomodularPoset.orthDiff h.1, OrthomodularPoset.orthDiff h.2)) h
    (orthogonal_iff.mpr ⟨OrthomodularPoset.orthogonal_orthDiff h.1,
      OrthomodularPoset.orthogonal_orthDiff h.2⟩)
    (isLUB_prod_pair (OrthomodularPoset.isLUB_orthDiff h.1)
      (OrthomodularPoset.isLUB_orthDiff h.2))).symm

/-- Second coordinate of a relative orthogonal difference in `α × β`. -/
@[simp, grind =] theorem snd_orthDiff {p q : α × β} (h : p ≤ q) :
    (OrthomodularPoset.orthDiff h).2 = OrthomodularPoset.orthDiff h.2 :=
  (congrArg Prod.snd <| OrthomodularPoset.eq_orthDiff_of_orthogonal_isLUB
    (d := (OrthomodularPoset.orthDiff h.1, OrthomodularPoset.orthDiff h.2)) h
    (orthogonal_iff.mpr ⟨OrthomodularPoset.orthogonal_orthDiff h.1,
      OrthomodularPoset.orthogonal_orthDiff h.2⟩)
    (isLUB_prod_pair (OrthomodularPoset.isLUB_orthDiff h.1)
      (OrthomodularPoset.isLUB_orthDiff h.2))).symm

end OrthomodularPoset
end Prod

namespace ModularM
open _root_.ModularM
variable {κ : Type*}

/-- Canonical pair-swapping orthocomplementation on `ModularM (κ ⊕ κ)`. -/
instance instComplSum : Compl (_root_.ModularM (κ ⊕ κ)) where compl := pairInv

/-- Orthocomplement of `ModularM.bot` in `ModularM (κ ⊕ κ)`. -/
@[simp, grind =] lemma compl_bot_sum : (bot : _root_.ModularM (κ ⊕ κ))ᶜ = top := by rfl

/-- Orthocomplement of `ModularM.top` in `ModularM (κ ⊕ κ)`. -/
@[simp, grind =] lemma compl_top_sum : (top : _root_.ModularM (κ ⊕ κ))ᶜ = bot := by rfl

/-- Orthocomplement of `atom (Sum.inl i)` in `ModularM (κ ⊕ κ)`. -/
@[simp, grind =] lemma compl_atom_inl (i : κ) :
    (atom (Sum.inl i) : _root_.ModularM (κ ⊕ κ))ᶜ = atom (Sum.inr i) := by rfl

/-- Orthocomplement of `atom (Sum.inr i)` in `ModularM (κ ⊕ κ)`. -/
@[simp, grind =] lemma compl_atom_inr (i : κ) :
    (atom (Sum.inr i) : _root_.ModularM (κ ⊕ κ))ᶜ = atom (Sum.inl i) := by rfl

/-- `ModularM (κ ⊕ κ)` equipped with pair-swapping orthocomplementation is an `Ortholattice`. -/
noncomputable instance instOrtholatticeSum : _root_.Ortholattice (_root_.ModularM (κ ⊕ κ)) where
  compl_compl := pairInv_pairInv
  compl_anti h := pairInv_antitone h
  inf_compl_eq_bot x := by
    rcases x with _ | (i | i) | _
    exacts [bot_inf top, atom_inf_atom_of_ne Sum.inl_ne_inr,
      atom_inf_atom_of_ne Sum.inr_ne_inl, top_inf bot]
  sup_compl_eq_top x := by
    rcases x with _ | (i | i) | _
    exacts [bot_sup top, atom_sup_atom_of_ne Sum.inl_ne_inr,
      atom_sup_atom_of_ne Sum.inr_ne_inl, top_sup bot]

/-- `ModularM (κ ⊕ κ)` is a `ComplOrthomodularLattice` (the horizontal sum `MO_k`). -/
noncomputable instance instComplOrthomodularLatticeSum :
    ComplOrthomodularLattice (_root_.ModularM (κ ⊕ κ)) where
  orthomodular {x y} hxy := by
    rcases le_def.mp hxy with rfl | rfl | rfl
    · have hc : (bot : _root_.ModularM (κ ⊕ κ))ᶜ = top := rfl
      rw [hc, bot_sup, inf_top]
    · rw [top_inf]
      rcases x with _ | (i | i) | _
      exacts [(bot_sup top).symm, (atom_sup_atom_of_ne Sum.inl_ne_inr).symm,
        (atom_sup_atom_of_ne Sum.inr_ne_inl).symm, (top_sup bot).symm]
    · rw [_root_.Ortholattice.inf_compl_eq_bot, sup_bot_eq]

private lemma commutes_of_subsingleton [Subsingleton κ] (x y : _root_.ModularM (κ ⊕ κ)) :
    _root_.Ortholattice.Commutes x y := by
  have hinl : ∀ j : κ, _root_.Ortholattice.Commutes x (atom (Sum.inl j)) := fun j ↦ by
    rcases x with _ | (i | i) | _
    · exact _root_.Ortholattice.Commutes.bot_left _
    · exact Subsingleton.elim i j ▸ _root_.Ortholattice.Commutes.refl _
    · exact Subsingleton.elim i j ▸
        (_root_.Ortholattice.Commutes.refl (atom (Sum.inl j) : _root_.ModularM (κ ⊕ κ))).compl_left
    · exact _root_.Ortholattice.Commutes.top_left _
  rcases y with _ | (j | j) | _
  exacts [_root_.Ortholattice.Commutes.bot_right x, hinl j, (hinl j).compl_right,
    _root_.Ortholattice.Commutes.top_right x]

/-- Whenever `[Subsingleton κ]`, `ModularM (κ ⊕ κ)` satisfies the distributive law. -/
theorem distrib_of_subsingleton [Subsingleton κ] (x y z : _root_.ModularM (κ ⊕ κ)) :
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) :=
  _root_.Ortholattice.inf_sup_eq_of_commutes
    (commutes_of_subsingleton x y) (commutes_of_subsingleton x z)

/-- Whenever `[Subsingleton κ]` (in particular `[Unique κ]`), `ModularM (κ ⊕ κ)` is Boolean. -/
noncomputable instance instBooleanAlgebraSum [Subsingleton κ] :
    BooleanAlgebra (_root_.ModularM (κ ⊕ κ)) where
  le_top _ := le_top
  bot_le _ := bot_le
  le_sup_inf x y z := by
    have hc := congrArg Compl.compl (distrib_of_subsingleton xᶜ yᶜ zᶜ)
    simpa only [_root_.Ortholattice.compl_inf, _root_.Ortholattice.compl_sup,
      _root_.Ortholattice.compl_compl] using hc.ge
  inf_compl_le_bot x := (_root_.Ortholattice.inf_compl_eq_bot x).le
  top_le_sup_compl x := (_root_.Ortholattice.sup_compl_eq_top x).ge

/-- Whenever `[Nontrivial κ]` (`MO_k` for `k ≥ 2`), `ModularM (κ ⊕ κ)` is non-distributive. -/
theorem not_distrib_of_nontrivial [Nontrivial κ] :
    ¬ ∀ x y z : _root_.ModularM (κ ⊕ κ), x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  intro hdist
  obtain ⟨i, j, hij⟩ := exists_pair_ne κ
  have h := hdist (atom (Sum.inl i)) (atom (Sum.inr i)) (atom (Sum.inl j))
  rw [atom_sup_atom_of_ne Sum.inr_ne_inl, inf_top, atom_inf_atom_of_ne Sum.inl_ne_inr,
    atom_inf_atom_of_ne (Sum.inl_injective.ne hij), bot_sup] at h
  nomatch h

private lemma orthogonal_sum_cases {x y : _root_.ModularM (κ ⊕ κ)} (hxy : Orthogonal x y) :
    x = bot ∨ y = bot ∨ (∃ i : κ, x = atom (Sum.inl i) ∧ y = atom (Sum.inr i)) ∨
      (∃ i : κ, x = atom (Sum.inr i) ∧ y = atom (Sum.inl i)) := by
  rw [Orthoposet.orthogonal_iff] at hxy
  rcases x with _ | (i | i) | _ <;> rcases y with _ | (j | j) | _
  all_goals first
    | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | (rcases le_def.mp hxy with h | h | h <;> first | (cases atom.inj h; simp) | nomatch h)

/-- Canonical two-valued state on `ModularM (κ ⊕ κ)` supported on `top` and `atom (Sum.inl i)`. -/
def inlTwoValuedState : Orthoposet.TwoValuedState (_root_.ModularM (κ ⊕ κ)) where
  toFun | bot => 0 | atom (Sum.inl _) => 1 | atom (Sum.inr _) => 0 | top => 1
  apply_eq_zero_or_one' x := by rcases x with _ | (i | i) | _ <;> simp
  map_top' := rfl
  monotone' x y hxy := by
    rcases le_def.mp hxy with rfl | rfl | rfl
    · exact Nat.zero_le _
    · rcases x with _ | (i | i) | _ <;> simp
    · exact le_rfl
  map_orthogonal_isLUB' {x y z} hxy hz := by
    obtain rfl := hz.unique isLUB_pair
    rcases orthogonal_sum_cases hxy with rfl | rfl | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · rw [bot_sup]; exact (Nat.zero_add _).symm
    · rw [sup_bot]; rfl
    · rw [atom_sup_atom_of_ne Sum.inl_ne_inr]; rfl
    · rw [atom_sup_atom_of_ne Sum.inr_ne_inl]; rfl

/-- `ModularM.inlTwoValuedState` sends `bot` to `0`. -/
@[simp, grind =] lemma inlTwoValuedState_bot :
    inlTwoValuedState (bot : _root_.ModularM (κ ⊕ κ)) = 0 := by rfl

/-- `ModularM.inlTwoValuedState` sends `top` to `1`. -/
@[simp, grind =] lemma inlTwoValuedState_top :
    inlTwoValuedState (top : _root_.ModularM (κ ⊕ κ)) = 1 := by rfl

/-- `ModularM.inlTwoValuedState` sends `atom (Sum.inl i)` to `1`. -/
@[simp, grind =] lemma inlTwoValuedState_atom_inl (i : κ) :
    inlTwoValuedState (atom (Sum.inl i) : _root_.ModularM (κ ⊕ κ)) = 1 := by rfl

/-- `ModularM.inlTwoValuedState` sends `atom (Sum.inr i)` to `0`. -/
@[simp, grind =] lemma inlTwoValuedState_atom_inr (i : κ) :
    inlTwoValuedState (atom (Sum.inr i) : _root_.ModularM (κ ⊕ κ)) = 0 := by rfl

/-- No horizontal sum `ModularM (κ ⊕ κ)` with `[Nontrivial κ]` is orthoposet-isomorphic to any
Boolean algebra `B`. -/
theorem isEmpty_orthoposetIso_of_booleanAlgebra {B : Type*} [Nontrivial κ] [BooleanAlgebra B] :
    IsEmpty (OrthoposetIso (_root_.ModularM (κ ⊕ κ)) B) :=
  ⟨fun e ↦ not_distrib_of_nontrivial fun x y z ↦ e.toOrderIso.injective (by
    rw [e.toOrderIso.map_inf, e.toOrderIso.map_sup, inf_sup_left, ← e.toOrderIso.map_inf,
      ← e.toOrderIso.map_inf, ← e.toOrderIso.map_sup])⟩

end ModularM

namespace BenzeneO6
open _root_.BenzeneO6

/-- In the benzene orthoposet `BenzeneO6`, `a` and `b` are orthogonal (`a ≤ bᶜ`). -/
theorem orthogonal_a_b : Orthogonal _root_.BenzeneO6.a _root_.BenzeneO6.b := by rfl

/-- In `BenzeneO6`, the orthogonal pair `{a, b}` has least upper bound `⊤`. -/
theorem isLUB_a_b_top : IsLUB {_root_.BenzeneO6.a, _root_.BenzeneO6.b} (⊤ : _root_.BenzeneO6) :=
  (show _root_.BenzeneO6.a ⊔ _root_.BenzeneO6.b = ⊤ from rfl) ▸ isLUB_pair

/-- Non-uniqueness of orthogonal relative complements in `BenzeneO6` witnessed by `b ≠ aᶜ`. -/
theorem exists_ne_orthogonal_isLUB_top :
    ∃ d₁ d₂ : _root_.BenzeneO6, d₁ ≠ d₂ ∧
      Orthogonal _root_.BenzeneO6.a d₁ ∧ IsLUB {_root_.BenzeneO6.a, d₁} ⊤ ∧
      Orthogonal _root_.BenzeneO6.a d₂ ∧ IsLUB {_root_.BenzeneO6.a, d₂} ⊤ :=
  ⟨_root_.BenzeneO6.b, _root_.BenzeneO6.aᶜ, by decide, orthogonal_a_b, isLUB_a_b_top,
    Orthoposet.orthogonal_self_compl _root_.BenzeneO6.a,
    Orthoposet.isLUB_compl _root_.BenzeneO6.a⟩

end BenzeneO6

namespace OrthoposetHom
section GeneralOrthoposet
variable {α β : Type*} [Orthoposet α] [Orthoposet β]

/-- Dual greatest-lower-bound preservation when `xᶜ` and `yᶜ` are orthogonal. -/
theorem map_compl_orthogonal_isGLB (f : OrthoposetHom α β) {x y w : α}
    (hxy : Orthogonal xᶜ yᶜ) (hw : IsGLB {x, y} w) : IsGLB {f x, f y} (f w) := by
  have hlub : IsLUB {xᶜ, yᶜ} wᶜ :=
    Orthoposet.isLUB_pair_compl_iff_isGLB.mpr
      (by simpa only [Orthoposet.compl_compl] using hw)
  have hflub : IsLUB {(f x)ᶜ, (f y)ᶜ} (f w)ᶜ := by
    simpa only [f.map_compl] using f.map_orthogonal_isLUB hxy hlub
  simpa only [Orthoposet.compl_compl] using Orthoposet.isLUB_pair_compl_iff_isGLB.mp hflub

end GeneralOrthoposet

section OrthomodularDomain
variable {α β : Type*} [OrthomodularPoset α] [Orthoposet β]

/-- For `h : x ≤ y` in an orthomodular poset `α`, `f (orthDiff h)` is the greatest lower bound of
`{f y, (f x)ᶜ}` in `β`. -/
theorem isGLB_map_orthDiff (f : OrthoposetHom α β) {x y : α} (h : x ≤ y) :
    IsGLB {f y, (f x)ᶜ} (f (OrthomodularPoset.orthDiff h)) := by
  have horth : Orthogonal yᶜ xᶜᶜ := by
    rw [Orthoposet.orthogonal_iff, Orthoposet.compl_compl,
      Orthoposet.compl_le_compl_iff]
    exact h
  simpa only [f.map_compl] using
    f.map_compl_orthogonal_isGLB horth (OrthomodularPoset.isGLB_orthDiff h)

/-- An orthoposet morphism out of an orthomodular poset preserves least upper bounds of finite
pairwise-orthogonal subsets. -/
theorem map_finset_pairwise_orthogonal_isLUB (f : OrthoposetHom α β) {t : Finset α} {z : α}
    (ht : (t : Set α).Pairwise Orthogonal) (hz : IsLUB (t : Set α) z) :
    IsLUB (f '' (t : Set α)) (f z) := by
  classical
  induction t using Finset.induction_on generalizing z with
  | empty => rw [Finset.coe_empty] at hz; obtain rfl := hz.unique isLUB_empty; simp
  | insert a r har ih =>
    rw [Finset.coe_insert] at ht hz ⊢
    obtain ⟨hr, hau, hzu⟩ := OrthomodularPoset.insert_finsetOrthJoin_aux har ht hz
    rw [Set.image_insert_eq]
    exact (Orthoposet.isLUB_insert_iff_isLUB_pair
      (ih hr (OrthomodularPoset.isLUB_finsetOrthJoin hr))).mpr (f.map_orthogonal_isLUB hau hzu)

end OrthomodularDomain
end OrthoposetHom

namespace Orthoposet.TwoValuedState
section GeneralOrthoposet
variable {α : Type*} [Orthoposet α]

/-- Every two-valued state on an orthoposet induces a `Bool`-valued orthoposet morphism. -/
def toOrthoposetHomBool (s : TwoValuedState α) : OrthoposetHom α Bool where
  toFun x := decide (s x = 1)
  monotone' x y hxy := by
    dsimp only
    have hle : s x ≤ s y := s.mono hxy
    rcases s.apply_eq_zero_or_one x with hx | hx <;>
      rcases s.apply_eq_zero_or_one y with hy | hy <;>
      simp_all
  map_top' := by rw [s.map_top]; rfl
  map_compl' x := by
    have hxc : s xᶜ = 1 - s x := s.apply_compl x
    rcases s.apply_eq_zero_or_one x with hx | hx <;> (rw [hxc, hx]; rfl)
  map_orthogonal_isLUB' {x y z} hxy hz := by
    have hsum : s z = s x + s y := s.map_orthogonal_isLUB hxy hz
    have hle : s z ≤ 1 := s.apply_le_one z
    have hsup : decide (s z = 1) = (decide (s x = 1) ⊔ decide (s y = 1)) := by
      rcases s.apply_eq_zero_or_one x with hx | hx <;>
        rcases s.apply_eq_zero_or_one y with hy | hy <;>
        rcases s.apply_eq_zero_or_one z with hz' | hz' <;>
        first | omega | (rw [hx, hy, hz']; rfl)
    rw [hsup]; exact isLUB_pair

/-- Every `Bool`-valued orthoposet morphism on an orthoposet defines a two-valued state. -/
def ofOrthoposetHomBool (f : OrthoposetHom α Bool) : TwoValuedState α where
  toFun x := if f x then 1 else 0
  apply_eq_zero_or_one' x := by cases f x <;> simp
  map_top' := by rw [f.map_top]; rfl
  monotone' x y hxy := by
    dsimp only
    cases hfx : f x <;> cases hfy : f y
    · exact le_rfl
    · exact Nat.zero_le 1
    · exact absurd (hfx ▸ hfy ▸ f.mono hxy) (by decide)
    · exact le_rfl
  map_orthogonal_isLUB' {x y z} hxy hz := by
    have horth : Orthogonal (f x) (f y) := f.map_orthogonal hxy
    rw [Orthoposet.orthogonal_iff] at horth
    rw [(f.map_orthogonal_isLUB hxy hz).unique isLUB_pair]
    cases hfx : f x <;> cases hfy : f y <;>
      first | rfl | (rw [hfx, hfy] at horth; exact absurd horth (by decide))

/-- Canonical equivalence `TwoValuedState α ≃ OrthoposetHom α Bool` on any orthoposet. -/
def equivOrthoposetHomBool : TwoValuedState α ≃ OrthoposetHom α Bool where
  toFun := toOrthoposetHomBool
  invFun := ofOrthoposetHomBool
  left_inv s := by
    ext x; change (if decide (s x = 1) = true then 1 else 0) = s x
    rcases s.apply_eq_zero_or_one x with hx | hx <;> simp [hx]
  right_inv f := by
    ext x; change decide ((if f x = true then 1 else 0) = 1) = f x
    rcases Bool.eq_false_or_eq_true (f x) with hfx | hfx <;> simp [hfx]

/-- Pointwise evaluation of `TwoValuedState.equivOrthoposetHomBool`. -/
@[simp, grind =] theorem equivOrthoposetHomBool_apply (s : TwoValuedState α) (x : α) :
    equivOrthoposetHomBool s x = decide (s x = 1) := by rfl

/-- Pointwise evaluation of `TwoValuedState.equivOrthoposetHomBool.symm`. -/
@[simp, grind =] theorem equivOrthoposetHomBool_symm_apply (f : OrthoposetHom α Bool) (x : α) :
    equivOrthoposetHomBool.symm f x = if f x then 1 else 0 := by rfl

end GeneralOrthoposet

section OrthomodularStates
variable {α : Type*} [OrthomodularPoset α]

/-- Finite pairwise-orthogonal additivity `s z = ∑ x ∈ t, s x` of a two-valued state. -/
theorem map_finset_pairwise_orthogonal_isLUB (s : TwoValuedState α) {t : Finset α} {z : α}
    (ht : (t : Set α).Pairwise Orthogonal) (hz : IsLUB (t : Set α) z) :
    s z = ∑ x ∈ t, s x := by
  classical
  induction t using Finset.induction_on generalizing z with
  | empty => rw [Finset.coe_empty] at hz; obtain rfl := hz.unique isLUB_empty; simp
  | insert a r har ih =>
    rw [Finset.coe_insert] at ht hz
    obtain ⟨hr, hau, hzu⟩ := OrthomodularPoset.insert_finsetOrthJoin_aux har ht hz
    rw [s.map_orthogonal_isLUB hau hzu, ih hr (OrthomodularPoset.isLUB_finsetOrthJoin hr),
      Finset.sum_insert har]

/-- Additivity of a two-valued state on `OrthomodularPoset.finsetOrthJoin`. -/
theorem map_finsetOrthJoin (s : TwoValuedState α) (t : Finset α)
    (ht : (t : Set α).Pairwise Orthogonal) :
    s (OrthomodularPoset.finsetOrthJoin t ht) = ∑ x ∈ t, s x :=
  s.map_finset_pairwise_orthogonal_isLUB ht (OrthomodularPoset.isLUB_finsetOrthJoin ht)

end OrthomodularStates
end Orthoposet.TwoValuedState

namespace OrthoposetHom
section SharpnessCounterexamples

/-- Underlying bijection from the six-element benzene ortholattice `BenzeneO6` to `MO_2`. -/
def benzeneToMO2 : _root_.BenzeneO6 → _root_.ModularM (Fin 2 ⊕ Fin 2)
  | .bot => .bot | .a => .atom (.inl 0) | .aCompl => .atom (.inr 0)
  | .b => .atom (.inl 1) | .bCompl => .atom (.inr 1) | .top => .top

/-- `benzeneToMO2` preserves `⊤`. -/
@[simp, grind =] lemma benzeneToMO2_top :
    benzeneToMO2 (⊤ : _root_.BenzeneO6) = (⊤ : _root_.ModularM (Fin 2 ⊕ Fin 2)) := by rfl

/-- `benzeneToMO2` commutes with orthocomplementation `ᶜ`. -/
@[simp, grind =] lemma benzeneToMO2_compl (x : _root_.BenzeneO6) :
    benzeneToMO2 xᶜ = (benzeneToMO2 x)ᶜ := by cases x <;> rfl

/-- `benzeneToMO2` preserves least upper bounds of all orthogonal pairs in `BenzeneO6`, showing
that preserving `⊤`, `ᶜ`, and orthogonal joins does not imply monotonicity on non-orthomodular
orthoposets. -/
theorem benzeneToMO2_map_orthogonal_isLUB {x y z : _root_.BenzeneO6} (hxy : Orthogonal x y)
    (hz : IsLUB {x, y} z) : IsLUB {benzeneToMO2 x, benzeneToMO2 y} (benzeneToMO2 z) := by
  obtain rfl := hz.unique isLUB_pair
  rw [Orthoposet.orthogonal_iff] at hxy
  have h01 : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≠ Sum.inl 1 := by decide
  have h10 : (Sum.inl (1 : Fin 2) : Fin 2 ⊕ Fin 2) ≠ Sum.inl 0 := by decide
  suffices hsup : benzeneToMO2 (x ⊔ y) = benzeneToMO2 x ⊔ benzeneToMO2 y by
    rw [hsup]; exact isLUB_pair
  cases x <;> cases y
  all_goals first
    | (dsimp only [benzeneToMO2]; rw [_root_.ModularM.bot_sup]; rfl)
    | (dsimp only [benzeneToMO2]; rw [_root_.ModularM.sup_bot]; rfl)
    | exact (_root_.ModularM.atom_sup_atom_of_ne Sum.inl_ne_inr).symm
    | exact (_root_.ModularM.atom_sup_atom_of_ne Sum.inr_ne_inl).symm
    | exact (_root_.ModularM.atom_sup_atom_of_ne h01).symm
    | exact (_root_.ModularM.atom_sup_atom_of_ne h10).symm
    | nomatch hxy

/-- The map `benzeneToMO2` is bijective. -/
theorem bijective_benzeneToMO2 : Function.Bijective benzeneToMO2 := by
  let inv : _root_.ModularM (Fin 2 ⊕ Fin 2) → _root_.BenzeneO6 := fun
    | .bot => .bot | .atom (.inl 0) => .a | .atom (.inr 0) => .aCompl
    | .atom (.inl 1) => .b | .atom (.inr 1) => .bCompl | .top => .top
  have hleft : Function.LeftInverse inv benzeneToMO2 := fun x ↦ by cases x <;> rfl
  have hright : Function.RightInverse inv benzeneToMO2 := fun y ↦ by
    rcases y with _ | (i | i) | _ <;> (try fin_cases i) <;> rfl
  exact ⟨hleft.injective, hright.surjective⟩

/-- The bijection `benzeneToMO2` is not monotone, showing that monotonicity is non-redundant in
`OrthoposetHom` on non-orthomodular orthoposets. -/
theorem not_monotone_benzeneToMO2 : ¬ Monotone benzeneToMO2 := by
  intro hmono
  have hle := hmono (show _root_.BenzeneO6.a ≤ _root_.BenzeneO6.bCompl from rfl)
  rw [benzeneToMO2, benzeneToMO2, _root_.ModularM.le_def] at hle
  rcases hle with h | h | h <;> nomatch h

/-- There exist orthogonal elements of `BenzeneO6` whose images under `benzeneToMO2` are not
orthogonal in `MO_2`. -/
theorem exists_orthogonal_not_map_orthogonal_benzeneToMO2 :
    ∃ x y : _root_.BenzeneO6, Orthogonal x y ∧
      ¬ Orthogonal (benzeneToMO2 x) (benzeneToMO2 y) := by
  refine ⟨_root_.BenzeneO6.a, _root_.BenzeneO6.b, BenzeneO6.orthogonal_a_b, fun horth ↦ ?_⟩
  rw [Orthoposet.orthogonal_iff, benzeneToMO2, benzeneToMO2,
    ModularM.compl_atom_inl, _root_.ModularM.le_def] at horth
  rcases horth with h | h | h <;> nomatch h

/-- Composing `ModularM.inlTwoValuedState` with `benzeneToMO2` violates orthogonal additivity on
`BenzeneO6.a, BenzeneO6.b`. -/
theorem comp_benzeneToMO2_not_orthogonal_additive :
    let s : Orthoposet.TwoValuedState (_root_.ModularM (Fin 2 ⊕ Fin 2)) :=
      ModularM.inlTwoValuedState
    Orthogonal _root_.BenzeneO6.a _root_.BenzeneO6.b ∧
      IsLUB {_root_.BenzeneO6.a, _root_.BenzeneO6.b} (⊤ : _root_.BenzeneO6) ∧
      (s ∘ benzeneToMO2) (⊤ : _root_.BenzeneO6) ≠
        (s ∘ benzeneToMO2) _root_.BenzeneO6.a + (s ∘ benzeneToMO2) _root_.BenzeneO6.b := by
  refine ⟨BenzeneO6.orthogonal_a_b, BenzeneO6.isLUB_a_b_top, ?_⟩
  simp [Function.comp_apply, benzeneToMO2, ModularM.inlTwoValuedState_top]

/-- The bijection `benzeneToMO2` does not underlie any `OrthoposetHom`. -/
theorem not_exists_orthoposetHom_benzeneToMO2 :
    ¬ ∃ f : OrthoposetHom _root_.BenzeneO6 (_root_.ModularM (Fin 2 ⊕ Fin 2)),
      ∀ x : _root_.BenzeneO6, f x = benzeneToMO2 x := by
  rintro ⟨f, hf⟩
  exact not_monotone_benzeneToMO2 fun x y hxy ↦ by rw [← hf x, ← hf y]; exact f.mono hxy

/-- There is no orthoposet isomorphism between `BenzeneO6` and `ModularM (Fin 2 ⊕ Fin 2)`. -/
theorem isEmpty_orthoposetIso_benzeneO6_mo2 :
    IsEmpty (OrthoposetIso _root_.BenzeneO6 (_root_.ModularM (Fin 2 ⊕ Fin 2))) :=
  OrthoposetIso.isEmpty_benzeneO6_of_orthomodularPoset

/-- Underlying bijection from `MO_3` (`ModularM (Fin 3 ⊕ Fin 3)`) to `Set (Fin 3)`. -/
def mo3ToPowersetFin3 : _root_.ModularM (Fin 3 ⊕ Fin 3) → Set (Fin 3)
  | .bot => ∅ | .atom (.inl i) => {i} | .atom (.inr i) => ({i} : Set (Fin 3))ᶜ | .top => Set.univ

/-- Explicit bijective orthoposet morphism `ModularM (Fin 3 ⊕ Fin 3) → Set (Fin 3)` sending
`atom (Sum.inl i)` to `{i}` and `atom (Sum.inr i)` to `{i}ᶜ`. -/
def mo3ToPowersetFin3Hom : OrthoposetHom (_root_.ModularM (Fin 3 ⊕ Fin 3)) (Set (Fin 3)) where
  toFun := mo3ToPowersetFin3
  monotone' x y hxy := by
    rcases _root_.ModularM.le_def.mp hxy with rfl | rfl | rfl
    · exact Set.empty_subset _
    · exact Set.subset_univ _
    · exact le_rfl
  map_top' := rfl
  map_compl' x := by rcases x with _ | (i | i) | _ <;> simp [mo3ToPowersetFin3]
  map_orthogonal_isLUB' {x y z} hxy hz := by
    obtain rfl := hz.unique isLUB_pair
    suffices hsup : mo3ToPowersetFin3 (x ⊔ y) = mo3ToPowersetFin3 x ⊔ mo3ToPowersetFin3 y by
      rw [hsup]; exact isLUB_pair
    rcases ModularM.orthogonal_sum_cases hxy with rfl | rfl | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · rw [_root_.ModularM.bot_sup]; simp [mo3ToPowersetFin3]
    · rw [_root_.ModularM.sup_bot]; simp [mo3ToPowersetFin3]
    · rw [_root_.ModularM.atom_sup_atom_of_ne Sum.inl_ne_inr]; simp [mo3ToPowersetFin3]
    · rw [_root_.ModularM.atom_sup_atom_of_ne Sum.inr_ne_inl]; simp [mo3ToPowersetFin3]

/-- Definitional equality identifying coercion of `mo3ToPowersetFin3Hom` with
`mo3ToPowersetFin3`. -/
lemma mo3ToPowersetFin3Hom_def :
    (mo3ToPowersetFin3Hom : _root_.ModularM (Fin 3 ⊕ Fin 3) → Set (Fin 3)) =
      mo3ToPowersetFin3 := by rfl

/-- Evaluation of `mo3ToPowersetFin3Hom` at `ModularM.bot`. -/
@[simp, grind =] lemma mo3ToPowersetFin3Hom_bot : mo3ToPowersetFin3Hom .bot = ∅ := by rfl

/-- Evaluation of `mo3ToPowersetFin3Hom` at `ModularM.top`. -/
@[simp, grind =] lemma mo3ToPowersetFin3Hom_top : mo3ToPowersetFin3Hom .top = Set.univ := by rfl

/-- Evaluation of `mo3ToPowersetFin3Hom` at `atom (Sum.inl i)`. -/
@[simp, grind =] lemma mo3ToPowersetFin3Hom_atom_inl (i : Fin 3) :
    mo3ToPowersetFin3Hom (.atom (.inl i)) = {i} := by rfl

/-- Evaluation of `mo3ToPowersetFin3Hom` at `atom (Sum.inr i)`. -/
@[simp, grind =] lemma mo3ToPowersetFin3Hom_atom_inr (i : Fin 3) :
    mo3ToPowersetFin3Hom (.atom (.inr i)) = ({i} : Set (Fin 3))ᶜ := by rfl

private noncomputable def powersetFin3ToMO3 (s : Set (Fin 3)) :
    _root_.ModularM (Fin 3 ⊕ Fin 3) := by
  classical
  exact if (0 : Fin 3) ∈ s then
    if (1 : Fin 3) ∈ s then (if (2 : Fin 3) ∈ s then .top else .atom (.inr 2))
    else (if (2 : Fin 3) ∈ s then .atom (.inr 1) else .atom (.inl 0))
  else
    if (1 : Fin 3) ∈ s then (if (2 : Fin 3) ∈ s then .atom (.inr 0) else .atom (.inl 1))
    else (if (2 : Fin 3) ∈ s then .atom (.inl 2) else .bot)

/-- The orthoposet morphism `mo3ToPowersetFin3Hom` is bijective. -/
theorem bijective_mo3ToPowersetFin3Hom : Function.Bijective mo3ToPowersetFin3Hom := by
  have hleft : Function.LeftInverse powersetFin3ToMO3 mo3ToPowersetFin3Hom := fun x ↦ by
    rcases x with _ | (i | i) | _ <;> (try fin_cases i) <;> simp [powersetFin3ToMO3]
  have hright : Function.RightInverse powersetFin3ToMO3 mo3ToPowersetFin3Hom := fun s ↦ by
    classical
    by_cases h0 : (0 : Fin 3) ∈ s <;> by_cases h1 : (1 : Fin 3) ∈ s <;>
      by_cases h2 : (2 : Fin 3) ∈ s <;>
      (simp only [powersetFin3ToMO3, h0, h1, h2, ite_true, ite_false];
        ext k; fin_cases k <;> simp [h0, h1, h2])
  exact ⟨hleft.injective, hright.surjective⟩

/-- The set-theoretic inverse of `mo3ToPowersetFin3Hom` is not monotone. -/
theorem not_monotone_symm_mo3ToPowersetFin3Hom :
    ¬ Monotone (Equiv.ofBijective mo3ToPowersetFin3Hom bijective_mo3ToPowersetFin3Hom).symm := by
  intro hmono
  let e := Equiv.ofBijective mo3ToPowersetFin3Hom bijective_mo3ToPowersetFin3Hom
  have he0 : e.symm {0} = _root_.ModularM.atom (Sum.inl 0) :=
    e.symm_apply_eq.mpr (mo3ToPowersetFin3Hom_atom_inl 0).symm
  have he1 : e.symm ({1} : Set (Fin 3))ᶜ = _root_.ModularM.atom (Sum.inr 1) :=
    e.symm_apply_eq.mpr (mo3ToPowersetFin3Hom_atom_inr 1).symm
  have hsub : ({0} : Set (Fin 3)) ≤ ({1} : Set (Fin 3))ᶜ := fun k hk ↦ by
    rw [Set.mem_singleton_iff.mp hk]; decide
  have hle : e.symm {0} ≤ e.symm ({1} : Set (Fin 3))ᶜ := hmono hsub
  rw [he0, he1, _root_.ModularM.le_def] at hle
  rcases hle with h | h | h <;> nomatch h

/-- The set-theoretic inverse of `mo3ToPowersetFin3Hom` is not an orthoposet morphism. -/
theorem not_exists_orthoposetHom_symm_mo3ToPowersetFin3Hom :
    ¬ ∃ g : OrthoposetHom (Set (Fin 3)) (_root_.ModularM (Fin 3 ⊕ Fin 3)),
      ∀ s : Set (Fin 3),
        g s = (Equiv.ofBijective mo3ToPowersetFin3Hom bijective_mo3ToPowersetFin3Hom).symm s := by
  rintro ⟨g, hg⟩
  refine not_monotone_symm_mo3ToPowersetFin3Hom fun a b hab ↦ ?_
  rw [← hg a, ← hg b]; exact g.mono hab

/-- There is no orthoposet isomorphism between `ModularM (Fin 3 ⊕ Fin 3)` and `Set (Fin 3)`. -/
theorem isEmpty_orthoposetIso_mo3_powersetFin3 :
    IsEmpty (OrthoposetIso (_root_.ModularM (Fin 3 ⊕ Fin 3)) (Set (Fin 3))) :=
  ModularM.isEmpty_orthoposetIso_of_booleanAlgebra

end SharpnessCounterexamples
end OrthoposetHom

end PaperLib
