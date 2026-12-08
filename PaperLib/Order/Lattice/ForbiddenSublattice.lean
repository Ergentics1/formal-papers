module

public import PaperLib.Algebra.Universal.DuallyBrouwerian
public import PaperLib.Order.Lattice.IteratedOrdinalSum
public import PaperLib.Order.Lattice.ModularHeightTwo
public import PaperLib.Order.Lattice.Pentagon
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Forbidden Sublattice Characterizations of Modular and Distributive Lattices

Dedekind–Birkhoff forbidden sublattice characterizations of modular and distributive lattices,
reusing `PaperLib.IsDistribLattice` and `PaperLib.DiamondM3`
(`PaperLib.Algebra.Universal.DuallyBrouwerian`), `PentagonN5`
(`PaperLib.Order.Lattice.IteratedOrdinalSum` and `PaperLib.Order.Lattice.Pentagon`), and
`ModularM` (`PaperLib.Order.Lattice.ModularHeightTwo`).

## Main declarations

- `not_isDistribLattice_iff`, `not_isModularLattice_iff`, `Sublattice.instIsModularLatticeCoe`,
  `Sublattice.instIsDistribLatticeCoe`, `OrderIso.isModularLattice`,
  `OrderIso.isModularLattice_iff`, `exists_sublattice_orderIso_iff_exists_injective_latticeHom`.
- `PentagonN5.card`, `PentagonN5.a_lt_b`, `PentagonN5.not_isDistribLattice`,
  `ModularM.not_isDistribLattice_fin_three`, `DiamondM3.orderIsoModularMFinThree`.
- `pentagonLower`, `pentagonUpper`, `pentagonBot`, `pentagonTop`, `pentagonBot_eq_inf`,
  `pentagonTop_eq_sup`, `pentagonSublattice`, `pentagonSublatticeOrderIso`,
  `not_isModularLattice_iff_exists_sublattice_pentagonN5`,
  `isModularLattice_iff_forall_sublattice_pentagonN5`.
- `birkhoffBot`, `birkhoffTop`, `birkhoffAtom₁`, `birkhoffAtom₂`, `birkhoffAtom₃`,
  `birkhoffAtom₁_rotate`, `birkhoffAtom₂_rotate`, `birkhoffAtom₃_rotate`,
  `birkhoffAtom₁_eq_inf_birkhoffTop`, `inf_birkhoffBot_left`,
  `diamondSublattice`, `diamondSublatticeOrderIso`,
  `not_isDistribLattice_iff_exists_sublattice_modularM_of_isModularLattice`,
  `not_isDistribLattice_iff_exists_sublattice_pentagonN5_or_modularM`,
  `isDistribLattice_iff_forall_sublattice_pentagonN5_and_modularM`.
- `submodule_zmod2_prod_lines_diamond`, `not_isDistribLattice_submodule_zmod2_prod`,
  `exists_sublattice_modularM_submodule_zmod2_prod`.
-/

@[expose] public section

open PaperLib (IsDistribLattice isDistribLattice_iff_inf_sup_left)

/-! ### 1. Negated Distributivity and Modularity Criteria & Inheritance -/

section CriteriaAndInheritance

/-- A lattice `L` fails `IsDistribLattice` iff `(d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f)` for some
`d, e, f : L`. -/
theorem not_isDistribLattice_iff {L : Type*} [Lattice L] :
    ¬ IsDistribLattice L ↔ ∃ d e f : L, (d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f) := by
  rw [isDistribLattice_iff_inf_sup_left]; push Not
  refine exists_congr fun d ↦ exists_congr fun e ↦ exists_congr fun f ↦ ?_
  have hle : (d ⊓ e) ⊔ (d ⊓ f) ≤ d ⊓ (e ⊔ f) :=
    sup_le (inf_le_inf_left d le_sup_left) (inf_le_inf_left d le_sup_right)
  exact ⟨fun hne ↦ lt_of_le_of_ne hle hne.symm, fun hlt ↦ hlt.ne'⟩

/-- A lattice `L` fails `IsModularLattice` iff `f < d` and `(d ⊓ e) ⊔ f < d ⊓ (e ⊔ f)` for some
`d, e, f : L`. -/
theorem not_isModularLattice_iff {L : Type*} [Lattice L] :
    ¬ IsModularLattice L ↔ ∃ d e f : L, f < d ∧ (d ⊓ e) ⊔ f < d ⊓ (e ⊔ f) := by
  constructor
  · intro hnot
    have hex : ∃ x y z : L, x ≤ z ∧ ¬ (x ⊔ y) ⊓ z ≤ x ⊔ (y ⊓ z) := by
      by_contra! hall; exact hnot ⟨fun {x} y {z} hxz ↦ hall x y z hxz⟩
    obtain ⟨f, e, d, hfd, hnle⟩ := hex
    have hle : (d ⊓ e) ⊔ f ≤ d ⊓ (e ⊔ f) :=
      le_inf (sup_le inf_le_left hfd) (sup_le (inf_le_right.trans le_sup_left) le_sup_right)
    have hlt : (d ⊓ e) ⊔ f < d ⊓ (e ⊔ f) :=
      lt_of_le_not_ge hle fun hge ↦ hnle <| by
        simpa only [sup_comm f, inf_comm _ d, inf_comm e d] using hge
    have hne : f ≠ d := by
      rintro rfl; rw [sup_eq_right.mpr inf_le_left, inf_eq_left.mpr le_sup_right] at hlt
      exact lt_irrefl f hlt
    exact ⟨d, e, f, lt_of_le_of_ne hfd hne, hlt⟩
  · rintro ⟨d, e, f, hfd, hlt⟩ hmod
    let _ : IsModularLattice L := hmod
    exact hlt.not_ge <| by
      simpa only [sup_comm f, inf_comm _ d, inf_comm e d] using sup_inf_le_assoc_of_le e hfd.le

/-- Every sublattice of a modular lattice inherits `IsModularLattice`. -/
instance Sublattice.instIsModularLatticeCoe {L : Type*} [Lattice L] [IsModularLattice L]
    (K : Sublattice L) : IsModularLattice K where
  sup_inf_le_assoc_of_le {_} y {_} hxz := sup_inf_le_assoc_of_le (y : L) hxz

/-- Every sublattice of a distributive lattice (`IsDistribLattice`) inherits `IsDistribLattice`. -/
instance Sublattice.instIsDistribLatticeCoe {L : Type*} [Lattice L] [IsDistribLattice L]
    (K : Sublattice L) : IsDistribLattice K where
  le_sup_inf x y z := IsDistribLattice.le_sup_inf (x : L) (y : L) (z : L)

/-- Transfer `IsModularLattice` forward along an order isomorphism `e : L ≃o M`. -/
theorem OrderIso.isModularLattice {L M : Type*} [Lattice L] [Lattice M] [IsModularLattice L]
    (e : L ≃o M) : IsModularLattice M where
  sup_inf_le_assoc_of_le {_} y {_} hxz := by
    rw [← e.symm.le_iff_le, map_inf, map_sup, map_sup, map_inf]
    exact sup_inf_le_assoc_of_le (e.symm y) (e.symm.le_iff_le.mpr hxz)

/-- Order isomorphisms between lattices preserve and reflect `IsModularLattice`. -/
theorem OrderIso.isModularLattice_iff {L M : Type*} [Lattice L] [Lattice M] (e : L ≃o M) :
    IsModularLattice L ↔ IsModularLattice M :=
  ⟨fun _ ↦ e.isModularLattice, fun _ ↦ e.symm.isModularLattice⟩

/-- `L` contains a sublattice order-isomorphic to `M` iff there is an injective `LatticeHom M L`. -/
theorem exists_sublattice_orderIso_iff_exists_injective_latticeHom {L M : Type*}
    [Lattice L] [Lattice M] :
    (∃ K : Sublattice L, Nonempty (K ≃o M)) ↔ ∃ f : LatticeHom M L, Function.Injective f := by
  constructor
  · rintro ⟨K, ⟨e⟩⟩
    let isoHom : LatticeHom M K := LatticeHom.mk ⟨e.symm, e.symm.map_sup⟩ e.symm.map_inf
    exact ⟨K.subtype.comp isoHom, K.subtype_injective.comp e.symm.injective⟩
  · rintro ⟨f, hf⟩
    let g : M → (⊤ : Sublattice M).map f :=
      fun m ↦ ⟨f m, Sublattice.mem_map.mpr ⟨m, Sublattice.mem_top m, rfl⟩⟩
    have hg : Function.Bijective g :=
      ⟨fun x y hxy ↦ hf (Subtype.ext_iff.mp hxy), fun ⟨_, m, _, hm⟩ ↦ ⟨m, Subtype.ext hm⟩⟩
    refine ⟨(⊤ : Sublattice M).map f, ⟨OrderIso.symm
      { toEquiv := Equiv.ofBijective g hg
        map_rel_iff' := fun {x y} ↦ by
          simp only [Equiv.ofBijective_apply]; change f x ≤ f y ↔ x ≤ y
          rw [← sup_eq_right, ← map_sup, hf.eq_iff, sup_eq_right] }⟩⟩

private lemma orderIso_apply_of_symm {α β : Type*} [LE α] [LE β] {e : α ≃o β} {x : α} {y : β}
    (h : e.symm y = x) : e x = y := e.eq_symm_apply.mp h.symm

end CriteriaAndInheritance

/-! ### 2. Canonical Five-Element Pentagon `PentagonN5` and Diamond `ModularM (Fin 3)` -/

section PentagonAndDiamondModels

namespace PentagonN5
/-- `PentagonN5` has cardinality `5`. -/
@[simp, grind =] theorem card : Fintype.card PentagonN5 = 5 := card_pentagonN5

@[simp, grind =] lemma bot_sup (x : PentagonN5) : bot ⊔ x = x := by cases x <;> rfl

@[grind =] lemma sup_bot (x : PentagonN5) : x ⊔ bot = x := by cases x <;> rfl

@[grind =] lemma top_sup (x : PentagonN5) : top ⊔ x = top := by cases x <;> rfl

@[grind =] lemma sup_top (x : PentagonN5) : x ⊔ top = top := by cases x <;> rfl

@[grind =] lemma bot_inf (x : PentagonN5) : bot ⊓ x = bot := by cases x <;> rfl

@[grind =] lemma inf_bot (x : PentagonN5) : x ⊓ bot = bot := by cases x <;> rfl

@[simp, grind =] lemma top_inf (x : PentagonN5) : top ⊓ x = x := by cases x <;> rfl

@[grind =] lemma inf_top (x : PentagonN5) : x ⊓ top = x := by cases x <;> rfl

@[simp, grind =] lemma a_sup_b : (a : PentagonN5) ⊔ b = b := rfl

@[simp, grind =] lemma b_sup_a : (b : PentagonN5) ⊔ a = b := rfl

@[simp, grind =] lemma a_inf_b : (a : PentagonN5) ⊓ b = a := rfl

@[simp, grind =] lemma b_inf_a : (b : PentagonN5) ⊓ a = a := rfl

@[simp, grind =] lemma a_sup_c : (a : PentagonN5) ⊔ c = top := rfl

@[simp, grind =] lemma c_sup_a : (c : PentagonN5) ⊔ a = top := rfl

@[simp, grind =] lemma b_sup_c : (b : PentagonN5) ⊔ c = top := rfl

@[simp, grind =] lemma c_sup_b : (c : PentagonN5) ⊔ b = top := rfl

@[simp, grind =] lemma a_inf_c : (a : PentagonN5) ⊓ c = bot := rfl

@[simp, grind =] lemma c_inf_a : (c : PentagonN5) ⊓ a = bot := rfl

@[simp, grind =] lemma b_inf_c : (b : PentagonN5) ⊓ c = bot := rfl

@[simp, grind =] lemma c_inf_b : (c : PentagonN5) ⊓ b = bot := rfl

/-- Strict order `a < b` on the two-element side chain of `PentagonN5`. -/
theorem a_lt_b : (a : PentagonN5) < b := by decide

/-- The five-element pentagon lattice `PentagonN5` is not distributive. -/
theorem not_isDistribLattice : ¬ IsDistribLattice PentagonN5 :=
  fun h ↦ not_isModularLattice h.toIsModularLattice
end PentagonN5

/-- The five-element modular diamond lattice `ModularM (Fin 3)` ($\mathcal{M}_3$) is not
distributive (`¬ IsDistribLattice (ModularM (Fin 3))`). -/
theorem ModularM.not_isDistribLattice_fin_three : ¬ IsDistribLattice (ModularM (Fin 3)) := by
  intro h; obtain ⟨x, y, z, hnot⟩ := ModularM.not_distrib_fin_three
  exact hnot (IsDistribLattice.le_sup_inf x y z)

namespace DiamondM3
/-- Canonical order isomorphism identifying `PaperLib.DiamondM3` with `ModularM (Fin 3)`. -/
def orderIsoModularMFinThree : PaperLib.DiamondM3 ≃o ModularM (Fin 3) where
  toFun | .bot => .bot | .a => .atom 0 | .b => .atom 1 | .c => .atom 2 | .top => .top
  invFun
    | .bot => .bot | .atom ⟨0, _⟩ => .a | .atom ⟨1, _⟩ => .b | .atom ⟨2, _⟩ => .c
    | .atom ⟨n + 3, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 n)) | .top => .top
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with _ | ⟨_ | _ | _ | n, h⟩ | _ <;>
      first | rfl | exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> dsimp only [Equiv.coe_fn_mk] <;> rw [ModularM.le_def] <;> decide

@[simp, grind =] lemma orderIsoModularMFinThree_bot : orderIsoModularMFinThree .bot = .bot := rfl

@[simp, grind =] lemma orderIsoModularMFinThree_a : orderIsoModularMFinThree .a = .atom 0 := rfl

@[simp, grind =] lemma orderIsoModularMFinThree_b : orderIsoModularMFinThree .b = .atom 1 := rfl

@[simp, grind =] lemma orderIsoModularMFinThree_c : orderIsoModularMFinThree .c = .atom 2 := rfl

@[simp, grind =] lemma orderIsoModularMFinThree_top : orderIsoModularMFinThree .top = .top := rfl

@[simp, grind =] lemma orderIsoModularMFinThree_symm_bot :
    orderIsoModularMFinThree.symm .bot = .bot := rfl

@[simp, grind =] lemma orderIsoModularMFinThree_symm_atom_zero :
    orderIsoModularMFinThree.symm (.atom 0) = .a := rfl

@[simp, grind =] lemma orderIsoModularMFinThree_symm_atom_one :
    orderIsoModularMFinThree.symm (.atom 1) = .b := rfl

@[simp, grind =] lemma orderIsoModularMFinThree_symm_atom_two :
    orderIsoModularMFinThree.symm (.atom 2) = .c := rfl

@[simp, grind =] lemma orderIsoModularMFinThree_symm_top :
    orderIsoModularMFinThree.symm .top = .top := rfl
end DiamondM3
end PentagonAndDiamondModels

/-! ### 3. Dedekind's Pentagon Sublattice Construction and the $\mathcal{N}_5$ Theorem -/

section DedekindPentagon
variable {L : Type*} [Lattice L]
/-- Lower chain element `a = (d ⊓ e) ⊔ f` in Dedekind's pentagon construction. -/
def pentagonLower (d e f : L) : L := (d ⊓ e) ⊔ f

lemma pentagonLower_def (d e f : L) : pentagonLower d e f = (d ⊓ e) ⊔ f := rfl

/-- Upper chain element `b = d ⊓ (e ⊔ f)` in Dedekind's pentagon construction. -/
def pentagonUpper (d e f : L) : L := d ⊓ (e ⊔ f)

lemma pentagonUpper_def (d e f : L) : pentagonUpper d e f = d ⊓ (e ⊔ f) := rfl

/-- Bottom element `p = pentagonLower d e f ⊓ e` in Dedekind's pentagon construction. -/
def pentagonBot (d e f : L) : L := pentagonLower d e f ⊓ e

lemma pentagonBot_def (d e f : L) : pentagonBot d e f = pentagonLower d e f ⊓ e := rfl

/-- Top element `q = pentagonLower d e f ⊔ e` in Dedekind's pentagon construction. -/
def pentagonTop (d e f : L) : L := pentagonLower d e f ⊔ e

lemma pentagonTop_def (d e f : L) : pentagonTop d e f = pentagonLower d e f ⊔ e := rfl

/-- When `f ≤ d`, Dedekind's pentagon bottom element satisfies `pentagonBot d e f = d ⊓ e`. -/
theorem pentagonBot_eq_inf {d e f : L} (hfd : f ≤ d) : pentagonBot d e f = d ⊓ e :=
  le_antisymm (le_inf (inf_le_left.trans (sup_le inf_le_left hfd)) inf_le_right)
    (le_inf le_sup_left inf_le_right)

/-- In any lattice, Dedekind's pentagon top element satisfies `pentagonTop d e f = e ⊔ f`. -/
theorem pentagonTop_eq_sup (d e f : L) : pentagonTop d e f = e ⊔ f :=
  le_antisymm (sup_le (sup_le (inf_le_right.trans le_sup_left) le_sup_right) le_sup_left)
    (sup_le le_sup_right (le_sup_right.trans le_sup_left))

/-- When `f ≤ d`, `pentagonUpper d e f` and `e` meet to `pentagonBot d e f`. -/
theorem pentagonUpper_inf_eq {d e f : L} (hfd : f ≤ d) :
    pentagonUpper d e f ⊓ e = pentagonBot d e f := by
  rw [pentagonUpper_def, pentagonBot_eq_inf hfd]
  exact le_antisymm (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    (le_inf (le_inf inf_le_left (inf_le_right.trans le_sup_left)) inf_le_right)

/-- When `f ≤ d`, `pentagonUpper d e f` and `e` join to `pentagonTop d e f`. -/
theorem pentagonUpper_sup_eq {d e f : L} (hfd : f ≤ d) :
    pentagonUpper d e f ⊔ e = pentagonTop d e f := by
  rw [pentagonUpper_def, pentagonTop_eq_sup]
  exact le_antisymm (sup_le inf_le_right le_sup_left)
    (sup_le le_sup_right ((le_inf hfd le_sup_right).trans le_sup_left))

private lemma not_pentagonLower_le_side {d e f : L} (hlt : (d ⊓ e) ⊔ f < d ⊓ (e ⊔ f)) :
    ¬ pentagonLower d e f ≤ e := fun hle ↦
  hlt.not_ge ((inf_le_inf_left d (sup_le le_rfl (le_sup_right.trans hle))).trans le_sup_left)

private lemma not_side_le_pentagonUpper {d e f : L} (hlt : (d ⊓ e) ⊔ f < d ⊓ (e ⊔ f)) :
    ¬ e ≤ pentagonUpper d e f := fun hle ↦
  hlt.not_ge (inf_le_right.trans (sup_le_sup_right (le_inf (hle.trans inf_le_left) le_rfl) f))

private def pentagonToL (d e f : L) : PentagonN5 → L
  | .bot => pentagonBot d e f | .a => pentagonLower d e f | .b => pentagonUpper d e f
  | .c => e | .top => pentagonTop d e f

private lemma pentagonToL_le_iff {d e f : L} (hfd : f ≤ d) (hlt : (d ⊓ e) ⊔ f < d ⊓ (e ⊔ f))
    (x y : PentagonN5) : pentagonToL d e f x ≤ pentagonToL d e f y ↔ x ≤ y := by
  have hpa : pentagonBot d e f ≤ pentagonLower d e f := inf_le_left
  have hab : pentagonLower d e f ≤ pentagonUpper d e f := hlt.le
  have hbq : pentagonUpper d e f ≤ pentagonTop d e f := pentagonUpper_sup_eq hfd ▸ le_sup_left
  have hpe : pentagonBot d e f ≤ e := inf_le_right
  have heq : e ≤ pentagonTop d e f := le_sup_right
  have hba : ¬ pentagonUpper d e f ≤ pentagonLower d e f := hlt.not_ge
  have hae : ¬ pentagonLower d e f ≤ e := not_pentagonLower_le_side hlt
  have heb : ¬ e ≤ pentagonUpper d e f := not_side_le_pentagonUpper hlt
  cases x <;> cases y <;> dsimp only [pentagonToL]
  exacts [iff_of_true le_rfl (by decide), iff_of_true hpa (by decide),
    iff_of_true (hpa.trans hab) (by decide), iff_of_true hpe (by decide),
    iff_of_true (hpe.trans heq) (by decide), iff_of_false (fun h ↦ hae (h.trans hpe)) (by decide),
    iff_of_true le_rfl (by decide), iff_of_true hab (by decide), iff_of_false hae (by decide),
    iff_of_true (hab.trans hbq) (by decide),
    iff_of_false (fun h ↦ hae (hab.trans (h.trans hpe))) (by decide),
    iff_of_false hba (by decide), iff_of_true le_rfl (by decide),
    iff_of_false (fun h ↦ hae (hab.trans h)) (by decide), iff_of_true hbq (by decide),
    iff_of_false (fun h ↦ heb (h.trans (hpa.trans hab))) (by decide),
    iff_of_false (fun h ↦ heb (h.trans hab)) (by decide), iff_of_false heb (by decide),
    iff_of_true le_rfl (by decide), iff_of_true heq (by decide),
    iff_of_false (fun h ↦ heb (heq.trans (h.trans (hpa.trans hab)))) (by decide),
    iff_of_false (fun h ↦ heb (heq.trans (h.trans hab))) (by decide),
    iff_of_false (fun h ↦ heb (heq.trans h)) (by decide),
    iff_of_false (fun h ↦ hae ((hab.trans hbq).trans h)) (by decide),
    iff_of_true le_rfl (by decide)]

private lemma pentagonToL_injective {d e f : L} (hfd : f ≤ d)
    (hlt : (d ⊓ e) ⊔ f < d ⊓ (e ⊔ f)) : Function.Injective (pentagonToL d e f) :=
  fun x y hxy ↦ le_antisymm ((pentagonToL_le_iff hfd hlt x y).mp hxy.le)
    ((pentagonToL_le_iff hfd hlt y x).mp hxy.ge)

private lemma pentagonToL_sup {d e f : L} (hfd : f ≤ d) (hlt : (d ⊓ e) ⊔ f < d ⊓ (e ⊔ f))
    (x y : PentagonN5) :
    pentagonToL d e f (x ⊔ y) = pentagonToL d e f x ⊔ pentagonToL d e f y := by
  by_cases hxy : x ≤ y
  · rw [sup_of_le_right hxy, sup_of_le_right ((pentagonToL_le_iff hfd hlt x y).mpr hxy)]
  · by_cases hyx : y ≤ x
    · rw [sup_of_le_left hyx, sup_of_le_left ((pentagonToL_le_iff hfd hlt y x).mpr hyx)]
    · cases x <;> cases y
      all_goals try exact absurd (by decide) hxy
      all_goals try exact absurd (by decide) hyx
      exacts [rfl, (pentagonUpper_sup_eq hfd).symm, sup_comm _ _,
        (pentagonUpper_sup_eq hfd).symm.trans (sup_comm _ _)]

private lemma pentagonToL_inf {d e f : L} (hfd : f ≤ d) (hlt : (d ⊓ e) ⊔ f < d ⊓ (e ⊔ f))
    (x y : PentagonN5) :
    pentagonToL d e f (x ⊓ y) = pentagonToL d e f x ⊓ pentagonToL d e f y := by
  by_cases hxy : x ≤ y
  · rw [inf_of_le_left hxy, inf_of_le_left ((pentagonToL_le_iff hfd hlt x y).mpr hxy)]
  · by_cases hyx : y ≤ x
    · rw [inf_of_le_right hyx, inf_of_le_right ((pentagonToL_le_iff hfd hlt y x).mpr hyx)]
    · cases x <;> cases y
      all_goals try exact absurd (by decide) hxy
      all_goals try exact absurd (by decide) hyx
      exacts [rfl, (pentagonUpper_inf_eq hfd).symm, inf_comm _ _,
        (pentagonUpper_inf_eq hfd).symm.trans (inf_comm _ _)]

/-- Pairwise distinctness (`List.Nodup`) of Dedekind's five pentagon elements when `f ≤ d` and
`(d ⊓ e) ⊔ f < d ⊓ (e ⊔ f)`. -/
theorem nodup_pentagonElements {d e f : L} (hfd : f ≤ d) (hlt : (d ⊓ e) ⊔ f < d ⊓ (e ⊔ f)) :
    [pentagonBot d e f, pentagonLower d e f, pentagonUpper d e f, e, pentagonTop d e f].Nodup := by
  change (List.map (pentagonToL d e f) [.bot, .a, .b, .c, .top]).Nodup
  exact (by decide : ([.bot, .a, .b, .c, .top] : List PentagonN5).Nodup).map
    (pentagonToL_injective hfd hlt)

private lemma range_pentagonToL (d e f : L) :
    Set.range (pentagonToL d e f) =
      {pentagonBot d e f, pentagonLower d e f, pentagonUpper d e f, e, pentagonTop d e f} := by
  ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ by subst hx; cases x <;> simp [pentagonToL], ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl)
  exacts [⟨.bot, rfl⟩, ⟨.a, rfl⟩, ⟨.b, rfl⟩, ⟨.c, rfl⟩, ⟨.top, rfl⟩]
section PentagonSublatticeAPI
variable (d e f : L) (hfd : f ≤ d) (hlt : (d ⊓ e) ⊔ f < d ⊓ (e ⊔ f))
/-- Dedekind's five-element pentagon sublattice
`{pentagonBot d e f, pentagonLower d e f, pentagonUpper d e f, e, pentagonTop d e f}`. -/
def pentagonSublattice : Sublattice L where
  carrier := {pentagonBot d e f, pentagonLower d e f, pentagonUpper d e f, e, pentagonTop d e f}
  supClosed' := by
    rw [← range_pentagonToL]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊔ y, pentagonToL_sup hfd hlt x y⟩
  infClosed' := by
    rw [← range_pentagonToL]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊓ y, pentagonToL_inf hfd hlt x y⟩

@[simp, norm_cast] lemma coe_pentagonSublattice :
    (pentagonSublattice d e f hfd hlt : Set L) =
      {pentagonBot d e f, pentagonLower d e f, pentagonUpper d e f, e, pentagonTop d e f} := rfl
end PentagonSublatticeAPI
section PentagonMemAPI
variable {d e f : L} (hfd : f ≤ d) (hlt : (d ⊓ e) ⊔ f < d ⊓ (e ⊔ f))
@[simp, grind =] lemma mem_pentagonSublattice {x : L} :
    x ∈ pentagonSublattice d e f hfd hlt ↔
      x = pentagonBot d e f ∨ x = pentagonLower d e f ∨ x = pentagonUpper d e f ∨
        x = e ∨ x = pentagonTop d e f := Iff.rfl

lemma pentagonBot_mem_pentagonSublattice : pentagonBot d e f ∈ pentagonSublattice d e f hfd hlt :=
  Or.inl rfl

lemma pentagonLower_mem_pentagonSublattice :
    pentagonLower d e f ∈ pentagonSublattice d e f hfd hlt := Or.inr (Or.inl rfl)

lemma pentagonUpper_mem_pentagonSublattice :
    pentagonUpper d e f ∈ pentagonSublattice d e f hfd hlt := Or.inr (Or.inr (Or.inl rfl))

lemma side_mem_pentagonSublattice : e ∈ pentagonSublattice d e f hfd hlt :=
  Or.inr (Or.inr (Or.inr (Or.inl rfl)))

lemma pentagonTop_mem_pentagonSublattice : pentagonTop d e f ∈ pentagonSublattice d e f hfd hlt :=
  Or.inr (Or.inr (Or.inr (Or.inr rfl)))
end PentagonMemAPI

section PentagonIsoAPI
variable (d e f : L) (hfd : f ≤ d) (hlt : (d ⊓ e) ⊔ f < d ⊓ (e ⊔ f))

/-- Explicit forward map from `PentagonN5` onto `pentagonSublattice d e f hfd hlt`. -/
def pentagonSublatticeOfPentagonN5 : PentagonN5 → pentagonSublattice d e f hfd hlt
  | .bot => ⟨pentagonBot d e f, pentagonBot_mem_pentagonSublattice hfd hlt⟩
  | .a => ⟨pentagonLower d e f, pentagonLower_mem_pentagonSublattice hfd hlt⟩
  | .b => ⟨pentagonUpper d e f, pentagonUpper_mem_pentagonSublattice hfd hlt⟩
  | .c => ⟨e, side_mem_pentagonSublattice hfd hlt⟩
  | .top => ⟨pentagonTop d e f, pentagonTop_mem_pentagonSublattice hfd hlt⟩

private lemma coe_pentagonSublatticeOfPentagonN5 (x : PentagonN5) :
    (pentagonSublatticeOfPentagonN5 d e f hfd hlt x : L) = pentagonToL d e f x := by
  cases x <;> rfl

/-- Canonical order isomorphism `pentagonSublattice d e f hfd hlt ≃o PentagonN5`. -/
noncomputable def pentagonSublatticeOrderIso : pentagonSublattice d e f hfd hlt ≃o PentagonN5 :=
  OrderIso.symm
    { toEquiv := Equiv.ofBijective (pentagonSublatticeOfPentagonN5 d e f hfd hlt)
        (by
          refine ⟨fun x y hxy ↦ pentagonToL_injective hfd hlt ?_, fun ⟨z, hz⟩ ↦ ?_⟩
          · simpa only [coe_pentagonSublatticeOfPentagonN5] using congr_arg Subtype.val hxy
          · rcases hz with rfl | rfl | rfl | rfl | rfl
            exacts [⟨.bot, rfl⟩, ⟨.a, rfl⟩, ⟨.b, rfl⟩, ⟨.c, rfl⟩, ⟨.top, rfl⟩])
      map_rel_iff' := fun {x y} ↦ by
        simp only [Equiv.ofBijective_apply, ← Subtype.coe_le_coe,
          coe_pentagonSublatticeOfPentagonN5]
        exact pentagonToL_le_iff hfd hlt x y }

@[simp, grind =] lemma pentagonSublatticeOrderIso_symm_bot :
    (pentagonSublatticeOrderIso d e f hfd hlt).symm .bot =
      ⟨pentagonBot d e f, pentagonBot_mem_pentagonSublattice hfd hlt⟩ := rfl

@[simp, grind =] lemma pentagonSublatticeOrderIso_symm_a :
    (pentagonSublatticeOrderIso d e f hfd hlt).symm .a =
      ⟨pentagonLower d e f, pentagonLower_mem_pentagonSublattice hfd hlt⟩ := rfl

@[simp, grind =] lemma pentagonSublatticeOrderIso_symm_b :
    (pentagonSublatticeOrderIso d e f hfd hlt).symm .b =
      ⟨pentagonUpper d e f, pentagonUpper_mem_pentagonSublattice hfd hlt⟩ := rfl

@[simp, grind =] lemma pentagonSublatticeOrderIso_symm_c :
    (pentagonSublatticeOrderIso d e f hfd hlt).symm .c =
      ⟨e, side_mem_pentagonSublattice hfd hlt⟩ := rfl

@[simp, grind =] lemma pentagonSublatticeOrderIso_symm_top :
    (pentagonSublatticeOrderIso d e f hfd hlt).symm .top =
      ⟨pentagonTop d e f, pentagonTop_mem_pentagonSublattice hfd hlt⟩ := rfl

@[simp, grind =] lemma pentagonSublatticeOrderIso_bot :
    pentagonSublatticeOrderIso d e f hfd hlt
      ⟨pentagonBot d e f, pentagonBot_mem_pentagonSublattice hfd hlt⟩ = .bot :=
  orderIso_apply_of_symm rfl

@[simp, grind =] lemma pentagonSublatticeOrderIso_a :
    pentagonSublatticeOrderIso d e f hfd hlt
      ⟨pentagonLower d e f, pentagonLower_mem_pentagonSublattice hfd hlt⟩ = .a :=
  orderIso_apply_of_symm rfl

@[simp, grind =] lemma pentagonSublatticeOrderIso_b :
    pentagonSublatticeOrderIso d e f hfd hlt
      ⟨pentagonUpper d e f, pentagonUpper_mem_pentagonSublattice hfd hlt⟩ = .b :=
  orderIso_apply_of_symm rfl

@[simp, grind =] lemma pentagonSublatticeOrderIso_c :
    pentagonSublatticeOrderIso d e f hfd hlt
      ⟨e, side_mem_pentagonSublattice hfd hlt⟩ = .c :=
  orderIso_apply_of_symm rfl

@[simp, grind =] lemma pentagonSublatticeOrderIso_top :
    pentagonSublatticeOrderIso d e f hfd hlt
      ⟨pentagonTop d e f, pentagonTop_mem_pentagonSublattice hfd hlt⟩ = .top :=
  orderIso_apply_of_symm rfl
end PentagonIsoAPI

/-- Dedekind's $\mathcal{N}_5$ Forbidden Sublattice Theorem (negated form): a lattice `L` is
non-modular if and only if `L` contains a sublattice order-isomorphic to `PentagonN5`. -/
theorem not_isModularLattice_iff_exists_sublattice_pentagonN5 :
    ¬ IsModularLattice L ↔ ∃ K : Sublattice L, Nonempty (K ≃o PentagonN5) := by
  constructor
  · intro hnot; obtain ⟨d, e, f, hfd, hlt⟩ := not_isModularLattice_iff.mp hnot
    exact ⟨pentagonSublattice d e f hfd.le hlt, ⟨pentagonSublatticeOrderIso d e f hfd.le hlt⟩⟩
  · rintro ⟨K, ⟨iso⟩⟩ hmod; exact PentagonN5.not_isModularLattice iso.isModularLattice

/-- Dedekind's $\mathcal{N}_5$ Forbidden Sublattice Theorem: a lattice `L` is modular if and only
if every sublattice of `L` admits no order isomorphism to `PentagonN5`. -/
theorem isModularLattice_iff_forall_sublattice_pentagonN5 :
    IsModularLattice L ↔ ∀ K : Sublattice L, IsEmpty (K ≃o PentagonN5) := by
  rw [← not_iff_not, not_isModularLattice_iff_exists_sublattice_pentagonN5]; simp

end DedekindPentagon

/-! ### 4. Birkhoff's Diamond Construction and the $\mathcal{M}_3$–$\mathcal{N}_5$ Theorem -/

section BirkhoffDiamond
section ArbitraryLattice
variable {L : Type*} [Lattice L]

/-- Lower symmetric median element `p = (d ⊓ e) ⊔ (e ⊓ f) ⊔ (f ⊓ d)`. -/
def birkhoffBot (d e f : L) : L := (d ⊓ e) ⊔ (e ⊓ f) ⊔ (f ⊓ d)

lemma birkhoffBot_def (d e f : L) : birkhoffBot d e f = (d ⊓ e) ⊔ (e ⊓ f) ⊔ (f ⊓ d) := rfl

/-- Upper symmetric median element `q = (d ⊔ e) ⊓ (e ⊔ f) ⊓ (f ⊔ d)`. -/
def birkhoffTop (d e f : L) : L := (d ⊔ e) ⊓ (e ⊔ f) ⊓ (f ⊔ d)

lemma birkhoffTop_def (d e f : L) : birkhoffTop d e f = (d ⊔ e) ⊓ (e ⊔ f) ⊓ (f ⊔ d) := rfl

/-- First interior atom `u = (d ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f`. -/
def birkhoffAtom₁ (d e f : L) : L := (d ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f

lemma birkhoffAtom₁_def (d e f : L) :
    birkhoffAtom₁ d e f = (d ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f := rfl

/-- Second interior atom `v = (e ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f`. -/
def birkhoffAtom₂ (d e f : L) : L := (e ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f

lemma birkhoffAtom₂_def (d e f : L) :
    birkhoffAtom₂ d e f = (e ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f := rfl

/-- Third interior atom `w = (f ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f`. -/
def birkhoffAtom₃ (d e f : L) : L := (f ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f

lemma birkhoffAtom₃_def (d e f : L) :
    birkhoffAtom₃ d e f = (f ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f := rfl

/-- Cyclic permutation invariance of `birkhoffBot`. -/
theorem birkhoffBot_rotate (d e f : L) : birkhoffBot e f d = birkhoffBot d e f := by
  rw [birkhoffBot_def, birkhoffBot_def, sup_comm ((e ⊓ f) ⊔ (f ⊓ d)) (d ⊓ e), ← sup_assoc]

/-- Cyclic permutation invariance of `birkhoffTop`. -/
theorem birkhoffTop_rotate (d e f : L) : birkhoffTop e f d = birkhoffTop d e f := by
  rw [birkhoffTop_def, birkhoffTop_def, inf_comm ((e ⊔ f) ⊓ (f ⊔ d)) (d ⊔ e), ← inf_assoc]

/-- Cyclic rotation `(d, e, f) ↦ (e, f, d)` sends `birkhoffAtom₁` to `birkhoffAtom₂`. -/
theorem birkhoffAtom₁_rotate (d e f : L) : birkhoffAtom₁ e f d = birkhoffAtom₂ d e f := by
  rw [birkhoffAtom₁_def, birkhoffAtom₂_def, birkhoffTop_rotate, birkhoffBot_rotate]

/-- Cyclic rotation `(d, e, f) ↦ (e, f, d)` sends `birkhoffAtom₂` to `birkhoffAtom₃`. -/
theorem birkhoffAtom₂_rotate (d e f : L) : birkhoffAtom₂ e f d = birkhoffAtom₃ d e f := by
  rw [birkhoffAtom₂_def, birkhoffAtom₃_def, birkhoffTop_rotate, birkhoffBot_rotate]

/-- Cyclic rotation `(d, e, f) ↦ (e, f, d)` sends `birkhoffAtom₃` to `birkhoffAtom₁`. -/
theorem birkhoffAtom₃_rotate (d e f : L) : birkhoffAtom₃ e f d = birkhoffAtom₁ d e f := by
  rw [birkhoffAtom₃_def, birkhoffAtom₁_def, birkhoffTop_rotate, birkhoffBot_rotate]

/-- In any lattice, the lower median `birkhoffBot d e f` lies below `birkhoffTop d e f`. -/
theorem birkhoffBot_le_birkhoffTop (d e f : L) : birkhoffBot d e f ≤ birkhoffTop d e f :=
  sup_le
    (sup_le
      (le_inf (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left))
        (inf_le_left.trans le_sup_right))
      (le_inf (le_inf (inf_le_left.trans le_sup_right) (inf_le_left.trans le_sup_left))
        (inf_le_right.trans le_sup_left)))
    (le_inf (le_inf (inf_le_right.trans le_sup_left) (inf_le_left.trans le_sup_right))
      (inf_le_left.trans le_sup_left))

/-- `birkhoffBot d e f ≤ birkhoffAtom₁ d e f` in any lattice. -/
theorem birkhoffBot_le_birkhoffAtom₁ (d e f : L) : birkhoffBot d e f ≤ birkhoffAtom₁ d e f :=
  le_sup_right

/-- `birkhoffBot d e f ≤ birkhoffAtom₂ d e f` in any lattice. -/
theorem birkhoffBot_le_birkhoffAtom₂ (d e f : L) : birkhoffBot d e f ≤ birkhoffAtom₂ d e f :=
  le_sup_right

/-- `birkhoffBot d e f ≤ birkhoffAtom₃ d e f` in any lattice. -/
theorem birkhoffBot_le_birkhoffAtom₃ (d e f : L) : birkhoffBot d e f ≤ birkhoffAtom₃ d e f :=
  le_sup_right

/-- `birkhoffAtom₁ d e f ≤ birkhoffTop d e f` in any lattice. -/
theorem birkhoffAtom₁_le_birkhoffTop (d e f : L) : birkhoffAtom₁ d e f ≤ birkhoffTop d e f :=
  sup_le inf_le_right (birkhoffBot_le_birkhoffTop d e f)

/-- `birkhoffAtom₂ d e f ≤ birkhoffTop d e f` in any lattice. -/
theorem birkhoffAtom₂_le_birkhoffTop (d e f : L) : birkhoffAtom₂ d e f ≤ birkhoffTop d e f :=
  sup_le inf_le_right (birkhoffBot_le_birkhoffTop d e f)

/-- `birkhoffAtom₃ d e f ≤ birkhoffTop d e f` in any lattice. -/
theorem birkhoffAtom₃_le_birkhoffTop (d e f : L) : birkhoffAtom₃ d e f ≤ birkhoffTop d e f :=
  sup_le inf_le_right (birkhoffBot_le_birkhoffTop d e f)

/-- Left join-absorption identity `d ⊔ birkhoffBot d e f = d ⊔ (e ⊓ f)`. -/
theorem sup_birkhoffBot_left (d e f : L) : d ⊔ birkhoffBot d e f = d ⊔ (e ⊓ f) :=
  le_antisymm
    (sup_le le_sup_left (sup_le (sup_le (inf_le_left.trans le_sup_left) le_sup_right)
      (inf_le_right.trans le_sup_left)))
    (sup_le_sup_left (le_sup_right.trans le_sup_left) d)

/-- Middle join-absorption identity `e ⊔ birkhoffBot d e f = e ⊔ (f ⊓ d)`. -/
theorem sup_birkhoffBot_mid (d e f : L) : e ⊔ birkhoffBot d e f = e ⊔ (f ⊓ d) := by
  rw [← birkhoffBot_rotate, sup_birkhoffBot_left]

/-- Right join-absorption identity `f ⊔ birkhoffBot d e f = f ⊔ (d ⊓ e)`. -/
theorem sup_birkhoffBot_right (d e f : L) : f ⊔ birkhoffBot d e f = f ⊔ (d ⊓ e) := by
  rw [← birkhoffBot_rotate, ← birkhoffBot_rotate, sup_birkhoffBot_left]

/-- Left meet-absorption identity `d ⊓ birkhoffTop d e f = d ⊓ (e ⊔ f)`. -/
theorem inf_birkhoffTop_left (d e f : L) : d ⊓ birkhoffTop d e f = d ⊓ (e ⊔ f) :=
  le_antisymm (inf_le_inf_left d (inf_le_left.trans inf_le_right))
    (le_inf inf_le_left (le_inf (le_inf (inf_le_left.trans le_sup_left) inf_le_right)
      (inf_le_left.trans le_sup_right)))

/-- Middle meet-absorption identity `e ⊓ birkhoffTop d e f = e ⊓ (f ⊔ d)`. -/
theorem inf_birkhoffTop_mid (d e f : L) : e ⊓ birkhoffTop d e f = e ⊓ (f ⊔ d) := by
  rw [← birkhoffTop_rotate, inf_birkhoffTop_left]

/-- Right meet-absorption identity `f ⊓ birkhoffTop d e f = f ⊓ (d ⊔ e)`. -/
theorem inf_birkhoffTop_right (d e f : L) : f ⊓ birkhoffTop d e f = f ⊓ (d ⊔ e) := by
  rw [← birkhoffTop_rotate, ← birkhoffTop_rotate, inf_birkhoffTop_left]

private def diamondToL (d e f : L) : ModularM (Fin 3) → L
  | .bot => birkhoffBot d e f | .atom ⟨0, _⟩ => birkhoffAtom₁ d e f
  | .atom ⟨1, _⟩ => birkhoffAtom₂ d e f | .atom ⟨2, _⟩ => birkhoffAtom₃ d e f
  | .atom ⟨n + 3, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
  | .top => birkhoffTop d e f

private lemma diamondToL_atom_le_birkhoffTop (d e f : L) (i : Fin 3) :
    diamondToL d e f (.atom i) ≤ birkhoffTop d e f := by
  rcases i with ⟨_ | _ | _ | n, hi⟩
  exacts [birkhoffAtom₁_le_birkhoffTop d e f, birkhoffAtom₂_le_birkhoffTop d e f,
    birkhoffAtom₃_le_birkhoffTop d e f, absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 3 n))]

private lemma range_diamondToL (d e f : L) :
    Set.range (diamondToL d e f) =
      {birkhoffBot d e f, birkhoffAtom₁ d e f, birkhoffAtom₂ d e f, birkhoffAtom₃ d e f,
        birkhoffTop d e f} := by
  ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_ | ⟨_ | _ | _ | n, h⟩ | _, rfl⟩
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr (Or.inl rfl))), absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 n)),
      Or.inr (Or.inr (Or.inr (Or.inr rfl)))]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨.bot, rfl⟩, ⟨.atom 0, rfl⟩, ⟨.atom 1, rfl⟩, ⟨.atom 2, rfl⟩, ⟨.top, rfl⟩]
end ArbitraryLattice

section ModularLattice
variable {L : Type*} [Lattice L] [IsModularLattice L]

/-- In a modular lattice, `birkhoffAtom₁ d e f = (d ⊔ birkhoffBot d e f) ⊓ birkhoffTop d e f`. -/
theorem birkhoffAtom₁_eq_inf_birkhoffTop (d e f : L) :
    birkhoffAtom₁ d e f = (d ⊔ birkhoffBot d e f) ⊓ birkhoffTop d e f := by
  rw [birkhoffAtom₁_def, sup_comm,
    ← sup_inf_assoc_of_le d (birkhoffBot_le_birkhoffTop d e f), sup_comm]

/-- In a modular lattice, `birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f = birkhoffBot d e f`. -/
theorem birkhoffAtom₁_inf_birkhoffAtom₂ (d e f : L) :
    birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f = birkhoffBot d e f := by
  refine le_antisymm ?_ (le_inf (birkhoffBot_le_birkhoffAtom₁ d e f)
    (birkhoffBot_le_birkhoffAtom₂ d e f))
  rw [birkhoffAtom₁_def, sup_comm,
    sup_inf_assoc_of_le (d ⊓ birkhoffTop d e f) (birkhoffBot_le_birkhoffAtom₂ d e f)]
  refine sup_le le_rfl ?_
  have hv : birkhoffAtom₂ d e f ≤ e ⊔ (f ⊓ d) := by
    rw [← birkhoffAtom₁_rotate, birkhoffAtom₁_eq_inf_birkhoffTop, birkhoffBot_rotate,
      sup_birkhoffBot_mid]
    exact inf_le_left
  calc (d ⊓ birkhoffTop d e f) ⊓ birkhoffAtom₂ d e f
    _ ≤ d ⊓ (e ⊔ (f ⊓ d)) := inf_le_inf inf_le_left hv
    _ = (d ⊓ e) ⊔ (f ⊓ d) := (inf_sup_assoc_of_le e inf_le_right).symm
    _ ≤ birkhoffBot d e f := sup_le (le_sup_left.trans le_sup_left) le_sup_right

/-- In a modular lattice, `birkhoffAtom₂ d e f ⊓ birkhoffAtom₃ d e f = birkhoffBot d e f`. -/
theorem birkhoffAtom₂_inf_birkhoffAtom₃ (d e f : L) :
    birkhoffAtom₂ d e f ⊓ birkhoffAtom₃ d e f = birkhoffBot d e f := by
  rw [← birkhoffAtom₁_rotate, ← birkhoffAtom₂_rotate, birkhoffAtom₁_inf_birkhoffAtom₂,
    birkhoffBot_rotate]

/-- In a modular lattice, `birkhoffAtom₃ d e f ⊓ birkhoffAtom₁ d e f = birkhoffBot d e f`. -/
theorem birkhoffAtom₃_inf_birkhoffAtom₁ (d e f : L) :
    birkhoffAtom₃ d e f ⊓ birkhoffAtom₁ d e f = birkhoffBot d e f := by
  rw [← birkhoffAtom₂_rotate, ← birkhoffAtom₃_rotate, birkhoffAtom₂_inf_birkhoffAtom₃,
    birkhoffBot_rotate]

/-- In a modular lattice, `birkhoffAtom₁ d e f ⊔ birkhoffAtom₂ d e f = birkhoffTop d e f`. -/
theorem birkhoffAtom₁_sup_birkhoffAtom₂ (d e f : L) :
    birkhoffAtom₁ d e f ⊔ birkhoffAtom₂ d e f = birkhoffTop d e f := by
  refine le_antisymm (sup_le (birkhoffAtom₁_le_birkhoffTop d e f)
    (birkhoffAtom₂_le_birkhoffTop d e f)) ?_
  rw [birkhoffAtom₁_eq_inf_birkhoffTop, inf_comm,
    inf_sup_assoc_of_le (d ⊔ birkhoffBot d e f) (birkhoffAtom₂_le_birkhoffTop d e f)]
  refine le_inf le_rfl ?_
  have hv : e ⊓ (f ⊔ d) ≤ birkhoffAtom₂ d e f := by
    rw [birkhoffAtom₂_def, inf_birkhoffTop_mid]; exact le_sup_left
  calc birkhoffTop d e f
    _ ≤ (d ⊔ e) ⊓ (f ⊔ d) := inf_le_inf_right (f ⊔ d) inf_le_left
    _ = d ⊔ (e ⊓ (f ⊔ d)) := sup_inf_assoc_of_le e le_sup_right
    _ ≤ (d ⊔ birkhoffBot d e f) ⊔ birkhoffAtom₂ d e f := sup_le_sup le_sup_left hv

/-- In a modular lattice, `birkhoffAtom₂ d e f ⊔ birkhoffAtom₃ d e f = birkhoffTop d e f`. -/
theorem birkhoffAtom₂_sup_birkhoffAtom₃ (d e f : L) :
    birkhoffAtom₂ d e f ⊔ birkhoffAtom₃ d e f = birkhoffTop d e f := by
  rw [← birkhoffAtom₁_rotate, ← birkhoffAtom₂_rotate, birkhoffAtom₁_sup_birkhoffAtom₂,
    birkhoffTop_rotate]

/-- In a modular lattice, `birkhoffAtom₃ d e f ⊔ birkhoffAtom₁ d e f = birkhoffTop d e f`. -/
theorem birkhoffAtom₃_sup_birkhoffAtom₁ (d e f : L) :
    birkhoffAtom₃ d e f ⊔ birkhoffAtom₁ d e f = birkhoffTop d e f := by
  rw [← birkhoffAtom₂_rotate, ← birkhoffAtom₃_rotate, birkhoffAtom₂_sup_birkhoffAtom₃,
    birkhoffTop_rotate]

/-- In a modular lattice, `d ⊓ birkhoffBot d e f = (d ⊓ e) ⊔ (d ⊓ f)`. -/
theorem inf_birkhoffBot_left (d e f : L) :
    d ⊓ birkhoffBot d e f = (d ⊓ e) ⊔ (d ⊓ f) := by
  have h : birkhoffBot d e f = (e ⊓ f) ⊔ ((d ⊓ e) ⊔ (d ⊓ f)) := by
    rw [birkhoffBot_def, sup_right_comm, sup_comm _ (e ⊓ f), inf_comm f d]
  rw [h, ← inf_sup_assoc_of_le (e ⊓ f) (sup_le inf_le_left inf_le_left)]
  exact sup_eq_right.mpr ((inf_le_inf_left d inf_le_left).trans le_sup_left)

/-- In a modular lattice, `(d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f)` implies
`birkhoffBot d e f < birkhoffTop d e f`. -/
theorem birkhoffBot_lt_birkhoffTop {d e f : L} (hlt : (d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f)) :
    birkhoffBot d e f < birkhoffTop d e f := by
  refine lt_of_le_of_ne (birkhoffBot_le_birkhoffTop d e f) fun heq ↦ hlt.ne ?_
  rw [← inf_birkhoffBot_left, heq, inf_birkhoffTop_left]

private lemma not_birkhoffAtom₁_le_birkhoffBot {d e f : L}
    (hpq : birkhoffBot d e f < birkhoffTop d e f) :
    ¬ birkhoffAtom₁ d e f ≤ birkhoffBot d e f := by
  intro hu
  have hup : birkhoffAtom₁ d e f = birkhoffBot d e f :=
    le_antisymm hu (birkhoffBot_le_birkhoffAtom₁ d e f)
  have hvq : birkhoffAtom₂ d e f = birkhoffTop d e f := by
    rw [← birkhoffAtom₁_sup_birkhoffAtom₂ d e f, hup,
      sup_of_le_right (birkhoffBot_le_birkhoffAtom₂ d e f)]
  have hwp : birkhoffAtom₃ d e f = birkhoffBot d e f := by
    rw [← birkhoffAtom₂_inf_birkhoffAtom₃ d e f, hvq,
      inf_of_le_right (birkhoffAtom₃_le_birkhoffTop d e f)]
  exact hpq.ne' (by rw [← birkhoffAtom₃_sup_birkhoffAtom₁ d e f, hwp, hup, sup_idem])

private lemma diamondToL_atom_inf_of_ne (d e f : L) {i j : Fin 3} (hij : i ≠ j) :
    diamondToL d e f (.atom i) ⊓ diamondToL d e f (.atom j) = birkhoffBot d e f := by
  rcases i with ⟨_ | _ | _ | n, hi⟩
  · rcases j with ⟨_ | _ | _ | m, hj⟩
    exacts [absurd (Fin.ext rfl) hij, birkhoffAtom₁_inf_birkhoffAtom₂ d e f,
      (inf_comm _ _).trans (birkhoffAtom₃_inf_birkhoffAtom₁ d e f),
      absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 m))]
  · rcases j with ⟨_ | _ | _ | m, hj⟩
    exacts [(inf_comm _ _).trans (birkhoffAtom₁_inf_birkhoffAtom₂ d e f),
      absurd (Fin.ext rfl) hij, birkhoffAtom₂_inf_birkhoffAtom₃ d e f,
      absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 m))]
  · rcases j with ⟨_ | _ | _ | m, hj⟩
    exacts [birkhoffAtom₃_inf_birkhoffAtom₁ d e f,
      (inf_comm _ _).trans (birkhoffAtom₂_inf_birkhoffAtom₃ d e f), absurd (Fin.ext rfl) hij,
      absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 m))]
  · exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 3 n))

private lemma diamondToL_atom_sup_of_ne (d e f : L) {i j : Fin 3} (hij : i ≠ j) :
    diamondToL d e f (.atom i) ⊔ diamondToL d e f (.atom j) = birkhoffTop d e f := by
  rcases i with ⟨_ | _ | _ | n, hi⟩
  · rcases j with ⟨_ | _ | _ | m, hj⟩
    exacts [absurd (Fin.ext rfl) hij, birkhoffAtom₁_sup_birkhoffAtom₂ d e f,
      (sup_comm _ _).trans (birkhoffAtom₃_sup_birkhoffAtom₁ d e f),
      absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 m))]
  · rcases j with ⟨_ | _ | _ | m, hj⟩
    exacts [(sup_comm _ _).trans (birkhoffAtom₁_sup_birkhoffAtom₂ d e f),
      absurd (Fin.ext rfl) hij, birkhoffAtom₂_sup_birkhoffAtom₃ d e f,
      absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 m))]
  · rcases j with ⟨_ | _ | _ | m, hj⟩
    exacts [birkhoffAtom₃_sup_birkhoffAtom₁ d e f,
      (sup_comm _ _).trans (birkhoffAtom₂_sup_birkhoffAtom₃ d e f), absurd (Fin.ext rfl) hij,
      absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 m))]
  · exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 3 n))

private lemma birkhoffBot_lt_diamondToL_atom {d e f : L}
    (hlt : (d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f)) (i : Fin 3) :
    birkhoffBot d e f < diamondToL d e f (.atom i) := by
  have hpq := birkhoffBot_lt_birkhoffTop hlt
  rcases i with ⟨_ | _ | _ | n, hi⟩
  · exact lt_of_le_not_ge (birkhoffBot_le_birkhoffAtom₁ d e f)
      (not_birkhoffAtom₁_le_birkhoffBot hpq)
  · dsimp only [diamondToL]; refine lt_of_le_not_ge (birkhoffBot_le_birkhoffAtom₂ d e f) ?_
    rw [← birkhoffAtom₁_rotate, ← birkhoffBot_rotate]
    exact not_birkhoffAtom₁_le_birkhoffBot (by rwa [birkhoffBot_rotate, birkhoffTop_rotate])
  · dsimp only [diamondToL]; refine lt_of_le_not_ge (birkhoffBot_le_birkhoffAtom₃ d e f) ?_
    rw [← birkhoffAtom₂_rotate, ← birkhoffAtom₁_rotate, ← birkhoffBot_rotate, ← birkhoffBot_rotate]
    exact not_birkhoffAtom₁_le_birkhoffBot
      (by rwa [birkhoffBot_rotate, birkhoffBot_rotate, birkhoffTop_rotate, birkhoffTop_rotate])
  · exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 3 n))

private lemma diamondToL_atom_lt_birkhoffTop {d e f : L}
    (hlt : (d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f)) (i : Fin 3) :
    diamondToL d e f (.atom i) < birkhoffTop d e f := by
  refine lt_of_le_not_ge (diamondToL_atom_le_birkhoffTop d e f i) fun hge ↦ ?_
  obtain ⟨j, hij⟩ : ∃ j : Fin 3, i ≠ j := if h0 : i = 0 then ⟨1, h0 ▸ by decide⟩ else ⟨0, h0⟩
  exact (birkhoffBot_lt_diamondToL_atom hlt j).not_ge <|
    (le_inf ((diamondToL_atom_le_birkhoffTop d e f j).trans hge) le_rfl).trans
      (diamondToL_atom_inf_of_ne d e f hij).le

private lemma diamondToL_le_iff {d e f : L} (hlt : (d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f))
    (x y : ModularM (Fin 3)) : diamondToL d e f x ≤ diamondToL d e f y ↔ x ≤ y := by
  rw [ModularM.le_def]
  rcases x with _ | i | _ <;> rcases y with _ | j | _
  · exact iff_of_true le_rfl (Or.inl rfl)
  · exact iff_of_true (birkhoffBot_lt_diamondToL_atom hlt j).le (Or.inl rfl)
  · exact iff_of_true (birkhoffBot_lt_birkhoffTop hlt).le (Or.inl rfl)
  · exact iff_of_false (birkhoffBot_lt_diamondToL_atom hlt i).not_ge (by simp)
  · by_cases hij : i = j
    · subst hij; exact iff_of_true le_rfl (Or.inr (Or.inr rfl))
    · refine iff_of_false (fun hle ↦ (birkhoffBot_lt_diamondToL_atom hlt i).not_ge ?_)
        (by simp [hij])
      exact (le_inf le_rfl hle).trans (diamondToL_atom_inf_of_ne d e f hij).le
  · exact iff_of_true (diamondToL_atom_lt_birkhoffTop hlt i).le (Or.inr (Or.inl rfl))
  · exact iff_of_false (birkhoffBot_lt_birkhoffTop hlt).not_ge (by simp)
  · exact iff_of_false (diamondToL_atom_lt_birkhoffTop hlt j).not_ge (by simp)
  · exact iff_of_true le_rfl (Or.inr (Or.inl rfl))

private lemma diamondToL_injective {d e f : L} (hlt : (d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f)) :
    Function.Injective (diamondToL d e f) :=
  fun x y hxy ↦ le_antisymm ((diamondToL_le_iff hlt x y).mp hxy.le)
    ((diamondToL_le_iff hlt y x).mp hxy.ge)

/-- Pairwise distinctness (`List.Nodup`) of Birkhoff's five diamond elements in a modular lattice
when `(d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f)`. -/
theorem nodup_birkhoffElements {d e f : L} (hlt : (d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f)) :
    [birkhoffBot d e f, birkhoffAtom₁ d e f, birkhoffAtom₂ d e f, birkhoffAtom₃ d e f,
      birkhoffTop d e f].Nodup := by
  change (List.map (diamondToL d e f) [.bot, .atom 0, .atom 1, .atom 2, .top]).Nodup
  exact (by decide : ([.bot, .atom 0, .atom 1, .atom 2, .top] : List (ModularM (Fin 3))).Nodup).map
    (diamondToL_injective hlt)

private lemma diamondToL_sup {d e f : L} (hlt : (d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f))
    (x y : ModularM (Fin 3)) :
    diamondToL d e f (x ⊔ y) = diamondToL d e f x ⊔ diamondToL d e f y := by
  by_cases hxy : x ≤ y
  · rw [sup_of_le_right hxy, sup_of_le_right ((diamondToL_le_iff hlt x y).mpr hxy)]
  · by_cases hyx : y ≤ x
    · rw [sup_of_le_left hyx, sup_of_le_left ((diamondToL_le_iff hlt y x).mpr hyx)]
    · rcases x with _ | i | _ <;> rcases y with _ | j | _
      all_goals try exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hxy
      all_goals try exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hyx
      all_goals try exact absurd (ModularM.le_def.mpr (Or.inr (Or.inl rfl))) hxy
      all_goals try exact absurd (ModularM.le_def.mpr (Or.inr (Or.inl rfl))) hyx
      have hij : i ≠ j := fun h ↦ hxy (h ▸ le_rfl)
      rw [ModularM.atom_sup_atom_of_ne hij]; exact (diamondToL_atom_sup_of_ne d e f hij).symm

private lemma diamondToL_inf {d e f : L} (hlt : (d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f))
    (x y : ModularM (Fin 3)) :
    diamondToL d e f (x ⊓ y) = diamondToL d e f x ⊓ diamondToL d e f y := by
  by_cases hxy : x ≤ y
  · rw [inf_of_le_left hxy, inf_of_le_left ((diamondToL_le_iff hlt x y).mpr hxy)]
  · by_cases hyx : y ≤ x
    · rw [inf_of_le_right hyx, inf_of_le_right ((diamondToL_le_iff hlt y x).mpr hyx)]
    · rcases x with _ | i | _ <;> rcases y with _ | j | _
      all_goals try exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hxy
      all_goals try exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hyx
      all_goals try exact absurd (ModularM.le_def.mpr (Or.inr (Or.inl rfl))) hxy
      all_goals try exact absurd (ModularM.le_def.mpr (Or.inr (Or.inl rfl))) hyx
      have hij : i ≠ j := fun h ↦ hxy (h ▸ le_rfl)
      rw [ModularM.atom_inf_atom_of_ne hij]; exact (diamondToL_atom_inf_of_ne d e f hij).symm

section DiamondSublatticeAPI
variable (d e f : L) (hlt : (d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f))

/-- Birkhoff's five-element diamond sublattice inside a modular lattice `L`. -/
def diamondSublattice : Sublattice L where
  carrier := {birkhoffBot d e f, birkhoffAtom₁ d e f, birkhoffAtom₂ d e f, birkhoffAtom₃ d e f,
    birkhoffTop d e f}
  supClosed' := by
    rw [← range_diamondToL]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊔ y, diamondToL_sup hlt x y⟩
  infClosed' := by
    rw [← range_diamondToL]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊓ y, diamondToL_inf hlt x y⟩

@[simp, norm_cast] lemma coe_diamondSublattice :
    (diamondSublattice d e f hlt : Set L) =
      {birkhoffBot d e f, birkhoffAtom₁ d e f, birkhoffAtom₂ d e f, birkhoffAtom₃ d e f,
        birkhoffTop d e f} := rfl
end DiamondSublatticeAPI

section DiamondMemAPI
variable {d e f : L} (hlt : (d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f))

@[simp, grind =] lemma mem_diamondSublattice {x : L} :
    x ∈ diamondSublattice d e f hlt ↔
      x = birkhoffBot d e f ∨ x = birkhoffAtom₁ d e f ∨ x = birkhoffAtom₂ d e f ∨
        x = birkhoffAtom₃ d e f ∨ x = birkhoffTop d e f := Iff.rfl

lemma birkhoffBot_mem_diamondSublattice : birkhoffBot d e f ∈ diamondSublattice d e f hlt :=
  Or.inl rfl

lemma birkhoffAtom₁_mem_diamondSublattice : birkhoffAtom₁ d e f ∈ diamondSublattice d e f hlt :=
  Or.inr (Or.inl rfl)

lemma birkhoffAtom₂_mem_diamondSublattice : birkhoffAtom₂ d e f ∈ diamondSublattice d e f hlt :=
  Or.inr (Or.inr (Or.inl rfl))

lemma birkhoffAtom₃_mem_diamondSublattice : birkhoffAtom₃ d e f ∈ diamondSublattice d e f hlt :=
  Or.inr (Or.inr (Or.inr (Or.inl rfl)))

lemma birkhoffTop_mem_diamondSublattice : birkhoffTop d e f ∈ diamondSublattice d e f hlt :=
  Or.inr (Or.inr (Or.inr (Or.inr rfl)))
end DiamondMemAPI

section DiamondIsoAPI
variable (d e f : L) (hlt : (d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f))

/-- Explicit forward map from `ModularM (Fin 3)` onto `diamondSublattice d e f hlt`. -/
def diamondSublatticeOfModularM : ModularM (Fin 3) → diamondSublattice d e f hlt
  | .bot => ⟨birkhoffBot d e f, birkhoffBot_mem_diamondSublattice hlt⟩
  | .atom ⟨0, _⟩ => ⟨birkhoffAtom₁ d e f, birkhoffAtom₁_mem_diamondSublattice hlt⟩
  | .atom ⟨1, _⟩ => ⟨birkhoffAtom₂ d e f, birkhoffAtom₂_mem_diamondSublattice hlt⟩
  | .atom ⟨2, _⟩ => ⟨birkhoffAtom₃ d e f, birkhoffAtom₃_mem_diamondSublattice hlt⟩
  | .atom ⟨n + 3, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
  | .top => ⟨birkhoffTop d e f, birkhoffTop_mem_diamondSublattice hlt⟩

private lemma coe_diamondSublatticeOfModularM (x : ModularM (Fin 3)) :
    (diamondSublatticeOfModularM d e f hlt x : L) = diamondToL d e f x := by
  rcases x with _ | ⟨_ | _ | _ | n, hx⟩ | _
  exacts [rfl, rfl, rfl, rfl, absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 3 n)), rfl]

/-- Canonical order isomorphism `diamondSublattice d e f hlt ≃o ModularM (Fin 3)`. -/
noncomputable def diamondSublatticeOrderIso : diamondSublattice d e f hlt ≃o ModularM (Fin 3) :=
  OrderIso.symm
    { toEquiv := Equiv.ofBijective (diamondSublatticeOfModularM d e f hlt)
        (by
          refine ⟨fun x y hxy ↦ diamondToL_injective hlt ?_, fun ⟨z, hz⟩ ↦ ?_⟩
          · simpa only [coe_diamondSublatticeOfModularM] using congr_arg Subtype.val hxy
          · rcases hz with rfl | rfl | rfl | rfl | rfl
            exacts [⟨.bot, rfl⟩, ⟨.atom 0, rfl⟩, ⟨.atom 1, rfl⟩, ⟨.atom 2, rfl⟩, ⟨.top, rfl⟩])
      map_rel_iff' := fun {x y} ↦ by
        simp only [Equiv.ofBijective_apply, ← Subtype.coe_le_coe, coe_diamondSublatticeOfModularM]
        exact diamondToL_le_iff hlt x y }

@[simp, grind =] lemma diamondSublatticeOrderIso_symm_bot :
    (diamondSublatticeOrderIso d e f hlt).symm .bot =
      ⟨birkhoffBot d e f, birkhoffBot_mem_diamondSublattice hlt⟩ := rfl

@[simp, grind =] lemma diamondSublatticeOrderIso_symm_atom_zero :
    (diamondSublatticeOrderIso d e f hlt).symm (.atom 0) =
      ⟨birkhoffAtom₁ d e f, birkhoffAtom₁_mem_diamondSublattice hlt⟩ := rfl

@[simp, grind =] lemma diamondSublatticeOrderIso_symm_atom_one :
    (diamondSublatticeOrderIso d e f hlt).symm (.atom 1) =
      ⟨birkhoffAtom₂ d e f, birkhoffAtom₂_mem_diamondSublattice hlt⟩ := rfl

@[simp, grind =] lemma diamondSublatticeOrderIso_symm_atom_two :
    (diamondSublatticeOrderIso d e f hlt).symm (.atom 2) =
      ⟨birkhoffAtom₃ d e f, birkhoffAtom₃_mem_diamondSublattice hlt⟩ := rfl

@[simp, grind =] lemma diamondSublatticeOrderIso_symm_top :
    (diamondSublatticeOrderIso d e f hlt).symm .top =
      ⟨birkhoffTop d e f, birkhoffTop_mem_diamondSublattice hlt⟩ := rfl

@[simp, grind =] lemma diamondSublatticeOrderIso_bot :
    diamondSublatticeOrderIso d e f hlt
      ⟨birkhoffBot d e f, birkhoffBot_mem_diamondSublattice hlt⟩ = .bot :=
  orderIso_apply_of_symm rfl

@[simp, grind =] lemma diamondSublatticeOrderIso_atom_zero :
    diamondSublatticeOrderIso d e f hlt
      ⟨birkhoffAtom₁ d e f, birkhoffAtom₁_mem_diamondSublattice hlt⟩ = .atom 0 :=
  orderIso_apply_of_symm rfl

@[simp, grind =] lemma diamondSublatticeOrderIso_atom_one :
    diamondSublatticeOrderIso d e f hlt
      ⟨birkhoffAtom₂ d e f, birkhoffAtom₂_mem_diamondSublattice hlt⟩ = .atom 1 :=
  orderIso_apply_of_symm rfl

@[simp, grind =] lemma diamondSublatticeOrderIso_atom_two :
    diamondSublatticeOrderIso d e f hlt
      ⟨birkhoffAtom₃ d e f, birkhoffAtom₃_mem_diamondSublattice hlt⟩ = .atom 2 :=
  orderIso_apply_of_symm rfl

@[simp, grind =] lemma diamondSublatticeOrderIso_top :
    diamondSublatticeOrderIso d e f hlt
      ⟨birkhoffTop d e f, birkhoffTop_mem_diamondSublattice hlt⟩ = .top :=
  orderIso_apply_of_symm rfl
end DiamondIsoAPI

/-- Birkhoff's $\mathcal{M}_3$ Forbidden Sublattice Theorem for modular lattices: a modular lattice
`L` is non-distributive iff `L` contains a sublattice order-isomorphic to `ModularM (Fin 3)`. -/
theorem not_isDistribLattice_iff_exists_sublattice_modularM_of_isModularLattice :
    ¬ IsDistribLattice L ↔ ∃ K : Sublattice L, Nonempty (K ≃o ModularM (Fin 3)) := by
  constructor
  · intro hnot; obtain ⟨d, e, f, hlt⟩ := not_isDistribLattice_iff.mp hnot
    exact ⟨diamondSublattice d e f hlt, ⟨diamondSublatticeOrderIso d e f hlt⟩⟩
  · rintro ⟨K, ⟨iso⟩⟩ hdist
    exact ModularM.not_isDistribLattice_fin_three (PaperLib.OrderIso.isDistribLattice iso)
end ModularLattice

/-- Dedekind–Birkhoff $\mathcal{M}_3$–$\mathcal{N}_5$ Forbidden Sublattice Theorem (negated form):
`L` is non-distributive iff `L` contains a sublattice isomorphic to `PentagonN5` or
`ModularM (Fin 3)`. -/
theorem not_isDistribLattice_iff_exists_sublattice_pentagonN5_or_modularM {L : Type*} [Lattice L] :
    ¬ IsDistribLattice L ↔
      (∃ K : Sublattice L, Nonempty (K ≃o PentagonN5)) ∨
        (∃ K : Sublattice L, Nonempty (K ≃o ModularM (Fin 3))) := by
  constructor
  · intro hnot
    by_cases hmod : IsModularLattice L
    · exact Or.inr
        (not_isDistribLattice_iff_exists_sublattice_modularM_of_isModularLattice.mp hnot)
    · exact Or.inl (not_isModularLattice_iff_exists_sublattice_pentagonN5.mp hmod)
  · rintro (⟨K, ⟨iso⟩⟩ | ⟨K, ⟨iso⟩⟩) hdist
    · exact not_isModularLattice_iff_exists_sublattice_pentagonN5.mpr ⟨K, ⟨iso⟩⟩
        hdist.toIsModularLattice
    · exact ModularM.not_isDistribLattice_fin_three (PaperLib.OrderIso.isDistribLattice iso)

/-- Dedekind–Birkhoff $\mathcal{M}_3$–$\mathcal{N}_5$ Forbidden Sublattice Theorem: `L` is
distributive iff no sublattice of `L` is order-isomorphic to `PentagonN5` or `ModularM (Fin 3)`. -/
theorem isDistribLattice_iff_forall_sublattice_pentagonN5_and_modularM {L : Type*} [Lattice L] :
    IsDistribLattice L ↔
      (∀ K : Sublattice L, IsEmpty (K ≃o PentagonN5)) ∧
        (∀ K : Sublattice L, IsEmpty (K ≃o ModularM (Fin 3))) := by
  rw [← Classical.not_not (a := IsDistribLattice L),
    not_isDistribLattice_iff_exists_sublattice_pentagonN5_or_modularM]
  push Not; rfl
end BirkhoffDiamond

/-! ### 5. Concrete Algebraic Submodule Benchmark: $\mathrm{Sub}_{\mathbb{F}_2}(\mathbb{F}_2^2)$ -/

section SubmoduleBenchmark

private lemma span_diag_inf_eq_bot {v : ZMod 2 × ZMod 2} (hv : v.1 = 0 ∨ v.2 = 0) :
    Submodule.span (ZMod 2) {(1, 1)} ⊓ Submodule.span (ZMod 2) {v} = ⊥ := by
  rw [eq_bot_iff]; rintro ⟨x, y⟩ hp
  obtain ⟨h₃, h₁⟩ := Submodule.mem_inf.mp hp
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h₃
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp h₁
  have hx : a = x := by simpa using congr_arg Prod.fst ha
  have hy : a = y := by simpa using congr_arg Prod.snd ha
  rw [Submodule.mem_bot]
  rcases hv with hv₁ | hv₂
  · have hx0 : (0 : ZMod 2) = x := by simpa [hv₁] using congr_arg Prod.fst hb
    exact Prod.ext hx0.symm (hy.symm.trans (hx.trans hx0.symm))
  · have hy0 : (0 : ZMod 2) = y := by simpa [hv₂] using congr_arg Prod.snd hb
    exact Prod.ext (hx.symm.trans (hy.trans hy0.symm)) hy0.symm

/-- In `Submodule (ZMod 2) (ZMod 2 × ZMod 2)`, the three $\mathbb{F}_2$-lines
`d = span {(1, 1)}`, `e = span {(1, 0)}`, and `f = span {(0, 1)}` satisfy
`(d ⊓ e) ⊔ (d ⊓ f) = ⊥`, `d ⊓ (e ⊔ f) = d`, `⊥ < d`, and `(d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f)`,
generating the five-element sublattice `diamondSublattice d e f hlt ≃o ModularM (Fin 3)`. -/
theorem submodule_zmod2_prod_lines_diamond :
    let d : Submodule (ZMod 2) (ZMod 2 × ZMod 2) := Submodule.span (ZMod 2) {(1, 1)}
    let e : Submodule (ZMod 2) (ZMod 2 × ZMod 2) := Submodule.span (ZMod 2) {(1, 0)}
    let f : Submodule (ZMod 2) (ZMod 2 × ZMod 2) := Submodule.span (ZMod 2) {(0, 1)}
    (d ⊓ e) ⊔ (d ⊓ f) = ⊥ ∧
      d ⊓ (e ⊔ f) = d ∧
      ⊥ < d ∧
      ∃ hlt : (d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f),
        Nonempty (diamondSublattice d e f hlt ≃o ModularM (Fin 3)) := by
  intro d e f
  have hbot_eq : (d ⊓ e) ⊔ (d ⊓ f) = ⊥ := by
    change (Submodule.span (ZMod 2) {(1, 1)} ⊓ Submodule.span (ZMod 2) {(1, 0)}) ⊔
      (Submodule.span (ZMod 2) {(1, 1)} ⊓ Submodule.span (ZMod 2) {(0, 1)}) = ⊥
    rw [span_diag_inf_eq_bot (Or.inr rfl), span_diag_inf_eq_bot (Or.inl rfl), bot_sup_eq]
  have hd_mem : ((1, 1) : ZMod 2 × ZMod 2) ∈ e ⊔ f := by
    simpa using Submodule.add_mem_sup
      (Submodule.subset_span (Set.mem_singleton ((1, 0) : ZMod 2 × ZMod 2)))
      (Submodule.subset_span (Set.mem_singleton ((0, 1) : ZMod 2 × ZMod 2)))
  have hinf_eq : d ⊓ (e ⊔ f) = d :=
    inf_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hd_mem)
  have hd_pos : ⊥ < d := by
    rw [bot_lt_iff_ne_bot]; intro hbot
    have h11 : ((1, 1) : ZMod 2 × ZMod 2) ∈ d := Submodule.subset_span (Set.mem_singleton _)
    rw [hbot, Submodule.mem_bot] at h11
    exact one_ne_zero (congr_arg Prod.fst h11)
  have hlt : (d ⊓ e) ⊔ (d ⊓ f) < d ⊓ (e ⊔ f) := by rwa [hbot_eq, hinf_eq]
  exact ⟨hbot_eq, hinf_eq, hd_pos, hlt, ⟨diamondSublatticeOrderIso d e f hlt⟩⟩

/-- The modular lattice `Submodule (ZMod 2) (ZMod 2 × ZMod 2)` is not distributive, witnessed by
the three $\mathbb{F}_2$-lines spanned by `(1, 0)`, `(0, 1)`, and `(1, 1)`. -/
theorem not_isDistribLattice_submodule_zmod2_prod :
    ¬ IsDistribLattice (Submodule (ZMod 2) (ZMod 2 × ZMod 2)) := by
  obtain ⟨_, _, _, hlt, _⟩ := submodule_zmod2_prod_lines_diamond
  exact not_isDistribLattice_iff.mpr ⟨_, _, _, hlt⟩

/-- Concrete algebraic benchmark for Birkhoff's $\mathcal{M}_3$ theorem:
`Submodule (ZMod 2) (ZMod 2 × ZMod 2)` contains a sublattice isomorphic to `ModularM (Fin 3)`. -/
theorem exists_sublattice_modularM_submodule_zmod2_prod :
    ∃ K : Sublattice (Submodule (ZMod 2) (ZMod 2 × ZMod 2)),
      Nonempty (K ≃o ModularM (Fin 3)) :=
  not_isDistribLattice_iff_exists_sublattice_modularM_of_isModularLattice.mp
    not_isDistribLattice_submodule_zmod2_prod

end SubmoduleBenchmark
