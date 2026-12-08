module

public import PaperLib.Order.Lattice.OrthomodularPoset.Basic

/-!
# Orthoposets, Orthomodular Posets, Morphisms, and Two-Valued States

In quantum logic and the algebraic theory of measurement contexts, experimental propositions do not
always admit global binary joins and meets: least upper bounds need only exist for mutually
orthogonal (jointly exclusive) propositions. Abstracting from ortholattices and orthomodular
lattices to bounded partially ordered sets with orthocomplementation yields the categories of
orthoposets and orthomodular posets.

Building on the canonical `Orthoposet` and `OrthomodularPoset` classes from
`PaperLib.Order.Lattice.OrthomodularPoset.Basic`, this module develops order-duality and De Morgan
laws for least upper bounds and greatest lower bounds, orthogonal joins
(`OrthomodularPoset.orthJoin`) and unique relative orthogonal differences
(`OrthomodularPoset.orthDiff`), the bridge back to complementation-based orthomodular lattices
(`OrthomodularPoset.orthomodular_of_orthomodularPoset`,
`OrthomodularPoset.toComplOrthomodularLatticeOfExistsIsLUB`,
`OrthomodularPoset.ofOrthogonalExists`), separation of orthoposets from orthomodular posets on
`BenzeneO6`, bundled orthoposet morphisms (`OrthoposetHom`) and isomorphisms (`OrthoposetIso`),
their order-theoretic characterization, and `{0, 1}`-valued finitely additive states
(`Orthoposet.TwoValuedState`).

## Main definitions

- `PaperLib.Orthoposet.complOrderIso`, `PaperLib.OrthomodularPoset.ofOrthogonalExists`,
  `PaperLib.OrthomodularPoset.orthJoin`, `PaperLib.OrthomodularPoset.orthDiff`,
  `PaperLib.OrthomodularPoset.toComplOrthomodularLatticeOfExistsIsLUB`: self-duality `α ≃o αᵒᵈ`,
  orthogonal joins, unique relative orthogonal differences, and the lattice upgrade.
- `PaperLib.OrthoposetHom`, `PaperLib.OrthoposetIso`, `PaperLib.Orthoposet.TwoValuedState`:
  bundled orthoposet morphisms, isomorphisms, and `{0, 1}`-valued finitely additive states.

## Main results

- `PaperLib.Orthoposet.isGLB_compl_left`, `PaperLib.Orthoposet.isLUB_compl_left`,
  `PaperLib.Orthoposet.isGLB_image_compl_iff_isLUB`,
  `PaperLib.Orthoposet.isLUB_image_compl_iff_isGLB`,
  `PaperLib.Orthoposet.isGLB_pair_compl_iff_isLUB`,
  `PaperLib.Orthoposet.isLUB_pair_compl_iff_isGLB`: left-ordered complement bounds and De Morgan
  duality for `IsLUB`/`IsGLB`.
- `PaperLib.Orthoposet.orthomodular_exists_iff_isLUB_compl`,
  `PaperLib.OrthomodularPoset.exists_isLUB_of_orthogonal`,
  `PaperLib.OrthomodularPoset.orthomodular_exists`,
  `PaperLib.OrthomodularPoset.eq_orthDiff_of_orthogonal_isLUB`,
  `PaperLib.OrthomodularPoset.orthomodular_of_orthomodularPoset`: relative orthogonal-difference
  characterization and Husimi's lattice orthomodular law when binary joins exist.
- `PaperLib.Orthoposet.not_exists_orthogonal_isLUB_benzeneO6`,
  `PaperLib.Orthoposet.not_orthomodular_exists_benzeneO6`: separation of `Orthoposet` from
  `OrthomodularPoset` witnessed on the six-element benzene ortholattice `BenzeneO6`.
- `PaperLib.OrthoposetIso.toOrderIso`, `PaperLib.OrthoposetIso.ofOrderIsoCompl`,
  `PaperLib.OrthoposetIso.isEmpty_benzeneO6_of_orthomodularPoset`,
  `PaperLib.Orthoposet.TwoValuedState.mono`, `PaperLib.Orthoposet.TwoValuedState.comap`:
  characterization of orthoposet morphisms/isomorphisms and state pullbacks.

## References

- P. Pták and S. Pulmannová, *Orthomodular Structures as Quantum Logics*,
  Kluwer Academic Publishers, 1991.
- G. Kalmbach, *Orthomodular Lattices*, Academic Press, 1983,
  `doi:10.1016/s0304-0208(08)73817-9`.
- A. Dvurečenskij and S. Pulmannová, *New Trends in Quantum Structures*,
  Kluwer Academic Publishers, 2000, `doi:10.1007/978-94-017-2422-7`.
-/

public section

namespace PaperLib

open Orthoposet

namespace Orthoposet

section Basic

variable {α : Type*} [Orthoposet α]

/-- Left-ordered greatest lower bound property `IsGLB {xᶜ, x} ⊥` in an orthoposet. -/
theorem isGLB_compl_left (x : α) : IsGLB {xᶜ, x} ⊥ := Set.pair_comm x xᶜ ▸ isGLB_compl x

/-- Left-ordered least upper bound property `IsLUB {xᶜ, x} ⊤` in an orthoposet. -/
theorem isLUB_compl_left (x : α) : IsLUB {xᶜ, x} ⊤ := Set.pair_comm x xᶜ ▸ isLUB_compl x

/-- Orthocomplementation on an orthoposet is bijective. -/
theorem compl_bijective : Function.Bijective (Compl.compl : α → α) := compl_involutive.bijective

/-- Involution symmetry for equality against an orthocomplement: `xᶜ = y ↔ x = yᶜ`. -/
theorem compl_eq_iff_eq_compl {x y : α} : xᶜ = y ↔ x = yᶜ :=
  ⟨fun h ↦ by rw [← h, Orthoposet.compl_compl],
    fun h ↦ by rw [h, Orthoposet.compl_compl]⟩

/-- An element of an orthoposet lies below its own orthocomplement if and only if it is `⊥`. -/
@[simp, grind =] theorem le_compl_self_iff {x : α} : x ≤ xᶜ ↔ x = ⊥ := by
  refine ⟨fun h ↦ le_bot_iff.mp ((isGLB_compl x).2 ?_), fun h ↦ h ▸ bot_le⟩
  rintro y (rfl | rfl)
  · exact le_rfl
  · exact h

/-- An orthocomplement `xᶜ` lies below `x` in an orthoposet if and only if `x = ⊤`. -/
@[simp, grind =] theorem compl_le_self_iff {x : α} : xᶜ ≤ x ↔ x = ⊤ := by
  rw [← Orthoposet.compl_eq_bot, ← le_compl_self_iff, Orthoposet.compl_compl]

/-- Orthocomplementation on an orthoposet is antitone. -/
theorem compl_antitone : Antitone (Compl.compl : α → α) := fun _ _ h ↦ compl_anti h

/-- Orthocomplementation as an order isomorphism `α ≃o αᵒᵈ` between an orthoposet and its dual. -/
def complOrderIso : α ≃o αᵒᵈ where
  toFun x := OrderDual.toDual xᶜ
  invFun x := (OrderDual.ofDual x)ᶜ
  left_inv := compl_compl
  right_inv x := OrderDual.toDual.injective (compl_compl (OrderDual.ofDual x))
  map_rel_iff' := compl_le_compl_iff

/-- Evaluation of `Orthoposet.complOrderIso` on an element `x`. -/
@[simp, grind =] theorem complOrderIso_apply (x : α) :
    complOrderIso x = OrderDual.toDual xᶜ := by rfl

/-- Evaluation of the inverse `Orthoposet.complOrderIso.symm` on a dual element `x`. -/
@[simp, grind =] theorem complOrderIso_symm_apply (x : αᵒᵈ) :
    complOrderIso.symm x = (OrderDual.ofDual x)ᶜ := by rfl

/-- De Morgan duality between `IsGLB` of a complemented set and `IsLUB` of the original set. -/
theorem isGLB_image_compl_iff_isLUB {s : Set α} {a : α} :
    IsGLB (Compl.compl '' s) a ↔ IsLUB s aᶜ := by
  constructor
  · rintro ⟨hlb, hglb⟩
    refine ⟨fun x hx ↦ le_compl_iff_le_compl.mp (hlb ⟨x, hx, rfl⟩), fun b hub ↦ ?_⟩
    rw [Orthoposet.compl_le_iff_compl_le]
    refine hglb ?_
    rintro _ ⟨x, hx, rfl⟩
    exact compl_anti (hub hx)
  · rintro ⟨hub, hlub⟩
    refine ⟨?_, fun b hlb ↦
      compl_le_compl_iff.mp (hlub fun x hx ↦ le_compl_iff_le_compl.mp (hlb ⟨x, hx, rfl⟩))⟩
    rintro _ ⟨x, hx, rfl⟩
    exact le_compl_iff_le_compl.mpr (hub hx)

/-- De Morgan duality between `IsLUB` of a complemented set and `IsGLB` of the original set. -/
theorem isLUB_image_compl_iff_isGLB {s : Set α} {a : α} :
    IsLUB (Compl.compl '' s) a ↔ IsGLB s aᶜ := by
  have himg : Compl.compl '' (Compl.compl '' s) = s := by rw [Set.image_image]; simp
  rw [← himg, isGLB_image_compl_iff_isLUB, himg, Orthoposet.compl_compl]

/-- Binary De Morgan duality between `IsGLB {xᶜ, yᶜ} z` and `IsLUB {x, y} zᶜ`. -/
theorem isGLB_pair_compl_iff_isLUB {x y z : α} : IsGLB {xᶜ, yᶜ} z ↔ IsLUB {x, y} zᶜ := by
  rw [← Set.image_pair Compl.compl x y, isGLB_image_compl_iff_isLUB]

/-- Binary De Morgan duality between `IsLUB {xᶜ, yᶜ} z` and `IsGLB {x, y} zᶜ`. -/
theorem isLUB_pair_compl_iff_isGLB {x y z : α} : IsLUB {xᶜ, yᶜ} z ↔ IsGLB {x, y} zᶜ := by
  rw [← Set.image_pair Compl.compl x y, isLUB_image_compl_iff_isGLB]

/-- Symmetry typeclass instance for `Orthoposet.Orthogonal`. -/
instance instSymmOrthogonal : Std.Symm (Orthogonal (P := α)) := ⟨fun _ _ ↦ Orthogonal.symm⟩

/-- Bottom `⊥` is orthogonal on the left to every element of an orthoposet. -/
theorem orthogonal_bot_left (x : α) : Orthogonal ⊥ x := bot_le

/-- Bottom `⊥` is orthogonal on the right to every element of an orthoposet. -/
theorem orthogonal_bot_right (x : α) : Orthogonal x ⊥ := by simp

/-- An element of an orthoposet is orthogonal to itself if and only if it equals `⊥`. -/
@[grind =] theorem orthogonal_self_iff {x : α} : Orthogonal x x ↔ x = ⊥ := le_compl_self_iff

/-- Every orthocomplement `xᶜ` is orthogonal to `x`. -/
theorem orthogonal_compl_self (x : α) : Orthogonal xᶜ x := by simp

/-- Every element `x` is orthogonal to its orthocomplement `xᶜ`. -/
theorem orthogonal_self_compl (x : α) : Orthogonal x xᶜ := by simp

private lemma isLUB_pair_bot (x : α) : IsLUB {x, ⊥} x := by
  refine ⟨?_, fun b hb ↦ hb (Set.mem_insert x {⊥})⟩
  rintro y (rfl | hy)
  · exact le_rfl
  · rw [Set.mem_singleton_iff.mp hy]
    exact bot_le

/-- In any orthoposet where orthogonal pairs admit least upper bounds, existence of relative
orthogonal differences (`x ≤ y → ∃ d, Orthogonal x d ∧ IsLUB {x, d} y`) is equivalent to the
complemented least-upper-bound law (`x ≤ y → IsLUB {x, yᶜ} z → IsLUB {x, zᶜ} y`). -/
theorem orthomodular_exists_iff_isLUB_compl
    (horth : ∀ {x y : α}, Orthogonal x y → ∃ z : α, IsLUB {x, y} z) :
    (∀ {x y : α}, x ≤ y → ∃ d : α, Orthogonal x d ∧ IsLUB {x, d} y) ↔
      (∀ {x y z : α}, x ≤ y → IsLUB {x, yᶜ} z → IsLUB {x, zᶜ} y) := by
  constructor
  · intro homp x y z hxy hz
    have hxz : x ≤ z := hz.1 (Set.mem_insert x {yᶜ})
    have hycz : yᶜ ≤ z := hz.1 (Set.mem_insert_of_mem x rfl)
    have hxzc : Orthogonal x zᶜ := by simpa using hxz
    have hzcy : zᶜ ≤ y := compl_le_iff_compl_le.mp hycz
    obtain ⟨w, hw⟩ := horth hxzc
    have hwy : w ≤ y := hw.2 (by
      rintro u (rfl | hu)
      · exact hxy
      · exact Set.mem_singleton_iff.mp hu ▸ hzcy)
    obtain ⟨d, hwd, hwdy⟩ := homp hwy
    have hxw : x ≤ w := hw.1 (Set.mem_insert x {zᶜ})
    have hzcw : zᶜ ≤ w := hw.1 (Set.mem_insert_of_mem x rfl)
    have hdy : d ≤ y := hwdy.1 (Set.mem_insert_of_mem w rfl)
    have hzdc : z ≤ dᶜ := hz.2 (by
      rintro u (rfl | hu)
      · exact hxw.trans hwd
      · exact Set.mem_singleton_iff.mp hu ▸ compl_anti hdy)
    have hddc : d ≤ dᶜ := ((le_compl_iff_le_compl.mp hzdc).trans hzcw).trans hwd
    have hd_bot : d = ⊥ := le_compl_self_iff.mp hddc
    rw [hd_bot] at hwdy
    have hwy_eq : w = y := (isLUB_pair_bot w).unique hwdy
    exact hwy_eq ▸ hw
  · intro hlub x y hxy
    have hxyc : Orthogonal x yᶜ := by simpa using hxy
    obtain ⟨z, hz⟩ := horth hxyc
    have hxz : x ≤ z := hz.1 (Set.mem_insert x {yᶜ})
    exact ⟨zᶜ, by simpa using hxz, hlub hxy hz⟩

end Basic

end Orthoposet

namespace OrthomodularPoset

/-- Construct an `OrthomodularPoset` on an existing `[Orthoposet α]` from orthogonal binary suprema
and relative orthogonal differences (`x ≤ y → ∃ d, Orthogonal x d ∧ IsLUB {x, d} y`), preserving
`‹Orthoposet α›` definitionally. -/
@[instance_reducible, expose] def ofOrthogonalExists {α : Type*} [Orthoposet α]
    (exists_isLUB_of_orthogonal :
      ∀ {x y : α}, Orthoposet.Orthogonal x y → ∃ z : α, IsLUB {x, y} z)
    (orthomodular_exists :
      ∀ {x y : α}, x ≤ y → ∃ d : α, Orthoposet.Orthogonal x d ∧ IsLUB {x, d} y) :
    OrthomodularPoset α where
  toOrthoposet := inferInstance
  exists_sup_of_le_compl h := exists_isLUB_of_orthogonal h
  orthomodular {x y} hxy := by
    obtain ⟨z, hz⟩ := exists_isLUB_of_orthogonal (x := x) (y := yᶜ) (by simpa using hxy)
    have hlub : IsLUB {x, zᶜ} y :=
      (Orthoposet.orthomodular_exists_iff_isLUB_compl exists_isLUB_of_orthogonal).mp
        orthomodular_exists hxy hz
    have hglb : IsGLB {y, xᶜ} zᶜ := by
      rw [Set.pair_comm y xᶜ]
      simpa only [Orthoposet.compl_compl] using
        (Orthoposet.isGLB_pair_compl_iff_isLUB (x := x) (y := yᶜ) (z := zᶜ)).mpr
          (by simpa only [Orthoposet.compl_compl] using hz)
    exact ⟨zᶜ, hglb, hlub⟩

section Operations

variable {α : Type*} [OrthomodularPoset α]

/-- Every orthogonal pair `{x, y}` in an orthomodular poset has a least upper bound. -/
theorem exists_isLUB_of_orthogonal {x y : α} (h : Orthogonal x y) : ∃ z : α, IsLUB {x, y} z :=
  exists_sup_of_le_compl h

/-- Orthomodular law for posets: if `x ≤ y`, there exists `d` orthogonal to `x` with
`IsLUB {x, d} y`. -/
theorem orthomodular_exists {x y : α} (h : x ≤ y) :
    ∃ d : α, Orthogonal x d ∧ IsLUB {x, d} y := by
  obtain ⟨d, hglb, hlub⟩ := OrthomodularPoset.orthomodular h
  exact ⟨d, le_compl_iff_le_compl.mpr (hglb.1 (Set.mem_insert_of_mem y rfl)), hlub⟩

/-- Complemented least-upper-bound form of orthomodularity: if `x ≤ y` and `IsLUB {x, yᶜ} z`, then
`IsLUB {x, zᶜ} y`. -/
theorem isLUB_compl_of_le_of_isLUB {x y z : α} (hxy : x ≤ y) (hz : IsLUB {x, yᶜ} z) :
    IsLUB {x, zᶜ} y :=
  (orthomodular_exists_iff_isLUB_compl exists_isLUB_of_orthogonal).mp orthomodular_exists hxy hz

/-- The orthogonal join `x ⊕ y` (least upper bound of `{x, y}`) of an orthogonal pair
`h : Orthogonal x y` in an orthomodular poset. -/
noncomputable def orthJoin {x y : α} (h : Orthogonal x y) : α :=
  (exists_isLUB_of_orthogonal h).choose

/-- The orthogonal join `orthJoin h` is the least upper bound of `{x, y}`. -/
theorem isLUB_orthJoin {x y : α} (h : Orthogonal x y) : IsLUB {x, y} (orthJoin h) :=
  (exists_isLUB_of_orthogonal h).choose_spec

/-- The left summand lies below its orthogonal join. -/
theorem le_orthJoin_left {x y : α} (h : Orthogonal x y) : x ≤ orthJoin h :=
  (isLUB_orthJoin h).1 (Set.mem_insert x {y})

/-- The right summand lies below its orthogonal join. -/
theorem le_orthJoin_right {x y : α} (h : Orthogonal x y) : y ≤ orthJoin h :=
  (isLUB_orthJoin h).1 (Set.mem_insert_of_mem x rfl)

/-- Universal least-upper-bound property of `orthJoin`. -/
theorem orthJoin_le {x y z : α} (h : Orthogonal x y) (hx : x ≤ z) (hy : y ≤ z) :
    orthJoin h ≤ z :=
  (isLUB_orthJoin h).2 (by
    rintro u (rfl | hu)
    · exact hx
    · exact Set.mem_singleton_iff.mp hu ▸ hy)

/-- Order-characterization of upper bounds of `orthJoin h`. -/
@[simp, grind =] theorem orthJoin_le_iff {x y z : α} (h : Orthogonal x y) :
    orthJoin h ≤ z ↔ x ≤ z ∧ y ≤ z :=
  ⟨fun hz ↦ ⟨(le_orthJoin_left h).trans hz, (le_orthJoin_right h).trans hz⟩,
    fun ⟨hx, hy⟩ ↦ orthJoin_le h hx hy⟩

/-- Uniqueness of the orthogonal join: any least upper bound of `{x, y}` equals `orthJoin h`. -/
theorem eq_orthJoin_of_isLUB {x y z : α} (h : Orthogonal x y) (hz : IsLUB {x, y} z) :
    z = orthJoin h :=
  hz.unique (isLUB_orthJoin h)

/-- Orthogonal join is commutative (`orthJoin h = orthJoin h.symm`). -/
theorem orthJoin_comm {x y : α} (h : Orthogonal x y) : orthJoin h = orthJoin h.symm :=
  (isLUB_orthJoin h).unique (Set.pair_comm x y ▸ isLUB_orthJoin h.symm)

/-- Joining `⊥` on the left yields the right summand. -/
@[simp, grind =] theorem orthJoin_bot_left {x : α} (h : Orthogonal ⊥ x) : orthJoin h = x :=
  le_antisymm (orthJoin_le h bot_le le_rfl) (le_orthJoin_right h)

/-- Joining `⊥` on the right yields the left summand. -/
@[simp, grind =] theorem orthJoin_bot_right {x : α} (h : Orthogonal x ⊥) : orthJoin h = x :=
  le_antisymm (orthJoin_le h le_rfl bot_le) (le_orthJoin_left h)

/-- Joining `xᶜ` with `x` yields `⊤`. -/
@[simp, grind =] theorem orthJoin_compl_self {x : α} (h : Orthogonal xᶜ x) : orthJoin h = ⊤ :=
  (isLUB_orthJoin h).unique (isLUB_compl_left x)

/-- Joining `x` with `xᶜ` yields `⊤`. -/
@[simp, grind =] theorem orthJoin_self_compl {x : α} (h : Orthogonal x xᶜ) : orthJoin h = ⊤ :=
  (isLUB_orthJoin h).unique (isLUB_compl x)

/-- The relative orthogonal difference `y ⊖ x = (x ⊕ yᶜ)ᶜ` for `h : x ≤ y` in an orthomodular
poset. -/
noncomputable def orthDiff {x y : α} (h : x ≤ y) : α :=
  (orthJoin (x := x) (y := yᶜ) (by simpa using h))ᶜ

/-- Definitional equality unfolding `OrthomodularPoset.orthDiff`. -/
lemma orthDiff_def {x y : α} (h : x ≤ y) :
    orthDiff h = (orthJoin (x := x) (y := yᶜ) (by simpa using h))ᶜ := by rfl

/-- For `h : x ≤ y`, `x` is orthogonal to the relative difference `orthDiff h`. -/
theorem orthogonal_orthDiff {x y : α} (h : x ≤ y) : Orthogonal x (orthDiff h) := by
  rw [orthogonal_iff, orthDiff_def, Orthoposet.compl_compl]
  exact le_orthJoin_left _

/-- The relative difference `orthDiff h` lies below `y`. -/
theorem orthDiff_le {x y : α} (h : x ≤ y) : orthDiff h ≤ y := by
  rw [orthDiff_def, Orthoposet.compl_le_iff_compl_le]
  exact le_orthJoin_right _

/-- Orthomodular decomposition: for `h : x ≤ y`, `y` is the least upper bound of
`{x, orthDiff h}`. -/
theorem isLUB_orthDiff {x y : α} (h : x ≤ y) : IsLUB {x, orthDiff h} y :=
  isLUB_compl_of_le_of_isLUB h (isLUB_orthJoin _)

/-- Meet characterization of relative difference: `orthDiff h` is the greatest lower bound of
`{y, xᶜ}`. -/
theorem isGLB_orthDiff {x y : α} (h : x ≤ y) : IsGLB {y, xᶜ} (orthDiff h) := by
  rw [Set.pair_comm y xᶜ]
  have hlub : IsLUB {x, yᶜ} (orthDiff h)ᶜ := by
    rw [orthDiff_def, Orthoposet.compl_compl]
    exact isLUB_orthJoin _
  have hglb := (isGLB_pair_compl_iff_isLUB (x := x) (y := yᶜ) (z := orthDiff h)).mpr hlub
  simpa only [Orthoposet.compl_compl] using hglb

/-- Uniqueness of the relative orthogonal difference in an orthomodular poset: if `x ≤ y`,
`Orthogonal x d`, and `IsLUB {x, d} y`, then `d = orthDiff h`. -/
theorem eq_orthDiff_of_orthogonal_isLUB {x y d : α} (h : x ≤ y) (hxd : Orthogonal x d)
    (hd : IsLUB {x, d} y) : d = orthDiff h := by
  have hdy : d ≤ y := hd.1 (Set.mem_insert_of_mem x rfl)
  have hdxc : d ≤ xᶜ := hxd.symm
  have hd_le : d ≤ orthDiff h := (isGLB_orthDiff h).2 (by
    rintro u (rfl | hu)
    · exact hdy
    · exact Set.mem_singleton_iff.mp hu ▸ hdxc)
  obtain ⟨e, hde, hde_lub⟩ := orthomodular_exists hd_le
  have he_diff : e ≤ orthDiff h := hde_lub.1 (Set.mem_insert_of_mem d rfl)
  have hx_ec : x ≤ eᶜ :=
    le_compl_iff_le_compl.mp (he_diff.trans (orthogonal_orthDiff h).symm)
  have hy_ec : y ≤ eᶜ := hd.2 (by
    rintro u (rfl | hu)
    · exact hx_ec
    · exact Set.mem_singleton_iff.mp hu ▸ hde)
  have he_bot : e = ⊥ := le_compl_self_iff.mp ((he_diff.trans (orthDiff_le h)).trans hy_ec)
  rw [he_bot] at hde_lub
  have hd_lub : IsLUB {d, ⊥} d := ⟨by
    rintro u (rfl | hu)
    · exact le_rfl
    · exact Set.mem_singleton_iff.mp hu ▸ bot_le,
    fun b hb ↦ hb (Set.mem_insert d {⊥})⟩
  exact hd_lub.unique hde_lub

/-- The relative orthogonal difference of `x` from itself is `⊥`. -/
@[simp, grind =] theorem orthDiff_self (x : α) : orthDiff (le_refl x) = ⊥ :=
  (eq_orthDiff_of_orthogonal_isLUB (le_refl x) (orthogonal_bot_right x)
    ⟨by rintro u (rfl | hu); exacts [le_rfl, Set.mem_singleton_iff.mp hu ▸ bot_le],
      fun _ hb ↦ hb (Set.mem_insert x {⊥})⟩).symm

/-- The relative orthogonal difference of `x` above `⊥` is `x`. -/
@[simp, grind =] theorem orthDiff_bot_left (x : α) : orthDiff (bot_le : ⊥ ≤ x) = x :=
  (eq_orthDiff_of_orthogonal_isLUB bot_le (orthogonal_bot_left x)
    ⟨by rintro u (rfl | hu); exacts [bot_le, Set.mem_singleton_iff.mp hu ▸ le_rfl],
      fun _ hb ↦ hb (Set.mem_insert_of_mem ⊥ rfl)⟩).symm

/-- The relative orthogonal difference of `⊤` above `x` is `xᶜ`. -/
@[simp, grind =] theorem orthDiff_top_right (x : α) : orthDiff (le_top : x ≤ ⊤) = xᶜ :=
  (eq_orthDiff_of_orthogonal_isLUB le_top (orthogonal_self_compl x) (isLUB_compl x)).symm

/-- Husimi's lattice orthomodular law `y = x ⊔ (y ⊓ xᶜ)` holds in any orthomodular poset equipped
with binary join and meet operations witnessing `IsLUB` and `IsGLB`. -/
theorem orthomodular_of_orthomodularPoset [Max α] [Min α]
    (hsup : ∀ a b : α, IsLUB {a, b} (a ⊔ b)) (hinf : ∀ a b : α, IsGLB {a, b} (a ⊓ b))
    {x y : α} (h : x ≤ y) : y = x ⊔ (y ⊓ xᶜ) := by
  have hdiff : y ⊓ xᶜ = orthDiff h := (hinf y xᶜ).unique (isGLB_orthDiff h)
  rw [hdiff]
  exact (isLUB_orthDiff h).unique (hsup x (orthDiff h))

/-- An orthomodular poset in which every pair of elements admits a least upper bound upgrades
canonically to a `ComplOrthomodularLattice`. -/
@[instance_reducible, expose] noncomputable def toComplOrthomodularLatticeOfExistsIsLUB
    (hsup : ∀ x y : α, ∃ z : α, IsLUB {x, y} z) : ComplOrthomodularLattice α := by
  let supFn : α → α → α := fun x y ↦ (hsup x y).choose
  have hsup_lub : ∀ x y : α, IsLUB {x, y} (supFn x y) := fun x y ↦ (hsup x y).choose_spec
  let infFn : α → α → α := fun x y ↦ (supFn xᶜ yᶜ)ᶜ
  have hinf_glb : ∀ x y : α, IsGLB {x, y} (infFn x y) := fun x y ↦ by
    have hlub : IsLUB {xᶜ, yᶜ} (infFn x y)ᶜ := by
      dsimp only [infFn]
      rw [Orthoposet.compl_compl]
      exact hsup_lub xᶜ yᶜ
    have hglb := (isGLB_pair_compl_iff_isLUB (x := xᶜ) (y := yᶜ) (z := infFn x y)).mpr hlub
    simpa only [Orthoposet.compl_compl] using hglb
  let instLat : Lattice α := Lattice.ofIsLUBofIsGLB supFn infFn hsup_lub hinf_glb
  exact
    { instLat with
      le_top := fun _ ↦ le_top
      bot_le := fun _ ↦ bot_le
      compl_compl := Orthoposet.compl_compl
      compl_anti := Orthoposet.compl_anti
      inf_compl_eq_bot := fun x ↦ (hinf_glb x xᶜ).unique (isGLB_compl x)
      sup_compl_eq_top := fun x ↦ (hsup_lub x xᶜ).unique (isLUB_compl x)
      orthomodular := fun {x y} h ↦
        @orthomodular_of_orthomodularPoset α _ instLat.toMax instLat.toMin hsup_lub hinf_glb x y h }

end Operations

end OrthomodularPoset

/-- On any ortholattice, Husimi's lattice orthomodular law is equivalent to the poset orthomodular
axiom `x ≤ y → ∃ d, Orthogonal x d ∧ IsLUB {x, d} y`. -/
theorem Ortholattice.orthomodular_iff_orthomodular_exists {L : Type*} [Ortholattice L] :
    (∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) ↔
      (∀ ⦃x y : L⦄, x ≤ y → ∃ d : L, Orthoposet.Orthogonal x d ∧ IsLUB {x, d} y) := by
  constructor
  · intro hom x y hxy
    refine ⟨y ⊓ xᶜ, Orthoposet.le_compl_iff_le_compl.mpr inf_le_right, ?_⟩
    nth_rw 2 [hom hxy]
    exact isLUB_pair
  · intro homp x y hxy
    let instOMP : OrthomodularPoset L :=
      OrthomodularPoset.ofOrthogonalExists (fun _ ↦ ⟨_, isLUB_pair⟩) (fun h ↦ homp h)
    exact @OrthomodularPoset.orthomodular_of_orthomodularPoset L instOMP _ _
      (fun _ _ ↦ isLUB_pair) (fun _ _ ↦ isGLB_pair) x y hxy

namespace Orthoposet

/-- Concrete witness on the six-element benzene orthoposet `BenzeneO6`: although `a ≤ bᶜ`, there is
no element `d` orthogonal to `a` with `IsLUB {a, d} bᶜ`. -/
theorem not_exists_orthogonal_isLUB_benzeneO6 :
    ¬ ∃ d : BenzeneO6, Orthogonal BenzeneO6.a d ∧ IsLUB {BenzeneO6.a, d} BenzeneO6.bᶜ := by
  rintro ⟨d, had, hlub⟩
  rw [orthogonal_iff] at had
  have hd_le : d ≤ BenzeneO6.bᶜ := hlub.1 (Set.mem_insert_of_mem BenzeneO6.a rfl)
  cases d with
  | bot =>
    have hba : BenzeneO6.bᶜ ≤ BenzeneO6.a := hlub.2 (by
      rintro _ (rfl | h)
      · rfl
      · exact Set.mem_singleton_iff.mp h ▸ rfl)
    nomatch hba
  | a | bCompl | top => nomatch had
  | b | aCompl => nomatch hd_le

/-- The six-element benzene ortholattice `BenzeneO6` is an `Orthoposet` that fails the
`OrthomodularPoset` relative-difference axiom `orthomodular_exists`. -/
theorem not_orthomodular_exists_benzeneO6 :
    ¬ ∀ ⦃x y : BenzeneO6⦄, x ≤ y → ∃ d : BenzeneO6, Orthogonal x d ∧ IsLUB {x, d} y :=
  fun h ↦ not_exists_orthogonal_isLUB_benzeneO6 (h rfl)

end Orthoposet

/-- A bundled morphism of orthoposets: a monotone map preserving `⊤`, orthocomplementation `ᶜ`, and
least upper bounds of orthogonal pairs. -/
structure OrthoposetHom (α β : Type*) [Orthoposet α] [Orthoposet β] where
  /-- Underlying function of an orthoposet morphism. -/
  toFun : α → β
  /-- An orthoposet morphism is monotone. -/
  monotone' : Monotone toFun
  /-- An orthoposet morphism preserves the top element `⊤`. -/
  map_top' : toFun ⊤ = ⊤
  /-- An orthoposet morphism commutes with orthocomplementation `ᶜ`. -/
  map_compl' : ∀ x : α, toFun xᶜ = (toFun x)ᶜ
  /-- An orthoposet morphism preserves least upper bounds of orthogonal pairs. -/
  map_orthogonal_isLUB' :
    ∀ {x y z : α}, Orthoposet.Orthogonal x y → IsLUB {x, y} z → IsLUB {toFun x, toFun y} (toFun z)

namespace OrthoposetHom

section Orthoposet

variable {α β γ : Type*} [Orthoposet α] [Orthoposet β] [Orthoposet γ]

/-- `FunLike` coercion from bundled orthoposet morphisms to functions. -/
instance instFunLike : FunLike (OrthoposetHom α β) α β where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for orthoposet morphisms: two morphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : OrthoposetHom α β} (h : ∀ x : α, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every orthoposet morphism is monotone. -/
theorem mono (f : OrthoposetHom α β) : Monotone f := f.monotone'

/-- Bundled `OrderHom` underlying an orthoposet morphism. -/
def toOrderHom (f : OrthoposetHom α β) : α →o β where
  toFun := f
  monotone' := f.mono

/-- Pointwise evaluation of `OrthoposetHom.toOrderHom`. -/
@[simp, grind =] theorem toOrderHom_apply (f : OrthoposetHom α β) (x : α) :
    f.toOrderHom x = f x := by rfl

/-- Every orthoposet morphism maps `⊤` to `⊤`. -/
@[simp, grind =] theorem map_top (f : OrthoposetHom α β) : f ⊤ = ⊤ := f.map_top'

/-- Every orthoposet morphism commutes with orthocomplementation `ᶜ`. -/
@[simp, grind =] theorem map_compl (f : OrthoposetHom α β) (x : α) : f xᶜ = (f x)ᶜ :=
  f.map_compl' x

/-- Every orthoposet morphism maps `⊥` to `⊥`. -/
@[simp, grind =] theorem map_bot (f : OrthoposetHom α β) : f ⊥ = ⊥ := by
  rw [← Orthoposet.compl_top, f.map_compl, f.map_top, Orthoposet.compl_top]

/-- Every orthoposet morphism preserves orthogonality. -/
theorem map_orthogonal (f : OrthoposetHom α β) {x y : α} (h : Orthoposet.Orthogonal x y) :
    Orthoposet.Orthogonal (f x) (f y) := by
  rw [Orthoposet.orthogonal_iff, ← f.map_compl]
  exact f.mono h

/-- For any complement-preserving map between orthoposets, monotonicity is equivalent to preserving
orthogonality. -/
theorem monotone_iff_map_orthogonal {f : α → β} (hc : ∀ x : α, f xᶜ = (f x)ᶜ) :
    Monotone f ↔ ∀ {x y : α}, Orthoposet.Orthogonal x y → Orthoposet.Orthogonal (f x) (f y) := by
  refine ⟨fun hm x y h ↦ ?_, fun ho x y h ↦ ?_⟩
  · rw [Orthoposet.orthogonal_iff, ← hc]; exact hm h
  · have horth : Orthoposet.Orthogonal x yᶜ := by
      rw [Orthoposet.orthogonal_iff, Orthoposet.compl_compl]; exact h
    have h' := ho horth
    rwa [Orthoposet.orthogonal_iff, hc, Orthoposet.compl_compl] at h'

/-- Every orthoposet morphism preserves least upper bounds of orthogonal pairs. -/
theorem map_orthogonal_isLUB (f : OrthoposetHom α β) {x y z : α}
    (hxy : Orthoposet.Orthogonal x y) (hz : IsLUB {x, y} z) :
    IsLUB {f x, f y} (f z) :=
  f.map_orthogonal_isLUB' hxy hz

variable (α) in
/-- Identity morphism on an orthoposet `α`. -/
protected def id : OrthoposetHom α α where
  toFun x := x
  monotone' := monotone_id
  map_top' := rfl
  map_compl' _ := rfl
  map_orthogonal_isLUB' _ hz := hz

/-- Pointwise evaluation of the identity orthoposet morphism. -/
@[simp, grind =] theorem id_apply (x : α) : OrthoposetHom.id α x = x := by rfl

/-- Composition of orthoposet morphisms. -/
def comp (f : OrthoposetHom β γ) (g : OrthoposetHom α β) : OrthoposetHom α γ where
  toFun x := f (g x)
  monotone' := f.mono.comp g.mono
  map_top' := by rw [g.map_top, f.map_top]
  map_compl' x := by rw [g.map_compl, f.map_compl]
  map_orthogonal_isLUB' hxy hz :=
    f.map_orthogonal_isLUB (g.map_orthogonal hxy) (g.map_orthogonal_isLUB hxy hz)

/-- Pointwise evaluation of composed orthoposet morphisms. -/
@[simp, grind =] theorem comp_apply (f : OrthoposetHom β γ) (g : OrthoposetHom α β) (x : α) :
    (f.comp g) x = f (g x) := by rfl

/-- Right-identity law for composition of orthoposet morphisms. -/
@[simp, grind =] theorem comp_id (f : OrthoposetHom α β) : f.comp (OrthoposetHom.id α) = f := by
  ext x; rfl

/-- Left-identity law for composition of orthoposet morphisms. -/
@[simp, grind =] theorem id_comp (f : OrthoposetHom α β) : (OrthoposetHom.id β).comp f = f := by
  ext x; rfl

/-- Any order isomorphism `e : α ≃o β` between orthoposets that commutes with orthocomplementation
induces an orthoposet morphism. -/
def ofOrderIsoCompl (e : α ≃o β) (hc : ∀ x : α, e xᶜ = (e x)ᶜ) : OrthoposetHom α β where
  toFun := e
  monotone' := e.monotone
  map_top' := OrderIso.map_top e
  map_compl' := hc
  map_orthogonal_isLUB' {x y z} _ hz := by
    rw [← Set.image_pair e x y]
    exact (e.isLUB_image' (s := {x, y}) (x := z)).mpr hz

/-- Pointwise evaluation of `OrthoposetHom.ofOrderIsoCompl`. -/
@[simp, grind =] theorem ofOrderIsoCompl_apply (e : α ≃o β) (hc : ∀ x : α, e xᶜ = (e x)ᶜ)
    (x : α) : ofOrderIsoCompl e hc x = e x := by rfl

end Orthoposet

section CompAssoc

variable {α β γ δ : Type*} [Orthoposet α] [Orthoposet β] [Orthoposet γ] [Orthoposet δ]

/-- Associativity of composition of orthoposet morphisms. -/
theorem comp_assoc (f : OrthoposetHom γ δ) (g : OrthoposetHom β γ) (h : OrthoposetHom α β) :
    (f.comp g).comp h = f.comp (g.comp h) := by rfl

end CompAssoc

section OrthomodularDomain

variable {α β : Type*} [OrthomodularPoset α] [Orthoposet β]

/-- On an orthomodular poset domain, preserving `⊤`, `ᶜ`, and orthogonal least upper bounds
automatically entails monotonicity, hence defines an `OrthoposetHom`. -/
def ofOrthomodular (toFun : α → β) (map_top' : toFun ⊤ = ⊤)
    (map_compl' : ∀ x : α, toFun xᶜ = (toFun x)ᶜ)
    (map_orthogonal_isLUB' :
      ∀ {x y z : α}, Orthoposet.Orthogonal x y → IsLUB {x, y} z →
        IsLUB {toFun x, toFun y} (toFun z)) :
    OrthoposetHom α β where
  toFun := toFun
  monotone' _ _ hxy := by
    obtain ⟨d, hxd, hlub⟩ := OrthomodularPoset.orthomodular_exists hxy
    exact (map_orthogonal_isLUB' hxd hlub).1 (Set.mem_insert _ _)
  map_top' := map_top'
  map_compl' := map_compl'
  map_orthogonal_isLUB' := map_orthogonal_isLUB'

/-- Pointwise evaluation of `OrthoposetHom.ofOrthomodular`. -/
@[simp, grind =] theorem ofOrthomodular_apply (toFun : α → β) (map_top' : toFun ⊤ = ⊤)
    (map_compl' : ∀ x : α, toFun xᶜ = (toFun x)ᶜ)
    (map_orthogonal_isLUB' :
      ∀ {x y z : α}, Orthoposet.Orthogonal x y → IsLUB {x, y} z →
        IsLUB {toFun x, toFun y} (toFun z))
    (x : α) :
    ofOrthomodular toFun map_top' map_compl' map_orthogonal_isLUB' x = toFun x := by rfl

end OrthomodularDomain

section OrthomodularBoth

variable {α β : Type*} [OrthomodularPoset α] [OrthomodularPoset β]

/-- An orthoposet morphism between orthomodular posets preserves orthogonal joins `orthJoin`. -/
theorem map_orthJoin (f : OrthoposetHom α β) {x y : α} (h : Orthoposet.Orthogonal x y) :
    f (OrthomodularPoset.orthJoin h) = OrthomodularPoset.orthJoin (f.map_orthogonal h) :=
  (f.map_orthogonal_isLUB h (OrthomodularPoset.isLUB_orthJoin h)).unique
    (OrthomodularPoset.isLUB_orthJoin (f.map_orthogonal h))

/-- An orthoposet morphism between orthomodular posets preserves relative orthogonal differences
`orthDiff`. -/
theorem map_orthDiff (f : OrthoposetHom α β) {x y : α} (h : x ≤ y) :
    f (OrthomodularPoset.orthDiff h) = OrthomodularPoset.orthDiff (f.mono h) :=
  OrthomodularPoset.eq_orthDiff_of_orthogonal_isLUB (f.mono h)
    (f.map_orthogonal (OrthomodularPoset.orthogonal_orthDiff h))
    (f.map_orthogonal_isLUB (OrthomodularPoset.orthogonal_orthDiff h)
      (OrthomodularPoset.isLUB_orthDiff h))

end OrthomodularBoth

end OrthoposetHom

/-- A bundled isomorphism of orthoposets consisting of mutually inverse orthoposet morphisms. -/
structure OrthoposetIso (α β : Type*) [Orthoposet α] [Orthoposet β] where
  /-- Forward orthoposet morphism of the isomorphism. -/
  toHom : OrthoposetHom α β
  /-- Inverse orthoposet morphism of the isomorphism. -/
  invHom : OrthoposetHom β α
  /-- Left-inverse law `invHom (toHom x) = x`. -/
  left_inv : Function.LeftInverse invHom toHom
  /-- Right-inverse law `toHom (invHom y) = y`. -/
  right_inv : Function.RightInverse invHom toHom

namespace OrthoposetIso

section Orthoposet

variable {α β γ : Type*} [Orthoposet α] [Orthoposet β] [Orthoposet γ]

/-- `EquivLike` instance equipping `OrthoposetIso α β` with coercion to bijections. -/
instance instEquivLike : EquivLike (OrthoposetIso α β) α β where
  coe e := e.toHom
  inv e := e.invHom
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁
    cases e₂
    congr
    · exact DFunLike.coe_injective h₁
    · exact DFunLike.coe_injective h₂

/-- Extensionality for orthoposet isomorphisms: two isomorphisms are equal if they agree
pointwise. -/
@[ext] theorem ext {e₁ e₂ : OrthoposetIso α β} (h : ∀ x : α, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Applying `e.toHom` agrees with applying `e`. -/
@[simp, grind =] theorem toHom_apply (e : OrthoposetIso α β) (x : α) : e.toHom x = e x := by rfl

variable (α) in
/-- Identity isomorphism on an orthoposet `α`. -/
def refl : OrthoposetIso α α where
  toHom := OrthoposetHom.id α
  invHom := OrthoposetHom.id α
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pointwise evaluation of `OrthoposetIso.refl`. -/
@[simp, grind =] theorem refl_apply (x : α) : refl α x = x := by rfl

/-- Inverse of an orthoposet isomorphism. -/
@[expose] def symm (e : OrthoposetIso α β) : OrthoposetIso β α where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Applying `e.invHom` agrees with applying `e.symm`. -/
@[simp, grind =] theorem invHom_apply (e : OrthoposetIso α β) (y : β) :
    e.invHom y = e.symm y := by rfl

/-- Left-inverse cancellation `e.symm (e x) = x` for an orthoposet isomorphism. -/
@[simp, grind =] theorem symm_apply_apply (e : OrthoposetIso α β) (x : α) :
    e.symm (e x) = x := e.left_inv x

/-- Right-inverse cancellation `e (e.symm y) = y` for an orthoposet isomorphism. -/
@[simp, grind =] theorem apply_symm_apply (e : OrthoposetIso α β) (y : β) :
    e (e.symm y) = y := e.right_inv y

/-- Double symmetry `e.symm.symm = e` for orthoposet isomorphisms. -/
@[simp, grind =] theorem symm_symm (e : OrthoposetIso α β) : e.symm.symm = e := by rfl

/-- Underlying bijection `α ≃ β` of an orthoposet isomorphism. -/
@[expose] def toEquiv (e : OrthoposetIso α β) : α ≃ β where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv

/-- Pointwise evaluation of `OrthoposetIso.toEquiv`. -/
@[simp, grind =] theorem toEquiv_apply (e : OrthoposetIso α β) (x : α) : e.toEquiv x = e x := by rfl

/-- Every orthoposet isomorphism maps `⊤` to `⊤`. -/
@[simp, grind =] theorem map_top (e : OrthoposetIso α β) : e ⊤ = ⊤ := e.toHom.map_top

/-- Every orthoposet isomorphism maps `⊥` to `⊥`. -/
@[simp, grind =] theorem map_bot (e : OrthoposetIso α β) : e ⊥ = ⊥ := e.toHom.map_bot

/-- Every orthoposet isomorphism commutes with orthocomplementation `ᶜ`. -/
@[simp, grind =] theorem map_compl (e : OrthoposetIso α β) (x : α) : e xᶜ = (e x)ᶜ :=
  e.toHom.map_compl x

/-- Any order isomorphism `e : α ≃o β` between orthoposets that commutes with orthocomplementation
is an isomorphism of orthoposets. -/
def ofOrderIsoCompl (e : α ≃o β) (hc : ∀ x : α, e xᶜ = (e x)ᶜ) : OrthoposetIso α β where
  toHom := OrthoposetHom.ofOrderIsoCompl e hc
  invHom := OrthoposetHom.ofOrderIsoCompl e.symm fun y ↦ e.injective (by
    rw [e.apply_symm_apply, hc, e.apply_symm_apply])
  left_inv := e.left_inv
  right_inv := e.right_inv

/-- Pointwise evaluation of `OrthoposetIso.ofOrderIsoCompl`. -/
@[simp, grind =] theorem ofOrderIsoCompl_apply (e : α ≃o β) (hc : ∀ x : α, e xᶜ = (e x)ᶜ)
    (x : α) : ofOrderIsoCompl e hc x = e x := by rfl

/-- Pointwise evaluation of the inverse `(OrthoposetIso.ofOrderIsoCompl e hc).symm`. -/
@[simp, grind =] theorem ofOrderIsoCompl_symm_apply (e : α ≃o β) (hc : ∀ x : α, e xᶜ = (e x)ᶜ)
    (y : β) : (ofOrderIsoCompl e hc).symm y = e.symm y := by rfl

/-- Transitive composition of orthoposet isomorphisms. -/
def trans (e₁ : OrthoposetIso α β) (e₂ : OrthoposetIso β γ) : OrthoposetIso α γ where
  toHom := e₂.toHom.comp e₁.toHom
  invHom := e₁.invHom.comp e₂.invHom
  left_inv x := by simp [OrthoposetHom.comp_apply]
  right_inv z := by simp [OrthoposetHom.comp_apply]

/-- Pointwise evaluation of `OrthoposetIso.trans`. -/
@[simp, grind =] theorem trans_apply (e₁ : OrthoposetIso α β) (e₂ : OrthoposetIso β γ) (x : α) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

/-- Every isomorphism between orthoposets reflects and preserves the partial order. -/
@[simp, grind =] theorem map_le_map_iff (e : OrthoposetIso α β) {x y : α} : e x ≤ e y ↔ x ≤ y :=
  ⟨fun h ↦ by simpa only [invHom_apply, symm_apply_apply] using e.invHom.mono h,
    fun h ↦ e.toHom.mono h⟩

/-- Every isomorphism between orthoposets reflects and preserves orthogonality. -/
@[grind =] theorem map_orthogonal_iff (e : OrthoposetIso α β) {x y : α} :
    Orthoposet.Orthogonal (e x) (e y) ↔ Orthoposet.Orthogonal x y := by
  rw [Orthoposet.orthogonal_iff, Orthoposet.orthogonal_iff, ← e.map_compl, e.map_le_map_iff]

/-- Every isomorphism between orthoposets induces an order isomorphism `α ≃o β`. -/
@[expose] def toOrderIso (e : OrthoposetIso α β) : α ≃o β where
  toEquiv := e.toEquiv
  map_rel_iff' := e.map_le_map_iff

/-- Pointwise evaluation of `OrthoposetIso.toOrderIso`. -/
@[simp, grind =] theorem toOrderIso_apply (e : OrthoposetIso α β) (x : α) :
    e.toOrderIso x = e x := by rfl

/-- Converting `ofOrderIsoCompl e hc` to an `OrderIso` recovers `e`. -/
@[simp, grind =] theorem toOrderIso_ofOrderIsoCompl (e : α ≃o β) (hc : ∀ x : α, e xᶜ = (e x)ᶜ) :
    (ofOrderIsoCompl e hc).toOrderIso = e := by ext x; rfl

/-- Rebuilding an `OrthoposetIso` from `e.toOrderIso` recovers `e`. -/
@[simp, grind =] theorem ofOrderIsoCompl_toOrderIso (e : OrthoposetIso α β) :
    ofOrderIsoCompl e.toOrderIso e.map_compl = e := by ext x; rfl

end Orthoposet

section OrthomodularTransfer

/-- Every orthoposet isomorphic to an orthomodular poset satisfies the existential orthomodular
law. -/
theorem orthomodular_exists_of_orthomodularPoset {α β : Type*} [Orthoposet α]
    [OrthomodularPoset β] (e : OrthoposetIso α β) {x y : α} (h : x ≤ y) :
    ∃ d : α, Orthoposet.Orthogonal x d ∧ IsLUB {x, d} y := by
  obtain ⟨d', hxd', hlub'⟩ := OrthomodularPoset.orthomodular_exists (e.toHom.mono h)
  refine ⟨e.symm d', e.map_orthogonal_iff.mp (by simpa using hxd'), ?_⟩
  have himg : e.toOrderIso '' ({x, e.symm d'} : Set α) = {e x, d'} := by
    rw [Set.image_pair, toOrderIso_apply, toOrderIso_apply, apply_symm_apply]
  exact (e.toOrderIso.isLUB_image' (s := {x, e.symm d'}) (x := y)).mp (by simpa [himg] using hlub')

/-- No orthomodular poset is orthoposet-isomorphic to the six-element benzene ortholattice
`BenzeneO6`. -/
theorem isEmpty_benzeneO6_of_orthomodularPoset {β : Type*} [OrthomodularPoset β] :
    IsEmpty (OrthoposetIso BenzeneO6 β) :=
  ⟨fun e ↦ Orthoposet.not_orthomodular_exists_benzeneO6
    fun _ _ h ↦ e.orthomodular_exists_of_orthomodularPoset h⟩

end OrthomodularTransfer

end OrthoposetIso

namespace Orthoposet

/-- A two-valued (`{0, 1}`-valued) state on an orthoposet `α`: a monotone map `s : α → ℕ` taking
values in `{0, 1}` with `s ⊤ = 1` that is additive across least upper bounds of orthogonal pairs. -/
structure TwoValuedState (α : Type*) [Orthoposet α] where
  /-- Underlying `{0, 1}`-valued evaluation map of a two-valued state. -/
  toFun : α → ℕ
  /-- Every proposition receives value `0` or `1`. -/
  apply_eq_zero_or_one' : ∀ x : α, toFun x = 0 ∨ toFun x = 1
  /-- The top proposition `⊤` has state value `1`. -/
  map_top' : toFun ⊤ = 1
  /-- A two-valued state is monotone. -/
  monotone' : Monotone toFun
  /-- Additivity across least upper bounds of orthogonal pairs. -/
  map_orthogonal_isLUB' :
    ∀ {x y z : α}, Orthogonal x y → IsLUB {x, y} z → toFun z = toFun x + toFun y

namespace TwoValuedState

section Orthoposet

variable {α β γ : Type*} [Orthoposet α] [Orthoposet β] [Orthoposet γ]

/-- `FunLike` coercion from two-valued states to functions `α → ℕ`. -/
instance instFunLike : FunLike (TwoValuedState α) α ℕ where
  coe := toFun
  coe_injective s₁ s₂ h := by cases s₁; cases s₂; congr

/-- Extensionality for two-valued states. -/
@[ext] theorem ext {s₁ s₂ : TwoValuedState α} (h : ∀ x : α, s₁ x = s₂ x) : s₁ = s₂ :=
  DFunLike.ext s₁ s₂ h

/-- Every two-valued state assigns `1` to `⊤`. -/
@[simp, grind =] theorem map_top (s : TwoValuedState α) : s ⊤ = 1 := s.map_top'

/-- Every element receives value `0` or `1` under a two-valued state. -/
theorem apply_eq_zero_or_one (s : TwoValuedState α) (x : α) : s x = 0 ∨ s x = 1 :=
  s.apply_eq_zero_or_one' x

/-- Every two-valued state on an orthoposet is monotone. -/
theorem mono (s : TwoValuedState α) : Monotone s := s.monotone'

/-- Additivity of a two-valued state across least upper bounds of orthogonal pairs. -/
theorem map_orthogonal_isLUB (s : TwoValuedState α) {x y z : α} (hxy : Orthogonal x y)
    (hz : IsLUB {x, y} z) : s z = s x + s y :=
  s.map_orthogonal_isLUB' hxy hz

/-- Every value of a two-valued state is bounded above by `1`. -/
theorem apply_le_one (s : TwoValuedState α) (x : α) : s x ≤ 1 := by
  rcases s.apply_eq_zero_or_one x with h | h <;> omega

/-- Partition of unity across an element and its orthocomplement: `s x + s xᶜ = 1`. -/
theorem apply_add_compl (s : TwoValuedState α) (x : α) : s x + s xᶜ = 1 := by
  have htop := s.map_orthogonal_isLUB (orthogonal_self_compl x) (isLUB_compl x)
  rw [s.map_top] at htop
  exact htop.symm

/-- Value of a two-valued state on an orthocomplement: `s xᶜ = 1 - s x`. -/
@[simp, grind =] theorem apply_compl (s : TwoValuedState α) (x : α) : s xᶜ = 1 - s x := by
  have h := s.apply_add_compl x; omega

/-- Every two-valued state assigns `0` to `⊥`. -/
@[simp, grind =] theorem map_bot (s : TwoValuedState α) : s ⊥ = 0 := by
  rw [← Orthoposet.compl_top, s.apply_compl, s.map_top]

/-- A two-valued state assigns `1` to `xᶜ` if and only if it assigns `0` to `x`. -/
theorem apply_compl_eq_one_iff (s : TwoValuedState α) (x : α) : s xᶜ = 1 ↔ s x = 0 := by
  have h := s.apply_add_compl x; omega

/-- A two-valued state assigns `0` to `xᶜ` if and only if it assigns `1` to `x`. -/
theorem apply_compl_eq_zero_iff (s : TwoValuedState α) (x : α) : s xᶜ = 0 ↔ s x = 1 := by
  have h := s.apply_add_compl x; omega

/-- Orthogonal propositions cannot both have state value `1` (`s x + s y ≤ 1`). -/
theorem apply_add_le_one_of_orthogonal (s : TwoValuedState α) {x y : α} (h : Orthogonal x y) :
    s x + s y ≤ 1 := by
  have hle : s x ≤ s yᶜ := s.mono h
  have hadd := s.apply_add_compl y
  omega

/-- Two `{0, 1}`-valued states are equal if and only if they have the same `{x | s x = 1}`
support. -/
theorem ext_eq_one {s₁ s₂ : TwoValuedState α} (h : ∀ x : α, s₁ x = 1 ↔ s₂ x = 1) : s₁ = s₂ := by
  ext x
  have h1 := s₁.apply_eq_zero_or_one x
  have h2 := s₂.apply_eq_zero_or_one x
  have hx := h x
  omega

/-- Pullback of a two-valued state along an orthoposet morphism. -/
def comap (f : OrthoposetHom α β) (s : TwoValuedState β) : TwoValuedState α where
  toFun x := s (f x)
  apply_eq_zero_or_one' x := s.apply_eq_zero_or_one (f x)
  map_top' := by rw [f.map_top, s.map_top]
  monotone' := s.mono.comp f.mono
  map_orthogonal_isLUB' hxy hz :=
    s.map_orthogonal_isLUB (f.map_orthogonal hxy) (f.map_orthogonal_isLUB hxy hz)

/-- Pointwise evaluation of the pulled-back state `TwoValuedState.comap f s`. -/
@[simp, grind =] theorem comap_apply (f : OrthoposetHom α β) (s : TwoValuedState β) (x : α) :
    s.comap f x = s (f x) := by rfl

/-- Pulling back a two-valued state along the identity morphism is the identity. -/
@[simp, grind =] theorem comap_id (s : TwoValuedState α) : s.comap (OrthoposetHom.id α) = s := by
  ext x; rfl

/-- Contravariant functoriality of `TwoValuedState.comap` under morphism composition. -/
theorem comap_comp (f : OrthoposetHom β γ) (g : OrthoposetHom α β) (s : TwoValuedState γ) :
    s.comap (f.comp g) = (s.comap f).comap g := by rfl

end Orthoposet

section Orthomodular

variable {α : Type*} [OrthomodularPoset α]

/-- On an orthomodular poset, `{0, 1}`-valued orthogonal additivity and normalization `toFun ⊤ = 1`
automatically imply monotonicity, hence define a `TwoValuedState`. -/
def ofOrthomodular (toFun : α → ℕ) (apply_eq_zero_or_one' : ∀ x : α, toFun x = 0 ∨ toFun x = 1)
    (map_top' : toFun ⊤ = 1)
    (map_orthogonal_isLUB' :
      ∀ {x y z : α}, Orthogonal x y → IsLUB {x, y} z → toFun z = toFun x + toFun y) :
    TwoValuedState α where
  toFun := toFun
  apply_eq_zero_or_one' := apply_eq_zero_or_one'
  map_top' := map_top'
  monotone' _ _ hxy := by
    obtain ⟨d, hxd, hlub⟩ := OrthomodularPoset.orthomodular_exists hxy
    have hsum := map_orthogonal_isLUB' hxd hlub
    omega
  map_orthogonal_isLUB' := map_orthogonal_isLUB'

/-- Pointwise evaluation of `TwoValuedState.ofOrthomodular`. -/
@[simp, grind =] theorem ofOrthomodular_apply (toFun : α → ℕ)
    (apply_eq_zero_or_one' : ∀ x : α, toFun x = 0 ∨ toFun x = 1) (map_top' : toFun ⊤ = 1)
    (map_orthogonal_isLUB' :
      ∀ {x y z : α}, Orthogonal x y → IsLUB {x, y} z → toFun z = toFun x + toFun y)
    (x : α) :
    ofOrthomodular toFun apply_eq_zero_or_one' map_top' map_orthogonal_isLUB' x = toFun x := by rfl

/-- A two-valued state on an orthomodular poset is additive on `OrthomodularPoset.orthJoin`. -/
theorem map_orthJoin (s : TwoValuedState α) {x y : α} (h : Orthogonal x y) :
    s (OrthomodularPoset.orthJoin h) = s x + s y :=
  s.map_orthogonal_isLUB h (OrthomodularPoset.isLUB_orthJoin h)

/-- Value of a two-valued state on a relative orthogonal difference `orthDiff h` (`h : x ≤ y`). -/
theorem map_orthDiff (s : TwoValuedState α) {x y : α} (h : x ≤ y) :
    s (OrthomodularPoset.orthDiff h) = s y - s x := by
  have hsum := s.map_orthogonal_isLUB (OrthomodularPoset.orthogonal_orthDiff h)
    (OrthomodularPoset.isLUB_orthDiff h)
  omega

end Orthomodular

end TwoValuedState
end Orthoposet

end PaperLib
