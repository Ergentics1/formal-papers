module

public import PaperLib.Combinatorics.Configuration.AffinePlane

/-!
# Laguerre Planes, Derived Affine Planes, and Elation Laguerre Planes

This module formalizes Laguerre planes and their derived combinatorial affine planes
(`Configuration.AffinePlane`), canonical circle-line bijections and finite order, and automorphism
kernels and elation Laguerre planes, illustrated by the concrete finite model of order $2$ and
non-tautology counterexamples.

## Main declarations

* `LaguerrePlane`, `LaguerrePlane.IsLaguerrePlane`, `LaguerrePlane.Collinear`,
  `LaguerrePlane.lineOf`, `LaguerrePlane.circleLineInter`, `LaguerrePlane.circleOfThree`,
  `LaguerrePlane.TangentAt`, `LaguerrePlane.tangentCircle`: Laguerre plane axioms and operations.
* `LaguerrePlane.Iso`, `LaguerrePlane.IsIso`, `LaguerrePlane.Aut`, `LaguerrePlane.Iso.autMulEquiv`,
  `LaguerrePlane.autSubgroup`, `LaguerrePlane.Iso.autSubgroupMulEquiv`: isomorphisms and
  automorphism groups of Laguerre planes.
* `LaguerrePlane.DerivedPoint`, `LaguerrePlane.DerivedLine`, `LaguerrePlane.derivedLineSet`,
  `LaguerrePlane.instMembershipDerived`, `LaguerrePlane.exists_three_noncollinear_derived`,
  `LaguerrePlane.affinePlane_derived`, `LaguerrePlane.IsIso.derivedIso`: derived affine planes at a
  point (`Configuration.AffinePlane`) and induced incidence isomorphisms (`Configuration.Iso`).
* `LaguerrePlane.circleEquivLine`, `LaguerrePlane.HasOrder`, `LaguerrePlane.kernel`,
  `LaguerrePlane.IsElationLaguerrePlane`, `LaguerrePlane.orderTwoLaguerrePlane`: circle-line
  bijections, finite order, kernel subgroups, elation Laguerre planes, and the order-$2$ model.
-/

@[expose] public section

section LaguerrePlaneAxiomsAndIsomorphisms
/-- Laguerre plane incidence structure on points $P$, generator lines $L$, and circles $C$. -/
@[ext] structure LaguerrePlane (P L C : Type*) where
  /-- The set of points incident with a given generator line. -/
  lineSet : L → Set P
  /-- The set of points incident with a given circle (cycle). -/
  circleSet : C → Set P
namespace LaguerrePlane
variable {P L C : Type*} (LP : LaguerrePlane P L C)
/-- Laguerre plane axioms: unique generator line, unique circle-line intersection, unique circle
through three non-collinear points, unique tangent circle, and nondegeneracy. -/
def IsLaguerrePlane : Prop := (∀ p : P, ∃! l : L, p ∈ LP.lineSet l) ∧
  (∀ (c : C) (l : L), ∃! p : P, p ∈ LP.circleSet c ∧ p ∈ LP.lineSet l) ∧
  (∀ ⦃p₁ p₂ p₃ : P⦄, (∀ l : L, ¬ (p₁ ∈ LP.lineSet l ∧ p₂ ∈ LP.lineSet l)) →
    (∀ l : L, ¬ (p₁ ∈ LP.lineSet l ∧ p₃ ∈ LP.lineSet l)) →
    (∀ l : L, ¬ (p₂ ∈ LP.lineSet l ∧ p₃ ∈ LP.lineSet l)) →
    ∃! c : C, p₁ ∈ LP.circleSet c ∧ p₂ ∈ LP.circleSet c ∧ p₃ ∈ LP.circleSet c) ∧
  (∀ ⦃c : C⦄ ⦃p q : P⦄, p ∈ LP.circleSet c → (∀ l : L, ¬ (p ∈ LP.lineSet l ∧ q ∈ LP.lineSet l)) →
    q ∉ LP.circleSet c → ∃! c' : C, p ∈ LP.circleSet c' ∧ q ∈ LP.circleSet c' ∧
      LP.circleSet c' ∩ LP.circleSet c = {p}) ∧
  (∃ c : C, ∃ q : P, q ∉ LP.circleSet c) ∧ ∃ l₁ l₂ l₃ : L, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃

lemma isLaguerrePlane_def : LP.IsLaguerrePlane = ((∀ p : P, ∃! l : L, p ∈ LP.lineSet l) ∧
  (∀ (c : C) (l : L), ∃! p : P, p ∈ LP.circleSet c ∧ p ∈ LP.lineSet l) ∧
  (∀ ⦃p₁ p₂ p₃ : P⦄, (∀ l : L, ¬ (p₁ ∈ LP.lineSet l ∧ p₂ ∈ LP.lineSet l)) →
    (∀ l : L, ¬ (p₁ ∈ LP.lineSet l ∧ p₃ ∈ LP.lineSet l)) →
    (∀ l : L, ¬ (p₂ ∈ LP.lineSet l ∧ p₃ ∈ LP.lineSet l)) →
    ∃! c : C, p₁ ∈ LP.circleSet c ∧ p₂ ∈ LP.circleSet c ∧ p₃ ∈ LP.circleSet c) ∧
  (∀ ⦃c : C⦄ ⦃p q : P⦄, p ∈ LP.circleSet c → (∀ l : L, ¬ (p ∈ LP.lineSet l ∧ q ∈ LP.lineSet l)) →
    q ∉ LP.circleSet c → ∃! c' : C, p ∈ LP.circleSet c' ∧ q ∈ LP.circleSet c' ∧
      LP.circleSet c' ∩ LP.circleSet c = {p}) ∧
  (∃ c : C, ∃ q : P, q ∉ LP.circleSet c) ∧ ∃ l₁ l₂ l₃ : L, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃) := rfl

/-- Characterization of `LaguerrePlane.IsLaguerrePlane` by its six incidence axioms. -/
@[grind =] lemma isLaguerrePlane_iff : LP.IsLaguerrePlane ↔
  (∀ p : P, ∃! l : L, p ∈ LP.lineSet l) ∧
  (∀ (c : C) (l : L), ∃! p : P, p ∈ LP.circleSet c ∧ p ∈ LP.lineSet l) ∧
  (∀ ⦃p₁ p₂ p₃ : P⦄, (∀ l : L, ¬ (p₁ ∈ LP.lineSet l ∧ p₂ ∈ LP.lineSet l)) →
    (∀ l : L, ¬ (p₁ ∈ LP.lineSet l ∧ p₃ ∈ LP.lineSet l)) →
    (∀ l : L, ¬ (p₂ ∈ LP.lineSet l ∧ p₃ ∈ LP.lineSet l)) →
    ∃! c : C, p₁ ∈ LP.circleSet c ∧ p₂ ∈ LP.circleSet c ∧ p₃ ∈ LP.circleSet c) ∧
  (∀ ⦃c : C⦄ ⦃p q : P⦄, p ∈ LP.circleSet c → (∀ l : L, ¬ (p ∈ LP.lineSet l ∧ q ∈ LP.lineSet l)) →
    q ∉ LP.circleSet c → ∃! c' : C, p ∈ LP.circleSet c' ∧ q ∈ LP.circleSet c' ∧
      LP.circleSet c' ∩ LP.circleSet c = {p}) ∧
  (∃ c : C, ∃ q : P, q ∉ LP.circleSet c) ∧ ∃ l₁ l₂ l₃ : L, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ := Iff.rfl
variable {LP}
/-- Every point in a Laguerre plane lies on a unique generator line. -/
lemma existsUnique_line (hLP : LP.IsLaguerrePlane) (p : P) : ∃! l : L, p ∈ LP.lineSet l := hLP.1 p

/-- Every circle and every generator line in a Laguerre plane meet in a unique point. -/
lemma existsUnique_inter (hLP : LP.IsLaguerrePlane) (c : C) (l : L) :
    ∃! p, p ∈ LP.circleSet c ∧ p ∈ LP.lineSet l := hLP.2.1 c l

/-- Three pairwise non-collinear points in a Laguerre plane determine a unique circle. -/
lemma existsUnique_circle (hLP : LP.IsLaguerrePlane) {p₁ p₂ p₃ : P}
    (h₁₂ : ∀ l, ¬ (p₁ ∈ LP.lineSet l ∧ p₂ ∈ LP.lineSet l))
    (h₁₃ : ∀ l, ¬ (p₁ ∈ LP.lineSet l ∧ p₃ ∈ LP.lineSet l))
    (h₂₃ : ∀ l, ¬ (p₂ ∈ LP.lineSet l ∧ p₃ ∈ LP.lineSet l)) :
    ∃! c : C, p₁ ∈ LP.circleSet c ∧ p₂ ∈ LP.circleSet c ∧ p₃ ∈ LP.circleSet c :=
  hLP.2.2.1 h₁₂ h₁₃ h₂₃

/-- Given $p \in c$ and a non-collinear point $q \notin c$, there is a unique circle through $p$
and $q$ meeting $c$ only at $p$. -/
lemma existsUnique_tangentCircle (hLP : LP.IsLaguerrePlane) {c : C} {p q : P}
    (hpc : p ∈ LP.circleSet c) (hpq : ∀ l : L, ¬ (p ∈ LP.lineSet l ∧ q ∈ LP.lineSet l))
    (hqc : q ∉ LP.circleSet c) : ∃! c' : C, p ∈ LP.circleSet c' ∧ q ∈ LP.circleSet c' ∧
      LP.circleSet c' ∩ LP.circleSet c = {p} := hLP.2.2.2.1 hpc hpq hqc

/-- Every Laguerre plane has a circle and a point not lying on that circle. -/
lemma exists_notMem_circleSet (hLP : LP.IsLaguerrePlane) : ∃ c q, q ∉ LP.circleSet c :=
  hLP.2.2.2.2.1

/-- Every Laguerre plane has at least three pairwise distinct generator lines. -/
theorem IsLaguerrePlane.exists_three_lines (hLP : LP.IsLaguerrePlane) :
    ∃ l₁ l₂ l₃ : L, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ := hLP.2.2.2.2.2

/-- Every Laguerre plane has at least one circle. -/
lemma nonempty_circle (hLP : LP.IsLaguerrePlane) : Nonempty C :=
  ⟨(exists_notMem_circleSet hLP).choose⟩
variable (LP)
/-- The unique generator line passing through a point $p$ in a Laguerre plane. -/
noncomputable def lineOf (hLP : LP.IsLaguerrePlane) (p : P) : L := (existsUnique_line hLP p).choose

lemma lineOf_def (hLP : LP.IsLaguerrePlane) (p : P) :
    LP.lineOf hLP p = (LP.existsUnique_line hLP p).choose := rfl

@[simp] lemma mem_lineSet_lineOf (hLP : LP.IsLaguerrePlane) (p : P) :
    p ∈ LP.lineSet (LP.lineOf hLP p) := (LP.existsUnique_line hLP p).choose_spec.1

/-- If a point lies on a generator line $l$, then `LaguerrePlane.lineOf` equals $l$. -/
lemma lineOf_eq_of_mem (hLP : LP.IsLaguerrePlane) {p : P} {l : L} (h : p ∈ LP.lineSet l) :
    LP.lineOf hLP p = l := ((LP.existsUnique_line hLP p).choose_spec.2 l h).symm

/-- A point lies on a generator line $l$ iff its unique generator line is $l$. -/
lemma mem_lineSet_iff_lineOf_eq (hLP : LP.IsLaguerrePlane) {p : P} {l : L} :
    p ∈ LP.lineSet l ↔ LP.lineOf hLP p = l :=
  ⟨LP.lineOf_eq_of_mem hLP, fun h ↦ h ▸ LP.mem_lineSet_lineOf hLP p⟩

/-- Two points in a Laguerre plane are collinear if they lie on a common generator line. -/
def Collinear (p q : P) : Prop := ∃ l : L, p ∈ LP.lineSet l ∧ q ∈ LP.lineSet l

lemma collinear_def (p q : P) : LP.Collinear p q = ∃ l : L, p ∈ LP.lineSet l ∧ q ∈ LP.lineSet l :=
  rfl

/-- `LaguerrePlane.Collinear` holds iff some generator line contains both points. -/
@[grind =] lemma collinear_iff {p q : P} :
    LP.Collinear p q ↔ ∃ l : L, p ∈ LP.lineSet l ∧ q ∈ LP.lineSet l := Iff.rfl

/-- In a Laguerre plane, `LaguerrePlane.Collinear` holds iff `LaguerrePlane.lineOf` agrees. -/
lemma collinear_iff_lineOf_eq (hLP : LP.IsLaguerrePlane) {p q : P} :
    LP.Collinear p q ↔ LP.lineOf hLP p = LP.lineOf hLP q := by
  simp only [Collinear, LP.mem_lineSet_iff_lineOf_eq hLP]
  exact ⟨fun ⟨_, hp, hq⟩ ↦ hp.trans hq.symm, fun h ↦ ⟨LP.lineOf hLP p, rfl, h.symm⟩⟩

/-- Two points in a Laguerre plane are non-collinear iff their generator lines differ. -/
lemma not_collinear_iff (hLP : LP.IsLaguerrePlane) {p q : P} :
    ¬ LP.Collinear p q ↔ LP.lineOf hLP p ≠ LP.lineOf hLP q :=
  not_congr (LP.collinear_iff_lineOf_eq hLP)

/-- Two points are non-collinear iff no generator line contains both of them. -/
lemma not_collinear_iff_forall {p q : P} :
    ¬ LP.Collinear p q ↔ ∀ l : L, ¬ (p ∈ LP.lineSet l ∧ q ∈ LP.lineSet l) := by simp [Collinear]

/-- In a Laguerre plane, every point is collinear with itself. -/
lemma collinear_self (hLP : LP.IsLaguerrePlane) (p : P) : LP.Collinear p p :=
  (LP.collinear_iff_lineOf_eq hLP).mpr rfl

/-- Collinearity of two points is symmetric. -/
lemma collinear_comm {p q : P} : LP.Collinear p q ↔ LP.Collinear q p := by
  simp [collinear_iff, and_comm]

/-- Symmetry of `LaguerrePlane.Collinear`. -/
lemma Collinear.symm {p q : P} (h : LP.Collinear p q) : LP.Collinear q p := LP.collinear_comm.mp h

/-- Transitivity of `LaguerrePlane.Collinear` in a Laguerre plane. -/
lemma Collinear.trans (hLP : LP.IsLaguerrePlane) {p q r : P} (hpq : LP.Collinear p q)
    (hqr : LP.Collinear q r) : LP.Collinear p r := (LP.collinear_iff_lineOf_eq hLP).mpr
  (((LP.collinear_iff_lineOf_eq hLP).mp hpq).trans ((LP.collinear_iff_lineOf_eq hLP).mp hqr))

/-- The unique intersection point of a circle $c$ and a generator line $l$ in a Laguerre plane. -/
noncomputable def circleLineInter (hLP : LP.IsLaguerrePlane) (c : C) (l : L) : P :=
  (LP.existsUnique_inter hLP c l).choose

lemma circleLineInter_def (hLP : LP.IsLaguerrePlane) (c : C) (l : L) :
    LP.circleLineInter hLP c l = (LP.existsUnique_inter hLP c l).choose := rfl

@[simp] lemma circleLineInter_mem_circleSet (hLP : LP.IsLaguerrePlane) (c : C) (l : L) :
    LP.circleLineInter hLP c l ∈ LP.circleSet c := (LP.existsUnique_inter hLP c l).choose_spec.1.1

/-- The intersection point `LaguerrePlane.circleLineInter` lies on the generator line $l$. -/
lemma circleLineInter_mem_lineSet (hLP : LP.IsLaguerrePlane) (c : C) (l : L) :
    LP.circleLineInter hLP c l ∈ LP.lineSet l := (LP.existsUnique_inter hLP c l).choose_spec.1.2

@[simp] lemma lineOf_circleLineInter (hLP : LP.IsLaguerrePlane) (c : C) (l : L) :
    LP.lineOf hLP (LP.circleLineInter hLP c l) = l :=
  LP.lineOf_eq_of_mem hLP (LP.circleLineInter_mem_lineSet hLP c l)

/-- A point lying on both a circle $c$ and a generator line $l$ equals their intersection point. -/
lemma eq_circleLineInter_of_mem (hLP : LP.IsLaguerrePlane) {c : C} {l : L} {p : P}
    (hc : p ∈ LP.circleSet c) (hl : p ∈ LP.lineSet l) : p = LP.circleLineInter hLP c l :=
  (LP.existsUnique_inter hLP c l).choose_spec.2 p ⟨hc, hl⟩

@[simp] lemma circleLineInter_lineOf_eq_of_mem (hLP : LP.IsLaguerrePlane) {c : C} {p : P}
    (hc : p ∈ LP.circleSet c) : LP.circleLineInter hLP c (LP.lineOf hLP p) = p :=
  (LP.eq_circleLineInter_of_mem hLP hc (LP.mem_lineSet_lineOf hLP p)).symm

/-- Two collinear points on the same circle in a Laguerre plane coincide. -/
lemma eq_of_mem_circleSet_of_collinear (hLP : LP.IsLaguerrePlane) {c : C} {p q : P}
    (hp : p ∈ LP.circleSet c) (hq : q ∈ LP.circleSet c) (hcol : LP.Collinear p q) : p = q := by
  rw [← LP.circleLineInter_lineOf_eq_of_mem hLP hp, ← LP.circleLineInter_lineOf_eq_of_mem hLP hq,
    (LP.collinear_iff_lineOf_eq hLP).mp hcol]

/-- Two distinct points on the same circle in a Laguerre plane are non-collinear. -/
lemma not_collinear_of_mem_circleSet (hLP : LP.IsLaguerrePlane) {c : C} {p q : P}
    (hp : p ∈ LP.circleSet c) (hq : q ∈ LP.circleSet c) (hne : p ≠ q) : ¬ LP.Collinear p q :=
  fun hcol ↦ hne (LP.eq_of_mem_circleSet_of_collinear hLP hp hq hcol)

/-- Points lying on distinct generator lines in a Laguerre plane are non-collinear. -/
lemma not_collinear_of_mem_lineSet_of_ne (hLP : LP.IsLaguerrePlane) {l₁ l₂ : L} (hne : l₁ ≠ l₂)
    {p₁ p₂ : P} (hp₁ : p₁ ∈ LP.lineSet l₁) (hp₂ : p₂ ∈ LP.lineSet l₂) : ¬ LP.Collinear p₁ p₂ := by
  rwa [LP.not_collinear_iff hLP, LP.lineOf_eq_of_mem hLP hp₁, LP.lineOf_eq_of_mem hLP hp₂]

/-- Three pairwise non-collinear points in a Laguerre plane lie on a unique circle. -/
lemma existsUnique_circle_of_not_collinear (hLP : LP.IsLaguerrePlane) {p₁ p₂ p₃ : P}
    (h₁₂ : ¬ LP.Collinear p₁ p₂) (h₁₃ : ¬ LP.Collinear p₁ p₃) (h₂₃ : ¬ LP.Collinear p₂ p₃) :
    ∃! c : C, p₁ ∈ LP.circleSet c ∧ p₂ ∈ LP.circleSet c ∧ p₃ ∈ LP.circleSet c :=
  LP.existsUnique_circle hLP (LP.not_collinear_iff_forall.mp h₁₂)
    (LP.not_collinear_iff_forall.mp h₁₃) (LP.not_collinear_iff_forall.mp h₂₃)

section CircleOfThree
variable (hLP : LP.IsLaguerrePlane) {p₁ p₂ p₃ : P}
  (h₁₂ : ¬ LP.Collinear p₁ p₂) (h₁₃ : ¬ LP.Collinear p₁ p₃) (h₂₃ : ¬ LP.Collinear p₂ p₃)

/-- The unique circle passing through three pairwise non-collinear points in a Laguerre plane. -/
noncomputable def circleOfThree : C :=
  (LP.existsUnique_circle_of_not_collinear hLP h₁₂ h₁₃ h₂₃).choose

lemma circleOfThree_def : LP.circleOfThree hLP h₁₂ h₁₃ h₂₃ =
    (LP.existsUnique_circle_of_not_collinear hLP h₁₂ h₁₃ h₂₃).choose := rfl

@[simp] lemma first_mem_circleOfThree : p₁ ∈ LP.circleSet (LP.circleOfThree hLP h₁₂ h₁₃ h₂₃) :=
  (LP.existsUnique_circle_of_not_collinear hLP h₁₂ h₁₃ h₂₃).choose_spec.1.1

@[simp] lemma second_mem_circleOfThree : p₂ ∈ LP.circleSet (LP.circleOfThree hLP h₁₂ h₁₃ h₂₃) :=
  (LP.existsUnique_circle_of_not_collinear hLP h₁₂ h₁₃ h₂₃).choose_spec.1.2.1

@[simp] lemma third_mem_circleOfThree : p₃ ∈ LP.circleSet (LP.circleOfThree hLP h₁₂ h₁₃ h₂₃) :=
  (LP.existsUnique_circle_of_not_collinear hLP h₁₂ h₁₃ h₂₃).choose_spec.1.2.2
end CircleOfThree
/-- A circle containing three pairwise non-collinear points equals `LaguerrePlane.circleOfThree`. -/
lemma eq_circleOfThree_of_mem (hLP : LP.IsLaguerrePlane) {c : C} {p₁ p₂ p₃ : P}
    (h₁₂ : ¬ LP.Collinear p₁ p₂) (h₁₃ : ¬ LP.Collinear p₁ p₃) (h₂₃ : ¬ LP.Collinear p₂ p₃)
    (hp₁ : p₁ ∈ LP.circleSet c) (hp₂ : p₂ ∈ LP.circleSet c) (hp₃ : p₃ ∈ LP.circleSet c) :
    c = LP.circleOfThree hLP h₁₂ h₁₃ h₂₃ :=
  (LP.existsUnique_circle_of_not_collinear hLP h₁₂ h₁₃ h₂₃).choose_spec.2 c ⟨hp₁, hp₂, hp₃⟩

/-- Circles $c_1$ and $c_2$ are tangent at $p$ if both contain $p$ and meet only at $p$. -/
def TangentAt (c₁ c₂ : C) (p : P) : Prop :=
  p ∈ LP.circleSet c₁ ∧ p ∈ LP.circleSet c₂ ∧ LP.circleSet c₁ ∩ LP.circleSet c₂ = {p}

lemma tangentAt_def (c₁ c₂ : C) (p : P) : LP.TangentAt c₁ c₂ p =
    (p ∈ LP.circleSet c₁ ∧ p ∈ LP.circleSet c₂ ∧ LP.circleSet c₁ ∩ LP.circleSet c₂ = {p}) := rfl

/-- Characterization of `LaguerrePlane.TangentAt` by point incidence and singleton intersection. -/
@[grind =] lemma tangentAt_iff {c₁ c₂ : C} {p : P} : LP.TangentAt c₁ c₂ p ↔
    p ∈ LP.circleSet c₁ ∧ p ∈ LP.circleSet c₂ ∧ LP.circleSet c₁ ∩ LP.circleSet c₂ = {p} := Iff.rfl

/-- Given $p \in c$ and $q \notin c$ non-collinear with $p$, there is a unique circle through $p$
and $q$ tangent to $c$ at $p$. -/
lemma existsUnique_tangentCircle_of_not_collinear (hLP : LP.IsLaguerrePlane) {c : C} {p q : P}
    (hpc : p ∈ LP.circleSet c) (hpq : ¬ LP.Collinear p q) (hqc : q ∉ LP.circleSet c) :
    ∃! c' : C, p ∈ LP.circleSet c' ∧ q ∈ LP.circleSet c' ∧ LP.circleSet c' ∩ LP.circleSet c = {p} :=
  LP.existsUnique_tangentCircle hLP hpc (LP.not_collinear_iff_forall.mp hpq) hqc

section TangentCircle
variable (hLP : LP.IsLaguerrePlane) {c : C} {p q : P}
  (hpc : p ∈ LP.circleSet c) (hpq : ¬ LP.Collinear p q) (hqc : q ∉ LP.circleSet c)

/-- The unique circle through $p \in c$ and non-collinear $q \notin c$ meeting $c$ at $\{p\}$. -/
noncomputable def tangentCircle : C :=
  (LP.existsUnique_tangentCircle_of_not_collinear hLP hpc hpq hqc).choose

lemma tangentCircle_def : LP.tangentCircle hLP hpc hpq hqc =
    (LP.existsUnique_tangentCircle_of_not_collinear hLP hpc hpq hqc).choose := rfl

@[simp] lemma point_mem_tangentCircle : p ∈ LP.circleSet (LP.tangentCircle hLP hpc hpq hqc) :=
  (LP.existsUnique_tangentCircle_of_not_collinear hLP hpc hpq hqc).choose_spec.1.1

@[simp] lemma other_mem_tangentCircle : q ∈ LP.circleSet (LP.tangentCircle hLP hpc hpq hqc) :=
  (LP.existsUnique_tangentCircle_of_not_collinear hLP hpc hpq hqc).choose_spec.1.2.1

@[simp] lemma circleSet_tangentCircle_inter :
    LP.circleSet (LP.tangentCircle hLP hpc hpq hqc) ∩ LP.circleSet c = {p} :=
  (LP.existsUnique_tangentCircle_of_not_collinear hLP hpc hpq hqc).choose_spec.1.2.2

/-- The circle `LaguerrePlane.tangentCircle` is tangent to $c$ at $p$. -/
lemma tangentAt_tangentCircle : LP.TangentAt (LP.tangentCircle hLP hpc hpq hqc) c p := by
  simp [tangentAt_iff, hpc]
end TangentCircle
/-- Any circle through $p$ and $q$ meeting $c$ only at $p$ equals `LaguerrePlane.tangentCircle`. -/
lemma eq_tangentCircle_of_mem (hLP : LP.IsLaguerrePlane) {c c' : C} {p q : P}
    (hpc : p ∈ LP.circleSet c) (hpq : ¬ LP.Collinear p q) (hqc : q ∉ LP.circleSet c)
    (hpc' : p ∈ LP.circleSet c') (hqc' : q ∈ LP.circleSet c')
    (hi : LP.circleSet c' ∩ LP.circleSet c = {p}) : c' = LP.tangentCircle hLP hpc hpq hqc :=
  (existsUnique_tangentCircle_of_not_collinear LP hLP hpc hpq hqc).choose_spec.2 c' ⟨hpc', hqc', hi⟩
variable {LP}
/-- Every circle in a Laguerre plane contains at least three pairwise distinct points. -/
theorem IsLaguerrePlane.exists_three_mem_circleSet (hLP : LP.IsLaguerrePlane) (c : C) :
    ∃ p₁ p₂ p₃ : P, p₁ ∈ LP.circleSet c ∧ p₂ ∈ LP.circleSet c ∧ p₃ ∈ LP.circleSet c ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  obtain ⟨l₁, l₂, l₃, h₁₂, h₁₃, h₂₃⟩ := hLP.exists_three_lines
  have hne {a b : L} (hab : a ≠ b) (h : LP.circleLineInter hLP c a = LP.circleLineInter hLP c b) :=
    hab ((LP.lineOf_circleLineInter hLP c a).symm.trans
      ((congrArg (LP.lineOf hLP) h).trans (LP.lineOf_circleLineInter hLP c b)))
  exact ⟨LP.circleLineInter hLP c l₁, LP.circleLineInter hLP c l₂, LP.circleLineInter hLP c l₃,
    LP.circleLineInter_mem_circleSet hLP c l₁, LP.circleLineInter_mem_circleSet hLP c l₂,
    LP.circleLineInter_mem_circleSet hLP c l₃, hne h₁₂, hne h₁₃, hne h₂₃⟩

/-- Every generator line in a Laguerre plane contains at least two distinct points. -/
theorem IsLaguerrePlane.exists_two_mem_lineSet (hLP : LP.IsLaguerrePlane) (l : L) :
    ∃ p₁ p₂ : P, p₁ ∈ LP.lineSet l ∧ p₂ ∈ LP.lineSet l ∧ p₁ ≠ p₂ := by
  obtain ⟨c₀, r₀, hr₀⟩ := LP.exists_notMem_circleSet hLP
  let x₁ := LP.circleLineInter hLP c₀ l
  have hx₁c : x₁ ∈ LP.circleSet c₀ := LP.circleLineInter_mem_circleSet hLP c₀ l
  have hx₁l : x₁ ∈ LP.lineSet l := LP.circleLineInter_mem_lineSet hLP c₀ l
  by_cases hcol : LP.Collinear x₁ r₀
  · exact ⟨x₁, r₀, hx₁l, (LP.mem_lineSet_iff_lineOf_eq hLP).mpr
      (((LP.collinear_iff_lineOf_eq hLP).mp hcol).symm.trans (LP.lineOf_circleLineInter hLP c₀ l)),
      fun h ↦ hr₀ (h ▸ hx₁c)⟩
  · obtain ⟨a, b, c, hab, hac, hbc⟩ := hLP.exists_three_lines
    obtain ⟨l₂, hl₂l, hl₂r⟩ : ∃ l₂ : L, l₂ ≠ l ∧ l₂ ≠ LP.lineOf hLP r₀ := by
      by_cases ha : a ≠ l ∧ a ≠ LP.lineOf hLP r₀; · exact ⟨a, ha⟩
      by_cases hb : b ≠ l ∧ b ≠ LP.lineOf hLP r₀; · exact ⟨b, hb⟩
      rw [not_and_or, not_ne_iff, not_ne_iff] at ha hb
      refine ⟨c, fun hc ↦ ?_, fun hc ↦ ?_⟩ <;> rcases ha with rfl | rfl <;>
        rcases hb with rfl | rfl <;> first | exact hab rfl | exact hac hc.symm | exact hbc hc.symm
    let z := LP.circleLineInter hLP c₀ l₂
    have hzc : z ∈ LP.circleSet c₀ := LP.circleLineInter_mem_circleSet hLP c₀ l₂
    have hzr : ¬ LP.Collinear z r₀ :=
      (LP.not_collinear_iff hLP).mpr (by rwa [LP.lineOf_circleLineInter hLP c₀ l₂])
    let c₁ := LP.tangentCircle hLP hzc hzr hr₀
    refine ⟨x₁, LP.circleLineInter hLP c₁ l, hx₁l, LP.circleLineInter_mem_lineSet hLP c₁ l,
      fun h ↦ hl₂l ?_⟩
    have hmem : x₁ ∈ LP.circleSet c₁ ∩ LP.circleSet c₀ :=
      ⟨h ▸ LP.circleLineInter_mem_circleSet hLP c₁ l, hx₁c⟩
    rw [LP.circleSet_tangentCircle_inter hLP hzc hzr hr₀, Set.mem_singleton_iff] at hmem
    exact (LP.lineOf_circleLineInter hLP c₀ l₂).symm.trans
      ((congrArg (LP.lineOf hLP) hmem.symm).trans (LP.lineOf_circleLineInter hLP c₀ l))
variable {P₁ L₁ C₁ P₂ L₂ C₂ P₃ L₃ C₃ : Type*}
/-- Carrier equivalence between Laguerre plane structures on points, lines, and circles. -/
@[ext] structure Iso (LP₁ : LaguerrePlane P₁ L₁ C₁) (LP₂ : LaguerrePlane P₂ L₂ C₂) where
  /-- The bijection on points. -/
  pointEquiv : P₁ ≃ P₂
  /-- The bijection on generator lines. -/
  lineEquiv : L₁ ≃ L₂
  /-- The bijection on circles. -/
  circleEquiv : C₁ ≃ C₂
variable (LP₁ : LaguerrePlane P₁ L₁ C₁) (LP₂ : LaguerrePlane P₂ L₂ C₂)
/-- Incidence preservation and reflection on lines and circles for `LaguerrePlane.Iso`. -/
def IsIso (f : LP₁.Iso LP₂) : Prop :=
  (∀ (p : P₁) (l : L₁), f.pointEquiv p ∈ LP₂.lineSet (f.lineEquiv l) ↔ p ∈ LP₁.lineSet l) ∧
    ∀ (p : P₁) (c : C₁), f.pointEquiv p ∈ LP₂.circleSet (f.circleEquiv c) ↔ p ∈ LP₁.circleSet c

lemma isIso_def (f : LP₁.Iso LP₂) : LP₁.IsIso LP₂ f =
    ((∀ (p : P₁) (l : L₁), f.pointEquiv p ∈ LP₂.lineSet (f.lineEquiv l) ↔ p ∈ LP₁.lineSet l) ∧
      ∀ p c, f.pointEquiv p ∈ LP₂.circleSet (f.circleEquiv c) ↔ p ∈ LP₁.circleSet c) := rfl

/-- Characterization of `LaguerrePlane.IsIso` by line- and circle-incidence preservation. -/
@[grind =] lemma isIso_iff {f : LP₁.Iso LP₂} : LP₁.IsIso LP₂ f ↔
    (∀ (p : P₁) (l : L₁), f.pointEquiv p ∈ LP₂.lineSet (f.lineEquiv l) ↔ p ∈ LP₁.lineSet l) ∧
      ∀ p c, f.pointEquiv p ∈ LP₂.circleSet (f.circleEquiv c) ↔ p ∈ LP₁.circleSet c := Iff.rfl
variable {LP₁ LP₂} {LP₃ : LaguerrePlane P₃ L₃ C₃}
/-- A Laguerre plane isomorphism preserves and reflects line incidence. -/
lemma IsIso.mem_lineSet_iff {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) (p : P₁) (l : L₁) :
    f.pointEquiv p ∈ LP₂.lineSet (f.lineEquiv l) ↔ p ∈ LP₁.lineSet l := hf.1 p l

/-- A Laguerre plane isomorphism preserves and reflects circle incidence. -/
lemma IsIso.mem_circleSet_iff {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) (p : P₁) (c : C₁) :
    f.pointEquiv p ∈ LP₂.circleSet (f.circleEquiv c) ↔ p ∈ LP₁.circleSet c := hf.2 p c

variable (LP₁) in
/-- The identity carrier equivalence of a Laguerre plane incidence structure. -/
def Iso.refl : LP₁.Iso LP₁ := ⟨Equiv.refl P₁, Equiv.refl L₁, Equiv.refl C₁⟩

variable (LP₁) in
lemma Iso.refl_def : Iso.refl LP₁ = ⟨Equiv.refl P₁, Equiv.refl L₁, Equiv.refl C₁⟩ := rfl

@[simp, grind =] lemma Iso.refl_pointEquiv : (Iso.refl LP₁).pointEquiv = Equiv.refl P₁ := rfl

@[simp, grind =] lemma Iso.refl_lineEquiv : (Iso.refl LP₁).lineEquiv = Equiv.refl L₁ := rfl

@[simp, grind =] lemma Iso.refl_circleEquiv : (Iso.refl LP₁).circleEquiv = Equiv.refl C₁ := rfl

variable (LP₁) in
/-- The identity carrier equivalence is a Laguerre plane isomorphism. -/
lemma IsIso.refl : LP₁.IsIso LP₁ (Iso.refl LP₁) := ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

/-- The inverse of a Laguerre plane isomorphism. -/
def Iso.symm (f : LP₁.Iso LP₂) : LP₂.Iso LP₁ :=
  ⟨f.pointEquiv.symm, f.lineEquiv.symm, f.circleEquiv.symm⟩

lemma Iso.symm_def (f : LP₁.Iso LP₂) :
    f.symm = ⟨f.pointEquiv.symm, f.lineEquiv.symm, f.circleEquiv.symm⟩ := rfl

@[simp, grind =] lemma Iso.symm_pointEquiv (f : LP₁.Iso LP₂) :
    f.symm.pointEquiv = f.pointEquiv.symm := rfl

@[simp, grind =] lemma Iso.symm_lineEquiv (f : LP₁.Iso LP₂) :
    f.symm.lineEquiv = f.lineEquiv.symm := rfl

@[simp, grind =] lemma Iso.symm_circleEquiv (f : LP₁.Iso LP₂) :
    f.symm.circleEquiv = f.circleEquiv.symm := rfl

/-- The inverse of a Laguerre plane isomorphism is a Laguerre plane isomorphism. -/
lemma IsIso.symm {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) : LP₂.IsIso LP₁ f.symm :=
  ⟨fun _ _ ↦ by simp [Iso.symm, ← hf.mem_lineSet_iff],
   fun _ _ ↦ by simp [Iso.symm, ← hf.mem_circleSet_iff]⟩

/-- Composition of Laguerre plane isomorphisms. -/
def Iso.trans (f : LP₁.Iso LP₂) (g : LP₂.Iso LP₃) : LP₁.Iso LP₃ :=
  ⟨f.pointEquiv.trans g.pointEquiv, f.lineEquiv.trans g.lineEquiv,
    f.circleEquiv.trans g.circleEquiv⟩

lemma Iso.trans_def (f : LP₁.Iso LP₂) (g : LP₂.Iso LP₃) : f.trans g =
    ⟨f.pointEquiv.trans g.pointEquiv, f.lineEquiv.trans g.lineEquiv,
      f.circleEquiv.trans g.circleEquiv⟩ := rfl

@[simp, grind =] lemma Iso.trans_pointEquiv (f : LP₁.Iso LP₂) (g : LP₂.Iso LP₃) :
    (f.trans g).pointEquiv = f.pointEquiv.trans g.pointEquiv := rfl

@[simp, grind =] lemma Iso.trans_lineEquiv (f : LP₁.Iso LP₂) (g : LP₂.Iso LP₃) :
    (f.trans g).lineEquiv = f.lineEquiv.trans g.lineEquiv := rfl

@[simp, grind =] lemma Iso.trans_circleEquiv (f : LP₁.Iso LP₂) (g : LP₂.Iso LP₃) :
    (f.trans g).circleEquiv = f.circleEquiv.trans g.circleEquiv := rfl

/-- The composition of two Laguerre plane isomorphisms is a Laguerre plane isomorphism. -/
lemma IsIso.trans {f : LP₁.Iso LP₂} {g : LP₂.Iso LP₃}
    (hf : LP₁.IsIso LP₂ f) (hg : LP₂.IsIso LP₃ g) : LP₁.IsIso LP₃ (f.trans g) :=
  ⟨fun p l ↦ (hg.mem_lineSet_iff _ _).trans (hf.mem_lineSet_iff p l),
   fun p c ↦ (hg.mem_circleSet_iff _ _).trans (hf.mem_circleSet_iff p c)⟩

/-- A Laguerre plane isomorphism commutes with `LaguerrePlane.lineOf`. -/
lemma IsIso.lineOf_pointEquiv (hLP₁ : LP₁.IsLaguerrePlane) (hLP₂ : LP₂.IsLaguerrePlane)
    {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) (p : P₁) :
    LP₂.lineOf hLP₂ (f.pointEquiv p) = f.lineEquiv (LP₁.lineOf hLP₁ p) := by
  rw [← LP₂.mem_lineSet_iff_lineOf_eq hLP₂, hf.mem_lineSet_iff]; exact LP₁.mem_lineSet_lineOf hLP₁ p

/-- A Laguerre plane isomorphism preserves and reflects collinearity of points. -/
lemma IsIso.collinear_pointEquiv_iff {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) {p q : P₁} :
    LP₂.Collinear (f.pointEquiv p) (f.pointEquiv q) ↔ LP₁.Collinear p q := by
  simp only [collinear_iff]
  exact ⟨fun ⟨l₂, hp, hq⟩ ↦ ⟨f.lineEquiv.symm l₂, (hf.mem_lineSet_iff p _).mp (by simpa using hp),
      (hf.mem_lineSet_iff q _).mp (by simpa using hq)⟩,
    fun ⟨l₁, hp, hq⟩ ↦ ⟨f.lineEquiv l₁, (hf.mem_lineSet_iff p l₁).mpr hp,
      (hf.mem_lineSet_iff q l₁).mpr hq⟩⟩

/-- Laguerre plane isomorphisms transport `LaguerrePlane.IsLaguerrePlane`. -/
theorem IsIso.isLaguerrePlane_of_isIso {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f)
    (hLP₁ : LP₁.IsLaguerrePlane) : LP₂.IsLaguerrePlane := by
  have hl (p : P₂) (l : L₂) := (hf.symm.mem_lineSet_iff p l).symm
  have hc (p : P₂) (c : C₂) := (hf.symm.mem_circleSet_iff p c).symm
  have hnc {p q : P₂} (h : ∀ l, ¬ (p ∈ LP₂.lineSet l ∧ q ∈ LP₂.lineSet l)) (l₁ : L₁) :
      ¬ (f.pointEquiv.symm p ∈ LP₁.lineSet l₁ ∧ f.pointEquiv.symm q ∈ LP₁.lineSet l₁) :=
    fun ⟨h₁, h₂⟩ ↦ h (f.lineEquiv l₁)
      ⟨(hl _ _).mpr (by simpa using h₁), (hl _ _).mpr (by simpa using h₂)⟩
  have hinter (c₁ c₂ : C₂) (p : P₂) : LP₂.circleSet c₁ ∩ LP₂.circleSet c₂ = {p} ↔
      LP₁.circleSet (f.circleEquiv.symm c₁) ∩ LP₁.circleSet (f.circleEquiv.symm c₂) =
        {f.pointEquiv.symm p} := by
    simp only [Set.ext_iff, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h x ↦ ⟨fun ⟨hx₁, hx₂⟩ ↦ f.pointEquiv.eq_symm_apply.mpr ((h (f.pointEquiv x)).mp
        ⟨(hc _ _).mpr (by simpa using hx₁), (hc _ _).mpr (by simpa using hx₂)⟩),
      by rintro rfl; exact ⟨(hc _ _).mp ((h p).mpr rfl).1, (hc _ _).mp ((h p).mpr rfl).2⟩⟩,
      fun h y ↦ ⟨fun ⟨hy₁, hy₂⟩ ↦ (f.pointEquiv.symm_apply_eq.mp ((h (f.pointEquiv.symm y)).mp
        ⟨(hc y c₁).mp hy₁, (hc y c₂).mp hy₂⟩)).trans (f.pointEquiv.apply_symm_apply p),
      by rintro rfl; exact ⟨(hc _ _).mpr ((h _).mpr rfl).1, (hc _ _).mpr ((h _).mpr rfl).2⟩⟩⟩
  obtain ⟨c₁, q₁, hq₁⟩ := LP₁.exists_notMem_circleSet hLP₁
  obtain ⟨l₁, l₂, l₃, h₁₂, h₁₃, h₂₃⟩ := hLP₁.exists_three_lines
  exact ⟨fun p ↦ (f.lineEquiv.existsUnique_congr' fun l ↦ (hl p l).symm).mp
      (LP₁.existsUnique_line hLP₁ _),
    fun c l ↦ (f.pointEquiv.existsUnique_congr' fun p ↦
      and_congr (hc p c).symm (hl p l).symm).mp (LP₁.existsUnique_inter hLP₁ _ _),
    fun {p₁ p₂ p₃} d₁₂ d₁₃ d₂₃ ↦ (f.circleEquiv.existsUnique_congr' fun c ↦
      and_congr (hc p₁ c).symm (and_congr (hc p₂ c).symm (hc p₃ c).symm)).mp
      (LP₁.existsUnique_circle hLP₁ (hnc d₁₂) (hnc d₁₃) (hnc d₂₃)),
    fun {c p q} hpc hpq hqc ↦ (f.circleEquiv.existsUnique_congr' fun c' ↦
      and_congr (hc p c').symm (and_congr (hc q c').symm (hinter c' c p).symm)).mp
      (LP₁.existsUnique_tangentCircle hLP₁ ((hc p c).mp hpc) (hnc hpq) (mt (hc q c).mpr hqc)),
    ⟨f.circleEquiv c₁, f.pointEquiv q₁, mt (hf.mem_circleSet_iff q₁ c₁).mp hq₁⟩,
    ⟨f.lineEquiv l₁, f.lineEquiv l₂, f.lineEquiv l₃, f.lineEquiv.injective.ne h₁₂,
      f.lineEquiv.injective.ne h₁₃, f.lineEquiv.injective.ne h₂₃⟩⟩

/-- Being a Laguerre plane is invariant under Laguerre plane isomorphisms. -/
theorem IsIso.isLaguerrePlane_iff {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) :
    LP₁.IsLaguerrePlane ↔ LP₂.IsLaguerrePlane :=
  ⟨hf.isLaguerrePlane_of_isIso, hf.symm.isLaguerrePlane_of_isIso⟩

variable (LP₁) in
/-- A carrier automorphism of a Laguerre plane incidence structure is a self-equivalence. -/
@[ext] structure Aut extends LP₁.Iso LP₁

namespace Aut
/-- Group structure on `LaguerrePlane.Aut`, where $g \cdot h$ acts as $g$ after $h$. -/
instance instGroup : Group LP₁.Aut where
  one := ⟨Iso.refl LP₁⟩; mul g h := ⟨h.toIso.trans g.toIso⟩; inv g := ⟨g.toIso.symm⟩
  mul_assoc _ _ _ := rfl; one_mul _ := rfl; mul_one _ := rfl
  inv_mul_cancel g := Aut.ext (Equiv.ext g.pointEquiv.symm_apply_apply)
    (Equiv.ext g.lineEquiv.symm_apply_apply) (Equiv.ext g.circleEquiv.symm_apply_apply)

@[simp, grind =] lemma mul_pointEquiv_apply (g h : LP₁.Aut) (p : P₁) :
    (g * h).pointEquiv p = g.pointEquiv (h.pointEquiv p) := rfl

@[simp, grind =] lemma mul_lineEquiv_apply (g h : LP₁.Aut) (l : L₁) :
    (g * h).lineEquiv l = g.lineEquiv (h.lineEquiv l) := rfl

@[simp, grind =] lemma mul_circleEquiv_apply (g h : LP₁.Aut) (c : C₁) :
    (g * h).circleEquiv c = g.circleEquiv (h.circleEquiv c) := rfl
end Aut

/-- Conjugation by `LaguerrePlane.Iso` induces a group isomorphism on `LaguerrePlane.Aut`. -/
def Iso.autMulEquiv (f : LP₁.Iso LP₂) : LP₁.Aut ≃* LP₂.Aut :=
  ⟨⟨fun g ↦ ⟨(f.symm.trans g.toIso).trans f⟩, fun h ↦ ⟨(f.trans h.toIso).trans f.symm⟩,
    fun g ↦ by ext x <;> simp, fun h ↦ by ext x <;> simp⟩, fun g₁ g₂ ↦ by ext x <;> simp⟩

lemma Iso.autMulEquiv_def (f : LP₁.Iso LP₂) :
    (f.autMulEquiv : LP₁.Aut → LP₂.Aut) = fun g ↦ ⟨(f.symm.trans g.toIso).trans f⟩ := rfl

@[simp, grind =] lemma Iso.autMulEquiv_pointEquiv_apply (f : LP₁.Iso LP₂) (g : LP₁.Aut) (p : P₂) :
    (f.autMulEquiv g).pointEquiv p = f.pointEquiv (g.pointEquiv (f.pointEquiv.symm p)) := rfl

@[simp, grind =] lemma Iso.autMulEquiv_lineEquiv_apply (f : LP₁.Iso LP₂) (g : LP₁.Aut) (l : L₂) :
    (f.autMulEquiv g).lineEquiv l = f.lineEquiv (g.lineEquiv (f.lineEquiv.symm l)) := rfl

@[simp, grind =] lemma Iso.autMulEquiv_circleEquiv_apply (f : LP₁.Iso LP₂) (g : LP₁.Aut) (c : C₂) :
    (f.autMulEquiv g).circleEquiv c = f.circleEquiv (g.circleEquiv (f.circleEquiv.symm c)) := rfl

@[simp, grind =] lemma Iso.autMulEquiv_symm_apply (f : LP₁.Iso LP₂) (h : LP₂.Aut) :
    f.autMulEquiv.symm h = f.symm.autMulEquiv h := rfl

variable (LP₁) in
/-- Subgroup of incidence-preserving automorphisms inside `LaguerrePlane.Aut`. -/
def autSubgroup : Subgroup LP₁.Aut :=
  ⟨⟨⟨{ g : LP₁.Aut | LP₁.IsIso LP₁ g.toIso }, fun {_ _} hg hh ↦ hh.trans hg⟩, IsIso.refl LP₁⟩,
    fun {_} hg ↦ hg.symm⟩

variable (LP₁) in
lemma autSubgroup_def : (LP₁.autSubgroup : Set LP₁.Aut) = { g | LP₁.IsIso LP₁ g.toIso } := rfl

/-- Membership in `LaguerrePlane.autSubgroup` holds iff `LaguerrePlane.IsIso` holds. -/
@[simp, grind =] lemma mem_autSubgroup_iff {g : LP₁.Aut} :
    g ∈ LP₁.autSubgroup ↔ LP₁.IsIso LP₁ g.toIso := Iff.rfl

/-- Conjugation by an isomorphism induces a group isomorphism on `LaguerrePlane.autSubgroup`. -/
def Iso.autSubgroupMulEquiv {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) :
    LP₁.autSubgroup ≃* LP₂.autSubgroup :=
  ⟨⟨fun g ↦ ⟨f.autMulEquiv g.1, (hf.symm.trans g.2).trans hf⟩,
    fun h ↦ ⟨f.symm.autMulEquiv h.1, (hf.trans h.2).trans hf.symm⟩,
    fun g ↦ Subtype.ext (f.autMulEquiv.symm_apply_apply g.1),
    fun h ↦ Subtype.ext (f.autMulEquiv.apply_symm_apply h.1)⟩,
   fun g₁ g₂ ↦ Subtype.ext (f.autMulEquiv.map_mul g₁.1 g₂.1)⟩

lemma Iso.autSubgroupMulEquiv_def {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) :
    (f.autSubgroupMulEquiv hf : LP₁.autSubgroup → LP₂.autSubgroup) =
      fun g ↦ ⟨f.autMulEquiv g.1, (hf.symm.trans g.2).trans hf⟩ := rfl

/-- Coercion of `Iso.autSubgroupMulEquiv` agrees with `Iso.autMulEquiv`. -/
@[simp, grind =] lemma Iso.autSubgroupMulEquiv_coe_apply {f : LP₁.Iso LP₂}
    (hf : LP₁.IsIso LP₂ f) (g : LP₁.autSubgroup) :
    (f.autSubgroupMulEquiv hf g : LP₂.Aut) = f.autMulEquiv g.1 := rfl

/-- Inverse coercion of `Iso.autSubgroupMulEquiv` agrees with `Iso.symm`. -/
@[simp, grind =] lemma Iso.autSubgroupMulEquiv_symm_coe_apply {f : LP₁.Iso LP₂}
    (hf : LP₁.IsIso LP₂ f) (h : LP₂.autSubgroup) :
    ((f.autSubgroupMulEquiv hf).symm h : LP₁.Aut) = f.symm.autMulEquiv h.1 := rfl
end LaguerrePlane
end LaguerrePlaneAxiomsAndIsomorphisms

section DerivedAffinePlanesAndOrder
namespace LaguerrePlane
variable {P L C : Type*} (LP : LaguerrePlane P L C)
/-- Points of the derived affine plane at $p$: points not collinear with $p$. -/
def DerivedPoint (p : P) : Type _ := { q : P // ¬ LP.Collinear p q }

/-- Lines of the derived affine plane at $p$: lines not through $p$ or circles through $p$. -/
def DerivedLine (p : P) : Type _ := { l : L // p ∉ LP.lineSet l } ⊕ { c : C // p ∈ LP.circleSet c }

/-- Inherited incidence in the derived affine plane at $p$. -/
def derivedLineSet (p : P) : LP.DerivedLine p → Set (LP.DerivedPoint p)
  | Sum.inl l => { q | q.1 ∈ LP.lineSet l.1 }
  | Sum.inr c => { q | q.1 ∈ LP.circleSet c.1 }

lemma derivedLineSet_def (p : P) (m : LP.DerivedLine p) : LP.derivedLineSet p m = match m with
    | Sum.inl l => { q | q.1 ∈ LP.lineSet l.1 }
    | Sum.inr c => { q | q.1 ∈ LP.circleSet c.1 } := rfl

@[simp, grind =] lemma mem_derivedLineSet_inl {p : P} {l : { l : L // p ∉ LP.lineSet l }}
    {q : LP.DerivedPoint p} : q ∈ LP.derivedLineSet p (Sum.inl l) ↔ q.1 ∈ LP.lineSet l.1 := Iff.rfl

@[simp, grind =] lemma mem_derivedLineSet_inr {p : P} {c : { c : C // p ∈ LP.circleSet c }}
    {q : LP.DerivedPoint p} :
    q ∈ LP.derivedLineSet p (Sum.inr c) ↔ q.1 ∈ LP.circleSet c.1 := Iff.rfl

/-- Canonical incidence membership on the derived affine plane of a Laguerre plane at $p$. -/
instance instMembershipDerived (p : P) :
    Membership (LP.DerivedPoint p) (LP.DerivedLine p) where
  mem m q := q ∈ LP.derivedLineSet p m

@[simp, grind =] lemma mem_derivedLine_iff {p : P} {q : LP.DerivedPoint p}
    {m : LP.DerivedLine p} : q ∈ m ↔ q ∈ LP.derivedLineSet p m := Iff.rfl

/-- Two distinct collinear derived points at $p$ lie on a unique derived line. -/
lemma existsUnique_derivedLine_of_collinear (hLP : LP.IsLaguerrePlane) {p : P}
    {q₁ q₂ : LP.DerivedPoint p} (hne : q₁ ≠ q₂) (hcol : LP.Collinear q₁.1 q₂.1) :
    ∃! m : LP.DerivedLine p, q₁ ∈ LP.derivedLineSet p m ∧ q₂ ∈ LP.derivedLineSet p m :=
  ⟨Sum.inl ⟨LP.lineOf hLP q₁.1, (LP.mem_lineSet_iff_lineOf_eq hLP).not.mpr
    ((LP.not_collinear_iff hLP).mp q₁.2)⟩, ⟨LP.mem_lineSet_lineOf hLP q₁.1,
    (LP.mem_lineSet_iff_lineOf_eq hLP).mpr ((LP.collinear_iff_lineOf_eq hLP).mp hcol).symm⟩,
    fun | Sum.inl ⟨_, _⟩, ⟨hq₁, _⟩ =>
          congrArg Sum.inl (Subtype.ext (LP.lineOf_eq_of_mem hLP hq₁).symm)
        | Sum.inr ⟨_, _⟩, ⟨hq₁, hq₂⟩ =>
          (hne (Subtype.ext (LP.eq_of_mem_circleSet_of_collinear hLP hq₁ hq₂ hcol))).elim⟩

/-- Two non-collinear derived points at $p$ lie on a unique derived line. -/
lemma existsUnique_derivedLine_of_not_collinear (hLP : LP.IsLaguerrePlane) {p : P}
    {q₁ q₂ : LP.DerivedPoint p} (hnc : ¬ LP.Collinear q₁.1 q₂.1) :
    ∃! m : LP.DerivedLine p, q₁ ∈ LP.derivedLineSet p m ∧ q₂ ∈ LP.derivedLineSet p m :=
  ⟨Sum.inr ⟨LP.circleOfThree hLP q₁.2 q₂.2 hnc, LP.first_mem_circleOfThree hLP q₁.2 q₂.2 hnc⟩,
    ⟨LP.second_mem_circleOfThree hLP q₁.2 q₂.2 hnc, LP.third_mem_circleOfThree hLP q₁.2 q₂.2 hnc⟩,
    fun | Sum.inl ⟨l, _⟩, ⟨hq₁, hq₂⟩ => (hnc ⟨l, hq₁, hq₂⟩).elim
        | Sum.inr ⟨_, hc⟩, ⟨hq₁, hq₂⟩ =>
          congrArg Sum.inr (Subtype.ext (LP.eq_circleOfThree_of_mem hLP q₁.2 q₂.2 hnc hc hq₁ hq₂))⟩

/-- Any two distinct points of `LaguerrePlane.DerivedPoint` lie on a unique derived line. -/
theorem existsUnique_derivedLine (hLP : LP.IsLaguerrePlane) {p : P} {q₁ q₂ : LP.DerivedPoint p}
    (hne : q₁ ≠ q₂) :
    ∃! m : LP.DerivedLine p, q₁ ∈ LP.derivedLineSet p m ∧ q₂ ∈ LP.derivedLineSet p m := by
  classical exact if h : LP.Collinear q₁.1 q₂.1 then
    LP.existsUnique_derivedLine_of_collinear hLP hne h
  else LP.existsUnique_derivedLine_of_not_collinear hLP h

/-- Every circle-type derived line meets every generator-type derived line at $p$. -/
lemma derivedLineSet_inr_inter_inl_nonempty (hLP : LP.IsLaguerrePlane) {p : P}
    (c : { c : C // p ∈ LP.circleSet c }) (l : { l : L // p ∉ LP.lineSet l }) :
    (LP.derivedLineSet p (Sum.inr c) ∩ LP.derivedLineSet p (Sum.inl l)).Nonempty :=
  ⟨⟨LP.circleLineInter hLP c.1 l.1, fun hcol ↦ l.2 ((LP.mem_lineSet_iff_lineOf_eq hLP).mpr
      (((LP.collinear_iff_lineOf_eq hLP).mp hcol).trans (LP.lineOf_circleLineInter hLP c.1 l.1)))⟩,
    LP.circleLineInter_mem_circleSet hLP c.1 l.1, LP.circleLineInter_mem_lineSet hLP c.1 l.1⟩

/-- Two circle-type derived lines at $p$ are disjoint iff the underlying circles meet only at
$p$. -/
lemma derivedLineSet_inr_inter_inr_eq_empty_iff (hLP : LP.IsLaguerrePlane) {p : P}
    (c₁ c₂ : { c : C // p ∈ LP.circleSet c }) :
    LP.derivedLineSet p (Sum.inr c₁) ∩ LP.derivedLineSet p (Sum.inr c₂) = ∅ ↔
      LP.circleSet c₁.1 ∩ LP.circleSet c₂.1 = {p} :=
  ⟨fun h ↦ Set.ext fun r ↦ ⟨fun ⟨hr₁, hr₂⟩ ↦ by_contra fun hrp ↦
      Set.eq_empty_iff_forall_notMem.mp h
        ⟨r, LP.not_collinear_of_mem_circleSet hLP c₁.2 hr₁ (Ne.symm hrp)⟩ ⟨hr₁, hr₂⟩,
    by rintro rfl; exact ⟨c₁.2, c₂.2⟩⟩, fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun ⟨r, hnc⟩ ↦
      fun ⟨hr₁, hr₂⟩ ↦ hnc (Set.mem_singleton_iff.mp ((Set.ext_iff.mp h r).mp ⟨hr₁, hr₂⟩) ▸
        LP.collinear_self hLP p)⟩

/-- Playfair's parallel postulate in the derived plane at $p$ for generator-type derived lines. -/
lemma existsUnique_parallel_derivedLine_inl (hLP : LP.IsLaguerrePlane) {p : P}
    (l : { l : L // p ∉ LP.lineSet l }) (q : LP.DerivedPoint p)
    (hq : q ∉ LP.derivedLineSet p (Sum.inl l)) : ∃! m', q ∈ LP.derivedLineSet p m' ∧
      LP.derivedLineSet p m' ∩ LP.derivedLineSet p (Sum.inl l) = ∅ := by
  refine ⟨Sum.inl ⟨LP.lineOf hLP q.1, (LP.mem_lineSet_iff_lineOf_eq hLP).not.mpr
      ((LP.not_collinear_iff hLP).mp q.2)⟩, ⟨LP.mem_lineSet_lineOf hLP q.1, ?_⟩, ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]; rintro r ⟨hr₁, hr₂⟩
    rw [mem_derivedLineSet_inl, LP.mem_lineSet_iff_lineOf_eq hLP] at hr₁ hr₂ hq
    exact hq (hr₁.symm.trans hr₂)
  · rintro (⟨l', _⟩ | ⟨c', hc'⟩) ⟨hq', hdisj⟩
    · exact congrArg Sum.inl (Subtype.ext (LP.lineOf_eq_of_mem hLP hq').symm)
    · exact ((LP.derivedLineSet_inr_inter_inl_nonempty hLP ⟨c', hc'⟩ l).ne_empty hdisj).elim

/-- Playfair's parallel postulate in the derived plane at $p$ for circle-type derived lines. -/
lemma existsUnique_parallel_derivedLine_inr (hLP : LP.IsLaguerrePlane) {p : P}
    (c : { c : C // p ∈ LP.circleSet c }) (q : LP.DerivedPoint p)
    (hq : q ∉ LP.derivedLineSet p (Sum.inr c)) : ∃! m', q ∈ LP.derivedLineSet p m' ∧
      LP.derivedLineSet p m' ∩ LP.derivedLineSet p (Sum.inr c) = ∅ := by
  have htan := LP.tangentAt_tangentCircle hLP c.2 q.2 hq
  refine ⟨Sum.inr ⟨LP.tangentCircle hLP c.2 q.2 hq, htan.1⟩, ⟨LP.other_mem_tangentCircle hLP c.2
    q.2 hq, (LP.derivedLineSet_inr_inter_inr_eq_empty_iff hLP _ c).mpr htan.2.2⟩,
    fun | Sum.inl ⟨l', hl'⟩, ⟨_, hdisj⟩ =>
          ((LP.derivedLineSet_inr_inter_inl_nonempty hLP c ⟨l', hl'⟩).ne_empty
            (Set.inter_comm _ _ ▸ hdisj)).elim
        | Sum.inr ⟨c'', hc''⟩, ⟨hq', hdisj⟩ => congrArg Sum.inr (Subtype.ext
          (LP.eq_tangentCircle_of_mem hLP c.2 q.2 hq hc'' hq'
            ((LP.derivedLineSet_inr_inter_inr_eq_empty_iff hLP _ _).mp hdisj)))⟩

/-- Playfair's parallel postulate in the derived affine plane at a point. -/
theorem existsUnique_parallel_derivedLine (hLP : LP.IsLaguerrePlane) {p : P}
    (m : LP.DerivedLine p) (q : LP.DerivedPoint p) (hq : q ∉ LP.derivedLineSet p m) :
    ∃! m' : LP.DerivedLine p, q ∈ LP.derivedLineSet p m' ∧
      LP.derivedLineSet p m' ∩ LP.derivedLineSet p m = ∅ := by
  rcases m with l | c; · exact LP.existsUnique_parallel_derivedLine_inl hLP l q hq
  exact LP.existsUnique_parallel_derivedLine_inr hLP c q hq

/-- The derived incidence structure at any point has three pairwise distinct non-collinear
points. -/
theorem exists_three_noncollinear_derived (hLP : LP.IsLaguerrePlane) (p : P) :
    ∃ q₁ q₂ q₃ : LP.DerivedPoint p, q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ ∧
      ¬ ∃ m : LP.DerivedLine p, q₁ ∈ m ∧ q₂ ∈ m ∧ q₃ ∈ m := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := hLP.exists_three_lines
  classical
  obtain ⟨l₁, l₂, hl₁₂, hl₁p, hl₂p⟩ :
      ∃ l₁ l₂ : L, l₁ ≠ l₂ ∧ l₁ ≠ LP.lineOf hLP p ∧ l₂ ≠ LP.lineOf hLP p :=
    if ha : LP.lineOf hLP p = a then ⟨b, c, hbc, ha ▸ hab.symm, ha ▸ hac.symm⟩
    else if hb : LP.lineOf hLP p = b then ⟨a, c, hac, Ne.symm ha, hb ▸ hbc.symm⟩
    else ⟨a, b, hab, Ne.symm ha, Ne.symm hb⟩
  obtain ⟨u₁, u₂, hu₁, hu₂, hu₁₂⟩ := hLP.exists_two_mem_lineSet l₁
  obtain ⟨u₃, _, hu₃, _, _⟩ := hLP.exists_two_mem_lineSet l₂
  have hp := LP.mem_lineSet_lineOf hLP p
  have hne_l {x y : P} (hx : x ∈ LP.lineSet l₁) (hy : y ∈ LP.lineSet l₂) (h : x = y) : False :=
    hl₁₂ ((LP.lineOf_eq_of_mem hLP hx).symm.trans (h ▸ LP.lineOf_eq_of_mem hLP hy))
  refine ⟨⟨u₁, LP.not_collinear_of_mem_lineSet_of_ne hLP hl₁p.symm hp hu₁⟩,
    ⟨u₂, LP.not_collinear_of_mem_lineSet_of_ne hLP hl₁p.symm hp hu₂⟩,
    ⟨u₃, LP.not_collinear_of_mem_lineSet_of_ne hLP hl₂p.symm hp hu₃⟩,
    fun h ↦ hu₁₂ (Subtype.ext_iff.mp h), fun h ↦ hne_l hu₁ hu₃ (Subtype.ext_iff.mp h),
    fun h ↦ hne_l hu₂ hu₃ (Subtype.ext_iff.mp h), ?_⟩
  rintro ⟨⟨l, _⟩ | ⟨c₀, _⟩, hm₁, hm₂, hm₃⟩
  · exact hl₁₂ ((LP.lineOf_eq_of_mem hLP hu₁).symm.trans ((LP.lineOf_eq_of_mem hLP hm₁).trans
      ((LP.lineOf_eq_of_mem hLP hm₃).symm.trans (LP.lineOf_eq_of_mem hLP hu₃))))
  · exact hu₁₂ (LP.eq_of_mem_circleSet_of_collinear hLP hm₁ hm₂ ⟨l₁, hu₁, hu₂⟩)

/-- The derived incidence structure of a Laguerre plane at any point $p$ is a combinatorial
affine plane (`Configuration.AffinePlane`). -/
theorem affinePlane_derived (hLP : LP.IsLaguerrePlane) (p : P) :
    Configuration.AffinePlane (LP.DerivedPoint p) (LP.DerivedLine p) :=
  Configuration.AffinePlane.of_playfair
    (fun hne ↦ LP.existsUnique_derivedLine hLP hne)
    (fun m q hq ↦ by
      simpa only [mem_derivedLine_iff, ← Set.mem_inter_iff, ← Set.eq_empty_iff_forall_notMem]
        using LP.existsUnique_parallel_derivedLine hLP m q hq)
    (LP.exists_three_noncollinear_derived hLP p)

/-- Canonical bijection between the points of a circle $c$ and the generator line set $L$. -/
noncomputable def circleEquivLine (hLP : LP.IsLaguerrePlane) (c : C) : LP.circleSet c ≃ L :=
  ⟨fun p ↦ LP.lineOf hLP p.1,
    fun l ↦ ⟨LP.circleLineInter hLP c l, LP.circleLineInter_mem_circleSet hLP c l⟩,
    fun p ↦ Subtype.ext (LP.circleLineInter_lineOf_eq_of_mem hLP p.2),
    LP.lineOf_circleLineInter hLP c⟩

lemma circleEquivLine_def (hLP : LP.IsLaguerrePlane) (c : C) :
    (LP.circleEquivLine hLP c : LP.circleSet c → L) = fun p ↦ LP.lineOf hLP p.1 := rfl

/-- Applying `LaguerrePlane.circleEquivLine` returns `LaguerrePlane.lineOf` on the point. -/
@[simp, grind =] lemma circleEquivLine_apply (hLP : LP.IsLaguerrePlane) (c : C)
    (p : LP.circleSet c) : LP.circleEquivLine hLP c p = LP.lineOf hLP p.1 := rfl

/-- Inverse of `LaguerrePlane.circleEquivLine` equals `LaguerrePlane.circleLineInter`. -/
@[simp, grind =] lemma circleEquivLine_symm_apply (hLP : LP.IsLaguerrePlane) (c : C) (l : L) :
    ((LP.circleEquivLine hLP c).symm l : P) = LP.circleLineInter hLP c l := rfl

/-- A Laguerre plane has finite order $s$ if $2 \le s$ and every circle has $s + 1$ points. -/
def HasOrder (s : ℕ) : Prop := (∀ c : C, Nat.card (LP.circleSet c) = s + 1) ∧ 2 ≤ s

lemma hasOrder_def (s : ℕ) :
    LP.HasOrder s = ((∀ c : C, Nat.card (LP.circleSet c) = s + 1) ∧ 2 ≤ s) := rfl

/-- Characterization of `LaguerrePlane.HasOrder` by uniform circle cardinality and $2 \le s$. -/
@[grind =] lemma hasOrder_iff {s : ℕ} :
    LP.HasOrder s ↔ (∀ c : C, Nat.card (LP.circleSet c) = s + 1) ∧ 2 ≤ s := Iff.rfl
variable {LP}

section DerivedIso
variable {P₂ L₂ C₂ : Type*} {LP₂ : LaguerrePlane P₂ L₂ C₂} {f : LP.Iso LP₂}
/-- Incidence isomorphism between derived affine planes induced by a Laguerre plane isomorphism. -/
def IsIso.derivedIso (hf : LP.IsIso LP₂ f) (p : P) :
    Configuration.Iso (LP.DerivedPoint p) (LP.DerivedLine p)
      (LP₂.DerivedPoint (f.pointEquiv p)) (LP₂.DerivedLine (f.pointEquiv p)) where
  pointEquiv := f.pointEquiv.subtypeEquiv fun _ ↦ not_congr hf.collinear_pointEquiv_iff.symm
  lineEquiv := Equiv.sumCongr
    (f.lineEquiv.subtypeEquiv fun l ↦ not_congr (hf.mem_lineSet_iff p l).symm)
    (f.circleEquiv.subtypeEquiv fun c ↦ (hf.mem_circleSet_iff p c).symm)
  mem_iff' {q m} := m.casesOn (fun l ↦ hf.mem_lineSet_iff q.1 l.1)
    (fun c ↦ hf.mem_circleSet_iff q.1 c.1)

lemma IsIso.derivedIso_def (hf : LP.IsIso LP₂ f) (p : P) : hf.derivedIso p =
    ⟨f.pointEquiv.subtypeEquiv fun _ ↦ not_congr hf.collinear_pointEquiv_iff.symm,
      Equiv.sumCongr (f.lineEquiv.subtypeEquiv fun l ↦ not_congr (hf.mem_lineSet_iff p l).symm)
        (f.circleEquiv.subtypeEquiv fun c ↦ (hf.mem_circleSet_iff p c).symm),
      (hf.derivedIso p).mem_iff'⟩ := rfl

@[simp, grind =] lemma IsIso.derivedIso_pointEquiv_apply (hf : LP.IsIso LP₂ f) (p : P)
    (q : LP.DerivedPoint p) : ((hf.derivedIso p).pointEquiv q).1 = f.pointEquiv q.1 := rfl

@[simp, grind =] lemma IsIso.derivedIso_lineEquiv_inl_apply (hf : LP.IsIso LP₂ f) (p : P)
    (l : { l : L // p ∉ LP.lineSet l }) : (hf.derivedIso p).lineEquiv (Sum.inl l) =
      Sum.inl ⟨f.lineEquiv l.1, (not_congr (hf.mem_lineSet_iff p l.1).symm).mp l.2⟩ := rfl

@[simp, grind =] lemma IsIso.derivedIso_lineEquiv_inr_apply (hf : LP.IsIso LP₂ f) (p : P)
    (c : { c : C // p ∈ LP.circleSet c }) : (hf.derivedIso p).lineEquiv (Sum.inr c) =
      Sum.inr ⟨f.circleEquiv c.1, (hf.mem_circleSet_iff p c.1).mpr c.2⟩ := rfl
end DerivedIso

/-- In a Laguerre plane of order $s$, the set of generator lines has cardinality $s + 1$. -/
theorem HasOrder.card_line {s : ℕ} (hs : LP.HasOrder s) (hLP : LP.IsLaguerrePlane) :
    Nat.card L = s + 1 :=
  let ⟨c⟩ := LP.nonempty_circle hLP; (Nat.card_congr (LP.circleEquivLine hLP c)).symm.trans (hs.1 c)

/-- A Laguerre plane of finite order has finitely many generator lines. -/
lemma HasOrder.finite_line {s : ℕ} (hs : LP.HasOrder s) (hLP : LP.IsLaguerrePlane) : Finite L :=
  Nat.finite_of_card_ne_zero (by rw [hs.card_line hLP]; omega)

/-- In a Laguerre plane of finite order $s$, the generator line set has cardinality at least $3$. -/
theorem HasOrder.three_le_card_line {s : ℕ} (hs : LP.HasOrder s) (hLP : LP.IsLaguerrePlane) :
    3 ≤ Nat.card L := by have := hs.2; rw [hs.card_line hLP]; omega
end LaguerrePlane
end DerivedAffinePlanesAndOrder

section KernelAndElationLaguerrePlanes
namespace LaguerrePlane
variable {P L C : Type*} (LP : LaguerrePlane P L C)
/-- Kernel subgroup of carrier automorphisms that are isomorphisms fixing every generator line. -/
def kernel : Subgroup LP.Aut :=
  ⟨⟨⟨{ g : LP.Aut | LP.IsIso LP g.toIso ∧ ∀ l : L, g.lineEquiv l = l },
    fun {_ _} hg hh ↦ ⟨hh.1.trans hg.1, fun l ↦ by rw [Aut.mul_lineEquiv_apply, hh.2 l, hg.2 l]⟩⟩,
      IsIso.refl LP, fun _ ↦ rfl⟩,
    fun {g} hg ↦ ⟨hg.1.symm, fun l ↦ g.lineEquiv.symm_apply_eq.mpr (hg.2 l).symm⟩⟩

lemma kernel_def :
    (LP.kernel : Set LP.Aut) = { g | LP.IsIso LP g.toIso ∧ ∀ l : L, g.lineEquiv l = l } := rfl

/-- Membership in `LaguerrePlane.kernel`. -/
@[grind =] lemma mem_kernel_iff {g : LP.Aut} :
    g ∈ LP.kernel ↔ LP.IsIso LP g.toIso ∧ ∀ l : L, g.lineEquiv l = l := Iff.rfl

/-- Every element of `LaguerrePlane.kernel` lies in `LaguerrePlane.autSubgroup`. -/
theorem kernel_le_autSubgroup : LP.kernel ≤ LP.autSubgroup := fun _ hg ↦ hg.1

/-- A Laguerre plane is an elation Laguerre plane if its kernel contains a subgroup acting
regularly (sharply transitively) on circles. -/
def IsElationLaguerrePlane : Prop :=
  ∃ E : Subgroup LP.Aut, E ≤ LP.kernel ∧
    ∀ c₁ c₂ : C, ∃! g : LP.Aut, g ∈ E ∧ g.circleEquiv c₁ = c₂

lemma isElationLaguerrePlane_def :
    LP.IsElationLaguerrePlane = (∃ E : Subgroup LP.Aut, E ≤ LP.kernel ∧
      ∀ c₁ c₂ : C, ∃! g : LP.Aut, g ∈ E ∧ g.circleEquiv c₁ = c₂) := rfl

/-- Characterization of `LaguerrePlane.IsElationLaguerrePlane` by existence of a kernel subgroup
acting regularly on circles. -/
@[grind =] lemma isElationLaguerrePlane_iff :
    LP.IsElationLaguerrePlane ↔ ∃ E : Subgroup LP.Aut, E ≤ LP.kernel ∧
      ∀ c₁ c₂ : C, ∃! g : LP.Aut, g ∈ E ∧ g.circleEquiv c₁ = c₂ := Iff.rfl
variable {LP}
/-- Membership in `LaguerrePlane.kernel` via `LaguerrePlane.lineOf` preservation. -/
lemma mem_kernel_iff_lineOf_eq (hLP : LP.IsLaguerrePlane) {g : LP.Aut} : g ∈ LP.kernel ↔
    LP.IsIso LP g.toIso ∧ ∀ p : P, LP.lineOf hLP (g.pointEquiv p) = LP.lineOf hLP p := by
  refine LP.mem_kernel_iff.trans (and_congr_right fun hg ↦
    ⟨fun hl p ↦ by rw [hg.lineOf_pointEquiv hLP hLP, hl], fun hp l ↦ ?_⟩)
  obtain ⟨c⟩ := LP.nonempty_circle hLP; have h := hp (LP.circleLineInter hLP c l)
  rwa [hg.lineOf_pointEquiv hLP hLP, LP.lineOf_circleLineInter hLP] at h

/-- Membership in `LaguerrePlane.kernel` via point-image collinearity. -/
theorem mem_kernel_iff_collinear (hLP : LP.IsLaguerrePlane) {g : LP.Aut} :
    g ∈ LP.kernel ↔ LP.IsIso LP g.toIso ∧ ∀ p : P, LP.Collinear p (g.pointEquiv p) :=
  (LP.mem_kernel_iff_lineOf_eq hLP).trans <| and_congr_right fun _ ↦ forall_congr' fun _ ↦ by
    rw [LP.collinear_iff_lineOf_eq hLP, eq_comm]

section KernelIso
variable {P₂ L₂ C₂ : Type*} {LP₂ : LaguerrePlane P₂ L₂ C₂} {f : LP.Iso LP₂}
/-- Conjugation by a Laguerre plane isomorphism maps `LaguerrePlane.kernel` into the target
kernel. -/
lemma Iso.autMulEquiv_mem_kernel (hf : LP.IsIso LP₂ f) {g : LP.Aut} (hg : g ∈ LP.kernel) :
    f.autMulEquiv g ∈ LP₂.kernel := ⟨(hf.symm.trans hg.1).trans hf, fun l ↦ by simp [hg.2]⟩

/-- Conjugation by a Laguerre plane isomorphism induces an isomorphism on `LaguerrePlane.kernel`. -/
def Iso.kernelMulEquiv (hf : LP.IsIso LP₂ f) : LP.kernel ≃* LP₂.kernel :=
  ⟨⟨fun g ↦ ⟨f.autMulEquiv g.1, f.autMulEquiv_mem_kernel hf g.2⟩,
    fun h ↦ ⟨f.symm.autMulEquiv h.1, f.symm.autMulEquiv_mem_kernel hf.symm h.2⟩,
    fun g ↦ Subtype.ext (f.autMulEquiv.symm_apply_apply g.1),
    fun h ↦ Subtype.ext (f.autMulEquiv.apply_symm_apply h.1)⟩,
   fun g₁ g₂ ↦ Subtype.ext (f.autMulEquiv.map_mul g₁.1 g₂.1)⟩

lemma Iso.kernelMulEquiv_def (hf : LP.IsIso LP₂ f) :
    (f.kernelMulEquiv hf : LP.kernel → LP₂.kernel) =
      fun g ↦ ⟨f.autMulEquiv g.1, f.autMulEquiv_mem_kernel hf g.2⟩ := rfl

/-- Coercion of `LaguerrePlane.Iso.kernelMulEquiv` agrees with `LaguerrePlane.Iso.autMulEquiv`. -/
@[simp, grind =] lemma Iso.kernelMulEquiv_coe_apply (hf : LP.IsIso LP₂ f) (g : LP.kernel) :
    (f.kernelMulEquiv hf g : LP₂.Aut) = f.autMulEquiv g.1 := rfl

/-- Inverse coercion of `LaguerrePlane.Iso.kernelMulEquiv` agrees with `LaguerrePlane.Iso.symm`. -/
@[simp, grind =] lemma Iso.kernelMulEquiv_symm_coe_apply (hf : LP.IsIso LP₂ f) (h : LP₂.kernel) :
    ((f.kernelMulEquiv hf).symm h : LP.Aut) = f.symm.autMulEquiv h.1 := rfl

/-- Being an elation Laguerre plane is invariant under Laguerre plane isomorphisms. -/
theorem Iso.isElationLaguerrePlane_iff (hf : LP.IsIso LP₂ f) :
    LP.IsElationLaguerrePlane ↔ LP₂.IsElationLaguerrePlane := by
  refine ⟨?_, ?_⟩
  · rintro ⟨E, hE, hreg⟩
    refine ⟨E.map f.autMulEquiv.toMonoidHom, ?_, fun c₁ c₂ ↦ ?_⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact f.autMulEquiv_mem_kernel hf (hE hg)
    · obtain ⟨g, ⟨hgE, hgc⟩, huniq⟩ := hreg (f.circleEquiv.symm c₁) (f.circleEquiv.symm c₂)
      refine ⟨f.autMulEquiv g, ⟨⟨g, hgE, rfl⟩, by simp [hgc]⟩, ?_⟩
      rintro _ ⟨⟨g', hg'E, rfl⟩, hg'c⟩
      exact congrArg f.autMulEquiv
        (huniq g' ⟨hg'E, by simpa using congrArg f.circleEquiv.symm hg'c⟩)
  · rintro ⟨E, hE, hreg⟩
    refine ⟨E.map f.symm.autMulEquiv.toMonoidHom, ?_, fun c₁ c₂ ↦ ?_⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact f.symm.autMulEquiv_mem_kernel hf.symm (hE hg)
    · obtain ⟨g, ⟨hgE, hgc⟩, huniq⟩ := hreg (f.circleEquiv c₁) (f.circleEquiv c₂)
      refine ⟨f.symm.autMulEquiv g, ⟨⟨g, hgE, rfl⟩, by simpa using congrArg f.circleEquiv.symm hgc⟩,
        ?_⟩
      rintro _ ⟨⟨g', hg'E, rfl⟩, hg'c⟩
      exact congrArg f.symm.autMulEquiv
        (huniq g' ⟨hg'E, by simpa using congrArg f.circleEquiv hg'c⟩)
end KernelIso

/-- Circle constructor for `LaguerrePlane.orderTwoLaguerrePlane` through three points. -/
def orderTwoCircleOfThree (p₁ p₂ p₃ : Fin 3 × Bool) (i : Fin 3) : Bool :=
  if i = p₁.1 then p₁.2 else if i = p₂.1 then p₂.2 else p₃.2

lemma orderTwoCircleOfThree_def (p₁ p₂ p₃ : Fin 3 × Bool) : orderTwoCircleOfThree p₁ p₂ p₃ =
    fun i ↦ if i = p₁.1 then p₁.2 else if i = p₂.1 then p₂.2 else p₃.2 := rfl

@[simp, grind =] lemma orderTwoCircleOfThree_apply (p₁ p₂ p₃ : Fin 3 × Bool) (i : Fin 3) :
    orderTwoCircleOfThree p₁ p₂ p₃ i =
      if i = p₁.1 then p₁.2 else if i = p₂.1 then p₂.2 else p₃.2 := rfl

/-- Tangent circle constructor for `LaguerrePlane.orderTwoLaguerrePlane` at line $i_0$. -/
def orderTwoTangentCircle (c : Fin 3 → Bool) (i₀ : Fin 3) (i : Fin 3) : Bool :=
  if i = i₀ then c i else !(c i)

lemma orderTwoTangentCircle_def (c : Fin 3 → Bool) (i₀ : Fin 3) :
    orderTwoTangentCircle c i₀ = fun i ↦ if i = i₀ then c i else !(c i) := rfl

@[simp, grind =] lemma orderTwoTangentCircle_apply (c : Fin 3 → Bool) (i₀ i : Fin 3) :
    orderTwoTangentCircle c i₀ i = if i = i₀ then c i else !(c i) := rfl

/-- Existence and uniqueness of a circle through three pairwise non-collinear points in
`LaguerrePlane.orderTwoLaguerrePlane`. -/
lemma orderTwoLaguerrePlane_existsUnique_circle {p₁ p₂ p₃ : Fin 3 × Bool}
    (h₁₂ : ∀ l : Fin 3, ¬ (p₁.1 = l ∧ p₂.1 = l)) (h₁₃ : ∀ l : Fin 3, ¬ (p₁.1 = l ∧ p₃.1 = l))
    (h₂₃ : ∀ l : Fin 3, ¬ (p₂.1 = l ∧ p₃.1 = l)) :
    ∃! c : Fin 3 → Bool, p₁.2 = c p₁.1 ∧ p₂.2 = c p₂.1 ∧ p₃.2 = c p₃.1 := by
  have hn₁₂ : p₁.1 ≠ p₂.1 := fun h ↦ h₁₂ p₁.1 ⟨rfl, h.symm⟩
  have hn₁₃ : p₁.1 ≠ p₃.1 := fun h ↦ h₁₃ p₁.1 ⟨rfl, h.symm⟩
  have hn₂₃ : p₂.1 ≠ p₃.1 := fun h ↦ h₂₃ p₂.1 ⟨rfl, h.symm⟩
  refine ⟨orderTwoCircleOfThree p₁ p₂ p₃, ⟨by simp, by simp [hn₁₂.symm],
    by simp [hn₁₃.symm, hn₂₃.symm]⟩, fun c ⟨hc₁, hc₂, hc₃⟩ ↦ funext fun i ↦ ?_⟩
  rcases (by omega : i = p₁.1 ∨ i = p₂.1 ∨ i = p₃.1) with rfl | rfl | rfl <;>
    simp [hn₁₂.symm, hn₁₃.symm, hn₂₃.symm, hc₁.symm, hc₂.symm, hc₃.symm]

/-- Existence and uniqueness of a tangent circle in `LaguerrePlane.orderTwoLaguerrePlane`. -/
lemma orderTwoLaguerrePlane_existsUnique_tangentCircle {c : Fin 3 → Bool} {p q : Fin 3 × Bool}
    (hpc : p.2 = c p.1) (hpq : ∀ l : Fin 3, ¬ (p.1 = l ∧ q.1 = l)) (hqc : q.2 ≠ c q.1) :
    ∃! c' : Fin 3 → Bool, p.2 = c' p.1 ∧ q.2 = c' q.1 ∧
      { r : Fin 3 × Bool | r.2 = c' r.1 } ∩ { r : Fin 3 × Bool | r.2 = c r.1 } = {p} := by
  have hne : p.1 ≠ q.1 := fun h ↦ hpq p.1 ⟨rfl, h.symm⟩
  have hqb : q.2 = !(c q.1) := by revert hqc; cases q.2 <;> cases c q.1 <;> decide
  refine ⟨orderTwoTangentCircle c p.1, ⟨by simpa using hpc, by simp [hne.symm, hqb], ?_⟩, ?_⟩
  · ext ⟨i, b⟩; simp only [Set.mem_inter_iff, Set.mem_ofPred, Set.mem_singleton_iff, Prod.ext_iff,
      orderTwoTangentCircle_apply]
    refine ⟨fun ⟨hb₁, hb₂⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; simp [hpc]⟩
    subst hb₂; split_ifs at hb₁ with hi; · exact ⟨hi, (congrArg c hi).trans hpc.symm⟩
    exfalso; revert hb₁; cases c i <;> decide
  · rintro c' ⟨hpc', _, hinter⟩; funext i; rw [orderTwoTangentCircle_apply]; split_ifs with hi
    · subst hi; exact hpc'.symm.trans hpc
    · have hnot : (i, c i) ∉ ({p} : Set (Fin 3 × Bool)) :=
        fun h ↦ hi (Prod.ext_iff.mp (Set.mem_singleton_iff.mp h)).1
      rw [← hinter, Set.mem_inter_iff] at hnot; have hnc : c i ≠ c' i := fun h ↦ hnot ⟨h, rfl⟩
      revert hnc; cases c i <;> cases c' i <;> decide

/-- Classical elation Laguerre plane of order $2$ on $\{0, 1, 2\} \times \{0, 1\}$. -/
def orderTwoLaguerrePlane : LaguerrePlane (Fin 3 × Bool) (Fin 3) (Fin 3 → Bool) :=
  ⟨fun l ↦ { p | p.1 = l }, fun c ↦ { p | p.2 = c p.1 }⟩

lemma orderTwoLaguerrePlane_def : orderTwoLaguerrePlane =
    ⟨fun l : Fin 3 ↦ { p | p.1 = l }, fun c : Fin 3 → Bool ↦ { p | p.2 = c p.1 }⟩ := rfl

@[simp, grind =] lemma mem_orderTwoLaguerrePlane_lineSet {l : Fin 3} {p : Fin 3 × Bool} :
    p ∈ orderTwoLaguerrePlane.lineSet l ↔ p.1 = l := Iff.rfl

@[simp, grind =] lemma mem_orderTwoLaguerrePlane_circleSet {c : Fin 3 → Bool} {p : Fin 3 × Bool} :
    p ∈ orderTwoLaguerrePlane.circleSet c ↔ p.2 = c p.1 := Iff.rfl

/-- `LaguerrePlane.orderTwoLaguerrePlane` satisfies `LaguerrePlane.IsLaguerrePlane`. -/
theorem isLaguerrePlane_orderTwoLaguerrePlane : orderTwoLaguerrePlane.IsLaguerrePlane :=
  ⟨fun p ↦ ⟨p.1, rfl, fun _ hl ↦ hl.symm⟩, fun c l ↦ ⟨(l, c l), ⟨rfl, rfl⟩,
    fun _ ⟨hc, hl⟩ ↦ Prod.ext hl (hc.trans (congrArg c hl))⟩,
   fun {_ _ _} ↦ orderTwoLaguerrePlane_existsUnique_circle,
   fun {_ _ _} ↦ orderTwoLaguerrePlane_existsUnique_tangentCircle,
   ⟨fun _ ↦ false, (0, true), by simp⟩, 0, 1, 2, by decide⟩

/-- `LaguerrePlane.orderTwoLaguerrePlane` has order $2$. -/
theorem orderTwoLaguerrePlane_hasOrder : orderTwoLaguerrePlane.HasOrder 2 := ⟨fun c ↦ by
  rw [Nat.card_congr (orderTwoLaguerrePlane.circleEquivLine
    isLaguerrePlane_orderTwoLaguerrePlane c), Nat.card_eq_fintype_card, Fintype.card_fin], le_rfl⟩

/-- Non-tautology witness: `LaguerrePlane.orderTwoLaguerrePlane` does not have order $3$. -/
theorem not_orderTwoLaguerrePlane_hasOrder_three : ¬ orderTwoLaguerrePlane.HasOrder 3 := fun h ↦ by
  have := orderTwoLaguerrePlane_hasOrder.card_line isLaguerrePlane_orderTwoLaguerrePlane
  have := h.card_line isLaguerrePlane_orderTwoLaguerrePlane; omega

/-- Distinct-point positive witness for `LaguerrePlane.Collinear`. -/
theorem orderTwoLaguerrePlane_collinear_distinct :
    orderTwoLaguerrePlane.Collinear (0, false) (0, true) := ⟨0, rfl, rfl⟩

/-- Distinct-point negative witness for `LaguerrePlane.Collinear`. -/
theorem not_orderTwoLaguerrePlane_collinear :
    ¬ orderTwoLaguerrePlane.Collinear (0, false) (1, false) := by
  rintro ⟨_, rfl, h₁⟩; exact Fin.zero_ne_one h₁.symm

/-- Positive witness for `LaguerrePlane.TangentAt` on `LaguerrePlane.orderTwoLaguerrePlane`. -/
theorem orderTwoLaguerrePlane_tangentAt : orderTwoLaguerrePlane.TangentAt
    (orderTwoLaguerrePlane.tangentCircle isLaguerrePlane_orderTwoLaguerrePlane
      (c := fun i ↦ decide (i ≠ 0)) (p := (0, false)) (q := (1, false)) rfl
      not_orderTwoLaguerrePlane_collinear (by simp)) (fun i ↦ decide (i ≠ 0)) (0, false) :=
  orderTwoLaguerrePlane.tangentAt_tangentCircle isLaguerrePlane_orderTwoLaguerrePlane rfl
    not_orderTwoLaguerrePlane_collinear (by simp)

/-- Non-tautology witness for `LaguerrePlane.TangentAt` on `LaguerrePlane.orderTwoLaguerrePlane`. -/
theorem not_orderTwoLaguerrePlane_tangentAt :
    ¬ orderTwoLaguerrePlane.TangentAt (fun _ ↦ false) (fun _ ↦ false) (0, false) := fun ⟨_, _, h⟩ ↦
  by simpa using (h ▸ ⟨rfl, rfl⟩ : ((1 : Fin 3), false) ∈ ({((0 : Fin 3), false)} : Set _))

/-- Degenerate incidence structure on $\{0, 1, 2\} \times \{0, 1\}$ with constant circles. -/
def constantCircleLaguerrePlane : LaguerrePlane (Fin 3 × Bool) (Fin 3) (Fin 3 → Bool) :=
  ⟨fun l ↦ { p | p.1 = l }, fun c ↦ { p | p.2 = c 0 }⟩

lemma constantCircleLaguerrePlane_def : constantCircleLaguerrePlane =
    ⟨fun l : Fin 3 ↦ { p | p.1 = l }, fun c : Fin 3 → Bool ↦ { p | p.2 = c 0 }⟩ := rfl

@[simp, grind =] lemma mem_constantCircleLaguerrePlane_lineSet {l : Fin 3} {p : Fin 3 × Bool} :
    p ∈ constantCircleLaguerrePlane.lineSet l ↔ p.1 = l := Iff.rfl

@[simp, grind =] lemma mem_constantCircleLaguerrePlane_circleSet {c : Fin 3 → Bool}
    {p : Fin 3 × Bool} : p ∈ constantCircleLaguerrePlane.circleSet c ↔ p.2 = c 0 := Iff.rfl

/-- Non-tautology witness for `LaguerrePlane.IsLaguerrePlane`. -/
theorem not_isLaguerrePlane_constantCircleLaguerrePlane :
    ¬ constantCircleLaguerrePlane.IsLaguerrePlane := fun hLP ↦ by
  obtain ⟨c, ⟨hc₀, _, hc₂⟩, _⟩ := constantCircleLaguerrePlane.existsUnique_circle
    (p₁ := (0, false)) (p₂ := (1, false)) (p₃ := (2, true)) hLP
    (by rintro l ⟨rfl, h⟩; exact Fin.zero_ne_one h.symm)
    (by rintro l ⟨rfl, h⟩; exact absurd h (by simp))
    (by rintro l ⟨rfl, h⟩; exact absurd h (by simp))
  exact Bool.false_ne_true (hc₀.trans hc₂.symm)

/-- Carrier equivalence on `LaguerrePlane.orderTwoLaguerrePlane` swapping lines $0$ and $1$. -/
def orderTwoLineSwapIso : orderTwoLaguerrePlane.Iso orderTwoLaguerrePlane :=
  ⟨Equiv.refl (Fin 3 × Bool), Equiv.swap 0 1, Equiv.refl (Fin 3 → Bool)⟩

lemma orderTwoLineSwapIso_def : orderTwoLineSwapIso =
    ⟨Equiv.refl (Fin 3 × Bool), Equiv.swap 0 1, Equiv.refl (Fin 3 → Bool)⟩ := rfl

/-- Non-tautology witness for `LaguerrePlane.IsIso` via `LaguerrePlane.orderTwoLineSwapIso`. -/
theorem not_isIso_orderTwoLineSwapIso :
    ¬ orderTwoLaguerrePlane.IsIso orderTwoLaguerrePlane orderTwoLineSwapIso := fun hf ↦ by
  have h := (hf.mem_lineSet_iff (0, false) 0).mpr rfl; simp [orderTwoLineSwapIso] at h

/-- Fiber translation automorphism of `LaguerrePlane.orderTwoLaguerrePlane` by a shift vector. -/
def orderTwoTransAut (v : Fin 3 → Bool) : orderTwoLaguerrePlane.Aut :=
  ⟨⟨fun p ↦ (p.1, bne p.2 (v p.1)), fun p ↦ (p.1, bne p.2 (v p.1)),
      fun ⟨i, b⟩ ↦ by dsimp; cases b <;> cases v i <;> rfl,
      fun ⟨i, b⟩ ↦ by dsimp; cases b <;> cases v i <;> rfl⟩,
    Equiv.refl (Fin 3), ⟨fun c i ↦ bne (c i) (v i), fun c i ↦ bne (c i) (v i),
      fun c ↦ funext fun i ↦ by dsimp; cases c i <;> cases v i <;> rfl,
      fun c ↦ funext fun i ↦ by dsimp; cases c i <;> cases v i <;> rfl⟩⟩

lemma orderTwoTransAut_def (v : Fin 3 → Bool) :
    ((orderTwoTransAut v).pointEquiv : Fin 3 × Bool → Fin 3 × Bool) =
      fun p ↦ (p.1, bne p.2 (v p.1)) := rfl

/-- Every fiber translation `LaguerrePlane.orderTwoTransAut` is an isomorphism. -/
theorem isIso_orderTwoTransAut (v : Fin 3 → Bool) :
    orderTwoLaguerrePlane.IsIso orderTwoLaguerrePlane (orderTwoTransAut v).toIso :=
  ⟨fun _ _ ↦ Iff.rfl, fun p c ↦ by
    simp only [mem_orderTwoLaguerrePlane_circleSet, orderTwoTransAut, Equiv.coe_fn_mk]
    cases p.2 <;> cases c p.1 <;> cases v p.1 <;> decide⟩

/-- `LaguerrePlane.orderTwoLaguerrePlane` is an elation Laguerre plane. -/
theorem orderTwoLaguerrePlane_isElationLaguerrePlane :
    orderTwoLaguerrePlane.IsElationLaguerrePlane := by
  have hone : (1 : orderTwoLaguerrePlane.Aut) = orderTwoTransAut (fun _ ↦ false) :=
    Aut.ext (Equiv.ext fun ⟨i, b⟩ ↦ by change (i, b) = (i, bne b false); cases b <;> rfl) rfl
      (Equiv.ext fun c ↦ funext fun i ↦ by change c i = bne (c i) false; cases c i <;> rfl)
  have hmul (v₁ v₂ : Fin 3 → Bool) :
      orderTwoTransAut v₁ * orderTwoTransAut v₂ =
        orderTwoTransAut (fun i ↦ bne (v₁ i) (v₂ i)) :=
    Aut.ext (Equiv.ext fun ⟨i, b⟩ ↦ by
        dsimp [orderTwoTransAut]; cases b <;> cases v₁ i <;> cases v₂ i <;> rfl) rfl
      (Equiv.ext fun c ↦ funext fun i ↦ by
        dsimp [orderTwoTransAut]; cases c i <;> cases v₁ i <;> cases v₂ i <;> rfl)
  refine ⟨⟨⟨⟨{ g | ∃ v, g = orderTwoTransAut v }, ?_⟩, ⟨fun _ ↦ false, hone⟩⟩, ?_⟩, ?_, ?_⟩
  · rintro _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
    exact ⟨fun i ↦ bne (v₁ i) (v₂ i), hmul v₁ v₂⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨isIso_orderTwoTransAut v, fun _ ↦ rfl⟩
  · intro c₁ c₂
    refine ⟨orderTwoTransAut (fun i ↦ bne (c₁ i) (c₂ i)),
      ⟨⟨_, rfl⟩, funext fun i ↦ by
        dsimp [orderTwoTransAut]; cases c₁ i <;> cases c₂ i <;> decide⟩, ?_⟩
    rintro _ ⟨⟨w, rfl⟩, hw⟩
    congr 1; funext i
    have hi := congrFun hw i
    dsimp [orderTwoTransAut] at hi
    revert hi; cases c₁ i <;> cases c₂ i <;> cases w i <;> decide

/-- Derived point carrier nontriviality for `LaguerrePlane.orderTwoLaguerrePlane` at $(0, 0)$. -/
theorem nontrivial_orderTwoDerivedPoint :
    Nontrivial (orderTwoLaguerrePlane.DerivedPoint (0, false)) :=
  ⟨⟨(1, false), not_orderTwoLaguerrePlane_collinear⟩,
    ⟨(1, true), by rw [not_collinear_iff_forall]; rintro l ⟨rfl, h⟩; exact Fin.zero_ne_one h.symm⟩,
    fun h ↦ Bool.false_ne_true (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).2⟩

/-- Concrete positive witness: the derived plane of `LaguerrePlane.orderTwoLaguerrePlane` at
$(0, 0)$ is a combinatorial affine plane (`Configuration.AffinePlane`). -/
theorem affinePlane_orderTwoDerived :
    Configuration.AffinePlane (orderTwoLaguerrePlane.DerivedPoint (0, false))
      (orderTwoLaguerrePlane.DerivedLine (0, false)) :=
  orderTwoLaguerrePlane.affinePlane_derived isLaguerrePlane_orderTwoLaguerrePlane (0, false)

/-- Non-identity incidence automorphism on the derived plane of
`LaguerrePlane.orderTwoLaguerrePlane` at $(0, 0)$. -/
def orderTwoDerivedTransIso :
    Configuration.Iso (orderTwoLaguerrePlane.DerivedPoint (0, false))
      (orderTwoLaguerrePlane.DerivedLine (0, false))
      (orderTwoLaguerrePlane.DerivedPoint (0, false))
      (orderTwoLaguerrePlane.DerivedLine (0, false)) :=
  (isIso_orderTwoTransAut (fun i ↦ decide (i = 1))).derivedIso (0, false)

lemma orderTwoDerivedTransIso_def : orderTwoDerivedTransIso =
    (isIso_orderTwoTransAut (fun i ↦ decide (i = 1))).derivedIso (0, false) := rfl

/-- The point bijection of `LaguerrePlane.orderTwoDerivedTransIso` is not the identity. -/
theorem orderTwoDerivedTransIso_pointEquiv_ne_refl :
    orderTwoDerivedTransIso.pointEquiv ≠ Equiv.refl _ := fun h ↦ by
  have h1 := congrArg (fun e ↦ (e ⟨(1, false), not_orderTwoLaguerrePlane_collinear⟩).1.2) h
  dsimp [orderTwoDerivedTransIso, IsIso.derivedIso, orderTwoTransAut] at h1
  exact Bool.false_ne_true h1.symm

/-- Non-tautology witness: swapping $(1, 0)$ and $(2, 0)$ while fixing derived lines does not
extend to a `Configuration.Iso` on the derived plane of `LaguerrePlane.orderTwoLaguerrePlane`. -/
theorem not_exists_derivedIso_pointSwap :
    ¬ ∃ e : Configuration.Iso (orderTwoLaguerrePlane.DerivedPoint (0, false))
        (orderTwoLaguerrePlane.DerivedLine (0, false))
        (orderTwoLaguerrePlane.DerivedPoint (0, false))
        (orderTwoLaguerrePlane.DerivedLine (0, false)),
      e.pointEquiv = @Equiv.swap _ (@Subtype.instDecidableEq (Fin 3 × Bool) _ inferInstance)
        ⟨(1, false), not_orderTwoLaguerrePlane_collinear⟩
        ⟨(2, false), by
          rw [not_collinear_iff_forall]; rintro l ⟨rfl, h⟩; exact absurd h (by simp)⟩ ∧
      e.lineEquiv = Equiv.refl _ := by
  rintro ⟨e, hp, hl⟩
  have hmem := (e.mem_iff
    (p := ⟨(1, false), not_orderTwoLaguerrePlane_collinear⟩)
    (l := Sum.inl ⟨1, mt mem_orderTwoLaguerrePlane_lineSet.mp Fin.zero_ne_one⟩)).mpr rfl
  rw [hp, hl] at hmem
  exact absurd (mem_orderTwoLaguerrePlane_lineSet.mp hmem) (by decide)
end LaguerrePlane
end KernelAndElationLaguerrePlanes
