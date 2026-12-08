module

public import Mathlib.Algebra.Module.Torsion.Basic

import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Cyclic Homomorphisms, Pointed Normalized Cochains, and Symmetric Trivial-Action Cohomology

Explicit structural equivalences and exact finite cardinality formulas for homomorphisms out of
cyclic groups $\mathbb{Z}/n\mathbb{Z}$, pointed normalized $1$- and $2$-cochains, the
trivial-action $1$-coboundary differential, pointed symmetric $2$-cochains and $2$-cocycles, and
the symmetric trivial-action second cohomology group
$H^{2,\mathrm{sym}}(G, A) = Z^{2,\mathrm{sym}}_*(G, A) / \mathrm{im}(\delta_1^{\mathrm{sym}})$.

## Main declarations

* `ZMod.addMonoidHomEquivTorsionBy`, `ZMod.natCard_torsionBy`,
  `ZMod.natCard_addMonoidHom_eq_torsionBy`, `ZMod.natCard_addMonoidHom`, `ZMod.gcd_dvd_pow_sub_one`.
* `AddGroup.pointedOneCochains`, `AddGroup.pointedOneCochainsAddEquiv`,
  `AddGroup.natCard_pointedOneCochains`, `AddGroup.natCard_pointedOneCochains_zmod`,
  `AddGroup.pointedTwoCochains`, `AddGroup.pointedTwoCochainsAddEquiv`,
  `AddGroup.natCard_pointedTwoCochains`, `AddGroup.natCard_pointedTwoCochains_zmod`.
* `AddGroup.trivialCoboundary₁`, `AddGroup.kerTrivialCoboundary₁AddEquiv`,
  `AddGroup.natCard_range_trivialCoboundary₁_mul_natCard_hom`,
  `AddGroup.natCard_range_trivialCoboundary₁_zmod`.
* `AddGroup.pointedSymmTwoCochains`, `AddGroup.pointedSymmTwoCochainsAddEquivSym2`,
  `AddGroup.natCard_pointedSymmTwoCochains`, `AddGroup.natCard_pointedSymmTwoCochains_zmod`,
  `AddGroup.trivialCoboundary₁ToSymm`, `AddGroup.ker_trivialCoboundary₁ToSymm_eq`,
  `AddGroup.natCard_range_trivialCoboundary₁ToSymm_mul_natCard_hom`,
  `AddGroup.natCard_range_trivialCoboundary₁ToSymm_zmod`,
  `AddGroup.natCard_pointedSymmTwoCochains_quotient_range`,
  `AddGroup.pointedSymmTwoCocycles`, `AddGroup.trivialCoboundary₁ToSymmCocycle`,
  `AddGroup.SymmTrivialCohomologyTwo`, `AddGroup.SymmTrivialCohomologyTwo.mk`,
  `AddGroup.symmTrivialCohomologyTwoComap`, `AddGroup.symmTrivialCohomologyTwoProdEquiv`,
  `AddGroup.symmTrivialCohomologyTwoZModEquiv`, `AddGroup.natCard_symmTrivialCohomologyTwo`,
  `AddGroup.natCard_symmTrivialCohomologyTwo_zmod`.
* `AddGroup.natCard_symmTrivialCohomologyTwo_zmod_four_two`,
  `AddGroup.nontrivial_symmTrivialCohomologyTwo_zmod_four_two`,
  `AddGroup.exists_pointedSymmTwoCochain_not_mem_range_trivialCoboundary₁ToSymm`,
  `AddGroup.exists_pointedSymmTwoCochain_not_mem_pointedSymmTwoCocycles`,
  `AddGroup.exists_not_mem_pointedOneCochains`,
  `AddGroup.exists_pointedTwoCochain_not_mem_pointedSymmTwoCochains`.
-/

@[expose] public section

/-! ### 1. Cyclic `AddMonoidHom` classification and cardinality -/

namespace ZMod

section CyclicHom

/-- Evaluation at $1 \in \mathbb{Z}/n\mathbb{Z}$ identifies additive homomorphisms
$\mathbb{Z}/n\mathbb{Z} \to_+ A$ with the $n$-torsion subgroup $A[n]$ of an additive commutative
group $A$ (for every $n \in \mathbb{N}$, including $n = 0$). -/
def addMonoidHomEquivTorsionBy (n : ℕ) (A : Type*) [AddCommGroup A] :
    (ZMod n →+ A) ≃+ AddSubgroup.torsionBy A (n : ℤ) where
  toFun φ := ⟨φ 1, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
    rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]⟩
  invFun a := ZMod.lift n ⟨zmultiplesHom A a.1, by simp [zmultiplesHom_apply]⟩
  left_inv φ := AddMonoidHom.ext fun x ↦ by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    rw [ZMod.lift_coe, zmultiplesHom_apply, ← map_zsmul, zsmul_eq_mul, mul_one]
  right_inv a := Subtype.ext <| by
    change ZMod.lift n ⟨zmultiplesHom A a.1, _⟩ 1 = a.1
    rw [← Int.cast_one (R := ZMod n), ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]
  map_add' _ _ := rfl

section CyclicHomApi

variable {n : ℕ} {A : Type*} [AddCommGroup A]

@[simp, grind =]
theorem addMonoidHomEquivTorsionBy_apply (φ : ZMod n →+ A) :
    (addMonoidHomEquivTorsionBy n A φ : A) = φ 1 := rfl

@[simp, grind =]
theorem addMonoidHomEquivTorsionBy_symm_apply_intCast (a : AddSubgroup.torsionBy A (n : ℤ))
    (k : ℤ) : (addMonoidHomEquivTorsionBy n A).symm a (k : ZMod n) = k • (a : A) := by
  change ZMod.lift n ⟨zmultiplesHom A a.1, _⟩ (k : ZMod n) = k • (a : A)
  rw [ZMod.lift_coe, zmultiplesHom_apply]

@[simp, grind =]
theorem addMonoidHomEquivTorsionBy_symm_apply_natCast (a : AddSubgroup.torsionBy A (n : ℤ))
    (k : ℕ) : (addMonoidHomEquivTorsionBy n A).symm a (k : ZMod n) = k • (a : A) := by
  simpa [Int.cast_natCast, natCast_zsmul] using
    addMonoidHomEquivTorsionBy_symm_apply_intCast a (k : ℤ)

@[simp, grind =]
theorem addMonoidHomEquivTorsionBy_symm_apply_one (a : AddSubgroup.torsionBy A (n : ℤ)) :
    (addMonoidHomEquivTorsionBy n A).symm a 1 = (a : A) := by
  simpa using addMonoidHomEquivTorsionBy_symm_apply_intCast a 1

/-- Evaluation of `(ZMod.addMonoidHomEquivTorsionBy n A).symm` via `ZMod.val` for $n \neq 0$. -/
theorem addMonoidHomEquivTorsionBy_symm_apply [NeZero n] (a : AddSubgroup.torsionBy A (n : ℤ))
    (x : ZMod n) : (addMonoidHomEquivTorsionBy n A).symm a x = x.val • (a : A) := by
  rw [← addMonoidHomEquivTorsionBy_symm_apply_natCast a x.val, ZMod.natCast_zmod_val]

end CyclicHomApi

/-- The cardinality of $\mathrm{Hom}(\mathbb{Z}/n\mathbb{Z}, A)$ equals $|A[n]|$. -/
theorem natCard_addMonoidHom_eq_torsionBy (n : ℕ) (A : Type*) [AddCommGroup A] :
    Nat.card (ZMod n →+ A) = Nat.card (AddSubgroup.torsionBy A (n : ℤ)) :=
  Nat.card_congr (addMonoidHomEquivTorsionBy n A).toEquiv

/-- For $m \neq 0$, the $n$-torsion subgroup of $\mathbb{Z}/m\mathbb{Z}$ has order $\gcd(n, m)$. -/
theorem natCard_torsionBy (n m : ℕ) [NeZero m] :
    Nat.card (AddSubgroup.torsionBy (ZMod m) (n : ℤ)) = Nat.gcd n m := by
  have hker : AddSubgroup.torsionBy (ZMod m) (n : ℤ) = (nsmulAddMonoidHom n).ker := by ext x; simp
  rw [hker, IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod, Nat.gcd_comm]

/-- For $m \neq 0$, $|\mathrm{Hom}(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/m\mathbb{Z})| =
\gcd(n, m)$. -/
theorem natCard_addMonoidHom (n m : ℕ) [NeZero m] :
    Nat.card (ZMod n →+ ZMod m) = Nat.gcd n m := by
  rw [natCard_addMonoidHom_eq_torsionBy, natCard_torsionBy]

/-- For $n \neq 0$, $\gcd(n, m)$ divides $m^{n-1}$. -/
theorem gcd_dvd_pow_sub_one (n m : ℕ) [NeZero n] : Nat.gcd n m ∣ m ^ (n - 1) := by
  rcases n with _ | (_ | j)
  · exact absurd rfl (NeZero.ne 0)
  · simp
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_pow_self m (Nat.succ_ne_zero j))

end CyclicHom

end ZMod

/-! ### 2. Pointed normalized 1- and 2-cochain subgroups -/

namespace AddGroup

private lemma natCard_ne_zero (G : Type*) [Zero G] [Finite G] :
    Nat.card {x : G // x ≠ 0} = Nat.card G - 1 := by
  classical
  cases nonempty_fintype G
  have hzero : Fintype.card {x : G // x = 0} = 1 := Fintype.card_unique
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun x : G ↦ x = 0), hzero]

private lemma natCard_sym2_ne_zero (G : Type*) [Zero G] [Finite G] :
    Nat.card (Sym2 {x : G // x ≠ 0}) = Nat.card G * (Nat.card G - 1) / 2 := by
  classical
  cases nonempty_fintype G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Sym2.card,
    Fintype.card_subtype_compl (fun x : G ↦ x = 0),
    Fintype.card_unique (α := {x : G // x = 0}),
    Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨0⟩), Nat.choose_two_right]

private lemma triangular_eq_add_prev (n : ℕ) :
    n * (n - 1) / 2 = (n - 1) + (n - 1) * (n - 2) / 2 := by
  rcases n with _ | (_ | j)
  · rfl
  · rfl
  · simp only [Nat.add_sub_cancel]
    rw [show j + 1 + 1 - 2 = j by omega,
      show (j + 1 + 1) * (j + 1) = (j + 1) * j + (j + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ (by decide : 0 < 2), add_comm]

section PointedCochains

variable (G A : Type*) [Zero G] [AddGroup A]

/-- The additive subgroup of *pointed (normalized) $1$-cochains* $h : G \to A$ with $h(0) = 0$. -/
def pointedOneCochains : AddSubgroup (G → A) where
  carrier := {h | h 0 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a 0 + b 0 = 0; rw [Set.mem_ofPred_eq.mp ha, Set.mem_ofPred_eq.mp hb, add_zero]
  neg_mem' {a} ha := by change -a 0 = 0; rw [Set.mem_ofPred_eq.mp ha, neg_zero]

/-- Restriction to $G \setminus \{0\}$ identifies pointed $1$-cochains with arbitrary functions
$\{x : G \mid x \neq 0\} \to A$. -/
noncomputable def pointedOneCochainsAddEquiv :
    pointedOneCochains G A ≃+ ({x : G // x ≠ 0} → A) := by
  classical
  exact
    { toFun := fun h x ↦ h.1 x.1
      invFun := fun f ↦ ⟨fun x ↦ if hx : x = 0 then 0 else f ⟨x, hx⟩, by
        change (if h : (0 : G) = 0 then 0 else _) = 0; simp⟩
      left_inv := fun h ↦ Subtype.ext <| funext fun x ↦ by
        by_cases hx : x = 0
        · subst hx; have h0 : h.1 0 = 0 := h.2; simp [h0]
        · simp [hx]
      right_inv := fun f ↦ funext fun x ↦ by simp [x.2]
      map_add' := fun _ _ ↦ rfl }

/-- For finite $G$, $|C^1_*(G, A)| = |A|^{|G| - 1}$ (in `Nat.card`). -/
theorem natCard_pointedOneCochains [Finite G] :
    Nat.card (pointedOneCochains G A) = Nat.card A ^ (Nat.card G - 1) := by
  rw [Nat.card_congr (pointedOneCochainsAddEquiv G A).toEquiv, Nat.card_fun, natCard_ne_zero]

/-- The additive subgroup of *pointed (normalized) $2$-cochains* $f : G \times G \to A$ satisfying
$f(0, x) = 0$ and $f(x, 0) = 0$ for all $x \in G$. -/
def pointedTwoCochains : AddSubgroup (G × G → A) where
  carrier := {f | ∀ x, f (0, x) = 0 ∧ f (x, 0) = 0}
  zero_mem' _ := ⟨rfl, rfl⟩
  add_mem' ha hb x := ⟨by simp [(ha x).1, (hb x).1], by simp [(ha x).2, (hb x).2]⟩
  neg_mem' ha x := ⟨by simp [(ha x).1], by simp [(ha x).2]⟩

/-- Restriction to $(G \setminus \{0\})^2$ identifies pointed $2$-cochains with arbitrary
functions on pairs of nonzero elements. -/
noncomputable def pointedTwoCochainsAddEquiv :
    pointedTwoCochains G A ≃+ ({x : G // x ≠ 0} × {x : G // x ≠ 0} → A) := by
  classical
  exact
    { toFun := fun f p ↦ f.1 (p.1.1, p.2.1)
      invFun := fun g ↦
        ⟨fun p ↦ if h₁ : p.1 = 0 then 0 else if h₂ : p.2 = 0 then 0 else g (⟨p.1, h₁⟩, ⟨p.2, h₂⟩),
          fun x ↦ ⟨by simp, by by_cases hx : x = 0 <;> simp [hx]⟩⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun ⟨x, y⟩ ↦ by
        by_cases hx : x = 0
        · simp [hx, (f.2 y).1]
        · by_cases hy : y = 0 <;> simp [hx, hy, (f.2 x).2]
      right_inv := fun g ↦ funext fun ⟨x, y⟩ ↦ by simp [x.2, y.2]
      map_add' := fun _ _ ↦ rfl }

/-- For finite $G$, $|C^2_*(G, A)| = |A|^{(|G| - 1)^2}$ (in `Nat.card`). -/
theorem natCard_pointedTwoCochains [Finite G] :
    Nat.card (pointedTwoCochains G A) = Nat.card A ^ (Nat.card G - 1) ^ 2 := by
  rw [Nat.card_congr (pointedTwoCochainsAddEquiv G A).toEquiv, Nat.card_fun, Nat.card_prod,
    natCard_ne_zero, sq]

variable {G A}

@[simp, grind =]
theorem mem_pointedOneCochains_iff {h : G → A} : h ∈ pointedOneCochains G A ↔ h 0 = 0 := Iff.rfl

@[simp, grind =]
theorem pointedOneCochainsAddEquiv_apply (h : pointedOneCochains G A) (x : {x : G // x ≠ 0}) :
    pointedOneCochainsAddEquiv G A h x = h.1 x.1 := by classical rfl

@[simp, grind =]
theorem pointedOneCochainsAddEquiv_symm_apply_zero (f : {x : G // x ≠ 0} → A) :
    ((pointedOneCochainsAddEquiv G A).symm f : G → A) 0 = 0 :=
  ((pointedOneCochainsAddEquiv G A).symm f).2

@[simp, grind =]
theorem pointedOneCochainsAddEquiv_symm_apply_of_ne (f : {x : G // x ≠ 0} → A) {x : G}
    (hx : x ≠ 0) : ((pointedOneCochainsAddEquiv G A).symm f : G → A) x = f ⟨x, hx⟩ := by
  classical simp [pointedOneCochainsAddEquiv, hx]

@[simp, grind =]
theorem mem_pointedTwoCochains_iff {f : G × G → A} :
    f ∈ pointedTwoCochains G A ↔ ∀ x, f (0, x) = 0 ∧ f (x, 0) = 0 := Iff.rfl

@[simp, grind =]
theorem pointedTwoCochainsAddEquiv_apply (f : pointedTwoCochains G A)
    (p : {x : G // x ≠ 0} × {x : G // x ≠ 0}) :
    pointedTwoCochainsAddEquiv G A f p = f.1 (p.1.1, p.2.1) := by classical rfl

@[simp, grind =]
theorem pointedTwoCochainsAddEquiv_symm_apply_zero_left
    (g : {x : G // x ≠ 0} × {x : G // x ≠ 0} → A) (x : G) :
    ((pointedTwoCochainsAddEquiv G A).symm g : G × G → A) (0, x) = 0 :=
  (((pointedTwoCochainsAddEquiv G A).symm g).2 x).1

@[simp, grind =]
theorem pointedTwoCochainsAddEquiv_symm_apply_zero_right
    (g : {x : G // x ≠ 0} × {x : G // x ≠ 0} → A) (x : G) :
    ((pointedTwoCochainsAddEquiv G A).symm g : G × G → A) (x, 0) = 0 :=
  (((pointedTwoCochainsAddEquiv G A).symm g).2 x).2

@[simp, grind =]
theorem pointedTwoCochainsAddEquiv_symm_apply_of_ne
    (g : {x : G // x ≠ 0} × {x : G // x ≠ 0} → A) {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) :
    ((pointedTwoCochainsAddEquiv G A).symm g : G × G → A) (x, y) = g (⟨x, hx⟩, ⟨y, hy⟩) := by
  classical simp [pointedTwoCochainsAddEquiv, hx, hy]

end PointedCochains

/-- For $n \neq 0$, $|C^1_*(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/m\mathbb{Z})| = m^{n-1}$. -/
theorem natCard_pointedOneCochains_zmod (n m : ℕ) [NeZero n] :
    Nat.card (pointedOneCochains (ZMod n) (ZMod m)) = m ^ (n - 1) := by
  rw [natCard_pointedOneCochains, Nat.card_zmod, Nat.card_zmod]

/-- For $n \neq 0$, $|C^2_*(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/m\mathbb{Z})| =
m^{(n-1)^2}$. -/
theorem natCard_pointedTwoCochains_zmod (n m : ℕ) [NeZero n] :
    Nat.card (pointedTwoCochains (ZMod n) (ZMod m)) = m ^ (n - 1) ^ 2 := by
  rw [natCard_pointedTwoCochains, Nat.card_zmod, Nat.card_zmod]

/-! ### 3. Trivial-action additive 1-coboundary operator -/

section TrivialCoboundary

variable (G A : Type*) [AddMonoid G] [AddCommGroup A]

/-- The trivial-action $1$-coboundary $\delta_1 : C^1_*(G, A) \to_+ C^2_*(G, A)$,
$(\delta_1 h)(x, y) = h(y) - h(x + y) + h(x)$. -/
def trivialCoboundary₁ : pointedOneCochains G A →+ pointedTwoCochains G A where
  toFun h :=
    ⟨fun p ↦ h.1 p.2 - h.1 (p.1 + p.2) + h.1 p.1, fun x ↦ by
      have h0 : h.1 0 = 0 := h.2; exact ⟨by simp [h0], by simp [h0]⟩⟩
  map_zero' := Subtype.ext <| funext fun _ ↦ by simp
  map_add' h₁ h₂ := Subtype.ext <| funext fun ⟨x, y⟩ ↦ by
    change (h₁.1 y + h₂.1 y) - (h₁.1 (x + y) + h₂.1 (x + y)) + (h₁.1 x + h₂.1 x) =
      (h₁.1 y - h₁.1 (x + y) + h₁.1 x) + (h₂.1 y - h₂.1 (x + y) + h₂.1 x); abel

/-- The kernel of $\delta_1$ is canonically isomorphic to $\mathrm{Hom}(G, A)$. -/
def kerTrivialCoboundary₁AddEquiv : (trivialCoboundary₁ G A).ker ≃+ (G →+ A) where
  toFun h :=
    { toFun := h.1.1
      map_zero' := h.1.2
      map_add' := fun x y ↦ by
        have hxy : h.1.1 y - h.1.1 (x + y) + h.1.1 x = 0 := by
          simpa [trivialCoboundary₁] using congr_fun (congr_arg Subtype.val h.2) (x, y)
        exact (sub_eq_zero.mp (by rw [← hxy]; abel : h.1.1 x + h.1.1 y - h.1.1 (x + y) = 0)).symm }
  invFun φ := ⟨⟨φ, φ.map_zero⟩, Subtype.ext <| funext fun ⟨x, y⟩ ↦ by
    change φ y - φ (x + y) + φ x = 0; rw [map_add]; abel⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := AddMonoidHom.ext fun _ ↦ rfl
  map_add' _ _ := AddMonoidHom.ext fun _ ↦ rfl

/-- First-isomorphism cardinality identity:
$|\mathrm{im}(\delta_1)| \cdot |\mathrm{Hom}(G, A)| = |A|^{|G| - 1}$. -/
theorem natCard_range_trivialCoboundary₁_mul_natCard_hom [Finite G] :
    Nat.card (trivialCoboundary₁ G A).range * Nat.card (G →+ A) =
      Nat.card A ^ (Nat.card G - 1) := by
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (trivialCoboundary₁ G A)).toEquiv,
    ← Nat.card_congr (kerTrivialCoboundary₁AddEquiv G A).toEquiv,
    ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (trivialCoboundary₁ G A).ker,
    natCard_pointedOneCochains]

variable {G A}

@[simp, grind =]
theorem trivialCoboundary₁_apply (h : pointedOneCochains G A) (x y : G) :
    (trivialCoboundary₁ G A h : G × G → A) (x, y) = h.1 y - h.1 (x + y) + h.1 x := rfl

@[simp, grind =]
theorem kerTrivialCoboundary₁AddEquiv_apply (h : (trivialCoboundary₁ G A).ker) (x : G) :
    kerTrivialCoboundary₁AddEquiv G A h x = h.1.1 x := rfl

@[simp, grind =]
theorem kerTrivialCoboundary₁AddEquiv_symm_apply (φ : G →+ A) (x : G) :
    ((kerTrivialCoboundary₁AddEquiv G A).symm φ : pointedOneCochains G A).1 x = φ x := rfl

end TrivialCoboundary

/-- For $n, m \neq 0$, $|\mathrm{im}(\delta_1)| = m^{n-1} / \gcd(n, m)$ on
$(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/m\mathbb{Z})$. -/
theorem natCard_range_trivialCoboundary₁_zmod (n m : ℕ) [NeZero n] [NeZero m] :
    Nat.card (trivialCoboundary₁ (ZMod n) (ZMod m)).range = m ^ (n - 1) / Nat.gcd n m := by
  have h := natCard_range_trivialCoboundary₁_mul_natCard_hom (ZMod n) (ZMod m)
  rw [ZMod.natCard_addMonoidHom, Nat.card_zmod, Nat.card_zmod] at h
  exact Nat.eq_div_of_mul_eq_left (Nat.gcd_pos_of_pos_left m (NeZero.pos n)).ne' h

/-! ### 4. Pointed symmetric 2-cochains, 2-cocycles, and symmetric trivial-action 2-cohomology -/

section PointedSymmTwoCochains

variable (G A : Type*) [Zero G] [AddGroup A]

/-- The additive subgroup of *pointed symmetric $2$-cochains* $f : G \times G \to A$ satisfying
$f(0, x) = 0 = f(x, 0)$ and $f(x, y) = f(y, x)$ for all $x, y \in G$. -/
def pointedSymmTwoCochains : AddSubgroup (G × G → A) where
  carrier := {f | (∀ x, f (0, x) = 0 ∧ f (x, 0) = 0) ∧ ∀ x y, f (x, y) = f (y, x)}
  zero_mem' := ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl⟩
  add_mem' ha hb :=
    ⟨fun x ↦ ⟨by simp [(ha.1 x).1, (hb.1 x).1], by simp [(ha.1 x).2, (hb.1 x).2]⟩,
      fun x y ↦ by simp [ha.2 x y, hb.2 x y]⟩
  neg_mem' ha :=
    ⟨fun x ↦ ⟨by simp [(ha.1 x).1], by simp [(ha.1 x).2]⟩, fun x y ↦ by simp [ha.2 x y]⟩

/-- Every pointed symmetric $2$-cochain is a pointed $2$-cochain. -/
theorem pointedSymmTwoCochains_le_pointedTwoCochains :
    pointedSymmTwoCochains G A ≤ pointedTwoCochains G A := fun _ hf ↦ hf.1

/-- Restriction to unordered pairs of nonzero elements identifies pointed symmetric $2$-cochains
with functions $\mathrm{Sym}^2(G \setminus \{0\}) \to A$. -/
noncomputable def pointedSymmTwoCochainsAddEquivSym2 :
    pointedSymmTwoCochains G A ≃+ (Sym2 {x : G // x ≠ 0} → A) := by
  classical
  exact
    { toFun := fun f ↦ Sym2.lift ⟨fun x y ↦ f.1 (x.1, y.1), fun x y ↦ f.2.2 x.1 y.1⟩
      invFun := fun g ↦
        ⟨fun p ↦ if h₁ : p.1 = 0 then 0 else if h₂ : p.2 = 0 then 0 else
            g s(⟨p.1, h₁⟩, ⟨p.2, h₂⟩),
          ⟨fun x ↦ ⟨by simp, by by_cases hx : x = 0 <;> simp [hx]⟩,
            fun x y ↦ by
              by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, Sym2.eq_swap]⟩⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun ⟨x, y⟩ ↦ by
        by_cases hx : x = 0
        · simp [hx, (f.2.1 y).1]
        · by_cases hy : y = 0 <;> simp [hx, hy, (f.2.1 x).2]
      right_inv := fun g ↦ funext fun z ↦ by
        induction z using Sym2.ind with | _ x y => simp [x.2, y.2]
      map_add' := fun f₁ f₂ ↦ funext fun z ↦ by
        induction z using Sym2.ind with | _ x y => rfl }

/-- For finite $G$, $|C^{2,\mathrm{sym}}_*(G, A)| = |A|^{|G|(|G|-1)/2}$ (in `Nat.card`). -/
theorem natCard_pointedSymmTwoCochains [Finite G] :
    Nat.card (pointedSymmTwoCochains G A) = Nat.card A ^ (Nat.card G * (Nat.card G - 1) / 2) := by
  rw [Nat.card_congr (pointedSymmTwoCochainsAddEquivSym2 G A).toEquiv, Nat.card_fun,
    natCard_sym2_ne_zero]

variable {G A}

@[simp, grind =]
theorem mem_pointedSymmTwoCochains_iff {f : G × G → A} :
    f ∈ pointedSymmTwoCochains G A ↔
      (∀ x, f (0, x) = 0 ∧ f (x, 0) = 0) ∧ ∀ x y, f (x, y) = f (y, x) := Iff.rfl

@[simp, grind =]
theorem pointedSymmTwoCochainsAddEquivSym2_apply_mk (f : pointedSymmTwoCochains G A)
    (x y : {x : G // x ≠ 0}) :
    pointedSymmTwoCochainsAddEquivSym2 G A f s(x, y) = f.1 (x.1, y.1) := by classical rfl

@[simp, grind =]
theorem pointedSymmTwoCochainsAddEquivSym2_symm_apply_zero_left
    (g : Sym2 {x : G // x ≠ 0} → A) (x : G) :
    ((pointedSymmTwoCochainsAddEquivSym2 G A).symm g : G × G → A) (0, x) = 0 :=
  (((pointedSymmTwoCochainsAddEquivSym2 G A).symm g).2.1 x).1

@[simp, grind =]
theorem pointedSymmTwoCochainsAddEquivSym2_symm_apply_zero_right
    (g : Sym2 {x : G // x ≠ 0} → A) (x : G) :
    ((pointedSymmTwoCochainsAddEquivSym2 G A).symm g : G × G → A) (x, 0) = 0 :=
  (((pointedSymmTwoCochainsAddEquivSym2 G A).symm g).2.1 x).2

@[simp, grind =]
theorem pointedSymmTwoCochainsAddEquivSym2_symm_apply_of_ne
    (g : Sym2 {x : G // x ≠ 0} → A) {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) :
    ((pointedSymmTwoCochainsAddEquivSym2 G A).symm g : G × G → A) (x, y) =
      g s(⟨x, hx⟩, ⟨y, hy⟩) := by
  classical simp [pointedSymmTwoCochainsAddEquivSym2, hx, hy]

end PointedSymmTwoCochains

/-- For $n \neq 0$, $|C^{2,\mathrm{sym}}_*(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/m\mathbb{Z})| =
m^{n(n-1)/2}$. -/
theorem natCard_pointedSymmTwoCochains_zmod (n m : ℕ) [NeZero n] :
    Nat.card (pointedSymmTwoCochains (ZMod n) (ZMod m)) = m ^ (n * (n - 1) / 2) := by
  rw [natCard_pointedSymmTwoCochains, Nat.card_zmod, Nat.card_zmod]

section SymmTrivialCohomology

variable (G A : Type*) [AddCommMonoid G] [AddCommGroup A]

/-- When $G$ is commutative, $\delta_1$ lands in pointed symmetric $2$-cochains
$C^{2,\mathrm{sym}}_*(G, A)$. -/
def trivialCoboundary₁ToSymm : pointedOneCochains G A →+ pointedSymmTwoCochains G A where
  toFun h :=
    ⟨fun p ↦ h.1 p.2 - h.1 (p.1 + p.2) + h.1 p.1,
      ⟨fun x ↦ by have h0 : h.1 0 = 0 := h.2; exact ⟨by simp [h0], by simp [h0]⟩,
      fun x y ↦ by dsimp only; rw [add_comm x y]; abel⟩⟩
  map_zero' := Subtype.ext <| funext fun _ ↦ by simp
  map_add' h₁ h₂ := Subtype.ext <| funext fun ⟨x, y⟩ ↦ by
    change (h₁.1 y + h₂.1 y) - (h₁.1 (x + y) + h₂.1 (x + y)) + (h₁.1 x + h₂.1 x) =
      (h₁.1 y - h₁.1 (x + y) + h₁.1 x) + (h₂.1 y - h₂.1 (x + y) + h₂.1 x); abel

/-- The kernel of `trivialCoboundary₁ToSymm` equals the kernel of `trivialCoboundary₁`. -/
theorem ker_trivialCoboundary₁ToSymm_eq :
    (trivialCoboundary₁ToSymm G A).ker = (trivialCoboundary₁ G A).ker := by
  ext h
  simp only [AddMonoidHom.mem_ker, Subtype.ext_iff, funext_iff, Prod.forall,
    trivialCoboundary₁_apply]
  rfl

/-- First-isomorphism cardinality identity:
$|\mathrm{im}(\delta_1^{\mathrm{sym}})| \cdot |\mathrm{Hom}(G, A)| = |A|^{|G| - 1}$. -/
theorem natCard_range_trivialCoboundary₁ToSymm_mul_natCard_hom [Finite G] :
    Nat.card (trivialCoboundary₁ToSymm G A).range * Nat.card (G →+ A) =
      Nat.card A ^ (Nat.card G - 1) := by
  have heq := QuotientAddGroup.quotientAddEquivOfEq (ker_trivialCoboundary₁ToSymm_eq G A)
  rw [← Nat.card_congr
      (QuotientAddGroup.quotientKerEquivRange (trivialCoboundary₁ToSymm G A)).toEquiv,
    Nat.card_congr heq.toEquiv,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (trivialCoboundary₁ G A)).toEquiv,
    natCard_range_trivialCoboundary₁_mul_natCard_hom]

/-- Exact cardinality of the pointed symmetric $2$-cochain quotient
$C^{2,\mathrm{sym}}_*(G, A) / \mathrm{im}(\delta_1^{\mathrm{sym}})$ (without imposing the
$2$-cocycle condition):
$|C^{2,\mathrm{sym}}_*(G, A) / \mathrm{im}(\delta_1^{\mathrm{sym}})| =
|\mathrm{Hom}(G, A)| \cdot |A|^{(|G|-1)(|G|-2)/2}$. -/
theorem natCard_pointedSymmTwoCochains_quotient_range [Finite G] [Finite A] :
    Nat.card (pointedSymmTwoCochains G A ⧸ (trivialCoboundary₁ToSymm G A).range) =
      Nat.card (G →+ A) * Nat.card A ^ ((Nat.card G - 1) * (Nat.card G - 2) / 2) := by
  have hlag := (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (trivialCoboundary₁ToSymm G A).range).symm
  rw [natCard_pointedSymmTwoCochains G A] at hlag
  have hrange := natCard_range_trivialCoboundary₁ToSymm_mul_natCard_hom G A
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (trivialCoboundary₁ToSymm G A).range))
  calc Nat.card (pointedSymmTwoCochains G A ⧸ (trivialCoboundary₁ToSymm G A).range) *
          Nat.card (trivialCoboundary₁ToSymm G A).range
      = Nat.card A ^ ((Nat.card G - 1) + (Nat.card G - 1) * (Nat.card G - 2) / 2) :=
          hlag.trans (by rw [triangular_eq_add_prev])
    _ = Nat.card (trivialCoboundary₁ToSymm G A).range * Nat.card (G →+ A) *
          Nat.card A ^ ((Nat.card G - 1) * (Nat.card G - 2) / 2) := by rw [pow_add, hrange]
    _ = Nat.card (G →+ A) * Nat.card A ^ ((Nat.card G - 1) * (Nat.card G - 2) / 2) *
          Nat.card (trivialCoboundary₁ToSymm G A).range := by ring

/-- The additive subgroup of *pointed symmetric $2$-cocycles* $Z^{2,\mathrm{sym}}_*(G, A)$,
consisting of pointed symmetric $2$-cochains $f \in C^{2,\mathrm{sym}}_*(G, A)$ satisfying the
trivial-action $2$-cocycle condition $f(y, z) - f(x + y, z) + f(x, y + z) - f(x, y) = 0$. -/
def pointedSymmTwoCocycles : AddSubgroup (pointedSymmTwoCochains G A) where
  carrier := {f | ∀ x y z, f.1 (y, z) - f.1 (x + y, z) + f.1 (x, y + z) - f.1 (x, y) = 0}
  zero_mem' _ _ _ := by simp
  add_mem' {a b} ha hb x y z := by
    change (a.1 (y, z) + b.1 (y, z)) - (a.1 (x + y, z) + b.1 (x + y, z)) +
        (a.1 (x, y + z) + b.1 (x, y + z)) - (a.1 (x, y) + b.1 (x, y)) = 0
    have h := congr_arg₂ (· + ·) (ha x y z) (hb x y z)
    rw [add_zero] at h
    rw [← h]; abel
  neg_mem' {a} ha x y z := by
    change (-a.1 (y, z)) - (-a.1 (x + y, z)) + (-a.1 (x, y + z)) - (-a.1 (x, y)) = 0
    have h := congr_arg Neg.neg (ha x y z)
    rw [neg_zero] at h
    rw [← h]; abel

/-- Every trivial-action $1$-coboundary satisfies the $2$-cocycle condition
($\delta_2 \circ \delta_1 = 0$). -/
theorem trivialCoboundary₁ToSymm_mem_pointedSymmTwoCocycles (h : pointedOneCochains G A) :
    trivialCoboundary₁ToSymm G A h ∈ pointedSymmTwoCocycles G A := by
  intro x y z
  change (h.1 z - h.1 (y + z) + h.1 y) - (h.1 z - h.1 (x + y + z) + h.1 (x + y)) +
      (h.1 (y + z) - h.1 (x + (y + z)) + h.1 x) - (h.1 y - h.1 (x + y) + h.1 x) = 0
  rw [add_assoc]; abel

/-- The trivial-action $1$-coboundary operator corestricted to pointed symmetric $2$-cocycles:
$\delta_1^{\mathrm{sym}} : C^1_*(G, A) \to_+ Z^{2,\mathrm{sym}}_*(G, A)$. -/
def trivialCoboundary₁ToSymmCocycle :
    pointedOneCochains G A →+ pointedSymmTwoCocycles G A :=
  (trivialCoboundary₁ToSymm G A).codRestrict (pointedSymmTwoCocycles G A)
    (trivialCoboundary₁ToSymm_mem_pointedSymmTwoCocycles G A)

/-- The symmetric trivial-action second cohomology group:
$H^{2,\mathrm{sym}}(G, A) := Z^{2,\mathrm{sym}}_*(G, A) / \mathrm{im}(\delta_1^{\mathrm{sym}})$,
classifying abelian extensions of $G$ by $A$. -/
def SymmTrivialCohomologyTwo : Type _ :=
  pointedSymmTwoCocycles G A ⧸ (trivialCoboundary₁ToSymmCocycle G A).range

/-- Additive commutative group structure on `AddGroup.SymmTrivialCohomologyTwo G A`. -/
instance instAddCommGroupSymmTrivialCohomologyTwo : AddCommGroup (SymmTrivialCohomologyTwo G A) :=
  inferInstanceAs
    (AddCommGroup (pointedSymmTwoCocycles G A ⧸ (trivialCoboundary₁ToSymmCocycle G A).range))

/-- Finiteness of `AddGroup.SymmTrivialCohomologyTwo G A` for finite $G$ and $A$. -/
instance instFiniteSymmTrivialCohomologyTwo [Finite G] [Finite A] :
    Finite (SymmTrivialCohomologyTwo G A) :=
  inferInstanceAs
    (Finite (pointedSymmTwoCocycles G A ⧸ (trivialCoboundary₁ToSymmCocycle G A).range))

/-- Canonical quotient homomorphism
$Z^{2,\mathrm{sym}}_*(G, A) \to_+ H^{2,\mathrm{sym}}(G, A)$. -/
def SymmTrivialCohomologyTwo.mk :
    pointedSymmTwoCocycles G A →+ SymmTrivialCohomologyTwo G A :=
  QuotientAddGroup.mk' (trivialCoboundary₁ToSymmCocycle G A).range

/-- The canonical projection onto `SymmTrivialCohomologyTwo G A` is surjective. -/
theorem SymmTrivialCohomologyTwo.mk_surjective :
    Function.Surjective (SymmTrivialCohomologyTwo.mk G A) := QuotientAddGroup.mk'_surjective _

variable {G A}

@[simp, grind =]
theorem trivialCoboundary₁ToSymm_apply (h : pointedOneCochains G A) (x y : G) :
    (trivialCoboundary₁ToSymm G A h : G × G → A) (x, y) = h.1 y - h.1 (x + y) + h.1 x := rfl

@[simp, grind =]
theorem mem_pointedSymmTwoCocycles_iff {f : pointedSymmTwoCochains G A} :
    f ∈ pointedSymmTwoCocycles G A ↔
      ∀ x y z, f.1 (y, z) - f.1 (x + y, z) + f.1 (x, y + z) - f.1 (x, y) = 0 := Iff.rfl

@[simp, grind =]
theorem trivialCoboundary₁ToSymmCocycle_apply (h : pointedOneCochains G A) :
    (trivialCoboundary₁ToSymmCocycle G A h : pointedSymmTwoCochains G A) =
      trivialCoboundary₁ToSymm G A h := rfl

@[simp, grind =]
theorem SymmTrivialCohomologyTwo.mk_eq_zero_iff (f : pointedSymmTwoCocycles G A) :
    SymmTrivialCohomologyTwo.mk G A f = 0 ↔ f.1 ∈ (trivialCoboundary₁ToSymm G A).range := by
  rw [show SymmTrivialCohomologyTwo.mk G A f = 0 ↔
      f ∈ (trivialCoboundary₁ToSymmCocycle G A).range from QuotientAddGroup.eq_zero_iff f]
  constructor
  · rintro ⟨h, hh⟩; exact ⟨h, congrArg Subtype.val hh⟩
  · rintro ⟨h, hh⟩; exact ⟨h, Subtype.ext hh⟩

@[simp, grind =]
theorem SymmTrivialCohomologyTwo.mk_eq_mk_iff (f₁ f₂ : pointedSymmTwoCocycles G A) :
    SymmTrivialCohomologyTwo.mk G A f₁ = SymmTrivialCohomologyTwo.mk G A f₂ ↔
      f₁.1 - f₂.1 ∈ (trivialCoboundary₁ToSymm G A).range := by
  rw [← sub_eq_zero, ← map_sub, SymmTrivialCohomologyTwo.mk_eq_zero_iff, AddSubgroup.coe_sub]

end SymmTrivialCohomology

section SymmTrivialCohomologyFunctorial

variable {G₁ G₂ G₃ A : Type*} [AddCommMonoid G₁] [AddCommMonoid G₂] [AddCommMonoid G₃]
  [AddCommGroup A]

/-- Pullback of pointed symmetric $2$-cocycles along an additive homomorphism $\varphi : G_1 \to_+
G_2$. -/
def pointedSymmTwoCocyclesComap (φ : G₁ →+ G₂) :
    pointedSymmTwoCocycles G₂ A →+ pointedSymmTwoCocycles G₁ A where
  toFun f :=
    ⟨⟨fun p ↦ f.1.1 (φ p.1, φ p.2),
      ⟨fun x ↦ ⟨by simpa only [map_zero] using (f.1.2.1 (φ x)).1,
        by simpa only [map_zero] using (f.1.2.1 (φ x)).2⟩,
       fun x y ↦ f.1.2.2 (φ x) (φ y)⟩⟩,
     fun x y z ↦ by
       change f.1.1 (φ y, φ z) - f.1.1 (φ (x + y), φ z) +
         f.1.1 (φ x, φ (y + z)) - f.1.1 (φ x, φ y) = 0
       simpa only [map_add] using f.2 (φ x) (φ y) (φ z)⟩
  map_zero' := Subtype.ext <| Subtype.ext <| funext fun _ ↦ rfl
  map_add' _ _ := Subtype.ext <| Subtype.ext <| funext fun _ ↦ rfl

@[simp, grind =]
theorem pointedSymmTwoCocyclesComap_apply (φ : G₁ →+ G₂) (f : pointedSymmTwoCocycles G₂ A)
    (x y : G₁) : (pointedSymmTwoCocyclesComap φ f).1.1 (x, y) = f.1.1 (φ x, φ y) := rfl

/-- Contravariant functorial pullback
$\varphi^* : H^{2,\mathrm{sym}}(G_2, A) \to_+ H^{2,\mathrm{sym}}(G_1, A)$. -/
def symmTrivialCohomologyTwoComap (φ : G₁ →+ G₂) :
    SymmTrivialCohomologyTwo G₂ A →+ SymmTrivialCohomologyTwo G₁ A :=
  QuotientAddGroup.lift (trivialCoboundary₁ToSymmCocycle G₂ A).range
    ((SymmTrivialCohomologyTwo.mk G₁ A).comp (pointedSymmTwoCocyclesComap φ)) fun f hf ↦ by
      rcases hf with ⟨h, hh⟩
      change SymmTrivialCohomologyTwo.mk G₁ A (pointedSymmTwoCocyclesComap φ f) = 0
      rw [SymmTrivialCohomologyTwo.mk_eq_zero_iff]
      refine ⟨⟨fun x ↦ h.1 (φ x), by
        rw [mem_pointedOneCochains_iff, map_zero]; exact mem_pointedOneCochains_iff.mp h.2⟩, ?_⟩
      ext ⟨x, y⟩
      simpa [trivialCoboundary₁ToSymmCocycle_apply, trivialCoboundary₁ToSymm_apply,
        pointedSymmTwoCocyclesComap_apply, map_add] using
        congrFun (congrArg Subtype.val (congrArg Subtype.val hh)) (φ x, φ y)

@[simp, grind =]
theorem symmTrivialCohomologyTwoComap_mk (φ : G₁ →+ G₂) (f : pointedSymmTwoCocycles G₂ A) :
    symmTrivialCohomologyTwoComap φ (SymmTrivialCohomologyTwo.mk G₂ A f) =
      SymmTrivialCohomologyTwo.mk G₁ A (pointedSymmTwoCocyclesComap φ f) := rfl

@[simp]
theorem symmTrivialCohomologyTwoComap_id :
    symmTrivialCohomologyTwoComap (A := A) (AddMonoidHom.id G₁) =
      AddMonoidHom.id (SymmTrivialCohomologyTwo G₁ A) := by
  ext x; obtain ⟨f, rfl⟩ := SymmTrivialCohomologyTwo.mk_surjective G₁ A x; rfl

/-- Contravariant composition law $(\psi \circ \varphi)^* = \varphi^* \circ \psi^*$ on
`SymmTrivialCohomologyTwo`. -/
theorem symmTrivialCohomologyTwoComap_comp (ψ : G₂ →+ G₃) (φ : G₁ →+ G₂) :
    symmTrivialCohomologyTwoComap (A := A) (ψ.comp φ) =
      (symmTrivialCohomologyTwoComap φ).comp (symmTrivialCohomologyTwoComap ψ) := by
  ext x; obtain ⟨f, rfl⟩ := SymmTrivialCohomologyTwo.mk_surjective G₃ A x; rfl

@[simp]
theorem symmTrivialCohomologyTwoComap_zero :
    symmTrivialCohomologyTwoComap (A := A) (0 : G₁ →+ G₂) = 0 := by
  ext x; obtain ⟨f, rfl⟩ := SymmTrivialCohomologyTwo.mk_surjective G₂ A x
  simp only [symmTrivialCohomologyTwoComap_mk, AddMonoidHom.zero_apply,
    SymmTrivialCohomologyTwo.mk_eq_zero_iff]
  refine ⟨0, ?_⟩; ext ⟨_, _⟩; simp [(f.1.2.1 0).1]

/-- An additive equivalence $G_1 \simeq_+ G_2$ induces an additive equivalence
$H^{2,\mathrm{sym}}(G_1, A) \simeq_+ H^{2,\mathrm{sym}}(G_2, A)$. -/
def symmTrivialCohomologyTwoCongr (e : G₁ ≃+ G₂) :
    SymmTrivialCohomologyTwo G₁ A ≃+ SymmTrivialCohomologyTwo G₂ A where
  toFun := symmTrivialCohomologyTwoComap e.symm.toAddMonoidHom
  invFun := symmTrivialCohomologyTwoComap e.toAddMonoidHom
  left_inv x := by
    rw [← AddMonoidHom.comp_apply, ← symmTrivialCohomologyTwoComap_comp,
      show e.symm.toAddMonoidHom.comp e.toAddMonoidHom = AddMonoidHom.id G₁ from
        AddMonoidHom.ext fun g ↦ e.left_inv g,
      symmTrivialCohomologyTwoComap_id, AddMonoidHom.id_apply]
  right_inv x := by
    rw [← AddMonoidHom.comp_apply, ← symmTrivialCohomologyTwoComap_comp,
      show e.toAddMonoidHom.comp e.symm.toAddMonoidHom = AddMonoidHom.id G₂ from
        AddMonoidHom.ext fun g ↦ e.right_inv g,
      symmTrivialCohomologyTwoComap_id, AddMonoidHom.id_apply]
  map_add' := (symmTrivialCohomologyTwoComap e.symm.toAddMonoidHom).map_add'

end SymmTrivialCohomologyFunctorial

section SymmTrivialCohomologyProd

variable (G₁ G₂ A : Type*) [AddCommMonoid G₁] [AddCommMonoid G₂] [AddCommGroup A]

/-- Binary-product additivity of symmetric trivial-action $2$-cohomology:
$H^{2,\mathrm{sym}}(G_1 \times G_2, A) \simeq_+
H^{2,\mathrm{sym}}(G_1, A) \times H^{2,\mathrm{sym}}(G_2, A)$. -/
def symmTrivialCohomologyTwoProdEquiv :
    SymmTrivialCohomologyTwo (G₁ × G₂) A ≃+
      SymmTrivialCohomologyTwo G₁ A × SymmTrivialCohomologyTwo G₂ A where
  toFun x := (symmTrivialCohomologyTwoComap (AddMonoidHom.inl G₁ G₂) x,
    symmTrivialCohomologyTwoComap (AddMonoidHom.inr G₁ G₂) x)
  invFun p := symmTrivialCohomologyTwoComap (AddMonoidHom.fst G₁ G₂) p.1 +
    symmTrivialCohomologyTwoComap (AddMonoidHom.snd G₁ G₂) p.2
  left_inv x := by
    obtain ⟨f, rfl⟩ := SymmTrivialCohomologyTwo.mk_surjective (G₁ × G₂) A x
    dsimp only
    simp only [symmTrivialCohomologyTwoComap_mk, ← map_add,
      SymmTrivialCohomologyTwo.mk_eq_mk_iff]
    refine ⟨⟨fun g ↦ f.1.1 ((g.1, 0), (0, g.2)), (f.1.2.1 0).1⟩, ?_⟩
    ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
    have hcoc := f.2
    have hsym := f.1.2.2
    have hc1 := hcoc (x₁, 0) (0, x₂) (y₁, y₂)
    have hc2 := hcoc (x₁, 0) (y₁, 0) (0, x₂ + y₂)
    have hc3 := hcoc (0, x₂) (0, y₂) (y₁, 0)
    simp only [Prod.mk_add_mk, add_zero, zero_add] at hc1 hc2 hc3
    have hcomb : (f.1.1 ((0, x₂), (y₁, y₂)) - f.1.1 ((x₁, x₂), (y₁, y₂)) +
          f.1.1 ((x₁, 0), (y₁, x₂ + y₂)) - f.1.1 ((x₁, 0), (0, x₂))) -
        (f.1.1 ((y₁, 0), (0, x₂ + y₂)) - f.1.1 ((x₁ + y₁, 0), (0, x₂ + y₂)) +
          f.1.1 ((x₁, 0), (y₁, x₂ + y₂)) - f.1.1 ((x₁, 0), (y₁, 0))) -
        (f.1.1 ((0, y₂), (y₁, 0)) - f.1.1 ((0, x₂ + y₂), (y₁, 0)) +
          f.1.1 ((0, x₂), (y₁, y₂)) - f.1.1 ((0, x₂), (0, y₂))) = 0 := by rw [hc1, hc2, hc3]; abel
    rw [hsym (0, y₂) (y₁, 0), hsym (0, x₂ + y₂) (y₁, 0)] at hcomb
    change f.1.1 ((y₁, 0), (0, y₂)) - f.1.1 ((x₁ + y₁, 0), (0, x₂ + y₂)) +
        f.1.1 ((x₁, 0), (0, x₂)) =
      f.1.1 ((x₁, 0), (y₁, 0)) + f.1.1 ((0, x₂), (0, y₂)) - f.1.1 ((x₁, x₂), (y₁, y₂))
    apply sub_eq_zero.mp; rw [← neg_zero, ← hcomb]; abel
  right_inv p := by
    refine Prod.ext ?_ ?_ <;>
    · dsimp only
      simp only [map_add, ← AddMonoidHom.comp_apply, ← symmTrivialCohomologyTwoComap_comp]
      have h1 : (AddMonoidHom.fst G₁ G₂).comp (AddMonoidHom.inl G₁ G₂) = AddMonoidHom.id G₁ := rfl
      have h2 : (AddMonoidHom.snd G₁ G₂).comp (AddMonoidHom.inl G₁ G₂) = 0 := rfl
      have h3 : (AddMonoidHom.fst G₁ G₂).comp (AddMonoidHom.inr G₁ G₂) = 0 := rfl
      have h4 : (AddMonoidHom.snd G₁ G₂).comp (AddMonoidHom.inr G₁ G₂) = AddMonoidHom.id G₂ := rfl
      simp [h1, h2, h3, h4]
  map_add' x y := Prod.ext (map_add _ x y) (map_add _ x y)

end SymmTrivialCohomologyProd

section SymmTrivialCohomologyCyclic

private lemma zmod_val_add_eq_ite {n : ℕ} [NeZero n] (x y : ZMod n) :
    (x + y).val = if n ≤ x.val + y.val then x.val + y.val - n else x.val + y.val := by
  have hx := x.val_lt; have hy := y.val_lt
  rw [ZMod.val_add]
  split_ifs with h
  · conv_lhs => rw [show x.val + y.val = (x.val + y.val - n) + n by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- The standard cyclic carry $2$-cocycle $\alpha_n(a)(x, y) = a$ if
$x.\mathrm{val} + y.\mathrm{val} \ge n$ and $0$ otherwise, for $n \neq 0$. -/
def cyclicCarryCocycle (n : ℕ) [NeZero n] (A : Type*) [AddCommGroup A] :
    A →+ pointedSymmTwoCocycles (ZMod n) A where
  toFun a :=
    ⟨⟨fun p ↦ if n ≤ p.1.val + p.2.val then a else 0,
      ⟨fun x ↦ ⟨by simp [ZMod.val_zero, not_le.mpr x.val_lt],
        by simp [ZMod.val_zero, not_le.mpr x.val_lt]⟩,
       fun x y ↦ by simp only [add_comm x.val y.val]⟩⟩,
     fun x y z ↦ by
       change (if n ≤ y.val + z.val then a else 0) -
         (if n ≤ (x + y).val + z.val then a else 0) +
         (if n ≤ x.val + (y + z).val then a else 0) -
         (if n ≤ x.val + y.val then a else 0) = 0
       have hx := x.val_lt; have hy := y.val_lt; have hz := z.val_lt
       rw [zmod_val_add_eq_ite x y, zmod_val_add_eq_ite y z]
       split_ifs <;> first | omega | abel⟩
  map_zero' := Subtype.ext <| Subtype.ext <| funext fun _ ↦ by simp
  map_add' _ _ := Subtype.ext <| Subtype.ext <| funext fun _ ↦ by
    dsimp only; split_ifs with h <;> simp [h]

@[simp, grind =]
theorem cyclicCarryCocycle_apply {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A]
    (a : A) (x y : ZMod n) :
    (cyclicCarryCocycle n A a).1.1 (x, y) = if n ≤ x.val + y.val then a else 0 := rfl

/-- For every $a \in A$, the carry $2$-cocycle $\alpha_n(n \cdot a)$ is a trivial-action
$1$-coboundary. -/
theorem cyclicCarryCocycle_nsmul_mem_range {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A]
    (a : A) :
    (cyclicCarryCocycle n A (n • a)).1 ∈ (trivialCoboundary₁ToSymm (ZMod n) A).range := by
  refine ⟨⟨fun x ↦ x.val • a, by rw [mem_pointedOneCochains_iff]; simp [ZMod.val_zero]⟩, ?_⟩
  ext ⟨x, y⟩
  rw [trivialCoboundary₁ToSymm_apply, cyclicCarryCocycle_apply]
  change y.val • a - (x + y).val • a + x.val • a = if n ≤ x.val + y.val then n • a else 0
  rw [zmod_val_add_eq_ite x y]
  split_ifs with h
  · have hsplit : (x.val + y.val) • a = (x.val + y.val - n) • a + n • a := by
      rw [← add_nsmul, Nat.sub_add_cancel h]
    apply sub_eq_zero.mp
    rw [show y.val • a - (x.val + y.val - n) • a + x.val • a - n • a =
        (x.val • a + y.val • a) - ((x.val + y.val - n) • a + n • a) by abel,
      ← add_nsmul, hsplit, sub_self]
  · rw [add_nsmul]; abel

private lemma sum_zmod_eq_sum_range {n : ℕ} [NeZero n] {A : Type*} [AddCommMonoid A]
    (g : ZMod n → A) : ∑ x : ZMod n, g x = ∑ k ∈ Finset.range n, g (k : ZMod n) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g (k : ZMod n)) n]
  exact (Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun k ↦ by
    have hk : ((ZMod.finEquiv n).toEquiv k : ZMod n) = (k.1 : ZMod n) := by
      apply ZMod.val_injective; rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.2]
      cases n with | zero => exact absurd rfl (NeZero.ne 0) | succ _ => rfl
    rw [hk]).symm

private lemma pointedSymmTwoCocycles_zmod_eq_zero_of_one {n : ℕ} [NeZero n] {A : Type*}
    [AddCommGroup A] (d : pointedSymmTwoCocycles (ZMod n) A)
    (h1 : ∀ y : ZMod n, d.1.1 (1, y) = 0) : d = 0 := by
  have hnat : ∀ k : ℕ, ∀ y : ZMod n, d.1.1 ((k : ZMod n), y) = 0 := by
    intro k; induction k with
    | zero => intro y; simpa using (d.1.2.1 y).1
    | succ k ih =>
      intro y
      have hcoc := d.2 1 (k : ZMod n) y
      rw [ih y, h1 ((k : ZMod n) + y), h1 (k : ZMod n)] at hcoc
      have hzero : d.1.1 (1 + (k : ZMod n), y) = 0 := by
        simpa using hcoc
      simpa [Nat.cast_succ, add_comm] using hzero
  ext ⟨x, y⟩
  have := hnat x.val y
  simpa [ZMod.natCast_zmod_val] using this

/-- Explicit additive group isomorphism
$H^{2,\mathrm{sym}}(\mathbb{Z}/n\mathbb{Z}, A) \simeq_+ A / nA$ for every $n \neq 0$,
sending $[f]$ to $[\sum_{x \in \mathbb{Z}/n\mathbb{Z}} f(1, x)]$ with inverse
$[a] \mapsto [\alpha_n(a)]$. -/
def symmTrivialCohomologyTwoZModEquiv (n : ℕ) [NeZero n] (A : Type*) [AddCommGroup A] :
    SymmTrivialCohomologyTwo (ZMod n) A ≃+ (A ⧸ (nsmulAddMonoidHom (α := A) n).range) :=
  let toFunHom : SymmTrivialCohomologyTwo (ZMod n) A →+
      (A ⧸ (nsmulAddMonoidHom (α := A) n).range) :=
    QuotientAddGroup.lift (trivialCoboundary₁ToSymmCocycle (ZMod n) A).range
      ((QuotientAddGroup.mk' (nsmulAddMonoidHom (α := A) n).range).comp
        { toFun := fun f ↦ ∑ x : ZMod n, f.1.1 (1, x)
          map_zero' := by simp
          map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib] })
      fun f hf ↦ by
        rcases hf with ⟨h, hh⟩
        change QuotientAddGroup.mk (∑ x : ZMod n, f.1.1 (1, x)) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        have hval : ∀ x : ZMod n, f.1.1 (1, x) = h.1 x - h.1 (1 + x) + h.1 1 := fun x ↦ by
          simpa [trivialCoboundary₁ToSymm_apply] using
            (congrFun (congrArg Subtype.val (congrArg Subtype.val hh)) (1, x)).symm
        simp_rw [hval]
        have hshift : ∑ x : ZMod n, h.1 (1 + x) = ∑ x : ZMod n, h.1 x :=
          Fintype.sum_equiv (Equiv.addLeft (1 : ZMod n)) (fun x ↦ h.1 (1 + x)) (fun x ↦ h.1 x)
            fun _ ↦ rfl
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift,
          sub_self, zero_add, Finset.sum_const, Finset.card_univ, ZMod.card]
        exact ⟨h.1 1, rfl⟩
  { toFun := toFunHom
    invFun := QuotientAddGroup.lift (nsmulAddMonoidHom (α := A) n).range
      ((SymmTrivialCohomologyTwo.mk (ZMod n) A).comp (cyclicCarryCocycle n A))
      fun _ ⟨a, ha⟩ ↦ ha ▸ (SymmTrivialCohomologyTwo.mk_eq_zero_iff _).mpr
        (cyclicCarryCocycle_nsmul_mem_range a)
    left_inv := fun q ↦ by
      obtain ⟨f, rfl⟩ := SymmTrivialCohomologyTwo.mk_surjective (ZMod n) A q
      change SymmTrivialCohomologyTwo.mk (ZMod n) A
        (cyclicCarryCocycle n A (∑ x : ZMod n, f.1.1 (1, x))) =
        SymmTrivialCohomologyTwo.mk (ZMod n) A f
      rcases lt_or_ge n 2 with hn | hn
      · have hn1 : n = 1 := by have := NeZero.pos n; omega
        subst hn1
        rw [SymmTrivialCohomologyTwo.mk_eq_mk_iff]
        refine ⟨0, ?_⟩
        ext ⟨x, y⟩
        have hx : x = 0 := Subsingleton.elim x 0
        have hy : y = 0 := Subsingleton.elim y 0
        subst hx; subst hy
        simp [(f.1.2.1 0).1]
      · have h1val : (1 : ZMod n).val = 1 := by
          rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        set a : A := ∑ x : ZMod n, f.1.1 (1, x)
        let h : pointedOneCochains (ZMod n) A :=
          ⟨fun x ↦ -∑ k ∈ Finset.range x.val, f.1.1 (1, (k : ZMod n)), by
            rw [mem_pointedOneCochains_iff]; simp [ZMod.val_zero]⟩
        have hh1 : h.1 1 = 0 := by
          change -∑ k ∈ Finset.range (1 : ZMod n).val, f.1.1 (1, (k : ZMod n)) = 0
          rw [h1val, Finset.sum_range_one, Nat.cast_zero, (f.1.2.1 1).2, neg_zero]
        have ha_range : ∑ k ∈ Finset.range n, f.1.1 (1, (k : ZMod n)) = a :=
          (sum_zmod_eq_sum_range (fun x ↦ f.1.1 (1, x))).symm
        let d : pointedSymmTwoCocycles (ZMod n) A :=
          f - cyclicCarryCocycle n A a - trivialCoboundary₁ToSymmCocycle (ZMod n) A h
        have hd1 : ∀ x : ZMod n, d.1.1 (1, x) = 0 := fun x ↦ by
          change f.1.1 (1, x) - (if n ≤ (1 : ZMod n).val + x.val then a else 0) -
            (h.1 x - h.1 (1 + x) + h.1 1) = 0
          rw [h1val, hh1, add_zero]
          have hx := x.val_lt
          by_cases hlast : x.val + 1 < n
          · have h1x : (1 + x).val = x.val + 1 := by
              rw [zmod_val_add_eq_ite 1 x, h1val]
              simp only [show ¬ n ≤ 1 + x.val by omega, ↓reduceIte]; omega
            have hdiff : h.1 x - h.1 (1 + x) = f.1.1 (1, x) := by
              change (-∑ k ∈ Finset.range x.val, f.1.1 (1, (k : ZMod n))) -
                (-∑ k ∈ Finset.range (1 + x).val, f.1.1 (1, (k : ZMod n))) = f.1.1 (1, x)
              rw [h1x, Finset.sum_range_succ, ZMod.natCast_zmod_val]; abel
            rw [hdiff, ite_eq_right_iff.mpr fun h' ↦ by omega]; abel
          · have hxval : x.val = n - 1 := by omega
            have h1x : (1 + x).val = 0 := by
              rw [zmod_val_add_eq_ite 1 x, h1val, hxval]
              simp only [show n ≤ 1 + (n - 1) by omega, ↓reduceIte]; omega
            have hh1x : h.1 (1 + x) = 0 := by
              change -∑ k ∈ Finset.range (1 + x).val, f.1.1 (1, (k : ZMod n)) = 0
              rw [h1x]; simp
            have hr : Finset.range n = Finset.range (x.val + 1) :=
              congrArg Finset.range (by omega)
            have hsplit : a = (∑ k ∈ Finset.range x.val, f.1.1 (1, (k : ZMod n))) +
                f.1.1 (1, x) := by
              rw [← ha_range, hr, Finset.sum_range_succ, ZMod.natCast_zmod_val]
            have hhx : h.1 x = f.1.1 (1, x) - a := by
              change -∑ k ∈ Finset.range x.val, f.1.1 (1, (k : ZMod n)) = f.1.1 (1, x) - a
              rw [hsplit]; abel
            rw [hh1x, sub_zero, hhx, ite_eq_left_iff.mpr fun h' ↦ by omega]; abel
        have hd0 : d = 0 := pointedSymmTwoCocycles_zmod_eq_zero_of_one d hd1
        rw [SymmTrivialCohomologyTwo.mk_eq_mk_iff]
        refine ⟨-h, ?_⟩
        rw [map_neg]
        have hsub : f.1 - (cyclicCarryCocycle n A a).1 -
            trivialCoboundary₁ToSymm (ZMod n) A h = 0 := congrArg Subtype.val hd0
        apply sub_eq_zero.mp
        rw [show -trivialCoboundary₁ToSymm (ZMod n) A h - ((cyclicCarryCocycle n A a).1 - f.1) =
            f.1 - (cyclicCarryCocycle n A a).1 - trivialCoboundary₁ToSymm (ZMod n) A h by abel,
          hsub]
    right_inv := fun q ↦ by
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
      change QuotientAddGroup.mk (∑ x : ZMod n, (cyclicCarryCocycle n A a).1.1 (1, x)) =
        QuotientAddGroup.mk a
      rcases lt_or_ge n 2 with hn | hn
      · have hn1 : n = 1 := by have := NeZero.pos n; omega
        subst hn1
        rw [QuotientAddGroup.eq]
        exact ⟨-(∑ x : ZMod 1, (cyclicCarryCocycle 1 A a).1.1 (1, x)) + a, by simp⟩
      · have h1val : (1 : ZMod n).val = 1 := by
          rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hneg1 : (-1 : ZMod n).val = n - 1 := by
          rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne n) with ⟨k, rfl⟩
          exact ZMod.val_neg_one k
        have hterm : ∀ x : ZMod n,
            (cyclicCarryCocycle n A a).1.1 (1, x) = if x = -1 then a else 0 := fun x ↦ by
          rw [cyclicCarryCocycle_apply, h1val]
          have hx := x.val_lt
          have hiff : n ≤ 1 + x.val ↔ x = -1 := by
            constructor
            · intro hle
              apply ZMod.val_injective; rw [hneg1]; omega
            · rintro rfl; rw [hneg1]; omega
          simp only [hiff]
        simp_rw [hterm]
        simp
    map_add' := toFunHom.map_add' }

/-- For $n \neq 0$ and finite abelian $A$,
$|H^{2,\mathrm{sym}}(\mathbb{Z}/n\mathbb{Z}, A)| = |\mathrm{Hom}(\mathbb{Z}/n\mathbb{Z}, A)|$. -/
theorem natCard_symmTrivialCohomologyTwo_zmod_right (n : ℕ) [NeZero n] (A : Type*)
    [AddCommGroup A] [Finite A] :
    Nat.card (SymmTrivialCohomologyTwo (ZMod n) A) = Nat.card (ZMod n →+ A) := by
  let φ : A →+ A := nsmulAddMonoidHom n
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv] at h2
  have hq : Nat.card (A ⧸ φ.range) = Nat.card φ.ker := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := φ.range))
    rw [← h1, mul_comm, ← h2]
  have hker : φ.ker = AddSubgroup.torsionBy A (n : ℤ) := by ext a; simp [φ]
  rw [Nat.card_congr (symmTrivialCohomologyTwoZModEquiv n A).toEquiv, hq, hker,
    ← ZMod.natCard_addMonoidHom_eq_torsionBy]

end SymmTrivialCohomologyCyclic

private def addMonoidHomProdEquiv (G₁ G₂ A : Type*) [AddCommMonoid G₁] [AddCommMonoid G₂]
    [AddCommMonoid A] : (G₁ × G₂ →+ A) ≃+ (G₁ →+ A) × (G₂ →+ A) where
  toFun φ := (φ.comp (AddMonoidHom.inl G₁ G₂), φ.comp (AddMonoidHom.inr G₁ G₂))
  invFun p := p.1.coprod p.2
  left_inv _ := AddMonoidHom.ext fun ⟨_, _⟩ ↦ by simp
  right_inv _ := Prod.ext (AddMonoidHom.ext fun _ ↦ by simp) (AddMonoidHom.ext fun _ ↦ by simp)
  map_add' _ _ := Prod.ext (AddMonoidHom.ext fun _ ↦ rfl) (AddMonoidHom.ext fun _ ↦ rfl)

private def addMonoidHomCongrLeft {G₁ G₂ A : Type*} [AddCommMonoid G₁] [AddCommMonoid G₂]
    [AddCommMonoid A] (e : G₁ ≃+ G₂) : (G₁ →+ A) ≃+ (G₂ →+ A) where
  toFun φ := φ.comp e.symm.toAddMonoidHom
  invFun ψ := ψ.comp e.toAddMonoidHom
  left_inv _ := AddMonoidHom.ext fun x ↦ by simp
  right_inv _ := AddMonoidHom.ext fun x ↦ by simp
  map_add' _ _ := AddMonoidHom.ext fun _ ↦ rfl

private lemma natCard_symmTrivialCohomologyTwo_pi_zmod {k : ℕ} (d : Fin k → ℕ)
    [∀ i, NeZero (d i)] (A : Type*) [AddCommGroup A] [Finite A] :
    Nat.card (SymmTrivialCohomologyTwo (∀ i, ZMod (d i)) A) =
      Nat.card ((∀ i, ZMod (d i)) →+ A) := by
  induction k with
  | zero =>
    have hsub₁ : Subsingleton (SymmTrivialCohomologyTwo (∀ i : Fin 0, ZMod (d i)) A) := by
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨f, rfl⟩ := SymmTrivialCohomologyTwo.mk_surjective _ _ x
      obtain ⟨g, rfl⟩ := SymmTrivialCohomologyTwo.mk_surjective _ _ y
      rw [SymmTrivialCohomologyTwo.mk_eq_mk_iff]
      refine ⟨0, ?_⟩
      ext ⟨u, v⟩
      have hu : u = 0 := Subsingleton.elim u 0
      subst hu
      simp [(f.1.2.1 v).1, (g.1.2.1 v).1]
    have hsub₂ : Subsingleton ((∀ i : Fin 0, ZMod (d i)) →+ A) :=
      ⟨fun φ ψ ↦ AddMonoidHom.ext fun u ↦ by
        rw [Subsingleton.elim u 0, map_zero, map_zero]⟩
    rw [Nat.card_eq_one_iff_unique.mpr ⟨hsub₁, ⟨0⟩⟩, Nat.card_eq_one_iff_unique.mpr ⟨hsub₂, ⟨0⟩⟩]
  | succ k ih =>
    let T := ∀ j : Fin k, ZMod (d j.succ)
    let e : (∀ i : Fin (k + 1), ZMod (d i)) ≃+ ZMod (d 0) × T :=
      { toFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    rw [Nat.card_congr (symmTrivialCohomologyTwoCongr e).toEquiv,
      Nat.card_congr (symmTrivialCohomologyTwoProdEquiv (ZMod (d 0)) T A).toEquiv,
      Nat.card_prod, natCard_symmTrivialCohomologyTwo_zmod_right (d 0) A,
      ih (fun j ↦ d j.succ), ← Nat.card_prod,
      ← Nat.card_congr (addMonoidHomProdEquiv (ZMod (d 0)) T A).toEquiv,
      ← Nat.card_congr (addMonoidHomCongrLeft e).toEquiv]

/-- Exact cardinality of symmetric trivial-action $2$-cohomology for finite abelian groups:
$|H^{2,\mathrm{sym}}(G, A)| = |\mathrm{Hom}(G, A)|$. -/
theorem natCard_symmTrivialCohomologyTwo (G A : Type*) [AddCommGroup G] [AddCommGroup A]
    [Finite G] [Finite A] :
    Nat.card (SymmTrivialCohomologyTwo G A) = Nat.card (G →+ A) := by
  obtain ⟨ι, hι, n, hn, ⟨e₁⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let efin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let d : Fin (Fintype.card ι) → ℕ := fun i ↦ n (efin.symm i)
  have : ∀ i, NeZero (d i) := fun i ↦ ⟨by have := hn (efin.symm i); dsimp only [d]; omega⟩
  let e₂ : (∀ i : ι, ZMod (n i)) ≃+ ∀ j : Fin (Fintype.card ι), ZMod (d j) :=
    { toEquiv := Equiv.piCongrLeft' (fun i ↦ ZMod (n i)) efin
      map_add' := fun _ _ ↦ rfl }
  let e : G ≃+ ∀ j : Fin (Fintype.card ι), ZMod (d j) :=
    (e₁.trans (DirectSum.addEquivProd (fun i ↦ ZMod (n i)))).trans e₂
  rw [Nat.card_congr (symmTrivialCohomologyTwoCongr e).toEquiv,
    natCard_symmTrivialCohomologyTwo_pi_zmod d A,
    ← Nat.card_congr (addMonoidHomCongrLeft e).toEquiv]

/-- For $n, m \neq 0$, $|\mathrm{im}(\delta_1^{\mathrm{sym}})| = m^{n-1} / \gcd(n, m)$ on
$(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/m\mathbb{Z})$. -/
theorem natCard_range_trivialCoboundary₁ToSymm_zmod (n m : ℕ) [NeZero n] [NeZero m] :
    Nat.card (trivialCoboundary₁ToSymm (ZMod n) (ZMod m)).range = m ^ (n - 1) / Nat.gcd n m := by
  have h := natCard_range_trivialCoboundary₁ToSymm_mul_natCard_hom (ZMod n) (ZMod m)
  rw [ZMod.natCard_addMonoidHom, Nat.card_zmod, Nat.card_zmod] at h
  exact Nat.eq_div_of_mul_eq_left (Nat.gcd_pos_of_pos_left m (NeZero.pos n)).ne' h

/-- For $n, m \neq 0$,
$|H^{2,\mathrm{sym}}(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/m\mathbb{Z})| = \gcd(n, m)$. -/
theorem natCard_symmTrivialCohomologyTwo_zmod (n m : ℕ) [NeZero n] [NeZero m] :
    Nat.card (SymmTrivialCohomologyTwo (ZMod n) (ZMod m)) = Nat.gcd n m := by
  rw [natCard_symmTrivialCohomologyTwo, ZMod.natCard_addMonoidHom]

/-! ### 5. Positive and negative nontrivial witnesses -/

section Witnesses

/-- Concrete evaluation: $|H^{2,\mathrm{sym}}(\mathbb{Z}/4\mathbb{Z}, \mathbb{Z}/2\mathbb{Z})| =
2$. -/
theorem natCard_symmTrivialCohomologyTwo_zmod_four_two :
    Nat.card (SymmTrivialCohomologyTwo (ZMod 4) (ZMod 2)) = 2 := by
  rw [natCard_symmTrivialCohomologyTwo_zmod]; decide

/-- The cohomology group `SymmTrivialCohomologyTwo (ZMod 4) (ZMod 2)` is nontrivial. -/
theorem nontrivial_symmTrivialCohomologyTwo_zmod_four_two :
    Nontrivial (SymmTrivialCohomologyTwo (ZMod 4) (ZMod 2)) := by
  rw [← Finite.one_lt_card_iff_nontrivial, natCard_symmTrivialCohomologyTwo_zmod_four_two]; decide

/-- Some pointed symmetric $2$-cochain (in fact a $2$-cocycle) on
$(\mathbb{Z}/4\mathbb{Z}, \mathbb{Z}/2\mathbb{Z})$ lies outside
$\mathrm{im}(\delta_1^{\mathrm{sym}})$. -/
theorem exists_pointedSymmTwoCochain_not_mem_range_trivialCoboundary₁ToSymm :
    ∃ f : pointedSymmTwoCochains (ZMod 4) (ZMod 2),
      f ∉ (trivialCoboundary₁ToSymm (ZMod 4) (ZMod 2)).range := by
  have := nontrivial_symmTrivialCohomologyTwo_zmod_four_two
  obtain ⟨q, hq⟩ := exists_ne (0 : SymmTrivialCohomologyTwo (ZMod 4) (ZMod 2))
  obtain ⟨f, rfl⟩ := SymmTrivialCohomologyTwo.mk_surjective (ZMod 4) (ZMod 2) q
  exact ⟨f.1, by simpa [SymmTrivialCohomologyTwo.mk_eq_zero_iff] using hq⟩

/-- Separation witness: on $(\mathbb{Z}/3\mathbb{Z}, \mathbb{Z}/3\mathbb{Z})$, some pointed
symmetric $2$-cochain fails the $2$-cocycle condition. -/
theorem exists_pointedSymmTwoCochain_not_mem_pointedSymmTwoCocycles :
    ∃ f : pointedSymmTwoCochains (ZMod 3) (ZMod 3),
      f ∉ pointedSymmTwoCocycles (ZMod 3) (ZMod 3) := by
  let f : pointedSymmTwoCochains (ZMod 3) (ZMod 3) :=
    ⟨fun p ↦ if p.1 = 1 ∧ p.2 = 1 then 1 else 0, by
      rw [mem_pointedSymmTwoCochains_iff]
      refine ⟨fun x ↦ ⟨by simp [show (0 : ZMod 3) ≠ 1 by decide],
        by simp [show (0 : ZMod 3) ≠ 1 by decide]⟩, fun _ _ ↦ by simp [and_comm]⟩⟩
  refine ⟨f, fun hf ↦ ?_⟩
  have hc := (mem_pointedSymmTwoCocycles_iff.mp hf) 1 1 2
  have h12 : (1 : ZMod 3) + 1 = 2 := by decide
  have h21 : (1 : ZMod 3) + 2 = 0 := by decide
  have hne21 : (2 : ZMod 3) ≠ 1 := by decide
  have hne01 : (0 : ZMod 3) ≠ 1 := by decide
  change (if (1 : ZMod 3) = 1 ∧ (2 : ZMod 3) = 1 then (1 : ZMod 3) else 0) -
      (if (1 : ZMod 3) + 1 = 1 ∧ (2 : ZMod 3) = 1 then 1 else 0) +
      (if (1 : ZMod 3) = 1 ∧ (1 : ZMod 3) + 2 = 1 then 1 else 0) -
      (if (1 : ZMod 3) = 1 ∧ (1 : ZMod 3) = 1 then 1 else 0) = 0 at hc
  simp [h12, h21, hne21, hne01] at hc

/-- Non-tautology witness: on $\mathbb{Z}/3\mathbb{Z}$, the constant-$1$ map is not pointed. -/
theorem exists_not_mem_pointedOneCochains :
    ∃ h : ZMod 3 → ZMod 3, h ∉ pointedOneCochains (ZMod 3) (ZMod 3) := ⟨fun _ ↦ 1, by simp⟩

/-- Separation witness: on $\mathbb{Z}/3\mathbb{Z}$, some pointed $2$-cochain is not symmetric. -/
theorem exists_pointedTwoCochain_not_mem_pointedSymmTwoCochains :
    ∃ f : ZMod 3 × ZMod 3 → ZMod 3,
      f ∈ pointedTwoCochains (ZMod 3) (ZMod 3) ∧
        f ∉ pointedSymmTwoCochains (ZMod 3) (ZMod 3) := by
  refine ⟨fun p ↦ if p.1 = 1 ∧ p.2 = 2 then 1 else 0,
    fun x ↦ ⟨by simp, by simp [show (0 : ZMod 3) ≠ 2 by decide]⟩, fun hf ↦ ?_⟩
  have hsym := hf.2 1 2; simp [show (2 : ZMod 3) ≠ 1 by decide] at hsym

end Witnesses

end AddGroup
