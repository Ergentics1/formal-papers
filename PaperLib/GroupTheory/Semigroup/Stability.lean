module

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.GroupTheory.Semigroup.Monogenic
public import PaperLib.GroupTheory.Semigroup.StrongSemilattice

/-!
# Green's Theorem on Maximal Subgroups, Stability, Unions of Groups, and Clifford Semigroups

Green's translation lemma, Green's $\mathcal{H}$-class subgroup theorem, $\mathcal{D}$-class
conjugation of maximal subgroups, subgroup elements and unions of groups, Clifford semigroups and
Howie's structure theorem via `Semigroup.StrongSemilattice`, and stability of periodic and finite
semigroups ($\mathcal{D} = \mathcal{J}$).

## Main declarations

- `greenLClass`, `greenRClass`, `greenHClass`, `greenDClass`, `greenJClass`, `greenLClassEquiv`,
  `greenHClassEquivOfRightMul`, `greenRClassEquiv`, `greenHClassEquivOfLeftMul`.
- `isSubgroupSet_greenHClass_tfae`, `isSubgroupSet_greenHClass_iff_mul_self_eq`,
  `subset_greenHClass_of_isSubgroupSet`, `greenHClassGroup`, `IdempotentPoset.MaximalSubgroup`,
  `IdempotentPoset.maximalSubgroupConjEquiv`,
  `IdempotentPoset.exists_mulEquiv_maximalSubgroup_of_greenD`.
- `MemSubgroup`, `memSubgroup_iff_isSubgroupSet_greenHClass`,
  `memSubgroup_iff_exists_idempotent_greenH`, `IsUnionOfGroups`, `IsCliffordSemigroup`,
  `isCliffordSemigroup_tfae`, `IsCliffordSemigroup.mulEquivStrongSemilattice`,
  `StrongSemilattice.isCliffordSemigroup_of_group`.
- `isStable_of_isPeriodic`, `isStable_of_finite`, `IsStable.greenD_iff_greenJ`,
  `IsStable.greenD_eq_greenJ`, `IsStable.greenH_mul_self`, `isSubgroupSet_greenHClass_of_finite`,
  `memSubgroup_of_finite_of_greenJ_mul_self`, `IsPeriodic.isAperiodic_iff_isCombinatorial`,
  `InverseSemigroup.subsingleton_idempotents_of_isCompletelySimple`.
-/

@[expose] public section
namespace Semigroup
/-! ### 1. Green Classes and Green's Translation Lemma -/
section GreenClassesAndLemma
variable {S : Type*} [Semigroup S]
/-- Green's $\mathcal{L}$-class $L_a = \{x \in S \mid x \mathrel{\mathcal{L}} a\}$. -/
def greenLClass (a : S) : Set S := {x | GreenL x a}

lemma greenLClass_def (a : S) : greenLClass a = {x | GreenL x a} := rfl

@[simp, grind =] theorem mem_greenLClass_iff {a x : S} : x ∈ greenLClass a ↔ GreenL x a := Iff.rfl

/-- Green's $\mathcal{R}$-class $R_a = \{x \in S \mid x \mathrel{\mathcal{R}} a\}$. -/
def greenRClass (a : S) : Set S := {x | GreenR x a}

lemma greenRClass_def (a : S) : greenRClass a = {x | GreenR x a} := rfl

@[simp, grind =] theorem mem_greenRClass_iff {a x : S} : x ∈ greenRClass a ↔ GreenR x a := Iff.rfl

/-- Green's $\mathcal{H}$-class $H_a = \{x \in S \mid x \mathrel{\mathcal{H}} a\}$. -/
def greenHClass (a : S) : Set S := {x | GreenH x a}

lemma greenHClass_def (a : S) : greenHClass a = {x | GreenH x a} := rfl

@[simp, grind =] theorem mem_greenHClass_iff {a x : S} : x ∈ greenHClass a ↔ GreenH x a := Iff.rfl

/-- Green's $\mathcal{D}$-class $D_a = \{x \in S \mid x \mathrel{\mathcal{D}} a\}$. -/
def greenDClass (a : S) : Set S := {x | GreenD x a}

lemma greenDClass_def (a : S) : greenDClass a = {x | GreenD x a} := rfl

@[simp, grind =] theorem mem_greenDClass_iff {a x : S} : x ∈ greenDClass a ↔ GreenD x a := Iff.rfl

/-- Green's $\mathcal{J}$-class $J_a = \{x \in S \mid x \mathrel{\mathcal{J}} a\}$. -/
def greenJClass (a : S) : Set S := {x | GreenJ x a}

lemma greenJClass_def (a : S) : greenJClass a = {x | GreenJ x a} := rfl

@[simp, grind =] theorem mem_greenJClass_iff {a x : S} : x ∈ greenJClass a ↔ GreenJ x a := Iff.rfl

/-- Every element belongs to its own $\mathcal{H}$-class. -/
theorem mem_greenHClass_self (a : S) : a ∈ greenHClass a := GreenH.refl a

/-- Equal $\mathcal{H}$-classes for $\mathcal{H}$-related elements. -/
theorem greenHClass_eq_of_greenH {a b : S} (h : GreenH a b) : greenHClass a = greenHClass b :=
  Set.ext fun _ ↦ ⟨fun hx ↦ hx.trans h, fun hx ↦ hx.trans h.symm⟩

/-- Right action of `WithOne S` on `S`. -/
def mulWithOneRight (x : S) (u : WithOne S) : S := WithOne.recOneCoe x (fun s ↦ x * s) u

@[simp, grind =] theorem coe_mulWithOneRight (x : S) (u : WithOne S) :
    WithOne.coe (mulWithOneRight x u) = WithOne.coe x * u :=
  WithOne.cases_on u (mul_one _).symm fun s ↦ (WithOne.coe_mul x s).symm

/-- Left action of `WithOne S` on `S`. -/
def mulWithOneLeft (u : WithOne S) (x : S) : S := WithOne.recOneCoe x (fun s ↦ s * x) u

@[simp, grind =] theorem coe_mulWithOneLeft (u : WithOne S) (x : S) :
    WithOne.coe (mulWithOneLeft u x) = u * WithOne.coe x :=
  WithOne.cases_on u (one_mul _).symm fun s ↦ (WithOne.coe_mul s x).symm

/-- **Green's Lemma (right translation on $\mathcal{L}$-classes)**: bijection $L_a \simeq L_b$. -/
def greenLClassEquiv {a b : S} {u v : WithOne S}
    (hu : WithOne.coe a * u = WithOne.coe b) (hv : WithOne.coe b * v = WithOne.coe a) :
    greenLClass a ≃ greenLClass b :=
  have hL : ∀ {a' b' x : S} {u' : WithOne S}, GreenL x a' →
      WithOne.coe a' * u' = WithOne.coe b' → GreenL (mulWithOneRight x u') b' := fun hx hu' ↦
    ⟨let ⟨s, hs⟩ := hx.1; ⟨s, by rw [coe_mulWithOneRight, ← hs, mul_assoc, hu']⟩,
      let ⟨t, ht⟩ := hx.2; ⟨t, by rw [← hu', ← ht, mul_assoc, coe_mulWithOneRight]⟩⟩
  have hC : ∀ {a' b' x : S} {u' v' : WithOne S}, GreenL x a' →
      WithOne.coe a' * u' = WithOne.coe b' → WithOne.coe b' * v' = WithOne.coe a' →
      mulWithOneRight (mulWithOneRight x u') v' = x := fun hx hu' hv' ↦ let ⟨s, hs⟩ := hx.1
    WithOne.coe_inj.mp (by
      rw [coe_mulWithOneRight, coe_mulWithOneRight, ← hs, mul_assoc s, mul_assoc s, hu', hv', hs])
  ⟨fun x ↦ ⟨mulWithOneRight x.1 u, hL x.2 hu⟩, fun y ↦ ⟨mulWithOneRight y.1 v, hL y.2 hv⟩,
    fun x ↦ Subtype.ext (hC x.2 hu hv), fun y ↦ Subtype.ext (hC y.2 hv hu)⟩

@[simp, grind =] theorem coe_greenLClassEquiv {a b : S} {u v : WithOne S}
    (hu : WithOne.coe a * u = WithOne.coe b) (hv : WithOne.coe b * v = WithOne.coe a)
    (x : greenLClass a) : (greenLClassEquiv hu hv x : S) = mulWithOneRight x.1 u := rfl

/-- `Semigroup.greenLClassEquiv` preserves Green's $\mathcal{R}$-relation. -/
theorem greenR_greenLClassEquiv {a b : S} {u v : WithOne S}
    (hu : WithOne.coe a * u = WithOne.coe b) (hv : WithOne.coe b * v = WithOne.coe a)
    (x : greenLClass a) : GreenR x.1 (greenLClassEquiv hu hv x).1 :=
  ⟨⟨v, (coe_mulWithOneRight _ v).symm.trans (congrArg (WithOne.coe ∘ Subtype.val)
      ((greenLClassEquiv hu hv).left_inv x))⟩, ⟨u, (coe_mulWithOneRight x.1 u).symm⟩⟩

/-- **Green's Lemma (right translation on $\mathcal{H}$-classes)**: bijection $H_a \simeq H_b$. -/
def greenHClassEquivOfRightMul {a b : S} {u v : WithOne S}
    (hu : WithOne.coe a * u = WithOne.coe b) (hv : WithOne.coe b * v = WithOne.coe a) :
    greenHClass a ≃ greenHClass b :=
  let e := greenLClassEquiv hu hv
  ⟨fun x ↦ ⟨(e ⟨x.1, x.2.greenL⟩).1, (e ⟨x.1, x.2.greenL⟩).2,
      (greenR_greenLClassEquiv hu hv ⟨x.1, x.2.greenL⟩).symm.trans
        (x.2.greenR.trans ⟨⟨v, hv⟩, ⟨u, hu⟩⟩)⟩,
    fun y ↦ ⟨(e.symm ⟨y.1, y.2.greenL⟩).1, (e.symm ⟨y.1, y.2.greenL⟩).2,
      (greenR_greenLClassEquiv hv hu ⟨y.1, y.2.greenL⟩).symm.trans
        (y.2.greenR.trans ⟨⟨u, hu⟩, ⟨v, hv⟩⟩)⟩,
    fun x ↦ Subtype.ext (show (e.symm (e ⟨x.1, x.2.greenL⟩)).1 = x.1 from
      congrArg Subtype.val (e.left_inv ⟨x.1, x.2.greenL⟩)),
    fun y ↦ Subtype.ext (show (e (e.symm ⟨y.1, y.2.greenL⟩)).1 = y.1 from
      congrArg Subtype.val (e.right_inv ⟨y.1, y.2.greenL⟩))⟩

@[simp, grind =] theorem coe_greenHClassEquivOfRightMul {a b : S} {u v : WithOne S}
    (hu : WithOne.coe a * u = WithOne.coe b) (hv : WithOne.coe b * v = WithOne.coe a)
    (x : greenHClass a) : (greenHClassEquivOfRightMul hu hv x : S) = mulWithOneRight x.1 u := rfl

/-- **Green's Lemma (left translation on $\mathcal{R}$-classes)**: bijection $R_a \simeq R_b$. -/
def greenRClassEquiv {a b : S} {p q : WithOne S}
    (hp : p * WithOne.coe a = WithOne.coe b) (hq : q * WithOne.coe b = WithOne.coe a) :
    greenRClass a ≃ greenRClass b :=
  have hR : ∀ {a' b' x : S} {p' : WithOne S}, GreenR x a' →
      p' * WithOne.coe a' = WithOne.coe b' → GreenR (mulWithOneLeft p' x) b' := fun hx hp' ↦
    ⟨let ⟨s, hs⟩ := hx.1; ⟨s, by rw [coe_mulWithOneLeft, ← hs, ← mul_assoc, hp']⟩,
      let ⟨t, ht⟩ := hx.2; ⟨t, by rw [← hp', ← ht, ← mul_assoc, coe_mulWithOneLeft]⟩⟩
  have hC : ∀ {a' b' x : S} {p' q' : WithOne S}, GreenR x a' →
      p' * WithOne.coe a' = WithOne.coe b' → q' * WithOne.coe b' = WithOne.coe a' →
      mulWithOneLeft q' (mulWithOneLeft p' x) = x := fun {_ _ _ p' q'} hx hp' hq' ↦
    let ⟨s, hs⟩ := hx.1; WithOne.coe_inj.mp (by
      rw [coe_mulWithOneLeft, coe_mulWithOneLeft, ← hs, ← mul_assoc p', ← mul_assoc q', hp', hq',
        hs])
  ⟨fun x ↦ ⟨mulWithOneLeft p x.1, hR x.2 hp⟩, fun y ↦ ⟨mulWithOneLeft q y.1, hR y.2 hq⟩,
    fun x ↦ Subtype.ext (hC x.2 hp hq), fun y ↦ Subtype.ext (hC y.2 hq hp)⟩

@[simp, grind =] theorem coe_greenRClassEquiv {a b : S} {p q : WithOne S}
    (hp : p * WithOne.coe a = WithOne.coe b) (hq : q * WithOne.coe b = WithOne.coe a)
    (x : greenRClass a) : (greenRClassEquiv hp hq x : S) = mulWithOneLeft p x.1 := rfl

/-- `Semigroup.greenRClassEquiv` preserves Green's $\mathcal{L}$-relation. -/
theorem greenL_greenRClassEquiv {a b : S} {p q : WithOne S}
    (hp : p * WithOne.coe a = WithOne.coe b) (hq : q * WithOne.coe b = WithOne.coe a)
    (x : greenRClass a) : GreenL x.1 (greenRClassEquiv hp hq x).1 :=
  ⟨⟨q, (coe_mulWithOneLeft q _).symm.trans (congrArg (WithOne.coe ∘ Subtype.val)
      ((greenRClassEquiv hp hq).left_inv x))⟩, ⟨p, (coe_mulWithOneLeft p x.1).symm⟩⟩

/-- **Green's Lemma (left translation on $\mathcal{H}$-classes)**: bijection $H_a \simeq H_b$. -/
def greenHClassEquivOfLeftMul {a b : S} {p q : WithOne S}
    (hp : p * WithOne.coe a = WithOne.coe b) (hq : q * WithOne.coe b = WithOne.coe a) :
    greenHClass a ≃ greenHClass b :=
  let e := greenRClassEquiv hp hq
  ⟨fun x ↦ ⟨(e ⟨x.1, x.2.greenR⟩).1,
      (greenL_greenRClassEquiv hp hq ⟨x.1, x.2.greenR⟩).symm.trans
        (x.2.greenL.trans ⟨⟨q, hq⟩, ⟨p, hp⟩⟩), (e ⟨x.1, x.2.greenR⟩).2⟩,
    fun y ↦ ⟨(e.symm ⟨y.1, y.2.greenR⟩).1,
      (greenL_greenRClassEquiv hq hp ⟨y.1, y.2.greenR⟩).symm.trans
        (y.2.greenL.trans ⟨⟨p, hp⟩, ⟨q, hq⟩⟩), (e.symm ⟨y.1, y.2.greenR⟩).2⟩,
    fun x ↦ Subtype.ext (show (e.symm (e ⟨x.1, x.2.greenR⟩)).1 = x.1 from
      congrArg Subtype.val (e.left_inv ⟨x.1, x.2.greenR⟩)),
    fun y ↦ Subtype.ext (show (e (e.symm ⟨y.1, y.2.greenR⟩)).1 = y.1 from
      congrArg Subtype.val (e.right_inv ⟨y.1, y.2.greenR⟩))⟩

@[simp, grind =] theorem coe_greenHClassEquivOfLeftMul {a b : S} {p q : WithOne S}
    (hp : p * WithOne.coe a = WithOne.coe b) (hq : q * WithOne.coe b = WithOne.coe a)
    (x : greenHClass a) : (greenHClassEquivOfLeftMul hp hq x : S) = mulWithOneLeft p x.1 := rfl
end GreenClassesAndLemma

/-! ### 2. Green's $\mathcal{H}$-Class Subgroup Theorem and $\mathcal{D}$-Class Conjugation -/
section GreenHClassSubgroupTheorem
variable {S : Type*} [Semigroup S]
private lemma exists_idempotent_of_mul_mem_greenHClass {a x y : S}
    (hx : x ∈ greenHClass a) (hy : y ∈ greenHClass a) (hxy : x * y ∈ greenHClass a) :
    ∃ e ∈ greenHClass a, IsIdempotentElem e := by
  obtain ⟨v, hv⟩ := (hx.greenR.trans hxy.greenR.symm).1
  let ρ := greenHClassEquivOfRightMul (a := x) (b := x * y) (WithOne.coe_mul x y).symm hv
  have hHa := greenHClass_eq_of_greenH hx
  have hy_in : y ∈ greenHClass (x * y) := (greenHClass_eq_of_greenH hxy).symm ▸ hy
  let eSub : greenHClass x := ρ.symm ⟨y, hy_in⟩
  have hey : eSub.1 * y = y := congrArg Subtype.val (ρ.apply_symm_apply ⟨y, hy_in⟩)
  have he_mem : eSub.1 ∈ greenHClass a := hHa ▸ eSub.2
  obtain ⟨q, hq⟩ := (hey.symm ▸ GreenL.refl y : GreenL y (eSub.1 * y)).1
  let lMap := greenHClassEquivOfLeftMul (a := y) (b := eSub.1 * y) (WithOne.coe_mul _ y).symm hq
  have he2_mem : eSub.1 * eSub.1 ∈ greenHClass x := by
    have hmem : eSub.1 * eSub.1 ∈ greenHClass (eSub.1 * y) :=
      (lMap ⟨eSub.1, (greenHClass_eq_of_greenH hy).symm ▸ he_mem⟩).2
    rwa [hey, greenHClass_eq_of_greenH hy, ← hHa] at hmem
  exact ⟨eSub.1, he_mem, congrArg Subtype.val <| ρ.injective (show ρ ⟨_, he2_mem⟩ = ρ eSub from
    Subtype.ext (by change (eSub.1 * eSub.1) * y = eSub.1 * y; rw [mul_assoc, hey, hey]))⟩

/-- If $e$ is idempotent, then its $\mathcal{H}$-class $H_e$ is a subgroup set. -/
theorem isSubgroupSet_greenHClass_of_isIdempotentElem {e : S} (he : IsIdempotentElem e) :
    IsSubgroupSet (greenHClass e) := by
  have hid : ∀ g ∈ greenHClass e, e * g = g ∧ g * e = g := fun g hg ↦
    ⟨he.mul_eq_right_of_greenRLE hg.greenR.1, he.mul_eq_left_of_greenLLE hg.greenL.1⟩
  have hmul : ∀ x ∈ greenHClass e, ∀ y ∈ greenHClass e, x * y ∈ greenHClass e := fun x hx y hy ↦
    ⟨(by simpa only [(hid y hy).1] using hx.greenL.mul_right y : GreenL (x * y) y).trans hy.greenL,
      (by simpa only [(hid x hx).2] using hy.greenR.mul_left x : GreenR (x * y) x).trans hx.greenR⟩
  refine ⟨e, mem_greenHClass_self e, he, hid, hmul, fun g hg ↦ ?_⟩
  obtain ⟨v, hv⟩ := hg.greenR.2; obtain ⟨q, hq⟩ := hg.greenL.2
  let ρ := greenHClassEquivOfRightMul (a := e) (b := g)
    (by rw [← WithOne.coe_mul, (hid g hg).1]) hv
  let lMap := greenHClassEquivOfLeftMul (a := e) (b := g)
    (by rw [← WithOne.coe_mul, (hid g hg).2]) hq
  let ySub := ρ.symm ⟨e, hg.symm⟩; let zSub := lMap.symm ⟨e, hg.symm⟩
  have hyg : ySub.1 * g = e := congrArg Subtype.val (ρ.apply_symm_apply ⟨e, hg.symm⟩)
  have hgz : g * zSub.1 = e := congrArg Subtype.val (lMap.apply_symm_apply ⟨e, hg.symm⟩)
  have hyz : ySub.1 = zSub.1 := by
    calc ySub.1 = ySub.1 * (g * zSub.1) := by rw [hgz, (hid ySub.1 ySub.2).2]
      _ = zSub.1 := by rw [← mul_assoc, hyg, (hid zSub.1 zSub.2).1]
  exact ⟨ySub.1, ySub.2, hyz ▸ hgz, hyg⟩

/-- **Green's $\mathcal{H}$-class subgroup theorem**: four-way TFAE for $H_a$. -/
theorem isSubgroupSet_greenHClass_tfae (a : S) :
    List.TFAE
      [∃ e ∈ greenHClass a, IsIdempotentElem e,
        ∃ x ∈ greenHClass a, ∃ y ∈ greenHClass a, x * y ∈ greenHClass a,
        a * a ∈ greenHClass a, IsSubgroupSet (greenHClass a)] := by
  tfae_have 4 → 3 := fun ⟨_, _, _, _, hm, _⟩ ↦
    hm a (mem_greenHClass_self a) a (mem_greenHClass_self a)
  tfae_have 3 → 2 := fun h3 ↦ ⟨a, mem_greenHClass_self a, a, mem_greenHClass_self a, h3⟩
  tfae_have 2 → 1 := fun ⟨_, hx, _, hy, hxy⟩ ↦ exists_idempotent_of_mul_mem_greenHClass hx hy hxy
  tfae_have 1 → 4 := fun ⟨e, he, he_idem⟩ ↦
    greenHClass_eq_of_greenH he ▸ isSubgroupSet_greenHClass_of_isIdempotentElem he_idem
  tfae_finish

/-- Characterization of group $\mathcal{H}$-classes by $H_a^2 = H_a$. -/
theorem isSubgroupSet_greenHClass_iff_mul_self_eq (a : S) :
    IsSubgroupSet (greenHClass a) ↔
      {z | ∃ x ∈ greenHClass a, ∃ y ∈ greenHClass a, x * y = z} = greenHClass a := by
  refine ⟨fun ⟨e, he, _, hid, hmul, _⟩ ↦ Set.ext fun z ↦
    ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ hxy ▸ hmul x hx y hy, fun hz ↦ ⟨e, he, z, hz, (hid z hz).1⟩⟩,
    fun hEq ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hEq.symm ▸ mem_greenHClass_self a
  have hiff : (∃ x ∈ greenHClass a, ∃ y ∈ greenHClass a, x * y ∈ greenHClass a) ↔
      IsSubgroupSet (greenHClass a) := (isSubgroupSet_greenHClass_tfae a).out 2 4
  exact hiff.mp ⟨x, hx, y, hy, hxy.symm ▸ mem_greenHClass_self a⟩

/-- Unique idempotent in $H_e$ when $e$ is idempotent. -/
theorem eq_of_mem_greenHClass_of_isIdempotentElem {e f : S} (he : IsIdempotentElem e)
    (hf_mem : f ∈ greenHClass e) (hf : IsIdempotentElem f) : f = e :=
  (he.mul_eq_right_of_greenRLE hf_mem.greenR.1).symm.trans
    (hf.mul_eq_left_of_greenLLE hf_mem.greenL.2)

/-- Maximality of $H_e$: every subgroup subset $G$ with identity $e$ satisfies $G \subseteq H_e$. -/
theorem subset_greenHClass_of_isSubgroupSet {G : Set S} {e : S}
    (hid : ∀ g ∈ G, e * g = g ∧ g * e = g)
    (hinv : ∀ g ∈ G, ∃ h ∈ G, g * h = e ∧ h * g = e) : G ⊆ greenHClass e := fun g hg ↦
  let ⟨h, _, hgh, hhg⟩ := hinv g hg
  ⟨⟨⟨g, by rw [← WithOne.coe_mul, (hid g hg).2]⟩, ⟨h, by rw [← WithOne.coe_mul, hhg]⟩⟩,
    ⟨⟨g, by rw [← WithOne.coe_mul, (hid g hg).1]⟩, ⟨h, by rw [← WithOne.coe_mul, hgh]⟩⟩⟩

/-- Maximality for group homomorphisms: any `f : K →ₙ* S` from a group `K` maps into $H_{f(1)}$. -/
theorem range_subset_greenHClass_map_one {K : Type*} [Group K] (f : K →ₙ* S) :
    Set.range f ⊆ greenHClass (f 1) := by
  rintro _ ⟨k, rfl⟩
  exact ⟨⟨⟨f k, by rw [← WithOne.coe_mul, ← map_mul, mul_one]⟩,
      ⟨f k⁻¹, by rw [← WithOne.coe_mul, ← map_mul, inv_mul_cancel]⟩⟩,
    ⟨⟨f k, by rw [← WithOne.coe_mul, ← map_mul, one_mul]⟩,
      ⟨f k⁻¹, by rw [← WithOne.coe_mul, ← map_mul, mul_inv_cancel]⟩⟩⟩

/-- Induced `Group` structure on `greenHClass e` for an idempotent $e \in S$. -/
@[instance_reducible]
noncomputable def greenHClassGroup {e : S} (he : IsIdempotentElem e) : Group (greenHClass e) :=
  let hG := isSubgroupSet_greenHClass_of_isIdempotentElem he
  have hmul : ∀ x ∈ greenHClass e, ∀ y ∈ greenHClass e, x * y ∈ greenHClass e :=
    let ⟨_, _, _, _, hm, _⟩ := hG; hm
  have hinv : ∀ g ∈ greenHClass e, ∃ h ∈ greenHClass e, g * h = e ∧ h * g = e :=
    let ⟨_, he', he'_idem, _, _, hinv'⟩ := hG
    eq_of_mem_greenHClass_of_isIdempotentElem he he' he'_idem ▸ hinv'
  { mul := fun x y ↦ ⟨x.1 * y.1, hmul x.1 x.2 y.1 y.2⟩
    mul_assoc := fun x y z ↦ Subtype.ext (mul_assoc x.1 y.1 z.1)
    one := ⟨e, mem_greenHClass_self e⟩
    one_mul := fun x ↦ Subtype.ext (he.mul_eq_right_of_greenRLE x.2.greenR.1)
    mul_one := fun x ↦ Subtype.ext (he.mul_eq_left_of_greenLLE x.2.greenL.1)
    inv := fun x ↦ ⟨Classical.choose (hinv x.1 x.2), (Classical.choose_spec (hinv x.1 x.2)).1⟩
    inv_mul_cancel := fun x ↦ Subtype.ext (Classical.choose_spec (hinv x.1 x.2)).2.2 }
namespace IdempotentPoset
/-- Bundled maximal subgroup $H_e$ at an idempotent `e : IdempotentPoset S`. -/
@[ext] structure MaximalSubgroup (e : IdempotentPoset S) where
  /-- The underlying element of $S$. -/
  val : S
  /-- Membership witness $x \in H_e$. -/
  mem : val ∈ greenHClass e.val

/-- Canonical `Group` instance on `IdempotentPoset.MaximalSubgroup e`. -/
noncomputable instance instGroupMaximalSubgroup (e : IdempotentPoset S) :
    Group (MaximalSubgroup e) :=
  let g := greenHClassGroup e.isIdempotent
  { mul := fun x y ↦ ⟨(g.mul ⟨x.val, x.mem⟩ ⟨y.val, y.mem⟩).1,
      (g.mul ⟨x.val, x.mem⟩ ⟨y.val, y.mem⟩).2⟩
    mul_assoc := fun x y z ↦ MaximalSubgroup.ext (mul_assoc x.val y.val z.val)
    one := ⟨e.val, mem_greenHClass_self e.val⟩
    one_mul := fun x ↦ MaximalSubgroup.ext (e.isIdempotent.mul_eq_right_of_greenRLE x.mem.greenR.1)
    mul_one := fun x ↦ MaximalSubgroup.ext (e.isIdempotent.mul_eq_left_of_greenLLE x.mem.greenL.1)
    inv := fun x ↦ ⟨(g.inv ⟨x.val, x.mem⟩).1, (g.inv ⟨x.val, x.mem⟩).2⟩
    inv_mul_cancel := fun x ↦ MaximalSubgroup.ext (congrArg Subtype.val
      (g.inv_mul_cancel ⟨x.val, x.mem⟩)) }

@[simp, grind =] theorem MaximalSubgroup.val_mul {e : IdempotentPoset S}
    (x y : MaximalSubgroup e) : (x * y).val = x.val * y.val := rfl

@[simp, grind =] theorem MaximalSubgroup.val_one (e : IdempotentPoset S) :
    (1 : MaximalSubgroup e).val = e.val := rfl

/-- Conjugation $x \mapsto d x c$ maps $H_e$ into $H_f$ under $c d = e$, $d c = f$, etc. -/
theorem conj_mem_greenHClass {e f : IdempotentPoset S} {c d : S}
    (hcd : c * d = e.val) (hdc : d * c = f.val) (hcdc : c * d * c = c) (hdcd : d * c * d = d)
    (x : MaximalSubgroup e) : d * x.val * c ∈ greenHClass f.val := by
  have hcf : c * f.val = c := by rw [← hdc, ← mul_assoc, hcdc]
  have hfd : f.val * d = d := hdc ▸ hdcd
  have hde : d * e.val = d := by rw [← hcd, ← mul_assoc, hdcd]
  have hprod : ∀ y z : MaximalSubgroup e, y * z = 1 → (d * y.val * c) * (d * z.val * c) = f.val :=
    fun y z hyz ↦ by
      calc (d * y.val * c) * (d * z.val * c) = d * (y.val * (c * d)) * z.val * c := by
            simp only [mul_assoc]
        _ = d * (y.val * z.val) * c := by
            rw [hcd, e.isIdempotent.mul_eq_left_of_greenLLE y.mem.greenL.1]; simp only [mul_assoc]
        _ = f.val := by rw [show y.val * z.val = e.val from congrArg MaximalSubgroup.val hyz,
            hde, hdc]
  exact ⟨⟨⟨WithOne.coe (d * x.val * c), by rw [← WithOne.coe_mul, mul_assoc, hcf]⟩,
      ⟨WithOne.coe (d * (x⁻¹).val * c), by rw [← WithOne.coe_mul, hprod _ _ (inv_mul_cancel x)]⟩⟩,
    ⟨⟨WithOne.coe (d * x.val * c), by rw [← WithOne.coe_mul, ← mul_assoc, ← mul_assoc, hfd]⟩,
      ⟨WithOne.coe (d * (x⁻¹).val * c), by rw [← WithOne.coe_mul, hprod _ _ (mul_inv_cancel x)]⟩⟩⟩

/-- Explicit conjugation group isomorphism $H_e \simeq^* H_f$, $x \mapsto d x c$. -/
def maximalSubgroupConjEquiv {e f : IdempotentPoset S} {c d : S}
    (hcd : c * d = e.val) (hdc : d * c = f.val) (hcdc : c * d * c = c) (hdcd : d * c * d = d) :
    MaximalSubgroup e ≃* MaximalSubgroup f where
  toFun x := ⟨d * x.val * c, conj_mem_greenHClass hcd hdc hcdc hdcd x⟩
  invFun y := ⟨c * y.val * d, conj_mem_greenHClass hdc hcd hdcd hcdc y⟩
  left_inv x := MaximalSubgroup.ext (by
    calc c * (d * x.val * c) * d = (c * d) * x.val * (c * d) := by simp only [mul_assoc]
      _ = x.val := by rw [hcd, e.isIdempotent.mul_eq_right_of_greenRLE x.mem.greenR.1,
          e.isIdempotent.mul_eq_left_of_greenLLE x.mem.greenL.1])
  right_inv y := MaximalSubgroup.ext (by
    calc d * (c * y.val * d) * c = (d * c) * y.val * (d * c) := by simp only [mul_assoc]
      _ = y.val := by rw [hdc, f.isIdempotent.mul_eq_right_of_greenRLE y.mem.greenR.1,
          f.isIdempotent.mul_eq_left_of_greenLLE y.mem.greenL.1])
  map_mul' x₁ x₂ := MaximalSubgroup.ext (by
    change d * (x₁.val * x₂.val) * c = (d * x₁.val * c) * (d * x₂.val * c)
    calc d * (x₁.val * x₂.val) * c = d * (x₁.val * e.val) * x₂.val * c := by
          rw [e.isIdempotent.mul_eq_left_of_greenLLE x₁.mem.greenL.1]; simp only [mul_assoc]
      _ = (d * x₁.val * c) * (d * x₂.val * c) := by rw [← hcd]; simp only [mul_assoc])

@[simp, grind =] theorem val_maximalSubgroupConjEquiv {e f : IdempotentPoset S} {c d : S}
    (hcd : c * d = e.val) (hdc : d * c = f.val) (hcdc : c * d * c = c) (hdcd : d * c * d = d)
    (x : MaximalSubgroup e) :
    (maximalSubgroupConjEquiv hcd hdc hcdc hdcd x).val = d * x.val * c := rfl

/-- **$\mathcal{D}$-class conjugation theorem**: $e \mathrel{\mathcal{D}} f \implies
H_e \simeq^* H_f$. -/
theorem exists_mulEquiv_maximalSubgroup_of_greenD {e f : IdempotentPoset S}
    (hD : GreenD e.val f.val) : Nonempty (MaximalSubgroup e ≃* MaximalSubgroup f) := by
  obtain ⟨c, hec, hcf⟩ := exists_greenL_and_greenR_iff.mp hD
  have hec_mul : e.val * c = c := e.isIdempotent.mul_eq_right_of_greenRLE hec.2
  have hcf_mul : c * f.val = c := f.isIdempotent.mul_eq_left_of_greenLLE hcf.1
  obtain ⟨u', hu'⟩ := hec.1
  let ρ := greenLClassEquiv (a := e.val) (b := c) (by rw [← WithOne.coe_mul, hec_mul]) hu'
  let dSub := ρ.symm ⟨f.val, hcf.symm⟩
  have hdc : dSub.1 * c = f.val := congrArg Subtype.val (ρ.apply_symm_apply ⟨f.val, hcf.symm⟩)
  have hd_eq : WithOne.coe dSub.1 = WithOne.coe f.val * u' := coe_mulWithOneRight f.val u'
  have hcd : c * dSub.1 = e.val := WithOne.coe_inj.mp (by
    rw [WithOne.coe_mul, hd_eq, ← mul_assoc, ← WithOne.coe_mul, hcf_mul, hu'])
  have hdcd : dSub.1 * c * dSub.1 = dSub.1 := by
    rw [hdc]; exact f.isIdempotent.mul_eq_right_of_greenRLE
      ((greenR_greenLClassEquiv (by rw [← WithOne.coe_mul, hec_mul]) hu' dSub).trans
        (by rw [show (ρ dSub).1 = f.val from hdc])).1
  exact ⟨maximalSubgroupConjEquiv hcd hdc (by rw [hcd, hec_mul]) hdcd⟩
end IdempotentPoset
end GreenHClassSubgroupTheorem

/-! ### 3. Subgroup Elements, Unions of Groups, and Clifford Semigroups -/
section SubgroupElements
variable {S : Type*} [Semigroup S]
/-- An element $x \in S$ *belongs to a subgroup of $S$* if $x \in G$ for some `IsSubgroupSet G`. -/
def MemSubgroup (x : S) : Prop := ∃ G : Set S, IsSubgroupSet G ∧ x ∈ G

lemma memSubgroup_def (x : S) : MemSubgroup x = ∃ G : Set S, IsSubgroupSet G ∧ x ∈ G := rfl

@[simp, grind =] theorem memSubgroup_iff {x : S} :
    MemSubgroup x ↔ ∃ G : Set S, IsSubgroupSet G ∧ x ∈ G := Iff.rfl

/-- $x$ belongs to a subgroup of $S$ iff its $\mathcal{H}$-class $H_x$ is a subgroup set. -/
theorem memSubgroup_iff_isSubgroupSet_greenHClass {x : S} :
    MemSubgroup x ↔ IsSubgroupSet (greenHClass x) :=
  ⟨fun ⟨_, ⟨_, _, he_idem, hid, _, hinv⟩, hxG⟩ ↦
    greenHClass_eq_of_greenH (subset_greenHClass_of_isSubgroupSet hid hinv hxG) ▸
      isSubgroupSet_greenHClass_of_isIdempotentElem he_idem,
    fun hH ↦ ⟨greenHClass x, hH, mem_greenHClass_self x⟩⟩

/-- $x$ belongs to a subgroup of $S$ iff $H_x$ contains an idempotent. -/
theorem memSubgroup_iff_exists_idempotent_greenH {x : S} :
    MemSubgroup x ↔ ∃ e : S, GreenH x e ∧ IsIdempotentElem e := by
  have hiff : (∃ e ∈ greenHClass x, IsIdempotentElem e) ↔ IsSubgroupSet (greenHClass x) :=
    (isSubgroupSet_greenHClass_tfae x).out 1 4
  rw [memSubgroup_iff_isSubgroupSet_greenHClass, ← hiff]
  exact ⟨fun ⟨e, he, hid⟩ ↦ ⟨e, he.symm, hid⟩, fun ⟨e, he, hid⟩ ↦ ⟨e, he.symm, hid⟩⟩

/-- Every idempotent belongs to a subgroup of $S$. -/
theorem IsIdempotentElem.memSubgroup {e : S} (he : IsIdempotentElem e) : MemSubgroup e :=
  ⟨{e}, isSubgroupSet_singleton_of_isIdempotentElem he, rfl⟩

/-- If $x$ has monogenic index $m$ and period $r$, $\{x^k \mid k \ge m\}$ is a subgroup set. -/
theorem HasIndexPeriod.isSubgroupSet_ge {x : S} {m r : ℕ+} (h : HasIndexPeriod x m r) :
    IsSubgroupSet {y : S | ∃ k : ℕ+, m ≤ k ∧ y = ppow x k} := by
  have hmr_ge : m ≤ m * r :=
    (PNat.coe_le_coe _ _).mp (by rw [PNat.mul_coe]; exact Nat.le_mul_of_pos_right _ r.pos)
  refine ⟨ppow x (m * r), ⟨m * r, hmr_ge, rfl⟩, isIdempotentElem_ppow_mul h.1, ?_, ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    have hl : ppow x (m * r) * ppow x k = ppow x k := by
      rw [← ppow_add]; have hk' : (m : ℕ) ≤ k := hk
      exact ppow_eq_of_ge_of_modEq h.1 (by rw [PNat.add_coe]; omega) hk'
        (by rw [Nat.ModEq, PNat.add_coe, PNat.mul_coe, Nat.mul_comm (m : ℕ) (r : ℕ), Nat.add_comm,
          Nat.add_mul_mod_self_left])
    exact ⟨hl, by rw [ppow_comm, hl]⟩
  · rintro _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, _, rfl⟩
    have hk₁' : (m : ℕ) ≤ k₁ := hk₁
    exact ⟨k₁ + k₂, (PNat.coe_le_coe _ _).mp (by rw [PNat.add_coe]; omega), (ppow_add x k₁ k₂).symm⟩
  · rintro _ ⟨k, _, rfl⟩
    have hbig : (k : ℕ) + (m : ℕ) ≤ (m : ℕ) * (r : ℕ) * ((k : ℕ) + 1) := by
      have := Nat.le_mul_of_pos_left (k : ℕ) (Nat.mul_pos m.pos r.pos)
      have := Nat.le_mul_of_pos_right (m : ℕ) r.pos
      have := Nat.mul_add_one ((m : ℕ) * (r : ℕ)) (k : ℕ); omega
    let j : ℕ+ := ⟨(m : ℕ) * (r : ℕ) * ((k : ℕ) + 1) - (k : ℕ), lt_of_lt_of_le m.pos (by omega)⟩
    have hkj : ((k + j : ℕ+) : ℕ) = (r : ℕ) * ((m : ℕ) * ((k : ℕ) + 1)) := by
      rw [PNat.add_coe, show (k : ℕ) + (j : ℕ) = (m : ℕ) * (r : ℕ) * ((k : ℕ) + 1) by
        change (k : ℕ) + ((m : ℕ) * (r : ℕ) * ((k : ℕ) + 1) - (k : ℕ)) = _; omega,
        Nat.mul_comm (m : ℕ) (r : ℕ), Nat.mul_assoc]
    have hprod : ppow x k * ppow x j = ppow x (m * r) := by
      rw [← ppow_add]
      exact ppow_eq_of_ge_of_modEq h.1 (by rw [PNat.add_coe]; change _ ≤ (k : ℕ) + (_ - _); omega)
        hmr_ge (by rw [Nat.ModEq, hkj, PNat.mul_coe, Nat.mul_comm (m : ℕ) (r : ℕ),
          Nat.mul_mod_right, Nat.mul_mod_right])
    exact ⟨ppow x j, ⟨j, (PNat.coe_le_coe _ _).mp (by change (m : ℕ) ≤ _ - _; omega), rfl⟩,
      hprod, by rw [ppow_comm, hprod]⟩

/-- For an element with `HasIndexPeriod x m r`, $x$ belongs to a subgroup iff $m = 1$. -/
theorem HasIndexPeriod.memSubgroup_iff_index_eq_one {x : S} {m r : ℕ+}
    (h : HasIndexPeriod x m r) : MemSubgroup x ↔ m = 1 := by
  refine ⟨fun ⟨G, ⟨e, _, _, hid, hmul, hinv⟩, hxG⟩ ↦ ?_,
    fun hm1 ↦ ⟨_, h.isSubgroupSet_ge, ⟨1, hm1 ▸ le_rfl, rfl⟩⟩⟩
  have hppow_mem : ∀ n : ℕ+, ppow x n ∈ G := fun n ↦ by
    induction n using PNat.recOn with
    | one => exact hxG
    | succ k ih => rw [ppow_succ]; exact hmul _ ih _ hxG
  have hmr_eq_e : ppow x (m * r) = e := by
    obtain ⟨w, _, h1w, _⟩ := hinv _ (hppow_mem (m * r))
    calc ppow x (m * r) = (ppow x (m * r) * ppow x (m * r)) * w := by
          rw [mul_assoc, h1w, (hid _ (hppow_mem (m * r))).2]
      _ = e := by rw [(isIdempotentElem_ppow_mul h.1).eq, h1w]
  have h_step : ppow x (m * r + r) = ppow x (m * r) := by
    simpa only [one_mul] using ppow_add_mul_eq_of_le h.1
      ((PNat.coe_le_coe _ _).mp (by rw [PNat.mul_coe]; exact Nat.le_mul_of_pos_right _ r.pos)) 1
  have h1 : ppow x 1 = ppow x (1 + r) := by
    calc ppow x 1 = x * ppow x (m * r) := by rw [ppow_one, hmr_eq_e, (hid x hxG).2]
      _ = (x * e) * ppow x r := by rw [← h_step, ppow_add, ← mul_assoc, hmr_eq_e]
      _ = ppow x (1 + r) := by rw [(hid x hxG).2, ppow_add, ppow_one]
  exact le_antisymm (h.2.1 1 r h1) ((PNat.coe_le_coe 1 m).mp m.pos)

/-- In a periodic semigroup, $x$ belongs to a subgroup iff $\exists r \in \mathbb{N}_+,\,
x^{1 + r} = x$. -/
theorem memSubgroup_iff_exists_ppow_succ_eq_of_isPeriodic (hS : IsPeriodic S) (x : S) :
    MemSubgroup x ↔ ∃ r : ℕ+, ppow x (1 + r) = x := by
  obtain ⟨m, r, hmr⟩ := exists_hasIndexPeriod_iff_finite_closure_singleton.mpr (hS x)
  exact ⟨fun hx ↦ ⟨r, (hmr.memSubgroup_iff_index_eq_one.mp hx ▸ hmr.1).symm⟩,
    fun ⟨r', hr'⟩ ↦ hmr.memSubgroup_iff_index_eq_one.mpr
      (le_antisymm (hmr.2.1 1 r' hr'.symm) ((PNat.coe_le_coe 1 m).mp m.pos))⟩
end SubgroupElements
/-- A semigroup $S$ is a *union of groups* (completely regular) if every element is in a group. -/
def IsUnionOfGroups (S : Type*) [Semigroup S] : Prop := ∀ x : S, MemSubgroup x

lemma isUnionOfGroups_def (S : Type*) [Semigroup S] :
    IsUnionOfGroups S = ∀ x : S, MemSubgroup x := rfl

@[simp, grind =] theorem isUnionOfGroups_iff {S : Type*} [Semigroup S] :
    IsUnionOfGroups S ↔ ∀ x : S, MemSubgroup x := Iff.rfl

/-- Every group is a union of groups. -/
theorem Group.isUnionOfGroups (G : Type*) [Group G] : IsUnionOfGroups G := fun _ ↦
  ⟨Set.univ, Set.range_id (α := G) ▸ isSubgroupSet_range_mulHom (MulHom.id G), trivial⟩

/-- Every band (semigroup of idempotents) is a union of groups. -/
theorem isUnionOfGroups_of_forall_mul_self {S : Type*} [Semigroup S] (h : ∀ x : S, x * x = x) :
    IsUnionOfGroups S := fun x ↦ IsIdempotentElem.memSubgroup (h x)

/-- A *Clifford semigroup* is an inverse semigroup whose idempotents are central. -/
def IsCliffordSemigroup (S : Type*) [InverseSemigroup S] : Prop :=
  ∀ e : S, IsIdempotentElem e → ∀ x : S, e * x = x * e

lemma isCliffordSemigroup_def (S : Type*) [InverseSemigroup S] :
    IsCliffordSemigroup S = ∀ e : S, IsIdempotentElem e → ∀ x : S, e * x = x * e := rfl

@[simp, grind =] theorem isCliffordSemigroup_iff {S : Type*} [InverseSemigroup S] :
    IsCliffordSemigroup S ↔ ∀ e : S, IsIdempotentElem e → ∀ x : S, e * x = x * e := Iff.rfl

/-! ### 4. Characterizations of Clifford Semigroups and Howie's Structure Theorem -/
/-- **Four-way characterization of Clifford semigroups**: for an inverse semigroup $S$, TFAE:
1. $S$ is a Clifford semigroup; 2. $x x^* = x^* x$; 3. $\mathcal{R} = \mathcal{L}$;
4. $\mathcal{D} = \mathcal{H}$. -/
theorem isCliffordSemigroup_tfae (S : Type*) [InverseSemigroup S] :
    List.TFAE
      [IsCliffordSemigroup S, ∀ x : S, x * star x = star x * x,
        ∀ a b : S, GreenR a b ↔ GreenL a b, ∀ a b : S, GreenD a b ↔ GreenH a b] := by
  tfae_have 1 → 2 := fun hC x ↦ by
    have h1 : x * star x = (star x * x) * (x * star x) := by
      rw [← mul_assoc (star x * x), hC (star x * x)
        (InverseSemigroup.star_mul_self_mem_idempotents x) x, ← mul_assoc,
        InverseSemigroup.mul_star_mul_self]
    have h2 : star x * x = (x * star x) * (star x * x) := by
      rw [← mul_assoc (x * star x), hC (x * star x)
        (InverseSemigroup.mul_star_self_mem_idempotents x) (star x), ← mul_assoc,
        InverseSemigroup.star_mul_self_mul_star]
    rw [h1, InverseSemigroup.comm_of_idempotent
      (InverseSemigroup.star_mul_self_mem_idempotents x)
      (InverseSemigroup.mul_star_self_mem_idempotents x), ← h2]
  tfae_have 2 → 1 := fun hN e he x ↦ by
    have hes := InverseSemigroup.star_eq_self_of_mem_idempotents he
    have hxe : x * e * star x = e * (x * star x) := by
      calc x * e * star x = (x * e) * star (x * e) := by
            rw [star_mul, hes, ← mul_assoc (x * e) e (star x), mul_assoc x e e, he.eq]
        _ = e * (star x * x) * e := by rw [hN (x * e), star_mul, hes]; simp only [mul_assoc]
        _ = e * (x * star x) := by
            rw [mul_assoc e (star x * x) e, InverseSemigroup.comm_of_idempotent
              (InverseSemigroup.star_mul_self_mem_idempotents x) he, ← mul_assoc, he.eq, hN x]
    calc e * x = (e * (x * star x)) * x := by rw [mul_assoc, InverseSemigroup.mul_star_mul_self]
      _ = x * (e * (star x * x)) := by rw [← hxe]; simp only [mul_assoc]
      _ = (x * star x * x) * e := by
          rw [InverseSemigroup.comm_of_idempotent he
            (InverseSemigroup.star_mul_self_mem_idempotents x), ← mul_assoc, ← mul_assoc]
      _ = x * e := by rw [InverseSemigroup.mul_star_mul_self]
  tfae_have 2 → 3 := fun hN a b ↦ by
    rw [InverseSemigroup.greenR_iff_mul_star_eq, InverseSemigroup.greenL_iff_star_mul_eq,
      hN a, hN b]
  tfae_have 3 → 2 := fun hRL x ↦ by
    have hEq := InverseSemigroup.greenL_iff_star_mul_eq.mp
      ((hRL x (x * star x)).mp (InverseSemigroup.greenR_mul_star_self x))
    have he : IsIdempotentElem (x * star x) := InverseSemigroup.mul_star_self_mem_idempotents x
    rw [InverseSemigroup.star_eq_self_of_mem_idempotents he, he.eq] at hEq; exact hEq.symm
  tfae_have 3 → 4 := fun hRL a b ↦
    ⟨fun ⟨c, hac, hcb⟩ ↦ ⟨hac.trans ((hRL c b).mp hcb), ((hRL a c).mpr hac).trans hcb⟩,
      fun hH ↦ hH.greenD⟩
  tfae_have 4 → 3 := fun hDH a b ↦
    ⟨fun hR ↦ ((hDH a b).mp hR.greenD).greenL, fun hL ↦ ((hDH a b).mp hL.greenD).greenR⟩
  tfae_finish

section CliffordSemigroups
variable {S : Type*} [InverseSemigroup S]
/-- In a Clifford semigroup, $x x^* = x^* x$ for every $x \in S$. -/
theorem IsCliffordSemigroup.mul_star_eq_star_mul (hC : IsCliffordSemigroup S) (x : S) :
    x * star x = star x * x :=
  ((isCliffordSemigroup_tfae S).out 1 2 :
    IsCliffordSemigroup S ↔ ∀ y : S, y * star y = star y * y).mp hC x

/-- Every Clifford semigroup is a union of groups. -/
theorem IsCliffordSemigroup.isUnionOfGroups (hC : IsCliffordSemigroup S) : IsUnionOfGroups S :=
  fun x ↦ memSubgroup_iff_exists_idempotent_greenH.mpr
    ⟨x * star x, ⟨hC.mul_star_eq_star_mul x ▸ InverseSemigroup.greenL_star_mul_self x,
      InverseSemigroup.greenR_mul_star_self x⟩, InverseSemigroup.mul_star_self_mem_idempotents x⟩

/-- In a Clifford semigroup, $x \in H_e \iff x x^* = e$ for any idempotent $e$. -/
theorem IsCliffordSemigroup.mem_greenHClass_iff (hC : IsCliffordSemigroup S) {e : S}
    (he : IsIdempotentElem e) {x : S} : x ∈ greenHClass e ↔ x * star x = e := by
  rw [Semigroup.mem_greenHClass_iff, greenH_iff, InverseSemigroup.greenL_iff_star_mul_eq,
    InverseSemigroup.greenR_iff_mul_star_eq, InverseSemigroup.star_eq_self_of_mem_idempotents he,
    he.eq, ← hC.mul_star_eq_star_mul x, and_self]

/-- In a Clifford semigroup, $(x y)(x y)^* = (x x^*)(y y^*)$. -/
theorem IsCliffordSemigroup.mul_star_mul (hC : IsCliffordSemigroup S) (x y : S) :
    (x * y) * star (x * y) = (x * star x) * (y * star y) := by
  rw [star_mul, mul_assoc, ← mul_assoc y,
    hC (y * star y) (InverseSemigroup.mul_star_self_mem_idempotents y) (star x), ← mul_assoc,
    mul_assoc]

/-- In a Clifford semigroup, right multiplication by an idempotent distributes over products. -/
theorem IsCliffordSemigroup.mul_mul_idem (hC : IsCliffordSemigroup S) {e : S}
    (he : IsIdempotentElem e) (a b : S) : a * b * e = (a * e) * (b * e) := by
  calc a * b * e = a * (b * (e * e)) := by rw [he.eq, mul_assoc]
    _ = a * ((e * b) * e) := by rw [← mul_assoc b, ← hC e he b]
    _ = (a * e) * (b * e) := by simp only [mul_assoc]

/-- Connecting homomorphism $\varphi_{e, f} : H_e \to_{\mathrm{n}*} H_f$ for $f \le e$. -/
def IsCliffordSemigroup.connectingMap (hC : IsCliffordSemigroup S)
    {e f : IdempotentPoset S} (hfe : f ≤ e) :
    IdempotentPoset.MaximalSubgroup e →ₙ* IdempotentPoset.MaximalSubgroup f where
  toFun a := ⟨a.val * f.val, (hC.mem_greenHClass_iff f.isIdempotent).mpr (by
    rw [hC.mul_star_mul, (hC.mem_greenHClass_iff e.isIdempotent).mp a.mem,
      InverseSemigroup.star_eq_self_of_mem_idempotents f.isIdempotent, f.isIdempotent.eq,
      InverseSemigroup.comm_of_idempotent e.isIdempotent f.isIdempotent,
      IdempotentPoset.le_iff_mul_eq_left.mp hfe])⟩
  map_mul' a b := IdempotentPoset.MaximalSubgroup.ext
    (IsCliffordSemigroup.mul_mul_idem hC f.isIdempotent a.val b.val)

/-- The `StrongSemilatticeBundle` of maximal subgroups $(H_e)_{e \in E(S)}$ of a Clifford
semigroup $S$. -/
noncomputable def IsCliffordSemigroup.strongBundle (hC : IsCliffordSemigroup S) :
    StrongSemilatticeBundle (IdempotentPoset S) IdempotentPoset.MaximalSubgroup where
  map _ _ h := IsCliffordSemigroup.connectingMap hC h
  map_refl e a := IdempotentPoset.MaximalSubgroup.ext
    (e.isIdempotent.mul_eq_left_of_greenLLE a.mem.greenL.1)
  map_comp _ f g _ h₂ a := IdempotentPoset.MaximalSubgroup.ext (by
    change (a.val * f.val) * g.val = a.val * g.val
    rw [mul_assoc, InverseSemigroup.comm_of_idempotent f.isIdempotent g.isIdempotent,
      IdempotentPoset.le_iff_mul_eq_left.mp h₂])

/-- **Howie's structure theorem for Clifford semigroups**: $S \simeq^* \mathcal{S}(E(S); H_e;
\varphi_{e,f})$ via $x \mapsto (x x^*, x)$. -/
noncomputable def IsCliffordSemigroup.mulEquivStrongSemilattice (hC : IsCliffordSemigroup S) :
    S ≃* StrongSemilattice hC.strongBundle where
  toFun x := ⟨⟨x * star x, InverseSemigroup.mul_star_self_mem_idempotents x⟩,
    ⟨x, (hC.mem_greenHClass_iff (InverseSemigroup.mul_star_self_mem_idempotents x)).mpr rfl⟩⟩
  invFun p := p.val.val
  left_inv _ := rfl
  right_inv := fun ⟨e, ⟨x, hx⟩⟩ ↦ by
    have he : ⟨x * star x, InverseSemigroup.mul_star_self_mem_idempotents x⟩ = e :=
      IdempotentPoset.ext ((hC.mem_greenHClass_iff e.isIdempotent).mp hx)
    cases he; rfl
  map_mul' x y := by
    have hidx : (⟨(x * y) * star (x * y),
          InverseSemigroup.mul_star_self_mem_idempotents (x * y)⟩ : IdempotentPoset S) =
        ⟨x * star x, InverseSemigroup.mul_star_self_mem_idempotents x⟩ ⊓
          ⟨y * star y, InverseSemigroup.mul_star_self_mem_idempotents y⟩ :=
      IdempotentPoset.ext (hC.mul_star_mul x y)
    have extF : ∀ {e₁ e₂ : IdempotentPoset S} {a : IdempotentPoset.MaximalSubgroup e₁}
        {b : IdempotentPoset.MaximalSubgroup e₂}, e₁ = e₂ → a.val = b.val →
        (⟨e₁, a⟩ : StrongSemilattice hC.strongBundle) = ⟨e₂, b⟩ := by
      rintro e₁ _ a b rfl hv; exact congrArg (StrongSemilattice.mk e₁)
        (IdempotentPoset.MaximalSubgroup.ext hv)
    refine extF hidx ?_
    have hm : IsIdempotentElem ((x * star x) * (y * star y)) := InverseSemigroup.mul_mem_idempotents
      (InverseSemigroup.mul_star_self_mem_idempotents x)
      (InverseSemigroup.mul_star_self_mem_idempotents y)
    change x * y = (x * ((x * star x) * (y * star y))) * (y * ((x * star x) * (y * star y)))
    rw [← IsCliffordSemigroup.mul_mul_idem hC hm x y, ← hC _ hm (x * y), ← hC.mul_star_mul x y,
      InverseSemigroup.mul_star_mul_self]

@[simp, grind =] theorem IsCliffordSemigroup.mulEquivStrongSemilattice_val
    (hC : IsCliffordSemigroup S) (x : S) : (hC.mulEquivStrongSemilattice x).val.val = x := rfl

@[simp, grind =] theorem IsCliffordSemigroup.mulEquivStrongSemilattice_idx
    (hC : IsCliffordSemigroup S) (x : S) :
    (hC.mulEquivStrongSemilattice x).idx.val = x * star x := rfl

/-- Wrapper equipping any `Group G` with its canonical `InverseSemigroup` structure `star = inv`. -/
@[ext] structure GroupAsInverseSemigroup (G : Type*) where
  /-- Underlying group element. -/
  val : G
namespace GroupAsInverseSemigroup
instance instGroup (G : Type*) [Group G] : Group (GroupAsInverseSemigroup G) where
  mul a b := ⟨a.val * b.val⟩; mul_assoc _ _ _ := GroupAsInverseSemigroup.ext (mul_assoc _ _ _)
  one := ⟨1⟩; one_mul a := GroupAsInverseSemigroup.ext (one_mul a.val)
  mul_one a := GroupAsInverseSemigroup.ext (mul_one a.val)
  inv a := ⟨a.val⁻¹⟩; inv_mul_cancel a := GroupAsInverseSemigroup.ext (inv_mul_cancel a.val)

instance instInverseSemigroup (G : Type*) [Group G] :
    InverseSemigroup (GroupAsInverseSemigroup G) where
  star a := a⁻¹; star_involutive := inv_inv; star_mul := mul_inv_rev
  mul_star_mul_self a := by change a * a⁻¹ * a = a; rw [mul_inv_cancel, one_mul]
  comm_of_idempotent {e f} he hf := by
    rw [mul_left_cancel (he.trans (mul_one e).symm), mul_left_cancel (hf.trans (mul_one f).symm)]

instance instNontrivial (G : Type*) [Nontrivial G] : Nontrivial (GroupAsInverseSemigroup G) :=
  let ⟨a, b, hab⟩ := exists_pair_ne G; ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg val h)⟩⟩

/-- Every `GroupAsInverseSemigroup G` is a Clifford semigroup. -/
theorem isCliffordSemigroup (G : Type*) [Group G] :
    IsCliffordSemigroup (GroupAsInverseSemigroup G) :=
  ((isCliffordSemigroup_tfae (GroupAsInverseSemigroup G)).out 1 2 :
    IsCliffordSemigroup (GroupAsInverseSemigroup G) ↔
      ∀ x : GroupAsInverseSemigroup G, x * star x = star x * x).mpr
    fun x ↦ (mul_inv_cancel x).trans (inv_mul_cancel x).symm
end GroupAsInverseSemigroup
/-- Lift a `StrongSemilatticeBundle Y G` of groups to `GroupAsInverseSemigroup`. -/
def StrongSemilatticeBundle.toGroupInverse {Y : Type*} [SemilatticeInf Y]
    {G : Y → Type*} [∀ α, Group (G α)] (B : StrongSemilatticeBundle Y G) :
    StrongSemilatticeBundle Y (fun α ↦ GroupAsInverseSemigroup (G α)) where
  map _ _ h := ⟨fun x ↦ ⟨B.map h x.val⟩, fun _ _ ↦ GroupAsInverseSemigroup.ext (map_mul _ _ _)⟩
  map_refl α x := GroupAsInverseSemigroup.ext (B.map_refl α x.val)
  map_comp _ _ _ h₁ h₂ x := GroupAsInverseSemigroup.ext (B.map_comp h₁ h₂ x.val)

/-- Every strong semilattice of groups is a Clifford semigroup. -/
theorem StrongSemilattice.isCliffordSemigroup_of_group {Y : Type*} [SemilatticeInf Y]
    {G : Y → Type*} [∀ α, Group (G α)] (B : StrongSemilatticeBundle Y G) :
    IsCliffordSemigroup (StrongSemilattice B.toGroupInverse) :=
  ((isCliffordSemigroup_tfae (StrongSemilattice B.toGroupInverse)).out 1 2 :
    IsCliffordSemigroup (StrongSemilattice B.toGroupInverse) ↔
      ∀ x : StrongSemilattice B.toGroupInverse, x * star x = star x * x).mpr fun ⟨α, g⟩ ↦ by
    change (⟨α, g⟩ : StrongSemilattice B.toGroupInverse) * ⟨α, g⁻¹⟩ = ⟨α, g⁻¹⟩ * ⟨α, g⟩
    rw [StrongSemilattice.mk_mul_mk, StrongSemilattice.mk_mul_mk, mul_inv_cancel, inv_mul_cancel]

/-- Clifford semigroups are invariant under multiplicative isomorphisms. -/
theorem IsCliffordSemigroup.of_mulEquiv {T : Type*} [InverseSemigroup T]
    (hS : IsCliffordSemigroup S) (φ : S ≃* T) : IsCliffordSemigroup T := fun e he x ↦ by
  have he' : IsIdempotentElem (φ.symm e) := by rw [IsIdempotentElem, ← map_mul, he.eq]
  simpa only [map_mul, MulEquiv.apply_symm_apply] using congrArg φ (hS (φ.symm e) he' (φ.symm x))
end CliffordSemigroups

/-! ### 5. Stability of Periodic & Finite Semigroups and Completely Simple Inverse Semigroups -/
section StabilityAndPeriodic
variable {S : Type*} [Semigroup S]
private lemma exists_withOne_mul_ppow (w : S) (n : ℕ+) :
    ∃ t : WithOne S, WithOne.coe (ppow w n) = WithOne.coe w * t ∧
      WithOne.coe (ppow w n) = t * WithOne.coe w := by
  rcases eq_or_lt_of_le (show 1 ≤ (n : ℕ) from n.pos) with h1 | hlt
  · exact ⟨1, by rw [show n = 1 from PNat.eq h1.symm, ppow_one, mul_one],
      by rw [show n = 1 from PNat.eq h1.symm, ppow_one, one_mul]⟩
  · let m : ℕ+ := ⟨(n : ℕ) - 1, Nat.sub_pos_of_lt hlt⟩
    have h1m : n = 1 + m := PNat.eq (by change (n : ℕ) = 1 + ((n : ℕ) - 1); omega)
    exact ⟨WithOne.coe (ppow w m), by rw [h1m, ppow_add, ppow_one, WithOne.coe_mul],
      by rw [h1m, ppow_add, ppow_comm, ppow_one, WithOne.coe_mul]⟩

/-- **Periodic stability**: every periodic semigroup is stable. -/
theorem isStable_of_isPeriodic (hS : IsPeriodic S) : IsStable S := fun a b ↦ by
  refine ⟨fun hJ ↦ ⟨greenRLE_mul_right a b, ?_⟩, fun hJ ↦ ⟨greenLLE_mul_left b a, ?_⟩⟩
  · obtain ⟨u, v, huv⟩ := hJ.2; let w : S := mulWithOneRight b v
    have hw : u * WithOne.coe a * WithOne.coe w = WithOne.coe a := by
      rw [coe_mulWithOneRight]; simpa only [WithOne.coe_mul, mul_assoc] using huv
    obtain ⟨n, hn⟩ := hS.exists_isIdempotentElem_ppow w
    have hiter : ∀ k : ℕ+, u ^ (k : ℕ) * WithOne.coe a * WithOne.coe (ppow w k) = WithOne.coe a :=
      fun k ↦ by induction k using PNat.recOn with
        | one => simpa only [PNat.one_coe, pow_one, ppow_one] using hw
        | succ m ih =>
          rw [PNat.add_coe, PNat.one_coe, pow_succ', ppow_succ, WithOne.coe_mul]
          calc u * u ^ (m : ℕ) * WithOne.coe a * (WithOne.coe (ppow w m) * WithOne.coe w) =
                u * (u ^ (m : ℕ) * WithOne.coe a * WithOne.coe (ppow w m)) * WithOne.coe w := by
                  simp only [mul_assoc]
            _ = WithOne.coe a := by rw [ih, hw]
    have haf : WithOne.coe a * WithOne.coe (ppow w n) = WithOne.coe a := by
      conv_lhs => rw [← hiter n]
      rw [mul_assoc (u ^ (n : ℕ) * WithOne.coe a), ← WithOne.coe_mul, hn.eq, hiter n]
    obtain ⟨t, ht, _⟩ := exists_withOne_mul_ppow w n; rw [ht, coe_mulWithOneRight] at haf
    exact ⟨v * t, by simpa only [WithOne.coe_mul, mul_assoc] using haf⟩
  · obtain ⟨u, v, huv⟩ := hJ.2; let z : S := mulWithOneLeft u b
    have hz : WithOne.coe z * WithOne.coe a * v = WithOne.coe a := by
      rw [coe_mulWithOneLeft]; simpa only [WithOne.coe_mul, mul_assoc] using huv
    obtain ⟨n, hn⟩ := hS.exists_isIdempotentElem_ppow z
    have hiter : ∀ k : ℕ+, WithOne.coe (ppow z k) * WithOne.coe a * v ^ (k : ℕ) = WithOne.coe a :=
      fun k ↦ by induction k using PNat.recOn with
        | one => simpa only [PNat.one_coe, pow_one, ppow_one] using hz
        | succ m ih =>
          rw [PNat.add_coe, PNat.one_coe, pow_succ, ppow_add, ppow_comm z m 1, ppow_one,
            WithOne.coe_mul]
          calc (WithOne.coe z * WithOne.coe (ppow z m)) * WithOne.coe a * (v ^ (m : ℕ) * v) =
                WithOne.coe z * (WithOne.coe (ppow z m) * WithOne.coe a * v ^ (m : ℕ)) * v := by
                  simp only [mul_assoc]
            _ = WithOne.coe a := by rw [ih, hz]
    have hfa : WithOne.coe (ppow z n) * WithOne.coe a = WithOne.coe a := by
      conv_lhs => rw [← hiter n]
      rw [← mul_assoc (WithOne.coe (ppow z n)), ← mul_assoc (WithOne.coe (ppow z n)),
        ← WithOne.coe_mul, hn.eq, hiter n]
    obtain ⟨t, _, ht⟩ := exists_withOne_mul_ppow z n; rw [ht, coe_mulWithOneLeft] at hfa
    exact ⟨t * u, by simpa only [WithOne.coe_mul, mul_assoc] using hfa⟩

/-- Every finite semigroup is stable. -/
theorem isStable_of_finite [Finite S] : IsStable S :=
  isStable_of_isPeriodic (IsPeriodic.of_finite S)

/-- In any stable semigroup, Green's $\mathcal{D}$ and $\mathcal{J}$ relations coincide. -/
theorem IsStable.greenD_iff_greenJ (hSt : IsStable S) {a b : S} : GreenD a b ↔ GreenJ a b := by
  refine ⟨GreenD.greenJ, fun hJ ↦ ?_⟩
  obtain ⟨u, v, huv⟩ := hJ.1; let c : S := mulWithOneLeft u b
  have hc_eq : WithOne.coe c = u * WithOne.coe b := coe_mulWithOneLeft u b
  have ha_cv : WithOne.coe c * v = WithOne.coe a := hc_eq.symm ▸ huv
  have hac_le : GreenJLE a c := ⟨1, v, by rw [one_mul, ha_cv]⟩
  have hcb_le : GreenJLE c b := ⟨u, 1, by rw [mul_one, hc_eq]⟩
  refine exists_greenL_and_greenR_iff.mpr ⟨c, ?_, ?_⟩
  · cases v with
    | one => rw [mul_one] at ha_cv; exact (WithOne.coe_inj.mp ha_cv).symm ▸ GreenR.refl a
    | coe v₀ =>
      have ha_eq : c * v₀ = a := WithOne.coe_inj.mp ((WithOne.coe_mul c v₀).trans ha_cv)
      exact ha_eq ▸ (hSt (a := c) (b := v₀)).1 (ha_eq.symm ▸ ⟨hac_le, hcb_le.trans hJ.2⟩)
  · cases u with
    | one => exact (WithOne.coe_inj.mp (hc_eq.trans (one_mul _))) ▸ GreenL.refl b
    | coe u₀ =>
      have hc_mul : u₀ * b = c := WithOne.coe_inj.mp ((WithOne.coe_mul u₀ b).trans hc_eq.symm)
      exact hc_mul ▸ (hSt (a := b) (b := u₀)).2 (hc_mul.symm ▸ ⟨hcb_le, hJ.2.trans hac_le⟩)

/-- Relation equality `GreenD = GreenJ` on any stable semigroup. -/
theorem IsStable.greenD_eq_greenJ (hSt : IsStable S) : (GreenD : S → S → Prop) = GreenJ :=
  funext fun _ ↦ funext fun _ ↦ propext hSt.greenD_iff_greenJ

/-- In any stable semigroup, $x \mathrel{\mathcal{J}} x^2$ implies $x \mathrel{\mathcal{R}} x^2$. -/
theorem IsStable.greenR_mul_self (hSt : IsStable S) {x : S} (hJ : GreenJ x (x * x)) :
    GreenR x (x * x) := ((hSt (a := x) (b := x)).1 hJ.symm).symm

/-- In any stable semigroup, $x \mathrel{\mathcal{J}} x^2$ implies $x \mathrel{\mathcal{L}} x^2$. -/
theorem IsStable.greenL_mul_self (hSt : IsStable S) {x : S} (hJ : GreenJ x (x * x)) :
    GreenL x (x * x) := ((hSt (a := x) (b := x)).2 hJ.symm).symm

/-- In any stable semigroup, $x \mathrel{\mathcal{J}} x^2$ implies $x \mathrel{\mathcal{H}} x^2$. -/
theorem IsStable.greenH_mul_self (hSt : IsStable S) {x : S} (hJ : GreenJ x (x * x)) :
    GreenH x (x * x) := ⟨hSt.greenL_mul_self hJ, hSt.greenR_mul_self hJ⟩

/-- In a stable semigroup, $x \mathrel{\mathcal{J}} x^2 \implies \mathrm{IsSubgroupSet}\, H_x$. -/
theorem IsStable.isSubgroupSet_greenHClass_of_greenJ_mul_self (hSt : IsStable S) {x : S}
    (hJ : GreenJ x (x * x)) : IsSubgroupSet (greenHClass x) :=
  ((isSubgroupSet_greenHClass_tfae x).out 3 4 :
    x * x ∈ greenHClass x ↔ IsSubgroupSet (greenHClass x)).mp (hSt.greenH_mul_self hJ).symm

/-- In a stable semigroup, $x \mathrel{\mathcal{J}} x^2 \implies \mathrm{MemSubgroup}\, x$. -/
theorem IsStable.memSubgroup_of_greenJ_mul_self (hSt : IsStable S) {x : S}
    (hJ : GreenJ x (x * x)) : MemSubgroup x :=
  memSubgroup_iff_isSubgroupSet_greenHClass.mpr
    (hSt.isSubgroupSet_greenHClass_of_greenJ_mul_self hJ)

/-- In a finite semigroup, $x \mathrel{\mathcal{J}} x^2 \implies \mathrm{IsSubgroupSet}\, H_x$. -/
theorem isSubgroupSet_greenHClass_of_finite [Finite S] {x : S} (hJ : GreenJ x (x * x)) :
    IsSubgroupSet (greenHClass x) :=
  isStable_of_finite.isSubgroupSet_greenHClass_of_greenJ_mul_self hJ

/-- In a finite semigroup, $x \mathrel{\mathcal{J}} x^2 \implies \mathrm{MemSubgroup}\, x$. -/
theorem memSubgroup_of_finite_of_greenJ_mul_self [Finite S] {x : S} (hJ : GreenJ x (x * x)) :
    MemSubgroup x := isStable_of_finite.memSubgroup_of_greenJ_mul_self hJ

/-- Every finite completely simple semigroup is a union of groups. -/
theorem isUnionOfGroups_of_finite_of_isCompletelySimple [Finite S] (hCS : IsCompletelySimple S) :
    IsUnionOfGroups S := fun x ↦ memSubgroup_of_finite_of_greenJ_mul_self (hCS.isSimple x (x * x))

/-- On any periodic semigroup $S$, aperiodicity is equivalent to being combinatorial. -/
theorem IsPeriodic.isAperiodic_iff_isCombinatorial (hP : IsPeriodic S) :
    IsAperiodic S ↔ IsCombinatorial S := by
  refine ⟨fun hA a b hab ↦ ?_, fun hC _ ⟨e, _, _, hid, _, hinv⟩ _ hxG _ hyG ↦
    hC ((subset_greenHClass_of_isSubgroupSet hid hinv hxG).trans
      (subset_greenHClass_of_isSubgroupSet hid hinv hyG).symm)⟩
  obtain ⟨u, hu⟩ := hab.greenR.1; obtain ⟨v, hv⟩ := hab.greenR.2
  cases v with
  | one => exact WithOne.coe_inj.mp ((mul_one _).symm.trans hv)
  | coe s =>
    have has : a * s = b := WithOne.coe_inj.mp ((WithOne.coe_mul a s).trans hv)
    obtain ⟨n, hn⟩ := isPeriodic_and_isAperiodic_iff.mp ⟨hP, hA⟩ s
    let ρ' := greenHClassEquivOfRightMul (a := a) (b := b) (by rw [← WithOne.coe_mul, has]) hu
    have hiter : ∀ k : ℕ+, a * ppow s k ∈ greenHClass a := fun k ↦ by
      induction k using PNat.recOn with
      | one => rw [ppow_one, has]; exact hab.symm
      | succ m ih =>
        rw [ppow_succ, ← mul_assoc]; exact greenHClass_eq_of_greenH hab.symm ▸ (ρ' ⟨_, ih⟩).2
    have hstep : ∀ {x y : S}, x ∈ greenHClass a → y ∈ greenHClass a → x * s = y * s → x = y :=
      fun hx hy hxy ↦ congrArg Subtype.val
        (ρ'.injective (show ρ' ⟨_, hx⟩ = ρ' ⟨_, hy⟩ from Subtype.ext hxy))
    suffices ∀ k : ℕ+, a * ppow s k = a * ppow s (k + 1) → a = b from this n (by rw [hn])
    intro k; induction k using PNat.recOn with
    | one =>
      intro h1; rw [ppow_one, ppow_succ, ppow_one, ← mul_assoc] at h1
      exact (hstep (mem_greenHClass_self a) (has.symm ▸ hab.symm) h1).trans has
    | succ m ih =>
      intro hm; rw [ppow_succ, ppow_succ, ← mul_assoc, ← mul_assoc] at hm
      exact ih (hstep (hiter m) (hiter (m + 1)) hm)
end StabilityAndPeriodic

section CompletelySimpleInverseSemigroups
variable {S : Type*} [InverseSemigroup S]
/-- In an inverse semigroup where all idempotents are primitive, $|E(S)| \le 1$. -/
theorem InverseSemigroup.subsingleton_idempotents_of_forall_isPrimitiveIdempotent
    (hP : ∀ e : S, IsIdempotentElem e → IsPrimitiveIdempotent e) :
    ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e = f := fun e f he hf ↦
  let hef := InverseSemigroup.mul_mem_idempotents he hf
  ((hP e he).2 hef
    (by rw [mul_assoc, InverseSemigroup.comm_of_idempotent hf he, ← mul_assoc, he.eq])
    (by rw [← mul_assoc, he.eq])).symm.trans ((hP f hf).2 hef (by rw [mul_assoc, hf.eq])
      (by rw [← mul_assoc, InverseSemigroup.comm_of_idempotent hf he, mul_assoc, hf.eq]))

/-- In a bisimple completely semisimple inverse semigroup, $|E(S)| \le 1$. -/
theorem InverseSemigroup.subsingleton_idempotents_of_isBisimple_isCompletelySemisimple
    (hBi : IsBisimple S) (hCS : IsCompletelySemisimple S) :
    ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e = f := fun e f he hf ↦
  let hef := InverseSemigroup.mul_mem_idempotents he hf
  (hCS.2 hef he (hBi (e * f) e)
    (by rw [mul_assoc, InverseSemigroup.comm_of_idempotent hf he, ← mul_assoc, he.eq])
    (by rw [← mul_assoc, he.eq])).symm.trans
    (hCS.2 hef hf (hBi (e * f) f) (by rw [mul_assoc, hf.eq])
      (by rw [← mul_assoc, InverseSemigroup.comm_of_idempotent hf he, mul_assoc, hf.eq]))

/-- In a completely simple inverse semigroup, $|E(S)| \le 1$. -/
theorem InverseSemigroup.subsingleton_idempotents_of_isCompletelySimple
    (hCS : IsCompletelySimple S) :
    ∀ ⦃e₁ e₂ : S⦄, IsIdempotentElem e₁ → IsIdempotentElem e₂ → e₁ = e₂ := by
  obtain ⟨_, hSimp, e, he_prim⟩ := hCS; have he := he_prim.1
  have h_abs : ∀ g : S, IsIdempotentElem g → e * g = e := fun g hg ↦
    he_prim.2 (InverseSemigroup.mul_mem_idempotents he hg)
      (by rw [mul_assoc, InverseSemigroup.comm_of_idempotent hg he, ← mul_assoc, he.eq])
      (by rw [← mul_assoc, he.eq])
  have h_eq_e : ∀ f : S, IsIdempotentElem f → f = e := fun f hf ↦ by
    obtain ⟨x, y, hxy⟩ := (hSimp f e).1
    let u : S := mulWithOneRight f x; let v : S := mulWithOneLeft y f
    have huv : u * e * v = f := WithOne.coe_inj.mp (by
      calc WithOne.coe (u * e * v) =
            WithOne.coe f * (x * WithOne.coe e * y) * WithOne.coe f := by
              rw [WithOne.coe_mul, WithOne.coe_mul, coe_mulWithOneRight, coe_mulWithOneLeft]
              simp only [mul_assoc]
        _ = WithOne.coe f := by rw [hxy, ← WithOne.coe_mul, hf.eq, ← WithOne.coe_mul, hf.eq])
    let p : S := f * u * e; let q : S := e * v * f
    have hpq : p * q = f := by
      calc (f * u * e) * (e * v * f) = f * (u * (e * e) * v) * f := by simp only [mul_assoc]
        _ = f := by rw [he.eq, huv, hf.eq, hf.eq]
    have hpe : p * e = p := by change f * u * e * e = f * u * e; rw [mul_assoc, he.eq]
    have hpp : p * star p = f :=
      (by change f * (f * u * e * star p) = _; rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hf.eq] :
        f * (p * star p) = p * star p).symm.trans
        ((InverseSemigroup.comm_of_idempotent hf
          (InverseSemigroup.mul_star_self_mem_idempotents p)).trans
          (by calc (p * star p) * f = (p * star p * p) * q := by rw [← hpq]; simp only [mul_assoc]
            _ = f := by rw [InverseSemigroup.mul_star_mul_self, hpq]))
    calc f = p * (e * (star p * e * p)) * star p := by
          rw [h_abs _ (InverseSemigroup.conj_mem_idempotents p he), hpe, hpp]
      _ = ((p * e) * star p) * e * (p * star p) := by simp only [mul_assoc]
      _ = e := by
        rw [hpe, hpp, InverseSemigroup.comm_of_idempotent hf he, mul_assoc, hf.eq, h_abs f hf]
  exact fun e₁ e₂ he₁ he₂ ↦ (h_eq_e e₁ he₁).trans (h_eq_e e₂ he₂).symm

/-- A nonempty inverse semigroup with at most one idempotent forms a `Group` with inverse `star`. -/
@[instance_reducible]
noncomputable def InverseSemigroup.groupOfSubsingletonIdempotents [hNe : Nonempty S]
    (hSub : ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e = f) : Group S :=
  let a₀ : S := Classical.choice hNe; let e₀ : S := a₀ * star a₀
  have he₀ := InverseSemigroup.mul_star_self_mem_idempotents a₀
  have hmul_star : ∀ x : S, x * star x = e₀ :=
    fun x ↦ hSub (InverseSemigroup.mul_star_self_mem_idempotents x) he₀
  have hstar_mul : ∀ x : S, star x * x = e₀ :=
    fun x ↦ hSub (InverseSemigroup.star_mul_self_mem_idempotents x) he₀
  { one := e₀, inv := star, inv_mul_cancel := hstar_mul
    one_mul := fun x ↦ by change e₀ * x = x; rw [← hmul_star x, InverseSemigroup.mul_star_mul_self]
    mul_one := fun x ↦ by
      change x * e₀ = x; rw [← hstar_mul x, ← mul_assoc, InverseSemigroup.mul_star_mul_self] }
end CompletelySimpleInverseSemigroups

/-! ### 6. Nontrivial Positive and Negative Witnesses -/
section NontrivialWitnesses
/-- Positive `[Nontrivial]` witness: `GroupAsInverseSemigroup (Multiplicative (ZMod 2))` is a
nontrivial Clifford semigroup, a union of groups, stable, and completely simple. -/
theorem exists_nontrivial_clifford_unionOfGroups_stable :
    let G := GroupAsInverseSemigroup (Multiplicative (ZMod 2))
    Nontrivial G ∧ IsCliffordSemigroup G ∧ IsUnionOfGroups G ∧ IsStable G ∧ IsCompletelySimple G :=
  ⟨inferInstance, GroupAsInverseSemigroup.isCliffordSemigroup _, Group.isUnionOfGroups _,
    Group.isStable _, Group.isCompletelySimple _⟩

/-- Negative `[Nontrivial]` witness: `InverseSemigroup.PartialPerm ℕ` is not Clifford. -/
theorem not_isCliffordSemigroup_partialPerm_nat :
    ¬ IsCliffordSemigroup (InverseSemigroup.PartialPerm ℕ) := fun hC ↦ by
  have hN := hC.mul_star_eq_star_mul InverseSemigroup.PartialPerm.shift01
  rw [InverseSemigroup.PartialPerm.star_shift01] at hN
  exact InverseSemigroup.PartialPerm.id0_ne_id1
    ((InverseSemigroup.PartialPerm.ext (PEquiv.single_trans_single 0 1 0)).symm.trans
      (hN.trans (InverseSemigroup.PartialPerm.ext (PEquiv.single_trans_single 1 0 1))))

/-- Negative `[Nontrivial]` witness: `Multiplicative ℕ` is not a union of groups. -/
theorem not_isUnionOfGroups_multiplicative_nat : ¬ IsUnionOfGroups (Multiplicative ℕ) := fun hU ↦ by
  obtain ⟨e, hHe, he_idem⟩ :=
    memSubgroup_iff_exists_idempotent_greenH.mp (hU (Multiplicative.ofAdd 1))
  have h2 := congrArg Multiplicative.toAdd (isCombinatorial_multiplicative_nat hHe ▸ he_idem.eq)
  change (1 : ℕ) + 1 = 1 at h2; omega

/-- Negative `[Nontrivial]` witness: `FinMonogenic 2 1` is not a union of groups. -/
theorem not_isUnionOfGroups_finMonogenic_two_one : ¬ IsUnionOfGroups (FinMonogenic 2 1) :=
  fun hU ↦ absurd (congrArg PNat.val
    ((hasIndexPeriod_gen 2 1).memSubgroup_iff_index_eq_one.mp (hU FinMonogenic.gen))) (by decide)
end NontrivialWitnesses
end Semigroup
