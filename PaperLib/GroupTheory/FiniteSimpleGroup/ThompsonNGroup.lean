module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
public import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder

import PaperLib.Meta.Megatheorem
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.GroupTheory.Solvable
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.Mathieu.Eleven

/-!
# Thompson's Classification of Minimal Simple Groups and Simple $N$-Groups

Formalization of J. G. Thompson's classification of minimal finite simple groups and finite
nonabelian simple $N$-groups on the canonical classification carrier `TauCeti.CFSGIndex`:

1. **$2$-local solvability (`Group.IsTwoLocalSolvable`)**: normalizers of nontrivial $2$-subgroups
   are solvable, with isomorphism invariance, implication from `Group.IsNGroup`, and witnesses on
   $A_5$ and $A_5 \times \mathbb{Z}/2\mathbb{Z}$.
2. **Thompson family predicates on `TauCeti.CFSGIndex`**: index selectors
   `TauCeti.CFSGIndex.IsThompsonMinimalSimpleIndex`, `IsThompsonNGroupLiteralSixIndex`, and
   `IsThompsonNGroupIndex`; group predicates `Group.IsThompsonMinimalSimpleFamily`,
   `IsThompsonNGroupLiteralSixFamily`, and `Group.IsThompsonNGroupFamily`; finiteness and
   non-cyclicity under standard Lean axioms; and universe-invariant classification statements.
3. **Witnesses (under standard Lean axioms)**: cardinalities of $\mathrm{PSL}_2(\mathbb{F}_q)$,
   $\mathrm{PSL}_3(\mathbb{F}_3)$, and $64 \mid |\mathrm{Sz}(2^{2m+1})|$; solvability of order-$24$
   groups; minimal simple base cases ($A_5$, $A_1(7) \cong \mathrm{PSL}_2(\mathbb{F}_7)$) plus
   $M_{11}$; six-family order exclusion of $7{,}920$; and sharpness counterexamples on $A_6$,
   $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$, `FreeGroup (Fin 2)`, and $A_8$.
4. **Family-membership refutations (`@[megatheorem_corollary]`)**: refutation of the literal
   six-family list on $M_{11}$ and of Thompson's seven-family $N$-group list on $A_8$.

## Main declarations

- `Group.IsTwoLocalSolvable`, `Group.IsNGroup.isTwoLocalSolvable`,
  `Group.isTwoLocalSolvable_alternatingGroup_fin_five`,
  `Group.not_isTwoLocalSolvable_alternatingGroup_fin_five_prod_zmod_two`.
- `TauCeti.CFSGIndex.IsThompsonMinimalSimpleIndex`, `IsThompsonNGroupLiteralSixIndex`,
  `IsThompsonNGroupIndex`; `Group.IsThompsonMinimalSimpleFamily`,
  `IsThompsonNGroupLiteralSixFamily`, `Group.IsThompsonNGroupFamily`;
  `Group.ThompsonNGroupClassificationStatement`,
  `Group.ThompsonMinimalSimpleClassificationStatement`.
- `Group.isSolvable_of_natCard_eq_twenty_four`,
  `Group.isMinimalSimple_and_isThompsonMinimalSimpleFamily_alternatingGroup_fin_five`,
  `Group.isMinimalSimple_and_isThompsonMinimalSimpleFamily_A_one_seven`,
  `TauCeti.CFSGIndex.expectedOrder_ne_7920_of_isThompsonNGroupLiteralSixIndex`,
  `Group.isNonabelianSimple_and_expectedOrder_ne_literalSix_sporadic_M11`,
  `alternatingGroup.not_isMinimalSimple_and_not_isThompsonMinimalSimple_fin_six`,
  `Group.isNGroup_and_not_isThompsonNGroupFamily_multiplicative_zmod_two`,
  `FreeGroup.infinite_and_not_isThompsonNGroupFamily_fin_two`,
  `alternatingGroup.not_isNGroup_and_expectedOrder_ne_fin_eight`.
- `Group.not_isThompsonNGroupLiteralSixFamily_sporadic_M11`,
  `alternatingGroup.not_isThompsonNGroupFamily_fin_eight`.
-/

@[expose] public section

universe u v

/-! ### 1. $2$-local solvability -/

section TwoLocalSolvable

/-- A group $G$ is *$2$-local solvable* if for every nontrivial $2$-subgroup $P \le G$
($P \ne \bot$), its normalizer $N_G(P)$ is solvable. -/
def Group.IsTwoLocalSolvable (G : Type*) [Group G] : Prop :=
  ∀ ⦃P : Subgroup G⦄, P ≠ ⊥ → IsPGroup 2 ↥P →
    Group.IsSolvable ↥(Subgroup.normalizer (P : Set G))

/-- Definitional equality unfolding `Group.IsTwoLocalSolvable`. -/
theorem Group.isTwoLocalSolvable_def (G : Type*) [Group G] :
    Group.IsTwoLocalSolvable G =
      ∀ ⦃P : Subgroup G⦄, P ≠ ⊥ → IsPGroup 2 ↥P →
        Group.IsSolvable ↥(Subgroup.normalizer (P : Set G)) := rfl

/-- Characterization of `Group.IsTwoLocalSolvable G` via solvability of normalizers of nontrivial
$2$-subgroups. -/
@[grind =]
theorem Group.isTwoLocalSolvable_iff {G : Type*} [Group G] :
    Group.IsTwoLocalSolvable G ↔
      ∀ ⦃P : Subgroup G⦄, P ≠ ⊥ → IsPGroup 2 ↥P →
        Group.IsSolvable ↥(Subgroup.normalizer (P : Set G)) := Iff.rfl

private lemma map_normalizer_mulEquiv_aux {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (S : Subgroup G₁) :
    (Subgroup.normalizer (S : Set G₁)).map e.toMonoidHom =
      Subgroup.normalizer ((S.map e.toMonoidHom : Subgroup G₂) : Set G₂) := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right, Subgroup.mem_normalizer_iff]
  refine ⟨fun hx z ↦ ?_, fun hx w ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := e.surjective z
    simpa only [← map_inv, ← map_mul, SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right] using hx w
  · simpa only [SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, ← map_inv, ← map_mul,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right] using hx (e w)

/-- Group isomorphisms preserve `Group.IsTwoLocalSolvable`. -/
theorem Group.IsTwoLocalSolvable.of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hG : Group.IsTwoLocalSolvable G₁) (e : G₁ ≃* G₂) : Group.IsTwoLocalSolvable G₂ := by
  intro P hPne hP2
  let P₁ : Subgroup G₁ := P.map e.symm.toMonoidHom
  have hP₁_ne : P₁ ≠ ⊥ := fun hbot ↦ hPne <| by
    calc P = P₁.map e.toMonoidHom := by simp [P₁, Subgroup.map_map]
      _ = ⊥ := by rw [hbot, Subgroup.map_bot]
  have hnorm_solv : Group.IsSolvable ↥(Subgroup.normalizer (P₁ : Set G₁)) :=
    hG hP₁_ne (hP2.of_equiv (e.symm.subgroupMap P))
  have hmap_eq : (Subgroup.normalizer (P₁ : Set G₁)).map e.toMonoidHom =
      Subgroup.normalizer (P : Set G₂) := by
    rw [map_normalizer_mulEquiv_aux e P₁]; congr 2; ext y; simp [P₁, Subgroup.mem_map]
  exact ((e.subgroupMap (Subgroup.normalizer (P₁ : Set G₁))).trans
    (MulEquiv.subgroupCongr hmap_eq)).isSolvable_congr.mp hnorm_solv

/-- Two isomorphic groups are simultaneously $2$-local solvable. -/
theorem MulEquiv.isTwoLocalSolvable_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Group.IsTwoLocalSolvable G₁ ↔ Group.IsTwoLocalSolvable G₂ :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Every solvable group is $2$-local solvable. -/
theorem Group.IsTwoLocalSolvable.of_isSolvable (G : Type*) [Group G] [Group.IsSolvable G] :
    Group.IsTwoLocalSolvable G := fun _ _ _ ↦ inferInstance

/-- Every $N$-group is $2$-local solvable. -/
theorem Group.IsNGroup.isTwoLocalSolvable {G : Type*} [Group G] [hG : Group.IsNGroup G] :
    Group.IsTwoLocalSolvable G :=
  fun P hPne hP2 ↦ (Group.isNGroup_iff_forall_prime_isPGroup.mp hG) 2 Nat.prime_two P hPne hP2

/-- Concrete positive witness: $A_5$ is $2$-local solvable. -/
theorem Group.isTwoLocalSolvable_alternatingGroup_fin_five :
    Group.IsTwoLocalSolvable (alternatingGroup (Fin 5)) := Group.IsNGroup.isTwoLocalSolvable

/-- Concrete negative witness: $A_5 \times \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ is not
$2$-local solvable, since $\{1\} \times \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ is a
nontrivial normal $2$-subgroup whose normalizer is the entire non-solvable group. -/
theorem Group.not_isTwoLocalSolvable_alternatingGroup_fin_five_prod_zmod_two :
    ¬ Group.IsTwoLocalSolvable (alternatingGroup (Fin 5) × Multiplicative (ZMod 2)) := by
  intro hTwo
  let G := alternatingGroup (Fin 5) × Multiplicative (ZMod 2)
  let P : Subgroup G := (MonoidHom.fst (alternatingGroup (Fin 5)) (Multiplicative (ZMod 2))).ker
  have hP_ne : P ≠ ⊥ := fun hbot ↦ by
    have h1 : ((1 : alternatingGroup (Fin 5)), Multiplicative.ofAdd (1 : ZMod 2)) = 1 :=
      Subgroup.mem_bot.mp (hbot ▸ (rfl : ((1 : alternatingGroup (Fin 5)),
        Multiplicative.ofAdd (1 : ZMod 2)) ∈ P))
    exact absurd (congrArg Prod.snd h1) (by decide)
  have hP_2 : IsPGroup 2 ↥P := fun ⟨⟨a, b⟩, ha⟩ ↦ by
    obtain rfl : a = 1 := ha
    refine ⟨1, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change (1 : alternatingGroup (Fin 5)) ^ 2 = 1; exact one_pow 2
    · change b ^ 2 = 1
      have hb : b ^ Fintype.card (Multiplicative (ZMod 2)) = 1 := pow_card_eq_one
      have hcard : Fintype.card (Multiplicative (ZMod 2)) = 2 := by decide
      rwa [hcard] at hb
  have hnorm_top : Subgroup.normalizer (P : Set G) = ⊤ :=
    Subgroup.normalizer_eq_top_iff.mpr inferInstance
  have htop_solv : Group.IsSolvable ↥(⊤ : Subgroup G) := hnorm_top ▸ hTwo hP_ne hP_2
  have hG_solv : Group.IsSolvable G := Subgroup.topEquiv.isSolvable_congr.mp htop_solv
  exact alternatingGroup.not_isSolvable_fin_five
    (Group.isSolvable_of_surjective
      (f := MonoidHom.fst (alternatingGroup (Fin 5)) (Multiplicative (ZMod 2)))
      fun a ↦ ⟨(a, 1), rfl⟩)

end TwoLocalSolvable

/-! ### 2. Thompson minimal simple and $N$-group family predicates on `TauCeti.CFSGIndex` -/

section ThompsonFamilies

namespace TauCeti.CFSGIndex

/-- Selector on `TauCeti.CFSGIndex` identifying the exact five families in J. G. Thompson's
classification of minimal simple groups (Bull. Amer. Math. Soc. **74** (1968), 383–437):
(a) $\mathrm{PSL}_2(2^p)$ ($p$ prime, with $p = 2$ carried by $A_5$);
(b) $\mathrm{PSL}_2(3^p)$ ($p$ odd prime);
(c) $\mathrm{PSL}_2(p)$ ($p > 3$ prime, $5 \mid p^2 + 1$);
(d) $\mathrm{Sz}(2^p) = {}^2 B_2(2^p)$ ($p = 2 m + 1$ odd prime);
(e) $\mathrm{PSL}_3(3)$ ($A_2(3)$). -/
def IsThompsonMinimalSimpleIndex : CFSGIndex → Prop
  | .alternating n _ => n = 5
  | .lie ⟨.A 1 q, _⟩ =>
      (q.p = 2 ∧ q.exponent.Prime) ∨ (q.p = 3 ∧ q.exponent.Prime ∧ Odd q.exponent) ∨
        (q.exponent = 1 ∧ 3 < q.p ∧ 5 ∣ q.p ^ 2 + 1)
  | .lie ⟨.suzuki m, _⟩ => (2 * m + 1).Prime
  | .lie ⟨.A 2 q, _⟩ => q.card = 3
  | _ => False

/-- Definitional equality unfolding `TauCeti.CFSGIndex.IsThompsonMinimalSimpleIndex`. -/
theorem isThompsonMinimalSimpleIndex_def (i : CFSGIndex) :
    i.IsThompsonMinimalSimpleIndex =
      match i with
      | .alternating n _ => n = 5
      | .lie ⟨.A 1 q, _⟩ =>
          (q.p = 2 ∧ q.exponent.Prime) ∨ (q.p = 3 ∧ q.exponent.Prime ∧ Odd q.exponent) ∨
            (q.exponent = 1 ∧ 3 < q.p ∧ 5 ∣ q.p ^ 2 + 1)
      | .lie ⟨.suzuki m, _⟩ => (2 * m + 1).Prime
      | .lie ⟨.A 2 q, _⟩ => q.card = 3
      | _ => False := rfl

/-- Characterization of `TauCeti.CFSGIndex.IsThompsonMinimalSimpleIndex`. -/
@[grind =]
theorem isThompsonMinimalSimpleIndex_iff (i : CFSGIndex) :
    i.IsThompsonMinimalSimpleIndex ↔
      match i with
      | .alternating n _ => n = 5
      | .lie ⟨.A 1 q, _⟩ =>
          (q.p = 2 ∧ q.exponent.Prime) ∨ (q.p = 3 ∧ q.exponent.Prime ∧ Odd q.exponent) ∨
            (q.exponent = 1 ∧ 3 < q.p ∧ 5 ∣ q.p ^ 2 + 1)
      | .lie ⟨.suzuki m, _⟩ => (2 * m + 1).Prime
      | .lie ⟨.A 2 q, _⟩ => q.card = 3
      | _ => False := Iff.rfl

/-- No prime-order cyclic index belongs to Thompson's minimal simple index set. -/
@[simp, grind =]
theorem isThompsonMinimalSimpleIndex_cyclic (p : ℕ) (hp : p.Prime) :
    (CFSGIndex.cyclic p hp).IsThompsonMinimalSimpleIndex ↔ False := Iff.rfl

/-- An alternating index belongs to Thompson's minimal simple index set iff its degree is $5$. -/
@[simp, grind =]
theorem isThompsonMinimalSimpleIndex_alternating (n : ℕ) (hn : 5 ≤ n) :
    (CFSGIndex.alternating n hn).IsThompsonMinimalSimpleIndex ↔ n = 5 := Iff.rfl

/-- No sporadic index belongs to Thompson's minimal simple index set. -/
@[simp, grind =]
theorem isThompsonMinimalSimpleIndex_sporadic (s : SporadicName) :
    (CFSGIndex.sporadic s).IsThompsonMinimalSimpleIndex ↔ False := Iff.rfl

/-- Selector on `TauCeti.CFSGIndex` identifying the literal six-family $N$-group list omitting
$M_{11}$: $\mathrm{PSL}_2(q)$ ($q \ge 4$, with $q \in \{4, 5\}$ carried by $A_5$ and $q = 9$ by
$A_6$), $\mathrm{Sz}(2^{2m+1})$ ($m \ge 1$), $\mathrm{PSL}_3(3)$, $\mathrm{PSU}_3(3)$, $A_7$, and
${}^2 F_4(2)'$. -/
def IsThompsonNGroupLiteralSixIndex : CFSGIndex → Prop
  | .alternating n _ => n = 5 ∨ n = 6 ∨ n = 7
  | .lie ⟨.A 1 _, _⟩ | .lie ⟨.suzuki _, _⟩ | .lie ⟨.tits, _⟩ => True
  | .lie ⟨.A 2 q, _⟩ | .lie ⟨.twistedA 2 q, _⟩ => q.card = 3
  | _ => False

/-- Definitional equality unfolding `TauCeti.CFSGIndex.IsThompsonNGroupLiteralSixIndex`. -/
theorem isThompsonNGroupLiteralSixIndex_def (i : CFSGIndex) :
    i.IsThompsonNGroupLiteralSixIndex =
      match i with
      | .alternating n _ => n = 5 ∨ n = 6 ∨ n = 7
      | .lie ⟨.A 1 _, _⟩ | .lie ⟨.suzuki _, _⟩ | .lie ⟨.tits, _⟩ => True
      | .lie ⟨.A 2 q, _⟩ | .lie ⟨.twistedA 2 q, _⟩ => q.card = 3
      | _ => False := rfl

/-- Characterization of `TauCeti.CFSGIndex.IsThompsonNGroupLiteralSixIndex`. -/
@[grind =]
theorem isThompsonNGroupLiteralSixIndex_iff (i : CFSGIndex) :
    i.IsThompsonNGroupLiteralSixIndex ↔
      match i with
      | .alternating n _ => n = 5 ∨ n = 6 ∨ n = 7
      | .lie ⟨.A 1 _, _⟩ | .lie ⟨.suzuki _, _⟩ | .lie ⟨.tits, _⟩ => True
      | .lie ⟨.A 2 q, _⟩ | .lie ⟨.twistedA 2 q, _⟩ => q.card = 3
      | _ => False := Iff.rfl

/-- No prime-order cyclic index belongs to the literal six-family $N$-group index set. -/
@[simp, grind =]
theorem isThompsonNGroupLiteralSixIndex_cyclic (p : ℕ) (hp : p.Prime) :
    (CFSGIndex.cyclic p hp).IsThompsonNGroupLiteralSixIndex ↔ False := Iff.rfl

/-- No sporadic index belongs to the literal six-family $N$-group index set. -/
@[simp, grind =]
theorem isThompsonNGroupLiteralSixIndex_sporadic (s : SporadicName) :
    (CFSGIndex.sporadic s).IsThompsonNGroupLiteralSixIndex ↔ False := Iff.rfl

/-- Selector on `TauCeti.CFSGIndex` identifying J. G. Thompson's complete seven-family list of
finite nonabelian simple $N$-groups (Bull. Amer. Math. Soc. **74** (1968), Main Theorem): the six
families of `IsThompsonNGroupLiteralSixIndex` together with Mathieu's sporadic group $M_{11}$. -/
def IsThompsonNGroupIndex (i : CFSGIndex) : Prop :=
  i.IsThompsonNGroupLiteralSixIndex ∨ i = .sporadic .M11

/-- Definitional equality unfolding `TauCeti.CFSGIndex.IsThompsonNGroupIndex`. -/
theorem isThompsonNGroupIndex_def (i : CFSGIndex) :
    i.IsThompsonNGroupIndex = (i.IsThompsonNGroupLiteralSixIndex ∨ i = .sporadic .M11) := rfl

/-- Characterization of `TauCeti.CFSGIndex.IsThompsonNGroupIndex`. -/
@[grind =]
theorem isThompsonNGroupIndex_iff (i : CFSGIndex) :
    i.IsThompsonNGroupIndex ↔ i.IsThompsonNGroupLiteralSixIndex ∨ i = .sporadic .M11 := Iff.rfl

/-- No prime-order cyclic index belongs to Thompson's seven-family $N$-group index set. -/
@[simp, grind =]
theorem isThompsonNGroupIndex_cyclic (p : ℕ) (hp : p.Prime) :
    (CFSGIndex.cyclic p hp).IsThompsonNGroupIndex ↔ False := by
  simp [IsThompsonNGroupIndex]

/-- A sporadic index belongs to Thompson's seven-family $N$-group index set iff it is $M_{11}$. -/
@[simp, grind =]
theorem isThompsonNGroupIndex_sporadic (s : SporadicName) :
    (CFSGIndex.sporadic s).IsThompsonNGroupIndex ↔ s = .M11 := by
  simp [IsThompsonNGroupIndex]

/-- Every minimal simple index lies in the literal six-family $N$-group index set. -/
theorem IsThompsonMinimalSimpleIndex.isThompsonNGroupLiteralSixIndex {i : CFSGIndex}
    (hi : i.IsThompsonMinimalSimpleIndex) : i.IsThompsonNGroupLiteralSixIndex :=
  match i, hi with
  | .alternating _ _, hi => Or.inl hi
  | .lie ⟨.A 1 _, _⟩, _ => trivial
  | .lie ⟨.suzuki _, _⟩, _ => trivial
  | .lie ⟨.A 2 _, _⟩, hi => hi

/-- Every index in the literal six-family list lies in Thompson's seven-family $N$-group index
set. -/
theorem IsThompsonNGroupLiteralSixIndex.isThompsonNGroupIndex {i : CFSGIndex}
    (hi : i.IsThompsonNGroupLiteralSixIndex) : i.IsThompsonNGroupIndex := Or.inl hi

/-- Every minimal simple index lies in Thompson's seven-family $N$-group index set. -/
theorem IsThompsonMinimalSimpleIndex.isThompsonNGroupIndex {i : CFSGIndex}
    (hi : i.IsThompsonMinimalSimpleIndex) : i.IsThompsonNGroupIndex :=
  hi.isThompsonNGroupLiteralSixIndex.isThompsonNGroupIndex

/-- No index in Thompson's $N$-group list belongs to the prime-order cyclic family. -/
theorem IsThompsonNGroupIndex.not_isCyclicFamily {i : CFSGIndex}
    (hi : i.IsThompsonNGroupIndex) : ¬ i.IsCyclicFamily := by
  rcases hi with h6 | rfl
  · cases i with
    | cyclic _ _ => exact False.elim h6
    | alternating _ _ | lie _ | sporadic _ => simp
  · simp

/-- Unconditionally under standard Lean axioms, every carrier `i.Group` indexed by Thompson's
$N$-group list is
finite. -/
theorem IsThompsonNGroupIndex.finite_group {i : CFSGIndex} (hi : i.IsThompsonNGroupIndex) :
    Finite i.Group := by
  rcases hi with h6 | rfl
  · cases i with
    | cyclic _ _ | sporadic _ => exact False.elim h6
    | alternating n hn => exact instFiniteAlternating n hn
    | lie d => exact instFiniteLie d
  · exact instFiniteSporadicM11

/-- Unconditionally under standard Lean axioms, no carrier `i.Group` indexed by Thompson's
$N$-group list is a
prime-order cyclic simple group. -/
theorem IsThompsonNGroupIndex.not_isPrimeCyclicSimple_group {i : CFSGIndex}
    (hi : i.IsThompsonNGroupIndex) : ¬ _root_.Group.IsPrimeCyclicSimple i.Group := by
  rcases hi with h6 | rfl
  · cases i with
    | cyclic _ _ | sporadic _ => exact False.elim h6
    | alternating n hn =>
      exact fun hcyc ↦ _root_.Group.not_isPrimeCyclicSimple_and_isNonabelianSimple
        (alternating n hn).Group ⟨hcyc, instIsNonabelianSimpleAlternating n hn⟩
    | lie _ => exact DerivedCentralQuotient.not_isPrimeCyclicSimple
  · exact fun hcyc ↦ _root_.Group.not_isPrimeCyclicSimple_and_isNonabelianSimple
      (sporadic .M11).Group ⟨hcyc, instIsNonabelianSimpleSporadicM11⟩

/-- Unconditionally under standard Lean axioms, every carrier `i.Group` indexed by Thompson's
minimal simple list
is a nonabelian simple group. -/
theorem IsThompsonMinimalSimpleIndex.isNonabelianSimple_group {i : CFSGIndex}
    (hi : i.IsThompsonMinimalSimpleIndex) : _root_.Group.IsNonabelianSimple i.Group :=
  match i, hi with
  | .alternating n hn, _ => instIsNonabelianSimpleAlternating n hn
  | .lie ⟨.A 1 _, hv⟩, _ => ValidLieTypeIndex.isNonabelianSimple_A hv
  | .lie ⟨.suzuki _, hv⟩, _ => ValidLieTypeIndex.isNonabelianSimple_suzuki hv
  | .lie ⟨.A 2 _, hv⟩, _ => ValidLieTypeIndex.isNonabelianSimple_A hv

end TauCeti.CFSGIndex

/-- Predicate asserting that $G$ belongs to J. G. Thompson's five-family classification list of
minimal simple groups on the canonical `TauCeti.CFSGIndex` carriers. -/
def Group.IsThompsonMinimalSimpleFamily (G : Type*) [Group G] : Prop :=
  ∃ i : TauCeti.CFSGIndex, i.IsThompsonMinimalSimpleIndex ∧ Nonempty (G ≃* i.Group)

/-- Definitional equality unfolding `Group.IsThompsonMinimalSimpleFamily`. -/
theorem Group.isThompsonMinimalSimpleFamily_def (G : Type*) [Group G] :
    Group.IsThompsonMinimalSimpleFamily G =
      ∃ i : TauCeti.CFSGIndex, i.IsThompsonMinimalSimpleIndex ∧ Nonempty (G ≃* i.Group) := rfl

/-- Characterization of `Group.IsThompsonMinimalSimpleFamily G` via isomorphism to a minimal simple
`TauCeti.CFSGIndex` carrier. -/
@[grind =]
theorem Group.isThompsonMinimalSimpleFamily_iff {G : Type*} [Group G] :
    Group.IsThompsonMinimalSimpleFamily G ↔
      ∃ i : TauCeti.CFSGIndex, i.IsThompsonMinimalSimpleIndex ∧ Nonempty (G ≃* i.Group) := Iff.rfl

/-- Group isomorphisms preserve `Group.IsThompsonMinimalSimpleFamily`. -/
theorem Group.IsThompsonMinimalSimpleFamily.of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h : Group.IsThompsonMinimalSimpleFamily G₁) (e : G₁ ≃* G₂) :
    Group.IsThompsonMinimalSimpleFamily G₂ :=
  let ⟨i, hi, ⟨e₁⟩⟩ := h; ⟨i, hi, ⟨e.symm.trans e₁⟩⟩

/-- Two isomorphic groups simultaneously belong to `Group.IsThompsonMinimalSimpleFamily`. -/
theorem MulEquiv.isThompsonMinimalSimpleFamily_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) :
    Group.IsThompsonMinimalSimpleFamily G₁ ↔ Group.IsThompsonMinimalSimpleFamily G₂ :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Predicate asserting that $G$ belongs to the literal six-family $N$-group list omitting $M_{11}$
on the canonical `TauCeti.CFSGIndex` carriers. -/
def Group.IsThompsonNGroupLiteralSixFamily (G : Type*) [Group G] : Prop :=
  ∃ i : TauCeti.CFSGIndex, i.IsThompsonNGroupLiteralSixIndex ∧ Nonempty (G ≃* i.Group)

/-- Definitional equality unfolding `Group.IsThompsonNGroupLiteralSixFamily`. -/
theorem Group.isThompsonNGroupLiteralSixFamily_def (G : Type*) [Group G] :
    Group.IsThompsonNGroupLiteralSixFamily G =
      ∃ i : TauCeti.CFSGIndex, i.IsThompsonNGroupLiteralSixIndex ∧ Nonempty (G ≃* i.Group) := rfl

/-- Characterization of `Group.IsThompsonNGroupLiteralSixFamily G` via isomorphism to a literal
six-family `TauCeti.CFSGIndex` carrier. -/
@[grind =]
theorem Group.isThompsonNGroupLiteralSixFamily_iff {G : Type*} [Group G] :
    Group.IsThompsonNGroupLiteralSixFamily G ↔
      ∃ i : TauCeti.CFSGIndex, i.IsThompsonNGroupLiteralSixIndex ∧ Nonempty (G ≃* i.Group) :=
  Iff.rfl

/-- Group isomorphisms preserve `Group.IsThompsonNGroupLiteralSixFamily`. -/
theorem Group.IsThompsonNGroupLiteralSixFamily.of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h : Group.IsThompsonNGroupLiteralSixFamily G₁) (e : G₁ ≃* G₂) :
    Group.IsThompsonNGroupLiteralSixFamily G₂ :=
  let ⟨i, hi, ⟨e₁⟩⟩ := h; ⟨i, hi, ⟨e.symm.trans e₁⟩⟩

/-- Two isomorphic groups simultaneously belong to `Group.IsThompsonNGroupLiteralSixFamily`. -/
theorem MulEquiv.isThompsonNGroupLiteralSixFamily_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) :
    Group.IsThompsonNGroupLiteralSixFamily G₁ ↔ Group.IsThompsonNGroupLiteralSixFamily G₂ :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Predicate asserting that $G$ belongs to J. G. Thompson's complete seven-family classification
list of finite nonabelian simple $N$-groups on the canonical `TauCeti.CFSGIndex` carriers:
$\mathrm{PSL}_2(q)$ ($q \ge 4$), $\mathrm{Sz}(2^{2m+1})$ ($m \ge 1$), $\mathrm{PSL}_3(3)$,
$\mathrm{PSU}_3(3)$, $A_7$, ${}^2 F_4(2)'$, or $M_{11}$. -/
def Group.IsThompsonNGroupFamily (G : Type*) [Group G] : Prop :=
  ∃ i : TauCeti.CFSGIndex, i.IsThompsonNGroupIndex ∧ Nonempty (G ≃* i.Group)

/-- Definitional equality unfolding `Group.IsThompsonNGroupFamily`. -/
theorem Group.isThompsonNGroupFamily_def (G : Type*) [Group G] :
    Group.IsThompsonNGroupFamily G =
      ∃ i : TauCeti.CFSGIndex, i.IsThompsonNGroupIndex ∧ Nonempty (G ≃* i.Group) := rfl

/-- Characterization of `Group.IsThompsonNGroupFamily G` via isomorphism to a Thompson
$N$-group `TauCeti.CFSGIndex` carrier. -/
@[grind =]
theorem Group.isThompsonNGroupFamily_iff {G : Type*} [Group G] :
    Group.IsThompsonNGroupFamily G ↔
      ∃ i : TauCeti.CFSGIndex, i.IsThompsonNGroupIndex ∧ Nonempty (G ≃* i.Group) := Iff.rfl

/-- Group isomorphisms preserve `Group.IsThompsonNGroupFamily`. -/
theorem Group.IsThompsonNGroupFamily.of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h : Group.IsThompsonNGroupFamily G₁) (e : G₁ ≃* G₂) : Group.IsThompsonNGroupFamily G₂ :=
  let ⟨i, hi, ⟨e₁⟩⟩ := h; ⟨i, hi, ⟨e.symm.trans e₁⟩⟩

/-- Two isomorphic groups simultaneously belong to `Group.IsThompsonNGroupFamily`. -/
theorem MulEquiv.isThompsonNGroupFamily_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Group.IsThompsonNGroupFamily G₁ ↔ Group.IsThompsonNGroupFamily G₂ :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Every group in Thompson's minimal simple list lies in the literal six-family $N$-group list. -/
theorem Group.IsThompsonMinimalSimpleFamily.isThompsonNGroupLiteralSixFamily {G : Type*} [Group G]
    (h : Group.IsThompsonMinimalSimpleFamily G) : Group.IsThompsonNGroupLiteralSixFamily G :=
  let ⟨i, hi, he⟩ := h; ⟨i, hi.isThompsonNGroupLiteralSixIndex, he⟩

/-- Every group in the literal six-family list lies in Thompson's seven-family $N$-group list. -/
theorem Group.IsThompsonNGroupLiteralSixFamily.isThompsonNGroupFamily {G : Type*} [Group G]
    (h : Group.IsThompsonNGroupLiteralSixFamily G) : Group.IsThompsonNGroupFamily G :=
  let ⟨i, hi, he⟩ := h; ⟨i, hi.isThompsonNGroupIndex, he⟩

/-- Every group in Thompson's minimal simple list lies in Thompson's seven-family $N$-group list. -/
theorem Group.IsThompsonMinimalSimpleFamily.isThompsonNGroupFamily {G : Type*} [Group G]
    (h : Group.IsThompsonMinimalSimpleFamily G) : Group.IsThompsonNGroupFamily G :=
  h.isThompsonNGroupLiteralSixFamily.isThompsonNGroupFamily

/-- Every group in Thompson's $N$-group list is realized by a non-cyclic `TauCeti.CFSGIndex`. -/
theorem Group.IsThompsonNGroupFamily.exists_cfsgIndex_not_isCyclicFamily {G : Type*} [Group G]
    (h : Group.IsThompsonNGroupFamily G) :
    ∃ i : TauCeti.CFSGIndex, ¬ i.IsCyclicFamily ∧ Nonempty (G ≃* i.Group) :=
  let ⟨i, hi, he⟩ := h; ⟨i, hi.not_isCyclicFamily, he⟩

/-- Unconditionally under standard Lean axioms, every group in Thompson's $N$-group list is
finite. -/
theorem Group.IsThompsonNGroupFamily.finite {G : Type*} [Group G]
    (h : Group.IsThompsonNGroupFamily G) : Finite G :=
  let ⟨i, hi, ⟨e⟩⟩ := h; have := hi.finite_group; Finite.of_equiv i.Group e.symm.toEquiv

/-- Unconditionally under standard Lean axioms, no group in Thompson's $N$-group list is
prime-order cyclic. -/
theorem Group.IsThompsonNGroupFamily.not_isPrimeCyclicSimple {G : Type*} [Group G]
    (h : Group.IsThompsonNGroupFamily G) : ¬ Group.IsPrimeCyclicSimple G :=
  let ⟨_, hi, ⟨e⟩⟩ := h
  fun hcyc ↦ hi.not_isPrimeCyclicSimple_group (e.isPrimeCyclicSimple_iff.mp hcyc)

/-- Unconditionally under standard Lean axioms, every group in Thompson's minimal simple list is
nonabelian
simple. -/
theorem Group.IsThompsonMinimalSimpleFamily.isNonabelianSimple {G : Type*} [Group G]
    (h : Group.IsThompsonMinimalSimpleFamily G) : Group.IsNonabelianSimple G :=
  let ⟨_, hi, ⟨e⟩⟩ := h
  have := hi.isNonabelianSimple_group; Group.IsNonabelianSimple.of_mulEquiv e.symm

/-- **Thompson's $N$-Group Classification property** in group universe `Type u`: every finite
nonabelian simple $N$-group in `Type u` belongs to `Group.IsThompsonNGroupFamily`. -/
def Group.ThompsonNGroupClassificationStatement : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] [Group.IsNonabelianSimple G] [Group.IsNGroup G],
    Group.IsThompsonNGroupFamily G

/-- Definitional equality unfolding `Group.ThompsonNGroupClassificationStatement`. -/
theorem Group.thompsonNGroupClassificationStatement_def :
    Group.ThompsonNGroupClassificationStatement.{u} =
      ∀ (G : Type u) [Group G] [Finite G] [Group.IsNonabelianSimple G] [Group.IsNGroup G],
        Group.IsThompsonNGroupFamily G := rfl

/-- Characterization of `Group.ThompsonNGroupClassificationStatement` as membership of every
finite nonabelian simple $N$-group in `Group.IsThompsonNGroupFamily`. -/
@[grind =]
theorem Group.thompsonNGroupClassificationStatement_iff :
    Group.ThompsonNGroupClassificationStatement.{u} ↔
      ∀ (G : Type u) [Group G] [Finite G] [Group.IsNonabelianSimple G] [Group.IsNGroup G],
        Group.IsThompsonNGroupFamily G := Iff.rfl

/-- Universe transfer for `Group.ThompsonNGroupClassificationStatement` via `Shrink.mulEquiv`. -/
theorem Group.ThompsonNGroupClassificationStatement.of_universe
    (hT : Group.ThompsonNGroupClassificationStatement.{u}) :
    Group.ThompsonNGroupClassificationStatement.{v} := fun G _ _ _ _ ↦
  let e : Shrink.{u} G ≃* G := Shrink.mulEquiv
  have : Finite (Shrink.{u} G) := Finite.of_equiv G e.symm.toEquiv
  have : Group.IsNonabelianSimple (Shrink.{u} G) := Group.IsNonabelianSimple.of_mulEquiv e.symm
  have : Group.IsNGroup (Shrink.{u} G) := Group.IsNGroup.of_mulEquiv e.symm
  (hT (Shrink.{u} G)).of_mulEquiv e

/-- `Group.ThompsonNGroupClassificationStatement` is invariant across group universes. -/
theorem Group.thompsonNGroupClassificationStatement_iff_of_universe :
    Group.ThompsonNGroupClassificationStatement.{u} ↔
      Group.ThompsonNGroupClassificationStatement.{v} := ⟨.of_universe, .of_universe⟩

/-- **Thompson's Minimal Simple Group Classification property** in group universe `Type u`: every
minimal simple group in `Type u` belongs to `Group.IsThompsonMinimalSimpleFamily`. -/
def Group.ThompsonMinimalSimpleClassificationStatement : Prop :=
  ∀ (G : Type u) [Group G] [Group.IsMinimalSimple G], Group.IsThompsonMinimalSimpleFamily G

/-- Definitional equality unfolding `Group.ThompsonMinimalSimpleClassificationStatement`. -/
theorem Group.thompsonMinimalSimpleClassificationStatement_def :
    Group.ThompsonMinimalSimpleClassificationStatement.{u} =
      ∀ (G : Type u) [Group G] [Group.IsMinimalSimple G],
        Group.IsThompsonMinimalSimpleFamily G := rfl

/-- Characterization of `Group.ThompsonMinimalSimpleClassificationStatement` as membership of
every minimal simple group in `Group.IsThompsonMinimalSimpleFamily`. -/
@[grind =]
theorem Group.thompsonMinimalSimpleClassificationStatement_iff :
    Group.ThompsonMinimalSimpleClassificationStatement.{u} ↔
      ∀ (G : Type u) [Group G] [Group.IsMinimalSimple G],
        Group.IsThompsonMinimalSimpleFamily G := Iff.rfl

/-- Universe transfer for `Group.ThompsonMinimalSimpleClassificationStatement` via
`Shrink.mulEquiv`. -/
theorem Group.ThompsonMinimalSimpleClassificationStatement.of_universe
    (hT : Group.ThompsonMinimalSimpleClassificationStatement.{u}) :
    Group.ThompsonMinimalSimpleClassificationStatement.{v} := fun G _ _ ↦
  let e : Shrink.{u} G ≃* G := Shrink.mulEquiv
  have : Group.IsMinimalSimple (Shrink.{u} G) := Group.IsMinimalSimple.of_mulEquiv e.symm
  (hT (Shrink.{u} G)).of_mulEquiv e

/-- `Group.ThompsonMinimalSimpleClassificationStatement` is invariant across group universes. -/
theorem Group.thompsonMinimalSimpleClassificationStatement_iff_of_universe :
    Group.ThompsonMinimalSimpleClassificationStatement.{u} ↔
      Group.ThompsonMinimalSimpleClassificationStatement.{v} := ⟨.of_universe, .of_universe⟩

end ThompsonFamilies

/-! ### 3. Under standard Lean axioms, cardinalities, base cases, $M_{11}$ exclusion, and
sharpness witnesses -/

section StandardAxiomsWitnesses

private lemma natCard_psl_congr {n₁ n₂ p₁ p₂ e₁ e₂ : ℕ} [Fact p₁.Prime] [Fact p₂.Prime]
    (hn : n₁ = n₂) (hp : p₁ = p₂) (he : e₁ = e₂) :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin n₁) (GaloisField p₁ e₁)) =
      Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin n₂) (GaloisField p₂ e₂)) := by
  subst hn hp he; rfl

private lemma natCard_SL_fin_two_galoisField (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p e)) =
      (p ^ e) * ((p ^ e) ^ 2 - 1) := by
  have hp : p.Prime := Fact.out
  let _ := Fintype.ofFinite (GaloisField p e)
  have hqF : Fintype.card (GaloisField p e) = p ^ e :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card p e he.ne')
  have hq2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow he.ne' p)
  rw [Matrix.card_SL_field, hqF, Fin.prod_univ_two]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, Nat.one_mod, pow_one]
  have hfac : (p ^ e) ^ 2 - p ^ e = p ^ e * (p ^ e - 1) := by
    rw [sq, Nat.mul_sub_left_distrib, mul_one]
  rw [hfac, show ((p ^ e) ^ 2 - 1) * (p ^ e * (p ^ e - 1)) =
      (p ^ e * ((p ^ e) ^ 2 - 1)) * (p ^ e - 1) by ring]
  exact Nat.mul_div_cancel _ (by omega)

private lemma natCard_center_SL_fin_two_galoisField (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p e))) =
      Nat.gcd 2 (p ^ e - 1) := by
  classical
  let F := GaloisField p e
  have hp : p.Prime := Fact.out
  have eC : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) ≃* rootsOfUnity 2 F :=
    (by decide : max (Fintype.card (Fin 2)) 1 = 2) ▸
      Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity (n := Fin 2) (R := F)
  rw [Nat.card_congr eC.toEquiv]
  have hmem : ∀ u : Fˣ, u ∈ rootsOfUnity 2 F ↔ u = 1 ∨ u = -1 := fun u ↦ by
    rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, sq_eq_one_iff,
      Units.ext_iff, Units.ext_iff, Units.val_one, Units.val_neg, Units.val_one]
  by_cases hp2 : p = 2
  · subst hp2
    have hneg : (-1 : Fˣ) = 1 := Units.ext <| by
      have hchar : (2 : F) = 0 := CharP.cast_eq_zero F 2
      change (-1 : F) = 1
      calc (-1 : F) = -1 + 2 := by rw [hchar, add_zero]
        _ = 1 := by ring
    have hsub : Subsingleton (rootsOfUnity 2 F) := ⟨fun a b ↦ Subtype.ext <| by
      rcases (hmem a.1).mp a.2 with ha | ha <;> rcases (hmem b.1).mp b.2 with hb | hb <;>
        simp [ha, hb, hneg]⟩
    have hgcd : Nat.gcd 2 (2 ^ e - 1) = 1 := by
      have h2dvd : 2 ∣ 2 ^ e := dvd_pow_self 2 he.ne'
      have h2pos : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).gcd_eq_one
    rw [Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨1⟩⟩, hgcd]
  · have hodd : Odd (p ^ e) := (hp.odd_of_ne_two hp2).pow
    have hgcd : Nat.gcd 2 (p ^ e - 1) = 2 :=
      Nat.gcd_eq_left (by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩)
    have hneg_ne : (-1 : Fˣ) ≠ 1 := fun h ↦ by
      have h1 : (-1 : F) = 1 := congrArg Units.val h
      have h2zero : (2 : F) = 0 := by linear_combination -h1
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((CharP.cast_eq_zero_iff F p 2).mp h2zero))
    let f : Bool ≃ rootsOfUnity 2 F :=
      { toFun := fun b ↦ if b then ⟨1, (hmem 1).mpr (Or.inl rfl)⟩
          else ⟨-1, (hmem (-1)).mpr (Or.inr rfl)⟩
        invFun := fun u ↦ decide (u.1 = 1)
        left_inv := fun b ↦ by cases b <;> simp [hneg_ne]
        right_inv := fun u ↦ by
          rcases (hmem u.1).mp u.2 with hu | hu
          · exact Subtype.ext (by simp [hu])
          · exact Subtype.ext (by simp [hu, hneg_ne]) }
    rw [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_bool, hgcd]

/-- Unconditional (under standard Lean axioms) cardinality of $\mathrm{PSL}_2(\mathbb{F}_{p^e})$. -/
theorem natCard_projectiveSpecialLinearGroup_fin_two (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p e)) =
      (p ^ e) * ((p ^ e) ^ 2 - 1) / Nat.gcd 2 (p ^ e - 1) := by
  let S := Matrix.SpecialLinearGroup (Fin 2) (GaloisField p e)
  have hmul : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p e)) *
      Nat.card (Subgroup.center S) = Nat.card S :=
    (Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center S)).symm
  rw [natCard_center_SL_fin_two_galoisField p e he,
    natCard_SL_fin_two_galoisField p e he] at hmul
  rw [← hmul, Nat.mul_div_cancel _ (Nat.gcd_pos_of_pos_left _ (by decide))]

private lemma natCard_validLieTypeIndex_A_one {q : TauCeti.PrimePower}
    (hv : (TauCeti.LieTypeIndex.A 1 q).Valid) :
    Nat.card (TauCeti.ValidLieTypeIndex.Group ⟨.A 1 q, hv⟩) =
      q.card * (q.card ^ 2 - 1) / Nat.gcd 2 (q.card - 1) := by
  let d := TauCeti.TypeALieIndex.ofA 1 q hv
  have eG := TauCeti.ValidLieTypeIndex.projectiveSpecialLinearEquivGroupA 1 q hv
  have hrank : d.1.rank + 1 = 2 := by
    simp [d, TauCeti.ValidLieTypeIndex.rank, TauCeti.ValidLieTypeIndex.dynkinType]
  have hchar : d.1.characteristic = q.p := by simp [d, TauCeti.ValidLieTypeIndex.characteristic]
  have hexp : d.1.fieldExponent = q.exponent := by simp [d, TauCeti.ValidLieTypeIndex.fieldExponent]
  have : Fact d.1.characteristic.Prime := ⟨d.1.characteristic_prime⟩
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  rw [← Nat.card_congr eG.toEquiv, natCard_psl_congr hrank hchar hexp,
    natCard_projectiveSpecialLinearGroup_fin_two q.p q.exponent q.exponent_pos,
    TauCeti.PrimePower.card_def]

private lemma natCard_projectiveSpecialLinearGroup_fin_three_three :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 3 1)) = 5616 := by
  let F := GaloisField 3 1
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite Fˣ
  let S := Matrix.SpecialLinearGroup (Fin 3) F
  have hF : Fintype.card F = 3 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 3 1 one_ne_zero)
  have hSL : Nat.card S = 5616 := by
    rw [Matrix.card_SL_field, hF, Fin.prod_univ_three]; decide
  have hC : Nat.card (Subgroup.center S) = 1 := by
    have eC := Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity (n := Fin 3) (R := F)
    have hmax : max (Fintype.card (Fin 3)) 1 = 3 := by decide
    rw [Nat.card_congr eC.toEquiv, hmax]
    have hcard_units : Fintype.card Fˣ = 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card, hF]
    have hsub : Subsingleton (rootsOfUnity 3 F) := ⟨fun a b ↦ Subtype.ext <| by
      have ha3 : a.1 ^ 3 = 1 := (mem_rootsOfUnity 3 a.1).mp a.2
      have hb3 : b.1 ^ 3 = 1 := (mem_rootsOfUnity 3 b.1).mp b.2
      have ha2 : a.1 ^ 2 = 1 := hcard_units ▸ pow_card_eq_one (x := a.1)
      have hb2 : b.1 ^ 2 = 1 := hcard_units ▸ pow_card_eq_one (x := b.1)
      calc a.1 = a.1 ^ 3 * (a.1 ^ 2)⁻¹ := by group
        _ = b.1 ^ 3 * (b.1 ^ 2)⁻¹ := by rw [ha3, ha2, hb3, hb2]
        _ = b.1 := by group⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨1⟩⟩
  have hmul : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 3) F) *
      Nat.card (Subgroup.center S) = Nat.card S :=
    (Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center S)).symm
  rwa [hC, mul_one, hSL] at hmul

private lemma natCard_validLieTypeIndex_A_two_three {q : TauCeti.PrimePower}
    (hv : (TauCeti.LieTypeIndex.A 2 q).Valid) (hq : q.card = 3) :
    Nat.card (TauCeti.ValidLieTypeIndex.Group ⟨.A 2 q, hv⟩) = 5616 := by
  have hp3 : q.p = 3 := (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_three).mp <| by
    rw [← hq, TauCeti.PrimePower.card_def]; exact dvd_pow_self q.p q.exponent_pos.ne'
  have he1 : q.exponent = 1 :=
    Nat.pow_right_injective (by decide : 1 < 3)
      (by simpa [hp3, TauCeti.PrimePower.card_def] using hq)
  let d := TauCeti.TypeALieIndex.ofA 2 q hv
  have eG := TauCeti.ValidLieTypeIndex.projectiveSpecialLinearEquivGroupA 2 q hv
  have hrank : d.1.rank + 1 = 3 := by
    simp [d, TauCeti.ValidLieTypeIndex.rank, TauCeti.ValidLieTypeIndex.dynkinType]
  have hchar : d.1.characteristic = 3 := by
    rw [show d.1.characteristic = q.p by simp [d, TauCeti.ValidLieTypeIndex.characteristic], hp3]
  have hexp : d.1.fieldExponent = 1 := by
    rw [show d.1.fieldExponent = q.exponent by
      simp [d, TauCeti.ValidLieTypeIndex.fieldExponent], he1]
  have : Fact d.1.characteristic.Prime := ⟨d.1.characteristic_prime⟩
  rw [← Nat.card_congr eG.toEquiv, natCard_psl_congr hrank hchar hexp]
  exact natCard_projectiveSpecialLinearGroup_fin_three_three

private lemma sixty_four_dvd_natCard_validLieTypeIndex_suzuki {m : ℕ}
    (hv : (TauCeti.LieTypeIndex.suzuki m).Valid) :
    64 ∣ Nat.card (TauCeti.ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩) := by
  have hm : 1 ≤ m :=
    (TauCeti.LieTypeIndex.inStandardRange_iff _).mp ((TauCeti.LieTypeIndex.valid_iff _).mp hv).1
  rw [← Nat.card_congr (TauCeti.ValidLieTypeIndex.suzukiGroupEquivGroupSuzuki m hv).toEquiv]
  let U := TauCeti.Suzuki.unipotentSubgroupOf m
  have hU_dvd : Nat.card ↥U ∣ Nat.card ↥(TauCeti.suzukiGroup m) := ⟨U.index, U.card_mul_index.symm⟩
  let F := GaloisField 2 (2 * m + 1)
  have hbij : Function.Bijective (fun ab : F × F ↦
      (⟨⟨TauCeti.Suzuki.unipotent m ab.1 ab.2,
          TauCeti.Suzuki.unipotent_mem_suzukiGroup ab.1 ab.2⟩,
        TauCeti.Suzuki.mem_unipotentSubgroup.mpr ⟨ab.1, ab.2, rfl⟩⟩ : ↥U)) := by
    refine ⟨fun x y h ↦ ?_, fun ⟨⟨g, hg⟩, hgU⟩ ↦ ?_⟩
    · have ⟨h1, h2⟩ := (TauCeti.Suzuki.unipotent_inj m).mp (congrArg (fun z : ↥U ↦ z.1.1) h)
      exact Prod.ext h1 h2
    · obtain ⟨a, b, hab⟩ := TauCeti.Suzuki.mem_unipotentSubgroup.mp hgU
      exact ⟨(a, b), Subtype.ext (Subtype.ext hab)⟩
  have hU_card : Nat.card ↥U = (2 ^ (2 * m + 1)) ^ 2 := by
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_prod,
      GaloisField.card 2 (2 * m + 1) (by omega), sq]
  exact (by simpa using pow_dvd_pow_of_dvd (Nat.pow_dvd_pow 2 (by omega : 3 ≤ 2 * m + 1)) 2 :
    64 ∣ (2 ^ (2 * m + 1)) ^ 2).trans (hU_card ▸ hU_dvd)

private lemma psl2_expectedOrder_ne_of_target {q target : ℕ} (hq4 : 4 ≤ q)
    (ht : ∀ n : ℕ, 4 ≤ n → n ≤ 35 → n * (n ^ 2 - 1) ≠ target ∧ n * (n ^ 2 - 1) ≠ 2 * target)
    (hbig : 2 * target < 36 * (36 ^ 2 - 1)) :
    q * (q ^ 2 - 1) / Nat.gcd 2 (q - 1) ≠ target := by
  intro heq
  have hsub : q - 1 ∣ q ^ 2 - 1 := ⟨q + 1, by simpa [mul_comm] using Nat.sq_sub_sq q 1⟩
  have hdvd : Nat.gcd 2 (q - 1) ∣ q * (q ^ 2 - 1) :=
    (Nat.gcd_dvd_right 2 (q - 1)).trans (hsub.trans (dvd_mul_left _ _))
  have hmul : Nat.gcd 2 (q - 1) * target = q * (q ^ 2 - 1) := by
    rw [← heq, Nat.mul_div_cancel' hdvd]
  have hgcd : Nat.gcd 2 (q - 1) = 1 ∨ Nat.gcd 2 (q - 1) = 2 :=
    Nat.prime_two.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left 2 (q - 1))
  by_cases hle : q ≤ 35
  · obtain ⟨h1, h2⟩ := ht q hq4 hle
    rcases hgcd with hg | hg <;> rw [hg] at hmul <;> omega
  · push Not at hle
    have hprod : 36 * (36 ^ 2 - 1) ≤ q * (q ^ 2 - 1) :=
      Nat.mul_le_mul hle (Nat.sub_le_sub_right (Nat.pow_le_pow_left hle 2) 1)
    rcases hgcd with hg | hg <;> rw [hg] at hmul <;> omega

private lemma expectedOrder_ne_of_isThompsonNGroupLiteralSixIndex {target : ℕ}
    (hlt : target < 29120) (hA5 : 60 ≠ target) (hA6 : 360 ≠ target) (hA7 : 2520 ≠ target)
    (hPSL3 : 5616 ≠ target) (hPSU3 : 6048 ≠ target)
    (ht : ∀ n : ℕ, 4 ≤ n → n ≤ 35 → n * (n ^ 2 - 1) ≠ target ∧ n * (n ^ 2 - 1) ≠ 2 * target)
    (hbig : 2 * target < 36 * (36 ^ 2 - 1))
    {i : TauCeti.CFSGIndex} (hi : i.IsThompsonNGroupLiteralSixIndex) :
    i.expectedOrder ≠ target :=
  match i, hi with
  | .alternating _ _, Or.inl rfl => by
      simpa [TauCeti.CFSGIndex.expectedOrder_alternating, Nat.factorial] using hA5
  | .alternating _ _, Or.inr (Or.inl rfl) => by
      simpa [TauCeti.CFSGIndex.expectedOrder_alternating, Nat.factorial] using hA6
  | .alternating _ _, Or.inr (Or.inr rfl) => by
      simpa [TauCeti.CFSGIndex.expectedOrder_alternating, Nat.factorial] using hA7
  | .lie ⟨.A 1 q, hv⟩, _ => by
      simp only [TauCeti.CFSGIndex.expectedOrder_lie, TauCeti.ValidLieTypeIndex.expectedOrder_mk,
        TauCeti.LieTypeIndex.chevalleyOrder_A, TauCeti.LieTypeIndex.centerOrder_A,
        show Finset.Icc 2 (1 + 1) = {2} by decide, Finset.prod_singleton,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, pow_one]
      have hq4 : 4 ≤ q.card :=
        ((TauCeti.LieTypeIndex.inStandardRange_iff _).mp
          ((TauCeti.LieTypeIndex.valid_iff _).mp hv).1).2 rfl
      exact psl2_expectedOrder_ne_of_target hq4 ht hbig
  | .lie ⟨.A 2 q, _⟩, hq3 => by
      have hq : q.card = 3 := hq3
      simp only [TauCeti.CFSGIndex.expectedOrder_lie, TauCeti.ValidLieTypeIndex.expectedOrder_mk,
        TauCeti.LieTypeIndex.chevalleyOrder_A, TauCeti.LieTypeIndex.centerOrder_A, hq,
        show Finset.Icc 2 (2 + 1) = {2, 3} by decide, Finset.prod_pair (by decide : 2 ≠ 3)]
      simpa using hPSL3
  | .lie ⟨.twistedA 2 q, _⟩, hq3 => by
      have hq : q.card = 3 := hq3
      simp only [TauCeti.CFSGIndex.expectedOrder_lie, TauCeti.ValidLieTypeIndex.expectedOrder_mk,
        TauCeti.LieTypeIndex.chevalleyOrder_twistedA, TauCeti.LieTypeIndex.centerOrder_twistedA,
        hq, show Finset.Icc 2 (2 + 1) = {2, 3} by decide, Finset.prod_pair (by decide : 2 ≠ 3),
        show Even 2 by decide, show ¬ Even 3 by decide, ↓reduceIte]
      simpa using hPSU3
  | .lie ⟨.suzuki m, hv⟩, _ => by
      have hm : 1 ≤ m :=
        (TauCeti.LieTypeIndex.inStandardRange_iff _).mp ((TauCeti.LieTypeIndex.valid_iff _).mp hv).1
      simp only [TauCeti.CFSGIndex.expectedOrder_lie, TauCeti.ValidLieTypeIndex.expectedOrder_mk,
        TauCeti.LieTypeIndex.chevalleyOrder_suzuki, TauCeti.LieTypeIndex.centerOrder_suzuki,
        Nat.div_one]
      have h8 : 8 ≤ 2 ^ (2 * m + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ 2 * m + 1)
      have h64 : 64 ≤ (2 ^ (2 * m + 1)) ^ 2 := by nlinarith
      have hprod : 64 * 65 * 7 ≤
          (2 ^ (2 * m + 1)) ^ 2 * ((2 ^ (2 * m + 1)) ^ 2 + 1) * (2 ^ (2 * m + 1) - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul h64 (by omega)) (by omega)
      omega
  | .lie ⟨.tits, _⟩, _ => by
      simp only [TauCeti.CFSGIndex.expectedOrder_lie, TauCeti.ValidLieTypeIndex.expectedOrder_mk,
        TauCeti.LieTypeIndex.chevalleyOrder_tits, TauCeti.LieTypeIndex.centerOrder_tits]
      omega

/-- Under standard Lean axioms, order exclusion of $M_{11}$ from the literal six-family list: no
index in
`TauCeti.CFSGIndex.IsThompsonNGroupLiteralSixIndex` has expected order $7{,}920$. -/
theorem TauCeti.CFSGIndex.expectedOrder_ne_7920_of_isThompsonNGroupLiteralSixIndex
    {i : TauCeti.CFSGIndex} (hi : i.IsThompsonNGroupLiteralSixIndex) :
    i.expectedOrder ≠ 7920 :=
  expectedOrder_ne_of_isThompsonNGroupLiteralSixIndex (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun n _ _ ↦ by interval_cases n <;> decide) (by decide) hi

/-- Mathieu's sporadic simple group $M_{11}$ belongs to Thompson's seven-family $N$-group list. -/
theorem Group.isThompsonNGroupFamily_sporadic_M11 :
    Group.IsThompsonNGroupFamily TauCeti.SporadicName.M11.Group :=
  ⟨.sporadic .M11, Or.inr rfl, ⟨MulEquiv.refl _⟩⟩

/-- standard Lean axioms $M_{11}$ witness distinguishing Thompson's complete seven-family list
from the literal
six-family list: `TauCeti.SporadicName.M11.Group` is finite, nonabelian simple, of order $7{,}920$,
belongs to `Group.IsThompsonNGroupFamily`, and its order differs from `i.expectedOrder` for every
index in `TauCeti.CFSGIndex.IsThompsonNGroupLiteralSixIndex`. -/
theorem Group.isNonabelianSimple_and_expectedOrder_ne_literalSix_sporadic_M11 :
    Finite TauCeti.SporadicName.M11.Group ∧
      Group.IsNonabelianSimple TauCeti.SporadicName.M11.Group ∧
      Nat.card TauCeti.SporadicName.M11.Group = 7920 ∧
      Group.IsThompsonNGroupFamily TauCeti.SporadicName.M11.Group ∧
      ∀ i : TauCeti.CFSGIndex, i.IsThompsonNGroupLiteralSixIndex →
        i.expectedOrder ≠ Nat.card TauCeti.SporadicName.M11.Group := by
  have hcard : Nat.card TauCeti.SporadicName.M11.Group = 7920 := by
    simpa [TauCeti.CFSGIndex.expectedOrder_sporadic] using
      TauCeti.CFSGIndex.natCard_group_eq_expectedOrder_M11
  refine ⟨TauCeti.SporadicName.finite_group_M11, inferInstance, hcard,
    Group.isThompsonNGroupFamily_sporadic_M11, fun i hi ↦ ?_⟩
  rw [hcard]
  exact TauCeti.CFSGIndex.expectedOrder_ne_7920_of_isThompsonNGroupLiteralSixIndex hi

/-- Base-case witness 1 (for both classification statements): $A_5$ is finite, minimal simple,
an $N$-group, and belongs to both `Group.IsThompsonMinimalSimpleFamily` and
`Group.IsThompsonNGroupFamily`. -/
theorem Group.isMinimalSimple_and_isThompsonMinimalSimpleFamily_alternatingGroup_fin_five :
    Finite (alternatingGroup (Fin 5)) ∧
      Group.IsMinimalSimple (alternatingGroup (Fin 5)) ∧
      Group.IsNGroup (alternatingGroup (Fin 5)) ∧
      Group.IsThompsonMinimalSimpleFamily (alternatingGroup (Fin 5)) ∧
      Group.IsThompsonNGroupFamily (alternatingGroup (Fin 5)) := by
  have hms : Group.IsThompsonMinimalSimpleFamily (alternatingGroup (Fin 5)) :=
    ⟨.alternating 5 (by decide), rfl, ⟨MulEquiv.refl _⟩⟩
  exact ⟨inferInstance, inferInstance, inferInstance, hms, hms.isThompsonNGroupFamily⟩

/-- Unconditional (under standard Lean axioms) solvability of every finite group of order $24$, via
the left-coset
permutation action on a Sylow $2$-subgroup of index $3$. -/
theorem Group.isSolvable_of_natCard_eq_twenty_four {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 24) : Group.IsSolvable G := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
  have hfact : (Nat.card G).factorization 2 = 3 := by
    rw [hcard, show (24 : ℕ) = 2 ^ 3 * 3 by decide,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization]; simp
  have hPcard : Nat.card ↥(P : Subgroup G) = 8 := by simpa [hfact] using P.card_eq_multiplicity
  have hidx : (P : Subgroup G).index = 3 := by
    have hm := (P : Subgroup G).card_mul_index; rw [hPcard, hcard] at hm; omega
  let φ : G →* Equiv.Perm (G ⧸ (P : Subgroup G)) := MulAction.toPermHom G (G ⧸ (P : Subgroup G))
  have hker : φ.ker ≤ (P : Subgroup G).subtype.range := by
    rw [Subgroup.range_subtype, ← Subgroup.normalCore_eq_ker]; exact (P : Subgroup G).normalCore_le
  have : Group.IsSolvable ↥(P : Subgroup G) := by have := P.isPGroup.isNilpotent; infer_instance
  have hperm_card : Nat.card (Equiv.Perm (G ⧸ (P : Subgroup G))) = 2 * 3 := by
    let _ := Fintype.ofFinite (G ⧸ (P : Subgroup G))
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
      ← (P : Subgroup G).index_eq_card, hidx]; decide
  have : Group.IsSolvable (Equiv.Perm (G ⧸ (P : Subgroup G))) :=
    Group.isSolvable_of_natCard_eq_prime_mul_prime Nat.prime_two Nat.prime_three hperm_card
  exact Group.isSolvable_of_ker_le_range (P : Subgroup G).subtype φ hker

/-- Base-case witness 2 (for both classification statements): the Lie-type group
$A_1(7) \cong \mathrm{PSL}_2(\mathbb{F}_7)$ of order $168$ is finite, minimal simple, an
$N$-group, and belongs to both `Group.IsThompsonMinimalSimpleFamily` and
`Group.IsThompsonNGroupFamily`. -/
theorem Group.isMinimalSimple_and_isThompsonMinimalSimpleFamily_A_one_seven :
    let q7 : TauCeti.PrimePower := ⟨7, 1, by decide, by decide⟩
    let hv7 : (TauCeti.LieTypeIndex.A 1 q7).Valid := by
      rw [TauCeti.LieTypeIndex.valid_iff, TauCeti.LieTypeIndex.inStandardRange_iff,
        TauCeti.LieTypeIndex.isDuplicateRepresentative_iff]; simp [q7]
    let G7 := TauCeti.ValidLieTypeIndex.Group ⟨.A 1 q7, hv7⟩
    Finite G7 ∧ Nat.card G7 = 168 ∧ Group.IsMinimalSimple G7 ∧ Group.IsNGroup G7 ∧
      Group.IsThompsonMinimalSimpleFamily G7 ∧ Group.IsThompsonNGroupFamily G7 := by
  intro q7 hv7 G7
  have hfin : Finite G7 := inferInstance
  have hns : Group.IsNonabelianSimple G7 := TauCeti.ValidLieTypeIndex.isNonabelianSimple_A hv7
  have hcard : Nat.card G7 = 168 := by
    rw [natCard_validLieTypeIndex_A_one hv7, TauCeti.PrimePower.card_def]; decide
  have hmin : Group.IsMinimalSimple G7 := by
    refine ⟨hfin, fun H hH ↦ ?_⟩
    classical
    let φ : G7 →* Equiv.Perm (G7 ⧸ H) := MulAction.toPermHom G7 (G7 ⧸ H)
    have hker_bot : φ.ker = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker).resolve_right fun htop ↦
        hH.not_ge (htop ▸ (Subgroup.normalCore_eq_ker H ▸ H.normalCore_le))
    have hdvd_fact : 168 ∣ H.index.factorial := by
      have hdvd_perm := Subgroup.card_dvd_of_injective φ (φ.ker_eq_bot_iff.mp hker_bot)
      let _ := Fintype.ofFinite (G7 ⧸ H)
      rwa [hcard, Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
        ← H.index_eq_card] at hdvd_perm
    have hmul : Nat.card ↥H * H.index = 168 := H.card_mul_index.trans hcard
    have hidx_gt1 : 1 < H.index := by
      by_contra hle; have := H.index_ne_zero_of_finite; exact hH.ne (H.index_eq_one.mp (by omega))
    have hidx_ge7 : 7 ≤ H.index := by
      by_contra hlt7; interval_cases hidx_val : H.index <;> revert hdvd_fact <;> decide
    have hcard_pos : 0 < Nat.card ↥H := Nat.card_pos
    have hcard_le24 : Nat.card ↥H ≤ 24 := by nlinarith
    have hcard_dvd168 : Nat.card ↥H ∣ 168 := ⟨H.index, hmul.symm⟩
    interval_cases hc : Nat.card ↥H <;>
      first
      | exact False.elim ((by decide : ¬ _ ∣ 168) hcard_dvd168)
      | exact Group.isSolvable_of_natCard_eq_prime_pow Nat.prime_two (k := 0) hc
      | exact Group.isSolvable_of_natCard_eq_prime_pow Nat.prime_two (k := 1) hc
      | exact Group.isSolvable_of_natCard_eq_prime_pow Nat.prime_three (k := 1) hc
      | exact Group.isSolvable_of_natCard_eq_prime_pow Nat.prime_two (k := 2) hc
      | exact Group.isSolvable_of_natCard_eq_prime_mul_prime Nat.prime_two Nat.prime_three hc
      | exact Group.isSolvable_of_natCard_eq_prime_pow (p := 7) (by decide) (k := 1) hc
      | exact Group.isSolvable_of_natCard_eq_prime_pow Nat.prime_two (k := 3) hc
      | exact Group.isSolvable_of_natCard_eq_prime_sq_mul_prime Nat.prime_two Nat.prime_three hc
      | exact Group.isSolvable_of_natCard_eq_prime_mul_prime Nat.prime_two (q := 7) (by decide) hc
      | exact Group.isSolvable_of_natCard_eq_prime_mul_prime Nat.prime_three (q := 7) (by decide) hc
      | exact Group.isSolvable_of_natCard_eq_twenty_four hc
  have hng : Group.IsNGroup G7 := @Group.IsMinimalSimple.instIsNGroup G7 _ hmin
  have hfam : Group.IsThompsonMinimalSimpleFamily G7 :=
    ⟨.lie ⟨.A 1 q7, hv7⟩, Or.inr (Or.inr ⟨rfl, by decide, by decide⟩), ⟨MulEquiv.refl _⟩⟩
  exact ⟨hfin, hcard, hmin, hng, hfam, hfam.isThompsonNGroupFamily⟩

private noncomputable def embedAltFiveIntoFin {n : ℕ} (hn : 5 ≤ n) :
    alternatingGroup (Fin 5) →* alternatingGroup (Fin n) :=
  { toFun := fun g ↦
      ⟨Equiv.Perm.extendDomain g.1
          (Equiv.ofInjective (Fin.castLE hn) (Fin.castLE_injective hn)), by
        rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_extendDomain]
        exact Equiv.Perm.mem_alternatingGroup.mp g.2⟩
    map_one' := Subtype.ext (by simp)
    map_mul' := fun a b ↦ Subtype.ext (by ext x; simp [Equiv.Perm.extendDomain_mul]) }

private lemma embedAltFiveIntoFin_injective {n : ℕ} (hn : 5 ≤ n) :
    Function.Injective (embedAltFiveIntoFin hn) := fun a b hab ↦
  Subtype.ext <| Equiv.ext fun i ↦ by
    have hi := congrArg (fun g : alternatingGroup (Fin n) ↦ g.1 (Fin.castLE hn i)) hab
    simp only [embedAltFiveIntoFin, MonoidHom.coe_mk, OneHom.coe_mk] at hi
    have h1 := Equiv.Perm.extendDomain_apply_image a.1
      (Equiv.ofInjective (Fin.castLE hn) (Fin.castLE_injective hn)) i
    have h2 := Equiv.Perm.extendDomain_apply_image b.1
      (Equiv.ofInjective (Fin.castLE hn) (Fin.castLE_injective hn)) i
    exact Fin.castLE_injective hn (h1.symm.trans (hi.trans h2))

private lemma psl2_div_ne_360_of_ge_eleven {q : ℕ} (hq : 11 ≤ q) :
    q * (q ^ 2 - 1) / Nat.gcd 2 (q - 1) ≠ 360 := by
  intro h
  have hgcd_le : Nat.gcd 2 (q - 1) ≤ 2 := Nat.gcd_le_left _ (by decide)
  have hmod := Nat.mod_lt (q * (q ^ 2 - 1)) (Nat.gcd_pos_of_pos_left (q - 1) (by decide : 0 < 2))
  have hdm := Nat.div_add_mod (q * (q ^ 2 - 1)) (Nat.gcd 2 (q - 1))
  rw [h] at hdm
  have hbig : 11 * 120 ≤ q * (q ^ 2 - 1) :=
    Nat.mul_le_mul hq (Nat.sub_le_sub_right (Nat.pow_le_pow_left hq 2) 1)
  nlinarith

/-- Hypothesis-sharpness counterexample for `Group.ThompsonMinimalSimpleClassificationStatement`
(weakening `IsMinimalSimple` to `IsNonabelianSimple`): $A_6$ (order $360$) is finite and
nonabelian simple, is not minimal simple (containing a proper subgroup isomorphic to $A_5$), does
not belong to `Group.IsThompsonMinimalSimpleFamily`, and yet belongs to
`Group.IsThompsonNGroupFamily` (via $A_6 \cong \mathrm{PSL}_2(\mathbb{F}_9)$). -/
theorem alternatingGroup.not_isMinimalSimple_and_not_isThompsonMinimalSimple_fin_six :
    Finite (alternatingGroup (Fin 6)) ∧
      Group.IsNonabelianSimple (alternatingGroup (Fin 6)) ∧
      ¬ Group.IsMinimalSimple (alternatingGroup (Fin 6)) ∧
      ¬ Group.IsThompsonMinimalSimpleFamily (alternatingGroup (Fin 6)) ∧
      Group.IsThompsonNGroupFamily (alternatingGroup (Fin 6)) := by
  have hns : Group.IsNonabelianSimple (alternatingGroup (Fin 6)) :=
    TauCeti.CFSGIndex.instIsNonabelianSimpleAlternating 6 (by decide)
  have hcard6 : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have hnot_min : ¬ Group.IsMinimalSimple (alternatingGroup (Fin 6)) := fun hmin ↦ by
    let f := embedAltFiveIntoFin (n := 6) (by decide)
    have hf_inj := embedAltFiveIntoFin_injective (n := 6) (by decide)
    have hlt : f.range < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
      have hbij : Function.Bijective f.rangeRestrict :=
        ⟨fun a b h ↦ hf_inj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
      have h60 : Nat.card ↥f.range = 60 := by
        rw [← Nat.card_congr (Equiv.ofBijective _ hbij)]; exact alternatingGroup.natCard_fin_five
      have h360 : Nat.card ↥f.range = 360 := by rw [htop, Subgroup.card_top, hcard6]
      omega
    have := hmin.isSolvable_of_lt_top hlt
    exact alternatingGroup.not_isSolvable_fin_five
      (Group.isSolvable_of_isSolvable_injective (f := f.rangeRestrict) fun a b h ↦
        hf_inj (congrArg Subtype.val h))
  have hnot_fam : ¬ Group.IsThompsonMinimalSimpleFamily (alternatingGroup (Fin 6)) := by
    rintro ⟨i, hi, ⟨e⟩⟩
    have hcard_i : Nat.card i.Group = 360 := (Nat.card_congr e.toEquiv).symm.trans hcard6
    exact match i, hi, hcard_i with
      | .alternating _ _, rfl, hcard_i => by
          rw [alternatingGroup.natCard_fin_five] at hcard_i; omega
      | .lie ⟨.A 1 q, hv⟩, hi, hcard_i => by
          rw [natCard_validLieTypeIndex_A_one hv] at hcard_i
          have hndup := ((TauCeti.LieTypeIndex.valid_iff _).mp hv).2
          simp only [TauCeti.LieTypeIndex.isDuplicateRepresentative_iff, true_and] at hndup
          rcases hi with ⟨hp2, hexp⟩ | ⟨hp3, hexp, hodd⟩ | ⟨he1, hgt3, _⟩
          · have hq_ge8 : 8 ≤ q.card := by
              rw [TauCeti.PrimePower.card_def, hp2]
              have hne2 : q.exponent ≠ 2 := fun h2 ↦
                hndup (Or.inl (Or.inl (by simp [TauCeti.PrimePower.card_def, hp2, h2])))
              have hge3 : 3 ≤ q.exponent := by have := hexp.two_le; omega
              simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge3
            have hgcd : Nat.gcd 2 (q.card - 1) = 1 := by
              have h2dvd : 2 ∣ q.card := by
                rw [TauCeti.PrimePower.card_def, hp2]; exact dvd_pow_self 2 q.exponent_pos.ne'
              exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).gcd_eq_one
            rw [hgcd, Nat.div_one] at hcard_i
            have hbig : 8 * 63 ≤ q.card * (q.card ^ 2 - 1) :=
              Nat.mul_le_mul hq_ge8 (Nat.sub_le_sub_right (Nat.pow_le_pow_left hq_ge8 2) 1)
            omega
          · have hq_ge27 : 27 ≤ q.card := by
              rw [TauCeti.PrimePower.card_def, hp3]
              have hne2 : q.exponent ≠ 2 := fun h2 ↦ by
                rw [h2] at hodd; exact absurd hodd (by decide)
              have hge3 : 3 ≤ q.exponent := by have := hexp.two_le; omega
              simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hge3
            exact psl2_div_ne_360_of_ge_eleven (by omega) hcard_i
          · have hq_eq : q.card = q.p := by rw [TauCeti.PrimePower.card_def, he1, pow_one]
            rw [hq_eq] at hcard_i
            have hne9 : q.p ≠ 9 := fun h9 ↦ absurd (h9 ▸ q.prime_p) (by decide)
            by_cases hle10 : q.p ≤ 10
            · interval_cases hp_val : q.p <;> first | exact hne9 rfl | (revert hcard_i; decide)
            · exact psl2_div_ne_360_of_ge_eleven (by omega) hcard_i
      | .lie ⟨.A 2 q, hv⟩, hq3, hcard_i => by
          rw [natCard_validLieTypeIndex_A_two_three hv hq3] at hcard_i; omega
      | .lie ⟨.suzuki m, hv⟩, _, hcard_i => by
          have h64 := sixty_four_dvd_natCard_validLieTypeIndex_suzuki hv
          rw [hcard_i] at h64; exact absurd h64 (by decide)
  exact ⟨inferInstance, hns, hnot_min, hnot_fam,
    ⟨.alternating 6 (by decide), Or.inl (Or.inr (Or.inl rfl)), ⟨MulEquiv.refl _⟩⟩⟩

/-- Hypothesis-sharpness counterexample for `Group.ThompsonNGroupClassificationStatement`
(weakening `IsNonabelianSimple` to `IsSimpleGroup`):
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ is finite, simple, and an $N$-group, is not
nonabelian simple, and does not belong to `Group.IsThompsonNGroupFamily`. -/
theorem Group.isNGroup_and_not_isThompsonNGroupFamily_multiplicative_zmod_two :
    Finite (Multiplicative (ZMod 2)) ∧
      IsSimpleGroup (Multiplicative (ZMod 2)) ∧
      Group.IsNGroup (Multiplicative (ZMod 2)) ∧
      ¬ Group.IsNonabelianSimple (Multiplicative (ZMod 2)) ∧
      ¬ Group.IsThompsonNGroupFamily (Multiplicative (ZMod 2)) := by
  have hcyc : Group.IsPrimeCyclicSimple (Multiplicative (ZMod 2)) :=
    TauCeti.CFSGIndex.isPrimeCyclicSimple_cyclic 2 Nat.prime_two
  exact ⟨inferInstance, hcyc.isSimpleGroup, Group.IsNGroup.of_isSolvable _,
    fun hns ↦ Group.not_isPrimeCyclicSimple_and_isNonabelianSimple _ ⟨hcyc, hns⟩,
    fun hfam ↦ hfam.not_isPrimeCyclicSimple hcyc⟩

/-- Hypothesis-sharpness counterexample for dropping `[Finite G]` in both Thompson
classification statements: `FreeGroup (Fin 2)` is infinite, non-solvable, and belongs to neither
`Group.IsThompsonNGroupFamily` nor `Group.IsThompsonMinimalSimpleFamily`. -/
theorem FreeGroup.infinite_and_not_isThompsonNGroupFamily_fin_two :
    Infinite (FreeGroup (Fin 2)) ∧
      ¬ Group.IsSolvable (FreeGroup (Fin 2)) ∧
      ¬ Group.IsThompsonNGroupFamily (FreeGroup (Fin 2)) ∧
      ¬ Group.IsThompsonMinimalSimpleFamily (FreeGroup (Fin 2)) := by
  have hinf := FreeGroup.not_exists_orderOf_eq_two_and_not_isSolvable_fin_two.1
  have hnsolv := FreeGroup.not_exists_orderOf_eq_two_and_not_isSolvable_fin_two.2.2
  have hnotN : ¬ Group.IsThompsonNGroupFamily (FreeGroup (Fin 2)) :=
    fun h ↦ hinf.not_finite h.finite
  exact ⟨hinf, hnsolv, hnotN, fun h ↦ hnotN h.isThompsonNGroupFamily⟩

/-- Hypothesis-sharpness counterexample for `Group.ThompsonNGroupClassificationStatement`
(dropping `IsNGroup` while retaining finiteness and nonabelian simplicity): $A_8$ is finite and
nonabelian simple, is not an $N$-group (the $3$-cycle $(5\,6\,7)$ generates a nontrivial solvable
subgroup whose normalizer contains a copy of $A_5$ acting on $\{0, 1, 2, 3, 4\}$), and its order
$20{,}160$ differs from `i.expectedOrder` for every index in
`TauCeti.CFSGIndex.IsThompsonNGroupIndex`. -/
theorem alternatingGroup.not_isNGroup_and_expectedOrder_ne_fin_eight :
    Finite (alternatingGroup (Fin 8)) ∧
      Group.IsNonabelianSimple (alternatingGroup (Fin 8)) ∧
      ¬ Group.IsNGroup (alternatingGroup (Fin 8)) ∧
      ∀ i : TauCeti.CFSGIndex, i.IsThompsonNGroupIndex →
        i.expectedOrder ≠ Nat.card (alternatingGroup (Fin 8)) := by
  have hns : Group.IsNonabelianSimple (alternatingGroup (Fin 8)) :=
    TauCeti.CFSGIndex.instIsNonabelianSimpleAlternating 8 (by decide)
  have hcard8 : Nat.card (alternatingGroup (Fin 8)) = 20160 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have hnotN : ¬ Group.IsNGroup (alternatingGroup (Fin 8)) := fun hN ↦ by
    let c : alternatingGroup (Fin 8) :=
      ⟨Equiv.swap (5 : Fin 8) 6 * Equiv.swap (6 : Fin 8) 7, by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul,
          Equiv.Perm.sign_swap (by decide : (5 : Fin 8) ≠ 6),
          Equiv.Perm.sign_swap (by decide : (6 : Fin 8) ≠ 7)]; decide⟩
    let S : Subgroup (alternatingGroup (Fin 8)) := Subgroup.zpowers c
    have hS_ne : S ≠ ⊥ := fun hbot ↦ by
      have hc1 : c = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers c)
      exact absurd (congrArg (fun g : alternatingGroup (Fin 8) ↦ g.1 5) hc1) (by decide)
    have hnorm_solv := hN.isSolvable_normalizer hS_ne inferInstance
    let f := embedAltFiveIntoFin (n := 8) (by decide)
    have hcomm : ∀ a : alternatingGroup (Fin 5), f a * c = c * f a := fun a ↦
      Subtype.ext <| Equiv.ext fun x ↦ by
        have hf_fix : ∀ y : Fin 8, 5 ≤ y.1 → (f a).1 y = y := fun y hy ↦
          Equiv.Perm.extendDomain_apply_not_subtype a.1
            (Equiv.ofInjective (Fin.castLE (by decide : 5 ≤ 8))
              (Fin.castLE_injective (by decide : 5 ≤ 8))) fun ⟨k, hk⟩ ↦ by
            have hklt : k.1 < 5 := k.2; have hxeq : k.1 = y.1 := congrArg Fin.val hk; omega
        have hc_fix : ∀ y : Fin 8, y.1 < 5 → c.1 y = y := fun y ↦ by fin_cases y <;> decide
        by_cases hx : x.1 < 5
        · have hfx : ((f a).1 x).1 < 5 := by
            have hx' : x = Fin.castLE (by decide : 5 ≤ 8) ⟨x.1, hx⟩ := rfl
            have happ : (f a).1 (Fin.castLE (by decide : 5 ≤ 8) ⟨x.1, hx⟩) =
                Fin.castLE (by decide : 5 ≤ 8) (a.1 ⟨x.1, hx⟩) :=
              Equiv.Perm.extendDomain_apply_image a.1
                (Equiv.ofInjective (Fin.castLE (by decide : 5 ≤ 8))
                  (Fin.castLE_injective (by decide : 5 ≤ 8))) ⟨x.1, hx⟩
            rw [hx', happ]; exact (a.1 ⟨x.1, hx⟩).2
          simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, hc_fix x hx,
            hc_fix ((f a).1 x) hfx]
        · have hx5 : 5 ≤ x.1 := by omega
          have hcx : 5 ≤ (c.1 x).1 := by revert hx5; fin_cases x <;> decide
          simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
            hf_fix x hx5, hf_fix (c.1 x) hcx]
    have hf_norm : ∀ a : alternatingGroup (Fin 5),
        f a ∈ Subgroup.normalizer (S : Set (alternatingGroup (Fin 8))) := fun a ↦ by
      refine Subgroup.mem_normalizer_iff.mpr fun g ↦ ?_
      have hcomm_S : ∀ h ∈ S, f a * h = h * f a := by
        rintro _ ⟨k, rfl⟩; exact (Commute.zpow_right (hcomm a) k).eq
      refine ⟨fun hg ↦ by rw [hcomm_S g hg, mul_inv_cancel_right]; exact hg, fun hg ↦ ?_⟩
      have h2 : f a * g * (f a)⁻¹ = g := by
        have := congrArg (fun z ↦ (f a)⁻¹ * z) (hcomm_S (f a * g * (f a)⁻¹) hg)
        simpa [mul_assoc] using this
      exact h2 ▸ hg
    exact alternatingGroup.not_isSolvable_fin_five
      (Group.isSolvable_of_isSolvable_injective (f := f.codRestrict _ hf_norm) fun a b h ↦
        embedAltFiveIntoFin_injective (n := 8) (by decide) (congrArg Subtype.val h))
  refine ⟨inferInstance, hns, hnotN, fun i hi ↦ ?_⟩
  rw [hcard8]
  rcases hi with h6 | rfl
  · exact expectedOrder_ne_of_isThompsonNGroupLiteralSixIndex (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun n _ _ ↦ by interval_cases n <;> decide)
      (by decide) h6
  · simp only [TauCeti.CFSGIndex.expectedOrder_sporadic, TauCeti.SporadicName.expectedOrder_M11]
    decide

end StandardAxiomsWitnesses

/-! ### 4. Family-membership refutations -/

section ThompsonMegatheorems

/-- Refutation of the literal six-family list on Mathieu's sporadic simple group $M_{11}$. -/
@[megatheorem_corollary]
theorem Group.not_isThompsonNGroupLiteralSixFamily_sporadic_M11 :
    ¬ Group.IsThompsonNGroupLiteralSixFamily TauCeti.SporadicName.M11.Group := by
  rintro ⟨i, hi, ⟨e⟩⟩
  have hcard : i.expectedOrder = Nat.card TauCeti.SporadicName.M11.Group := by
    rw [← i.natCard_group_eq_expectedOrder, Nat.card_congr e.toEquiv]
  exact Group.isNonabelianSimple_and_expectedOrder_ne_literalSix_sporadic_M11.2.2.2.2 i hi hcard

/-- Refutation of Thompson's seven-family $N$-group membership on $A_8$. -/
@[megatheorem_corollary]
theorem alternatingGroup.not_isThompsonNGroupFamily_fin_eight :
    ¬ Group.IsThompsonNGroupFamily (alternatingGroup (Fin 8)) := by
  rintro ⟨i, hi, ⟨e⟩⟩
  have hcard : i.expectedOrder = Nat.card (alternatingGroup (Fin 8)) := by
    rw [← i.natCard_group_eq_expectedOrder, Nat.card_congr e.toEquiv]
  exact alternatingGroup.not_isNGroup_and_expectedOrder_ne_fin_eight.2.2.2 i hi hcard

end ThompsonMegatheorems
