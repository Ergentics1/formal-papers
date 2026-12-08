module

public import PaperLib.Dynamics.FixedPoints.Defs
public import PaperLib.Dynamics.FixedPoints.RealDegree
public import PaperLib.RepresentationTheory.BurnsideRing.Multiplication
public import PaperLib.Topology.Separation.EquivariantKuratowski
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
import PaperLib.Dynamics.FixedPoints.Linearization
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Equivariant Brouwer Degree Theory, Regular Normal Maps, and Burnside Recurrence

This module develops the axiomatic foundation of the $G$-equivariant Brouwer degree valued in the
Burnside ring $A(G)$ of a finite group $G$: the $H$-fixed submodule `Dynamics.fixedSubmodule`,
admissible $G$-pairs (`Dynamics.IsAdmissibleGPair`) and $G$-homotopies
(`Dynamics.IsAdmissibleGHomotopy`) with boundary approximation stability, normal
(`Dynamics.IsNormalIn`) and regular normal (`Dynamics.IsRegularNormalMap`) $C^1$ equivariant maps,
mark-additive splitting and upward vanishing of `BurnsideRing.ofMarks`, axiomatic $G$-equivariant
degree theories (`Dynamics.EquivariantDegreeTheory`) anchored to classical `BrouwerDegreeTheory` on
all fixed-point submodules $V^H$, suspension, multiplicativity, uniqueness via Burnside recurrence,
and concrete Brouwer-backed realizations on zero-dimensional representations
(`Dynamics.subsingletonEquivariantDegreeTheory`) and for $G = \mathbb{Z}^\times$ acting on
$\mathbb{R}$ (`Dynamics.unitsIntRealEquivariantDegreeTheory`).

## Main declarations

- `Dynamics.fixedSubmodule`: the $H$-fixed submodule $V^H \le V$ of a linear $G$-representation.
- `Dynamics.IsAdmissibleGPair`, `Dynamics.IsAdmissibleGHomotopy`,
  `Dynamics.isAdmissibleGHomotopy_linear_of_norm_sub_lt`,
  `Dynamics.isAdmissibleGPair_of_norm_sub_lt`: admissible $G$-pairs, admissible $G$-homotopies,
  and stability under equivariant boundary approximations.
- `Dynamics.IsNormalIn`, `Dynamics.IsRegularNormalMap`, `Dynamics.isRegularNormalMap_id_ball`:
  normality in $(V^H)^\perp$ near zeros and regular normal $C^1$ equivariant maps.
- `BurnsideRing.ofMarks_add_mark`, `BurnsideRing.ofMarks_add_of_mark_eq`,
  `BurnsideRing.ofMarks_sum_of_mark_eq`, `BurnsideRing.coeff_eq_zero_of_recurrence_of_forall_ge`:
  mark-shift additivity and upward vanishing of the Burnside downward recurrence operator.
- `Dynamics.EquivariantDegreeTheory`, `Dynamics.EquivariantDegreeTheory.ofBrouwerFixed`,
  `Dynamics.SatisfiesSuspension`, `Dynamics.SatisfiesMultiplicativity`,
  `Dynamics.equivariantDegree_unique_of_recurrence`,
  `Dynamics.subsingletonEquivariantDegreeTheory`,
  `Dynamics.unitsIntRealEquivariantDegreeTheory`,
  `Dynamics.unitsIntRealEquivariantDegreeTheory_unique`:
  Brouwer-backed axiomatic $G$-equivariant degree theories valued in $A(G)$, uniqueness via
  Burnside recurrence, and genuine concrete realizations including the antipodal reflection
  $(-\mathrm{Id}_{\mathbb{R}}, B_1(0))$ and free-orbit cubic witness on $\mathbb{R}$.
-/
@[expose] public section
namespace MulAction
/-- Pointwise sum of two $G$-equivariant maps into a distributive $G$-module is $G$-equivariant. -/
theorem IsEquivariant.add {G X V : Type*} [SMul G X] [AddZeroClass V] [DistribSMul G V]
    {f₁ f₂ : X → V} (hf₁ : IsEquivariant G f₁) (hf₂ : IsEquivariant G f₂) :
    IsEquivariant G (fun x ↦ f₁ x + f₂ x) := by
  rw [isEquivariant_iff] at hf₁ hf₂ ⊢
  exact fun g x ↦ by rw [hf₁ g x, hf₂ g x, smul_add]

/-- Pointwise negation of a $G$-equivariant map into an additive group with distributive $G$-action
is $G$-equivariant. -/
theorem IsEquivariant.neg {G X V : Type*} [Monoid G] [SMul G X] [AddGroup V] [DistribMulAction G V]
    {f : X → V} (hf : IsEquivariant G f) : IsEquivariant G (fun x ↦ -f x) := by
  rw [isEquivariant_iff] at hf ⊢
  exact fun g x ↦ by rw [hf g x, smul_neg]

/-- Pointwise difference of two $G$-equivariant maps into an additive group with distributive
$G$-action is $G$-equivariant. -/
theorem IsEquivariant.sub {G X V : Type*} [Monoid G] [SMul G X] [AddGroup V] [DistribMulAction G V]
    {f₁ f₂ : X → V} (hf₁ : IsEquivariant G f₁) (hf₂ : IsEquivariant G f₂) :
    IsEquivariant G (fun x ↦ f₁ x - f₂ x) := by
  rw [isEquivariant_iff] at hf₁ hf₂ ⊢
  exact fun g x ↦ by rw [hf₁ g x, hf₂ g x, smul_sub]

/-- Scalar multiple of a $G$-equivariant map by $c \in R$ commuting with the $G$-action is
$G$-equivariant. -/
theorem IsEquivariant.smul {G R X V : Type*} [SMul G X] [SMul G V] [SMul R V]
    [SMulCommClass G R V] {f : X → V} (hf : IsEquivariant G f) (c : R) :
    IsEquivariant G (fun x ↦ c • f x) := by
  rw [isEquivariant_iff] at hf ⊢
  exact fun g x ↦ by rw [hf g x, smul_comm g c (f x)]
end MulAction
namespace BurnsideRing
section RecurrenceHelpers
variable {G : Type*} [Group G] [Finite G]
private lemma toFinset_lt_eq_filter [DecidableLT (OrbitType G)] (oL : OrbitType G) :
    {oK : OrbitType G | oL < oK}.toFinite.toFinset = Finset.univ.filter (oL < ·) := by
  ext oK; simp

private lemma orbitType_downward_ind {P : OrbitType G → Prop}
    (h : ∀ o : OrbitType G, (∀ oK : OrbitType G, o < oK → P oK) → P o) (oL : OrbitType G) :
    P oL := by
  suffices ∀ n : ℕ, ∀ o : OrbitType G, Nat.card G - o.card = n → P o from
    this (Nat.card G - oL.card) oL rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro o hn
    refine h o fun oK hoK ↦ ?_
    have := OrbitType.card_lt_of_lt hoK; have := OrbitType.card_le_card_group oK
    exact ih (Nat.card G - oK.card) (by omega) oK rfl

/-- Decidable-free form of the Burnside downward recurrence formula expressing `a.coeff oL` in terms
of `BurnsideRing.mark oL a` and `a.coeff oK` for `oL < oK`. -/
theorem coeff_eq_mark_sub_sum_toFinite (a : BurnsideRing G) (oL : OrbitType G) : a.coeff oL =
      (mark oL a - ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
        a.coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) /
      (oL.weylCard : ℤ) := by
  classical rw [toFinset_lt_eq_filter, coeff_eq_mark_sub_sum_div_weylCard]

/-- Decidable-free form of the downward recurrence formula for `(BurnsideRing.ofMarks m).coeff oL`.
-/
theorem coeff_ofMarks_recurrence_toFinite (m : OrbitType G → ℤ) (oL : OrbitType G) :
    (ofMarks m).coeff oL =
      (m oL - ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
        (ofMarks m).coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) /
      (oL.weylCard : ℤ) := by
  classical rw [toFinset_lt_eq_filter, coeff_ofMarks_recurrence]

/-- Adding the mark function `BurnsideRing.mark` evaluated at any Burnside ring element
$a \in A(G)$ to any mark table $m : \Phi(G) \to \mathbb{Z}$ shifts `BurnsideRing.ofMarks` by $a$. -/
theorem ofMarks_add_mark (m : OrbitType G → ℤ) (a : BurnsideRing G) :
    ofMarks (fun oL ↦ m oL + mark oL a) = ofMarks m + a := by
  classical
  refine ext_coeff (orbitType_downward_ind fun o ih ↦ ?_)
  have hsum :
      ∑ oK ∈ Finset.univ.filter (o < ·),
        (ofMarks (fun o' ↦ m o' + mark o' a)).coeff oK *
          (OrbitType.subconjugateCount o oK : ℤ) * (oK.weylCard : ℤ) =
      (∑ oK ∈ Finset.univ.filter (o < ·),
        (ofMarks m).coeff oK * (OrbitType.subconjugateCount o oK : ℤ) * (oK.weylCard : ℤ)) +
      (∑ oK ∈ Finset.univ.filter (o < ·),
        a.coeff oK * (OrbitType.subconjugateCount o oK : ℤ) * (oK.weylCard : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun oK hoK ↦ ?_
    rw [ih oK (Finset.mem_filter.mp hoK).2, coeff_add]; ring
  have hnum :
      m o + mark o a -
        ∑ oK ∈ Finset.univ.filter (o < ·),
          (ofMarks (fun o' ↦ m o' + mark o' a)).coeff oK *
            (OrbitType.subconjugateCount o oK : ℤ) * (oK.weylCard : ℤ) =
      (m o - ∑ oK ∈ Finset.univ.filter (o < ·),
        (ofMarks m).coeff oK * (OrbitType.subconjugateCount o oK : ℤ) * (oK.weylCard : ℤ)) +
        a.coeff o * (o.weylCard : ℤ) := by
    rw [hsum, mark_eq_coeff_mul_weylCard_add_sum a o]; ring
  have hw : (o.weylCard : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (ne_of_gt o.weylCard_pos)
  rw [coeff_ofMarks_recurrence, hnum, Int.add_mul_ediv_right _ _ hw,
    ← coeff_ofMarks_recurrence, coeff_add]

/-- If $m_2 : \Phi(G) \to \mathbb{Z}$ satisfies $\mathrm{mark}(\mathrm{ofMarks}(m_2)) = m_2$, then
`BurnsideRing.ofMarks` is additive on $m_1 + m_2$ for any $m_1 : \Phi(G) \to \mathbb{Z}$. -/
theorem ofMarks_add_of_mark_eq {m₁ m₂ : OrbitType G → ℤ}
    (hm₂ : ∀ oL, mark oL (ofMarks m₂) = m₂ oL) :
    ofMarks (fun oL ↦ m₁ oL + m₂ oL) = ofMarks m₁ + ofMarks m₂ := by
  have heq : (fun oL ↦ m₁ oL + m₂ oL) = fun oL ↦ m₁ oL + mark oL (ofMarks m₂) := by
    ext oL; rw [hm₂ oL]
  rw [heq, ofMarks_add_mark]

/-- If $m_2 : \Phi(G) \to \mathbb{Z}$ satisfies `BurnsideRing.IsMarkFunction`, then
`BurnsideRing.ofMarks` is additive on $m_1 + m_2$ for any $m_1 : \Phi(G) \to \mathbb{Z}$. -/
theorem ofMarks_add_of_isMarkFunction (m₁ m₂ : OrbitType G → ℤ) [IsMarkFunction m₂] :
    ofMarks (fun oL ↦ m₁ oL + m₂ oL) = ofMarks m₁ + ofMarks m₂ :=
  ofMarks_add_of_mark_eq mark_ofMarks

/-- Reconstructing from the constant zero mark function gives $0 \in A(G)$. -/
@[simp] theorem ofMarks_const_zero :
    ofMarks (fun _ : OrbitType G ↦ (0 : ℤ)) = 0 := by
  simpa using ofMarks_mark (0 : BurnsideRing G)

/-- Reconstructing from the constant one mark function gives $1 \in A(G)$. -/
@[simp] theorem ofMarks_const_one :
    ofMarks (fun _ : OrbitType G ↦ (1 : ℤ)) = 1 := by
  simpa using ofMarks_mark (1 : BurnsideRing G)

/-- Finite-sum additivity of `BurnsideRing.ofMarks` when each summand mark table $m_i$ ($i \in s$)
satisfies $\mathrm{mark}(\mathrm{ofMarks}(m_i)) = m_i$. -/
theorem ofMarks_sum_of_mark_eq {ι : Type*} (s : Finset ι) (m : ι → OrbitType G → ℤ)
    (hm : ∀ i ∈ s, ∀ oL, mark oL (ofMarks (m i)) = m i oL) :
    ofMarks (fun oL ↦ ∑ i ∈ s, m i oL) = ∑ i ∈ s, ofMarks (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun oL ↦ ∑ i ∈ insert a s, m i oL) = fun oL ↦ (∑ i ∈ s, m i oL) + m a oL := by
      ext oL; rw [Finset.sum_insert ha, add_comm]
    rw [hsum, ofMarks_add_of_mark_eq (hm a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hm i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha, add_comm]

/-- Downward recurrence vanishing above $o_0$: if $a \in A(G)$ satisfies the Burnside recurrence
with respect to $m$ and $m(o) = 0$ for all $o \ge o_0$, then $\mathrm{coeff}^{o_K}(a) = 0$ for all
$o_K \ge o_0$. -/
theorem coeff_eq_zero_of_recurrence_of_forall_ge
    {a : BurnsideRing G} {m : OrbitType G → ℤ} {o₀ oK : OrbitType G}
    (hrec : ∀ oL : OrbitType G, a.coeff oL =
      (m oL - ∑ oM ∈ {oM : OrbitType G | oL < oM}.toFinite.toFinset,
        a.coeff oM * (OrbitType.subconjugateCount oL oM : ℤ) * (oM.weylCard : ℤ)) /
      (oL.weylCard : ℤ))
    (hm : ∀ o : OrbitType G, o₀ ≤ o → m o = 0) (hle : o₀ ≤ oK) : a.coeff oK = 0 := by
  refine orbitType_downward_ind (P := fun o ↦ o₀ ≤ o → a.coeff o = 0)
    (fun o ih hle_o ↦ ?_) oK hle
  rw [hrec o, hm o hle_o]
  have hsum0 : (∑ oM ∈ {oM : OrbitType G | o < oM}.toFinite.toFinset,
      a.coeff oM * (OrbitType.subconjugateCount o oM : ℤ) * (oM.weylCard : ℤ)) = 0 :=
    Finset.sum_eq_zero fun oM hoM ↦ by
      have hoM' : o < oM := (Set.Finite.mem_toFinset _).mp hoM
      rw [ih oM hoM' (hle_o.trans hoM'.le), zero_mul, zero_mul]
  rw [hsum0, sub_zero, Int.zero_ediv]
end RecurrenceHelpers
end BurnsideRing
namespace Dynamics
section FixedSubmodule
variable (R : Type*) {G : Type*} [Semiring R] [Group G]
/-- The $H$-fixed $R$-submodule $V^H = \{v \in V \mid \forall g \in H,\, g \cdot v = v\}$ of an
$R$-module $V$ equipped with an $R$-linear action of a group $G$ and subgroup $H \le G$. -/
def fixedSubmodule (H : Subgroup G) (V : Type*) [AddCommMonoid V] [Module R V]
    [DistribMulAction G V] [SMulCommClass G R V] : Submodule R V where
  carrier := MulAction.fixedPointsSet H V
  add_mem' ha hb := by
    rw [MulAction.mem_fixedPointsSet_iff] at ha hb ⊢
    exact fun g hg ↦ by rw [smul_add, ha g hg, hb g hg]
  zero_mem' := MulAction.mem_fixedPointsSet_iff.mpr fun g _ ↦ smul_zero g
  smul_mem' r _ hx := by
    rw [MulAction.mem_fixedPointsSet_iff] at hx ⊢
    exact fun g hg ↦ by rw [smul_comm, hx g hg]

/-- Coercion of `Dynamics.fixedSubmodule` to `Set V` equals `MulAction.fixedPointsSet H V`. -/
@[simp] theorem coe_fixedSubmodule (H : Subgroup G) (V : Type*) [AddCommMonoid V] [Module R V]
    [DistribMulAction G V] [SMulCommClass G R V] :
    (fixedSubmodule R H V : Set V) = MulAction.fixedPointsSet H V := rfl

variable {R} in
/-- Membership characterization for `Dynamics.fixedSubmodule`. -/
@[simp, grind =]
theorem mem_fixedSubmodule_iff {H : Subgroup G} {V : Type*} [AddCommMonoid V] [Module R V]
    [DistribMulAction G V] [SMulCommClass G R V] {v : V} :
    v ∈ fixedSubmodule R H V ↔ ∀ g ∈ H, g • v = v := MulAction.mem_fixedPointsSet_iff

/-- The fixed submodule of the trivial subgroup `⊥` is the whole module `⊤`. -/
@[simp] theorem fixedSubmodule_bot (V : Type*) [AddCommMonoid V] [Module R V]
    [DistribMulAction G V] [SMulCommClass G R V] :
    fixedSubmodule R (⊥ : Subgroup G) V = ⊤ := by ext v; simp

variable {R} in
/-- Every $G$-equivariant map $f : V \to W$ maps $V^H$ into $W^H$ for every subgroup $H \le G$. -/
theorem _root_.MulAction.IsEquivariant.mapsTo_fixedSubmodule {V W : Type*}
    [AddCommMonoid V] [Module R V] [DistribMulAction G V] [SMulCommClass G R V]
    [AddCommMonoid W] [Module R W] [DistribMulAction G W] [SMulCommClass G R W]
    {f : V → W} (hf : MulAction.IsEquivariant G f) (H : Subgroup G)
    {v : V} (hv : v ∈ fixedSubmodule R H V) : f v ∈ fixedSubmodule R H W := by
  rw [mem_fixedSubmodule_iff] at hv ⊢
  exact fun g hg ↦ by rw [← MulAction.isEquivariant_iff.mp hf g v, hv g hg]
end FixedSubmodule
section AdmissibleGPairsDefs
/-- An admissible $G$-pair $(f, \Omega)$ in a pseudometric $G$-space $V$ with zero consists of an
open bounded $G$-invariant subset $\Omega \subseteq V$ and a $G$-equivariant map $f : V \to V$ that
is continuous on $\overline{\Omega}$ and has no zeros on $\partial \Omega$. -/
def IsAdmissibleGPair (G : Type*) [Group G] {V : Type*}
    [PseudoMetricSpace V] [Zero V] [MulAction G V] (f : V → V) (Ω : Set V) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ PaperLib.MulAction.IsInvariantSet G Ω ∧
    MulAction.IsEquivariant G f ∧ ContinuousOn f (closure Ω) ∧ ∀ x ∈ frontier Ω, f x ≠ 0

/-- Definitional equality for `Dynamics.IsAdmissibleGPair`. -/
theorem isAdmissibleGPair_def (G : Type*) [Group G] {V : Type*}
    [PseudoMetricSpace V] [Zero V] [MulAction G V] (f : V → V) (Ω : Set V) :
    IsAdmissibleGPair G f Ω = (IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      PaperLib.MulAction.IsInvariantSet G Ω ∧ MulAction.IsEquivariant G f ∧
      ContinuousOn f (closure Ω) ∧ ∀ x ∈ frontier Ω, f x ≠ 0) := rfl

/-- Characterization of `Dynamics.IsAdmissibleGPair`. -/
@[simp, grind =]
theorem isAdmissibleGPair_iff {G V : Type*} [Group G] [PseudoMetricSpace V] [Zero V]
    [MulAction G V] (f : V → V) (Ω : Set V) :
    IsAdmissibleGPair G f Ω ↔ IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      PaperLib.MulAction.IsInvariantSet G Ω ∧ MulAction.IsEquivariant G f ∧
      ContinuousOn f (closure Ω) ∧ ∀ x ∈ frontier Ω, f x ≠ 0 :=
  Iff.rfl

/-- An admissible $G$-homotopy $h : \mathbb{R} \to V \to V$ on $\Omega \subseteq V$ is a
one-parameter family such that $(h(t, \cdot), \Omega)$ is an admissible $G$-pair for every
$t \in [0, 1]$ and $(t, x) \mapsto h(t, x)$ is jointly continuous on
$[0, 1] \times \overline{\Omega}$. -/
def IsAdmissibleGHomotopy (G : Type*) [Group G] {V : Type*}
    [PseudoMetricSpace V] [Zero V] [MulAction G V] (h : ℝ → V → V) (Ω : Set V) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, IsAdmissibleGPair G (h t) Ω) ∧
    ContinuousOn (Function.uncurry h) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω)

/-- Definitional equality for `Dynamics.IsAdmissibleGHomotopy`. -/
theorem isAdmissibleGHomotopy_def (G : Type*) [Group G] {V : Type*}
    [PseudoMetricSpace V] [Zero V] [MulAction G V] (h : ℝ → V → V) (Ω : Set V) :
    IsAdmissibleGHomotopy G h Ω = ((∀ t ∈ Set.Icc (0 : ℝ) 1, IsAdmissibleGPair G (h t) Ω) ∧
      ContinuousOn (Function.uncurry h) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω)) := rfl

/-- Characterization of `Dynamics.IsAdmissibleGHomotopy`. -/
@[simp, grind =]
theorem isAdmissibleGHomotopy_iff {G V : Type*} [Group G] [PseudoMetricSpace V] [Zero V]
    [MulAction G V] (h : ℝ → V → V) (Ω : Set V) :
    IsAdmissibleGHomotopy G h Ω ↔ (∀ t ∈ Set.Icc (0 : ℝ) 1, IsAdmissibleGPair G (h t) Ω) ∧
      ContinuousOn (Function.uncurry h) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω) := Iff.rfl
end AdmissibleGPairsDefs
section AdmissibleGPairsPseudoMetric
variable {G V : Type*} [Group G] [PseudoMetricSpace V] [Zero V] [MulAction G V]
/-- The domain $\Omega$ of an admissible $G$-pair is open. -/
theorem IsAdmissibleGPair.isOpen {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω) :
    IsOpen Ω := hf.1

/-- The domain $\Omega$ of an admissible $G$-pair is bounded. -/
theorem IsAdmissibleGPair.isBounded {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω) :
    Bornology.IsBounded Ω := hf.2.1

/-- The domain $\Omega$ of an admissible $G$-pair is $G$-invariant. -/
theorem IsAdmissibleGPair.isInvariant {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω) :
    PaperLib.MulAction.IsInvariantSet G Ω := hf.2.2.1

/-- The map $f$ of an admissible $G$-pair is $G$-equivariant. -/
theorem IsAdmissibleGPair.isEquivariant {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω) :
    MulAction.IsEquivariant G f := hf.2.2.2.1

/-- The map $f$ of an admissible $G$-pair is continuous on $\overline{\Omega}$. -/
theorem IsAdmissibleGPair.continuousOn {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω) :
    ContinuousOn f (closure Ω) := hf.2.2.2.2.1

/-- The map $f$ of an admissible $G$-pair has no zeros on $\partial \Omega$. -/
theorem IsAdmissibleGPair.ne_zero_on_frontier {f : V → V} {Ω : Set V}
    (hf : IsAdmissibleGPair G f Ω) : ∀ x ∈ frontier Ω, f x ≠ 0 := hf.2.2.2.2.2

/-- Zero does not belong to the image of $\partial \Omega$ under an admissible $G$-pair map. -/
theorem IsAdmissibleGPair.notMem_image_frontier {f : V → V} {Ω : Set V}
    (hf : IsAdmissibleGPair G f Ω) : (0 : V) ∉ f '' frontier Ω := by
  rintro ⟨x, hx, hfx⟩; exact hf.ne_zero_on_frontier x hx hfx

/-- For any $G$-equivariant map $f : V \to V$, $(f, \emptyset)$ is an admissible $G$-pair. -/
theorem isAdmissibleGPair_empty {f : V → V} (hf : MulAction.IsEquivariant G f) :
    IsAdmissibleGPair G f ∅ :=
  ⟨isOpen_empty, Bornology.isBounded_empty, PaperLib.MulAction.isInvariantSet_empty, hf,
    by simp, by simp⟩

/-- Restricting an admissible $G$-pair $(f, \Omega)$ to an open $G$-invariant subset
$\Omega_0 \subseteq \Omega$ containing all zeros of $f$ in $\Omega$ yields an admissible
$G$-pair. -/
theorem IsAdmissibleGPair.of_subset_zeros {f : V → V} {Ω Ω₀ : Set V} (hf : IsAdmissibleGPair G f Ω)
    (hopen : IsOpen Ω₀) (hinv : PaperLib.MulAction.IsInvariantSet G Ω₀) (hsub : Ω₀ ⊆ Ω)
    (hzeros : ∀ x ∈ Ω, f x = 0 → x ∈ Ω₀) : IsAdmissibleGPair G f Ω₀ := by
  refine ⟨hopen, hf.isBounded.subset hsub, hinv, hf.isEquivariant,
    hf.continuousOn.mono (closure_mono hsub), fun x hx hfx ↦ ?_⟩
  have hx_cl : x ∈ closure Ω := closure_mono hsub hx.1
  have hx_not_Ω₀ : x ∉ Ω₀ := hopen.interior_eq ▸ hx.2
  by_cases hxΩ : x ∈ Ω
  · exact hx_not_Ω₀ (hzeros x hxΩ hfx)
  · exact hf.ne_zero_on_frontier x ⟨hx_cl, hf.isOpen.interior_eq.symm ▸ hxΩ⟩ hfx

/-- Every slice $t \in [0, 1]$ of an admissible $G$-homotopy is an admissible $G$-pair. -/
theorem IsAdmissibleGHomotopy.admissible_at {h : ℝ → V → V} {Ω : Set V}
    (hhom : IsAdmissibleGHomotopy G h Ω) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsAdmissibleGPair G (h t) Ω := hhom.1 t ht

/-- An admissible $G$-homotopy is jointly continuous on $[0, 1] \times \overline{\Omega}$. -/
theorem IsAdmissibleGHomotopy.continuousOn_uncurry {h : ℝ → V → V} {Ω : Set V}
    (hhom : IsAdmissibleGHomotopy G h Ω) :
    ContinuousOn (Function.uncurry h) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω) := hhom.2

/-- Any admissible $G$-pair defines a constant admissible $G$-homotopy. -/
theorem IsAdmissibleGPair.const_homotopy {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω) :
    IsAdmissibleGHomotopy G (fun _ ↦ f) Ω :=
  ⟨fun _ _ ↦ hf, hf.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2⟩
end AdmissibleGPairsPseudoMetric
section AdmissibleGPairsNormed
variable {G : Type*} [Group G]
private lemma isInvariantSet_ball_zero {W : Type*} [SeminormedAddCommGroup W] [MulAction G W]
    (hiso : ∀ (g : G) (w : W), ‖g • w‖ = ‖w‖) (r : ℝ) :
    PaperLib.MulAction.IsInvariantSet G (Metric.ball (0 : W) r) := by
  rw [PaperLib.MulAction.isInvariantSet_iff]
  intro g w hw; simp only [Metric.mem_ball, dist_zero_right] at hw ⊢; rwa [hiso]

/-- On a normed additive commutative group $V$ with a $G$-action, $(f, \Omega)$ is an admissible
$G$-pair if and only if $(f, \Omega)$ is a classical admissible pair, $\Omega$ is $G$-invariant,
and $f$ is $G$-equivariant. -/
theorem isAdmissibleGPair_iff_isAdmissiblePair_and {V : Type*} [NormedAddCommGroup V]
    [MulAction G V] (f : V → V) (Ω : Set V) :
    IsAdmissibleGPair G f Ω ↔
      IsAdmissiblePair f Ω ∧ PaperLib.MulAction.IsInvariantSet G Ω ∧
        MulAction.IsEquivariant G f := by
  rw [isAdmissibleGPair_iff, isAdmissiblePair_iff_forall_frontier]; tauto

/-- Every admissible $G$-pair on a normed additive commutative group $V$ is a classical admissible
pair. -/
theorem IsAdmissibleGPair.isAdmissiblePair {V : Type*} [NormedAddCommGroup V] [MulAction G V]
    {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω) : IsAdmissiblePair f Ω :=
  (isAdmissiblePair_iff f Ω).mpr
    ⟨hf.isOpen, hf.isBounded, hf.continuousOn, hf.notMem_image_frontier⟩

/-- On a normed additive commutative group $V$ where $G$ acts by norm isometries, the identity map
on any open ball $B_r(0)$ of radius $r > 0$ forms an admissible $G$-pair. -/
theorem isAdmissibleGPair_id_ball {V : Type*} [NormedAddCommGroup V] [MulAction G V]
    (hiso : ∀ (g : G) (x : V), ‖g • x‖ = ‖x‖) {r : ℝ} (hr : 0 < r) :
    IsAdmissibleGPair G id (Metric.ball (0 : V) r) := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, isInvariantSet_ball_zero hiso r,
    MulAction.IsEquivariant.id G V, continuous_id.continuousOn, fun x hx h0 ↦ ?_⟩
  rw [id_eq] at h0
  exact hx.2 (interior_maximal Set.Subset.rfl Metric.isOpen_ball (h0 ▸ Metric.mem_ball_self hr))

/-- On any nontrivial real normed space $V$ with a $G$-action, the constant zero map on $B_1(0)$ is
not an admissible $G$-pair. -/
theorem not_isAdmissibleGPair_const_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] [MulAction G V] :
    ¬ IsAdmissibleGPair G (fun _ : V ↦ (0 : V)) (Metric.ball (0 : V) 1) :=
  fun h ↦ not_isAdmissibleTriple_const_ball (0 : V) h.isAdmissiblePair.isAdmissibleTriple

/-- Every admissible $G$-homotopy on a normed additive commutative group $V$ is a classical
admissible homotopy at target $0$. -/
theorem IsAdmissibleGHomotopy.isAdmissibleHomotopy {V : Type*} [NormedAddCommGroup V]
    [MulAction G V] {h : ℝ → V → V} {Ω : Set V} (hhom : IsAdmissibleGHomotopy G h Ω) :
    IsAdmissibleHomotopy h Ω (fun _ ↦ 0) := by
  have h0 := hhom.admissible_at (Set.left_mem_Icc.mpr zero_le_one)
  exact (isAdmissibleHomotopy_iff h Ω _).mpr ⟨h0.isOpen, h0.isBounded, hhom.continuousOn_uncurry,
    continuousOn_const, fun _ ht ↦ (hhom.admissible_at ht).notMem_image_frontier⟩

/-- If $(f, \Omega)$ is an admissible $G$-pair on a real normed $G$-representation $V$ and
$f_0 : V \to V$ is $G$-equivariant, continuous on $\overline{\Omega}$, and satisfies
$\|f(x) - f_0(x)\| < \|f(x)\|$ on $\partial \Omega$, then $h(t, x) = (1 - t) f(x) + t f_0(x)$ is an
admissible $G$-homotopy on $\Omega$. -/
theorem isAdmissibleGHomotopy_linear_of_norm_sub_lt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    {f f₀ : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω)
    (hf₀_eq : MulAction.IsEquivariant G f₀) (hf₀_cont : ContinuousOn f₀ (closure Ω))
    (happrox : ∀ x ∈ frontier Ω, ‖f x - f₀ x‖ < ‖f x‖) :
    IsAdmissibleGHomotopy G (fun t x ↦ (1 - t) • f x + t • f₀ x) Ω := by
  refine ⟨fun t ht ↦ ⟨hf.isOpen, hf.isBounded, hf.isInvariant,
    (hf.isEquivariant.smul (1 - t)).add (hf₀_eq.smul t),
    (continuousOn_const.smul hf.continuousOn).add (continuousOn_const.smul hf₀_cont),
    fun x hx hzero ↦ ?_⟩, ?_⟩
  · have hlt : ‖f x - f₀ x‖ < ‖f x‖ := happrox x hx
    have heq : f x = t • (f x - f₀ x) := by
      calc f x = ((1 - t) • f x + t • f₀ x) + t • (f x - f₀ x) := by module
        _ = t • (f x - f₀ x) := by dsimp only at hzero; rw [hzero, zero_add]
    have hnorm : ‖f x‖ = t * ‖f x - f₀ x‖ := by
      conv_lhs => rw [heq]
      rw [norm_smul, Real.norm_of_nonneg ht.1]
    linarith [mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (f x - f₀ x))]
  · have h1 : ContinuousOn (fun p : ℝ × V ↦ (1 - p.1 : ℝ)) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
      continuousOn_const.sub continuousOn_fst
    have h2 : ContinuousOn (fun p : ℝ × V ↦ f p.2) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
      hf.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
    have h3 : ContinuousOn (fun p : ℝ × V ↦ f₀ p.2) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
      hf₀_cont.comp continuousOn_snd fun _ hp ↦ hp.2
    exact (h1.smul h2).add (continuousOn_fst.smul h3)

/-- Under the boundary approximation condition $\|f(x) - f_0(x)\| < \|f(x)\|$ on $\partial \Omega$,
$(f_0, \Omega)$ is an admissible $G$-pair. -/
theorem isAdmissibleGPair_of_norm_sub_lt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    {f f₀ : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω)
    (hf₀_eq : MulAction.IsEquivariant G f₀) (hf₀_cont : ContinuousOn f₀ (closure Ω))
    (happrox : ∀ x ∈ frontier Ω, ‖f x - f₀ x‖ < ‖f x‖) : IsAdmissibleGPair G f₀ Ω := by
  simpa using (isAdmissibleGHomotopy_linear_of_norm_sub_lt hf hf₀_eq hf₀_cont happrox).admissible_at
    (t := 1) ⟨zero_le_one, le_rfl⟩

/-- On any nontrivial real normed space $V$ with a $G$-action, the constant zero homotopy on
$B_1(0)$ is not an admissible $G$-homotopy. -/
theorem not_isAdmissibleGHomotopy_const_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] [MulAction G V] :
    ¬ IsAdmissibleGHomotopy G (fun (_ : ℝ) (_ : V) ↦ (0 : V)) (Metric.ball (0 : V) 1) :=
  fun h ↦ not_isAdmissibleGPair_const_ball (h.admissible_at (Set.left_mem_Icc.mpr zero_le_one))
end AdmissibleGPairsNormed
section RegularNormalDefs
/-- A map $f : V \to V$ on a real inner product $G$-representation $V$ is normal in
$\Omega \subseteq V$ if for every $H \le G$ and zero $x \in f^{-1}(0) \cap V_H \cap \Omega$, there
exists $\delta > 0$ such that $f(x + w) = w$ for all $w \in (V^H)^\perp$ with $\|w\| < \delta$.
-/
def IsNormalIn (G : Type*) [Group G] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (f : V → V) (Ω : Set V) : Prop :=
  ∀ (H : Subgroup G) (x : V), f x = 0 → x ∈ MulAction.exactIsotropySet H V → x ∈ Ω →
    ∃ δ > 0, ∀ w ∈ (fixedSubmodule ℝ H V)ᗮ, ‖w‖ < δ → f (x + w) = w

/-- Definitional equality for `Dynamics.IsNormalIn`. -/
theorem isNormalIn_def (G : Type*) [Group G] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] (f : V → V) (Ω : Set V) :
    IsNormalIn G f Ω = ∀ (H : Subgroup G) (x : V),
      f x = 0 → x ∈ MulAction.exactIsotropySet H V → x ∈ Ω →
        ∃ δ > 0, ∀ w ∈ (fixedSubmodule ℝ H V)ᗮ, ‖w‖ < δ → f (x + w) = w := rfl

/-- Characterization of `Dynamics.IsNormalIn`. -/
@[simp, grind =] theorem isNormalIn_iff {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] {f : V → V} {Ω : Set V} :
    IsNormalIn G f Ω ↔ ∀ (H : Subgroup G) (x : V),
      f x = 0 → x ∈ MulAction.exactIsotropySet H V → x ∈ Ω →
        ∃ δ > 0, ∀ w ∈ (fixedSubmodule ℝ H V)ᗮ, ‖w‖ < δ → f (x + w) = w := Iff.rfl

/-- An admissible $G$-pair $(f, \Omega)$ is a regular normal map in $\Omega$ if $f$ is of class
$C^1$ on $\Omega$, normal in $\Omega$, and for every subgroup $H \le G$ and zero
$x \in f^{-1}(0) \cap V_H \cap \Omega$, $Df(x)$ maps $V^H$ surjectively onto $V^H$. -/
def IsRegularNormalMap (G : Type*) [Group G] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (f : V → V) (Ω : Set V) : Prop :=
  IsAdmissibleGPair G f Ω ∧ ContDiffOn ℝ 1 f Ω ∧ IsNormalIn G f Ω ∧
    ∀ (H : Subgroup G) (x : V), f x = 0 → x ∈ MulAction.exactIsotropySet H V → x ∈ Ω →
      ∀ y ∈ fixedSubmodule ℝ H V, ∃ v ∈ fixedSubmodule ℝ H V, fderiv ℝ f x v = y

/-- Definitional equality for `Dynamics.IsRegularNormalMap`. -/
theorem isRegularNormalMap_def (G : Type*) [Group G] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] (f : V → V) (Ω : Set V) :
    IsRegularNormalMap G f Ω = (IsAdmissibleGPair G f Ω ∧ ContDiffOn ℝ 1 f Ω ∧ IsNormalIn G f Ω ∧
      ∀ (H : Subgroup G) (x : V), f x = 0 → x ∈ MulAction.exactIsotropySet H V → x ∈ Ω →
        ∀ y ∈ fixedSubmodule ℝ H V, ∃ v ∈ fixedSubmodule ℝ H V, fderiv ℝ f x v = y) := rfl

/-- Characterization of `Dynamics.IsRegularNormalMap`. -/
@[simp, grind =] theorem isRegularNormalMap_iff {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] {f : V → V} {Ω : Set V} :
    IsRegularNormalMap G f Ω ↔ IsAdmissibleGPair G f Ω ∧ ContDiffOn ℝ 1 f Ω ∧ IsNormalIn G f Ω ∧
      ∀ (H : Subgroup G) (x : V), f x = 0 → x ∈ MulAction.exactIsotropySet H V → x ∈ Ω →
        ∀ y ∈ fixedSubmodule ℝ H V, ∃ v ∈ fixedSubmodule ℝ H V, fderiv ℝ f x v = y := Iff.rfl
end RegularNormalDefs
section RegularNormalProps
variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]
/-- At any zero $x \in f^{-1}(0) \cap V_H \cap \Omega$ of a map $f$ normal in $\Omega$,
$f(x + w) = f(x) + w$ holds for all $w \in (V^H)^\perp$ of norm less than $\delta$. -/
theorem IsNormalIn.exists_apply_add_eq_add {f : V → V} {Ω : Set V} (hf : IsNormalIn G f Ω)
    {H : Subgroup G} {x : V} (hx0 : f x = 0) (hxH : x ∈ MulAction.exactIsotropySet H V)
    (hxΩ : x ∈ Ω) : ∃ δ > 0, ∀ w ∈ (fixedSubmodule ℝ H V)ᗮ, ‖w‖ < δ → f (x + w) = f x + w := by
  rcases hf H x hx0 hxH hxΩ with ⟨δ, hδ, h⟩
  exact ⟨δ, hδ, fun w hw hnorm ↦ by rw [hx0, zero_add, h w hw hnorm]⟩

/-- Every map $f : V \to V$ is vacuously normal in the empty domain $\emptyset$. -/
theorem isNormalIn_empty (f : V → V) : IsNormalIn G f ∅ := fun _ _ _ _ hx ↦ False.elim hx

/-- The identity map on a real inner product $G$-representation $V$ is normal in every subset
$\Omega \subseteq V$. -/
theorem isNormalIn_id (Ω : Set V) : IsNormalIn G id Ω := by
  intro _ x hx0 _ _; refine ⟨1, zero_lt_one, fun w _ _ ↦ ?_⟩
  rw [id_eq] at hx0 ⊢; rw [hx0, zero_add]

/-- If $(V^G)^\perp$ contains a nonzero vector $v \ne 0$, then the constant zero map is not normal
in $B_1(0)$. -/
theorem not_isNormalIn_zero_ball {v : V} (hv : v ∈ (fixedSubmodule ℝ (⊤ : Subgroup G) V)ᗮ)
    (hne : v ≠ 0) : ¬ IsNormalIn G (fun _ : V ↦ (0 : V)) (Metric.ball (0 : V) 1) := by
  intro h
  have h0H : (0 : V) ∈ MulAction.exactIsotropySet (⊤ : Subgroup G) V := by
    rw [MulAction.mem_exactIsotropySet_iff]; ext g; simp
  rcases h ⊤ 0 rfl h0H (Metric.mem_ball_self zero_lt_one) with ⟨δ, hδ, hw⟩
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hne
  let c : ℝ := (δ / 2) / ‖v‖
  have hc_pos : 0 < c := div_pos (half_pos hδ) hnorm_pos
  have hcw_mem : c • v ∈ (fixedSubmodule ℝ (⊤ : Subgroup G) V)ᗮ := Submodule.smul_mem _ c hv
  have hcw_norm : ‖c • v‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, div_mul_cancel₀ _ hnorm_pos.ne']; linarith
  exact smul_ne_zero hc_pos.ne' hne (hw (c • v) hcw_mem hcw_norm).symm

/-- A regular normal map in $\Omega$ forms an admissible $G$-pair on $\Omega$. -/
theorem IsRegularNormalMap.admissible {f : V → V} {Ω : Set V} (hf : IsRegularNormalMap G f Ω) :
    IsAdmissibleGPair G f Ω := hf.1

/-- A regular normal map in $\Omega$ is continuously differentiable ($C^1$) on $\Omega$. -/
theorem IsRegularNormalMap.contDiffOn {f : V → V} {Ω : Set V} (hf : IsRegularNormalMap G f Ω) :
    ContDiffOn ℝ 1 f Ω := hf.2.1

/-- A regular normal map in $\Omega$ satisfies `Dynamics.IsNormalIn`. -/
theorem IsRegularNormalMap.normalIn {f : V → V} {Ω : Set V} (hf : IsRegularNormalMap G f Ω) :
    IsNormalIn G f Ω := hf.2.2.1

/-- At every zero $x \in f^{-1}(0) \cap V_H \cap \Omega$ of a regular normal map, $Df(x)$ maps
$V^H$ surjectively onto $V^H$. -/
theorem IsRegularNormalMap.regularOnFixed {f : V → V} {Ω : Set V} (hf : IsRegularNormalMap G f Ω) :
    ∀ (H : Subgroup G) (x : V), f x = 0 → x ∈ MulAction.exactIsotropySet H V → x ∈ Ω →
      ∀ y ∈ fixedSubmodule ℝ H V, ∃ v ∈ fixedSubmodule ℝ H V, fderiv ℝ f x v = y := hf.2.2.2

/-- A regular normal map in $\Omega$ is Fréchet differentiable on $\Omega$. -/
theorem IsRegularNormalMap.differentiableOn {f : V → V} {Ω : Set V}
    (hf : IsRegularNormalMap G f Ω) : DifferentiableOn ℝ f Ω :=
  hf.contDiffOn.differentiableOn one_ne_zero

/-- Every $G$-equivariant map $f : V \to V$ is a regular normal map on $\emptyset$. -/
theorem isRegularNormalMap_empty {f : V → V} (hf : MulAction.IsEquivariant G f) :
    IsRegularNormalMap G f ∅ :=
  ⟨isAdmissibleGPair_empty hf, contDiffOn_empty, isNormalIn_empty f, fun _ _ _ _ hx ↦ False.elim hx⟩

/-- On any real inner product $G$-representation $V$ where $G$ acts by norm isometries, the
identity map on $B_1(0)$ is a regular normal map. -/
theorem isRegularNormalMap_id_ball (hiso : ∀ (g : G) (x : V), ‖g • x‖ = ‖x‖) :
    IsRegularNormalMap G id (Metric.ball (0 : V) 1) :=
  ⟨isAdmissibleGPair_id_ball hiso zero_lt_one, contDiffOn_id, isNormalIn_id _,
    fun _ _ _ _ _ y hy ↦ ⟨y, hy, by simp⟩⟩

/-- On any nontrivial real inner product $G$-representation $V$, the constant zero map on $B_1(0)$
is not a regular normal map. -/
theorem not_isRegularNormalMap_zero_ball [Nontrivial V] :
    ¬ IsRegularNormalMap G (fun _ : V ↦ (0 : V)) (Metric.ball (0 : V) 1) :=
  fun h ↦ not_isAdmissibleGPair_const_ball h.admissible
end RegularNormalProps
section EquivariantDegreeClass
/-- Axiomatic $G$-equivariant degree theory on a real normed $G$-representation $V$ with values in
the Burnside ring $A(G)$, anchored to classical `BrouwerDegreeTheory` structures on all fixed-point
submodules $V^H$ ($H \le G$) and satisfying Kronecker Existence, Additivity, Homotopy Invariance,
Normalization, and the Burnside Downward Recurrence Formula on admissible $G$-pairs. -/
@[ext] class EquivariantDegreeTheory (G : Type*) [Group G] [Finite G] (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] where
  /-- The $G$-equivariant degree $G\text{-}\mathrm{deg}(f, \Omega) \in A(G)$. -/
  deg : (V → V) → Set V → BurnsideRing G
  /-- Underlying classical Brouwer degree theory on each fixed-point submodule $V^H$. -/
  brouwerFixed : ∀ H : Subgroup G, BrouwerDegreeTheory (fixedSubmodule ℝ H V)
  /-- The underlying fixed-point Brouwer degree $\mathrm{deg}(f^L, \Omega^L) \in \mathbb{Z}$
  indexed by orbit types $o_L = (L) \in \Phi(G)$. -/
  degFixed : OrbitType G → (V → V) → Set V → ℤ
  /-- Link to classical Brouwer degree on fixed-point subspaces: on every admissible $G$-pair
  $(f, \Omega)$ and subgroup $H \le G$, `degFixed (OrbitType.mk H) f Ω` equals the classical
  Brouwer degree $\mathrm{deg}(f^H, \Omega^H, 0)$ on $V^H$. -/
  degFixed_eq : ∀ (f : V → V) (Ω : Set V) (hf : IsAdmissibleGPair G f Ω) (H : Subgroup G),
    degFixed (OrbitType.mk H) f Ω =
      @brouwerDegreeZero (fixedSubmodule ℝ H V) _ _ (brouwerFixed H)
        (fun x : fixedSubmodule ℝ H V ↦ ⟨f x.1, hf.isEquivariant.mapsTo_fixedSubmodule H x.2⟩)
        ((Subtype.val : fixedSubmodule ℝ H V → V) ⁻¹' Ω)
  /-- Existence: for an admissible $G$-pair $(f, \Omega)$, if the $(H_0)$-coefficient of
  $G\text{-}\mathrm{deg}(f, \Omega)$ is nonzero, then there exists $x \in \Omega \cap V^{H_0}$
  such that $f(x) = 0$. -/
  existence : ∀ (f : V → V) (Ω : Set V) (H₀ : Subgroup G), IsAdmissibleGPair G f Ω →
    (deg f Ω).coeff (OrbitType.mk H₀) ≠ 0 → ∃ x ∈ Ω ∩ MulAction.fixedPointsSet H₀ V, f x = 0
  /-- Additivity: for an admissible $G$-pair $(f, \Omega)$ and disjoint open $G$-invariant subsets
  $\Omega_1, \Omega_2 \subseteq \Omega$ covering all zeros of $f$ in $\Omega$,
  `deg f Ω = deg f Ω₁ + deg f Ω₂`. -/
  additivity : ∀ (f : V → V) (Ω Ω₁ Ω₂ : Set V), IsAdmissibleGPair G f Ω →
    IsOpen Ω₁ → IsOpen Ω₂ → PaperLib.MulAction.IsInvariantSet G Ω₁ →
    PaperLib.MulAction.IsInvariantSet G Ω₂ → Disjoint Ω₁ Ω₂ → Ω₁ ⊆ Ω → Ω₂ ⊆ Ω →
    ({x : V | x ∈ Ω ∧ f x = 0} ⊆ Ω₁ ∪ Ω₂) → deg f Ω = deg f Ω₁ + deg f Ω₂
  /-- Homotopy invariance: along an admissible $G$-homotopy $h$ on $\Omega$, `deg (h t) Ω` is
  independent of $t \in [0, 1]$. -/
  homotopy : ∀ (h : ℝ → V → V) (Ω : Set V),
    IsAdmissibleGHomotopy G h Ω → ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      deg (h t₁) Ω = deg (h t₂) Ω
  /-- Normalization when $0 \in \Omega$ on an admissible identity pair: `deg id Ω = 1`. -/
  normalization_of_mem : ∀ {Ω : Set V}, IsAdmissibleGPair G id Ω → (0 : V) ∈ Ω → deg id Ω = 1
  /-- Normalization when $0 \notin \Omega$ on an admissible identity pair: `deg id Ω = 0`. -/
  normalization_of_notMem : ∀ {Ω : Set V}, IsAdmissibleGPair G id Ω → (0 : V) ∉ Ω → deg id Ω = 0
  /-- Burnside downward recurrence formula at every orbit type $o_L \in \Phi(G)$ on admissible
  $G$-pairs $(f, \Omega)$. -/
  recurrence : ∀ (f : V → V) (Ω : Set V), IsAdmissibleGPair G f Ω → ∀ (oL : OrbitType G),
    (deg f Ω).coeff oL =
      (degFixed oL f Ω - ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
        (deg f Ω).coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) /
      (oL.weylCard : ℤ)
end EquivariantDegreeClass
section EquivariantDegreeBasic
variable {G : Type*} [Group G]
section EquivariantDegreeTheoryProps
variable [Finite G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]

/-- Strengthened existence property on admissible $G$-pairs including $(H_0) \le (G_x)$. -/
theorem EquivariantDegreeTheory.exists_zero_and_le_stabilizer (T : EquivariantDegreeTheory G V)
    {f : V → V} {Ω : Set V} {H₀ : Subgroup G} (hf : IsAdmissibleGPair G f Ω)
    (hcoeff : (T.deg f Ω).coeff (OrbitType.mk H₀) ≠ 0) :
    ∃ x ∈ Ω ∩ MulAction.fixedPointsSet H₀ V,
      f x = 0 ∧ OrbitType.mk H₀ ≤ OrbitType.mk (MulAction.stabilizer G x) := by
  rcases T.existence f Ω H₀ hf hcoeff with ⟨x, hx, hfx⟩
  refine ⟨x, hx, hfx, OrbitType.mk_le_mk_iff.mpr ⟨1, ?_⟩⟩
  rw [map_one, one_smul]; exact MulAction.mem_fixedPointsSet_iff_le_stabilizer.mp hx.2

/-- The $G$-equivariant degree of any $G$-equivariant map on $\emptyset$ is $0 \in A(G)$. -/
theorem EquivariantDegreeTheory.deg_empty (T : EquivariantDegreeTheory G V) {f : V → V}
    (hf : MulAction.IsEquivariant G f) : T.deg f ∅ = 0 := by
  simpa using (T.additivity f ∅ ∅ ∅ (isAdmissibleGPair_empty hf) isOpen_empty isOpen_empty
    PaperLib.MulAction.isInvariantSet_empty PaperLib.MulAction.isInvariantSet_empty
    (Set.disjoint_empty ∅) Set.Subset.rfl Set.Subset.rfl (by simp)).symm

/-- Excision on admissible $G$-pairs: if an open $G$-invariant subset $\Omega_0 \subseteq \Omega$
contains all zeros of $f$ in $\Omega$, then `T.deg f Ω = T.deg f Ω₀`. -/
theorem EquivariantDegreeTheory.excision (T : EquivariantDegreeTheory G V) {f : V → V}
    {Ω Ω₀ : Set V} (hf : IsAdmissibleGPair G f Ω) (hO₀ : IsOpen Ω₀)
    (hI₀ : PaperLib.MulAction.IsInvariantSet G Ω₀) (hsub : Ω₀ ⊆ Ω)
    (hcov : {x : V | x ∈ Ω ∧ f x = 0} ⊆ Ω₀) : T.deg f Ω = T.deg f Ω₀ := by
  rw [T.additivity f Ω Ω₀ ∅ hf hO₀ isOpen_empty hI₀ PaperLib.MulAction.isInvariantSet_empty
    (Set.disjoint_empty Ω₀) hsub (Set.empty_subset _) (by simpa using hcov),
    T.deg_empty hf.isEquivariant, add_zero]

/-- If an admissible $G$-pair $(f, \Omega)$ has no zeros in $\Omega$, then `T.deg f Ω = 0`. -/
theorem EquivariantDegreeTheory.deg_eq_zero_of_ne_zero (T : EquivariantDegreeTheory G V)
    {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω) (hne : ∀ x ∈ Ω, f x ≠ 0) :
    T.deg f Ω = 0 := by
  rw [T.excision hf isOpen_empty PaperLib.MulAction.isInvariantSet_empty (Set.empty_subset Ω)
    (fun x hx ↦ False.elim (hne x hx.1 hx.2)), T.deg_empty hf.isEquivariant]

/-- Additivity of `T.deg` on the union of two disjoint open $G$-invariant domains. -/
theorem EquivariantDegreeTheory.deg_union_of_disjoint (T : EquivariantDegreeTheory G V) {f : V → V}
    {Ω₁ Ω₂ : Set V} (hf : IsAdmissibleGPair G f (Ω₁ ∪ Ω₂)) (hO₁ : IsOpen Ω₁) (hO₂ : IsOpen Ω₂)
    (hI₁ : PaperLib.MulAction.IsInvariantSet G Ω₁) (hI₂ : PaperLib.MulAction.IsInvariantSet G Ω₂)
    (hdisj : Disjoint Ω₁ Ω₂) : T.deg f (Ω₁ ∪ Ω₂) = T.deg f Ω₁ + T.deg f Ω₂ :=
  T.additivity f (Ω₁ ∪ Ω₂) Ω₁ Ω₂ hf hO₁ hO₂ hI₁ hI₂ hdisj Set.subset_union_left
    Set.subset_union_right fun _ hx ↦ hx.1

/-- Stability of `T.deg` under equivariant $\varepsilon$-approximations on $\partial \Omega$. -/
theorem EquivariantDegreeTheory.deg_eq_of_norm_sub_lt (T : EquivariantDegreeTheory G V)
    {f f₀ : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω)
    (hf₀_eq : MulAction.IsEquivariant G f₀) (hf₀_cont : ContinuousOn f₀ (closure Ω))
    (happrox : ∀ x ∈ frontier Ω, ‖f x - f₀ x‖ < ‖f x‖) : T.deg f₀ Ω = T.deg f Ω := by
  simpa using T.homotopy _ Ω
    (isAdmissibleGHomotopy_linear_of_norm_sub_lt hf hf₀_eq hf₀_cont happrox)
    1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
end EquivariantDegreeTheoryProps

section SuspensionProps
variable {V W : Type*} [PseudoMetricSpace V] [Zero V] [MulAction G V]
  [PseudoMetricSpace W] [Zero W] [MulAction G W]
  (degV : (V → V) → Set V → BurnsideRing G) (degVW : (V × W → V × W) → Set (V × W) → BurnsideRing G)
/-- Suspension property between $G$-spaces $V$ and $W$: for every admissible $G$-pair $(f, \Omega)$
in $V$ and open bounded $G$-invariant neighborhood $B \subseteq W$ of $0$,
`degVW (Prod.map f id) (Ω ×ˢ B) = degV f Ω`. -/
def SatisfiesSuspension : Prop :=
  ∀ (f : V → V) (Ω : Set V) (B : Set W), IsAdmissibleGPair G f Ω →
    IsOpen B → Bornology.IsBounded B → PaperLib.MulAction.IsInvariantSet G B → (0 : W) ∈ B →
      degVW (Prod.map f id) (Ω ×ˢ B) = degV f Ω
/-- Definitional equality for `Dynamics.SatisfiesSuspension`. -/
theorem satisfiesSuspension_def :
    SatisfiesSuspension degV degVW = ∀ (f : V → V) (Ω : Set V) (B : Set W),
      IsAdmissibleGPair G f Ω → IsOpen B → Bornology.IsBounded B →
        PaperLib.MulAction.IsInvariantSet G B → (0 : W) ∈ B →
          degVW (Prod.map f id) (Ω ×ˢ B) = degV f Ω := rfl
/-- Characterization of `Dynamics.SatisfiesSuspension`. -/
@[simp, grind =] theorem satisfiesSuspension_iff :
    SatisfiesSuspension degV degVW ↔ ∀ (f : V → V) (Ω : Set V) (B : Set W),
      IsAdmissibleGPair G f Ω → IsOpen B → Bornology.IsBounded B →
        PaperLib.MulAction.IsInvariantSet G B → (0 : W) ∈ B →
          degVW (Prod.map f id) (Ω ×ˢ B) = degV f Ω := Iff.rfl
/-- If all Burnside marks satisfy suspension on admissible $G$-pairs, then the Burnside-ring-valued
degrees satisfy `SatisfiesSuspension`. -/
theorem satisfiesSuspension_of_mark [Finite G]
    (hsusp : ∀ oL (f : V → V) (Ω : Set V) (B : Set W), IsAdmissibleGPair G f Ω →
      IsOpen B → Bornology.IsBounded B → PaperLib.MulAction.IsInvariantSet G B → (0 : W) ∈ B →
        BurnsideRing.mark oL (degVW (Prod.map f id) (Ω ×ˢ B)) =
          BurnsideRing.mark oL (degV f Ω)) : SatisfiesSuspension degV degVW :=
  fun f Ω B hf hO hB hI h0 ↦ BurnsideRing.mark_injective fun oL ↦ hsusp oL f Ω B hf hO hB hI h0
end SuspensionProps

/-- Constant degree maps assigning $0$ on $V$ and $1_{A(G)}$ on $V \times W$ (where $G$ acts by
norm isometries on $W$) fail `SatisfiesSuspension`. -/
theorem not_satisfiesSuspension_const_one (V : Type*) [PseudoMetricSpace V] [Zero V] [MulAction G V]
    {W : Type*} [NormedAddCommGroup W] [MulAction G W] (hiso : ∀ (g : G) (w : W), ‖g • w‖ = ‖w‖) :
    ¬ SatisfiesSuspension (fun (_ : V → V) (_ : Set V) ↦ (0 : BurnsideRing G))
      (fun (_ : V × W → V × W) (_ : Set (V × W)) ↦ (1 : BurnsideRing G)) := fun h ↦ by
  simpa using congr_arg (BurnsideRing.mark (OrbitType.mk (⊤ : Subgroup G)))
    (h id ∅ (Metric.ball (0 : W) 1) (isAdmissibleGPair_empty (MulAction.IsEquivariant.id G V))
      Metric.isOpen_ball Metric.isBounded_ball (isInvariantSet_ball_zero hiso 1)
      (Metric.mem_ball_self zero_lt_one))

section MultiplicativityProps
variable [Finite G] {V₁ V₂ : Type*} [PseudoMetricSpace V₁] [Zero V₁] [MulAction G V₁]
  [PseudoMetricSpace V₂] [Zero V₂] [MulAction G V₂]
  (deg₁ : (V₁ → V₁) → Set V₁ → BurnsideRing G) (deg₂ : (V₂ → V₂) → Set V₂ → BurnsideRing G)
  (degProd : (V₁ × V₂ → V₁ × V₂) → Set (V₁ × V₂) → BurnsideRing G)
/-- Multiplicativity of the $G$-equivariant degree across $V_1 \times V_2$: for admissible
$G$-pairs $(f_1, \Omega_1)$ and $(f_2, \Omega_2)$,
`degProd (Prod.map f₁ f₂) (Ω₁ ×ˢ Ω₂) = deg₁ f₁ Ω₁ * deg₂ f₂ Ω₂`. -/
def SatisfiesMultiplicativity : Prop :=
  ∀ (f₁ : V₁ → V₁) (Ω₁ : Set V₁) (f₂ : V₂ → V₂) (Ω₂ : Set V₂),
    IsAdmissibleGPair G f₁ Ω₁ → IsAdmissibleGPair G f₂ Ω₂ →
      degProd (Prod.map f₁ f₂) (Ω₁ ×ˢ Ω₂) = deg₁ f₁ Ω₁ * deg₂ f₂ Ω₂
/-- Definitional equality for `Dynamics.SatisfiesMultiplicativity`. -/
theorem satisfiesMultiplicativity_def :
    SatisfiesMultiplicativity deg₁ deg₂ degProd =
      ∀ (f₁ : V₁ → V₁) (Ω₁ : Set V₁) (f₂ : V₂ → V₂) (Ω₂ : Set V₂),
        IsAdmissibleGPair G f₁ Ω₁ → IsAdmissibleGPair G f₂ Ω₂ →
          degProd (Prod.map f₁ f₂) (Ω₁ ×ˢ Ω₂) = deg₁ f₁ Ω₁ * deg₂ f₂ Ω₂ := rfl
/-- Characterization of `Dynamics.SatisfiesMultiplicativity`. -/
@[simp, grind =] theorem satisfiesMultiplicativity_iff :
    SatisfiesMultiplicativity deg₁ deg₂ degProd ↔
      ∀ (f₁ : V₁ → V₁) (Ω₁ : Set V₁) (f₂ : V₂ → V₂) (Ω₂ : Set V₂),
        IsAdmissibleGPair G f₁ Ω₁ → IsAdmissibleGPair G f₂ Ω₂ →
          degProd (Prod.map f₁ f₂) (Ω₁ ×ˢ Ω₂) = deg₁ f₁ Ω₁ * deg₂ f₂ Ω₂ := Iff.rfl
/-- If all Burnside marks are multiplicative across products of admissible $G$-pairs, then the
equivariant degrees satisfy `SatisfiesMultiplicativity`. -/
theorem satisfiesMultiplicativity_of_mark
    (hmul : ∀ oL f₁ Ω₁ f₂ Ω₂, IsAdmissibleGPair G f₁ Ω₁ → IsAdmissibleGPair G f₂ Ω₂ →
      BurnsideRing.mark oL (degProd (Prod.map f₁ f₂) (Ω₁ ×ˢ Ω₂)) =
        BurnsideRing.mark oL (deg₁ f₁ Ω₁) * BurnsideRing.mark oL (deg₂ f₂ Ω₂)) :
    SatisfiesMultiplicativity deg₁ deg₂ degProd := fun f₁ Ω₁ f₂ Ω₂ h₁ h₂ ↦
  BurnsideRing.mark_injective fun oL ↦ by rw [hmul oL f₁ Ω₁ f₂ Ω₂ h₁ h₂, BurnsideRing.mark_mul]
end MultiplicativityProps

/-- Constant degree maps assigning $1_{A(G)}$ on factors and $0$ on the product fail
`SatisfiesMultiplicativity`. -/
theorem not_satisfiesMultiplicativity_const_one_two [Finite G] (V₁ V₂ : Type*)
    [PseudoMetricSpace V₁] [Zero V₁] [MulAction G V₁]
    [PseudoMetricSpace V₂] [Zero V₂] [MulAction G V₂] :
    ¬ SatisfiesMultiplicativity (fun (_ : V₁ → V₁) (_ : Set V₁) ↦ (1 : BurnsideRing G))
      (fun (_ : V₂ → V₂) (_ : Set V₂) ↦ (1 : BurnsideRing G))
      (fun (_ : V₁ × V₂ → V₁ × V₂) (_ : Set (V₁ × V₂)) ↦ (0 : BurnsideRing G)) := fun h ↦ by
  simpa using congr_arg (BurnsideRing.mark (OrbitType.mk (⊤ : Subgroup G)))
    (h id ∅ id ∅ (isAdmissibleGPair_empty (MulAction.IsEquivariant.id G V₁))
      (isAdmissibleGPair_empty (MulAction.IsEquivariant.id G V₂)))

/-- Uniqueness of the $G$-equivariant degree: any two degree maps satisfying the Burnside downward
recurrence formula at $(f, \Omega)$ with respect to the same fixed-point Brouwer degrees agree at
$(f, \Omega)$. -/
theorem equivariantDegree_unique_of_recurrence [Finite G] {V : Type*}
    (deg₁ deg₂ : (V → V) → Set V → BurnsideRing G)
    (degFixed : OrbitType G → (V → V) → Set V → ℤ) (f : V → V) (Ω : Set V)
    (hrec₁ : ∀ oL, (deg₁ f Ω).coeff oL =
      (degFixed oL f Ω - ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
        (deg₁ f Ω).coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) /
      (oL.weylCard : ℤ))
    (hrec₂ : ∀ oL, (deg₂ f Ω).coeff oL =
      (degFixed oL f Ω - ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
        (deg₂ f Ω).coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) /
      (oL.weylCard : ℤ)) : deg₁ f Ω = deg₂ f Ω := by
  suffices ∀ n : ℕ, ∀ o : OrbitType G, Nat.card G - o.card = n →
      (deg₁ f Ω).coeff o = (deg₂ f Ω).coeff o from
    BurnsideRing.ext_coeff fun o ↦ this (Nat.card G - o.card) o rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro o hn; rw [hrec₁ o, hrec₂ o]; congr 2
    refine Finset.sum_congr rfl fun oK hoK ↦ ?_
    have hlt : o < oK := (Set.Finite.mem_toFinset _).mp hoK
    have := OrbitType.card_lt_of_lt hlt; have := OrbitType.card_le_card_group oK
    rw [ih (Nat.card G - oK.card) (by omega) oK rfl]

/-- Two `EquivariantDegreeTheory` instances with the same fixed-point degrees on an admissible
$G$-pair $(f, \Omega)$ assign the same Burnside-ring degree at $(f, \Omega)$. -/
theorem EquivariantDegreeTheory.deg_eq_of_degFixed_eq [Finite G] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    {T₁ T₂ : EquivariantDegreeTheory G V} {f : V → V} {Ω : Set V}
    (hf : IsAdmissibleGPair G f Ω) (h : ∀ oL, T₁.degFixed oL f Ω = T₂.degFixed oL f Ω) :
    T₁.deg f Ω = T₂.deg f Ω :=
  equivariantDegree_unique_of_recurrence T₁.deg T₂.deg T₂.degFixed f Ω
    (fun oL ↦ by rw [← h oL]; exact T₁.recurrence f Ω hf oL) (T₂.recurrence f Ω hf)

/-- Two `EquivariantDegreeTheory` instances anchored to the same family of fixed-subspace
`BrouwerDegreeTheory` structures agree on every admissible $G$-pair $(f, \Omega)$. -/
theorem EquivariantDegreeTheory.deg_eq_of_brouwerFixed_eq [Finite G] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    {T₁ T₂ : EquivariantDegreeTheory G V} (h : T₁.brouwerFixed = T₂.brouwerFixed)
    {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω) : T₁.deg f Ω = T₂.deg f Ω := by
  refine EquivariantDegreeTheory.deg_eq_of_degFixed_eq hf fun oL ↦ ?_
  rw [← OrbitType.mk_out oL, T₁.degFixed_eq f Ω hf oL.out, T₂.degFixed_eq f Ω hf oL.out, h]
end EquivariantDegreeBasic
end Dynamics
end
public section
namespace Dynamics
section EquivariantDegreeRealizations
open scoped Pointwise
section FixedSubmoduleBrouwer
variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]
private lemma isBounded_preimage_fixedSubmodule {H : Subgroup G} {Ω : Set V}
    (hΩ : Bornology.IsBounded Ω) :
    Bornology.IsBounded ((Subtype.val : fixedSubmodule ℝ H V → V) ⁻¹' Ω) := by
  rw [Metric.isBounded_iff] at hΩ ⊢; rcases hΩ with ⟨C, hC⟩; exact ⟨C, fun _ hx _ hy ↦ hC hx hy⟩
private lemma frontier_preimage_fixedSubmodule_subset {H : Subgroup G} {Ω : Set V} (hΩ : IsOpen Ω) :
    frontier ((Subtype.val : fixedSubmodule ℝ H V → V) ⁻¹' Ω) ⊆
      (Subtype.val : fixedSubmodule ℝ H V → V) ⁻¹' frontier Ω := fun x hx ↦ by
  have hx' : x ∉ (Subtype.val : fixedSubmodule ℝ H V → V) ⁻¹' Ω :=
    (hΩ.preimage continuous_subtype_val).interior_eq ▸ hx.2
  exact ⟨continuous_subtype_val.closure_preimage_subset Ω hx.1, hΩ.interior_eq.symm ▸ hx'⟩
private lemma isAdmissiblePair_fixedSubmodule {f : V → V} {Ω : Set V}
    (hf : IsAdmissibleGPair G f Ω) (H : Subgroup G) :
    IsAdmissiblePair
      (fun x : fixedSubmodule ℝ H V ↦ (⟨f x.1, hf.isEquivariant.mapsTo_fixedSubmodule H x.2⟩ :
        fixedSubmodule ℝ H V))
      ((Subtype.val : fixedSubmodule ℝ H V → V) ⁻¹' Ω) := by
  rw [isAdmissiblePair_iff_forall_frontier]
  exact ⟨hf.isOpen.preimage continuous_subtype_val, isBounded_preimage_fixedSubmodule hf.isBounded,
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (hf.continuousOn.comp
      continuous_subtype_val.continuousOn (continuous_subtype_val.closure_preimage_subset Ω)),
    fun x hx h0 ↦ hf.ne_zero_on_frontier x.1
      (frontier_preimage_fixedSubmodule_subset hf.isOpen hx) (congr_arg Subtype.val h0)⟩
omit [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
private lemma isAdmissibleGPair_of_disjoint_cover {f : V → V} {Ω Ω₁ Ω₂ : Set V}
    (hf : IsAdmissibleGPair G f Ω) (hO₁ : IsOpen Ω₁) (hO₂ : IsOpen Ω₂)
    (hI₁ : PaperLib.MulAction.IsInvariantSet G Ω₁) (hdisj : Disjoint Ω₁ Ω₂) (h₁ : Ω₁ ⊆ Ω)
    (hcov : {x : V | x ∈ Ω ∧ f x = 0} ⊆ Ω₁ ∪ Ω₂) : IsAdmissibleGPair G f Ω₁ := by
  refine ⟨hO₁, hf.isBounded.subset h₁, hI₁, hf.isEquivariant,
    hf.continuousOn.mono (closure_mono h₁), fun x hx hfx ↦ ?_⟩
  by_cases hxΩ : x ∈ Ω
  · rcases hcov ⟨hxΩ, hfx⟩ with hx₁ | hx₂
    exacts [hx.2 (hO₁.interior_eq.symm ▸ hx₁),
      Set.disjoint_left.mp (hdisj.closure_left hO₂) hx.1 hx₂]
  · exact hf.ne_zero_on_frontier x ⟨closure_mono h₁ hx.1, hf.isOpen.interior_eq.symm ▸ hxΩ⟩ hfx
private lemma isAdmissibleHomotopy_fixedSubmodule {h : ℝ → V → V} {Ω : Set V}
    (hhom : IsAdmissibleGHomotopy G h Ω) (H : Subgroup G)
    (heq : ∀ t : ℝ, MulAction.IsEquivariant G (h t)) :
    IsAdmissibleHomotopy
      (fun t (x : fixedSubmodule ℝ H V) ↦ (⟨h t x.1, (heq t).mapsTo_fixedSubmodule H x.2⟩ :
        fixedSubmodule ℝ H V))
      ((Subtype.val : fixedSubmodule ℝ H V → V) ⁻¹' Ω) (fun _ ↦ 0) := by
  have h0 := hhom.admissible_at (Set.left_mem_Icc.mpr zero_le_one)
  rw [isAdmissibleHomotopy_iff]
  exact ⟨h0.isOpen.preimage continuous_subtype_val, isBounded_preimage_fixedSubmodule h0.isBounded,
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (hhom.continuousOn_uncurry.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      fun ⟨_, x⟩ ⟨ht, hx⟩ ↦ ⟨ht, continuous_subtype_val.closure_preimage_subset Ω hx⟩),
    continuousOn_const, fun t ht ⟨x, hx, h0_eq⟩ ↦ (hhom.admissible_at ht).ne_zero_on_frontier
      x.1 (frontier_preimage_fixedSubmodule_subset h0.isOpen hx) (congr_arg Subtype.val h0_eq)⟩
private noncomputable def fixedDeg
    (B : ∀ H : Subgroup G, BrouwerDegreeTheory (fixedSubmodule ℝ H V))
    (H : Subgroup G) {f : V → V} (hf : MulAction.IsEquivariant G f) (Ω : Set V) : ℤ :=
  @brouwerDegreeZero (fixedSubmodule ℝ H V) _ _ (B H)
    (fun x ↦ ⟨f x.1, hf.mapsTo_fixedSubmodule H x.2⟩)
    ((Subtype.val : fixedSubmodule ℝ H V → V) ⁻¹' Ω)
private noncomputable def fixedMark
    (B : ∀ H : Subgroup G, BrouwerDegreeTheory (fixedSubmodule ℝ H V))
    (f : V → V) (Ω : Set V) (oL : OrbitType G) : ℤ :=
  @dite ℤ (MulAction.IsEquivariant G f) (Classical.propDecidable _)
    (fun hf ↦ fixedDeg B oL.out hf Ω) (fun _ ↦ 0)
private lemma fixedMark_of_isEquivariant
    (B : ∀ H : Subgroup G, BrouwerDegreeTheory (fixedSubmodule ℝ H V))
    {f : V → V} (hf : MulAction.IsEquivariant G f) (Ω : Set V) (oL : OrbitType G) :
    fixedMark B f Ω oL = fixedDeg B oL.out hf Ω := by simp only [fixedMark, hf, ↓reduceDIte]
private lemma mark_ofMarks_fixedMark [Finite G]
    (B : ∀ H : Subgroup G, BrouwerDegreeTheory (fixedSubmodule ℝ H V))
    {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω)
    (hm : BurnsideRing.IsMarkFunction fun oL : OrbitType G ↦
      fixedDeg B oL.out hf.isEquivariant Ω) (oL : OrbitType G) :
    BurnsideRing.mark oL (BurnsideRing.ofMarks (fixedMark B f Ω)) =
      fixedDeg B oL.out hf.isEquivariant Ω := by
  rw [show fixedMark B f Ω = fun o ↦ fixedDeg B o.out hf.isEquivariant Ω from
    funext fun o ↦ fixedMark_of_isEquivariant B hf.isEquivariant Ω o,
    BurnsideRing.mark_ofMarks (hm := hm) oL]

/-- Canonical construction of an `EquivariantDegreeTheory G V` from a family of classical
`BrouwerDegreeTheory` structures on all fixed-point submodules $V^H$ whose fixed-point Brouwer
degrees are conjugation-invariant and satisfy the Burnside mark congruences on all admissible
$G$-pairs. -/
@[instance_reducible]
noncomputable def EquivariantDegreeTheory.ofBrouwerFixed [Finite G]
    (brouwerFixed : ∀ H : Subgroup G, BrouwerDegreeTheory (fixedSubmodule ℝ H V))
    (hconj : ∀ (f : V → V) (Ω : Set V) (hf : IsAdmissibleGPair G f Ω) (H₁ H₂ : Subgroup G),
      Subgroup.IsConjugate H₁ H₂ →
        @brouwerDegreeZero (fixedSubmodule ℝ H₁ V) _ _ (brouwerFixed H₁)
          (fun x ↦ ⟨f x.1, hf.isEquivariant.mapsTo_fixedSubmodule H₁ x.2⟩)
          ((Subtype.val : fixedSubmodule ℝ H₁ V → V) ⁻¹' Ω) =
        @brouwerDegreeZero (fixedSubmodule ℝ H₂ V) _ _ (brouwerFixed H₂)
          (fun x ↦ ⟨f x.1, hf.isEquivariant.mapsTo_fixedSubmodule H₂ x.2⟩)
          ((Subtype.val : fixedSubmodule ℝ H₂ V → V) ⁻¹' Ω))
    (hmark : ∀ (f : V → V) (Ω : Set V) (hf : IsAdmissibleGPair G f Ω),
      BurnsideRing.IsMarkFunction fun oL : OrbitType G ↦
        @brouwerDegreeZero (fixedSubmodule ℝ oL.out V) _ _ (brouwerFixed oL.out)
          (fun x ↦ ⟨f x.1, hf.isEquivariant.mapsTo_fixedSubmodule oL.out x.2⟩)
          ((Subtype.val : fixedSubmodule ℝ oL.out V → V) ⁻¹' Ω)) :
    EquivariantDegreeTheory G V where
  brouwerFixed := brouwerFixed
  degFixed oL f Ω := fixedMark brouwerFixed f Ω oL
  deg f Ω := BurnsideRing.ofMarks (fixedMark brouwerFixed f Ω)
  degFixed_eq f Ω hf H := (fixedMark_of_isEquivariant brouwerFixed hf.isEquivariant Ω _).trans
    (hconj f Ω hf (OrbitType.mk H).out H
      (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk H))))
  existence f Ω H₀ hf hcoeff := by
    by_contra hno
    refine hcoeff (BurnsideRing.coeff_eq_zero_of_recurrence_of_forall_ge
      (BurnsideRing.coeff_ofMarks_recurrence_toFinite _) (fun o hle_o ↦ ?_) le_rfl)
    rw [fixedMark_of_isEquivariant brouwerFixed hf.isEquivariant Ω o]; by_contra hdeg_ne
    have hadm := isAdmissiblePair_fixedSubmodule hf o.out
    let _ : BrouwerDegreeTheory (fixedSubmodule ℝ o.out V) := brouwerFixed o.out
    rcases exists_mem_and_eq_zero_of_brouwerDegreeZero_ne_zero hadm.isOpen hadm.isBounded
        hadm.continuousOn hadm.notMem_image_frontier hdeg_ne with ⟨x, hxΩ, hfx⟩
    rcases OrbitType.mk_le_mk_iff.mp (show OrbitType.mk H₀ ≤ OrbitType.mk o.out by
      simpa [OrbitType.mk_out] using hle_o) with ⟨g, hg⟩
    refine hno ⟨g⁻¹ • x.1, ⟨PaperLib.MulAction.isInvariantSet_iff.mp hf.isInvariant g⁻¹ hxΩ,
      MulAction.mem_fixedPointsSet_iff.mpr fun h hh ↦ ?_⟩, ?_⟩
    · have hx' := mem_fixedSubmodule_iff.mp x.2 (g * h * g⁻¹) (hg ⟨h, hh, rfl⟩)
      rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hx']
    · have hfx0 : f x.1 = 0 := congr_arg Subtype.val hfx
      rw [MulAction.isEquivariant_iff.mp hf.isEquivariant g⁻¹ x.1, hfx0, smul_zero]
  additivity f Ω Ω₁ Ω₂ hf hO₁ hO₂ hI₁ hI₂ hdisj h₁ h₂ hcov := by
    have hf₁ := isAdmissibleGPair_of_disjoint_cover hf hO₁ hO₂ hI₁ hdisj h₁ hcov
    have hf₂ := isAdmissibleGPair_of_disjoint_cover hf hO₂ hO₁ hI₂ hdisj.symm h₂
      (Set.union_comm Ω₁ Ω₂ ▸ hcov)
    refine BurnsideRing.mark_injective fun oL ↦ ?_
    rw [map_add, mark_ofMarks_fixedMark brouwerFixed hf (hmark f Ω hf) oL,
      mark_ofMarks_fixedMark brouwerFixed hf₁ (hmark f Ω₁ hf₁) oL,
      mark_ofMarks_fixedMark brouwerFixed hf₂ (hmark f Ω₂ hf₂) oL]
    let _ : BrouwerDegreeTheory (fixedSubmodule ℝ oL.out V) := brouwerFixed oL.out
    have hadm := isAdmissiblePair_fixedSubmodule hf oL.out
    refine brouwerDegreeZero_add_of_disjoint hadm.isOpen hadm.isBounded hadm.continuousOn
      (hO₁.preimage continuous_subtype_val) (hO₂.preimage continuous_subtype_val)
      (hdisj.preimage _) (Set.preimage_mono h₁) (Set.preimage_mono h₂) fun ⟨x, ⟨hcl, hxn⟩, hfx⟩ ↦ ?_
    by_cases hxΩ : x.1 ∈ Ω
    · exact hxn (hcov ⟨hxΩ, congr_arg Subtype.val hfx⟩)
    · exact hf.ne_zero_on_frontier x.1 ⟨continuous_subtype_val.closure_preimage_subset Ω hcl,
        hf.isOpen.interior_eq.symm ▸ hxΩ⟩ (congr_arg Subtype.val hfx)
  homotopy h Ω hhom t₁ ht₁ t₂ ht₂ := BurnsideRing.mark_injective fun oL ↦ by
    have hf₁ := hhom.admissible_at ht₁; have hf₂ := hhom.admissible_at ht₂
    rw [mark_ofMarks_fixedMark brouwerFixed hf₁ (hmark (h t₁) Ω hf₁) oL,
      mark_ofMarks_fixedMark brouwerFixed hf₂ (hmark (h t₂) Ω hf₂) oL]
    let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
    have hcm : ∀ t, clamp t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
      ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
    have hce : ∀ {t}, t ∈ Set.Icc (0 : ℝ) 1 → clamp t = t := fun ht ↦
      (max_eq_right (le_min zero_le_one ht.1)).trans (min_eq_right ht.2)
    let h' : ℝ → V → V := fun t ↦ h (clamp t)
    have heq' : ∀ t, MulAction.IsEquivariant G (h' t) :=
      fun t ↦ (hhom.admissible_at (hcm t)).isEquivariant
    have hhom' : IsAdmissibleGHomotopy G h' Ω :=
      ⟨fun t ht ↦ by dsimp [h']; rw [hce ht]; exact hhom.admissible_at ht,
       hhom.continuousOn_uncurry.comp ((continuous_const.max
        (continuous_const.min continuous_fst)).continuousOn.prodMk continuousOn_snd)
        fun ⟨t, _⟩ ⟨_, hx⟩ ↦ ⟨hcm t, hx⟩⟩
    let _ : BrouwerDegreeTheory (fixedSubmodule ℝ oL.out V) := brouwerFixed oL.out
    have hinv := isAdmissibleHomotopy_fixedSubmodule hhom' oL.out heq'
    have hslice : ∀ {t} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hf : MulAction.IsEquivariant G (h t)),
        (fun x : fixedSubmodule ℝ oL.out V ↦
          (⟨h t x.1, hf.mapsTo_fixedSubmodule oL.out x.2⟩ : fixedSubmodule ℝ oL.out V)) =
        (fun x ↦ ⟨h' t x.1, (heq' t).mapsTo_fixedSubmodule oL.out x.2⟩) :=
      fun ht _ ↦ funext fun x ↦ Subtype.ext (by simp [h', hce ht])
    change brouwerDegreeZero _ _ = brouwerDegreeZero _ _
    rw [hslice ht₁ hf₁.isEquivariant, hslice ht₂ hf₂.isEquivariant, brouwerDegreeZero_def,
      brouwerDegreeZero_def, hinv.brouwerDegree_eq ht₁, hinv.brouwerDegree_eq ht₂]
  normalization_of_mem {Ω} hadm h0 := BurnsideRing.mark_injective fun oL ↦ by
    rw [mark_ofMarks_fixedMark brouwerFixed hadm (hmark id Ω hadm) oL, BurnsideRing.mark_one]
    let _ : BrouwerDegreeTheory (fixedSubmodule ℝ oL.out V) := brouwerFixed oL.out
    exact brouwerDegreeZero_id (hadm.isOpen.preimage continuous_subtype_val)
      (isBounded_preimage_fixedSubmodule hadm.isBounded) h0
  normalization_of_notMem {Ω} hadm h0 := BurnsideRing.mark_injective fun oL ↦ by
    rw [mark_ofMarks_fixedMark brouwerFixed hadm (hmark id Ω hadm) oL, map_zero]
    let _ : BrouwerDegreeTheory (fixedSubmodule ℝ oL.out V) := brouwerFixed oL.out
    have hadm' := isAdmissiblePair_fixedSubmodule hadm oL.out; by_contra hne
    rcases exists_mem_and_eq_zero_of_brouwerDegreeZero_ne_zero hadm'.isOpen hadm'.isBounded
        hadm'.continuousOn hadm'.notMem_image_frontier hne with ⟨x, hxΩ, hx0⟩
    have hx' : x.1 = 0 := congr_arg Subtype.val hx0; exact h0 (hx' ▸ hxΩ)
  recurrence f Ω _ oL := BurnsideRing.coeff_ofMarks_recurrence_toFinite _ oL
/-- Evaluating `EquivariantDegreeTheory.ofBrouwerFixed` on $\emptyset$ gives $0$. -/
theorem EquivariantDegreeTheory.ofBrouwerFixed_deg_empty [Finite G]
    (brouwerFixed : ∀ H : Subgroup G, BrouwerDegreeTheory (fixedSubmodule ℝ H V))
    (hconj) (hmark) (f : V → V) :
    (EquivariantDegreeTheory.ofBrouwerFixed brouwerFixed hconj hmark).deg f ∅ = 0 := by
  have h0 : fixedMark brouwerFixed f ∅ = fun _ ↦ (0 : ℤ) := funext fun oL ↦ by
    classical unfold fixedMark; split_ifs with hf
    · let _ : BrouwerDegreeTheory (fixedSubmodule ℝ oL.out V) := brouwerFixed oL.out
      exact brouwerDegreeZero_empty _
    · rfl
  change BurnsideRing.ofMarks (fixedMark brouwerFixed f ∅) = 0
  rw [h0, BurnsideRing.ofMarks_const_zero]
end FixedSubmoduleBrouwer
section SubsingletonRealization
@[instance_reducible]
private noncomputable def subsingletonBrouwer (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] : BrouwerDegreeTheory E where
  deg _ Ω y := @ite ℤ (y ∈ Ω) (Classical.propDecidable _) 1 0
  congr_closure _ := rfl
  mem_image_of_deg_ne_zero _ _ _ _ hne := by
    classical split_ifs at hne with hy; exacts [⟨_, hy, Subsingleton.elim _ _⟩, (hne rfl).elim]
  deg_id _ _ hy := by classical simp [hy]
  deg_add_of_disjoint {_ U U₁ U₂ p} _ _ _ _ _ hdisj h₁ h₂ hnot := by
    classical by_cases hp : p ∈ U
    · by_cases hp₁ : p ∈ U₁
      · simp [hp, hp₁, Set.disjoint_left.mp hdisj hp₁]
      · by_cases hp₂ : p ∈ U₂
        · simp [hp, hp₁, hp₂]
        · exact False.elim (hnot ⟨p, ⟨subset_closure hp, fun hu ↦ hu.elim hp₁ hp₂⟩,
            Subsingleton.elim _ _⟩)
    · have hn₁ : p ∉ U₁ := fun h ↦ hp (h₁ h); have hn₂ : p ∉ U₂ := fun h ↦ hp (h₂ h)
      simp [hp, hn₁, hn₂]
  deg_homotopy_invariant {_ _ y} _ _ _ _ _ t _ := by
    classical simp [Subsingleton.elim (y t) (y 0)]
private lemma brouwerDegreeZero_eq_of_subsingleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] (B : BrouwerDegreeTheory E) {f : E → E} {Ω : Set E}
    (hf : IsAdmissiblePair f Ω) :
    @brouwerDegreeZero E _ _ B f Ω = @ite ℤ ((0 : E) ∈ Ω) (Classical.propDecidable _) 1 0 := by
  classical let _ : BrouwerDegreeTheory E := B
  by_cases h0 : (0 : E) ∈ Ω
  · simp only [h0, ↓reduceIte]
    rw [brouwerDegreeZero_congr_closure (f := f) (g := id) fun _ _ ↦ Subsingleton.elim _ _,
      brouwerDegreeZero_id hf.isOpen hf.isBounded h0]
  · simp only [h0, ↓reduceIte]
    have hempty : Ω = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      h0 (Subsingleton.elim x 0 ▸ hx)
    rw [hempty, brouwerDegreeZero_empty]
/-- Canonical Brouwer-backed `EquivariantDegreeTheory` on any `Subsingleton` $G$-representation. -/
@[instance_reducible]
noncomputable def subsingletonEquivariantDegreeTheory (G : Type*) [Group G] [Finite G]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V]
    [SMulCommClass G ℝ V] [Subsingleton V] : EquivariantDegreeTheory G V :=
  EquivariantDegreeTheory.ofBrouwerFixed
    (fun H ↦ subsingletonBrouwer (fixedSubmodule ℝ H V)) (fun _ _ _ _ _ _ ↦ rfl)
    (fun f Ω hf ↦ by
      classical
      have h : (fun oL : OrbitType G ↦ fixedDeg
          (fun H ↦ subsingletonBrouwer (fixedSubmodule ℝ H V)) oL.out hf.isEquivariant Ω) =
          fun oL ↦ BurnsideRing.mark oL (if (0 : V) ∈ Ω then (1 : BurnsideRing G) else 0) :=
        funext fun oL ↦ by
          change @ite ℤ ((0 : fixedSubmodule ℝ oL.out V) ∈ _) (Classical.propDecidable _) 1 0 = _
          by_cases h0 : (0 : V) ∈ Ω <;> simp [h0]
      exact h ▸ BurnsideRing.isMarkFunction_mark _)
variable {G V W : Type*} [Group G] [Finite G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
  [Subsingleton V] [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction G W]
  [SMulCommClass G ℝ W] [Subsingleton W]
/-- On a `Subsingleton` representation, `subsingletonEquivariantDegreeTheory` evaluates to $1$
if $0 \in \Omega$ and $0$ otherwise. -/
theorem subsingletonEquivariantDegreeTheory_deg (f : V → V) (Ω : Set V) :
    (subsingletonEquivariantDegreeTheory G V).deg f Ω =
      @ite (BurnsideRing G) ((0 : V) ∈ Ω) (Classical.propDecidable _) 1 0 := by
  classical
  have hfe : MulAction.IsEquivariant G f :=
    MulAction.isEquivariant_iff.mpr fun _ _ ↦ Subsingleton.elim _ _
  have hfun : fixedMark (fun H ↦ subsingletonBrouwer (fixedSubmodule ℝ H V)) f Ω =
      fun _ ↦ if (0 : V) ∈ Ω then (1 : ℤ) else 0 := funext fun oL ↦ by
    rw [fixedMark_of_isEquivariant _ hfe]
    change @ite ℤ ((0 : fixedSubmodule ℝ oL.out V) ∈ _) (Classical.propDecidable _) 1 0 = _; simp
  change BurnsideRing.ofMarks _ = _; rw [hfun]; by_cases h0 : (0 : V) ∈ Ω <;> simp [h0]
/-- `subsingletonEquivariantDegreeTheory` satisfies `SatisfiesSuspension`. -/
theorem satisfiesSuspension_subsingletonEquivariantDegreeTheory :
    SatisfiesSuspension (subsingletonEquivariantDegreeTheory G V).deg
      (subsingletonEquivariantDegreeTheory G (V × W)).deg := fun f Ω B _ _ _ _ h0B ↦ by
  classical rw [subsingletonEquivariantDegreeTheory_deg, subsingletonEquivariantDegreeTheory_deg]
  by_cases h0V : (0 : V) ∈ Ω <;> simp [h0V, h0B]
/-- `subsingletonEquivariantDegreeTheory` satisfies `SatisfiesMultiplicativity`. -/
theorem satisfiesMultiplicativity_subsingletonEquivariantDegreeTheory :
    SatisfiesMultiplicativity (subsingletonEquivariantDegreeTheory G V).deg
      (subsingletonEquivariantDegreeTheory G W).deg
      (subsingletonEquivariantDegreeTheory G (V × W)).deg := fun f₁ Ω₁ f₂ Ω₂ _ _ ↦ by
  classical rw [subsingletonEquivariantDegreeTheory_deg, subsingletonEquivariantDegreeTheory_deg,
    subsingletonEquivariantDegreeTheory_deg]
  by_cases h₁ : (0 : V) ∈ Ω₁ <;> by_cases h₂ : (0 : W) ∈ Ω₂ <;> simp [h₁, h₂]
end SubsingletonRealization

/-- On $\mathbb{R}$ with $G = \mathbb{Z}^\times \cong \mathbb{Z}/2\mathbb{Z}$ acting by scalar
multiplication, the $G$-fixed point set is $\{0\}$. -/
theorem fixedPointsSet_top_units_int_real {x : ℝ}
    (hx : x ∈ MulAction.fixedPointsSet (⊤ : Subgroup ℤˣ) ℝ) : x = 0 := by
  have h := MulAction.mem_fixedPointsSet_iff.mp hx (-1 : ℤˣ) trivial
  simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at h; linarith

private lemma subgroup_units_int_eq_bot_or_top' (H : Subgroup ℤˣ) : H = ⊥ ∨ H = ⊤ := by
  by_cases hneg : (-1 : ℤˣ) ∈ H
  · right; ext u; rcases Int.units_eq_one_or u with rfl | rfl <;> simp [hneg]
  · left; ext u; rcases Int.units_eq_one_or u with rfl | rfl <;> simp [hneg]
private lemma not_top_le_bot_units_int : ¬ ((⊤ : OrbitType ℤˣ) ≤ ⊥) := fun hle ↦ by
  rcases OrbitType.mk_le_mk_iff.mp hle with ⟨g, hg⟩
  exact absurd ((MulEquiv.injective (MulAut.conj g)) ((Subgroup.mem_bot.mp
    (hg ⟨-1, Subgroup.mem_top (-1), rfl⟩)).trans (map_one _).symm)) (by decide)
private lemma subsingleton_fixedSubmodule_units_int_ne_bot {H : Subgroup ℤˣ} (hH : H ≠ ⊥) :
    Subsingleton (fixedSubmodule ℝ H ℝ) := by
  rcases (subgroup_units_int_eq_bot_or_top' H).resolve_left hH with rfl
  exact ⟨fun x y ↦ Subtype.ext
    ((fixedPointsSet_top_units_int_real (coe_fixedSubmodule ℝ (⊤ : Subgroup ℤˣ) ℝ ▸ x.2)).trans
      (fixedPointsSet_top_units_int_real (coe_fixedSubmodule ℝ (⊤ : Subgroup ℤˣ) ℝ ▸ y.2)).symm)⟩
private def unitsIntFixedBotEquiv {H : Subgroup ℤˣ} (hH : H = ⊥) :
    ℝ ≃L[ℝ] fixedSubmodule ℝ H ℝ :=
  LinearIsometryEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ ⟨x, mem_fixedSubmodule_iff.mpr fun g hg ↦ by
        subst hH; rw [Subgroup.mem_bot.mp hg, one_smul]⟩
      invFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl, norm_map' := fun _ ↦ rfl }
@[instance_reducible]
private noncomputable def unitsIntRealFixedBrouwer (H : Subgroup ℤˣ) :
    BrouwerDegreeTheory (fixedSubmodule ℝ H ℝ) :=
  @dite (BrouwerDegreeTheory (fixedSubmodule ℝ H ℝ)) (H = ⊥) (Classical.propDecidable _)
    (fun hH ↦ PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv
      (unitsIntFixedBotEquiv hH))
    (fun hH ↦ @subsingletonBrouwer (fixedSubmodule ℝ H ℝ) _ _
      (subsingleton_fixedSubmodule_units_int_ne_bot hH))

private lemma dvd_brouwerDegreeZero_units_int_of_notMem {f : ℝ → ℝ} {Ω : Set ℝ}
    (hf : IsAdmissibleGPair ℤˣ f Ω) (h0 : (0 : ℝ) ∉ Ω) : (2 : ℤ) ∣ brouwerDegreeZero f Ω := by
  let Ωp : Set ℝ := Ω ∩ Set.Ioi 0; let Ωm : Set ℝ := Ω ∩ Set.Iio 0
  have hOp : IsOpen Ωp := hf.isOpen.inter isOpen_Ioi
  have hadd := brouwerDegreeZero_add_of_disjoint hf.isOpen hf.isBounded hf.continuousOn hOp
    (hf.isOpen.inter isOpen_Iio) (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ lt_asymm hx₁.2 hx₂.2)
    Set.inter_subset_left Set.inter_subset_left fun ⟨x, ⟨hxcl, hxn⟩, hfx⟩ ↦ by
      by_cases hxΩ : x ∈ Ω
      · rcases lt_or_gt_of_ne (fun h : x = 0 ↦ h0 (h ▸ hxΩ)) with hlt | hgt
        exacts [hxn (Or.inr ⟨hxΩ, hlt⟩), hxn (Or.inl ⟨hxΩ, hgt⟩)]
      · exact hf.ne_zero_on_frontier x ⟨hxcl, hf.isOpen.interior_eq.symm ▸ hxΩ⟩ hfx
  have hfrp : (0 : ℝ) ∉ f '' frontier Ωp := fun ⟨x, hx, hfx⟩ ↦ by
    have hge : 0 ≤ x :=
      closure_minimal (Set.inter_subset_right.trans Set.Ioi_subset_Ici_self) isClosed_Ici hx.1
    exact hf.ne_zero_on_frontier x ⟨closure_mono Set.inter_subset_left hx.1,
      hf.isOpen.interior_eq.symm ▸ fun hxΩ ↦ hx.2 (hOp.interior_eq.symm ▸
        ⟨hxΩ, lt_of_le_of_ne hge fun heq ↦ h0 (heq.symm ▸ hxΩ)⟩)⟩ hfx
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.neg ℝ
  have heq1 := @brouwerDegree_eq_brouwerDegree1D
    (PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv e) f Ωp 0 hOp
    (hf.isBounded.subset Set.inter_subset_left)
    (hf.continuousOn.mono (closure_mono Set.inter_subset_left)) hfrp
  rw [@brouwerDegree_def ℝ _ _ (PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv e),
    PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv_deg,
    ← brouwerDegree_real_eq_brouwerDegree1D] at heq1
  have hfun : (e.symm ∘ f ∘ e) = f := funext fun x ↦ by
    have hfu := MulAction.isEquivariant_iff.mp hf.isEquivariant (-1 : ℤˣ) x
    simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at hfu
    simp [e, Function.comp_apply, hfu]
  have hinv_neg : ∀ {x : ℝ}, -x ∈ Ω ↔ x ∈ Ω := fun {x} ↦
    ⟨fun h ↦ by simpa [Units.smul_def] using
        PaperLib.MulAction.isInvariantSet_iff.mp hf.isInvariant (-1 : ℤˣ) h,
     fun h ↦ by simpa [Units.smul_def] using
        PaperLib.MulAction.isInvariantSet_iff.mp hf.isInvariant (-1 : ℤˣ) h⟩
  have hpre : e ⁻¹' Ωp = Ωm := Set.ext fun x ↦ by simp [Ωp, Ωm, e, hinv_neg]
  have hdeg_eq : brouwerDegreeZero f Ωm = brouwerDegreeZero f Ωp := by
    rw [brouwerDegreeZero_def, brouwerDegreeZero_def]; simpa [hfun, hpre, map_zero] using heq1
  exact ⟨brouwerDegreeZero f Ωp, by linarith⟩

private lemma dvd_brouwerDegreeZero_units_int {f : ℝ → ℝ} {Ω : Set ℝ}
    (hf : IsAdmissibleGPair ℤˣ f Ω) :
    (2 : ℤ) ∣ (brouwerDegreeZero f Ω - @ite ℤ ((0 : ℝ) ∈ Ω) (Classical.propDecidable _) 1 0) := by
  classical split_ifs with h0
  · rcases Metric.isOpen_iff.mp hf.isOpen 0 h0 with ⟨ε, hε, hball⟩
    let r : ℝ := ε / 2; have hr : 0 < r := half_pos hε
    have hcb : Metric.closedBall (0 : ℝ) r ⊆ Ω :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    let θ : ℝ → ℝ := fun x ↦ max 0 (min 1 ((2 * |x| - r) / r))
    let g : ℝ → ℝ := fun x ↦ (1 - θ x) * x + θ x * f x
    have hθ_cont : Continuous θ := continuous_const.max (continuous_const.min
      (((continuous_const.mul continuous_abs).sub continuous_const).div_const r))
    have hg_cont : ContinuousOn g (closure Ω) :=
      (((continuous_const.sub hθ_cont).mul continuous_id).continuousOn).add
        (hθ_cont.continuousOn.mul hf.continuousOn)
    have hg_small : ∀ {x : ℝ}, |x| ≤ r / 2 → g x = x := fun {x} hx ↦ by
      have hnp : (2 * |x| - r) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
      simp [g, θ, max_eq_left (le_trans (min_le_right _ _) hnp)]
    have hfg_fr : Set.EqOn f g (frontier Ω) := fun x hx ↦ by
      have hgt : r < |x| := not_le.mp fun h ↦ hx.2 (hf.isOpen.interior_eq.symm ▸
        hcb (by simpa [Metric.mem_closedBall, Real.dist_eq] using h))
      simp [g, θ, min_eq_left ((le_div_iff₀ hr).mpr (by linarith : 1 * r ≤ 2 * |x| - r))]
    have hg_nz_cb : ∀ {x : ℝ}, x ∈ Metric.closedBall (0 : ℝ) (r / 3) →
        x ∉ Metric.ball (0 : ℝ) (r / 3) → g x ≠ 0 := fun {x} hcb₃ hb₃ hgx ↦ by
      have hle : |x| ≤ r / 3 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hcb₃
      have hge : r / 3 ≤ |x| := by simpa [Metric.mem_ball, Real.dist_eq, not_lt] using hb₃
      linarith [abs_nonpos_iff.mpr ((hg_small (by linarith)).symm.trans hgx)]
    have hdeg_fg := brouwerDegreeZero_eq_of_eq_on_frontier hf.isOpen hf.isBounded hf.continuousOn
      hg_cont hf.notMem_image_frontier hfg_fr
    let Ω₁ : Set ℝ := Metric.ball (0 : ℝ) (r / 3)
    let Ω₂ : Set ℝ := Ω \ Metric.closedBall (0 : ℝ) (r / 3)
    have hO₂ : IsOpen Ω₂ := hf.isOpen.sdiff Metric.isClosed_closedBall
    have hdisj : Disjoint Ω₁ Ω₂ :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (Metric.ball_subset_closedBall hx₁)
    have hadd := brouwerDegreeZero_add_of_disjoint hf.isOpen hf.isBounded hg_cont
      Metric.isOpen_ball hO₂ hdisj ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith))).trans hcb) Set.sdiff_subset
      fun ⟨x, ⟨hxcl, hxn⟩, hgx⟩ ↦ by
        by_cases hxΩ : x ∈ Ω
        · by_cases hcb₃ : x ∈ Metric.closedBall (0 : ℝ) (r / 3)
          · exact hg_nz_cb hcb₃ (fun hb ↦ hxn (Or.inl hb)) hgx
          · exact hxn (Or.inr ⟨hxΩ, hcb₃⟩)
        · exact hf.ne_zero_on_frontier x ⟨hxcl, hf.isOpen.interior_eq.symm ▸ hxΩ⟩
            ((hfg_fr ⟨hxcl, hf.isOpen.interior_eq.symm ▸ hxΩ⟩).trans hgx)
    have hdeg₁ : brouwerDegreeZero g Ω₁ = 1 := by
      have hcl₁ : closure Ω₁ ⊆ Metric.closedBall (0 : ℝ) (r / 2) :=
        (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
          (Metric.closedBall_subset_closedBall (by linarith))
      rw [brouwerDegreeZero_congr_closure (f := g) (g := id) fun x hx ↦
        hg_small (by simpa [Metric.mem_closedBall, Real.dist_eq] using hcl₁ hx)]
      exact brouwerDegreeZero_id Metric.isOpen_ball Metric.isBounded_ball
        (Metric.mem_ball_self (by positivity))
    have hg_adm : IsAdmissibleGPair ℤˣ g Ω₂ := by
      refine ⟨hO₂, hf.isBounded.subset Set.sdiff_subset,
        PaperLib.MulAction.isInvariantSet_iff.mpr fun u x hx ↦
          ⟨PaperLib.MulAction.isInvariantSet_iff.mp hf.isInvariant u hx.1,
           fun h ↦ hx.2 (by rcases Int.units_eq_one_or u with rfl | rfl <;> simpa using h)⟩,
        MulAction.isEquivariant_iff.mpr fun u x ↦ ?_,
        hg_cont.mono (closure_mono Set.sdiff_subset), fun x hx hgx ↦ ?_⟩
      · rcases Int.units_eq_one_or u with rfl | rfl
        · simp
        · have hfu := MulAction.isEquivariant_iff.mp hf.isEquivariant (-1 : ℤˣ) x
          simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at hfu ⊢
          simp only [g, θ, abs_neg, hfu]; ring
      · by_cases hxΩ : x ∈ Ω
        · by_cases hcb₃ : x ∈ Metric.closedBall (0 : ℝ) (r / 3)
          · exact hg_nz_cb hcb₃
              (fun hb ↦ Set.disjoint_left.mp (hdisj.closure_right Metric.isOpen_ball) hb hx.1) hgx
          · exact hx.2 (hO₂.interior_eq.symm ▸ ⟨hxΩ, hcb₃⟩)
        · have hfr : x ∈ frontier Ω :=
            ⟨closure_mono Set.sdiff_subset hx.1, hf.isOpen.interior_eq.symm ▸ hxΩ⟩
          exact hf.ne_zero_on_frontier x hfr ((hfg_fr hfr).trans hgx)
    rcases dvd_brouwerDegreeZero_units_int_of_notMem hg_adm
      (fun h ↦ h.2 (Metric.mem_closedBall_self (by positivity))) with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  · simpa using dvd_brouwerDegreeZero_units_int_of_notMem hf h0

private noncomputable def unitsIntCand (f : ℝ → ℝ) (Ω : Set ℝ) : BurnsideRing ℤˣ :=
  @ite (BurnsideRing ℤˣ) ((0 : ℝ) ∈ Ω) (Classical.propDecidable _) 1 0 +
    ((brouwerDegreeZero f Ω - @ite ℤ ((0 : ℝ) ∈ Ω) (Classical.propDecidable _) 1 0) / 2) •
      BurnsideRing.basis ⊥

private lemma mark_unitsIntCand {f : ℝ → ℝ} {Ω : Set ℝ} (hf : IsAdmissibleGPair ℤˣ f Ω)
    (oL : OrbitType ℤˣ) :
    BurnsideRing.mark oL (unitsIntCand f Ω) =
      fixedDeg unitsIntRealFixedBrouwer oL.out hf.isEquivariant Ω := by
  classical rcases dvd_brouwerDegreeZero_units_int hf with ⟨k, hk⟩
  have hdiv : (brouwerDegreeZero f Ω -
      @ite ℤ ((0 : ℝ) ∈ Ω) (Classical.propDecidable _) 1 0) / 2 = k := by omega
  have hcard : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  unfold unitsIntCand; rw [hdiv, map_add, map_zsmul, smul_eq_mul]
  change _ = (unitsIntRealFixedBrouwer oL.out).deg _ _ 0
  rcases subgroup_units_int_eq_bot_or_top' oL.out with hout | hout
  · have hoL : oL = ⊥ := by rw [← OrbitType.mk_out oL, hout]; rfl
    have hinst : unitsIntRealFixedBrouwer oL.out =
        PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv
          (unitsIntFixedBotEquiv hout) := by simp [unitsIntRealFixedBrouwer, hout]
    conv_lhs => rw [hoL, BurnsideRing.mark_basis, OrbitType.subconjugateCount_self,
      OrbitType.weylCard_bot, hcard]
    rw [hinst, PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv_deg]
    change _ = brouwerDegreeZero f Ω; by_cases h0 : (0 : ℝ) ∈ Ω <;> simp [h0] at hk ⊢ <;> omega
  · have hoL : oL = ⊤ := by rw [← OrbitType.mk_out oL, hout]; rfl
    have hne : oL.out ≠ ⊥ := fun h ↦
      absurd (Subgroup.mem_bot.mp (h ▸ hout ▸ Subgroup.mem_top (-1 : ℤˣ))) (by decide)
    let _ : Subsingleton (fixedSubmodule ℝ oL.out ℝ) :=
      subsingleton_fixedSubmodule_units_int_ne_bot hne
    have hinst : unitsIntRealFixedBrouwer oL.out =
        subsingletonBrouwer (fixedSubmodule ℝ oL.out ℝ) := by simp [unitsIntRealFixedBrouwer, hne]
    conv_lhs => rw [hoL, BurnsideRing.mark_basis,
      OrbitType.subconjugateCount_eq_zero_of_not_le not_top_le_bot_units_int]
    rw [hinst]
    change _ = @ite ℤ ((0 : fixedSubmodule ℝ oL.out ℝ) ∈ _) (Classical.propDecidable _) 1 0
    by_cases h0 : (0 : ℝ) ∈ Ω <;> simp [h0]

/-- Concrete Brouwer-backed instantiation of `EquivariantDegreeTheory` for $G = \mathbb{Z}^\times$
acting by reflection on $\mathbb{R}$, combining the global 1D Brouwer degree on
$\mathbb{R}^{\{1\}} \simeq \mathbb{R}$ with the zero-dimensional Brouwer degree on
$\mathbb{R}^{\mathbb{Z}^\times} = \{0\}$ via one-dimensional Borsuk parity. -/
@[instance_reducible]
noncomputable def unitsIntRealEquivariantDegreeTheory : EquivariantDegreeTheory ℤˣ ℝ :=
  EquivariantDegreeTheory.ofBrouwerFixed unitsIntRealFixedBrouwer
    (fun _ _ _ H₁ _ hconj ↦ by
      rcases Subgroup.isConjugate_iff.mp hconj with ⟨g, rfl⟩
      rw [show MulAut.conj g • H₁ = H₁ by ext u; simp])
    (fun f Ω hf ↦ (show (fun oL ↦ fixedDeg unitsIntRealFixedBrouwer oL.out hf.isEquivariant Ω) =
      fun oL ↦ BurnsideRing.mark oL (unitsIntCand f Ω) from
        funext fun oL ↦ (mark_unitsIntCand hf oL).symm) ▸ BurnsideRing.isMarkFunction_mark _)
/-- Explicit Burnside-ring formula for `unitsIntRealEquivariantDegreeTheory` on every admissible
$\mathbb{Z}^\times$-pair $(f, \Omega)$ on $\mathbb{R}$. -/
theorem unitsIntRealEquivariantDegreeTheory_deg_of_admissible {f : ℝ → ℝ} {Ω : Set ℝ}
    (hf : IsAdmissibleGPair ℤˣ f Ω) :
    unitsIntRealEquivariantDegreeTheory.deg f Ω =
      @ite (BurnsideRing ℤˣ) ((0 : ℝ) ∈ Ω) (Classical.propDecidable _) 1 0 +
        ((brouwerDegreeZero f Ω - @ite ℤ ((0 : ℝ) ∈ Ω) (Classical.propDecidable _) 1 0) / 2) •
          BurnsideRing.basis ⊥ := by
  change BurnsideRing.ofMarks (fixedMark unitsIntRealFixedBrouwer f Ω) = unitsIntCand f Ω
  rw [show fixedMark unitsIntRealFixedBrouwer f Ω =
      fun oL ↦ BurnsideRing.mark oL (unitsIntCand f Ω) from funext fun oL ↦
        (fixedMark_of_isEquivariant _ hf.isEquivariant Ω oL).trans (mark_unitsIntCand hf oL).symm,
    BurnsideRing.ofMarks_mark]
/-- Evaluating `unitsIntRealEquivariantDegreeTheory` on `(id, Metric.ball 0 1)` yields $1$. -/
@[simp] theorem unitsIntRealEquivariantDegreeTheory_id_ball :
    unitsIntRealEquivariantDegreeTheory.deg id (Metric.ball (0 : ℝ) 1) = 1 :=
  unitsIntRealEquivariantDegreeTheory.normalization_of_mem
    (isAdmissibleGPair_id_ball (fun g x ↦ by
      rcases Int.units_eq_one_or g with rfl | rfl <;> simp [Units.smul_def]) zero_lt_one)
    (Metric.mem_ball_self zero_lt_one)
/-- Evaluating `unitsIntRealEquivariantDegreeTheory` on $\emptyset$ yields $0$. -/
theorem unitsIntRealEquivariantDegreeTheory_empty (f : ℝ → ℝ) :
    unitsIntRealEquivariantDegreeTheory.deg f ∅ = 0 :=
  EquivariantDegreeTheory.ofBrouwerFixed_deg_empty _ _ _ f
/-- Evaluating `unitsIntRealEquivariantDegreeTheory` on $(-\mathrm{Id}_{\mathbb{R}}, B_1(0))$
yields $1 - (\{1\}) \in A(\mathbb{Z}^\times)$. -/
theorem unitsIntRealEquivariantDegreeTheory_neg_ball :
    unitsIntRealEquivariantDegreeTheory.deg (fun x : ℝ ↦ -x) (Metric.ball (0 : ℝ) 1) =
      1 - BurnsideRing.basis ⊥ := by
  have hadm : IsAdmissibleGPair ℤˣ (fun x : ℝ ↦ -x) (Metric.ball (0 : ℝ) 1) :=
    ⟨Metric.isOpen_ball, Metric.isBounded_ball,
      PaperLib.MulAction.isInvariantSet_iff.mpr fun u x hx ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;> simpa [Units.smul_def] using hx,
      MulAction.isEquivariant_iff.mpr fun u x ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def],
      continuous_neg.continuousOn, fun x hx h0 ↦ (neg_eq_zero.mp h0 ▸ hx).2
        ((Metric.isOpen_ball (x := (0 : ℝ)) (ε := 1)).interior_eq.symm ▸
          Metric.mem_ball_self zero_lt_one)⟩
  classical rw [unitsIntRealEquivariantDegreeTheory_deg_of_admissible hadm, brouwerDegreeZero_def,
    brouwerDegree_neg_unit_ball]; simp [Metric.mem_ball_self zero_lt_one, sub_eq_add_neg]
/-- On $B_1(0) \subseteq \mathbb{R}$, the reflection $x \mapsto -x$ has degree $\neq 1$. -/
theorem unitsIntRealEquivariantDegreeTheory_neg_ball_ne_one :
    unitsIntRealEquivariantDegreeTheory.deg (fun x : ℝ ↦ -x) (Metric.ball (0 : ℝ) 1) ≠ 1 := by
  rw [unitsIntRealEquivariantDegreeTheory_neg_ball]; intro h
  have hc := congr_arg (fun a : BurnsideRing ℤˣ ↦ a.coeff ⊥) h
  simp [BurnsideRing.one_def, BurnsideRing.coeff_basis_of_ne
    (show (⊤ : OrbitType ℤˣ) ≠ ⊥ from fun heq ↦ not_top_le_bot_units_int (heq ▸ le_rfl)),
    BurnsideRing.coeff_basis_self] at hc
/-- Free-orbit witness: on $\{x \in \mathbb{R} \mid \frac{1}{2} < |x| < 2\}$, $x \mapsto x^3 - x$
with free zero orbit $\{\pm 1\}$ has $\mathbb{Z}^\times$-equivariant degree $(\{1\})$. -/
theorem unitsIntRealEquivariantDegreeTheory_cubic_annulus :
    unitsIntRealEquivariantDegreeTheory.deg (fun x : ℝ ↦ x ^ 3 - x)
      {x : ℝ | (1 / 2 : ℝ) < |x| ∧ |x| < 2} = BurnsideRing.basis ⊥ := by
  set Ω : Set ℝ := {x : ℝ | (1 / 2 : ℝ) < |x| ∧ |x| < 2}; set f : ℝ → ℝ := fun x ↦ x ^ 3 - x
  have hΩ_eq : Ω = Set.Ioo (-2 : ℝ) (-(1 / 2)) ∪ Set.Ioo (1 / 2 : ℝ) 2 := by
    ext x; simp only [Ω, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo]
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ by linarith) id⟩
    · rw [abs_of_neg hx]; exact ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨by linarith, by linarith⟩,
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩) (fun ⟨h1, _⟩ ↦ by linarith)⟩
  have hopen : IsOpen Ω := by rw [hΩ_eq]; exact isOpen_Ioo.union isOpen_Ioo
  have hcont : Continuous f := (continuous_pow 3).sub continuous_id
  have hadm : IsAdmissibleGPair ℤˣ f Ω := by
    refine ⟨hopen, (Metric.isBounded_ball (x := (0 : ℝ)) (r := 2)).subset fun x hx ↦ by
        simpa [Metric.mem_ball, Real.dist_eq] using hx.2,
      PaperLib.MulAction.isInvariantSet_iff.mpr fun u x hx ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;> simpa [Ω, Units.smul_def] using hx,
      MulAction.isEquivariant_iff.mpr fun u x ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;> simp [f, Units.smul_def]; ring,
      hcont.continuousOn, fun x hx h0 ↦ ?_⟩
    have hcl : (1 / 2 : ℝ) ≤ |x| ∧ |x| ≤ 2 :=
      closure_minimal (s := Ω) (t := {y : ℝ | (1 / 2 : ℝ) ≤ |y| ∧ |y| ≤ 2})
        (fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩) ((isClosed_le continuous_const continuous_abs).inter
          (isClosed_le continuous_abs continuous_const)) hx.1
    rcases mul_eq_zero.mp (show x * (x - 1) * (x + 1) = 0 by dsimp [f] at h0; linarith) with h1 | h2
    · rcases mul_eq_zero.mp h1 with rfl | h1'
      · norm_num at hcl
      · rw [sub_eq_zero.mp h1'] at hx; exact hx.2 (hopen.interior_eq.symm ▸ by norm_num [Ω])
    · rw [eq_neg_of_add_eq_zero_left h2] at hx
      exact hx.2 (hopen.interior_eq.symm ▸ by norm_num [Ω])
  have hadd := brouwerDegreeZero_add_of_disjoint hadm.isOpen hadm.isBounded hadm.continuousOn
    isOpen_Ioo isOpen_Ioo (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
    (hΩ_eq ▸ Set.subset_union_left) (hΩ_eq ▸ Set.subset_union_right)
    fun ⟨x, ⟨hxcl, hxnot⟩, hfx⟩ ↦
      hadm.ne_zero_on_frontier x ⟨hxcl, hopen.interior_eq.symm ▸ (hΩ_eq.symm ▸ hxnot)⟩ hfx
  have hdegL : brouwerDegreeZero f (Set.Ioo (-2 : ℝ) (-(1 / 2))) = 1 :=
    (brouwerDegreeZero_def _ _).trans (brouwerDegree_Ioo_eq_one_of_lt_of_lt (by norm_num)
      hcont.continuousOn (by norm_num [f]) (by norm_num [f]))
  have hdegR : brouwerDegreeZero f (Set.Ioo (1 / 2 : ℝ) 2) = 1 :=
    (brouwerDegreeZero_def _ _).trans (brouwerDegree_Ioo_eq_one_of_lt_of_lt (by norm_num)
      hcont.continuousOn (by norm_num [f]) (by norm_num [f]))
  classical rw [unitsIntRealEquivariantDegreeTheory_deg_of_admissible hadm, hadd, hdegL, hdegR]
  simp [show (0 : ℝ) ∉ Ω by norm_num [Ω]]
/-- The free-orbit cubic witness has nonzero $\mathbb{Z}^\times$-equivariant degree. -/
theorem unitsIntRealEquivariantDegreeTheory_cubic_annulus_ne_zero :
    unitsIntRealEquivariantDegreeTheory.deg (fun x : ℝ ↦ x ^ 3 - x)
      {x : ℝ | (1 / 2 : ℝ) < |x| ∧ |x| < 2} ≠ 0 := by
  rw [unitsIntRealEquivariantDegreeTheory_cubic_annulus]; intro h
  simpa [BurnsideRing.coeff_basis_self] using congr_arg (fun a : BurnsideRing ℤˣ ↦ a.coeff ⊥) h
/-- Global uniqueness of the $\mathbb{Z}^\times$-equivariant Brouwer degree on $\mathbb{R}$:
every `EquivariantDegreeTheory ℤˣ ℝ` agrees with `unitsIntRealEquivariantDegreeTheory` on all
admissible $\mathbb{Z}^\times$-pairs $(f, \Omega)$. -/
theorem unitsIntRealEquivariantDegreeTheory_unique (T : EquivariantDegreeTheory ℤˣ ℝ)
    {f : ℝ → ℝ} {Ω : Set ℝ} (hf : IsAdmissibleGPair ℤˣ f Ω) :
    T.deg f Ω = unitsIntRealEquivariantDegreeTheory.deg f Ω := by
  refine EquivariantDegreeTheory.deg_eq_of_degFixed_eq hf fun oL ↦ ?_
  rw [← OrbitType.mk_out oL, T.degFixed_eq f Ω hf oL.out,
    unitsIntRealEquivariantDegreeTheory.degFixed_eq f Ω hf oL.out]
  rcases subgroup_units_int_eq_bot_or_top' oL.out with hout | hout
  · have hU : @brouwerDegreeZero (fixedSubmodule ℝ oL.out ℝ) _ _
        (unitsIntRealEquivariantDegreeTheory.brouwerFixed oL.out)
        (fun x ↦ ⟨f x.1, hf.isEquivariant.mapsTo_fixedSubmodule oL.out x.2⟩)
        ((Subtype.val : fixedSubmodule ℝ oL.out ℝ → ℝ) ⁻¹' Ω) = brouwerDegree1D f Ω 0 := by
      have hinst : unitsIntRealFixedBrouwer oL.out =
          PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv
            (unitsIntFixedBotEquiv hout) := by simp [unitsIntRealFixedBrouwer, hout]
      change (unitsIntRealFixedBrouwer oL.out).deg _ _ 0 = brouwerDegree1D f Ω 0
      rw [hinst, PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv_deg]
      exact brouwerDegree_real_eq_brouwerDegree1D f Ω 0
    let _ : BrouwerDegreeTheory (fixedSubmodule ℝ oL.out ℝ) := T.brouwerFixed oL.out
    let B : BrouwerDegreeTheory ℝ := PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv
      (unitsIntFixedBotEquiv hout).symm
    have hT : @brouwerDegreeZero (fixedSubmodule ℝ oL.out ℝ) _ _ (T.brouwerFixed oL.out)
        (fun x ↦ ⟨f x.1, hf.isEquivariant.mapsTo_fixedSubmodule oL.out x.2⟩)
        ((Subtype.val : fixedSubmodule ℝ oL.out ℝ → ℝ) ⁻¹' Ω) = @brouwerDegree ℝ _ _ B f Ω 0 := by
      change (T.brouwerFixed oL.out).deg _ _ 0 = B.deg f Ω 0
      rw [PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv_deg]; rfl
    rw [hT, hU]
    exact @brouwerDegree_eq_brouwerDegree1D B f Ω 0 hf.isOpen hf.isBounded hf.continuousOn
      hf.notMem_image_frontier
  · have hne : oL.out ≠ ⊥ := fun h ↦
      absurd (Subgroup.mem_bot.mp (h ▸ hout ▸ Subgroup.mem_top (-1 : ℤˣ))) (by decide)
    let _ : Subsingleton (fixedSubmodule ℝ oL.out ℝ) :=
      subsingleton_fixedSubmodule_units_int_ne_bot hne
    have hadm := isAdmissiblePair_fixedSubmodule hf oL.out
    rw [brouwerDegreeZero_eq_of_subsingleton (T.brouwerFixed oL.out) hadm,
      brouwerDegreeZero_eq_of_subsingleton
        (unitsIntRealEquivariantDegreeTheory.brouwerFixed oL.out) hadm]
end EquivariantDegreeRealizations
section EquivariantWitnesses
private lemma norm_units_int_smul_real (g : ℤˣ) (x : ℝ) : ‖g • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp [Units.smul_def]
/-- Positive witness for `IsAdmissibleGPair` under $\mathbb{Z}^\times$ on $\mathbb{R}$. -/
theorem exists_isAdmissibleGPair :
    ∃ (f : ℝ → ℝ) (Ω : Set ℝ), Ω.Nonempty ∧ IsAdmissibleGPair ℤˣ f Ω :=
  ⟨id, Metric.ball 0 1, ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    isAdmissibleGPair_id_ball norm_units_int_smul_real zero_lt_one⟩
/-- Negative witness for `IsAdmissibleGPair` under $\mathbb{Z}^\times$ on $\mathbb{R}$. -/
theorem exists_not_isAdmissibleGPair : ∃ (f : ℝ → ℝ) (Ω : Set ℝ), ¬ IsAdmissibleGPair ℤˣ f Ω :=
  ⟨fun _ ↦ 0, Metric.ball 0 1, not_isAdmissibleGPair_const_ball⟩
/-- Positive witness for `IsAdmissibleGHomotopy` under $\mathbb{Z}^\times$ on $\mathbb{R}$. -/
theorem exists_isAdmissibleGHomotopy :
    ∃ (h : ℝ → ℝ → ℝ) (Ω : Set ℝ), Ω.Nonempty ∧ IsAdmissibleGHomotopy ℤˣ h Ω :=
  ⟨fun _ ↦ id, Metric.ball 0 1, ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    (isAdmissibleGPair_id_ball norm_units_int_smul_real zero_lt_one).const_homotopy⟩
/-- Negative witness for `IsAdmissibleGHomotopy` under $\mathbb{Z}^\times$ on $\mathbb{R}$. -/
theorem exists_not_isAdmissibleGHomotopy :
    ∃ (h : ℝ → ℝ → ℝ) (Ω : Set ℝ), ¬ IsAdmissibleGHomotopy ℤˣ h Ω :=
  ⟨fun _ _ ↦ 0, Metric.ball 0 1, not_isAdmissibleGHomotopy_const_ball⟩
/-- Positive witness for `IsNormalIn` under $\mathbb{Z}^\times$ on $\mathbb{R}$. -/
theorem exists_isNormalIn : ∃ (f : ℝ → ℝ) (Ω : Set ℝ), Ω.Nonempty ∧ IsNormalIn ℤˣ f Ω :=
  ⟨id, Metric.ball 0 1, ⟨0, Metric.mem_ball_self zero_lt_one⟩, isNormalIn_id _⟩
/-- Negative witness for `IsNormalIn` under $\mathbb{Z}^\times$ on $\mathbb{R}$. -/
theorem exists_not_isNormalIn : ∃ (f : ℝ → ℝ) (Ω : Set ℝ), ¬ IsNormalIn ℤˣ f Ω := by
  refine ⟨fun _ ↦ 0, Metric.ball 0 1, not_isNormalIn_zero_ball (v := 1) ?_ one_ne_zero⟩
  rw [Submodule.mem_orthogonal]; intro u hu
  have hu0 : u = 0 :=
    fixedPointsSet_top_units_int_real (coe_fixedSubmodule ℝ (⊤ : Subgroup ℤˣ) ℝ ▸ hu)
  rw [hu0, inner_zero_left]
/-- Positive witness for `IsRegularNormalMap` under $\mathbb{Z}^\times$ on $\mathbb{R}$. -/
theorem exists_isRegularNormalMap :
    ∃ (f : ℝ → ℝ) (Ω : Set ℝ), Ω.Nonempty ∧ IsRegularNormalMap ℤˣ f Ω :=
  ⟨id, Metric.ball 0 1, ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    isRegularNormalMap_id_ball norm_units_int_smul_real⟩
/-- Negative witness for `IsRegularNormalMap` under $\mathbb{Z}^\times$ on $\mathbb{R}$. -/
theorem exists_not_isRegularNormalMap : ∃ (f : ℝ → ℝ) (Ω : Set ℝ), ¬ IsRegularNormalMap ℤˣ f Ω :=
  ⟨fun _ ↦ 0, Metric.ball 0 1, not_isRegularNormalMap_zero_ball⟩
end EquivariantWitnesses
end Dynamics
