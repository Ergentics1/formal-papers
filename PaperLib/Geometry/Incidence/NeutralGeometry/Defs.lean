module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Positivity

/-!
# Incidence and Metric Geometries with the Ruler Postulate

This module formalizes axiomatic incidence and metric plane geometries in the sense of Birkhoff and
Millman–Parker: incidence geometries, collinearity, canonical joining lines, disjoint parallelism,
distance functions, coordinate rulers satisfying the Ruler Postulate, ruler rigidity up to sign and
shift, metric betweenness, segments, convexity, rays, bijective pullbacks, and the Euclidean plane
model on $\mathbb{R} \times \mathbb{R}$ with separating witnesses.

## Main declarations

- `BirkhoffGeometry.IsIncidenceGeometry`, `BirkhoffGeometry.AreCollinear`,
  `BirkhoffGeometry.lineThrough`, `BirkhoffGeometry.AreDisjointParallel`: incidence geometry axioms,
  collinearity, canonical joining subset through two points, and disjoint parallel lines.
- `BirkhoffGeometry.IsDistanceFunction`, `BirkhoffGeometry.IsRulerFor`,
  `BirkhoffGeometry.IsAmbientRulerFor`, `BirkhoffGeometry.HasRulerPostulate`,
  `BirkhoffGeometry.IsMetricGeometry`, `BirkhoffGeometry.IsRulerFor.eq_add_const_or_neg_add_const`:
  distance axioms, coordinate rulers, metric geometry axioms, and ruler rigidity.
- `BirkhoffGeometry.MetricBetween`, `BirkhoffGeometry.metricSegment`,
  `BirkhoffGeometry.openMetricSegment`, `BirkhoffGeometry.IsMetricConvex`,
  `BirkhoffGeometry.metricRay`: metric betweenness, segments, convexity, and rays.
- `BirkhoffGeometry.comapLines`, `BirkhoffGeometry.comapDist`: bijective pullback invariance.
- `BirkhoffGeometry.euclideanPlaneLines`, `BirkhoffGeometry.euclideanPlaneDist`,
  `BirkhoffGeometry.boundedEuclideanPlaneDist`: Euclidean plane model and separating witnesses.
-/

@[expose] public section

namespace BirkhoffGeometry

section CoreTheory

variable {P : Type*}

/-- Three points $p, q, r \in P$ are *collinear* with respect to $L$ if some $l \in L$ contains all
three points. -/
def AreCollinear (L : Set (Set P)) (p q r : P) : Prop := ∃ l ∈ L, p ∈ l ∧ q ∈ l ∧ r ∈ l

lemma areCollinear_def (L : Set (Set P)) (p q r : P) :
    AreCollinear L p q r = (∃ l ∈ L, p ∈ l ∧ q ∈ l ∧ r ∈ l) := rfl

/-- Characterization of `BirkhoffGeometry.AreCollinear` as existence of a common line. -/
@[grind =] lemma areCollinear_iff {L : Set (Set P)} {p q r : P} :
    AreCollinear L p q r ↔ ∃ l ∈ L, p ∈ l ∧ q ∈ l ∧ r ∈ l := Iff.rfl

/-- Collinearity is invariant under swapping the first two points. -/
lemma AreCollinear.perm₁₂ {L : Set (Set P)} {p q r : P} :
    AreCollinear L p q r → AreCollinear L q p r := fun ⟨l, hl, hp, hq, hr⟩ ↦ ⟨l, hl, hq, hp, hr⟩

/-- Collinearity is invariant under swapping the last two points. -/
lemma AreCollinear.perm₂₃ {L : Set (Set P)} {p q r : P} :
    AreCollinear L p q r → AreCollinear L p r q := fun ⟨l, hl, hp, hq, hr⟩ ↦ ⟨l, hl, hp, hr, hq⟩

/-- Collinearity is invariant under swapping the first and third points. -/
lemma AreCollinear.perm₁₃ {L : Set (Set P)} {p q r : P} :
    AreCollinear L p q r → AreCollinear L r q p := fun ⟨l, hl, hp, hq, hr⟩ ↦ ⟨l, hl, hr, hq, hp⟩

/-- Collinearity is invariant under cyclic rotation of the three points. -/
lemma AreCollinear.rot {L : Set (Set P)} {p q r : P} :
    AreCollinear L p q r → AreCollinear L q r p := fun ⟨l, hl, hp, hq, hr⟩ ↦ ⟨l, hl, hq, hr, hp⟩

/-- A family $L$ of subsets of $P$ forms an *incidence geometry* if every line in $L$ contains at
least two distinct points (`Set.Nontrivial`), every pair of distinct points lies on a unique line
in $L$, and there exist three pairwise distinct points in $P$ that are not collinear with respect
to $L$. -/
def IsIncidenceGeometry (L : Set (Set P)) : Prop :=
  (∀ l ∈ L, l.Nontrivial) ∧ (∀ p q : P, p ≠ q → ∃! l, l ∈ L ∧ p ∈ l ∧ q ∈ l) ∧
    ∃ p q r : P, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ ¬ AreCollinear L p q r

lemma isIncidenceGeometry_def (L : Set (Set P)) :
    IsIncidenceGeometry L = ((∀ l ∈ L, l.Nontrivial) ∧
      (∀ p q : P, p ≠ q → ∃! l, l ∈ L ∧ p ∈ l ∧ q ∈ l) ∧
      ∃ p q r : P, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ ¬ AreCollinear L p q r) := rfl

/-- Characterization of `BirkhoffGeometry.IsIncidenceGeometry` by its three axioms. -/
@[grind =] lemma isIncidenceGeometry_iff {L : Set (Set P)} :
    IsIncidenceGeometry L ↔ (∀ l ∈ L, l.Nontrivial) ∧
      (∀ p q : P, p ≠ q → ∃! l, l ∈ L ∧ p ∈ l ∧ q ∈ l) ∧
      ∃ p q r : P, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ ¬ AreCollinear L p q r := Iff.rfl

/-- Every line in an incidence geometry contains at least two distinct points. -/
lemma IsIncidenceGeometry.nontrivial_of_mem {L : Set (Set P)} (hL : IsIncidenceGeometry L)
    {l : Set P} (hl : l ∈ L) : l.Nontrivial := hL.1 l hl

/-- Every line in an incidence geometry is nonempty. -/
lemma IsIncidenceGeometry.nonempty_of_mem {L : Set (Set P)} (hL : IsIncidenceGeometry L)
    {l : Set P} (hl : l ∈ L) : l.Nonempty := (hL.nontrivial_of_mem hl).nonempty

/-- Any two distinct points in an incidence geometry determine a unique line. -/
lemma IsIncidenceGeometry.existsUnique_line {L : Set (Set P)} (hL : IsIncidenceGeometry L)
    {p q : P} (hpq : p ≠ q) : ∃! l, l ∈ L ∧ p ∈ l ∧ q ∈ l := hL.2.1 p q hpq

/-- Every incidence geometry contains three pairwise distinct non-collinear points. -/
lemma IsIncidenceGeometry.exists_noncollinear {L : Set (Set P)} (hL : IsIncidenceGeometry L) :
    ∃ p q r : P, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ ¬ AreCollinear L p q r := hL.2.2

/-- Every incidence geometry on $P$ forces the point carrier $P$ to be nontrivial. -/
theorem IsIncidenceGeometry.nontrivial {L : Set (Set P)} (hL : IsIncidenceGeometry L) :
    Nontrivial P := by obtain ⟨p, q, _, hpq, _, _, _⟩ := hL.exists_noncollinear; exact ⟨⟨p, q, hpq⟩⟩

/-- For every line in an incidence geometry, there exists a point outside it. -/
lemma IsIncidenceGeometry.exists_notMem_of_mem {L : Set (Set P)} (hL : IsIncidenceGeometry L)
    {l : Set P} (hl : l ∈ L) : ∃ p : P, p ∉ l := by
  obtain ⟨p, q, r, _, _, _, hnc⟩ := hL.exists_noncollinear
  by_contra! hall; exact hnc ⟨l, hl, hall p, hall q, hall r⟩

/-- In an incidence geometry, any triple of the form $(p, p, q)$ is collinear. -/
lemma IsIncidenceGeometry.areCollinear_left_left {L : Set (Set P)} (hL : IsIncidenceGeometry L)
    (p q : P) : AreCollinear L p p q := by
  have : Nontrivial P := hL.nontrivial
  obtain rfl | hpq := eq_or_ne p q
  · obtain ⟨r, hr⟩ := exists_ne p
    obtain ⟨l, ⟨hl, _, hp⟩, _⟩ := hL.existsUnique_line hr; exact ⟨l, hl, hp, hp, hp⟩
  · obtain ⟨l, ⟨hl, hp, hq⟩, _⟩ := hL.existsUnique_line hpq; exact ⟨l, hl, hp, hp, hq⟩

/-- In an incidence geometry, any triple of the form $(p, q, p)$ is collinear. -/
lemma IsIncidenceGeometry.areCollinear_left_right {L : Set (Set P)} (hL : IsIncidenceGeometry L)
    (p q : P) : AreCollinear L p q p := (hL.areCollinear_left_left p q).perm₂₃

/-- In an incidence geometry, any triple of the form $(p, q, q)$ is collinear. -/
lemma IsIncidenceGeometry.areCollinear_right_right {L : Set (Set P)} (hL : IsIncidenceGeometry L)
    (p q : P) : AreCollinear L p q q := (hL.areCollinear_left_left q p).perm₁₃

/-- Non-collinear points in an incidence geometry have distinct first and second entries. -/
lemma ne₁₂_of_not_areCollinear {L : Set (Set P)} (hL : IsIncidenceGeometry L) {a b c : P}
    (h : ¬ AreCollinear L a b c) : a ≠ b := fun hab ↦ h (hab ▸ hL.areCollinear_left_left a c)

/-- Non-collinear points in an incidence geometry have distinct second and third entries. -/
lemma ne₂₃_of_not_areCollinear {L : Set (Set P)} (hL : IsIncidenceGeometry L) {a b c : P}
    (h : ¬ AreCollinear L a b c) : b ≠ c := fun hbc ↦ h (hbc ▸ hL.areCollinear_right_right a b)

/-- Non-collinear points in an incidence geometry have distinct first and third entries. -/
lemma ne₁₃_of_not_areCollinear {L : Set (Set P)} (hL : IsIncidenceGeometry L) {a b c : P}
    (h : ¬ AreCollinear L a b c) : a ≠ c := fun hac ↦ h (hac ▸ hL.areCollinear_left_right a b)

/-- The canonical joining subset $\overleftrightarrow{pq}$, defined as the intersection of all
lines in $L$ containing $p$ and $q$. -/
def lineThrough (L : Set (Set P)) (p q : P) : Set P := ⋂₀ {l : Set P | l ∈ L ∧ p ∈ l ∧ q ∈ l}

lemma lineThrough_def (L : Set (Set P)) (p q : P) :
    lineThrough L p q = ⋂₀ {l : Set P | l ∈ L ∧ p ∈ l ∧ q ∈ l} := rfl

/-- Membership in `BirkhoffGeometry.lineThrough` $L$ $p$ $q$ means containment in every line
through $p$ and $q$. -/
@[grind =] lemma mem_lineThrough_iff {L : Set (Set P)} {p q r : P} :
    r ∈ lineThrough L p q ↔ ∀ l ∈ L, p ∈ l → q ∈ l → r ∈ l := by
  simp only [lineThrough, Set.mem_sInter, Set.mem_ofPred_eq, and_imp]

/-- In an incidence geometry, any line $l \in L$ containing $p \neq q$ equals
`BirkhoffGeometry.lineThrough` $L$ $p$ $q$. -/
theorem eq_lineThrough_of_mem {L : Set (Set P)} (hL : IsIncidenceGeometry L) {p q : P}
    (hpq : p ≠ q) {l : Set P} (hl : l ∈ L) (hp : p ∈ l) (hq : q ∈ l) : l = lineThrough L p q := by
  obtain ⟨l₀, hl₀, huniq⟩ := hL.existsUnique_line hpq
  have hset : {m : Set P | m ∈ L ∧ p ∈ m ∧ q ∈ m} = {l₀} :=
    Set.ext fun m ↦ ⟨fun hm ↦ huniq m hm, fun hm ↦ hm ▸ hl₀⟩
  rw [lineThrough, hset, Set.sInter_singleton]; exact huniq l ⟨hl, hp, hq⟩

/-- For $p \neq q$ in an incidence geometry $L$, `BirkhoffGeometry.lineThrough` belongs to $L$. -/
theorem lineThrough_mem {L : Set (Set P)} (hL : IsIncidenceGeometry L) {p q : P} (hpq : p ≠ q) :
    lineThrough L p q ∈ L := by
  obtain ⟨l, ⟨hl, hp, hq⟩, _⟩ := hL.existsUnique_line hpq
  exact eq_lineThrough_of_mem hL hpq hl hp hq ▸ hl

/-- The first point $p$ always belongs to `BirkhoffGeometry.lineThrough` $L$ $p$ $q$. -/
theorem mem_lineThrough_left (L : Set (Set P)) (p q : P) : p ∈ lineThrough L p q :=
  mem_lineThrough_iff.mpr fun _ _ hp _ ↦ hp

/-- The second point $q$ always belongs to `BirkhoffGeometry.lineThrough` $L$ $p$ $q$. -/
theorem mem_lineThrough_right (L : Set (Set P)) (p q : P) : q ∈ lineThrough L p q :=
  mem_lineThrough_iff.mpr fun _ _ _ hq ↦ hq

/-- The joining subset `BirkhoffGeometry.lineThrough` $L$ $p$ $q$ is symmetric in $p$ and $q$. -/
theorem lineThrough_comm (L : Set (Set P)) (p q : P) : lineThrough L p q = lineThrough L q p := by
  ext r; simp only [mem_lineThrough_iff]
  exact ⟨fun h l hl hq hp ↦ h l hl hp hq, fun h l hl hp hq ↦ h l hl hq hp⟩

/-- For distinct $p, q$ in an incidence geometry, $r$ is collinear with $p$ and $q$ iff it lies on
`BirkhoffGeometry.lineThrough` $L$ $p$ $q$. -/
lemma areCollinear_iff_mem_lineThrough {L : Set (Set P)} (hL : IsIncidenceGeometry L) {p q : P}
    (hpq : p ≠ q) (r : P) : AreCollinear L p q r ↔ r ∈ lineThrough L p q :=
  ⟨fun ⟨_, hl, hp, hq, hr⟩ ↦ eq_lineThrough_of_mem hL hpq hl hp hq ▸ hr,
   fun hr ↦ ⟨lineThrough L p q, lineThrough_mem hL hpq, mem_lineThrough_left L p q,
     mem_lineThrough_right L p q, hr⟩⟩

/-- In an incidence geometry, any two distinct lines in $L$ intersect in at most one point. -/
theorem subsingleton_inter_of_mem_ne {L : Set (Set P)} (hL : IsIncidenceGeometry L)
    {l₁ l₂ : Set P} (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) (hne : l₁ ≠ l₂) :
    (l₁ ∩ l₂).Subsingleton := fun _ hp _ hq ↦ by
  by_contra hpq
  exact hne ((eq_lineThrough_of_mem hL hpq hl₁ hp.1 hq.1).trans
    (eq_lineThrough_of_mem hL hpq hl₂ hp.2 hq.2).symm)

/-- Two lines $l_1, l_2$ are *disjointly parallel* in $L$ if $l_1, l_2 \in L$, $l_1 \neq l_2$, and
$l_1 \cap l_2 = \emptyset$. -/
def AreDisjointParallel (L : Set (Set P)) (l₁ l₂ : Set P) : Prop :=
  l₁ ∈ L ∧ l₂ ∈ L ∧ l₁ ≠ l₂ ∧ Disjoint l₁ l₂

lemma areDisjointParallel_def (L : Set (Set P)) (l₁ l₂ : Set P) :
    AreDisjointParallel L l₁ l₂ = (l₁ ∈ L ∧ l₂ ∈ L ∧ l₁ ≠ l₂ ∧ Disjoint l₁ l₂) := rfl

/-- Characterization of `BirkhoffGeometry.AreDisjointParallel`. -/
@[grind =] lemma areDisjointParallel_iff {L : Set (Set P)} {l₁ l₂ : Set P} :
    AreDisjointParallel L l₁ l₂ ↔ l₁ ∈ L ∧ l₂ ∈ L ∧ l₁ ≠ l₂ ∧ Disjoint l₁ l₂ := Iff.rfl

/-- A function $d : P \to P \to \mathbb{R}$ is a *distance function* if $d(p, q) \ge 0$,
$d(p, q) = 0 \iff p = q$, and $d(p, q) = d(q, p)$ for all $p, q \in P$. -/
def IsDistanceFunction (d : P → P → ℝ) : Prop :=
  (∀ p q, 0 ≤ d p q) ∧ (∀ p q, d p q = 0 ↔ p = q) ∧ ∀ p q, d p q = d q p

lemma isDistanceFunction_def (d : P → P → ℝ) : IsDistanceFunction d =
    ((∀ p q, 0 ≤ d p q) ∧ (∀ p q, d p q = 0 ↔ p = q) ∧ ∀ p q, d p q = d q p) := rfl

/-- Characterization of `BirkhoffGeometry.IsDistanceFunction` by nonnegativity, separation, and
symmetry. -/
@[grind =] lemma isDistanceFunction_iff {d : P → P → ℝ} : IsDistanceFunction d ↔
    (∀ p q, 0 ≤ d p q) ∧ (∀ p q, d p q = 0 ↔ p = q) ∧ ∀ p q, d p q = d q p := Iff.rfl

/-- A distance function is nonnegative. -/
lemma IsDistanceFunction.nonneg {d : P → P → ℝ} (hd : IsDistanceFunction d) (p q : P) :
    0 ≤ d p q := hd.1 p q

/-- A distance function vanishes if and only if its arguments coincide. -/
lemma IsDistanceFunction.eq_zero_iff {d : P → P → ℝ} (hd : IsDistanceFunction d) {p q : P} :
    d p q = 0 ↔ p = q := hd.2.1 p q

/-- The distance from any point to itself is zero. -/
lemma IsDistanceFunction.self {d : P → P → ℝ} (hd : IsDistanceFunction d) (p : P) : d p p = 0 :=
  hd.eq_zero_iff.mpr rfl

/-- A distance function is symmetric. -/
lemma IsDistanceFunction.comm {d : P → P → ℝ} (hd : IsDistanceFunction d) (p q : P) :
    d p q = d q p := hd.2.2 p q

/-- Distinct points have strictly positive distance under a distance function. -/
lemma IsDistanceFunction.pos_of_ne {d : P → P → ℝ} (hd : IsDistanceFunction d) {p q : P}
    (hpq : p ≠ q) : 0 < d p q :=
  lt_of_le_of_ne (hd.nonneg p q) fun h ↦ hpq (hd.eq_zero_iff.mp h.symm)

/-- A bijection $f : l \to \mathbb{R}$ is a *coordinate ruler* on $l \subseteq P$ for $d$ if
$|f(p) - f(q)| = d(p, q)$ for all $p, q \in l$. -/
def IsRulerFor (d : P → P → ℝ) (l : Set P) (f : l → ℝ) : Prop :=
  Function.Bijective f ∧ ∀ p q : l, |f p - f q| = d p.1 q.1

lemma isRulerFor_def (d : P → P → ℝ) (l : Set P) (f : l → ℝ) :
    IsRulerFor d l f = (Function.Bijective f ∧ ∀ p q : l, |f p - f q| = d p.1 q.1) := rfl

/-- Characterization of `BirkhoffGeometry.IsRulerFor`. -/
@[grind =] lemma isRulerFor_iff {d : P → P → ℝ} {l : Set P} {f : l → ℝ} :
    IsRulerFor d l f ↔ Function.Bijective f ∧ ∀ p q : l, |f p - f q| = d p.1 q.1 := Iff.rfl

/-- A coordinate ruler is bijective. -/
lemma IsRulerFor.bijective {d : P → P → ℝ} {l : Set P} {f : l → ℝ} (hf : IsRulerFor d l f) :
    Function.Bijective f := hf.1

/-- A coordinate ruler is injective. -/
lemma IsRulerFor.injective {d : P → P → ℝ} {l : Set P} {f : l → ℝ} (hf : IsRulerFor d l f) :
    Function.Injective f := hf.1.1

/-- A coordinate ruler is surjective. -/
lemma IsRulerFor.surjective {d : P → P → ℝ} {l : Set P} {f : l → ℝ} (hf : IsRulerFor d l f) :
    Function.Surjective f := hf.1.2

/-- A coordinate ruler preserves distances via absolute difference. -/
lemma IsRulerFor.abs_sub_eq {d : P → P → ℝ} {l : Set P} {f : l → ℝ} (hf : IsRulerFor d l f)
    (p q : l) : |f p - f q| = d p.1 q.1 := hf.2 p q

/-- For a distance function $d$, any surjective distance-preserving map $l \to \mathbb{R}$ is a
coordinate ruler. -/
lemma IsDistanceFunction.isRulerFor_of_surjective {d : P → P → ℝ} (hd : IsDistanceFunction d)
    {l : Set P} {f : l → ℝ} (hsurj : Function.Surjective f)
    (hdist : ∀ p q : l, |f p - f q| = d p.1 q.1) : IsRulerFor d l f :=
  ⟨⟨fun p q hpq ↦ Subtype.ext (hd.eq_zero_iff.mp (by rw [← hdist p q, hpq, sub_self, abs_zero])),
    hsurj⟩, hdist⟩

/-- A map $f : P \to \mathbb{R}$ is an *ambient coordinate ruler* on $l \subseteq P$ for $d$ if $f$
restricts to a bijection $l \to \mathbb{R}$ with $|f(p) - f(q)| = d(p, q)$ on $l$. -/
def IsAmbientRulerFor (d : P → P → ℝ) (l : Set P) (f : P → ℝ) : Prop :=
  Set.BijOn f l Set.univ ∧ ∀ p ∈ l, ∀ q ∈ l, |f p - f q| = d p q

lemma isAmbientRulerFor_def (d : P → P → ℝ) (l : Set P) (f : P → ℝ) : IsAmbientRulerFor d l f =
    (Set.BijOn f l Set.univ ∧ ∀ p ∈ l, ∀ q ∈ l, |f p - f q| = d p q) := rfl

/-- Characterization of `BirkhoffGeometry.IsAmbientRulerFor`. -/
@[grind =] lemma isAmbientRulerFor_iff {d : P → P → ℝ} {l : Set P} {f : P → ℝ} :
    IsAmbientRulerFor d l f ↔ Set.BijOn f l Set.univ ∧ ∀ p ∈ l, ∀ q ∈ l, |f p - f q| = d p q :=
  Iff.rfl

/-- Restricting an ambient coordinate ruler on $l$ to the subtype $l$ yields a coordinate ruler. -/
lemma IsAmbientRulerFor.isRulerFor_domRestrict {d : P → P → ℝ} {l : Set P} {f : P → ℝ}
    (hf : IsAmbientRulerFor d l f) : IsRulerFor d l (l.domRestrict f) := by
  refine ⟨⟨fun x y hxy ↦ Subtype.ext (hf.1.injOn x.2 y.2 hxy), fun r ↦ ?_⟩,
    fun p q ↦ hf.2 p.1 p.2 q.1 q.2⟩
  obtain ⟨p, hp, hpr⟩ := hf.1.surjOn trivial; exact ⟨⟨p, hp⟩, hpr⟩

/-- A subset $l \subseteq P$ admits a subtype ruler $f : l \to \mathbb{R}$ for $d$ if and only if
it admits an ambient ruler $f : P \to \mathbb{R}$. -/
theorem exists_isRulerFor_iff_exists_isAmbientRulerFor {d : P → P → ℝ} {l : Set P} :
    (∃ f : l → ℝ, IsRulerFor d l f) ↔ ∃ f : P → ℝ, IsAmbientRulerFor d l f := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ⟨l.domRestrict f, hf.isRulerFor_domRestrict⟩⟩
  classical
  refine ⟨fun p ↦ if hp : p ∈ l then f ⟨p, hp⟩ else 0,
    ⟨fun _ _ ↦ trivial, fun p hp q hq h ↦ ?_, fun r _ ↦ ?_⟩, fun p hp q hq ↦ ?_⟩
  · simp only [hp, dite_true, hq] at h; exact congrArg Subtype.val (hf.injective h)
  · obtain ⟨⟨p, hp⟩, hpr⟩ := hf.surjective r; exact ⟨p, hp, by simp [hp, hpr]⟩
  · simp only [hp, dite_true, hq]; exact hf.abs_sub_eq ⟨p, hp⟩ ⟨q, hq⟩

/-- A pair $(L, d)$ satisfies the *Ruler Postulate* if every $l \in L$ admits a ruler for $d$. -/
def HasRulerPostulate (L : Set (Set P)) (d : P → P → ℝ) : Prop :=
  ∀ l ∈ L, ∃ f : l → ℝ, IsRulerFor d l f

lemma hasRulerPostulate_def (L : Set (Set P)) (d : P → P → ℝ) :
    HasRulerPostulate L d = ∀ l ∈ L, ∃ f : l → ℝ, IsRulerFor d l f := rfl

/-- Characterization of `BirkhoffGeometry.HasRulerPostulate`. -/
@[grind =] lemma hasRulerPostulate_iff {L : Set (Set P)} {d : P → P → ℝ} :
    HasRulerPostulate L d ↔ ∀ l ∈ L, ∃ f : l → ℝ, IsRulerFor d l f := Iff.rfl

/-- A pair $(L, d)$ on $P$ is a *metric geometry* if $L$ is an incidence geometry, $d$ is a
distance function, and $(L, d)$ satisfies the Ruler Postulate. -/
def IsMetricGeometry (L : Set (Set P)) (d : P → P → ℝ) : Prop :=
  IsIncidenceGeometry L ∧ IsDistanceFunction d ∧ HasRulerPostulate L d

lemma isMetricGeometry_def (L : Set (Set P)) (d : P → P → ℝ) : IsMetricGeometry L d =
    (IsIncidenceGeometry L ∧ IsDistanceFunction d ∧ HasRulerPostulate L d) := rfl

/-- Characterization of `BirkhoffGeometry.IsMetricGeometry`. -/
@[grind =] lemma isMetricGeometry_iff {L : Set (Set P)} {d : P → P → ℝ} :
    IsMetricGeometry L d ↔ IsIncidenceGeometry L ∧ IsDistanceFunction d ∧ HasRulerPostulate L d :=
  Iff.rfl

/-- A metric geometry has an underlying incidence geometry. -/
lemma IsMetricGeometry.isIncidenceGeometry {L : Set (Set P)} {d : P → P → ℝ}
    (hM : IsMetricGeometry L d) : IsIncidenceGeometry L := hM.1

/-- A metric geometry has an underlying distance function. -/
lemma IsMetricGeometry.isDistanceFunction {L : Set (Set P)} {d : P → P → ℝ}
    (hM : IsMetricGeometry L d) : IsDistanceFunction d := hM.2.1

/-- A metric geometry satisfies the Ruler Postulate. -/
lemma IsMetricGeometry.hasRulerPostulate {L : Set (Set P)} {d : P → P → ℝ}
    (hM : IsMetricGeometry L d) : HasRulerPostulate L d := hM.2.2

/-- **Ruler Rigidity**: any two coordinate rulers $f, g : l \to \mathbb{R}$ for $(l, d)$ satisfy
either $g(x) = f(x) + c$ for all $x \in l$ or $g(x) = -f(x) + c$ for all $x \in l$. -/
theorem IsRulerFor.eq_add_const_or_neg_add_const {d : P → P → ℝ} {l : Set P} {f g : l → ℝ}
    (hf : IsRulerFor d l f) (hg : IsRulerFor d l g) :
    (∃ c : ℝ, ∀ x : l, g x = f x + c) ∨ ∃ c : ℝ, ∀ x : l, g x = -f x + c := by
  obtain ⟨x₀, hx₀⟩ := hf.surjective 0; obtain ⟨x₁, hx₁⟩ := hf.surjective 1
  have hsq (x y : l) : (g x - g y) ^ 2 = (f x - f y) ^ 2 := by
    rw [← sq_abs (g x - g y), ← sq_abs (f x - f y), hg.abs_sub_eq, hf.abs_sub_eq]
  have h01 : (g x₁ - g x₀) ^ 2 = 1 := by have h := hsq x₁ x₀; rw [hx₁, hx₀] at h; linarith
  rcases sq_eq_one_iff.mp h01 with hpos | hneg
  · refine Or.inl ⟨g x₀, fun x ↦ ?_⟩
    have ha := hsq x x₀; have hb := hsq x x₁
    rw [hx₀] at ha; rw [hx₁, show g x₁ = g x₀ + 1 by linarith] at hb; linarith
  · refine Or.inr ⟨g x₀, fun x ↦ ?_⟩
    have ha := hsq x x₀; have hb := hsq x x₁
    rw [hx₀] at ha; rw [hx₁, show g x₁ = g x₀ - 1 by linarith] at hb; linarith

/-- Point $b$ lies *metrically between* $a$ and $c$ if $a, b, c$ are pairwise distinct, collinear
with respect to $L$, and satisfy $d(a, b) + d(b, c) = d(a, c)$. -/
def MetricBetween (L : Set (Set P)) (d : P → P → ℝ) (a b c : P) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ AreCollinear L a b c ∧ d a b + d b c = d a c

lemma metricBetween_def (L : Set (Set P)) (d : P → P → ℝ) (a b c : P) : MetricBetween L d a b c =
    (a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ AreCollinear L a b c ∧ d a b + d b c = d a c) := rfl

/-- Characterization of `BirkhoffGeometry.MetricBetween`. -/
@[grind =] lemma metricBetween_iff {L : Set (Set P)} {d : P → P → ℝ} {a b c : P} :
    MetricBetween L d a b c ↔
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ AreCollinear L a b c ∧ d a b + d b c = d a c := Iff.rfl

/-- Metric betweenness is symmetric in its outer endpoints when $d$ is symmetric. -/
theorem MetricBetween.symm_of_symm {L : Set (Set P)} {d : P → P → ℝ}
    (hsym : ∀ p q, d p q = d q p) {a b c : P} (h : MetricBetween L d a b c) :
    MetricBetween L d c b a := by
  rcases h with ⟨hab, hbc, hac, hcol, hsum⟩
  exact ⟨hbc.symm, hab.symm, hac.symm, hcol.perm₁₃, by rw [hsym c b, hsym b a, hsym c a]; linarith⟩

/-- When $d$ is symmetric, metric betweenness is invariant under reversing the outer endpoints. -/
lemma metricBetween_comm_of_symm {L : Set (Set P)} {d : P → P → ℝ} (hsym : ∀ p q, d p q = d q p)
    {a b c : P} : MetricBetween L d a b c ↔ MetricBetween L d c b a :=
  ⟨MetricBetween.symm_of_symm hsym, MetricBetween.symm_of_symm hsym⟩

/-- Metric betweenness is symmetric in its outer endpoints whenever $d$ is a distance function. -/
theorem MetricBetween.symm {L : Set (Set P)} {d : P → P → ℝ} (hd : IsDistanceFunction d)
    {a b c : P} (h : MetricBetween L d a b c) : MetricBetween L d c b a := h.symm_of_symm hd.comm

/-- For a distance function, metric betweenness is invariant under swapping the outer endpoints. -/
lemma metricBetween_comm {L : Set (Set P)} {d : P → P → ℝ} (hd : IsDistanceFunction d)
    {a b c : P} : MetricBetween L d a b c ↔ MetricBetween L d c b a :=
  metricBetween_comm_of_symm hd.comm

/-- If $b$ lies metrically between $a$ and $c$, then $a$ does not lie between $b$ and $c$. -/
lemma MetricBetween.not_left {L : Set (Set P)} {d : P → P → ℝ} (hd : IsDistanceFunction d)
    {a b c : P} (h : MetricBetween L d a b c) : ¬ MetricBetween L d b a c := fun h' ↦ by
  have hpos := hd.pos_of_ne h.1
  have hs₁ := h.2.2.2.2; have hs₂ := h'.2.2.2.2; rw [hd.comm b a] at hs₂; linarith

/-- If $b$ lies metrically between $a$ and $c$, then $c$ does not lie between $a$ and $b$. -/
lemma MetricBetween.not_right {L : Set (Set P)} {d : P → P → ℝ} (hd : IsDistanceFunction d)
    {a b c : P} (h : MetricBetween L d a b c) : ¬ MetricBetween L d a c b :=
  fun h' ↦ (h.symm hd).not_left hd (h'.symm hd)

private lemma real_abs_add_abs_iff {x y z : ℝ} :
    (x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ |x - y| + |y - z| = |x - z|) ↔
      (x < y ∧ y < z) ∨ (z < y ∧ y < x) := by
  refine ⟨fun ⟨h1, h2, h3, hsum⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_or_gt_of_ne h1 with hlt1 | hgt1 <;> rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
    · exact Or.inl ⟨hlt1, hlt2⟩
    · exfalso; rcases lt_or_gt_of_ne h3 with _ | _ <;>
        [rw [abs_of_neg (by linarith), abs_of_pos (by linarith), abs_of_neg (by linarith)] at hsum;
         rw [abs_of_neg (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)] at hsum]
        <;> linarith
    · exfalso; rcases lt_or_gt_of_ne h3 with _ | _ <;>
        [rw [abs_of_pos (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith)] at hsum;
         rw [abs_of_pos (by linarith), abs_of_neg (by linarith), abs_of_pos (by linarith)] at hsum]
        <;> linarith
    · exact Or.inr ⟨hgt2, hgt1⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · refine ⟨ne_of_lt h1, ne_of_lt h2, ne_of_lt (h1.trans h2), ?_⟩
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith)]; ring
    · refine ⟨ne_of_gt h1, ne_of_gt h2, ne_of_gt (h2.trans h1), ?_⟩
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]; ring

/-- Under a ruler $f : l \to \mathbb{R}$ on $l \in L$, metric betweenness of $a, b, c \in l$ is
equivalent to strict order betweenness of $f(a), f(b), f(c)$. -/
theorem metricBetween_iff_ruler {L : Set (Set P)} {d : P → P → ℝ} {l : Set P} (hl : l ∈ L)
    {a b c : P} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) {f : l → ℝ} (hf : IsRulerFor d l f) :
    MetricBetween L d a b c ↔
      (f ⟨a, ha⟩ < f ⟨b, hb⟩ ∧ f ⟨b, hb⟩ < f ⟨c, hc⟩) ∨
        (f ⟨c, hc⟩ < f ⟨b, hb⟩ ∧ f ⟨b, hb⟩ < f ⟨a, ha⟩) := by
  have hinj {p q : P} (hp : p ∈ l) (hq : q ∈ l) : p ≠ q ↔ f ⟨p, hp⟩ ≠ f ⟨q, hq⟩ :=
    ⟨fun h heq ↦ h (congrArg Subtype.val (hf.injective heq)), fun h heq ↦ h (by subst heq; rfl)⟩
  have hcol : AreCollinear L a b c := ⟨l, hl, ha, hb, hc⟩
  rw [metricBetween_iff, hinj ha hb, hinj hb hc, hinj ha hc,
    ← hf.abs_sub_eq ⟨a, ha⟩ ⟨b, hb⟩, ← hf.abs_sub_eq ⟨b, hb⟩ ⟨c, hc⟩,
    ← hf.abs_sub_eq ⟨a, ha⟩ ⟨c, hc⟩, and_iff_right_of_imp (fun _ ↦ hcol), ← real_abs_add_abs_iff]

/-- In a metric geometry, of any three pairwise distinct collinear points, *exactly one* lies
metrically between the other two. -/
theorem IsMetricGeometry.metricBetween_trichotomy {L : Set (Set P)} {d : P → P → ℝ}
    (hM : IsMetricGeometry L d) {a b c : P} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hcol : AreCollinear L a b c) :
    (MetricBetween L d a b c ∧ ¬ MetricBetween L d b a c ∧ ¬ MetricBetween L d a c b) ∨
      (MetricBetween L d b a c ∧ ¬ MetricBetween L d a b c ∧ ¬ MetricBetween L d a c b) ∨
      (MetricBetween L d a c b ∧ ¬ MetricBetween L d a b c ∧ ¬ MetricBetween L d b a c) := by
  rcases hcol with ⟨l, hl, ha, hb, hc⟩; obtain ⟨f, hf⟩ := hM.hasRulerPostulate l hl
  have hxy : f ⟨a, ha⟩ ≠ f ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val (hf.injective h))
  have hyz : f ⟨b, hb⟩ ≠ f ⟨c, hc⟩ := fun h ↦ hbc (congrArg Subtype.val (hf.injective h))
  have hxz : f ⟨a, ha⟩ ≠ f ⟨c, hc⟩ := fun h ↦ hac (congrArg Subtype.val (hf.injective h))
  have hd := hM.isDistanceFunction
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
      rcases lt_or_gt_of_ne hxz with h3 | h3
  · have hm := (metricBetween_iff_ruler hl ha hb hc hf).mpr (Or.inl ⟨h1, h2⟩)
    exact Or.inl ⟨hm, hm.not_left hd, hm.not_right hd⟩
  · linarith
  · have hm := (metricBetween_iff_ruler hl ha hc hb hf).mpr (Or.inl ⟨h3, h2⟩)
    exact Or.inr (Or.inr ⟨hm, hm.not_right hd, fun h ↦ hm.not_left hd (h.symm hd)⟩)
  · have hm := (metricBetween_iff_ruler hl hb ha hc hf).mpr (Or.inr ⟨h3, h1⟩)
    exact Or.inr (Or.inl ⟨hm, hm.not_left hd, fun h ↦ hm.not_right hd (h.symm hd)⟩)
  · have hm := (metricBetween_iff_ruler hl hb ha hc hf).mpr (Or.inl ⟨h1, h3⟩)
    exact Or.inr (Or.inl ⟨hm, hm.not_left hd, fun h ↦ hm.not_right hd (h.symm hd)⟩)
  · have hm := (metricBetween_iff_ruler hl ha hc hb hf).mpr (Or.inr ⟨h2, h3⟩)
    exact Or.inr (Or.inr ⟨hm, hm.not_right hd, fun h ↦ hm.not_left hd (h.symm hd)⟩)
  · linarith
  · have hm := (metricBetween_iff_ruler hl ha hb hc hf).mpr (Or.inr ⟨h2, h1⟩)
    exact Or.inl ⟨hm, hm.not_left hd, hm.not_right hd⟩

/-- The *closed metric segment* $[a, b]$ consisting of $a$, $b$, and all $p$ with $a * p * b$. -/
def metricSegment (L : Set (Set P)) (d : P → P → ℝ) (a b : P) : Set P :=
  {p | p = a ∨ p = b ∨ MetricBetween L d a p b}

lemma metricSegment_def (L : Set (Set P)) (d : P → P → ℝ) (a b : P) :
    metricSegment L d a b = {p | p = a ∨ p = b ∨ MetricBetween L d a p b} := rfl

/-- Characterization of membership in `BirkhoffGeometry.metricSegment`. -/
@[grind =] lemma mem_metricSegment_iff {L : Set (Set P)} {d : P → P → ℝ} {a b p : P} :
    p ∈ metricSegment L d a b ↔ p = a ∨ p = b ∨ MetricBetween L d a p b := Iff.rfl

/-- The *open metric segment* $(a, b)$ consisting of all points strictly between $a$ and $b$. -/
def openMetricSegment (L : Set (Set P)) (d : P → P → ℝ) (a b : P) : Set P :=
  {p | MetricBetween L d a p b}

lemma openMetricSegment_def (L : Set (Set P)) (d : P → P → ℝ) (a b : P) :
    openMetricSegment L d a b = {p | MetricBetween L d a p b} := rfl

@[simp, grind =] lemma mem_openMetricSegment_iff {L : Set (Set P)} {d : P → P → ℝ} {a b p : P} :
    p ∈ openMetricSegment L d a b ↔ MetricBetween L d a p b := Iff.rfl

/-- The left endpoint belongs to the closed metric segment. -/
lemma left_mem_metricSegment {L : Set (Set P)} {d : P → P → ℝ} (a b : P) :
    a ∈ metricSegment L d a b := Or.inl rfl

/-- The right endpoint belongs to the closed metric segment. -/
lemma right_mem_metricSegment {L : Set (Set P)} {d : P → P → ℝ} (a b : P) :
    b ∈ metricSegment L d a b := Or.inr (Or.inl rfl)

/-- The open metric segment is contained in the closed metric segment. -/
lemma openMetricSegment_subset_metricSegment {L : Set (Set P)} {d : P → P → ℝ} (a b : P) :
    openMetricSegment L d a b ⊆ metricSegment L d a b := fun _ hp ↦ Or.inr (Or.inr hp)

@[simp] lemma openMetricSegment_self {L : Set (Set P)} {d : P → P → ℝ} (a : P) :
    openMetricSegment L d a a = ∅ := by ext p; simp [MetricBetween]

@[simp] lemma metricSegment_self {L : Set (Set P)} {d : P → P → ℝ} (a : P) :
    metricSegment L d a a = {a} := by
  ext p; rw [mem_metricSegment_iff, ← mem_openMetricSegment_iff, openMetricSegment_self]; simp

/-- The open metric segment is symmetric in its endpoints for a distance function. -/
lemma openMetricSegment_comm {L : Set (Set P)} {d : P → P → ℝ} (hd : IsDistanceFunction d)
    (a b : P) : openMetricSegment L d a b = openMetricSegment L d b a :=
  Set.ext fun _ ↦ metricBetween_comm hd

/-- The closed metric segment is symmetric in its endpoints for a distance function. -/
lemma metricSegment_comm {L : Set (Set P)} {d : P → P → ℝ} (hd : IsDistanceFunction d)
    (a b : P) : metricSegment L d a b = metricSegment L d b a := by
  ext p; simp only [mem_metricSegment_iff, metricBetween_comm hd]; tauto

/-- In an incidence geometry, a closed metric segment joining two points of a line lies inside that
line. -/
lemma metricSegment_subset_of_mem {L : Set (Set P)} {d : P → P → ℝ} (hL : IsIncidenceGeometry L)
    {l : Set P} (hl : l ∈ L) {a b : P} (ha : a ∈ l) (hb : b ∈ l) : metricSegment L d a b ⊆ l := by
  rintro p (rfl | rfl | ⟨_, _, hac, ⟨m, hm, ham, hpm, hbm⟩, _⟩)
  · exact ha
  · exact hb
  · exact ((eq_lineThrough_of_mem hL hac hm ham hbm).trans
      (eq_lineThrough_of_mem hL hac hl ha hb).symm) ▸ hpm

/-- A subset $s \subseteq P$ is *metrically convex* if $[a, b] \subseteq s$ for all $a \neq b$ in
$s$. -/
def IsMetricConvex (L : Set (Set P)) (d : P → P → ℝ) (s : Set P) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → metricSegment L d a b ⊆ s

lemma isMetricConvex_def (L : Set (Set P)) (d : P → P → ℝ) (s : Set P) :
    IsMetricConvex L d s = (∀ a ∈ s, ∀ b ∈ s, a ≠ b → metricSegment L d a b ⊆ s) := rfl

/-- Characterization of `BirkhoffGeometry.IsMetricConvex`. -/
@[grind =] lemma isMetricConvex_iff {L : Set (Set P)} {d : P → P → ℝ} {s : Set P} :
    IsMetricConvex L d s ↔ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → metricSegment L d a b ⊆ s := Iff.rfl

/-- The *metric ray* $\overrightarrow{ab}$ from vertex $a$ through $b$. -/
def metricRay (L : Set (Set P)) (d : P → P → ℝ) (a b : P) : Set P :=
  {p | p = a ∨ p = b ∨ MetricBetween L d a p b ∨ MetricBetween L d a b p}

lemma metricRay_def (L : Set (Set P)) (d : P → P → ℝ) (a b : P) : metricRay L d a b =
    {p | p = a ∨ p = b ∨ MetricBetween L d a p b ∨ MetricBetween L d a b p} := rfl

/-- Characterization of membership in `BirkhoffGeometry.metricRay`. -/
@[grind =] lemma mem_metricRay_iff {L : Set (Set P)} {d : P → P → ℝ} {a b p : P} :
    p ∈ metricRay L d a b ↔
      p = a ∨ p = b ∨ MetricBetween L d a p b ∨ MetricBetween L d a b p := Iff.rfl

/-- In an incidence geometry, the metric ray from $a$ through $b \neq a$ on a line $l$ lies inside
$l$. -/
lemma metricRay_subset_of_mem {L : Set (Set P)} {d : P → P → ℝ} (hL : IsIncidenceGeometry L)
    {l : Set P} (hl : l ∈ L) {a b : P} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    metricRay L d a b ⊆ l := by
  have huniq {m : Set P} (hm : m ∈ L) (ham : a ∈ m) (hbm : b ∈ m) : m = l :=
    (eq_lineThrough_of_mem hL hab hm ham hbm).trans (eq_lineThrough_of_mem hL hab hl ha hb).symm
  rintro p (rfl | rfl | ⟨_, _, _, ⟨m, hm, ham, hpm, hbm⟩, _⟩ | ⟨_, _, _, ⟨m, hm, ham, hbm, hpm⟩, _⟩)
  · exact ha
  · exact hb
  · exact huniq hm ham hbm ▸ hpm
  · exact huniq hm ham hbm ▸ hpm

/-- Under a ruler $f$ on $l \in L$, a point $p \in l$ lies in $(a, b)$ iff $f(p)$ lies in the open
unordered interval between $f(a)$ and $f(b)$. -/
lemma mem_openMetricSegment_subtype_iff_ruler {L : Set (Set P)} {d : P → P → ℝ} {l : Set P}
    (hl : l ∈ L) {a b : P} (ha : a ∈ l) (hb : b ∈ l) {f : l → ℝ} (hf : IsRulerFor d l f) (p : l) :
    (p : P) ∈ openMetricSegment L d a b ↔ f p ∈ Set.uIoo (f ⟨a, ha⟩) (f ⟨b, hb⟩) := by
  rw [mem_openMetricSegment_iff, metricBetween_iff_ruler hl ha p.2 hb hf, Set.uIoo_eq_union,
    Set.mem_union, Set.mem_Ioo, Set.mem_Ioo]

/-- Under a ruler $f$ on $l \in L$, a point $p \in l$ lies in $[a, b]$ iff $f(p)$ lies in the
closed unordered interval between $f(a)$ and $f(b)$. -/
lemma mem_metricSegment_subtype_iff_ruler {L : Set (Set P)} {d : P → P → ℝ} {l : Set P}
    (hl : l ∈ L) {a b : P} (ha : a ∈ l) (hb : b ∈ l) {f : l → ℝ} (hf : IsRulerFor d l f) (p : l) :
    (p : P) ∈ metricSegment L d a b ↔ f p ∈ Set.uIcc (f ⟨a, ha⟩) (f ⟨b, hb⟩) := by
  rw [mem_metricSegment_iff, metricBetween_iff_ruler hl ha p.2 hb hf, Set.mem_uIcc]
  have heq_iff (q : P) (hq : q ∈ l) : (p : P) = q ↔ f p = f ⟨q, hq⟩ :=
    ⟨fun h ↦ congrArg f (Subtype.ext h), fun h ↦ congrArg Subtype.val (hf.injective h)⟩
  rw [heq_iff a ha, heq_iff b hb]
  rcases le_total (f ⟨a, ha⟩) (f ⟨b, hb⟩) with hle | hle
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h | h | ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> [exact Or.inl ⟨h.ge, h.le.trans hle⟩;
        exact Or.inl ⟨hle.trans h.ge, h.le⟩; exact Or.inl ⟨h1.le, h2.le⟩; linarith]
    · exact h.elim (fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun h1' ↦ Or.inl h1'.symm) fun h1' ↦
        (eq_or_lt_of_le h2).elim (fun h2' ↦ Or.inr (Or.inl h2'))
          (fun h2' ↦ Or.inr (Or.inr (Or.inl ⟨h1', h2'⟩)))) fun ⟨_, _⟩ ↦ Or.inl (by linarith)
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h | h | ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> [exact Or.inr ⟨hle.trans h.ge, h.le⟩;
        exact Or.inr ⟨h.ge, h.le.trans hle⟩; linarith; exact Or.inr ⟨h2.le, h1.le⟩]
    · exact h.elim (fun ⟨_, _⟩ ↦ Or.inl (by linarith)) fun ⟨h1, h2⟩ ↦
        (eq_or_lt_of_le h2).elim Or.inl fun h2' ↦
          (eq_or_lt_of_le h1).elim (fun h1' ↦ Or.inr (Or.inl h1'.symm))
            (fun h1' ↦ Or.inr (Or.inr (Or.inr ⟨h1', h2'⟩)))

/-- Under a ruler $f$ on $l \in L$ containing $a \neq b$, a point $p \in l$ lies in
$\overrightarrow{ab}$ iff $f(p)$ lies on the half-line from $f(a)$ in the direction of $f(b)$. -/
lemma mem_metricRay_subtype_iff_ruler {L : Set (Set P)} {d : P → P → ℝ} {l : Set P} (hl : l ∈ L)
    {a b : P} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) {f : l → ℝ} (hf : IsRulerFor d l f) (p : l) :
    (p : P) ∈ metricRay L d a b ↔
      (f ⟨a, ha⟩ < f ⟨b, hb⟩ ∧ f ⟨a, ha⟩ ≤ f p) ∨ (f ⟨b, hb⟩ < f ⟨a, ha⟩ ∧ f p ≤ f ⟨a, ha⟩) := by
  rw [mem_metricRay_iff, metricBetween_iff_ruler hl ha p.2 hb hf,
    metricBetween_iff_ruler hl ha hb p.2 hf]
  have heq_iff (q : P) (hq : q ∈ l) : (p : P) = q ↔ f p = f ⟨q, hq⟩ :=
    ⟨fun h ↦ congrArg f (Subtype.ext h), fun h ↦ congrArg Subtype.val (hf.injective h)⟩
  have hfab : f ⟨a, ha⟩ ≠ f ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val (hf.injective h))
  rw [heq_iff a ha, heq_iff b hb]
  rcases lt_or_gt_of_ne hfab with hlt | hgt
  · refine ⟨fun h ↦ Or.inl ⟨hlt, ?_⟩, fun h ↦ ?_⟩
    · rcases h with h | h | (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨_, h2⟩ | ⟨h2, h1⟩) <;> linarith
    · rcases h with ⟨_, hle⟩ | ⟨hgt', _⟩; swap; · linarith
      rcases eq_or_lt_of_le hle with heq | hlt1; · exact Or.inl heq.symm
      rcases lt_trichotomy (f p) (f ⟨b, hb⟩) with hlt2 | heq2 | hgt2
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hlt1, hlt2⟩)))
      · exact Or.inr (Or.inl heq2)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt, hgt2⟩)))
  · refine ⟨fun h ↦ Or.inr ⟨hgt, ?_⟩, fun h ↦ ?_⟩
    · rcases h with h | h | (⟨h1, h2⟩ | ⟨_, h1⟩) | (⟨h1, _⟩ | ⟨h2, _⟩) <;> linarith
    · rcases h with ⟨hlt', _⟩ | ⟨_, hle⟩; · linarith
      rcases eq_or_lt_of_le hle with heq | hlt1; · exact Or.inl heq
      rcases lt_trichotomy (f p) (f ⟨b, hb⟩) with hlt2 | heq2 | hgt2
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hlt2, hgt⟩)))
      · exact Or.inr (Or.inl heq2)
      · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hgt2, hlt1⟩)))

/-- Under a ruler $f : l \to \mathbb{R}$ on $l \in L$ containing $a, b$, $(a, b)$ is the image of
`Set.uIoo` $(f(a), f(b))$. -/
theorem openMetricSegment_eq_image_ruler {L : Set (Set P)} {d : P → P → ℝ}
    (hL : IsIncidenceGeometry L) {l : Set P} (hl : l ∈ L) {a b : P} (ha : a ∈ l) (hb : b ∈ l)
    {f : l → ℝ} (hf : IsRulerFor d l f) :
    openMetricSegment L d a b = Subtype.val '' (f ⁻¹' Set.uIoo (f ⟨a, ha⟩) (f ⟨b, hb⟩)) := by
  ext p; refine ⟨fun hp ↦ ?_, fun ⟨x, hx, hxp⟩ ↦
    hxp ▸ (mem_openMetricSegment_subtype_iff_ruler hl ha hb hf x).mpr hx⟩
  have hpl : p ∈ l := metricSegment_subset_of_mem hL hl ha hb
    (openMetricSegment_subset_metricSegment a b hp)
  exact ⟨⟨p, hpl⟩, (mem_openMetricSegment_subtype_iff_ruler hl ha hb hf ⟨p, hpl⟩).mp hp, rfl⟩

/-- Under a ruler $f : l \to \mathbb{R}$ on $l \in L$ containing $a, b$, $[a, b]$ is the image of
`Set.uIcc` $[f(a), f(b)]$. -/
theorem metricSegment_eq_image_ruler {L : Set (Set P)} {d : P → P → ℝ}
    (hL : IsIncidenceGeometry L) {l : Set P} (hl : l ∈ L) {a b : P} (ha : a ∈ l) (hb : b ∈ l)
    {f : l → ℝ} (hf : IsRulerFor d l f) :
    metricSegment L d a b = Subtype.val '' (f ⁻¹' Set.uIcc (f ⟨a, ha⟩) (f ⟨b, hb⟩)) := by
  ext p; refine ⟨fun hp ↦ ?_, fun ⟨x, hx, hxp⟩ ↦
    hxp ▸ (mem_metricSegment_subtype_iff_ruler hl ha hb hf x).mpr hx⟩
  have hpl : p ∈ l := metricSegment_subset_of_mem hL hl ha hb hp
  exact ⟨⟨p, hpl⟩, (mem_metricSegment_subtype_iff_ruler hl ha hb hf ⟨p, hpl⟩).mp hp, rfl⟩

/-- Under a ruler $f : l \to \mathbb{R}$ on $l \in L$ joining $a \neq b$, $\overrightarrow{ab}$ is
the image of the closed half-line starting at $f(a)$ in the direction of $f(b)$. -/
theorem metricRay_eq_image_ruler {L : Set (Set P)} {d : P → P → ℝ}
    (hL : IsIncidenceGeometry L) {l : Set P} (hl : l ∈ L) {a b : P} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) {f : l → ℝ} (hf : IsRulerFor d l f) :
    metricRay L d a b = Subtype.val ''
      (f ⁻¹' if f ⟨a, ha⟩ < f ⟨b, hb⟩ then Set.Ici (f ⟨a, ha⟩) else Set.Iic (f ⟨a, ha⟩)) := by
  have hfab : f ⟨a, ha⟩ ≠ f ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val (hf.injective h))
  ext p; refine ⟨fun hp ↦ ?_, fun ⟨x, hx, hxp⟩ ↦ hxp ▸ ?_⟩
  · have hpl : p ∈ l := metricRay_subset_of_mem hL hl ha hb hab hp
    refine ⟨⟨p, hpl⟩, ?_, rfl⟩
    have hmem := (mem_metricRay_subtype_iff_ruler hl ha hb hab hf ⟨p, hpl⟩).mp hp
    rcases lt_or_gt_of_ne hfab with hlt | hgt <;>
      [simp only [hlt, ite_true, Set.mem_preimage, Set.mem_Ici];
       simp only [not_lt_of_gt hgt, ite_false, Set.mem_preimage, Set.mem_Iic]] <;>
      rcases hmem with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · apply (mem_metricRay_subtype_iff_ruler hl ha hb hab hf x).mpr
    rcases lt_or_gt_of_ne hfab with hlt | hgt
    · simp only [hlt, ite_true, Set.mem_preimage, Set.mem_Ici] at hx; exact Or.inl ⟨hlt, hx⟩
    · simp only [not_lt_of_gt hgt, ite_false, Set.mem_preimage, Set.mem_Iic] at hx
      exact Or.inr ⟨hgt, hx⟩

end CoreTheory

section Pullback

variable {P₁ P₂ : Type*}

/-- Pullback of a line family $L_2$ along $e : P_1 \simeq P_2$. -/
def comapLines (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) : Set (Set P₁) := (fun l ↦ e ⁻¹' l) '' L₂

lemma comapLines_def (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) :
    comapLines e L₂ = (fun l ↦ e ⁻¹' l) '' L₂ := rfl

/-- Pullback of a distance function $d_2$ along $e : P_1 \simeq P_2$. -/
def comapDist (e : P₁ ≃ P₂) (d₂ : P₂ → P₂ → ℝ) (p q : P₁) : ℝ := d₂ (e p) (e q)

lemma comapDist_def (e : P₁ ≃ P₂) (d₂ : P₂ → P₂ → ℝ) :
    comapDist e d₂ = fun p q ↦ d₂ (e p) (e q) := rfl

@[simp, grind =] lemma comapDist_apply (e : P₁ ≃ P₂) (d₂ : P₂ → P₂ → ℝ) (p q : P₁) :
    comapDist e d₂ p q = d₂ (e p) (e q) := rfl

/-- Membership in `BirkhoffGeometry.comapLines` $e$ $L_2$ holds iff $(e^{-1})^{-1}(l_1) \in L_2$. -/
@[simp, grind =] theorem mem_comapLines_iff {e : P₁ ≃ P₂} {L₂ : Set (Set P₂)} {l₁ : Set P₁} :
    l₁ ∈ comapLines e L₂ ↔ e.symm ⁻¹' l₁ ∈ L₂ := by
  refine ⟨?_, fun hl ↦ ⟨e.symm ⁻¹' l₁, hl, by ext x; simp⟩⟩
  rintro ⟨l₂, hl₂, rfl⟩; convert hl₂ using 1; ext x; simp

/-- The preimage of $l_2$ under $e$ belongs to `BirkhoffGeometry.comapLines` $e$ $L_2$ iff
$l_2 \in L_2$. -/
lemma preimage_mem_comapLines_iff {e : P₁ ≃ P₂} {L₂ : Set (Set P₂)} {l₂ : Set P₂} :
    e ⁻¹' l₂ ∈ comapLines e L₂ ↔ l₂ ∈ L₂ := by
  rw [mem_comapLines_iff]; convert Iff.rfl using 2; ext x; simp

@[simp] lemma comapLines_symm (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) :
    comapLines e.symm (comapLines e L₂) = L₂ := by ext l₂; simp

@[simp] lemma comapDist_symm (e : P₁ ≃ P₂) (d₂ : P₂ → P₂ → ℝ) :
    comapDist e.symm (comapDist e d₂) = d₂ := by ext; simp

/-- Pullback of lines along a bijection preserves and reflects collinearity. -/
lemma areCollinear_comapLines {e : P₁ ≃ P₂} {L₂ : Set (Set P₂)} {a b c : P₁} :
    AreCollinear (comapLines e L₂) a b c ↔ AreCollinear L₂ (e a) (e b) (e c) :=
  ⟨fun ⟨l₁, hl₁, ha, hb, hc⟩ ↦ ⟨e.symm ⁻¹' l₁, mem_comapLines_iff.mp hl₁,
    by simpa using ha, by simpa using hb, by simpa using hc⟩,
   fun ⟨l₂, hl₂, ha, hb, hc⟩ ↦ ⟨e ⁻¹' l₂, preimage_mem_comapLines_iff.mpr hl₂, ha, hb, hc⟩⟩

/-- Pullback of `BirkhoffGeometry.lineThrough` along a bijection equals the preimage of the target
joining line. -/
lemma lineThrough_comapLines (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (p q : P₁) :
    lineThrough (comapLines e L₂) p q = e ⁻¹' lineThrough L₂ (e p) (e q) := by
  ext x; simp only [mem_lineThrough_iff, Set.mem_preimage]
  exact ⟨fun hx l₂ hl₂ hp hq ↦ hx (e ⁻¹' l₂) (preimage_mem_comapLines_iff.mpr hl₂) hp hq,
    fun hx l₁ hl₁ hp hq ↦ by
      simpa using hx (e.symm ⁻¹' l₁) (mem_comapLines_iff.mp hl₁)
        (by simpa using hp) (by simpa using hq)⟩

/-- Pullback of an incidence geometry along a bijection is an incidence geometry. -/
lemma IsIncidenceGeometry.comap (e : P₁ ≃ P₂) {L₂ : Set (Set P₂)} (hL : IsIncidenceGeometry L₂) :
    IsIncidenceGeometry (comapLines e L₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨l, hl, rfl⟩
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := hL.nontrivial_of_mem hl
    exact ⟨e.symm y₁, by simp [hy₁], e.symm y₂, by simp [hy₂], e.symm.injective.ne hne⟩
  · intro p q hpq
    obtain ⟨l, ⟨hl, hp, hq⟩, huniq⟩ := hL.existsUnique_line (e.injective.ne hpq)
    refine ⟨e ⁻¹' l, ⟨preimage_mem_comapLines_iff.mpr hl, hp, hq⟩, fun l₁ ⟨hl₁, hp₁, hq₁⟩ ↦ ?_⟩
    have heq := huniq (e.symm ⁻¹' l₁) ⟨mem_comapLines_iff.mp hl₁, by simpa using hp₁,
      by simpa using hq₁⟩
    ext x; simp [← heq]
  · obtain ⟨p, q, r, hpq, hqr, hpr, hnc⟩ := hL.exists_noncollinear
    refine ⟨e.symm p, e.symm q, e.symm r, e.symm.injective.ne hpq, e.symm.injective.ne hqr,
      e.symm.injective.ne hpr, fun h ↦ hnc ?_⟩
    rw [areCollinear_comapLines, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at h
    exact h

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.IsIncidenceGeometry`. -/
theorem isIncidenceGeometry_comapLines (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) :
    IsIncidenceGeometry (comapLines e L₂) ↔ IsIncidenceGeometry L₂ :=
  ⟨fun h ↦ comapLines_symm e L₂ ▸ h.comap e.symm, fun h ↦ h.comap e⟩

/-- Pullback of a distance function along a bijection is a distance function. -/
lemma IsDistanceFunction.comap (e : P₁ ≃ P₂) {d₂ : P₂ → P₂ → ℝ} (hd : IsDistanceFunction d₂) :
    IsDistanceFunction (comapDist e d₂) :=
  ⟨fun p q ↦ hd.nonneg (e p) (e q),
    fun p q ↦ (hd.eq_zero_iff (p := e p) (q := e q)).trans e.injective.eq_iff,
    fun p q ↦ hd.comm (e p) (e q)⟩

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.IsDistanceFunction`. -/
theorem isDistanceFunction_comapDist (e : P₁ ≃ P₂) (d₂ : P₂ → P₂ → ℝ) :
    IsDistanceFunction (comapDist e d₂) ↔ IsDistanceFunction d₂ :=
  ⟨fun h ↦ comapDist_symm e d₂ ▸ h.comap e.symm, fun h ↦ h.comap e⟩

/-- Pullback of a pair satisfying the Ruler Postulate along a bijection satisfies the Ruler
Postulate. -/
lemma HasRulerPostulate.comap (e : P₁ ≃ P₂) {L₂ : Set (Set P₂)} {d₂ : P₂ → P₂ → ℝ}
    (hR : HasRulerPostulate L₂ d₂) : HasRulerPostulate (comapLines e L₂) (comapDist e d₂) := by
  rintro _ ⟨l, hl, rfl⟩; obtain ⟨g, hg⟩ := hR l hl
  let eqv : (e ⁻¹' l : Set P₁) ≃ l :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩, invFun := fun y ↦ ⟨e.symm y.1, by simp [y.2]⟩,
      left_inv := fun x ↦ by ext; simp, right_inv := fun y ↦ by ext; simp }
  exact ⟨g ∘ eqv, hg.bijective.comp eqv.bijective, fun p q ↦ hg.abs_sub_eq (eqv p) (eqv q)⟩

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.HasRulerPostulate`. -/
theorem hasRulerPostulate_comapLines (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ) :
    HasRulerPostulate (comapLines e L₂) (comapDist e d₂) ↔ HasRulerPostulate L₂ d₂ :=
  ⟨fun h ↦ comapLines_symm e L₂ ▸ comapDist_symm e d₂ ▸ h.comap e.symm, fun h ↦ h.comap e⟩

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.IsMetricGeometry`. -/
theorem isMetricGeometry_comapLines (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ) :
    IsMetricGeometry (comapLines e L₂) (comapDist e d₂) ↔ IsMetricGeometry L₂ d₂ := by
  simp only [isMetricGeometry_iff, isIncidenceGeometry_comapLines, isDistanceFunction_comapDist,
    hasRulerPostulate_comapLines]

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.MetricBetween`. -/
theorem metricBetween_comap (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ) (a b c : P₁) :
    MetricBetween (comapLines e L₂) (comapDist e d₂) a b c ↔
      MetricBetween L₂ d₂ (e a) (e b) (e c) := by
  simp only [metricBetween_iff, ne_eq, e.injective.eq_iff, areCollinear_comapLines, comapDist_apply]

/-- Pullback of `BirkhoffGeometry.metricSegment` along $e$ equals the preimage of the target
segment. -/
theorem metricSegment_comap (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ) (a b : P₁) :
    metricSegment (comapLines e L₂) (comapDist e d₂) a b =
      e ⁻¹' metricSegment L₂ d₂ (e a) (e b) := by
  ext p
  simp only [mem_metricSegment_iff, Set.mem_preimage, e.injective.eq_iff, metricBetween_comap]

/-- Pullback of `BirkhoffGeometry.openMetricSegment` along $e$ equals the preimage of the target
open segment. -/
theorem openMetricSegment_comap (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ) (a b : P₁) :
    openMetricSegment (comapLines e L₂) (comapDist e d₂) a b =
      e ⁻¹' openMetricSegment L₂ d₂ (e a) (e b) := by
  ext p; simp only [mem_openMetricSegment_iff, Set.mem_preimage, metricBetween_comap]

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.IsMetricConvex`. -/
theorem isMetricConvex_comap (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ) (s : Set P₁) :
    IsMetricConvex (comapLines e L₂) (comapDist e d₂) s ↔
      IsMetricConvex L₂ d₂ (e.symm ⁻¹' s) := by
  refine ⟨fun hs a ha b hb hab p hp ↦ ?_, fun hs a ha b hb hab p hp ↦ ?_⟩
  · refine hs (e.symm a) ha (e.symm b) hb (e.symm.injective.ne hab) ?_
    rw [metricSegment_comap]; simpa using hp
  · rw [metricSegment_comap] at hp
    simpa using hs (e a) (by simpa using ha) (e b) (by simpa using hb) (e.injective.ne hab) hp

/-- Pullback of `BirkhoffGeometry.metricRay` along $e$ equals the preimage of the target ray. -/
theorem metricRay_comap (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ) (a b : P₁) :
    metricRay (comapLines e L₂) (comapDist e d₂) a b =
      e ⁻¹' metricRay L₂ d₂ (e a) (e b) := by
  ext p; simp only [mem_metricRay_iff, Set.mem_preimage, e.injective.eq_iff, metricBetween_comap]

end Pullback

section EuclideanModel

/-- The family of affine lines $\{p_0 + t v \mid t \in \mathbb{R}\}$ ($v \neq 0$) in
$\mathbb{R} \times \mathbb{R}$. -/
def euclideanPlaneLines : Set (Set (ℝ × ℝ)) :=
  {l | ∃ p₀ v : ℝ × ℝ, v ≠ 0 ∧ l = {p | ∃ t : ℝ, p = p₀ + t • v}}

lemma euclideanPlaneLines_def :
    euclideanPlaneLines = {l | ∃ p₀ v : ℝ × ℝ, v ≠ 0 ∧ l = {p | ∃ t : ℝ, p = p₀ + t • v}} := rfl

/-- Characterization of membership in `BirkhoffGeometry.euclideanPlaneLines`. -/
@[grind =] lemma mem_euclideanPlaneLines_iff {l : Set (ℝ × ℝ)} :
    l ∈ euclideanPlaneLines ↔ ∃ p₀ v : ℝ × ℝ, v ≠ 0 ∧ l = {p | ∃ t : ℝ, p = p₀ + t • v} := Iff.rfl

/-- Standard Euclidean distance $\sqrt{(x_1 - x_2)^2 + (y_1 - y_2)^2}$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def euclideanPlaneDist (p q : ℝ × ℝ) : ℝ := √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

lemma euclideanPlaneDist_def :
    euclideanPlaneDist = fun p q : ℝ × ℝ ↦ √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := rfl

@[simp, grind =] lemma euclideanPlaneDist_apply (p q : ℝ × ℝ) :
    euclideanPlaneDist p q = √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := rfl

/-- The square of `BirkhoffGeometry.euclideanPlaneDist` equals the sum of squared coordinate
differences. -/
lemma sq_euclideanPlaneDist (p q : ℝ × ℝ) :
    euclideanPlaneDist p q ^ 2 = (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
  rw [euclideanPlaneDist_apply, Real.sq_sqrt (by positivity)]; ring

/-- Bounded Euclidean distance $\min(1, d_{\mathrm{Euc}}(p, q))$ on $\mathbb{R}^2$. -/
noncomputable def boundedEuclideanPlaneDist (p q : ℝ × ℝ) : ℝ := min 1 (euclideanPlaneDist p q)

lemma boundedEuclideanPlaneDist_def :
    boundedEuclideanPlaneDist = fun p q : ℝ × ℝ ↦ min 1 (euclideanPlaneDist p q) := rfl

@[simp, grind =] lemma boundedEuclideanPlaneDist_apply (p q : ℝ × ℝ) :
    boundedEuclideanPlaneDist p q = min 1 (euclideanPlaneDist p q) := rfl

/-- Every parameterized affine line $\{p_0 + t v \mid t \in \mathbb{R}\}$ with $v \neq 0$ belongs
to `BirkhoffGeometry.euclideanPlaneLines`. -/
lemma paramLine_mem_euclideanPlaneLines (p₀ : ℝ × ℝ) {v : ℝ × ℝ} (hv : v ≠ 0) :
    {p : ℝ × ℝ | ∃ t : ℝ, p = p₀ + t • v} ∈ euclideanPlaneLines := ⟨p₀, v, hv, rfl⟩

/-- The $x$-axis belongs to `BirkhoffGeometry.euclideanPlaneLines`. -/
lemma xAxis_mem_euclideanPlaneLines : {p : ℝ × ℝ | p.2 = 0} ∈ euclideanPlaneLines := by
  refine ⟨(0, 0), (1, 0), by simp, Set.ext fun ⟨x, y⟩ ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk,
    zero_add, Prod.mk.injEq]
  exact ⟨fun hy ↦ ⟨x, rfl, hy⟩, fun ⟨_, _, hy⟩ ↦ hy⟩

/-- The affine line family `BirkhoffGeometry.euclideanPlaneLines` on $\mathbb{R} \times \mathbb{R}$
forms an incidence geometry. -/
theorem isIncidenceGeometry_euclideanPlaneLines : IsIncidenceGeometry euclideanPlaneLines := by
  refine ⟨fun _ ⟨p₀, v, hv, hl⟩ ↦ hl ▸
    ⟨p₀, ⟨0, by simp⟩, p₀ + v, ⟨1, by simp⟩, fun h ↦ hv (by simpa using h.symm)⟩,
    fun p q hpq ↦ ?_, ?_⟩
  · have hv : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
    refine ⟨{r | ∃ t : ℝ, r = p + t • (q - p)},
      ⟨paramLine_mem_euclideanPlaneLines p hv, ⟨0, by simp⟩, ⟨1, by simp⟩⟩, ?_⟩
    rintro _ ⟨⟨p₀, v, _, rfl⟩, ⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩
    have hqp : q - p = (s₂ - s₁) • v := by rw [hs₁, hs₂]; ext <;> simp <;> ring
    have hds : s₂ - s₁ ≠ 0 := fun h0 ↦ hv (by rw [hqp, h0, zero_smul])
    ext r; simp only [Set.mem_ofPred_eq]; refine ⟨fun ⟨s, hr⟩ ↦ ?_, fun ⟨t, hr⟩ ↦ ?_⟩
    · exact ⟨(s - s₁) / (s₂ - s₁),
        by rw [hr, hqp, hs₁, smul_smul, div_mul_cancel₀ _ hds]; ext <;> simp <;> ring⟩
    · exact ⟨s₁ + t * (s₂ - s₁), by rw [hr, hqp, hs₁, smul_smul]; ext <;> simp <;> ring⟩
  · refine ⟨(0, 0), (1, 0), (0, 1), by simp, by simp, by simp, ?_⟩
    rintro ⟨_, ⟨p₀, v, _, rfl⟩, ⟨t₀, ht₀⟩, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
    simp only [Prod.ext_iff, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add,
      Prod.smul_snd] at ht₀ ht₁ ht₂
    rcases mul_eq_zero.mp (show (t₁ - t₀) * v.2 = 0 by linarith [ht₀.2, ht₁.2]) with hdt | hv2
    · have hx₁ : (t₁ - t₀) * v.1 = 1 := by linarith [ht₀.1, ht₁.1]
      rw [hdt, zero_mul] at hx₁; norm_num at hx₁
    · have hy₂ : (t₂ - t₀) * v.2 = 1 := by linarith [ht₀.2, ht₂.2]
      rw [hv2, mul_zero] at hy₂; norm_num at hy₂

/-- In the Euclidean plane, `BirkhoffGeometry.lineThrough` through distinct points $p, q$ is the
affine line $\{p + t (q - p) \mid t \in \mathbb{R}\}$. -/
lemma lineThrough_euclideanPlaneLines_eq {p q : ℝ × ℝ} (hpq : p ≠ q) :
    lineThrough euclideanPlaneLines p q = {r : ℝ × ℝ | ∃ t : ℝ, r = p + t • (q - p)} :=
  (eq_lineThrough_of_mem isIncidenceGeometry_euclideanPlaneLines hpq
    (paramLine_mem_euclideanPlaneLines p (sub_ne_zero.mpr hpq.symm))
    ⟨0, by simp⟩ ⟨1, by simp⟩).symm

/-- Non-tautology witness for `BirkhoffGeometry.IsIncidenceGeometry` on
$\mathbb{R} \times \mathbb{R}$. -/
theorem not_isIncidenceGeometry_singleton_univ :
    ¬ IsIncidenceGeometry ({Set.univ} : Set (Set (ℝ × ℝ))) :=
  fun ⟨_, _, _, _, _, _, _, _, hnc⟩ ↦ hnc ⟨Set.univ, rfl, trivial, trivial, trivial⟩

/-- Separating witness for `BirkhoffGeometry.IsIncidenceGeometry`: adjoining a singleton line to
`BirkhoffGeometry.euclideanPlaneLines` violates the two-point-per-line axiom. -/
theorem not_isIncidenceGeometry_insert_singleton :
    ¬ IsIncidenceGeometry (insert ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) euclideanPlaneLines) := by
  intro hL
  obtain ⟨p, hp, q, hq, hpq⟩ := hL.nontrivial_of_mem (Set.mem_insert _ _)
  exact hpq (hp.trans hq.symm)

/-- Distinct-point positive witness for `BirkhoffGeometry.AreCollinear` on
`BirkhoffGeometry.euclideanPlaneLines`. -/
theorem areCollinear_euclideanPlaneLines_witness :
    AreCollinear euclideanPlaneLines (0, 0) (1, 0) (2, 0) :=
  ⟨{p | p.2 = 0}, xAxis_mem_euclideanPlaneLines, rfl, rfl, rfl⟩

/-- Distinct-point negative witness for `BirkhoffGeometry.AreCollinear` on
`BirkhoffGeometry.euclideanPlaneLines`. -/
theorem not_areCollinear_euclideanPlaneLines_witness :
    ¬ AreCollinear euclideanPlaneLines (0, 0) (1, 0) (0, 1) := by
  intro ⟨l, hl, h0, h1, h2⟩
  rw [eq_lineThrough_of_mem isIncidenceGeometry_euclideanPlaneLines
    (by simp : ((0 : ℝ), (0 : ℝ)) ≠ (1, 0)) hl h0 h1,
    lineThrough_euclideanPlaneLines_eq (by simp)] at h2
  rcases h2 with ⟨t, ht⟩; simpa using congrArg Prod.snd ht

/-- Positive witness for `BirkhoffGeometry.AreDisjointParallel` on
`BirkhoffGeometry.euclideanPlaneLines`. -/
theorem areDisjointParallel_euclideanPlaneLines_witness :
    AreDisjointParallel euclideanPlaneLines {p : ℝ × ℝ | p.2 = 0} {p : ℝ × ℝ | p.2 = 1} := by
  have hl₂ : {p : ℝ × ℝ | p.2 = 1} ∈ euclideanPlaneLines := by
    refine ⟨(0, 1), (1, 0), by simp, Set.ext fun ⟨x, y⟩ ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk,
      zero_add, add_zero, Prod.mk.injEq]
    exact ⟨fun hy ↦ ⟨x, rfl, hy⟩, fun ⟨_, _, hy⟩ ↦ hy⟩
  refine ⟨xAxis_mem_euclideanPlaneLines, hl₂, fun heq ↦ ?_, Set.disjoint_left.mpr fun p h0 h1 ↦ ?_⟩
  · have hmem : ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | p.2 = 1} := heq ▸ rfl
    norm_num [Set.mem_ofPred_eq] at hmem
  · simp only [Set.mem_ofPred_eq] at h0 h1; linarith

/-- Negative witness for `BirkhoffGeometry.AreDisjointParallel` on
`BirkhoffGeometry.euclideanPlaneLines`. -/
theorem not_areDisjointParallel_euclideanPlaneLines_witness :
    ¬ AreDisjointParallel euclideanPlaneLines {p : ℝ × ℝ | p.2 = 0} {p : ℝ × ℝ | p.1 = 0} :=
  fun ⟨_, _, _, hdisj⟩ ↦ Set.disjoint_iff.mp hdisj
    ⟨(rfl : ((0 : ℝ), (0 : ℝ)).2 = 0), (rfl : ((0 : ℝ), (0 : ℝ)).1 = 0)⟩

/-- Standard Euclidean distance on $\mathbb{R} \times \mathbb{R}$ satisfies
`BirkhoffGeometry.IsDistanceFunction`. -/
theorem isDistanceFunction_euclideanPlaneDist : IsDistanceFunction euclideanPlaneDist := by
  refine ⟨fun _ _ ↦ Real.sqrt_nonneg _, fun p q ↦ ?_, fun p q ↦ ?_⟩
  · rw [euclideanPlaneDist_apply, Real.sqrt_eq_zero (by positivity)]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ring⟩
    have h1 : p.1 = q.1 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have h2 : p.2 = q.2 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    exact Prod.ext h1 h2
  · simp only [euclideanPlaneDist_apply]; congr 1; ring

/-- The truncated Euclidean metric $\min(1, d_{\mathrm{Euc}})$ on $\mathbb{R} \times \mathbb{R}$
satisfies `BirkhoffGeometry.IsDistanceFunction`. -/
theorem isDistanceFunction_boundedEuclideanPlaneDist :
    IsDistanceFunction boundedEuclideanPlaneDist := by
  have hd := isDistanceFunction_euclideanPlaneDist
  refine ⟨fun p q ↦ le_min zero_le_one (hd.nonneg p q), fun p q ↦ ?_, fun p q ↦ ?_⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rw [boundedEuclideanPlaneDist_apply, hd.self]; simp⟩
    rcases min_choice 1 (euclideanPlaneDist p q) with h1 | h2
    · rw [boundedEuclideanPlaneDist_apply, h1] at h; norm_num at h
    · exact hd.eq_zero_iff.mp (h2 ▸ h)
  · rw [boundedEuclideanPlaneDist_apply, boundedEuclideanPlaneDist_apply, hd.comm p q]

/-- Negative witness for `BirkhoffGeometry.IsDistanceFunction` on $\mathbb{R} \times \mathbb{R}$. -/
theorem not_isDistanceFunction_fstSub : ¬ IsDistanceFunction (fun p q : ℝ × ℝ ↦ p.1 - q.1) :=
  fun ⟨hnn, _, _⟩ ↦ by have h := hnn (0, 0) (1, 0); norm_num at h

/-- Positive witness for `BirkhoffGeometry.IsAmbientRulerFor` on the $x$-axis. -/
theorem isAmbientRulerFor_xAxis :
    IsAmbientRulerFor euclideanPlaneDist {p : ℝ × ℝ | p.2 = 0} Prod.fst := by
  refine ⟨⟨fun _ _ ↦ trivial, fun p hp q hq h ↦ Prod.ext h (hp.trans hq.symm),
    fun r _ ↦ ⟨(r, 0), rfl, rfl⟩⟩, fun p hp q hq ↦ ?_⟩
  rw [euclideanPlaneDist_apply, hp, hq]; simp [Real.sqrt_sq_eq_abs]

/-- Positive witness for `BirkhoffGeometry.IsRulerFor` on the $x$-axis. -/
theorem isRulerFor_xAxis :
    IsRulerFor euclideanPlaneDist {p : ℝ × ℝ | p.2 = 0}
      ({p : ℝ × ℝ | p.2 = 0}.domRestrict Prod.fst) := isAmbientRulerFor_xAxis.isRulerFor_domRestrict

/-- Negative witness for `BirkhoffGeometry.IsAmbientRulerFor` on the $x$-axis. -/
theorem not_isAmbientRulerFor_xAxis_sq :
    ¬ IsAmbientRulerFor euclideanPlaneDist {p : ℝ × ℝ | p.2 = 0} (fun p ↦ p.1 ^ 2) := by
  rintro ⟨hbij, _⟩
  have hinj := hbij.injOn (rfl : ((-1 : ℝ), (0 : ℝ)).2 = 0) (rfl : ((1 : ℝ), (0 : ℝ)).2 = 0)
    (by norm_num)
  have h := congrArg Prod.fst hinj; norm_num at h

/-- Negative witness for `BirkhoffGeometry.IsRulerFor` on the $x$-axis. -/
theorem not_isRulerFor_xAxis_sq :
    ¬ IsRulerFor euclideanPlaneDist {p : ℝ × ℝ | p.2 = 0} (fun p ↦ p.1.1 ^ 2) := by
  rintro ⟨⟨hinj, _⟩, _⟩
  have h := congrArg (fun x : {p : ℝ × ℝ | p.2 = 0} ↦ x.1.1)
    (hinj (a₁ := ⟨(-1, 0), rfl⟩) (a₂ := ⟨(1, 0), rfl⟩) (by norm_num))
  norm_num at h

/-- Distance along a parameterized line $\{p_0 + t v\}$ scales linearly with $|t_1 - t_2|$. -/
lemma euclideanPlaneDist_add_smul (p₀ v : ℝ × ℝ) (t₁ t₂ : ℝ) :
    euclideanPlaneDist (p₀ + t₁ • v) (p₀ + t₂ • v) = |t₁ - t₂| * √(v.1 ^ 2 + v.2 ^ 2) := by
  rw [euclideanPlaneDist_apply]
  have hrad : ((p₀ + t₁ • v).1 - (p₀ + t₂ • v).1) ^ 2 +
      ((p₀ + t₁ • v).2 - (p₀ + t₂ • v).2) ^ 2 = (t₁ - t₂) ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]; ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

private lemma norm_sq_pos_of_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  by_contra! hle
  have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have hv2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  exact hv (Prod.ext hv1 hv2)

private lemma paramRuler_eval (p₀ : ℝ × ℝ) {v : ℝ × ℝ} (hv : v ≠ 0) (t : ℝ) :
    (((p₀ + t • v).1 - p₀.1) * v.1 + ((p₀ + t • v).2 - p₀.2) * v.2) / √(v.1 ^ 2 + v.2 ^ 2) =
      t * √(v.1 ^ 2 + v.2 ^ 2) := by
  have hvpos := norm_sq_pos_of_ne_zero hv
  have hnpos : 0 < √(v.1 ^ 2 + v.2 ^ 2) := Real.sqrt_pos.mpr hvpos
  have hnum : ((p₀ + t • v).1 - p₀.1) * v.1 + ((p₀ + t • v).2 - p₀.2) * v.2 =
      t * √(v.1 ^ 2 + v.2 ^ 2) ^ 2 := by
    rw [Real.sq_sqrt hvpos.le]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]; ring
  rw [hnum]; field_simp

private lemma isRulerFor_paramLine_euclideanPlaneDist (p₀ : ℝ × ℝ) {v : ℝ × ℝ} (hv : v ≠ 0) :
    IsRulerFor euclideanPlaneDist {p : ℝ × ℝ | ∃ t : ℝ, p = p₀ + t • v}
      (fun x ↦ ((x.1.1 - p₀.1) * v.1 + (x.1.2 - p₀.2) * v.2) / √(v.1 ^ 2 + v.2 ^ 2)) := by
  have hnpos : 0 < √(v.1 ^ 2 + v.2 ^ 2) := Real.sqrt_pos.mpr (norm_sq_pos_of_ne_zero hv)
  apply isDistanceFunction_euclideanPlaneDist.isRulerFor_of_surjective
  · intro r; refine ⟨⟨p₀ + (r / √(v.1 ^ 2 + v.2 ^ 2)) • v, _, rfl⟩, ?_⟩
    dsimp only; rw [paramRuler_eval p₀ hv, div_mul_cancel₀ r hnpos.ne']
  · rintro ⟨_, t₁, rfl⟩ ⟨_, t₂, rfl⟩; dsimp only
    rw [paramRuler_eval p₀ hv, paramRuler_eval p₀ hv, euclideanPlaneDist_add_smul, ← sub_mul,
      abs_mul, abs_of_pos hnpos]

/-- The Euclidean plane satisfies the Ruler Postulate. -/
theorem hasRulerPostulate_euclideanPlaneLines :
    HasRulerPostulate euclideanPlaneLines euclideanPlaneDist := by
  rintro _ ⟨p₀, v, hv, rfl⟩; exact ⟨_, isRulerFor_paramLine_euclideanPlaneDist p₀ hv⟩

/-- The Euclidean plane is a metric geometry. -/
theorem isMetricGeometry_euclideanPlane :
    IsMetricGeometry euclideanPlaneLines euclideanPlaneDist :=
  ⟨isIncidenceGeometry_euclideanPlaneLines, isDistanceFunction_euclideanPlaneDist,
    hasRulerPostulate_euclideanPlaneLines⟩

/-- Bounded Euclidean distance $\min(1, d_{\mathrm{Euc}})$ refutes
`BirkhoffGeometry.HasRulerPostulate` on `BirkhoffGeometry.euclideanPlaneLines`. -/
theorem not_hasRulerPostulate_boundedEuclideanPlaneDist :
    ¬ HasRulerPostulate euclideanPlaneLines boundedEuclideanPlaneDist := by
  intro hR; obtain ⟨f, hf⟩ := hR _ xAxis_mem_euclideanPlaneLines
  obtain ⟨x, hx⟩ := hf.surjective 0; obtain ⟨y, hy⟩ := hf.surjective 2
  have h := hf.abs_sub_eq x y; rw [hx, hy] at h
  have hle : boundedEuclideanPlaneDist x.1 y.1 ≤ 1 := min_le_left 1 _
  have habs : |(0 : ℝ) - 2| = 2 := by norm_num
  linarith

/-- Bounded Euclidean distance $\min(1, d_{\mathrm{Euc}})$ refutes
`BirkhoffGeometry.IsMetricGeometry` on `BirkhoffGeometry.euclideanPlaneLines`. -/
theorem not_isMetricGeometry_boundedEuclideanPlaneDist :
    ¬ IsMetricGeometry euclideanPlaneLines boundedEuclideanPlaneDist :=
  fun hM ↦ not_hasRulerPostulate_boundedEuclideanPlaneDist hM.hasRulerPostulate

/-- In the Euclidean plane, $b$ lies metrically between $a$ and $c$ iff $a \neq c$ and
$b = a + t (c - a)$ for some $t \in (0, 1)$. -/
lemma metricBetween_euclideanPlane_iff {a b c : ℝ × ℝ} :
    MetricBetween euclideanPlaneLines euclideanPlaneDist a b c ↔
      a ≠ c ∧ ∃ t ∈ Set.Ioo (0 : ℝ) 1, b = a + t • (c - a) := by
  obtain rfl | hac := eq_or_ne a c; · simp [MetricBetween]
  have hv : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hl := paramLine_mem_euclideanPlaneLines a hv
  have hf := isRulerFor_paramLine_euclideanPlaneDist a hv
  have ha : a ∈ {p : ℝ × ℝ | ∃ t : ℝ, p = a + t • (c - a)} := ⟨0, by simp⟩
  have hc : c ∈ {p : ℝ × ℝ | ∃ t : ℝ, p = a + t • (c - a)} := ⟨1, by simp⟩
  have hnpos : 0 < √((c - a).1 ^ 2 + (c - a).2 ^ 2) := Real.sqrt_pos.mpr (norm_sq_pos_of_ne_zero hv)
  have hfa : ((a.1 - a.1) * (c - a).1 + (a.2 - a.2) * (c - a).2) /
      √((c - a).1 ^ 2 + (c - a).2 ^ 2) = 0 := by simp
  have hfc : ((c.1 - a.1) * (c - a).1 + (c.2 - a.2) * (c - a).2) /
      √((c - a).1 ^ 2 + (c - a).2 ^ 2) = √((c - a).1 ^ 2 + (c - a).2 ^ 2) := by
    simpa using paramRuler_eval a hv 1
  refine ⟨fun h ↦ ?_, fun ⟨_, t, ⟨ht0, ht1⟩, hb⟩ ↦ hb ▸ ?_⟩
  · have hb : b ∈ {p : ℝ × ℝ | ∃ t : ℝ, p = a + t • (c - a)} := by
      rw [← lineThrough_euclideanPlaneLines_eq hac]
      exact (areCollinear_iff_mem_lineThrough isIncidenceGeometry_euclideanPlaneLines hac b).mp
        h.2.2.2.1.perm₂₃
    rcases hb with ⟨t, rfl⟩
    have hord := (metricBetween_iff_ruler hl ha ⟨t, rfl⟩ hc hf).mp h
    dsimp only at hord; rw [hfa, paramRuler_eval a hv t, hfc] at hord
    rcases hord with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact ⟨hac, t, ⟨pos_of_mul_pos_left h1 hnpos.le, (mul_lt_iff_lt_one_left hnpos).mp h2⟩, rfl⟩
    · linarith
  · apply (metricBetween_iff_ruler hl ha ⟨t, rfl⟩ hc hf).mpr
    dsimp only; rw [hfa, paramRuler_eval a hv t, hfc]
    exact Or.inl ⟨mul_pos ht0 hnpos, (mul_lt_iff_lt_one_left hnpos).mpr ht1⟩

/-- In the Euclidean plane, `BirkhoffGeometry.metricSegment` equals the affine closed segment
$\{a + t (b - a) \mid t \in [0, 1]\}$. -/
lemma metricSegment_euclideanPlane_eq (a b : ℝ × ℝ) :
    metricSegment euclideanPlaneLines euclideanPlaneDist a b =
      {p : ℝ × ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, p = a + t • (b - a)} := by
  obtain rfl | hab := eq_or_ne a b
  · rw [metricSegment_self]; ext p
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, sub_self, smul_zero, add_zero]
    exact ⟨fun hp ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, hp⟩, fun ⟨_, _, hp⟩ ↦ hp⟩
  ext p; simp only [mem_metricSegment_iff, metricBetween_euclideanPlane_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨t, ⟨ht0, ht1⟩, hp⟩ ↦ hp ▸ ?_⟩
  · rcases h with rfl | rfl | ⟨_, t, ⟨ht0, ht1⟩, rfl⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    · exact ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
  · exact (eq_or_lt_of_le ht0).elim (fun ht0' ↦ Or.inl (by simp [← ht0'])) fun ht0' ↦
      (eq_or_lt_of_le ht1).elim (fun ht1' ↦ Or.inr (Or.inl (by simp [ht1'])))
        (fun ht1' ↦ Or.inr (Or.inr ⟨hab, t, ⟨ht0', ht1'⟩, rfl⟩))

/-- In the Euclidean plane, `BirkhoffGeometry.metricRay` from $a$ through $b \neq a$ equals the
affine ray $\{a + t (b - a) \mid t \ge 0\}$. -/
lemma metricRay_euclideanPlane_eq {a b : ℝ × ℝ} (hab : a ≠ b) :
    metricRay euclideanPlaneLines euclideanPlaneDist a b =
      {p : ℝ × ℝ | ∃ t : ℝ, 0 ≤ t ∧ p = a + t • (b - a)} := by
  ext p; simp only [mem_metricRay_iff, metricBetween_euclideanPlane_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨t, ht0, hp⟩ ↦ hp ▸ ?_⟩
  · rcases h with rfl | rfl | ⟨_, t, ⟨ht0, _⟩, rfl⟩ | ⟨_, t, ⟨ht0, _⟩, hba⟩
    · exact ⟨0, le_rfl, by simp⟩
    · exact ⟨1, zero_le_one, by simp⟩
    · exact ⟨t, ht0.le, rfl⟩
    · refine ⟨t⁻¹, (inv_pos.mpr ht0).le, ?_⟩
      have hsub : b - a = t • (p - a) := by rw [hba, add_sub_cancel_left]
      rw [hsub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul, add_sub_cancel]
  · rcases eq_or_lt_of_le ht0 with rfl | ht0'; · left; simp
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · exact Or.inr (Or.inr (Or.inl ⟨hab, t, ⟨ht0', hlt⟩, rfl⟩))
    · right; left; simp
    · refine Or.inr (Or.inr (Or.inr ⟨fun heq ↦ ?_, t⁻¹,
        ⟨inv_pos.mpr ht0', inv_lt_one_of_one_lt₀ hgt⟩, ?_⟩))
      · have h0 : t • (b - a) = 0 := by simpa using congrArg (· - a) heq.symm
        exact sub_ne_zero.mpr hab.symm ((smul_eq_zero.mp h0).resolve_left ht0'.ne')
      · rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0'.ne', one_smul, add_sub_cancel]

/-- Three points in $\mathbb{R} \times \mathbb{R}$ are collinear with respect to
`BirkhoffGeometry.euclideanPlaneLines` iff their $2$-dimensional cross product vanishes. -/
lemma planeCross_eq_zero_iff_areCollinear {a b c : ℝ × ℝ} :
    (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) = 0 ↔
      AreCollinear euclideanPlaneLines a b c := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · obtain rfl | hab := eq_or_ne a b
    · exact isIncidenceGeometry_euclideanPlaneLines.areCollinear_left_left a c
    rw [areCollinear_iff_mem_lineThrough isIncidenceGeometry_euclideanPlaneLines hab,
      lineThrough_euclideanPlaneLines_eq hab]
    by_cases h1 : b.1 - a.1 = 0
    · have h2 : b.2 - a.2 ≠ 0 := fun h2 ↦ hab (Prod.ext (sub_eq_zero.mp h1).symm
        (sub_eq_zero.mp h2).symm)
      have hc1 : c.1 = a.1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp (by rw [h1] at h0; linarith)).resolve_left h2)
      exact ⟨(c.2 - a.2) / (b.2 - a.2), by ext <;> simp [hc1, h1, div_mul_cancel₀ _ h2]⟩
    · refine ⟨(c.1 - a.1) / (b.1 - a.1), ?_⟩
      have hc2 : c.2 - a.2 = (c.1 - a.1) / (b.1 - a.1) * (b.2 - a.2) := by field_simp; linarith
      ext <;> [simp [div_mul_cancel₀ _ h1]; (simp; linarith)]
  · rintro ⟨_, ⟨p₀, v, _, rfl⟩, ⟨t₁, rfl⟩, ⟨t₂, rfl⟩, ⟨t₃, rfl⟩⟩
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]; ring

/-- Positive witness for `BirkhoffGeometry.MetricBetween` on the Euclidean plane. -/
theorem metricBetween_euclideanPlane_witness :
    MetricBetween euclideanPlaneLines euclideanPlaneDist (0, 0) (1, 0) (2, 0) :=
  metricBetween_euclideanPlane_iff.mpr ⟨by simp, 1 / 2, by norm_num, by ext <;> norm_num⟩

/-- Negative witness for `BirkhoffGeometry.MetricBetween` on the Euclidean plane. -/
theorem not_metricBetween_euclideanPlane_witness :
    ¬ MetricBetween euclideanPlaneLines euclideanPlaneDist (1, 0) (0, 0) (2, 0) :=
  metricBetween_euclideanPlane_witness.not_left isDistanceFunction_euclideanPlaneDist

/-- Positive witness for `BirkhoffGeometry.IsMetricConvex` on the open upper half-plane. -/
theorem isMetricConvex_upperHalfPlane :
    IsMetricConvex euclideanPlaneLines euclideanPlaneDist {p : ℝ × ℝ | 0 < p.2} := by
  intro a ha b hb _ p hp
  rcases (metricSegment_euclideanPlane_eq a b ▸ hp) with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub] at ha hb ⊢
  rcases eq_or_lt_of_le ht0 with rfl | ht0' <;> [linarith; nlinarith]

/-- Negative witness for `BirkhoffGeometry.IsMetricConvex` on $\mathbb{R} \times \mathbb{R}$. -/
theorem not_isMetricConvex_pair :
    ¬ IsMetricConvex euclideanPlaneLines euclideanPlaneDist ({(0, 0), (2, 0)} : Set (ℝ × ℝ)) := by
  intro hconv
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ ({(0, 0), (2, 0)} : Set (ℝ × ℝ)) :=
    hconv (0, 0) (by simp) (2, 0) (by simp) (by simp)
      (Or.inr (Or.inr metricBetween_euclideanPlane_witness))
  simp at hmem

end EuclideanModel

end BirkhoffGeometry
