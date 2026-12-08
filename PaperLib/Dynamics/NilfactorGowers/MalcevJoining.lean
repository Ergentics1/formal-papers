module

public import PaperLib.Dynamics.NilfactorGowers.MalcevQuotient

/-!
# Furstenberg Joining $G^\square$ and Quotient $G^\square / Z^\Delta$

Reduction 2 of the Green–Tao nilmanifold equidistribution proof in coordinate Malcev form:

* `QuotientGroup.JoinIdx`, `QuotientGroup.joinEquiv`, `QuotientGroup.cJoin`,
  `QuotientGroup.degJoin`, `QuotientGroup.IsCoordMalcev.join`: ordered basis
  $X_r^\Delta = (X_r, X_r)$ (degree $\deg r$) and $Y_r = (X_r, 0)$ (degree $\deg r - 1$,
  for $\deg r \ge 2$) of the joining group $G^\square$, with `Fin.last` equal to the
  central diagonal generator $X_{d-1}^\Delta$.
* `QuotientGroup.projL`, `QuotientGroup.projR`, `QuotientGroup.IsCoordLattice.join`,
  `QuotientGroup.joinLift`: exact group homomorphisms $G^\square \to G$, preserving
  $\mathbb{Z}^d$, proving exact lattice closure `IsCoordLattice (cJoin ...)` without
  rescaling, and lifting pairs agreeing on degree-$1$ coordinates into $G^\square$.
* `QuotientGroup.degProfile_joinQuot_lt`: passing to $G^\square / Z^\Delta$ via Reduction 1
  strictly decreases the lexicographic degree profile `degProfile`.
-/

@[expose] public section

open AddCircle Filter MeasureTheory Metric Set Topology
open scoped Real ENNReal Topology

namespace QuotientGroup

/-! ### Section 1: Ordered Basis and Coordinate Malcev Structure of $G^\square$ -/

/-- Basis index type for the Furstenberg joining $G^\square$: `Sum.inl r` represents
$X_r^\Delta = (X_r, X_r)$ and `Sum.inr ⟨r, hr⟩` represents $Y_r = (X_r, 0)$ for $\deg r \ge 2$. -/
abbrev JoinIdx {d : ℕ} (deg : Fin d → ℕ) :=
  Fin d ⊕ {r : Fin d // 2 ≤ deg r}

/-- Dimension of the central quotient $G^\square / Z^\Delta$: one less than $\dim G^\square$. -/
def joinQuotDim {d : ℕ} (deg : Fin d → ℕ) : ℕ :=
  d + ((Finset.univ.filter fun r : Fin d ↦ 2 ≤ deg r).card - 1)

/-- Degree assigned to each raw joining basis element. -/
def joinRawDeg {d : ℕ} (deg : Fin d → ℕ) : JoinIdx deg → ℕ
  | Sum.inl r => deg r
  | Sum.inr r => deg r.1 - 1

/-- Original coordinate in `Fin d` underlying a raw joining basis element. -/
def joinRawOrig {d : ℕ} {deg : Fin d → ℕ} : JoinIdx deg → Fin d
  | Sum.inl r => r
  | Sum.inr r => r.1

/-- Strictly increasing integer key ordering `JoinIdx deg` lexicographically by
`(joinRawDeg deg a, (joinRawOrig a).1, isDiag a)`. -/
def joinKey {d : ℕ} (deg : Fin d → ℕ) : JoinIdx deg → ℕ
  | Sum.inl r => deg r * (2 * d + 2) + 2 * r.1 + 1
  | Sum.inr r => (deg r.1 - 1) * (2 * d + 2) + 2 * r.1

@[simp] theorem joinRawDeg_inl {d : ℕ} (deg : Fin d → ℕ) (r : Fin d) :
    joinRawDeg deg (Sum.inl r) = deg r := rfl

@[simp] theorem joinRawDeg_inr {d : ℕ} (deg : Fin d → ℕ) (r : {r : Fin d // 2 ≤ deg r}) :
    joinRawDeg deg (Sum.inr r) = deg r.1 - 1 := rfl

@[simp] theorem joinRawOrig_inl {d : ℕ} {deg : Fin d → ℕ} (r : Fin d) :
    joinRawOrig (deg := deg) (Sum.inl r) = r := rfl

@[simp] theorem joinRawOrig_inr {d : ℕ} {deg : Fin d → ℕ} (r : {r : Fin d // 2 ≤ deg r}) :
    joinRawOrig (deg := deg) (Sum.inr r) = r.1 := rfl

theorem joinKey_injective {d : ℕ} (deg : Fin d → ℕ) : Function.Injective (joinKey deg) := by
  intro a b hab
  cases a with
  | inl r₁ =>
    cases b with
    | inl r₂ =>
      simp only [joinKey] at hab
      have h1 : r₁.1 < d := r₁.2
      have h2 : r₂.1 < d := r₂.2
      have hrem : (2 * r₁.1 + 1) % (2 * d + 2) = (2 * r₂.1 + 1) % (2 * d + 2) := by
        have := congrArg (· % (2 * d + 2)) hab
        simpa [Nat.mul_add_mod, add_assoc] using this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hrem
      exact congrArg Sum.inl (Fin.ext (by omega))
    | inr r₂ =>
      simp only [joinKey] at hab
      have h2d (k : ℕ) : (k * (2 * d + 2)) % 2 = 0 := by
        rw [show 2 * d + 2 = 2 * (d + 1) by omega, ← mul_assoc, mul_comm k 2, mul_assoc]; omega
      have h1 := h2d (deg r₁)
      have h2 := h2d (deg r₂.1 - 1)
      omega
  | inr r₁ =>
    cases b with
    | inl r₂ =>
      simp only [joinKey] at hab
      have h2d (k : ℕ) : (k * (2 * d + 2)) % 2 = 0 := by
        rw [show 2 * d + 2 = 2 * (d + 1) by omega, ← mul_assoc, mul_comm k 2, mul_assoc]; omega
      have h1 := h2d (deg r₁.1 - 1)
      have h2 := h2d (deg r₂)
      omega
    | inr r₂ =>
      simp only [joinKey] at hab
      have h1 : r₁.1.1 < d := r₁.1.2
      have h2 : r₂.1.1 < d := r₂.1.2
      have hrem : (2 * r₁.1.1) % (2 * d + 2) = (2 * r₂.1.1) % (2 * d + 2) := by
        have := congrArg (· % (2 * d + 2)) hab
        simpa [Nat.mul_add_mod] using this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hrem
      exact congrArg Sum.inr (Subtype.ext (Fin.ext (by omega)))

theorem joinRawDeg_le_of_joinKey_le {d : ℕ} {deg : Fin d → ℕ} {a b : JoinIdx deg}
    (h : joinKey deg a ≤ joinKey deg b) : joinRawDeg deg a ≤ joinRawDeg deg b := by
  have hb (x : JoinIdx deg) :
      joinRawDeg deg x * (2 * d + 2) ≤ joinKey deg x ∧
        joinKey deg x < (joinRawDeg deg x + 1) * (2 * d + 2) := by
    cases x with
    | inl r =>
      have := r.2
      simp only [joinRawDeg, joinKey]
      constructor <;> nlinarith
    | inr r =>
      have := r.1.2
      simp only [joinRawDeg, joinKey]
      constructor <;> nlinarith
  have ha := hb a
  have hbb := hb b
  by_contra hlt
  push Not at hlt
  have h1 : (joinRawDeg deg b + 1) * (2 * d + 2) ≤ joinRawDeg deg a * (2 * d + 2) :=
    Nat.mul_le_mul_right _ hlt
  omega

theorem joinKey_lt_of_joinRawDeg_lt {d : ℕ} {deg : Fin d → ℕ} {a b : JoinIdx deg}
    (h : joinRawDeg deg a < joinRawDeg deg b) : joinKey deg a < joinKey deg b := by
  have ha : joinKey deg a < (joinRawDeg deg a + 1) * (2 * d + 2) := by
    cases a with
    | inl r => have := r.2; simp only [joinRawDeg, joinKey]; nlinarith
    | inr r => have := r.1.2; simp only [joinRawDeg, joinKey]; nlinarith
  have hb : joinRawDeg deg b * (2 * d + 2) ≤ joinKey deg b := by
    cases b with
    | inl r => simp only [joinRawDeg, joinKey]; omega
    | inr r => simp only [joinRawDeg, joinKey]; omega
  have h1 : (joinRawDeg deg a + 1) * (2 * d + 2) ≤ joinRawDeg deg b * (2 * d + 2) :=
    Nat.mul_le_mul_right _ h
  omega

theorem card_joinIdx_eq {d : ℕ} {deg : Fin d → ℕ} (h2 : ∃ r : Fin d, 2 ≤ deg r) :
    Fintype.card (JoinIdx deg) = joinQuotDim deg + 1 := by
  have hpos : 1 ≤ (Finset.univ.filter fun r : Fin d ↦ 2 ≤ deg r).card := by
    obtain ⟨r, hr⟩ := h2
    exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype, joinQuotDim]
  omega

/-- Key-ordered bijection `Fin (joinQuotDim deg + 1) ≃ JoinIdx deg`. -/
noncomputable def joinEquiv {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r) :
    Fin (joinQuotDim deg + 1) ≃ JoinIdx deg :=
  let s : Finset ℕ := Finset.univ.image (joinKey deg)
  have hcard : s.card = joinQuotDim deg + 1 := by
    rw [Finset.card_image_of_injective _ (joinKey_injective deg), Finset.card_univ,
      card_joinIdx_eq h2]
  let e1 : Fin (joinQuotDim deg + 1) ≃ s := (s.orderIsoOfFin hcard).toEquiv
  let e2 : JoinIdx deg ≃ s :=
    (Equiv.ofInjective (joinKey deg) (joinKey_injective deg)).trans
      (Equiv.subtypeEquivRight fun x ↦ by simp [s])
  e1.trans e2.symm

theorem joinKey_joinEquiv_le_iff {d : ℕ} {deg : Fin d → ℕ} (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (a b : Fin (joinQuotDim deg + 1)) :
    joinKey deg (joinEquiv deg h2 a) ≤ joinKey deg (joinEquiv deg h2 b) ↔ a ≤ b := by
  let s : Finset ℕ := Finset.univ.image (joinKey deg)
  have hcard : s.card = joinQuotDim deg + 1 := by
    rw [Finset.card_image_of_injective _ (joinKey_injective deg), Finset.card_univ,
      card_joinIdx_eq h2]
  have hval (x : Fin (joinQuotDim deg + 1)) :
      joinKey deg (joinEquiv deg h2 x) = (s.orderIsoOfFin hcard x).1 := by
    let e2 : JoinIdx deg ≃ s :=
      (Equiv.ofInjective (joinKey deg) (joinKey_injective deg)).trans
        (Equiv.subtypeEquivRight fun y ↦ by simp [s])
    have h2v (y : JoinIdx deg) : (e2 y).1 = joinKey deg y := rfl
    have heq := e2.apply_symm_apply (s.orderIsoOfFin hcard x)
    calc joinKey deg (joinEquiv deg h2 x)
      _ = (e2 (e2.symm (s.orderIsoOfFin hcard x))).1 := (h2v _).symm
      _ = (s.orderIsoOfFin hcard x).1 := by rw [heq]
  rw [hval a, hval b]
  exact (s.orderIsoOfFin hcard).le_iff_le

theorem joinKey_joinEquiv_lt_iff {d : ℕ} {deg : Fin d → ℕ} (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (a b : Fin (joinQuotDim deg + 1)) :
    joinKey deg (joinEquiv deg h2 a) < joinKey deg (joinEquiv deg h2 b) ↔ a < b := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, joinKey_joinEquiv_le_iff, joinKey_joinEquiv_le_iff]

/-- Raw Lie-bracket structure constants on `JoinIdx deg`. -/
def joinRawStruct {d : ℕ} (deg : Fin d → ℕ) (c : Fin d → Fin d → Fin d → ℝ)
    (a b k : JoinIdx deg) : ℝ :=
  match a, b, k with
  | Sum.inl i, Sum.inl j, Sum.inl r => c i j r
  | Sum.inl i, Sum.inr j, Sum.inr r => c i j.1 r.1
  | Sum.inr i, Sum.inl j, Sum.inr r => c i.1 j r.1
  | Sum.inr i, Sum.inr j, Sum.inr r => c i.1 j.1 r.1
  | _, _, _ => 0

theorem joinRawStruct_def {d : ℕ} (deg : Fin d → ℕ) (c : Fin d → Fin d → Fin d → ℝ)
    (a b k : JoinIdx deg) :
    joinRawStruct deg c a b k =
      match a, b, k with
      | Sum.inl i, Sum.inl j, Sum.inl r => c i j r
      | Sum.inl i, Sum.inr j, Sum.inr r => c i j.1 r.1
      | Sum.inr i, Sum.inl j, Sum.inr r => c i.1 j r.1
      | Sum.inr i, Sum.inr j, Sum.inr r => c i.1 j.1 r.1
      | _, _, _ => 0 := rfl

/-- Ordered Lie-bracket structure constants on $G^\square$. -/
noncomputable def cJoin {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (c : Fin d → Fin d → Fin d → ℝ) :
    Fin (joinQuotDim deg + 1) → Fin (joinQuotDim deg + 1) → Fin (joinQuotDim deg + 1) → ℝ :=
  fun a b k ↦ joinRawStruct deg c (joinEquiv deg h2 a) (joinEquiv deg h2 b) (joinEquiv deg h2 k)

/-- Ordered coordinate degrees on $G^\square$. -/
noncomputable def degJoin {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r) :
    Fin (joinQuotDim deg + 1) → ℕ :=
  fun a ↦ joinRawDeg deg (joinEquiv deg h2 a)

@[simp] theorem cJoin_apply {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (c : Fin d → Fin d → Fin d → ℝ) (a b k : Fin (joinQuotDim deg + 1)) :
    cJoin deg h2 c a b k =
      joinRawStruct deg c (joinEquiv deg h2 a) (joinEquiv deg h2 b) (joinEquiv deg h2 k) :=
  rfl

@[simp] theorem degJoin_apply {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (a : Fin (joinQuotDim deg + 1)) :
    degJoin deg h2 a = joinRawDeg deg (joinEquiv deg h2 a) :=
  rfl

theorem joinEquiv_last_eq {d : ℕ} {deg : Fin d → ℕ} (hmono : Monotone deg)
    {r_last : Fin d} (hlast : ∀ r : Fin d, r ≤ r_last) (h2 : ∃ r : Fin d, 2 ≤ deg r) :
    joinEquiv deg h2 (Fin.last (joinQuotDim deg)) = Sum.inl r_last := by
  let a_top := (joinEquiv deg h2).symm (Sum.inl r_last)
  have hle : a_top ≤ Fin.last (joinQuotDim deg) := Fin.le_last a_top
  have hge : Fin.last (joinQuotDim deg) ≤ a_top := by
    rw [← joinKey_joinEquiv_le_iff h2]
    simp only [a_top, Equiv.apply_symm_apply]
    cases hq : joinEquiv deg h2 (Fin.last (joinQuotDim deg)) with
    | inl r =>
      have hr : r ≤ r_last := hlast r
      have hd : deg r ≤ deg r_last := hmono hr
      simp only [joinKey]
      have h1 : deg r * (2 * d + 2) ≤ deg r_last * (2 * d + 2) := Nat.mul_le_mul_right _ hd
      have h2' : r.1 ≤ r_last.1 := hr
      omega
    | inr r =>
      have hr : r.1 ≤ r_last := hlast r.1
      have hd : deg r.1 ≤ deg r_last := hmono hr
      have hlt : joinRawDeg deg (Sum.inr r) < joinRawDeg deg (Sum.inl r_last) := by
        have := r.2; simp only [joinRawDeg]; omega
      exact le_of_lt (joinKey_lt_of_joinRawDeg_lt hlt)
  have ha : Fin.last (joinQuotDim deg) = a_top := le_antisymm hge hle
  rw [ha]
  exact (joinEquiv deg h2).apply_symm_apply _

theorem cJoin_graded {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) (a b k : Fin (joinQuotDim deg + 1))
    (hne : cJoin deg h2 c a b k ≠ 0) :
    degJoin deg h2 a + degJoin deg h2 b ≤ degJoin deg h2 k := by
  simp only [cJoin_apply, degJoin_apply] at hne ⊢
  cases ha : joinEquiv deg h2 a with
  | inl i =>
    cases hb : joinEquiv deg h2 b with
    | inl j =>
      cases hk : joinEquiv deg h2 k with
      | inl r =>
        rw [ha, hb, hk] at hne
        exact hc.graded i j r hne
      | inr r => rw [ha, hb, hk] at hne; exact absurd rfl hne
    | inr j =>
      cases hk : joinEquiv deg h2 k with
      | inl r => rw [ha, hb, hk] at hne; exact absurd rfl hne
      | inr r =>
        rw [ha, hb, hk] at hne
        have hgr := hc.graded i j.1 r.1 hne
        have := j.2; have := r.2; simp only [joinRawDeg]; omega
  | inr i =>
    cases hb : joinEquiv deg h2 b with
    | inl j =>
      cases hk : joinEquiv deg h2 k with
      | inl r => rw [ha, hb, hk] at hne; exact absurd rfl hne
      | inr r =>
        rw [ha, hb, hk] at hne
        have hgr := hc.graded i.1 j r.1 hne
        have := i.2; have := r.2; simp only [joinRawDeg]; omega
    | inr j =>
      cases hk : joinEquiv deg h2 k with
      | inl r => rw [ha, hb, hk] at hne; exact absurd rfl hne
      | inr r =>
        rw [ha, hb, hk] at hne
        have hgr := hc.graded i.1 j.1 r.1 hne
        have := i.2; have := j.2; have := r.2; simp only [joinRawDeg]; omega

theorem degJoin_bounds {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) (a : Fin (joinQuotDim deg + 1)) :
    1 ≤ degJoin deg h2 a ∧ degJoin deg h2 a ≤ s := by
  rw [degJoin_apply]
  cases h : joinEquiv deg h2 a with
  | inl r => exact hc.2.2.2.2.1 r
  | inr r =>
    have h1 := hc.2.2.2.2.1 r.1
    have h2r := r.2
    simp only [joinRawDeg]
    omega

theorem cJoin_strict {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) (a b k : Fin (joinQuotDim deg + 1))
    (hle : k ≤ max a b) : cJoin deg h2 c a b k = 0 := by
  by_contra hne
  have hgr := cJoin_graded hc h2 a b k hne
  have hda := (degJoin_bounds hc h2 a).1
  have hdb := (degJoin_bounds hc h2 b).1
  have hlt_a : a < k := by
    rw [← joinKey_joinEquiv_lt_iff h2]
    exact joinKey_lt_of_joinRawDeg_lt (by simp only [degJoin_apply] at hgr hdb; omega)
  have hlt_b : b < k := by
    rw [← joinKey_joinEquiv_lt_iff h2]
    exact joinKey_lt_of_joinRawDeg_lt (by simp only [degJoin_apply] at hgr hda; omega)
  rcases le_max_iff.mp hle with h | h
  · exact not_lt_of_ge h hlt_a
  · exact not_lt_of_ge h hlt_b

theorem cJoin_skew {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) (a b k : Fin (joinQuotDim deg + 1)) :
    cJoin deg h2 c a b k = -cJoin deg h2 c b a k := by
  simp only [cJoin_apply]
  cases joinEquiv deg h2 a <;> cases joinEquiv deg h2 b <;> cases joinEquiv deg h2 k <;>
    simp only [joinRawStruct]
  all_goals first | exact hc.skew _ _ _ | simp

/-! ### Section 2: Exact Projections `projL`, `projR`, Associativity, and Exact Lattice Closure -/

/-- Left Lie-algebra projection matrix $M_L : \mathfrak{g}^\square \to \mathfrak{g}$ sending
both $X_r^\Delta$ and $Y_r$ to $X_r$. -/
noncomputable def joinMatL {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r) :
    Fin d → Fin (joinQuotDim deg + 1) → ℝ :=
  fun r a ↦ if joinRawOrig (joinEquiv deg h2 a) = r then 1 else 0

/-- Right Lie-algebra projection matrix $M_R : \mathfrak{g}^\square \to \mathfrak{g}$ sending
$X_r^\Delta \mapsto X_r$ and $Y_r \mapsto 0$. -/
noncomputable def joinMatR {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r) :
    Fin d → Fin (joinQuotDim deg + 1) → ℝ :=
  fun r a ↦ if joinEquiv deg h2 a = Sum.inl r then 1 else 0

/-- Left linear Lie-algebra projection $\mathfrak{g}^\square \to \mathfrak{g}$. -/
noncomputable def linJoinL {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (u : Fin (joinQuotDim deg + 1) → A) (r : Fin d) : A :=
  ∑ a : Fin (joinQuotDim deg + 1), algebraMap ℝ A (joinMatL deg h2 r a) * u a

/-- Right linear Lie-algebra projection $\mathfrak{g}^\square \to \mathfrak{g}$. -/
noncomputable def linJoinR {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (u : Fin (joinQuotDim deg + 1) → A) (r : Fin d) : A :=
  ∑ a : Fin (joinQuotDim deg + 1), algebraMap ℝ A (joinMatR deg h2 r a) * u a

theorem linJoinR_apply {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (u : Fin (joinQuotDim deg + 1) → A) (r : Fin d) :
    linJoinR deg h2 u r = u ((joinEquiv deg h2).symm (Sum.inl r)) := by
  rw [linJoinR, Finset.sum_eq_single ((joinEquiv deg h2).symm (Sum.inl r))]
  · simp [joinMatR]
  · intro a _ ha
    have hne : joinEquiv deg h2 a ≠ Sum.inl r := by
      intro heq; exact ha ((joinEquiv deg h2).symm_apply_eq.mpr heq.symm).symm
    simp [joinMatR, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem linJoinL_apply {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (u : Fin (joinQuotDim deg + 1) → A) (r : Fin d) :
    linJoinL deg h2 u r =
      u ((joinEquiv deg h2).symm (Sum.inl r)) +
        if hr : 2 ≤ deg r then u ((joinEquiv deg h2).symm (Sum.inr ⟨r, hr⟩)) else 0 := by
  rw [linJoinL]
  let aL := (joinEquiv deg h2).symm (Sum.inl r)
  by_cases hr : 2 ≤ deg r
  · let aY := (joinEquiv deg h2).symm (Sum.inr ⟨r, hr⟩)
    have hne_LY : aL ≠ aY := by
      intro h
      have := congrArg (joinEquiv deg h2) h
      simp [aL, aY] at this
    have hsub : ({aL, aY} : Finset (Fin (joinQuotDim deg + 1))) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne_LY]
      simp [joinMatL, aL, aY, hr]
    · intro a _ ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      have hne : joinRawOrig (joinEquiv deg h2 a) ≠ r := by
        cases hq : joinEquiv deg h2 a with
        | inl r' =>
          intro heq
          have : r' = r := heq
          subst this
          exact ha.1 ((joinEquiv deg h2).symm_apply_eq.mpr hq.symm).symm
        | inr r' =>
          intro heq
          have hr' : r' = ⟨r, hr⟩ := Subtype.ext heq
          subst hr'
          exact ha.2 ((joinEquiv deg h2).symm_apply_eq.mpr hq.symm).symm
      simp [joinMatL, hne]
  · rw [Finset.sum_eq_single aL]
    · simp [joinMatL, aL, hr]
    · intro a _ ha
      have hne : joinRawOrig (joinEquiv deg h2 a) ≠ r := by
        cases hq : joinEquiv deg h2 a with
        | inl r' =>
          intro heq
          have : r' = r := heq
          subst this
          exact ha ((joinEquiv deg h2).symm_apply_eq.mpr hq.symm).symm
        | inr r' =>
          intro heq
          exact hr (heq ▸ r'.2)
      simp [joinMatL, hne]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem eq_of_linJoinL_linJoinR {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {deg : Fin d → ℕ} {h2 : ∃ r : Fin d, 2 ≤ deg r}
    {u v : Fin (joinQuotDim deg + 1) → A}
    (hL : linJoinL deg h2 u = linJoinL deg h2 v)
    (hR : linJoinR deg h2 u = linJoinR deg h2 v) :
    u = v := by
  funext a
  have h1 := (joinEquiv deg h2).symm_apply_apply a
  rw [← h1]
  cases hq : joinEquiv deg h2 a with
  | inl r =>
    have := congrFun hR r
    simpa only [linJoinR_apply] using this
  | inr r =>
    have hLr := congrFun hL r.1
    have hRr := congrFun hR r.1
    simp only [linJoinL_apply, linJoinR_apply, r.2, ↓reduceDIte] at hLr hRr
    rw [hRr] at hLr
    exact add_left_cancel hLr

private lemma joinMatL_hom {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) (a b : Fin (joinQuotDim deg + 1)) (r : Fin d) :
    ∑ k : Fin (joinQuotDim deg + 1), joinMatL deg h2 r k * cJoin deg h2 c a b k =
      ∑ p : Fin d, ∑ q : Fin d, c p q r * joinMatL deg h2 p a * joinMatL deg h2 q b := by
  have hR : ∑ p : Fin d, ∑ q : Fin d, c p q r * joinMatL deg h2 p a * joinMatL deg h2 q b =
      c (joinRawOrig (joinEquiv deg h2 a)) (joinRawOrig (joinEquiv deg h2 b)) r := by
    rw [Finset.sum_eq_single (joinRawOrig (joinEquiv deg h2 a))]
    · rw [Finset.sum_eq_single (joinRawOrig (joinEquiv deg h2 b))]
      · simp [joinMatL]
      · intro q _ hq; simp [joinMatL, Ne.symm hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p _ hp
      exact Finset.sum_eq_zero fun q _ ↦ by simp [joinMatL, Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR]
  have hL_eq : ∑ k : Fin (joinQuotDim deg + 1), joinMatL deg h2 r k * cJoin deg h2 c a b k =
      linJoinL deg h2 (fun k ↦ cJoin deg h2 c a b k) r := by
    simp only [linJoinL, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hL_eq, linJoinL_apply]
  simp only [cJoin_apply, Equiv.apply_symm_apply]
  cases ha : joinEquiv deg h2 a with
  | inl i =>
    cases hb : joinEquiv deg h2 b with
    | inl j => simp [joinRawStruct]
    | inr j =>
      by_cases hr : 2 ≤ deg r
      · simp [joinRawStruct, hr]
      · simp only [joinRawStruct, hr, ↓reduceDIte, zero_add]
        symm
        by_contra hne
        have hgr := hc.graded i j.1 r hne
        have := (hc.2.2.2.2.1 i).1; have := j.2; omega
  | inr i =>
    cases hb : joinEquiv deg h2 b with
    | inl j =>
      by_cases hr : 2 ≤ deg r
      · simp [joinRawStruct, hr]
      · simp only [joinRawStruct, hr, ↓reduceDIte, zero_add]
        symm
        by_contra hne
        have hgr := hc.graded i.1 j r hne
        have := (hc.2.2.2.2.1 j).1; have := i.2; omega
    | inr j =>
      by_cases hr : 2 ≤ deg r
      · simp [joinRawStruct, hr]
      · simp only [joinRawStruct, hr, ↓reduceDIte, zero_add]
        symm
        by_contra hne
        have hgr := hc.graded i.1 j.1 r hne
        have := i.2; have := j.2; omega

private lemma joinMatR_hom {d : ℕ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ}
    (h2 : ∃ r : Fin d, 2 ≤ deg r) (a b : Fin (joinQuotDim deg + 1)) (r : Fin d) :
    ∑ k : Fin (joinQuotDim deg + 1), joinMatR deg h2 r k * cJoin deg h2 c a b k =
      ∑ p : Fin d, ∑ q : Fin d, c p q r * joinMatR deg h2 p a * joinMatR deg h2 q b := by
  have hL_eq : ∑ k : Fin (joinQuotDim deg + 1), joinMatR deg h2 r k * cJoin deg h2 c a b k =
      linJoinR deg h2 (fun k ↦ cJoin deg h2 c a b k) r := by
    simp only [linJoinR, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hL_eq, linJoinR_apply]
  simp only [cJoin_apply, Equiv.apply_symm_apply]
  cases ha : joinEquiv deg h2 a with
  | inl i =>
    cases hb : joinEquiv deg h2 b with
    | inl j =>
      symm
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [joinMatR, ha, hb, joinRawStruct]
        · intro q _ hq; simp [joinMatR, hb, Ne.symm hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro p _ hp
        exact Finset.sum_eq_zero fun q _ ↦ by simp [joinMatR, ha, Ne.symm hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    | inr j =>
      simp only [joinRawStruct]
      symm
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      simp [joinMatR, hb]
  | inr i =>
    have h0 : joinRawStruct deg c (Sum.inr i) (joinEquiv deg h2 b) (Sum.inl r) = 0 := by
      cases joinEquiv deg h2 b <;> rfl
    rw [h0]
    symm
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    simp [joinMatR, ha]

theorem linJoinL_bchCoord {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) {A : Type*} [CommRing A] [Algebra ℝ A]
    (u v : Fin (joinQuotDim deg + 1) → A) :
    linJoinL deg h2 (bchCoord (cJoin deg h2 c) u v) =
      bchCoord c (linJoinL deg h2 u) (linJoinL deg h2 v) :=
  funext fun r ↦ bchCoord_linear_map (cJoin_strict hc h2) hc.strict (joinMatL deg h2)
    (joinMatL_hom hc h2) u v r

theorem linJoinR_bchCoord {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) {A : Type*} [CommRing A] [Algebra ℝ A]
    (u v : Fin (joinQuotDim deg + 1) → A) :
    linJoinR deg h2 (bchCoord (cJoin deg h2 c) u v) =
      bchCoord c (linJoinR deg h2 u) (linJoinR deg h2 v) :=
  funext fun r ↦ bchCoord_linear_map (cJoin_strict hc h2) hc.strict (joinMatR deg h2)
    (joinMatR_hom h2) u v r

theorem IsCoordMalcev.join {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) :
    IsCoordMalcev s (joinQuotDim deg + 1) (2 * Q) (degJoin deg h2) (cJoin deg h2 c) := by
  have hQ2 : 2 ≤ 2 * Q := by linarith [hc.2.2.1]
  have hdim_le : joinQuotDim deg + 1 ≤ 2 * d := by
    rw [← card_joinIdx_eq h2, Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype]
    have hle : (Finset.univ.filter fun r : Fin d ↦ 2 ≤ deg r).card ≤ d :=
      (Finset.card_filter_le _ _).trans (by simp)
    omega
  have hdimQ : ((joinQuotDim deg + 1 : ℕ) : ℝ) ≤ 2 * Q := by
    have h1 : ((joinQuotDim deg + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hdim_le
    linarith [hc.2.2.2.1]
  refine ⟨hc.1, Nat.succ_pos _, hQ2, hdimQ, degJoin_bounds hc h2, ?_,
    cJoin_strict hc h2, cJoin_skew hc h2, cJoin_graded hc h2, ?_, ?_⟩
  · intro a b hab
    exact joinRawDeg_le_of_joinKey_le ((joinKey_joinEquiv_le_iff h2 a b).mpr hab)
  · intro a b k
    have hq0 : ∃ q : ℚ, (0 : ℝ) = (q : ℝ) ∧ |(q.num : ℝ)| ≤ 2 * Q ∧ (q.den : ℝ) ≤ 2 * Q :=
      ⟨0, by simp, by simp; linarith, by simp; linarith⟩
    have hqc (i j r : Fin d) :
        ∃ q : ℚ, c i j r = (q : ℝ) ∧ |(q.num : ℝ)| ≤ 2 * Q ∧ (q.den : ℝ) ≤ 2 * Q := by
      obtain ⟨q, hq, hn, hd'⟩ := hc.2.2.2.2.2.2.2.2.2.1 i j r
      exact ⟨q, hq, by linarith, by linarith⟩
    simp only [cJoin_apply]
    cases joinEquiv deg h2 a <;> cases joinEquiv deg h2 b <;> cases joinEquiv deg h2 k <;>
      simp only [joinRawStruct]
    all_goals first | exact hqc _ _ _ | exact hq0
  · intro u v w
    apply eq_of_linJoinL_linJoinR (h2 := h2)
    · simp only [linJoinL_bchCoord hc h2, hc.bchCoord_assoc_real]
    · simp only [linJoinR_bchCoord hc h2, hc.bchCoord_assoc_real]

/-- Left group projection $\Phi_L : G^\square \to G$ in second-kind Malcev coordinates. -/
noncomputable def projL {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (c : Fin d → Fin d → Fin d → ℝ) (w : Fin (joinQuotDim deg + 1) → ℝ) : Fin d → ℝ :=
  expToMalcev c (linJoinL deg h2 (malcevToExp (cJoin deg h2 c) w))

theorem projL_def {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (c : Fin d → Fin d → Fin d → ℝ) (w : Fin (joinQuotDim deg + 1) → ℝ) :
    projL deg h2 c w = expToMalcev c (linJoinL deg h2 (malcevToExp (cJoin deg h2 c) w)) := rfl

/-- Right group projection $\Phi_R : G^\square \to G$ in second-kind Malcev coordinates. -/
noncomputable def projR {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (c : Fin d → Fin d → Fin d → ℝ) (w : Fin (joinQuotDim deg + 1) → ℝ) : Fin d → ℝ :=
  expToMalcev c (linJoinR deg h2 (malcevToExp (cJoin deg h2 c) w))

theorem projR_def {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (c : Fin d → Fin d → Fin d → ℝ) (w : Fin (joinQuotDim deg + 1) → ℝ) :
    projR deg h2 c w = expToMalcev c (linJoinR deg h2 (malcevToExp (cJoin deg h2 c) w)) := rfl

theorem projL_malcevMul {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) (u v : Fin (joinQuotDim deg + 1) → ℝ) :
    projL deg h2 c (malcevMul (cJoin deg h2 c) u v) =
      malcevMul c (projL deg h2 c u) (projL deg h2 c v) := by
  simp only [projL, malcevMul_def, malcevToExp_expToMalcev (cJoin_strict hc h2),
    malcevToExp_expToMalcev hc.strict, linJoinL_bchCoord hc h2]

theorem projR_malcevMul {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) (u v : Fin (joinQuotDim deg + 1) → ℝ) :
    projR deg h2 c (malcevMul (cJoin deg h2 c) u v) =
      malcevMul c (projR deg h2 c u) (projR deg h2 c v) := by
  simp only [projR, malcevMul_def, malcevToExp_expToMalcev (cJoin_strict hc h2),
    malcevToExp_expToMalcev hc.strict, linJoinR_bchCoord hc h2]

theorem projL_malcevInv {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) (u : Fin (joinQuotDim deg + 1) → ℝ) :
    projL deg h2 c (malcevInv (cJoin deg h2 c) u) = malcevInv c (projL deg h2 c u) := by
  simp only [projL, malcevInv_def, malcevToExp_expToMalcev (cJoin_strict hc h2),
    malcevToExp_expToMalcev hc.strict]
  congr 1
  funext r
  simp only [linJoinL, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem projR_malcevInv {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) (u : Fin (joinQuotDim deg + 1) → ℝ) :
    projR deg h2 c (malcevInv (cJoin deg h2 c) u) = malcevInv c (projR deg h2 c u) := by
  simp only [projR, malcevInv_def, malcevToExp_expToMalcev (cJoin_strict hc h2),
    malcevToExp_expToMalcev hc.strict]
  congr 1
  funext r
  simp only [linJoinR, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem projL_zero {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) :
    projL deg h2 c 0 = 0 := by
  rw [projL, malcevToExp_zero (cJoin_strict hc h2)]
  have h0 : linJoinL deg h2 (0 : Fin (joinQuotDim deg + 1) → ℝ) = 0 := by
    funext r; simp [linJoinL]
  rw [h0, expToMalcev_zero hc.strict]

theorem projR_zero {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) :
    projR deg h2 c 0 = 0 := by
  rw [projR, malcevToExp_zero (cJoin_strict hc h2)]
  have h0 : linJoinR deg h2 (0 : Fin (joinQuotDim deg + 1) → ℝ) = 0 := by
    funext r; simp [linJoinR]
  rw [h0, expToMalcev_zero hc.strict]

theorem projL_single {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) (a : Fin (joinQuotDim deg + 1)) (t : ℝ) :
    projL deg h2 c (Pi.single a t) = Pi.single (joinRawOrig (joinEquiv deg h2 a)) t := by
  rw [projL, malcevToExp_single (cJoin_strict hc h2) (cJoin_skew hc h2)]
  have hlin : linJoinL deg h2 (Pi.single a t) = Pi.single (joinRawOrig (joinEquiv deg h2 a)) t := by
    funext r
    rw [linJoinL, Finset.sum_eq_single a]
    · by_cases hr : joinRawOrig (joinEquiv deg h2 a) = r
      · subst hr; simp [joinMatL]
      · simp [joinMatL, hr]
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlin, expToMalcev_single hc.strict hc.skew]

theorem projR_single {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) (a : Fin (joinQuotDim deg + 1)) (t : ℝ) :
    projR deg h2 c (Pi.single a t) =
      match joinEquiv deg h2 a with
      | Sum.inl r => Pi.single r t
      | Sum.inr _ => 0 := by
  rw [projR, malcevToExp_single (cJoin_strict hc h2) (cJoin_skew hc h2)]
  have hlin : linJoinR deg h2 (Pi.single a t) =
      match joinEquiv deg h2 a with
      | Sum.inl r => Pi.single r t
      | Sum.inr _ => 0 := by
    funext r
    rw [linJoinR, Finset.sum_eq_single a]
    · cases hq : joinEquiv deg h2 a with
      | inl r' =>
        by_cases hr : r' = r
        · subst hr; simp [joinMatR, hq]
        · simp [joinMatR, hq, hr]
      | inr r' => simp [joinMatR, hq]
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlin]
  cases joinEquiv deg h2 a with
  | inl r => exact expToMalcev_single hc.strict hc.skew r t
  | inr _ => exact expToMalcev_zero hc.strict

private lemma malcevToExp_eq_bch_single_update {d : ℕ}
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r)
    (hassoc : ∀ x y z : Fin d → ℝ,
      bchCoord c (bchCoord c x y) z = bchCoord c x (bchCoord c y z))
    {w : Fin d → ℝ} {a : Fin d} (hw : ∀ b : Fin d, b < a → w b = 0) :
    malcevToExp c w =
      bchCoord c (Pi.single a (w a)) (malcevToExp c (Function.update w a 0)) := by
  have haux : ∀ m ≤ d, m > a.1 →
      malcevToExpAux c w m =
        bchCoord c (Pi.single a (w a)) (malcevToExpAux c (Function.update w a 0) m) := by
    intro m
    induction m with
    | zero => intro _ hgt; omega
    | succ m ih =>
      intro hm hgt
      have hmlt : m < d := hm
      rw [malcevToExpAux_succ, malcevToExpAux_succ]
      simp only [hmlt, ↓reduceDIte]
      by_cases heq : m = a.1
      · have hfin : (⟨m, hmlt⟩ : Fin d) = a := Fin.ext heq
        rw [hfin, Function.update_self, Pi.single_zero, bchCoord_zero_right hstrict]
        have hz1 : malcevToExpAux c w m = 0 := by
          have h0 := malcevToExpAux_congr_lt c (t₁ := w) (t₂ := 0) (m := m) fun i hi ↦
            hw i (by change i.1 < a.1; omega)
          rw [h0]
          have : ∀ k, malcevToExpAux c (0 : Fin d → ℝ) k = 0 := fun k ↦ by
            induction k with
            | zero => rfl
            | succ k ihk =>
              rw [malcevToExpAux_succ]
              split_ifs
              · simp [ihk, bchCoord_zero_right hstrict]
              · exact ihk
          exact this m
        have hz2 : malcevToExpAux c (Function.update w a 0) m = 0 := by
          have h0 := malcevToExpAux_congr_lt c (t₁ := Function.update w a 0) (t₂ := 0) (m := m)
            fun i hi ↦ by
              rw [Function.update_of_ne (Fin.ne_of_lt (by change i.1 < a.1; omega))]
              exact hw i (by change i.1 < a.1; omega)
          rw [h0]
          have : ∀ k, malcevToExpAux c (0 : Fin d → ℝ) k = 0 := fun k ↦ by
            induction k with
            | zero => rfl
            | succ k ihk =>
              rw [malcevToExpAux_succ]
              split_ifs
              · simp [ihk, bchCoord_zero_right hstrict]
              · exact ihk
          exact this m
        rw [hz1, hz2, bchCoord_zero_left hstrict hskew, bchCoord_zero_right hstrict]
      · have hgt' : m > a.1 := by omega
        have hne : (⟨m, hmlt⟩ : Fin d) ≠ a := fun h ↦ heq (congrArg Fin.val h)
        rw [ih (Nat.le_of_lt hmlt) hgt', Function.update_of_ne hne, hassoc]
  exact haux d le_rfl a.2

private lemma malcevMul_single_update {d : ℕ}
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r)
    (hassoc : ∀ x y z : Fin d → ℝ,
      bchCoord c (bchCoord c x y) z = bchCoord c x (bchCoord c y z))
    {w : Fin d → ℝ} {a : Fin d} (hw : ∀ b : Fin d, b < a → w b = 0) :
    malcevMul c (Pi.single a (w a)) (Function.update w a 0) = w := by
  rw [malcevMul_def, malcevToExp_single hstrict hskew,
    ← malcevToExp_eq_bch_single_update hstrict hskew hassoc hw,
    expToMalcev_malcevToExp hstrict]

theorem exists_int_projL {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hlat : IsCoordLattice c) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (w : Fin (joinQuotDim deg + 1) → ℤ) :
    ∃ z : Fin d → ℤ, projL deg h2 c (fun a ↦ (w a : ℝ)) = fun r ↦ (z r : ℝ) := by
  have hcJ := hc.join h2
  have haux : ∀ m ≤ joinQuotDim deg + 1,
      ∃ z : Fin d → ℤ,
        expToMalcev c (linJoinL deg h2 (malcevToExpAux (cJoin deg h2 c)
          (fun a ↦ (w a : ℝ)) m)) = fun r ↦ (z r : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨0, ?_⟩
      have h0 : linJoinL deg h2 (0 : Fin (joinQuotDim deg + 1) → ℝ) = 0 := by
        funext r; simp [linJoinL]
      change expToMalcev c (linJoinL deg h2 0) = _
      rw [h0, expToMalcev_zero hc.strict]; funext r; simp
    | succ m ih =>
      intro hm
      have hmlt : m < joinQuotDim deg + 1 := hm
      obtain ⟨z₁, hz₁⟩ := ih (Nat.le_of_lt hmlt)
      let a : Fin (joinQuotDim deg + 1) := ⟨m, hmlt⟩
      let r₀ : Fin d := joinRawOrig (joinEquiv deg h2 a)
      let z₂ : Fin d → ℤ := Pi.single r₀ (w a)
      obtain ⟨z, hz⟩ := hlat.exists_mul z₁ z₂
      refine ⟨z, ?_⟩
      rw [malcevToExpAux_succ]
      simp only [hmlt, ↓reduceDIte]
      rw [linJoinL_bchCoord hc h2]
      have hz₁' : linJoinL deg h2 (malcevToExpAux (cJoin deg h2 c) (fun i ↦ (w i : ℝ)) m) =
          malcevToExp c (fun r ↦ (z₁ r : ℝ)) := by
        rw [← hz₁, malcevToExp_expToMalcev hc.strict]
      have hz₂' : linJoinL deg h2 (Pi.single a (w a : ℝ)) =
          malcevToExp c (fun r ↦ (z₂ r : ℝ)) := by
        have hsing : (fun r : Fin d ↦ (z₂ r : ℝ)) = Pi.single r₀ (w a : ℝ) := by
          funext r
          by_cases hr : r = r₀
          · subst hr; simp [z₂]
          · simp [z₂, Pi.single_eq_of_ne hr]
        rw [hsing, ← projL_single hc h2 a (w a : ℝ), projL,
          malcevToExp_expToMalcev hc.strict,
          malcevToExp_single hcJ.strict hcJ.skew]
      rw [hz₁', hz₂', ← malcevMul_def, hz]
  exact haux (joinQuotDim deg + 1) le_rfl

theorem exists_int_projR {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hlat : IsCoordLattice c) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (w : Fin (joinQuotDim deg + 1) → ℤ) :
    ∃ z : Fin d → ℤ, projR deg h2 c (fun a ↦ (w a : ℝ)) = fun r ↦ (z r : ℝ) := by
  have hcJ := hc.join h2
  have haux : ∀ m ≤ joinQuotDim deg + 1,
      ∃ z : Fin d → ℤ,
        expToMalcev c (linJoinR deg h2 (malcevToExpAux (cJoin deg h2 c)
          (fun a ↦ (w a : ℝ)) m)) = fun r ↦ (z r : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨0, ?_⟩
      have h0 : linJoinR deg h2 (0 : Fin (joinQuotDim deg + 1) → ℝ) = 0 := by
        funext r; simp [linJoinR]
      change expToMalcev c (linJoinR deg h2 0) = _
      rw [h0, expToMalcev_zero hc.strict]; funext r; simp
    | succ m ih =>
      intro hm
      have hmlt : m < joinQuotDim deg + 1 := hm
      obtain ⟨z₁, hz₁⟩ := ih (Nat.le_of_lt hmlt)
      let a : Fin (joinQuotDim deg + 1) := ⟨m, hmlt⟩
      let z₂ : Fin d → ℤ := match joinEquiv deg h2 a with
        | Sum.inl r₀ => Pi.single r₀ (w a)
        | Sum.inr _ => 0
      obtain ⟨z, hz⟩ := hlat.exists_mul z₁ z₂
      refine ⟨z, ?_⟩
      rw [malcevToExpAux_succ]
      simp only [hmlt, ↓reduceDIte]
      rw [linJoinR_bchCoord hc h2]
      have hz₁' : linJoinR deg h2 (malcevToExpAux (cJoin deg h2 c) (fun i ↦ (w i : ℝ)) m) =
          malcevToExp c (fun r ↦ (z₁ r : ℝ)) := by
        rw [← hz₁, malcevToExp_expToMalcev hc.strict]
      have hz₂' : linJoinR deg h2 (Pi.single a (w a : ℝ)) =
          malcevToExp c (fun r ↦ (z₂ r : ℝ)) := by
        have hsing : (fun r : Fin d ↦ (z₂ r : ℝ)) = projR deg h2 c (Pi.single a (w a : ℝ)) := by
          rw [projR_single hc h2 a (w a : ℝ)]
          dsimp only [z₂]
          cases joinEquiv deg h2 a with
          | inl r₀ =>
            funext r
            by_cases hr : r = r₀
            · subst hr; simp
            · simp [Pi.single_eq_of_ne hr]
          | inr _ => funext r; simp
        rw [hsing, projR, malcevToExp_expToMalcev hc.strict,
          malcevToExp_single hcJ.strict hcJ.skew]
      rw [hz₁', hz₂', ← malcevMul_def, hz]
  exact haux (joinQuotDim deg + 1) le_rfl

theorem exists_int_of_projL_projR_int {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hlat : IsCoordLattice c) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    {w : Fin (joinQuotDim deg + 1) → ℝ}
    (hL : ∃ zL : Fin d → ℤ, projL deg h2 c w = fun r ↦ (zL r : ℝ))
    (hR : ∃ zR : Fin d → ℤ, projR deg h2 c w = fun r ↦ (zR r : ℝ)) :
    ∀ a : Fin (joinQuotDim deg + 1), ∃ z : ℤ, w a = (z : ℝ) := by
  have hcJ := hc.join h2
  have hmono : Monotone deg := hc.2.2.2.2.2.1
  have hstep : ∀ k : ℕ, ∀ w' : Fin (joinQuotDim deg + 1) → ℝ,
      (∀ b : Fin (joinQuotDim deg + 1), b.1 < k → w' b = 0) →
      (∃ zL : Fin d → ℤ, projL deg h2 c w' = fun r ↦ (zL r : ℝ)) →
      (∃ zR : Fin d → ℤ, projR deg h2 c w' = fun r ↦ (zR r : ℝ)) →
      ∀ a : Fin (joinQuotDim deg + 1), k ≤ a.1 → ∃ z : ℤ, w' a = (z : ℝ) := by
    intro k
    induction hrem : (joinQuotDim deg + 1) - k generalizing k with
    | zero =>
      intro w' _ _ _ a ha; omega
    | succ rem ih =>
      intro w' hw' hL' hR' a ha
      have hklt : k < joinQuotDim deg + 1 := by omega
      let a₀ : Fin (joinQuotDim deg + 1) := ⟨k, hklt⟩
      let w_next : Fin (joinQuotDim deg + 1) → ℝ := Function.update w' a₀ 0
      have hdecomp : w' = malcevMul (cJoin deg h2 c) (Pi.single a₀ (w' a₀)) w_next :=
        (malcevMul_single_update hcJ.strict hcJ.skew hcJ.bchCoord_assoc_real
          (fun b hb ↦ hw' b hb)).symm
      have hw_next_zero : ∀ b : Fin (joinQuotDim deg + 1), b ≤ a₀ → w_next b = 0 := by
        intro b hb
        by_cases hba : b = a₀
        · subst hba; simp [w_next]
        · simp only [w_next, Function.update_of_ne hba]
          exact hw' b (lt_of_le_of_ne hb (fun h ↦ hba (Fin.ext h)))
      have hu_next_zero : ∀ b : Fin (joinQuotDim deg + 1), b ≤ a₀ →
          malcevToExp (cJoin deg h2 c) w_next b = 0 := by
        intro b hb
        rw [malcevToExp_congr_le hcJ.strict (t₁ := w_next) (t₂ := 0)
          (fun j hj ↦ hw_next_zero j (hj.trans hb)), malcevToExp_zero hcJ.strict]
        rfl
      have hwa₀ : ∃ z₀ : ℤ, w' a₀ = (z₀ : ℝ) := by
        cases hq : joinEquiv deg h2 a₀ with
        | inl r =>
          obtain ⟨zR, hzR⟩ := hR'
          refine ⟨zR r, ?_⟩
          have hlinR_zero : ∀ i : Fin d, i ≤ r →
              linJoinR deg h2 (malcevToExp (cJoin deg h2 c) w_next) i = 0 := by
            intro i hi
            rw [linJoinR_apply]
            refine hu_next_zero _ ?_
            rw [← joinKey_joinEquiv_le_iff h2, Equiv.apply_symm_apply, hq]
            have hdi : deg i ≤ deg r := hmono hi
            have hi' : i.1 ≤ r.1 := hi
            simp only [joinKey]
            have hmul : deg i * (2 * d + 2) ≤ deg r * (2 * d + 2) := Nat.mul_le_mul_right _ hdi
            omega
          have hprojR_zero : ∀ i : Fin d, i ≤ r → projR deg h2 c w_next i = 0 := by
            intro i hi
            rw [projR, expToMalcev_congr_le c (x₂ := 0)
              (fun j hj ↦ hlinR_zero j (hj.trans hi)), expToMalcev_zero hc.strict]
            rfl
          have hR_eq : projR deg h2 c w' r = w' a₀ := by
            nth_rw 1 [hdecomp]
            rw [projR_malcevMul hc h2, projR_single hc h2, hq]
            dsimp only
            rw [malcevMul_eq_add_rem hc.strict, Pi.single_eq_same, hprojR_zero r le_rfl, add_zero]
            have hrem0 : malcevMul c (truncFin r (Pi.single r (w' a₀)))
                (truncFin r (projR deg h2 c w_next)) r = 0 := by
              rw [malcevMul_congr_le hc.strict (t₂ := 0) (u₂ := 0)
                (fun i hi ↦ by
                  by_cases hilt : i.1 < r.1
                  · rw [truncFin_apply_of_lt hilt, Pi.single_eq_of_ne (Fin.ne_of_lt hilt)]; rfl
                  · rw [truncFin_apply_of_le (not_lt.mp hilt)]; rfl)
                (fun i hi ↦ by
                  by_cases hilt : i.1 < r.1
                  · rw [truncFin_apply_of_lt hilt, hprojR_zero i hi]; rfl
                  · rw [truncFin_apply_of_le (not_lt.mp hilt)]; rfl),
                malcevMul_zero_right hc.strict]
              rfl
            rw [hrem0, add_zero]
          rw [← hR_eq, hzR]
        | inr r =>
          obtain ⟨zL, hzL⟩ := hL'
          obtain ⟨zR, hzR⟩ := hR'
          obtain ⟨zR_inv, hzR_inv⟩ := hlat.exists_inv zR
          obtain ⟨zΔ, hzΔ⟩ := hlat.exists_mul zL zR_inv
          refine ⟨zΔ r.1, ?_⟩
          have hlin_eq : ∀ i : Fin d, i ≤ r.1 →
              linJoinL deg h2 (malcevToExp (cJoin deg h2 c) w_next) i =
                linJoinR deg h2 (malcevToExp (cJoin deg h2 c) w_next) i := by
            intro i hi
            rw [linJoinL_apply, linJoinR_apply]
            by_cases h2i : 2 ≤ deg i
            · simp only [h2i, ↓reduceDIte]
              have h0 : malcevToExp (cJoin deg h2 c) w_next
                  ((joinEquiv deg h2).symm (Sum.inr ⟨i, h2i⟩)) = 0 := by
                refine hu_next_zero _ ?_
                rw [← joinKey_joinEquiv_le_iff h2, Equiv.apply_symm_apply, hq]
                have hdi : deg i ≤ deg r.1 := hmono hi
                have hi' : i.1 ≤ r.1.1 := hi
                have := r.2
                simp only [joinKey]
                have hmul : (deg i - 1) * (2 * d + 2) ≤ (deg r.1 - 1) * (2 * d + 2) :=
                  Nat.mul_le_mul_right _ (by omega)
                omega
              rw [h0, add_zero]
            · simp only [h2i, ↓reduceDIte, add_zero]
          have hΔ_next_zero : ∀ i : Fin d, i ≤ r.1 →
              malcevMul c (projL deg h2 c w_next) (malcevInv c (projR deg h2 c w_next)) i = 0 := by
            intro i hi
            rw [malcevMul_def, malcevInv_def, projL, projR,
              malcevToExp_expToMalcev hc.strict, malcevToExp_expToMalcev hc.strict,
              malcevToExp_expToMalcev hc.strict]
            have hbch0 : ∀ j : Fin d, j ≤ i →
                bchCoord c (linJoinL deg h2 (malcevToExp (cJoin deg h2 c) w_next))
                  (-linJoinR deg h2 (malcevToExp (cJoin deg h2 c) w_next)) j = 0 := by
              intro j hj
              rw [bchCoord_congr_le hc.strict
                (x₂ := linJoinR deg h2 (malcevToExp (cJoin deg h2 c) w_next))
                (y₂ := -linJoinR deg h2 (malcevToExp (cJoin deg h2 c) w_next))
                (fun l hl ↦ ⟨hlin_eq l (hl.trans (hj.trans hi)), rfl⟩),
                bchCoord_neg_right hc.strict hc.skew]
              rfl
            rw [expToMalcev_congr_le c (x₂ := 0) hbch0, expToMalcev_zero hc.strict]
            rfl
          have hΔ_eq : malcevMul c (projL deg h2 c w') (malcevInv c (projR deg h2 c w')) r.1 =
              w' a₀ := by
            have hL_dec : projL deg h2 c w' =
                malcevMul c (Pi.single r.1 (w' a₀)) (projL deg h2 c w_next) := by
              nth_rw 1 [hdecomp]
              rw [projL_malcevMul hc h2, projL_single hc h2, hq]; rfl
            have hR_dec : projR deg h2 c w' = projR deg h2 c w_next := by
              rw [hdecomp, projR_malcevMul hc h2, projR_single hc h2, hq,
                malcevMul_zero_left hc.strict hc.skew]
            rw [hL_dec, hR_dec, hc.malcevMul_assoc_real, malcevMul_eq_add_rem hc.strict,
              Pi.single_eq_same, hΔ_next_zero r.1 le_rfl, add_zero]
            have hrem0 : malcevMul c (truncFin r.1 (Pi.single r.1 (w' a₀)))
                (truncFin r.1 (malcevMul c (projL deg h2 c w_next)
                  (malcevInv c (projR deg h2 c w_next)))) r.1 = 0 := by
              rw [malcevMul_congr_le hc.strict (t₂ := 0) (u₂ := 0)
                (fun i hi ↦ by
                  by_cases hilt : i.1 < r.1.1
                  · rw [truncFin_apply_of_lt hilt, Pi.single_eq_of_ne (Fin.ne_of_lt hilt)]; rfl
                  · rw [truncFin_apply_of_le (not_lt.mp hilt)]; rfl)
                (fun i hi ↦ by
                  by_cases hilt : i.1 < r.1.1
                  · rw [truncFin_apply_of_lt hilt, hΔ_next_zero i hi]; rfl
                  · rw [truncFin_apply_of_le (not_lt.mp hilt)]; rfl),
                malcevMul_zero_right hc.strict]
              rfl
            rw [hrem0, add_zero]
          rw [← hΔ_eq, hzL, hzR, hzR_inv, hzΔ]
      by_cases ha_eq : a = a₀
      · subst ha_eq; exact hwa₀
      · obtain ⟨z₀, hz₀⟩ := hwa₀
        have hsing_int : Pi.single a₀ (w' a₀) = fun b ↦ ((Pi.single a₀ z₀ : Fin _ → ℤ) b : ℝ) := by
          funext b
          by_cases hb : b = a₀
          · subst hb; simp [hz₀]
          · simp [Pi.single_eq_of_ne hb]
        obtain ⟨zL₀, hzL₀⟩ := exists_int_projL hc hlat h2 (Pi.single a₀ z₀)
        obtain ⟨zR₀, hzR₀⟩ := exists_int_projR hc hlat h2 (Pi.single a₀ z₀)
        obtain ⟨zL₀i, hzL₀i⟩ := hlat.exists_inv zL₀
        obtain ⟨zR₀i, hzR₀i⟩ := hlat.exists_inv zR₀
        obtain ⟨zL, hzL⟩ := hL'
        obtain ⟨zR, hzR⟩ := hR'
        obtain ⟨zLn, hzLn⟩ := hlat.exists_mul zL₀i zL
        obtain ⟨zRn, hzRn⟩ := hlat.exists_mul zR₀i zR
        have hwn_eq : w_next = malcevMul (cJoin deg h2 c)
            (malcevInv (cJoin deg h2 c) (Pi.single a₀ (w' a₀))) w' := by
          nth_rw 2 [hdecomp]
          rw [← hcJ.malcevMul_assoc_real,
            malcevMul_inv_left hcJ.strict hcJ.skew, malcevMul_zero_left hcJ.strict hcJ.skew]
        have hLn : ∃ z : Fin d → ℤ, projL deg h2 c w_next = fun r ↦ (z r : ℝ) := by
          refine ⟨zLn, ?_⟩
          rw [hwn_eq, projL_malcevMul hc h2, projL_malcevInv hc h2, hsing_int, hzL₀, hzL₀i,
            hzL, hzLn]
        have hRn : ∃ z : Fin d → ℤ, projR deg h2 c w_next = fun r ↦ (z r : ℝ) := by
          refine ⟨zRn, ?_⟩
          rw [hwn_eq, projR_malcevMul hc h2, projR_malcevInv hc h2, hsing_int, hzR₀, hzR₀i,
            hzR, hzRn]
        have hrec := ih (k + 1) (by omega) w_next
          (fun b hb ↦ hw_next_zero b (Nat.lt_succ_iff.mp hb)) hLn hRn a
          (by have : a.1 ≠ k := fun h ↦ ha_eq (Fin.ext h); omega)
        simpa only [w_next, Function.update_of_ne ha_eq] using hrec
  intro a
  exact hstep 0 w (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hL hR a (Nat.zero_le _)

theorem IsCoordLattice.join {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hlat : IsCoordLattice c) (h2 : ∃ r : Fin d, 2 ≤ deg r) :
    IsCoordLattice (cJoin deg h2 c) := by
  refine ⟨fun x y a ↦ ?_, fun x a ↦ ?_⟩
  · obtain ⟨xL, hxL⟩ := exists_int_projL hc hlat h2 x
    obtain ⟨yL, hyL⟩ := exists_int_projL hc hlat h2 y
    obtain ⟨zL, hzL⟩ := hlat.exists_mul xL yL
    obtain ⟨xR, hxR⟩ := exists_int_projR hc hlat h2 x
    obtain ⟨yR, hyR⟩ := exists_int_projR hc hlat h2 y
    obtain ⟨zR, hzR⟩ := hlat.exists_mul xR yR
    refine exists_int_of_projL_projR_int hc hlat h2 ⟨zL, ?_⟩ ⟨zR, ?_⟩ a
    · rw [projL_malcevMul hc h2, hxL, hyL, hzL]
    · rw [projR_malcevMul hc h2, hxR, hyR, hzR]
  · obtain ⟨xL, hxL⟩ := exists_int_projL hc hlat h2 x
    obtain ⟨zL, hzL⟩ := hlat.exists_inv xL
    obtain ⟨xR, hxR⟩ := exists_int_projR hc hlat h2 x
    obtain ⟨zR, hzR⟩ := hlat.exists_inv xR
    refine exists_int_of_projL_projR_int hc hlat h2 ⟨zL, ?_⟩ ⟨zR, ?_⟩ a
    · rw [projL_malcevInv hc h2, hxL, hzL]
    · rw [projR_malcevInv hc h2, hxR, hzR]

/-- Explicit lifting of a pair $(x, y) \in G \times G$ agreeing on degree-$1$ coordinates into
$G^\square$. -/
noncomputable def joinLift {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (c : Fin d → Fin d → Fin d → ℝ) (x y : Fin d → ℝ) :
    Fin (joinQuotDim deg + 1) → ℝ :=
  expToMalcev (cJoin deg h2 c) fun a ↦
    match joinEquiv deg h2 a with
    | Sum.inl r => malcevToExp c y r
    | Sum.inr r => malcevToExp c x r.1 - malcevToExp c y r.1

theorem joinLift_def {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (c : Fin d → Fin d → Fin d → ℝ) (x y : Fin d → ℝ) :
    joinLift deg h2 c x y =
      expToMalcev (cJoin deg h2 c) fun a ↦
        match joinEquiv deg h2 a with
        | Sum.inl r => malcevToExp c y r
        | Sum.inr r => malcevToExp c x r.1 - malcevToExp c y r.1 := rfl

theorem projR_joinLift {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) (x y : Fin d → ℝ) :
    projR deg h2 c (joinLift deg h2 c x y) = y := by
  rw [projR, joinLift, malcevToExp_expToMalcev (cJoin_strict hc h2)]
  have hlin : linJoinR deg h2 (fun a ↦
      match joinEquiv deg h2 a with
      | Sum.inl r => malcevToExp c y r
      | Sum.inr r => malcevToExp c x r.1 - malcevToExp c y r.1) = malcevToExp c y := by
    funext r
    rw [linJoinR_apply]
    simp
  rw [hlin, expToMalcev_malcevToExp hc.strict]

theorem projL_joinLift {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) {x y : Fin d → ℝ}
    (h1 : ∀ r : Fin d, deg r = 1 → malcevToExp c x r = malcevToExp c y r) :
    projL deg h2 c (joinLift deg h2 c x y) = x := by
  rw [projL, joinLift, malcevToExp_expToMalcev (cJoin_strict hc h2)]
  have hlin : linJoinL deg h2 (fun a ↦
      match joinEquiv deg h2 a with
      | Sum.inl r => malcevToExp c y r
      | Sum.inr r => malcevToExp c x r.1 - malcevToExp c y r.1) = malcevToExp c x := by
    funext r
    rw [linJoinL_apply]
    by_cases hr : 2 ≤ deg r
    · simp [hr]
    · have h1r : deg r = 1 := by have := (hc.2.2.2.2.1 r).1; omega
      simp [hr, h1 r h1r]
  rw [hlin, expToMalcev_malcevToExp hc.strict]

/-! ### Section 3: Strict Degree-Profile Drop for $G^\square / Z^\Delta$ -/

theorem degProfile_joinQuot_lt {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {r_last : Fin d} (hlast : ∀ r : Fin d, r ≤ r_last)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) :
    degProfileRel s (degProfile s (degQuot (degJoin deg h2))) (degProfile s deg) := by
  have hmono : Monotone deg := hc.2.2.2.2.2.1
  have hs_last := hc.2.2.2.2.1 r_last
  let j₀ : Fin s := ⟨s - deg r_last, by omega⟩
  have hlast_eq := joinEquiv_last_eq hmono hlast h2
  refine ⟨j₀, fun j hj ↦ ?_, ?_⟩
  · have hgt : deg r_last < s - j.1 := by
      have : j.1 < s - deg r_last := hj
      omega
    have h0 : ∀ r : Fin d, deg r ≠ s - j.1 := fun r ↦ by
      have hle : deg r ≤ deg r_last := hmono (hlast r)
      omega
    have h0' : ∀ a : Fin (joinQuotDim deg), degQuot (degJoin deg h2) a ≠ s - j.1 := fun a ↦ by
      simp only [degQuot_apply, degJoin_apply]
      cases hq : joinEquiv deg h2 a.castSucc with
      | inl r => exact h0 r
      | inr r =>
        have hle : deg r.1 ≤ deg r_last := hmono (hlast r.1)
        simp only [joinRawDeg]; omega
    have hc1 : degProfile s (degQuot (degJoin deg h2)) j = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ ↦ h0' a)
    have hc2 : degProfile s deg j = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ↦ h0 r)
    rw [hc1, hc2]
  · have hval : s - j₀.1 = deg r_last := by dsimp only [j₀]; omega
    simp only [degProfile_apply, hval]
    let f : Fin (joinQuotDim deg) → Fin d := fun a ↦ joinRawOrig (joinEquiv deg h2 a.castSucc)
    have hmem_inl : ∀ a : Fin (joinQuotDim deg),
        degQuot (degJoin deg h2) a = deg r_last →
          joinEquiv deg h2 a.castSucc = Sum.inl (f a) := by
      intro a ha
      simp only [degQuot_apply, degJoin_apply] at ha
      cases hq : joinEquiv deg h2 a.castSucc with
      | inl r => simp [f, hq]
      | inr r =>
        have hle : deg r.1 ≤ deg r_last := hmono (hlast r.1)
        have := r.2
        simp only [joinRawDeg, hq] at ha
        omega
    have hsub :
        (Finset.univ.filter fun a : Fin (joinQuotDim deg) ↦
            degQuot (degJoin deg h2) a = deg r_last).image f ⊂
          Finset.univ.filter fun r : Fin d ↦ deg r = deg r_last := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨r_last, by simp, ?_⟩
        intro hmem
        obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp hmem
        have ha_eq := hmem_inl a (Finset.mem_filter.mp ha).2
        rw [hfa, ← hlast_eq] at ha_eq
        exact (Fin.castSucc_lt_last a).ne ((joinEquiv deg h2).injective ha_eq)
      · intro r hr
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
        have ha2 := (Finset.mem_filter.mp ha).2
        have hinl := hmem_inl a ha2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa only [degQuot_apply, degJoin_apply, hinl, joinRawDeg_inl] using ha2
    have hinj : Set.InjOn f
        ↑(Finset.univ.filter fun a : Fin (joinQuotDim deg) ↦
          degQuot (degJoin deg h2) a = deg r_last) := by
      intro a₁ ha₁ a₂ ha₂ hfeq
      have h1 := hmem_inl a₁ (Finset.mem_filter.mp ha₁).2
      have h2' := hmem_inl a₂ (Finset.mem_filter.mp ha₂).2
      rw [hfeq, ← h2'] at h1
      exact Fin.castSucc_injective _ ((joinEquiv deg h2).injective h1)
    have hcard := Finset.card_lt_card hsub
    rwa [Finset.card_image_of_injOn hinj] at hcard

end QuotientGroup
