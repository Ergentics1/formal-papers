module

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralMap
public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralLifting
public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralDeg3

/-!
# Medial Map, Discrete Gauss–Bonnet, and Mirror Duality

Constructs the $4$-regular combinatorial medial map $\mathrm{Med}(M)$ of a `PolyhedralMap` $M$ on
the dart set $D \times \mathrm{Bool}$, proves its simplicity, pretransitivity, genus-$0$ Euler
characteristic, and strand-reversal properties, classifies vertices of medial face regions, proves
the exact discrete Gauss–Bonnet identity, defines medial lenses (`IsLens`), and establishes exact
mirror duality with $M^{\mathrm{dual}}$.
-/

@[expose] public section

namespace SimpleGraph

section PolyhedralMedial

open Equiv Equiv.Perm TauCeti

variable {D : Type} [Fintype D]

/-! ### 1. The Combinatorial Medial Map `Med(M)` -/

/-- Vertex rotation `ρ` of the medial map `Med(M)` on `D × Bool`: each medial vertex is an edge
`{d, M.inv d}` of `M` of degree $4$, traversed as
`(d, false) ↦ (d, true) ↦ (M.inv d, false) ↦ (M.inv d, true) ↦ (d, false)`. -/
def medialRot (M : PolyhedralMap D) : Perm (D × Bool) where
  toFun p := if p.2 then (M.inv p.1, false) else (p.1, true)
  invFun p := if p.2 then (p.1, false) else (M.inv p.1, true)
  left_inv := fun ⟨d, b⟩ ↦ by cases b <;> simp [M.inv_inv]
  right_inv := fun ⟨d, b⟩ ↦ by cases b <;> simp [M.inv_inv]

/-- Edge involution `α` of the medial map `Med(M)`: pairs `(d, true)` with `(M.rot d, false)`. -/
def medialInv (M : PolyhedralMap D) : Perm (D × Bool) where
  toFun p := if p.2 then (M.rot p.1, false) else (M.rot⁻¹ p.1, true)
  invFun p := if p.2 then (M.rot p.1, false) else (M.rot⁻¹ p.1, true)
  left_inv := fun ⟨d, b⟩ ↦ by cases b <;> simp
  right_inv := fun ⟨d, b⟩ ↦ by cases b <;> simp

/-- Face rotation `φ := α * ρ` of the medial map `Med(M)`. -/
def medialFaceRot (M : PolyhedralMap D) : Perm (D × Bool) :=
  medialInv M * medialRot M

/-- Straight-ahead medial strand step `σ := ρ² * α`: advances a directed medial dart straight
across its head vertex. -/
def medialStep (M : PolyhedralMap D) : Perm (D × Bool) :=
  (medialRot M ^ 2) * medialInv M

@[simp]
theorem medialRot_false (M : PolyhedralMap D) (d : D) :
    medialRot M (d, false) = (d, true) := rfl

@[simp]
theorem medialRot_true (M : PolyhedralMap D) (d : D) :
    medialRot M (d, true) = (M.inv d, false) := rfl

@[simp]
theorem medialRot_inv_false (M : PolyhedralMap D) (d : D) :
    (medialRot M)⁻¹ (d, false) = (M.inv d, true) := rfl

@[simp]
theorem medialRot_inv_true (M : PolyhedralMap D) (d : D) :
    (medialRot M)⁻¹ (d, true) = (d, false) := rfl

@[simp]
theorem medialRot_pow_two (M : PolyhedralMap D) (p : D × Bool) :
    (medialRot M ^ 2) p = (M.inv p.1, p.2) := by
  rcases p with ⟨d, b⟩
  rw [sq, Perm.mul_apply]
  cases b <;> simp

@[simp]
theorem medialRot_pow_three (M : PolyhedralMap D) (p : D × Bool) :
    (medialRot M ^ 3) p = (medialRot M)⁻¹ p := by
  rcases p with ⟨d, b⟩
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Perm.mul_apply, medialRot_pow_two]
  cases b <;> simp [M.inv_inv]

@[simp]
theorem medialRot_pow_four (M : PolyhedralMap D) :
    medialRot M ^ 4 = 1 :=
  Perm.ext fun ⟨d, b⟩ ↦ by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Perm.mul_apply,
      medialRot_pow_two, medialRot_pow_two]
    simp [M.inv_inv]

theorem medialRot_sq_ne_self (M : PolyhedralMap D) (p : D × Bool) :
    (medialRot M ^ 2) p ≠ p := by
  rw [medialRot_pow_two]
  intro h
  exact M.inv_ne_self p.1 (congrArg Prod.fst h)

@[simp]
theorem medialInv_false (M : PolyhedralMap D) (d : D) :
    medialInv M (d, false) = (M.rot⁻¹ d, true) := rfl

@[simp]
theorem medialInv_true (M : PolyhedralMap D) (d : D) :
    medialInv M (d, true) = (M.rot d, false) := rfl

theorem medialInv_involutive (M : PolyhedralMap D) :
    Function.Involutive (medialInv M) := by
  intro ⟨d, b⟩; cases b <;> simp

@[simp]
theorem medialInv_apply_self (M : PolyhedralMap D) (p : D × Bool) :
    medialInv M (medialInv M p) = p :=
  medialInv_involutive M p

theorem medialInv_mul_self (M : PolyhedralMap D) :
    medialInv M * medialInv M = 1 :=
  Equiv.ext (medialInv_involutive M)

theorem medialInv_inv (M : PolyhedralMap D) :
    (medialInv M)⁻¹ = medialInv M :=
  inv_eq_of_mul_eq_one_right (medialInv_mul_self M)

theorem medialInv_ne_self (M : PolyhedralMap D) (p : D × Bool) :
    medialInv M p ≠ p := by
  rcases p with ⟨d, b⟩
  cases b <;> simp

@[simp]
theorem medialFaceRot_false (M : PolyhedralMap D) (d : D) :
    medialFaceRot M (d, false) = (M.rot d, false) := rfl

@[simp]
theorem medialFaceRot_true (M : PolyhedralMap D) (d : D) :
    medialFaceRot M (d, true) = (M.faceRot⁻¹ d, true) := by
  change medialInv M (medialRot M (d, true)) = _
  simp only [medialRot_true, medialInv_false]
  congr 1
  have h : M.faceRot⁻¹ = M.rot⁻¹ * M.inv := by
    rw [M.faceRot_def, mul_inv_rev, inv_eq_of_mul_eq_one_right M.inv_mul_inv]
  rw [h, Perm.mul_apply]

theorem medialRot_sameCycle_iff (M : PolyhedralMap D) {p q : D × Bool} :
    (medialRot M).SameCycle p q ↔ q.1 = p.1 ∨ q.1 = M.inv p.1 := by
  constructor
  · intro hsc
    have h4 : ∀ k : ℕ,
        ((medialRot M ^ k) p).1 = p.1 ∨ ((medialRot M ^ k) p).1 = M.inv p.1 := by
      intro k
      induction k with
      | zero => left; rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases hq : (medialRot M ^ k) p with ⟨d, b⟩
        rw [hq] at ih
        cases b
        · simp only [medialRot_false]; exact ih
        · simp only [medialRot_true]
          dsimp only at ih
          rcases ih with h | h
          · right; exact congrArg M.inv h
          · left; rw [h, M.inv_inv]
    obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp hsc
    rw [← hk]
    exact h4 k
  · rintro (h | h)
    · rcases p with ⟨d, bp⟩; rcases q with ⟨d', bq⟩
      dsimp only at h; subst h
      cases bp <;> cases bq
      · exact Perm.SameCycle.rfl
      · exact ⟨1, rfl⟩
      · exact ⟨-1, rfl⟩
      · exact Perm.SameCycle.rfl
    · rcases p with ⟨d, bp⟩; rcases q with ⟨d', bq⟩
      dsimp only at h; subst h
      cases bp <;> cases bq
      · exact ⟨2, by simp⟩
      · exact ⟨3, by simp⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, by simp⟩

/-- Every medial vertex orbit has exact size $4$: the $4$ iterates `p, ρ p, ρ² p, ρ³ p` are
pairwise distinct and exhaust the `medialRot`-cycle of `p`. -/
theorem medialRot_orbit_eq (M : PolyhedralMap D) (p q : D × Bool) :
    (medialRot M).SameCycle p q ↔
      q = p ∨ q = medialRot M p ∨ q = (medialRot M ^ 2) p ∨ q = (medialRot M ^ 3) p := by
  constructor
  · intro h
    rw [medialRot_sameCycle_iff] at h
    rcases p with ⟨d, bp⟩; rcases q with ⟨d', bq⟩
    dsimp only at h
    rcases h with rfl | rfl
    · cases bp <;> cases bq <;> simp
    · cases bp <;> cases bq <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact Perm.SameCycle.rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, by simp⟩
    · exact ⟨3, by simp⟩

theorem medialRot_four_distinct (M : PolyhedralMap D) (p : D × Bool) :
    Function.Injective (fun k : Fin 4 ↦ (medialRot M ^ k.1) p) := by
  rcases p with ⟨d, b⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exfalso
  all_goals cases b
  all_goals
    dsimp only at hij
    simp only [pow_zero, pow_one, Perm.one_apply, medialRot_false, medialRot_true,
      medialRot_pow_two, medialRot_pow_three, medialRot_inv_false, medialRot_inv_true,
      Prod.mk.injEq, and_true, Bool.false_eq_true, Bool.true_eq_false, and_false] at hij
  all_goals
    first
      | exact M.inv_ne_self d hij
      | exact M.inv_ne_self d hij.symm

/-- Canonical face projection `D × Bool → M.Vert ⊕ M.Face` of the medial map `Med(M)`:
`(d, false)` lies in vertex-face `Sum.inl (M.vertOf d)` and `(d, true)` lies in face-face
`Sum.inr (M.faceOf d)`. -/
def medialFaceOf (M : PolyhedralMap D) (p : D × Bool) : M.Vert ⊕ M.Face :=
  if p.2 then Sum.inr (M.faceOf p.1) else Sum.inl (M.vertOf p.1)

@[simp]
theorem medialFaceOf_false (M : PolyhedralMap D) (d : D) :
    medialFaceOf M (d, false) = Sum.inl (M.vertOf d) := rfl

@[simp]
theorem medialFaceOf_true (M : PolyhedralMap D) (d : D) :
    medialFaceOf M (d, true) = Sum.inr (M.faceOf d) := rfl

@[simp]
theorem medialFaceOf_faceRot (M : PolyhedralMap D) (p : D × Bool) :
    medialFaceOf M (medialFaceRot M p) = medialFaceOf M p := by
  rcases p with ⟨d, b⟩
  cases b
  · simp only [medialFaceRot_false, medialFaceOf_false, M.vertOf_rot]
  · simp only [medialFaceRot_true, medialFaceOf_true, M.faceOf_faceRot_inv]

theorem medialFaceOf_eq_iff (M : PolyhedralMap D) {p q : D × Bool} :
    medialFaceOf M p = medialFaceOf M q ↔ (medialFaceRot M).SameCycle p q := by
  constructor
  · intro h
    rcases p with ⟨d₁, b₁⟩; rcases q with ⟨d₂, b₂⟩
    cases b₁ <;> cases b₂
    · simp only [medialFaceOf_false, Sum.inl.injEq] at h
      obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp (M.vertOf_eq_iff.mp h)
      refine ⟨(k : ℤ), ?_⟩
      rw [zpow_natCast]
      have hpow : ∀ n : ℕ, (medialFaceRot M ^ n) (d₁, false) = ((M.rot ^ n) d₁, false) := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', Perm.mul_apply, ih, medialFaceRot_false, pow_succ']; rfl
      rw [hpow, hk]
    · simp at h
    · simp at h
    · simp only [medialFaceOf_true, Sum.inr.injEq] at h
      obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp (M.faceOf_eq_iff.mp h.symm)
      refine ⟨(k : ℤ), ?_⟩
      rw [zpow_natCast]
      have hpow : ∀ n : ℕ,
          (medialFaceRot M ^ n) (d₁, true) = ((M.faceRot⁻¹ ^ n) d₁, true) := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', Perm.mul_apply, ih, medialFaceRot_true, pow_succ']; rfl
      rw [hpow]
      congr 1
      have hinv : (M.faceRot⁻¹ ^ k) d₁ = d₂ ↔ (M.faceRot ^ k) d₂ = d₁ := by
        rw [inv_pow]
        exact ⟨fun h1 ↦ by rw [← h1]; exact (M.faceRot ^ k).apply_symm_apply d₁,
          fun h1 ↦ by rw [← h1]; exact (M.faceRot ^ k).symm_apply_apply d₂⟩
      exact hinv.mpr hk
  · rintro ⟨z, rfl⟩
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega, zpow_add, zpow_one, Perm.mul_apply,
        medialFaceOf_faceRot, ih]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
        Perm.mul_apply]
      have hinv : ∀ x,
          medialFaceOf M ((medialFaceRot M)⁻¹ x) = medialFaceOf M x := fun x ↦ by
        have h1 := medialFaceOf_faceRot M ((medialFaceRot M)⁻¹ x)
        have h2 : medialFaceRot M ((medialFaceRot M)⁻¹ x) = x :=
          (medialFaceRot M).apply_symm_apply x
        rw [h2] at h1
        exact h1.symm
      rw [hinv, ih]

/-- Bijection between medial face orbits `dartVert (medialFaceRot M)` and `M.Vert ⊕ M.Face`. -/
noncomputable def medialFaceEquiv (M : PolyhedralMap D) :
    dartVert (medialFaceRot M) ≃ M.Vert ⊕ M.Face :=
  dartVertEquivOfMap (medialFaceRot M) (medialFaceOf M) (medialFaceOf_faceRot M)
    (fun x ↦ by
      cases x with
      | inl v => obtain ⟨d, rfl⟩ := Quotient.exists_rep v; exact ⟨(d, false), rfl⟩
      | inr f => obtain ⟨d, rfl⟩ := Quotient.exists_rep f; exact ⟨(d, true), rfl⟩)
    (fun _ _ h ↦ (medialFaceOf_eq_iff M).mp h)

@[simp]
theorem medialFaceEquiv_mk (M : PolyhedralMap D) (p : D × Bool) :
    medialFaceEquiv M (dartVertMk (medialFaceRot M) p) = medialFaceOf M p := rfl

/-- The two medial faces flanking edge `{p, α p}` are `f(p)` and `f(ρ⁻¹ p)`:
`medialFaceOf M (medialInv M p) = medialFaceOf M ((medialRot M)⁻¹ p)`. -/
theorem medialFaceOf_medialInv (M : PolyhedralMap D) (p : D × Bool) :
    medialFaceOf M (medialInv M p) = medialFaceOf M ((medialRot M)⁻¹ p) := by
  have h := medialFaceOf_faceRot M ((medialRot M)⁻¹ p)
  simpa [medialFaceRot] using h

/-- Around any medial vertex, the $4$ incident medial faces are pairwise distinct. -/
theorem medialFaceOf_four_distinct (M : PolyhedralMap D) (p : D × Bool) :
    Function.Injective (fun k : Fin 4 ↦ medialFaceOf M ((medialRot M ^ k.1) p)) := by
  rcases p with ⟨d, b⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exfalso
  all_goals cases b
  all_goals
    dsimp only at hij
    simp only [pow_zero, pow_one, Perm.one_apply, medialRot_false, medialRot_true,
      medialRot_pow_two, medialRot_pow_three, medialRot_inv_false, medialRot_inv_true,
      medialFaceOf_false, medialFaceOf_true, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      M.vertOf_eq_iff, M.faceOf_eq_iff] at hij
  all_goals
    first
      | exact M.vertOf_inv_ne d (M.vertOf_eq_iff.mpr hij)
      | exact M.vertOf_inv_ne d (M.vertOf_eq_iff.mpr hij.symm)
      | exact M.dual_no_loops d hij
      | exact M.dual_no_loops d hij.symm

theorem medialFaceOf_medialInv_ne (M : PolyhedralMap D) (p : D × Bool) :
    medialFaceOf M (medialInv M p) ≠ medialFaceOf M p := by
  rw [medialFaceOf_medialInv, ← medialRot_pow_three]
  intro h
  have h30 : (3 : Fin 4) = 0 := medialFaceOf_four_distinct M p h
  exact absurd h30 (by decide)

/-- Size of a medial face `x : M.Vert ⊕ M.Face`: degree of `v` for `inl v`, face size of `f` for
`inr f`. -/
noncomputable def medialFaceSize (M : PolyhedralMap D) : M.Vert ⊕ M.Face → ℕ
  | Sum.inl v => M.degree v
  | Sum.inr f => M.faceSize f

theorem three_le_medialFaceSize (M : PolyhedralMap D) (x : M.Vert ⊕ M.Face) :
    3 ≤ medialFaceSize M x := by
  cases x with
  | inl v => exact M.three_le_degree v
  | inr f => exact M.three_le_faceSize f

theorem card_medialFace_darts (M : PolyhedralMap D) (x : M.Vert ⊕ M.Face) :
    ({p : D × Bool | medialFaceOf M p = x} : Set (D × Bool)).ncard = medialFaceSize M x := by
  cases x with
  | inl v =>
    rw [medialFaceSize, M.degree_def]
    have hbij : Set.BijOn (fun d : D ↦ (d, false)) {d : D | M.vertOf d = v}
        {p : D × Bool | medialFaceOf M p = Sum.inl v} := by
      refine ⟨fun d hd ↦ by simpa [Set.mem_ofPred] using hd,
        fun _ _ _ _ h ↦ congrArg Prod.fst h, fun ⟨d, b⟩ hp ↦ ?_⟩
      cases b
      · exact ⟨d, by simpa using hp, rfl⟩
      · simp at hp
    exact hbij.ncard_eq.symm
  | inr f =>
    rw [medialFaceSize, M.faceSize_def]
    have hbij : Set.BijOn (fun d : D ↦ (d, true)) {d : D | M.faceOf d = f}
        {p : D × Bool | medialFaceOf M p = Sum.inr f} := by
      refine ⟨fun d hd ↦ by simpa [Set.mem_ofPred] using hd,
        fun _ _ _ _ h ↦ congrArg Prod.fst h, fun ⟨d, b⟩ hp ↦ ?_⟩
      cases b
      · simp at hp
      · exact ⟨d, by simpa using hp, rfl⟩
    exact hbij.ncard_eq.symm

/-- Bijection between medial vertices `dartVert (medialRot M)` and edges `dartVert M.inv` of `M`. -/
noncomputable def medialVertEquiv (M : PolyhedralMap D) :
    dartVert (medialRot M) ≃ dartVert M.inv :=
  dartVertEquivOfMap (medialRot M) (fun p ↦ dartVertMk M.inv p.1)
    (fun ⟨d, b⟩ ↦ by
      cases b
      · rfl
      · exact dartVertMk_eq_iff.mpr ⟨-1, by simp [inv_eq_of_mul_eq_one_right M.inv_mul_inv]⟩)
    (fun e ↦ by obtain ⟨d, rfl⟩ := Quotient.exists_rep e; exact ⟨(d, false), rfl⟩)
    (fun p q h ↦ by
      rw [dartVertMk_eq_iff] at h
      rw [medialRot_sameCycle_iff]
      obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp h
      have h2 : ∀ n : ℕ, (M.inv ^ n) p.1 = p.1 ∨ (M.inv ^ n) p.1 = M.inv p.1 := by
        intro n; induction n with
        | zero => left; rfl
        | succ n ih =>
          rw [pow_succ', Perm.mul_apply]
          rcases ih with h1 | h1
          · right; rw [h1]
          · left; rw [h1, M.inv_inv]
      rw [← hk]; exact h2 k)

theorem medial_orbitCount_rot (M : PolyhedralMap D) :
    orbitCount (medialRot M) = orbitCount M.inv := by
  rw [orbitCount_def, orbitCount_def]
  exact Nat.card_congr (medialVertEquiv M)

theorem medial_involutionEdgeCount_inv (M : PolyhedralMap D) :
    involutionEdgeCount (medialInv M) = Fintype.card D := by
  classical
  have hpm : IsPerfectMatching (medialInv M) :=
    isPerfectMatching_iff.mpr ⟨medialInv_involutive M, medialInv_ne_self M⟩
  have h2 := two_mul_involutionEdgeCount_of_isPerfectMatching hpm
  have hcard : Fintype.card (D × Bool) = 2 * Fintype.card D := by simp [mul_comm]
  omega

theorem medial_orbitCount_faceRot (M : PolyhedralMap D) :
    orbitCount (medialFaceRot M) = orbitCount M.rot + orbitCount M.faceRot := by
  classical
  let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  let : Fintype M.Face := @Fintype.ofFinite _ (Quotient.finite _)
  rw [orbitCount_def, orbitCount_def, orbitCount_def]
  change Nat.card (dartVert (medialFaceRot M)) = Nat.card M.Vert + Nat.card M.Face
  rw [Nat.card_congr (medialFaceEquiv M), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_sum]

/-- The medial map `Med(M)` has dart Euler characteristic $2$. -/
theorem medial_eulerChar_eq_two (M : PolyhedralMap D) :
    dartEulerChar (medialRot M) (medialInv M) = 2 := by
  have hM := M.eulerChar_eq_two
  rw [dartEulerChar_def] at hM ⊢
  change (orbitCount M.rot : ℤ) - involutionEdgeCount M.inv + orbitCount M.faceRot = 2 at hM
  change (orbitCount (medialRot M) : ℤ) - involutionEdgeCount (medialInv M) +
    orbitCount (medialFaceRot M) = 2
  have hinv_e := involutionEdgeCount_add_orbitCount M.inv
  have hpm : IsPerfectMatching M.inv :=
    isPerfectMatching_iff.mpr ⟨M.inv_involutive, M.inv_ne_self⟩
  have hinv_2 := two_mul_involutionEdgeCount_of_isPerfectMatching hpm
  rw [medial_orbitCount_rot, medial_involutionEdgeCount_inv, medial_orbitCount_faceRot]
  omega

/-- The group generated by `medialRot M` and `medialInv M` acts pretransitively on `D × Bool`. -/
theorem medial_pretransitive (M : PolyhedralMap D) :
    MulAction.IsPretransitive
      (Subgroup.closure ({medialRot M, medialInv M} : Set (Perm (D × Bool)))) (D × Bool) := by
  let H := Subgroup.closure ({medialRot M, medialInv M} : Set (Perm (D × Bool)))
  have hρ : medialRot M ∈ H := Subgroup.subset_closure (by simp)
  have hα : medialInv M ∈ H := Subgroup.subset_closure (by simp)
  have hφ : medialFaceRot M ∈ H := mul_mem hα hρ
  have hρ2 : medialRot M ^ 2 ∈ H := pow_mem hρ 2
  have hfalse : ∀ d₁ d₂ : D,
      ∃ g : H, g • (d₁, false) = (d₂, false) := fun d₁ d₂ ↦ by
    obtain ⟨⟨g, hg⟩, hgd⟩ := M.pretransitive.exists_smul_eq d₁ d₂
    suffices ∀ k ∈ Subgroup.closure ({M.rot, M.inv} : Set (Perm D)),
        ∃ h : H, ∀ x : D, h • (x, false) = (k x, false) by
      obtain ⟨h, hh⟩ := this g hg
      exact ⟨h, (hh d₁).trans (congrArg (·, false) hgd)⟩
    intro k hk
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hk
    · rintro s (rfl | rfl)
      · exact ⟨⟨medialFaceRot M, hφ⟩, fun _ ↦ rfl⟩
      · exact ⟨⟨medialRot M ^ 2, hρ2⟩, fun x ↦ by simp⟩
    · exact ⟨1, fun _ ↦ rfl⟩
    · rintro s₁ s₂ _ _ ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
      exact ⟨h₁ * h₂, fun x ↦ by rw [mul_smul, hh₂, hh₁]; rfl⟩
    · rintro s _ ⟨h, hh⟩
      refine ⟨h⁻¹, fun x ↦ ?_⟩
      have h1 := hh (s⁻¹ x)
      have hs : s (s⁻¹ x) = x := s.apply_symm_apply x
      rw [hs] at h1
      rw [← h1, inv_smul_smul]
  refine ⟨fun ⟨d₁, b₁⟩ ⟨d₂, b₂⟩ ↦ ?_⟩
  have htoF : ∀ (d : D) (b : Bool), ∃ g : H, g • (d, b) = (d, false) := fun d b ↦ by
    cases b
    · exact ⟨1, rfl⟩
    · exact ⟨⟨(medialRot M)⁻¹, inv_mem hρ⟩, rfl⟩
  obtain ⟨g₁, hg₁⟩ := htoF d₁ b₁
  obtain ⟨g₂, hg₂⟩ := htoF d₂ b₂
  obtain ⟨gm, hgm⟩ := hfalse d₁ d₂
  refine ⟨g₂⁻¹ * gm * g₁, ?_⟩
  rw [mul_smul, mul_smul, hg₁, hgm, ← hg₂, inv_smul_smul]

/-- `Med(M)` has no self-loops. -/
theorem medial_no_loops (M : PolyhedralMap D) (p : D × Bool) :
    ¬ (medialRot M).SameCycle p (medialInv M p) := by
  rw [medialRot_sameCycle_iff]
  rcases p with ⟨d, b⟩
  cases b
  · simp only [medialInv_false]
    rintro (h | h)
    · exact M.rot_ne_self (M.rot⁻¹ d) (by simpa using h.symm)
    · have hv : M.vertOf (M.rot⁻¹ d) = M.vertOf (M.inv d) := congrArg M.vertOf h
      rw [M.vertOf_rot_inv] at hv
      exact M.vertOf_inv_ne d hv.symm
  · simp only [medialInv_true]
    rintro (h | h)
    · exact M.rot_ne_self d h
    · have hv : M.vertOf (M.rot d) = M.vertOf (M.inv d) := congrArg M.vertOf h
      rw [M.vertOf_rot] at hv
      exact M.vertOf_inv_ne d hv.symm

/-- `Med(M)` has no parallel edges: if `p` and `q` share a medial vertex and `α p` and `α q` share
a medial vertex, then `p = q`. -/
theorem medial_no_parallel (M : PolyhedralMap D) {p q : D × Bool}
    (hpq : (medialRot M).SameCycle p q)
    (hα : (medialRot M).SameCycle (medialInv M p) (medialInv M q)) : p = q := by
  have hrot2 : ∀ d : D, M.rot (M.rot d) ≠ d := fun d h2 ↦ by
    have hsub : {e : D | M.vertOf e = M.vertOf d} ⊆ {d, M.rot d} := by
      intro e he
      obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp (M.vertOf_eq_iff.mp he.symm)
      have hcyc : ∀ n : ℕ, (M.rot ^ n) d = d ∨ (M.rot ^ n) d = M.rot d := by
        intro n; induction n with
        | zero => left; rfl
        | succ n ih =>
          rw [pow_succ', Perm.mul_apply]
          rcases ih with h | h
          · right; rw [h]
          · left; rw [h, h2]
      rw [← hk]; exact hcyc k
    have hcard : ({e : D | M.vertOf e = M.vertOf d} : Set D).ncard ≤ 2 :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by
        exact (Set.ncard_insert_le _ _).trans (by simp))
    have h3 := M.three_le_degree (M.vertOf d)
    rw [M.degree_def] at h3
    omega
  rw [medialRot_orbit_eq] at hpq
  rcases p with ⟨d, b⟩
  rcases hpq with rfl | rfl | rfl | rfl
  · rfl
  · exfalso
    rw [medialRot_sameCycle_iff] at hα
    cases b
    · simp only [medialRot_false, medialInv_false, medialInv_true] at hα
      rcases hα with h | h
      · exact hrot2 (M.rot⁻¹ d) (by
          have h' : M.rot (M.rot⁻¹ d) = d := M.rot.apply_symm_apply d
          rw [h', h])
      · have hv := congrArg M.vertOf h
        rw [M.vertOf_rot] at hv
        have hv' : M.vertOf (M.inv (M.rot⁻¹ d)) = M.vertOf d := hv.symm
        rw [← M.vertOf_rot_inv d] at hv'
        exact M.vertOf_inv_ne (M.rot⁻¹ d) hv'
    · simp only [medialRot_true, medialInv_true, medialInv_false] at hα
      rcases hα with h | h
      · have hv := congrArg M.vertOf h
        rw [M.vertOf_rot_inv, M.vertOf_rot] at hv
        exact M.vertOf_inv_ne d hv
      · have hv1 : M.vertOf (M.rot d) = M.vertOf d := M.vertOf_rot d
        have hv2 : M.vertOf (M.inv (M.rot d)) = M.vertOf (M.inv d) := by
          rw [← h, M.vertOf_rot_inv]
        have hEq := M.no_parallel (M.rot d) d (M.vertOf_eq_iff.mp hv1) (M.vertOf_eq_iff.mp hv2)
        exact M.rot_ne_self d hEq
  · exfalso
    rw [medialRot_sameCycle_iff] at hα
    cases b
    · simp only [medialRot_pow_two, medialInv_false] at hα
      rcases hα with h | h
      · have hv := congrArg M.vertOf h
        rw [M.vertOf_rot_inv, M.vertOf_rot_inv] at hv
        exact M.vertOf_inv_ne d hv
      · have hv1 : M.vertOf (M.rot⁻¹ d) = M.vertOf d := M.vertOf_rot_inv d
        have hv2 : M.vertOf (M.inv (M.rot⁻¹ d)) = M.vertOf (M.inv d) := by
          rw [← h, M.vertOf_rot_inv]
        have hEq := M.no_parallel (M.rot⁻¹ d) d (M.vertOf_eq_iff.mp hv1) (M.vertOf_eq_iff.mp hv2)
        exact M.rot_ne_self (M.rot⁻¹ d) (by simpa using hEq.symm)
    · simp only [medialRot_pow_two, medialInv_true] at hα
      rcases hα with h | h
      · have hv := congrArg M.vertOf h
        rw [M.vertOf_rot, M.vertOf_rot] at hv
        exact M.vertOf_inv_ne d hv
      · have hv1 : M.vertOf (M.rot d) = M.vertOf d := M.vertOf_rot d
        have hv2 : M.vertOf (M.inv (M.rot d)) = M.vertOf (M.inv d) := by
          rw [← h, M.vertOf_rot]
        have hEq := M.no_parallel (M.rot d) d (M.vertOf_eq_iff.mp hv1) (M.vertOf_eq_iff.mp hv2)
        exact M.rot_ne_self d hEq
  · exfalso
    rw [medialRot_sameCycle_iff] at hα
    cases b
    · simp only [medialRot_pow_three, medialRot_inv_false, medialInv_false, medialInv_true] at hα
      rcases hα with h | h
      · have hv := congrArg M.vertOf h
        rw [M.vertOf_rot, M.vertOf_rot_inv] at hv
        exact M.vertOf_inv_ne d hv
      · have hv1 : M.vertOf (M.rot⁻¹ d) = M.vertOf d := M.vertOf_rot_inv d
        have hv2 : M.vertOf (M.inv (M.rot⁻¹ d)) = M.vertOf (M.inv d) := by
          rw [← h, M.vertOf_rot]
        have hEq := M.no_parallel (M.rot⁻¹ d) d (M.vertOf_eq_iff.mp hv1) (M.vertOf_eq_iff.mp hv2)
        exact M.rot_ne_self (M.rot⁻¹ d) (by simpa using hEq.symm)
    · simp only [medialRot_pow_three, medialRot_inv_true, medialInv_true, medialInv_false] at hα
      rcases hα with h | h
      · exact hrot2 (M.rot⁻¹ d) (by
          have h' : M.rot (M.rot⁻¹ d) = d := M.rot.apply_symm_apply d
          rw [h', h.symm])
      · have hv := congrArg M.vertOf h
        rw [M.vertOf_rot_inv] at hv
        have hv' : M.vertOf (M.inv (M.rot d)) = M.vertOf d := hv.symm
        rw [← M.vertOf_rot d] at hv'
        exact M.vertOf_inv_ne (M.rot d) hv'

/-- Conjugation of `medialStep` by `medialInv` reverses the strand direction. -/
theorem medialInv_mul_medialStep_mul_medialInv (M : PolyhedralMap D) :
    medialInv M * medialStep M * medialInv M = (medialStep M)⁻¹ := by
  have hρ2 : (medialRot M ^ 2)⁻¹ = medialRot M ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, show (2 : ℕ) + 2 = 4 from rfl, medialRot_pow_four]
  rw [medialStep, mul_inv_rev, medialInv_inv, hρ2]
  calc medialInv M * (medialRot M ^ 2 * medialInv M) * medialInv M
      = medialInv M * medialRot M ^ 2 * (medialInv M * medialInv M) := by group
    _ = medialInv M * medialRot M ^ 2 := by rw [medialInv_mul_self, mul_one]

/-- No medial strand traverses an edge in both directions. -/
theorem medialStep_not_sameCycle_inv (M : PolyhedralMap D) (p : D × Bool) :
    ¬ (medialStep M).SameCycle p (medialInv M p) := by
  intro h
  obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp h
  have hconj : ∀ z : ℤ, medialInv M * (medialStep M ^ z) * medialInv M =
      medialStep M ^ (-z) := fun z ↦ by
    have h1 : (medialInv M * medialStep M * (medialInv M)⁻¹) ^ z =
        medialInv M * (medialStep M ^ z) * (medialInv M)⁻¹ := conj_zpow
    rw [medialInv_inv] at h1
    rw [← h1, medialInv_mul_medialStep_mul_medialInv, inv_zpow, zpow_neg]
  have hswap : ∀ m : ℕ, medialInv M ((medialStep M ^ m) p) =
      (medialStep M ^ (-(m : ℤ))) (medialInv M p) := fun m ↦ by
    have hz := congrArg (fun g : Perm (D × Bool) ↦ g (medialInv M p)) (hconj m)
    simpa [Perm.mul_apply] using hz
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · let q := (medialStep M ^ m) p
    have hq : medialInv M q = q := by
      dsimp only [q]
      rw [hswap m, ← hk, ← zpow_natCast, ← Perm.mul_apply, ← zpow_add]
      have hexp : -(m : ℤ) + (2 * m : ℕ) = (m : ℤ) := by push_cast; omega
      rw [hexp, zpow_natCast]
    exact medialInv_ne_self M q hq
  · let q := (medialStep M ^ m) p
    have hq : medialStep M q = medialInv M q := by
      dsimp only [q]
      rw [hswap m, ← hk]
      have h1 : (medialStep M ^ (-(m : ℤ))) ((medialStep M ^ (2 * m + 1)) p) =
          (medialStep M ^ (1 + (m : ℤ))) p := by
        rw [← zpow_natCast, ← Perm.mul_apply, ← zpow_add]
        have hexp : -(m : ℤ) + (2 * m + 1 : ℕ) = 1 + (m : ℤ) := by push_cast; omega
        rw [hexp]
      rw [h1, zpow_add, zpow_one, zpow_natCast, Perm.mul_apply]
    have hsq : (medialRot M ^ 2) (medialInv M q) = medialInv M q := hq
    exact medialRot_sq_ne_self M (medialInv M q) hsq

/-! ### 2. Regions, Vertex Classification, Discrete Gauss–Bonnet, and Mirror Duality -/

/-- The finite set of all medial faces `M.Vert ⊕ M.Face`. -/
noncomputable def medAllFaces (M : PolyhedralMap D) : Finset (M.Vert ⊕ M.Face) := by
  classical
  exact Finset.univ.image (medialFaceOf M)

@[simp]
theorem mem_medAllFaces (M : PolyhedralMap D) (x : M.Vert ⊕ M.Face) :
    x ∈ medAllFaces M := by
  classical
  simp only [medAllFaces, Finset.mem_image, Finset.mem_univ, true_and]
  cases x with
  | inl v => obtain ⟨d, rfl⟩ := Quotient.exists_rep v; exact ⟨(d, false), rfl⟩
  | inr f => obtain ⟨d, rfl⟩ := Quotient.exists_rep f; exact ⟨(d, true), rfl⟩

/-- Complement of a medial face region `R` inside `M.Vert ⊕ M.Face`. -/
noncomputable def medCompl (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    Finset (M.Vert ⊕ M.Face) := by
  classical
  exact medAllFaces M \ R

@[simp]
theorem mem_medCompl (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (x : M.Vert ⊕ M.Face) : x ∈ medCompl M R ↔ x ∉ R := by
  classical
  simp [medCompl]

theorem medCompl_involutive (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    medCompl M (medCompl M R) = R := by
  ext x; simp

/-- A medial vertex `v` is a **convex corner** (`Type 1`) of region `R` if exactly $1$ of its $4$
incident medial faces lies in `R`. -/
def IsMedCorner (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (v : dartVert (medialRot M)) : Prop :=
  ∃ p : D × Bool, dartVertMk (medialRot M) p = v ∧
    medialFaceOf M p ∈ R ∧ medialFaceOf M (medialRot M p) ∉ R ∧
    medialFaceOf M ((medialRot M ^ 2) p) ∉ R ∧ medialFaceOf M ((medialRot M ^ 3) p) ∉ R

/-- A medial vertex `v` is a **straight boundary vertex** (`Type 2adj`) of region `R` if exactly
$2$ cyclically adjacent incident medial faces lie in `R`. -/
def IsMedStraight (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (v : dartVert (medialRot M)) : Prop :=
  ∃ p : D × Bool, dartVertMk (medialRot M) p = v ∧
    medialFaceOf M p ∈ R ∧ medialFaceOf M (medialRot M p) ∈ R ∧
    medialFaceOf M ((medialRot M ^ 2) p) ∉ R ∧ medialFaceOf M ((medialRot M ^ 3) p) ∉ R

/-- A medial vertex `v` is a **pinch vertex** (`Type 2opp`) of region `R` if exactly $2$ cyclically
opposite incident medial faces lie in `R`. -/
def IsMedPinch (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (v : dartVert (medialRot M)) : Prop :=
  ∃ p : D × Bool, dartVertMk (medialRot M) p = v ∧
    medialFaceOf M p ∈ R ∧ medialFaceOf M (medialRot M p) ∉ R ∧
    medialFaceOf M ((medialRot M ^ 2) p) ∈ R ∧ medialFaceOf M ((medialRot M ^ 3) p) ∉ R

/-- A medial vertex `v` is a **reflex corner** (`Type 3`) of region `R` if exactly $3$ of its $4$
incident medial faces lie in `R`. -/
def IsMedReflex (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (v : dartVert (medialRot M)) : Prop :=
  ∃ p : D × Bool, dartVertMk (medialRot M) p = v ∧
    medialFaceOf M p ∈ R ∧ medialFaceOf M (medialRot M p) ∈ R ∧
    medialFaceOf M ((medialRot M ^ 2) p) ∈ R ∧ medialFaceOf M ((medialRot M ^ 3) p) ∉ R

/-- A medial vertex `v` is an **interior vertex** (`Type 4`) of region `R` if all $4$ of its
incident medial faces lie in `R`. -/
def IsMedInterior (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (v : dartVert (medialRot M)) : Prop :=
  ∀ p : D × Bool, dartVertMk (medialRot M) p = v → medialFaceOf M p ∈ R

/-- A medial vertex `v` is an **exterior vertex** (`Type 0`) of region `R` if none of its incident
medial faces lie in `R`. -/
def IsMedExterior (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (v : dartVert (medialRot M)) : Prop :=
  ∀ p : D × Bool, dartVertMk (medialRot M) p = v → medialFaceOf M p ∉ R

theorem dartVert_exists_rep {α : Type} (f : Perm α) (v : dartVert f) :
    ∃ p : α, dartVertMk f p = v :=
  Quotient.exists_rep v

theorem dartVertMk_pow {α : Type} (f : Perm α) (k : ℕ) (p : α) :
    dartVertMk f ((f ^ k) p) = dartVertMk f p :=
  (dartVertMk_eq_iff.mpr ⟨(k : ℤ), by rw [zpow_natCast]⟩).symm

theorem isMedInterior_iff_four (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (p : D × Bool) :
    IsMedInterior M R (dartVertMk (medialRot M) p) ↔
      medialFaceOf M p ∈ R ∧ medialFaceOf M (medialRot M p) ∈ R ∧
      medialFaceOf M ((medialRot M ^ 2) p) ∈ R ∧
      medialFaceOf M ((medialRot M ^ 3) p) ∈ R := by
  constructor
  · intro h
    refine ⟨h p rfl, h _ (dartVertMk_apply _ _),
      h _ (dartVertMk_pow _ 2 p), h _ (dartVertMk_pow _ 3 p)⟩
  · rintro ⟨h0, h1, h2, h3⟩ q hq
    have hsc := (medialRot_orbit_eq M p q).mp (dartVertMk_eq_iff.mp hq.symm)
    rcases hsc with rfl | rfl | rfl | rfl <;> assumption

theorem isMedExterior_iff_four (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (p : D × Bool) :
    IsMedExterior M R (dartVertMk (medialRot M) p) ↔
      medialFaceOf M p ∉ R ∧ medialFaceOf M (medialRot M p) ∉ R ∧
      medialFaceOf M ((medialRot M ^ 2) p) ∉ R ∧
      medialFaceOf M ((medialRot M ^ 3) p) ∉ R := by
  constructor
  · intro h
    refine ⟨h p rfl, h _ (dartVertMk_apply _ _),
      h _ (dartVertMk_pow _ 2 p), h _ (dartVertMk_pow _ 3 p)⟩
  · rintro ⟨h0, h1, h2, h3⟩ q hq
    have hsc := (medialRot_orbit_eq M p q).mp (dartVertMk_eq_iff.mp hq.symm)
    rcases hsc with rfl | rfl | rfl | rfl <;> assumption

theorem medialRot_pow_step (M : PolyhedralMap D) (p : D × Bool) :
    (medialRot M) ((medialRot M) p) = (medialRot M ^ 2) p ∧
    (medialRot M) ((medialRot M ^ 2) p) = (medialRot M ^ 3) p ∧
    (medialRot M) ((medialRot M ^ 3) p) = p ∧
    (medialRot M ^ 2) ((medialRot M) p) = (medialRot M ^ 3) p ∧
    (medialRot M ^ 2) ((medialRot M ^ 2) p) = p ∧
    (medialRot M ^ 2) ((medialRot M ^ 3) p) = (medialRot M) p ∧
    (medialRot M ^ 3) ((medialRot M) p) = p ∧
    (medialRot M ^ 3) ((medialRot M ^ 2) p) = (medialRot M) p ∧
    (medialRot M ^ 3) ((medialRot M ^ 3) p) = (medialRot M ^ 2) p := by
  have h4 : (medialRot M ^ 4) p = p :=
    congrArg (fun g : Perm (D × Bool) ↦ g p) (medialRot_pow_four M)
  refine ⟨by rw [sq, Perm.mul_apply],
    by rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, Perm.mul_apply],
    by rw [← Perm.mul_apply, ← pow_succ', h4],
    by rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Perm.mul_apply],
    by rw [← Perm.mul_apply, ← pow_add, h4],
    by rw [← Perm.mul_apply, ← pow_add, show (2 : ℕ) + 3 = 1 + 4 from rfl, pow_add, pow_one,
      Perm.mul_apply, h4],
    by rw [← Perm.mul_apply, ← pow_succ, h4],
    by rw [← Perm.mul_apply, ← pow_add, show (3 : ℕ) + 2 = 1 + 4 from rfl, pow_add, pow_one,
      Perm.mul_apply, h4],
    by rw [← Perm.mul_apply, ← pow_add, show (3 : ℕ) + 3 = 2 + 4 from rfl, pow_add,
      Perm.mul_apply, h4]⟩

theorem medVert_char_pred (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (p : D × Bool) :
    let a0 := medialFaceOf M p ∈ R
    let a1 := medialFaceOf M (medialRot M p) ∈ R
    let a2 := medialFaceOf M ((medialRot M ^ 2) p) ∈ R
    let a3 := medialFaceOf M ((medialRot M ^ 3) p) ∈ R
    (IsMedCorner M R (dartVertMk (medialRot M) p) ↔
      (a0 ∧ ¬a1 ∧ ¬a2 ∧ ¬a3) ∨ (¬a0 ∧ a1 ∧ ¬a2 ∧ ¬a3) ∨
      (¬a0 ∧ ¬a1 ∧ a2 ∧ ¬a3) ∨ (¬a0 ∧ ¬a1 ∧ ¬a2 ∧ a3)) ∧
    (IsMedStraight M R (dartVertMk (medialRot M) p) ↔
      (a0 ∧ a1 ∧ ¬a2 ∧ ¬a3) ∨ (¬a0 ∧ a1 ∧ a2 ∧ ¬a3) ∨
      (¬a0 ∧ ¬a1 ∧ a2 ∧ a3) ∨ (a0 ∧ ¬a1 ∧ ¬a2 ∧ a3)) ∧
    (IsMedPinch M R (dartVertMk (medialRot M) p) ↔
      (a0 ∧ ¬a1 ∧ a2 ∧ ¬a3) ∨ (¬a0 ∧ a1 ∧ ¬a2 ∧ a3)) ∧
    (IsMedReflex M R (dartVertMk (medialRot M) p) ↔
      (a0 ∧ a1 ∧ a2 ∧ ¬a3) ∨ (¬a0 ∧ a1 ∧ a2 ∧ a3) ∨
      (a0 ∧ ¬a1 ∧ a2 ∧ a3) ∨ (a0 ∧ a1 ∧ ¬a2 ∧ a3)) := by
  obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := medialRot_pow_step M p
  have hmk1 : dartVertMk (medialRot M) (medialRot M p) = dartVertMk (medialRot M) p :=
    dartVertMk_apply _ _
  have hmk2 : dartVertMk (medialRot M) ((medialRot M ^ 2) p) = dartVertMk (medialRot M) p :=
    dartVertMk_pow _ 2 p
  have hmk3 : dartVertMk (medialRot M) ((medialRot M ^ 3) p) = dartVertMk (medialRot M) p :=
    dartVertMk_pow _ 3 p
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, h0, h1, h2, h3⟩
    rcases (medialRot_orbit_eq M p q).mp (dartVertMk_eq_iff.mp hq.symm) with
      rfl | rfl | rfl | rfl
    · exact Or.inl ⟨h0, h1, h2, h3⟩
    · rw [h11] at h1; rw [h21] at h2; rw [h31] at h3; exact Or.inr (Or.inl ⟨h3, h0, h1, h2⟩)
    · rw [h12] at h1; rw [h22] at h2; rw [h32] at h3
      exact Or.inr (Or.inr (Or.inl ⟨h2, h3, h0, h1⟩))
    · rw [h13] at h1; rw [h23] at h2; rw [h33] at h3
      exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h0⟩))
  · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
    · exact ⟨p, rfl, h0, h1, h2, h3⟩
    · exact ⟨medialRot M p, hmk1, h1, by rwa [h11], by rwa [h21], by rwa [h31]⟩
    · exact ⟨(medialRot M ^ 2) p, hmk2, h2, by rwa [h12], by rwa [h22], by rwa [h32]⟩
    · exact ⟨(medialRot M ^ 3) p, hmk3, h3, by rwa [h13], by rwa [h23], by rwa [h33]⟩
  · rintro ⟨q, hq, h0, h1, h2, h3⟩
    rcases (medialRot_orbit_eq M p q).mp (dartVertMk_eq_iff.mp hq.symm) with
      rfl | rfl | rfl | rfl
    · exact Or.inl ⟨h0, h1, h2, h3⟩
    · rw [h11] at h1; rw [h21] at h2; rw [h31] at h3; exact Or.inr (Or.inl ⟨h3, h0, h1, h2⟩)
    · rw [h12] at h1; rw [h22] at h2; rw [h32] at h3
      exact Or.inr (Or.inr (Or.inl ⟨h2, h3, h0, h1⟩))
    · rw [h13] at h1; rw [h23] at h2; rw [h33] at h3
      exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h0⟩))
  · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
    · exact ⟨p, rfl, h0, h1, h2, h3⟩
    · exact ⟨medialRot M p, hmk1, h1, by rwa [h11], by rwa [h21], by rwa [h31]⟩
    · exact ⟨(medialRot M ^ 2) p, hmk2, h2, by rwa [h12], by rwa [h22], by rwa [h32]⟩
    · exact ⟨(medialRot M ^ 3) p, hmk3, h3, by rwa [h13], by rwa [h23], by rwa [h33]⟩
  · rintro ⟨q, hq, h0, h1, h2, h3⟩
    rcases (medialRot_orbit_eq M p q).mp (dartVertMk_eq_iff.mp hq.symm) with
      rfl | rfl | rfl | rfl
    · exact Or.inl ⟨h0, h1, h2, h3⟩
    · rw [h11] at h1; rw [h21] at h2; rw [h31] at h3; exact Or.inr ⟨h3, h0, h1, h2⟩
    · rw [h12] at h1; rw [h22] at h2; rw [h32] at h3; exact Or.inl ⟨h2, h3, h0, h1⟩
    · rw [h13] at h1; rw [h23] at h2; rw [h33] at h3; exact Or.inr ⟨h1, h2, h3, h0⟩
  · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
    · exact ⟨p, rfl, h0, h1, h2, h3⟩
    · exact ⟨medialRot M p, hmk1, h1, by rwa [h11], by rwa [h21], by rwa [h31]⟩
  · rintro ⟨q, hq, h0, h1, h2, h3⟩
    rcases (medialRot_orbit_eq M p q).mp (dartVertMk_eq_iff.mp hq.symm) with
      rfl | rfl | rfl | rfl
    · exact Or.inl ⟨h0, h1, h2, h3⟩
    · rw [h11] at h1; rw [h21] at h2; rw [h31] at h3; exact Or.inr (Or.inl ⟨h3, h0, h1, h2⟩)
    · rw [h12] at h1; rw [h22] at h2; rw [h32] at h3
      exact Or.inr (Or.inr (Or.inl ⟨h2, h3, h0, h1⟩))
    · rw [h13] at h1; rw [h23] at h2; rw [h33] at h3
      exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h0⟩))
  · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
    · exact ⟨p, rfl, h0, h1, h2, h3⟩
    · exact ⟨medialRot M p, hmk1, h1, by rwa [h11], by rwa [h21], by rwa [h31]⟩
    · exact ⟨(medialRot M ^ 2) p, hmk2, h2, by rwa [h12], by rwa [h22], by rwa [h32]⟩
    · exact ⟨(medialRot M ^ 3) p, hmk3, h3, by rwa [h13], by rwa [h23], by rwa [h33]⟩

theorem isMedCorner_compl_iff (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (v : dartVert (medialRot M)) :
    IsMedCorner M (medCompl M R) v ↔ IsMedReflex M R v := by
  obtain ⟨p, rfl⟩ := dartVert_exists_rep _ v
  have hc := (medVert_char_pred M (medCompl M R) p).1
  have hr := (medVert_char_pred M R p).2.2.2
  simp only [mem_medCompl, not_not] at hc
  rw [hc, hr]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

theorem isMedReflex_compl_iff (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (v : dartVert (medialRot M)) :
    IsMedReflex M (medCompl M R) v ↔ IsMedCorner M R v := by
  rw [← isMedCorner_compl_iff, medCompl_involutive]

theorem isMedPinch_compl_iff (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (v : dartVert (medialRot M)) :
    IsMedPinch M (medCompl M R) v ↔ IsMedPinch M R v := by
  obtain ⟨p, rfl⟩ := dartVert_exists_rep _ v
  have hc := (medVert_char_pred M (medCompl M R) p).2.2.1
  have hr := (medVert_char_pred M R p).2.2.1
  simp only [mem_medCompl, not_not] at hc
  rw [hc, hr]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h

/-- Number of convex corners (`Type 1`) of region `R`. -/
noncomputable def cornerCount (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) : ℕ :=
  ({v : dartVert (medialRot M) | IsMedCorner M R v} : Set _).ncard

theorem cornerCount_def (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    cornerCount M R = ({v : dartVert (medialRot M) | IsMedCorner M R v} : Set _).ncard := rfl

theorem cornerCount_eq_zero_iff (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    cornerCount M R = 0 ↔ ∀ v : dartVert (medialRot M), ¬ IsMedCorner M R v := by
  let : Finite (dartVert (medialRot M)) := Quotient.finite _
  rw [cornerCount, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  rfl

/-- Number of reflex corners (`Type 3`) of region `R`. -/
noncomputable def reflexCount (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) : ℕ :=
  ({v : dartVert (medialRot M) | IsMedReflex M R v} : Set _).ncard

theorem reflexCount_def (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    reflexCount M R = ({v : dartVert (medialRot M) | IsMedReflex M R v} : Set _).ncard := rfl

theorem reflexCount_eq_zero_iff (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    reflexCount M R = 0 ↔ ∀ v : dartVert (medialRot M), ¬ IsMedReflex M R v := by
  let : Finite (dartVert (medialRot M)) := Quotient.finite _
  rw [reflexCount, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  rfl

/-- Number of pinch vertices (`Type 2opp`) of region `R`. -/
noncomputable def pinchCount (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) : ℕ :=
  ({v : dartVert (medialRot M) | IsMedPinch M R v} : Set _).ncard

theorem pinchCount_def (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    pinchCount M R = ({v : dartVert (medialRot M) | IsMedPinch M R v} : Set _).ncard := rfl

theorem pinchCount_eq_zero_iff (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    pinchCount M R = 0 ↔ ∀ v : dartVert (medialRot M), ¬ IsMedPinch M R v := by
  let : Finite (dartVert (medialRot M)) := Quotient.finite _
  rw [pinchCount, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  rfl

/-- Number of interior vertices (`Type 4`) of region `R`. -/
noncomputable def interiorVertCount (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) : ℕ :=
  ({v : dartVert (medialRot M) | IsMedInterior M R v} : Set _).ncard

theorem interiorVertCount_def (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    interiorVertCount M R =
      ({v : dartVert (medialRot M) | IsMedInterior M R v} : Set _).ncard := rfl

/-- Number of unordered interior medial edges `{p, α p}` with both incident faces in `R`. -/
noncomputable def interiorEdgeCount (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) : ℕ :=
  ({p : D × Bool |
    medialFaceOf M p ∈ R ∧ medialFaceOf M (medialInv M p) ∈ R} : Set _).ncard / 2

theorem two_mul_interiorEdgeCount (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    2 * interiorEdgeCount M R =
      ({p : D × Bool |
        medialFaceOf M p ∈ R ∧ medialFaceOf M (medialInv M p) ∈ R} : Set _).ncard := by
  classical
  let S : Type := {p : D × Bool // medialFaceOf M p ∈ R ∧ medialFaceOf M (medialInv M p) ∈ R}
  let αS : Perm S :=
    { toFun := fun p ↦ ⟨medialInv M p.1, p.2.2, by simpa using p.2.1⟩
      invFun := fun p ↦ ⟨medialInv M p.1, p.2.2, by simpa using p.2.1⟩
      left_inv := fun p ↦ Subtype.ext (medialInv_apply_self M p.1)
      right_inv := fun p ↦ Subtype.ext (medialInv_apply_self M p.1) }
  have hpm : IsPerfectMatching αS :=
    isPerfectMatching_iff.mpr ⟨fun p ↦ Subtype.ext (medialInv_apply_self M p.1),
      fun p h ↦ medialInv_ne_self M p.1 (congrArg Subtype.val h)⟩
  have h2 := two_mul_involutionEdgeCount_of_isPerfectMatching hpm
  have hcard' : ({p : D × Bool | medialFaceOf M p ∈ R ∧
      medialFaceOf M (medialInv M p) ∈ R} : Set _).ncard = Fintype.card S := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rfl
  rw [interiorEdgeCount, hcard']
  omega

/-- Total discrete interior curvature $\sum_{f \in R} (4 - |f|)$ of a medial face region `R`. -/
noncomputable def regionCurvature (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) : ℤ :=
  ∑ f ∈ R, (4 - (medialFaceSize M f : ℤ))

/-- Capped Euler characteristic $V_4(R) - E_{\mathrm{int}}(R) + |R|$ of a medial face region `R`. -/
noncomputable def regionEulerCap (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) : ℤ :=
  (interiorVertCount M R : ℤ) - (interiorEdgeCount M R : ℤ) + (R.card : ℤ)

theorem regionEulerCap_def (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    regionEulerCap M R =
      (interiorVertCount M R : ℤ) - (interiorEdgeCount M R : ℤ) + (R.card : ℤ) := rfl

/-- **Exact Discrete Gauss–Bonnet Identity** for any medial face region `R`:
$4 (V_4 - E_{\mathrm{int}} + |R|) = \sum_{f \in R} (4 - |f|) + V_1 - V_3 + 2 V_{2\mathrm{opp}}$.
-/
theorem discrete_gauss_bonnet (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    4 * regionEulerCap M R =
      regionCurvature M R + (cornerCount M R : ℤ) - (reflexCount M R : ℤ) +
        2 * (pinchCount M R : ℤ) := by
  classical
  let : Fintype (dartVert (medialRot M)) := @Fintype.ofFinite _ (Quotient.finite _)
  let dartsIn : Finset (D × Bool) := Finset.univ.filter fun p ↦ medialFaceOf M p ∈ R
  let intDarts : Finset (D × Bool) :=
    Finset.univ.filter fun p ↦ medialFaceOf M p ∈ R ∧ medialFaceOf M (medialInv M p) ∈ R
  have hdarts_sum : (dartsIn.card : ℤ) = ∑ f ∈ R, (medialFaceSize M f : ℤ) := by
    have hpart : dartsIn.card = ∑ f ∈ R,
        (Finset.univ.filter fun p : D × Bool ↦ medialFaceOf M p = f).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [dartsIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun hp ↦ ⟨medialFaceOf M p, hp, rfl⟩, fun ⟨f, hf, hEq⟩ ↦ hEq ▸ hf⟩
      · intro f₁ _ f₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    congr 1
    rw [← card_medialFace_darts M f, Set.ncard_eq_toFinset_card']
    congr 1; ext p; simp
  have hint_card : (intDarts.card : ℤ) = 2 * (interiorEdgeCount M R : ℤ) := by
    have h2 := two_mul_interiorEdgeCount M R
    have hEq : intDarts.card = ({p : D × Bool | medialFaceOf M p ∈ R ∧
        medialFaceOf M (medialInv M p) ∈ R} : Set _).ncard := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1; ext p; simp [intDarts]
    omega
  -- Sum over medial vertices `v : dartVert (medialRot M)`
  let ind (P : dartVert (medialRot M) → Prop) (v : dartVert (medialRot M)) : ℤ :=
    if P v then 1 else 0
  have hsum_ind : ∀ (P : dartVert (medialRot M) → Prop),
      ∑ v : dartVert (medialRot M), ind P v =
        (({v : dartVert (medialRot M) | P v} : Set _).ncard : ℤ) := fun P ↦ by
    simp only [ind, Finset.sum_boole]
    congr 1
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext v; simp
  have hdarts_vert : (dartsIn.card : ℤ) =
      ∑ v : dartVert (medialRot M),
        ((Finset.univ.filter fun p : D × Bool ↦
          dartVertMk (medialRot M) p = v ∧ medialFaceOf M p ∈ R).card : ℤ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp [dartsIn]
    · intro v₁ _ v₂ _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  have hint_vert : (intDarts.card : ℤ) =
      ∑ v : dartVert (medialRot M),
        ((Finset.univ.filter fun p : D × Bool ↦
          dartVertMk (medialRot M) p = v ∧ medialFaceOf M p ∈ R ∧
            medialFaceOf M (medialInv M p) ∈ R).card : ℤ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp [intDarts]
    · intro v₁ _ v₂ _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  have hcard4 : ∀ (P : Fin 4 → Prop) [DecidablePred P],
      ((Finset.univ.filter P).card : ℤ) =
        (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
        (if P 2 then 1 else 0) + (if P 3 then 1 else 0) := fun P _ ↦ by
    rw [← Finset.sum_boole, Fin.sum_univ_four]
  have hpt : ∀ v : dartVert (medialRot M),
      4 * ind (IsMedInterior M R) v -
        2 * ((Finset.univ.filter fun p : D × Bool ↦
          dartVertMk (medialRot M) p = v ∧ medialFaceOf M p ∈ R ∧
            medialFaceOf M (medialInv M p) ∈ R).card : ℤ) +
        ((Finset.univ.filter fun p : D × Bool ↦
          dartVertMk (medialRot M) p = v ∧ medialFaceOf M p ∈ R).card : ℤ) =
      ind (IsMedCorner M R) v - ind (IsMedReflex M R) v + 2 * ind (IsMedPinch M R) v := by
    intro v
    obtain ⟨p, rfl⟩ := dartVert_exists_rep _ v
    let e : Fin 4 → D × Bool := fun k ↦ (medialRot M ^ k.1) p
    have he_inj : Function.Injective e := medialRot_four_distinct M p
    have hcard_f : ∀ (Q : D × Bool → Prop) [DecidablePred Q]
        [DecidablePred fun q : D × Bool ↦
          dartVertMk (medialRot M) q = dartVertMk (medialRot M) p ∧ Q q],
        (Finset.univ.filter fun q : D × Bool ↦
          dartVertMk (medialRot M) q = dartVertMk (medialRot M) p ∧ Q q).card =
        (Finset.univ.filter fun k : Fin 4 ↦ Q (e k)).card := fun Q _ _ ↦ by
      rw [← Finset.card_image_of_injective _ he_inj]
      congr 1; ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hq, hQq⟩
        rcases (medialRot_orbit_eq M p q).mp (dartVertMk_eq_iff.mp hq.symm) with
          rfl | rfl | rfl | rfl
        · exact ⟨0, hQq, rfl⟩
        · exact ⟨1, hQq, by simp [e]⟩
        · exact ⟨2, hQq, rfl⟩
        · exact ⟨3, hQq, rfl⟩
      · rintro ⟨k, hQk, rfl⟩
        exact ⟨dartVertMk_pow (medialRot M) k.1 p, hQk⟩
    rw [hcard_f (fun q ↦ medialFaceOf M q ∈ R ∧ medialFaceOf M (medialInv M q) ∈ R),
      hcard_f (fun q ↦ medialFaceOf M q ∈ R)]
    have he0 : e 0 = p := by simp [e]
    have he1 : e 1 = medialRot M p := by simp [e]
    have he2 : e 2 = (medialRot M ^ 2) p := rfl
    have he3 : e 3 = (medialRot M ^ 3) p := rfl
    have hinv_e : ∀ k : Fin 4,
        medialFaceOf M (medialInv M (e k)) = medialFaceOf M (e (k + 3)) := fun k ↦ by
      rw [medialFaceOf_medialInv, ← medialRot_pow_three]
      congr 1
      have hs := medialRot_pow_step M p
      rcases k with ⟨k, hk⟩
      interval_cases k
      · exact (show (medialRot M ^ 3) (e 0) = e 3 by rw [he0, he3])
      · exact (show (medialRot M ^ 3) (e 1) = e 0 by rw [he1, he0]; exact hs.2.2.2.2.2.2.1)
      · exact (show (medialRot M ^ 3) (e 2) = e 1 by rw [he2, he1]; exact hs.2.2.2.2.2.2.2.1)
      · exact (show (medialRot M ^ 3) (e 3) = e 2 by rw [he3, he2]; exact hs.2.2.2.2.2.2.2.2)
    have hch := medVert_char_pred M R p
    have hint_ch := isMedInterior_iff_four M R p
    simp only [ind, hint_ch, hch.1, hch.2.2.1, hch.2.2.2, hinv_e]
    rw [hcard4, hcard4]
    rw [show (0 : Fin 4) + 3 = 3 from rfl, show (1 : Fin 4) + 3 = 0 from rfl,
      show (2 : Fin 4) + 3 = 1 from rfl, show (3 : Fin 4) + 3 = 2 from rfl]
    simp only [he0, he1, he2, he3]
    have hpt_bool : ∀ (a0 a1 a2 a3 : Prop) [Decidable a0] [Decidable a1]
        [Decidable a2] [Decidable a3],
        4 * (if a0 ∧ a1 ∧ a2 ∧ a3 then (1 : ℤ) else 0) -
          2 * (((if a0 ∧ a3 then 1 else 0) + (if a1 ∧ a0 then 1 else 0)) +
            (if a2 ∧ a1 then 1 else 0) + (if a3 ∧ a2 then 1 else 0)) +
          (((if a0 then 1 else 0) + (if a1 then 1 else 0)) +
            (if a2 then 1 else 0) + (if a3 then 1 else 0)) =
        (if (a0 ∧ ¬a1 ∧ ¬a2 ∧ ¬a3) ∨ (¬a0 ∧ a1 ∧ ¬a2 ∧ ¬a3) ∨
            (¬a0 ∧ ¬a1 ∧ a2 ∧ ¬a3) ∨ (¬a0 ∧ ¬a1 ∧ ¬a2 ∧ a3) then 1 else 0) -
        (if (a0 ∧ a1 ∧ a2 ∧ ¬a3) ∨ (¬a0 ∧ a1 ∧ a2 ∧ a3) ∨
            (a0 ∧ ¬a1 ∧ a2 ∧ a3) ∨ (a0 ∧ a1 ∧ ¬a2 ∧ a3) then 1 else 0) +
        2 * (if (a0 ∧ ¬a1 ∧ a2 ∧ ¬a3) ∨ (¬a0 ∧ a1 ∧ ¬a2 ∧ a3) then 1 else 0) := by
      intro a0 a1 a2 a3 _ _ _ _
      by_cases h0 : a0 <;> by_cases h1 : a1 <;> by_cases h2 : a2 <;> by_cases h3 : a3 <;>
        simp [h0, h1, h2, h3]
    exact hpt_bool _ _ _ _
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ ↦ hpt v
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsum_ind, ← hdarts_vert, ← hint_vert] at hsum
  have hcurv : regionCurvature M R = 4 * (R.card : ℤ) - (dartsIn.card : ℤ) := by
    rw [regionCurvature, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm,
      hdarts_sum]
  rw [regionEulerCap, cornerCount, reflexCount, pinchCount, interiorVertCount] at *
  linarith

/-- A region `R` is **locally convex** if it has no reflex corners (`V₃ = 0`) and no pinch
vertices (`V₂opp = 0`). -/
def IsLocallyConvex (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) : Prop :=
  reflexCount M R = 0 ∧ pinchCount M R = 0

/-- A **medial lens** is a nonempty proper locally convex region `R` with at most $2$ convex corners
and total boundary-plus-interior curvature at least $4$. -/
def IsLens (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) : Prop :=
  R.Nonempty ∧ R ≠ medAllFaces M ∧ IsLocallyConvex M R ∧
    cornerCount M R ≤ 2 ∧ 4 ≤ regionCurvature M R + (cornerCount M R : ℤ)

/-- Mirror-duality bijection `M.Vert ⊕ M.Face ≃ M.dual.Vert ⊕ M.dual.Face`. -/
noncomputable def dualFaceSwap (M : PolyhedralMap D) :
    M.Vert ⊕ M.Face ≃ M.dual.Vert ⊕ M.dual.Face :=
  (Equiv.sumCongr M.dualFaceEquiv.symm (Equiv.refl M.Face)).trans (Equiv.sumComm _ _)

@[simp]
theorem dualFaceSwap_inl (M : PolyhedralMap D) (v : M.Vert) :
    dualFaceSwap M (Sum.inl v) = Sum.inr (M.dualFaceEquiv.symm v) := rfl

@[simp]
theorem dualFaceSwap_inr (M : PolyhedralMap D) (f : M.Face) :
    dualFaceSwap M (Sum.inr f) = Sum.inl f := rfl

/-- Mirror-duality dart swap `(d, b) ↦ (d, !b)` reversing `medialRot` and transporting
`medialFaceOf` to `M.dual`. -/
def dualDartSwap : (D × Bool) ≃ (D × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl
  right_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl

theorem dualDartSwap_medialRot (M : PolyhedralMap D) (p : D × Bool) :
    dualDartSwap (medialRot M p) = (medialRot M.dual)⁻¹ (dualDartSwap p) := by
  rcases p with ⟨d, b⟩; cases b <;> rfl

theorem medialFaceOf_dual_dualDartSwap (M : PolyhedralMap D) (p : D × Bool) :
    medialFaceOf M.dual (dualDartSwap p) = dualFaceSwap M (medialFaceOf M p) := by
  rcases p with ⟨d, b⟩
  cases b
  · simp only [dualDartSwap, Equiv.coe_fn_mk, Bool.not_false, medialFaceOf_true,
      medialFaceOf_false, dualFaceSwap_inl]
    congr 1
    exact M.dualFaceEquiv.injective (by rw [M.dualFaceEquiv_faceOf, Equiv.apply_symm_apply])
  · rfl

theorem medialFaceSize_dualFaceSwap (M : PolyhedralMap D) (x : M.Vert ⊕ M.Face) :
    medialFaceSize M.dual (dualFaceSwap M x) = medialFaceSize M x := by
  rw [← card_medialFace_darts, ← card_medialFace_darts]
  have hbij : Set.BijOn dualDartSwap {p : D × Bool | medialFaceOf M p = x}
      {q : D × Bool | medialFaceOf M.dual q = dualFaceSwap M x} := by
    refine ⟨fun p hp ↦ ?_, fun _ _ _ _ h ↦ dualDartSwap.injective h, fun q hq ↦ ?_⟩
    · simp only [Set.mem_ofPred] at hp ⊢
      rw [medialFaceOf_dual_dualDartSwap, hp]
    · refine ⟨dualDartSwap q, ?_, dualDartSwap.apply_symm_apply q⟩
      simp only [Set.mem_ofPred] at hq ⊢
      apply (dualFaceSwap M).injective
      rw [← medialFaceOf_dual_dualDartSwap]
      simpa [dualDartSwap] using hq
  exact hbij.ncard_eq.symm

/-- Mirror duality preserves corner, reflex, and pinch counts, curvature, and `IsLens`. -/
theorem isLens_dual_map (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    let R' := R.map (dualFaceSwap M).toEmbedding
    cornerCount M.dual R' = cornerCount M R ∧
    reflexCount M.dual R' = reflexCount M R ∧
    pinchCount M.dual R' = pinchCount M R ∧
    regionCurvature M.dual R' = regionCurvature M R ∧
    (IsLens M.dual R' ↔ IsLens M R) := by
  intro R'
  have hmem : ∀ p : D × Bool,
      medialFaceOf M.dual (dualDartSwap p) ∈ R' ↔ medialFaceOf M p ∈ R := fun p ↦ by
    rw [medialFaceOf_dual_dualDartSwap]
    simp [R']
  have hρk : ∀ (k : ℕ) (p : D × Bool),
      dualDartSwap ((medialRot M ^ k) p) = ((medialRot M.dual)⁻¹ ^ k) (dualDartSwap p) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro p
      rw [pow_succ', Perm.mul_apply, dualDartSwap_medialRot, ih, pow_succ', Perm.mul_apply]
  have hinv_p : ∀ p : D × Bool,
      (medialRot M.dual)⁻¹ p = (medialRot M.dual ^ 3) p ∧
      ((medialRot M.dual)⁻¹ ^ 2) p = (medialRot M.dual ^ 2) p ∧
      ((medialRot M.dual)⁻¹ ^ 3) p = medialRot M.dual p := fun p ↦ by
    have h3 : (medialRot M.dual)⁻¹ = medialRot M.dual ^ 3 := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', medialRot_pow_four]
    refine ⟨congrArg (fun g : Perm _ ↦ g p) h3, ?_, ?_⟩
    · rw [h3, ← pow_mul, show (3 : ℕ) * 2 = 2 + 4 from rfl, pow_add, Perm.mul_apply,
        medialRot_pow_four, Perm.one_apply]
    · rw [h3, ← pow_mul, show (3 : ℕ) * 3 = 1 + 4 + 4 from rfl, pow_add, pow_add, pow_one,
        Perm.mul_apply, Perm.mul_apply, medialRot_pow_four, Perm.one_apply, Perm.one_apply]
  let eV : dartVert (medialRot M) ≃ dartVert (medialRot M.dual) :=
    dartVertEquivOfMap (medialRot M) (fun p ↦ dartVertMk (medialRot M.dual) (dualDartSwap p))
      (fun p ↦ by rw [dualDartSwap_medialRot]; exact dartVertMk_symm_apply _ _)
      (fun v ↦ by
        obtain ⟨q, rfl⟩ := dartVert_exists_rep _ v
        exact ⟨dualDartSwap q, by simp [dualDartSwap]⟩)
      (fun p q h ↦ by
        rw [dartVertMk_eq_iff, medialRot_sameCycle_iff] at h
        rw [medialRot_sameCycle_iff]
        exact h)
  have hvert_eq : ∀ v : dartVert (medialRot M),
      (IsMedCorner M.dual R' (eV v) ↔ IsMedCorner M R v) ∧
      (IsMedReflex M.dual R' (eV v) ↔ IsMedReflex M R v) ∧
      (IsMedPinch M.dual R' (eV v) ↔ IsMedPinch M R v) := fun v ↦ by
    obtain ⟨p, rfl⟩ := dartVert_exists_rep _ v
    have heV : eV (dartVertMk (medialRot M) p) =
        dartVertMk (medialRot M.dual) (dualDartSwap p) := rfl
    rw [heV]
    have h1 := medVert_char_pred M R p
    have h2 := medVert_char_pred M.dual R' (dualDartSwap p)
    dsimp only at h1 h2
    have hm0 := hmem p
    have hm1 := hmem (medialRot M p)
    have hm2 := hmem ((medialRot M ^ 2) p)
    have hm3 := hmem ((medialRot M ^ 3) p)
    rw [dualDartSwap_medialRot, (hinv_p _).1] at hm1
    rw [hρk 2 p, (hinv_p _).2.1] at hm2
    rw [hρk 3 p, (hinv_p _).2.2] at hm3
    rw [h1.1, h2.1, h1.2.2.1, h2.2.2.1, h1.2.2.2, h2.2.2.2, hm0, hm1, hm2, hm3]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro (⟨h0, h3, h2, h1⟩ | ⟨h0, h3, h2, h1⟩ |
        ⟨h0, h3, h2, h1⟩ | ⟨h0, h3, h2, h1⟩)
      · exact Or.inl ⟨h0, h1, h2, h3⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h3⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩))
      · exact Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)
    · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
        ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
      · exact Or.inl ⟨h0, h3, h2, h1⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h0, h3, h2, h1⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h0, h3, h2, h1⟩))
      · exact Or.inr (Or.inl ⟨h0, h3, h2, h1⟩)
    · rintro (⟨h0, h3, h2, h1⟩ | ⟨h0, h3, h2, h1⟩ |
        ⟨h0, h3, h2, h1⟩ | ⟨h0, h3, h2, h1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩))
      · exact Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)
      · exact Or.inl ⟨h0, h1, h2, h3⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h3⟩))
    · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
        ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h0, h3, h2, h1⟩))
      · exact Or.inr (Or.inl ⟨h0, h3, h2, h1⟩)
      · exact Or.inl ⟨h0, h3, h2, h1⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h0, h3, h2, h1⟩))
    · rintro (⟨h0, h3, h2, h1⟩ | ⟨h0, h3, h2, h1⟩)
      · exact Or.inl ⟨h0, h1, h2, h3⟩
      · exact Or.inr ⟨h0, h1, h2, h3⟩
    · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
      · exact Or.inl ⟨h0, h3, h2, h1⟩
      · exact Or.inr ⟨h0, h3, h2, h1⟩
  have hncard_eq : ∀ (P : dartVert (medialRot M) → Prop)
      (Q : dartVert (medialRot M.dual) → Prop),
      (∀ v, Q (eV v) ↔ P v) →
      ({w | Q w} : Set _).ncard = ({v | P v} : Set _).ncard := fun P Q hPQ ↦ by
    have hbij : Set.BijOn eV {v | P v} {w | Q w} :=
      ⟨fun v hv ↦ (hPQ v).mpr hv, fun _ _ _ _ h ↦ eV.injective h,
        fun w hw ↦ ⟨eV.symm w, (hPQ _).mp (by simpa using hw), eV.apply_symm_apply w⟩⟩
    exact hbij.ncard_eq.symm
  have hc : cornerCount M.dual R' = cornerCount M R :=
    hncard_eq _ _ fun v ↦ (hvert_eq v).1
  have hr : reflexCount M.dual R' = reflexCount M R :=
    hncard_eq _ _ fun v ↦ (hvert_eq v).2.1
  have hp : pinchCount M.dual R' = pinchCount M R :=
    hncard_eq _ _ fun v ↦ (hvert_eq v).2.2
  have hcurv : regionCurvature M.dual R' = regionCurvature M R := by
    rw [regionCurvature, regionCurvature, Finset.sum_map]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp [medialFaceSize_dualFaceSwap]
  have hall : R' = medAllFaces M.dual ↔ R = medAllFaces M := by
    constructor
    · intro hEq; ext x
      have hx : dualFaceSwap M x ∈ R' := hEq ▸ mem_medAllFaces M.dual _
      simpa [R'] using hx
    · intro hEq; ext y
      simp only [mem_medAllFaces, iff_true, R', Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨(dualFaceSwap M).symm y, hEq ▸ mem_medAllFaces M _, Equiv.apply_symm_apply _ _⟩
  have hne : R'.Nonempty ↔ R.Nonempty := Finset.map_nonempty
  refine ⟨hc, hr, hp, hcurv, ?_⟩
  simp only [IsLens, IsLocallyConvex, ne_eq, hc, hr, hp, hcurv, hall, hne]

@[simp]
theorem cornerCount_compl (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    cornerCount M (medCompl M R) = reflexCount M R := by
  simp only [cornerCount, reflexCount, isMedCorner_compl_iff]

@[simp]
theorem reflexCount_compl (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    reflexCount M (medCompl M R) = cornerCount M R := by
  simp only [cornerCount, reflexCount, isMedReflex_compl_iff]

@[simp]
theorem pinchCount_compl (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    pinchCount M (medCompl M R) = pinchCount M R := by
  simp only [pinchCount, isMedPinch_compl_iff]

theorem regionCurvature_medAllFaces (M : PolyhedralMap D) :
    regionCurvature M (medAllFaces M) = 8 := by
  classical
  have hgb := discrete_gauss_bonnet M (medAllFaces M)
  have hc0 : cornerCount M (medAllFaces M) = 0 := by
    have hempty :
        ({v : dartVert (medialRot M) | IsMedCorner M (medAllFaces M) v} : Set _) = ∅ := by
      ext v; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, _, _, h1, _, _⟩
      exact h1 (mem_medAllFaces M _)
    rw [cornerCount, hempty, Set.ncard_empty]
  have hr0 : reflexCount M (medAllFaces M) = 0 := by
    have hempty :
        ({v : dartVert (medialRot M) | IsMedReflex M (medAllFaces M) v} : Set _) = ∅ := by
      ext v; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, _, _, _, _, h3⟩
      exact h3 (mem_medAllFaces M _)
    rw [reflexCount, hempty, Set.ncard_empty]
  have hp0 : pinchCount M (medAllFaces M) = 0 := by
    have hempty :
        ({v : dartVert (medialRot M) | IsMedPinch M (medAllFaces M) v} : Set _) = ∅ := by
      ext v; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, _, _, h1, _, _⟩
      exact h1 (mem_medAllFaces M _)
    rw [pinchCount, hempty, Set.ncard_empty]
  have hv4 : interiorVertCount M (medAllFaces M) = orbitCount (medialRot M) := by
    rw [interiorVertCount]
    have huniv : ({v : dartVert (medialRot M) | IsMedInterior M (medAllFaces M) v} : Set _) =
        Set.univ := by
      ext v; simp [IsMedInterior, mem_medAllFaces]
    rw [huniv, Set.ncard_univ, orbitCount_def]
    rfl
  have he : interiorEdgeCount M (medAllFaces M) = involutionEdgeCount (medialInv M) := by
    have h2 := two_mul_interiorEdgeCount M (medAllFaces M)
    have hpm : IsPerfectMatching (medialInv M) :=
      isPerfectMatching_iff.mpr ⟨medialInv_apply_self M, medialInv_ne_self M⟩
    have h2' := two_mul_involutionEdgeCount_of_isPerfectMatching hpm
    have huniv : ({p : D × Bool | medialFaceOf M p ∈ medAllFaces M ∧
        medialFaceOf M (medialInv M p) ∈ medAllFaces M} : Set _) = Set.univ := by
      ext p; simp [mem_medAllFaces]
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card] at h2
    omega
  have hf : (medAllFaces M).card = orbitCount (medialFaceRot M) := by
    rw [← Set.ncard_coe_finset (medAllFaces M)]
    have huniv : (↑(medAllFaces M) : Set (M.Vert ⊕ M.Face)) = Set.univ := by
      ext x; simp [mem_medAllFaces]
    rw [huniv, Set.ncard_univ, Nat.card_congr (medialFaceEquiv M).symm, orbitCount_def]
    rfl
  have heuler := medial_eulerChar_eq_two M
  rw [dartEulerChar_def] at heuler
  have hmf : medialInv M * medialRot M = medialFaceRot M := rfl
  rw [hmf] at heuler
  rw [regionEulerCap, hv4, he, hf, hc0, hr0, hp0] at hgb
  omega

theorem regionCurvature_add_compl (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    regionCurvature M R + regionCurvature M (medCompl M R) = 8 := by
  classical
  rw [regionCurvature, regionCurvature, ← Finset.sum_union (by
    exact Finset.disjoint_left.mpr fun x hx hc ↦ (mem_medCompl M R x).mp hc hx)]
  have hun : R ∪ medCompl M R = medAllFaces M := by
    ext x
    simp only [Finset.mem_union, mem_medCompl, mem_medAllFaces, iff_true]
    exact em _
  rw [hun]
  exact regionCurvature_medAllFaces M

end PolyhedralMedial

end SimpleGraph
