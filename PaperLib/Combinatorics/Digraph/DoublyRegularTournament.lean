module

public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Basic

/-!
# Doubly Regular Tournaments and Duval's Doubling Construction

This module develops doubly regular tournaments (`Digraph.IsDoublyRegularTournament`), a
two-layer block matrix calculus (`Digraph.twoLayerBlock`), and Duval's doubling construction
(`Digraph.doublingDigraph`), which produces proper directed strongly regular graphs (DSRGs) with
parameters `(8 * q + 6, 4 * q + 2, 2 * q + 1, 2 * q, 2 * q + 1)` from doubly regular tournaments
of parameter `q`.
-/

public section

namespace Digraph

open Digraph Finset Function
open PaperLib.Digraph (adjMatrix adjMatrix_apply)
open scoped Matrix

/-! ### 1. Doubly Regular Tournaments -/

section DoublyRegularTournament
variable {V : Type*} [Fintype V]

/-- A digraph `T` on a finite vertex type `V` is a *doubly regular tournament* with parameter
`q : ℕ` if `V` is nonempty, `T` is a `(2 * q + 1)`-regular tournament, and every pair of
distinct vertices has `q` common out-neighbors. -/
@[expose] def IsDoublyRegularTournament (T : Digraph V) (q : ℕ) : Prop :=
  Nonempty V ∧ T.IsTournament ∧ T.IsRegularOfDegree (2 * q + 1) ∧
    ∀ x y : V, x ≠ y → (T.outNeighborSet x ∩ T.outNeighborSet y).ncard = q

/-- Definitional unfolding of `Digraph.IsDoublyRegularTournament`. -/
lemma isDoublyRegularTournament_def (T : Digraph V) (q : ℕ) :
    T.IsDoublyRegularTournament q =
      (Nonempty V ∧ T.IsTournament ∧ T.IsRegularOfDegree (2 * q + 1) ∧
        ∀ x y : V, x ≠ y → (T.outNeighborSet x ∩ T.outNeighborSet y).ncard = q) := rfl

/-- Characterization of `Digraph.IsDoublyRegularTournament`. -/
@[simp, grind =] theorem isDoublyRegularTournament_iff {T : Digraph V} {q : ℕ} :
    T.IsDoublyRegularTournament q ↔
      Nonempty V ∧ T.IsTournament ∧ T.IsRegularOfDegree (2 * q + 1) ∧
        ∀ x y : V, x ≠ y → (T.outNeighborSet x ∩ T.outNeighborSet y).ncard = q := .rfl

namespace IsDoublyRegularTournament
variable {T : Digraph V} {q : ℕ}

/-- The vertex type of a doubly regular tournament is nonempty. -/
theorem nonempty (h : T.IsDoublyRegularTournament q) : Nonempty V := h.1

/-- Every doubly regular tournament is a tournament. -/
theorem isTournament (h : T.IsDoublyRegularTournament q) : T.IsTournament := h.2.1

/-- Every doubly regular tournament is loopless. -/
theorem isLoopless (h : T.IsDoublyRegularTournament q) : T.IsLoopless := h.isTournament.isLoopless

/-- Every doubly regular tournament is oriented (asymmetric). -/
theorem isOriented (h : T.IsDoublyRegularTournament q) : T.IsOriented := h.isTournament.isOriented

/-- A doubly regular tournament with parameter `q` is `(2 * q + 1)`-regular. -/
theorem isRegularOfDegree (h : T.IsDoublyRegularTournament q) :
    T.IsRegularOfDegree (2 * q + 1) := h.2.2.1

/-- Every vertex in a doubly regular tournament with parameter `q` has outdegree `2 * q + 1`. -/
theorem outDegree_eq (h : T.IsDoublyRegularTournament q) (x : V) :
    T.outDegree x = 2 * q + 1 := h.isRegularOfDegree.outDegree_eq x

/-- Every vertex in a doubly regular tournament with parameter `q` has indegree `2 * q + 1`. -/
theorem inDegree_eq (h : T.IsDoublyRegularTournament q) (x : V) :
    T.inDegree x = 2 * q + 1 := h.isRegularOfDegree.inDegree_eq x

/-- Any two distinct vertices in a doubly regular tournament have `q` common out-neighbors. -/
theorem ncard_inter_outNeighborSet (h : T.IsDoublyRegularTournament q) {x y : V} (hne : x ≠ y) :
    (T.outNeighborSet x ∩ T.outNeighborSet y).ncard = q := h.2.2.2 x y hne

/-- A doubly regular tournament with parameter `q` has `4 * q + 3` vertices. -/
theorem card_eq (h : T.IsDoublyRegularTournament q) : Fintype.card V = 4 * q + 3 := by
  obtain ⟨x⟩ := h.nonempty
  have hdeg := h.isTournament.outDegree_add_inDegree x
  rw [h.outDegree_eq x, h.inDegree_eq x] at hdeg; omega

/-- Over any semiring `R`, `A * J = (2 * q + 1) • J` for a doubly regular tournament. -/
theorem adjMatrix_mul_allOnes (h : T.IsDoublyRegularTournament q) (R : Type*) [Semiring R] :
    adjMatrix T R * AssociationScheme.allOnes V R =
      ((2 * q + 1 : ℕ) : R) • AssociationScheme.allOnes V R :=
  PaperLib.Digraph.IsRegularOfDegree.adjMatrix_mul_allOnes h.isRegularOfDegree R

/-- Over any semiring `R`, `J * A = (2 * q + 1) • J` for a doubly regular tournament. -/
theorem allOnes_mul_adjMatrix (h : T.IsDoublyRegularTournament q) (R : Type*) [Semiring R] :
    AssociationScheme.allOnes V R * adjMatrix T R =
      ((2 * q + 1 : ℕ) : R) • AssociationScheme.allOnes V R :=
  PaperLib.Digraph.IsRegularOfDegree.allOnes_mul_adjMatrix h.isRegularOfDegree R

/-- Over any ring `R`, the adjacency matrix of a doubly regular tournament satisfies
`A + Aᵀ = J - 1`. -/
theorem adjMatrix_add_transpose [DecidableEq V] (h : T.IsDoublyRegularTournament q)
    (R : Type*) [Ring R] :
    adjMatrix T R + (adjMatrix T R)ᵀ = AssociationScheme.allOnes V R - 1 := by
  classical
  ext u v
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.sub_apply,
    AssociationScheme.allOnes_apply, Matrix.one_apply, adjMatrix_apply]
  by_cases huv : u = v
  · subst huv; simp [h.isLoopless.not_adj_self u]
  · by_cases hadj : T.Adj u v
    · simp [huv, hadj, h.isOriented.not_adj_symm hadj]
    · simp [huv, hadj, (h.isTournament.adj_iff_not_adj (Ne.symm huv)).mpr hadj]

/-- Over any semiring `R`, `A * Aᵀ = (q + 1) • 1 + q • J` for a doubly regular tournament. -/
theorem adjMatrix_mul_transpose [DecidableEq V] (h : T.IsDoublyRegularTournament q)
    (R : Type*) [Semiring R] :
    adjMatrix T R * (adjMatrix T R)ᵀ =
      ((q + 1 : ℕ) : R) • (1 : Matrix V V R) + (q : R) • AssociationScheme.allOnes V R := by
  ext u v; rw [adjMatrix_mul_transpose_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    AssociationScheme.allOnes_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv; rw [Set.inter_self, ← outDegree_eq_ncard, h.outDegree_eq u]
    simp only [↓reduceIte, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [two_mul]; abel
  · rw [h.ncard_inter_outNeighborSet huv]; simp [huv]

/-- Every doubly regular tournament with parameter `q` is a directed strongly regular graph with
parameters `(4 * q + 3, 2 * q + 1, 0, q, q + 1)`. -/
theorem isDSRGWith (h : T.IsDoublyRegularTournament q) :
    PaperLib.Digraph.IsDSRGWith T (4 * q + 3) (2 * q + 1) 0 q (q + 1) := by
  have hdisj_lr : ∀ x y : V, Disjoint (T.outNeighborSet x ∩ T.inNeighborSet y)
      (T.outNeighborSet x ∩ T.outNeighborSet y) := fun x y ↦
    Set.disjoint_left.mpr fun w ⟨_, hwy⟩ ⟨_, hyw⟩ ↦ h.isOriented.not_adj_symm hwy hyw
  refine ⟨h.card_eq, h.isLoopless, h.isRegularOfDegree, fun x ↦ ?_, fun x y hxy hadj ↦ ?_,
    fun x y hxy hna ↦ ?_⟩
  · have hemp : T.outNeighborSet x ∩ T.inNeighborSet x = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hxw, hwx⟩ ↦ h.isOriented.not_adj_symm hxw hwx
    rw [hemp, Set.ncard_empty]
  · have hpart : T.outNeighborSet x =
        insert y ((T.outNeighborSet x ∩ T.inNeighborSet y) ∪
          (T.outNeighborSet x ∩ T.outNeighborSet y)) := by
      ext w; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_inter_iff,
        mem_outNeighborSet_iff, mem_inNeighborSet_iff]
      refine ⟨fun hxw ↦ ?_, ?_⟩
      · by_cases hwy : w = y
        · exact .inl hwy
        · exact .inr ((h.isTournament.adj_or_adj hwy).imp (fun h' ↦ ⟨hxw, h'⟩)
            fun h' ↦ ⟨hxw, h'⟩)
      · rintro (rfl | ⟨hxw, _⟩ | ⟨hxw, _⟩); exacts [hadj, hxw, hxw]
    have hdisj_y : y ∉ (T.outNeighborSet x ∩ T.inNeighborSet y) ∪
        (T.outNeighborSet x ∩ T.outNeighborSet y) := by
      rintro (⟨_, hyy⟩ | ⟨_, hyy⟩) <;> exact h.isLoopless.not_adj_self y hyy
    have hcard := congrArg Set.ncard hpart
    rw [← outDegree_eq_ncard, h.outDegree_eq x,
      Set.ncard_insert_of_notMem hdisj_y (Set.toFinite _),
      Set.ncard_union_eq (hdisj_lr x y) (Set.toFinite _) (Set.toFinite _),
      h.ncard_inter_outNeighborSet hxy] at hcard
    omega
  · have hpart : T.outNeighborSet x =
        (T.outNeighborSet x ∩ T.inNeighborSet y) ∪ (T.outNeighborSet x ∩ T.outNeighborSet y) := by
      ext w; simp only [Set.mem_union, Set.mem_inter_iff, mem_outNeighborSet_iff,
        mem_inNeighborSet_iff]
      refine ⟨fun hxw ↦ ?_, fun hw ↦ hw.elim And.left And.left⟩
      have hwy : w ≠ y := fun heq ↦ hna (heq ▸ hxw)
      exact (h.isTournament.adj_or_adj hwy).imp (fun h' ↦ ⟨hxw, h'⟩) fun h' ↦ ⟨hxw, h'⟩
    have hcard := congrArg Set.ncard hpart
    rw [← outDegree_eq_ncard, h.outDegree_eq x,
      Set.ncard_union_eq (hdisj_lr x y) (Set.toFinite _) (Set.toFinite _),
      h.ncard_inter_outNeighborSet hxy] at hcard
    omega

/-- Over any semiring `R`, `A * A = q • A + (q + 1) • Aᵀ` for a doubly regular tournament. -/
theorem adjMatrix_sq (h : T.IsDoublyRegularTournament q) (R : Type*) [Semiring R] :
    adjMatrix T R * adjMatrix T R =
      (q : R) • adjMatrix T R + ((q + 1 : ℕ) : R) • (adjMatrix T R)ᵀ := by
  classical
  have hdsrg := h.isDSRGWith
  ext u v; rw [PaperLib.Digraph.adjMatrix_mul_adjMatrix_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, adjMatrix_apply,
    smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    have hemp : T.outNeighborSet u ∩ T.inNeighborSet u = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w ⟨huw, hwu⟩ ↦ h.isOriented.not_adj_symm huw hwu
    simp [hemp, h.isLoopless.not_adj_self u]
  · by_cases hadj : T.Adj u v
    · simp [hdsrg.ncard_inter_of_adj hadj, hadj, h.isOriented.not_adj_symm hadj]
    · simp [hdsrg.ncard_inter_of_not_adj huv hadj, hadj,
        (h.isTournament.adj_iff_not_adj (Ne.symm huv)).mpr hadj]

/-- Over any semiring `R`, `Aᵀ * A = (q + 1) • 1 + q • J` for a doubly regular tournament. -/
theorem transpose_mul_adjMatrix [DecidableEq V] (h : T.IsDoublyRegularTournament q)
    (R : Type*) [Semiring R] :
    (adjMatrix T R)ᵀ * adjMatrix T R =
      ((q + 1 : ℕ) : R) • (1 : Matrix V V R) + (q : R) • AssociationScheme.allOnes V R := by
  have hZ : (adjMatrix T ℤ)ᵀ * adjMatrix T ℤ =
      ((q + 1 : ℕ) : ℤ) • (1 : Matrix V V ℤ) + (q : ℤ) • AssociationScheme.allOnes V ℤ := by
    have hadd : (adjMatrix T ℤ)ᵀ = AssociationScheme.allOnes V ℤ - 1 - adjMatrix T ℤ :=
      eq_sub_of_add_eq' (h.adjMatrix_add_transpose ℤ)
    calc
      (adjMatrix T ℤ)ᵀ * adjMatrix T ℤ
          = (AssociationScheme.allOnes V ℤ - 1 - adjMatrix T ℤ) * adjMatrix T ℤ := by rw [hadd]
      _ = AssociationScheme.allOnes V ℤ * adjMatrix T ℤ - adjMatrix T ℤ -
            adjMatrix T ℤ * adjMatrix T ℤ := by simp only [sub_mul, one_mul]
      _ = ((2 * q + 1 : ℕ) : ℤ) • AssociationScheme.allOnes V ℤ -
            ((q + 1 : ℕ) : ℤ) • (adjMatrix T ℤ + (adjMatrix T ℤ)ᵀ) := by
          rw [h.allOnes_mul_adjMatrix ℤ, h.adjMatrix_sq ℤ]
          ext x y; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          push_cast; ring
      _ = ((q + 1 : ℕ) : ℤ) • (1 : Matrix V V ℤ) + (q : ℤ) • AssociationScheme.allOnes V ℤ := by
          rw [h.adjMatrix_add_transpose ℤ]
          ext x y; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          push_cast; ring
  ext u v
  have hZuv := congr_fun (congr_fun hZ u) v
  rw [transpose_mul_adjMatrix_apply] at hZuv ⊢
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    AssociationScheme.allOnes_apply, smul_eq_mul] at hZuv ⊢
  have hN : (T.inNeighborSet u ∩ T.inNeighborSet v).ncard = (if u = v then q + 1 else 0) + q := by
    apply Nat.cast_injective (R := ℤ)
    rw [hZuv]; split_ifs <;> push_cast <;> ring
  rw [hN]; split_ifs <;> simp [Nat.cast_add]

/-- Arc reversal preserves doubly regular tournaments. -/
theorem reverse (h : T.IsDoublyRegularTournament q) : T.reverse.IsDoublyRegularTournament q := by
  classical
  refine ⟨h.nonempty, isTournament_reverse_iff.mpr h.isTournament,
    isRegularOfDegree_reverse_iff.mpr h.isRegularOfDegree, fun x y hxy ↦ ?_⟩
  have hmat := congr_fun (congr_fun (h.transpose_mul_adjMatrix ℕ) x) y
  rw [transpose_mul_adjMatrix_apply] at hmat
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy,
    AssociationScheme.allOnes_apply, smul_eq_mul, mul_zero, mul_one, zero_add] at hmat
  exact hmat

end IsDoublyRegularTournament
end DoublyRegularTournament

section DoublyRegularGlobal
variable {V : Type*} [Fintype V]

/-- Arc reversal preserves and reflects `Digraph.IsDoublyRegularTournament`. -/
theorem isDoublyRegularTournament_reverse_iff {T : Digraph V} {q : ℕ} :
    T.reverse.IsDoublyRegularTournament q ↔ T.IsDoublyRegularTournament q :=
  ⟨fun h ↦ by simpa using h.reverse, IsDoublyRegularTournament.reverse⟩

/-- Digraph isomorphisms preserve and reflect `Digraph.IsDoublyRegularTournament`. -/
theorem Iso.isDoublyRegularTournament_iff {W : Type*} [Fintype W] {T : Digraph V}
    {E : Digraph W} (φ : T.Iso E) {q : ℕ} :
    T.IsDoublyRegularTournament q ↔ E.IsDoublyRegularTournament q := by
  have himg : ∀ x y : V,
      E.outNeighborSet (φ x) ∩ E.outNeighborSet (φ y) =
        φ '' (T.outNeighborSet x ∩ T.outNeighborSet y) := fun x y ↦ by
    ext w; refine ⟨fun ⟨hxw, hyw⟩ ↦ ?_, ?_⟩
    · obtain ⟨z, rfl⟩ := φ.surjective w
      exact ⟨z, ⟨φ.map_rel_iff.mp hxw, φ.map_rel_iff.mp hyw⟩, rfl⟩
    · rintro ⟨z, ⟨hxz, hyz⟩, rfl⟩; exact ⟨φ.map_rel_iff.mpr hxz, φ.map_rel_iff.mpr hyz⟩
  refine ⟨fun h ↦ ⟨(Equiv.nonempty_congr φ.toEquiv).mp h.nonempty,
      φ.isTournament_iff.mp h.isTournament, φ.isRegularOfDegree_iff.mp h.isRegularOfDegree,
      fun u v huv ↦ ?_⟩,
    fun h ↦ ⟨(Equiv.nonempty_congr φ.toEquiv).mpr h.nonempty,
      φ.isTournament_iff.mpr h.isTournament, φ.isRegularOfDegree_iff.mpr h.isRegularOfDegree,
      fun x y hxy ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := φ.surjective u; obtain ⟨y, rfl⟩ := φ.surjective v
    rw [himg, Set.ncard_image_of_injective _ φ.injective]
    exact h.ncard_inter_outNeighborSet fun hxy ↦ huv (congrArg φ hxy)
  · rw [← Set.ncard_image_of_injective (T.outNeighborSet x ∩ T.outNeighborSet y) φ.injective,
      ← himg]
    exact h.ncard_inter_outNeighborSet (φ.injective.ne hxy)

/-- Matrix characterization of doubly regular tournaments over any characteristic-zero ring `R`. -/
theorem isDoublyRegularTournament_iff_matrix_eq [DecidableEq V] {T : Digraph V} {q : ℕ}
    (R : Type*) [Ring R] [CharZero R] :
    T.IsDoublyRegularTournament q ↔
      Nonempty V ∧
        adjMatrix T R + (adjMatrix T R)ᵀ = AssociationScheme.allOnes V R - 1 ∧
        adjMatrix T R * (adjMatrix T R)ᵀ =
          ((q + 1 : ℕ) : R) • (1 : Matrix V V R) + (q : R) • AssociationScheme.allOnes V R := by
  refine ⟨fun h ↦ ⟨h.nonempty, h.adjMatrix_add_transpose R, h.adjMatrix_mul_transpose R⟩, ?_⟩
  rintro ⟨hne, hadd, hmul⟩
  have htourn : T.IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨fun v hv ↦ ?_, fun u v huv ↦ ?_⟩
    · have hvv := congr_fun (congr_fun hadd v) v
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.sub_apply,
        AssociationScheme.allOnes_apply, Matrix.one_apply_eq, sub_self,
        adjMatrix_apply_of_adj hv] at hvv
      exact two_ne_zero (α := R) (by rw [← one_add_one_eq_two]; exact hvv)
    · have huv_eq := congr_fun (congr_fun hadd u) v
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.sub_apply,
        AssociationScheme.allOnes_apply, Matrix.one_apply_ne huv, sub_zero] at huv_eq
      refine ⟨fun hadj hba ↦ ?_, fun hna ↦ ?_⟩
      · rw [adjMatrix_apply_of_adj hadj, adjMatrix_apply_of_adj hba] at huv_eq; simp at huv_eq
      · by_contra hnba
        rw [adjMatrix_apply_of_not_adj hna, adjMatrix_apply_of_not_adj hnba, add_zero] at huv_eq
        exact zero_ne_one (α := R) huv_eq
  have hout : ∀ u : V, T.outDegree u = 2 * q + 1 := fun u ↦ by
    have huu := congr_fun (congr_fun hmul u) u
    rw [adjMatrix_mul_transpose_apply, Set.inter_self, ← outDegree_eq_ncard] at huu
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      AssociationScheme.allOnes_apply, smul_eq_mul, mul_one] at huu
    refine Nat.cast_injective (R := R) (huu.trans ?_)
    push_cast; rw [two_mul]; abel
  have hin : ∀ u : V, T.inDegree u = 2 * q + 1 := fun u ↦ by
    have hsum := T.sum_outDegree_eq_sum_inDegree
    have hin_c : ∀ w : V, T.inDegree w = Fintype.card V - 1 - (2 * q + 1) := fun w ↦ by
      have := htourn.outDegree_add_inDegree w; rw [hout w] at this; omega
    simp only [hout, hin_c, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    have hcard_eq := Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr hne) hsum
    rw [hin_c u, ← hcard_eq]
  refine ⟨hne, htourn, fun u ↦ ⟨hout u, hin u⟩, fun x y hxy ↦ ?_⟩
  have hxy_eq := congr_fun (congr_fun hmul x) y
  rw [adjMatrix_mul_transpose_apply] at hxy_eq
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy,
    AssociationScheme.allOnes_apply, smul_eq_mul, mul_zero, mul_one, zero_add] at hxy_eq
  exact Nat.cast_injective hxy_eq

/-- Any regular tournament on a nontrivial finite vertex type whose distinct vertex pairs all have
`q` common out-neighbors is a doubly regular tournament with parameter `q`. -/
theorem isDoublyRegularTournament_of_isRegularTournament [Nontrivial V] {T : Digraph V} {q : ℕ}
    (hT : T.IsTournament) (hreg : ∃ d, T.IsRegularOfDegree d)
    (hinter : ∀ x y : V, x ≠ y → (T.outNeighborSet x ∩ T.outNeighborSet y).ncard = q) :
    T.IsDoublyRegularTournament q := by
  classical
  obtain ⟨d, hd⟩ := hreg
  obtain ⟨x₀⟩ := ‹Nontrivial V›.to_nonempty
  have hcard_nontriv : 1 < Fintype.card V := Fintype.one_lt_card
  have hdeg_card : d + d = Fintype.card V - 1 := by
    have hsum := hT.outDegree_add_inDegree x₀
    rwa [hd.outDegree_eq x₀, hd.inDegree_eq x₀] at hsum
  have hd_pos : 0 < d := by omega
  have hAAT : adjMatrix T ℤ * (adjMatrix T ℤ)ᵀ =
      ((d : ℤ) - q) • (1 : Matrix V V ℤ) + (q : ℤ) • AssociationScheme.allOnes V ℤ := by
    ext u v; rw [adjMatrix_mul_transpose_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      AssociationScheme.allOnes_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; rw [Set.inter_self, ← outDegree_eq_ncard, hd.outDegree_eq u]; simp
    · rw [hinter u v huv]; simp [huv]
  have hJA : AssociationScheme.allOnes V ℤ * (adjMatrix T ℤ)ᵀ =
      (d : ℤ) • AssociationScheme.allOnes V ℤ := by
    calc
      AssociationScheme.allOnes V ℤ * (adjMatrix T ℤ)ᵀ
          = (AssociationScheme.allOnes V ℤ)ᵀ * (adjMatrix T ℤ)ᵀ := by
              rw [AssociationScheme.transpose_allOnes]
      _ = (adjMatrix T ℤ * AssociationScheme.allOnes V ℤ)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = ((d : ℤ) • AssociationScheme.allOnes V ℤ)ᵀ := by
            rw [PaperLib.Digraph.IsRegularOfDegree.adjMatrix_mul_allOnes hd ℤ]
      _ = (d : ℤ) • AssociationScheme.allOnes V ℤ := by
              rw [Matrix.transpose_smul, AssociationScheme.transpose_allOnes]
  have hL : AssociationScheme.allOnes V ℤ * (adjMatrix T ℤ * (adjMatrix T ℤ)ᵀ) =
      ((d : ℤ) * d) • AssociationScheme.allOnes V ℤ := by
    rw [← Matrix.mul_assoc, PaperLib.Digraph.IsRegularOfDegree.allOnes_mul_adjMatrix hd ℤ,
      smul_mul_assoc, hJA, smul_smul]
  have hR : AssociationScheme.allOnes V ℤ * (adjMatrix T ℤ * (adjMatrix T ℤ)ᵀ) =
      ((d : ℤ) - q + q * Fintype.card V) • AssociationScheme.allOnes V ℤ := by
    rw [hAAT, mul_add, Matrix.mul_smul, mul_one, Matrix.mul_smul,
      PaperLib.Digraph.allOnes_mul_allOnes, smul_smul]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, AssociationScheme.allOnes_apply,
      smul_eq_mul, mul_one]
  have heval := congr_fun (congr_fun (hL.symm.trans hR) x₀) x₀
  simp only [Matrix.smul_apply, AssociationScheme.allOnes_apply, smul_eq_mul, mul_one] at heval
  have hcardZ : (Fintype.card V : ℤ) = 2 * d + 1 := by omega
  rw [hcardZ] at heval
  have hmulZ : (d : ℤ) * (d : ℤ) = (d : ℤ) * (2 * q + 1) := by linarith
  have hd_eq : d = 2 * q + 1 := Nat.cast_injective (R := ℤ)
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne') hmulZ)
  exact ⟨⟨x₀⟩, hT, hd_eq ▸ hd, hinter⟩

end DoublyRegularGlobal

/-! ### 2. Two-Layer Block Matrices -/

section TwoLayerBlock

/-- Construct a block matrix on `V × Fin 2` from four `V × V` blocks `M₀₀`, `M₀₁`, `M₁₀`, `M₁₁`.
-/
@[expose] def twoLayerBlock {V R : Type*} (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix V V R) :
    Matrix (V × Fin 2) (V × Fin 2) R :=
  Matrix.of fun p q ↦
    if p.2 = 0 then (if q.2 = 0 then M₀₀ p.1 q.1 else M₀₁ p.1 q.1)
    else (if q.2 = 0 then M₁₀ p.1 q.1 else M₁₁ p.1 q.1)

/-- Definitional unfolding of `Digraph.twoLayerBlock`. -/
lemma twoLayerBlock_def {V R : Type*} (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix V V R) :
    twoLayerBlock M₀₀ M₀₁ M₁₀ M₁₁ = Matrix.of fun p q ↦
      if p.2 = 0 then (if q.2 = 0 then M₀₀ p.1 q.1 else M₀₁ p.1 q.1)
      else (if q.2 = 0 then M₁₀ p.1 q.1 else M₁₁ p.1 q.1) := rfl

section TwoLayerBlockLemmas
variable {V R : Type*}

/-- Entry `(u, 0), (v, 0)` of `twoLayerBlock M₀₀ M₀₁ M₁₀ M₁₁` equals `M₀₀ u v`. -/
@[simp] theorem twoLayerBlock_apply_zero_zero (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix V V R) (u v : V) :
    twoLayerBlock M₀₀ M₀₁ M₁₀ M₁₁ (u, 0) (v, 0) = M₀₀ u v := rfl

/-- Entry `(u, 0), (v, 1)` of `twoLayerBlock M₀₀ M₀₁ M₁₀ M₁₁` equals `M₀₁ u v`. -/
@[simp] theorem twoLayerBlock_apply_zero_one (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix V V R) (u v : V) :
    twoLayerBlock M₀₀ M₀₁ M₁₀ M₁₁ (u, 0) (v, 1) = M₀₁ u v := rfl

/-- Entry `(u, 1), (v, 0)` of `twoLayerBlock M₀₀ M₀₁ M₁₀ M₁₁` equals `M₁₀ u v`. -/
@[simp] theorem twoLayerBlock_apply_one_zero (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix V V R) (u v : V) :
    twoLayerBlock M₀₀ M₀₁ M₁₀ M₁₁ (u, 1) (v, 0) = M₁₀ u v := rfl

/-- Entry `(u, 1), (v, 1)` of `twoLayerBlock M₀₀ M₀₁ M₁₀ M₁₁` equals `M₁₁ u v`. -/
@[simp] theorem twoLayerBlock_apply_one_one (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix V V R) (u v : V) :
    twoLayerBlock M₀₀ M₀₁ M₁₀ M₁₁ (u, 1) (v, 1) = M₁₁ u v := rfl

/-- Blockwise extensionality for matrices indexed by `V × Fin 2`. -/
theorem twoLayerBlock_ext {M N : Matrix (V × Fin 2) (V × Fin 2) R}
    (h₀₀ : ∀ u v, M (u, 0) (v, 0) = N (u, 0) (v, 0))
    (h₀₁ : ∀ u v, M (u, 0) (v, 1) = N (u, 0) (v, 1))
    (h₁₀ : ∀ u v, M (u, 1) (v, 0) = N (u, 1) (v, 0))
    (h₁₁ : ∀ u v, M (u, 1) (v, 1) = N (u, 1) (v, 1)) : M = N := by
  ext ⟨u, i⟩ ⟨v, j⟩; fin_cases i <;> fin_cases j <;> simp [h₀₀, h₀₁, h₁₀, h₁₁]

/-- Zero block matrix identity for `twoLayerBlock`. -/
@[simp] theorem twoLayerBlock_zero [Zero R] :
    twoLayerBlock (0 : Matrix V V R) 0 0 0 = 0 := by
  apply twoLayerBlock_ext <;> intro u v <;> simp

/-- Identity block matrix identity for `twoLayerBlock`. -/
@[simp] theorem twoLayerBlock_one [DecidableEq V] [Zero R] [One R] :
    twoLayerBlock (1 : Matrix V V R) 0 0 1 = 1 := by
  apply twoLayerBlock_ext <;> intro u v <;> simp [Matrix.one_apply]

/-- All-ones block matrix identity for `twoLayerBlock`. -/
@[simp] theorem twoLayerBlock_allOnes [One R] :
    twoLayerBlock (AssociationScheme.allOnes V R) (AssociationScheme.allOnes V R)
      (AssociationScheme.allOnes V R) (AssociationScheme.allOnes V R) =
      AssociationScheme.allOnes (V × Fin 2) R := by
  apply twoLayerBlock_ext <;> intro u v <;> simp

/-- Blockwise addition for `twoLayerBlock`. -/
theorem twoLayerBlock_add [Add R] (M₀₀ M₀₁ M₁₀ M₁₁ N₀₀ N₀₁ N₁₀ N₁₁ : Matrix V V R) :
    twoLayerBlock M₀₀ M₀₁ M₁₀ M₁₁ + twoLayerBlock N₀₀ N₀₁ N₁₀ N₁₁ =
      twoLayerBlock (M₀₀ + N₀₀) (M₀₁ + N₀₁) (M₁₀ + N₁₀) (M₁₁ + N₁₁) := by
  apply twoLayerBlock_ext <;> intro u v <;> simp

/-- Blockwise subtraction for `twoLayerBlock`. -/
theorem twoLayerBlock_sub [Sub R] (M₀₀ M₀₁ M₁₀ M₁₁ N₀₀ N₀₁ N₁₀ N₁₁ : Matrix V V R) :
    twoLayerBlock M₀₀ M₀₁ M₁₀ M₁₁ - twoLayerBlock N₀₀ N₀₁ N₁₀ N₁₁ =
      twoLayerBlock (M₀₀ - N₀₀) (M₀₁ - N₀₁) (M₁₀ - N₁₀) (M₁₁ - N₁₁) := by
  apply twoLayerBlock_ext <;> intro u v <;> simp

/-- Scalar multiplication for `twoLayerBlock`. -/
theorem twoLayerBlock_smul {S : Type*} [SMul S R] (c : S) (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix V V R) :
    c • twoLayerBlock M₀₀ M₀₁ M₁₀ M₁₁ =
      twoLayerBlock (c • M₀₀) (c • M₀₁) (c • M₁₀) (c • M₁₁) := by
  apply twoLayerBlock_ext <;> intro u v <;> simp

/-- Transpose of a two-layer block matrix. -/
theorem twoLayerBlock_transpose (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix V V R) :
    (twoLayerBlock M₀₀ M₀₁ M₁₀ M₁₁)ᵀ = twoLayerBlock M₀₀ᵀ M₁₀ᵀ M₀₁ᵀ M₁₁ᵀ := by
  apply twoLayerBlock_ext <;> intro u v <;> simp

/-- Entrywise Hadamard product of two-layer block matrices. -/
theorem twoLayerBlock_hadamard [Mul R] (M₀₀ M₀₁ M₁₀ M₁₁ N₀₀ N₀₁ N₁₀ N₁₁ : Matrix V V R) :
    Matrix.hadamard (twoLayerBlock M₀₀ M₀₁ M₁₀ M₁₁) (twoLayerBlock N₀₀ N₀₁ N₁₀ N₁₁) =
      twoLayerBlock (Matrix.hadamard M₀₀ N₀₀) (Matrix.hadamard M₀₁ N₀₁)
        (Matrix.hadamard M₁₀ N₁₀) (Matrix.hadamard M₁₁ N₁₁) := by
  apply twoLayerBlock_ext <;> intro u v <;> simp

/-- Block matrix multiplication for `twoLayerBlock`. -/
theorem twoLayerBlock_mul [Fintype V] [NonUnitalNonAssocSemiring R]
    (A₀₀ A₀₁ A₁₀ A₁₁ B₀₀ B₀₁ B₁₀ B₁₁ : Matrix V V R) :
    twoLayerBlock A₀₀ A₀₁ A₁₀ A₁₁ * twoLayerBlock B₀₀ B₀₁ B₁₀ B₁₁ =
      twoLayerBlock (A₀₀ * B₀₀ + A₀₁ * B₁₀) (A₀₀ * B₀₁ + A₀₁ * B₁₁)
        (A₁₀ * B₀₀ + A₁₁ * B₁₀) (A₁₀ * B₀₁ + A₁₁ * B₁₁) := by
  apply twoLayerBlock_ext <;> intro u v <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]

/-- A two-layer block matrix is a `{0, 1}`-matrix iff all four blocks are `{0, 1}`-matrices. -/
theorem isZeroOneMatrix_twoLayerBlock [Zero R] [One R] (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix V V R) :
    AssociationScheme.IsZeroOneMatrix (twoLayerBlock M₀₀ M₀₁ M₁₀ M₁₁) ↔
      AssociationScheme.IsZeroOneMatrix M₀₀ ∧ AssociationScheme.IsZeroOneMatrix M₀₁ ∧
        AssociationScheme.IsZeroOneMatrix M₁₀ ∧ AssociationScheme.IsZeroOneMatrix M₁₁ := by
  refine ⟨fun h ↦ ⟨fun u v ↦ h (u, 0) (v, 0), fun u v ↦ h (u, 0) (v, 1),
      fun u v ↦ h (u, 1) (v, 0), fun u v ↦ h (u, 1) (v, 1)⟩,
    fun ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ ⟨u, i⟩ ⟨v, j⟩ ↦ ?_⟩
  fin_cases i <;> fin_cases j
  exacts [h₀₀ u v, h₀₁ u v, h₁₀ u v, h₁₁ u v]

end TwoLayerBlockLemmas
end TwoLayerBlock

/-! ### 3. Duval's Doubling Construction -/

section DoublingDigraph

/-- Duval's two-layer doubling digraph of `T : Digraph V` on `V × Fin 2`: vertices `(u, 0)` send
arcs along `T` to both layers, while vertices `(u, 1)` send arcs along `T.reverse` to both
layers. -/
@[expose] def doublingDigraph {V : Type*} (T : Digraph V) : Digraph (V × Fin 2) where
  Adj p q := (p.2 = 0 ∧ T.Adj p.1 q.1) ∨ (p.2 = 1 ∧ T.Adj q.1 p.1)

/-- Definitional unfolding of `Digraph.doublingDigraph`. -/
lemma doublingDigraph_def {V : Type*} (T : Digraph V) :
    doublingDigraph T =
      ⟨fun p q ↦ (p.2 = 0 ∧ T.Adj p.1 q.1) ∨ (p.2 = 1 ∧ T.Adj q.1 p.1)⟩ := rfl

/-- Adjacency characterization for `Digraph.doublingDigraph`. -/
@[simp, grind =] theorem doublingDigraph_adj {V : Type*} (T : Digraph V) (p q : V × Fin 2) :
    (doublingDigraph T).Adj p q ↔ (p.2 = 0 ∧ T.Adj p.1 q.1) ∨ (p.2 = 1 ∧ T.Adj q.1 p.1) := .rfl

/-- Adjacency out of layer `0` in `doublingDigraph T` matches `T`. -/
theorem doublingDigraph_adj_zero {V : Type*} (T : Digraph V) (u v : V) (j : Fin 2) :
    (doublingDigraph T).Adj (u, 0) (v, j) ↔ T.Adj u v := by simp

/-- Adjacency out of layer `1` in `doublingDigraph T` matches `T.reverse`. -/
theorem doublingDigraph_adj_one {V : Type*} (T : Digraph V) (u v : V) (j : Fin 2) :
    (doublingDigraph T).Adj (u, 1) (v, j) ↔ T.Adj v u := by simp

/-- The doubling of a loopless digraph is loopless. -/
theorem isLoopless_doublingDigraph {V : Type*} {T : Digraph V} (h : T.IsLoopless) :
    (doublingDigraph T).IsLoopless := by
  rintro ⟨u, i⟩ (⟨_, huu⟩ | ⟨_, huu⟩) <;> exact h u huu

/-- The adjacency matrix of `doublingDigraph T` is `twoLayerBlock A A Aᵀ Aᵀ`. -/
theorem adjMatrix_doublingDigraph {V : Type*} (T : Digraph V) (R : Type*) [Zero R] [One R] :
    adjMatrix (doublingDigraph T) R =
      twoLayerBlock (adjMatrix T R) (adjMatrix T R) (adjMatrix T R)ᵀ (adjMatrix T R)ᵀ := by
  classical
  apply twoLayerBlock_ext <;> intro u v <;> simp [adjMatrix_apply]

/-- Over any ring `R`, the adjacency matrix `M` of the doubling of a doubly regular tournament of
parameter `q` satisfies `M * M + M = (2 * q + 1) • J`. -/
theorem adjMatrix_doublingDigraph_sq_add {V : Type*} [Fintype V]
    {T : Digraph V} {q : ℕ} (h : T.IsDoublyRegularTournament q) (R : Type*) [Ring R] :
    adjMatrix (doublingDigraph T) R * adjMatrix (doublingDigraph T) R +
        adjMatrix (doublingDigraph T) R =
      ((2 * q + 1 : ℕ) : R) • AssociationScheme.allOnes (V × Fin 2) R := by
  classical
  let A := adjMatrix T R
  let J := AssociationScheme.allOnes V R
  have hsq : A * A = (q : R) • A + ((q + 1 : ℕ) : R) • Aᵀ := h.adjMatrix_sq R
  have hsqT : Aᵀ * Aᵀ = (q : R) • Aᵀ + ((q + 1 : ℕ) : R) • A := by
    simpa [A, adjMatrix_transpose] using h.reverse.adjMatrix_sq R
  have hAAT : A * Aᵀ = ((q + 1 : ℕ) : R) • (1 : Matrix V V R) + (q : R) • J :=
    h.adjMatrix_mul_transpose R
  have hATA : Aᵀ * A = ((q + 1 : ℕ) : R) • (1 : Matrix V V R) + (q : R) • J :=
    h.transpose_mul_adjMatrix R
  have hadd : A + Aᵀ = J - 1 := h.adjMatrix_add_transpose R
  have hstep : ∀ X : Matrix V V R,
      X = ((q + 1 : ℕ) : R) • (A + Aᵀ + 1) + (q : R) • J →
      X = ((2 * q + 1 : ℕ) : R) • J := fun X hX ↦ by
    rw [hX, hadd, sub_add_cancel]; ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    noncomm_ring
  have hB0 : A * A + A * Aᵀ + A = ((2 * q + 1 : ℕ) : R) • J := hstep _ <| by
    rw [hsq, hAAT]; ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    noncomm_ring
  have hB1 : Aᵀ * A + Aᵀ * Aᵀ + Aᵀ = ((2 * q + 1 : ℕ) : R) • J := hstep _ <| by
    rw [hATA, hsqT]; ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    noncomm_ring
  rw [adjMatrix_doublingDigraph, twoLayerBlock_mul, twoLayerBlock_add, hB0, hB1,
    ← twoLayerBlock_smul, twoLayerBlock_allOnes]

/-- **Duval's doubling theorem**: if `T` is a doubly regular tournament with parameter `q`, then
`doublingDigraph T` is a DSRG with parameters `(8 * q + 6, 4 * q + 2, 2 * q + 1, 2 * q, 2 * q + 1)`.
-/
theorem isDSRGWith_doublingDigraph {V : Type*} [Fintype V] {T : Digraph V} {q : ℕ}
    (h : T.IsDoublyRegularTournament q) :
    PaperLib.Digraph.IsDSRGWith (doublingDigraph T) (8 * q + 6) (4 * q + 2) (2 * q + 1)
      (2 * q) (2 * q + 1) := by
  classical
  have hcard : Fintype.card (V × Fin 2) = 8 * q + 6 := by
    rw [Fintype.card_prod, Fintype.card_fin, h.card_eq]; omega
  rw [PaperLib.Digraph.isDSRGWith_iff_adjMatrix_sq_ring hcard
    (isLoopless_doublingDigraph h.isLoopless) ℤ]
  have hJA_T : AssociationScheme.allOnes V ℤ * (adjMatrix T ℤ)ᵀ =
      ((2 * q + 1 : ℕ) : ℤ) • AssociationScheme.allOnes V ℤ := by
    simpa [adjMatrix_transpose] using h.reverse.allOnes_mul_adjMatrix ℤ
  have hAJ_T : (adjMatrix T ℤ)ᵀ * AssociationScheme.allOnes V ℤ =
      ((2 * q + 1 : ℕ) : ℤ) • AssociationScheme.allOnes V ℤ := by
    simpa [adjMatrix_transpose] using h.reverse.adjMatrix_mul_allOnes ℤ
  have hsum_deg : ((2 * q + 1 : ℕ) : ℤ) • AssociationScheme.allOnes V ℤ +
      ((2 * q + 1 : ℕ) : ℤ) • AssociationScheme.allOnes V ℤ =
      ((4 * q + 2 : ℕ) : ℤ) • AssociationScheme.allOnes V ℤ := by
    ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [adjMatrix_doublingDigraph, ← twoLayerBlock_allOnes, twoLayerBlock_mul,
      h.adjMatrix_mul_allOnes ℤ, hAJ_T, hsum_deg, ← twoLayerBlock_smul, twoLayerBlock_allOnes]
  · rw [adjMatrix_doublingDigraph, ← twoLayerBlock_allOnes, twoLayerBlock_mul,
      h.allOnes_mul_adjMatrix ℤ, hJA_T, hsum_deg, ← twoLayerBlock_smul, twoLayerBlock_allOnes]
  · have hM2 : adjMatrix (doublingDigraph T) ℤ * adjMatrix (doublingDigraph T) ℤ =
        ((2 * q + 1 : ℕ) : ℤ) • AssociationScheme.allOnes (V × Fin 2) ℤ -
          adjMatrix (doublingDigraph T) ℤ := eq_sub_of_add_eq (adjMatrix_doublingDigraph_sq_add h ℤ)
    rw [hM2]; ext p r
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring

/-- The doubling of any doubly regular tournament with parameter `q` is a *proper* DSRG with
parameters `(8 * q + 6, 4 * q + 2, 2 * q + 1, 2 * q, 2 * q + 1)`. -/
theorem isProperDSRGWith_doublingDigraph {V : Type*} [Fintype V] {T : Digraph V} {q : ℕ}
    (h : T.IsDoublyRegularTournament q) :
    PaperLib.Digraph.IsProperDSRGWith (doublingDigraph T) (8 * q + 6) (4 * q + 2) (2 * q + 1)
      (2 * q) (2 * q + 1) :=
  ⟨isDSRGWith_doublingDigraph h, by omega, by omega⟩

end DoublingDigraph

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- The cyclic `3`-tournament `cycTournamentFinThree` on `Fin 3` is a doubly regular tournament
with parameter `q = 0`. -/
theorem isDoublyRegularTournament_cycTournamentFinThree :
    cycTournamentFinThree.IsDoublyRegularTournament 0 := by
  refine ⟨inferInstance, isTournament_cycTournamentFinThree, fun v ↦ ?_, fun x y hxy ↦ ?_⟩
  · constructor
    · rw [outDegree_eq_card_filter]; revert v; decide
    · rw [inDegree_eq_card_filter]; revert v; decide
  · have hncard : (cycTournamentFinThree.outNeighborSet x ∩
        cycTournamentFinThree.outNeighborSet y).ncard =
        #(univ.filter fun z : Fin 3 ↦
          cycTournamentFinThree.Adj x z ∧ cycTournamentFinThree.Adj y z) := by
      rw [← Set.ncard_coe_finset]; congr 1; ext z; simp
    rw [hncard]; clear hncard; revert x y hxy; decide

/-- The doubling of `cycTournamentFinThree` is a proper `(6, 2, 1, 0, 1)`-DSRG. -/
theorem isProperDSRGWith_doublingDigraph_cycTournamentFinThree :
    PaperLib.Digraph.IsProperDSRGWith (doublingDigraph cycTournamentFinThree) 6 2 1 0 1 := by
  simpa using isProperDSRGWith_doublingDigraph isDoublyRegularTournament_cycTournamentFinThree

/-- No digraph on `Fin 2` is a doubly regular tournament (since `4 * q + 3 ≥ 3 ≠ 2`). -/
theorem not_isDoublyRegularTournament_fin_two :
    ∀ (T : Digraph (Fin 2)) (q : ℕ), ¬ T.IsDoublyRegularTournament q := by
  intro T q h; have hcard := h.card_eq; rw [Fintype.card_fin] at hcard; omega

end Witnesses

end Digraph
