module

public import PaperLib.Algebra.WeightedGraphAlgebra.Basic
public import PaperLib.Combinatorics.Quiver.Noetherian.MaximalPath
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

/-!
# No-Exit Cycles, Cycle Classes, and Real/Ghost Path Calculus

Foundational combinatorics of cycles without exits on an arbitrary quiver `V` together with
real/ghost path evaluation, prefix-cancellation laws, monomial spanning, vertex nonvanishing, and
the no-exit cycle ideal `Quiver.RowFiniteLeavittPathAlgebra.noExitCycleIdeal` in
`Quiver.RowFiniteLeavittPathAlgebra k V`:

1. **No-exit cycles, cycle classes, and target paths (`namespace Quiver`)**:
   `Quiver.Path.cyclePowNat`, `Quiver.Path.IsNoExitCycle`, `Quiver.noExitCycleVertices`,
   `Quiver.noExitCycleSetoid`, `Quiver.NoExitCycleClass`, `Quiver.NoExitCycleClass.baseVertex`,
   `Quiver.NoExitCycleClass.baseCycle`, and `Quiver.NoExitTargetPath`.
2. **Real/ghost path evaluation, monomial spanning, nonvanishing, and `noExitCycleIdeal`**:
   `Quiver.RowFiniteLeavittPathAlgebra.realPath`, `ghostPath`, prefix trichotomy and cancellation,
   `span_realGhostMonomialSet_eq_top`, `smul_mem_twoSidedIdeal`, `vertex_ne_zero`, and
   `noExitCycleIdeal`.

## Main declarations

* `Quiver.Path.cyclePowNat`, `Quiver.Path.IsNoExitCycle`, `Quiver.noExitCycleVertices`,
  `Quiver.noExitCycleSetoid`, `Quiver.NoExitCycleClass`, `Quiver.NoExitCycleClass.baseVertex`,
  `Quiver.NoExitCycleClass.baseCycle`, `Quiver.NoExitTargetPath`.
* `Quiver.RowFiniteLeavittPathAlgebra.realPath`, `Quiver.RowFiniteLeavittPathAlgebra.ghostPath`,
  `Quiver.RowFiniteLeavittPathAlgebra.ghostPath_mul_realPath_trichotomy`,
  `Quiver.RowFiniteLeavittPathAlgebra.span_realGhostMonomialSet_eq_top`,
  `Quiver.RowFiniteLeavittPathAlgebra.vertex_ne_zero`,
  `Quiver.RowFiniteLeavittPathAlgebra.noExitCycleIdeal`.
-/

@[expose] public section

universe u v w

namespace Quiver

/-! ### 1. No-exit cycles, cycle classes, and target paths -/

section NoExitCycleCombinatorics

variable {V : Type u} [Quiver.{v} V]

private theorem Path.mem_vertices_comp_iff {u x w : V} (p : Path u x) (q : Path x w) (z : V) :
    z ∈ (p.comp q).vertices ↔ z ∈ p.vertices ∨ z ∈ q.vertices := by
  rw [Path.vertices_comp, List.mem_append]
  constructor
  · rintro (h | h)
    · exact Or.inl (List.dropLast_subset _ h)
    · exact Or.inr h
  · rintro (h | h)
    · cases p with
      | nil =>
        simp only [Path.vertices_nil, List.mem_singleton] at h
        exact Or.inr (h ▸ Path.start_mem_vertices q)
      | cons p' e =>
        rw [Path.vertices_cons, List.concat_eq_append, List.dropLast_concat]
        rw [Path.mem_vertices_cons] at h
        rcases h with hmem | rfl
        · exact Or.inl hmem
        · exact Or.inr (Path.start_mem_vertices q)
    · exact Or.inr h

/-- The `n`-th concatenation power `c^n : Path v v` of a closed path `c : Path v v`. -/
def Path.cyclePowNat {v : V} (c : Path v v) : ℕ → Path v v
  | 0 => Path.nil
  | n + 1 => (Path.cyclePowNat c n).comp c

/-- Definitional unfolding of `Quiver.Path.cyclePowNat`. -/
theorem Path.cyclePowNat_def {v : V} (c : Path v v) (n : ℕ) :
    c.cyclePowNat n = Nat.rec Path.nil (fun _ r ↦ r.comp c) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (·.comp c) ih

@[simp, grind =] theorem Path.cyclePowNat_zero {v : V} (c : Path v v) :
    c.cyclePowNat 0 = Path.nil := rfl

@[simp, grind =] theorem Path.cyclePowNat_succ {v : V} (c : Path v v) (n : ℕ) :
    c.cyclePowNat (n + 1) = (c.cyclePowNat n).comp c := rfl

@[grind =] theorem Path.cyclePowNat_one {v : V} (c : Path v v) :
    c.cyclePowNat 1 = c := Path.nil_comp c

/-- Concatenation law for powers of a closed path: `c^(m + n) = c^m * c^n`. -/
theorem Path.cyclePowNat_add {v : V} (c : Path v v) (m n : ℕ) :
    c.cyclePowNat (m + n) = (c.cyclePowNat m).comp (c.cyclePowNat n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, cyclePowNat_succ, cyclePowNat_succ, ih, Path.comp_assoc]

/-- Left-factorization of a positive power: `c^(n + 1) = c * c^n`. -/
theorem Path.cyclePowNat_succ' {v : V} (c : Path v v) (n : ℕ) :
    c.cyclePowNat (n + 1) = c.comp (c.cyclePowNat n) := by
  rw [Nat.add_comm, cyclePowNat_add, cyclePowNat_one]

@[simp, grind =] theorem Path.length_cyclePowNat {v : V} (c : Path v v) (n : ℕ) :
    (c.cyclePowNat n).length = n * c.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [cyclePowNat_succ, Path.length_comp, ih, Nat.succ_mul]

/-- A closed path `c : Path v v` is a *cycle without exit* if it is a vertex-simple cycle
(`c.IsCycle`) and has no exit (`¬ c.HasExit`). -/
def Path.IsNoExitCycle {v : V} (c : Path v v) : Prop := c.IsCycle ∧ ¬ c.HasExit

/-- Definitional unfolding of `Quiver.Path.IsNoExitCycle`. -/
theorem Path.isNoExitCycle_def {v : V} (c : Path v v) :
    c.IsNoExitCycle = (c.IsCycle ∧ ¬ c.HasExit) := rfl

@[simp, grind =] theorem Path.isNoExitCycle_iff {v : V} {c : Path v v} :
    c.IsNoExitCycle ↔ c.IsCycle ∧ ¬ c.HasExit := Iff.rfl

/-- Every no-exit cycle is a vertex-simple cycle. -/
theorem Path.IsNoExitCycle.isCycle {v : V} {c : Path v v} (hc : c.IsNoExitCycle) : c.IsCycle :=
  hc.1

/-- Every no-exit cycle has no exit. -/
theorem Path.IsNoExitCycle.not_hasExit {v : V} {c : Path v v} (hc : c.IsNoExitCycle) :
    ¬ c.HasExit := hc.2

/-- Every no-exit cycle has positive length. -/
theorem Path.IsNoExitCycle.length_pos {v : V} {c : Path v v} (hc : c.IsNoExitCycle) :
    0 < c.length := hc.1.1

/-- Cyclic rotation preserves being a no-exit cycle. -/
theorem Path.isNoExitCycle_comp_comm {u v : V} (p : Path u v) (q : Path v u) :
    (p.comp q).IsNoExitCycle ↔ (q.comp p).IsNoExitCycle := by
  simp only [isNoExitCycle_iff, isCycle_comp_comm, hasExit_comp, or_comm]

private theorem Path.exists_split_of_mem_dropLast {u w x : V} {p : Path u w}
    (hx : x ∈ p.vertices.dropLast) :
    ∃ (y : V) (p₁ : Path u x) (e : x ⟶ y) (p₂ : Path y w), p = (p₁.cons e).comp p₂ := by
  cases p with
  | nil => simp at hx
  | @cons a _ p' f =>
    rw [Path.vertices_cons, List.concat_eq_append, List.dropLast_concat] at hx
    obtain ⟨p₁, p₂, rfl⟩ := p'.exists_eq_comp_of_mem_vertices hx
    cases p₂ with
    | nil => exact ⟨w, p₁, f, Path.nil, rfl⟩
    | cons q g =>
      obtain ⟨y, e, r, hr⟩ :=
        Path.exists_toPath_comp_of_length_pos (r := q.cons g) (Nat.succ_pos q.length)
      refine ⟨y, p₁, e, r.cons f, ?_⟩
      rw [hr, Path.comp_cons, ← Path.comp_assoc, Path.comp_toPath_eq_cons]

private theorem Path.mem_dropLast_of_mem_vertices_closed {v u : V} {c : Path v v}
    (hc : 0 < c.length) (hu : u ∈ c.vertices) : u ∈ c.vertices.dropLast := by
  cases c with
  | nil => exact absurd hc (Nat.lt_irrefl 0)
  | cons p e =>
    rw [Path.vertices_cons, List.concat_eq_append, List.dropLast_concat]
    rw [Path.mem_vertices_cons] at hu
    rcases hu with hmem | rfl
    · exact hmem
    · exact Path.start_mem_vertices p

/-- Every vertex on a no-exit cycle `c` has a unique outgoing arrow. -/
theorem Path.IsNoExitCycle.nonempty_and_subsingleton_star {v u : V} {c : Path v v}
    (hc : c.IsNoExitCycle) (hu : u ∈ c.vertices) : Nonempty (Star u) ∧ Subsingleton (Star u) := by
  obtain ⟨y, p₁, e, p₂, hsplit⟩ :=
    Path.exists_split_of_mem_dropLast (Path.mem_dropLast_of_mem_vertices_closed hc.length_pos hu)
  have huniq : ∀ s : Star u, s = ⟨y, e⟩ := fun s ↦ by
    by_contra hne
    exact hc.2 ⟨u, y, s.1, p₁, e, p₂, s.2, hsplit, hne⟩
  exact ⟨⟨⟨y, e⟩⟩, ⟨fun s₁ s₂ ↦ (huniq s₁).trans (huniq s₂).symm⟩⟩

/-- Every vertex on a no-exit cycle `c` has subsingleton outgoing star. -/
theorem Path.IsNoExitCycle.subsingleton_star_of_mem_vertices {v u : V} {c : Path v v}
    (hc : c.IsNoExitCycle) (hu : u ∈ c.vertices) : Subsingleton (Star u) :=
  (hc.nonempty_and_subsingleton_star hu).2

/-- Every vertex on a no-exit cycle `c` is regular. -/
theorem Path.IsNoExitCycle.isRegularVertex_of_mem_vertices {v u : V} {c : Path v v}
    (hc : c.IsNoExitCycle) (hu : u ∈ c.vertices) : IsRegularVertex u := by
  obtain ⟨hne, hsub⟩ := hc.nonempty_and_subsingleton_star hu
  exact ⟨hne, Finite.of_subsingleton⟩

/-- A single arrow leaving a vertex on a no-exit cycle `c` lands inside `c.vertices`. -/
theorem Path.IsNoExitCycle.mem_vertices_of_hom {v u w : V} {c : Path v v}
    (hc : c.IsNoExitCycle) (hu : u ∈ c.vertices) (e : u ⟶ w) : w ∈ c.vertices := by
  obtain ⟨y, p₁, e', p₂, hsplit⟩ :=
    Path.exists_split_of_mem_dropLast (Path.mem_dropLast_of_mem_vertices_closed hc.length_pos hu)
  have hsub := hc.subsingleton_star_of_mem_vertices hu
  have hwy : w = y := congrArg Sigma.fst (hsub.elim ⟨w, e⟩ ⟨y, e'⟩)
  subst hwy
  rw [hsplit, Path.vertices_comp]
  exact List.mem_append_right _ (Path.start_mem_vertices p₂)

/-- Every vertex reachable from a vertex on a no-exit cycle `c` belongs to `c.vertices`. -/
theorem Path.IsNoExitCycle.mem_vertices_of_path {v u w : V} {c : Path v v}
    (hc : c.IsNoExitCycle) (hu : u ∈ c.vertices) (p : Path u w) : w ∈ c.vertices := by
  induction p with
  | nil => exact hu
  | cons _ e ih => exact hc.mem_vertices_of_hom ih e

/-- Every vertex on a no-exit cycle `c : Path v v` can be rotated to be the base of a no-exit
cycle with the same vertex set. -/
theorem Path.IsNoExitCycle.exists_based_of_mem_vertices {v u : V} {c : Path v v}
    (hc : c.IsNoExitCycle) (hu : u ∈ c.vertices) :
    ∃ c' : Path u u, c'.IsNoExitCycle ∧ ∀ w, w ∈ c'.vertices ↔ w ∈ c.vertices := by
  obtain ⟨p₁, p₂, hsplit⟩ := c.exists_eq_comp_of_mem_vertices hu
  refine ⟨p₂.comp p₁, (Path.isNoExitCycle_comp_comm p₁ p₂).mp (hsplit ▸ hc), fun w ↦ ?_⟩
  rw [hsplit, Path.mem_vertices_comp_iff, Path.mem_vertices_comp_iff, or_comm]

private theorem Path.heq_of_length_eq_of_subsingleton_star {u w₁ w₂ : V}
    (hsub : ∀ x, Reachable u x → Subsingleton (Star x))
    (p₁ : Path u w₁) (p₂ : Path u w₂) (hlen : p₁.length = p₂.length) :
    w₁ = w₂ ∧ p₁ ≍ p₂ := by
  induction p₁ generalizing w₂ with
  | nil =>
    have hw : u = w₂ := Path.eq_of_length_zero p₂ hlen.symm
    subst hw
    exact ⟨rfl, heq_of_eq (Path.eq_nil_of_length_zero p₂ hlen.symm).symm⟩
  | @cons x y p₁' e₁ ih =>
    cases p₂ with
    | nil => simp at hlen
    | @cons x' _ p₂' e₂ =>
      simp only [Path.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨rfl, hp⟩ := ih p₂' hlen
      obtain rfl := eq_of_heq hp
      have heq : (⟨y, e₁⟩ : Star x) = ⟨w₂, e₂⟩ := (hsub x p₁'.reachable).elim _ _
      obtain ⟨rfl, he⟩ := Sigma.mk.inj heq
      obtain rfl := eq_of_heq he
      exact ⟨rfl, HEq.rfl⟩

/-- Any two paths of equal length starting at the base of a no-exit cycle coincide. -/
theorem Path.IsNoExitCycle.path_heq_of_length_eq {v w₁ w₂ : V} {c : Path v v}
    (hc : c.IsNoExitCycle) (p₁ : Path v w₁) (p₂ : Path v w₂) (hlen : p₁.length = p₂.length) :
    w₁ = w₂ ∧ p₁ ≍ p₂ :=
  Path.heq_of_length_eq_of_subsingleton_star
    (fun _ ⟨q⟩ ↦ hc.subsingleton_star_of_mem_vertices
      (hc.mem_vertices_of_path (Path.start_mem_vertices c) q)) p₁ p₂ hlen

private theorem Path.IsNoExitCycle.ne_of_length_lt {v w : V} {c : Path v v}
    (hc : c.IsNoExitCycle) (p : Path v w) (h0 : 0 < p.length) (hlt : p.length < c.length) :
    w ≠ v := by
  intro hw
  subst hw
  have hlt_vert : p.length < c.vertices.length := by rw [Path.vertices_length]; omega
  obtain ⟨z, c₁, _, _, hc₁_len, hz⟩ :=
    c.exists_eq_comp_and_length_eq_of_lt_length p.length hlt_vert
  obtain ⟨hzw, _⟩ := hc.path_heq_of_length_eq p c₁ hc₁_len.symm
  have hlen_dl : c.vertices.dropLast.length = c.length := by simp
  have h0_lt : 0 < c.vertices.dropLast.length := hlen_dl.symm ▸ hc.length_pos
  have hp_lt : p.length < c.vertices.dropLast.length := hlen_dl.symm ▸ hlt
  have h0_eq : c.vertices.dropLast[0] = w := by
    rw [List.getElem_dropLast]
    exact (List.head_eq_getElem_zero c.vertices_ne_nil).symm.trans
      (Path.vertices_head_eq c c.vertices_ne_nil)
  have hp_eq : c.vertices.dropLast[p.length] = w := by
    rw [List.getElem_dropLast, ← hz, ← hzw]
  have hidx : (⟨0, h0_lt⟩ : Fin c.vertices.dropLast.length) = ⟨p.length, hp_lt⟩ :=
    List.nodup_iff_injective_getElem.mp hc.1.2 (by dsimp only; rw [h0_eq, hp_eq])
  have h0p : 0 = p.length := congrArg Fin.val hidx
  omega

/-- Every closed path `p : Path v v` at the base of a no-exit cycle `c : Path v v` is a natural
power `c.cyclePowNat k`. -/
theorem Path.IsNoExitCycle.exists_eq_cyclePowNat {v : V} {c : Path v v}
    (hc : c.IsNoExitCycle) (p : Path v v) : ∃ k : ℕ, p = c.cyclePowNat k := by
  suffices ∀ n : ℕ, ∀ p : Path v v, p.length = n → ∃ k : ℕ, p = c.cyclePowNat k from
    this p.length p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp
    by_cases h0 : n = 0
    · subst h0; exact ⟨0, Path.eq_nil_of_length_zero p hp⟩
    · have hpos : 0 < p.length := hp.symm ▸ Nat.pos_of_ne_zero h0
      have hge : c.length ≤ p.length := by
        by_contra hlt; exact hc.ne_of_length_lt p hpos (Nat.lt_of_not_ge hlt) rfl
      have hclt : c.length < p.vertices.length := by rw [Path.vertices_length]; omega
      obtain ⟨w, p₁, p₂, rfl, hp₁_len, _⟩ :=
        p.exists_eq_comp_and_length_eq_of_lt_length c.length hclt
      obtain ⟨hw, hp₁_heq⟩ := hc.path_heq_of_length_eq c p₁ hp₁_len.symm
      subst hw
      obtain rfl := eq_of_heq hp₁_heq
      have hp₂_lt : p₂.length < n := by
        rw [Path.length_comp] at hp; have := hc.length_pos; omega
      obtain ⟨k, rfl⟩ := ih p₂.length hp₂_lt p₂ rfl
      exact ⟨k + 1, (Path.cyclePowNat_succ' c k).symm⟩

/-- A no-exit cycle is the unique return path at its base vertex. -/
theorem Path.IsNoExitCycle.eq_of_isReturnPath {v : V} {c r : Path v v}
    (hc : c.IsNoExitCycle) (hr : r.IsReturnPath) : r = c := by
  obtain ⟨k, rfl⟩ := hc.exists_eq_cyclePowNat r
  cases k with
  | zero => exact absurd hr (Path.not_isReturnPath_nil v)
  | succ m =>
    cases m with
    | zero => exact Path.cyclePowNat_one c
    | succ m' =>
      exfalso
      have hcomp : c.cyclePowNat (m' + 2) = c.comp (c.cyclePowNat (m' + 1)) :=
        Path.cyclePowNat_succ' c (m' + 1)
      have hv_mem : v ∈ (c.cyclePowNat (m' + 2)).vertices.tail.dropLast := by
        rw [hcomp, Path.vertices_comp]
        have hdrop_ne : c.vertices.dropLast ≠ [] := by
          rw [← List.length_pos_iff_ne_nil, List.length_dropLast, Path.vertices_length]
          exact hc.length_pos
        rw [List.tail_append_of_ne_nil hdrop_ne,
          List.dropLast_append_of_ne_nil (Path.vertices_ne_nil _), List.mem_append]
        right
        exact Path.mem_dropLast_of_mem_vertices_closed
          (by rw [Path.length_cyclePowNat]; exact Nat.mul_pos (Nat.succ_pos _) hc.length_pos)
          (Path.start_mem_vertices _)
      exact hr.2 hv_mem

/-- Any positive-length closed path without exit at `v` yields a vertex-simple no-exit cycle based
at `v`. -/
theorem Path.exists_isNoExitCycle_of_closed_noExit {v : V} {p : Path v v}
    (hp : 0 < p.length) (hno : ¬ p.HasExit) : ∃ c : Path v v, c.IsNoExitCycle := by
  classical
  have hex : ∃ n : ℕ, ∃ q : Path v v, q.length = n ∧ 0 < q.length ∧ ¬ q.HasExit :=
    ⟨p.length, p, rfl, hp, hno⟩
  let n₀ := Nat.find hex
  obtain ⟨c, hc_len, hc_pos, hc_no⟩ := Nat.find_spec hex
  refine ⟨c, ⟨hc_pos, ?_⟩, hc_no⟩
  by_contra hdup
  rw [List.nodup_iff_injective_getElem, Function.Injective] at hdup
  push Not at hdup
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hdup
  have hcut : ∀ (a b : ℕ) (ha : a < c.vertices.dropLast.length)
      (hb : b < c.vertices.dropLast.length), a < b →
      c.vertices.dropLast[a] = c.vertices.dropLast[b] → False := by
    intro a b ha hb hab hval
    have hlen_dl : c.vertices.dropLast.length = c.length := by simp
    have hb_vert : b < c.vertices.length := by rw [Path.vertices_length]; omega
    obtain ⟨wb, q₁, q₂, hcq, hq₁_len, hwb⟩ :=
      c.exists_eq_comp_and_length_eq_of_lt_length b hb_vert
    have ha_vert : a < q₁.vertices.length := by rw [Path.vertices_length]; omega
    obtain ⟨wa, r₁, r₂, hq₁r, hr₁_len, hwa⟩ :=
      q₁.exists_eq_comp_and_length_eq_of_lt_length a ha_vert
    have hwa_eq : wa = c.vertices.dropLast[a] := by
      rw [hwa, List.getElem_dropLast]
      have hsub : c.vertices = q₁.vertices.dropLast ++ q₂.vertices := by
        rw [hcq, Path.vertices_comp]
      have ha_qdl : a < q₁.vertices.dropLast.length := by
        rw [List.length_dropLast, Path.vertices_length]; omega
      simp only [hsub, List.getElem_append_left ha_qdl, List.getElem_dropLast]
    have hwb_eq : wb = c.vertices.dropLast[b] := by rw [hwb, List.getElem_dropLast]
    have hww : wa = wb := hwa_eq.trans (hval.trans hwb_eq.symm)
    subst hww
    let c' : Path v v := r₁.comp q₂
    have hc'_lt : c'.length < n₀ := by
      have h1 : c.length = q₁.length + q₂.length := by rw [hcq, Path.length_comp]
      have h2 : q₁.length = r₁.length + r₂.length := by rw [hq₁r, Path.length_comp]
      have h3 : c'.length = r₁.length + q₂.length := Path.length_comp r₁ q₂
      omega
    have hc'_pos : 0 < c'.length := by
      have h1 : c.length = q₁.length + q₂.length := by rw [hcq, Path.length_comp]
      have h3 : c'.length = r₁.length + q₂.length := Path.length_comp r₁ q₂
      omega
    have hc'_no : ¬ c'.HasExit := by
      rw [hcq, hq₁r, Path.hasExit_comp, Path.hasExit_comp] at hc_no
      rw [Path.hasExit_comp]; tauto
    exact Nat.find_min hex hc'_lt ⟨c', rfl, hc'_pos, hc'_no⟩
  rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
  · exact hcut i j hi hj hlt heq
  · exact hcut j i hj hi hgt heq.symm

variable (V) in
/-- The set `P_c(V)` of vertices belonging to some directed cycle without an exit. -/
def noExitCycleVertices : Set V :=
  {u : V | ∃ (v : V) (c : Path v v), c.IsNoExitCycle ∧ u ∈ c.vertices}

variable (V) in
/-- Definitional unfolding of `Quiver.noExitCycleVertices`. -/
theorem noExitCycleVertices_def :
    noExitCycleVertices V =
      {u : V | ∃ (v : V) (c : Path v v), c.IsNoExitCycle ∧ u ∈ c.vertices} := rfl

@[simp, grind =] theorem mem_noExitCycleVertices_iff {u : V} :
    u ∈ noExitCycleVertices V ↔ ∃ (v : V) (c : Path v v), c.IsNoExitCycle ∧ u ∈ c.vertices :=
  Iff.rfl

/-- A vertex `u` lies in `noExitCycleVertices V` iff there is a no-exit cycle based at `u`. -/
theorem mem_noExitCycleVertices_iff_exists_based {u : V} :
    u ∈ noExitCycleVertices V ↔ ∃ c : Path u u, c.IsNoExitCycle := by
  constructor
  · rintro ⟨v, c, hc, hu⟩
    obtain ⟨c', hc', -⟩ := hc.exists_based_of_mem_vertices hu
    exact ⟨c', hc'⟩
  · rintro ⟨c, hc⟩
    exact ⟨u, c, hc, Path.start_mem_vertices c⟩

/-- Every vertex in `noExitCycleVertices V` has a subsingleton outgoing star. -/
theorem subsingleton_star_of_mem_noExitCycleVertices {u : V} (hu : u ∈ noExitCycleVertices V) :
    Subsingleton (Star u) := by
  obtain ⟨v, c, hc, hmem⟩ := hu
  exact hc.subsingleton_star_of_mem_vertices hmem

/-- Every vertex in `noExitCycleVertices V` is regular. -/
theorem isRegularVertex_of_mem_noExitCycleVertices {u : V} (hu : u ∈ noExitCycleVertices V) :
    IsRegularVertex u := by
  obtain ⟨v, c, hc, hmem⟩ := hu
  exact hc.isRegularVertex_of_mem_vertices hmem

/-- `noExitCycleVertices V` is hereditary. -/
theorem isHereditarySet_noExitCycleVertices : IsHereditarySet (noExitCycleVertices V) := by
  rintro u w ⟨v, c, hc, hmem⟩ ⟨e⟩
  exact ⟨v, c, hc, hc.mem_vertices_of_hom hmem e⟩

/-- Reachability restricted to `noExitCycleVertices V` is symmetric. -/
theorem reachable_symm_of_mem_noExitCycleVertices {u w : V}
    (hu : u ∈ noExitCycleVertices V) (h : Reachable u w) : Reachable w u := by
  obtain ⟨c, hc⟩ := mem_noExitCycleVertices_iff_exists_based.mp hu
  obtain ⟨p⟩ := h
  have hw : w ∈ c.vertices := hc.mem_vertices_of_path (Path.start_mem_vertices c) p
  obtain ⟨_, p₂, _⟩ := c.exists_eq_comp_of_mem_vertices hw
  exact p₂.reachable

variable (V) in
/-- Mutual reachability equivalence relation on `noExitCycleVertices V`. -/
def noExitCycleSetoid : Setoid (noExitCycleVertices V) where
  r x y := Reachable x.1 y.1
  iseqv :=
    { refl := fun x ↦ Reachable.refl x.1
      symm := fun {x _} h ↦ reachable_symm_of_mem_noExitCycleVertices x.2 h
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

variable (V) in
/-- The index type `Γ` of distinct cycles without exits in `V`, defined as the quotient of
`noExitCycleVertices V` by mutual reachability. -/
def NoExitCycleClass : Type u := Quotient (noExitCycleSetoid V)

namespace NoExitCycleClass

/-- Canonical quotient projection from a vertex in `noExitCycleVertices V` to its cycle class. -/
def mk {u : V} (hu : u ∈ noExitCycleVertices V) : NoExitCycleClass V :=
  Quotient.mk (noExitCycleSetoid V) ⟨u, hu⟩

/-- Definitional unfolding of `NoExitCycleClass.mk`. -/
theorem mk_def {u : V} (hu : u ∈ noExitCycleVertices V) :
    mk hu = Quotient.mk (noExitCycleSetoid V) ⟨u, hu⟩ := rfl

/-- Two vertices in `noExitCycleVertices V` define the same cycle class iff one reaches the
other. -/
theorem mk_eq_mk_iff {u w : V} (hu : u ∈ noExitCycleVertices V) (hw : w ∈ noExitCycleVertices V) :
    mk hu = mk hw ↔ Reachable u w := Quotient.eq (r := noExitCycleSetoid V)

/-- Canonical base vertex chosen for each no-exit cycle class `γ`. -/
noncomputable def baseVertex (γ : NoExitCycleClass V) : V := (Quotient.out γ).1

/-- Definitional unfolding of `NoExitCycleClass.baseVertex`. -/
theorem baseVertex_def (γ : NoExitCycleClass V) : baseVertex γ = (Quotient.out γ).1 := rfl

/-- The canonical base vertex of `γ` belongs to `noExitCycleVertices V`. -/
theorem baseVertex_mem (γ : NoExitCycleClass V) : baseVertex γ ∈ noExitCycleVertices V :=
  (Quotient.out γ).2

/-- The class of `baseVertex γ` is `γ`. -/
@[simp, grind =] theorem mk_baseVertex (γ : NoExitCycleClass V) :
    mk (baseVertex_mem γ) = γ := Quotient.out_eq γ

/-- If `baseVertex γ₁` reaches `baseVertex γ₂`, then `γ₁ = γ₂`. -/
theorem eq_of_reachable_baseVertex {γ₁ γ₂ : NoExitCycleClass V}
    (h : Reachable (baseVertex γ₁) (baseVertex γ₂)) : γ₁ = γ₂ := by
  rw [← mk_baseVertex γ₁, ← mk_baseVertex γ₂, mk_eq_mk_iff]
  exact h

/-- The unique simple no-exit cycle based at `baseVertex γ`. -/
noncomputable def baseCycle (γ : NoExitCycleClass V) : Path (baseVertex γ) (baseVertex γ) :=
  (mem_noExitCycleVertices_iff_exists_based.mp (baseVertex_mem γ)).choose

/-- `baseCycle γ` is a no-exit cycle based at `baseVertex γ`. -/
theorem isNoExitCycle_baseCycle (γ : NoExitCycleClass V) : (baseCycle γ).IsNoExitCycle :=
  (mem_noExitCycleVertices_iff_exists_based.mp (baseVertex_mem γ)).choose_spec

/-- Every vertex `u ∈ noExitCycleVertices V` lies in the vertex list of the base cycle of its
class. -/
theorem mem_baseCycle_vertices {u : V} (hu : u ∈ noExitCycleVertices V) :
    u ∈ (baseCycle (mk hu)).vertices := by
  have hreach : Reachable (baseVertex (mk hu)) u := by
    rw [← mk_eq_mk_iff (baseVertex_mem (mk hu)) hu, mk_baseVertex]
  obtain ⟨p⟩ := hreach
  exact (isNoExitCycle_baseCycle (mk hu)).mem_vertices_of_path (Path.start_mem_vertices _) p

end NoExitCycleClass

/-- The set `Λ_γ` of directed paths ending at `γ.baseVertex` that do not visit `γ.baseVertex` at
any strictly earlier vertex. -/
structure NoExitTargetPath (γ : NoExitCycleClass V) : Type (max u v) where
  /-- Source vertex of the path. -/
  source : V
  /-- Directed path from `source` to `γ.baseVertex`. -/
  path : Path source γ.baseVertex
  /-- `γ.baseVertex` does not occur strictly prior to the terminal vertex. -/
  notMem_dropLast : γ.baseVertex ∉ path.vertices.dropLast

namespace NoExitTargetPath

/-- Extensionality for `NoExitTargetPath γ`. -/
@[ext] theorem ext {γ : NoExitCycleClass V} {p q : NoExitTargetPath γ}
    (hs : p.source = q.source) (hp : p.path ≍ q.path) : p = q := by
  cases p; cases q; cases hs; cases eq_of_heq hp; rfl

/-- The trivial length-`0` target path at `γ.baseVertex`. -/
noncomputable def nil (γ : NoExitCycleClass V) : NoExitTargetPath γ :=
  ⟨γ.baseVertex, Path.nil, by simp⟩

@[simp, grind =] theorem nil_source (γ : NoExitCycleClass V) : (nil γ).source = γ.baseVertex :=
  rfl

@[simp, grind =] theorem nil_path (γ : NoExitCycleClass V) : (nil γ).path = Path.nil := rfl

/-- Prepending an arrow `e : a ⟶ p.source` from a vertex `a ≠ γ.baseVertex` onto a target path
`p : NoExitTargetPath γ`. -/
noncomputable def prepend {γ : NoExitCycleClass V} {a : V} (ha : a ≠ γ.baseVertex)
    {p : NoExitTargetPath γ} (e : a ⟶ p.source) : NoExitTargetPath γ where
  source := a
  path := e.toPath.comp p.path
  notMem_dropLast := by
    have hdl : (e.toPath.comp p.path).vertices.dropLast = a :: p.path.vertices.dropLast := by
      rw [Path.vertices_comp, Path.vertices_toPath]
      exact List.dropLast_cons_of_ne_nil p.path.vertices_ne_nil
    rw [hdl, List.mem_cons]; push Not; exact ⟨ha.symm, p.notMem_dropLast⟩

@[simp, grind =] theorem prepend_source {γ : NoExitCycleClass V} {a : V} (ha : a ≠ γ.baseVertex)
    {p : NoExitTargetPath γ} (e : a ⟶ p.source) : (prepend ha e).source = a := rfl

@[simp, grind =] theorem prepend_path {γ : NoExitCycleClass V} {a : V} (ha : a ≠ γ.baseVertex)
    {p : NoExitTargetPath γ} (e : a ⟶ p.source) :
    (prepend ha e).path = e.toPath.comp p.path := rfl

/-- Any target path of length `0` equals `nil γ`. -/
theorem eq_nil_of_length_eq_zero {γ : NoExitCycleClass V} {p : NoExitTargetPath γ}
    (h : p.path.length = 0) : p = nil γ := by
  have hs : p.source = γ.baseVertex := Path.eq_of_length_zero p.path h
  rcases p with ⟨s, q, hdl⟩
  dsimp only at hs h; subst hs
  obtain rfl := Path.eq_nil_of_length_zero q h
  rfl

/-- Any target path of positive length has `source ≠ γ.baseVertex` and decomposes as `prepend`. -/
theorem exists_prepend_of_length_pos {γ : NoExitCycleClass V} {p : NoExitTargetPath γ}
    (hp : 0 < p.path.length) :
    ∃ (ha : p.source ≠ γ.baseVertex) (q : NoExitTargetPath γ) (e : p.source ⟶ q.source),
      p = prepend ha e := by
  obtain ⟨z, e, r, hr⟩ := Path.exists_toPath_comp_of_length_pos hp
  have hdl : p.path.vertices.dropLast = p.source :: r.vertices.dropLast := by
    rw [hr, Path.vertices_comp, Path.vertices_toPath]
    exact List.dropLast_cons_of_ne_nil r.vertices_ne_nil
  have hnot := p.notMem_dropLast
  rw [hdl, List.mem_cons] at hnot; push Not at hnot
  exact ⟨hnot.1.symm, ⟨z, r, hnot.2⟩, e, ext rfl (heq_of_eq hr)⟩

/-- Any arrow `e : γ.baseVertex ⟶ p.source` composed with `p.path` equals `γ.baseCycle`. -/
theorem toPath_comp_eq_baseCycle {γ : NoExitCycleClass V} {p : NoExitTargetPath γ}
    (e : γ.baseVertex ⟶ p.source) : e.toPath.comp p.path = γ.baseCycle :=
  (γ.isNoExitCycle_baseCycle).eq_of_isReturnPath
    ((Path.isReturnPath_toPath_comp_iff e p.path).mpr p.notMem_dropLast)

/-- The unique outgoing star element at `γ.baseVertex` (the first arrow of `γ.baseCycle`). -/
noncomputable def baseCycleHead (γ : NoExitCycleClass V) : Star γ.baseVertex :=
  let h := Path.exists_toPath_comp_of_length_pos (γ.isNoExitCycle_baseCycle).length_pos
  ⟨h.choose, h.choose_spec.choose⟩

/-- The tail of `γ.baseCycle` after removing its first arrow, as an element of
`NoExitTargetPath γ`. -/
noncomputable def baseCycleTail (γ : NoExitCycleClass V) : NoExitTargetPath γ :=
  let h := Path.exists_toPath_comp_of_length_pos (γ.isNoExitCycle_baseCycle).length_pos
  let q := h.choose_spec.choose_spec.choose
  have hq : γ.baseCycle = (baseCycleHead γ).2.toPath.comp q :=
    h.choose_spec.choose_spec.choose_spec
  ⟨(baseCycleHead γ).1, q,
    (Path.isReturnPath_toPath_comp_iff (baseCycleHead γ).2 q).mp
      (hq ▸ (γ.isNoExitCycle_baseCycle).isCycle.isReturnPath)⟩

/-- `γ.baseCycle` factors as its first arrow `baseCycleHead γ` followed by `baseCycleTail γ`. -/
theorem baseCycle_eq_head_comp_tail (γ : NoExitCycleClass V) :
    γ.baseCycle = (baseCycleHead γ).2.toPath.comp (baseCycleTail γ).path :=
  (Path.exists_toPath_comp_of_length_pos (γ.isNoExitCycle_baseCycle).length_pos).choose_spec
    |>.choose_spec.choose_spec

/-- Any target path `p : NoExitTargetPath γ` receiving an arrow from `γ.baseVertex` must equal
`baseCycleTail γ`. -/
theorem eq_baseCycleTail_of_hom {γ : NoExitCycleClass V} {p : NoExitTargetPath γ}
    (e : γ.baseVertex ⟶ p.source) : p = baseCycleTail γ := by
  have h1 := toPath_comp_eq_baseCycle e
  have h2 := baseCycle_eq_head_comp_tail γ
  have hstar : (⟨p.source, e⟩ : Star γ.baseVertex) = baseCycleHead γ :=
    (subsingleton_star_of_mem_noExitCycleVertices γ.baseVertex_mem).elim _ _
  have hs : p.source = (baseCycleTail γ).source := congrArg Sigma.fst hstar
  rcases p with ⟨s, q, hdl⟩
  dsimp only at hs e h1 hstar
  subst hs
  have he : e = (baseCycleHead γ).2 := eq_of_heq (Sigma.mk.inj hstar).2
  subst he
  have hq : q = (baseCycleTail γ).path := Path.comp_injective_right _ (h1.trans h2)
  exact ext rfl (heq_of_eq hq)

end NoExitTargetPath

end NoExitCycleCombinatorics

/-! ### 2. Real/ghost paths, monomial spanning, nonvanishing, and `noExitCycleIdeal` -/

namespace RowFiniteLeavittPathAlgebra

section PathsAndSpanning

variable {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V]

/-- Real path evaluation `realPath p` in `RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def realPath {u : V} : ∀ {v : V}, Path u v → RowFiniteLeavittPathAlgebra k V
  | _, .nil => vertex u
  | _, .cons p e => realPath p * arrow e

/-- Ghost path evaluation `ghostPath p` in `RowFiniteLeavittPathAlgebra k V` (order-reversed). -/
noncomputable def ghostPath {u : V} : ∀ {v : V}, Path u v → RowFiniteLeavittPathAlgebra k V
  | _, .nil => vertex u
  | _, .cons p e => ghost e * ghostPath p

@[simp, grind =] theorem realPath_nil (u : V) :
    realPath (k := k) (Path.nil : Path u u) = vertex u := rfl

@[simp, grind =] theorem realPath_cons {u x v : V} (p : Path u x) (e : x ⟶ v) :
    realPath (k := k) (p.cons e) = realPath p * arrow e := rfl

@[simp, grind =] theorem realPath_toPath {u v : V} (e : u ⟶ v) :
    realPath (k := k) e.toPath = arrow e := vertex_mul_arrow e

@[simp, grind =] theorem ghostPath_nil (u : V) :
    ghostPath (k := k) (Path.nil : Path u u) = vertex u := rfl

@[simp, grind =] theorem ghostPath_cons {u x v : V} (p : Path u x) (e : x ⟶ v) :
    ghostPath (k := k) (p.cons e) = ghost e * ghostPath p := rfl

@[simp, grind =] theorem ghostPath_toPath {u v : V} (e : u ⟶ v) :
    ghostPath (k := k) e.toPath = ghost e := ghost_mul_vertex e

@[simp, grind =] theorem vertex_mul_realPath {u v : V} (p : Path u v) :
    vertex (k := k) u * realPath p = realPath p := by
  induction p with
  | nil => exact vertex_mul_self u
  | cons p e ih => rw [realPath_cons, ← mul_assoc, ih]

@[simp, grind =] theorem realPath_mul_vertex {u v : V} (p : Path u v) :
    realPath (k := k) p * vertex v = realPath p := by
  cases p with
  | nil => exact vertex_mul_self u
  | cons p e => rw [realPath_cons, mul_assoc, arrow_mul_vertex]

@[simp, grind =] theorem vertex_mul_ghostPath {u v : V} (p : Path u v) :
    vertex (k := k) v * ghostPath p = ghostPath p := by
  cases p with
  | nil => exact vertex_mul_self u
  | cons p e => rw [ghostPath_cons, ← mul_assoc, vertex_mul_ghost]

@[simp, grind =] theorem ghostPath_mul_vertex {u v : V} (p : Path u v) :
    ghostPath (k := k) p * vertex u = ghostPath p := by
  induction p with
  | nil => exact vertex_mul_self u
  | cons p e ih => rw [ghostPath_cons, mul_assoc, ih]

@[simp, grind =] theorem realPath_comp {u x v : V} (p : Path u x) (q : Path x v) :
    realPath (k := k) (p.comp q) = realPath p * realPath q := by
  induction q with
  | nil => simp
  | cons q e ih => rw [Path.comp_cons, realPath_cons, realPath_cons, ih, mul_assoc]

@[simp, grind =] theorem ghostPath_comp {u x v : V} (p : Path u x) (q : Path x v) :
    ghostPath (k := k) (p.comp q) = ghostPath q * ghostPath p := by
  induction q with
  | nil => simp
  | cons q e ih => rw [Path.comp_cons, ghostPath_cons, ghostPath_cons, ih, mul_assoc]

@[simp, grind =] theorem invol_realPath {u v : V} (p : Path u v) :
    invol k V (realPath p) = ghostPath p := by
  induction p with
  | nil => exact invol_vertex k V u
  | cons p e ih => rw [realPath_cons, ghostPath_cons, invol_mul, invol_arrow, ih]

@[simp, grind =] theorem invol_ghostPath {u v : V} (p : Path u v) :
    invol k V (ghostPath p) = realPath p := by
  rw [← invol_realPath, invol_invol]

/-- Casting a path along vertex equalities does not change its `realPath` evaluation. -/
theorem realPath_cast {u u' v v' : V} (hu : u = u') (hv : v = v') (p : Path u v) :
    realPath (k := k) (p.cast hu hv) = realPath p := by subst hu hv; rfl

/-- Casting a path along vertex equalities does not change its `ghostPath` evaluation. -/
theorem ghostPath_cast {u u' v v' : V} (hu : u = u') (hv : v = v') (p : Path u v) :
    ghostPath (k := k) (p.cast hu hv) = ghostPath p := by subst hu hv; rfl

/-- Every real path `p` lies in degree `(p.length : ℤ)` of `unweightedGrading k V`. -/
theorem realPath_mem_unweightedGrading {u v : V} (p : Path u v) :
    realPath (k := k) p ∈ unweightedGrading k V (p.length : ℤ) := by
  induction p with
  | nil => exact vertex_mem_unweightedGrading u
  | cons p e ih =>
    rw [Path.length_cons, Nat.cast_add, Nat.cast_one, realPath_cons]
    exact SetLike.GradedMul.mul_mem ih (arrow_mem_unweightedGrading e)

/-- `ghostPath p * realPath p = vertex v` for every path `p : Path u v`. -/
@[simp, grind =] theorem ghostPath_mul_realPath_self {u v : V} (p : Path u v) :
    ghostPath (k := k) p * realPath p = vertex v := by
  induction p with
  | nil => exact vertex_mul_self u
  | cons p e ih =>
    rw [ghostPath_cons, realPath_cons, mul_assoc, ← mul_assoc (ghostPath p), ih,
      vertex_mul_arrow, ghost_mul_arrow_self]

/-- Left prefix cancellation: `ghostPath p * realPath (p.comp r) = realPath r`. -/
@[grind =] theorem ghostPath_mul_realPath_comp {u x v : V} (p : Path u x) (r : Path x v) :
    ghostPath (k := k) p * realPath (p.comp r) = realPath r := by
  rw [realPath_comp, ← mul_assoc, ghostPath_mul_realPath_self, vertex_mul_realPath]

/-- Right prefix cancellation: `ghostPath (q.comp r) * realPath q = ghostPath r`. -/
@[grind =] theorem ghostPath_comp_mul_realPath {u x v : V} (q : Path u x) (r : Path x v) :
    ghostPath (k := k) (q.comp r) * realPath q = ghostPath r := by
  rw [ghostPath_comp, mul_assoc, ghostPath_mul_realPath_self, ghostPath_mul_vertex]

/-- Products `ghostPath p * realPath q` vanish whenever `p` and `q` have distinct sources. -/
theorem ghostPath_mul_realPath_of_source_ne {u₁ v₁ u₂ v₂ : V} (h : u₁ ≠ u₂)
    (p : Path u₁ v₁) (q : Path u₂ v₂) : ghostPath (k := k) p * realPath q = 0 := by
  rw [← ghostPath_mul_vertex p, ← vertex_mul_realPath q, mul_assoc,
    ← mul_assoc (vertex u₁), vertex_mul_vertex_of_ne h, zero_mul, mul_zero]

/-- **Prefix trichotomy for `ghostPath p * realPath q`**: for two paths starting at the same
vertex `u`, either `p` is a prefix of `q`, `q` is a prefix of `p`, or `ghostPath p * realPath q`
vanishes. -/
theorem ghostPath_mul_realPath_trichotomy {u v₁ v₂ : V} (p : Path u v₁) (q : Path u v₂) :
    (∃ r : Path v₁ v₂, q = p.comp r) ∨
    (∃ r : Path v₂ v₁, p = q.comp r) ∨
    ghostPath (k := k) p * realPath q = 0 := by
  suffices ∀ n : ℕ, ∀ {u v₁ v₂ : V} (p : Path u v₁) (q : Path u v₂), p.length = n →
      (∃ r : Path v₁ v₂, q = p.comp r) ∨ (∃ r : Path v₂ v₁, p = q.comp r) ∨
        ghostPath (k := k) p * realPath q = 0 from this p.length p q rfl
  intro n
  induction n with
  | zero =>
    intro u v₁ v₂ p q hp
    have hu : u = v₁ := Path.eq_of_length_zero p hp
    subst hu; obtain rfl := Path.eq_nil_of_length_zero p hp
    exact Or.inl ⟨q, (Path.nil_comp q).symm⟩
  | succ n ih =>
    intro u v₁ v₂ p q hp
    by_cases hq0 : q.length = 0
    · have hu : u = v₂ := Path.eq_of_length_zero q hq0
      subst hu; obtain rfl := Path.eq_nil_of_length_zero q hq0
      exact Or.inr (Or.inl ⟨p, (Path.nil_comp p).symm⟩)
    · obtain ⟨z₁, e₁, p', rfl⟩ := Path.exists_toPath_comp_of_length_pos (by omega : 0 < p.length)
      obtain ⟨z₂, e₂, q', rfl⟩ := Path.exists_toPath_comp_of_length_pos (Nat.pos_of_ne_zero hq0)
      by_cases hstar : (⟨z₁, e₁⟩ : Star u) = ⟨z₂, e₂⟩
      · obtain ⟨rfl, he⟩ := Sigma.mk.inj hstar; obtain rfl := eq_of_heq he
        have hp' : p'.length = n := by rw [Path.length_comp, Path.length_toPath] at hp; omega
        rcases ih p' q' hp' with ⟨r, rfl⟩ | ⟨r, rfl⟩ | h0
        · exact Or.inl ⟨r, (Path.comp_assoc _ _ _).symm⟩
        · exact Or.inr (Or.inl ⟨r, (Path.comp_assoc _ _ _).symm⟩)
        · right; right
          rw [ghostPath_comp, realPath_comp, ghostPath_toPath, realPath_toPath, mul_assoc,
            ← mul_assoc (ghost e₁), ghost_mul_arrow_self, vertex_mul_realPath, h0]
      · right; right
        rw [ghostPath_comp, realPath_comp, ghostPath_toPath, realPath_toPath, mul_assoc,
          ← mul_assoc (ghost e₁), ghost_mul_arrow_of_ne (x := ⟨z₁, e₁⟩) (y := ⟨z₂, e₂⟩) hstar,
          zero_mul, mul_zero]

/-- If `q` is a `NoExitTargetPath γ₁` and `p` is a `NoExitTargetPath γ₂`, then
`ghostPath q.path * realPath p.path` vanishes unless `γ₁ = γ₂` and `q = p`. -/
theorem ghostPath_mul_realPath_targetPath_of_ne {γ₁ γ₂ : NoExitCycleClass V}
    (q : NoExitTargetPath γ₁) (p : NoExitTargetPath γ₂)
    (h : (⟨γ₁, q⟩ : Σ γ, NoExitTargetPath γ) ≠ ⟨γ₂, p⟩) :
    ghostPath (k := k) q.path * realPath p.path = 0 := by
  by_cases hs : q.source = p.source
  · rcases q with ⟨s₁, qp, hqdl⟩; rcases p with ⟨s₂, pp, hpdl⟩
    dsimp only at hs h; subst hs
    rcases ghostPath_mul_realPath_trichotomy (k := k) qp pp with ⟨r, rfl⟩ | ⟨r, rfl⟩ | h0
    · exfalso
      have hγ : γ₁ = γ₂ := NoExitCycleClass.eq_of_reachable_baseVertex r.reachable
      subst hγ
      cases r with
      | nil => exact h rfl
      | cons r' f =>
        apply hpdl
        rw [Path.comp_cons, Path.vertices_cons, List.concat_eq_append, List.dropLast_concat,
          Path.vertices_comp]
        exact List.mem_append_right _ (Path.start_mem_vertices r')
    · exfalso
      have hγ : γ₂ = γ₁ := NoExitCycleClass.eq_of_reachable_baseVertex r.reachable
      subst hγ
      cases r with
      | nil => exact h rfl
      | cons r' f =>
        apply hqdl
        rw [Path.comp_cons, Path.vertices_cons, List.concat_eq_append, List.dropLast_concat,
          Path.vertices_comp]
        exact List.mem_append_right _ (Path.start_mem_vertices r')
    · exact h0
  · exact ghostPath_mul_realPath_of_source_ne hs q.path p.path

/-- Along a single arrow `e : u ⟶ v` out of a vertex with subsingleton outgoing star,
`arrow e * ghost e = vertex u`. -/
theorem arrow_mul_ghost_of_subsingleton_star {u v : V} (hsub : Subsingleton (Star u))
    (e : u ⟶ v) : arrow (k := k) e * ghost e = vertex u := by
  have hu : IsRegularVertex u := ⟨⟨⟨v, e⟩⟩, Finite.of_subsingleton⟩
  have hsum := sum_arrow_mul_ghost (k := k) hu
  have hfin : (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset =
      {⟨v, e⟩} := by ext x; simp [hsub.elim x ⟨v, e⟩]
  rw [hfin, Finset.sum_singleton] at hsum; exact hsum

/-- Along any path `p : Path u v` having no exit (`¬ p.HasExit`), `realPath p * ghostPath p`
recovers `vertex u`. -/
theorem realPath_mul_ghostPath_of_not_hasExit {u v : V} {p : Path u v} (hp : ¬ p.HasExit) :
    realPath (k := k) p * ghostPath p = vertex u := by
  induction p with
  | nil => exact vertex_mul_self u
  | @cons x y p' e ih =>
    rw [Path.hasExit_cons] at hp; push Not at hp
    have hsub : Subsingleton (Star x) := ⟨fun s₁ s₂ ↦ (hp.2 s₁.1 s₁.2).trans (hp.2 s₂.1 s₂.2).symm⟩
    rw [realPath_cons, ghostPath_cons, mul_assoc, ← mul_assoc (arrow e),
      arrow_mul_ghost_of_subsingleton_star hsub e, vertex_mul_ghostPath, ih hp.1]

/-- Every two-sided ideal of `RowFiniteLeavittPathAlgebra k V` is closed under `k`-scalar
multiplication (via local units). -/
theorem smul_mem_twoSidedIdeal (I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V))
    (r : k) {x : RowFiniteLeavittPathAlgebra k V} (hx : x ∈ I) : r • x ∈ I := by
  obtain ⟨F, hL, -⟩ := exists_finsetVertexSum_mul_eq k V x
  rw [← hL, ← smul_mul_assoc]
  exact I.mul_mem_left (r • finsetVertexSum F) x hx

variable (k V) in
/-- The set of real-ghost monomials `realPath p * ghostPath q` (with shared target vertex). -/
def realGhostMonomialSet : Set (RowFiniteLeavittPathAlgebra k V) :=
  {x | ∃ (u v w : V) (p : Path u w) (q : Path v w), x = realPath p * ghostPath q}

/-- Definitional unfolding of `realGhostMonomialSet`. -/
theorem realGhostMonomialSet_def :
    realGhostMonomialSet k V =
      {x | ∃ (u v w : V) (p : Path u w) (q : Path v w), x = realPath p * ghostPath q} := rfl

/-- The product of two real-ghost monomials lies in the `k`-linear span of real-ghost monomials. -/
theorem realGhostMonomial_mul_mem_span {u₁ v₁ w₁ u₂ v₂ w₂ : V}
    (p₁ : Path u₁ w₁) (q₁ : Path v₁ w₁) (p₂ : Path u₂ w₂) (q₂ : Path v₂ w₂) :
    (realPath (k := k) p₁ * ghostPath q₁) * (realPath p₂ * ghostPath q₂) ∈
      Submodule.span k (realGhostMonomialSet k V) := by
  by_cases h : v₁ = u₂
  · subst h
    have hassoc : (realPath (k := k) p₁ * ghostPath q₁) * (realPath p₂ * ghostPath q₂) =
        realPath p₁ * (ghostPath q₁ * realPath p₂) * ghostPath q₂ := by simp only [mul_assoc]
    rw [hassoc]
    rcases ghostPath_mul_realPath_trichotomy (k := k) q₁ p₂ with ⟨r, rfl⟩ | ⟨r, rfl⟩ | h0
    · rw [ghostPath_mul_realPath_comp, ← realPath_comp]
      exact Submodule.subset_span ⟨u₁, v₂, w₂, p₁.comp r, q₂, rfl⟩
    · rw [ghostPath_comp_mul_realPath, mul_assoc, ← ghostPath_comp]
      exact Submodule.subset_span ⟨u₁, v₂, w₁, p₁, q₂.comp r, rfl⟩
    · rw [h0, mul_zero, zero_mul]; exact Submodule.zero_mem _
  · rw [mul_assoc, ← mul_assoc (ghostPath q₁), ghostPath_mul_realPath_of_source_ne h, zero_mul,
      mul_zero]
    exact Submodule.zero_mem _

/-- Every element of `RowFiniteLeavittPathAlgebra k V` lies in the `k`-linear span of real-ghost
monomials `realPath p * ghostPath q`. -/
theorem span_realGhostMonomialSet_eq_top :
    Submodule.span k (realGhostMonomialSet k V) = ⊤ := by
  let S : NonUnitalSubalgebra k (RowFiniteLeavittPathAlgebra k V) :=
    { carrier := (Submodule.span k (realGhostMonomialSet k V) : Set _)
      zero_mem' := Submodule.zero_mem _
      add_mem' := fun hx hy ↦ Submodule.add_mem _ hx hy
      smul_mem' := fun r _ hx ↦ Submodule.smul_mem _ r hx
      mul_mem' := fun {x y} hx hy ↦ by
        refine Submodule.span_induction (p := fun a _ ↦ a * y ∈ Submodule.span k _)
          (fun a ha ↦ ?_) (by simp)
          (fun a₁ a₂ _ _ ih₁ ih₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂)
          (fun c a _ ih ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih) hx
        rcases ha with ⟨u₁, v₁, w₁, p₁, q₁, rfl⟩
        refine Submodule.span_induction (p := fun b _ ↦ _ * b ∈ Submodule.span k _)
          (fun b hb ↦ ?_) (by simp)
          (fun b₁ b₂ _ _ ih₁ ih₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂)
          (fun c b _ ih ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih) hy
        rcases hb with ⟨u₂, v₂, w₂, p₂, q₂, rfl⟩
        exact realGhostMonomial_mul_mem_span p₁ q₁ p₂ q₂ }
  let incl : S →ₙₐ[k] RowFiniteLeavittPathAlgebra k V :=
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hcomp : incl.comp (lift (vp := fun u ↦ (⟨vertex u, Submodule.subset_span
        ⟨u, u, u, Path.nil, Path.nil, by simp⟩⟩ : S))
      (ep := fun a b e ↦ ⟨arrow e, Submodule.subset_span
        ⟨a, b, b, e.toPath, Path.nil, by simp⟩⟩)
      (gp := fun a b e ↦ ⟨ghost e, Submodule.subset_span
        ⟨b, a, b, Path.nil, e.toPath, by simp⟩⟩)
      (h_idem := fun u ↦ Subtype.ext (vertex_mul_self u))
      (h_orth := fun _ _ h ↦ Subtype.ext (vertex_mul_vertex_of_ne h))
      (h_ve := fun _ _ e ↦ Subtype.ext (vertex_mul_arrow e))
      (h_ev := fun _ _ e ↦ Subtype.ext (arrow_mul_vertex e))
      (h_vg := fun _ _ e ↦ Subtype.ext (vertex_mul_ghost e))
      (h_gv := fun _ _ e ↦ Subtype.ext (ghost_mul_vertex e))
      (h_ck1_diag := fun _ _ e ↦ Subtype.ext (ghost_mul_arrow_self e))
      (h_ck1_off := fun _ _ _ h ↦ Subtype.ext (ghost_mul_arrow_of_ne h))
      (h_ck2 := fun u hu ↦ Subtype.ext (by
        change incl (∑ x ∈ _, _) = vertex u
        rw [map_sum]
        exact sum_arrow_mul_ghost hu))) = NonUnitalAlgHom.id k _ := by
    apply hom_ext
    · intro u; simp [incl]
    · intro _ _ e; simp [incl]
    · intro _ _ e; simp [incl]
  rw [eq_top_iff]
  intro x _
  have hx := DFunLike.congr_fun hcomp x
  change Subtype.val _ = x at hx
  rw [← hx]
  exact Subtype.prop _

/-! #### Nonvanishing of vertices via faithful free-module representation -/

section Nonvanishing

private noncomputable def starCard {u : V} (hu : IsRegularVertex u) : ℕ :=
  have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
  @Fintype.card (Star u) (Fintype.ofFinite (Star u))

private theorem starCard_pos {u : V} (hu : IsRegularVertex u) : 0 < starCard hu := by
  have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
  exact @Fintype.card_pos (Star u) (Fintype.ofFinite (Star u))
    (isRegularVertex_iff_nonempty_star.mp hu).1

private noncomputable def starFinEquiv {u : V} (hu : IsRegularVertex u) :
    Star u ≃ Fin (starCard hu) :=
  have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
  let _ := Fintype.ofFinite (Star u)
  Fintype.equivFin (Star u)

private abbrev FreeRepBasis (V : Type u) [Quiver.{v} V] :=
  V × List (Σ a b : V, a ⟶ b) × ℕ

variable (k) in
private noncomputable def freeRepP (u : V) :
    Module.End k (FreeRepBasis V →₀ k) :=
  Finsupp.linearCombination k fun b ↦ by
    classical exact if b.1 = u then Finsupp.single b 1 else 0

variable (k) in
private noncomputable def freeRepS ⦃a b : V⦄ (e : a ⟶ b) :
    Module.End k (FreeRepBasis V →₀ k) :=
  Finsupp.linearCombination k fun x ↦ by
    classical
    exact if ha : IsRegularVertex a then
      if x.1 = b then
        Finsupp.single (a, x.2.1, starCard ha * x.2.2 + (starFinEquiv ha ⟨b, e⟩).1) 1 else 0
    else if x.1 = b then Finsupp.single (a, ⟨a, b, e⟩ :: x.2.1, x.2.2) 1 else 0

variable (k) in
private noncomputable def freeRepT ⦃a b : V⦄ (e : a ⟶ b) :
    Module.End k (FreeRepBasis V →₀ k) :=
  Finsupp.linearCombination k fun x ↦ by
    classical
    exact if ha : IsRegularVertex a then
      if x.1 = a ∧ x.2.2 % starCard ha = (starFinEquiv ha ⟨b, e⟩).1 then
        Finsupp.single (b, x.2.1, x.2.2 / starCard ha) 1 else 0
    else match x.2.1 with
      | [] => 0
      | η :: w' => if x.1 = a ∧ η = ⟨a, b, e⟩ then Finsupp.single (b, w', x.2.2) 1 else 0

private theorem end_finsupp_ext {B : Type*} {f g : Module.End k (B →₀ k)}
    (h : ∀ b : B, f (Finsupp.single b 1) = g (Finsupp.single b 1)) : f = g :=
  Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring (by simpa using h b)

variable (k V) in
private noncomputable def freeRepHom :
    RowFiniteLeavittPathAlgebra k V →ₙₐ[k] Module.End k (FreeRepBasis V →₀ k) := by
  classical
  have hP : ∀ (u : V) (x : FreeRepBasis V),
      freeRepP k u (Finsupp.single x 1) = if x.1 = u then Finsupp.single x 1 else 0 := fun u x ↦ by
    simp only [freeRepP, Finsupp.linearCombination_single, one_smul]
  have hS_reg : ∀ {a b : V} (ha : IsRegularVertex a) (e : a ⟶ b) (x : FreeRepBasis V),
      freeRepS k e (Finsupp.single x 1) = if x.1 = b then
        Finsupp.single (a, x.2.1, starCard ha * x.2.2 + (starFinEquiv ha ⟨b, e⟩).1) 1 else 0 :=
    fun ha e x ↦ by
      simp only [freeRepS, Finsupp.linearCombination_single, one_smul, dite_eq_left ha]
  have hS_sing : ∀ {a b : V} (ha : ¬ IsRegularVertex a) (e : a ⟶ b) (x : FreeRepBasis V),
      freeRepS k e (Finsupp.single x 1) =
        if x.1 = b then Finsupp.single (a, ⟨a, b, e⟩ :: x.2.1, x.2.2) 1 else 0 :=
    fun ha e x ↦ by
      simp only [freeRepS, Finsupp.linearCombination_single, one_smul, dite_eq_right ha]
  have hT_reg : ∀ {a b : V} (ha : IsRegularVertex a) (e : a ⟶ b) (x : FreeRepBasis V),
      freeRepT k e (Finsupp.single x 1) =
        if x.1 = a ∧ x.2.2 % starCard ha = (starFinEquiv ha ⟨b, e⟩).1 then
          Finsupp.single (b, x.2.1, x.2.2 / starCard ha) 1 else 0 :=
    fun ha e x ↦ by
      simp only [freeRepT, Finsupp.linearCombination_single, one_smul, dite_eq_left ha]
  have hT_sing : ∀ {a b : V} (ha : ¬ IsRegularVertex a) (e : a ⟶ b) (x : FreeRepBasis V),
      freeRepT k e (Finsupp.single x 1) = match x.2.1 with
        | [] => 0
        | η :: w' => if x.1 = a ∧ η = ⟨a, b, e⟩ then Finsupp.single (b, w', x.2.2) 1 else 0 :=
    fun ha e x ↦ by
      simp only [freeRepT, Finsupp.linearCombination_single, one_smul, dite_eq_right ha]
  refine lift (vp := freeRepP k) (ep := freeRepS k) (gp := freeRepT k) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u; refine end_finsupp_ext fun x ↦ ?_
    change freeRepP k u (freeRepP k u (Finsupp.single x 1)) = _
    rw [hP]; split_ifs with hx <;> simp [hP, hx]
  · intro u v hne; refine end_finsupp_ext fun x ↦ ?_
    change freeRepP k u (freeRepP k v (Finsupp.single x 1)) = 0
    rw [hP]; split_ifs with hx
    · rw [hP, ite_eq_right (hx ▸ hne.symm)]
    · exact map_zero _
  · intro a b e; refine end_finsupp_ext fun x ↦ ?_
    change freeRepP k a (freeRepS k e (Finsupp.single x 1)) = _
    by_cases ha : IsRegularVertex a
    · rw [hS_reg ha]; split_ifs <;> simp [hP]
    · rw [hS_sing ha]; split_ifs <;> simp [hP]
  · intro a b e; refine end_finsupp_ext fun x ↦ ?_
    change freeRepS k e (freeRepP k b (Finsupp.single x 1)) = _
    rw [hP]; by_cases ha : IsRegularVertex a
    · split_ifs with hx
      · rfl
      · rw [map_zero, hS_reg ha, ite_eq_right hx]
    · split_ifs with hx
      · rfl
      · rw [map_zero, hS_sing ha, ite_eq_right hx]
  · intro a b e; refine end_finsupp_ext fun x ↦ ?_
    change freeRepP k b (freeRepT k e (Finsupp.single x 1)) = _
    by_cases ha : IsRegularVertex a
    · rw [hT_reg ha]; split_ifs <;> simp [hP]
    · rw [hT_sing ha]
      rcases x with ⟨v, _ | ⟨η, w'⟩, r⟩
      · exact map_zero _
      · dsimp only; split_ifs <;> simp [hP]
  · intro a b e; refine end_finsupp_ext fun x ↦ ?_
    change freeRepT k e (freeRepP k a (Finsupp.single x 1)) = _
    rw [hP]; by_cases ha : IsRegularVertex a
    · split_ifs with hx
      · rfl
      · rw [map_zero, hT_reg ha, ite_eq_right (fun h ↦ hx h.1)]
    · split_ifs with hx
      · rfl
      · rw [map_zero, hT_sing ha]
        rcases x with ⟨v, _ | ⟨η, w'⟩, r⟩
        · rfl
        · exact (ite_eq_right fun h ↦ hx h.1).symm
  · intro a b e; refine end_finsupp_ext fun x ↦ ?_
    change freeRepT k e (freeRepS k e (Finsupp.single x 1)) = _
    rw [hP]; by_cases ha : IsRegularVertex a
    · rw [hS_reg ha]; split_ifs with hx
      · rw [hT_reg ha]
        have hj := (starFinEquiv ha ⟨b, e⟩).2
        have hmod : (starCard ha * x.2.2 + (starFinEquiv ha ⟨b, e⟩).1) % starCard ha =
            (starFinEquiv ha ⟨b, e⟩).1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        have hdiv : (starCard ha * x.2.2 + (starFinEquiv ha ⟨b, e⟩).1) / starCard ha = x.2.2 := by
          rw [Nat.mul_add_div (starCard_pos ha), Nat.div_eq_of_lt hj, add_zero]
        rw [ite_eq_left ⟨rfl, hmod⟩, hdiv]; rcases x with ⟨v, l, n⟩; subst hx; rfl
      · exact map_zero _
    · rw [hS_sing ha]; split_ifs with hx
      · rw [hT_sing ha]; dsimp only; rw [ite_eq_left ⟨rfl, rfl⟩]
        rcases x with ⟨v, l, n⟩; subst hx; rfl
      · exact map_zero _
  · intro a s₁ s₂ hne; refine end_finsupp_ext fun x ↦ ?_
    change freeRepT k s₁.2 (freeRepS k s₂.2 (Finsupp.single x 1)) = 0
    by_cases ha : IsRegularVertex a
    · rw [hS_reg ha]; split_ifs with hx
      · rw [hT_reg ha]
        have hj := (starFinEquiv ha s₂).2
        have hmod : (starCard ha * x.2.2 + (starFinEquiv ha s₂).1) % starCard ha =
            (starFinEquiv ha s₂).1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        refine ite_eq_right fun ⟨_, heq⟩ ↦ ?_
        rw [hmod] at heq
        exact hne ((starFinEquiv ha).injective (Fin.ext heq.symm))
      · exact map_zero _
    · rw [hS_sing ha]; split_ifs with hx
      · rw [hT_sing ha]; dsimp only
        refine ite_eq_right fun ⟨_, heq⟩ ↦ ?_
        have h1 : s₂.1 = s₁.1 := congrArg (fun t : Σ a b : V, a ⟶ b ↦ t.2.1) heq
        have h2 : s₂.2 ≍ s₁.2 := by
          cases s₁; cases s₂; dsimp only at h1; subst h1
          exact (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
        exact hne (Sigma.ext h1.symm h2.symm)
      · exact map_zero _
  · intro u hu; refine end_finsupp_ext fun x ↦ ?_
    rw [LinearMap.sum_apply, hP]
    split_ifs with hx
    · let y₀ : Star u := (starFinEquiv hu).symm
        ⟨x.2.2 % starCard hu, Nat.mod_lt _ (starCard_pos hu)⟩
      rw [Finset.sum_eq_single y₀]
      · change freeRepS k y₀.2 (freeRepT k y₀.2 (Finsupp.single x 1)) = _
        have hy₀ : (starFinEquiv hu y₀).1 = x.2.2 % starCard hu := by
          simp only [y₀, Equiv.apply_symm_apply]
        rw [hT_reg hu, ite_eq_left ⟨hx, hy₀.symm⟩, hS_reg hu, ite_eq_left rfl, hy₀, Nat.div_add_mod]
        rcases x with ⟨v, l, n⟩; subst hx; rfl
      · intro y _ hy
        change freeRepS k y.2 (freeRepT k y.2 (Finsupp.single x 1)) = 0
        rw [hT_reg hu, ite_eq_right]
        · exact map_zero _
        · rintro ⟨-, hmod⟩
          exact hy ((starFinEquiv hu).injective (Fin.ext
            (by simpa only [y₀, Equiv.apply_symm_apply] using hmod.symm)))
      · intro hy₀; exact absurd (by simp) hy₀
    · refine Finset.sum_eq_zero fun y _ ↦ ?_
      change freeRepS k y.2 (freeRepT k y.2 (Finsupp.single x 1)) = 0
      rw [hT_reg hu, ite_eq_right (fun h ↦ hx h.1), map_zero]

/-- Over any nontrivial commutative ring `k` and arbitrary quiver `V`, every vertex generator
`vertex u` is nonzero in `RowFiniteLeavittPathAlgebra k V`. -/
@[simp] theorem vertex_ne_zero [Nontrivial k] (u : V) :
    vertex (k := k) u ≠ 0 := by
  classical
  intro h0
  have hρ : freeRepHom k V (vertex u) = 0 := by rw [h0, map_zero]
  rw [freeRepHom, lift_vertex] at hρ
  have heval := LinearMap.congr_fun hρ (Finsupp.single (u, [], 0) (1 : k))
  simp only [freeRepP, Finsupp.linearCombination_single, one_smul, ↓reduceIte,
    LinearMap.zero_apply] at heval
  exact Finsupp.single_ne_zero.mpr one_ne_zero heval

/-- Over any nontrivial commutative ring `k`, every real path evaluation is nonzero. -/
theorem realPath_ne_zero [Nontrivial k] {u v : V} (p : Path u v) :
    realPath (k := k) p ≠ 0 := fun h0 ↦
  vertex_ne_zero (k := k) v (by rw [← ghostPath_mul_realPath_self p, h0, mul_zero])

/-- Over any nontrivial commutative ring `k`, every ghost path evaluation is nonzero. -/
theorem ghostPath_ne_zero [Nontrivial k] {u v : V} (p : Path u v) :
    ghostPath (k := k) p ≠ 0 := fun h0 ↦
  vertex_ne_zero (k := k) v (by rw [← ghostPath_mul_realPath_self p, h0, zero_mul])

/-- `RowFiniteLeavittPathAlgebra k V` is nontrivial whenever `k` is nontrivial and `V` is
nonempty. -/
instance instNontrivial [Nontrivial k] [Nonempty V] :
    Nontrivial (RowFiniteLeavittPathAlgebra k V) :=
  let ⟨u⟩ := ‹Nonempty V›; ⟨⟨vertex u, 0, vertex_ne_zero u⟩⟩

end Nonvanishing

variable (k V) in
/-- The two-sided ideal `I(P_c(V))` of `RowFiniteLeavittPathAlgebra k V` generated by all vertices
lying on cycles without exits. -/
noncomputable def noExitCycleIdeal : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V) :=
  TwoSidedIdeal.span (vertex '' noExitCycleVertices V)

variable (k V) in
/-- Definitional unfolding of `RowFiniteLeavittPathAlgebra.noExitCycleIdeal`. -/
theorem noExitCycleIdeal_def :
    noExitCycleIdeal k V = TwoSidedIdeal.span (vertex '' noExitCycleVertices V) := rfl

variable (k V) in
/-- Every vertex lying on a cycle without exit belongs to `noExitCycleIdeal k V`. -/
theorem vertex_mem_noExitCycleIdeal {u : V} (hu : u ∈ noExitCycleVertices V) :
    vertex (k := k) u ∈ noExitCycleIdeal k V :=
  TwoSidedIdeal.subset_span ⟨u, hu, rfl⟩

end PathsAndSpanning

end RowFiniteLeavittPathAlgebra

end Quiver
