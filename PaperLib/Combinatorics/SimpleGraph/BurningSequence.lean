module

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Round-by-Round Graph Burning Sequences and Strong-Product Metric Bounds

This module develops the dynamic round-by-round graph burning process, its equivalence with the
static closed-ball covering formulation (`SimpleGraph.IsBurningSeq`, `SimpleGraph.burningNumber`),
and extended-distance / factor-burning lower bounds for strong products `G ⊠ H` and `G ⊠ ⊤`:

1. **Round-by-round burning process (`SimpleGraph.burnStep`, `SimpleGraph.burnRoundSet`,
   `SimpleGraph.IsRoundBurningSeq`)**: single-round fire propagation without decidability binders,
   exact step-by-step identity `G.burnStep (G.closedBallFinset x r) = G.closedBallFinset x (r + 1)`,
   equality with `SimpleGraph.burnedFinset`, Bonato's pairwise-distance characterization of round
   burning sequences, and equivalence of the dynamic and static burning numbers.
2. **Metric balls and burning lower bounds in strong products (`G ⊠ H`, `G ⊠ ⊤`)**: coordinate
   extended-distance lower bounds, factor burning-number lower bounds `β(G) ≤ β(G ⊠ H)` and
   `β(H) ≤ β(G ⊠ H)`, and exact extended distances and positive-radius closed balls in `G ⊠ ⊤`.
3. **Concrete `[Nontrivial]` witnesses**: dynamic vs. static separation on `completeGraph (Fin 3)`,
   an explicit round-by-round burning sequence on `pathGraph 4`, and exact strong-product burning
   number evaluation on `pathGraph 3 ⊠ completeGraph (Fin 2)`.

## Main declarations

- `SimpleGraph.burnStep`, `SimpleGraph.burnStep_def`, `SimpleGraph.mem_burnStep`,
  `SimpleGraph.burnStep_closedBallFinset`
- `SimpleGraph.burnRoundSet`, `SimpleGraph.burnRoundSet_eq_burnedFinset`,
  `SimpleGraph.burnRoundSet_self`, `SimpleGraph.mem_burnRoundSet_iff`
- `SimpleGraph.IsRoundBurningSeq`, `SimpleGraph.IsRoundBurningSeq.isBurningSeq`,
  `SimpleGraph.Iso.isRoundBurningSeq_iff`,
  `SimpleGraph.isRoundBurningSeq_iff_edist_and_isBurningSeq`,
  `SimpleGraph.Connected.isRoundBurningSeq_iff_dist_and_isBurningSeq`,
  `SimpleGraph.exists_isRoundBurningSeq_burningNumber`,
  `SimpleGraph.burningNumber_eq_sInf_isRoundBurningSeq`
- `SimpleGraph.edist_fst_le_edist_strongProd`, `SimpleGraph.edist_snd_le_edist_strongProd`,
  `SimpleGraph.burningNumber_le_strongProd_left`, `SimpleGraph.burningNumber_le_strongProd_right`,
  `SimpleGraph.edist_strongProd_top_of_ne`, `SimpleGraph.edist_strongProd_top_of_eq`,
  `SimpleGraph.closedBallFinset_strongProd_top_of_pos`
- `SimpleGraph.exists_nontrivial_isRoundBurningSeq_and_not`,
  `SimpleGraph.exists_nontrivial_isRoundBurningSeq_pathGraph_four`,
  `SimpleGraph.burningNumber_pathGraph_three_strongProd_completeGraph_two`
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.GrundyDomination (strongProd_adj)

/-! ### Round-by-Round Graph Burning Process -/

section RoundBurning

variable {V W : Type*} [Fintype V]

/-- One round of fire propagation from a burned vertex set `S : Finset V` in `G : SimpleGraph V`:
every vertex in `S` stays burned, and every neighbor of a vertex in `S` becomes burned. -/
noncomputable def burnStep (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical exact Finset.univ.filter fun y ↦ y ∈ S ∨ ∃ u ∈ S, G.Adj u y

/-- Explicit `Finset.filter` characterization of `SimpleGraph.burnStep`. -/
theorem burnStep_def (G : SimpleGraph V) (S : Finset V) [DecidableEq V] [DecidableRel G.Adj] :
    G.burnStep S = Finset.univ.filter fun y ↦ y ∈ S ∨ ∃ u ∈ S, G.Adj u y := by
  ext y; simp [burnStep]

/-- A vertex `y` belongs to `G.burnStep S` if and only if `y ∈ S` or `y` is adjacent in `G` to
some vertex `u ∈ S`. -/
@[simp, grind =] theorem mem_burnStep {G : SimpleGraph V} {S : Finset V} {y : V} :
    y ∈ G.burnStep S ↔ y ∈ S ∨ ∃ u ∈ S, G.Adj u y := by
  simp [burnStep]

/-- Every already burned vertex remains burned after one propagation step. -/
theorem subset_burnStep (G : SimpleGraph V) (S : Finset V) : S ⊆ G.burnStep S :=
  fun _ hy ↦ mem_burnStep.mpr (.inl hy)

/-- Fire propagation is monotone with respect to inclusion of burned sets. -/
@[gcongr] theorem burnStep_mono {G : SimpleGraph V} {S T : Finset V} (h : S ⊆ T) :
    G.burnStep S ⊆ G.burnStep T := fun _ hy ↦ by
  rcases mem_burnStep.mp hy with hy | ⟨u, hu, hadj⟩
  · exact mem_burnStep.mpr (.inl (h hy))
  · exact mem_burnStep.mpr (.inr ⟨u, h hu, hadj⟩)

/-- Propagating fire from the empty set yields the empty set. -/
@[simp] theorem burnStep_empty (G : SimpleGraph V) : G.burnStep ∅ = ∅ := by
  ext y; simp

/-- Fire propagation distributes over binary unions of burned sets. -/
theorem burnStep_union [DecidableEq V] (G : SimpleGraph V) (S T : Finset V) :
    G.burnStep (S ∪ T) = G.burnStep S ∪ G.burnStep T := by
  ext y
  simp only [mem_burnStep, Finset.mem_union]
  constructor
  · rintro ((hy | hy) | ⟨u, hu | hu, hadj⟩)
    · exact .inl (.inl hy)
    · exact .inr (.inl hy)
    · exact .inl (.inr ⟨u, hu, hadj⟩)
    · exact .inr (.inr ⟨u, hu, hadj⟩)
  · rintro ((hy | ⟨u, hu, hadj⟩) | (hy | ⟨u, hu, hadj⟩))
    · exact .inl (.inl hy)
    · exact .inr ⟨u, .inl hu, hadj⟩
    · exact .inl (.inr hy)
    · exact .inr ⟨u, .inr hu, hadj⟩

/-- One step of fire propagation expands a closed metric ball of radius `r` to the closed metric
ball of radius `r + 1`. -/
@[simp] theorem burnStep_closedBallFinset (G : SimpleGraph V) (x : V) (r : ℕ) :
    G.burnStep (G.closedBallFinset x r) = G.closedBallFinset x (r + 1) := by
  ext y
  simp only [mem_burnStep, mem_closedBallFinset]
  constructor
  · rintro (hy | ⟨u, hu, hadj⟩)
    · exact hy.trans (by exact_mod_cast Nat.le_succ r)
    · calc
        G.edist x y ≤ G.edist x u + G.edist u y := G.edist_triangle
        _ ≤ (r : ℕ∞) + 1 := add_le_add hu (edist_eq_one_iff_adj.mpr hadj).le
        _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  · intro hy
    have hne_top : G.edist x y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hy
    obtain ⟨d, hd⟩ : ∃ d : ℕ, G.edist x y = d :=
      ⟨(G.edist x y).toNat, (ENat.natCast_toNat hne_top).symm⟩
    have hdr : d ≤ r + 1 := by rw [hd] at hy; exact_mod_cast hy
    rcases le_or_gt d r with hle | hgt
    · exact .inl (hd.trans_le (Nat.cast_le.mpr hle))
    · have hdeq : d = r + 1 := by omega
      obtain ⟨w, hw⟩ := G.exists_walk_of_edist_eq_coe (hd.trans (congrArg Nat.cast hdeq))
      cases hrw : w.reverse with
      | nil =>
        have hlen := congrArg Walk.length hrw
        rw [Walk.length_reverse, hw, Walk.length_nil] at hlen
        omega
      | @cons _ u _ hadj w' =>
        right
        refine ⟨u, ?_, hadj.symm⟩
        have hlen := congrArg Walk.length hrw
        rw [Walk.length_reverse, hw, Walk.length_cons] at hlen
        have hw'len : w'.length = r := by omega
        calc
          G.edist x u = G.edist u x := edist_comm
          _ ≤ w'.length := edist_le w'
          _ = r := by rw [hw'len]

/-- The set of burned vertices after `t` rounds of the dynamic graph burning process with source
sequence `x : Fin k → V`: at round `0` no vertex is burned, and at round `t + 1` fire spreads one
step from the previously burned set and (if `t < k`) the new fire source `x ⟨t, h⟩` is ignited. -/
noncomputable def burnRoundSet (G : SimpleGraph V) {k : ℕ} (x : Fin k → V) : ℕ → Finset V
  | 0 => ∅
  | t + 1 => by
      classical
      exact (if h : t < k then {x ⟨t, h⟩} else ∅) ∪ G.burnStep (G.burnRoundSet x t)

/-- At round `0`, no vertices are burned. -/
@[simp, grind =] theorem burnRoundSet_zero (G : SimpleGraph V) {k : ℕ} (x : Fin k → V) :
    G.burnRoundSet x 0 = ∅ := rfl

/-- Explicit recurrence step for `SimpleGraph.burnRoundSet` at `t + 1`. -/
theorem burnRoundSet_succ [DecidableEq V] (G : SimpleGraph V) {k : ℕ} (x : Fin k → V) (t : ℕ) :
    G.burnRoundSet x (t + 1) =
      (if h : t < k then {x ⟨t, h⟩} else ∅) ∪ G.burnStep (G.burnRoundSet x t) := by
  ext y; simp [burnRoundSet]

/-- Membership characterization for one round transition of `SimpleGraph.burnRoundSet`. -/
theorem mem_burnRoundSet_succ {G : SimpleGraph V} {k : ℕ} {x : Fin k → V} {t : ℕ} {y : V} :
    y ∈ G.burnRoundSet x (t + 1) ↔
      (∃ h : t < k, y = x ⟨t, h⟩) ∨ y ∈ G.burnStep (G.burnRoundSet x t) := by
  classical
  rw [burnRoundSet_succ, Finset.mem_union]
  by_cases ht : t < k
  · simp [ht]
  · simp [ht]

/-- The burned set at round `t` is monotone in `t`. -/
theorem burnRoundSet_mono (G : SimpleGraph V) {k : ℕ} (x : Fin k → V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    G.burnRoundSet x t₁ ⊆ G.burnRoundSet x t₂ := by
  induction ht with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih =>
    intro y hy
    exact mem_burnRoundSet_succ.mpr (.inr (G.subset_burnStep _ (ih hy)))

/-- For every `t ≤ k`, the dynamic burned set `G.burnRoundSet x t` equals the static burned set
`G.burnedFinset t` of the length-`t` prefix of `x`. -/
theorem burnRoundSet_eq_burnedFinset (G : SimpleGraph V) {k : ℕ} (x : Fin k → V) {t : ℕ}
    (ht : t ≤ k) :
    G.burnRoundSet x t =
      G.burnedFinset t (fun j : Fin t ↦ x ⟨j.val, lt_of_lt_of_le j.isLt ht⟩) := by
  induction t with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ k := Nat.le_of_succ_le ht
    have hmk : m < k := ht
    ext y
    rw [mem_burnRoundSet_succ, ih hm, mem_burnStep, mem_burnedFinset]
    simp only [mem_burnedFinset, hmk, exists_true_left]
    constructor
    · rintro (rfl | (⟨j, hj⟩ | ⟨u, ⟨j, hj⟩, hadj⟩))
      · exact ⟨Fin.last m, by simp⟩
      · refine ⟨j.castSucc, hj.trans (Nat.cast_le.mpr ?_)⟩
        simp only [Fin.val_castSucc]; omega
      · refine ⟨j.castSucc, ?_⟩
        have hstep : y ∈ G.burnStep (G.closedBallFinset (x ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)
            (m - 1 - j.val)) :=
          mem_burnStep.mpr (.inr ⟨u, mem_closedBallFinset.mpr hj, hadj⟩)
        rw [burnStep_closedBallFinset, mem_closedBallFinset] at hstep
        simpa only [Fin.val_castSucc, Nat.add_sub_cancel,
          show m - 1 - j.val + 1 = m - j.val by omega] using hstep
    · rintro ⟨j, hj⟩
      by_cases hjm : j.val = m
      · left
        have hj_eq : j = Fin.last m := Fin.ext hjm
        subst hj_eq
        simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero,
          nonpos_iff_eq_zero, edist_eq_zero_iff] at hj
        exact hj.symm
      · right
        have hjlt : j.val < m := by omega
        have hrad : m + 1 - 1 - j.val = m - 1 - j.val + 1 := by omega
        rw [hrad] at hj
        have hmem : y ∈ G.burnStep (G.closedBallFinset (x ⟨j.val, lt_of_lt_of_le hjlt hm⟩)
            (m - 1 - j.val)) := by
          rw [burnStep_closedBallFinset, mem_closedBallFinset]
          exact hj
        rcases mem_burnStep.mp hmem with hmem | ⟨u, hu, hadj⟩
        · exact .inl ⟨⟨j.val, hjlt⟩, mem_closedBallFinset.mp hmem⟩
        · exact .inr ⟨u, ⟨⟨j.val, hjlt⟩, mem_closedBallFinset.mp hu⟩, hadj⟩

/-- After all `k` rounds, `G.burnRoundSet x k` coincides with `G.burnedFinset k x`. -/
@[simp] theorem burnRoundSet_self (G : SimpleGraph V) {k : ℕ} (x : Fin k → V) :
    G.burnRoundSet x k = G.burnedFinset k x := by
  simpa using G.burnRoundSet_eq_burnedFinset x le_rfl

/-- Extended-distance membership characterization of `G.burnRoundSet x t` for `t ≤ k`. -/
theorem mem_burnRoundSet_iff {G : SimpleGraph V} {k : ℕ} {x : Fin k → V} {t : ℕ} (ht : t ≤ k)
    {y : V} :
    y ∈ G.burnRoundSet x t ↔ ∃ j : Fin k, j.val < t ∧ G.edist (x j) y ≤ (t - 1 - j.val : ℕ) := by
  rw [G.burnRoundSet_eq_burnedFinset x ht, mem_burnedFinset]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt ht⟩, j.isLt, hj⟩,
    fun ⟨j, hjt, hj⟩ ↦ ⟨⟨j.val, hjt⟩, hj⟩⟩

/-- Prefix invariance: `G.burnRoundSet x t` depends only on the entries of `x` at indices `< t`. -/
theorem burnRoundSet_congr (G : SimpleGraph V) {k : ℕ} {x y : Fin k → V} {t : ℕ} (ht : t ≤ k)
    (hxy : ∀ j : Fin k, j.val < t → x j = y j) :
    G.burnRoundSet x t = G.burnRoundSet y t := by
  ext v
  simp only [mem_burnRoundSet_iff ht]
  constructor <;> rintro ⟨j, hjt, hv⟩
  · exact ⟨j, hjt, hxy j hjt ▸ hv⟩
  · exact ⟨j, hjt, (hxy j hjt).symm ▸ hv⟩

/-- A sequence `x : Fin k → V` is a round-by-round burning sequence of length `k` for `G` if each
source `x t` is unburned before round `t + 1` and all vertices of `G` are burned after `k`
rounds. -/
def IsRoundBurningSeq (G : SimpleGraph V) (k : ℕ) (x : Fin k → V) : Prop :=
  (∀ t : Fin k, x t ∉ G.burnRoundSet x t.val) ∧ G.burnRoundSet x k = Finset.univ

/-- Definitional expansion of `SimpleGraph.IsRoundBurningSeq`. -/
theorem isRoundBurningSeq_def (G : SimpleGraph V) (k : ℕ) (x : Fin k → V) :
    G.IsRoundBurningSeq k x =
      ((∀ t : Fin k, x t ∉ G.burnRoundSet x t.val) ∧ G.burnRoundSet x k = Finset.univ) := rfl

/-- Characterization of `SimpleGraph.IsRoundBurningSeq` via unburned sources and static burning. -/
@[simp, grind =] theorem isRoundBurningSeq_iff {G : SimpleGraph V} {k : ℕ} {x : Fin k → V} :
    G.IsRoundBurningSeq k x ↔
      (∀ t : Fin k, x t ∉ G.burnRoundSet x t.val) ∧ G.IsBurningSeq k x := by
  rw [isRoundBurningSeq_def, burnRoundSet_self, isBurningSeq_def]

/-- Every round-by-round burning sequence is a static burning sequence (`SimpleGraph.IsBurningSeq`).
-/
theorem IsRoundBurningSeq.isBurningSeq {G : SimpleGraph V} {k : ℕ} {x : Fin k → V}
    (hx : G.IsRoundBurningSeq k x) : G.IsBurningSeq k x :=
  (isRoundBurningSeq_iff.mp hx).2

/-- The sources of a round-by-round burning sequence are pairwise distinct. -/
theorem IsRoundBurningSeq.injective {G : SimpleGraph V} {k : ℕ} {x : Fin k → V}
    (hx : G.IsRoundBurningSeq k x) : Function.Injective x := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : x j ∈ G.burnRoundSet x j.val := by
      rw [mem_burnRoundSet_iff j.isLt.le]
      exact ⟨i, hlt, by simp [hij]⟩
    exact hx.1 j hmem
  · have hmem : x i ∈ G.burnRoundSet x i.val := by
      rw [mem_burnRoundSet_iff i.isLt.le]
      exact ⟨j, hgt, by simp [hij]⟩
    exact hx.1 i hmem

/-- Bonato's pairwise-distance characterization of round-by-round burning sequences:
`x : Fin k → V` is a round-by-round burning sequence for `G` if and only if
`|(i : ℤ) - (j : ℤ)| ≤ G.edist (x i) (x j)` for all `i, j : Fin k` and `G.IsBurningSeq k x`. -/
theorem isRoundBurningSeq_iff_edist_and_isBurningSeq {G : SimpleGraph V} {k : ℕ} {x : Fin k → V} :
    G.IsRoundBurningSeq k x ↔
      (∀ i j : Fin k, (Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) : ℕ∞) ≤ G.edist (x i) (x j)) ∧
        G.IsBurningSeq k x := by
  rw [isRoundBurningSeq_iff]
  refine and_congr_left fun _ ↦ ⟨fun h i j ↦ ?_, fun h t ht ↦ ?_⟩
  · rcases lt_trichotomy i.val j.val with hij | hij | hij
    · by_contra! hlt
      have hle : G.edist (x i) (x j) ≤ ((j.val - 1 - i.val : ℕ) : ℕ∞) := by
        have hgap : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = (j.val - 1 - i.val) + 1 := by omega
        rw [hgap, Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (ENat.natCast_ne_top _)] at hlt
        exact hlt
      exact h j ((mem_burnRoundSet_iff j.isLt.le).mpr ⟨i, hij, hle⟩)
    · have : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = 0 := by omega
      simp [this]
    · by_contra! hlt
      have hle : G.edist (x j) (x i) ≤ ((i.val - 1 - j.val : ℕ) : ℕ∞) := by
        rw [edist_comm] at hlt
        have hgap : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = (i.val - 1 - j.val) + 1 := by omega
        rw [hgap, Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (ENat.natCast_ne_top _)] at hlt
        exact hlt
      exact h i ((mem_burnRoundSet_iff i.isLt.le).mpr ⟨j, hij, hle⟩)
  · obtain ⟨j, hjt, hj⟩ := (mem_burnRoundSet_iff t.isLt.le).mp ht
    have hdist := h j t
    have hgap : Int.natAbs ((j.val : ℤ) - (t.val : ℤ)) = (t.val - 1 - j.val) + 1 := by omega
    rw [hgap] at hdist
    have hcontra : ((t.val - 1 - j.val + 1 : ℕ) : ℕ∞) ≤ ((t.val - 1 - j.val : ℕ) : ℕ∞) :=
      hdist.trans hj
    have hnat : t.val - 1 - j.val + 1 ≤ t.val - 1 - j.val := Nat.cast_le.mp hcontra
    omega

/-- On a connected finite simple graph `G`, `x : Fin k → V` is a round-by-round burning sequence if
and only if `|(i : ℤ) - (j : ℤ)| ≤ G.dist (x i) (x j)` for all `i, j : Fin k` and
`G.IsBurningSeq k x`. -/
theorem Connected.isRoundBurningSeq_iff_dist_and_isBurningSeq {G : SimpleGraph V} (hG : G.Connected)
    {k : ℕ} {x : Fin k → V} :
    G.IsRoundBurningSeq k x ↔
      (∀ i j : Fin k, Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ G.dist (x i) (x j)) ∧
        G.IsBurningSeq k x := by
  rw [isRoundBurningSeq_iff_edist_and_isBurningSeq]
  refine and_congr_left fun _ ↦ forall₂_congr fun i j ↦ ?_
  rw [← (hG (x i) (x j)).coe_dist_eq_edist, Nat.cast_le]

section Iso

variable [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms transport one-step fire propagation via `Finset.map`. -/
theorem Iso.burnStep_map (e : G ≃g H) (S : Finset V) :
    (G.burnStep S).map e.toEquiv.toEmbedding = H.burnStep (S.map e.toEquiv.toEmbedding) := by
  ext y
  simp only [Finset.mem_map, mem_burnStep, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨z, hz | ⟨u, hu, hadj⟩, rfl⟩
    · exact .inl ⟨z, hz, rfl⟩
    · exact .inr ⟨e u, ⟨u, hu, rfl⟩, e.map_rel_iff.mpr hadj⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨v, ⟨u, hu, rfl⟩, hadj⟩)
    · exact ⟨z, .inl hz, rfl⟩
    · exact ⟨e.symm y, .inr ⟨u, hu, by simpa using e.symm.map_rel_iff.mpr hadj⟩,
        e.apply_symm_apply y⟩

/-- Graph isomorphisms transport round-by-round burned vertex sets via `Finset.map`. -/
theorem Iso.burnRoundSet_map (e : G ≃g H) {k : ℕ} (x : Fin k → V) (t : ℕ) :
    (G.burnRoundSet x t).map e.toEquiv.toEmbedding = H.burnRoundSet (e ∘ x) t := by
  induction t with
  | zero => simp
  | succ m ih =>
    ext y
    simp only [Finset.mem_map, mem_burnRoundSet_succ, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨z, ⟨hm, rfl⟩ | hz, rfl⟩
      · exact .inl ⟨hm, rfl⟩
      · right
        rw [← ih, ← e.burnStep_map]
        exact Finset.mem_map.mpr ⟨z, hz, rfl⟩
    · rintro (⟨hm, rfl⟩ | hy)
      · exact ⟨x ⟨m, hm⟩, .inl ⟨hm, rfl⟩, rfl⟩
      · rw [← ih, ← e.burnStep_map, Finset.mem_map] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        exact ⟨z, .inr hz, rfl⟩

/-- Graph isomorphisms preserve and reflect round-by-round burning sequences. -/
theorem Iso.isRoundBurningSeq_iff (e : G ≃g H) {k : ℕ} {x : Fin k → V} :
    H.IsRoundBurningSeq k (e ∘ x) ↔ G.IsRoundBurningSeq k x := by
  rw [SimpleGraph.isRoundBurningSeq_iff, SimpleGraph.isRoundBurningSeq_iff, e.isBurningSeq_iff]
  refine and_congr_left fun _ ↦ forall_congr' fun t ↦ ?_
  rw [← e.burnRoundSet_map, Finset.mem_map]
  simp

end Iso

/-- Replacing an already-burned source `x t₀ ∈ G.burnRoundSet x t₀.val` by any vertex `u`
preserves `G.IsBurningSeq k`. -/
private lemma isBurningSeq_update_of_mem_burnRoundSet {G : SimpleGraph V} {k : ℕ} {x : Fin k → V}
    (hx : G.IsBurningSeq k x) (t₀ : Fin k) (hmem : x t₀ ∈ G.burnRoundSet x t₀.val) (u : V) :
    G.IsBurningSeq k (Function.update x t₀ u) := by
  obtain ⟨j₀, hj₀lt, hj₀⟩ := (mem_burnRoundSet_iff t₀.isLt.le).mp hmem
  rw [isBurningSeq_iff] at hx ⊢
  intro y
  obtain ⟨i, hi⟩ := hx y
  by_cases hit : i = t₀
  · subst hit
    have hj₀ne : j₀ ≠ i := Fin.ne_of_lt hj₀lt
    refine ⟨j₀, ?_⟩
    rw [Function.update_of_ne hj₀ne]
    calc
      G.edist (x j₀) y ≤ G.edist (x j₀) (x i) + G.edist (x i) y := G.edist_triangle
      _ ≤ ((i.val - 1 - j₀.val : ℕ) : ℕ∞) + ((k - 1 - i.val : ℕ) : ℕ∞) := add_le_add hj₀ hi
      _ = (((i.val - 1 - j₀.val) + (k - 1 - i.val) : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ ((k - 1 - j₀.val : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
  · exact ⟨i, by rwa [Function.update_of_ne hit]⟩

/-- Every finite simple graph `G` admits an optimal round-by-round burning sequence of length
`G.burningNumber`. -/
theorem exists_isRoundBurningSeq_burningNumber (G : SimpleGraph V) :
    ∃ x : Fin G.burningNumber → V, G.IsRoundBurningSeq G.burningNumber x := by
  set k := G.burningNumber
  have hrepair : ∀ m ≤ k, ∃ x : Fin k → V,
      (∀ t : Fin k, t.val < m → x t ∉ G.burnRoundSet x t.val) ∧ G.IsBurningSeq k x := by
    intro m hm
    induction m with
    | zero =>
      obtain ⟨x, hx⟩ := G.exists_isBurningSeq_burningNumber
      exact ⟨x, fun t ht ↦ (Nat.not_lt_zero _ ht).elim, hx⟩
    | succ m ih =>
      obtain ⟨x, hpre, hx⟩ := ih (Nat.le_of_succ_le hm)
      let t₀ : Fin k := ⟨m, hm⟩
      by_cases hmem : x t₀ ∈ G.burnRoundSet x t₀.val
      · have hne_univ : G.burnRoundSet x m ≠ Finset.univ := by
          intro huniv
          rw [G.burnRoundSet_eq_burnedFinset x (Nat.le_of_succ_le hm)] at huniv
          exact G.not_isBurningSeq_of_lt_burningNumber hm _ huniv
        have hex : ∃ u : V, u ∉ G.burnRoundSet x m := by
          by_contra hall
          push Not at hall
          exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
        obtain ⟨u, hu⟩ := hex
        let x' : Fin k → V := Function.update x t₀ u
        have hcongr : ∀ t ≤ m, G.burnRoundSet x' t = G.burnRoundSet x t := fun t ht ↦
          G.burnRoundSet_congr (ht.trans (Nat.le_of_succ_le hm)) fun j hjt ↦ by
            have hjne : j ≠ t₀ := by
              intro hEq; subst hEq; dsimp [t₀] at hjt; omega
            exact Function.update_of_ne hjne u x
        refine ⟨x', fun t ht ↦ ?_, isBurningSeq_update_of_mem_burnRoundSet hx t₀ hmem u⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | heq
        · have htne : t ≠ t₀ := by
            intro hEq; subst hEq; dsimp [t₀] at hlt; omega
          rw [hcongr t.val hlt.le]
          simpa [x', Function.update_of_ne htne] using hpre t hlt
        · have hteq : t = t₀ := Fin.ext heq
          subst hteq
          rw [hcongr m le_rfl]
          simpa [x', t₀] using hu
      · refine ⟨x, fun t ht ↦ ?_, hx⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | heq
        · exact hpre t hlt
        · have hteq : t = t₀ := Fin.ext heq
          exact hteq ▸ hmem
  obtain ⟨x, hvalid, hx⟩ := hrepair k le_rfl
  exact ⟨x, isRoundBurningSeq_iff.mpr ⟨fun t ↦ hvalid t t.isLt, hx⟩⟩

/-- The burning number `G.burningNumber` equals the least length `k` admitting a round-by-round
burning sequence `G.IsRoundBurningSeq k x`. -/
theorem burningNumber_eq_sInf_isRoundBurningSeq (G : SimpleGraph V) :
    G.burningNumber = sInf {k : ℕ | ∃ x : Fin k → V, G.IsRoundBurningSeq k x} := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx⟩ := G.exists_isRoundBurningSeq_burningNumber
    refine le_csInf ⟨G.burningNumber, x, hx⟩ ?_
    rintro k ⟨y, hy⟩
    exact G.burningNumber_le_of_isBurningSeq hy.isBurningSeq
  · exact Nat.sInf_le G.exists_isRoundBurningSeq_burningNumber

end RoundBurning

/-! ### Metric Balls and Burning Lower Bounds in Strong Products -/

section StrongProdBurning

variable {V W : Type*}

/-- Projecting a walk in the strong product `G ⊠ H` onto the first coordinate yields a walk of no
greater length in `G`. -/
private lemma exists_walk_fst_strongProd {G : SimpleGraph V} {H : SimpleGraph W} {p q : V × W}
    (w : (G ⊠ H).Walk p q) : ∃ w₁ : G.Walk p.1 q.1, w₁.length ≤ w.length := by
  induction w with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons a b c hadj w' ih =>
    obtain ⟨w₁, hw₁⟩ := ih
    rcases (strongProd_adj.mp hadj).2.1 with hab | hab
    · exact ⟨w₁.copy hab.symm rfl, by simpa [Walk.length_cons] using hw₁.trans (Nat.le_succ _)⟩
    · exact ⟨.cons hab w₁, by simp only [Walk.length_cons]; omega⟩

/-- Projecting a walk in the strong product `G ⊠ H` onto the second coordinate yields a walk of no
greater length in `H`. -/
private lemma exists_walk_snd_strongProd {G : SimpleGraph V} {H : SimpleGraph W} {p q : V × W}
    (w : (G ⊠ H).Walk p q) : ∃ w₂ : H.Walk p.2 q.2, w₂.length ≤ w.length := by
  induction w with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons a b c hadj w' ih =>
    obtain ⟨w₂, hw₂⟩ := ih
    rcases (strongProd_adj.mp hadj).2.2 with hab | hab
    · exact ⟨w₂.copy hab.symm rfl, by simpa [Walk.length_cons] using hw₂.trans (Nat.le_succ _)⟩
    · exact ⟨.cons hab w₂, by simp only [Walk.length_cons]; omega⟩

/-- First-coordinate extended distance is bounded above by extended distance in `G ⊠ H`. -/
theorem edist_fst_le_edist_strongProd (G : SimpleGraph V) (H : SimpleGraph W) (p q : V × W) :
    G.edist p.1 q.1 ≤ (G ⊠ H).edist p q := by
  rw [edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨w₁, hw₁⟩ := exists_walk_fst_strongProd w
  exact (edist_le w₁).trans (Nat.cast_le.mpr hw₁)

/-- Second-coordinate extended distance is bounded above by extended distance in `G ⊠ H`. -/
theorem edist_snd_le_edist_strongProd (G : SimpleGraph V) (H : SimpleGraph W) (p q : V × W) :
    H.edist p.2 q.2 ≤ (G ⊠ H).edist p q := by
  rw [edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨w₂, hw₂⟩ := exists_walk_snd_strongProd w
  exact (edist_le w₂).trans (Nat.cast_le.mpr hw₂)

/-- The burning number of `G` is at most that of the strong product `G ⊠ H` for any nonempty
finite graph `H`. -/
theorem burningNumber_le_strongProd_left [Fintype V] [Fintype W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.burningNumber ≤ (G ⊠ H).burningNumber := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  obtain ⟨z, hz⟩ := (G ⊠ H).exists_isBurningSeq_burningNumber
  refine G.burningNumber_le_of_isBurningSeq (x := fun i ↦ (z i).1) ?_
  rw [isBurningSeq_iff] at hz ⊢
  intro u
  obtain ⟨k, hk⟩ := hz (u, w₀)
  exact ⟨k, (edist_fst_le_edist_strongProd G H (z k) (u, w₀)).trans hk⟩

/-- The burning number of `H` is at most that of the strong product `G ⊠ H` for any nonempty
finite graph `G`. -/
theorem burningNumber_le_strongProd_right [Fintype V] [Fintype W] [Nonempty V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    H.burningNumber ≤ (G ⊠ H).burningNumber := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨z, hz⟩ := (G ⊠ H).exists_isBurningSeq_burningNumber
  refine H.burningNumber_le_of_isBurningSeq (x := fun i ↦ (z i).2) ?_
  rw [isBurningSeq_iff] at hz ⊢
  intro w
  obtain ⟨k, hk⟩ := hz (v₀, w)
  exact ⟨k, (edist_snd_le_edist_strongProd G H (z k) (v₀, w)).trans hk⟩

/-- Lifting a walk of positive length in `G` from `u₁` to `u₂` to a walk of the same length in
`G ⊠ ⊤` between `(u₁, w₁)` and `(u₂, w₂)`. -/
private lemma lift_walk_strongProd_top {G : SimpleGraph V} {u₁ u₂ : V} (w : G.Walk u₁ u₂)
    (hne : u₁ ≠ u₂) (w₁ w₂ : W) :
    ∃ W' : (G ⊠ (⊤ : SimpleGraph W)).Walk (u₁, w₁) (u₂, w₂), W'.length = w.length := by
  cases w with
  | nil => exact (hne rfl).elim
  | @cons _ v _ hadj w' =>
    have hstep : (G ⊠ (⊤ : SimpleGraph W)).Adj (u₁, w₁) (v, w₂) := by
      refine strongProd_adj.mpr ⟨?_, .inr hadj, ?_⟩
      · intro heq; exact G.ne_of_adj hadj (congrArg Prod.fst heq)
      · exact (eq_or_ne w₁ w₂).imp id fun h ↦ by simp [h]
    let liftRest : ∀ {a b : V} (p : G.Walk a b),
        ∃ P : (G ⊠ (⊤ : SimpleGraph W)).Walk (a, w₂) (b, w₂), P.length = p.length := by
      intro a b p
      induction p with
      | nil => exact ⟨.nil, rfl⟩
      | @cons x y z hxy p' ih =>
        obtain ⟨P', hP'⟩ := ih
        have hadj' : (G ⊠ (⊤ : SimpleGraph W)).Adj (x, w₂) (y, w₂) :=
          strongProd_adj.mpr ⟨fun h ↦ G.ne_of_adj hxy (congrArg Prod.fst h), .inr hxy, .inl rfl⟩
        exact ⟨.cons hadj' P', by simp [hP']⟩
    obtain ⟨P', hP'⟩ := liftRest w'
    exact ⟨.cons hstep P', by simp [hP']⟩

/-- In the strong product `G ⊠ ⊤`, pairs with distinct first coordinates `u₁ ≠ u₂` have exact
extended distance equal to `G.edist u₁ u₂`. -/
theorem edist_strongProd_top_of_ne (G : SimpleGraph V) {u₁ u₂ : V} (hne : u₁ ≠ u₂) (w₁ w₂ : W) :
    (G ⊠ (⊤ : SimpleGraph W)).edist (u₁, w₁) (u₂, w₂) = G.edist u₁ u₂ := by
  refine le_antisymm ?_ (edist_fst_le_edist_strongProd G (⊤ : SimpleGraph W) (u₁, w₁) (u₂, w₂))
  rw [edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨W', hW'⟩ := lift_walk_strongProd_top w hne w₁ w₂
  exact (edist_le W').trans_eq (by rw [hW'])

/-- In the strong product `G ⊠ ⊤`, distinct pairs with the same first coordinate are adjacent, so
their extended distance equals `1`. -/
theorem edist_strongProd_top_of_eq (G : SimpleGraph V) (u : V) {w₁ w₂ : W} (hne : w₁ ≠ w₂) :
    (G ⊠ (⊤ : SimpleGraph W)).edist (u, w₁) (u, w₂) = 1 := by
  refine edist_eq_one_iff_adj.mpr ?_
  exact strongProd_adj.mpr ⟨fun h ↦ hne (congrArg Prod.snd h), .inl rfl, .inr (by simp [hne])⟩

/-- Every closed ball of positive radius `r ≥ 1` in `G ⊠ ⊤` is the product of the radius-`r`
closed ball in `G` with `Finset.univ : Finset W`. -/
theorem closedBallFinset_strongProd_top_of_pos [Fintype V] [Fintype W] (G : SimpleGraph V)
    (u : V) (w : W) {r : ℕ} (hr : 1 ≤ r) :
    (G ⊠ (⊤ : SimpleGraph W)).closedBallFinset (u, w) r =
      G.closedBallFinset u r ×ˢ (Finset.univ : Finset W) := by
  ext ⟨v, w'⟩
  simp only [mem_closedBallFinset, Finset.mem_product, Finset.mem_univ, and_true]
  by_cases huv : u = v
  · subst huv
    by_cases hww' : w = w'
    · subst hww'; simp
    · rw [edist_strongProd_top_of_eq G u hww', edist_self]
      have h1r : (1 : ℕ∞) ≤ (r : ℕ∞) := by exact_mod_cast hr
      simp [h1r]
  · rw [edist_strongProd_top_of_ne G huv w w']

end StrongProdBurning

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete dynamic vs. static separation witness on the nontrivial complete graph
`completeGraph (Fin 3)`: `![0, 1]` is a round-by-round burning sequence of length `2`, whereas
`![0, 0]` is a static burning sequence of length `2` that is not round-by-round. -/
theorem exists_nontrivial_isRoundBurningSeq_and_not :
    Nontrivial (Fin 3) ∧
      (completeGraph (Fin 3)).IsRoundBurningSeq 2 ![0, 1] ∧
      (completeGraph (Fin 3)).IsBurningSeq 2 ![0, 0] ∧
      ¬ (completeGraph (Fin 3)).IsRoundBurningSeq 2 ![0, 0] := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [isRoundBurningSeq_iff_edist_and_isBurningSeq, completeGraph_eq_top]
    refine ⟨fun i j ↦ ?_, isBurningSeq_succ_iff.mpr fun y ↦ ⟨0, ?_⟩⟩
    · fin_cases i <;> fin_cases j <;> simp [edist_top_of_ne]
    · by_cases hy : (0 : Fin 3) = y
      · subst hy; simp
      · simp [edist_top_of_ne hy]
  · rw [completeGraph_eq_top, isBurningSeq_succ_iff]
    intro y
    refine ⟨0, ?_⟩
    by_cases hy : (0 : Fin 3) = y
    · subst hy; simp
    · simp [edist_top_of_ne hy]
  · rw [isRoundBurningSeq_iff_edist_and_isBurningSeq]
    intro ⟨hdist, _⟩
    have h01 := hdist 0 1
    simp at h01

/-- Concrete optimal round-by-round witness on `pathGraph 4`: `(pathGraph 4).burningNumber = 2`
and `![1, 3]` is a round-by-round burning sequence of length `2`. -/
theorem exists_nontrivial_isRoundBurningSeq_pathGraph_four :
    Nontrivial (Fin 4) ∧
      (pathGraph 4).burningNumber = 2 ∧
      (pathGraph 4).IsRoundBurningSeq 2 ![1, 3] := by
  refine ⟨inferInstance, burningNumber_pathGraph_four, ?_⟩
  rw [isRoundBurningSeq_iff_edist_and_isBurningSeq]
  refine ⟨fun i j ↦ ?_, isBurningSeq_succ_iff.mpr fun y ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [edist_pathGraph]
  · fin_cases y
    · exact ⟨0, by simp [edist_pathGraph]⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [edist_pathGraph]⟩
    · exact ⟨1, by simp⟩

/-- Concrete strong-product burning evaluation via `burningNumber_le_strongProd_left` and
`closedBallFinset_strongProd_top_of_pos`: `(pathGraph 3 ⊠ completeGraph (Fin 2)).burningNumber = 2`.
-/
theorem burningNumber_pathGraph_three_strongProd_completeGraph_two :
    (pathGraph 3 ⊠ completeGraph (Fin 2)).burningNumber = 2 := by
  have hburn3 : (pathGraph 3).burningNumber = 2 := by
    rw [burningNumber_pathGraph]
    push_cast
    have hle : ⌈Real.sqrt (3 : ℝ)⌉₊ ≤ 2 := by
      rw [Nat.ceil_le, Real.sqrt_le_iff]
      norm_num
    have hgt : 1 < ⌈Real.sqrt (3 : ℝ)⌉₊ := by
      rw [Nat.lt_ceil, Nat.cast_one]
      nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    omega
  refine le_antisymm ?_ ?_
  · let x : Fin 2 → Fin 3 × Fin 2 := ![(1, 0), (0, 1)]
    refine burningNumber_le_of_isBurningSeq (x := x) ?_
    rw [completeGraph_eq_top, isBurningSeq_succ_iff]
    rintro ⟨v, w⟩
    refine ⟨0, ?_⟩
    have hmem : (v, w) ∈
        ((pathGraph 3) ⊠ (⊤ : SimpleGraph (Fin 2))).closedBallFinset (1, 0) 1 := by
      rw [closedBallFinset_strongProd_top_of_pos (pathGraph 3) 1 0 le_rfl]
      refine Finset.mem_product.mpr ⟨mem_closedBallFinset.mpr ?_, Finset.mem_univ w⟩
      fin_cases v <;> simp [edist_pathGraph]
    simpa [x] using mem_closedBallFinset.mp hmem
  · exact hburn3 ▸ (pathGraph 3).burningNumber_le_strongProd_left (completeGraph (Fin 2))

end Witnesses

end SimpleGraph
