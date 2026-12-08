module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.RotationMap

/-!
# Facial Walks and Cycle-Space Generation in Finite Planar Maps

This module builds on `RotationMap` to establish:

1. **Facial walks** (`RotationScheme.HasFiniteFace`, `RotationScheme.faceLen`,
   `RotationScheme.faceWalk`, `RotationScheme.finiteFaceWalks`), uniform for finite and locally
   finite infinite rotation schemes.
2. **Facial cycle-space generation** (`RotationScheme.IsPlanarMap.generatesClosedWalks_faces`):
   in any finite genus-0 planar map `(G, R)`, facial walks and singletons generate all closed walks
   of `G`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Facial Walks of a Rotation Scheme -/

section FacialWalks

variable {V W : Type*}

/-- A dart `d` lies on a finite facial walk of `R` if some positive power of `R.facePerm`
fixes `d`. -/
def RotationScheme.HasFiniteFace {G : SimpleGraph V} (R : G.RotationScheme) (d : G.Dart) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (R.facePerm ^ n) d = d

/-- Every dart of a finite graph lies on a finite facial walk. -/
theorem RotationScheme.hasFiniteFace_of_finite [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d : G.Dart) : R.HasFiniteFace d := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  exact ⟨orderOf R.facePerm, orderOf_pos _, by rw [pow_orderOf_eq_one]; rfl⟩

/-- `HasFiniteFace` is invariant along `facePerm`-cycles. -/
lemma RotationScheme.hasFiniteFace_sameCycle {G : SimpleGraph V} (R : G.RotationScheme)
    {d₁ d₂ : G.Dart} (hsc : R.facePerm.SameCycle d₁ d₂) :
    R.HasFiniteFace d₁ ↔ R.HasFiniteFace d₂ := by
  have haux : ∀ {a b : G.Dart}, R.facePerm.SameCycle a b →
      R.HasFiniteFace a → R.HasFiniteFace b := by
    rintro a b ⟨k, rfl⟩ ⟨n, hn, hpow⟩
    refine ⟨n, hn, ?_⟩
    change (R.facePerm ^ (n : ℤ)) ((R.facePerm ^ k) a) = (R.facePerm ^ k) a
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add, Equiv.Perm.mul_apply]
    change (R.facePerm ^ k) ((R.facePerm ^ n) a) = (R.facePerm ^ k) a
    rw [hpow]
  exact ⟨haux hsc, haux hsc.symm⟩

/-- Length of the facial walk of `d` in `R` (or `0` if the face is infinite). -/
noncomputable def RotationScheme.faceLen {G : SimpleGraph V} (R : G.RotationScheme) (d : G.Dart) :
    ℕ := by
  classical
  exact if h : R.HasFiniteFace d then Nat.find h else 0

lemma RotationScheme.faceLen_pos {G : SimpleGraph V} {R : G.RotationScheme} {d : G.Dart}
    (h : R.HasFiniteFace d) : 0 < R.faceLen d := by
  classical
  simp only [RotationScheme.faceLen, h, ↓reduceDIte]
  exact (Nat.find_spec h).1

lemma RotationScheme.pow_faceLen_facePerm {G : SimpleGraph V} {R : G.RotationScheme} {d : G.Dart}
    (h : R.HasFiniteFace d) : (R.facePerm ^ R.faceLen d) d = d := by
  classical
  simp only [RotationScheme.faceLen, h, ↓reduceDIte]
  exact (Nat.find_spec h).2

lemma RotationScheme.pow_ne_self_of_lt_faceLen {G : SimpleGraph V} {R : G.RotationScheme}
    {d : G.Dart} (h : R.HasFiniteFace d) {k : ℕ} (hk0 : 0 < k) (hk : k < R.faceLen d) :
    (R.facePerm ^ k) d ≠ d := by
  classical
  simp only [RotationScheme.faceLen, h, ↓reduceDIte] at hk
  intro heq
  exact Nat.find_min h hk ⟨hk0, heq⟩

lemma RotationScheme.pow_facePerm_mod_faceLen {G : SimpleGraph V} {R : G.RotationScheme}
    {d : G.Dart} (h : R.HasFiniteFace d) (k : ℕ) :
    (R.facePerm ^ (k % R.faceLen d)) d = (R.facePerm ^ k) d := by
  have hmul : ∀ q : ℕ, (R.facePerm ^ (q * R.faceLen d)) d = d := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, R.pow_faceLen_facePerm h, ih]
  conv_rhs => rw [← Nat.div_add_mod k (R.faceLen d), add_comm, pow_add, Equiv.Perm.mul_apply,
    mul_comm (R.faceLen d), hmul]

lemma RotationScheme.pow_facePerm_inj_of_lt_faceLen {G : SimpleGraph V} {R : G.RotationScheme}
    {d : G.Dart} (h : R.HasFiniteFace d) {i j : ℕ}
    (hi : i < R.faceLen d) (hj : j < R.faceLen d)
    (heq : (R.facePerm ^ i) d = (R.facePerm ^ j) d) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi heq.symm (by omega)).symm
  by_contra hne
  have hlt : 0 < j - i := by omega
  have hltL : j - i < R.faceLen d := by omega
  have hfix : (R.facePerm ^ (j - i)) d = d := by
    apply (R.facePerm ^ i).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hij]
    exact heq.symm
  exact R.pow_ne_self_of_lt_faceLen h hlt hltL hfix

lemma RotationScheme.faceLen_of_sameCycle {G : SimpleGraph V} {R : G.RotationScheme}
    {d₁ d₂ : G.Dart} (hsc : R.facePerm.SameCycle d₁ d₂) : R.faceLen d₁ = R.faceLen d₂ := by
  classical
  have hiff := R.hasFiniteFace_sameCycle hsc
  by_cases h1 : R.HasFiniteFace d₁
  · have h2 : R.HasFiniteFace d₂ := hiff.mp h1
    have haux : ∀ {a b : G.Dart}, R.facePerm.SameCycle a b → R.HasFiniteFace a →
        R.HasFiniteFace b → R.faceLen b ≤ R.faceLen a := by
      rintro a b ⟨k, rfl⟩ ha hb
      simp only [RotationScheme.faceLen, hb, ↓reduceDIte]
      refine Nat.find_min' hb ⟨R.faceLen_pos ha, ?_⟩
      change (R.facePerm ^ (R.faceLen a : ℤ)) ((R.facePerm ^ k) a) = (R.facePerm ^ k) a
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add, Equiv.Perm.mul_apply]
      change (R.facePerm ^ k) ((R.facePerm ^ R.faceLen a) a) = (R.facePerm ^ k) a
      rw [R.pow_faceLen_facePerm ha]
    exact le_antisymm (haux hsc.symm h2 h1) (haux hsc h1 h2)
  · have h2 : ¬ R.HasFiniteFace d₂ := mt hiff.mpr h1
    simp [RotationScheme.faceLen, h1, h2]

lemma RotationScheme.faceLen_facePerm {G : SimpleGraph V} (R : G.RotationScheme) (d : G.Dart) :
    R.faceLen (R.facePerm d) = R.faceLen d :=
  R.faceLen_of_sameCycle (Equiv.Perm.SameCycle.symm ⟨1, rfl⟩)

lemma RotationScheme.two_le_faceLen {G : SimpleGraph V} {R : G.RotationScheme} {d : G.Dart}
    (h : R.HasFiniteFace d) : 2 ≤ R.faceLen d := by
  have hpos := R.faceLen_pos h
  by_contra hlt
  have h1 : R.faceLen d = 1 := by omega
  have hfix := R.pow_faceLen_facePerm h
  rw [h1, pow_one] at hfix
  exact d.snd_ne_fst ((R.fst_facePerm d).symm.trans (congrArg (fun x : G.Dart ↦ x.fst) hfix))

lemma RotationScheme.three_le_faceLen_of_rot_ne {G : SimpleGraph V} {R : G.RotationScheme}
    {d : G.Dart} (h : R.HasFiniteFace d) (hne : R.rot d.symm ≠ d.symm) : 3 ≤ R.faceLen d := by
  have h2 := R.two_le_faceLen h
  by_contra hlt
  have heq2 : R.faceLen d = 2 := by omega
  have hfix := R.pow_faceLen_facePerm h
  rw [heq2, pow_two, Equiv.Perm.mul_apply] at hfix
  have hfst : (R.rot d.symm).fst = d.snd := R.fst_rot d.symm
  have hsnd : (R.rot d.symm).snd = d.fst := by
    have := congrArg (fun x : G.Dart ↦ x.fst) hfix
    rw [R.fst_facePerm (R.facePerm d)] at this
    exact this
  exact hne (Dart.ext _ _ (Prod.ext hfst hsnd))

/-- Reversing `R` conjugates `R.facePerm⁻¹` by `dartSymmPerm G`. -/
lemma RotationScheme.facePerm_rev {G : SimpleGraph V} (R : G.RotationScheme) :
    R.rev.facePerm = (dartSymmPerm G).permCongr R.facePerm⁻¹ := by
  apply Equiv.ext; intro d
  rw [Equiv.permCongr_apply, dartSymmPerm_symm, dartSymmPerm_apply, dartSymmPerm_apply]
  have h1 : R.facePerm (R.rot⁻¹ d.symm).symm = d.symm := by
    rw [RotationScheme.facePerm_apply, Dart.symm_symm, Equiv.Perm.inv_def, R.rot.apply_symm_apply]
  have h2 : R.facePerm⁻¹ d.symm = (R.rot⁻¹ d.symm).symm :=
    (Equiv.Perm.inv_eq_iff_eq.mpr h1.symm)
  rw [RotationScheme.facePerm_apply, RotationScheme.rev_rot, h2, Dart.symm_symm]

lemma RotationScheme.hasFiniteFace_rev {G : SimpleGraph V} (R : G.RotationScheme) (d : G.Dart) :
    R.rev.HasFiniteFace d ↔ R.HasFiniteFace d.symm := by
  have hpow : ∀ n : ℕ, (R.rev.facePerm ^ n) d = ((R.facePerm⁻¹ ^ n) d.symm).symm := fun n ↦ by
    have hp : ((dartSymmPerm G).permCongr R.facePerm⁻¹) ^ n =
        (dartSymmPerm G).permCongr (R.facePerm⁻¹ ^ n) :=
      (map_pow (Equiv.permCongrHom (dartSymmPerm G)) R.facePerm⁻¹ n).symm
    rw [R.facePerm_rev, hp]
    rfl
  constructor
  · rintro ⟨n, hn, hfix⟩
    refine ⟨n, hn, ?_⟩
    rw [hpow] at hfix
    have h1 := congrArg Dart.symm hfix
    simp only [Dart.symm_symm] at h1
    have h2 := congrArg (R.facePerm ^ n) h1
    rw [inv_pow, ← Equiv.Perm.mul_apply, mul_inv_cancel] at h2
    exact h2.symm
  · rintro ⟨n, hn, hfix⟩
    refine ⟨n, hn, ?_⟩
    rw [hpow]
    have h1 : (R.facePerm⁻¹ ^ n) d.symm = d.symm := by
      apply (R.facePerm ^ n).injective
      rw [inv_pow, ← Equiv.Perm.mul_apply, mul_inv_cancel, hfix]; rfl
    rw [h1, Dart.symm_symm]

/-- Facial closed walk starting at dart `d` in rotation scheme `R`. -/
noncomputable def RotationScheme.faceWalk {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) : List V :=
  (List.range (R.faceLen d)).map (fun k ↦ ((R.facePerm ^ k) d).fst)

@[simp] lemma RotationScheme.length_faceWalk {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) : (R.faceWalk d).length = R.faceLen d := by
  simp [RotationScheme.faceWalk]

lemma RotationScheme.getElem_faceWalk {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) {i : ℕ} (hi : i < (R.faceWalk d).length) :
    (R.faceWalk d)[i]'hi = ((R.facePerm ^ i) d).fst := by
  simp [RotationScheme.faceWalk]

lemma RotationScheme.faceWalk_ne_nil {G : SimpleGraph V} {R : G.RotationScheme} {d : G.Dart}
    (h : R.HasFiniteFace d) : R.faceWalk d ≠ [] :=
  List.ne_nil_of_length_pos (by rw [R.length_faceWalk]; exact R.faceLen_pos h)

lemma RotationScheme.head_faceWalk {G : SimpleGraph V} {R : G.RotationScheme} {d : G.Dart}
    (h : R.HasFiniteFace d) : (R.faceWalk d).head (R.faceWalk_ne_nil h) = d.fst := by
  rw [← List.getElem_zero (List.length_pos_iff_ne_nil.mpr (R.faceWalk_ne_nil h)),
    R.getElem_faceWalk]
  rfl

/-- Every finite facial walk is a closed sequential walk of `G`. -/
theorem RotationScheme.isClosedSeqWalk_faceWalk {G : SimpleGraph V} {R : G.RotationScheme}
    {d : G.Dart} (h : R.HasFiniteFace d) : G.IsClosedSeqWalk (R.faceWalk d) := by
  have hL := R.faceLen_pos h
  refine ⟨R.faceWalk_ne_nil h, ?_, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    rw [R.getElem_faceWalk, R.getElem_faceWalk]
    have hstep : ((R.facePerm ^ (i + 1)) d).fst = ((R.facePerm ^ i) d).snd := by
      rw [pow_succ', Equiv.Perm.mul_apply]; exact R.fst_facePerm _
    rw [hstep]
    exact Or.inr ((R.facePerm ^ i) d).adj
  · rw [R.head_faceWalk h, List.getLast_eq_getElem, R.getElem_faceWalk]
    have hlast : ((R.facePerm ^ ((R.faceWalk d).length - 1)) d).snd = d.fst := by
      have h1 : (R.faceWalk d).length - 1 + 1 = R.faceLen d := by
        rw [R.length_faceWalk]; omega
      have hstep : ((R.facePerm ^ R.faceLen d) d).fst =
          ((R.facePerm ^ ((R.faceWalk d).length - 1)) d).snd := by
        rw [← h1, pow_succ', Equiv.Perm.mul_apply]; exact R.fst_facePerm _
      rw [← hstep, R.pow_faceLen_facePerm h]
    rw [← hlast]
    exact Or.inr ((R.facePerm ^ ((R.faceWalk d).length - 1)) d).adj.symm

/-- Advancing `d` by `R.facePerm` rotates its facial walk by one step. -/
lemma RotationScheme.faceWalk_facePerm {G : SimpleGraph V} {R : G.RotationScheme} {d : G.Dart}
    (h : R.HasFiniteFace d) : R.faceWalk (R.facePerm d) = rotateSeqWalk (R.faceWalk d) := by
  have hlen : R.faceLen (R.facePerm d) = R.faceLen d := R.faceLen_facePerm d
  have hpos : 0 < R.faceLen d := R.faceLen_pos h
  apply List.ext_getElem
  · simp only [length_rotateSeqWalk, RotationScheme.length_faceWalk, hlen]
  · intro i hi1 hi2
    rw [R.getElem_faceWalk]
    have hlen_w : (R.faceWalk d).length = R.faceLen d := R.length_faceWalk d
    have hne : R.faceWalk d ≠ [] := R.faceWalk_ne_nil h
    have hrot : rotateSeqWalk (R.faceWalk d) = (R.faceWalk d).tail ++ [d.fst] := by
      conv_lhs => rw [← List.cons_head_tail hne, R.head_faceWalk h]
      rfl
    have hiL : i < R.faceLen d := by
      rw [R.length_faceWalk, hlen] at hi1; exact hi1
    simp only [hrot]
    by_cases hlt : i < R.faceLen d - 1
    · rw [List.getElem_append_left (by simp [hlen_w]; omega), List.getElem_tail,
        R.getElem_faceWalk]
      congr 1
    · have hi_eq : i = R.faceLen d - 1 := by omega
      rw [List.getElem_append_right (by simp [hlen_w]; omega)]
      have hidx : i - (R.faceWalk d).tail.length = 0 := by simp [hlen_w]; omega
      simp only [hidx, List.getElem_cons_zero]
      have hsum : i + 1 = R.faceLen d := by omega
      have : (R.facePerm ^ i) (R.facePerm d) = (R.facePerm ^ R.faceLen d) d := by
        rw [← hsum, pow_succ]; rfl
      rw [this, R.pow_faceLen_facePerm h]

/-- Pushing `faceWalk` forward along a graph isomorphism maps vertices by `e`. -/
lemma Iso.faceWalk_mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : G.RotationScheme) (d : G.Dart) :
    (e.mapRotationScheme R).faceWalk (e.dartEquiv d) = (R.faceWalk d).map e := by
  have hpow : ∀ k : ℕ, ((e.mapRotationScheme R).facePerm ^ k) (e.dartEquiv d) =
      e.dartEquiv ((R.facePerm ^ k) d) := fun k ↦ by
    have hp : (e.dartEquiv.permCongr R.facePerm) ^ k = e.dartEquiv.permCongr (R.facePerm ^ k) :=
      (map_pow (Equiv.permCongrHom e.dartEquiv) R.facePerm k).symm
    rw [e.facePerm_mapRotationScheme, hp]
    simp [Equiv.permCongr_apply]
  have hfin : (e.mapRotationScheme R).HasFiniteFace (e.dartEquiv d) ↔ R.HasFiniteFace d := by
    constructor
    · rintro ⟨n, hn, hfix⟩; rw [hpow] at hfix; exact ⟨n, hn, e.dartEquiv.injective hfix⟩
    · rintro ⟨n, hn, hfix⟩; exact ⟨n, hn, by rw [hpow, hfix]⟩
  have hlen : (e.mapRotationScheme R).faceLen (e.dartEquiv d) = R.faceLen d := by
    classical
    unfold RotationScheme.faceLen
    by_cases h : R.HasFiniteFace d
    · have h' := hfin.mpr h
      simp only [h, h', ↓reduceDIte]
      refine le_antisymm (Nat.find_min' h' ⟨(Nat.find_spec h).1, ?_⟩)
        (Nat.find_min' h ⟨(Nat.find_spec h').1, ?_⟩)
      · rw [hpow, (Nat.find_spec h).2]
      · exact e.dartEquiv.injective (by rw [← hpow]; exact (Nat.find_spec h').2)
    · have h' : ¬ (e.mapRotationScheme R).HasFiniteFace (e.dartEquiv d) := mt hfin.mp h
      simp [h, h']
  unfold RotationScheme.faceWalk
  rw [hlen, List.map_map]
  refine List.map_congr_left fun k _ ↦ ?_
  simp [hpow]

/-- The set of all finite facial walks of a rotation scheme `R`. -/
def RotationScheme.finiteFaceWalks {G : SimpleGraph V} (R : G.RotationScheme) : Set (List V) :=
  {L | ∃ d : G.Dart, R.HasFiniteFace d ∧ L = R.faceWalk d}

end FacialWalks

/-! ### 2. Facial Cycle-Space Generation in Finite Planar Maps -/

section FacialGeneration

variable {V : Type*}

/-- Number of cyclic steps `(u, v)` along a list `L` whose undirected pair `s(u, v)` equals `e`. -/
def countEdgeSteps [DecidableEq V] (e : Sym2 V) (L : List V) : ℕ :=
  ((L.zip (rotateSeqWalk L)).filter (fun p ↦ decide (s(p.1, p.2) = e))).length

lemma zip_rotateSeqWalk_cons (v : V) (rest : List V) :
    (v :: rest).zip (rotateSeqWalk (v :: rest)) =
      match rest with
      | [] => [(v, v)]
      | u :: ts => (v, u) :: (u :: ts).zip (ts ++ [v]) := by
  cases rest <;> rfl

lemma zip_rotateSeqWalk_rotate (L : List V) :
    (rotateSeqWalk L).zip (rotateSeqWalk (rotateSeqWalk L)) =
      rotateSeqWalk (L.zip (rotateSeqWalk L)) := by
  rcases L with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rfl
  · rfl
  · simp only [rotateSeqWalk_cons, List.cons_append]
    change ((b :: rest) ++ [a]).zip ((rest ++ [a]) ++ [b]) =
      ((b :: rest).zip (rest ++ [a])) ++ [(a, b)]
    rw [List.zip_append (by simp)]
    rfl

lemma countEdgeSteps_rotate [DecidableEq V] (e : Sym2 V) (L : List V) :
    countEdgeSteps e (rotateSeqWalk L) = countEdgeSteps e L := by
  unfold countEdgeSteps
  rw [zip_rotateSeqWalk_rotate]
  cases h : L.zip (rotateSeqWalk L) with
  | nil => rfl
  | cons p ps =>
    simp only [rotateSeqWalk_cons, List.filter_append, List.length_append, List.filter_cons]
    split_ifs <;> simp

lemma countEdgeSteps_rotate_iterate [DecidableEq V] (e : Sym2 V) (k : ℕ) (L : List V) :
    countEdgeSteps e ((rotateSeqWalk^[k]) L) = countEdgeSteps e L := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', countEdgeSteps_rotate, ih]

lemma isClosedSeqWalk_deleteEdges_of_countEdgeSteps_zero [DecidableEq V] {G : SimpleGraph V}
    {e : Sym2 V} {L : List V} (hcl : G.IsClosedSeqWalk L) (h0 : countEdgeSteps e L = 0) :
    (G.deleteEdges {e}).IsClosedSeqWalk L := by
  have hmem : ∀ p ∈ L.zip (rotateSeqWalk L), s(p.1, p.2) ≠ e := by
    intro p hp heq
    have hfilt : p ∈ (L.zip (rotateSeqWalk L)).filter (fun q ↦ decide (s(q.1, q.2) = e)) :=
      List.mem_filter.mpr ⟨hp, by simp [heq]⟩
    have hpos : 0 < countEdgeSteps e L := List.length_pos_of_mem hfilt
    omega
  obtain ⟨hL, hc, hcl'⟩ := hcl
  refine ⟨hL, ?_, ?_⟩
  · rw [List.isChain_iff_getElem] at hc ⊢
    intro i hi
    rcases hc i hi with heq | hadj
    · exact Or.inl heq
    · refine Or.inr (deleteEdges_adj.mpr ⟨hadj, hmem (L[i], L[i + 1]) ?_⟩)
      have hi1 : i < (L.zip (rotateSeqWalk L)).length := by simp; omega
      have hget : (L.zip (rotateSeqWalk L))[i]'hi1 = (L[i], L[i + 1]) := by
        rw [List.getElem_zip]
        congr 1
        rcases L with _ | ⟨a, rest⟩
        · simp at hi
        · simp only [rotateSeqWalk_cons]
          rw [List.getElem_append_left (by simp at hi; omega)]
          rfl
      rw [← hget]
      exact List.getElem_mem hi1
  · rcases hcl' with heq | hadj
    · exact Or.inl heq
    · refine Or.inr (deleteEdges_adj.mpr ⟨hadj, ?_⟩)
      have hlast_ne : s(L.getLast hL, L.head hL) ≠ e := by
        refine hmem (L.getLast hL, L.head hL) ?_
        have hidx : L.length - 1 < (L.zip (rotateSeqWalk L)).length := by
          have hpos := List.length_pos_iff_ne_nil.mpr hL
          simp only [List.length_zip, length_rotateSeqWalk, min_self]
          omega
        have hget : (L.zip (rotateSeqWalk L))[L.length - 1]'hidx = (L.getLast hL, L.head hL) := by
          rw [List.getElem_zip]
          refine Prod.ext (List.getLast_eq_getElem hL).symm ?_
          rcases L with _ | ⟨a, rest⟩
          · exact (hL rfl).elim
          · simp only [rotateSeqWalk_cons, List.length_cons, Nat.add_sub_cancel, List.head_cons]
            rw [List.getElem_append_right le_rfl]
            simp
        rw [← hget]
        exact List.getElem_mem hidx
      rwa [Sym2.eq_swap]

lemma exists_rotate_step_of_countEdgeSteps_pos [DecidableEq V] {e : Sym2 V} (hnd : ¬ e.IsDiag)
    {L : List V} (hpos : 0 < countEdgeSteps e L) :
    ∃ (k : ℕ) (a b : V) (rest : List V),
      (rotateSeqWalk^[k]) L = a :: b :: rest ∧ s(a, b) = e := by
  have hne_filt : ((L.zip (rotateSeqWalk L)).filter (fun p ↦ decide (s(p.1, p.2) = e))) ≠ [] :=
    List.ne_nil_of_length_pos hpos
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne_filt
  obtain ⟨hp_zip, hp_e⟩ := List.mem_filter.mp hp
  have hp_eq : s(p.1, p.2) = e := of_decide_eq_true hp_e
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hp_zip
  have hiL : i < L.length := by
    simp only [List.length_zip, length_rotateSeqWalk, min_self] at hi; exact hi
  have hrot_eq : (rotateSeqWalk^[i]) L = L.drop i ++ L.take i := by
    have h1 := rotateSeqWalk_iterate_append (L.take i) (L.drop i)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left (Nat.le_of_lt hiL)] at h1
    exact h1
  have hlen2 : 2 ≤ L.length := by
    rcases L with _ | ⟨x, _ | ⟨y, ts⟩⟩
    · simp at hiL
    · simp only [List.length_singleton] at hiL
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [rotateSeqWalk_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
        List.getElem_cons_zero] at hget
      rw [← hget] at hp_eq
      exact (hnd (hp_eq ▸ Sym2.mk_isDiag_iff.mpr rfl)).elim
    · simp
  have hlen_rot : 2 ≤ ((rotateSeqWalk^[i]) L).length := by simpa using hlen2
  rcases hR : (rotateSeqWalk^[i]) L with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [hR] at hlen_rot
  · simp [hR] at hlen_rot
  · refine ⟨i, a, b, rest, hR, ?_⟩
    have hdrop_eq : L.drop i ++ L.take i = a :: b :: rest := hrot_eq.symm.trans hR
    have hget_pair : (L[i]'hiL, (rotateSeqWalk L)[i]'(by simpa using hiL)) = p := by
      simpa [List.getElem_zip] using hget
    have ha : a = L[i]'hiL := by
      have h0 : (L.drop i ++ L.take i)[0]'(by simp; omega) = a := by simp [hdrop_eq]
      rw [← h0, List.getElem_append_left (by simp; omega)]
      simp
    have hb : b = (rotateSeqWalk L)[i]'(by simpa using hiL) := by
      have h1 : (L.drop i ++ L.take i)[1]'(by simp; omega) = b := by simp [hdrop_eq]
      rw [← h1]
      rcases L with _ | ⟨x, ts⟩
      · simp at hiL
      · by_cases hilt : i + 1 < (x :: ts).length
        · have hlt_drop : 1 < ((x :: ts).drop i).length := by
            simp only [List.length_drop, List.length_cons] at hilt ⊢; omega
          rw [List.getElem_append_left hlt_drop, List.getElem_drop]
          simp only [rotateSeqWalk_cons, List.getElem_append_left (by simp at hilt; omega)]
          rfl
        · have hi_last : i = ts.length := by simp at hiL hilt; omega
          subst hi_last
          have hle1 : ((x :: ts).drop ts.length).length ≤ 1 := by simp
          rw [List.getElem_append_right hle1]
          simp only [List.length_drop, List.length_cons, Nat.add_sub_cancel_left, Nat.sub_self,
            List.getElem_take, List.getElem_cons_zero]
          have hrot : (rotateSeqWalk (x :: ts))[ts.length]'(by simp) = x := by
            simp only [rotateSeqWalk_cons]
            rw [List.getElem_append_right le_rfl]
            simp
          exact hrot.symm
    rw [ha, hb]
    have hp1 : p.1 = L[i]'hiL := congrArg Prod.fst hget_pair.symm
    have hp2 : p.2 = (rotateSeqWalk L)[i]'(by simpa using hiL) := congrArg Prod.snd hget_pair.symm
    rw [← hp1, ← hp2]
    exact hp_eq

lemma countEdgeSteps_replace_step [DecidableEq V] {e : Sym2 V} {a b : V}
    {P rest : List V} (hse : s(a, b) = e)
    (hP : ∀ p ∈ (a :: P).zip (P ++ [b]), s(p.1, p.2) ≠ e) :
    countEdgeSteps e ((a :: P ++ [b]) ++ rest) + 1 = countEdgeSteps e (a :: b :: rest) := by
  unfold countEdgeSteps
  have hzip_rhs : (a :: b :: rest).zip (rotateSeqWalk (a :: b :: rest)) =
      (a, b) :: (b :: rest).zip (rest ++ [a]) := rfl
  have hzip_lhs : ((a :: P ++ [b]) ++ rest).zip (rotateSeqWalk ((a :: P ++ [b]) ++ rest)) =
      ((a :: P).zip (P ++ [b])) ++ (b :: rest).zip (rest ++ [a]) := by
    have h1 : (a :: P ++ [b]) ++ rest = (a :: P) ++ (b :: rest) := by simp [List.append_assoc]
    have h2 : rotateSeqWalk ((a :: P ++ [b]) ++ rest) = (P ++ [b]) ++ (rest ++ [a]) := by
      simp [List.append_assoc]
    rw [h2, h1, List.zip_append (by simp)]
  rw [hzip_lhs, hzip_rhs, List.filter_append, List.length_append, List.filter_cons]
  have hfilt0 : ((a :: P).zip (P ++ [b])).filter (fun p ↦ decide (s(p.1, p.2) = e)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp [hP p hp]
  rw [hfilt0, List.length_nil, zero_add]
  simp [hse]

/-- If every edge of `G` is a bridge (a forest), singletons generate all closed walks of `G`. -/
theorem generatesClosedWalks_singletons_of_all_bridges {G : SimpleGraph V}
    (hbr : ∀ d : G.Dart, ¬ (G.deleteEdges {d.edge}).Reachable d.fst d.snd) :
    G.GeneratesClosedWalks {L | ∃ v : V, L = [v]} G.closedSeqWalks := by
  refine generatesClosedWalks_of_simpleCycles
    (fun v ↦ .base ⟨v, rfl⟩ (isClosedSeqWalk_singleton G v)) fun L hcl hnd hlen ↦ ?_
  exfalso
  obtain ⟨hL, hc, hcl'⟩ := hcl
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have h01_ne : L[0]'(by omega) ≠ L[1]'(by omega) := fun h ↦ by
    have : (⟨0, by omega⟩ : Fin L.length) = ⟨1, by omega⟩ := hinj h
    simp at this
  have h01_step : G.WalkStep (L[0]'(by omega)) (L[1]'(by omega)) :=
    (List.isChain_iff_getElem.mp hc) 0 (by omega)
  have h01_adj : G.Adj (L[0]'(by omega)) (L[1]'(by omega)) :=
    h01_step.resolve_left h01_ne
  let d₀ : G.Dart := ⟨(L[0]'(by omega), L[1]'(by omega)), h01_adj⟩
  have hreach : ∀ (k : ℕ) (_ : 1 ≤ k) (hkL : k < L.length),
      (G.deleteEdges {d₀.edge}).Reachable (L[1]'(by omega)) (L[k]'hkL) := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ m ih =>
      intro hk1 hkL
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk1) with rfl | hm1
      · exact Reachable.rfl
      · have ih' := ih hm1 (by omega)
        have hstep := (List.isChain_iff_getElem.mp hc) m (by omega)
        have hne : L[m]'(by omega) ≠ L[m + 1]'(by omega) := fun h ↦ by
          have : (⟨m, by omega⟩ : Fin L.length) = ⟨m + 1, by omega⟩ := hinj h
          simp at this
        have hadj : G.Adj (L[m]'(by omega)) (L[m + 1]'(by omega)) := hstep.resolve_left hne
        have hedg : s(L[m]'(by omega), L[m + 1]'(by omega)) ≠ d₀.edge := by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · have : (⟨m, by omega⟩ : Fin L.length) = ⟨0, by omega⟩ := hinj h1
            simp at this; omega
          · have : (⟨m + 1, by omega⟩ : Fin L.length) = ⟨0, by omega⟩ := hinj h2
            simp at this
        exact ih'.trans (deleteEdges_adj.mpr ⟨hadj, hedg⟩).reachable
  have hlast_reach := hreach (L.length - 1) (by omega) (by omega)
  have hlast_eq : L.getLast hL = L[L.length - 1]'(by omega) := List.getLast_eq_getElem hL
  have hhead_eq : L.head hL = L[0]'(by omega) := (List.getElem_zero _).symm
  rw [hhead_eq, hlast_eq] at hcl'
  have hlast_ne : L[0]'(by omega) ≠ L[L.length - 1]'(by omega) := fun h ↦ by
    have : (⟨0, by omega⟩ : Fin L.length) = ⟨L.length - 1, by omega⟩ := hinj h
    simp at this; omega
  have hlast_adj : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) :=
    (hcl'.resolve_left hlast_ne).symm
  have hlast_edge : s(L[L.length - 1]'(by omega), L[0]'(by omega)) ≠ d₀.edge := by
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have : (⟨L.length - 1, by omega⟩ : Fin L.length) = ⟨0, by omega⟩ := hinj h1
      simp at this; omega
    · have : (⟨L.length - 1, by omega⟩ : Fin L.length) = ⟨1, by omega⟩ := hinj h1
      simp at this; omega
  exact hbr d₀ (hlast_reach.trans (deleteEdges_adj.mpr ⟨hlast_adj, hlast_edge⟩).reachable).symm

/-- Stepwise characterization of the face permutation of `R.deleteEdgeDart d₁`:
on darts with `y.edge ≠ d₁.edge`, `R'.facePerm` agrees with `R.facePerm` except that the
predecessors of `d₁` and `d₁.symm` jump to `R.rot d₁` and `R.rot d₁.symm`, respectively. -/
lemma deleteEdgeDart_facePerm_step {G : SimpleGraph V} (R : G.RotationScheme) (d₁ : G.Dart)
    (x : (G.deleteEdges {d₁.edge}).Dart) :
    let e := deleteEdgeDartEquiv G d₁.edge
    let y : G.Dart := (e x).1
    let y' : G.Dart := (e ((R.deleteEdgeDart d₁).facePerm x)).1
    (R.facePerm y = d₁ → y' = R.rot d₁) ∧
    (R.facePerm y = d₁.symm → y' = R.rot d₁.symm) ∧
    ((R.facePerm y).edge ≠ d₁.edge → y' = R.facePerm y) := by
  classical
  intro e y y'
  have hF := R.facePerm_deleteEdgeDart_eq d₁
  have hy_edge : y.edge ≠ d₁.edge := (e x).2
  let φ₂ : Equiv.Perm G.Dart :=
    Equiv.swap d₁.symm (R.rot d₁.symm) * (Equiv.swap d₁ (R.rot d₁) * R.facePerm)
  have hy'_eq : y' = φ₂ y := by
    have h1 := congrArg (fun p : Equiv.Perm (G.deleteEdges {d₁.edge}).Dart ↦ p x) hF.2.2.2
    simpa [e, y, y', φ₂, Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply] using
      congrArg Subtype.val (congrArg e h1)
  have hr1_ne_d2 : R.rot d₁ ≠ d₁.symm := fun h ↦
    d₁.fst_ne_snd ((R.fst_rot d₁).symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h))
  have hr1_ne_r2 : R.rot d₁ ≠ R.rot d₁.symm := fun h ↦
    d₁.fst_ne_snd ((R.fst_rot d₁).symm.trans
      ((congrArg (fun z : G.Dart ↦ z.fst) h).trans (R.fst_rot d₁.symm)))
  rw [hy'_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · change Equiv.swap d₁.symm (R.rot d₁.symm) (Equiv.swap d₁ (R.rot d₁) (R.facePerm y)) = R.rot d₁
    rw [h, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hr1_ne_d2 hr1_ne_r2]
  · change Equiv.swap d₁.symm (R.rot d₁.symm)
      (Equiv.swap d₁ (R.rot d₁) (R.facePerm y)) = R.rot d₁.symm
    rw [h, Equiv.swap_apply_of_ne_of_ne d₁.symm_ne hr1_ne_d2.symm, Equiv.swap_apply_left]
  · have hne1 : R.facePerm y ≠ d₁ := fun heq ↦ h (heq ▸ rfl)
    have hne2 : R.facePerm y ≠ d₁.symm := fun heq ↦ h (heq ▸ d₁.edge_symm)
    have hne_r1 : R.facePerm y ≠ R.rot d₁ := fun heq ↦ hy_edge (by
      have hy2 : y = d₁.symm :=
        R.facePerm.injective (by simpa [RotationScheme.facePerm_apply] using heq)
      rw [hy2, Dart.edge_symm])
    have hne_r2 : R.facePerm y ≠ R.rot d₁.symm := fun heq ↦ hy_edge (by
      have hy1 : y = d₁ := R.facePerm.injective heq
      rw [hy1])
    change Equiv.swap d₁.symm (R.rot d₁.symm)
      (Equiv.swap d₁ (R.rot d₁) (R.facePerm y)) = R.facePerm y
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne_r1, Equiv.swap_apply_of_ne_of_ne hne2 hne_r2]

/-- When deleting a non-bridge edge `d₁.edge` from a finite planar map `(G, R)`, every facial walk
of `R.deleteEdgeDart d₁` is generated by the facial walks of `R` (together with singletons). -/
lemma faceWalk_deleteEdgeDart_closedWalkGenerated [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (d₁ : G.Dart)
    (hnotsc : ¬ R.facePerm.SameCycle d₁ d₁.symm)
    (hrot1 : R.rot d₁ ≠ d₁) (hrot2 : R.rot d₁.symm ≠ d₁.symm)
    (d' : (G.deleteEdges {d₁.edge}).Dart) :
    G.ClosedWalkGenerated (R.finiteFaceWalks ∪ {L | ∃ v, L = [v]})
      ((R.deleteEdgeDart d₁).faceWalk d') := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let G' := G.deleteEdges {d₁.edge}
  have _ : Finite G'.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let R' := R.deleteEdgeDart d₁
  let e := deleteEdgeDartEquiv G d₁.edge
  let 𝒲 : Set (List V) := R.finiteFaceWalks ∪ {L | ∃ v, L = [v]}
  have hfin1 : R.HasFiniteFace d₁ := R.hasFiniteFace_of_finite d₁
  have hfin2 : R.HasFiniteFace d₁.symm := R.hasFiniteFace_of_finite d₁.symm
  have hL1_ge3 : 3 ≤ R.faceLen d₁ := R.three_le_faceLen_of_rot_ne hfin1 hrot2
  have hL2_ge3 : 3 ≤ R.faceLen d₁.symm := R.three_le_faceLen_of_rot_ne hfin2 (by simpa using hrot1)
  have hne_edge_r1 : (R.rot d₁).edge ≠ d₁.edge := fun h ↦ by
    rcases (dart_edge_eq_iff (R.rot d₁) d₁).mp h with h1 | h2
    · exact hrot1 h1
    · exact d₁.fst_ne_snd ((R.fst_rot d₁).symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h2))
  let d₀' : G'.Dart := e.symm ⟨R.rot d₁, hne_edge_r1⟩
  have hd₀'_val : (e d₀').1 = R.rot d₁ := by simp [d₀']
  -- Trace powers of `R'.facePerm` starting from `d₀'`
  have hpow_seg1 : ∀ k : ℕ, k < R.faceLen d₁.symm - 1 →
      (e ((R'.facePerm ^ k) d₀')).1 = (R.facePerm ^ (k + 1)) d₁.symm := by
    intro k; induction k with
    | zero => intro _; rw [pow_zero, pow_one]; exact hd₀'_val
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hst := deleteEdgeDart_facePerm_step R d₁ ((R'.facePerm ^ k) d₀')
      have hnext_eq : R.facePerm ((e ((R'.facePerm ^ k) d₀')).1) =
          (R.facePerm ^ (k + 2)) d₁.symm := by
        rw [ih', ← Equiv.Perm.mul_apply, ← pow_succ']
      have hnext_ne : ((R.facePerm ^ (k + 2)) d₁.symm).edge ≠ d₁.edge := by
        intro hEq
        rcases (dart_edge_eq_iff _ d₁).mp hEq with h1 | h2
        · exact hnotsc
            (Equiv.Perm.SameCycle.symm ⟨((k + 2 : ℕ) : ℤ), by rw [zpow_natCast]; exact h1⟩)
        · exact R.pow_ne_self_of_lt_faceLen hfin2 (by omega) (by omega) h2
      rw [hst.2.2 (hnext_eq.symm ▸ hnext_ne), hnext_eq]
  have hstep_mid : (e ((R'.facePerm ^ (R.faceLen d₁.symm - 1)) d₀')).1 = R.rot d₁.symm := by
    have hidx : R.faceLen d₁.symm - 1 = (R.faceLen d₁.symm - 2) + 1 := by omega
    rw [hidx, pow_succ', Equiv.Perm.mul_apply]
    have hprev := hpow_seg1 (R.faceLen d₁.symm - 2) (by omega)
    have hst := deleteEdgeDart_facePerm_step R d₁ ((R'.facePerm ^ (R.faceLen d₁.symm - 2)) d₀')
    apply hst.2.1
    rw [hprev]
    have hsum : (R.faceLen d₁.symm - 2 + 1) + 1 = R.faceLen d₁.symm := by omega
    rw [← Equiv.Perm.mul_apply, ← pow_succ', hsum, R.pow_faceLen_facePerm hfin2]
  have hpow_seg2 : ∀ j : ℕ, j < R.faceLen d₁ - 1 →
      (e ((R'.facePerm ^ (R.faceLen d₁.symm - 1 + j)) d₀')).1 = (R.facePerm ^ (j + 1)) d₁ := by
    intro j; induction j with
    | zero => intro _; rw [add_zero, pow_one]; exact hstep_mid
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      rw [← add_assoc, pow_succ', Equiv.Perm.mul_apply]
      have hst := deleteEdgeDart_facePerm_step R d₁
        ((R'.facePerm ^ (R.faceLen d₁.symm - 1 + j)) d₀')
      have hnext_eq : R.facePerm ((e ((R'.facePerm ^ (R.faceLen d₁.symm - 1 + j)) d₀')).1) =
          (R.facePerm ^ (j + 2)) d₁ := by
        rw [ih', ← Equiv.Perm.mul_apply, ← pow_succ']
      have hnext_ne : ((R.facePerm ^ (j + 2)) d₁).edge ≠ d₁.edge := by
        intro hEq
        rcases (dart_edge_eq_iff _ d₁).mp hEq with h1 | h2
        · exact R.pow_ne_self_of_lt_faceLen hfin1 (by omega) (by omega) h1
        · exact hnotsc ⟨((j + 2 : ℕ) : ℤ), by rw [zpow_natCast]; exact h2⟩
      rw [hst.2.2 (hnext_eq.symm ▸ hnext_ne), hnext_eq]
  have hret : (R'.facePerm ^ ((R.faceLen d₁.symm - 1) + (R.faceLen d₁ - 1))) d₀' = d₀' := by
    apply e.injective; apply Subtype.ext
    have hidx : (R.faceLen d₁.symm - 1) + (R.faceLen d₁ - 1) =
        ((R.faceLen d₁.symm - 1) + (R.faceLen d₁ - 2)) + 1 := by omega
    rw [hidx, pow_succ', Equiv.Perm.mul_apply, hd₀'_val]
    have hprev := hpow_seg2 (R.faceLen d₁ - 2) (by omega)
    have hst := deleteEdgeDart_facePerm_step R d₁
      ((R'.facePerm ^ (R.faceLen d₁.symm - 1 + (R.faceLen d₁ - 2))) d₀')
    apply hst.1
    rw [hprev]
    have hsum : (R.faceLen d₁ - 2 + 1) + 1 = R.faceLen d₁ := by omega
    rw [← Equiv.Perm.mul_apply, ← pow_succ', hsum, R.pow_faceLen_facePerm hfin1]
  have hd₀'_len : R'.faceLen d₀' = (R.faceLen d₁.symm - 1) + (R.faceLen d₁ - 1) := by
    have hfin0 : R'.HasFiniteFace d₀' := R'.hasFiniteFace_of_finite d₀'
    have hle : R'.faceLen d₀' ≤ (R.faceLen d₁.symm - 1) + (R.faceLen d₁ - 1) := by
      conv_lhs => simp only [RotationScheme.faceLen, hfin0, ↓reduceDIte]
      exact Nat.find_min' hfin0 ⟨by omega, hret⟩
    by_contra hne
    have hlt : R'.faceLen d₀' < (R.faceLen d₁.symm - 1) + (R.faceLen d₁ - 1) := by omega
    have hpos := R'.faceLen_pos hfin0
    have hfix := congrArg (fun z : G'.Dart ↦ (e z).1) (R'.pow_faceLen_facePerm hfin0)
    rw [hd₀'_val] at hfix
    by_cases hk1 : R'.faceLen d₀' < R.faceLen d₁.symm - 1
    · rw [hpow_seg1 _ hk1] at hfix
      have h1 : (R.facePerm ^ (R'.faceLen d₀' + 1)) d₁.symm = (R.facePerm ^ 1) d₁.symm := hfix
      have := R.pow_facePerm_inj_of_lt_faceLen hfin2 (by omega) (by omega) h1
      omega
    · have hk2 : R'.faceLen d₀' - (R.faceLen d₁.symm - 1) < R.faceLen d₁ - 1 := by omega
      have hsum : (R.faceLen d₁.symm - 1) + (R'.faceLen d₀' - (R.faceLen d₁.symm - 1)) =
          R'.faceLen d₀' := by omega
      rw [← hsum, hpow_seg2 _ hk2] at hfix
      exact hnotsc (Equiv.Perm.SameCycle.symm
        (Equiv.Perm.SameCycle.trans ⟨1, rfl⟩
          (Equiv.Perm.SameCycle.symm ⟨(((R'.faceLen d₀' - (R.faceLen d₁.symm - 1)) + 1 : ℕ) : ℤ),
            by rw [zpow_natCast]; exact hfix⟩)))
  -- Case split on whether `d'` lies in `d₀'`'s face or an untouched face
  by_cases hsc_merge : R.facePerm.SameCycle (e d').1 d₁ ∨ R.facePerm.SameCycle (e d').1 d₁.symm
  · -- `d'` is in the merged face of `d₀'`
    have hsc0 : R'.facePerm.SameCycle d₀' d' := by
      rcases hsc_merge with h1 | h2
      · obtain ⟨m, hm⟩ := h1.symm.exists_nat_pow_eq
        let k := m % R.faceLen d₁
        have hk_lt : k < R.faceLen d₁ := Nat.mod_lt _ (R.faceLen_pos hfin1)
        have hkeq : (R.facePerm ^ k) d₁ = (e d').1 := by
          rw [R.pow_facePerm_mod_faceLen hfin1, hm]
        have hk_pos : 0 < k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, pow_zero] at hkeq
          exact (e d').2 (hkeq ▸ rfl)
        have hEq := hpow_seg2 (k - 1) (by omega)
        rw [Nat.sub_add_cancel hk_pos, hkeq] at hEq
        exact ⟨((R.faceLen d₁.symm - 1 + (k - 1) : ℕ) : ℤ),
          by rw [zpow_natCast]; exact e.injective (Subtype.ext hEq)⟩
      · obtain ⟨m, hm⟩ := h2.symm.exists_nat_pow_eq
        let k := m % R.faceLen d₁.symm
        have hk_lt : k < R.faceLen d₁.symm := Nat.mod_lt _ (R.faceLen_pos hfin2)
        have hkeq : (R.facePerm ^ k) d₁.symm = (e d').1 := by
          rw [R.pow_facePerm_mod_faceLen hfin2, hm]
        have hk_pos : 0 < k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, pow_zero] at hkeq
          exact (e d').2 (hkeq ▸ d₁.edge_symm)
        have hEq := hpow_seg1 (k - 1) (by omega)
        rw [Nat.sub_add_cancel hk_pos, hkeq] at hEq
        exact ⟨((k - 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact e.injective (Subtype.ext hEq)⟩
    -- Reduce `R'.faceWalk d'` to `R'.faceWalk d₀'` by rotation
    obtain ⟨m, hm⟩ := hsc0.exists_nat_pow_eq
    have hrot_eq : R'.faceWalk d' = (rotateSeqWalk^[m]) (R'.faceWalk d₀') := by
      rw [← hm]
      clear hm hsc0 hsc_merge d'
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, R'.faceWalk_facePerm (R'.hasFiniteFace_of_finite _),
          ih, Function.iterate_succ_apply']
    rw [hrot_eq]
    apply ClosedWalkGenerated.rotate_iterate
    -- Express `R'.faceWalk d₀'` via `sum_at_head` of `rotateSeqWalk (R.faceWalk d₁.symm)` and
    -- `R.faceWalk d₁`, followed by deleting the spur `[d₁.snd, d₁.fst, d₁.snd]`
    have hF1 : G.ClosedWalkGenerated 𝒲 (R.faceWalk d₁) :=
      .base (Or.inl ⟨d₁, hfin1, rfl⟩) (R.isClosedSeqWalk_faceWalk hfin1)
    have hF2 : G.ClosedWalkGenerated 𝒲 (rotateSeqWalk (R.faceWalk d₁.symm)) :=
      ClosedWalkGenerated.rotate
        (.base (Or.inl ⟨d₁.symm, hfin2, rfl⟩) (R.isClosedSeqWalk_faceWalk hfin2))
    let W2 := rotateSeqWalk (R.faceWalk d₁.symm)
    let W1 := R.faceWalk d₁
    have hW2_len : W2.length = R.faceLen d₁.symm := by simp [W2]
    have hW1_len : W1.length = R.faceLen d₁ := by simp [W1]
    have hW2_ne : W2 ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hW1_ne : W1 ≠ [] := R.faceWalk_ne_nil hfin1
    have hW2_last : W2 = W2.dropLast ++ [d₁.snd] := by
      have hlast : W2.getLast hW2_ne = d₁.snd := by
        have hcons : R.faceWalk d₁.symm = d₁.snd :: (R.faceWalk d₁.symm).tail := by
          conv_lhs => rw [← List.cons_head_tail (R.faceWalk_ne_nil hfin2), R.head_faceWalk hfin2]
          rfl
        have hW2_eq : W2 = (R.faceWalk d₁.symm).tail ++ [d₁.snd] := by
          dsimp only [W2]
          conv_lhs => rw [hcons]
          rw [rotateSeqWalk_cons]
        simp [hW2_eq]
      rw [← hlast]; exact (List.dropLast_append_getLast hW2_ne).symm
    have hW1_tail : W1.tail = d₁.snd :: W1.tail.tail := by
      have hne_t : W1.tail ≠ [] := List.ne_nil_of_length_pos (by simp [hW1_len]; omega)
      have hhd : W1.tail.head hne_t = d₁.snd := by
        rw [← List.getElem_zero (List.length_pos_iff_ne_nil.mpr hne_t), List.getElem_tail,
          R.getElem_faceWalk]
        simpa [pow_one] using R.fst_facePerm d₁
      rw [← hhd]; exact (List.cons_head_tail hne_t).symm
    have hW2_hd : W2.head hW2_ne = d₁.fst := by
      have hW2_eq : W2 = R.faceWalk (R.facePerm d₁.symm) := (R.faceWalk_facePerm hfin2).symm
      simp only [hW2_eq, R.head_faceWalk (R.hasFiniteFace_of_finite _), R.fst_facePerm]
      rfl
    have hW1_hd : W1.head hW1_ne = d₁.fst := R.head_faceWalk hfin1
    have hW2_cons : W2 = d₁.fst :: W2.tail := by
      conv_lhs => rw [← List.cons_head_tail hW2_ne, hW2_hd]
    have hW1_cons : W1 = d₁.fst :: d₁.snd :: W1.tail.tail := by
      conv_lhs => rw [← List.cons_head_tail hW1_ne, hW1_hd, hW1_tail]
    have hsum2 : G.ClosedWalkGenerated 𝒲 (W2 ++ W1) := by
      have h1 : G.ClosedWalkGenerated 𝒲 (d₁.fst :: W2.tail) := hW2_cons ▸ hF2
      have h2 : G.ClosedWalkGenerated 𝒲 (d₁.fst :: (d₁.snd :: W1.tail.tail)) := hW1_cons ▸ hF1
      have h3 := ClosedWalkGenerated.sum_at_head h1 h2
      rw [← List.cons_append, ← hW2_cons, ← hW1_cons] at h3
      exact h3
    have hdel : G.ClosedWalkGenerated 𝒲 (W2.dropLast ++ [d₁.snd] ++ W1.tail.tail) := by
      apply ClosedWalkGenerated.delWalkStepSpur W2.dropLast d₁.snd d₁.fst W1.tail.tail
      have hrew : W2.dropLast ++ [d₁.snd, d₁.fst, d₁.snd] ++ W1.tail.tail = W2 ++ W1 := by
        rw [hW2_last, hW1_cons]; simp [List.append_assoc]
      rw [hrew]; exact hsum2
    have hface_eq : R'.faceWalk d₀' = W2.dropLast ++ [d₁.snd] ++ W1.tail.tail := by
      apply List.ext_getElem
      · simp [hd₀'_len, hW2_len, hW1_len]; omega
      · intro i hi1 hi2
        rw [R'.getElem_faceWalk]
        have hiL : i < (R.faceLen d₁.symm - 1) + (R.faceLen d₁ - 1) := by
          simpa [hd₀'_len] using hi1
        by_cases h1 : i < R.faceLen d₁.symm - 1
        · have hfst : ((R'.facePerm ^ i) d₀').fst = ((e ((R'.facePerm ^ i) d₀')).1).fst := rfl
          rw [hfst, hpow_seg1 i h1]
          have hlt1 : i < (W2.dropLast ++ [d₁.snd]).length := by simp [hW2_len]; omega
          have hlt2 : i < W2.dropLast.length := by simp [hW2_len]; omega
          rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2, List.getElem_dropLast]
          have hW2_eq : W2 = R.faceWalk (R.facePerm d₁.symm) := (R.faceWalk_facePerm hfin2).symm
          have hgetW2 : W2[i]'(by omega) = ((R.facePerm ^ i) (R.facePerm d₁.symm)).fst := by
            simp only [hW2_eq, R.getElem_faceWalk]
          rw [hgetW2]
          congr 1
        · by_cases h2 : i = R.faceLen d₁.symm - 1
          · subst h2
            have hfst : ((R'.facePerm ^ (R.faceLen d₁.symm - 1)) d₀').fst =
                ((e ((R'.facePerm ^ (R.faceLen d₁.symm - 1)) d₀')).1).fst := rfl
            rw [hfst, hstep_mid, R.fst_rot d₁.symm]
            have hlt1 : R.faceLen d₁.symm - 1 < (W2.dropLast ++ [d₁.snd]).length := by
              simp [hW2_len]
            have hle1 : W2.dropLast.length ≤ R.faceLen d₁.symm - 1 := by simp [hW2_len]
            rw [List.getElem_append_left hlt1, List.getElem_append_right hle1]
            simp [hW2_len]
          · let j := i - (R.faceLen d₁.symm - 1)
            have hj_lt : j < R.faceLen d₁ - 1 := by omega
            have hsum_i : (R.faceLen d₁.symm - 1) + j = i := by omega
            have hfst : ((R'.facePerm ^ i) d₀').fst = ((e ((R'.facePerm ^ i) d₀')).1).fst := rfl
            have heq : (e ((R'.facePerm ^ i) d₀')).1 = (R.facePerm ^ (j + 1)) d₁ := by
              rw [← hsum_i]; exact hpow_seg2 j hj_lt
            have hle1 : (W2.dropLast ++ [d₁.snd]).length ≤ i := by simp [hW2_len]; omega
            rw [hfst, heq, List.getElem_append_right hle1]
            simp only [List.length_append, List.length_dropLast, List.length_singleton, hW2_len,
              List.getElem_tail]
            have hW1_get := R.getElem_faceWalk d₁ (i := j + 1) (by rw [R.length_faceWalk]; omega)
            have hidx_eq : i - (R.faceLen d₁.symm - 1 + 1) + 1 + 1 = j + 1 := by omega
            change ((R.facePerm ^ (j + 1)) d₁).fst =
              (R.faceWalk d₁)[i - (R.faceLen d₁.symm - 1 + 1) + 1 + 1]'(by
                rw [R.length_faceWalk]; omega)
            simp only [hidx_eq]; exact hW1_get.symm
    rw [hface_eq]; exact hdel
  · -- `d'` is in an untouched face of `R`: `R'.faceWalk d' = R.faceWalk (e d').1`
    push Not at hsc_merge
    have hpow_eq : ∀ k : ℕ, (e ((R'.facePerm ^ k) d')).1 = (R.facePerm ^ k) (e d').1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hst := deleteEdgeDart_facePerm_step R d₁ ((R'.facePerm ^ k) d')
        have hnext_eq : R.facePerm ((e ((R'.facePerm ^ k) d')).1) =
            (R.facePerm ^ (k + 1)) (e d').1 := by
          rw [ih, ← Equiv.Perm.mul_apply, ← pow_succ']
        have hne : ((R.facePerm ^ (k + 1)) (e d').1).edge ≠ d₁.edge := by
          intro hEq
          rcases (dart_edge_eq_iff _ d₁).mp hEq with h1 | h2
          · exact hsc_merge.1 ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h1⟩
          · exact hsc_merge.2 ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h2⟩
        rw [hst.2.2 (hnext_eq.symm ▸ hne), hnext_eq]
    have hfin' : R'.HasFiniteFace d' := R'.hasFiniteFace_of_finite d'
    have hfin : R.HasFiniteFace (e d').1 := R.hasFiniteFace_of_finite _
    have hlen_eq : R'.faceLen d' = R.faceLen (e d').1 := by
      simp only [RotationScheme.faceLen, hfin', hfin, ↓reduceDIte]
      refine le_antisymm (Nat.find_min' hfin' ⟨(Nat.find_spec hfin).1, ?_⟩)
        (Nat.find_min' hfin ⟨(Nat.find_spec hfin').1, ?_⟩)
      · apply e.injective; apply Subtype.ext
        rw [hpow_eq]; exact (Nat.find_spec hfin).2
      · rw [← hpow_eq, (Nat.find_spec hfin').2]
    have hwalk_eq : R'.faceWalk d' = R.faceWalk (e d').1 := by
      unfold RotationScheme.faceWalk
      rw [hlen_eq]
      refine List.map_congr_left fun k _ ↦ ?_
      change ((e ((R'.facePerm ^ k) d')).1).fst = ((R.facePerm ^ k) (e d').1).fst
      rw [hpow_eq]
    rw [hwalk_eq]
    exact .base (Or.inl ⟨(e d').1, hfin, rfl⟩) (R.isClosedSeqWalk_faceWalk hfin)

/-- **Facial Cycle-Space Generation for Finite Planar Maps**: in any finite genus-0 planar map
`(G, R)`, the facial walks together with singletons generate all closed sequential walks of `G`. -/
theorem RotationScheme.IsPlanarMap.generatesClosedWalks_faces [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) :
    G.GeneratesClosedWalks (R.finiteFaceWalks ∪ {L | ∃ v : V, L = [v]}) G.closedSeqWalks := by
  classical
  suffices ∀ (n : ℕ) (H : SimpleGraph V) (RH : H.RotationScheme),
      RH.IsPlanarMap → Nat.card H.edgeSet = n →
      H.GeneratesClosedWalks (RH.finiteFaceWalks ∪ {L | ∃ v : V, L = [v]}) H.closedSeqWalks by
    exact this (Nat.card G.edgeSet) G R hP rfl
  intro n
  induction n with
  | zero =>
    intro H RH _ hE
    have hbr : ∀ d : H.Dart, ¬ (H.deleteEdges {d.edge}).Reachable d.fst d.snd := fun d _ ↦ by
      have hpos : 0 < Nat.card H.edgeSet :=
        Nat.card_pos_iff.mpr ⟨⟨d.edge, d.edge_mem⟩, Set.toFinite _⟩
      omega
    exact fun L hL ↦
      (generatesClosedWalks_singletons_of_all_bridges hbr hL).mono Set.subset_union_right
  | succ n ih =>
    intro H RH hPH hE
    by_cases hall : ∀ d : H.Dart, ¬ (H.deleteEdges {d.edge}).Reachable d.fst d.snd
    · exact fun L hL ↦
        (generatesClosedWalks_singletons_of_all_bridges hall hL).mono Set.subset_union_right
    · push Not at hall
      obtain ⟨d₁, hreach⟩ := hall
      let H' := H.deleteEdges {d₁.edge}
      let RH' := RH.deleteEdgeDart d₁
      have hdel := hPH.deleteEdgeDart d₁
      have hPH' : RH'.IsPlanarMap := hdel.1
      have hnotsc : ¬ RH.facePerm.SameCycle d₁ d₁.symm := mt hdel.2.mp (not_not.mpr hreach)
      have hrot1 : RH.rot d₁ ≠ d₁ := fun h ↦ hnotsc (by
        have h1 : RH.facePerm d₁.symm = d₁ := h
        exact Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact h1⟩)
      have hrot2 : RH.rot d₁.symm ≠ d₁.symm := fun h ↦ hnotsc ⟨1, by rw [zpow_one]; exact h⟩
      have hE' : Nat.card H'.edgeSet = n := by
        have hc := card_edgeSet_deleteEdgeDart d₁
        dsimp only [H']; omega
      have hgenH' := ih H' RH' hPH' hE'
      let 𝒲 : Set (List V) := RH.finiteFaceWalks ∪ {L | ∃ v : V, L = [v]}
      have hsub_gen : ∀ L, H'.IsClosedSeqWalk L → H.ClosedWalkGenerated 𝒲 L := by
        intro L hL
        have h1 := (hgenH' hL).mono_graph (deleteEdges_le {d₁.edge})
        refine h1.trans fun M hM ↦ ?_
        rcases hM with ⟨d', _, rfl⟩ | ⟨v, rfl⟩
        · exact faceWalk_deleteEdgeDart_closedWalkGenerated d₁ hnotsc hrot1 hrot2 d'
        · exact .base (Or.inr ⟨v, rfl⟩) (isClosedSeqWalk_singleton H v)
      -- Use `F₁ = RH.faceWalk d₁` to eliminate steps across `d₁.edge` from any closed walk `L`
      have hfin1 : RH.HasFiniteFace d₁ := RH.hasFiniteFace_of_finite d₁
      have hL1_ge3 : 3 ≤ RH.faceLen d₁ := RH.three_le_faceLen_of_rot_ne hfin1 hrot2
      have hF1_gen : H.ClosedWalkGenerated 𝒲 (RH.faceWalk d₁) :=
        .base (Or.inl ⟨d₁, hfin1, rfl⟩) (RH.isClosedSeqWalk_faceWalk hfin1)
      have hF1_cons : ∃ P : List V, RH.faceWalk d₁ = d₁.fst :: d₁.snd :: P ∧
          (∀ p ∈ (d₁.snd :: P).zip (P ++ [d₁.fst]), s(p.1, p.2) ≠ d₁.edge) := by
        have hlenF : (RH.faceWalk d₁).length = RH.faceLen d₁ := RH.length_faceWalk d₁
        rcases hW : RH.faceWalk d₁ with _ | ⟨a, _ | ⟨b, P⟩⟩
        · simp [hW] at hlenF; omega
        · simp [hW] at hlenF; omega
        · have ha : a = d₁.fst := by
            have := RH.getElem_faceWalk d₁ (i := 0) (by omega)
            simpa [hW] using this
          have hb : b = d₁.snd := by
            have := RH.getElem_faceWalk d₁ (i := 1) (by omega)
            rw [pow_one, RH.fst_facePerm] at this
            simpa [hW] using this
          subst ha hb
          refine ⟨P, rfl, fun p hp ↦ ?_⟩
          obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hp
          have hjP : j < P.length + 1 := by simp at hj; omega
          have hP_len : P.length + 2 = RH.faceLen d₁ := by simpa [hW] using hlenF
          have hp_eq : p = (((RH.facePerm ^ (j + 1)) d₁).fst,
              ((RH.facePerm ^ (j + 1)) d₁).snd) := by
            rw [← hget, List.getElem_zip]
            refine Prod.ext ?_ ?_
            · have hg := RH.getElem_faceWalk d₁ (i := j + 1) (by rw [hlenF]; omega)
              simpa [hW] using hg
            · have hnext : ((RH.facePerm ^ (j + 1)) d₁).snd = ((RH.facePerm ^ (j + 2)) d₁).fst := by
                calc ((RH.facePerm ^ (j + 1)) d₁).snd
                    = (RH.facePerm ((RH.facePerm ^ (j + 1)) d₁)).fst := (RH.fst_facePerm _).symm
                  _ = ((RH.facePerm ^ (j + 2)) d₁).fst := by
                      conv_rhs => rw [show j + 2 = (j + 1) + 1 from rfl, pow_succ',
                        Equiv.Perm.mul_apply]
              rw [hnext]
              by_cases hjlt : j < P.length
              · rw [List.getElem_append_left hjlt]
                have hg := RH.getElem_faceWalk d₁ (i := j + 2) (by rw [hlenF]; omega)
                simpa [hW] using hg
              · have hj_eq : j = P.length := by omega
                rw [List.getElem_append_right (by omega)]
                have hidx : j - P.length = 0 := by omega
                simp only [hidx, List.getElem_cons_zero]
                have hsum : j + 2 = RH.faceLen d₁ := by omega
                rw [hsum, RH.pow_faceLen_facePerm hfin1]
          rw [hp_eq]
          intro hEq
          change ((RH.facePerm ^ (j + 1)) d₁).edge = d₁.edge at hEq
          rcases (dart_edge_eq_iff _ d₁).mp hEq with h1 | h2
          · exact RH.pow_ne_self_of_lt_faceLen hfin1 (by omega) (by omega) h1
          · exact hnotsc ⟨((j + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h2⟩
      obtain ⟨P, hF1_eq, hP_no⟩ := hF1_cons
      have hP_rev_no : ∀ p ∈ (d₁.fst :: P.reverse).zip (P.reverse ++ [d₁.snd]),
          s(p.1, p.2) ≠ d₁.edge := by
        intro p hp
        have hrev_zip : ((d₁.snd :: P).zip (P ++ [d₁.fst])).reverse =
            ((d₁.fst :: P.reverse).zip (P.reverse ++ [d₁.snd])).map Prod.swap := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_reverse, List.length_zip, List.length_cons,
              List.length_append, List.length_nil, zero_add, min_self, Nat.add_sub_cancel,
              List.getElem_zip, List.getElem_map, Prod.swap]
            have hi' : i < P.length + 1 := by simp at hi2; omega
            refine Prod.ext ?_ ?_ <;> dsimp only
            · by_cases hlast : i = P.length
              · subst hlast
                simp only [Nat.sub_self, List.getElem_cons_zero]
                have hle : P.reverse.length ≤ P.length := by simp
                rw [List.getElem_append_right hle]
                simp
              · have hlt : i < P.reverse.length := by simp; omega
                rw [List.getElem_append_left hlt, List.getElem_reverse]
                have hk : P.length - i = (P.length - 1 - i) + 1 := by omega
                simp only [hk, List.getElem_cons_succ]
            · by_cases h0 : i = 0
              · subst h0
                have hle : P.length ≤ P.length - 0 := by omega
                rw [List.getElem_append_right hle]
                simp
              · have hlt : P.length - i < P.length := by omega
                rw [List.getElem_append_left hlt]
                have hcons : (d₁.fst :: P.reverse)[i]'(by simp; omega) =
                    P.reverse[i - 1]'(by simp; omega) := by
                  cases i with
                  | zero => exact (h0 rfl).elim
                  | succ k => rfl
                rw [hcons, List.getElem_reverse]
                congr 1; omega
        have hp_swap : p.swap ∈ (d₁.snd :: P).zip (P ++ [d₁.fst]) := by
          rw [← List.mem_reverse, hrev_zip]
          exact List.mem_map_of_mem hp
        simpa [Sym2.eq_swap] using hP_no p.swap hp_swap
      have hC_ba : H.ClosedWalkGenerated 𝒲 (d₁.snd :: P ++ [d₁.fst]) := by
        simpa [hF1_eq, rotateSeqWalk_cons] using hF1_gen.rotate
      have hC_ab : H.ClosedWalkGenerated 𝒲 (d₁.fst :: P.reverse ++ [d₁.snd]) := by
        have h1 : H.ClosedWalkGenerated 𝒲 ((d₁.snd :: P ++ [d₁.fst]).reverse) := hC_ba.reflect
        simp only [List.reverse_cons, List.reverse_append,
          List.append_assoc, List.singleton_append] at h1
        exact h1
      intro L hL
      suffices ∀ (k : ℕ) (M : List V), H.IsClosedSeqWalk M → countEdgeSteps d₁.edge M = k →
          H.ClosedWalkGenerated 𝒲 M by
        exact this (countEdgeSteps d₁.edge L) L hL rfl
      intro k
      induction k with
      | zero =>
        intro M hM h0
        exact hsub_gen M (isClosedSeqWalk_deleteEdges_of_countEdgeSteps_zero hM h0)
      | succ k ihk =>
        intro M hM hcnt
        have hnd : ¬ d₁.edge.IsDiag := H.not_isDiag_of_mem_edgeSet d₁.edge_mem
        obtain ⟨r, a, b, rest, hrotM, hab⟩ :=
          exists_rotate_step_of_countEdgeSteps_pos hnd (by omega : 0 < countEdgeSteps d₁.edge M)
        have hrot_cl : H.IsClosedSeqWalk (a :: b :: rest) := by
          rw [← hrotM]
          have hiter : ∀ m : ℕ, H.IsClosedSeqWalk ((rotateSeqWalk^[m]) M) := fun m ↦ by
            induction m with
            | zero => exact hM
            | succ m ihm => rw [Function.iterate_succ_apply']; exact ihm.rotate
          exact hiter r
        have hrot_cnt : countEdgeSteps d₁.edge (a :: b :: rest) = k + 1 := by
          rw [← hrotM, countEdgeSteps_rotate_iterate, hcnt]
        suffices hgen_ab : H.ClosedWalkGenerated 𝒲 (a :: b :: rest) by
          have hr_mod : (rotateSeqWalk^[M.length - r % M.length])
              ((rotateSeqWalk^[r % M.length]) M) = M := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel
              (Nat.le_of_lt (Nat.mod_lt r (List.length_pos_iff_ne_nil.mpr hM.1)))]
            exact rotateSeqWalk_iterate_length M
          have hiter_mod : (rotateSeqWalk^[r]) M = (rotateSeqWalk^[r % M.length]) M := by
            have hmul : ∀ q : ℕ, (rotateSeqWalk^[q * M.length]) M = M := fun q ↦ by
              induction q with
              | zero => simp
              | succ q ihq =>
                rw [Nat.succ_mul, Function.iterate_add_apply, rotateSeqWalk_iterate_length, ihq]
            conv_lhs => rw [← Nat.div_add_mod r M.length, add_comm, Function.iterate_add_apply,
              mul_comm M.length, hmul]
          rw [← hr_mod, ← hiter_mod, hrotM]
          exact hgen_ab.rotate_iterate _
        rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · -- Replace `[d₁.fst, d₁.snd]` by `d₁.fst :: P.reverse ++ [d₁.snd]`
          have hnew_cnt :
              countEdgeSteps d₁.edge ((d₁.fst :: P.reverse ++ [d₁.snd]) ++ rest) = k := by
            have h1 := countEdgeSteps_replace_step (e := d₁.edge) (a := d₁.fst) (b := d₁.snd)
              (P := P.reverse) (rest := rest) rfl hP_rev_no
            omega
          have hnew_cl : H.IsClosedSeqWalk ((d₁.fst :: P.reverse ++ [d₁.snd]) ++ rest) := by
            have hW_self : H.ClosedWalkGenerated (H.closedSeqWalks)
                ([] ++ [d₁.fst, d₁.snd] ++ rest) := .base hrot_cl hrot_cl
            have hC_self : H.ClosedWalkGenerated (H.closedSeqWalks)
                (d₁.fst :: P.reverse ++ [d₁.snd]) :=
              .base hC_ab.isClosedSeqWalk hC_ab.isClosedSeqWalk
            simpa using (ClosedWalkGenerated.replace_step_by_path hW_self hC_self).isClosedSeqWalk
          have hgen_new : H.ClosedWalkGenerated 𝒲 ((d₁.fst :: P.reverse ++ [d₁.snd]) ++ rest) :=
            ihk _ hnew_cl hnew_cnt
          have hsum_rev := ClosedWalkGenerated.sum_at_head
            (hF1_eq ▸ hF1_gen : H.ClosedWalkGenerated 𝒲 (d₁.fst :: d₁.snd :: P))
            (by simpa [List.append_assoc] using hgen_new :
              H.ClosedWalkGenerated 𝒲 (d₁.fst :: (P.reverse ++ [d₁.snd] ++ rest)))
          have hsp : H.ClosedWalkGenerated 𝒲
              ([d₁.fst] ++ (d₁.snd :: P) ++ [d₁.fst] ++ P.reverse ++ [d₁.snd] ++ rest) := by
            simpa [List.append_assoc] using hsum_rev
          have hdel := hsp.delPathSpur [d₁.fst] rest P
          simpa [List.append_assoc] using hdel
        · have hnew_cnt : countEdgeSteps d₁.edge ((d₁.snd :: P ++ [d₁.fst]) ++ rest) = k := by
            have h1 := countEdgeSteps_replace_step (e := d₁.edge) (a := d₁.snd) (b := d₁.fst)
              (P := P) (rest := rest) Sym2.eq_swap hP_no
            omega
          have hnew_cl : H.IsClosedSeqWalk ((d₁.snd :: P ++ [d₁.fst]) ++ rest) := by
            have hW_self : H.ClosedWalkGenerated (H.closedSeqWalks)
                ([] ++ [d₁.snd, d₁.fst] ++ rest) := .base hrot_cl hrot_cl
            have hC_self : H.ClosedWalkGenerated (H.closedSeqWalks)
                (d₁.snd :: P ++ [d₁.fst]) :=
              .base hC_ba.isClosedSeqWalk hC_ba.isClosedSeqWalk
            simpa using (ClosedWalkGenerated.replace_step_by_path hW_self hC_self).isClosedSeqWalk
          have hgen_new : H.ClosedWalkGenerated 𝒲 ((d₁.snd :: P ++ [d₁.fst]) ++ rest) :=
            ihk _ hnew_cl hnew_cnt
          have hF1_rev : H.ClosedWalkGenerated 𝒲 (d₁.snd :: d₁.fst :: P.reverse) := by
            have h2 := hC_ab.append_comm (L₁ := d₁.fst :: P.reverse) (L₂ := [d₁.snd])
            simpa [List.append_assoc] using h2
          have hsum_fwd := ClosedWalkGenerated.sum_at_head
            hF1_rev
            (by simpa [List.append_assoc] using hgen_new :
              H.ClosedWalkGenerated 𝒲 (d₁.snd :: (P ++ [d₁.fst] ++ rest)))
          have hsp : H.ClosedWalkGenerated 𝒲
              ([d₁.snd] ++ (d₁.fst :: P.reverse) ++ [d₁.snd] ++ P.reverse.reverse ++
                [d₁.fst] ++ rest) := by
            simpa [List.append_assoc] using hsum_fwd
          have hdel := hsp.delPathSpur [d₁.snd] rest P.reverse
          simpa [List.append_assoc] using hdel

end FacialGeneration

end SimpleGraph
