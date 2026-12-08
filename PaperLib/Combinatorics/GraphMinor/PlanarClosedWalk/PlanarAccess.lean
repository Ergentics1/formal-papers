module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.FaceCut

/-!
# Planar Accessibility for 3-Connected All-Finite-Face Maps

This module proves that every 3-connected, locally finite, quasi-transitive, Wagner-planar graph
`G` admitting a locally planar rotation scheme `R` with all faces finite (`∀ d, R.HasFiniteFace d`)
has uniformly bounded `Aut(G)`-orbits for every nested tight-cut system `G.IsCutSystem ℰ`, and
therefore admits a bounded-length closed-walk generator
(`hasBoundedClosedWalkGenerator_of_allFiniteFaces`).

1. **Mod-2 walk parity & single dual cycle** (`closedParity_eq_false_of_closedWalkGenerated`,
   `dualStep_single_cycle`): the dual exit relation on `crossDarts G A` forms a single cycle,
   proved via mod-2 edge parity applied to `RotationScheme.IsPlanarMap.generatesClosedWalks_faces`.
2. **Minimal-cut orbit bound** (`cutOrbits_ncard_le_of_allFiniteFaces`): every cut `A ∈ ℰ` is
   the unique inclusion-minimal cut in `ℰ` for some face-crossing pair `(d, k)`, yielding
   `(cutOrbits G ℰ).ncard ≤ F.card * M` and concluding via
   `hasBoundedClosedWalkGenerator_of_nestedCut_orbit_bound`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 2. Mod-2 Walk Parity and Single Dual Cycle -/

section DualCycle

variable {V : Type*}

/-- Mod-2 parity of edges from `E` traversed along consecutive pairs of a vertex list. -/
def chainParity {W : Type*} (E : Set (Sym2 W)) [DecidablePred (· ∈ E)] : List W → Bool
  | [] => false
  | [_] => false
  | u :: v :: rest => xor (decide (s(u, v) ∈ E)) (chainParity E (v :: rest))

/-- Mod-2 parity of edges from `E` traversed around a closed vertex-sequence walk (including the
closing step from last vertex back to first). -/
def closedParity {W : Type*} (E : Set (Sym2 W)) [DecidablePred (· ∈ E)] : List W → Bool
  | [] => false
  | u :: rest =>
    xor (chainParity E (u :: rest))
      (decide (s((u :: rest).getLast (List.cons_ne_nil u rest), u) ∈ E))

@[simp] lemma chainParity_nil {W : Type*} (E : Set (Sym2 W)) [DecidablePred (· ∈ E)] :
    chainParity E [] = false := rfl

@[simp] lemma chainParity_singleton {W : Type*} (E : Set (Sym2 W)) [DecidablePred (· ∈ E)] (v : W) :
    chainParity E [v] = false := rfl

@[simp] lemma closedParity_nil {W : Type*} (E : Set (Sym2 W)) [DecidablePred (· ∈ E)] :
    closedParity E [] = false := rfl

private lemma chainParity_append {W : Type*} (E : Set (Sym2 W)) [DecidablePred (· ∈ E)]
    {L₁ L₂ : List W} (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    chainParity E (L₁ ++ L₂) =
      xor (chainParity E L₁)
        (xor (decide (s(L₁.getLast h₁, L₂.head h₂) ∈ E)) (chainParity E L₂)) := by
  induction L₁ with
  | nil => exact (h₁ rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases L₂ with
      | nil => exact (h₂ rfl).elim
      | cons b bs =>
        simp only [List.cons_append, List.nil_append, List.getLast_singleton, List.head_cons,
          chainParity, Bool.false_xor]
        rfl
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
      have hrec := ih hne
      simp only [List.cons_append, chainParity] at hrec ⊢
      rw [hrec, Bool.xor_assoc]
      rfl

private lemma chainParity_reverse {W : Type*} (E : Set (Sym2 W)) [DecidablePred (· ∈ E)]
    (L : List W) : chainParity E L.reverse = chainParity E L := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      have hne : (b :: bs).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil b bs)
      rw [List.reverse_cons, chainParity_append E hne (List.cons_ne_nil a []), ih]
      simp only [List.getLast_reverse, List.head_cons, chainParity_singleton, Bool.xor_false,
        Sym2.eq_swap]
      rw [Bool.xor_comm]; rfl

private lemma closedParity_rotate {W : Type*} (E : Set (Sym2 W)) [DecidablePred (· ∈ E)]
    (L : List W) : closedParity E (rotateSeqWalk L) = closedParity E L := by
  rcases L with _ | ⟨u, _ | ⟨v, rest⟩⟩
  · rfl
  · rfl
  · rw [rotateSeqWalk_cons]
    dsimp only [closedParity]
    have hne : v :: rest ≠ [] := List.cons_ne_nil v rest
    have hne' : (v :: rest) ++ [u] ≠ [] := List.append_ne_nil_of_left_ne_nil hne [u]
    have hcp := chainParity_append E hne (List.cons_ne_nil u [])
    have hlast : ((v :: rest) ++ [u]).getLast hne' = u := by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil u [])]; rfl
    have hlast2 : (u :: v :: rest).getLast (List.cons_ne_nil u (v :: rest)) =
        (v :: rest).getLast hne := List.getLast_cons hne
    change xor (chainParity E ((v :: rest) ++ [u]))
      (decide (s(((v :: rest) ++ [u]).getLast hne', v) ∈ E)) =
      xor (xor (decide (s(u, v) ∈ E)) (chainParity E (v :: rest)))
        (decide (s((u :: v :: rest).getLast (List.cons_ne_nil u (v :: rest)), u) ∈ E))
    rw [hcp, hlast, hlast2]
    simp only [List.head_cons, chainParity_singleton, Bool.xor_false]
    rw [Bool.xor_comm _ (decide (s(u, v) ∈ E)), ← Bool.xor_assoc]
    rfl

private lemma closedParity_rotate_iterate {W : Type*} (E : Set (Sym2 W)) [DecidablePred (· ∈ E)]
    (k : ℕ) (L : List W) : closedParity E ((rotateSeqWalk^[k]) L) = closedParity E L := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, closedParity_rotate]

private lemma closedParity_reverse {W : Type*} (E : Set (Sym2 W)) [DecidablePred (· ∈ E)]
    (L : List W) : closedParity E L.reverse = closedParity E L := by
  cases L with
  | nil => rfl
  | cons u rest =>
    have hne : (u :: rest).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil u rest)
    rcases hrev : (u :: rest).reverse with _ | ⟨a, as⟩
    · exact (hne hrev).elim
    · have ha : a = (u :: rest).getLast (List.cons_ne_nil u rest) := by
        have := List.head_reverse (l := u :: rest) hne
        simp only [hrev, List.head_cons] at this
        exact this
      have hlast : (a :: as).getLast (List.cons_ne_nil a as) = u := by
        have := List.getLast_reverse (l := u :: rest) hne
        simp only [hrev] at this
        exact this
      have hcp : chainParity E (a :: as) = chainParity E (u :: rest) := by
        rw [← hrev, chainParity_reverse]
      dsimp only [closedParity]
      rw [hcp, hlast, ha, Sym2.eq_swap]

private lemma closedParity_mid_eq {W : Type*} (E : Set (Sym2 W)) [DecidablePred (· ∈ E)]
    (A B : List W) {M₁ M₂ : List W} (hm₁ : M₁ ≠ []) (hm₂ : M₂ ≠ [])
    (hhd : M₁.head hm₁ = M₂.head hm₂) (hlst : M₁.getLast hm₁ = M₂.getLast hm₂)
    (hcp : chainParity E M₁ = chainParity E M₂) :
    closedParity E (A ++ M₁ ++ B) = closedParity E (A ++ M₂ ++ B) := by
  have h1 : A ++ M₁ ++ B ≠ [] := by simp [hm₁]
  have h2 : A ++ M₂ ++ B ≠ [] := by simp [hm₂]
  have hhead : (A ++ M₁ ++ B).head h1 = (A ++ M₂ ++ B).head h2 := by
    cases A with
    | nil => simp only [List.nil_append]; rw [List.head_append_of_ne_nil hm₁,
        List.head_append_of_ne_nil hm₂, hhd]
    | cons _ _ => rfl
  have hlast : (A ++ M₁ ++ B).getLast h1 = (A ++ M₂ ++ B).getLast h2 := by
    cases B with
    | nil => simp only [List.append_nil]; rw [List.getLast_append_of_ne_nil _ hm₁,
        List.getLast_append_of_ne_nil _ hm₂, hlst]
    | cons b bs => rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil b bs),
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil b bs)]
  have hchain : chainParity E (A ++ M₁ ++ B) = chainParity E (A ++ M₂ ++ B) := by
    have hAM : chainParity E (A ++ M₁) = chainParity E (A ++ M₂) := by
      cases A with
      | nil => simpa using hcp
      | cons a as =>
        rw [chainParity_append E (List.cons_ne_nil a as) hm₁,
          chainParity_append E (List.cons_ne_nil a as) hm₂, hhd, hcp]
    cases B with
    | nil => simpa using hAM
    | cons b bs =>
      have hAM1 : A ++ M₁ ≠ [] := List.append_ne_nil_of_right_ne_nil A hm₁
      have hAM2 : A ++ M₂ ≠ [] := List.append_ne_nil_of_right_ne_nil A hm₂
      rw [chainParity_append E hAM1 (List.cons_ne_nil b bs),
        chainParity_append E hAM2 (List.cons_ne_nil b bs), hAM,
        List.getLast_append_of_ne_nil _ hm₁, List.getLast_append_of_ne_nil _ hm₂, hlst]
  rcases hL1 : A ++ M₁ ++ B with _ | ⟨x₁, xs₁⟩
  · exact (h1 hL1).elim
  · rcases hL2 : A ++ M₂ ++ B with _ | ⟨x₂, xs₂⟩
    · exact (h2 hL2).elim
    · have hx : x₁ = x₂ := by
        have := hhead; simp only [hL1, hL2, List.head_cons] at this; exact this
      have hlt : (x₁ :: xs₁).getLast (List.cons_ne_nil x₁ xs₁) =
          (x₂ :: xs₂).getLast (List.cons_ne_nil x₂ xs₂) := by
        simpa only [hL1, hL2] using hlast
      have hcp' : chainParity E (x₁ :: xs₁) = chainParity E (x₂ :: xs₂) := by
        rw [← hL1, hchain, hL2]
      dsimp only [closedParity]
      rw [hcp', hlt, hx]

/-- Mod-2 edge parity is invariant under `ClosedWalkGenerated`: if every generator in `𝒲` has even
intersection with a loop-free edge set `E`, then every walk generated by `𝒲` has even intersection
with `E`. -/
theorem closedParity_eq_false_of_closedWalkGenerated {W : Type*} {H : SimpleGraph W}
    (E : Set (Sym2 W)) [DecidablePred (· ∈ E)] (hirrefl : ∀ w : W, s(w, w) ∉ E)
    {𝒲 : Set (List W)} (hgen0 : ∀ M ∈ 𝒲, closedParity E M = false)
    {L : List W} (h : H.ClosedWalkGenerated 𝒲 L) : closedParity E L = false := by
  induction h with
  | base hM _ => exact hgen0 _ hM
  | rotate _ ih => rw [closedParity_rotate]; exact ih
  | reflect _ ih => rw [closedParity_reverse]; exact ih
  | addRep A v B _ ih =>
    rw [closedParity_mid_eq E A B (M₁ := [v, v]) (M₂ := [v]) (by simp) (by simp) rfl rfl]
    · exact ih
    · simp [chainParity, hirrefl v]
  | delRep A v B _ ih =>
    rw [closedParity_mid_eq E A B (M₁ := [v]) (M₂ := [v, v]) (by simp) (by simp) rfl rfl]
    · exact ih
    · simp [chainParity, hirrefl v]
  | @addSpur A v w B _ _ ih =>
    rw [closedParity_mid_eq E A B (M₁ := [v, w, v]) (M₂ := [v, v]) (by simp) (by simp) rfl rfl]
    · exact ih
    · simp [chainParity, hirrefl v, Sym2.eq_swap]
  | delSpur A v w B _ ih =>
    rw [closedParity_mid_eq E A B (M₁ := [v, v]) (M₂ := [v, w, v]) (by simp) (by simp) rfl rfl]
    · exact ih
    · simp [chainParity, hirrefl v, Sym2.eq_swap]
  | @sum W₁ W₂ h₁ h₂ hb₁ hb₂ hglue _ _ ih₁ ih₂ =>
    rcases W₁ with _ | ⟨u₁, r₁⟩
    · exact (h₁ rfl).elim
    · rcases W₂ with _ | ⟨u₂, r₂⟩
      · exact (h₂ rfl).elim
      · cases r₂ with
        | nil => simpa [sumSeqWalk_cons] using ih₁
        | cons v₂ t₂ =>
          have hl1 : (u₁ :: r₁).getLast h₁ = u₁ := hb₁.symm
          have hl2 : (u₂ :: v₂ :: t₂).getLast h₂ = u₂ := hb₂.symm
          have hu12 : u₁ = u₂ := by simpa [hl1] using hglue
          have hcp1 : chainParity E (u₁ :: r₁) = false := by
            dsimp only [closedParity] at ih₁
            rw [hl1] at ih₁
            simpa [hirrefl u₁] using ih₁
          have hcp2 : chainParity E (u₂ :: v₂ :: t₂) = false := by
            dsimp only [closedParity] at ih₂
            rw [hl2] at ih₂
            simpa [hirrefl u₂] using ih₂
          rw [sumSeqWalk_cons]
          have hneS : (u₁ :: r₁) ++ (v₂ :: t₂) ≠ [] :=
            List.append_ne_nil_of_left_ne_nil h₁ _
          have hlastS : ((u₁ :: r₁) ++ (v₂ :: t₂)).getLast hneS = u₁ := by
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil v₂ t₂)]
            have : (v₂ :: t₂).getLast (List.cons_ne_nil v₂ t₂) = (u₂ :: v₂ :: t₂).getLast h₂ :=
              (List.getLast_cons (List.cons_ne_nil v₂ t₂)).symm
            rw [this, hl2, hu12]
          change xor (chainParity E ((u₁ :: r₁) ++ (v₂ :: t₂)))
            (decide (s(((u₁ :: r₁) ++ (v₂ :: t₂)).getLast hneS, u₁) ∈ E)) = false
          rw [chainParity_append E h₁ (List.cons_ne_nil v₂ t₂), hlastS, hl1, hcp1]
          simp only [List.head_cons, hirrefl u₁, decide_false, Bool.xor_false, Bool.false_xor]
          rw [hu12]
          exact hcp2

private lemma chainParity_eq_false_of_forall_notMem {W : Type*}
    (E : Set (Sym2 W)) [DecidablePred (· ∈ E)] (L : List W)
    (h : ∀ (k : ℕ) (hk : k + 1 < L.length), s(L[k]'(by omega), L[k + 1]'hk) ∉ E) :
    chainParity E L = false := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      dsimp only [chainParity]
      have h0 : s(a, b) ∉ E := h 0 (by simp)
      have hrest := ih (fun k hk ↦ h (k + 1) (by simpa using hk))
      simp [h0, hrest]

private lemma chainParity_eq_single {W : Type*}
    (E : Set (Sym2 W)) [DecidablePred (· ∈ E)] (L : List W)
    (j : ℕ) (hj : j + 1 < L.length) (hj_in : s(L[j]'(by omega), L[j + 1]'hj) ∈ E)
    (hother : ∀ (k : ℕ) (hk : k + 1 < L.length), k ≠ j →
      s(L[k]'(by omega), L[k + 1]'hk) ∉ E) :
    chainParity E L = true := by
  induction L generalizing j with
  | nil => simp at hj
  | cons a rest ih =>
    cases rest with
    | nil => simp at hj
    | cons b bs =>
      dsimp only [chainParity]
      cases j with
      | zero =>
        have h0 : s(a, b) ∈ E := hj_in
        have hrest : chainParity E (b :: bs) = false :=
          chainParity_eq_false_of_forall_notMem E (b :: bs)
            (fun k hk ↦ hother (k + 1) (by simpa using hk) (Nat.succ_ne_zero k))
        simp [h0, hrest]
      | succ j' =>
        have h0 : s(a, b) ∉ E := hother 0 (by simp) (Nat.zero_ne_add_one j')
        have hrest : chainParity E (b :: bs) = true :=
          ih j' (by simpa using hj) hj_in
            (fun k hk hne ↦ hother (k + 1) (by simpa using hk) (by omega))
        simp [h0, hrest]

private lemma chainParity_eq_false_of_exact_two {W : Type*}
    (E : Set (Sym2 W)) [DecidablePred (· ∈ E)] (L : List W)
    (j₁ j₂ : ℕ) (hj12 : j₁ < j₂) (hj2 : j₂ + 1 < L.length)
    (h1 : s(L[j₁]'(by omega), L[j₁ + 1]'(by omega)) ∈ E)
    (h2 : s(L[j₂]'(by omega), L[j₂ + 1]'hj2) ∈ E)
    (hother : ∀ (k : ℕ) (hk : k + 1 < L.length), k ≠ j₁ → k ≠ j₂ →
      s(L[k]'(by omega), L[k + 1]'hk) ∉ E) :
    chainParity E L = false := by
  induction L generalizing j₁ j₂ with
  | nil => simp at hj2
  | cons a rest ih =>
    cases rest with
    | nil => simp at hj2
    | cons b bs =>
      dsimp only [chainParity]
      cases j₁ with
      | zero =>
        cases j₂ with
        | zero => omega
        | succ j₂' =>
          have h0 : s(a, b) ∈ E := h1
          have hrest : chainParity E (b :: bs) = true :=
            chainParity_eq_single E (b :: bs) j₂' (by simpa using hj2) h2
              (fun k hk hne ↦ hother (k + 1) (by simpa using hk) (Nat.succ_ne_zero k) (by omega))
          simp [h0, hrest]
      | succ j₁' =>
        cases j₂ with
        | zero => omega
        | succ j₂' =>
          have h0 : s(a, b) ∉ E :=
            hother 0 (by simp) (Nat.zero_ne_add_one j₁') (Nat.zero_ne_add_one j₂')
          have hrest : chainParity E (b :: bs) = false :=
            ih j₁' j₂' (by omega) (by simpa using hj2) h1 h2
              (fun k hk hne1 hne2 ↦
                hother (k + 1) (by simpa using hk) (by omega) (by omega))
          simp [h0, hrest]

/-- If a nonempty list `L` has zero cyclic edges in `E`, then `closedParity E L = false`. -/
private lemma closedParity_eq_false_of_zero {W : Type*}
    (E : Set (Sym2 W)) [DecidablePred (· ∈ E)] {L : List W} (hL : L ≠ [])
    (h : ∀ (k : ℕ) (hk : k < L.length),
      s(L[k]'hk, L[(k + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hL))) ∉ E) :
    closedParity E L = false := by
  rcases L with _ | ⟨u, rest⟩
  · exact (hL rfl).elim
  · dsimp only [closedParity]
    have hcp : chainParity E (u :: rest) = false :=
      chainParity_eq_false_of_forall_notMem E (u :: rest) (fun k hk ↦ by
        have hmod : (k + 1) % (u :: rest).length = k + 1 := Nat.mod_eq_of_lt hk
        have := h k (by omega)
        simp only [hmod] at this
        exact this)
    have hcl : s((u :: rest).getLast (List.cons_ne_nil u rest), u) ∉ E := by
      have hlast : (u :: rest).getLast (List.cons_ne_nil u rest) =
          (u :: rest)[(u :: rest).length - 1]'(by simp) := List.getLast_eq_getElem _
      have hmod : ((u :: rest).length - 1 + 1) % (u :: rest).length = 0 := by
        have hpos : 0 < (u :: rest).length := by simp
        rw [Nat.sub_add_cancel hpos, Nat.mod_self]
      have := h ((u :: rest).length - 1) (by simp)
      simp only [hmod, List.getElem_cons_zero] at this
      rwa [hlast]
    simp [hcp, hcl]

/-- If a nonempty list `L` has edges in `E` at exactly two cyclic indices `0` and `j`
(`0 < j < L.length`), then `closedParity E L = false`. -/
private lemma closedParity_eq_false_of_two_at_zero {W : Type*}
    (E : Set (Sym2 W)) [DecidablePred (· ∈ E)] {L : List W} (hL : L ≠ [])
    {j : ℕ} (hj_pos : 0 < j) (hj_lt : j < L.length)
    (h0 : s(L[0]'(List.length_pos_of_ne_nil hL),
      L[1 % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hL))) ∈ E)
    (hj : s(L[j]'hj_lt,
      L[(j + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hL))) ∈ E)
    (hother : ∀ (k : ℕ) (hk : k < L.length), k ≠ 0 → k ≠ j →
      s(L[k]'hk, L[(k + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hL))) ∉ E) :
    closedParity E L = false := by
  rcases L with _ | ⟨u, rest⟩
  · exact (hL rfl).elim
  · have hlen_ge2 : 2 ≤ (u :: rest).length := by omega
    have hmod1 : 1 % (u :: rest).length = 1 := Nat.mod_eq_of_lt (by omega)
    have h0' : s((u :: rest)[0]'(by omega), (u :: rest)[1]'(by omega)) ∈ E := by
      simpa only [hmod1] using h0
    dsimp only [closedParity]
    by_cases hj_last : j + 1 < (u :: rest).length
    · have hmodj : (j + 1) % (u :: rest).length = j + 1 := Nat.mod_eq_of_lt hj_last
      have hj' : s((u :: rest)[j]'hj_lt, (u :: rest)[j + 1]'hj_last) ∈ E := by
        simpa only [hmodj] using hj
      have hcp : chainParity E (u :: rest) = false :=
        chainParity_eq_false_of_exact_two E (u :: rest) 0 j hj_pos hj_last h0' hj'
          (fun k hk hne0 hnej ↦ by
            have hmod : (k + 1) % (u :: rest).length = k + 1 := Nat.mod_eq_of_lt hk
            have := hother k (by omega) hne0 hnej
            simpa only [hmod] using this)
      have hcl : s((u :: rest).getLast (List.cons_ne_nil u rest), u) ∉ E := by
        have hlast : (u :: rest).getLast (List.cons_ne_nil u rest) =
            (u :: rest)[(u :: rest).length - 1]'(by simp) := List.getLast_eq_getElem _
        have hmod : ((u :: rest).length - 1 + 1) % (u :: rest).length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        have := hother ((u :: rest).length - 1) (by simp) (by omega) (by omega)
        simp only [hmod, List.getElem_cons_zero] at this
        rwa [hlast]
      simp [hcp, hcl]
    · have hj_eq : j = (u :: rest).length - 1 := by omega
      have hcp : chainParity E (u :: rest) = true :=
        chainParity_eq_single E (u :: rest) 0 (by omega) h0' (fun k hk hne0 ↦ by
          have hmod : (k + 1) % (u :: rest).length = k + 1 := Nat.mod_eq_of_lt hk
          have := hother k (by omega) hne0 (by omega)
          simpa only [hmod] using this)
      have hcl : s((u :: rest).getLast (List.cons_ne_nil u rest), u) ∈ E := by
        have hlast : (u :: rest).getLast (List.cons_ne_nil u rest) =
            (u :: rest)[j]'hj_lt := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        have hmod : (j + 1) % (u :: rest).length = 0 := by
          have : j + 1 = (u :: rest).length := by omega
          rw [this, Nat.mod_self]
        simp only [hmod, List.getElem_cons_zero] at hj
        rwa [hlast]
      simp [hcp, hcl]

/-- The set of directed darts leaving a vertex subset `A ⊆ V` (`d.fst ∈ A ∧ d.snd ∉ A`). -/
def crossDarts (G : SimpleGraph V) (A : Set V) : Set G.Dart :=
  {d : G.Dart | d.fst ∈ A ∧ d.snd ∉ A}

@[simp] lemma mem_crossDarts_iff {G : SimpleGraph V} {A : Set V} {d : G.Dart} :
    d ∈ crossDarts G A ↔ d.fst ∈ A ∧ d.snd ∉ A := Iff.rfl

lemma crossDarts_edge_injOn (G : SimpleGraph V) (A : Set V) :
    Set.InjOn (fun d : G.Dart ↦ d.edge) (crossDarts G A) := by
  intro d₁ hd₁ d₂ hd₂ heq
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Dart.ext _ _ (Prod.ext h1 h2)
  · exact (hd₁.2 (h2 ▸ hd₂.1)).elim

lemma crossDarts_finite {G : SimpleGraph V} {A : Set V}
    (hfin : (edgeBoundary G A).Finite) : (crossDarts G A).Finite := by
  have himg : (fun d : G.Dart ↦ d.edge) '' crossDarts G A ⊆ edgeBoundary G A := by
    rintro _ ⟨d, hd, rfl⟩
    exact sym2_mem_edgeBoundary_iff.mpr ⟨d.adj, Or.inl hd⟩
  exact (hfin.subset himg).of_finite_image (crossDarts_edge_injOn G A)

lemma crossDarts_nonempty {G : SimpleGraph V} (hconn : G.Connected) {A : Set V}
    (hA : G.IsTightCut A) : (crossDarts G A).Nonempty := by
  obtain ⟨e, he⟩ := edgeBoundary_nonempty_of_connected hconn hA.1 hA.2.1
  rcases e with ⟨u, v⟩
  obtain ⟨hadj, hsep⟩ := sym2_mem_edgeBoundary_iff.mp he
  rcases hsep with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact ⟨⟨(u, v), hadj⟩, hu, hv⟩
  · exact ⟨⟨(v, u), hadj.symm⟩, hv, hu⟩

/-- The dual-step relation on `crossDarts G A`: `d₁` steps to `d₂` across the finite face
`R.faceWalk d₁` when `d₂.symm` is the unique re-entry dart on `R.faceWalk d₁`. -/
def DualStep {G : SimpleGraph V} (R : G.RotationScheme) (A : Set V) (d₁ d₂ : G.Dart) : Prop :=
  d₁ ∈ crossDarts G A ∧ d₂ ∈ crossDarts G A ∧
    ∃ k < R.faceLen d₁, (R.facePerm ^ k) d₁ = d₂.symm

@[simp] lemma dualStep_iff {G : SimpleGraph V} (R : G.RotationScheme) (A : Set V)
    (d₁ d₂ : G.Dart) :
    DualStep R A d₁ d₂ ↔ d₁ ∈ crossDarts G A ∧ d₂ ∈ crossDarts G A ∧
      ∃ k < R.faceLen d₁, (R.facePerm ^ k) d₁ = d₂.symm := Iff.rfl

private lemma dualStep_existsUnique {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    {A : Set V} (hA : G.IsTightCut A) {d : G.Dart} (hfin : R.HasFiniteFace d)
    (hd : d ∈ crossDarts G A) :
    ∃! d' : G.Dart, DualStep R A d d' := by
  obtain ⟨k, ⟨hk_lt, hk_fst, hk_snd⟩, huniq⟩ := face_cut_existsUnique_reentry h3 hL hA hfin hd
  refine ⟨((R.facePerm ^ k) d).symm, ⟨hd, ⟨hk_snd, hk_fst⟩, k, hk_lt, (Dart.symm_symm _).symm⟩, ?_⟩
  rintro d' ⟨_, hd', k', hk'_lt, hk'_eq⟩
  have hk' : k' = k := huniq k' ⟨hk'_lt, by rw [hk'_eq]; exact hd'.2, by rw [hk'_eq]; exact hd'.1⟩
  subst hk'
  rw [hk'_eq, Dart.symm_symm]

private lemma dualStep_left_unique {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    {A : Set V} (hA : G.IsTightCut A) (hfin_all : ∀ d : G.Dart, R.HasFiniteFace d)
    {d₁ d₁' d₂ : G.Dart} (h1 : DualStep R A d₁ d₂) (h1' : DualStep R A d₁' d₂) :
    d₁ = d₁' := by
  obtain ⟨hd1, _, k₁, hk1, heq1⟩ := h1
  obtain ⟨hd1', _, k₁', hk1', heq1'⟩ := h1'
  have hfin2 := hfin_all d₂.symm
  have hlen1 : R.faceLen d₁ = R.faceLen d₂.symm :=
    R.faceLen_of_sameCycle ⟨(k₁ : ℤ), by rw [zpow_natCast]; exact heq1⟩
  have hlen1' : R.faceLen d₁' = R.faceLen d₂.symm :=
    R.faceLen_of_sameCycle ⟨(k₁' : ℤ), by rw [zpow_natCast]; exact heq1'⟩
  let n := R.faceLen d₂.symm
  have hn : n = R.faceLen d₂.symm := rfl
  have hk1n : k₁ < n := by rw [hn, ← hlen1]; exact hk1
  have hk1'n : k₁' < n := by rw [hn, ← hlen1']; exact hk1'
  have hm1_eq : (R.facePerm ^ ((n - k₁) % n)) d₂.symm = d₁ := by
    rw [← heq1, ← Equiv.Perm.mul_apply, ← pow_add]
    have hdiv : ((n - k₁) % n + k₁) % n = 0 := by
      by_cases h0 : k₁ = 0
      · subst h0; simp
      · have hmod : (n - k₁) % n = n - k₁ := Nat.mod_eq_of_lt (by omega)
        rw [hmod, Nat.sub_add_cancel (le_of_lt hk1n), Nat.mod_self]
    rw [← R.pow_facePerm_mod_faceLen (hfin_all d₁), hlen1, ← hn, hdiv, pow_zero]; rfl
  have hm1'_eq : (R.facePerm ^ ((n - k₁') % n)) d₂.symm = d₁' := by
    rw [← heq1', ← Equiv.Perm.mul_apply, ← pow_add]
    have hdiv : ((n - k₁') % n + k₁') % n = 0 := by
      by_cases h0 : k₁' = 0
      · subst h0; simp
      · have hmod : (n - k₁') % n = n - k₁' := Nat.mod_eq_of_lt (by omega)
        rw [hmod, Nat.sub_add_cancel (le_of_lt hk1'n), Nat.mod_self]
    rw [← R.pow_facePerm_mod_faceLen (hfin_all d₁'), hlen1', ← hn, hdiv, pow_zero]; rfl
  have hpos : 0 < n := R.faceLen_pos hfin2
  have hidx := face_cut_unique_exit h3 hL hA hfin2
    (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos)
    (hm1_eq.symm ▸ hd1) (hm1'_eq.symm ▸ hd1')
  rw [← hm1_eq, ← hm1'_eq, hidx]

/-- **Single Dual Cycle Theorem**: in a 3-connected, locally finite graph with a locally planar
all-finite-face rotation scheme `R`, any nonempty `DualStep R A`-invariant subset
`C ⊆ crossDarts G A` equals all of `crossDarts G A`. -/
theorem dualStep_single_cycle {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    (hfin_all : ∀ d : G.Dart, R.HasFiniteFace d) {A : Set V} (hA : G.IsTightCut A)
    {C : Set G.Dart} (hCsub : C ⊆ crossDarts G A) (hCne : C.Nonempty)
    (hCinv : ∀ d ∈ C, ∀ d', DualStep R A d d' → d' ∈ C) :
    C = crossDarts G A := by
  classical
  have hconn : G.Connected := h3.connected (by decide)
  have hcross_fin : (crossDarts G A).Finite := crossDarts_finite hA.2.2.1
  have hCfin : C.Finite := hcross_fin.subset hCsub
  -- Every `d ∈ C` also has a predecessor in `C` (since `DualStep` is an injection `C → C`).
  have hCpred : ∀ d ∈ C, ∃ d₀ ∈ C, DualStep R A d₀ d := by
    let step : C → C := fun x ↦
      let h := dualStep_existsUnique h3 hL hA (hfin_all x.1) (hCsub x.2)
      ⟨Classical.choose h, hCinv x.1 x.2 _ (Classical.choose_spec h).1⟩
    have hstep_inj : Function.Injective step := by
      intro x y hxy
      have h1 := (Classical.choose_spec (dualStep_existsUnique h3 hL hA (hfin_all x.1)
        (hCsub x.2))).1
      have h2 := (Classical.choose_spec (dualStep_existsUnique h3 hL hA (hfin_all y.1)
        (hCsub y.2))).1
      have heq : (step x).1 = (step y).1 := congrArg Subtype.val hxy
      have h2' : DualStep R A y.1 (step x).1 := heq ▸ h2
      exact Subtype.ext (dualStep_left_unique h3 hL hA hfin_all h1 h2')
    have _ : Finite C := hCfin.to_subtype
    have hstep_surj : Function.Surjective step := Finite.surjective_of_injective hstep_inj
    intro d hd
    obtain ⟨x, hx⟩ := hstep_surj ⟨d, hd⟩
    refine ⟨x.1, x.2, ?_⟩
    have h1 := (Classical.choose_spec (dualStep_existsUnique h3 hL hA (hfin_all x.1)
      (hCsub x.2))).1
    have heq : (step x).1 = d := congrArg Subtype.val hx
    exact heq ▸ h1
  by_contra hne
  have hex2 : ∃ d₂ ∈ crossDarts G A, d₂ ∉ C := by
    by_contra hall; push Not at hall
    exact hne (Set.Subset.antisymm hCsub hall)
  obtain ⟨d₁, hd₁C⟩ := hCne
  obtain ⟨d₂, hd₂cross, hd₂notC⟩ := hex2
  have hd₁cross : d₁ ∈ crossDarts G A := hCsub hd₁C
  -- Build paths `P` inside `G[A]` (`d₁.fst → d₂.fst`) and `Q` inside `G[Aᶜ]` (`d₁.snd → d₂.snd`).
  obtain ⟨wA⟩ := hA.2.2.2.1.preconnected ⟨d₁.fst, hd₁cross.1⟩ ⟨d₂.fst, hd₂cross.1⟩
  obtain ⟨wAc⟩ := hA.2.2.2.2.preconnected ⟨d₁.snd, hd₁cross.2⟩ ⟨d₂.snd, hd₂cross.2⟩
  let P : G.Walk d₁.fst d₂.fst := wA.map { toFun := Subtype.val, map_rel' := id }
  let Q : G.Walk d₁.snd d₂.snd := wAc.map { toFun := Subtype.val, map_rel' := id }
  have hP_A : ∀ x ∈ P.support, x ∈ A := fun x hx ↦ by
    rw [Walk.support_map] at hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.2
  have hQ_Ac : ∀ x ∈ Q.support, x ∉ A := fun x hx ↦ by
    rw [Walk.support_map] at hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.2
  let S : Set V :=
    {v | v ∈ P.support} ∪ {v | v ∈ Q.support} ∪
      ⋃ d ∈ crossDarts G A, ({v | v ∈ R.faceWalk d} ∪ {v | v ∈ R.faceWalk d.symm})
  have hSfin : S.Finite :=
    ((List.finite_toSet P.support).union (List.finite_toSet Q.support)).union
      (hcross_fin.biUnion fun d _ ↦
        (List.finite_toSet (R.faceWalk d)).union (List.finite_toSet (R.faceWalk d.symm)))
  obtain ⟨B, hBsub, hBfin, hB4, hB2⟩ :=
    exists_finite_twoConnected_superset h3 (closedNbhd_finite G hSfin)
  have hSB := closedNbhd_spec hBsub
  have hBne : B.Nonempty := ⟨d₁.fst, (hSB _ (Or.inl (Or.inl P.start_mem_support))).1⟩
  have _ : Finite (CompContractV G B) := finite_compContractV hconn hBfin hBne
  let H := componentContract G B
  obtain ⟨RB, hPRB, hagree⟩ := hL S B hSfin hBfin hB4 hB2 hSB
  -- Define the lifted edge set `E₁B` corresponding to `C`.
  have hd_in_S : ∀ d ∈ crossDarts G A, d.fst ∈ S ∧ d.snd ∈ S := fun d hd ↦ by
    have h1 : d.fst ∈ R.faceWalk d := by
      rw [← R.head_faceWalk (hfin_all d)]; exact List.head_mem (R.faceWalk_ne_nil (hfin_all d))
    have h2 : d.snd ∈ R.faceWalk d.symm := by
      have : d.symm.fst ∈ R.faceWalk d.symm := by
        rw [← R.head_faceWalk (hfin_all d.symm)]
        exact List.head_mem (R.faceWalk_ne_nil (hfin_all d.symm))
      exact this
    exact ⟨Or.inr (Set.mem_biUnion hd (Or.inl h1)), Or.inr (Set.mem_biUnion hd (Or.inr h2))⟩
  let E₁B : Set (Sym2 (CompContractV G B)) :=
    {e | ∃ (d : G.Dart) (hd : d ∈ C),
      e = s(.inl ⟨d.fst, (hSB _ (hd_in_S d (hCsub hd)).1).1⟩,
            .inl ⟨d.snd, (hSB _ (hd_in_S d (hCsub hd)).2).1⟩)}
  have hE₁B_irrefl : ∀ w : CompContractV G B, s(w, w) ∉ E₁B := by
    rintro w ⟨d, _, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact d.adj.ne (congrArg Subtype.val (Sum.inl.inj (h1.symm.trans h2)))
    · exact d.adj.ne (congrArg Subtype.val (Sum.inl.inj (h2.symm.trans h1)))
  -- Every face of `RB` has even parity with `E₁B`.
  have hface_zero : ∀ dB : H.Dart, closedParity E₁B (RB.faceWalk dB) = false := by
    intro dB
    let nB := RB.faceLen dB
    have hfinB := RB.hasFiniteFace_of_finite dB
    have hlenB : (RB.faceWalk dB).length = nB := RB.length_faceWalk dB
    have hneB : RB.faceWalk dB ≠ [] := RB.faceWalk_ne_nil hfinB
    have hedge_at : ∀ (k : ℕ) (hk : k < (RB.faceWalk dB).length),
        s((RB.faceWalk dB)[k]'hk,
          (RB.faceWalk dB)[(k + 1) % (RB.faceWalk dB).length]'(Nat.mod_lt _
            (List.length_pos_of_ne_nil hneB))) = ((RB.facePerm ^ k) dB).edge := by
      intro k hk
      rw [RB.getElem_faceWalk dB hk,
        RB.getElem_faceWalk dB (Nat.mod_lt _ (List.length_pos_of_ne_nil hneB)),
        hlenB, RB.pow_facePerm_mod_faceLen hfinB (k + 1), pow_succ', Equiv.Perm.mul_apply,
        RB.fst_facePerm]
      rfl
    by_cases hhit : ∃ k < (RB.faceWalk dB).length, ((RB.facePerm ^ k) dB).edge ∈ E₁B
    · obtain ⟨k₀, hk₀, d_c, hd_c, heq_e⟩ := hhit
      -- Rotate `dB` to `dB' = (RB.facePerm ^ k₀) dB`, which lifts either `d_c` or `d_c.symm`.
      have hrot_walk : ∀ (dX : H.Dart) (m : ℕ),
          RB.faceWalk ((RB.facePerm ^ m) dX) = (rotateSeqWalk^[m]) (RB.faceWalk dX) := by
        intro dX m
        induction m generalizing dX with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ, Equiv.Perm.mul_apply, ih,
            RB.faceWalk_facePerm (RB.hasFiniteFace_of_finite dX),
            Function.iterate_succ_apply]
      -- Show that for any `d ∈ C`, its lifted face `RB.faceWalk (liftDart d)` has parity `false`.
      have hlift_face : ∀ (d : G.Dart) (hd : d ∈ C),
          let dL : H.Dart :=
            ⟨(.inl ⟨d.fst, (hSB _ (hd_in_S d (hCsub hd)).1).1⟩,
              .inl ⟨d.snd, (hSB _ (hd_in_S d (hCsub hd)).2).1⟩),
              (componentContract_adj_inl_inl _ _).mpr d.adj⟩
          closedParity E₁B (RB.faceWalk dL) = false := by
        intro d hd dL
        have hFsub_d : ∀ v ∈ R.faceWalk d, v ∈ S := fun v hv ↦
          Or.inr (Set.mem_biUnion (hCsub hd) (Or.inl hv))
        obtain ⟨hlen_eq, hlen_w, hpow_d, _⟩ :=
          lift_faceWalk_to_componentContract hSB hagree (hfin_all d) hFsub_d
        have hne_dL : RB.faceWalk dL ≠ [] := RB.faceWalk_ne_nil (RB.hasFiniteFace_of_finite dL)
        obtain ⟨jstar, ⟨hj_lt, hj_fst, hj_snd⟩, hj_uniq⟩ :=
          face_cut_existsUnique_reentry h3 hL hA (hfin_all d) (hCsub hd)
        have hj_pos : 0 < jstar := by
          by_contra h0
          have hj0 : jstar = 0 := by omega
          subst hj0; exact hj_fst (hCsub hd).1
        have hstep_mem : ((R.facePerm ^ jstar) d).symm ∈ C :=
          hCinv d hd _ ⟨hCsub hd, ⟨hj_snd, hj_fst⟩, jstar, hj_lt, (Dart.symm_symm _).symm⟩
        have hedge_dL : ∀ (k : ℕ) (hk : k < (RB.faceWalk dL).length),
            s((RB.faceWalk dL)[k]'hk,
              (RB.faceWalk dL)[(k + 1) % (RB.faceWalk dL).length]'(Nat.mod_lt _
                (List.length_pos_of_ne_nil hne_dL))) = ((RB.facePerm ^ k) dL).edge := by
          intro k hk
          rw [RB.getElem_faceWalk dL hk,
            RB.getElem_faceWalk dL (Nat.mod_lt _ (List.length_pos_of_ne_nil hne_dL)),
            RB.length_faceWalk dL,
            RB.pow_facePerm_mod_faceLen (RB.hasFiniteFace_of_finite dL) (k + 1),
            pow_succ', Equiv.Perm.mul_apply, RB.fst_facePerm]
          rfl
        have hk_edge_iff : ∀ k : ℕ, ((RB.facePerm ^ k) dL).edge ∈ E₁B ↔
            ∃ d' ∈ C, ((R.facePerm ^ k) d).edge = d'.edge := fun k ↦ by
          rw [hpow_d k]
          constructor
          · rintro ⟨d', hd', heq⟩
            refine ⟨d', hd', ?_⟩
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have h1' : ((R.facePerm ^ k) d).fst = d'.fst :=
                congrArg Subtype.val (Sum.inl.inj h1)
              have h2' : ((R.facePerm ^ k) d).snd = d'.snd :=
                congrArg Subtype.val (Sum.inl.inj h2)
              change s(((R.facePerm ^ k) d).fst, ((R.facePerm ^ k) d).snd) = s(d'.fst, d'.snd)
              rw [h1', h2']
            · have h1' : ((R.facePerm ^ k) d).fst = d'.snd :=
                congrArg Subtype.val (Sum.inl.inj h1)
              have h2' : ((R.facePerm ^ k) d).snd = d'.fst :=
                congrArg Subtype.val (Sum.inl.inj h2)
              change s(((R.facePerm ^ k) d).fst, ((R.facePerm ^ k) d).snd) = s(d'.fst, d'.snd)
              rw [h1', h2', Sym2.eq_swap]
          · rintro ⟨d', hd', heq⟩
            refine ⟨d', hd', ?_⟩
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Sum.inl (Subtype.ext h1),
                congrArg Sum.inl (Subtype.ext h2)⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Sum.inl (Subtype.ext h1),
                congrArg Sum.inl (Subtype.ext h2)⟩)
        have hj_lt_L : jstar < (RB.faceWalk dL).length := by
          rw [RB.length_faceWalk, hlen_eq]; exact hj_lt
        refine closedParity_eq_false_of_two_at_zero E₁B hne_dL hj_pos hj_lt_L ?_ ?_ ?_
        · rw [hedge_dL 0 (List.length_pos_of_ne_nil hne_dL), hk_edge_iff 0]
          exact ⟨d, hd, rfl⟩
        · rw [hedge_dL jstar hj_lt_L, hk_edge_iff jstar]
          exact ⟨((R.facePerm ^ jstar) d).symm, hstep_mem, (Dart.edge_symm _).symm⟩
        · intro k hk hne0 hnej hmem
          rw [hedge_dL k hk, hk_edge_iff k] at hmem
          obtain ⟨d', hd', heq⟩ := hmem
          have hk_lt_d : k < R.faceLen d := by rwa [RB.length_faceWalk, hlen_eq] at hk
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h0 := face_cut_unique_exit h3 hL hA (hfin_all d) hk_lt_d
              (R.faceLen_pos (hfin_all d))
              ⟨h1 ▸ (hCsub hd').1, h2 ▸ (hCsub hd').2⟩ (hCsub hd)
            exact hne0 h0
          · have hj' := hj_uniq k ⟨hk_lt_d, h1 ▸ (hCsub hd').2, h2 ▸ (hCsub hd').1⟩
            exact hnej hj'
      let dB' := (RB.facePerm ^ k₀) dB
      have hsame_par : closedParity E₁B (RB.faceWalk dB) = closedParity E₁B (RB.faceWalk dB') := by
        rw [hrot_walk dB k₀, closedParity_rotate_iterate]
      rw [hsame_par]
      rcases Sym2.eq_iff.mp heq_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hdB'_eq : dB' =
            ⟨(.inl ⟨d_c.fst, (hSB _ (hd_in_S d_c (hCsub hd_c)).1).1⟩,
              .inl ⟨d_c.snd, (hSB _ (hd_in_S d_c (hCsub hd_c)).2).1⟩),
              (componentContract_adj_inl_inl _ _).mpr d_c.adj⟩ :=
          Dart.ext _ _ (Prod.ext h1 h2)
        rw [hdB'_eq]
        exact hlift_face d_c hd_c
      · obtain ⟨d_prev, hd_prevC, _, _, m, hm_lt, hm_eq⟩ := hCpred d_c hd_c
        have hFsub_p : ∀ v ∈ R.faceWalk d_prev, v ∈ S := fun v hv ↦
          Or.inr (Set.mem_biUnion (hCsub hd_prevC) (Or.inl hv))
        obtain ⟨_, _, hpow_p, _⟩ :=
          lift_faceWalk_to_componentContract hSB hagree (hfin_all d_prev) hFsub_p
        let dPL : H.Dart :=
          ⟨(.inl ⟨d_prev.fst, (hSB _ (hd_in_S d_prev (hCsub hd_prevC)).1).1⟩,
            .inl ⟨d_prev.snd, (hSB _ (hd_in_S d_prev (hCsub hd_prevC)).2).1⟩),
            (componentContract_adj_inl_inl _ _).mpr d_prev.adj⟩
        have hdB'_eq : dB' = (RB.facePerm ^ m) dPL := by
          rw [hpow_p m]
          apply Dart.ext; apply Prod.ext
          · exact h1.trans (congrArg Sum.inl (Subtype.ext
              (congrArg (fun z : G.Dart ↦ z.fst) hm_eq).symm))
          · exact h2.trans (congrArg Sum.inl (Subtype.ext
              (congrArg (fun z : G.Dart ↦ z.snd) hm_eq).symm))
        rw [hdB'_eq, hrot_walk dPL m, closedParity_rotate_iterate]
        exact hlift_face d_prev hd_prevC
    · push Not at hhit
      exact closedParity_eq_false_of_zero E₁B hneB (fun k hk ↦ by
        rw [hedge_at k hk]; exact hhit k hk)
  -- Every closed walk in `H` has `closedParity E₁B = false`.
  have hall_zero : ∀ W : List (CompContractV G B), H.IsClosedSeqWalk W →
      closedParity E₁B W = false := fun W hW ↦ by
    refine closedParity_eq_false_of_closedWalkGenerated E₁B hE₁B_irrefl ?_
      (hPRB.generatesClosedWalks_faces hW)
    rintro M (⟨dB, _, rfl⟩ | ⟨v, rfl⟩)
    · exact hface_zero dB
    · simp [closedParity, hE₁B_irrefl v]
  -- Construct the lifted closed walk `W` traversing `d₁`, `Q`, `d₂.symm`, `P.reverse`.
  let ι : G.induce B →g H :=
    { toFun := fun x ↦ .inl x
      map_rel' := fun hadj ↦ (componentContract_adj_inl_inl _ _).mpr hadj }
  let P_ind : (G.induce B).Walk ⟨d₁.fst, (hSB _ (Or.inl (Or.inl P.start_mem_support))).1⟩
      ⟨d₂.fst, (hSB _ (Or.inl (Or.inl P.end_mem_support))).1⟩ :=
    P.induce B (fun x hx ↦ (hSB x (Or.inl (Or.inl hx))).1)
  let Q_ind : (G.induce B).Walk ⟨d₁.snd, (hSB _ (Or.inl (Or.inr Q.start_mem_support))).1⟩
      ⟨d₂.snd, (hSB _ (Or.inl (Or.inr Q.end_mem_support))).1⟩ :=
    Q.induce B (fun x hx ↦ (hSB x (Or.inl (Or.inr hx))).1)
  let P_B := P_ind.map ι
  let Q_B := Q_ind.map ι
  have hadj1 : H.Adj (.inl ⟨d₁.fst, (hSB _ (Or.inl (Or.inl P.start_mem_support))).1⟩)
      (.inl ⟨d₁.snd, (hSB _ (Or.inl (Or.inr Q.start_mem_support))).1⟩) :=
    (componentContract_adj_inl_inl _ _).mpr d₁.adj
  have hadj2 : H.Adj (.inl ⟨d₂.snd, (hSB _ (Or.inl (Or.inr Q.end_mem_support))).1⟩)
      (.inl ⟨d₂.fst, (hSB _ (Or.inl (Or.inl P.end_mem_support))).1⟩) :=
    (componentContract_adj_inl_inl _ _).mpr d₂.adj.symm
  let w_closed := (Walk.cons hadj1 Q_B).append (Walk.cons hadj2 P_B.reverse)
  have hzero := hall_zero w_closed.support w_closed.isClosedSeqWalk_support
  -- Compute `closedParity E₁B w_closed.support = true` directly!
  have hPB_zero : chainParity E₁B P_B.reverse.support = false := by
    rw [Walk.support_reverse, chainParity_reverse]
    refine chainParity_eq_false_of_forall_notMem E₁B P_B.support (fun k hk hmem ↦ ?_)
    obtain ⟨d, hdC, heq⟩ := hmem
    have hget_mem : ∀ (j : ℕ) (hj : j < P_B.support.length),
        ∃ v ∈ A, ∃ hvB : v ∈ B, P_B.support[j]'hj = .inl ⟨v, hvB⟩ := fun j hj ↦ by
      have hm : P_B.support[j]'hj ∈ P_ind.support.map ι := by
        rw [← Walk.support_map]
        exact List.getElem_mem hj
      obtain ⟨x, hx, hx_eq⟩ := List.mem_map.mp hm
      have hxP : x.1 ∈ P.support := by
        have hmap := Walk.support_induce P (fun y hy ↦ (hSB y (Or.inl (Or.inl hy))).1)
        have h1 : x.1 ∈ P_ind.support.map Subtype.val := List.mem_map.mpr ⟨x, hx, rfl⟩
        have h2 : P_ind.support.map Subtype.val = P.support := by simp [P_ind, hmap]
        exact h2 ▸ h1
      exact ⟨x.1, hP_A x.1 hxP, x.2, hx_eq.symm⟩
    obtain ⟨v₁, hv₁A, _, hv₁⟩ := hget_mem k (by omega)
    obtain ⟨v₂, hv₂A, _, hv₂⟩ := hget_mem (k + 1) hk
    rw [hv₁, hv₂] at heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · have h2' : v₂ = d.snd := congrArg Subtype.val (Sum.inl.inj h2)
      exact (hCsub hdC).2 (h2' ▸ hv₂A)
    · have h1' : v₁ = d.snd := congrArg Subtype.val (Sum.inl.inj h1)
      exact (hCsub hdC).2 (h1' ▸ hv₁A)
  have hQB_zero : chainParity E₁B Q_B.support = false := by
    refine chainParity_eq_false_of_forall_notMem E₁B Q_B.support (fun k hk hmem ↦ ?_)
    obtain ⟨d, hdC, heq⟩ := hmem
    have hget_mem : ∀ (j : ℕ) (hj : j < Q_B.support.length),
        ∃ v ∉ A, ∃ hvB : v ∈ B, Q_B.support[j]'hj = .inl ⟨v, hvB⟩ := fun j hj ↦ by
      have hm : Q_B.support[j]'hj ∈ Q_ind.support.map ι := by
        rw [← Walk.support_map]
        exact List.getElem_mem hj
      obtain ⟨x, hx, hx_eq⟩ := List.mem_map.mp hm
      have hxQ : x.1 ∈ Q.support := by
        have hmap := Walk.support_induce Q (fun y hy ↦ (hSB y (Or.inl (Or.inr hy))).1)
        have h1 : x.1 ∈ Q_ind.support.map Subtype.val := List.mem_map.mpr ⟨x, hx, rfl⟩
        have h2 : Q_ind.support.map Subtype.val = Q.support := by simp [Q_ind, hmap]
        exact h2 ▸ h1
      exact ⟨x.1, hQ_Ac x.1 hxQ, x.2, hx_eq.symm⟩
    obtain ⟨v₁, hv₁Ac, _, hv₁⟩ := hget_mem k (by omega)
    obtain ⟨v₂, hv₂Ac, _, hv₂⟩ := hget_mem (k + 1) hk
    rw [hv₁, hv₂] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · have h1' : v₁ = d.fst := congrArg Subtype.val (Sum.inl.inj h1)
      exact hv₁Ac (h1'.symm ▸ (hCsub hdC).1)
    · have h2' : v₂ = d.fst := congrArg Subtype.val (Sum.inl.inj h2)
      exact hv₂Ac (h2'.symm ▸ (hCsub hdC).1)
  have hd1_in : s((.inl ⟨d₁.fst, (hSB _ (Or.inl (Or.inl P.start_mem_support))).1⟩ :
      CompContractV G B),
      .inl ⟨d₁.snd, (hSB _ (Or.inl (Or.inr Q.start_mem_support))).1⟩) ∈ E₁B :=
    ⟨d₁, hd₁C, rfl⟩
  have hd2_not : s((.inl ⟨d₂.snd, (hSB _ (Or.inl (Or.inr Q.end_mem_support))).1⟩ :
      CompContractV G B),
      .inl ⟨d₂.fst, (hSB _ (Or.inl (Or.inl P.end_mem_support))).1⟩) ∉ E₁B := by
    rintro ⟨d, hdC, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have h1' : d₂.snd = d.fst := congrArg Subtype.val (Sum.inl.inj h1)
      exact hd₂cross.2 (h1'.symm ▸ (hCsub hdC).1)
    · have h1' : d₂.snd = d.snd := congrArg Subtype.val (Sum.inl.inj h1)
      have h2' : d₂.fst = d.fst := congrArg Subtype.val (Sum.inl.inj h2)
      have hd_eq : d₂ = d := Dart.ext _ _ (Prod.ext h2' h1')
      exact hd₂notC (hd_eq ▸ hdC)
  have hsupp_eq : w_closed.support =
      (.inl ⟨d₁.fst, (hSB _ (Or.inl (Or.inl P.start_mem_support))).1⟩) ::
      (Q_B.support ++ P_B.reverse.support) := by
    simp only [w_closed, Walk.cons_append, Walk.support_cons, Walk.support_append, List.tail_cons]
  have hneQ : Q_B.support ≠ [] := Walk.support_ne_nil Q_B
  have hneP : P_B.reverse.support ≠ [] := Walk.support_ne_nil P_B.reverse
  have hcp_closed : chainParity E₁B w_closed.support = true := by
    rw [hsupp_eq]
    have hcons : (.inl ⟨d₁.fst, (hSB _ (Or.inl (Or.inl P.start_mem_support))).1⟩ :
        CompContractV G B) :: (Q_B.support ++ P_B.reverse.support) =
        [.inl ⟨d₁.fst, (hSB _ (Or.inl (Or.inl P.start_mem_support))).1⟩] ++
        (Q_B.support ++ P_B.reverse.support) := rfl
    rw [hcons, chainParity_append E₁B (List.cons_ne_nil _ _)
        (List.append_ne_nil_of_left_ne_nil hneQ _),
      chainParity_append E₁B hneQ hneP, hQB_zero, hPB_zero,
      List.head_append_of_ne_nil hneQ, Walk.head_support Q_B, Walk.getLast_support Q_B,
      Walk.head_support P_B.reverse]
    have hι : ∀ x, ι x = Sum.inl x := fun _ ↦ rfl
    simp only [hι, List.getLast_singleton, chainParity_singleton, hd1_in, hd2_not,
      decide_true, decide_false, Bool.false_xor, Bool.xor_false]
  have hhead_last : w_closed.support.getLast (Walk.support_ne_nil w_closed) =
      w_closed.support.head (Walk.support_ne_nil w_closed) := by
    rw [Walk.getLast_support, Walk.head_support]
    rfl
  rcases hw : w_closed.support with _ | ⟨a, as⟩
  · exact (Walk.support_ne_nil w_closed hw).elim
  · rw [hw] at hzero hcp_closed
    dsimp only [closedParity] at hzero
    have hlast_a : (a :: as).getLast (List.cons_ne_nil a as) = a := by
      simpa [hw] using hhead_last
    rw [hcp_closed, hlast_a] at hzero
    simp only [hE₁B_irrefl a, decide_false, Bool.xor_false] at hzero
    exact Bool.noConfusion hzero

end DualCycle

/-! ### 3. Minimal-Cut Orbit Bound and Accessibility -/

section OrbitBound

variable {V : Type*}

/-- A cut `A ∈ ℰ` is inclusion-minimal for the face-crossing pair `(d, k)` if `d` leaves `A`,
`(R.facePerm ^ k) d` re-enters `A`, and no proper subset `B ∈ ℰ` of `A` shares both crossings. -/
def IsMinimalCutFor {G : SimpleGraph V} (R : G.RotationScheme) (ℰ : Set (Set V))
    (d : G.Dart) (k : ℕ) (A : Set V) : Prop :=
  A ∈ ℰ ∧ d.fst ∈ A ∧ d.snd ∉ A ∧
    ((R.facePerm ^ k) d).fst ∉ A ∧ ((R.facePerm ^ k) d).snd ∈ A ∧
    ∀ B ∈ ℰ, B ⊆ A → d.fst ∈ B → d.snd ∉ B →
      ((R.facePerm ^ k) d).fst ∉ B → ((R.facePerm ^ k) d).snd ∈ B → B = A

@[simp] lemma isMinimalCutFor_iff {G : SimpleGraph V} (R : G.RotationScheme) (ℰ : Set (Set V))
    (d : G.Dart) (k : ℕ) (A : Set V) :
    IsMinimalCutFor R ℰ d k A ↔
      A ∈ ℰ ∧ d.fst ∈ A ∧ d.snd ∉ A ∧
        ((R.facePerm ^ k) d).fst ∉ A ∧ ((R.facePerm ^ k) d).snd ∈ A ∧
        ∀ B ∈ ℰ, B ⊆ A → d.fst ∈ B → d.snd ∉ B →
          ((R.facePerm ^ k) d).fst ∉ B → ((R.facePerm ^ k) d).snd ∈ B → B = A := Iff.rfl

private lemma IsMinimalCutFor.unique {G : SimpleGraph V} {R : G.RotationScheme} {ℰ : Set (Set V)}
    (hCS : G.IsCutSystem ℰ) {d : G.Dart} {k : ℕ} {A₁ A₂ : Set V}
    (h1 : IsMinimalCutFor R ℰ d k A₁) (h2 : IsMinimalCutFor R ℰ d k A₂) : A₁ = A₂ := by
  rcases hCS.nested A₁ h1.1 A₂ h2.1 with h | h | h | h
  · exact h2.2.2.2.2.2 A₁ h1.1 h h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1
  · exact (h h1.2.1 h2.2.1).elim
  · exact (h2.2.2.1 (h h1.2.2.1)).elim
  · exact (h1.2.2.2.2.2 A₂ h2.1 (Set.compl_subset_compl.mp h)
      h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1).symm

private lemma IsMinimalCutFor.smul {G : SimpleGraph V} {R : G.RotationScheme} {ℰ : Set (Set V)}
    (hCS : G.IsCutSystem ℰ) {d : G.Dart} {k : ℕ} {A : Set V}
    (h : IsMinimalCutFor R ℰ d k A) (g : orientPresSubgroup R) :
    IsMinimalCutFor R ℰ (g.1.dartEquiv d) k ((g.1 : V → V) '' A) := by
  have hpow : ∀ n : ℕ, (R.facePerm ^ n) (g.1.dartEquiv d) = g.1.dartEquiv ((R.facePerm ^ n) d) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih,
        orientPresSubgroup_smul_facePerm]
  have hmem_im : ∀ {x : V} {S : Set V}, g.1 x ∈ (g.1 : V → V) '' S ↔ x ∈ S := fun {x S} ↦
    ⟨fun ⟨y, hy, hxy⟩ ↦ g.1.injective hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  refine ⟨hCS.smul_mem g.1 h.1, hmem_im.mpr h.2.1, fun hm ↦ h.2.2.1 (hmem_im.mp hm),
    ?_, ?_, ?_⟩
  · rw [hpow k]; exact fun hm ↦ h.2.2.2.1 (hmem_im.mp hm)
  · rw [hpow k]; exact hmem_im.mpr h.2.2.2.2.1
  · intro B hB hBA h1 h2 h3 h4
    let B' : Set V := (g.1.symm : V → V) '' B
    have hB'ℰ : B' ∈ ℰ := hCS.smul_mem g.1.symm hB
    have hB'sub : B' ⊆ A := by
      rintro v ⟨w, hwB, rfl⟩
      obtain ⟨u, huA, huw⟩ := hBA hwB
      have : g.1.symm w = u := by rw [← huw, g.1.symm_apply_apply]
      exact this ▸ huA
    have hmem_B' : ∀ x : V, x ∈ B' ↔ g.1 x ∈ B := fun x ↦
      ⟨fun ⟨w, hwB, hwx⟩ ↦ by rw [← hwx, g.1.apply_symm_apply]; exact hwB,
       fun hxB ↦ ⟨g.1 x, hxB, g.1.symm_apply_apply x⟩⟩
    rw [hpow k] at h3 h4
    have hB'_eq : B' = A := h.2.2.2.2.2 B' hB'ℰ hB'sub
      ((hmem_B' _).mpr h1) (fun hm ↦ h2 ((hmem_B' _).mp hm))
      (fun hm ↦ h3 ((hmem_B' _).mp hm)) ((hmem_B' _).mpr h4)
    ext w
    rw [← hB'_eq]
    exact ⟨fun hw ↦ ⟨g.1.symm w, ⟨w, hw, rfl⟩, g.1.apply_symm_apply w⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, hwy⟩ ↦ by rwa [← hwy, g.1.apply_symm_apply]⟩

/-- Every cut `A ∈ ℰ` is inclusion-minimal for at least one face-crossing pair `(d, k)`. -/
private lemma exists_minimalCutFor {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    (hfin_all : ∀ d : G.Dart, R.HasFiniteFace d) {ℰ : Set (Set V)} (hCS : G.IsCutSystem ℰ)
    {A : Set V} (hAℰ : A ∈ ℰ) :
    ∃ (d : G.Dart) (k : ℕ), k < R.faceLen d ∧ IsMinimalCutFor R ℰ d k A := by
  classical
  have hconn : G.Connected := h3.connected (by decide)
  have hAtight : G.IsTightCut A := (hCS.tight A hAℰ).1
  by_contra hnot; push Not at hnot
  -- Bound `|∂_G B|` uniformly over `B ∈ ℰ` using `hCS.finite_orbits`.
  let Qfin : Finset (Quotient (cutOrbitSetoid G)) := hCS.finite_orbits.toFinset
  let N : ℕ := Qfin.sup fun q ↦ (edgeBoundary G q.out).ncard
  have hN_bound : ∀ B ∈ ℰ, (edgeBoundary G B).ncard ≤ N := fun B hB ↦ by
    let q : Quotient (cutOrbitSetoid G) := Quotient.mk (cutOrbitSetoid G) B
    have hq_mem : q ∈ Qfin :=
      hCS.finite_orbits.mem_toFinset.mpr ⟨B, hB, rfl⟩
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq q)
    have hcard_eq : (edgeBoundary G B).ncard = (edgeBoundary G q.out).ncard := by
      rw [← hg, edgeBoundary_ncard_smul]
    rw [hcard_eq]
    exact Finset.le_sup (f := fun r : Quotient (cutOrbitSetoid G) ↦ (edgeBoundary G r.out).ncard)
      hq_mem
  let S_A : Set (Set V) :=
    {B | B ∈ ℰ ∧ B ⊆ A ∧ B ≠ A ∧ (edgeBoundary G A ∩ edgeBoundary G B).Nonempty}
  have hSA_fin : S_A.Finite := by
    have hsub : S_A ⊆ ⋃ e ∈ edgeBoundary G A,
        {B : Set V | G.IsTightCut B ∧ (edgeBoundary G B).ncard ≤ N ∧ e ∈ edgeBoundary G B} := by
      intro B ⟨hBℰ, _, _, ⟨e, heA, heB⟩⟩
      exact Set.mem_biUnion heA ⟨(hCS.tight B hBℰ).1, hN_bound B hBℰ, heB⟩
    refine (hAtight.2.2.1.biUnion fun e _ ↦ ?_).subset hsub
    rcases e with ⟨u, v⟩
    have hsub_uv : {B : Set V | G.IsTightCut B ∧ (edgeBoundary G B).ncard ≤ N ∧
          s(u, v) ∈ edgeBoundary G B} ⊆
        {B : Set V | G.IsTightCut B ∧ (edgeBoundary G B).ncard ≤ N ∧ u ∈ B ∧ v ∉ B} ∪
        {B : Set V | G.IsTightCut B ∧ (edgeBoundary G B).ncard ≤ N ∧ v ∈ B ∧ u ∉ B} := by
      intro B ⟨hBt, hBN, heB⟩
      rcases (sym2_mem_edgeBoundary_iff.mp heB).2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact Or.inl ⟨hBt, hBN, hu, hv⟩
      · exact Or.inr ⟨hBt, hBN, hv, hu⟩
    exact ((finite_tightCuts_separating N G u v (hconn.preconnected u v)).union
      (finite_tightCuts_separating N G v u (hconn.preconnected v u))).subset hsub_uv
  have hSA_ne : S_A.Nonempty := by
    obtain ⟨d₀, hd₀⟩ := crossDarts_nonempty hconn hAtight
    obtain ⟨k₀, ⟨hk₀_lt, hk₀_fst, hk₀_snd⟩, _⟩ :=
      face_cut_existsUnique_reentry h3 hL hAtight (hfin_all d₀) hd₀
    have hnot_min := hnot d₀ k₀ hk₀_lt
    rw [isMinimalCutFor_iff] at hnot_min
    push Not at hnot_min
    obtain ⟨C, hCℰ, hCA, hC1, hC2, _, _, hCne⟩ :=
      hnot_min hAℰ hd₀.1 hd₀.2 hk₀_fst hk₀_snd
    exact ⟨C, hCℰ, hCA, hCne, ⟨d₀.edge, sym2_mem_edgeBoundary_iff.mpr ⟨d₀.adj, Or.inl hd₀⟩,
      sym2_mem_edgeBoundary_iff.mpr ⟨d₀.adj, Or.inl ⟨hC1, hC2⟩⟩⟩⟩
  -- Pick an inclusion-maximal element `B ∈ S_A`.
  obtain ⟨B, hBSA, hBmax⟩ := hSA_fin.exists_maximalFor id S_A hSA_ne
  obtain ⟨hBℰ, hBA, hBneA, ⟨e₀, he₀A, he₀B⟩⟩ := hBSA
  have hBtight : G.IsTightCut B := (hCS.tight B hBℰ).1
  -- Show `crossDarts G A ∩ crossDarts G B` is nonempty and `DualStep R A`-invariant.
  let C_set : Set G.Dart := crossDarts G A ∩ crossDarts G B
  have hCne : C_set.Nonempty := by
    rcases e₀ with ⟨u, v⟩
    obtain ⟨hadj, hsepA⟩ := sym2_mem_edgeBoundary_iff.mp he₀A
    obtain ⟨_, hsepB⟩ := sym2_mem_edgeBoundary_iff.mp he₀B
    rcases hsepA with ⟨huA, hvA⟩ | ⟨hvA, huA⟩
    · have hvB : v ∉ B := fun h ↦ hvA (hBA h)
      have huB : u ∈ B := hsepB.elim (fun h ↦ h.1) (fun h ↦ (hvB h.1).elim)
      exact ⟨⟨(u, v), hadj⟩, ⟨huA, hvA⟩, ⟨huB, hvB⟩⟩
    · have huB : u ∉ B := fun h ↦ huA (hBA h)
      have hvB : v ∈ B := hsepB.elim (fun h ↦ (huB h.1).elim) (fun h ↦ h.1)
      exact ⟨⟨(v, u), hadj.symm⟩, ⟨hvA, huA⟩, ⟨hvB, huB⟩⟩
  have hCinv : ∀ d ∈ C_set, ∀ d', DualStep R A d d' → d' ∈ C_set := by
    rintro d ⟨hdA, hdB⟩ d' ⟨_, hd'A, k, hk_lt, hk_eq⟩
    have hnot_min := hnot d k hk_lt
    have hkfst : ((R.facePerm ^ k) d).fst ∉ A := by rw [hk_eq]; exact hd'A.2
    have hksnd : ((R.facePerm ^ k) d).snd ∈ A := by rw [hk_eq]; exact hd'A.1
    rw [isMinimalCutFor_iff] at hnot_min
    push Not at hnot_min
    obtain ⟨D, hDℰ, hDA, hD1, hD2, hD3, hD4, hDneA⟩ :=
      hnot_min hAℰ hdA.1 hdA.2 hkfst hksnd
    have hDSA : D ∈ S_A := ⟨hDℰ, hDA, hDneA,
      ⟨d.edge, sym2_mem_edgeBoundary_iff.mpr ⟨d.adj, Or.inl hdA⟩,
        sym2_mem_edgeBoundary_iff.mpr ⟨d.adj, Or.inl ⟨hD1, hD2⟩⟩⟩⟩
    have hDB : D ⊆ B := by
      rcases hCS.nested B hBℰ D hDℰ with h | h | h | h
      · exact hBmax hDSA h
      · exact (h hdB.1 hD1).elim
      · exact (hD2 (h hdB.2)).elim
      · exact Set.compl_subset_compl.mp h
    refine ⟨hd'A, ?_, fun h ↦ hd'A.2 (hBA h)⟩
    rw [hk_eq] at hD4
    exact hDB hD4
  have hA_sub_B : crossDarts G A ⊆ crossDarts G B := by
    have heq := dualStep_single_cycle h3 hL hfin_all hAtight Set.inter_subset_left hCne hCinv
    intro d hd
    have hd_in : d ∈ crossDarts G A ∩ crossDarts G B := heq.symm ▸ hd
    exact hd_in.2
  -- Now show `crossDarts G A` is `DualStep R B`-invariant, hence `crossDarts G A = crossDarts G B`.
  have hA_inv_B : ∀ d ∈ crossDarts G A, ∀ d', DualStep R B d d' → d' ∈ crossDarts G A := by
    rintro d hdA d' ⟨_, hd'B, k, hk_lt, hk_eq⟩
    obtain ⟨d_A, ⟨_, hd_AA, k_A, hkA_lt, hkA_eq⟩, _⟩ :=
      dualStep_existsUnique h3 hL hAtight (hfin_all d) hdA
    have hd_AB : d_A ∈ crossDarts G B := hA_sub_B hd_AA
    have hk_eq_kA : k = k_A := face_cut_unique_exit h3 hL hBtight.compl (hfin_all d) hk_lt hkA_lt
      ⟨by rw [hk_eq]; exact hd'B.2,
       by simp only [Set.mem_compl_iff, not_not]; rw [hk_eq]; exact hd'B.1⟩
      ⟨by rw [hkA_eq]; exact hd_AB.2,
       by simp only [Set.mem_compl_iff, not_not]; rw [hkA_eq]; exact hd_AB.1⟩
    have hd'_eq : d' = d_A := by
      have hsymm : d'.symm = d_A.symm := hk_eq.symm.trans (hk_eq_kA ▸ hkA_eq)
      rw [← Dart.symm_symm d', ← Dart.symm_symm d_A, hsymm]
    exact hd'_eq ▸ hd_AA
  have hcross_eq : crossDarts G A = crossDarts G B :=
    dualStep_single_cycle h3 hL hfin_all hBtight hA_sub_B
      (crossDarts_nonempty hconn hAtight) hA_inv_B
  have hbdry_eq : edgeBoundary G A = edgeBoundary G B := by
    ext e
    rcases e with ⟨u, v⟩
    simp only [sym2_mem_edgeBoundary_iff]
    constructor
    · rintro ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
      · have hmem : (⟨(u, v), hadj⟩ : G.Dart) ∈ crossDarts G B := by
          rw [← hcross_eq]; exact ⟨hu, hv⟩
        exact ⟨hadj, Or.inl hmem⟩
      · have hmem : (⟨(v, u), hadj.symm⟩ : G.Dart) ∈ crossDarts G B := by
          rw [← hcross_eq]; exact ⟨hv, hu⟩
        exact ⟨hadj, Or.inr hmem⟩
    · rintro ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
      · have hmem : (⟨(u, v), hadj⟩ : G.Dart) ∈ crossDarts G A := by
          rw [hcross_eq]; exact ⟨hu, hv⟩
        exact ⟨hadj, Or.inl hmem⟩
      · have hmem : (⟨(v, u), hadj.symm⟩ : G.Dart) ∈ crossDarts G A := by
          rw [hcross_eq]; exact ⟨hv, hu⟩
        exact ⟨hadj, Or.inr hmem⟩
  rcases eq_or_eq_compl_of_edgeBoundary_eq hconn hbdry_eq with hEq | hCompl
  · exact hBneA hEq.symm
  · obtain ⟨b, hbB⟩ := hBtight.1
    have hbA : b ∈ A := hBA hbB
    have hbBc : b ∈ Bᶜ := hCompl ▸ hbA
    exact hbBc hbB

/-- **Uniform Cut-Orbit Bound for All-Finite-Face 3-Connected Maps**: there exists `K : ℕ`
depending only on `(G, R)` such that every nested tight-cut system `ℰ` has at most `K`
`Aut(G)`-orbits. -/
theorem cutOrbits_ncard_le_of_allFiniteFaces {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    (hqt : G.IsQuasiTransitive) (hfin_all : ∀ d : G.Dart, R.HasFiniteFace d) :
    ∃ K : ℕ, ∀ ℰ : Set (Set V), G.IsCutSystem ℰ → (cutOrbits G ℰ).ncard ≤ K := by
  classical
  obtain ⟨F, hF⟩ := hL.finite_dart_orbits_orientPres h3 hqt
  obtain ⟨M, hM⟩ := hL.exists_faceLen_bound h3 hqt
  refine ⟨F.card * M, fun ℰ hCS ↦ ?_⟩
  let P : Finset (G.Dart × Fin M) :=
    (F ×ˢ (Finset.univ : Finset (Fin M))).filter fun p ↦
      ∃ A : Set V, IsMinimalCutFor R ℰ p.1 p.2.1 A
  let ψ : P → Quotient (cutOrbitSetoid G) := fun p ↦
    Quotient.mk (cutOrbitSetoid G) (Classical.choose (Finset.mem_filter.mp p.2).2)
  have hsub : cutOrbits G ℰ ⊆ Set.range ψ := by
    rintro _ ⟨A, hAℰ, rfl⟩
    obtain ⟨d, k, hk_lt, hmin⟩ := exists_minimalCutFor h3 hL hfin_all hCS hAℰ
    obtain ⟨g, hgF⟩ := hF d
    have hkM : k < M := lt_of_lt_of_le hk_lt (hM d (hfin_all d))
    have hmin_g : IsMinimalCutFor R ℰ (g.1.dartEquiv d) k ((g.1 : V → V) '' A) :=
      hmin.smul hCS g
    have hpP : (g.1.dartEquiv d, ⟨k, hkM⟩) ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hgF, Finset.mem_univ _⟩,
        ⟨(g.1 : V → V) '' A, hmin_g⟩⟩
    refine ⟨⟨(g.1.dartEquiv d, ⟨k, hkM⟩), hpP⟩, ?_⟩
    dsimp only [ψ]
    have hch : Classical.choose (Finset.mem_filter.mp hpP).2 = (g.1 : V → V) '' A :=
      (Classical.choose_spec (Finset.mem_filter.mp hpP).2).unique hCS hmin_g
    rw [hch]
    exact (Quotient.sound (s := cutOrbitSetoid G) ⟨g.1, rfl⟩).symm
  have hcard1 : (cutOrbits G ℰ).ncard ≤ (Set.range ψ).ncard :=
    Set.ncard_le_ncard hsub (Set.finite_range ψ)
  have hcard2 : (Set.range ψ).ncard ≤ Fintype.card P := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans
      (by simp [Set.ncard_univ, Nat.card_eq_fintype_card])
  have hcard3 : Fintype.card P ≤ F.card * M := by
    rw [Fintype.card_coe]
    calc P.card ≤ (F ×ˢ (Finset.univ : Finset (Fin M))).card := Finset.card_filter_le _ _
      _ = F.card * M := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  omega

universe u

/-- **All-Finite-Faces Hamann Theorem (3-Connected Case)**: every 3-connected, locally finite,
quasi-transitive, Wagner-planar graph `G` admitting a locally planar rotation scheme with all faces
finite has a bounded-length closed-walk generator. -/
theorem hasBoundedClosedWalkGenerator_of_allFiniteFaces {V : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar)
    (hqt : G.IsQuasiTransitive) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    (hfin_all : ∀ d : G.Dart, R.HasFiniteFace d) :
    G.HasBoundedClosedWalkGenerator :=
  hasBoundedClosedWalkGenerator_of_nestedCut_orbit_bound G (h3.connected (by decide)) hplan hqt
    (cutOrbits_ncard_le_of_allFiniteFaces h3 hL hqt hfin_all)

end OrbitBound

end SimpleGraph
